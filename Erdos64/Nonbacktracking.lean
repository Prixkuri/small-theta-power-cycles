import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

namespace Erdos64.Nonbacktracking

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Consecutive darts may touch, but the second may not reverse the first. -/
def CanFollow (d e : G.Dart) : Prop := G.DartAdj d e ∧ e ≠ d.symm

instance [DecidableEq V] (d e : G.Dart) : Decidable (CanFollow d e) :=
  inferInstanceAs (Decidable (d.snd = e.fst ∧ e ≠ d.symm))

theorem canFollow_symm_iff (d e : G.Dart) : CanFollow d e ↔ CanFollow e.symm d.symm := by
  change (d.snd = e.fst ∧ e ≠ d.symm) ↔ (e.fst = d.snd ∧ d.symm ≠ e.symm.symm)
  rw [SimpleGraph.Dart.symm_symm]
  exact and_congr eq_comm ne_comm

variable [DecidableEq V]

/-- The nonbacktracking matrix on oriented edges. -/
def matrix (G : SimpleGraph V) {R : Type*} [Zero R] [One R] : Matrix G.Dart G.Dart R :=
  Matrix.of fun d e => if CanFollow d e then 1 else 0

/-- A sequence of `n` legal dart transitions from `d` to `e`. Each successor
case records the next dart and a witness that the transition is legal. -/
def TransitionSeq : ℕ → G.Dart → G.Dart → Type u
  | 0, d, e => ULift.{u} (Fin (if d = e then 1 else 0))
  | n + 1, d, e => Σ f : G.Dart, Fin (if CanFollow d f then 1 else 0) × TransitionSeq n f e

variable [Fintype V] [DecidableRel G.Adj]

instance transitionSeqFintype (n : ℕ) (d e : G.Dart) :
    Fintype (TransitionSeq n d e) := by
  induction n generalizing d with
  | zero =>
    unfold TransitionSeq
    infer_instance
  | succ n ih =>
    letI (f : G.Dart) : Fintype (TransitionSeq n f e) := ih f
    unfold TransitionSeq
    infer_instance

/-- One matrix entry counts sequences with the indicated first and last dart. -/
theorem pow_apply_eq_card (n : ℕ) (d e : G.Dart) :
    (matrix G ^ n) d e = Fintype.card (TransitionSeq n d e) := by
  induction n generalizing d with
  | zero =>
    change (matrix G ^ 0) d e = Fintype.card (ULift (Fin (if d = e then 1 else 0)))
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    change _ = Fintype.card (Σ f : G.Dart,
      Fin (if CanFollow d f then 1 else 0) × TransitionSeq n f e)
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fintype.card_prod, Fintype.card_fin, ← ih f]
    rfl

/-- The trace counts closed sequences of dart transitions. For positive `n`,
the return to the initial dart tests the seam for backtracking as well. -/
theorem trace_pow_eq_card (n : ℕ) :
    Matrix.trace (matrix G ^ n) = Fintype.card (Σ d : G.Dart, TransitionSeq n d d) := by
  simp [Matrix.trace, Fintype.card_sigma, pow_apply_eq_card]

/-- Darts whose initial vertex is `v`. -/
def outgoing (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset G.Dart :=
  Finset.univ.filter (fun d => d.fst = v)

@[simp] theorem mem_outgoing {v : V} {d : G.Dart} :
    d ∈ outgoing G v ↔ d.fst = v := by simp [outgoing]

theorem card_outgoing (v : V) : (outgoing G v).card = G.degree v := by
  rw [← Fintype.card_coe, ← SimpleGraph.card_neighborSet_eq_degree]
  apply Fintype.card_congr
  exact
    { toFun := fun d => ⟨d.val.snd, by
        exact Eq.mp (congrArg (fun x => G.Adj x d.val.snd) (mem_outgoing.mp d.property))
          d.val.adj⟩
      invFun := fun e => ⟨G.dartOfNeighborSet v e, by simp⟩
      left_inv := fun d => Subtype.ext (SimpleGraph.Dart.ext _ _
        (Prod.ext (mem_outgoing.mp d.property).symm rfl))
      right_inv := fun e => Subtype.ext rfl }

open scoped BigOperators

/-- Sum of the dart coordinates that start at a vertex. -/
def vertexSum {R : Type*} [AddCommMonoid R] (f : G.Dart → R) (v : V) : R :=
  ∑ d ∈ outgoing G v, f d

theorem mulVec_apply {R : Type*} [Ring R] (f : G.Dart → R) (d : G.Dart) :
    (matrix G).mulVec f d = vertexSum f d.snd - f d.symm := by
  have hr : d.symm ∈ outgoing G d.snd := by simp [outgoing]
  calc
    (matrix G).mulVec f d = ∑ e ∈ (outgoing G d.snd).erase d.symm, f e := by
      have hfilter : (Finset.univ.filter fun e => CanFollow d e) =
          (outgoing G d.snd).erase d.symm := by
        ext e
        simp [CanFollow, SimpleGraph.DartAdj, SimpleGraph.Dart.symm, outgoing, and_comm, eq_comm]
      rw [← hfilter, Finset.sum_filter]
      simp [Matrix.mulVec, dotProduct, matrix, ite_mul]
    _ = vertexSum f d.snd - f d.symm := by
      rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ hr, vertexSum]

/-- Eliminating the reversed dart from the eigenvector equations. This is
the edge-coordinate step for the real quadratic in Section 4.4. -/
theorem eigenvector_dart {R : Type*} [CommRing R] (f : G.Dart → R) (z : R)
    (hf : (matrix G).mulVec f = fun d => z * f d) (d : G.Dart) :
    (z ^ 2 - 1) * f d = z * vertexSum f d.snd - vertexSum f d.fst := by
  have h := (congrFun hf d).symm.trans (mulVec_apply f d)
  have h' := (congrFun hf d.symm).symm.trans (mulVec_apply f d.symm)
  change z * f d.symm = vertexSum f d.fst - f d.symm.symm at h'
  rw [SimpleGraph.Dart.symm_symm] at h'
  calc
    (z ^ 2 - 1) * f d = z * (z * f d) - f d := by ring
    _ = z * vertexSum f d.snd - (z * f d.symm + f d) := by rw [h]; ring
    _ = z * vertexSum f d.snd - vertexSum f d.fst := by rw [h']; ring

/-- Summing the paired dart equations gives the quadratic vertex equation.
The outgoing dart count is the vertex degree. -/
theorem eigenvector_vertex {R : Type*} [CommRing R] (f : G.Dart → R) (z : R)
    (hf : (matrix G).mulVec f = fun d => z * f d) (v : V) :
    (z ^ 2 - 1) * vertexSum f v =
      z * (∑ d ∈ outgoing G v, vertexSum f d.snd) -
        ((outgoing G v).card : R) * vertexSum f v := by
  calc
    (z ^ 2 - 1) * vertexSum f v = ∑ d ∈ outgoing G v, (z ^ 2 - 1) * f d := by
      simp only [vertexSum, Finset.mul_sum]
    _ = ∑ d ∈ outgoing G v, (z * vertexSum f d.snd - vertexSum f v) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hv : d.fst = v := mem_outgoing.mp hd
      rw [eigenvector_dart f z hf, hv]
    _ = _ := by simp [Finset.sum_sub_distrib, Finset.mul_sum, nsmul_eq_mul]

theorem vertexSum_ne_zero_of_eigenvector {R : Type*} [CommRing R] [IsDomain R]
    (f : G.Dart → R) (z : R) (hz : z ^ 2 ≠ 1) (hf₀ : f ≠ 0)
    (hf : (matrix G).mulVec f = fun d => z * f d) :
    vertexSum f ≠ 0 := by
  intro hzero
  apply hf₀
  funext d
  have h := eigenvector_dart f z hf d
  have hv (v : V) : vertexSum f v = 0 := congrFun hzero v
  rw [hv d.snd, hv d.fst, mul_zero, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hz)

end Erdos64.Nonbacktracking
