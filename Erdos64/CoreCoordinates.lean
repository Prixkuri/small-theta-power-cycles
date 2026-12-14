import Erdos64.CollisionMoments
import Erdos64.LongCollision

namespace Erdos64.HighEvenGirth

open Erdos64.FiberCollision
open scoped BigOperators Matrix

variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-- Spectral weight of the vertices belonging to the original core. -/
def coreWeight (U : Matrix X X ℝ) (e : V ↪ X) (k : X) := ∑ v : V, (U (e v) k)^2

theorem coreWeight_nonneg (U : Matrix X X ℝ) (e : V ↪ X) (k : X) : 0 ≤ coreWeight U e k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coreWeight_sum (U : Matrix X X ℝ) (hU : U*Uᵀ=1) (e : V ↪ X) :
    ∑ k, coreWeight U e k = Fintype.card V := by
  simp only [coreWeight, sq]
  rw [Finset.sum_comm]
  have h (v : V) : ∑ k, U (e v) k * U (e v) k = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using
      congrArg (fun M : Matrix X X ℝ => M (e v) (e v)) hU
  simp [h]

theorem coreWeight_trace (U : Matrix X X ℝ) (e : V ↪ X) (p : X → ℝ) :
    ∑ k, coreWeight U e k * p k = ∑ v : V, spectralOperator U p (e v) (e v) := by
  simp only [coreWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [spectralOperator, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

variable [DecidableEq W]

def fibreSet (e : V ↪ X) (f : V → W) (v : W) :=
  (Finset.univ.filter (fun x : V => f x = v)).map e

theorem fibreWeights_sum [Fintype W] (U : Matrix X X ℝ) (e : V ↪ X) (f : V → W) (k : X) :
    (∑ v : W, (Uᵀ * fibreProjection (fibreSet e f v) * U) k k) = coreWeight U e k := by
  have block (v : W) : (Uᵀ * fibreProjection (fibreSet e f v) * U) k k =
      ∑ x : V, if f x=v then (U (e x) k)^2 else 0 := by
    rw [Matrix.mul_apply]
    simp only [fibreProjection, Matrix.mul_diagonal, Matrix.transpose_apply]
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, mul_one, ← Finset.sum_filter,
      sq, Finset.filter_mem_eq_inter, Finset.univ_inter, fibreSet, Finset.sum_map,
      Function.Embedding.coeFn_mk]
  simp only [block]
  rw [Finset.sum_comm]
  simp [coreWeight]

private theorem tr_project {Y R : Type*} [Fintype Y] [DecidableEq Y] [Semiring R]
    (s : Finset Y) (A B : Matrix Y Y R) :
    let F := Matrix.diagonal (fun x => if x ∈ s then 1 else 0 : Y → R)
    (F*A*F*B).trace = ∑ x ∈ s, ∑ y ∈ s, A x y * B y x := by
  classical
  intro F
  simp only [Matrix.trace, Matrix.diag_apply]
  calc
    _ = ∑ x : Y, if x ∈ s then (∑ y ∈ s, A x y * B y x) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Matrix.mul_apply]
      simp only [F, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hx : x ∈ s
      · simp [hx, mul_ite, ite_mul]
      · simp [hx]
    _ = _ := by simp

theorem core_fibre_trace {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : V ↪ X) (f : V → W) (v : W) (i j : ℕ) (A B : Matrix X X ℝ)
    (ha : ∀ x y, A (e x) (e y) = (openCount G i x y : ℝ))
    (hb : ∀ x y, B (e x) (e y) = (openCount G j x y : ℝ)) :
    let F := Matrix.diagonal (sel f v)
    let P := fibreProjection (fibreSet e f v)
    ((F * openCount G i * F * openCount G j).trace : ℝ) = (P * A * P * B).trace := by
  classical
  let s := Finset.univ.filter fun x : V => f x=v
  have hs : Matrix.diagonal (sel f v) =
      Matrix.diagonal (fun x => if x ∈ s then 1 else 0 : V → ℕ) := by
    congr 1; funext x; simp [s, sel]
  dsimp only
  rw [hs, tr_project, fibreProjection, tr_project]
  simp only [fibreSet, Finset.sum_map, ha, hb, Nat.cast_sum, Nat.cast_mul, s]

end Erdos64.HighEvenGirth
