import Erdos64.EvenCyclePartition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Erdos64.ShortCycleReductions

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (H : SimpleGraph V) [Fintype H.edgeSet]

/-- The mod-two boundary of an edge word records its degree parity at each vertex. -/
noncomputable def edgeBoundary : (H.edgeSet → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun y v := ∑ e, if v ∈ e.val then y e else 0
  map_add' x y := by
    ext v
    change (∑ e : H.edgeSet, if v ∈ e.val then x e + y e else 0) = _
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by split <;> simp_all
  map_smul' a y := by
    ext v
    change (∑ e : H.edgeSet, if v ∈ e.val then a * y e else 0) = _
    rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by split <;> simp_all

private theorem edgeBoundary_sum_zero (y : H.edgeSet → ZMod 2) :
    ∑ v, edgeBoundary H y v = 0 := by
  change (∑ v : V, ∑ e : H.edgeSet, if v ∈ e.val then y e else 0) = 0
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hpair : (Finset.univ.filter fun v : V => v ∈ e.val).card = 2 := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h u v =>
      have huv : u ≠ v := (H.mem_edgeSet.mp he).ne
      have hf : (Finset.univ.filter fun x : V => x ∈ s(u, v)) = {u, v} := by
        ext z
        simp [Sym2.mem_iff]
      rw [hf, Finset.card_pair huv]
  rw [← Finset.sum_filter, Finset.sum_const, hpair, two_nsmul, ← two_mul]
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

omit [Fintype V] in
theorem edgeBoundary_eq_degree (y : H.edgeSet → ZMod 2) (v : V) :
    edgeBoundary H y v = ((Nat.card ((edgeWordGraph H y).neighborSet v)) : ZMod 2) := by
  let J := edgeWordGraph H y
  let S := Finset.univ.filter fun e : H.edgeSet => v ∈ e.val ∧ y e = 1
  have hequiv : Nonempty (S ≃ J.incidenceSet v) := by
    have hj (e : H.edgeSet) : e.val ∈ J.edgeSet ↔ y e = 1 := by
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | h a b =>
        change (∃ h : H.Adj a b, y ⟨s(a, b), h⟩ = 1) ↔ y ⟨s(a, b), he⟩ = 1
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨H.mem_edgeSet.mp he, h⟩⟩
    let f (e : S) : J.incidenceSet v :=
      ⟨e.val.val, (hj e.val).mpr (Finset.mem_filter.mp e.property).2.2,
        (Finset.mem_filter.mp e.property).2.1⟩
    refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
    · intro a b he
      have hh := congrArg (fun i : J.incidenceSet v => i.val) he
      exact Subtype.ext (Subtype.ext hh)
    · rintro ⟨e, he, hv⟩
      let a : H.edgeSet := ⟨e, SimpleGraph.edgeSet_mono (edgeWordGraph_le H y) he⟩
      have ha : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, (hj a).mp he⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  obtain ⟨e⟩ := hequiv
  have hcard : S.card = Nat.card (J.neighborSet v) := by
    rw [← Nat.card_congr (e.trans (J.incidenceSetEquivNeighborSet v)), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  rw [← hcard, ← nsmul_one, ← Finset.sum_const]
  change (∑ e : H.edgeSet, if v ∈ e.val then y e else 0) = ∑ e ∈ S, (1 : ZMod 2)
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  have hy : y e = 0 ∨ y e = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (y e)
  rcases hy with h | h <;> simp [h]

/-- The cycle space of a graph on a nonempty vertex set has at least
`|E| + 1 - |V|` binary coordinates, including for disconnected graphs. -/
theorem exists_cycle_space_encoding [Nonempty V] :
    ∃ d : ℕ, Fintype.card H.edgeSet + 1 ≤ Fintype.card V + d ∧
      ∃ L : (Fin d → ZMod 2) →ₗ[ZMod 2] (H.edgeSet → ZMod 2),
        Function.Injective L ∧
        ∀ x v, Even (Nat.card ((edgeWordGraph H (L x)).neighborSet v)) := by
  let B := edgeBoundary H
  obtain ⟨v⟩ := ‹Nonempty V›
  have hrange : LinearMap.range B < ⊤ := by
    refine lt_of_le_of_ne le_top (fun h => ?_)
    have hm : Pi.single v (1 : ZMod 2) ∈ LinearMap.range B := h ▸ Submodule.mem_top
    obtain ⟨y, hy⟩ := hm
    have hs := edgeBoundary_sum_zero H y
    change (∑ v, B y v) = 0 at hs
    rw [hy, Finset.sum_pi_single'] at hs
    exact (show (1 : ZMod 2) ≠ 0 by decide) (by simpa only [Finset.mem_univ, if_true] using hs)
  have hr := Submodule.finrank_lt_finrank_of_lt hrange
  rw [finrank_top, Module.finrank_pi] at hr
  have hk := B.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hk
  let d := Module.finrank (ZMod 2) (LinearMap.ker B)
  let e := (Module.finBasis (ZMod 2) (LinearMap.ker B)).equivFun.symm
  let L := (LinearMap.ker B).subtype.comp e.toLinearMap
  refine ⟨d, ?_, L, Subtype.val_injective.comp e.injective, ?_⟩
  · change Fintype.card H.edgeSet + 1 ≤ Fintype.card V + Module.finrank _ (LinearMap.ker B)
    omega
  · intro x v
    apply ZMod.natCast_eq_zero_iff_even.mp
    rw [← edgeBoundary_eq_degree]
    have hx := LinearMap.mem_ker.mp (e x).property
    exact congrFun (show B (L x) = 0 from hx) v

omit [Fintype H.edgeSet] in
/-- Once the parity-preserving deletion is supplied, the dyadic cycle packing
requires no choice of cycle-space coordinates as a hypothesis. -/
theorem exists_dyadic_cycle_family_after_deletion [Nonempty V] [DecidableEq V]
    (G K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (k r : ℕ) (hmin : ∀ v, 3 ≤ G.degree v) (hle : K ≤ G)
    (hr : r + Fintype.card V = G.edgeFinset.card + 1)
    (hrem : K.edgeFinset.card + (r - 2 ^ k) = G.edgeFinset.card)
    (hscale : 2 ^ k < r ∧ r ≤ 2 * 2 ^ k)
    (S : Finset V) (hS : S.card ≤ 2) (hpar : ∀ v ∉ S, K.degree v % 2 = G.degree v % 2) :
    ∃ F : Finset (Finset (Sym2 V)),
      (∀ E ∈ F, ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ E = c.edges.toFinset ∧
        c.length = E.card) ∧
      (F : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧
      F.biUnion id ⊆ K.edgeFinset ∧
      ((∑ E ∈ F, E.card) = 2 ^ k ∨ (∑ E ∈ F, E.card) = 2 * 2 ^ k) := by
  obtain ⟨d, hd, L, hL, heven⟩ := exists_cycle_space_encoding K
  rw [← edgeFinset_card] at hd
  have hdim : 2 ^ k ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    omega
  exact exists_dyadic_cycle_family_of_encoding G K k r hmin hle hr hrem hscale S hS hpar
    L hL hdim heven

end Erdos64.ShortCycleReductions
