import Erdos64.GraphReduction

namespace Erdos64.HighEvenGirth
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]

theorem deletion_degree_loss (R : Finset (Sym2 V)) (hR : R ⊆ F.edgeFinset) (v : V) :
    (F.deleteEdges (R : Set (Sym2 V))).degree v + (R.filter (v ∈ ·)).card = F.degree v := by
  classical
  have hsub : R.filter (v ∈ ·) ⊆ F.edgeFinset.filter (v ∈ ·) := Finset.filter_subset_filter _ hR
  rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree,
    incidenceFinset_eq_filter, incidenceFinset_eq_filter, edgeFinset_deleteEdges]
  have he : (F.edgeFinset \ R).filter (v ∈ ·) =
      F.edgeFinset.filter (v ∈ ·) \ R.filter (v ∈ ·) := by ext; simp; tauto
  rw [he, Finset.card_sdiff_add_card_eq_card hsub]

/-- Deleting a matching whose endpoints all had degree three makes precisely
two vertices per removed edge bivalent. This also covers an empty matching. -/
theorem matching_deletion_counts (R : Finset (Sym2 V)) (hR : R ⊆ F.edgeFinset)
    (hmin : ∀ v, 3 ≤ F.degree v) (hd : ∀ e ∈ R, ∀ v ∈ e, F.degree v = 3)
    (hmatch : ∀ e ∈ R, ∀ f ∈ R, e ≠ f → ∀ v ∈ e, v ∉ f) :
    let B := F.deleteEdges (R : Set (Sym2 V))
    (∀ v, 2 ≤ B.degree v) ∧ (Finset.univ.filter (fun v => B.degree v = 2)).card = 2*R.card ∧
      B.edgeFinset.card + R.card = F.edgeFinset.card := by
  classical
  let B := F.deleteEdges (R : Set (Sym2 V))
  let lost (v : V) := R.filter (v ∈ ·)
  have hl (v : V) : (lost v).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro e f he hf
    exact Classical.byContradiction (fun hn => hmatch e (Finset.mem_filter.mp he).1 f
      (Finset.mem_filter.mp hf).1 hn v (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2)
  have hp (v : V) : B.degree v + (lost v).card = F.degree v := deletion_degree_loss F R hR v
  have hm (v : V) : 2 ≤ B.degree v := by have := hmin v; have := hl v; have := hp v; omega
  refine ⟨hm, ?_, ?_⟩
  · have hind (v : V) : (if B.degree v = 2 then 1 else 0) = (lost v).card := by
      by_cases h : (lost v).Nonempty
      · obtain ⟨e,he⟩ := h
        have he' := Finset.mem_filter.mp he
        have := hd e he'.1 v he'.2
        have := Finset.card_pos.mpr (show (lost v).Nonempty from ⟨e,he⟩)
        have := hl v
        have := hp v
        rw [if_pos (by omega)]
        omega
      · have hz : (lost v).card = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp h]
        have := hmin v
        have := hp v
        rw [if_neg (by omega), hz]
    have htotal : ∑ v, (lost v).card = ∑ e ∈ R, e.toFinset.card := by
      simp only [lost, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      have : Finset.univ.filter (fun v => v ∈ e) = e.toFinset := by ext; simp [Sym2.mem_toFinset]
      simpa only [← Finset.card_filter] using congrArg Finset.card this
    change (Finset.univ.filter (fun v => B.degree v = 2)).card = _
    rw [Finset.card_filter]
    simp_rw [hind]
    rw [htotal, Finset.sum_congr rfl (fun e he => Sym2.card_toFinset_of_not_isDiag e
      (F.not_isDiag_of_mem_edgeSet (F.mem_edgeFinset.mp (hR he))))]
    simp [Nat.mul_comm]
  · rw [edgeFinset_deleteEdges, Finset.card_sdiff_add_card_eq_card hR]

end Erdos64.HighEvenGirth
