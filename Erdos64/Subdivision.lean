import Erdos64.GraphReduction

namespace Erdos64.HighEvenGirth

open SimpleGraph

variable {V : Type*} (G H : SimpleGraph V)

/-- Marked edges acquire their own subdivision vertex. The original graph G
here is already restricted to the retained base edges. -/
def subdivisionAdj : V ⊕ H.edgeSet → V ⊕ H.edgeSet → Prop
  | .inl x, .inl y => G.Adj x y ∧ ¬ H.Adj x y
  | .inl x, .inr e | .inr e, .inl x => x ∈ e.val
  | .inr _, .inr _ => False

def subdivision : SimpleGraph (V ⊕ H.edgeSet) where
  Adj := subdivisionAdj G H
  symm := by
    rintro (x|e) (y|f) h
    · exact ⟨h.1.symm, fun hh => h.2 hh.symm⟩
    all_goals exact h
  loopless := by rintro (x|e) h; exact h.1.ne rfl; exact h

private noncomputable def incidentNeighbor (x : V) (a : G.neighborSet x) :
    (subdivision G H).neighborSet (.inl x) := by
  classical
  by_cases h : H.Adj x a.val
  · exact ⟨.inr ⟨s(x,a.val), h⟩, Sym2.mem_mk_left _ _⟩
  · exact ⟨.inl a.val, a.property, h⟩

private theorem incident_bijective (hHG : H ≤ G) (x : V) :
    Function.Bijective (incidentNeighbor G H x) := by
  classical
  constructor
  · intro a b he
    have h := congrArg Subtype.val he
    by_cases ha : H.Adj x a.val <;> by_cases hb : H.Adj x b.val <;>
      simp only [incidentNeighbor, ha, hb, ↓reduceDIte, Sum.inr.injEq,
        Sum.inl.injEq, Subtype.mk.injEq, Sym2.congr_right, reduceCtorEq] at h
    all_goals exact Subtype.ext h
  · rintro ⟨(y|e),hy⟩
    · obtain ⟨hy,hnot⟩ := hy
      exact ⟨⟨y,hy⟩, by simp [incidentNeighbor, hnot]⟩
    · change x ∈ e.val at hy
      have he := Sym2.other_spec hy
      have ha : H.Adj x (Sym2.Mem.other hy) := by
        change s(x,Sym2.Mem.other hy) ∈ H.edgeSet
        rw [he]
        exact e.property
      refine ⟨⟨Sym2.Mem.other hy,hHG ha⟩, ?_⟩
      apply Subtype.ext
      simpa only [incidentNeighbor, ha, ↓reduceDIte, Sum.inr.injEq] using
        (Subtype.ext he : (⟨s(x,Sym2.Mem.other hy), ha⟩ : H.edgeSet) = e)

/-- Subdivision preserves the actual degree at every retained base vertex. -/
theorem subdivision_old_degree (hHG : H ≤ G) (x : V) :
    Nat.card ((subdivision G H).neighborSet (.inl x)) = Nat.card (G.neighborSet x) :=
  (Nat.card_congr (Equiv.ofBijective _ (incident_bijective G H hHG x))).symm

/-- The only neighbours of a new vertex are the endpoints of its marked edge. -/
theorem subdivision_new_degree (e : H.edgeSet) :
    Nat.card ((subdivision G H).neighborSet (.inr e)) = 2 := by
  classical
  let f : {x // x ∈ e.val.toFinset} → (subdivision G H).neighborSet (.inr e) :=
    fun x => ⟨.inl x.val, Sym2.mem_toFinset.mp x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun x y h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
    · rintro ⟨(x|y),hx⟩
      · exact ⟨⟨x,Sym2.mem_toFinset.mpr hx⟩,rfl⟩
      · exact False.elim hx
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Sym2.card_toFinset_of_not_isDiag _ (H.not_isDiag_of_mem_edgeSet e.property)

/-- Each marked edge contributes precisely one extra edge. -/
theorem subdivision_card_edges [Fintype V] (hHG : H ≤ G) :
    Nat.card (subdivision G H).edgeSet = Nat.card G.edgeSet + Nat.card H.edgeSet := by
  classical
  let Q := subdivision G H
  have hold (x : V) : Q.degree (.inl x) = G.degree x := by
    simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using
      subdivision_old_degree G H hHG x
  have hnew (e : H.edgeSet) : Q.degree (.inr e) = 2 := by
    simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using
      subdivision_new_degree G H e
  have hsum := Q.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp only [hold, hnew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    G.sum_degrees_eq_twice_card_edges, edgeFinset, Set.toFinset_card] at hsum
  simp only [← Nat.card_eq_fintype_card] at hsum
  change Nat.card Q.edgeSet = _
  change 2 * Nat.card G.edgeSet + Nat.card H.edgeSet * 2 = 2 * Nat.card Q.edgeSet at hsum
  omega

end Erdos64.HighEvenGirth
