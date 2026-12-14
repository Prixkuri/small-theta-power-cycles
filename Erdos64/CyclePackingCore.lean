import Erdos64.PackingApplication
import Erdos64.ShortCyclePacking

namespace Erdos64.HighEvenGirth
open SimpleGraph

set_option exponentiation.threshold 512 in
/-- The entire splitting, counting and lifting argument for a weighted simple
bottom graph once its short cycles have been classified. -/
theorem powerCycle_of_classified_bottom {V X : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph X} (F : SimpleGraph V) [DecidableRel F.Adj]
    (weight : Sym2 V → ℕ) (h12 : ∀ e, weight e = 1 ∨ weight e = 2)
    (hmin : ∀ x, 3 ≤ F.degree x) {n : ℕ} (hn : 2^(2^(400:ℕ)) ≤ n)
    (hsize : n ≤ 2*F.edgeFinset.card) (hsize' : F.edgeFinset.card ≤ 3*n)
    (lift : ∀ (x : V) (p : F.Walk x x), p.IsCycle → HasCycleLength G (p.edges.map weight).sum)
    (short : let L := ⌈200000*Real.logb 2 (Real.logb 2 (15*(n:ℝ)))⌉₊
      ∀ (x : V) (p : F.Walk x x), p.IsCycle → p.length ≤ 2*L →
        ¬ Even p.length ∧ 5 ≤ p.length ∧ (∀ e ∈ p.edges, weight e = 1) ∧
        ∃ e ∈ p.edges, ∀ a ∈ e, Nat.card (F.neighborSet a) = 3) : HasPowerCycle G := by
  classical
  let L := ⌈200000*Real.logb 2 (Real.logb 2 (15*(n:ℝ)))⌉₊
  obtain ⟨H,hH⟩ : ∃ H : SimpleGraph V, ∀ e, e ∈ H.edgeSet ↔ e ∈ F.edgeSet ∧ weight e = 2 := by
    let marked := F.edgeFinset.filter (fun e => weight e = 2)
    refine ⟨fromEdgeSet (marked : Set (Sym2 V)), fun e => ?_⟩
    simp only [edgeSet_fromEdgeSet, marked, Set.mem_diff, Finset.mem_coe, Finset.mem_filter,
      mem_edgeFinset, Set.mem_setOf_eq]
    exact ⟨And.left,fun h => ⟨h,F.not_isDiag_of_mem_edgeSet h.1⟩⟩
  have hHF : H ≤ F := fun x y h => ((hH s(x,y)).mp h).1
  have hno : ∀ t ≤ 2*L, Even t → ¬ HasCycleLength F t := by
    rintro t ht he ⟨x,p,hp,rfl⟩
    exact (short x p hp ht).1 he
  have hdata (S) (hS : S ∈ shortCycleSets F L) : 5 ≤ S.card ∧ S ⊆ F.edgeFinset \ H.edgeFinset ∧
      ∃ e ∈ S, ∀ v ∈ e, F.degree v = 3 := by
    obtain ⟨x,p,hp,hpL,rfl⟩ := mem_shortCycleSets.mp hS
    obtain ⟨_,hfive,hlight,e,he,hv⟩ := short x p hp (hpL.trans (Nat.le_mul_of_pos_left _ (by decide)))
    refine ⟨?_,?_,e,List.mem_toFinset.mpr he,fun a ha => ?_⟩
    · simpa only [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, p.length_edges] using hfive
    · intro q hq
      have hh := p.edges_subset_edgeSet (List.mem_toFinset.mp hq)
      refine Finset.mem_sdiff.mpr ⟨F.mem_edgeFinset.mpr hh, fun hm => ?_⟩
      have h₁ := hlight q (List.mem_toFinset.mp hq)
      exact absurd ((hH q).mp (H.mem_edgeFinset.mp hm)).2 (by change weight q≠2; change weight q=1 at h₁; rw [h₁]; decide)
    · simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hv a ha
  obtain ⟨R,hR,_,hfive,hd,hm,_,⟨U,hU,htwo,hmiss⟩,hrem⟩ :=
    exists_short_cycle_matching L (F.edgeFinset \ H.edgeFinset) (fun S hs T ht hne => by
      obtain ⟨x,p,hp,hl,rfl⟩ := mem_shortCycleSets.mp hs
      obtain ⟨y,q,hq,hl',rfl⟩ := mem_shortCycleSets.mp ht
      exact short_cycle_edgeSets_disjoint p q hp hq hl hl' hne hno) hdata
  refine powerCycle_of_packed_bottom (G:=G) (n:=n) F H hHF hmin hn hsize hsize'
    R U hR hU hfive htwo hd hm hmiss hrem ?_
  intro x p hp
  have hmap : (p.edges.map fun e => if e ∈ H.edgeSet then 2 else 1) = p.edges.map weight := by
    apply List.map_congr_left
    intro e he
    have hfE := p.edges_subset_edgeSet he
    have heh : e ∈ H.edgeSet ↔ weight e = 2 := (hH e).trans (and_iff_right hfE)
    by_cases z : weight e = 2
    · rw [if_pos (heh.mpr z), z]
    · rw [if_neg (heh.not.mpr z)]
      exact ((h12 e).resolve_right z).symm
  simpa only [subdivisionWeight, hmap] using lift x p hp

end Erdos64.HighEvenGirth
