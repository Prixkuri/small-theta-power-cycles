import Erdos64.GraphReduction

namespace Erdos64.HighEvenGirth
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem adj_same_block (hf : ¬ HasCycleLength G 4) {x y : V}
    (he : triangleBlock G x = triangleBlock G y) (hne : x ≠ y) : G.Adj x y := by
  cases hy : triangleBlock G y with
  | inl s =>
    obtain ⟨_,hs,hxs⟩ := (triangleBlock_eq_inl_iff hf).1 (he.trans hy)
    exact hs.isClique hxs ((triangleBlock_eq_inl_iff hf).1 hy).2.2 hne
  | inr v =>
    exact (hne (((triangleBlock_eq_inr_iff.1 (he.trans hy)).1).trans
      (triangleBlock_eq_inr_iff.1 hy).1.symm)).elim

omit [Fintype V] [DecidableRel G.Adj] in
private theorem real_no_common {x y v : V} (h : RealAdj G x y) (hx : G.Adj x v) (hy : G.Adj y v) :
    False :=
  h.2 ⟨{x,y,v},is3Clique_triple_iff.2 ⟨h.1,hx,hy⟩,by simp,by simp⟩

private theorem real_pair_eq (hf : ¬ HasCycleLength G 4) {x y z w : V}
    (ha : RealAdj G x y) (hb : RealAdj G z w)
    (hxz : triangleBlock G x = triangleBlock G z) (hyw : triangleBlock G y = triangleBlock G w) :
    s(x,y) = s(z,w) := by
  by_cases hx : x = z
  · subst z
    by_cases hy : y = w
    · rw [hy]
    · exact (real_no_common ha hb.1 (adj_same_block hf hyw hy)).elim
  have haxz := adj_same_block hf hxz hx
  by_cases hy : y = w
  · subst w
    exact (real_no_common ha haxz hb.1.symm).elim
  have hayw := adj_same_block hf hyw hy
  have hl := realAdj_distinct_blocks hf ha
  have hxw : x ≠ w := fun he => hl ((congrArg (triangleBlock G) he).trans hyw.symm)
  have hyz : y ≠ z := fun he => hl (hxz.trans (congrArg (triangleBlock G) he).symm)
  exact (hyz (common_neighbor_unique_of_no_four hf hxw ha.1 hayw.symm haxz hb.1.symm)).elim

private theorem real_ne_ordinary (hf : ¬ HasCycleLength G 4) {x y v : V} {s : Finset V}
    (ha : RealAdj G x y) (hs : G.IsNClique 3 s) (hv : v ∈ s)
    (hx : triangleBlock G x = .inl s) (hy : triangleBlock G y = .inr v) : False := by
  obtain rfl := (triangleBlock_eq_inr_iff.1 hy).1
  exact ha.2 ⟨s,hs,((triangleBlock_eq_inl_iff hf).1 hx).2.2,hv⟩

private theorem suppressed_members {v : V} (hv : Suppressed G v) :
    (doublePetals hv).1 ∈ trianglesAt G v ∧ (doublePetals hv).2 ∈ trianglesAt G v := by
  simp [(doublePetals_spec hv).2]

private theorem real_ne_double (hf : ¬ HasCycleLength G 4) {x y v : V}
    (ha : RealAdj G x y) (hv : Suppressed G v)
    (hx : triangleBlock G x = .inl (doublePetals hv).1)
    (hy : triangleBlock G y = .inl (doublePetals hv).2) : False := by
  obtain ⟨hdx,hs,hxs⟩ := (triangleBlock_eq_inl_iff hf).1 hx
  obtain ⟨hdy,ht,hyt⟩ := (triangleBlock_eq_inl_iff hf).1 hy
  have hh := hv.1
  have hxv : x ≠ v := by rintro rfl; omega
  have hyv : y ≠ v := by rintro rfl; omega
  obtain ⟨hvs,hvt⟩ := suppressed_members hv
  exact real_no_common ha (hs.isClique hxs (mem_trianglesAt.1 hvs).2 hxv)
    (ht.isClique hyt (mem_trianglesAt.1 hvt).2 hyv)

/-- Distinct edge identities never acquire the same pair of block ends.
Two parallel real edges either use an original triangle edge or give a
four-cycle. A real edge parallel to either virtual type would itself belong
to a triangle. Each petal determines its unique high corner. -/
theorem contractedEnds_injective (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3) :
    Function.Injective (contractedEnds (G := G)) := by
  have real_ordinary (r : (realEdgeGraph G).edgeSet) (s : Finset V) (v : V)
      (hs : G.IsNClique 3 s) (hv : v ∈ s) (hd : G.degree v ≠ 3) (hk : ¬ Suppressed G v) :
      contractedEnds (.real r) ≠ contractedEnds (.ordinary s v hs hv hd hk) := by
    obtain ⟨e,he⟩ := r
    induction e using Sym2.ind with
    | h x y =>
      intro eq
      rcases Sym2.eq_iff.1 eq with h|h
      · exact real_ne_ordinary hf he hs hv h.1 h.2
      · exact real_ne_ordinary hf ((realEdgeGraph G).symm he) hs hv h.2 h.1
  have real_double (r : (realEdgeGraph G).edgeSet) (v : V) (hv : Suppressed G v) :
      contractedEnds (.real r) ≠ contractedEnds (.double v hv) := by
    obtain ⟨e,he⟩ := r
    induction e using Sym2.ind with
    | h x y =>
      intro eq
      rcases Sym2.eq_iff.1 eq with h|h
      · exact real_ne_double hf he hv h.1 h.2
      · exact real_ne_double hf ((realEdgeGraph G).symm he) hv h.2 h.1
  rintro (r|⟨s,v,hs,hv,hd,hk⟩|⟨v,hv⟩) (r'|⟨t,w,ht,hw,hd',hk'⟩|⟨w,hw⟩) h
  · rename_i r r'
    obtain ⟨a,ha⟩ := r
    obtain ⟨b,hb⟩ := r'
    induction a using Sym2.ind with
    | h x y =>
      induction b using Sym2.ind with
      | h z w =>
        apply congrArg ContractedEdge.real (Subtype.ext ?_)
        rcases Sym2.eq_iff.1 h with h|h
        · exact real_pair_eq hf ha hb h.1 h.2
        · exact (real_pair_eq hf ha ((realEdgeGraph G).symm hb) h.1 h.2).trans Sym2.eq_swap
  · exact (real_ordinary _ _ _ _ _ _ _ h).elim
  · exact (real_double _ _ _ h).elim
  · exact (real_ordinary _ _ _ _ _ _ _ h.symm).elim
  · rcases Sym2.eq_iff.1 h with hh|hh
    · obtain rfl := Sum.inl.inj hh.1
      obtain rfl := Sum.inr.inj hh.2
      rfl
    · cases hh.1
  · rcases Sym2.eq_iff.1 h with hh|hh <;> cases hh.2
  · exact (real_double _ _ _ h.symm).elim
  · rcases Sym2.eq_iff.1 h with hh|hh
    · cases hh.2
    · cases hh.1
  · have high {s : Finset V} (hm : s ∈ trianglesAt G v)
        {t : Finset V} (ht : t ∈ trianglesAt G w) (h : s = t) : v = w := by
      subst t
      obtain ⟨hs,hvs⟩ := mem_trianglesAt.1 hm
      exact triangle_high_unique hlo hs hvs (mem_trianglesAt.1 ht).2
        (by have := hv.1; omega) (by have := hw.1; omega)
    rcases Sym2.eq_iff.1 h with hh|hh
    · obtain rfl := high (suppressed_members hv).1 (suppressed_members hw).1 (Sum.inl.inj hh.1)
      rfl
    · obtain rfl := high (suppressed_members hv).1 (suppressed_members hw).2 (Sum.inl.inj hh.1)
      rfl

end Erdos64.HighEvenGirth
