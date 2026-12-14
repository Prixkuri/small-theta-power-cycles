import Erdos64.GraphReduction

namespace Erdos64.HighEvenGirth

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Incidence at one retained block, keeping distinct parallel edge labels. -/
abbrev ContractedIncidence (G : SimpleGraph V) [DecidableRel G.Adj] (b : Finset V ⊕ V) :=
  {e : ContractedEdge G // b ∈ contractedEnds e}

private noncomputable def cornerIncidence (hf : ¬HasCycleLength G 4)
    {s : Finset V} (hs : G.IsNClique 3 s) (x : s) : ContractedIncidence G (.inl s) := by
  classical
  by_cases hd : G.degree x.val = 3
  · let hy := low_corner_unique_real_neighbor hf hd hs x.property
    let e : (realEdgeGraph G).edgeSet := ⟨s(x.val,hy.choose),hy.choose_spec.1⟩
    refine ⟨.real e, ?_⟩
    exact Sym2.mem_iff.mpr (Or.inl ((triangleBlock_eq_inl_iff hf).2 ⟨hd,hs,x.property⟩).symm)
  · by_cases hsup : Suppressed G x.val
    · refine ⟨.double x.val hsup, ?_⟩
      have hmem := mem_trianglesAt.mpr ⟨hs,x.property⟩
      rw [(doublePetals_spec hsup).2, Finset.mem_insert,Finset.mem_singleton] at hmem
      exact Sym2.mem_iff.mpr (hmem.imp (congrArg Sum.inl) (congrArg Sum.inl))
    · exact ⟨.ordinary s x.val hs x.property hd hsup, Sym2.mem_mk_left ..⟩

private theorem corner_injective (hf : ¬HasCycleLength G 4) {s : Finset V}
    (hs : G.IsNClique 3 s)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) :
    Function.Injective (cornerIncidence hf hs) := by
  classical
  intro x y he
  have he' := congrArg Subtype.val he
  by_cases hx : G.degree x.val = 3 <;> by_cases hy : G.degree y.val = 3
  · let wx := low_corner_unique_real_neighbor hf hx hs x.property
    let wy := low_corner_unique_real_neighbor hf hy hs y.property
    have heq : s(x.val,wx.choose) = s(y.val,wy.choose) := by
      simpa only [cornerIncidence,hx,hy,↓reduceDIte,ContractedEdge.real.injEq,Subtype.mk.injEq]
        using he'
    rcases Sym2.eq_iff.mp heq with hh|hh
    · exact Subtype.ext hh.1
    · exact False.elim (wx.choose_spec.1.2 ⟨s,hs,x.property,hh.2 ▸ y.property⟩)
  · by_cases hy' : Suppressed G y.val <;> simp [cornerIncidence,hx,hy,hy'] at he'
  · by_cases hx' : Suppressed G x.val <;> simp [cornerIncidence,hx,hy,hx'] at he'
  · exact Subtype.ext (triangle_high_unique hlo hs x.property y.property hx hy)

theorem three_le_triangle_incidence (hf : ¬HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3)
    {s : Finset V} (hs : G.IsNClique 3 s) :
    3 ≤ Nat.card (ContractedIncidence G (.inl s)) := by
  have h := Nat.card_le_card_of_injective _ (corner_injective hf hs hlo)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe,hs.card_eq] using h

private def realAtAnchor {v : V} (hb : triangleBlock G v = .inr v)
    (w : (realEdgeGraph G).neighborSet v) : ContractedIncidence G (.inr v) :=
  ⟨.real ⟨s(v,w.val),w.property⟩,Sym2.mem_iff.mpr (.inl hb.symm)⟩

private theorem realAtAnchor_injective {v : V} (hb : triangleBlock G v = .inr v) :
    Function.Injective (realAtAnchor hb) := by
  intro x y he
  exact Subtype.ext (by simpa only [realAtAnchor,Subtype.mk.injEq,ContractedEdge.real.injEq,
    Sym2.congr_right] using he)

private theorem anchor_real_cases {v : V} {e : (realEdgeGraph G).edgeSet}
    (he : Sum.inr v ∈ contractedEnds (.real e)) :
    ∃ w : (realEdgeGraph G).neighborSet v, e.val = s(v,w.val) := by
  obtain ⟨ee,hh⟩ := e
  induction ee using Sym2.ind with
  | h x y =>
    rcases Sym2.mem_iff.mp he with ha|ha
    · obtain rfl := (triangleBlock_eq_inr_iff.1 ha.symm).1
      exact ⟨⟨y,hh⟩,rfl⟩
    · obtain rfl := (triangleBlock_eq_inr_iff.1 ha.symm).1
      exact ⟨⟨x,(realEdgeGraph G).symm hh⟩,Sym2.eq_swap⟩

private def anchorIncidence {v : V} (hb : triangleBlock G v = .inr v)
    (hk : ¬Suppressed G v)
    (w : (realEdgeGraph G).neighborSet v ⊕ (trianglesAt G v)) : ContractedIncidence G (.inr v) :=
  match w with
  | .inl x => realAtAnchor hb x
  | .inr t =>
    let ht := mem_trianglesAt.mp t.property
    ⟨.ordinary t.val v ht.1 ht.2 (fun hd => (triangleBlock_eq_inr_iff.1 hb).2 ⟨hd,t.val,ht⟩) hk,
      Sym2.mem_mk_right ..⟩

private theorem anchorIncidence_bijective {v : V} (hb : triangleBlock G v = .inr v)
    (hk : ¬Suppressed G v) : Function.Bijective (anchorIncidence hb hk) := by
  constructor
  · rintro (w|s) (u|t) h
    · exact congrArg Sum.inl (realAtAnchor_injective hb h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subtype.ext (by simpa [anchorIncidence] using h))
  · rintro ⟨(r|⟨s,u,hs,hu,hd,hk'⟩|⟨u,hs⟩),hr⟩
    · obtain ⟨w,hw⟩ := anchor_real_cases hr
      exact ⟨.inl w,Subtype.ext (congrArg ContractedEdge.real (Subtype.ext hw.symm))⟩
    · obtain h|h := Sym2.mem_iff.mp hr
      · cases h
      · obtain rfl := Sum.inr.inj h
        exact ⟨.inr ⟨s,mem_trianglesAt.mpr ⟨hs,hu⟩⟩,rfl⟩
    · obtain h|h := Sym2.mem_iff.mp hr <;> cases h

/-- Incidence at a retained anchor consists of the remaining real neighbours
and one virtual edge for each original triangle through the anchor. -/
theorem anchor_incidence_card {v : V} (hb : triangleBlock G v = .inr v)
    (hk : ¬Suppressed G v) :
    Nat.card (ContractedIncidence G (.inr v)) =
      Nat.card ((realEdgeGraph G).neighborSet v) + (trianglesAt G v).card := by
  classical
  have h := (Nat.card_congr (Equiv.ofBijective _ (anchorIncidence_bijective hb hk))).symm
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe] using h

private theorem partition_neighbors (hf : ¬HasCycleLength G 4) (v : V) :
    G.degree v = Nat.card ((realEdgeGraph G).neighborSet v) + 2 * (trianglesAt G v).card := by
  classical
  let R := (realEdgeGraph G).neighborFinset v
  let T := (trianglesAt G v).biUnion (fun s => s.erase v)
  have hRT : Disjoint R T := by
    apply Finset.disjoint_left.mpr
    intro w hw hr
    obtain ⟨s,hs,hws⟩ := Finset.mem_biUnion.mp hr
    exact ((mem_neighborFinset _ _ _).mp hw : RealAdj G v w).2
      ⟨s,(mem_trianglesAt.mp hs).1,(mem_trianglesAt.mp hs).2,(Finset.mem_erase.mp hws).2⟩
  have cover : G.neighborFinset v = R ∪ T := by
    ext w
    simp only [Finset.mem_union,mem_neighborFinset,R,T,Finset.mem_biUnion,mem_trianglesAt,
      Finset.mem_erase]
    change G.Adj v w ↔ RealAdj G v w ∨ _
    constructor
    · intro h
      by_cases hr : RealAdj G v w
      · exact Or.inl hr
      · have ht : ∃ s : Finset V, G.IsNClique 3 s ∧ v ∈ s ∧ w ∈ s :=
          Classical.byContradiction fun hn => hr ⟨h,hn⟩
        obtain ⟨s,hs,hv,hw⟩ := ht
        exact Or.inr ⟨s,⟨hs,hv⟩,h.ne.symm,hw⟩
    · rintro (h|⟨s,⟨hs,hv⟩,hn,hw⟩)
      · exact h.1
      · exact hs.isClique hv hw hn.symm
  have ht : T.card = (trianglesAt G v).card * 2 := by
    rw [Finset.card_biUnion]
    · apply Eq.trans (Finset.sum_congr rfl (g := fun _ => 2) ?_) (by simp)
      intro s hs
      obtain ⟨ht,hv⟩ := mem_trianglesAt.mp hs
      rw [Finset.card_erase_of_mem hv,ht.card_eq]
    · intro s hs t ht hn
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      obtain ⟨hws,hwv⟩ := Finset.mem_erase.mp hw
      exact hn (triangle_eq_of_shared_edge hf (mem_trianglesAt.mp hs).1 (mem_trianglesAt.mp ht).1
        hws hwv (mem_trianglesAt.mp hs).2 (Finset.mem_erase.mp hw').2 (mem_trianglesAt.mp ht).2)
  calc
    G.degree v = (R ∪ T).card := congrArg Finset.card cover
    _ = _ := by rw [Finset.card_union_of_disjoint hRT,ht,Nat.mul_comm]; simp only [R, card_neighborFinset_eq_degree, Nat.card_eq_fintype_card,card_neighborSet_eq_degree]

theorem anchor_of_degree_three_card {v : V} (hb : triangleBlock G v = .inr v)
    (hf : ¬HasCycleLength G 4) (hd : G.degree v = 3) :
    Nat.card (ContractedIncidence G (.inr v)) = 3 := by
  have hz : trianglesAt G v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun s hs => (triangleBlock_eq_inr_iff.1 hb).2 ⟨hd,s,mem_trianglesAt.mp hs⟩)
  have hk : ¬ Suppressed G v := fun h => by have := h.1; omega
  rw [anchor_incidence_card hb hk,hz,Finset.card_empty,Nat.add_zero]
  have h := partition_neighbors hf v
  simpa [hz,hd] using h.symm

theorem three_le_contracted_incidence (hf : ¬HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3)
    (hd : ∀ v, 3 ≤ G.degree v) (b : contractedVertices G) :
    3 ≤ Nat.card (ContractedIncidence G b.val) := by
  classical
  obtain ⟨z,_,hz⟩ := Finset.mem_image.mp b.property
  cases hb : b.val with
  | inl s => exact three_le_triangle_incidence hf hlo (contractedOwner_inl_spec hf z (hz.trans hb)).1
  | inr v =>
    obtain ⟨rfl,hk⟩ := contractedOwner_inr_spec z (hz.trans hb)
    have hblock : triangleBlock G z = .inr z := by simpa [contractedOwner,hk] using hz.trans hb
    rw [anchor_incidence_card hblock hk]
    by_cases h3 : G.degree z = 3
    · rw [← anchor_incidence_card hblock hk, anchor_of_degree_three_card hblock hf h3]
    · have hd' := hd z
      have hp := partition_neighbors hf z
      unfold Suppressed at hk
      omega

theorem contracted_handshake (hf : ¬HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) :
    ∑ b : contractedVertices G, Nat.card (ContractedIncidence G b.val) =
      2 * Nat.card (ContractedEdge G) := by
  classical
  letI := Fintype.ofFinite (ContractedEdge G)
  have hc (b : contractedVertices G) : Nat.card (ContractedIncidence G b.val) =
      ∑ e : ContractedEdge G, if b.val ∈ contractedEnds e then 1 else 0 := by
    simp [ContractedIncidence, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he (e : ContractedEdge G) :
      (∑ b : contractedVertices G, if b.val ∈ contractedEnds e then 1 else 0) = 2 := by
    let f : {b : contractedVertices G // b.val ∈ contractedEnds e} →
        {b // b ∈ (contractedEnds e).toFinset} := fun b => ⟨b.val.val,Sym2.mem_toFinset.mpr b.property⟩
    have hb : Function.Bijective f := by
      constructor
      · exact fun x y h => Subtype.ext (Subtype.ext (congrArg (fun q : {b // b ∈ (contractedEnds e).toFinset} => q.val) h))
      · rintro ⟨b,hb⟩
        have hm := Sym2.mem_toFinset.mp hb
        exact ⟨⟨⟨b,contractedEnds_mem hf hlo e hm⟩,hm⟩,rfl⟩
    have h := Fintype.card_congr (Equiv.ofBijective f hb)
    rw [Fintype.card_coe,Sym2.card_toFinset_of_not_isDiag _ (contractedEnds_not_isDiag hf e)] at h
    simpa [Fintype.card_subtype] using h
  simp_rw [hc]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : ContractedEdge G, 2 := Finset.sum_congr rfl (fun e _ => he e)
    _ = _ := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

theorem contracted_edge_card_lower (hf : ¬HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3)
    (hd : ∀ v, 3 ≤ G.degree v) :
    Fintype.card V ≤ 2 * Nat.card (ContractedEdge G) := by
  calc
    Fintype.card V ≤ 3 * (contractedVertices G).card := card_le_three_mul_contracted hf
    _ = ∑ _ : contractedVertices G, 3 := by simp [Nat.mul_comm]
    _ ≤ _ := (Finset.sum_le_sum fun b _ => three_le_contracted_incidence hf hlo hd b).trans_eq
      (contracted_handshake hf hlo)

private def Inside (G : SimpleGraph V) (s : Finset V) (r : G.edgeSet) : Prop :=
  ∃ x y : V, x ∈ s ∧ y ∈ s ∧ r.val = s(x,y)

private noncomputable def triangleRep {s : Finset V} (hs : G.IsNClique 3 s) :
    {r : G.edgeSet // Inside G s r} := by
  classical
  have hr : ∃ r : G.edgeSet, Inside G s r := by
    obtain ⟨x,y,z,hxy,_,_,he⟩ := is3Clique_iff.mp hs
    exact ⟨⟨s(x,y),hxy⟩,x,y,by simp [he],by simp [he],rfl⟩
  exact ⟨hr.choose,hr.choose_spec⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem same_triangle {r : G.edgeSet} {s t : Finset V} (hf : ¬HasCycleLength G 4)
    (hs : G.IsNClique 3 s) (ht : G.IsNClique 3 t) (hrs : Inside G s r) (hrt : Inside G t r) :
    s = t := by
  obtain ⟨a,b,has,hbs,hab⟩ := hrs
  obtain ⟨c,d,hct,hdt,hcd⟩ := hrt
  have hne : a ≠ b := by
    have hr := r.property
    rw [hab] at hr
    exact (G.mem_edgeSet.mp hr).ne
  rcases Sym2.eq_iff.mp (hab.symm.trans hcd) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact triangle_eq_of_shared_edge hf hs ht hne has hbs hct hdt
  · exact triangle_eq_of_shared_edge hf hs ht hne has hbs hdt hct

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem real_not_inside (r : (realEdgeGraph G).edgeSet) {s : Finset V}
    (hs : G.IsNClique 3 s) {r' : G.edgeSet} (he : r.val = r'.val) : ¬Inside G s r' := by
  rintro ⟨x,y,hx,hy,hxy⟩
  have h := r.property
  rw [he,hxy] at h
  exact ((realEdgeGraph G).mem_edgeSet.mp h).2 ⟨s,hs,hx,hy⟩

private theorem double_tri {u : V} (h : Suppressed G u) :
    G.IsNClique 3 (doublePetals h).1 ∧ u ∈ (doublePetals h).1 := by
  apply mem_trianglesAt.mp
  rw [(doublePetals_spec h).2]
  exact Finset.mem_insert_self ..

private noncomputable def edgeRep : ContractedEdge G → G.edgeSet
  | .real r => ⟨r.val, SimpleGraph.edgeSet_mono (show realEdgeGraph G ≤ G from fun _ _ h => h.1) r.property⟩
  | .ordinary _ _ hs .. => (triangleRep hs).val
  | .double _ h => (triangleRep (double_tri h).1).val

private theorem edgeRep_injective (hf : ¬HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) :
    Function.Injective (edgeRep (G := G)) := by
  classical
  have inside {s t : Finset V} (hs : G.IsNClique 3 s) (ht : G.IsNClique 3 t)
      (he : (triangleRep hs).val = (triangleRep ht).val) : s = t :=
    same_triangle hf hs ht (triangleRep hs).property (he ▸ (triangleRep ht).property)
  have miss (r : (realEdgeGraph G).edgeSet) {t : Finset V} (ht : G.IsNClique 3 t)
      (he : edgeRep (.real r) = (triangleRep ht).val) : False :=
    real_not_inside r ht (congrArg Subtype.val he) (triangleRep ht).property
  rintro (⟨r⟩|⟨s,v,hs,hv,hd,hk⟩|⟨v,hv⟩) (⟨r'⟩|⟨t,w,ht,hw,hd',hk'⟩|⟨w,hw⟩) he
  · exact congrArg ContractedEdge.real (Subtype.ext (congrArg (fun z : G.edgeSet => z.val) he))
  · exact (miss r ht he).elim
  · exact (miss r (double_tri hw).1 he).elim
  · exact (miss r' hs he.symm).elim
  · obtain rfl := inside hs ht he
    obtain rfl := triangle_high_unique hlo hs hv hw hd hd'
    rfl
  · have h := inside hs (double_tri hw).1 he
    have hne : G.degree w ≠ 3 := by have := hw.1; omega
    obtain rfl := triangle_high_unique hlo hs hv (h ▸ (double_tri hw).2) hd hne
    exact (hk hw).elim
  · exact (miss r' (double_tri hv).1 he.symm).elim
  · have h := inside ht (double_tri hv).1 he.symm
    have hne : G.degree v ≠ 3 := by have := hv.1; omega
    obtain rfl := triangle_high_unique hlo ht hw (h ▸ (double_tri hv).2) hd' hne
    exact (hk' hv).elim
  · have h := inside (double_tri hv).1 (double_tri hw).1 he
    have hne : G.degree w ≠ 3 := by have := hw.1; omega
    have hne' : G.degree v ≠ 3 := by have := hv.1; omega
    obtain rfl := triangle_high_unique hlo (double_tri hv).1 (double_tri hv).2
      (h ▸ (double_tri hw).2) hne' hne
    rfl

theorem contracted_edge_card_upper (hf : ¬HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) :
    Nat.card (ContractedEdge G) ≤ 3 * Fintype.card V := by
  classical
  let X := (v : {x : V // G.degree x = 3}) × G.neighborSet v.val
  let f (x : X) : G.edgeSet := ⟨s(x.1.val,x.2.val),x.2.property⟩
  have surj : Function.Surjective f := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | h x y =>
      rcases hlo (G.mem_edgeSet.mp he) with hx|hy
      · exact ⟨⟨⟨x,hx⟩,⟨y,he⟩⟩,rfl⟩
      · exact ⟨⟨⟨y,hy⟩,⟨x,(G.mem_edgeSet.mp he).symm⟩⟩,Subtype.ext Sym2.eq_swap⟩
  calc
    Nat.card (ContractedEdge G) ≤ Nat.card G.edgeSet :=
      Nat.card_le_card_of_injective _ (edgeRep_injective hf hlo)
    _ ≤ Nat.card X := Nat.card_le_card_of_surjective f surj
    _ = Fintype.card {x : V // G.degree x = 3} * 3 := by
      rw [Nat.card_eq_fintype_card,show Fintype.card X = _ from Fintype.card_sigma]
      have hc (v : {x : V // G.degree x = 3}) : Fintype.card (G.neighborSet v.val) = 3 := (G.card_neighborSet_eq_degree _).trans v.property
      simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    _ ≤ 3 * Fintype.card V := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Fintype.card_le_of_injective _ Subtype.val_injective)

end Erdos64.HighEvenGirth
