import Erdos64.BipartiteSelection
import Erdos64.OrdinaryGirth
import Erdos64.OddCycles
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace Erdos64.ShortCycleReductions

open SimpleGraph

universe u

variable {V : Type u} (G : SimpleGraph V)

private noncomputable def internalDegree (s : Finset V) (v : V) : ℕ := by
  classical
  exact (s.filter (G.Adj v)).card

private theorem internalDegree_mono {s t : Finset V} (h : s ⊆ t) (v : V) :
    internalDegree G s v ≤ internalDegree G t v := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter (G.Adj v) h)

private theorem internalDegree_erase_of_not_adj (s : Finset V) (v w : V) [DecidableEq V]
    (h : ¬ G.Adj v w) : internalDegree G (s.erase w) v = internalDegree G s v := by
  classical
  unfold internalDegree
  rw [Finset.filter_erase]
  rw [Finset.erase_eq_of_notMem (fun he => h (Finset.mem_filter.mp he).2)]

private theorem internalDegree_eq_ncard (s : Finset V) (v : (s : Set V)) :
    internalDegree G s v = Nat.card ((G.induce (s : Set V)).neighborSet v) := by
  classical
  let e : ((G.induce (s : Set V)).neighborSet v) ≃ {w // w ∈ s.filter (G.Adj v)} :=
    { toFun := fun w => ⟨w.val.val, Finset.mem_filter.mpr ⟨w.val.property, w.property⟩⟩
      invFun := fun w => ⟨⟨w.val, (Finset.mem_filter.mp w.property).1⟩,
        (Finset.mem_filter.mp w.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

private theorem peel_low_degree (s : Finset V) (t : Finset V) (ht : t ⊆ s)
    (hmin : ∀ v ∈ t, 2 ≤ internalDegree G t v) :
    ∃ r ⊆ s, t ⊆ r ∧ (∀ v ∈ r, 2 ≤ internalDegree G r v) ∧
      (r.filter (fun v => internalDegree G r v < 3)).card ≤
        (s.filter (fun v => internalDegree G s v < 3)).card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hgood : ∀ v ∈ s, 2 ≤ internalDegree G s v
    · exact ⟨s, Finset.Subset.rfl, ht, hgood, le_rfl⟩
    push_neg at hgood
    obtain ⟨x, hx, hd⟩ := hgood
    have hxt : x ∉ t := fun h => (not_lt_of_ge ((hmin x h).trans (internalDegree_mono G ht x))) hd
    have hts : t ⊆ s.erase x := fun v hv =>
      Finset.mem_erase.mpr ⟨fun he => hxt (he ▸ hv), ht hv⟩
    obtain ⟨r, hr, htr, hdeg, hcard⟩ := ih (s.erase x) (Finset.erase_ssubset hx) hts
    refine ⟨r, hr.trans (Finset.erase_subset _ _), htr, hdeg, hcard.trans ?_⟩
    let old := s.filter (fun v => internalDegree G s v < 3)
    let new := (s.erase x).filter (fun v => internalDegree G (s.erase x) v < 3)
    have hxo : x ∈ old := Finset.mem_filter.mpr ⟨hx, hd.trans (by decide)⟩
    have hadj {v w : V} (hv : v ∈ s) (hw : w ∈ s)
        (hev : G.Adj x v) (hew : G.Adj x w) : v = w := by
      by_contra hne
      have hsub : ({v, w} : Finset V) ⊆ s.filter (G.Adj x) := by
        simp [Finset.insert_subset_iff, hv, hw, hev, hew]
      have htwo : 2 ≤ internalDegree G s x := by
        simpa [internalDegree, Finset.card_pair hne] using Finset.card_le_card hsub
      omega
    let f (v : V) := if v ∈ old then v else x
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro v _
      change f v ∈ old
      by_cases ho : v ∈ old
      · rw [show f v = v from if_pos ho]
        exact ho
      · rw [show f v = x from if_neg ho]
        exact hxo
    · intro v hv w hw he
      have hnew (a : V) (ha : a ∈ new) (ho : a ∉ old) : G.Adj x a := by
        obtain ⟨ha', hn⟩ := Finset.mem_filter.mp ha
        have hs := (Finset.mem_erase.mp ha').2
        have hb : 3 ≤ internalDegree G s a := by
          by_contra! h
          exact ho (Finset.mem_filter.mpr ⟨hs, h⟩)
        by_contra hc
        have hn' := internalDegree_erase_of_not_adj G s a x (fun h => hc h.symm)
        omega
      have hv' := Finset.mem_erase.mp (Finset.mem_filter.mp hv).1
      have hw' := Finset.mem_erase.mp (Finset.mem_filter.mp hw).1
      by_cases hvO : v ∈ old <;> by_cases hwO : w ∈ old
      · simpa [f, hvO, hwO] using he
      · exact (hv'.1 (by simpa [f, hvO, hwO] using he)).elim
      · exact (hw'.1 (by simpa [f, hvO, hwO] using he.symm)).elim
      · exact hadj hv'.2 hw'.2 (hnew v hv hvO) (hnew w hw hwO)

private theorem smaller_of_colored_core [Fintype V] (c : G.Coloring (Fin 2)) (hV : Nonempty V)
    (hmin : ∀ v, 2 ≤ Nat.card (G.neighborSet v))
    (hlow : Nat.card {v : V // Nat.card (G.neighborSet v) < 3} ≤ 3)
    (hG : ¬ HasPowerCycle G) :
    ∃ (W : Type u) (_ : Fintype W) (J : SimpleGraph W), Nonempty W ∧
      (¬ HasPowerCycle J) ∧ (∀ w, 3 ≤ Nat.card (J.neighborSet w)) ∧
      Nat.card W < Nat.card V := by
  classical
  let A := c.colorClass 0
  let B : Set V := Aᶜ
  let σ := Equiv.Set.sumCompl A
  let K := G.comap σ.toEmbedding
  let e : K ≃g G := SimpleGraph.Iso.comap σ G
  have hcolor (b : B) : c b.val = 1 := by
    have hn : c b.val ≠ 0 := b.property
    have he : c b.val = 0 ∨ c b.val = 1 := by
      generalize c b.val = i
      fin_cases i <;> decide
    exact he.resolve_left hn
  have hleft (a a' : A) : ¬ K.Adj (.inl a) (.inl a') :=
    c.not_adj_of_mem_colorClass a.property a'.property
  have hright (b b' : B) : ¬ K.Adj (.inr b) (.inr b') := fun h =>
    c.valid (show G.Adj b.val b'.val from h) ((hcolor b).trans (hcolor b').symm)
  have hdegree (v : A ⊕ B) : K.degree v = Nat.card (G.neighborSet (σ v)) := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (e.mapNeighborSet v)
  have hn (v : A ⊕ B) : 2 ≤ K.degree v := hdegree v ▸ hmin (σ v)
  letI : Nonempty (A ⊕ B) := hV.map σ.symm
  obtain ⟨v, w, hvw⟩ : ∃ v w, K.Adj v w := by
    let v : A ⊕ B := Classical.choice inferInstance
    have hh : (K.neighborFinset v).Nonempty := Finset.card_pos.mp (by
      rw [card_neighborFinset_eq_degree]
      exact (by decide : 0 < 2).trans_le (hn v))
    obtain ⟨w, hw⟩ := hh
    exact ⟨v, w, (K.mem_neighborFinset v w).mp hw⟩
  have ⟨hA, hB⟩ : Nonempty A ∧ Nonempty B := by
    rcases v with a | b <;> rcases w with a' | b'
    · exact (hleft a a' hvw).elim
    · exact ⟨⟨a⟩, ⟨b'⟩⟩
    · exact ⟨⟨a'⟩, ⟨b⟩⟩
    · exact (hright b b' hvw).elim
  letI := hA
  letI := hB
  have hK : ¬ HasPowerCycle K := by
    rintro ⟨k, hk, v, p, hp, hl⟩
    exact hG ⟨k, hk, e v, p.map e.toHom, hp.map e.injective, by simpa using hl⟩
  have hf : (Finset.univ.filter (fun v : A ⊕ B => K.degree v = 2)).card ≤ 3 := by
    let f (v : {v : A ⊕ B // v ∈ Finset.univ.filter (fun v => K.degree v = 2)}) :
        {v : V // Nat.card (G.neighborSet v) < 3} := ⟨σ v.val, by
      rw [← hdegree]
      exact lt_of_eq_of_lt (Finset.mem_filter.mp v.property).2 (by decide)⟩
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      have he := congrArg Subtype.val h
      exact σ.injective he
    have hc := Nat.card_le_card_of_injective f hf
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    exact hc.trans hlow
  simp only [Finset.card_filter, Fintype.sum_sum_type] at hf
  have hd : (Finset.univ.filter (fun a : A => K.degree (.inl a) = 2)).card +
      (Finset.univ.filter (fun b : B => K.degree (.inr b) = 2)).card ≤ 3 := by
    simpa only [Finset.card_filter] using hf
  obtain ⟨W, inst, J, hW, hJ, hm, hsize⟩ :=
    smaller_graph_of_bipartite_core K hleft hright hn hd hK
  rw [← Nat.card_sum, Nat.card_congr σ] at hsize
  exact ⟨W, inst, J, hW, hJ, hm, hsize⟩

/-- Theorem 6.8, including the initial deletion of leaves and isolated vertices. -/
theorem bipartite_powerCycle_or_smaller_graph [Fintype V] (hcolor : G.IsBipartite)
    (hcyclic : ¬ G.IsAcyclic) (hlow : Nat.card {v : V // Nat.card (G.neighborSet v) < 3} ≤ 3) :
    HasPowerCycle G ∨
      ∃ (W : Type u) (_ : Fintype W) (J : SimpleGraph W), Nonempty W ∧
        (¬ HasPowerCycle J) ∧ (∀ w, 3 ≤ Nat.card (J.neighborSet w)) ∧
        Nat.card W < Nat.card V := by
  classical
  by_cases hG : HasPowerCycle G
  · exact Or.inl hG
  right
  obtain ⟨c⟩ := hcolor
  have hcycle : ∃ (v : V) (p : G.Walk v v), p.IsCycle := by
    by_contra! h
    exact hcyclic (fun _ p => h _ p)
  obtain ⟨v, p, hp⟩ := hcycle
  let t := p.support.toFinset
  have ht : ∀ w ∈ t, 2 ≤ internalDegree G t w := by
    intro w hw
    rw [← hp.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hw)]
    have hsub : p.toSubgraph.neighborSet w ⊆ (t.filter (G.Adj w) : Set V) := by
      intro z hz
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (p.mem_support_of_adj_toSubgraph (p.toSubgraph.symm hz)),
          p.toSubgraph.adj_sub hz⟩
    unfold internalDegree
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub
  obtain ⟨r, _, htr, hmin, hr⟩ := peel_low_degree G Finset.univ t (Finset.subset_univ _) ht
  let R : Set V := r
  let K := G.induce R
  let e := SimpleGraph.Embedding.induce (G := G) R
  have hR : Nonempty R := ⟨⟨v, htr (List.mem_toFinset.mpr p.start_mem_support)⟩⟩
  have hK : ¬ HasPowerCycle K := by
    rintro ⟨k, hk, w, q, hq, hl⟩
    exact hG ⟨k, hk, w.val, q.map e.toHom, hq.map e.injective, by simpa using hl⟩
  have hbound : (Finset.univ.filter (fun w => internalDegree G Finset.univ w < 3)).card ≤ 3 := by
    let f (w : {w : V // w ∈ Finset.univ.filter (fun w => internalDegree G Finset.univ w < 3)}) :
        {w : V // Nat.card (G.neighborSet w) < 3} := ⟨w.val, by
      rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, ← card_neighborFinset_eq_degree,
        neighborFinset_eq_filter]
      exact (Finset.mem_filter.mp w.property).2⟩
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      have he := congrArg Subtype.val h
      exact he
    have hc := Nat.card_le_card_of_injective f hf
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    exact hc.trans hlow
  have hlowK : Nat.card {w : R // Nat.card (K.neighborSet w) < 3} ≤ 3 := by
    let f (w : {w : R // Nat.card (K.neighborSet w) < 3}) :
        {w : V // w ∈ r.filter (fun w => internalDegree G r w < 3)} := ⟨w.val.val,
      Finset.mem_filter.mpr ⟨w.val.property, internalDegree_eq_ncard G r w.val ▸ w.property⟩⟩
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      have he := congrArg Subtype.val h
      exact he
    have hc := Nat.card_le_card_of_injective f hf
    rw [Nat.card_eq_fintype_card (α := {w : V // w ∈ _}), Fintype.card_coe] at hc
    exact hc.trans (hr.trans hbound)
  obtain ⟨W, inst, J, hW, hJ, hm, hs⟩ := smaller_of_colored_core K (c.comp e.toHom) hR
    (fun w => internalDegree_eq_ncard G r w ▸ hmin w.val w.property) hlowK hK
  exact ⟨W, inst, J, hW, hJ, hm, hs.trans_le
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)⟩

/-- Minimality is taken among all nonempty finite simple graphs of minimum degree three. -/
def IsOrderMinimalCounterexample (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ (¬ HasPowerCycle G) ∧ (∀ v, 3 ≤ Nat.card (G.neighborSet v)) ∧
    ∀ (W : Type u) [Fintype W] (J : SimpleGraph W), Nonempty W →
      (∀ w, 3 ≤ Nat.card (J.neighborSet w)) → Nat.card W < Nat.card V → HasPowerCycle J

/-- A cyclic bipartite subgraph of an order-minimal counterexample has at least four low-degree vertices. -/
theorem four_low_degree_of_bipartite_subgraph [Finite V] {W : Type u} [Fintype W] (H : SimpleGraph W)
    (f : H →g G) (hf : Function.Injective f) (hG : IsOrderMinimalCounterexample G)
    (hcolor : H.IsBipartite) (hcyclic : ¬ H.IsAcyclic) :
    4 ≤ Nat.card {w : W // Nat.card (H.neighborSet w) < 3} := by
  by_contra! h
  rcases bipartite_powerCycle_or_smaller_graph H hcolor hcyclic (by omega) with hH | hH
  · obtain ⟨k, hk, v, p, hp, hl⟩ := hH
    exact hG.2.1 ⟨k, hk, f v, p.map f, hp.map hf, by simpa using hl⟩
  · obtain ⟨X, inst, J, hX, hJ, hm, hs⟩ := hH
    letI := inst
    exact hJ (hG.2.2.2 X J hX hm (hs.trans_le (Nat.card_le_card_of_injective f hf)))

/-- The strict neighbourhood inequality in §6.8. The set on the right is the union of
the neighbourhoods of vertices in the independent set. -/
theorem independent_ncard_lt_neighborhood [Fintype V] (hG : IsOrderMinimalCounterexample G)
    {I : Set V} (hI : G.IsIndepSet I) (hne : I.Nonempty) :
    I.ncard < (⋃ v ∈ I, G.neighborSet v).ncard := by
  classical
  let R : Set V := ⋃ v ∈ I, G.neighborSet v
  change Nat.card I < Nat.card R
  by_contra! horder
  have hdisj : ∀ a ∈ R, a ∉ I := by
    intro a ha haI
    obtain ⟨b, hb, hab⟩ : ∃ b ∈ I, G.Adj b a := by
      simpa only [R, Set.mem_iUnion, mem_neighborSet, exists_prop] using ha
    exact hI hb haI hab.ne hab
  let f : R ⊕ I → V := Sum.elim Subtype.val Subtype.val
  have hf : Function.Injective f := by
    rintro (a | b) (a' | b') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change a.val = b'.val at h
      exact (hdisj a.val a.property (h.symm ▸ b'.property)).elim
    · change b.val = a'.val at h
      exact (hdisj a'.val a'.property (h ▸ b.property)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  let K := G.comap f
  let e : K →g G := ⟨f, fun h => h⟩
  have hright (b b' : I) : ¬ K.Adj (.inr b) (.inr b') := fun h =>
    hI b.property b'.property (show G.Adj b.val b'.val from h).ne h
  have hdeg (b : I) : 3 ≤ K.degree (.inr b) := by
    let g (w : G.neighborSet b.val) : K.neighborSet (.inr b) :=
      ⟨.inl ⟨w.val, by
        simpa only [R, Set.mem_iUnion, mem_neighborSet, exists_prop] using
          (show ∃ a ∈ I, G.Adj a w.val from ⟨b.val, b.property, w.property⟩)⟩, w.property⟩
    have hg (w : G.neighborSet b.val) : f (g w).val = w.val := rfl
    have hgi : Function.Injective g := by
      intro w w' he
      apply Subtype.ext
      rw [← hg w, ← hg w', he]
    have hc := Nat.card_le_card_of_injective g hgi
    rw [Nat.card_eq_fintype_card (α := K.neighborSet _), card_neighborSet_eq_degree] at hc
    exact (hG.2.2.1 b.val).trans hc
  obtain ⟨b, hb⟩ := hne
  have hp : 0 < Nat.card (G.neighborSet b) := (by decide : 0 < 3).trans_le (hG.2.2.1 b)
  obtain ⟨w⟩ := Nat.card_pos_iff.mp hp |>.1
  let special : R := ⟨w.val, by
    simpa only [R, Set.mem_iUnion, mem_neighborSet, exists_prop] using
      (show ∃ a ∈ I, G.Adj a w.val from ⟨b, hb, w.property⟩)⟩
  have hK : ¬ HasPowerCycle K := by
    rintro ⟨k, hk, v, p, hp, hl⟩
    exact hG.2.1 ⟨k, hk, e v, p.map e, hp.map hf, by simpa using hl⟩
  have hdeficit : (Finset.univ.filter (fun b : I => K.degree (.inr b) = 2)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro a _ he
    have := hdeg a
    omega
  obtain ⟨W, inst, J, hW, hJ, hm, hs⟩ := smaller_graph_of_bipartite_min_degree_two K
    special hright (fun b => (by decide : 2 ≤ 3).trans (hdeg b))
    (by simpa only [Nat.card_eq_fintype_card] using horder) (by simp [hdeficit])
    (fun _ => by simp [hdeficit]) hK
  letI := inst
  rw [← Nat.card_sum] at hs
  exact hJ (hG.2.2.2 W J hW hm (hs.trans_le (Nat.card_le_card_of_injective f hf)))

/-- If deleting one vertex leaves a bipartition into two nonempty colour classes,
the classes have equal order and the original graph has odd order. -/
theorem equal_shores_of_vertex_deletion [Fintype V] (hG : IsOrderMinimalCounterexample G)
    {x : V} {U W : Set V} (hU : G.IsIndepSet U) (hW : G.IsIndepSet W)
    (hnU : U.Nonempty) (hnW : W.Nonempty) (hdisj : Disjoint U W)
    (hcover : U ∪ W = ({x} : Set V)ᶜ) : U.ncard = W.ncard ∧ Odd (Nat.card V) := by
  classical
  have hbound (S T : Set V) (hS : G.IsIndepSet S) (hne : S.Nonempty)
      (hST : S ∪ T = ({x} : Set V)ᶜ) : S.ncard ≤ T.ncard := by
    have hsub : (⋃ v ∈ S, G.neighborSet v) ⊆ insert x T := by
      intro a ha
      obtain ⟨v, hv, hadj⟩ : ∃ v ∈ S, G.Adj v a := by
        simpa only [Set.mem_iUnion, mem_neighborSet, exists_prop] using ha
      by_cases he : a = x
      · exact Set.mem_insert_iff.mpr (Or.inl he)
      · have hc : a ∈ S ∪ T := hST.symm ▸ (show a ∈ ({x} : Set V)ᶜ from he)
        exact Set.mem_insert_iff.mpr (Or.inr (hc.resolve_left (fun haS => hS hv haS hadj.ne hadj)))
    have hlt := independent_ncard_lt_neighborhood G hG hS hne
    have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le x T)
    omega
  have he := le_antisymm (hbound U W hU hnU hcover)
    (hbound W U hW hnW ((Set.union_comm W U).trans hcover))
  refine ⟨he, U.ncard, ?_⟩
  have hc : U.ncard + W.ncard = Nat.card (({x} : Set V)ᶜ : Set V) := by
    change Nat.card U + Nat.card W = _
    rw [← Nat.card_sum, Nat.card_congr (Equiv.Set.union hdisj).symm, hcover]
  have hx : Nat.card (({x} : Set V)ᶜ : Set V) + 1 = Nat.card V := by
    have h := Nat.card_congr (Equiv.Set.sumCompl ({x} : Set V))
    rw [Nat.card_sum] at h
    have hsingle : Nat.card ({x} : Set V) = 1 := Set.ncard_singleton x
    omega
  omega

/-- Removing a single edge from an order-minimal counterexample leaves a nonbipartite graph. -/
theorem not_bipartite_after_deleting_edge [Fintype V] (hG : IsOrderMinimalCounterexample G) (u v : V) :
    ¬ (G.deleteEdges {s(u, v)}).IsBipartite := by
  classical
  intro hcolor
  let H := G.deleteEdges {s(u, v)}
  have hdeg (w : V) : 3 ≤ G.degree w := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hG.2.2.1 w
  have hsame (w : V) (hu : w ≠ u) (hv : w ≠ v) : H.degree w = G.degree w := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp [H, hu, hv]
  have hleft : H.neighborFinset u = (G.neighborFinset u).erase v := by
    ext z
    simp only [mem_neighborFinset, Finset.mem_erase, H, deleteEdges_adj, Set.mem_singleton_iff,
      Sym2.eq_iff, true_and]
    have hn : G.Adj u z → z ≠ u := fun h => h.ne.symm
    tauto
  have hright : H.neighborFinset v = (G.neighborFinset v).erase u := by
    ext z
    simp only [mem_neighborFinset, Finset.mem_erase, H, deleteEdges_adj, Set.mem_singleton_iff,
      Sym2.eq_iff, true_and]
    have hn : G.Adj v z → z ≠ v := fun h => h.ne.symm
    tauto
  have hmin (w : V) : 2 ≤ H.degree w := by
    by_cases hu : w = u
    · subst w
      rw [← card_neighborFinset_eq_degree, hleft]
      have hh := Finset.pred_card_le_card_erase (s := G.neighborFinset u) (a := v)
      rw [card_neighborFinset_eq_degree] at hh
      have := hdeg u
      omega
    by_cases hv : w = v
    · subst w
      rw [← card_neighborFinset_eq_degree, hright]
      have hh := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := u)
      rw [card_neighborFinset_eq_degree] at hh
      have := hdeg v
      omega
    rw [hsame w hu hv]
    exact (by decide : 2 ≤ 3).trans (hdeg w)
  letI := hG.1
  have hc := Erdos64.HighEvenGirth.not_acyclic_of_min_two (G := H) hmin
  have h₄ := four_low_degree_of_bipartite_subgraph G H
    (.ofLE (G.deleteEdges_le _)) Function.injective_id hG hcolor hc
  let L : Set V := {w | Nat.card (H.neighborSet w) < 3}
  have hs : L ⊆ ({u, v} : Set V) := by
    intro w hw
    by_contra! hn
    obtain ⟨hu, hv⟩ : w ≠ u ∧ w ≠ v := by simpa using hn
    have hh : H.degree w < 3 := by
      change Nat.card (H.neighborSet w) < 3 at hw
      rwa [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hw
    exact (not_lt_of_ge (hsame w hu hv ▸ hdeg w)) hh
  have h₂ : L.ncard ≤ 2 := (Set.ncard_le_ncard hs).trans
    ((Set.ncard_insert_le u {v}).trans (by simp))
  change 4 ≤ L.ncard at h₄
  omega

/-- The edge-deletion corollary of §6.8, expressed using simple cycles. -/
theorem odd_cycle_after_deleting_edge [Fintype V] (hG : IsOrderMinimalCounterexample G) (u v : V) :
    ∃ n, Odd n ∧ HasCycleLength (G.deleteEdges {s(u, v)}) n :=
  odd_cycle_of_not_bipartite (not_bipartite_after_deleting_edge G hG u v)

/-- Any cyclic subgraph with at most three low-degree vertices still contains an odd cycle. -/
theorem odd_cycle_of_cyclic_subgraph_with_few_low_degree [Finite V] {W : Type u} [Fintype W]
    (H : SimpleGraph W) (f : H →g G) (hf : Function.Injective f) (hG : IsOrderMinimalCounterexample G)
    (hcycle : ¬ H.IsAcyclic) (hlow : Nat.card {w : W // Nat.card (H.neighborSet w) < 3} ≤ 3) :
    ∃ n, Odd n ∧ HasCycleLength H n := by
  apply odd_cycle_of_not_bipartite
  intro hc
  have := four_low_degree_of_bipartite_subgraph G H f hf hG hc hcycle
  omega

/-- The minimality argument used in §6.11 for a small graph with at most one
possible degree-two vertex. -/
theorem powerCycle_of_small_graph_with_one_degree_two [Finite V]
    (hG : IsOrderMinimalCounterexample G) {W : Type u} [Fintype W] (J : SimpleGraph W)
    (a : W) (ha : 2 ≤ Nat.card (J.neighborSet a))
    (hothers : ∀ w ≠ a, 3 ≤ Nat.card (J.neighborSet w))
    (hsize : 2 * Nat.card W - 1 < Nat.card V) : HasPowerCycle J := by
  classical
  by_contra hJ
  obtain ⟨X, inst, K, hK, hmin, hcount⟩ := repair_one_degree_two J a hJ ha hothers
  letI : Fintype X := inst
  have hW : 0 < Nat.card W := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨a⟩
  have hX : Nonempty X := by
    apply Fintype.card_pos_iff.mp
    rw [← Nat.card_eq_fintype_card, hcount]
    omega
  exact hK (hG.2.2.2 X K hX hmin (hcount ▸ hsize))

end Erdos64.ShortCycleReductions
