import Erdos64.CycleSpace
import Erdos64.EdgeCutParity

namespace Erdos64.ShortCycleReductions

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
private theorem take_edges {u v : V} (p : G.Walk u v) (n : ℕ) :
    (p.take n).edges = p.edges.take n := by
  induction p generalizing n with
  | nil => cases n <;> simp [Walk.take]
  | cons => cases n <;> simp_all [Walk.take]

omit [Fintype V] in
private theorem incidence_parity {u v : V} (p : G.Walk u v) (z : V) :
    (p.edges.filter fun e => decide (z ∈ e)).length % 2 =
      ((if z = u then 1 else 0) + (if z = v then 1 else 0)) % 2 := by
  let side (w : V) := decide (z = w)
  have heq : (p.edges.filter fun e => decide (z ∈ e)) = p.edges.filter (crossesCut side) := by
    apply List.filter_congr
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab := (p.adj_of_mem_edges he).ne
      by_cases ha : z = a <;> by_cases hb : z = b
      · exact (hab (ha.symm.trans hb)).elim
      all_goals simp [side, Sym2.mem_iff, ha, hb, hab, hab.symm]
  rw [heq, walk_cut_parity]
  by_cases hu : z = u <;> by_cases hv : z = v
  · simp [side, if_pos hu, if_pos hv, decide_eq_true hu, decide_eq_true hv]
  · simp [side, if_pos hu, if_neg hv, decide_eq_true hu, decide_eq_false hv]
  · simp [side, if_neg hu, if_pos hv, decide_eq_false hu, decide_eq_true hv]
  · simp [side, if_neg hu, if_neg hv, decide_eq_false hu, decide_eq_false hv]

omit [Fintype V] in
private theorem incidence_parity_of_trail {u v : V} (p : G.Walk u v) (hp : p.IsTrail) (z : V) :
    (p.edges.toFinset.filter fun e => z ∈ e).card % 2 =
      ((if z = u then 1 else 0) + (if z = v then 1 else 0)) % 2 := by
  have he : (p.edges.toFinset.filter fun e => z ∈ e) =
      (p.edges.filter fun e => decide (z ∈ e)).toFinset := by
    ext e
    simp
  rw [he, List.toFinset_card_of_nodup (hp.edges_nodup.filter _)]
  exact incidence_parity p z

omit [Fintype V] in
private theorem cycle_prefix {u : V} (c : G.Walk u u) (hc : c.IsCycle) (s : ℕ)
    (hs : s ≤ c.length) :
    let E := (c.take s).edges.toFinset
    E ⊆ c.edges.toFinset ∧ E.card = s ∧ ∃ S : Finset V, S.card ≤ 2 ∧
      ∀ z ∉ S, (E.filter fun e => z ∈ e).card % 2 = 0 := by
  let p := c.take s
  have htake := List.take_sublist s c.edges
  have hp : p.IsTrail := by
    rw [Walk.isTrail_def, take_edges]
    exact hc.edges_nodup.sublist htake
  refine ⟨?_, ?_, {u, c.getVert s}, Finset.card_le_two, ?_⟩
  · intro e he
    exact List.mem_toFinset.mpr (htake.subset (by simpa only [p, List.mem_toFinset, take_edges] using he))
  · rw [List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]
    simp [p, inf_eq_left.mpr hs]
  · intro z hz
    have hz' : z ≠ u ∧ z ≠ c.getVert s := by simpa using hz
    simpa only [hz'.1, hz'.2, if_false, Nat.zero_add, Nat.zero_mod] using
      incidence_parity_of_trail p hp z

omit [Fintype V] in
private theorem exists_parity_subset_of_cycle_family (F : Finset (Finset (Sym2 V)))
    (hF : ∀ E ∈ F, ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ E = c.edges.toFinset)
    (hd : (F : Set (Finset (Sym2 V))).PairwiseDisjoint id) {s : ℕ}
    (hs : s ≤ (F.biUnion id).card) :
    ∃ E ⊆ F.biUnion id, E.card = s ∧ ∃ S : Finset V, S.card ≤ 2 ∧
      ∀ z ∉ S, (E.filter fun e => z ∈ e).card % 2 = 0 := by
  induction F using Finset.induction_on generalizing s with
  | empty =>
    have hzero : s = 0 := by simpa using hs
    exact ⟨∅, by simp, hzero.symm, ∅, by simp, by simp⟩
  | @insert A F hAF ih =>
    obtain ⟨u, c, hc, hA⟩ := hF A (Finset.mem_insert_self A F)
    have hf (E : Finset (Sym2 V)) (he : E ∈ F) :=
      hF E (Finset.mem_insert_of_mem he)
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hd
    have hdA : Disjoint A (F.biUnion id) := by
      refine Finset.disjoint_left.mpr fun e he h => ?_
      obtain ⟨B, hb, heB⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp (hd.2 B hb (fun h => hAF (h ▸ hb))) he heB
    have htotal : (insert A F).biUnion id = A ∪ F.biUnion id := by simp
    have hlen : A.card = c.length := by
      rw [hA, List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
    by_cases h : s ≤ A.card
    · obtain ⟨hsub, hcard, hpar⟩ := cycle_prefix c hc s (hlen ▸ h)
      rw [htotal, hA]
      exact ⟨_, hsub.trans Finset.subset_union_left, hcard, hpar⟩
    · have hrem : s - A.card ≤ (F.biUnion id).card := by
        rw [htotal, Finset.card_union_of_disjoint hdA] at hs
        omega
      obtain ⟨E, hE, hcard, S, hS, hpar⟩ := ih hf hd.1 hrem
      have hdis := hdA.mono_right hE
      refine ⟨A ∪ E, htotal ▸ Finset.union_subset_union_right hE, ?_, S, hS, ?_⟩
      · rw [Finset.card_union_of_disjoint hdis, hcard]
        omega
      · intro z hz
        have ha : (A.filter fun e => z ∈ e).card % 2 = 0 := by
          rw [hA, incidence_parity_of_trail c hc.isTrail]
          split <;> decide
        rw [Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter hdis), Nat.add_mod, ha, hpar z hz]

/-- Inside the edges of a finite even subgraph, every size up to its edge count
is achieved by a deletion whose degree parity changes at at most two vertices. -/
theorem exists_parity_subset_of_even (H : SimpleGraph V)
    (heven : ∀ v, Even (Nat.card (H.neighborSet v))) {s : ℕ}
    (hs : s ≤ H.edgeFinset.card) :
    ∃ E ⊆ H.edgeFinset, E.card = s ∧ ∃ S : Finset V,
      S.card ≤ 2 ∧ ∀ z ∉ S, (E.filter fun e => z ∈ e).card % 2 = 0 := by
  classical
  obtain ⟨F, hF, hd, hU⟩ := exists_cycle_partition_of_even H heven
  rw [← hU] at hs ⊢
  exact exists_parity_subset_of_cycle_family F hF hd hs

omit [Fintype V] in
private theorem cycle_starting_with_edge {u v w : V} (c : G.Walk w w) (hc : c.IsCycle)
    (he : s(u, v) ∈ c.edges) :
    ∃ d : G.Walk u u, d.IsCycle ∧ d.snd = v ∧ d.edges.Perm c.edges := by
  let hu := c.fst_mem_support_of_mem_edges he
  let d := c.rotate hu
  have hd : d.IsCycle := hc.rotate hu
  have hn : v ∈ d.toSubgraph.neighborSet u := by
    have he' : s(u, v) ∈ d.edges := (c.rotate_edges hu).perm.mem_iff.mpr he
    exact d.mem_edges_toSubgraph.mpr he'
  rw [hd.neighborSet_toSubgraph_endpoint] at hn
  rcases Set.mem_insert_iff.mp hn with hr | hr
  · exact ⟨d, hd, hr.symm, (c.rotate_edges hu).perm⟩
  · refine ⟨d.reverse, hd.reverse, ?_, ?_⟩
    · simpa only [Walk.snd, Walk.getVert_reverse, Walk.penultimate] using hr.symm
    · rw [Walk.edges_reverse]
      exact (List.reverse_perm _).trans (c.rotate_edges hu).perm

/-- A parity-preserving deletion of positive size can start with any
specified edge of the even subgraph. -/
theorem exists_parity_subset_of_even_containing (H : SimpleGraph V)
    (heven : ∀ v, Even (Nat.card (H.neighborSet v))) {s : ℕ}
    (hs : s ≤ H.edgeFinset.card) (hpos : 0 < s) (e : Sym2 V) (he : e ∈ H.edgeFinset) :
    ∃ E ⊆ H.edgeFinset, e ∈ E ∧ E.card = s ∧ ∃ S : Finset V,
      S.card ≤ 2 ∧ ∀ z ∉ S, (E.filter fun a => z ∈ a).card % 2 = 0 := by
  obtain ⟨F, hF, hd, hU⟩ := exists_cycle_partition_of_even H heven
  obtain ⟨A, hAF, heA⟩ := Finset.mem_biUnion.mp (hU.symm ▸ he)
  obtain ⟨w, c, hc, hA⟩ := hF A hAF
  let R := F.erase A
  have hsplit : A ∪ R.biUnion id = H.edgeFinset := by
    rw [← hU, ← Finset.insert_erase hAF, Finset.biUnion_insert]
    simp [R]
  have hlen : A.card = c.length := by
    rw [hA, List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  by_cases h : s ≤ A.card
  · induction e using Sym2.ind with
    | h u v =>
      have he' : s(u, v) ∈ c.edges := List.mem_toFinset.mp (hA ▸ heA)
      obtain ⟨d, hd', hfirst, hperm⟩ := cycle_starting_with_edge c hc he'
      have hcardD : d.length = A.card := by
        rw [hlen, ← Walk.length_edges, ← Walk.length_edges]
        exact hperm.length_eq
      have hD : d.edges.toFinset = A := by
        ext a
        simpa only [hA, List.mem_toFinset] using hperm.mem_iff (a := a)
      obtain ⟨hsub, hdcard, hpar⟩ := cycle_prefix d hd' s (hcardD ▸ h)
      have hmem : s(u, v) ∈ (d.take s).edges.toFinset := by
        cases d with
        | nil => exact (hd'.not_nil Walk.Nil.nil).elim
        | @cons _ a _ hadj q =>
          have ha : a = v := by simpa only [Walk.snd_cons] using hfirst
          subst a
          cases s with
          | zero => omega
          | succ s => simp [Walk.take]
      exact ⟨_, hsplit ▸ ((hD ▸ hsub).trans Finset.subset_union_left), hmem, hdcard, hpar⟩
  · have hR : R ⊆ F := Finset.erase_subset _ _
    have hdAR : Disjoint A (R.biUnion id) := by
      refine Finset.disjoint_left.mpr fun a ha hm => ?_
      obtain ⟨B, hb, haB⟩ := Finset.mem_biUnion.mp hm
      exact Finset.disjoint_left.mp (hd hAF (hR hb) (Finset.mem_erase.mp hb).1.symm) ha haB
    have hrem : s - A.card ≤ (R.biUnion id).card := by
      rw [← hsplit, Finset.card_union_of_disjoint hdAR] at hs
      omega
    obtain ⟨E, hE, hEc, S, hS, hpar⟩ :=
      exists_parity_subset_of_cycle_family R (fun B hb => hF B (hR hb))
        (fun _ h₁ _ h₂ => hd (hR h₁) (hR h₂)) hrem
    have hdis := hdAR.mono_right hE
    refine ⟨A ∪ E, hsplit ▸ Finset.union_subset_union_right hE, Finset.mem_union_left E heA,
      ?_, S, hS, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis, hEc]
      omega
    · intro z hz
      have ha : (A.filter fun a => z ∈ a).card % 2 = 0 := by
        rw [hA, incidence_parity_of_trail c hc.isTrail]
        split <;> decide
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdis), Nat.add_mod, ha, hpar z hz]

omit [Fintype V] in
private noncomputable def cycleWord {u : V} (c : G.Walk u u) (e : G.edgeSet) : ZMod 2 :=
  if e.val ∈ c.edges then 1 else 0

private theorem edgeBoundary_cycleWord {u : V} {c : G.Walk u u} [Fintype G.edgeSet]
    (hc : c.IsCycle) : edgeBoundary G (cycleWord c) = 0 := by
  have heq : edgeWordGraph G (cycleWord c) = c.toSubgraph.spanningCoe := by
    ext a b
    change (∃ h : G.Adj a b, cycleWord c ⟨s(a, b), h⟩ = 1) ↔ c.toSubgraph.Adj a b
    rw [← Subgraph.mem_edgeSet, c.mem_edges_toSubgraph]
    constructor
    · rintro ⟨_, he⟩
      by_contra hn
      simp [cycleWord, hn] at he
    · intro he
      exact ⟨c.adj_of_mem_edges he, by simp [cycleWord, he]⟩
  ext v
  change edgeBoundary G (cycleWord c) v = 0
  rw [edgeBoundary_eq_degree, heq]
  apply ZMod.natCast_eq_zero_iff_even.mpr
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact even_degree_cycle_graph hc v

/-- The sum of the fundamental cycles contains each edge outside the tree. -/
theorem exists_even_subgraph_containing_non_tree_edges (G T : SimpleGraph V)
    (hTG : T ≤ G) (hT : T.IsTree) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, Even (Nat.card (H.neighborSet v))) ∧
      G.edgeSet \ T.edgeSet ⊆ H.edgeSet := by
  let S := {i : G.edgeSet // i.val ∉ T.edgeSet}
  letI : Fintype S := Fintype.ofFinite _
  have hf (i : S) : ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ i.val.val ∈ c.edges ∧
      ∀ e ∈ c.edges, e = i.val.val ∨ e ∈ T.edgeSet := by
    obtain ⟨⟨e, heG⟩, heT⟩ := i
    induction e using Sym2.ind with
    | h u v =>
      obtain ⟨p, hp⟩ := hT.isConnected.exists_isPath v u
      have hpT : s(u, v) ∉ p.edges := fun h => heT (p.edges_subset_edgeSet h)
      let q := p.mapLe hTG
      have hq : q.edges = p.edges := by simp [q]
      let c : G.Walk u u := .cons (G.mem_edgeSet.mp heG) q
      refine ⟨u, c, (Walk.cons_isCycle_iff _ _).mpr ⟨hp.mapLe hTG, hq ▸ hpT⟩,
        by simp [c], ?_⟩
      intro e he
      rw [Walk.edges_cons, List.mem_cons, hq] at he
      exact he.elim Or.inl (fun hp => Or.inr (p.edges_subset_edgeSet hp))
  choose u c hc hm hb using hf
  let y : G.edgeSet → ZMod 2 := ∑ i : S, cycleWord (c i)
  have hy : edgeBoundary G y = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => edgeBoundary_cycleWord (hc i)
  refine ⟨edgeWordGraph G y, edgeWordGraph_le G y, ?_, ?_⟩
  · intro v
    apply ZMod.natCast_eq_zero_iff_even.mp
    rw [← edgeBoundary_eq_degree]
    exact congrFun hy v
  · intro e he
    let i : S := ⟨⟨e, he.1⟩, he.2⟩
    have hval : y i.val = 1 := by
      change (∑ j : S, cycleWord (c j)) i.val = _
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [cycleWord, hm i]
      · intro j _ hji
        have hn : e ∉ (c j).edges := by
          intro he'
          rcases hb j e he' with h | h
          · exact hji (Subtype.ext (Subtype.ext h.symm))
          · exact he.2 h
        simp [cycleWord, i, hn]
      · simp
    induction e using Sym2.ind with
    | h a b => exact ⟨G.mem_edgeSet.mp he.1, hval⟩

private theorem degree_parity_after_deleting [DecidableEq V] [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset) (v : V)
    (heven : (E.filter fun e => v ∈ e).card % 2 = 0) :
    (G.deleteEdges E).degree v % 2 = G.degree v % 2 := by
  let K := G.deleteEdges (E : Set (Sym2 V))
  have heq : K.incidenceFinset v = G.incidenceFinset v \ E.filter (fun e => v ∈ e) := by
    rw [K.incidenceFinset_eq_filter, G.incidenceFinset_eq_filter]
    change {e ∈ (G.deleteEdges (E : Set (Sym2 V))).edgeFinset | v ∈ e} = _
    rw [edgeFinset_deleteEdges]
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hsub : E.filter (fun e => v ∈ e) ⊆ G.incidenceFinset v := by
    rw [G.incidenceFinset_eq_filter]
    exact Finset.filter_subset_filter _ hE
  have hle := Finset.card_le_card hsub
  change K.degree v % 2 = _
  rw [← K.card_incidenceFinset_eq_degree, heq, ← G.card_incidenceFinset_eq_degree,
    Finset.card_sdiff_of_subset hsub]
  omega

private theorem dyadic_cycle_family_of_parity_subset [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k r : ℕ) (hmin : ∀ v, 3 ≤ G.degree v)
    (hr : r + Fintype.card V = G.edgeFinset.card + 1)
    (hscale : 2 ^ k < r ∧ r ≤ 2 * 2 ^ k) (E : Finset (Sym2 V))
    (hEG : E ⊆ G.edgeFinset) (hcard : E.card = r - 2 ^ k)
    (S : Finset V) (hS : S.card ≤ 2)
    (hpar : ∀ v ∉ S, (E.filter fun e => v ∈ e).card % 2 = 0) :
    ∃ F : Finset (Finset (Sym2 V)),
      (∀ A ∈ F, ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ A = c.edges.toFinset ∧
        c.length = A.card) ∧
      (F : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧
      (∀ A ∈ F, Disjoint A E) ∧
      ((∑ A ∈ F, A.card) = 2 ^ k ∨ (∑ A ∈ F, A.card) = 2 * 2 ^ k) := by
  let K := G.deleteEdges (E : Set (Sym2 V))
  have hrem : K.edgeFinset.card + (r - 2 ^ k) = G.edgeFinset.card := by
    change (G.deleteEdges (E : Set (Sym2 V))).edgeFinset.card + (r - 2 ^ k) = _
    rw [edgeFinset_deleteEdges, Finset.card_sdiff_of_subset hEG, ← hcard]
    exact Nat.sub_add_cancel (Finset.card_le_card hEG)
  have hK : ∀ v ∉ S, K.degree v % 2 = G.degree v % 2 :=
    fun v hv => degree_parity_after_deleting E hEG v (hpar v hv)
  obtain ⟨F, hF, hd, hsub, hw⟩ :=
    exists_dyadic_cycle_family_after_deletion G K k r hmin (G.deleteEdges_le _) hr hrem hscale
      S hS hK
  refine ⟨F, hF, hd, ?_, hw⟩
  intro A hAF
  refine Finset.disjoint_left.mpr fun e he hdeleted => ?_
  have he' := hsub (Finset.mem_biUnion.mpr ⟨A, hAF, he⟩)
  change e ∈ (G.deleteEdges (E : Set (Sym2 V))).edgeFinset at he'
  rw [edgeFinset_deleteEdges] at he'
  exact (Finset.mem_sdiff.mp he').2 hdeleted

/-- Every connected finite simple graph of minimum degree three has an
edge-disjoint cycle family of total length `P` or `2P` avoiding a specified edge,
where `P = 2^k` and `P < |E| - |V| + 1 ≤ 2P`. -/
theorem exists_dyadic_cycle_family_avoiding_edge [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) (he : e ∈ G.edgeSet)
    (hconn : G.Connected) (k r : ℕ) (hmin : ∀ v, 3 ≤ G.degree v)
    (hr : r + Fintype.card V = G.edgeFinset.card + 1)
    (hscale : 2 ^ k < r ∧ r ≤ 2 * 2 ^ k) :
    ∃ F : Finset (Finset (Sym2 V)),
      (∀ E ∈ F, ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ E = c.edges.toFinset ∧
        c.length = E.card) ∧
      (F : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧
      (∀ E ∈ F, e ∉ E) ∧
      ((∑ E ∈ F, E.card) = 2 ^ k ∨ (∑ E ∈ F, E.card) = 2 * 2 ^ k) := by
  letI := hconn.nonempty
  have htree : ∃ T ≤ G, T.IsTree ∧ (G.IsBridge e ∨ e ∉ T.edgeSet) := by
    by_cases hb : G.IsBridge e
    · obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
      exact ⟨T, hTG, hT, Or.inl hb⟩
    · induction e using Sym2.ind with
      | h u v =>
        obtain ⟨T, hTG, hT⟩ := (hconn.connected_delete_edge_of_not_isBridge hb).exists_isTree_le
        refine ⟨T, hTG.trans (G.deleteEdges_le _), hT, Or.inr ?_⟩
        intro ht
        have hz := edgeSet_mono hTG ht
        rw [edgeSet_deleteEdges] at hz
        exact hz.2 rfl
  obtain ⟨T, hTG, hT, hb⟩ := htree
  obtain ⟨H, hHG, hH, hcomp⟩ := exists_even_subgraph_containing_non_tree_edges G T hTG hT
  letI : DecidableRel T.Adj := Classical.decRel _
  letI : DecidableRel H.Adj := Classical.decRel _
  have hc := hT.card_edgeFinset
  have hsub : G.edgeFinset \ T.edgeFinset ⊆ H.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr (hcomp (by simpa only [Finset.mem_sdiff, mem_edgeFinset] using he))
  have hsize := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (edgeFinset_mono hTG)] at hsize
  have hsN : r - 2 ^ k ≤ Nat.card H.edgeSet := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
    omega
  have hdel : ∃ E ⊆ H.edgeFinset, (G.IsBridge e ∨ e ∈ E) ∧
      E.card = r - 2 ^ k ∧ ∃ S : Finset V, S.card ≤ 2 ∧
      ∀ z ∉ S, (E.filter fun a => z ∈ a).card % 2 = 0 := by
    rcases hb with hb | heT
    · obtain ⟨E, hE, hcard, S, hS, hpar⟩ := exists_parity_subset_of_even H hH
        (s := r - 2 ^ k)
        (by rwa [edgeFinset_card, ← Nat.card_eq_fintype_card])
      refine ⟨E, ?_, Or.inl hb, hcard, S, hS, ?_⟩
      · intro a ha
        simpa only [mem_edgeFinset] using hE ha
      · intro z hz
        convert hpar z hz using 3
        ext a
        simp
    · have heH := hcomp ⟨he, heT⟩
      obtain ⟨E, hE, heE, hcard, S, hS, hpar⟩ := exists_parity_subset_of_even_containing H hH
        (s := r - 2 ^ k)
        (by rwa [edgeFinset_card, ← Nat.card_eq_fintype_card]) (by omega) e
        (by simpa only [mem_edgeFinset] using heH)
      refine ⟨E, ?_, Or.inr heE, hcard, S, hS, ?_⟩
      · intro a ha
        simpa only [mem_edgeFinset] using hE ha
      · intro z hz
        convert hpar z hz using 3
        ext a
        simp
  obtain ⟨E, hE, heE, hcard, S, hS, hpar⟩ := hdel
  obtain ⟨F, hF, hd, hdis, hw⟩ :=
    dyadic_cycle_family_of_parity_subset G k r hmin hr hscale E
      (hE.trans (edgeFinset_mono hHG)) hcard S hS hpar
  refine ⟨F, hF, hd, ?_, hw⟩
  intro A hAF heA
  rcases heE with hb | heE
  · obtain ⟨x, c, hc, rfl, _⟩ := hF A hAF
    exact (isBridge_iff_mem_and_forall_cycle_notMem.mp hb).2 c hc (List.mem_toFinset.mp heA)
  · exact Finset.disjoint_left.mp (hdis A hAF) heA heE

end Erdos64.ShortCycleReductions
