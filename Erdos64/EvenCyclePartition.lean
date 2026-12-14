import Erdos64.DyadicWeight
import Erdos64.OrdinaryGirth
import Erdos64.ShortCyclePacking

namespace Erdos64.ShortCycleReductions

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem even_degree_cycle (H : SimpleGraph V) [DecidableRel H.Adj]
    (heven : ∀ v, Even (H.degree v)) (h : H.edgeFinset.Nonempty) :
    ∃ x, ∃ c : H.Walk x x, c.IsCycle := by
  classical
  obtain ⟨e, he⟩ := h
  have hne : Nonempty H.support := by
    induction e using Sym2.ind with
    | h u v => exact ⟨⟨u, ⟨v, H.mem_edgeFinset.mp he⟩⟩⟩
  let J := H.induce H.support
  have hm (v : H.support) : 2 ≤ J.degree v := by
    have hp : 0 < H.degree v := (H.degree_pos_iff_mem_support v).mpr v.property
    obtain ⟨n, hn⟩ := heven v
    rw [H.degree_induce_support]
    omega
  have hJ := HighEvenGirth.not_acyclic_of_min_two (G := J) hm
  simp only [IsAcyclic, not_forall] at hJ
  obtain ⟨x, c, hc⟩ := hJ
  let f := SimpleGraph.Embedding.induce (G := H) H.support
  exact ⟨x.val, c.map f.toHom, (not_not.mp hc).map f.injective⟩

private theorem cycle_graph_edgeFinset {H : SimpleGraph V} {x : V} (c : H.Walk x x) :
    c.toSubgraph.spanningCoe.edgeFinset = c.edges.toFinset := by
  ext e
  rw [mem_edgeFinset, List.mem_toFinset]
  exact c.mem_edges_toSubgraph

theorem even_degree_cycle_graph {H : SimpleGraph V} {x : V} {c : H.Walk x x}
    (hc : c.IsCycle) (v : V) : Even (c.toSubgraph.spanningCoe.degree v) := by
  classical
  rw [Subgraph.degree_spanningCoe, ← Subgraph.finset_card_neighborSet_eq_degree,
    ← Set.ncard_eq_toFinset_card']
  by_cases hv : v ∈ c.support
  · rw [hc.ncard_neighborSet_toSubgraph_eq_two hv]
    decide
  · have hn : c.toSubgraph.neighborSet v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hv (by simpa using c.toSubgraph.edge_vert hw)
    rw [hn, Set.ncard_empty]
    decide

private theorem even_degree_sdiff {H C : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel C.Adj] (hCH : C ≤ H) (hH : ∀ v, Even (H.degree v))
    (hC : ∀ v, Even (C.degree v)) (v : V) : Even ((H \ C).degree v) := by
  have he : (H \ C).neighborFinset v = H.neighborFinset v \ C.neighborFinset v := by
    ext w
    simp [sdiff_adj]
  have hsub : C.neighborFinset v ⊆ H.neighborFinset v := by
    intro w hw
    exact (mem_neighborFinset _ _ _).mpr (hCH ((mem_neighborFinset _ _ _).mp hw))
  rw [← card_neighborFinset_eq_degree, he, Finset.card_sdiff_of_subset hsub,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  exact (Nat.even_sub (Finset.card_le_card hsub)).mpr (iff_of_true (hH v) (hC v))

set_option maxHeartbeats 800000 in
/-- The edges of every finite even simple graph partition into simple cycles. -/
theorem exists_cycle_partition_of_even (H : SimpleGraph V)
    (heven : ∀ v, Even (Nat.card (H.neighborSet v))) :
    ∃ F : Finset (Finset (Sym2 V)),
      (∀ E ∈ F, ∃ x, ∃ c : H.Walk x x, c.IsCycle ∧ E = c.edges.toFinset) ∧
      (F : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧
      F.biUnion id = H.edgeFinset := by
  classical
  generalize hn : Nat.card H.edgeSet = n
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    by_cases hpos : H.edgeFinset.Nonempty
    · have hHE (v : V) : Even (H.degree v) := by
        simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using heven v
      obtain ⟨x, c, hc⟩ := even_degree_cycle H hHE hpos
      let C := c.toSubgraph.spanningCoe
      let K := H \ C
      have hCH : C ≤ H := c.toSubgraph.spanningCoe_le
      have hKH : K ≤ H := sdiff_le
      have hE : K.edgeFinset = H.edgeFinset \ c.edges.toFinset := by
        change (H \ C).edgeFinset = _
        rw [edgeFinset_sdiff, cycle_graph_edgeFinset]
      have hsub : c.edges.toFinset ⊆ H.edgeFinset := by
        rw [← cycle_graph_edgeFinset]
        exact edgeFinset_mono hCH
      have hcpos : c.edges.toFinset.Nonempty := by
        cases c with
        | nil => exact (hc.not_nil Walk.Nil.nil).elim
        | cons h p => simp
      have hk : Nat.card K.edgeSet < n := by
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          ← edgeFinset_card, ← edgeFinset_card, hE]
        rw [Finset.card_sdiff_of_subset hsub]
        have := Finset.card_pos.mpr hcpos
        have := Finset.card_le_card hsub
        omega
      have hK (v : V) : Even (Nat.card (K.neighborSet v)) := by
        change Even (Nat.card ((H \ C).neighborSet v))
        rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
        exact even_degree_sdiff hCH hHE (even_degree_cycle_graph hc) v
      obtain ⟨F, hF, hd, hU⟩ := ih _ hk K hK rfl
      have hUK : F.biUnion id = K.edgeFinset := by
        ext e
        rw [mem_edgeFinset]
        simpa only [mem_edgeFinset] using Finset.ext_iff.mp hU e
      have hdis (E : Finset (Sym2 V)) (hEF : E ∈ F) : Disjoint c.edges.toFinset E := by
        apply Finset.disjoint_left.mpr
        intro e he hEe
        have hmem : e ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨E, hEF, hEe⟩
        rw [hUK, hE] at hmem
        exact (Finset.mem_sdiff.mp hmem).2 he
      refine ⟨insert c.edges.toFinset F, ?_, ?_, ?_⟩
      · intro E hEF
        rcases Finset.mem_insert.mp hEF with rfl | hEF
        · exact ⟨x, c, hc, rfl⟩
        · obtain ⟨y, p, hp, rfl⟩ := hF E hEF
          exact ⟨y, p.mapLe hKH, hp.mapLe hKH, by simp⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hd, fun E hEF _ => hdis E hEF⟩
      · rw [Finset.biUnion_insert, hUK, hE]
        exact Finset.union_sdiff_of_subset hsub
    · exact ⟨∅, by simp, by simp, by simpa using Finset.not_nonempty_iff_eq_empty.mp hpos |>.symm⟩

/-- Edge-disjoint cycles lifted into the ambient graph have total length equal
to the edge count of the even subgraph. -/
theorem exists_cycle_family_of_even_subgraph (G H : SimpleGraph V) (hHG : H ≤ G)
    (heven : ∀ v, Even (Nat.card (H.neighborSet v))) :
    ∃ F : Finset (Finset (Sym2 V)),
      (∀ E ∈ F, ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ E = c.edges.toFinset ∧
        c.length = E.card) ∧
      (F : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧
      F.biUnion id ⊆ H.edgeFinset ∧
      (∑ E ∈ F, E.card) = Nat.card H.edgeSet := by
  obtain ⟨F, hF, hd, hu⟩ := exists_cycle_partition_of_even H heven
  refine ⟨F, ?_, hd, hu.le, ?_⟩
  · intro E hEF
    obtain ⟨x, c, hc, rfl⟩ := hF E hEF
    exact ⟨x, c.mapLe hHG, hc.mapLe hHG, by simp,
      by simpa using (List.toFinset_card_of_nodup hc.isTrail.edges_nodup).symm⟩
  · calc
      (∑ E ∈ F, E.card) = (F.biUnion id).card := by
        simpa only [id_eq] using (Finset.card_biUnion hd).symm
      _ = Nat.card H.edgeSet := by rw [hu, edgeFinset_card, Nat.card_eq_fintype_card]

/-- In a cubic graph, the cycles of an edge-disjoint family are vertex-disjoint. -/
theorem vertex_disjoint_of_cycle_family (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) {F : Finset (Finset (Sym2 V))}
    (hF : (F : Set (Finset (Sym2 V))).PairwiseDisjoint id)
    {x y : V} (c : G.Walk x x) (d : G.Walk y y)
    (hc : c.IsCycle) (hd : d.IsCycle)
    (hcF : c.edges.toFinset ∈ F) (hdF : d.edges.toFinset ∈ F)
    (hne : c.edges.toFinset ≠ d.edges.toFinset) :
    c.support.Disjoint d.support := by
  intro v hv hv'
  exact hne (HighEvenGirth.short_cycle_eq_at_degree_three c d hc hd
    (fun h => hF hcF hdF h) (hcubic v) hv hv')

/-- The dyadic-weight argument gives actual simple cycles in the original graph
once the deletion and cycle-space encoding of §6.13 are given. -/
theorem exists_dyadic_cycle_family_of_encoding {X : Type*} [Fintype X] [DecidableEq X]
    (G K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (k r : ℕ) (hmin : ∀ v, 3 ≤ G.degree v) (hle : K ≤ G)
    (hr : r + Fintype.card V = G.edgeFinset.card + 1)
    (hrem : K.edgeFinset.card + (r - 2 ^ k) = G.edgeFinset.card)
    (hscale : 2 ^ k < r ∧ r ≤ 2 * 2 ^ k)
    (S : Finset V) (hS : S.card ≤ 2) (hpar : ∀ v ∉ S, K.degree v % 2 = G.degree v % 2)
    (L : (X → ZMod 2) →ₗ[ZMod 2] (K.edgeSet → ZMod 2))
    (hL : Function.Injective L) (hX : 2 ^ k ≤ Fintype.card X)
    (heven : ∀ x v, Even (Nat.card ((edgeWordGraph K (L x)).neighborSet v))) :
    ∃ F : Finset (Finset (Sym2 V)),
      (∀ E ∈ F, ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ E = c.edges.toFinset ∧
        c.length = E.card) ∧
      (F : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧
      F.biUnion id ⊆ K.edgeFinset ∧
      ((∑ E ∈ F, E.card) = 2 ^ k ∨ (∑ E ∈ F, E.card) = 2 * 2 ^ k) := by
  obtain ⟨H, hHK, hHG, hH, hw⟩ :=
    exists_dyadic_even_subgraph_of_encoding G K k r hmin hle hr hrem hscale S hS hpar L hL hX heven
  obtain ⟨F, hF, hd, hsub, hc⟩ := exists_cycle_family_of_even_subgraph G H hHG hH
  exact ⟨F, hF, hd, hsub.trans (edgeFinset_mono hHK), hc ▸ hw⟩

end Erdos64.ShortCycleReductions
