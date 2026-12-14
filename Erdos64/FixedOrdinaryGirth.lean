import Erdos64.TheoremFour
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

namespace Erdos64.FixedOrdinaryGirth

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Section 4.5, low-excess case. At each vertex mark its excess over
three. The union of the marked edges suffices even if both ends marked one edge. -/
theorem trim_to_max_degree_three (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : Finset (Sym2 V), D ⊆ G.edgeFinset ∧
      D.card ≤ ∑ v, (G.degree v - 3) ∧
      ∀ v, Nat.card ((G.deleteEdges D).neighborSet v) ≤ 3 := by
  classical
  have pick (v : V) : ∃ t ⊆ G.neighborFinset v, t.card = G.degree v - 3 :=
    Finset.exists_subset_card_eq (by rw [card_neighborFinset_eq_degree]; omega)
  choose marks sub count using pick
  let incident (v : V) := (marks v).image (fun w => s(v,w))
  let D := Finset.univ.biUnion incident
  refine ⟨D,?_,?_,?_⟩
  · intro e he
    obtain ⟨v,_,hm⟩ := Finset.mem_biUnion.mp he
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hm
    exact G.mem_edgeFinset.mpr (G.mem_neighborFinset _ _ |>.mp (sub v hw))
  · calc
      D.card ≤ ∑ v, (incident v).card := Finset.card_biUnion_le
      _ ≤ ∑ v, (G.degree v - 3) := Finset.sum_le_sum fun v _ =>
        (Finset.card_image_le).trans_eq (count v)
  · intro v
    have keep : (G.deleteEdges D).neighborFinset v ⊆ G.neighborFinset v \ marks v := by
      intro w hw
      have edge := (G.deleteEdges D).mem_neighborFinset v w |>.mp hw
      obtain ⟨adj,off⟩ := deleteEdges_adj.mp edge
      exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,fun marked =>
        off (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,Finset.mem_image.mpr ⟨w,marked,rfl⟩⟩)⟩
    have bound := Finset.card_le_card keep
    rw [Finset.card_sdiff_of_subset (sub v),count,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at bound
    rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
    omega

/-- If total degree excess is at most one percent of the order, the
trimmed spanning graph has average degree at least 2.99 (denominators cleared). -/
theorem subcubic_density (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : ∀ v, 3 ≤ G.degree v)
    (small : 100 * (∑ v, (G.degree v - 3)) ≤ Fintype.card V) :
    ∃ D : Finset (Sym2 V),
      (∀ v, Nat.card ((G.deleteEdges D).neighborSet v) ≤ 3) ∧
      299 * Fintype.card V ≤ 200 * (G.deleteEdges D).edgeFinset.card := by
  classical
  obtain ⟨D,sub,cost,cap⟩ := trim_to_max_degree_three G
  refine ⟨D,cap,?_⟩
  have counts : (∑ v, (G.degree v - 3)) + 3 * Fintype.card V = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => Nat.sub_add_cancel (minimum v))
    simpa [Finset.sum_add_distrib,mul_comm] using h
  rw [edgeFinset_deleteEdges,Finset.card_sdiff_of_subset sub]
  have := Finset.card_le_card sub
  omega

/-- Deleting a set of vertices loses at most the sum of its incident degrees. -/
theorem edges_after_deletion (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    G.edgeFinset.card ≤ (G.induce (↑X : Set V)ᶜ).edgeFinset.card + ∑ v ∈ X, G.degree v := by
  classical
  let S : Set V := (↑X : Set V)ᶜ
  let kept := G.edgeFinset ∩ S.toFinset.sym2
  let gone := X.biUnion (fun v => G.incidenceFinset v)
  have cover : G.edgeFinset ⊆ kept ∪ gone := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro edge
      by_cases ha : a ∈ X
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨a,ha,(G.mem_incidenceFinset _ _).mpr ⟨G.mem_edgeFinset.mp edge,Sym2.mem_mk_left ..⟩⟩)
      by_cases hb : b ∈ X
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨b,hb,(G.mem_incidenceFinset _ _).mpr ⟨G.mem_edgeFinset.mp edge,Sym2.mem_mk_right ..⟩⟩)
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨edge,Finset.mk_mem_sym2_iff.mpr
        ⟨by simpa [S] using ha,by simpa [S] using hb⟩⟩)
  have keepCard : kept.card = (G.induce S).edgeFinset.card := by
    unfold kept
    rw [← G.map_edgeFinset_induce (s := S),Finset.card_map]
  have loseCard : gone.card ≤ ∑ v ∈ X, G.degree v := by
    simpa only [← G.card_incidenceFinset_eq_degree] using
      (Finset.card_biUnion_le : gone.card ≤ ∑ v ∈ X, (G.incidenceFinset v).card)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add keepCard.le loseCard))

/-- The high-excess branch with the incidence bound from Section 4.5:
removing vertices carrying at most 0.002 n degree preserves average degree
strictly greater than 3.006, measured even against the original order. -/
theorem density_after_high_degree_deletion (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (dense : 301 * Fintype.card V < 200 * G.edgeFinset.card)
    (light : 500 * (∑ v ∈ X, G.degree v) ≤ Fintype.card V) :
    1503 * Fintype.card V < 1000 * (G.induce (↑X : Set V)ᶜ).edgeFinset.card := by
  have bound := edges_after_deletion G X
  omega

/-- The two density alternatives after deleting a short-cycle transversal
together with the high vertices (Section 4.5, packing corollary).
The edge bounds are both measured against the original order. -/
theorem density_split_after_transversal (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : ∀ v, 3 ≤ G.degree v) (Y : Finset V)
    (light : 1000 * (∑ v ∈ Y, G.degree v) < Fintype.card V) :
    (∃ D : Finset (Sym2 V), (∀ v, Nat.card ((G.deleteEdges D).neighborSet v) ≤ 3) ∧
      2993 * Fintype.card V < 2000 * ((G.deleteEdges D).induce (↑Y : Set V)ᶜ).edgeFinset.card) ∨
    3003 * Fintype.card V < 2000 * (G.induce (↑Y : Set V)ᶜ).edgeFinset.card := by
  classical
  let x := ∑ v, (G.degree v - 3)
  have handshake : x + 3 * Fintype.card V = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => Nat.sub_add_cancel (minimum v))
    simpa [x,Finset.sum_add_distrib,mul_comm] using h
  by_cases small : 200*x ≤ Fintype.card V
  · left
    obtain ⟨D,sub,cost,cap⟩ := trim_to_max_degree_three G
    refine ⟨D,cap,?_⟩
    let H := G.deleteEdges D
    have lost := edges_after_deletion H Y
    have sumLe : (∑ v ∈ Y, H.degree v) ≤ ∑ v ∈ Y, G.degree v :=
      Finset.sum_le_sum fun v _ => H.degree_le_of_le (G.deleteEdges_le _)
    have before : H.edgeFinset.card = G.edgeFinset.card - D.card := by
      change (G.deleteEdges D).edgeFinset.card = _
      rw [edgeFinset_deleteEdges,Finset.card_sdiff_of_subset sub]
    change D.card ≤ x at cost
    change 2993 * Fintype.card V < 2000 * (H.induce (↑Y : Set V)ᶜ).edgeFinset.card
    omega
  · right
    have lost := edges_after_deletion G Y
    omega

end Erdos64.FixedOrdinaryGirth
