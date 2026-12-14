import Erdos64.ReducedCore
import Mathlib.Combinatorics.SimpleGraph.ConcreteColorings

namespace Erdos64.HighEvenGirth

open SimpleGraph Erdos64.Nonbacktracking Erdos64.SpectralGrowth

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- A nonempty finite graph of minimum degree two has a cycle, including
when it has several connected components. -/
theorem not_acyclic_of_min_two [Nonempty V] (hmin : ∀ v, 2 ≤ G.degree v) : ¬ G.IsAcyclic := by
  classical
  intro ha
  let C := G.connectedComponentMk (Classical.choice (inferInstance : Nonempty V))
  letI : Fintype C := Fintype.ofFinite _
  have hdeg (v : C) : C.toSimpleGraph.degree v = G.degree v.val := by
    let equiv : C.toSimpleGraph.neighborSet v ≃ G.neighborSet v.val :=
      { toFun := fun y => ⟨y.val.val,y.property⟩
        invFun := fun y => ⟨⟨y.val,C.mem_supp_of_adj_mem_supp v.property y.property⟩,y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (C.toSimpleGraph.card_neighborSet_eq_degree v).symm.trans
      ((Fintype.card_congr equiv).trans (G.card_neighborSet_eq_degree v.val))
  have hc := (ha.isTree_connectedComponent C).card_edgeFinset
  have he := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
  have hh : ∑ _v : C, 2 ≤ ∑ v : C, C.toSimpleGraph.degree v :=
    Finset.sum_le_sum (fun v _ => hdeg v ▸ hmin v.val)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hh
  omega

set_option exponentiation.threshold 512 in
/-- The full logarithmic interval and its dyadic member for graphs of large
ordinary girth, with no upper bound on the original degrees. -/
theorem hasPowerCycle_of_ordinary_girth {n : ℕ} (hn : 2^(2^(400:ℕ)) ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hmin : ∀ v, 3 ≤ G.degree v)
    (hg : ⌈200000 * Real.logb 2 (Real.logb 2 (15*(n:ℝ)))⌉₊ ≤ G.girth) :
    HasPowerCycle G := by
  classical
  have hn₂ : 2 ≤ n := (show 2^1 ≤ 2^(2^(400:ℕ)) from
    Nat.pow_le_pow_right (by decide) (Nat.pow_pos (by decide : 0 < (2:ℕ)))).trans hn
  letI : Nonempty (Fin n) := ⟨⟨0,by clear hn; omega⟩⟩
  have cdeg (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (v : Fin n) :
      Nat.card (K.neighborSet v) = K.degree v :=
    Nat.card_eq_fintype_card.trans (K.card_neighborSet_eq_degree v)
  obtain ⟨H,hHG,hHd,hHe⟩ := exists_spanning_subgraph_with_degree_three_endpoint
    (G := G) (fun v => cdeg G v ▸ hmin v)
  have dmin (v) : 3 ≤ H.degree v := cdeg H v ▸ hHd v
  let Z := splitGraph H
  let φ : Z →g G := ⟨fun x => x.1, fun h => hHG ((splitProjection H).map_adj h)⟩
  have hi (v) : Set.InjOn φ (Z.neighborSet v) := splitProjection_injOn v
  have hd (v : SplitVertex H) : Z.degree v = 3 := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact split_neighbor_card_of_three_le v (dmin v.1)
  let N := Fintype.card (SplitVertex H)
  have hsize : N = 2 * H.edgeFinset.card := by
    have h := card_split_vertices (G := H) (fun v => (dmin v).trans' (by decide : 2 ≤ 3))
    have he : (Finset.univ.filter fun v => H.degree v = 2) = ∅ :=
      Finset.filter_false_of_mem (fun v _ => by have := dmin v; clear hn; omega)
    simpa [N, he] using h
  have hhi := edge_count_le_of_degree_three_endpoint (G := H) (fun ⦃_ _⦄ h => by
    simpa only [cdeg] using hHe h)
  have hlo : 3*n ≤ 2*H.edgeFinset.card := by
    have h : ∑ _v : Fin n, 3 ≤ ∑ v, H.degree v := Finset.sum_le_sum (fun v _ => dmin v)
    simpa [H.sum_degrees_eq_twice_card_edges, mul_comm] using h
  have hNhi : N ≤ 15*n := by simp only [Fintype.card_fin] at hhi; clear hn; omega
  have hNlo : 2*(n:ℝ)/5 ≤ N := by
    have h₂ : 3*n ≤ N := by clear hn; omega
    have hh : (3:ℝ)*n ≤ N := by exact_mod_cast h₂
    linarith only [hh]
  apply powerCycle_of_reduced_core φ hi (fun v => Or.inr (hd v)) (Or.inl (by
    simp [trivalent, hd]; clear hn; omega)) hn hNlo hNhi hg (scale:=1) (Or.inl rfl)
  intro t ht
  simpa using ht

set_option exponentiation.threshold 512 in
/-- The even-girth theorem with just the original minimum-degree and
even-cycle hypotheses when a bipartition of the original graph is given. -/
theorem bipartite_theorem_four {n : ℕ} (hn : 2^(2^(400:ℕ)) ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : G.Coloring Bool)
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hno : NoShortEvenCycle G (1000000 * Real.logb 2 (Real.logb 2 (n : ℝ)))) :
    HasPowerCycle G := by
  letI : Nonempty (Fin n) := ⟨⟨0, (Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le hn⟩⟩
  apply hasPowerCycle_of_ordinary_girth hn G hmin
  by_contra! h
  obtain ⟨v,p,hp,hl⟩ := G.exists_girth_eq_length.mpr
    (not_acyclic_of_min_two (fun v => (hmin v).trans' (by decide : 2 ≤ 3)))
  have he := (c.even_length_iff_congr p).mpr Iff.rfl
  have hh := (explicit_cutoff_bound hn).2
  rw [hl] at h
  exact hno p.length he (by
    have hh' := Nat.cast_lt (α:=ℝ).mpr h
    have hz := Nat.cast_nonneg (α:=ℝ) p.length
    linarith only [hh,hh',hz]) ⟨v,p,hp,rfl⟩

end Erdos64.HighEvenGirth
