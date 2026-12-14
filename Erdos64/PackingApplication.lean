import Erdos64.OrdinaryGirth
import Erdos64.WeightedCore
import Erdos64.MatchingDeletion

namespace Erdos64.HighEvenGirth
open SimpleGraph

variable {V X : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph X}

omit [Fintype V] [DecidableEq V] in
private theorem girth_of_exclusion {F : SimpleGraph V} {L : ℕ} (h : ¬ F.IsAcyclic)
    (hno : ∀ t ≤ L, ¬ HasCycleLength F t) : L ≤ F.girth := by
  obtain ⟨x,p,hp,hl⟩ := F.exists_girth_eq_length.mpr h
  by_contra! he
  exact hno _ (hl ▸ he.le) ⟨x,p,hp,rfl⟩

omit [DecidableEq V] in
theorem not_acyclic_of_excess (F : SimpleGraph V) (h : Nat.card V < Nat.card F.edgeSet) :
    ¬ F.IsAcyclic := by
  classical
  obtain ⟨C⟩ := exists_peeledCore F
  letI := C.finite_vertex
  letI : Fintype C.Vertex := Fintype.ofFinite _
  letI := C.nonempty_of_positive_excess h
  exact fun ha => not_acyclic_of_min_two (G:=C.graph) (fun v => by
    simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using C.minDegree v)
    (ha.embedding C.inclusion)

omit [Fintype V] [DecidableEq V] in
private theorem weight_le_length_bound {F H : SimpleGraph V} {x y : V} (q : F.Walk x y) :
    q.length ≤ subdivisionWeight H q := by
  classical
  rw [← q.length_edges]
  unfold subdivisionWeight
  induction q.edges with
  | nil => simp
  | cons e rest ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    split <;> omega

omit [Fintype V] [DecidableEq V] in
private theorem edges_inclusion {F H : SimpleGraph V} (h : H ≤ F) {x y : V} (p : H.Walk x y) :
    (p.mapLe h).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons ha p ih => exact congrArg (List.cons _) ih

omit [Fintype V] [DecidableEq V] in
private theorem weight_of_heavy {F H : SimpleGraph V} (hHF : H ≤ F) {x y : V} (p : H.Walk x y) :
    subdivisionWeight H (p.mapLe hHF) = 2*p.length := by
  classical
  unfold subdivisionWeight
  rw [edges_inclusion]
  have h : (p.edges.map fun e => if e ∈ H.edgeSet then 2 else 1) =
      p.edges.map (fun _ => 2) := by
    exact List.map_congr_left (fun e he => if_pos (p.edges_subset_edgeSet he))
  simp [h, Nat.mul_comm]

private theorem good_edges_graph {F H : SimpleGraph V} [DecidableRel F.Adj]
    (R U : Finset (Sym2 V)) (hR : R ⊆ F.edgeFinset)
    (hUF : U ⊆ F.edgeFinset) (hUH : ∀ e ∈ U, e ∉ H.edgeSet)
    (hmiss : ∀ e ∈ U, ∀ x ∈ e, ∀ f ∈ R, x ∉ f) (hmin : ∀ v, 3 ≤ F.degree v) :
    let B := F.deleteEdges (R : Set (Sym2 V))
    ∃ K : SimpleGraph V, K ≤ B ∧ (∀ ⦃x y⦄, K.Adj x y → ¬ H.Adj x y) ∧
      (∀ d : K.Dart, 3 ≤ B.degree d.fst) ∧ U.card = Nat.card K.edgeSet := by
  classical
  let K := fromEdgeSet (U : Set (Sym2 V))
  have hE : K.edgeSet = ↑U := by
    ext e
    simp only [K, edgeSet_fromEdgeSet, Set.mem_diff, Set.mem_setOf_eq, Finset.mem_coe]
    exact ⟨And.left, fun h => ⟨h,F.not_isDiag_of_mem_edgeSet (F.mem_edgeFinset.mp (hUF h))⟩⟩
  refine ⟨K,?_,?_,?_,?_⟩
  · intro x y h
    have hmem : s(x,y) ∈ U := h.1
    exact deleteEdges_adj.mpr ⟨F.mem_edgeFinset.mp (hUF hmem),fun hm =>
      hmiss _ hmem x (Sym2.mem_mk_left ..) _ hm (Sym2.mem_mk_left ..)⟩
  · intro x y h hh
    exact hUH _ h.1 hh
  · intro d
    have he : d.edge ∈ U := d.adj.1
    have hg := deletion_degree_loss F R hR d.fst
    have hem : R.filter (d.fst ∈ ·) = ∅ := by
      exact Finset.filter_false_of_mem (fun e hm => hmiss _ he _ (Sym2.mem_mk_left ..) e hm)
    simp only [hem, Finset.card_empty, Nat.add_zero] at hg
    rw [hg]
    exact hmin _
  · rw [hE]
    change U.card = Nat.card ↥U
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]

set_option exponentiation.threshold 512 in
/-- Given the chosen matching and its two untouched edges per short cycle,
the three cases of Section 1.4 all produce an actual cycle of the original
graph. H is the set of heavy edges of the simple bottom graph F. -/
theorem powerCycle_of_packed_bottom [Nonempty V] (F H : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel H.Adj] (hHF : H ≤ F) (hmin : ∀ v, 3 ≤ F.degree v)
    {n : ℕ} (hn : 2^(2^(400:ℕ)) ≤ n)
    (hlo : n ≤ 2*F.edgeFinset.card) (hhi : F.edgeFinset.card ≤ 3*n)
    (R U : Finset (Sym2 V))
    (hR : R ⊆ F.edgeFinset \ H.edgeFinset) (hU : U ⊆ F.edgeFinset \ H.edgeFinset)
    (hfive : 5*R.card ≤ (F.edgeFinset \ H.edgeFinset).card) (htwo : 2*R.card ≤ U.card)
    (hd : ∀ e ∈ R, ∀ v ∈ e, F.degree v = 3)
    (hm : ∀ e ∈ R, ∀ f ∈ R, e ≠ f → ∀ v ∈ e, v ∉ f)
    (hmiss : ∀ e ∈ U, ∀ v ∈ e, ∀ f ∈ R, v ∉ f)
    (hno : ∀ t ≤ ⌈200000*Real.logb 2 (Real.logb 2 (15*(n:ℝ)))⌉₊,
      ¬ HasCycleLength (F.deleteEdges (R : Set (Sym2 V))) t)
    (lift : ∀ (x : V) (q : F.Walk x x), q.IsCycle → HasCycleLength G (subdivisionWeight H q)) :
    HasPowerCycle G := by
  classical
  let B := F.deleteEdges (R : Set (Sym2 V))
  let w := (F.edgeFinset \ H.edgeFinset).card
  have hrF : R ⊆ F.edgeFinset := fun e he => (Finset.mem_sdiff.mp (hR he)).1
  have hedge : H.edgeFinset ⊆ F.edgeFinset := edgeFinset_mono hHF
  have hweight : H.edgeFinset.card + w = F.edgeFinset.card := by
    simpa only [Nat.add_comm H.edgeFinset.card] using Finset.card_sdiff_add_card_eq_card hedge
  have hHB : H ≤ B := by
    intro x y h
    exact deleteEdges_adj.mpr ⟨hHF h,fun hm =>
      (Finset.mem_sdiff.mp (hR hm)).2 (H.mem_edgeFinset.mpr h)⟩
  by_cases hsmall : 8*w < F.edgeFinset.card
  · have hsum : 3 * Fintype.card V ≤ 2 * F.edgeFinset.card := by
      have q : ∑ _v : V, 3 ≤ ∑ v, F.degree v := Finset.sum_le_sum (fun v _ => hmin v)
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
        Nat.mul_comm (Fintype.card V), F.sum_degrees_eq_twice_card_edges] using q
    have hexc : Fintype.card V < H.edgeFinset.card := by clear hn; omega
    have hcycle := not_acyclic_of_excess H (by
      simpa only [Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card] using hexc)
    apply powerCycle_of_few_light_edges F H hmin hHF w
      (by simpa only [Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card] using hweight)
      (by simpa only [Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card] using hsmall) hn
      (by simpa only [Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card] using hlo)
      (by simpa only [Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card] using hhi)
      (girth_of_exclusion hcycle (fun t ht ⟨x,p,hp,hl⟩ =>
        hno t ht ⟨x,p.mapLe hHB,hp.mapLe hHB, by simpa using hl⟩))
    rintro t ⟨x,p,hp,rfl⟩
    simpa only [weight_of_heavy hHF] using lift x (p.mapLe hHF) (hp.mapLe hHF)
  · obtain ⟨hB,hb,he⟩ := matching_deletion_counts F R hrF hmin hd hm
    apply powerCycle_of_weighted_base B H hHB hB hn hlo hhi (by clear hn; omega)
      hfive he hweight hb
    · intro _
      obtain ⟨K,hK,hKH,hKd,hKe⟩ := good_edges_graph (H:=H) R U hrF
        (fun _ h => (Finset.mem_sdiff.mp (hU h)).1)
        (fun _ h hh => (Finset.mem_sdiff.mp (hU h)).2 (H.mem_edgeFinset.mpr hh)) hmiss hmin
      exact ⟨K,hK,hKH,hKd,htwo.trans_eq hKe⟩
    · apply subdivision_le_girth H hHB
      · apply not_acyclic_of_min_two
        rintro (x|e)
        · rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
            subdivision_old_degree B H hHB, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
          exact hB x
        · rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, subdivision_new_degree]
      · intro x p hp
        apply le_trans _ (weight_le_length_bound p)
        exact le_of_not_ge (fun h => hno _ h ⟨x,p,hp,rfl⟩)
    · intro x p hp
      have h := lift x (p.mapLe (F.deleteEdges_le _)) (hp.mapLe _)
      simpa only [subdivisionWeight, edges_inclusion] using h

end Erdos64.HighEvenGirth
