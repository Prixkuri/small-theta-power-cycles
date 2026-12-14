import Erdos64.ContractedDegrees
import Erdos64.SimpleBottom
import Erdos64.NoParallel

namespace Erdos64.HighEvenGirth

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private noncomputable def neighborEdge (b : contractedVertices G)
    (w : (simpleBottom G).neighborSet b) : ContractedIncidence G b.val := by
  let h := (show (simpleBottom G).Adj b w.val from w.property).2
  exact ⟨h.choose, by rw [h.choose_spec]; exact Sym2.mem_mk_left _ _⟩

private theorem neighborEdge_ends (b : contractedVertices G) (w : (simpleBottom G).neighborSet b) :
    contractedEnds (neighborEdge b w).val = s(b.val,w.val.val) :=
  (show (simpleBottom G).Adj b w.val from w.property).2.choose_spec

/-- Forgetting edge labels preserves degrees as soon as the ends identify
the edge. The statement refers only to genuine retained labels. -/
theorem simpleBottom_degree_eq_incidence (hf : ¬HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3)
    (b : contractedVertices G) :
    Nat.card ((simpleBottom G).neighborSet b) = Nat.card (ContractedIncidence G b.val) := by
  have hinj := contractedEnds_injective hf hlo
  have bij : Function.Bijective (neighborEdge b) := by
    constructor
    · intro x y he
      have h := (neighborEdge_ends b x).symm.trans
        ((congrArg (fun a : ContractedIncidence G b.val => contractedEnds a.val) he).trans
         (neighborEdge_ends b y))
      exact Subtype.ext (Subtype.ext (Sym2.congr_right.mp h))
    · rintro ⟨e,he⟩
      let w : contractedVertices G :=
        ⟨Sym2.Mem.other he, contractedEnds_mem hf hlo e (Sym2.other_mem he)⟩
      have hs : s(b.val,w.val) = contractedEnds e := Sym2.other_spec he
      have hne : b ≠ w := by
        intro h
        apply contractedEnds_not_isDiag hf e
        rw [←hs,Sym2.mk_isDiag_iff,h]
      let y : (simpleBottom G).neighborSet b := ⟨w,hne,e,hs.symm⟩
      exact ⟨y,Subtype.ext (hinj ((neighborEdge_ends b y).trans hs))⟩
  exact Nat.card_congr (Equiv.ofBijective _ bij)

theorem simpleBottom_edge_card (hf : ¬HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3)
    :
    Nat.card (simpleBottom G).edgeSet = Nat.card (ContractedEdge G) := by
  classical
  have hd (b : contractedVertices G) : (simpleBottom G).degree b = Nat.card (ContractedIncidence G b.val) := by
    simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using
      simpleBottom_degree_eq_incidence hf hlo b
  have hs := (simpleBottom G).sum_degrees_eq_twice_card_edges
  simp_rw [hd] at hs
  rw [contracted_handshake hf hlo] at hs
  have heq : (simpleBottom G).edgeFinset.card = Nat.card (simpleBottom G).edgeSet := by
    rw [edgeFinset,Set.toFinset_card,Nat.card_eq_fintype_card]
  omega

private theorem parity_of_flips {W : Type*} {F : SimpleGraph W} (P : W → Prop)
    {u v : W} (p : F.Walk u v) (hf : ∀ x y, s(x,y) ∈ p.edges → (P x ↔ ¬ P y)) :
    Even p.length ↔ (P u ↔ P v) := by
  classical
  induction p with
  | nil => simp
  | @cons u v z h p ih =>
    have hh := hf u v (List.mem_cons_self ..)
    have ht := ih (fun x y hm => hf x y (List.mem_cons_of_mem _ hm))
    rw [Walk.length_cons,Nat.even_add_one, ht]
    tauto

/-- An odd closed walk covered by a vertex set uses an edge whose two
endpoints belong to that set. -/
theorem odd_walk_covered_edge {W : Type*} {F : SimpleGraph W} (P : W → Prop)
    {u : W} (p : F.Walk u u) (hodd : ¬ Even p.length)
    (hcover : ∀ x y, s(x,y) ∈ p.edges → P x ∨ P y) :
    ∃ e ∈ p.edges, ∀ x ∈ e, P x := by
  classical
  by_contra h
  apply hodd
  refine (parity_of_flips P p ?_).mpr Iff.rfl
  intro x y hxy
  have hnot : ¬ (P x ∧ P y) := by
    rintro ⟨hx,hy⟩
    exact h ⟨s(x,y),hxy,fun z hz => (Sym2.mem_iff.mp hz).elim (· ▸ hx) (· ▸ hy)⟩
  have hor := hcover x y hxy
  tauto

private theorem real_anchor_adj {a b : contractedVertices G} {u v : V} (ha : a.val = .inr u)
    (hb : b.val = .inr v) (h : (simpleBottom G).Adj a b) :
    RealAdj G u v ∧ triangleBlock G u = .inr u ∧ triangleBlock G v = .inr v := by
  obtain ⟨_,e,he⟩ := h
  rw [ha,hb] at he
  cases e with
  | real r =>
    obtain ⟨edge,hr⟩ := r
    induction edge using Sym2.ind with
    | h x y =>
      change s(triangleBlock G x,triangleBlock G y) = _ at he
      change RealAdj G x y at hr
      rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩|⟨hx,hy⟩
      · obtain rfl := (triangleBlock_eq_inr_iff.1 hx).1
        obtain rfl := (triangleBlock_eq_inr_iff.1 hy).1
        exact ⟨hr,hx,hy⟩
      · obtain rfl := (triangleBlock_eq_inr_iff.1 hx).1
        obtain rfl := (triangleBlock_eq_inr_iff.1 hy).1
        exact ⟨(realEdgeGraph G).symm hr,hy,hx⟩
  | ordinary s w hs hw hd hk => simp [contractedEnds] at he
  | double w hs => simp [contractedEnds] at he

/-- An all-anchor odd closed walk in the actual bottom graph has a
selectable edge with both endpoints of actual degree three. -/
theorem odd_anchor_walk_trivalent_edge (hf : ¬HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3)
    {b : contractedVertices G} (p : (simpleBottom G).Walk b b) (hodd : ¬ Even p.length)
    (ha : ∀ e ∈ p.edges, ∀ a ∈ e, ∃ v : V, a.val = Sum.inr v) :
    ∃ e ∈ p.edges, ∀ a ∈ e, Nat.card ((simpleBottom G).neighborSet a) = 3 := by
  apply odd_walk_covered_edge _ p hodd
  intro a b hab
  obtain ⟨x,hx⟩ := ha _ hab a (Sym2.mem_mk_left ..)
  obtain ⟨y,hy⟩ := ha _ hab b (Sym2.mem_mk_right ..)
  obtain ⟨hadj,hbx,hby⟩ := real_anchor_adj hx hy ((simpleBottom G).mem_edgeSet.mp (p.edges_subset_edgeSet hab))
  rw [simpleBottom_degree_eq_incidence hf hlo a, simpleBottom_degree_eq_incidence hf hlo b,hx,hy]
  exact (hlo hadj.1).imp (anchor_of_degree_three_card hbx hf) (anchor_of_degree_three_card hby hf)

/-- Support-based formulation for selecting representatives of short cycle
edge sets. -/
theorem odd_anchor_cycle_select_edge (hf : ¬HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3)
    {b : contractedVertices G} (p : (simpleBottom G).Walk b b) (hodd : ¬ Even p.length)
    (ha : ∀ a ∈ p.support, ∃ v : V, a.val = Sum.inr v) :
    ∃ e ∈ p.edges, ∀ a ∈ e, Nat.card ((simpleBottom G).neighborSet a) = 3 := by
  apply odd_anchor_walk_trivalent_edge hf hlo p hodd
  intro e he a h
  induction e using Sym2.ind with
  | h x y =>
    rcases Sym2.mem_iff.mp h with rfl|rfl
    · exact ha _ (p.fst_mem_support_of_mem_edges he)
    · exact ha _ (p.snd_mem_support_of_mem_edges he)

/-- Degree and size bounds on the actual simple bottom graph. -/
theorem simpleBottom_bounds (hf : ¬HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3)
    (hd : ∀ v, 3 ≤ G.degree v) :
    (∀ b, 3 ≤ Nat.card ((simpleBottom G).neighborSet b)) ∧
    Fintype.card V ≤ 2 * Nat.card (simpleBottom G).edgeSet ∧
    Nat.card (simpleBottom G).edgeSet ≤ 3 * Fintype.card V := by
  rw [simpleBottom_edge_card hf hlo]
  exact ⟨fun b => (simpleBottom_degree_eq_incidence hf hlo b).symm ▸
    three_le_contracted_incidence hf hlo hd b,
    contracted_edge_card_lower hf hlo hd,contracted_edge_card_upper hf hlo⟩

private theorem anchor_ends_weight (hf : ¬ HasCycleLength G 4) (e : ContractedEdge G)
    {a b : V} (he : contractedEnds e = s(.inr a,.inr b)) : contractedWeight hf e = 1 := by
  cases e with
  | real r =>
    obtain ⟨edge,hr⟩ := r
    induction edge using Sym2.ind with
    | h x y =>
      change s(triangleBlock G x,triangleBlock G y) = _ at he
      change 1 + ((integralPortShares hf).share x y + (integralPortShares hf).share y x)/2 = 1
      obtain ⟨hx,hy⟩|⟨hx,hy⟩ := Sym2.eq_iff.mp he <;>
        rw [(integralPortShares hf).at_anchor _ _ _ hr hx,
          (integralPortShares hf).at_anchor _ _ _ ((realEdgeGraph G).symm hr) hy]
  | ordinary => rfl
  | double w hs => simp [contractedEnds] at he

theorem bottomWeight_two_anchors (hf : ¬ HasCycleLength G 4) (u v : V) :
    bottomWeight hf s(.inr u,.inr v) = 1 := by
  classical
  unfold bottomWeight
  split
  next h => exact anchor_ends_weight hf _ h.choose_spec
  next => rfl

theorem anchor_walk_edge_weight (hf : ¬HasCycleLength G 4) {a b : contractedVertices G}
    (p : (simpleBottom G).Walk a b) (h : ∀ x ∈ p.support, ∃ u : V, x.val = .inr u)
    (e : Sym2 (contractedVertices G)) (he : e ∈ p.edges) :
    bottomWeight hf (e.map Subtype.val) = 1 := by
  induction e using Sym2.ind with
  | h x y =>
    obtain ⟨u,hu⟩ := h x (p.fst_mem_support_of_mem_edges he)
    obtain ⟨v,hv⟩ := h y (p.snd_mem_support_of_mem_edges he)
    simpa only [Sym2.map_pair_eq,hu,hv] using (bottomWeight_two_anchors hf u v)

theorem anchor_walk_ne_three {a : contractedVertices G}
    (p : (simpleBottom G).Walk a a) (h : ∀ x ∈ p.support, ∃ u : V, x.val = .inr u) :
    p.length ≠ 3 := by
  intro hl
  obtain ⟨u,hu⟩ := h _ (p.getVert_mem_support 0)
  obtain ⟨v,hv⟩ := h _ (p.getVert_mem_support 1)
  obtain ⟨w,hw⟩ := h _ (p.getVert_mem_support 2)
  have huv := (real_anchor_adj hu hv (p.adj_getVert_succ (show 0 < p.length by omega))).1
  have hvw := (real_anchor_adj hv hw (p.adj_getVert_succ (show 1 < p.length by omega))).1
  have hw' := p.adj_getVert_succ (show 2 < p.length by omega)
  have hrep : p.getVert (2+1) = p.getVert 0 := by rw [show 2+1 = p.length by omega,Walk.getVert_length,Walk.getVert_zero]
  rw [hrep] at hw'
  have hwu := (real_anchor_adj hw hu hw').1
  exact huv.2 ⟨{u,v,w},is3Clique_iff.mpr ⟨u,v,w,huv.1,hwu.1.symm,hvw.1,rfl⟩,by simp,by simp⟩

theorem all_anchor_cycle_lifts (hf : ¬HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3)
    {a : contractedVertices G} (p : (simpleBottom G).Walk a a) (hp : p.IsCycle)
    (ha : ∀ x ∈ p.support, ∃ u : V, x.val = .inr u) : HasCycleLength G p.length := by
  have h := simpleBottom_lifts_cycle hf hlo p hp
  have he := anchor_walk_edge_weight hf p ha
  have hs : (p.edges.map fun e => bottomWeight hf (e.map Subtype.val)).sum = p.length := by
    have hm : (p.edges.map fun e => bottomWeight hf (e.map Subtype.val)) = p.edges.map fun _ => 1 :=
      List.map_congr_left (fun e h => he e h)
    rw [hm, List.map_const', List.sum_replicate_nat, Walk.length_edges]
    simp
  rwa [hs] at h

end Erdos64.HighEvenGirth
