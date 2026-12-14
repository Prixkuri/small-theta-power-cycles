import Erdos64.HighEvenGirth
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace Erdos64.HighEvenGirth

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Two distinct common neighbours of two distinct vertices give an actual
four-step simple cycle, including when one or both diagonals are present. -/
theorem common_neighbor_unique_of_no_four (hf : ¬ HasCycleLength G 4)
    {u v a b : V} (huv : u ≠ v) (hua : G.Adj u a) (hva : G.Adj v a)
    (hub : G.Adj u b) (hvb : G.Adj v b) : a = b := by
  by_contra hab
  apply hf
  refine ⟨u, .cons hua (.cons hva.symm (.cons hvb (.cons hub.symm .nil))), ?_, rfl⟩
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  simp [Walk.edges_cons, Walk.support_cons, huv, huv.symm, hab,
    hua.ne, hua.ne.symm, hva.ne.symm, hub.ne, hub.ne.symm, hvb.ne]

/-- Distinct triangles are edge-disjoint in a graph with no four-cycle. -/
theorem triangle_eq_of_shared_edge (hf : ¬ HasCycleLength G 4)
    {s t : Finset V} (hs : G.IsNClique 3 s) (ht : G.IsNClique 3 t)
    {u v : V} (huv : u ≠ v) (hus : u ∈ s) (hvs : v ∈ s)
    (hut : u ∈ t) (hvt : v ∈ t) : s = t := by
  classical
  by_contra hne
  have hst : ¬ s ⊆ t := fun h => hne (Finset.eq_of_subset_of_card_le h
    (ht.card_eq.trans hs.card_eq.symm).le)
  have hts : ¬ t ⊆ s := fun h => hne (Finset.eq_of_subset_of_card_le h
    (hs.card_eq.trans ht.card_eq.symm).le).symm
  obtain ⟨a, has, hat⟩ := Finset.not_subset.mp hst
  obtain ⟨b, hbt, hbs⟩ := Finset.not_subset.mp hts
  have heq := common_neighbor_unique_of_no_four hf huv
    (hs.isClique hus has (fun h => hat (h ▸ hut)))
    (hs.isClique hvs has (fun h => hat (h ▸ hvt)))
    (ht.isClique hut hbt (fun h => hbs (h ▸ hus)))
    (ht.isClique hvt hbt (fun h => hbs (h ▸ hvs)))
  exact hat (heq ▸ hbt)

section Blocks

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The two other vertices of any triangle at a degree-three vertex occupy
two of its three neighbours. Two such pairs overlap. -/
theorem triangle_eq_at_degree_three (hf : ¬ HasCycleLength G 4)
    {v : V} (hv : G.degree v = 3) {s t : Finset V}
    (hs : G.IsNClique 3 s) (ht : G.IsNClique 3 t) (hvs : v ∈ s) (hvt : v ∈ t) :
    s = t := by
  have sub {p : Finset V} (hp : G.IsNClique 3 p) (hvp : v ∈ p) :
      p.erase v ⊆ G.neighborFinset v := by
    intro x hx
    obtain ⟨hne, hxp⟩ := Finset.mem_erase.mp hx
    exact (mem_neighborFinset G v x).mpr (hp.isClique hvp hxp hne.symm)
  obtain ⟨x, hx⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (sub hs hvs) (sub ht hvt) (by
      rw [Finset.card_erase_of_mem hvs, Finset.card_erase_of_mem hvt, hs.card_eq, ht.card_eq]
      change G.degree v < _
      omega)
  obtain ⟨hxs, hxt⟩ := Finset.mem_inter.mp hx
  exact triangle_eq_of_shared_edge hf hs ht (Finset.mem_erase.mp hxs).1 (Finset.mem_erase.mp hxs).2 hvs
    (Finset.mem_erase.mp hxt).2 hvt

/-- Before suppressing degree-two high anchors, a low triangle corner is
labelled by its triangle. All remaining vertices retain their original label.
The first summand can therefore represent either a T block or a petal. -/
noncomputable def triangleBlock (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Finset V ⊕ V := by
  classical
  exact if h : G.degree v = 3 ∧ ∃ s : Finset V, G.IsNClique 3 s ∧ v ∈ s then
    .inl h.2.choose else .inr v

theorem triangleBlock_eq_inl_iff (hf : ¬ HasCycleLength G 4) {v : V} {s : Finset V} :
    triangleBlock G v = .inl s ↔ G.degree v = 3 ∧ G.IsNClique 3 s ∧ v ∈ s := by
  classical
  unfold triangleBlock
  split
  next h =>
    rw [Sum.inl.injEq]
    constructor
    · rintro rfl
      exact ⟨h.1, h.2.choose_spec⟩
    · rintro ⟨_, hs, hv⟩
      exact triangle_eq_at_degree_three hf h.1 h.2.choose_spec.1 hs h.2.choose_spec.2 hv
  next h =>
    constructor
    · intro he
      cases he
    · rintro ⟨hd, hs, hv⟩
      exact (h ⟨hd, s, hs, hv⟩).elim

theorem triangleBlock_eq_inr_iff {u v : V} :
    triangleBlock G u = .inr v ↔ u = v ∧
      ¬ (G.degree u = 3 ∧ ∃ s : Finset V, G.IsNClique 3 s ∧ u ∈ s) := by
  classical
  unfold triangleBlock
  split <;> simp_all

/-- A real edge is an original edge outside every triangle. Its endpoint
labels are distinct, so the real-edge part of the contraction has no loops. -/
def RealAdj (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ¬ ∃ s : Finset V, G.IsNClique 3 s ∧ u ∈ s ∧ v ∈ s

theorem realAdj_distinct_blocks (hf : ¬ HasCycleLength G 4) {u v : V} (h : RealAdj G u v) :
    triangleBlock G u ≠ triangleBlock G v := by
  intro he
  cases hv : triangleBlock G v with
  | inl s =>
    obtain ⟨_, hs, hus⟩ := (triangleBlock_eq_inl_iff hf).1 (he.trans hv)
    obtain ⟨_, _, hvs⟩ := (triangleBlock_eq_inl_iff hf).1 hv
    exact h.2 ⟨s, hs, hus, hvs⟩
  | inr x =>
    exact h.1.ne ((triangleBlock_eq_inr_iff.1 (he.trans hv)).1.trans
      (triangleBlock_eq_inr_iff.1 hv).1.symm)

/-- The original edges kept by the contraction. Their edge subtype retains
their identity even when two different edges acquire the same block ends. -/
def realEdgeGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj := RealAdj G
  symm := by
    rintro u v ⟨ha, h⟩
    refine ⟨ha.symm, ?_⟩
    rintro ⟨s, hs, hvs, hus⟩
    exact h ⟨s, hs, hus, hvs⟩
  loopless := fun v h => G.loopless v h.1

theorem realAdj_at_low_triangle_iff (hf : ¬ HasCycleLength G 4) {v w : V}
    (hd : G.degree v = 3) {s : Finset V} (hs : G.IsNClique 3 s) (hv : v ∈ s) :
    RealAdj G v w ↔ G.Adj v w ∧ w ∉ s := by
  constructor
  · rintro ⟨ha,hn⟩
    exact ⟨ha, fun hw => hn ⟨s,hs,hv,hw⟩⟩
  · rintro ⟨ha,hn⟩
    refine ⟨ha, ?_⟩
    rintro ⟨t,ht,hvt,hwt⟩
    exact hn (triangle_eq_at_degree_three hf hd ht hs hvt hv ▸ hwt)

/-- Exactly one original external edge meets each low corner of a triangle:
the other two neighbours are precisely the other two triangle corners. -/
theorem low_corner_unique_real_neighbor (hf : ¬ HasCycleLength G 4) {v : V}
    (hd : G.degree v = 3) {s : Finset V} (hs : G.IsNClique 3 s) (hv : v ∈ s) :
    ∃! w, RealAdj G v w := by
  classical
  let inside := s.erase v
  have sub : inside ⊆ G.neighborFinset v := by
    intro x hx
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
    exact (G.mem_neighborFinset v x).2 (hs.isClique hv hm hne.symm)
  have cnt : ((G.neighborFinset v) \ inside).card = 1 := by
    rw [Finset.card_sdiff_of_subset sub, show inside.card = 2 by
      rw [Finset.card_erase_of_mem hv, hs.card_eq]]
    change G.degree v - 2 = 1
    omega
  have mem (w : V) : w ∈ (G.neighborFinset v) \ inside ↔ RealAdj G v w := by
    rw [realAdj_at_low_triangle_iff hf hd hs hv, Finset.mem_sdiff, G.mem_neighborFinset]
    constructor
    · rintro ⟨ha, hn⟩
      exact ⟨ha, fun hw => hn (Finset.mem_erase.mpr ⟨ha.ne.symm, hw⟩)⟩
    · rintro ⟨ha, hn⟩
      exact ⟨ha, fun hw => hn (Finset.mem_erase.mp hw).2⟩
  obtain ⟨w,hw⟩ := Finset.card_eq_one.1 cnt
  refine ⟨w,(mem w).1 (hw ▸ Finset.mem_singleton_self _), ?_⟩
  intro z hz
  exact Finset.mem_singleton.1 (hw ▸ (mem z).2 hz)

/-- Real and virtual edges of the labelled multigraph before suppressing
anchors of degree two. A virtual edge is indexed by its original triangle
and its high corner. -/
abbrev TriangleBlockEdge (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (realEdgeGraph G).edgeSet ⊕ {p : Finset V × V //
    G.IsNClique 3 p.1 ∧ p.2 ∈ p.1 ∧ G.degree p.2 ≠ 3}

noncomputable def triangleBlockEnds (e : TriangleBlockEdge G) : Sym2 (Finset V ⊕ V) :=
  match e with
  | .inl real => real.1.map (triangleBlock G)
  | .inr p => s(Sum.inl p.1.1, Sum.inr p.1.2)

theorem triangleBlockEnds_not_isDiag (hf : ¬ HasCycleLength G 4) (e : TriangleBlockEdge G) :
    ¬ (triangleBlockEnds e).IsDiag := by
  rcases e with ⟨a, ha⟩ | p
  · induction a using Sym2.ind with
    | h u v =>
      exact fun h => realAdj_distinct_blocks hf ha (Sym2.mk_isDiag_iff.1 h)
  · exact fun h => Sum.noConfusion (Sym2.mk_isDiag_iff.1 h)

/-- Each triangle has at most one high corner in the edge-minimal graph. -/
theorem triangle_high_unique
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3)
    {s : Finset V} (hs : G.IsNClique 3 s) {u v : V}
    (hu : u ∈ s) (hv : v ∈ s) (hdu : G.degree u ≠ 3) (hdv : G.degree v ≠ 3) :
    u = v := by
  by_contra h
  exact (hlo (hs.isClique hu hv h)).elim hdu hdv

/-- A virtual edge connects the block of two actual low corners to the
singleton block of its high corner. -/
theorem virtual_edge_corners (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3)
    {s : Finset V} (hs : G.IsNClique 3 s) {v : V} (hv : v ∈ s) (hd : G.degree v ≠ 3) :
    ∃ x y, x ≠ y ∧ x ≠ v ∧ y ≠ v ∧ s.erase v = {x, y} ∧
      triangleBlock G x = .inl s ∧ triangleBlock G y = .inl s ∧
      triangleBlock G v = .inr v := by
  have hc : (s.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hs.card_eq]
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.1 hc
  have hx : x ∈ s.erase v := by simp [hpair]
  have hy : y ∈ s.erase v := by simp [hpair]
  have corner (z : V) (hz : z ∈ s.erase v) : triangleBlock G z = .inl s := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hz
    exact (triangleBlock_eq_inl_iff hf).2
      ⟨(hlo (hs.isClique hmem hv hne)).resolve_right hd, hs, hmem⟩
  exact ⟨x, y, hxy, (Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hy).1,
    hpair, corner x hx, corner y hy, triangleBlock_eq_inr_iff.2 ⟨rfl, fun h => hd h.1⟩⟩

/-- At a degree-four anchor incident with two distinct triangles, their other
four corners exhaust its neighbours. In particular there is no incident real
edge that would be lost on suppressing this anchor. -/
theorem degree_four_neighbors (hf : ¬ HasCycleLength G 4) {v : V} (hd : G.degree v = 4)
    {s t : Finset V} (hs : G.IsNClique 3 s) (ht : G.IsNClique 3 t)
    (hvs : v ∈ s) (hvt : v ∈ t) (hne : s ≠ t) :
    s.erase v ∪ t.erase v = G.neighborFinset v := by
  have hsub (p : Finset V) (hp : G.IsNClique 3 p) (hv : v ∈ p) :
      p.erase v ⊆ G.neighborFinset v := by
    intro x hx
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hx
    exact (G.mem_neighborFinset v x).2 (hp.isClique hv hm hn.symm)
  have hdis : Disjoint (s.erase v) (t.erase v) := by
    apply Finset.disjoint_left.mpr
    intro x hxs hxt
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hxs
    exact hne (triangle_eq_of_shared_edge hf hs ht hn hm hvs (Finset.mem_erase.mp hxt).2 hvt)
  apply Finset.eq_of_subset_of_card_le (Finset.union_subset (hsub s hs hvs) (hsub t ht hvt))
  rw [Finset.card_union_of_disjoint hdis, Finset.card_erase_of_mem hvs,
    Finset.card_erase_of_mem hvt, hs.card_eq, ht.card_eq]
  exact hd.le

noncomputable def trianglesAt (G : SimpleGraph V) (v : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun s => G.IsNClique 3 s ∧ v ∈ s)

omit [DecidableRel G.Adj] in
@[simp] theorem mem_trianglesAt {v : V} {s : Finset V} :
    s ∈ trianglesAt G v ↔ G.IsNClique 3 s ∧ v ∈ s := by
  classical
  simp [trianglesAt]

def Suppressed (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v = 4 ∧ (trianglesAt G v).card = 2

theorem suppressed_not_real (hf : ¬ HasCycleLength G 4) {v : V} (hv : Suppressed G v) (u : V) :
    ¬ RealAdj G v u := by
  obtain ⟨s,t,hne,hst⟩ := Finset.card_eq_two.1 hv.2
  have hs : s ∈ trianglesAt G v := by simp [hst]
  have ht : t ∈ trianglesAt G v := by simp [hst]
  obtain ⟨hcs,hvs⟩ := mem_trianglesAt.1 hs
  obtain ⟨hct,hvt⟩ := mem_trianglesAt.1 ht
  intro hu
  have hnb := (G.mem_neighborFinset v u).2 hu.1
  rw [← degree_four_neighbors hf hv.1 hcs hct hvs hvt hne] at hnb
  obtain h | h := Finset.mem_union.1 hnb
  · exact hu.2 ⟨s,hcs,hvs,(Finset.mem_erase.mp h).2⟩
  · exact hu.2 ⟨t,hct,hvt,(Finset.mem_erase.mp h).2⟩

/-- Edges of F carry their original identities. The third constructor is
the double virtual edge replacing both virtual edges at a suppressed anchor. -/
inductive ContractedEdge (G : SimpleGraph V) [DecidableRel G.Adj] where
  | real (e : (realEdgeGraph G).edgeSet)
  | ordinary (s : Finset V) (v : V) (hs : G.IsNClique 3 s) (hv : v ∈ s)
      (hd : G.degree v ≠ 3) (keep : ¬ Suppressed G v)
  | double (v : V) (remove : Suppressed G v)

private def contractedEdgeCode (e : ContractedEdge G) : Sym2 V ⊕ (Finset V × V) ⊕ V :=
  match e with
  | .real r => .inl r.1
  | .ordinary s v .. => .inr (.inl (s,v))
  | .double v _ => .inr (.inr v)

instance : Finite (ContractedEdge G) := by
  apply Finite.of_injective contractedEdgeCode
  rintro (⟨r,hr⟩ | ⟨s,v,hs,hv,hd,hk⟩ | ⟨v,hv⟩)
    (⟨r',hr'⟩ | ⟨s',v',hs',hv',hd',hk'⟩ | ⟨v',hv'⟩) eq <;>
    simp_all [contractedEdgeCode]

noncomputable def doublePetals {v : V} (h : Suppressed G v) : Finset V × Finset V :=
  let pairs := Finset.card_eq_two.1 h.2
  (pairs.choose, pairs.choose_spec.choose)

theorem doublePetals_spec {v : V} (h : Suppressed G v) :
    (doublePetals h).1 ≠ (doublePetals h).2 ∧
    trianglesAt G v = {(doublePetals h).1, (doublePetals h).2} :=
  (Finset.card_eq_two.1 h.2).choose_spec.choose_spec

noncomputable def contractedEnds (e : ContractedEdge G) : Sym2 (Finset V ⊕ V) :=
  match e with
  | .real r => r.1.map (triangleBlock G)
  | .ordinary s v .. => s(Sum.inl s, Sum.inr v)
  | .double _ h => s(Sum.inl (doublePetals h).1, Sum.inl (doublePetals h).2)

theorem contractedEnds_not_isDiag (hf : ¬ HasCycleLength G 4) (e : ContractedEdge G) :
    ¬ (contractedEnds e).IsDiag := by
  cases e with
  | real r => exact triangleBlockEnds_not_isDiag hf (.inl r)
  | ordinary s v hs hv hd keep => exact fun h => Sum.noConfusion (Sym2.mk_isDiag_iff.1 h)
  | double v hv =>
    exact fun h => (doublePetals_spec hv).1 (Sum.inl.inj (Sym2.mk_isDiag_iff.1 h))

/-- Count a suppressed anchor with one of its two petals. This partitions all
original vertices into sets of size at most three on the surviving labels. -/
noncomputable def contractedOwner (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Finset V ⊕ V := by
  classical
  exact if h : Suppressed G v then .inl (doublePetals h).1 else triangleBlock G v

theorem contractedOwner_inl_spec (hf : ¬ HasCycleLength G 4) (v : V) {s : Finset V}
    (h : contractedOwner G v = .inl s) : G.IsNClique 3 s ∧ v ∈ s := by
  classical
  unfold contractedOwner at h
  split at h
  next hsup =>
    cases Sum.inl.inj h
    apply mem_trianglesAt.mp
    rw [(doublePetals_spec hsup).2]
    exact Finset.mem_insert_self .. 
  next =>
    exact ((triangleBlock_eq_inl_iff hf).1 h).2

theorem contractedOwner_inr_spec (v : V) {w : V} (h : contractedOwner G v = .inr w) :
    v = w ∧ ¬ Suppressed G v := by
  classical
  unfold contractedOwner at h
  split at h
  · contradiction
  next hsup => exact ⟨(triangleBlock_eq_inr_iff.1 h).1, hsup⟩

noncomputable def contractedVertices (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset V ⊕ V) := Finset.univ.image (contractedOwner G)

theorem card_le_three_mul_contracted (hf : ¬ HasCycleLength G 4) :
    Fintype.card V ≤ 3 * (contractedVertices G).card := by
  classical
  let fiber (b : Finset V ⊕ V) := Finset.univ.filter (fun v => contractedOwner G v = b)
  have hfib (b : Finset V ⊕ V) (hb : b ∈ contractedVertices G) : (fiber b).card ≤ 3 := by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hb
    cases b with
    | inl s =>
      have hs : fiber (.inl s) ⊆ s := fun w hw =>
        (contractedOwner_inl_spec hf w (Finset.mem_filter.mp hw).2).2
      exact (Finset.card_le_card hs).trans_eq (contractedOwner_inl_spec hf v hv).1.card_eq
    | inr u =>
      have hs : fiber (.inr u) ⊆ {u} := fun w hw =>
        Finset.mem_singleton.mpr (contractedOwner_inr_spec w (Finset.mem_filter.mp hw).2).1
      exact (Finset.card_le_card hs).trans (by simp)
  calc
    Fintype.card V = ∑ b ∈ contractedVertices G, (fiber b).card :=
      Finset.card_eq_sum_card_image (contractedOwner G) Finset.univ
    _ ≤ ∑ _ ∈ contractedVertices G, 3 := Finset.sum_le_sum hfib
    _ = _ := by simp [Nat.mul_comm]

theorem triangle_mem_contractedVertices (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3)
    {s : Finset V} (hs : G.IsNClique 3 s) : Sum.inl s ∈ contractedVertices G := by
  classical
  obtain ⟨a,b,c,hab,_,_,hs'⟩ := is3Clique_iff.mp hs
  have corner (v : V) (hv : v ∈ s) (hd : G.degree v = 3) : Sum.inl s ∈ contractedVertices G := by
    apply Finset.mem_image.mpr
    have keep : ¬ Suppressed G v := fun h => by have := h.1; omega
    exact ⟨v, Finset.mem_univ _, by
      simpa [contractedOwner, keep] using (triangleBlock_eq_inl_iff hf).2 ⟨hd,hs,hv⟩⟩
  rcases hlo hab with ha | hb
  · exact corner a (by simp [hs']) ha
  · exact corner b (by simp [hs']) hb

theorem contractedEnds_mem (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃u v⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3)
    (e : ContractedEdge G) {b : Finset V ⊕ V} (hb : b ∈ contractedEnds e) :
    b ∈ contractedVertices G := by
  classical
  have keep {v : V} (hv : ¬ Suppressed G v) : triangleBlock G v ∈ contractedVertices G := by
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, by simp [contractedOwner,hv]⟩
  cases e with
  | real r =>
    obtain ⟨edge,he⟩ := r
    induction edge using Sym2.ind with
    | h u v =>
      change RealAdj G u v at he
      rcases Sym2.mem_iff.mp hb with rfl | rfl
      · exact keep fun h => suppressed_not_real hf h v he
      · exact keep fun h => suppressed_not_real hf h u ((realEdgeGraph G).symm he)
  | ordinary s v hs hv hd hkeep =>
    rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact triangle_mem_contractedVertices hf hlo hs
    · rw [← (triangleBlock_eq_inr_iff (G := G)).2
        (show v = v ∧ _ from ⟨rfl, fun h => hd h.1⟩)]
      exact keep hkeep
  | double v h =>
    have hpair := (doublePetals_spec h).2
    rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact triangle_mem_contractedVertices hf hlo
        (mem_trianglesAt.1 (show (doublePetals h).1 ∈ trianglesAt G v by simp [hpair])).1
    · exact triangle_mem_contractedVertices hf hlo
        (mem_trianglesAt.1 (show (doublePetals h).2 ∈ trianglesAt G v by simp [hpair])).1

omit [DecidableRel G.Adj] [Fintype V] in
/-- The two options at a T-block or an ordinary virtual turn are paths in
the original graph, with all their vertices in the original triangle. -/
theorem triangle_turn_routes {s : Finset V} (hs : G.IsNClique 3 s) {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ 2) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = l ∧ ∀ v ∈ p.support, v ∈ s := by
  have hn : (s.erase x).erase y ≠ ∅ := by
    intro he
    have hc := congrArg Finset.card he
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm,hy⟩),
      Finset.card_erase_of_mem hx, hs.card_eq] at hc
    contradiction
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  obtain ⟨hzy, hzx, hzs⟩ := (Finset.mem_erase.mp hz).imp_right Finset.mem_erase.mp
  have ha := hs.isClique hx hy hxy
  rcases (show l = 1 ∨ l = 2 by omega) with rfl | rfl
  · exact ⟨.cons ha .nil, by simp [Walk.isPath_def, hxy], rfl, by simpa using ⟨hx,hy⟩⟩
  · refine ⟨.cons (hs.isClique hx hzs hzx.symm) (.cons (hs.isClique hzs hy hzy) .nil),
      by simp [Walk.isPath_def, hzx.symm, hxy, hzy], rfl, ?_⟩
    simpa using ⟨hx,hzs,hy⟩

omit [DecidableRel G.Adj] [Fintype V] in
/-- A double virtual edge has a simple route of each length 2, 3 and 4
between the actual selected low corners. All vertices stay in its two
triangles. No assumption about how the rest of the cycle is routed is needed
for this local assertion. -/
theorem double_virtual_routes (hf : ¬ HasCycleLength G 4) {s t : Finset V}
    (hs : G.IsNClique 3 s) (ht : G.IsNClique 3 t) (hne : s ≠ t) {v x y z w : V}
    (hvs : v ∈ s) (hvt : v ∈ t) (hx : x ∈ s.erase v) (hy : y ∈ s.erase v)
    (hz : z ∈ t.erase v) (hw : w ∈ t.erase v) (hxy : x ≠ y) (hzw : z ≠ w)
    {l : ℕ} (hl₂ : 2 ≤ l) (hl₄ : l ≤ 4) :
    ∃ p : G.Walk x z, p.IsPath ∧ p.length = l ∧ ∀ a ∈ p.support, a ∈ s ∪ t := by
  have cross {i j : V} (hi : i ∈ s.erase v) (hj : j ∈ t.erase v) : i ≠ j := by
    rintro rfl
    exact hne (triangle_eq_of_shared_edge hf hs ht (Finset.mem_erase.mp hi).1
      (Finset.mem_erase.mp hi).2 hvs (Finset.mem_erase.mp hj).2 hvt)
  have hxz := cross hx hz
  have hxw := cross hx hw
  have hyz := cross hy hz
  have hyw := cross hy hw
  obtain ⟨hxv,hxs⟩ := Finset.mem_erase.mp hx
  obtain ⟨hyv,hys⟩ := Finset.mem_erase.mp hy
  obtain ⟨hzv,hzt⟩ := Finset.mem_erase.mp hz
  obtain ⟨hwv,hwt⟩ := Finset.mem_erase.mp hw
  have axv := hs.isClique hxs hvs hxv
  have axy := hs.isClique hxs hys hxy
  have ayv := hs.isClique hys hvs hyv
  have avz := ht.isClique hvt hzt hzv.symm
  have avw := ht.isClique hvt hwt hwv.symm
  have awz := ht.isClique hwt hzt hzw.symm
  rcases (show l = 2 ∨ l = 3 ∨ l = 4 by omega) with rfl | rfl | rfl
  · refine ⟨.cons axv (.cons avz .nil), by simp [Walk.isPath_def, hxv,hxz,hzv.symm], rfl, ?_⟩
    simp [hxs,hvs,hzt]
  · refine ⟨.cons axy (.cons ayv (.cons avz .nil)),
      by simp [Walk.isPath_def, hxy,hxv,hxz,hyv,hyz,hzv.symm], rfl, ?_⟩
    simp [hxs,hys,hvs,hzt]
  · refine ⟨.cons axy (.cons ayv (.cons avw (.cons awz .nil))),
      by simp [Walk.isPath_def, hxy,hxv,hxz,hxw,hyv,hyz,hyw,hzv.symm,hwv.symm,hzw.symm],
      rfl, ?_⟩
    simp [hxs,hys,hvs,hwt,hzt]

end Blocks

/-- Replace the first edge of a simple cycle by the other two sides of a
triangle whose third vertex is absent. This produces a new simple cycle. -/
theorem triangle_detour_isCycle {u v w : V} {p : G.Walk v u}
    {huv : G.Adj u v} (hc : (Walk.cons huv p).IsCycle)
    (huw : G.Adj u w) (hwv : G.Adj w v) (hw : w ∉ p.support) :
    (Walk.cons huw (Walk.cons hwv p)).IsCycle := by
  refine (Walk.cons_isCycle_iff _ _).2 ⟨((Walk.cons_isCycle_iff _ _).1 hc).1.cons hw, ?_⟩
  rw [Walk.edges_cons, List.mem_cons]
  rintro (he | he)
  · rw [Sym2.mk_eq_mk_iff] at he
    rcases he with h | h
    · exact huw.ne (congrArg Prod.fst h)
    · exact huv.ne (congrArg Prod.fst h)
  · exact hw (p.snd_mem_support_of_mem_edges he)

/-- The exceptional double-real petal turn of Section 1.2. Even if its high
anchor already lies on the cycle, an initial arc gives two genuine cycles
whose lengths differ by one. The assumption on the triangle edge holds when
the arc uses only the external edge at the low corner. -/
theorem double_real_petal_cycles {u v w : V} {p : G.Walk v u}
    {huv : G.Adj u v} (hc : (Walk.cons huv p).IsCycle)
    (huw : G.Adj u w) (hwv : G.Adj w v) (houter : s(w,v) ∉ p.edges) :
    ∃ k, k ≤ p.length + 1 ∧ HasCycleLength G k ∧ HasCycleLength G (k+1) := by
  classical
  by_cases hw : w ∈ p.support
  · let q := p.takeUntil w hw
    have hp := ((Walk.cons_isCycle_iff _ _).1 hc).1
    have hcy : (Walk.cons hwv q).IsCycle := (Walk.cons_isCycle_iff _ _).2
      ⟨hp.takeUntil hw, fun h => houter (p.edges_takeUntil_subset hw h)⟩
    have hdet := triangle_detour_isCycle hcy huw.symm huv
      (Walk.endpoint_notMem_support_takeUntil hp hw huw.ne)
    refine ⟨q.length + 1, Nat.add_le_add_right (p.length_takeUntil_le hw) _,
      ⟨w, _, hcy, rfl⟩, ⟨w, _, hdet, rfl⟩⟩
  · exact ⟨p.length + 1, le_rfl, ⟨u, _, hc, rfl⟩,
      ⟨u, _, triangle_detour_isCycle hc huw hwv hw, rfl⟩⟩

theorem double_real_petal_even_cycle {u v w : V} {p : G.Walk v u}
    {huv : G.Adj u v} (hc : (Walk.cons huv p).IsCycle)
    (huw : G.Adj u w) (hwv : G.Adj w v) (houter : s(w,v) ∉ p.edges) :
    ∃ k, Even k ∧ k ≤ p.length + 2 ∧ HasCycleLength G k := by
  obtain ⟨k, hk, h₀, h₁⟩ := double_real_petal_cycles hc huw hwv houter
  by_cases h : Even k
  · exact ⟨k, h, by omega, h₀⟩
  · exact ⟨k+1, ⟨(k+1)/2, by rw [Nat.even_iff] at h; omega⟩, by omega, h₁⟩

section Split

variable [Fintype V] [DecidableRel G.Adj]

/-- There are three copies at a degree-two vertex and one copy per port at
higher degrees. The same definition also makes sense below minimum degree two. -/
def splitSize (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) := max 3 (G.degree v)

instance (v : V) : NeZero (splitSize G v) :=
  ⟨by have : 3 ≤ splitSize G v := le_max_left ..; omega⟩

abbrev SplitVertex (G : SimpleGraph V) [DecidableRel G.Adj] := (v : V) × Fin (splitSize G v)

noncomputable def portIndex (v : V) : G.neighborSet v ≃ Fin (G.degree v) :=
  Fintype.equivFinOfCardEq (G.card_neighborSet_eq_degree v)

/-- The three copies admitting a given port are three consecutive slots in
the cyclic order. The colour is preserved at the opposite end of an edge. -/
noncomputable def splitSlot {u v : V} (h : G.Adj u v) (k : Fin 3) : Fin (splitSize G u) :=
  ((portIndex u ⟨v,h⟩ : Fin (G.degree u)).castLE (le_max_right ..)) +
  k.castLE (le_max_left ..)

theorem splitSlot_injective {u v : V} (h : G.Adj u v) :
    Function.Injective (splitSlot h) := by
  intro a b hab
  unfold splitSlot at hab
  have hc : a.castLE (le_max_left 3 (G.degree u)) = b.castLE (le_max_left ..) := add_left_cancel hab
  exact Fin.ext (congrArg (fun t : Fin (splitSize G u) => t.val) hc)

/-- The actual simple graph obtained by pairing the copies of each port. -/
noncomputable def splitGraph (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph (SplitVertex G) where
  Adj a b := ∃ (h : G.Adj a.1 b.1) (k : Fin 3), splitSlot h k = a.2 ∧ splitSlot h.symm k = b.2
  symm := by
    rintro a b ⟨h,k,ha,hb⟩
    exact ⟨h.symm,k,hb,ha⟩
  loopless := fun x ⟨h, _⟩ => G.loopless x.1 h

/-- The projection from split copies is injective on the actual neighbourhood
of each copy. Parallel lifts of a single base edge cannot meet there. -/
noncomputable def splitProjection (G : SimpleGraph V) [DecidableRel G.Adj] : splitGraph G →g G where
  toFun x := x.1
  map_rel' := fun h => h.choose

theorem splitProjection_injOn (a : SplitVertex G) :
    Set.InjOn (splitProjection G) ((splitGraph G).neighborSet a) := by
  rintro ⟨v,i⟩ ⟨h,k,hk,hi⟩ ⟨w,j⟩ ⟨h',k',hk',hj⟩ hw
  change v = w at hw
  subst w
  obtain rfl : k = k' := splitSlot_injective h (hk.trans hk'.symm)
  have : i = j := hi.symm.trans hj
  cases this
  rfl

private theorem splitSlot_port_for_color {u : V} (hd : 3 ≤ G.degree u)
    (i : Fin (splitSize G u)) (k : Fin 3) :
    ∃! p : G.neighborSet u, splitSlot p.2 k = i := by
  let e := (portIndex (G := G) u).trans (finCongr (show G.degree u = splitSize G u from
    (max_eq_right hd).symm))
  let offset : Fin (splitSize G u) := k.castLE (le_max_left ..)
  have hs (p : G.neighborSet u) : splitSlot p.2 k = e p + offset := rfl
  refine ⟨e.symm (i - offset), ?_, ?_⟩
  · change e (e.symm (i-offset)) + offset = i
    rw [e.apply_symm_apply, sub_add_cancel]
  · intro p hp
    apply e.injective
    rw [e.apply_symm_apply]
    rw [hs] at hp
    exact eq_sub_of_add_eq hp

/-- At a small-degree vertex every port occurs at every copy; every such
neighbour has a unique lift at a fixed copy. -/
private theorem splitSlot_color_for_port {u v : V} (hd : G.degree u ≤ 3) (h : G.Adj u v)
    (i : Fin (splitSize G u)) : ∃ k : Fin 3, splitSlot h k = i := by
  let e := finCongr (show 3 = splitSize G u from (max_eq_left hd).symm)
  let j : Fin (splitSize G u) := ((portIndex u ⟨v,h⟩ : Fin (G.degree u)).castLE (le_max_right ..))
  refine ⟨e.symm (i-j), ?_⟩
  change j + e (e.symm (i-j)) = i
  rw [e.apply_symm_apply, add_comm, sub_add_cancel]

private noncomputable def neighborColor (a : SplitVertex G) (b : (splitGraph G).neighborSet a) : Fin 3 :=
  Classical.choose b.2.choose_spec

private theorem neighborColor_spec (a : SplitVertex G) (b : (splitGraph G).neighborSet a) :
    ∃ h : G.Adj a.1 b.1.1, splitSlot h (neighborColor a b) = a.2 ∧
      splitSlot h.symm (neighborColor a b) = b.1.2 :=
  ⟨b.2.choose, Classical.choose_spec b.2.choose_spec⟩

theorem split_neighbor_card_of_three_le (a : SplitVertex G) (hd : 3 ≤ G.degree a.1) :
    Nat.card ((splitGraph G).neighborSet a) = 3 := by
  classical
  have uniquePort (k : Fin 3) := splitSlot_port_for_color hd a.2 k
  have hinj : Function.Injective (neighborColor a) := by
    intro b c he
    obtain ⟨hb,hbi,_⟩ := neighborColor_spec a b
    obtain ⟨hc,hci,_⟩ := neighborColor_spec a c
    rw [← he] at hci
    have hp := (uniquePort (neighborColor a b)).unique
      (y₁ := (⟨b.1.1,hb⟩ : G.neighborSet a.1)) (y₂ := ⟨c.1.1,hc⟩) hbi hci
    exact Subtype.ext (splitProjection_injOn a b.2 c.2 (congrArg Subtype.val hp))
  have hsurj : Function.Surjective (neighborColor a) := by
    intro k
    obtain ⟨p,hp,_⟩ := uniquePort k
    let b : (splitGraph G).neighborSet a := ⟨⟨p.1, splitSlot p.2.symm k⟩, p.2, k, hp, rfl⟩
    refine ⟨b, ?_⟩
    obtain ⟨h,hs,_⟩ := neighborColor_spec a b
    exact splitSlot_injective h (hs.trans hp.symm)
  simpa using Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)

theorem split_neighbor_card_of_le_three (a : SplitVertex G) (hd : G.degree a.1 ≤ 3) :
    Nat.card ((splitGraph G).neighborSet a) = G.degree a.1 := by
  classical
  let f (b : (splitGraph G).neighborSet a) : G.neighborSet a.1 :=
    ⟨b.1.1, (splitProjection G).map_adj b.2⟩
  have hinj : Function.Injective f := fun b c h =>
    Subtype.ext (splitProjection_injOn a b.2 c.2 (congrArg Subtype.val h))
  have hsurj : Function.Surjective f := by
    intro p
    obtain ⟨k,hk⟩ := splitSlot_color_for_port hd p.2 a.2
    exact ⟨⟨⟨p.1, splitSlot p.2.symm k⟩, p.2, k, hk, rfl⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).trans
    (Nat.card_eq_fintype_card.trans (G.card_neighborSet_eq_degree a.1))

/-- In particular, every copy has degree in the interval required by the
nonbacktracking argument as soon as the base has minimum degree two. -/
theorem split_neighbor_card (a : SplitVertex G) :
    Nat.card ((splitGraph G).neighborSet a) = min 3 (G.degree a.1) := by
  rcases le_total 3 (G.degree a.1) with h | h
  · rw [min_eq_left h, split_neighbor_card_of_three_le a h]
  · rw [min_eq_right h, split_neighbor_card_of_le_three a h]

/-- The first vertex count in (G3) for the graph just constructed. -/
theorem card_split_vertices [DecidableEq V] (hmin : ∀ v, 2 ≤ G.degree v) :
    Fintype.card (SplitVertex G) = 2 * G.edgeFinset.card +
      (Finset.univ.filter fun v => G.degree v = 2).card := by
  classical
  have hs (v : V) : splitSize G v = G.degree v + (if G.degree v = 2 then 1 else 0) := by
    unfold splitSize
    split <;> have := hmin v <;> omega
  simp only [SplitVertex, Fintype.card_sigma, Fintype.card_fin, hs, Finset.sum_add_distrib,
    Finset.sum_boole, G.sum_degrees_eq_twice_card_edges, Nat.cast_id]

theorem split_degree_three_count [DecidableEq V] (hmin : ∀ v, 2 ≤ G.degree v) :
    ((Finset.univ : Finset (SplitVertex G)).filter (fun a =>
      min 3 (G.degree a.1) = 3)).card + 2 * (Finset.univ.filter fun v => G.degree v = 2).card =
      2 * G.edgeFinset.card := by
  classical
  have hs (v : V) : (if min 3 (G.degree v) = 3 then splitSize G v else 0) +
      2 * (if G.degree v = 2 then 1 else 0) = G.degree v := by
    unfold splitSize
    split <;> split <;> have := hmin v <;> omega
  have hcount : ((Finset.univ : Finset (SplitVertex G)).filter fun a =>
      min 3 (G.degree a.1) = 3).card =
      ∑ v, (if min 3 (G.degree v) = 3 then splitSize G v else 0) := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hd : min 3 (G.degree v) = 3 <;> simp [hd]
  rw [hcount, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  simpa only [hs] using G.sum_degrees_eq_twice_card_edges

/-- Keep the original split copies and retain just those edges whose
projections belong to J. Thus deleting a light edge removes its three lifts
without changing the cyclic orders at their endpoints. -/
noncomputable def splitRestriction (G J : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (SplitVertex G) := splitGraph G ⊓ J.comap Sigma.fst

noncomputable def restrictedProjection (G J : SimpleGraph V) [DecidableRel G.Adj] :
    splitRestriction G J →g J where
  toFun := Sigma.fst
  map_rel' := fun h => h.2

theorem restrictedProjection_injOn (J : SimpleGraph V) (a : SplitVertex G) :
    Set.InjOn (restrictedProjection G J) ((splitRestriction G J).neighborSet a) :=
  fun _ hb _ hc h => splitProjection_injOn a hb.1 hc.1 h

private noncomputable def liftRestrictedDart {J : SimpleGraph V} (hj : J ≤ G)
    (q : J.Dart × Fin 3) : (splitRestriction G J).Dart :=
  let h := hj q.1.adj
  ⟨(⟨q.1.fst, splitSlot h q.2⟩, ⟨q.1.snd, splitSlot h.symm q.2⟩),
    ⟨h,q.2,rfl,rfl⟩, q.1.adj⟩

theorem split_restricted_dart_bijection {J : SimpleGraph V} (hj : J ≤ G) :
    Function.Bijective (liftRestrictedDart hj) := by
  constructor
  · rintro ⟨d,k⟩ ⟨e,l⟩ he
    have hd : d = e := Dart.ext _ _ (congrArg
      (fun t : (splitRestriction G J).Dart => (t.fst.1,t.snd.1)) he)
    subst e
    have hf := congrArg (fun t : (splitRestriction G J).Dart => t.fst) he
    have hs : splitSlot (hj d.adj) k = splitSlot (hj d.adj) l := by
      exact eq_of_heq (Sigma.mk.inj hf).2
    rw [splitSlot_injective (hj d.adj) hs]
  · rintro ⟨⟨⟨u,i⟩,⟨v,j⟩⟩, ha⟩
    obtain ⟨⟨h,k,hi,hj'⟩, he⟩ := ha
    exact ⟨(⟨(u,v),he⟩,k), Dart.ext _ _ (Prod.ext (congrArg (Sigma.mk u) hi)
      (congrArg (Sigma.mk v) hj'))⟩

private theorem nat_card_darts {A : Type*} [Fintype A] (K : SimpleGraph A) :
    Nat.card K.Dart = 2 * Nat.card K.edgeSet := by
  classical
  simpa only [Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card] using
    K.dart_card_eq_twice_card_edges

/-- Exactly three edges of the restriction lie over each retained base edge,
as counted by the bijection on oriented edges with their three colours. -/
theorem card_split_restricted_edges {J : SimpleGraph V} (hj : J ≤ G) :
    Nat.card (splitRestriction G J).edgeSet = 3 * Nat.card J.edgeSet := by
  classical
  have hd := Nat.card_congr (Equiv.ofBijective _ (split_restricted_dart_bijection hj))
  rw [Nat.card_prod, nat_card_darts J, nat_card_darts (splitRestriction G J), Nat.card_fin] at hd
  omega

end Split

universe u

/-- An induced subgraph remaining after the deletion of vertices of degrees
zero and one. The excess comparison is written without truncated subtraction. -/
structure PeeledCore {X : Type u} (H : SimpleGraph X) where
  Vertex : Type u
  finite_vertex : Finite Vertex
  graph : SimpleGraph Vertex
  inclusion : graph ↪g H
  minDegree : ∀ v, 2 ≤ Nat.card (graph.neighborSet v)
  excess : Nat.card H.edgeSet + Nat.card Vertex ≤ Nat.card graph.edgeSet + Nat.card X

theorem exists_peeledCore {X : Type u} [Fintype X] (H : SimpleGraph X) :
    Nonempty (PeeledCore H) := by
  classical
  suffices aux : ∀ n (Y : Type u) [Fintype Y] (K : SimpleGraph Y),
      Fintype.card Y = n → Nonempty (PeeledCore K) by exact aux _ _ H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y _ K hn
    by_cases hmin : ∀ y, 2 ≤ Nat.card (K.neighborSet y)
    · exact ⟨⟨Y,inferInstance,K,RelEmbedding.refl _,hmin, le_rfl⟩⟩
    push_neg at hmin
    obtain ⟨v,hv⟩ := hmin
    let S : Set Y := {v}ᶜ
    have hcard : Fintype.card S = n - 1 := by
      rw [Fintype.card_compl_set, hn, Fintype.card_unique]
    have hnpos : 0 < n := by
      letI : Nonempty Y := ⟨v⟩
      exact hn ▸ Fintype.card_pos
    obtain ⟨C⟩ := ih _ (show n-1 < n by omega) S (K.induce S) hcard
    have edgeCount (A : Type u) [Fintype A] (J : SimpleGraph A) :
        Nat.card J.edgeSet = J.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card]
      exact (Set.toFinset_card _).symm
    have hedge : Nat.card (K.induce S).edgeSet = Nat.card K.edgeSet - K.degree v := by
      rw [edgeCount, edgeCount, K.card_edgeFinset_induce_compl_singleton,
        K.card_edgeFinset_deleteIncidenceSet]
    have hd : K.degree v < 2 := by
      rwa [Nat.card_eq_fintype_card, K.card_neighborSet_eq_degree] at hv
    have hsize : Nat.card S = n-1 := Nat.card_eq_fintype_card.trans hcard
    have hsizeY : Nat.card Y = n := Nat.card_eq_fintype_card.trans hn
    exact ⟨⟨C.Vertex, C.finite_vertex, C.graph,
      C.inclusion.trans (SimpleGraph.Embedding.induce S), C.minDegree, by
        have hc := C.excess
        omega⟩⟩

theorem PeeledCore.maxDegree_le {X : Type u} [Finite X] {H : SimpleGraph X}
    (C : PeeledCore H) {d : ℕ} (hdeg : ∀ x, Nat.card (H.neighborSet x) ≤ d) (v : C.Vertex) :
    Nat.card (C.graph.neighborSet v) ≤ d :=
  (Nat.card_le_card_of_injective (C.inclusion.mapNeighborSet v)
    (C.inclusion.mapNeighborSet v).injective).trans (hdeg _)

theorem PeeledCore.nonempty_of_positive_excess {X : Type u} [Finite X] {H : SimpleGraph X}
    (C : PeeledCore H) (h : Nat.card X < Nat.card H.edgeSet) : Nonempty C.Vertex := by
  by_contra! hnone
  letI : IsEmpty C.Vertex := hnone
  have hempty : IsEmpty C.graph.edgeSet := by
    constructor
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | h a b => exact isEmptyElim a
  letI := hempty
  have hc := C.excess
  simp only [Nat.card_of_isEmpty, Nat.zero_add, Nat.add_zero] at hc
  omega

/-- In a peeled subcubic graph each unit of degree above two is accounted
for by exactly one degree-three vertex. -/
theorem PeeledCore.three_count {X : Type u} [Finite X] {H : SimpleGraph X}
    (C : PeeledCore H) (hdeg : ∀ x, Nat.card (H.neighborSet x) ≤ 3) :
    2 * Nat.card C.Vertex + Nat.card {v : C.Vertex // Nat.card (C.graph.neighborSet v) = 3}
      = 2 * Nat.card C.graph.edgeSet := by
  classical
  letI : Finite C.Vertex := C.finite_vertex
  letI : Fintype C.Vertex := Fintype.ofFinite _
  have ndeg (v : C.Vertex) : Nat.card (C.graph.neighborSet v) = C.graph.degree v :=
    Nat.card_eq_fintype_card.trans (C.graph.card_neighborSet_eq_degree v)
  have hz (v : C.Vertex) : C.graph.degree v =
      2 + (if Nat.card (C.graph.neighborSet v) = 3 then 1 else 0) := by
    have hu := C.maxDegree_le hdeg v
    have hl := C.minDegree v
    split <;> rw [← ndeg] <;> omega
  have hc := C.graph.sum_degrees_eq_twice_card_edges
  simp_rw [hz] at hc
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at hc
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.mul_comm,
    edgeFinset, Set.toFinset_card] using hc

theorem PeeledCore.three_count_ge_excess {X : Type u} [Finite X] {H : SimpleGraph X}
    (C : PeeledCore H) (hdeg : ∀ x, Nat.card (H.neighborSet x) ≤ 3) :
    2 * Nat.card H.edgeSet ≤ 2 * Nat.card X +
      Nat.card {v : C.Vertex // Nat.card (C.graph.neighborSet v) = 3} := by
  have := C.excess
  have := C.three_count hdeg
  omega

/-- For a spanning subgraph of retained heavy edges, this constructs the
actual core in the first case of Section 1.4, its neighbourhood-injective
projection into that subgraph, and the two required degree-count bounds. -/
theorem exists_heavy_split_core {V : Type u} [Fintype V] (G J : SimpleGraph V)
    [DecidableRel G.Adj] (hmin : ∀ v, 3 ≤ G.degree v) (hj : J ≤ G) (w : ℕ)
    (hremoved : Nat.card J.edgeSet + w = Nat.card G.edgeSet)
    (hfew : 8 * w < Nat.card G.edgeSet) :
    ∃ C : PeeledCore (splitRestriction G J), Nonempty C.Vertex ∧
      (∃ f : C.graph →g J, ∀ v, Set.InjOn f (C.graph.neighborSet v)) ∧
      (∀ v, Nat.card (C.graph.neighborSet v) ≤ 3) ∧
      Nat.card C.Vertex ≤ 2 * Nat.card G.edgeSet ∧
      2 * Nat.card G.edgeSet ≤
        Nat.card {v : C.Vertex // Nat.card (C.graph.neighborSet v) = 3} + 6 * w := by
  classical
  obtain ⟨C⟩ := exists_peeledCore (splitRestriction G J)
  have hsz : Nat.card (SplitVertex G) = 2 * Nat.card G.edgeSet := by
    have hn := card_split_vertices (G := G) (fun v => (hmin v).trans' (by omega))
    have hb : (Finset.univ.filter fun v => G.degree v = 2) = ∅ := by
      apply Finset.filter_false_of_mem
      intro v _
      have := hmin v
      omega
    simpa only [Nat.card_eq_fintype_card, hb, Finset.card_empty, Nat.add_zero,
      edgeFinset, Set.toFinset_card] using hn
  have he := card_split_restricted_edges hj
  have h3 (v : SplitVertex G) : Nat.card ((splitRestriction G J).neighborSet v) ≤ 3 := by
    let f : (splitRestriction G J).neighborSet v → (splitGraph G).neighborSet v :=
      fun x => ⟨x.1,x.2.1⟩
    have hi : Function.Injective f := fun _ _ h =>
      Subtype.ext (congrArg (fun a : (splitGraph G).neighborSet v => a.1) h)
    have hc := Nat.card_le_card_of_injective f hi
    rw [split_neighbor_card] at hc
    exact hc.trans (min_le_left ..)
  have hn := Nat.card_le_card_of_injective C.inclusion C.inclusion.injective
  have ha := C.three_count_ge_excess h3
  refine ⟨C, C.nonempty_of_positive_excess (by omega), ?_, C.maxDegree_le h3, by omega, by omega⟩
  refine ⟨(restrictedProjection G J).comp C.inclusion.toHom, ?_⟩
  intro v x hx y hy heq
  exact C.inclusion.injective (restrictedProjection_injOn J (C.inclusion v)
    (C.inclusion.map_rel_iff.2 hx) (C.inclusion.map_rel_iff.2 hy) heq)

end Erdos64.HighEvenGirth
