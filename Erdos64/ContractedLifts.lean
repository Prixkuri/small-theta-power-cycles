import Erdos64.PortWeights

namespace Erdos64.HighEvenGirth

open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable def contractedWeight (hf : ¬ HasCycleLength G 4) : ContractedEdge G → ℕ
  | .real r => (Sym2.lift ⟨fun a b => 1 + ((integralPortShares hf).share a b +
      (integralPortShares hf).share b a)/2, fun a b => by simp [Nat.add_comm]⟩) r.1
  | .ordinary .. => 1
  | .double .. => 2

theorem contractedWeight_spec (hf : ¬ HasCycleLength G 4) (e : ContractedEdge G) :
    contractedWeight hf e = 1 ∨ contractedWeight hf e = 2 := by
  cases e with
  | real r =>
    obtain ⟨edge,he⟩ := r
    induction edge using Sym2.ind with
    | h u v => exact ((BlockPort.real u v he).weight_spec hf).1
  | ordinary s v hs hv hd hk => exact Or.inl rfl
  | double v h => exact Or.inr rfl

private noncomputable def collapseLeg (e : TriangleBlockEdge G) : ContractedEdge G := by
  classical
  exact match e with
    | .inl r => .real r
    | .inr p =>
      if h : Suppressed G p.1.2 then .double p.1.2 h else
        .ordinary p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 h

def BlockPort.UnsuppressedLeg : BlockPort G → Prop
  | .real .. => True
  | .anchor _ v .. | .petal _ v .. => ¬ Suppressed G v

/-- Oriented edges of F. The endpoints of a double edge are its two distinct
original petals, taking their actual triangle labels as ports. -/
inductive ContractedDart (G : SimpleGraph V) [DecidableRel G.Adj] where
  | leg (p : BlockPort G) (keep : p.UnsuppressedLeg)
  | double (v : V) (hv : Suppressed G v) (s t : Finset V)
      (hs : s ∈ trianglesAt G v) (ht : t ∈ trianglesAt G v) (hne : s ≠ t)

private theorem high_of_suppressed {v : V} (h : Suppressed G v) : G.degree v ≠ 3 := by
  have := h.1
  omega

def ContractedDart.startPort : ContractedDart G → BlockPort G
  | .leg p _ => p
  | .double v hv s _ hs _ _ =>
    .petal s v (mem_trianglesAt.1 hs).1 (mem_trianglesAt.1 hs).2 (high_of_suppressed hv)

def ContractedDart.stopPort : ContractedDart G → BlockPort G
  | .leg p _ => p.flip
  | .double v hv _ t _ ht _ =>
    .petal t v (mem_trianglesAt.1 ht).1 (mem_trianglesAt.1 ht).2 (high_of_suppressed hv)

noncomputable def ContractedDart.edge : ContractedDart G → ContractedEdge G
  | .leg p _ => collapseLeg p.edge
  | .double v hv .. => .double v hv

omit [DecidableEq V] in
private theorem port_flip_edge (p : BlockPort G) : p.flip.edge = p.edge := by
  cases p with
  | real x y h => exact congrArg Sum.inl (Subtype.ext Sym2.eq_swap)
  | anchor s v hs hv hd => rfl
  | petal s v hs hv hd => rfl

private theorem start_leg_edge (d : ContractedDart G) : collapseLeg d.startPort.edge = d.edge := by
  cases d with
  | leg p hk => rfl
  | double v hv s t hs ht hne =>
    simp [ContractedDart.startPort,BlockPort.edge,collapseLeg,ContractedDart.edge,hv]

private theorem stop_leg_edge (d : ContractedDart G) : collapseLeg d.stopPort.edge = d.edge := by
  cases d with
  | leg p hk => simp [ContractedDart.stopPort,ContractedDart.edge,port_flip_edge]
  | double v hv s t hs ht hne =>
    simp [ContractedDart.stopPort,BlockPort.edge,collapseLeg,ContractedDart.edge,hv]

private theorem base_not_suppressed (hf : ¬ HasCycleLength G 4) (d : ContractedDart G)
    {v : V} (hv : Suppressed G v) : d.startPort.block ≠ .inr v := by
  cases d with
  | double v hv s t hs ht hne => exact fun h => Sum.noConfusion h
  | leg p hk =>
    cases p with
    | real x y h =>
      intro he
      obtain rfl := (triangleBlock_eq_inr_iff.1 he).1
      exact suppressed_not_real hf hv y h
    | petal s x hs hx hd => exact fun h => Sum.noConfusion h
    | anchor s x hs hx hd => exact fun h => hk (Sum.inr.inj h ▸ hv)

/-- An original two-edge turn in F. Its two expanded incidences are still
distinct, since collapsing the two virtual legs restores their edge labels. -/
structure ContractedTurn (G : SimpleGraph V) [DecidableRel G.Adj] where
  incoming : ContractedDart G
  outgoing : ContractedDart G
  same : incoming.stopPort.block = outgoing.startPort.block
  distinct : incoming.edge ≠ outgoing.edge

def ContractedTurn.base (t : ContractedTurn G) : BlockTurn G where
  entry := t.incoming.stopPort
  exitPort := t.outgoing.startPort
  sameBlock := t.same
  distinct h := t.distinct ((stop_leg_edge _).symm.trans ((congrArg collapseLeg h).trans (start_leg_edge _)))

private def doubleCentre {v : V} (hv : Suppressed G v) {s t : Finset V}
    (hs : s ∈ trianglesAt G v) (ht : t ∈ trianglesAt G v) (hne : s ≠ t) : BlockTurn G where
  entry := .anchor s v (mem_trianglesAt.1 hs).1 (mem_trianglesAt.1 hs).2 (high_of_suppressed hv)
  exitPort := .anchor t v (mem_trianglesAt.1 ht).1 (mem_trianglesAt.1 ht).2 (high_of_suppressed hv)
  sameBlock := rfl
  distinct h := hne (congrArg Prod.fst (congrArg Subtype.val (Sum.inr.inj h)))

private def middles : ContractedDart G → List (BlockTurn G)
  | .leg .. => []
  | .double _ hv _ _ hs ht hne => [doubleCentre hv hs ht hne]

def ContractedTurn.expand (t : ContractedTurn G) := t.base :: middles t.outgoing

def ContractedTurn.Follows (a b : ContractedTurn G) : Prop := a.outgoing = b.incoming

/-- A raw cycle is an ordered circular sequence of edges with pairwise
distinct vertex and edge identities. This also permits genuine two-cycles
at the multigraph stage. -/
structure ContractedTour (G : SimpleGraph V) [DecidableRel G.Adj] where
  turns : List (ContractedTurn G)
  vertices : (turns.map fun t => t.outgoing.startPort.block).Nodup
  edges : (turns.map fun t => t.outgoing.edge).Nodup
  joined : turns.IsChain ContractedTurn.Follows
  wrap : ∀ a ∈ turns.getLast?, ∀ b ∈ turns.head?, a.Follows b

private theorem tile_chain (t : ContractedTurn G) : t.expand.IsChain BlockTurn.Follows := by
  obtain ⟨i,o,hs,hd⟩ := t
  cases o with
  | leg p hk => simp [ContractedTurn.expand,middles]
  | double v hv s t hs ht hn =>
    simp [ContractedTurn.expand,middles,BlockTurn.Follows,ContractedTurn.base,doubleCentre,
      ContractedDart.startPort,BlockPort.flip]

private theorem tile_last {t : ContractedTurn G} {p : BlockTurn G} (h : p ∈ t.expand.getLast?) :
    p.exitPort.flip = t.outgoing.stopPort := by
  obtain ⟨i,o,hs,hd⟩ := t
  cases o with
  | leg q hk =>
    simp [ContractedTurn.expand,middles] at h
    subst p
    rfl
  | double v hv s t hs ht hn =>
    simp [ContractedTurn.expand,middles] at h
    subst p
    rfl

private theorem tile_join {a b : ContractedTurn G} (h : a.Follows b) {p q : BlockTurn G}
    (hp : p ∈ a.expand.getLast?) (hq : q ∈ b.expand.head?) : p.Follows q := by
  obtain rfl : b.base = q := by simpa [ContractedTurn.expand] using hq
  exact (tile_last hp).trans (congrArg ContractedDart.stopPort h)

private def extraLabel : ContractedDart G → List (BlockLabel V)
  | .leg .. => []
  | .double v .. => [.inr v]

private noncomputable def dartLabels (d : ContractedDart G) := d.startPort.block :: extraLabel d

private theorem tile_labels (t : ContractedTurn G) :
    t.expand.map (fun p => p.entry.block) = dartLabels t.outgoing := by
  simp only [ContractedTurn.expand,List.map_cons,ContractedTurn.base,t.same,dartLabels]
  cases t.outgoing <;> rfl

private theorem extra_spec {d : ContractedDart G} {z : BlockLabel V} (hz : z ∈ extraLabel d) :
    ∃ (v : V) (h : Suppressed G v), z = .inr v ∧ d.edge = .double v h := by
  cases d with
  | leg p hk => simp [extraLabel] at hz
  | double v h s t hs ht hn => exact ⟨v,h,by simpa [extraLabel] using hz,rfl⟩

private theorem labels_nodup (hf : ¬ HasCycleLength G 4) {ds : List (ContractedDart G)}
    (hb : (ds.map fun d => d.startPort.block).Nodup) (he : (ds.map ContractedDart.edge).Nodup) :
    (ds.flatMap dartLabels).Nodup := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hb,hinj⟩ := List.nodup_cons.mp hb
    obtain ⟨he,heinj⟩ := List.nodup_cons.mp he
    have hd : (dartLabels d).Nodup := by
      rw [dartLabels,List.nodup_cons]
      constructor
      · intro hz
        obtain ⟨v,hv,hv',_⟩ := extra_spec hz
        exact base_not_suppressed hf d hv hv'
      · cases d <;> simp [extraLabel]
    refine List.nodup_append'.2 ⟨hd,ih hinj heinj,?_⟩
    intro z hzd hzs
    obtain ⟨e,hem,hze⟩ := List.mem_flatMap.mp hzs
    rcases List.mem_cons.mp hzd with h₁|h₁ <;> rcases List.mem_cons.mp hze with h₂|h₂
    · exact hb (List.mem_map.mpr ⟨e,hem,h₂.symm.trans h₁⟩)
    · obtain ⟨v,hv,hz,_⟩ := extra_spec h₂
      exact base_not_suppressed hf d hv (h₁.symm.trans hz)
    · obtain ⟨v,hv,hz,_⟩ := extra_spec h₁
      exact base_not_suppressed hf e hv (h₂.symm.trans hz)
    · obtain ⟨v,hv,hz,hdv⟩ := extra_spec h₁
      obtain ⟨w,hw,hz',hew⟩ := extra_spec h₂
      obtain rfl := Sum.inr.inj (hz.symm.trans hz')
      exact he (List.mem_map.mpr ⟨e,hem,hew.trans hdv.symm⟩)

private theorem flat_last {ts : List (ContractedTurn G)} {p : BlockTurn G}
    (hp : p ∈ (ts.flatMap ContractedTurn.expand).getLast?) :
    ∃ t ∈ ts.getLast?, p ∈ t.expand.getLast? := by
  induction ts with
  | nil => simp at hp
  | cons a ts ih =>
    cases ts with
    | nil => exact ⟨a,by simp,by simpa using hp⟩
    | cons b bs =>
      have hne : ((b::bs).flatMap ContractedTurn.expand) ≠ [] := by
        simp [ContractedTurn.expand]
      rw [List.flatMap_cons,List.getLast?_append_of_ne_nil _ hne] at hp
      simpa using ih hp

private theorem flat_head {ts : List (ContractedTurn G)} {p : BlockTurn G}
    (hp : p ∈ (ts.flatMap ContractedTurn.expand).head?) :
    ∃ t ∈ ts.head?, p ∈ t.expand.head? := by
  cases ts with
  | nil => simp at hp
  | cons t ts =>
    exact ⟨t,by simp, by simpa [ContractedTurn.expand] using hp⟩

/-- Insert each suppressed high vertex once, at its own double edge. The
result is a genuine simple tour of the unsuppressed graph. -/
def ContractedTour.expand (hf : ¬ HasCycleLength G 4) (C : ContractedTour G) : BlockTour G where
  turns := C.turns.flatMap ContractedTurn.expand
  distinctBlocks := by
    have hn := labels_nodup hf (ds := C.turns.map ContractedTurn.outgoing)
      (by simpa using C.vertices) (by simpa using C.edges)
    simpa only [List.map_flatMap,List.flatMap_map, Function.comp_def,tile_labels] using hn
  joined := by
    change ((C.turns.map ContractedTurn.expand).flatten).IsChain _
    apply (List.isChain_flatten (by simp [ContractedTurn.expand])).2
    constructor
    · intro tile hm
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
      exact tile_chain t
    · rw [List.isChain_map]
      exact C.joined.imp fun _ _ h x hx y hy => tile_join h hx hy
  wrap := by
    intro p hp q hq
    obtain ⟨a,ha,hpa⟩ := flat_last hp
    obtain ⟨b,hb,hqb⟩ := flat_head hq
    exact tile_join (C.wrap a ha b hb) hpa hqb

private theorem tile_weight (hf : ¬ HasCycleLength G 4) (t : ContractedTurn G) :
    (t.expand.map fun p => p.exitPort.weight hf).sum = contractedWeight hf t.outgoing.edge := by
  obtain ⟨i,o,hs,hd⟩ := t
  cases o with
  | leg p hk =>
    cases p with
    | real x y h => simp [ContractedTurn.expand,middles,ContractedTurn.base,ContractedDart.startPort,
        ContractedDart.edge,collapseLeg,BlockPort.edge,contractedWeight,BlockPort.weight,
        BlockPort.units,BlockPort.flip]
    | anchor s v ht hv hd' =>
      change ¬ Suppressed G v at hk
      simp [ContractedTurn.expand,middles,ContractedTurn.base,ContractedDart.startPort,
        ContractedDart.edge,collapseLeg,BlockPort.edge,contractedWeight,BlockPort.weight,
        BlockPort.units,BlockPort.flip,hk]
    | petal s v ht hv hd' =>
      change ¬ Suppressed G v at hk
      simp [ContractedTurn.expand,middles,ContractedTurn.base,ContractedDart.startPort,
        ContractedDart.edge,collapseLeg,BlockPort.edge,contractedWeight,BlockPort.weight,
        BlockPort.units,BlockPort.flip,hk]
  | double v hv s t hs ht hn =>
    simp [ContractedTurn.expand,middles,ContractedTurn.base,ContractedDart.startPort,
      ContractedDart.edge,contractedWeight,BlockPort.weight,BlockPort.units,BlockPort.flip,doubleCentre]

/-- A single map from the actual indexed edges of F to weights one and two
lifts every simple bottom tour of total weight at least three. -/
theorem every_contractedTour_lifts (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3)
    (C : ContractedTour G)
    (h3 : 3 ≤ (C.turns.map fun t => contractedWeight hf t.outgoing.edge).sum) :
    HasCycleLength G (C.turns.map fun t => contractedWeight hf t.outgoing.edge).sum := by
  have hw (ts : List (ContractedTurn G)) :
      ((ts.flatMap ContractedTurn.expand).map fun p => p.exitPort.weight hf).sum =
        (ts.map fun t => contractedWeight hf t.outgoing.edge).sum := by
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons,tile_weight hf,ih]
  have he := hw C.turns
  exact he ▸ every_blockTour_lifts hf hlo (C.expand hf) (he ▸ h3)

end Erdos64.HighEvenGirth
