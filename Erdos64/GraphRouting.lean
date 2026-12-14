import Erdos64.GraphReduction
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

namespace Erdos64.HighEvenGirth
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem walk_of_chain (x y : V) (xs : List V) (hc : (x::xs).IsChain G.Adj)
    (hl : (x::xs).getLast? = some y) : ∃ p : G.Walk x y, p.support = x::xs := by
  induction xs generalizing x with
  | nil =>
    obtain rfl : x = y := by simpa using hl
    exact ⟨.nil,rfl⟩
  | cons z zs ih =>
    obtain ⟨hx,hz⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨q,hq⟩ := ih z hz (by simpa using hl)
    exact ⟨.cons hx q, by simp [hq]⟩

/-- A simple path of length at least two does not use the edge joining its endpoints. -/
theorem end_edge_not_mem_of_length {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (hl : 2 ≤ p.length) : s(b,a) ∉ p.edges := by
  cases p with
  | nil => simp at hl
  | @cons _ c _ h q =>
    rw [Walk.edges_cons, List.mem_cons]
    rintro (he | he)
    · rw [Sym2.mk_eq_mk_iff] at he
      rcases he with he | he
      · exact h.ne.symm (congrArg Prod.snd he).symm
      · obtain rfl : b = c := congrArg Prod.fst he
        have hn := q.isPath_iff_eq_nil.1 hp.of_cons
        subst q
        simp at hl
    · exact (Walk.cons_isPath_iff _ _ |>.1 hp).2 (q.snd_mem_support_of_mem_edges he)

/-- Read a cyclic sequence of distinct vertices as a simple cycle whose support
tail is exactly the given sequence. -/
theorem cycle_with_support_tail_of_vertex_list (xs : List V) (hc : xs.IsChain G.Adj) (hn : xs.Nodup)
    (wrap : ∀ x ∈ xs.getLast?, ∀ y ∈ xs.head?, G.Adj x y) (h3 : 3 ≤ xs.length) :
    ∃ (a : V) (C : G.Walk a a), C.IsCycle ∧ C.support.tail = xs ∧ C.length = xs.length := by
  cases xs with
  | nil => simp at h3
  | cons x xs =>
    let y := (x::xs).getLast (by simp)
    have hy : (x::xs).getLast? = some y := List.getLast?_eq_some_getLast _
    obtain ⟨p,hp⟩ := walk_of_chain x y xs hc hy
    have hxy := wrap y (by simp [hy]) x (by simp)
    have hl := p.length_support
    rw [hp] at hl
    have hpath : p.IsPath := (Walk.isPath_def p).mpr (hp ▸ hn)
    refine ⟨y,.cons hxy p,(Walk.cons_isCycle_iff _ _).2
      ⟨hpath,end_edge_not_mem_of_length p hpath (by omega)⟩, hp, hl.symm⟩

/-- Read a cyclic sequence of distinct original vertices as a mathlib simple
cycle. Chords of the sequence are allowed. -/
theorem cycle_of_vertex_list (xs : List V) (hc : xs.IsChain G.Adj) (hn : xs.Nodup)
    (wrap : ∀ x ∈ xs.getLast?, ∀ y ∈ xs.head?, G.Adj x y) (h3 : 3 ≤ xs.length) :
    HasCycleLength G xs.length := by
  obtain ⟨a, C, cycle, _, len⟩ := cycle_with_support_tail_of_vertex_list xs hc hn wrap h3
  exact ⟨a, C, cycle, len⟩

/-- A consecutive portion of an original cycle. `starts` and `ends` may
contain either low corner of a petal next to a virtual edge. -/
structure RoutePiece (G : SimpleGraph V) where
  carrier : Set V
  starts : Set V
  ends : Set V
  lo : ℕ
  capacity : ℕ
  options : ∀ k ≤ capacity, ∃ p : List V, p ≠ [] ∧ p.Nodup ∧ p.IsChain G.Adj ∧
    (∀ x ∈ p, x ∈ carrier) ∧ (∀ x ∈ p.head?, x ∈ starts) ∧
    (∀ x ∈ p.getLast?, x ∈ ends) ∧ p.length = lo + k

def RoutePiece.Fits (p : RoutePiece G) (vs : List V) : Prop :=
  vs ≠ [] ∧ vs.Nodup ∧ vs.IsChain G.Adj ∧ (∀ x ∈ vs, x ∈ p.carrier) ∧
    (∀ x ∈ vs.head?, x ∈ p.starts) ∧ (∀ x ∈ vs.getLast?, x ∈ p.ends)

def RoutePiece.Joins (p q : RoutePiece G) : Prop :=
  ∀ x ∈ p.ends, ∀ y ∈ q.starts, G.Adj x y

private theorem choose_routes (pieces : List (RoutePiece G)) (q : ℕ)
    (hq : q ≤ (pieces.map RoutePiece.capacity).sum) :
    ∃ routes : List (List V), List.Forall₂ RoutePiece.Fits pieces routes ∧
      routes.flatten.length = (pieces.map RoutePiece.lo).sum + q := by
  induction pieces generalizing q with
  | nil =>
    have : q = 0 := by simpa using hq
    exact ⟨[],.nil,by simp [this]⟩
  | cons p ps ih =>
    have hr : q - p.capacity ≤ (ps.map RoutePiece.capacity).sum := by simp at hq; omega
    obtain ⟨vs,hne,hn,hc,hsub,hhead,hlast,hlen⟩ := p.options (min q p.capacity) (min_le_right ..)
    obtain ⟨rs,hrs,hsize⟩ := ih (q-p.capacity) hr
    refine ⟨vs::rs,.cons ⟨hne,hn,hc,hsub,hhead,hlast⟩ hrs, ?_⟩
    simp [hlen,hsize]
    omega

private theorem route_carrier {ps : List (RoutePiece G)} {rs : List (List V)}
    (fits : List.Forall₂ RoutePiece.Fits ps rs) {x : V} (hx : x ∈ rs.flatten) :
    ∃ p ∈ ps, x ∈ p.carrier := by
  induction fits with
  | nil => simp at hx
  | @cons p r ps rs h hrs ih =>
    rcases List.mem_append.mp hx with hmem | hmem
    · exact ⟨p,by simp,h.2.2.2.1 x hmem⟩
    · obtain ⟨q,hq,hqx⟩ := ih hmem
      exact ⟨q,List.mem_cons_of_mem p hq,hqx⟩

private theorem route_head {ps : List (RoutePiece G)} {rs : List (List V)}
    (fits : List.Forall₂ RoutePiece.Fits ps rs) {x : V} (hx : x ∈ rs.flatten.head?) :
    ∃ p ∈ ps.head?, x ∈ p.starts := by
  cases fits with
  | nil => simp at hx
  | @cons p r ps rs h _ =>
    rw [List.flatten_cons,List.head?_append_of_ne_nil _ h.1] at hx
    exact ⟨p,by simp,h.2.2.2.2.1 x hx⟩

private theorem route_last {ps : List (RoutePiece G)} {rs : List (List V)}
    (fits : List.Forall₂ RoutePiece.Fits ps rs) {x : V} (hx : x ∈ rs.flatten.getLast?) :
    ∃ p ∈ ps.getLast?, x ∈ p.ends := by
  induction fits with
  | nil => simp at hx
  | @cons p r ps rs h hrs ih =>
    cases hrs with
    | nil => exact ⟨p,by simp,h.2.2.2.2.2 x (by simpa using hx)⟩
    | @cons q t qs ts ht htail =>
      have hne : (t::ts).flatten ≠ [] := by simp [ht.1]
      rw [List.flatten_cons, List.getLast?_append_of_ne_nil _ hne] at hx
      simpa using ih hx

private theorem route_nodup {ps : List (RoutePiece G)} {rs : List (List V)}
    (fits : List.Forall₂ RoutePiece.Fits ps rs)
    (separate : ps.Pairwise fun a b => Disjoint a.carrier b.carrier) : rs.flatten.Nodup := by
  induction fits with
  | nil => simp
  | @cons p r ps rs h hrs ih =>
    obtain ⟨hdis,hps⟩ := List.pairwise_cons.mp separate
    refine List.nodup_append'.2 ⟨h.2.1,ih hps,?_⟩
    intro x hx hy
    obtain ⟨q,hq,hqx⟩ := route_carrier hrs hy
    exact Set.disjoint_left.1 (hdis q hq) (h.2.2.2.1 x hx) hqx

private theorem route_chain {ps : List (RoutePiece G)} {rs : List (List V)}
    (fits : List.Forall₂ RoutePiece.Fits ps rs) (joined : ps.IsChain RoutePiece.Joins) :
    rs.flatten.IsChain G.Adj := by
  induction fits with
  | nil => simp
  | @cons p r ps rs h hrs ih =>
    cases hrs with
    | nil => simpa using h.2.2.1
    | @cons q t qs ts ht htail =>
      obtain ⟨hpq,hqs⟩ := List.isChain_cons_cons.1 joined
      apply h.2.2.1.append (ih hqs)
      intro x hx y hy
      obtain ⟨q',hq',hstart⟩ := route_head (.cons ht htail) hy
      obtain rfl : q = q' := by simpa using hq'
      exact hpq x (h.2.2.2.2.2 x hx) y hstart

/-- The chosen routes concatenate in order to form a simple cycle. -/
theorem cycle_of_fitting_routes {ps : List (RoutePiece G)} {rs : List (List V)}
    (fits : List.Forall₂ RoutePiece.Fits ps rs)
    (separate : ps.Pairwise fun a b => Disjoint a.carrier b.carrier)
    (joined : ps.IsChain RoutePiece.Joins)
    (wrap : ∀ p ∈ ps.getLast?, ∀ q ∈ ps.head?, p.Joins q)
    (h3 : 3 ≤ rs.flatten.length) :
    ∃ (a : V) (C : G.Walk a a),
      C.IsCycle ∧ C.support.tail = rs.flatten ∧ C.length = rs.flatten.length := by
  apply cycle_with_support_tail_of_vertex_list _ (route_chain fits joined)
    (route_nodup fits separate) _ h3
  intro x hx y hy
  obtain ⟨p,hp,hpx⟩ := route_last fits hx
  obtain ⟨q,hq,hqy⟩ := route_head fits hy
  exact wrap p hp q hq x hpx y hqy

/-- Independent local route choices realize every integer in their total
interval as a simple cycle, including when more than one local length changes. -/
theorem route_cycle_interval (ps : List (RoutePiece G))
    (separate : ps.Pairwise fun a b => Disjoint a.carrier b.carrier)
    (joined : ps.IsChain RoutePiece.Joins)
    (wrap : ∀ p ∈ ps.getLast?, ∀ q ∈ ps.head?, p.Joins q)
    {l : ℕ} (h3 : 3 ≤ l) (hlo : (ps.map RoutePiece.lo).sum ≤ l)
    (hhi : l ≤ (ps.map RoutePiece.lo).sum + (ps.map RoutePiece.capacity).sum) :
    HasCycleLength G l := by
  obtain ⟨rs,hfit,hlen⟩ := choose_routes ps (l - (ps.map RoutePiece.lo).sum) (by omega)
  have he : rs.flatten.length = l := by omega
  obtain ⟨a, C, cycle, _, len⟩ := cycle_of_fitting_routes hfit separate joined wrap (by omega)
  exact ⟨a, C, cycle, len.trans he⟩

section Turns

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

abbrev BlockLabel (V : Type*) := Finset V ⊕ V

/-- The owner of every vertex of a local segment is its pre-suppression
block. In particular the centre inserted at a double edge has its own label. -/
def owned (G : SimpleGraph V) [DecidableRel G.Adj] (b : BlockLabel V) : Set V :=
  {x | triangleBlock G x = b}

theorem owned_disjoint {a b : BlockLabel V} (h : a ≠ b) :
    Disjoint (owned G a) (owned G b) := Set.disjoint_left.mpr fun _ hx hy => h (hx.symm.trans hy)

private def fixedRoute {carrier start finish : Set V} (xs : List V) (lo : ℕ)
    (valid : xs ≠ [] ∧ xs.Nodup ∧ xs.IsChain G.Adj ∧ (∀ x ∈ xs, x ∈ carrier) ∧
    (∀ x ∈ xs.head?, x ∈ start) ∧ (∀ x ∈ xs.getLast?, x ∈ finish) ∧ xs.length = lo) :
    RoutePiece G where
  carrier := carrier
  starts := start
  ends := finish
  lo := lo
  capacity := 0
  options k hk := by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact ⟨xs,valid⟩

private def binaryRoute {carrier start finish : Set V} (xs ys : List V) (lo : ℕ)
    (base : xs ≠ [] ∧ xs.Nodup ∧ xs.IsChain G.Adj ∧ (∀ x ∈ xs, x ∈ carrier) ∧
    (∀ x ∈ xs.head?, x ∈ start) ∧ (∀ x ∈ xs.getLast?, x ∈ finish) ∧ xs.length = lo)
    (plus : ys ≠ [] ∧ ys.Nodup ∧ ys.IsChain G.Adj ∧ (∀ x ∈ ys, x ∈ carrier) ∧
    (∀ x ∈ ys.head?, x ∈ start) ∧ (∀ x ∈ ys.getLast?, x ∈ finish) ∧ ys.length = lo+1) :
    RoutePiece G where
  carrier := carrier
  starts := start
  ends := finish
  lo := lo
  capacity := 1
  options k hk := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact ⟨xs,base⟩
    · exact ⟨ys,plus⟩

/-- An anchor or an inserted double-edge centre uses its single vertex. -/
noncomputable def anchorRoute (x : V) (b : BlockLabel V) (hx : triangleBlock G x = b) :
    RoutePiece G := fixedRoute (carrier := owned G b) (start := {x}) (finish := {x}) [x] 1
      (by simp [owned,hx])

/-- Two real ports on a petal are connected along its low-low edge. -/
noncomputable def twoRealRoute {x y : V} (hxy : G.Adj x y) (b : BlockLabel V)
    (hx : triangleBlock G x = b) (hy : triangleBlock G y = b) : RoutePiece G :=
  fixedRoute (carrier := owned G b) (start := {x}) (finish := {y}) [x,y] 2
    (by simp [owned,hx,hy,hxy.ne,hxy])

/-- At an all-low triangle its third corner independently supplies one extra
vertex, with both end ports fixed. -/
noncomputable def threeLowRoute {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hzy : G.Adj z y)
    (b : BlockLabel V) (hx : triangleBlock G x = b) (hy : triangleBlock G y = b)
    (hz : triangleBlock G z = b) : RoutePiece G :=
  binaryRoute (carrier := owned G b) (start := {x}) (finish := {y}) [x,y] [x,z,y] 2
    (by simp [owned,hx,hy,hxy.ne,hxy])
    (by simp [owned,hx,hy,hz,hxz.ne,hxy.ne,hzy.ne,hxz,hzy])

/-- A real-to-virtual turn has a fixed incoming low corner. Both possible
outgoing corners are adjacent to the same high anchor or inserted centre. -/
noncomputable def realVirtualRoute {x y : V} (hxy : G.Adj x y) (b : BlockLabel V)
    (hx : triangleBlock G x = b) (hy : triangleBlock G y = b) : RoutePiece G :=
  binaryRoute (carrier := owned G b) (start := {x}) (finish := {x,y}) [x] [x,y] 1
    (by simp [owned,hx])
    (by simp [owned,hx,hy,hxy.ne,hxy])

noncomputable def virtualRealRoute {x y : V} (hxy : G.Adj x y) (b : BlockLabel V)
    (hx : triangleBlock G x = b) (hy : triangleBlock G y = b) : RoutePiece G :=
  binaryRoute (carrier := owned G b) (start := {x,y}) (finish := {x}) [x] [y,x] 1
    (by simp [owned,hx])
    (by simp [owned,hx,hy,hxy.ne.symm,hxy.symm])

/-- Incidences in the multigraph with a double virtual edge expanded back to
its two legs. An incidence remembers the original endpoint(s) available for
joining consecutive local vertex lists. -/
inductive BlockPort (G : SimpleGraph V) [DecidableRel G.Adj] where
  | real (x y : V) (h : RealAdj G x y)
  | anchor (s : Finset V) (v : V) (hs : G.IsNClique 3 s) (hv : v ∈ s) (hd : G.degree v ≠ 3)
  | petal (s : Finset V) (v : V) (hs : G.IsNClique 3 s) (hv : v ∈ s) (hd : G.degree v ≠ 3)

noncomputable def BlockPort.block : BlockPort G → BlockLabel V
  | .real x _ _ => triangleBlock G x
  | .anchor _ v .. => .inr v
  | .petal s .. => .inl s

def BlockPort.edge : BlockPort G → TriangleBlockEdge G
  | .real x y h => .inl ⟨s(x,y),h⟩
  | .anchor s v hs hv hd | .petal s v hs hv hd => .inr ⟨(s,v),hs,hv,hd⟩

def BlockPort.access : BlockPort G → Set V
  | .real x _ _ | .anchor _ x .. => {x}
  | .petal s v .. => ↑(s.erase v)

/-- Shares measured in half-edge units. The two real ports of each petal
sum to two units. An all-low corner has one or two, and an anchor has zero. -/
structure PortShares (G : SimpleGraph V) [DecidableRel G.Adj] where
  share : V → V → ℕ
  le_two : ∀ x y, RealAdj G x y → share x y ≤ 2
  at_anchor : ∀ x y a, RealAdj G x y → triangleBlock G x = .inr a → share x y = 0
  at_triangle : ∀ x y s, RealAdj G x y → triangleBlock G x = .inl s →
    (∀ v ∈ s, G.degree v = 3) → 1 ≤ share x y
  at_petal : ∀ x y z w s, RealAdj G x y → RealAdj G z w → x ≠ z →
    triangleBlock G x = .inl s → triangleBlock G z = .inl s →
    (∃ v ∈ s, G.degree v ≠ 3) → share x y + share z w = 2

def BlockPort.units (S : PortShares G) : BlockPort G → ℕ
  | .real x y _ => S.share x y
  | .anchor .. | .petal .. => 0

private def AdmitsTurn (S : PortShares G) (p q : BlockPort G) (r : RoutePiece G) : Prop :=
  r.carrier = owned G p.block ∧ r.starts ⊆ p.access ∧ r.ends ⊆ q.access ∧
  2*r.lo ≤ 2 + p.units S + q.units S ∧ 2 + p.units S + q.units S ≤ 2*(r.lo + r.capacity)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem next_low {s : Finset V} (hs : G.IsNClique 3 s) {v x : V}
    (hv : v ∈ s) (hx : x ∈ s) (hne : x ≠ v) :
    ∃ y ∈ s, y ≠ x ∧ y ≠ v := by
  have hc : ((s.erase v).erase x).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne,hx⟩), Finset.card_erase_of_mem hv,
      hs.card_eq]
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase v).erase x).card)
  obtain ⟨hyx,hy'⟩ := Finset.mem_erase.mp hy
  obtain ⟨hyv,hys⟩ := Finset.mem_erase.mp hy'
  exact ⟨y,hys,hyx,hyv⟩

private theorem real_real_turn (hf : ¬ HasCycleLength G 4) (S : PortShares G)
    {x a y b : V} (ha : RealAdj G x a) (hb : RealAdj G y b)
    (hblock : triangleBlock G x = triangleBlock G y)
    (hne : (BlockPort.real x a ha).edge ≠ (BlockPort.real y b hb).edge) :
    ∃ r, AdmitsTurn S (.real x a ha) (.real y b hb) r := by
  classical
  cases hy : triangleBlock G y with
  | inr v =>
    have hx := hblock.trans hy
    obtain rfl := (triangleBlock_eq_inr_iff.1 hx).1
    obtain rfl := (triangleBlock_eq_inr_iff.1 hy).1
    have ua := S.at_anchor y a y ha hx
    have ub := S.at_anchor y b y hb hy
    exact ⟨anchorRoute y _ hy, by simp [AdmitsTurn, BlockPort.block, BlockPort.access,
      BlockPort.units, anchorRoute, fixedRoute, hy, ua, ub]⟩
  | inl s =>
    have hx := hblock.trans hy
    obtain ⟨hdx,hs,hxs⟩ := (triangleBlock_eq_inl_iff hf).1 hx
    obtain ⟨hdy,_,hys⟩ := (triangleBlock_eq_inl_iff hf).1 hy
    have hxy : x ≠ y := by
      rintro rfl
      obtain rfl : a = b := (low_corner_unique_real_neighbor hf hdx hs hxs).unique ha hb
      exact hne rfl
    have axy := hs.isClique hxs hys hxy
    by_cases allLow : ∀ v ∈ s, G.degree v = 3
    · obtain ⟨z,hzs,hzx,hzy⟩ := next_low hs hys hxs hxy
      have hz := (triangleBlock_eq_inl_iff hf).2 ⟨allLow z hzs,hs,hzs⟩
      have uamin := S.at_triangle x a s ha hx allLow
      have ubmin := S.at_triangle y b s hb hy allLow
      have uamax := S.le_two x a ha
      have ubmax := S.le_two y b hb
      refine ⟨threeLowRoute axy (hs.isClique hxs hzs hzx.symm) (hs.isClique hzs hys hzy)
        _ hx hy hz, ?_⟩
      simp [AdmitsTurn, BlockPort.block, BlockPort.access, BlockPort.units,
        threeLowRoute, binaryRoute, hx]; omega
    · push_neg at allLow
      have he := S.at_petal x a y b s ha hb hxy hx hy allLow
      refine ⟨twoRealRoute axy _ hx hy, ?_⟩
      simp [AdmitsTurn, BlockPort.block, BlockPort.access, BlockPort.units,
        twoRealRoute, fixedRoute, hx]; omega

private theorem anchored_turn (S : PortShares G) (p q : BlockPort G) (v : V)
    (hblock : triangleBlock G v = p.block) (hin : v ∈ p.access) (hout : v ∈ q.access)
    (hu : p.units S = 0) (hw : q.units S = 0) : ∃ r, AdmitsTurn S p q r := by
  refine ⟨anchorRoute v _ hblock, rfl, ?_, ?_, ?_, ?_⟩
  · exact Set.singleton_subset_iff.mpr hin
  · exact Set.singleton_subset_iff.mpr hout
  · simp [hu,hw,anchorRoute,fixedRoute]
  · simp [hu,hw,anchorRoute,fixedRoute]

private theorem real_petal_turn (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3)
    (S : PortShares G) {x a v : V} {s : Finset V} (ha : RealAdj G x a)
    (hs : G.IsNClique 3 s) (hv : v ∈ s) (hd : G.degree v ≠ 3)
    (hx : triangleBlock G x = .inl s) :
    (∃ r, AdmitsTurn S (.real x a ha) (.petal s v hs hv hd) r) ∧
    (∃ r, AdmitsTurn S (.petal s v hs hv hd) (.real x a ha) r) := by
  obtain ⟨hdx,_,hxs⟩ := (triangleBlock_eq_inl_iff hf).1 hx
  have hxv : x ≠ v := fun he => hd (he ▸ hdx)
  obtain ⟨y,hys,hyx,hyv⟩ := next_low hs hv hxs hxv
  have hy := (triangleBlock_eq_inl_iff hf).2
    ⟨(hlo (hs.isClique hys hv hyv)).resolve_right hd,hs,hys⟩
  have ha' := hs.isClique hxs hys hyx.symm
  have hsub : ({x,y} : Set V) ⊆ ↑(s.erase v) := by
    rintro z (rfl|hz)
    · exact Finset.mem_erase.mpr ⟨hxv,hxs⟩
    · obtain rfl : z = y := hz
      exact Finset.mem_erase.mpr ⟨hyv,hys⟩
  have hmax := S.le_two x a ha
  constructor
  · refine ⟨realVirtualRoute ha' _ hx hy, ?_, Set.Subset.rfl, hsub, ?_, ?_⟩
    · simp [BlockPort.block, hx,realVirtualRoute,binaryRoute]
    · simp [BlockPort.units,realVirtualRoute,binaryRoute]
    · simp [BlockPort.units,realVirtualRoute,binaryRoute]; omega
  · refine ⟨virtualRealRoute ha' _ hx hy, rfl, hsub, Set.Subset.rfl, ?_, ?_⟩
    · simp [BlockPort.units,virtualRealRoute,binaryRoute]
    · simp [BlockPort.units,virtualRealRoute,binaryRoute]; omega

private theorem port_turn (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3)
    (S : PortShares G) (p q : BlockPort G) (hblock : p.block = q.block) (he : p.edge ≠ q.edge) :
    ∃ r, AdmitsTurn S p q r := by
  cases p with
  | real x a ha =>
    cases q with
    | real y b hb => exact real_real_turn hf S ha hb hblock he
    | petal s v hs hv hd => exact (real_petal_turn hf hlo S ha hs hv hd hblock).1
    | anchor s v hs hv hd =>
      have heq := (triangleBlock_eq_inr_iff.1 hblock).1
      subst v
      exact anchored_turn S _ _ x rfl rfl rfl (S.at_anchor x a x ha hblock) rfl
  | anchor s v hs hv hd =>
    cases q with
    | real x a ha =>
      have heq := (triangleBlock_eq_inr_iff.1 hblock.symm).1
      subst x
      exact anchored_turn S _ _ v hblock.symm rfl rfl rfl (S.at_anchor v a v ha hblock.symm)
    | anchor t w ht hw hd' =>
      obtain rfl := Sum.inr.inj hblock
      exact anchored_turn S _ _ v (triangleBlock_eq_inr_iff.2 ⟨rfl, fun h => hd h.1⟩)
        rfl rfl rfl rfl
    | petal t w ht hw hd' => cases hblock
  | petal s v hs hv hd =>
    cases q with
    | real x a ha => exact (real_petal_turn hf hlo S ha hs hv hd hblock.symm).2
    | anchor t w ht hw hd' => cases hblock
    | petal t w ht hw hd' =>
      obtain rfl := Sum.inl.inj hblock
      obtain rfl := triangle_high_unique hlo hs hv hw hd hd'
      exact (he rfl).elim

def BlockPort.flip : BlockPort G → BlockPort G
  | .real x y h => .real y x ((realEdgeGraph G).symm h)
  | .anchor s v hs hv hd => .petal s v hs hv hd
  | .petal s v hs hv hd => .anchor s v hs hv hd

theorem BlockPort.access_adj_flip (p : BlockPort G) {x y : V}
    (hx : x ∈ p.access) (hy : y ∈ p.flip.access) : G.Adj x y := by
  cases p with
  | real a b h =>
    obtain rfl : x = a := hx
    obtain rfl : y = b := hy
    exact h.1
  | anchor s v hs hv hd =>
    obtain rfl : x = v := hx
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hy
    exact hs.isClique hv hm hne.symm
  | petal s v hs hv hd =>
    obtain rfl : y = v := hy
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
    exact hs.isClique hm hv hne

/-- Consecutive distinct incident edges, represented by their two directed
ports at the same contracted vertex. -/
structure BlockTurn (G : SimpleGraph V) [DecidableRel G.Adj] where
  entry : BlockPort G
  exitPort : BlockPort G
  sameBlock : entry.block = exitPort.block
  distinct : entry.edge ≠ exitPort.edge

def BlockTurn.Follows (a b : BlockTurn G) : Prop := a.exitPort.flip = b.entry

/-- A simple tour of the indexed contracted multigraph, with each double
edge expanded into its two virtual legs. Edge identities distinguish the
parallel-edge two-cycle from an immediate reversal. -/
structure BlockTour (G : SimpleGraph V) [DecidableRel G.Adj] where
  turns : List (BlockTurn G)
  distinctBlocks : (turns.map fun t => t.entry.block).Nodup
  joined : turns.IsChain BlockTurn.Follows
  wrap : ∀ a ∈ turns.getLast?, ∀ b ∈ turns.head?, a.Follows b

/-- Half-integer port shares need only be rounded after summation over the
whole tour. Every compatible integral total is realized by an actual simple
cycle of the original graph. -/
theorem blockTour_lifts_weight (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3)
    (S : PortShares G) (C : BlockTour G) {l : ℕ} (h3 : 3 ≤ l)
    (hweight : 2*l = (C.turns.map fun t => 2 + t.entry.units S + t.exitPort.units S).sum) :
    HasCycleLength G l := by
  classical
  let piece (t : BlockTurn G) := (port_turn hf hlo S _ _ t.sameBlock t.distinct).choose
  have hp (t : BlockTurn G) : AdmitsTurn S t.entry t.exitPort (piece t) :=
    (port_turn hf hlo S _ _ t.sameBlock t.distinct).choose_spec
  have joined {t t' : BlockTurn G} (h : t.Follows t') : (piece t).Joins (piece t') := by
    intro x hx y hy
    have hprev := (hp t).2.2.1 hx
    have hnext := (hp t').2.1 hy
    rw [← h] at hnext
    exact t.exitPort.access_adj_flip hprev hnext
  have sum_bounds (ts : List (BlockTurn G)) :
      2 * ((ts.map piece).map RoutePiece.lo).sum ≤
        (ts.map fun t => 2 + t.entry.units S + t.exitPort.units S).sum ∧
      (ts.map fun t => 2 + t.entry.units S + t.exitPort.units S).sum ≤
        2 * (((ts.map piece).map RoutePiece.lo).sum + ((ts.map piece).map RoutePiece.capacity).sum) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have bounds := (hp t).2.2.2
      simp only [List.map_cons,List.sum_cons]
      omega
  have hsum := sum_bounds C.turns
  apply route_cycle_interval (C.turns.map piece) _ _ _ h3 (by omega) (by omega)
  · have hn : C.turns.Pairwise (fun a b => a.entry.block ≠ b.entry.block) := by
      simpa [List.Nodup,List.pairwise_map] using C.distinctBlocks
    rw [List.pairwise_map]
    exact hn.imp fun {t t'} h => by rw [(hp t).1,(hp t').1]; exact owned_disjoint h
  · rw [List.isChain_map]
    exact C.joined.imp fun _ _ h => joined h
  · intro a ha b hb
    rw [List.getLast?_map,Option.mem_map] at ha
    rw [List.head?_map,Option.mem_map] at hb
    obtain ⟨t,ht,rfl⟩ := ha
    obtain ⟨t',ht',rfl⟩ := hb
    exact joined (C.wrap t ht t' ht')

end Turns

end Erdos64.HighEvenGirth
