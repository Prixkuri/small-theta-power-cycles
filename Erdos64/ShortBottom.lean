import Erdos64.SimpleBottom
import Erdos64.ShortCyclePacking

namespace Erdos64.HighEvenGirth
open SimpleGraph

open private walk_of_chain route_nodup route_chain
  route_head route_last port_turn AdmitsTurn from Erdos64.GraphRouting
open private middles doubleCentre from Erdos64.ContractedLifts

variable {V : Type*} {G : SimpleGraph V}

private theorem list_cycle_cover {xs : List V} (hc : xs.IsChain G.Adj) (hn : xs.Nodup)
    (wrap : ∀ x ∈ xs.getLast?, ∀ y ∈ xs.head?, G.Adj x y) (h3 : 3 ≤ xs.length) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = xs.length ∧ xs ⊆ p.support := by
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
    exact ⟨y,.cons hxy p,(Walk.cons_isCycle_iff _ _).2
      ⟨hpath,end_edge_not_mem_of_length p hpath (by omega)⟩, hl.symm, by simp [hp]⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- A half-unit at every low corner. Integrality on individual real edges
is unnecessary when taking the minimum available itinerary in each block. -/
private noncomputable def halves : PortShares G where
  share x _ := if (triangleBlock G x).isLeft then 1 else 0
  le_two _ _ _ := by split <;> omega
  at_anchor x y a h ha := by simp [ha]
  at_triangle x y s h hs _ := by simp [hs]
  at_petal x y z w s h₁ h₂ hne hx hz hv := by simp [hx,hz]

private theorem units_le_one (p : BlockPort G) : p.units halves ≤ 1 := by
  cases p with
  | real x y h => simp only [BlockPort.units,halves]; split <;> omega
  | anchor s v hs hv hd => exact Nat.zero_le _
  | petal s v hs hv hd => exact Nat.zero_le _

/-- Shortest local choices produce a simple cycle in the original graph
with at most twice as many edges, meeting every original bottom block. -/
theorem contractedTour_short_lift (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3)
    (C : ContractedTour G) (hlen : 3 ≤ C.turns.length) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length ≤ 2*C.turns.length ∧
      ∀ t ∈ C.turns, ∃ x ∈ p.support, triangleBlock G x = t.outgoing.startPort.block := by
  classical
  let B := C.expand hf
  let piece (t : BlockTurn G) := (port_turn hf hlo halves _ _ t.sameBlock t.distinct).choose
  have hp (t : BlockTurn G) : AdmitsTurn halves t.entry t.exitPort (piece t) :=
    (port_turn hf hlo halves _ _ t.sameBlock t.distinct).choose_spec
  let seg (t : BlockTurn G) := ((piece t).options 0 (Nat.zero_le _)).choose
  have hs (t : BlockTurn G) : (piece t).Fits (seg t) ∧ (seg t).length = (piece t).lo := by
    obtain ⟨hne,hn,hc,hs',hh,hl,hsize⟩ := ((piece t).options 0 (Nat.zero_le _)).choose_spec
    exact ⟨⟨hne,hn,hc,hs',hh,hl⟩,hsize⟩
  have fit (ts : List (BlockTurn G)) : List.Forall₂ RoutePiece.Fits (ts.map piece) (ts.map seg) := by
    induction ts with
    | nil => exact .nil
    | cons t ts ih => exact .cons (hs t).1 ih
  have joins {a b : BlockTurn G} (h : a.Follows b) : (piece a).Joins (piece b) := by
    intro x hx y hy
    have ha := (hp a).2.2.1 hx
    have hb := (hp b).2.1 hy
    rw [←h] at hb
    exact a.exitPort.access_adj_flip ha hb
  have sep : (B.turns.map piece).Pairwise (fun p q => Disjoint p.carrier q.carrier) := by
    have hn : B.turns.Pairwise (fun a b => a.entry.block ≠ b.entry.block) := by
      simpa [List.Nodup,List.pairwise_map] using B.distinctBlocks
    rw [List.pairwise_map]
    exact hn.imp fun {a b} h => by rw [(hp a).1,(hp b).1]; exact owned_disjoint h
  have conn : (B.turns.map piece).IsChain RoutePiece.Joins := by
    rw [List.isChain_map]
    exact B.joined.imp fun _ _ h => joins h
  let vs := B.turns.flatMap seg
  have close : ∀ x ∈ vs.getLast?, ∀ y ∈ vs.head?, G.Adj x y := by
    intro x hx y hy
    obtain ⟨a,ha,hax⟩ := route_last (fit B.turns) hx
    obtain ⟨b,hb,hby⟩ := route_head (fit B.turns) hy
    rw [List.getLast?_map, Option.mem_map] at ha
    rw [List.head?_map, Option.mem_map] at hb
    obtain ⟨ta,hta,rfl⟩ := ha
    obtain ⟨tb,htb,rfl⟩ := hb
    exact joins (B.wrap ta hta tb htb) x hax y hby
  have tile_bounds (t : ContractedTurn G) :
      1 ≤ (t.expand.flatMap seg).length ∧ (t.expand.flatMap seg).length ≤ 2 := by
    have hlo' := (hp t.base).2.2.2.1
    have hu := units_le_one t.base.entry
    have hw := units_le_one t.base.exitPort
    have hs' := (hs t.base).2
    have hne := (hs t.base).1.1
    have hpos := List.length_pos_of_ne_nil hne
    cases he : t.outgoing with
    | leg q hk =>
      simp [ContractedTurn.expand,he,middles]
      omega
    | double v hv s q hvs hvq hn =>
      let z := doubleCentre hv hvs hvq hn
      have zbound := (hp z).2.2.2.1
      have zsize := (hs z).2
      have h₀ : t.base.exitPort.units halves = 0 := by
        change t.outgoing.startPort.units _ = 0
        rw [he]
        rfl
      have h₁ : z.entry.units halves = 0 := rfl
      have h₂ : z.exitPort.units halves = 0 := rfl
      change 1 ≤ ((t.base :: middles t.outgoing).flatMap seg).length ∧
        ((t.base :: middles t.outgoing).flatMap seg).length ≤ 2
      rw [he]
      change 1 ≤ ([t.base,z].flatMap seg).length ∧ ([t.base,z].flatMap seg).length ≤ 2
      simp
      omega
  have length_bounds (ts : List (ContractedTurn G)) :
      ts.length ≤ ((ts.flatMap ContractedTurn.expand).flatMap seg).length ∧
      ((ts.flatMap ContractedTurn.expand).flatMap seg).length ≤ 2*ts.length := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have hb := tile_bounds t
      simp only [List.flatMap_cons,List.flatMap_append,List.length_append,List.length_cons]
      omega
  have hlength : C.turns.length ≤ vs.length ∧ vs.length ≤ 2*C.turns.length := length_bounds _
  obtain ⟨u,p,hp',hl,hsub⟩ := list_cycle_cover (route_chain (fit B.turns) conn)
    (route_nodup (fit B.turns) sep) close (by change 3 ≤ vs.length; omega)
  refine ⟨u,p,hp',by change p.length = vs.length at hl; omega,?_⟩
  intro t ht
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (hs t.base).1.1
  have hm : t.base ∈ B.turns := List.mem_flatMap.mpr ⟨t,ht,by simp [ContractedTurn.expand]⟩
  have hh := (hs t.base).1.2.2.2.1 x hx
  rw [(hp t.base).1] at hh
  exact ⟨x,hsub (List.mem_flatMap.mpr ⟨t.base,hm,hx⟩),hh.trans t.same⟩

private theorem triangle_blocks (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3)
    {s : Finset V} (hs : G.IsNClique 3 s) :
    ∃ b : Finset (BlockLabel V), b.card ≤ 2 ∧ ∀ v ∈ s, triangleBlock G v ∈ b := by
  classical
  by_cases high : ∃ v ∈ s, G.degree v ≠ 3
  · obtain ⟨a,ha,hd⟩ := high
    refine ⟨{.inl s,.inr a},by simp,?_⟩
    intro v hv
    by_cases h : G.degree v = 3
    · simp [(triangleBlock_eq_inl_iff hf).2 ⟨h,hs,hv⟩]
    · obtain rfl := triangle_high_unique hlo hs hv ha h hd
      simp [triangleBlock_eq_inr_iff.2 (show v=v ∧ _ from ⟨rfl, fun h' => h h'.1⟩)]
  · push_neg at high
    exact ⟨{.inl s},by simp,fun v hv => Finset.mem_singleton.2
      ((triangleBlock_eq_inl_iff hf).2 ⟨high v hv,hs,hv⟩)⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem walk_three_triangle {u : V} (p : G.Walk u u) (hl : p.length = 3) :
    ∃ s : Finset V, G.IsNClique 3 s ∧ ∀ x ∈ p.support, x ∈ s := by
  cases p with
  | nil => simp at hl
  | @cons _ b _ hab q =>
    cases q with
    | nil => simp at hl
    | @cons _ c _ hbc r =>
      cases r with
      | nil => simp at hl
      | cons hca t =>
        cases t with
        | nil => exact ⟨{u,b,c},is3Clique_triple_iff.2 ⟨hab,hca.symm,hbc⟩,by simp⟩
        | cons _ t => simp at hl

private theorem four_le_cover_length (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3)
    (C : ContractedTour G) (hn : 3 ≤ C.turns.length) {u : V}
    (p : G.Walk u u) (hp : p.IsCycle)
    (cover : ∀ t ∈ C.turns, ∃ x ∈ p.support, triangleBlock G x = t.outgoing.startPort.block) :
    4 ≤ p.length := by
  classical
  by_contra! h
  obtain ⟨s,hs,hsub⟩ := walk_three_triangle p (by have := hp.three_le_length; omega)
  obtain ⟨b,hcard,hb⟩ := triangle_blocks hf hlo hs
  let bs := C.turns.map fun t => t.outgoing.startPort.block
  have included : bs.toFinset ⊆ b := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    obtain ⟨x,hx,he⟩ := cover t ht
    exact he ▸ hb x (hsub x hx)
  have hbound := Finset.card_le_card included
  have he : bs.toFinset.card = C.turns.length := by
    rw [List.toFinset_card_of_nodup C.vertices,List.length_map]
  omega

private theorem short_original_vertices (hf : ¬ HasCycleLength G 4) {K : ℕ}
    (hno : ∀ l ≤ K, Even l → ¬ HasCycleLength G l) {u : V} (p : G.Walk u u)
    (hp : p.IsCycle) (hl : 4 ≤ p.length) (hk : p.length+3 ≤ K) :
    ∀ x ∈ p.support, ∃ v, triangleBlock G x = .inr v := by
  classical
  intro x hx
  cases he : triangleBlock G x with
  | inr v => exact ⟨v,rfl⟩
  | inl s =>
    obtain ⟨hd,hs,hxs⟩ := (triangleBlock_eq_inl_iff hf).1 he
    obtain ⟨a,b,c,hab,hac,hbc,htri⟩ := is3Clique_iff.mp hs
    let q : G.Walk a a := .cons hab (.cons hbc (.cons hac.symm .nil))
    have hq : q.IsCycle := by
      simp [q,Walk.cons_isCycle_iff,Walk.isPath_def,hab.ne,hab.ne.symm,
        hac.ne,hac.ne.symm,hbc.ne]
    have hxq : x ∈ q.support := by simp [q]; simp [htri] at hxs; tauto
    have eq := short_cycle_eq_at_degree_three p q hp hq (by
      intro hne
      apply Finset.disjoint_left.mpr
      intro e hc hd'
      obtain ⟨l,hev,hbound,hcy⟩ := even_cycle_of_shared_edge p q hp hq hne
        (List.mem_toFinset.mp hc) (List.mem_toFinset.mp hd')
      exact hno l (hbound.trans hk) hev hcy) hd hx hxq
    have eq' := congrArg Finset.card eq
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
      List.toFinset_card_of_nodup hq.isTrail.edges_nodup,Walk.length_edges,Walk.length_edges] at eq'
    have : q.length = 3 := rfl
    omega

theorem short_contracted_tour_anchors (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3) {L : ℕ}
    (hno : ∀ l ≤ 4*L+4, Even l → ¬ HasCycleLength G l)
    (C : ContractedTour G) (h3 : 3 ≤ C.turns.length) (hl : C.turns.length ≤ 2*L) :
    ∀ t ∈ C.turns, ∃ v, t.outgoing.startPort.block = .inr v := by
  obtain ⟨u,p,hp,hsize,hcover⟩ := contractedTour_short_lift hf hlo C h3
  have hfour := four_le_cover_length hf hlo C h3 p hp hcover
  intro t ht
  obtain ⟨x,hx,he⟩ := hcover t ht
  obtain ⟨v,hv⟩ := short_original_vertices hf hno p hp hfour (by omega) x hx
  exact ⟨v,he.symm.trans hv⟩

open private next_index last_index from Erdos64.SimpleBottom

/-- If G excludes even cycles through 4L+4, every vertex of every bottom
cycle through length 2L is an original singleton anchor. -/
theorem short_bottom_all_anchors (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3) {L : ℕ}
    (hno : ∀ l ≤ 4*L+4, Even l → ¬ HasCycleLength G l)
    {u : contractedVertices G} (p : (simpleBottom G).Walk u u) (hc : p.IsCycle)
    (hl : p.length ≤ 2*L) : ∀ a ∈ p.support, ∃ v : V, a.val = .inr v := by
  have hn := hc.three_le_length
  letI : NeZero p.length := ⟨by omega⟩
  let v (i : Fin p.length) := p.getVert i.val
  have hi : Function.Injective v := by
    intro a b he
    apply Fin.ext
    exact hc.getVert_injOn' (by have := a.isLt; change a.val ≤ p.length-1; omega)
      (by have := b.isLt; change b.val ≤ p.length-1; omega) he
  have hstep (i : Fin p.length) : (simpleBottom G).Adj (v i) (v (i+1)) := by
    have he : v (i+1) = p.getVert (i.val+1) := by
      by_cases hlt : i.val+1 < p.length
      · rw [show i+1 = ⟨i.val+1,hlt⟩ from next_index hn hlt]
      · have he : i.val+1 = p.length := by have := i.isLt; omega
        have hil : i = ⟨p.length-1,by omega⟩ := Fin.ext (show i.val=p.length-1 by omega)
        rw [he,hil,last_index hn,Walk.getVert_length]
        exact p.getVert_zero
    exact he ▸ p.adj_getVert_succ i.isLt
  obtain ⟨C,hlen,hcov,_⟩ := indexed_bottom_tour hf hn v hi hstep
  have only := short_contracted_tour_anchors hf hlo hno C (by omega) (by omega)
  intro a ha
  obtain ⟨k,hk,hb⟩ := Walk.mem_support_iff_exists_getVert.1 ha
  have hit : ∃ i, v i = a := by
    rcases lt_or_eq_of_le hb with hlt | he
    · exact ⟨⟨k,hlt⟩,hk⟩
    · rw [he,Walk.getVert_length] at hk
      exact ⟨0,p.getVert_zero.trans hk⟩
  obtain ⟨i,rfl⟩ := hit
  obtain ⟨t,ht,he⟩ := hcov i
  exact he ▸ only t ht

end Erdos64.HighEvenGirth
