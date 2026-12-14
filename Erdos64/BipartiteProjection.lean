import Erdos64.GraphRouting
import Erdos64.Subdivision

namespace Erdos64.ShortCycleReductions

open SimpleGraph HighEvenGirth

variable {A V : Type*} {J : SimpleGraph A} {H : SimpleGraph V}

private def liftWalk {u v : A} : J.Walk u v →
    (subdivision J J).Walk (.inl u) (.inl v)
  | .nil => .nil
  | @Walk.cons _ _ x y _ h p =>
    let e : J.edgeSet := ⟨s(x, y), h⟩
    have hx : (subdivision J J).Adj (.inl x) (.inr e) := Sym2.mem_mk_left x y
    have hy : (subdivision J J).Adj (.inr e) (.inl y) := Sym2.mem_mk_right x y
    .cons hx (.cons hy (liftWalk p))

private theorem liftWalk_length {u v : A} (p : J.Walk u v) :
    (liftWalk p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftWalk, ih]; omega

private theorem liftWalk_mem_left {u v : A} (p : J.Walk u v) (x : A) :
    Sum.inl x ∈ (liftWalk p).support.tail ↔ x ∈ p.support.tail := by
  induction p with
  | nil => simp [liftWalk]
  | @cons u v w h p ih =>
    simp only [liftWalk, Walk.support_cons, List.tail_cons, List.mem_cons, Sum.inl_ne_inr,
      false_or, Walk.mem_support_iff, Sum.inl.injEq, ih]

private theorem liftWalk_mem_right {u v : A} (p : J.Walk u v) (e : J.edgeSet) :
    Sum.inr e ∈ (liftWalk p).support.tail ↔ e.val ∈ p.edges := by
  induction p with
  | nil => simp [liftWalk]
  | @cons u v w h p ih =>
    simp only [liftWalk, Walk.support_cons, List.tail_cons, List.mem_cons, Sum.inr.injEq,
      Subtype.ext_iff, Walk.mem_support_iff, Sum.inr_ne_inl, false_or, ih, Walk.edges_cons]

private theorem liftWalk_nodup {u v : A} (p : J.Walk u v)
    (hs : p.support.tail.Nodup) (he : p.edges.Nodup) : (liftWalk p).support.tail.Nodup := by
  induction p with
  | nil => simp [liftWalk]
  | @cons u v w h p ih =>
    rw [Walk.support_cons, List.tail_cons, p.support_eq_cons, List.nodup_cons] at hs
    rw [Walk.edges_cons, List.nodup_cons] at he
    simp only [liftWalk, Walk.support_cons, List.tail_cons]
    rw [(liftWalk p).support_eq_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ih hs.2 he.2⟩
    · simp only [List.mem_cons, Sum.inr_ne_inl, false_or, liftWalk_mem_right]
      exact he.1
    · simpa only [liftWalk_mem_left] using hs.1

/-- A closed walk of length at least three with distinct vertices after
removing its initial vertex is a simple cycle. -/
theorem isCycle_of_nodup_tail {u : V} (w : H.Walk u u) (hn : w.support.tail.Nodup)
    (hl : 3 ≤ w.length) : w.IsCycle := by
  cases w with
  | nil => simp at hl
  | @cons u v _ h p =>
    have hp : p.IsPath := (Walk.isPath_def p).mpr (by simpa using hn)
    have hlp : 2 ≤ p.length := by simp only [Walk.length_cons] at hl; omega
    exact (Walk.cons_isCycle_iff p h).mpr ⟨hp, end_edge_not_mem_of_length p hp hlp⟩

theorem cycleLength_of_nodup_tail {u : V} (w : H.Walk u u) (hn : w.support.tail.Nodup)
    (hl : 3 ≤ w.length) : HasCycleLength H w.length :=
  ⟨u, w, isCycle_of_nodup_tail w hn hl, rfl⟩

/-- Every simple cycle lifts to a simple cycle of twice the length when
all its edges are subdivided once. -/
theorem cycleLength_double_in_subdivision {n : ℕ} (hc : HasCycleLength J n) :
    HasCycleLength (subdivision J J) (2 * n) := by
  obtain ⟨u, p, hp, rfl⟩ := hc
  have hl := liftWalk_length p
  rw [← hl]
  exact cycleLength_of_nodup_tail (liftWalk p) (liftWalk_nodup p hp.support_nodup hp.edges_nodup)
    (by have := hp.three_le_length; omega)

/-- A copy of the one-subdivision inside the original graph makes the
projected graph inherit the absence of power-of-two cycles. -/
theorem noPowerCycle_of_subdivision_embedding (f : subdivision J J →g H)
    (hf : Function.Injective f) (hH : ¬ HasPowerCycle H) : ¬ HasPowerCycle J := by
  rintro ⟨k, hk, hc⟩
  obtain ⟨u, p, hp, hlen⟩ := cycleLength_double_in_subdivision hc
  apply hH
  refine ⟨k + 1, by omega, f u, p.map f, hp.map hf, ?_⟩
  rw [Walk.length_map, hlen, pow_succ']

/-- The projection of a family of two-edge paths, indexed by their
middle vertices. -/
def midpointProjection {B : Type*} (ends : B → A × A) : SimpleGraph A :=
  fromEdgeSet (Set.range fun b => Sym2.mk (ends b))

private theorem endpoints_injective {B : Type*} (ends : B → A × A)
    (old : A → V) (mid : B → V)
    (ho : Function.Injective old) (hm : Function.Injective mid)
    (hdis : ∀ a b, old a ≠ mid b) (hne : ∀ b, (ends b).1 ≠ (ends b).2)
    (ha : ∀ b, H.Adj (old (ends b).1) (mid b) ∧ H.Adj (old (ends b).2) (mid b))
    (hfour : ¬ HasCycleLength H 4) : Function.Injective fun b => Sym2.mk (ends b) := by
  intro b c hbc
  by_contra! hnebc
  apply hfour
  let x := old (ends b).1
  let y := old (ends b).2
  have hxy : x ≠ y := ho.ne (hne b)
  have hxc : H.Adj x (mid c) ∧ H.Adj y (mid c) := by
    rcases Sym2.mk_eq_mk_iff.mp hbc with h | h
    · exact ⟨by simpa only [x, h] using (ha c).1, by simpa only [y, h] using (ha c).2⟩
    · exact ⟨by simpa only [x, h, Prod.fst_swap] using (ha c).2,
        by simpa only [y, h, Prod.snd_swap] using (ha c).1⟩
  have hmbc := hm.ne hnebc
  have hxb := hdis (ends b).1 b
  have hyb := hdis (ends b).2 b
  have hxcm := hdis (ends b).1 c
  have hycm := hdis (ends b).2 c
  exact cycle_of_vertex_list [x, mid b, y, mid c]
    (List.isChain_cons_cons.mpr ⟨(ha b).1,
      List.isChain_cons_cons.mpr ⟨(ha b).2.symm, by simpa using hxc.2⟩⟩)
    (by simp [x, y] at hxy; simp [List.nodup_cons, x, y, hxy, hxb, hyb.symm, hxcm, hycm, hmbc])
    (by simpa using hxc.1.symm) (by simp)

/-- When the original graph has no four-cycle, each used middle vertex
gives its own edge and the one-subdivision embeds into the original graph.
This includes the bijection used in the edge-count bound of §6.8. -/
theorem midpointProjection_realizes {B : Type*} (ends : B → A × A)
    (old : A → V) (mid : B → V)
    (ho : Function.Injective old) (hm : Function.Injective mid)
    (hdis : ∀ a b, old a ≠ mid b) (hne : ∀ b, (ends b).1 ≠ (ends b).2)
    (ha : ∀ b, H.Adj (old (ends b).1) (mid b) ∧ H.Adj (old (ends b).2) (mid b))
    (hfour : ¬ HasCycleLength H 4) :
    Nat.card (midpointProjection ends).edgeSet = Nat.card B ∧
      (∀ a, Nat.card ((midpointProjection ends).neighborSet a) =
        Nat.card {b : B // a ∈ Sym2.mk (ends b)}) ∧
      ∃ f : subdivision (midpointProjection ends) (midpointProjection ends) →g H,
        Function.Injective f := by
  classical
  let P := midpointProjection ends
  have hi := endpoints_injective ends old mid ho hm hdis hne ha hfour
  let g (b : B) : P.edgeSet := ⟨Sym2.mk (ends b), by
    change Sym2.mk (ends b) ∈ (fromEdgeSet _).edgeSet
    rw [edgeSet_fromEdgeSet]
    exact ⟨⟨b, rfl⟩, fun h => hne b ((Sym2.isDiag_iff_proj_eq _).mp h)⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h), ?_⟩
    intro e
    have he := e.property
    change e.val ∈ (fromEdgeSet (Set.range fun b => Sym2.mk (ends b))).edgeSet at he
    rw [edgeSet_fromEdgeSet] at he
    obtain ⟨b, hb⟩ := he.1
    exact ⟨b, Subtype.ext hb⟩
  let e := Equiv.ofBijective g hg
  have he (d : P.edgeSet) : Sym2.mk (ends (e.symm d)) = d.val :=
    congrArg Subtype.val (e.apply_symm_apply d)
  have hdegree (a : A) : Nat.card (P.neighborSet a) = Nat.card {b : B // a ∈ Sym2.mk (ends b)} := by
    let ee : P.incidenceSet a ≃ {b : B // a ∈ Sym2.mk (ends b)} :=
      { toFun := fun d =>
          let ed : P.edgeSet := ⟨d.val, d.property.1⟩
          ⟨e.symm ed, by rw [he ed]; exact d.property.2⟩
        invFun := fun b => ⟨(g b.val).val, (g b.val).property, b.property⟩
        left_inv := fun d => Subtype.ext (he ⟨d.val, d.property.1⟩)
        right_inv := fun b => Subtype.ext (e.symm_apply_apply b.val) }
    exact Nat.card_congr ((P.incidenceSetEquivNeighborSet a).symm.trans ee)
  let f : subdivision P P →g H :=
    { toFun := Sum.elim old (mid ∘ e.symm)
      map_rel' := by
        rintro (a|d) (b|d') h
        · exact (h.2 h.1).elim
        · change a ∈ d'.val at h
          rw [← he d', Sym2.mem_iff] at h
          rcases h with rfl | rfl
          · exact (ha _).1
          · exact (ha _).2
        · change b ∈ d.val at h
          rw [← he d, Sym2.mem_iff] at h
          rcases h with rfl | rfl
          · exact (ha _).1.symm
          · exact (ha _).2.symm
        · exact h.elim }
  exact ⟨Nat.card_congr e.symm, hdegree, f, Sum.elim_injective.mpr ⟨ho, hm.comp e.symm.injective,
    fun a d => hdis a (e.symm d)⟩⟩

/-- The graph projection in §6.8 after unused middle vertices have been
removed. The left degrees and the number of used right vertices are
preserved exactly as degrees and edge count, respectively. -/
theorem exists_projection_of_degree_two_side {B : Type*}
    (H : SimpleGraph (A ⊕ B))
    (hleft : ∀ a a' : A, ¬ H.Adj (.inl a) (.inl a'))
    (hright : ∀ b b' : B, ¬ H.Adj (.inr b) (.inr b'))
    (htwo : ∀ b : B, Nat.card (H.neighborSet (.inr b)) = 2)
    (hH : ¬ HasPowerCycle H) :
    ∃ P : SimpleGraph A, (¬ HasPowerCycle P) ∧ Nat.card P.edgeSet = Nat.card B ∧
      ∀ a : A, Nat.card (P.neighborSet a) = Nat.card (H.neighborSet (.inl a)) := by
  classical
  have hports (b : B) : ∃ p : A × A, p.1 ≠ p.2 ∧
      ∀ a, H.Adj (.inl a) (.inr b) ↔ a = p.1 ∨ a = p.2 := by
    obtain ⟨x, y, hxy, hset⟩ := Nat.card_eq_two_iff.mp (htwo b)
    have leftVertex (z : H.neighborSet (.inr b)) : ∃ a, z.val = Sum.inl a := by
      obtain ⟨a | b', hz⟩ := z
      · exact ⟨a, rfl⟩
      · exact (hright b b' hz).elim
    obtain ⟨u, hu⟩ := leftVertex x
    obtain ⟨v, hv⟩ := leftVertex y
    have hxa : H.Adj (.inl u) (.inr b) := by rw [← hu]; exact x.property.symm
    have hya : H.Adj (.inl v) (.inr b) := by rw [← hv]; exact y.property.symm
    refine ⟨(u, v), fun he => hxy (Subtype.ext (hu.trans (congrArg Sum.inl he |>.trans hv.symm))), ?_⟩
    intro a
    constructor
    · intro ha
      let z : H.neighborSet (.inr b) := ⟨.inl a, ha.symm⟩
      have hz : z ∈ ({x, y} : Set (H.neighborSet (.inr b))) := by rw [hset]; trivial
      rcases (show z = x ∨ z = y by simpa using hz) with hz' | hz'
      · exact Or.inl (Sum.inl.inj ((congrArg Subtype.val hz').trans hu))
      · exact Or.inr (Sum.inl.inj ((congrArg Subtype.val hz').trans hv))
    · rintro (rfl | rfl)
      · exact hxa
      · exact hya
  choose ends hne he using hports
  have ha (b : B) :
      H.Adj (.inl (ends b).1) (.inr b) ∧ H.Adj (.inl (ends b).2) (.inr b) :=
    ⟨(he b _).mpr (Or.inl rfl), (he b _).mpr (Or.inr rfl)⟩
  have hfour : ¬ HasCycleLength H 4 := by intro hc; exact hH ⟨2, le_rfl, hc⟩
  obtain ⟨hcard, hdeg, f, hf⟩ := midpointProjection_realizes ends Sum.inl Sum.inr
    Sum.inl_injective Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) hne ha hfour
  refine ⟨midpointProjection ends, noPowerCycle_of_subdivision_embedding f hf hH, hcard, ?_⟩
  intro a
  rw [hdeg a]
  apply Nat.card_congr
  refine { toFun := fun b => ⟨.inr b.val, (he b.val a).mpr (Sym2.mem_iff.mp b.property)⟩
           invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨a' | b, hb⟩
    · exact (hleft a a' hb).elim
    · exact ⟨b, Sym2.mem_iff.mpr ((he b a).mp hb)⟩
  · intro b
    rfl
  · rintro ⟨a' | b, hb⟩
    · exact (hleft a a' hb).elim
    · rfl

end Erdos64.ShortCycleReductions
