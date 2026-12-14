import Erdos64.BipartiteProjection
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Option

namespace Erdos64.ShortCycleReductions

open SimpleGraph

universe u

variable {V : Type u} (G : SimpleGraph V) (root : V)

private abbrev JoinedVertex (root : V) := Option (Bool × {v : V // v ≠ root})

private def uncopy : JoinedVertex root → V
  | none => root
  | some (_, v) => v.val

private def onSide {root : V} (v : JoinedVertex root) (side : Bool) : Prop :=
  match v with
  | none => True
  | some (b, _) => b = side

private def joined : SimpleGraph (JoinedVertex root) where
  Adj v w := G.Adj (uncopy root v) (uncopy root w) ∧
    ∃ b, onSide v b ∧ onSide w b
  symm := fun _ _ ⟨h, b, hb, hb'⟩ => ⟨h.symm, b, hb', hb⟩
  loopless := fun _ h => h.1.ne rfl

private def joinedProjection : joined G root →g G :=
  ⟨uncopy root, fun h => h.1⟩

private theorem injective_on_side (b : Bool) :
    Set.InjOn (uncopy root) {v | onSide v b} := by
  rintro (_ | ⟨s, v⟩) hx (_ | ⟨t, w⟩) hy h
  · rfl
  · exact (w.property h.symm).elim
  · exact (v.property h).elim
  · have hs : s = b := hx
    have ht : t = b := hy
    subst s t
    exact congrArg some (Prod.ext rfl (Subtype.ext h))

private theorem side_unique {v : JoinedVertex root} {a b : Bool}
    (hv : v ≠ none) (ha : onSide v a) (hb : onSide v b) : a = b := by
  cases v with
  | none => exact (hv rfl).elim
  | some v => exact ha.symm.trans hb

private theorem chain_in_one_side {l : List (JoinedVertex root)}
    (hc : l.IsChain (joined G root).Adj) (hn : none ∉ l) :
    ∃ b, ∀ v ∈ l, onSide v b := by
  induction l with
  | nil => exact ⟨false, by simp⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x with
      | none => exact ⟨false, by simp [onSide]⟩
      | some p => exact ⟨p.1, by simp [onSide]⟩
    | cons y ys =>
      obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨b, hb⟩ := ih htail (fun h => hn (List.mem_cons_of_mem _ h))
      obtain ⟨_, c, hxc, hyc⟩ := hxy
      have hyn : y ≠ none := fun he => hn (by simp [he])
      have hbc := side_unique root hyn (hb y (by simp)) hyc
      have hx : onSide x b := hbc.symm ▸ hxc
      exact ⟨b, fun v hv => (List.mem_cons.mp hv).elim
        (fun he => he.symm ▸ hx) (hb v)⟩

private theorem tail_in_one_side {u : JoinedVertex root}
    (p : (joined G root).Walk u u) (hp : p.IsCycle) :
    ∃ (v : JoinedVertex root) (q : (joined G root).Walk v v) (b : Bool),
      q.IsCycle ∧ q.length = p.length ∧ ∀ x ∈ q.support.tail, onSide x b := by
  classical
  by_cases h : none ∈ p.support
  · let q := p.rotate h
    have hq : q.IsCycle := hp.rotate h
    have hlen : q.length = p.length := by
      change (p.rotate h).length = _
      rw [Walk.rotate, Walk.length_append, add_comm, ← Walk.length_append, Walk.take_spec]
    refine ⟨none, q, ?_⟩
    clear_value q
    cases q with
    | nil => exact (hq.ne_nil rfl).elim
    | @cons _ v _ hadj q =>
      have hn : q.support.Nodup := by simpa using hq.support_nodup
      have he : q.support.dropLast ++ [none] = q.support := by
        simpa only [q.getLast_support] using List.dropLast_append_getLast q.support_ne_nil
      have hd := List.nodup_append'.mp (he.symm ▸ hn)
      have hnone : none ∉ q.support.dropLast := fun hm => hd.2.2 hm (by simp)
      obtain ⟨b, hb⟩ := chain_in_one_side G root q.isChain_adj_support.dropLast hnone
      refine ⟨b, hq, hlen, ?_⟩
      intro x hx
      change x ∈ q.support at hx
      rw [← he, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hb x hx
      · obtain rfl : x = none := by simpa using hx
        trivial
  · obtain ⟨b, hb⟩ := chain_in_one_side G root p.isChain_adj_support h
    exact ⟨u, p, b, hp, rfl, fun x hx => hb x (List.mem_of_mem_tail hx)⟩

private theorem joined_no_power (hG : ¬ HasPowerCycle G) : ¬ HasPowerCycle (joined G root) := by
  rintro ⟨k, hk, u, p, hp, hlen⟩
  obtain ⟨v, q, b, hq, hqLen, hb⟩ := tail_in_one_side G root p hp
  let f := joinedProjection G root
  have hn : (q.map f).support.tail.Nodup := by
    rw [Walk.support_map, ← List.map_tail]
    exact hq.support_nodup.map_on (fun x hx y hy he =>
      injective_on_side root b (hb x hx) (hb y hy) he)
  have hq3 := hq.three_le_length
  have hw : (q.map f).length = 2 ^ k := by rw [Walk.length_map, hqLen, hlen]
  apply hG
  refine ⟨k, hk, hw ▸ cycleLength_of_nodup_tail (q.map f) hn ?_⟩
  simpa only [Walk.length_map] using hq3

variable [DecidableEq V]

private def copy (b : Bool) (v : V) : JoinedVertex root :=
  if h : v = root then none else some (b, ⟨v, h⟩)

private theorem uncopy_copy (b : Bool) (v : V) : uncopy root (copy root b v) = v := by
  by_cases h : v = root <;> simp [copy, uncopy, h]

private theorem onSide_copy (b : Bool) (v : V) : onSide (copy root b v) b := by
  by_cases h : v = root <;> simp [copy, onSide, h]

/-- Repair a graph with one possible two-valent vertex by identifying
that vertex in two disjoint copies. All simple cycles stay in one copy. -/
theorem repair_one_degree_two [Fintype V]
    (hG : ¬ HasPowerCycle G) (hroot : 2 ≤ Nat.card (G.neighborSet root))
    (hother : ∀ v ≠ root, 3 ≤ Nat.card (G.neighborSet v)) :
    ∃ (W : Type u) (_ : Fintype W) (K : SimpleGraph W),
      (¬ HasPowerCycle K) ∧ (∀ w, 3 ≤ Nat.card (K.neighborSet w)) ∧
      Nat.card W = 2 * Nat.card V - 1 := by
  classical
  refine ⟨JoinedVertex root, inferInstance, joined G root, joined_no_power G root hG, ?_, ?_⟩
  · rintro (_ | ⟨b, v⟩)
    · let f (p : Bool × G.neighborSet root) : (joined G root).neighborSet none :=
        ⟨some (p.1, ⟨p.2.val, p.2.property.ne.symm⟩),
          p.2.property, p.1, trivial, rfl⟩
      have hf : Function.Injective f := by
        intro ⟨b, v⟩ ⟨c, w⟩ h
        have he := Option.some.inj (congrArg Subtype.val h)
        have hb := congrArg (fun p : Bool × {t : V // t ≠ root} => p.1) he
        have hv := congrArg (fun p : Bool × {t : V // t ≠ root} => p.2.val) he
        exact Prod.ext hb (Subtype.ext hv)
      have hcard := Nat.card_le_card_of_injective f hf
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hcard
      omega
    · let f (w : G.neighborSet v.val) : (joined G root).neighborSet (some (b, v)) :=
        ⟨copy root b w.val, by
          refine ⟨?_, b, rfl, onSide_copy root b w.val⟩
          change G.Adj v.val (uncopy root (copy root b w.val))
          rw [uncopy_copy]
          exact w.property⟩
      have hf : Function.Injective f := by
        intro x y h
        apply Subtype.ext
        simpa only [f, uncopy_copy] using congrArg
          (fun z => uncopy root (Subtype.val z)) h
      exact (hother v.val v.property).trans (Nat.card_le_card_of_injective f hf)
  · have hc := Fintype.card_subtype_compl (fun v : V => v = root)
    rw [Fintype.card_subtype_eq] at hc
    simp only [JoinedVertex, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod,
      Fintype.card_bool, hc]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
    omega

/-- Complete the repair step when the exceptional vertex can also be a
leaf. In that case its only neighbour becomes the exceptional vertex
after deletion. The resulting graph has at most twice the old order
minus one. -/
theorem repair_one_low_degree [Fintype V]
    (hG : ¬ HasPowerCycle G) (hroot : 0 < Nat.card (G.neighborSet root))
    (hother : ∀ v ≠ root, 3 ≤ Nat.card (G.neighborSet v)) :
    ∃ (W : Type u) (_ : Fintype W) (K : SimpleGraph W), Nonempty W ∧
      (¬ HasPowerCycle K) ∧ (∀ w, 3 ≤ Nat.card (K.neighborSet w)) ∧
      Nat.card W ≤ 2 * Nat.card V - 1 := by
  classical
  have hvpos : 0 < Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨root⟩
  by_cases htwo : 2 ≤ Nat.card (G.neighborSet root)
  · obtain ⟨W, inst, K, hK, hm, hc⟩ := repair_one_degree_two G root hG htwo hother
    letI : Fintype W := inst
    have hW : Nonempty W := by
      apply Fintype.card_pos_iff.mp
      rw [← Nat.card_eq_fintype_card, hc]
      omega
    exact ⟨W, inst, K, hW, hK, hm, hc.le⟩
  have hone : Nat.card (G.neighborSet root) = 1 := by omega
  obtain ⟨z, hz⟩ := Nat.card_eq_one_iff_exists.mp hone
  let S : Set V := {root}ᶜ
  let K := G.induce S
  let target : S := ⟨z.val, by simpa [S] using z.property.ne.symm⟩
  have hdegree (v : S) : Nat.card (K.neighborSet v) =
      ((G.neighborFinset v.val).erase root).card := by
    let ee : K.neighborSet v ≃ {w // w ∈ (G.neighborFinset v.val).erase root} :=
      { toFun := fun w => ⟨w.val.val, Finset.mem_erase.mpr
          ⟨show w.val.val ≠ root from w.val.property,
            by rw [mem_neighborFinset]; exact w.property⟩⟩
        invFun := fun w => ⟨⟨w.val, (Finset.mem_erase.mp w.property).1⟩,
          by
            change G.Adj v.val w.val
            exact (G.mem_neighborFinset v.val w.val).mp (Finset.mem_erase.mp w.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr ee, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hK : ¬ HasPowerCycle K := by
    rintro ⟨k, hk, v, p, hp, hlen⟩
    let f := SimpleGraph.Embedding.induce (G := G) S
    exact hG ⟨k, hk, v.val, p.map f.toHom, hp.map f.injective, by simpa using hlen⟩
  have hraw (v : S) : 3 ≤ (G.neighborFinset v.val).card := by
    rw [card_neighborFinset_eq_degree, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hother v.val (show v.val ≠ root from v.property)
  have hmin : 2 ≤ Nat.card (K.neighborSet target) := by
    rw [hdegree target]
    have h := Finset.pred_card_le_card_erase
      (s := G.neighborFinset target.val) (a := root)
    have h₃ := hraw target
    omega
  have hrest (v : S) (hv : v ≠ target) : 3 ≤ Nat.card (K.neighborSet v) := by
    have hnot : root ∉ G.neighborFinset v.val := by
      intro ha
      have hrv : G.Adj root v.val := (show G.Adj v.val root by simpa using ha).symm
      have he : v.val = z.val := congrArg (fun y : G.neighborSet root => y.val) (hz ⟨v.val, hrv⟩)
      exact hv (Subtype.ext he)
    rw [hdegree v, Finset.erase_eq_of_notMem hnot]
    exact hraw v
  obtain ⟨W, inst, J, hJ, hm, hc⟩ := repair_one_degree_two K target hK hmin hrest
  letI : Fintype W := inst
  have hSle : Nat.card S ≤ Nat.card V := Nat.card_le_card_of_injective _ Subtype.val_injective
  have hSpos : 0 < Nat.card S := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨target⟩
  have hW : Nonempty W := by
    apply Fintype.card_pos_iff.mp
    rw [← Nat.card_eq_fintype_card, hc]
    omega
  exact ⟨W, inst, J, hW, hJ, hm, by omega⟩

/-- The graph-theoretic part of §6.8 after edge selection. Unused right
vertices have already been removed. The left side has at most one
exceptional non-isolated vertex, and the right side consists of degree-two
vertices. The comparison uses the order of the two original sides. -/
theorem bounded_graph_from_selected_bipartite {A B : Type u} [Fintype A] [Fintype B]
    (H : SimpleGraph (A ⊕ B)) (special : A)
    (hleft : ∀ a a' : A, ¬ H.Adj (.inl a) (.inl a'))
    (hright : ∀ b b' : B, ¬ H.Adj (.inr b) (.inr b'))
    (htwo : ∀ b : B, Nat.card (H.neighborSet (.inr b)) = 2)
    (hothers : ∀ a ≠ special,
      Nat.card (H.neighborSet (.inl a)) = 0 ∨ 3 ≤ Nat.card (H.neighborSet (.inl a)))
    (hH : ¬ HasPowerCycle H) [Nonempty B] {rightOrder : ℕ}
    (hB : Nat.card B ≤ rightOrder) :
    ∃ (W : Type u) (_ : Fintype W) (K : SimpleGraph W), Nonempty W ∧
      (¬ HasPowerCycle K) ∧ (∀ w, 3 ≤ Nat.card (K.neighborSet w)) ∧
      Nat.card W ≤ 2 * Nat.card A - 1 ∧ 3 * Nat.card W ≤ 4 * rightOrder + 1 := by
  classical
  obtain ⟨P, hP, hcard, hdegree⟩ :=
    exists_projection_of_degree_two_side H hleft hright htwo hH
  let S := P.support
  let Q := P.induce S
  have hB₀ : 0 < Nat.card B := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hedge : Nonempty P.edgeSet := by
    apply Fintype.card_pos_iff.mp
    rwa [← Nat.card_eq_fintype_card, hcard]
  have hs : Nonempty S := by
    obtain ⟨⟨e, he⟩⟩ := hedge
    induction e using Sym2.ind with
    | h a b => exact ⟨⟨a, ⟨b, he⟩⟩⟩
  have hSle : Nat.card S ≤ Nat.card A := Nat.card_le_card_of_injective _ Subtype.val_injective
  have hQ : ¬ HasPowerCycle Q := by
    rintro ⟨k, hk, v, p, hp, hlen⟩
    let f := SimpleGraph.Embedding.induce (G := P) S
    exact hP ⟨k, hk, v.val, p.map f.toHom, hp.map f.injective, by simpa using hlen⟩
  have hd (a : S) : Nat.card (Q.neighborSet a) = Nat.card (H.neighborSet (.inl a.val)) := by
    have h := degree_induce_support (G := P) a
    exact (by simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using h :
      Nat.card (Q.neighborSet a) = Nat.card (P.neighborSet a.val)).trans (hdegree a.val)
  have hdpos (a : S) : 0 < Nat.card (Q.neighborSet a) := by
    obtain ⟨w, hw⟩ := a.property
    let v : S := ⟨w, ⟨a.val, hw.symm⟩⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨v, hw⟩⟩
  have hdrest (a : S) (ha : a.val ≠ special) : 3 ≤ Nat.card (Q.neighborSet a) := by
    have hd' := hd a
    rcases hothers a.val ha with h0 | h3
    · have := hdpos a
      omega
    · omega
  have hhand : ∑ a, Q.degree a = 2 * Nat.card B := by
    rw [Q.sum_degrees_eq_twice_card_edges, card_edgeFinset_induce_support]
    simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using
      congrArg (2 * ·) hcard
  have hspos : 0 < Nat.card S := Nat.card_pos_iff.mpr ⟨hs, inferInstance⟩
  by_cases hx : special ∈ S
  · let x : S := ⟨special, hx⟩
    have hdx : 1 ≤ Q.degree x := by
      simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hdpos x
    have hsum : 3 * (Fintype.card S - 1) ≤ ∑ a ∈ Finset.univ.erase x, Q.degree a := by
      simpa [Finset.card_erase_of_mem (Finset.mem_univ x), Nat.mul_comm 3] using
        (Finset.sum_le_sum (fun a ha => by
          have hm := hdrest a (fun he => (Finset.ne_of_mem_erase ha) (Subtype.ext he))
          simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hm) :
          ∑ _a ∈ Finset.univ.erase x, 3 ≤ ∑ a ∈ Finset.univ.erase x, Q.degree a)
    have he : (∑ a ∈ Finset.univ.erase x, Q.degree a) + Q.degree x = 2 * Nat.card B := by
      rw [← hhand]
      exact Finset.sum_erase_add Finset.univ (fun a => Q.degree a) (Finset.mem_univ x)
    rw [← Nat.card_eq_fintype_card] at hsum
    have hSbound : 3 * Nat.card S ≤ 2 * Nat.card B + 2 := by omega
    obtain ⟨W, inst, K, hW, hK, hm, hWle⟩ := repair_one_low_degree Q x hQ (hdpos x)
      (fun a ha => hdrest a (fun he => ha (Subtype.ext he)))
    exact ⟨W, inst, K, hW, hK, hm, by omega, by omega⟩
  · have hmin (a : S) := hdrest a (fun he => hx (he ▸ a.property))
    have hsum : 3 * Fintype.card S ≤ ∑ a, Q.degree a := by
      simpa [Nat.mul_comm 3] using
        (Finset.sum_le_sum (fun a _ => by
          simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hmin a) :
          ∑ _a : S, 3 ≤ ∑ a, Q.degree a)
    rw [← Nat.card_eq_fintype_card] at hsum
    exact ⟨S, inferInstance, Q, hs, hQ, hmin, by omega, by omega⟩

theorem smaller_graph_from_selected_bipartite {A B : Type u} [Fintype A] [Fintype B]
    (H : SimpleGraph (A ⊕ B)) (special : A)
    (hleft : ∀ a a' : A, ¬ H.Adj (.inl a) (.inl a'))
    (hright : ∀ b b' : B, ¬ H.Adj (.inr b) (.inr b'))
    (htwo : ∀ b : B, Nat.card (H.neighborSet (.inr b)) = 2)
    (hothers : ∀ a ≠ special,
      Nat.card (H.neighborSet (.inl a)) = 0 ∨ 3 ≤ Nat.card (H.neighborSet (.inl a)))
    (hH : ¬ HasPowerCycle H) [Nonempty B] {rightOrder : ℕ}
    (hB : Nat.card B ≤ rightOrder) (horder : Nat.card A ≤ rightOrder) :
    ∃ (W : Type u) (_ : Fintype W) (K : SimpleGraph W), Nonempty W ∧
      (¬ HasPowerCycle K) ∧ (∀ w, 3 ≤ Nat.card (K.neighborSet w)) ∧
      Nat.card W < Nat.card A + rightOrder := by
  obtain ⟨W, inst, K, hW, hK, hm, hsize, _⟩ :=
    bounded_graph_from_selected_bipartite H special hleft hright htwo hothers hH hB
  have ha : 0 < Nat.card A := Nat.card_pos_iff.mpr ⟨⟨special⟩, inferInstance⟩
  exact ⟨W, inst, K, hW, hK, hm, by omega⟩

end Erdos64.ShortCycleReductions
