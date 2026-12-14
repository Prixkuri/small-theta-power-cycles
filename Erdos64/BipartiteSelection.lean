import Erdos64.ShortCycleReductions
import Erdos64.OneVertexRepair

namespace Erdos64.ShortCycleReductions

open SimpleGraph

universe u

variable {A B : Type u} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Crossing edges with a fixed order of the two sides. -/
abbrev CrossingEdge (H : SimpleGraph (A ⊕ B)) :=
  {p : A × B // H.Adj (.inl p.1) (.inr p.2)}

variable (H : SimpleGraph (A ⊕ B)) [DecidableRel H.Adj]

def leftEdges (a : A) : Finset (CrossingEdge H) :=
  Finset.univ.filter fun e => e.val.1 = a

def rightEdges (b : B) : Finset (CrossingEdge H) :=
  Finset.univ.filter fun e => e.val.2 = b

omit [DecidableEq A] in
private theorem rightEdges_card (hright : ∀ b b' : B, ¬ H.Adj (.inr b) (.inr b')) (b : B) :
    (rightEdges H b).card = H.degree (.inr b) := by
  let f (e : rightEdges H b) : H.neighborSet (.inr b) :=
    ⟨.inl e.val.val.1, by
      have h := e.val.property.symm
      rw [(Finset.mem_filter.mp e.property).2] at h
      exact h⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e e' h
      have h₁ := Sum.inl.inj (congrArg Subtype.val h)
      have h₂ := (Finset.mem_filter.mp e.property).2.trans
        (Finset.mem_filter.mp e'.property).2.symm
      exact Subtype.ext (Subtype.ext (Prod.ext h₁ h₂))
    · rintro ⟨a | b', h⟩
      · let e : CrossingEdge H := ⟨(a, b), h.symm⟩
        exact ⟨⟨e, by simp [rightEdges, e]⟩, rfl⟩
      · exact (hright b b' h).elim
  rw [← Fintype.card_coe, ← H.card_neighborSet_eq_degree]
  exact Fintype.card_congr (Equiv.ofBijective f hf)

/-- A strict candidate budget gives a repaired projection with explicit
order bounds from both the carrier and the midpoint sides. -/
theorem bounded_graph_of_crossing_candidate_budget
    (special : A) (candidates : B → Finset (CrossingEdge H))
    (excluded : Finset (CrossingEdge H))
    (hside : ∀ b, ∀ e ∈ candidates b, e.val.2 = b)
    (hcover : ∀ e, e ∈ candidates e.val.2 ∨ e ∈ excluded)
    (hsize : ∀ b, (candidates b).card ≤ 3)
    (hbudget : 2 * (Fintype.card A - 1) + Fintype.card B + excluded.card <
      Fintype.card (CrossingEdge H))
    (hH : ¬ HasPowerCycle H) :
    ∃ (W : Type u) (_ : Fintype W) (J : SimpleGraph W), Nonempty W ∧
      (¬ HasPowerCycle J) ∧ (∀ w, 3 ≤ Nat.card (J.neighborSet w)) ∧
      Nat.card W ≤ 2 * Nat.card A - 1 ∧ 3 * Nat.card W ≤ 4 * Nat.card B + 1 := by
  classical
  let Ordinary := {a : A // a ≠ special}
  letI : Fintype Ordinary := inferInstanceAs (Fintype {a : A // ¬ a = special})
  have hcardOrd : Fintype.card Ordinary = Fintype.card A - 1 := by
    simpa only [Fintype.card_subtype_eq] using
      (Fintype.card_subtype_compl (fun a : A => a = special))
  obtain ⟨x, hx, hA, hB, hex⟩ :=
    exists_admissible_edge_selection (fun a : Ordinary => leftEdges H a.val)
      candidates excluded hsize (by simpa only [hcardOrd] using hbudget)
  let chosen (b : B) := (candidates b).filter fun e => x e = 1
  let Used := {b : B // (chosen b).card = 2}
  letI : Fintype Used := Fintype.ofFinite _
  have hchosen (e : CrossingEdge H) (h : x e = 1) : e ∈ chosen e.val.2 := by
    rcases hcover e with hc | he
    · exact Finset.mem_filter.mpr ⟨hc, h⟩
    · exact ((by decide : (1 : ZMod 2) ≠ 0) (h.symm.trans (hex e he))).elim
  have hactive (e : CrossingEdge H) (h : x e = 1) : (chosen e.val.2).card = 2 := by
    rcases hB e.val.2 with h0 | h2
    · have hp := Finset.card_pos.mpr ⟨e, hchosen e h⟩
      change (chosen e.val.2).card = 0 at h0
      omega
    · exact h2
  have hev : ∃ e : CrossingEdge H, x e = 1 := by
    by_contra! h
    apply hx
    funext e
    exact ((by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (x e)).resolve_right (h e)
  have hu : Nonempty Used := by
    obtain ⟨e, he⟩ := hev
    exact ⟨⟨e.val.2, hactive e he⟩⟩
  letI : Nonempty Used := hu
  let R (a : A) (b : Used) := ∃ e : CrossingEdge H, e.val = (a, b.val) ∧ x e = 1
  let K : SimpleGraph (A ⊕ Used) :=
    { Adj := fun v w => match v, w with
        | .inl a, .inr b | .inr b, .inl a => R a b
        | _, _ => False
      symm := by rintro (a | b) (a' | b') h <;> exact h
      loopless := by rintro (a | b) h <;> exact h }
  have hrel {a : A} {b : Used} (h : R a b) : H.Adj (.inl a) (.inr b.val) := by
    obtain ⟨e, he, _⟩ := h
    have hp := e.property
    rw [he] at hp
    exact hp
  let mapToH : K →g H :=
    { toFun := Sum.map id Subtype.val
      map_rel' := by
        rintro (a | b) (a' | b') h
        · exact h.elim
        · exact hrel h
        · exact (hrel h).symm
        · exact h.elim }
  have hmap : Function.Injective mapToH :=
    Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
  have hK : ¬ HasPowerCycle K := by
    rintro ⟨k, hk, u, p, hp, hl⟩
    exact hH ⟨k, hk, mapToH u, p.map mapToH, hp.map hmap, by simpa using hl⟩
  have hrCard (b : Used) : Nat.card (K.neighborSet (.inr b)) = 2 := by
    let f (p : chosen b.val) : K.neighborSet (.inr b) := by
      have hp := Finset.mem_filter.mp p.property
      exact ⟨.inl p.val.val.1, p.val, Prod.ext rfl (hside b.val _ hp.1), hp.2⟩
    have hf : Function.Bijective f := by
      constructor
      · intro p q h
        have ha := Sum.inl.inj (congrArg Subtype.val h)
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext ha ((hside _ _ (Finset.mem_filter.mp p.property).1).trans
          (hside _ _ (Finset.mem_filter.mp q.property).1).symm)
      · rintro ⟨a | b', h⟩
        · obtain ⟨e, he, hx'⟩ := h
          have hb : e.val.2 = b.val := congrArg Prod.snd he
          have hm : e ∈ chosen b.val := hb ▸ hchosen e hx'
          exact ⟨⟨e, hm⟩, Subtype.ext (congrArg Sum.inl (congrArg Prod.fst he))⟩
        · exact h.elim
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]
    exact b.property
  have hlCard (a : A) : Nat.card (K.neighborSet (.inl a)) =
      ((leftEdges H a).filter fun e => x e = 1).card := by
    let S := (leftEdges H a).filter fun e => x e = 1
    let f (p : S) : K.neighborSet (.inl a) := by
      have hp := Finset.mem_filter.mp p.property
      have ha : p.val.val.1 = a := (Finset.mem_filter.mp hp.1).2
      exact ⟨.inr ⟨p.val.val.2, hactive p.val hp.2⟩, p.val, Prod.ext ha rfl, hp.2⟩
    have hf : Function.Bijective f := by
      constructor
      · intro p q h
        have hb : p.val.val.2 = q.val.val.2 :=
          congrArg (fun b : Used => b.val) (Sum.inr.inj (congrArg Subtype.val h))
        have hp : p.val.val.1 = a := (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2
        have hq : q.val.val.1 = a := (Finset.mem_filter.mp (Finset.mem_filter.mp q.property).1).2
        exact Subtype.ext (Subtype.ext (Prod.ext (hp.trans hq.symm) hb))
      · rintro ⟨a' | b, h⟩
        · exact h.elim
        · obtain ⟨e, he, hx'⟩ := h
          have hm : e ∈ S := by simp [S, leftEdges, he, hx']
          refine ⟨⟨e, hm⟩, Subtype.ext ?_⟩
          exact congrArg Sum.inr (Subtype.ext (congrArg Prod.snd he))
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]
  apply bounded_graph_from_selected_bipartite K special (fun _ _ h => h) (fun _ _ h => h)
    hrCard (fun a ha => by simpa only [hlCard] using hA ⟨a, ha⟩) hK
  exact Nat.card_le_card_of_injective (fun b : Used => b.val) Subtype.val_injective

/-- The edge-selection proof of §6.8 with the carrier chosen on the smaller side. -/
theorem smaller_graph_of_crossing_candidate_budget
    (special : A) (candidates : B → Finset (CrossingEdge H))
    (excluded : Finset (CrossingEdge H))
    (hside : ∀ b, ∀ e ∈ candidates b, e.val.2 = b)
    (hcover : ∀ e, e ∈ candidates e.val.2 ∨ e ∈ excluded)
    (hsize : ∀ b, (candidates b).card ≤ 3)
    (hbudget : 2 * (Fintype.card A - 1) + Fintype.card B + excluded.card <
      Fintype.card (CrossingEdge H))
    (horder : Nat.card A ≤ Nat.card B) (hH : ¬ HasPowerCycle H) :
    ∃ (W : Type u) (_ : Fintype W) (J : SimpleGraph W), Nonempty W ∧
      (¬ HasPowerCycle J) ∧ (∀ w, 3 ≤ Nat.card (J.neighborSet w)) ∧
      Nat.card W < Nat.card A + Nat.card B := by
  obtain ⟨W, inst, J, hW, hJ, hm, hs, _⟩ :=
    bounded_graph_of_crossing_candidate_budget H special candidates excluded
      hside hcover hsize hbudget hH
  have hA : 0 < Nat.card A := Nat.card_pos_iff.mpr ⟨⟨special⟩, inferInstance⟩
  exact ⟨W, inst, J, hW, hJ, hm, by omega⟩

/-- Degree counts can certify the candidate budget without specifying the chosen edges. -/
theorem bounded_graph_of_bipartite_min_degree_two
    (special : A) (hright : ∀ b b' : B, ¬ H.Adj (.inr b) (.inr b'))
    (hmin : ∀ b : B, 2 ≤ H.degree (.inr b))
    (hstrict : 2 * (Fintype.card A - 1) +
      (Finset.univ.filter (fun b : B => H.degree (.inr b) = 2)).card < 2 * Fintype.card B)
    (hH : ¬ HasPowerCycle H) :
    ∃ (W : Type u) (_ : Fintype W) (J : SimpleGraph W), Nonempty W ∧
      (¬ HasPowerCycle J) ∧ (∀ w, 3 ≤ Nat.card (J.neighborSet w)) ∧
      Nat.card W ≤ 2 * Nat.card A - 1 ∧ 3 * Nat.card W ≤ 4 * Nat.card B + 1 := by
  classical
  have hcand (b : B) : ∃ s ⊆ rightEdges H b, s.card = min 3 (H.degree (.inr b)) :=
    Finset.exists_subset_card_eq (by rw [rightEdges_card H hright]; exact min_le_right ..)
  choose candidates hsub hc using hcand
  have hside (b : B) (e : CrossingEdge H) (he : e ∈ candidates b) : e.val.2 = b :=
    (Finset.mem_filter.mp (hsub b he)).2
  let allCandidates := Finset.univ.biUnion candidates
  let excluded := Finset.univ \ allCandidates
  have hcover (e : CrossingEdge H) : e ∈ candidates e.val.2 ∨ e ∈ excluded := by
    by_cases he : e ∈ allCandidates
    · obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp he
      exact Or.inl (hside b e hb ▸ hb)
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩)
  have hCardSum : excluded.card + allCandidates.card = Fintype.card (CrossingEdge H) := by
    simpa only [excluded, Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ allCandidates)
  let r := (Finset.univ.filter (fun b : B => H.degree (.inr b) = 2)).card
  have hDisjoint : (Finset.univ : Finset B).toSet.PairwiseDisjoint candidates := by
    intro b _ b' _ hne
    exact Finset.disjoint_left.mpr (fun e he he' => hne ((hside b e he).symm.trans (hside b' e he')))
  have hCardCandidates : allCandidates.card + r = 3 * Fintype.card B := by
    change ((Finset.univ : Finset B).biUnion candidates).card +
      (Finset.univ.filter (fun b : B => H.degree (.inr b) = 2)).card = _
    rw [Finset.card_biUnion hDisjoint, Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : B, 3 := by
        apply Finset.sum_congr rfl
        intro b _
        rw [hc b]
        have h := hmin b
        split_ifs with he
        · simp [he]
        · rw [min_eq_left (by omega)]
      _ = _ := by simp [Nat.mul_comm]
  change 2 * (Fintype.card A - 1) + r < 2 * Fintype.card B at hstrict
  exact bounded_graph_of_crossing_candidate_budget H special candidates excluded hside hcover
    (fun b => hc b ▸ min_le_left ..) (by omega) hH

/-- Section 6.8 on the graph remaining after peeling and choosing the smaller side. -/
theorem smaller_graph_of_bipartite_min_degree_two
    (special : A) (hright : ∀ b b' : B, ¬ H.Adj (.inr b) (.inr b'))
    (hmin : ∀ b : B, 2 ≤ H.degree (.inr b))
    (horder : Fintype.card A ≤ Fintype.card B)
    (hdeficit : (Finset.univ.filter (fun b : B => H.degree (.inr b) = 2)).card ≤ 3)
    (htie : Fintype.card A = Fintype.card B →
      (Finset.univ.filter (fun b : B => H.degree (.inr b) = 2)).card ≤ 1)
    (hH : ¬ HasPowerCycle H) :
    ∃ (W : Type u) (_ : Fintype W) (J : SimpleGraph W), Nonempty W ∧
      (¬ HasPowerCycle J) ∧ (∀ w, 3 ≤ Nat.card (J.neighborSet w)) ∧
      Nat.card W < Nat.card A + Nat.card B := by
  have ha : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨special⟩
  have hn : 2 * (Fintype.card A - 1) +
      (Finset.univ.filter (fun b : B => H.degree (.inr b) = 2)).card < 2 * Fintype.card B := by
    by_cases h : Fintype.card A = Fintype.card B
    · have := htie h
      omega
    · omega
  obtain ⟨W, inst, J, hW, hJ, hm, hs, _⟩ :=
    bounded_graph_of_bipartite_min_degree_two H special hright hmin hn hH
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at horder
  rw [← Nat.card_eq_fintype_card] at ha
  exact ⟨W, inst, J, hW, hJ, hm, by omega⟩

/-- The core case of §6.8 with either orientation of the bipartition.
With at most three degree-two vertices, when the sides tie in size one
of them contains at most one such vertex. -/
theorem smaller_graph_of_bipartite_core [Nonempty A] [Nonempty B]
    (hleft : ∀ a a' : A, ¬ H.Adj (.inl a) (.inl a'))
    (hright : ∀ b b' : B, ¬ H.Adj (.inr b) (.inr b'))
    (hmin : ∀ v, 2 ≤ H.degree v)
    (hdeficit : (Finset.univ.filter (fun a : A => H.degree (.inl a) = 2)).card +
      (Finset.univ.filter (fun b : B => H.degree (.inr b) = 2)).card ≤ 3)
    (hH : ¬ HasPowerCycle H) :
    ∃ (W : Type u) (_ : Fintype W) (J : SimpleGraph W), Nonempty W ∧
      (¬ HasPowerCycle J) ∧ (∀ w, 3 ≤ Nat.card (J.neighborSet w)) ∧
      Nat.card W < Nat.card A + Nat.card B := by
  classical
  let ra := (Finset.univ.filter (fun a : A => H.degree (.inl a) = 2)).card
  let rb := (Finset.univ.filter (fun b : B => H.degree (.inr b) = 2)).card
  change ra + rb ≤ 3 at hdeficit
  by_cases hz : Fintype.card A ≤ Fintype.card B ∧
      (Fintype.card A = Fintype.card B → rb ≤ 1)
  · exact smaller_graph_of_bipartite_min_degree_two H (Classical.choice inferInstance)
      hright (fun b => hmin (.inr b)) hz.1 (show rb ≤ 3 by omega) hz.2 hH
  let σ : B ⊕ A ≃ A ⊕ B := Equiv.sumComm B A
  let K := H.comap σ.toEmbedding
  let f : K ≃g H := SimpleGraph.Iso.comap σ H
  have hdeg (v : B ⊕ A) : K.degree v = H.degree (σ v) := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_congr (f.mapNeighborSet v)
  have hswap : Fintype.card B ≤ Fintype.card A := by
    by_contra! h
    exact hz ⟨h.le, fun he => (h.ne he).elim⟩
  have htie : Fintype.card B = Fintype.card A → ra ≤ 1 := by
    intro he
    by_contra! ha
    exact hz ⟨he.symm.le, fun _ => by omega⟩
  have hK : ¬ HasPowerCycle K := by
    rintro ⟨k, hk, v, p, hp, hl⟩
    exact hH ⟨k, hk, f v, p.map f.toHom, hp.map f.injective, by simpa using hl⟩
  have hrightK (a a' : A) : ¬ K.Adj (.inr a) (.inr a') := hleft a a'
  have hminK (a : A) : 2 ≤ K.degree (.inr a) := by
    rw [hdeg]
    exact hmin (.inl a)
  have hcount : (Finset.univ.filter (fun a : A => K.degree (.inr a) = 2)).card = ra := by
    simp only [ra, hdeg]; rfl
  obtain ⟨W, inst, J, hW, hJ, hm, hsize⟩ := smaller_graph_of_bipartite_min_degree_two K
    (Classical.choice inferInstance) hrightK hminK hswap
    (by rw [hcount]; omega) (fun he => by rw [hcount]; exact htie he) hK
  exact ⟨W, inst, J, hW, hJ, hm, by simpa only [Nat.add_comm] using hsize⟩

end Erdos64.ShortCycleReductions
