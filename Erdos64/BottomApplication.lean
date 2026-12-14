import Erdos64.CyclePackingCore
import Erdos64.BottomDegrees

namespace Erdos64.HighEvenGirth
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

set_option maxHeartbeats 800000 in
set_option exponentiation.threshold 512 in
/-- The contracted simple graph uses the same heavy edge set to lift every
cycle and to select and remove one edge of each short cycle. Only the
classification of short bottom cycles enters this step. -/
theorem powerCycle_of_short_bottom_data [Nonempty V] (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3)
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hn : 2^(2^(400:ℕ)) ≤ Fintype.card V)
    (short : let L := ⌈200000*Real.logb 2 (Real.logb 2 (15*(Fintype.card V:ℝ)))⌉₊
      ∀ (x : contractedVertices G) (p : (simpleBottom G).Walk x x), p.IsCycle → p.length ≤ 2*L →
        ¬ Even p.length ∧ 5 ≤ p.length ∧
        (∀ e ∈ p.edges, bottomWeight hf (e.map Subtype.val) = 1) ∧
        ∃ e ∈ p.edges, ∀ a ∈ e, Nat.card ((simpleBottom G).neighborSet a) = 3) :
    HasPowerCycle G := by
  classical
  let F := simpleBottom G
  obtain ⟨hF,hsize,hsize'⟩ := simpleBottom_bounds hf hlo hmin
  let v := Classical.choice (inferInstance : Nonempty V)
  letI : Nonempty (contractedVertices G) :=
    ⟨⟨contractedOwner G v, Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩⟩
  have hmind (x : contractedVertices G) : 3 ≤ F.degree x := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hF x
  apply powerCycle_of_classified_bottom F (fun e => bottomWeight hf (e.map Subtype.val))
    (fun e => bottomWeight_spec hf _) hmind hn
  · simpa only [edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card] using hsize
  · simpa only [edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card] using hsize'
  · exact fun _ p hp => simpleBottom_lifts_cycle hf hlo p hp
  · exact short

set_option exponentiation.threshold 512 in
/-- When the only short bottom cycles have anchor vertices throughout, all
the required light-edge, parity and trivalent-endpoint facts follow. -/
theorem powerCycle_of_short_bottom_anchors [Nonempty V] (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3)
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hn : 2^(2^(400:ℕ)) ≤ Fintype.card V)
    (L : ℕ) (hL : L = ⌈200000*Real.logb 2 (Real.logb 2 (15*(Fintype.card V:ℝ)))⌉₊)
    (hno : ∀ t ≤ 4*L+4, Even t → ¬ HasCycleLength G t)
    (anchors : ∀ (x : contractedVertices G) (p : (simpleBottom G).Walk x x), p.IsCycle →
      p.length ≤ 2*L → ∀ a ∈ p.support, ∃ u : V, a.val = .inr u) :
    HasPowerCycle G := by
  apply powerCycle_of_short_bottom_data hf hlo hmin hn
  dsimp only
  intro x p hp hlen
  rw [← hL] at hlen
  have ha := anchors x p hp hlen
  have hnot : ¬ Even p.length := fun h =>
    hno p.length (by clear hn; omega) h (all_anchor_cycle_lifts hf hlo p hp ha)
  have h₃ := hp.three_le_length
  have h₃' := anchor_walk_ne_three p ha
  have h₄ : p.length ≠ 4 := fun h => hnot (h ▸ (by decide : Even 4))
  exact ⟨hnot, by clear hn; omega, anchor_walk_edge_weight hf p ha,
    odd_anchor_cycle_select_edge hf hlo p hnot ha⟩

end Erdos64.HighEvenGirth
