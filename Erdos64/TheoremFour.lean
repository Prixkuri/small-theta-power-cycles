import Erdos64.BottomApplication
import Erdos64.ShortBottom

namespace Erdos64.HighEvenGirth

open SimpleGraph

set_option exponentiation.threshold 512 in
/-- Theorem 4, with the explicit constants of the written proof. -/
theorem theorem_four : ExplicitStatement := by
  intro n hn G _ hmin hno
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,(Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le hn⟩⟩
  let L := ⌈200000*Real.logb 2 (Real.logb 2 (15*(n:ℝ)))⌉₊
  obtain ⟨hL,hmax⟩ := explicit_cutoff_bound hn
  change 5 ≤ L at hL
  change 4*(L:ℝ)+4 ≤ _ at hmax
  have cd (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (v : Fin n) :
      Nat.card (H.neighborSet v) = H.degree v :=
    Nat.card_eq_fintype_card.trans (H.card_neighborSet_eq_degree v)
  obtain ⟨H,hHG,hHd,hHe⟩ := exists_spanning_subgraph_with_degree_three_endpoint (G:=G)
    (fun v => cd G v ▸ hmin v)
  have hdegree (v) : 3 ≤ H.degree v := cd H v ▸ hHd v
  have hlo ⦃x y⦄ (h : H.Adj x y) : H.degree x = 3 ∨ H.degree y = 3 := by
    simpa only [cd] using hHe h
  have hcut (t : ℕ) (ht : t ≤ 4*L+4) (he : Even t) : ¬ HasCycleLength H t := by
    apply (hno.of_le hHG) t he
    have hh : (t:ℝ) ≤ 4*(L:ℝ)+4 := by exact_mod_cast ht
    exact hh.trans hmax
  have hf : ¬ HasCycleLength H 4 := hcut 4 (Nat.le_add_left 4 (4*L)) (by decide)
  have hpow := powerCycle_of_short_bottom_anchors hf hlo hdegree
    (by simpa only [Fintype.card_fin] using hn) L (by simp only [L,Fintype.card_fin])
    hcut (fun _ p hp ht => short_bottom_all_anchors hf hlo hcut p hp ht)
  obtain ⟨k,hk,x,p,hp,hpLen⟩ := hpow
  exact ⟨k,hk,x,p.mapLe hHG,hp.mapLe hHG, by simpa using hpLen⟩

theorem theorem_four_asymptotic : Statement := statement_of_explicit theorem_four

end Erdos64.HighEvenGirth
