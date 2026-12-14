import Erdos64.ReducedCore
import Erdos64.SplitDegreeCounts
import Erdos64.SubdivisionCycles

namespace Erdos64.HighEvenGirth

open SimpleGraph SpectralGrowth

private theorem weighted_sizes {n m w r b e N a d : ℕ}
    (hlo : n ≤ 2*m) (hhi : m ≤ 3*n) (hw : m ≤ 8*w) (hr : 5*r ≤ w) (hw' : w ≤ m)
    (he : e+w+r = 2*m) (hb : b+w = m+2*r)
    (hN : N = 2*e+b) (ha : a+2*b = 2*e)
    (hd : 100*(w-5*r) < m → 12*r ≤ d) :
    2*n ≤ 5*N ∧ N ≤ 15*n ∧
      (40002*N ≤ 99999*a ∨ (2*N ≤ 5*a ∧ 3*a ≤ 25*d)) := by
  by_cases hcrit : 100*(w-5*r) < m
  · have := hd hcrit
    exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
  · exact ⟨by omega, by omega, Or.inl (by omega)⟩

variable {V X : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph X}

set_option exponentiation.threshold 512 in
/-- The two weighted branches. B is the retained bottom graph and H its
marked edges. In the critical branch K lists retained unmarked edges whose
ends still have degree at least three. -/
theorem powerCycle_of_weighted_base (B H : SimpleGraph V) [DecidableRel B.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ B) (hmin : ∀ v, 2 ≤ B.degree v)
    {n m w r : ℕ} (hn : 2^(2^(400:ℕ)) ≤ n) (hlo : n ≤ 2*m) (hhi : m ≤ 3*n)
    (hw : m ≤ 8*w) (hr : 5*r ≤ w) (he : B.edgeFinset.card+r = m)
    (hH : H.edgeFinset.card+w = m)
    (hb : (Finset.univ.filter (fun v => B.degree v = 2)).card = 2*r)
    (hgood : 100*(w-5*r) < m → ∃ K : SimpleGraph V, K ≤ B ∧
      (∀ ⦃x y⦄, K.Adj x y → ¬ H.Adj x y) ∧
      (∀ d : K.Dart, 3 ≤ B.degree d.fst) ∧ 2*r ≤ Nat.card K.edgeSet)
    (hg : ⌈200000*Real.logb 2 (Real.logb 2 (15*(n:ℝ)))⌉₊ ≤ (subdivision B H).girth)
    (lift : ∀ (x : V) (q : B.Walk x x), q.IsCycle → HasCycleLength G (subdivisionWeight H q)) :
    HasPowerCycle G := by
  classical
  let Q := subdivision B H
  let Z := splitGraph Q
  let e := B.edgeFinset.card + H.edgeFinset.card
  let b := (Finset.univ.filter (fun v => B.degree v = 2)).card + H.edgeFinset.card
  let N := Fintype.card (SplitVertex Q)
  let a := (trivalent Z).card
  have hQ (v) : 2 ≤ Q.degree v := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    rcases v with x|f
    · rw [subdivision_old_degree B H hHG, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
      exact hmin x
    · rw [subdivision_new_degree B H]
  have hd (v : SplitVertex Q) : Z.degree v = 2 ∨ Z.degree v = 3 := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, split_neighbor_card]
    have := hQ v.1
    clear hn
    omega
  obtain ⟨hsz,htr⟩ := subdivision_split_counts H hHG hmin
  change N = 2*e+b at hsz
  change a+2*b = 2*e at htr
  have hdirs (hcrit : 100*(w-5*r) < m) : 12*r ≤ (directDarts Z).card := by
    obtain ⟨K,hKB,hKH,hKdeg,hcard⟩ := hgood hcrit
    let φ : K →g Q := ⟨Sum.inl, fun h => ⟨hKB h,hKH h⟩⟩
    have h := directDarts_ge_six_of_embedding φ Sum.inl_injective (fun d => by
      rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
      change 3 ≤ Nat.card ((subdivision B H).neighborSet (.inl d.fst))
      rw [subdivision_old_degree B H hHG, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
      exact hKdeg d)
    change 6 * K.edgeFinset.card ≤ (directDarts Z).card at h
    have hcard' : 2*r ≤ K.edgeFinset.card := by
      simpa only [edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card] using hcard
    clear hn
    omega
  obtain ⟨hNl,hNu,hcase⟩ := weighted_sizes hlo hhi hw hr (by clear hn; omega)
    (by dsimp [e]; clear hn; omega) (by dsimp [b]; clear hn; omega) hsz htr hdirs
  have hNl' : 2*(n:ℝ)/5 ≤ N := by
    apply (div_le_iff₀ (by norm_num)).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm 5] using hNl : 2*n ≤ N*5)
  apply powerCycle_of_reduced_core (splitProjection Q) splitProjection_injOn hd hcase hn hNl' hNu hg
    (scale:=1) (Or.inl rfl)
  rintro t ⟨v,p,hp,rfl⟩
  obtain ⟨x,q,hq,hwq⟩ := subdivision_cycle_compress H hHG p hp
  simpa only [one_mul, ← hwq] using lift x q hq

end Erdos64.HighEvenGirth
