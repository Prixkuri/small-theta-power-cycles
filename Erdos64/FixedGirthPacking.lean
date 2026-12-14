import Erdos64.FixedOrdinaryGirth

namespace Erdos64.FixedOrdinaryGirth
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

/-- A short simple cycle is recorded by its distinct vertices. Removing the
repeated endpoint leaves exactly as many vertices as edges. -/
def ShortSupport (G : SimpleGraph V) (L : ℕ) (s : Finset V) : Prop :=
  ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length ≤ L ∧ p.support.tail.toFinset = s

private theorem support_size {G : SimpleGraph V} {L : ℕ} {s : Finset V} (hs : ShortSupport G L s) :
    s.Nonempty ∧ s.card ≤ L := by
  obtain ⟨v,p,cycle,short,rfl⟩ := hs
  have card : p.support.tail.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup cycle.support_nodup,List.length_tail,Walk.length_support]
    omega
  exact ⟨Finset.card_pos.mp (card ▸ Nat.zero_lt_of_lt cycle.three_le_length),card ▸ short⟩

/-- A maximal disjoint family yields a transversal by taking its union. -/
theorem pack_sets_of_transversal_bound (eligible : Finset V → Prop) (L k : ℕ)
    (sizes : ∀ {s}, eligible s → s.Nonempty ∧ s.card ≤ L)
    (bound : ∀ X : Finset V, (∀ s, eligible s → ∃ v ∈ s, v ∈ X) → k < X.card) :
    ∃ P : Finset (Finset V), (∀ s ∈ P, eligible s) ∧
      (∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t) ∧ k < L * P.card := by
  classical
  let ok (P : Finset (Finset V)) := (∀ s ∈ P, eligible s) ∧
      (∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t)
  let options := Finset.univ.filter ok
  have empty : ∅ ∈ options := by simp [options,ok]
  obtain ⟨P,hP,largest⟩ := options.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨good,dis⟩ := (show ok P from (Finset.mem_filter.mp hP).2)
  let X := P.biUnion id
  have hit (s : Finset V) (hs : eligible s) : ∃ v ∈ s, v ∈ X := by
    by_contra! miss
    have apart (t : Finset V) (ht : t ∈ P) : Disjoint s t := Finset.disjoint_left.mpr
      (fun v hx hy => miss v hx (Finset.mem_biUnion.mpr ⟨t,ht,hy⟩))
    have fresh : s ∉ P := by
      intro mem
      obtain ⟨v,hv⟩ := (sizes hs).1
      exact Finset.disjoint_left.mp (apart s mem) hv hv
    have add : insert s P ∈ options := by
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      constructor
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact hs
        · exact good t ht
      · intro a ha b hb ne
        by_cases ea : a = s
        · subst a
          exact apart b ((Finset.mem_insert.mp hb).resolve_left ne.symm)
        by_cases eb : b = s
        · subst b
          exact (apart a ((Finset.mem_insert.mp ha).resolve_left ea)).symm
        exact dis a ((Finset.mem_insert.mp ha).resolve_left ea) b ((Finset.mem_insert.mp hb).resolve_left eb) ne
    have h := largest _ add
    simp [fresh] at h
  have size : X.card ≤ L * P.card := calc
    _ ≤ ∑ s ∈ P, s.card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ P, L := Finset.sum_le_sum (fun s hs => (sizes (good s hs)).2)
    _ = _ := by simp [mul_comm]
  exact ⟨P,good,dis,(bound X hit).trans_le size⟩

/-- The maximal packing argument of Section 4.5, with integer bounds so
that the same family can subsequently be counted against an odd-cycle transversal. -/
theorem pack_short_cycles_of_transversal_bound (G : SimpleGraph V) (L k : ℕ)
    (bound : ∀ X : Finset V, (∀ s, ShortSupport G L s → ∃ v ∈ s, v ∈ X) → k < X.card) :
    ∃ P : Finset (Finset V), (∀ s ∈ P, ShortSupport G L s) ∧
      (∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t) ∧ k < L * P.card := by
  exact pack_sets_of_transversal_bound _ L k (fun h => support_size h) bound

/-- An odd-cycle transversal pays a distinct vertex for each odd cycle in
this very packing. In particular one transversal vertex permits at most one. -/
theorem odd_members_le_transversal (G : SimpleGraph V) (L : ℕ) (P : Finset (Finset V))
    (good : ∀ s ∈ P, ShortSupport G L s)
    (dis : ∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t) (X : Finset V)
    (oddHit : ∀ v (p : G.Walk v v), p.IsCycle → Odd p.length → ∃ x ∈ p.support, x ∈ X) :
    (P.filter fun s => Odd s.card).card ≤ X.card := by
  classical
  let Q := P.filter fun s => Odd s.card
  have pick (s : ↥Q) : ∃ x : ↥X, x.val ∈ s.val := by
    obtain ⟨mem,odd⟩ := Finset.mem_filter.mp s.property
    obtain ⟨v,p,hp,_,eq⟩ := good s.val mem
    have sz : s.val.card = p.length := by
      rw [← eq,List.toFinset_card_of_nodup hp.support_nodup,List.length_tail,Walk.length_support]
      omega
    obtain ⟨x,hx,hX⟩ := oddHit v p hp (sz ▸ odd)
    rw [p.support_eq_cons,List.mem_cons] at hx
    refine ⟨⟨x,hX⟩,?_⟩
    rw [← eq,List.mem_toFinset]
    exact hx.elim (fun e => e ▸ p.end_mem_tail_support hp.not_nil) id
  choose hit inside using pick
  apply Finset.card_le_card_of_injective (f := hit)
  intro s t eq
  apply Subtype.ext
  by_contra ne
  have apart := dis s.val (Finset.mem_filter.mp s.property).1 t.val (Finset.mem_filter.mp t.property).1 ne
  exact Finset.disjoint_left.mp apart (inside s) (eq ▸ inside t)

end Erdos64.FixedOrdinaryGirth
