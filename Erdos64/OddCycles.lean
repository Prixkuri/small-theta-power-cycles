import Erdos64.BipartiteProjection
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace Erdos64.ShortCycleReductions

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem exists_repeated_tail_vertex {v : V} (p : G.Walk v v)
    (hp : ¬ p.support.tail.Nodup) :
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ j ≤ p.length ∧ p.getVert i = p.getVert j := by
  rw [List.nodup_iff_injective_getElem] at hp
  simp only [Function.Injective, not_forall] at hp
  obtain ⟨i, j, he, hne⟩ := hp
  have hl : p.support.tail.length = p.length := by simp [p.length_support]
  have hp' (k : Fin p.support.tail.length) :
      p.getVert (k.val + 1) = p.support.tail[k.val] := by
    have hk : k.val < p.length := k.isLt.trans_le hl.le
    rw [p.getVert_eq_support_getElem (by omega), List.getElem_tail]
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hi : i.val < p.length := i.isLt.trans_le hl.le
  have hj : j.val < p.length := j.isLt.trans_le hl.le
  rcases lt_or_gt_of_ne hne' with h | h
  · exact ⟨i.val + 1, j.val + 1, by omega, by omega, by omega,
      (hp' i).trans (he.trans (hp' j).symm)⟩
  · exact ⟨j.val + 1, i.val + 1, by omega, by omega, by omega,
      (hp' j).trans (he.symm.trans (hp' i).symm)⟩

/-- The vertices of an odd closed walk induce a graph containing an induced odd cycle. -/
theorem induced_odd_cycle_of_odd_closed_walk {v : V} (p : G.Walk v v) (hp : Odd p.length) :
    ∃ (w : V) (C : G.Walk w w), C.IsCycle ∧ Odd C.length ∧ C.support ⊆ p.support ∧
      ∀ x y, x ∈ C.support → y ∈ C.support → G.Adj x y → s(x, y) ∈ C.edges := by
  classical
  let Candidate (n : ℕ) := ∃ (w : V) (C : G.Walk w w),
    C.length = n ∧ Odd C.length ∧ C.support ⊆ p.support
  have hex : ∃ n, Candidate n := ⟨p.length, v, p, rfl, hp, List.Subset.refl _⟩
  obtain ⟨w, C, len, odd, inside⟩ := Nat.find_spec hex
  have minimal {x : V} (Q : G.Walk x x) (ho : Odd Q.length) (sub : Q.support ⊆ C.support) :
      C.length ≤ Q.length :=
    len.trans_le (Nat.find_min' hex ⟨x, Q, rfl, ho, sub.trans inside⟩)
  have takeSub {x y : V} (Q : G.Walk x y) (n : ℕ) : (Q.take n).support ⊆ Q.support := by
    rw [Walk.take_support_eq_support_take_succ]
    exact List.take_subset _ _
  have dropSub {x y : V} (Q : G.Walk x y) (n : ℕ) : (Q.drop n).support ⊆ Q.support := by
    rw [Walk.drop_support_eq_support_drop_min]
    exact List.drop_subset _ _
  have nodup : C.support.tail.Nodup := by
    by_contra hn
    obtain ⟨i, j, hi, hij, hj, he⟩ := exists_repeated_tail_vertex C hn
    have hend : (C.drop i).getVert (j - i) = C.getVert i := by
      rw [Walk.drop_getVert, show i + (j - i) = j by omega, ← he]
    let a := ((C.drop i).take (j - i)).copy rfl hend
    let b := (C.take i).append ((C.drop j).copy he.symm rfl)
    have ha : a.length = j - i := by simp [a, min_eq_left (by omega : j - i ≤ C.length - i)]
    have hb : b.length = i + (C.length - j) := by simp [b, min_eq_left (by omega : i ≤ C.length)]
    have sa : a.support ⊆ C.support := by
      simp only [a, Walk.support_copy]
      exact (takeSub _ _).trans (dropSub _ _)
    have sb : b.support ⊆ C.support := by
      intro z hz
      simp only [b, Walk.mem_support_append_iff, Walk.support_copy] at hz
      exact hz.elim (fun h ↦ takeSub C i h) (fun h ↦ dropSub C j h)
    by_cases haOdd : Odd a.length
    · have h := minimal a haOdd sa
      omega
    · have hbOdd : Odd b.length := by
        rw [Nat.odd_iff] at odd haOdd ⊢
        omega
      have h := minimal b hbOdd sb
      omega
  have notOne : C.length ≠ 1 := fun h ↦ (Walk.adj_of_length_eq_one h).ne rfl
  have cycle : C.IsCycle := isCycle_of_nodup_tail C nodup (by
    have parity := Nat.odd_iff.mp odd
    omega)
  refine ⟨w, C, cycle, odd, inside, ?_⟩
  intro x y hx hy edge
  by_contra chord
  let R := C.rotate hx
  have memR (z : V) : z ∈ R.support ↔ z ∈ C.support := by
    change z ∈ ((C.dropUntil x hx).append (C.takeUntil x hx)).support ↔ _
    rw [Walk.mem_support_append_iff, or_comm, ← Walk.mem_support_append_iff, C.take_spec hx]
  have hyR := (memR y).mpr hy
  let a := R.takeUntil y hyR
  let b := R.dropUntil y hyR
  have chordR : s(x, y) ∉ R.edges := fun h ↦ chord ((C.rotate_edges hx).mem_iff.mp h)
  have edgeOne {u v : V} (Q : G.Walk u v) (h : Q.length = 1) : s(u, v) ∈ Q.edges := by
    cases Q with
    | nil => simp at h
    | cons e tail =>
      cases tail with
      | nil => simp
      | cons e' rest => simp at h
  have longA : 2 ≤ a.length := by
    have pos := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p := a) edge.ne)
    have notOne : a.length ≠ 1 :=
      fun h ↦ chordR (R.edges_takeUntil_subset hyR (edgeOne a h))
    omega
  have longB : 2 ≤ b.length := by
    have pos := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p := b) edge.ne.symm)
    have notOne : b.length ≠ 1 := fun h ↦ chordR
      (R.edges_dropUntil_subset hyR (Sym2.eq_swap ▸ edgeOne b h))
    omega
  have total : a.length + b.length = C.length := by
    have hr := (C.rotate_edges hx).perm.length_eq
    simp only [Walk.length_edges] at hr
    rw [← Walk.length_append, R.take_spec hyR]
    exact hr
  let A := a.concat edge.symm
  let B := Walk.cons edge b
  have lenA : A.length = a.length + 1 := Walk.length_concat _ _
  have lenB : B.length = b.length + 1 := rfl
  have subA : A.support ⊆ C.support := by
    intro z hz
    simp only [A, Walk.concat_eq_append, Walk.mem_support_append_iff, Walk.support_cons,
      Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | rfl | rfl
    · exact (memR z).mp (R.support_takeUntil_subset hyR h)
    · exact hy
    · exact hx
  have subB : B.support ⊆ C.support := by
    intro z hz
    simp only [B, Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h.symm ▸ hx)
      (fun h ↦ (memR z).mp (R.support_dropUntil_subset hyR h))
  by_cases hA : Odd A.length
  · have h := minimal A hA subA
    omega
  · have hB : Odd B.length := by
      rw [Nat.odd_iff] at odd hA ⊢
      omega
    have h := minimal B hB subB
    omega

/-- Every odd closed walk contains a witness to the existence of an odd simple cycle. -/
theorem odd_cycle_of_odd_closed_walk {v : V} (p : G.Walk v v) (hp : Odd p.length) :
    ∃ n, Odd n ∧ HasCycleLength G n := by
  obtain ⟨w, C, cycle, odd, _, _⟩ := induced_odd_cycle_of_odd_closed_walk p hp
  exact ⟨C.length, odd, w, C, cycle, rfl⟩

/-- A graph with no odd simple cycle admits a two-colouring. -/
theorem bipartite_of_no_odd_cycle (h : ∀ n, Odd n → ¬ HasCycleLength G n) : G.IsBipartite := by
  classical
  have heven {v : V} (p : G.Walk v v) : p.length % 2 = 0 := by
    by_contra! he
    obtain ⟨n, hn, hc⟩ := odd_cycle_of_odd_closed_walk p (Nat.odd_iff.mpr (by omega))
    exact h n hn hc
  let root (C : G.ConnectedComponent) := Classical.choose C.exists_rep
  have hroot (v : V) : G.Reachable (root (G.connectedComponentMk v)) v :=
    ConnectedComponent.exact (Classical.choose_spec (G.connectedComponentMk v).exists_rep)
  let p (v : V) : G.Walk (root (G.connectedComponentMk v)) v := Classical.choice (hroot v)
  refine ⟨Coloring.mk (fun v => ⟨(p v).length % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro v w hadj he
  have hpar : (p v).length % 2 = (p w).length % 2 := congrArg Fin.val he
  have hr : root (G.connectedComponentMk w) = root (G.connectedComponentMk v) :=
    congrArg root (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
  have hp := heven (((p v).concat hadj).append ((p w).copy hr rfl).reverse)
  simp only [Walk.length_append, Walk.length_reverse, Walk.length_copy, Walk.length_concat] at hp
  omega

/-- In a nonbipartite graph some simple cycle has odd length. -/
theorem odd_cycle_of_not_bipartite (h : ¬ G.IsBipartite) : ∃ n, Odd n ∧ HasCycleLength G n := by
  by_contra! hn
  exact h (bipartite_of_no_odd_cycle hn)

end Erdos64.ShortCycleReductions
