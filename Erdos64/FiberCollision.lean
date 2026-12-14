import Erdos64.Nonbacktracking
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace Erdos64.FiberCollision

open Erdos64.Nonbacktracking
open scoped BigOperators

variable {V W : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Start and end incidence matrices of actual oriented edges. -/
def starts : Matrix V G.Dart ℕ := Matrix.of fun x e => if e.fst = x then 1 else 0

def ends : Matrix G.Dart V ℕ := Matrix.of fun e x => if e.snd = x then 1 else 0

/-- A path with n+1 edges has n internal nonbacktracking transitions. -/
def openCount (n : ℕ) : Matrix V V ℕ := starts G * matrix G ^ n * ends G

private theorem mul_mono {α β γ : Type*} [Fintype β]
    {A A' : Matrix α β ℕ} {B B' : Matrix β γ ℕ}
    (ha : ∀ i j, A i j ≤ A' i j) (hb : ∀ i j, B i j ≤ B' i j) (i : α) (j : γ) :
    (A * B) i j ≤ (A' * B') i j := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul (ha i k) (hb k j)

omit [DecidableRel G.Adj] in
theorem matrix_le_ends_starts (d e : G.Dart) :
    (matrix G : Matrix _ _ ℕ) d e ≤ (ends G * starts G) d e := by
  classical
  by_cases h : CanFollow d e
  · have h' : d.snd = e.fst := h.1
    simp [matrix, h, Matrix.mul_apply, ends, starts, h']
  · simp [matrix, h]

/-- The fibre selector for a vertex map; no choice of a preimage is involved. -/
def sel {α : Type*} [DecidableEq W] (f : α → W) (v : W) (x : α) : ℕ :=
  if f x = v then 1 else 0

private theorem commute_starts [DecidableEq W] (f : V → W) (v : W) :
    starts G * Matrix.diagonal (sel (fun d : G.Dart => f d.fst) v) =
      Matrix.diagonal (sel f v) * starts G := by
  classical
  ext x d
  by_cases h : d.fst = x <;> simp [Matrix.mul_diagonal, Matrix.diagonal_mul, starts, sel, h]

/-- The number of seam-checked walks with the two cuts in a specified fibre
is bounded by the vertex trace after dropping the two seam checks (F9).
The two arcs have i+1 and j+1 edges. -/
theorem fibre_trace_le [DecidableEq W] (f : V → W) (v : W) (i j : ℕ) :
    let D := Matrix.diagonal (sel (fun d : G.Dart => f d.fst) v)
    let F := Matrix.diagonal (sel f v)
    Matrix.trace (D * matrix G ^ (i+1) * D * matrix G ^ (j+1)) ≤
      Matrix.trace (F * openCount G i * F * openCount G j) := by
  classical
  intro D F
  let S := starts G
  let E := ends G
  let A : Matrix G.Dart G.Dart ℕ := matrix G
  have bound (r : ℕ) (d e : G.Dart) : (A ^ (r+1)) d e ≤ (A ^ r * E * S) d e := by
    rw [pow_succ, Matrix.mul_assoc]
    exact mul_mono (fun _ _ => le_rfl) (matrix_le_ends_starts G) _ _
  have same (d e : G.Dart) : D d e ≤ D d e := le_rfl
  have htr : Matrix.trace (D * A ^ (i+1) * D * A ^ (j+1)) ≤
      Matrix.trace (D * (A ^ i * E * S) * D * (A ^ j * E * S)) := by
    apply Finset.sum_le_sum
    intro d _
    exact mul_mono (mul_mono (mul_mono same (bound i)) same) (bound j) d d
  change Matrix.trace (D * A ^ (i+1) * D * A ^ (j+1)) ≤ _
  apply htr.trans_eq
  have comm : S * D = F * S := commute_starts G f v
  change _ = Matrix.trace (F * (S * A ^ i * E) * F * (S * A ^ j * E))
  calc
    _ = Matrix.trace ((D * A ^ i * E * S * D * A ^ j * E) * S) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (S * (D * A ^ i * E * S * D * A ^ j * E)) := Matrix.trace_mul_comm _ _
    _ = _ := by
      simp only [← Matrix.mul_assoc]
      rw [comm]
      simp only [Matrix.mul_assoc]
      congr 1
      simp only [← Matrix.mul_assoc]
      rw [show F * S * A ^ i * E * S * D = F * S * A ^ i * E * (F * S) by
        rw [Matrix.mul_assoc (F * S * A ^ i * E) S D, comm]]
      simp only [Matrix.mul_assoc]

private def stop (d : G.Dart) : TransitionSeq 0 d d :=
  ⟨⟨0, by simp⟩⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem eq_of_stop {d e : G.Dart} (p : TransitionSeq 0 d e) : d = e := by
  by_contra h
  have hp := p.down.isLt
  simp [h] at hp

/-- Split after i transitions. Writing the length as j+i makes recursion on
the prefix definitional, with no casts on any individual dart. -/
def cutSeq : (i j : ℕ) → (d e : G.Dart) → TransitionSeq (j+i) d e →
    Σ x : G.Dart, TransitionSeq i d x × TransitionSeq j x e
  | 0, _, d, _, p => ⟨d, stop G d, p⟩
  | i+1, j, _, e, ⟨f, h, p⟩ =>
    let q := cutSeq i j f e p
    ⟨q.1, ⟨f, h, q.2.1⟩, q.2.2⟩

def joinSeq : (i j : ℕ) → (d x e : G.Dart) → TransitionSeq i d x →
    TransitionSeq j x e → TransitionSeq (j+i) d e
  | 0, _, _, _, _, p, q => (eq_of_stop G p).symm ▸ q
  | i+1, j, _, x, e, ⟨f, h, p⟩, q => ⟨f, h, joinSeq i j f x e p q⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem cut_join (i j : ℕ) (d x e : G.Dart)
    (p : TransitionSeq i d x) (q : TransitionSeq j x e) :
    cutSeq G i j d e (joinSeq G i j d x e p q) = ⟨x,p,q⟩ := by
  induction i generalizing d with
  | zero =>
    have h := eq_of_stop G p
    subst x
    have hz : stop G d = p := by
      apply ULift.ext
      apply Fin.ext
      have hp := p.down.isLt
      simp at hp
      change 0 = p.down.val
      omega
    simp [cutSeq, joinSeq, hz]
  | succ i ih =>
    rcases p with ⟨f, h, p⟩
    exact congrArg (fun z : Σ x : G.Dart, TransitionSeq i f x × TransitionSeq j x e =>
      (⟨z.1, ⟨f,h,z.2.1⟩, z.2.2⟩ :
        Σ x : G.Dart, TransitionSeq (i+1) d x × TransitionSeq j x e)) (ih f p)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem join_cut (i j : ℕ) (d e : G.Dart) (p : TransitionSeq (j+i) d e) :
    let q := cutSeq G i j d e p
    joinSeq G i j d q.1 e q.2.1 q.2.2 = p := by
  induction i generalizing d with
  | zero => rfl
  | succ i ih =>
    rcases p with ⟨f, h, p⟩
    exact congrArg
      (fun t : TransitionSeq (j+i) f e =>
        (⟨f,h,t⟩ : TransitionSeq ((j+i)+1) d e)) (ih f p)

/-- Genuine bijection of dart histories, retaining the cut dart. -/
def cutEquiv (i j : ℕ) (d e : G.Dart) :
    TransitionSeq (j+i) d e ≃ (Σ x : G.Dart, TransitionSeq i d x × TransitionSeq j x e) where
  toFun := cutSeq G i j d e
  invFun := fun q => joinSeq G i j d q.1 e q.2.1 q.2.2
  left_inv := join_cut G i j d e
  right_inv := by rintro ⟨x,p,q⟩; exact cut_join G i j d x e p q

/-- Sum a function of the dart at a genuine cut by conditioning on that dart. -/
theorem sum_one_cut (i j : ℕ) (d e : G.Dart) (w : G.Dart → ℕ) :
    (∑ p : TransitionSeq (j+i) d e, w (cutSeq G i j d e p).1) =
      ∑ x : G.Dart, w x * (matrix G ^ i) d x * (matrix G ^ j) x e := by
  classical
  calc
    _ = ∑ q : (Σ x : G.Dart, TransitionSeq i d x × TransitionSeq j x e), w q.1 :=
      Equiv.sum_comp (cutEquiv G i j d e) _
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro x _
      simp [pow_apply_eq_card, Fintype.card_prod, Nat.mul_assoc, Nat.mul_comm]

/-- The exact two-cut counting identity before disregarding seams. -/
theorem sum_two_cuts (a i j : ℕ) (d e : G.Dart) (w : G.Dart → G.Dart → ℕ) :
    (∑ p : TransitionSeq (j+i+a) d e,
      let q := cutSeq G a (j+i) d e p
      w q.1 (cutSeq G i j q.1 e q.2.2).1) =
      ∑ x : G.Dart, ∑ y : G.Dart,
          w x y * (matrix G ^ a) d x * (matrix G ^ i) x y * (matrix G ^ j) y e := by
  classical
  calc
    _ = ∑ q : (Σ x : G.Dart, TransitionSeq a d x × TransitionSeq (j+i) x e),
        w q.1 (cutSeq G i j q.1 e q.2.2).1 :=
      Equiv.sum_comp (cutEquiv G a (j+i) d e) _
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.sum_prod_type]
      simp only [sum_one_cut, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← pow_apply_eq_card, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [Nat.cast_id]
      ring

/-- Rotating a closed dart history from time a to its first cut is the
matrix convolution of its suffix with its prefix. -/
theorem sum_closed_two_cuts (a i j : ℕ) (w : G.Dart → G.Dart → ℕ) :
    (∑ d : G.Dart, ∑ p : TransitionSeq (j+i+a) d d,
      let q := cutSeq G a (j+i) d d p
      w q.1 (cutSeq G i j q.1 d q.2.2).1) =
      ∑ x : G.Dart, ∑ y : G.Dart,
        w x y * (matrix G ^ i) x y * (matrix G ^ (j+a)) y x := by
  classical
  simp only [sum_two_cuts, pow_add, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem tr_diagonal_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (A B : Matrix ι ι ℕ) :
    Matrix.trace (Matrix.diagonal w * A * Matrix.diagonal w * B) =
      ∑ x : ι, ∑ y : ι, (w x * w y) * A x y * B y x := by
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- A count of actual histories at two marked times in one fibre. Unlike
the trace formulation, the left side still retains the original time zero. -/
theorem fixed_times_fibre_le [DecidableEq W] (f : V → W) (v : W) (a i j : ℕ)
    (hl : 0 < i) (hr : 0 < j+a) :
    (∑ d : G.Dart, ∑ p : TransitionSeq (j+i+a) d d,
      let q := cutSeq G a (j+i) d d p
      sel f v q.1.fst * sel f v (cutSeq G i j q.1 d q.2.2).1.fst) ≤
      Matrix.trace (Matrix.diagonal (sel f v) * openCount G (i-1) *
        Matrix.diagonal (sel f v) * openCount G (j+a-1)) := by
  classical
  rw [sum_closed_two_cuts G a i j (fun x y => sel f v x.fst * sel f v y.fst)]
  let w := sel (fun d : G.Dart => f d.fst) v
  change (∑ x : G.Dart, ∑ y : G.Dart, (w x * w y) * _ * _) ≤ _
  rw [← tr_diagonal_entries]
  simpa [Nat.sub_add_cancel (show 1 ≤ i by omega),
    Nat.sub_add_cancel (show 1 ≤ j+a by omega)] using
    fibre_trace_le G f v (i-1) (j+a-1)

/-- The dart at a time on a transition history, fixed at its last value
after the last time. -/
def dartAt : (n : ℕ) → (d e : G.Dart) → TransitionSeq n d e → ℕ → G.Dart
  | 0, d, _, _, _ => d
  | _+1, d, _, _, 0 => d
  | n+1, _, e, p, k+1 => dartAt n p.1 e p.2.2 k

omit [Fintype V] [DecidableRel G.Adj] in
theorem dartAt_zero (n : ℕ) (d e : G.Dart) (p : TransitionSeq n d e) :
    dartAt G n d e p 0 = d := by cases n <;> rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem cut_fst (i j : ℕ) (d e : G.Dart) (p : TransitionSeq (j+i) d e) :
    (cutSeq G i j d e p).1 = dartAt G (j+i) d e p i := by
  induction i generalizing d with
  | zero => exact (dartAt_zero G j d e p).symm
  | succ i ih => exact ih p.1 p.2.2

omit [Fintype V] [DecidableRel G.Adj] in
theorem dartAt_suffix (i j : ℕ) (d e : G.Dart) (p : TransitionSeq (j+i) d e) (k : ℕ) :
    let q := cutSeq G i j d e p
    dartAt G j q.1 e q.2.2 k = dartAt G (j+i) d e p (k+i) := by
  induction i generalizing d with
  | zero => rfl
  | succ i ih => exact ih p.1 p.2.2

theorem time_pair_fibre_le [DecidableEq W] (f : V → W) (v : W)
    {n a b : ℕ} (hab : a < b) (hbn : b < n) :
    (∑ d : G.Dart, ∑ p : TransitionSeq n d d,
      sel f v (dartAt G n d d p a).fst * sel f v (dartAt G n d d p b).fst) ≤
      Matrix.trace (Matrix.diagonal (sel f v) * openCount G (b-a-1) *
        Matrix.diagonal (sel f v) * openCount G (n-(b-a)-1)) := by
  let i := b-a
  let j := n-b
  have hi : 0 < i := by dsimp [i]; omega
  have hj : 0 < j+a := by dsimp [j]; omega
  have hb : i+a=b := by dsimp [i]; omega
  have hn : j+i+a=n := by dsimp [i,j]; omega
  have hr : j+a=n-(b-a) := by dsimp [i,j]; omega
  have H := fixed_times_fibre_le G f v a i j hi hj
  simp only [cut_fst G i j, dartAt_suffix, cut_fst, hb, hr] at H
  let count (l : ℕ) := ∑ d : G.Dart, ∑ p : TransitionSeq l d d,
    sel f v (dartAt G l d d p a).fst * sel f v (dartAt G l d d p b).fst
  change count (j+i+a) ≤ _ at H
  rw [hn] at H
  exact H

/-- All distinct ordered times that can witness failure of injectivity.
Taking only increasing pairs avoids double counting the ordering itself. -/
abbrev Times (n : ℕ) := {q : Fin n × Fin n // q.1 < q.2}

/-- Number of the actual closed transition sequences whose projected list
of vertices contains a collision before its closing time. -/
noncomputable def badCount (f : V → W) (n : ℕ) : ℕ := by
  classical
  exact ∑ d : G.Dart, ∑ p : TransitionSeq n d d, if Function.Injective
    (fun i : Fin n => f (dartAt G n d d p i.val).fst) then 0 else 1

private theorem indicator_le_pairs [Fintype W] [DecidableEq W] {n : ℕ}
    (loc : Fin n → W) [Decidable (Function.Injective loc)] :
    (if Function.Injective loc then 0 else 1) ≤
      ∑ q : Times n, ∑ v : W, sel id v (loc q.1.1) * sel id v (loc q.1.2) := by
  classical
  split_ifs with hinj
  · exact Nat.zero_le _
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a,b,he,hne⟩ := hinj
    have choosePair (x y : Fin n) (hxy : x < y) (eqv : loc x = loc y) :
        1 ≤ ∑ q : Times n, ∑ v : W, sel id v (loc q.1.1) * sel id v (loc q.1.2) := by
      let q : Times n := ⟨⟨x,y⟩,hxy⟩
      have hv : 1 ≤ ∑ v : W, sel id v (loc x) * sel id v (loc y) := by
        have h := Finset.single_le_sum
          (f := fun v : W => sel id v (loc x) * sel id v (loc y))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (loc x))
        simpa [sel, eqv] using h
      exact hv.trans (Finset.single_le_sum (f := fun r : Times n =>
        ∑ v : W, sel id v (loc r.1.1) * sel id v (loc r.1.2))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q))
    rcases lt_or_gt_of_ne hne with h | h
    · exact choosePair a b h he
    · exact choosePair b a h he.symm

/-- Global two-cut union bound (F9), before normalization. Each summand is
the product of two genuine internally nonbacktracking path-count matrices. -/
theorem badCount_le_fibre_traces [Fintype W] [DecidableEq W] (f : V → W) (n : ℕ) :
    badCount G f n ≤ ∑ q : Times n, ∑ v : W,
      let k := q.1.2.val - q.1.1.val
      let F := Matrix.diagonal (sel f v)
      Matrix.trace (F * openCount G (k-1) * F * openCount G (n-k-1)) := by
  classical
  let val (d : G.Dart) (p : TransitionSeq n d d) (q : Times n) (v : W) :=
    sel f v (dartAt G n d d p q.1.1.val).fst * sel f v (dartAt G n d d p q.1.2.val).fst
  calc
    badCount G f n ≤ ∑ d : G.Dart, ∑ p : TransitionSeq n d d, ∑ q : Times n,
        ∑ v : W, val d p q v := by
      unfold badCount
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro p _
      have h := indicator_le_pairs (fun i : Fin n => f (dartAt G n d d p i.val).fst)
      by_cases hi : Function.Injective (fun i : Fin n => f (dartAt G n d d p i.val).fst)
      · simp [hi]
      · simpa [hi, val, sel] using h
    _ = ∑ q : Times n, ∑ v : W, ∑ d : G.Dart, ∑ p : TransitionSeq n d d, val d p q v := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (TransitionSeq n _ _)))
        (t := (Finset.univ : Finset (Times n)))]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (TransitionSeq n _ _)))
        (t := (Finset.univ : Finset W))]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun v _ =>
      time_pair_fibre_le G f v q.2 q.1.2.isLt

end Erdos64.FiberCollision
