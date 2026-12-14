import Erdos64.ShortTheta
import Erdos64.GraphRouting
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Perm.Basic

namespace Erdos64.Theta
open SimpleGraph

/-- In a graph without a four-cycle, a theta on at most seven vertices
has one of the three arm-length triples used in §6.18. -/
theorem small_arm_lengths {V : Type*} {G : SimpleGraph V} (T : Theta G)
    (small : T.vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4) :
    ∃ order : Equiv.Perm (Fin 3),
      let a := (T.route (order 0)).length
      let b := (T.route (order 1)).length
      let c := (T.route (order 2)).length
      (a,b,c) = (1,2,4) ∨ (a,b,c) = (1,2,5) ∨ (a,b,c) = (2,3,3) := by
  classical
  let f (i : Fin 3) := (T.route i).length
  let order := Tuple.sort f
  let a := f (order 0)
  let b := f (order 1)
  let c := f (order 2)
  refine ⟨order, ?_⟩
  change (a,b,c) = (1,2,4) ∨ (a,b,c) = (1,2,5) ∨ (a,b,c) = (2,3,3)
  have vertices : T.vertices = (T.support : Set V) := by
    ext v
    exact (T.mem_support v).symm
  rw [vertices, Set.ncard_coe_finset] at small
  have supportSize := T.card_support
  have sum := Equiv.sum_comp order f
  rw [Fin.sum_univ_three] at sum
  change a + b + c = T.size at sum
  have sorted := Tuple.monotone_sort f
  have ab : a ≤ b := sorted (by decide : (0 : Fin 3) ≤ 1)
  have bc : b ≤ c := sorted (by decide : (1 : Fin 3) ≤ 2)
  have pos : 0 < a := by
    by_contra! h
    have zero : a = 0 := by omega
    exact T.distinct (Walk.eq_of_length_eq_zero (p := T.route (order 0)) zero)
  have pair (i j : Fin 3) (ne : i ≠ j) :
      3 ≤ f (order i) + f (order j) ∧ f (order i) + f (order j) ≠ 4 := by
    let p := (T.route (order i)).append (T.route (order j)).reverse
    have cycle : p.IsCycle := T.pair_cycle (order.injective.ne ne)
    have len : p.length = f (order i) + f (order j) := by simp [p,f]
    exact ⟨len ▸ cycle.three_le_length, fun eq => noFour ⟨_,p,cycle,len.trans eq⟩⟩
  obtain ⟨abMin,abFour⟩ : 3 ≤ a+b ∧ a+b ≠ 4 := pair 0 1 (by decide)
  have acFour : a+c ≠ 4 := (pair 0 2 (by decide)).2
  have bcFour : b+c ≠ 4 := (pair 1 2 (by decide)).2
  simp only [Prod.mk.injEq]
  omega

/-- A chosen simple route between distinct physical ports of a theta component. -/
structure PortRoute {V : Type*} {G : SimpleGraph V} (T : Theta G) where
  entry : V
  exit : V
  distinct : entry ≠ exit
  walk : G.Walk entry exit
  simple : walk.IsPath
  inside : ∀ v ∈ walk.support, v ∈ T.vertices

section QuotientLift

open Erdos64.HighEvenGirth
variable {V I : Type*} {G : SimpleGraph V} {T : I → Theta G}

private theorem portRoute_fits_data {U : Theta G} (r : PortRoute U) :
    r.walk.support ≠ [] ∧ r.walk.support.Nodup ∧ r.walk.support.IsChain G.Adj ∧
    (∀ x ∈ r.walk.support, x ∈ U.vertices) ∧
    (∀ x ∈ r.walk.support.head?, x ∈ ({r.entry} : Set V)) ∧
    (∀ x ∈ r.walk.support.getLast?, x ∈ ({r.exit} : Set V)) := by
  refine ⟨r.walk.support_ne_nil, r.simple.support_nodup, r.walk.isChain_adj_support,
    r.inside, ?_, ?_⟩
  · intro x hx
    simpa [List.head?_eq_some_head r.walk.support_ne_nil, r.walk.head_support, eq_comm] using hx
  · intro x hx
    simpa [List.getLast?_eq_some_getLast r.walk.support_ne_nil, r.walk.getLast_support, eq_comm]
      using hx

private def portRoute_piece {U : Theta G} (r : PortRoute U) : RoutePiece G where
  carrier := U.vertices
  starts := {r.entry}
  ends := {r.exit}
  lo := r.walk.length + 1
  capacity := 0
  options k hk := by
    obtain rfl := Nat.eq_zero_of_le_zero hk
    obtain ⟨nonempty, simple, chain, inside, start, finish⟩ := portRoute_fits_data r
    exact ⟨_, nonempty, simple, chain, inside, start, finish, by simp⟩

/-- Lift a cyclic list of distinct theta components through its actual port
paths and connector edges. This encoding also permits a two-component cycle
using two parallel quotient edges at distinct physical ports. -/
theorem lift_quotient_cycle_of_port_routes (M : G.Subgraph)
    (disjoint : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (steps : List (Σ i, PortRoute (T i))) (distinct : (steps.map Sigma.fst).Nodup)
    (atLeastTwo : 2 ≤ steps.length)
    (joins : steps.IsChain fun a b ↦ M.Adj a.2.exit b.2.entry)
    (wrap : ∀ a ∈ steps.getLast?, ∀ b ∈ steps.head?, M.Adj a.2.exit b.2.entry) :
    ∃ (a : V) (C : G.Walk a a), C.IsCycle ∧
      C.support.tail = (steps.map fun r ↦ r.2.walk.support).flatten ∧
      C.length = steps.length + (steps.map fun r ↦ r.2.walk.length).sum := by
  let piece (r : Σ i, PortRoute (T i)) := portRoute_piece r.2
  let route (r : Σ i, PortRoute (T i)) := r.2.walk.support
  have fits : List.Forall₂ RoutePiece.Fits (steps.map piece) (steps.map route) := by
    clear distinct atLeastTwo joins wrap
    induction steps with
    | nil => exact .nil
    | cons r rs ih => exact .cons (portRoute_fits_data r.2) ih
  have apart : (steps.map piece).Pairwise fun a b ↦ Disjoint a.carrier b.carrier :=
    (List.pairwise_map ..).mpr
      (((List.pairwise_map ..).mp distinct).imp fun {_ _} ne ↦ disjoint _ _ ne)
  have join {a b : Σ i, PortRoute (T i)} (e : M.Adj a.2.exit b.2.entry) :
      (piece a).Joins (piece b) := by
    rintro x (rfl : x = a.2.exit) y (rfl : y = b.2.entry)
    exact M.adj_sub e
  have chain : (steps.map piece).IsChain RoutePiece.Joins :=
    List.isChain_map_of_isChain piece (fun _ _ ↦ join) joins
  have closed : ∀ a ∈ (steps.map piece).getLast?, ∀ b ∈ (steps.map piece).head?, a.Joins b := by
    intro a ha b hb
    rw [List.getLast?_map, Option.mem_map] at ha
    rw [List.head?_map, Option.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact join (wrap a ha b hb)
  have length : (steps.map route).flatten.length =
      steps.length + (steps.map fun r ↦ r.2.walk.length).sum := by
    clear fits apart chain closed distinct atLeastTwo joins wrap
    induction steps with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, route,
        Walk.length_support, List.length_cons, List.sum_cons] at ih ⊢
      omega
  have positive : 0 < (steps.map fun r ↦ r.2.walk.length).sum := by
    cases steps with
    | nil => simp at atLeastTwo
    | cons r rs =>
      have h := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p := r.2.walk) r.2.distinct)
      simp only [List.map_cons, List.sum_cons]
      omega
  obtain ⟨a, C, cycle, support, len⟩ :=
    cycle_of_fitting_routes fits apart chain closed (by omega)
  exact ⟨a, C, cycle, support, len.trans length⟩

/-- Lift a simple cycle of a simple quotient graph. Each oriented quotient
edge along the cycle must be realized by the specified physical connector. -/
theorem lift_simple_quotient_cycle (M : G.Subgraph) (J : SimpleGraph I)
    (disjoint : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (routes : ∀ i, PortRoute (T i)) {b : I} (Q : J.Walk b b) (cycle : Q.IsCycle)
    (connects : ∀ d ∈ Q.darts, M.Adj (routes d.fst).exit (routes d.snd).entry) :
    ∃ (a : V) (C : G.Walk a a), C.IsCycle ∧
      C.support.tail = (Q.support.tail.map fun i ↦ (routes i).walk.support).flatten ∧
      C.length = Q.length + (Q.support.tail.map fun i ↦ (routes i).walk.length).sum := by
  let step (i : I) : Σ i, PortRoute (T i) := ⟨i, routes i⟩
  let R (i j : I) := M.Adj (routes i).exit (routes j).entry
  have chainOfWalk {i j : I} (p : J.Walk i j)
      (edges : ∀ d ∈ p.darts, R d.fst d.snd) : p.support.IsChain R := by
    induction p with
    | nil => simp
    | @cons u v w adj p ih =>
      have first : R u v := edges ⟨(u, v), adj⟩ (by simp)
      refine (List.isChain_cons').mpr ⟨?_, ih fun d hd ↦ edges d (List.mem_cons_of_mem _ hd)⟩
      intro z hz
      have eq : v = z := by
        simpa [List.head?_eq_some_head p.support_ne_nil, p.head_support] using hz
      exact eq ▸ first
  have chain : Q.support.tail.IsChain R := by
    cases Q with
    | nil => simp
    | cons adj p =>
      exact chainOfWalk p fun d hd ↦ connects d (List.mem_cons_of_mem _ hd)
  have wrap : ∀ i ∈ Q.support.tail.getLast?, ∀ j ∈ Q.support.tail.head?, R i j := by
    cases Q with
    | nil => simp
    | @cons _ v _ adj p =>
      intro i hi j hj
      have source : b = i := by
        simpa [Walk.support_cons, List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
          using hi
      have target : v = j := by
        simpa [Walk.support_cons, List.head?_eq_some_head p.support_ne_nil, p.head_support] using hj
      exact source ▸ target ▸ connects ⟨(b, v), adj⟩ (by simp)
  have count : Q.support.tail.length = Q.length := by
    rw [← Q.map_snd_darts, List.length_map, Q.length_darts]
  obtain ⟨a, C, simple, support, len⟩ := lift_quotient_cycle_of_port_routes M disjoint
    (Q.support.tail.map step) (by simpa [step, List.map_map, Function.comp_def] using
      cycle.support_nodup)
    (by rw [List.length_map, count]; exact (by decide : 2 ≤ 3).trans cycle.three_le_length)
    (List.isChain_map_of_isChain step (fun _ _ h ↦ h) chain) (by
      intro a ha b hb
      rw [List.getLast?_map, Option.mem_map] at ha
      rw [List.head?_map, Option.mem_map] at hb
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨j, hj, rfl⟩ := hb
      exact wrap i hi j hj)
  exact ⟨a, C, simple, by simpa [step, List.map_map, Function.comp_def] using support,
    by simpa [step, List.map_map, Function.comp_def, count] using len⟩

end QuotientLift

/-- The three theta shapes in the local routing table. -/
inductive SmallShape
  | arms124 | arms125 | arms233
  deriving DecidableEq

namespace SmallShape

abbrev order : SmallShape → ℕ
  | .arms124 => 6
  | .arms125 | .arms233 => 7

/-- Arm vertex lists in the numbering of the routing table. -/
def arms (s : SmallShape) : Fin 3 → List (Fin s.order) :=
  match s with
  | .arms124 => ![[0, 1], [0, 2, 1], [0, 3, 4, 5, 1]]
  | .arms125 => ![[0, 1], [0, 2, 1], [0, 3, 4, 5, 6, 1]]
  | .arms233 => ![[0, 2, 1], [0, 3, 4, 1], [0, 5, 6, 1]]

def armLength (s : SmallShape) (i : Fin 3) : ℕ := (s.arms i).length - 1

private inductive Address
  | left | right | inner (arm : Fin 3) (position : ℕ)
  deriving DecidableEq

private def address (s : SmallShape) : Fin s.order → Address :=
  match s with
  | .arms124 => ![.left, .right, .inner 1 1, .inner 2 1, .inner 2 2, .inner 2 3]
  | .arms125 => ![.left, .right, .inner 1 1, .inner 2 1, .inner 2 2, .inner 2 3, .inner 2 4]
  | .arms233 => ![.left, .right, .inner 0 1, .inner 1 1, .inner 1 2, .inner 2 1, .inner 2 2]

private def atPosition (s : SmallShape) (i : Fin 3) (k : ℕ) : Fin s.order :=
  (s.arms i)[k]?.getD ⟨0, by cases s <;> decide⟩

private theorem address_atPosition (s : SmallShape) (i : Fin 3)
    (k : Fin (s.armLength i + 1)) :
    s.address (s.atPosition i k) =
      if k.val = 0 then .left else if k.val = s.armLength i then .right else .inner i k := by
  cases s
  all_goals
    revert k i
    decide

private theorem address_bounds (s : SmallShape) (x : Fin s.order) :
    match s.address x with
    | .left => x.val = 0
    | .right => x.val = 1
    | .inner i k => 0 < k ∧ k < s.armLength i := by
  let Bounds (x : Fin s.order) (a : Address) : Prop :=
    match a with
    | .left => x.val = 0
    | .right => x.val = 1
    | .inner i k => 0 < k ∧ k < s.armLength i
  letI (x : Fin s.order) (a : Address) : Decidable (Bounds x a) :=
    match a with
    | .left => inferInstanceAs (Decidable (x.val = 0))
    | .right => inferInstanceAs (Decidable (x.val = 1))
    | .inner i k => inferInstanceAs (Decidable (0 < k ∧ k < s.armLength i))
  change Bounds x (s.address x)
  cases s <;> fin_cases x <;> decide

private theorem address_injective (s : SmallShape) : Function.Injective s.address := by
  intro u v eq
  cases s
  all_goals
    revert eq v u
    decide

/-- Send the table labels to the actual arm vertices, with arms ordered by `order`. -/
def label {V : Type*} {G : SimpleGraph V} (s : SmallShape) (T : Theta G)
    (order : Equiv.Perm (Fin 3)) (x : Fin s.order) : V :=
  match s.address x with
  | .left => T.left
  | .right => T.right
  | .inner i k => (T.route (order i)).getVert k

private theorem label_atPosition {V : Type*} {G : SimpleGraph V} (s : SmallShape) (T : Theta G)
    (order : Equiv.Perm (Fin 3)) (lengths : ∀ i, (T.route (order i)).length = s.armLength i)
    (i : Fin 3) (k : ℕ) (hk : k ≤ s.armLength i) :
    s.label T order (s.atPosition i k) = (T.route (order i)).getVert k := by
  unfold label
  rw [show s.address (s.atPosition i k) = _ from
    s.address_atPosition i ⟨k, by omega⟩]
  split_ifs with hz hr
  · change k = 0 at hz
    rw [hz, Walk.getVert_zero]
  · change k = s.armLength i at hr
    rw [hr, ← lengths i, Walk.getVert_length]
  · rfl

private theorem label_injective {V : Type*} {G : SimpleGraph V} (s : SmallShape) (T : Theta G)
    (order : Equiv.Perm (Fin 3)) (lengths : ∀ i, (T.route (order i)).length = s.armLength i) :
    Function.Injective (s.label T order) := by
  have off (i : Fin 3) (k : ℕ) (hk : 0 < k ∧ k < s.armLength i) :
      (T.route (order i)).getVert k ≠ T.left ∧ (T.route (order i)).getVert k ≠ T.right := by
    let p := T.route (order i)
    have hb : k < p.length := by simpa [p, lengths i] using hk.2
    constructor
    · intro h
      have eq := (T.simple (order i)).getVert_injOn (show k ≤ p.length by omega)
        (show 0 ≤ p.length by omega) (h.trans p.getVert_zero.symm)
      omega
    · intro h
      have eq := (T.simple (order i)).getVert_injOn (show k ≤ p.length by omega)
        (show p.length ≤ p.length by omega) (h.trans p.getVert_length.symm)
      omega
  intro u v eq
  apply s.address_injective
  have hu := s.address_bounds u
  have hv := s.address_bounds v
  unfold label at eq
  cases eu : s.address u <;> cases ev : s.address v <;> rw [eu] at hu <;> rw [ev] at hv <;>
    rw [eu, ev] at eq <;> try rfl
  · exact (T.distinct eq).elim
  · rename_i i k
    exact ((off i k hv).1 eq.symm).elim
  · exact (T.distinct eq.symm).elim
  · rename_i i k
    exact ((off i k hv).2 eq.symm).elim
  · rename_i i k
    exact ((off i k hu).1 eq).elim
  · rename_i i k
    exact ((off i k hu).2 eq).elim
  · rename_i i k j l
    by_cases same : i = j
    · subst j
      have h := (T.simple (order i)).getVert_injOn
        (show k ≤ (T.route (order i)).length by rw [lengths]; omega)
        (show l ≤ (T.route (order i)).length by rw [lengths]; omega) eq
      rw [h]
    · change (T.route (order i)).getVert k = (T.route (order j)).getVert l at eq
      have meet := T.meet (order i) (order j) (order.injective.ne same)
        ((T.route (order i)).getVert k)
        ((T.route (order i)).getVert_mem_support k)
        (eq ▸ (T.route (order j)).getVert_mem_support l)
      exact (meet.elim (off i k hu).1 (off i k hu).2).elim

private def step (s : SmallShape) (x y : Fin s.order) : Prop :=
  ∃ i : Fin 3, ∃ k : Fin (s.armLength i),
    (x = s.atPosition i k ∧ y = s.atPosition i (k.val + 1)) ∨
    (y = s.atPosition i k ∧ x = s.atPosition i (k.val + 1))

private instance (s : SmallShape) (x y : Fin s.order) : Decidable (s.step x y) := by
  unfold step
  infer_instance

private def paths (s : SmallShape) (R : Fin s.order → Fin s.order → Prop)
    [DecidableRel R] (finish : Fin s.order) :
    ℕ → List (Fin s.order) → List (List (Fin s.order))
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, current :: seen =>
    if current = finish then [(current :: seen).reverse]
    else (List.finRange s.order).flatMap fun next ↦
       if R current next ∧ next ∉ current :: seen
       then s.paths R finish fuel (next :: current :: seen) else []

/-- Table entries are contributions (internal path length plus one connector).
Both orders of an unordered pair use the same row. -/
def contributions (s : SmallShape) (u v : Fin s.order) : List ℕ :=
  let pair := (min u.val v.val, max u.val v.val)
  match s, pair with
  | .arms124, (2, 3) => [3, 4, 5, 6]
  | .arms124, (2, 4) => [4, 5]
  | .arms124, (2, 5) => [3, 4, 5, 6]
  | .arms124, (3, 4) => [2, 5, 6]
  | .arms124, (3, 5) => [3, 4, 5]
  | .arms124, (4, 5) => [2, 5, 6]
  | .arms125, (2, 3) => [3, 4, 6, 7]
  | .arms125, (2, 4) | .arms125, (2, 5) => [4, 5, 6]
  | .arms125, (2, 6) => [3, 4, 6, 7]
  | .arms125, (3, 4) | .arms125, (4, 5) | .arms125, (5, 6) => [2, 6, 7]
  | .arms125, (3, 5) | .arms125, (4, 6) => [3, 5, 6]
  | .arms125, (3, 6) => [4, 5]
  | .arms233, (2, 3) | .arms233, (2, 4) | .arms233, (2, 5) | .arms233, (2, 6) => [3, 4, 6, 7]
  | .arms233, (3, 4) | .arms233, (5, 6) => [2, 5, 6]
  | .arms233, (3, 5) | .arms233, (4, 6) => [3, 5, 6]
  | .arms233, (3, 6) | .arms233, (4, 5) => [4, 5, 7]
  | _, _ => []

private def valid (s : SmallShape) (u v : Fin s.order) (p : List (Fin s.order)) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ p.Nodup ∧ p.IsChain s.step

private instance (s : SmallShape) (u v : Fin s.order) (p : List (Fin s.order)) :
    Decidable (s.valid u v p) := by unfold valid; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem table_checked (s : SmallShape) (u v : Fin s.order) :
    ∀ n ∈ s.contributions u v,
      ∃ p ∈ s.paths s.step v s.order [u], s.valid u v p ∧ p.length = n := by
  cases s
  all_goals
    revert v u
    decide

open private walk_of_chain from Erdos64.GraphRouting

private theorem step_armAdj {V : Type*} {G : SimpleGraph V} (s : SmallShape)
    (T : Theta G) (order : Equiv.Perm (Fin 3))
    (lengths : ∀ i, (T.route (order i)).length = s.armLength i)
    {x y : Fin s.order} (adj : s.step x y) :
    (⨆ i, (T.route i).toSubgraph).Adj (s.label T order x) (s.label T order y) := by
  obtain ⟨i, k, h⟩ := adj
  have edge : (⨆ i, (T.route i).toSubgraph).Adj
      (s.label T order (s.atPosition i k)) (s.label T order (s.atPosition i (k.val + 1))) := by
    rw [s.label_atPosition T order lengths i k (Nat.le_of_lt k.isLt),
      s.label_atPosition T order lengths i (k.val + 1) k.isLt]
    exact Subgraph.iSup_adj.mpr ⟨order i,
      (T.route (order i)).toSubgraph_adj_getVert (by rw [lengths]; exact k.isLt)⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact edge
  · exact (⨆ i, (T.route i).toSubgraph : G.Subgraph).symm edge

private theorem realize_label_path {V : Type*} {G : SimpleGraph V} (s : SmallShape)
    (T : Theta G) (order : Equiv.Perm (Fin 3))
    (lengths : ∀ i, (T.route (order i)).length = s.armLength i)
    (U : G.Subgraph) (R : Fin s.order → Fin s.order → Prop)
    (step_adj : ∀ {x y}, R x y → U.Adj (s.label T order x) (s.label T order y))
    {u v : Fin s.order} (distinct : u ≠ v) {p : List (Fin s.order)}
    (start : p.head? = some u) (finish : p.getLast? = some v)
    (nodup : p.Nodup) (chain : p.IsChain R) :
    ∃ r : PortRoute T, r.entry = s.label T order u ∧ r.exit = s.label T order v ∧
      r.walk.length + 1 = p.length ∧ ∀ e ∈ r.walk.edges, e ∈ U.edgeSet := by
  let label := s.label T order
  have mapped : (p.map label).IsChain U.spanningCoe.Adj :=
    List.isChain_map_of_isChain label (fun _ _ ↦ step_adj) chain
  have obtained : ∃ q : U.spanningCoe.Walk (label u) (label v), q.support = p.map label := by
    cases hp : p.map label with
    | nil =>
      have head := congrArg List.head? hp
      simp [List.head?_map, start] at head
    | cons a xs =>
      have head : (a :: xs).head? = some (label u) := by
        rw [← hp, List.head?_map, start]
        rfl
      have tail : (a :: xs).getLast? = some (label v) := by
        rw [← hp, List.getLast?_map, finish]
        rfl
      have eq : a = label u := Option.some.inj head
      subst a
      obtain ⟨q, hq⟩ := walk_of_chain _ _ xs (hp ▸ mapped) tail
      exact ⟨q, hq⟩
  obtain ⟨q, support⟩ := obtained
  let sub : U.spanningCoe ≤ G := fun _ _ h ↦ U.adj_sub h
  let Q := q.mapLe sub
  have same : Q.support = p.map label := by simpa [Q] using support
  have simple : Q.IsPath := by
    rw [Walk.isPath_def, same]
    exact nodup.map (s.label_injective T order lengths)
  have inTheta (x : Fin s.order) : label x ∈ T.vertices := by
    change s.label T order x ∈ T.vertices
    unfold SmallShape.label
    split
    · exact ⟨0, (T.route 0).start_mem_support⟩
    · exact ⟨0, (T.route 0).end_mem_support⟩
    · exact ⟨_, (T.route _).getVert_mem_support _⟩
  refine ⟨⟨_, _, (s.label_injective T order lengths).ne distinct, Q, simple, ?_⟩,
    rfl, rfl, ?_, ?_⟩
  · intro x hx
    rw [same] at hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact inTheta k
  · rw [← Q.length_support, same, List.length_map]
  · intro e he
    have mem : e ∈ q.edges := by simpa [Q] using he
    induction e using Sym2.ind with
    | h x y => exact Subgraph.mem_edgeSet.mpr (q.adj_of_mem_edges mem)

/-- Every listed contribution is realized by an actual simple path using only
theta arm edges. The returned path also fits the quotient-lift interface. -/
theorem realize_contribution {V : Type*} {G : SimpleGraph V} (s : SmallShape)
    (T : Theta G) (order : Equiv.Perm (Fin 3))
    (lengths : ∀ i, (T.route (order i)).length = s.armLength i)
    {u v : Fin s.order} (distinct : u ≠ v) {n : ℕ} (listed : n ∈ s.contributions u v) :
    ∃ r : PortRoute T, r.entry = s.label T order u ∧ r.exit = s.label T order v ∧
      r.walk.length + 1 = n ∧ ∀ e ∈ r.walk.edges, ∃ i, e ∈ (T.route i).edges := by
  obtain ⟨p, _, ⟨start, finish, nodup, chain⟩, len⟩ := s.table_checked u v n listed
  obtain ⟨r, entry, exit, hlen, edges⟩ := s.realize_label_path T order lengths _
    s.step (s.step_armAdj T order lengths) distinct start finish nodup chain
  refine ⟨r, entry, exit, hlen.trans len, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | h x y =>
    obtain ⟨i, hi⟩ := Subgraph.iSup_adj.mp (Subgraph.mem_edgeSet.mp (edges _ he))
    exact ⟨i, (T.route i).mem_edges_toSubgraph.mp (Subgraph.mem_edgeSet.mpr hi)⟩

private theorem pole_address (s : SmallShape) (x : Fin s.order) :
    (x.val = 0 → s.address x = .left) ∧ (x.val = 1 → s.address x = .right) := by
  cases s <;> revert x <;> decide

/-- Every actual non-pole vertex has a table label at least two. -/
theorem port_has_label {V : Type*} {G : SimpleGraph V} (s : SmallShape) (T : Theta G)
    (order : Equiv.Perm (Fin 3)) (lengths : ∀ i, (T.route (order i)).length = s.armLength i)
    {x : V} (inside : x ∈ T.vertices) (left : x ≠ T.left) (right : x ≠ T.right) :
    ∃ u : Fin s.order, 2 ≤ u.val ∧ s.label T order u = x := by
  obtain ⟨j, hj⟩ := inside
  obtain ⟨i, rfl⟩ := order.surjective j
  obtain ⟨k, eq, bound⟩ := Walk.mem_support_iff_exists_getVert.mp hj
  let u := s.atPosition i k
  have h : s.label T order u = x :=
    (s.label_atPosition T order lengths i k ((lengths i) ▸ bound)).trans eq
  refine ⟨u, ?_, h⟩
  have pa := s.pole_address u
  have notZero : u.val ≠ 0 := by
    intro hz
    exact left (by simpa only [SmallShape.label, pa.1 hz] using h.symm)
  have notOne : u.val ≠ 1 := by
    intro ho
    exact right (by simpa only [SmallShape.label, pa.2 ho] using h.symm)
  omega

end SmallShape

/-- The arm-length classification supplies the ordered template directly. -/
theorem exists_ordered_small_shape {V : Type*} {G : SimpleGraph V} (T : Theta G)
    (small : T.vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4) :
    ∃ (s : SmallShape) (order : Equiv.Perm (Fin 3)),
      ∀ i, (T.route (order i)).length = s.armLength i := by
  obtain ⟨order, h⟩ := T.small_arm_lengths small noFour
  simp only [Prod.mk.injEq] at h
  rcases h with h | h | h
  · refine ⟨.arms124, order, fun i ↦ ?_⟩
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · refine ⟨.arms125, order, fun i ↦ ?_⟩
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · refine ⟨.arms233, order, fun i ↦ ?_⟩
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2

private theorem SmallShape.contributions_nonempty (s : SmallShape) (u v : Fin s.order)
    (hu : 2 ≤ u.val) (hv : 2 ≤ v.val) (ne : u ≠ v) : s.contributions u v ≠ [] := by
  cases s
  all_goals
    revert ne hv hu v u
    decide

/-- Match any two actual distinct ports to their row and realize each listed
contribution by a simple path in the original theta, in the specified order. -/
theorem port_pair_contributions {V : Type*} {G : SimpleGraph V} (T : Theta G)
    (small : T.vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4)
    {x y : V} (hx : x ∈ T.vertices) (hy : y ∈ T.vertices)
    (xl : x ≠ T.left) (xr : x ≠ T.right) (yl : y ≠ T.left) (yr : y ≠ T.right) (ne : x ≠ y) :
    ∃ (s : SmallShape) (order : Equiv.Perm (Fin 3)) (u v : Fin s.order),
      (∀ i, (T.route (order i)).length = s.armLength i) ∧
      2 ≤ u.val ∧ 2 ≤ v.val ∧ u ≠ v ∧ s.label T order u = x ∧ s.label T order v = y ∧
      s.contributions u v ≠ [] ∧
      ∀ n ∈ s.contributions u v, ∃ r : PortRoute T,
        r.entry = x ∧ r.exit = y ∧ r.walk.length + 1 = n ∧
        ∀ e ∈ r.walk.edges, ∃ i, e ∈ (T.route i).edges := by
  obtain ⟨s, order, lengths⟩ := T.exists_ordered_small_shape small noFour
  obtain ⟨u, hu, ux⟩ := s.port_has_label T order lengths hx xl xr
  obtain ⟨v, hv, vy⟩ := s.port_has_label T order lengths hy yl yr
  have distinct : u ≠ v := fun same ↦ ne (ux.symm.trans (same ▸ vy))
  refine ⟨s, order, u, v, lengths, hu, hv, distinct, ux, vy,
    s.contributions_nonempty u v hu hv distinct, ?_⟩
  intro n hn
  obtain ⟨r, entry, exit, length, edges⟩ := s.realize_contribution T order lengths distinct hn
  exact ⟨r, entry.trans ux, exit.trans vy, length, edges⟩

private def basicSpectrum (i : Fin 5) : Finset ℕ :=
  ![{4, 5}, {2, 5, 6}, {2, 6, 7}, {3, 4, 6, 7}, {3, 5, 6}] i

private theorem SmallShape.contains_basic_spectrum (s : SmallShape) (u v : Fin s.order)
    (hu : 2 ≤ u.val) (hv : 2 ≤ v.val) (ne : u ≠ v) :
    ∃ i : Fin 5, ∀ n ∈ basicSpectrum i, n ∈ s.contributions u v := by
  cases s <;> revert ne hv hu v u <;> decide

private def sumsOf {α : Type*} (spectrum : α → Finset ℕ) : List α → Finset ℕ
  | [] => {0}
  | c :: cs => (spectrum c).biUnion fun v ↦ (sumsOf spectrum cs).image (v + ·)

private theorem spectrumSums_cons {α : Type*} {spectrum : α → Finset ℕ}
    {c : α} {cs : List α} {n : ℕ} :
    n ∈ sumsOf spectrum (c :: cs) ↔
      ∃ v ∈ spectrum c, ∃ w ∈ sumsOf spectrum cs, v + w = n := by
  simp only [sumsOf, Finset.mem_biUnion, Finset.mem_image]

private theorem spectrumSums_realized {α : Type*} (spectrum : α → Finset ℕ)
    (cs : List α) (n : ℕ) :
    n ∈ sumsOf spectrum cs ↔
      ∃ ns : List ℕ, List.Forall₂ (fun i v ↦ v ∈ spectrum i) cs ns ∧ ns.sum = n := by
  induction cs generalizing n with
  | nil =>
    constructor
    · intro h
      exact ⟨[], .nil, (Finset.mem_singleton.mp h).symm⟩
    · rintro ⟨_, h, rfl⟩
      cases h
      simp [sumsOf]
  | cons c cs ih =>
    rw [spectrumSums_cons]
    constructor
    · rintro ⟨v, hv, w, hw, rfl⟩
      obtain ⟨ns, fits, total⟩ := (ih w).mp hw
      exact ⟨v :: ns, .cons hv fits, by simp [total]⟩
    · rintro ⟨_, h, rfl⟩
      cases h with
      | cons hv fits => exact ⟨_, hv, _, (ih _).mpr ⟨_, fits, rfl⟩, rfl⟩

private abbrev spectrumSums := sumsOf basicSpectrum

-- Only nondecreasing lists are needed in the finite base cases.
private def orderedSpectra {m : ℕ} : ℕ → Fin m → List (List (Fin m))
  | 0, _ => [[]]
  | k + 1, low => (List.finRange m).flatMap fun c ↦
      if low ≤ c then (orderedSpectra k c).map (c :: ·) else []

private theorem mem_orderedSpectra {m : ℕ} (cs : List (Fin m)) (low : Fin m)
    (sorted : cs.Pairwise (· ≤ ·)) (bound : ∀ c ∈ cs, low ≤ c) :
    cs ∈ orderedSpectra cs.length low := by
  induction cs generalizing low with
  | nil => simp [orderedSpectra]
  | cons c cs ih =>
    simp only [List.length_cons, orderedSpectra, List.mem_flatMap]
    refine ⟨c, List.mem_finRange c, ?_⟩
    rw [if_pos (bound c (by simp))]
    exact List.mem_map.mpr ⟨cs, ih c sorted.tail (List.pairwise_cons.mp sorted).1, rfl⟩

private theorem sumsOf_perm {α : Type*} (spectrum : α → Finset ℕ)
    {cs ds : List α} (perm : cs.Perm ds) {t : ℕ} (feasible : t ∈ sumsOf spectrum cs) :
    t ∈ sumsOf spectrum ds := by
  obtain ⟨ns, fits, total⟩ := (spectrumSums_realized spectrum cs t).mp feasible
  obtain ⟨ns', fits', perm'⟩ := List.perm_comp_forall₂ perm.symm fits
  exact (spectrumSums_realized spectrum ds t).mpr ⟨ns', fits', perm'.sum_eq.trans total⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem spectrum_base :
    (∀ cs ∈ orderedSpectra 4 0, 16 ∈ spectrumSums cs) ∧
    (∀ cs ∈ orderedSpectra 5 0, 20 ∈ spectrumSums cs) ∧
    (∀ cs ∈ orderedSpectra 6 0, ∀ t ∈ List.range' 24 7, t ∈ spectrumSums cs) := by
  decide

private theorem spectrum_base_unsorted (cs : List (Fin 5)) (t : ℕ)
    (ht : (cs.length = 4 ∧ t = 16) ∨ (cs.length = 5 ∧ t = 20) ∨
      (cs.length = 6 ∧ 24 ≤ t ∧ t ≤ 30)) :
    t ∈ spectrumSums cs := by
  let sorted := cs.mergeSort (fun a b ↦ decide (a ≤ b))
  have perm : sorted.Perm cs := List.mergeSort_perm _ _
  have increasing : sorted.Pairwise (· ≤ ·) := by
    simpa [sorted] using (List.sorted_mergeSort' (r := (· ≤ ·)) cs)
  have mem := mem_orderedSpectra sorted 0 increasing (fun c _ ↦ Fin.zero_le c)
  rw [perm.length_eq] at mem
  have feasible : t ∈ spectrumSums sorted := by
    rcases ht with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, lo, hi⟩
    · exact spectrum_base.1 _ (by simpa only [h] using mem)
    · exact spectrum_base.2.1 _ (by simpa only [h] using mem)
    · exact spectrum_base.2.2 _ (by simpa only [h] using mem) _ (by
        rw [List.mem_range']
        exact ⟨t - 24, by omega, by omega⟩)
  exact sumsOf_perm basicSpectrum perm feasible

private theorem spectrum_interval_step (c : Fin 5) (k t : ℕ) (large : 6 ≤ k)
    (lo : 4 * (k + 1) ≤ t) (hi : t ≤ 5 * (k + 1)) :
    ∃ v ∈ basicSpectrum c, 4 * k + v ≤ t ∧ t ≤ 5 * k + v := by
  fin_cases c <;>
    first
    | change ∃ v ∈ ({4, 5} : Finset ℕ), _
    | change ∃ v ∈ ({2, 5, 6} : Finset ℕ), _
    | change ∃ v ∈ ({2, 6, 7} : Finset ℕ), _
    | change ∃ v ∈ ({3, 4, 6, 7} : Finset ℕ), _
    | change ∃ v ∈ ({3, 5, 6} : Finset ℕ), _
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, or_and_right, exists_or, exists_eq_left]
    omega

private theorem spectrum_interval (cs : List (Fin 5)) (large : 6 ≤ cs.length) (t : ℕ)
    (lo : 4 * cs.length ≤ t) (hi : t ≤ 5 * cs.length) : t ∈ spectrumSums cs := by
  induction cs generalizing t with
  | nil => simp at large
  | cons c cs ih =>
    simp only [List.length_cons] at large lo hi
    by_cases h : 6 ≤ cs.length
    · obtain ⟨v, hv, low, high⟩ := spectrum_interval_step c cs.length t h lo hi
      exact spectrumSums_cons.mpr ⟨v, hv, t - v, ih h (t - v) (by omega) (by omega), by omega⟩
    · exact spectrum_base_unsorted _ _ (Or.inr (Or.inr ⟨by simp; omega,
        by omega, by omega⟩))

private theorem spectrum_fourfold (cs : List (Fin 5)) (large : 4 ≤ cs.length) :
    4 * cs.length ∈ spectrumSums cs := by
  by_cases h : 6 ≤ cs.length
  · exact spectrum_interval cs h _ le_rfl (by omega)
  · rcases (show cs.length = 4 ∨ cs.length = 5 by omega) with h | h
    · exact spectrum_base_unsorted _ _ (Or.inl ⟨h, by omega⟩)
    · exact spectrum_base_unsorted _ _ (Or.inr (Or.inl ⟨h, by omega⟩))

private theorem choose_contributions {I : Type*} (spectrum : I → Finset ℕ) (visits : List I)
    (distinct : visits.Nodup) (t : ℕ) (feasible : t ∈ sumsOf spectrum visits) :
    ∃ n : I → ℕ, (∀ i ∈ visits, n i ∈ spectrum i) ∧
      (visits.map n).sum = t := by
  classical
  induction visits generalizing t with
  | nil => exact ⟨fun _ ↦ 0, by simp, (Finset.mem_singleton.mp feasible).symm⟩
  | cons i rest ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := spectrumSums_cons.mp feasible
    obtain ⟨n, hits, total⟩ := ih distinct.tail b hb
    let f (j : I) := if j = i then a else n j
    have off (j : I) (hj : j ∈ rest) : f j = n j :=
      if_neg (fun (eq : j = i) ↦ (List.nodup_cons.mp distinct).1 (eq ▸ hj))
    refine ⟨f, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simpa [f] using ha
      · rw [off j hj]
        exact hits j hj
    · have agree : rest.map f = rest.map n := List.map_congr_left off
      rw [List.map_cons, List.sum_cons, agree, total]
      simp [f]

/-- A simple quotient cycle of length `k ≥ 4` on the three small theta
shapes lifts to a simple cycle of length exactly `4*k`, using the specified
connectors at the specified physical ports. -/
theorem lift_simple_quotient_cycle_fourfold {V I : Type*} {G : SimpleGraph V}
    {T : I → Theta G} (M : G.Subgraph) (J : SimpleGraph I)
    (disjoint : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    {b : I} (Q : J.Walk b b) (cycle : Q.IsCycle) (large : 4 ≤ Q.length)
    (entry exit : I → V)
    (shapes : ∀ i ∈ Q.support.tail, ∃ (s : SmallShape) (order : Equiv.Perm (Fin 3)),
      ∀ a, ((T i).route (order a)).length = s.armLength a)
    (inside : ∀ i ∈ Q.support.tail, entry i ∈ (T i).vertices ∧ exit i ∈ (T i).vertices)
    (entryPort : ∀ i ∈ Q.support.tail, entry i ≠ (T i).left ∧ entry i ≠ (T i).right)
    (exitPort : ∀ i ∈ Q.support.tail, exit i ≠ (T i).left ∧ exit i ≠ (T i).right)
    (distinct : ∀ i ∈ Q.support.tail, entry i ≠ exit i)
    (connects : ∀ d ∈ Q.darts, M.Adj (exit d.fst) (entry d.snd)) :
    ∃ (routes : ∀ i, PortRoute (T i)),
      (∀ i ∈ Q.support.tail, (routes i).entry = entry i ∧ (routes i).exit = exit i) ∧
      (Q.support.tail.map fun i ↦ (routes i).walk.length + 1).sum = 4 * Q.length ∧
      ∃ (a : V) (C : G.Walk a a), C.IsCycle ∧ C.length = 4 * Q.length ∧
        C.support.tail = (Q.support.tail.map fun i ↦ (routes i).walk.support).flatten := by
  classical
  have localSpectrum (i : I) (hi : i ∈ Q.support.tail) :
      ∃ c : Fin 5, ∀ n ∈ basicSpectrum c,
        ∃ r : PortRoute (T i), r.entry = entry i ∧ r.exit = exit i ∧ r.walk.length + 1 = n := by
    obtain ⟨s, order, lengths⟩ := shapes i hi
    obtain ⟨u, hu, eu⟩ := s.port_has_label (T i) order lengths (inside i hi).1
      (entryPort i hi).1 (entryPort i hi).2
    obtain ⟨v, hv, ev⟩ := s.port_has_label (T i) order lengths (inside i hi).2
      (exitPort i hi).1 (exitPort i hi).2
    have ne : u ≠ v := fun eq ↦ distinct i hi (eu.symm.trans (eq ▸ ev))
    obtain ⟨c, subset⟩ := s.contains_basic_spectrum u v hu hv ne
    refine ⟨c, fun n hn ↦ ?_⟩
    obtain ⟨r, start, finish, len, _⟩ :=
      s.realize_contribution (T i) order lengths ne (subset n hn)
    exact ⟨r, start.trans eu, finish.trans ev, len⟩
  let cs (i : I) : Fin 5 := if hi : i ∈ Q.support.tail then (localSpectrum i hi).choose else 0
  have spec {i : I} (hi : i ∈ Q.support.tail) (n : ℕ) (hn : n ∈ basicSpectrum (cs i)) :
      ∃ r : PortRoute (T i), r.entry = entry i ∧ r.exit = exit i ∧ r.walk.length + 1 = n :=
    (localSpectrum i hi).choose_spec n (by simpa only [cs, dif_pos hi] using hn)
  have count : Q.support.tail.length = Q.length := by
    rw [← Q.map_snd_darts, List.length_map, Q.length_darts]
  have feasible : 4 * Q.length ∈ spectrumSums (Q.support.tail.map cs) := by
    simpa only [List.length_map, count] using spectrum_fourfold (Q.support.tail.map cs)
      (by simpa only [List.length_map, count] using large)
  have mappedSums (xs : List I) : sumsOf (basicSpectrum ∘ cs) xs =
      spectrumSums (xs.map cs) := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp only [List.map_cons, sumsOf, Function.comp_apply, ih]
  obtain ⟨n, hits, total⟩ := choose_contributions (basicSpectrum ∘ cs) Q.support.tail
    cycle.support_nodup _ (by simpa only [mappedSums] using feasible)
  let selected {i : I} (hi : i ∈ Q.support.tail) := spec hi (n i) (hits i hi)
  let routes (i : I) : PortRoute (T i) :=
    if hi : i ∈ Q.support.tail then (selected hi).choose
    else ⟨(T i).left, (T i).right, (T i).distinct, (T i).route 0, (T i).simple 0,
      fun v hv ↦ ⟨0, hv⟩⟩
  have realized {i : I} (hi : i ∈ Q.support.tail) :
      (routes i).entry = entry i ∧ (routes i).exit = exit i ∧
        (routes i).walk.length + 1 = n i := by
    have eq : routes i = (selected hi).choose := dif_pos hi
    rw [eq]
    exact (selected hi).choose_spec
  have inTail {i : I} (hi : i ∈ Q.support) : i ∈ Q.support.tail := by
    rw [Q.support_eq_cons] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Q.end_mem_tail_support cycle.not_nil
    · exact hi
  obtain ⟨a, C, simple, support, len⟩ := lift_simple_quotient_cycle M J disjoint routes Q cycle (by
    intro d hd
    rw [(realized (inTail (Q.dart_fst_mem_support_of_mem_darts hd))).2.1,
      (realized (inTail (Q.dart_snd_mem_support_of_mem_darts hd))).1]
    exact connects d hd)
  have sumLengths (xs : List I) (sub : ∀ i ∈ xs, i ∈ Q.support.tail) :
      (xs.map n).sum = xs.length + (xs.map fun i ↦ (routes i).walk.length).sum := by
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      have h := (realized (sub i (by simp))).2.2
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih (fun j hj ↦ sub j (List.mem_cons_of_mem _ hj))]
      omega
  have lengthFromRoutes := sumLengths Q.support.tail (fun _ h ↦ h)
  rw [count, total] at lengthFromRoutes
  have contributions : (Q.support.tail.map fun i ↦ (routes i).walk.length + 1).sum =
      4 * Q.length := by
    rw [List.map_congr_left (g := n) fun i hi ↦ (realized hi).2.2, total]
  exact ⟨routes, fun _ hi ↦ ⟨(realized hi).1, (realized hi).2.1⟩, contributions,
    a, C, simple, len.trans lengthFromRoutes.symm, support⟩

/-- The four allowed contribution sets for a compliant turn in §6.18. -/
def compliantSpectrum (i : Fin 4) : Finset ℕ :=
  ![{3, 4, 5, 6}, {2, 5, 6}, {3, 4, 6, 7}, {2, 6, 7}] i

private def compliantValues (i : Fin 4) : List ℕ :=
  ![[3, 4, 5, 6], [2, 5, 6], [3, 4, 6, 7], [2, 6, 7]] i

private theorem compliantValues_toFinset (i : Fin 4) :
    (compliantValues i).toFinset = compliantSpectrum i := by
  fin_cases i <;> decide

-- A bit at position t records whether t is a reachable sum.
private def shiftSums (bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: ns => (bits <<< n) ||| shiftSums bits ns

private theorem testBit_shiftSums (bits t : ℕ) (ns : List ℕ) :
    (shiftSums bits ns).testBit t = true ↔
      ∃ n ∈ ns, n ≤ t ∧ bits.testBit (t - n) = true := by
  induction ns with
  | nil => simp [shiftSums]
  | cons n ns ih =>
    simp only [shiftSums, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons, or_and_right, exists_or,
      exists_eq_left]

private def compliantSumBits (cs : List (Fin 4)) : ℕ :=
  cs.foldr (fun c bits ↦ shiftSums bits (compliantValues c)) 1

private theorem compliantSumBits_correct (cs : List (Fin 4)) (t : ℕ) :
    (compliantSumBits cs).testBit t = true ↔ t ∈ sumsOf compliantSpectrum cs := by
  induction cs generalizing t with
  | nil => simp [compliantSumBits, sumsOf, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | cons c cs ih =>
    change (shiftSums (compliantSumBits cs) (compliantValues c)).testBit t = true ↔ _
    rw [testBit_shiftSums, spectrumSums_cons]
    have mem (n : ℕ) : n ∈ compliantValues c ↔ n ∈ compliantSpectrum c := by
      rw [← compliantValues_toFinset, List.mem_toFinset]
    simp only [mem, ih]
    constructor
    · rintro ⟨n, hn, le, ht⟩
      exact ⟨n, hn, t - n, ht, by omega⟩
    · rintro ⟨n, hn, w, hw, rfl⟩
      exact ⟨n, hn, by omega, by simpa using hw⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem compliant_base :
    (orderedSpectra 12 (0 : Fin 4)).all (fun cs ↦
      let bits := compliantSumBits cs
      (List.range' 36 37).all bits.testBit) = true := by
  decide +kernel

private theorem compliant_step (c : Fin 4) (k t : ℕ) (large : 12 ≤ k)
    (lo : 3 * (k + 1) ≤ t) (hi : t ≤ 6 * (k + 1)) :
    ∃ v ∈ compliantSpectrum c, 3 * k + v ≤ t ∧ t ≤ 6 * k + v := by
  fin_cases c <;>
    first
    | change ∃ v ∈ ({3, 4, 5, 6} : Finset ℕ), _
    | change ∃ v ∈ ({2, 5, 6} : Finset ℕ), _
    | change ∃ v ∈ ({3, 4, 6, 7} : Finset ℕ), _
    | change ∃ v ∈ ({2, 6, 7} : Finset ℕ), _
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, or_and_right, exists_or, exists_eq_left]
    omega

/-- Any list of at least twelve compliant turns can realize every total between
three and six times the number of turns, inclusive. -/
theorem compliant_contributions_interval (cs : List (Fin 4)) (large : 12 ≤ cs.length)
    (t : ℕ) (lo : 3 * cs.length ≤ t) (hi : t ≤ 6 * cs.length) :
    ∃ ns : List ℕ, List.Forall₂ (fun c v ↦ v ∈ compliantSpectrum c) cs ns ∧ ns.sum = t := by
  apply (spectrumSums_realized compliantSpectrum cs t).mp
  induction cs generalizing t with
  | nil => simp at large
  | cons c cs ih =>
    simp only [List.length_cons] at large lo hi
    by_cases h : 12 ≤ cs.length
    · obtain ⟨v, hv, low, high⟩ := compliant_step c cs.length t h lo hi
      exact spectrumSums_cons.mpr ⟨v, hv, t - v, ih h (t - v) (by omega) (by omega), by omega⟩
    · let sorted := (c :: cs).mergeSort (fun a b ↦ decide (a ≤ b))
      have perm : sorted.Perm (c :: cs) := List.mergeSort_perm _ _
      have increasing : sorted.Pairwise (· ≤ ·) := by
        simpa [sorted] using (List.sorted_mergeSort' (r := (· ≤ ·)) (c :: cs))
      have len : sorted.length = 12 := by simp only [perm.length_eq, List.length_cons]; omega
      have mem := mem_orderedSpectra sorted 0 increasing (fun i _ ↦ Fin.zero_le i)
      rw [len] at mem
      have ht : t ∈ List.range' 36 37 := by
        rw [List.mem_range']
        exact ⟨t - 36, by omega, by omega⟩
      exact sumsOf_perm compliantSpectrum perm ((compliantSumBits_correct sorted t).mp
        (List.all_eq_true.mp (List.all_eq_true.mp compliant_base sorted mem) t ht))

/-- A physical port is a theta vertex other than either pole. -/
def IsPort {V : Type*} {G : SimpleGraph V} (T : Theta G) (v : V) : Prop :=
  v ∈ T.vertices ∧ v ≠ T.left ∧ v ≠ T.right

/-- One of the four compliant spectra is available between the two ports.
Each contribution counts the internal path and one connector edge. -/
def IsCompliantTurn {V : Type*} {G : SimpleGraph V} (T : Theta G) (x y : V) : Prop :=
  T.IsPort x ∧ T.IsPort y ∧ x ≠ y ∧
    ∃ i : Fin 4, ∀ n ∈ compliantSpectrum i, ∃ r : PortRoute T,
      r.entry = x ∧ r.exit = y ∧ r.walk.length + 1 = n ∧
        ∀ e ∈ r.walk.edges, ∃ j, e ∈ (T.route j).edges

namespace SmallShape

private theorem two_compliant_entries (s : SmallShape) (u : Fin s.order) (hu : 2 ≤ u.val) :
    ∃ v w : Fin s.order, 2 ≤ v.val ∧ 2 ≤ w.val ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (∃ i : Fin 4, ∀ n ∈ compliantSpectrum i, n ∈ s.contributions u v) ∧
      (∃ i : Fin 4, ∀ n ∈ compliantSpectrum i, n ∈ s.contributions u w) := by
  cases s <;> revert hu u <;> decide

private theorem label_isPort {V : Type*} {G : SimpleGraph V} (s : SmallShape) (T : Theta G)
    (order : Equiv.Perm (Fin 3)) (lengths : ∀ i, (T.route (order i)).length = s.armLength i)
    (v : Fin s.order) (hv : 2 ≤ v.val) : T.IsPort (s.label T order v) := by
  have bounds := s.address_bounds v
  unfold IsPort label
  cases h : s.address v with
  | left =>
    rw [h] at bounds
    exact (by omega)
  | right =>
    rw [h] at bounds
    exact (by omega)
  | inner i k =>
    rw [h] at bounds
    let p := T.route (order i)
    have lt : k < p.length := by simpa only [p, lengths] using bounds.2
    refine ⟨⟨order i, p.getVert_mem_support k⟩, ?_, ?_⟩
    · intro eq
      have zero := (T.simple (order i)).getVert_injOn (show k ≤ p.length by omega)
        (show 0 ≤ p.length by omega) (eq.trans p.getVert_zero.symm)
      omega
    · intro eq
      have last := (T.simple (order i)).getVert_injOn (show k ≤ p.length by omega)
        (show p.length ≤ p.length by omega) (eq.trans p.getVert_length.symm)
      omega

/-- Each actual entry port in an ordered original theta shape has two
distinct compliant exits, with route witnesses for every listed length. -/
theorem two_compliant_exits {V : Type*} {G : SimpleGraph V} (s : SmallShape) (T : Theta G)
    (order : Equiv.Perm (Fin 3)) (lengths : ∀ i, (T.route (order i)).length = s.armLength i)
    {x : V} (port : T.IsPort x) :
    ∃ y z, y ≠ z ∧ T.IsCompliantTurn x y ∧ T.IsCompliantTurn x z := by
  obtain ⟨u, hu, start⟩ := s.port_has_label T order lengths port.1 port.2.1 port.2.2
  obtain ⟨v, w, hv, hw, uv, uw, vw, cv, cw⟩ := s.two_compliant_entries u hu
  have injective := s.label_injective T order lengths
  have turn (a : Fin s.order) (ha : 2 ≤ a.val) (ne : u ≠ a)
      (compliant : ∃ i : Fin 4, ∀ n ∈ compliantSpectrum i, n ∈ s.contributions u a) :
      T.IsCompliantTurn x (s.label T order a) := by
    obtain ⟨i, hi⟩ := compliant
    refine ⟨port, s.label_isPort T order lengths a ha,
      fun eq ↦ injective.ne ne (start.trans eq), i, fun n hn ↦ ?_⟩
    obtain ⟨r, entry, exit, len, edges⟩ := s.realize_contribution T order lengths ne (hi n hn)
    exact ⟨r, entry.trans start, exit, len, edges⟩
  exact ⟨_, _, injective.ne vw, turn v hv uv cv, turn w hw uw cw⟩

end SmallShape

/-- Every port of a theta on at most seven vertices in a four-cycle-free
graph has two distinct compliant exits. -/
theorem two_compliant_exits {V : Type*} {G : SimpleGraph V} (T : Theta G)
    (small : T.vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4)
    {x : V} (port : T.IsPort x) :
    ∃ y z, y ≠ z ∧ T.IsCompliantTurn x y ∧ T.IsCompliantTurn x z := by
  obtain ⟨s, order, lengths⟩ := T.exists_ordered_small_shape small noFour
  exact s.two_compliant_exits T order lengths port

/-- A small theta in a four-cycle-free graph has a port outside any two
specified vertices. -/
theorem exists_port_avoiding_two {V : Type*} {G : SimpleGraph V} (T : Theta G)
    (small : T.vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4) (a b : V) :
    ∃ x, T.IsPort x ∧ x ≠ a ∧ x ≠ b := by
  obtain ⟨s, order, lengths⟩ := T.exists_ordered_small_shape small noFour
  have labels : ∃ (i j k : Fin s.order), 2 ≤ i.val ∧ 2 ≤ j.val ∧ 2 ≤ k.val ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    cases s <;> decide
  obtain ⟨i, j, k, hi, hj, hk, ij, ik, jk⟩ := labels
  let label := s.label T order
  have inj := s.label_injective T order lengths
  have available : (label i ≠ a ∧ label i ≠ b) ∨ (label j ≠ a ∧ label j ≠ b) ∨
      (label k ≠ a ∧ label k ≠ b) := by
    have differentIJ := inj.ne ij
    have differentIK := inj.ne ik
    have differentJK := inj.ne jk
    change label i ≠ label j at differentIJ
    change label i ≠ label k at differentIK
    change label j ≠ label k at differentJK
    grind
  rcases available with h | h | h
  · exact ⟨label i, s.label_isPort T order lengths i hi, h⟩
  · exact ⟨label j, s.label_isPort T order lengths j hj, h⟩
  · exact ⟨label k, s.label_isPort T order lengths k hk, h⟩

/-- Any actual turn in an original small theta supplies two lengths sufficient
for closing a long compliant quotient cycle. -/
theorem closing_port_contributions {V : Type*} {G : SimpleGraph V} (T : Theta G)
    (small : T.vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4)
    {x y : V} (entryPort : T.IsPort x) (exitPort : T.IsPort y) (ne : x ≠ y) :
    ∃ a b : ℕ, a ≤ 4 ∧ 5 ≤ b ∧ b ≤ 7 ∧
      ∀ n ∈ ({a, b} : Finset ℕ), ∃ r : PortRoute T,
        r.entry = x ∧ r.exit = y ∧ r.walk.length + 1 = n := by
  obtain ⟨s, _, u, v, _, hu, hv, different, _, _, _, realize⟩ :=
    T.port_pair_contributions small noFour entryPort.1 exitPort.1
      entryPort.2.1 entryPort.2.2 exitPort.2.1 exitPort.2.2 ne
  obtain ⟨i, subset⟩ := s.contains_basic_spectrum u v hu hv different
  have bounds (i : Fin 5) : ∃ (a : Fin 5) (b : Fin 8), 5 ≤ b.val ∧
      a.val ∈ basicSpectrum i ∧ b.val ∈ basicSpectrum i := by
    revert i
    decide
  obtain ⟨a, b, high, ha, hb⟩ := bounds i
  refine ⟨a.val, b.val, by omega, high, by omega, fun n hn ↦ ?_⟩
  have hm : n ∈ basicSpectrum i := by
    rcases (show n = a.val ∨ n = b.val by simpa using hn) with rfl | rfl
    · exact ha
    · exact hb
  obtain ⟨r, start, finish, len, _⟩ := realize n (subset n hm)
  exact ⟨r, start, finish, len⟩

private theorem power_in_closing_interval (k : ℕ) (large : 13 ≤ k) :
    ∃ e ≥ 2, 3 * k + 1 ≤ 2 ^ e ∧ 2 ^ e ≤ 6 * k - 1 := by
  let e := Nat.log 2 (3 * k)
  have exponent : 2 ≤ e :=
    Nat.le_log_of_pow_le Nat.one_lt_two (show 2 ^ 2 ≤ 3 * k by omega)
  have below : 2 ^ e ≤ 3 * k := Nat.pow_log_le_self _ (by omega)
  have ne : 2 ^ e ≠ 3 * k := by
    intro eq
    have dvd : 3 ∣ 2 ^ e := by rw [eq]; exact ⟨k, rfl⟩
    exact (by decide : ¬ 3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow dvd)
  have above : 3 * k < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  refine ⟨e + 1, by omega, by omega, ?_⟩
  rw [pow_succ]
  omega

/-- A quotient cycle with twelve or more compliant turns and one closing
turn lifts through the specified connectors to a power-of-two cycle. The
cyclic list records actual turns and does not require a simple quotient graph.
Route witnesses may use edges absorbed into a component. -/
theorem lift_long_compliant_quotient_cycle {V I : Type*} {G : SimpleGraph V}
    {T : I → Theta G} (M : G.Subgraph)
    (disjoint : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (closing : I) (visits : List I) (distinct : (closing :: visits).Nodup)
    (large : 12 ≤ visits.length) (entry exit : I → V)
    (turns : ∀ i ∈ visits, ∃ c : Fin 4, ∀ n ∈ compliantSpectrum c,
      ∃ r : PortRoute (T i), r.entry = entry i ∧ r.exit = exit i ∧ r.walk.length + 1 = n)
    (a b : ℕ) (low : a ≤ 4) (high : 5 ≤ b) (cap : b ≤ 7)
    (closeRoutes : ∀ n ∈ ({a, b} : Finset ℕ), ∃ r : PortRoute (T closing),
      r.entry = entry closing ∧ r.exit = exit closing ∧ r.walk.length + 1 = n)
    (joins : (closing :: visits).IsChain fun i j ↦ M.Adj (exit i) (entry j))
    (wrap : ∀ i ∈ (closing :: visits).getLast?, M.Adj (exit i) (entry closing)) :
    ∃ e ≥ 2, 3 * (visits.length + 1) + 1 ≤ 2 ^ e ∧
      2 ^ e ≤ 6 * (visits.length + 1) - 1 ∧ HasCycleLength G (2 ^ e) := by
  classical
  let cycle := closing :: visits
  have notMem : closing ∉ visits := (List.nodup_cons.mp distinct).1
  let kind (i : I) : Fin 4 := if hi : i ∈ visits then (turns i hi).choose else 0
  let spectrum (i : I) : Finset ℕ :=
    if i = closing then {a, b} else compliantSpectrum (kind i)
  have closingSpec : spectrum closing = {a, b} := if_pos rfl
  have otherSpec (i : I) (hi : i ∈ visits) : spectrum i = compliantSpectrum (kind i) :=
    if_neg (fun (eq : i = closing) ↦ notMem (eq ▸ hi))
  obtain ⟨e, exp, lo, hi⟩ := power_in_closing_interval (visits.length + 1) (by omega)
  let t := 2 ^ e
  change 3 * (visits.length + 1) + 1 ≤ t at lo
  change t ≤ 6 * (visits.length + 1) - 1 at hi
  have shift : ∃ v ∈ ({a, b} : Finset ℕ),
      3 * visits.length + v ≤ t ∧ t ≤ 6 * visits.length + v := by
    by_cases h : t ≤ 6 * visits.length + a
    · exact ⟨a, by simp, by omega, h⟩
    · exact ⟨b, by simp, by omega, by omega⟩
  obtain ⟨v, hv, lower, upper⟩ := shift
  have sum (xs : List I) (sub : ∀ i ∈ xs, i ∈ visits) :
      sumsOf spectrum xs = sumsOf compliantSpectrum (xs.map kind) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [sumsOf, List.map_cons, otherSpec i (sub i (by simp)),
        ih fun j hj ↦ sub j (List.mem_cons_of_mem _ hj)]
  have feasible : t ∈ sumsOf spectrum cycle := by
    apply spectrumSums_cons.mpr
    refine ⟨v, closingSpec ▸ hv, t - v, ?_, by omega⟩
    rw [sum visits (fun _ h ↦ h)]
    apply (spectrumSums_realized compliantSpectrum _ _).mpr
    apply compliant_contributions_interval
    · simpa using large
    · simp only [List.length_map]; omega
    · simp only [List.length_map]; omega
  obtain ⟨n, chosen, total⟩ := choose_contributions spectrum cycle distinct t feasible
  have realize (i : I) (hi : i ∈ cycle) : ∃ r : PortRoute (T i),
      r.entry = entry i ∧ r.exit = exit i ∧ r.walk.length + 1 = n i := by
    have hn := chosen i hi
    rcases List.mem_cons.mp hi with rfl | inside
    · exact closeRoutes (n i) (closingSpec ▸ hn)
    · rw [otherSpec i inside] at hn
      exact (turns i inside).choose_spec (n i)
        (by simpa only [kind, dif_pos inside] using hn)
  let route (i : I) : PortRoute (T i) :=
    if h : i ∈ cycle then (realize i h).choose
    else ⟨(T i).left, (T i).right, (T i).distinct, (T i).route 0, (T i).simple 0,
      fun x hx ↦ ⟨0, hx⟩⟩
  have realized (i : I) (h : i ∈ cycle) : (route i).entry = entry i ∧
      (route i).exit = exit i ∧ (route i).walk.length + 1 = n i := by
    have eq : route i = (realize i h).choose := dif_pos h
    rw [eq]
    exact (realize i h).choose_spec
  let step (i : I) : Σ i, PortRoute (T i) := ⟨i, route i⟩
  have chain : (cycle.map step).IsChain fun r s ↦ M.Adj r.2.exit s.2.entry := by
    -- Restrict the edge transport to vertices in the cycle.
    have transport (xs : List I) (sub : ∀ i ∈ xs, i ∈ cycle)
        (chain : xs.IsChain fun i j ↦ M.Adj (exit i) (entry j)) :
        (xs.map step).IsChain fun r s ↦ M.Adj r.2.exit s.2.entry := by
      induction xs with
      | nil => simp
      | cons i xs ih =>
        rw [List.map_cons, List.isChain_cons']
        refine ⟨?_, ih (fun j hj ↦ sub j (List.mem_cons_of_mem _ hj))
          (List.isChain_cons'.mp chain).2⟩
        intro r hr
        rw [List.head?_map, Option.mem_map] at hr
        obtain ⟨j, hj, rfl⟩ := hr
        change M.Adj (route i).exit (route j).entry
        rw [(realized i (sub i (by simp))).2.1,
          (realized j (sub j (List.mem_cons_of_mem _ (List.mem_of_mem_head? hj)))).1]
        exact (List.isChain_cons'.mp chain).1 j hj
    exact transport cycle (fun _ h ↦ h) joins
  obtain ⟨x, C, simple, _, len⟩ := lift_quotient_cycle_of_port_routes M disjoint
    (cycle.map step) (by simpa [List.map_map, step, Function.comp_def, cycle] using distinct)
    (by simp [cycle]; omega) chain (by
      intro r hr s hs
      rw [List.getLast?_map, Option.mem_map] at hr
      obtain ⟨i, hm, rfl⟩ := hr
      have eq : s = step closing := by simpa [cycle, eq_comm] using hs
      subst s
      change M.Adj (route i).exit (route closing).entry
      rw [(realized i (List.mem_of_mem_getLast? hm)).2.1, (realized closing (by simp [cycle])).1]
      exact wrap i hm)
  have counted (xs : List I) (sub : ∀ i ∈ xs, i ∈ cycle) :
      xs.length + ((xs.map step).map fun r ↦ r.2.walk.length).sum = (xs.map n).sum := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have hlen := (realized i (sub i (by simp))).2.2
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      change _ + ((route i).walk.length + _) = _
      have rest := ih (fun j hj ↦ sub j (List.mem_cons_of_mem _ hj))
      omega
  rw [List.length_map, counted cycle (fun _ h ↦ h), total] at len
  exact ⟨e, exp, lo, hi, x, C, simple, len⟩

namespace SmallShape

/-- The new port pairs not ruled out by a four-cycle using the original arms. -/
def Absorbable (s : SmallShape) (a b : Fin s.order) : Prop :=
  s ≠ .arms124 ∧
    (min a.val b.val, max a.val b.val) ∈ ([(3, 5), (4, 6)] : List (ℕ × ℕ))

instance (s : SmallShape) (a b : Fin s.order) : Decidable (s.Absorbable a b) := by
  unfold Absorbable
  infer_instance

/-- A labelled port left over after absorbing the edge `ab`. -/
def Remaining (s : SmallShape) (a b u : Fin s.order) : Prop := 2 ≤ u.val ∧ u ≠ a ∧ u ≠ b

instance (s : SmallShape) (a b u : Fin s.order) : Decidable (s.Remaining a b u) := by
  unfold Remaining
  infer_instance

private def absorbedStep (s : SmallShape) (a b x y : Fin s.order) : Prop :=
  s.step x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private instance (s : SmallShape) (a b : Fin s.order) : DecidableRel (s.absorbedStep a b) :=
  fun x y ↦ by unfold absorbedStep; infer_instance

/-- Contribution table for the three remaining ports, in either orientation.
In shape 125, the exceptional pair joins label 2 to the middle of the added chord. -/
def absorbedContributions (s : SmallShape) (a b u v : Fin s.order) : Finset ℕ :=
  if s = .arms125 ∧ min u.val v.val = 2 ∧ max u.val v.val = min a.val b.val + 1
  then {4, 5, 6, 7} else {3, 4, 5, 6, 7}

private def absorbedValid (s : SmallShape) (a b u v : Fin s.order)
    (p : List (Fin s.order)) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ p.Nodup ∧ p.IsChain (s.absorbedStep a b)

private instance (s : SmallShape) (a b u v : Fin s.order) (p : List (Fin s.order)) :
    Decidable (s.absorbedValid a b u v p) := by unfold absorbedValid; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem absorbed_table_checked (s : SmallShape) (a b u v : Fin s.order)
    (chord : s.Absorbable a b) (hu : s.Remaining a b u) (hv : s.Remaining a b v)
    (ne : u ≠ v) :
    ((s.paths (s.absorbedStep a b) v s.order [u]).map List.length).toFinset =
      s.absorbedContributions a b u v ∧
    ∀ p ∈ s.paths (s.absorbedStep a b) v s.order [u], s.absorbedValid a b u v p := by
  cases s <;> revert ne hv hu chord v u b a <;> decide +kernel

private theorem paths_complete (s : SmallShape) (R : Fin s.order → Fin s.order → Prop)
    [DecidableRel R] (finish : Fin s.order) (tail seen : List (Fin s.order))
    (current : Fin s.order) (fuel : ℕ) (room : tail.length < fuel)
    (last : (current :: tail).getLast? = some finish) (chain : (current :: tail).IsChain R)
    (nodup : (seen.reverse ++ current :: tail).Nodup) :
    seen.reverse ++ current :: tail ∈ s.paths R finish fuel (current :: seen) := by
  induction tail generalizing seen current fuel with
  | nil =>
    have eq : current = finish := by simpa using last
    cases fuel with
    | zero => simp at room
    | succ fuel => simp [paths, eq, List.reverse_cons]
  | cons next tail ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have hlast : (next :: tail).getLast? = some finish := by simpa using last
      have different : current ≠ finish := fun eq ↦
        (List.nodup_cons.mp nodup.of_append_right).1
          (eq ▸ List.mem_of_mem_getLast? (by simp [hlast]))
      have fresh : next ∉ current :: seen := by
        rcases List.nodup_cons.mp nodup.of_append_right with ⟨hhead, _⟩
        intro mem
        rcases List.mem_cons.mp mem with eq | old
        · exact hhead (eq ▸ List.mem_cons_self)
        · exact (List.disjoint_of_nodup_append nodup) (by simpa using old) (by simp)
      obtain ⟨edge, rest⟩ := List.isChain_cons_cons.mp chain
      simp only [paths, if_neg different, List.mem_flatMap]
      refine ⟨next, List.mem_finRange next, ?_⟩
      rw [if_pos ⟨edge, fresh⟩]
      have prefixEq : (current :: seen).reverse ++ next :: tail =
          seen.reverse ++ current :: next :: tail := by simp [List.reverse_cons, List.append_assoc]
      rw [← prefixEq]
      exact ih (current :: seen) next fuel (by simpa using room) hlast rest
        (by rw [prefixEq]; exact nodup)

/-- Join any pair of remaining ports by a path for each tabulated contribution,
using only the original arms and the chosen absorbed edge. -/
theorem realize_absorbed_contribution {V : Type*} {G : SimpleGraph V} (s : SmallShape)
    (T : Theta G) (order : Equiv.Perm (Fin 3))
    (lengths : ∀ i, (T.route (order i)).length = s.armLength i)
    {a b u v : Fin s.order} (chord : s.Absorbable a b)
    (edge : G.Adj (s.label T order a) (s.label T order b))
    (hu : s.Remaining a b u) (hv : s.Remaining a b v) (ne : u ≠ v)
    {n : ℕ} (listed : n ∈ s.absorbedContributions a b u v) :
    ∃ r : PortRoute T, r.entry = s.label T order u ∧ r.exit = s.label T order v ∧
      r.walk.length + 1 = n ∧
        ∀ e ∈ r.walk.edges, e = s(s.label T order a, s.label T order b) ∨
          ∃ i, e ∈ (T.route i).edges := by
  obtain ⟨table, valid⟩ := s.absorbed_table_checked a b u v chord hu hv ne
  rw [← table, List.mem_toFinset, List.mem_map] at listed
  obtain ⟨p, hp, len⟩ := listed
  obtain ⟨start, finish, nodup, chain⟩ := valid p hp
  let U : G.Subgraph := (⨆ i, (T.route i).toSubgraph) ⊔ G.subgraphOfAdj edge
  have step {x y : Fin s.order} (h : s.absorbedStep a b x y) :
      U.Adj (s.label T order x) (s.label T order y) := by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Subgraph.sup_adj.mpr (.inl (s.step_armAdj T order lengths h))
    · exact Subgraph.sup_adj.mpr (.inr (by simp [subgraphOfAdj_adj]))
    · exact U.symm (Subgraph.sup_adj.mpr (.inr (by simp [subgraphOfAdj_adj])))
  obtain ⟨r, entry, exit, hlen, edges⟩ :=
    s.realize_label_path T order lengths U _ step ne start finish nodup chain
  refine ⟨r, entry, exit, hlen.trans len, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | h x y =>
    rcases Subgraph.sup_adj.mp (Subgraph.mem_edgeSet.mp (edges _ he)) with old | added
    · obtain ⟨i, hi⟩ := Subgraph.iSup_adj.mp old
      exact Or.inr ⟨i, (T.route i).mem_edges_toSubgraph.mp (Subgraph.mem_edgeSet.mpr hi)⟩
    · exact Or.inl (by simpa [subgraphOfAdj_adj, eq_comm] using added)

/-- The absorbed table is exact for paths using only the original arm edges
and the absorbed edge. Other edges in the ambient graph are immaterial. -/
theorem absorbed_contribution_iff {V : Type*} {G : SimpleGraph V} (s : SmallShape)
    (T : Theta G) (order : Equiv.Perm (Fin 3))
    (lengths : ∀ i, (T.route (order i)).length = s.armLength i)
    {a b u v : Fin s.order} (chord : s.Absorbable a b)
    (edge : G.Adj (s.label T order a) (s.label T order b))
    (hu : s.Remaining a b u) (hv : s.Remaining a b v) (ne : u ≠ v) (n : ℕ) :
    n ∈ s.absorbedContributions a b u v ↔
      ∃ r : PortRoute T, r.entry = s.label T order u ∧ r.exit = s.label T order v ∧
        r.walk.length + 1 = n ∧
          ∀ e ∈ r.walk.edges, e = s(s.label T order a, s.label T order b) ∨
            ∃ i, e ∈ (T.route i).edges := by
  refine ⟨s.realize_absorbed_contribution T order lengths chord edge hu hv ne, ?_⟩
  rintro ⟨r, entry, exit, len, edges⟩
  let label := s.label T order
  have inj := s.label_injective T order lengths
  have cover {x : V} (hx : x ∈ T.vertices) : ∃ i, label i = x := by
    obtain ⟨j, hj⟩ := hx
    let i := order.symm j
    have hq : x ∈ (T.route (order i)).support := by simpa [i] using hj
    obtain ⟨k, eq, bound⟩ := Walk.mem_support_iff_exists_getVert.mp hq
    rw [lengths] at bound
    exact ⟨s.atPosition i k, (s.label_atPosition T order lengths i k bound).trans eq⟩
  let allowed (e : Sym2 V) := e = s(label a, label b) ∨ ∃ i, e ∈ (T.route i).edges
  have reflect {x y : Fin s.order} (h : allowed s(label x, label y)) :
      s.absorbedStep a b x y := by
    rcases h with h | ⟨j, hj⟩
    · rcases Sym2.eq_iff.mp h with h | h
      · exact Or.inr (Or.inl ⟨inj h.1, inj h.2⟩)
      · exact Or.inr (Or.inr ⟨inj h.1, inj h.2⟩)
    · left
      let i := order.symm j
      have he : s(label x, label y) ∈ (T.route (order i)).edges := by simpa [i] using hj
      obtain ⟨k, eq, bound⟩ := (T.route (order i)).toSubgraph_adj_iff.mp
        (Subgraph.mem_edgeSet.mp ((T.route (order i)).mem_edges_toSubgraph.mpr he))
      rw [lengths] at bound
      rw [← s.label_atPosition T order lengths i k (Nat.le_of_lt bound),
        ← s.label_atPosition T order lengths i (k + 1) bound] at eq
      rcases Sym2.eq_iff.mp eq with h | h
      · exact ⟨i, ⟨k, bound⟩, Or.inl ⟨(inj h.1).symm, (inj h.2).symm⟩⟩
      · exact ⟨i, ⟨k, bound⟩, Or.inr ⟨(inj h.1).symm, (inj h.2).symm⟩⟩
  have lift {x y : V} (q : G.Walk x y) (inside : ∀ w ∈ q.support, w ∈ T.vertices)
      (hedges : ∀ e ∈ q.edges, allowed e)
      (i j : Fin s.order) (start : label i = x) (finish : label j = y) :
      ∃ p : List (Fin s.order), p.head? = some i ∧ p.getLast? = some j ∧
        p.map label = q.support ∧ p.IsChain (s.absorbedStep a b) := by
    induction q generalizing i j with
    | nil =>
      have eq := inj (start.trans finish.symm)
      subst j
      exact ⟨[i], rfl, rfl, by simp [start], by simp⟩
    | @cons x z y adj q ih =>
      obtain ⟨k, ek⟩ := cover (inside z (by simp [Walk.support_cons]))
      obtain ⟨p, hhead, hlast, mapped, chain⟩ := ih
        (fun w hw ↦ inside w (by simp [Walk.support_cons, hw]))
        (fun e he ↦ hedges e (by simp [he])) k j ek finish
      have step : s.absorbedStep a b i k := reflect (by
        rw [start, ek]
        exact hedges s(x, z) (by simp))
      refine ⟨i :: p, rfl, ?_, by simp [mapped, Walk.support_cons, start], ?_⟩
      · cases p with
        | nil => simp at hhead
        | cons l ls => simpa using hlast
      · exact List.isChain_cons'.mpr ⟨by simp [hhead, step], chain⟩
  obtain ⟨p, start, finish, mapped, chain⟩ :=
    lift r.walk r.inside edges u v entry.symm exit.symm
  have nodup : p.Nodup := List.Nodup.of_map label (by rw [mapped]; exact r.simple.support_nodup)
  have bound : p.length ≤ s.order := by simpa using nodup.length_le_card
  have hlen : p.length = n := by
    have h := congrArg List.length mapped
    rw [List.length_map, Walk.length_support] at h
    exact h.trans len
  have member : p ∈ s.paths (s.absorbedStep a b) v s.order [u] := by
    cases p with
    | nil => simp at start
    | cons i tail =>
      have eq : i = u := by simpa using start
      subst i
      exact s.paths_complete _ v tail [] u s.order (by simpa using bound) finish chain nodup
  rw [← (s.absorbed_table_checked a b u v chord hu hv ne).1, List.mem_toFinset, List.mem_map]
  exact ⟨p, member, hlen⟩

private theorem classify_chord (s : SmallShape) (a b : Fin s.order)
    (ha : 2 ≤ a.val) (hb : 2 ≤ b.val) (ne : a ≠ b) :
    s.step a b ∨ 4 ∈ s.contributions a b ∨ s.Absorbable a b := by
  cases s <;> revert ne hb ha b a <;> decide

private theorem absorbed_exit (s : SmallShape) (a b u : Fin s.order)
    (chord : s.Absorbable a b) (hu : s.Remaining a b u) :
    ∃ v : Fin s.order, s.Remaining a b v ∧ u ≠ v ∧
      ∀ n ∈ compliantSpectrum 0, n ∈ s.absorbedContributions a b u v := by
  cases s <;> revert hu chord u b a <;> decide

end SmallShape

/-- A port that was not used by the absorbed edge. -/
def IsRemainingPort {V : Type*} {G : SimpleGraph V} (T : Theta G) (a b x : V) : Prop :=
  T.IsPort x ∧ x ≠ a ∧ x ≠ b

private theorem SmallShape.remainingPort_has_label {V : Type*} {G : SimpleGraph V}
    (s : SmallShape) (T : Theta G) (order : Equiv.Perm (Fin 3))
    (lengths : ∀ i, (T.route (order i)).length = s.armLength i)
    {a b x : V} {i j : Fin s.order} (ea : s.label T order i = a)
    (eb : s.label T order j = b) (hx : T.IsRemainingPort a b x) :
    ∃ u, s.Remaining i j u ∧ s.label T order u = x := by
  obtain ⟨u, hu, ex⟩ := s.port_has_label T order lengths hx.1.1 hx.1.2.1 hx.1.2.2
  exact ⟨u, ⟨hu, fun h ↦ hx.2.1 (ex.symm.trans (h ▸ ea)),
    fun h ↦ hx.2.2 (ex.symm.trans (h ▸ eb))⟩, ex⟩

/-- A new same-theta edge in a four-cycle-free graph must be one of the
four absorbable chords in the local table. -/
theorem absorbable_edge_labels {V : Type*} {G : SimpleGraph V} (T : Theta G)
    (small : T.vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4)
    {a b : V} (ha : T.IsPort a) (hb : T.IsPort b) (edge : G.Adj a b)
    (newEdge : ∀ i, s(a, b) ∉ (T.route i).edges) :
    ∃ (s : SmallShape) (order : Equiv.Perm (Fin 3)) (i j : Fin s.order),
      (∀ k, (T.route (order k)).length = s.armLength k) ∧
        s.label T order i = a ∧ s.label T order j = b ∧ s.Absorbable i j := by
  obtain ⟨s, order, i, j, lengths, hi, hj, ne, ea, eb, _, realize⟩ :=
    T.port_pair_contributions small noFour ha.1 hb.1 ha.2.1 ha.2.2 hb.2.1 hb.2.2 edge.ne
  rcases s.classify_chord i j hi hj ne with arm | four | chord
  · have h := s.step_armAdj T order lengths arm
    rw [ea, eb] at h
    obtain ⟨k, hk⟩ := Subgraph.iSup_adj.mp h
    exact (newEdge k ((T.route k).mem_edges_toSubgraph.mp (Subgraph.mem_edgeSet.mpr hk))).elim
  · obtain ⟨r, entry, exit, len, edges⟩ := realize 4 four
    have back : G.Adj r.exit r.entry := by simpa only [entry, exit] using edge.symm
    have fresh : s(r.exit, r.entry) ∉ r.walk.edges := by
      intro he
      obtain ⟨k, hk⟩ := edges _ he
      rw [entry, exit, Sym2.eq_swap] at hk
      exact newEdge k hk
    exact (noFour ⟨r.exit, .cons back r.walk, (Walk.cons_isCycle_iff _ _).mpr
      ⟨r.simple, fresh⟩, len⟩).elim
  · exact ⟨s, order, i, j, lengths, ea, eb, chord⟩

/-- A second new edge on two leftover ports closes a four-cycle, via the
contribution `4` in every row of the absorbed table. -/
theorem four_cycle_of_second_absorbed_edge {V : Type*} {G : SimpleGraph V} (T : Theta G)
    (small : T.vertices.ncard ≤ 7) {a b x y : V}
    (ha : T.IsPort a) (hb : T.IsPort b) (edge : G.Adj a b)
    (newEdge : ∀ i, s(a, b) ∉ (T.route i).edges)
    (hx : T.IsRemainingPort a b x) (hy : T.IsRemainingPort a b y)
    (second : G.Adj x y) (newSecond : ∀ i, s(x, y) ∉ (T.route i).edges) :
    HasCycleLength G 4 := by
  by_contra noFour
  obtain ⟨s, order, i, j, lengths, ea, eb, chord⟩ :=
    T.absorbable_edge_labels small noFour ha hb edge newEdge
  obtain ⟨u, hu, ex⟩ := s.remainingPort_has_label T order lengths ea eb hx
  obtain ⟨v, hv, ey⟩ := s.remainingPort_has_label T order lengths ea eb hy
  have ne : u ≠ v := fun h ↦ second.ne (ex.symm.trans (h ▸ ey))
  have four : 4 ∈ s.absorbedContributions i j u v := by
    unfold SmallShape.absorbedContributions
    split <;> simp
  obtain ⟨r, entry, exit, len, edges⟩ := s.realize_absorbed_contribution T order lengths chord
    (by simpa only [ea, eb] using edge) hu hv ne four
  have back : G.Adj r.exit r.entry := by simpa only [entry, exit, ex, ey] using second.symm
  have fresh : s(r.exit, r.entry) ∉ r.walk.edges := by
    intro he
    rcases edges _ he with eq | ⟨k, hk⟩
    · rw [entry, exit, ex, ey, ea, eb] at eq
      rcases Sym2.eq_iff.mp eq with h | h
      · exact hx.2.2 h.2
      · exact hx.2.1 h.2
    · rw [entry, exit, ex, ey, Sym2.eq_swap] at hk
      exact newSecond k hk
  exact noFour ⟨r.exit, .cons back r.walk, (Walk.cons_isCycle_iff _ _).mpr
    ⟨r.simple, fresh⟩, len⟩

/-- Every remaining entry port has a remaining exit giving the complete
compliant spectrum `3456`, realized by actual simple routes after absorption. -/
theorem absorbed_compliant_exit {V : Type*} {G : SimpleGraph V} (T : Theta G)
    (small : T.vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4)
    {a b x : V} (ha : T.IsPort a) (hb : T.IsPort b) (edge : G.Adj a b)
    (newEdge : ∀ i, s(a, b) ∉ (T.route i).edges) (hx : T.IsRemainingPort a b x) :
    ∃ y, T.IsRemainingPort a b y ∧ x ≠ y ∧
      ∀ n ∈ compliantSpectrum 0, ∃ r : PortRoute T,
        r.entry = x ∧ r.exit = y ∧ r.walk.length + 1 = n ∧
          ∀ e ∈ r.walk.edges, e = s(a, b) ∨ ∃ i, e ∈ (T.route i).edges := by
  obtain ⟨s, order, i, j, lengths, ea, eb, chord⟩ :=
    T.absorbable_edge_labels small noFour ha hb edge newEdge
  obtain ⟨u, remain, ex⟩ := s.remainingPort_has_label T order lengths ea eb hx
  obtain ⟨v, hv, ne, subset⟩ := s.absorbed_exit i j u chord remain
  have inj := s.label_injective T order lengths
  refine ⟨s.label T order v, ⟨s.label_isPort T order lengths v hv.1,
    fun h ↦ hv.2.1 (inj (h.trans ea.symm)), fun h ↦ hv.2.2 (inj (h.trans eb.symm))⟩,
    fun h ↦ ne (inj (ex.trans h)), fun n hn ↦ ?_⟩
  obtain ⟨r, entry, exit, len, edges⟩ := s.realize_absorbed_contribution T order lengths chord
    (by simpa only [ea, eb] using edge) remain hv ne (subset n hn)
  exact ⟨r, entry.trans ex, exit, len, by simpa only [ea, eb] using edges⟩

private def shortClosingValues (i : Fin 11) : List ℕ :=
  ![[3, 4, 5, 6], [2, 5, 6], [3, 4, 6, 7], [2, 6, 7], [4, 5], [3, 4, 5],
    [4, 5, 6], [3, 5, 6], [4, 5, 7], [4, 5, 6, 7], [3, 4, 5, 6, 7]] i

/-- All closing spectra in the short-return check, including the two absorbed spectra. -/
def shortClosingSpectrum (i : Fin 11) : Finset ℕ := (shortClosingValues i).toFinset

/-- The five exceptional combinations in the short-return table:
`256` with `45` or `457`, and `267` with `45`, `345` or `457`. -/
def ShortReturnFailure (cs : List (Fin 4)) (closing : Finset ℕ) : Prop :=
  (cs = [1] ∧ (closing = {4, 5} ∨ closing = {4, 5, 7})) ∨
    (cs = [3] ∧ (closing = {4, 5} ∨ closing = {3, 4, 5} ∨ closing = {4, 5, 7}))

private instance (cs : List (Fin 4)) (closing : Finset ℕ) :
    Decidable (ShortReturnFailure cs closing) := by
  unfold ShortReturnFailure
  infer_instance

/-- A power of two can be obtained by choosing one contribution per turn
and one for the closing turn. -/
def ShortReturnHasPower (cs : List (Fin 4)) (closing : Finset ℕ) : Prop :=
  ∃ (ns : List ℕ) (m e : ℕ), List.Forall₂ (fun c n ↦ n ∈ compliantSpectrum c) cs ns ∧
    m ∈ closing ∧ 2 ≤ e ∧ ns.sum + m = 2 ^ e

private def shortExponents : List ℕ := [2, 3, 4, 5, 6]

private def shortReturnCheck (cs : List (Fin 4)) (i : Fin 11) : Bool :=
  let bits := shiftSums (compliantSumBits cs) (shortClosingValues i)
  shortExponents.any (fun e ↦ bits.testBit (2 ^ e))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem shortReturn_checked :
    (List.range' 1 11).all (fun h ↦ (orderedSpectra h (0 : Fin 4)).all (fun cs ↦
      (List.finRange 11).all (fun i ↦ decide
        (shortReturnCheck cs i = !decide (ShortReturnFailure cs (shortClosingSpectrum i)))))) =
      true := by
  decide +kernel

private theorem shortReturnCheck_correct (cs : List (Fin 4)) (i : Fin 11)
    (short : cs.length ≤ 11) :
    shortReturnCheck cs i = true ↔ ShortReturnHasPower cs (shortClosingSpectrum i) := by
  simp only [shortReturnCheck, List.any_eq_true, testBit_shiftSums, compliantSumBits_correct,
    spectrumSums_realized, ← List.mem_toFinset (l := shortClosingValues i)]
  constructor
  · rintro ⟨e, he, m, hm, le, ns, fits, sum⟩
    have exp : 2 ≤ e := by simp [shortExponents] at he; omega
    exact ⟨ns, m, e, fits, hm, exp, by omega⟩
  · rintro ⟨ns, m, e, fits, hm, exp, sum⟩
    have localCap : ∀ (c : Fin 4), ∀ n ∈ compliantSpectrum c, n ≤ 7 := by decide
    have closingCap : ∀ (c : Fin 11), ∀ n ∈ shortClosingSpectrum c, n ≤ 7 := by decide
    have sumCap : ns.sum ≤ 7 * cs.length := by
      clear short sum
      induction fits with
      | nil => simp
      | cons hn _ ih =>
        have cap := localCap _ _ hn
        simp only [List.sum_cons, List.length_cons]
        omega
    have cap : e ≤ 6 := by
      by_contra! large
      have blow := Nat.pow_le_pow_right (by decide : 0 < 2) large
      have hm' := closingCap i m hm
      omega
    exact ⟨e, by simp [shortExponents]; omega, m, hm, by omega, ns, fits, by omega⟩

private theorem shortReturnHasPower_perm {cs ds : List (Fin 4)} (perm : cs.Perm ds)
    (closing : Finset ℕ) :
    ShortReturnHasPower cs closing ↔ ShortReturnHasPower ds closing := by
  have forward {xs ys : List (Fin 4)} (p : xs.Perm ys) :
      ShortReturnHasPower xs closing → ShortReturnHasPower ys closing := by
    rintro ⟨ns, m, e, fits, hm, exp, sum⟩
    obtain ⟨ns', fits', p'⟩ := List.perm_comp_forall₂ p.symm fits
    exact ⟨ns', m, e, fits', hm, exp, by rw [p'.sum_eq, sum]⟩
  exact ⟨forward perm, forward perm.symm⟩

/-- For one to eleven compliant turns and any listed closing spectrum, a
power-of-two sum exists exactly outside the five two-component exceptions. -/
theorem short_return_has_power_iff (cs : List (Fin 4)) (positive : 1 ≤ cs.length)
    (short : cs.length ≤ 11) (i : Fin 11) :
    ShortReturnHasPower cs (shortClosingSpectrum i) ↔
      ¬ ShortReturnFailure cs (shortClosingSpectrum i) := by
  let sorted := cs.mergeSort (fun a b ↦ decide (a ≤ b))
  have perm : sorted.Perm cs := List.mergeSort_perm _ _
  have increasing : sorted.Pairwise (· ≤ ·) := by
    simpa [sorted] using (List.sorted_mergeSort' (r := (· ≤ ·)) cs)
  have mem := mem_orderedSpectra sorted 0 increasing (fun c _ ↦ Fin.zero_le c)
  rw [perm.length_eq] at mem
  have lengthMem : cs.length ∈ List.range' 1 11 := by
    rw [List.mem_range']
    exact ⟨cs.length - 1, by omega, by omega⟩
  have check := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp shortReturn_checked _ lengthMem) sorted mem)
    i (List.mem_finRange i))
  have single (j : Fin 4) : sorted = [j] ↔ cs = [j] := by
    constructor <;> intro h
    · exact List.perm_singleton.mp (h ▸ perm.symm)
    · exact List.perm_singleton.mp (h ▸ perm)
  rw [← shortReturnHasPower_perm perm, ← shortReturnCheck_correct sorted i
    (by simpa only [perm.length_eq] using short), check]
  simp [ShortReturnFailure, single]
  tauto

namespace SmallShape

private theorem original_closing_mem (s : SmallShape) (u v : Fin s.order)
    (hu : 2 ≤ u.val) (hv : 2 ≤ v.val) (ne : u ≠ v) :
    ∃ i : Fin 11, (s.contributions u v).toFinset = shortClosingSpectrum i := by
  cases s <;> revert ne hv hu v u <;> decide +kernel

/-- Specialization of the short-return classification to the original
theta's actual port contribution table. -/
theorem original_short_return_has_power_iff (s : SmallShape) (u v : Fin s.order)
    (hu : 2 ≤ u.val) (hv : 2 ≤ v.val) (ne : u ≠ v)
    (cs : List (Fin 4)) (positive : 1 ≤ cs.length) (short : cs.length ≤ 11) :
    ShortReturnHasPower cs (s.contributions u v).toFinset ↔
      ¬ ShortReturnFailure cs (s.contributions u v).toFinset := by
  obtain ⟨i, hi⟩ := s.original_closing_mem u v hu hv ne
  rw [hi]
  exact short_return_has_power_iff cs positive short i

/-- Neither of the absorbed closing spectra can be an exceptional return. -/
theorem absorbed_short_return_has_power (s : SmallShape) (a b u v : Fin s.order)
    (cs : List (Fin 4)) (positive : 1 ≤ cs.length) (short : cs.length ≤ 11) :
    ShortReturnHasPower cs (s.absorbedContributions a b u v) := by
  have good (i : Fin 11) (hi : i = 9 ∨ i = 10) :
      ShortReturnHasPower cs (shortClosingSpectrum i) := by
    apply (short_return_has_power_iff cs positive short i).mpr
    rcases hi with rfl | rfl <;>
      simp only [ShortReturnFailure, not_or, not_and] <;>
      exact ⟨fun _ ↦ by decide, fun _ ↦ by decide⟩
  unfold absorbedContributions
  split
  · exact good 9 (Or.inl rfl)
  · exact good 10 (Or.inr rfl)

/-- The original closing port pairs that fail for at least one compliant turn. -/
def exceptionalClosingPairs : SmallShape → List (ℕ × ℕ)
  | .arms124 => [(2, 4), (3, 5)]
  | .arms125 => [(3, 6)]
  | .arms233 => [(3, 6), (4, 5)]

/-- The five possible failed spectral combinations give exactly the indicated
unordered closing port pairs in the original components. -/
theorem exceptional_closing_pairs_iff (s : SmallShape) (u v : Fin s.order)
    (hu : 2 ≤ u.val) (hv : 2 ≤ v.val) (ne : u ≠ v) :
    (∃ c : Fin 4, ShortReturnFailure [c] (s.contributions u v).toFinset) ↔
      (min u.val v.val, max u.val v.val) ∈ s.exceptionalClosingPairs := by
  cases s <;> revert ne hv hu v u <;> decide +kernel

/-- An original port has at most one partner capable of an exceptional
two-component return, even if the two attempted compliant turns differ. -/
theorem exceptional_closing_partner_unique (s : SmallShape) (u v w : Fin s.order)
    (hu : 2 ≤ u.val) (hv : 2 ≤ v.val) (hw : 2 ≤ w.val)
    (uv : u ≠ v) (uw : u ≠ w) (c d : Fin 4)
    (badV : ShortReturnFailure [c] (s.contributions u v).toFinset)
    (badW : ShortReturnFailure [d] (s.contributions u w).toFinset) : v = w := by
  have first := (s.exceptional_closing_pairs_iff u v hu hv uv).mp ⟨c, badV⟩
  have second := (s.exceptional_closing_pairs_iff u w hu hw uw).mp ⟨d, badW⟩
  clear badV badW
  cases s <;> revert second first w v u <;> decide

end SmallShape

end Erdos64.Theta
