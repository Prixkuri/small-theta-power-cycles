import Erdos64.SmallThetaQuotient

namespace Erdos64.Theta.Logarithmic

open SimpleGraph

/-- The seven turn types in `small-theta-logarithmic.md`. -/
inductive Turn where
  | A | B | C | D | P | L | R
  deriving DecidableEq

/-- In the ordinary component, labels `0,1,2,3` stand for `c,d,e,f`.
In a merged component, `0,2` stand for the two ports on the former B
side, and `1,3` for the two on the former C side. -/
def firstSide (p : Fin 4) : Bool := p == 0 || p == 2

/-- The type of a turn between distinct ports. -/
def turn (merged : Bool) (p q : Fin 4) : Turn :=
  if firstSide p = firstSide q then
    if merged then if firstSide p then .L else .R
    else if firstSide p then .B else .D
  else
    if merged then .P else if p = 2 ∨ q = 2 then .C else .A

/-- The prescribed turns cross between the two pairs of ports. -/
def compliant (merged : Bool) (p q : Fin 4) : Prop :=
  turn merged p q = .A ∨ turn merged p q = .C ∨ turn merged p q = .P

instance (merged : Bool) (p q : Fin 4) : Decidable (compliant merged p q) := by
  unfold compliant
  infer_instance

/-- A prescribed turn leaves on a different port. -/
theorem compliant_ne {merged : Bool} {p q : Fin 4} (h : compliant merged p q) : p ≠ q := by
  have diagonal : ∀ (m : Bool) (r : Fin 4), ¬ compliant m r r := by decide
  rintro rfl
  exact diagonal merged p h

/-- In a port matching a compliant turn cannot immediately reverse the
connector just used. -/
theorem compliant_no_backtrack {I : Type*} (merged : I → Bool)
    (mate : I × Fin 4 → I × Fin 4) (paired : Function.Involutive mate)
    (start : I × Fin 4) (exit : Fin 4)
    (good : compliant (merged (mate start).1) (mate start).2 exit) :
    mate ((mate start).1, exit) ≠ start := by
  intro eq
  have same := paired.injective (eq.trans (paired start).symm)
  exact compliant_ne good (congrArg Prod.snd same).symm

/-- The four ordinary turn names agree with the verified `124` route table. -/
theorem ordinary_turn_contributions (p q : Fin 4) (ne : p ≠ q) :
    SmallShape.arms124.contributions
        ⟨p.val + 2, by change _ < 6; omega⟩ ⟨q.val + 2, by change _ < 6; omega⟩ =
      match turn false p q with
      | .A => [3, 4, 5, 6]
      | .B => [4, 5]
      | .C => [2, 5, 6]
      | .D => [3, 4, 5]
      | _ => [] := by
  revert ne q p
  decide

/-- Translate the four port indices `c,d,e,f` into the six-vertex theta table. -/
abbrev ordinaryLabel (p : Fin 4) : Fin SmallShape.arms124.order :=
  ⟨p.val + 2, by change _ < 6; omega⟩

private theorem ordinary_turn_comm (p q : Fin 4) : turn false p q = turn false q p := by
  revert q p
  decide

private theorem parallel_sum_eight (p q r s : Fin 4) (hpq : p ≠ q) (hrs : r ≠ s) :
    (turn false p q = .B ∧ turn false r s = .C) ∨
    (turn false p q = .C ∧ turn false r s = .B) ∨
    ∃ a ∈ SmallShape.arms124.contributions (ordinaryLabel p) (ordinaryLabel q),
      ∃ b ∈ SmallShape.arms124.contributions (ordinaryLabel r) (ordinaryLabel s), a + b = 8 := by
  revert hrs hpq s r q p
  decide +kernel

/-- Two actual connectors between labelled `124` components either give an
eight-cycle or pair a B turn with a C turn. -/
theorem eight_cycle_or_BC_of_parallel_edges {V : Type*} {G : SimpleGraph V}
    (T : Bool → Theta G) (order : Bool → Equiv.Perm (Fin 3))
    (lengths : ∀ side k, ((T side).route (order side k)).length = SmallShape.arms124.armLength k)
    (apart : Disjoint (T false).vertices (T true).vertices) (M : G.Subgraph)
    {p q r s : Fin 4} (hpq : p ≠ q) (hrs : r ≠ s)
    (first : M.Adj (SmallShape.arms124.label (T false) (order false) (ordinaryLabel p))
      (SmallShape.arms124.label (T true) (order true) (ordinaryLabel r)))
    (second : M.Adj (SmallShape.arms124.label (T false) (order false) (ordinaryLabel q))
      (SmallShape.arms124.label (T true) (order true) (ordinaryLabel s))) :
    HasCycleLength G 8 ∨
      (turn false p q = .B ∧ turn false r s = .C) ∨
      (turn false p q = .C ∧ turn false r s = .B) := by
  rcases parallel_sum_eight q p r s hpq.symm hrs with bc | cb | ⟨a, ha, b, hb, total⟩
  · exact Or.inr (Or.inl ⟨(ordinary_turn_comm p q).trans bc.1, bc.2⟩)
  · exact Or.inr (Or.inr ⟨(ordinary_turn_comm p q).trans cb.1, cb.2⟩)
  have labelNe : Function.Injective ordinaryLabel := by
    intro x y eq
    apply Fin.ext
    exact Nat.add_right_cancel (congrArg Fin.val eq)
  obtain ⟨left, leftEntry, leftExit, leftLen, _⟩ := SmallShape.arms124.realize_contribution
    (T false) (order false) (lengths false) (labelNe.ne hpq.symm) ha
  obtain ⟨right, rightEntry, rightExit, rightLen, _⟩ := SmallShape.arms124.realize_contribution
    (T true) (order true) (lengths true) (labelNe.ne hrs) hb
  let steps : List (Σ i, PortRoute (T i)) := [⟨false, left⟩, ⟨true, right⟩]
  have disjoint : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices := by
    intro i j ne
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact apart
    · exact apart.symm
    · exact (ne rfl).elim
  have link : M.Adj left.exit right.entry := by simpa only [leftExit, rightEntry] using first
  have wrap : M.Adj right.exit left.entry := by
    simpa only [leftEntry, rightExit] using M.symm second
  obtain ⟨v, cycle, simple, _, len⟩ := lift_quotient_cycle_of_port_routes M disjoint steps
    (by simp [steps]) (by simp [steps]) (by simpa [steps] using link)
    (by simpa [steps] using wrap)
  left
  refine ⟨v, cycle, simple, ?_⟩
  simp only [steps, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add] at len
  omega

private theorem ordinary_port_has_label {V : Type*} {G : SimpleGraph V} (T : Theta G)
    (order : Equiv.Perm (Fin 3))
    (lengths : ∀ k, (T.route (order k)).length = SmallShape.arms124.armLength k)
    {x : V} (port : T.IsPort x) :
    ∃ p : Fin 4, SmallShape.arms124.label T order (ordinaryLabel p) = x := by
  obtain ⟨u, low, eq⟩ := SmallShape.arms124.port_has_label T order lengths
    port.1 port.2.1 port.2.2
  have high : u.val < 6 := u.isLt
  let p : Fin 4 := ⟨u.val - 2, by omega⟩
  have recover : ordinaryLabel p = u := by
    apply Fin.ext
    change u.val - 2 + 2 = u.val
    omega
  exact ⟨p, recover.symm ▸ eq⟩

/-- For two distinct parallel matching edges, classify the turns at their
actual ports if their two-component lift does not supply an eight-cycle. -/
theorem eight_cycle_or_BC_of_parallel_matching {V : Type*} {G : SimpleGraph V}
    (T : Bool → Theta G) (order : Bool → Equiv.Perm (Fin 3))
    (lengths : ∀ side k, ((T side).route (order side k)).length = SmallShape.arms124.armLength k)
    (apart : Disjoint (T false).vertices (T true).vertices)
    {M : G.Subgraph} (matching : M.IsMatching)
    {x x' y y' : V} (hx : (T false).IsPort x) (hx' : (T false).IsPort x')
    (hy : (T true).IsPort y) (hy' : (T true).IsPort y')
    (first : M.Adj x y) (second : M.Adj x' y') (different : s(x, y) ≠ s(x', y')) :
    HasCycleLength G 8 ∨
      ∃ p q r s : Fin 4,
        SmallShape.arms124.label (T false) (order false) (ordinaryLabel p) = x ∧
        SmallShape.arms124.label (T false) (order false) (ordinaryLabel q) = x' ∧
        SmallShape.arms124.label (T true) (order true) (ordinaryLabel r) = y ∧
        SmallShape.arms124.label (T true) (order true) (ordinaryLabel s) = y' ∧
          ((turn false p q = .B ∧ turn false r s = .C) ∨
           (turn false p q = .C ∧ turn false r s = .B)) := by
  have leftNe : x ≠ x' := by
    intro eq
    subst x'
    have mate := matching.eq_of_adj_left first second
    exact different (by rw [mate])
  have rightNe : y ≠ y' := by
    intro eq
    subst y'
    have mate := matching.eq_of_adj_right first second
    exact different (by rw [mate])
  obtain ⟨p, ep⟩ := ordinary_port_has_label (T false) (order false) (lengths false) hx
  obtain ⟨q, eq⟩ := ordinary_port_has_label (T false) (order false) (lengths false) hx'
  obtain ⟨r, er⟩ := ordinary_port_has_label (T true) (order true) (lengths true) hy
  obtain ⟨s, es⟩ := ordinary_port_has_label (T true) (order true) (lengths true) hy'
  have hpq : p ≠ q := fun h ↦ leftNe (ep.symm.trans (h ▸ eq))
  have hrs : r ≠ s := fun h ↦ rightNe (er.symm.trans (h ▸ es))
  rcases eight_cycle_or_BC_of_parallel_edges T order lengths apart M hpq hrs
    (by simpa only [ep, er] using first) (by simpa only [eq, es] using second) with eight | bc
  · exact Or.inl eight
  · exact Or.inr ⟨p, q, r, s, ep, eq, er, es, bc⟩

private theorem BC_uses_e (p q : Fin 4) (ne : p ≠ q)
    (bc : turn false p q = .B ∨ turn false p q = .C) : p = 2 ∨ q = 2 := by
  revert bc ne q p
  decide

private theorem parallel_matching_uses_e {V : Type*} {G : SimpleGraph V}
    (T : Bool → Theta G) (order : Bool → Equiv.Perm (Fin 3))
    (lengths : ∀ side k, ((T side).route (order side k)).length = SmallShape.arms124.armLength k)
    (apart : Disjoint (T false).vertices (T true).vertices)
    {M : G.Subgraph} (matching : M.IsMatching) (noEight : ¬ HasCycleLength G 8)
    {x x' y y' : V} (hx : (T false).IsPort x) (hx' : (T false).IsPort x')
    (hy : (T true).IsPort y) (hy' : (T true).IsPort y')
    (first : M.Adj x y) (second : M.Adj x' y') (different : s(x, y) ≠ s(x', y')) :
    let e := SmallShape.arms124.label (T false) (order false) (ordinaryLabel 2)
    x = e ∨ x' = e := by
  rcases eight_cycle_or_BC_of_parallel_matching T order lengths apart
    matching hx hx' hy hy' first second different with eight | ⟨p, q, _, _, ep, eq, _, _, bc⟩
  · exact (noEight eight).elim
  have leftNe : x ≠ x' := by
    intro same
    have mate := matching.eq_of_adj_left first (same.symm ▸ second)
    exact different (by rw [same, mate])
  have ne : p ≠ q := fun same ↦ leftNe (ep.symm.trans (same ▸ eq))
  have h := BC_uses_e p q ne (bc.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  rcases h with rfl | rfl
  · exact Or.inl ep.symm
  · exact Or.inr eq.symm

/-- Any three distinct matching edges between two `124` components force
an eight-cycle. Without one, every pair of edges would use the same `e` port. -/
theorem eight_cycle_of_three_parallel_matching_edges {V : Type*} {G : SimpleGraph V}
    (T : Bool → Theta G) (order : Bool → Equiv.Perm (Fin 3))
    (lengths : ∀ side k, ((T side).route (order side k)).length = SmallShape.arms124.armLength k)
    (apart : Disjoint (T false).vertices (T true).vertices)
    {M : G.Subgraph} (matching : M.IsMatching)
    (x y : Fin 3 → V)
    (leftPorts : ∀ k, (T false).IsPort (x k)) (rightPorts : ∀ k, (T true).IsPort (y k))
    (edges : ∀ k, M.Adj (x k) (y k))
    (distinct : Function.Injective fun k ↦ s(x k, y k)) : HasCycleLength G 8 := by
  by_contra noEight
  have leftDistinct : Function.Injective x := by
    intro i j same
    have mate := matching.eq_of_adj_left (edges i) (same.symm ▸ edges j)
    apply distinct
    change s(x i, y i) = s(x j, y j)
    rw [same, mate]
  let e := SmallShape.arms124.label (T false) (order false) (ordinaryLabel 2)
  have uses (i j : Fin 3) (ne : i ≠ j) : x i = e ∨ x j = e :=
    parallel_matching_uses_e T order lengths apart matching noEight
      (leftPorts i) (leftPorts j) (rightPorts i) (rightPorts j) (edges i) (edges j) (distinct.ne ne)
  rcases uses 0 1 (by decide) with h0 | h1
  · rcases uses 1 2 (by decide) with h1 | h2
    · exact (by decide : (0 : Fin 3) ≠ 1) (leftDistinct (h0.trans h1.symm))
    · exact (by decide : (0 : Fin 3) ≠ 2) (leftDistinct (h0.trans h2.symm))
  · rcases uses 0 2 (by decide) with h0 | h2
    · exact (by decide : (0 : Fin 3) ≠ 1) (leftDistinct (h0.trans h1.symm))
    · exact (by decide : (1 : Fin 3) ≠ 2) (leftDistinct (h1.trans h2.symm))

/-- Two distinct edges of `M` connect actual ports of these two components. -/
def HasDoublePortEdge {V : Type*} {G : SimpleGraph V} (M : G.Subgraph)
    (S T : Theta G) : Prop :=
  ∃ x x' y y', S.IsPort x ∧ S.IsPort x' ∧ T.IsPort y ∧ T.IsPort y' ∧
    M.Adj x y ∧ M.Adj x' y' ∧ s(x, y) ≠ s(x', y')

theorem HasDoublePortEdge.symm {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    {S T : Theta G} (h : HasDoublePortEdge M S T) : HasDoublePortEdge M T S := by
  obtain ⟨x, x', y, y', hx, hx', hy, hy', edge, edge', ne⟩ := h
  exact ⟨y, y', x, x', hy, hy', hx, hx', M.symm edge, M.symm edge',
    fun eq ↦ ne (Sym2.eq_swap.trans (eq.trans Sym2.eq_swap))⟩

/-- In a disjoint family of `124` components without an eight-cycle,
each component has at most one neighbour joined to it by a double edge. -/
theorem double_port_edge_neighbor_unique {V I : Type*} {G : SimpleGraph V}
    (T : I → Theta G) (order : I → Equiv.Perm (Fin 3))
    (lengths : ∀ i k, ((T i).route (order i k)).length = SmallShape.arms124.armLength k)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    {M : G.Subgraph} (matching : M.IsMatching) (noEight : ¬ HasCycleLength G 8)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k)
    (left : HasDoublePortEdge M (T i) (T j)) (right : HasDoublePortEdge M (T i) (T k)) :
    j = k := by
  let e := SmallShape.arms124.label (T i) (order i) (ordinaryLabel 2)
  have mateAt (v : I) (ne : i ≠ v) (pair : HasDoublePortEdge M (T i) (T v)) :
      ∃ y, (T v).IsPort y ∧ M.Adj e y := by
    obtain ⟨x, x', y, y', hx, hx', hy, hy', edge, edge', different⟩ := pair
    let parts : Bool → Theta G := fun b ↦ Bool.rec (T i) (T v) b
    let permutations : Bool → Equiv.Perm (Fin 3) := fun b ↦ Bool.rec (order i) (order v) b
    have lens : ∀ b a, ((parts b).route (permutations b a)).length =
        SmallShape.arms124.armLength a := by
      intro b a
      cases b
      · exact lengths i a
      · exact lengths v a
    rcases parallel_matching_uses_e parts permutations lens (apart i v ne) matching noEight
      hx hx' hy hy' edge edge' different with eq | eq
    · exact ⟨y, hy, (show x = e from eq) ▸ edge⟩
    · exact ⟨y', hy', (show x' = e from eq) ▸ edge'⟩
  obtain ⟨y, hy, ey⟩ := mateAt j hij left
  obtain ⟨z, hz, ez⟩ := mateAt k hik right
  by_contra ne
  exact Set.disjoint_left.mp (apart j k ne) hy.1
    ((matching.eq_of_adj_left ey ez).symm ▸ hz.1)

/-- The contributions supplied by a merged component, including the edge
that leaves it. -/
def mergedSpectrum : Turn → Finset ℕ
  | .P => {6, 7, 8, 9, 10, 11, 12}
  | .L => {3, 4, 5, 7, 8, 10, 11, 12}
  | .R => {3, 4, 5, 6, 9, 10, 11}
  | _ => ∅

/-- The labels in one copy of `124`: poles `0,1`, ports `c,d,e,f` at `2,3,4,5`. -/
abbrev MergedVertex := Bool × Fin 6

/-- The two available C pairs are `de` and `fe`, selected by `far`.
The labels are ordered according to the pairing of the two absorbed edges. -/
def absorbedCEnd (far swap : Bool) : Fin 6 :=
  if swap then 4 else if far then 5 else 3

/-- The surviving ports, in the same side order as `firstSide`. -/
def mergedPort (far : Bool) (p : Fin 4) : MergedVertex :=
  ![(false, 3), (true, 2), (false, 5), (true, if far then 3 else 5)] p

open private step step_armAdj label_injective label_atPosition atPosition label_isPort
  from Erdos64.SmallThetaFactors
open private walk_of_chain from Erdos64.GraphRouting

private def mergedStep (far swap : Bool) (x y : MergedVertex) : Prop :=
  (x.1 = y.1 ∧ step SmallShape.arms124 x.2 y.2) ∨
    (x = (false, 2) ∧ y = (true, absorbedCEnd far swap)) ∨
    (y = (false, 2) ∧ x = (true, absorbedCEnd far swap)) ∨
    (x = (false, 4) ∧ y = (true, absorbedCEnd far (!swap))) ∨
    (y = (false, 4) ∧ x = (true, absorbedCEnd far (!swap)))

private instance (far swap : Bool) : DecidableRel (mergedStep far swap) :=
  fun x y ↦ by unfold mergedStep; infer_instance

private def mergedPaths (far swap : Bool) (finish : MergedVertex) :
    ℕ → List MergedVertex → List (List MergedVertex)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, x :: seen =>
    if x = finish then [(x :: seen).reverse]
    else ([false, true].flatMap fun side ↦ (List.finRange 6).map (side, ·)).flatMap fun y ↦
      if mergedStep far swap x y ∧ y ∉ x :: seen
      then mergedPaths far swap finish fuel (y :: x :: seen) else []

private def mergedValid (far swap : Bool) (x y : MergedVertex) (n : ℕ)
    (xs : List MergedVertex) : Prop :=
  xs.head? = some x ∧ xs.getLast? = some y ∧ xs.Nodup ∧
    xs.IsChain (mergedStep far swap) ∧ xs.length = n

private instance (far swap : Bool) (x y : MergedVertex) (n : ℕ) (xs : List MergedVertex) :
    Decidable (mergedValid far swap x y n xs) := by unfold mergedValid; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem merged_table_checked (far swap : Bool) (p q : Fin 4) (ne : p ≠ q) :
    ∀ n ∈ mergedSpectrum (turn true p q),
      ∃ xs ∈ mergedPaths far swap (mergedPort far q) 12 [mergedPort far p],
        mergedValid far swap (mergedPort far p) (mergedPort far q) n xs := by
  revert ne q p swap far
  decide +kernel

section MergedRoutes

variable {V : Type*} {G : SimpleGraph V}

/-- Map a vertex of the labelled merged component to the corresponding
physical vertex of its original theta. -/
def mergedLabel (T : Bool → Theta G) (order : Bool → Equiv.Perm (Fin 3))
    (x : MergedVertex) : V := SmallShape.arms124.label (T x.1) (order x.1) x.2

/-- The arms of both original components and the two absorbed edges. -/
def mergedSubgraph (T : Bool → Theta G) (order : Bool → Equiv.Perm (Fin 3))
    (far swap : Bool)
    (edge₁ : G.Adj (mergedLabel T order (false, 2))
      (mergedLabel T order (true, absorbedCEnd far swap)))
    (edge₂ : G.Adj (mergedLabel T order (false, 4))
      (mergedLabel T order (true, absorbedCEnd far (!swap)))) : G.Subgraph :=
  (⨆ side : Bool, ⨆ k, ((T side).route k).toSubgraph) ⊔
    (G.subgraphOfAdj edge₁ ⊔ G.subgraphOfAdj edge₂)

/-- Every listed `P`, `L`, or `R` contribution is realized by a simple path
between the specified physical ports, using only the original arms and the
two absorbed B–C edges. Both C pairs and both bijections are covered. -/
theorem realize_merged_contribution (T : Bool → Theta G)
    (order : Bool → Equiv.Perm (Fin 3))
    (lengths : ∀ side k, ((T side).route (order side k)).length = SmallShape.arms124.armLength k)
    (apart : Disjoint (T false).vertices (T true).vertices)
    (far swap : Bool)
    (edge₁ : G.Adj (mergedLabel T order (false, 2))
      (mergedLabel T order (true, absorbedCEnd far swap)))
    (edge₂ : G.Adj (mergedLabel T order (false, 4))
      (mergedLabel T order (true, absorbedCEnd far (!swap))))
    {p q : Fin 4} (ne : p ≠ q) {n : ℕ} (listed : n ∈ mergedSpectrum (turn true p q)) :
    ∃ w : G.Walk (mergedLabel T order (mergedPort far p))
        (mergedLabel T order (mergedPort far q)),
      w.IsPath ∧ w.length + 1 = n ∧
        (∀ x ∈ w.support, x ∈ (T false).vertices ∪ (T true).vertices) ∧
        ∀ e ∈ w.edges, e ∈ (mergedSubgraph T order far swap edge₁ edge₂).edgeSet := by
  obtain ⟨xs, _, head, last, nodup, chain, count⟩ := merged_table_checked far swap p q ne n listed
  let label := mergedLabel T order
  let U := mergedSubgraph T order far swap edge₁ edge₂
  have inTheta (x : MergedVertex) : label x ∈ (T x.1).vertices := by
    have allLabels : ∀ v : Fin 6, ∃ arm : Fin 3,
        ∃ k : Fin (SmallShape.arms124.armLength arm + 1),
          atPosition SmallShape.arms124 arm k = v := by decide
    obtain ⟨i, k, pos⟩ := allLabels x.2
    change SmallShape.arms124.label (T x.1) (order x.1) x.2 ∈ (T x.1).vertices
    rw [← pos, label_atPosition _ _ _ (lengths x.1) i k (by have := k.isLt; omega)]
    exact ⟨order x.1 i, ((T x.1).route (order x.1 i)).getVert_mem_support k⟩
  have injective : Function.Injective label := by
    rintro ⟨a, x⟩ ⟨b, y⟩ eq
    by_cases same : a = b
    · subst b
      exact Prod.ext rfl (label_injective _ _ _ (lengths a) eq)
    · cases a <;> cases b
      · exact (same rfl).elim
      · exact (Set.disjoint_left.mp apart (inTheta (false, x))
          (eq.symm ▸ inTheta (true, y))).elim
      · exact (Set.disjoint_left.mp apart (inTheta (false, y))
          (eq ▸ inTheta (true, x))).elim
      · exact (same rfl).elim
  have bridge₁ : U.Adj (label (false, 2)) (label (true, absorbedCEnd far swap)) :=
    Subgraph.sup_adj.mpr (.inr (Subgraph.sup_adj.mpr (.inl (by simp [subgraphOfAdj_adj, label]))))
  have bridge₂ : U.Adj (label (false, 4)) (label (true, absorbedCEnd far (!swap))) :=
    Subgraph.sup_adj.mpr (.inr (Subgraph.sup_adj.mpr (.inr (by simp [subgraphOfAdj_adj, label]))))
  have sound (x y : MergedVertex) (h : mergedStep far swap x y) : U.Adj (label x) (label y) := by
    rcases h with ⟨side, edge⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply Subgraph.sup_adj.mpr
      left
      apply Subgraph.iSup_adj.mpr
      use x.1
      change (⨆ k, ((T x.1).route k).toSubgraph).Adj
        (SmallShape.arms124.label (T x.1) (order x.1) x.2)
        (SmallShape.arms124.label (T y.1) (order y.1) y.2)
      rw [← side]
      exact step_armAdj _ _ _ (lengths x.1) edge
    · exact bridge₁
    · exact U.symm bridge₁
    · exact bridge₂
    · exact U.symm bridge₂
  have mapped : (xs.map label).IsChain U.spanningCoe.Adj :=
    List.isChain_map_of_isChain label sound chain
  have lifted : ∃ w : U.spanningCoe.Walk (label (mergedPort far p)) (label (mergedPort far q)),
      w.support = xs.map label := by
    cases eq : xs.map label with
    | nil =>
      have contradiction := congrArg List.head? eq
      simp [List.head?_map, head] at contradiction
    | cons x rest =>
      have start : x = label (mergedPort far p) := by
        have h := congrArg List.head? eq
        simpa [List.head?_map, head, eq_comm] using h
      have finish : (x :: rest).getLast? = some (label (mergedPort far q)) := by
        rw [← eq, List.getLast?_map, last]
        rfl
      subst x
      exact walk_of_chain _ _ rest (eq ▸ mapped) finish
  obtain ⟨w, support⟩ := lifted
  let w' := w.mapLe (show U.spanningCoe ≤ G from fun _ _ h ↦ U.adj_sub h)
  have support' : w'.support = xs.map label := by simpa [w'] using support
  refine ⟨w', ?_, ?_, ?_, ?_⟩
  · rw [Walk.isPath_def, support']
    exact nodup.map injective
  · rw [← Walk.length_support, support', List.length_map, count]
  · intro x hx
    rw [support'] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    have hy := inTheta y
    cases h : y.1
    · exact Or.inl (h ▸ hy)
    · exact Or.inr (h ▸ hy)
  · intro e he
    have mem : e ∈ w.edges := by simpa [w'] using he
    induction e using Sym2.ind with
    | h x y => exact Subgraph.mem_edgeSet.mpr (w.adj_of_mem_edges mem)

end MergedRoutes

/-- The seven contribution spectra used after absorbing the exceptional double edges. -/
def turnSpectrum : Turn → Finset ℕ
  | .A => {3, 4, 5, 6}
  | .B => {4, 5}
  | .C => {2, 5, 6}
  | .D => {3, 4, 5}
  | .P => mergedSpectrum .P
  | .L => mergedSpectrum .L
  | .R => mergedSpectrum .R

/-- A merged turn, paired with any of the seven turns, can give total
contribution eight or sixteen. -/
theorem merged_sum_hits_power (a b : Turn) (merged : a = .P ∨ a = .L ∨ a = .R) :
    ∃ x ∈ turnSpectrum a, ∃ y ∈ turnSpectrum b, x + y = 8 ∨ x + y = 16 := by
  rcases merged with rfl | rfl | rfl <;> cases b <;> decide

private theorem ordinary_spectrum_eq (p q : Fin 4) (ne : p ≠ q) :
    turnSpectrum (turn false p q) =
      (SmallShape.arms124.contributions (ordinaryLabel p) (ordinaryLabel q)).toFinset := by
  revert ne q p
  decide

private theorem merged_spectrum_eq (p q : Fin 4) :
    turnSpectrum (turn true p q) = mergedSpectrum (turn true p q) := by
  revert q p
  decide

private theorem merged_turn_kind (p q : Fin 4) :
    turn true p q = .P ∨ turn true p q = .L ∨ turn true p q = .R := by
  revert q p
  decide

/-- A physical component after the double-edge reduction: either an original
`124` theta or two such thetas with the specified B–C edges absorbed. -/
inductive ReducedComponent {V : Type*} (G : SimpleGraph V) where
  | ordinary (T : Theta G) (order : Equiv.Perm (Fin 3))
      (lengths : ∀ k, (T.route (order k)).length = SmallShape.arms124.armLength k)
  | merged (T : Bool → Theta G) (order : Bool → Equiv.Perm (Fin 3))
      (lengths : ∀ side k, ((T side).route (order side k)).length = SmallShape.arms124.armLength k)
      (apart : Disjoint (T false).vertices (T true).vertices) (far swap : Bool)
      (edge₁ : G.Adj (mergedLabel T order (false, 2))
        (mergedLabel T order (true, absorbedCEnd far swap)))
      (edge₂ : G.Adj (mergedLabel T order (false, 4))
        (mergedLabel T order (true, absorbedCEnd far (!swap))))

namespace ReducedComponent

variable {V : Type*} {G : SimpleGraph V}

/-- A merged component has two original theta carriers. -/
def carrier : ReducedComponent G → Set V
  | .ordinary T _ _ => T.vertices
  | .merged T .. => (T false).vertices ∪ (T true).vertices

/-- The four physical ports available for the residual matching. -/
def port (K : ReducedComponent G) (p : Fin 4) : V :=
  match K with
  | .ordinary T order _ => SmallShape.arms124.label T order (ordinaryLabel p)
  | .merged T order _ _ far .. => mergedLabel T order (mergedPort far p)

/-- Whether the component was formed by absorbing a B–C double edge. -/
def isMerged : ReducedComponent G → Bool
  | .ordinary .. => false
  | .merged .. => true

/-- A table contribution gives an actual path in the component's carrier. -/
theorem realize (K : ReducedComponent G) {p q : Fin 4} (ne : p ≠ q)
    {n : ℕ} (listed : n ∈ turnSpectrum (turn K.isMerged p q)) :
    ∃ w : G.Walk (K.port p) (K.port q),
      w.IsPath ∧ w.length + 1 = n ∧ ∀ x ∈ w.support, x ∈ K.carrier := by
  cases K with
  | ordinary T order lengths =>
    have distinct : ordinaryLabel p ≠ ordinaryLabel q := fun eq ↦
      ne (Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq)))
    have member : n ∈ SmallShape.arms124.contributions (ordinaryLabel p) (ordinaryLabel q) :=
      List.mem_toFinset.mp (ordinary_spectrum_eq p q ne ▸ listed)
    obtain ⟨route, entry, exit, len, _⟩ :=
      SmallShape.arms124.realize_contribution T order lengths distinct member
    refine ⟨route.walk.copy entry exit, ?_, ?_, ?_⟩
    · simpa using route.simple
    · simpa using len
    · simpa [carrier] using route.inside
  | merged T order lengths apart far swap edge₁ edge₂ =>
    obtain ⟨w, simple, len, inside, _⟩ :=
      realize_merged_contribution T order lengths apart far swap edge₁ edge₂ ne
        (merged_spectrum_eq p q ▸ listed)
    exact ⟨w, simple, len, inside⟩

private theorem lift_double {K J : ReducedComponent G} (apart : Disjoint K.carrier J.carrier)
    {p q r s : Fin 4} (first : G.Adj (K.port p) (J.port r))
    (second : G.Adj (K.port q) (J.port s))
    {m n : ℕ} (hpq : p ≠ q) (hrs : r ≠ s)
    (left : m ∈ turnSpectrum (turn K.isMerged p q))
    (right : n ∈ turnSpectrum (turn J.isMerged s r)) (large : 3 ≤ m + n) :
    HasCycleLength G (m + n) := by
  obtain ⟨u, hu, lenU, insideU⟩ := K.realize hpq left
  obtain ⟨v, hv, lenV, insideV⟩ := J.realize hrs.symm right
  have joined : (u.support ++ v.support).IsChain G.Adj := by
    apply u.isChain_adj_support.append v.isChain_adj_support
    intro a ha b hb
    have eqA : K.port q = a := by
      simpa [List.getLast?_eq_some_getLast u.support_ne_nil, u.getLast_support] using ha
    have eqB : J.port s = b := by
      simpa [List.head?_eq_some_head v.support_ne_nil, v.head_support] using hb
    exact eqA ▸ eqB ▸ second
  have simple : (u.support ++ v.support).Nodup :=
    hu.support_nodup.append hv.support_nodup (by
      intro x hx hy
      exact Set.disjoint_left.mp apart (insideU x hx) (insideV x hy))
  have total : (u.support ++ v.support).length = m + n := by
    rw [List.length_append, Walk.length_support, Walk.length_support, lenU, lenV]
  obtain ⟨x, cycle, hc, _, len⟩ := Erdos64.HighEvenGirth.cycle_with_support_tail_of_vertex_list
    _ joined simple (by
      intro a ha b hb
      rw [List.getLast?_append_of_ne_nil _ v.support_ne_nil] at ha
      rw [List.head?_append_of_ne_nil _ u.support_ne_nil] at hb
      have eqA : J.port r = a := by
        simpa [List.getLast?_eq_some_getLast v.support_ne_nil, v.getLast_support] using ha
      have eqB : K.port p = b := by
        simpa [List.head?_eq_some_head u.support_ne_nil, u.head_support] using hb
      exact eqA ▸ eqB ▸ G.symm first) (total.symm ▸ large)
  exact ⟨x, cycle, hc, len.trans total⟩

/-- Two distinct residual matching edges between disjoint reduced components
give a simple eight- or sixteen-cycle if at least one component was merged. -/
theorem eight_or_sixteen_of_residual_double (K J : ReducedComponent G)
    (apart : Disjoint K.carrier J.carrier) (merged : K.isMerged = true ∨ J.isMerged = true)
    {M : G.Subgraph} (matching : M.IsMatching) {p q r s : Fin 4}
    (first : M.Adj (K.port p) (J.port r)) (second : M.Adj (K.port q) (J.port s))
    (different : s(K.port p, J.port r) ≠ s(K.port q, J.port s)) :
    HasCycleLength G 8 ∨ HasCycleLength G 16 := by
  have hpq : p ≠ q := by
    rintro rfl
    exact different (by rw [matching.eq_of_adj_left first second])
  have hrs : r ≠ s := by
    rintro rfl
    exact different (by rw [matching.eq_of_adj_right first second])
  let a := turn K.isMerged p q
  let b := turn J.isMerged s r
  have sums : ∃ m ∈ turnSpectrum a, ∃ n ∈ turnSpectrum b, m + n = 8 ∨ m + n = 16 := by
    rcases merged with h | h
    · apply merged_sum_hits_power
      simpa only [a, h] using merged_turn_kind p q
    · have kind : b = .P ∨ b = .L ∨ b = .R := by
        simpa only [b, h] using merged_turn_kind s r
      obtain ⟨n, hn, m, hm, sum⟩ := merged_sum_hits_power b a kind
      exact ⟨m, hm, n, hn, by simpa only [Nat.add_comm m n] using sum⟩
  obtain ⟨m, hm, n, hn, sum⟩ := sums
  have cycle := lift_double apart (M.adj_sub first) (M.adj_sub second) hpq hrs hm hn (by omega)
  rcases sum with h | h
  · exact Or.inl (h ▸ cycle)
  · exact Or.inr (h ▸ cycle)

end ReducedComponent

section Contraction

universe u
variable {V I : Type u} {G : SimpleGraph V} {M : G.Subgraph}
variable (T : I → Theta G) (order : I → Equiv.Perm (Fin 3))
variable (lengths : ∀ i k, ((T i).route (order i k)).length = SmallShape.arms124.armLength k)

private def originalPort (i : I) (p : Fin 4) :=
  SmallShape.arms124.label (T i) (order i) (ordinaryLabel p)

include lengths in
private theorem original_isPort (i : I) (p : Fin 4) :
    (T i).IsPort (originalPort T order i p) :=
  label_isPort SmallShape.arms124 (T i) (order i) (lengths i) _ (by
    change 2 ≤ p.val + 2
    omega)

include lengths in
private theorem originalPort_injective (i : I) : Function.Injective (originalPort T order i) := by
  intro p q eq
  have h := label_injective SmallShape.arms124 (T i) (order i) (lengths i) eq
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

include lengths in
private theorem no_internal_124_edge (perfect : IsPortPerfectMatching T M)
    (noFour : ¬ HasCycleLength G 4) (i : I) {p q : Fin 4}
    (edge : M.Adj (originalPort T order i p) (originalPort T order i q)) : False := by
  have ne : p ≠ q := fun eq ↦ (M.adj_sub edge).ne (congrArg _ eq)
  have table : ∀ p q : Fin 4, p ≠ q →
      2 ∈ SmallShape.arms124.contributions (ordinaryLabel p) (ordinaryLabel q) ∨
      4 ∈ SmallShape.arms124.contributions (ordinaryLabel p) (ordinaryLabel q) := by decide
  have distinct : ordinaryLabel p ≠ ordinaryLabel q :=
    fun eq ↦ ne (Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq)))
  rcases table p q ne with two | four
  · obtain ⟨r, en, ex, len, used⟩ :=
      SmallShape.arms124.realize_contribution (T i) (order i) (lengths i) distinct two
    have single {a b : V} (w : G.Walk a b) (h : w.length = 1) : s(a, b) ∈ w.edges := by
      cases w with
      | nil => simp at h
      | cons adj tail =>
        cases tail with
        | nil => simp
        | cons adj' tail' => simp at h
    obtain ⟨j, hj⟩ := used s(r.entry, r.exit) (single r.walk (by omega))
    exact perfect.newEdge edge i j (by simpa only [en, ex] using hj)
  · obtain ⟨r, en, ex, len, _⟩ :=
      SmallShape.arms124.realize_contribution (T i) (order i) (lengths i) distinct four
    have size : r.walk.support.length = 4 := by rwa [Walk.length_support]
    apply noFour
    rw [← size]
    apply Erdos64.HighEvenGirth.cycle_of_vertex_list _ r.walk.isChain_adj_support
      r.simple.support_nodup _ (by omega)
    intro a ha b hb
    have ea : r.exit = a := by
      simpa [List.getLast?_eq_some_getLast r.walk.support_ne_nil, r.walk.getLast_support] using ha
    have eb : r.entry = b := by
      simpa [List.head?_eq_some_head r.walk.support_ne_nil, r.walk.head_support] using hb
    exact ea ▸ eb ▸ (by rw [en, ex]; exact G.symm (M.adj_sub edge) : G.Adj r.exit r.entry)

private theorem bc_numbering (p q r s : Fin 4) (hpq : p ≠ q) (hrs : r ≠ s)
    (hb : turn false p q = .B) (hc : turn false r s = .C) :
    ∃ far swap : Bool,
      (p = 0 ∧ q = 2 ∧ ordinaryLabel r = absorbedCEnd far swap ∧
        ordinaryLabel s = absorbedCEnd far (!swap)) ∨
      (q = 0 ∧ p = 2 ∧ ordinaryLabel s = absorbedCEnd far swap ∧
        ordinaryLabel r = absorbedCEnd far (!swap)) := by
  revert hc hb hrs hpq s r q p
  decide

private theorem surviving_numbering (far swap side : Bool) (p : Fin 4) :
    (∃ q : Fin 4, mergedPort far q = (side, ordinaryLabel p)) ↔
      if side then ordinaryLabel p ≠ absorbedCEnd far swap ∧
        ordinaryLabel p ≠ absorbedCEnd far (!swap)
      else p ≠ 0 ∧ p ≠ 2 := by
  revert p side swap far
  decide

set_option maxHeartbeats 1500000 in
include lengths in
private theorem absorb_oriented_pair
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (perfect : IsPortPerfectMatching T M) (noFour : ¬ HasCycleLength G 4)
    (noEight : ¬ HasCycleLength G 8) {i j : I} (ne : i ≠ j)
    {p q r s : Fin 4} (hpq : p ≠ q) (hrs : r ≠ s)
    (hb : turn false p q = .B) (hc : turn false r s = .C)
    (first : M.Adj (originalPort T order i p) (originalPort T order j r))
    (second : M.Adj (originalPort T order i q) (originalPort T order j s)) :
    ∃ K : ReducedComponent G, K.isMerged = true ∧
      K.carrier = (T i).vertices ∪ (T j).vertices ∧ Function.Injective K.port ∧
      ∀ x, (∃ a, K.port a = x) ↔
        (∃ k, (k = i ∨ k = j) ∧ (T k).IsPort x) ∧
          ¬ ∃ y, M.Adj x y ∧ y ∈ K.carrier := by
  classical
  let parts : Bool → Theta G := fun b ↦ Bool.rec (T i) (T j) b
  let orders : Bool → Equiv.Perm (Fin 3) := fun b ↦ Bool.rec (order i) (order j) b
  have lens : ∀ b a, ((parts b).route (orders b a)).length = SmallShape.arms124.armLength a := by
    intro b a
    cases b
    · exact lengths i a
    · exact lengths j a
  have physical : ∀ a b : Bool × Fin 4,
      mergedLabel parts orders (a.1, ordinaryLabel a.2) =
        mergedLabel parts orders (b.1, ordinaryLabel b.2) → a = b := by
    intro ⟨a, x⟩ ⟨b, y⟩ eq
    cases a <;> cases b
    · exact congrArg (fun p ↦ (false, p)) (originalPort_injective T order lengths i eq)
    · change originalPort T order i x = originalPort T order j y at eq
      exact (Set.disjoint_left.mp (apart i j ne) (original_isPort T order lengths i x).1
        (eq.symm ▸ (original_isPort T order lengths j y).1)).elim
    · change originalPort T order j x = originalPort T order i y at eq
      exact (Set.disjoint_left.mp (apart j i ne.symm) (original_isPort T order lengths j x).1
        (eq.symm ▸ (original_isPort T order lengths i y).1)).elim
    · exact congrArg (fun p ↦ (true, p)) (originalPort_injective T order lengths j eq)
  have noThird (x y : Fin 4) (edge : M.Adj (originalPort T order i x) (originalPort T order j y)) :
      x = p ∨ x = q := by
    by_contra! different
    have edges : ∀ a : Fin 3, M.Adj (originalPort T order i (![p, q, x] a))
        (originalPort T order j (![r, s, y] a)) := by
      intro a
      fin_cases a
      · exact first
      · exact second
      · exact edge
    have triple : ∀ p q x : Fin 4, p ≠ q → x ≠ p → x ≠ q →
        ∀ a b : Fin 3, (![p, q, x] : Fin 3 → Fin 4) a = ![p, q, x] b → a = b := by decide
    have injective : Function.Injective (![p, q, x] : Fin 3 → Fin 4) :=
      fun _ _ ↦ triple p q x hpq different.1 different.2 _ _
    apply noEight
    apply eight_cycle_of_three_parallel_matching_edges parts orders lens (apart i j ne)
      perfect.matching _ _ (fun a ↦ original_isPort T order lengths i (![p, q, x] a))
      (fun a ↦ original_isPort T order lengths j (![r, s, y] a)) edges
    intro a b eq
    rw [Sym2.mk_eq_mk_iff] at eq
    rcases eq with eq | eq
    · exact injective (originalPort_injective T order lengths i (congrArg Prod.fst eq))
    · have h : originalPort T order i (![p, q, x] a) =
          originalPort T order j (![r, s, y] b) := congrArg Prod.fst eq
      exact (Set.disjoint_left.mp (apart i j ne)
        (original_isPort T order lengths i (![p, q, x] a)).1
        (h.symm ▸ (original_isPort T order lengths j (![r, s, y] b)).1)).elim
  have internal (a : Fin 4) :
      (∃ y, M.Adj (originalPort T order i a) y ∧ y ∈ (T i).vertices ∪ (T j).vertices) ↔
        a = p ∨ a = q := by
    constructor
    · rintro ⟨y, edge, mem⟩
      obtain ⟨k, port⟩ := (perfect.ports y).mp (M.edge_vert (M.symm edge))
      have locate (v : I) (hv : y ∈ (T v).vertices) : k = v := by
        by_contra hn
        exact Set.disjoint_left.mp (apart k v hn) port.1 hv
      rcases mem with mem | mem
      · have port' : (T i).IsPort y := locate i mem ▸ port
        obtain ⟨b, rfl⟩ := ordinary_port_has_label (T i) (order i) (lengths i) port'
        exact (no_internal_124_edge T order lengths perfect noFour i edge).elim
      · have port' : (T j).IsPort y := locate j mem ▸ port
        obtain ⟨b, rfl⟩ := ordinary_port_has_label (T j) (order j) (lengths j) port'
        exact noThird a b edge
    · rintro (rfl | rfl)
      · exact ⟨_, first, Or.inr (original_isPort T order lengths j r).1⟩
      · exact ⟨_, second, Or.inr (original_isPort T order lengths j s).1⟩
  have internal' (a : Fin 4) :
      (∃ y, M.Adj (originalPort T order j a) y ∧ y ∈ (T i).vertices ∪ (T j).vertices) ↔
        a = r ∨ a = s := by
    constructor
    · rintro ⟨y, edge, mem⟩
      obtain ⟨k, port⟩ := (perfect.ports y).mp (M.edge_vert (M.symm edge))
      have locate (v : I) (hv : y ∈ (T v).vertices) : k = v := by
        by_contra hn
        exact Set.disjoint_left.mp (apart k v hn) port.1 hv
      rcases mem with mem | mem
      · have port' : (T i).IsPort y := locate i mem ▸ port
        obtain ⟨b, rfl⟩ := ordinary_port_has_label (T i) (order i) (lengths i) port'
        rcases noThird b a (M.symm edge) with rfl | rfl
        · exact Or.inl (originalPort_injective T order lengths j
            (perfect.matching.eq_of_adj_left (M.symm edge) first))
        · exact Or.inr (originalPort_injective T order lengths j
            (perfect.matching.eq_of_adj_left (M.symm edge) second))
      · have port' : (T j).IsPort y := locate j mem ▸ port
        obtain ⟨b, rfl⟩ := ordinary_port_has_label (T j) (order j) (lengths j) port'
        exact (no_internal_124_edge T order lengths perfect noFour j edge).elim
    · rintro (rfl | rfl)
      · exact ⟨_, M.symm first, Or.inl (original_isPort T order lengths i p).1⟩
      · exact ⟨_, M.symm second, Or.inl (original_isPort T order lengths i q).1⟩
  obtain ⟨far, swap, numbered⟩ := bc_numbering p q r s hpq hrs hb hc
  have ends : M.Adj (mergedLabel parts orders (false, 2))
        (mergedLabel parts orders (true, absorbedCEnd far swap)) ∧
      M.Adj (mergedLabel parts orders (false, 4))
        (mergedLabel parts orders (true, absorbedCEnd far (!swap))) := by
    rcases numbered with ⟨rfl, rfl, er, es⟩ | ⟨rfl, rfl, es, er⟩
    · exact ⟨er ▸ first, es ▸ second⟩
    · exact ⟨es ▸ second, er ▸ first⟩
  let K := ReducedComponent.merged parts orders lens (apart i j ne) far swap
    (M.adj_sub ends.1) (M.adj_sub ends.2)
  let old (a : Fin 4) : Bool × Fin 4 :=
    ((mergedPort far a).1, ⟨(mergedPort far a).2.val - 2, by omega⟩)
  have oldTable : ∀ far a, (mergedPort far a).2.val ≥ 2 := by decide
  have oldEq (a : Fin 4) : mergedPort far a = ((old a).1, ordinaryLabel (old a).2) := by
    refine Prod.ext rfl ?_
    apply Fin.ext
    have h := oldTable far a
    change (mergedPort far a).2.val = (mergedPort far a).2.val - 2 + 2
    omega
  have portEq (a : Fin 4) :
      K.port a = mergedLabel parts orders ((old a).1, ordinaryLabel (old a).2) :=
    congrArg (mergedLabel parts orders) (oldEq a)
  have survive (b : Bool) (a : Fin 4) :
      (∃ c, mergedPort far c = (b, ordinaryLabel a)) ↔
        ¬ ∃ y, M.Adj (mergedLabel parts orders (b, ordinaryLabel a)) y ∧ y ∈ K.carrier := by
    rw [surviving_numbering far swap]
    cases b
    · change (a ≠ 0 ∧ a ≠ 2) ↔ ¬ ∃ y, M.Adj (originalPort T order i a) y ∧
          y ∈ (T i).vertices ∪ (T j).vertices
      rw [internal a, not_or]
      rcases numbered with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
      · rfl
      · exact and_comm
    · change (ordinaryLabel a ≠ absorbedCEnd far swap ∧
          ordinaryLabel a ≠ absorbedCEnd far (!swap)) ↔
        ¬ ∃ y, M.Adj (originalPort T order j a) y ∧ y ∈ (T i).vertices ∪ (T j).vertices
      rw [internal' a, not_or]
      have inj : Function.Injective ordinaryLabel := fun _ _ eq ↦
        Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq))
      rcases numbered with ⟨_, _, er, es⟩ | ⟨_, _, es, er⟩
      · rw [← er, ← es, inj.ne_iff, inj.ne_iff]
      · rw [← er, ← es, inj.ne_iff, inj.ne_iff, and_comm]
  refine ⟨K, rfl, rfl, ?_, ?_⟩
  · intro a b eq
    have ht := physical (old a) (old b) ((portEq a).symm.trans (eq.trans (portEq b)))
    have h : ∀ f : Bool, Function.Injective (mergedPort f) := by decide
    exact h far ((oldEq a).trans (ht ▸ (oldEq b).symm))
  · intro x
    constructor
    · rintro ⟨a, rfl⟩
      rw [portEq a]
      refine ⟨?_, (survive (old a).1 (old a).2).mp ⟨a, oldEq a⟩⟩
      cases (old a).1
      · exact ⟨i, Or.inl rfl, original_isPort T order lengths i _⟩
      · exact ⟨j, Or.inr rfl, original_isPort T order lengths j _⟩
    · rintro ⟨⟨k, hk, port⟩, external⟩
      rcases hk with hk | hk
      · subst k
        obtain ⟨a, rfl⟩ := ordinary_port_has_label (T i) (order i) (lengths i) port
        obtain ⟨b, hb⟩ := (survive false a).mpr external
        exact ⟨b, congrArg (mergedLabel parts orders) hb⟩
      · subst k
        obtain ⟨a, rfl⟩ := ordinary_port_has_label (T j) (order j) (lengths j) port
        obtain ⟨b, hb⟩ := (survive true a).mpr external
        exact ⟨b, congrArg (mergedLabel parts orders) hb⟩

/-- The physical realization of the normalized quotient and its four ports per vertex. -/
structure PortContraction (T : I → Theta G) (M : G.Subgraph) (J : Type u) where
  block : I → J
  onto : Function.Surjective block
  sameBlock : ∀ i j, block i = block j ↔ i = j ∨ HasDoublePortEdge M (T i) (T j)
  part : J → ReducedComponent G
  carrier_eq : ∀ j x, x ∈ (part j).carrier ↔ ∃ i, block i = j ∧ x ∈ (T i).vertices
  merged_eq : ∀ j, (part j).isMerged = true ↔ ∃ i k, i ≠ k ∧ block i = j ∧ block k = j
  ports_eq : ∀ j x, (∃ p, (part j).port p = x) ↔
    (∃ i, block i = j ∧ (T i).IsPort x) ∧ ¬ ∃ y, M.Adj x y ∧ y ∈ (part j).carrier
  mate : J × Fin 4 → J × Fin 4
  paired : Function.Involutive mate
  edge : ∀ a, M.Adj ((part a.1).port a.2) ((part (mate a).1).port (mate a).2)
  loopless : ∀ a, (mate a).1 ≠ a.1
  simple : ∀ j, Function.Injective (fun p ↦ (mate (j, p)).1)

namespace PortContraction

variable {J : Type u} {T : I → Theta G}

/-- The graph of the residual port matching. -/
def graph (C : PortContraction T M J) : SimpleGraph J where
  Adj i j := ∃ p, (C.mate (i, p)).1 = j
  symm := by
    rintro i j ⟨p, rfl⟩
    exact ⟨(C.mate (i, p)).2, congrArg Prod.fst (C.paired (i, p))⟩
  loopless := fun i ⟨p, hp⟩ ↦ C.loopless (i, p) hp

/-- The four outgoing ports enumerate exactly the four distinct neighbors. -/
noncomputable def neighbors (C : PortContraction T M J) (j : J) :
    Fin 4 ≃ C.graph.neighborSet j :=
  Equiv.ofBijective (fun p ↦ ⟨(C.mate (j, p)).1, ⟨p, rfl⟩⟩)
    ⟨fun _ _ eq ↦ C.simple j (congrArg Subtype.val eq),
      fun ⟨_, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩⟩

/-- Contraction does not increase the number of components. -/
theorem card_le [Finite I] (C : PortContraction T M J) : Nat.card J ≤ Nat.card I :=
  Nat.card_le_card_of_surjective C.block C.onto

end PortContraction

set_option maxHeartbeats 1000000 in
private theorem contraction_of_parts {J : Type u} (block : I → J)
    (onto : Function.Surjective block)
    (same : ∀ i j, block i = block j ↔ i = j ∨ HasDoublePortEdge M (T i) (T j))
    (part : J → ReducedComponent G)
    (carrier : ∀ b x, x ∈ (part b).carrier ↔ ∃ i, block i = b ∧ x ∈ (T i).vertices)
    (merged : ∀ b, (part b).isMerged = true ↔ ∃ i j, i ≠ j ∧ block i = b ∧ block j = b)
    (injective : ∀ b, Function.Injective (part b).port)
    (ports : ∀ b x, (∃ p, (part b).port p = x) ↔
      (∃ i, block i = b ∧ (T i).IsPort x) ∧ ¬ ∃ y, M.Adj x y ∧ y ∈ (part b).carrier)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (perfect : IsPortPerfectMatching T M) (eight : ¬ HasCycleLength G 8)
    (sixteen : ¬ HasCycleLength G 16) : Nonempty (PortContraction T M J) := by
  classical
  have portMem (b : J) (p : Fin 4) : (part b).port p ∈ (part b).carrier := by
    obtain ⟨⟨i, hi, hp⟩, _⟩ := (ports b _).mp ⟨p, rfl⟩
    exact (carrier b _).mpr ⟨i, hi, hp.1⟩
  have disjoint {b c : J} (ne : b ≠ c) : Disjoint (part b).carrier (part c).carrier := by
    apply Set.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i, hi, hv⟩ := (carrier b v).mp hv
    obtain ⟨j, hj, hw⟩ := (carrier c v).mp hw
    exact Set.disjoint_left.mp (apart i j (fun eq ↦ ne (hi.symm.trans (eq ▸ hj)))) hv hw
  let physical (a : J × Fin 4) := (part a.1).port a.2
  have physInj : Function.Injective physical := by
    rintro ⟨b, p⟩ ⟨c, q⟩ eq
    change (part b).port p = (part c).port q at eq
    have h : b = c := by
      by_contra ne
      exact Set.disjoint_left.mp (disjoint ne) (portMem b p) (eq.symm ▸ portMem c q)
    subst c
    exact congrArg (fun p ↦ (b, p)) (injective b eq)
  have existsMate (a : J × Fin 4) : ∃ c : J × Fin 4, M.Adj (physical a) (physical c) := by
    obtain ⟨⟨i, _, hp⟩, external⟩ := (ports a.1 (physical a)).mp ⟨a.2, rfl⟩
    obtain ⟨y, edge, _⟩ := perfect.matching ((perfect.ports (physical a)).mpr ⟨i, hp⟩)
    obtain ⟨j, hy⟩ := (perfect.ports y).mp (M.edge_vert (M.symm edge))
    have hblock : block j ≠ a.1 :=
      fun h ↦ external ⟨y, edge, (carrier _ _).mpr ⟨j, h, hy.1⟩⟩
    have hyExt : ¬ ∃ z, M.Adj y z ∧ z ∈ (part (block j)).carrier := by
      rintro ⟨z, yz, hz⟩
      have eq : (part a.1).port a.2 = z :=
        perfect.matching.eq_of_adj_left (M.symm edge) yz
      exact Set.disjoint_left.mp (disjoint hblock.symm) (portMem a.1 a.2) (eq.symm ▸ hz)
    obtain ⟨q, eq⟩ := (ports (block j) y).mpr ⟨⟨j, rfl, hy⟩, hyExt⟩
    refine ⟨(block j, q), ?_⟩
    change M.Adj (physical a) ((part (block j)).port q)
    rwa [eq]
  choose mate edges using existsMate
  have paired (a : J × Fin 4) : mate (mate a) = a :=
    physInj (perfect.matching.eq_of_adj_left (edges _) (M.symm (edges _)))
  have loopless (a : J × Fin 4) : (mate a).1 ≠ a.1 := by
    intro eq
    exact ((ports a.1 (physical a)).mp ⟨a.2, rfl⟩).2
      ⟨physical (mate a), edges a, eq ▸ portMem (mate a).1 (mate a).2⟩
  have simple (b : J) : Function.Injective (fun p ↦ (mate (b, p)).1) := by
    intro p q sameTarget
    by_contra ne
    let c := (mate (b, p)).1
    have cb : c ≠ b := loopless (b, p)
    have first : M.Adj ((part b).port p) ((part c).port (mate (b, p)).2) := edges (b, p)
    have second : M.Adj ((part b).port q) ((part c).port (mate (b, q)).2) := by
      change (mate (b, p)).1 = (mate (b, q)).1 at sameTarget
      simpa only [c, physical, Prod.fst, Prod.snd, ← sameTarget] using edges (b, q)
    have different : s((part b).port p, (part c).port (mate (b, p)).2) ≠
        s((part b).port q, (part c).port (mate (b, q)).2) := by
      intro eq
      rw [Sym2.mk_eq_mk_iff] at eq
      rcases eq with eq | eq
      · exact ne (injective b (congrArg Prod.fst eq))
      · have h : (part b).port p = (part c).port (mate (b, q)).2 := congrArg Prod.fst eq
        exact Set.disjoint_left.mp (disjoint cb.symm) (portMem b p)
          (h.symm ▸ portMem c (mate (b, q)).2)
    by_cases hm : (part b).isMerged = true ∨ (part c).isMerged = true
    · exact (ReducedComponent.eight_or_sixteen_of_residual_double _ _ (disjoint cb.symm)
        hm perfect.matching first second different).elim eight sixteen
    have original {d : J} (notMerged : (part d).isMerged ≠ true) (p : Fin 4)
        (i : I) (hi : block i = d) : (T i).IsPort ((part d).port p) := by
      obtain ⟨⟨j, hj, hp⟩, _⟩ := (ports d _).mp ⟨p, rfl⟩
      have eq : j = i := by
        by_contra ne
        exact notMerged ((merged d).mpr ⟨j, i, ne, hj, hi⟩)
      exact eq ▸ hp
    obtain ⟨i, hi⟩ := onto b
    obtain ⟨j, hj⟩ := onto c
    have hD : HasDoublePortEdge M (T i) (T j) := ⟨_, _, _, _,
      original (fun h ↦ hm (Or.inl h)) p i hi, original (fun h ↦ hm (Or.inl h)) q i hi,
      original (fun h ↦ hm (Or.inr h)) _ j hj, original (fun h ↦ hm (Or.inr h)) _ j hj,
      first, second, different⟩
    exact cb (hj.symm.trans (((same i j).mpr (Or.inr hD)).symm.trans hi))
  exact ⟨⟨block, onto, same, part, carrier, merged, ports, mate, paired, edges, loopless, simple⟩⟩

set_option maxHeartbeats 1200000 in
include lengths in
/-- A perfect port matching on disjoint `124` thetas either yields a short
power cycle, or contracts to a simple four-port quotient. -/
theorem cycle_or_port_contraction
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (perfect : IsPortPerfectMatching T M) :
    HasCycleLength G 4 ∨ HasCycleLength G 8 ∨ HasCycleLength G 16 ∨
      ∃ J : Type u, Nonempty (PortContraction T M J) := by
  classical
  by_cases four : HasCycleLength G 4
  · exact Or.inl four
  by_cases eight : HasCycleLength G 8
  · exact Or.inr (Or.inl eight)
  by_cases sixteen : HasCycleLength G 16
  · exact Or.inr (Or.inr (Or.inl sixteen))
  have noInternal {i : I} {x y : V} (hx : (T i).IsPort x) (hy : y ∈ (T i).vertices)
      (edge : M.Adj x y) : False := by
    obtain ⟨k, hk⟩ := (perfect.ports y).mp (M.edge_vert (M.symm edge))
    have ki : k = i := by
      by_contra ne
      exact Set.disjoint_left.mp (apart k i ne) hk.1 hy
    subst k
    obtain ⟨p, rfl⟩ := ordinary_port_has_label (T i) (order i) (lengths i) hx
    obtain ⟨q, rfl⟩ := ordinary_port_has_label (T i) (order i) (lengths i) hk
    exact no_internal_124_edge T order lengths perfect four i edge
  let D (i j : I) := HasDoublePortEdge M (T i) (T j)
  have irreflexive (i : I) : ¬ D i i := by
    rintro ⟨x, x', y, y', hx, _, hy, _, edge, _, _⟩
    exact noInternal hx hy.1 edge
  have unique {i j k : I} (h : D i j) (h' : D i k) : j = k :=
    double_port_edge_neighbor_unique T order lengths apart perfect.matching eight
      (show i ≠ j from fun eq ↦ irreflexive i (eq.symm ▸ h))
      (show i ≠ k from fun eq ↦ irreflexive i (eq.symm ▸ h')) h h'
  let R : Setoid I :=
    ⟨fun i j ↦ i = j ∨ D i j, ⟨fun _ ↦ Or.inl rfl,
      fun h ↦ h.elim (fun eq ↦ Or.inl eq.symm) (fun d ↦ Or.inr d.symm), by
        intro i j k h h'
        change i = j ∨ D i j at h
        change j = k ∨ D j k at h'
        rcases h with rfl | h
        · exact h'
        rcases h' with rfl | h'
        · exact Or.inr h
        exact Or.inl (unique h.symm h')⟩⟩
  let J := Quotient R
  let block : I → J := Quotient.mk R
  have onto : Function.Surjective block := Quotient.mk_surjective
  have same (i j : I) : block i = block j ↔ i = j ∨ D i j := by
    change Quotient.mk R i = Quotient.mk R j ↔ R.r i j
    exact ⟨Quotient.exact, Quotient.sound⟩
  have makePart (b : J) : ∃ K : ReducedComponent G,
      (∀ x, x ∈ K.carrier ↔ ∃ i, block i = b ∧ x ∈ (T i).vertices) ∧
      (K.isMerged = true ↔ ∃ i j, i ≠ j ∧ block i = b ∧ block j = b) ∧
      Function.Injective K.port ∧
      ∀ x, (∃ p, K.port p = x) ↔
        (∃ i, block i = b ∧ (T i).IsPort x) ∧ ¬ ∃ y, M.Adj x y ∧ y ∈ K.carrier := by
    obtain ⟨i, rfl⟩ := onto b
    by_cases hd : ∃ j, D i j
    · obtain ⟨j, double⟩ := hd
      have ne : i ≠ j := fun eq ↦ irreflexive i (eq.symm ▸ double)
      have bj : block j = block i := (same j i).mpr (Or.inr double.symm)
      have indices (k : I) : block k = block i ↔ k = i ∨ k = j := by
        constructor
        · intro eq
          exact ((same k i).mp eq).elim Or.inl (fun h ↦ Or.inr (unique h.symm double))
        · rintro (rfl | rfl)
          · rfl
          · exact bj
      obtain ⟨x, x', y, y', hx, hx', hy, hy', edge, edge', different⟩ := double
      let parts : Bool → Theta G := fun b ↦ Bool.rec (T i) (T j) b
      let orders : Bool → Equiv.Perm (Fin 3) := fun b ↦ Bool.rec (order i) (order j) b
      have lens : ∀ b a, ((parts b).route (orders b a)).length =
          SmallShape.arms124.armLength a := by
        intro b a
        cases b
        · exact lengths i a
        · exact lengths j a
      rcases eight_cycle_or_BC_of_parallel_matching parts orders lens (apart i j ne)
        perfect.matching hx hx' hy hy' edge edge' different with cycle | turns
      · exact (eight cycle).elim
      obtain ⟨p, q, r, s, ep, eq, er, es, bc⟩ := turns
      rw [← ep, ← er] at edge
      rw [← eq, ← es] at edge'
      rw [← ep, ← eq, ← er, ← es] at different
      have hpq : p ≠ q := by
        rintro rfl
        exact different (by rw [perfect.matching.eq_of_adj_left edge edge'])
      have hrs : r ≠ s := by
        rintro rfl
        exact different (by rw [perfect.matching.eq_of_adj_right edge edge'])
      have merged : ∃ K : ReducedComponent G, K.isMerged = true ∧
          K.carrier = (T i).vertices ∪ (T j).vertices ∧ Function.Injective K.port ∧
          ∀ x, (∃ a, K.port a = x) ↔
            (∃ k, (k = i ∨ k = j) ∧ (T k).IsPort x) ∧
            ¬ ∃ y, M.Adj x y ∧ y ∈ K.carrier := by
        rcases bc with ⟨hb, hc⟩ | ⟨hc, hb⟩
        · exact absorb_oriented_pair T order lengths apart perfect four eight ne
            hpq hrs hb hc edge edge'
        · obtain ⟨K, hm, hcarr, hinj, hports⟩ :=
            absorb_oriented_pair T order lengths apart perfect four eight ne.symm
              hrs hpq hb hc (M.symm edge) (M.symm edge')
          exact ⟨K, hm, hcarr.trans (Set.union_comm _ _), hinj,
            fun v ↦ by simpa only [or_comm (a := _ = j) (b := _ = i)] using hports v⟩
      obtain ⟨K, hm, hc, hinj, hports⟩ := merged
      refine ⟨K, ?_, ?_, hinj, ?_⟩
      · intro v
        rw [hc]
        simp only [indices, Set.mem_union]
        constructor
        · rintro (hi | hj)
          · exact ⟨i, Or.inl rfl, hi⟩
          · exact ⟨j, Or.inr rfl, hj⟩
        · rintro ⟨k, hk, hk'⟩
          rcases hk with hk | hk
          · exact Or.inl (hk ▸ hk')
          · exact Or.inr (hk ▸ hk')
      · exact ⟨fun _ ↦ ⟨i, j, ne, rfl, bj⟩, fun _ ↦ hm⟩
      · simpa only [indices] using hports
    · have indices (k : I) : block k = block i ↔ k = i :=
        ⟨fun eq ↦ ((same k i).mp eq).elim id (fun d ↦ (hd ⟨k, d.symm⟩).elim),
          fun eq ↦ congrArg block eq⟩
      refine ⟨.ordinary (T i) (order i) (lengths i), ?_, ?_,
        originalPort_injective T order lengths i, ?_⟩
      · intro v
        simp [ReducedComponent.carrier, indices]
      · simp [ReducedComponent.isMerged, indices]
      · intro v
        change (∃ p, originalPort T order i p = v) ↔ _
        simp only [indices, exists_eq_left, ReducedComponent.carrier]
        exact ⟨fun ⟨p, eq⟩ ↦ ⟨eq ▸ original_isPort T order lengths i p,
          fun ⟨y, edge, hy⟩ ↦ noInternal (eq ▸ original_isPort T order lengths i p) hy edge⟩,
          fun h ↦ ordinary_port_has_label (T i) (order i) (lengths i) h.1⟩
  choose part carrier merged injective ports using makePart
  exact Or.inr (Or.inr (Or.inr ⟨J, contraction_of_parts T block onto same part
    carrier merged injective ports apart perfect eight sixteen⟩))

end Contraction

/-- The number of original thetas in the component of a turn. -/
def turnWeight : Turn → ℕ
  | .A | .B | .C | .D => 1
  | .P | .L | .R => 2

/-- All totals obtained by choosing one listed contribution at each turn. -/
def turnTotals : List Turn → Finset ℕ
  | [] => {0}
  | t :: ts => (turnSpectrum t).biUnion fun x => (turnTotals ts).image (x + ·)

private theorem mem_turnTotals_cons {t : Turn} {ts : List Turn} {n : ℕ} :
    n ∈ turnTotals (t :: ts) ↔
      ∃ x ∈ turnSpectrum t, ∃ y ∈ turnTotals ts, x + y = n := by
  simp [turnTotals, and_comm]

/-- Membership in the sumset gives ordered contribution choices. -/
theorem mem_turnTotals_iff (ts : List Turn) (n : ℕ) :
    n ∈ turnTotals ts ↔
      ∃ xs : List ℕ, List.Forall₂ (fun t x ↦ x ∈ turnSpectrum t) ts xs ∧ xs.sum = n := by
  induction ts generalizing n with
  | nil => simp [turnTotals, eq_comm]
  | cons t ts ih =>
    rw [mem_turnTotals_cons]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨ys, hys, rfl⟩ := (ih y).mp hy
      exact ⟨x :: ys, .cons hx hys, rfl⟩
    · rintro ⟨xs, hxs, rfl⟩
      cases hxs with
      | cons hx hys => exact ⟨_, hx, _, (ih _).mpr ⟨_, hys, rfl⟩, rfl⟩

private theorem totals_congr {ts us : List Turn} (eq : turnTotals ts = turnTotals us)
    (t : Turn) : turnTotals (t :: ts) = turnTotals (t :: us) := by
  simp only [turnTotals, eq]

private theorem totals_perm {ts us : List Turn} (perm : ts.Perm us) :
    turnTotals ts = turnTotals us := by
  induction perm with
  | nil => rfl
  | cons t _ ih => exact totals_congr ih t
  | swap x y ts =>
    ext n
    simp only [mem_turnTotals_cons]
    constructor <;> rintro ⟨a, ha, b, ⟨c, hc, d, hd, rfl⟩, rfl⟩
    · exact ⟨c, hc, a + d, ⟨a, ha, d, hd, rfl⟩, by omega⟩
    · exact ⟨c, hc, a + d, ⟨a, ha, d, hd, rfl⟩, by omega⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem turnSpectrum_bound (t : Turn) (x : ℕ) (hx : x ∈ turnSpectrum t) :
    x ≤ 6 * turnWeight t := by
  cases t <;> simp [turnSpectrum, turnWeight, mergedSpectrum, Finset.mem_insert] at hx ⊢ <;> omega

private theorem replace_P (ts : List Turn) :
    turnTotals (.P :: ts) = turnTotals (.A :: .A :: ts) := by
  have split : ∀ x : Fin 13,
      x.val ∈ turnSpectrum .P ↔
        ∃ a b : Fin 7, a.val ∈ turnSpectrum .A ∧ b.val ∈ turnSpectrum .A ∧
          a.val + b.val = x.val := by decide
  ext n
  simp only [mem_turnTotals_cons]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hx' : x < 13 := Nat.lt_succ_of_le (turnSpectrum_bound .P x hx)
    obtain ⟨a, b, ha, hb, eq⟩ := (split ⟨x, hx'⟩).mp hx
    change a.val + b.val = x at eq
    exact ⟨a.val, ha, b.val + y, ⟨b.val, hb, y, hy, rfl⟩, by omega⟩
  · rintro ⟨a, ha, _, ⟨b, hb, y, hy, rfl⟩, rfl⟩
    have ha' : a < 7 := Nat.lt_succ_of_le (turnSpectrum_bound .A a ha)
    have hb' : b < 7 := Nat.lt_succ_of_le (turnSpectrum_bound .A b hb)
    have hx := (split ⟨a+b, by omega⟩).mpr ⟨⟨a,ha'⟩, ⟨b,hb'⟩, ha,hb,rfl⟩
    exact ⟨a+b, hx, y, hy, by omega⟩

private theorem normalize_turns (ts : List Turn)
    (good : ∀ t ∈ ts, t = .A ∨ t = .C ∨ t = .P) :
    ∃ us : List Turn, (∀ t ∈ us, t = .A ∨ t = .C) ∧
      us.length = (ts.map turnWeight).sum ∧ (.C ∈ us ↔ .C ∈ ts) ∧
      turnTotals ts = turnTotals us := by
  induction ts with
  | nil => exact ⟨[], by simp, rfl, Iff.rfl, rfl⟩
  | cons t ts ih =>
    obtain ⟨us, hu, len, c, eq⟩ := ih (fun a ha ↦ good a (List.mem_cons_of_mem _ ha))
    rcases good t (by simp) with rfl | rfl | rfl
    · exact ⟨.A :: us, by simpa using hu, by simp [len, turnWeight, Nat.add_comm],
        by simpa using c, totals_congr eq _⟩
    · exact ⟨.C :: us, by simpa using hu, by simp [len, turnWeight, Nat.add_comm],
        by simp, totals_congr eq _⟩
    · exact ⟨.A :: .A :: us, by simpa using hu, by simp [len, turnWeight]; omega,
        by simpa using c, (totals_congr eq _).trans (replace_P us)⟩

private def acTurns (a c : ℕ) := List.replicate a Turn.A ++ List.replicate c Turn.C

private theorem ac_profile (ts : List Turn) (good : ∀ t ∈ ts, t = .A ∨ t = .C) :
    ∃ a c, ts.Perm (acTurns a c) ∧ ts.length = a + c ∧ (.C ∈ ts ↔ 0 < c) := by
  induction ts with
  | nil => exact ⟨0, 0, .nil, rfl, by simp⟩
  | cons t ts ih =>
    obtain ⟨a, c, perm, len, hc⟩ := ih (fun s hs ↦ good s (List.mem_cons_of_mem _ hs))
    rcases good t (by simp) with rfl | rfl
    · exact ⟨a+1, c, perm.cons _, by simp [len]; omega, by simpa using hc⟩
    · have move : (Turn.C :: acTurns a c).Perm (acTurns a (c+1)) :=
        (List.perm_middle (a := Turn.C) (l₁ := List.replicate a Turn.A)
          (l₂ := List.replicate c Turn.C)).symm
      exact ⟨a, c+1, (perm.cons _).trans move, by simp [len]; omega, by simp⟩

private theorem extend_interval {ts : List Turn} {t : Turn} {l u a b : ℕ}
    (cover : ∀ n, l ≤ n → n ≤ u → n ∈ turnTotals ts) (wide : l+3 ≤ u)
    (ab : a ≤ b)
    (step : ∀ n, a ≤ n → n ≤ b+3 → ∃ x ∈ turnSpectrum t, x ≤ n ∧ n ≤ x+3)
    {n : ℕ} (lower : l+a ≤ n) (upper : n ≤ u+b) :
    n ∈ turnTotals (t :: ts) := by
  let z := min (n-l) (b+3)
  have hz : n-l ≤ z + (u-l-3) := by dsimp [z]; omega
  obtain ⟨x, hx, h₁, h₂⟩ := step z (by dsimp [z]; omega) (by dsimp [z]; omega)
  exact mem_turnTotals_cons.mpr ⟨x, hx, n-x, cover _ (by dsimp [z] at h₁; omega)
    (by omega), by dsimp [z] at h₁; omega⟩

private def turnMin : Turn → ℕ
  | .A | .D | .L | .R => 3
  | .B => 4
  | .C => 2
  | .P => 6

private def turnMax : Turn → ℕ
  | .A | .C => 6
  | .B | .D => 5
  | .P | .L => 12
  | .R => 11

private theorem turn_interval_step (t : Turn) :
    ∀ n, turnMin t ≤ n → n ≤ turnMax t + 3 →
      ∃ x ∈ turnSpectrum t, x ≤ n ∧ n ≤ x + 3 := by
  have checked : ∀ n : Fin 16, turnMin t ≤ n.val → n.val ≤ turnMax t + 3 →
      ∃ x : Fin 13, x.val ∈ turnSpectrum t ∧ x.val ≤ n.val ∧ n.val ≤ x.val + 3 := by
    cases t <;> decide
  have bound : turnMax t ≤ 12 := by cases t <;> decide
  intro n hn hN
  obtain ⟨x, hx, h₁, h₂⟩ := checked ⟨n, by omega⟩ hn hN
  exact ⟨x.val, hx, h₁, h₂⟩

private def acLower (ts : List Turn) := 3 * ts.length - if .C ∈ ts then 1 else 0

/-- Bit `n` records that the sum `n` is attainable. Shifts add one contribution. -/
private def shiftTotals (bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (bits <<< x) ||| shiftTotals bits xs

private theorem testBit_shiftTotals (bits n : ℕ) (xs : List ℕ) :
    (shiftTotals bits xs).testBit n = true ↔
      ∃ x ∈ xs, ∃ y, bits.testBit y = true ∧ x + y = n := by
  induction xs with
  | nil => simp [shiftTotals]
  | cons x xs ih =>
    simp only [shiftTotals, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (⟨h, hb⟩ | other)
      · exact Or.inl ⟨n-x, hb, by omega⟩
      · exact Or.inr other
    · rintro (⟨y, hb, rfl⟩ | other)
      · exact Or.inl ⟨by omega, by simpa using hb⟩
      · exact Or.inr other

private def turnBits : List Turn → ℕ
  | [] => 1
  | t :: ts => shiftTotals (turnBits ts) ((List.range 13).filter fun x ↦ x ∈ turnSpectrum t)

private theorem testBit_turnBits (ts : List Turn) (n : ℕ) :
    (turnBits ts).testBit n = true ↔ n ∈ turnTotals ts := by
  induction ts generalizing n with
  | nil => simp [turnBits, turnTotals, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | cons t ts ih =>
    simp only [turnBits, testBit_shiftTotals, List.mem_filter, List.mem_range,
      decide_eq_true_eq, ih, mem_turnTotals_cons]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, y, hy, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      have bound := turnSpectrum_bound t x hx
      have wt : turnWeight t ≤ 2 := by cases t <;> decide
      exact ⟨x, ⟨by omega, hx⟩, y, hy, rfl⟩

set_option maxHeartbeats 2000000 in
private theorem ac_cover (ts : List Turn) (good : ∀ t ∈ ts, t = .A ∨ t = .C)
    (large : 7 ≤ ts.length) :
    ∀ n, acLower ts ≤ n → n ≤ 6 * ts.length → n ∈ turnTotals ts := by
  induction ts with
  | nil => simp at large
  | cons t ts ih =>
    by_cases base : (t :: ts).length = 7
    · obtain ⟨a, c, perm, len, hc⟩ := ac_profile (t :: ts) good
      rw [totals_perm perm]
      have checked : ∀ c : Fin 8, ∀ n : Fin 43,
          21 - (if 0 < c.val then 1 else 0) ≤ n.val →
          (turnBits (acTurns (7-c.val) c.val)).testBit n.val = true := by decide +kernel
      intro n hlo hhi
      simp only [acLower, base, hc] at hlo
      have eq : 7-c = a := by omega
      simpa only [testBit_turnBits, eq] using checked ⟨c, by omega⟩ ⟨n, by omega⟩ hlo
    · have len : 7 ≤ ts.length := by simp only [List.length_cons] at base large; omega
      have cover := ih (fun s hs ↦ good s (List.mem_cons_of_mem _ hs)) len
      have wide : acLower ts + 3 ≤ 6 * ts.length := by unfold acLower; omega
      intro n hn hN
      have extend (hl : acLower ts + turnMin t ≤ n)
          (hh : n ≤ 6 * ts.length + turnMax t) : n ∈ turnTotals (t :: ts) :=
        extend_interval cover wide (by cases t <;> decide) (turn_interval_step t) hl hh
      rcases good t (by simp) with rfl | rfl
      · apply extend
        · change 3 * ts.length - (if .C ∈ ts then 1 else 0) + 3 ≤ n
          by_cases hc : .C ∈ ts <;> simp [acLower, hc] at hn ⊢ <;> omega
        · simp [turnMax, List.length_cons] at hN ⊢
          omega
      · apply extend
        · simp only [acLower, List.length_cons, List.mem_cons, true_or, if_true,
            turnMin] at hn ⊢
          omega
        · simp [turnMax, List.length_cons] at hN ⊢
          omega

set_option maxHeartbeats 3000000 in
private theorem small_ac_hit (x y : Turn) (a c : ℕ) (positive : 0 < a+c)
    (small : a+c ≤ 6) (allowed : x ≠ .B ∨ y ≠ .B ∨ 0 < c) :
    ∃ k, 2 ≤ k ∧ 2^k ∈ turnTotals (x :: y :: acTurns a c) := by
  have checked : ∀ a c : Fin 7, 0 < a.val+c.val → a.val+c.val ≤ 6 →
      (x ≠ .B ∨ y ≠ .B ∨ 0 < c.val) →
      let bits := turnBits (x :: y :: acTurns a.val c.val)
      bits.testBit 8 = true ∨ bits.testBit 16 = true ∨ bits.testBit 32 = true := by
    cases x <;> cases y <;> decide +kernel
  rcases checked ⟨a, by omega⟩ ⟨c, by omega⟩ positive small allowed with h | h | h
  · exact ⟨3, by decide, (testBit_turnBits _ _).mp h⟩
  · exact ⟨4, by decide, (testBit_turnBits _ _).mp h⟩
  · exact ⟨5, by decide, (testBit_turnBits _ _).mp h⟩

private theorem power_in_weight_interval (W : ℕ) (large : 3 ≤ W) :
    ∃ k, 2 ≤ k ∧ 3*W+1 ≤ 2^k ∧ 2^k ≤ 6*W-2 := by
  let j := Nat.log 2 (3*W)
  have below := Nat.pow_log_le_self 2 (x := 3*W) (by omega)
  have above : 3*W < 2^(j+1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (3*W)
  have nodvd : ¬ 3 ∣ 2^j := fun h ↦ (by decide : ¬ (3 : ℕ) ∣ 2)
    (Nat.prime_three.dvd_of_dvd_pow h)
  have strict : 2^j < 3*W := lt_of_le_of_ne below (fun eq ↦ nodvd (eq.symm ▸ dvd_mul_right 3 W))
  have kpos : 2 ≤ j+1 := by
    by_contra! h
    have hj : j = 0 := by omega
    rw [hj] at above
    norm_num at above
    omega
  refine ⟨j+1, kpos, by omega, ?_⟩
  rw [pow_succ]
  omega

/-- On a circle of at least three components, two unrestricted turns can be
combined with the remaining A, C, P turns to give a power of two, provided the
two turns are not both B or there is a C among the remaining turns. -/
theorem two_arbitrary_turns_hit_power (x y : Turn) (ts : List Turn) (nonempty : ts ≠ [])
    (good : ∀ t ∈ ts, t = .A ∨ t = .C ∨ t = .P)
    (allowed : x ≠ .B ∨ y ≠ .B ∨ .C ∈ ts) :
    ∃ k ≥ 2, 2^k ∈ turnTotals (x :: y :: ts) := by
  obtain ⟨us, hu, len, hc, eq⟩ := normalize_turns ts good
  rw [totals_congr (totals_congr eq y) x]
  rw [← hc] at allowed
  by_cases large : 7 ≤ us.length
  · let W := us.length + turnWeight x + turnWeight y
    have wx : 1 ≤ turnWeight x := by cases x <;> decide
    have wy : 1 ≤ turnWeight y := by cases y <;> decide
    obtain ⟨k, hk, hlo, hhi⟩ := power_in_weight_interval W (by dsimp [W]; omega)
    have cover := ac_cover us hu large
    have wide : acLower us + 3 ≤ 6 * us.length := by unfold acLower; omega
    have wide' : acLower us + turnMin y + 3 ≤ 6 * us.length + turnMax y := by
      have : turnMin y ≤ turnMax y := by cases y <;> decide
      omega
    have low (t : Turn) : turnMin t ≤ 3 * turnWeight t + (if t = .B then 1 else 0) := by
      cases t <;> decide
    have high (t : Turn) : 6 * turnWeight t - 1 ≤ turnMax t := by cases t <;> decide
    have min_le_max (t : Turn) : turnMin t ≤ turnMax t := by cases t <;> decide
    refine ⟨k, hk, extend_interval (fun n hl hh ↦
      extend_interval cover wide (min_le_max y) (turn_interval_step y) hl hh)
      wide' (min_le_max x) (turn_interval_step x) ?_ ?_⟩
    · have hx := low x
      have hy := low y
      change 3 * us.length - (if .C ∈ us then 1 else 0) + turnMin y + turnMin x ≤ 2^k
      dsimp [W] at hlo
      have bx : (if x = .B then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
      have by' : (if y = .B then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
      rcases allowed with h | h | h <;> simp only [h, if_false, if_true] at * <;> omega
    · have hx := high x
      have hy := high y
      dsimp [W] at hhi
      omega
  · obtain ⟨a, c, perm, hlen, hC⟩ := ac_profile us hu
    rw [totals_congr (totals_congr (totals_perm perm) y) x]
    rw [hC] at allowed
    have positive : 0 < a+c := by
      cases ts with
      | nil => exact (nonempty rfl).elim
      | cons t ts =>
        have : 1 ≤ turnWeight t := by cases t <;> decide
        simp only [List.map_cons, List.sum_cons] at len
        omega
    exact small_ac_hit x y a c positive (by omega) allowed

section CycleLift

open Erdos64.HighEvenGirth

universe u
variable {V I J : Type u} {G : SimpleGraph V} {T : I → Theta G} {M : G.Subgraph}

/-- A visit to a quotient component, with its actual incoming and outgoing port indices. -/
structure PortVisit (J : Type*) where
  block : J
  entry : Fin 4
  exit : Fin 4
  distinct : entry ≠ exit

namespace PortContraction

variable (C : PortContraction T M J)

/-- The turn of a visit uses the ordinary or merged table of its component. -/
def visitTurn (a : PortVisit J) : Turn :=
  turn (C.part a.block).isMerged a.entry a.exit

/-- The specified exit and entry are paired by the residual matching. -/
def joins (a b : PortVisit J) : Prop :=
  C.mate (a.block, a.exit) = (b.block, b.entry)

/-- A simple quotient cycle written in cyclic order, with its physical ports. -/
def IsPortCycle (visits : List (PortVisit J)) : Prop :=
  3 ≤ visits.length ∧ (visits.map PortVisit.block).Nodup ∧
  visits.IsChain C.joins ∧ ∀ a ∈ visits.getLast?, ∀ b ∈ visits.head?, C.joins a b

private theorem carrier_disjoint {i j : J} (apart : ∀ a b, a ≠ b →
    Disjoint (T a).vertices (T b).vertices) (ne : i ≠ j) :
    Disjoint (C.part i).carrier (C.part j).carrier := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  obtain ⟨a, ha, hmem⟩ := (C.carrier_eq i v).mp hv
  obtain ⟨b, hb, hmem'⟩ := (C.carrier_eq j v).mp hw
  have different : a ≠ b := fun eq ↦ ne (ha.symm.trans (eq ▸ hb))
  exact Set.disjoint_left.mp (apart a b different) hmem hmem'

private structure RoutedVisit where
  visit : PortVisit J
  path : G.Walk ((C.part visit.block).port visit.entry) ((C.part visit.block).port visit.exit)
  simple : path.IsPath
  inside : ∀ v ∈ path.support, v ∈ (C.part visit.block).carrier

private theorem RoutedVisit.endpoints (r : RoutedVisit C) :
    r.path.support.head? = some ((C.part r.visit.block).port r.visit.entry) ∧
    r.path.support.getLast? = some ((C.part r.visit.block).port r.visit.exit) := by
  simp [List.head?_eq_some_head r.path.support_ne_nil, r.path.head_support,
    List.getLast?_eq_some_getLast r.path.support_ne_nil, r.path.getLast_support]

private def RoutedVisit.piece (r : RoutedVisit C) : RoutePiece G where
  carrier := (C.part r.visit.block).carrier
  starts := {(C.part r.visit.block).port r.visit.entry}
  ends := {(C.part r.visit.block).port r.visit.exit}
  lo := r.path.support.length
  capacity := 0
  options k hk := by
    have zero := Nat.eq_zero_of_le_zero hk
    refine ⟨r.path.support, r.path.support_ne_nil, r.simple.support_nodup,
      r.path.isChain_adj_support, r.inside, ?_, ?_, by simp [zero]⟩
    · intro x hx
      simpa [(r.endpoints C).1, eq_comm] using hx
    · intro x hx
      simpa [(r.endpoints C).2, eq_comm] using hx

private theorem RoutedVisit.fits (r : RoutedVisit C) : (r.piece C).Fits r.path.support := by
  refine ⟨r.path.support_ne_nil, r.simple.support_nodup, r.path.isChain_adj_support,
    r.inside, ?_, ?_⟩
  · intro x hx
    simpa [RoutedVisit.piece, (r.endpoints C).1, eq_comm] using hx
  · intro x hx
    simpa [RoutedVisit.piece, (r.endpoints C).2, eq_comm] using hx

private theorem choose_visits {visits : List (PortVisit J)} {xs : List ℕ}
    (listed : List.Forall₂ (fun a n ↦ n ∈ turnSpectrum (C.visitTurn a)) visits xs) :
    ∃ rs : List (RoutedVisit C), rs.map RoutedVisit.visit = visits ∧
      (rs.map fun r ↦ r.path.support).flatten.length = xs.sum := by
  induction listed with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons a n as ns hn _ ih =>
    obtain ⟨path, simple, len, inside⟩ := (C.part a.block).realize a.distinct hn
    obtain ⟨rs, visits, length⟩ := ih
    refine ⟨⟨a, path, simple, inside⟩ :: rs, by simp [visits], ?_⟩
    simp [Walk.length_support, len, length]

/-- Realize the selected lengths in the original graph. The cyclic support
is the concatenation of segments with the specified physical endpoints. -/
theorem lift_port_cycle {visits : List (PortVisit J)} {xs : List ℕ}
    (apart : ∀ a b, a ≠ b → Disjoint (T a).vertices (T b).vertices)
    (cycle : C.IsPortCycle visits)
    (listed : List.Forall₂ (fun a n ↦ n ∈ turnSpectrum (C.visitTurn a)) visits xs)
    (large : 3 ≤ xs.sum) :
    ∃ (a : V) (walk : G.Walk a a) (segments : List (List V)),
      walk.IsCycle ∧ walk.length = xs.sum ∧ walk.support.tail = segments.flatten ∧
      List.Forall₂ (fun visit segment ↦
        segment.head? = some ((C.part visit.block).port visit.entry) ∧
        segment.getLast? = some ((C.part visit.block).port visit.exit) ∧
        ∀ v ∈ segment, v ∈ (C.part visit.block).carrier) visits segments := by
  obtain ⟨rs, rfl, length⟩ := C.choose_visits listed
  obtain ⟨_, distinct, joined, wrap⟩ := cycle
  let piece (r : RoutedVisit C) := r.piece C
  let route (r : RoutedVisit C) := r.path.support
  have fits : List.Forall₂ RoutePiece.Fits (rs.map piece) (rs.map route) := by
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr (fun r _ ↦ r.fits C)))
  have separate : (rs.map piece).Pairwise fun a b ↦ Disjoint a.carrier b.carrier := by
    rw [List.map_map] at distinct
    have blocks := (List.pairwise_map ..).mp distinct
    exact (List.pairwise_map ..).mpr (blocks.imp fun {_ _} hn ↦ C.carrier_disjoint apart hn)
  have join (a b : RoutedVisit C) (h : C.joins a.visit b.visit) : (piece a).Joins (piece b) := by
    rintro x (rfl : x = (C.part a.visit.block).port a.visit.exit)
      y (rfl : y = (C.part b.visit.block).port b.visit.entry)
    have edge := C.edge (a.visit.block, a.visit.exit)
    change C.mate (a.visit.block, a.visit.exit) = (b.visit.block, b.visit.entry) at h
    rw [h] at edge
    exact M.adj_sub edge
  have chain : (rs.map piece).IsChain RoutePiece.Joins :=
    List.isChain_map_of_isChain piece join
      ((List.isChain_map RoutedVisit.visit).mp joined)
  have closed : ∀ a ∈ (rs.map piece).getLast?, ∀ b ∈ (rs.map piece).head?, a.Joins b := by
    intro a ha b hb
    rw [List.getLast?_map, Option.mem_map] at ha
    rw [List.head?_map, Option.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    apply join
    apply wrap
    · rw [List.getLast?_map, Option.mem_map]
      exact ⟨a, ha, rfl⟩
    · rw [List.head?_map, Option.mem_map]
      exact ⟨b, hb, rfl⟩
  obtain ⟨a, walk, simple, support, len⟩ :=
    cycle_of_fitting_routes fits separate chain closed (length.symm ▸ large)
  refine ⟨a, walk, rs.map route, simple, len.trans length, support, ?_⟩
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr (fun r _ ↦ ⟨(r.endpoints C).1, (r.endpoints C).2, r.inside⟩)

/-- A simple port cycle with two unrestricted turns lifts along its specified
matching edges to a simple power cycle of length at most twelve per visit.
The permutation selects the two exceptional positions without imposing a
cyclic order on them. -/
theorem power_cycle_of_two_arbitrary_turns
    (apart : ∀ a b, a ≠ b → Disjoint (T a).vertices (T b).vertices)
    {visits : List (PortVisit J)} (cycle : C.IsPortCycle visits)
    {x y : Turn} {ts : List Turn} (order : (visits.map C.visitTurn).Perm (x :: y :: ts))
    (good : ∀ t ∈ ts, t = .A ∨ t = .C ∨ t = .P)
    (allowed : x ≠ .B ∨ y ≠ .B ∨ .C ∈ ts) :
    ∃ k ≥ 2, HasCycleLength G (2 ^ k) ∧ 2 ^ k ≤ 12 * visits.length := by
  have len := order.length_eq
  have nonempty : ts ≠ [] := by
    intro eq
    simp [eq] at len
    have := cycle.1
    omega
  obtain ⟨k, hk, ht⟩ := two_arbitrary_turns_hit_power x y ts nonempty good allowed
  rw [← totals_perm order] at ht
  obtain ⟨xs, listed, total⟩ := (mem_turnTotals_iff _ _).mp ht
  have physical : List.Forall₂ (fun a n ↦ n ∈ turnSpectrum (C.visitTurn a)) visits xs :=
    (List.forall₂_map_left_iff (R := fun t n ↦ n ∈ turnSpectrum t)).mp listed
  have bound {us : List Turn} {ns : List ℕ}
      (h : List.Forall₂ (fun t n ↦ n ∈ turnSpectrum t) us ns) : ns.sum ≤ 12 * us.length := by
    induction h with
    | nil => simp
    | @cons t n us ns hn _ ih =>
      have h₁ := turnSpectrum_bound t n hn
      have h₂ : turnWeight t ≤ 2 := by cases t <;> decide
      simp only [List.sum_cons, List.length_cons]
      omega
  have large : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨a, walk, _, simple, len, _, _⟩ := C.lift_port_cycle apart cycle physical (by omega)
  exact ⟨k, hk, ⟨a, walk, simple, len.trans total⟩,
    by simpa only [total, List.length_map] using bound listed⟩

end PortContraction

end CycleLift

private theorem direct_fork (merged : Bool) (incoming : Fin 4)
    (ready : merged = true ∨ firstSide incoming = true) :
    ∃ p q : Fin 4, p ≠ q ∧ compliant merged incoming p ∧
      compliant merged incoming q ∧ turn merged p q ≠ .B := by
  revert ready incoming merged
  decide

private theorem ordinary_second_side (incoming : Fin 4) (side : firstSide incoming = false) :
    turn false incoming 0 = .A ∧ turn false incoming 2 = .C ∧
      ∀ p : Fin 4, turn false incoming p ≠ .B := by
  revert side incoming
  decide

/-- One round of branching from an incoming port in the normalized quotient.
`mate (i,p)` is the incoming port at the other end of the connector leaving
`(i,p)`. In a simple quotient the four ports lead to distinct components.

Either fork immediately with a non-B turn at the split, first take the `e`
connector and then fork with a non-B turn, or fork along `c,e` and continue
the `e` branch once more through a C turn. In the last case even a meeting at
the first vertex of the `e` branch cannot give a B turn there. -/
theorem two_layer_fork {I : Type*} (merged : I → Bool)
    (mate : I × Fin 4 → I × Fin 4)
    (simple : ∀ i, Function.Injective (fun p ↦ (mate (i, p)).1))
    (i : I) (incoming : Fin 4) :
    let next := mate (i, 2)
    (∃ p q : Fin 4, (mate (i, p)).1 ≠ (mate (i, q)).1 ∧
      compliant (merged i) incoming p ∧ compliant (merged i) incoming q ∧
      turn (merged i) p q ≠ .B) ∨
    (turn (merged i) incoming 2 = .C ∧
      ∃ p q : Fin 4, (mate (next.1, p)).1 ≠ (mate (next.1, q)).1 ∧
        compliant (merged next.1) next.2 p ∧ compliant (merged next.1) next.2 q ∧
        turn (merged next.1) p q ≠ .B) ∨
    ((mate (i, 0)).1 ≠ next.1 ∧
      turn (merged i) incoming 0 = .A ∧ turn (merged i) incoming 2 = .C ∧
      turn (merged next.1) next.2 2 = .C ∧
      ∀ p : Fin 4, turn (merged next.1) next.2 p ≠ .B) := by
  dsimp only
  by_cases ready : merged i = true ∨ firstSide incoming = true
  · obtain ⟨p, q, ne, hp, hq, split⟩ := direct_fork (merged i) incoming ready
    exact Or.inl ⟨p, q, (simple i).ne ne, hp, hq, split⟩
  have ordinary : merged i = false := Bool.eq_false_of_not_eq_true (fun h ↦ ready (.inl h))
  have side : firstSide incoming = false := Bool.eq_false_of_not_eq_true (fun h ↦ ready (.inr h))
  obtain ⟨hc, he, _⟩ := ordinary_second_side incoming side
  rw [← ordinary] at hc he
  let next := mate (i, 2)
  by_cases readyNext : merged next.1 = true ∨ firstSide next.2 = true
  · obtain ⟨p, q, ne, hp, hq, split⟩ := direct_fork (merged next.1) next.2 readyNext
    exact Or.inr (Or.inl ⟨he, p, q, (simple next.1).ne ne, hp, hq, split⟩)
  have ordinaryNext : merged next.1 = false :=
    Bool.eq_false_of_not_eq_true (fun h ↦ readyNext (.inl h))
  have sideNext : firstSide next.2 = false := Bool.eq_false_of_not_eq_true
    (fun h ↦ readyNext (.inr h))
  obtain ⟨_, forced, meeting⟩ := ordinary_second_side next.2 sideNext
  rw [← ordinaryNext] at forced meeting
  exact Or.inr (Or.inr ⟨(simple i).ne (by decide : (0 : Fin 4) ≠ 2), hc, he, forced, meeting⟩)

namespace PortContraction

universe u
variable {V I J : Type u} {G : SimpleGraph V} {T : I → Theta G} {M : G.Subgraph}
variable (C : PortContraction T M J)

/-- States record the component and the port by which the walk entered it. -/
def arrivalTurn (a b : J × Fin 4) : Turn :=
  turn (C.part a.1).isMerged a.2 (C.mate b).2

/-- Consecutive arrivals along the residual matching with a compliant intervening turn. -/
def Follows (a b : J × Fin 4) : Prop :=
  (C.mate b).1 = a.1 ∧ compliant (C.part a.1).isMerged a.2 (C.mate b).2

private theorem follows_mate (a : J × Fin 4) (p : Fin 4)
    (good : compliant (C.part a.1).isMerged a.2 p) : C.Follows a (C.mate (a.1, p)) := by
  simp only [Follows, C.paired (a.1, p)]
  exact ⟨trivial, good⟩

theorem Follows.different {a b : J × Fin 4} (h : C.Follows a b) : a.1 ≠ b.1 :=
  fun eq ↦ C.loopless b (h.1.trans eq)

/-- A compliant arrival trace does not traverse an edge and immediately reverse it. -/
theorem Follows.no_backtrack {a b c : J × Fin 4} (ab : C.Follows a b) (bc : C.Follows b c) :
    a.1 ≠ c.1 := by
  intro eq
  have rev : (b.1, (C.mate c).2) = C.mate c := Prod.ext bc.1.symm rfl
  have same : (C.mate (b.1, b.2)).1 = (C.mate (b.1, (C.mate c).2)).1 := by
    rw [Prod.mk.eta, rev, C.paired]
    exact ab.1.trans eq
  exact compliant_ne bc.2 (C.simple b.1 same)

/-- The two walks split along different edges. Either the split itself is
non-B, or the right branch must first make a C turn and cannot close with B
at its first arrival. -/
def ForkAt (a : J × Fin 4) (left right : List (J × Fin 4)) : Prop :=
  ∃ l r ls rs, left = l :: ls ∧ right = r :: rs ∧ l.1 ≠ r.1 ∧
    (turn (C.part a.1).isMerged (C.mate l).2 (C.mate r).2 ≠ .B ∨
      ∃ b bs, rs = b :: bs ∧ C.arrivalTurn r b = .C ∧
        ∀ p, turn (C.part r.1).isMerged r.2 p ≠ .B)

/-- Two traces share a prefix and then split with the prescribed local guarantee. -/
def Forked (xs ys : List (J × Fin 4)) : Prop :=
  ∃ stem a left right, xs = stem ++ a :: left ∧ ys = stem ++ a :: right ∧
    C.ForkAt a left right

private theorem Forked.cons {xs ys : List (J × Fin 4)} (h : C.Forked xs ys) (a : J × Fin 4) :
    C.Forked (a :: xs) (a :: ys) := by
  obtain ⟨stem, b, left, right, rfl, rfl, fork⟩ := h
  exact ⟨a :: stem, b, left, right, rfl, rfl, fork⟩

-- Each trace is nonempty, starts at the assigned state, and has at most two
-- transitions per level. Keeping its first state explicit makes it easy to extend.
private structure BranchTree (a : J × Fin 4) (q : ℕ) where
  tail : (Fin q → Bool) → List (J × Fin 4)
  good : ∀ w, (a :: tail w).IsChain C.Follows
  bound : ∀ w, (tail w).length ≤ 2*q
  fork : ∀ w w', w ≠ w' →
    C.Forked (a :: tail w) (a :: tail w') ∨ C.Forked (a :: tail w') (a :: tail w)

private theorem branch_combine {q : ℕ} {a l r : J × Fin 4}
    (left : BranchTree C l q) (right : BranchTree C r q)
    (gl : C.Follows a l) (gr : C.Follows a r)
    (fork : ∀ ls rs, C.ForkAt a (l :: ls) (r :: rs)) :
    ∃ tree : BranchTree C a (q+1), ∀ w, (tree.tail w).length ≤ 2*q+1 := by
  let tail (w : Fin (q+1) → Bool) :=
    if w 0 then r :: right.tail (Fin.tail w) else l :: left.tail (Fin.tail w)
  have bound (w : Fin (q+1) → Bool) : (tail w).length ≤ 2*q+1 := by
    cases hw : w 0 <;> simp [tail, hw, left.bound, right.bound]
  refine ⟨⟨tail, ?_, fun w ↦ by have := bound w; omega, ?_⟩, bound⟩
  · intro w
    cases hw : w 0
    · simpa [tail, hw, List.isChain_cons_cons] using ⟨gl, left.good (Fin.tail w)⟩
    · simpa [tail, hw, List.isChain_cons_cons] using ⟨gr, right.good (Fin.tail w)⟩
  · intro w w' ne
    have tailNe (same : w 0 = w' 0) : Fin.tail w ≠ Fin.tail w' := by
      intro eq
      apply ne
      funext i
      refine Fin.cases same (fun j ↦ congrFun eq j) i
    cases h : w 0 <;> cases h' : w' 0 <;> simp only [tail, h, h', Bool.false_eq_true, if_false, if_true]
    · exact (left.fork _ _ (tailNe (h.trans h'.symm))).imp (fun f ↦ f.cons C a) (fun f ↦ f.cons C a)
    · exact Or.inl ⟨[], a, _, _, rfl, rfl, fork _ _⟩
    · exact Or.inr ⟨[], a, _, _, rfl, rfl, fork _ _⟩
    · exact (right.fork _ _ (tailNe (h.trans h'.symm))).imp (fun f ↦ f.cons C a) (fun f ↦ f.cons C a)

private theorem branchTree_nonempty (a : J × Fin 4) (q : ℕ) :
    Nonempty (BranchTree C a q) := by
  induction q generalizing a with
  | zero =>
    exact ⟨⟨fun _ ↦ [], by simp, by simp, fun w w' ne ↦
      (ne (funext fun i ↦ Fin.elim0 i)).elim⟩⟩
  | succ q ih =>
    let next := C.mate (a.1, 2)
    rcases two_layer_fork (fun i ↦ (C.part i).isMerged) C.mate C.simple a.1 a.2 with
      ⟨p, r, ne, hp, hr, split⟩ | ⟨first, p, r, ne, hp, hr, split⟩ |
      ⟨ne, first, second, third, noB⟩
    · obtain ⟨l⟩ := ih (C.mate (a.1, p))
      obtain ⟨rTree⟩ := ih (C.mate (a.1, r))
      obtain ⟨tree, _⟩ := C.branch_combine l rTree
        (C.follows_mate a p hp) (C.follows_mate a r hr) (fun ls rs ↦
          ⟨_, _, ls, rs, rfl, rfl, ne, Or.inl (by
            simpa only [C.paired (a.1, p), C.paired (a.1, r)] using split)⟩)
      exact ⟨tree⟩
    · obtain ⟨l⟩ := ih (C.mate (next.1, p))
      obtain ⟨rTree⟩ := ih (C.mate (next.1, r))
      obtain ⟨tree, bound⟩ := C.branch_combine l rTree
        (C.follows_mate next p hp) (C.follows_mate next r hr) (fun ls rs ↦
          ⟨_, _, ls, rs, rfl, rfl, ne, Or.inl (by
            simpa only [C.paired (next.1, p), C.paired (next.1, r)] using split)⟩)
      refine ⟨⟨fun w ↦ next :: tree.tail w, ?_, ?_, ?_⟩⟩
      · intro w
        exact List.isChain_cons_cons.mpr ⟨C.follows_mate a 2 (Or.inr (Or.inl first)), tree.good w⟩
      · intro w
        have := bound w
        simp only [List.length_cons]
        omega
      · intro w w' h
        exact (tree.fork w w' h).imp (fun f ↦ f.cons C a) (fun f ↦ f.cons C a)
    · let l := C.mate (a.1, 0)
      let r := C.mate (next.1, 2)
      obtain ⟨lt⟩ := ih l
      obtain ⟨rt⟩ := ih r
      have gl : C.Follows a l := C.follows_mate a 0 (Or.inl first)
      have gn : C.Follows a next := C.follows_mate a 2 (Or.inr (Or.inl second))
      have gr : C.Follows next r := C.follows_mate next 2 (Or.inr (Or.inl third))
      let tail (w : Fin (q+1) → Bool) :=
        if w 0 then next :: r :: rt.tail (Fin.tail w) else l :: lt.tail (Fin.tail w)
      refine ⟨⟨tail, ?_, ?_, ?_⟩⟩
      · intro w
        cases hw : w 0
        · simpa [tail, hw, List.isChain_cons_cons] using ⟨gl, lt.good (Fin.tail w)⟩
        · simp only [tail, hw, if_true, List.isChain_cons_cons]
          exact ⟨gn, gr, rt.good (Fin.tail w)⟩
      · intro w
        cases hw : w 0
        · have := lt.bound (Fin.tail w)
          simp only [tail, hw, Bool.false_eq_true, if_false, List.length_cons]
          omega
        · have := rt.bound (Fin.tail w)
          simp only [tail, hw, if_true, List.length_cons]
          omega
      · intro w w' different
        have tailNe (same : w 0 = w' 0) : Fin.tail w ≠ Fin.tail w' := by
          intro eq
          exact different (funext fun i ↦ Fin.cases same (fun j ↦ congrFun eq j) i)
        have fork (ls rs : List (J × Fin 4)) : C.ForkAt a (l :: ls) (next :: r :: rs) :=
          ⟨l, next, ls, r :: rs, rfl, rfl, ne, Or.inr
            ⟨r, rs, rfl, by simpa only [arrivalTurn, r, C.paired (next.1, 2)] using third, noB⟩⟩
        cases h : w 0 <;> cases h' : w' 0 <;>
          simp only [tail, h, h', Bool.false_eq_true, if_false, if_true]
        · exact (lt.fork _ _ (tailNe (h.trans h'.symm))).imp
            (fun f ↦ f.cons C a) (fun f ↦ f.cons C a)
        · exact Or.inl ⟨[], a, _, _, rfl, rfl, fork _ _⟩
        · exact Or.inr ⟨[], a, _, _, rfl, rfl, fork _ _⟩
        · exact (rt.fork _ _ (tailNe (h.trans h'.symm))).imp
            (fun f ↦ (f.cons C next).cons C a) (fun f ↦ (f.cons C next).cons C a)

/-- If a depth-`q` binary family has more leaves than quotient components,
there are two short, genuinely forked traces whose final components coincide. -/
theorem exists_forked_traces_with_same_end [Finite J] (start : J × Fin 4) (q : ℕ)
    (many : Nat.card J < 2^q) :
    ∃ xs ys : List (J × Fin 4), C.Forked xs ys ∧
      xs.IsChain C.Follows ∧ ys.IsChain C.Follows ∧
      xs.length ≤ 1+2*q ∧ ys.length ≤ 1+2*q ∧
      xs.getLast?.map Prod.fst = ys.getLast?.map Prod.fst := by
  classical
  obtain ⟨tree⟩ := C.branchTree_nonempty start q
  let trace w := start :: tree.tail w
  let endpoint w := ((trace w).getLast (by simp [trace])).1
  have notInj : ¬ Function.Injective endpoint := by
    intro inj
    have count := Nat.card_le_card_of_injective endpoint inj
    have boolCard : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
    simp only [Nat.card_fun, boolCard, Nat.card_fin] at count
    omega
  unfold Function.Injective at notInj
  push Not at notInj
  obtain ⟨w, w', equal, different⟩ := notInj
  have last (w : Fin q → Bool) : (trace w).getLast?.map Prod.fst = some (endpoint w) := by
    rw [List.getLast?_eq_some_getLast (by simp [trace])]
    rfl
  have len (w : Fin q → Bool) : (trace w).length ≤ 1+2*q := by
    have := tree.bound w
    simp only [trace, List.length_cons]
    omega
  have ends : (trace w).getLast?.map Prod.fst = (trace w').getLast?.map Prod.fst := by
    rw [last, last, equal]
  rcases tree.fork w w' different with fork | fork
  · exact ⟨_, _, fork, tree.good w, tree.good w', len w, len w', ends⟩
  · exact ⟨_, _, fork, tree.good w', tree.good w, len w', len w, ends.symm⟩

private theorem split_first_mem {α : Type*} (key : α → J) (l : List α)
    (target : J → Prop) (hit : ∃ a ∈ l, target (key a)) :
    ∃ before a after, l = before ++ a :: after ∧ target (key a) ∧
      ∀ b ∈ before, ¬ target (key b) := by
  classical
  induction l with
  | nil => simp at hit
  | cons b bs ih =>
    by_cases hb : target (key b)
    · exact ⟨[], b, bs, rfl, hb, by simp⟩
    · have h : ∃ a ∈ bs, target (key a) := by
        obtain ⟨a, mem, ha⟩ := hit
        rcases List.mem_cons.mp mem with rfl | mem
        · exact (hb ha).elim
        · exact ⟨a, mem, ha⟩
      obtain ⟨before, a, after, rfl, ha, clean⟩ := ih h
      exact ⟨b :: before, a, after, rfl, ha, fun c hc ↦
        (List.mem_cons.mp hc).elim (fun eq ↦ eq.symm ▸ hb) (clean c)⟩

/-- Clip out a repeated component, with no repetition before the closing arrival. -/
theorem exists_first_return (xs : List (J × Fin 4))
    (chain : xs.IsChain C.Follows) (repeatVertex : ¬ (xs.map Prod.fst).Nodup) :
    ∃ a mid b, a.1 = b.1 ∧ (a :: mid ++ [b]).IsChain C.Follows ∧
      ((a :: mid).map Prod.fst).Nodup ∧ 3 ≤ (a :: mid).length ∧
      (a :: mid ++ [b]).length ≤ xs.length := by
  induction xs with
  | nil => simp at repeatVertex
  | cons a xs ih =>
    have tail := chain.tail
    by_cases simple : (xs.map Prod.fst).Nodup
    · have used : a.1 ∈ xs.map Prod.fst := by
        by_contra unused
        exact repeatVertex (List.nodup_cons.mpr ⟨unused, simple⟩)
      obtain ⟨mid, b, after, rfl, eq, fresh⟩ := split_first_mem Prod.fst xs
        (· = a.1) (List.mem_map.mp used)
      have cyc : (a :: mid ++ [b]).IsChain C.Follows := by
        have eq' : a :: (mid ++ b :: after) = (a :: mid ++ [b]) ++ after := by simp
        rw [eq'] at chain
        exact chain.left_of_append
      have distinct : ((a :: mid).map Prod.fst).Nodup := by
        refine List.nodup_cons.mpr ⟨?_, ?_⟩
        · intro mem
          obtain ⟨c, h, hc⟩ := List.mem_map.mp mem
          exact fresh c h hc
        · rw [List.map_append] at simple
          exact simple.sublist (List.sublist_append_left _ _)
      have large : 3 ≤ (a :: mid).length := by
        cases mid with
        | nil =>
          exact ((Follows.different C (List.isChain_cons_cons.mp cyc).1) eq.symm).elim
        | cons c cs =>
          cases cs with
          | nil =>
            obtain ⟨h, ht⟩ := List.isChain_cons_cons.mp cyc
            exact ((Follows.no_backtrack C h (List.isChain_cons_cons.mp ht).1) eq.symm).elim
          | cons d ds => simp
      exact ⟨a, mid, b, eq.symm, cyc, distinct, large, by simp⟩
    · obtain ⟨b, mid, c, eq, good, distinct, large, bound⟩ := ih tail simple
      exact ⟨b, mid, c, eq, good, distinct, large,
        bound.trans (Nat.le_succ xs.length)⟩

/-- The first arrival of a nonempty segment ending at `last`. -/
def firstArrival (before : List (J × Fin 4)) (last : J × Fin 4) : J × Fin 4 :=
  (before ++ [last]).head (by simp)

/-- Clip two simple forked traces at their first meeting along the right trace.
The interior of the right segment avoids the entire left trace after the split. -/
theorem exists_first_fork_meeting {xs ys : List (J × Fin 4)}
    (fork : C.Forked xs ys) (hx : xs.IsChain C.Follows) (hy : ys.IsChain C.Follows)
    (simpleX : (xs.map Prod.fst).Nodup) (simpleY : (ys.map Prod.fst).Nodup)
    (ends : xs.getLast?.map Prod.fst = ys.getLast?.map Prod.fst) :
    ∃ a left l right r,
      (a :: left ++ [l]).IsChain C.Follows ∧ (a :: right ++ [r]).IsChain C.Follows ∧
      l.1 = r.1 ∧ ((a :: left ++ [l]).map Prod.fst).Nodup ∧
      ((a :: right ++ [r]).map Prod.fst).Nodup ∧
      (∀ b ∈ right, b.1 ∉ (left ++ [l]).map Prod.fst) ∧
      (firstArrival left l).1 ≠ (firstArrival right r).1 ∧
      (turn (C.part a.1).isMerged (C.mate (firstArrival left l)).2
          (C.mate (firstArrival right r)).2 ≠ .B ∨
        (right = [] ∧ ∀ p, turn (C.part r.1).isMerged r.2 p ≠ .B) ∨
        ∃ b, C.arrivalTurn (firstArrival right r) b = .C ∧
          (right ++ [r])[1]? = some b) ∧
      (a :: left ++ [l]).length ≤ xs.length ∧
      (a :: right ++ [r]).length ≤ ys.length := by
  classical
  obtain ⟨stem, a, ls, rs, rfl, rfl, fork⟩ := fork
  obtain ⟨headL, headR, tl, tr, rfl, rfl, firstDifferent, goodFork⟩ := fork
  let L := headL :: tl
  let R := headR :: tr
  have eqL : (stem ++ a :: L).getLast? = L.getLast? := by
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have eqR : (stem ++ a :: R).getLast? = R.getLast? := by
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have endEq : (L.getLast (by simp [L])).1 = (R.getLast (by simp [R])).1 := by
    change (stem ++ a :: L).getLast?.map Prod.fst =
      (stem ++ a :: R).getLast?.map Prod.fst at ends
    rw [eqL, eqR, List.getLast?_eq_some_getLast (by simp [L]),
      List.getLast?_eq_some_getLast (by simp [R])] at ends
    exact Option.some.inj ends
  have hit : ∃ b ∈ R, b.1 ∈ L.map Prod.fst :=
    ⟨_, List.getLast_mem _, List.mem_map.mpr ⟨_, List.getLast_mem _, endEq⟩⟩
  obtain ⟨right, r, afterR, cutR, memR, avoid⟩ := split_first_mem Prod.fst R
    (· ∈ L.map Prod.fst) hit
  have hitL : ∃ b ∈ L, b.1 = r.1 := List.mem_map.mp memR
  obtain ⟨left, l, afterL, cutL, same, _⟩ := split_first_mem Prod.fst L (· = r.1) hitL
  have subL : (a :: left ++ [l]).Sublist (stem ++ a :: L) := by
    rw [cutL]
    simpa only [List.cons_append, List.append_assoc, List.singleton_append] using
      ((List.sublist_append_left (a :: left ++ [l]) afterL).trans
        (List.sublist_append_right stem _))
  have subR : (a :: right ++ [r]).Sublist (stem ++ a :: R) := by
    rw [cutR]
    simpa only [List.cons_append, List.append_assoc, List.singleton_append] using
      ((List.sublist_append_left (a :: right ++ [r]) afterR).trans
        (List.sublist_append_right stem _))
  have takeL : (a :: left ++ [l]).IsChain C.Follows := by
    change (stem ++ a :: L).IsChain C.Follows at hx
    have h := hx.right_of_append
    rw [cutL, show a :: (left ++ l :: afterL) = (a :: left ++ [l]) ++ afterL by simp] at h
    exact h.left_of_append
  have takeR : (a :: right ++ [r]).IsChain C.Follows := by
    change (stem ++ a :: R).IsChain C.Follows at hy
    have h := hy.right_of_append
    rw [cutR, show a :: (right ++ r :: afterR) = (a :: right ++ [r]) ++ afterR by simp] at h
    exact h.left_of_append
  have hl : firstArrival left l = headL := by
    have h := congrArg List.head? cutL
    rw [show left ++ l :: afterL = (left ++ [l]) ++ afterL by simp,
      List.head?_append_of_ne_nil _ (by simp)] at h
    rw [List.head?_eq_some_head (show left ++ [l] ≠ [] by simp)] at h
    exact (Option.some.inj h).symm
  have hr : firstArrival right r = headR := by
    have h := congrArg List.head? cutR
    rw [show right ++ r :: afterR = (right ++ [r]) ++ afterR by simp,
      List.head?_append_of_ne_nil _ (by simp)] at h
    rw [List.head?_eq_some_head (show right ++ [r] ≠ [] by simp)] at h
    exact (Option.some.inj h).symm
  refine ⟨a, left, l, right, r, takeL, takeR, same, simpleX.sublist (subL.map _),
    simpleY.sublist (subR.map _), ?_, ?_, ?_, subL.length_le, subR.length_le⟩
  · intro b hb mem
    apply avoid b hb
    rw [cutL]
    simpa using ((List.sublist_append_left (left ++ [l]) afterL).map Prod.fst).subset mem
  · simpa only [hl, hr] using firstDifferent
  · rcases goodFork with different | ⟨b, bs, hb, turnC, noB⟩
    · exact Or.inl (by simpa only [hl, hr] using different)
    · cases right with
      | nil =>
        have eq : r = headR := hr
        exact Or.inr (Or.inl ⟨rfl, eq.symm ▸ noB⟩)
      | cons c cs =>
        exact Or.inr (Or.inr ⟨b, by simpa only [hr] using turnC, by
            change (headR :: tr) = (c :: cs) ++ r :: afterR at cutR
            rw [hb] at cutR
            cases cs <;> simp_all⟩)

private theorem firstArrival_eq (mid : List (J × Fin 4)) (b : J × Fin 4) :
    (mid ++ [b]).head? = some (firstArrival mid b) :=
  List.head?_eq_some_head (by simp)

private theorem follows_first {a b : J × Fin 4} {mid : List (J × Fin 4)}
    (h : (a :: mid ++ [b]).IsChain C.Follows) : C.Follows a (firstArrival mid b) := by
  apply h.rel_head?
  exact firstArrival_eq mid b

private theorem follows_last {a b : J × Fin 4} {mid : List (J × Fin 4)}
    (h : (a :: mid ++ [b]).IsChain C.Follows) :
    C.Follows ((a :: mid).getLast (by simp)) b := by
  obtain ⟨_, _, join⟩ := List.isChain_append.mp h
  exact join _ (List.getLast?_eq_some_getLast (by simp)) _ rfl

private theorem mate_first {a b : J × Fin 4} {mid : List (J × Fin 4)}
    (h : (a :: mid ++ [b]).IsChain C.Follows) :
    C.mate (a.1, (C.mate (firstArrival mid b)).2) = firstArrival mid b := by
  have eq : (a.1, (C.mate (firstArrival mid b)).2) = C.mate (firstArrival mid b) :=
    Prod.ext (C.follows_first h).1.symm rfl
  rw [eq, C.paired]

private theorem visits_between {a b : J × Fin 4} (mid : List (J × Fin 4))
    (chain : (a :: mid ++ [b]).IsChain C.Follows) (start finish : PortVisit J)
    (entry : C.mate (start.block, start.exit) = firstArrival mid b)
    (exit : (finish.block, finish.entry) = b) :
    ∃ vs : List (PortVisit J), vs.map PortVisit.block = mid.map Prod.fst ∧
      (start :: vs ++ [finish]).IsChain C.joins ∧
      (∀ t ∈ vs.map C.visitTurn, t = .A ∨ t = .C ∨ t = .P) ∧
      ∀ d, (mid ++ [b])[1]? = some d →
        C.arrivalTurn (firstArrival mid b) d ∈ vs.map C.visitTurn := by
  induction mid generalizing a start with
  | nil =>
    refine ⟨[], rfl, ?_, by simp, by simp⟩
    exact List.isChain_cons_cons.mpr ⟨entry.trans exit.symm, by simp⟩
  | cons c cs ih =>
    have rest : (c :: cs ++ [b]).IsChain C.Follows := chain.tail
    have good := (C.follows_first rest).2
    let visit : PortVisit J := ⟨c.1, c.2, (C.mate (firstArrival cs b)).2, compliant_ne good⟩
    obtain ⟨vs, blocks, connected, allowed, _⟩ :=
      ih rest visit (C.mate_first rest)
    have startJoins : C.joins start visit := by
      change C.mate (start.block, start.exit) = (c.1, c.2)
      exact entry
    refine ⟨visit :: vs, by simp [visit, blocks], ?_, ?_, ?_⟩
    · exact List.isChain_cons_cons.mpr ⟨startJoins, connected⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact good
      · exact allowed t ht
    · intro d hd
      have eq : firstArrival cs b = d := by
        have hh := firstArrival_eq cs b
        change (cs ++ [b])[0]? = some d at hd
        rw [List.head?_eq_getElem?] at hh
        exact Option.some.inj (hh.symm.trans hd)
      rw [← eq]
      exact List.mem_cons_self

private theorem ordinary_turn_symm (merged : Bool) (p q : Fin 4) :
    turn merged p q = turn merged q p := by
  revert q p merged
  decide

private def flipVisit (v : PortVisit J) : PortVisit J :=
  ⟨v.block, v.exit, v.entry, v.distinct.symm⟩

private theorem flip_joins {v w : PortVisit J} (h : C.joins v w) :
    C.joins (flipVisit w) (flipVisit v) := by
  change C.mate (w.block, w.entry) = (v.block, v.exit)
  rw [← h, C.paired]

private theorem flip_chain {vs : List (PortVisit J)} (h : vs.IsChain C.joins) :
    (vs.reverse.map flipVisit).IsChain C.joins := by
  apply List.isChain_map_of_isChain _ (fun _ _ e ↦ C.flip_joins e)
  exact List.isChain_reverse.mpr h

private theorem cycle_of_closed_visits {a : PortVisit J} {vs : List (PortVisit J)}
    (chain : ((a :: vs) ++ [a]).IsChain C.joins)
    (nodup : ((a :: vs).map PortVisit.block).Nodup) (large : 3 ≤ (a :: vs).length) :
    C.IsPortCycle (a :: vs) := by
  obtain ⟨path, _, close⟩ := List.isChain_append.mp chain
  exact ⟨large, nodup, path, fun x hx y hy ↦ close x hx y (by simpa using hy)⟩

private theorem power_of_one_exception (apart : ∀ a b, a ≠ b →
    Disjoint (T a).vertices (T b).vertices)
    (start : PortVisit J) (vs : List (PortVisit J)) (cycle : C.IsPortCycle (start :: vs))
    (good : ∀ t ∈ vs.map C.visitTurn, t = .A ∨ t = .C ∨ t = .P) :
    ∃ k ≥ 2, HasCycleLength G (2^k) ∧ 2^k ≤ 12 * (start :: vs).length := by
  cases vs with
  | nil => have := cycle.1; simp at this
  | cons v vs =>
    have nonB : C.visitTurn v ≠ .B := by
      rcases good (C.visitTurn v) (by simp) with h | h | h <;> simp [h]
    exact C.power_cycle_of_two_arbitrary_turns apart cycle (List.Perm.refl _)
      (fun t ht ↦ good t (List.mem_cons_of_mem _ ht)) (Or.inr (Or.inl nonB))

private theorem power_of_return (apart : ∀ a b, a ≠ b →
    Disjoint (T a).vertices (T b).vertices) {a b : J × Fin 4} {mid : List (J × Fin 4)}
    (same : a.1 = b.1) (chain : (a :: mid ++ [b]).IsChain C.Follows)
    (distinct : ((a :: mid).map Prod.fst).Nodup) (large : 3 ≤ (a :: mid).length) :
    ∃ k ≥ 2, HasCycleLength G (2^k) ∧ 2^k ≤ 12 * (a :: mid).length := by
  have ne : b.2 ≠ (C.mate (firstArrival mid b)).2 := by
    intro eq
    have p : (a.1, b.2) = b := Prod.ext same rfl
    have start := C.mate_first chain
    rw [← eq, p] at start
    have last := (C.follows_last chain).1
    rw [start] at last
    cases mid with
    | nil => simp at large
    | cons c cs =>
      have hc : cs ≠ [] := by intro e; simp [e] at large
      have hm : ((a :: c :: cs).getLast (by simp)) ∈ cs := by
        simp [List.getLast_cons, hc]
      have nd : (c :: cs).map Prod.fst |>.Nodup := distinct.of_cons
      exact (List.nodup_cons.mp nd).1 (List.mem_map.mpr
        ⟨_, hm, last.symm⟩)
  let visit : PortVisit J := ⟨a.1, b.2, (C.mate (firstArrival mid b)).2, ne⟩
  obtain ⟨vs, blocks, joined, good, _⟩ := C.visits_between mid chain visit visit
    (C.mate_first chain) (Prod.ext same rfl)
  have vertices : (visit :: vs).map PortVisit.block = (a :: mid).map Prod.fst := by
    simp [visit, blocks]
  have len := congrArg List.length vertices
  simp only [List.length_map] at len
  have cycle := C.cycle_of_closed_visits joined (vertices.symm ▸ distinct) (len.symm ▸ large)
  simpa only [len] using C.power_of_one_exception apart visit vs cycle good

private theorem power_of_fork_meeting (apart : ∀ a b, a ≠ b →
    Disjoint (T a).vertices (T b).vertices)
    {a l r : J × Fin 4} {left right : List (J × Fin 4)}
    (hl : (a :: left ++ [l]).IsChain C.Follows) (hr : (a :: right ++ [r]).IsChain C.Follows)
    (same : l.1 = r.1) (ndL : ((a :: left ++ [l]).map Prod.fst).Nodup)
    (ndR : ((a :: right ++ [r]).map Prod.fst).Nodup)
    (avoid : ∀ b ∈ right, b.1 ∉ (left ++ [l]).map Prod.fst)
    (headNe : (firstArrival left l).1 ≠ (firstArrival right r).1)
    (allowed :
      turn (C.part a.1).isMerged (C.mate (firstArrival left l)).2
          (C.mate (firstArrival right r)).2 ≠ .B ∨
        (right = [] ∧ ∀ p, turn (C.part r.1).isMerged r.2 p ≠ .B) ∨
        ∃ b, C.arrivalTurn (firstArrival right r) b = .C ∧ (right ++ [r])[1]? = some b) :
    ∃ k ≥ 2, HasCycleLength G (2^k) ∧ 2^k ≤ 12 * (2 + left.length + right.length) := by
  have haL : a.1 ∉ (left ++ [l]).map Prod.fst := (List.nodup_cons.mp ndL).1
  have haR : a.1 ∉ (right ++ [r]).map Prod.fst := (List.nodup_cons.mp ndR).1
  have inNe : l.2 ≠ r.2 := by
    intro eq
    have lr : l = r := Prod.ext same eq
    have eL := (C.follows_last hl).1
    have eR := (C.follows_last hr).1
    have predEq : ((a :: left).getLast (by simp)).1 = ((a :: right).getLast (by simp)).1 :=
      eL.symm.trans ((congrArg (fun s ↦ (C.mate s).1) lr).trans eR)
    cases left with
    | nil =>
      cases right with
      | nil => exact headNe same
      | cons c cs =>
        have mem : (c :: cs).getLast (by simp) ∈ (c :: cs) ++ [r] :=
          List.mem_append_left _ (List.getLast_mem _)
        exact haR (List.mem_map.mpr ⟨_, mem, predEq.symm⟩)
    | cons c cs =>
      have memL : (c :: cs).getLast (by simp) ∈ (c :: cs) ++ [l] :=
        List.mem_append_left _ (List.getLast_mem _)
      cases right with
      | nil => exact haL (List.mem_map.mpr ⟨_, memL, predEq⟩)
      | cons d ds =>
        exact avoid _ (List.getLast_mem (show d :: ds ≠ [] by simp))
          (List.mem_map.mpr ⟨_, memL, predEq⟩)
  have outNe : (C.mate (firstArrival left l)).2 ≠ (C.mate (firstArrival right r)).2 := by
    intro eq
    apply headNe
    exact congrArg Prod.fst ((C.mate_first hl).symm.trans
      ((congrArg (fun p ↦ C.mate (a.1, p)) eq).trans (C.mate_first hr)))
  let split : PortVisit J := ⟨a.1, _, _, outNe⟩
  let meet : PortVisit J := ⟨r.1, r.2, l.2, inNe.symm⟩
  obtain ⟨rightVs, rightBlocks, rightJoined, rightGood, hasC⟩ :=
    C.visits_between right hr split meet (C.mate_first hr) rfl
  obtain ⟨leftVs, leftBlocks, leftJoined, leftGood, _⟩ :=
    C.visits_between left hl (flipVisit split) (flipVisit meet) (C.mate_first hl)
      (Prod.ext same.symm rfl)
  let back := leftVs.reverse.map flipVisit
  have backJoined : (meet :: back ++ [split]).IsChain C.joins := by
    simpa [back, flipVisit, List.reverse_cons, List.reverse_append, List.append_assoc]
      using C.flip_chain leftJoined
  let visits := split :: rightVs ++ meet :: back
  have closed : (visits ++ [split]).IsChain C.joins := by
    obtain ⟨stem, _, link⟩ := List.isChain_append.mp rightJoined
    have h := stem.append backJoined (fun x hx y hy ↦
      link x hx y (by simpa using hy))
    simpa [visits, List.append_assoc] using h
  have backBlocks : back.map PortVisit.block = (left.map Prod.fst).reverse := by
    change (leftVs.reverse.map flipVisit).map PortVisit.block = _
    rw [List.map_map]
    change leftVs.reverse.map PortVisit.block = _
    rw [List.map_reverse, leftBlocks]
  have nodup : (visits.map PortVisit.block).Nodup := by
    have avoidMaps : ∀ b ∈ (a :: right ++ [r]).map Prod.fst,
        ∀ c ∈ (left.map Prod.fst).reverse, b ≠ c := by
      intro b hb c hc eq
      subst c
      rw [List.mem_reverse] at hc
      have hc' : b ∈ (left ++ [l]).map Prod.fst :=
        (List.sublist_append_left left [l]).map Prod.fst |>.subset hc
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hb
      rcases hb with h | h
      · rcases h with rfl | h
        · exact haL hc'
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
          exact avoid z hz hc'
      · rw [← same] at h
        subst b
        have nd := ndL.of_cons
        change ((left ++ [l]).map Prod.fst).Nodup at nd
        rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append'] at nd
        exact nd.2.2 hc (by simp)
    have sub : (left.map Prod.fst).Nodup :=
      ndL.sublist (((List.sublist_append_left left [l]).trans (List.sublist_cons_self _ _)).map _)
    have allN := List.nodup_append'.mpr ⟨ndR, List.nodup_reverse.mpr sub,
      fun b hb hc ↦ avoidMaps b hb b hc rfl⟩
    simpa [visits, split, meet, rightBlocks, backBlocks, List.append_assoc] using allN
  have len : visits.length = 2 + left.length + right.length := by
    have eL := congrArg List.length leftBlocks
    have eR := congrArg List.length rightBlocks
    simp only [List.length_map] at eL eR
    simp [visits, back, eL, eR]
    omega
  have large : 3 ≤ visits.length := by
    rw [len]
    by_contra! h
    have hL : left = [] := List.length_eq_zero_iff.mp (by omega)
    have hR : right = [] := List.length_eq_zero_iff.mp (by omega)
    exact headNe (by simpa [hL, hR, firstArrival] using same)
  have cycle : C.IsPortCycle visits := by
    exact (C.cycle_of_closed_visits (by simpa [visits] using closed)
      (by simpa [visits] using nodup) (by simpa [visits] using large))
  have backTurns : back.map C.visitTurn = (leftVs.map C.visitTurn).reverse := by
    rw [← List.map_reverse, List.map_map]
    apply List.map_congr_left
    intro v _
    exact ordinary_turn_symm _ _ _
  let rest := (rightVs ++ back).map C.visitTurn
  have perm : (visits.map C.visitTurn).Perm (C.visitTurn split :: C.visitTurn meet :: rest) := by
    simpa only [visits, rest, List.map_append, List.map_cons, List.cons_append] using
      (List.perm_middle (a := C.visitTurn meet) (l₁ := rightVs.map C.visitTurn)
        (l₂ := back.map C.visitTurn)).cons (C.visitTurn split)
  have good : ∀ t ∈ rest, t = .A ∨ t = .C ∨ t = .P := by
    intro t ht
    simp only [rest, List.map_append, List.mem_append, backTurns, List.mem_reverse] at ht
    exact ht.elim (rightGood t) (leftGood t)
  have hAllowed : C.visitTurn split ≠ .B ∨ C.visitTurn meet ≠ .B ∨ .C ∈ rest := by
    rcases allowed with atSplit | ⟨_, atMeet⟩ | ⟨b, eq, atInside⟩
    · exact Or.inl atSplit
    · exact Or.inr (Or.inl (atMeet l.2))
    · refine Or.inr (Or.inr ?_)
      have hc := hasC b atInside
      rw [eq] at hc
      exact List.mem_map.mpr (by
        obtain ⟨v, hv, ht⟩ := List.mem_map.mp hc
        exact ⟨v, List.mem_append_left _ hv, ht⟩)
  simpa only [len] using C.power_cycle_of_two_arbitrary_turns apart cycle perm good hAllowed

include C in
/-- The two-level branching and clipping argument produces the promised
short power cycle whenever the quotient has fewer than `2^q` vertices. -/
theorem power_cycle_of_branch_count [Finite J]
    (apart : ∀ a b, a ≠ b → Disjoint (T a).vertices (T b).vertices)
    (start : J × Fin 4) (q : ℕ) (many : Nat.card J < 2^q) :
    ∃ k ≥ 2, HasCycleLength G (2^k) ∧ 2^k ≤ 48 * (q+1) := by
  obtain ⟨xs, ys, fork, hx, hy, bx, by', ends⟩ := C.exists_forked_traces_with_same_end start q many
  have wrap (xs : List (J × Fin 4)) (good : xs.IsChain C.Follows)
      (rep : ¬ (xs.map Prod.fst).Nodup) (bound : xs.length ≤ 1+2*q) :
      ∃ k ≥ 2, HasCycleLength G (2^k) ∧ 2^k ≤ 48*(q+1) := by
    obtain ⟨a, mid, b, eq, chain, simple, large, bound'⟩ := C.exists_first_return xs good rep
    obtain ⟨k, hk, cycle, len⟩ := C.power_of_return apart eq chain simple large
    refine ⟨k, hk, cycle, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at bound' len
    omega
  by_cases simpleX : (xs.map Prod.fst).Nodup
  · by_cases simpleY : (ys.map Prod.fst).Nodup
    · obtain ⟨a, left, l, right, r, hl, hr, same, ndL, ndR, avoid, headNe, allowed,
        boundL, boundR⟩ := C.exists_first_fork_meeting fork hx hy simpleX simpleY ends
      obtain ⟨k, hk, cycle, len⟩ :=
        C.power_of_fork_meeting apart hl hr same ndL ndR avoid headNe allowed
      refine ⟨k, hk, cycle, ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at boundL boundR
      omega
    · exact wrap ys hy simpleY by'
  · exact wrap xs hx simpleX bx

end PortContraction

/-- The logarithmic upper bound for a nonempty factor of disjoint `124` thetas
with a perfect matching of new edges on their ports. -/
theorem logarithmic_power_cycle_of_124_factor {V I : Type u} {G : SimpleGraph V}
    [Finite I] [Nonempty I] (T : I → Theta G) (order : I → Equiv.Perm (Fin 3))
    (lengths : ∀ i k, ((T i).route (order i k)).length = SmallShape.arms124.armLength k)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    {M : G.Subgraph} (perfect : IsPortPerfectMatching T M) :
    ∃ k ≥ 2, HasCycleLength G (2^k) ∧
      2^k ≤ 48 * (Nat.clog 2 (Nat.card I + 1) + 1) := by
  let q := Nat.clog 2 (Nat.card I + 1)
  have many : Nat.card I < 2^q :=
    Nat.lt_of_succ_le (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) _)
  rcases cycle_or_port_contraction T order lengths apart perfect with h | h | h | ⟨J, ⟨C⟩⟩
  · exact ⟨2, by decide, h, by change 4 ≤ 48 * (q+1); omega⟩
  · exact ⟨3, by decide, h, by change 8 ≤ 48 * (q+1); omega⟩
  · exact ⟨4, by decide, h, by change 16 ≤ 48 * (q+1); omega⟩
  · have : Finite J := Finite.of_surjective C.block C.onto
    exact C.power_cycle_of_branch_count apart (C.block (Classical.choice inferInstance), 0)
      q (C.card_le.trans_lt many)

end Erdos64.Theta.Logarithmic
