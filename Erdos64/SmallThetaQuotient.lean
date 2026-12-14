import Erdos64.SmallThetaFactors
import Erdos64.BipartiteCore
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace Erdos64.Theta

open SimpleGraph

universe u
variable {V I : Type u} {G : SimpleGraph V} {T : I → Theta G}

/-- A power cycle in a simple quotient gives a power cycle in the original
graph. Only the matching edges representing the quotient edges are required. -/
theorem hasPowerCycle_of_simple_quotient
    (M : G.Subgraph) (matching : M.IsMatching) (J : SimpleGraph I)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (small : ∀ i, (T i).vertices.ncard ≤ 7)
    (port : ∀ {i j}, J.Adj i j → V)
    (ports : ∀ {i j} (h : J.Adj i j),
      port h ∈ (T i).vertices ∧ port h ≠ (T i).left ∧ port h ≠ (T i).right)
    (edges : ∀ {i j} (h : J.Adj i j), M.Adj (port h) (port h.symm))
    (power : HasPowerCycle J) : HasPowerCycle G := by
  classical
  by_cases four : HasCycleLength G 4
  · exact ⟨2, le_rfl, four⟩
  obtain ⟨k, hk, b, Q, cycle, len⟩ := power
  have large : 4 ≤ Q.length := by
    rw [len]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have inDarts : Q.darts ≠ [] := by
    intro empty
    have count := Q.length_darts
    rw [empty, List.length_nil] at count
    omega
  have inTail {i : I} (hi : i ∈ Q.support) : i ∈ Q.support.tail := by
    rw [Q.support_eq_cons] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Q.end_mem_tail_support cycle.not_nil
    · exact hi
  have incoming (i : I) (hi : i ∈ Q.support.tail) :
      ∃ d ∈ Q.darts, d.snd = i := by
    rw [← Q.map_snd_darts] at hi
    exact List.mem_map.mp hi
  have outgoing (i : I) (hi : i ∈ Q.support.tail) :
      ∃ d ∈ Q.darts, d.fst = i := by
    have hm := List.mem_of_mem_tail hi
    rw [← Q.map_fst_darts_append, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact List.mem_map.mp hm
    · exact ⟨Q.darts.head inDarts, List.head_mem inDarts, Q.head_darts_fst inDarts⟩
  choose prev prevMem prevEnd using incoming
  choose next nextMem nextStart using outgoing
  have nodupSnd : (Q.darts.map (·.snd)).Nodup := Q.map_snd_darts.symm ▸ cycle.support_nodup
  have nodupFst : (Q.darts.map (·.fst)).Nodup := by
    rw [Q.map_fst_darts, ← List.nodup_reverse, ← List.tail_reverse, ← Walk.support_reverse]
    exact cycle.reverse.support_nodup
  let entry (i : I) := if hi : i ∈ Q.support.tail then port (prev i hi).adj.symm else (T i).left
  let exit (i : I) := if hi : i ∈ Q.support.tail then port (next i hi).adj else (T i).right
  have entryEq (i : I) (hi : i ∈ Q.support.tail) : entry i = port (prev i hi).adj.symm :=
    dif_pos hi
  have exitEq (i : I) (hi : i ∈ Q.support.tail) : exit i = port (next i hi).adj :=
    dif_pos hi
  have entryPort (i : I) (hi : i ∈ Q.support.tail) :
      entry i ∈ (T i).vertices ∧ entry i ≠ (T i).left ∧ entry i ≠ (T i).right := by
    rw [entryEq i hi]
    have h := ports (prev i hi).adj.symm
    simpa only [prevEnd i hi] using h
  have exitPort (i : I) (hi : i ∈ Q.support.tail) :
      exit i ∈ (T i).vertices ∧ exit i ≠ (T i).left ∧ exit i ≠ (T i).right := by
    rw [exitEq i hi]
    have h := ports (next i hi).adj
    simpa only [nextStart i hi] using h
  have distinct (i : I) (hi : i ∈ Q.support.tail) : entry i ≠ exit i := by
    intro eq
    let p := prev i hi
    let q := next i hi
    have ends : p.snd = q.fst := (prevEnd i hi).trans (nextStart i hi).symm
    have different : p.fst ≠ q.snd := by
      intro same
      have edgeEq : p.edge = q.edge := by
        change s(p.fst, p.snd) = s(q.fst, q.snd)
        rw [same, ends, Sym2.eq_swap]
      have eqDart := List.inj_on_of_nodup_map (f := Dart.edge) cycle.edges_nodup
        (prevMem i hi) (nextMem i hi) edgeEq
      exact p.adj.ne ((congrArg (fun d : J.Dart ↦ d.fst) eqDart).trans ends.symm)
    rw [entryEq i hi, exitEq i hi] at eq
    have h := edges p.adj.symm
    change M.Adj (port (prev i hi).adj.symm) (port p.adj) at h
    rw [eq] at h
    have mate := matching.eq_of_adj_left h (edges q.adj)
    exact Set.disjoint_left.mp (apart p.fst q.snd different) (ports p.adj).1
      (mate.symm ▸ (ports q.adj.symm).1)
  have connects (d : J.Dart) (hd : d ∈ Q.darts) : M.Adj (exit d.fst) (entry d.snd) := by
    have hf := inTail (Q.dart_fst_mem_support_of_mem_darts hd)
    have hs := inTail (Q.dart_snd_mem_support_of_mem_darts hd)
    have eqF := List.inj_on_of_nodup_map nodupFst (nextMem _ hf) hd (nextStart _ hf)
    have eqS := List.inj_on_of_nodup_map nodupSnd (prevMem _ hs) hd (prevEnd _ hs)
    rw [exitEq _ hf, entryEq _ hs, congrArg (fun d : J.Dart ↦ port d.adj) eqF,
      congrArg (fun d : J.Dart ↦ port d.adj.symm) eqS]
    exact edges d.adj
  obtain ⟨_, _, _, a, C, simple, length, _⟩ :=
    lift_simple_quotient_cycle_fourfold M J apart Q cycle large entry exit
      (fun i _ ↦ (T i).exists_ordered_small_shape (small i) four)
      (fun i hi ↦ ⟨(entryPort i hi).1, (exitPort i hi).1⟩)
      (fun i hi ↦ (entryPort i hi).2) (fun i hi ↦ (exitPort i hi).2) distinct connects
  refine ⟨k + 2, by omega, a, C, simple, ?_⟩
  rw [length, len, pow_add]
  simp [Nat.mul_comm]

/-- In an order-minimal counterexample, no nonempty simple quotient on
disjoint small thetas can have minimum degree three, even if its matching
uses only some of the ports. -/
theorem simple_quotient_not_minDegree_three [Finite V] [Fintype I] [Nonempty I]
    (minimal : ShortCycleReductions.IsOrderMinimalCounterexample G)
    (M : G.Subgraph) (matching : M.IsMatching) (J : SimpleGraph I)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (small : ∀ i, (T i).vertices.ncard ≤ 7)
    (port : ∀ {i j}, J.Adj i j → V)
    (ports : ∀ {i j} (h : J.Adj i j),
      port h ∈ (T i).vertices ∧ port h ≠ (T i).left ∧ port h ≠ (T i).right)
    (edges : ∀ {i j} (h : J.Adj i j), M.Adj (port h) (port h.symm)) :
    ¬ (∀ i, 3 ≤ (J.neighborSet i).ncard) := by
  intro degree
  let pole : I ⊕ I → V := Sum.elim (fun i ↦ (T i).left) (fun i ↦ (T i).right)
  have mem (i : I) : (T i).left ∈ (T i).vertices ∧ (T i).right ∈ (T i).vertices :=
    ⟨⟨0, ((T i).route 0).start_mem_support⟩, ⟨0, ((T i).route 0).end_mem_support⟩⟩
  have same {i j : I} {x : V} (hi : x ∈ (T i).vertices) (hj : x ∈ (T j).vertices) : i = j := by
    by_contra ne
    exact Set.disjoint_left.mp (apart i j ne) hi hj
  have injective : Function.Injective pole := by
    rintro (i | i) (j | j) eq
    · change (T i).left = (T j).left at eq
      exact congrArg Sum.inl (same (mem i).1 (eq.symm ▸ (mem j).1))
    · change (T i).left = (T j).right at eq
      have e := same (mem i).1 (eq.symm ▸ (mem j).2)
      subst j
      exact ((T i).distinct eq).elim
    · change (T i).right = (T j).left at eq
      have e := same (mem i).2 (eq.symm ▸ (mem j).1)
      subst j
      exact ((T i).distinct eq.symm).elim
    · change (T i).right = (T j).right at eq
      exact congrArg Sum.inr (same (mem i).2 (eq.symm ▸ (mem j).2))
  have bound := Nat.card_le_card_of_injective pole injective
  rw [Nat.card_sum] at bound
  have smaller : Nat.card I < Nat.card V := by
    have pos : 0 < Nat.card I := Nat.card_pos
    omega
  exact minimal.2.1 (hasPowerCycle_of_simple_quotient M matching J apart small port ports edges
    (minimal.2.2.2 I J inferInstance degree smaller))

/-- An oriented external matching edge with its actual ports. Different edges
between the same two components are kept as different connectors. -/
structure QuotientConnector (T : I → Theta G) (M : G.Subgraph) where
  source : I
  target : I
  different : source ≠ target
  exit : V
  entry : V
  exitPort : (T source).IsPort exit
  entryPort : (T target).IsPort entry
  edge : M.Adj exit entry

/-- A perfect matching on exactly the theta ports, consisting of new edges. -/
structure IsPortPerfectMatching (T : I → Theta G) (M : G.Subgraph) : Prop where
  matching : M.IsMatching
  ports : ∀ x, x ∈ M.verts ↔ ∃ i, (T i).IsPort x
  newEdge : ∀ {x y}, M.Adj x y → ∀ i j, s(x, y) ∉ ((T i).route j).edges

namespace QuotientConnector

variable {M : G.Subgraph}

/-- The outgoing connector follows the incoming connector through a compliant
turn. Routes can use edges absorbed into the shared component. -/
def Follows (outgoing incoming : QuotientConnector T M) : Prop :=
  outgoing.source = incoming.target ∧ incoming.entry ≠ outgoing.exit ∧
    ∃ c : Fin 4, ∀ n ∈ compliantSpectrum c, ∃ r : PortRoute (T incoming.target),
      r.entry = incoming.entry ∧ r.exit = outgoing.exit ∧ r.walk.length + 1 = n

/-- A nonempty open quotient path. Connectors are listed in reverse traversal
order, so `last` is the edge entering the terminal component. -/
def IsCompliantPath (last : QuotientConnector T M) (rest : List (QuotientConnector T M)) :
    Prop :=
  (last :: rest).IsChain Follows ∧
    (last.target :: (last :: rest).map source).Nodup

/-- A finite quotient with an external connector has a longest simple
compliant path containing at least one connector. -/
theorem exists_longest_compliant_path [Finite I] (seed : QuotientConnector T M) :
    ∃ (last : QuotientConnector T M) (rest : List (QuotientConnector T M)),
      last.IsCompliantPath rest ∧
        ∀ (last' : QuotientConnector T M) (rest' : List (QuotientConnector T M)),
          last'.IsCompliantPath rest' → rest'.length ≤ rest.length := by
  classical
  letI := Fintype.ofFinite I
  let P (n : ℕ) := ∃ (last : QuotientConnector T M) (rest : List (QuotientConnector T M)),
    last.IsCompliantPath rest ∧ rest.length = n
  have p0 : P 0 := ⟨seed, [], ⟨by simp, by simpa using seed.different.symm⟩, rfl⟩
  obtain ⟨last, rest, path, length⟩ := Nat.findGreatest_spec (P := P)
    (Nat.zero_le (Fintype.card I)) p0
  refine ⟨last, rest, path, fun last' rest' path' ↦ ?_⟩
  have bound := path'.2.length_le_card
  simp only [List.length_cons, List.length_map] at bound
  rw [length]
  exact Nat.le_findGreatest (P := P) (by omega) ⟨last', rest', path', rfl⟩

/-- Every compliant exit of a longest path returns to a component already
visited. Since external connectors have distinct ends, it returns before
the terminal component, to one of the sources in the path. -/
theorem return_mem_of_longest {last : QuotientConnector T M}
    {rest : List (QuotientConnector T M)}
    (path : last.IsCompliantPath rest)
    (longest : ∀ (last' : QuotientConnector T M) (rest' : List (QuotientConnector T M)),
      last'.IsCompliantPath rest' → rest'.length ≤ rest.length)
    (outgoing : QuotientConnector T M) (turn : outgoing.Follows last) :
    outgoing.target ∈ (last :: rest).map source := by
  by_contra fresh
  have extend : outgoing.IsCompliantPath (last :: rest) := by
    refine ⟨List.isChain_cons_cons.mpr ⟨turn, path.1⟩, ?_⟩
    simp only [List.map_cons, turn.1]
    exact List.nodup_cons.mpr ⟨by
      intro h
      rcases List.mem_cons.mp h with eq | mem
      · exact outgoing.different (turn.1.trans eq.symm)
      · exact fresh (by simpa using mem), path.2⟩
  have impossible := longest outgoing (last :: rest) extend
  simp at impossible

private theorem target_mem_sources {last : QuotientConnector T M}
    {rest : List (QuotientConnector T M)}
    (chain : (last :: rest).IsChain Follows) {e : QuotientConnector T M} (mem : e ∈ rest) :
    e.target ∈ (last :: rest).map source := by
  induction rest generalizing last with
  | nil => simp at mem
  | cons next rest ih =>
    obtain ⟨step, chain'⟩ := List.isChain_cons_cons.mp chain
    rcases List.mem_cons.mp mem with rfl | h
    · simp [← step.1]
    · exact List.mem_cons_of_mem _ (ih chain' h)

/-- Cut a returned-to suffix off the original path. In the reverse connector
list `outgoing :: (later ++ [first])`, each source appears once; consecutive
connectors give compliant turns, while the final-to-initial turn joins two
distinct actual ports of `first.source`. If `later` is empty, the two
connectors are distinct matching edges on the same two components. -/
theorem cut_return (matching : M.IsMatching)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    {last : QuotientConnector T M} {rest : List (QuotientConnector T M)}
    (path : last.IsCompliantPath rest)
    (outgoing : QuotientConnector T M) (turn : outgoing.Follows last)
    (returns : outgoing.target ∈ (last :: rest).map source) :
    ∃ (later : List (QuotientConnector T M)) (first : QuotientConnector T M)
        (earlier : List (QuotientConnector T M)),
      last :: rest = later ++ first :: earlier ∧ first.source = outgoing.target ∧
        (later = [] ↔ outgoing.target = last.source) ∧
        (outgoing :: (later ++ [first])).IsChain Follows ∧
        ((outgoing :: (later ++ [first])).map source).Nodup ∧
        first.exit ≠ outgoing.entry ∧
        s(outgoing.exit, outgoing.entry) ≠ s(first.exit, first.entry) := by
  obtain ⟨first, mem, sourceEq⟩ := List.mem_map.mp returns
  obtain ⟨later, earlier, split⟩ := List.append_of_mem mem
  have segmentEq : (later ++ [first]) ++ earlier = last :: rest := by
    simpa only [List.append_assoc, List.singleton_append] using split.symm
  have segment : (later ++ [first]) <+: (last :: rest) := ⟨earlier, segmentEq⟩
  have two : later = [] ↔ outgoing.target = last.source := by
    cases later with
    | nil =>
      have eq : last = first := (List.cons.inj split).1
      simp [eq, sourceEq]
    | cons next later =>
      constructor
      · simp
      · intro eq
        have tailEq : rest = later ++ first :: earlier := (List.cons.inj split).2
        have repeated : last.source ∈ rest.map source :=
          List.mem_map.mpr ⟨first, by rw [tailEq]; simp, sourceEq.trans eq⟩
        exact ((List.nodup_cons.mp path.2.tail).1 repeated).elim
  have chain : (outgoing :: (later ++ [first])).IsChain Follows :=
    (List.isChain_cons_cons.mpr ⟨turn, path.1⟩).prefix
      ⟨earlier, by simpa only [List.cons_append] using congrArg (outgoing :: ·) segmentEq⟩
  have distinct : ((outgoing :: (later ++ [first])).map source).Nodup := by
    rw [List.map_cons, turn.1]
    exact List.nodup_cons.mpr ⟨fun h ↦ (List.nodup_cons.mp path.2).1
      (segment.sublist.map source |>.subset h), (path.2.tail.sublist (segment.sublist.map source))⟩
  have closingPorts : first.exit ≠ outgoing.entry := by
    intro same
    have adj : M.Adj first.exit outgoing.exit := same ▸ outgoing.edge.symm
    have mates := matching.eq_of_adj_left first.edge adj
    have targetEq : first.target = last.target := by
      by_contra ne
      exact Set.disjoint_left.mp (apart first.target last.target ne) first.entryPort.1
        (by simpa only [mates, turn.1] using outgoing.exitPort.1)
    rcases List.mem_cons.mp mem with eq | tail
    · exact turn.2.1 (eq ▸ mates)
    · exact (List.nodup_cons.mp path.2).1 (targetEq ▸ target_mem_sources path.1 tail)
  refine ⟨later, first, earlier, split, sourceEq, two, chain, distinct, closingPorts, ?_⟩
  intro eq
  rcases Sym2.eq_iff.mp eq with same | swapped
  · exact Set.disjoint_left.mp (apart outgoing.source first.source
      (fun eq ↦ outgoing.different (eq.trans sourceEq))) outgoing.exitPort.1
      (same.1 ▸ first.exitPort.1)
  · exact closingPorts swapped.2.symm

/-- A longest compliant path admits a returned cycle whenever every incoming
connector has an available compliant exit. The result retains the original
matching edge at every connector, including in a two-component return. -/
theorem exists_first_return [Finite I] (seed : QuotientConnector T M)
    (matching : M.IsMatching)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (extend : ∀ incoming : QuotientConnector T M,
      ∃ outgoing : QuotientConnector T M, outgoing.Follows incoming) :
    ∃ (last outgoing first : QuotientConnector T M)
        (rest later earlier : List (QuotientConnector T M)),
      last.IsCompliantPath rest ∧
        (∀ (last' : QuotientConnector T M) (rest' : List (QuotientConnector T M)),
          last'.IsCompliantPath rest' → rest'.length ≤ rest.length) ∧ outgoing.Follows last ∧
        last :: rest = later ++ first :: earlier ∧ first.source = outgoing.target ∧
        (later = [] ↔ outgoing.target = last.source) ∧
        (outgoing :: (later ++ [first])).IsChain Follows ∧
        ((outgoing :: (later ++ [first])).map source).Nodup ∧
        first.exit ≠ outgoing.entry ∧
        s(outgoing.exit, outgoing.entry) ≠ s(first.exit, first.entry) := by
  obtain ⟨last, rest, path, longest⟩ := exists_longest_compliant_path seed
  obtain ⟨outgoing, turn⟩ := extend last
  obtain ⟨later, first, earlier, split, eq, two, chain, distinct, ports, edges⟩ :=
    cut_return matching apart path outgoing turn (return_mem_of_longest path longest outgoing turn)
  exact ⟨last, outgoing, first, rest, later, earlier, path, longest,
    turn, split, eq, two, chain, distinct, ports, edges⟩

/-- A port whose matched partner is outside its own component yields an
oriented quotient connector with that port as its exit. -/
theorem exists_connector_of_external_port (perfect : IsPortPerfectMatching T M)
    {i : I} {x : V} (port : (T i).IsPort x)
    (external : ∀ y, (T i).IsPort y → ¬ M.Adj x y) :
    ∃ d : QuotientConnector T M, d.source = i ∧ d.exit = x := by
  obtain ⟨y, edge, _⟩ := perfect.matching ((perfect.ports x).mpr ⟨i, port⟩)
  obtain ⟨j, mate⟩ := (perfect.ports y).mp (M.edge_vert (M.symm edge))
  have different : i ≠ j := fun eq ↦ external y (eq.symm ▸ mate) edge
  exact ⟨⟨i, j, different, x, y, port, mate, edge⟩, rfl, rfl⟩

private theorem remaining_mate_external (perfect : IsPortPerfectMatching T M)
    (noFour : ¬ HasCycleLength G 4) {i : I} (small : (T i).vertices.ncard ≤ 7)
    {a b x : V} (ha : (T i).IsPort a) (hb : (T i).IsPort b) (internal : M.Adj a b)
    (hx : (T i).IsRemainingPort a b x) :
    ∀ y, (T i).IsPort y → ¬ M.Adj x y := by
  intro y hy edge
  have ya : y ≠ a := by
    rintro rfl
    exact hx.2.2 (perfect.matching.eq_of_adj_left (M.symm edge) internal)
  have yb : y ≠ b := by
    rintro rfl
    exact hx.2.1 (perfect.matching.eq_of_adj_left (M.symm edge) (M.symm internal))
  exact noFour ((T i).four_cycle_of_second_absorbed_edge small ha hb (M.adj_sub internal)
    (perfect.newEdge internal i) hx ⟨hy, ya, yb⟩ (M.adj_sub edge) (perfect.newEdge edge i))

/-- A perfect port matching supplies a real compliant outgoing connector for
every incoming connector, including at components with an absorbed edge. -/
theorem exists_compliant_exit_of_port_matching (perfect : IsPortPerfectMatching T M)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (small : ∀ i, (T i).vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4)
    (incoming : QuotientConnector T M) :
    ∃ outgoing : QuotientConnector T M, outgoing.Follows incoming := by
  classical
  have incomingExternal (a : V) (ha : (T incoming.target).IsPort a) :
      ¬ M.Adj incoming.entry a := by
    intro internal
    have eq := perfect.matching.eq_of_adj_left (M.symm incoming.edge) internal
    exact Set.disjoint_left.mp (apart incoming.source incoming.target incoming.different)
      incoming.exitPort.1 (eq ▸ ha.1)
  have make (y : V) (hy : (T incoming.target).IsPort y) (ne : incoming.entry ≠ y)
      (external : ∀ z, (T incoming.target).IsPort z → ¬ M.Adj y z)
      (realize : ∃ c : Fin 4, ∀ n ∈ compliantSpectrum c,
        ∃ r : PortRoute (T incoming.target),
          r.entry = incoming.entry ∧ r.exit = y ∧ r.walk.length + 1 = n) :
      ∃ outgoing : QuotientConnector T M, outgoing.Follows incoming := by
    obtain ⟨outgoing, source, exit⟩ := exists_connector_of_external_port perfect hy external
    exact ⟨outgoing, source, by simpa only [exit] using ne,
      by simpa only [exit] using realize⟩
  by_cases hasInternal : ∃ a b, (T incoming.target).IsPort a ∧
      (T incoming.target).IsPort b ∧ M.Adj a b
  · obtain ⟨a, b, ha, hb, internal⟩ := hasInternal
    have remaining : (T incoming.target).IsRemainingPort a b incoming.entry := by
      refine ⟨incoming.entryPort, ?_, ?_⟩
      · intro eq
        exact incomingExternal b hb (by simpa only [eq] using internal)
      · intro eq
        exact incomingExternal a ha (by simpa only [eq] using M.symm internal)
    obtain ⟨y, hy, ne, realize⟩ := (T incoming.target).absorbed_compliant_exit
      (small _) noFour ha hb (M.adj_sub internal) (perfect.newEdge internal _) remaining
    refine make y hy.1 ne
      (remaining_mate_external perfect noFour (small _) ha hb internal hy) ⟨0, ?_⟩
    intro n hn
    obtain ⟨r, entry, exit, len, _⟩ := realize n hn
    exact ⟨r, entry, exit, len⟩
  · obtain ⟨y, _, _, turn, _⟩ := (T incoming.target).two_compliant_exits
      (small _) noFour incoming.entryPort
    obtain ⟨_, hy, ne, c, realize⟩ := turn
    refine make y hy ne (fun z hz edge ↦ hasInternal ⟨y, z, hy, hz, edge⟩) ⟨c, ?_⟩
    intro n hn
    obtain ⟨r, entry, exit, len, _⟩ := realize n hn
    exact ⟨r, entry, exit, len⟩

private theorem exists_connector_of_port_matching [Nonempty I]
    (perfect : IsPortPerfectMatching T M)
    (small : ∀ i, (T i).vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4) :
    Nonempty (QuotientConnector T M) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  by_cases hasInternal : ∃ a b, (T i).IsPort a ∧ (T i).IsPort b ∧ M.Adj a b
  · obtain ⟨a, b, ha, hb, internal⟩ := hasInternal
    obtain ⟨x, port⟩ := (T i).exists_port_avoiding_two (small i) noFour a b
    obtain ⟨d, _, _⟩ := exists_connector_of_external_port perfect port.1
      (remaining_mate_external perfect noFour (small i) ha hb internal port)
    exact ⟨d⟩
  · obtain ⟨x, port, _, _⟩ := (T i).exists_port_avoiding_two (small i) noFour
      (T i).left (T i).right
    obtain ⟨d, _, _⟩ := exists_connector_of_external_port perfect port
      (fun y hy edge ↦ hasInternal ⟨x, y, port, hy, edge⟩)
    exact ⟨d⟩

/-- The perfect port matching itself supplies both a seed connector and the
local extensions for the first-return construction. -/
theorem exists_first_return_of_port_matching [Finite I] [Nonempty I]
    (perfect : IsPortPerfectMatching T M)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (small : ∀ i, (T i).vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4) :
    ∃ (last outgoing first : QuotientConnector T M)
        (rest later earlier : List (QuotientConnector T M)),
      last.IsCompliantPath rest ∧
        (∀ (last' : QuotientConnector T M) (rest' : List (QuotientConnector T M)),
          last'.IsCompliantPath rest' → rest'.length ≤ rest.length) ∧ outgoing.Follows last ∧
        last :: rest = later ++ first :: earlier ∧ first.source = outgoing.target ∧
        (later = [] ↔ outgoing.target = last.source) ∧
        (outgoing :: (later ++ [first])).IsChain Follows ∧
        ((outgoing :: (later ++ [first])).map source).Nodup ∧
        first.exit ≠ outgoing.entry ∧
        s(outgoing.exit, outgoing.entry) ≠ s(first.exit, first.entry) := by
  obtain ⟨seed⟩ := exists_connector_of_port_matching perfect small noFour
  exact exists_first_return seed perfect.matching apart
    (exists_compliant_exit_of_port_matching perfect apart small noFour)

private def realizes (i : I) (x y : V) (values : Finset ℕ) : Prop :=
  ∀ n ∈ values, ∃ r : PortRoute (T i), r.entry = x ∧ r.exit = y ∧ r.walk.length + 1 = n

private def reverseStep {i : I} (r : PortRoute (T i)) : Σ i, PortRoute (T i) :=
  ⟨i, ⟨r.exit, r.entry, r.distinct.symm, r.walk.reverse, r.simple.reverse,
    fun x hx ↦ r.inside x (by simpa using hx)⟩⟩

private def joins (a b : Σ i, PortRoute (T i)) : Prop := M.Adj a.2.exit b.2.entry

private theorem turn_realizes {outgoing incoming : QuotientConnector T M}
    (same : outgoing.source = incoming.target) {c : Fin 4}
    (h : realizes (T := T) incoming.target incoming.entry outgoing.exit (compliantSpectrum c)) :
    realizes (T := T) outgoing.source incoming.entry outgoing.exit (compliantSpectrum c) := by
  rw [same]
  exact h

-- Route lists follow the reverse traversal of the quotient connectors.
private theorem prepend_turn {d e : QuotientConnector T M}
    {steps : List (Σ i, PortRoute (T i))} {z : V} (nonempty : steps ≠ [])
    (head : ∀ r ∈ steps.head?, r.2.entry = e.exit)
    (tail : ∀ r ∈ steps.getLast?, r.2.exit = z)
    (chain : steps.IsChain (joins (M := M)))
    {r : PortRoute (T d.source)} (start : r.entry = e.entry)
    (finish : r.exit = d.exit) :
    let rs := reverseStep r :: steps
    (∀ a ∈ rs.head?, a.2.entry = d.exit) ∧
      (∀ a ∈ rs.getLast?, a.2.exit = z) ∧ rs.IsChain (joins (M := M)) := by
  refine ⟨?_, ?_, List.isChain_cons'.mpr ⟨?_, chain⟩⟩
  · simp [reverseStep, finish]
  · cases steps with
    | nil => exact (nonempty rfl).elim
    | cons a as => simpa using tail
  · intro b hb
    change M.Adj r.entry b.2.entry
    rw [start, head b hb]
    exact M.symm e.edge

private theorem select_turns (first : QuotientConnector T M)
    (head : QuotientConnector T M) (tail : List (QuotientConnector T M))
    (chain : (head :: tail).IsChain Follows) :
    ∃ cs : List (Fin 4), cs.length = tail.length ∧
      ∀ (closing : PortRoute (T first.source)), closing.exit = first.exit →
      (head :: tail).getLast? = some first →
      ∀ ns : List ℕ, List.Forall₂ (fun c n ↦ n ∈ compliantSpectrum c) cs ns →
        ∃ steps : List (Σ i, PortRoute (T i)),
          steps.map Sigma.fst = (head :: tail).map source ∧
          (∀ r ∈ steps.head?, r.2.entry = head.exit) ∧
          (∀ r ∈ steps.getLast?, r.2.exit = closing.entry) ∧
          steps.IsChain (joins (M := M)) ∧
          steps.length + (steps.map fun r ↦ r.2.walk.length).sum =
            ns.sum + (closing.walk.length + 1) := by
  induction tail generalizing head with
  | nil =>
    refine ⟨[], rfl, fun closing finish last ns fits ↦ ?_⟩
    have eq : head = first := by simpa using last
    subst head
    cases fits
    exact ⟨[reverseStep closing], rfl, by simp [reverseStep, finish], by simp [reverseStep],
      by simp, by simp [reverseStep, Nat.add_comm]⟩
  | cons next tail ih =>
    obtain ⟨turn, rest⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨cs, count, chooseRoutes⟩ := ih next rest
    obtain ⟨c, realize⟩ := turn.2.2
    refine ⟨c :: cs, by simp [count], fun closing finish last ns fits ↦ ?_⟩
    cases fits with
    | @cons _ n _ ns hn fits =>
      obtain ⟨steps, sources, start, finish', joins', total⟩ :=
        chooseRoutes closing finish (by simpa using last) ns fits
      obtain ⟨r, entry, exit, len⟩ := turn_realizes turn.1 realize n hn
      have nonempty : steps ≠ [] := by
        intro eq
        simp [eq] at sources
      obtain ⟨head', tail', chain'⟩ := prepend_turn nonempty start finish' joins' entry exit
      refine ⟨reverseStep r :: steps, by simp [reverseStep, sources], head', tail', chain', ?_⟩
      simp only [List.length_cons, List.map_cons, List.sum_cons, reverseStep, Walk.length_reverse]
      omega

open private power_in_closing_interval label_injective remainingPort_has_label
  from Erdos64.SmallThetaFactors

private theorem long_sum_has_power (cs : List (Fin 4)) (large : 12 ≤ cs.length)
    (values : Finset ℕ) (bounds : ∃ a ∈ values, ∃ b ∈ values, a ≤ 4 ∧ 5 ≤ b ∧ b ≤ 7) :
    ShortReturnHasPower cs values := by
  obtain ⟨a, ha, b, hb, low, high, cap⟩ := bounds
  obtain ⟨e, exp, lo, hi⟩ := power_in_closing_interval (cs.length + 1) (by omega)
  have shift : ∃ v ∈ values, 3 * cs.length + v ≤ 2 ^ e ∧ 2 ^ e ≤ 6 * cs.length + v := by
    by_cases h : 2 ^ e ≤ 6 * cs.length + a
    · exact ⟨a, ha, by omega, h⟩
    · exact ⟨b, hb, by omega, by omega⟩
  obtain ⟨v, hv, vlo, vhi⟩ := shift
  obtain ⟨ns, fits, sum⟩ := compliant_contributions_interval cs large (2 ^ e - v)
    (by omega) (by omega)
  exact ⟨ns, v, e, fits, hv, exp, by omega⟩

private theorem original_bounds (s : SmallShape) (u v : Fin s.order)
    (hu : 2 ≤ u.val) (hv : 2 ≤ v.val) (ne : u ≠ v) :
    ∃ a ∈ (s.contributions u v).toFinset, ∃ b ∈ (s.contributions u v).toFinset,
      a ≤ 4 ∧ 5 ≤ b ∧ b ≤ 7 := by
  cases s <;> revert ne hv hu v u <;> decide +kernel

private theorem absorbed_bounds (s : SmallShape) (a b u v : Fin s.order) :
    ∃ x ∈ s.absorbedContributions a b u v, ∃ y ∈ s.absorbedContributions a b u v,
      x ≤ 4 ∧ 5 ≤ y ∧ y ≤ 7 := by
  refine ⟨4, ?_, 5, ?_, by decide, by decide, by decide⟩ <;>
    unfold SmallShape.absorbedContributions <;> split <;> simp

/-- A returned suffix has actual port routes whose contributions sum to a
power of two. The routes are listed in reverse connector order. -/
def SuccessfulReturn (outgoing last : QuotientConnector T M)
    (rest : List (QuotientConnector T M)) : Prop :=
  ∃ (tail : List (QuotientConnector T M)) (steps : List (Σ i, PortRoute (T i))) (e : ℕ),
    (last :: tail) <+: (last :: rest) ∧
      steps.map Sigma.fst = (outgoing :: last :: tail).map source ∧
      (steps.map Sigma.fst).Nodup ∧
      steps.IsChain (fun a b ↦ M.Adj a.2.exit b.2.entry) ∧
      (∀ r ∈ steps.head?, r.2.entry = outgoing.exit) ∧
      (∀ r ∈ steps.getLast?, r.2.exit = outgoing.entry) ∧
      2 ≤ e ∧ steps.length + (steps.map fun r ↦ r.2.walk.length).sum = 2 ^ e

/-- A successful return lifts along its actual matching connectors. -/
theorem SuccessfulReturn.hasPowerCycle {outgoing last : QuotientConnector T M}
    {rest : List (QuotientConnector T M)}
    (success : outgoing.SuccessfulReturn last rest)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices) : HasPowerCycle G := by
  obtain ⟨tail, steps, e, _, ids, distinct, chain, head, last, exp, total⟩ := success
  have size : 2 ≤ steps.length := by
    have h := congrArg List.length ids
    simp at h
    omega
  obtain ⟨x, cycle, simple, _, len⟩ := lift_quotient_cycle_of_port_routes M apart steps
    distinct size chain (by
      intro a ha b hb
      rw [last a ha, head b hb]
      exact M.symm outgoing.edge)
  exact ⟨e, exp, x, cycle, simple, len.trans total⟩

private theorem select_successful_return {outgoing head first : QuotientConnector T M}
    {rest : List (QuotientConnector T M)}
    {tail : List (QuotientConnector T M)}
    (prefixPath : (head :: tail) <+: (head :: rest))
    (distinct : ((outgoing :: head :: tail).map source).Nodup)
    {c : Fin 4} (turn : realizes (T := T) outgoing.source head.entry outgoing.exit
      (compliantSpectrum c))
    (last : (head :: tail).getLast? = some first) (chain : (head :: tail).IsChain Follows)
    (values : Finset ℕ) (close : realizes (T := T) first.source outgoing.entry first.exit values)
    (choosePower : ∀ cs : List (Fin 4), cs.length = tail.length →
      ShortReturnHasPower (c :: cs) values) : outgoing.SuccessfulReturn head rest := by
  obtain ⟨cs, count, chooseRoutes⟩ := select_turns first head tail chain
  obtain ⟨ns, v, e, fits, hv, exp, sum⟩ := choosePower cs count
  obtain ⟨closing, entry, exit, len⟩ := close v hv
  cases fits with
  | @cons _ n _ ns hn fits =>
    obtain ⟨steps, sources, start, finish, joins', total⟩ :=
      chooseRoutes closing exit last ns fits
    obtain ⟨r, hr₁, hr₂, hr₃⟩ := turn n hn
    have nonempty : steps ≠ [] := by
      intro eq
      simp [eq] at sources
    obtain ⟨head', tail', chain'⟩ := prepend_turn nonempty start finish joins' hr₁ hr₂
    let rs := reverseStep r :: steps
    have ids : rs.map Sigma.fst = (outgoing :: head :: tail).map source := by
      simp [rs, reverseStep, sources]
    refine ⟨tail, rs, e, prefixPath, ids, ids.symm ▸ distinct, chain', head',
      fun a ha ↦ (tail' a ha).trans entry, exp, ?_⟩
    simp only [rs, List.length_cons, List.map_cons, List.sum_cons, reverseStep,
      Walk.length_reverse] at sum ⊢
    omega

private theorem no_internal_mate_of_crossing (matching : M.IsMatching)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    {i j : I} {x y : V} (different : i ≠ j) (hy : (T j).IsPort y) (edge : M.Adj x y) :
    ∀ z, (T i).IsPort z → ¬ M.Adj x z := by
  intro z hz internal
  have eq := matching.eq_of_adj_left edge internal
  exact Set.disjoint_left.mp (apart i j different) (eq ▸ hz.1) hy.1

private theorem remaining_of_no_internal_mate
    {i : I} {a b x : V} (ha : (T i).IsPort a) (hb : (T i).IsPort b)
    (edge : M.Adj a b) (hx : (T i).IsPort x)
    (external : ∀ z, (T i).IsPort z → ¬ M.Adj x z) :
    (T i).IsRemainingPort a b x := by
  refine ⟨hx, ?_, ?_⟩
  · intro eq
    exact external b hb (by simpa only [eq] using edge)
  · intro eq
    exact external a ha (by simpa only [eq] using M.symm edge)

-- A failed return must be a two-component return, and its closing partner
-- is read in a fixed labelling of the penultimate component.
private theorem exceptional_of_unsuccessful_return (matching : M.IsMatching)
    (newEdge : ∀ {x y}, M.Adj x y → ∀ i j, s(x, y) ∉ ((T i).route j).edges)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (small : ∀ i, (T i).vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4)
    (shape : I → SmallShape) (order : I → Equiv.Perm (Fin 3))
    (lengths : ∀ i k, ((T i).route (order i k)).length = (shape i).armLength k)
    {last outgoing : QuotientConnector T M} {rest : List (QuotientConnector T M)}
    (unsuccessful : ¬ outgoing.SuccessfulReturn last rest)
    (path : last.IsCompliantPath rest)
    (longest : ∀ (d : QuotientConnector T M) (ds : List (QuotientConnector T M)),
      d.IsCompliantPath ds → ds.length ≤ rest.length)
    (same : outgoing.source = last.target) (ne : last.entry ≠ outgoing.exit)
    (c : Fin 4) (turn : realizes (T := T) last.target last.entry outgoing.exit (compliantSpectrum c))
    (u : Fin (shape last.source).order)
    (labelU : (shape last.source).label (T last.source) (order last.source) u = last.exit) :
    outgoing.target = last.source ∧
      s(outgoing.exit, outgoing.entry) ≠ s(last.exit, last.entry) ∧
      ∃ v : Fin (shape last.source).order, 2 ≤ v.val ∧ u ≠ v ∧
        (shape last.source).label (T last.source) (order last.source) v = outgoing.entry ∧
          ShortReturnFailure [c] ((shape last.source).contributions u v).toFinset := by
  classical
  have follows : outgoing.Follows last := ⟨same, ne, c, turn⟩
  obtain ⟨later, first, earlier, split, target, _, chain, distinct, ports, differentEdges⟩ :=
    cut_return matching apart path outgoing follows
      (return_mem_of_longest path longest outgoing follows)
  have segment : ∃ tail, later ++ [first] = last :: tail := by
    cases later with
    | nil =>
      have eq : last = first := (List.cons.inj split).1
      exact ⟨[], by rw [eq]; rfl⟩
    | cons d ds =>
      have eq : last = d := (List.cons.inj split).1
      exact ⟨ds ++ [first], by simp [eq]⟩
  obtain ⟨tail, segment⟩ := segment
  have prefixPath : (last :: tail) <+: (last :: rest) :=
    ⟨earlier, by rw [← segment, List.append_assoc, List.singleton_append, ← split]⟩
  rw [segment] at chain distinct
  have final : (last :: tail).getLast? = some first := by rw [← segment]; simp
  have cannot (values : Finset ℕ)
      (close : realizes (T := T) first.source outgoing.entry first.exit values)
      (bounds : ∃ a ∈ values, ∃ b ∈ values, a ≤ 4 ∧ 5 ≤ b ∧ b ≤ 7) :
      ∃ cs : List (Fin 4), cs.length = tail.length ∧ (c :: cs).length ≤ 11 ∧
        ¬ ShortReturnHasPower (c :: cs) values := by
    by_contra! h
    apply unsuccessful
    apply select_successful_return prefixPath distinct (turn_realizes same turn) final
      chain.tail values close
    intro cs count
    by_cases short : (c :: cs).length ≤ 11
    · exact h cs count short
    · exact long_sum_has_power _ (by omega) values bounds
  have inPort : (T first.source).IsPort outgoing.entry := target ▸ outgoing.entryPort
  let i := first.source
  by_cases internal : ∃ a b, (T i).IsPort a ∧ (T i).IsPort b ∧ M.Adj a b
  · obtain ⟨a, b, ha, hb, edge⟩ := internal
    obtain ⟨s, perm, p, q, lens, ea, eb, chord⟩ :=
      (T i).absorbable_edge_labels (small i) noFour ha hb (M.adj_sub edge)
        (newEdge edge i)
    have leftIn := remaining_of_no_internal_mate ha hb edge inPort (by
      change ∀ z, (T first.source).IsPort z → ¬ M.Adj outgoing.entry z
      rw [target]
      exact no_internal_mate_of_crossing matching apart outgoing.different.symm
        outgoing.exitPort (M.symm outgoing.edge))
    have leftOut := remaining_of_no_internal_mate ha hb edge first.exitPort
      (no_internal_mate_of_crossing matching apart first.different first.entryPort first.edge)
    obtain ⟨x, hx, ex⟩ := remainingPort_has_label s (T i) perm lens ea eb leftIn
    obtain ⟨y, hy, ey⟩ := remainingPort_has_label s (T i) perm lens ea eb leftOut
    have xy : x ≠ y := fun eq ↦ ports (ey.symm.trans (eq.symm ▸ ex))
    have close : realizes (T := T) i outgoing.entry first.exit (s.absorbedContributions p q x y) := by
      intro n hn
      obtain ⟨r, h₁, h₂, h₃, _⟩ := s.realize_absorbed_contribution (T i) perm lens chord
        (by simpa only [ea, eb] using M.adj_sub edge) hx hy xy hn
      exact ⟨r, h₁.trans ex, h₂.trans ey, h₃⟩
    obtain ⟨cs, _, short, bad⟩ := cannot _ close (absorbed_bounds s p q x y)
    exact (bad (s.absorbed_short_return_has_power p q x y (c :: cs) (by simp) short)).elim
  · let s := shape i
    let perm := order i
    obtain ⟨x, hx, ex⟩ := s.port_has_label (T i) perm (lengths i)
      inPort.1 inPort.2.1 inPort.2.2
    obtain ⟨y, hy, ey⟩ := s.port_has_label (T i) perm (lengths i)
      first.exitPort.1 first.exitPort.2.1 first.exitPort.2.2
    -- The table uses the order exit, entry; the desired actual path uses entry, exit.
    have xy : x ≠ y := fun eq ↦ ports (ey.symm.trans (eq.symm ▸ ex))
    have symmetric : s.contributions x y = s.contributions y x := by
      unfold SmallShape.contributions
      rw [min_comm x.val y.val, max_comm x.val y.val]
    have close : realizes (T := T) i outgoing.entry first.exit (s.contributions x y).toFinset := by
      intro n hn
      obtain ⟨r, h₁, h₂, h₃, _⟩ :=
        s.realize_contribution (T i) perm (lengths i) xy (List.mem_toFinset.mp hn)
      exact ⟨r, h₁.trans ex, h₂.trans ey, h₃⟩
    obtain ⟨cs, count, short, bad⟩ := cannot _ close (original_bounds s x y hx hy xy)
    have failure : ShortReturnFailure (c :: cs) (s.contributions x y).toFinset := by
      by_contra good
      exact bad ((s.original_short_return_has_power_iff x y hx hy xy _
        (by simp) short).mpr good)
    have empty : cs = [] := by
      rcases failure with ⟨eq, _⟩ | ⟨eq, _⟩ <;> exact (List.cons.inj eq).2
    have tailNil : tail = [] := List.length_eq_zero_iff.mp (by simpa [empty] using count.symm)
    have eq : first = last := by simpa [tailNil, eq_comm] using final
    dsimp [i, s, perm] at x y ex ey failure symmetric
    subst first
    have yU := label_injective (shape last.source) (T last.source) (order last.source)
      (lengths last.source) (ey.trans labelU.symm)
    subst y
    rw [empty, symmetric] at failure
    exact ⟨target.symm, differentEdges, x, hx, xy.symm, ex, failure⟩

/-- Some compliant exit of a longest path yields a power cycle. If both
exits of an original terminal component failed, the exceptional table would
give them the same closing port, contrary to the matching. -/
theorem exists_successful_return_of_longest_compliant_path (perfect : IsPortPerfectMatching T M)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (small : ∀ i, (T i).vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4)
    {last : QuotientConnector T M} {rest : List (QuotientConnector T M)}
    (path : last.IsCompliantPath rest)
    (longest : ∀ (d : QuotientConnector T M) (ds : List (QuotientConnector T M)),
      d.IsCompliantPath ds → ds.length ≤ rest.length) :
    ∃ outgoing : QuotientConnector T M, outgoing.Follows last ∧
      outgoing.SuccessfulReturn last rest := by
  classical
  by_contra! noExit
  choose shape order lengths using fun i : I ↦ (T i).exists_ordered_small_shape (small i) noFour
  obtain ⟨u, hu, eu⟩ := (shape last.source).port_has_label (T last.source) (order last.source)
    (lengths last.source) last.exitPort.1 last.exitPort.2.1 last.exitPort.2.2
  have badExit (y : V) (hy : (T last.target).IsPort y) (ne : last.entry ≠ y)
      (external : ∀ z, (T last.target).IsPort z → ¬ M.Adj y z)
      (c : Fin 4) (turn : realizes (T := T) last.target last.entry y (compliantSpectrum c)) :
      ∃ v : Fin (shape last.source).order, 2 ≤ v.val ∧ u ≠ v ∧
        ShortReturnFailure [c] ((shape last.source).contributions u v).toFinset ∧
        M.Adj y ((shape last.source).label (T last.source) (order last.source) v) := by
    obtain ⟨outgoing, source, exit⟩ := exists_connector_of_external_port perfect hy external
    have ne' : last.entry ≠ outgoing.exit := by simpa only [exit] using ne
    have turn' : realizes (T := T) last.target last.entry outgoing.exit (compliantSpectrum c) := by
      simpa only [exit] using turn
    obtain ⟨_, _, v, hv, different, ev, fail⟩ :=
      exceptional_of_unsuccessful_return perfect.matching perfect.newEdge
        apart small noFour shape order lengths
        (noExit outgoing ⟨source, ne', c, turn'⟩) path longest source ne' c turn' u eu
    exact ⟨v, hv, different, fail, by simpa only [exit, ev] using outgoing.edge⟩
  by_cases internal : ∃ a b, (T last.target).IsPort a ∧ (T last.target).IsPort b ∧ M.Adj a b
  · obtain ⟨a, b, ha, hb, edge⟩ := internal
    have remain := remaining_of_no_internal_mate ha hb edge last.entryPort
      (no_internal_mate_of_crossing perfect.matching apart last.different.symm last.exitPort
        (M.symm last.edge))
    obtain ⟨y, hy, ne, routes⟩ := (T last.target).absorbed_compliant_exit (small _) noFour
      ha hb (M.adj_sub edge) (perfect.newEdge edge _) remain
    obtain ⟨v, _, _, fail, _⟩ := badExit y hy.1 ne
      (remaining_mate_external perfect noFour (small _) ha hb edge hy) 0 (by
        intro n hn
        obtain ⟨r, h₁, h₂, h₃, _⟩ := routes n hn
        exact ⟨r, h₁, h₂, h₃⟩)
    simp [ShortReturnFailure] at fail
  · obtain ⟨y, z, ports, turnY, turnZ⟩ := (T last.target).two_compliant_exits
      (small _) noFour last.entryPort
    have classify (x : V) (turn : (T last.target).IsCompliantTurn last.entry x) :
        ∃ (c : Fin 4) (v : Fin (shape last.source).order), 2 ≤ v.val ∧ u ≠ v ∧
          ShortReturnFailure [c] ((shape last.source).contributions u v).toFinset ∧
          M.Adj x ((shape last.source).label (T last.source) (order last.source) v) := by
      obtain ⟨_, hx, ne, c, routes⟩ := turn
      refine ⟨c, badExit x hx ne (fun w hw edge ↦ internal ⟨x, w, hx, hw, edge⟩) c ?_⟩
      intro n hn
      obtain ⟨r, h₁, h₂, h₃, _⟩ := routes n hn
      exact ⟨r, h₁, h₂, h₃⟩
    obtain ⟨c, v, hv, uv, failV, edgeY⟩ := classify y turnY
    obtain ⟨d, w, hw, uw, failW, edgeZ⟩ := classify z turnZ
    have same := (shape last.source).exceptional_closing_partner_unique u v w hu hv hw uv uw
      c d failV failW
    exact ports (perfect.matching.eq_of_adj_right edgeY (same.symm ▸ edgeZ))

/-- In a simple quotient, any compliant exit from a longest path gives a
power-length return: the only possible failure would use parallel edges. -/
theorem successful_return_of_simple_quotient (matching : M.IsMatching)
    (newEdge : ∀ {x y}, M.Adj x y → ∀ i j, s(x, y) ∉ ((T i).route j).edges)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (small : ∀ i, (T i).vertices.ncard ≤ 7) (noFour : ¬ HasCycleLength G 4)
    (simple : ∀ d e : QuotientConnector T M, d.source = e.target → d.target = e.source →
      s(d.exit, d.entry) = s(e.exit, e.entry))
    {last outgoing : QuotientConnector T M} {rest : List (QuotientConnector T M)}
    (path : last.IsCompliantPath rest)
    (longest : ∀ (d : QuotientConnector T M) (ds : List (QuotientConnector T M)),
      d.IsCompliantPath ds → ds.length ≤ rest.length)
    (turn : outgoing.Follows last) : outgoing.SuccessfulReturn last rest := by
  classical
  by_contra unsuccessful
  choose shape order lengths using fun i : I ↦ (T i).exists_ordered_small_shape (small i) noFour
  obtain ⟨u, _, labelU⟩ := (shape last.source).port_has_label (T last.source)
    (order last.source) (lengths last.source) last.exitPort.1 last.exitPort.2.1 last.exitPort.2.2
  obtain ⟨same, ne, c, routes⟩ := turn
  obtain ⟨target, differentEdges, _⟩ := exceptional_of_unsuccessful_return matching newEdge
    apart small noFour shape order lengths unsuccessful path longest same ne c routes u labelU
  exact differentEdges (simple outgoing last same target)

end QuotientConnector

/-- §6.18: a finite nonempty family of disjoint thetas of order at most
seven, with a perfect matching of new edges on their ports, has a simple
cycle of power-of-two length. -/
theorem hasPowerCycle_of_port_perfect_matching [Finite I] [Nonempty I]
    {M : G.Subgraph} (perfect : IsPortPerfectMatching T M)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (small : ∀ i, (T i).vertices.ncard ≤ 7) : HasPowerCycle G := by
  by_cases four : HasCycleLength G 4
  · exact ⟨2, le_rfl, four⟩
  obtain ⟨seed⟩ := QuotientConnector.exists_connector_of_port_matching perfect small four
  obtain ⟨_, _, path, longest⟩ := QuotientConnector.exists_longest_compliant_path seed
  obtain ⟨_, _, success⟩ := QuotientConnector.exists_successful_return_of_longest_compliant_path
    perfect apart small four path longest
  exact success.hasPowerCycle apart

/-- §6.18, partial ports: if the retained matching gives a simple quotient
with an external edge and one compliant exit per actual incoming edge, the
original graph has a simple cycle of power-of-two length. -/
theorem hasPowerCycle_of_partial_port_matching [Finite I] {M : G.Subgraph}
    (matching : M.IsMatching)
    (newEdge : ∀ {x y}, M.Adj x y → ∀ i j, s(x, y) ∉ ((T i).route j).edges)
    (apart : ∀ i j, i ≠ j → Disjoint (T i).vertices (T j).vertices)
    (small : ∀ i, (T i).vertices.ncard ≤ 7)
    (simple : ∀ d e : QuotientConnector T M, d.source = e.target → d.target = e.source →
      s(d.exit, d.entry) = s(e.exit, e.entry))
    (seed : Nonempty (QuotientConnector T M))
    (extend : ∀ incoming : QuotientConnector T M,
      ∃ outgoing : QuotientConnector T M, outgoing.Follows incoming) : HasPowerCycle G := by
  by_cases four : HasCycleLength G 4
  · exact ⟨2, le_rfl, four⟩
  obtain ⟨initial⟩ := seed
  obtain ⟨last, rest, path, longest⟩ := QuotientConnector.exists_longest_compliant_path initial
  obtain ⟨outgoing, turn⟩ := extend last
  exact (QuotientConnector.successful_return_of_simple_quotient
    matching newEdge apart small four simple path longest turn).hasPowerCycle apart

end Erdos64.Theta
