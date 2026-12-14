import Erdos64.GraphRouting

namespace Erdos64.HighEvenGirth
open Relation SimpleGraph

private def Steps {D : Type*} (R : D → D → Prop) : ℕ → D → D → Prop
  | 0, a, b => a=b
  | n+1, a, b => ∃ c, R a c ∧ Steps R n c b

private theorem steps_last {D : Type*} {R : D → D → Prop} {n : ℕ} {a b : D} :
    Steps R (n+1) a b ↔ ∃ c, Steps R n a c ∧ R c b := by
  induction n generalizing a b with
  | zero => simp [Steps]
  | succ n ih =>
    constructor
    · rintro ⟨x,hax,hxb⟩
      obtain ⟨y,hxy,hyb⟩ := ih.mp hxb
      exact ⟨y,⟨x,hax,hxy⟩,hyb⟩
    · rintro ⟨x,⟨y,hay,hyx⟩,hxb⟩
      exact ⟨y,hay,ih.mpr ⟨x,hyx,hxb⟩⟩

private theorem steps_of_reaches {D : Type*} {R : D → D → Prop} {a b : D}
    (h : ReflTransGen R a b) : ∃ n, Steps R n a b := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail _ hs ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,steps_last.2 ⟨_,hn,hs⟩⟩

/-- A reversible, nonfolding directed chain cannot reach its own reverse.
Peeling the first and last steps reduces the length by two. -/
private theorem no_reverse_reachable {D : Type*} {R : D → D → Prop}
    (rev : D → D) (inv : Function.Involutive rev) (hfixed : ∀ d, d ≠ rev d)
    (hfold : ∀ d, ¬ R d (rev d)) (det : Relator.RightUnique R)
    (back : ∀ {d e}, R d e → R (rev e) (rev d)) (a : D) :
    ¬ ReflTransGen R a (rev a) := by
  intro h
  obtain ⟨n,hn⟩ := steps_of_reaches h
  clear h
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    cases n with
    | zero => exact hfixed a hn
    | succ n =>
      obtain ⟨x,hax,hx⟩ := hn
      cases n with
      | zero =>
        have he : x = rev a := hx
        exact hfold a (he ▸ hax)
      | succ n =>
        obtain ⟨y,hxy,hya⟩ := steps_last.mp hx
        have hry := back hya
        rw [inv] at hry
        have he := det hax hry
        have hey : y = rev x := by rw [he,inv]
        exact ih n (by omega) x (hey ▸ hxy)

private theorem reaches_reverse {D : Type*} {R : D → D → Prop} (rev : D → D)
    (back : ∀ {d e}, R d e → R (rev e) (rev d)) {a b : D}
    (hab : ReflTransGen R a b) : ReflTransGen R (rev b) (rev a) := by
  induction hab with
  | refl => exact .refl
  | tail _ hs ih => exact ih.head (back hs)

private theorem comparable_in_strand {D : Type*} {R : D → D → Prop} (rev : D → D)
    (inv : Function.Involutive rev) (det : Relator.RightUnique R)
    (back : ∀ {d e}, R d e → R (rev e) (rev d)) {a b : D} (he : EqvGen R a b) :
    ReflTransGen R a b ∨ ReflTransGen R b a := by
  induction he with
  | rel _ _ h => exact Or.inl (.single h)
  | refl => exact Or.inl .refl
  | symm _ _ _ ih => exact ih.symm
  | trans a b c _ _ hab hbc =>
    rcases hab with hab|hba <;> rcases hbc with hbc|hcb
    · exact Or.inl (hab.trans hbc)
    · rcases (reaches_reverse rev back hab).total_of_right_unique det
          (reaches_reverse rev back hcb) with h | h
      · exact Or.inr (by simpa only [inv a,inv c] using reaches_reverse rev back h)
      · exact Or.inl (by simpa only [inv a,inv c] using reaches_reverse rev back h)
    · exact hba.total_of_right_unique det hbc
    · exact Or.inr (hcb.trans hba)

section Strands

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private abbrev RealDart (G : SimpleGraph V) := (realEdgeGraph G).Dart

/-- Move along a real edge and then through the other low port of its petal.
Only petals carry such a transition. -/
private def Next (d e : RealDart G) : Prop :=
  d.snd ≠ e.fst ∧ ∃ s : Finset V, triangleBlock G d.snd = .inl s ∧
    triangleBlock G e.fst = .inl s ∧ ∃ v ∈ s, G.degree v ≠ 3

private theorem next_back {d e : RealDart G} (h : Next d e) : Next e.symm d.symm := by
  obtain ⟨hne,s,hd,he,hv⟩ := h
  exact ⟨hne.symm,s,he,hd,hv⟩

private theorem next_deterministic (hf : ¬ HasCycleLength G 4) : Relator.RightUnique (@Next V _ _ G _) := by
  rintro d e f ⟨hne,s,hds,hes,v,hvs,hv⟩ ⟨hnf,t,hdt,hft,_⟩
  obtain rfl := Sum.inl.inj (hds.symm.trans hdt)
  obtain ⟨hdd,hs,hds'⟩ := (triangleBlock_eq_inl_iff hf).1 hds
  obtain ⟨hed,_,hes'⟩ := (triangleBlock_eq_inl_iff hf).1 hes
  obtain ⟨hfd,_,hfs'⟩ := (triangleBlock_eq_inl_iff hf).1 hft
  have hvd : d.snd ≠ v := fun he => hv (he ▸ hdd)
  have hev : e.fst ≠ v := fun he => hv (he ▸ hed)
  have hfv : f.fst ≠ v := fun he => hv (he ▸ hfd)
  let other := (s.erase v).erase d.snd
  have hc : other.card = 1 := by
    rw [show other = _ by rfl, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvd,hds'⟩),
      Finset.card_erase_of_mem hvs, hs.card_eq]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc
  have hem : e.fst ∈ other := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_erase.mpr ⟨hev,hes'⟩⟩
  have hfm : f.fst ∈ other := Finset.mem_erase.mpr ⟨hnf.symm, Finset.mem_erase.mpr ⟨hfv,hfs'⟩⟩
  have heq : e.fst = f.fst := (Finset.mem_singleton.mp (hz ▸ hem)).trans
    (Finset.mem_singleton.mp (hz ▸ hfm)).symm
  apply Dart.ext e f (Prod.ext heq ?_)
  apply (low_corner_unique_real_neighbor hf hed hs hes').unique e.adj
  exact heq ▸ f.adj

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem dart_ne_reverse (d : RealDart G) : d ≠ d.symm :=
  fun h => d.fst_ne_snd (congrArg (fun e : RealDart G => e.fst) h)

private theorem no_reversed_strand (hf : ¬ HasCycleLength G 4) (d : RealDart G) :
    ¬ EqvGen Next d d.symm := by
  intro h
  have inv : Function.Involutive (Dart.symm : RealDart G → _) := fun _ => rfl
  have noswap (e : RealDart G) : ¬ Next e e.symm := fun he => he.1 rfl
  have no := no_reverse_reachable Dart.symm inv dart_ne_reverse noswap
    (next_deterministic hf) (fun h => next_back h)
  rcases comparable_in_strand Dart.symm inv (next_deterministic hf) (fun h => next_back h) h with h|h
  · exact no d h
  · exact no d.symm h

private def AnchorOrigin (d : RealDart G) : Prop := ∃ u, triangleBlock G d.fst = .inr u

private def FromAnchor (d : RealDart G) : Prop :=
  ∃ e, AnchorOrigin e ∧ EqvGen Next e d

private theorem fromAnchor_congr {d e : RealDart G} (h : EqvGen Next d e) :
    FromAnchor d ↔ FromAnchor e :=
  ⟨fun ⟨f,hf,hfd⟩ => ⟨f,hf,.trans _ _ _ hfd h⟩,
    fun ⟨f,hf,hfe⟩ => ⟨f,hf,.trans _ _ _ hfe (.symm _ _ h)⟩⟩

private theorem anchor_no_predecessor {d : RealDart G} (h : AnchorOrigin d) :
    ∀ e, ¬ Next e d := by
  rintro e ⟨_,s,_,hs,_⟩
  obtain ⟨u,hu⟩ := h
  cases hs.symm.trans hu

private theorem reachable_source_eq {d e : RealDart G} (h : ReflTransGen Next d e)
    (hn : ∀ f, ¬ Next f e) : d = e := by
  rcases h.cases_tail with he | ⟨f,_,hf⟩
  · exact he.symm
  · exact (hn f hf).elim

private theorem triangle_not_fromAnchor (hf : ¬ HasCycleLength G 4) {d : RealDart G}
    {s : Finset V} (hs : triangleBlock G d.fst = .inl s) (hlo : ∀ v ∈ s, G.degree v = 3) :
    ¬ FromAnchor d := by
  rintro ⟨e,ha,h⟩
  have hd : ∀ f, ¬ Next f d := by
    rintro f ⟨_,t,_,ht,v,hvt,hv⟩
    obtain rfl := Sum.inl.inj (hs.symm.trans ht)
    exact hv (hlo v hvt)
  have inv : Function.Involutive (Dart.symm : RealDart G → _) := fun _ => rfl
  have eq : e = d := (comparable_in_strand Dart.symm inv (next_deterministic hf)
    (fun h => next_back h) h).elim (fun h => reachable_source_eq h hd)
    (fun h => (reachable_source_eq h (anchor_no_predecessor ha)).symm)
  subst e
  obtain ⟨u,hu⟩ := ha
  cases hs.symm.trans hu

/-- A finite class number breaks the tie between the two possible
orientations of a strand with anchors at both ends. -/
private noncomputable def strandNumber (d : RealDart G) : ℕ := by
  classical
  let Q := Quotient (EqvGen.setoid (@Next V _ _ G _))
  letI : Fintype Q := Fintype.ofFinite _
  exact (Fintype.equivFin Q (Quotient.mk _ d)).val

private theorem strandNumber_eq {d e : RealDart G} :
    strandNumber d = strandNumber e ↔ EqvGen Next d e := by
  classical
  unfold strandNumber
  rw [Fin.val_inj,Equiv.apply_eq_iff_eq,Quotient.eq]
  rfl

private noncomputable def mark (u v : Prop) (i j : ℕ) : ℕ := by
  classical
  exact if u then (if v then (if i<j then 0 else 2) else 0) else (if v then 2 else 1)

private theorem mark_sum (u v : Prop) (i j : ℕ) (hne : i ≠ j) :
    mark u v i j + mark v u j i = 2 := by
  classical
  by_cases hu : u <;> by_cases hv : v <;> by_cases hij : i < j <;>
    by_cases hji : j < i <;> simp_all [mark] <;> omega

private noncomputable def score (d : RealDart G) :=
  mark (FromAnchor d) (FromAnchor d.symm) (strandNumber d) (strandNumber d.symm)

private theorem score_reverse (hf : ¬ HasCycleLength G 4) (d : RealDart G) :
    score d + score d.symm = 2 := mark_sum _ _ _ _ (fun h => no_reversed_strand hf d (strandNumber_eq.1 h))

private theorem score_step {d e : RealDart G} (h : Next d e) : score d = score e := by
  have he : EqvGen Next d e := .rel _ _ h
  have hr : EqvGen Next d.symm e.symm := .symm _ _ (.rel _ _ (next_back h))
  unfold score
  rw [propext (fromAnchor_congr he),propext (fromAnchor_congr hr),
    strandNumber_eq.2 he,strandNumber_eq.2 hr]

private noncomputable def dartShare (d : RealDart G) : ℕ := by
  classical
  exact if AnchorOrigin d then 0 else score d

private theorem dartShare_le (d : RealDart G) : dartShare d ≤ 2 := by
  classical
  unfold dartShare score mark
  split_ifs <;> omega

private theorem anchor_from (d : RealDart G) (h : AnchorOrigin d) : FromAnchor d :=
  ⟨d,h,.refl _⟩

private theorem anchor_other_score (d : RealDart G) (h : AnchorOrigin d) :
    score d.symm = 0 ∨ score d.symm = 2 := by
  classical
  have hback : FromAnchor d.symm.symm := anchor_from d h
  unfold score mark
  split_ifs <;> omega

private theorem darts_integral (hf : ¬ HasCycleLength G 4) (d : RealDart G) :
    dartShare d + dartShare d.symm = 0 ∨ dartShare d + dartShare d.symm = 2 := by
  classical
  by_cases ha : AnchorOrigin d
  · by_cases hb : AnchorOrigin d.symm
    · simp [dartShare,ha,hb]
    · simpa [dartShare,ha,hb] using anchor_other_score d ha
  · by_cases hb : AnchorOrigin d.symm
    · simpa [dartShare,ha,hb] using anchor_other_score d.symm hb
    · exact Or.inr (by simpa [dartShare,ha,hb] using score_reverse hf d)

private noncomputable def portShare (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℕ := by
  classical
  exact if h : RealAdj G x y then dartShare (⟨(x,y),h⟩ : RealDart G) else 0

private theorem portShare_dart {x y : V} (h : RealAdj G x y) :
    portShare G x y = dartShare (⟨(x,y),h⟩ : RealDart G) := by
  classical
  simp [portShare,h]

/-- Global half-unit shares along all real strands. T-to-T and closed strands
use one half-unit at each end. With an anchor at either end, the orientation
is constant along the strand and anchor corners receive zero. -/
noncomputable def integralPortShares (hf : ¬ HasCycleLength G 4) : PortShares G where
  share := portShare G
  le_two x y h := portShare_dart h ▸ dartShare_le _
  at_anchor x y a h ha := by
    rw [portShare_dart h]
    have hh : AnchorOrigin (⟨(x,y),h⟩ : RealDart G) := ⟨a,ha⟩
    simp [dartShare,hh]
  at_triangle x y s h hs hlo := by
    classical
    let d : RealDart G := ⟨(x,y),h⟩
    have hU : ¬ FromAnchor d := triangle_not_fromAnchor hf hs hlo
    have hA : ¬ AnchorOrigin d := fun ha => hU (anchor_from d ha)
    rw [portShare_dart h]
    change 1 ≤ dartShare d
    unfold dartShare score mark
    simp only [hU,hA,if_false]
    split <;> omega
  at_petal x y z w s h₁ h₂ hne hx hz hv := by
    let d : RealDart G := ⟨(x,y),h₁⟩
    let e : RealDart G := ⟨(z,w),h₂⟩
    have hn : Next d.symm e := ⟨hne,_,hx,hz,hv⟩
    have hA : ¬ AnchorOrigin d := by rintro ⟨a,ha⟩; cases hx.symm.trans ha
    have hB : ¬ AnchorOrigin e := by rintro ⟨a,ha⟩; cases hz.symm.trans ha
    rw [portShare_dart h₁,portShare_dart h₂]
    change dartShare d + dartShare e = 2
    simpa [dartShare,hA,hB, ← score_step hn] using score_reverse hf d

theorem integralPortShares_real_sum (hf : ¬ HasCycleLength G 4) {x y : V} (h : RealAdj G x y) :
    (integralPortShares hf).share x y + (integralPortShares hf).share y x = 0 ∨
    (integralPortShares hf).share x y + (integralPortShares hf).share y x = 2 := by
  change portShare G x y + portShare G y x = 0 ∨ portShare G x y + portShare G y x = 2
  rw [portShare_dart h,portShare_dart ((realEdgeGraph G).symm h)]
  exact darts_integral hf (⟨(x,y),h⟩ : RealDart G)

noncomputable def BlockPort.weight (hf : ¬ HasCycleLength G 4) (p : BlockPort G) : ℕ :=
  1 + (p.units (integralPortShares hf) + p.flip.units (integralPortShares hf))/2

theorem BlockPort.weight_spec (hf : ¬ HasCycleLength G 4) (p : BlockPort G) :
    (p.weight hf = 1 ∨ p.weight hf = 2) ∧
      2 * p.weight hf = 2 + p.units (integralPortShares hf) + p.flip.units (integralPortShares hf) := by
  cases p with
  | real x y h =>
    have he := integralPortShares_real_sum hf h
    simp only [BlockPort.weight,BlockPort.units,BlockPort.flip]
    omega
  | anchor s v hs hv hd => simp [BlockPort.weight,BlockPort.units,BlockPort.flip]
  | petal s v hs hv hd => simp [BlockPort.weight,BlockPort.units,BlockPort.flip]

private theorem linked_sum (S : PortShares G) (a : BlockTurn G) (ts : List (BlockTurn G))
    (h : (a::ts).IsChain BlockTurn.Follows) :
    ((a::ts).map fun t => t.entry.units S).sum +
      ((a::ts).getLast (by simp)).exitPort.flip.units S = a.entry.units S +
        ((a::ts).map fun t => t.exitPort.flip.units S).sum := by
  induction ts generalizing a with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hab,hbs⟩ := List.isChain_cons_cons.1 h
    have he := ih b hbs
    change a.exitPort.flip = b.entry at hab
    simp only [List.map_cons,List.sum_cons,List.getLast_cons_cons] at he ⊢
    rw [hab]
    omega

/-- One and the same globally assigned edge weight works for every cycle
of the expanded contraction. -/
theorem every_blockTour_lifts (hf : ¬ HasCycleLength G 4)
    (hlo : ∀ ⦃x y⦄, G.Adj x y → G.degree x = 3 ∨ G.degree y = 3)
    (C : BlockTour G) (h3 : 3 ≤ (C.turns.map fun t => t.exitPort.weight hf).sum) :
    HasCycleLength G (C.turns.map fun t => t.exitPort.weight hf).sum := by
  let S := integralPortShares hf
  apply blockTour_lifts_weight hf hlo S C h3
  have balance : (C.turns.map fun t => t.entry.units S).sum =
      (C.turns.map fun t => t.exitPort.flip.units S).sum := by
    cases hts : C.turns with
    | nil => rfl
    | cons a ts =>
      have he := linked_sum S a ts (hts ▸ C.joined)
      let z := (a::ts).getLast (by simp)
      have hz : z ∈ C.turns.getLast? := by rw [hts]; exact List.getLast?_eq_some_getLast _
      have ha : a ∈ C.turns.head? := by simp [hts]
      have link : z.exitPort.flip = a.entry := C.wrap z hz a ha
      rw [show ((a::ts).getLast _).exitPort.flip = a.entry from link] at he
      omega
  have totals (ts : List (BlockTurn G)) :
      2*(ts.map fun t => t.exitPort.weight hf).sum = 2*ts.length +
        (ts.map fun t => t.exitPort.units S).sum + (ts.map fun t => t.exitPort.flip.units S).sum ∧
      (ts.map fun t => 2 + t.entry.units S + t.exitPort.units S).sum = 2*ts.length +
        (ts.map fun t => t.entry.units S).sum + (ts.map fun t => t.exitPort.units S).sum := by
    induction ts with
    | nil => simp
    | cons a ts ih =>
      have hz : 2*a.exitPort.weight hf = 2 + a.exitPort.units S + a.exitPort.flip.units S :=
        (a.exitPort.weight_spec hf).2
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have he := totals C.turns
  omega

end Strands

end Erdos64.HighEvenGirth
