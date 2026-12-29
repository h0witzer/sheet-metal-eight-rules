import EightRules.Surface

/-!
# Tools that add metal: tabs and flanges

`Addition` is one step of a tool that adds metal to a sheet of any surface: new panels of any shape, new bends along edges of any shape, and the
places of the old panels that become strips of those bends. The step gives back a sheet, so the next tool can go on from there.

A tab is an addition with no bend, and a flange is one with a bend. A hem or a contour flange is one too: a hem is a rolled panel after a seam. So
none of them needs a rule of its own.

* `Sheet.add_shaped`   if the sheet had all that the rules need for its solid, it still has
* `Sheet.add_changes_only`   the old metal does not move, except the strips
* `Sheet.add_solid`   the solid after the step is the solid before it, without the strips as they were drawn, with the new metal
* `tab_adds_only_its_metal`   for a tab, only its own metal is new
* `Sheet.Made.shaped`   any number of them, in any order

An addition here makes no rip. A corner where two flanges meet has one, and it changes both of them. Its solid is in `Sheet.Rolled.shaped`.
-/

open Set

namespace EightRules

structure Sheet.Addition (d : Sheet) where
  /-- The places of the new metal. -/
  New : Type
  Bend : Type
  turn : Bend → ℝ
  radius : Bend → ℝ
  round : Bend → Set Fiber
  drawn : New → Fiber
  /-- The new bend whose strip this place is on, if any. -/
  strip : New → Option Bend
  taken : d.Spot → Option Bend
  /-- Only panels are taken, and only where there is no rip and no other bend. -/
  taken_panel : ∀ {s b}, taken s = some b → d.role s = .panel
  taken_free : ∀ {s b}, taken s = some b → (∀ l c x, ¬ d.beside s l c x) ∧ ∀ r c, ¬ d.onward s r c
  /-- Each place that a new round takes has one nearest point on it. `nearest_on_rolled` gives this along an edge of any shape. -/
  fits : ∀ {p b}, ((∃ n, strip n = some b ∧ p = drawn n) ∨ ∃ s, taken s = some b ∧ p = d.drawn s) →
    ∃! f, f ∈ round b ∧ ∀ h ∈ round b, dist p.foot f.foot ≤ dist p.foot h.foot
  linked : d.Spot ⊕ New → d.Spot ⊕ New → Prop
  linked_old : ∀ s t, linked (.inl s) (.inl t) ↔ d.linked s t
  /-- What a flat of the new sheet is: any answer. -/
  flat : Laid (d.Bend ⊕ Bend) (d.Spot ⊕ New)

namespace Sheet
variable {d : Sheet}

/-- What a place of the old sheet is after the step. -/
def Addition.role (t : d.Addition) (s : d.Spot) : Role (d.Bend ⊕ t.Bend) d.Vertex :=
  match t.taken s with
  | some b => .strip (.inr b)
  | none => match d.role s with
    | .panel => .panel
    | .strip b => .strip (.inl b)
    | .past v => .past v

/-- **The step.** -/
def add (d : Sheet) (t : d.Addition) : Sheet where
  T := d.T
  gap := d.gap
  limit := d.limit
  Spot := d.Spot ⊕ t.New
  drawn := Sum.elim d.drawn t.drawn
  linked := t.linked
  Bend := d.Bend ⊕ t.Bend
  turn := Sum.elim d.turn t.turn
  radius := Sum.elim d.radius t.radius
  round := Sum.elim d.round t.round
  Vertex := d.Vertex
  bendAt v := .inl (d.bendAt v)
  follows := d.follows
  role
    | .inl s => t.role s
    | .inr n => match t.strip n with
      | some b => .strip (.inr b)
      | none => .panel
  Rip := d.Rip
  Line := d.Line
  rip := d.rip
  runs := d.runs
  lapEnd := d.lapEnd
  beside
    | .inl s => d.beside s
    | .inr _ => fun _ _ _ => False
  onward
    | .inl s => d.onward s
    | .inr _ => fun _ _ => False
  tools := d.tools
  lies := t.flat.lies
  stretch := t.flat.stretch
  most := t.flat.most

variable (t : d.Addition)

/-- The fibers of the old sheet, from those of the new one: a place that was taken goes back to where it was drawn. -/
def Addition.before (f : (d.add t).Spot → Fiber) (s : d.Spot) : Fiber := if t.taken s = none then f (Sum.inl s) else d.drawn s

variable {t}

theorem before_kept {f : (d.add t).Spot → Fiber} {s : d.Spot} (h : t.taken s = none) : t.before f s = f (Sum.inl s) := ite_eq_left h

theorem role_new {s : d.Spot} {b : t.Bend} : (d.add t).role (Sum.inl s) = .strip (.inr b) ↔ t.taken s = some b := by
  show t.role s = (.strip (.inr b) : Role (d.Bend ⊕ t.Bend) d.Vertex) ↔ _
  unfold Addition.role
  cases t.taken s with
  | some b' => simp
  | none => cases d.role s <;> simp

theorem role_strip {s : d.Spot} {b : d.Bend} : (d.add t).role (Sum.inl s) = .strip (.inl b) ↔ t.taken s = none ∧ d.role s = .strip b := by
  show t.role s = (.strip (.inl b) : Role (d.Bend ⊕ t.Bend) d.Vertex) ↔ _
  unfold Addition.role
  cases t.taken s with
  | some b' => simp
  | none => cases d.role s <;> simp

theorem role_past {s : d.Spot} {v : d.Vertex} : (d.add t).role (Sum.inl s) = .past v ↔ t.taken s = none ∧ d.role s = .past v := by
  show t.role s = (.past v : Role (d.Bend ⊕ t.Bend) d.Vertex) ↔ _
  unfold Addition.role
  cases t.taken s with
  | some b' => simp
  | none => cases d.role s <;> simp

theorem role_added {n : t.New} {r : Role (d.Bend ⊕ t.Bend) d.Vertex} (h : (d.add t).role (Sum.inr n) = r) :
    (∃ b, t.strip n = some b ∧ r = .strip (.inr b)) ∨ r = .panel := by
  have k : (match t.strip n with | some b => .strip (.inr b) | none => .panel : Role (d.Bend ⊕ t.Bend) d.Vertex) = r := h
  cases q : t.strip n with
  | some b => rw [q] at k; exact .inl ⟨b, rfl, k.symm⟩
  | none => rw [q] at k; exact .inr k.symm

theorem kept_role {s : d.Spot} (h : t.taken s = none) : (d.add t).role (.inl s) = match d.role s with
    | .panel => .panel
    | .strip b => .strip (.inl b)
    | .past v => .past v := by
  show t.role s = _
  unfold Addition.role; rw [h]
  cases d.role s <;> rfl

theorem beside_kept {s : d.Spot} {l c x} (h : d.beside s l c x) : t.taken s = none := by
  cases e : t.taken s with
  | none => rfl
  | some b => exact absurd h ((t.taken_free e).1 l c x)

theorem onward_kept {s : d.Spot} {r c} (h : d.onward s r c) : t.taken s = none := by
  cases e : t.taken s with
  | none => rfl
  | some b => exact absurd h ((t.taken_free e).2 r c)

theorem before_two {b : Answer (d.add t)} (h : b.Rule2) (s : d.Spot) :
    (d.role s = .panel → t.before b.form s = d.drawn s) ∧ ∀ e, d.role s = .strip e → d.Goes s e (t.before b.form s) := by
  by_cases k : t.taken s = none
  · rw [before_kept k]
    have r := kept_role (t := t) k
    constructor
    · intro p; rw [p] at r; exact (h (.inl s)).1 r
    · intro e p; rw [p] at r; exact (h (.inl s)).2 (.inl e) r
  · obtain ⟨e, k'⟩ := Option.ne_none_iff_exists'.1 k
    have p := t.taken_panel k'
    refine ⟨fun _ => ite_eq_right k, fun e' q => ?_⟩
    rw [p] at q; exact nomatch q

theorem before_four {b : Answer (d.add t)} (h : b.Rule4) (s : d.Spot) (v : d.Vertex) (p : d.role s = .past v) :
    (d.follows v → d.Goes s (d.bendAt v) (t.before b.form s)) ∧ (¬ d.follows v → t.before b.form s = d.drawn s) := by
  have k : t.taken s = none := by
    cases e : t.taken s with
    | none => rfl
    | some b => have := t.taken_panel e; rw [p] at this; exact nomatch this
  rw [before_kept k]
  have r := kept_role (t := t) k
  rw [p] at r
  exact h (.inl s) v r

theorem same_levels (f : (d.add t).Spot → Fiber) (l : d.Line) : (d.add t).levels f l = d.levels (t.before f) l := by
  ext e
  constructor
  · rintro ⟨s | s, c, x, u | u, m, y, bs, bt, r, n, rfl⟩
    · refine ⟨s, c, x, u, m, y, bs, bt, r, ?_, rfl⟩
      have e1 := before_kept (f := f) (beside_kept (t := t) (s := s) bs)
      have e2 := before_kept (f := f) (beside_kept (t := t) (s := u) bt)
      rw [e1, e2]; exact n
    · exact bt.elim
    · exact bs.elim
    · exact bs.elim
  · rintro ⟨s, c, x, u, m, y, bs, bt, r, n, rfl⟩
    have e1 := before_kept (f := f) (beside_kept (t := t) (s := s) bs)
    have e2 := before_kept (f := f) (beside_kept (t := t) (s := u) bt)
    rw [e1, e2] at n
    exact ⟨.inl s, c, x, .inl u, m, y, bs, bt, r, n, rfl⟩

theorem same_reach (f : (d.add t).Spot → Fiber) (l : d.Line) (c : Bool) : (d.add t).reach f l c = d.reach (t.before f) l c := by
  ext e
  constructor
  · rintro ⟨s | s, u | u, m, y, bs, bt, r, k, n⟩
    · refine ⟨s, u, m, y, bs, bt, r, k, ?_⟩
      have e1 := before_kept (f := f) (beside_kept (t := t) (s := s) bs)
      have e2 := before_kept (f := f) (beside_kept (t := t) (s := u) bt)
      rw [e1, e2]; exact n
    · exact bt.elim
    · exact bs.elim
    · exact bs.elim
  · rintro ⟨s, u, m, y, bs, bt, r, k, n⟩
    have e1 := before_kept (f := f) (beside_kept (t := t) (s := s) bs)
    have e2 := before_kept (f := f) (beside_kept (t := t) (s := u) bt)
    rw [e1, e2] at n
    exact ⟨.inl s, .inl u, m, y, bs, bt, r, k, n⟩

/-- The new places, and the old ones that were taken, go to one place on their round. -/
theorem taken_goes {s : (d.add t).Spot} {e : t.Bend} (h : (d.add t).role s = .strip (.inr e)) : ∃! f, (d.add t).Goes s (.inr e) f := by
  rcases s with s | n
  · exact t.fits (.inr ⟨s, role_new.1 h, rfl⟩)
  · rcases role_added h with ⟨b, k, q⟩ | q
    · injection q with q; injection q with q
      exact t.fits (.inl ⟨n, q ▸ k, rfl⟩)
    · exact nomatch q

theorem old_goes {s : (d.add t).Spot} {e : d.Bend} (h : (d.add t).Takes (.inl e) s) : ∃ s' : d.Spot, s = Sum.inl s' ∧ d.Takes e s' := by
  rcases s with s | n
  · refine ⟨s, rfl, ?_⟩
    rcases h with h | ⟨v, h, w⟩
    · exact .inl (role_strip.1 h).2
    · exact .inr ⟨v, (role_past.1 h).2, Sum.inl.inj w⟩
  · rcases h with h | ⟨v, h, _⟩ <;> rcases role_added h with ⟨b, _, q⟩ | q
    · injection q with q; exact nomatch q
    · exact nomatch q
    · exact nomatch q
    · exact nomatch q

/-- **If a sheet has all that the rules need for its solid, it still has after the step.** -/
theorem add_shaped (ok : d.Shaped) : (d.add t).Shaped where
  one_nearest := by
    intro s b f h k hf hh
    rcases b with b | b
    · obtain ⟨s', rfl, k'⟩ := old_goes k
      exact ok.one_nearest k' hf hh
    · rcases k with k | ⟨v, _, w⟩
      · exact (taken_goes k).unique hf hh
      · exact nomatch w
  some_nearest := by
    intro s
    constructor
    · rintro (b | b) h
      · rcases s with s | n
        · exact (ok.some_nearest s).1 b (role_strip.1 h).2
        · rcases role_added h with ⟨e, _, q⟩ | q
          · injection q with q; exact nomatch q
          · exact nomatch q
      · exact (taken_goes h).exists
    · intro v h m
      rcases s with s | n
      · exact (ok.some_nearest s).2 v (role_past.1 h).2 m
      · rcases role_added h with ⟨e, _, q⟩ | q <;> exact nomatch q
  rips := by
    intro b h2 h4 l
    let a : Answer d := ⟨t.before b.form, fun _ _ => 0, ∅, ∅, False, fun _ => 0, fun _ => none⟩
    have r := ok.rips a (before_two h2) (before_four h4) l
    change match d.runs (d.rip l) with
      | none => ((d.add t).levels b.form l).Nonempty ∧ BddAbove ((d.add t).levels b.form l)
      | some c => ((d.add t).reach b.form l c).Nonempty ∧ BddAbove ((d.add t).reach b.form l c)
    cases q : d.runs (d.rip l) with
    | none => simp only [q] at r ⊢; have e := same_levels (t := t) b.form l; rw [e]; exact r
    | some c => simp only [q] at r ⊢; have e := same_reach (t := t) b.form l c; rw [e]; exact r

section
variable (ok : d.Shaped) {a : Answer d} {b : Answer (d.add t)} (ha : ∀ i, a.Rule i) (hb : ∀ i, b.Rule i)
include ok ha hb

theorem form_before : a.form = t.before b.form :=
  Answer.same_form (b := ⟨t.before b.form, fun _ _ => 0, ∅, ∅, False, fun _ => 0, fun _ => none⟩) ok (ha 1) (ha 3) (before_two (hb 1)) (before_four (hb 3))

theorem stop_before : a.stop = b.stop := by
  refine Answer.same_stop (b := ⟨t.before b.form, b.stop, ∅, ∅, False, fun _ => 0, fun _ => none⟩) (form_before ok ha hb) (ha 2) ?_
  intro l
  have r : match d.runs (d.rip l) with
    | none => b.stop l true = b.stop l false ∧ IsLUB ((d.add t).levels b.form l) (b.stop l true)
    | some c => b.stop l c = d.lapEnd l ∧ IsLUB ((d.add t).reach b.form l c) (b.stop l (!c)) := hb 2 l
  cases q : d.runs (d.rip l) with
  | none => simp only [q] at r ⊢; have e := same_levels (t := t) b.form l; rw [e] at r; exact r
  | some c => simp only [q] at r ⊢; have e := same_reach (t := t) b.form l c; rw [e] at r; exact r

theorem stopped_before (s : d.Spot) : (Sum.inl s : (d.add t).Spot) ∈ b.stopped ↔ s ∈ a.stopped := by
  have f := form_before ok ha hb
  have e := stop_before ok ha hb
  constructor
  · rintro (⟨l, c, x, bs, k⟩ | ⟨r, c, u | u, l, y, o, bt, m, k, n⟩)
    · exact .inl ⟨l, c, x, bs, by rw [e]; exact k⟩
    · refine .inr ⟨r, c, u, l, y, o, bt, m, by rw [e]; exact k, ?_⟩
      have e1 := before_kept (f := b.form) (onward_kept (t := t) (s := s) o)
      have e2 := before_kept (f := b.form) (beside_kept (t := t) (s := u) bt)
      rw [f, e1, e2]; exact n
    · exact bt.elim
  · rintro (⟨l, c, x, bs, k⟩ | ⟨r, c, u, l, y, o, bt, m, k, n⟩)
    · exact .inl ⟨l, c, x, bs, by rw [← e]; exact k⟩
    · have e1 := before_kept (f := b.form) (onward_kept (t := t) (s := s) o)
      have e2 := before_kept (f := b.form) (beside_kept (t := t) (s := u) bt)
      rw [f, e1, e2] at n
      exact .inr ⟨r, c, .inl u, l, y, o, bt, m, by rw [← e]; exact k, n⟩

/-- **The old metal does not move.** Every place that was not taken has the same fiber as before, and it is there if it was there before. -/
theorem add_changes_only {s : d.Spot} (k : t.taken s = none) : b.form (Sum.inl s) = a.form s ∧ ((Sum.inl s : (d.add t).Spot) ∈ b.left ↔ s ∈ a.left) := by
  have f : a.form s = b.form (Sum.inl s) := by rw [form_before ok ha hb, before_kept k]
  refine ⟨f.symm, ?_⟩
  have st := stopped_before ok ha hb s
  have ca : a.cut = _ := ha 4
  have cb : b.cut = _ := hb 4
  have cut : (Sum.inl s : (d.add t).Spot) ∈ b.cut ↔ s ∈ a.cut := by
    rw [ca, cb]
    exact and_congr (not_congr st) (by rw [f]; exact Iff.rfl)
  exact and_congr (not_congr st) (not_congr cut)

/-- The metal that the step adds: the new panels, and the new rounds. -/
def newMetal (b : Answer (d.add t)) : Set Space :=
  ⋃ s ∈ {s | s ∈ b.left ∧ ∀ s' : d.Spot, s = Sum.inl s' → t.taken s' ≠ none}, (b.form s).metal d.T

/-- The strips of the old panels as they were drawn. -/
def oldStrips (t : d.Addition) (a : Answer d) : Set Space := ⋃ s ∈ {s | s ∈ a.left ∧ t.taken s ≠ none}, (a.form s).metal d.T

/-- **The solid after the step is the solid before it, without the strips as they were drawn, with the new metal.** Nothing else changes. -/
theorem add_solid : b.solid ∪ closure (oldStrips t a) = a.solid ∪ closure (newMetal b) := by
  have a1 : a.solid = _ := ha 0
  have b1 : b.solid = _ := hb 0
  rw [a1, b1, ← closure_union, ← closure_union]
  congr 1
  ext P
  simp only [oldStrips, newMetal, mem_union, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro (⟨s, l, hP⟩ | ⟨s, ⟨l, _⟩, hP⟩)
    · by_cases k : ∃ s' : d.Spot, s = Sum.inl s' ∧ t.taken s' = none
      · obtain ⟨s', rfl, k⟩ := k
        obtain ⟨f, m⟩ := add_changes_only ok ha hb k
        exact .inl ⟨s', m.1 l, f ▸ hP⟩
      · exact .inr ⟨s, ⟨l, fun s' e q => k ⟨s', e, q⟩⟩, hP⟩
    · exact .inl ⟨s, l, hP⟩
  · rintro (⟨s, l, hP⟩ | ⟨s, ⟨l, _⟩, hP⟩)
    · by_cases k : t.taken s = none
      · obtain ⟨f, m⟩ := add_changes_only ok ha hb k
        exact .inl ⟨Sum.inl s, m.2 l, by rw [f]; exact hP⟩
      · exact .inr ⟨s, ⟨l, k⟩, hP⟩
    · exact .inl ⟨s, l, hP⟩

/-- **A tab adds only its own metal:** a step with no bend. -/
theorem tab_adds_only_its_metal [IsEmpty t.Bend] : b.solid = a.solid ∪ closure (newMetal b) := by
  have e : oldStrips t a = ∅ := by
    unfold oldStrips
    simp only [iUnion_eq_empty]
    rintro s ⟨_, k⟩
    obtain ⟨e, _⟩ := Option.ne_none_iff_exists'.1 k
    exact isEmptyElim e
  have := add_solid ok ha hb
  rwa [e, closure_empty, union_empty] at this

end

/-- A sheet that such steps make from another one, any number of them and in any order. -/
inductive Made (d : Sheet) : Sheet → Prop
  | start : Made d d
  | step {d'} (t : d'.Addition) : Made d d' → Made d (d'.add t)

/-- **Any number of tabs and flanges, in any order, on panels of any shape:** the sheet still has all that the rules need, so with
`Answer.one_solid` it has one solid. -/
theorem Made.shaped {d d' : Sheet} (ok : d.Shaped) (m : Made d d') : d'.Shaped := by
  induction m with
  | start => exact ok
  | step t _ ih => exact add_shaped ih

end Sheet

/-- What `Addition.fits` asks, for a bend along an edge of any shape: the ball does not cut into the strip there, and one place of its center is
nearest. -/
theorem fits_rolled {I : Type*} {axis : I → Space} {across : I → Set Space} {r side ρ : ℝ} (hr : 0 < r) (fits : r ≤ ρ) {i : I} {v p : Space}
    (hv : ‖v‖ = 1) (vi : v ∈ across i) (hp : p = axis i + ρ • v) (one : ∀ j, axis j ≠ axis i → ρ < dist p (axis j)) :
    ∃! f, f ∈ rolled axis across r side ∧ ∀ h ∈ rolled axis across r side, dist p f.foot ≤ dist p h.foot :=
  ⟨_, (nearest_on_rolled hr fits hv vi hp one).2 rfl, fun _ h => (nearest_on_rolled hr fits hv vi hp one).1 h⟩

/-- From one panel of any shape. -/
theorem any_number {S : Type} {drawn : S → Fiber} {linked : S → S → Prop} {T gap limit : ℝ} {tools : List (Set Space)} {flat : Laid Empty S}
    {d : Sheet} (m : Sheet.Made (one S drawn linked T gap limit tools flat) d) :
    (∃ a : Answer d, ∀ i, a.Rule i) ∧
    ∀ a b : Answer d, (∀ i, a.Rule i) → (∀ i, b.Rule i) → a.solid = b.solid ∧ (a.refused ↔ b.refused) :=
  Answer.one_solid (m.shaped one_surface)

end EightRules
