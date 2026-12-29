import EightRules.Numbers

/-!
# The eight rules give one answer

`Sheet` is what a person gives: a surface, its marks and its sheet rule. The rules can ask the surface only where a point is and which
direction is square to it, so a sheet here is any shape at all. `Answer` is what an engine gives back. `Rule1` to `Rule8` are the rules of
the page, one by one.

* `one_answer`          two engines that both keep the eight rules make the same part
* `an_answer`           the rules never contradict each other: there is always an answer
* `one_solid`           the same for the solid alone: nothing about a flat is asked, so it holds for a part that has none
* `each_rule_needed`    (in `Needed.lean`) leave out any one rule, and some part has two answers
* `solid_from_six`      the solid follows from rules 1 to 6: neither the flat nor the bend curve can move it
* `gap_kept`, `just_far_enough`   what Rule 3 promises
* `old_wording_two_answers`   (in `Wording.lean`) the old wording of Rule 3 did not settle a rip whose nearest metal is not straight across
* `old_wording_straight_across`   and settled it, with the same answer, where it is
* `cuts_in_any_order`   cuts one after the other, in any order, are the cuts all at once
* `same_part`           where a part is, the order of its lists, how its shape is stored and how it is divided make no difference
-/

open Set

namespace EightRules

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A fiber: where it starts on the surface, and its direction. -/
@[ext] structure Fiber where
  foot : Space
  dir : Space

/-- The metal of a fiber: one thickness long. -/
def Fiber.metal (T : ℝ) (f : Fiber) : Set Space := segment ℝ f.foot (f.foot + T • f.dir)

/-- The same fiber, from the other face. -/
def Fiber.flip (T : ℝ) (f : Fiber) : Fiber := ⟨f.foot + T • f.dir, -f.dir⟩

/-- **Which side is stored makes no difference to a fiber's metal (4.6).** -/
theorem Fiber.flip_metal (T : ℝ) (f : Fiber) : (f.flip T).metal T = f.metal T := by
  simp [Fiber.metal, Fiber.flip, segment_symm]

/-- Some of the metal of one is nearer than `e` to some of the other. -/
def Near (T e : ℝ) (f h : Fiber) : Prop := ∃ P ∈ f.metal T, ∃ Q ∈ h.metal T, dist P Q < e

theorem Near.symm {T e : ℝ} {f h : Fiber} (n : Near T e f h) : Near T e h f := by
  obtain ⟨P, hP, Q, hQ, d⟩ := n; exact ⟨Q, hQ, P, hP, by rwa [dist_comm]⟩

/-- What a place of the surface is to its bends. -/
inductive Role (Bend Vertex : Type)
  | panel
  /-- On the strip of a bend. -/
  | strip (b : Bend)
  /-- Past the end of a bend, where its panel continues. -/
  | past (v : Vertex)

/-- What a person gives. -/
structure Sheet where
  T : ℝ
  gap : ℝ
  limit : ℝ
  /-- A place on the surface. A place on the strips of two bends counts once for each, since it goes to both rounds. -/
  Spot : Type
  drawn : Spot → Fiber
  /-- The metal goes on from one to the other. -/
  linked : Spot → Spot → Prop
  Bend : Type
  turn : Bend → ℝ
  radius : Bend → ℝ
  /-- The fibers of the round, as far around as anything needs it. -/
  round : Bend → Set Fiber
  Vertex : Type
  bendAt : Vertex → Bend
  /-- The mark. Without it, the bend stops. -/
  follows : Vertex → Prop
  role : Spot → Role Bend Vertex
  /-- One rip, or one part of a rip with its own mark, or one tear. -/
  Rip : Type
  /-- A place on a line where two middles meet. -/
  Line : Type
  rip : Line → Rip
  /-- The side that continues over the other one, if there is a lap. -/
  runs : Rip → Option Bool
  /-- Where that side ends, as a distance back. It is negative if it goes past the line. -/
  lapEnd : Line → ℝ
  /-- This place is on that side of the rip, and this is the nearest place on the line to it and how far back from there it is, along the
  middle. -/
  beside : Spot → Line → Bool → ℝ → Prop
  /-- This place is on that side, past the end of the rip. -/
  onward : Spot → Rip → Bool → Prop
  /-- The cuts, the reliefs too. -/
  tools : List (Set Space)
  /-- The ways to lay some metal in a plane, once the lengths of the bends are known. Only a panel that is curved in both directions can
  stretch; `stretch` is the total and `most` the largest. -/
  lies : (Bend → ℝ) → Set Spot → (Spot → ℂ) → Prop
  stretch : (Bend → ℝ) → Set Spot → (Spot → ℂ) → ℝ
  most : (Bend → ℝ) → Set Spot → (Spot → ℂ) → ℝ

/-- What an engine gives back. -/
structure Answer (d : Sheet) where
  form : d.Spot → Fiber
  stop : d.Line → Bool → ℝ
  cut : Set d.Spot
  solid : Set Space
  refused : Prop
  length : d.Bend → ℝ
  /-- The flat of the body that this place is in. -/
  flat : d.Spot → Option (d.Spot → ℂ)

namespace Sheet
variable (d : Sheet)

/-- This fiber of the round is the nearest to the place. -/
def Goes (s : d.Spot) (b : d.Bend) (f : Fiber) : Prop :=
  f ∈ d.round b ∧ ∀ h ∈ d.round b, dist (d.drawn s).foot f.foot ≤ dist (d.drawn s).foot h.foot

/-- The round takes this place: it is on the strip of the bend, or past an end of it. -/
def Takes (b : d.Bend) (s : d.Spot) : Prop := d.role s = .strip b ∨ ∃ v, d.role s = .past v ∧ d.bendAt v = b

/-- How far back two places are that are nearer than a gap to each other, on the two sides of one rip, one of them square to `l`. It is the
less far back of the two that counts: that one has to go. -/
def levels (form : d.Spot → Fiber) (l : d.Line) : Set ℝ :=
  {e | ∃ s c x t m y, d.beside s l c x ∧ d.beside t m (!c) y ∧ d.rip m = d.rip l ∧ Near d.T d.gap (form s) (form t) ∧ e = min x y}

/-- How far back the places at `l` are that are nearer than a gap to the panel that continues, `c`. -/
def reach (form : d.Spot → Fiber) (l : d.Line) (c : Bool) : Set ℝ :=
  {x | ∃ s t m y, d.beside s l (!c) x ∧ d.beside t m c y ∧ d.rip m = d.rip l ∧ d.lapEnd m < y ∧ Near d.T d.gap (form s) (form t)}

end Sheet

namespace Answer
variable {d : Sheet} (a : Answer d)

/-- What a rip takes away: what is less far back than the rip, and past its end only what is nearer than a gap to the other side. -/
def stopped : Set d.Spot :=
  {s | (∃ l c x, d.beside s l c x ∧ x ≤ a.stop l c) ∨
    ∃ r c t l y, d.onward s r c ∧ d.beside t l (!c) y ∧ d.rip l = r ∧ a.stop l (!c) < y ∧ Near d.T d.gap (a.form s) (a.form t)}

/-- The places that still have their metal. -/
def left : Set d.Spot := {s | s ∉ a.stopped ∧ s ∉ a.cut}

/-- Two places are in one body if the metal goes on from one to the other. -/
def Body (s t : d.Spot) : Prop := Relation.ReflTransGen (fun u v => v ∈ a.left ∧ d.linked u v) s t

/-- A flat for the body of `s`: the least stretch there is, and not over the limit. -/
def Flat (s : d.Spot) (L : d.Spot → ℂ) : Prop :=
  d.lies a.length {t | a.Body s t} L ∧
  (∀ L', d.lies a.length {t | a.Body s t} L' → d.stretch a.length {t | a.Body s t} L ≤ d.stretch a.length {t | a.Body s t} L') ∧
  d.most a.length {t | a.Body s t} L ≤ d.limit

/-! ## The rules -/

/-- **Metal.** The solid is all the fibers that are left, with their ends and sides, and nothing else. -/
def Rule1 : Prop := a.solid = closure (⋃ s ∈ a.left, (a.form s).metal d.T)

/-- **Joined edges.** Each point of a strip goes to the nearest point of the round, and a panel stays as it is. -/
def Rule2 : Prop := ∀ s, (d.role s = .panel → a.form s = d.drawn s) ∧ ∀ b, d.role s = .strip b → d.Goes s b (a.form s)

/-- **Edges that are apart.** With no lap both sides stop the same distance back, at each place the least that leaves no metal there nearer
than a gap if both panels stop that far back along the whole rip. With a lap, one side continues, and the other one stops the least that
leaves no metal nearer than a gap to it. -/
def Rule3 : Prop := ∀ l, match d.runs (d.rip l) with
  | none => a.stop l true = a.stop l false ∧ IsLUB (d.levels a.form l) (a.stop l true)
  | some c => a.stop l c = d.lapEnd l ∧ IsLUB (d.reach a.form l c) (a.stop l (!c))

/-- **The end of a bend.** The mark tells whether the metal past it stops or follows. -/
def Rule4 : Prop := ∀ s v, d.role s = .past v →
  (d.follows v → d.Goes s (d.bendAt v) (a.form s)) ∧ (¬ d.follows v → a.form s = d.drawn s)

/-- **Cuts.** Each fiber that a tool goes into is gone, the full fiber. A cut uses the metal as it is built. -/
def Rule5 : Prop := a.cut = {s | s ∉ a.stopped ∧ ∃ u ∈ d.tools, (u ∩ (a.form s).metal d.T).Nonempty}

/-- **Refusals.** Only if no metal is left, or if metal touches metal that it is not connected to there. -/
def Rule6 : Prop := a.refused ↔ a.left = ∅ ∨ ∃ s ∈ a.left, ∃ t ∈ a.left, ¬ d.linked s t ∧ Near d.T 0.01 (a.form s) (a.form t)

/-- **The flat.** The least stretch, or none if that is over the limit. -/
def Rule7 : Prop := ∀ s ∈ a.left, match a.flat s with
  | some L => a.Flat s L
  | none => ¬ ∃ L, a.Flat s L

/-- **The length of a bend.** -/
def Rule8 : Prop := ∀ b, a.length b = bendLength (d.turn b) (d.radius b) d.T

def Rule : Fin 8 → Prop := ![a.Rule1, a.Rule2, a.Rule3, a.Rule4, a.Rule5, a.Rule6, a.Rule7, a.Rule8]

/-- The same shape on every body: turned and moved in the plane, and never mirrored. -/
def SameFlat (s : d.Spot) : Option (d.Spot → ℂ) → Option (d.Spot → ℂ) → Prop
  | none, none => True
  | some L, some L' => ∃ p q : ℂ, ‖p‖ = 1 ∧ ∀ t, a.Body s t → L' t = p * L t + q
  | _, _ => False

/-- The same part: the same solid, the same refusal, and the same flat for each body. -/
def Same (b : Answer d) : Prop :=
  a.solid = b.solid ∧ (a.refused ↔ b.refused) ∧ ∀ s ∈ a.left, a.SameFlat s (a.flat s) (b.flat s)

end Answer

/-- What the geometry has to give the rules for the solid. Nothing in it is about a flat. `Surface.lean` proves it for panels of any shape. -/
structure Sheet.Shaped (d : Sheet) : Prop where
  /-- A place that a round takes has one nearest point on it. -/
  one_nearest : ∀ {s b f h}, d.Takes b s → d.Goes s b f → d.Goes s b h → f = h
  some_nearest : ∀ s, (∀ b, d.role s = .strip b → ∃ f, d.Goes s b f) ∧
    ∀ v, d.role s = .past v → d.follows v → ∃ f, d.Goes s (d.bendAt v) f
  /-- The two sides of a rip come together at its line, and they are not endless. -/
  rips : ∀ a : Answer d, a.Rule2 → a.Rule4 → ∀ l, match d.runs (d.rip l) with
    | none => (d.levels a.form l).Nonempty ∧ BddAbove (d.levels a.form l)
    | some c => (d.reach a.form l c).Nonempty ∧ BddAbove (d.reach a.form l c)

/-- And what it has to give them for the flat as well. -/
structure Sheet.Sound (d : Sheet) : Prop extends Sheet.Shaped d where
  /-- The least stretch has one shape. `Patches.one_flat`: for all metal that does not stretch. It is an assumption for metal that does. -/
  one_flat : ∀ a : Answer d, (∀ i, a.Rule i) → ∀ s L L', a.Flat s L → a.Flat s L' → ∃ p q : ℂ, ‖p‖ = 1 ∧ ∀ t, a.Body s t → L' t = p * L t + q

namespace Answer
variable {d : Sheet}

/-! ## One answer -/

theorem same_form (ok : d.Shaped) {a b : Answer d} (a2 : a.Rule2) (a4 : a.Rule4) (b2 : b.Rule2) (b4 : b.Rule4) : a.form = b.form := by
  funext s
  cases r : d.role s with
  | panel => rw [(a2 s).1 r, (b2 s).1 r]
  | strip e => exact ok.one_nearest (.inl r) ((a2 s).2 e r) ((b2 s).2 e r)
  | past v =>
    by_cases m : d.follows v
    · exact ok.one_nearest (.inr ⟨v, r, rfl⟩) ((a4 s v r).1 m) ((b4 s v r).1 m)
    · rw [(a4 s v r).2 m, (b4 s v r).2 m]

theorem same_stop {a b : Answer d} (f : a.form = b.form) (a3 : a.Rule3) (b3 : b.Rule3) : a.stop = b.stop := by
  funext l c
  have x := a3 l
  have y := b3 l
  cases r : d.runs (d.rip l) with
  | none =>
    simp only [r] at x y
    rw [f] at x
    have e := x.2.unique y.2
    cases c
    · rw [← x.1, ← y.1, e]
    · exact e
  | some k =>
    simp only [r] at x y
    rw [f] at x
    have e := x.2.unique y.2
    by_cases h : c = k
    · rw [h, x.1, y.1]
    · have : c = !k := by cases c <;> cases k <;> simp_all
      rw [this, e]

theorem same_stopped {a b : Answer d} (f : a.form = b.form) (s : a.stop = b.stop) : a.stopped = b.stopped := by
  unfold stopped; rw [f, s]

theorem same_cut {a b : Answer d} (f : a.form = b.form) (s : a.stop = b.stop) (a5 : a.Rule5) (b5 : b.Rule5) : a.cut = b.cut := by
  rw [a5, b5, same_stopped f s, f]

theorem same_left {a b : Answer d} (f : a.form = b.form) (s : a.stop = b.stop) (c : a.cut = b.cut) : a.left = b.left := by
  unfold left; rw [same_stopped f s, c]

/-- **The solid and the refusal follow from rules 1 to 6 alone.** Two engines that keep those make the same solid, whatever their flats
and their bend curves are (4.7, 5.1, 7.2). -/
theorem solid_from_six (ok : d.Shaped) {a b : Answer d}
    (ha : a.Rule1 ∧ a.Rule2 ∧ a.Rule3 ∧ a.Rule4 ∧ a.Rule5 ∧ a.Rule6)
    (hb : b.Rule1 ∧ b.Rule2 ∧ b.Rule3 ∧ b.Rule4 ∧ b.Rule5 ∧ b.Rule6) :
    a.solid = b.solid ∧ (a.refused ↔ b.refused) ∧ a.left = b.left := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  have f := same_form ok a2 a4 b2 b4
  have s := same_stop f a3 b3
  have l := same_left f s (same_cut f s a5 b5)
  refine ⟨?_, ?_, l⟩
  · rw [a1, b1, l, f]
  · unfold Rule6 at a6 b6
    rw [a6, b6, l, f]

theorem all {a : Answer d} (h : ∀ i, a.Rule i) :
    a.Rule1 ∧ a.Rule2 ∧ a.Rule3 ∧ a.Rule4 ∧ a.Rule5 ∧ a.Rule6 ∧ a.Rule7 ∧ a.Rule8 :=
  ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩

/-- **One answer.** Two engines that both keep the eight rules make the same part. -/
theorem one_answer (ok : d.Sound) {a b : Answer d} (ha : ∀ i, a.Rule i) (hb : ∀ i, b.Rule i) : a.Same b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := all ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := all hb
  obtain ⟨so, re, l⟩ := solid_from_six ok.toShaped ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩
  refine ⟨so, re, fun s hs => ?_⟩
  have len : a.length = b.length := funext fun e => by rw [a8, b8]
  have body : a.Body = b.Body := by unfold Body; rw [l]
  have fl : a.Flat s = b.Flat s := by unfold Flat; rw [len, body]
  have x := a7 s hs
  have y := b7 s (l ▸ hs)
  cases ea : a.flat s with
  | none =>
    cases eb : b.flat s with
    | none => trivial
    | some L => simp only [ea] at x; simp only [eb] at y; exact absurd ⟨L, fl ▸ y⟩ x
  | some L =>
    cases eb : b.flat s with
    | none => simp only [ea] at x; simp only [eb] at y; exact absurd ⟨L, fl ▸ x⟩ y
    | some L' => simp only [ea] at x; simp only [eb] at y; exact ok.one_flat a ha s L L' x (fl ▸ y)

/-! ## An answer -/

open Classical in
/-- The rest of an answer, from where the fibers are, where the rips stop, what is cut and how long the bends are. -/
noncomputable def finish (d : Sheet) (form : d.Spot → Fiber) (stop : d.Line → Bool → ℝ) (cut : Set d.Spot) (length : d.Bend → ℝ) :
    Answer d :=
  let a : Answer d := ⟨form, stop, cut, ∅, False, length, fun _ => none⟩
  { a with
    solid := closure (⋃ s ∈ a.left, (form s).metal d.T)
    refused := a.left = ∅ ∨ ∃ s ∈ a.left, ∃ t ∈ a.left, ¬ d.linked s t ∧ Near d.T 0.01 (form s) (form t)
    flat := fun s => if h : ∃ L, a.Flat s L then some h.choose else none }

variable {form : d.Spot → Fiber} {stop : d.Line → Bool → ℝ} {cut : Set d.Spot} {length : d.Bend → ℝ}

theorem finish1 : (finish d form stop cut length).Rule1 := rfl
theorem finish6 : (finish d form stop cut length).Rule6 := Iff.rfl
theorem finish7 : (finish d form stop cut length).Rule7 := by
  intro s _
  by_cases h : ∃ L, (⟨form, stop, cut, ∅, False, length, fun _ => none⟩ : Answer d).Flat s L
  · have e : (finish d form stop cut length).flat s = some h.choose := dite_eq_left h
    rw [e]; exact h.choose_spec
  · have e : (finish d form stop cut length).flat s = none := dite_eq_right h
    rw [e]; exact h

/-- What the cuts of a sheet take away. -/
def cuts (d : Sheet) (form : d.Spot → Fiber) (stop : d.Line → Bool → ℝ) : Set d.Spot :=
  {s | s ∉ (⟨form, stop, ∅, ∅, False, fun _ => 0, fun _ => none⟩ : Answer d).stopped ∧ ∃ u ∈ d.tools, (u ∩ (form s).metal d.T).Nonempty}

noncomputable def lengths (d : Sheet) (b : d.Bend) : ℝ := bendLength (d.turn b) (d.radius b) d.T

/-- **The rules never contradict each other:** every sheet has an answer that keeps all eight, also if it has no flat. -/
theorem made (ok : d.Shaped) : ∃ a : Answer d, ∀ i, a.Rule i := by
  have f : ∀ s, ∃ f, (d.role s = .panel → f = d.drawn s) ∧ (∀ b, d.role s = .strip b → d.Goes s b f) ∧
      ∀ v, d.role s = .past v → (d.follows v → d.Goes s (d.bendAt v) f) ∧ (¬ d.follows v → f = d.drawn s) := by
    intro s
    cases r : d.role s with
    | panel => exact ⟨d.drawn s, by simp⟩
    | strip b =>
      obtain ⟨f, h⟩ := (ok.some_nearest s).1 b r
      exact ⟨f, by simp, fun c e => by cases e; exact h, by simp⟩
    | past v =>
      by_cases m : d.follows v
      · obtain ⟨f, h⟩ := (ok.some_nearest s).2 v r m
        exact ⟨f, by simp, by simp, fun w e => by cases e; exact ⟨fun _ => h, fun n => absurd m n⟩⟩
      · exact ⟨d.drawn s, by simp, by simp, fun w e => by cases e; exact ⟨fun n => absurd n m, fun _ => rfl⟩⟩
  choose form h1 h2 h4 using f
  let a₀ : Answer d := ⟨form, fun _ _ => 0, ∅, ∅, False, fun _ => 0, fun _ => none⟩
  have r := ok.rips a₀ (fun s => ⟨h1 s, h2 s⟩) (fun s v e => h4 s v e)
  have g : ∀ l, ∃ g : Bool → ℝ, match d.runs (d.rip l) with
      | none => g true = g false ∧ IsLUB (d.levels form l) (g true)
      | some c => g c = d.lapEnd l ∧ IsLUB (d.reach form l c) (g (!c)) := by
    intro l
    have rl := r l
    cases e : d.runs (d.rip l) with
    | none =>
      simp only [e] at rl
      obtain ⟨x, hx⟩ := Real.exists_isLUB rl.1 rl.2
      exact ⟨fun _ => x, rfl, hx⟩
    | some c =>
      simp only [e] at rl
      obtain ⟨x, hx⟩ := Real.exists_isLUB rl.1 rl.2
      refine ⟨fun k => if k = c then d.lapEnd l else x, by simp, ?_⟩
      have : (!c) ≠ c := by cases c <;> simp
      simpa [this] using hx
  choose stop h3 using g
  refine ⟨finish d form stop (cuts d form stop) (lengths d), fun i => ?_⟩
  fin_cases i
  · exact finish1
  · exact fun s => ⟨h1 s, h2 s⟩
  · exact h3
  · exact fun s v e => h4 s v e
  · exact (rfl : cuts d form stop = _)
  · exact finish6
  · exact finish7
  · exact fun _ => rfl

theorem an_answer (ok : d.Sound) : ∃ a : Answer d, ∀ i, a.Rule i := made ok.toShaped

/-- **One solid.** Two engines that keep the rules make the same solid and refuse the same parts. Nothing about a flat is asked. -/
theorem one_solid (ok : d.Shaped) : (∃ a : Answer d, ∀ i, a.Rule i) ∧
    ∀ a b : Answer d, (∀ i, a.Rule i) → (∀ i, b.Rule i) → a.solid = b.solid ∧ (a.refused ↔ b.refused) := by
  refine ⟨made ok, fun a b ha hb => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _⟩ := all ha
  obtain ⟨b1, b2, b3, b4, b5, b6, _, _⟩ := all hb
  obtain ⟨s, r, _⟩ := solid_from_six ok ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩
  exact ⟨s, r⟩

/-- If a sheet cannot lie flat, then that is its one answer for the flat. -/
theorem one_answer_with_no_flat (ok : d.Shaped) (none_lies : ∀ a : Answer d, (∀ i, a.Rule i) → ∀ s L, ¬ a.Flat s L) : d.Sound :=
  { ok with one_flat := fun a h s L _ k _ => absurd k (none_lies a h s L) }

/-! ## What Rule 3 promises -/

variable {a : Answer d}

/-- **No metal is nearer than one gap over a rip,** from inside one side to inside the other, and so up to their ends too, -/
theorem gap_kept (h : a.Rule3) {s t : d.Spot} {l m : d.Line} {c : Bool} {x y : ℝ} (hs : s ∈ a.left) (ht : t ∈ a.left)
    (bs : d.beside s l c x) (bt : d.beside t m (!c) y) (r : d.rip m = d.rip l) (n : d.runs (d.rip l) = none) :
    ¬ Near d.T d.gap (a.form s) (a.form t) := by
  intro near
  have kx : a.stop l c < x := not_le.1 fun k => hs.1 (Or.inl ⟨l, c, x, bs, k⟩)
  have ky : a.stop m (!c) < y := not_le.1 fun k => ht.1 (Or.inl ⟨m, !c, y, bt, k⟩)
  have hl := h l
  have hm := h m
  rw [r] at hm
  simp only [n] at hl hm
  have both : ∀ {l} (_ : a.stop l true = a.stop l false) (c), a.stop l c = a.stop l true := by
    intro l e c; cases c <;> simp [e]
  rw [both hl.1] at kx
  rw [both hm.1] at ky
  have u : min x y ≤ a.stop l true := hl.2.1 ⟨s, c, x, t, m, y, bs, bt, r, near, rfl⟩
  have v : min y x ≤ a.stop m true := hm.2.1 ⟨t, !c, y, s, l, x, bt, by simpa using bs, r.symm, near.symm, rfl⟩
  rcases le_total x y with k | k
  · rw [min_eq_left k] at u; linarith
  · rw [min_eq_left k] at v; linarith

/-- (the metal with its ends: the distance is kept there as well) -/
theorem gap_kept_at_the_ends {X : Type*} [PseudoMetricSpace X] {A B : Set X} {g : ℝ} (h : ∀ P ∈ A, ∀ Q ∈ B, g ≤ dist P Q) :
    ∀ P ∈ closure A, ∀ Q ∈ closure B, g ≤ dist P Q := by
  intro P hP Q hQ
  refine le_of_forall_pos_lt_add fun e he => ?_
  obtain ⟨P', hP', p⟩ := Metric.mem_closure_iff.1 hP (e / 2) (half_pos he)
  obtain ⟨Q', hQ', q⟩ := Metric.mem_closure_iff.1 hQ (e / 2) (half_pos he)
  have := h P' hP' Q' hQ'
  have t := dist_triangle4 P' P Q Q'
  rw [dist_comm P' P] at t
  linarith

/-- **and it is just far enough:** if both panels stop any less far back than this, metal at this place is nearer than a gap to the other
side. -/
theorem just_far_enough (h : a.Rule3) (l : d.Line) (n : d.runs (d.rip l) = none) {e : ℝ} (less : e < a.stop l true) :
    ∃ s c x t m y, d.beside s l c x ∧ d.beside t m (!c) y ∧ d.rip m = d.rip l ∧ e < x ∧ e < y ∧
      Near d.T d.gap (a.form s) (a.form t) := by
  have hl := h l
  simp only [n] at hl
  obtain ⟨_, ⟨s, c, x, t, m, y, bs, bt, r, near, rfl⟩, k, _⟩ := hl.2.exists_between less
  exact ⟨s, c, x, t, m, y, bs, bt, r, lt_of_lt_of_le k (min_le_left _ _), lt_of_lt_of_le k (min_le_right _ _), near⟩

/-! ## The old wording of Rule 3

Until 2026-12-25 the page said only: "Both panels stop the same distance back, just far enough that no metal is nearer than one gap." The
distance can change along the rip, so this asks for distances `g`, one for each place, that leave no metal nearer than a gap, and that
cannot be any less anywhere. -/

def Clear (d : Sheet) (form : d.Spot → Fiber) (g : d.Line → ℝ) : Prop :=
  ∀ s l c x t m y, d.beside s l c x → d.beside t m (!c) y → d.rip m = d.rip l → g l < x → g m < y → ¬ Near d.T d.gap (form s) (form t)

def OldRule3 (d : Sheet) (form : d.Spot → Fiber) (g : d.Line → ℝ) : Prop :=
  Clear d form g ∧ (∀ l, 0 ≤ g l) ∧ ∀ g', Clear d form g' → (∀ l, 0 ≤ g' l) → (∀ l, g' l ≤ g l) → g' = g

/-- **Where the nearest metal is straight across, the old wording had one answer, and it is the same one.** So nothing changes on a rip
with one turn all along it. -/
theorem old_wording_straight_across (h : a.Rule3) (n : ∀ r, d.runs r = none) (back : ∀ l, 0 ≤ a.stop l true)
    (straight : ∀ l, ∀ e < a.stop l true, ∃ s c x t y, d.beside s l c x ∧ d.beside t l (!c) y ∧ e < x ∧ e < y ∧
      Near d.T d.gap (a.form s) (a.form t)) (g : d.Line → ℝ) :
    OldRule3 d a.form g ↔ g = fun l => a.stop l true := by
  have least : ∀ g, Clear d a.form g → ∀ l, a.stop l true ≤ g l := by
    intro g hg l
    by_contra k
    obtain ⟨s, c, x, t, y, bs, bt, ex, ey, near⟩ := straight l (g l) (not_le.1 k)
    exact hg s l c x t l y bs bt rfl ex ey near
  have clear : Clear d a.form fun l => a.stop l true := by
    intro s l c x t m y bs bt r ex ey near
    have hl := h l
    have hm := h m
    simp only [n] at hl hm
    have u : min x y ≤ a.stop l true := hl.2.1 ⟨s, c, x, t, m, y, bs, bt, r, near, rfl⟩
    have v : min y x ≤ a.stop m true := hm.2.1 ⟨t, !c, y, s, l, x, bt, by simpa using bs, r.symm, near.symm, rfl⟩
    rcases le_total x y with k | k
    · rw [min_eq_left k] at u; linarith
    · rw [min_eq_left k] at v; linarith
  constructor
  · intro hg
    exact (hg.2.2 _ clear back (least g hg.1)).symm
  · rintro rfl
    exact ⟨clear, back, fun g' hg' _ le => funext fun l => le_antisymm (le l) (least g' hg' l)⟩

/-! ## Cuts -/

/-- One cut: every fiber that the tool goes into is gone. -/
def cutOnce (T : ℝ) (form : d.Spot → Fiber) (metal : Set d.Spot) (u : Set Space) : Set d.Spot :=
  {s ∈ metal | ¬ (u ∩ (form s).metal T).Nonempty}

theorem cuts_all_at_once (T : ℝ) (form : d.Spot → Fiber) (metal : Set d.Spot) (tools : List (Set Space)) :
    tools.foldl (cutOnce T form) metal = {s ∈ metal | ¬ ∃ u ∈ tools, (u ∩ (form s).metal T).Nonempty} := by
  induction tools generalizing metal with
  | nil => simp
  | cons u l ih =>
    rw [List.foldl_cons, ih]
    ext s
    simp only [cutOnce, mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, not_or, and_assoc]

/-- **Cuts give the same part in any order (4.3),** and what is left is what Rule 5 leaves. -/
theorem cuts_in_any_order (h : a.Rule5) (tools : List (Set Space)) (p : tools.Perm d.tools) :
    tools.foldl (cutOnce d.T a.form) {s | s ∉ a.stopped} = a.left := by
  rw [cuts_all_at_once]
  unfold left
  rw [h]
  ext s
  simp only [mem_ofPred_eq, p.mem_iff]
  exact ⟨fun h => ⟨h.1, fun k => h.2 k.2⟩, fun h => ⟨h.1, fun k => h.2 ⟨h.1, k⟩⟩⟩

end Answer

/-! ## What must never matter

`Retells d' d` says that `d'` describes the part `d` in another way: somewhere else in space and turned, with its places under other
addresses or in another order, and perhaps with places that count more than once because a seam divides a panel there. -/

structure Retells (d' d : Sheet) (φ : Space ≃ᵢ Space) where
  spot : d'.Spot → d.Spot
  spot_all : Function.Surjective spot
  line : d'.Line → d.Line
  line_all : Function.Surjective line
  ripOf : d'.Rip → d.Rip
  rip_one : Function.Injective ripOf
  rip_line : ∀ l, d.rip (line l) = ripOf (d'.rip l)
  gap : d.gap = d'.gap
  runs : ∀ r, d.runs (ripOf r) = d'.runs r
  lapEnd : ∀ l, d.lapEnd (line l) = d'.lapEnd l
  beside : ∀ s l c x, d.beside (spot s) (line l) c x ↔ d'.beside s l c x
  onward : ∀ s r c, d.onward (spot s) (ripOf r) c ↔ d'.onward s r c
  linked : ∀ s t, d.linked (spot s) (spot t) ↔ d'.linked s t
  tools : ∀ u, u ∈ d.tools ↔ ∃ u' ∈ d'.tools, u = φ '' u'

namespace Retells
variable {d' d : Sheet} {φ : Space ≃ᵢ Space} (w : Retells d' d φ) {a' : Answer d'} {a : Answer d}

/-- **The same part (4.1 to 4.6).** If each fiber has the same metal, then the solid and the refusal are the same, wherever the part is and
however it is written down. -/
theorem same_part (metal : ∀ s, (a.form (w.spot s)).metal d.T = φ '' (a'.form s).metal d'.T)
    (h' : a'.Rule1 ∧ a'.Rule3 ∧ a'.Rule5 ∧ a'.Rule6) (h : a.Rule1 ∧ a.Rule3 ∧ a.Rule5 ∧ a.Rule6) :
    a.solid = φ '' a'.solid ∧ (a.refused ↔ a'.refused) := by
  obtain ⟨p1, p3, p5, p6⟩ := h'
  obtain ⟨q1, q3, q5, q6⟩ := h
  have near : ∀ e s t, Near d.T e (a.form (w.spot s)) (a.form (w.spot t)) ↔ Near d'.T e (a'.form s) (a'.form t) := by
    intro e s t
    unfold Near
    rw [metal, metal]
    simp only [exists_mem_image, φ.dist_eq]
  have rip : ∀ {l m}, d.rip (w.line m) = d.rip (w.line l) ↔ d'.rip m = d'.rip l := by
    intro l m; rw [w.rip_line, w.rip_line]; exact w.rip_one.eq_iff
  have lev : ∀ l, d.levels a.form (w.line l) = d'.levels a'.form l := by
    intro l; ext e
    constructor
    · rintro ⟨s, c, x, t, m, y, bs, bt, r, n, rfl⟩
      obtain ⟨s, rfl⟩ := w.spot_all s
      obtain ⟨t, rfl⟩ := w.spot_all t
      obtain ⟨m, rfl⟩ := w.line_all m
      exact ⟨s, c, x, t, m, y, (w.beside ..).1 bs, (w.beside ..).1 bt, rip.1 r, (near ..).1 (w.gap ▸ n), rfl⟩
    · rintro ⟨s, c, x, t, m, y, bs, bt, r, n, rfl⟩
      exact ⟨_, c, x, _, _, y, (w.beside ..).2 bs, (w.beside ..).2 bt, rip.2 r, by rw [w.gap]; exact (near ..).2 n, rfl⟩
  have rea : ∀ l c, d.reach a.form (w.line l) c = d'.reach a'.form l c := by
    intro l c; ext e
    constructor
    · rintro ⟨s, t, m, y, bs, bt, r, k, n⟩
      obtain ⟨s, rfl⟩ := w.spot_all s
      obtain ⟨t, rfl⟩ := w.spot_all t
      obtain ⟨m, rfl⟩ := w.line_all m
      exact ⟨s, t, m, y, (w.beside ..).1 bs, (w.beside ..).1 bt, rip.1 r, w.lapEnd m ▸ k, (near ..).1 (w.gap ▸ n)⟩
    · rintro ⟨s, t, m, y, bs, bt, r, k, n⟩
      exact ⟨_, _, _, y, (w.beside ..).2 bs, (w.beside ..).2 bt, rip.2 r, by rw [w.lapEnd]; exact k,
        by rw [w.gap]; exact (near ..).2 n⟩
  have stop : ∀ l c, a.stop (w.line l) c = a'.stop l c := by
    intro l c
    have x := q3 (w.line l)
    have y := p3 l
    rw [w.rip_line, w.runs] at x
    cases r : d'.runs (d'.rip l) with
    | none =>
      simp only [r] at x y
      rw [lev] at x
      have e := x.2.unique y.2
      cases c
      · rw [← x.1, ← y.1, e]
      · exact e
    | some k =>
      simp only [r] at x y
      rw [rea] at x
      have e := x.2.unique y.2
      by_cases h : c = k
      · rw [h, x.1, y.1, w.lapEnd]
      · have : c = !k := by cases c <;> cases k <;> simp_all
        rw [this, e]
  have stopped : ∀ s, w.spot s ∈ a.stopped ↔ s ∈ a'.stopped := by
    intro s
    constructor
    · rintro (⟨l, c, x, b, k⟩ | ⟨r, c, t, l, y, o, b, e, k, n⟩)
      · obtain ⟨l, rfl⟩ := w.line_all l
        exact Or.inl ⟨l, c, x, (w.beside ..).1 b, stop l c ▸ k⟩
      · obtain ⟨l, rfl⟩ := w.line_all l
        obtain ⟨t, rfl⟩ := w.spot_all t
        rw [w.rip_line] at e
        subst e
        exact Or.inr ⟨_, c, t, l, y, (w.onward ..).1 o, (w.beside ..).1 b, rfl, stop l _ ▸ k, (near ..).1 (w.gap ▸ n)⟩
    · rintro (⟨l, c, x, b, k⟩ | ⟨r, c, t, l, y, o, b, e, k, n⟩)
      · exact Or.inl ⟨_, c, x, (w.beside ..).2 b, by rw [stop]; exact k⟩
      · exact Or.inr ⟨w.ripOf r, c, _, w.line l, y, (w.onward ..).2 o, (w.beside ..).2 b, by rw [w.rip_line, e],
          by rw [stop]; exact k, by rw [w.gap]; exact (near ..).2 n⟩
  have cut : ∀ s, w.spot s ∈ a.cut ↔ s ∈ a'.cut := by
    intro s
    rw [q5, p5]
    simp only [mem_ofPred_eq, stopped, metal, w.tools]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, k⟩
      rw [← image_inter φ.injective, image_nonempty] at k
      exact ⟨u, hu, k⟩
    · rintro ⟨u, hu, k⟩
      exact ⟨_, ⟨u, hu, rfl⟩, by rw [← image_inter φ.injective, image_nonempty]; exact k⟩
  have left : ∀ s, w.spot s ∈ a.left ↔ s ∈ a'.left := fun s => by
    simp only [Answer.left, mem_ofPred_eq, stopped, cut]
  constructor
  · rw [q1, p1, ← φ.coe_toHomeomorph, Homeomorph.image_closure]
    congr 1
    ext P
    simp only [mem_iUnion, image_iUnion, exists_prop]
    constructor
    · rintro ⟨s, hs, hP⟩
      obtain ⟨s, rfl⟩ := w.spot_all s
      exact ⟨s, (left s).1 hs, metal s ▸ hP⟩
    · rintro ⟨s, hs, hP⟩
      exact ⟨_, (left s).2 hs, by rw [metal]; exact hP⟩
  · unfold Answer.Rule6 at q6 p6
    rw [q6, p6]
    refine or_congr ?_ ?_
    · simp only [Set.eq_empty_iff_forall_notMem]
      exact ⟨fun k s hs => k _ ((left s).2 hs), fun k s hs => by
        obtain ⟨s, rfl⟩ := w.spot_all s; exact k s ((left s).1 hs)⟩
    · constructor
      · rintro ⟨s, hs, t, ht, k, n⟩
        obtain ⟨s, rfl⟩ := w.spot_all s
        obtain ⟨t, rfl⟩ := w.spot_all t
        exact ⟨s, (left s).1 hs, t, (left t).1 ht, fun q => k ((w.linked ..).2 q), (near ..).1 n⟩
      · rintro ⟨s, hs, t, ht, k, n⟩
        exact ⟨_, (left s).2 hs, _, (left t).2 ht, fun q => k ((w.linked ..).1 q), (near ..).2 n⟩

end Retells

end EightRules
