import EightRules.NoFlat

/-!
# A rolled strip

A strip of metal that is rolled to a radius, less than one full turn, so that its ends do not meet. It is one panel with no bends. The rules make it, and
its flat is the strip, whatever the radius is.
-/

open Set Real Relation

namespace EightRules

/-- The flat shape of the body that this place is in: a shape in the plane, if it has a flat. -/
noncomputable def Answer.blank {d : Sheet} (a : Answer d) (s : d.Spot) : Option (Set ℂ) := (a.flat s).map fun L => L '' {t | a.Body s t}

/-- A strip of metal, `wide` by `long` on the flat, rolled to a radius. -/
structure Roll extends Tube where
  wide : ℝ
  wide_nonneg : 0 ≤ wide
  /-- It goes around by 4 radians or less. -/
  is_open : wide ≤ 4 * toTube.layer

namespace Roll

/-- A place on the strip: how far it is around, at the depth of Rule 7, and how high. -/
abbrev Place (g : Roll) : Type := Icc 0 g.wide × Icc 0 g.long

/-- Where that is on the tube. -/
noncomputable def on (g : Roll) (s : g.Place) : ℝ × Icc 0 g.long := (s.1 / g.layer, s.2)

/-- The strip in the plane, with its true lengths. -/
def chart (g : Roll) (s : g.Place) : ℂ := ⟨s.1, s.2⟩

/-- The rolled strip, stored on its outside. A flat of it is the strip, turned and moved in the plane, with no stretch. -/
noncomputable def sheet (g : Roll) : Sheet :=
  one g.Place (fun s => g.toTube.sheet.drawn (g.on s)) (fun s t => g.toTube.sheet.linked (g.on s) (g.on t)) g.T 1 0.02 []
    ⟨fun _ B L => Moves B g.chart L, fun _ _ _ => 0, fun _ _ _ => 0⟩

variable {g : Roll} {a : Answer g.sheet}

theorem layer_pos (g : Roll) : 0 < g.layer := by
  unfold Tube.layer
  have := mul_nonneg (K_nonneg g.radius g.T) g.T_pos.le
  linarith [g.radius_pos]

theorem all_left (h : a.Rule5) (s : g.Place) : s ∈ a.left := by
  refine ⟨?_, ?_⟩
  · rintro (⟨l, _⟩ | ⟨_, _, _, l, _⟩) <;> exact l.elim
  · rw [h]
    rintro ⟨_, u, hu, _⟩
    exact absurd hu List.not_mem_nil

theorem form (h : a.Rule2) (s : g.Place) : a.form s = g.toTube.sheet.drawn (g.on s) := (h s).1 rfl

/-- **The rules make it.** -/
theorem is_made (h : ∀ i, a.Rule i) : ¬ a.refused := by
  intro r
  rcases ((show a.Rule6 from h 5) : a.refused ↔ _).1 r with k | ⟨s, _, t, _, n, m⟩
  · have := all_left (h 4) ((⟨0, le_rfl, g.wide_nonneg⟩, ⟨0, le_rfl, g.long_nonneg⟩) : g.Place)
    rw [k] at this; exact this
  · have fs : a.form s = _ := form (h 1) s
    have ft : a.form t = _ := form (h 1) t
    rw [fs, ft] at m
    exact n (Tube.near_is_linked _ _ m)

/-- The straight way between two points on the outside is not longer than the way along it. -/
theorem straight_is_shorter {M : ℝ} (hM : 0 ≤ M) (x w : ℝ) : (M - M) ^ 2 + 2 * (M * M) * (1 - cos x) + w ^ 2 ≤ (M * |x| + |w|) ^ 2 := by
  have c := one_sub_sq_div_two_le_cos (x := x)
  have e : M ^ 2 * (2 * (1 - cos x)) ≤ M ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M)
  have p : 0 ≤ 2 * (M * |x|) * |w| := by positivity
  rw [add_sq, mul_pow, sq_abs, sq_abs]
  linarith

theorem step (h : a.Rule5) (u v : g.Place)
    (k : (g.radius + g.T) * |((u.1 : ℝ) - v.1) / g.layer| + |(u.2 : ℝ) - v.2| ≤ g.beside) : a.Body u v := by
  have M : 0 ≤ g.radius + g.T := add_nonneg g.radius_pos.le g.T_pos.le
  have d : dist (Tube.at_ (g.radius + g.T) (u.1 / g.layer) u.2) (Tube.at_ (g.radius + g.T) (v.1 / g.layer) v.2) ≤ g.beside := by
    refine le_trans (le_of_sq_le_sq ?_ (by positivity)) k
    rw [Tube.dist_at, ← sub_div]
    exact straight_is_shorter M _ _
  exact .single ⟨all_left h v, d⟩

/-- A place on the straight way from `x` to `y`. -/
def toward {w : ℝ} (x y : Icc 0 w) (l : Icc (0 : ℝ) 1) : Icc 0 w :=
  ⟨x + l * ((y : ℝ) - x), by constructor <;> nlinarith [x.2.1, x.2.2, y.2.1, y.2.2, l.2.1, l.2.2]⟩

/-- It is one body. -/
theorem one_body (h : a.Rule5) (s t : g.Place) : a.Body s t := by
  have R := g.radius_pos
  have T := g.T_pos
  have small : 0 < g.beside := by unfold Tube.beside; positivity
  set far : ℝ := (g.radius + g.T) * |((s.1 : ℝ) - t.1) / g.layer| + |(s.2 : ℝ) - t.2| with hfar
  have far0 : 0 ≤ far := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (far / g.beside)
  have n0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  rw [div_lt_iff₀ small] at hn
  have part : ∀ i : ℕ, i ≤ n → (i : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun i hi => ⟨by positivity, by rw [div_le_one n0]; exact_mod_cast hi⟩
  -- the straight way on the flat, in `n` steps
  have walk : ∀ i : ℕ, ∀ hi : i ≤ n, a.Body s ((toward s.1 t.1 ⟨_, part i hi⟩, toward s.2 t.2 ⟨_, part i hi⟩) : g.Place) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have e : ((toward s.1 t.1 ⟨_, part 0 hi⟩, toward s.2 t.2 ⟨_, part 0 hi⟩) : g.Place) = s :=
        Prod.ext (Subtype.ext (by simp [toward])) (Subtype.ext (by simp [toward]))
      rw [e]; exact .refl
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans (step h _ _ ?_)
      have e : ∀ x y : ℝ, x + (i : ℝ) / n * (y - x) - (x + ((i + 1 : ℕ) : ℝ) / n * (y - x)) = (x - y) / n := fun x y => by push_cast; ring
      have q : ∀ x : ℝ, |x / n| = |x| / n := fun x => by rw [abs_div, abs_of_pos n0]
      change (g.radius + g.T) * |((s.1 : ℝ) + (i : ℝ) / n * ((t.1 : ℝ) - s.1) - (s.1 + ((i + 1 : ℕ) : ℝ) / n * ((t.1 : ℝ) - s.1))) / g.layer| +
        |(s.2 : ℝ) + (i : ℝ) / n * ((t.2 : ℝ) - s.2) - (s.2 + ((i + 1 : ℕ) : ℝ) / n * ((t.2 : ℝ) - s.2))| ≤ g.beside
      rw [e, e, div_right_comm, q, q, ← mul_div_assoc, ← add_div, div_le_iff₀ n0, ← hfar]
      linarith
  have e : ((toward s.1 t.1 ⟨_, part n le_rfl⟩, toward s.2 t.2 ⟨_, part n le_rfl⟩) : g.Place) = t :=
    Prod.ext (Subtype.ext (by simp [toward, n0.ne'])) (Subtype.ext (by simp [toward, n0.ne']))
  exact e ▸ walk n le_rfl

/-- The strip on the flat. -/
def strip (wide long : ℝ) : Set ℂ := {z | z.re ∈ Icc 0 wide ∧ z.im ∈ Icc 0 long}

theorem is_flat (a : Answer g.sheet) (s : g.Place) : a.Flat s g.chart :=
  ⟨⟨1, 0, norm_one, fun p _ => by rw [one_mul, add_zero]⟩, fun _ _ => le_rfl, show (0 : ℝ) ≤ 0.02 by norm_num⟩

/-- **Its flat is the strip,** whatever the radius is. -/
theorem flat_is_the_strip (g : Roll) : ∃ a : Answer g.sheet, (∀ i, a.Rule i) ∧ ∀ s, a.blank s = some (strip g.wide g.long) := by
  obtain ⟨a, h⟩ := Answer.made (d := g.sheet) one_surface
  let b : Answer g.sheet := { a with flat := fun _ => some g.chart }
  have b5 : b.Rule5 := h 4
  have r1 : b.Rule1 := h 0
  have r2 : b.Rule2 := h 1
  have r3 : b.Rule3 := h 2
  have r4 : b.Rule4 := h 3
  have r6 : b.Rule6 := h 5
  have r7 : b.Rule7 := fun s _ => is_flat b s
  have r8 : b.Rule8 := h 7
  refine ⟨b, fun i => ?_, fun s => ?_⟩
  · fin_cases i
    exacts [r1, r2, r3, r4, b5, r6, r7, r8]
  · change some (g.chart '' {t | b.Body s t}) = _
    congr 1
    ext z
    constructor
    · rintro ⟨t, _, rfl⟩; exact ⟨t.1.2, t.2.2⟩
    · rintro ⟨x, y⟩; exact ⟨(⟨z.re, x⟩, ⟨z.im, y⟩), one_body b5 _ _, rfl⟩

/-- **It is a part, and it has a flat.** Every engine that keeps the rules makes it, gives it a flat, and gives the same part. -/
theorem is_a_part (g : Roll) : g.sheet.Sound ∧ ∀ a : Answer g.sheet, (∀ i, a.Rule i) → ¬ a.refused ∧ ∀ s, a.flat s ≠ none := by
  refine ⟨{ one_surface with one_flat := ?_ }, fun a h => ⟨is_made h, fun s n => ?_⟩⟩
  · intro a h s L L' k k'
    exact k.1.between k'.1
  · have k := (show a.Rule7 from h 6) s (all_left (h 4) s)
    simp only [n] at k
    exact k ⟨g.chart, is_flat a s⟩

theorem inside (h : ∀ i, a.Rule i) {P : Space} (hP : P ∈ a.solid) : ‖P‖ ≤ g.radius + g.T + g.long := by
  rw [show a.solid = _ from h 0] at hP
  have c : IsClosed {P : Space | ‖P‖ ≤ g.radius + g.T + g.long} := isClosed_le continuous_norm continuous_const
  refine closure_minimal (fun Q hQ => ?_) c hP
  obtain ⟨s, _, hQ⟩ := mem_iUnion₂.1 hQ
  have fs : a.form s = _ := form (h 1) s
  rw [fs] at hQ
  obtain ⟨m, hm, rfl⟩ := Tube.drawn_metal _ hQ
  change Icc (0 : ℝ) g.wide × Icc (0 : ℝ) g.long at s
  have m0 : 0 ≤ m := g.radius_pos.le.trans hm.1
  have y0 : 0 ≤ (s.2 : ℝ) := s.2.2.1
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, turnTo_one Tube.e_one, Tube.e_one.1 2, mul_one, mul_one, Real.norm_of_nonneg m0]
  refine add_le_add hm.2 ?_
  change ‖(s.2 : ℝ)‖ ≤ _
  rw [Real.norm_of_nonneg y0]; exact s.2.2.2

theorem outside (h : ∀ i, a.Rule i) (x : Icc 0 g.wide) : Tube.at_ (g.radius + g.T) (x / g.layer) 0 ∈ a.solid := by
  rw [show a.solid = _ from h 0]
  let s : g.Place := (x, ⟨0, le_rfl, g.long_nonneg⟩)
  refine subset_closure (mem_iUnion₂.2 ⟨s, all_left (h 4) s, ?_⟩)
  have fs : a.form s = _ := form (h 1) s
  rw [fs]
  exact left_mem_segment ℝ _ _

end Roll

end EightRules
