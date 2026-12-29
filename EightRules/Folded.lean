import EightRules.Straight

/-!
# Flat panels and bends

Any number of flat panels anywhere in space, of any outline and with any holes drawn in them, joined by any number of straight bends. This is
what tabs and flanges make, in any number and in any order, as long as nothing is ripped or cut and no two bends run into each other.

* `Folded.one_part`   it has one answer, and nothing about it is assumed
* `Folded.panel_stays`, `Folded.strip_goes`   where the rules put each fiber
* `Folded.in_the_round`   the metal of a bend lies from the inside radius to one thickness more
* `Folded.keeps_length`   the flat keeps the lengths around a bend at the depth of Rule 7
-/

open Set Relation Real

namespace EightRules

/-- The two sides of a bend. -/
def sgn (c : Bool) : ℝ := if c then 1 else -1

/-- Straight out from the axis of a bend, at an angle from its middle. The third direction of the frame goes along the bend. -/
noncomputable def outward (e : Fin 3 → Space) (α : ℝ) : Space := sin α • e 0 - cos α • e 1
/-- And the direction around the bend there. -/
noncomputable def onward (e : Fin 3 → Space) (α : ℝ) : Space := cos α • e 0 + sin α • e 1

section frame
variable {e : Fin 3 → Space} (h : Orthonormal ℝ e)
include h

theorem outward_one (α : ℝ) : ‖outward e α‖ = 1 := by
  have a := h.1 0
  have b := h.1 1
  have o : (inner ℝ (e 0) (e 1) : ℝ) = 0 := h.2 (by decide)
  have : ‖outward e α‖ ^ 2 = 1 := by
    unfold outward
    rw [norm_sub_sq_real, norm_smul, norm_smul, a, b, inner_smul_left, inner_smul_right, o]
    simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, sub_zero]
    exact sin_sq_add_cos_sq α
  nlinarith [norm_nonneg (outward e α)]

theorem outward_square (α : ℝ) : (inner ℝ (e 2) (outward e α) : ℝ) = 0 := by
  have a : (inner ℝ (e 2) (e 0) : ℝ) = 0 := h.2 (by decide)
  have b : (inner ℝ (e 2) (e 1) : ℝ) = 0 := h.2 (by decide)
  simp [outward, inner_sub_right, inner_smul_right, a, b]

end frame

/-- A place `x` along the start of a panel is straight out from the axis at this angle. -/
theorem straight_out {r : ℝ} (hr : 0 < r) (e : Fin 3 → Space) (θ x : ℝ) :
    r • outward e θ + x • onward e θ = (r * √(1 + (x / r) ^ 2)) • outward e (θ + arctan (x / r)) := by
  have q : 0 < √(1 + (x / r) ^ 2) := by positivity
  have c : r * √(1 + (x / r) ^ 2) * cos (arctan (x / r)) = r := by rw [cos_arctan]; field_simp
  have s : r * √(1 + (x / r) ^ 2) * sin (arctan (x / r)) = x := by rw [sin_arctan]; field_simp
  have t : outward e (θ + arctan (x / r)) = cos (arctan (x / r)) • outward e θ + sin (arctan (x / r)) • onward e θ := by
    unfold outward onward
    rw [sin_add, cos_add]
    module
  rw [t, smul_add, smul_smul, smul_smul, c, s]

/-- The point of a plane in space with these two coordinates. -/
noncomputable def put (o : Space) (e : Fin 3 → Space) (q : ℂ) : Space := o + q.re • e 0 + q.im • e 1

/-- A flat panel keeps its lengths, -/
theorem put_flat {e : Fin 3 → Space} (h : Orthonormal ℝ e) (o : Space) (x y : ℂ) : dist (put o e x) (put o e y) = dist x y := by
  have s : put o e x - put o e y = (x - y).re • e 0 + (x - y).im • e 1 := by
    unfold put; simp only [Complex.sub_re, Complex.sub_im]; module
  have i : (inner ℝ (e 0) (e 1) : ℝ) = 0 := h.2 (by decide)
  rw [dist_eq_norm, dist_eq_norm, s, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_smul, norm_smul, h.1, h.1,
    inner_smul_left, inner_smul_right, i, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero]
  ring

/-- and its fibers are square to it. -/
theorem put_square {e : Fin 3 → Space} (h : Orthonormal ℝ e) (o : Space) (x y : ℂ) : (inner ℝ (put o e x - put o e y) (e 2) : ℝ) = 0 := by
  have s : put o e x - put o e y = (x - y).re • e 0 + (x - y).im • e 1 := by
    unfold put; simp only [Complex.sub_re, Complex.sub_im]; module
  have i : (inner ℝ (e 0) (e 2) : ℝ) = 0 := h.2 (by decide)
  have j : (inner ℝ (e 1) (e 2) : ℝ) = 0 := h.2 (by decide)
  rw [s, inner_add_left, inner_smul_left, inner_smul_left, i, j]; simp

structure Folded where
  T : ℝ
  gap : ℝ
  limit : ℝ
  T_pos : 0 < T
  limit_nonneg : 0 ≤ limit
  Panel : Type
  Bend : Type
  first : Nonempty Panel
  /-- Where each panel's plane is in space: one point, and three directions square to each other. The third one is the way its fibers go. -/
  base : Panel → Space
  pose : Panel → Fin 3 → Space
  pose_one : ∀ p, Orthonormal ℝ (pose p)
  /-- The panel as far as the start lines of its bends: any outline, any holes. -/
  body : Panel → Set ℂ
  /-- The two panels that a bend joins. -/
  panel : Bend → Bool → Panel
  turn : Bend → ℝ
  turn_pos : ∀ b, 0 < turn b
  turn_lt : ∀ b, turn b < π
  radius : Bend → ℝ
  radius_nonneg : ∀ b, 0 ≤ radius b
  /-- The radius of the round on the stored side, and whether the fibers go out from the axis (1) or in (-1). The stored side is the inside of some
  bends and the outside of others. -/
  size : Bend → ℝ
  side : Bend → ℝ
  size_pos : ∀ b, 0 < size b
  stored : ∀ b, (side b = 1 ∧ size b = radius b) ∨ (side b = -1 ∧ size b = radius b + T)
  center : Bend → Space
  frame : Bend → Fin 3 → Space
  frame_one : ∀ b, Orthonormal ℝ (frame b)
  /-- The start line in the panel's own plane: its direction and one point. -/
  dir : Bend → Bool → ℂ
  org : Bend → Bool → ℂ
  dir_one : ∀ b c, ‖dir b c‖ = 1
  /-- At its start line, each panel runs straight on from the round. This is what makes the round smooth with both. -/
  meets : ∀ b c (x z : ℝ), put (base (panel b c)) (pose (panel b c)) (dir b c * (x + z * Complex.I) + org b c) =
    center b + z • frame b 2 + (size b • outward (frame b) (sgn c * (turn b / 2)) + x • onward (frame b) (sgn c * (turn b / 2)))
  faces : ∀ b c, pose (panel b c) 2 = side b • outward (frame b) (sgn c * (turn b / 2))
  /-- The strips, of any shape: how far past the start line, and where along the bend. -/
  strip : Bend → Bool → Set (ℝ × ℝ)
  strip_in : ∀ {b c x}, x ∈ strip b c → x.1 ∈ Icc 0 (stripWidth (size b) (turn b))
  /-- No strip lies over a panel's body or over another strip: no two bends run into each other. -/
  strip_off : ∀ {b c x}, x ∈ strip b c → 0 < x.1 → dir b c * ((-(sgn c * x.1) : ℝ) + x.2 * Complex.I) + org b c ∉ body (panel b c)
  strips_apart : ∀ {b c x b' c' x'}, x ∈ strip b c → x' ∈ strip b' c' → panel b c = panel b' c' →
    dir b c * ((-(sgn c * x.1) : ℝ) + x.2 * Complex.I) + org b c = dir b' c' * ((-(sgn c' * x'.1) : ℝ) + x'.2 * Complex.I) + org b' c' → b = b' ∧ c = c'
  /-- Each bend holds: at two places along it at least, the metal goes all the way from one panel to the other. -/
  through : ∀ b, ∃ z z' : ℝ, z ≠ z' ∧ ∀ c, ∀ y, y = z ∨ y = z' →
    dir b c * (y * Complex.I) + org b c ∈ body (panel b c) ∧ ∀ w ∈ Icc 0 (stripWidth (size b) (turn b)), (w, y) ∈ strip b c
  /-- The bends hold all the panels together. -/
  whole : ∀ p q, ReflTransGen (fun p q => ∃ b c, panel b c = p ∧ panel b (!c) = q) p q
  used : ∀ p, (body p).Nonempty

namespace Folded
variable (F : Folded)

/-- Where a point of a panel's plane is, and which way the fibers of the panel go. -/
noncomputable def place (p : F.Panel) : ℂ → Space := put (F.base p) (F.pose p)
def normal (p : F.Panel) : Space := F.pose p 2

/-- A place on the metal: on a panel, or on a strip. -/
inductive Spot
  | body (p : F.Panel) (q : F.body p)
  | strip (b : F.Bend) (c : Bool) (x : F.strip b c)

/-- Where a place of a strip is in its panel's plane. -/
noncomputable def inPlane (b : F.Bend) (c : Bool) (x : ℝ × ℝ) : ℂ := F.dir b c * ((-(sgn c * x.1) : ℝ) + x.2 * Complex.I) + F.org b c

/-- The angle on the round, from its middle, that this place goes to. -/
noncomputable def angle (b : F.Bend) (c : Bool) (w : ℝ) : ℝ := sgn c * (F.turn b / 2) + arctan (-(sgn c * w) / F.size b)

/-- The patches: each panel with its start lines, and each round. -/
def on : F.Panel ⊕ F.Bend → Set F.Spot
  | .inl p => {s | match s with | .body p' _ => p' = p | .strip b c x => F.panel b c = p ∧ x.1.1 = 0}
  | .inr b => {s | match s with | .body _ _ => False | .strip b' _ _ => b' = b}

/-- Each patch in a plane: a panel as it is, and a round with the length of its bend. -/
noncomputable def chart (len : F.Bend → ℝ) : F.Panel ⊕ F.Bend → F.Spot → ℂ
  | .inl _, .body _ q => q
  | .inl _, .strip b c x => F.inPlane b c x
  | .inr _, .body _ _ => 0
  | .inr _, .strip b c x => ((len b / F.turn b * F.angle b c x.1.1 : ℝ) : ℂ) + x.1.2 * Complex.I

/-- Right beside a bend: on its round, or on one of its panels within 0.02 of the start line. The metal is connected there. -/
def Beside (b : F.Bend) : F.Spot → Prop
  | .body p q => ∃ c, F.panel b c = p ∧ ∃ z : ℝ, dist (q : ℂ) (F.dir b c * (z * Complex.I) + F.org b c) ≤ 0.02
  | .strip b' _ _ => b' = b

/-- The sheet: what a person gives. -/
noncomputable def sheet : Sheet where
  T := F.T
  gap := F.gap
  limit := F.limit
  Spot := F.Spot
  drawn
    | .body p q => ⟨F.place p q, F.normal p⟩
    | .strip b c x => ⟨F.place (F.panel b c) (F.inPlane b c x), F.normal (F.panel b c)⟩
  linked s t := (∃ i, s ∈ F.on i ∧ t ∈ F.on i) ∨ ∃ b, F.Beside b s ∧ F.Beside b t
  Bend := F.Bend
  turn := F.turn
  radius := F.radius
  round b := cylinder (F.center b) (F.frame b 2) (F.size b) (F.side b)
  Vertex := Empty
  bendAt := Empty.elim
  follows := Empty.elim
  role
    | .body _ _ => .panel
    | .strip b _ _ => .strip b
  Rip := Empty
  Line := Empty
  rip := Empty.elim
  runs := Empty.elim
  lapEnd := Empty.elim
  beside _ l := l.elim
  onward _ r := r.elim
  tools := []
  lies len B L := ∀ i, Moves (F.on i ∩ B) (F.chart len i) L
  stretch _ _ _ := 0
  most _ _ _ := 0

def Meet : F.Panel ⊕ F.Bend → F.Panel ⊕ F.Bend → Prop
  | .inl p, .inr b => ∃ c, F.panel b c = p
  | .inr b, .inl p => ∃ c, F.panel b c = p
  | _, _ => False

theorem dir_ne (b : F.Bend) (c : Bool) : F.dir b c ≠ 0 := norm_ne_zero_iff.1 (by rw [F.dir_one]; exact one_ne_zero)

theorem width_nonneg (b : F.Bend) : 0 ≤ stripWidth (F.size b) (F.turn b) :=
  mul_nonneg (F.size_pos b).le (tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith [F.turn_pos b]) (by linarith [F.turn_lt b]))

theorem all_meet (i j : F.Panel ⊕ F.Bend) : ReflTransGen F.Meet i j := by
  have pp : ∀ p q, ReflTransGen F.Meet (.inl p) (.inl q) := by
    intro p q
    have r := F.whole p q
    induction r with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨b, c, h1, h2⟩ := h
      have m1 : F.Meet (.inl _) (.inr b) := ⟨c, h1⟩
      have m2 : F.Meet (.inr b) (.inl _) := ⟨!c, h2⟩
      exact (ih.tail m1).tail m2
  have bp : ∀ b, F.Meet (.inr b) (.inl (F.panel b true)) := fun b => ⟨true, rfl⟩
  have pb : ∀ b, F.Meet (.inl (F.panel b true)) (.inr b) := fun b => ⟨true, rfl⟩
  rcases i with p | b <;> rcases j with q | b'
  · exact pp p q
  · exact (pp p _).tail (pb b')
  · exact .head (bp b) (pp _ q)
  · exact (ReflTransGen.head (bp b) (pp _ _)).tail (pb b')

noncomputable def patches (len : F.Bend → ℝ) : Patches F.Spot (F.Panel ⊕ F.Bend) where
  on := F.on
  chart := F.chart len
  hold := F.Meet
  whole := F.all_meet
  common := by
    have key : ∀ b c, ∃ s t : F.Spot, s ∈ F.on (.inl (F.panel b c)) ∩ F.on (.inr b) ∧ t ∈ F.on (.inl (F.panel b c)) ∩ F.on (.inr b) ∧
        (∀ p, F.chart len (.inl p) s ≠ F.chart len (.inl p) t) ∧ F.chart len (.inr b) s ≠ F.chart len (.inr b) t := by
      intro b c
      obtain ⟨z, z', ne, h⟩ := F.through b
      have o : (0 : ℝ) ∈ Icc 0 (stripWidth (F.size b) (F.turn b)) := ⟨le_rfl, F.width_nonneg b⟩
      refine ⟨.strip b c ⟨(0, z), (h c z (.inl rfl)).2 0 o⟩, .strip b c ⟨(0, z'), (h c z' (.inr rfl)).2 0 o⟩,
        ⟨⟨rfl, rfl⟩, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩, fun p e => ne ?_, fun e => ne ?_⟩
      · simp only [chart, inPlane, add_left_inj, mul_right_inj' (F.dir_ne b c), add_right_inj] at e
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero e
      · simp only [chart, add_right_inj] at e
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero e
    rintro (p | b) (q | b') h
    · exact h.elim
    · obtain ⟨c, rfl⟩ := h
      obtain ⟨s, t, hs, ht, n, _⟩ := key b' c
      exact ⟨s, hs, t, ht, n _⟩
    · obtain ⟨c, rfl⟩ := h
      obtain ⟨s, t, hs, ht, _, n⟩ := key b c
      exact ⟨s, hs.symm, t, ht.symm, n⟩
    · exact h.elim

/-- Where a place of a strip is, seen from the axis of its bend. -/
theorem from_axis (b : F.Bend) (c : Bool) (x : ℝ × ℝ) : F.place (F.panel b c) (F.inPlane b c x) =
    F.center b + x.2 • F.frame b 2 + (F.size b * √(1 + (-(sgn c * x.1) / F.size b) ^ 2)) • outward (F.frame b) (F.angle b c x.1) := by
  unfold inPlane angle place
  rw [F.meets, straight_out (F.size_pos b)]

/-- **It has all that the rules need.** -/
noncomputable def straight : F.sheet.Straight where
  no_rip := inferInstanceAs (IsEmpty Empty)
  no_cut := rfl
  center := F.center
  along b := F.frame b 2
  size := F.size
  side := F.side
  along_one b := (F.frame_one b).1 2
  size_pos := F.size_pos
  round _ := rfl
  off_axis := by
    rintro b (⟨p, q⟩ | ⟨b', c, x⟩) (h | ⟨v, _⟩)
    · exact nomatch h
    · exact v.elim
    · obtain rfl : b' = b := by injection h
      exact ⟨_, _, x.1.2, outward_one (F.frame_one b') _, outward_square (F.frame_one b') _,
        mul_pos (F.size_pos b') (by positivity), F.from_axis b' c x⟩
    · exact v.elim
  Patch := F.Panel ⊕ F.Bend
  first := F.first.map .inl
  patches := F.patches
  all _ s := by
    rcases s with ⟨p, q⟩ | ⟨b, c, x⟩
    · exact ⟨.inl p, rfl⟩
    · exact ⟨.inr b, rfl⟩
  one_piece _ i _ _ hs ht := .inl ⟨i, hs, ht⟩
  lies _ _ _ := Iff.rfl

/-- **Any number of flat panels and straight bends have one answer.** Nothing is assumed about them. -/
theorem one_part : (∃ a : Answer F.sheet, ∀ i, a.Rule i) ∧ ∀ a b : Answer F.sheet, (∀ i, a.Rule i) → (∀ i, b.Rule i) → a.Same b :=
  F.straight.one_part

variable {F} {a : Answer F.sheet}

/-- Each panel stays where it is drawn, as far as its start lines, -/
theorem panel_stays (h : a.Rule2) (p : F.Panel) (q : F.body p) : a.form (.body p q) = ⟨F.place p q, F.normal p⟩ := (h (.body p q)).1 rfl

/-- **and each place of a strip goes straight to the round,** at its own angle. -/
theorem strip_goes (h : a.Rule2) (b : F.Bend) (c : Bool) (x : F.strip b c) : a.form (.strip b c x) =
    ⟨F.center b + x.1.2 • F.frame b 2 + F.size b • outward (F.frame b) (F.angle b c x.1.1), F.side b • outward (F.frame b) (F.angle b c x.1.1)⟩ :=
  (nearest_on_cylinder ((F.frame_one b).1 2) (F.size_pos b) (mul_pos (F.size_pos b) (by positivity)) (outward_one (F.frame_one b) _)
    (outward_square (F.frame_one b) _) (F.from_axis b c x)).1 ((h (.strip b c x)).2 b rfl)

/-- That angle is on this panel's half of the round. -/
theorem angle_in (b : F.Bend) (c : Bool) (x : F.strip b c) : sgn c * F.angle b c x.1.1 ∈ Icc 0 (F.turn b / 2) := by
  have k := (strip_onto_half (F.size_pos b) (F.turn_pos b) (F.turn_lt b)).mapsTo (F.strip_in x.2)
  have e : sgn c * F.angle b c x.1.1 = F.turn b / 2 - around (F.size b) x.1.1 := by
    unfold angle around sgn
    cases c
    · simp only [Bool.false_eq_true, ite_false, neg_mul, one_mul, neg_neg]; ring
    · simp only [ite_true, one_mul, neg_div, arctan_neg]; ring
  rw [e]
  exact ⟨by linarith [k.2], by linarith [k.1]⟩

/-- **The inside of a bend has its radius everywhere, and its outside one thickness more:** all its metal is between the two. -/
theorem in_the_round (h : a.Rule2) (b : F.Bend) (c : Bool) (x : F.strip b c) {P : Space} (hP : P ∈ (a.form (.strip b c x)).metal F.T) :
    ∃ ρ ∈ Icc (F.radius b) (F.radius b + F.T), P = F.center b + x.1.2 • F.frame b 2 + ρ • outward (F.frame b) (F.angle b c x.1.1) := by
  rw [strip_goes h] at hP
  obtain ⟨m, n, hm, hn, s, rfl⟩ := hP
  have T := F.T_pos
  have m1 : m = 1 - n := by linarith
  subst m1
  rcases F.stored b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨F.radius b + n * F.T, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    simp only [h1, h2]; module
  · refine ⟨F.radius b + F.T - n * F.T, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    simp only [h1, h2]; module

/-- **The flat keeps the lengths around a bend,** measured at the depth of Rule 7: `K * T` from the inside. -/
theorem keeps_length (h : a.Rule8) (b : F.Bend) (c c' : Bool) (x : F.strip b c) (x' : F.strip b c') :
    F.chart a.length (.inr b) (.strip b c x) - F.chart a.length (.inr b) (.strip b c' x') =
      (((F.radius b + K (F.radius b) F.T * F.T) * (F.angle b c x.1.1 - F.angle b c' x'.1.1) : ℝ) : ℂ) + ((x.1.2 - x'.1.2 : ℝ) : ℂ) * Complex.I := by
  have e : a.length b = F.turn b * (F.radius b + K (F.radius b) F.T * F.T) := h b
  have t := (F.turn_pos b).ne'
  have l : a.length b / F.turn b = F.radius b + K (F.radius b) F.T * F.T := by rw [e]; field_simp
  simp only [chart, l]
  push_cast
  ring

end Folded

end EightRules
