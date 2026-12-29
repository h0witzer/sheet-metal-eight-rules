import EightRules.Folded

/-!
# A bracket, from start to end

A plate and one flange on it: any thickness, any inside radius, any turn less than 180° and any sizes.

* `Bracket.is_made`   the rules make it: they do not refuse it
* `Bracket.blank`   it has a flat, and that is as long as the plate, the bend by Rule 8 and the flange together
* `flange_on_the_page`   the flange in parts.md, 60 and 20 with thickness 2 and radius 3, is 75.872 long on the blank
-/

open Set Relation Real

namespace EightRules

structure Bracket where
  T : ℝ
  radius : ℝ
  turn : ℝ
  /-- The plate and the flange, each from its start line to its free edge, and the length of the bend. -/
  plate : ℝ
  flange : ℝ
  long : ℝ
  T_pos : 0 < T
  radius_nonneg : 0 ≤ radius
  turn_pos : 0 < turn
  turn_lt : turn < π
  plate_nonneg : 0 ≤ plate
  flange_nonneg : 0 ≤ flange
  long_pos : 0 < long

namespace Bracket
variable (g : Bracket)

noncomputable def e (i : Fin 3) : Space := EuclideanSpace.single i 1
theorem e_one : Orthonormal ℝ e := EuclideanSpace.orthonormal_single

noncomputable def mid (c : Bool) : ℝ := sgn c * (g.turn / 2)

/-- How far a panel goes on from its start line. -/
def reach (c : Bool) : Set ℝ := if c then Icc 0 g.flange else Icc (-g.plate) 0

theorem pose_one (c : Bool) : Orthonormal ℝ ![onward e (g.mid c), e 2, (-1 : ℝ) • outward e (g.mid c)] := by
  have s : onward e (g.mid c) = outward e (g.mid c + π / 2) := by
    unfold onward outward; rw [sin_add_pi_div_two, cos_add_pi_div_two]; module
  have a := outward_one e_one (g.mid c)
  have b := outward_one e_one (g.mid c + π / 2)
  have ab : (inner ℝ (outward e (g.mid c + π / 2)) (outward e (g.mid c)) : ℝ) = 0 := by
    have o : (inner ℝ (e 0) (e 1) : ℝ) = 0 := e_one.2 (by decide)
    have o' : (inner ℝ (e 1) (e 0) : ℝ) = 0 := e_one.2 (by decide)
    simp only [outward, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, o, o', real_inner_self_eq_norm_sq, e_one.1, conj_trivial,
      sin_add_pi_div_two, cos_add_pi_div_two]
    ring
  have c1 : (inner ℝ (outward e (g.mid c + π / 2)) (e 2) : ℝ) = 0 := by rw [real_inner_comm]; exact outward_square e_one _
  have c2 := outward_square e_one (g.mid c)
  rw [s]
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · fin_cases i
    · exact b
    · exact e_one.1 2
    · show ‖(-1 : ℝ) • outward e (g.mid c)‖ = 1
      rw [norm_smul, a]; norm_num
  · have x : ∀ {u v : Space}, (inner ℝ u v : ℝ) = 0 → (inner ℝ u ((-1 : ℝ) • v) : ℝ) = 0 := fun k => by rw [inner_smul_right, k, mul_zero]
    have y : ∀ {u v : Space}, (inner ℝ u v : ℝ) = 0 → (inner ℝ v u : ℝ) = 0 := fun k => by rw [real_inner_comm]; exact k
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | exact c1 | exact y c1 | exact x ab | exact y (x ab) | exact x c2 | exact y (x c2)

theorem width_nonneg : 0 ≤ stripWidth (g.radius + g.T) g.turn :=
  mul_nonneg (by linarith [g.radius_nonneg, g.T_pos]) (tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith [g.turn_pos]) (by linarith [g.turn_lt]))

noncomputable def folded : Folded where
  T := g.T
  gap := 1
  limit := 0.02
  T_pos := g.T_pos
  limit_nonneg := by norm_num
  Panel := Bool
  Bend := Unit
  first := ⟨true⟩
  base c := (g.radius + g.T) • outward e (g.mid c)
  pose c := ![onward e (g.mid c), e 2, (-1 : ℝ) • outward e (g.mid c)]
  pose_one := g.pose_one
  body c := {q | q.re ∈ g.reach c ∧ q.im ∈ Icc 0 g.long}
  panel _ c := c
  turn _ := g.turn
  turn_pos _ := g.turn_pos
  turn_lt _ := g.turn_lt
  radius _ := g.radius
  radius_nonneg _ := g.radius_nonneg
  size _ := g.radius + g.T
  side _ := -1
  size_pos _ := by linarith [g.radius_nonneg, g.T_pos]
  stored _ := .inr ⟨rfl, rfl⟩
  center _ := 0
  frame _ := e
  frame_one _ := e_one
  dir _ _ := 1
  org _ _ := 0
  dir_one _ _ := norm_one
  meets _ c x z := by
    simp [put, mid]; module
  faces _ _ := rfl
  strip _ _ := Icc 0 (stripWidth (g.radius + g.T) g.turn) ×ˢ Icc 0 g.long
  strip_in h := h.1
  strip_off := by
    rintro _ c x _ pos ⟨h, _⟩
    cases c
    · have : x.1 ≤ 0 := by simpa [reach, sgn] using h.2
      linarith
    · have : x.1 ≤ 0 := by simpa [reach, sgn] using h.1
      linarith
  strips_apart _ _ h _ := ⟨rfl, h⟩
  through _ := by
    have l := g.long_pos.le
    refine ⟨0, g.long, g.long_pos.ne, fun c y hy => ?_⟩
    have yl : y ∈ Icc 0 g.long := by rcases hy with rfl | rfl <;> constructor <;> linarith
    refine ⟨⟨?_, by simpa using yl⟩, fun w hw => ⟨hw, yl⟩⟩
    cases c <;> simp [reach, g.plate_nonneg, g.flange_nonneg]
  whole p q := by
    by_cases h : p = q
    · rw [h]
    · exact .single ⟨(), p, rfl, by cases p <;> cases q <;> simp_all⟩
  used c := ⟨0, by cases c <;> simp [reach, g.plate_nonneg, g.flange_nonneg], by simp [g.long_pos.le]⟩

theorem one_part : (∃ a : Answer g.folded.sheet, ∀ i, a.Rule i) ∧
    ∀ a b : Answer g.folded.sheet, (∀ i, a.Rule i) → (∀ i, b.Rule i) → a.Same b := g.folded.one_part

variable {g} {a : Answer g.folded.sheet}

/-! ## It is made -/

/-- All the metal of a panel: `x` on from the start line, and between the inside and the outside. -/
theorem panel_metal (h : a.Rule2) (c : Bool) (q : g.folded.body c) {P : Space} (hP : P ∈ (a.form (.body c q)).metal g.T) :
    ∃ ρ ∈ Icc g.radius (g.radius + g.T), P = (ρ • outward e (g.mid c) + (q : ℂ).re • onward e (g.mid c)) + (q : ℂ).im • e 2 := by
  have k : a.form (.body c q) = ⟨g.folded.place c q, g.folded.normal c⟩ := Folded.panel_stays h c q
  rw [k] at hP
  obtain ⟨m, n, hm, hn, s, rfl⟩ := hP
  have T := g.T_pos
  have m1 : m = 1 - n := by linarith
  subst m1
  refine ⟨g.radius + g.T - n * g.T, ⟨by nlinarith, by nlinarith⟩, ?_⟩
  simp only [Folded.place, Folded.normal, folded, put, Matrix.cons_val]
  module

theorem along_onward (θ α : ℝ) (x ρ z : ℝ) : (inner ℝ (onward e θ) ((ρ • outward e α + x • onward e α) + z • e 2) : ℝ) = ρ * sin (α - θ) + x * cos (α - θ) := by
  have i := orthonormal_iff_ite.1 e_one
  have n : ∀ i, ‖e i‖ = 1 := e_one.1
  simp [onward, outward, inner_add_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right, i, n]
  rw [sin_sub, cos_sub]; ring

theorem onward_one (θ : ℝ) : ‖onward e θ‖ = 1 := by
  have := along_onward θ θ 1 0 0
  simp only [zero_smul, one_smul, zero_add, add_zero, sub_self, sin_zero, cos_zero, mul_one, mul_zero, real_inner_self_eq_norm_sq] at this
  nlinarith [norm_nonneg (onward e θ)]

theorem apart_along {θ : ℝ} {P Q : Space} : (inner ℝ (onward e θ) P : ℝ) - (inner ℝ (onward e θ) Q : ℝ) ≤ dist P Q := by
  rw [← inner_sub_right, dist_eq_norm]
  simpa [onward_one] using real_inner_le_norm (onward e θ) (P - Q)

/-- **The rules make the bracket.** They refuse it for no turn up to 90°, and for no turn less than 180° if the inside radius is at least 0.01. -/
theorem is_made (h : ∀ i, a.Rule i) (ok : g.turn ≤ π / 2 ∨ 0.01 ≤ g.radius) : ¬ a.refused := by
  have h2 : a.Rule2 := h 1
  have h6 : a.Rule6 := h 5
  have t0 := g.turn_pos
  have t1 := g.turn_lt
  have R := g.radius_nonneg
  have all := g.folded.straight.all_left a (h 4)
  intro refused
  rcases (h6 : a.refused ↔ _).1 refused with k | ⟨s, _, t, _, n, P, hP, Q, hQ, d⟩
  · obtain ⟨q, hq⟩ := g.folded.used false
    have := all (.body false ⟨q, hq⟩)
    rw [k] at this; exact this
  -- a place on a panel is right beside the bend if it is less than 0.02 on from the start line
  have near : ∀ (c : Bool) (q : g.folded.body c), |(q : ℂ).re| ≤ 0.02 → g.folded.Beside () (.body c q) := by
    intro c q hq
    refine ⟨c, rfl, (q : ℂ).im, ?_⟩
    have : (q : ℂ) - ((1 : ℂ) * (((q : ℂ).im : ℂ) * Complex.I) + 0) = ((q : ℂ).re : ℂ) := by
      apply Complex.ext <;> simp
    show dist (q : ℂ) ((1 : ℂ) * (((q : ℂ).im : ℂ) * Complex.I) + 0) ≤ 0.02
    rw [dist_eq_norm, this, Complex.norm_real]
    exact hq
  -- a panel and the round
  have one : ∀ (c c' : Bool) (q : g.folded.body c) (x : g.folded.strip () c') {P Q : Space}, P ∈ (a.form (.body c q)).metal g.T →
      Q ∈ (a.form (.strip () c' x)).metal g.T → dist P Q < 0.01 → |(q : ℂ).re| ≤ 0.02 := by
    intro c c' q x P Q hP hQ d
    obtain ⟨ρ, hρ, rfl⟩ := panel_metal h2 c q hP
    obtain ⟨σ, hσ, rfl⟩ := Folded.in_the_round h2 () c' x hQ
    have an := g.folded.angle_in () c' x
    have form : (0 : Space) + x.1.2 • e 2 + σ • outward e (g.folded.angle () c' x.1.1) =
        (σ • outward e (g.folded.angle () c' x.1.1) + (0 : ℝ) • onward e (g.folded.angle () c' x.1.1)) + x.1.2 • e 2 := by module
    have hσ0 : 0 ≤ σ := R.trans hσ.1
    have rng : -(g.turn / 2) ≤ g.folded.angle () c' x.1.1 ∧ g.folded.angle () c' x.1.1 ≤ g.turn / 2 := by
      have a1 : 0 ≤ sgn c' * g.folded.angle () c' x.1.1 := an.1
      have a2 : sgn c' * g.folded.angle () c' x.1.1 ≤ g.turn / 2 := an.2
      cases c' <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] at a1 a2 <;> constructor <;> linarith
    change dist _ ((0 : Space) + x.1.2 • e 2 + σ • outward e (g.folded.angle () c' x.1.1)) < 0.01 at d
    rw [form] at d
    have u := @apart_along (g.mid c) _ _ |>.trans_lt d
    have v := (@apart_along (g.mid c) _ _).trans_lt (lt_of_eq_of_lt (dist_comm _ _) d)
    rw [along_onward, along_onward] at u v
    simp only [sub_self, sin_zero, cos_zero, mul_zero, mul_one, zero_add, zero_mul, add_zero] at u v
    have hq := q.2.1
    cases c
    · have m : g.mid false = -(g.turn / 2) := by simp [mid, sgn]
      rw [m] at u v
      have s : 0 ≤ sin (g.folded.angle () c' x.1.1 - -(g.turn / 2)) := sin_nonneg_of_nonneg_of_le_pi (by linarith [rng.1]) (by linarith [rng.2])
      have hq : (q : ℂ).re ≤ 0 := hq.2
      rw [abs_of_nonpos hq]
      nlinarith [mul_nonneg hσ0 s]
    · have m : g.mid true = g.turn / 2 := by simp [mid, sgn]
      rw [m] at u v
      have s : 0 ≤ sin (g.turn / 2 - g.folded.angle () c' x.1.1) := sin_nonneg_of_nonneg_of_le_pi (by linarith [rng.2]) (by linarith [rng.1])
      have s' : sin (g.folded.angle () c' x.1.1 - g.turn / 2) = -sin (g.turn / 2 - g.folded.angle () c' x.1.1) := by rw [← sin_neg]; ring_nf
      have hq : 0 ≤ (q : ℂ).re := hq.1
      rw [abs_of_nonneg hq]
      rw [s'] at u
      nlinarith [mul_nonneg hσ0 s]
  -- the plate and the flange
  have two : ∀ (q : g.folded.body false) (r : g.folded.body true) {P Q : Space}, P ∈ (a.form (.body false q)).metal g.T →
      Q ∈ (a.form (.body true r)).metal g.T → dist P Q < 0.01 → |(q : ℂ).re| ≤ 0.02 ∧ |(r : ℂ).re| ≤ 0.02 := by
    intro q r P Q hP hQ d
    obtain ⟨ρ, hρ, rfl⟩ := panel_metal h2 false q hP
    obtain ⟨σ, hσ, rfl⟩ := panel_metal h2 true r hQ
    rw [dist_comm] at d
    have v := (@apart_along 0 _ _).trans_lt d
    rw [along_onward, along_onward] at v
    have m : g.mid false = -(g.turn / 2) := by simp [mid, sgn]
    have m' : g.mid true = g.turn / 2 := by simp [mid, sgn]
    rw [m, m', sub_zero, sub_zero, sin_neg, cos_neg] at v
    have hq : (q : ℂ).re ≤ 0 := q.2.1.2
    have hr : 0 ≤ (r : ℂ).re := r.2.1.1
    rw [abs_of_nonpos hq, abs_of_nonneg hr]
    have s0 : 0 ≤ sin (g.turn / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have c0 : 0 ≤ cos (g.turn / 2) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have w : (0.7 : ℝ) ≤ √2 / 2 := by
      have : (1.4 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
      linarith
    have k1 : 0 ≤ (ρ + σ) * sin (g.turn / 2) := mul_nonneg (by linarith [hρ.1, hσ.1]) s0
    have k2 : 0 ≤ ((r : ℂ).re - (q : ℂ).re) * cos (g.turn / 2) := mul_nonneg (by linarith) c0
    have k3 : (ρ + σ) * sin (g.turn / 2) + ((r : ℂ).re - (q : ℂ).re) * cos (g.turn / 2) < 0.01 := by linarith
    rcases le_total g.turn (π / 2) with l | l
    · have c1 : (0.7 : ℝ) ≤ cos (g.turn / 2) := by
        rw [← cos_pi_div_four] at w
        exact w.trans (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith))
      constructor <;> nlinarith
    · have s1 : (0.7 : ℝ) ≤ sin (g.turn / 2) := by
        rw [← sin_pi_div_four] at w
        exact w.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith))
      rcases ok with ok | ok
      · have c1 : (0.7 : ℝ) ≤ cos (g.turn / 2) := by
          rw [← cos_pi_div_four] at w
          exact w.trans (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith))
        constructor <;> nlinarith
      · exfalso; nlinarith [hρ.1, hσ.1]
  apply n
  rcases s with ⟨c, q⟩ | ⟨⟨⟩, c, x⟩ <;> rcases t with ⟨c', r⟩ | ⟨⟨⟩, c', y⟩
  · by_cases e : c' = c
    · exact .inl ⟨.inl c, rfl, e⟩
    · cases c <;> cases c' <;> first | exact absurd rfl e | skip
      · obtain ⟨k, l⟩ := two q r hP hQ d
        exact .inr ⟨(), near _ _ k, near _ _ l⟩
      · obtain ⟨k, l⟩ := two r q hQ hP (lt_of_eq_of_lt (dist_comm _ _) d)
        exact .inr ⟨(), near _ _ l, near _ _ k⟩
  · exact .inr ⟨(), near _ _ (one c c' q y hP hQ d), rfl⟩
  · exact .inr ⟨(), rfl, near _ _ (one c' c r x hQ hP (lt_of_eq_of_lt (dist_comm _ _) d))⟩
  · exact .inl ⟨.inr (), rfl, rfl⟩

/-! ## Its flat -/

/-- The plate, the bend and the flange, one after the other. -/
noncomputable def layout (g : Bracket) (len : ℝ) : g.folded.Spot → ℂ
  | .body c q => q + ((sgn c * (len / 2) : ℝ) : ℂ)
  | .strip _ c x => ((len / g.turn * g.folded.angle () c x.1.1 : ℝ) : ℂ) + x.1.2 * Complex.I

theorem layout_lies (a : Answer g.folded.sheet) (s : g.folded.Spot) : a.Flat s (g.layout (a.length ())) := by
  refine ⟨?_, fun _ _ => le_rfl, by show (0 : ℝ) ≤ 0.02; norm_num⟩
  rintro (c | b)
  · refine ⟨1, ((sgn c * (a.length () / 2) : ℝ) : ℂ), norm_one, ?_⟩
    rintro (⟨c', q⟩ | ⟨b, c', x⟩) ⟨hs, _⟩
    · obtain rfl : c' = c := hs
      simp [layout, Folded.chart]
    · obtain ⟨e, x0⟩ : c' = c ∧ x.1.1 = 0 := hs
      subst e
      have t := g.turn_pos.ne'
      have an : g.folded.angle () c' 0 = sgn c' * (g.turn / 2) := by simp [Folded.angle, folded]
      have l : a.length () / g.turn * (sgn c' * (g.turn / 2)) = sgn c' * (a.length () / 2) := by field_simp
      simp only [layout, Folded.chart, Folded.inPlane, x0, an, l]
      simp [folded]; ring
  · refine ⟨1, 0, norm_one, ?_⟩
    rintro (⟨c', q⟩ | ⟨b', c', x⟩) ⟨hs, _⟩
    · exact hs.elim
    · cases b; cases b'
      simp only [layout, Folded.chart, one_mul, add_zero]; rfl

/-- **The bracket has a flat, and it is as long as the plate, the bend by Rule 8 and the flange together,** from one free edge to the other. -/
theorem blank (h : ∀ i, a.Rule i) (s : g.folded.Spot) (p : g.folded.body false) (q : g.folded.body true) (hp : (p : ℂ) = ((-g.plate : ℝ) : ℂ))
    (hq : (q : ℂ) = (g.flange : ℂ)) :
    ∃ L, a.flat s = some L ∧ dist (L (.body false p)) (L (.body true q)) = g.plate + bendLength g.turn g.radius g.T + g.flange := by
  have h7 := h 6
  have h8 : a.length () = bendLength g.turn g.radius g.T := h 7 ()
  have k := (show a.Rule7 from h7) s (g.folded.straight.all_left a (h 4) s)
  cases e : a.flat s with
  | none => simp only [e] at k; exact absurd ⟨_, layout_lies a s⟩ k
  | some L =>
    simp only [e] at k
    refine ⟨L, rfl, ?_⟩
    obtain ⟨u, v, n, f⟩ := g.folded.straight.sound.one_flat a h s _ _ (layout_lies a s) k
    have body := g.folded.straight.one_body a (h 4) s
    have len : 0 ≤ bendLength g.turn g.radius g.T := (mul_nonneg g.turn_pos.le g.radius_nonneg).trans (bendLength_between g.turn_pos.le g.T_pos.le).1
    have e1 : L (.body false p) = u * g.layout (a.length ()) (.body false p) + v := f _ (body _)
    have e2 : L (.body true q) = u * g.layout (a.length ()) (.body true q) + v := f _ (body _)
    rw [e1, e2, dist_eq_norm, show ∀ x y : ℂ, u * x + v - (u * y + v) = u * (x - y) from fun x y => by ring, norm_mul, n, one_mul]
    have d : g.layout (a.length ()) (.body false p) - g.layout (a.length ()) (.body true q) = ((-(g.plate + bendLength g.turn g.radius g.T + g.flange) : ℝ) : ℂ) := by
      simp only [layout, hp, hq, h8, sgn, ite_true, Bool.false_eq_true, ite_false]
      push_cast; ring
    rw [d, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by linarith [g.plate_nonneg, g.flange_nonneg])]

end Bracket

/-- **The flange in parts.md.** A plate of 60 and a flange of 20, measured to the sharp edge on the outside, with thickness 2, radius 3 and a turn of
90°: every answer that keeps the rules makes it, and its flat is 75.872 from one free edge to the other. -/
theorem flange_on_the_page (g : Bracket) (T : g.T = 2) (R : g.radius = 3) (t : g.turn = π / 2)
    (p1 : g.plate + stripWidth (g.radius + g.T) g.turn = 60) (p2 : g.flange + stripWidth (g.radius + g.T) g.turn = 20)
    {a : Answer g.folded.sheet} (h : ∀ i, a.Rule i) (s : g.folded.Spot) (p : g.folded.body false) (q : g.folded.body true)
    (hp : (p : ℂ) = ((-g.plate : ℝ) : ℂ)) (hq : (q : ℂ) = (g.flange : ℂ)) :
    ¬ a.refused ∧ ∃ L, a.flat s = some L ∧ |dist (L (.body false p)) (L (.body true q)) - 75.872| < 0.0005 := by
  refine ⟨Bracket.is_made h (.inl t.le), ?_⟩
  obtain ⟨L, e, d⟩ := Bracket.blank h s p q hp hq
  refine ⟨L, e, ?_⟩
  have w : stripWidth (g.radius + g.T) g.turn = 5 := by
    unfold stripWidth
    rw [T, R, t, show π / 2 / 2 = π / 4 by ring, tan_pi_div_four]; norm_num
  rw [w] at p1 p2
  have f := flange_blank
  rw [d, T, R, t, show g.plate = 60 - 5 by linarith, show g.flange = 20 - 5 by linarith]
  rw [show (60 - 5 : ℝ) + bendLength (π / 2) 3 2 + (20 - 5) = (60 - 5) + (20 - 5) + bendLength (π / 2) 3 2 by ring]
  exact f

end EightRules
