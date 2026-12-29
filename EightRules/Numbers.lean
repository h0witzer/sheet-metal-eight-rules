import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# The numbers, from the rules

Real geometry in one section square to an edge. Each number here is on the page or in parts.md.
-/

open Real

namespace EightRules

/-! ## Rule 8: the length of a bend -/

/-- The DIN 6935 curve, held between 0 and 0.5. With no radius it is 0. -/
noncomputable def K (R T : ℝ) : ℝ :=
  if R ≤ 0 then 0 else max 0 (min (1 / 2) (0.325 + 0.25 * logb 10 (R / T)))

noncomputable def bendLength (turn R T : ℝ) : ℝ := turn * (R + K R T * T)

theorem K_nonneg (R T : ℝ) : 0 ≤ K R T := by
  unfold K; split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem K_le_half (R T : ℝ) : K R T ≤ 1 / 2 := by
  unfold K; split_ifs
  · norm_num
  · exact max_le (by norm_num) (min_le_left _ _)

/-- **A bend on the blank is never shorter than its inside, and never longer than its middle.** -/
theorem bendLength_between {turn R T : ℝ} (h : 0 ≤ turn) (hT : 0 ≤ T) :
    turn * R ≤ bendLength turn R T ∧ bendLength turn R T ≤ turn * (R + T / 2) := by
  unfold bendLength
  have a := K_nonneg R T
  have b := K_le_half R T
  constructor
  · exact mul_le_mul_of_nonneg_left (by nlinarith) h
  · exact mul_le_mul_of_nonneg_left (by nlinarith) h

/-- If the radius is large compared with the thickness, K is 0.5: from R = 10^0.7 T, which is 5.012 T. -/
theorem K_large {R T : ℝ} (hT : 0 < T) (h : (10 : ℝ) ^ (0.7 : ℝ) * T ≤ R) : K R T = 1 / 2 := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) h
  have e : (0.7 : ℝ) ≤ logb 10 (R / T) := by
    rw [le_logb_iff_rpow_le (by norm_num) (by positivity)]
    exact (le_div_iff₀ hT).2 h
  unfold K
  rw [ite_eq_right (not_le.2 hR), min_eq_left (by linarith)]
  norm_num

/-- The flange in parts.md: 60 of plate and 20 of flange with one square bend of radius 3 are 75.872 on the blank. -/
theorem flange_blank : |(60 - 5) + (20 - 5) + bendLength (π / 2) 3 2 - 75.872| < 0.0005 := by
  have up : logb 10 ((3 / 2 : ℝ) ^ 17) < logb 10 ((10 : ℝ) ^ 3) := logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have dn : logb 10 ((10 : ℝ) ^ 19) < logb 10 ((3 / 2 : ℝ) ^ 108) := logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num)] at up dn
  push_cast at up dn
  have k : K 3 2 = 0.325 + 0.25 * logb 10 (3 / 2) := by
    unfold K
    rw [ite_eq_right (by norm_num), min_eq_right (by linarith), max_eq_right (by linarith)]
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  unfold bendLength
  rw [k, abs_lt]
  constructor <;> nlinarith

/-! ## Rule 2: the round, and where the strip goes -/

section round
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **A point has only one nearest point on a round,** in the section square to the bend: straight out from the center.
The center itself is the only point that has more, and no strip reaches it. -/
theorem nearest_on_round {c p q : V} {r : ℝ} (hr : 0 ≤ r) (hp : p ≠ c) (hq : ‖q - c‖ = r)
    (least : ∀ q', ‖q' - c‖ = r → ‖p - q‖ ≤ ‖p - q'‖) : q = c + (r / ‖p - c‖) • (p - c) := by
  have n : 0 < ‖p - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
  have h := least (c + (r / ‖p - c‖) • (p - c)) (by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp)
  have e1 : p - (c + (r / ‖p - c‖) • (p - c)) = (1 - r / ‖p - c‖) • (p - c) := by
    rw [sub_smul, one_smul]; abel
  have e2 : ‖p - (c + (r / ‖p - c‖) • (p - c))‖ ^ 2 = (‖p - c‖ - r) ^ 2 := by
    rw [e1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; field_simp
  have e3 : ‖p - q‖ ^ 2 = ‖p - c‖ ^ 2 - 2 * inner ℝ (p - c) (q - c) + r ^ 2 := by
    rw [← hq, ← norm_sub_sq_real]; congr 2; abel
  have h2 : ‖p - q‖ ^ 2 ≤ (‖p - c‖ - r) ^ 2 := by
    rw [← e2]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have cs : inner ℝ (p - c) (q - c) = ‖p - c‖ * ‖q - c‖ :=
    le_antisymm (real_inner_le_norm _ _) (by rw [hq]; nlinarith)
  have := inner_eq_norm_mul_iff_real.1 cs
  rw [hq] at this
  have e4 : q - c = (r / ‖p - c‖) • (p - c) := by
    rw [div_eq_inv_mul, mul_smul, this, smul_smul, inv_mul_cancel₀ n.ne', one_smul]
  rw [← e4]; abel

end round

/-- Where a point `s` into the strip goes on a round of radius `r`: this far around it. -/
noncomputable def around (r s : ℝ) : ℝ := arctan (s / r)

/-- The strip is as wide as the tangent of half the turn. -/
noncomputable def stripWidth (r turn : ℝ) : ℝ := r * tan (turn / 2)

/-- **The strip goes onto its half of the round,** each point to its own place, the start line to the start and the sharp edge to the
middle. -/
theorem strip_onto_half {r turn : ℝ} (hr : 0 < r) (h0 : 0 < turn) (h1 : turn < π) :
    Set.BijOn (around r) (Set.Icc 0 (stripWidth r turn)) (Set.Icc 0 (turn / 2)) := by
  have t : arctan (tan (turn / 2)) = turn / 2 := arctan_tan (by linarith) (by linarith)
  refine ⟨fun s hs => ⟨?_, ?_⟩, fun a _ b _ e => ?_, fun a ha => ⟨r * tan a, ⟨?_, ?_⟩, ?_⟩⟩
  · unfold around
    rw [← arctan_zero]; exact arctan_strictMono.monotone (div_nonneg hs.1 hr.le)
  · unfold around
    rw [← t]; exact arctan_strictMono.monotone ((div_le_iff₀ hr).2 (by have := hs.2; unfold stripWidth at this; linarith))
  · have := arctan_injective e
    field_simp at this; exact this
  · exact mul_nonneg hr.le (tan_nonneg_of_nonneg_of_le_pi_div_two ha.1 (by linarith [ha.2]))
  · exact mul_le_mul_of_nonneg_left (by
      rw [← arctan_strictMono.le_iff_le, t, arctan_tan (by linarith [ha.1]) (by linarith [ha.2])]; exact ha.2) hr.le
  · unfold around
    rw [mul_div_cancel_left₀ _ hr.ne', arctan_tan (by linarith [ha.1]) (by linarith [ha.2])]

/-- **The stored side makes no difference (4.6).** A place that is the same share of the way over the strip goes to the same angle, from
the inside radius, the outside radius or any other. -/
theorem same_from_either_side {r₁ r₂ share turn : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    around r₁ (share * stripWidth r₁ turn) = around r₂ (share * stripWidth r₂ turn) := by
  unfold around stripWidth
  congr 1; field_simp

/-! ## Rule 3: a rip between two flat panels

The plane has the line where the middles meet at 0 and halves the angle between the panels with its first direction. Each panel makes
`half` with that direction: half of the angle between them, which is half of 180° less the turn. -/

/-- The point of a panel `x` along its middle and `h` across it, positive on the inside. `side` is 1 or -1. -/
noncomputable def inPanel (half side x h : ℝ) : ℝ × ℝ := (x * cos half + h * sin half, side * (x * sin half - h * cos half))

noncomputable def far (p q : ℝ × ℝ) : ℝ := √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- How far back from the line where the middles meet both panels stop. -/
noncomputable def setback (half T gap : ℝ) : ℝ := (gap / 2 + T / 2 * cos half) / sin half

/-- **Stopped there, no metal is nearer than one gap,** -/
theorem setback_clears {half T gap x y h k : ℝ} (a : 0 < half) (b : half ≤ π / 2)
    (hh : |h| ≤ T / 2) (hk : |k| ≤ T / 2) (hx : setback half T gap ≤ x) (hy : setback half T gap ≤ y) :
    gap ≤ far (inPanel half 1 x h) (inPanel half (-1) y k) := by
  have s : 0 < sin half := sin_pos_of_pos_of_lt_pi a (by linarith [pi_pos])
  have c : 0 ≤ cos half := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) b
  unfold setback at hx hy
  rw [div_le_iff₀ s] at hx hy
  have h1 := mul_le_mul_of_nonneg_right (abs_le.1 hh).2 c
  have h2 := mul_le_mul_of_nonneg_right (abs_le.1 hk).2 c
  have e : gap ≤ (inPanel half 1 x h).2 - (inPanel half (-1) y k).2 := by unfold inPanel; dsimp; linarith
  exact e.trans (le_sqrt_of_sq_le (by nlinarith [sq_nonneg ((inPanel half 1 x h).1 - (inPanel half (-1) y k).1)]))

/-- **and the two inside corners are exactly one gap apart.** -/
theorem setback_exact {half T gap : ℝ} (a : 0 < half) (b : half ≤ π / 2) (hg : 0 ≤ gap) :
    far (inPanel half 1 (setback half T gap) (T / 2)) (inPanel half (-1) (setback half T gap) (T / 2)) = gap := by
  have s : sin half ≠ 0 := (sin_pos_of_pos_of_lt_pi a (by linarith [pi_pos])).ne'
  unfold far inPanel setback
  rw [show ((gap / 2 + T / 2 * cos half) / sin half * cos half + T / 2 * sin half -
      ((gap / 2 + T / 2 * cos half) / sin half * cos half + T / 2 * sin half)) ^ 2 +
      (1 * ((gap / 2 + T / 2 * cos half) / sin half * sin half - T / 2 * cos half) -
        -1 * ((gap / 2 + T / 2 * cos half) / sin half * sin half - T / 2 * cos half)) ^ 2 = gap ^ 2 by
    rw [div_mul_cancel₀ _ s]; ring]
  exact sqrt_sq hg

/-- From the sharp edge on the outside it is this much more. -/
noncomputable def fromSharp (half T gap : ℝ) : ℝ := setback half T gap + T / 2 * (cos half / sin half)

theorem square_rip (T gap : ℝ) : fromSharp (π / 4) T gap = T + gap / √2 := by
  have : √2 ≠ 0 := by positivity
  have e : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  unfold fromSharp setback
  rw [cos_pi_div_four, sin_pi_div_four]
  field_simp
  nlinarith

/-- "Two panels at 90° with thickness 2 and gap 1 each stop 2.71 from the sharp edge", -/
theorem square_rip_1 : |fromSharp (π / 4) 2 1 - 2.707| < 0.0005 := by
  have a : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have p : 0 < √2 := by positivity
  have lo : (1.4142 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hi : √2 < 1.41422 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have e : 1 / √2 = √2 / 2 := by field_simp; nlinarith
  rw [square_rip, e, abs_lt]; constructor <;> linarith

/-- and with gap 0.5, 2.354. -/
theorem square_rip_half : |fromSharp (π / 4) 2 0.5 - 2.354| < 0.0005 := by
  have a : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have p : 0 < √2 := by positivity
  have lo : (1.4142 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hi : √2 < 1.41422 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have e : (0.5 : ℝ) / √2 = √2 / 4 := by field_simp; nlinarith
  rw [square_rip, e, abs_lt]; constructor <;> linarith

/-- Where the panels do not turn, a rip is a plain slit: half a gap from each. -/
theorem flat_rip (T gap : ℝ) : setback (π / 2) T gap = gap / 2 := by simp [setback]

/-- **And nothing jumps on the way there (4.8):** the distance changes smoothly with the turn. -/
theorem setback_continuous (T gap : ℝ) : ContinuousOn (fun half => setback half T gap) (Set.Ioc 0 (π / 2)) := by
  unfold setback
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
  exact (sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])).ne'

/-! ## Laps

The inside faces meet at 0. The panel that continues comes along the first direction with its inside face on top, and the other one turns up
from it. A point of the first panel `e` past the line and `d` deep into it is past the other panel's outside face if this is more than T. -/

noncomputable def through (turn e d : ℝ) : ℝ := e * sin turn + d * cos turn

/-- The longest a lap can be. -/
noncomputable def wholeLap (turn T : ℝ) : ℝ := T * (1 - max 0 (cos turn)) / sin turn

/-- **A square end goes exactly this far before some of it is past the other panel's outside face.** -/
theorem whole_lap {turn T e : ℝ} (h0 : 0 < turn) (h1 : turn < π) (hT : 0 ≤ T) :
    (∀ d ∈ Set.Icc 0 T, through turn e d ≤ T) ↔ e ≤ wholeLap turn T := by
  have s : 0 < sin turn := sin_pos_of_pos_of_lt_pi h0 h1
  unfold wholeLap through
  rw [le_div_iff₀ s]
  constructor
  · intro h
    have a := h 0 ⟨le_rfl, hT⟩
    have b := h T ⟨hT, le_rfl⟩
    rcases le_total (cos turn) 0 with c | c
    · rw [max_eq_left c]; linarith
    · rw [max_eq_right c]; linarith
  · rintro h d ⟨d0, d1⟩
    rcases le_total (cos turn) 0 with c | c
    · rw [max_eq_left c] at h; nlinarith
    · rw [max_eq_right c] at h; nlinarith

/-- A shelf of 50 % on thickness 2 is 1 at 90°, -/
theorem shelf_90 : wholeLap (π / 2) 2 / 2 = 1 := by simp [wholeLap]

/-- 0.577 at 60°, -/
theorem shelf_60 : |wholeLap (π / 3) 2 / 2 - 0.577| < 0.0005 := by
  have a : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have p : 0 < √3 := by positivity
  have lo : (1.732 : ℝ) < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hi : √3 < 1.7321 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have e : wholeLap (π / 3) 2 / 2 = √3 / 3 := by
    unfold wholeLap
    rw [cos_pi_div_three, sin_pi_div_three, max_eq_right (by norm_num)]
    field_simp; nlinarith
  rw [e, abs_lt]; constructor <;> linarith

/-- and 1.155 at 120°. -/
theorem shelf_120 : |wholeLap (2 * π / 3) 2 / 2 - 1.155| < 0.0005 := by
  have a : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have p : 0 < √3 := by positivity
  have lo : (1.732 : ℝ) < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hi : √3 < 1.7321 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have c : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have s : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have e : wholeLap (2 * π / 3) 2 / 2 = 2 * √3 / 3 := by
    unfold wholeLap
    rw [c, s, max_eq_left (by norm_num)]
    field_simp; nlinarith
  rw [e, abs_lt]; constructor <;> linarith

/-! ## Rule 5: a rod through a ball's shell -/

/-- A fiber of a ball leaves its center. It goes into a rod exactly if its inside end does, so the hole on the outside is as much wider
than the rod as the outside is larger than the inside. `lean` is the fiber's angle from the rod's axis. -/
theorem rod_through_shell {inner outer rod lean : ℝ} (hi : 0 < inner) (ho : inner ≤ outer) (hl : 0 ≤ sin lean) :
    (∃ r ∈ Set.Icc inner outer, r * sin lean < rod) ↔ outer * sin lean < rod * outer / inner := by
  rw [lt_div_iff₀ hi]
  constructor
  · rintro ⟨r, ⟨a, _⟩, h⟩
    have : inner * sin lean < rod := lt_of_le_of_lt (mul_le_mul_of_nonneg_right a hl) h
    nlinarith
  · intro h
    refine ⟨inner, ⟨le_rfl, ho⟩, ?_⟩
    by_contra n
    nlinarith [not_lt.1 n, mul_le_mul_of_nonneg_left (not_lt.1 n) (hi.le.trans ho)]

/-- "The hole has radius 10.345 on the outside." -/
theorem rod_10_through_58_60 : |(10 * 60 / 58 : ℝ) - 10.345| < 0.0005 := by norm_num [abs_lt]

end EightRules
