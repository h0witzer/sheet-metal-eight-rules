import EightRules.Rules

/-!
# A gap is a least distance

A flat plate with a slit that turns a square corner. The line of the slit runs down and to the left from (0, 0). One panel is inside the
corner, the other one is around it. Both stop the same distance `d` back from the line.

* `straight_across`   to keep a gap `g` on the straight parts, `d` has to be at least half of it
* `opens_at_the_corner`   and then the panel around the corner is more than a gap away from the other one there: 1.207 of it at least

So no rule that stops both panels the same distance back can also promise exactly one gap everywhere. What such a rule can promise is in
`Rules.lean`: never less than a gap (`gap_kept`), and no farther back than that needs (`just_far_enough`), which makes it exact where the
rip is the farthest back (`exact_where_farthest`).
-/

open Real

namespace EightRules

/-- How far apart two places on the plate are. -/
noncomputable def apart (p q : ℝ × ℝ) : ℝ := √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- The line of the slit. -/
def slit : Set (ℝ × ℝ) := {p | (p.1 = 0 ∧ p.2 ≤ 0) ∨ (p.2 = 0 ∧ p.1 ≤ 0)}

/-- Both panels, `d` back from the line. -/
def inner (d : ℝ) : Set (ℝ × ℝ) := {p | p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ ∀ q ∈ slit, d ≤ apart p q}
def outer (d : ℝ) : Set (ℝ × ℝ) := {p | (0 ≤ p.1 ∨ 0 ≤ p.2) ∧ ∀ q ∈ slit, d ≤ apart p q}

theorem apart_ge {p q : ℝ × ℝ} {e : ℝ} (h : e ^ 2 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) : e ≤ apart p q := le_sqrt_of_sq_le h

theorem in_inner {d : ℝ} (hd : 0 ≤ d) : ((-d, -d - 1) : ℝ × ℝ) ∈ inner d := by
  refine ⟨by simpa using hd, by dsimp; linarith, fun q hq => apart_ge ?_⟩
  dsimp only
  rcases hq with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [sq_nonneg (-d - 1 - q.2), show (-d - 0) ^ 2 = d ^ 2 by ring]
  · linarith [sq_nonneg (-d - q.1), show (-d - 1 - 0) ^ 2 = d ^ 2 + 2 * d + 1 by ring]

theorem in_outer {d : ℝ} (hd : 0 ≤ d) : ((d, -d - 1) : ℝ × ℝ) ∈ outer d := by
  refine ⟨Or.inl hd, fun q hq => apart_ge ?_⟩
  dsimp only
  rcases hq with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [sq_nonneg (-d - 1 - q.2), show (d - 0) ^ 2 = d ^ 2 by ring]
  · linarith [sq_nonneg (d - q.1), show (-d - 1 - 0) ^ 2 = d ^ 2 + 2 * d + 1 by ring]

/-- **To keep the gap on the straight parts, each side stops at least half a gap back.** -/
theorem straight_across {d g : ℝ} (hd : 0 ≤ d) (keeps : ∀ p ∈ inner d, ∀ q ∈ outer d, g ≤ apart p q) : g ≤ 2 * d := by
  have h := keeps _ (in_inner hd) _ (in_outer hd)
  have e : apart (-d, -d - 1) (d, -d - 1) = 2 * d := by
    unfold apart
    rw [show ((-d : ℝ) - d) ^ 2 + (-d - 1 - (-d - 1)) ^ 2 = (2 * d) ^ 2 by ring]
    exact sqrt_sq (by linarith)
  exact e ▸ h

theorem inner_back {d : ℝ} {p : ℝ × ℝ} (h : p ∈ inner d) : p.1 ≤ -d ∧ p.2 ≤ -d := by
  obtain ⟨h1, h2, k⟩ := h
  have a := k (0, p.2) (Or.inl ⟨rfl, h2⟩)
  have b := k (p.1, 0) (Or.inr ⟨rfl, h1⟩)
  unfold apart at a b
  simp only [sub_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add, sqrt_sq_eq_abs] at a b
  rw [abs_of_nonpos h1] at a
  rw [abs_of_nonpos h2] at b
  constructor <;> linarith

/-- The place of the outer panel's rim that is square to the corner. -/
noncomputable def bend (d : ℝ) : ℝ × ℝ := (d / √2, d / √2)

theorem bend_on_the_rim {d : ℝ} (hd : 0 ≤ d) : bend d ∈ outer d ∧ apart (bend d) (0, 0) = d := by
  obtain ⟨u, hu⟩ : ∃ u, u = d / √2 := ⟨_, rfl⟩
  have e : u ^ 2 = d ^ 2 / 2 := by rw [hu, div_pow, sq_sqrt (by norm_num)]
  have n : 0 ≤ u := by rw [hu]; positivity
  unfold bend
  rw [← hu]
  refine ⟨⟨Or.inl n, fun q hq => apart_ge ?_⟩, ?_⟩
  · dsimp only
    rcases hq with ⟨h, k⟩ | ⟨h, k⟩ <;> rw [h]
    · linarith [mul_nonneg n (neg_nonneg.2 k), sq_nonneg q.2, show (u - 0) ^ 2 + (u - q.2) ^ 2 = 2 * u ^ 2 + 2 * (u * -q.2) + q.2 ^ 2 by ring]
    · linarith [mul_nonneg n (neg_nonneg.2 k), sq_nonneg q.1, show (u - q.1) ^ 2 + (u - 0) ^ 2 = 2 * u ^ 2 + 2 * (u * -q.1) + q.1 ^ 2 by ring]
  · unfold apart
    dsimp only
    rw [show (u - 0) ^ 2 + (u - 0) ^ 2 = d ^ 2 by linarith [show (u - 0) ^ 2 + (u - 0) ^ 2 = 2 * u ^ 2 by ring]]
    exact sqrt_sq hd

/-- **But then the gap is wider at the corner,** whatever distance was chosen: seen from the outer panel it is more than 1.207 gaps. -/
theorem opens_at_the_corner {d g : ℝ} (hd : 0 ≤ d) (hg : 0 < g) (keeps : ∀ p ∈ inner d, ∀ q ∈ outer d, g ≤ apart p q) :
    ∀ p ∈ inner d, 1.207 * g < apart p (bend d) := by
  intro p hp
  obtain ⟨p1, p2⟩ := inner_back hp
  have w := straight_across hd keeps
  have s : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have s0 : 0 < √2 := by positivity
  have lo : (1.4141 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have dp : 0 < d := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = d / √2 := ⟨_, rfl⟩
  have us : u * √2 = d := by rw [hu]; field_simp
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have u2 : 2 * u = √2 * d := by rw [← us]; linear_combination -u * s
  have big : 1.207 * g < (1 + √2) * d := by
    have := mul_lt_mul_of_pos_right (show (2.414 : ℝ) < 1 + √2 by linarith) dp
    linarith
  refine big.trans_le (apart_ge ?_)
  unfold bend
  rw [← hu]
  dsimp only
  have a : (d + u) ^ 2 ≤ (p.1 - u) ^ 2 := by rw [← sub_sq_comm]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have b : (d + u) ^ 2 ≤ (p.2 - u) ^ 2 := by rw [← sub_sq_comm]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have c : ((1 + √2) * d) ^ 2 = 2 * (d + u) ^ 2 := by
    have : d + u = (1 + √2) * u := by rw [← us]; ring
    rw [this]
    have t : (√2 * d) ^ 2 = 2 * d ^ 2 := by rw [mul_pow, sq_sqrt (by norm_num)]
    have v : 4 * u ^ 2 = 2 * d ^ 2 := by rw [← t, ← u2]; ring
    linear_combination (-(1 + √2) ^ 2 / 2) * v
  linarith

/-- So exactly one gap from both panels everywhere, and both the same distance back, cannot both be had. -/
theorem not_exact_everywhere {d g : ℝ} (hd : 0 ≤ d) (hg : 0 < g) (keeps : ∀ p ∈ inner d, ∀ q ∈ outer d, g ≤ apart p q) :
    ∃ q ∈ outer d, ∀ p ∈ inner d, apart p q ≠ g :=
  ⟨bend d, (bend_on_the_rim hd).1, fun p hp e => by
    have := opens_at_the_corner hd hg keeps p hp
    rw [e] at this
    linarith⟩

/-- **Where a rip is the farthest back, it is exactly one gap wide.** For any amount `e`, however small, there is metal of the two sides
that is nearer than a gap and less than `e` in front of the two rims. -/
theorem Answer.exact_where_farthest {d : Sheet} {a : Answer d} (h : a.Rule3) (l : d.Line) (n : d.runs (d.rip l) = none)
    (farthest : ∀ m, d.rip m = d.rip l → a.stop m true ≤ a.stop l true) {e : ℝ} (he : 0 < e) :
    ∃ s c x t m y, d.beside s l c x ∧ d.beside t m (!c) y ∧ d.rip m = d.rip l ∧ a.stop l true - x < e ∧ a.stop m true - y < e ∧
      Near d.T d.gap (a.form s) (a.form t) := by
  obtain ⟨s, c, x, t, m, y, bs, bt, r, hx, hy, near⟩ := Answer.just_far_enough h l n (sub_lt_self _ he)
  exact ⟨s, c, x, t, m, y, bs, bt, r, by linarith, by linarith [farthest m r], near⟩

end EightRules
