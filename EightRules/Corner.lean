import EightRules.Rules
import EightRules.Flat

/-!
# A real sheet

Two flat panels with a rip between them, at any turn, any thickness and any gap: the angle in parts.md. It has everything that the rules
need, so the proofs in `Rules.lean` are about real parts, and the rules give it the number on the page.
-/

open Set Real

namespace EightRules

/-- The sizes of it: half of the angle between the panels, the thickness, the gap, the length of the rip and the width of the panels. -/
structure Angle where
  half : ℝ
  T : ℝ
  gap : ℝ
  long : ℝ
  wide : ℝ
  half_pos : 0 < half
  half_le : half ≤ π / 2
  T_pos : 0 < T
  gap_pos : 0 < gap
  wide_enough : setback half T gap < wide

namespace Angle
variable (g : Angle)

def sign (c : Bool) : ℝ := if c then 1 else -1

abbrev Place := {p : Bool × ℝ × ℝ // p.2.1 ∈ Icc 0 g.long ∧ p.2.2 ∈ Icc 0 g.wide}

/-- The point of panel `c`, `z` along the rip, `x` back along the middle and `h` across it. -/
noncomputable def pt (c : Bool) (z x h : ℝ) : Space := !₂[(inPanel g.half (sign c) x h).1, (inPanel g.half (sign c) x h).2, z]

noncomputable def fiber (c : Bool) (z x : ℝ) : Fiber := ⟨g.pt c z x (-(g.T / 2)), !₂[sin g.half, -sign c * cos g.half, 0]⟩

/-- The two panels, not joined. -/
noncomputable def sheet : Sheet where
  T := g.T
  gap := g.gap
  limit := 0.02
  Spot := g.Place
  drawn s := g.fiber s.1.1 s.1.2.1 s.1.2.2
  linked s t := s.1.1 = t.1.1
  Bend := Empty
  turn := Empty.elim
  radius := Empty.elim
  round := Empty.elim
  Vertex := Empty
  bendAt := Empty.elim
  follows := Empty.elim
  role _ := .panel
  Rip := Unit
  Line := Icc 0 g.long
  rip _ := ()
  runs _ := none
  lapEnd _ := 0
  beside s l c x := s.1 = (c, l.1, x)
  onward _ _ _ := False
  tools := []
  lies _ B L := Moves B (fun s => (⟨s.1.2.2, s.1.2.1⟩ : ℂ)) L
  stretch _ _ _ := 0
  most _ _ _ := 0

theorem metal {c : Bool} {z x : ℝ} {P : Space} (h : P ∈ (g.fiber c z x).metal g.T) : ∃ h, |h| ≤ g.T / 2 ∧ P = g.pt c z x h := by
  obtain ⟨a, b, ha, hb, s, rfl⟩ := h
  have T := g.T_pos
  refine ⟨-(g.T / 2) + b * g.T, abs_le.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
  have a1 : a = 1 - b := by linarith
  subst a1
  ext i
  fin_cases i <;> simp [fiber, pt, inPanel] <;> ring

theorem inside_corner (c : Bool) (z x : ℝ) : g.pt c z x (g.T / 2) ∈ (g.fiber c z x).metal g.T := by
  have : g.pt c z x (g.T / 2) = (g.fiber c z x).foot + g.T • (g.fiber c z x).dir := by
    ext i
    fin_cases i <;> simp [fiber, pt, inPanel] <;> ring
  rw [this]
  exact right_mem_segment ℝ _ _

theorem dist_pt (c c' : Bool) (z z' x x' h h' : ℝ) :
    dist (g.pt c z x h) (g.pt c' z' x' h') =
      √(((inPanel g.half (sign c) x h).1 - (inPanel g.half (sign c') x' h').1) ^ 2 +
        ((inPanel g.half (sign c) x h).2 - (inPanel g.half (sign c') x' h').2) ^ 2 + (z - z') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [pt, Real.dist_eq, sq_abs]

/-- Metal of the two panels that is nearer than a gap is not both as far back as the setback. -/
theorem near_is_before {c : Bool} {z z' x x' : ℝ} (n : Near g.T g.gap (g.fiber c z x) (g.fiber (!c) z' x')) :
    min x x' < setback g.half g.T g.gap := by
  by_contra k
  obtain ⟨k1, k2⟩ := le_min_iff.1 (not_lt.1 k)
  obtain ⟨P, hP, Q, hQ, d⟩ := n
  obtain ⟨h, ah, rfl⟩ := g.metal hP
  obtain ⟨h', ah', rfl⟩ := g.metal hQ
  rw [dist_pt] at d
  have key : g.gap ≤ far (inPanel g.half (sign c) x h) (inPanel g.half (sign (!c)) x' h') := by
    cases c
    · have := setback_clears g.half_pos g.half_le ah' ah k2 k1
      unfold far at this ⊢
      simp only [sign, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      convert this using 2; ring
    · simpa [sign] using setback_clears g.half_pos g.half_le ah ah' k1 k2
  refine absurd (lt_of_le_of_lt (key.trans (sqrt_le_sqrt ?_)) d) (lt_irrefl _)
  nlinarith [sq_nonneg (z - z')]

/-- And at every place of the rip, any less far back, metal straight across is nearer than a gap. -/
theorem near_if_less {e : ℝ} (h : e < setback g.half g.T g.gap) :
    ∃ x, e < x ∧ 0 ≤ x ∧ x < g.wide ∧ ∀ z, Near g.T g.gap (g.fiber true z x) (g.fiber false z x) := by
  have s : 0 < sin g.half := sin_pos_of_pos_of_lt_pi g.half_pos (by linarith [g.half_le, pi_pos])
  have c : 0 ≤ cos g.half := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [g.half_pos, pi_pos]) g.half_le
  have low : setback g.half g.T 0 < setback g.half g.T g.gap := by
    unfold setback; exact div_lt_div_of_pos_right (by linarith [g.gap_pos]) s
  have low0 : 0 ≤ setback g.half g.T 0 := by
    unfold setback; exact div_nonneg (by nlinarith [g.T_pos]) s.le
  obtain ⟨x, h1, h2⟩ := exists_between (max_lt h low)
  obtain ⟨hx, hx0⟩ := max_lt_iff.1 h1
  have e1 : x = setback g.half g.T (2 * (x * sin g.half - g.T / 2 * cos g.half)) := by
    unfold setback; rw [eq_div_iff s.ne']; ring
  have pos : 0 ≤ 2 * (x * sin g.half - g.T / 2 * cos g.half) := by
    unfold setback at hx0; rw [div_lt_iff₀ s] at hx0; linarith
  have less : 2 * (x * sin g.half - g.T / 2 * cos g.half) < g.gap := by
    unfold setback at h2; rw [lt_div_iff₀ s] at h2; linarith
  refine ⟨x, hx, low0.trans hx0.le, h2.trans g.wide_enough, fun z => ⟨_, g.inside_corner true z x, _, g.inside_corner false z x, ?_⟩⟩
  have ex := setback_exact (T := g.T) g.half_pos g.half_le pos
  rw [← e1] at ex
  rw [dist_pt, sub_self, zero_pow two_ne_zero, add_zero]
  unfold far at ex
  simpa [sign] using ex.trans_lt less

theorem lub (l : Icc 0 g.long) : IsLUB (g.sheet.levels g.sheet.drawn l) (setback g.half g.T g.gap) := by
  constructor
  · rintro _ ⟨s, c, x, t, m, y, bs, bt, _, n, rfl⟩
    have bs : s.1 = (c, l.1, x) := bs
    have bt : t.1 = (!c, m.1, y) := bt
    have n : Near g.T g.gap (g.fiber s.1.1 s.1.2.1 s.1.2.2) (g.fiber t.1.1 t.1.2.1 t.1.2.2) := n
    rw [bs, bt] at n
    exact (g.near_is_before n).le
  · intro b hb
    refine le_of_forall_lt fun e he => ?_
    obtain ⟨x, h1, h2, h3, n⟩ := g.near_if_less he
    have : x ∈ g.sheet.levels g.sheet.drawn l :=
      ⟨⟨(true, l.1, x), l.2, h2, h3.le⟩, true, x, ⟨(false, l.1, x), l.2, h2, h3.le⟩, l, x, rfl, rfl, rfl, n l.1, by simp⟩
    exact h1.trans_le (hb this)

theorem form (a : Answer g.sheet) (h : a.Rule2) : a.form = g.sheet.drawn := funext fun s => (h s).1 rfl

/-- **Two flat panels have all that the rules need.** Nothing is assumed about them. -/
theorem sound : g.sheet.Sound where
  one_nearest := fun {_ b} => b.elim
  some_nearest _ := ⟨fun b => b.elim, fun v => v.elim⟩
  rips a h _ l := by
    show (g.sheet.levels a.form l).Nonempty ∧ _
    rw [g.form a h]
    exact ⟨(g.lub l).nonempty, (g.lub l).bddAbove⟩
  one_flat a _ s L L' h h' := by
    obtain ⟨p, q, n, e⟩ := Moves.between h.1 h'.1
    exact ⟨p, q, n, fun t ht => e t ht⟩

/-- **So it has one answer,** -/
theorem one_part : (∃ a : Answer g.sheet, ∀ i, a.Rule i) ∧ ∀ a b : Answer g.sheet, (∀ i, a.Rule i) → (∀ i, b.Rule i) → a.Same b :=
  ⟨Answer.an_answer g.sound, fun _ _ => Answer.one_answer g.sound⟩

/-- **and the rules stop both panels exactly where the page says,** all along the rip. -/
theorem stops (a : Answer g.sheet) (h2 : a.Rule2) (h3 : a.Rule3) (l : Icc 0 g.long) (c : Bool) :
    a.stop l c = setback g.half g.T g.gap := by
  have h : a.stop l true = a.stop l false ∧ IsLUB (g.sheet.levels a.form l) (a.stop l true) := h3 l
  rw [g.form a h2] at h
  have e := h.2.unique (g.lub l)
  cases c
  · rw [← h.1, e]
  · exact e

/-- The old wording gave this rip the same answer, and no other. -/
theorem old_wording_agrees (a : Answer g.sheet) (h2 : a.Rule2) (h3 : a.Rule3) (f : g.sheet.Line → ℝ) :
    Answer.OldRule3 g.sheet a.form f ↔ f = fun _ => setback g.half g.T g.gap := by
  have e : (fun l : g.sheet.Line => a.stop l true) = fun _ : g.sheet.Line => setback g.half g.T g.gap := funext fun l => g.stops a h2 h3 l true
  have s : 0 < sin g.half := sin_pos_of_pos_of_lt_pi g.half_pos (by linarith [g.half_le, pi_pos])
  have c : 0 ≤ cos g.half := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [g.half_pos, pi_pos]) g.half_le
  have pos : 0 ≤ setback g.half g.T g.gap := div_nonneg (by nlinarith [g.gap_pos, g.T_pos]) s.le
  have k := Answer.old_wording_straight_across h3 (fun _ => rfl) (fun l => pos.trans_eq (g.stops a h2 h3 l true).symm) (fun l b hb => by
    obtain ⟨x, h1, k2, k3, n⟩ := g.near_if_less (hb.trans_eq (g.stops a h2 h3 l true))
    refine ⟨⟨(true, l.1, x), l.2, k2, k3.le⟩, true, x, ⟨(false, l.1, x), l.2, k2, k3.le⟩, x, rfl, rfl, h1, h1, ?_⟩
    rw [g.form a h2]
    exact n l.1) f
  rw [e] at k
  exact k

end Angle

/-- The angle in parts.md: 90°, thickness 2, gap 1. Every answer that keeps the rules stops each panel 2.707 from the sharp edge. -/
theorem square_angle (g : Angle) (h : g.half = π / 4) (t : g.T = 2) (w : g.gap = 1) (a : Answer g.sheet) (r : ∀ i, a.Rule i)
    (l : Icc 0 g.long) (c : Bool) : |a.stop l c + g.T / 2 * (cos g.half / sin g.half) - 2.707| < 0.0005 := by
  rw [g.stops a (r 1) (r 2), h, t, w]
  exact square_rip_1

end EightRules
