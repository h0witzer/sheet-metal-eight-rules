import EightRules.Surface

/-!
# A flange along a curved edge

A flange on the rim of a tube, to the outside or to the inside, at any turn less than 180°: the bend goes along a circle, and the flange is a flat
ring or a cone. Nothing about it is assumed, and it has one solid. Nothing here says what its flat is, or if it has one.
-/

open Set Real

namespace EightRules

structure Rim where
  T : ℝ
  gap : ℝ
  limit : ℝ
  /-- The radius of the tube on its stored side, the inside radius of the bend, and the turn. -/
  tube : ℝ
  radius : ℝ
  turn : ℝ
  turn_pos : 0 < turn
  turn_lt : turn < π
  /-- The radius of the bend on the stored side, and whether the fibers go out from the ball's center (1) or in (-1). -/
  size : ℝ
  side : ℝ
  size_pos : 0 < size
  stored : (side = 1 ∧ size = radius) ∨ (side = -1 ∧ size = radius + T)
  /-- To the outside of the tube (1), or to its inside (-1). -/
  way : ℝ
  way_is : way = 1 ∨ way = -1
  /-- To the inside, the ball and the start line of the flange are not past the middle of the tube. -/
  tube_pos : 0 < tube
  room : way = -1 → size < tube ∧ size * (1 - cos turn) < tube
  /-- The tube and the flange, each from its start line. -/
  long : ℝ
  wide : ℝ

namespace Rim
variable (g : Rim)

noncomputable def e (i : Fin 3) : Space := EuclideanSpace.single i 1
theorem e_one : Orthonormal ℝ e := EuclideanSpace.orthonormal_single

/-- The radius of the circle that the ball's center goes along. -/
def ring : ℝ := g.tube + g.way * g.size

/-- In the section at `θ`: straight out from the ball's center, `α` around the bend from the tube, and the direction around the bend there. -/
noncomputable def out (θ α : ℝ) : Space := (-g.way * cos α) • turnTo e θ + sin α • e 2
noncomputable def ahead (θ α : ℝ) : Space := (g.way * sin α) • turnTo e θ + cos α • e 2

/-- `x` on from the place where the ball touches at `α`. -/
noncomputable def place (θ α x : ℝ) : Space := g.ring • turnTo e θ + (g.size • g.out θ α + x • g.ahead θ α)

/-- A place on the metal: at an angle around the tube, and a distance from a start line. -/
inductive Spot
  | tube (θ : ℝ) (x : Icc 0 g.long)
  | tubeStrip (θ : ℝ) (x : Icc 0 (stripWidth g.size g.turn))
  | flangeStrip (θ : ℝ) (x : Icc 0 (stripWidth g.size g.turn))
  | flange (θ : ℝ) (x : Icc 0 g.wide)

noncomputable def drawn : g.Spot → Fiber
  | .tube θ x => ⟨g.place θ 0 (-x), g.side • g.out θ 0⟩
  | .tubeStrip θ x => ⟨g.place θ 0 x, g.side • g.out θ 0⟩
  | .flangeStrip θ x => ⟨g.place θ g.turn (-x), g.side • g.out θ g.turn⟩
  | .flange θ x => ⟨g.place θ g.turn x, g.side • g.out θ g.turn⟩

/-- The sheet, with any answer to what a flat of it is. -/
noncomputable def sheet (linked : g.Spot → g.Spot → Prop) (tools : List (Set Space)) (flat : Laid Unit g.Spot) : Sheet where
  T := g.T
  gap := g.gap
  limit := g.limit
  Spot := g.Spot
  drawn := g.drawn
  linked := linked
  Bend := Unit
  turn _ := g.turn
  radius _ := g.radius
  round _ := rolled (fun θ : ℝ => g.ring • turnTo e θ) (fun θ => {v | (inner ℝ v (turnTo e (θ + π / 2)) : ℝ) = 0}) g.size g.side
  Vertex := Empty
  bendAt := Empty.elim
  follows := Empty.elim
  role
    | .tube _ _ | .flange _ _ => .panel
    | .tubeStrip _ _ | .flangeStrip _ _ => .strip ()
  Rip := Empty
  Line := Empty
  rip := Empty.elim
  runs := Empty.elim
  lapEnd := Empty.elim
  beside _ l := l.elim
  onward _ r := r.elim
  tools := tools
  lies := flat.lies
  stretch := flat.stretch
  most := flat.most

theorem way_sq : g.way * g.way = 1 := by rcases g.way_is with h | h <;> rw [h] <;> norm_num

theorem ring_pos : 0 < g.ring := by
  unfold ring
  rcases g.way_is with h | h
  · rw [h]; linarith [g.tube_pos, g.size_pos]
  · rw [h]; linarith [(g.room h).1]

theorem from_center (θ α x : ℝ) : ‖g.size • g.out θ α + x • g.ahead θ α‖ ^ 2 = g.size ^ 2 + x ^ 2 := by
  have w := g.way_sq
  have t := sin_sq_add_cos_sq α
  have form : g.size • g.out θ α + x • g.ahead θ α =
      (g.way * (x * sin α - g.size * cos α)) • turnTo e θ + (g.size * sin α + x * cos α) • e 2 := by
    unfold out ahead; module
  rw [form, norm_add_sq_real, inner_smul_left, inner_smul_right, turnTo_square e_one, norm_smul, norm_smul, turnTo_one e_one, e_one.1]
  simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero]
  linear_combination (x * sin α - g.size * cos α) ^ 2 * w + (g.size ^ 2 + x ^ 2) * t

/-- The ball touches the two panels only at their start lines, and each place of a strip has one nearest place of its center. -/
theorem fits (θ α x : ℝ) (m : 0 < g.ring + g.way * (x * sin α - g.size * cos α)) :
    ∃ (v : Space) (ρ : ℝ), ‖v‖ = 1 ∧ (inner ℝ v (turnTo e (θ + π / 2)) : ℝ) = 0 ∧ g.size ≤ ρ ∧ g.place θ α x = g.ring • turnTo e θ + ρ • v ∧
      ∀ φ : ℝ, g.ring • turnTo e φ ≠ g.ring • turnTo e θ → ρ < dist (g.place θ α x) (g.ring • turnTo e φ) := by
  obtain ⟨V, hV⟩ : ∃ V, V = g.size • g.out θ α + x • g.ahead θ α := ⟨_, rfl⟩
  have n := g.from_center θ α x
  rw [← hV] at n
  have s := g.size_pos
  have big : g.size ≤ ‖V‖ := le_of_sq_le_sq (by rw [n]; nlinarith [sq_nonneg x]) (norm_nonneg V)
  have pos : 0 < ‖V‖ := s.trans_le big
  have form : g.place θ α x = (0 : Space) + (g.ring + g.way * (x * sin α - g.size * cos α)) • turnTo e θ + (g.size * sin α + x * cos α) • e 2 := by
    unfold place out ahead; module
  have square : (inner ℝ V (turnTo e (θ + π / 2)) : ℝ) = 0 := by
    have a : (inner ℝ (turnTo e θ) (turnTo e (θ + π / 2)) : ℝ) = 0 := by
      rw [turnTo_inner e_one, show θ - (θ + π / 2) = -(π / 2) by ring, cos_neg, cos_pi_div_two]
    have b : (inner ℝ (e 2) (turnTo e (θ + π / 2)) : ℝ) = 0 := by rw [real_inner_comm]; exact turnTo_square e_one _
    rw [hV]
    simp only [out, ahead, inner_add_left, inner_smul_left, a, b, mul_zero, add_zero]
  refine ⟨‖V‖⁻¹ • V, ‖V‖, ?_, ?_, big, ?_, fun φ ne => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ pos.ne']
  · rw [inner_smul_left, square, mul_zero]
  · rw [smul_smul, mul_inv_cancel₀ pos.ne', one_smul, hV]; rfl
  · have k := nearest_on_circle e_one 0 g.ring_pos m (g.size * sin α + x * cos α) θ φ (by simpa using ne)
    rw [← form, zero_add, zero_add] at k
    refine lt_of_eq_of_lt ?_ k
    rw [dist_eq_norm, hV]; congr 1; unfold place; abel

/-- **A flange along a curved edge has all that the rules need for its solid.** -/
noncomputable def is_rolled (linked : g.Spot → g.Spot → Prop) (tools : List (Set Space)) (flat : Laid Unit g.Spot) : (g.sheet linked tools flat).Rolled where
  Along _ := ℝ
  axis _ θ := g.ring • turnTo e θ
  across _ θ := {v | (inner ℝ v (turnTo e (θ + π / 2)) : ℝ) = 0}
  size _ := g.size
  side _ := g.side
  size_pos _ := g.size_pos
  round _ := rfl
  ends l := l.elim
  come_together _ _ _ l := l.elim
  fits := by
    have s := g.size_pos
    have half : 0 < cos (g.turn / 2) := cos_pos_of_mem_Ioo ⟨by linarith [g.turn_pos, pi_pos], by linarith [g.turn_lt]⟩
    have sn : 0 ≤ sin g.turn := sin_nonneg_of_nonneg_of_le_pi g.turn_pos.le g.turn_lt.le
    rintro b s (h | ⟨v, _⟩)
    swap
    · exact v.elim
    rcases s with ⟨θ, x⟩ | ⟨θ, x⟩ | ⟨θ, x⟩ | ⟨θ, x⟩
    · cases h
    · obtain ⟨v, ρ, a, b, c, d, e⟩ := g.fits θ 0 x (by
        rw [sin_zero, cos_zero]; unfold ring; linarith [g.tube_pos])
      exact ⟨θ, v, ρ, a, b, c, d, e⟩
    swap
    · cases h
    · obtain ⟨v, ρ, a, b, c, d, e⟩ := g.fits θ g.turn (-x) (by
        have x0 : 0 ≤ (x : ℝ) := x.2.1
        have x1 : (x : ℝ) * sin g.turn ≤ g.size * (1 - cos g.turn) := by
          have k : (x : ℝ) ≤ g.size * tan (g.turn / 2) := x.2.2
          have t : tan (g.turn / 2) * sin g.turn = 1 - cos g.turn := by
            have e1 : sin g.turn = 2 * sin (g.turn / 2) * cos (g.turn / 2) := by rw [← sin_two_mul]; ring_nf
            have e2 : cos g.turn = 1 - 2 * sin (g.turn / 2) ^ 2 := by
              have := cos_two_mul (g.turn / 2)
              rw [show 2 * (g.turn / 2) = g.turn by ring] at this
              linarith [sin_sq_add_cos_sq (g.turn / 2)]
            rw [e1, e2, tan_eq_sin_div_cos]; field_simp; ring
          calc (x : ℝ) * sin g.turn ≤ g.size * tan (g.turn / 2) * sin g.turn := mul_le_mul_of_nonneg_right k sn
            _ = g.size * (1 - cos g.turn) := by rw [mul_assoc, t]
        unfold ring
        rcases g.way_is with h | h
        · rw [h]; nlinarith [g.tube_pos]
        · rw [h]; nlinarith [(g.room h).2, mul_nonneg x0 sn])
      exact ⟨θ, v, ρ, a, b, c, d, e⟩

/-- **So any two engines that keep the rules make the same one,** with any cuts, and whatever they say about its flat. -/
theorem one_solid (linked : g.Spot → g.Spot → Prop) (tools : List (Set Space)) (flat : Laid Unit g.Spot) :
    (∃ a : Answer (g.sheet linked tools flat), ∀ i, a.Rule i) ∧
    ∀ a b : Answer (g.sheet linked tools flat), (∀ i, a.Rule i) → (∀ i, b.Rule i) → a.solid = b.solid ∧ (a.refused ↔ b.refused) :=
  Answer.one_solid (g.is_rolled linked tools flat).shaped

/-- **All the metal of the bend is between its inside radius and one thickness more** from the circle in its middle, all the way around. -/
theorem in_the_round {linked : g.Spot → g.Spot → Prop} {tools : List (Set Space)} {flat : Laid Unit g.Spot} {a : Answer (g.sheet linked tools flat)}
    (hT : 0 ≤ g.T) (h : a.Rule2) {s : g.Spot} (r : (g.sheet linked tools flat).role s = .strip ()) {P : Space} (hP : P ∈ (a.form s).metal g.T) :
    ∃ (θ : ℝ) (v : Space), ‖v‖ = 1 ∧ ∃ ρ ∈ Icc g.radius (g.radius + g.T), P = g.ring • turnTo e θ + ρ • v := by
  obtain ⟨θ, v, _, hv, _, f⟩ := (g.is_rolled linked tools flat).goes (.inl r) ((h s).2 () r)
  rw [f] at hP
  obtain ⟨m, n, hm, hn, k, rfl⟩ := hP
  have m1 : m = 1 - n := by linarith
  subst m1
  refine ⟨θ, v, hv, ?_⟩
  change ∃ ρ ∈ Icc g.radius (g.radius + g.T), (1 - n) • (g.ring • turnTo e θ + g.size • v) + n • (g.ring • turnTo e θ + g.size • v + g.T • g.side • v) = _
  rcases g.stored with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨g.radius + n * g.T, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [h1, h2]; module
  · refine ⟨g.radius + g.T - n * g.T, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [h1, h2]; module

end Rim

end EightRules
