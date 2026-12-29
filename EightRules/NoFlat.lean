import EightRules.Surface
import EightRules.Flat

/-!
# A part with no flat

A closed tube. The rules make it, and do not refuse it, and it has no flat. So a part cannot come from its flat: an engine that starts from a flat
has nothing to start from here. The surface is enough.
-/

open Set Real Relation Filter Topology

namespace EightRules

structure Tube where
  T : ℝ
  radius : ℝ
  long : ℝ
  T_pos : 0 < T
  radius_pos : 0 < radius
  long_nonneg : 0 ≤ long

namespace Tube
variable (g : Tube)

noncomputable def e (i : Fin 3) : Space := EuclideanSpace.single i 1
theorem e_one : Orthonormal ℝ e := EuclideanSpace.orthonormal_single

noncomputable def at_ (m θ y : ℝ) : Space := m • turnTo e θ + y • e 2

theorem dist_at (m k θ φ y z : ℝ) : dist (at_ m θ y) (at_ k φ z) ^ 2 = (m - k) ^ 2 + 2 * (m * k) * (1 - cos (θ - φ)) + (y - z) ^ 2 := by
  have o : (inner ℝ (m • turnTo e θ - k • turnTo e φ) ((y - z) • e 2) : ℝ) = 0 := by
    simp only [inner_sub_left, inner_smul_left, inner_smul_right, turnTo_square e_one, mul_zero, sub_zero]
  rw [dist_eq_norm, show at_ m θ y - at_ k φ z = (m • turnTo e θ - k • turnTo e φ) + (y - z) • e 2 by unfold at_; module,
    norm_add_sq_real, o, norm_sub_sq_real, inner_smul_left, inner_smul_right, turnTo_inner e_one, norm_smul, norm_smul, norm_smul, turnTo_one e_one,
    turnTo_one e_one, e_one.1 2]
  simp only [Real.norm_eq_abs, mul_one, sq_abs, conj_trivial]
  ring

/-- Metal that is nearer than 0.01 belongs to places this near on the surface. The metal is connected there. -/
noncomputable def beside : ℝ := 0.01 * ((g.radius + g.T) / g.radius)

/-- How far it is around the tube for each radian, at the depth of Rule 7. -/
noncomputable def layer : ℝ := g.radius + K g.radius g.T * g.T

/-- The tube, stored on its outside. A place is an angle and a height. After a full turn, the same place comes again. `lies` asks only two things
of a flat: a place has one position on it, and along a line around the tube, it keeps the length. Rule 7 asks more than that. -/
noncomputable def sheet : Sheet where
  T := g.T
  gap := 1
  limit := 0.02
  Spot := ℝ × Icc 0 g.long
  drawn s := ⟨at_ (g.radius + g.T) s.1 s.2, -turnTo e s.1⟩
  linked s t := dist (at_ (g.radius + g.T) s.1 s.2) (at_ (g.radius + g.T) t.1 t.2) ≤ g.beside
  Bend := Empty
  turn := Empty.elim
  radius := Empty.elim
  round := Empty.elim
  Vertex := Empty
  bendAt := Empty.elim
  follows := Empty.elim
  role _ := .panel
  Rip := Empty
  Line := Empty
  rip := Empty.elim
  runs := Empty.elim
  lapEnd := Empty.elim
  beside _ l := l.elim
  onward _ r := r.elim
  tools := []
  lies _ B L := (∀ θ y, (θ, y) ∈ B → (θ + 2 * π, y) ∈ B → L (θ + 2 * π, y) = L (θ, y)) ∧
    ∀ θ y, (θ, y) ∈ B → ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ᶠ φ in 𝓝 θ, (φ, y) ∈ B → L (φ, y) = a * ((g.layer * φ : ℝ) : ℂ) + b
  stretch _ _ _ := 0
  most _ _ _ := 0

theorem shaped : g.sheet.Shaped where
  one_nearest := fun {_ b} => b.elim
  some_nearest _ := ⟨fun b => b.elim, fun v => v.elim⟩
  rips _ _ _ l := l.elim

variable {g}

theorem drawn_metal (s : ℝ × Icc 0 g.long) {P : Space} (hP : P ∈ (g.sheet.drawn s).metal g.T) :
    ∃ m ∈ Icc g.radius (g.radius + g.T), P = at_ m s.1 s.2 := by
  obtain ⟨m, n, hm, hn, k, rfl⟩ := hP
  have m1 : m = 1 - n := by linarith
  subst m1
  have T := g.T_pos
  refine ⟨g.radius + g.T - n * g.T, ⟨by nlinarith, by nlinarith⟩, ?_⟩
  simp only [sheet, at_]; module

/-- Where metal is nearer than 0.01, the metal goes on from one place to the other. -/
theorem near_is_linked (s t : ℝ × Icc 0 g.long) (n : Near g.T 0.01 (g.sheet.drawn s) (g.sheet.drawn t)) : g.sheet.linked s t := by
  have R := g.radius_pos
  have T := g.T_pos
  obtain ⟨P, hP, Q, hQ, d⟩ := n
  obtain ⟨m, hm, rfl⟩ := drawn_metal s hP
  obtain ⟨k, hk, rfl⟩ := drawn_metal t hQ
  have q : 1 ≤ (g.radius + g.T) / g.radius := by rw [le_div_iff₀ R]; linarith
  have near := dist_at m k s.1 t.1 s.2 t.2
  have foot := dist_at (g.radius + g.T) (g.radius + g.T) s.1 t.1 s.2 t.2
  have c : 0 ≤ 1 - cos (s.1 - t.1) := by linarith [cos_le_one (s.1 - t.1)]
  have mk : g.radius * g.radius ≤ m * k := mul_le_mul hm.1 hk.1 R.le (R.le.trans hm.1)
  have big : dist (at_ (g.radius + g.T) s.1 s.2) (at_ (g.radius + g.T) t.1 t.2) ^ 2 ≤ ((g.radius + g.T) / g.radius * dist (at_ m s.1 s.2) (at_ k t.1 t.2)) ^ 2 := by
    rw [mul_pow, near, foot, sub_self]
    have e : (g.radius + g.T) * (g.radius + g.T) = ((g.radius + g.T) / g.radius) ^ 2 * (g.radius * g.radius) := by field_simp
    have q2 : 1 ≤ ((g.radius + g.T) / g.radius) ^ 2 := one_le_pow₀ q
    rw [e]
    have q0 : 0 ≤ ((g.radius + g.T) / g.radius) ^ 2 := by positivity
    have a1 : ((g.radius + g.T) / g.radius) ^ 2 * (g.radius * g.radius) * (1 - cos (s.1 - t.1)) ≤ ((g.radius + g.T) / g.radius) ^ 2 * (m * k) * (1 - cos (s.1 - t.1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mk q0) c
    have a2 := mul_le_mul_of_nonneg_right q2 (sq_nonneg ((s.2 : ℝ) - t.2))
    have a3 := mul_nonneg q0 (sq_nonneg (m - k))
    nlinarith
  have q1 : 0 ≤ (g.radius + g.T) / g.radius := by linarith
  have le := le_of_sq_le_sq big (mul_nonneg q1 dist_nonneg)
  refine le.trans ?_
  unfold beside
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right d.le q1

variable {a : Answer g.sheet}

theorem all_left (h : a.Rule5) (s : ℝ × Icc 0 g.long) : s ∈ a.left := by
  refine ⟨?_, ?_⟩
  · rintro (⟨l, _⟩ | ⟨_, _, _, l, _⟩) <;> exact l.elim
  · rw [h]
    rintro ⟨_, u, hu, _⟩
    exact absurd hu List.not_mem_nil

theorem metal (h : a.Rule2) (s : ℝ × Icc 0 g.long) {P : Space} (hP : P ∈ (a.form s).metal g.T) :
    ∃ m ∈ Icc g.radius (g.radius + g.T), P = at_ m s.1 s.2 := by
  rw [(h s).1 rfl] at hP
  exact drawn_metal s hP

/-- **The rules make the tube.** -/
theorem is_made (h : ∀ i, a.Rule i) : ¬ a.refused := by
  intro r
  rcases ((show a.Rule6 from h 5) : a.refused ↔ _).1 r with k | ⟨s, _, t, _, n, P, hP, Q, hQ, d⟩
  · have := all_left (h 4) ((0 : ℝ), (⟨0, le_rfl, g.long_nonneg⟩ : Icc 0 g.long))
    rw [k] at this; exact this
  · refine n (near_is_linked s t ⟨P, ?_, Q, ?_, d⟩)
    · rwa [← (h 1 s).1 rfl]
    · rwa [← (h 1 t).1 rfl]

/-- It is one body. -/
theorem one_body (h : a.Rule5) (y : Icc 0 g.long) (θ φ : ℝ) : a.Body (θ, y) (φ, y) := by
  have R := g.radius_pos
  have T := g.T_pos
  have small : 0 < g.beside := by unfold beside; positivity
  -- one short step
  have step : ∀ θ φ : ℝ, (g.radius + g.T) * |θ - φ| ≤ g.beside → a.Body (θ, y) (φ, y) := by
    intro θ φ k
    refine .single ⟨all_left h _, le_trans ?_ k⟩
    refine le_of_sq_le_sq ?_ (by positivity)
    dsimp only
    rw [dist_at, mul_pow, sq_abs]
    have := one_sub_sq_div_two_le_cos (x := θ - φ)
    nlinarith [mul_nonneg (sq_nonneg (g.radius + g.T)) (show 0 ≤ cos (θ - φ) - (1 - (θ - φ) ^ 2 / 2) by linarith)]
  obtain ⟨n, hn⟩ := exists_nat_gt ((g.radius + g.T) * |θ - φ| / g.beside)
  have n0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have walk : ∀ i : ℕ, a.Body (θ, y) (θ + i * ((φ - θ) / n), y) := by
    intro i
    induction i with
    | zero => simp only [Nat.cast_zero, zero_mul, add_zero]; exact .refl
    | succ i ih =>
      refine ih.trans (step _ _ ?_)
      rw [show θ + i * ((φ - θ) / n) - (θ + ((i + 1 : ℕ) : ℝ) * ((φ - θ) / n)) = (θ - φ) / n by push_cast; ring, abs_div, abs_of_pos n0,
        ← mul_div_assoc, div_le_iff₀ n0]
      rw [div_lt_iff₀ small] at hn
      linarith
  have e : θ + n * ((φ - θ) / n) = φ := by field_simp; ring
  exact e ▸ walk n

/-- **And it has no flat.** -/
theorem no_flat (h : ∀ i, a.Rule i) (s : ℝ × Icc 0 g.long) (L : ℝ × Icc 0 g.long → ℂ) : ¬ a.Flat s L := by
  rintro ⟨⟨back, loc⟩, _⟩
  have lay : 0 < g.layer := by
    unfold layer
    have := mul_nonneg (K_nonneg g.radius g.T) g.T_pos.le
    linarith [g.radius_pos]
  have inB : ∀ φ, (φ, s.2) ∈ {t | a.Body s t} := fun φ => one_body (h 4) s.2 s.1 φ
  refine closed_tube_has_no_flat (around := g.layer * (2 * π)) (by positivity) ⟨fun t => L (t / g.layer, s.2), fun t => ?_, fun t => ?_⟩
  · have e : (t + g.layer * (2 * π)) / g.layer = t / g.layer + 2 * π := by field_simp
    dsimp only
    rw [e]; exact back _ _ (inB _) (inB _)
  · obtain ⟨u, v, n, k⟩ := loc (t / g.layer) s.2 (inB _)
    refine ⟨u, v, n, ?_⟩
    have c : Tendsto (fun x : ℝ => x / g.layer) (𝓝 t) (𝓝 (t / g.layer)) := (continuous_id.div_const _).tendsto t
    filter_upwards [c.eventually k] with x hx
    rw [hx (inB _), show g.layer * (x / g.layer) = x by field_simp]

/-- **A closed tube is a part, and it has no flat.** Every engine that keeps the rules makes it, makes the same solid, and gives no flat. -/
theorem is_a_part (g : Tube) : (∃ a : Answer g.sheet, ∀ i, a.Rule i) ∧
    (∀ a : Answer g.sheet, (∀ i, a.Rule i) → ¬ a.refused ∧ a.solid.Nonempty ∧ ∀ s, a.flat s = none) ∧
    ∀ a b : Answer g.sheet, (∀ i, a.Rule i) → (∀ i, b.Rule i) → a.Same b := by
  refine ⟨Answer.made g.shaped, fun a h => ⟨is_made h, ?_, fun s => ?_⟩, fun a b ha hb =>
    Answer.one_answer (Answer.one_answer_with_no_flat g.shaped fun a h s L => no_flat h s L) ha hb⟩
  · have o := all_left (h 4) ((0 : ℝ), (⟨0, le_rfl, g.long_nonneg⟩ : Icc 0 g.long))
    rw [show a.solid = _ from h 0]
    exact ⟨_, subset_closure (mem_iUnion₂.2 ⟨_, o, left_mem_segment ℝ _ _⟩)⟩
  · have k := (show a.Rule7 from h 6) s (all_left (h 4) s)
    cases e : a.flat s with
    | none => rfl
    | some L => simp only [e] at k; exact absurd k (no_flat h s L)

end Tube

end EightRules
