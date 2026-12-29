import EightRules.Surface
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# A ball, in however many pieces

Cutting a part into pieces and laying each one flat helps with a tube. It does not help with a ball.

* `no_piece_of_a_ball`   no piece of a ball lies flat with its true lengths, however small it is
* `however_it_is_cut`    into however many pieces a ball or a dome is cut, one of them cannot be laid like that
* `ball_is_a_part`       the ball is a part by the rules: they make it, and it is the full shell
-/

open Set Real

namespace EightRules

section ball
variable {e : Fin 3 → Space} (h : Orthonormal ℝ e)

/-- How far it is between two points of a ball of radius 1, along the ball. -/
noncomputable def along (p q : Space) : ℝ := InnerProductGeometry.angle p q

theorem along_is {p q : Space} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : along p q = arccos (inner ℝ p q) := by
  unfold along InnerProductGeometry.angle; rw [hp, hq]; norm_num

/-- The point at a distance `t` from the third direction, toward `v`. -/
noncomputable def from_top (e : Fin 3 → Space) (v : Space) (t : ℝ) : Space := cos t • e 2 + sin t • v

/-- Four points at one distance `t`: the top, one on each side of it, and one square to them. On a plane the last one is `√2 * t` from the two sides. -/
theorem one_distance {n a b c : ℂ} {ρ t d : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (hd : 0 ≤ d) (na : ‖a - n‖ = ρ * t) (nb : ‖b - n‖ = ρ * t)
    (nc : ‖c - n‖ = ρ * t) (ab : ‖a - b‖ = ρ * (2 * t)) (ac : ‖a - c‖ = ρ * d) (bc : ‖b - c‖ = ρ * d) : d = √2 * t := by
  have p := parallelogram_law_with_norm ℝ (a - n) (b - n)
  rw [show a - n - (b - n) = a - b by ring, na, nb, ab] at p
  have z : a - n + (b - n) = 0 := by
    rw [← norm_eq_zero]; exact mul_self_eq_zero.1 (by linarith)
  have q := parallelogram_law_with_norm ℝ (a - n) (c - n)
  rw [show a - n + (c - n) = -(b - c) by linear_combination z, show a - n - (c - n) = a - c by ring, norm_neg, na, nc, ac, bc] at q
  have k : d ^ 2 = 2 * t ^ 2 := by
    have : ρ ^ 2 * (d ^ 2 - 2 * t ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with x | x
    · exact absurd x (by positivity)
    · linarith
  rw [← sqrt_sq hd, k, sqrt_mul (by norm_num), sqrt_sq ht]

include h in
/-- **No piece of a ball lies flat with its true lengths, however small it is.** `ε` is the size of the piece around the top, and `ρ` the radius. -/
theorem no_piece_of_a_ball {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (L : Space → ℂ) (keeps : ∀ p q, ‖p‖ = 1 → ‖q‖ = 1 → along p (e 2) ≤ ε → along q (e 2) ≤ ε →
    ‖L p - L q‖ = ρ * along p q) : False := by
  have i := h.1
  have o : ∀ {i j}, i ≠ j → (inner ℝ (e i) (e j) : ℝ) = 0 := fun k => h.2 k
  have key : ∀ t, 0 < t → t ≤ ε → t ≤ π / 2 → cos (√2 * t) = cos t ^ 2 := by
    intro t t0 t1 t2
    have sc := sin_sq_add_cos_sq t
    have unit : ∀ v, ‖v‖ = 1 → (inner ℝ (e 2) v : ℝ) = 0 → ‖from_top e v t‖ = 1 := by
      intro v hv ev
      have : ‖from_top e v t‖ ^ 2 = 1 := by
        unfold from_top
        rw [norm_add_sq_real, inner_smul_left, inner_smul_right, ev, norm_smul, norm_smul, hv, i]
        simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero]; linarith
      nlinarith [norm_nonneg (from_top e v t)]
    have two : ∀ v w, (inner ℝ (e 2) v : ℝ) = 0 → (inner ℝ (e 2) w : ℝ) = 0 →
        (inner ℝ (from_top e v t) (from_top e w t) : ℝ) = cos t ^ 2 + sin t ^ 2 * inner ℝ v w := by
      intro v w hv hw
      have hv' : (inner ℝ v (e 2) : ℝ) = 0 := by rw [real_inner_comm]; exact hv
      simp only [from_top, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hv', hw, real_inner_self_eq_norm_sq, i, conj_trivial]
      ring
    have top : ∀ v, (inner ℝ (e 2) v : ℝ) = 0 → (inner ℝ (from_top e v t) (e 2) : ℝ) = cos t := by
      intro v hv
      have hv' : (inner ℝ v (e 2) : ℝ) = 0 := by rw [real_inner_comm]; exact hv
      simp only [from_top, inner_add_left, inner_smul_left, hv', real_inner_self_eq_norm_sq, i, conj_trivial]; ring
    have a0 : (inner ℝ (e 2) (e 0) : ℝ) = 0 := o (by decide)
    have b0 : (inner ℝ (e 2) (-e 0) : ℝ) = 0 := by rw [inner_neg_right, a0, neg_zero]
    have c0 : (inner ℝ (e 2) (e 1) : ℝ) = 0 := o (by decide)
    have nb : ‖-e 0‖ = 1 := by rw [norm_neg]; exact i 0
    have ua := unit _ (i 0) a0
    have ub := unit _ nb b0
    have uc := unit _ (i 1) c0
    have far : ∀ v, ‖v‖ = 1 → (inner ℝ (e 2) v : ℝ) = 0 → along (from_top e v t) (e 2) = t := fun v hv ev => by
      rw [along_is (unit v hv ev) (i 2), top v ev, arccos_cos t0.le (by linarith [pi_pos])]
    have near2 : along (e 2) (e 2) ≤ ε := by
      rw [along_is (i 2) (i 2), real_inner_self_eq_norm_sq, i]; simpa using hε.le
    have la := far _ (i 0) a0
    have lb := far _ nb b0
    have lc := far _ (i 1) c0
    have kab : along (from_top e (e 0) t) (from_top e (-e 0) t) = 2 * t := by
      rw [along_is ua ub, two _ _ a0 b0, inner_neg_right, real_inner_self_eq_norm_sq, i, show cos t ^ 2 + sin t ^ 2 * -1 ^ 2 = cos (2 * t) by
        rw [cos_two_mul]; linarith, arccos_cos (by linarith) (by linarith)]
    have kac : along (from_top e (e 0) t) (from_top e (e 1) t) = arccos (cos t ^ 2) := by
      rw [along_is ua uc, two _ _ a0 c0, o (by decide), mul_zero, add_zero]
    have kbc : along (from_top e (-e 0) t) (from_top e (e 1) t) = arccos (cos t ^ 2) := by
      rw [along_is ub uc, two _ _ b0 c0, inner_neg_left, o (by decide), neg_zero, mul_zero, add_zero]
    have d := one_distance (n := L (e 2)) (a := L (from_top e (e 0) t)) (b := L (from_top e (-e 0) t)) (c := L (from_top e (e 1) t)) hρ t0.le
      (arccos_nonneg (cos t ^ 2))
      (by rw [keeps _ _ ua (i 2) (la.le.trans t1) near2, la]) (by rw [keeps _ _ ub (i 2) (lb.le.trans t1) near2, lb])
      (by rw [keeps _ _ uc (i 2) (lc.le.trans t1) near2, lc]) (by rw [keeps _ _ ua ub (la.le.trans t1) (lb.le.trans t1), kab])
      (by rw [keeps _ _ ua uc (la.le.trans t1) (lc.le.trans t1), kac]) (by rw [keeps _ _ ub uc (lb.le.trans t1) (lc.le.trans t1), kbc])
    rw [← d, cos_arccos (by nlinarith [sq_nonneg (cos t)]) (by nlinarith [sq_nonneg (sin t)])]
  -- the same at a distance `r` and at twice that
  obtain ⟨r, r0, r1, r2⟩ : ∃ r, 0 < r ∧ 2 * r ≤ ε ∧ 2 * r ≤ π / 2 :=
    ⟨min ε (π / 2) / 2, by have := lt_min hε (show 0 < π / 2 by positivity); linarith, by linarith [min_le_left ε (π / 2)], by linarith [min_le_right ε (π / 2)]⟩
  have k1 := key r r0 (by linarith) (by linarith)
  have k2 := key (2 * r) (by linarith) r1 r2
  rw [show √2 * (2 * r) = 2 * (√2 * r) by ring, cos_two_mul, cos_two_mul, k1] at k2
  have c : (cos r ^ 2 - 1) ^ 2 = 0 := by linarith [show (2 * cos r ^ 2 - 1) ^ 2 = 4 * (cos r ^ 2) ^ 2 - 4 * cos r ^ 2 + 1 by ring, show (cos r ^ 2 - 1) ^ 2 = (cos r ^ 2) ^ 2 - 2 * cos r ^ 2 + 1 by ring]
  have c1 : cos r ^ 2 = 1 := by have := pow_eq_zero_iff (two_ne_zero) |>.1 c; linarith
  have s : 0 < sin r := sin_pos_of_pos_of_lt_pi r0 (by linarith [pi_pos])
  nlinarith [sin_sq_add_cos_sq r]

/-- **Into however many pieces a ball is cut, one of them cannot be laid flat with its true lengths.** The same for any `dome`, which is a part of a ball.
The pieces can have any shape, and there can be endlessly many. Lengths are only asked for right around places that are inside a piece, so a piece can have
slits and any border. -/
theorem however_it_is_cut {ρ : ℝ} (hρ : 0 < ρ) (dome : Set (Metric.sphere (0 : Space) 1)) (is_open : IsOpen dome) (some_metal : dome.Nonempty)
    (piece : ℕ → Set (Metric.sphere (0 : Space) 1)) (closed : ∀ n, IsClosed (piece n)) (all : dome ⊆ ⋃ n, piece n)
    (lay : ℕ → Metric.sphere (0 : Space) 1 → ℂ) :
    ¬ ∀ n, ∀ N ∈ interior (piece n), ∃ ε > 0, ∀ p q : Metric.sphere (0 : Space) 1, along p N ≤ ε → along q N ≤ ε →
      ‖lay n p - lay n q‖ = ρ * along p q := by
  intro flat
  -- the pieces, and the rest of the ball
  let f : Option ℕ → Set (Metric.sphere (0 : Space) 1) := fun i => i.elim domeᶜ piece
  have fc : ∀ i, IsClosed (f i) := fun i => by cases i with
    | none => exact is_open.isClosed_compl
    | some n => exact closed n
  have fa : ⋃ i, f i = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ dome
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (all hx); exact mem_iUnion.2 ⟨some n, hn⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  obtain ⟨N, hd, hN⟩ := (dense_iUnion_interior_of_closed fc fa).inter_open_nonempty dome is_open some_metal
  obtain ⟨i, hN⟩ := mem_iUnion.1 hN
  obtain ⟨n, rfl⟩ : ∃ n, i = some n := by
    cases i with
    | none => exact absurd hd (interior_subset hN)
    | some n => exact ⟨n, rfl⟩
  obtain ⟨ε, hε, k⟩ := flat n N hN
  have one : ‖(N : Space)‖ = 1 := by simp
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := Space) (ι := Fin 3) (by simp)
    (v := fun _ => (N : Space)) (s := {2}) ⟨fun _ => one, fun x y ne => absurd (Subtype.ext (x.2.trans y.2.symm)) ne⟩
  have b2 : b 2 = (N : Space) := hb 2 rfl
  refine no_piece_of_a_ball b.orthonormal hρ hε (fun p => if h : ‖p‖ = 1 then lay n ⟨p, by simpa using h⟩ else 0) fun p q hp hq kp kq => ?_
  rw [b2] at kp kq
  simp only [hp, hq, dite_true]
  exact k ⟨p, by simpa using hp⟩ ⟨q, by simpa using hq⟩ kp kq

end ball

/-! ## The ball is a part -/

/-- A ball, stored on its inside: one panel. Metal is connected where it is this near on the surface. What a flat of it is can be any answer. -/
noncomputable def ball (R T : ℝ) (flat : Laid Empty (Metric.sphere (0 : Space) 1)) : Sheet :=
  one (Metric.sphere (0 : Space) 1) (fun u => ⟨R • (u : Space), u⟩) (fun u v => R * dist (u : Space) v ≤ 0.01) T 1 0.02 [] flat

/-- **The rules make the ball,** and it is the full shell: all that is from `R` to `R + T` from the center. -/
theorem ball_is_a_part {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (flat : Laid Empty (Metric.sphere (0 : Space) 1)) :
    (ball R T flat).Shaped ∧ (∃ a : Answer (ball R T flat), ∀ i, a.Rule i) ∧
    ∀ a : Answer (ball R T flat), (∀ i, a.Rule i) → ¬ a.refused ∧ a.solid = {P | ‖P‖ ∈ Icc R (R + T)} := by
  refine ⟨one_surface, Answer.made one_surface, fun a h => ?_⟩
  have unit : ∀ u : Metric.sphere (0 : Space) 1, ‖(u : Space)‖ = 1 := fun u => by simp
  have left : ∀ s, s ∈ a.left := by
    intro s
    refine ⟨?_, ?_⟩
    · rintro (⟨l, _⟩ | ⟨_, _, _, l, _⟩) <;> exact l.elim
    · rw [show a.cut = _ from h 4]
      rintro ⟨_, u, hu, _⟩
      exact absurd hu List.not_mem_nil
  have metal : ∀ (u : Metric.sphere (0 : Space) 1) P, P ∈ (a.form u).metal T ↔ ∃ m ∈ Icc R (R + T), P = m • (u : Space) := by
    intro u P
    rw [show a.form u = ⟨R • (u : Space), u⟩ from (h 1 u).1 rfl]
    constructor
    · rintro ⟨m, n, hm, hn, k, rfl⟩
      have m1 : m = 1 - n := by linarith
      subst m1
      exact ⟨R + n * T, ⟨by nlinarith, by nlinarith⟩, by module⟩
    · rintro ⟨m, hm, rfl⟩
      refine ⟨1 - (m - R) / T, (m - R) / T, ?_, div_nonneg (by linarith [hm.1]) hT.le, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one hT]; linarith [hm.2]
      · have e : (m - R) / T * T = m - R := by field_simp
        calc (1 - (m - R) / T) • (R • (u : Space)) + ((m - R) / T) • (R • (u : Space) + T • (u : Space)) = (R + (m - R) / T * T) • (u : Space) := by module
          _ = m • (u : Space) := by rw [e]; congr 1; ring
  constructor
  · intro r
    rcases ((show a.Rule6 from h 5) : a.refused ↔ _).1 r with k | ⟨u, _, v, _, n, P, hP, Q, hQ, d⟩
    · have := left (⟨EuclideanSpace.single 0 1, by simp⟩ : Metric.sphere (0 : Space) 1)
      rw [k] at this; exact this
    · change Metric.sphere (0 : Space) 1 at u v
      apply n
      obtain ⟨m, hm, rfl⟩ := (metal u P).1 hP
      obtain ⟨k, hk, rfl⟩ := (metal v Q).1 hQ
      have a1 : dist (m • (u : Space)) (k • (v : Space)) ^ 2 = (m - k) ^ 2 + m * k * dist (u : Space) v ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, unit, unit]
        simp only [Real.norm_eq_abs, mul_one, sq_abs, conj_trivial]; ring
      have mk : R * R ≤ m * k := mul_le_mul hm.1 hk.1 hR.le (hR.le.trans hm.1)
      have a2 : (R * dist (u : Space) v) ^ 2 ≤ dist (m • (u : Space)) (k • (v : Space)) ^ 2 := by
        rw [a1]; nlinarith [sq_nonneg (m - k), mul_le_mul_of_nonneg_right mk (sq_nonneg (dist (u : Space) v))]
      exact (le_of_sq_le_sq a2 dist_nonneg).trans d.le
  · have e : (⋃ s ∈ a.left, (a.form s).metal T) = {P | ‖P‖ ∈ Icc R (R + T)} := by
      ext P
      simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
      constructor
      · rintro ⟨u, _, hP⟩
        change Metric.sphere (0 : Space) 1 at u
        obtain ⟨m, hm, rfl⟩ := (metal u P).1 hP
        rw [norm_smul, unit, mul_one, Real.norm_of_nonneg (hR.le.trans hm.1)]; exact hm
      · intro hP
        have p : 0 < ‖P‖ := hR.trans_le hP.1
        refine ⟨⟨‖P‖⁻¹ • P, by simp [norm_smul, p.ne']⟩, left _, (metal _ _).2 ⟨‖P‖, hP, ?_⟩⟩
        rw [smul_smul, mul_inv_cancel₀ p.ne', one_smul]
    rw [show a.solid = closure (⋃ s ∈ a.left, (a.form s).metal T) from h 0, e]
    exact (isClosed_Icc.preimage continuous_norm).closure_eq

end EightRules
