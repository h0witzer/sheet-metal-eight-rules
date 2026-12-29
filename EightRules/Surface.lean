import EightRules.Rules

/-!
# Any surface

Panels of any shape: flat, rolled, conical, or curved in both directions. The bends between them go along an edge of any shape too: a round is
what a ball touches when it rolls along the edge. Nothing here is about a flat, and nothing is laid out in a plane.

* `nearest_on_rolled`   a place of a strip has one nearest point on such a round
* `Sheet.Rolled.shaped`   so a sheet of any panels, bends and rips has all that the rules need for its solid
* `one_surface`   one panel of any shape has one solid
* `flat_cannot_move_it`   change everything about the flat, and the solid stays the same
* `nearest_on_circle`   along a circle, the ball fits for every place that is not on the middle line of the circle
-/

open Set Real

namespace EightRules

/-- A round of radius `r`: a ball that rolls along a line of any shape. `axis i` is a place of its center, and `across i` are the directions
square to the line there. The fibers go out from the center if `side` is 1, and in if it is -1. -/
def rolled {I : Type*} (axis : I → Space) (across : I → Set Space) (r side : ℝ) : Set Fiber :=
  {f | ∃ i, ∃ u ∈ across i, ‖u‖ = 1 ∧ f = ⟨axis i + r • u, side • u⟩}

/-- **A place has one nearest point on a round of any shape,** straight out from the ball's center, if the ball does not cut into it there and
one place of the center is nearer to it than all others. -/
theorem nearest_on_rolled {I : Type*} {axis : I → Space} {across : I → Set Space} {r side ρ : ℝ} (hr : 0 < r) (fits : r ≤ ρ) {i : I} {v p : Space}
    (hv : ‖v‖ = 1) (vi : v ∈ across i) (hp : p = axis i + ρ • v) (one : ∀ j, axis j ≠ axis i → ρ < dist p (axis j)) {f : Fiber} :
    (f ∈ rolled axis across r side ∧ ∀ h ∈ rolled axis across r side, dist p f.foot ≤ dist p h.foot) ↔ f = ⟨axis i + r • v, side • v⟩ := by
  have hρ : 0 < ρ := hr.trans_le fits
  have pi : dist p (axis i) = ρ := by rw [hp, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_of_nonneg hρ.le]
  have far : ∀ j, ρ ≤ dist p (axis j) := fun j => by
    by_cases h : axis j = axis i
    · rw [h, pi]
    · exact (one j h).le
  have center : ∀ j (u : Space), ‖u‖ = 1 → dist (axis j + r • u) (axis j) = r := fun j u hu => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
  have low : ∀ j (u : Space), ‖u‖ = 1 → dist p (axis j) ≤ dist p (axis j + r • u) + r := fun j u hu =>
    (dist_triangle p (axis j + r • u) (axis j)).trans_eq (by rw [center j u hu])
  have best : dist p (axis i + r • v) = ρ - r := by
    rw [hp, dist_eq_norm, show axis i + ρ • v - (axis i + r • v) = (ρ - r) • v by module, norm_smul, hv, mul_one, Real.norm_of_nonneg (by linarith)]
  constructor
  · rintro ⟨⟨j, u, _, hu, rfl⟩, least⟩
    have h := least ⟨axis i + r • v, side • v⟩ ⟨i, v, vi, hv, rfl⟩
    dsimp only at h
    rw [best] at h
    have same : axis j = axis i := by
      by_contra k
      linarith [one j k, low j u hu]
    rw [same] at h ⊢
    have sq := pow_le_pow_left₀ dist_nonneg h 2
    rw [hp, dist_eq_norm, show axis i + ρ • v - (axis i + r • u) = ρ • v - r • u by module, norm_sub_sq_real, norm_smul, norm_smul, hv, hu,
      inner_smul_left, inner_smul_right, Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hr.le] at sq
    simp only [conj_trivial, mul_one] at sq
    have cs : (inner ℝ v u : ℝ) ≤ 1 := by have := real_inner_le_norm v u; rwa [hv, hu, one_mul] at this
    have m : 0 < ρ * r := by positivity
    have e : (inner ℝ v u : ℝ) = 1 := le_antisymm cs (by
      by_contra k
      nlinarith [mul_pos m (sub_pos.2 (not_le.1 k))])
    rw [(inner_eq_one_iff_of_norm_eq_one hv hu).1 e]
  · rintro rfl
    refine ⟨⟨i, v, vi, hv, rfl⟩, ?_⟩
    rintro _ ⟨j, u, _, hu, rfl⟩
    dsimp only
    rw [best]
    linarith [far j, low j u hu]

/-- Two fibers whose metal shares a point are nearer than any gap. -/
theorem near_of_common {T g : ℝ} (hg : 0 < g) {f h : Fiber} {P : Space} (a : P ∈ f.metal T) (b : P ∈ h.metal T) : Near T g f h :=
  ⟨P, a, P, b, by rwa [dist_self]⟩

/-- A sheet of any panels, any bends that a ball can roll along, and any rips. Its cuts and the ends of its bends can be anything as well. -/
structure Sheet.Rolled (d : Sheet) where
  /-- The places of each ball's center, of any shape. -/
  Along : d.Bend → Type
  axis : ∀ b, Along b → Space
  across : ∀ b, Along b → Set Space
  size : d.Bend → ℝ
  side : d.Bend → ℝ
  size_pos : ∀ b, 0 < size b
  round : ∀ b, d.round b = rolled (axis b) (across b) (size b) (side b)
  /-- The ball fits: it does not cut into the strips, and each place of a strip has one place of the center that is nearest to it. -/
  fits : ∀ {b s}, d.Takes b s → ∃ (i : Along b) (v : Space) (ρ : ℝ), ‖v‖ = 1 ∧ v ∈ across b i ∧ size b ≤ ρ ∧
    (d.drawn s).foot = axis b i + ρ • v ∧ ∀ j, axis b j ≠ axis b i → ρ < dist (d.drawn s).foot (axis b j)
  /-- The panels are not endless. -/
  ends : ∀ l, ∃ M, ∀ s c x, d.beside s l c x → x ≤ M
  /-- At each place of the line of a rip, metal of its two sides comes together. If there is a lap, that is metal of the panel that continues. -/
  come_together : ∀ a : Answer d, a.Rule2 → a.Rule4 → ∀ l, match d.runs (d.rip l) with
    | none => ∃ s x t y, d.beside s l true x ∧ d.beside t l false y ∧ Near d.T d.gap (a.form s) (a.form t)
    | some c => ∃ s x t y, d.beside s l (!c) x ∧ d.beside t l c y ∧ d.lapEnd l < y ∧ Near d.T d.gap (a.form s) (a.form t)

/-- **Panels of any shape, with bends along edges of any shape, have all that the rules need for the solid.** With `Answer.one_solid`, any two
engines that keep the rules make the same one. -/
theorem Sheet.Rolled.shaped {d : Sheet} (w : d.Rolled) : d.Shaped where
  one_nearest := by
    intro s b f h t hf hh
    obtain ⟨i, v, ρ, hv, vi, r, e, one⟩ := w.fits t
    unfold Sheet.Goes at hf hh
    rw [w.round] at hf hh
    have k := fun f => @nearest_on_rolled _ _ _ _ (w.side b) _ (w.size_pos b) r _ _ _ hv vi e one f
    rw [(k f).1 hf, (k h).1 hh]
  some_nearest := by
    have go : ∀ {s b}, d.Takes b s → ∃ f, d.Goes s b f := by
      intro s b t
      obtain ⟨i, v, ρ, hv, vi, r, e, one⟩ := w.fits t
      unfold Sheet.Goes
      rw [w.round]
      exact ⟨_, (nearest_on_rolled (w.size_pos b) r hv vi e one).2 rfl⟩
    exact fun s => ⟨fun b r => go (.inl r), fun v r _ => go (.inr ⟨v, r, rfl⟩)⟩
  rips := by
    intro a h2 h4 l
    obtain ⟨M, hM⟩ := w.ends l
    have c := w.come_together a h2 h4 l
    cases r : d.runs (d.rip l) with
    | none =>
      simp only [r] at c ⊢
      obtain ⟨s, x, t, y, bs, bt, n⟩ := c
      refine ⟨⟨_, s, true, x, t, l, y, bs, bt, rfl, n, rfl⟩, M, ?_⟩
      rintro _ ⟨s, c, x, t, m, y, bs, _, _, _, rfl⟩
      exact (min_le_left _ _).trans (hM _ _ _ bs)
    | some c' =>
      simp only [r] at c ⊢
      obtain ⟨s, x, t, y, bs, bt, k, n⟩ := c
      refine ⟨⟨x, s, t, l, y, bs, bt, rfl, k, n⟩, M, ?_⟩
      rintro x ⟨s, t, m, y, bs, _⟩
      exact hM _ _ _ bs

/-- Where the rules put a place of a strip: straight out from the center. -/
theorem Sheet.Rolled.goes {d : Sheet} (w : d.Rolled) {b : d.Bend} {s : d.Spot} {f : Fiber} (t : d.Takes b s) (g : d.Goes s b f) :
    ∃ (i : w.Along b) (v : Space) (ρ : ℝ), ‖v‖ = 1 ∧ (d.drawn s).foot = w.axis b i + ρ • v ∧ f = ⟨w.axis b i + w.size b • v, w.side b • v⟩ := by
  obtain ⟨i, v, ρ, hv, vi, r, e, one⟩ := w.fits t
  unfold Sheet.Goes at g
  rw [w.round] at g
  exact ⟨i, v, ρ, hv, e, (nearest_on_rolled (w.size_pos b) r hv vi e one).1 g⟩

/-! ## One panel of any shape -/

/-- What a flat is, for a surface: any answer to that at all. The solid cannot ask. -/
structure Laid (Bend Spot : Type) where
  lies : (Bend → ℝ) → Set Spot → (Spot → ℂ) → Prop
  stretch : (Bend → ℝ) → Set Spot → (Spot → ℂ) → ℝ
  most : (Bend → ℝ) → Set Spot → (Spot → ℂ) → ℝ

/-- The same sheet, with another answer to what a flat of it is and another stretch limit. -/
def Sheet.withFlat (d : Sheet) (flat : Laid d.Bend d.Spot) (limit : ℝ) : Sheet :=
  { d with limit := limit, lies := flat.lies, stretch := flat.stretch, most := flat.most }

/-- **Nothing about the flat can move the solid.** Change what a flat is, how stretch is measured and how much is allowed: every engine that keeps
the rules still makes the same solid, and refuses the same parts. -/
theorem flat_cannot_move_it {d : Sheet} (ok : d.Shaped) (flat : Laid d.Bend d.Spot) (limit : ℝ) {a : Answer d} {b : Answer (d.withFlat flat limit)}
    (ha : ∀ i, a.Rule i) (hb : ∀ i, b.Rule i) : a.solid = b.solid ∧ (a.refused ↔ b.refused) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _⟩ := Answer.all ha
  let c : Answer d := ⟨b.form, b.stop, b.cut, b.solid, b.refused, b.length, fun _ => none⟩
  obtain ⟨s, r, _⟩ := Answer.solid_from_six (b := c) ok ⟨a1, a2, a3, a4, a5, a6⟩ ⟨hb 0, hb 1, hb 2, hb 3, hb 4, hb 5⟩
  exact ⟨s, r⟩

/-- One panel: any surface, with any cuts. -/
def one (S : Type) (drawn : S → Fiber) (linked : S → S → Prop) (T gap limit : ℝ) (tools : List (Set Space)) (flat : Laid Empty S) : Sheet where
  T := T
  gap := gap
  limit := limit
  Spot := S
  drawn := drawn
  linked := linked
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
  tools := tools
  lies := flat.lies
  stretch := flat.stretch
  most := flat.most

/-- **One panel of any shape has one solid,** with any cuts, and whether it can lie flat or not. Nothing is assumed about it. -/
theorem one_surface {S : Type} {drawn : S → Fiber} {linked : S → S → Prop} {T gap limit : ℝ} {tools : List (Set Space)} {flat : Laid Empty S} :
    (one S drawn linked T gap limit tools flat).Shaped where
  one_nearest := fun {_ b} => b.elim
  some_nearest _ := ⟨fun b => b.elim, fun v => v.elim⟩
  rips _ _ _ l := l.elim

/-! ## Along a circle -/

/-- A point at this angle on the circle of radius 1. -/
noncomputable def turnTo (e : Fin 3 → Space) (θ : ℝ) : Space := cos θ • e 0 + sin θ • e 1

theorem turnTo_inner {e : Fin 3 → Space} (h : Orthonormal ℝ e) (θ φ : ℝ) : (inner ℝ (turnTo e θ) (turnTo e φ) : ℝ) = cos (θ - φ) := by
  have a := h.1 0
  have b := h.1 1
  have o : (inner ℝ (e 0) (e 1) : ℝ) = 0 := h.2 (by decide)
  have o' : (inner ℝ (e 1) (e 0) : ℝ) = 0 := h.2 (by decide)
  simp only [turnTo, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, o, o', real_inner_self_eq_norm_sq, a, b, conj_trivial]
  rw [cos_sub]; ring

theorem turnTo_one {e : Fin 3 → Space} (h : Orthonormal ℝ e) (θ : ℝ) : ‖turnTo e θ‖ = 1 := by
  have := turnTo_inner h θ θ
  rw [sub_self, cos_zero, real_inner_self_eq_norm_sq] at this
  nlinarith [norm_nonneg (turnTo e θ)]

theorem turnTo_square {e : Fin 3 → Space} (h : Orthonormal ℝ e) (θ : ℝ) : (inner ℝ (turnTo e θ) (e 2) : ℝ) = 0 := by
  have a : (inner ℝ (e 0) (e 2) : ℝ) = 0 := h.2 (by decide)
  have b : (inner ℝ (e 1) (e 2) : ℝ) = 0 := h.2 (by decide)
  simp [turnTo, inner_add_left, inner_smul_left, a, b]

/-- **A place that is not on the middle line of a circle has one nearest place on the circle.** `m` is how far it is from that line. -/
theorem nearest_on_circle {e : Fin 3 → Space} (h : Orthonormal ℝ e) (O : Space) {A m : ℝ} (hA : 0 < A) (hm : 0 < m) (y θ φ : ℝ)
    (ne : O + A • turnTo e φ ≠ O + A • turnTo e θ) :
    dist (O + m • turnTo e θ + y • e 2) (O + A • turnTo e θ) < dist (O + m • turnTo e θ + y • e 2) (O + A • turnTo e φ) := by
  have key : ∀ ψ, dist (O + m • turnTo e θ + y • e 2) (O + A • turnTo e ψ) ^ 2 = m ^ 2 + A ^ 2 - 2 * (m * A) * cos (θ - ψ) + y ^ 2 := by
    intro ψ
    have o : (inner ℝ (m • turnTo e θ - A • turnTo e ψ) (y • e 2) : ℝ) = 0 := by
      simp only [inner_sub_left, inner_smul_left, inner_smul_right, turnTo_square h, mul_zero, sub_zero]
    rw [dist_eq_norm, show O + m • turnTo e θ + y • e 2 - (O + A • turnTo e ψ) = (m • turnTo e θ - A • turnTo e ψ) + y • e 2 by module,
      norm_add_sq_real, o, norm_sub_sq_real, inner_smul_left, inner_smul_right, turnTo_inner h, norm_smul, norm_smul, norm_smul, turnTo_one h,
      turnTo_one h, h.1 2]
    simp only [Real.norm_eq_abs, mul_one, sq_abs, conj_trivial]
    ring
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  rw [key, key, sub_self, cos_zero]
  have c : cos (θ - φ) < 1 := by
    refine lt_of_le_of_ne (cos_le_one _) fun k => ne ?_
    rw [← turnTo_inner h] at k
    rw [(inner_eq_one_iff_of_norm_eq_one (turnTo_one h θ) (turnTo_one h φ)).1 k]
  nlinarith [mul_pos (mul_pos hm hA) (sub_pos.2 c)]

end EightRules
