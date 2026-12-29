import EightRules.Rules
import EightRules.Flat

/-!
# Any sheet with straight bends

A sheet with no rips and no cuts, whose bends are straight and whose metal does not stretch. It does not matter which tool made it, how many
panels and bends it has, or what shape they are. Such a sheet has everything that the rules need, so it has one answer, and nothing about it
is assumed.
-/

open Set Relation

namespace EightRules

/-- A round of radius `r` around the line through `C` along `e`. Its fibers go out from the line if `side` is 1, and in if it is -1. -/
def cylinder (C e : Space) (r side : ℝ) : Set Fiber :=
  {f | ∃ u : Space, ‖u‖ = 1 ∧ (inner ℝ e u : ℝ) = 0 ∧ ∃ z : ℝ, f = ⟨C + z • e + r • u, side • u⟩}

theorem dist_cylinder {C e u v : Space} {r ρ z y : ℝ} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (eu : (inner ℝ e u : ℝ) = 0) (ev : (inner ℝ e v : ℝ) = 0) :
    dist (C + y • e + ρ • v) (C + z • e + r • u) ^ 2 = (y - z) ^ 2 + (ρ - r) ^ 2 + 2 * ρ * r * (1 - (inner ℝ v u : ℝ)) := by
  have s : C + y • e + ρ • v - (C + z • e + r • u) = (y - z) • e + (ρ • v - r • u) := by module
  have o : (inner ℝ ((y - z) • e) (ρ • v - r • u) : ℝ) = 0 := by
    simp [inner_sub_right, inner_smul_left, inner_smul_right, eu, ev]
  rw [dist_eq_norm, s, norm_add_sq_real, o, norm_sub_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul, norm_smul, he, hu, hv]
  simp only [Real.norm_eq_abs, mul_one, sq_abs, conj_trivial]
  ring

/-- **A place that is not on the axis has one nearest point on a straight round:** straight out from the axis. -/
theorem nearest_on_cylinder {C e v : Space} {r side ρ y : ℝ} (he : ‖e‖ = 1) (hr : 0 < r) (hρ : 0 < ρ) (hv : ‖v‖ = 1) (ev : (inner ℝ e v : ℝ) = 0)
    {p : Space} (hp : p = C + y • e + ρ • v) {f : Fiber} :
    (f ∈ cylinder C e r side ∧ ∀ h ∈ cylinder C e r side, dist p f.foot ≤ dist p h.foot) ↔ f = ⟨C + y • e + r • v, side • v⟩ := by
  subst hp
  have low : ∀ u : Space, ‖u‖ = 1 → (inner ℝ v u : ℝ) ≤ 1 := fun u hu => by
    have := real_inner_le_norm v u; rwa [hv, hu, one_mul] at this
  constructor
  · rintro ⟨⟨u, hu, eu, z, rfl⟩, least⟩
    have h := least ⟨C + y • e + r • v, side • v⟩ ⟨v, hv, ev, y, rfl⟩
    have h2 := pow_le_pow_left₀ dist_nonneg h 2
    dsimp only at h2
    rw [dist_cylinder he hu hv eu ev, dist_cylinder he hv hv ev ev, real_inner_self_eq_norm_sq, hv] at h2
    have k := low u hu
    have m : 0 < 2 * ρ * r := by positivity
    have n : 0 ≤ 2 * ρ * r * (1 - (inner ℝ v u : ℝ)) := mul_nonneg m.le (by linarith)
    have a : (y - z) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have b : (inner ℝ v u : ℝ) = 1 := by
      have : 2 * ρ * r * (1 - (inner ℝ v u : ℝ)) = 0 := le_antisymm (by nlinarith [sq_nonneg (y - z)]) n
      rcases mul_eq_zero.1 this with q | q
      · exact absurd q m.ne'
      · linarith
    have z0 : z = y := by have := pow_eq_zero_iff (two_ne_zero) |>.1 a; linarith
    have uv : v = u := (inner_eq_one_iff_of_norm_eq_one hv hu).1 b
    rw [z0, uv]
  · rintro rfl
    refine ⟨⟨v, hv, ev, y, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, eu, z, rfl⟩
    refine le_of_sq_le_sq ?_ dist_nonneg
    dsimp only
    rw [dist_cylinder he hu hv eu ev, dist_cylinder he hv hv ev ev, real_inner_self_eq_norm_sq, hv]
    have := mul_nonneg (show 0 ≤ 2 * ρ * r by positivity) (sub_nonneg.2 (low u hu))
    nlinarith [sq_nonneg (y - z)]

/-- What makes a sheet one of these. -/
structure Sheet.Straight (d : Sheet) where
  no_rip : IsEmpty d.Line
  no_cut : d.tools = []
  /-- Each round is a part of a cylinder. -/
  center : d.Bend → Space
  along : d.Bend → Space
  size : d.Bend → ℝ
  side : d.Bend → ℝ
  along_one : ∀ b, ‖along b‖ = 1
  size_pos : ∀ b, 0 < size b
  round : ∀ b, d.round b = cylinder (center b) (along b) (size b) (side b)
  /-- No place that a round takes is on its axis. -/
  off_axis : ∀ {b s}, d.Takes b s → ∃ (v : Space) (ρ y : ℝ), ‖v‖ = 1 ∧ (inner ℝ (along b) (v) : ℝ) = 0 ∧ 0 < ρ ∧ (d.drawn s).foot = center b + y • along b + ρ • v
  /-- The metal as patches, each with its true lengths, once the lengths of the bends are known. A flat keeps each patch as it is. -/
  Patch : Type
  first : Nonempty Patch
  patches : (d.Bend → ℝ) → Patches d.Spot Patch
  all : ∀ len s, ∃ i, s ∈ (patches len).on i
  one_piece : ∀ len i s t, s ∈ (patches len).on i → t ∈ (patches len).on i → d.linked s t
  lies : ∀ len B L, d.lies len B L ↔ ∀ i, Moves ((patches len).on i ∩ B) ((patches len).chart i) L

namespace Sheet.Straight
variable {d : Sheet} (w : d.Straight)
include w

/-- Nothing stops and nothing is cut: all the metal is there. -/
theorem all_left (a : Answer d) (h : a.Rule5) (s : d.Spot) : s ∈ a.left := by
  refine ⟨?_, ?_⟩
  · rintro (⟨l, _⟩ | ⟨_, _, _, l, _⟩) <;> exact w.no_rip.elim l
  · rw [h, w.no_cut]
    rintro ⟨_, u, hu, _⟩
    exact absurd hu List.not_mem_nil

/-- It is one body. -/
theorem one_body (a : Answer d) (h : a.Rule5) (s t : d.Spot) : a.Body s t := by
  let m := w.patches a.length
  have go : ∀ {i j}, ReflTransGen m.hold i j → ∀ u ∈ m.on i, ∀ v ∈ m.on j, a.Body u v := by
    intro i j r u hu
    induction r with
    | refl => exact fun v hv => .single ⟨w.all_left a h v, w.one_piece _ _ _ _ hu hv⟩
    | tail _ k ih =>
      obtain ⟨p, ⟨pi, pj⟩, _⟩ := m.common k
      exact fun v hv => (ih p pi).tail ⟨w.all_left a h v, w.one_piece _ _ _ _ pj hv⟩
  obtain ⟨i, hi⟩ := w.all a.length s
  obtain ⟨j, hj⟩ := w.all a.length t
  exact go (m.whole i j) s hi t hj

/-- **Any such sheet has all that the rules need.** Nothing is assumed about it. -/
theorem sound : d.Sound where
  one_nearest := by
    intro s b f h t hf hh
    obtain ⟨v, ρ, y, hv, ev, hρ, e⟩ := w.off_axis t
    unfold Sheet.Goes at hf hh
    rw [w.round] at hf hh
    have k := fun f => @nearest_on_cylinder _ _ _ _ (w.side b) _ _ (w.along_one b) (w.size_pos b) hρ hv ev _ e f
    rw [(k f).1 hf, (k h).1 hh]
  some_nearest := by
    have go : ∀ {s b}, d.Takes b s → ∃ f, d.Goes s b f := by
      intro s b t
      obtain ⟨v, ρ, y, hv, ev, hρ, e⟩ := w.off_axis t
      unfold Sheet.Goes
      rw [w.round]
      exact ⟨_, (nearest_on_cylinder (w.along_one b) (w.size_pos b) hρ hv ev e).2 rfl⟩
    exact fun s => ⟨fun b r => go (.inl r), fun v r _ => go (.inr ⟨v, r, rfl⟩)⟩
  rips _ _ _ l := w.no_rip.elim l
  one_flat := by
    intro a h s L L' hL hL'
    have five : a.Rule5 := h 4
    have B : {t | a.Body s t} = univ := eq_univ_of_forall (w.one_body a five s)
    have k := (w.lies _ _ _).1 hL.1
    have k' := (w.lies _ _ _).1 hL'.1
    rw [B] at k k'
    simp only [inter_univ] at k k'
    have := w.first
    obtain ⟨p, q, n, e⟩ := (w.patches a.length).one_flat k k'
    exact ⟨p, q, n, fun t _ => e t (mem_iUnion.2 (w.all a.length t))⟩

/-- **So it has one answer.** -/
theorem one_part : (∃ a : Answer d, ∀ i, a.Rule i) ∧ ∀ a b : Answer d, (∀ i, a.Rule i) → (∀ i, b.Rule i) → a.Same b :=
  ⟨Answer.an_answer w.sound, fun _ _ => Answer.one_answer w.sound⟩

end Sheet.Straight

end EightRules
