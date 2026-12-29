import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-!
# Rule 7: the flat

Metal that does not stretch keeps every length and angle on the flat, so each patch of it is only turned and moved. This file proves that
such a flat has one shape, however the metal is divided into patches, and that a closed tube has none.
-/

open Relation

namespace EightRules

/-- One rigid motion of the plane: a turn `a` and a move `b`, never a mirror, since the flat is seen from a named side. -/
def Moves {P : Type*} (s : Set P) (L L' : P → ℂ) : Prop := ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ p ∈ s, L' p = a * L p + b

theorem Moves.between {P : Type*} {s : Set P} {c L L' : P → ℂ} (h : Moves s c L) (h' : Moves s c L') : Moves s L L' := by
  obtain ⟨a, b, n, e⟩ := h
  obtain ⟨a', b', n', e'⟩ := h'
  have z : a ≠ 0 := norm_ne_zero_iff.1 (by rw [n]; exact one_ne_zero)
  refine ⟨a' / a, b' - a' / a * b, by rw [norm_div, n, n', div_one], fun p hp => ?_⟩
  rw [e p hp, e' p hp]; field_simp; ring

/-- Metal that does not stretch, as patches that lap over each other. `chart i` lays patch `i` in a plane with its true lengths. -/
structure Patches (P I : Type*) where
  on : I → Set P
  chart : I → P → ℂ
  /-- Two patches hold together: they have two different places in common. -/
  hold : I → I → Prop
  common : ∀ {i j}, hold i j → ∃ p ∈ on i ∩ on j, ∃ q ∈ on i ∩ on j, chart i p ≠ chart i q
  /-- The metal is in one piece. -/
  whole : ∀ i j, ReflTransGen hold i j

namespace Patches
variable {P I : Type*} (m : Patches P I)

/-- A flat: every patch keeps its lengths and angles. -/
def Lies (L : P → ℂ) : Prop := ∀ i, Moves (m.on i) (m.chart i) L

theorem patch_moves {L L' : P → ℂ} (h : m.Lies L) (h' : m.Lies L') (i : I) : Moves (m.on i) L L' := (h i).between (h' i)

/-- **One flat.** Any two flats of the same metal are the same shape: one is the other, turned and moved. -/
theorem one_flat {L L' : P → ℂ} (h : m.Lies L) (h' : m.Lies L') [Nonempty I] : Moves (⋃ i, m.on i) L L' := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨a, b, n, e⟩ := m.patch_moves h h' i₀
  refine ⟨a, b, n, fun p hp => ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hp
  have all : ∀ j, ReflTransGen m.hold i₀ j → ∀ p ∈ m.on j, L' p = a * L p + b := by
    intro j r
    induction r with
    | refl => exact e
    | @tail i j _ s ih =>
      obtain ⟨u, ⟨ui, uj⟩, v, ⟨vi, vj⟩, ne⟩ := m.common s
      obtain ⟨c, d, _, f⟩ := m.patch_moves h h' j
      obtain ⟨x, y, nx, g⟩ := h i
      have zx : x ≠ 0 := norm_ne_zero_iff.1 (by rw [nx]; exact one_ne_zero)
      have nuv : L u - L v ≠ 0 := by
        rw [g u ui, g v vi, show x * m.chart i u + y - (x * m.chart i v + y) = x * (m.chart i u - m.chart i v) by ring]
        exact mul_ne_zero zx (sub_ne_zero.2 ne)
      have hu := (ih u ui).symm.trans (f u uj)
      have hv := (ih v vi).symm.trans (f v vj)
      have ac : a = c := by
        have : (a - c) * (L u - L v) = 0 := by linear_combination hu - hv
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right nuv)
      have bd : b = d := by rw [ac] at hu; linear_combination hu
      intro p hp
      rw [f p hp, ac, bd]
  exact all j (m.whole i₀ j) p hj

end Patches

/-- **A closed tube has no flat.** Go once around it, a length of `around`: the flat would have to come back to where it started, and metal
that keeps its length runs on in a straight line. `L t` is where the place `t` along the way lies. -/
theorem closed_tube_has_no_flat {around : ℝ} (h : 0 < around) :
    ¬ ∃ L : ℝ → ℂ, (∀ t, L (t + around) = L t) ∧
      ∀ t, ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ᶠ s : ℝ in nhds t, L s = a * s + b := by
  rintro ⟨L, back, loc⟩
  have der : ∀ t, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ᶠ s in nhds t, HasDerivAt L a s := by
    intro t
    obtain ⟨a, b, n, e⟩ := loc t
    refine ⟨a, n, e.eventually_nhds.mono fun s hs => ?_⟩
    have : HasDerivAt (fun s : ℝ => a * (s : ℂ) + b) a s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul a).add_const b
    exact this.congr_of_eventuallyEq hs
  have lc : IsLocallyConstant (deriv L) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨a, _, e⟩ := der t
    exact e.mono fun s hs => by rw [hs.deriv, e.self_of_nhds.deriv]
  have diff : Differentiable ℝ L := fun t => by
    obtain ⟨a, _, e⟩ := der t; exact e.self_of_nhds.differentiableAt
  obtain ⟨a, n, e⟩ := der 0
  have all : ∀ t, deriv L t = a := fun t => by
    rw [lc.apply_eq_of_preconnectedSpace t 0, e.self_of_nhds.deriv]
  have flat : ∀ t : ℝ, L t - a * t = L 0 - a * (0 : ℝ) := by
    refine fun t => is_const_of_deriv_eq_zero (f := fun t : ℝ => L t - a * t) ?_ ?_ t 0
    · exact diff.sub ((Complex.ofRealCLM.differentiable).const_mul a)
    · intro t
      have h1 : HasDerivAt L a t := by rw [← all t]; exact (diff t).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => a * (s : ℂ)) a t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
      have h3 := (h1.sub h2).deriv
      rw [sub_self] at h3
      exact h3
  have z := flat around
  have b0 := back 0
  rw [zero_add] at b0
  rw [b0] at z
  have : a * (around : ℂ) = 0 := by simpa using z
  rcases mul_eq_zero.1 this with r | r
  · rw [r, norm_zero] at n; exact zero_ne_one n
  · exact h.ne' (by exact_mod_cast r)

end EightRules
