import EightRules.Roll

/-!
# No model that starts from the flat can keep the rules

A model that starts from the flat can be meant in three ways, and each has its own answer.

* `same_flat_two_parts`   the same strip of metal, rolled to a radius of 10 or of 1000: both have a flat, it is the same one, and they are two parts
* `not_from_the_flat`     so no way of making the solid from the flat, the thickness, the gap, the stretch limit and a table of all bends is right for
  every part. This is so even if only parts that have a flat are asked about, and even if it does not matter where in space the part is
* `what_else_it_stores_is_the_part`   if a model stores something else beside the flat, and it is then right for every part, then what else it stores
  gives, by itself, every part that has one and the same flat, or none. So that is its definition of the part, and not the flat
* `however_it_is_cut`     (in `Ball.lean`) if a model cuts the part into pieces and lays each one flat with its true lengths, then a ball is a part that
  it cannot do, into however many pieces it is cut
-/

open Set Real Relation

namespace EightRules

/-- The table of all bends: the turn and the radius of each. -/
def Sheet.bends (d : Sheet) : Set (ℝ × ℝ) := range fun b => (d.turn b, d.radius b)

/-- The same solid, wherever it is in space. -/
def Alike (A B : Set Space) : Prop := ∃ φ : Space ≃ᵢ Space, A = φ '' B

/-- A strip of 40 by 5, 1 thick, rolled to this radius. -/
def strip40 (r : ℝ) (hr : 10 ≤ r) : Roll where
  T := 1
  radius := r
  long := 5
  T_pos := one_pos
  radius_pos := by linarith
  long_nonneg := by norm_num
  wide := 40
  wide_nonneg := by norm_num
  is_open := by
    change (40 : ℝ) ≤ 4 * (r + K r 1 * 1)
    linarith [K_nonneg r 1]

/-- **One flat, two parts.** A strip of 40 by 5, 1 thick, rolled to a radius of 10 or of 1000. The rules make both. They have the same thickness, gap
and limit, no bends, and the same flat, and they are not the same part, wherever they are in space. -/
theorem same_flat_two_parts : ∃ d k : Sheet, d.Sound ∧ k.Sound ∧ d.T = k.T ∧ d.gap = k.gap ∧ d.limit = k.limit ∧ d.bends = k.bends ∧
    ∃ (a : Answer d) (b : Answer k) (B : Set ℂ), (∀ i, a.Rule i) ∧ (∀ i, b.Rule i) ∧ ¬ a.refused ∧ ¬ b.refused ∧ a.left.Nonempty ∧ b.left.Nonempty ∧
      (∀ s, a.blank s = some B) ∧ (∀ s, b.blank s = some B) ∧ ∀ C, Alike a.solid C → ¬ Alike b.solid C := by
  let g := strip40 10 (by norm_num)
  let k := strip40 1000 (by norm_num)
  obtain ⟨a, ha, fa⟩ := g.flat_is_the_strip
  obtain ⟨b, hb, fb⟩ := k.flat_is_the_strip
  have none : ∀ r : Roll, r.sheet.bends = ∅ := by
    intro r; ext x; simp only [Sheet.bends, mem_range, mem_empty_iff_false, iff_false]; rintro ⟨b, _⟩; exact b.elim
  refine ⟨g.sheet, k.sheet, g.is_a_part.1, k.is_a_part.1, rfl, rfl, rfl, (none g).trans (none k).symm, a, b, Roll.strip 40 5, ha, hb,
    Roll.is_made ha, Roll.is_made hb, ⟨((⟨0, le_rfl, g.wide_nonneg⟩, ⟨0, le_rfl, g.long_nonneg⟩) : g.Place), Roll.all_left (ha 4) _⟩,
    ⟨((⟨0, le_rfl, k.wide_nonneg⟩, ⟨0, le_rfl, k.long_nonneg⟩) : k.Place), Roll.all_left (hb 4) _⟩, fa, fb, ?_⟩
  rintro C ⟨φ, ea⟩ ⟨ψ, eb⟩
  -- the ends of the wide one are too far apart for the other
  have p := Roll.outside hb ⟨0, le_rfl, k.wide_nonneg⟩
  have q := Roll.outside hb ⟨40, k.wide_nonneg, le_rfl⟩
  rw [eb] at p q
  obtain ⟨P, hP, eP⟩ := p
  obtain ⟨Q, hQ, eQ⟩ := q
  have lay0 : (1000 : ℝ) ≤ k.layer := by
    change (1000 : ℝ) ≤ 1000 + K 1000 1 * 1
    linarith [K_nonneg 1000 1]
  have lay1 : k.layer ≤ 1001 := by
    change 1000 + K 1000 1 * 1 ≤ 1001
    linarith [K_le_half 1000 1]
  have lay : 0 < k.layer := by linarith
  have far : 1500 ≤ dist P Q ^ 2 := by
    rw [← ψ.dist_eq, eP, eQ, Tube.dist_at]
    change 1500 ≤ ((1000 : ℝ) + 1 - (1000 + 1)) ^ 2 + 2 * ((1000 + 1) * (1000 + 1)) * (1 - cos (0 / k.layer - 40 / k.layer)) + (0 - 0) ^ 2
    rw [zero_div, zero_sub, cos_neg]
    set β := 40 / k.layer with hβ
    have b0 : 40 / 1001 ≤ β := by rw [hβ]; gcongr
    have b1 : β ≤ 1 / 25 := by rw [hβ, div_le_div_iff₀ lay (by norm_num)]; linarith
    have b2 : 0 ≤ β := by linarith
    have c := (abs_le.1 (cos_bound (x := β) (by rw [abs_of_nonneg b2]; linarith))).2
    rw [abs_of_nonneg b2] at c
    have s1 : (40 / 1001 : ℝ) ^ 2 ≤ β ^ 2 := by gcongr
    have s2 : β ^ 2 ≤ 1 / 625 := by nlinarith
    have s3 : β ^ 4 ≤ β ^ 2 * (1 / 625) := by nlinarith [sq_nonneg β]
    nlinarith
  have nP := Roll.inside ha (ea ▸ mem_image_of_mem φ hP)
  have nQ := Roll.inside ha (ea ▸ mem_image_of_mem φ hQ)
  have near : dist P Q ≤ 32 := by
    rw [← φ.dist_eq, dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    change _ ≤ (10 : ℝ) + 1 + 5 at nP nQ
    linarith
  nlinarith [dist_nonneg (x := P) (y := Q)]

/-! ## So the flat cannot be the definition -/

/-- **No way of making the solid from the flat and the bends is right for every part,** even if only parts that the rules make, and that have a flat, are
asked about. `build` can be anything at all. -/
theorem not_from_the_flat : ¬ ∃ build : (thickness gap limit : ℝ) → (bends : Set (ℝ × ℝ)) → (flat : Option (Set ℂ)) → Set Space,
    ∀ d : Sheet, d.Sound → ∀ a : Answer d, (∀ i, a.Rule i) → ¬ a.refused → (∀ s ∈ a.left, a.blank s ≠ none) →
      ∀ s ∈ a.left, Alike a.solid (build d.T d.gap d.limit d.bends (a.blank s)) := by
  rintro ⟨build, right⟩
  obtain ⟨d, k, od, ok, t, g, l, n, a, b, B, ha, hb, ra, rb, ⟨s, hs⟩, ⟨u, hu⟩, fa, fb, no⟩ := same_flat_two_parts
  have p := right d od a ha ra (fun s _ => by rw [fa]; exact Option.some_ne_none B) s hs
  have q := right k ok b hb rb (fun s _ => by rw [fb]; exact Option.some_ne_none B) u hu
  rw [fa, t, g, l, n] at p
  rw [fb] at q
  exact no _ p q

/-- **What a model stores beside the flat is its definition of the part.** Say that it reads something else, of any kind, from the sheet, and that with the
flat and that it is right for every part. Take all parts with the same flat `B`, or all that have none. Then what else it stores gives, by itself, every
one of them. -/
theorem what_else_it_stores_is_the_part {Extra : Type*} (read : Sheet → Extra) (build : Option (Set ℂ) → Extra → Set Space)
    (right : ∀ d : Sheet, d.Shaped → ∀ a : Answer d, (∀ i, a.Rule i) → ∀ s ∈ a.left, Alike a.solid (build (a.blank s) (read d)))
    (B : Option (Set ℂ)) : ∃ make : Extra → Set Space, ∀ d : Sheet, d.Shaped → ∀ a : Answer d, (∀ i, a.Rule i) → ∀ s ∈ a.left, a.blank s = B →
      Alike a.solid (make (read d)) :=
  ⟨build B, fun d ok a h s hs e => e ▸ right d ok a h s hs⟩

end EightRules
