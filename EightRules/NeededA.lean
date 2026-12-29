import EightRules.Row

/-!
# None of the eight rules can be left out: Rules 1 to 4

For each rule, a small sheet and two answers. The first keeps all eight rules. The second keeps the other seven, and is another part.
-/

open Set

namespace EightRules.Needed

/-- Metal: an engine that gives no metal at all. -/
theorem need1 : Leaves 0 := by
  have ok := sound (S := Unit) (L := Empty) (x := fun _ => 0) (role := .panel) (beside := fun _ l => l.elim) (tools := []) fun _ _ l => l.elim
  obtain ⟨a, h⟩ := Answer.an_answer ok
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := Answer.all h
  refine ⟨_, ok, a, { a with solid := ∅ }, h, but (fun k => absurd rfl k) (fun _ => h2) (fun _ => h3) (fun _ => h4) (fun _ => h5) (fun _ => h6)
    (fun _ => h7) (fun _ => h8), fun e => ?_⟩
  have m := has_metal h1 (all_left a h5 ()) ((h2 ()).1 rfl)
  rw [e.1] at m
  exact m

/-- Joined edges: an engine that leaves the strip where it is drawn. -/
theorem need2 : Leaves 1 := by
  have ok := sound (S := Unit) (L := Empty) (x := fun _ => 0) (role := .strip ()) (beside := fun _ l => l.elim) (tools := []) fun _ _ l => l.elim
  obtain ⟨a, h⟩ := Answer.an_answer ok
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := Answer.all h
  let d := row Unit Empty (fun _ => 0) (.strip ()) (fun _ l => l.elim) []
  let b := Answer.finish d (fun _ => post 0) (fun l => l.elim) (Answer.cuts d (fun _ => post 0) (fun l => l.elim)) (Answer.lengths d)
  have b5 : b.Rule5 := rfl
  exact ⟨d, ok, a, b, h, but (fun _ => Answer.finish1) (fun k => absurd rfl k) (fun _ l => l.elim) (fun _ _ _ e => nomatch e) (fun _ => b5) (fun _ => Answer.finish6) (fun _ => Answer.finish7) (fun _ _ => rfl),
    differs h1 Answer.finish1 (fun s _ => goes.1 ((h2 s).2 () rfl)) (all_left b b5 ()) rfl⟩

/-- The end of a bend: an engine that lets the metal stop where the mark says that it follows. -/
theorem need4 : Leaves 3 := by
  have ok := sound (S := Unit) (L := Empty) (x := fun _ => 0) (role := .past ()) (beside := fun _ l => l.elim) (tools := []) fun _ _ l => l.elim
  obtain ⟨a, h⟩ := Answer.an_answer ok
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := Answer.all h
  let d := row Unit Empty (fun _ => 0) (.past ()) (fun _ l => l.elim) []
  let b := Answer.finish d (fun _ => post 0) (fun l => l.elim) (Answer.cuts d (fun _ => post 0) (fun l => l.elim)) (Answer.lengths d)
  have b5 : b.Rule5 := rfl
  exact ⟨d, ok, a, b, h, but (fun _ => Answer.finish1) (fun _ _ => ⟨fun _ => rfl, fun _ e => nomatch e⟩) (fun _ l => l.elim) (fun k => absurd rfl k) (fun _ => b5) (fun _ => Answer.finish6) (fun _ => Answer.finish7) (fun _ _ => rfl),
    differs h1 Answer.finish1 (fun s _ => goes.1 ((h4 s () rfl).1 trivial)) (all_left b b5 ()) rfl⟩

/-- The two sides of a rip, each with a fiber 1 back from the line, in the same place. The third fiber is far from it. -/
def aside (s : Option Bool) (_ : Unit) (c : Bool) (x : ℝ) : Prop := s = some c ∧ x = 1

noncomputable def spread : Option Bool → ℝ
  | none => 5
  | some _ => 0

/-- Edges that are apart: an engine that keeps no gap. -/
theorem need3 : Leaves 2 := by
  have one : ∀ a : Answer (row (Option Bool) Unit spread .panel aside []), a.Rule2 → ∀ l, (1 : ℝ) ∈ Sheet.levels _ a.form l := by
    intro a h l
    refine ⟨some true, true, 1, some false, l, 1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, ?_, by simp⟩
    rw [(h (some true)).1 rfl, (h (some false)).1 rfl]
    exact post_near.2 (by simp [spread, row])
  have ok := sound (S := Option Bool) (L := Unit) (x := spread) (role := .panel) (beside := aside) (tools := []) fun a h l =>
    ⟨⟨1, one a h l⟩, 1, by
      rintro _ ⟨s, c, x, t, m, y, ⟨_, rfl⟩, _, _, _, rfl⟩
      exact min_le_left _ _⟩
  obtain ⟨a, h⟩ := Answer.an_answer ok
  let b := Answer.finish _ (fun s => post (spread s)) (fun _ _ => 0)
    (Answer.cuts (row (Option Bool) Unit spread .panel aside []) (fun s => post (spread s)) (fun _ _ => 0)) (Answer.lengths _)
  have b5 : b.Rule5 := rfl
  have in_b : some true ∈ b.left := by
    refine ⟨?_, ?_⟩
    · rintro (⟨_, _, y, ⟨_, rfl⟩, k⟩ | ⟨_, _, _, _, _, o, _⟩)
      · exact absurd (show (1 : ℝ) ≤ 0 from k) (by norm_num)
      · exact o
    · rw [b5]
      rintro ⟨_, u, hu, _⟩
      exact absurd hu (List.not_mem_nil)
  refine ⟨_, ok, a, b, h, but (fun _ => Answer.finish1) (fun _ _ => ⟨fun _ => rfl, fun _ e => nomatch e⟩) (fun k => absurd rfl k) (fun _ _ _ e => nomatch e) (fun _ => b5) (fun _ => Answer.finish6) (fun _ => Answer.finish7) (fun _ _ => rfl),
    differs (h 0) Answer.finish1 ?_ in_b rfl⟩
  rintro (_ | c) hs
  · exact (h 1 none).1 rfl
  · refine absurd (Or.inl ⟨(), c, 1, ⟨rfl, rfl⟩, ?_⟩) hs.1
    obtain ⟨e, u, _⟩ := h 2 ()
    have k := u (one a (h 1) ())
    cases c
    · exact e ▸ k
    · exact k

end EightRules.Needed
