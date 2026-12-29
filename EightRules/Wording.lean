import EightRules.Row

/-!
# Rule 3 as the page worded it before 2026-12-25

One rip with two places on its line. The nearest metal is not straight across: one panel at the first place is near the other panel at the
second place, as on a lid that leans on a tube. -/

open Set

namespace EightRules.Needed

def across (s : Bool × Bool) (l : Bool) (c : Bool) (x : ℝ) : Prop := s = (c, l) ∧ x = 1

noncomputable def skew : Bool × Bool → ℝ
  | (true, true) => 0
  | (false, false) => 1 / 2
  | (true, false) => 10
  | (false, true) => 20

/-- **"Both panels stop the same distance back, just far enough that no metal is nearer than one gap", and nothing more, can have two answers.** Either place
can give way, and each of the two is just far enough. -/
theorem old_wording_two_answers : ∃ d : Sheet, d.Sound ∧ ∃ a : Answer d, (∀ i, a.Rule i) ∧
    ∃ g g' : d.Line → ℝ, g ≠ g' ∧ Answer.OldRule3 d a.form g ∧ Answer.OldRule3 d a.form g' := by
  let d := row (Bool × Bool) Bool skew .panel across []
  have near : ∀ c l m, Near 1 1 (post (skew (c, l))) (post (skew (!c, m))) ↔ l = c ∧ m = !c := by
    intro c l m
    rw [post_near]
    cases c <;> cases l <;> cases m <;> simp [skew] <;> norm_num [abs_lt]
  have ok : d.Sound := sound fun a h l => by
    refine ⟨⟨1, (l, l), l, 1, (!l, !l), !l, 1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, ?_, by simp⟩, 1, ?_⟩
    · rw [(h (l, l)).1 rfl, (h (!l, !l)).1 rfl]
      exact (near l l (!l)).2 ⟨rfl, rfl⟩
    · rintro _ ⟨s, c, x, t, m, y, ⟨_, rfl⟩, _, _, _, rfl⟩
      exact min_le_left _ _
  obtain ⟨a, h⟩ := Answer.an_answer ok
  have f : a.form = fun s => post (skew s) := funext fun s => (h 1 s).1 rfl
  have clear : ∀ g : Bool → ℝ, Answer.Clear d a.form g ↔ 1 ≤ g true ∨ 1 ≤ g false := by
    intro g
    rw [f]
    constructor
    · intro k
      by_contra n
      obtain ⟨p, q⟩ := not_or.1 n
      exact k (true, true) true true 1 (false, false) false 1 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl (not_le.1 p) (not_le.1 q)
        ((near true true false).2 ⟨rfl, rfl⟩)
    · rintro k s l c x t m y ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ _ p q n
      obtain ⟨rfl, rfl⟩ := (near c l m).1 n
      cases l
      · rcases k with k | k
        · exact absurd q (not_lt.2 k)
        · exact absurd p (not_lt.2 k)
      · rcases k with k | k
        · exact absurd p (not_lt.2 k)
        · exact absurd q (not_lt.2 k)
  refine ⟨d, ok, a, h, fun l : Bool => if l then 1 else 0, fun l : Bool => if l then 0 else 1, fun e => ?_, ?_, ?_⟩
  · have := congrFun e true
    simp at this
  · refine ⟨(clear _).2 (Or.inl (by simp)), fun l => by cases l <;> simp, fun g' k z le => funext fun l => ?_⟩
    have l1 := le true
    have l0 := le false
    have z0 := z false
    simp only [ite_true, Bool.false_eq_true, ite_false] at l1 l0
    rcases (clear g').1 k with k | k
    · cases l
      · simpa using le_antisymm l0 z0
      · simpa using le_antisymm l1 k
    · linarith
  · refine ⟨(clear _).2 (Or.inr (by simp)), fun l => by cases l <;> simp, fun g' k z le => funext fun l => ?_⟩
    have l1 := le true
    have l0 := le false
    have z0 := z true
    simp only [ite_true, Bool.false_eq_true, ite_false] at l1 l0
    rcases (clear g').1 k with k | k
    · linarith
    · cases l
      · simpa using le_antisymm l0 k
      · simpa using le_antisymm l1 z0

/-- How far back the one fiber on each side stands: 5 at the first place, 1 at the second. -/
noncomputable def back (l : Bool) : ℝ := if l then 5 else 1
def placed (s : Bool × Bool) (l : Bool) (c : Bool) (x : ℝ) : Prop := s = (c, l) ∧ x = back l
noncomputable def leaning : Bool × Bool → ℝ
  | (false, true) => 0
  | (true, true) => 1 / 2
  | (true, false) => -1 / 2
  | (false, false) => 10

/-- **The old wording can have exactly one answer, and the wording now another one.** The first place has to stop 5 back for the metal straight across
from it. That already clears the second place, so the old wording lets that place stay where it is. The wording now finds the distance of each place by
itself, and stops it 1 back. -/
theorem old_wording_another_answer : ∃ d : Sheet, d.Sound ∧ ∃ a : Answer d, (∀ i, a.Rule i) ∧
    ∃ g : d.Line → ℝ, (∀ g', Answer.OldRule3 d a.form g' ↔ g' = g) ∧ g ≠ fun l => a.stop l true := by
  let d := row (Bool × Bool) Bool leaning .panel placed []
  have near : ∀ c l m, Near 1 1 (post (leaning (c, l))) (post (leaning (!c, m))) ↔
      (l = true ∧ m = true) ∨ (c = true ∧ l = false ∧ m = true) ∨ (c = false ∧ l = true ∧ m = false) := by
    intro c l m
    rw [post_near]
    cases c <;> cases l <;> cases m <;> simp [leaning] <;> norm_num [abs_lt]
  have lev : ∀ a : Answer d, a.Rule2 → ∀ l : Bool, back l ∈ d.levels a.form l ∧ ∀ e ∈ d.levels a.form l, e ≤ back l := by
    intro a h l
    have f : a.form = fun s => post (leaning s) := funext fun s => (h s).1 rfl
    constructor
    · refine ⟨(true, l), true, back l, (false, true), true, 5, ⟨rfl, rfl⟩, ⟨rfl, by simp [back]⟩, rfl, ?_, ?_⟩
      · rw [f]; exact (near true l true).2 (by cases l <;> simp)
      · cases l <;> simp [back]
    · rintro _ ⟨s, c, x, t, m, y, ⟨_, rfl⟩, _, _, _, rfl⟩
      exact min_le_left _ _
  have ok : d.Sound := sound fun a h l => ⟨⟨_, (lev a h l).1⟩, _, fun e he => (lev a h l).2 e he⟩
  obtain ⟨a, h⟩ := Answer.an_answer ok
  have f : a.form = fun s => post (leaning s) := funext fun s => (h 1 s).1 rfl
  have clear : ∀ g : Bool → ℝ, Answer.Clear d a.form g ↔ 5 ≤ g true := by
    intro g
    rw [f]
    constructor
    · intro k
      by_contra n
      exact k (true, true) true true 5 (false, true) true 5 ⟨rfl, by simp [back]⟩ ⟨rfl, by simp [back]⟩ rfl (not_le.1 n) (not_le.1 n)
        ((near true true true).2 (by simp))
    · rintro k s l c x t m y ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ _ p q n
      rcases (near c l m).1 n with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [back] at p q <;> linarith
  refine ⟨d, ok, a, h, fun l : Bool => if l then 5 else 0, fun g' => ?_, fun e => ?_⟩
  · constructor
    · rintro ⟨k, z, least⟩
      refine (least (fun l : Bool => if l then 5 else 0) ((clear _).2 (by simp)) (fun l => by cases l <;> simp) fun l => ?_).symm
      cases l
      · simpa using z false
      · simpa using (clear g').1 k
    · rintro rfl
      refine ⟨(clear _).2 (by simp), fun l => by cases l <;> simp, fun g k z le => funext fun l => ?_⟩
      cases l
      · exact le_antisymm (by simpa using le false) (by simpa using z false)
      · exact le_antisymm (by simpa using le true) (by simpa using (clear g).1 k)
  · have u := (h 2 false).2.unique ⟨fun e he => (lev a (h 1) false).2 e he, fun b hb => hb (lev a (h 1) false).1⟩
    have e0 := congrFun e false
    have e0 : (0 : ℝ) = a.stop false true := by simpa using e0
    rw [u] at e0
    norm_num [back] at e0

end EightRules.Needed
