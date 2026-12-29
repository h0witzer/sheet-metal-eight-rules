import EightRules.Row

/-!
# None of the eight rules can be left out: Rules 5 to 8

For each rule, a small sheet and two answers. The first keeps all eight rules. The second keeps the other seven, and is another part.
-/

open Set

namespace EightRules.Needed

noncomputable def apart (s : Bool) : ℝ := if s then 0 else 5

/-- Cuts: an engine that ignores the tool. -/
theorem need5 : Leaves 4 := by
  have ok := sound (S := Bool) (L := Empty) (x := apart) (role := .panel) (beside := fun _ l => l.elim) (tools := [{P | P 0 < 1}])
    fun _ _ l => l.elim
  obtain ⟨a, h⟩ := Answer.an_answer ok
  let b := Answer.finish (row Bool Empty apart .panel (fun _ l => l.elim) [{P | P 0 < 1}]) (fun s => post (apart s)) (fun l => l.elim) ∅
    (Answer.lengths _)
  have in_b : true ∈ b.left := ⟨by rw [nothing_stops]; exact id, id⟩
  refine ⟨_, ok, a, b, h, but (fun _ => Answer.finish1) (fun _ _ => ⟨fun _ => rfl, fun _ e => nomatch e⟩) (fun _ l => l.elim) (fun _ _ _ e => nomatch e) (fun k => absurd rfl k) (fun _ => Answer.finish6) (fun _ => Answer.finish7) (fun _ _ => rfl),
    differs (h 0) Answer.finish1 ?_ in_b (by simp [b, Answer.finish, apart])⟩
  rintro s ⟨n, k⟩
  have f : a.form s = post (apart s) := (h 1 s).1 rfl
  cases s
  · rw [f]; simp [apart]
  · refine absurd ?_ k
    have r5 : a.cut = _ := h 4
    rw [r5]
    refine ⟨n, _, List.mem_singleton.2 rfl, EuclideanSpace.single 0 0, by simp, ?_⟩
    rw [f]
    have z : apart true = 0 := by simp [apart]
    rw [z]
    exact post_foot 0

/-- Refusals: an engine that refuses a good part. -/
theorem need6 : Leaves 5 := by
  have ok := sound (S := Unit) (L := Empty) (x := fun _ => 0) (role := .panel) (beside := fun _ l => l.elim) (tools := []) fun _ _ l => l.elim
  obtain ⟨a, h⟩ := Answer.an_answer ok
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := Answer.all h
  exact ⟨_, ok, a, { a with refused := ¬ a.refused }, h, but (fun _ => h1) (fun _ => h2) (fun _ => h3) (fun _ => h4) (fun _ => h5)
    (fun k => absurd rfl k) (fun _ => h7) (fun _ => h8), fun e => iff_not_self e.2.1⟩

/-- The flat: an engine that gives none. -/
theorem need7 : Leaves 6 := by
  have ok := sound (S := Unit) (L := Empty) (x := fun _ => 0) (role := .panel) (beside := fun _ l => l.elim) (tools := []) fun _ _ l => l.elim
  obtain ⟨a, h⟩ := Answer.an_answer ok
  have l := all_left a (h 4) ()
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := Answer.all h
  refine ⟨_, ok, a, { a with flat := fun _ => none }, h, but (fun _ => h1) (fun _ => h2) (fun _ => h3) (fun _ => h4) (fun _ => h5)
    (fun _ => h6) (fun k => absurd rfl k) (fun _ => h8), fun e => ?_⟩
  obtain ⟨M, m, _⟩ := has_flat a h7 l
  have := e.2.2 () l
  rw [m] at this
  exact this

noncomputable def step (s : Bool) : ℝ := if s then 0 else 1

/-- The length of a bend: an engine whose bends are 1 too long. -/
theorem need8 : Leaves 7 := by
  have ok := sound (S := Bool) (L := Empty) (x := step) (role := .panel) (beside := fun _ l => l.elim) (tools := []) fun _ _ l => l.elim
  obtain ⟨a, h⟩ := Answer.an_answer ok
  let d := row Bool Empty step .panel (fun _ l => l.elim) []
  let b := Answer.finish d (fun s => post (step s)) (fun l => l.elim) (Answer.cuts d (fun s => post (step s)) (fun l => l.elim))
    (fun _ => a.length () + 1)
  have b5 : b.Rule5 := rfl
  refine ⟨_, ok, a, b, h, but (fun _ => Answer.finish1) (fun _ _ => ⟨fun _ => rfl, fun _ e => nomatch e⟩) (fun _ l => l.elim) (fun _ _ _ e => nomatch e) (fun _ => b5) (fun _ => Answer.finish6) (fun _ => Answer.finish7) (fun k => absurd rfl k), fun e => ?_⟩
  have l := all_left a (h 4)
  obtain ⟨M, m, eM⟩ := has_flat a (h 6) (l true)
  obtain ⟨M', m', eM'⟩ := has_flat b Answer.finish7 (all_left b b5 true)
  have s := e.2.2 true (l true)
  rw [m, m'] at s
  obtain ⟨p, q, n, f⟩ := s
  have f0 := f true .refl
  have f1 := f false (.single ⟨l false, trivial⟩)
  rw [eM, eM'] at f0 f1
  have len : b.length () = a.length () + 1 := rfl
  rw [len] at f0 f1
  simp only [step, ite_true, mul_zero, Complex.ofReal_zero, zero_add, Bool.false_eq_true, ite_false, mul_one] at f0 f1
  rw [← f0, add_zero] at f1
  have k := congrArg norm f1
  rw [norm_mul, n, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at k
  have pos : 0 ≤ a.length () := by
    have : a.length () = _ := h 7 ()
    rw [this]
    exact le_trans (by simp) (bendLength_between (turn := 1) (R := 1) (T := 1) (by norm_num) (by norm_num)).1
  rw [abs_of_nonneg pos, abs_of_nonneg (by linarith)] at k
  linarith

end EightRules.Needed
