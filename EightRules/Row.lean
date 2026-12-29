import EightRules.Rules

/-!
# Small sheets of a few fibers

`NeededA.lean`, `NeededB.lean` and `Wording.lean` use them.
-/

open Set

namespace EightRules.Needed

/-- A fiber that stands `x` along a line. -/
noncomputable def post (x : ℝ) : Fiber := ⟨EuclideanSpace.single 0 x, EuclideanSpace.single 1 1⟩

theorem post_metal {x : ℝ} {P : Space} (h : P ∈ (post x).metal 1) : P 0 = x := by
  obtain ⟨a, b, _, _, s, rfl⟩ := h
  simp [post]
  rw [← add_mul, s, one_mul]

theorem post_foot (x : ℝ) : (EuclideanSpace.single 0 x : Space) ∈ (post x).metal 1 := left_mem_segment ℝ _ _

theorem post_near {x y e : ℝ} : Near 1 e (post x) (post y) ↔ |x - y| < e := by
  constructor
  · rintro ⟨P, hP, Q, hQ, d⟩
    have := EuclideanSpace.dist_eq P Q
    have c : |P 0 - Q 0| ≤ dist P Q := by
      have := PiLp.norm_apply_le (P - Q) 0
      rwa [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at this
    rw [post_metal hP, post_metal hQ] at c
    exact lt_of_le_of_lt c d
  · intro h
    exact ⟨_, post_foot x, _, post_foot y, by simpa [Real.dist_eq] using h⟩

/-- A sheet of a few fibers in a row. A bend, if there is one, has its round at 5. -/
noncomputable def row (S L : Type) (x : S → ℝ) (role : Role Unit Unit) (beside : S → L → Bool → ℝ → Prop) (tools : List (Set Space)) :
    Sheet where
  T := 1
  gap := 1
  limit := 0
  Spot := S
  drawn s := post (x s)
  linked _ _ := True
  Bend := Unit
  turn _ := 1
  radius _ := 1
  round _ := {post 5}
  Vertex := Unit
  bendAt := id
  follows _ := True
  role _ := role
  Rip := Unit
  Line := L
  rip _ := ()
  runs _ := none
  lapEnd _ := 0
  beside := beside
  onward _ _ _ := False
  tools := tools
  lies len _ M := ∀ s, M s = ((len () * x s : ℝ) : ℂ)
  stretch _ _ _ := 0
  most _ _ _ := 0

section
variable {S L : Type} {x : S → ℝ} {role : Role Unit Unit} {beside : S → L → Bool → ℝ → Prop} {tools : List (Set Space)}

theorem goes {s : S} {b : Unit} {f : Fiber} : (row S L x role beside tools).Goes s b f ↔ f = post 5 := by
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, fun h k => by rw [show h = post 5 from k]⟩

/-- Such a sheet has everything that the rules need, if its rips do. -/
theorem sound (rips : ∀ a : Answer (row S L x role beside tools), a.Rule2 → ∀ l,
    ((row S L x role beside tools).levels a.form l).Nonempty ∧ BddAbove ((row S L x role beside tools).levels a.form l)) :
    (row S L x role beside tools).Sound where
  one_nearest _ h k := (goes.1 h).trans (goes.1 k).symm
  some_nearest _ := ⟨fun _ _ => ⟨_, goes.2 rfl⟩, fun _ _ _ => ⟨_, goes.2 rfl⟩⟩
  rips a h _ l := rips a h l
  one_flat a _ s M M' h h' := ⟨1, 0, by simp, fun t _ => by rw [h.1 t, h'.1 t]; simp⟩

theorem has_flat (a : Answer (row S L x role beside tools)) (h : a.Rule7) {s : S} (hs : s ∈ a.left) :
    ∃ M, a.flat s = some M ∧ ∀ t : S, M t = ((a.length () * x t : ℝ) : ℂ) := by
  have r := h s hs
  cases e : a.flat s with
  | none =>
    simp only [e] at r
    exact absurd ⟨fun t => ((a.length () * x t : ℝ) : ℂ), fun _ => rfl, fun _ _ => le_rfl, le_rfl⟩ r
  | some M => simp only [e] at r; exact ⟨M, rfl, r.1⟩

theorem nothing_stops (a : Answer (row S Empty x role (fun _ l => l.elim) tools)) : a.stopped = ∅ := by
  ext s
  simp only [mem_empty_iff_false, iff_false]
  rintro (⟨l, _⟩ | ⟨_, _, _, _, _, o, _⟩)
  · exact l.elim
  · exact o

theorem all_left (a : Answer (row S Empty x role (fun _ l => l.elim) [])) (h : a.Rule5) (s : S) : s ∈ a.left := by
  refine ⟨by rw [nothing_stops]; exact id, ?_⟩
  rw [h]
  rintro ⟨_, u, hu, _⟩
  exact absurd hu (List.not_mem_nil)

/-- If every fiber that is left stands at `y`, so does all the metal. -/
theorem stands {a : Answer (row S L x role beside tools)} (h : a.Rule1) {y : ℝ} (f : ∀ s ∈ a.left, a.form s = post y) {P : Space}
    (hP : P ∈ a.solid) : P 0 = y := by
  rw [h] at hP
  have c : IsClosed {P : Space | P 0 = y} := isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal (fun Q hQ => ?_) c hP
  obtain ⟨s, hs, k⟩ := mem_iUnion₂.1 hQ
  rw [f s hs] at k
  exact post_metal k

theorem has_metal {a : Answer (row S L x role beside tools)} (h : a.Rule1) {s : S} (hs : s ∈ a.left) {y : ℝ} (f : a.form s = post y) :
    (EuclideanSpace.single 0 y : Space) ∈ a.solid := by
  rw [h]
  exact subset_closure (mem_iUnion₂.2 ⟨s, hs, by rw [f]; exact post_foot y⟩)

/-- Metal at 0 in one and only at 5 in the other: not the same part. -/
theorem differs {a b : Answer (row S L x role beside tools)} (a1 : a.Rule1) (b1 : b.Rule1) (f : ∀ s ∈ a.left, a.form s = post 5) {s : S}
    (hs : s ∈ b.left) (g : b.form s = post 0) : ¬ a.Same b := by
  intro h
  have := stands a1 f (h.1 ▸ has_metal b1 hs g)
  simp at this

end

/-- The other seven rules leave another part: `b` keeps them, and `a` keeps all eight. -/
def Leaves (i : Fin 8) : Prop :=
  ∃ d : Sheet, d.Sound ∧ ∃ a b : Answer d, (∀ j, a.Rule j) ∧ (∀ j, j ≠ i → b.Rule j) ∧ ¬ a.Same b

/-- All the rules but one. -/
theorem but {d : Sheet} {a : Answer d} {i : Fin 8} (h1 : 0 ≠ i → a.Rule1) (h2 : 1 ≠ i → a.Rule2) (h3 : 2 ≠ i → a.Rule3)
    (h4 : 3 ≠ i → a.Rule4) (h5 : 4 ≠ i → a.Rule5) (h6 : 5 ≠ i → a.Rule6) (h7 : 6 ≠ i → a.Rule7) (h8 : 7 ≠ i → a.Rule8) :
    ∀ j, j ≠ i → a.Rule j := by
  intro j hj
  fin_cases j
  exacts [h1 hj, h2 hj, h3 hj, h4 hj, h5 hj, h6 hj, h7 hj, h8 hj]

end EightRules.Needed
