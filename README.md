# The eight rules of sheet metal, in Lean

SolidCraft's new sheet metal engine is built against a written contract. Section 2 of it is eight rules that say what a
sheet metal part is. This repo states those rules in Lean 4.35 with Mathlib, and proves things about them. The contract is
up for review in [tangency-labs/solidcraft#34174](https://github.com/tangency-labs/solidcraft/pull/34174), in
`docs/design/sheet-metal/contract.md`. The words here have the same meanings as there.

**These are proofs about the rules, not about the engine's code.** Tests check whether an engine keeps the rules.

A sheet here can have any shape. The rules ask its surface only where a point is and which direction is square to it. Some
geometry is assumed. See [What is assumed](#what-is-assumed) before you rely on the first two lines of this table.

## What is proved

| Statement | Name in the code |
|---|---|
| Two engines that both keep the eight rules make the same part: the same solid, refusal and flats. This uses the assumptions below | `one_answer` |
| The rules do not contradict each other: a sheet that meets the assumptions has an answer that keeps all eight | `an_answer` |
| None of the eight can be left out. Without any one of them, some sheet has a second answer. These sheets are a few fibers in a row, not real parts | `each_rule_needed` |
| The solid follows from Rules 1 to 6 alone. The flat and the bend curve cannot move it | `solid_from_six` |
| Over a rip with no lap, no metal is nearer than one gap, and the rip is just far enough at each place | `gap_kept`, `just_far_enough` |
| Such a rip is exactly one gap wide where it is the farthest back | `exact_where_farthest` |
| If both panels stop the same distance back, no rule can also give exactly one gap everywhere: a slit that turns a corner in a flat plate is more than 1.207 gaps wide there | `not_exact_everywhere`, `opens_at_the_corner` |
| If the same fibers are moved in space, listed in another order or divided in another way, the solid and the refusal are the same (4.1 to 4.5). The flat is not part of this one | `same_part` |
| The stored side makes no difference to a fiber, or to where a strip goes on its round (4.6) | `flip_metal`, `same_from_either_side` |
| Cuts give the same part in any order, and all at once (4.3) | `cuts_in_any_order` |
| Metal that does not stretch has one flat, however it is divided. A closed tube has none | `one_flat`, `closed_tube_has_no_flat` |
| Two flat panels at any turn, with a rip between them, meet all the assumptions, and their rip stops where the contract says | `Angle.sound`, `Angle.stops` |
| Numbers in the contract and its list of parts: 2.707, 2.354, 75.872, the shelves at 60°, 90° and 120°, and 10.345 | `Numbers.lean`, `square_angle` |

## Rule 3 had two answers

This is what the proofs found. An earlier text of Rule 3 said only: "Both panels stop the same distance back, just far
enough that no metal is nearer than one gap." That can have two answers if the nearest metal is not straight across the
rip, because either of two places can give way (`old_wording_two_answers`).

The contract now adds: "Find the distance for each place by itself. Stop both panels that far back along the full rip. Use
the smallest distance that leaves no metal at that place nearer than one gap. The gap is a minimum. It can be wider where
the turn changes along the rip." `Rule3` here is that text.

- If the nearest metal is straight across, the old text had one answer, and the new text gives the same one
  (`old_wording_straight_across`).
- If it is not, the two can differ, even where the old text had only one answer (`old_wording_another_answer`).

These numbers are measured on real parts by our test code. They are not proved here. Sizes are in mm, with a gap of 1:

| Part | Two rims that both passed the old text differ by | Widest gap, old text | Widest gap now |
|---|---|---|---|
| Tube of radius 6, lid at 45° | 0.151 | 1.013 and 1.069 | 1.100 |
| Tray corner, bends of radius 3 and 8 | 0.024 | 1.004 | 1.042 |
| Tube of radius 20, lid at 45° | 0.008 | not measured | 1.004 |

The widest gap is measured from each panel by itself. The nearest metal is never less than one gap.

## What is assumed

`Sheet.Sound` in `Rules.lean` lists what the geometry must give the rules. It is proved for some shapes and assumed for
the others.

| Assumption | Proved for | Open for |
|---|---|---|
| A place on a strip has one nearest point on the round | the section of a round bend | bends where a panel is curved at the edge |
| The panels of a rip come together at its line and part behind it | two flat panels at any turn | all other rips |
| The least stretch has one shape | metal that does not stretch | a panel that is curved in both directions |

## What is not covered

- The tools. No flange, tab or hem is modelled here. The proofs start from a finished sheet: a surface with its marks. That
  every tool can be described that way is a requirement of the contract (5.2), not something proved here.
- What a round looks like, where a lap ends, and which flats a piece of metal has are given to the rules here. The rules do
  not work them out. So the hoop and flat ring line in Rule 7 is not here, only the closed tube.
- Rule 6 also lets an engine refuse what section 9 lists as not done yet. That reason is not here.
- The contract ignores a tool that goes in less than 0.01 mm. Here, any contact counts as a cut.
- A lap that ends or changes sides at a vertex (3.1), and the size of a relief (3.3, 3.4). A relief is one of the cuts here.
- A small change makes a small change (4.8). It is proved only for the distance of a rip between flat panels.
- A real part with a bend, from start to end. The parts of it are proved separately: the round, the map onto it and the
  length.
- That the Lean says what the contract says. A person must compare the two. The rules are `Rule1` to `Rule8` in
  `Rules.lean`.

If you find a place where the Lean and the contract disagree, please open an issue.

## How to check it

```bash
lake exe cache get
lake build
```

`Rests.lean` prints what each proof rests on. Only Lean's own three axioms may be there: `propext`, `Classical.choice` and
`Quot.sound`. A skipped step would show as `sorryAx`.

Most of the Lean was written with Claude. Lean checks the proofs, whoever wrote them. It does not check that the statements
are the right ones, so that is the part to read.

## License

Apache-2.0
