# The eight rules of sheet metal, in Lean

SolidCraft's new sheet metal engine is built against a written contract. Section 2 of it is eight rules that say what a
sheet metal part is. This repo states those rules in Lean 4.35 with Mathlib, and proves things about them. The contract is
up for review in [tangency-labs/solidcraft#34174](https://github.com/tangency-labs/solidcraft/pull/34174), in
`docs/design/sheet-metal/contract.md`. The words here have the same meanings as there.

**These are proofs about the rules, not about the engine's code.** Tests check whether an engine keeps the rules.

A sheet here can have any shape. The rules ask its surface only where a point is and which direction is square to it. Some
geometry is assumed. See [What is assumed](#what-is-assumed) before you rely on `one_answer`.

## The surface is the part, not the flat

This is the main point of the contract, and these proofs are about it. The first five lines get the solid from the surface alone.

| Statement | Name in the code |
|---|---|
| Panels of any shape (flat, rolled, conical, or curved in both directions), with bends along edges of any shape and rips between any of them, have one solid. A round is what a ball touches when it rolls along the edge, and the ball must fit | `Sheet.Rolled.shaped`, `one_solid` |
| Change everything about the flat: what it is, how stretch is measured, and how much is allowed. The solid stays the same | `flat_cannot_move_it` |
| A closed tube is a part: the rules make it, every engine that keeps them makes the same one, and it has no flat. So not every part can come from a flat | `Tube.is_a_part` |
| A flange along a curved edge, on the rim of a tube, to the outside or to the inside, at any turn less than 180°, has one solid. Nothing is assumed | `Rim.one_solid`, `Rim.in_the_round` |
| Any number of tabs and flanges, in any order, on panels of any shape: one solid. A step moves none of the old metal except the strips of its own bends | `Sheet.Made.shaped`, `Sheet.add_solid`, `tab_adds_only_its_metal` |
| Any number of flat panels with straight bends have one solid and at most one flat. Nothing is assumed | `Folded.one_part` |
| A plate with one flange, from start to end: the rules make it, and its flat is as long as the plate, the bend and the flange together. The one in the list of parts is 75.872 | `Bracket.is_made`, `Bracket.blank`, `flange_on_the_page` |

"The ball must fit" means two things: the ball does not cut into the strips, and each place of a strip has one place of the ball's center that is
nearest to it. It is a condition on the part, such as a bend that is not too large for a tight curve in its edge. For a circle, it is proved.

## Can a model start from the flat?

A model can start from the flat in three ways:

| If the model | Then | Name in the code |
|---|---|---|
| makes the solid from the flat, the thickness, the gap, the stretch limit and a table of all bends | it is wrong for some part, whatever it does with them. A strip of 40 x 5 mm, 1 mm thick, can be rolled to a radius of 10 mm or of 1000 mm. Both have the same flat and no bends, and they are two different parts | `same_flat_two_parts`, `not_from_the_flat` |
| cuts the part into pieces, lays each piece flat with its true lengths, and joins them again | it cannot do a ball. Into however many pieces it is cut, one of them does not lie flat, because no piece of a ball does, however small. The same is true for any dome that is a part of a ball | `however_it_is_cut`, `no_piece_of_a_ball`, `ball_is_a_part` |
| also stores something else, such as the radius of each roll or the shape of each dome | what else it stores is its definition of the part. For all parts with one and the same flat, it gives each part by itself | `what_else_it_stores_is_the_part` |

The third line does not say that such a model is wrong. If what else it stores is the full surface, it can keep the rules. But then the surface
defines the part, and the flat comes from it. That is what the contract asks for.

A rolled panel is a panel here, as in the contract. It is not a bend, so it is not in the table of all bends. A model that puts it there is in
the third line.

## What else is proved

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

`Sheet.Shaped` in `Rules.lean` lists what the geometry must give the rules for the solid. `Sheet.Sound` adds one thing for the flat.

| Assumption | Proved for | Open for |
|---|---|---|
| A place on a strip has one nearest point on the round | every bend, straight or curved, where the ball fits | nothing else |
| The two sides of a rip come together at its line and are not endless | every rip where some metal of both sides is nearer than a gap at each place of its line | nothing else |
| The least stretch has one shape. Only the flat needs this | metal that does not stretch | a panel that is curved in both directions, if it can lie flat within the stretch limit |

## What is not covered

- The tools of an app. A step that adds metal is described here by what it gives back: panels, bends and strips. That a tool in an app gives that
  back is for its tests to show.
- A step that makes a rip, such as two flanges that meet at a corner. The rip changes both of them. The corner itself is in the first line above.
- The flat of a part with a curved bend. Its solid is here, and nothing is said about its flat.
- What an engine can do today. The contract lets the new engine refuse a bend along a curved edge until that is covered (9.1). These proofs show that
  the rules already say what such a part is.
- Where the ball touches a panel, where a lap ends, and which flats a piece of metal has are given to the rules here. The rules do
  not work them out. So the hoop and flat ring line in Rule 7 is not here, only the closed tube.
- Rule 6 also lets an engine refuse what section 9 lists as not done yet. That reason is not here.
- The contract ignores a tool that goes in less than 0.01 mm. Here, any contact counts as a cut.
- A lap that ends or changes sides at a vertex (3.1), and the size of a relief (3.3, 3.4). A relief is one of the cuts here.
- A small change makes a small change (4.8). It is proved only for the distance of a rip between flat panels.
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
