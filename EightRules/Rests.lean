import EightRules.Needed
import EightRules.Wording
import EightRules.Corner
import EightRules.AtLeast
import EightRules.Rim
import EightRules.NoFlat
import EightRules.FlatFirst
import EightRules.Ball
import EightRules.Tools
import EightRules.Bracket

/-! What each proof rests on. Lean's own three axioms are `propext`, `Classical.choice` and `Quot.sound`. A step that was skipped would
show here as `sorryAx`. -/

open EightRules

#print axioms Answer.one_answer
#print axioms Answer.an_answer
#print axioms Needed.each_rule_needed
#print axioms Answer.solid_from_six
#print axioms Answer.gap_kept
#print axioms Answer.just_far_enough
#print axioms Answer.old_wording_straight_across
#print axioms Needed.old_wording_two_answers
#print axioms Needed.old_wording_another_answer
#print axioms Answer.cuts_in_any_order
#print axioms Retells.same_part
#print axioms same_from_either_side
#print axioms nearest_on_round
#print axioms Patches.one_flat
#print axioms closed_tube_has_no_flat
#print axioms Angle.sound
#print axioms Angle.old_wording_agrees
#print axioms square_angle
#print axioms flange_blank
#print axioms whole_lap
#print axioms opens_at_the_corner
#print axioms not_exact_everywhere
#print axioms Answer.exact_where_farthest
#print axioms Answer.one_solid
#print axioms flat_cannot_move_it
#print axioms nearest_on_rolled
#print axioms Sheet.Rolled.shaped
#print axioms one_surface
#print axioms Rim.one_solid
#print axioms Rim.in_the_round
#print axioms Tube.is_a_part
#print axioms Roll.is_a_part
#print axioms same_flat_two_parts
#print axioms not_from_the_flat
#print axioms what_else_it_stores_is_the_part
#print axioms no_piece_of_a_ball
#print axioms however_it_is_cut
#print axioms ball_is_a_part
#print axioms Sheet.add_solid
#print axioms Sheet.tab_adds_only_its_metal
#print axioms Sheet.Made.shaped
#print axioms any_number
#print axioms Sheet.Straight.one_part
#print axioms Folded.one_part
#print axioms Bracket.is_made
#print axioms Bracket.blank
#print axioms flange_on_the_page
