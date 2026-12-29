import EightRules.Needed
import EightRules.Wording
import EightRules.Corner
import EightRules.AtLeast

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
