import EightRules.NeededA
import EightRules.NeededB

namespace EightRules.Needed

/-- **None of the eight can be left out.** Without any one of them, some part has a second answer that the other seven let through. -/
theorem each_rule_needed (i : Fin 8) : Leaves i := by
  fin_cases i
  exacts [need1, need2, need3, need4, need5, need6, need7, need8]

end EightRules.Needed
