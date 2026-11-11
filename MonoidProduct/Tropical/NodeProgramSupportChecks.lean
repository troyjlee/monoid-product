import MonoidProduct.Tropical.NodeProgramSupportWidthFour
import MonoidProduct.Tropical.ExactHistorySupportChecks

set_option linter.style.header false

/-! Exact axiom audits for support-preserving node and saturation composition. -/
/-- info: 'MonoidProduct.DyadicNode.NodeProgram.supported_answer_on_history' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.supported_answer_on_history
/-- info: 'MonoidProduct.DyadicNode.NodeProgram.supported_transcript_of_local' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.supported_transcript_of_local
/-- info: 'MonoidProduct.DyadicNode.NodeProgram.supported_run_of_local' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.supported_run_of_local
/-- info: 'MonoidProduct.DyadicNode.NodeProgram.supported_run_trace' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.NodeProgram.supported_run_trace
/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.program_four_width_supported' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.program_four_width_supported
/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.saturation_program_four_width_supported' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.saturation_program_four_width_supported

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.clipped_program_four_width_supported' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.clipped_program_four_width_supported

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_saturation_program_supported' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_saturation_program_supported

/-- info: 'MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_clipped_saturation_program_supported' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_clipped_saturation_program_supported
