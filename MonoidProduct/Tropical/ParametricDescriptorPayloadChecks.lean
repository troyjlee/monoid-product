import MonoidProduct.Tropical.ParametricDescriptorPayload
set_option linter.style.header false

namespace MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload

/-! Exact proof-axiom guards for generic original-input descriptor payloads. -/

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.labels_descriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms labels_descriptor

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.output_bad_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms output_bad_labels

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.output_bad_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms output_bad_geometry

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.supported_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_fiber

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.output_descriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms output_descriptor

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload.supported_locator_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_locator_payload

end MonoidProduct.Tropical.LocalQuery.ParametricDescriptorPayload
