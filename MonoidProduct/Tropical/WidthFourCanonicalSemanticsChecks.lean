import MonoidProduct.Tropical.WidthFourCanonicalSemantics

set_option linter.style.header false

namespace MonoidProduct.Tropical.WidthFourCanonical

example {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (x : Fin 2 → S) :
    canonicalTripleDescriptor letter x = ⊥ :=
  canonicalTripleDescriptor_short hL x (by omega)

example {n : ℕ} (p q : TriplePositions n) (h : tripleCode p = tripleCode q) : p = q :=
  tripleCode_injective h

end MonoidProduct.Tropical.WidthFourCanonical

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_monotone

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_keyedValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_keyedValue

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_eq_bot_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_eq_bot_iff

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_canonicalTripleDescriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms
  MonoidProduct.Tropical.WidthFourCanonical.tripleDescriptorValue_canonicalTripleDescriptor

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_eq_bot_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_eq_bot_iff

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_short' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_short

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_attained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_attained

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_attaining_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_attaining_optimal

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_min_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_min_code

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_earliest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_earliest

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.tripleCode_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.tripleCode_injective

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_attaining_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_attaining_unique

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_eq_bot_iff_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_eq_bot_iff_top

/-- info: 'MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourCanonical.canonicalTripleDescriptor_spec

