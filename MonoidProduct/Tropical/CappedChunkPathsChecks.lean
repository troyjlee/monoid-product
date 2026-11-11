import MonoidProduct.Tropical.CappedChunkPaths

set_option linter.style.header false

namespace MonoidProduct.Tropical.CappedProduct

-- Empty left and right chunks preserve the shared boundary.
example (p : Fin 1 → Fin 3) (q : Fin 3 → Fin 3)
    (h : p (Fin.last 0) = q 0) (i : Fin 3) :
    chunkPath p q i = q i := by
  simpa only [Nat.zero_add] using chunkPath_right p q h i

example (p : Fin 3 → Fin 3) (q : Fin 1 → Fin 3) (i : Fin 3) :
    chunkPath p q i = p i := by
  exact chunkPath_left p q i

-- Two nontrivial chunks copy the original boundary states.
example : chunkPath (fun i : Fin 3 => i) (fun _ : Fin 3 => (2 : Fin 3))
    (3 : Fin 5) = 2 := by decide

/-- info: 'MonoidProduct.Tropical.CappedProduct.chunkPath_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chunkPath_left
/-- info: 'MonoidProduct.Tropical.CappedProduct.chunkPath_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chunkPath_right
/-- info: 'MonoidProduct.Tropical.CappedProduct.chunkPath_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chunkPath_mem
/-- info: 'MonoidProduct.Tropical.CappedProduct.chunkPath_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chunkPath_weight
/-- info: 'MonoidProduct.Tropical.CappedProduct.cappedLinProd_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cappedLinProd_append
/-- info: 'MonoidProduct.Tropical.CappedProduct.PathRecord.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PathRecord.append
/-- info: 'MonoidProduct.Tropical.CappedProduct.exists_append_pathRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_append_pathRecord

/-- info: 'MonoidProduct.Tropical.CappedProduct.chunkPath_strict_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chunkPath_strict_left

/-- info: 'MonoidProduct.Tropical.CappedProduct.chunkPath_strict_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chunkPath_strict_right

end MonoidProduct.Tropical.CappedProduct
