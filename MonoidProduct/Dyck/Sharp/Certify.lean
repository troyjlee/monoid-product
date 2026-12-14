import MonoidProduct.Dyck.Sharp.Machine

set_option linter.style.header false

/-!
# The five-walk certificate

The negative vector remembers two walks. Its squared norm counts three
walks, since the two copies share their central word. The positive vector
remembers three, giving five in the squared norm. Edge weights 8, 9 and 10
make the ratio exceed 16 times the word length.

All arithmetic below reduces in the kernel. Splitting the control states
before a recursive call makes equal table entries syntactically identical.
-/

namespace MonoidProduct.DyckSharp.Certificate

private def canon (a : Bool × Bool) (f : Bool × Bool → ℕ) : ℕ :=
  if a.1 then (if a.2 then f (true, true) else f (true, false))
  else if a.2 then f (false, true) else f (false, false)

private theorem canon_eq (a : Bool × Bool) (f : Bool × Bool → ℕ) : canon a f = f a := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rfl

private noncomputable def fast : ℕ → ℤ → Bool × Bool → Bool × Bool → ℕ :=
  Nat.rec (fun z a b => pos.stop z a * pos.stop z b) fun _ g =>
    Machine.tab fun z a b => canon a fun i => canon b fun j =>
      pos.pair g z i j false + pos.pair g z i j true

private theorem fast_eq : fast = pos.gram := by
  unfold fast Machine.gram
  simp only [canon_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- The exact integers in the last layer have more than four hundred digits.
/-- The two pre-normalization squared norms satisfy the required integer ratio. -/
theorem ratio : 0 < neg.gram 187 5 false false ∧
    16 * 187 * neg.gram 187 5 false false ≤ pos.gram 187 4 (false, false) (false, false) := by
  rw [← fast_eq]
  decide +kernel

end MonoidProduct.DyckSharp.Certificate
