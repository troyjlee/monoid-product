import Mathlib.Data.Int.Interval

set_option linter.style.header false

/-! # Allowed half-balances in the Dyck recursion -/

namespace MonoidProduct.DyckSharp

/-- The integer interval from `-2W` to `2W`, inclusive. -/
def window (W : ℕ) : Finset ℤ := Finset.Icc (-(2 * W : ℤ)) (2 * W)

end MonoidProduct.DyckSharp
