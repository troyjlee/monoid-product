import MonoidProduct.Tropical.DyadicGaps
import MonoidProduct.Tropical.LocalQueryBase

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Exact original-address words for dyadic products

A bounded original dyadic node is enumerated in order by `u.lo + i`, for
`i : Fin (2^u.height)`. The enumeration is injective and has exactly the node's
original positions as its range. Its linear word product is the actual
recursive node product. This gives the length and physical support needed to
transport concrete local clean factors; an existential unspecified word does
not suffice for this purpose.
-/

namespace MonoidProduct

variable {S : Type} [Fintype S] [DecidableEq S] {k N : ℕ}

/-- A contiguous word, in increasing original-address order. -/
def intervalWord (x : Fin N → S) (a m : ℕ) (h : a + m ≤ N) : Fin m → S :=
  fun i => x ⟨a + i.val, by have := i.isLt; omega⟩

/-- Splitting a contiguous original-address word is exactly tuple append. -/
theorem intervalWord_append (x : Fin N → S) (a m n : ℕ) (h : a + (m + n) ≤ N) :
    intervalWord x a (m + n) h =
      Fin.append (intervalWord x a m (by omega))
        (intervalWord x (a + m) n (by omega)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [intervalWord]
  · simp [intervalWord, Nat.add_assoc]

/-- Products split at a public interval boundary without changing the order
or any original full-record query address. -/
theorem linProd_intervalWord_append (letter : S → TMat k) (x : Fin N → S)
    (a m n : ℕ) (h : a + (m + n) ≤ N) :
    linProd letter (m + n) (intervalWord x a (m + n) h) =
      tmul (linProd letter m (intervalWord x a m (by omega)))
        (linProd letter n (intervalWord x (a + m) n (by omega))) := by
  rw [intervalWord_append x a m n h, pureSwitching_linProd_append]

/-- Changing equal endpoint and length expressions does not change a segment
product; the bound proofs and finite-index casts carry no mathematical data. -/
theorem linProd_intervalWord_congr (letter : S → TMat k) (x : Fin N → S)
    {a b m n : ℕ} {h : a + m ≤ N} {h' : b + n ≤ N}
    (ha : a = b) (hm : m = n) :
    linProd letter m (intervalWord x a m h) = linProd letter n (intervalWord x b n h') := by
  subst b
  subst n
  rfl

/-- A bounded recursive dyadic product is the linear product of its exact
original-address interval, with exactly `2^j` records. -/
theorem nodeProd_eq_intervalWord (letter : S → TMat k) {L : ℕ}
    (x : Fin (2 ^ L) → S) (j p : ℕ) (h : (p + 1) * 2 ^ j ≤ 2 ^ L) :
    nodeProd letter L j p x =
      linProd letter (2 ^ j) (intervalWord x (p * 2 ^ j) (2 ^ j)
        (by simpa [Nat.add_mul] using h)) := by
  induction j generalizing p with
  | zero =>
    have hp : p < 2 ^ L := by simpa using h
    simp [nodeProd_zero_of_lt _ hp, linProd_succ, linProd_zero, intervalWord]
  | succ j ih =>
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
    have hl : (2 * p + 1) * 2 ^ j ≤ 2 ^ L := by
      rw [hpow] at h
      nlinarith [Nat.two_pow_pos j]
    have hr : (2 * p + 1 + 1) * 2 ^ j ≤ 2 ^ L := by
      rw [hpow] at h
      nlinarith
    rw [nodeProd_succ, ih _ hl, ih _ hr]
    rw [linProd_intervalWord_congr letter x (h' := by
      simpa [← hpow, Nat.add_mul] using h) rfl hpow, linProd_intervalWord_append]
    congr 1
    · exact linProd_intervalWord_congr letter x (by rw [pow_succ]; ring) rfl
    · exact linProd_intervalWord_congr letter x (by rw [pow_succ]; ring) rfl

namespace DyadicNode

variable {L : ℕ}

/-- The exact increasing enumeration of a node's original record addresses. -/
def localAddress (u : DyadicNode L) (i : Fin (2 ^ u.height)) : Fin (2 ^ L) :=
  ⟨u.lo + i.val, by
    have hi := i.isLt
    have hu := u.hi_le_length
    simp only [DyadicNode.hi, DyadicNode.lo, Nat.add_mul, one_mul] at *
    omega⟩

/-- The enumeration has no repeated physical record addresses. -/
theorem localAddress_injective (u : DyadicNode L) : Function.Injective u.localAddress := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  dsimp [localAddress] at h
  omega

/-- Local indices are enumerated in the original left-to-right order. -/
theorem localAddress_strictMono (u : DyadicNode L) : StrictMono u.localAddress := by
  intro i j hij
  change u.lo + i.val < u.lo + j.val
  exact Nat.add_lt_add_left hij _

/-- The range of the enumeration is exactly the node's original position set. -/
theorem range_localAddress (u : DyadicNode L) :
    Set.range u.localAddress = (u.positions : Set (Fin (2 ^ L))) := by
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    apply mem_positions_iff.mpr
    change u.lo ≤ u.lo + j.val ∧ u.lo + j.val < u.hi
    have hj := j.isLt
    simp only [DyadicNode.hi, DyadicNode.lo, Nat.add_mul, one_mul] at *
    omega
  · intro hi
    have hi' := mem_positions_iff.mp hi
    have hlen : i.val - u.lo < 2 ^ u.height := by
      simp only [DyadicNode.hi, DyadicNode.lo, Nat.add_mul, one_mul] at hi' ⊢
      omega
    refine ⟨⟨i.val - u.lo, hlen⟩, ?_⟩
    apply Fin.ext
    change u.lo + (i.val - u.lo) = i.val
    omega

/-- The actual recursive node product equals the linear product read through
its exact original-address enumeration. This theorem needs no purity promise. -/
theorem product_eq_linProd_localAddress (u : DyadicNode L) (letter : S → TMat k)
    (x : Fin (2 ^ L) → S) :
    u.product letter x = linProd letter (2 ^ u.height) (fun i => x (u.localAddress i)) := by
  exact nodeProd_eq_intervalWord letter x u.height u.prefix u.hi_le_length

end DyadicNode

namespace Tropical.LocalQuery

open QuantumQueryComplexity

variable {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A] {L : ℕ}

/-- Any local clean word factor lifts to precisely the addresses of an original
dyadic node, with the same cost and zero support everywhere else. -/
theorem supported_nodeWord (u : DyadicNode L) (read : X → Fin (2 ^ L) → S)
    {f : (Fin (2 ^ u.height) → S) → A} {C : ℝ} (hf : HasDual f C) :
    HasSupportedDual read (fun x => f (fun i => read x (u.localAddress i)))
      (u.positions : Set (Fin (2 ^ L))) C := by
  simpa only [u.range_localAddress] using supported_of_local u.localAddress_injective read hf

/-- A previous-width full linear-product factor yields its actual original
node-product factor with the same bound at the exact node length. -/
theorem supported_nodeProduct (u : DyadicNode L) (read : X → Fin (2 ^ L) → S)
    (letter : S → TMat k) {C : ℝ}
    (hprod : HasDual (linProd letter (2 ^ u.height)) C) :
    HasSupportedDual read (fun x => u.product letter (read x))
      (u.positions : Set (Fin (2 ^ L))) C := by
  classical
  simpa only [u.product_eq_linProd_localAddress] using supported_nodeWord u read hprod

end Tropical.LocalQuery

end MonoidProduct
