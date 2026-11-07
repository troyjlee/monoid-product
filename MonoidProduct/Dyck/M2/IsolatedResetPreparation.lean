import MonoidProduct.Dyck.M2.ResetPadding
import MonoidProduct.Dyck.M2.StratifiedScaleSuccess

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

/-! # The actual isolated-reset preparation on the original physical word -/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped

/-- The isolation mask is deliberately sparser than the estimated reset scale. -/
def isolationBlock (b : ℕ) : ℕ := 1024 * b

/-- A fresh isolation mask, actual finite shrinking search, original-oracle padding
simulation, and total signed-output decoding. -/
noncomputable def isolatedResetPreparation {n b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    Preparation (Fin n) LazyLetter (ResetOutput n) :=
  let B := isolationBlock b
  let k := paddingBlocks n B
  (simulatePaddedPreparation hn (stratifiedIsolationFinder (k := k)
    (show 0 < B by dsimp [B, isolationBlock]; omega) (1073741824 * k) 12)).relabel
      (unpadResetOutput n)

/-- Good scale estimates give the fixed isolation-density range required by the actual finder. -/
theorem isolationBlock_density {m b : ℕ} (hb : 0 < b)
    (hlo : (m : ℝ) / 256 < b) (hhi : b ≤ 256 * m) :
    (1 / 262144 : ℝ) ≤ (m : ℝ) / isolationBlock b ∧
      (m : ℝ) / isolationBlock b ≤ 1 / 2 := by
  have hB : (0 : ℝ) < isolationBlock b := by dsimp [isolationBlock]; positivity
  have hhi' : (b : ℝ) ≤ 256 * m := by exact_mod_cast hhi
  constructor
  · apply (le_div_iff₀ hB).mpr
    unfold isolationBlock
    push_cast
    linarith
  · apply (div_le_iff₀ hB).mpr
    unfold isolationBlock
    push_cast
    linarith

/-- With any good estimate, the original-oracle preparation has fixed probability
of an exactly valid, balanced signed reset, for every terminal cutoff. -/
theorem isolatedResetPreparation_good {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (M : ℕ) (x : M2Word n)
    (hlo : (resetCount x : ℝ) / 256 < b) (hhi : b ≤ 256 * resetCount x) :
    (1 / 4000000 : ℝ) ≤ prepEventMass (isolatedResetPreparation hn hb) x
      (fun p => resetOutputValid M x p ∧ ResetProgress M x p) := by
  let B := isolationBlock b
  have hB : 0 < B := by dsimp [B, isolationBlock]; omega
  let k := paddingBlocks n B
  have hk : 0 < k := paddingBlocks_pos n B
  have hN : n ≤ k * B := (blockPaddedLength_bounds n hB).1
  have hm : resetCount (paddedWord (k * B) x) = resetCount x := resetCount_paddedWord hN x
  have hd := isolationBlock_density hb hlo hhi
  have hs := stratifiedIsolationFinder_central_constant hk hB (paddedWord (k * B) x)
    (by simpa only [hm] using hd.1) (by simpa only [hm] using hd.2)
  have ht := prepEventMass_mono (stratifiedIsolationFinder hB (1073741824 * k) 12)
    (paddedWord (k * B) x)
    (fun p hp => unpad_central_progress hN M x p hp)
  have hall := hs.trans ht
  change _ ≤ prepEventMass ((simulatePaddedPreparation hn
    (stratifiedIsolationFinder hB (1073741824 * k) 12)).relabel (unpadResetOutput n)) x _
  rw [prepEventMass_relabel]
  unfold prepEventMass
  simp only [simulatePaddedPreparation_prob]
  exact hall

end MonoidProduct.M2
