/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Auinger.Generation

/-!
# Regression checks for the marker embedding and Auinger's theorem

* **Rank-zero labels need the markers** (Auinger, Forum Math. 26 (2014), proof of Lemma 3.1,
  p. 12). `cupCup ∈ J₂` (an upper and a lower cup) has rank zero and is fixed by rotation.
  `zeroIdentity` and `zeroCup` label every string of the frames `1` and `cupCup` of `J₂` by
  `cupCup`. The cabling without markers sends both to the same diagram of `J₄`
  (`cable_zeroIdentity_eq_zeroCup`), although the frames differ; the marker embedding
  separates them (`jonesCabling_zeroIdentity_ne_zeroCup`).
* The two markers (`jonesCabling_mate_marker_last`: the last vertex of block `v` is joined to
  vertex `0` of block `mate v`) and the block restriction read from the partner block, which is
  the rotated padded label (`jonesCabling_mate_partner`, Auinger's
  `Φ(ξ)|_(c_b,c_a) = (Φ(ξ)|_(c_a,c_b))^ρ`).
* The marker embedding preserves the identity (`jonesCabling_one`).
* Unconditional divisions: the two-bit reset cascade divides `J₂₅`
  (`divides_resetCascade_two`), and the three-bit cascade divides `J₁₃₅`
  (`divides_resetCascade_three`).
-/

namespace MonoidProduct.Jones.Auinger.GenerationChecks

open Diagram Labelled MonoidProduct.KrohnRhodes MonoidProduct.BlockTriangular

/-! ### Rank-zero labels -/

/-- The rank-zero diagram of `J₂`: the upper cup `U0 U1` and the lower cup `D0 D1`. -/
def cupCup : Diagram 2 where
  mate := (![1, 0, 3, 2] : Fin 4 → Fin 4)
  involutive := by intro v; revert v; decide
  no_fixed := by decide
  noncrossing := by decide

theorem cupCup_ne_one : cupCup ≠ 1 := fun h =>
  absurd (congrArg (fun d : Diagram 2 => d.mate 0) h : cupCup.mate 0 = (identity 2).mate 0)
    (by decide)

theorem rotate_cupCup : cupCup.rotate = cupCup := by
  apply Diagram.ext
  funext v
  rw [rotate_mate]
  revert v
  decide

theorem rank_cupCup : cupCup.rank = 0 := by decide

/-- Every string of the frame `d` labelled `cupCup`. -/
def zeroLabels (d : Diagram 2) : LabelledJones (Diagram 2) 2 where
  diagram := d
  label _ := cupCup
  label_mate _ := rotate_cupCup.symm

/-- The identity frame, every string labelled `cupCup`. -/
def zeroIdentity : LabelledJones (Diagram 2) 2 := zeroLabels (identity 2)

/-- The frame `cupCup`, every string labelled `cupCup`. -/
def zeroCup : LabelledJones (Diagram 2) 2 := zeroLabels cupCup

theorem zeroIdentity_ne_zeroCup : zeroIdentity ≠ zeroCup := fun h =>
  cupCup_ne_one (congrArg LabelledJones.diagram h).symm

/-- **Without the markers the frame is lost**: rank-zero labels keep every string inside its
block, so the cabling forgets the frame. -/
theorem cable_zeroIdentity_eq_zeroCup : cable zeroIdentity = cable zeroCup := by
  apply Diagram.ext
  funext y
  obtain ⟨x, rfl⟩ := (blockEquiv 2 2).surjective y
  rw [cable_mate_blockEquiv, cable_mate_blockEquiv]
  congr 1
  revert x
  decide

/-- **The markers recover the frame.** -/
theorem jonesCabling_zeroIdentity_ne_zeroCup :
    jonesCabling 2 2 zeroIdentity ≠ jonesCabling 2 2 zeroCup := fun h =>
  zeroIdentity_ne_zeroCup (jonesCabling_injective 2 2 h)

/-! ### Markers and block restrictions -/

/-- The second marker: the last vertex of block `v` is joined to vertex `0` of block
`mate v`. -/
theorem jonesCabling_mate_marker_last {n m : ℕ} (D : LabelledJones (Diagram n) m)
    (v : Fin (2 * m)) :
    (jonesCabling n m D).mate (blockEquiv (n + 2) m (v, Fin.last (n + 1))) =
      blockEquiv (n + 2) m (D.diagram.mate v, 0) := by
  have h := jonesCabling_mate_marker n D (D.diagram.mate v)
  rw [D.diagram.involutive] at h
  rw [← h, (jonesCabling n m D).involutive]

/-- From the partner block a frame string reads the rotated padded label. -/
theorem jonesCabling_mate_partner {n m : ℕ} (D : LabelledJones (Diagram n) m)
    (v : Fin (2 * m)) (j : Fin (n + 2)) :
    (jonesCabling n m D).mate (blockEquiv (n + 2) m (D.diagram.mate v, j)) =
      blockEquiv (n + 2) m
        (cport (D.diagram.mate v) v ((Diagram.pad (D.label v)).rotate.mate (upper j))) := by
  rw [jonesCabling_mate, D.diagram.involutive, D.label_mate, star_eq_rotate, pad_rotate]

theorem jonesCabling_one (n m : ℕ) : jonesCabling n m 1 = 1 := map_one _

/-! ### Unconditional divisions -/

theorem divides_resetCascade_two : Divides (resetCascade 2) (Diagram 25) :=
  divides_resetCascade_jones 2

theorem divides_resetCascade_three : Divides (resetCascade 3) (Diagram 135) :=
  divides_resetCascade_jones 3

end MonoidProduct.Jones.Auinger.GenerationChecks
