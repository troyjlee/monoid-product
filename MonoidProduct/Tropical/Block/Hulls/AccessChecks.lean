import MonoidProduct.Tropical.Block.Hulls.Access
import MonoidProduct.Tropical.Block.Hulls.Checks

set_option linter.style.header false

/-!
# Regression checks for canonical atom access

* `dmid_last_not_mem`: the midpoint of the last hull `q` is not a delimiter (it is replaced by the
  host end), so the delimiter searches clipped before it see every delimiter they need.
* `visDelims_subset`: visible delimiters are delimiters.
* `firstPair_le`, `lastPair_le`: a pair chosen by a scan is a nonempty interval of mass at most
  `capOf R`; no macroletter of a longer atom is ever computed.
* `macro_firstIn_small`, `macro_lastIn_small`: below scale `1/2` the scans report nothing.
* `single_hull_firstIn`: one hull: the scan at scale `2^D` of `[2^D, 2^D + 1)` reports the single
  atom `[0, 2^(D+1))` with the whole padded word as its macroletter.
* `prepare_lastHull`: preparing the last hull costs `80 A √(2^D)`.
* `restrict_hasStrongInterface`: whole-atom restrictions of the macroletters keep the strong
  interface with the same coefficients (inherited boundary delimiters).
-/

namespace MonoidProduct.BlockTriangular.Hulls.Checks

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.Tropical.ExactHistory

variable {cfg : BlockConfig} {S X : Type} {n D : ℕ} {a : cfg.Diag}
  {letter : S → BlockLetter cfg} {read : X → Fin n → S} {x : X} {q : DyadicNode D}

/-- **The last hull's midpoint is not a delimiter.** -/
theorem dmid_last_not_mem : dmid q ∉ mbd a letter read q x := by
  intro h
  have h1 := dmid_mem q
  have h2 := q.hi_le_length
  rcases (mem_mbd (a := a) (letter := letter) (read := read) (q := q) (x := x)).1 h with
    h0 | h0 | ⟨v, hv, hvq⟩
  · omega
  · rw [pow_succ] at h0
    omega
  · exact absurd hvq (dmid_lt_dmid_of_mem_preHulls hv).ne

/-- Visible delimiters are delimiters. -/
theorem visDelims_subset (h : ℕ) :
    visDelims a letter read q x h ⊆ mbd a letter read q x :=
  (visibleSet_visDelims (m := 0) (Nat.zero_le (2 ^ h))).1

/-- **A pair chosen by the first scan has mass at most the cap.** -/
theorem firstPair_le {R α β : ℝ} {st : ℕ × ℕ}
    (h : firstPair a letter read q x R α β = some st) :
    st.1 < st.2 ∧ st.2 ≤ st.1 + capOf R := by
  unfold firstPair firstDecide at h
  obtain ⟨hok, -⟩ := pick_eq_some h
  exact ⟨hok.1, hok.2.1⟩

/-- **A pair chosen by the last scan has mass at most the cap.** -/
theorem lastPair_le {R α β : ℝ} {st : ℕ × ℕ}
    (h : lastPair a letter read q x R α β = some st) :
    st.1 < st.2 ∧ st.2 ≤ st.1 + capOf R := by
  unfold lastPair lastDecide at h
  obtain ⟨hok, -⟩ := pick_eq_some h
  exact ⟨hok.1, hok.2.1⟩

/-- **Small scales report nothing** (first scan). -/
theorem macro_firstIn_small {R α β : ℝ} (h : 2 * R < 1) :
    (macroPart a letter read q).firstIn x R α β = none :=
  firstIn_eq_none_of_lt h

/-- **Small scales report nothing** (last scan). -/
theorem macro_lastIn_small {R α β : ℝ} (h : 2 * R < 1) :
    (macroPart a letter read q).lastIn x R α β = none :=
  lastIn_eq_none_of_lt h

/-- **One hull**: the single atom, with the whole padded word, is found by a scan. -/
theorem single_hull_firstIn (h : preHulls a letter read q x = ∅) :
    (macroPart a letter read q).firstIn x (2 ^ D) (2 ^ D) (2 ^ D + 1) =
      some (0, 2 ^ (D + 1), wprod letter read x 0 (2 ^ D)) := by
  have hloc := macroPart_single (a := a) (letter := letter) (read := read) (q := q) (x := x) h
  have hstop : (macroPart a letter read q).stop x 0 = 2 ^ (D + 1) :=
    congrArg (fun t => t.2.1) hloc
  have hs0 : 0 ∈ (macroPart a letter read q).starts x :=
    mem_starts.2 ⟨(macroPart a letter read q).lo_mem x, Nat.two_pow_pos _⟩
  rw [← hloc]
  refine firstIn_eq_of (mem_candidates.2 ⟨hs0, ?_⟩) fun _ _ => Nat.zero_le _
  have hm : (macroPart a letter read q).mass x 0 = 2 ^ (D + 1) := by
    rw [mass_of_mem (A := macroPart a letter read q) (mem_starts.1 hs0).1, hstop, Nat.sub_zero]
  have hc : (macroPart a letter read q).center x 0 = 2 ^ D := by
    rw [center, hstop]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]
  · rw [hc]
    linarith
  · rw [hm]
    push_cast
    ring_nf
    exact le_rfl

/-- **Preparing the last hull** (the paid last-hull search of the root window). -/
theorem prepare_lastHull [Finite S] [DecidableEq S] [Fintype X] {A : ℝ}
    (hA : DiagonalRootFamily cfg.Diag A) :
    HasProfile read (fun x => lastHull (D := D) a letter read x 0 (2 ^ D))
      (fun _ => 80 * A * Real.sqrt ((2 ^ D : ℕ) : ℝ)) := by
  simpa using hasProfile_lastHull (D := D) (a := a) (letter := letter) (read := read) (lo := 0)
    hA le_rfl

/-- **Whole-atom restrictions keep the interface**, with the same coefficients: their two
boundary delimiters are shared by every input. -/
theorem restrict_hasStrongInterface [Finite S] [DecidableEq S] [Fintype X] {A C : ℝ}
    (hA : DiagonalRootFamily cfg.Diag A) (hC : 0 ≤ C) (hF : AboveFamily cfg a C)
    (hx : ∀ x, InClass a letter read x) (hq : ∀ x, IsLastHull a letter read x q) {u v : ℕ}
    (huv : u ≤ v) (hu : ∀ x, u ∈ (macroPart a letter read q).bd x)
    (hv : ∀ x, v ∈ (macroPart a letter read q).bd x) :
    ((macroPart a letter read q).restrict u v huv hu hv).HasStrongInterface read
      (16 * scanConst A C) (1 / 16) :=
  (hasStrongInterface_macroPart hA hC hF hx hq).restrict huv hu hv

end MonoidProduct.BlockTriangular.Hulls.Checks
