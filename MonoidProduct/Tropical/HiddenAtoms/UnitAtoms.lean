import MonoidProduct.Tropical.HiddenAtoms.Interface

set_option linter.style.header false

/-!
# Ordinary unit atoms satisfy the strong hidden-atom interface

The ordinary word `x₀ ⋯ x_{n-1}` is the hidden partition of `[0, n)` in which
every physical position is an atom of mass one.  The payload of the atom
`[i, i + 1)` is a public function `φ` of the record `x_i`.

* `hasProfile_read`: one physical read has the explicit factorization of load
  one at its own address (`readFactor`); `hasProfile_of_read`: a function of
  one record costs at most two, the final output mask of `adv:history`.
* `unit_locate`, `unit_mass`: the containing atom of tick `p < n` is
  `[p, p + 1)` with payload `φ(x_p)`, of mass one.
* `unit_hasLocator`: the containing-atom interface with coefficient `2`.
* `unit_hasScanner`: the size-capped scanner with coefficient `3`.  The set of
  eligible atoms is public; when it is nonempty the cap forces `R ≥ 1/2`, so one
  read costs at most `3 √R`.
* `unit_hasStrongInterface`: the strong interface with `c = 2`, `K = 3/2`.
-/

namespace MonoidProduct.HiddenAtoms

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory Finset

variable {I S X : Type} [Fintype I] [DecidableEq S] [Fintype X]

/-- One physical read of position `q`, on the original oracle. -/
def readFactor [DecidableEq I] (read : X → I → S) (q : I) :
    DualPairOn read Unit (fun x => read x q) where
  u _ i _ := if i = q then 1 else 0
  v _ i _ := if i = q then 1 else 0
  constraint x y := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hq
      exact absurd (Finset.mem_univ q) hq

/-- **One physical read** has load one. -/
theorem hasProfile_read (read : X → I → S) (q : I) :
    HasProfile read (fun x => read x q) (fun _ => 1) := by
  classical
  exact ⟨Unit, inferInstance, readFactor read q, fun x => by simp [readFactor],
    fun x => by simp [readFactor]⟩

/-- **A public function of one physical record** has load at most two. -/
theorem hasProfile_of_read {O : Type} [DecidableEq O] (read : X → I → S) (q : I) (g : X → O)
    (hg : ∀ x y, read x q = read y q → g x = g y) : HasProfile read g (fun _ => 2) := by
  classical
  exact ((hasProfile_read read q).output g hg).mono fun _ => by norm_num

variable {P : Type} [Inhabited P] {n : ℕ}

/-- **Unit atoms**: every position of the word is an atom of mass one, with
payload `φ` of its record. -/
def unitPartition (read : X → Fin n → S) (φ : S → P) : Partition X P where
  lo := 0
  hi := n
  lo_le_hi := Nat.zero_le n
  bd _ := range (n + 1)
  lo_mem _ := mem_range.2 (Nat.succ_pos n)
  hi_mem _ := mem_range.2 (Nat.lt_succ_self n)
  bd_subset _ t ht := mem_Icc.2 ⟨Nat.zero_le t, Nat.lt_succ_iff.1 (mem_range.1 ht)⟩
  pay x s := if h : s < n then φ (read x ⟨s, h⟩) else default

variable {read : X → Fin n → S} {φ : S → P} {x : X} {p : ℕ}

omit [DecidableEq S] [Fintype X] in
theorem unit_mem_bd {t : ℕ} : t ∈ (unitPartition read φ).bd x ↔ t ≤ n := by
  simp [unitPartition]

omit [DecidableEq S] [Fintype X] in
theorem unit_start (hp : p < n) : (unitPartition read φ).start x p = p :=
  Partition.start_of_mem (unit_mem_bd.2 hp.le)

omit [DecidableEq S] [Fintype X] in
theorem unit_stop (hp : p < n) : (unitPartition read φ).stop x p = p + 1 :=
  Partition.stop_eq_of (unit_mem_bd.2 hp) (Nat.lt_succ_self p) fun _ _ hpb => hpb

omit [DecidableEq S] [Fintype X] in
/-- The containing atom of a tick is the position itself, with its record's payload. -/
theorem unit_locate (hp : p < n) :
    (unitPartition read φ).locate x p = (p, p + 1, φ (read x ⟨p, hp⟩)) := by
  simp only [Partition.locate, unit_start hp, unit_stop hp]
  simp [unitPartition, hp]

omit [DecidableEq S] [Fintype X] in
theorem unit_mass (hp : p < n) : (unitPartition read φ).mass x p = 1 := by
  rw [Partition.mass, unit_start hp, unit_stop hp]
  omega

omit [DecidableEq S] [Fintype X] in
/-- The atoms reported by a scan are public: they do not depend on the input. -/
theorem unit_candidates (x y : X) (R a b : ℝ) :
    (unitPartition read φ).candidates x R a b = (unitPartition read φ).candidates y R a b := by
  ext s
  rw [Partition.mem_candidates, Partition.mem_candidates, Partition.mem_starts,
    Partition.mem_starts]
  change (s ∈ range (n + 1) ∧ s < n) ∧ _ ↔ (s ∈ range (n + 1) ∧ s < n) ∧ _
  refine and_congr_right fun hs => ?_
  simp only [Partition.Eligible, Partition.center, unit_stop hs.2, unit_mass hs.2]

variable [DecidableEq P]

/-- **Unit atoms have the containing-atom interface** with coefficient `2`. -/
theorem unit_hasLocator : (unitPartition read φ).HasLocator read 2 := by
  intro p _ hp
  change p < n at hp
  simp only [unit_locate hp, unit_mass hp, Nat.cast_one, Real.sqrt_one, mul_one]
  exact hasProfile_of_read read ⟨p, hp⟩ _ fun x y h => by rw [h]

/-- **Unit atoms have the size-capped scanner** with coefficient `3`. -/
theorem unit_hasScanner : (unitPartition read φ).HasScanner read 3 := by
  classical
  intro R a b hR _
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨Partition.hasProfile_of_isEmpty _ _ _, Partition.hasProfile_of_isEmpty _ _ _⟩
  set C := (unitPartition read φ).candidates x₀ R a b with hCdef
  have hC (x : X) : (unitPartition read φ).candidates x R a b = C := unit_candidates x x₀ R a b
  by_cases hne : C.Nonempty
  · -- the cap forces `R ≥ 1/2`, so one read fits the budget
    obtain ⟨s, hs⟩ := hne
    have hs' := Partition.mem_candidates.1 hs
    have hsn : s < n := hs'.1 |> Partition.mem_starts.1 |>.2
    have hR2 : (2 : ℝ) ≤ 3 * Real.sqrt R := by
      have h1 : (1 : ℝ) ≤ 2 * R := by
        have := hs'.2.2.2
        rwa [unit_mass hsn, Nat.cast_one] at this
      have h2 : (2 / 3 : ℝ) ≤ Real.sqrt R :=
        (Real.le_sqrt (by norm_num) hR.le).2 (by nlinarith)
      linarith
    have hne : C.Nonempty := ⟨s, hs⟩
    have hmn : C.min' hne < n :=
      (Partition.mem_starts.1 (Partition.candidates_subset (min'_mem C hne))).2
    have hMn : C.max' hne < n :=
      (Partition.mem_starts.1 (Partition.candidates_subset (max'_mem C hne))).2
    have hf (x : X) : (unitPartition read φ).firstIn x R a b =
        some (C.min' hne, C.min' hne + 1, φ (read x ⟨C.min' hne, hmn⟩)) := by
      have hx : ((unitPartition read φ).candidates x R a b).Nonempty := (hC x).symm ▸ hne
      simp only [Partition.firstIn, hx, ↓reduceDIte]
      rw [Partition.min'_congr (hC x) hx hne, unit_locate hmn]
    have hl (x : X) : (unitPartition read φ).lastIn x R a b =
        some (C.max' hne, C.max' hne + 1, φ (read x ⟨C.max' hne, hMn⟩)) := by
      have hx : ((unitPartition read φ).candidates x R a b).Nonempty := (hC x).symm ▸ hne
      simp only [Partition.lastIn, hx, ↓reduceDIte]
      rw [Partition.max'_congr (hC x) hx hne, unit_locate hMn]
    refine ⟨?_, ?_⟩
    · simp only [hf]
      exact (hasProfile_of_read read _ _ fun x y h => by rw [h]).mono fun _ => hR2
    · simp only [hl]
      exact (hasProfile_of_read read _ _ fun x y h => by rw [h]).mono fun _ => hR2
  · have hf (x : X) : (unitPartition read φ).firstIn x R a b = none := by
      have hx : ¬ ((unitPartition read φ).candidates x R a b).Nonempty := (hC x).symm ▸ hne
      simp only [Partition.firstIn, hx, ↓reduceDIte]
    have hl (x : X) : (unitPartition read φ).lastIn x R a b = none := by
      have hx : ¬ ((unitPartition read φ).candidates x R a b).Nonempty := (hC x).symm ▸ hne
      simp only [Partition.lastIn, hx, ↓reduceDIte]
    have h0 : (0 : ℝ) ≤ 3 * Real.sqrt R := by positivity
    refine ⟨?_, ?_⟩
    · simp only [hf]
      exact (HasProfile.const read _ fun _ _ => rfl).mono fun _ => h0
    · simp only [hl]
      exact (HasProfile.const read _ fun _ _ => rfl).mono fun _ => h0

/-- **Unit atoms satisfy the strong hidden-atom interface** with `c = 2` and
`K = 3/2`, on the original physical oracle. -/
theorem unit_hasStrongInterface : (unitPartition read φ).HasStrongInterface read 2 (3 / 2) := by
  refine ⟨unit_hasLocator, ?_⟩
  have h : (3 / 2 : ℝ) * 2 = 3 := by norm_num
  rw [h]
  exact unit_hasScanner

end MonoidProduct.HiddenAtoms
