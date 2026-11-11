import MonoidProduct.Tropical.ExactHistory

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Original-coordinate support for exact adaptive histories. Both vector
families vanish outside the input's selected support. Orthogonal branch tags
preserve this invariant directly; no truncation of a finished dual is used. -/

namespace MonoidProduct.Tropical.ExactHistory
open QuantumQueryComplexity
open scoped BigOperators
variable {I S X A O : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
  [Fintype X] [DecidableEq X] [DecidableEq A] [DecidableEq O]

/-- A pointwise load profile with both families supported on original addresses,
allowing the support to depend on the input. -/
def HasSupportedProfile (read : X → I → S) (f : X → A)
    (support : X → Set I) (c : X → ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (Q : DualPairOn read K f),
    IsProfile Q c ∧ ∀ x i k, i ∉ support x → Q.u x i k = 0 ∧ Q.v x i k = 0

namespace HasSupportedProfile
variable {read : X → I → S} {f : X → A} {c d : X → ℝ} {s t : X → Set I}

/-- Forgetting support leaves the same factors and loads. -/
theorem hasProfile (h : HasSupportedProfile read f s c) : HasProfile read f c := by
  obtain ⟨K, hK, Q, hc, _⟩ := h
  exact ⟨K, hK, Q, hc⟩

/-- Constant outputs have empty-dimensional factors, supported anywhere. -/
theorem const (read : X → I → S) (f : X → A) (hf : ∀ x y, f x = f y)
    (s : X → Set I) : HasSupportedProfile read f s (fun _ => 0) := by
  refine ⟨Empty, inferInstance, DualPairOn.const read f hf, ?_, ?_⟩
  · constructor <;> intro x <;> simp [DualPairOn.const]
  · intro x i k; exact isEmptyElim k

/-- Increasing loads and supports requires no change to the factors. -/
theorem mono (h : HasSupportedProfile read f s c) (hc : ∀ x, c x ≤ d x)
    (hs : ∀ x, s x ⊆ t x) : HasSupportedProfile read f t d := by
  obtain ⟨K, hK, Q, hQ, hS⟩ := h
  exact ⟨K, hK, Q, ⟨fun x => (hQ.1 x).trans (hc x),
    fun x => (hQ.2 x).trans (hc x)⟩, fun x i k hi => hS x i k (fun h => hi (hs x h))⟩

/-- Promise restriction preserves both original-coordinate support families. -/
theorem comap {Y : Type} [Fintype Y] [DecidableEq Y]
    (h : HasSupportedProfile read f s c) (e : Y → X) :
    HasSupportedProfile (fun y => read (e y)) (fun y => f (e y))
      (fun y => s (e y)) (fun y => c (e y)) := by
  obtain ⟨K, hK, Q, hc, hs⟩ := h
  exact ⟨K, hK, Q.comap e, ⟨fun y => hc.1 (e y), fun y => hc.2 (e y)⟩,
    fun y => hs (e y)⟩

/-- Equal output kernels preserve support without an extra cost. -/
theorem ofKer (h : HasSupportedProfile read f s c) {g : X → O}
    (hker : ∀ x y, f x = f y ↔ g x = g y) : HasSupportedProfile read g s c := by
  obtain ⟨K, hK, Q, hc, hs⟩ := h
  exact ⟨K, hK, Q.ofKer hker, hc, hs⟩

/-- A selected adaptive branch adds its own support and cost to the retained
history. This is valid for arbitrary input-dependent supports on both sides. -/
theorem descriptorCompose [Fintype A] {g : X → O}
    (hQ : HasSupportedProfile read f s c)
    (hR : ∀ a, HasSupportedProfile (fiberRead read f a)
      (fun z => g z.val) (fun z => t z.val) (fun z => d z.val)) :
    HasSupportedProfile read (fun x => (f x, g x)) (fun x => s x ∪ t x)
      (fun x => c x + d x) := by
  obtain ⟨K₀, hK₀, Q, hQc, hQs⟩ := hQ
  choose K hK R hRc hRs using hR
  let := hK
  refine ⟨K₀ ⊕ Σ a, K a, inferInstance, Q.descriptorCompose R, ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [DualPairOn.descriptorCompose_sum_u_sq]
    exact add_le_add (hQc.1 x) ((hRc (f x)).1 ⟨x, rfl⟩)
  · intro x
    rw [DualPairOn.descriptorCompose_sum_v_sq]
    exact add_le_add (hQc.2 x) ((hRc (f x)).2 ⟨x, rfl⟩)
  · intro x i k hi
    have hs : i ∉ s x := fun h => hi (Or.inl h)
    have ht : i ∉ t x := fun h => hi (Or.inr h)
    cases k with
    | inl k => exact hQs x i k hs
    | inr p =>
      rcases p with ⟨a, k⟩
      by_cases ha : f x = a
      · simpa [DualPairOn.descriptorCompose, tagVec, ha] using hRs a ⟨x, ha⟩ i k ht
      · simp [DualPairOn.descriptorCompose, tagVec, ha]

/-- The single final output mask preserves supports and doubles both loads. -/
theorem output (h : HasSupportedProfile read f s c) (g : X → O)
    (hdet : ∀ x y, f x = f y → g x = g y) :
    HasSupportedProfile read g s (fun x => 2 * c x) := by
  classical
  let : Fintype (Set.range g) := Fintype.ofFinite _
  let g₀ : X → Set.range g := fun x => ⟨g x, x, rfl⟩
  have hd : ∀ x y, f x = f y → g₀ x = g₀ y :=
    fun x y hxy => Subtype.ext (hdet x y hxy)
  obtain ⟨K, hK, Q, hc, hs⟩ := h
  have hout : HasSupportedProfile read g₀ s (fun x => 2 * c x) := by
    refine ⟨K × Option (Set.range g), inferInstance, maskOutput Q g₀ hd, ⟨?_, ?_⟩, ?_⟩
    · intro x; rw [maskOutput_sum_u_sq]
      exact mul_le_mul_of_nonneg_left (hc.1 x) (by norm_num)
    · intro x; rw [maskOutput_sum_v_sq]
      exact mul_le_mul_of_nonneg_left (hc.2 x) (by norm_num)
    · intro x i k hi
      simp [maskOutput, (hs x i k.1 hi).1, (hs x i k.1 hi).2]
  exact hout.ofKer fun x y => Subtype.ext_iff
end HasSupportedProfile

/-- Addresses selected in the first `j` stages; the empty history has no support. -/
def prefixSupport {m : ℕ} (s : Fin m → X → Set I) (j : ℕ) (x : X) : Set I :=
  {i | ∃ k : Fin m, k.val < j ∧ i ∈ s k x}

/-- Exact-history induction preserves the union of supports actually selected
by each input, not the union of all possible branches. -/
theorem supported_preTrans [Fintype A] {m : ℕ} {read : X → I → S}
    (answer : Fin m → X → A) (a₀ : A) (c : Fin m → X → ℝ)
    (s : Fin m → X → Set I)
    (hlocal : ∀ (j : Fin m) (t : Fin m → A),
      HasSupportedProfile (fiberRead read (preTrans answer a₀ j.val) t)
        (fun z => answer j z.val) (fun z => s j z.val) (fun z => c j z.val)) :
    ∀ j : ℕ, j ≤ m → HasSupportedProfile read (preTrans answer a₀ j)
      (prefixSupport s j) (prefixLoad c j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact (HasSupportedProfile.const read _ (fun x y => by
      funext i; simp [preTrans]) _).mono (fun x => by simp) (fun x => Set.Subset.refl _)
  | succ j ih =>
    intro hj
    have hjm : j < m := hj
    have hs := (ih (Nat.le_of_succ_le hj)).descriptorCompose
      (g := fun x => answer ⟨j, hjm⟩ x)
      (d := fun x => c ⟨j, hjm⟩ x) (fun t => hlocal ⟨j, hjm⟩ t)
    have hr := hs.ofKer (g := preTrans answer a₀ (j + 1)) fun x y => by
      rw [Prod.mk.injEq]; exact preTrans_succ_iff answer a₀ hjm x y
    refine hr.mono (fun x => (prefixLoad_succ c hjm x).symm.le) ?_
    intro x i hi
    rcases hi with ⟨k, hk, hi⟩ | hi
    · exact ⟨k, Nat.lt_succ_of_lt hk, hi⟩
    · exact ⟨⟨j, hjm⟩, Nat.lt_succ_self j, hi⟩

/-- Full exact transcript with selected-support union and exact additive loads. -/
theorem supported_transcript [Fintype A] {m : ℕ} {read : X → I → S}
    (answer : Fin m → X → A) (a₀ : A) (c : Fin m → X → ℝ)
    (s : Fin m → X → Set I)
    (hlocal : ∀ (j : Fin m) (t : Fin m → A),
      HasSupportedProfile (fiberRead read (preTrans answer a₀ j.val) t)
        (fun z => answer j z.val) (fun z => s j z.val) (fun z => c j z.val)) :
    HasSupportedProfile read (fun x j => answer j x) (fun x => ⋃ j, s j x)
      (fun x => ∑ j, c j x) := by
  have h := supported_preTrans answer a₀ c s hlocal m le_rfl
  have heq (x : X) : preTrans answer a₀ m x = fun j => answer j x := by
    funext j; simp [preTrans, j.isLt]
  have hr := h.ofKer (g := fun x j => answer j x) fun x y => by rw [heq x, heq y]
  exact hr.mono (fun x => (prefixLoad_full c x).le)
    (fun x i ⟨j, _, hi⟩ => Set.mem_iUnion.mpr ⟨j, hi⟩)
end MonoidProduct.Tropical.ExactHistory
