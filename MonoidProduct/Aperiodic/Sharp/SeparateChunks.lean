import MonoidProduct.Aperiodic.Sharp.SeparatePiece

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Independent piece transcripts and one adaptive continuation

Split a physical word into short contiguous pieces. Recover all cheap
descriptors on a single history. On each resulting fibre the product
hypothesis bounds the cost of the continuation. The bound on the value of
each piece is needed only at shorter lengths.
-/

namespace MonoidProduct.Sharp.Separate
open BlockTriangular QuantumQueryComplexity Tropical.ExactHistory

variable {M T : Type} [Monoid M] [Monoid T] [Fintype M] [DecidableEq M] [DecidableEq T]
  {I : Finset M} {φ : M →* T} {A D E : ℝ}
  {S : Type} [Fintype S] [DecidableEq S] {m n : ℕ}

private theorem joint {v : (Fin n → S) → Fin m → M} {C : ℝ}
    (hp : ∀ i, ∃ (Y : Type) (_ : DecidableEq Y) (f : (Fin n → S) → Y),
       HasDual f C ∧ ∀ x y, f x = f y → Compatible I φ (v x i) (v y i))
    (s : Finset (Fin m)) :
    ∃ (Y : Type) (_ : DecidableEq Y) (f : (Fin n → S) → Y),
      HasProfile id f (fun _ => s.card * C) ∧
      ∀ x y, f x = f y → ∀ i ∈ s, Compatible I φ (v x i) (v y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, fun _ => (), ?_, ?_⟩
    · simpa using HasProfile.const (id : (Fin n → S) → Fin n → S) (fun _ => ()) (fun _ _ => rfl)
    · simp
  | @insert i s hi ih =>
    obtain ⟨Y, dY, f, hf, hf'⟩ := ih
    obtain ⟨Z, dZ, g, hg, hg'⟩ := hp i
    refine ⟨Y × Z, inferInstance, fun x => (f x, g x), ?_, ?_⟩
    · simpa [Finset.card_insert_of_notMem hi, add_mul] using
        hf.pair (HasProfile.of_hasDualOn hg.hasDualOn)
    · intro x y e j hj
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hg' x y e₂
      · exact hf' x y e₁ j hj

private theorem combine (hcost : SeparatedCost I φ E)
    {v : (Fin n → S) → Fin m → M} {C B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ i, ∃ (Y : Type) (_ : DecidableEq Y) (f : (Fin n → S) → Y),
       HasDual f C ∧ ∀ x y, f x = f y → Compatible I φ (v x i) (v y i))
    (hv : ∀ i, HasDual (fun x => v x i) B) :
    HasDual (fun x => orderedProd (v x)) (2 * (m * C + E * B)) := by
  classical
  obtain ⟨Y, dY, f, hf, hf'⟩ := joint hp Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hf
  have hs := hf.seq (g := fun x => orderedProd (v x)) (d := fun _ => E * B) fun b =>
    hcost (fun x : {x // f x = b} => x.1) (fun x => v x.1) B hB
      (fun i => HasProfile.of_hasDualOn ((hv i).restrictToOn _))
      (fun i x y => hf' x.1 y.1 (x.2.trans y.2.symm) i (Finset.mem_univ _))
  exact HasDual.of_hasDualOn_id
    ((hs.output _ (fun x y e => congrArg Prod.snd e)).hasDualOn fun _ => le_rfl)

private def cut (n b i : ℕ) := min n (i * b)

private theorem cut_step (n b i : ℕ) :
    cut n b i ≤ cut n b (i + 1) ∧ cut n b (i + 1) ≤ n ∧ cut n b (i + 1) - cut n b i ≤ b := by
  unfold cut
  rw [Nat.succ_mul]
  omega

private def chunks (l : S → M) (m b : ℕ) (x : Fin n → S) (i : Fin m) : M :=
  winProd l x (cut n b i) (cut n b (i + 1))

private theorem chunks_eq (l : S → M) (x : Fin n → S) {b : ℕ} (h : n ≤ m * b) :
    orderedProd (chunks l m b x) = wordProd l x := by
  have hpre (j : ℕ) (hj : j ≤ m) :
      rangeProd (chunks l m b x) 0 j = winProd l x 0 (cut n b j) := by
    induction j with
    | zero => simp [cut, winProd]
    | succ j ih =>
      rw [rangeProd_succ_right _ (Nat.zero_le _), padAt_of_lt _ (by omega), ih (by omega)]
      exact rangeProd_split _ (Nat.zero_le _) (cut_step n b j).1
  rw [orderedProd_eq_rangeProd, hpre _ le_rfl, wordProd_eq_winProd, cut, min_eq_left h]

private theorem window_piece (hne : I.Nonempty) (hideal : ∀ p {a : M}, a ∈ I → ∀ q, p * a * q ∈ I)
    (hD : 1 ≤ D) (hT : DiagonalRootFamily T A)
    (hQ : ∀ J : ReesIdeal M, J.carrier = I → DiagonalRootFamily (ReesQuot J) D)
    (φ : M →* T) (l : S → M) {b : ℕ} {u w : ℕ}
    (hw : u ≤ w ∧ w ≤ n ∧ w - u ≤ b) :
    ∃ (Y : Type) (_ : DecidableEq Y) (f : (Fin n → S) → Y),
      HasDual f (8 * (A + D) * Real.sqrt b) ∧
      ∀ x y, f x = f y → Compatible I φ (winProd l x u w) (winProd l y u w) := by
  obtain ⟨Y, dY, f, hf, h⟩ := piece hne hideal hD hT hQ φ l (w - u)
  have hs : u + (w - u) ≤ n := by omega
  refine ⟨Y, dY, _, (hf.pullback (winEmb_injective hs)).mono ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hw.2.2))
      (by linarith [hT.nonneg])
  · intro x y he
    have hh := h (fun j => x (winEmb u (w - u) hs j))
      (fun j => y (winEmb u (w - u) hs j)) he
    rwa [wordProd_winEmb l x hs, wordProd_winEmb l y hs, Nat.add_sub_of_le hw.1] at hh

/-- Split the word into `m` pieces of length at most `b`. Cheap descriptors are
obtained for all of them. Only the adaptive continuation is charged at `E`
times the cost of one full piece. -/
theorem split_cost (hne : I.Nonempty) (hideal : ∀ p {a : M}, a ∈ I → ∀ q, p * a * q ∈ I)
    (hD : 1 ≤ D) (hT : DiagonalRootFamily T A)
    (hQ : ∀ J : ReesIdeal M, J.carrier = I → DiagonalRootFamily (ReesQuot J) D)
    (hcost : SeparatedCost I φ E) (l : S → M) {b : ℕ} (h : n ≤ m * b)
    {C : ℝ} (hc : 0 ≤ C)
    (ih : ∀ k ≤ b, HasDual (wordProd (n := k) l) (C * Real.sqrt k)) :
    HasDual (wordProd (n := n) l)
      (2 * (m * (8 * (A + D) * Real.sqrt b) + E * (C * Real.sqrt b))) := by
  have hv (i : Fin m) : HasDual (fun x : Fin n → S => chunks l m b x i) (C * Real.sqrt b) := by
    obtain ⟨h1,h2,h3⟩ := cut_step n b i
    have he : cut n b i + (cut n b (i+1) - cut n b i) ≤ n := by omega
    refine ((ih _ h3).pullback (winEmb_injective he)).ofEq ?_ |>.mono
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr h3)) hc)
    intro x
    rw [pullbackFun_apply, wordProd_winEmb l x he, Nat.add_sub_of_le h1]
    rfl
  exact (combine hcost (v := chunks l m b) (mul_nonneg hc (Real.sqrt_nonneg b))
    (fun i => window_piece hne hideal hD hT hQ φ l (cut_step n b i)) hv).ofEq
      (fun x => chunks_eq l x h)

end MonoidProduct.Sharp.Separate
