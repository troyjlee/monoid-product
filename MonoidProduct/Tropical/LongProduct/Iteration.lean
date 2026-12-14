import MonoidProduct.Tropical.LongProduct.Encoding
import MonoidProduct.Tropical.LongProduct.Counting
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Iterating unequal-cost graph collision

The number of *address* levels and the number of *gate* levels are
separate indices. A shorter recursion on the line side simply increases
the size of the OR at its leaves. All input blocks at a gate still have
identical address types, as required for Boolean composition.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Matrix Real
open scoped Classical Matrix.Norms.L2Operator

variable {d L h b t k n : ℕ} {A B : ℝ} {E : Fin d → Fin d → Prop}

/-- A weighted witness buys a gain A on the point side and permits
skipping L *additional* levels on the line side. -/
def HasGain (E : Fin d → Fin d → Prop) (A : ℝ) (L : ℕ) : Prop :=
  ∃ Γ, IsAdvMatrix (collision E) Γ ∧ √(2 * (d : ℝ)) * A ≤ ‖Γ‖ ∧
    (∀ i : Fin d, ‖Γ ⊙ advD (Sum.inl i)‖ ≤ 1) ∧
    (∀ j : Fin d, ‖Γ ⊙ advD (Sum.inr j)‖ ≤ 1 / A ^ L)

/-- A common address space even for children of unequal gate depths. -/
def Address (d b : ℕ) : ℕ → Type
  | 0 => Fin b
  | t + 1 => Vertex d × Address d b t

instance Address.fintype (d b : ℕ) : (t : ℕ) → Fintype (Address d b t)
  | 0 => inferInstanceAs (Fintype (Fin b))
  | t + 1 =>
    letI := Address.fintype d b t
    inferInstanceAs (Fintype (Vertex d × Address d b t))

instance Address.decEq (d b : ℕ) : (t : ℕ) → DecidableEq (Address d b t)
  | 0 => inferInstanceAs (DecidableEq (Fin b))
  | t + 1 =>
    letI := Address.decEq d b t
    inferInstanceAs (DecidableEq (Vertex d × Address d b t))

/-- The bit count is independent of the depth savings on the line side. -/
lemma card_address (d b t : ℕ) : Fintype.card (Address d b t) = b * (2 * d) ^ t := by
  induction t with
  | zero =>
    change Fintype.card (Fin b) = _
    simp
  | succ t ih =>
    change Fintype.card (Vertex d × Address d b t) = _
    rw [Fintype.card_prod, ih]
    simp only [Vertex, Fintype.card_sum, Fintype.card_fin, pow_succ]
    ring

/-- The target scalar adversary value. -/
def target (d b t h : ℕ) (A : ℝ) := √((b : ℝ) * (2 * d) ^ t) * A ^ h

private lemma gain_step {f g : (Address d b t → Bool) → Bool}
    (hw : HasGain E A L) (ha : 1 ≤ A) (hf : target d b t h A ≤ advPM f)
    (hg : target d b t (h - L) A ≤ advPM g) :
    target d b (t + 1) (h + 1) A ≤ advPM (gate E f g) := by
  obtain ⟨Γ, hΓ, hn, hp, hl⟩ := hw
  have ha0 : 0 < A := by linarith
  let w : Vertex d → ℝ := Sum.elim (fun _ => 1) (fun _ => 1 / A ^ L)
  have hpos (i : Vertex d) : 0 < w i := by cases i <;> simp [w, ha0]
  have hm (i : Vertex d) : ‖Γ ⊙ advD i‖ ≤ w i := by
    cases i
    · apply hp
    · apply hl
  have hc : target d b t h A * (1 / A ^ L) ≤ target d b t (h - L) A := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    unfold target
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) (by positivity)
  have hu : target d b (t + 1) (h + 1) A = target d b t h A * (√(2 * (d : ℝ)) * A) := by
    unfold target
    rw [pow_succ, pow_succ, ← mul_assoc (b : ℝ),
      sqrt_mul (show 0 ≤ (b : ℝ) * (2 * d) ^ t by positivity)]
    ring
  rw [hu]
  refine le_trans (mul_le_mul_of_nonneg_left hn (by unfold target; positivity))
    (weighted_composition (g := Sum.elim (fun _ => f) (fun _ => g)) hΓ hpos hm ?_)
  rintro (i | j)
  · simpa [w] using hf
  · exact hc.trans hg

private lemma width_step {r s : ℕ} (hb : 1 ≤ B) (hL : 1 ≤ B ^ L * (B - 1))
    (hr : (r : ℝ) + (2 * d + 2) ≤ (2 * d + 4) * B ^ (h + L))
    (hs : (s : ℝ) + (2 * d + 2) ≤ (2 * d + 4) * B ^ (h - L + L))
    (hshort : h < L → s = 2) :
    (gateWidth d r s : ℝ) + (2 * d + 2) ≤ (2 * d + 4) * B ^ (h + 1 + L) := by
  have hB : 0 < B := by linarith
  have hs' : (s : ℝ) + (2 * d + 2) ≤ (2 * d + 4) * B ^ h := by
    by_cases hc : h < L
    · rw [hshort hc]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hb (n := h))
        (show (0 : ℝ) ≤ 2 * d + 4 by positivity)]
    · rwa [Nat.sub_add_cancel (by omega : L ≤ h)] at hs
  have hm := mul_le_mul_of_nonneg_left hL (show 0 ≤ (2 * (d : ℝ) + 4) * B ^ h by positivity)
  unfold gateWidth
  push_cast
  rw [show h + 1 + L = h + L + 1 by omega, pow_succ, pow_add]
  rw [pow_add] at hr
  linarith

/-- Resource bounds and the adversary gain at every depth. The graph
hypothesis is needed only at one level. No independent assumption about
the complexity of a tropical product is used. -/
theorem HasGain.iterate (hw : HasGain E A L) (hd : 1 ≤ d)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hL : 1 ≤ B ^ L * (B - 1))
    (b h t : ℕ) (ht : h ≤ t) :
    ∃ (f : (Address d b t → Bool) → Bool) (r m : ℕ),
      Encoded f r m ∧ target d b t h A ≤ advPM f ∧
      m + 5 ≤ (b + 5) * (2 * d) ^ t ∧
      (r : ℝ) + (2 * d + 2) ≤ (2 * d + 4) * B ^ (h + L) ∧
      (h = 0 → r = 2) := by
  induction h using Nat.strong_induction_on generalizing t with
  | h h ih =>
    cases h with
    | zero =>
      refine ⟨orN, 2, Fintype.card (Address d b t), encoded_or, ?_, ?_, ?_, fun _ => rfl⟩
      · have he := sqrt_card_le_advPM_orN (ι := Address d b t)
        rw [card_address] at he
        simpa [target] using he
      · rw [card_address]
        have hp : 1 ≤ (2 * d) ^ t := Nat.one_le_pow _ _ (by omega)
        nlinarith
      · push_cast
        have hm := mul_le_mul_of_nonneg_left (one_le_pow₀ hb (n := 0 + L))
          (show 0 ≤ 2 * (d : ℝ) + 4 by positivity)
        linarith
    | succ h =>
      cases t with
      | zero => omega
      | succ t =>
        obtain ⟨f, r, m, hf, hf', hm, hr, _⟩ := ih h (by omega) t (by omega)
        obtain ⟨g, s, u, hg, hg', hu, hs, h0⟩ := ih (h - L) (by omega) t (by omega)
        refine ⟨gate E f g, _, _, hf.gate hg E, gain_step hw ha hf' hg', ?_,
          width_step hb hL hr hs (fun he => h0 (by omega)), by omega⟩
        rw [pow_succ]
        nlinarith [Nat.mul_le_mul_left d hm, Nat.mul_le_mul_left d hu]

/-- For a word encoding a predicate, returning the exact scalar is at
least as hard in the general adversary method. -/
lemma entry_adv {β : Type} [Fintype β] [DecidableEq β] {f : (β → Bool) → Bool}
    {r : ℕ} {w : Program (β → Bool) r} {i j : Fin r}
    (h : ∀ x, Accepts ((run w x).val i j) (f x = true)) :
    advPM f ≤ advPMOn id (fun x => (run w x).val i j) := by
  have hd : ∀ x y, id x = id y → (run w x).val i j = (run w y).val i j :=
    fun _ _ he => congrArg (fun x => (run w x).val i j) he
  have e : (fun x => decide ((run w x).val i j = 0)) = f := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact (h x).2
  have hp := advPMOn_comp_le hd (fun z => decide (z = 0))
  rw [e] at hp
  exact (advPMOn_id f).symm.le.trans hp

/-- A direct quantitative lower bound from a single weighted incidence
witness. The integer parameters specify the entire implementation. -/
theorem HasGain.packed (hw : HasGain E A L) (hd : 1 ≤ d)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hL : 1 ≤ B ^ L * (B - 1))
    (b h u v : ℕ)
    (hk : (2 * (d : ℝ) + 4) * B ^ (h + L) + u + 1 + 2 * v ≤ k)
    (hn : slots u v ((b + 5) * (2 * d) ^ h - 5) ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ 2 * k ∧ (∀ M ∈ F, Integral M) ∧
      7 / 1376 * ((u : ℝ) * v * (√((b : ℝ) * (2 * d) ^ h) * A ^ h)) ≤
        (qQuery (product F n) (1 / 3) : ℝ) := by
  obtain ⟨f, r, m, hf, he, hm, hr, _⟩ := hw.iterate hd ha hb hL b h h le_rfl
  obtain ⟨G, w, i, j, hv, hg, hl, ha'⟩ := hf
  have hwidth : width u v r ≤ k := by
    unfold width
    have hb' : (r : ℝ) + u + 1 + 2 * v ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have ht : r + u + 1 + 2 * v ≤ k := by exact_mod_cast hb'
    omega
  have hlen : slots u v w.length ≤ n := by
    rw [hl]
    refine le_trans ?_ hn
    unfold slots
    gcongr
    omega
  obtain ⟨F, hF, hi, hq⟩ := packed_qQuery _ _ _ hv i j u v hwidth hlen
  exact ⟨F, by unfold width at hwidth; omega, hi, le_trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (he.trans (entry_adv ha')) (by positivity)) (by norm_num)) hq⟩

end MonoidProduct.Tropical.LongProduct
