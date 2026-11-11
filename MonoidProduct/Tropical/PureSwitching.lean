import MonoidProduct.Tropical.PureAntiMonge
set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Switching bounds for actual pure products

The switching bound is `M p j + M i q - M i j` when all three
entries are finite, and `⊥` otherwise. For products of pure letters we
prove the upper bound, widest-switching minimum, and contiguous-extension
monotonicity from
`constant.tex`, Lemma `lem:ut-switching`, including missing entries.
The state endpoints are arbitrary, so the same statements apply to any
contiguous range of states. These are matrix facts, not query-cost claims.
-/

namespace MonoidProduct

variable {k : ℕ}

/-- Tropical switching arithmetic. Subtraction is performed only on real
values; any missing defining entry gives the missing bound `⊥`. -/
def switchingValue : Trop → Trop → Trop → Trop
  | (a : ℝ), (b : ℝ), (c : ℝ) => ((a + b - c : ℝ) : Trop)
  | _, _, _ => ⊥

/-- The switching bound with outer endpoints `p,q` and inner endpoints
`i,j`. Its three defining entries must all be finite. -/
def switchingBound (M : TMat k) (p q i j : Fin k) : Trop :=
  switchingValue (M p j) (M i q) (M i j)

/-- A switching value is finite exactly when all three inputs are finite. -/
@[simp] theorem switchingValue_ne_bot {a b c : Trop} :
    switchingValue a b c ≠ ⊥ ↔ a ≠ ⊥ ∧ b ≠ ⊥ ∧ c ≠ ⊥ := by
  induction a using WithBot.recBotCoe <;>
    induction b using WithBot.recBotCoe <;>
    induction c using WithBot.recBotCoe <;> simp [switchingValue]

/-- Finiteness of a switching bound includes both numerator paths and the
denominator path, rather than adopting any convention for `⊥ - ⊥`. -/
theorem switchingBound_ne_bot {M : TMat k} {p q i j : Fin k} :
    switchingBound M p q i j ≠ ⊥ ↔ M p j ≠ ⊥ ∧ M i q ≠ ⊥ ∧ M i j ≠ ⊥ :=
  switchingValue_ne_bot

/-- Canceling the denominator of a finite switching expression is legitimate,
including when the value being compared to it is missing. -/
theorem le_switchingValue_iff {a b c d : Trop}
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hc : c ≠ ⊥) :
    d ≤ switchingValue a b c ↔ d + c ≤ a + b := by
  lift a to ℝ using ha
  lift b to ℝ using hb
  lift c to ℝ using hc
  induction d using WithBot.recBotCoe with
  | bot => simp [switchingValue]
  | coe d =>
      simp only [switchingValue, ← WithBot.coe_add, WithBot.coe_le_coe]
      constructor <;> intro h <;> linarith

/-- A single pure letter has no finite switching bound if the first
numerator would skip a state. In particular the widest switch of a
`k ≥ 4` singleton is missing, so it is unsaturated at every finite threshold. -/
theorem IsPure.switchingBound_eq_bot {M : TMat k} (hM : IsPure M)
    (p q i j : Fin k) (hpj : (p : ℕ) + 1 < (j : ℕ)) :
    switchingBound M p q i j = ⊥ := by
  simp [switchingBound, hM.skip p j hpj, switchingValue]

variable {σ : Type} [Fintype σ]

/-- Every contiguous subpath entry of a finite pure-product entry is finite.
This follows from weighted uncrossing with the diagonal path, so it also
handles equal endpoints and empty words. -/
theorem pure_linProd_subentry_ne_bot {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    {p i j q : Fin k} (hpi : p ≤ i) (hij : i ≤ j) (hjq : j ≤ q)
    (hpq : linProd letter n x p q ≠ ⊥) : linProd letter n x i j ≠ ⊥ := by
  classical
  have hd (s : Fin k) : linProd letter n x s s ≠ ⊥ := by
    rw [(isUtri_linProd (fun a => (hL a).toIsUtri) n x).diag s]
    exact WithBot.coe_ne_bot
  have hiq := (pure_linProd_uncrossed_ne_bot hL x hpi (hij.trans hjq) hpq (hd i)).2
  exact (pure_linProd_uncrossed_ne_bot hL x hij hjq hiq (hd j)).1

/-- **Switching upper bound** (`lem:ut-switching`). The full entry of an
actual pure product is at most every switching bound. If a defining entry
is missing, the full entry is missing too. -/
theorem pure_linProd_le_switchingBound {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    {p i j q : Fin k} (hpi : p ≤ i) (hij : i ≤ j) (hjq : j ≤ q) :
    linProd letter n x p q ≤ switchingBound (linProd letter n x) p q i j := by
  by_cases hpq : linProd letter n x p q = ⊥
  · rw [hpq]; exact bot_le
  have hpj := pure_linProd_subentry_ne_bot hL x le_rfl (hpi.trans hij) hjq hpq
  have hiq := pure_linProd_subentry_ne_bot hL x hpi (hij.trans hjq) le_rfl hpq
  have hij' := pure_linProd_subentry_ne_bot hL x hpi hij hjq hpq
  exact (le_switchingValue_iff hpj hiq hij').mpr
    (pure_linProd_antiMonge hL x hpi hjq)

/-- **Wider switches give smaller bounds** (`lem:ut-switching`). This is a
statement about the actual pure product, with no finiteness assumptions.
The outer pair `a,b` may coincide with `i,j`. -/
theorem pure_linProd_switchingBound_widen {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    {p a i j b q : Fin k} (hpa : p ≤ a) (hai : a ≤ i)
    (hij : i ≤ j) (hjb : j ≤ b) (hbq : b ≤ q) :
    switchingBound (linProd letter n x) p q a b ≤
      switchingBound (linProd letter n x) p q i j := by
  classical
  let M := linProd letter n x
  change switchingBound M p q a b ≤ switchingBound M p q i j
  by_cases hwide : switchingBound M p q a b = ⊥
  · rw [hwide]; exact bot_le
  obtain ⟨hpb, haq, hab⟩ := switchingBound_ne_bot.mp hwide
  have hpj := pure_linProd_subentry_ne_bot hL x le_rfl
    (hpa.trans (hai.trans hij)) hjb hpb
  have haj := pure_linProd_subentry_ne_bot hL x hpa (hai.trans hij) hjb hpb
  have hiq := pure_linProd_subentry_ne_bot hL x hai
    (hij.trans (hjb.trans hbq)) le_rfl haq
  have hij' := pure_linProd_subentry_ne_bot hL x hai hij (hjb.trans hbq) haq
  have h₁ := pure_linProd_antiMonge hL x hai (hjb.trans hbq)
  have h₂ := pure_linProd_antiMonge hL x hpa hjb
  change M a q + M i j ≤ M a j + M i q at h₁
  change M p b + M a j ≤ M p j + M a b at h₂
  change M p j ≠ ⊥ at hpj
  change M a j ≠ ⊥ at haj
  change M i q ≠ ⊥ at hiq
  change M i j ≠ ⊥ at hij'
  unfold switchingBound
  lift M p b to ℝ using hpb with pb hpb
  lift M a q to ℝ using haq with aq haq
  lift M a b to ℝ using hab with ab hab
  lift M p j to ℝ using hpj with pj hpj
  lift M a j to ℝ using haj with aj haj
  lift M i q to ℝ using hiq with iq hiq
  lift M i j to ℝ using hij' with ij hij
  simp only [switchingValue, ← WithBot.coe_add, WithBot.coe_le_coe] at h₁ h₂ ⊢
  linarith

/-- The widest switch is the minimum of all switches in the given inner
state interval. The family is finite and includes the widest pair itself;
missing values are included in the minimum. -/
theorem pure_linProd_switchingBound_isLeast {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    {p a b q : Fin k} (hpa : p ≤ a) (hab : a < b) (hbq : b ≤ q) :
    IsLeast {u | ∃ i j, a ≤ i ∧ i < j ∧ j ≤ b ∧
      u = switchingBound (linProd letter n x) p q i j}
      (switchingBound (linProd letter n x) p q a b) := by
  refine ⟨⟨a, b, le_rfl, hab, le_rfl, rfl⟩, ?_⟩
  rintro u ⟨i, j, hai, hij, hjb, rfl⟩
  exact pure_linProd_switchingBound_widen hL x hpa hai hij.le hjb hbq

/-- A diagonal switch is the sum of the two entries meeting at that state.
The equality includes missing numerator entries. -/
theorem switchingBound_diag {M : TMat k} (hM : IsUtri M) (p q t : Fin k) :
    switchingBound M p q t t = M p t + M t q := by
  unfold switchingBound
  rw [hM.diag]
  generalize M p t = a, M t q = b
  induction a using WithBot.recBotCoe <;>
    induction b using WithBot.recBotCoe <;>
      simp [switchingValue, ← WithBot.coe_add]

/-- Every self-cross within the widest interval dominates its switching
bound (`eq:ut-self-cross`). The two entries are numerical weights and need
not be concatenable within this same word. -/
theorem pure_linProd_switchingBound_le_selfCross {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    {p a t b q : Fin k} (hpa : p ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hbq : b ≤ q) :
    switchingBound (linProd letter n x) p q a b ≤
      linProd letter n x p t + linProd letter n x t q := by
  classical
  rw [← switchingBound_diag (isUtri_linProd (fun a => (hL a).toIsUtri) n x)]
  exact pure_linProd_switchingBound_widen hL x hpa hat le_rfl htb hbq

private theorem entry_le_tmul_right {M N : TMat k} (hN : IsUtri N) (p q : Fin k) :
    M p q ≤ tmul M N p q := by
  calc
    _ = M p q + N q q := by rw [hN.diag, add_zero]
    _ ≤ _ := Finset.le_sup (f := fun v => M p v + N v q) (Finset.mem_univ q)

private theorem entry_le_tmul_left {M N : TMat k} (hM : IsUtri M) (p q : Fin k) :
    N p q ≤ tmul M N p q := by
  calc
    _ = M p p + N p q := by rw [hM.diag, zero_add]
    _ ≤ _ := Finset.le_sup (f := fun v => M p v + N v q) (Finset.mem_univ p)

/-- **Right extension monotonicity** (`lem:ut-switching`). Appending any
unitriangular matrix to an actual pure product cannot decrease a switching
bound. In particular this applies to a pure letter or a whole pure suffix.
Missing bounds and equal inner endpoints are included. -/
theorem pure_linProd_switchingBound_tmul_right {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    {N : TMat k} (hN : IsUtri N) {p i j q : Fin k} (hpi : p ≤ i) :
    switchingBound (linProd letter n x) p q i j ≤
      switchingBound (tmul (linProd letter n x) N) p q i j := by
  classical
  let M := linProd letter n x
  have hM : IsUtri M := isUtri_linProd (fun a => (hL a).toIsUtri) n x
  change switchingBound M p q i j ≤ switchingBound (tmul M N) p q i j
  by_cases hbound : switchingBound M p q i j = ⊥
  · rw [hbound]; exact bot_le
  obtain ⟨hpj, hiq, hij'⟩ := switchingBound_ne_bot.mp hbound
  have hpj' : tmul M N p j ≠ ⊥ := ne_bot_of_le_ne_bot hpj (entry_le_tmul_right hN p j)
  have hiq' : tmul M N i q ≠ ⊥ := ne_bot_of_le_ne_bot hiq (entry_le_tmul_right hN i q)
  have hij'' : tmul M N i j ≠ ⊥ := ne_bot_of_le_ne_bot hij' (entry_le_tmul_right hN i j)
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨i, Finset.mem_univ i⟩ (fun v => M i v + N v j)
  change tmul M N i j = M i v + N v j at hv
  obtain ⟨hiv, hvj⟩ := WithBot.add_ne_bot.mp (hv ▸ hij'')
  have hiv' : i ≤ v := le_of_not_gt fun h => hiv (hM.below i v h)
  have hvj' : v ≤ j := le_of_not_gt fun h => hvj (hN.below v j h)
  have hpv := pure_linProd_subentry_ne_bot hL x le_rfl (hpi.trans hiv') hvj' hpj
  change M p v ≠ ⊥ at hpv
  have ham := pure_linProd_antiMonge hL x hpi hvj'
  change M p j + M i v ≤ M p v + M i j at ham
  have hnum : M p v + N v j ≤ tmul M N p j :=
    Finset.le_sup (f := fun v => M p v + N v j) (Finset.mem_univ v)
  have hkeep := entry_le_tmul_right (M := M) hN i q
  unfold switchingBound
  lift M p j to ℝ using hpj with pj hpj
  lift M i q to ℝ using hiq with iq hiq
  lift M i j to ℝ using hij' with ij hij'
  lift M p v to ℝ using hpv with pv hpv
  lift M i v to ℝ using hiv with iv hiv
  lift N v j to ℝ using hvj with vj hvj
  lift tmul M N p j to ℝ using hpj' with pj' hpj'
  lift tmul M N i q to ℝ using hiq' with iq' hiq'
  lift tmul M N i j to ℝ using hij'' with ij' hij''
  simp only [switchingValue, ← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_inj]
    at ham hnum hkeep hv ⊢
  linarith

/-- **Left extension monotonicity** (`lem:ut-switching`). Prepending any
unitriangular matrix to an actual pure product cannot decrease a switching
bound. All cancellations are justified by finite entries derived here. -/
theorem pure_linProd_switchingBound_tmul_left {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    {L : TMat k} (hLeft : IsUtri L) {p i j q : Fin k} (hjq : j ≤ q) :
    switchingBound (linProd letter n x) p q i j ≤
      switchingBound (tmul L (linProd letter n x)) p q i j := by
  classical
  let M := linProd letter n x
  have hM : IsUtri M := isUtri_linProd (fun a => (hL a).toIsUtri) n x
  change switchingBound M p q i j ≤ switchingBound (tmul L M) p q i j
  by_cases hbound : switchingBound M p q i j = ⊥
  · rw [hbound]; exact bot_le
  obtain ⟨hpj, hiq, hij'⟩ := switchingBound_ne_bot.mp hbound
  have hpj' : tmul L M p j ≠ ⊥ := ne_bot_of_le_ne_bot hpj (entry_le_tmul_left hLeft p j)
  have hiq' : tmul L M i q ≠ ⊥ := ne_bot_of_le_ne_bot hiq (entry_le_tmul_left hLeft i q)
  have hij'' : tmul L M i j ≠ ⊥ := ne_bot_of_le_ne_bot hij' (entry_le_tmul_left hLeft i j)
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨i, Finset.mem_univ i⟩ (fun v => L i v + M v j)
  change tmul L M i j = L i v + M v j at hv
  obtain ⟨hiv, hvj⟩ := WithBot.add_ne_bot.mp (hv ▸ hij'')
  have hiv' : i ≤ v := le_of_not_gt fun h => hiv (hLeft.below i v h)
  have hvj' : v ≤ j := le_of_not_gt fun h => hvj (hM.below v j h)
  have hvq := pure_linProd_subentry_ne_bot hL x hiv' (hvj'.trans hjq) le_rfl hiq
  change M v q ≠ ⊥ at hvq
  have ham := pure_linProd_antiMonge hL x hiv' hjq
  change M i q + M v j ≤ M i j + M v q at ham
  have hnum : L i v + M v q ≤ tmul L M i q :=
    Finset.le_sup (f := fun v => L i v + M v q) (Finset.mem_univ v)
  have hkeep := entry_le_tmul_left (N := M) hLeft p j
  unfold switchingBound
  lift M p j to ℝ using hpj with pj hpj
  lift M i q to ℝ using hiq with iq hiq
  lift M i j to ℝ using hij' with ij hij'
  lift M v q to ℝ using hvq with vq hvq
  lift L i v to ℝ using hiv with iv hiv
  lift M v j to ℝ using hvj with vj hvj
  lift tmul L M p j to ℝ using hpj' with pj' hpj'
  lift tmul L M i q to ℝ using hiq' with iq' hiq'
  lift tmul L M i j to ℝ using hij'' with ij' hij''
  simp only [switchingValue, ← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_inj]
    at ham hnum hkeep hv ⊢
  linarith

omit [Fintype σ] in
/-- A word concatenation is multiplication of its two ordered products.
This helper makes the interval-extension statement refer to actual words. -/
theorem pureSwitching_linProd_append (letter : σ → TMat k) {m n : ℕ}
    (x : Fin m → σ) (y : Fin n → σ) :
    linProd letter (m + n) (Fin.append x y) =
      tmul (linProd letter m x) (linProd letter n y) := by
  classical
  induction n with
  | zero =>
      have heq : Fin.append x y = x := by
        simpa using Fin.append_right_nil x y rfl
      simp [heq]
  | succ n ih =>
      rw [← Fin.snoc_init_self y, Fin.append_snoc]
      simp only [Nat.add_succ, linProd_succ, Fin.snoc_castSucc, Fin.snoc_last]
      rw [ih, tmul_assoc]
      simp [Fin.snoc]

/-- **Contiguous interval extension monotonicity** (`lem:ut-switching`).
Adding a pure prefix and suffix to an actual pure word cannot decrease any
switching bound. The proof uses anti-Monge only for actual pure products,
not for an intermediate product with an arbitrary context. -/
theorem pure_linProd_switchingBound_extend {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) {l n r : ℕ}
    (left : Fin l → σ) (x : Fin n → σ) (right : Fin r → σ)
    {p i j q : Fin k} (hpi : p ≤ i) (hjq : j ≤ q) :
    switchingBound (linProd letter n x) p q i j ≤
      switchingBound (linProd letter ((l + n) + r)
        (Fin.append (Fin.append left x) right)) p q i j := by
  classical
  calc
    _ ≤ switchingBound (linProd letter (l + n) (Fin.append left x)) p q i j := by
      rw [pureSwitching_linProd_append letter left x]
      exact pure_linProd_switchingBound_tmul_left hL x
        (isUtri_linProd (fun a => (hL a).toIsUtri) l left) hjq
    _ ≤ _ := by
      rw [pureSwitching_linProd_append letter (Fin.append left x) right]
      exact pure_linProd_switchingBound_tmul_right hL (Fin.append left x)
        (isUtri_linProd (fun a => (hL a).toIsUtri) r right) hpi

/-- A finite threshold below a switching bound yields the denominator-free
inequality used in contextual deletion. No matrix entry is assumed finite. -/
theorem switchingBound_threshold {M : TMat k} {p q i j : Fin k} {τ : ℝ}
    (hτ : (τ : Trop) ≤ switchingBound M p q i j) :
    M i j + (τ : Trop) ≤ M p j + M i q := by
  have hfin : switchingBound M p q i j ≠ ⊥ :=
    ne_bot_of_le_ne_bot WithBot.coe_ne_bot hτ
  obtain ⟨hpj, hiq, hij⟩ := switchingBound_ne_bot.mp hfin
  simpa only [add_comm] using (le_switchingValue_iff hpj hiq hij).mp hτ

/-- The widest bound supplies all the interior inequalities needed for
contextual deletion of a saturated pure block. Missing entries are handled
by the switching definition, not by subtracting infinities. -/
theorem pure_linProd_switchingBound_threshold {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) {n : ℕ} (x : Fin n → σ)
    {p a i j b q : Fin k} (hpa : p ≤ a) (hai : a ≤ i)
    (hij : i ≤ j) (hjb : j ≤ b) (hbq : b ≤ q) {τ : ℝ}
    (hτ : (τ : Trop) ≤ switchingBound (linProd letter n x) p q a b) :
    linProd letter n x i j + (τ : Trop) ≤
      linProd letter n x p j + linProd letter n x i q :=
  switchingBound_threshold (hτ.trans
    (pure_linProd_switchingBound_widen hL x hpa hai hij hjb hbq))

end MonoidProduct
