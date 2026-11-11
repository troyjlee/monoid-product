import MonoidProduct.Tropical.PureAntiMonge
set_option linter.style.header false

/-!
# Boundary and hypothesis checks for pure weighted uncrossing
-/

namespace MonoidProduct.PureAntiMongeChecks

-- Splicing at the first layer exchanges the whole tail.
example {k n : ℕ} (f g : Fin (n + 1) → Fin k) (h : f 0 = g 0) :
    tpathSwap f g 0 = g := by
  funext i
  by_cases hi : i = 0
  · subst i; simpa [tpathSwap] using h
  · have hnot : ¬ i ≤ 0 := by simpa using hi
    simp [tpathSwap, hnot]

-- Splicing at the final layer leaves the first path unchanged.
example {k n : ℕ} (f g : Fin (n + 1) → Fin k) :
    tpathSwap f g (Fin.last n) = f := by
  funext i
  simp [tpathSwap, Fin.le_last]

-- The anti-Monge API includes the empty word without a nonempty-path premise.
example {k : ℕ} {σ : Type} [Fintype σ] {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) (x : Fin 0 → σ)
    {p q r s : Fin k} (hpq : p ≤ q) (hrs : r ≤ s) :
    linProd letter 0 x p s + linProd letter 0 x q r ≤
      linProd letter 0 x p r + linProd letter 0 x q s :=
  pure_linProd_antiMonge hL x hpq hrs

-- The inner coincident endpoints use a genuine diagonal path (q = r).
example {k n : ℕ} {σ : Type} [Fintype σ] {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) (x : Fin n → σ)
    {p q s : Fin k} (hpq : p ≤ q) (hqs : q ≤ s) :
    linProd letter n x p s + linProd letter n x q q ≤
      linProd letter n x p q + linProd letter n x q s :=
  pure_linProd_antiMonge hL x hpq hqs

-- Equality of both source and target pairs is also included.
example {k n : ℕ} {σ : Type} [Fintype σ] {letter : σ → TMat k}
    (hL : ∀ a, IsPure (letter a)) (x : Fin n → σ) (p r : Fin k) :
    linProd letter n x p r + linProd letter n x p r ≤
      linProd letter n x p r + linProd letter n x p r :=
  pure_linProd_antiMonge hL x le_rfl le_rfl

-- A missing crossed entry makes the inequality automatic.
example (a b c : Trop) : (⊥ : Trop) + a ≤ b + c := by simp

private def skipLetter : TMat 4 := fun s t =>
  if s = t then 0 else if s = 0 ∧ t = 3 then 1
  else if s = 1 ∧ t = 2 then 0 else ⊥

-- Upper triangularity alone is insufficient: a long edge can bypass the
-- second path. This guards the crucial pure-letter hypothesis.
example : IsUtri skipLetter := by
  constructor
  · intro s; simp [skipLetter]
  · intro s t h
    have hst : s ≠ t := ne_of_gt h
    have h03 : ¬ (s = 0 ∧ t = 3) := by
      rintro ⟨rfl, rfl⟩; norm_num at h
    have h12 : ¬ (s = 1 ∧ t = 2) := by
      rintro ⟨rfl, rfl⟩; norm_num at h
    simp [skipLetter, hst, h03, h12]

example : ¬ IsPure skipLetter := by
  intro h
  have hskip := h.skip 0 3 (by norm_num)
  norm_num [skipLetter] at hskip

example : ¬ (linProd (fun _ : Unit => skipLetter) 1 (fun _ => ()) 0 3 +
      linProd (fun _ : Unit => skipLetter) 1 (fun _ => ()) 1 2 ≤
    linProd (fun _ : Unit => skipLetter) 1 (fun _ => ()) 0 2 +
      linProd (fun _ : Unit => skipLetter) 1 (fun _ => ()) 1 3) := by
  norm_num [linProd_succ, linProd_zero, tone_tmul, skipLetter]

end MonoidProduct.PureAntiMongeChecks
