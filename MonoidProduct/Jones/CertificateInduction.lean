/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CertificateAssembly
import MonoidProduct.Jones.CertificatePotential

/-!
# The exact-certificate induction

This is the induction that ends the proofs of `lem:base` and `prop:lift` of the Jones manuscript:
from purified measured procedures at every node of a well-founded recursion, it constructs one
exact dual for the existence of a target at every node. The loads are bounded by the potentials

* negative `Φ sqrt (K + U) (A - B (s+1)^{-ε})`;
* positive `Φ' sqrt K (A' r^{-ε} - B' (s+1)^{-ε})`.

Here `r` counts targets, `s` sources, `U` is the outgoing volume and `K` the public mass
(`K = k` and `ε = 1/2` in `lem:base`).

A `System` gives these parameters, the child relation and each node's promise (the weighted
domain `eq:admissible` in `prop:lift`; only the depth-zero root has every input). On its promise,
a `Node` gives a node's purified assembly step together with:

* exact addition of target counts on valid continuations of positive inputs;
* negativity of every child of a negative input;
* non-increasing public masses, volumes and sources;
* centrality of useful continuations, `s_j + 1 ≤ ρ (s + 1)`;
* membership of the input in every child's promise on a valid label;
* payment of the preparation load by the useful label mass
  (`C · useful mass · F · (s+1)^{-ε}`, from `D/g` of the sampler).

`exists_certificate` proves the potential bounds on every node's promise by well-founded
induction, using
`CertificateAssembly.assemble` with the public scales `c_j = (K_j/K)^{1/4}` and the inequalities
of `CertificatePotential`.

`exists_lowerDual` states the result in the form of `eq:invariant`: negatives `A Φ sqrt (K + U)`,
positives `A' Φ' sqrt K / r^ε`. At a root, a node whose promise is every input,
`exists_rootDual` gives a `SourceDual`, and `exists_dyadicDetectors_of_nodes` feeds it to the
threshold detectors. `certificate_constants` chooses the constants.
-/

namespace MonoidProduct.Jones.CertificateInduction

open QuantumQueryComplexity MonoidProduct.Infix.QueryGram MonoidProduct.Jones.ThresholdDetector
open MonoidProduct.Jones.CertificateAssembly MonoidProduct.Jones.CertificatePotential
open scoped BigOperators

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] {𝒩 : Type}

/-- The parameters of a family of recursion nodes on physical words `I → S`. -/
structure System (I S 𝒩 : Type) where
  /-- The number of targets of a node on a word. -/
  r : 𝒩 → (I → S) → ℕ
  /-- The number of sources of a node on a word. -/
  s : 𝒩 → (I → S) → ℕ
  /-- The outgoing volume of a node on a word. -/
  U : 𝒩 → (I → S) → ℝ
  /-- The public mass of a node. -/
  K : 𝒩 → ℝ
  /-- `rel μ ν`: `μ` may be a child of `ν`. -/
  rel : 𝒩 → 𝒩 → Prop
  /-- The promise domain of a node, such as the weighted domain `eq:admissible`. -/
  dom : 𝒩 → (I → S) → Prop
  /-- Public masses are positive. -/
  K_pos : ∀ ν, 0 < K ν
  /-- Volumes are nonnegative on the promise. -/
  U_nonneg : ∀ ν x, dom ν x → 0 ≤ U ν x
  /-- There are at most `s + 1` targets on the promise. -/
  r_le : ∀ ν x, dom ν x → (r ν x : ℝ) ≤ s ν x + 1

/-- A recursion node with constants `ρ`, `ε`, `Φ`, `Φ'`, `C`: its purified assembly step, the
conservation laws of its valid labels, and the payment of its preparation load, all on its
promise. A valid label keeps the input in every child's promise. -/
structure Node (Sy : System I S 𝒩) (ρ ε Φ Φ' C : ℝ) (ν : 𝒩) extends
    Step (Sy.r ν) (Sy.dom ν) 𝒩 where
  /-- Useful labels (on each input). -/
  useful : O → (I → S) → Bool
  /-- The label states are unit: the label probabilities sum to one. -/
  norm : ∀ x, Sy.dom ν x → ∑ p, dot (σ x p) (σ x p) = 1
  /-- Target counts add exactly on a valid continuation of a positive input. -/
  cons_pos : ∀ p x, Sy.dom ν x → 0 < Sy.r ν x → σ x p ≠ 0 → (kids p).Nonempty →
    ∑ μ ∈ kids p, Sy.r μ x = Sy.r ν x
  /-- Every child of a valid continuation of a negative input is negative. -/
  cons_neg : ∀ p x, Sy.dom ν x → Sy.r ν x = 0 → σ x p ≠ 0 → ∀ μ ∈ kids p, Sy.r μ x = 0
  /-- A valid label keeps the input in the promise of every child. -/
  dom_kids : ∀ p x, Sy.dom ν x → σ x p ≠ 0 → ∀ μ ∈ kids p, Sy.dom μ x
  /-- Children are smaller in the recursion. -/
  dec : ∀ p, ∀ μ ∈ kids p, Sy.rel μ ν
  /-- Public masses do not increase. -/
  mass : ∀ p, ∑ μ ∈ kids p, Sy.K μ ≤ Sy.K ν
  /-- Volumes do not increase on valid labels. -/
  vol : ∀ p x, Sy.dom ν x → σ x p ≠ 0 → ∑ μ ∈ kids p, Sy.U μ x ≤ Sy.U ν x
  /-- Sources do not increase on valid labels. -/
  src : ∀ p x, Sy.dom ν x → σ x p ≠ 0 → ∀ μ ∈ kids p, Sy.s μ x ≤ Sy.s ν x
  /-- Useful valid continuations are central. -/
  central : ∀ p x, Sy.dom ν x → useful p x = true → σ x p ≠ 0 → ∀ μ ∈ kids p,
    ((Sy.s μ x : ℝ) + 1) ≤ ρ * ((Sy.s ν x : ℝ) + 1)
  /-- The useful mass pays the preparation load on negative inputs. -/
  pay_neg : ∀ x, Sy.dom ν x → Sy.r ν x = 0 → (∑ i, ∑ h, pvec x i h * pvec x i h) ≤
    C * (∑ p, if useful p x then dot (σ x p) (σ x p) else 0) *
      (Φ * Real.sqrt (Sy.K ν + Sy.U ν x)) * ((Sy.s ν x : ℝ) + 1) ^ (-ε)
  /-- The useful mass pays the preparation load on positive inputs. -/
  pay_pos : ∀ x, Sy.dom ν x → 0 < Sy.r ν x → (∑ i, ∑ h, pvec x i h * pvec x i h) ≤
    C * (∑ p, if useful p x then dot (σ x p) (σ x p) else 0) *
      (Φ' * Real.sqrt (Sy.K ν)) * ((Sy.s ν x : ℝ) + 1) ^ (-ε)

/-- `dot v v` is a sum of squares. -/
private theorem dot_self_nonneg {L : Type} [Fintype L] (v : L → ℝ) : 0 ≤ dot v v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- A label of positive probability is valid. -/
private theorem ne_zero_of_dot_pos {L : Type} [Fintype L] {v : L → ℝ} (h : 0 < dot v v) :
    v ≠ 0 := by
  rintro rfl
  simp [dot] at h

/-- The payment step: `C ≤ B` turns `P ≤ C M G t` into `P ≤ M (G B t)`. -/
private theorem pay_le {C B M G t P : ℝ} (hM : 0 ≤ M) (hG : 0 ≤ G) (ht : 0 ≤ t) (hC : C ≤ B)
    (hP : P ≤ C * M * G * t) : P ≤ M * (G * B * t) := by
  have := mul_le_mul_of_nonneg_right hC (mul_nonneg (mul_nonneg hM hG) ht)
  linarith

/-- Non-increasing sources: `(s+1)^{-ε} ≤ (s'+1)^{-ε}` for `s' ≤ s`. -/
private theorem src_le {ε : ℝ} {s s' : ℕ} (hε0 : 0 < ε) (h : s' ≤ s) :
    ((s : ℝ) + 1) ^ (-ε) ≤ ((s' : ℝ) + 1) ^ (-ε) := by
  have h' : (s' : ℝ) ≤ s := by exact_mod_cast h
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- Centrality: `ρ^{-ε} (s+1)^{-ε} ≤ (s'+1)^{-ε}` when `s' + 1 ≤ ρ (s + 1)`. -/
private theorem tau_le {ρ ε s s' : ℝ} (hρ0 : 0 < ρ) (hε0 : 0 < ε) (hs' : 0 ≤ s')
    (h : s' + 1 ≤ ρ * (s + 1)) : ρ ^ (-ε) * (s + 1) ^ (-ε) ≤ (s' + 1) ^ (-ε) := by
  have hs : 0 < s + 1 := by
    by_contra hn
    nlinarith
  rw [← Real.mul_rpow hρ0.le hs.le]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) h (by linarith)

omit [DecidableEq I] [Fintype S] in
/-- The load bound of one step on a negative input. -/
private theorem neg_step (Sy : System I S 𝒩) {ρ ε Φ Φ' C A B : ℝ} {ν : 𝒩}
    (N : Node Sy ρ ε Φ Φ' C ν) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hΦ : 0 ≤ Φ)
    (hB0 : 0 ≤ B) (hB : C ≤ B * (ρ ^ (-ε) - 1)) (hA : B * ρ ^ (-ε) ≤ A)
    (D : ∀ p, ∀ μ ∈ N.kids p, PromiseDual (Sy.r μ) (Sy.dom μ)) (c : 𝒩 → ℝ)
    (hc : ∀ μ, c μ ^ 2 = Real.sqrt (Sy.K μ / Sy.K ν))
    (hD : ∀ p μ (hμ : μ ∈ N.kids p) x, Sy.dom μ x → Sy.r μ x = 0 → (D p μ hμ).load x ≤
      Φ * Real.sqrt (Sy.K μ + Sy.U μ x) * (A - B * ((Sy.s μ x : ℝ) + 1) ^ (-ε)))
    (x : I → S) (hxd : Sy.dom ν x) (hx : Sy.r ν x = 0) :
    N.pload x + ∑ p, dot (N.σ x p) (N.σ x p) *
        ∑ μ : N.kids p,
          CertificateAssembly.weight (Sy.r ν) Sy.r c x μ.1 ^ 2 * (D p μ.1 μ.2).load x ≤
      Φ * Real.sqrt (Sy.K ν + Sy.U ν x) * (A - B * ((Sy.s ν x : ℝ) + 1) ^ (-ε)) := by
  set t := ((Sy.s ν x : ℝ) + 1) ^ (-ε) with ht
  set G := Φ * Real.sqrt (Sy.K ν + Sy.U ν x) with hGdef
  have hρε : 1 ≤ ρ ^ (-ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ0 hρ1.le (by linarith)
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
  have hG : 0 ≤ G := mul_nonneg hΦ (Real.sqrt_nonneg _)
  have hw : ∀ μ, CertificateAssembly.weight (Sy.r ν) Sy.r c x μ = c μ := fun μ => by
    simp [CertificateAssembly.weight, hx]
  refine node_balance (fun p => dot (N.σ x p) (N.σ x p))
    (fun p => ∑ μ : N.kids p,
      CertificateAssembly.weight (Sy.r ν) Sy.r c x μ.1 ^ 2 * (D p μ.1 μ.2).load x)
    (fun p => N.useful p x) (S := G * (B * (ρ ^ (-ε) - 1)) * t)
    (fun p => dot_self_nonneg _) (N.norm x hxd) ?_ ?_
  · intro p hp
    have hσ := ne_zero_of_dot_pos hp
    have hbound : ∀ τ : ℝ, (∀ μ ∈ N.kids p, τ ≤ ((Sy.s μ x : ℝ) + 1) ^ (-ε)) →
        0 ≤ A - B * τ →
        ∑ μ : N.kids p,
            CertificateAssembly.weight (Sy.r ν) Sy.r c x μ.1 ^ 2 * (D p μ.1 μ.2).load x ≤
          G * (A - B * τ) := by
      intro τ hτ hAB
      calc _ ≤ ∑ μ : N.kids p, Real.sqrt (Sy.K μ.1 / Sy.K ν) *
            (Φ * Real.sqrt (Sy.K μ.1 + Sy.U μ.1 x) *
              (A - B * ((Sy.s μ.1 x : ℝ) + 1) ^ (-ε))) := by
            refine Finset.sum_le_sum fun μ _ => ?_
            rw [hw, hc]
            exact mul_le_mul_of_nonneg_left (hD p μ.1 μ.2 x (N.dom_kids p x hxd hσ μ.1 μ.2)
              (N.cons_neg p x hxd hx hσ μ.1 μ.2)) (Real.sqrt_nonneg _)
        _ = ∑ μ ∈ N.kids p, Real.sqrt (Sy.K μ / Sy.K ν) *
            (Φ * Real.sqrt (Sy.K μ + Sy.U μ x) * (A - B * ((Sy.s μ x : ℝ) + 1) ^ (-ε))) :=
            Finset.sum_coe_sort (N.kids p) fun μ => Real.sqrt (Sy.K μ / Sy.K ν) *
              (Φ * Real.sqrt (Sy.K μ + Sy.U μ x) * (A - B * ((Sy.s μ x : ℝ) + 1) ^ (-ε)))
        _ ≤ _ := negative_continuation (N.kids p) Sy.K (fun μ => Sy.U μ x) (fun μ => Sy.s μ x)
            (Sy.K_pos ν) (fun μ _ => (Sy.K_pos μ).le)
            (fun μ hμ => Sy.U_nonneg μ x (N.dom_kids p x hxd hσ μ hμ)) (N.mass p)
            (N.vol p x hxd hσ) hΦ hB0 hτ hAB
    cases hu : N.useful p x
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      refine hbound t (fun μ hμ => src_le hε0 (N.src p x hxd hσ μ hμ)) ?_
      have h1 := mul_le_mul_of_nonneg_left ht1 hB0
      have h2 := mul_le_mul_of_nonneg_left hρε hB0
      linarith
    · simp only [↓reduceIte]
      refine (hbound (ρ ^ (-ε) * t) (fun μ hμ => tau_le hρ0 hε0 (Nat.cast_nonneg _)
        (N.central p x hxd hu hσ μ hμ)) ?_).trans (le_of_eq (by ring))
      have h1 : ρ ^ (-ε) * t ≤ ρ ^ (-ε) := mul_le_of_le_one_right (by linarith) ht1
      have h2 := mul_le_mul_of_nonneg_left h1 hB0
      linarith
  · have hM : 0 ≤ ∑ p, if N.useful p x then dot (N.σ x p) (N.σ x p) else 0 :=
      Finset.sum_nonneg fun p _ => ite_nonneg (dot_self_nonneg _) le_rfl
    exact pay_le hM hG ht0 hB (N.pay_neg x hxd hx)

omit [DecidableEq I] [Fintype S] in
/-- The load bound of one step on a positive input. -/
private theorem pos_step (Sy : System I S 𝒩) {ρ ε Φ Φ' C A' B' : ℝ} {ν : 𝒩}
    (N : Node Sy ρ ε Φ Φ' C ν) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΦ' : 0 ≤ Φ') (hB'0 : 0 ≤ B') (hB' : C ≤ B' * (ρ ^ (-ε) - 1))
    (hA' : B' * ρ ^ (-ε) ≤ A' * (1 - ε)) (hA'0 : 0 ≤ A')
    (D : ∀ p, ∀ μ ∈ N.kids p, PromiseDual (Sy.r μ) (Sy.dom μ)) (c : 𝒩 → ℝ)
    (hc : ∀ μ, c μ ^ 2 = Real.sqrt (Sy.K μ / Sy.K ν))
    (hD : ∀ p μ (hμ : μ ∈ N.kids p) x, Sy.dom μ x → 0 < Sy.r μ x → (D p μ hμ).load x ≤
      Φ' * Real.sqrt (Sy.K μ) *
        (A' * (Sy.r μ x : ℝ) ^ (-ε) - B' * ((Sy.s μ x : ℝ) + 1) ^ (-ε)))
    (x : I → S) (hxd : Sy.dom ν x) (hx : 0 < Sy.r ν x) :
    N.pload x + ∑ p, dot (N.σ x p) (N.σ x p) *
        ∑ μ : N.kids p,
          CertificateAssembly.weight (Sy.r ν) Sy.r c x μ.1 ^ 2 * (D p μ.1 μ.2).load x ≤
      Φ' * Real.sqrt (Sy.K ν) *
        (A' * (Sy.r ν x : ℝ) ^ (-ε) - B' * ((Sy.s ν x : ℝ) + 1) ^ (-ε)) := by
  set t := ((Sy.s ν x : ℝ) + 1) ^ (-ε) with ht
  set G := Φ' * Real.sqrt (Sy.K ν) with hGdef
  set R : ℝ := (Sy.r ν x : ℝ) with hRdef
  have hR : 0 < R := Nat.cast_pos.mpr hx
  have hρε : 1 ≤ ρ ^ (-ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ0 hρ1.le (by linarith)
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have hRt : t ≤ R ^ (-ε) := Real.rpow_le_rpow_of_nonpos hR (Sy.r_le ν x hxd) (by linarith)
  have hRt0 : 0 ≤ R ^ (-ε) := Real.rpow_nonneg hR.le _
  have hG : 0 ≤ G := mul_nonneg hΦ' (Real.sqrt_nonneg _)
  have hterm : ∀ p μ (hμ : μ ∈ N.kids p), Sy.dom μ x →
      CertificateAssembly.weight (Sy.r ν) Sy.r c x μ ^ 2 * (D p μ hμ).load x ≤
        G * (((Sy.r μ x : ℝ) / R) ^ 2 *
          (A' * ((Sy.r μ x : ℝ) / R * R) ^ (-ε) - B' * ((Sy.s μ x : ℝ) + 1) ^ (-ε))) := by
    intro p μ hμ hμd
    have hw :
        CertificateAssembly.weight (Sy.r ν) Sy.r c x μ = ((Sy.r μ x : ℝ) / R) / c μ := by
      simp [CertificateAssembly.weight, hx, hRdef]
    rcases Nat.eq_zero_or_pos (Sy.r μ x) with h0 | h0
    · simp [hw, h0]
    · have hKμ := Sy.K_pos μ
      have hKν := Sy.K_pos ν
      have hsμ : 0 < Real.sqrt (Sy.K μ) := Real.sqrt_pos.mpr hKμ
      have hsν : 0 < Real.sqrt (Sy.K ν) := Real.sqrt_pos.mpr hKν
      have hid : CertificateAssembly.weight (Sy.r ν) Sy.r c x μ ^ 2 * Real.sqrt (Sy.K μ) =
          ((Sy.r μ x : ℝ) / R) ^ 2 * Real.sqrt (Sy.K ν) := by
        rw [hw, div_pow, hc, Real.sqrt_div hKμ.le]
        field_simp
      rw [div_mul_cancel₀ _ hR.ne']
      calc _ ≤ CertificateAssembly.weight (Sy.r ν) Sy.r c x μ ^ 2 * (Φ' * Real.sqrt (Sy.K μ) *
            (A' * (Sy.r μ x : ℝ) ^ (-ε) - B' * ((Sy.s μ x : ℝ) + 1) ^ (-ε))) :=
            mul_le_mul_of_nonneg_left (hD p μ hμ x hμd h0) (sq_nonneg _)
        _ = Φ' * (CertificateAssembly.weight (Sy.r ν) Sy.r c x μ ^ 2 * Real.sqrt (Sy.K μ)) *
            (A' * (Sy.r μ x : ℝ) ^ (-ε) - B' * ((Sy.s μ x : ℝ) + 1) ^ (-ε)) := by ring
        _ = _ := by rw [hid]; ring
  refine node_balance (fun p => dot (N.σ x p) (N.σ x p))
    (fun p => ∑ μ : N.kids p,
      CertificateAssembly.weight (Sy.r ν) Sy.r c x μ.1 ^ 2 * (D p μ.1 μ.2).load x)
    (fun p => N.useful p x) (S := G * (B' * (ρ ^ (-ε) - 1)) * t)
    (fun p => dot_self_nonneg _) (N.norm x hxd) ?_ ?_
  · intro p hp
    have hσ := ne_zero_of_dot_pos hp
    have hbound : ∀ κ : ℝ, 1 ≤ κ → B' * κ ≤ A' * (1 - ε) →
        (∀ μ ∈ N.kids p, κ * t ≤ ((Sy.s μ x : ℝ) + 1) ^ (-ε)) →
        ∑ μ : N.kids p,
            CertificateAssembly.weight (Sy.r ν) Sy.r c x μ.1 ^ 2 * (D p μ.1 μ.2).load x ≤
          G * (A' * R ^ (-ε) - B' * t - B' * (κ - 1) * t) := by
      intro κ hκ hA'κ hsj
      rcases (N.kids p).eq_empty_or_nonempty with he | hne
      · rw [Finset.sum_eq_zero fun μ _ => (by simpa [he] using μ.2 : False).elim]
        refine mul_nonneg hG ?_
        have h1 : B' * κ ≤ A' := by nlinarith
        have h2 : B' * κ * t ≤ B' * κ * R ^ (-ε) :=
          mul_le_mul_of_nonneg_left hRt (mul_nonneg hB'0 (by linarith))
        have h3 : B' * κ * R ^ (-ε) ≤ A' * R ^ (-ε) := mul_le_mul_of_nonneg_right h1 hRt0
        linarith
      · have hsum : ∑ μ ∈ N.kids p, (Sy.r μ x : ℝ) / R = 1 := by
          rw [← Finset.sum_div, ← Nat.cast_sum, N.cons_pos p x hxd hx hσ hne, div_self hR.ne']
        calc _ ≤ ∑ μ : N.kids p, G * (((Sy.r μ.1 x : ℝ) / R) ^ 2 *
              (A' * ((Sy.r μ.1 x : ℝ) / R * R) ^ (-ε) -
                B' * ((Sy.s μ.1 x : ℝ) + 1) ^ (-ε))) :=
              Finset.sum_le_sum fun μ _ => hterm p μ.1 μ.2 (N.dom_kids p x hxd hσ μ.1 μ.2)
          _ = ∑ μ ∈ N.kids p, G * (((Sy.r μ x : ℝ) / R) ^ 2 *
              (A' * ((Sy.r μ x : ℝ) / R * R) ^ (-ε) - B' * ((Sy.s μ x : ℝ) + 1) ^ (-ε))) :=
              Finset.sum_coe_sort (N.kids p) fun μ => G * (((Sy.r μ x : ℝ) / R) ^ 2 *
                (A' * ((Sy.r μ x : ℝ) / R * R) ^ (-ε) - B' * ((Sy.s μ x : ℝ) + 1) ^ (-ε)))
          _ = G * ∑ μ ∈ N.kids p, ((Sy.r μ x : ℝ) / R) ^ 2 *
              (A' * ((Sy.r μ x : ℝ) / R * R) ^ (-ε) - B' * ((Sy.s μ x : ℝ) + 1) ^ (-ε)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (positive_continuation (N.kids p)
              (fun μ => (Sy.r μ x : ℝ) / R) (fun μ => Sy.s μ x) hε0 hε1
              (fun μ _ => by positivity) hsum hR (Sy.r_le ν x hxd) hκ hB'0
              hA'κ hsj) hG
    cases hu : N.useful p x
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      refine (hbound 1 le_rfl ?_ fun μ hμ => ?_).trans (le_of_eq (by ring))
      · have h1 := mul_le_mul_of_nonneg_left hρε hB'0
        linarith
      · rw [one_mul]
        exact src_le hε0 (N.src p x hxd hσ μ hμ)
    · simp only [↓reduceIte]
      refine (hbound (ρ ^ (-ε)) hρε hA' fun μ hμ => tau_le hρ0 hε0 (Nat.cast_nonneg _)
        (N.central p x hxd hu hσ μ hμ)).trans (le_of_eq (by ring))
  · have hM : 0 ≤ ∑ p, if N.useful p x then dot (N.σ x p) (N.σ x p) else 0 :=
      Finset.sum_nonneg fun p _ => ite_nonneg (dot_self_nonneg _) le_rfl
    exact pay_le hM hG ht0 hB' (N.pay_pos x hxd hx)

omit [DecidableEq I] [Fintype S] in
/-- `exists_certificate` under the extra hypothesis `0 ≤ A'`. -/
private theorem exists_certificate_of_nonneg (Sy : System I S 𝒩) (hwf : WellFounded Sy.rel)
    {ρ ε Φ Φ' C A B A' B' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΦ : 0 ≤ Φ) (hΦ' : 0 ≤ Φ') (hB0 : 0 ≤ B) (hB'0 : 0 ≤ B')
    (hB : C ≤ B * (ρ ^ (-ε) - 1)) (hB' : C ≤ B' * (ρ ^ (-ε) - 1))
    (hA : B * ρ ^ (-ε) ≤ A) (hA' : B' * ρ ^ (-ε) ≤ A' * (1 - ε)) (hA'0 : 0 ≤ A')
    (node : ∀ ν, Node Sy ρ ε Φ Φ' C ν) (ν : 𝒩) :
    ∃ F : PromiseDual (Sy.r ν) (Sy.dom ν),
      (∀ x, Sy.dom ν x → Sy.r ν x = 0 → F.load x ≤
        Φ * Real.sqrt (Sy.K ν + Sy.U ν x) * (A - B * ((Sy.s ν x : ℝ) + 1) ^ (-ε))) ∧
      (∀ x, Sy.dom ν x → 0 < Sy.r ν x → F.load x ≤
        Φ' * Real.sqrt (Sy.K ν) *
          (A' * (Sy.r ν x : ℝ) ^ (-ε) - B' * ((Sy.s ν x : ℝ) + 1) ^ (-ε))) := by
  induction ν using hwf.induction with
  | h ν ih =>
  choose D hDneg hDpos using ih
  let c : 𝒩 → ℝ := fun μ => (Sy.K μ / Sy.K ν) ^ (1 / 4 : ℝ)
  have hc : ∀ μ, c μ ^ 2 = Real.sqrt (Sy.K μ / Sy.K ν) := by
    intro μ
    have h0 : 0 ≤ Sy.K μ / Sy.K ν := (div_pos (Sy.K_pos μ) (Sy.K_pos ν)).le
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0, Real.sqrt_eq_rpow]
    norm_num
  have hc0 : ∀ p, ∀ μ ∈ (node ν).kids p, c μ ≠ 0 := fun _ μ _ =>
    (Real.rpow_pos_of_pos (div_pos (Sy.K_pos μ) (Sy.K_pos ν)) _).ne'
  let D' : ∀ p, ∀ μ ∈ (node ν).kids p, PromiseDual (Sy.r μ) (Sy.dom μ) :=
    fun p μ hμ => D μ ((node ν).dec p μ hμ)
  refine ⟨assemble (node ν).toStep Sy.r Sy.dom D' c hc0 (node ν).cons_pos (node ν).cons_neg
    (node ν).dom_kids, ?_, ?_⟩
  · intro x hxd hx
    rw [assemble_load]
    exact neg_step Sy (node ν) hρ0 hρ1 hε0 hΦ hB0 hB hA D' c hc
      (fun p μ hμ x hμd hx => hDneg μ _ x hμd hx) x hxd hx
  · intro x hxd hx
    rw [assemble_load]
    exact pos_step Sy (node ν) hρ0 hρ1 hε0 hε1 hΦ' hB'0 hB' hA' hA'0 D' c hc
      (fun p μ hμ x hμd hx => hDpos μ _ x hμd hx) x hxd hx

omit [DecidableEq I] [Fintype S] in
/-- The exact-certificate induction: every node has one exact dual on its promise whose negative
and positive loads there are bounded by the potentials. -/
theorem exists_certificate (Sy : System I S 𝒩) (hwf : WellFounded Sy.rel)
    {ρ ε Φ Φ' C A B A' B' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΦ : 0 ≤ Φ) (hΦ' : 0 ≤ Φ') (hB0 : 0 ≤ B) (hB'0 : 0 ≤ B')
    (hB : C ≤ B * (ρ ^ (-ε) - 1)) (hB' : C ≤ B' * (ρ ^ (-ε) - 1))
    (hA : B * ρ ^ (-ε) ≤ A) (hA' : B' * ρ ^ (-ε) ≤ A' * (1 - ε))
    (node : ∀ ν, Node Sy ρ ε Φ Φ' C ν) (ν : 𝒩) :
    ∃ F : PromiseDual (Sy.r ν) (Sy.dom ν),
      (∀ x, Sy.dom ν x → Sy.r ν x = 0 → F.load x ≤
        Φ * Real.sqrt (Sy.K ν + Sy.U ν x) * (A - B * ((Sy.s ν x : ℝ) + 1) ^ (-ε))) ∧
      (∀ x, Sy.dom ν x → 0 < Sy.r ν x → F.load x ≤
        Φ' * Real.sqrt (Sy.K ν) *
          (A' * (Sy.r ν x : ℝ) ^ (-ε) - B' * ((Sy.s ν x : ℝ) + 1) ^ (-ε))) := by
  have hA'0 : 0 ≤ A' := by
    by_contra h
    have h1 := mul_nonneg hB'0 (Real.rpow_nonneg hρ0.le (-ε))
    have h2 : A' * (1 - ε) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge h) (sub_pos.mpr hε1)
    linarith
  exact exists_certificate_of_nonneg Sy hwf hρ0 hρ1 hε0 hε1.le hΦ hΦ' hB0 hB'0 hB hB' hA hA'
    hA'0 node ν

/-- The constants: for `0 < ρ < 1`, `0 < ε < 1` and `C ≥ 0` there are `A`, `B`, `A'`, `B'`
meeting the hypotheses of `exists_certificate` (with `B' = B`). -/
theorem certificate_constants {ρ ε C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hC : 0 ≤ C) :
    ∃ A B A' : ℝ, 0 ≤ B ∧ C ≤ B * (ρ ^ (-ε) - 1) ∧ B * ρ ^ (-ε) ≤ A ∧
      B * ρ ^ (-ε) ≤ A' * (1 - ε) := by
  have hρε : 1 < ρ ^ (-ε) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hρ0 hρ1 (by linarith)
  have hd : 0 < ρ ^ (-ε) - 1 := sub_pos.mpr hρε
  have hε : 0 < 1 - ε := sub_pos.mpr hε1
  refine ⟨C / (ρ ^ (-ε) - 1) * ρ ^ (-ε), C / (ρ ^ (-ε) - 1),
    C / (ρ ^ (-ε) - 1) * ρ ^ (-ε) / (1 - ε), div_nonneg hC hd.le,
    (div_mul_cancel₀ C hd.ne').ge, le_rfl, (div_mul_cancel₀ _ hε.ne').ge⟩

omit [DecidableEq I] [Fintype S] in
/-- `exists_lowerDual` under the extra hypothesis `0 ≤ A'`. -/
private theorem exists_lowerDual_of_nonneg (Sy : System I S 𝒩) (hwf : WellFounded Sy.rel)
    {ρ ε Φ Φ' C A B A' B' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΦ : 0 ≤ Φ) (hΦ' : 0 ≤ Φ') (hB0 : 0 ≤ B) (hB'0 : 0 ≤ B')
    (hB : C ≤ B * (ρ ^ (-ε) - 1)) (hB' : C ≤ B' * (ρ ^ (-ε) - 1))
    (hA : B * ρ ^ (-ε) ≤ A) (hA' : B' * ρ ^ (-ε) ≤ A' * (1 - ε)) (hA'0 : 0 ≤ A')
    (node : ∀ ν, Node Sy ρ ε Φ Φ' C ν) (ν : 𝒩) :
    ∃ F : PromiseDual (Sy.r ν) (Sy.dom ν),
      (∀ x, Sy.dom ν x → Sy.r ν x = 0 → F.load x ≤ A * Φ * Real.sqrt (Sy.K ν + Sy.U ν x)) ∧
      (∀ x, Sy.dom ν x → 0 < Sy.r ν x →
        F.load x ≤ A' * Φ' * Real.sqrt (Sy.K ν) / (Sy.r ν x : ℝ) ^ ε) := by
  obtain ⟨F, hneg, hpos⟩ := exists_certificate_of_nonneg Sy hwf hρ0 hρ1 hε0 hε1 hΦ hΦ' hB0
    hB'0 hB hB' hA hA' hA'0 node ν
  refine ⟨F, fun x hxd hx => (hneg x hxd hx).trans ?_, fun x hxd hx => (hpos x hxd hx).trans ?_⟩
  · have ht : 0 ≤ ((Sy.s ν x : ℝ) + 1) ^ (-ε) := Real.rpow_nonneg (by positivity) _
    have h1 := mul_le_mul_of_nonneg_left (mul_nonneg hB0 ht)
      (mul_nonneg hΦ (Real.sqrt_nonneg (Sy.K ν + Sy.U ν x)))
    linarith
  · have ht : 0 ≤ ((Sy.s ν x : ℝ) + 1) ^ (-ε) := Real.rpow_nonneg (by positivity) _
    have h1 := mul_le_mul_of_nonneg_left (mul_nonneg hB'0 ht)
      (mul_nonneg hΦ' (Real.sqrt_nonneg (Sy.K ν)))
    rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    linarith

omit [DecidableEq I] [Fintype S] in
/-- The lower exact dual in the form of `eq:invariant` on a node's promise: negatives
`A Φ sqrt (K + U)` and positives `A' Φ' sqrt K / r ^ ε`. -/
theorem exists_lowerDual (Sy : System I S 𝒩) (hwf : WellFounded Sy.rel)
    {ρ ε Φ Φ' C A B A' B' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΦ : 0 ≤ Φ) (hΦ' : 0 ≤ Φ') (hB0 : 0 ≤ B) (hB'0 : 0 ≤ B')
    (hB : C ≤ B * (ρ ^ (-ε) - 1)) (hB' : C ≤ B' * (ρ ^ (-ε) - 1))
    (hA : B * ρ ^ (-ε) ≤ A) (hA' : B' * ρ ^ (-ε) ≤ A' * (1 - ε))
    (node : ∀ ν, Node Sy ρ ε Φ Φ' C ν) (ν : 𝒩) :
    ∃ F : PromiseDual (Sy.r ν) (Sy.dom ν),
      (∀ x, Sy.dom ν x → Sy.r ν x = 0 → F.load x ≤ A * Φ * Real.sqrt (Sy.K ν + Sy.U ν x)) ∧
      (∀ x, Sy.dom ν x → 0 < Sy.r ν x →
        F.load x ≤ A' * Φ' * Real.sqrt (Sy.K ν) / (Sy.r ν x : ℝ) ^ ε) := by
  have hA'0 : 0 ≤ A' := by
    by_contra h
    have h1 := mul_nonneg hB'0 (Real.rpow_nonneg hρ0.le (-ε))
    have h2 : A' * (1 - ε) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge h) (sub_pos.mpr hε1)
    linarith
  exact exists_lowerDual_of_nonneg Sy hwf hρ0 hρ1 hε0 hε1.le hΦ hΦ' hB0 hB'0 hB hB' hA hA'
    hA'0 node ν

omit [DecidableEq I] [Fintype S] in
/-- `exists_rootDual` under the extra hypothesis `0 ≤ A'`. -/
private theorem exists_rootDual_of_nonneg (Sy : System I S 𝒩) (hwf : WellFounded Sy.rel)
    {ρ ε Φ Φ' C A B A' B' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΦ : 0 ≤ Φ) (hΦ' : 0 ≤ Φ') (hB0 : 0 ≤ B) (hB'0 : 0 ≤ B')
    (hB : C ≤ B * (ρ ^ (-ε) - 1)) (hB' : C ≤ B' * (ρ ^ (-ε) - 1))
    (hA : B * ρ ^ (-ε) ≤ A) (hA' : B' * ρ ^ (-ε) ≤ A' * (1 - ε)) (hA'0 : 0 ≤ A')
    (node : ∀ ν, Node Sy ρ ε Φ Φ' C ν) (ν : 𝒩) (hroot : ∀ x, Sy.dom ν x) :
    ∃ F : SourceDual (Sy.r ν),
      (∀ x, Sy.r ν x = 0 → F.load x ≤ A * Φ * Real.sqrt (Sy.K ν + Sy.U ν x)) ∧
      (∀ x, 0 < Sy.r ν x → F.load x ≤ A' * Φ' * Real.sqrt (Sy.K ν) / (Sy.r ν x : ℝ) ^ ε) := by
  obtain ⟨F, hneg, hpos⟩ := exists_lowerDual_of_nonneg Sy hwf hρ0 hρ1 hε0 hε1 hΦ hΦ' hB0
    hB'0 hB hB' hA hA' hA'0 node ν
  refine ⟨F.toSourceDual hroot, fun x hx => ?_, fun x hx => ?_⟩
  · rw [PromiseDual.toSourceDual_load]
    exact hneg x (hroot x) hx
  · rw [PromiseDual.toSourceDual_load]
    exact hpos x (hroot x) hx

omit [DecidableEq I] [Fintype S] in
/-- At a root, a node whose promise is every input (depth zero in `prop:lift`), the lower exact
dual is a `SourceDual` with the `eq:invariant` loads on every input. -/
theorem exists_rootDual (Sy : System I S 𝒩) (hwf : WellFounded Sy.rel)
    {ρ ε Φ Φ' C A B A' B' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΦ : 0 ≤ Φ) (hΦ' : 0 ≤ Φ') (hB0 : 0 ≤ B) (hB'0 : 0 ≤ B')
    (hB : C ≤ B * (ρ ^ (-ε) - 1)) (hB' : C ≤ B' * (ρ ^ (-ε) - 1))
    (hA : B * ρ ^ (-ε) ≤ A) (hA' : B' * ρ ^ (-ε) ≤ A' * (1 - ε))
    (node : ∀ ν, Node Sy ρ ε Φ Φ' C ν) (ν : 𝒩) (hroot : ∀ x, Sy.dom ν x) :
    ∃ F : SourceDual (Sy.r ν),
      (∀ x, Sy.r ν x = 0 → F.load x ≤ A * Φ * Real.sqrt (Sy.K ν + Sy.U ν x)) ∧
      (∀ x, 0 < Sy.r ν x → F.load x ≤ A' * Φ' * Real.sqrt (Sy.K ν) / (Sy.r ν x : ℝ) ^ ε) := by
  obtain ⟨F, hneg, hpos⟩ := exists_lowerDual Sy hwf hρ0 hρ1 hε0 hε1 hΦ hΦ' hB0 hB'0 hB hB' hA
    hA' node ν
  refine ⟨F.toSourceDual hroot, fun x hx => ?_, fun x hx => ?_⟩
  · rw [PromiseDual.toSourceDual_load]
    exact hneg x (hroot x) hx
  · rw [PromiseDual.toSourceDual_load]
    exact hpos x (hroot x) hx

/-- The lower exact dual feeds the threshold detectors: every root node gets native dyadic
detectors for its targets, with volume allowance `W` and accuracy `e`, `a`. -/
theorem exists_dyadicDetectors_of_nodes (Sy : System I S 𝒩) (hwf : WellFounded Sy.rel)
    {ρ ε Φ Φ' C A B A' B' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΦ : 0 < Φ) (hΦ' : 0 < Φ') (hB0 : 0 ≤ B) (hB'0 : 0 ≤ B')
    (hB : C ≤ B * (ρ ^ (-ε) - 1)) (hB' : C ≤ B' * (ρ ^ (-ε) - 1))
    (hA : B * ρ ^ (-ε) ≤ A) (hA' : B' * ρ ^ (-ε) ≤ A' * (1 - ε)) (hApos : 0 < A)
    (hA'pos : 0 < A') (node : ∀ ν, Node Sy ρ ε Φ Φ' C ν) (ν : 𝒩) (hroot : ∀ x, Sy.dom ν x)
    {W : ℝ} (hW : 0 ≤ W)
    (e a : ℕ) :
    Nonempty (DyadicDetectors (Sy.r ν) (Sy.U ν) (A * Φ) (A' * Φ' * Real.sqrt (Sy.K ν))
      (Sy.K ν) ε W e a) := by
  obtain ⟨F, hneg, hpos⟩ := exists_rootDual_of_nonneg Sy hwf hρ0 hρ1 hε0 hε1 hΦ.le hΦ'.le hB0
    hB'0 hB hB' hA hA' hA'pos.le node ν hroot
  exact exists_dyadicDetectors F (Sy.U ν) (mul_pos hApos hΦ)
    (mul_pos (mul_pos hA'pos hΦ') (Real.sqrt_pos.mpr (Sy.K_pos ν))) (Sy.K_pos ν) hW hε0.le hneg
    hpos e a

end MonoidProduct.Jones.CertificateInduction
