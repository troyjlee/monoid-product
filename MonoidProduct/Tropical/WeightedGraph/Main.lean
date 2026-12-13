import MonoidProduct.Tropical.WeightedGraph.Ratio
import MonoidProduct.Tropical.WeightedGraph.Lift
import Mathlib.FieldTheory.Finite.GaloisField

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The weighted incidence lemma on the Boolean cube

Use one copy of the field plane for the point inputs and another for
the line inputs. All relabellings below are public equivalences.
-/

noncomputable section
namespace MonoidProduct.Tropical.WeightedGraph.Lower
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator

open QuantumQueryComplexity LongProduct

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {e d : ℕ}

/-- Incidence with both sides enumerated by the same finite set. -/
def incidenceTable (a : Fin d ≃ F × F) (i j : Fin d) : Prop := Incident F (a i) (a j)

private lemma relabel (a : Fin d ≃ F × F) (x : IncVertex F → Bool) :
    collision (incidenceTable a) (x ∘ a.sumCongr a) = graphCollision (incGraph F) x := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [graphCollision_eq_true_iff, collision, decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,h,hi,hj⟩
    exact ⟨.inl (a i), .inr (a j), (incGraph_adj_inl_inr _ _).mpr h, hi, hj⟩
  · rintro ⟨u,v,h,hu,hv⟩
    rcases u with p | l <;> rcases v with p' | l'
    · exact (incGraph_not_adj_inl _ _ h).elim
    · refine ⟨a.symm p, a.symm l', ?_⟩
      simpa [incidenceTable, Equiv.sumCongr, hu, hv] using
        (incGraph_adj_inl_inr _ _).mp h
    · refine ⟨a.symm p', a.symm l, ?_⟩
      simpa [incidenceTable, Equiv.sumCongr, hu, hv] using
        (incGraph_adj_inr_inl _ _).mp h
    · exact (incGraph_not_adj_inr _ _ h).elim

private lemma injective_relabel {X : Type} (a : Fin d ≃ F × F)
    {read : X → IncVertex F → Bool} (hr : Function.Injective read) :
    Function.Injective (fun x => read x ∘ a.sumCongr a) := by
  intro x y he
  apply hr
  funext i
  obtain ⟨j,rfl⟩ := (a.sumCongr a).surjective i
  exact congrFun he j

/-- The weighted incidence adversary for a field of order 2^e.
A point filter has norm at most one, a line filter at most q^(-1/24).
The full norm is at least √(2 q² log₂ q) / 2000. -/
theorem incidence_adversary (a : Fin d ≃ F × F)
    (he : 40000 ≤ e) (hq : Fintype.card F = 2 ^ e) :
    ∃ Γ, IsAdvMatrix (collision (incidenceTable a)) Γ ∧
      √(2 * ((2 : ℝ) ^ e) ^ 2) * (1 / 2000 * √(e : ℝ)) ≤ ‖Γ‖ ∧
      (∀ i : Fin d, ‖Γ ⊙ advD (Sum.inl i)‖ ≤ 1) ∧
      (∀ j : Fin d, ‖Γ ⊙ advD (Sum.inr j)‖ ≤ ((2 : ℝ) ^ e) ^ ((-1 : ℝ) / 24)) := by
  obtain ⟨M,hM,hm₁,hm₂⟩ := weighted_rectangle he hq
  have hx := injective_relabel a (posRead_injective (F := F))
  have hy := injective_relabel a (show Function.Injective (negRead (F := F))
    from fun _ _ h => Subtype.ext h)
  obtain ⟨Γ,hΓ,hn,hf⟩ := lift_adversary (collision (incidenceTable a)) _ _ hx hy
    (fun x => (relabel a (posRead x)).trans (graphCollision_posRead x))
    (fun x => (relabel a (negRead x)).trans (graphCollision_negRead x)) M
  refine ⟨Γ,hΓ,?_,?_,?_⟩
  · apply le_trans _ (hM.trans hn)
    rw [hq]
    push_cast
    have hsq : √(2 * ((2 : ℝ) ^ e) ^ 2) ≤ 2 * 2 ^ e := by
      exact sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow (2 : ℝ)]; gcongr; norm_num⟩
    refine le_trans (mul_le_mul_of_nonneg_right hsq (by positivity)) ?_
    linarith [show 0 ≤ (2 : ℝ) ^ e * √(e : ℝ) by positivity]
  · intro i
    apply le_trans (hf (.inl i))
    change 2 * ‖M ⊙ queryMask F (.inl (a i))‖ ≤ 1
    linarith [hm₁ (a i)]
  · intro j
    apply le_trans (hf (.inr j))
    change 2 * ‖M ⊙ queryMask F (.inr (a j))‖ ≤ _
    linarith [hm₂ (a j)]

/-- There are weighted collision witnesses at every sufficiently large
power of two. The construction uses the incidence graph over a Galois field. -/
theorem weighted_collision : WeightedCollision := by
  classical
  refine ⟨1 / 2000,40000,by norm_num,?_⟩
  intro e he
  let K := GaloisField 2 e
  let : Fintype K := Fintype.ofFinite _
  have hq : Fintype.card K = 2 ^ e := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 e (by omega)
  let a : Fin ((2 ^ e) ^ 2) ≃ K × K := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, Fintype.card_prod, hq, sq])
  exact ⟨incidenceTable a, incidence_adversary a he hq⟩

end MonoidProduct.Tropical.WeightedGraph.Lower
