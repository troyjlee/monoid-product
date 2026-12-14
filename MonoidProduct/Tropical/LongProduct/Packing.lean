import MonoidProduct.Tropical.LongProduct.Family
import QuantumQueryComplexity.Quantum.Postcomp
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Rectangular packing of tropical entry problems

Apply the list construction first to columns, then to rows. Copies share
internal states, and use the same finite alphabet of embedded data letters.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Finset QuantumQueryComplexity
open scoped Classical

variable {X I S Y D : Type} {k m n s t r : ℕ}

/-- Width needed for an s by t rectangle with r internal states. -/
abbrev width (s t r : ℕ) := s + (1 + (r + t) + t)

/-- One opening and closing per column block and two more per row. -/
def slots (s t m : ℕ) := s * (t * (m + 2) + 2)

/-- Parallel instances of the read oracle. -/
def copies (D : Type) (read : X → I → S) (x : D → X) (q : D × I) : S := read (x q.1) q.2

/-- Pull a valid program back to one cell of a collection of disjoint inputs. -/
lemma pull_valid {A : Finset (UTrop k)} {read : X → I → S}
    {w : Program X k} (hw : Valid read A w) (d : D) :
    Valid (copies D read) A (w.map fun l x => l (x d)) := by
  constructor
  · intro l hl x
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
    exact hw.mem g hg (x d)
  · intro l hl
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
    rcases hw.slot g hg with h | ⟨i, hi⟩
    · exact Or.inl fun x y => h _ _
    · exact Or.inr ⟨(d,i), fun x y => hi (x d) (y d)⟩
  · exact hw.int

/-- Packing with a common lower clipping level. The alphabet overhead is
linear in the number of row and column destinations. -/
theorem rectangle [Finite X] (read : X → I → S) (A : Finset (UTrop r))
    (w : Program X r) (h : Valid read A w) (a z : Fin r) (b : ℝ) (s t : ℕ) :
    ∃ (F : Finset (UTrop (width s t r))) (v : Program (Fin s × Fin t → X) (width s t r)),
      Valid (copies (Fin s × Fin t) read) F v ∧ F.card ≤ A.card + 2*t + 2*s ∧
      v.length = slots s t w.length ∧
      ∀ x i j, (↑b : Trop) ⊔ (run v x).val (src (1 + (r + t)) t i) (dst s (1 + (r + t)) j) =
        (↑b : Trop) ⊔ (run w (x (i,j))).val a z := by
  obtain ⟨G, u, hu, hg, hlen, he⟩ := batch (m := w.length) (copies (Fin t) read) A h.int
    (fun d => w.map fun l x => l (x d)) (pull_valid h) (fun _ => by simp)
    (fun _ (_ : Fin 1) => True) (fun d j => d = j) (fun _ j => j)
    (by simp) a (fun _ => z) b
  obtain ⟨F, v, hv, hf, hvlen, hvout⟩ := batch (m := u.length)
    (copies (Fin s) (copies (Fin t) read)) G hu.int (fun d => u.map fun l x => l (x d))
    (pull_valid hu) (fun _ => by simp)
    (fun d i => d = i) (fun _ (_ : Fin t) => True) (fun i _ => i)
    (by simp) (src r t (0 : Fin 1)) (dst 1 r) b
  let curry (x : Fin s × Fin t → X) (i : Fin s) (j : Fin t) := x (i,j)
  refine ⟨F, v.map (fun l x => l (curry x)), ⟨?_, ?_, hv.int⟩, ?_, ?_, ?_⟩
  · intro l hl x
    obtain ⟨g, hm, rfl⟩ := List.mem_map.mp hl
    exact hv.mem _ hm _
  · intro l hl
    obtain ⟨g, hm, rfl⟩ := List.mem_map.mp hl
    rcases hv.slot _ hm with H | ⟨⟨i,j,q⟩, H⟩
    · exact Or.inl fun _ _ => H _ _
    · exact Or.inr ⟨((i,j),q), fun x y => H (curry x) (curry y)⟩
  · simp only [Fintype.card_fin] at hf hg
    omega
  · simp [slots, hvlen, hlen]
  · intro x i j
    have e := hvout (curry x) i j
    simp only [run, List.map_map, Function.comp_def] at e ⊢
    refine e.trans ?_
    simpa only [run, List.map_map, Function.comp_def, curry] using he (curry x i) 0 j

/-- Below a single public floor all values in a finite family are absent.
Consequently clipping to that floor is injective on the family. -/
theorem decoding_floor [Finite X] (f : X → Trop) :
    ∃ b : ℝ, ∀ x y, (↑b : Trop) ⊔ f x = (↑b : Trop) ⊔ f y → f x = f y := by
  obtain ⟨B,hB⟩ := (Set.finite_range fun x => (f x).unbotD 0).bddBelow
  have H (x : X) : f x = ⊥ ∨ (↑(B-1) : Trop) < f x := by
    rcases eq_or_ne (f x) ⊥ with hx | hx
    · exact Or.inl hx
    obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hx
    have h : B ≤ (f x).unbotD 0 := hB ⟨x,rfl⟩
    rw [← ha, WithBot.unbotD_coe] at h
    rw [← ha]
    exact Or.inr (WithBot.coe_lt_coe.mpr (by linarith))
  refine ⟨B-1, fun x y h => ?_⟩
  rcases H x with hx | hx <;> rcases H y with hy | hy
  · rw [hx, hy]
  · rw [hx, sup_bot_eq, sup_eq_right.mpr hy.le] at h
    exact (hy.ne h).elim
  · rw [hy, sup_bot_eq, sup_eq_right.mpr hx.le] at h
    exact (hx.ne h.symm).elim
  · rwa [sup_eq_right.mpr hx.le, sup_eq_right.mpr hy.le] at h

/-- The public floor of `decoding_floor` can be taken to be an integer. -/
theorem decoding_floor_int [Finite X] (f : X → Trop) :
    ∃ b : ℝ, (∃ z : ℤ, b = z) ∧
      ∀ x y, (↑b : Trop) ⊔ f x = (↑b : Trop) ⊔ f y → f x = f y := by
  obtain ⟨B,hB⟩ := (Set.finite_range fun x => (f x).unbotD 0).bddBelow
  have H (x : X) : f x = ⊥ ∨ (↑(((⌊B⌋ - 1 : ℤ) : ℝ)) : Trop) < f x := by
    rcases eq_or_ne (f x) ⊥ with hx | hx
    · exact Or.inl hx
    obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hx
    have h : B ≤ (f x).unbotD 0 := hB ⟨x,rfl⟩
    rw [← ha, WithBot.unbotD_coe] at h
    rw [← ha]
    refine Or.inr (WithBot.coe_lt_coe.mpr ?_)
    have := Int.floor_le B
    push_cast
    linarith
  refine ⟨((⌊B⌋ - 1 : ℤ) : ℝ), ⟨_, rfl⟩, fun x y h => ?_⟩
  rcases H x with hx | hx <;> rcases H y with hy | hy
  · rw [hx, hy]
  · rw [hx, sup_bot_eq, sup_eq_right.mpr hy.le] at h
    exact (hy.ne h).elim
  · rw [hy, sup_bot_eq, sup_eq_right.mpr hx.le] at h
    exact (hx.ne h.symm).elim
  · rwa [sup_eq_right.mpr hx.le, sup_eq_right.mpr hy.le] at h

/-- Product of a word over a finite subalphabet of actual matrices. -/
def product (A : Finset (UTrop k)) (n : ℕ) (x : Fin n → ↥A) : UTrop k :=
  (List.ofFn fun i => (x i).val).prod

/-- Inserting public identity matrices pads the oracle to any larger length. -/
theorem pad_oracle (read : X → I → S) (D : Type)
    {A : Finset (UTrop k)} {w : Program (D → X) k}
    (hv : Valid (copies D read) A w) (hn : w.length ≤ n) :
    ∃ R : (D → X) → Fin n → ↥(insert (1 : UTrop k) A),
      LocalReads read R ∧ ∀ x, product (insert 1 A) n (R x) = run w x := by
  let v : Program (D → X) k := w ++ List.replicate (n - w.length) (fun _ => 1)
  have hl : v.length = n := by simp [v, Nat.add_sub_of_le hn]
  have h : Valid (copies D read) (insert 1 A) v := by
    constructor
    · intro l he x
      rcases List.mem_append.mp he with hm | hm
      · exact mem_insert_of_mem (hv.mem _ hm _)
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hm
        simp
    · intro l he
      rcases List.mem_append.mp he with hm | hm
      · exact hv.slot _ hm
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hm
        exact Or.inl fun _ _ => rfl
    · intro M hM
      rcases mem_insert.mp hM with rfl | hM
      · exact integral_one
      · exact hv.int M hM
  let R : (D → X) → Fin v.length → ↥(insert (1 : UTrop k) A) :=
    fun x i => ⟨v.get i x, h.mem _ (List.get_mem _ i) x⟩
  rw [← hl]
  refine ⟨R, ?_, ?_⟩
  · intro j
    rcases h.slot _ (List.get_mem _ j) with hp | ⟨⟨c,i⟩,hp⟩
    · exact Or.inl fun x y => Subtype.ext (hp x y)
    · exact Or.inr ⟨c,i,fun x y => Subtype.ext_iff.trans (hp x y)⟩
  · intro x
    have he : (List.ofFn fun i => (R x i).val) = v.map (fun l => l x) := by
      have e := congrArg (List.map fun l : (D → X) → UTrop k => l x) (List.ofFn_get v)
      rw [List.map_ofFn] at e
      exact e
    unfold product
    rw [he]
    simp [v, run]

end MonoidProduct.Tropical.LongProduct
