import MonoidProduct.Tropical.LongProduct.Packet
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Combining independent cells

The same construction can be applied to a family of columns and then
a family of rows. Its alphabet grows by just two letters per block.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Finset
open scoped Classical

variable {s t r m k : ℕ} {I S X Y D : Type}

/-- Every letter belongs to a common alphabet all of whose finite entries are
integers, and is either public or has exactly the equality relation of an
individual input query. -/
structure Valid (read : X → I → S) (A : Finset (UTrop k)) (w : Program X k) : Prop where
  /-- Every possible response is a letter of the alphabet. -/
  mem : ∀ l ∈ w, ∀ x, l x ∈ A
  /-- The physical query at each position is local to one symbol. -/
  slot : ∀ l ∈ w, (∀ x y, l x = l y) ∨ ∃ i, ∀ x y, l x = l y ↔ read x i = read y i
  /-- Every finite entry of every letter of the alphabet is an integer. -/
  int : ∀ M ∈ A, Integral M

private lemma step_valid {read : X → I → S} {A : Finset (UTrop r)}
    {F : Finset (UTrop (s + (r + t)))} {w : Program X r} {v : Program X (s + (r + t))}
    (hw : Valid read A w) (hv : Valid read F v)
    (hF : A.image (internal s t) ⊆ F)
    (en : Fin s → Prop) (ex : Fin t → Prop) (a : Fin r) (z : Fin t → Fin r) (p : ℝ)
    (hp : ∃ c : ℤ, p = c) :
    Valid read (insert (opening t en a p) (insert (closing s ex z p) F))
      (v ++ packet w en ex a z p) := by
  constructor
  · intro l hl x
    simp only [packet, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
      or_false, or_assoc] at hl
    rcases hl with h | rfl | ⟨g,hg,rfl⟩ | rfl
    · exact mem_insert_of_mem (mem_insert_of_mem (hv.mem _ h _))
    · simp
    · exact mem_insert_of_mem (mem_insert_of_mem (hF (mem_image_of_mem _ (hw.mem _ hg _))))
    · simp
  · intro l hl
    simp only [packet, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
      or_false, or_assoc] at hl
    rcases hl with h | rfl | ⟨g,hg,rfl⟩ | rfl
    · exact hv.slot _ h
    · exact Or.inl fun _ _ => rfl
    · rcases hw.slot g hg with hg' | ⟨u, hu⟩
      · exact Or.inl fun x y => congrArg (internal s t) (hg' x y)
      · exact Or.inr ⟨u, fun x y => (internal_injective s t).eq_iff.trans (hu x y)⟩
    · exact Or.inl fun _ _ => rfl
  · intro M hM
    rcases mem_insert.mp hM with rfl | hM
    · exact integral_opening t en a hp
    rcases mem_insert.mp hM with rfl | hM
    · exact integral_closing s ex z hp
    · exact hv.int M hM

/-- Packing one list of blocks, retaining a fixed cell exactly when its
selected block has been visited. This invariant permits repeated blocks. -/
theorem batch_list [Finite X] (read : X → I → S) (A : Finset (UTrop r))
    (hA : ∀ M ∈ A, Integral M) (W : D → Program X r) (hW : ∀ d, Valid read A (W d)) (hlen : ∀ d, (W d).length = m)
    (en : D → Fin s → Prop) (ex : D → Fin t → Prop)
    (pick : Fin s → Fin t → D)
    (hpick : ∀ d i j, en d i ∧ ex d j ↔ d = pick i j)
    (a : Fin r) (z : Fin t → Fin r) (b : ℝ) (ds : List D) :
    ∃ (F : Finset (UTrop (s + (r + t)))) (v : Program X (s + (r + t))),
      Valid read F v ∧ A.image (internal s t) ⊆ F ∧
      F.card ≤ A.card + 2 * ds.length ∧ v.length = ds.length * (m + 2) ∧
      (∀ x i i', (run v x).val (src r t i) (src r t i') = tone s i i') ∧
      ∀ x i j, (↑b : Trop) ⊔ (run v x).val (src r t i) (dst s r j) =
        if pick i j ∈ ds then (↑b : Trop) ⊔ (run (W (pick i j)) x).val a (z j) else ↑b := by
  induction ds using List.reverseRecOn with
  | nil =>
    refine ⟨A.image (internal s t), [], ⟨by simp, by simp, fun M hM => by
        obtain ⟨N, hN, rfl⟩ := mem_image.mp hM
        exact integral_internal (hA N hN)⟩, Subset.rfl,
      by simpa using card_image_le (f := internal s t) (s := A), by simp, ?_, ?_⟩
    · intro x i i'
      simp [run, src, tone]
    · intro x i j
      have hn : src r t i ≠ dst s r j := by
        simp only [src, dst, Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
        omega
      simp [run, tone, hn]
  | append_singleton ds d ih =>
    obtain ⟨F, v, hv, hF, hc, hl, hs, hout⟩ := ih
    obtain ⟨p, hpz, hp⟩ := public_clock_int (run v) (run (W d)) b
    refine ⟨_, _, step_valid (hW d) hv hF (en d) (ex d) a z p hpz, ?_, ?_, ?_, ?_, ?_⟩
    · exact hF.trans ((subset_insert _ _).trans (subset_insert _ _))
    · have h₁ := card_insert_le (closing s (ex d) z p) F
      have h₂ := card_insert_le (opening t (en d) a p) (insert (closing s (ex d) z p) F)
      simp only [List.length_append, List.length_singleton]
      omega
    · simp [hl, packet, hlen, add_mul]
    · intro x i i'
      rw [run_append, run_packet, ← mul_assoc, ← mul_assoc, keep_source, hs]
    · intro x i j
      rw [run_append, run_packet, ← mul_assoc, ← mul_assoc,
        packet_update _ _ _ _ _ _ _ _ _ _ (hs x i) (hp x i), hout]
      by_cases he : d = pick i j
      · subst d
        by_cases hf : pick i j ∈ ds <;> simp [hpick, hf]
      · simp [hpick, he, Ne.symm he]

/-- All cells are recovered when the list contains the whole index type. -/
theorem batch [Fintype D] [Finite X] (read : X → I → S) (A : Finset (UTrop r))
    (hA : ∀ M ∈ A, Integral M) (W : D → Program X r) (hW : ∀ d, Valid read A (W d)) (hlen : ∀ d, (W d).length = m)
    (en : D → Fin s → Prop) (ex : D → Fin t → Prop)
    (pick : Fin s → Fin t → D)
    (hpick : ∀ d i j, en d i ∧ ex d j ↔ d = pick i j)
    (a : Fin r) (z : Fin t → Fin r) (b : ℝ) :
    ∃ (F : Finset (UTrop (s + (r + t)))) (v : Program X (s + (r + t))),
      Valid read F v ∧ F.card ≤ A.card + 2 * Fintype.card D ∧
      v.length = Fintype.card D * (m + 2) ∧
      ∀ x i j, (↑b : Trop) ⊔ (run v x).val (src r t i) (dst s r j) =
        (↑b : Trop) ⊔ (run (W (pick i j)) x).val a (z j) := by
  obtain ⟨F, v, hv, _, hc, hl, _, he⟩ :=
    batch_list read A hA W hW hlen en ex pick hpick a z b (univ : Finset D).toList
  exact ⟨F, v, hv, by simpa using hc, by simpa using hl, by simpa using he⟩

end MonoidProduct.Tropical.LongProduct
