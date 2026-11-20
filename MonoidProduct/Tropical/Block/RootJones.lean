import MonoidProduct.Tropical.Block.RootWords
import MonoidProduct.Tropical.Block.RootInstances
import MonoidProduct.Tropical.Block.RootBlocks
import MonoidProduct.Jones.HookGeneration
import MonoidProduct.Jones.Aperiodic
import MonoidProduct.Jones.RankQuotientFinder

set_option linter.style.header false

/-!
# Jones monoids, Auinger's theorem and the general diagonal family

`square-root-products-and-optimization.tex` obtains the diagonal prerequisite for a general
finite aperiodic monoid (`jt:aperiodic`) from three inputs: the Jones product theorem
(`jt:jones`), Auinger's generation theorem (`jg:auinger`), and the division closure
(`jg:division-closure`, proved in `RootClosure.lean`).  This file proves every step of that
reduction except the two inputs, which appear as named propositions (both are proved later):

* `JonesSqrtBound`: for every strand count `n`, a square-root family on the hook–identity
  alphabet of `J_n` (`JonesHookRootFamily n A`).  This is the part of `jt:jones` proved in the
  manuscript by the event hierarchy, the sampler and the quotient ladder.
* `AuingerGeneration`: every finite aperiodic monoid divides a finite direct product of the
  library's concrete Jones monoids `Diagram (r i)`.  It is proved in
  `Jones/Auinger/Generation.lean` (`Jones.Auinger.auingerGeneration`).  `JonesSqrtBound` follows
  from the rank-loss input of the Jones rank ladder
  (`Jones.RankLadder.jonesSqrtBound_of_jonesRankLoss`, `Jones/RankLadder.lean`), and is proved
  as `BlockTriangular.jonesSqrtBound` in `Jones/LevelOne.lean`.

The arbitrary-letter step of `jt:jones` is proved: by `jt:jones-generators`
(`Diagram.exists_hookWord`) every diagram is a hook–identity word of one fixed length, so a
hook–identity family gives a diagonal family on `J_n` (`exists_diagonalRootFamily_jones_of_hook`;
conversely `hasRootFamily_jones_iff`).  For `n ≤ 2` the Jones monoid is trivial or commutative,
so it has a family unconditionally (`hasRootFamily_jones_of_le_two`).

The easy inclusion of `jg:auinger` is proved: every divisor of a finite direct product of Jones
monoids is aperiodic (`isAperiodicMonoid_of_divides_jones`), so `AuingerGeneration` is exactly
the statement that the Jones monoids generate the pseudovariety of finite aperiodic monoids
(`auingerGeneration_iff`).

`productSqrtBound_of_auinger_jones`: the two named inputs give the block theorem
`ProductSqrtBound cfg` for every configuration.  With Auinger's theorem it needs only
`JonesSqrtBound` (`productSqrtBound_of_jonesSqrtBound`, `Jones/Auinger/Generation.lean`); the
unconditional theorem is `BlockTriangular.productSqrtBound` (`Jones/LevelOne.lean`).
-/

namespace MonoidProduct.BlockTriangular

open MonoidProduct.Jones

/-- A square-root family with coefficient `A` on the hook–identity alphabet of `J_n`. -/
def JonesHookRootFamily (n : ℕ) (A : ℝ) : Prop := RootFamilyOn (Diagram.hookLetter n) A

/-- **The arbitrary-letter step of `jt:jones`**: a hook–identity family gives a diagonal family
on `J_n`, with coefficient `2 A √c` for the common hook-word length `c`. -/
theorem exists_diagonalRootFamily_jones_of_hook {n : ℕ} {A : ℝ}
    (h : JonesHookRootFamily n A) :
    ∃ c : ℕ, DiagonalRootFamily (Diagram n) (2 * A * Real.sqrt c) := by
  obtain ⟨c, hc⟩ := Diagram.exists_hookWord n
  choose w hw using hc
  exact ⟨c, DiagonalRootFamily.of_words (Diagram.hookLetter n) c w hw h⟩

/-- `J_n` has a diagonal family exactly when its hook–identity alphabet has one. -/
theorem hasRootFamily_jones_iff (n : ℕ) :
    HasRootFamily (Diagram n) ↔ ∃ A : ℝ, JonesHookRootFamily n A := by
  constructor
  · intro h
    obtain ⟨A, hA⟩ := hasRootFamily_iff.1 h
    exact ⟨A, hA.rootFamilyOn (Diagram.hookLetter n)⟩
  · rintro ⟨A, hA⟩
    obtain ⟨c, hc⟩ := exists_diagonalRootFamily_jones_of_hook hA
    exact hasRootFamily_iff.2 ⟨_, hc⟩

/-- **Small Jones monoids**: `J_0`, `J_1` are trivial and `J_2 = {1, h_0}` is commutative. -/
theorem hasRootFamily_jones_of_le_two {n : ℕ} (hn : n ≤ 2) : HasRootFamily (Diagram n) := by
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hone (d : Diagram n) : d = 1 := by
      by_contra hd
      have := d.rank_add_two_le_of_ne_one hd
      omega
    have : Subsingleton (Diagram n) := ⟨fun d e => (hone d).trans (hone e).symm⟩
    exact HasRootFamily.of_subsingleton _
  · obtain rfl : n = 2 := le_antisymm hn hn2
    have hcases (d : Diagram 2) : d = 1 ∨ d = Diagram.hook 2 0 le_rfl := by
      induction Diagram.mem_closure_hooks d using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain rfl : a = 0 := by omega
        exact Or.inr rfl
      | one => exact Or.inl rfl
      | mul x y _ _ hx hy =>
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    let _ : CommMonoid (Diagram 2) :=
      { (inferInstance : Monoid (Diagram 2)) with
        mul_comm := fun a b => by
          rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;> simp }
    have : IsAperiodicMonoid (Diagram 2) := Diagram.isAperiodicMonoid 2
    exact hasRootFamily_comm (Diagram 2)

/-- **The hook–identity Jones bound for every strand count**, the part of `jt:jones` proved by
the event hierarchy, the sampler and the quotient ladder.  A statement;
`Jones.RankLadder.jonesSqrtBound_of_jonesRankLoss` derives it from the rank-loss input of the
rank ladder, and `BlockTriangular.jonesSqrtBound` (`Jones/LevelOne.lean`) proves it. -/
def JonesSqrtBound : Prop := ∀ n : ℕ, ∃ A : ℝ, JonesHookRootFamily n A

/-- **Auinger's generation theorem** (`jg:auinger`), division form, for the library's concrete
Jones monoids.  Proved as `Jones.Auinger.auingerGeneration` in `Jones/Auinger/Generation.lean`. -/
def AuingerGeneration : Prop :=
  ∀ (M : Type) [Monoid M] [Finite M] [IsAperiodicMonoid M],
    ∃ (ι : Type) (_ : Finite ι) (r : ι → ℕ), Divides M (∀ i, Diagram (r i))

/-- **The easy inclusion of `jg:auinger`**: a divisor of a finite direct product of Jones
monoids is aperiodic. -/
theorem isAperiodicMonoid_of_divides_jones {M : Type} [Monoid M] {ι : Type} [Finite ι]
    (r : ι → ℕ) (h : Divides M (∀ i, Diagram (r i))) : IsAperiodicMonoid M := by
  obtain ⟨T, π, hπ⟩ := h
  exact IsAperiodicMonoid.of_surjective π hπ

/-- `AuingerGeneration` says exactly that the finite monoids dividing finite direct products
of Jones monoids are the finite aperiodic monoids. -/
theorem auingerGeneration_iff : AuingerGeneration ↔
    ∀ (M : Type) [Monoid M] [Finite M], (IsAperiodicMonoid M ↔
      ∃ (ι : Type) (_ : Finite ι) (r : ι → ℕ), Divides M (∀ i, Diagram (r i))) := by
  constructor
  · intro hA M _ _
    refine ⟨fun _ => hA M, ?_⟩
    rintro ⟨ι, _, r, hd⟩
    exact isAperiodicMonoid_of_divides_jones r hd
  · intro h M _ _ _
    exact (h M).1 inferInstance

/-- Auinger's theorem and diagonal families for all Jones monoids give one for every finite
aperiodic monoid. -/
theorem hasRootFamily_of_auinger (hA : AuingerGeneration)
    (hJ : ∀ n : ℕ, HasRootFamily (Diagram n)) (M : Type) [Monoid M] [Finite M]
    [IsAperiodicMonoid M] : HasRootFamily M := by
  obtain ⟨ι, _, r, hd⟩ := hA M
  exact HasRootFamily.of_divides_pi (fun i => hJ (r i)) hd

/-- **`jt:aperiodic`, upper bound, from its two inputs.** `AuingerGeneration` is proved
(`Jones.Auinger.auingerGeneration`), so `hasRootFamily_of_jonesSqrtBound` needs only
`JonesSqrtBound`. -/
theorem hasRootFamily_of_auinger_jones (hA : AuingerGeneration) (hJ : JonesSqrtBound)
    (M : Type) [Monoid M] [Finite M] [IsAperiodicMonoid M] : HasRootFamily M := by
  exact hasRootFamily_of_auinger hA (fun n => (hasRootFamily_jones_iff n).2 (hJ n)) M

/-- **The block theorem for every configuration, conditional on `jg:auinger` and the
hook–identity part of `jt:jones`.** -/
theorem productSqrtBound_of_auinger_jones (hA : AuingerGeneration) (hJ : JonesSqrtBound)
    (cfg : BlockConfig) : ProductSqrtBound cfg := by
  exact productSqrtBound_of_blocks fun r => hasRootFamily_of_auinger_jones hA hJ (cfg.D r)

end MonoidProduct.BlockTriangular
