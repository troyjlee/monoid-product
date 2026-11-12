import MonoidProduct.Tropical.HiddenAtoms.Interface
import MonoidProduct.Tropical.HiddenAtoms.NeighborOr.Defs

set_option linter.style.header false

/-!
# Reflection of a hidden partition

The mirror image of a hidden partition under the public reflection `p ↦ N - p` of
the host, `N = lo + hi`.  The host `[lo, hi)` is unchanged; an atom `[s, t)` of `A`
becomes the atom `[N - t, N - s)` of `A.reflect`, with the same payload.  The
reflected partition reads the original physical input: it is a relabelling of
public ticks, not a new source.

* `mem_reflect_bd`: the reflected boundaries are the images `N - b`.
* `reflect_start`, `reflect_stop`, `reflect_locate`, `reflect_mass`: at a host tick
  `p`, the reflected atom is the mirror image of the atom of the host tick
  `q = N - 1 - p`, with the same payload and mass.
* `reflect_mem_starts`, `reflect_locate_of_mem_starts`: the atom starting at `t`
  becomes the reflected atom starting at `N - stop x t`; conversely every reflected
  left end `s` comes from `t = start x (N - 1 - s)` (`start_mem_starts_of_reflect`,
  `eq_of_mem_reflect_starts`).  The correspondence is injective
  (`reflect_injOn`) and onto (`reflect_starts`).
* `HasLocator.reflect`: the locator is kept, with the same coefficient; the
  reflected answer is an injective recoding of the original answer at `q`.
* `reflect_subStarts`, `reflect_valid`: a whole-atom subhost `[p, q)` becomes the
  whole-atom subhost `[N - q, N - p)`, atom by atom.
-/

namespace MonoidProduct.HiddenAtoms.Partition

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory Finset

variable {X P : Type} (A : Partition X P)

/-- **The mirror image of a hidden partition** under `p ↦ N - p`, `N = lo + hi`.
The atom `[s, t)` becomes `[N - t, N - s)`; the payload of a reflected atom
starting at `s` is the payload of the original atom containing the tick
`N - 1 - s`. -/
def reflect : Partition X P where
  lo := A.lo
  hi := A.hi
  lo_le_hi := A.lo_le_hi
  bd x := (A.bd x).image fun p => A.lo + A.hi - p
  lo_mem x := mem_image.2 ⟨A.hi, A.hi_mem x, by omega⟩
  hi_mem x := mem_image.2 ⟨A.lo, A.lo_mem x, by omega⟩
  bd_subset x t ht := by
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ht
    have h := mem_Icc.1 (A.bd_subset x hb)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  pay x s := A.pay x (A.start x (A.lo + A.hi - 1 - s))

@[simp] theorem reflect_lo : A.reflect.lo = A.lo := rfl

@[simp] theorem reflect_hi : A.reflect.hi = A.hi := rfl

theorem reflect_pay (x : X) (s : ℕ) :
    A.reflect.pay x s = A.pay x (A.start x (A.lo + A.hi - 1 - s)) := rfl

variable {A} {x : X} {p q : ℕ}

/-- The reflected boundaries are the mirror images of the boundaries. -/
theorem mem_reflect_bd {t : ℕ} :
    t ∈ A.reflect.bd x ↔ t ≤ A.lo + A.hi ∧ A.lo + A.hi - t ∈ A.bd x := by
  constructor
  · intro ht
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ht
    have := le_hi_of_mem hb
    refine ⟨by omega, ?_⟩
    rwa [show A.lo + A.hi - (A.lo + A.hi - b) = b by omega]
  · rintro ⟨h1, h2⟩
    exact mem_image.2 ⟨_, h2, by omega⟩

/-- The mirror image of a boundary is a reflected boundary. -/
theorem sub_mem_reflect_bd {b : ℕ} (hb : b ∈ A.bd x) : A.lo + A.hi - b ∈ A.reflect.bd x :=
  mem_image_of_mem _ hb

/-- **The left end of a reflected atom** is the mirror image of the right end of
the atom of `q = N - 1 - p`. -/
theorem reflect_start (hp : A.lo ≤ p) (hp' : p < A.hi) :
    A.reflect.start x p = A.lo + A.hi - A.stop x (A.lo + A.hi - 1 - p) := by
  have hq : A.lo + A.hi - 1 - p < A.hi := by omega
  obtain ⟨hmem, hlt⟩ := stop_mem (x := x) hq
  have hle : A.stop x (A.lo + A.hi - 1 - p) ≤ A.hi := stop_le_hi
  refine start_eq_of (sub_mem_reflect_bd hmem) (by omega) fun b hb hbp => ?_
  obtain ⟨hbN, hb'⟩ := mem_reflect_bd.1 hb
  have := stop_le hb' (show A.lo + A.hi - 1 - p < A.lo + A.hi - b by omega)
  omega

/-- **The right end of a reflected atom** is the mirror image of the left end of
the atom of `q = N - 1 - p`. -/
theorem reflect_stop (hp : A.lo ≤ p) (hp' : p < A.hi) :
    A.reflect.stop x p = A.lo + A.hi - A.start x (A.lo + A.hi - 1 - p) := by
  have hq : A.lo ≤ A.lo + A.hi - 1 - p := by omega
  have hle : A.start x (A.lo + A.hi - 1 - p) ≤ A.lo + A.hi - 1 - p := start_le_self
  refine stop_eq_of (sub_mem_reflect_bd (start_mem hq)) (by omega) fun b hb hpb => ?_
  obtain ⟨hbN, hb'⟩ := mem_reflect_bd.1 hb
  have := le_start hb' (show A.lo + A.hi - b ≤ A.lo + A.hi - 1 - p by omega)
  omega

/-- **The reflected atom of a host tick `p`** is the mirror image of the atom of
`q = N - 1 - p`, with the same payload. -/
theorem reflect_locate (hp : A.lo ≤ p) (hp' : p < A.hi) :
    A.reflect.locate x p =
      (A.lo + A.hi - A.stop x (A.lo + A.hi - 1 - p), A.lo + A.hi - A.start x (A.lo + A.hi - 1 - p),
        A.pay x (A.start x (A.lo + A.hi - 1 - p))) := by
  have hq : A.lo ≤ A.lo + A.hi - 1 - p := by omega
  have hq' : A.lo + A.hi - 1 - p < A.hi := by omega
  have hlt := lt_stop (x := x) hq'
  have hle : A.stop x (A.lo + A.hi - 1 - p) ≤ A.hi := stop_le_hi
  have hs : A.start x (A.lo + A.hi - 1 - p) ≤ A.lo + A.hi - 1 - p := start_le_self
  have hst : A.start x (A.stop x (A.lo + A.hi - 1 - p) - 1) =
      A.start x (A.lo + A.hi - 1 - p) := start_eq_start hq (by omega) (by omega)
  rw [locate, reflect_start hp hp', reflect_stop hp hp', reflect_pay,
    show A.lo + A.hi - 1 - (A.lo + A.hi - A.stop x (A.lo + A.hi - 1 - p)) =
      A.stop x (A.lo + A.hi - 1 - p) - 1 by omega, hst]

/-- Reflection preserves the mass of the atom. -/
theorem reflect_mass (hp : A.lo ≤ p) (hp' : p < A.hi) :
    A.reflect.mass x p = A.mass x (A.lo + A.hi - 1 - p) := by
  have hq' : A.lo + A.hi - 1 - p < A.hi := by omega
  have h1 := start_lt_stop (x := x) hq'
  have h2 : A.stop x (A.lo + A.hi - 1 - p) ≤ A.hi := stop_le_hi
  rw [mass, mass, reflect_start hp hp', reflect_stop hp hp']
  omega

/-! ## The atom correspondence -/

/-- The last tick of an atom belongs to it. -/
theorem start_stop_sub_one {t : ℕ} (ht : t ∈ A.starts x) : A.start x (A.stop x t - 1) = t := by
  obtain ⟨htb, hth⟩ := mem_starts.1 ht
  have hlt := lt_stop (x := x) hth
  rw [start_eq_start (p := t) (lo_le_of_mem htb) (by rw [start_of_mem htb]; omega) (by omega),
    start_of_mem htb]

/-- The last tick of an atom belongs to it. -/
theorem stop_stop_sub_one {t : ℕ} (ht : t ∈ A.starts x) :
    A.stop x (A.stop x t - 1) = A.stop x t := by
  obtain ⟨htb, hth⟩ := mem_starts.1 ht
  have hlt := lt_stop (x := x) hth
  exact stop_eq_stop hth (by rw [start_of_mem htb]; omega) (by omega)

/-- The atom starting at `t` becomes a reflected atom starting at `N - stop x t`. -/
theorem reflect_mem_starts {t : ℕ} (ht : t ∈ A.starts x) :
    A.lo + A.hi - A.stop x t ∈ A.reflect.starts x := by
  obtain ⟨htb, hth⟩ := mem_starts.1 ht
  have hlt := lt_stop (x := x) hth
  have hlo := lo_le_of_mem htb
  refine mem_starts.2 ⟨sub_mem_reflect_bd (stop_mem hth).1, ?_⟩
  change _ < A.hi
  omega

/-- **The atom `[t, stop)` becomes the reflected atom `[N - stop, N - t)`**, with the
same payload. -/
theorem reflect_locate_of_mem_starts {t : ℕ} (ht : t ∈ A.starts x) :
    A.reflect.locate x (A.lo + A.hi - A.stop x t) =
      (A.lo + A.hi - A.stop x t, A.lo + A.hi - t, A.pay x t) := by
  obtain ⟨htb, hth⟩ := mem_starts.1 ht
  have hlt := lt_stop (x := x) hth
  have hlo := lo_le_of_mem htb
  have hle : A.stop x t ≤ A.hi := stop_le_hi
  rw [reflect_locate (by omega) (by omega),
    show A.lo + A.hi - 1 - (A.lo + A.hi - A.stop x t) = A.stop x t - 1 by omega,
    start_stop_sub_one ht, stop_stop_sub_one ht]

/-- The reflected atom starting at `N - stop x t` has the mass of the atom at `t`. -/
theorem reflect_mass_of_mem_starts {t : ℕ} (ht : t ∈ A.starts x) :
    A.reflect.mass x (A.lo + A.hi - A.stop x t) = A.mass x t := by
  have h := reflect_locate_of_mem_starts ht
  simp only [locate, Prod.mk.injEq] at h
  obtain ⟨htb, hth⟩ := mem_starts.1 ht
  have hlt := lt_stop (x := x) hth
  have hle : A.stop x t ≤ A.hi := stop_le_hi
  rw [mass, h.1, h.2.1, mass_of_mem htb]
  omega

/-- A reflected left end `s` comes from the atom of the tick `N - 1 - s`. -/
theorem start_mem_starts_of_reflect {s : ℕ} (hs : s ∈ A.reflect.starts x) :
    A.start x (A.lo + A.hi - 1 - s) ∈ A.starts x := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  change s < A.hi at hsh
  have hlo : A.lo ≤ s := lo_le_of_mem (A := A.reflect) hsb
  have hq : A.lo ≤ A.lo + A.hi - 1 - s := by omega
  have hle : A.start x (A.lo + A.hi - 1 - s) ≤ A.lo + A.hi - 1 - s := start_le_self
  exact mem_starts.2 ⟨start_mem hq, by omega⟩

/-- **Every reflected left end** is `N - stop x t` for the left end
`t = start x (N - 1 - s)`. -/
theorem eq_of_mem_reflect_starts {s : ℕ} (hs : s ∈ A.reflect.starts x) :
    s = A.lo + A.hi - A.stop x (A.start x (A.lo + A.hi - 1 - s)) := by
  obtain ⟨hsb, hsh⟩ := mem_starts.1 hs
  change s < A.hi at hsh
  have hlo : A.lo ≤ s := lo_le_of_mem (A := A.reflect) hsb
  obtain ⟨hsN, hmem⟩ := mem_reflect_bd.1 hsb
  have hq' : A.lo + A.hi - 1 - s < A.hi := by omega
  have h1 := stop_le hmem (show A.lo + A.hi - 1 - s < A.lo + A.hi - s by omega)
  have h2 := lt_stop (x := x) hq'
  rw [stop_start hq']
  omega

/-- The reflected left ends are the images of the left ends. -/
theorem reflect_starts :
    A.reflect.starts x = (A.starts x).image fun t => A.lo + A.hi - A.stop x t := by
  ext s
  rw [mem_image]
  constructor
  · intro hs
    exact ⟨_, start_mem_starts_of_reflect hs, (eq_of_mem_reflect_starts hs).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact reflect_mem_starts ht

/-- Distinct atoms have distinct reflected left ends. -/
theorem reflect_injOn : Set.InjOn (fun t => A.lo + A.hi - A.stop x t) (A.starts x) := by
  intro t ht t' ht' h
  have h1 : A.stop x t ≤ A.hi := stop_le_hi
  have h2 : A.stop x t' ≤ A.hi := stop_le_hi
  have h3 : A.stop x t = A.stop x t' := by
    simp only at h
    omega
  rw [← start_stop_sub_one (mem_coe.1 ht), ← start_stop_sub_one (mem_coe.1 ht'), h3]

/-! ## Whole-atom subhosts -/

/-- **A whole-atom subhost `[p, q)` reflects atom by atom** to `[N - q, N - p)`. -/
theorem reflect_subStarts (h : NeighborOr.valid A (p, q) x) :
    NeighborOr.subStarts A.reflect x (A.lo + A.hi - q, A.lo + A.hi - p) =
      (NeighborOr.subStarts A x (p, q)).image fun t => A.lo + A.hi - A.stop x t := by
  obtain ⟨-, hp, hq⟩ : p ≤ q ∧ p ∈ A.bd x ∧ q ∈ A.bd x := h
  have hqh := le_hi_of_mem hq
  ext s
  simp only [NeighborOr.subStarts, mem_filter, mem_image]
  constructor
  · rintro ⟨hs, h1, h2⟩
    have hle : A.start x (A.lo + A.hi - 1 - s) ≤ A.lo + A.hi - 1 - s := start_le_self
    exact ⟨_, ⟨start_mem_starts_of_reflect hs, le_start hp (by omega), by omega⟩,
      (eq_of_mem_reflect_starts hs).symm⟩
  · rintro ⟨t, ⟨ht, h1, h2⟩, rfl⟩
    have h3 := stop_le hq h2
    have h4 := lt_stop (x := x) (mem_starts.1 ht).2
    have h5 : A.stop x t ≤ A.hi := stop_le_hi
    exact ⟨reflect_mem_starts ht, by omega, by omega⟩

/-- **Whole-atom subhosts correspond**: `[N - q, N - p)` is a whole-atom subhost of
the reflection exactly when `[p, q)` is one of the host. -/
theorem reflect_valid (hp : p ≤ A.lo + A.hi) (hq : q ≤ A.lo + A.hi) :
    NeighborOr.valid A.reflect (A.lo + A.hi - q, A.lo + A.hi - p) x ↔
      NeighborOr.valid A (p, q) x := by
  simp only [NeighborOr.valid, mem_reflect_bd]
  rw [show A.lo + A.hi - (A.lo + A.hi - q) = q by omega,
    show A.lo + A.hi - (A.lo + A.hi - p) = p by omega]
  constructor
  · rintro ⟨h1, ⟨-, h2⟩, -, h3⟩
    exact ⟨by omega, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, ⟨by omega, h3⟩, by omega, h2⟩

/-- A whole-atom subhost of the host reflects to one of the reflection. -/
theorem valid_reflect (h : NeighborOr.valid A (p, q) x) :
    NeighborOr.valid A.reflect (A.lo + A.hi - q, A.lo + A.hi - p) x := by
  have hp := le_hi_of_mem h.2.1
  have hq := le_hi_of_mem h.2.2
  exact (reflect_valid (by omega) (by omega)).2 h

/-! ## The locator -/

variable {I S : Type} [Fintype I] [DecidableEq S] [Fintype X] [DecidableEq P]

/-- **Reflection keeps the locator**, with the same coefficient: the reflected
answer at `p` is an injective recoding of the answer at `q = N - 1 - p`, and the
masses agree. -/
theorem HasLocator.reflect {read : X → I → S} {c : ℝ} (h : A.HasLocator read c) :
    A.reflect.HasLocator read c := by
  classical
  intro p hp hp'
  change A.lo ≤ p at hp
  change p < A.hi at hp'
  have hq : A.lo ≤ A.lo + A.hi - 1 - p := by omega
  have hq' : A.lo + A.hi - 1 - p < A.hi := by omega
  simp only [reflect_mass hp hp']
  refine (h _ hq hq').ofKer fun x y => ?_
  rw [reflect_locate hp hp', reflect_locate hp hp']
  have hx1 : A.start x (A.lo + A.hi - 1 - p) ≤ A.lo + A.hi - 1 - p := start_le_self
  have hy1 : A.start y (A.lo + A.hi - 1 - p) ≤ A.lo + A.hi - 1 - p := start_le_self
  have hx2 : A.stop x (A.lo + A.hi - 1 - p) ≤ A.hi := stop_le_hi
  have hy2 : A.stop y (A.lo + A.hi - 1 - p) ≤ A.hi := stop_le_hi
  simp only [locate, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, h3⟩

end MonoidProduct.HiddenAtoms.Partition
