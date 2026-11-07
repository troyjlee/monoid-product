import MonoidProduct.Dyck.M2.EligibleGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Signed physical events at arbitrary height

Level zero consists of the active physical singletons. A level `q+1` event
is the closed hull of two consecutive, equal-sign level `q` events. The
successor relation compares starts, not ends: equal-sign hulls may overlap.
No positions are compressed or deleted in this definition.
-/

namespace MonoidProduct.FixedHeight

/-- A signed closed interval in the original physical coordinates. -/
structure SignedEvent where
  start : ℕ
  finish : ℕ
  sign : Bool
  deriving DecidableEq

/-- The closed hull of two ordered events, carrying the first event's sign. -/
def SignedEvent.hull (e f : SignedEvent) : SignedEvent :=
  ⟨e.start, f.finish, e.sign⟩

/-- Two members of a family are consecutive in physical start order. -/
def ConsecutiveIn (R : SignedEvent → Prop) (e f : SignedEvent) : Prop :=
  R e ∧ R f ∧ e.start < f.start ∧
    ∀ g, R g → e.start < g.start → g.start < f.start → False

/-- Physical event hierarchy. Identity letters never generate level-zero events. -/
def IsEvent (x : ℕ → M2.LazyLetter) : ℕ → SignedEvent → Prop
  | 0, e => e.finish = e.start ∧ x e.start = some e.sign
  | q + 1, e => ∃ a b, ConsecutiveIn (IsEvent x q) a b ∧
      a.sign = b.sign ∧ e = a.hull b

/-- The physical successor relation at level `q`. In particular its lower
search cutoff is `e.start + 1`, even when `e` overlaps its successor. -/
abbrev ConsecutiveEvent (x : ℕ → M2.LazyLetter) (q : ℕ)
    (e f : SignedEvent) : Prop := ConsecutiveIn (IsEvent x q) e f

/-- A level-zero event is precisely one active physical letter. -/
@[simp] theorem isEvent_zero {x : ℕ → M2.LazyLetter} {e : SignedEvent} :
    IsEvent x 0 e ↔ e.finish = e.start ∧ x e.start = some e.sign := Iff.rfl

/-- Successor events are exactly equal-sign consecutive predecessor hulls. -/
@[simp] theorem isEvent_succ {x : ℕ → M2.LazyLetter} {q : ℕ} {e : SignedEvent} :
    IsEvent x (q + 1) e ↔ ∃ a b, ConsecutiveEvent x q a b ∧
      a.sign = b.sign ∧ e = a.hull b := Iff.rfl

/-- No member of a family lies strictly between consecutive members. -/
theorem ConsecutiveIn.no_between {R : SignedEvent → Prop} {e f g : SignedEvent}
    (h : ConsecutiveIn R e f) (hg : R g) (heg : e.start < g.start) :
    f.start ≤ g.start := by
  by_contra hn
  exact h.2.2.2 g hg heg (by omega)

/-- At every level, starts uniquely identify events, endpoints increase
strictly, and opposite-sign events have disjoint closed hulls. -/
theorem event_order (x : ℕ → M2.LazyLetter) (q : ℕ) :
    (∀ e, IsEvent x q e → e.start ≤ e.finish) ∧
    (∀ e f, IsEvent x q e → IsEvent x q f → e.start = f.start → e = f) ∧
    (∀ e f, IsEvent x q e → IsEvent x q f → e.start < f.start →
      e.finish < f.finish) ∧
    (∀ e f, IsEvent x q e → IsEvent x q f → e.start < f.start →
      e.sign ≠ f.sign → e.finish < f.start) := by
  induction q with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e he
        exact le_of_eq he.1.symm
      · intro e f he hf hs
        have hb : e.sign = f.sign := Option.some.inj (he.2.symm.trans (hs ▸ hf.2))
        cases e
        cases f
        simp_all
      · intro e f he hf hs
        simpa only [he.1, hf.1] using hs
      · intro e f he hf hs hb
        simpa only [he.1] using hs
  | succ q ih =>
      obtain ⟨hvalid, huniq, hmono, hopposite⟩ := ih
      have hnext : ∀ {a b c d}, ConsecutiveEvent x q a b →
          ConsecutiveEvent x q c d → a.start = c.start → b = d := by
        intro a b c d hab hcd hac
        have heq := huniq a c hab.1 hcd.1 hac
        subst c
        apply huniq b d hab.2.1 hcd.2.1
        apply Nat.le_antisymm
        · exact hab.no_between hcd.2.1 hcd.2.2.1
        · exact hcd.no_between hab.2.1 hab.2.2.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro e ⟨a, b, hab, hs, rfl⟩
        exact le_trans (Nat.le_of_lt hab.2.2.1) (hvalid b hab.2.1)
      · rintro e f ⟨a, b, hab, hs, rfl⟩ ⟨c, d, hcd, ht, rfl⟩ heq
        have hac : a = c := huniq a c hab.1 hcd.1 heq
        have hbd : b = d := hnext hab hcd heq
        simp [hac, hbd]
      · rintro e f ⟨a, b, hab, hs, rfl⟩ ⟨c, d, hcd, ht, rfl⟩ hac
        have hbc : b.start ≤ c.start := hab.no_between hcd.1 hac
        exact hmono b d hab.2.1 hcd.2.1 (lt_of_le_of_lt hbc hcd.2.2.1)
      · rintro e f ⟨a, b, hab, hs, rfl⟩ ⟨c, d, hcd, ht, rfl⟩ hac hsign
        change a.sign ≠ c.sign at hsign
        have hbc : b.start ≤ c.start := hab.no_between hcd.1 hac
        have hbc' : b.start < c.start := by
          apply lt_of_le_of_ne hbc
          intro heq
          have hbeq := huniq b c hab.2.1 hcd.1 heq
          exact hsign (hs.trans (congrArg SignedEvent.sign hbeq))
        exact hopposite b c hab.2.1 hcd.1 hbc' (by simpa only [← hs] using hsign)

/-- Every event has a nonempty closed hull. -/
theorem event_start_le_finish {x : ℕ → M2.LazyLetter} {q : ℕ} {e : SignedEvent}
    (h : IsEvent x q e) : e.start ≤ e.finish := (event_order x q).1 e h

/-- At a fixed level, the physical start determines the entire event. -/
theorem event_start_injective {x : ℕ → M2.LazyLetter} {q : ℕ} {e f : SignedEvent}
    (he : IsEvent x q e) (hf : IsEvent x q f) (h : e.start = f.start) : e = f :=
  (event_order x q).2.1 e f he hf h

/-- Event finishes strictly increase with their starts, at every level. -/
theorem event_finish_strictMono {x : ℕ → M2.LazyLetter} {q : ℕ} {e f : SignedEvent}
    (he : IsEvent x q e) (hf : IsEvent x q f) (h : e.start < f.start) :
    e.finish < f.finish := (event_order x q).2.2.1 e f he hf h

/-- Opposite-sign events in start order have disjoint closed hulls. This
holds without needing the stronger consecutive-event assumption. -/
theorem opposite_event_disjoint {x : ℕ → M2.LazyLetter} {q : ℕ} {e f : SignedEvent}
    (he : IsEvent x q e) (hf : IsEvent x q f) (h : e.start < f.start)
    (hs : e.sign ≠ f.sign) : e.finish < f.start :=
  (event_order x q).2.2.2 e f he hf h hs

/-- The finish, like the start, uniquely identifies a same-level event. -/
theorem event_finish_injective {x : ℕ → M2.LazyLetter} {q : ℕ} {e f : SignedEvent}
    (he : IsEvent x q e) (hf : IsEvent x q f) (h : e.finish = f.finish) : e = f := by
  apply event_start_injective he hf
  rcases lt_trichotomy e.start f.start with hs | hs | hs
  · have := event_finish_strictMono he hf hs
    omega
  · exact hs
  · have := event_finish_strictMono hf he hs
    omega

/-- The successor's search window begins immediately after the first start. -/
theorem consecutive_event_start_cutoff {x : ℕ → M2.LazyLetter} {q : ℕ}
    {e f : SignedEvent} (h : ConsecutiveEvent x q e f) : e.start + 1 ≤ f.start := by
  have := h.2.2.1
  omega

end MonoidProduct.FixedHeight
