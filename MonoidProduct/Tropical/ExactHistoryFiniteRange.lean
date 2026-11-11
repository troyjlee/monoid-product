import MonoidProduct.Tropical.ExactHistorySupport

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Finite labels for actual rich payloads

Finite inputs and public seeds suffice for exact-history labels. The ambient
payload may contain real matrices and need not be finite. Primary and auxiliary
ranges are separate, so decoding a primary branch never inspects the auxiliary
label. These are kernel-preserving recodings, not output masks: their load and
original-coordinate support are unchanged (`constant.tex`, `lem:transcript`).
-/

namespace MonoidProduct.Tropical.ExactHistory.FiniteRange

variable {U V : Type} [Fintype U]

/-- The actual finite image of a payload map, retaining the payload itself. -/
abbrev Label (f : U → V) := Set.range f

/-- A finite source makes the actual image finite even for infinite payloads. -/
noncomputable instance labelFintype (f : U → V) : Fintype (Label f) :=
  Fintype.ofFinite _

/-- Encode an actual output by membership in its image, without changing it. -/
def encode (f : U → V) (u : U) : Label f := ⟨f u, u, rfl⟩

/-- Decoding an image label recovers the exact actual payload. -/
@[simp] theorem encode_val (f : U → V) (u : U) : (encode f u).val = f u := rfl

/-- Image labels have exactly the original equality kernel, including across seeds. -/
@[simp] theorem encode_eq_iff (f : U → V) (u v : U) :
    encode f u = encode f v ↔ f u = f v := Subtype.ext_iff

/-- The recoded fiber and actual payload fiber are the same promised inputs. -/
def fiberEquiv (f : U → V) (a : Label f) :
    {u : U // encode f u = a} ≃ {u : U // f u = a.val} where
  toFun u := ⟨u.val, congrArg Subtype.val u.property⟩
  invFun u := ⟨u.val, Subtype.ext u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transport between label and payload fibers leaves physical input unchanged. -/
@[simp] theorem fiberEquiv_val (f : U → V) (a : Label f)
    (u : {u : U // encode f u = a}) : (fiberEquiv f a u).val = u.val := rfl

section Profiles
variable {I S Y : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
  [Fintype Y] [DecidableEq Y] [DecidableEq V]
  {read : Y → I → S} {s : Y → Set I} {c : Y → ℝ}

/-- On any promise/comap, finite-image recoding preserves the profile in both
 directions. No final mask or multiplicative load is introduced. -/
theorem profile_iff (f : U → V) (e : Y → U) :
    HasProfile read (fun y => encode f (e y)) c ↔
      HasProfile read (fun y => f (e y)) c := by
  constructor
  · intro h; exact h.ofKer fun x y => encode_eq_iff f (e x) (e y)
  · intro h; exact h.ofKer fun x y => (encode_eq_iff f (e x) (e y)).symm

/-- On every restricted promise, the actual support and load are preserved
 exactly in either direction by finite-image recoding. -/
theorem supportedProfile_iff (f : U → V) (e : Y → U) :
    HasSupportedProfile read (fun y => encode f (e y)) s c ↔
      HasSupportedProfile read (fun y => f (e y)) s c := by
  constructor
  · intro h; exact h.ofKer fun x y => encode_eq_iff f (e x) (e y)
  · intro h; exact h.ofKer fun x y => (encode_eq_iff f (e x) (e y)).symm
end Profiles

section Payloads
variable {R T X P A B : Type} [Fintype R] [Fintype T] [Fintype X]

/-- Primary labels range over all public seeds and inputs, not auxiliary data. -/
abbrev PrimaryLabel (primary : R → X → P) := Label (fun z : R × X => primary z.1 z.2)

/-- Auxiliary labels have their own range over seeds, stages, and inputs. -/
abbrev AuxiliaryLabel (auxiliary : R → T → X → A) :=
  Label (fun z : R × T × X => auxiliary z.1 z.2.1 z.2.2)

/-- Canonical exact primary payload label at a public seed and input. -/
def primaryLabel (primary : R → X → P) (r : R) (x : X) : PrimaryLabel primary :=
  encode _ (r, x)

/-- Canonical auxiliary label, separate from the primary branch label. -/
def auxiliaryLabel (auxiliary : R → T → X → A) (r : R) (t : T) (x : X) :
    AuxiliaryLabel auxiliary := encode _ (r, t, x)

/-- Branch selection decodes only the primary payload; the auxiliary component
 is retained as history but is never passed to the child selector. -/
def childBranch (primary : R → X → P) (auxiliary : R → T → X → A)
    (child : P → B) (labels : PrimaryLabel primary × AuxiliaryLabel auxiliary) : B :=
  child labels.1.val

/-- Changing an auxiliary answer cannot change the child branch. -/
theorem childBranch_auxiliary_independent (primary : R → X → P)
    (auxiliary : R → T → X → A) (child : P → B) (p : PrimaryLabel primary)
    (a b : AuxiliaryLabel auxiliary) :
    childBranch primary auxiliary child (p, a) =
      childBranch primary auxiliary child (p, b) := rfl

/-- The two independently finite labels retain the exact joint payload kernel. -/
theorem joint_eq_iff (primary : R → X → P) (auxiliary : R → T → X → A)
    (r q : R) (t u : T) (x y : X) :
    (primaryLabel primary r x, auxiliaryLabel auxiliary r t x) =
        (primaryLabel primary q y, auxiliaryLabel auxiliary q u y) ↔
      (primary r x, auxiliary r t x) = (primary q y, auxiliary q u y) := by
  simp only [Prod.mk.injEq, primaryLabel, auxiliaryLabel, encode_eq_iff]

/-- At any fixed seed, recoded primary fibers identify exactly the actual
 primary-payload promise, with the identical physical input. -/
def primaryFiberEquiv (primary : R → X → P) (r : R) (p : PrimaryLabel primary) :
    {x : X // primaryLabel primary r x = p} ≃ {x : X // primary r x = p.val} where
  toFun x := ⟨x.val, congrArg Subtype.val x.property⟩
  invFun x := ⟨x.val, Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reading after the primary-fiber equivalence uses the original coordinates. -/
theorem primaryFiberEquiv_read {I S : Type} (primary : R → X → P)
    (r : R) (p : PrimaryLabel primary) (read : X → I → S)
    (x : {x : X // primaryLabel primary r x = p}) :
    read (primaryFiberEquiv primary r p x).val = read x.val := rfl

end Payloads
end MonoidProduct.Tropical.ExactHistory.FiniteRange
