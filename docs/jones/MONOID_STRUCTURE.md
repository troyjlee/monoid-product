# The concrete Jones monoid structure

Associativity of `Diagram.stack` is now proved. Importing
`MonoidProduct.Jones.StackAssociativity` installs `Monoid (Diagram n)`:

- multiplication is the concrete planar stacking construction;
- the unit is the vertical identity pairing;
- all monoid laws follow from proved connectivity statements;
- finiteness already follows from the concrete boundary partner map in
  `Diagram.lean`.

No abstract associativity or closure hypothesis is used. No new axioms or
placeholders are introduced.

## Internal-vertex elimination

`ConnectivityElimination.lean` proves `boundary_connectivity_iff`. If `R` is
an equivalence relation on the full vertex space, and further edges only
touch an embedded boundary, replacing `R` by its boundary restriction before
adding those edges preserves the final boundary connectivity exactly.

The proof expands an arbitrary full path into an initial `R` connection,
a path among boundary vertices, and a final `R` connection. Conversely, every
reduced boundary path lifts directly to the full graph. This theorem has no
finiteness or injectivity requirement and uses no axioms.

## One four-row graph for both bracketings

`StackAssociativity.lean` defines the full graph of three diagrams with four
rows. Its edges are precisely the actual strings from the three inputs.

- Eliminating the first internal row replaces the first two diagrams by
  their exact product connectivity. This yields `(d * e) * f`.
- Eliminating the second internal row instead replaces the last two diagrams
  by their exact product connectivity. This yields `d * (e * f)`.
- Explicit subgraph embeddings and path maps prove both equivalences with
  the common full graph. Closed internal components are allowed throughout.
- `Diagram.eq_of_connected_iff` then gives `Diagram.stack_assoc` as an
  equality of concrete diagrams.

The `Monoid` instance uses this theorem together with the previously proved
left and right identity laws. `mul_eq_stack` and `one_eq_identity` expose the
instance's concrete operations.

## Regression checks

`StackAssociativityChecks.lean` checks:

1. The typeclass multiplication obeys associativity at arbitrary width.
2. Both typeclass unit laws use the actual vertical identity.
3. The empty word product is the vertical identity, including width zero.
4. Concatenated word products compose by `Diagram.stack`.
5. The width-two two-cup diagram is idempotent under actual multiplication,
   using the previously proved closed-loop-erasure regression.
6. Every positive power of that diagram equals the same diagram.

These are checks of the concrete instance, not of an assumed monoid supplied
by the user.

## Remaining paper obligations

The monoid structure alone does not prove the later rank and cup theorems.
Subsequent modules now prove rank inequalities, parity, combined outer cup
insertion/contraction, and both local derivative branches. General inflation
multiplication, arbitrary-word factorization, hook generation, aperiodicity,
and the event-hierarchy connection remain open. No Jones quantum query bound
is claimed by this milestone. See `FORMALIZATION_STATUS.md` for current scope.

## Verification

Verified on 2026-11-08 with the pinned Lean 4.35.0-rc2:

- `lake build MonoidProduct.Jones.ConnectivityElimination
  MonoidProduct.Jones.StackAssociativity
  MonoidProduct.Jones.StackAssociativityChecks` passes (3,102 jobs), without
  new warnings.
- Six permanent axiom guards pass. Internal-vertex elimination uses no
  axioms; the remaining guards permit only `propext`, `Classical.choice`,
  and `Quot.sound`.
- No placeholders or new axiom declarations occur in these modules.

Root export and aggregate-check integration are complete; current full-build
and export verification are recorded in `FORMALIZATION_STATUS.md`.
