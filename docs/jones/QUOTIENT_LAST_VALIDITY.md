# Last minimal intervals, product labels, and total verification

This continues the formalization of `jones.tex`, Lemma `lem:quotientfinder`.
It closes the last-interval and local labeled-hull gaps listed in the earlier
`QUOTIENT_FINDER.md` note, at the finite retained-history preparation level.

## Modules and proved results

### `QuotientLastFinder.lean`

`Last` specifies the last zero suffix of the host, followed by its first zero
prefix. `exists_last`, the exact prefix/suffix threshold theorems,
`Last.minimal`, `Last.unique`, and `Last.finish_ge` prove existence, uniqueness,
and agreement of the two endpoint orders. Overlapping minimal intervals are
allowed, and no commutativity or reversed-word oracle is assumed.

`findLast` runs the existing physical cached search backward, then forward.
It returns the exact finite canonical label, including NONE, with probability
at least `1 - 5*(1/8)^(depth+3)` on every input. Its expected preparation cost is
at most `33*C*(depth+16)*sqrt(span)`, and `findLast_gram_data` provides the exact
physical PSD query/output kernels with load at most twice that bound.

### `QuotientValidity.lean`

`checkMinimal` computes the full interval product and the two endpoint-deleted
products using the lower quotient oracle. It returns the true minimality
Boolean on every input, including false candidates, with error at most
`3*(1/8)^(depth+1)` and expected cost at most
`3*C*(depth+1)*sqrt(candidate span)`. Empty or reversed candidates are rejected
without querying. The implementation does not assume the candidate is an event.

### `QuotientProductRecovery.lean`

`NonzeroLift` is the explicit algebraic interface for an original monoid and
its quotient: nonzero projected products lift back to their original value.
The total lift is defined even on zero so every erroneous branch is legal.

`readLetter` is an exact one-query read of the original physical endpoint,
constructed from `readAllAlg` and coordinate pullback. `recoverProduct` queries
the right-deleted quotient product, lifts it, and multiplies it by this final
letter in physical order. `recoverProduct_correct` requires only that this
right deletion be nonzero; a genuine minimal interval satisfies that premise.
Its error is at most `(1/8)^(depth+1)`.

`checkProductLabel` first verifies minimality, then recovers and compares the
original-monoid value. `checkProductLabel_correct` has no validity premise on
the word or proposed hull/value label. Its error is at most
`4*(1/8)^(depth+1)`, hence at most `1/16` at depth one. Its all-input expected
cost is at most `4*C*(depth+1)*sqrt(span)+1`.
`checkProductLabel_cost_root` absorbs the final read into the literal span:
`(4*C*(depth+1)+1)*sqrt(span)`, including zero-span malformed labels, whose
actual cost is zero.

### `ReesQuotientBridge.lean`

The repository's existing generic proper `ReesQuot` supplies a standard
`MonoidWithZero` instance, nontriviality, and the proved `reesLift`.
`rees_product_zero_iff` and `rees_minimal_iff` identify the physical zero tests
with ideal membership of actual interval products. Thus the nonzero-lift
property is proved for this generic quotient, not left as a new assumption.
The existing multiplication and identity are preserved by the new instance.

## Exact scope

The lower quotient's amplified full-product/physical-block preparation remains
explicit input data. Concrete Jones rank ideals and their collapse quotients
have been constructed separately; this module does not instantiate them
with a Jones quotient-product algorithm. These are finite physical
retained-history preparations;
their cost is adaptive expected preparation cost, with bounds uniform over
inputs and intermediate outcomes. A worst-case native circuit cap is not
inferred from that expectation.

These total verifiers are bounded-error procedures. The later
`QuotientExactValidity` module now derives exact validity duals from them,
and `RankQuotientFinder` proves the lift and finder connection directly for
the concrete Jones rank quotient. See `RANK_QUOTIENT_FINDERS.md`. The actual
quotient-product family, derivative-record recovery and identification with
`EventHierarchy`, and the higher capped eligible finder remain open.

## Verification and integration

`MonoidProduct/Jones/LastValidityChecks.lean` integrates the twelve supplied
regression examples and the proved overlapping last-interval fixture. It adds
32 permanent exact axiom guards: every public theorem in the four new modules,
the Rees lift, and both Rees typeclass instances. Only `propext`,
`Classical.choice`, and `Quot.sound` occur in those proofs.

Cases cover overlapping and singleton zero hulls, canonical absence,
nonminimal zero hulls, reversed candidates, false product labels, exact
endpoint reads, the generic Rees lift and ideal criterion, depth-one error,
and zero-cost malformed labels. All four production modules are exported,
and the checks are imported by the aggregate check target.

Verified on 2026-11-08 with Lean 4.35.0-rc2: the focused permanent-check
build passes (9,013 jobs), without new Jones warnings, proof placeholders,
or extra axioms. The full build, export scan, and `git diff --check` pass;
see `FORMALIZATION_STATUS.md` for current cumulative verification after
subsequent exact-validity and concrete-rank integration.
