# Quotient-based physical minimal-interval search

## Scope

`Jones/QuotientSearch.lean`, `MinimalIdealIntervals.lean`, and
`QuotientFinder.lean` formalize the first-interval part of
`jones.tex`, Lemma `lem:quotientfinder`. They work for any finite nontrivial
monoid with zero and any interpretation of a finite physical alphabet.
The queried alphabet is the original word alphabet, not an event list.

The explicit induction hypothesis is `WordFamily letter`: a finite retained-history
preparation for the whole quotient product on each word length, with error at
most `(1/8)^(depth+1)` and cost at most `C*(depth+1)*sqrt(length)`.
`WordFamily.toBlocks` constructs the needed physical-block family by coordinate
pullback, preserving probabilities and cost. No event-finding assumption is used.

## What is proved

- `cachedCore` queries only the newly exposed half-block. It combines the
  answer with its cached quotient product in physical order. The branch test
  is on the combined product, not on the half-block alone. Thus it also works
  when a nonzero half-block annihilates a nonzero cache.
- `cachedCore_prefix_correct` and `cachedCore_suffix_correct` prove both
  directional boundary searches correct with error at most
  `2*(1/8)^(depth+3)`.
- `cachedCore_bounds` proves that even erroneous answers return a boundary
  in the physical bracket, with the correct strict endpoint exclusion.
- `cachedCore_cost` bounds the expected continuation cost from every cache,
  including an erroneous one, by `16*C*(depth+16)*sqrt(span)`. Both rounded midpoint branches contract their
  square-root span; the depth factor pays for summable amplification.
- Zero absorption implies `Minimal.proper_nonzero`: the two nonzero endpoint
  deletions exclude all proper contained zero subintervals.
- `exists_first`, `First.minimal`, the two exact threshold theorems, and
  `First.start_le` prove that the first zero prefix followed by its last zero
  suffix is the unique first minimal interval in both endpoint orders.
  Overlapping intervals are permitted.
- `zero_iff_contains_minimal` proves absence equivalent to nonzero quotient
  product, including empty and reversed windows.
- `findFirst` is an actual composition of physical preparations. It detects
  absence, finds the first zero prefix, then its last zero suffix, and returns
  a finite pair of half-open physical boundaries.
- `findFirst_correct` returns the exact canonical output, including NONE,
  with probability at least `1-5*(1/8)^(depth+3)` on every input.
- `findFirst_cost` is at most `33*C*(depth+16)*sqrt(span)` on every input,
  including erroneous quotient histories.
- `findFirst_gram_data` gives exact PSD physical query and output kernels,
  normalized output mass, the exact Gram-difference constraint, and load at
  most `66*C*(depth+16)*sqrt(span)`.

The `Preparation` representation is a concrete finite retained-history/Gram
construction. Its cost is the adaptive expected preparation cost; the bound is
uniform over all inputs and all cached continuation states, including erroneous
ones. A worst-case native circuit cap is not inferred from that expectation.
This is not a new fixed-query native circuit compiler.

## Later extensions and remaining obligations

The later `QuotientLastFinder`, `QuotientValidity`, and
`QuotientProductRecovery` modules now construct the last-interval search,
original-monoid product recovery, and total bounded-error candidate checks.
`ReesQuotientBridge` proves the needed nonzero lift for the existing generic
proper Rees quotient. See `QUOTIENT_LAST_VALIDITY.md` for their precise
conditional expected-cost scope.

The concrete Jones rank-collapse quotient, its nonzero lift, and its
conditional physical finder connection are now proved. Generic exact validity
conversion is also complete; see `RANK_QUOTIENT_FINDERS.md`. Supplying the
quotient's amplified product family, identifying rank-minimal intervals with
derivative-record events, and assembling the higher capped eligible finder
remain open. No full Jones query bound or native worst-case compiler is claimed.

## Checks

`MonoidProduct/Jones/QuotientFinderChecks.lean` permanently guards all 27
public theorems and `WordFamily.toBlocks`, and includes the eight supplied
regressions. They cover zero divisors, overlapping minimal intervals, exact
first interval selection, a singleton zero, empty/reversed windows, and the
full-word-to-block adapter. Every proof uses only permitted standard axioms.
