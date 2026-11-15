# Concrete rank quotients and exact physical finder duals

This continues `jones.tex`, Lemma `lem:quotientfinder`, and its exact-validity
conversion. It connects the already constructed physical preparations to the
actual stacked Jones diagrams and their rank-collapse quotient.

## Exact conversion: `QuotientExactValidity.lean`

The existing inputwise Boolean exactification theorem is applied to the
proved depth-one verifiers. No validity-dual oracle is assumed.

- `minimalValid_gram` gives exact PSD physical factors for minimality, with
  load at most eight times that input's actual verifier cost.
- `minimalValid_hasDual` gives a uniform exact dual of cost
  `48*C*sqrt(candidate span)`.
- `productLabelValid_gram` similarly keeps the inputwise cost of the actual
  hull/value verifier, including its physical endpoint read.
- `productLabelValid_hasDual` gives uniform cost
  `(64*C+8)*sqrt(candidate span)` for every proposed hull and original-monoid
  value, without any validity premise.

A general bridge also proves that a preparation correct with probability at
least `15/16`, with expected cost at most `c`, supplies exact Boolean equality
checks for all proposed outputs at cost `8*c`, and an exact-output dual at
cost `40*c`. The equality checker relabels the preparation's actual measured
outcome; it is not an extra assumed oracle. Its exactification is a
mathematical Gram construction.

Applying this bridge to the actual first/last preparations gives:

- total canonical-output equality duals, including NONE and malformed labels,
  at cost `4224*C*sqrt(host span)`;
- exact-output first/last finder duals at cost
  `21120*C*sqrt(host span)`.

These are exact dual statements. They do not assert a new worst-case native
circuit compiler for adaptive expected-cost preparations.

## Concrete connection: `RankQuotientFinder.lean`

The finite diagram and rank-quotient types now have classical finite enumeration
and equality instances. The algebra remains the existing concrete stacking
monoid and its already proved rank congruence.

The standing rank conditions are explicit:

- `width % 2 <= p`, so the rank ideal is actually nonempty;
- `p < width`, so the ideal is proper and identity is not zero.

`rankLift` chooses a representative of the concrete quotient and proves that
it recovers every nonzero projected diagram exactly, using
`rankProjection_eq_iff_of_rank_gt`. Its arbitrary value at zero makes every
erroneous measured branch well-defined without claiming correctness there.

`product_zero_iff` identifies each physical quotient-zero test with rank at
most `p` of the actual stacked interval product. `minimal_iff_rankMinimal`
identifies generic minimality with actual endpoint-deletion rank conditions.
`RankMinimal.proper_rank_gt` then proves that every proper contained interval
stays strictly above the threshold. `rank_le_iff_contains` proves existence of
a rank-minimal hull exactly when the host product crosses the rank threshold.
The canonical first/last specifications are proved sound and extremal among
these concrete rank-minimal intervals, including overlapping intervals.

`RankProductFamily` is the type of an explicit product-preparation hypothesis
for this very quotient on the original physical alphabet. Given such a family,
the module instantiates physical first/last correctness, exact-output finder
duals, actual-diagram product recovery, and exact total diagram-label validity.

## Remaining gap

No theorem here constructs or postulates an inhabitant of `RankProductFamily`.
In particular, this is not an unconditional square-root product algorithm for
Jones monoids. Constructing the lower quotient families for levels `t ≥ 1` and
assembling the higher capped eligible finder and quotient ladder remain open.
The identification of the rank-minimal hulls with the event hierarchy and
derivative-record recovery from supplied families are now proved
(`EventRecordsHook.lean`, `RecordRecovery.lean`), and the level-zero family is
constructed (`InitialQuotient.lean`).
The earlier generic exact-validity-conversion gap is now discharged.

## Checks and integration

`MonoidProduct/Jones/RankExactChecks.lean` permanently guards all 24 public
theorems in the two modules, the concrete nonzero lift, and the four finite
enumeration/equality instances: 29 declarations in total. It preserves all
12 supplied regressions and the proved singleton rank-minimality fixture.

The cases cover collapsing/noncollapsing hook thresholds, exact nonzero lifts,
actual rank minimality, proper subintervals, empty odd-width rank ideals,
canonical absence, zero-span exact duals, and conditional concrete finder and
original-diagram validity duals. Every checked declaration depends only on
`propext`, `Classical.choice`, and `Quot.sound`.

Both production modules are exported and the permanent checks are included
in the aggregate check target. The earlier generic exact-validity conversion
and concrete quotient/lift gaps are closed. Construction of the actual
Jones product families for levels `t ≥ 1` remains open; derivative records are
now recovered from them (`RecordRecovery.lean`).

Verified on 2026-11-08 with Lean 4.35.0-rc2: the focused permanent-check
build passes (9,021 jobs), including all 29 exact guards and 12 regressions.
The full integrated build, export scan, and `git diff --check` pass without
new Jones warnings or proof placeholders. See `FORMALIZATION_STATUS.md` for
the current cumulative verification, including the later derivative modules.
