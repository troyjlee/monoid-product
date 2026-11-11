# Jones source-isolation stage

`MonoidProduct/Jones/SourceIsolation.lean` formalizes the fresh public-mask
randomization and unconditional volume/verification ledger in `jones.tex`,
Lemma `lem:sampler`, paragraphs “One volume allowance” and “Fresh isolation
and the physical finder.” It reuses the general finite block-mask probability
lemmas already proved for physical carriers.

## Constructed and proved

- `freshMask` is an actual zero-query `Preparation`, with uniform independent
  choices among the padded slots of each public block. The preparation depends
  only on the public physical base and block size, not on source locations.
- `selectedSources` retains complete source hulls by their original start
  coordinates. It does not shorten overlapping hulls or change physical input
  letters. Distinct-start hypotheses are stated explicitly where needed.
- `selected_sourceWeight_average` proves that arbitrary fixed outgoing weights
  have exact unconditional mean `U/B` after thinning. This does not need
  disjoint hulls, different source blocks, nonnegative weights, or isolation.
- `goodMask_probability_lower` proves a low-volume unique-isolation bound
  `(c/B)(1-s/B) - U/(B W)`, where `s` is the number of sources and `c` is the
  size of the designated central subset. Here weights are nonnegative and
  `W>0`. The volume loss is unconditional, not conditioned on isolation.
- `afterMask` binds the fresh seed to a supplied retained-history finder.
  `afterMask_rawCharge` proves exact averaging of preparation and all-output
  validity cost, including invalid outputs and unsuccessful masks.
- `afterMask_good_probability` subtracts only one further finder-error term
  `ε`, assuming the supplied finder succeeds with probability at least `1-ε`
  on each good mask. No independence of isolation, volume, and finder success
  is assumed.
- `guardedFinder` returns the supplied failure label without invoking the
  finder on an empty selected public base. Its query cost is zero, and its raw
  validity charge is precisely the failure label's supplied cost. This is
  zero when FAIL has a zero-cost identically false validity witness.
  `guarded_afterMask_good_probability` proves this guard cannot remove any
  successful isolation mass.

## Explicit obligations still open

These results do not construct the Jones event hierarchy, prove its starts
are distinct, identify its outgoing weights with the manuscript's potential,
construct a Jones physical finder, or supply that finder's success/cost and
total-validity factors. The finite family, its public-start and distinct-start
properties, weights, and conditional finder correctness are explicit
hypotheses. No complete Jones sampler or quantum query upper bound is claimed.

## Focused verification

Verified on the Mac Studio with pinned Lean 4.35.0-rc2:

- `lake build MonoidProduct.Jones.SourceIsolation`: passed, 3,524 jobs.
- Seven headline theorem axiom inspections: exactly `propext`,
  `Classical.choice`, and `Quot.sound`.
- Four concrete regression examples passed: positive-length hull overlap;
  source starts in the same random block; no finder queries on an empty
  selected base; and preservation of a nonzero failure verification charge.
- The new module has no `sorry`, admitted assertions, or new axioms, and
  introduces no linter warnings. Existing dependency warnings are replayed.

The root export, permanent checks, and full aggregate build are maintained by
the integration pass rather than this focused module check.
