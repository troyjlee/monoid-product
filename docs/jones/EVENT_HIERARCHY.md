# Consecutive-pair hierarchy and higher-finder crossing completeness

`MonoidProduct/Jones/EventHierarchy.lean` proves the structural geometry of
`jones.tex`, Lemma `lem:events`, and the crossing candidate construction in
Lemma `lem:cappedfinder`.

## Constructed finite hierarchy

The initial family consists of singleton hulls at a finite set of physical
active addresses. At each level, `pairs` retains the actual consecutive
source pairs satisfying an explicit bridge predicate. `next` forms their
complete hulls from the first source's start to the second source's end.
`level` iterates this construction with an arbitrary bridge predicate at
each level.

Bridge selection is explicit mathematical data, not a supplied success or
budget hypothesis. All following conclusions hold for every such selection:

- Strict common ordering of starts and ends, and validity of every hull.
- Unique immediate successor in the full lower source family.
- Exact interval locality: restricting active singleton addresses to a
  closed interval and rebuilding produces exactly the original higher-level
  hulls wholly contained in that interval. No adjacency is created by losing
  an intermediate source, because an intermediate source between two
  retained hulls is itself retained.
- At most `t` eligible level-`t` hulls cross the cut between `m` and `m+1`.
- At most `t+1` level-`t` hulls cover a closed physical coordinate. The extra
  endpoint contribution is necessary even at level zero.
- `level_initial_admissible` directly discharges the depth-zero
  `Admissible (t+1)` promise used in `Jones/Overlap.lean` on any public base.

## Complete crossing candidates

For a higher hull defined by consecutive lower sources `e,f` and crossing a
cut, `crossing_first_mem_candidates` proves that `e` is either:

1. A lower hull crossing the same cut; or
2. The rightmost eligible lower hull wholly on its left.

The successor `f` need not be eligible. Positive-length source overlap is
allowed. A level-zero singleton at the cut `m` belongs to the wholly-left
search, not to the crossing set, preserving the manuscript's boundary rule.

`crossing_next_eq` proves that checking each candidate's true immediate
successor, bridge predicate, and physical crossing condition yields exactly
the higher crossing family. The rightmost wholly-left list has at most one
entry; it is nonempty whenever any eligible wholly-left source exists.
Consequently candidate size increases by at most one per event level.

These finite families are mathematical specifications. This module does not
pretend that the unknown source set is directly available to a query
algorithm, or claim a quantum cost for enumerating it.

## Remaining Jones-specific obligations

The identification with the actual Jones events is now proved in
`Jones/EventsHook.lean` (`jonesEvents_eq_level`): with the rank bridge "the pair
hull has rank at most `p_{t+1}`", this hierarchy is exactly the family of
rank-minimal intervals of `lem:events`. The text below records the obligations as
they stood for this module alone. The structural family still needed to be
identified with the actual Jones record hierarchy. The bridge predicate must come from the cup-derivative
records, and those records must be proved compatible with interval
restriction. Rank thresholds, endpoint minimality, and exact rank of these
hulls require the Jones multiplication and derivative algebra.

For a higher physical finder, the remaining algorithmic ingredients are
concrete lower quotient-product calls, successor and record recovery,
recursive implementation of these proved candidate lists, public span guards,
and the finite query/error recurrence. The level-zero finder is already
constructed separately in `Jones/BaseFinder.lean`.

## Focused verification

Pinned Lean 4.35.0-rc2 on the Mac Studio:

- `lake build MonoidProduct.Jones.EventHierarchy`: passed, 3,093 jobs, no new
  linter warnings.
- Nine headline theorem axiom inspections: exactly `propext`,
  `Classical.choice`, and `Quot.sound`.
- Seven regression examples passed: a singleton at the cut, an ineligible
  physical successor, positive-length source overlap, completeness for an
  overlapping source, restriction preserving consecutivity, closed singleton
  coverage, and the initial weighted promise at arbitrary inputs.
- No placeholders or new axioms occur in the module.

Root export, permanent checks, and aggregate project verification are handled
by the integration pass.
