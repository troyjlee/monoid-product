import MonoidProduct.Graph.Basic
import MonoidProduct.Graph.Components
import MonoidProduct.Graph.TwoColorings
import MonoidProduct.Graph.Sparse
import MonoidProduct.Graph.Acceptance
import MonoidProduct.Graph.QueryModels
import MonoidProduct.Graph.Quantum
import MonoidProduct.Graph.QueryAcceptance
set_option linter.style.header false

/-!
# Graph properties with small certificates (`monoid.tex`, `sec:graph-certificates`)

Graphs on a fixed vertex set as subsets of the possible edges.  Strong certificates of at most
`v - 1` or `v` edges, `v = #V`, for:
* the component partition, with connectivity and `s`–`t` connectivity;
* the set of all proper two-colourings, with bipartiteness and a canonical colouring;
* cycle detection.

Also sparse yes-instances (`prop:sparse-certificates`).

The query models: edge lists, adjacency matrices and adjacency arrays, compared with factor two
(`eq:graph-model-comparison`), and the query bounds `eq:graph-certificate-list` and
`eq:graph-certificate-matrix` for every one of these outputs.
-/
