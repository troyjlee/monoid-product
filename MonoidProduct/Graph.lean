import MonoidProduct.Graph.Basic
import MonoidProduct.Graph.Components
import MonoidProduct.Graph.TwoColorings
import MonoidProduct.Graph.Sparse
import MonoidProduct.Graph.Acceptance
import MonoidProduct.Graph.QueryModels
import MonoidProduct.Graph.Quantum
import MonoidProduct.Graph.QueryAcceptance
import MonoidProduct.Graph.EdgeFaults
import MonoidProduct.Graph.FailureQueries
import MonoidProduct.Graph.FailureAcceptance
import MonoidProduct.Graph.VertexFaults
import MonoidProduct.Graph.Enumeration
import MonoidProduct.Graph.FailureLower
import MonoidProduct.Graph.LowerAcceptance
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

Edge failures (`monoid.tex`, `sec:failure-profiles`): the edge-failure profile, certificates of
at most `k(v - 1)` edges from successive spanning forests, the bridges, the partitions after their
deletion and `k`-edge-connectivity, with their query bounds.  The vertex-failure profile, and
the lower bounds `Ω(min{v², v^{3/2}√k})` for both profiles in the matrix model, through the
enumeration adversary of the Johnson exchange graphs.
-/
