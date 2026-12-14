# Written on the Wall II — Conjecture 189 (Pure Mathlib)

A 100% pure-Mathlib Lean 4 (`v4.36.0`, `--trust=0`, zero `sorry`, zero custom axioms) formalization advancing DeLaVina's **Written on the Wall II (WOWII) Conjecture 189**:

> **Conjecture 189.** Let $G$ be a nontrivial connected finite simple graph with second-smallest degree $\sigma(G)$, and for each vertex $v \in V(G)$ let $\operatorname{dist}_{\mathrm{even}}(v)$ be the number of vertices at even shortest-path distance from $v$. If
> $$\max_{v \in V(G)} \operatorname{dist}_{\mathrm{even}}(v) \le 1 + \sigma(G),$$
> then $G$ is traceable (admits a Hamiltonian path).

Every definition matches [`FormalConjectures/WrittenOnTheWallII/GraphConjecture189.lean`](https://github.com/google-deepmind/formal-conjectures) (`secondSmallestDegree` and `distEven`), using strictly Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Verified Results

All six theorems are exposed in [`Challenge.lean`](Challenge.lean) using only pure Mathlib types and discharged without `sorry` in [`Solution.lean`](Solution.lean):

| # | Theorem (`Wowii189Challenge.*`) | Summary | Source |
|---|---------------------------------|---------|--------|
| 1 | `card_connectedComponent_induce_compl_le_two` | Deleting any cut-vertex $c$ from a Conjecture 189 graph leaves at most $2$ connected components. | [`Wowii189/CutVertex.lean`](Wowii189/CutVertex.lean) |
| 2 | `card_le_four_of_sigma_eq_one` | Every Conjecture 189 graph with $\sigma(G) = 1$ has $\lvert V(G)\rvert \le 4$. | [`Wowii189/SigmaOne.lean`](Wowii189/SigmaOne.lean) |
| 3 | `conjecture189_of_sigma_eq_one` | Every Conjecture 189 graph with $\sigma(G) = 1$ admits a Hamiltonian path. | [`Wowii189/SigmaOne.lean`](Wowii189/SigmaOne.lean) |
| 4 | `conjecture189_of_cutVertex_of_minDegree_ge` | Every Conjecture 189 graph with a cut-vertex and minimum degree $\delta(G) \ge \sigma(G)$ admits a Hamiltonian path. | [`Wowii189/CutVertexTraceable.lean`](Wowii189/CutVertexTraceable.lean) |
| 5 | `conjecture189_sharp_diam3_family` | For all $t \ge 1$, a connected diameter-$3$ non-traceable graph on $2t+4$ vertices with $\sigma(G)=t$ and $\max_v \operatorname{dist}_{\mathrm{even}}(v) = \sigma(G)+2$, proving sharpness to $+1$. | [`Wowii189/Sharpness.lean`](Wowii189/Sharpness.lean) |
| 6 | `conjecture189_super_dirac_obstruction` | For all $t \ge 1$, a connected $10t$-vertex graph satisfying $\max_v \operatorname{dist}_{\mathrm{even}}(v) \le 1+\sigma(G)$ with $\sigma(G)=4t-1$ and $\lvert V(G)\rvert = 2\sigma(G)+(2t+2)$ ($\lvert V\rvert/\sigma \to 5/2$). | [`Wowii189/Sharpness.lean`](Wowii189/Sharpness.lean) |

## Relationship to Existing Formalizations & Open Scope

- **Beyond existing `FormalConjectures` partial results (`PALOMAR-2026-12-04-000016` / PR `#9231`):** Prior formalized cases covered Ore-type graphs, even-diameter $\le 2$, bipartite graphs, trees, and the $C_7[K_t]$ Dirac/Ore obstruction ($\lvert V\rvert \approx \frac{7}{3}\sigma$). The theorems here resolve general cut-vertex decomposition, the entire $\sigma(G)=1$ regime, cut-vertex graphs with $\delta(G) \ge \sigma(G)$, sharp diameter-$3$ $+1$ non-traceability for all $t \ge 1$, and a stronger $\frac{5}{2}\sigma$ obstruction ruling out naive Dirac/Ore approaches.
- **Open frontier remaining:** Full Conjecture 189 remains open in general for $2$-connected graphs with $\operatorname{ediam}(G) \ge 3$ and for cut-vertex graphs having a single vertex of degree $< \sigma(G)$.

## Building and Auditing

```sh
lake build
```

Both `Wowii189` and `Solution` compile with `moreLeanArgs = ["--trust=0"]` and use only the standard axioms `[propext, Classical.choice, Quot.sound]`, verifiable via `comparator.json` / `#print axioms`.
