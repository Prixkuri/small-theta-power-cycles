# Power-of-two cycles in cubic graphs built from small thetas

**Nostos** · Lean 4.24.0 · [Paper-to-Lean correspondence](correspondence.md)

A theta consists of three internally disjoint paths with common ends. Complete a finite nonempty family of disjoint thetas by a perfect matching of new edges on their internal vertices. The matching can join two vertices in the same piece, and several of its edges can join the same two pieces.

* **Theorem A.** If every piece has at most seven vertices, the completion contains a simple cycle of length $2^k$ for some $k\ge 2$.
* **Theorem B.** With $m$ copies of $\Theta(1,2,4)$, some such cycle has length at most $48(\lceil\log_2(m+1)\rceil+1)$. For every $g\ge4$ there is an example with $g\le m\le8\cdot3^g$ in which every such cycle has length at least $g$. This lower bound gives examples for unbounded $m$.
* **Corollary 3.2.** A partial matching also suffices under the simple quotient, nonempty edge and exit conditions in the [correspondence](correspondence.md).

The existence and upper bound apply to any simple graph containing the indicated subgraph. These results concern a special class of the Erdős–Gyárfás problem.

## Checking the proofs

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from a fresh shell.

```sh
git clone --branch v1.0 https://github.com/Prixkuri/small-theta-power-cycles.git
cd small-theta-power-cycles
lake exe cache get
lake build
lake env lean checks/Paper.lean
```

The first run needs network access and disk space for Lean and mathlib. The toolchain and [Lake manifest](lake-manifest.json) pin the versions. The cache command fetches prebuilt mathlib dependencies. The local modules are built from source.

[The audit](checks/Paper.lean) counts 62 local modules and follows the axiom dependencies of all 2,481 theorem constants in them, including private and generated ones. It rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It then prints six selected theorem types and their individual axiom dependencies. The build may report warnings in the supporting library.

## Rechecking the tables

```sh
python checks/turns.py
```

This optional Python 3 script needs only the standard library. It enumerates simple paths using labeled ports, checks the printed sums and independently repeats the finite cases used in the formal proof. Its output is never imported by Lean.

## Source and scope

The [library](Erdos64.lean) imports only the dependencies of the small-theta results. The local proof modules were extracted without changes from the [research archive](https://github.com/Prixkuri/Erdos-64/tree/3d7dbb25bd097990361d79d4498d298ed2d31fc8/lean). Section numbers in source comments refer to that archive. The [source revision](https://github.com/Prixkuri/small-theta-power-cycles/tree/72f099adbb782307327bddd36dcd40f0c268aaff) is pinned separately from the documentation.

The author helped set the research direction, tested proposed arguments and corrected errors. OpenAI Codex was used for proof exploration, Lean formalization, manuscript drafting and review.
