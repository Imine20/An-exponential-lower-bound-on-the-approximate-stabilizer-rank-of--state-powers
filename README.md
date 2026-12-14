# An exponential lower bound on the approximate stabilizer rank of T-state powers

[Read the paper (PDF)](approximate_stabilizer_rank.pdf) · [LaTeX source](approximate_stabilizer_rank.tex) · [Verify the timestamps](timestamp/README.md) · [Lean statement](Challenge.lean) · [Lean proof](Solution.lean)

**Preprint · 13 December 2026**

The paper studies the minimum number of stabilizer states needed to approximate the tensor power of the magic state $|T\rangle=(|0\rangle+e^{i\pi/4}|1\rangle)/\sqrt{2}$. The approximating vector may have arbitrary complex coefficients, and the stabilizer states may be entangled across all qubits.

## Result

**The Lean proof gives an unconditional bound.** Theorem 1.1 in the timestamped preprint assumes two results from planar tensor geometry. The formalization proves the estimates needed for the argument.

Write $\theta_n=|T\rangle^{\otimes n}$ and $c=561/162500$. For every integer $n\ge 1$ and every nonzero complex $n$-qubit vector $v$,

$$
\frac{|\langle \theta_n,v\rangle|^2}{\|v\|_2^2}
\le \chi(v)\,2^{-cn}.
$$

Here $\chi(v)$ counts the fewest stabilizer states in a complex linear decomposition of $v$. The states need not be orthogonal. The Clifford group is the unitary normalizer of the Pauli group, and all global phases are allowed. Minimizing the rank in the closed Euclidean ball of radius $0\le\varepsilon<1$ gives

$$
\chi_{\varepsilon}(\theta_n)\ge (1-\varepsilon^2)\,2^{561n/162500}.
$$

The approximating vector need not have norm one. At error zero this is an exact rank lower bound. For any fixed error below one the rank grows exponentially with $n$.

## Check the Lean proof

Use Git and [elan](https://github.com/leanprover/elan). From a clean checkout of this repository, run

```sh
lake exe cache get
lake build
lake build Challenge Solution
```

The project pins Lean 4.36.0 and [Mathlib at the matching revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The proof modules are included in this repository. The default build includes the proof and its public library. The separate Challenge build issues one expected warning for the statement placeholder.

To use the result in a new Lean file, import the solution alone.

```lean
import Solution

#print axioms TStateBounds.theorem_1_1

open TStateBounds

example {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) (h : ε < 1) :
    (1 - ε ^ 2) * (2 : ℝ) ^ ((561 / 162500 : ℝ) * n) ≤
      (chiApprox (tState n) ε : ℝ) :=
  (theorem_1_1 hn).2 ε hε h
```

### Palomar

[Challenge.lean](Challenge.lean) defines the objects directly in the computational basis using only Mathlib. It leaves the proof of the compared statement open. [Solution.lean](Solution.lean) declares the same objects and proves `TStateBounds.theorem_1_1` without importing the Challenge. The two modules deliberately use the same names, so load them separately. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The project sits at the repository root. Use a public, full 40-character commit SHA from `git rev-parse HEAD`, [comparator.json](comparator.json) and [formalization.yaml](formalization.yaml). The [Palomar verification workflow](.github/workflows/palomar.yml) runs the pinned [mechanical preflight](https://github.com/PalomarRegistry/PalomarSubmission/tree/e54accd4d2753bddebc7a485cad6f6ca73ec6df5) on GitHub Actions. A successful preflight does not register the result or establish editorial acceptance.

## Proof guide

1. [PauliBase](StabilizerRank/PauliBase.lean) defines Clifford unitaries. [Pauli](StabilizerRank/Pauli.lean) proves that the two ranks are attained minima. The Solution uses these results to identify the infima in the statement.
2. [BFG](StabilizerRank/BFG.lean) proves the tripartite decomposition needed for the stabilizer branches. [Code](StabilizerRank/Code.lean) and [Certificate](StabilizerRank/Certificate.lean) provide the code and numerical estimates.
3. [ATGBlock](StabilizerRank/ATGBlock.lean) assembles the obstruction to supplying wires below their nominal cost. [ATGCorrelation](StabilizerRank/ATGCorrelation.lean) gives the correlation loss, and [ATGInput](StabilizerRank/ATGInput.lean) applies it to two wires of power-of-two dimensions. [ATGFamily](StabilizerRank/ATGFamily.lean) uses a cost function for each required tensor format. This yields `Planar.proved`.
4. [MainTheorem](StabilizerRank/MainTheorem.lean) supplies that proof to the reduction and states both bounds for all positive lengths. The formalization does not construct compatible spectral systems for the entire plane or prove the general three-party Clifford classification.

## Sources and authorship

Imine Lu maintains the formalization. OpenAI Codex agents developed and ported the Lean proofs under the maintainer's direction. A separate agent compared the mathematical statement with the preprint and the formal definitions. No independent human peer review or priority claim is implied. The [metadata](formalization.yaml) records sources, scope and the use of automation.

The repository retains its [MIT license](LICENSE). The 122 Lean files under `OAI/` come from OpenAI's [Arithmetic tensor geometry development](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence) under [Apache-2.0](OAI/LICENSE). The [source inventory](OAI/UPSTREAM.tsv) records the original blob IDs, SHA-256 hashes and changes. Prefix its paths with `lean/` to locate the originals. Six files have compatibility changes and five specialize the robust estimates to complex tensors.

## Building the paper

The source includes the figure and bibliography. With a TeX Live installation that includes the New TX fonts and TikZ, run these commands from the repository root. The output goes to a separate directory to preserve the timestamped PDF.

```sh
mkdir -p build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -output-directory=build approximate_stabilizer_rank.tex
done
```

## Checking this version

DigiCert issued separate RFC 3161 timestamps for the source and the PDF. The [verification guide](timestamp/README.md) lists the signed times, file digests, certificate chain and OpenSSL commands. [SHA256SUMS](SHA256SUMS) also covers the requests, replies and certificates. Recompiling the same source can produce a different PDF digest.
