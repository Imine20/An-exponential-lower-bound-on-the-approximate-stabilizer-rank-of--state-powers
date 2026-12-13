# An exponential lower bound on the approximate stabilizer rank of T-state powers

[Read the paper (PDF)](approximate_stabilizer_rank.pdf) · [LaTeX source](approximate_stabilizer_rank.tex) · [Verify the timestamps](timestamp/README.md)

**Preprint · 13 December 2026**

The paper studies the minimum number of stabilizer states needed to approximate the tensor power of the magic state $|T\rangle=(|0\rangle+e^{i\pi/4}|1\rangle)/\sqrt{2}$. The approximating vector may have arbitrary complex coefficients, and the stabilizer states may be entangled across all qubits.

For every $n\geq 1$ and Euclidean error $0\leq\varepsilon<1$, Theorem 1.1 gives the conditional lower bound

$$
\chi_{\varepsilon}(|T\rangle^{\otimes n})
\geq (1-\varepsilon^2)\,2^{561n/162500}.
$$

The exponent is approximately $0.00345231$. Section 2.1 spells out the assumptions from OpenAI’s [*Arithmetic tensor geometry*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf), specifically the spectral part of Theorem 1.1 and Theorems 4.2, 5.8 and 8.3. Section 7 proves the numerical estimates. Section 8 compares the lower bound with the sampling upper bound.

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
