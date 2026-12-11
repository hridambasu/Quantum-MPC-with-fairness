# Complete Fairness in Secure Two-Party Computation from Quantum One-Wayness

This repository contains:

* `paper/`: the manuscript (`main.tex`, `references.bib`).
* `QMPC/`: a Lean 4 + Mathlib development that machine-checks the combinatorial and algebraic core
  of the paper's proofs.

## Building

```
lake exe cache get && lake build      # Lean (toolchain in lean-toolchain, Mathlib pinned in lakefile.toml)
cd paper && pdflatex main && bibtex main && pdflatex main && pdflatex main
```

No file contains `sorry`. `QMPC/Axioms.lean` prints the axioms of the main theorems; they use only
`propext`, `Classical.choice` and `Quot.sound`.

## Paper items and their Lean counterparts

| Paper item | Lean | File |
|---|---|---|
| Lemma 1: one-time MAC under additive errors (forgery ≤ 2^-κ) | `mac_accept_iff`, `mac_forgery_card`, `mac_forgery_prob`, `mac_tag_only_rejected` | `Auth` |
| Lemma 2: Pauli action on Bell states (superdense coding) | `malleable` | `Auth` |
| Proposition 1: unauthenticated Bell shares are insecure | `z_flips_output` | `Auth` |
| Lemma 3: Bell twirl (any attack acts as an index error independent of the encoded value) | `twirl` (κ = 1, arbitrary ancilla) | `Auth` |
| Fresh-qubit substitution gives each Bell outcome with probability 1/4 | `fresh_qubit_uniform` | `Bell` |
| Proposition 2: straight-line simulators for the millionaires' protocol | `fair_corruptP1`, `fair_corruptP2`, `simInput1_online`, `simInput2_online`, `correct_no_abort` | `Fairness` |
| Remark 1: the naive default output is not simulatable | `naive_default_not_simulatable` | `Fairness` |
| Remark 3(3): OR of two comparisons leaks the order | `or_construction_leaks_order` | `Circuit` |
| Theorem 1: composition (abstract replacement step) | `composition`, `composition_perfect` | `Compose` |
| Appendix B: greater-than circuit, masked AND gadget | `gtCircuit_iff`, `and_masked_correct`, `and_masked_hides` | `Circuit` |
| Appendix B: the unmasked AND gadget leaks | `and_gadget_leaks` | `Circuit` |

## Not formalised

The development does not formalise:

* probability-theoretic bookkeeping: couplings, hybrid arguments, trace distance;
* the cited results on quantum OT and secure computation from one-way functions or one-way state
  generators;
* the Hallgren–Smith–Song composition theorem;
* the Gordon–Hazay–Katz–Lindell analysis of the embedded-XOR protocol.
