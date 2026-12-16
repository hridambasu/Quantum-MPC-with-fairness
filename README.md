# Complete Fairness in Secure Two-Party Computation from Quantum One-Wayness

This repository contains:

* `paper/`: the full manuscript (`main.tex`, `references.bib`), including all appendices and proofs.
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

Names are relative to the namespace `QMPC`.

| Paper item | Lean | File |
|---|---|---|
| Lemma 1: Pauli action on Bell states (superdense coding) | `Auth.malleable` | `Auth` |
| Proposition 1: unauthenticated Bell shares are insecure | `Auth.z_flips_output`, `pauli_attack_prob_one` | `Auth`, `Bell` |
| Lemma 2: Bell twirl (any attack acts as an index error independent of the encoded value) | `Auth.twirl` (one pair, arbitrary ancilla) | `Auth` |
| Lemma 3: AMD bound (at most `d+1` bad values of the randomness) | `amd_bad_keys_le`, `badPoly_eval`, `char_two_three_ne_zero` | `AMD` |
| Appendix B.1: fresh-qubit substitution gives each Bell outcome with probability 1/4 | `fresh_qubit_uniform` | `Bell` |
| Proposition 2: straight-line simulators for the millionaires' protocol | `fair_corruptP1`, `fair_corruptP2`, `simInput1_online`, `simInput2_online`, `correct_no_abort` | `Fairness` |
| Remark 1: the naive default output is not simulatable | `naive_default_not_simulatable` | `Fairness` |
| Theorem 4: sequential composition (abstract replacement step) | `composition`, `composition_perfect` | `Compose` |
| Algorithm 4: garbage-round checks | `p1_garbage_check`, `p2_garbage_check` | `Circuit` |
| Appendix C: greater-than circuit | `gtCircuit_iff` | `Circuit` |
| Appendix C: AND gadgets (unmasked gadget leaks; masked gadget is correct and hiding) | `and_gadget_correct`, `and_gadget_leaks`, `and_masked_correct`, `and_masked_hides` | `Circuit` |
| Remark 5, Appendix D: OR of two comparisons leaks the order | `xorFn_eq_or`, `or_construction_leaks_order` | `Circuit` |
| Definition 3: input-consistency relation, constraints (C1)–(C6), and its consequence | `Rcons`, `Rcons_consequence` | `Zkp` |
| Appendix E.2: integer lifting and zero-check | `lift_eq`, `zero_check_sound` | `Zkp` |
| Theorem 9(b): union bound for the knowledge error | `knowledge_error_arith` | `Zkp` |
| Appendix A.5: information-theoretic one-time MAC used by GHKL | `Auth.mac_forgery_card`, `Auth.mac_forgery_prob`, `Auth.mac_tag_only_rejected` | `Auth` |

## Not formalised

The development does not formalise:

* probability-theoretic bookkeeping: couplings, hybrid arguments, trace distance;
* the general multi-pair case of the twirl lemma;
* the cited results on quantum OT and secure computation from one-way functions or one-way state
  generators;
* the Hallgren–Smith–Song composition theorem in its full form;
* the Gordon–Hazay–Katz–Lindell analysis of the embedded-XOR protocol;
* the cited properties of the sumcheck protocol and of polynomial commitments.
