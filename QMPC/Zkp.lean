import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The input-consistency relation `R_cons` (paper, Appendix E)

* `Rcons` (Definition 3, constraints (C1)–(C6)) and `Rcons_consequence`: a unique real round `k*`,
  the constant input to the other function equals the real input, which is the domain value
  `z_{k*}` of that round, and every other round uses an out-of-range garbage value.
* `lift_eq`: field equalities between small integers hold over the integers.
* `zero_check_sound`: Schwartz–Zippel bound used by the zero-check.
* `knowledge_error_arith`: the union bound of Theorem 9(b).
-/
open Finset Classical

namespace QMPC

/-- `R_cons` (Definition 3), after integer lifting.  `e, σ` are 0/1 vectors and `z` lists the public
domain values `z_1 < … < z_N` (the value of round `k` is `z k`). -/
structure Rcons (N : ℕ) (z1 zN : ℤ) (z u v g e σ : Fin N → ℤ) : Prop where
  e01 : ∀ k, e k = 0 ∨ e k = 1
  esum : ∑ k, e k = 1
  c2 : ∀ k, u k = e k * v k + (1 - e k) * g k
  c3 : ∀ k, ∀ k0 : Fin N, v k = v k0
  c4 : ∀ k, z1 ≤ v k ∧ v k ≤ zN
  σ01 : ∀ k, σ k = 0 ∨ σ k = 1
  c5 : ∀ k, (σ k = 0 → g k < z1) ∧ (σ k = 1 → zN < g k)
  c6 : ∑ k, e k * (z k - v k) = 0

/-- Consequence of `R_cons`: a unique real round `k*`, the input to the other function is constant and
equal to `u_{k*} = z_{k*}`, and all other rounds use out-of-range values. -/
theorem Rcons_consequence {N : ℕ} {z1 zN : ℤ} {z u v g e σ : Fin N → ℤ}
    (h : Rcons N z1 zN z u v g e σ) :
    ∃ k0 : Fin N, (∀ k, e k = 1 ↔ k = k0) ∧
      (∀ k, z1 ≤ v k ∧ v k ≤ zN) ∧ (∀ k, v k = v k0) ∧ u k0 = v k0 ∧ v k0 = z k0 ∧
      ∀ k, k ≠ k0 → (u k < z1 ∨ zN < u k) := by
  have hsum : ∑ k, e k = ((univ.filter fun k => e k = 1).card : ℤ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases h.e01 k with h0 | h0 <;> simp [h0]
  rw [h.esum] at hsum
  obtain ⟨k0, hk0⟩ := Finset.card_eq_one.mp (by exact_mod_cast hsum.symm)
  have hiff : ∀ k, e k = 1 ↔ k = k0 := fun k => by
    have := Finset.ext_iff.mp hk0 k; simpa using this
  have hzero : ∀ k, k ≠ k0 → e k = 0 := fun k hk =>
    (h.e01 k).resolve_right fun h1 => hk ((hiff k).mp h1)
  have h6 : e k0 * (z k0 - v k0) = 0 := by
    rw [← h.c6, Finset.sum_eq_single k0 (fun k _ hk => by rw [hzero k hk, zero_mul]) (by simp)]
  refine ⟨k0, hiff, h.c4, fun k => h.c3 k k0, ?_, ?_, ?_⟩
  · have := h.c2 k0; rw [(hiff k0).mpr rfl] at this; simpa using this
  · rw [(hiff k0).mpr rfl, one_mul] at h6; linarith
  · intro k hk
    have hek : e k = 0 := (h.e01 k).resolve_right fun h1 => hk ((hiff k).mp h1)
    have := h.c2 k; rw [hek] at this; simp at this; rw [this]
    rcases h.σ01 k with h0 | h1
    · exact Or.inl ((h.c5 k).1 h0)
    · exact Or.inr ((h.c5 k).2 h1)

/-- Integer lifting (Appendix E.2): if `|a|, |b| < 2^ℓ` and `p > 2^(ℓ+2)`, then
`(a : ZMod p) = b → a = b`. -/
theorem lift_eq (p ℓ : ℕ) (hp : 2 ^ (ℓ + 2) < p) (a b : ℤ)
    (ha : |a| < 2 ^ ℓ) (hb : |b| < 2 ^ ℓ) (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have hlt : |b - a| < (p : ℤ) := by
    have h4 : (2 : ℤ) ^ (ℓ + 2) = 4 * 2 ^ ℓ := by ring
    have h5 : (2 : ℤ) ^ (ℓ + 2) < p := by exact_mod_cast hp
    calc |b - a| ≤ |b| + |a| := abs_sub _ _
      _ < p := by nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) ℓ]
  have := Int.eq_zero_of_abs_lt_dvd h hlt
  omega

/-- **Zero-check / Schwartz–Zippel** (Appendix E.2): a nonzero `n`-variate polynomial vanishes on at
most a `totalDegree/|S|` fraction of `S^n` (Mathlib's Schwartz–Zippel lemma). -/
theorem zero_check_sound {F : Type*} [Field F] {n : ℕ} {p : MvPolynomial (Fin n) F} (hp : p ≠ 0)
    (S : Finset F) :
    (((Fintype.piFinset fun _ : Fin n => S).filter fun x => MvPolynomial.eval x p = 0).card : NNRat)
        / ((S.card : NNRat) ^ n) ≤ (p.totalDegree : NNRat) / (S.card : NNRat) :=
  MvPolynomial.schwartz_zippel_totalDegree hp S

/-- Union bound of Theorem 9(b): zero-check `m+µ`, constancy `µ`, batching `4`, sumcheck `dµ`. -/
theorem knowledge_error_arith (d mu m : ℕ) : (m + mu) + mu + 4 + d * mu = (d + 2) * mu + m + 4 := by ring

end QMPC
