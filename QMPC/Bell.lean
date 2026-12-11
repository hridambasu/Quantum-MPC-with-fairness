import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Bell states over `ℂ`: fresh-qubit substitution, Pauli action, two-sided `Z` encoding

Two-qubit pure states are `Fin 2 → Fin 2 → ℂ`; first index = sender's half (received by the
measuring party), second = the measuring party's own half.
-/
open Complex

namespace QMPC

abbrev Q2 := Fin 2 → Fin 2 → ℂ

noncomputable def s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma s_mul_s : s * s = 1 / 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    field_simp; nlinarith [h]
  simp only [s]; rw [← ofReal_mul, h2]; simp

lemma normSq_s : normSq s = 1 / 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [s, normSq_ofReal]
  field_simp; nlinarith [h]

lemma conj_s : (starRingEnd ℂ) s = s := by simp [s]

/-- `|g0⟩,|g1⟩,|g2⟩,|g3⟩` (the paper's `g_{00}, g_{01}, g_{10}, g_{11}`) -/
noncomputable def bell : Fin 4 → Q2
  | 0 => fun a b => if a = b then s else 0
  | 1 => fun a b => if a = b then (if a = 0 then s else -s) else 0
  | 2 => fun a b => if a ≠ b then s else 0
  | 3 => fun a b => if a = 0 ∧ b = 1 then s else if a = 1 ∧ b = 0 then -s else 0

/-- amplitude `⟨g_c|ψ⟩` and Bell-measurement probability -/
noncomputable def amp (c : Fin 4) (ψ : Q2) : ℂ :=
  ∑ a : Fin 2, ∑ b : Fin 2, (starRingEnd ℂ) (bell c a b) * ψ a b

noncomputable def prob (c : Fin 4) (ψ : Q2) : ℝ := Complex.normSq (amp c ψ)

/-- product state: received qubit `φ`, own qubit in basis state `|b⟩` -/
def prod (φ : Fin 2 → ℂ) (b : Fin 2) : Q2 := fun a b' => φ a * if b' = b then 1 else 0

/-- **Fresh-qubit substitution**: the receiver's own half is maximally mixed
(`½ Σ_b |b⟩⟨b|`), so if the sender replaces its half by any normalised `φ`, each Bell outcome
has probability `1/4`.  (This attack is much weaker than a Pauli attack, see `pauliX_g2`.) -/
theorem fresh_qubit_uniform (φ : Fin 2 → ℂ) (hφ : normSq (φ 0) + normSq (φ 1) = 1) (c : Fin 4) :
    (1 / 2 : ℝ) * (prob c (prod φ 0) + prob c (prod φ 1)) = 1 / 4 := by
  have hs := normSq_s
  fin_cases c <;>
  · simp [prob, amp, bell, prod, Fin.sum_univ_two, normSq_mul, hs, normSq_neg]
    nlinarith [hφ]

/-- Pauli `X` on the first qubit -/
def pauliX (ψ : Q2) : Q2 := fun a b => ψ (1 - a) b
/-- Pauli `Z` on the first qubit -/
def pauliZ (ψ : Q2) : Q2 := fun a b => (if a = 0 then 1 else -1) * ψ a b

/-- **Local Pauli action**: `X` on the sender's half maps `|g2⟩` to `|g0⟩` exactly, so the
receiver measures `g0` with probability `1`. -/
theorem pauliX_g2 : pauliX (bell 2) = bell 0 := by
  funext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, bell]

theorem pauliZ_g2 : pauliZ (bell 2) = bell 3 := by
  funext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, bell]

theorem prob_self (c : Fin 4) : prob c (bell c) = 1 := by
  have hs := normSq_s
  fin_cases c <;> simp [prob, amp, bell, Fin.sum_univ_two, hs, normSq_neg, ← normSq_eq_conj_mul_self] <;> norm_num

theorem pauli_attack_prob_one : prob 0 (pauliX (bell 2)) = 1 := by
  rw [pauliX_g2]; exact prob_self 0

/-- Each party applies `Z` to its half of `|Φ+⟩ = |g0⟩` according to its share bit. -/
def zz (x y : Bool) (ψ : Q2) : Q2 := fun a b =>
  (if x = true ∧ a = 1 then -1 else 1) * (if y = true ∧ b = 1 then -1 else 1) * ψ a b

/-- The result is `|g_{o1 ⊕ o2}⟩`: a Bell measurement reads the XOR of the two shares. -/
theorem zz_bell0 (x y : Bool) : zz x y (bell 0) = bell (if xor x y then 1 else 0) := by
  funext a b
  cases x <;> cases y <;> fin_cases a <;> fin_cases b <;> simp [zz, bell]

end QMPC
