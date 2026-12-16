import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Algebraic manipulation detection (paper, Section 2.1, Lemma 3)

AMD code of Cramer–Dodis–Fehr–Padró–Wichs: a message `x ∈ F^d` is encoded with fresh randomness
`r ∈ F` as `(x, r, tag x r)` where `tag x r = r^(d+2) + Σ_{i=1..d} x_i r^i`.

`amd_bad_keys_le`: for every nonzero additive error `(Δx, Δr, Δt)` at most `d+1` values of the
randomness `r` make the modified codeword verify, provided `char F ∤ d+2`.  In the paper the whole
codeword is carried in the Bell indices, so by the Bell twirl lemma (`Auth.twirl`) the error is
independent of `r` and the forging probability is at most `(d+1)/|F|`.

`char_two_three_ne_zero`: over `F = GF(2^κ)` the condition holds for `d = 1`.
-/
open Polynomial

namespace QMPC

/-- the AMD tag `r^(d+2) + Σ_{i=1..d} x_i r^i` -/
def amdTag {F : Type*} [Field F] (d : ℕ) (x : Fin d → F) (r : F) : F :=
  r ^ (d + 2) + ∑ i : Fin d, x i * r ^ (i.val + 1)

section partA
variable {F : Type*} [Field F] [DecidableEq F]

/-- the polynomial in the randomness `r` whose roots are the randomness values for which the error
`(Δx, Δs, Δt)` (message, randomness, tag) goes undetected: `tag(x+Δx, r+Δs) - tag(x,r) - Δt` -/
noncomputable def badPoly (d : ℕ) (x Δx : Fin d → F) (Δs Δt : F) : F[X] :=
  (X + C Δs) ^ (d + 2) + ∑ i : Fin d, C (x i + Δx i) * (X + C Δs) ^ (i.val + 1)
    - (X ^ (d + 2) + ∑ i : Fin d, C (x i) * X ^ (i.val + 1)) - C Δt

/-- The roots of `badPoly` are exactly the randomness values that accept the modified codeword. -/
theorem badPoly_eval (d : ℕ) (x Δx : Fin d → F) (Δs Δt r : F) :
    (badPoly d x Δx Δs Δt).eval r = amdTag d (x + Δx) (r + Δs) - amdTag d x r - Δt := by
  simp [badPoly, amdTag, eval_finsetSum]

omit [DecidableEq F] in
theorem badPoly_coeff (d : ℕ) (x Δx : Fin d → F) (Δs Δt : F) (N : ℕ) :
    (badPoly d x Δx Δs Δt).coeff N =
      Δs ^ (d + 2 - N) * ((d + 2).choose N : F)
      + ∑ i : Fin d, (x i + Δx i) * (Δs ^ (i.val + 1 - N) * ((i.val + 1).choose N : F))
      - ((if N = d + 2 then 1 else 0) + ∑ i : Fin d, x i * (if N = i.val + 1 then 1 else 0))
      - (if N = 0 then Δt else 0) := by
  simp only [badPoly, coeff_sub, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow,
    coeff_X_pow, coeff_C]

theorem badPoly_natDegree_le (d : ℕ) (x Δx : Fin d → F) (Δs Δt : F) :
    (badPoly d x Δx Δs Δt).natDegree ≤ d + 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [badPoly_coeff]
  have h1 : ∀ i : Fin d, (i.val + 1).choose N = 0 := fun i =>
    Nat.choose_eq_zero_of_lt (by omega)
  have h2 : ∀ i : Fin d, N ≠ i.val + 1 := fun i => by omega
  simp only [h1, h2, ite_false, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
  rcases Nat.lt_or_ge (d + 2) N with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; simp [show N ≠ d + 2 by omega, show N ≠ 0 by omega]
  · have : N = d + 2 := by omega
    subst this; simp

theorem badPoly_ne_zero (d : ℕ) (x Δx : Fin d → F) (Δs Δt : F)
    (hchar : ((d + 2 : ℕ) : F) ≠ 0) (hΔ : Δs ≠ 0 ∨ Δx ≠ 0 ∨ Δt ≠ 0) :
    badPoly d x Δx Δs Δt ≠ 0 := by
  by_cases hs : Δs = 0
  · subst hs
    have hform : badPoly d x Δx 0 Δt = ∑ i : Fin d, C (Δx i) * X ^ (i.val + 1) - C Δt := by
      simp only [badPoly, C_0, add_zero, C_add, add_mul, Finset.sum_add_distrib]; ring
    by_cases hx : Δx = 0
    · subst hx
      have ht : Δt ≠ 0 := by simpa using hΔ
      rw [hform]; simpa [C_eq_zero] using ht
    · obtain ⟨i, hi⟩ : ∃ i, Δx i ≠ 0 := by
        by_contra h; push_neg at h; exact hx (funext h)
      intro h0
      have := congrArg (fun p => p.coeff (i.val + 1)) h0
      simp only [hform, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_C,
        coeff_zero] at this
      have hsum : (∑ j : Fin d, Δx j * (if i.val + 1 = j.val + 1 then (1 : F) else 0)) = Δx i := by
        rw [Finset.sum_eq_single i (fun j _ hj => by
          have : ¬ (i.val + 1 = j.val + 1) := fun h => hj (Fin.ext (by omega)).symm
          rw [if_neg this, mul_zero]) (by simp)]
        simp
      rw [hsum] at this
      simp at this
      exact hi this
  · intro h0
    have := congrArg (fun p => p.coeff (d + 1)) h0
    rw [badPoly_coeff] at this
    have h1 : ∀ i : Fin d, (i.val + 1).choose (d + 1) = 0 := fun i =>
      Nat.choose_eq_zero_of_lt (by omega)
    have h2 : ∀ i : Fin d, d + 1 ≠ i.val + 1 := fun i => by omega
    simp only [h1, h2, ite_false, Nat.cast_zero, mul_zero, Finset.sum_const_zero, coeff_zero,
      show d + 1 ≠ d + 2 by omega, show d + 1 ≠ 0 by omega] at this
    have hc : (d + 2).choose (d + 1) = d + 2 := by
      rw [show d + 2 = (d + 1) + 1 by ring, Nat.choose_succ_self_right]
    rw [show d + 2 - (d + 1) = 1 by omega, hc] at this
    simp at this
    rcases this with h | h
    · exact hs h
    · exact hchar (by exact_mod_cast h)

/-- **AMD bound (paper, Lemma 3).** At most `d+1` values of the randomness let a nonzero error go undetected. -/
theorem amd_bad_keys_le (d : ℕ) (x Δx : Fin d → F) (Δs Δt : F)
    (hchar : ((d + 2 : ℕ) : F) ≠ 0) (hΔ : Δs ≠ 0 ∨ Δx ≠ 0 ∨ Δt ≠ 0) :
    (badPoly d x Δx Δs Δt).roots.toFinset.card ≤ d + 1 :=
  (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (badPoly_natDegree_le d x Δx Δs Δt))

end partA

/-- In characteristic `2`, `(3 : F) ≠ 0`, so the AMD bound applies with `d = 1`. -/
theorem char_two_three_ne_zero {F : Type*} [Field F] [CharP F 2] : ((1 + 2 : ℕ) : F) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff F 2]; decide

end QMPC
