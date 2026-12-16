import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Authenticated Bell-pair shares (paper, Section 2.1 and Appendix B.1)

Bell states are indexed by `s = (x, z) : Bool × Bool`:
`|g_{x,z}⟩ = (X^x Z^z ⊗ I)|Φ⁺⟩` with (unnormalised, integer) amplitudes
`bellE s a b = [b = a ⊕ x] · (-1)^{z·a}`; the physical state is `bellE / √2`.
`(0,0),(0,1),(1,0),(1,1)` are the paper's `g₀, g₁, g₂, g₃`.

* `malleable` — a local Pauli on the sender's half maps `g_s` to `± g_{s ⊕ t}`
  (superdense coding).  Hence unauthenticated Bell shares give **no** tamper detection
  (Lemma 1, Proposition 1).
* `twirl` — for an *arbitrary* operation of the sender on its half and any ancilla
  (entries of `K` live in an arbitrary abelian group `M`, e.g. the rest of the world's
  Hilbert space), the post-measurement vector for Bell outcome `s ⊕ e` is `± C_e(K)`,
  independent of the encoded index `s`.  The tampering acts as an additive error on the index.
* `mac_forgery_card` — one-time MAC `t = α m + β` over a finite field: a fixed additive error
  that changes `m` is accepted by exactly `|F|` of the `|F|²` keys, i.e. with probability `1/|F|`.
-/
namespace QMPC.Auth

abbrev Idx := Bool × Bool

def xorI (s t : Idx) : Idx := (xor s.1 t.1, xor s.2 t.2)

/-- unnormalised Bell amplitudes, `(-1)^{z a} [b = a ⊕ x]` -/
def bellE (s : Idx) (a b : Bool) : ℤ := if b = xor a s.1 then (if s.2 && a then -1 else 1) else 0

/-- Pauli `X^{t.1} Z^{t.2}` on the first (sender's) qubit -/
def pauliA (t : Idx) (ψ : Bool → Bool → ℤ) : Bool → Bool → ℤ :=
  fun a b => (if t.2 && xor a t.1 then -1 else 1) * ψ (xor a t.1) b

/-- **Malleability.** `(X^{t₁} Z^{t₂} ⊗ I) g_s = ± g_{s ⊕ t}`. -/
theorem malleable (s t : Idx) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ pauliA t (bellE s) = fun a b => σ * bellE (xorI s t) a b := by
  obtain ⟨x, z⟩ := s; obtain ⟨t1, t2⟩ := t
  refine ⟨if (xor z t2) && t1 then -1 else 1, by split_ifs <;> simp, ?_⟩
  funext a b
  cases x <;> cases z <;> cases t1 <;> cases t2 <;> cases a <;> cases b <;> decide

/-- Proposition 1: `Z` on the sender's half turns `g₀` into `g₁` (flips the transmitted output
bit) with probability one. -/
theorem z_flips_output : pauliA (false, true) (bellE (false, false)) = bellE (false, true) := by
  funext a b; cases a <;> cases b <;> decide

/-- Bell-measurement amplitude for outcome `s'` after the sender applies a Kraus component `K`
(`K a a' ∈ M` = rest of the world after mapping sender basis state `a'` to `a`), on `g_s`. -/
def amp {M : Type*} [AddCommGroup M] (s' s : Idx) (K : Bool → Bool → M) : M :=
  ∑ a : Bool, ∑ b : Bool, ∑ a' : Bool, (bellE s' a b * bellE s a' b) • K a a'

/-- Pauli coefficient `C_e(K) = Σ_a (-1)^{e₂ a} K(a, a ⊕ e₁)` (times `1/2` physically). -/
def pauliCoeff {M : Type*} [AddCommGroup M] (e : Idx) (K : Bool → Bool → M) : M :=
  ∑ a : Bool, (if e.2 && a then (-1 : ℤ) else 1) • K a (xor a e.1)

/-- **Bell twirl lemma (paper, Lemma 2).** For every encoded index `s` and error `e`, the amplitude of outcome
`s ⊕ e` is `± C_e(K)`: the distribution of the error *and* the adversary's residual state do not
depend on `s`. -/
theorem twirl {M : Type*} [AddCommGroup M] (s e : Idx) (K : Bool → Bool → M) :
    amp (xorI s e) s K = (if s.2 && e.1 then (-1 : ℤ) else 1) • pauliCoeff e K := by
  obtain ⟨x, z⟩ := s; obtain ⟨e1, e2⟩ := e
  cases x <;> cases z <;> cases e1 <;> cases e2 <;>
    simp [amp, pauliCoeff, bellE, xorI] <;> abel

/-! ### One-time MAC with additive errors -/

section MAC
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
/-- An error that changes the message is accepted iff `α · Δm = Δt`. -/
theorem mac_accept_iff (α β m Δm Δt : F) :
    α * (m + Δm) + β = (α * m + β) + Δt ↔ α * Δm = Δt := by
  constructor <;> intro h <;> linear_combination h

/-- **MAC bound.** For `Δm ≠ 0` exactly `|F|` keys `(α, β)` accept the modified pair. -/
theorem mac_forgery_card (m Δm Δt : F) (h : Δm ≠ 0) :
    (Finset.univ.filter fun k : F × F => k.1 * (m + Δm) + k.2 = (k.1 * m + k.2) + Δt).card
      = Fintype.card F := by
  have hset : (Finset.univ.filter fun k : F × F => k.1 * (m + Δm) + k.2 = (k.1 * m + k.2) + Δt)
      = (Finset.univ : Finset F).map ⟨fun b => (Δt / Δm, b), fun b c hbc => by simpa using hbc⟩ := by
    ext ⟨α, β⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, mac_accept_iff]
    constructor
    · intro hα
      refine ⟨β, ?_⟩
      show (Δt / Δm, β) = (α, β)
      rw [Prod.mk.injEq]; exact ⟨by rw [← hα]; field_simp, rfl⟩
    · rintro ⟨b, hb⟩
      have hb' : (Δt / Δm, b) = (α, β) := hb
      rw [Prod.mk.injEq] at hb'
      rw [← hb'.1]; field_simp
  rw [hset, Finset.card_map, Finset.card_univ]

/-- …so the forging probability over uniform keys is exactly `1/|F|`. -/
theorem mac_forgery_prob (m Δm Δt : F) (h : Δm ≠ 0) :
    ((Finset.univ.filter fun k : F × F => k.1 * (m + Δm) + k.2 = (k.1 * m + k.2) + Δt).card : ℚ)
      / (Fintype.card (F × F)) = 1 / Fintype.card F := by
  rw [mac_forgery_card m Δm Δt h, Fintype.card_prod]
  have : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast; field_simp

omit [Fintype F] [DecidableEq F] in
/-- An error that only changes the tag is always rejected. -/
theorem mac_tag_only_rejected (α β m Δt : F) (h : Δt ≠ 0) :
    ¬ (α * (m + 0) + β = (α * m + β) + Δt) := by
  rw [mac_accept_iff]; simpa [eq_comm] using h

end MAC
end QMPC.Auth
