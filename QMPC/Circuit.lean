import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Greater-than circuit, OT-based AND gadgets, garbage-input checks (paper, Section 3.2, Appendices C and D)
-/
namespace QMPC

/-! ### The greater-than circuit `⋁_i (x_i ∧ ¬y_i) ∧ ⋀_{j>i} (x_j ⊙ y_j)` -/

def gtCircuit (n x y : ℕ) : Prop :=
  ∃ i < n, x.testBit i = true ∧ y.testBit i = false ∧ ∀ j, i < j → j < n → x.testBit j = y.testBit j

theorem gtCircuit_iff (n x y : ℕ) (hx : x < 2 ^ n) (hy : y < 2 ^ n) : gtCircuit n x y ↔ y < x := by
  have hhi : ∀ z, z < 2 ^ n → ∀ j, n ≤ j → z.testBit j = false := fun z hz j hj =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) hj))
  constructor
  · rintro ⟨i, -, hxi, hyi, hj⟩
    refine Nat.lt_of_testBit i hyi hxi fun j hij => ?_
    by_cases hjn : j < n
    · exact (hj j hij hjn).symm
    · rw [hhi x hx j (by omega), hhi y hy j (by omega)]
  · intro hlt
    have hne : x ≠ y := by omega
    have hex : ∃ j, x.testBit j ≠ y.testBit j := by
      by_contra h; push_neg at h; exact hne (Nat.eq_of_testBit_eq h)
    have hbd : ∀ j, x.testBit j ≠ y.testBit j → j < n := by
      intro j hj; by_contra hc
      exact hj (by rw [hhi x hx j (by omega), hhi y hy j (by omega)])
    obtain ⟨j0, hj0⟩ := hex
    set P : ℕ → Prop := fun j => x.testBit j ≠ y.testBit j
    have hspec := Nat.findGreatest_spec (P := P) (hmb := Nat.le_of_lt (hbd j0 hj0)) hj0
    set i := Nat.findGreatest P n
    have hgr : ∀ j, i < j → j ≤ n → ¬ P j := fun j h1 h2 => Nat.findGreatest_is_greatest h1 h2
    have hin : i < n := hbd i hspec
    have heq : ∀ j, i < j → x.testBit j = y.testBit j := fun j hij => by
      by_cases hjn : j ≤ n
      · exact not_not.mp (hgr j hij hjn)
      · rw [hhi x hx j (by omega), hhi y hy j (by omega)]
    refine ⟨i, hin, ?_, ?_, fun j hij _ => heq j hij⟩
    · by_contra hc
      have hxf : x.testBit i = false := by simpa using hc
      have hyt : y.testBit i = true := by
        cases h : y.testBit i <;> simp_all [P]
      have := Nat.lt_of_testBit i hxf hyt heq
      omega
    · by_contra hc
      have hyt : y.testBit i = true := by simpa using hc
      have hxf : x.testBit i = false := by
        cases h : x.testBit i <;> simp_all [P]
      have := Nat.lt_of_testBit i hxf hyt heq
      omega

/-! ### Additive shares over `𝔽₂` (Bool) -/

/-- Unmasked AND gadget: `c0 = a0b0 ⊕ (a1 ∧ b0)` (Alice), `c1 = a1b1 ⊕ (a0 ∧ b1)` (Bob). -/
def andC0 (a0 a1 b0 : Bool) : Bool := xor (a0 && b0) (a1 && b0)
def andC1 (a0 a1 b1 : Bool) : Bool := xor (a1 && b1) (a0 && b1)

/-- correctness of the gadget: shares XOR to `a ∧ b` -/
theorem and_gadget_correct (a0 a1 b0 b1 : Bool) :
    xor (andC0 a0 a1 b0) (andC1 a0 a1 b1) = ((xor a0 a1) && (xor b0 b1)) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl

/-- **The unmasked gadget leaks.**  Alice's OT output `a1 ∧ b0` is not masked; with `b0 = 1` it is
Bob's share `a1` itself, so Alice's view depends on Bob's share, even if the OT is secure. -/
theorem and_gadget_leaks : ∃ b0 : Bool, (true && b0) ≠ (false && b0) := ⟨true, by decide⟩

/-! ### Masked AND gadget (GMW)

Bob (knows `a₁`) picks a fresh bit `r` and acts as OT sender with messages `(r, r ⊕ a₁)`;
Alice queries with `b₀` and obtains `oA = r ⊕ (a₁ ∧ b₀)`.  Symmetrically Alice picks `r'`,
sends `(r', r' ⊕ a₀)`, Bob queries `b₁` and obtains `oB = r' ⊕ (a₀ ∧ b₁)`.
Shares: `c₀ = (a₀ ∧ b₀) ⊕ oA ⊕ r'`, `c₁ = (a₁ ∧ b₁) ⊕ oB ⊕ r`. -/

def andMasked0 (a0 b0 oA r' : Bool) : Bool := xor (xor (a0 && b0) oA) r'
def andMasked1 (a1 b1 oB r : Bool) : Bool := xor (xor (a1 && b1) oB) r

theorem and_masked_correct (a0 a1 b0 b1 r r' : Bool) :
    xor (andMasked0 a0 b0 (xor r (a1 && b0)) r') (andMasked1 a1 b1 (xor r' (a0 && b1)) r)
      = ((xor a0 a1) && (xor b0 b1)) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases r <;> cases r' <;> rfl

/-- Alice's OT output is a one-time-padded bit: for every value `v` and every `(a₁, b₀)` exactly
one mask `r` produces it, so its distribution (uniform `r`) does not depend on Bob's share `a₁`. -/
theorem and_masked_hides (a1 b0 v r : Bool) : xor r (a1 && b0) = v ↔ r = xor v (a1 && b0) := by
  cases a1 <;> cases b0 <;> cases v <;> cases r <;> decide

/-! ### `f = g ∨ g'` for the embedded-XOR function (Remark 5, Appendix D) -/

def xorFn (i j : ℕ) : Bool := decide (i ≠ j)
def gtB (i j : ℕ) : Bool := decide (j < i)

theorem xorFn_eq_or (i j : ℕ) : xorFn i j = (gtB i j || gtB j i) := by
  unfold xorFn gtB; by_cases h : i = j <;> simp [h] <;> omega

/-- the pair `(g(i,j), g(j,i))` opened by a "two comparisons then OR" construction is **not** a
function of `f(i,j)`: it additionally reveals the order of `i` and `j`.  (The paper therefore
computes `f` inside the share-generation functionality.) -/
theorem or_construction_leaks_order :
    xorFn 3 1 = xorFn 1 3 ∧ (gtB 3 1, gtB 1 3) ≠ (gtB 1 3, gtB 3 1) := by decide

/-! ### Garbage-input checks (Algorithm 4)

A garbage value lies below the domain (`σ = false`, `s < z₁`) or above it (`σ = true`, `s > z_N`);
the round's output `f(s, z) = [s > z]` is then fixed by the side, whatever the other party's real
input `z ∈ [z₁, z_N]` is, so the receiver knows it in advance. -/

def GarbageOK (z1 zN s : ℕ) (σ : Bool) : Prop := if σ then zN < s else s < z1
def expectedGarbageOut (σ : Bool) : ℕ := if σ then 1 else 0

/-- `P1`'s garbage input against `P2`'s real input `zj ∈ [z₁, z_N]`: `[s > zj]` is the side bit. -/
theorem p1_garbage_check (z1 zN zj s : ℕ) (σ : Bool) (h1 : z1 ≤ zj) (h2 : zj ≤ zN)
    (hs : GarbageOK z1 zN s σ) : (if zj < s then 1 else 0) = expectedGarbageOut σ := by
  unfold GarbageOK at hs; unfold expectedGarbageOut; cases σ <;> simp at hs ⊢ <;> omega

/-- `P2`'s garbage input against `P1`'s real input `zi`: `[zi > s]` is the complement of the side bit. -/
theorem p2_garbage_check (z1 zN zi s : ℕ) (σ : Bool) (h1 : z1 ≤ zi) (h2 : zi ≤ zN)
    (hs : GarbageOK z1 zN s σ) : (if s < zi then 1 else 0) = 1 - expectedGarbageOut σ := by
  unfold GarbageOK at hs; unfold expectedGarbageOut; cases σ <;> simp at hs ⊢ <;> omega

end QMPC
