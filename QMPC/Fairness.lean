import Mathlib.Tactic.Ring

/-!
# Fairness of the locked-message millionaires' protocol (paper: Proposition 2, Remark 1)

Rounds `1..N`.  In each round `P2` sends first, then `P1`.
`P1` (index `i`) learns its output when `P2`'s round-`i` message arrives,
`P2` (index `j`) learns its output when `P1`'s round-`j` message arrives.
`a ∈ [1, N+1]` is the round in which the corrupt party withholds its message
(`a = N+1`: no abort).  Honest default outputs: `P1` outputs `f(x_i, y_{max(l-1,1)})` if `l ≤ i` (`realOut1`);
`P2` outputs `0` if `l ≤ j` (`realOut2`).  The naive rule "`P1` outputs `1`" (`naiveOut1`)
is shown not to be simulatable.

The *standard* complete-fairness ideal world is used: the corrupt party submits one
input `x' ∈ [1,N]`, both parties receive `f(x', ·)`; nothing else.
-/
namespace QMPC

def gt (i j : ℕ) : ℕ := if j < i then 1 else 0

/-! ### Corrupt P1: strategy = (input index `i'`, abort round `a`); honest P2 has `j`.

A forged round-`a` message is rejected by the MAC except with probability `≤ 2^-κ`
(`Auth.lean`) and is then treated exactly like an abort in round `a`, so `a` covers both. -/

/-- real output of honest P2 (default `0`). -/
def realOut2 (i' j a : ℕ) : ℕ := if a ≤ j then 0 else gt i' j
/-- real view of corrupt P1: it learns its output iff it received round `i'`. -/
def realView1 (i' j a : ℕ) : Option ℕ := if i' ≤ a then some (gt i' j) else none
/-- simulator's view given the ideal output `o` -/
def simView1 (i' a o : ℕ) : Option ℕ := if i' ≤ a then some o else none

/-- The simulator's ideal-world input for a corrupt `P1`.  It depends only on what the
simulator knows (`a`, `i'`), *not* on the honest input `j`. -/
def simInput1 (a i' : ℕ) : ℕ := min a i'

/-- The query is fixed by round `i'`: once `i' ≤ a` it equals `i'` (straight-line simulation). -/
theorem simInput1_online (a i' : ℕ) (h : i' ≤ a) : simInput1 a i' = i' := by
  simp [simInput1, h]

/-- **Proposition 2, corrupt `P1`**: one simulator input works for *every* honest input `j`. -/
theorem fair_corruptP1 (N i' a : ℕ) (hi : 1 ≤ i') (hiN : i' ≤ N) (ha : 1 ≤ a) :
    1 ≤ simInput1 a i' ∧ simInput1 a i' ≤ N ∧
      ∀ j, realView1 i' j a = simView1 i' a (gt (simInput1 a i') j) ∧
           realOut2 i' j a = gt (simInput1 a i') j := by
  refine ⟨by simp [simInput1]; omega, by simp [simInput1]; omega, fun j => ⟨?_, ?_⟩⟩
  · simp only [realView1, simView1, simInput1, min_def, gt]; split_ifs <;> first | rfl | omega
  · simp only [realOut2, gt, simInput1, min_def]; split_ifs <;> omega

/-! ### Corrupt P2: strategy = (input `j'`, abort round `a`); honest P1 has `i`. -/

/-- Naive default: `P1` outputs `1` if `P2` aborts in a round `a ≤ i`. -/
def naiveOut1 (i j' a : ℕ) : ℕ := if a ≤ i then 1 else gt i j'
/-- corrupt P2 receives its output iff P2 sent round `j'` and P1 answered. -/
def realView2 (i j' a : ℕ) : Option ℕ := if j' < a then some (gt i j') else none
def simView2 (j' a o : ℕ) : Option ℕ := if j' < a then some o else none

/-- **Remark 1: the naive default is not simulatable.**
`i = 1`, `P2` aborts immediately (`a = 1`): `P1` outputs `1`, but `f(x_1, y') = 0` for every valid `y'`. -/
theorem naive_default_not_simulatable (j' : ℕ) :
    naiveOut1 1 j' 1 = 1 ∧ ∀ y', 1 ≤ y' → gt 1 y' = 0 := by
  refine ⟨by simp [naiveOut1], fun y' hy => ?_⟩
  simp [gt]; omega

/-- Default of the protocol (the convention of Gordon–Hazay–Katz–Lindell): if `P2` aborts in
round `a ≤ i`, `P1` outputs `f(x_i, y_{max(a-1,1)})`. -/
def realOut1 (i j' a : ℕ) : ℕ := if a ≤ i then gt i (max (a - 1) 1) else gt i j'

/-- The simulator's ideal-world input for a corrupt `P2`; independent of the honest input `i`. -/
def simInput2 (a j' : ℕ) : ℕ := if j' < a then j' else max (a - 1) 1

theorem simInput2_online (a j' : ℕ) (h : j' < a) : simInput2 a j' = j' := by
  simp [simInput2, h]

/-- **Proposition 2, corrupt `P2`**: one simulator input works for every honest `i ∈ [1,N]`. -/
theorem fair_corruptP2 (N j' a : ℕ) (hj : 1 ≤ j') (hjN : j' ≤ N) (ha : 1 ≤ a) :
    1 ≤ simInput2 a j' ∧ simInput2 a j' ≤ N ∧
      ∀ i, 1 ≤ i → i ≤ N →
        realView2 i j' a = simView2 j' a (gt i (simInput2 a j')) ∧
        realOut1 i j' a = gt i (simInput2 a j') := by
  refine ⟨?_, ?_, fun i hi hiN => ⟨?_, ?_⟩⟩
  · simp only [simInput2]; split_ifs <;> omega
  · simp only [simInput2]; split_ifs <;> omega
  · simp only [realView2, simView2, simInput2]; split_ifs <;> simp_all
  · simp only [realOut1, gt, simInput2]; split_ifs <;> omega

/-- Correctness: with no abort (`a = N + 1`) both parties output `f(x_i, y_j)`. -/
theorem correct_no_abort (N i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) :
    realOut2 i j (N + 1) = gt i j ∧ realOut1 i j (N + 1) = gt i j := by
  simp only [realOut2, realOut1]; constructor <;> split_ifs <;> first | rfl | omega

end QMPC
