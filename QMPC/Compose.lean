import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Sequential composition, abstract form (paper, Theorem 4)

State space `S` = joint (adversary ∪ honest) state *at the call to ρ*; `pre` runs `π^ρ` up to the call
(identical in `π` and `π^ρ`), `post` runs the rest.  `real`/`ideal` are the executions of `ρ` with
`A_ρ` and of the `f`-hybrid call with `S_ρ`.  `Rel` is the notion of "≡".

Hypotheses are explicit: (H1) security of ρ **for every joint state** produced by `pre`
(in the quantum setting: for quantum auxiliary inputs entangled with a reference system, as in
the paper's Definition 1), (H2) `Rel` is preserved by mixtures and post-composition.
-/
namespace QMPC
variable {I S Γ Ω : Type}

def Closed (Rel : ∀ {α : Type}, PMF α → PMF α → Prop) : Prop :=
  (∀ {α β : Type} (p q : PMF α) (k : α → PMF β), Rel p q → Rel (p.bind k) (q.bind k)) ∧
  (∀ {α β : Type} (p : PMF α) (k l : α → PMF β), (∀ a, Rel (k a) (l a)) → Rel (p.bind k) (p.bind l))

theorem composition (Rel : ∀ {α : Type}, PMF α → PMF α → Prop) (hc : Closed Rel)
    (pre : I → PMF S) (real ideal : S → PMF Γ) (post : Γ → PMF Ω)
    (hsec : ∀ s, Rel (real s) (ideal s)) (x : I) :
    Rel ((pre x).bind fun s => (real s).bind post) ((pre x).bind fun s => (ideal s).bind post) :=
  hc.2 _ _ _ fun s => hc.1 _ _ _ (hsec s)

/-- perfect equality is closed. -/
theorem eq_closed : Closed (fun {α} (p q : PMF α) => p = q) :=
  ⟨fun _ _ k h => by rw [h], fun p k l h => by
    have : k = l := funext h
    rw [this]⟩

theorem composition_perfect (pre : I → PMF S) (real ideal : S → PMF Γ) (post : Γ → PMF Ω)
    (hsec : real = ideal) (x : I) :
    (pre x).bind (fun s => (real s).bind post) = (pre x).bind (fun s => (ideal s).bind post) := by
  rw [hsec]

end QMPC
