/-
  EpistemicResilience.lean
  Formally verified internal algebraic invariants for a strictly defensive,
  abstract discrete-time epistemic-resilience model.

  SCOPE DISCLAIMER:
  This module verifies INTERNAL mathematical and logical invariants of an
  abstract discrete-time model using exact natural-number arithmetic.
  It does NOT establish empirical political, sociological, psychological,
  or cryptographic validity.

  Author: Hyeon-Geun Oh (오현근)
  Affiliation: Department of Cadastral Science, Cheongju University
  ORCID: https://orcid.org/0009-0007-6327-2520
  License: MIT
-/

namespace EpistemicResilience

/-- Abstract parameters for the defensive epistemic-resilience transition model.
    All quantities are nonnegative integers scaled by `S` (e.g., `S = 1000`
    represents the normalized interval `[0, 1]` in millesimals). -/
structure Params where
  /-- Upper bound of the vulnerability/belief state space `[0, S]`. -/
  S : Nat
  /-- Network exposure / echo-chamber amplification pressure. -/
  exp : Nat
  /-- Affective threat / anxiety amplification pressure. -/
  anx : Nat
  /-- Official-response backfire / defensive reactance term. -/
  backfire : Nat
  /-- Institutional credibility and procedural legitimacy damping. -/
  cred : Nat
  /-- Falsifiability, critical thinking, and prebunking damping. -/
  fals : Nat
  deriving Repr, DecidableEq

/-- Total upward pressure on epistemic vulnerability. -/
def pressure (p : Params) : Nat :=
  p.exp + p.anx + p.backfire

/-- Total defensive damping against closed-loop belief entrenchment. -/
def damping (p : Params) : Nat :=
  p.cred + p.fals

/-- The Epistemic Resilience Condition: defensive damping covers all pressure. -/
def resilient (p : Params) : Prop :=
  pressure p ≤ damping p

/-- Strict Epistemic Resilience Condition: defensive damping strictly exceeds pressure. -/
def strictlyResilient (p : Params) : Prop :=
  pressure p < damping p

/-- Upper clamping operator onto `[0, S]`. -/
def clamp (S x : Nat) : Nat :=
  min S x

/-- One discrete-time transition of the vulnerability/closed-loop belief state.
    Truncated `Nat` subtraction enforces exact lower clamping at `0`, while
    `clamp p.S` enforces upper clamping at `p.S`. -/
def step (p : Params) (b : Nat) : Nat :=
  clamp p.S ((b + pressure p) - damping p)

/-- Iterated trajectory starting from `b0` after `t` discrete steps. -/
def traj (p : Params) (b0 : Nat) : Nat → Nat
  | 0 => b0
  | t + 1 => step p (traj p b0 t)

/-- A defensive policy intervention that increases credibility/falsifiability
    and reduces reactance/backfire through procedural neutrality. -/
def dominates (p_def p_base : Params) : Prop :=
  p_def.S = p_base.S ∧
  pressure p_def ≤ pressure p_base ∧
  damping p_base ≤ damping p_def

/-! ### Core Invariants -/

/-- 1. Single-step upper bound invariant. -/
theorem step_bounded (p : Params) (b : Nat) :
    step p b ≤ p.S := by
  unfold step clamp
  exact Nat.min_le_left p.S _

/-- 2. Trajectory boundedness: if `b0 ≤ S`, then `b_t ≤ S` for all `t`. -/
theorem traj_bounded (p : Params) (b0 : Nat) (h0 : b0 ≤ p.S) :
    ∀ t : Nat, traj p b0 t ≤ p.S
  | 0 => h0
  | t + 1 => by
      simp only [traj]
      exact step_bounded p (traj p b0 t)

/-- 3. Single-step monotonicity in vulnerability state. -/
theorem step_mono_state (p : Params) {b1 b2 : Nat} (h : b1 ≤ b2) :
    step p b1 ≤ step p b2 := by
  unfold step clamp
  omega

/-- 4. Trajectory monotonicity in initial vulnerability state. -/
theorem traj_mono_state (p : Params) {b1 b2 : Nat} (h : b1 ≤ b2) :
    ∀ t : Nat, traj p b1 t ≤ traj p b2 t
  | 0 => h
  | t + 1 => by
      simp only [traj]
      exact step_mono_state p (traj_mono_state p h t)

/-- 5. Single-step anti-monotonicity in defensive damping (credibility + falsifiability). -/
theorem step_anti_damping (p1 p2 : Params)
    (hS : p1.S = p2.S)
    (hP : pressure p1 = pressure p2)
    (hD : damping p1 ≤ damping p2)
    (b : Nat) :
    step p2 b ≤ step p1 b := by
  unfold step clamp
  rw [hS, hP]
  omega

/-- 6. Single-step monotonicity in upward pressure (exposure + anxiety + backfire). -/
theorem step_mono_pressure (p1 p2 : Params)
    (hS : p1.S = p2.S)
    (hD : damping p1 = damping p2)
    (hP : pressure p1 ≤ pressure p2)
    (b : Nat) :
    step p1 b ≤ step p2 b := by
  unfold step clamp
  rw [hS, hD]
  omega

/-- 7. Backfire non-improvement: adding nonzero official-response reactance
    can never reduce epistemic vulnerability relative to a procedurally neutral
    response (`backfire = 0`). -/
theorem backfire_never_improves (p : Params) (b : Nat) :
    step { p with backfire := 0 } b ≤ step p b := by
  simp only [step, clamp, pressure, damping]
  omega

/-- 8. Single-step resilience contraction: under the Epistemic Resilience Condition,
    vulnerability never increases. -/
theorem step_le_self_of_resilient (p : Params) (hRes : resilient p) (b : Nat) :
    step p b ≤ b := by
  unfold resilient at hRes
  unfold step clamp
  omega

/-- 9. Safe-zone invariance: under the Epistemic Resilience Condition, any
    trajectory starting at or below threshold `τ` remains at or below `τ`
    for all future times `t`. -/
theorem safe_invariance (p : Params) (hRes : resilient p)
    (b0 τ : Nat) (h0 : b0 ≤ τ) :
    ∀ t : Nat, traj p b0 t ≤ τ
  | 0 => h0
  | t + 1 => by
      simp only [traj]
      exact Nat.le_trans (step_le_self_of_resilient p hRes (traj p b0 t))
        (safe_invariance p hRes b0 τ h0 t)

/-- 10. Monotone non-increasing recovery under the Epistemic Resilience Condition. -/
theorem traj_nonincreasing_of_resilient (p : Params) (hRes : resilient p) (b0 : Nat) :
    ∀ t : Nat, traj p b0 (t + 1) ≤ traj p b0 t
  | t => by
      simp only [traj]
      exact step_le_self_of_resilient p hRes (traj p b0 t)

/-- 11. Strict one-step decrease under strict resilience when `b > 0`. -/
theorem step_lt_self_of_strict (p : Params) (hStrict : strictlyResilient p)
    {b : Nat} (hb : 0 < b) :
    step p b < b := by
  unfold strictlyResilient at hStrict
  unfold step clamp
  omega

/-- 12. Bound after `t` steps under strict resilience. -/
theorem traj_le_sub_of_strict (p : Params) (hStrict : strictlyResilient p) (b0 : Nat) :
    ∀ t : Nat, traj p b0 t ≤ b0 - t
  | 0 => by simp [traj]
  | t + 1 => by
      have ih := traj_le_sub_of_strict p hStrict b0 t
      simp only [traj]
      have hsub : step p (traj p b0 t) ≤ traj p b0 t - 1 := by
        unfold strictlyResilient at hStrict
        unfold step clamp
        omega
      omega

/-- 13. Finite-time absorption at zero under strict resilience. -/
theorem traj_reaches_zero_of_strict (p : Params) (hStrict : strictlyResilient p) (b0 : Nat) :
    traj p b0 b0 = 0 := by
  have h := traj_le_sub_of_strict p hStrict b0 b0
  omega

/-- 14. Single-step defensive policy dominance. -/
theorem step_dominance {p_def p_base : Params} (hDom : dominates p_def p_base)
    {b1 b2 : Nat} (hb : b1 ≤ b2) :
    step p_def b1 ≤ step p_base b2 := by
  rcases hDom with ⟨hS, hP, hD⟩
  unfold step clamp
  rw [hS]
  omega

/-- 15. Trajectory defensive policy dominance: a stronger defensive posture
    pointwise dominates the baseline trajectory for all time steps `t`. -/
theorem traj_dominance {p_def p_base : Params} (hDom : dominates p_def p_base)
    {b1 b2 : Nat} (hb : b1 ≤ b2) :
    ∀ t : Nat, traj p_def b1 t ≤ traj p_base b2 t
  | 0 => hb
  | t + 1 => by
      simp only [traj]
      exact step_dominance hDom (traj_dominance hDom hb t)

/-- Concrete sanity check on a synthetic parameter profile (`S = 1000`). -/
def exampleNeutral : Params :=
  { S := 1000, exp := 40, anx := 25, backfire := 0, cred := 45, fals := 35 }

theorem exampleNeutral_strict : strictlyResilient exampleNeutral := by
  unfold strictlyResilient pressure damping exampleNeutral
  decide

theorem exampleNeutral_zero_after_400 : traj exampleNeutral 400 400 = 0 :=
  traj_reaches_zero_of_strict exampleNeutral exampleNeutral_strict 400

end EpistemicResilience

-- Axiom audit: verify zero `sorryAx` and zero custom axioms.
#print axioms EpistemicResilience.traj_bounded
#print axioms EpistemicResilience.traj_mono_state
#print axioms EpistemicResilience.backfire_never_improves
#print axioms EpistemicResilience.safe_invariance
#print axioms EpistemicResilience.traj_reaches_zero_of_strict
#print axioms EpistemicResilience.traj_dominance
