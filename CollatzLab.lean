import Mathlib

/-!
# Collatz AI Lab — checkpoint after round 3 (2026-12-01)

STATUS: Lean 4 source draft. The environment used to write this file has no
Lean/Lake installation. The proof scripts below have NOT been kernel checked.
No unproved research result is installed as an axiom or as a theorem with
an admitted proof. Research statements at the end are definitions of Prop,
not proofs. See ResearchCheckpoint.md for the detailed proof outlines,
corrections, dependencies and references, and Round4Tasks.md for the prompts.

Conventions: T is shortcut Collatz; odd runs are specified by an exact
integer relation and oddness, making each d the exact valuation of 3n+1.
Q is the multiplicative coefficient, never the actual orbit value.
-/

open scoped BigOperators

namespace CollatzLab

def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def run (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => shortcut (run n k)

@[simp] theorem shortcut_one : shortcut 1 = 2 := by decide
@[simp] theorem shortcut_two : shortcut 2 = 1 := by decide

theorem shortcut_pos (n : ℕ) (hn : 0 < n) : 0 < shortcut n := by
  unfold shortcut
  split <;> omega

theorem run_pos (n k : ℕ) (hn : 0 < n) : 0 < run n k := by
  induction k with
  | zero => exact hn
  | succ k ih => exact shortcut_pos (run n k) ih

theorem run_add (n a b : ℕ) : run n (a + b) = run (run n a) b := by
  induction b with
  | zero => simp [run]
  | succ b ih => simp only [Nat.add_succ, run, ih]

theorem even_descent (n : ℕ) (hn : 1 < n) (he : n % 2 = 0) :
    shortcut n < n := by
  simp only [shortcut, he, if_true]
  omega

def CollatzConjecture : Prop := ∀ n : ℕ, 0 < n → ∃ k : ℕ, run n k = 1

def UniversalDescent : Prop := ∀ n : ℕ, 1 < n → ∃ k : ℕ, run n k < n

/-- Descending below every initial value > 1 is equivalent to Collatz. -/
theorem collatz_iff_descent : CollatzConjecture ↔ UniversalDescent := by
  constructor
  · intro hc n hn
    obtain ⟨k, hk⟩ := hc n (by omega)
    exact ⟨k, by omega⟩
  · intro hd n
    apply Nat.strong_induction_on n
    intro m ih hm
    by_cases h1 : m = 1
    · exact ⟨0, h1⟩
    · obtain ⟨k, hk⟩ := hd m (by omega)
      obtain ⟨l, hl⟩ := ih (run m k) hk (run_pos m k hm)
      exact ⟨k + l, (run_add m k l).trans hl⟩

/-- Exact accelerated odd-to-odd orbit; d j is a positive exponent. -/
def ValidOddRun (n d : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, 0 < n j ∧ n j % 2 = 1 ∧ 0 < d j ∧
    2 ^ d j * n (j + 1) = 3 * n j + 1

def V (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => V d r + d r

def correction (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => 3 * correction d r + 2 ^ V d r

noncomputable def Q (d : ℕ → ℕ) (r : ℕ) : ℝ :=
  (3 : ℝ) ^ r / (2 : ℝ) ^ V d r

theorem V_ge_steps {n d : ℕ → ℕ} (h : ValidOddRun n d) (r : ℕ) :
    r ≤ V d r := by
  induction r with
  | zero => simp [V]
  | succ r ih =>
    have hd : 0 < d r := (h r).2.2.1
    simp only [V]
    omega

/-- Exact integer affine identity: no rounding or probabilistic assumption. -/
theorem odd_affine {n d : ℕ → ℕ} (h : ValidOddRun n d) (r : ℕ) :
    2 ^ V d r * n r = 3 ^ r * n 0 + correction d r := by
  induction r with
  | zero => simp [V, correction]
  | succ r ih =>
    have hs := (h r).2.2.2
    calc
      2 ^ V d (r + 1) * n (r + 1) =
          2 ^ V d r * (2 ^ d r * n (r + 1)) := by
            simp only [V, pow_add]
            ring
      _ = 2 ^ V d r * (3 * n r + 1) := by rw [hs]
      _ = 3 * (2 ^ V d r * n r) + 2 ^ V d r := by ring
      _ = 3 ^ (r + 1) * n 0 + correction d (r + 1) := by
        rw [ih]
        simp only [correction, pow_succ]
        ring

theorem correction_pos (d : ℕ → ℕ) (r : ℕ) :
    0 < correction d (r + 1) := by
  simp only [correction]
  positivity

/-- A positive cycle has strictly contracting pure multiplier over one lap. -/
theorem cycle_power_gap {n d : ℕ → ℕ} (h : ValidOddRun n d)
    (r : ℕ) (hc : n (r + 1) = n 0) :
    3 ^ (r + 1) < 2 ^ V d (r + 1) := by
  have he := odd_affine h (r + 1)
  rw [hc] at he
  have hp := correction_pos d r
  by_contra hn
  have hle : 2 ^ V d (r + 1) ≤ 3 ^ (r + 1) := by omega
  have hm := Nat.mul_le_mul_right (n 0) hle
  omega

/-- Equal affine coefficients and constants give an exact difference identity.
This is the algebraic core of same-parity-pattern separation. -/
theorem affine_difference (u v x y a b c : ℤ)
    (hu : b * x = a * u + c) (hv : b * y = a * v + c) :
    b * (x - y) = a * (u - v) := by
  calc
    b * (x - y) = b * x - b * y := by ring
    _ = (a * u + c) - (a * v + c) := by rw [hu, hv]
    _ = a * (u - v) := by ring

/-- Algebraic identity for composing two affine blocks. -/
theorem affine_compose (x y z a b c e f g : ℤ)
    (h₁ : b * y = a * x + c) (h₂ : f * z = e * y + g) :
    (b * f) * z = (e * a) * x + (e * c + b * g) := by
  calc
    (b * f) * z = b * (f * z) := by ring
    _ = b * (e * y + g) := by rw [h₂]
    _ = e * (b * y) + b * g := by ring
    _ = e * (a * x + c) + b * g := by rw [h₁]
    _ = (e * a) * x + (e * c + b * g) := by ring

/-! Research catalogue: formal STATEMENTS, not established Lean theorems. -/

noncomputable def alpha : ℝ := Real.log 3 / Real.log 2
noncomputable def p : ℝ := Real.log 2 / Real.log 3
noncomputable def H2 (x : ℝ) : ℝ :=
  -(x * Real.log x + (1-x) * Real.log (1-x)) / Real.log 2
noncomputable def beta : ℝ := H2 p
noncomputable def eta : ℝ := Real.log 2 / Real.log alpha
noncomputable def kappa : ℝ := (3 / 2 : ℝ) * alpha - 1

def ForwardInjective (O : Set ℕ) : Prop :=
  (∀ n ∈ O, 0 < n ∧ shortcut n ∈ O) ∧ Set.InjOn shortcut O

noncomputable def intervalCount (O : Set ℕ) (u X : ℕ) : ℕ := by
  classical
  exact ((Finset.range X).filter (fun i => u+i ∈ O)).card

/-- Round 2/3 local compression, with absolute constant; paper proof only. -/
noncomputable def LocalSparsityTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (O : Set ℕ), ForwardInjective O →
    ∀ u X : ℕ, 0 < u → 0 < X →
      (intervalCount O u X : ℝ) ≤
        C * Real.rpow (X : ℝ) beta /
          Real.rpow (Real.log (2 * (X : ℝ))) (3 / 2 : ℝ)

def Diverges (n : ℕ → ℕ) : Prop :=
  ∀ M : ℕ, ∃ J : ℕ, ∀ j ≥ J, M ≤ n j

/-- Future minima, in the accelerated orbit. -/
def FutureMinimum (n : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ j : ℕ, n t ≤ n (t + j)

/-- A candidate coefficient-stopping condition for a shortcut run. -/
def oddCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCount n k + run n k % 2

def CoeffSurvives (n K : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ K → 2 ^ j ≤ 3 ^ oddCount n j

/-- Round 3: strict exponent improvement depends on external counting bound. -/
noncomputable def PowerSparsityTarget : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < beta ∧ 0 < C ∧
    ∀ (O : Set ℕ), ForwardInjective O → ∀ X : ℕ, 0 < X →
      (intervalCount O 1 X : ℝ) ≤ C * Real.rpow (X : ℝ) (beta-δ)

/-- Round 3 upper bound for Q; informal proof by runs of d = 1. -/
noncomputable def QUpperTarget : Prop :=
  ∀ n d : ℕ → ℕ, ValidOddRun n d → ∃ C : ℝ, 0 < C ∧
    ∀ r : ℕ, Q d r ≤ C * (3/2 : ℝ)^r /
      Real.rpow ((r : ℝ)+1) eta

/-- Round 4 goal. This is OPEN, not a theorem of this file. -/
noncomputable def PolylogStoppingTarget : Prop :=
  ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∃ X₀ : ℕ,
    ∀ n : ℕ, X₀ ≤ n → ∃ k : ℕ, 1 ≤ k ∧
      (k : ℝ) ≤ C * Real.rpow (Real.log (2*(n : ℝ))) B ∧
      3 ^ oddCount n k < 2 ^ k

/-- No proof of either exclusion is claimed. -/
def NoDivergentOddOrbit : Prop :=
  ∀ n d : ℕ → ℕ, ValidOddRun n d → ¬ Diverges n

def NoNontrivialOddCycle : Prop :=
  ∀ n d : ℕ → ℕ, ValidOddRun n d → ∀ r : ℕ,
    0 < r → n r = n 0 → n 0 = 1

/-! Additional research statements from rounds 1–3. All are propositions
whose proofs remain to be formalized; none is an assumption in this file. -/

noncomputable def CycleGapTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ → ℕ) (K M : ℕ),
    ValidOddRun n d → 0 < K → 0 < M → n K = n 0 →
    Function.Injective (fun i : Fin K => n i.val) →
    (∀ j < K, M ≤ n j) →
    0 < (V d K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ∧
    (V d K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≤
      C * Real.rpow (M : ℝ) (beta-1) /
        Real.rpow (Real.log (2 * (M : ℝ))) (3/2 : ℝ)

noncomputable def CriticalSummabilityTarget : Prop :=
  ∀ n d : ℕ → ℕ, ValidOddRun n d → Diverges n →
    ∀ g : ℝ, g < 1/2 →
      Summable (fun j : ℕ => Real.rpow (Real.log (2 * (n j : ℝ))) g /
        Real.rpow (n j : ℝ) beta)

noncomputable def QDichotomyTarget : Prop :=
  ∀ n d : ℕ → ℕ, ValidOddRun n d →
    ((∀ B : ℝ, ∃ R : ℕ, ∀ r ≥ R, B ≤ Q d r) ↔ Diverges n)

def bit (n i : ℕ) : ℕ := (n / 2 ^ i) % 2

/-- Carry INTO bit i in n + 2*n; carry out of bit i is carryIn n (i+1). -/
def carryIn (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (bit n i + (if i = 0 then 0 else bit n (i-1)) + carryIn n i) / 2

/-- The upper bound n+2 on the bit index is deliberately loose. -/
def W3 (n : ℕ) : ℕ :=
  ∑ i in Finset.range (n+2), 2 ^ i * carryIn n (i+1)

def Wtotal (n d : ℕ) : ℕ := W3 n + (2^d-1)

noncomputable def H (n : ℕ) : ℝ :=
  Real.log (n : ℝ) / Real.log 2 -
    (∑ i in Finset.range (n+2), (i : ℝ) * (bit n i : ℝ) * (2 : ℝ)^i) / (n : ℝ)

noncomputable def CarryBalanceTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ → ℕ) (t r M : ℕ),
    ValidOddRun n d → Diverges n → 0 < M →
    (∀ j ≤ r, M ≤ n (t+j)) →
    |(∑ j in Finset.range r, ((W3 (n (t+j)) : ℝ) / (n (t+j) : ℝ) - kappa)) -
      (3/2 : ℝ) * (H (n t) - H (n (t+r)))| ≤
      C * Real.rpow (M : ℝ) (beta-1) / Real.sqrt (Real.log (2 * (M : ℝ)))

/-- Coefficient-stopping bound at future minima (Baker-type exponent). -/
noncomputable def FutureMinStoppingTarget : Prop :=
  ∃ c g : ℝ, 0 < c ∧ 0 < g ∧ ∀ n : ℕ,
    0 < n → (∀ j : ℕ, n ≤ run n j) →
    ∀ K : ℕ, (K : ℝ) ≤ c * Real.rpow (n : ℝ) g → CoeffSurvives n K

/-- External Nashida-type estimate, NOT imported as a theorem. -/
noncomputable def ExternalSurvivorBound (eps : ℝ) : Prop := by
  classical
  exact ∃ K₀ : ℕ, ∀ K ≥ K₀,
    ∀ X : ℕ, (X : ℝ) ≤ Real.rpow 2 ((3/5 : ℝ) * (K : ℝ)) →
      (((Finset.Icc 1 X).filter (fun n =>
        ∀ j ∈ Finset.Icc 1 K, 2^j ≤ 3^oddCount n j)).card : ℝ) ≤
        Real.rpow 2 (((3/5 : ℝ) * beta - eps) * (K : ℝ))

#print axioms collatz_iff_descent
#print axioms odd_affine
#print axioms cycle_power_gap
#print axioms affine_difference
#print axioms affine_compose

end CollatzLab
