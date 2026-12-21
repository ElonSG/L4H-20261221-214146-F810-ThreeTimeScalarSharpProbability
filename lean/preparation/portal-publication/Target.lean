import Mathlib

open scoped Matrix

noncomputable def tt_optimalGuess (v : ℝ) : ℝ := (1 + Real.sqrt (1 - 4*v))^2 / 8

def wishpool_target_prop : Prop :=
(∀ x y b v : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ b → b ≤ 1 →
    0 ≤ v → v ≤ 1/4 → (4*v)^2 ≤ b^2*(1-x^2)*(1-y^2) →
    (1+x)*(2-b+b*y)/8 ≤ tt_optimalGuess v) ∧
  (∀ v : ℝ, 0 ≤ v → v ≤ 1/4 → ∃ x y b : ℝ,
    0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
    (4*v)^2 = b^2*(1-x^2)*(1-y^2) ∧
    (1+x)*(2-b+b*y)/8 = tt_optimalGuess v)
