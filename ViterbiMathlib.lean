module

public import Viterbi
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

namespace Viterbi
open scoped NNReal BigOperators

variable {S : Type*} [Fintype S]

private theorem mul_pos_iff_of_nnreal {a b : ℝ≥0} : 0 < a * b ↔ 0 < a ∧ 0 < b := by
  simp only [pos_iff_ne_zero, mul_ne_zero_iff]

theorem positiveWalk_iff_matrix_pow_pos [DecidableEq S] (P : Matrix S S ℝ≥0)
    (n : ℕ) (x z : S) : PositiveWalk P x n z ↔ 0 < (P ^ n) x z := by
  induction n generalizing z with
  | zero => by_cases h : x = z <;> simp [PositiveWalk, h, eq_comm]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ => bot_le)]
    simp only [PositiveWalk, Finset.mem_univ, true_and, mul_pos_iff_of_nnreal, ih]

omit [Fintype S] in
theorem convex_winningWeights (C : S → S → ℝ≥0) (E : Set S) (x : S) :
    Convex ℝ≥0 (winningWeights C E x) := by
  intro p hp q hq a b _ _ _ z hz u
  change (a * p u + b * q u) * C u z ≤ (a * p x + b * q x) * C x z
  simp only [add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_right (hp z hz u) a) (mul_le_mul_right (hq z hz u) b)

theorem isOpen_strictWinningWeights (C : S → S → ℝ≥0) (E : Set S) (x : S) :
    IsOpen (strictWinningWeights C E x) := by
  have he : strictWinningWeights C E x =
      ⋂ (z : E) (u : {s : S // s ≠ x}),
        {p | p u.1 * C u.1 z.1 < p x * C x z.1} := by
    ext p
    simp [strictWinningWeights]
  rw [he]
  refine isOpen_iInter_of_finite fun z => isOpen_iInter_of_finite fun u => ?_
  exact isOpen_lt ((continuous_apply u.1).mul continuous_const)
    ((continuous_apply x).mul continuous_const)

/-- If the candidate reaches the endpoint set, the relative interior in the
probability simplex contains a full-support prior. -/
theorem exists_interior_winningPrior (C : S → S → ℝ≥0) (E : Set S) (x : S)
    (hc : ∀ z ∈ E, 0 < C x z) :
    ∃ p : {p : S → ℝ≥0 // ∑ u, p u = 1},
      p ∈ interior {p : {p : S → ℝ≥0 // ∑ u, p u = 1} | p.1 ∈ winningWeights C E x}
        ∧ ∀ u, 0 < p.1 u := by
  obtain ⟨p, hp, ht, hpos⟩ := exists_strictWinningPrior C E x hc
  refine ⟨⟨p, ht⟩, ?_, hpos⟩
  let U : Set {p : S → ℝ≥0 // ∑ u, p u = 1} :=
    Subtype.val ⁻¹' strictWinningWeights C E x
  have hopen : IsOpen U := (isOpen_strictWinningWeights C E x).preimage continuous_subtype_val
  apply interior_maximal (t := U) _ hopen hp
  intro q hq z hz u
  by_cases hu : u = x
  · subst u
    exact le_rfl
  · exact (hq z hz u hu).le


end Viterbi
