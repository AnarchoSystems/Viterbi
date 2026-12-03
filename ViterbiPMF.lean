module

public import Viterbi
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

namespace Viterbi
open scoped BigOperators

variable {S : Type*} [Fintype S]

/-- Use mathlib probability mass functions for a discrete HMM. -/
def Model.ofPMF {O : Type*} (prior : PMF S) (transition : S → PMF S)
    (emission : S → PMF O) : Model S O where
  prior s := (prior s).toNNReal
  transition s z := (transition s z).toNNReal
  emission s o := (emission s o).toNNReal
  prior_total := by
    rw [← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_toNNReal_eq prior.apply_ne_top, prior.tsum_coe]
    rfl
  transition_total s := by
    rw [← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_toNNReal_eq (transition s).apply_ne_top,
      (transition s).tsum_coe]
    rfl

end Viterbi
