module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max

/-!
# Finite-state online Viterbi

This formalizes the deterministic core of the Viterbi and global Viterbi
chapters of Markus Pfeifer’s master’s thesis. A `Model` supplies the prior,
transition table, and emission likelihoods. The emission function can supply
pointwise density values.

* `Decoder.optimal_trace` proves ordinary Viterbi optimality.
* `Decoder.support_iff_filterMass_pos` identifies the thesis's `Ω⁺`.
* `Decoder.globalPrefix` specifies the online output and
  `Model.globalPrefix_correct` proves its stability under observation extensions.
* `criticalRatio_iff` and `fuses_of_criticalRatio_lt` give the critical
  inequalities. At equality the weak criterion gives an optimal origin,
  which the chosen traceback may resolve differently.
* `exists_strictWinningPrior` constructs a prior that strictly favors the
  candidate origin. `Model.exists_restart_prior` normalizes the Viterbi
  prediction before applying the next emission.

State times are zero-based. `Fuses i k x` means that all supported endpoints
at time `i+k` backtrack to `x` at time `i`. For `k > 0`, the thesis denotes
the corresponding fusion point by `i+1` and counts latency as `k-1`.

The decoder uses classical choice to specify a fixed maximizer. The
formalization concerns finite observation prefixes and their extensions.
-/

@[expose] public section

namespace Viterbi
open scoped NNReal BigOperators
noncomputable section
open Classical

/-- An observation-specialized model. The step at index `t` leads to time `t+1`. -/
structure Weights (S : Type*) where
  initial : S → ℝ≥0
  step : ℕ → S → S → ℝ≥0

/-- A finite-state HMM given its prior, transition table and emission likelihoods. -/
structure Model (S O : Type*) [Fintype S] where
  prior : S → ℝ≥0
  transition : S → S → ℝ≥0
  emission : S → O → ℝ≥0
  prior_total : ∑ s, prior s = 1
  transition_total : ∀ s, ∑ z, transition s z = 1

def Model.weights {S O : Type*} [Fintype S] (M : Model S O) (y : ℕ → O) : Weights S where
  initial s := M.prior s * M.emission s (y 0)
  step t s z := M.transition s z * M.emission z (y (t + 1))

universe u

/-- The states preceding a separately supplied endpoint, in reverse order. -/
def History (S : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => S × History S n

instance historyFintype {S : Type u} [Fintype S] : (n : ℕ) → Fintype (History S n)
  | 0 => inferInstanceAs (Fintype PUnit.{u+1})
  | n+1 =>
    letI : Fintype (History S n) := historyFintype n
    inferInstanceAs (Fintype (S × History S n))

variable {S : Type*}

def origin : (n : ℕ) → S → History S n → S
  | 0, z, _ => z
  | n + 1, _, h => origin n h.1 h.2

def pathScore (W : Weights S) : (n : ℕ) → S → History S n → ℝ≥0
  | 0, z, _ => W.initial z
  | n + 1, z, h => pathScore W n h.1 h.2 * W.step n h.1 z

/-- At each step choose a maximizing predecessor, with the choice fixed
independently of the final decoding horizon. -/
structure Decoder (W : Weights S) where
  score : ℕ → S → ℝ≥0
  back : ℕ → S → S
  score_zero : ∀ z, score 0 z = W.initial z
  score_succ : ∀ n z, score (n + 1) z = score n (back n z) * W.step n (back n z) z
  back_max : ∀ n z s, score n s * W.step n s z ≤ score (n + 1) z

section Finite
variable [Fintype S] [Nonempty S]
variable (W : Weights S)

theorem exists_best (f : S → ℝ≥0) : ∃ s, ∀ z, f z ≤ f s := by
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨s, fun z => hs z (Finset.mem_univ z)⟩

noncomputable def best (f : S → ℝ≥0) : S := Classical.choose (exists_best f)

theorem le_best (f : S → ℝ≥0) (s : S) : f s ≤ f (best f) :=
  Classical.choose_spec (exists_best f) s

noncomputable def viterbiScore : ℕ → S → ℝ≥0
  | 0 => W.initial
  | n + 1 => fun z =>
      let f := fun s => viterbiScore n s * W.step n s z
      f (best f)

noncomputable def decoder : Decoder W where
  score := viterbiScore W
  back n z := best (fun s => viterbiScore W n s * W.step n s z)
  score_zero _ := rfl
  score_succ _ _ := rfl
  back_max n z s := le_best (fun u => viterbiScore W n u * W.step n u z) s

end Finite

private theorem nnreal_mul_pos {a b : ℝ≥0} : 0 < a * b ↔ 0 < a ∧ 0 < b := by
  simp only [pos_iff_ne_zero, mul_ne_zero_iff]

namespace Decoder
variable {W : Weights S} (D : Decoder W)

def trace : (n : ℕ) → S → History S n
  | 0, _ => PUnit.unit
  | n + 1, z => (D.back n z, trace n (D.back n z))

theorem pathScore_trace (n : ℕ) (z : S) : pathScore W n z (D.trace n z) = D.score n z := by
  induction n generalizing z with
  | zero => exact (D.score_zero z).symm
  | succ n ih =>
    change pathScore W n (D.back n z) (D.trace n (D.back n z)) * W.step n (D.back n z) z = _
    rw [ih, D.score_succ]

theorem pathScore_le (n : ℕ) (z : S) (h : History S n) :
    pathScore W n z h ≤ D.score n z := by
  induction n generalizing z with
  | zero => exact (D.score_zero z).symm.le
  | succ n ih =>
    exact (mul_le_mul_left (ih h.1 h.2) _).trans (D.back_max n z h.1)

/-- Ordinary Viterbi optimality, including the maximization over endpoints. -/
theorem optimal_trace [Fintype S] [Nonempty S] (n : ℕ) (z : S) (h : History S n) :
    pathScore W n z h ≤ pathScore W n (best (D.score n)) (D.trace n (best (D.score n))) := by
  rw [D.pathScore_trace]
  exact (D.pathScore_le n z h).trans (le_best (D.score n) z)

def support (n : ℕ) : Set S := {z | 0 < D.score n z}

theorem mem_support (n : ℕ) (z : S) :
    z ∈ D.support n ↔ ∃ h, 0 < pathScore W n z h := by
  constructor
  · intro hz
    exact ⟨D.trace n z, by rwa [D.pathScore_trace]⟩
  · rintro ⟨h, hh⟩
    exact hh.trans_le (D.pathScore_le n z h)

/-- Backtrack from time `i+k` to time `i`. -/
def ancestor (i : ℕ) : ℕ → S → S
  | 0, z => z
  | k + 1, z => ancestor i k (D.back (i + k) z)

theorem ancestor_add (i k l : ℕ) (z : S) :
    D.ancestor i (k+l) z = D.ancestor i k (D.ancestor (i+k) l z) := by
  induction l generalizing z with
  | zero => rfl
  | succ l ih =>
    change D.ancestor i (k+l) (D.back (i+(k+l)) z) =
      D.ancestor i k (D.ancestor (i+k) l (D.back (i+k+l) z))
    rw [← Nat.add_assoc i k l, ih]

theorem ancestor_mem_support (i k : ℕ) (z : S) (hz : z ∈ D.support (i+k)) :
    D.ancestor i k z ∈ D.support i := by
  induction k generalizing z with
  | zero => exact hz
  | succ k ih =>
    apply ih
    change 0 < D.score (i+k) (D.back (i+k) z)
    change 0 < D.score (i+k+1) z at hz
    rw [D.score_succ] at hz
    exact ((nnreal_mul_pos).mp hz).1

theorem origin_trace (k : ℕ) (z : S) : origin k z (D.trace k z) = D.ancestor 0 k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    change origin k (D.back k z) (D.trace k (D.back k z)) =
      D.ancestor 0 k (D.back (0+k) z)
    rw [Nat.zero_add, ih]

/-- A fusion at state time `i` detected at time `i+k`. A supported endpoint
is required so that an impossible observation prefix cannot trigger a fusion. -/
def Fuses (i k : ℕ) (x : S) : Prop :=
  (D.support (i+k)).Nonempty ∧ ∀ z ∈ D.support (i+k), D.ancestor i k z = x

/-- Zero-based state time of the fusion point (the thesis uses the next backpointer's index). -/
def IsLatestFusion (n i : ℕ) : Prop :=
  (∃ k x, 0 < k ∧ i+k = n ∧ D.Fuses i k x) ∧
    ∀ j k x, 0 < k → j+k = n → D.Fuses j k x → j ≤ i

/-- Number of steps until the first detection. The thesis latency is this value minus one. -/
def IsDetectionDelay (i k : ℕ) (x : S) : Prop :=
  0 < k ∧ D.Fuses i k x ∧ ∀ l, 0 < l → D.Fuses i l x → k ≤ l

theorem fuses_later (i k l : ℕ) (x : S) (hf : D.Fuses i k x)
    (hs : (D.support (i+(k+l))).Nonempty) : D.Fuses i (k+l) x := by
  refine ⟨hs, fun z hz => ?_⟩
  rw [D.ancestor_add]
  exact hf.2 _ (D.ancestor_mem_support (i+k) l z (by simpa [Nat.add_assoc] using hz))

/-- All positive continuations commit to the same prefix at every earlier time,
including the path obtained by selecting a highest-scoring later endpoint. -/
theorem stable_prefix (j d k l : ℕ) (x z : S) (hf : D.Fuses (j+d) k x)
    (hz : z ∈ D.support (j+(d+(k+l)))) :
    D.ancestor j (d+(k+l)) z = D.ancestor j d x := by
  rw [D.ancestor_add]
  have hz' : z ∈ D.support (j+d+(k+l)) := by simpa [Nat.add_assoc] using hz
  rw [(D.fuses_later (j+d) k l x hf ⟨z, hz'⟩).2 z hz']

end Decoder

/-! ## Origin scores and critical inequalities -/

/-- Unit initial weight on one origin gives the best continuation weight from it. -/
noncomputable def continuation [Fintype S] [Nonempty S] (W : Weights S) (x : S) (n : ℕ) (z : S) : ℝ≥0 :=
  viterbiScore { W with initial := fun s => if s = x then 1 else 0 } n z


private theorem restricted_pathScore (W : Weights S) (x : S) (n : ℕ) (z : S)
    (h : History S n) :
    pathScore { W with initial := fun s => if s = x then 1 else 0 } n z h =
      if origin n z h = x then pathScore { W with initial := fun _ => 1 } n z h else 0 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [pathScore, origin, ih]
    split <;> simp_all

theorem pathScore_factor (W : Weights S) (n : ℕ) (z : S) (h : History S n) :
    pathScore W n z h =
      W.initial (origin n z h) * pathScore { W with initial := fun _ => 1 } n z h := by
  induction n generalizing z with
  | zero => simp [pathScore, origin]
  | succ n ih => simp only [pathScore, origin, ih, mul_assoc]

variable [Fintype S] [Nonempty S]

theorem pathScore_le_origin (W : Weights S) (n : ℕ) (z : S) (h : History S n) :
    pathScore W n z h ≤ W.initial (origin n z h) * continuation W (origin n z h) n z := by
  rw [pathScore_factor]
  apply mul_le_mul_right
  let R : Weights S := { W with initial := fun s => if s = origin n z h then 1 else 0 }
  have hb := (decoder R).pathScore_le n z h
  change pathScore _ n z h ≤ continuation W (origin n z h) n z at hb
  rwa [restricted_pathScore, ite_eq_left rfl] at hb

theorem exists_origin_optimum (W : Weights S) (x : S) (n : ℕ) (z : S)
    (hp : 0 < continuation W x n z) :
    ∃ h : History S n, origin n z h = x ∧ pathScore W n z h =
      W.initial x * continuation W x n z := by
  let R : Weights S := { W with initial := fun s => if s = x then 1 else 0 }
  let h := (decoder R).trace n z
  have he : pathScore R n z h = continuation W x n z := (decoder R).pathScore_trace n z
  change pathScore { W with initial := fun s => if s = x then 1 else 0 } n z h = _ at he
  rw [restricted_pathScore] at he
  split at he
  next hx => exact ⟨h, hx, by rw [pathScore_factor, hx, he]⟩
  next _ => exact (hp.ne he).elim

/-- The best joint score for a fixed origin and endpoint. -/
def originScore (W : Weights S) (n : ℕ) (x z : S) : ℝ≥0 :=
  W.initial x * continuation W x n z

def reachable (W : Weights S) (n : ℕ) (x : S) : Set S :=
  {z | 0 < originScore W n x z}

namespace Decoder
variable {W : Weights S} (D : Decoder W)

theorem originScore_le (n : ℕ) (x z : S) : originScore W n x z ≤ D.score n z := by
  by_cases hp : 0 < continuation W x n z
  · obtain ⟨h, _, hh⟩ := exists_origin_optimum W x n z hp
    simpa only [hh, originScore] using D.pathScore_le n z h
  · have hz : continuation W x n z = 0 := le_antisymm (le_of_not_gt hp) bot_le
    simp [originScore, hz]

theorem mem_reachable (n : ℕ) (x z : S) :
    z ∈ reachable W n x ↔ ∃ h, origin n z h = x ∧ 0 < pathScore W n z h := by
  constructor
  · intro hp
    change 0 < W.initial x * continuation W x n z at hp
    obtain ⟨h, hx, hw⟩ := exists_origin_optimum W x n z
      ((nnreal_mul_pos).mp hp).2
    exact ⟨h, hx, hw.symm ▸ hp⟩
  · rintro ⟨h, hh, hp⟩
    have hb := pathScore_le_origin W n z h
    rw [hh] at hb
    exact hp.trans_le hb

theorem support_iff_reachable (n : ℕ) (z : S) :
    z ∈ D.support n ↔ ∃ x, z ∈ reachable W n x := by
  constructor
  · intro hz
    obtain ⟨h, hh⟩ := (D.mem_support n z).mp hz
    exact ⟨origin n z h, (mem_reachable n _ _).mpr ⟨h, rfl, hh⟩⟩
  · rintro ⟨x, hx⟩
    exact (show 0 < originScore W n x z from hx).trans_le (D.originScore_le n x z)

/-- Weak dominance means that an optimum starting at `x` exists. -/
theorem optimal_origin_iff (n : ℕ) (x z : S) (hz : z ∈ D.support n) :
    (∃ h, origin n z h = x ∧ pathScore W n z h = D.score n z) ↔
      ∀ u, originScore W n u z ≤ originScore W n x z := by
  constructor
  · rintro ⟨h, hh, he⟩ u
    have hb := pathScore_le_origin W n z h
    rw [hh, he] at hb
    exact (D.originScore_le n u z).trans hb
  · intro hd
    let h := D.trace n z
    have hb : D.score n z ≤ originScore W n x z := by
      rw [← D.pathScore_trace n z]
      exact (pathScore_le_origin W n z h).trans (hd _)
    have hp : 0 < originScore W n x z := (show 0 < D.score n z from hz).trans_le hb
    obtain ⟨h', ho, hw⟩ := exists_origin_optimum W x n z ((nnreal_mul_pos).mp hp).2
    exact ⟨h', ho, hw.trans (le_antisymm (D.originScore_le n x z) hb)⟩

/-- Strict dominance forces the origin for every maximizing history. -/
theorem origin_eq_of_strict (n : ℕ) (x z : S)
    (hd : ∀ u, u ≠ x → originScore W n u z < originScore W n x z)
    (h : History S n) (hh : pathScore W n z h = D.score n z) : origin n z h = x := by
  by_contra hn
  have hb := pathScore_le_origin W n z h
  rw [hh] at hb
  exact (not_lt_of_ge hb) ((hd _ hn).trans_le (D.originScore_le n x z))

theorem fuses_of_strict (n : ℕ) (x : S) (hs : (D.support n).Nonempty)
    (hd : ∀ z ∈ D.support n, ∀ u, u ≠ x → originScore W n u z < originScore W n x z) :
    D.Fuses 0 n x := by
  refine ⟨by simpa using hs, fun z hz => ?_⟩
  rw [← D.origin_trace]
  exact D.origin_eq_of_strict n x z (hd z (by simpa using hz)) _ (D.pathScore_trace n z)

theorem reachable_eq_support_of_fuses (n : ℕ) (x : S) (hf : D.Fuses 0 n x) :
    reachable W n x = D.support n := by
  ext z
  constructor
  · exact fun hz => (show 0 < originScore W n x z from hz).trans_le (D.originScore_le n x z)
  · intro hz
    apply (mem_reachable n x z).mpr
    exact ⟨D.trace n z, (D.origin_trace n z).trans (hf.2 z (by simpa using hz)),
      by rwa [D.pathScore_trace]⟩

end Decoder

/-- The thesis's critical constant, with value zero for disjoint supports. -/
def criticalRatio (W : Weights S) (n : ℕ) (x u : S) : ℝ≥0 :=
  (Finset.univ.filter fun z => 0 < continuation W x n z).sup
    (fun z => continuation W u n z / continuation W x n z)

/-- The weak critical inequalities are exactly the condition that each endpoint
reachable from `x` has an optimal history starting at `x`. -/
theorem criticalRatio_iff {W : Weights S} (D : Decoder W) (n : ℕ) (x : S)
    (hx : 0 < W.initial x) :
    (∀ u, 0 < W.initial u → criticalRatio W n x u ≤ W.initial x / W.initial u) ↔
      ∀ z ∈ reachable W n x, ∃ h, origin n z h = x ∧ pathScore W n z h = D.score n z := by
  have hr (z : S) : z ∈ reachable W n x ↔ 0 < continuation W x n z := by
    change 0 < W.initial x * continuation W x n z ↔ _
    rw [nnreal_mul_pos]
    simp [hx]
  have ho (z : S) (hz : z ∈ reachable W n x) :
      (∃ h, origin n z h = x ∧ pathScore W n z h = D.score n z) ↔
        ∀ u, originScore W n u z ≤ originScore W n x z :=
    D.optimal_origin_iff n x z (show 0 < D.score n z from
      (show 0 < originScore W n x z from hz).trans_le (D.originScore_le n x z))
  constructor
  · intro hc z hz
    apply (ho z hz).mpr
    intro u
    by_cases hu : 0 < W.initial u
    · have hmem : z ∈ Finset.univ.filter (fun z => 0 < continuation W x n z) := by
        simp [(hr z).mp hz]
      have h := (Finset.sup_le_iff.mp (hc u hu)) z hmem
      have hh := (div_le_div_iff₀ ((hr z).mp hz) hu).mp h
      simpa only [originScore, mul_comm (W.initial u)] using hh
    · have hzero : W.initial u = 0 := le_antisymm (le_of_not_gt hu) bot_le
      simp [originScore, hzero]
  · intro hb u hu
    apply Finset.sup_le_iff.mpr
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    have hd := (ho z ((hr z).mpr hz')).mp (hb z ((hr z).mpr hz')) u
    apply (div_le_div_iff₀ hz' hu).mpr
    simpa only [originScore, mul_comm (W.initial u)] using hd

/-- The score-ratio and prior-ratio forms of a critical inequality coincide
when the rival prior and both initial emission likelihoods are positive. -/
theorem Model.criticalRatio_prior_iff {O : Type*} (M : Model S O) (y : ℕ → O)
    (n : ℕ) (x u : S) (hu : 0 < M.prior u)
    (hqx : 0 < M.emission x (y 0)) (hqu : 0 < M.emission u (y 0)) :
    criticalRatio (M.weights y) n x u ≤
        (M.weights y).initial x / (M.weights y).initial u ↔
      criticalRatio (M.weights y) n x u * (M.emission u (y 0) / M.emission x (y 0)) ≤
        M.prior x / M.prior u := by
  simp only [Model.weights]
  rw [le_div_iff₀ (mul_pos hu hqu), ← mul_div_assoc, div_le_div_iff₀ hqx hu]
  rw [mul_assoc, mul_comm (M.prior u) (M.emission u (y 0))]

/-! ## Forward likelihood and dependence on the observed prefix -/

/-- Summation counterpart of Viterbi's maximization, i.e. the unnormalized filter. -/
def forward (W : Weights S) : ℕ → S → ℝ≥0
  | 0 => W.initial
  | n + 1 => fun z => ∑ s, forward W n s * W.step n s z

omit [Nonempty S] in
theorem forward_eq_sum (W : Weights S) (n : ℕ) (z : S) :
    forward W n z = ∑ h : History S n, pathScore W n z h := by
  induction n generalizing z with
  | zero =>
    change W.initial z = ∑ _ : PUnit, W.initial z
    simp
  | succ n ih =>
    change (∑ s, forward W n s * W.step n s z) =
      ∑ h : S × History S n, pathScore W n h.1 h.2 * W.step n h.1 z
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul, ih]


def likelihood (W : Weights S) (n : ℕ) : ℝ≥0 := ∑ z, forward W n z

def filterMass (W : Weights S) (n : ℕ) (z : S) : ℝ≥0 :=
  forward W n z / likelihood W n

omit [Nonempty S] in
theorem Decoder.support_iff_forward_pos {W : Weights S} (D : Decoder W) (n : ℕ) (z : S) :
    z ∈ D.support n ↔ 0 < forward W n z := by
  induction n generalizing z with
  | zero =>
    change 0 < D.score 0 z ↔ 0 < W.initial z
    rw [D.score_zero]
  | succ n ih =>
    change 0 < D.score (n+1) z ↔ 0 < ∑ s, forward W n s * W.step n s z
    rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => bot_le)]
    simp only [Finset.mem_univ, true_and, nnreal_mul_pos]
    constructor
    · intro hz
      have hp := (nnreal_mul_pos).mp (D.score_succ n z ▸ hz)
      exact ⟨D.back n z, (ih _).mp hp.1, hp.2⟩
    · rintro ⟨s, hs, he⟩
      exact (mul_pos ((ih s).mpr hs) he).trans_le (D.back_max n z s)

omit [Nonempty S] in
theorem Decoder.support_iff_filterMass_pos {W : Weights S} (D : Decoder W)
    (n : ℕ) (z : S) (hl : 0 < likelihood W n) :
    z ∈ D.support n ↔ 0 < filterMass W n z := by
  rw [D.support_iff_forward_pos, filterMass, div_pos_iff_of_pos_right hl]


/-- The selected scores use only the initial weights and the observed steps. -/
theorem score_congr_prefix {A B : Weights S} (hi : A.initial = B.initial) (n : ℕ)
    (hs : ∀ t < n, A.step t = B.step t) :
    viterbiScore A n = viterbiScore B n := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    have hprev := ih (fun t ht => hs t (Nat.lt_succ_of_lt ht))
    simp only [viterbiScore, hprev, hs n (Nat.lt_succ_self n)]

theorem ancestor_congr_prefix {A B : Weights S} (hi : A.initial = B.initial) (i k : ℕ)
    (hs : ∀ t < i+k, A.step t = B.step t) (z : S) :
    (decoder A).ancestor i k z = (decoder B).ancestor i k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have hprev : ∀ t < i+k, A.step t = B.step t := fun t ht => hs t (Nat.lt_succ_of_lt ht)
    have hback : (decoder A).back (i+k) z = (decoder B).back (i+k) z := by
      change best (fun s => viterbiScore A (i+k) s * A.step (i+k) s z) =
        best (fun s => viterbiScore B (i+k) s * B.step (i+k) s z)
      have hstep := hs (i+k) (Nat.lt_succ_self (i+k))
      rw [score_congr_prefix hi (i+k) hprev, hstep]
    simp only [Decoder.ancestor, hback, ih hprev]

/-- Online correctness across arbitrary extensions of the observed prefix. -/
theorem stable_across_extensions {A B : Weights S} (hi : A.initial = B.initial)
    (j d k l : ℕ) (hs : ∀ t < j+d+k, A.step t = B.step t)
    (x z : S) (hf : (decoder A).Fuses (j+d) k x)
    (hz : z ∈ (decoder B).support (j+(d+(k+l)))) :
    (decoder B).ancestor j (d+(k+l)) z = (decoder A).ancestor j d x := by
  have he : (decoder A).support (j+d+k) = (decoder B).support (j+d+k) := by
    unfold Decoder.support
    change {z | 0 < viterbiScore A (j+d+k) z} = {z | 0 < viterbiScore B (j+d+k) z}
    rw [score_congr_prefix hi _ hs]
  have hf' : (decoder B).Fuses (j+d) k x := by
    refine ⟨he ▸ hf.1, fun u hu => ?_⟩
    rw [← ancestor_congr_prefix hi (j+d) k hs]
    exact hf.2 u (he.symm ▸ hu)
  rw [(decoder B).stable_prefix j d k l x z hf' hz]
  exact (ancestor_congr_prefix hi j d (fun t ht => hs t (by omega)) x).symm

/-- Strict critical inequalities force the selected origin, provided that origin
can reach every supported endpoint. -/
theorem fuses_of_criticalRatio_lt {W : Weights S} (D : Decoder W) (n : ℕ) (x : S)
    (hs : (D.support n).Nonempty) (hr : reachable W n x = D.support n)
    (hc : ∀ u, u ≠ x → 0 < W.initial u →
      criticalRatio W n x u < W.initial x / W.initial u) :
    D.Fuses 0 n x := by
  apply D.fuses_of_strict n x hs
  intro z hz u hux
  have hp : z ∈ reachable W n x := hr.symm ▸ hz
  change 0 < originScore W n x z at hp
  have htarget := (nnreal_mul_pos.mp hp).2
  by_cases hu : 0 < W.initial u
  · have hm : z ∈ Finset.univ.filter (fun z => 0 < continuation W x n z) := by
      simp [htarget]
    have hb : continuation W u n z / continuation W x n z ≤ criticalRatio W n x u :=
      Finset.le_sup (f := fun z => continuation W u n z / continuation W x n z) hm
    have hc' := (div_lt_div_iff₀ htarget hu).mp (hb.trans_lt (hc u hux hu))
    simpa only [originScore, mul_comm (W.initial u)] using hc'
  · have hzero : W.initial u = 0 := le_antisymm (le_of_not_gt hu) bot_le
    simpa [originScore, hzero] using hp

omit [Fintype S] [Nonempty S] in
theorem Decoder.exists_detectionDelay {W : Weights S} (D : Decoder W) (i k : ℕ) (x : S)
    (hk : 0 < k) (hf : D.Fuses i k x) : ∃ l, D.IsDetectionDelay i l x := by
  let he : ∃ l, 0 < l ∧ D.Fuses i l x := ⟨k, hk, hf⟩
  exact ⟨Nat.find he, (Nat.find_spec he).1, (Nat.find_spec he).2,
    fun l hl hfl => Nat.find_min' he ⟨hl, hfl⟩⟩

omit [Fintype S] [Nonempty S] in
theorem Decoder.exists_latestFusion {W : Weights S} (D : Decoder W) (n : ℕ)
    (he : ∃ i k x, 0 < k ∧ i+k = n ∧ D.Fuses i k x) :
    ∃ i, D.IsLatestFusion n i := by
  have hex : ∃ k, ∃ i x, 0 < k ∧ i+k = n ∧ D.Fuses i k x := by
    obtain ⟨i, k, x, hk, hn, hf⟩ := he
    exact ⟨k, i, x, hk, hn, hf⟩
  obtain ⟨i, x, hk, hn, hf⟩ := Nat.find_spec hex
  refine ⟨i, ⟨Nat.find hex, x, hk, hn, hf⟩, fun j l y hl hj hfl => ?_⟩
  have hmin := Nat.find_min' hex (show ∃ i x, 0 < l ∧ i+l = n ∧ D.Fuses i l x from
    ⟨j, y, hl, hj, hfl⟩)
  omega


/-! ## Reachability, restart priors, and robust prior regions -/

theorem reachable_succ (W : Weights S) (n : ℕ) (x z : S) :
    z ∈ reachable W (n+1) x ↔ ∃ s ∈ reachable W n x, 0 < W.step n s z := by
  rw [Decoder.mem_reachable]
  constructor
  · rintro ⟨h, hx, hp⟩
    change origin n h.1 h.2 = x at hx
    change 0 < pathScore W n h.1 h.2 * W.step n h.1 z at hp
    obtain ⟨hp, ht⟩ := nnreal_mul_pos.mp hp
    exact ⟨h.1, (Decoder.mem_reachable n x h.1).mpr ⟨h.2, hx, hp⟩, ht⟩
  · rintro ⟨s, hs, ht⟩
    obtain ⟨h, hx, hp⟩ := (Decoder.mem_reachable n x s).mp hs
    exact ⟨(s, h), hx, mul_pos hp ht⟩

/-- An exact-length walk in the positive transition graph. -/
def PositiveWalk (P : S → S → ℝ≥0) (x : S) : ℕ → S → Prop
  | 0, z => z = x
  | n+1, z => ∃ s, PositiveWalk P x n s ∧ 0 < P s z

theorem Model.reachable_iff_walk {O : Type*} (M : Model S O) (y : ℕ → O)
    (n : ℕ) (x z : S) (hx : 0 < (M.weights y).initial x)
    (he : ∀ t ≤ n, ∀ s, 0 < M.emission s (y t)) :
    z ∈ reachable (M.weights y) n x ↔ PositiveWalk M.transition x n z := by
  induction n generalizing z with
  | zero =>
    rw [Decoder.mem_reachable]
    change (∃ _ : PUnit, z = x ∧ 0 < (M.weights y).initial z) ↔ z = x
    constructor
    · rintro ⟨_, hz, _⟩
      exact hz
    · rintro rfl
      exact ⟨PUnit.unit, rfl, hx⟩
  | succ n ih =>
    rw [reachable_succ]
    simp only [PositiveWalk, Model.weights, nnreal_mul_pos]
    have hprev t (ht : t ≤ n) := he t (Nat.le_succ_of_le ht)
    constructor
    · rintro ⟨s, hs, hp, _⟩
      exact ⟨s, (ih s hprev).mp hs, hp⟩
    · rintro ⟨s, hs, hp⟩
      exact ⟨s, (ih s hprev).mpr hs, hp, he _ le_rfl _⟩

/-- Positive emission likelihoods preserve exact-length reachability. In
particular, a strictly positive transition power gives full endpoint coverage. -/
theorem Model.reachable_eq_univ {O : Type*} (M : Model S O) (y : ℕ → O)
    (n : ℕ) (x : S) (hx : 0 < (M.weights y).initial x)
    (he : ∀ t ≤ n, ∀ s, 0 < M.emission s (y t))
    (hw : ∀ z, PositiveWalk M.transition x n z) :
    reachable (M.weights y) n x = Set.univ :=
  Set.eq_univ_of_forall fun z => (M.reachable_iff_walk y n x z hx he).mpr (hw z)

/-- Restart with the normalized max-product prediction before the new emission.
This construction works even at states whose emission likelihood is zero. -/
theorem Model.exists_restart_prior {O : Type*} (M : Model S O) (y : ℕ → O)
    (D : Decoder (M.weights y)) (n : ℕ) (hpos : (D.support (n+1)).Nonempty) :
    ∃ (prior : S → ℝ≥0) (c : ℝ≥0), (∑ z, prior z) = 1 ∧ 0 < c ∧
      ∀ z, prior z * M.emission z (y (n+1)) = c * D.score (n+1) z := by
  let predict (z : S) :=
    let f := fun s => D.score n s * M.transition s z
    f (best f)
  have hs (z : S) : D.score (n+1) z = predict z * M.emission z (y (n+1)) := by
    apply le_antisymm
    · rw [D.score_succ]
      change D.score n (D.back n z) * (M.transition (D.back n z) z * _) ≤ _
      rw [← mul_assoc]
      exact mul_le_mul_left (le_best (fun s => D.score n s * M.transition s z) (D.back n z)) _
    · change (D.score n _ * M.transition _ z) * M.emission z (y (n+1)) ≤ _
      rw [mul_assoc]
      exact D.back_max n z _
  let total := ∑ z, predict z
  have ht : 0 < total := by
    obtain ⟨z, hz⟩ := hpos
    have hp : 0 < D.score (n+1) z := hz
    rw [hs] at hp
    exact (nnreal_mul_pos.mp hp).1.trans_le (Finset.single_le_sum (fun _ _ => bot_le)
      (Finset.mem_univ z))
  refine ⟨fun z => predict z / total, total⁻¹, ?_, inv_pos.mpr ht, fun z => ?_⟩
  · rw [← Finset.sum_div, div_self ht.ne']
  · change predict z / total * M.emission z (y (n+1)) = _
    rw [hs, div_eq_mul_inv, mul_comm (predict z), mul_assoc]


/-- The factor indexed by origin and endpoint can include the initial emission,
so the variable weight vector can be either an initial score or a prior. -/
def winningWeights (C : S → S → ℝ≥0) (E : Set S) (x : S) : Set (S → ℝ≥0) :=
  {p | ∀ z ∈ E, ∀ u, p u * C u z ≤ p x * C x z}

def strictWinningWeights (C : S → S → ℝ≥0) (E : Set S) (x : S) : Set (S → ℝ≥0) :=
  {p | ∀ z ∈ E, ∀ u, u ≠ x → p u * C u z < p x * C x z}

omit [Nonempty S] in
theorem exists_strictWinningPrior (C : S → S → ℝ≥0) (E : Set S) (x : S)
    (hc : ∀ z ∈ E, 0 < C x z) :
    ∃ p ∈ strictWinningWeights C E x, (∑ u, p u) = 1 ∧ ∀ u, 0 < p u := by
  let bound := Finset.univ.sup (fun uz : S × S => C uz.1 uz.2 / C x uz.2)
  let r (u : S) := if u = x then bound + 1 else 1
  have hr (u : S) : 0 < r u := by
    by_cases h : u = x <;> simp [r, h, add_pos_of_nonneg_of_pos]
  let total := ∑ u, r u
  have ht : 0 < total := (hr x).trans_le
    (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ x))
  refine ⟨fun u => r u / total, ?_, ?_, fun u => div_pos (hr u) ht⟩
  · intro z hz u hux
    have hu : C u z / C x z ≤ bound :=
      Finset.le_sup (f := fun uz : S × S => C uz.1 uz.2 / C x uz.2)
        (Finset.mem_univ (u, z))
    have hlim : C u z / C x z < bound + 1 :=
      hu.trans_lt (lt_add_of_pos_right _ zero_lt_one)
    have hlt : C u z < (bound + 1) * C x z := (div_lt_iff₀ (hc z hz)).mp hlim
    change r u / total * C u z < r x / total * C x z
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right ht]
    simpa [r, hux] using hlt
  · rw [← Finset.sum_div, div_self ht.ne']

/-! ## Online output and the effect of ties -/

/-- A prefix emitted by the online decoder, inclusive of state time `through`. -/
structure CommittedPrefix (S : Type*) where
  through : ℕ
  states : Fin (through+1) → S

/-- Emit the longest committed prefix, when at least one fusion has occurred. -/
def Decoder.globalPrefix {W : Weights S} (D : Decoder W) (n : ℕ) :
    Option (CommittedPrefix S) :=
  if h : ∃ i, D.IsLatestFusion n i then
    let i := h.choose
    let z := best (D.score n)
    some ⟨i, fun j => D.ancestor j (n-j) z⟩
  else none

/-- Any emitted state agrees with the selected backtrace for every supported
endpoint on every possible extension of the input. -/
theorem globalPrefix_correct {A B : Weights S} (hi : A.initial = B.initial)
    (n l : ℕ) (hs : ∀ t < n, A.step t = B.step t)
    (p : CommittedPrefix S) (hp : (decoder A).globalPrefix n = some p)
    (z : S) (hz : z ∈ (decoder B).support (n+l)) (j : Fin (p.through+1)) :
    p.states j = (decoder B).ancestor j (n+l-j) z := by
  unfold Decoder.globalPrefix at hp
  split at hp
  next he =>
    have hlatest := he.choose_spec
    cases hp
    obtain ⟨k, x, hk, hn, hf⟩ := hlatest.1
    let i := he.choose
    let d := i - j.val
    have hj : j.val ≤ i := Nat.le_of_lt_succ j.isLt
    have hd : j.val + d = i := Nat.add_sub_of_le hj
    have hnk : i+k = n := hn
    have hproof := stable_across_extensions hi j.val d k l (by simpa only [hd, hnk] using hs)
      x z (by simpa only [hd] using hf)
      (by simpa only [← Nat.add_assoc, hd, hnk] using hz)
    have hbest : best ((decoder A).score n) ∈ (decoder A).support n := by
      obtain ⟨u, hu⟩ := hf.1
      rw [hn] at hu
      have hu' : 0 < (decoder A).score n u := hu
      exact hu'.trans_le (le_best _ u)
    have hnow := (decoder A).stable_prefix j.val d k 0 x (best ((decoder A).score n))
      (by simpa only [hd] using hf)
      (by simpa only [Nat.add_zero, ← Nat.add_assoc, hd, hnk] using hbest)
    change (decoder A).ancestor j (n-j) _ = _
    have hd' : d+(k+0) = n-j.val := by omega
    have hdl : d+(k+l) = n+l-j.val := by omega
    rw [← hd', hnow, ← hdl, hproof]
  next => contradiction


theorem Model.fuses_of_strictWinningPrior {O : Type*} (M : Model S O) (y : ℕ → O)
    (D : Decoder (M.weights y)) (n : ℕ) (x : S) (hs : (D.support n).Nonempty)
    (hp : M.prior ∈ strictWinningWeights
      (fun u z => M.emission u (y 0) * continuation (M.weights y) u n z) (D.support n) x) :
    D.Fuses 0 n x := by
  apply D.fuses_of_strict n x hs
  intro z hz u hu
  simpa only [originScore, Model.weights, mul_assoc] using hp z hz u hu

/-- At a tie, every endpoint may have an optimal history starting at the same
state, yet the selected backtrace can consistently choose the other state. -/
theorem weakDominance_does_not_force_fusion :
    ∃ (W : Weights Bool) (D : Decoder W),
      (∀ u, 0 < W.initial u →
        criticalRatio W 1 false u ≤ W.initial false / W.initial u) ∧
        reachable W 1 false = D.support 1 ∧ ¬ D.Fuses 0 1 false := by
  let W : Weights Bool := ⟨fun _ => 1, fun _ _ _ => 1⟩
  let D : Decoder W := ⟨fun _ _ => 1, fun _ _ => true, fun _ => rfl,
    fun _ _ => (mul_one (1 : ℝ≥0)).symm,
    fun _ _ _ => (mul_one (1 : ℝ≥0)).le⟩
  have hp (z : Bool) : z ∈ reachable W 1 false := by
    refine (Decoder.mem_reachable 1 false z).mpr ⟨(false, PUnit.unit), rfl, ?_⟩
    change 0 < (1 : ℝ≥0) * 1
    simp
  refine ⟨W, D, (criticalRatio_iff D 1 false zero_lt_one).mpr ?_, ?_, ?_⟩
  · intro z _
    exact ⟨(false, PUnit.unit), rfl, mul_one _⟩
  · ext z
    constructor
    · intro _
      exact zero_lt_one
    · intro _
      exact hp z
  · intro hf
    exact Bool.noConfusion (hf.2 true (show (0 : ℝ≥0) < 1 from zero_lt_one))


/-- The strict product inequalities exactly characterize a unique optimal
origin, even when several optimal histories share that origin. -/
theorem Decoder.all_optimal_origins_iff {W : Weights S} (D : Decoder W)
    (n : ℕ) (x z : S) (hz : z ∈ D.support n) :
    (∀ h, pathScore W n z h = D.score n z → origin n z h = x) ↔
      ∀ u, u ≠ x → originScore W n u z < originScore W n x z := by
  constructor
  · intro hall u hu
    have ht := D.pathScore_trace n z
    have hx := hall _ ht
    have hb := pathScore_le_origin W n z (D.trace n z)
    rw [ht, hx] at hb
    have hscore : D.score n z = originScore W n x z :=
      le_antisymm hb (D.originScore_le n x z)
    rw [← hscore]
    by_contra hn
    have he := le_antisymm (D.originScore_le n u z) (le_of_not_gt hn)
    have hp : 0 < originScore W n u z := he.symm ▸ (show 0 < D.score n z from hz)
    obtain ⟨h, ho, hw⟩ := exists_origin_optimum W u n z (nnreal_mul_pos.mp hp).2
    exact hu (ho.symm.trans (hall h (hw.trans he)))
  · intro hd h hh
    exact D.origin_eq_of_strict n x z hd h hh

/-- Agreement of observations through time `n` is enough to reuse a committed
prefix when selecting an endpoint for any longer observation stream. -/
theorem Model.globalPrefix_correct {O : Type*} (M : Model S O) (y y' : ℕ → O)
    (n l : ℕ) (hy : ∀ t ≤ n, y t = y' t)
    (p : CommittedPrefix S) (hp : (decoder (M.weights y)).globalPrefix n = some p)
    (z : S) (hz : z ∈ (decoder (M.weights y')).support (n+l)) (j : Fin (p.through+1)) :
    p.states j = (decoder (M.weights y')).ancestor j (n+l-j) z := by
  have hi : (M.weights y).initial = (M.weights y').initial := by
    simp only [Model.weights, hy 0 (Nat.zero_le n)]
  have hs : ∀ t < n, (M.weights y).step t = (M.weights y').step t := by
    intro t ht
    simp only [Model.weights, hy (t+1) ht]
  exact Viterbi.globalPrefix_correct hi n l hs p hp z hz j


theorem Decoder.best_mem_support {W : Weights S} (D : Decoder W) (n : ℕ)
    (h : 0 < likelihood W n) : best (D.score n) ∈ D.support n := by
  obtain ⟨z, _, hz⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => bot_le)).mp h
  have hp : 0 < D.score n z := (D.support_iff_forward_pos n z).mpr hz
  exact hp.trans_le (le_best _ z)

theorem Decoder.criticalRatio_of_fuses {W : Weights S} (D : Decoder W)
    (n : ℕ) (x : S) (hx : 0 < W.initial x) (hf : D.Fuses 0 n x) :
    ∀ u, 0 < W.initial u → criticalRatio W n x u ≤ W.initial x / W.initial u := by
  apply (criticalRatio_iff D n x hx).mpr
  intro z hz
  refine ⟨D.trace n z, (D.origin_trace n z).trans (hf.2 z ?_), D.pathScore_trace n z⟩
  have hreach := D.reachable_eq_support_of_fuses n x hf
  simpa only [Nat.zero_add, hreach] using hz

end
end Viterbi
