# Global Viterbi in Lean

## Disclaimer

The rest of this repo and README is AI generated. I have no idea if the formalized statements are correct. It's been a while since university. Anyway, the AI found a slight error in my main theorem when I gave it my master's thesis that human review didn't flag at the time. Easily fixed, but still ☠️

## Main Thing

In my master’s thesis, I studied when Viterbi decoding can commit to part of a hidden-state path while observations are still coming in. If the selected best paths to all currently possible endpoints trace back to the same state at an earlier time, the decoder can emit their shared prefix. Later observations can change the best endpoint, but they cannot change that prefix.

For a fixed observation block, I derived inequalities on the initial distribution that tell us when a particular state can be the common starting point. I thought the weak inequalities characterized when the decoder would actually choose that state. The proof in Lean makes the role of equality explicit. The weak inequalities say that each endpoint reachable from the proposed start has *an* optimal path from it. At a tie, the decoder may choose an equally good path from another start. There is a two-state example where this happens at every endpoint. Strict inequalities against the other starts force the chosen origin, and if it reaches every possible endpoint, that gives a fusion.

[Viterbi.lean](Viterbi.lean) formalizes this argument for finite state spaces, including the stability of an emitted prefix under any extension of the observations. [ViterbiPMF.lean](ViterbiPMF.lean) connects the model to mathlib’s discrete probability distributions. [ViterbiMathlib.lean](ViterbiMathlib.lean) relates reachability to matrix powers and proves that the winning region has relative interior in the probability simplex.

The TU Darmstadt mathematics department lists the thesis, *Viterbi-Algorithms, Glättung und versteckte Markovmodelle*, in its [2017–18 annual report](https://www.mathematik.tu-darmstadt.de/media/mathematik/forschung/jahresberichte/jahresbericht1718.pdf#page=180). Yes, my last name used to be Pfeifer at the time.

## Attribution and thesis contribution

The classical Viterbi algorithm is due to Andrew J. Viterbi (1967). Online decoding by coalescence of backtracking paths predates my thesis; in particular, Ardö and colleagues (2007) used this principle for real-time event detection, and Šrámek (2007) studied online decoding and memory reclamation. Bloit and Rodet (2008) also investigated short-time Viterbi decoding.

My thesis decomposed the question of when online Viterbi is advantageous into three subproblems and answered one of them: the characterization of favourable initial distributions for a given observation block and candidate origin by critical inequalities, with the associated convexity and interior-point results. It did not introduce the classical or online Viterbi algorithm.

In this formalization, `Decoder.optimal_trace` and `Model.globalPrefix_correct` concern the established algorithmic foundations. `criticalRatio_iff`, `Model.criticalRatio_prior_iff`, `fuses_of_criticalRatio_lt`, `convex_winningWeights` and `exists_interior_winningPrior` concern the thesis's principal result and its geometric consequences. The application of the distinction between weak and strict dominance to correct the thesis statement, and the explicit counterexample `weakDominance_does_not_force_fusion`, are part of the AI-assisted correction and formalization.

### Closely related earlier work

Similar lines of reasoning existed before my thesis, which I had not found at the time. A subsequent AI-assisted literature search identified J. Lember and A. Koloydenko, [*The adjusted Viterbi training for hidden Markov models*](https://arxiv.org/abs/0803.2394), Bernoulli 14(1), 180–206 (2008), especially Definitions 3.1–3.2 and equations (3.4) and (3.8). Their higher-order nodes and strong nodes substantially anticipate the dominance inequalities and the distinction between weak and strict dominance discussed here.

Their equation (3.8) is

```text
δ_u(l) · p_lj^(r)(u) ≥ δ_u(i) · p_ij^(r)(u)
```

For comparison, take their initial time `u = 1` and identify their hidden states `l, i, j` with my thesis's `x, x′, z`, respectively. Their initial score `δ₁(l) = π_l · f_l(x₁)` corresponds to `π(x) · Q₀(x)` in the thesis (which indexes observations from zero). Their `p_lj^(r)(1)` is a maximum continuation weight, excluding the terminal emission; for a block ending at thesis time `n`, take `r = n − 1` and multiply by the common terminal emission `Q_n(z)`. On supported endpoints this gives the continuation weight `C(x,z)` used below (Lean: `continuation`).

Thus the corresponding dominance inequality is

```text
π(x) · Q₀(x) · C(x,z) ≥ π(x′) · Q₀(x′) · C(x′,z)
```

Where the denominators are positive, division and maximization over endpoints reachable from both origins yield the thesis's critical-ratio form

```text
π(x) / π(x′) ≥ Q₀(x′) / Q₀(x) · c(x′)

c(x′) = max { C(x′,z) / C(x,z) :
              z ∈ D_n(x) ∩ D_n(x′) }
```

Lember and Koloydenko also explicitly give a maximum-of-ratios reformulation for order-zero nodes immediately before introducing higher-order nodes. Their strong-node condition uses strict inequalities against competing origins, and they explicitly discuss the need for appropriate tie-breaking at weak nodes. The thesis and the Lean development restrict attention to relevant reachable or supported endpoints, so zero-weight cases need separate treatment rather than identifying the definitions verbatim.

The literature search did not locate an earlier statement of the exact critical-ratio characterization restricted to overlapping reachable endpoint sets, or of the specific convexity and full-support relative-interior results for favourable initial distributions with a fixed observation block. These geometric results are natural consequences of the linear dominance inequalities. Related earlier geometric work includes E. H. Kuo, [*Viterbi Sequences and Polytopes*](https://arxiv.org/abs/math/0401342) (2004 preprint), although its parameter-space question is different.

This is a preliminary literature comparison, not an exhaustive priority investigation. The absence of an exact match in this search is not a claim of novelty. The results are presented here as independently derived in my thesis, with the substantial earlier overlap acknowledged.

### Selected references from the thesis

- A. J. Viterbi, *Error bounds for convolutional codes and an asymptotically optimum decoding algorithm*, IEEE Transactions on Information Theory 13(2), 260–269 (1967).
- H. Ardö, K. Åström and R. Berthilsson, *Online Viterbi Optimisation for Simple Event Detection in Video*, ICVSS (2007).
- R. Šrámek, *The on-line Viterbi algorithm*, master's thesis, Comenius University, Bratislava (2007).
- *On-line Viterbi algorithm and its relationship to random walks* (2007), [arXiv:0704.0062](https://arxiv.org/abs/0704.0062).
- J. Bloit and X. Rodet, *Short-time Viterbi for online HMM decoding: evaluation on a real-time phone recognition task*, ICASSP (2008).

The original thesis also acknowledges Volker Betz and Stéphane Le Roux for their examples, suggestions and criticism during the development of its online Viterbi chapter.

## Checking the proofs

With Elan and Bubblewrap installed on Linux, you can reproduce the CI check locally:

```sh
lake exe cache get
lake build Viterbi ViterbiPMF ViterbiMathlib
export_file=$(mktemp)
lake env lean --run scripts/Export.lean Viterbi ViterbiPMF ViterbiMathlib > "$export_file"
lake check --paranoid --from-export "$export_file"
rm -f "$export_file"
```

This runs all six checkers on the project declarations and their dependencies. Plain `lake check --paranoid` also exports unrelated declarations in the core library’s import environment and needs substantially more memory.
