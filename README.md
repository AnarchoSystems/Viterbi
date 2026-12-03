# Global Viterbi in Lean

## Disclaimer

The rest of this repo and README is AI generated. I have no idea if the formalized statements are correct. It's been a while since university. Anyway, the AI found a slight error in my main theorem when I gave it my master's thesis that human review didn't flag at the time. Easily fixed, but still ☠️

## Main Thing

In my master’s thesis, I studied when Viterbi decoding can commit to part of a hidden-state path while observations are still coming in. If the selected best paths to all currently possible endpoints trace back to the same state at an earlier time, the decoder can emit their shared prefix. Later observations can change the best endpoint, but they cannot change that prefix.

For a fixed observation block, I derived inequalities on the initial distribution that tell us when a particular state can be the common starting point. I thought the weak inequalities characterized when the decoder would actually choose that state. The proof in Lean makes the role of equality explicit. The weak inequalities say that each endpoint reachable from the proposed start has *an* optimal path from it. At a tie, the decoder may choose an equally good path from another start. There is a two-state example where this happens at every endpoint. Strict inequalities against the other starts force the chosen origin, and if it reaches every possible endpoint, that gives a fusion.

[Viterbi.lean](Viterbi.lean) formalizes this argument for finite state spaces, including the stability of an emitted prefix under any extension of the observations. [ViterbiPMF.lean](ViterbiPMF.lean) connects the model to mathlib’s discrete probability distributions. [ViterbiMathlib.lean](ViterbiMathlib.lean) relates reachability to matrix powers and proves that the winning region has relative interior in the probability simplex.

The TU Darmstadt mathematics department lists the thesis, *Viterbi-Algorithms, Glättung und versteckte Markovmodelle*, in its [2017–18 annual report](https://www.mathematik.tu-darmstadt.de/media/mathematik/forschung/jahresberichte/jahresbericht1718.pdf#page=180). Yes, my last name used to be Pfeifer at the time.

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
