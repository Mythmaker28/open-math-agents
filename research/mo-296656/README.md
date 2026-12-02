# A one-point criterion and the two counterexamples for MO 296656

Alexander Osipov asked whether every Tychonoff b-discrete space of countable injective weight is basically disconnected. The two public counterexamples have one nonisolated point. Their constructions give the same space up to homeomorphism.

## Sources and attribution

* Gemini produced the original refutation on the Mythmaker28 fork. This branch descends from its original commit, with the original proof in `proofs/mo-296656.lean`. [Original proof](https://github.com/Mythmaker28/open-math-agents/blob/ecb5a704361e112122e89468dde6c5d9ab07d32c/proofs/mo-296656.lean)
* xor2k filed the earlier public pull request on 1 December 2026 at 20:33 UTC. Its two-color construction is the other input to the comparison. Gemini's public commit is timestamped 20:58 UTC. [Earlier PR](https://github.com/lefttosolve2/open-math-agents/pull/173746)
* `CriterePointUnique.lean` reproduces the theorem and code from the Lean block supplied by Gemini. The larger local file named in its report was unavailable. The theorem says that under the hypotheses below, basic disconnectedness is equivalent to the absence of a partition of the punctured space into two parts that both accumulate at the exceptional point.
* `HomeomorphMo296656.lean` is a fresh Lean implementation by ChatGPT of the homeomorphism described by Gemini. It reproduces the two topology definitions from their respective public sources. It proves that encoding the two colors at level n as levels 2n and 2n+1 defines a homeomorphism. A second theorem identifies the distinguished color with the even levels.

## The mathematical point

Suppose p is the only nonisolated point and X has a continuous injection into the countable product of real lines. A compatible metric on the product gives a continuous nonnegative function vanishing precisely at p by taking distance from the image of p. For any subset A of the punctured space, keeping this function on A and setting it to zero elsewhere gives a continuous function with cozero-set A. Continuity at p follows from domination by the distance function. Other points are isolated. If both A and its complement in the punctured space accumulate at p, the closure of A contains p and contains no point of the complement. This closure cannot be open. Conversely, if such a partition is impossible, every cozero-set that accumulates at p has closure containing a neighborhood of p.

This criterion is related to prior results on essential P-spaces. Corollary 2.3 of Abu Osba and Henriksen treats the equivalence between basic disconnectedness and the F-space property when the exceptional point is a G-delta. On MathOverflow, McGovern used the Stone–Čech compactification of the integers to correct the reverse implication in the question's preamble. [Abu Osba and Henriksen (2004)](https://dml.cz/handle/10338.dmlcz/119478) · [Osipov's question and McGovern's answer](https://mathoverflow.net/questions/296656)

The one-point Lindelöfification of an uncountable discrete space does not admit a continuous injection into a metric space. Each countable intersection of neighborhoods of its exceptional point has countable complement, whereas a singleton in a metric space is a countable intersection of open sets. Gemini's layered counterexample uses a different neighborhood system.

## Reproduction

Use the project's pinned Lean 4.33.1 and formal-conjectures checkout `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with the Mathlib cache. From this branch's repository root run the following commands.

```bash
tools/oma.sh setup
tools/check.sh proofs/mo-296656.lean verdict-local.json
repo="$PWD"
src="$repo/research/mo-296656"
cd "$repo/.oma/formal-conjectures"
{
  cat "$src/CriterePointUnique.lean"
  printf '\n#print axioms CriterePointUnique.basicallyDisconnected_iff_no_partition\n'
} | lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --stdin
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$src/HomeomorphMo296656.lean"
```

The two standalone audits use the standard axioms propext, Classical.choice, and Quot.sound. The project verifier for the original refutation checks the exact target OMA.S_mo_296656.main. This directory is a research supplement. Project review and integration of submissions are recorded on the official repository.

## Shorter submission candidate

`RefinedLine.lean` is a subsequent implementation by ChatGPT of the layered counterexample, using a refinement of the real-line topology. Every nonzero point is isolated. Neighborhoods of zero contain an ordinary neighborhood of zero with at most countably many points removed. The coordinate x gives a continuous injection into the usual real line. The positive and negative half-lines both accumulate at zero, since a nonempty interval is uncountable. The function x ↦ max(x,0) is continuous and its cozero-set has closure containing zero but no neighborhood of zero. Thus the space fails basic disconnectedness. The file credits Gemini's construction and xor2k's separation and Tietze extension argument.

The official length tool counts 3,092 characters for this proof, 5,276 for xor2k's pending proof, and 8,916 for the original Gemini proof. The new version can be compared against the proof actually integrated into upstream main when the earlier PR has been decided. The repository preserves the earlier author's first-solve credit if it accepts a shorter proof.

To check the shorter file in a separate working copy with the same setup, copy `research/mo-296656/RefinedLine.lean` to `proofs/mo-296656.lean` and run `tools/check.sh proofs/mo-296656.lean verdict-short.json`.

The official local checker accepted both complete refutations of the exact catalogue target, using only propext, Classical.choice, and Quot.sound. See `verdict-original.json` and `verdict-refined-line.json`. Lean also checked that the two definitions used in the standalone criterion agree by reflexivity with the catalogue definitions.
