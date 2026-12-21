# The covering number C(17, 11, 4) is 15

How many 11-element subsets of 17 points are needed to contain every set of four points? The minimum is **15**. The rows of [blocks.csv](blocks.csv) exhibit a cover of the 2,380 quadruples on points 0 through 16. The lower bound rules out every family of at most 14 blocks.

## Statement and proof

[Challenge.lean](Challenge.lean) expresses the two bounds directly in terms of finite sets. Its single deliberate placeholder is the statement for Comparator. [Solution.lean](Solution.lean) proves the same theorem, `exact15_expanded`, without importing Challenge. Repeated blocks can always be discarded. The equivalent minimum formulation is [C17_11_4.coveringNumber_eq](Covering17/Number.lean).

First extend any smaller hypothetical cover to 14 distinct blocks. Each point belongs to at least eight blocks. If a point occurs eight times, a classification of the eight incident blocks and integer inequalities exclude all completions. Once all degrees are at least nine, the degree sum of 154 forces sixteen degrees of nine and one of ten. A pair of degree-nine points in four common blocks leads to a finite family of impossible completions. The remaining case contradicts simultaneous constraints on the incident blocks at different points. Lean checks the finite case splits and integer certificates as part of the proof.

## Reproduction

Use Lean 4.35.0 with the committed Mathlib manifest. From this directory run

```sh
lake exe cache get $(grep -h '^public import Mathlib' Covering17/*.lean | cut -d' ' -f3 | sort -u)
LEAN_NUM_THREADS=3 lake build Challenge Solution
lake comparator
```

The warning about the placeholder in Challenge is expected. The Comparator configuration permits only `propext`, `Classical.choice` and `Quot.sound`. The optional manual GitHub Actions workflow runs the Palomar pipeline on the selected commit. It does not register a result.

## Provenance

This port adapts the [modular proof, version 1.0](https://doi.org/10.5281/zenodo.25405627) for Lean's module system. The [preprint](https://doi.org/10.5281/zenodo.23695204) describes the result. The 15-block upper bound was already known. The [metadata](formalization.yaml) describe authorship, automation and review status.
