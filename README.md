# Non-Ubiquity of the Consistently Oriented Double Ray (Lean 4)

**Preprint (Zenodo):** https://doi.org/10.5281/zenodo.25324157  
**Summary page:** https://aliuyar.dev/math/directed-double-ray-non-ubiquity/

## Main result

We construct a countable, locally finite, one-ended digraph containing arbitrarily large finite families of pairwise vertex-disjoint consistently oriented double rays, yet no infinite such family. Every disjoint family of rays and anti-rays containing at least one of each kind is finite.

This answers Problem 1.4 of Gut, Krill, and Reich (arXiv:2310.09857), Problem 1.3 of arXiv:2210.06952, Problem 4.2 of Hamann and Heuer (arXiv:2412.01514), and Problems 1.1, 1.3, and 5.2 of Hamann and Heuer (arXiv:2602.22912) negatively, completing the classification of ubiquitous orientations of the double ray (ubiquitous precisely when the number of turns is finite and odd).

## Formal verification

- **Toolchain:** Pure Lean `4.34.0` (`lean/lean-toolchain`), **zero external dependencies** (no Mathlib), 22 files, 2,486 lines.
- **Public statements:** [lean/Interface.lean](lean/Interface.lean) and [lean/Main.lean](lean/Main.lean).
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` only; 0 forbidden tokens; fresh kernel replay (`lake env leanchecker --fresh Main`) passed.
- Reproduce everything in under a minute: `./verify.sh --fresh`.

## AI assistance & status

AI coding agents operated by Ali Uyar assisted with the construction, Lean formalization, testing, and exposition. Independent human peer review is pending.
