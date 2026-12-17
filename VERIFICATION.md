# Verification of the directed double-ray counterexample

**Result checked on 17 December 2026.** The proof is local, self-contained with the Lean standard distribution, and unconditional. No finite search, experiment, external graph library or published mathematical theorem is a logical input to the counterexample.

## What was checked

[Interface.lean](lean/Interface.lean) imports no modules and contains only three propositions written with standard Lean primitives. It compiles on its own with no project library on the import path. [Main.lean](lean/Main.lean) explicitly spells out the first two conclusions and checks their types against the independent interface. Its third theorem fills the stronger interface with the same witness.

| Declaration | Exact scope |
| --- | --- |
| `directedDoubleRayCounterexample` | There is a vertex type and a loopless arc relation. For each natural number n there is a jointly injective family of directed integer lines indexed by `Fin n`. There is no such family indexed by `Nat`. |
| `notUbiquitous` | Negates the universal implication in an arbitrary host universe, with separate conditions for each line's injectivity, the successor arcs and disjointness between different lines. A universe lift of the same host suffices. |
| `oneEndedObstruction` | A single choice of host, arc relation and coding into natural numbers supplies the double-ray counterexample, local finiteness, the directed end property and the two mixed packing failures. |

The only prescribed host edges on a line are from integer k to k+1. Extra arcs are allowed. Equality of two image vertices implies equality both of the family indices and of the integer parameters. Conversely, injectivity on each line and disjoint images between lines imply that joint condition. The infinite family has no common starting point requirement, end restriction or prescribed choice of lanes. In ZFC every infinite family has a countably infinite subfamily.

The third proposition codes vertices injectively in the naturals and bounds the codes of all in- and out-neighbours of each fixed vertex. It quantifies over both signs of both arms. For every ordered pair of arms the witnesses are infinitely many finite, simple, pairwise vertex-disjoint directed paths whose internal vertices avoid the two arms. A path of length zero is permitted at a shared vertex. The existence of arms is guaranteed by the finite packs, so the one-end condition is nonvacuous.

## Reproduction

The pin in [lean-toolchain](lean/lean-toolchain) is `leanprover/lean4:v4.34.0`. The tested Lean revision is `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b` on arm64 macOS. Lake reported `5.0.0-src+293d5d0`. The [Lake configuration](lean/lakefile.toml) sets `warningAsError = true` and `autoImplicit = false`. The manifest contains no dependencies.

From the directory containing this file, run

```sh
export PATH="$HOME/.elan/bin:$PATH"
./verify.sh --fresh
```

The [verification script](verify.sh) checks the source restrictions and dependency list, runs `lake clean`, checks the independent interface, and uses [standalone.py](lean/standalone.py) to combine all 22 project sources before rebuilding. The combined source has the sole import `Std`. Direct checking of that file succeeds independently of the Lake project products. The script then runs `lake build`, checks the three axiom reports against the direct check, replays the project modules with `leanchecker` and runs `lake env leanchecker --fresh Main`. All of these steps passed. The [captured output](verification/lean.log) records the tested build.

For a minimal check from the `lean` directory, run

```sh
lake clean
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Main.lean
lake env leanchecker --fresh Main
```

To examine a combined proof without using Lake, run the following from the same directory.

```sh
python3 standalone.py
lean -DautoImplicit=false -DwarningAsError=true .tmp/Standalone.lean
```

Each theorem reported exactly `[propext, Classical.choice, Quot.sound]` in both builds. The source scan rejects proof gaps, new axiom declarations, native evaluation as proof, unsafe or partial definitions, implementation overrides, external declarations, trust bypasses and local changes to the Lean options. The proof uses elementary arithmetic tactics with kernel-checked proof terms. The checker replay uses Lean's own distribution. This does not constitute a separate human review or a proof checked by a different proof assistant.

## Proof map

| Argument | Primary files and declarations |
| --- | --- |
| Host and integer lifts | [Graph](lean/Cylinder/Graph.lean) defines `Piece` and `Edge`. [Grid](lean/Cylinder/Grid.lean) identifies a cell by its first coordinate modulo the period and the difference of coordinates. `lift_exists` verifies that equal names differ by a simultaneous translation. `unwrap` in Graph lifts a whole trip. |
| Finite packs | [Rails](lean/Cylinder/Rails.lean), [Turns](lean/Cylinder/Turns.lean), [Segments](lean/Cylinder/Segments.lean) and [Packs](lean/Cylinder/Packs.lean) build disjoint portions of the actual graph. `finite_packs` uses the even strip with index twice the requested number and selects the required lanes. [Lines](lean/Cylinder/Lines.lean) removes loops and glues the finite portions into injective maps on all integers. |
| Diagonal comparison | [Walk](lean/Cylinder/Walk.lean) proves `Cell.crossing` by comparing lattice paths at equal coordinate sums. [Crossing](lean/Cylinder/Crossing.lean) proves `passage`, `cap_low` and `cap_high`. [Local](lean/Cylinder/Local.lean) passes from lifted to cyclic group labels. |
| Repeated returns to a seam | [Rays](lean/Cylinder/Rays.lean) forces high seam visits. [Jumps](lean/Cylinder/Jumps.lean) compresses a walk while retaining trips back to the same seam. [Boundary](lean/Cylinder/Boundary.lean) proves both excursion rules. [Barrier](lean/Cylinder/Barrier.lean) proves closure of `Region`, then `barrier` and `stable`. |
| No infinite packing | [Obstruction](lean/Cylinder/Obstruction.lean) gives `no_mixed` and `no_infinite`. The positive halves use k ≥ 0 and the negative half uses −k−1. [Mixed](lean/Cylinder/Mixed.lean) proves the opposite obstruction and combines the two signs in `fixed_sign`. |
| One end and finiteness | [Connections](lean/Cylinder/Connections.lean) gives `across_all` between ports already present on both sides of a seam. [Ends](lean/Cylinder/Ends.lean) proves `one_end` using disjoint windows and trimmed paths. [Countable](lean/Cylinder/Countable.lean) proves `code_inj` and `around`. |

## Paper and evidence

[verify-paper.sh](verify-paper.sh) rebuilds the nine-page [paper](PAPER.pdf) with Tectonic, checks the diagnostic log, validates the PDF with qpdf and checks the extracted text. With the necessary Tectonic resources already cached, run `./verify-paper.sh --only-cached`. The checked build used Tectonic 0.16.9. It had zero warnings, unresolved references, overfull boxes or underfull boxes. The [paper log](verification/paper.log) records the run. All eight rendered pages were also inspected. The PDF timestamp is fixed to midnight UTC on the draft date for reproducible typesetting.

The combined classification of every orientation also invokes the published result for orientations with at least one turn. That external classification is outside the formalized counterexample. No upstream submission or human referee decision is implied by these checks.
