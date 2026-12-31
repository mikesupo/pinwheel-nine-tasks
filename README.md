# Three Visits, Nine Tasks

**Pinwheel V · Preprint v1.0 · 31 December 2026**

[Michael S. Moniz](https://orcid.org/0009-0002-7869-5183) · Solo Artificial Intelligence Laboratory

[Paper (PDF)](SAIL_Pinwheel_V_v1_0.pdf) · [Try the nine-task example](https://suposystem.ai/research/pinwheel-nine-tasks/) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25841973) · [Verification ZIP](SAIL_Pinwheel_V_Verification_v1_0.zip)

If a full linear schedule visits each task three times while respecting its minimum gaps, can the visits be rearranged into three complete rounds? **Yes, for up to nine tasks.** The order may vary from round to round. The result extends [Pinwheel IV](https://doi.org/10.5281/zenodo.25820751). Any counterexample would need at least ten tasks. The unrestricted case remains open here.

## Proof map

| Paper | Lean 4.19.0 | Scope |
|---|---|---|
| Theorem 1 | [Three.nineTasks](Lean/NineTasks.lean) | Nine tasks |
| Corollary 2 | [Three.upToNine](Lean/NineTasks.lean) | Through nine |
| Corollary 3 | [Three.necessaryTen](Lean/NineTasks.lean) | A counterexample requires at least ten |
| Lemma 4 | [Nine.covered](Lean/NineCover.lean), [Nine.no_placement](Lean/NineSearch.lean) and [pattern validation](Lean/NineTasks.lean) | Finite reduction |
| Worked schedule | [Three.ExampleV.exampleV](Lean/ExampleV.lean) | One input and one rearrangement |
| Direct statement | [Audit.nine_core](Lean/NineAudit.lean) | Explicit positions and counts |

The proof checks 256 schedule patterns and 30 impossible groups. A separate enumeration checked all 293,930 normalized nine-task lists. The census totals and secondary C++ search are computational checks.

## Replay from the deposited files

Use a fresh folder with Bash, GNU coreutils, Python 3.10 or newer and Lean 4.19.0 with Std. No Mathlib or additional Pinwheel downloads are needed.

~~~sh
sha256sum -c SHA256SUMS.txt
unzip SAIL_Pinwheel_V_Verification_v1_0.zip -d proof
cd proof
bash replay.sh /absolute/path/to/lean-4.19.0-linux/bin/lean
~~~

The ZIP preserves the complete directory layout, proof code, source manuscript, test programs, finite certificates, logs, licenses and instructions. The Lean folder provides a flat browsing copy of all 210 proof modules and the two additional interface and example checks. The ZIP's README describes the separate optional C++17 and regeneration commands.

Michael S. Moniz directed the research. Claude contributed the search, certificates and Lean extension. ChatGPT (Astra) supplied additional checks, the worked example and drafting. Grok reviewed the written reasoning and selected examples and interfaces conditional on the supplied premises, without rerunning code. AI-assisted preprint. No external peer review or priority claim.

Paper, LaTeX and documentation use [CC BY-NC-SA 4.0](LICENSE-PAPER.txt). Code, machine-readable certificates and tests use [Apache 2.0](LICENSE-CODE.txt). SHA256SUMS.txt refers to the two original release files. GitHub's automatically generated source archives have different checksums.
