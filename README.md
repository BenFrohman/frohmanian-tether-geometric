# The Frohmanian Tether on SDiff(𝕋³)

[![Kernel certificate](https://github.com/BenFrohman/./actions/workflows/kernel-certificate.yml/badge.svg?branch=gateaux-pairing)](https://github.com/BenFrohman/./actions/workflows/kernel-certificate.yml) [![Layout and headers](https://github.com/BenFrohman/./actions/workflows/layout.yml/badge.svg?branch=gateaux-pairing)](https://github.com/BenFrohman/./actions/workflows/layout.yml) [![Lean header](https://github.com/BenFrohman/./actions/workflows/lean-header.yml/badge.svg?branch=gateaux-pairing)](https://github.com/BenFrohman/./actions/workflows/lean-header.yml) [![Lean build and axiom audit](https://github.com/BenFrohman/./actions/workflows/lean.yml/badge.svg?branch=gateaux-pairing)](https://github.com/BenFrohman/./actions/workflows/lean.yml) [![Paper build](https://github.com/BenFrohman/./actions/workflows/paper.yml/badge.svg?branch=gateaux-pairing)](https://github.com/BenFrohman/./actions/workflows/paper.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718) (ORCID 0009-0006-7068-3718). Licensed under [Apache-2.0](LICENSE); see [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff).


## Current official CI kernel certificate

[certificates/kernel-certificate-run48288413612-572e8be8/](certificates/kernel-certificate-run48288413612-572e8be8/) holds the unmodified CI artifact from [run 48288413612](https://github.com/BenFrohman/frohmanian-tether-geometric/actions/runs/48288413612) on commit `572e8be8` (gateaux-pairing), whose Lean sources match this branch. Quoted from its files:
- `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- `Build completed successfully (2714 jobs).`
- `RESULT: 0 hits`
- `AUDIT PASS: 529 theorems in 22 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- `RESULT: 24 of 24 modules replayed through the kernel, 0 failures`

The earlier certificate files in `certificates/` (run 43937807777) are kept unchanged as history.

## Kernel certificate

[certificates/CERTIFICATE.md](certificates/CERTIFICATE.md): commit `282f197`, `leanprover/lean4:v4.30.0-rc1`. `lake build` passes; the sorry/axiom scan finds 0 hits; **529 theorems depend only on `propext`, `Classical.choice`, `Quot.sound`**; 24 of 24 modules replayed through the kernel, 0 failures ([CI run](https://github.com/BenFrohman/frohmanian-tether-geometric/actions/runs/43937807777)).

Lean 4 formalization and manuscript for *The Frohmanian Tether on SDiff(𝕋³): A Metriplectic
Correction, Its Canonicity, and an Obstruction to Damping* (Benjamin Stanley Frohman).

## Scope (read this first)

**This repository does not prove global regularity of the 3D Navier–Stokes equations and makes no
claim toward the Clay Millennium Problem.** All results about the full program are *conditional
implications*: every open assumption is an explicit Lean hypothesis.

What is formalized:

* The tether kernel `TetherKernel` (a symmetric quadratic metric correction to the Arnold
  Lie–Poisson bracket) and the conditions (C1)–(C3).
* C1 (coadjoint invariance): conditional on `SDiffActionHyp.casimir_invariant` and
  `TetherIntegralPreserved` (open).
* C2 (degeneracy w.r.t. kinetic energy): conditional on `KineticEnergyDerivIsVelocity` (open),
  `div u = 0`, finite kinetic energy.
* C3 (controllable negative feedback): unconditional (`tetherKernel_C3`).
* Canonicity: uniqueness only within the restricted kernel class and under the explicit
  hypotheses of `uniqueness_of_minimal_tether` — not an unconditional uniqueness theorem.
* **Obstruction to damping (proved):** C2 plus symmetry force `T(M,H) = T(H,M) = 0` for every
  functional `M` (`Combined.tetherKernel_left_H_zero`). The tether's damping coefficient is 0,
  so nothing in the geometric layer supplies the rate or closing-bound hypotheses.
* `ConcreteSDiff`: a concrete subgroup of measurable, measure- and divergence-preserving
  permutations of 𝕋³ with Casimir invariance.
* Classical bracket antisymmetry and `{H,H}_cl = 0` (`ArnoldGeometric`), vorticity scaling
  (`ScalingIdentities.vorticity_rescale`). The full tethered bracket is **not** antisymmetric.
* Terminology: the classical Lie–Poisson bracket is antisymmetric (`classicalBracket_antisymm`)
  and satisfies Jacobi (cited, Arnold 1966; not formalized), which makes it Poisson and makes
  coadjoint orbits its symplectic leaves. The tethered sum is metriplectic and does not have the
  same leaves: `{F,F}_tethered = T(F,F) = −κ‖ω‖²∫|Π_u δF|² ≤ 0` (`classicalBracket_self`,
  `tetherKernel_quadratic_form`, `tetherKernel_C3`). "Not identically zero" for the integrated
  `TetherKernel` is stated, not machine-checked. See `notes/geometric_skeleton.md`.

## Open assumptions (hypotheses of `Combined.combined_conditional_capstone`)

`SDiffActionHyp`, `TetherIntegralPreserved`, `KineticEnergyDerivIsVelocity` (likely false as
stated: the Gateaux representative of ½∫|BS ω|² is the stream function, not the velocity),
`IsCoadjointMotion`, projection factorization ⇒ density, weight/saturation/non-degeneracy
hypotheses, `FrohmanianTetherRate` and `FrohmanianTetherClosingBound` (unsupported under the
symmetric C2 design; Clay-equivalent in strength), the BKM continuation criterion, Kato
uniqueness, and a Kato local-existence witness. BKM and Kato are cited, not formalized.

## Build

```
lake exe cache get   # Mathlib v4.30.0-rc1
lake build
lake env lean scripts/AxiomAudit.lean
```

Build: 2712 jobs, zero `sorry`, zero `sorryAx`. `scripts/AxiomAudit.lean` checks all 519
theorems in `FrohmanianTether.*`: only `propext`, `Classical.choice`, `Quot.sound`.

## Contents

* `FrohmanianTether/` — Lean modules (extracted from the author's NS_Millennium_Proof project,
  branch `sdiff-abstract-action`, commit `0c9cfdb`).
* `manuscript/main.tex`, `manuscript/main.pdf` — the paper.
* `paper/tether_holds_nothing.tex`, `paper/tether_holds_nothing.pdf` — the 4 November 2026 note *A Tether That Holds Nothing* (full source; CC BY 4.0, see `paper/LICENSE-CC-BY-4.0`).

## License

Code is licensed under Apache 2.0 (see `LICENSE`). The note *A Tether That Holds Nothing* in `paper/` is licensed under CC BY 4.0 (see `paper/LICENSE-CC-BY-4.0` and `NOTICE`). Cite via `CITATION.cff`.

## Copyright

© 2026 Benjamin Stanley Frohman.

## Zenodo records: current versions

Zenodo records cited above or linking to this repository, with their concept DOI and the current version on Zenodo. Version DOIs cited elsewhere in this README for a specific earlier version are left as they were.

- A Tether That Holds Nothing: Energy-Null Metriplectic Corrections and the Vanishing Enstrophy Contribution on T^3: concept DOI (all versions) [10.5281/zenodo.23971658](https://doi.org/10.5281/zenodo.23971658); current version 1.1.0 (2026-11-23) [10.5281/zenodo.24489575](https://doi.org/10.5281/zenodo.24489575).
- The Frohmanian Tether on SDiff(𝕋³): A Metriplectic Correction, Its Conditional Canonicity, and an Obstruction to Damping: concept DOI (all versions) [10.5281/zenodo.23956935](https://doi.org/10.5281/zenodo.23956935); current version 4 (2026-11-05) [10.5281/zenodo.23990195](https://doi.org/10.5281/zenodo.23990195).
- Vorticity-Direction Regularity Criteria and the Projection Gap of the Frohmanian Tether: A Conditional Note: concept DOI (all versions) [10.5281/zenodo.23972419](https://doi.org/10.5281/zenodo.23972419); current version (2026-11-05) [10.5281/zenodo.23972420](https://doi.org/10.5281/zenodo.23972420).
