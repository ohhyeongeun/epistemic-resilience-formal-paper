# Democratic Epistemic Resilience and Defensive Cognitive Security

**A Formal Lean 4.37.1 Model and Interdisciplinary Synthesis (Working Paper)**

- **Author:** 오현근 / Hyeon-Geun Oh (吳賢根)
- **Affiliation:** Department of Cadastral Science, Cheongju University, Cheongju, Republic of Korea
- **ORCID:** https://orcid.org/0009-0007-6327-2520
- **Date:** 2026-12-24
- **Languages:** [한국어 (original)](paper/paper.pdf) · [English](paper/paper.en.pdf) · [简体中文](paper/paper.zh.pdf) (translations build with XeLaTeX)
- **Dual License:** **MIT** (`lean/`, `scripts/`) | **CC-BY-4.0** (`paper/`, `README.md`, figures)

## Overview & Strict Defensive Framing

This repository hosts a balanced, non-partisan, strictly **defensive** working paper synthesizing 10 domestic and international academic papers on conspiracy beliefs, digital polarization, media agency, institutional trust, and democratic resilience. It focuses solely on how democratic societies can make public thinking *safer* and more resilient without authoritarian censorship or epistemic paternalism—never as an operational manipulation or disinformation-targeting playbook.

All claims about political events, media ecosystems, or partisan actors in the paper are explicitly attributed to the cited authors, with no scoring or ranking of political parties or candidates.

## Repository Structure

```text
├── README.md
├── LICENSE
├── CITATION.cff
├── lean/
│   ├── lean-toolchain                  # leanprover/lean4:v4.37.1
│   └── EpistemicResilience.lean        # Formally verified internal invariants
├── scripts/
│   ├── simulate_epistemic_resilience.py # Reproducible SYNTHETIC simulation & figures
│   └── test_simulation.py              # Unit tests mirroring Lean invariants
└── paper/
    ├── paper.tex                       # LuaLaTeX source (Korean + English abstract)
    ├── references.bib                  # Verified bibliography (no fabricated DOIs)
    └── figures/                        # Generated plots & synthetic summary JSON
```

## Formal Verification Scope (Lean 4.37.1)

`lean/EpistemicResilience.lean` verifies **internal algebraic and logical invariants** of an abstract discrete-time epistemic-resilience model using exact natural-number arithmetic (`0 errors`, `0 sorry`, `0 custom axioms`, exit code `0`):
- Boundedness (`traj_bounded`)
- Monotonicity in initial vulnerability (`traj_mono_state`)
- Anti-monotonicity in defensive damping (`step_anti_damping`)
- Official-response backfire non-improvement (`backfire_never_improves`)
- Safe-zone invariance under the resilience condition (`safe_invariance`)
- Monotone non-increasing recovery (`traj_nonincreasing_of_resilient`)
- Finite-time absorption at zero under strict resilience (`traj_reaches_zero_of_strict`)
- Defensive policy dominance (`traj_dominance`)

**Scope Disclaimer:** These proofs establish *internal* mathematical/logical invariants only. They do **not** establish empirical political, sociological, psychological, or cryptographic validity.

## Synthetic Simulation Disclaimer

`scripts/simulate_epistemic_resilience.py` produces a **synthetic numerical illustration** only (not empirical survey data). Run locally with:

```bash
python3 -m scripts.simulate_epistemic_resilience
python3 -m unittest scripts/test_simulation.py -v
```

## Compiling the Paper (LuaLaTeX + BibTeX)

```bash
cd paper
lualatex paper.tex
bibtex paper
lualatex paper.tex
lualatex paper.tex
```

## AI Assistance Disclosure

AI-based large language model assistance was used for structural drafting, literature metadata verification, Lean 4.37.1 proof drafting, Python synthetic simulation scripting, and LaTeX typesetting. The author bears final responsibility for reviewing all citations, formal verification outputs, simulation code, and neutrality/attribution standards.
