# Where Does Employment Matter along the Wealth Distribution?

*Information and Aggregation in a Heterogeneous-Agent Economy*

**Linwei Song** · University of New South Wales (UNSW Sydney) · 1 January 2027

[![Lean and Python verification](https://github.com/Weittgenstein/hank-wealth-employment/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Weittgenstein/hank-wealth-employment/actions/workflows/verify.yml)
[![Working paper v1.0.0](https://img.shields.io/badge/working_paper-v1.0.0-126c71)](https://github.com/Weittgenstein/hank-wealth-employment/releases/tag/v1.0.0)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25866601.svg)](https://doi.org/10.5281/zenodo.25866601)

**[Paper · 21 pages](paper/distribution.pdf)** · **[Appendix · 88 pages](paper/distribution-online.pdf)** · **[Proof guide](PROOFS.md)** · **[Replication](REPLICATION.md)** · **[Cite](#citation)**

An analyst knows the entire wealth distribution, employment shares, and the first two wealth moments in each employment group. How much does the analyst still need to know about **who is unemployed at each level of wealth**?

We move the same change in unemployed mass between two wealth intervals. Prices are unavailable to the analyst. The analyst receives one report before public shocks arrive and observes those shocks as they unfold over a year.

![A four-panel diagram. In the low class the assignment varies only near the borrowing limit. In the high class the same signed change occurs only near mean wealth.](paper/overview.svg)

## Why location matters

Close to zero wealth, shifts in employment move the times when households exhaust their savings. Market clearing transmits this timing to inflation. Where the saving response is analytic, a few statistics can describe it much more precisely. Both populations contain households that reach the borrowing constraint.

For an initial report of $B$ bits, [Theorem 1](manuscript/candidate/distribution-body.tex) compares worst-case root mean squared errors over the year. Each statement holds for inflation, aggregate consumption and mean marginal utility separately.

| Location of missing employment data | What is proved |
|---|---|
| Very near the borrowing limit | Matching upper and lower bounds of order $(1+B)^{-2}$ |
| Near mean wealth | An upper bound $K\exp(-c\sqrt B)$, with no matching converse |

[Theorem 2](manuscript/sections/budget.tex) treats larger population classes and different ways to measure them. [Theorem 3](manuscript/appendix/smooth.tex) shows how additional regularity of low-wealth densities sharpens recovery.

**Scope.** In the hard example the perturbation lies below $2\times 10^{-10}$ of mean wealth. The comparison concerns asymptotic information costs. Equal shifts of mass give unequal changes in conditional unemployment rates because local wealth densities differ by a factor of 49. The analysis gives no estimate of the policy effect of removing a borrowing constraint.

## Verify the results

[Download the release](https://github.com/Weittgenstein/hank-wealth-employment/releases/tag/v1.0.0) or clone this version. On Linux with GNU coreutils and Python 3.11 or newer, try one calculation first.

```bash
git clone --depth 1 --branch v1.0.0 https://github.com/Weittgenstein/hank-wealth-employment.git
cd hank-wealth-employment
sha256sum --quiet --check SHA256SUMS
python3 -IB verification/verification17/spread/spread.py
```

Look for the initial price contrast of at least 0.1179113 annualized basis points. It is a benchmark used in the proof. With **Lean 4.37.0-rc2** and Std installed, run `python3 -IB replication/run.py verify` for the 24 checks. To reproduce the PDFs as well, install GNU Make and **Tectonic 0.17.0**, [prepare its cache](REPLICATION.md), then run `make complete`. The [workflow](.github/workflows/verify.yml) replays the computational checks and compares regenerated TeX and SVG files. PDF production is part of the local full build.

| Start here | Contents |
|---|---|
| [Proof guide](PROOFS.md) · [Literature](audit/literature.md) | The main argument, proof dependencies and comparisons with earlier work |
| [Paper source](paper/distribution.tex) · [Appendix source](paper/distribution-online.tex) | Standalone LaTeX. Edit the [modular sources](manuscript/) to regenerate them. |
| [Lean coverage](audit/lean.md) · [Axiom report](verification/axioms.tsv) | Formal statements, their inputs and dependencies. The stochastic and equilibrium proofs require the written appendix. |
| [Claim index](audit/claims.json) · [Label index](audit/candidates.json) | Machine-readable map from paper and appendix labels to proofs and checks |

## Authorship and AI

This working paper has not undergone journal or conference peer review. Generative AI, including OpenAI Codex, played a substantial role in research, mathematical arguments, proof writing, literature comparisons, formalization, software and exposition. Separate critiques used Gemini Neon. Linwei Song is responsible for the work. See [the full disclosure](TRANSPARENCY.md) and the section before the paper's references.

## Related paper

[How Many States Are Needed to Forecast Inflation?](https://github.com/Weittgenstein/hank-inflation-forecasting) shares the annual primitives, model description and parts of the verification code. It holds the starting population fixed and asks whether today's information can replace past price observations in forecasting inflation. Here the initial population is unknown and the target is an equilibrium path. Each repository supplies its own proofs and runs independently.

## Citation

Cite the working paper for the results. If you use the proofs or code, also cite the specific archive below. The [version DOI](https://doi.org/10.5281/zenodo.25866602) identifies v1.0.1. The [concept DOI](https://doi.org/10.5281/zenodo.25866601) covers all versions.

```bibtex
@misc{Song2027Employment,
  author = {Song, Linwei},
  title = {Where Does Employment Matter along the Wealth Distribution? Information and Aggregation in a Heterogeneous-Agent Economy},
  year = {2027},
  note = {Working paper, version 1.0.0, University of New South Wales (UNSW Sydney)},
  url = {https://github.com/Weittgenstein/hank-wealth-employment/releases/tag/v1.0.0}
}

@misc{Song2027EmploymentArchive,
  author = {Song, Linwei},
  title = {Where Does Employment Matter along the Wealth Distribution? Information and Aggregation in a Heterogeneous-Agent Economy --- Paper, appendix and replication materials},
  year = {2027},
  version = {1.0.1},
  publisher = {Zenodo},
  note = {Replication archive, version 1.0.1},
  doi = {10.5281/zenodo.25866602},
  url = {https://doi.org/10.5281/zenodo.25866602}
}
```

[CITATION.cff](CITATION.cff) · [BibTeX](CITATION.bib) · [Archive v1.0.1](https://github.com/Weittgenstein/hank-wealth-employment/releases/tag/v1.0.1) · [Version history](CHANGELOG.md). For verification results, identify the tag or commit used. Please [report an error](https://github.com/Weittgenstein/hank-wealth-employment/issues/new) with that version and the relevant theorem, file or command.

## License

Copyright 2027 Linwei Song. The paper, appendix, figures and documentation use [CC BY 4.0](CC-BY-4.0.txt). The code, Lean files and verification materials use [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for scope.
