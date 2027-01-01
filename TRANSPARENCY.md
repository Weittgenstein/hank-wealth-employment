# Authorship, AI use and limits of verification

**Linwei Song** · University of New South Wales (UNSW Sydney) · [Contact](mailto:linwei.song@student.unsw.edu.au)

This is a research working paper. It has not undergone journal or conference peer review. Responsibility for what is published, including any errors and their correction, rests with the named human author.

## How the work was produced

Linwei Song formulated the research objective, set the requirements for mathematical evidence and replication, organized critical reviews, and chose the scope and form of publication. Generative AI was used extensively in the research and writing. AI agents, including OpenAI Codex, took part in the following work.

- Formulating mathematical claims, developing arguments, searching for counterexamples, finding gaps and changing proofs and statements in response.
- Preparing the English text and technical appendices, comparing the results with published papers and preprints, and working on the bibliography.
- Writing Lean 4 declarations and proofs, Python checks and interval calculations, testing the code and preparing the reproduction instructions.
- Writing code to draw the analytical illustrations and preparing the repository, citation files and release checks.

Separate AI critiques used Gemini Neon, the name reported by the author. These critiques included both specialist assessments and a joint reading of the two related papers. They led to corrections and narrower statements. Complete model identifiers and versions are unavailable for some stages. No claim is made that the author independently rederived every mathematical step. Readers should assess the proofs directly.

## What to verify

The [proof guide](PROOFS.md) identifies the paper's main analytic arguments and the corresponding checks. The [formal coverage index](audit/lean.md) distinguishes hypotheses supplied by the mathematical argument from conclusions checked by Lean. The programs verify specific finite calculations and formal implications. The main economic theorems still rely on written proofs, including stochastic and functional analysis. Passing CI does not certify those arguments, novelty or empirical relevance.

No estimated parameters, synthetic survey responses or confidential records are used. The figures are generated from explicit mathematical expressions. They carry no evidentiary weight of their own.

## Corrections

To report a concern, open an issue with the release tag and a theorem, equation, source path or Lean declaration. For a computation, include the tool versions, exact command and first relevant error. Remove credentials and identifying paths from any logs. For sensitive correspondence use the email above. Please cite a specific release so the text and code under discussion can be recovered.
