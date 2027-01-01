# Where Does Employment Matter along the Wealth Distribution?

*Information and Aggregation in a Heterogeneous-Agent Economy*

This source kit reproduces the working paper and its technical appendix from a clean directory. The examples use constructed populations. No external data, credentials, Git metadata or companion article are needed.

## Build

Use one CPU, GNU Make, GNU sha256sum, Python 3.11 or later with assertions enabled, Lean 4.37.0-rc2 with Std and Tectonic 0.17.0. Set LEAN and TECTONIC to executable paths if necessary. The tested standard TeX bundle is v33 with ID `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`. Offline compilation requires the bundle in the Tectonic cache. To populate an empty cache on a connected machine, first run `python3 -IB replication/editions.py`, then run Tectonic locally with `--untrusted` on build/distribution.tex and build/distribution-online.tex.

Extract the archive into a fresh directory. Run `make complete`. It checks the SHA256SUMS manifest and tool versions, replays the listed Python and Lean jobs in sequence, and builds the paper and appendix offline. To build only the documents use `make candidates`. The expected outputs are build/distribution.pdf, build/distribution-online.pdf and their standalone TeX sources with the same base names. The default SOURCE_DATE_EPOCH for the PDF builds is 1798761600 in UTC.

## Evidence and limits

- The appendix opens with a guide. [Locations](audit/candidates.json) give labels in the paper followed by labels in its appendix. [Claims](audit/claims.json) specify scope, proof dependencies and the use of each verification file. [Literature comparisons](audit/literature.md) give sources and version information.
- The [figure generator](replication/figures.py) plots a signed employment perturbation from the third derivative of a polynomial. It checks the derivative identity at rational nodes and the first three moment cancellations exactly. The two locations use the same vertical scale. Interpolation and rounding are for display only.
- The [job registry](replication/jobs.json) uses paths relative to verification/. The optional `python3 -IB replication/run.py verify budget` selects all jobs here, including shared files. Use `make complete` for the integrity check, full axiom report and typesetting. The annual bound and a separate test of a size-weighted quantile calculation share one reference output. The latter is auxiliary. The recovery theorem uses the single bounded coordinate in the appendix. The initial inflation contrast uses verification17/spread/spread.py with the supplied cohort calculations. The separate quotation exercise in its output is auxiliary.
- The stability check authenticates eight inputs against the digest of the 19-entry manifest supplied here. To check all 19 entries separately, run `(cd verification && sha256sum --check results/manifest17.sha256)`. The top-level SHA256SUMS covers the entire package.
- The [formal coverage index](audit/lean.md) describes mathematical inputs and limits. A full run writes build/axioms.tsv and individual logs. All theorem reports are checked against the allowed dependencies propext, Classical.choice and Quot.sound. Shared files include auxiliary declarations. The economic conclusions also require the analytical arguments in the appendix, including stochastic bounds, contact timing, transmission through equilibrium and the information lower bounds.
## Reproduce the repository version

The public repository also includes assembled copies in `paper/`, the reference axiom report and the README diagram. The smaller replication tarball in the release contains the sources needed for the paper, its appendix and the computational checks. Its own README and checksum list apply inside the extracted tarball.

The Lean version manager [elan](https://github.com/leanprover/elan) can install the compiler named in [lean-toolchain](lean-toolchain). The Lean files import only Std. To run the checks on a machine without TeX, use the following commands from the repository root.

```bash
sha256sum --strict --check SHA256SUMS
elan toolchain install "$(cat lean-toolchain)"
python3 -IB replication/run.py verify
cmp build/axioms.tsv verification/axioms.tsv
python3 -IB replication/illustration.py
cmp build/overview.svg paper/overview.svg
```

For a full build, use [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0) and the cached resources described above. If the cache is empty, assemble the sources as above and run Tectonic once on each main and appendix file to populate it. Keep the generated files under `build/`. The following commands check the local build against the deposited copies.

```bash
make complete
for file in paper/*.tex paper/*.pdf; do cmp "$file" "build/${file##*/}"; done
```

An identical PDF presupposes the tested toolchain, bundle and timestamp. If an output differs, first compare the TeX inputs and tool versions. The original run used x86-64 Linux and Python 3.12. The [workflow](.github/workflows/verify.yml) checks all registered jobs and regenerates the TeX sources and overview figure without a TeX installation.

A digest check detects changed files relative to a manifest. For provenance, use the release tag or record the commit hash of your checkout. When checking release downloads, use the release checksum list with the attached files only. The source tree and the replication tarball each carry a separate list.
