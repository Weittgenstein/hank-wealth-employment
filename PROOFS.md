# How to check the wealth location comparison

[Paper](paper/distribution.pdf) · [Technical appendix](paper/distribution-online.pdf) · [Formal coverage](audit/lean.md) · [Related work](audit/literature.md)

Start with [Theorem 1 and Figure 1](manuscript/candidate/distribution-body.tex). Imagine knowing the entire wealth distribution and both employment groups' first two wealth moments. The missing information is how employment is assigned within a narrow wealth interval. What changes if we move that uncertainty from near zero to near mean wealth?

The analyst receives one initial record, then observes public shocks as they arrive. Endogenous prices are unavailable. The loss is the worst root mean squared error over admissible initial populations, integrating over the year, public shocks and randomization. The results apply separately to inflation, aggregate consumption and mean marginal utility.

## What is held fixed?

[Appendix B.17](manuscript/appendix/contact.tex) constructs the two population classes. Within a cell, mass added to the unemployed group is removed from the employed group at the same wealth. Three integrations by parts preserve mass and the first two moments. The two classes move the same signed mass at different locations. Because the baseline wealth densities differ, the changes in local unemployment probabilities differ by a factor of 49.

The low interval is $[s^2,2s^2]$ with $0<s<10^{-5}$ and mean wealth one. Both classes contain households who exhaust their savings. The comparison concerns asymptotic information costs. It gives neither a practical ranking for a particular survey budget nor a policy effect of removing the borrowing limit.

## Follow the two sides of the comparison

For a record of $B$ bits alone, the low class has error of order $(1+B)^{-2}$. The high class has an upper bound $K\exp(-c\sqrt B)$, with no matching converse.

| Proof step | Why it matters |
|---|---|
| [Initial price contrast](manuscript/appendix/contrast.tex) | A separate pair of populations provides a benchmark with a nonzero initial pricing term. This supplies a starting point for the matched construction. |
| [Public variation](manuscript/appendix/regularity.tex) and [first contact](manuscript/appendix/clock.tex) | For households still unemployed, changes in the square root of initial wealth control the spacing of early arrivals at zero. |
| [Transmission through market clearing](manuscript/appendix/contact.tex) | An adapted test distinguishes the timing of arrivals. The proof then tracks the price response through equilibrium feedback, including the current denominator in the inflation formula. |
| [Counting distinguishable reports](manuscript/appendix/packing.tex) | Separation of equilibrium paths translates into a lower bound for the error of any admissible reporting rule. Even giving the decoder future public innovations after the initial report preserves that bound. |
| [High wealth responses](manuscript/appendix/rich.tex) and [fast recovery](manuscript/appendix/tail.tex) | Fixed aggregate debt cancels a common linear term. An analytic remainder allows rapid approximation when the joint subpopulation below 0.95 is known, even with unbounded wealth above it. |

## How far do the rates extend?

**Theorem 2.** The [information rules](manuscript/sections/budget.tex) allow $q$ simultaneous deterministic continuous statistics followed by bits, or $q$ adaptive bounded linear queries with interspersed bits. Under either protocol, [signed integration](manuscript/appendix/secants.tex), [construction of a feasible proxy](manuscript/appendix/recovery.tex) and [forward stability](manuscript/appendix/forward.tex) give the matching upper bound of order $(1+q+B)^{-2}$ on the full annual classes. The [reverse estimate](manuscript/appendix/reverse.tex) concerns a joint norm.

**Theorem 3.** A [regularity restriction](manuscript/appendix/smooth.tex) on the initial wealth densities within each employment group below 0.95 gives the sharper rate $n^{-2}\omega(1/n)$ for a normalized concave modulus $\omega$ and $n=1+q+B$. See separate arguments for [measurement error and samples](manuscript/appendix/noise.tex) and [other ways of choosing questions](manuscript/appendix/protocols.tex).

**Equilibrium premises.** [Appendices B.1–B.6](manuscript/distribution-online.tex) cover the [population restrictions](manuscript/appendix/extended.tex), [households](manuscript/appendix/household.tex), [wealth scaling](manuscript/appendix/variation.tex), [market clearing](manuscript/appendix/pool.tex), [uniqueness class](manuscript/appendix/comparison.tex) and [restart](manuscript/appendix/continuation.tex). The larger domain permits infinite variance subject to a bound on mass and excess wealth outside the central band. Uniqueness requires the stated marginal cost tail condition.

## Trace a calculation

Run the following from the repository root with Python 3.11 or later.

```bash
python3 -IB verification/verification17/spread/spread.py
```

In the [reference output](verification/verification17/spread/results.txt), the first value on the row beginning `t=0,.25,.50,.75` is **0.1179113** annualized basis points. The [script](verification/verification17/spread/spread.py) uses [cohort bounds](verification/verification17/cohort/bounds.py) to enclose the initial inflation difference in B.13. This is a benchmark for the proof. It does not measure the minimax error.

For a formal example, read `Hank.Secants.radiusSlope` in [Gram.lean](verification/aggregation/Gram.lean). It derives a supporting-slope bound from three value estimates. B.16 supplies the estimates and uses the result to control the arrival times.

Use `make complete` with the documented toolchain to replay the [job list](replication/jobs.json) and build both PDFs. The [runner](replication/run.py) writes Lean dependencies to `build/axioms.tsv`. Match the [TeX labels](audit/candidates.json) with the [proof files and scoped checks](audit/claims.json) for the analytic steps that each program assumes.
