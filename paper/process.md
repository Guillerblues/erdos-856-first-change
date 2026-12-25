# How this work was produced

**Question.** Erdős problem 856 asks how fast the largest reciprocal sum grows, and
several papers already study that. The project looked instead for exact statements
about small $N$. It asked when the initial optimal set changes for the first time, why
it changes, and what replaces it.

**People and systems.** Guillerblues chose the direction, decided what to present and
is responsible for the result. AI agents produced the mathematics, the code and the
text.

* Codex with GPT-6.3 Astra wrote the first proof on paper for general $k$ and the
  first programs that search for the thresholds. Claude Opus 5.6 reviewed that proof.
* Codex with GPT-6.3 Astra also wrote an earlier Lean proof of the case $k=3$. It is
  published elsewhere and is not used here.
* Claude Opus 5.6, working in Claude Code, reorganized the argument, wrote the Lean
  proof for general $k$, adapted the verification script from the earlier programs,
  and wrote the paper and the documentation.

**From paper to Lean.** The Lean proof keeps the plan of the first proof. An omitted
integer $x$ is compared with its multiples, which form a primitive set after division
by $x$. At the threshold $T$ all critical integers share the multiple $T$ itself.
Counting it once shows that only one integer can be omitted, and an integrality
argument excludes ties. Three things changed.

1. Forbidden tuples are described by the pairwise coprime divisors that their members
   lack. Questions about least common multiples then become counts of disjoint sets of
   primes.
2. The only numerical information about $N$ is that it is at most five times the
   product of any $k-2$ primes greater than 5.
3. The first proof used Bertrand's postulate to bound integers with repeated prime
   factors. The present one only needs three pairwise coprime numbers below $6u$.

**What was checked.** A complete Lake build succeeds with Lean 4.37.1. Its only warnings
are the nine placeholders in `Challenge.lean`. The axiom report lists only the three
standard axioms. The nine statements in `Challenge.lean` and `Solution.lean`,
and all the definitions they use, were printed with every implicit argument and are
identical. On 25 December 2026 the mechanical verification used by the Palomar registry
passed on GitHub Actions. It includes Comparator and two kernels other than Lean's own. The
Python script recomputes the thresholds for $3\le k\le10$ with exact
arithmetic and confirms the optimal sets from the definition for small $N$. Nobody
outside the project has reviewed this version.

**Related work found late.** The first proof on paper is dated 21 December 2026 and was not
published. On 25 December, when the Lean proof was complete, we found that Bitmatico had
published a proof by hand of most of these results on 23 December, starting from the case
$k=3$ of Guillerblues. An earlier search on the same day had missed it. We then added the
references and rewrote every statement about novelty. The Lean files did not change. The paper
and the README say what remains new.

**The PDF.** There was no TeX system on the machine used. The PDF was made from
`main.tex` by a small program that converts the text to HTML with MathML and prints
it with a browser. A LaTeX build of the same source will have different page breaks.
