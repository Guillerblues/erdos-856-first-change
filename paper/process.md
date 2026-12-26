# How this work was produced

**Question.** Erdős problem 856 asks how fast the largest reciprocal sum grows, and
several papers already study that. The project looked instead for exact statements
about small $N$. It asked when the initial optimal set changes for the first time, why
it changes, and what replaces it.

**People and systems.** Guillermo J. Pérez Alberto (Guillerblues on GitHub) chose the
direction, decided what to present and is responsible for the result. AI agents produced the mathematics, the code and the
text.

* Codex with GPT-6.3 Astra wrote the first proof on paper for general $k$ and the
  first programs that search for the thresholds. Claude Opus 5.6 reviewed that proof.
* Codex with GPT-6.3 Astra also wrote an earlier Lean proof of the case $k=3$. It is
  published elsewhere and is not used here.
* Claude Opus 5.6, working in Claude Code, reorganized the argument, wrote the Lean
  proof for general $k$, adapted the verification script from the earlier programs,
  and wrote the paper and the documentation.

**From paper to Lean.** The Lean proof keeps the plan of the first proof. Suppose that an
optimal set omits an integer $x$ with $k-2$ prime factors. Adding $x$ creates forbidden
tuples, and their least common multiples form a primitive set after division by $x$. At
the threshold $T$ all critical integers share the multiple $T$ itself.
Counting it once shows that only one integer can be omitted, and an integrality
argument excludes ties. Three things changed.

1. Forbidden tuples are described by the pairwise coprime divisors that their members
   lack. Questions about least common multiples then become counts of disjoint sets of
   primes.
2. The numerical information about $N$ is that it is at most five times the product of
   any $k-2$ primes greater than 5. For $k\le4$ one step also uses $N\le5x$.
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
published most of these results on 23 December, without a formal proof, starting from the
case $k=3$ published by the author as Guillerblues. An earlier search on the same day had missed it. We then added the
references and rewrote every statement about novelty. The Lean files did not change. The paper
and the README say what remains new.

**Version 2 of the paper.** The first version was signed with the user name Guillerblues, and
the second gives the author's name. The automated check of aiXiv listed the first version
without asking for changes and made three comments. Each one was compared with the sources
and with the proof before editing. On page 127 of his 1970 paper Erdős states only
$o(\log N)$, but his argument gives $O_k(\log N/\log\log N)$, and the paper now says both.
Proposition 14 now states the rank of $x$, and it assumes the additional bound $N\le5x$
only for $k\le4$, where the proof uses it. A direct computation confirmed the new statement for $k=3$ and $k=4$.
The argument with Mertens' theorem in Section 7 is valid for all sufficiently large $k$. The
paper now separates it from the result for every $k\ge10$, which is due to Bitmatico. The
theorems and the Lean files did not change.

**Review of version 2.** On 26 December 2026 GPT-6.3 Astra read the second version line by
line in a new session. It checked every proof, recomputed the numbers with its own programs, compared the paper with the Lean statements
without compiling them, and compared the citations with the sources. It found no error in
the proofs. It asked for seven corrections to the wording, the stated hypotheses, the scope
of the computations and the references, and all of them were made. This is not an
independent review, because the same model had written the first proof.

**The PDF.** There was no TeX system on the machine used. The PDF was made from
`main.tex` by a small program that converts the text to HTML with MathML and prints
it with a browser. A LaTeX build of the same source will have different page breaks.
