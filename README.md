# The first change of the optimal set in harmonic LCM avoidance

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Statements](Challenge.lean) · [Final theorems](Solution.lean) · [Proof library](FirstChange) · [Recomputation](scripts/verify.py)

Take a set of integers between 1 and $N$ that contains no $k$ distinct members with
the same pairwise least common multiple. How large can its sum of reciprocals be?
[Erdős problem 856](https://www.erdosproblems.com/856) asks how this maximum grows
with $N$. This repository settles a different question about the same maximum. For
every $k\ge3$ it determines the unique optimal set for all $N$ up to an explicit
threshold $T_k$, and the unique optimal set at the threshold. The proof is checked
in Lean 4. The growth question stays open here.

The intended readers work in combinatorial and extremal number theory, on problems
about divisibility, primitive sets and sunflower-type configurations.

## Result

Call a set *admissible* if it contains no $k$ distinct members with the same pairwise
least common multiple. An admissible subset of $[1,N]$ with the largest sum of
reciprocals is *optimal*. Let $\omega(n)$ be the number of distinct primes dividing
$n$, and let $B_N$ consist of the integers $1\le n\le N$ with $\omega(n)\ne k-1$.

An integer $x$ is *critical at $N$* if $\omega(x)=k-2$ and the primes $p\le N/x$ that
do not divide $x$ have reciprocal sum greater than 1. The *threshold* $T_k$ is the
least $N$ at which some integer is critical.

* For $N<T_k$, the set $B_N$ is the only optimal set.
* At $N=T_k$, one integer $x$ is replaced by its multiples $xp$, where $p$ runs
  through the primes up to $T_k/x$ that do not divide $x$. This is again the only
  optimal set.

The reason is an exchange. If $\omega(y)=k-1$, then $y$ and the $k-1$ quotients that
lose one prime of $y$ completely form a forbidden tuple. So $y$ can be used only if one of the
quotients, say $x$, is given up. Giving up $x$ costs $1/x$. Its multiples $xp$ bring
in $1/x$ times the reciprocal sum of the available primes $p$. So the replacement
increases the total exactly when that sum exceeds 1. At the threshold the paper proves
that the new set is admissible.

| $k$ | $T_k$ | integer $x$ that is replaced | multiples added |
| --- | --- | --- | --- |
| 3 | 35 | 7 | 3 |
| 4 | 385 | 7·11 | 3 |
| 5 | 5005 | 7·11·13 | 3 |
| 6 | 85085 | 7·11·13·17 | 3 |
| 7 | 1616615 | 7·11·13·17·19 | 3 |
| 8 | 37182145 | 7·11·13·17·19·23 | 3 |
| 9 | 1078282205 | 7·11·13·17·19·23·29 | 3 |
| 10 | 30898362495 | 3·5·7·11·13·17·19·23 | 51 |

Lean proves that $T_3=35$ and $T_4=385$, that 7 is replaced by 14, 21 and 35 for
$k=3$, and that $T_{10}$ is smaller than the next number in the pattern
$5\cdot7\cdot11\cdots$. For $k=4$ the entry $x=7\cdot11$ follows from Lemma 19 of the
paper, because 5 is the only prime factor of 385 that is at most 5. The other entries
come from the Python script.

## Earlier work

* The case $k=3$ was published by the author, as Guillerblues, on the
  [Left to Solve wiki](https://wiki.lefttosolve.com/api/lemmas/2f3620ba53fcaa3dc876), with a
  different and purely finite proof.
* [Henriksson](https://doi.org/10.5281/zenodo.25377434) determined the maximum for $k=4$ and
  $N=30$, which is a case of the first statement above.
* [Bitmatico](https://doi.org/10.5281/zenodo.25561431) extended the argument for $k=3$ to every
  $k$ and published it on 23 December 2026, without a formal proof. That text defines the same
  threshold, proves the first statement above, and shows that
  $T_k\le5\cdot7\cdot11\cdots p_{k+1}$, with strict inequality for all $k\ge10$. At the
  threshold it proves uniqueness on the condition that only one integer is critical there,
  and it checks this condition by computer for $k\le62$.

We found Bitmatico's text after completing the proof in this repository. Two things are new
here as far as we know. One is the unique optimal set at the threshold for every $k$, without
that condition. The other is the formal proof.

Exact maxima for $k=3$ and larger $N$ have been computed by Bitmatico ($N\le104$),
[David Balsa](https://github.com/davidbp87-droid/erdos-856-f3-exact) ($N\le88$),
[rolottr](https://github.com/rolottr/erdos-856-f3-exact-200) ($N\le200$) and
[Aleznox](https://github.com/Aleznox/erdos-856) (five values of $N$ up to 300). We have not
checked those computations.

## The nine compared theorems

All declarations are in the namespace `FirstChange856`. The first five hold for every
$k\ge3$.

| Declaration | Statement |
| --- | --- |
| `exists_threshold` | The threshold $T_k$ exists. |
| `threshold_le` | $T_k$ is at most five times the product of any $k-2$ distinct primes greater than 5. |
| `before_threshold` | For $0\le N<T_k$ the set $B_N$ is the unique optimal set. |
| `at_threshold` | Let $T=T_k$. There are a squarefree integer $x$, critical at $T$, and a prime $q$ not dividing $x$ with $T=xq$, such that replacing $x$ in $B_T$ by the multiples $xp$, for primes $p\le q$ not dividing $x$, gives the unique optimal set. The gain of $x$ is the reciprocal sum of these primes minus 1, divided by $x$. It is strictly larger than the gain of any other integer critical at $T$, and it equals the increase of the optimum from $T-1$ to $T$. |
| `first_change` | $T_k$ is the least $N$ for which $B_N$ is not the unique optimal set. |
| `threshold_three` | $T_3=35$. |
| `threshold_four` | $T_4=385$. |
| `triples_at_thirty_five` | For $k=3$ the unique optimal set at 35 is $B_{35}$ with 7 replaced by 14, 21 and 35. The optimum increases there by exactly $1/210$. |
| `threshold_ten_lt` | $T_{10}<5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29\cdot31$. |

Conventions in the Lean statements:

* `HasEqualLcmTuple k A` says that $A$ contains a forbidden tuple. `f k N` is the
  maximum, defined as a supremum of real numbers.
* `IsUniqueMax k N S` says that $S$ is an admissible subset of $[1,N]$ and that every
  other admissible subset has a strictly smaller sum of reciprocals.
* `N / x` is the integer quotient. This does not change a sum over primes $p\le N/x$.
* $N=0$ is allowed. All sets are then empty.

## Limits

* The growth of the maximum for large $N$, which is what Erdős asked, is not addressed.
* The values of $T_k$ for $5\le k\le9$ and the exact value of $T_{10}$ rest on the
  script and are not proved in Lean. The paper also contains a short remark on
  large $k$ that is not formalized.
* In December 2026 we searched the problem page and its forum, arXiv, Zenodo, GitHub, OEIS,
  the Palomar registry and the public trackers of work on Erdős problems. The section on
  earlier work lists what we found. Such a search does not establish priority, and we do
  not claim it.
* There has been no peer review and no review by a human expert.

## How to check it

The project uses Lean 4.37.1 and Mathlib v4.37.1, pinned by `lean-toolchain` and
`lake-manifest.json`. In a POSIX shell with Elan, Git and Python 3.10 or later:

```sh
lake exe cache get $(sed -n 's/^public import \(Mathlib[^ ]*\).*/\1/p' *.lean FirstChange/*.lean | sort -u)
lake build Solution
lake env lean scripts/Audit.lean
lake build Challenge
python -I scripts/verify.py
```

The first command downloads only the Mathlib files that are needed. After that, the
whole library compiled in about one minute on our machine, with one thread and at
most 2.2 GB of memory.

`Challenge.lean` contains the statements with nine deliberate `sorry` placeholders and
is not imported by the proof. `Solution.lean` and `FirstChange` contain no `sorry`.
`scripts/Audit.lean` prints the axioms behind each theorem. They are `propext`,
`Classical.choice` and `Quot.sound`. The finite checks use `decide +kernel`, so the
Lean kernel evaluates them. `native_decide` is not used.
[comparator.json](comparator.json) lists the nine theorems for
[Comparator](https://github.com/leanprover/comparator).

Comparator needs Linux. The workflow
[palomar-preflight.yml](.github/workflows/palomar-preflight.yml) runs it on GitHub as part
of the mechanical verification of the [Palomar registry](https://palomar-registry.org). The
workflow builds the project on a clean machine, compares the two modules, and checks the
proof again with two other kernels, con-ron and NanoDa. The results are under
[Actions](https://github.com/Guillerblues/erdos-856-first-change/actions).

The script does not use the Lean code. It recomputes the table above by running
through every candidate $x$ with exact arithmetic. For $k=3$ and $N\le45$, and for
$k=4$ and $N\le40$, it also finds all optimal sets directly from the definition.

## Map of the proof

The paper follows the same steps as the Lean proof.

| File | Content | Paper |
| --- | --- | --- |
| [Tuples](FirstChange/Tuples.lean) | Forbidden tuples as sets of pairwise coprime divisors | Lemmas 3 and 4 |
| [PrimeSums](FirstChange/PrimeSums.lean) | Integrality of sums over primes, bound for primitive sets | Lemmas 6 and 7 |
| [Exchange](FirstChange/Exchange.lean) | An omitted integer with $k-2$ primes is critical | Lemma 5, Proposition 8 |
| [Rank](FirstChange/Rank.lean) | Prime factors of integers up to the threshold | Lemmas 9 to 11 |
| [Admissible](FirstChange/Admissible.lean) | $B_N$ is admissible | Lemma 12, Proposition 13 |
| [Swap](FirstChange/Swap.lean) | The replacement set is admissible | Proposition 14 |
| [Critical](FirstChange/Critical.lean) | Existence of the threshold, shape of critical integers | Theorem 1(a), Lemma 16 |
| [Small](FirstChange/Small.lean) | Finite checks for $k=3$, 4 and 10 | Lemma 19, Theorem 2 |
| [Structure](FirstChange/Structure.lean) | The two candidate sets, members with $k-1$ primes | Lemma 15, first half of Proposition 18 |
| [Loss](FirstChange/Loss.lean) | Gains and losses, which are distinct for distinct integers | Lemma 17 |
| [Threshold](FirstChange/Threshold.lean) | The accounting and the optimal sets | Proposition 18, proof of Theorem 1 |
| [Solution](Solution.lean) | The maximum `f` and the final statements | Theorems 1 and 2 |

## Sources and production

The definitions `HasEqualLcmTuple` and `f` are copied from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/856.lean).
The bound for primitive sets also follows from a theorem of
[Banks and Martin](https://math.colgate.edu/~integers/n69/n69.pdf). For the growth
question see [Tang and Zhang](https://arxiv.org/abs/2512.20055),
[Luo, Yang and Zhu](https://arxiv.org/abs/2609.07268) and
[Henriksson](https://doi.org/10.5281/zenodo.25377434). Other authors have formalized
Erdős's upper bound
([PALOMAR-2026-12-14-000054](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000054))
and the bounds of Tang and Zhang
([PALOMAR-2026-12-15-000008](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000008)).
Those results concern large $N$ and do not overlap with this one.

Guillermo J. Pérez Alberto directed the work and is responsible for it. AI agents found
the argument, wrote the Lean proof and the script, and drafted the paper. The
[production notes](paper/process.md) and the [metadata](formalization.yaml) say which
system did what.

The repository is licensed under [Apache-2.0](LICENSE). See also [NOTICE](NOTICE).
