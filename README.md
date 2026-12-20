# Beyond the Square-Root Barrier: Sharp Coefficient Inequalities and Extremal Rooted Forests

**A higher-order extension of Hoeffding’s convex-order theorem for Poisson binomial distributions.**

How much can the distribution of a sum of independent coin flips vary if
we know its mean and variance? [Hoeffding’s 1956 theorem](https://doi.org/10.1214/aoms/1177728178)
answers the fixed-mean question. Among sums of $n$ independent Bernoulli
variables with a given mean, equal success probabilities maximize the
expectation of every convex function.

[Corollary 3.2](paper/square_root_barrier.pdf#page=4) gives a comparison for
every $2\le m\le n$. Fix the first $m-1$ moments of the sum $S$.
**One pair of laws gives sharp lower and upper bounds simultaneously**
for every function $f$ whose $m$th forward differences are nonnegative.

$$
\mathbb E f(S_-) \le \mathbb E f(S) \le \mathbb E f(S_+)
\qquad\text{whenever}\qquad \Delta^m f \ge 0.
$$

Here $\Delta f(j)=f(j+1)-f(j)$. The two lists of success probabilities are
unique up to permutation. Individual functions can have ties. At $m=2$
the upper law is binomial. At $m=3$ the constraints fix the mean and variance.

> **Three trials with mean 1 and variance ½.**
> The probability of three successes is at most **1/54** for independent
> trials, attained at probabilities $(1/6,1/6,2/3)$. Among all distributions
> on $\{0,1,2,3\}$ with those same moments, the sharp upper bound is **1/12**.

| Resource | Link |
|---|---|
| Paper | [Beyond the Square-Root Barrier: Sharp Coefficient Inequalities and Extremal Rooted Forests](paper/square_root_barrier.pdf) · [LaTeX source](paper/square_root_barrier.tex) |
| Lean 4 / Mathlib proof | [Coefficient comparison](SquareRootBarrier/Main.lean) · [Strict ratios](SquareRootBarrier/Ratios.lean) · [Gap inequalities](SquareRootBarrier/Consequences.lean) |
| Graph application | [Spectral comparison](SquareRootBarrier/Spectral.lean) · [Triangle-free Laplacian bound](SquareRootBarrier/Forest.lean) |
| Fourier comparison | [Lemma 6.2](SquareRootBarrier/Fourier.lean) |
| Exact examples | [Python checks](scripts/checks.py) |

## From probabilities to coefficients

For success probabilities $p_i$, the generating function of the sum is
$\mathbb E[w^S]=\prod_i(1+p_i(w-1))$. The probability comparison follows
from the nonnegative expansion of coefficient gaps proved in Lean 4.

More generally, fix the first $m-1$ power sums of $n$ numbers in $[0,B]$,
where $B>0$. Among the products $P(z)=\prod_i(1+x_i z)$ with these power
sums, one product minimizes every coefficient and consecutive coefficient
ratio. A second product maximizes them all. For either comparison, dividing
the difference by $z^m$ gives a polynomial with nonnegative coefficients
in powers of $1+Bz$. Its value at zero controls every later coefficient gap.

## Rooted spanning forests

The same products arise from the eigenvalues of graph Laplacians. Among
triangle-free $d$-regular graphs on $2dr$ vertices, the disjoint union of
$r$ copies of $K_{d,d}$ minimizes the number of rooted spanning forests
with **each prescribed number of edges**. At four edges the hexagonal prism
has 32,910 rooted forests and two copies of $K_{3,3}$ have 32,886.
The gap is twice the difference in four-cycle counts. The paper extends
the result to every degree and girth for which the Moore bound is attained.

## Where the square root enters

A bound on $P(x)$ alone can lose a factor of order $\sqrt V$ when estimating
a coefficient at the mean of the tilted distribution, where $V$ is its variance.
The fixed-moment theorem compares the coefficients directly at every index.

Section 6 treats products with no prescribed common moments. Suppose the
difference of their logarithmic derivatives has the positive rational
representation in (6.1), with degree bound $s$. Write $D=\log(P(x)/Q(x))$.
For sufficiently large variance and $0<D\le\log(10\sqrt{1+V})$, at the integer
mean $k=xP'(x)/P(x)$ the paper proves

$$
\frac{[z^k]Q}{[z^k]P} \le e^{-D}\left(1+C_s\frac{D}{\sqrt V}\right).
$$

The correction tends to zero with the gap $D$. This gives strict comparison
above a variance threshold depending only on $s$, even for arbitrarily small
positive gaps. Section 7 gives a pair for which the third coefficient reverses
at small variance.

## Related results

- [Mattner, Theorem 1.1](https://arxiv.org/abs/2204.06040) shows that for each
  test function one can choose an optimizer with at most $m-1$ distinct success
  probabilities strictly between zero and one. Corollary 3.2 identifies the
  same two extremizers for the whole class of $m$-convex functions.
- [Courtois, Denuit and Van Bellegem](https://doi.org/10.1016/j.aml.2006.02.006)
  study discrete convex orders with prescribed moments over all distributions on
  a finite integer interval. The three-trial example shows why restricting the
  comparison to sums of independent Bernoulli variables matters.
- [Upper matching](https://github.com/cosecantai/upper-matching-conjecture) and
  its [companion note](https://github.com/cosecantai/upper-matching-conjecture/blob/main/paper/breaking_the_square_root_barrier.pdf)
  explain the original square-root loss and the argument that removes it for sufficiently large regular graphs.
- [Kahn’s independent-set conjecture](https://github.com/cosecantai/kahns-conjecture)
  gives another sharp coefficient bound for regular graphs with the same extremal graph.
- [Lien and Schabert](https://arxiv.org/abs/2402.05702) study the first free coefficient
  of hyperbolic polynomials. Section 2 explains the connection to simultaneous comparison.

## The theorem (`SquareRootBarrier/Main.lean`)

```lean
theorem coefficient_comparison (hB : 0 < B) (hm : m ≤ n) (hm0 : 0 < m)
    (hne : (fibre B n m s).Nonempty) :
    ∃ a ∈ fibre B n m s, ∃ b ∈ fibre B n m s,
      ∀ p ∈ fibre B n m s, Strong B m (n-m) a p ∧ Strong B m (n-m) p b
```

A row is a function from the integers to the reals, extended by zero outside
the range of coefficients. The set `fibre B n m s` consists of the products
with $n$ factors, slopes in $[0,B]$ and coefficients $s_i$ for $i<m$.
Newton’s identities identify this condition with the prescribed power sums.
The theorem `Strong.explicit` gives the contents of each comparison.

```lean
theorem Strong.explicit {m : ℤ} {d : ℕ} (h : Strong B m d p q) (hB : 0 ≤ B) :
    (∀ i, p i ≤ q i) ∧
    (∀ i j : ℤ, i ≤ j → p j * q i ≤ p i * q j) ∧
    (∀ i, q i - p i ≤ (q m - p m) * basis B m d i) ∧
    ∃ c : Fin (d+1) → ℝ, (∀ j, 0 ≤ c j) ∧ (∑ j, c j) = q m - p m ∧
      ∀ i, q i - p i = ∑ j, c j * basis B m j.val i
```

Here `basis B m j` is the coefficient row of $z^m(1+Bz)^j$. The second line
compares ratios by cross multiplication, including indices where a denominator
vanishes. The weights sum to the first free coefficient gap. If that gap is
zero, `Strong.rigid` gives equality of the rows. Otherwise `Strong.strict` and
[`strict_ratios`](SquareRootBarrier/Ratios.lean) give strict coefficient and
ratio comparisons at every $k\ge m$ where the upper coefficient is positive.
Here the ratio at $k$ means $e_k/e_{k-1}$, with $0/0=0$ as in the paper.

## The graph bound (`SquareRootBarrier/Forest.lean`)

```lean
theorem laplacian_lower_bound (hd : G.IsRegularOfDegree d) (ht : NoTriangles G)
    (hd0 : 0 < d) (hn : Fintype.card V = 2*d*r) (k : ℕ) :
    (X^r * (X + C (d:ℝ))^(Fintype.card V-2*r) * (X + C (2*d:ℝ))^r).coeff
      (Fintype.card V - k) ≤ (-G.lapMatrix ℝ).charpoly.coeff (Fintype.card V - k)
```

For $0\le k\le n$, the coefficient of $X^{n-k}$ in $\det(XI+L_G)$ counts
rooted spanning forests with $k$ edges. Section 4 proves this identity by
expanding incidence matrix minors. Lean proves the displayed polynomial
inequality directly from regularity, triangle-freeness and the order of the graph.

## Status

* Lean `v4.27.0`, Mathlib `v4.27.0`.
* No `sorry`, `admit`, `native_decide` or user-declared `axiom` in the Lean sources.
* `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for the theorems
  listed in [paper/README.txt](paper/README.txt).
* Lean proves the coefficient comparison and shifted expansion used in
  Corollary 3.2. The paper derives the probabilistic statement from that expansion.
* The paper supplies the combinatorial matrix–forest identity, the graph
  equality cases, the structure and walk counts at general girth,
  and the uniform analytic estimates of Theorem 6.1. In Lean the general spectral
  theorem takes moment and support hypotheses, and the Fourier lemma takes
  a central mass bound and a bound on the circle integral.

## Layout

| File in [`SquareRootBarrier/`](SquareRootBarrier/) | Contents |
|---|---|
| [Order.lean](SquareRootBarrier/Order.lean) | Coefficients and two-column minors under common factors |
| [Gap.lean](SquareRootBarrier/Gap.lean) | Nonnegative sums of the shifted basis elements |
| [Steps.lean](SquareRootBarrier/Steps.lean) | Permitted block replacements and their composition |
| [Compact.lean](SquareRootBarrier/Compact.lean) | Closed comparisons on compact families |
| [Family.lean](SquareRootBarrier/Family.lean) | Products with prescribed initial coefficients |
| [Variation.lean](SquareRootBarrier/Variation.lean) | Alternating inequalities between sorted lists with equal moments |
| [Products.lean](SquareRootBarrier/Products.lean) | Vieta’s formulas and Newton’s identities |
| [Roots.lean](SquareRootBarrier/Roots.lean) | Real roots under perturbation of the constant term |
| [Move.lean](SquareRootBarrier/Move.lean) | The two local improvements in Section 2 |
| [Main.lean](SquareRootBarrier/Main.lean) | Simultaneous comparison and the expansion in Sections 2 and 3 |
| [Consequences.lean](SquareRootBarrier/Consequences.lean) | Strict coefficients, uniqueness of weights, adjacent gaps and weighted tails |
| [Ratios.lean](SquareRootBarrier/Ratios.lean) | Strict consecutive ratios on the support of the upper row |
| [Spectral.lean](SquareRootBarrier/Spectral.lean) | The spectral criterion and the first gap in Section 5 |
| [Graph.lean](SquareRootBarrier/Graph.lean) | Laplacian polynomial, eigenvalue bounds and trace identities |
| [Forest.lean](SquareRootBarrier/Forest.lean) | The determinant form of Theorem 1.1 |
| [Fourier.lean](SquareRootBarrier/Fourier.lean) | Fourier inversion, relative bound and strict comparison in Lemma 6.2 |

## Differences from the paper’s proofs

* **Section 2.** The paper integrates a difference of counting functions. Lean
  uses the mean value theorem on a polynomial primitive to force an alternating
  subsequence. It compares all two-column minors by adjoining one common factor
  at a time.
* **Section 3.** The paper minimizes each shifted coefficient separately.
  Lean uses compactness of bounded sets of nonnegative weights to obtain a
  single comparison with the entire expansion.
* **Section 6.** Lean uses $P(x)=e^D Q(x)$ and treats the two cases $e^D\le T$
  and $e^D>T$ directly. The extraction argument adapts
  [UpperMatching/Fourier.lean](https://github.com/cosecantai/upper-matching-conjecture/blob/main/UpperMatching/Fourier.lean).

## Building

Install [elan](https://github.com/leanprover/elan) and Git, then run

```
lake exe cache get
lake build
```

[paper/README.txt](paper/README.txt) gives the axiom checks. To reproduce the
finite examples with Python 3.10 or later, run `python3 scripts/checks.py`.
The script uses only the standard library.

## License

The Lean code and Python checks are licensed under the Apache License 2.0.
See [`LICENSE`](LICENSE). Copyright 2026 Coresource AI, Inc.

The paper (the `.tex` and `.pdf` files in `paper/`) is not covered by that license.
Copyright 2026 Coresource AI, Inc. All rights reserved.
