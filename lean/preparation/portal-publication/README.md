# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Elizalde and Luo’s conjecture on nonnesting permutations avoiding 1132 and 2213

## Original statement

    Let $c_n$ be the number of nonnesting permutations of the multiset $\{1,1,\ldots,n,n\}$ that avoid both $1132$ and $2213$. Prove the formula in row 2 of Table 4 for their ordinary generating function
    $$
    R(x)=\sum_{n\geq 0}c_n x^n=\frac{(1-x)^2-\sqrt{(1-x)^4-4x(1-x)^2}}{2x}.
    $$
    The square root is the formal power series with constant coefficient $1$. Equivalently, prove that the counting series satisfies $xR^2-(1-x)^2R+(1-x)^2=0$ and $R(0)=1$.

## Source or original work

    Sergi Elizalde and Amya Luo, Pattern avoidance in nonnesting permutations, arXiv:2412.00336v6, §4, Table 4, row 2. The authors report checking the conjectures through n = 8. The row identifies the sequence as OEIS A006319.

## Definitions and assumptions

    For $n\geq 0$, a permutation is a word in which each letter from $1$ to $n$ occurs twice and there are no other letters. The empty word gives $c_0=1$. An occurrence of a pattern is a subsequence at strictly increasing positions preserving all strict comparisons and equalities of the pattern. A word is nonnesting if it avoids $1221$ and $2112$. The exponent $n$ counts distinct letters. The quadratic identity is over $\mathbb Z[[x]]$. In the radical formula the numerator is divisible by $2x$ as a formal series over $\mathbb Q$.
