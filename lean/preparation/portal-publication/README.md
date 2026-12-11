# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Enumerating weak ascent sequences that avoid the pattern 100

## Original statement

    Determine the number $w_{100}(n)$ of weak ascent sequences of each length $n\ge 0$ that avoid the pattern $100$. Prove the following recurrence for this enumeration. For nonnegative integers $t,u,d,h$, define $F_t(u,d,h)$ by
    
    $$
    \begin{aligned}
    F_0(u,d,h) &= 1,\\
    F_{t+1}(u,d,h)
      &= \sum_{r=0}^{u-1} F_t\bigl(u-1,r,h+\mathbf{1}_{d\le r}\bigr)\\
      &\quad+\sum_{j=0}^{h} F_t(u+j,u+j,h+1-j).
    \end{aligned}
    $$
    
    Here $\mathbf{1}_{d\le r}$ is one when $d\le r$ and zero otherwise, and the first sum is empty when $u=0$. Show that $w_{100}(0)=1$ and that $w_{100}(n)=F_{n-1}(0,0,1)$ for every $n\ge 1$.

## Source or original work

    Beáta Bényi, Toufik Mansour, and José L. Ramírez. Pattern Avoidance in Weak Ascent Sequences. Discrete Mathematics & Theoretical Computer Science, volume twenty-six, issue one, 2024. The opening question in Section Three and the row for the pattern one zero zero in Table Two, page fifteen. See Section One, pages one and two, for the definitions. The authors pose the enumeration and give the first ten positive-length counts. The recurrence is derived here to formulate the Lean target.

## Definitions and assumptions

    A nonempty word $x=x_1\cdots x_n$ of nonnegative integers is a weak ascent sequence if $x_1=0$ and $x_i\le 1+\operatorname{wasc}(x_1\cdots x_{i-1})$ for each $2\le i\le n$. For a word $y=y_1\cdots y_\ell$, $\operatorname{wasc}(y)$ counts the indices $1\le j<\ell$ with $y_j\le y_{j+1}$. The empty word is the unique weak ascent sequence of length zero. A word avoids $100$ if there are no indices $1\le i<j<k\le n$ with $x_j=x_k<x_i$.
