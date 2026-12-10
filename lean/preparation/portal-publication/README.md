# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kim–Stolarsky’s eventual three-prefix conjecture

## Original statement

    Do there exist real sequences $(l_n)$, $(r_n)$ and $(q_n)$, each tending to $-4$ as $n\to\infty$, and an integer $N\ge 1$ such that for every integer $n\ge N$, with $m=10^{2(2n+1)}=10^{4n+2}$, the following three root equations hold?
    
    $$
    L_{m+1,o}(l_n)=0,\qquad R_{m+1,o}(r_n)=0,\qquad Q_m(q_n)=0.
    $$
    
    For the same indices, the negatives of the roots must have these simple continued-fraction prefixes.
    
    $$
    \begin{aligned}
    -l_n&=\left[4;75\cdot 10^{4n},3,4,1,\frac{(15\cdot 10^{2n})^2-23}{101},\ldots\right],\\
    -r_n&=\left[4;50\cdot 10^{4n}+2,\left\lfloor\frac{10^{4n+2}}{7}\right\rfloor-1,\ldots\right],\\
    -q_n&=\left[4;75\cdot 10^{4n},3,\left\lceil\frac{6\cdot 10^{4n+2}+100}{35}\right\rceil,\ldots\right].
    \end{aligned}
    $$

## Source or original work

    Seon-Hong Kim and Kenneth B. Stolarsky, “A Balanced Three or More-term Generalization of Nicomachus’ Identity”, Integers 26 (2026), A98. DOI 10.5281/zenodo.21678529. Remark 3, p. 6 (PDF p. 6), the three displayed odd-termination prefixes after “For large n, we conjecture”. The polynomials and their shifts are in Theorem 1, Eq. (7), p. 5.

## Definitions and assumptions

    Let $T_j=j(j+1)/2$. For integers $s,m\ge 2$ and real $x$, define the odd-termination polynomials as follows.
    
    $$
    \begin{aligned}
    L_{s,o}(x)&=\sum_{j=1}^{s}(2j-1)^3+x^3+\sum_{j=2}^{s}\bigl(2j-2+(j-1)x\bigr)^3,\\
    R_{s,o}(x)&=\bigl(T_{2s-1}+(1+T_{s-1})x\bigr)^2,\\
    P_{m,o}(x)&=\sum_{j=0}^{m}(4j+1+jx)\bigl((j+1)(j-2)+j^2x\bigr),\\
    Q_m(x)&=xP_{m,o}(x)-x^2+x^3.
    \end{aligned}
    $$
    
    The simple continued fraction of a real number $y$ starts with complete quotient $u_0=y$. Its partial quotients are $a_i=\lfloor u_i\rfloor$, with $u_{i+1}=1/(u_i-a_i)$ whenever $u_i-a_i\ne 0$. In a displayed prefix, the remainder must be nonzero at each step before the last displayed digit. The tail after the last displayed digit is unrestricted.
