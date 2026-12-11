# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Scalar formulas for Jenzer's longer rotor words

## Original statement

    Define the increasing-order chain and the same-order return product by the following formulas.
    
    $$
    c_i=\cos(\theta_i/2),\qquad s_i=\sin(\theta_i/2),\qquad
    U_i=c_i+s_iB_i,\qquad \widetilde U_i=c_i-s_iB_i.
    $$
    
    $$
    P_k=U_1\cdots U_k,\qquad Q_k=\widetilde U_1\cdots\widetilde U_k,\qquad
    Q_k^{-1}=U_k\cdots U_1.
    $$
    
    Jenzer asks for the scalar parts of the longer words $P_kQ_k^n$ and $P_kQ_kP_kQ_k^{-1}$. Evaluate them by proving the following signed subset-sum formula.
    
    Encode a signed list of rotor factors as $L=((i_a,\varepsilon_a))_{a=1}^m$, with $\varepsilon_a\in\{-1,1\}$ and $1\le i_a\le k$. For a set $A\subseteq\{1,\ldots,m\}$ of positions, define the multiplicities, inversion count and odd support as follows.
    
    $$
    \begin{aligned}
    N_i(A)&=\#\{a\in A:i_a=i\},\\
    I(A)&=\#\{(a,b)\in A\times A:a<b,\ i_a>i_b\},\\
    D(A)&=\{i\in\{1,\ldots,k\}:N_i(A)\text{ is odd}\}.
    \end{aligned}
    $$
    
    Let $\rho=\langle B_1\cdots B_k\rangle_0$. Define $R$ and the signed sum $F$ by the following formulas. The product over $a\notin A$ ranges over the remaining positions of $L$.
    
    $$
    R(D)=
    \begin{cases}
    1 & D=\varnothing,\\
    \rho & D=\{1,\ldots,k\},\ k\text{ is odd},\\
    0 & \text{otherwise}.
    \end{cases}
    $$
    
    $$
    F(L)=\sum_{A\subseteq\{1,\ldots,m\}}
    (-1)^{I(A)+\sum_{i=1}^{k}\lfloor N_i(A)/2\rfloor}
    \left(\prod_{a\in A}\varepsilon_a s_{i_a}\right)
    \left(\prod_{a\notin A}c_{i_a}\right)R(D(A)).
    $$
    
    Write $L_+=((1,1),\ldots,(k,1))$ and $L_-=((1,-1),\ldots,(k,-1))$. Write $\Vert$ for concatenation, $L_-^{[n]}$ for $n$ concatenated copies, and $L_+^{\mathrm{rev}}$ for the reversed list. Prove both identities for every family and angle vector in the assumptions, with $n=0$ giving the empty list of return factors.
    
    $$
    \begin{aligned}
    \langle P_k Q_k^n\rangle_0
      &=F(L_+\mathbin{\Vert}L_-^{[n]}), && n\in\mathbb N,\\
    \langle P_k Q_k P_k Q_k^{-1}\rangle_0
      &=F(L_+\mathbin{\Vert}L_-\mathbin{\Vert}L_+\mathbin{\Vert}L_+^{\mathrm{rev}}).
    \end{aligned}
    $$

## Source or original work

    Nik Jenzer poses the longer-word problem in Chapter Eight, subsection Four, the third open front on page thirty-two of Star-Ordered Rotor Loops in Clifford Algebras.

## Definitions and assumptions

    Let $V$ be any finite-dimensional real vector space with a nondegenerate quadratic form $q$ of arbitrary signature, and write $\mathcal C=\mathrm{Cl}(V,q)$. Write $\langle x\rangle_0$ for the grade-zero coefficient of $x$ and $\widetilde x$ for Clifford reversion. Let $k\ge 1$ and let $B_1,\ldots,B_k\in\mathcal C$ be homogeneous grade-two elements satisfying $B_i^2=-1$ for every $i$ and $B_iB_j=-B_jB_i$ for all $i\ne j$. The angles $\theta_1,\ldots,\theta_k$ are arbitrary real numbers.
