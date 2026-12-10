# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gupta’s Slowest-Chain Conjecture (4.6)

## Original statement

    Let $m\ge n\ge 1$ be integers. The grid $G_{m,n}$ consists of cells $(i,j)$ with $1\le i\le m$ and $1\le j\le n$, with edges between horizontal and vertical neighbours. An order ideal is a set of cells containing $(i',j')$ whenever it contains $(i,j)$ with $i'\le i$ and $j'\le j$. For an order ideal $A$, let $N[A]$ consist of $A$ and all cells adjacent to a cell of $A$. For each integer $0\le s\le mn$, define
    $$
    \nu(s)=\min\{|N[A]|: A\text{ is an order ideal in }G_{m,n},\ |A|=s\}.
    $$
    
    A $\nu$-chain is a sequence of integers $c=(c_\ell)_{\ell\in\mathbb Z}$ with $0\le c_\ell\le mn$ and $c_{\ell+1}\ge\nu(c_\ell)$ for every $\ell\in\mathbb Z$. Define
    $$
    D(m,n)=\min_{K\in\mathbb Z}\sum_{i=1}^{m}\sum_{j=1}^{n}|i+j-K|.
    $$
    
    Gupta conjectures that every $\nu$-chain satisfies
    $$
    \sum_{\ell\in\mathbb Z}\min\{c_\ell,mn-c_\ell\}\le D(m,n).
    $$
    The antidiagonal counts $c_\ell=\#\{(i,j)\in G_{m,n}: i+j\le\ell\}$ form a $\nu$-chain and attain equality.

## Source or original work

    Chakshu Gupta, Height functions on the $m\times n$ Miura-ori flip graph: degree sequence and diameter, arXiv:2606.22614v2 (24 June 2026). §4, Conjecture 4.6, p. 16.

## Definitions and assumptions

    The quantifier ranges over all abstract sequences satisfying the count and growth conditions. Since the grid is connected, $\nu(s)>s$ for $0<s<mn$, so each chain has only finitely many nonzero summands. The Lean target imposes the upper bound on every finite interval of integer levels, which is equivalent to bounding the full sum. The antidiagonal sum uses the interval $2\le\ell<m+n$ containing all its nonzero summands.
