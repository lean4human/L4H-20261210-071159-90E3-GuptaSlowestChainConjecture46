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

## Source attribution

Authors: Chakshu Gupta

Location: §4, Conjecture 4.6, p. 16. The $\nu$-chain condition is on p. 15, $D(m,n)$ is defined in Theorem 4.1 on p. 13, and the grid is defined in §2 on p. 2.

Chakshu Gupta identifies the antidiagonal chain and its score $D(m,n)$ and reports exhaustive enumeration through $5\times4$ on p. 16. The same paragraph records that a general proof remains open.

Previous manuscript commit: `0e28fe99575e5b2f26591840b286b600bf1838f7`

## 中文题面

设 $m\ge n\ge 1$ 为整数。网格 $G_{m,n}$ 由满足 $1\le i\le m$、$1\le j\le n$ 的格点 $(i,j)$ 组成，水平或竖直相邻的格点之间连边。若格点集包含 $(i,j)$ 时也包含每个满足 $i'\le i$、$j'\le j$ 的格点 $(i',j')$，就称它为序理想。对序理想 $A$，令 $N[A]$ 为 $A$ 与所有和 $A$ 中某格点相邻的格点的并集。对每个满足 $0\le s\le mn$ 的整数 $s$，定义
$$
\nu(s)=\min\{|N[A]|: A\text{ 是 }G_{m,n}\text{ 中的序理想},\ |A|=s\}.
$$

$\nu$-链是整数序列 $c=(c_\ell)_{\ell\in\mathbb Z}$，对每个 $\ell\in\mathbb Z$ 满足 $0\le c_\ell\le mn$ 和 $c_{\ell+1}\ge\nu(c_\ell)$。定义
$$
D(m,n)=\min_{K\in\mathbb Z}\sum_{i=1}^{m}\sum_{j=1}^{n}|i+j-K|.
$$

Gupta 猜想每条 $\nu$-链都满足
$$
\sum_{\ell\in\mathbb Z}\min\{c_\ell,mn-c_\ell\}\le D(m,n).
$$
反对角计数 $c_\ell=\#\{(i,j)\in G_{m,n}: i+j\le\ell\}$ 构成一条 $\nu$-链，并达到等号。

## 中文假设

量词遍历满足计数和增长条件的所有抽象序列。网格连通，因此当 $0<s<mn$ 时有 $\nu(s)>s$，每条链的得分和式只有有限个非零加数。Lean 目标对整数层的每个有限区间施加上界，这与对总和施加上界等价。反对角链的得分在区间 $2\le\ell<m+n$ 上求和即可，该区间包含该和式的所有非零加数。
