# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nayak et al.’s Birkhoff lattice conjecture for convex subhyperlattices

## Original statement

    Let \(L\) be a strong join hyperlattice with meet \(\wedge\) and hyperjoin \(\diamond\). Write \(x\preceq y\) when \(x\wedge y=x\), or equivalently when \(y\in x\diamond y\). Let \(\mathrm{CS}(L)\) be the family of nonempty subsets \(S\subseteq L\) such that for every \(x,y\in S\), one has \(x\wedge y\in S\) and \(x\diamond y\subseteq S\), and every \(z\in L\) with \(x\preceq z\preceq y\) belongs to \(S\).
    
    For \(A,B\in\mathrm{CS}(L)\), the Birkhoff order is
    \[
    A\le_b B\quad\Longleftrightarrow\quad
    (\forall a\in A\;\exists b\in B,\ a\preceq b)\ \land\
    (\forall b\in B\;\exists a\in A,\ a\preceq b).
    \]
    
    The conjecture asserts that for every strong join hyperlattice \(L\), the poset \((\mathrm{CS}(L),\le_b)\) is a lattice. Thus each pair in \(\mathrm{CS}(L)\) must have both a greatest lower bound and a least upper bound in this order.

## Source or original work

    N Aishwarya Nayak, Bhargava K, Pallavi Panjarike, Kuncham Syam Prasad, Tapatee Sahoo, and Harikrishnan Panackal, On the structural aspects of Convex Subhyperlattices under different orders, arXiv:2611.10526v1 (2026). §5, printed p. 20, conjecture beginning “Based on our observations”. Definitions 1.1–1.3 and 1.10 (pp. 3–4) and Proposition 3.1 (pp. 8–9) specify the objects and order.

## Definitions and assumptions

    The carrier \(L\) is nonempty. The meet maps \(L\times L\) to \(L\) and is idempotent, commutative, and associative. The hyperjoin takes nonempty subset values and is commutative and associative, using the extension \(A\diamond B=\bigcup_{a\in A,\,b\in B}(a\diamond b)\) and identifying an element argument with its singleton. The diagonal law, both absorption laws, and the strong axiom hold for all \(x,y\in L\).
    \[
    x\in x\diamond x,\qquad
    (\exists t\in x\diamond y,\ x\wedge t=x),\qquad
    x\in x\diamond(x\wedge y),\qquad
    y\in x\diamond y\ \Longrightarrow\ x\wedge y=x.
    \]

## Source attribution

Authors: N Aishwarya Nayak, Bhargava K, Pallavi Panjarike, Kuncham Syam Prasad, Tapatee Sahoo, Harikrishnan Panackal

Location: arXiv:2611.10526v1, §5, printed p. 20, conjecture beginning “Based on our observations”.

Nayak et al. prove the lattice property for P-hyperlattices in Corollary 3.10. The TrureTuring contributors refute the general conjecture in NayakStrongHyperlatticeRefutation.result by exhibiting two convex subhyperlattices of a five-element strong join hyperlattice with no greatest lower bound.

Previous manuscript commit: `639efeab0aaae4a281be872be7e849221b39bec8`

## 中文题面

设 \(L\) 是强并超格，交运算记为 \(\wedge\)，超并运算记为 \(\diamond\)。当 \(x\wedge y=x\) 时记 \(x\preceq y\)，等价地，当 \(y\in x\diamond y\) 时有 \(x\preceq y\)。令 \(\mathrm{CS}(L)\) 为满足以下条件的非空子集 \(S\subseteq L\) 全体。对任意 \(x,y\in S\)，有 \(x\wedge y\in S\) 和 \(x\diamond y\subseteq S\)，且每个满足 \(x\preceq z\preceq y\) 的 \(z\in L\) 都属于 \(S\)。

对 \(A,B\in\mathrm{CS}(L)\)，Birkhoff 序定义为
\[
A\le_b B\quad\Longleftrightarrow\quad
(\forall a\in A\;\exists b\in B,\ a\preceq b)\ \land\
(\forall b\in B\;\exists a\in A,\ a\preceq b).
\]

猜想断言，对每个强并超格 \(L\)，偏序集 \((\mathrm{CS}(L),\le_b)\) 都是格。也就是 \(\mathrm{CS}(L)\) 中的任意一对元素在此偏序下都存在最大下界和最小上界。
