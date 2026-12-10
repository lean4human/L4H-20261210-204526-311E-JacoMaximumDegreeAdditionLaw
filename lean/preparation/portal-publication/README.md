# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The maximum-degree addition conjecture for finite Jaco graphs

## Original statement

    Does the following law hold for all distinct integers $n,m\ge 3$?
    
    $$\Delta_{n+m}=\begin{cases}\Delta_n+\Delta_m,&\text{if }U(n)\lor U(m),\\\Delta_n+\Delta_m+1,&\text{if }\neg U(n)\land\neg U(m).\end{cases}$$

## Source or original work

    Johan Kok, Paul Fisher, Bettina Wilkens, Mokhwetha Mabula, and Vivian Mukungunugwa. Characteristics of Finite Jaco Graphs. arXiv:1404.0484v1 (2 April 2014). DOI 10.48550/arXiv.1404.0484. Printed p. 7, Theorem 2.10 (Conjectured). The open-problem list on printed p. 11 asks “Prove Theorem (conjectured) 2.10.”

## Definitions and assumptions

    In the infinite order-one Jaco digraph the vertex labels are $1,2,\ldots$. For $i<j$, the arc $v_i\to v_j$ exists exactly when $j\le 2i-d^-(v_i)$, where $d^-(v_i)$ is the number of arcs into $v_i$. The finite digraph $J_n(1)$ keeps only labels $1,\ldots,n$ and arcs between them. Write $\Delta_n$ for its maximum total degree (indegree plus outdegree). A Jaconian vertex is a vertex of $J_n(1)$ with total degree $\Delta_n$. Write $U(n)$ if exactly one vertex of $J_n(1)$ is Jaconian. The disjunction $U(n)\lor U(m)$ includes the case that both graphs have a unique Jaconian vertex.
