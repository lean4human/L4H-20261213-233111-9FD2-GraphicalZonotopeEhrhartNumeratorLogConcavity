# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Log-concavity of Ehrhart numerator coefficients of graphical zonotopes

## Original statement

    Are the coefficients of the Ehrhart numerator $h_G^*(z)$ of every graphical zonotope $Z_G$ log-concave? Writing $h_G^*(z)=\sum_{i=0}^{r}h_i^*z^i$ with $r=\dim Z_G$, the claim is
    $$h_{i-1}^* h_{i+1}^* \le (h_i^*)^2 \qquad (1\le i<r).$$

## Source or original work

    Xinru Jiang and Yangbiao Zhou, Ehrhart numerator polynomials of graphical zonotopes, arXiv preprint 2612.14165v1, 2026. Section 4, Problem 4, printed page 22, log-concavity subquestion.

## Definitions and assumptions

    Let $G$ be a finite undirected graph, with parallel edges and loops allowed. Each edge between distinct vertices $u$ and $v$ contributes the segment $[e_u,e_v]$, where $e_v$ is the coordinate unit vector at $v$. The Minkowski sum of the contributions is $Z_G$. Parallel edges contribute repeated copies of the segment. A loop contributes the origin, and the empty sum is the singleton origin.
    
    Write $c(G)$ for the number of connected components, including isolated vertices, and $r=|V(G)|-c(G)$. For $m\ge 0$ let $L_G(m)=\#(mZ_G\cap\mathbb{Z}^{V(G)})$. The coefficients are defined by the Ehrhart numerator identity
    $$h_G^*(z)=(1-z)^{r+1}\sum_{m\ge 0}L_G(m)z^m.$$
    Coefficients above the degree of the numerator are zero.

## Source attribution

Authors: Xinru Jiang, Yangbiao Zhou

Location: Section 4, Problem 4, printed page 22, log-concavity subquestion.

Jiang and Zhou posed the question. Their Theorem 1.3 states integer decomposition and unimodality for simple graphs and two coefficient-sum inequalities for bridgeless simple graphs. Beck, Jochemko and McCullough proved real-rootedness for all lattice zonotope Ehrhart numerators. Newton’s inequalities give an affirmative answer for graphical zonotopes.

Previous manuscript commit: `b848d168ebfe5f7cf7f6f60b48dfdfb20f907e18`

## 中文题名

图带形多面体的埃尔哈特分子系数的对数凹性

## 中文题面

每个图带形多面体 $Z_G$ 的埃尔哈特分子 $h_G^*(z)$ 的系数都具有对数凹性吗？写成 $h_G^*(z)=\sum_{i=0}^{r}h_i^*z^i$，其中 $r=\dim Z_G$。所问的命题是
$$h_{i-1}^* h_{i+1}^* \le (h_i^*)^2 \qquad (1\le i<r).$$
