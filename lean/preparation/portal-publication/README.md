# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Coincidence of connectivity and minimum-degree hitting times in graphon random graphs

## Original statement

    Let $W$ be a fixed connected graphon with $\lim_{t\downarrow0}g_W(t)/t=0$. For every fixed integer $K\ge2$, do the minimum-degree threshold $K$ and vertex $K$-connectivity first occur at the same step of the $W$-random graph process with probability tending to one? In the notation of the paper, is
    $$\lim_{n\to\infty}\Pr\!\bigl(\tau_{K\text{-conn}}(W)=\tau_K(W)\bigr)=1?$$

## Source or original work

    Constanza Gacitúa Fuentes, Marcos Kiwi, and Matías Pavez-Signé. Graphon hitting times: connectivity and minimum degree. Preprint, 24 November 2026, version one. Section Five, page twenty-nine, Conjecture Five point One.

## Definitions and assumptions

    A graphon is a symmetric Lebesgue-measurable function $W\colon[0,1]^2\to[0,1]$. Write $\lambda$ for Lebesgue measure, $d_W(x)=\int_0^1 W(x,y)\,dy$, and $g_W(t)=\lambda\{x\in[0,1]\mid d_W(x)\le t\}$. Call $W$ connected if for every measurable $A\subseteq[0,1]$ with $0<\lambda(A)<1$, the integral of $W$ over $A\times([0,1]\setminus A)$ is positive.
    
    Sample $n$ independent uniform types $X_1,\ldots,X_n$ from $[0,1]$. Conditional on the types, include each unordered pair $\{i,j\}$ of distinct vertices independently with probability $W(X_i,X_j)$, obtaining the host $G(n,W)$. Conditional on the host, order its edges uniformly at random. Let $G_k$ contain the first $k$ edges of this order for $0\le k\le |E(G(n,W))|$. The hitting time of a property is its first such index, with value $+\infty$ when the property is never reached.
    
    Here $\tau_K(W)$ is the first index at which every vertex has degree at least $K$. A graph is vertex $K$-connected if it has more than $K$ vertices and remains connected after deletion of any set of fewer than $K$ vertices. Its first such index is $\tau_{K\text{-conn}}(W)$. The minimum-degree hitting time is finite with probability tending to one under the lower-tail hypothesis, by Theorem 1.1(b).

## Source attribution

Authors: Constanza Gacitúa Fuentes, Marcos Kiwi, Matías Pavez-Signé

Location: Section Five, page twenty-nine, Conjecture Five point One.

The paper asks this question for every fixed connectivity level at least two and proves the level-one case in Theorem One point Four. Trureturing contributors prove coincidence at every fixed level in the same ordered-host process.

Previous manuscript commit: `752316cd98cf246783b641f24f8154630695f3d4`

## 中文题面

设 $W$ 是固定的连通图核，满足 $\lim_{t\downarrow0}g_W(t)/t=0$。对每个固定整数 $K\ge2$，在 $W$ 随机图过程中，最小度首次达到 $K$ 与图首次达到顶点 $K$ 连通是否以趋于一的概率发生在同一步？用论文的记号，是否有
$$\lim_{n\to\infty}\Pr\!\bigl(\tau_{K\text{-conn}}(W)=\tau_K(W)\bigr)=1?$$
