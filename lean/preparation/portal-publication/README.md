# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Critch–Morton Conjecture 10 on Four-Qubit Recovery of Periodic Matrix Product States

## Original statement

    For every $N\ge 4$, are four adjacent qubits necessary and sufficient to determine a generic state in $S_N$ up to a unit phase from one reduced density matrix?
    
    More precisely, does there exist, for each $N$, a nonempty relatively open dense set $G\subseteq S_N$ on which both of the following hold?
    
    - For each $\psi\in G$, every $\phi\in S_N$ with $Q_4(\phi)=Q_4(\psi)$ is phase-equivalent to the original state.
    - For each $\psi\in G$, there is a $\phi\in S_N$ with $Q_3(\phi)=Q_3(\psi)$ that differs from the original state by more than a phase. Tracing out further sites gives the same ambiguity for shorter blocks.

## Source or original work

    Andrew Critch and Jason Morton, Algebraic Geometry of Matrix Product States, SIGMA 10 (2014), 095, arXiv:1210.2812v4, DOI 10.3842/SIGMA.2014.095. Section 2, Conjecture 10 and the displayed partial trace on p. 7. Section 1, Eq. (1), p. 2 gives the periodic amplitudes. The first posted version already includes the same conjecture. The formal target uses the actual trace-parametrized image, starts at the least length containing a four-site block, and takes genericity in the relative Euclidean topology.

## Definitions and assumptions

    Let $S_N$ be the actual image of $\psi_w=\operatorname{tr}(A_{w_1}\cdots A_{w_N})$, where $w\in\{0,1\}^N$ and $A_0,A_1$ are two fixed complex $2\times 2$ matrices used at every site. Use the Euclidean topology on this image. Phase equivalence means $\phi=z\psi$ with $|z|=1$.
    
    For a block of length $k$, use the raw partial trace on the first $k$ sites. For words $u,v$ of length $k$, set
    
    $$Q_k(\psi)_{u,v}=\sum_{b\in\{0,1\}^{N-k}}\psi_{ub}\overline{\psi_{vb}}.$$
    
    Cyclic invariance of the trace makes the choice of starting site immaterial.
