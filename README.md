# The Three-Dimensional Erdős Box Problem Has Exponent 11/4 in Lean 4

A complete, sorry-free Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) formalization of the main results of

> Dean Menezes, *The Three-Dimensional Erdős Box Problem Has Exponent 11/4*, [arXiv:2609.22381](https://arxiv.org/abs/2609.22381) [math.CO] (2026).

Let $z(n)$ be the maximum number of edges of a tripartite $3$-uniform hypergraph with $n$ vertices in each part and no copy of $K_{2,2,2}^{(3)}$ (a *box*). Erdős (1964) proved $z(n) = O(n^{11/4})$; Menezes constructs, for each $q = 2^m$, a box-free hypergraph with $q^4$ vertices in each part and $q^{11}$ edges, so that $z(n) = \Theta(n^{11/4})$.

## Compared Statements (`Challenge.lean`)

The definitions live in namespace `ErdosBox3D`:

- `IsBoxFree H`: $H \subseteq \alpha \times \beta \times \gamma$ contains no distinct $x_0 \ne x_1$, $y_0 \ne y_1$, $z_0 \ne z_1$ with all eight triples $(x_h, y_i, z_j) \in H$.
- `IsAsymBoxFree t H`: $H$ contains no distinct $x_0 \ne x_1$, $y_0 \ne y_1$ and $t$-element set $Z$ with all $4t$ triples $(x_h, y_i, z) \in H$, $z \in Z$ (no copy of $K_{2,2,t}^{(3)}$).
- `z n`: the maximum cardinality of a box-free subset of `Fin n × Fin n × Fin n`.
- `zAsym t n`: the maximum cardinality of a $K_{2,2,t}^{(3)}$-free subset of `Fin n × Fin n × Fin n`, i.e. $z(n, K_{2,2,t}^{(3)})$.

> **Theorem 1.1 (`ErdosBox3D.erdos_box_3d_construction`).**
> For all $m, q$ with $q = 2^m$ there is a box-free $H \subseteq [q^4] \times [q^4] \times [q^4]$ with $|H| = q^{11}$.
>
> **Explicit lower bound (`ErdosBox3D.erdos_box_3d_lower_bound`).**
> For every $n \ge 1$, $\ (n/16)^{11/4} < z(n)$.
>
> **Erdős's upper bound (`ErdosBox3D.erdos_box_3d_upper_bound`).**
> There is $C > 0$ such that $z(n) \le C\, n^{11/4}$ for every $n \ge 1$. (Proved here with $C = 4$; nothing is assumed from the literature.)
>
> **Corollary 1.2 (`ErdosBox3D.erdos_box_3d_theta`).**
> There are $c_1, c_2 > 0$ such that $c_1 n^{11/4} \le z(n) \le c_2 n^{11/4}$ for every $n \ge 1$.
>
> **Corollary 4.1 (`ErdosBox3D.erdos_box_3d_asymmetric`).**
> For every $t \ge 2$ there are $c_1, c_2 > 0$ such that $c_1 n^{11/4} \le z(n, K_{2,2,t}^{(3)}) \le c_2 n^{11/4}$ for every $n \ge 1$.

`ErdosBox3D/Defs.lean` repeats the four definitions of `Challenge.lean` verbatim, and `Solution.lean` proves the five theorems with exactly the statements of `Challenge.lean`. The two-sided bounds with explicit constants imply the asymptotic statements; `ErdosBox3D.z_isTheta` and `ErdosBox3D.zAsym_isTheta` record them as `=Θ[atTop]`.

## Proof Architecture (`ErdosBox3D/`, 1,112 lines)

1. **The finite-difference lines (`FiniteDifference.lean`, Section 2 and Lemma 3.2).** The algebra of the paper only uses that $K = \mathbb{F}_{q^3}$ has characteristic $2$, that the Frobenius $\varphi(x) = x^q$ satisfies $\varphi^3 = \mathrm{id}$, and that $\tau(s) = s^{q^2-q+1}$ satisfies $\tau(a)\,\varphi(a) = a\,\varphi^2(a)$. The structure `CubicFrobenius K` records such a pair $(\varphi, \tau)$; the elements of $k = \mathbb{F}_q$ are the $\varphi$-fixed elements (`φ_eq_self_iff_mem_range` in `Construction.lean`), $\mathrm{Tr}(x) = x + \varphi x + \varphi^2 x$ and $\mathrm{N}(x) = x\,\varphi x\,\varphi^2 x$.
   - `τ_mul_φ_τ` is equation (2.1), $\tau(s)^{q+1} = s^2$; `τ_injective` and `mul_φ_inj` are the injectivity of $\tau$ and of $u \mapsto u^{q+1}$.
   - `finite_difference_lines` is **Theorem 2.1**: for $c = \delta(s) = \tau(s+1) + \tau(s)$, (i) $c \ne 0$ and $\mathrm{Tr}(c) = \mathrm{N}(c)$ (`δ_ne_zero`, `tr_δ`); (ii) $\delta(t) = c \iff \tau(t) \in \tau(s) + c\,k$ (`δ_eq_iff`); (iii) $\delta(t) = \lambda c$ with $\lambda \in k^\times$ forces $\lambda = 1$ (`fixed_eq_one`).
   - `coplanar` is **Lemma 3.2**: if the four points $A_{ij} = \tau(Y_i + Z_j)$ lie in a plane $\{x : \mathrm{Tr}(xD) = \rho\}$, $D \ne 0$, then $\sum A_{ij} = 0$ and $\sum E(Y_i, Z_j) \ne 0$. The paper's dimension count ("two skew lines span no plane in $K \cong k^3$") is carried out by `exists_fixed_combination`, an explicit Cramer's rule for three vectors satisfying one relation $d\,x + \varphi(d)\,\varphi(x) + \varphi^2(d)\,\varphi^2(x) = 0$.
2. **The construction (`Construction.lean`, Section 3).** `Edge` is the edge relation (3.1) of $H_q$ on $(K \times k)^3$, and `isBoxFree_edge` is the proof of **Theorem 1.1** from Lemma 3.2. The triples $(W, y, z)$ parametrize the edges, giving $q^3 \cdot q^4 \cdot q^4 = q^{11}$ edges on $q^4$ vertices per part (`exists_boxFree_of_cubicFrobenius`), and `exists_boxFree_fin` relabels the vertices by `Fin (q ^ 4)`. The concrete fields are Mathlib's `GaloisField 2 m` ($k = \mathbb{F}_q$) and its cubic extension `FiniteField.Extension` ($K = \mathbb{F}_{q^3}$), with $\varphi$ = `iterateFrobenius`, $\tau(s) = s^{q^2-q+1}$ and the field trace `Algebra.trace` (`cubicFrobenius`, `algebraMap_trace_Fq3`); `edge_cubicFrobenius_iff` spells out that `Edge` is then literally equation (3.1), $\mathrm{Tr}(\tau(Y+Z)\,W) + \omega = \mathrm{Tr}(Y^{2q}\,\tau(Y+Z)) + \eta + \zeta$. The case $q = 1$ is a single edge.
3. **Erdős's upper bound (`UpperBound.lean`).** For a $K_{2,2,t}^{(3)}$-free $H \subseteq [n]^3$, `card_pow_four_le` proves $|H|^4 \le (t+2)\,n^{11}$ by double counting: Cauchy–Schwarz twice inside every link graph $G_z$ (`sum_pow_four_le`, the Kővári–Sós–Turán step) gives $|G_z|^4 \le n^4 N_z$, where $N_z$ counts quadruples $(x, x', y, y')$ spanning a $4$-cycle in $G_z$; Jensen's inequality gives $|H|^4 \le n^3 \sum_z |G_z|^4$; and $K_{2,2,t}^{(3)}$-freeness gives $\sum_z N_z \le (t+2)\,n^4$.
4. **The main theorems (`Proof.lean`).** The lower bound takes $m = \lfloor \log_{16} n \rfloor$, $q = 2^m$ and adds isolated vertices, exactly as in the paper; $z(n) \le z(n, K_{2,2,t}^{(3)})$ for $t \ge 2$ because every box-free hypergraph is $K_{2,2,t}^{(3)}$-free; and fourth roots turn $|H|^4 \le (t+2)\,n^{11}$ into $z(n) \le 4\,n^{11/4}$ and $z(n, K_{2,2,t}^{(3)}) \le (t+2)\,n^{11/4}$.

## Verification

- **Lean toolchain:** `leanprover/lean4:v4.35.0-rc2` / Mathlib `v4.35.0-rc2`
- **Axioms:** Standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`) for all five compared theorems; zero `sorry`, zero `native_decide`, no custom axioms
- **Independent checks:** `lake build`, `leanchecker`, `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb`, and `lake comparator` (Lean kernel, `nanoda` + `con-ron`); `scripts/verify-comparator.sh` runs the same comparison inside the `bwrap` sandbox on Linux

## References

- D. Menezes, *The Three-Dimensional Erdős Box Problem Has Exponent 11/4*, arXiv:2609.22381 [math.CO] (2026), https://arxiv.org/abs/2609.22381.
- P. Erdős, *On extremal problems of graphs and generalized graphs*, Israel J. Math. **2** (1964), 183–190, https://doi.org/10.1007/BF02759942.

## License

Apache-2.0 (see `LICENSE`).
