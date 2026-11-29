/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# The Three-Dimensional Erdős Box Problem Has Exponent 11/4

Let $z(n)$ be the maximum number of edges in a tripartite $3$-uniform hypergraph with $n$ vertices
in each part and no copy of $K_{2,2,2}^{(3)}$ (a "box"). Erdős (1964) proved that
$z(n) = O(n^{11/4})$. Dean Menezes (2026) constructed, for each $q = 2^m$, a box-free hypergraph
with $q^4$ vertices in each part and $q^{11}$ edges, showing that $z(n) = \Theta(n^{11/4})$.

This file states the main results of Menezes's paper:

* `ErdosBox3D.erdos_box_3d_construction`: Theorem 1.1, the construction;
* `ErdosBox3D.erdos_box_3d_lower_bound`: the explicit lower bound $z(n) > (n/16)^{11/4}$ from the
  proof of Corollary 1.2;
* `ErdosBox3D.erdos_box_3d_upper_bound`: the upper bound $z(n) = O(n^{11/4})$ of Erdős (1964);
* `ErdosBox3D.erdos_box_3d_theta`: Corollary 1.2, $z(n) = \Theta(n^{11/4})$;
* `ErdosBox3D.erdos_box_3d_asymmetric`: Corollary 4.1,
  $z(n, K_{2,2,t}^{(3)}) = \Theta_t(n^{11/4})$ for each fixed $t \geq 2$.

*References:*
- D. Menezes, *The Three-Dimensional Erdős Box Problem Has Exponent 11/4*, arXiv:2609.22381
  [math.CO] (2026), https://arxiv.org/abs/2609.22381.
- P. Erdős, *On extremal problems of graphs and generalized graphs*, Israel J. Math. **2** (1964),
  183–190, https://doi.org/10.1007/BF02759942.
-/

namespace ErdosBox3D

/-- A tripartite $3$-uniform hypergraph $H \subseteq \alpha \times \beta \times \gamma$ is
*box-free* if it contains no copy of $K_{2,2,2}^{(3)}$: there are no distinct $x_0 \ne x_1$ in
$\alpha$, distinct $y_0 \ne y_1$ in $\beta$ and distinct $z_0 \ne z_1$ in $\gamma$ such that all
eight triples $(x_h, y_i, z_j)$ with $h, i, j \in \{0, 1\}$ belong to $H$. -/
def IsBoxFree {α β γ : Type*} (H : Set (α × β × γ)) : Prop :=
  ∀ x₀ x₁ : α, x₀ ≠ x₁ → ∀ y₀ y₁ : β, y₀ ≠ y₁ → ∀ z₀ z₁ : γ, z₀ ≠ z₁ →
    ¬ ((x₀, y₀, z₀) ∈ H ∧ (x₀, y₀, z₁) ∈ H ∧ (x₀, y₁, z₀) ∈ H ∧ (x₀, y₁, z₁) ∈ H ∧
      (x₁, y₀, z₀) ∈ H ∧ (x₁, y₀, z₁) ∈ H ∧ (x₁, y₁, z₀) ∈ H ∧ (x₁, y₁, z₁) ∈ H)

/-- A tripartite $3$-uniform hypergraph $H \subseteq \alpha \times \beta \times \gamma$ is
$K_{2,2,t}^{(3)}$-free if there are no distinct $x_0 \ne x_1$ in $\alpha$, distinct
$y_0 \ne y_1$ in $\beta$ and a $t$-element set $Z \subseteq \gamma$ such that all $4t$ triples
$(x_h, y_i, z)$ with $h, i \in \{0, 1\}$ and $z \in Z$ belong to $H$. -/
def IsAsymBoxFree {α β γ : Type*} (t : ℕ) (H : Set (α × β × γ)) : Prop :=
  ∀ x₀ x₁ : α, x₀ ≠ x₁ → ∀ y₀ y₁ : β, y₀ ≠ y₁ → ∀ Z : Finset γ, Z.card = t →
    ¬ ∀ z ∈ Z, (x₀, y₀, z) ∈ H ∧ (x₀, y₁, z) ∈ H ∧ (x₁, y₀, z) ∈ H ∧ (x₁, y₁, z) ∈ H

/-- `z n` is the maximum number of edges of a box-free tripartite $3$-uniform hypergraph with
$n$ vertices in each part, that is, the maximum cardinality of a box-free subset of
`Fin n × Fin n × Fin n`. -/
noncomputable def z (n : ℕ) : ℕ :=
  sSup {(H.card) | (H : Finset (Fin n × Fin n × Fin n))
    (_ : IsBoxFree (H : Set (Fin n × Fin n × Fin n)))}

/-- `zAsym t n` is $z(n, K_{2,2,t}^{(3)})$: the maximum number of edges of a
$K_{2,2,t}^{(3)}$-free tripartite $3$-uniform hypergraph with $n$ vertices in each part, that is,
the maximum cardinality of a $K_{2,2,t}^{(3)}$-free subset of `Fin n × Fin n × Fin n`. -/
noncomputable def zAsym (t n : ℕ) : ℕ :=
  sSup {(H.card) | (H : Finset (Fin n × Fin n × Fin n))
    (_ : IsAsymBoxFree t (H : Set (Fin n × Fin n × Fin n)))}

/-- **Theorem 1.1** (Menezes). For each $q = 2^m$, there is a box-free tripartite $3$-uniform
hypergraph with $q^4$ vertices in each part and $q^{11}$ edges. -/
theorem erdos_box_3d_construction (m q : ℕ) (hq : q = 2 ^ m) :
    ∃ H : Finset (Fin (q ^ 4) × Fin (q ^ 4) × Fin (q ^ 4)),
      IsBoxFree (H : Set (Fin (q ^ 4) × Fin (q ^ 4) × Fin (q ^ 4))) ∧ H.card = q ^ 11 := by
  sorry

/-- The explicit lower bound in the proof of **Corollary 1.2** (Menezes): for every $n \geq 1$,
$z(n) > (n/16)^{11/4}$. -/
theorem erdos_box_3d_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) / 16) ^ ((11 : ℝ) / 4) < (z n : ℝ) := by
  sorry

/-- **Erdős (1964)**, the upper bound in **Corollary 1.2**: $z(n) = O(n^{11/4})$. -/
theorem erdos_box_3d_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (z n : ℝ) ≤ C * (n : ℝ) ^ ((11 : ℝ) / 4) := by
  sorry

/-- **Corollary 1.2** (Menezes). As $n \to \infty$, we have $z(n) = \Theta(n^{11/4})$. -/
theorem erdos_box_3d_theta :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ ((11 : ℝ) / 4) ≤ (z n : ℝ) ∧
        (z n : ℝ) ≤ c₂ * (n : ℝ) ^ ((11 : ℝ) / 4) := by
  sorry

/-- **Corollary 4.1** (Menezes). For each fixed integer $t \geq 2$, we have
$z(n, K_{2,2,t}^{(3)}) = \Theta_t(n^{11/4})$ as $n \to \infty$. -/
theorem erdos_box_3d_asymmetric (t : ℕ) (ht : 2 ≤ t) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ ((11 : ℝ) / 4) ≤ (zAsym t n : ℝ) ∧
        (zAsym t n : ℝ) ≤ c₂ * (n : ℝ) ^ ((11 : ℝ) / 4) := by
  sorry

end ErdosBox3D
