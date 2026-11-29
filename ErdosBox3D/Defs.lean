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

end ErdosBox3D
