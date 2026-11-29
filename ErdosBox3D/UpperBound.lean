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

public import Mathlib
public import ErdosBox3D.Defs

@[expose] public section

/-!
# Erdős's upper bound `z(n, K_{2,2,t}^{(3)}) = O_t(n^{11/4})`

This file proves the upper bound of P. Erdős, *On extremal problems of graphs and generalized
graphs*, Israel J. Math. 2 (1964), Theorem 1, for the hypergraphs `K_{2,2,t}^{(3)}`, `t ≥ 0`
(the box is the case `t = 2`), in the explicit form

`|H| ^ 4 ≤ (t + 2) * n ^ 11` for every `K_{2,2,t}^{(3)}`-free `H ⊆ [n]³`.

The proof is Erdős's double counting. For `z ∈ [n]` let `G_z = {(x, y) | (x, y, z) ∈ H}` and let
`N_z` be the number of quadruples `(x, x', y, y')` with `(x, y), (x', y), (x, y'), (x', y') ∈ G_z`.

* Cauchy–Schwarz, applied twice in the bipartite graph `G_z`, gives `|G_z| ^ 4 ≤ n ^ 4 * N_z`
  (`sum_pow_four_le`); this is the two-dimensional (Kővári–Sós–Turán) step.
* Jensen's inequality for `x ↦ x ^ 4` gives `|H| ^ 4 = (∑_z |G_z|) ^ 4 ≤ n ^ 3 * ∑_z |G_z| ^ 4`.
* For fixed `x ≠ x'` and `y ≠ y'` fewer than `t` values of `z` have all four triples in `H`,
  because `H` is `K_{2,2,t}^{(3)}`-free; the degenerate quadruples (`x = x'` or `y = y'`)
  contribute at most `2 n ^ 4` in total. Hence `∑_z N_z ≤ (t + 2) * n ^ 4`.
-/

namespace ErdosBox3D

/-- Cauchy–Schwarz, twice: a weighted bipartite graph `g` on `X × Y` satisfies
`(∑ g) ^ 4 ≤ |X|² |Y|² · (number of weighted 4-cycles)`. -/
theorem sum_pow_four_le {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y → ℕ) :
    (∑ x, ∑ y, g x y) ^ 4 ≤
      Fintype.card X ^ 2 * Fintype.card Y ^ 2 *
        ∑ x, ∑ x', ∑ y, ∑ y', g x y * g x' y * (g x y' * g x' y') := by
  -- first Cauchy–Schwarz, over `y`
  have h1 : (∑ x, ∑ y, g x y) ^ 2 ≤ Fintype.card Y * ∑ x, ∑ x', ∑ y, g x y * g x' y := by
    calc (∑ x, ∑ y, g x y) ^ 2 = (∑ y, ∑ x, g x y) ^ 2 := by rw [Finset.sum_comm]
      _ ≤ Fintype.card Y * ∑ y, (∑ x, g x y) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun y => ∑ x, g x y)
      _ = Fintype.card Y * ∑ x, ∑ x', ∑ y, g x y * g x' y := by
        congr 1
        simp_rw [sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  -- second Cauchy–Schwarz, over the pairs `(x, x')`
  have h4 : ∀ x x', (∑ y, g x y * g x' y) ^ 2 =
      ∑ y, ∑ y', g x y * g x' y * (g x y' * g x' y') := by
    intro x x'
    rw [sq, Finset.sum_mul_sum]
  have h2 : (∑ x, ∑ x', ∑ y, g x y * g x' y) ^ 2 ≤
      Fintype.card X ^ 2 * ∑ x, ∑ x', ∑ y, ∑ y', g x y * g x' y * (g x y' * g x' y') := by
    calc (∑ x, ∑ x', ∑ y, g x y * g x' y) ^ 2
        ≤ Fintype.card X * ∑ x, (∑ x', ∑ y, g x y * g x' y) ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun x => ∑ x', ∑ y, g x y * g x' y)
      _ ≤ Fintype.card X * ∑ x, Fintype.card X * ∑ x', (∑ y, g x y * g x' y) ^ 2 := by
          refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun x _ => ?_)
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun x' => ∑ y, g x y * g x' y)
      _ = Fintype.card X ^ 2 * ∑ x, ∑ x', ∑ y, ∑ y', g x y * g x' y * (g x y' * g x' y') := by
          simp_rw [h4, ← Finset.mul_sum]
          ring
  calc (∑ x, ∑ y, g x y) ^ 4 = ((∑ x, ∑ y, g x y) ^ 2) ^ 2 := by ring
    _ ≤ (Fintype.card Y * ∑ x, ∑ x', ∑ y, g x y * g x' y) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = Fintype.card Y ^ 2 * (∑ x, ∑ x', ∑ y, g x y * g x' y) ^ 2 := by ring
    _ ≤ Fintype.card Y ^ 2 * (Fintype.card X ^ 2 *
          ∑ x, ∑ x', ∑ y, ∑ y', g x y * g x' y * (g x y' * g x' y')) :=
        Nat.mul_le_mul_left _ h2
    _ = _ := by ring

/-- **Erdős (1964)**: a `K_{2,2,t}^{(3)}`-free subset `H` of `[n]³` satisfies
`|H| ^ 4 ≤ (t + 2) * n ^ 11`. -/
theorem card_pow_four_le {n t : ℕ} (H : Finset (Fin n × Fin n × Fin n))
    (hH : IsAsymBoxFree t (H : Set (Fin n × Fin n × Fin n))) :
    H.card ^ 4 ≤ (t + 2) * n ^ 11 := by
  classical
  -- `f` is the indicator function of `H`
  obtain ⟨f, hf⟩ : ∃ f : Fin n → Fin n → Fin n → ℕ,
      ∀ x y z, f x y z = if (x, y, z) ∈ H then 1 else 0 := ⟨_, fun _ _ _ => rfl⟩
  have hcard : H.card = ∑ z, ∑ x, ∑ y, f x y z := by
    have h0 : H.card = ∑ p : Fin n × Fin n × Fin n, if p ∈ H then 1 else 0 := by simp
    calc H.card = ∑ x, ∑ y, ∑ z, f x y z := by
          rw [h0, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, hf]
      _ = ∑ x, ∑ z, ∑ y, f x y z := Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ z, ∑ x, ∑ y, f x y z := Finset.sum_comm
  -- Jensen's inequality over `z`
  have h1 : (∑ z, ∑ x, ∑ y, f x y z) ^ 4 ≤ n ^ 3 * ∑ z, (∑ x, ∑ y, f x y z) ^ 4 := by
    simpa using pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin n)))
      (f := fun z => ∑ x, ∑ y, f x y z) (fun _ _ => Nat.zero_le _) 3
  -- Cauchy–Schwarz inside each link graph `G_z`
  have h2 : ∀ z, (∑ x, ∑ y, f x y z) ^ 4 ≤
      n ^ 4 * ∑ x, ∑ x', ∑ y, ∑ y', f x y z * f x' y z * (f x y' z * f x' y' z) := by
    intro z
    have := sum_pow_four_le (fun x y => f x y z)
    rw [Fintype.card_fin] at this
    calc (∑ x, ∑ y, f x y z) ^ 4
        ≤ n ^ 2 * n ^ 2 * ∑ x, ∑ x', ∑ y, ∑ y', f x y z * f x' y z * (f x y' z * f x' y' z) :=
          this
      _ = _ := by ring
  -- the number of `z` completing a quadruple `(x, x', y, y')`
  have hP : ∀ x x' y y' z, f x y z * f x' y z * (f x y' z * f x' y' z) =
      if (x, y, z) ∈ H ∧ (x', y, z) ∈ H ∧ (x, y', z) ∈ H ∧ (x', y', z) ∈ H then 1 else 0 := by
    intro x x' y y' z
    simp only [hf]
    by_cases h1 : (x, y, z) ∈ H <;> by_cases h2 : (x', y, z) ∈ H <;>
      by_cases h3 : (x, y', z) ∈ H <;> by_cases h4 : (x', y', z) ∈ H <;> simp [h1, h2, h3, h4]
  have hpt : ∀ x x' y y', ∑ z, f x y z * f x' y z * (f x y' z * f x' y' z) ≤
      (if x = x' then n else 0) + (if y = y' then n else 0) + t := by
    intro x x' y y'
    simp_rw [hP]
    rw [← Finset.card_filter]
    have htriv : (Finset.univ.filter fun z : Fin n =>
        (x, y, z) ∈ H ∧ (x', y, z) ∈ H ∧ (x, y', z) ∈ H ∧ (x', y', z) ∈ H).card ≤ n := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun z : Fin n =>
        (x, y, z) ∈ H ∧ (x', y, z) ∈ H ∧ (x, y', z) ∈ H ∧ (x', y', z) ∈ H)
    by_cases hx : x = x'
    · rw [ite_eq_left hx]
      omega
    by_cases hy : y = y'
    · rw [ite_eq_left hy]
      omega
    -- `x ≠ x'` and `y ≠ y'`: fewer than `t` values of `z`, as `H` is `K_{2,2,t}`-free
    have hlt : (Finset.univ.filter fun z : Fin n =>
        (x, y, z) ∈ H ∧ (x', y, z) ∈ H ∧ (x, y', z) ∈ H ∧ (x', y', z) ∈ H).card < t := by
      by_contra hge
      obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq (not_lt.1 hge)
      refine hH x x' hx y y' hy Z hZcard fun z hz => ?_
      have hz' := (Finset.mem_filter.1 (hZsub hz)).2
      exact ⟨Finset.mem_coe.2 hz'.1, Finset.mem_coe.2 hz'.2.2.1, Finset.mem_coe.2 hz'.2.1,
        Finset.mem_coe.2 hz'.2.2.2⟩
    omega
  have h3 : ∑ z, ∑ x, ∑ x', ∑ y, ∑ y', f x y z * f x' y z * (f x y' z * f x' y' z) ≤
      (t + 2) * n ^ 4 := by
    calc ∑ z, ∑ x, ∑ x', ∑ y, ∑ y', f x y z * f x' y z * (f x y' z * f x' y' z)
        = ∑ x, ∑ x', ∑ y, ∑ y', ∑ z, f x y z * f x' y z * (f x y' z * f x' y' z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
      _ ≤ ∑ x : Fin n, ∑ x' : Fin n, ∑ y : Fin n, ∑ y' : Fin n,
            ((if x = x' then n else 0) + (if y = y' then n else 0) + t) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
            Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => hpt x x' y y'
      _ = (t + 2) * n ^ 4 := by
          have hA : ∀ x : Fin n, ∑ x' : Fin n, (if x = x' then n else 0) = n := by
            intro x
            simp
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, ← Finset.mul_sum, hA]
          ring
  calc H.card ^ 4 = (∑ z, ∑ x, ∑ y, f x y z) ^ 4 := by rw [hcard]
    _ ≤ n ^ 3 * ∑ z, (∑ x, ∑ y, f x y z) ^ 4 := h1
    _ ≤ n ^ 3 * ∑ z, n ^ 4 *
          ∑ x, ∑ x', ∑ y, ∑ y', f x y z * f x' y z * (f x y' z * f x' y' z) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun z _ => h2 z)
    _ = n ^ 7 * ∑ z, ∑ x, ∑ x', ∑ y, ∑ y', f x y z * f x' y z * (f x y' z * f x' y' z) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ n ^ 7 * ((t + 2) * n ^ 4) := Nat.mul_le_mul_left _ h3
    _ = (t + 2) * n ^ 11 := by ring

end ErdosBox3D
