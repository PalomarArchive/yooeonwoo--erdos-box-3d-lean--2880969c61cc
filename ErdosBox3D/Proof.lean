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
public import ErdosBox3D.Construction
public import ErdosBox3D.UpperBound

@[expose] public section

/-!
# The three-dimensional Erdős box problem has exponent `11/4`

This file assembles the main results of D. Menezes, *The Three-Dimensional Erdős Box Problem Has
Exponent 11/4* (arXiv:2609.22381):

* `erdos_box_3d_construction_proved` (in `ErdosBox3D.Construction`): Theorem 1.1;
* `erdos_box_3d_lower_bound_proved`: the explicit lower bound `z(n) > (n / 16) ^ (11 / 4)` from
  the proof of Corollary 1.2;
* `erdos_box_3d_upper_bound_proved`: Erdős's upper bound `z(n) ≤ 4 n ^ (11 / 4)`;
* `erdos_box_3d_theta_proved`: Corollary 1.2, `z(n) = Θ(n ^ (11 / 4))`;
* `erdos_box_3d_asymmetric_proved`: Corollary 4.1, `z(n, K_{2,2,t}^{(3)}) = Θ_t(n ^ (11 / 4))`
  for every `t ≥ 2`.
-/

namespace ErdosBox3D

/-! ### Basic properties of `z` and `zAsym` -/

theorem bddAbove_card {n : ℕ} (P : Finset (Fin n × Fin n × Fin n) → Prop) :
    BddAbove {(H.card) | (H : Finset (Fin n × Fin n × Fin n)) (_ : P H)} := by
  refine ⟨Fintype.card (Fin n × Fin n × Fin n), ?_⟩
  rintro _ ⟨H, -, rfl⟩
  exact Finset.card_le_univ H

theorem le_z {n : ℕ} {H : Finset (Fin n × Fin n × Fin n)}
    (hH : IsBoxFree (H : Set (Fin n × Fin n × Fin n))) : H.card ≤ z n :=
  le_csSup (bddAbove_card _) ⟨H, hH, rfl⟩

theorem le_zAsym {t n : ℕ} {H : Finset (Fin n × Fin n × Fin n)}
    (hH : IsAsymBoxFree t (H : Set (Fin n × Fin n × Fin n))) : H.card ≤ zAsym t n :=
  le_csSup (bddAbove_card _) ⟨H, hH, rfl⟩

theorem isBoxFree_empty {α β γ : Type*} : IsBoxFree (∅ : Set (α × β × γ)) :=
  fun _ _ _ _ _ _ _ _ _ h => (Set.mem_empty_iff_false _).1 h.1

/-- The maximum in the definition of `z n` is attained. -/
theorem exists_isBoxFree_card_eq_z (n : ℕ) :
    ∃ H : Finset (Fin n × Fin n × Fin n),
      IsBoxFree (H : Set (Fin n × Fin n × Fin n)) ∧ H.card = z n := by
  obtain ⟨H, hH, hc⟩ := Nat.sSup_mem
    (s := {(H.card) | (H : Finset (Fin n × Fin n × Fin n))
      (_ : IsBoxFree (H : Set (Fin n × Fin n × Fin n)))})
    ⟨0, ∅, by rw [Finset.coe_empty]; exact isBoxFree_empty, rfl⟩ (bddAbove_card _)
  exact ⟨H, hH, hc⟩

/-- Since `K_{2,2,t}^{(3)}` contains a box for `t ≥ 2`, every box-free hypergraph is
`K_{2,2,t}^{(3)}`-free. -/
theorem IsBoxFree.isAsymBoxFree {α β γ : Type*} {H : Set (α × β × γ)} (hH : IsBoxFree H) {t : ℕ}
    (ht : 2 ≤ t) : IsAsymBoxFree t H := by
  intro x₀ x₁ hx y₀ y₁ hy Z hZ hall
  obtain ⟨z₀, hz₀, z₁, hz₁, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < Z.card)
  exact hH x₀ x₁ hx y₀ y₁ hy z₀ z₁ hne
    ⟨(hall z₀ hz₀).1, (hall z₁ hz₁).1, (hall z₀ hz₀).2.1, (hall z₁ hz₁).2.1,
      (hall z₀ hz₀).2.2.1, (hall z₁ hz₁).2.2.1, (hall z₀ hz₀).2.2.2, (hall z₁ hz₁).2.2.2⟩

/-- `z(n, K_{2,2,t}^{(3)}) ≥ z(n)` for `t ≥ 2`. -/
theorem z_le_zAsym {t : ℕ} (ht : 2 ≤ t) (n : ℕ) : z n ≤ zAsym t n := by
  obtain ⟨H, hH, hc⟩ := exists_isBoxFree_card_eq_z n
  rw [← hc]
  exact le_zAsym (hH.isAsymBoxFree ht)

/-! ### Upper bounds -/

/-- Erdős's bound for `z(n, K_{2,2,t}^{(3)})`, in integer form. -/
theorem zAsym_pow_four_le (t n : ℕ) : zAsym t n ^ 4 ≤ (t + 2) * n ^ 11 := by
  rcases Set.eq_empty_or_nonempty {(H.card) | (H : Finset (Fin n × Fin n × Fin n))
    (_ : IsAsymBoxFree t (H : Set (Fin n × Fin n × Fin n)))} with h | h
  · have h0 : zAsym t n = 0 := by
      unfold zAsym
      rw [h]
      simp
    rw [h0]
    simp
  · obtain ⟨H, hH, hc⟩ := Nat.sSup_mem h (bddAbove_card _)
    have h4 := card_pow_four_le H hH
    rw [hc] at h4
    exact h4

/-- Erdős's bound for `z(n)`, in integer form. -/
theorem z_pow_four_le (n : ℕ) : z n ^ 4 ≤ 4 * n ^ 11 := by
  obtain ⟨H, hH, hc⟩ := exists_isBoxFree_card_eq_z n
  have h4 := card_pow_four_le H (hH.isAsymBoxFree le_rfl)
  rw [hc] at h4
  exact h4

/-- Taking fourth roots in `a ^ 4 ≤ c * n ^ 11`. -/
theorem natCast_le_of_pow_four_le {a c n : ℕ} (h : a ^ 4 ≤ c * n ^ 11) (hc : 1 ≤ c) :
    (a : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ ((11 : ℝ) / 4) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h11 : ((n : ℝ) ^ ((11 : ℝ) / 4)) ^ 4 = (n : ℝ) ^ 11 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
    norm_num
  have hb : 0 ≤ (c : ℝ) * (n : ℝ) ^ ((11 : ℝ) / 4) := by positivity
  by_contra hlt
  have h4 := pow_lt_pow_left₀ (not_le.1 hlt) hb (by norm_num : (4 : ℕ) ≠ 0)
  rw [mul_pow, h11] at h4
  have h5 : (a : ℝ) ^ 4 ≤ (c : ℝ) * (n : ℝ) ^ 11 := by exact_mod_cast h
  have h1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h6 : (c : ℝ) ≤ (c : ℝ) ^ 4 := by
    calc (c : ℝ) = (c : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (c : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have h7 : (c : ℝ) * (n : ℝ) ^ 11 ≤ (c : ℝ) ^ 4 * (n : ℝ) ^ 11 :=
    mul_le_mul_of_nonneg_right h6 (by positivity)
  linarith

/-- **Erdős (1964)**: `z(n) ≤ 4 n ^ (11 / 4)`. -/
theorem z_le (n : ℕ) : (z n : ℝ) ≤ 4 * (n : ℝ) ^ ((11 : ℝ) / 4) := by
  have h := natCast_le_of_pow_four_le (z_pow_four_le n) (by norm_num)
  simpa using h

/-- **Erdős (1964)**: `z(n, K_{2,2,t}^{(3)}) ≤ (t + 2) n ^ (11 / 4)`. -/
theorem zAsym_le (t n : ℕ) : (zAsym t n : ℝ) ≤ ((t : ℝ) + 2) * (n : ℝ) ^ ((11 : ℝ) / 4) := by
  have h := natCast_le_of_pow_four_le (zAsym_pow_four_le t n) (by omega)
  simpa using h

/-! ### The main theorems -/

/-- The explicit lower bound in the proof of **Corollary 1.2**: `z(n) > (n / 16) ^ (11 / 4)` for
every `n ≥ 1`. -/
theorem erdos_box_3d_lower_bound_proved (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) / 16) ^ ((11 : ℝ) / 4) < (z n : ℝ) := by
  -- `m = ⌊log₁₆ n⌋` and `q = 2 ^ m`, so that `q ^ 4 = 16 ^ m ≤ n < 16 q ^ 4`
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.log 16 n := ⟨_, rfl⟩
  have h1 : 16 ^ m ≤ n := hm ▸ Nat.pow_log_le_self 16 (by omega)
  have h2 : n < 16 ^ (m + 1) := hm ▸ Nat.lt_pow_succ_log_self (by norm_num) n
  have hq4 : (2 ^ m) ^ 4 = 16 ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  -- add `n - q ^ 4` isolated vertices to each part of the hypergraph of Theorem 1.1
  obtain ⟨H₀, hH₀, hc₀⟩ := erdos_box_3d_construction_proved m (2 ^ m) rfl
  obtain ⟨H, hH, hc⟩ := exists_boxFree_fin (V := Fin ((2 ^ m) ^ 4)) (n := n)
    (by rw [Fintype.card_fin, hq4]; exact h1) H₀ hH₀
  have hz : (2 ^ m) ^ 11 ≤ z n := by
    rw [← hc₀, ← hc]
    exact le_z hH
  have hlt : (n : ℝ) / 16 < ((2 : ℝ) ^ m) ^ 4 := by
    rw [div_lt_iff₀ (by norm_num)]
    have h3 : (n : ℝ) < (16 : ℝ) ^ (m + 1) := by exact_mod_cast h2
    have h4 : ((2 : ℝ) ^ m) ^ 4 = (16 : ℝ) ^ m := by exact_mod_cast hq4
    rw [h4, ← pow_succ]
    exact h3
  calc ((n : ℝ) / 16) ^ ((11 : ℝ) / 4) < (((2 : ℝ) ^ m) ^ 4) ^ ((11 : ℝ) / 4) :=
        Real.rpow_lt_rpow (by positivity) hlt (by norm_num)
    _ = ((2 : ℝ) ^ m) ^ 11 := by
        rw [← Real.rpow_natCast (((2 : ℝ) ^ m)) 4, ← Real.rpow_mul (by positivity)]
        norm_num
    _ ≤ (z n : ℝ) := by exact_mod_cast hz

/-- **Erdős (1964)**, the upper bound in **Corollary 1.2**: `z(n) = O(n ^ (11 / 4))`. -/
theorem erdos_box_3d_upper_bound_proved :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (z n : ℝ) ≤ C * (n : ℝ) ^ ((11 : ℝ) / 4) :=
  ⟨4, by norm_num, fun n _ => z_le n⟩

/-- The lower bound `(n / 16) ^ (11 / 4) = (1 / 16) ^ (11 / 4) * n ^ (11 / 4)`. -/
theorem const_mul_rpow_lt_z (n : ℕ) (hn : 1 ≤ n) :
    ((1 : ℝ) / 16) ^ ((11 : ℝ) / 4) * (n : ℝ) ^ ((11 : ℝ) / 4) < (z n : ℝ) := by
  rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg n),
    show (1 : ℝ) / 16 * (n : ℝ) = (n : ℝ) / 16 by ring]
  exact erdos_box_3d_lower_bound_proved n hn

/-- **Corollary 1.2**: `z(n) = Θ(n ^ (11 / 4))`. -/
theorem erdos_box_3d_theta_proved :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ ((11 : ℝ) / 4) ≤ (z n : ℝ) ∧
        (z n : ℝ) ≤ c₂ * (n : ℝ) ^ ((11 : ℝ) / 4) :=
  ⟨((1 : ℝ) / 16) ^ ((11 : ℝ) / 4), 4, by positivity, by norm_num,
    fun n hn => ⟨(const_mul_rpow_lt_z n hn).le, z_le n⟩⟩

/-- **Corollary 4.1**: `z(n, K_{2,2,t}^{(3)}) = Θ_t(n ^ (11 / 4))` for each fixed `t ≥ 2`. -/
theorem erdos_box_3d_asymmetric_proved (t : ℕ) (ht : 2 ≤ t) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ ((11 : ℝ) / 4) ≤ (zAsym t n : ℝ) ∧
        (zAsym t n : ℝ) ≤ c₂ * (n : ℝ) ^ ((11 : ℝ) / 4) := by
  refine ⟨((1 : ℝ) / 16) ^ ((11 : ℝ) / 4), (t : ℝ) + 2, by positivity, by positivity,
    fun n hn => ⟨?_, zAsym_le t n⟩⟩
  have h : (z n : ℝ) ≤ (zAsym t n : ℝ) := by exact_mod_cast z_le_zAsym ht n
  exact (const_mul_rpow_lt_z n hn).le.trans h

/-! ### The corollaries in asymptotic notation -/

open Filter Asymptotics in
/-- Two-sided bounds with explicit constants for all `n ≥ 1`, as in `erdos_box_3d_theta_proved`
and `erdos_box_3d_asymmetric_proved`, give `f = Θ(n ^ (11 / 4))` as `n → ∞`. -/
theorem isTheta_of_bounds {f : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ ((11 : ℝ) / 4) ≤ f n ∧
      f n ≤ c₂ * (n : ℝ) ^ ((11 : ℝ) / 4)) :
    f =Θ[atTop] fun n : ℕ => (n : ℝ) ^ ((11 : ℝ) / 4) := by
  have hpos : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ ((11 : ℝ) / 4) := fun n => by positivity
  refine ⟨IsBigO.of_bound c₂ ?_, IsBigO.of_bound c₁⁻¹ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hf : 0 ≤ f n := (mul_nonneg hc₁.le (hpos n)).trans (h n hn).1
    rw [Real.norm_of_nonneg hf, Real.norm_of_nonneg (hpos n)]
    exact (h n hn).2
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hf : 0 ≤ f n := (mul_nonneg hc₁.le (hpos n)).trans (h n hn).1
    rw [Real.norm_of_nonneg hf, Real.norm_of_nonneg (hpos n), inv_mul_eq_div,
      le_div_iff₀' hc₁]
    exact (h n hn).1

open Filter Asymptotics in
/-- **Corollary 1.2** in asymptotic notation: `z(n) = Θ(n ^ (11 / 4))` as `n → ∞`. -/
theorem z_isTheta :
    (fun n : ℕ => (z n : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ ((11 : ℝ) / 4) := by
  obtain ⟨c₁, c₂, hc₁, -, h⟩ := erdos_box_3d_theta_proved
  exact isTheta_of_bounds hc₁ h

open Filter Asymptotics in
/-- **Corollary 4.1** in asymptotic notation: `z(n, K_{2,2,t}^{(3)}) = Θ_t(n ^ (11 / 4))` as
`n → ∞`, for each fixed `t ≥ 2`. -/
theorem zAsym_isTheta {t : ℕ} (ht : 2 ≤ t) :
    (fun n : ℕ => (zAsym t n : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ ((11 : ℝ) / 4) := by
  obtain ⟨c₁, c₂, hc₁, -, h⟩ := erdos_box_3d_asymmetric_proved t ht
  exact isTheta_of_bounds hc₁ h

end ErdosBox3D
