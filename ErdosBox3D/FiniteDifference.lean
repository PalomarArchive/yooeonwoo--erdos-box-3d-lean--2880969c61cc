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

@[expose] public section

/-!
# The finite-difference lines (Section 2 and Lemma 3.2 of the paper)

This file contains the algebraic heart of D. Menezes, *The Three-Dimensional Erdős Box Problem
Has Exponent 11/4* (arXiv:2609.22381): Theorem 2.1 on the finite-difference lines and Lemma 3.2
on coplanar points.

In the paper `K = 𝔽_{q³}` with `q = 2ᵐ`, the Frobenius of `K` over `k = 𝔽_q` is `x ↦ x ^ q`, and
`τ(s) = s ^ d` with `d = q² - q + 1`. The only facts about these maps that the arguments use are

* `φ = (· ^ q)` is a ring endomorphism of `K` with `φ³ = id`,
* `τ 0 = 0` and `τ a * φ a = a * φ (φ a)` (that is, `d + q = q² + 1`),
* `K` has characteristic `2`.

We therefore work with an abstract structure `CubicFrobenius K` recording `φ` and `τ` with these
properties. The elements of `k` are the elements of `K` fixed by `φ`, and the trace and the norm
are `tr x = x + φ x + φ (φ x)` and `nm x = x * φ x * φ (φ x)`.

The one place where the paper uses that `K` is three-dimensional over `k` ("three vectors in a
plane through the origin are linearly dependent") is replaced by `exists_fixed_combination`, an
explicit instance of Cramer's rule: a plane through the origin is `{x | tr (d * x) = 0}`, which
is a linear relation between `x`, `φ x` and `φ (φ x)`.
-/

namespace ErdosBox3D

/-- A field `K` with an endomorphism `φ` such that `φ³ = id` (in the application the Frobenius
`x ↦ x ^ q` of `𝔽_{q³}`), together with a map `τ` satisfying `τ a * φ a = a * φ (φ a)`
(in the application the power map `τ(s) = s ^ (q² - q + 1)`). -/
structure CubicFrobenius (K : Type*) [Field K] where
  /-- The Frobenius `x ↦ x ^ q`. -/
  φ : K →+* K
  /-- The power map `τ(s) = s ^ (q² - q + 1)`. -/
  τ : K → K
  φ_cube : ∀ x, φ (φ (φ x)) = x
  τ_zero : τ 0 = 0
  τ_mul_φ : ∀ a, τ a * φ a = a * φ (φ a)

namespace CubicFrobenius

variable {K : Type*} [Field K] (C : CubicFrobenius K)

/-- The trace `Tr(x) = x + x ^ q + x ^ q²`. -/
def tr (x : K) : K := x + C.φ x + C.φ (C.φ x)

/-- The norm `N(x) = x ^ (q² + q + 1)`. -/
def nm (x : K) : K := x * C.φ x * C.φ (C.φ x)

/-- The direction-`1` finite difference `δ(s) = τ(s + 1) + τ(s)`. -/
def δ (s : K) : K := C.τ (s + 1) + C.τ s

theorem tr_add (x y : K) : C.tr (x + y) = C.tr x + C.tr y := by
  simp only [tr, map_add]; ring

theorem tr_fixed_mul {c : K} (hc : C.φ c = c) (x : K) : C.tr (c * x) = c * C.tr x := by
  simp only [tr, map_mul, hc]; ring

theorem φ_nm (x : K) : C.φ (C.nm x) = C.nm x := by
  simp only [nm, map_mul, C.φ_cube]; ring

theorem nm_ne_zero {x : K} (hx : x ≠ 0) : C.nm x ≠ 0 :=
  mul_ne_zero (mul_ne_zero hx ((map_ne_zero C.φ).2 hx))
    ((map_ne_zero C.φ).2 ((map_ne_zero C.φ).2 hx))

/-- `τ` is determined by `φ`: `τ(a) = a · a^{q²} / a^q`. -/
theorem τ_eq (a : K) : C.τ a = a * C.φ (C.φ a) / C.φ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [C.τ_zero]
  · rw [eq_div_iff ((map_ne_zero C.φ).2 ha)]
    exact C.τ_mul_φ a

theorem τ_mul (a b : K) : C.τ (a * b) = C.τ a * C.τ b := by
  simp only [τ_eq, map_mul]; ring

theorem τ_φ (a : K) : C.τ (C.φ a) = C.φ (C.τ a) := by
  simp only [τ_eq, map_div₀, map_mul]

/-- Equation (2.1) of the paper: `τ(s) ^ (q + 1) = s ^ 2`. -/
theorem τ_mul_φ_τ (a : K) : C.τ a * C.φ (C.τ a) = a ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [C.τ_zero]
  · have h1 := C.τ_mul_φ a
    have h2 : C.φ (C.τ a) * C.φ (C.φ a) = C.φ a * a := by
      have := congrArg C.φ h1
      simpa only [map_mul, C.φ_cube] using this
    have hne : C.φ a * C.φ (C.φ a) ≠ 0 :=
      mul_ne_zero ((map_ne_zero C.φ).2 ha) ((map_ne_zero C.φ).2 ((map_ne_zero C.φ).2 ha))
    apply mul_right_cancel₀ hne
    linear_combination (C.φ (C.τ a) * C.φ (C.φ a)) * h1 + (a * C.φ (C.φ a)) * h2

theorem τ_ne_zero {a : K} (ha : a ≠ 0) : C.τ a ≠ 0 := by
  intro h
  have h1 := C.τ_mul_φ_τ a
  rw [h, zero_mul] at h1
  exact ha ((pow_eq_zero_iff two_ne_zero).1 h1.symm)

variable [CharP K 2]

/-- `τ` is injective, because squaring is injective in characteristic `2`. -/
theorem τ_injective : Function.Injective C.τ := by
  intro a b h
  have : a ^ 2 = b ^ 2 := by rw [← C.τ_mul_φ_τ a, ← C.τ_mul_φ_τ b, h]
  exact CharTwo.sq_inj.1 this

/-- The map `u ↦ u ^ (q + 1)` is injective. -/
theorem mul_φ_inj {u v : K} (h : u * C.φ u = v * C.φ v) : u = v := by
  have : u ^ 2 = v ^ 2 := by
    rw [← C.τ_mul_φ_τ u, ← C.τ_mul_φ_τ v, ← C.τ_φ, ← C.τ_φ, ← C.τ_mul, ← C.τ_mul, h]
  exact CharTwo.sq_inj.1 this

theorem δ_ne_zero (s : K) : C.δ s ≠ 0 := by
  intro h
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h' : C.τ (s + 1) = C.τ s := by
    simp only [δ] at h
    linear_combination h - C.τ s * h2
  have := C.τ_injective h'
  simp at this

/-- The identity behind equation (2.2) of the paper: with `c = δ(s)` and `u = τ(s)`,
`(u + c) ^ (q + 1) = u ^ (q + 1) + 1`, that is, `u c^q + c u^q + c^{q+1} = 1`. -/
theorem key (s : K) :
    C.τ s * C.φ (C.δ s) + C.δ s * C.φ (C.τ s) + C.δ s * C.φ (C.δ s) = 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h1 := C.τ_mul_φ_τ (s + 1)
  have h0 := C.τ_mul_φ_τ s
  have hc : C.τ (s + 1) = C.δ s - C.τ s := by simp [δ]
  rw [hc, map_sub] at h1
  linear_combination h1 - h0 + (C.τ s * C.φ (C.δ s) + C.δ s * C.φ (C.τ s) + s) * h2

/-- **Theorem 2.1 (i)**: `c = δ(s)` is nonzero (`δ_ne_zero`) and satisfies `Tr(c) = N(c)`. -/
theorem tr_δ (s : K) : C.tr (C.δ s) = C.nm (C.δ s) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h := C.key s
  have h' := congrArg C.φ h
  have h'' := congrArg C.φ h'
  simp only [map_add, map_mul, map_one, C.φ_cube] at h' h''
  simp only [tr, nm]
  linear_combination (-(C.φ (C.φ (C.δ s)))) * h - C.δ s * h' - C.φ (C.δ s) * h'' +
    (C.τ s * C.φ (C.δ s) * C.φ (C.φ (C.δ s)) + C.δ s * C.φ (C.τ s) * C.φ (C.φ (C.δ s)) +
      C.δ s * C.φ (C.δ s) * C.φ (C.φ (C.τ s)) + C.δ s * C.φ (C.δ s) * C.φ (C.φ (C.δ s))) * h2

/-- **Theorem 2.1 (ii)**, forward direction: if `δ(t) = δ(s) = c`, then `τ(t) ∈ τ(s) + c k`. -/
theorem exists_fixed_of_δ_eq {s t : K} (h : C.δ t = C.δ s) :
    ∃ lam : K, C.φ lam = lam ∧ C.τ t = C.τ s + lam * C.δ s := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hs := C.key s
  have ht := C.key t
  rw [h] at ht
  have hc := C.δ_ne_zero s
  have hφc : C.φ (C.δ s) ≠ 0 := (map_ne_zero C.φ).2 hc
  refine ⟨(C.τ t - C.τ s) / C.δ s, ?_, ?_⟩
  · rw [map_div₀, map_sub, div_eq_div_iff hφc hc]
    linear_combination ht - hs - ((C.τ t - C.τ s) * C.φ (C.δ s)) * h2
  · rw [div_mul_cancel₀ _ hc]; ring

/-- Every point `p` of the line `τ(s) + c k`, `c = δ(s)`, satisfies
`(p + c) ^ (q + 1) = p ^ (q + 1) + 1`. -/
theorem mul_φ_line (s : K) {α : K} (hα : C.φ α = α) :
    (C.τ s + α * C.δ s + C.δ s) * C.φ (C.τ s + α * C.δ s + C.δ s) =
      (C.τ s + α * C.δ s) * C.φ (C.τ s + α * C.δ s) + 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hQ := C.key s
  simp only [map_add, map_mul, hα]
  linear_combination hQ + (α * C.δ s * C.φ (C.δ s)) * h2

/-- **Theorem 2.1 (ii)**, backward direction, in the form used in the paper: the lines
`τ(s) + δ(s) k` attached to different values of `δ` are disjoint. -/
theorem δ_eq_of_line_inter {s₀ s₁ α β : K} (hα : C.φ α = α) (hβ : C.φ β = β)
    (h : C.τ s₀ + α * C.δ s₀ = C.τ s₁ + β * C.δ s₁) : C.δ s₀ = C.δ s₁ := by
  have e₀ := C.mul_φ_line s₀ hα
  have e₁ := C.mul_φ_line s₁ hβ
  rw [h] at e₀
  exact add_left_cancel (C.mul_φ_inj (e₀.trans e₁.symm))

/-- **Theorem 2.1 (iii)**: if `δ(t) = λ δ(s)` with `λ ∈ k^×`, then `λ = 1`, so two different
lines `τ(s) + δ(s) k` are never parallel. -/
theorem fixed_eq_one {s t lam : K} (hlam : C.φ lam = lam) (h0 : lam ≠ 0)
    (h : C.δ t = lam * C.δ s) : lam = 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h1 := C.tr_δ s
  have h3 := C.tr_δ t
  rw [h] at h3
  simp only [tr, nm, map_mul, hlam] at h1 h3
  have hN : C.δ s * C.φ (C.δ s) * C.φ (C.φ (C.δ s)) ≠ 0 := C.nm_ne_zero (C.δ_ne_zero s)
  have hkey : lam * (C.δ s * C.φ (C.δ s) * C.φ (C.φ (C.δ s))) * (lam - 1) ^ 2 = 0 := by
    linear_combination -h3 + lam * h1 +
      (lam * (C.δ s * C.φ (C.δ s) * C.φ (C.φ (C.δ s))) -
        lam ^ 2 * (C.δ s * C.φ (C.δ s) * C.φ (C.φ (C.δ s)))) * h2
  have hsq : (lam - 1) ^ 2 = 0 := by
    rcases mul_eq_zero.1 hkey with h | h
    · exact absurd h (mul_ne_zero h0 hN)
    · exact h
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)

/-- **Theorem 2.1 (ii)**: `δ(t) = δ(s) = c` if and only if `τ(t) ∈ τ(s) + c k`. -/
theorem δ_eq_iff {s t : K} :
    C.δ t = C.δ s ↔ ∃ lam : K, C.φ lam = lam ∧ C.τ t = C.τ s + lam * C.δ s := by
  refine ⟨C.exists_fixed_of_δ_eq, ?_⟩
  rintro ⟨lam, hlam, h⟩
  refine (C.δ_eq_of_line_inter hlam (map_zero C.φ) ?_).symm
  rw [zero_mul, add_zero]
  exact h.symm

/-- **Theorem 2.1** of the paper. For `s ∈ K` let `c = δ(s)`. Then (i) `c ≠ 0` and
`Tr(c) = N(c)`; (ii) for `t ∈ K`, `δ(t) = c` if and only if `τ(t) ∈ τ(s) + c k`; (iii) if
`δ(t) = λ c` for some `t ∈ K` and `λ ∈ k^×`, then `λ = 1`. Here `λ ∈ k` is expressed as
`φ λ = λ`. -/
theorem finite_difference_lines (s : K) :
    (C.δ s ≠ 0 ∧ C.tr (C.δ s) = C.nm (C.δ s)) ∧
      (∀ t : K, C.δ t = C.δ s ↔ ∃ lam : K, C.φ lam = lam ∧ C.τ t = C.τ s + lam * C.δ s) ∧
        ∀ t lam : K, C.φ lam = lam → lam ≠ 0 → C.δ t = lam * C.δ s → lam = 1 :=
  ⟨⟨C.δ_ne_zero s, C.tr_δ s⟩, fun _ => C.δ_eq_iff, fun _ _ hlam h0 h => C.fixed_eq_one hlam h0 h⟩

omit [CharP K 2] in
/-- Cramer's rule in a plane `{x | Tr(d x) = 0}` through the origin: for `x₀ ≠ 0`, `x₁` and `e`
in such a plane, either `x₁` is a `k`-multiple of `x₀`, or `e` is a `k`-linear combination of
`x₀` and `x₁`. This replaces the dimension count `dim_k K = 3` of the paper. -/
theorem exists_fixed_combination {d x₀ x₁ e : K} (hd : d ≠ 0) (hx₀ : x₀ ≠ 0)
    (h₀ : C.tr (d * x₀) = 0) (h₁ : C.tr (d * x₁) = 0) (he : C.tr (d * e) = 0) :
    (∃ lam : K, C.φ lam = lam ∧ x₁ = lam * x₀) ∨
      ∃ α β : K, C.φ α = α ∧ C.φ β = β ∧ e = α * x₀ + β * x₁ := by
  simp only [tr, map_mul] at h₀ h₁ he
  by_cases hm : x₀ * C.φ x₁ - C.φ x₀ * x₁ = 0
  · left
    have hφx₀ : C.φ x₀ ≠ 0 := (map_ne_zero C.φ).2 hx₀
    refine ⟨x₁ / x₀, ?_, ?_⟩
    · rw [map_div₀, div_eq_div_iff hφx₀ hx₀]
      linear_combination hm
    · rw [div_mul_cancel₀ _ hx₀]
  · right
    have hd₂ : C.φ (C.φ d) ≠ 0 := (map_ne_zero C.φ).2 ((map_ne_zero C.φ).2 hd)
    have hφm : C.φ (C.φ d) * C.φ (x₀ * C.φ x₁ - C.φ x₀ * x₁) =
        d * (x₀ * C.φ x₁ - C.φ x₀ * x₁) := by
      simp only [map_sub, map_mul]
      linear_combination C.φ x₀ * h₁ - C.φ x₁ * h₀
    have hφm0 : C.φ (x₀ * C.φ x₁ - C.φ x₀ * x₁) ≠ 0 := (map_ne_zero C.φ).2 hm
    refine ⟨(e * C.φ x₁ - C.φ e * x₁) / (x₀ * C.φ x₁ - C.φ x₀ * x₁),
      (x₀ * C.φ e - C.φ x₀ * e) / (x₀ * C.φ x₁ - C.φ x₀ * x₁), ?_, ?_, ?_⟩
    · have hnum : C.φ (C.φ d) * C.φ (e * C.φ x₁ - C.φ e * x₁) =
          d * (e * C.φ x₁ - C.φ e * x₁) := by
        simp only [map_sub, map_mul]
        linear_combination C.φ e * h₁ - C.φ x₁ * he
      rw [map_div₀, div_eq_div_iff hφm0 hm]
      apply mul_left_cancel₀ hd₂
      linear_combination (x₀ * C.φ x₁ - C.φ x₀ * x₁) * hnum -
        (e * C.φ x₁ - C.φ e * x₁) * hφm
    · have hnum : C.φ (C.φ d) * C.φ (x₀ * C.φ e - C.φ x₀ * e) =
          d * (x₀ * C.φ e - C.φ x₀ * e) := by
        simp only [map_sub, map_mul]
        linear_combination C.φ x₀ * he - C.φ e * h₀
      rw [map_div₀, div_eq_div_iff hφm0 hm]
      apply mul_left_cancel₀ hd₂
      linear_combination (x₀ * C.φ x₁ - C.φ x₀ * x₁) * hnum -
        (x₀ * C.φ e - C.φ x₀ * e) * hφm
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hm]
      ring

/-- **Lemma 3.2** of the paper. Let `Y₀ ≠ Y₁`, `Z₀ ≠ Z₁` and `A_{ij} = τ(Y_i + Z_j)`. If the four
points `A_{ij}` lie in an affine plane `{x | Tr(x D) = ρ}` of `K` (`D ≠ 0`), then
`∑ A_{ij} = 0` and `∑ E(Y_i, Z_j) ≠ 0`, where `E(Y, Z) = Tr(Y^{2q} τ(Y + Z))`. -/
theorem coplanar {Y₀ Y₁ Z₀ Z₁ D ρ : K} (hY : Y₀ ≠ Y₁) (hZ : Z₀ ≠ Z₁) (hD : D ≠ 0)
    (h00 : C.tr (C.τ (Y₀ + Z₀) * D) = ρ) (h01 : C.tr (C.τ (Y₀ + Z₁) * D) = ρ)
    (h10 : C.tr (C.τ (Y₁ + Z₀) * D) = ρ) (h11 : C.tr (C.τ (Y₁ + Z₁) * D) = ρ) :
    C.τ (Y₀ + Z₀) + C.τ (Y₀ + Z₁) + C.τ (Y₁ + Z₀) + C.τ (Y₁ + Z₁) = 0 ∧
      C.tr (C.φ Y₀ ^ 2 * C.τ (Y₀ + Z₀) + C.φ Y₀ ^ 2 * C.τ (Y₀ + Z₁) +
        C.φ Y₁ ^ 2 * C.τ (Y₁ + Z₀) + C.φ Y₁ ^ 2 * C.τ (Y₁ + Z₁)) ≠ 0 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  -- `a = Y₀ + Y₁ ≠ 0` and `s_j = (Y₀ + Z_j) / a`, so that `Y_i + Z_j = a (s_j + i)`.
  obtain ⟨a, ha⟩ : ∃ a, a = Y₀ + Y₁ := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by
    intro h
    apply hY
    linear_combination -ha + h - Y₁ * h2
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, a * s₀ = Y₀ + Z₀ := ⟨(Y₀ + Z₀) / a, by field_simp⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, a * s₁ = Y₀ + Z₁ := ⟨(Y₀ + Z₁) / a, by field_simp⟩
  have hs₀' : a * (s₀ + 1) = Y₁ + Z₀ := by linear_combination hs₀ + ha + Y₀ * h2
  have hs₁' : a * (s₁ + 1) = Y₁ + Z₁ := by linear_combination hs₁ + ha + Y₀ * h2
  have hA00 : C.τ (Y₀ + Z₀) = C.τ a * C.τ s₀ := by rw [← C.τ_mul, hs₀]
  have hA01 : C.τ (Y₀ + Z₁) = C.τ a * C.τ s₁ := by rw [← C.τ_mul, hs₁]
  have hA10 : C.τ (Y₁ + Z₀) = C.τ a * C.τ (s₀ + 1) := by rw [← C.τ_mul, hs₀']
  have hA11 : C.τ (Y₁ + Z₁) = C.τ a * C.τ (s₁ + 1) := by rw [← C.τ_mul, hs₁']
  rw [hA00] at h00
  rw [hA01] at h01
  rw [hA10] at h10
  rw [hA11] at h11
  rw [hA00, hA01, hA10, hA11]
  have e₀ : C.δ s₀ = C.τ (s₀ + 1) + C.τ s₀ := rfl
  have e₁ : C.δ s₁ = C.τ (s₁ + 1) + C.τ s₁ := rfl
  -- The plane contains the directions `τ(a) δ(s₀)`, `τ(a) δ(s₁)` and `τ(a) (τ(s₀) + τ(s₁))`.
  have hd : C.τ a * D ≠ 0 := mul_ne_zero (C.τ_ne_zero ha0) hD
  have hd₀ : C.tr (C.τ a * D * C.δ s₀) = 0 := by
    have : C.τ a * D * C.δ s₀ = C.τ a * C.τ (s₀ + 1) * D + C.τ a * C.τ s₀ * D := by
      rw [e₀]; ring
    rw [this, C.tr_add, h10, h00]
    linear_combination ρ * h2
  have hd₁ : C.tr (C.τ a * D * C.δ s₁) = 0 := by
    have : C.τ a * D * C.δ s₁ = C.τ a * C.τ (s₁ + 1) * D + C.τ a * C.τ s₁ * D := by
      rw [e₁]; ring
    rw [this, C.tr_add, h11, h01]
    linear_combination ρ * h2
  have hde : C.tr (C.τ a * D * (C.τ s₀ + C.τ s₁)) = 0 := by
    have : C.τ a * D * (C.τ s₀ + C.τ s₁) = C.τ a * C.τ s₀ * D + C.τ a * C.τ s₁ * D := by ring
    rw [this, C.tr_add, h00, h01]
    linear_combination ρ * h2
  -- The two fiber lines are coplanar, hence equal: `δ(s₀) = δ(s₁)`.
  have hc : C.δ s₀ = C.δ s₁ := by
    rcases C.exists_fixed_combination hd (C.δ_ne_zero s₀) hd₀ hd₁ hde with
      ⟨lam, hlam, h⟩ | ⟨α, β, hα, hβ, h⟩
    · have hlam0 : lam ≠ 0 := by
        rintro rfl
        exact C.δ_ne_zero s₁ (by simpa using h)
      have h1 := C.fixed_eq_one hlam hlam0 h
      rw [h, h1, one_mul]
    · exact C.δ_eq_of_line_inter hα hβ
        (by linear_combination h + (α * C.δ s₀ - C.τ s₁) * h2)
  refine ⟨?_, ?_⟩
  · linear_combination (-(C.τ a)) * e₀ - C.τ a * e₁ + C.τ a * hc + (C.τ a * C.δ s₁) * h2
  · -- `τ(s₁) = τ(s₀) + λ δ(s₀)` with `λ ∈ k^×`.
    obtain ⟨lam, hlam, hl⟩ := C.exists_fixed_of_δ_eq hc.symm
    have hlam0 : lam ≠ 0 := by
      rintro rfl
      apply hZ
      have hss : s₁ = s₀ := C.τ_injective (by simpa using hl)
      rw [hss] at hs₁
      linear_combination hs₁ - hs₀
    have eu : C.τ s₀ + C.τ s₁ = lam * C.δ s₀ := by
      linear_combination hl + C.τ s₀ * h2
    have ev : C.τ (s₀ + 1) + C.τ (s₁ + 1) = lam * C.δ s₀ := by
      linear_combination -e₀ - e₁ - hc - hl + (C.δ s₀ - C.τ s₀ - lam * C.δ s₀) * h2
    have hφa : C.φ a = C.φ Y₀ + C.φ Y₁ := by rw [ha, map_add]
    have eP : C.φ Y₀ ^ 2 + C.φ Y₁ ^ 2 = C.φ a ^ 2 := by
      rw [hφa]
      linear_combination (-(C.φ Y₀ * C.φ Y₁)) * h2
    have hτa := C.τ_mul_φ a
    have hS : C.φ Y₀ ^ 2 * (C.τ a * C.τ s₀) + C.φ Y₀ ^ 2 * (C.τ a * C.τ s₁) +
        C.φ Y₁ ^ 2 * (C.τ a * C.τ (s₀ + 1)) + C.φ Y₁ ^ 2 * (C.τ a * C.τ (s₁ + 1)) =
        C.nm a * lam * C.δ s₀ := by
      simp only [nm]
      linear_combination (C.φ Y₀ ^ 2 * C.τ a) * eu + (C.φ Y₁ ^ 2 * C.τ a) * ev +
        (C.τ a * lam * C.δ s₀) * eP + (C.φ a * lam * C.δ s₀) * hτa
    have hfix : C.φ (C.nm a * lam) = C.nm a * lam := by rw [map_mul, C.φ_nm, hlam]
    rw [hS, C.tr_fixed_mul hfix, C.tr_δ]
    exact mul_ne_zero (mul_ne_zero (C.nm_ne_zero ha0) hlam0) (C.nm_ne_zero (C.δ_ne_zero s₀))

end CubicFrobenius

end ErdosBox3D
