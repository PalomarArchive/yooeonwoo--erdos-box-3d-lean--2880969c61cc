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
public import ErdosBox3D.FiniteDifference

@[expose] public section

/-!
# The construction (Section 3 of the paper)

This file builds the hypergraph `H_q` of Construction 3.1 of D. Menezes, *The Three-Dimensional
Erdős Box Problem Has Exponent 11/4* (arXiv:2609.22381) and proves Theorem 1.1: for `q = 2 ^ m`
there is a box-free subset of `Fin (q ^ 4) × Fin (q ^ 4) × Fin (q ^ 4)` with `q ^ 11` elements.

* `isBoxFree_edge` is the proof of Theorem 1.1 from Lemma 3.2 (`CubicFrobenius.coplanar`), for
  an abstract pair of fields `k ⊆ K` with a trace map.
* `exists_boxFree_of_cubicFrobenius` counts the edges: the triples `(W, y, z)` parametrize the
  edges, so there are `q³ · q⁴ · q⁴ = q¹¹` of them.
* `exists_boxFree_two_pow` instantiates this with `k = 𝔽_q = GaloisField 2 m`, its cubic extension
  `K = 𝔽_{q³}`, the Frobenius `x ↦ x ^ q`, the power map `τ(s) = s ^ (q² - q + 1)` and the field
  trace `Algebra.trace k K`.
-/

namespace ErdosBox3D

/-! ### Generalities on box-free hypergraphs -/

theorem IsBoxFree.mono {α β γ : Type*} {H H' : Set (α × β × γ)} (h : H ⊆ H')
    (hH' : IsBoxFree H') : IsBoxFree H := by
  intro x₀ x₁ hx y₀ y₁ hy z₀ z₁ hz ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact hH' x₀ x₁ hx y₀ y₁ hy z₀ z₁ hz ⟨h h1, h h2, h h3, h h4, h h5, h h6, h h7, h h8⟩

/-- A box-free hypergraph whose three parts are copies of a type `V` with at most `n` elements
can be relabelled into a box-free subset of `Fin n × Fin n × Fin n` of the same size. -/
theorem exists_boxFree_fin {V : Type*} [Fintype V] {n : ℕ} (hV : Fintype.card V ≤ n)
    (S : Finset (V × V × V)) (hS : IsBoxFree (S : Set (V × V × V))) :
    ∃ H : Finset (Fin n × Fin n × Fin n),
      IsBoxFree (H : Set (Fin n × Fin n × Fin n)) ∧ H.card = S.card := by
  obtain ⟨e⟩ : Nonempty (V ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hV)
  refine ⟨S.map (e.prodMap (e.prodMap e)), ?_, Finset.card_map _⟩
  have key : ∀ a b c : V,
      (e a, e b, e c) ∈ ((S.map (e.prodMap (e.prodMap e)) : Finset _) :
        Set (Fin n × Fin n × Fin n)) → (a, b, c) ∈ (S : Set (V × V × V)) := by
    intro a b c h
    exact Finset.mem_coe.2 ((Finset.mem_map' (e.prodMap (e.prodMap e))).1 (Finset.mem_coe.1 h))
  intro x₀ x₁ hx y₀ y₁ hy z₀ z₁ hz ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩
  obtain ⟨⟨a₀, b₀, c₀⟩, -, h0⟩ := Finset.mem_map.1 (Finset.mem_coe.1 h000)
  obtain ⟨⟨a₁, b₁, c₁⟩, -, h1⟩ := Finset.mem_map.1 (Finset.mem_coe.1 h111)
  simp only [Function.Embedding.coe_prodMap, Prod.map_apply, Prod.mk.injEq] at h0 h1
  obtain ⟨rfl, rfl, rfl⟩ := h0
  obtain ⟨rfl, rfl, rfl⟩ := h1
  exact hS a₀ a₁ (fun h => hx (by rw [h])) b₀ b₁ (fun h => hy (by rw [h])) c₀ c₁
    (fun h => hz (by rw [h]))
    ⟨key _ _ _ h000, key _ _ _ h001, key _ _ _ h010, key _ _ _ h011,
      key _ _ _ h100, key _ _ _ h101, key _ _ _ h110, key _ _ _ h111⟩

/-! ### The hypergraph `H_q` -/

/-- The edge relation of the hypergraph `H_q` of Construction 3.1 (equation (3.1) of the paper):
the vertices `x = (W, ω)`, `y = (Y, η)` and `z = (Z, ζ)` of `K × k` form an edge if and only if
`Tr(τ(Y + Z) W) + ω = E(Y, Z) + η + ζ`, where `E(Y, Z) = Tr(Y^{2q} τ(Y + Z))`. -/
def Edge {k K : Type*} [Field k] [Field K] (C : CubicFrobenius K) (T : K →+ k)
    (x y z : K × k) : Prop :=
  T (C.τ (y.1 + z.1) * x.1) + x.2 = T (C.φ y.1 ^ 2 * C.τ (y.1 + z.1)) + y.2 + z.2

/-- **Theorem 1.1**, box-freeness: the hypergraph `H_q` contains no box. Here `ι : k → K` is the
inclusion of `k` and `T : K → k` is the trace, so that `ι (T x) = x + x ^ q + x ^ q²`. -/
theorem isBoxFree_edge {k K : Type*} [Field k] [Field K] [CharP k 2] [CharP K 2]
    (C : CubicFrobenius K) (ι : k →+* K) (T : K →+ k) (hT : ∀ x, ι (T x) = C.tr x) :
    IsBoxFree {p : (K × k) × (K × k) × (K × k) | Edge C T p.1 p.2.1 p.2.2} := by
  rintro ⟨W₀, ω₀⟩ ⟨W₁, ω₁⟩ hx ⟨Y₀, η₀⟩ ⟨Y₁, η₁⟩ hy ⟨Z₀, ζ₀⟩ ⟨Z₁, ζ₁⟩ hz
    ⟨e000, e001, e010, e011, e100, e101, e110, e111⟩
  simp only [Set.mem_ofPred_eq, Edge] at e000 e001 e010 e011 e100 e101 e110 e111
  have hk2 : (2 : k) = 0 := CharTwo.two_eq_zero
  -- Equation (3.1) determines each of `ω`, `η`, `ζ` from the remaining coordinates.
  have hW : W₀ ≠ W₁ := by
    rintro rfl
    apply hx
    have : ω₀ = ω₁ := by linear_combination e000 - e100
    rw [this]
  have hY : Y₀ ≠ Y₁ := by
    rintro rfl
    apply hy
    have : η₀ = η₁ := by linear_combination e010 - e000
    rw [this]
  have hZ : Z₀ ≠ Z₁ := by
    rintro rfl
    apply hz
    have : ζ₀ = ζ₁ := by linear_combination e001 - e000
    rw [this]
  -- The four points `A_{ij} = τ(Y_i + Z_j)` lie in the plane `Tr(A (W₀ - W₁)) = ω₁ - ω₀`.
  have hD : W₀ - W₁ ≠ 0 := sub_ne_zero.2 hW
  have hρ : ∀ (A : K) (r : k), T (A * W₀) + ω₀ = r → T (A * W₁) + ω₁ = r →
      C.tr (A * (W₀ - W₁)) = ι (ω₁ - ω₀) := by
    intro A r h0 h1
    rw [← hT, mul_sub, map_sub]
    exact congrArg ι (by linear_combination h0 - h1)
  obtain ⟨hsum, hne⟩ := C.coplanar hY hZ hD (hρ _ _ e000 e100) (hρ _ _ e001 e101)
    (hρ _ _ e010 e110) (hρ _ _ e011 e111)
  -- Adding the four edge equations of `x₀` contradicts Lemma 3.2.
  apply hne
  rw [← hT]
  have hT0 : T (C.τ (Y₀ + Z₀) * W₀) + T (C.τ (Y₀ + Z₁) * W₀) + T (C.τ (Y₁ + Z₀) * W₀) +
      T (C.τ (Y₁ + Z₁) * W₀) = 0 := by
    rw [← map_add, ← map_add, ← map_add, ← add_mul, ← add_mul, ← add_mul, hsum, zero_mul,
      map_zero]
  have hE : T (C.φ Y₀ ^ 2 * C.τ (Y₀ + Z₀) + C.φ Y₀ ^ 2 * C.τ (Y₀ + Z₁) +
      C.φ Y₁ ^ 2 * C.τ (Y₁ + Z₀) + C.φ Y₁ ^ 2 * C.τ (Y₁ + Z₁)) = 0 := by
    rw [map_add, map_add, map_add]
    linear_combination hT0 - e000 - e001 - e010 - e011 + (2 * ω₀ - η₀ - η₁ - ζ₀ - ζ₁) * hk2
  rw [hE, map_zero]

/-- **Theorem 1.1** for an abstract pair of finite fields `k ⊆ K` with `|k| = q` and
`|K| = q³`: every triple `(y, z, W)` determines a unique `ω` satisfying equation (3.1), so `H_q`
has `q⁴ · q⁴ · q³ = q¹¹` edges, and each part `K × k` has `q⁴` vertices. -/
theorem exists_boxFree_of_cubicFrobenius {k K : Type*} [Field k] [Field K] [Fintype k]
    [Fintype K] [CharP k 2] [CharP K 2] (C : CubicFrobenius K) (ι : k →+* K) (T : K →+ k)
    (hT : ∀ x, ι (T x) = C.tr x) {q : ℕ} (hk : Fintype.card k = q)
    (hK : Fintype.card K = q ^ 3) :
    ∃ H : Finset (Fin (q ^ 4) × Fin (q ^ 4) × Fin (q ^ 4)),
      IsBoxFree (H : Set (Fin (q ^ 4) × Fin (q ^ 4) × Fin (q ^ 4))) ∧ H.card = q ^ 11 := by
  -- The edges are parametrized by the triples `(W, y, z)`.
  let f : K × (K × k) × (K × k) → (K × k) × (K × k) × (K × k) := fun r =>
    ((r.1, T (C.φ r.2.1.1 ^ 2 * C.τ (r.2.1.1 + r.2.2.1)) + r.2.1.2 + r.2.2.2 -
      T (C.τ (r.2.1.1 + r.2.2.1) * r.1)), r.2.1, r.2.2)
  have hf : Function.Injective f := by
    rintro ⟨W, y, z⟩ ⟨W', y', z'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, rfl, rfl⟩ := h
    rfl
  have hS : IsBoxFree ((Finset.univ.map ⟨f, hf⟩ : Finset ((K × k) × (K × k) × (K × k))) :
      Set ((K × k) × (K × k) × (K × k))) := by
    refine IsBoxFree.mono ?_ (isBoxFree_edge C ι T hT)
    intro p hp
    obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hp)
    simp [Edge, f]
  have hV : Fintype.card (K × k) = q ^ 4 := by
    rw [Fintype.card_prod, hk, hK]
    ring
  obtain ⟨H, hH, hHc⟩ := exists_boxFree_fin hV.le _ hS
  refine ⟨H, hH, ?_⟩
  rw [hHc, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, hV, hK]
  ring

/-! ### The finite fields `𝔽_q ⊆ 𝔽_{q³}` -/

/-- The field `k = 𝔽_q` with `q = 2 ^ m` elements. -/
abbrev Fq (m : ℕ) : Type := GaloisField 2 m

/-- The field `K = 𝔽_{q³}`, realized as a cubic extension of `k = 𝔽_q`. -/
abbrev Fq3 (m : ℕ) : Type := FiniteField.Extension (GaloisField 2 m) 2 3

instance (m : ℕ) : CharP (Fq3 m) 2 := charP_of_injective_algebraMap' (Fq m) 2

theorem natCard_Fq {m : ℕ} (hm : m ≠ 0) : Nat.card (Fq m) = 2 ^ m := GaloisField.card 2 m hm

theorem natCard_Fq3 {m : ℕ} (hm : m ≠ 0) : Nat.card (Fq3 m) = (2 ^ m) ^ 3 := by
  rw [FiniteField.natCard_extension, natCard_Fq hm]

/-- The Frobenius `x ↦ x ^ q` and the power map `τ(s) = s ^ d`, `d = q² - q + 1`, of the paper,
on `K = 𝔽_{q³}`, `q = 2 ^ m`. -/
noncomputable def cubicFrobenius {m : ℕ} (hm : m ≠ 0) : CubicFrobenius (Fq3 m) where
  φ := iterateFrobenius (Fq3 m) 2 m
  τ s := s ^ ((2 ^ m) ^ 2 - 2 ^ m + 1)
  φ_cube x := by
    have := Fintype.ofFinite (Fq3 m)
    have hcard : Fintype.card (Fq3 m) = 2 ^ m * 2 ^ m * 2 ^ m := by
      rw [← Nat.card_eq_fintype_card, natCard_Fq3 hm]
      ring
    calc ((x ^ 2 ^ m) ^ 2 ^ m) ^ 2 ^ m = x ^ (2 ^ m * 2 ^ m * 2 ^ m) := by rw [pow_mul, pow_mul]
      _ = x := by rw [← hcard, FiniteField.pow_card]
  τ_zero := zero_pow (Nat.succ_ne_zero _)
  τ_mul_φ a := by
    change a ^ ((2 ^ m) ^ 2 - 2 ^ m + 1) * a ^ 2 ^ m = a * (a ^ 2 ^ m) ^ 2 ^ m
    rw [← pow_add, ← pow_mul a, ← pow_succ']
    congr 1
    have h : 2 ^ m ≤ (2 ^ m) ^ 2 := Nat.le_self_pow two_ne_zero _
    have h' : 2 ^ m * 2 ^ m = (2 ^ m) ^ 2 := (sq _).symm
    omega

/-- The field trace `Tr : K → k` is `x ↦ x + x ^ q + x ^ q²`. -/
theorem algebraMap_trace_Fq3 {m : ℕ} (hm : m ≠ 0) (x : Fq3 m) :
    algebraMap (Fq m) (Fq3 m) (Algebra.trace (Fq m) (Fq3 m) x) = (cubicFrobenius hm).tr x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.finrank_extension, natCard_Fq hm,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  change _ = x + x ^ 2 ^ m + (x ^ 2 ^ m) ^ 2 ^ m
  rw [pow_zero, pow_one, pow_one, sq, pow_mul]

/-- The elements of `k = 𝔽_q` are exactly the elements of `K = 𝔽_{q³}` fixed by the Frobenius
`x ↦ x ^ q`. This is how the condition `λ ∈ k` of the paper is expressed in
`ErdosBox3D.CubicFrobenius`. -/
theorem φ_eq_self_iff_mem_range {m : ℕ} (hm : m ≠ 0) (x : Fq3 m) :
    (cubicFrobenius hm).φ x = x ↔ x ∈ Set.range (algebraMap (Fq m) (Fq3 m)) := by
  change x ^ 2 ^ m = x ↔ _
  constructor
  · intro h
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    obtain ⟨i, -, rfl⟩ := FiniteField.Extension.exists_frob_pow_eq (Fq m) 2 3 σ
    rw [FiniteField.Extension.frob_iterate_apply, natCard_Fq hm]
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, h]
  · rintro ⟨a, rfl⟩
    have := Fintype.ofFinite (Fq m)
    have hcard : Fintype.card (Fq m) = 2 ^ m := by
      rw [← Nat.card_eq_fintype_card, natCard_Fq hm]
    rw [← map_pow, ← hcard, FiniteField.pow_card]

/-- Equation (3.1) of the paper, spelled out in `𝔽_{q³}`: the vertices `(W, ω)`, `(Y, η)` and
`(Z, ζ)` form an edge of `H_q` if and only if `Tr(τ(Y + Z) W) + ω = E(Y, Z) + η + ζ`, where
`τ(s) = s ^ (q² - q + 1)` and `E(Y, Z) = Tr(Y ^ (2 q) τ(Y + Z))`. -/
theorem edge_cubicFrobenius_iff {m : ℕ} (hm : m ≠ 0) (W Y Z : Fq3 m) (ω η ζ : Fq m) :
    Edge (cubicFrobenius hm) (Algebra.trace (Fq m) (Fq3 m)).toAddMonoidHom
        (W, ω) (Y, η) (Z, ζ) ↔
      Algebra.trace (Fq m) (Fq3 m) ((Y + Z) ^ ((2 ^ m) ^ 2 - 2 ^ m + 1) * W) + ω =
        Algebra.trace (Fq m) (Fq3 m)
          (Y ^ (2 * 2 ^ m) * (Y + Z) ^ ((2 ^ m) ^ 2 - 2 ^ m + 1)) + η + ζ := by
  rw [pow_mul' Y]
  rfl

/-- **Theorem 1.1** for `m ≥ 1`. -/
theorem exists_boxFree_two_pow {m : ℕ} (hm : m ≠ 0) :
    ∃ H : Finset (Fin ((2 ^ m) ^ 4) × Fin ((2 ^ m) ^ 4) × Fin ((2 ^ m) ^ 4)),
      IsBoxFree (H : Set (Fin ((2 ^ m) ^ 4) × Fin ((2 ^ m) ^ 4) × Fin ((2 ^ m) ^ 4))) ∧
        H.card = (2 ^ m) ^ 11 := by
  have := Fintype.ofFinite (Fq m)
  have := Fintype.ofFinite (Fq3 m)
  exact exists_boxFree_of_cubicFrobenius (cubicFrobenius hm) (algebraMap (Fq m) (Fq3 m))
    (Algebra.trace (Fq m) (Fq3 m)).toAddMonoidHom (algebraMap_trace_Fq3 hm)
    (by rw [← Nat.card_eq_fintype_card, natCard_Fq hm])
    (by rw [← Nat.card_eq_fintype_card, natCard_Fq3 hm])

/-- **Theorem 1.1** of the paper: for each `q = 2 ^ m` there is a box-free tripartite `3`-uniform
hypergraph with `q ^ 4` vertices in each part and `q ^ 11` edges. -/
theorem erdos_box_3d_construction_proved (m q : ℕ) (hq : q = 2 ^ m) :
    ∃ H : Finset (Fin (q ^ 4) × Fin (q ^ 4) × Fin (q ^ 4)),
      IsBoxFree (H : Set (Fin (q ^ 4) × Fin (q ^ 4) × Fin (q ^ 4))) ∧ H.card = q ^ 11 := by
  subst hq
  rcases eq_or_ne m 0 with rfl | hm
  · -- `q = 1`: a single edge on one vertex in each part.
    obtain ⟨H, hH, hc⟩ := exists_boxFree_fin (V := Unit) (n := (2 ^ 0) ^ 4) (by simp)
      Finset.univ (fun x₀ x₁ hx => absurd (Subsingleton.elim x₀ x₁) hx)
    exact ⟨H, hH, by simp [hc]⟩
  · exact exists_boxFree_two_pow hm

end ErdosBox3D
