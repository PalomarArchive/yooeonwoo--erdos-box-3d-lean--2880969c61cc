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

public import ErdosBox3D

@[expose] public section

/-!
# Proved Solution

Supplies complete Lean 4 proofs, with no placeholders, of the five theorems of `Challenge.lean`
(`ErdosBox3D.erdos_box_3d_construction`, `ErdosBox3D.erdos_box_3d_lower_bound`,
`ErdosBox3D.erdos_box_3d_upper_bound`, `ErdosBox3D.erdos_box_3d_theta` and
`ErdosBox3D.erdos_box_3d_asymmetric`), matching `Challenge.lean` verbatim and using only the three
standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`). The definitions
`ErdosBox3D.IsBoxFree`, `ErdosBox3D.IsAsymBoxFree`, `ErdosBox3D.z` and `ErdosBox3D.zAsym` are
those of `ErdosBox3D/Defs.lean`, which are identical to the ones in `Challenge.lean`.
-/

namespace ErdosBox3D

theorem erdos_box_3d_construction (m q : ℕ) (hq : q = 2 ^ m) :
    ∃ H : Finset (Fin (q ^ 4) × Fin (q ^ 4) × Fin (q ^ 4)),
      IsBoxFree (H : Set (Fin (q ^ 4) × Fin (q ^ 4) × Fin (q ^ 4))) ∧ H.card = q ^ 11 :=
  erdos_box_3d_construction_proved m q hq

theorem erdos_box_3d_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) / 16) ^ ((11 : ℝ) / 4) < (z n : ℝ) :=
  erdos_box_3d_lower_bound_proved n hn

theorem erdos_box_3d_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (z n : ℝ) ≤ C * (n : ℝ) ^ ((11 : ℝ) / 4) :=
  erdos_box_3d_upper_bound_proved

theorem erdos_box_3d_theta :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ ((11 : ℝ) / 4) ≤ (z n : ℝ) ∧
        (z n : ℝ) ≤ c₂ * (n : ℝ) ^ ((11 : ℝ) / 4) :=
  erdos_box_3d_theta_proved

theorem erdos_box_3d_asymmetric (t : ℕ) (ht : 2 ≤ t) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ ((11 : ℝ) / 4) ≤ (zAsym t n : ℝ) ∧
        (zAsym t n : ℝ) ≤ c₂ * (n : ℝ) ^ ((11 : ℝ) / 4) :=
  erdos_box_3d_asymmetric_proved t ht

end ErdosBox3D
