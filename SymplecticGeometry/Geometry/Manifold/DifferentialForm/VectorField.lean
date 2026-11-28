/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField

/-!
# The invariant formula for the exterior derivative of a three-form

Tau Ceti's `TauCeti.mextDeriv_apply_vectorField` gives the exterior derivative of a form of
positive degree, evaluated on vector fields, as a sum over the fields and their pairwise brackets,
and `TauCeti.mextDeriv_apply_two` writes it out for a two-form on three fields. This file writes it
out for a three-form on four fields `V₀, V₁, V₂, V₃` differentiable at a point:

`dφ(V₀, …, V₃) = ∑ᵢ (-1)ⁱ Vᵢ(φ(…, V̂ᵢ, …)) + ∑_{i < j} (-1)^(i + j) φ([Vᵢ, Vⱼ], …, V̂ᵢ, …, V̂ⱼ, …)`.

The proof follows that of `TauCeti.mextDeriv_apply_two`: it specializes
`TauCeti.mextDeriv_apply_vectorField` and normalizes the tuples.

## Main results

* `TauCeti.mextDeriv_apply_three`: the invariant formula for a three-form on four vector fields.
-/

public section

open Bundle VectorField
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : M}

/-- For a three-form and four vector fields differentiable at a point, the invariant formula
`dφ(V₀, V₁, V₂, V₃) = V₀(φ(V₁, V₂, V₃)) - V₁(φ(V₀, V₂, V₃)) + V₂(φ(V₀, V₁, V₃)) -
V₃(φ(V₀, V₁, V₂)) - φ([V₀, V₁], V₂, V₃) + φ([V₀, V₂], V₁, V₃) - φ([V₀, V₃], V₁, V₂) -
φ([V₁, V₂], V₀, V₃) + φ([V₁, V₃], V₀, V₂) - φ([V₂, V₃], V₀, V₁)`. -/
theorem mextDeriv_apply_three {φ : RoughForm I M F 3}
    {V₀ V₁ V₂ V₃ : (y : M) → TangentSpace I y}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 3]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 3]→L[ℝ] F) y (φ y)) x)
    (h₀ : MDifferentiableAt I I.tangent (fun y ↦ (V₀ y : TangentBundle I M)) x)
    (h₁ : MDifferentiableAt I I.tangent (fun y ↦ (V₁ y : TangentBundle I M)) x)
    (h₂ : MDifferentiableAt I I.tangent (fun y ↦ (V₂ y : TangentBundle I M)) x)
    (h₃ : MDifferentiableAt I I.tangent (fun y ↦ (V₃ y : TangentBundle I M)) x) :
    mextDeriv φ x ![V₀ x, V₁ x, V₂ x, V₃ x] =
      mvfderiv I (fun y ↦ φ y ![V₁ y, V₂ y, V₃ y]) x (V₀ x) -
        mvfderiv I (fun y ↦ φ y ![V₀ y, V₂ y, V₃ y]) x (V₁ x) +
        mvfderiv I (fun y ↦ φ y ![V₀ y, V₁ y, V₃ y]) x (V₂ x) -
        mvfderiv I (fun y ↦ φ y ![V₀ y, V₁ y, V₂ y]) x (V₃ x) -
        φ x ![mlieBracket I V₀ V₁ x, V₂ x, V₃ x] + φ x ![mlieBracket I V₀ V₂ x, V₁ x, V₃ x] -
        φ x ![mlieBracket I V₀ V₃ x, V₁ x, V₂ x] - φ x ![mlieBracket I V₁ V₂ x, V₀ x, V₃ x] +
        φ x ![mlieBracket I V₁ V₃ x, V₀ x, V₂ x] - φ x ![mlieBracket I V₂ V₃ x, V₀ x, V₁ x] := by
  have h := mextDeriv_apply_vectorField (n := 2) (V := fun i y ↦ ![V₀ y, V₁ y, V₂ y, V₃ y] i) hφ
    (fun i ↦ by fin_cases i <;> assumption)
  have hI1 : Finset.Ici (1 : Fin 3) = {1, 2} := by decide
  have hI2 : Finset.Ici (2 : Fin 3) = {2} := by decide
  have hI0 : Finset.Ici (0 : Fin 3) = Finset.univ := by decide
  rw [h, Fin.sum_univ_four, Fin.sum_univ_three, hI0, hI1, hI2, Fin.sum_univ_three,
    Finset.sum_pair (by decide), Finset.sum_singleton]
  -- Normalize the tuples and the indices that the general formula leaves.
  have r0 (z : M) (a b c d : TangentSpace I z) :
      Fin.removeNth (0 : Fin 4) ![a, b, c, d] = ![b, c, d] := by funext i; fin_cases i <;> rfl
  have r1 (z : M) (a b c d : TangentSpace I z) :
      Fin.removeNth (1 : Fin 4) ![a, b, c, d] = ![a, c, d] := by funext i; fin_cases i <;> rfl
  have r2 (z : M) (a b c d : TangentSpace I z) :
      Fin.removeNth (2 : Fin 4) ![a, b, c, d] = ![a, b, d] := by funext i; fin_cases i <;> rfl
  have r3 (z : M) (a b c d : TangentSpace I z) :
      Fin.removeNth (3 : Fin 4) ![a, b, c, d] = ![a, b, c] := by funext i; fin_cases i <;> rfl
  have s0 (z : M) (a b c : TangentSpace I z) :
      Fin.removeNth (0 : Fin 3) ![a, b, c] = ![b, c] := by funext i; fin_cases i <;> rfl
  have s1 (z : M) (a b c : TangentSpace I z) :
      Fin.removeNth (1 : Fin 3) ![a, b, c] = ![a, c] := by funext i; fin_cases i <;> rfl
  have s2 (z : M) (a b c : TangentSpace I z) :
      Fin.removeNth (2 : Fin 3) ![a, b, c] = ![a, b] := by funext i; fin_cases i <;> rfl
  have c0 : Fin.castSucc (0 : Fin 3) = (0 : Fin 4) := rfl
  have c1 : Fin.castSucc (1 : Fin 3) = (1 : Fin 4) := rfl
  have c2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  have d0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
  have d1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
  have d2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  simp only [c0, c1, c2, d0, d1, d2, r0, r1, r2, r3, s0, s1, s2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceAdd, Int.reduceNeg,
    Int.reducePow, one_smul, neg_smul]
  abel

end TauCeti

end
