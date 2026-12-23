/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Endomorphism

/-!
# Conjugating an endomorphism field by the derivatives of a diffeomorphism

For a `C^n` diffeomorphism `h : M → N` and a field `B` of endomorphisms of the tangent spaces of
`N`, the field `x ↦ (dh_x)⁻¹ ∘ B_(h x) ∘ dh_x` on `M` is `C^m` at `x` whenever `B` is `C^m` at
`h x` and `m + 1 ≤ n` (`Diffeomorph.contMDiffAt_inverse_mfderiv_comp_comp`).

## Main results

* `Diffeomorph.contMDiffAt_inverse_mfderiv_comp_comp`: conjugation by the derivatives of a
  diffeomorphism preserves the smoothness of an endomorphism field of the tangent bundle.

## Implementation notes

This is the case of Tau Ceti's `Diffeomorph.contMDiffAt_of_mfderiv_apply_eq` without a parameter,
applied as Tau Ceti's `TauCeti.ContMDiffAlmostComplexStructure.pullback` applies it to the
endomorphism fields of almost complex structures.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013),
  Chapters 3 and 10, for tangent maps and vector bundles.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {m n : ℕ∞ω}

/-- Let `h : M → N` be a `C^n` diffeomorphism with `m + 1 ≤ n`, and let `B` be a field of
endomorphisms of the tangent spaces of `N` that is `C^m` at `h x`, as a section of the
endomorphism bundle. Then the field `y ↦ (dh_y)⁻¹ ∘ B_(h y) ∘ dh_y` on `M` is `C^m` at `x`. -/
theorem contMDiffAt_inverse_mfderiv_comp_comp (h : M ≃ₘ^n⟮I, J⟯ N) (hmn : m + 1 ≤ n)
    {B : ∀ y : N, TangentSpace J y →L[ℝ] TangentSpace J y} {x : M}
    (hB : ContMDiffAt J (J.prod 𝓘(ℝ, E' →L[ℝ] E')) m
      (fun y ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y) y (B y)) (h x)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
        ((mfderiv I J h y).inverse ∘L B (h y) ∘L mfderiv I J h y)) x := by
  have hn : n ≠ 0 := fun h0 ↦ by simp [h0] at hmn
  have hm : m ≤ n := le_trans le_self_add hmn
  have key := h.contMDiffAt_of_mfderiv_apply_eq hmn (P := M) (IP := I) (g := h)
    (A := fun _ y ↦ (mfderiv I J h y).inverse ∘L B (h y) ∘L mfderiv I J h y)
    (B := fun _ ↦ B) (p := x) (x := x)
    (.of_forall fun _ _ ↦ (h.isInvertible_mfderiv hn).self_apply_inverse _)
    ((h.contMDiff.of_le hm).contMDiffAt) (hB.comp (h x, h x) contMDiffAt_snd)
  exact key.comp (f := fun y : M ↦ (y, y)) x (contMDiffAt_id.prodMk contMDiffAt_id)

end Diffeomorph
