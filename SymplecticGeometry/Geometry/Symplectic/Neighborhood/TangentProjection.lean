/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal
public import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Orthogonal
import SymplecticGeometry.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Subbundle

/-!
# The projection onto the tangent images of a symplectic submanifold

Let `σ` be a nondegenerate two-form on a finite-dimensional manifold `X`, and `f : Z → X` a smooth
embedding whose tangent images `W_z = df_z(T_z Z)` are symplectic subspaces for `σ`. Then
`T_(f z) X = W_z ⊕ W_z^σ`, and this file studies the projection `P z` of `T_(f z) X` onto `W_z`
along the symplectic complement `W_z^σ`. In terms of Tau Ceti's symplectic representatives `r` of
the normal classes `ν`, it is `P z v = v - r (ν v)`.

The projection is smooth along `f`: as a section of the bundle of endomorphisms of `TX` along
`f`, and as a map from the total space of the pull-back `f *ᵖ TX` to itself. The first form is
the hypothesis of Tau Ceti's `Topology.IsEmbedding.exists_contMDiffSection_extension`, which
extends `P` to a smooth section of `End(TX)` over all of `X`.

## Main definitions

* `TauCeti.SmoothEmbedding.symplecticTangentProjection`: the projection `P z`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.HasSymplecticTangentImages.isTopCompl`: a symplectic
  tangent image and its symplectic complement are topological complements.
* `TauCeti.SmoothEmbedding.symplecticTangentProjection_apply_mem`,
  `TauCeti.SmoothEmbedding.symplecticTangentProjection_apply_of_mem`,
  `TauCeti.SmoothEmbedding.symplecticTangentProjection_apply_eq_zero_iff`,
  `TauCeti.SmoothEmbedding.isIdempotentElem_symplecticTangentProjection`: `P z` is the
  projection onto `W_z` along `W_z^σ`.
* `TauCeti.SmoothEmbedding.symplecticTangentProjection_apply`: `P z v = v - r (ν v)`.
* `TauCeti.SmoothEmbedding.contMDiff_totalSpace_symplecticTangentProjection`,
  `TauCeti.SmoothEmbedding.contMDiff_symplecticTangentProjection`: `P` is smooth.

## Implementation notes

The smoothness comes from
`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiff_totalSpace_projection_orthogonal`
(`SymplecticGeometry/Geometry/Manifold/VectorBundle/Orthogonal.lean`), applied to the frames of
the tangent images (Tau Ceti's
`Manifold.IsImmersion.hasLocalContMDiffSubbundleFrames_range_mfderiv`) and to the flat maps of
`σ` along `f`, as for
`TauCeti.SmoothEmbedding.contMDiff_projection_orthogonalTangentRange`
(`SymplecticGeometry/Geometry/Symplectic/Manifold/AlmostComplex/NormalSplitting.lean`), where the
form lives on `f *ᵖ TX` and the complements come from an almost complex structure. Tau Ceti's
`TauCeti.contMDiff_hom_bundle_iff` and `Bundle.Pullback.contMDiff_hom_section_iff` turn the map
of total spaces into a section of the endomorphism bundle along `f`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.4,
  where the splitting of the tangent bundle along a symplectic submanifold into its tangent and
  symplectic normal bundles is used.
-/

public section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm.IsNondegenerate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {f : N → M}

/-- In a finite-dimensional manifold, each symplectic tangent image and its symplectic complement
are topological complements: the projections along the splitting are continuous. -/
theorem HasSymplecticTangentImages.isTopCompl (h : hσ.HasSymplecticTangentImages J f) (x : N) :
    (LinearMap.range (mfderiv J I f x).toLinearMap).IsTopCompl
      ((hσ.symplecticFormAt (f x)).orthogonal (LinearMap.range (mfderiv J I f x).toLinearMap)) :=
  have : FiniteDimensional ℝ (TangentSpace I (f x)) := inferInstanceAs (FiniteDimensional ℝ E)
  ⟨h.isCompl x, LinearMap.continuous_of_finiteDimensional _⟩

end SmoothTwoForm.IsNondegenerate

namespace SmoothEmbedding

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]
  {E' H' Z : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Z] [ChartedSpace H' Z]
  {n : ℕ∞ω} {σ : SmoothTwoForm I X} {hσ : σ.IsNondegenerate}

/-! ### The projection at a point -/

/-- The projection of `T_(f z) X` onto the tangent image `df_z(T_z Z)` of an embedding with
symplectic tangent images, along the symplectic complement of the tangent image. -/
noncomputable def symplecticTangentProjection (f : SmoothEmbedding I' I n Z X)
    (h : hσ.HasSymplecticTangentImages I' f) (z : Z) :
    TangentSpace I (f z) →L[ℝ] TangentSpace I (f z) :=
  (LinearMap.range (mfderiv I' I f z).toLinearMap).projectionL _ (h.isTopCompl z)

variable (f : SmoothEmbedding I' I n Z X) (h : hσ.HasSymplecticTangentImages I' f)

theorem symplecticTangentProjection_def (z : Z) :
    f.symplecticTangentProjection h z =
      (LinearMap.range (mfderiv I' I f z).toLinearMap).projectionL _ (h.isTopCompl z) :=
  (rfl)

/-- The projection lands in the tangent image. -/
theorem symplecticTangentProjection_apply_mem (z : Z) (hn : n ≠ 0) (v : TangentSpace I (f z)) :
    f.symplecticTangentProjection h z v ∈ f.isImmersion.tangentRange z hn := by
  rw [Manifold.IsImmersion.tangentRange_def, symplecticTangentProjection_def]
  exact Submodule.projectionL_apply_mem _ v

/-- The projection is the identity on the tangent image. -/
theorem symplecticTangentProjection_apply_of_mem (z : Z) (hn : n ≠ 0) {v : TangentSpace I (f z)}
    (hv : v ∈ f.isImmersion.tangentRange z hn) : f.symplecticTangentProjection h z v = v := by
  rw [Manifold.IsImmersion.tangentRange_def] at hv
  rw [symplecticTangentProjection_def]
  exact Submodule.projectionL_apply_left _ ⟨v, hv⟩

/-- The projection fixes the differential of every tangent vector of `Z`. -/
@[simp]
theorem symplecticTangentProjection_mfderiv (z : Z) (u : TangentSpace I' z) :
    f.symplecticTangentProjection h z (mfderiv I' I f z u) = mfderiv I' I f z u := by
  rw [symplecticTangentProjection_def]
  exact Submodule.projectionL_apply_left _ ⟨_, LinearMap.mem_range_self _ u⟩

/-- The projection vanishes exactly on the symplectic complement of the tangent image. -/
theorem symplecticTangentProjection_apply_eq_zero_iff (z : Z) (hn : n ≠ 0)
    {v : TangentSpace I (f z)} :
    f.symplecticTangentProjection h z v = 0 ↔
      v ∈ (hσ.symplecticFormAt (f z)).orthogonal (f.isImmersion.tangentRange z hn) := by
  rw [Manifold.IsImmersion.tangentRange_def, symplecticTangentProjection_def]
  exact Submodule.projectionL_apply_eq_zero_iff _

/-- The projection vanishes on the symplectic complement of the tangent image. -/
theorem symplecticTangentProjection_apply_of_mem_orthogonal (z : Z) (hn : n ≠ 0)
    {v : TangentSpace I (f z)}
    (hv : v ∈ (hσ.symplecticFormAt (f z)).orthogonal (f.isImmersion.tangentRange z hn)) :
    f.symplecticTangentProjection h z v = 0 :=
  (f.symplecticTangentProjection_apply_eq_zero_iff h z hn).2 hv

/-- The range of the projection is the tangent image. -/
theorem range_symplecticTangentProjection (z : Z) (hn : n ≠ 0) :
    (f.symplecticTangentProjection h z).range = f.isImmersion.tangentRange z hn := by
  rw [Manifold.IsImmersion.tangentRange_def, symplecticTangentProjection_def]
  exact Submodule.range_projectionL _

/-- The kernel of the projection is the symplectic complement of the tangent image. -/
theorem ker_symplecticTangentProjection (z : Z) (hn : n ≠ 0) :
    (f.symplecticTangentProjection h z).ker =
      (hσ.symplecticFormAt (f z)).orthogonal (f.isImmersion.tangentRange z hn) := by
  rw [Manifold.IsImmersion.tangentRange_def, symplecticTangentProjection_def]
  exact Submodule.ker_projectionL _

/-- The projection is idempotent. -/
@[simp]
theorem isIdempotentElem_symplecticTangentProjection (z : Z) :
    IsIdempotentElem (f.symplecticTangentProjection h z) :=
  Submodule.isIdempotentElem_projectionL _

/-- Projecting twice is projecting once. -/
@[simp]
theorem symplecticTangentProjection_symplecticTangentProjection (z : Z)
    (v : TangentSpace I (f z)) :
    f.symplecticTangentProjection h z (f.symplecticTangentProjection h z v) =
      f.symplecticTangentProjection h z v := by
  rw [symplecticTangentProjection_def]
  exact Submodule.projectionL_apply_left _ _

/-- The projection of `v` is `v` minus the symplectic representative of the normal class
of `v`. -/
theorem symplecticTangentProjection_apply (z : Z) (hn : n ≠ 0) (v : TangentSpace I (f z)) :
    f.symplecticTangentProjection h z v =
      v - f.symplecticNormalRepresentative h z hn (f.isImmersion.normalClass z hn v) := by
  -- `v - P v` lies in the symplectic complement and has the normal class of `v`.
  refine eq_sub_of_add_eq (add_eq_of_eq_sub' ((symplecticNormalRepresentative_eq_iff f h z hn
    _ _).2 ⟨?_, ?_⟩))
  · rw [← symplecticTangentProjection_apply_eq_zero_iff f h z hn, map_sub,
      f.symplecticTangentProjection_apply_of_mem h z hn
        (f.symplecticTangentProjection_apply_mem h z hn v), sub_self]
  · rw [Manifold.IsImmersion.normalClass_eq_iff, sub_sub_cancel_left, neg_mem_iff]
    exact f.symplecticTangentProjection_apply_mem h z hn v

/-! ### Smoothness -/

variable [FiniteDimensional ℝ E'] [IsManifold I' ∞ Z]
  (f : SmoothEmbedding I' I ∞ Z X) (h : hσ.HasSymplecticTangentImages I' f)

/-- The projection onto the tangent images along their symplectic complements is a smooth map
from the total space of the pull-back `f *ᵖ TX` to itself. -/
theorem contMDiff_totalSpace_symplecticTangentProjection :
    ContMDiff (I'.prod 𝓘(ℝ, E)) (I'.prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace E ((f : Z → X) *ᵖ (TangentSpace I)) ↦
        TotalSpace.mk' E (E := (f : Z → X) *ᵖ (TangentSpace I)) p.proj
          (f.symplecticTangentProjection h p.proj p.snd)) := by
  have hc (z : Z) : IsCompl (LinearMap.range (mfderiv I' I f z).toLinearMap)
      (LinearMap.BilinForm.orthogonal (σ.flat (f z)).toLinearMap₁₂
        (LinearMap.range (mfderiv I' I f z).toLinearMap)) :=
    (hσ.orthogonal_flat (f z) _).symm ▸ h.isCompl z
  refine ((f.isImmersion.hasLocalContMDiffSubbundleFrames_range_mfderiv (by simp)
    (by simp)).contMDiff_totalSpace_projection_orthogonal
      (SmoothTwoForm.contMDiff_flat_pullback σ f f.contMDiff) hc).congr fun p ↦ ?_
  refine congrArg (TotalSpace.mk p.proj) ?_
  rw [symplecticTangentProjection_def, Submodule.coe_projectionL]
  congr 2
  exact (hσ.orthogonal_flat (f p.proj) _).symm

/-- **The projection onto the tangent images is smooth along `f`.** The projections of
`T_(f z) X` onto the tangent images of `f` along their symplectic complements form a smooth
section along `f` of the bundle of endomorphisms of `TX`. -/
theorem contMDiff_symplecticTangentProjection :
    ContMDiff I' (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun z ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f z)
        (f.symplecticTangentProjection h z) :=
  (Bundle.Pullback.contMDiff_hom_section_iff f f.contMDiff
      (V := TangentSpace I) (W := TangentSpace I) (f.symplecticTangentProjection h)).1
    ((contMDiff_hom_bundle_iff (E₁ := (f : Z → X) *ᵖ (TangentSpace I))
      (E₂ := (f : Z → X) *ᵖ (TangentSpace I)) _).2
        (f.contMDiff_totalSpace_symplecticTangentProjection h))

end SmoothEmbedding

end TauCeti

end
