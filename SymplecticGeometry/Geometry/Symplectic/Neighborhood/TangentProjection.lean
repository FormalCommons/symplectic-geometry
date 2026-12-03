/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Subbundle
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The projection onto the tangent images of a symplectic submanifold

Let `σ` be a nondegenerate two-form on a finite-dimensional manifold `X`, and `f : Z → X` a smooth
embedding whose tangent images `W_z = df_z(T_z Z)` are symplectic subspaces for `σ`. Then
`T_(f z) X = W_z ⊕ W_z^σ`, the second summand being Tau Ceti's symplectic normal space
`TauCeti.SmoothEmbedding.symplecticNormalSpace`, and this file studies the projection `P z` of
`T_(f z) X` onto `W_z` along `W_z^σ`. It is the complement of Tau Ceti's symplectic projection
`π z = TauCeti.SmoothEmbedding.symplecticNormalProjection` onto `W_z^σ`: `P z v = v - π z v`, and
`π z v` is the symplectic representative of the normal class of `v`.

The projection is smooth along `f`: as a section of the bundle of endomorphisms of `TX` along
`f`, and as a map from the total space of the pull-back `f *ᵖ TX` to itself. The first form is
the hypothesis of Tau Ceti's `Topology.IsEmbedding.exists_contMDiffSection_extension`, which
extends `P` to a smooth section of `End(TX)` over all of `X`.

## Main definitions

* `TauCeti.SmoothEmbedding.symplecticTangentProjection`: the projection `P z`.

## Main results

* `TauCeti.SmoothEmbedding.symplecticTangentProjection_apply_mem`,
  `TauCeti.SmoothEmbedding.symplecticTangentProjection_apply_of_mem`,
  `TauCeti.SmoothEmbedding.symplecticTangentProjection_apply_eq_zero_iff`,
  `TauCeti.SmoothEmbedding.isIdempotentElem_symplecticTangentProjection`: `P z` is the
  projection onto `W_z` along `W_z^σ`.
* `TauCeti.SmoothEmbedding.symplecticTangentProjection_apply`: `P z v = v - π z v`.
* `TauCeti.SmoothEmbedding.contMDiff_totalSpace_symplecticTangentProjection`,
  `TauCeti.SmoothEmbedding.contMDiff_symplecticTangentProjection`: `P` is smooth.

## Implementation notes

The smoothness is that of Tau Ceti's symplectic projection
(`TauCeti.SmoothEmbedding.contMDiff_coe_symplecticNormalProjection`), subtracted from the identity
of `f *ᵖ TX` by `ContMDiff.sub_sectionAlong`. Tau Ceti's `TauCeti.contMDiff_hom_bundle_iff` and
`Bundle.Pullback.contMDiff_hom_section_iff` turn the map of total spaces into a section of the
endomorphism bundle along `f`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §3.4,
  where the splitting of the tangent bundle along a symplectic submanifold into its tangent and
  symplectic normal bundles is used.
-/

public section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]
  {E' H' Z : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Z] [ChartedSpace H' Z]
  {n : ℕ∞ω} {σ : SmoothTwoForm I X} {hσ : σ.IsNondegenerate}

/-! ### The projection at a point -/

/-- The projection of `T_(f z) X` onto the tangent image `df_z(T_z Z)` of an embedding with
symplectic tangent images, along the symplectic normal space, the symplectic complement of the
tangent image. -/
noncomputable def symplecticTangentProjection (f : SmoothEmbedding I' I n Z X)
    (h : hσ.HasSymplecticTangentImages I' f) (z : Z) (hn : n ≠ 0) :
    TangentSpace I (f z) →L[ℝ] TangentSpace I (f z) :=
  (f.isImmersion.tangentRange z hn).projectionL _
    (f.isTopCompl_tangentRange_symplecticNormalSpace h z hn)

variable (f : SmoothEmbedding I' I n Z X) (h : hσ.HasSymplecticTangentImages I' f)

theorem symplecticTangentProjection_def (z : Z) (hn : n ≠ 0) :
    f.symplecticTangentProjection h z hn =
      (f.isImmersion.tangentRange z hn).projectionL _
        (f.isTopCompl_tangentRange_symplecticNormalSpace h z hn) :=
  (rfl)

/-- The projection lands in the tangent image. -/
theorem symplecticTangentProjection_apply_mem (z : Z) (hn : n ≠ 0) (v : TangentSpace I (f z)) :
    f.symplecticTangentProjection h z hn v ∈ f.isImmersion.tangentRange z hn := by
  rw [symplecticTangentProjection_def]
  exact Submodule.projectionL_apply_mem _ v

/-- The projection is the identity on the tangent image. -/
theorem symplecticTangentProjection_apply_of_mem (z : Z) (hn : n ≠ 0) {v : TangentSpace I (f z)}
    (hv : v ∈ f.isImmersion.tangentRange z hn) : f.symplecticTangentProjection h z hn v = v := by
  rw [symplecticTangentProjection_def]
  exact Submodule.projectionL_apply_left _ ⟨v, hv⟩

/-- The projection fixes the differential of every tangent vector of `Z`. -/
@[simp]
theorem symplecticTangentProjection_mfderiv (z : Z) (hn : n ≠ 0) (u : TangentSpace I' z) :
    f.symplecticTangentProjection h z hn (mfderiv I' I f z u) = mfderiv I' I f z u :=
  f.symplecticTangentProjection_apply_of_mem h z hn ⟨u, rfl⟩

/-- The projection vanishes exactly on the symplectic normal space. -/
theorem symplecticTangentProjection_apply_eq_zero_iff (z : Z) (hn : n ≠ 0)
    {v : TangentSpace I (f z)} :
    f.symplecticTangentProjection h z hn v = 0 ↔ v ∈ f.symplecticNormalSpace hσ z hn := by
  rw [symplecticTangentProjection_def]
  exact Submodule.projectionL_apply_eq_zero_iff _

/-- The projection vanishes on the symplectic normal space. -/
theorem symplecticTangentProjection_apply_of_mem_symplecticNormalSpace (z : Z) (hn : n ≠ 0)
    {v : TangentSpace I (f z)} (hv : v ∈ f.symplecticNormalSpace hσ z hn) :
    f.symplecticTangentProjection h z hn v = 0 :=
  (f.symplecticTangentProjection_apply_eq_zero_iff h z hn).2 hv

/-- The range of the projection is the tangent image. -/
theorem range_symplecticTangentProjection (z : Z) (hn : n ≠ 0) :
    (f.symplecticTangentProjection h z hn).range = f.isImmersion.tangentRange z hn := by
  rw [symplecticTangentProjection_def]
  exact Submodule.range_projectionL _

/-- The kernel of the projection is the symplectic normal space. -/
theorem ker_symplecticTangentProjection (z : Z) (hn : n ≠ 0) :
    (f.symplecticTangentProjection h z hn).ker = f.symplecticNormalSpace hσ z hn := by
  rw [symplecticTangentProjection_def]
  exact Submodule.ker_projectionL _

/-- The projection is idempotent. -/
@[simp]
theorem isIdempotentElem_symplecticTangentProjection (z : Z) (hn : n ≠ 0) :
    IsIdempotentElem (f.symplecticTangentProjection h z hn) :=
  Submodule.isIdempotentElem_projectionL _

/-- Projecting twice is projecting once. -/
@[simp]
theorem symplecticTangentProjection_symplecticTangentProjection (z : Z) (hn : n ≠ 0)
    (v : TangentSpace I (f z)) :
    f.symplecticTangentProjection h z hn (f.symplecticTangentProjection h z hn v) =
      f.symplecticTangentProjection h z hn v :=
  f.symplecticTangentProjection_apply_of_mem h z hn
    (f.symplecticTangentProjection_apply_mem h z hn v)

/-- The projection of `v` onto the tangent image is `v` minus its symplectic projection onto the
symplectic normal space, which is the symplectic representative of the normal class of `v`
(`TauCeti.SmoothEmbedding.coe_symplecticNormalProjection_apply`). -/
theorem symplecticTangentProjection_apply (z : Z) (hn : n ≠ 0) (v : TangentSpace I (f z)) :
    f.symplecticTangentProjection h z hn v =
      v - (f.symplecticNormalProjection h z hn v : TangentSpace I (f z)) := by
  -- `v - P v` lies in the symplectic normal space and differs from `v` by a tangent vector.
  have hP := f.symplecticTangentProjection_apply_mem h z hn v
  have hw : v - f.symplecticTangentProjection h z hn v ∈ f.symplecticNormalSpace hσ z hn := by
    rw [← f.symplecticTangentProjection_apply_eq_zero_iff h z hn, map_sub,
      f.symplecticTangentProjection_apply_of_mem h z hn hP, sub_self]
  have hπ := f.symplecticNormalProjection_coe h z hn ⟨_, hw⟩
  rw [map_sub, (f.symplecticNormalProjection_eq_zero_iff h z hn _).2 hP, sub_zero] at hπ
  rw [hπ, sub_sub_cancel]

/-! ### Smoothness -/

variable [FiniteDimensional ℝ E'] [IsManifold I' ∞ Z]
  (f : SmoothEmbedding I' I ∞ Z X) (h : hσ.HasSymplecticTangentImages I' f) (hn : (∞ : ℕ∞ω) ≠ 0)

/-- The projection onto the tangent images along their symplectic complements is a smooth map
from the total space of the pull-back `f *ᵖ TX` to itself. -/
theorem contMDiff_totalSpace_symplecticTangentProjection :
    ContMDiff (I'.prod 𝓘(ℝ, E)) (I'.prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace E ((f : Z → X) *ᵖ (TangentSpace I)) ↦
        TotalSpace.mk' E (E := (f : Z → X) *ᵖ (TangentSpace I)) p.proj
          (f.symplecticTangentProjection h p.proj hn p.snd)) := by
  have hπ := f.contMDiff_coe_symplecticNormalProjection h hn (m := ∞) (by simp) (by simp)
  have hid : ContMDiff (I'.prod 𝓘(ℝ, E)) (I'.prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace E ((f : Z → X) *ᵖ (TangentSpace I)) ↦
        TotalSpace.mk' E (E := (f : Z → X) *ᵖ (TangentSpace I)) p.proj p.snd) :=
    contMDiff_id
  refine (hid.sub_sectionAlong hπ).congr fun p ↦ ?_
  exact congrArg (TotalSpace.mk p.proj) (f.symplecticTangentProjection_apply h p.proj hn p.snd)

/-- **The projection onto the tangent images is smooth along `f`.** The projections of
`T_(f z) X` onto the tangent images of `f` along their symplectic complements form a smooth
section along `f` of the bundle of endomorphisms of `TX`. -/
theorem contMDiff_symplecticTangentProjection :
    ContMDiff I' (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun z ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f z)
        (f.symplecticTangentProjection h z hn) :=
  (Bundle.Pullback.contMDiff_hom_section_iff f f.contMDiff
      (V := TangentSpace I) (W := TangentSpace I) (f.symplecticTangentProjection h · hn)).1
    ((contMDiff_hom_bundle_iff (E₁ := (f : Z → X) *ᵖ (TangentSpace I))
      (E₂ := (f : Z → X) *ᵖ (TangentSpace I)) _).2
        (f.contMDiff_totalSpace_symplecticTangentProjection h hn))

end TauCeti.SmoothEmbedding

end
