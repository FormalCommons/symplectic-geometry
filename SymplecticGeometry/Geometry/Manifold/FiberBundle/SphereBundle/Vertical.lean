/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.UnitVectors
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
import SymplecticGeometry.Geometry.Manifold.Distribution.VectorBundle
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.TangentBundle
import SymplecticGeometry.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Prod

/-!
# The vertical bundle of the unit vectors along a unit section

Let `V` be a smooth Riemannian bundle over a manifold `B` modelled on a finite-dimensional space
`EB`, and `s` a smooth section of its unit vectors `SymplecticGeometry.Bundle.UnitVectors F V`
whose value at `x` is the unit vector `σ x` of the fibre `V x`. The orthogonal complements
`(ℝ ∙ σ x)ᗮ` form a smooth subbundle, of rank `k` when `F` has dimension `k + 1`
(`Bundle.hasLocalContMDiffSubbundleFrames_orthogonal_span_singleton`), and at each `x` the
fibre `(ℝ ∙ σ x)ᗮ` is isomorphic to the vertical space of the projection of the unit vectors at
`s x`, by the inverse of `SymplecticGeometry.Bundle.UnitVectors.mfderivProjKerEquiv (s x)` after
`Bundle.orthogonalSpanEquivOfEq`.

The main result,
`SymplecticGeometry.Bundle.UnitVectors.contMDiff_mfderivProjKerEquiv_symm_orthogonalSpanEquivOfEq`,
says that these isomorphisms form a smooth map from the total space of the subbundle
`x ↦ (ℝ ∙ σ x)ᗮ` to that of the pull-back along `s` of the vertical bundle, for the bundle
structure on the vertical bundle given by any proof that it is a smooth distribution.

The proof follows that of `SymplecticGeometry.contMDiff_mfderivProdMkKerEquiv`
(`FiberBundle/Vertical.lean`): into the pulled-back vertical bundle it is enough to have a smooth
map into the tangent bundle (`TauCeti.IsContMDiffDistribution.contMDiff_pullback_totalSpace_mk`);
into the tangent bundle of the unit vectors, a smooth embedding in the total space, it is enough
that the composite with the tangent map of the inclusion is smooth
(`Manifold.IsSmoothEmbedding.contMDiff_iff_tangentMap_comp`); and that composite is the vertical
lift of `(σ x, w)`, smooth by `Bundle.contMDiff_mfderiv_totalSpaceMk`.

## Main results

* `UnitVectors.contMDiff_mfderivProjKerEquiv_symm_orthogonalSpanEquivOfEq`:
  along a smooth unit section `s`, the inverses of `mfderivProjKerEquiv (s x)` form a smooth map
  from the subbundle `x ↦ (ℝ ∙ σ x)ᗮ` to the pull-back of the vertical bundle.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercises 6.2.8 and 6.2.9 (the vertical bundle along a section of a sphere bundle, which this
  identification serves).
-/

public section

open Bundle Module TauCeti
open scoped Manifold ContDiff InnerProductSpace

universe u

namespace SymplecticGeometry.Bundle.UnitVectors

variable {B : Type u} {F : Type*} {V : B → Type u} [∀ b, NormedAddCommGroup (V b)]
  [TopologicalSpace (TotalSpace F V)]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ b, InnerProductSpace ℝ (V b)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB)] [IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ F V]

/-- **The vertical bundle along a unit section is the orthogonal complement.** Let `s` be a
smooth section of the unit vectors whose value at `x` is the unit vector `σ x` of `V x`. For any
proof `hW` that the orthogonal complements `(ℝ ∙ σ x)ᗮ` have smooth local frames with `k` members,
and any proof `hD` that the vertical spaces of the projection of the unit vectors form a smooth
distribution, the isomorphisms `(mfderivProjKerEquiv (s x)).symm`, after
`orthogonalSpanEquivOfEq`, form a smooth map from the total space of the subbundle
`x ↦ (ℝ ∙ σ x)ᗮ`, with the structure that `hW` gives, to that of the pull-back along `s` of the
vertical bundle, with the structure that `hD` gives. -/
theorem contMDiff_mfderivProjKerEquiv_symm_orthogonalSpanEquivOfEq {k : ℕ}
    {s : B → UnitVectors F V}
    (hs : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) ∞ s) {σ : ∀ x, V x}
    (hsσ : ∀ x, (s x).val = ⟨x, σ x⟩)
    (hW : HasLocalContMDiffSubbundleFrames 𝓘(ℝ, EB) ∞ F (Fin k) fun x ↦ (ℝ ∙ σ x)ᗮ)
    (hD : IsContMDiffDistribution 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) ∞
      (finrank ℝ (Fin (finrank ℝ (EB × F) - 1) → ℝ) - finrank ℝ EB)
      fun p : UnitVectors F V ↦
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) 𝓘(ℝ, EB) proj p).ker) :
    letI := subbundleTopology F (F' := Fin k → ℝ) fun x ↦ (ℝ ∙ σ x)ᗮ
    letI := hW.fiberBundle
    letI := hD.fiberBundle
    ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, Fin k → ℝ))
      (𝓘(ℝ, EB).prod
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ (EB × F) - 1) → ℝ) - finrank ℝ EB) → ℝ)) ∞
      (fun v : TotalSpace (Fin k → ℝ) (fun x ↦ (ℝ ∙ σ x)ᗮ) ↦
        TotalSpace.mk' (Fin (finrank ℝ (Fin (finrank ℝ (EB × F) - 1) → ℝ) - finrank ℝ EB) → ℝ)
          (E := ((⟨s, hs.continuous⟩ : C(B, UnitVectors F V)) : B → UnitVectors F V) *ᵖ
            fun p ↦ (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) 𝓘(ℝ, EB) proj p).ker)
          v.proj ((mfderivProjKerEquiv (s v.proj)).symm
            (orthogonalSpanEquivOfEq (hsσ v.proj) v.snd))) := by
  let := subbundleTopology F (F' := Fin k → ℝ) fun x ↦ (ℝ ∙ σ x)ᗮ
  let := hW.fiberBundle
  let := hD.fiberBundle
  -- Into the vertical bundle, it is enough to be a smooth map into the tangent bundle.
  refine hD.contMDiff_pullback_totalSpace_mk (ContinuousMap.mk _ hs.continuous)
    (_root_.Bundle.contMDiff_proj _) ?_
  -- The unit vectors are embedded in the total space of `V`.
  refine ((isSmoothEmbedding_val (EB := EB) (F := F) (V := V)).contMDiff_iff_tangentMap_comp
      (m := ∞) (by simp)).2 ?_
  -- There, the map is the vertical lift of `(σ x, w)`.
  have hσ : ContMDiff 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x (σ x) :=
    (contMDiff_val.comp hs).congr fun x ↦ (hsσ x).symm
  have hg : ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, Fin k → ℝ)) (𝓘(ℝ, EB).prod 𝓘(ℝ, F × F)) ∞
      (fun v : TotalSpace (Fin k → ℝ) (fun x ↦ (ℝ ∙ σ x)ᗮ) ↦
        TotalSpace.mk' (F × F) (E := V ×ᵇ V) v.proj ((σ v.proj, (v.snd : V v.proj)) :
          V v.proj × V v.proj)) :=
    fun v ↦ _root_.Bundle.contMDiffAt_totalSpace_prod_iff.2
      ⟨(hσ.comp (_root_.Bundle.contMDiff_proj _)) v, hW.contMDiff_totalSpace_inclusion v⟩
  refine (_root_.Bundle.contMDiff_mfderiv_totalSpaceMk.comp hg).congr fun v ↦ ?_
  refine TotalSpace.ext ?_ (heq_of_eq ?_)
  · exact hsσ v.proj
  · exact mfderiv_val_mfderivProjKerEquiv_symm_orthogonalSpanEquivOfEq_apply (hsσ v.proj) v.snd

end SymplecticGeometry.Bundle.UnitVectors

end
