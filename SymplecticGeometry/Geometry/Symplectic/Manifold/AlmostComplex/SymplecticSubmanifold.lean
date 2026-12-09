/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
public import SymplecticGeometry.Geometry.Symplectic.Neighborhood.TangentProjection
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.ProjectionSplit
import SymplecticGeometry.Analysis.InnerProductSpace.Symplectic.PolarComplexStructure.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Compatible almost complex structures tangent to a symplectic submanifold

Let `σ` be a nondegenerate two-form on a σ-compact Hausdorff manifold `X`, and `f : Z → X` a
smooth embedding of a boundaryless manifold with closed range, whose tangent images
`W_z = df_z(T_z Z)` are symplectic. This file shows that some smooth almost complex structure
`J` compatible with `σ` preserves every `W_z`
(`TauCeti.SmoothTwoForm.IsNondegenerate.HasSymplecticTangentImages.exists_compatible_mapsTo`).
It is a converse of `TauCeti.SmoothTwoForm.Tames.isSymplecticSubmanifoldEmbedding`
(`AlmostComplex/Submanifold.lean`): a taming structure that preserves the tangent images makes
them symplectic.

The structure is a polar normalization of `σ`, for a metric adapted to `f`. Its linear core is
`TauCeti.SymplecticForm.mapsTo_polarComplexStructure`: the polar normalization of `ω` for an
inner product preserves a subspace whose orthogonal complement lies in its `ω`-complement.

On the manifold, `P z` is the projection of `T_(f z) X` onto `W_z` along its symplectic
complement (`TauCeti.SmoothEmbedding.symplecticTangentProjection`). It is a smooth section of the
endomorphisms of `TX` along `f`, and extends to a smooth section `P̃` over `X` (Tau Ceti's
`Topology.IsEmbedding.exists_contMDiffSection_extension`). For any smooth metric `g`, the metric
`g (P̃ ·, P̃ ·) + g ((1 - P̃) ·, (1 - P̃) ·)`
(`Bundle.ContMDiffRiemannianMetric.projectionSplit`) makes `W_z` orthogonal to its symplectic
complement at each `f z`, and its polar normalization of `σ` is the structure sought. No tubular
neighbourhood is needed, and the result holds in every dimension and codimension.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.HasSymplecticTangentImages.exists_compatible_mapsTo`:
  a compatible smooth almost complex structure that preserves the tangent images of a closed
  symplectic submanifold.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.5 and
  §4.1 (compatible almost complex structures as polar normalizations for a metric) and §3.4 (the
  splitting of the tangent bundle along a symplectic submanifold).
-/

public section

open Bundle
open scoped Manifold RealInnerProductSpace

namespace TauCeti

namespace SmoothTwoForm.IsNondegenerate.HasSymplecticTangentImages

open scoped ContDiff

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]
  {E' H' Z : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace Z]
  [ChartedSpace H' Z] [IsManifold I' ∞ Z]
  {σ : SmoothTwoForm I X} {hσ : σ.IsNondegenerate} {hn : (∞ : ℕ∞ω) ≠ 0}

/-- **Compatible structures tangent to a symplectic submanifold.** Let `σ` be a nondegenerate
two-form on a σ-compact Hausdorff manifold `X`, and `f : Z → X` a smooth embedding of a
boundaryless manifold with closed range whose tangent images are symplectic for `σ`. Then some
smooth almost complex structure `J` compatible with `σ` maps each tangent image
`df_z(T_z Z)` into itself. -/
theorem exists_compatible_mapsTo {f : SmoothEmbedding I' I ∞ Z X}
    (h : hσ.HasSymplecticTangentImages I' f) (hf : IsClosed (Set.range f)) :
    ∃ J : SmoothAlmostComplexStructure I X, σ.Compatible J ∧
      ∀ z, Set.MapsTo (J (f z)) (f.isImmersion.tangentRange z hn)
        (f.isImmersion.tangentRange z hn) := by
  -- Extend the projection onto the tangent images to a smooth endomorphism field on `X`.
  obtain ⟨P, hP, -⟩ := f.isEmbedding.exists_contMDiffSection_extension
    (K := Set.univ) (fun z _ ↦ f.isImmersion.isImmersionAt z) (by simpa using hf)
    isOpen_univ (Set.subset_univ _) _ (f.contMDiff_symplecticTangentProjection h hn)
  obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : X ↦ TangentSpace I x)
  let g := g₀.projectionSplit P P.contMDiff
  let : RiemannianBundle (fun x : X ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  refine ⟨hσ.polarComplexStructure, hσ.compatible_polarComplexStructure, fun z v hv ↦ ?_⟩
  have hPz : P (f z) = f.symplecticTangentProjection h z hn := hP z (Set.mem_univ z)
  have hidem : IsIdempotentElem (P (f z)) :=
    hPz ▸ f.isIdempotentElem_symplecticTangentProjection h z hn
  rw [SmoothTwoForm.IsNondegenerate.polarComplexStructure_apply]
  refine (hσ.symplecticFormAt (f z)).mapsTo_polarComplexStructure (fun w hw ↦ ?_) hv
  -- A vector `w` orthogonal to the tangent image for `g` is killed by `P (f z)`: `P w` lies in
  -- the tangent image, and is `g`-orthogonal to `w - P w`, so `g (P w, P w) = g (P w, w) = 0`.
  rw [← f.symplecticNormalSpace_def, ← f.ker_symplecticTangentProjection h z hn, ← hPz,
    LinearMap.mem_ker]
  have h₁ : ⟪P (f z) w, w⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (hPz ▸ f.symplecticTangentProjection_apply_mem h z hn w) hw
  have h₂ := g₀.projectionSplit_inner_apply_sub_apply_eq_zero P P.contMDiff hidem w w
  rw [← Bundle.ContMDiffRiemannianMetric.inner_eq g, inner_sub_right, h₁, zero_sub,
    neg_eq_zero] at h₂
  exact inner_self_eq_zero.1 h₂

end SmoothTwoForm.IsNondegenerate.HasSymplecticTangentImages

end TauCeti

end
