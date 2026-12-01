/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
public import SymplecticGeometry.Geometry.Symplectic.Neighborhood.TangentProjection
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.ProjectionSplit
import SymplecticGeometry.LinearAlgebra.Symplectic.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension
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
`TauCeti.SymplecticForm.polarComplexStructure_apply_mem_range`: if an idempotent `P` of an inner
product space has a range that is both orthogonal and `ω`-orthogonal to its kernel, then the
reflection `2 P - 1` preserves the inner product and `ω`, so it commutes with the polar
normalization of `ω` (Tau Ceti's
`TauCeti.SymplecticForm.isComplexLinearMap_polarComplexStructure_of_inner`), which therefore
preserves the range of `P`, the fixed space of the reflection.

On the manifold, `P z` is the projection of `T_(f z) X` onto `W_z` along its symplectic
complement (`TauCeti.SmoothEmbedding.symplecticTangentProjection`). It is a smooth section of the
endomorphisms of `TX` along `f`, and extends to a smooth section `P̃` over `X` (Tau Ceti's
`Topology.IsEmbedding.exists_contMDiffSection_extension`). For any smooth metric `g`, the metric
`g (P̃ ·, P̃ ·) + g ((1 - P̃) ·, (1 - P̃) ·)`
(`Bundle.ContMDiffRiemannianMetric.projectionSplit`) makes `W_z` orthogonal to its symplectic
complement at each `f z`, and its polar normalization of `σ` is the structure sought. No tubular
neighbourhood is needed, and the result holds in every dimension and codimension.

## Main results

* `TauCeti.SymplecticForm.polarComplexStructure_apply_mem_range`: the polar normalization
  preserves the range of an idempotent whose range and kernel are orthogonal for both the inner
  product and the symplectic form.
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

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Let `P` be an idempotent of a finite-dimensional inner product space whose range is
orthogonal to its kernel, both for the inner product and for a symplectic form `ω`. Then the
polar normalization of `ω` maps the range of `P` into itself. -/
theorem polarComplexStructure_apply_mem_range (ω : SymplecticForm V) {P : V →ₗ[ℝ] V}
    (hP : IsIdempotentElem P) (hinner : ∀ u v, ⟪P u, v - P v⟫ = 0)
    (hω : ∀ u v, ω (P u) (v - P v) = 0) {v : V} (hv : v ∈ LinearMap.range P) :
    ω.polarComplexStructure v ∈ LinearMap.range P := by
  have hPP (u : V) : P (P u) = P u := by rw [← mul_apply_eq_comp, hP.eq]
  -- The reflection `R = 2 P - 1` in the range of `P` along its kernel.
  let R : V →ₗ[ℝ] V := (2 : ℝ) • P - LinearMap.id
  have hRapply (u : V) : R u = (2 : ℝ) • P u - u := by simp [R]
  have hinner' (u v : V) : ⟪P u, v⟫ = ⟪P u, P v⟫ := by
    have := hinner u v
    rw [inner_sub_right, sub_eq_zero] at this
    exact this
  have hω' (u v : V) : ω (P u) v = ω (P u) (P v) := by
    have := hω u v
    rw [← toBilinForm_apply, map_sub, sub_eq_zero] at this
    exact this
  have hRinner (u w : V) : ⟪R u, R w⟫ = ⟪u, w⟫ := by
    simp only [hRapply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [hinner' u w, real_inner_comm (P w) u, hinner' w u, real_inner_comm (P u) (P w)]
    ring
  have hRω (u w : V) : ω (R u) (R w) = ω u w := by
    have h₁ := hω' u w
    have h₂ : ω u (P w) = ω (P u) (P w) := by
      rw [← ω.neg_eq (P w) u, hω' w u, ω.neg_eq]
    simp only [← toBilinForm_apply] at h₁ h₂ ⊢
    simp only [hRapply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      h₁, h₂]
    ring
  have hJ := (isComplexLinearMap_iff_apply _ _ R).1
    (ω.isComplexLinearMap_polarComplexStructure_of_inner hRinner hRω)
  obtain ⟨u, rfl⟩ := hv
  -- `R` fixes `P u`, hence also `J (P u)`, which therefore lies in the range of `P`.
  have hfix : R (ω.polarComplexStructure (P u)) = ω.polarComplexStructure (P u) := by
    rw [hJ, hRapply (P u), hPP, two_smul, add_sub_cancel_right]
  refine ⟨ω.polarComplexStructure (P u), ?_⟩
  rw [hRapply, sub_eq_iff_eq_add, ← two_smul ℝ] at hfix
  exact smul_right_injective V two_ne_zero hfix

end SymplecticForm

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
    isOpen_univ (Set.subset_univ _) _ (f.contMDiff_symplecticTangentProjection h)
  obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : X ↦ TangentSpace I x)
  let g := g₀.projectionSplit P P.contMDiff
  let : RiemannianBundle (fun x : X ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  refine ⟨hσ.polarComplexStructure, hσ.compatible_polarComplexStructure, fun z v hv ↦ ?_⟩
  have hPz : P (f z) = f.symplecticTangentProjection h z := hP z (Set.mem_univ z)
  have hidem : IsIdempotentElem (P (f z)) :=
    hPz ▸ f.isIdempotentElem_symplecticTangentProjection h z
  -- The tangent image is the range of `P (f z)`.
  have hrange (w : TangentSpace I (f z)) :
      w ∈ f.isImmersion.tangentRange z hn ↔ w ∈ LinearMap.range (P (f z)).toLinearMap := by
    refine ⟨fun hw ↦ ⟨w, ?_⟩, ?_⟩
    · simpa [hPz] using f.symplecticTangentProjection_apply_of_mem h z hn hw
    · rintro ⟨u, rfl⟩
      simpa [hPz] using f.symplecticTangentProjection_apply_mem h z hn u
  rw [SetLike.mem_coe] at hv
  rw [SmoothTwoForm.IsNondegenerate.polarComplexStructure_apply, SetLike.mem_coe, hrange]
  refine (hσ.symplecticFormAt (f z)).polarComplexStructure_apply_mem_range
    (P := (P (f z)).toLinearMap) (ContinuousLinearMap.IsIdempotentElem.toLinearMap hidem)
    (fun u w ↦ ?_) (fun u w ↦ ?_) ((hrange v).1 hv)
  · rw [ContinuousLinearMap.coe_coe, Bundle.ContMDiffRiemannianMetric.inner_eq g]
    exact g₀.projectionSplit_inner_apply_sub_apply_eq_zero P P.contMDiff hidem u w
  · -- `w - P w` lies in the symplectic complement of the tangent image, which contains `P u`.
    have hw : w - P (f z) w ∈ (hσ.symplecticFormAt (f z)).orthogonal
        (f.isImmersion.tangentRange z hn) := by
      rw [← f.symplecticTangentProjection_apply_eq_zero_iff h z hn, ← hPz, map_sub,
        ← mul_apply_eq_comp, hidem.eq, sub_self]
    rw [ContinuousLinearMap.coe_coe]
    exact SymplecticForm.mem_orthogonal_iff.1 hw _ ((hrange _).2 ⟨u, rfl⟩)

end SmoothTwoForm.IsNondegenerate.HasSymplecticTangentImages

end TauCeti

end
