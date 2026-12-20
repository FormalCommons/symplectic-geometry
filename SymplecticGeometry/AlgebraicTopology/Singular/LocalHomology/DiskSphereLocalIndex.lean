/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.DiskSphereChart
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Euclidean
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import SymplecticGeometry.Analysis.InnerProductSpace.Calculus
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.LocalIndex
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Derivative
import Mathlib.Topology.TietzeExtension
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# The local index on the disc-boundary sphere at a regular zero

Let `S` be the unit sphere of `E = ℝᵐ⁺¹`, oriented by `TauCeti.diskBoundarySphereOrientation m`,
and let `g : W → ℝᵐ` be a continuous map on an open subset `W` of `S` with a zero at `w`,
which is the restriction of a map `G : E → ℝᵐ` differentiable at `w` with derivative `G'`.
If the linear map `v ↦ (⟪w, v⟫, G' v)` from `E` to `ℝ × ℝᵐ = ℝᵐ⁺¹` is invertible, with matrix
`M` in the standard bases, then the local index of `g` at `w`, for the standard orientation of
`ℝᵐ`, is `(-1) ^ (m + 1) * sign (det M)`
(`TauCeti.localIndex_diskBoundarySphereOrientation_eq_neg_one_pow_mul_sign_det`). In words: up to
the fixed sign `(-1) ^ (m + 1)`, the local index says whether the outward normal `w` followed by a
basis of the tangent space at `w` that `G'` sends to a positive basis is a positive basis of `E`.
The zero need not be assumed isolated: since `det M ≠ 0`, `G'` is injective on the tangent space
`wᗮ` (`SymplecticGeometry.det_finCases_inner_ne_zero_iff`), so `G` has no other zero on the
sphere near `w` (`HasFDerivAt.eventually_nhdsNE_sphere_ne_zero`).

For `m = 0` the sphere has two points, `M` is the `1 × 1` matrix `(w 0)`, and the formula is
`TauCeti.localIndex_diskBoundarySphereOrientation_zero`, which holds for every map. For
`m = n + 1` the sign is `(-1) ^ n`, and the proof goes as follows.

We first extend `g` near `w` to a continuous map on the whole sphere by Tietze's theorem,
as in Tau Ceti's `TauCeti.HomologicalOrientation.exists_eventuallyEq_and_localIndex_comap_eq`, so
that `TauCeti.HomologicalOrientation.localIndex_comap` computes the local index on `S`. In the
oriented stereographic chart `φ` at `w`, the local orientation of `S` at `w` is `(-1) ^ n` times
the standard one
(`TauCeti.localHomologyMap_orientedStereographic_sub_diskBoundarySphereOrientation`), so Tau Ceti's
`TauCeti.localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul` gives the local index as
`(-1) ^ n` times the sign of the determinant of `G' ∘ T`, where `T` is the derivative at `0` of
the inverse of `φ`, read in `E`. Finally `sign (det (G' ∘ T)) = sign (det M)`
(`SymplecticGeometry.sign_det_comp_fderiv_coe_comp_orientedStereographic_symm`, in the file of
the chart): if `P` is the matrix with columns `w, T e₀, …, T eₙ`, which has positive determinant,
then `M * P` has first row `(1, 0, …, 0)`, since `w` is a unit vector orthogonal to the image of
`T`, and the minor left after deleting its first row and column is the matrix of `G' ∘ T`.

## Main results

* `HasFDerivAt.eventually_nhdsNE_sphere_ne_zero`: a zero `w` on a sphere of a map whose
  derivative at `w` is injective on `wᗮ` has no other zero on the sphere near it.
* `TauCeti.localIndex_diskBoundarySphereOrientation_eq_neg_one_pow_mul_sign_det`: the local index
  of a map on an open subset of the sphere `S ⊆ ℝᵐ⁺¹` at a regular zero is
  `(-1) ^ (m + 1) * sign (det M)`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 (local degrees) and
  Section 3.3 (local orientations).
-/

public section

noncomputable section

open Filter Set Topology Metric SymplecticGeometry
open scoped InnerProductSpace

namespace TauCeti

variable {n : ℕ}

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- The case `m = n + 1` of
`TauCeti.localIndex_diskBoundarySphereOrientation_eq_neg_one_pow_mul_sign_det`, with the sign
`(-1) ^ n`, which equals `(-1) ^ (m + 1)` there. -/
private theorem localIndex_diskBoundarySphereOrientation_add_one
    (W : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1)) (w : W)
    {G : EuclideanSpace ℝ (Fin (n + 1 + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {G' : EuclideanSpace ℝ (Fin (n + 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hG : HasFDerivAt G G' (w : EuclideanSpace ℝ (Fin (n + 1 + 1))))
    (g : C(W, EuclideanSpace ℝ (Fin (n + 1)))) (hgG : ∀ x : W, g x = G x) (hgw : g w = 0)
    (hg : ∀ᶠ z in 𝓝[≠] w, g z ≠ 0)
    (hdet : (Matrix.of fun i j ↦
      Fin.cases ((w : EuclideanSpace ℝ (Fin (n + 1 + 1))) j)
        (fun k ↦ G' (EuclideanSpace.single j 1) k) i :
          Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℝ).det ≠ 0) :
    ((diskBoundarySphereOrientation (n + 1)).comap W.isOpenEmbedding').localIndex
        (HomologicalOrientation.euclideanSpace (n + 1)) g w =
      (-1) ^ n * (SignType.sign (Matrix.of fun i j ↦
        Fin.cases ((w : EuclideanSpace ℝ (Fin (n + 1 + 1))) j)
          (fun k ↦ G' (EuclideanSpace.single j 1) k) i :
            Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℝ).det : ℤ) := by
  set o := diskBoundarySphereOrientation (n + 1)
  set o' := HomologicalOrientation.euclideanSpace (n + 1)
  have hF : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  -- Step 1: extend `g` near `w` to a continuous map on the whole sphere, by Tietze's theorem.
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 W.isOpen w.val w.property
  have hB : closedBall w.val (ε / 2) ⊆ W :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεW
  obtain ⟨g₁, hg₁⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall
    ((g.comp ⟨fun x : closedBall w.val (ε / 2) ↦ ⟨x, hB x.property⟩, by fun_prop⟩ :
      C(closedBall w.val (ε / 2), EuclideanSpace ℝ (Fin (n + 1)))))
  have hg₁g : ∀ x ∈ ball w.val (ε / 2), g₁ x = G x := by
    intro x hx
    rw [← hgG ⟨x, hB (ball_subset_closedBall hx)⟩]
    exact congrArg (· ⟨x, ball_subset_closedBall hx⟩) hg₁
  -- `g₁` agrees with `g` near `w`, so the local index may be computed on the whole sphere.
  have hagree : ∀ᶠ z in 𝓝 w, g₁ z.val = g z :=
    ((continuous_subtypeVal.tendsto w).eventually
      (isOpen_ball.mem_nhds (mem_ball_self (half_pos hε)))).mono fun z hz ↦
        (hg₁g z.val hz).trans (hgG z).symm
  have hcomap : (o.comap W.isOpenEmbedding').localIndex o' g w = o.localIndex o' g₁ w.val := by
    have h := o.localIndex_comap o' hF W.isOpenEmbedding' IsOpenEmbedding.id (f := g) (g := g₁)
      (x := w) hagree
    rwa [HomologicalOrientation.comap_id] at h
  rw [hcomap]
  have hg₁ : ∀ᶠ z in 𝓝[≠] w.val, g₁ z ≠ 0 := by
    rw [← W.isOpenEmbedding'.map_nhdsNE_eq w, eventually_map]
    exact (hg.and (eventually_nhdsWithin_of_eventually_nhds hagree)).mono fun z hz ↦
      hz.2.symm ▸ hz.1
  obtain ⟨U₀, hU₀o, hwU₀, hU₀⟩ := eventually_nhdsNE_ne_iff_exists_isOpen.1 hg₁
  set φ := orientedStereographic (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
    w.val
  set U := U₀ ∩ ball w.val (ε / 2) ∩ φ.source
  have hUo : IsOpen U := (hU₀o.inter isOpen_ball).inter φ.open_source
  have hwU : w.val ∈ U :=
    ⟨⟨hwU₀, mem_ball_self (half_pos hε)⟩, mem_orientedStereographic_source _ w.val⟩
  have hUφ : U ⊆ φ.source := inter_subset_right
  have hU : ∀ z ∈ U, g₁ z = 0 → z = w.val := fun z hz ↦ hU₀ z hz.1.1
  have hgw₁ : g₁ w.val = 0 :=
    (hg₁g _ (mem_ball_self (half_pos hε))).trans ((hgG w).symm.trans hgw)
  -- Step 2: the chart. Its inverse, read in `ℝⁿ⁺²`, has derivative `T` at `φ w = 0`.
  set T := fderiv ℝ ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 →
    EuclideanSpace ℝ (Fin (n + 1 + 1))) ∘ φ.symm) 0
  have hT : HasFDerivAt ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1 + 1))) ∘ φ.symm) T 0 :=
    (hasFDerivAt_coe_comp_orientedStereographic_symm _ w.val).differentiableAt.hasFDerivAt
  have hA : HasFDerivAt (G ∘ Subtype.val ∘ φ.symm) (G' ∘L T) (φ w.val) := by
    have hw0 : (Subtype.val ∘ φ.symm) 0 = (w : EuclideanSpace ℝ (Fin (n + 1 + 1))) := by
      simp [φ, orientedStereographic_symm_zero]
    rw [orientedStereographic_apply_self]
    rw [← hw0] at hG
    exact hG.comp 0 hT
  -- Step 3: linear algebra, `sign (det M) = sign (det (G' ∘ T))`.
  have hsign := sign_det_comp_fderiv_coe_comp_orientedStereographic_symm w.val G'
  have hdetA : (G' ∘L T).det ≠ 0 := by
    rwa [← sign_ne_zero, hsign, sign_ne_zero]
  obtain ⟨ω', hω'⟩ : ∃ ω' : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)),
      (ω'.localOrientation hF).val = (-1 : ℤ) ^ n • ((EuclideanSpace.basisFun (Fin (n + 1))
        ℝ).toBasis.orientation.localOrientation hF).val := by
    rcases neg_one_pow_eq_or ℤ n with h | h
    · exact ⟨_, by rw [h, one_smul]⟩
    · exact ⟨-(EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation, by
        rw [h, neg_one_zsmul, Orientation.localOrientation_neg, LocalOrientation.coe_neg]⟩
  have key := localHomologyMap_localOrientationEquiv_symm_eq_sign_det_smul hF φ hUo hwU hUφ
    (o w.val) (ω := ω') ((localHomologyMap_orientedStereographic_sub_diskBoundarySphereOrientation
      w.val).trans hω'.symm) (g₁.restrict U)
    (fun z hz ↦ Subtype.ext (hU z z.property hz)) (by simpa using hgw₁)
    (H := G ∘ Subtype.val ∘ φ.symm)
    (fun x ↦ by simp [φ.left_inv (hUφ x.property), hg₁g x x.property.1.2]) hA hdetA
  rw [o.localIndex_eq_iff o' hF g₁ hgw₁ hUo hwU hU]
  refine key.trans ?_
  dsimp only [o']
  rw [hω', hsign, smul_smul, mul_comm, HomologicalOrientation.euclideanSpace_succ,
    Manifold.Orientation.euclideanSpace_eq_model,
    Manifold.Orientation.toHomologicalOrientation_model_apply,
    ← Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl]

/-- **A regular zero on a sphere is isolated.** Let `G` have derivative `G'` at a point `w` of the
sphere of radius `r` about `0` in a finite-dimensional real inner product space, with `G w = 0`,
and assume that `G'` kills no nonzero vector orthogonal to `w`. Then `G` has no zero on the
sphere near `w` other than `w`. -/
theorem _root_.HasFDerivAt.eventually_nhdsNE_sphere_ne_zero {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} {G' : E →L[ℝ] F} {r : ℝ} {w : sphere (0 : E) r} (hG : HasFDerivAt G G' w)
    (hw : G w = 0) (hG' : ∀ v, ⟪(w : E), v⟫_ℝ = 0 → G' v = 0 → v = 0) :
    ∀ᶠ z : sphere (0 : E) r in 𝓝[≠] w, G z ≠ 0 := by
  filter_upwards [(tendsto_subtype_val_nhdsNE w).eventually
    (hG.eventually_nhdsNE_norm_eq_imp_ne hG')] with z hz
  rw [← hw]
  exact hz (by simp [norm_eq_of_mem_sphere])

/-- **The local index on the disc-boundary sphere at a regular zero.** Let
`S` be the unit sphere of `E = ℝᵐ⁺¹`, oriented by `TauCeti.diskBoundarySphereOrientation m`, `W`
an open subset of `S`, and `g : W → ℝᵐ` a continuous map with `g w = 0`, which is the restriction
of a map `G : E → ℝᵐ` differentiable at `w` with derivative `G'`. Let `M` be the matrix of
`v ↦ (⟪w, v⟫, G' v)` in the standard bases, `ℝ × ℝᵐ` being read as `ℝᵐ⁺¹` by `Fin.cons`, and
assume `det M ≠ 0`. Then the local index of `g` at `w`, for the orientation of `W` restricted
from `S` and the standard orientation of `ℝᵐ`, is `(-1) ^ (m + 1) * sign (det M)`. For `m = 0`,
`M` is the `1 × 1` matrix `(w 0)`. The zero `w` of `g` need not be assumed isolated: it is,
since `det M ≠ 0`. -/
theorem localIndex_diskBoundarySphereOrientation_eq_neg_one_pow_mul_sign_det {m : ℕ}
    (W : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) (w : W)
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m)}
    {G' : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hG : HasFDerivAt G G' (w : EuclideanSpace ℝ (Fin (m + 1))))
    (g : C(W, EuclideanSpace ℝ (Fin m))) (hgG : ∀ x : W, g x = G x) (hgw : g w = 0)
    (hdet : (Matrix.of fun i j ↦
      Fin.cases ((w : EuclideanSpace ℝ (Fin (m + 1))) j)
        (fun k ↦ G' (EuclideanSpace.single j 1) k) i :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det ≠ 0) :
    ((diskBoundarySphereOrientation m).comap W.isOpenEmbedding').localIndex
        (HomologicalOrientation.euclideanSpace m) g w =
      (-1) ^ (m + 1) * (SignType.sign (Matrix.of fun i j ↦
        Fin.cases ((w : EuclideanSpace ℝ (Fin (m + 1))) j)
          (fun k ↦ G' (EuclideanSpace.single j 1) k) i :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det : ℤ) := by
  rcases m with _ | n
  · rw [localIndex_diskBoundarySphereOrientation_zero, Matrix.det_fin_one]
    simp
  -- The zero `w` is isolated: `G` has no other zero on the sphere near `w`.
  have hg : ∀ᶠ z in 𝓝[≠] w, g z ≠ 0 := by
    filter_upwards [(tendsto_subtype_val_nhdsNE w).eventually
      (hG.eventually_nhdsNE_sphere_ne_zero (w := w.val) (by rw [← hgG w, hgw])
        ((det_finCases_inner_ne_zero_iff _ G').1 hdet))] with z hz
    rwa [hgG z]
  rw [localIndex_diskBoundarySphereOrientation_add_one W w hG g hgG hgw hg hdet]
  ring

end TauCeti

end
