/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Associated
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.MomentMap
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Sphere
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Basic
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.ZeroSection
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import SymplecticGeometry.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import SymplecticGeometry.Topology.VectorBundle.Basic
import SymplecticGeometry.Topology.VectorBundle.ZeroSection
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Smooth.FunSMul
import SymplecticGeometry.Geometry.Symplectic.Manifold.Opens
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Symplectic.Manifold.TwoForm

/-!
# The model form on the total space of a complex line bundle of weight `k`

Let `Q → B` be a smooth principal `Circle`-bundle with a connection form `A`, let `k` be an
integer and let `τ` be a two-form on `B`. The complex line bundle `L = PowerBundle Q k` of
weight `k` is the associated bundle `Q ×_{Circle} ℂ` for the action `g • z = g ^ k z`, whose area
form `σ` and moment map `μ z = π k ‖z‖² · ξ₁*` are those of
`Geometry/Symplectic/AsymptoticallyHolomorphic/Power/MomentMap.lean`. This file defines the
**model form** on the total space of `L`,

  `π^* τ + ω_A`,

where `π` is the bundle projection and `ω_A` the descent to `L` of Weinstein's form `σ + d ⟨μ, A⟩`
(`SymplecticGeometry.associatedForm`). Its pull-back to `Q × ℂ` is `π^* τ + σ + d ((k r² / 2) α)`,
where `r = ‖z‖` and `α` is the coordinate of `A` along `circleLieGenerator`.

## Main definitions

* `SymplecticGeometry.PowerBundle.modelForm k τ hA`: the model form `π^* τ + ω_A` on the total
  space of `L`.
* `SymplecticGeometry.PowerBundle.spherePrimitive k hα`: the one-form `λ₀ = (r² / 2 - c) A_S` on
  `S × ℝ`, for `c = (2 π k)⁻¹`, with `S`, `r` and `A_S` as below.
* `SymplecticGeometry.PowerBundle.discBundleOpens Q k`: the open set of the points `v` of the
  total space of `L` with `π k ‖v‖² < 1`, the disc bundle of area `1/k`.
* `SymplecticGeometry.PowerBundle.discBundleZeroSection IB Q k`: the zero section of `L`, as a
  smooth embedding of `B` into `discBundleOpens Q k`; `val_discBundleZeroSection_apply` says
  that it is `TauCeti.ManifoldTotalSpace.zeroSection`.
* `SymplecticGeometry.PowerBundle.discBundleZeroSectionNormalEquiv IB Q k b`: the isomorphism from
  the normal space at `b` of `discBundleZeroSection IB Q k` onto the fibre of `PowerBundle Q k`
  over `b`; `discBundleZeroSectionNormalEquiv_normalClass_mfderiv` computes it on the derivative
  of a map that is linear into one fibre near `0`, and `discBundleZeroSectionNormalEquiv_symm_mk`
  gives its inverse on a class `[p, z]`.
* `SymplecticGeometry.PowerBundle.discBundlePolar Q k`: the polar map from `S × ℝ` to the disc
  bundle, `(φ, r) ↦ r • φ 1` where `π k r² < 1` and the point `0` of the fibre of `φ` elsewhere,
  for the bundle `S` of unitary frames of `L`.
* `SymplecticGeometry.PowerBundle.discBundlePolarPartialDiffeomorph IB Q k`: the polar map, from
  the pairs `(φ, r)` with `0 < r` and `π k r² < 1`, as a partial diffeomorphism onto the points
  of the disc bundle whose vector is nonzero, with inverse `v ↦ (normalizedFrame v, ‖v‖)`.

## Main results

* `SymplecticGeometry.PowerBundle.isClosed_modelForm`: the model form is closed when `τ` is.
* `SymplecticGeometry.PowerBundle.mpullback_zeroSection_modelForm`: its pull-back along the zero
  section `TauCeti.ManifoldTotalSpace.zeroSection` is `τ`.
* `SymplecticGeometry.PowerBundle.mpullback_discBundleZeroSection_modelForm`: likewise, the
  restriction of the model form to the disc bundle pulls back to `τ` along
  `discBundleZeroSection IB Q k`.
* `SymplecticGeometry.PowerBundle.hasBasis_nhdsSet_range_discBundleZeroSection`: over a compact
  base, the parts of the disc bundle where `‖v‖ < r`, for `r > 0`, form a basis of the
  neighbourhoods of the zero section;
  `exists_pos_discBundlePolar_mem_of_mem_nhdsSet`: the polar map then sends a band `|r| < δ`
  into any given neighbourhood of the zero section.
* `SymplecticGeometry.PowerBundle.contMDiffOn_discBundlePolar`,
  `SymplecticGeometry.PowerBundle.contMDiffAt_discBundlePolar`: the polar map is smooth on
  `{π k r² < 1}`, hence differentiable there (`mdifferentiableAt_discBundlePolar`);
  `discBundlePolar_zero`: it sends `(φ, 0)` to the zero section, and
  `proj_discBundlePolar`: it lies over the base point of `φ`.
* `SymplecticGeometry.PowerBundle.norm_snd_discBundlePolar`: the vector of `discBundlePolar (φ, r)`
  has norm `|r|` where `π k r² < 1`; `exists_discBundlePolar_norm_eq`: every point `v` of the disc
  bundle is `discBundlePolar (φ, ‖v‖)` for a unitary frame `φ` of its fibre;
  `eq_discBundleZeroSection_of_norm_eq_zero`: a point of the disc bundle whose vector has norm `0`
  is the point of the zero section over its base.
* `SymplecticGeometry.PowerBundle.mpullback_fiber_modelForm`: its pull-back along each fibre
  inclusion `z ↦ [q, z]` is the area form of `ℂ`; along the zero section, the model form is thus
  the area form on the normal directions.
* `SymplecticGeometry.PowerBundle.mpullback_chartedMk_modelForm`: its pull-back to `Q × ℂ` along
  the quotient map is `π_Q^* τ` plus Weinstein's form.
* `SymplecticGeometry.PowerBundle.bilinFormAt_mpullback_chartedMk_modelForm_zero`: at a point
  `(q, 0)` this pull-back is `π_Q^* τ + σ`, with no cross term between the two factors.
* `SymplecticGeometry.PowerBundle.nondegenerate_bilinFormAt_modelForm_zeroSection`: the model form
  is nondegenerate at the point `0_b` of the zero section wherever `τ` is nondegenerate at `b`.
* `SymplecticGeometry.PowerBundle.mpullback_sphereScale_modelForm`: for `k ≠ 0` and a circle
  connection form `α`, its pull-back to `S × ℝ` along the polar coordinates `Bundle.sphereScale`
  is `p^* τ + d ((r² / 2) A_S)`, where `S` is the bundle of unitary frames of `L`, `p` its
  projection to `B`, `r` the coordinate of `ℝ` and `A_S` the connection form
  `PowerBundle.sphereConnectionForm` of `S`.
* `SymplecticGeometry.PowerBundle.mpullback_sphereScale_modelForm_eq_mextDerivₗ_spherePrimitive`:
  if moreover `k F_α = -(2 π k) τ` for the curvature `F_α` of `α`, so that
  `d A_S = -(2 π k) p^* τ` (`mextDerivₗ_mpullback_fst_sphereConnectionForm`), this pull-back is
  `d λ₀` on all of `S × ℝ`.
* `SymplecticGeometry.PowerBundle.mextDerivₗ_spherePrimitive`: under the same hypotheses,
  `d λ₀ = r dr ∧ A_S + (1 - π k r²) p^* τ`; `eval₂_mextDerivₗ_spherePrimitive` evaluates it on
  two tangent vectors.
* `SymplecticGeometry.PowerBundle.nondegenerate_bilinFormAt_mextDerivₗ_spherePrimitive`: `d λ₀` is
  nondegenerate at `(φ, r)` when `r ≠ 0`, `π k r² ≠ 1` and `τ` is nondegenerate at the base point
  of `φ`.
* `SymplecticGeometry.PowerBundle.nondegenerate_bilinFormAt_modelForm_of_snd_ne_zero`: under the
  same hypotheses, the model form is nondegenerate at each nonzero vector `v` with
  `π k ‖v‖² ≠ 1` over whose base point `τ` is nondegenerate, in particular where `π k ‖v‖² < 1`.
* `SymplecticGeometry.PowerBundle.isSymplectic_mpullback_subtypeVal_modelForm`: if moreover `τ` is
  symplectic, the model form restricts to a symplectic form on the disc bundle
  `PowerBundle.discBundleOpens Q k` of area `1/k`.
* `SymplecticGeometry.PowerBundle.hasSymplecticTangentImages_discBundleZeroSection`: under the
  same hypotheses, the zero section `discBundleZeroSection IB Q k` has symplectic tangent images
  for this restricted form.
* `SymplecticGeometry.PowerBundle.symplecticNormalForm_discBundleZeroSection_symm_mk`: read
  through `discBundleZeroSectionNormalEquiv`, the normal symplectic form of this zero section is
  the area form of the model fibre, `σ(z, z')` on `[p, z]` and `[p, z']`;
  `symplecticNormalForm_discBundleZeroSection_symm_pos`: it is positive on `ℓ` and `i • ℓ` for
  every nonzero `ℓ`.

## Implementation notes

The vanishing of the pull-back of `ω_A` along the zero section is checked on `Q`: the zero section
composed with the projection of `Q` is the composite of `q ↦ (q, 0)` with the quotient map
`Q × ℂ → L`, so the pull-back to `Q` is that of Weinstein's form along `q ↦ (q, 0)`, which
vanishes since `μ 0 = 0` (`SymplecticGeometry.mpullback_prodMk_weinsteinForm_eq_zero`).
The projection of `Q` is a surjective submersion, so pulling back along it is injective.

Nondegeneracy on the zero section is also checked on `Q × ℂ`, at a point `(q, 0)` over `0_b`.
There `d ⟨μ, A⟩` vanishes, since `μ` vanishes to second order at `0`
(`SymplecticGeometry.mextDerivₗ_momentPairing_apply_eq_zero`), so the pull-back is
`π_Q^* τ + σ`. The quotient map is a submersion, so by Tau Ceti's
`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_iff_ker_bilinFormAt_mpullback` it suffices that
the null space of `π_Q^* τ + σ` at `(q, 0)`, which is `ker dπ_Q × 0`, lies in the kernel of the
derivative of the quotient map. It does, since `x ↦ [x, 0]` is the zero section composed with
`π_Q`.

The polar form is also checked after a pull-back, along `(q, r) ↦ (unitFrame k q, r)` from
`Q × ℝ`, which is injective on forms for `k ≠ 0`
(`PowerBundle.mpullback_prodMap_unitFrame_id_injective`). Followed by `sphereScale`, this map is
the quotient map at `(q, r)` (`PowerBundle.homeomorph_sphereScale_unitFrame`), so the left side
becomes Weinstein's form restricted to `Q × ℝ`: the area form of `ℂ` vanishes on the real line,
and `⟨μ, A⟩` there is `(k r² / 2) α`, since `μ(r)` pairs with `circleLieGenerator` to `k r² / 2`.
On the right side, `A_S` pulls back to `k α`
(`PowerBundle.mpullback_unitFrame_sphereConnectionForm`) and the unit frame map lies over `B`.
For `k = 0` the unit frame map is not onto, and the theorem is not stated.

Both statements about `λ₀` follow from `λ₀ = (r² / 2) A_S - c A_S` and `c (2 π k) = 1`: the first
from the polar form above, the second from the Leibniz rule
`TauCeti.SmoothForm.mextDerivₗ_funSMulₗ` and `d (r² / 2) = r dr`.

Nondegeneracy is checked on the radical, with the fundamental vector field `X` of `S`, on which
`A_S` is `1` and `dp` vanishes. A vector `(u, s)` in the radical pairs with `(X, 0)` to `r s`, so
`s = 0`; with `(u', 0)` to `(1 - π k r²) τ(dp u, dp u')`, so `dp u = 0`, since `dp` is onto, and
`u = a X`; and with `(0, 1)` to `-r a`, so `a = 0`.

Off the zero section, nondegeneracy of the model form follows from that of `d λ₀`: at a nonzero
vector `v`, the polar coordinates `Bundle.sphereScalePartialDiffeomorph`, followed by the
diffeomorphism `TauCeti.ManifoldTotalSpace.homeomorphDiffeomorph`, are a local diffeomorphism at
`(φ, ‖v‖)`, so their derivative is invertible there, and Tau Ceti's
`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_mpullback_iff` moves nondegeneracy from the
pull-back `d λ₀` at `(φ, ‖v‖)` to the model form at `v`.

On the disc bundle of area `1/k` the two cases cover every point, and the model form is closed,
so it is symplectic there by `TauCeti.SmoothForm.IsClosed.isSymplectic_mpullback_subtypeVal`.

The zero section pulls the restricted form back to `τ`
(`mpullback_discBundleZeroSection_modelForm`),
which is nondegenerate, so it has symplectic tangent images by Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.isNondegenerate_mpullback_iff`, as in
`SymplecticGeometry.hasSymplecticTangentImages_of_mpullback_eq_smul_fubiniStudyForm`. The
model form is in general degenerate where `π k ‖v‖² = 1` for `k > 0`, so
`TauCeti.SmoothTwoForm.IsNondegenerate.hasSymplecticTangentImages_codRestrict_iff` does not
apply.

The normal symplectic form is computed on `Q × ℂ` at a point `(q, 0)`, as
`SymplecticGeometry.symplecticNormalForm_zeroSlice` does for a product. The class `[p, z]` comes
from the vertical vector `(0, z)`: the vertical part of the velocity of the fibre inclusion
`z' ↦ [p, z']` is `[p, z]`
(`TauCeti.Bundle.zeroSectionVerticalPart_mfderiv_totalSpaceMk_comp`). A tangent vector of the
zero section is the image of a horizontal vector `(u, 0)`, since the zero section composed with
the projection of `Q` is `x ↦ [x, 0]`. The pull-back of the model form at `(q, 0)` has no cross
term (`bilinFormAt_mpullback_chartedMk_modelForm_zero`), so the vertical vectors are
symplectically orthogonal to the zero section, and Tau Ceti's
`TauCeti.SmoothEmbedding.symplecticNormalForm_normalClass_normalClass` reduces the normal form
to the model form on two vertical vectors, which is the area form (`mpullback_fiber_modelForm`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.3
  (the form (6.3.3) and Theorem 6.3.3).
* [A. Weinstein, *A universal phase space for particles in Yang–Mills fields*][Weinstein1978].
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017].
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.Lie OrthonormalFrameBundle
open TauCeti.PrincipalBundle (IsConnectionForm)
open TauCeti.ManifoldTotalSpace (projContMDiffMap proj_surjective
  isSubmersion_projContMDiffMap mpullback_projContMDiffMap_injective)
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact' LieGroup.minSmoothness_of_isRCLikeNormedField

namespace SymplecticGeometry

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EB] [IB.Boundaryless]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] {k : ℤ}

variable (k) in
/-- The **model form** on the total space of the line bundle `PowerBundle Q k` of weight `k`, for
a two-form `τ` on `B` and a connection form `A` on `Q`: the sum `π^* τ + ω_A` of the pull-back of
`τ` along the projection and of the descent `ω_A` of Weinstein's form `σ + d ⟨μ, A⟩`, for the area
form `σ` of `ℂ` and the moment map `μ z = π k ‖z‖² · ξ₁*` of the action of weight `k`. -/
def modelForm (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) :
    SmoothForm (IB.prod 𝓘(ℝ, PowerModel k)) (ManifoldTotalSpace (PowerModel k) (PowerBundle Q k))
      ℝ 2 :=
  SmoothForm.mpullback _
      (projContMDiffMap ∞ (PowerModel k) (PowerBundle Q k) IB 𝓘(ℝ, PowerModel k)).contMDiff τ +
    associatedForm (PowerModel.areaForm k) (PowerModel.isEquivariantMomentMap_neg_momentMap k)
      (PowerModel.mpullback_smul_areaForm k) hA

theorem modelForm_def (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) :
    modelForm k τ hA =
      SmoothForm.mpullback _
          (projContMDiffMap ∞ (PowerModel k) (PowerBundle Q k) IB 𝓘(ℝ, PowerModel k)).contMDiff
          τ +
        associatedForm (PowerModel.areaForm k) (PowerModel.isEquivariantMomentMap_neg_momentMap k)
          (PowerModel.mpullback_smul_areaForm k) hA :=
  (rfl)

/-- The model form is **closed** when `τ` is. -/
theorem isClosed_modelForm {τ : SmoothForm IB B ℝ 2} (hτ : τ.IsClosed)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) :
    (modelForm k τ hA).IsClosed := by
  rw [modelForm_def]
  exact
    (hτ.mpullback _ _).add
      (isClosed_associatedForm (PowerModel.isSymplectic_areaForm k).isClosed _ _ hA)

/-- The **model form restricts to `τ` on the zero section**: its pull-back along the zero section
of `PowerBundle Q k` is `τ`. -/
@[simp]
theorem mpullback_zeroSection_modelForm (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) :
    SmoothForm.mpullback (ManifoldTotalSpace.zeroSection (PowerModel k) (PowerBundle Q k))
        (ManifoldTotalSpace.contMDiff_zeroSection _ _ ℝ IB) (modelForm k τ hA) =
      τ := by
  -- The pull-back of the descended form is checked on `Q`, through `q ↦ (q, 0)`.
  have hω : SmoothForm.mpullback (ManifoldTotalSpace.zeroSection (PowerModel k) (PowerBundle Q k))
      (ManifoldTotalSpace.contMDiff_zeroSection _ _ ℝ IB)
      (associatedForm (PowerModel.areaForm k) (PowerModel.isEquivariantMomentMap_neg_momentMap k)
        (PowerModel.mpullback_smul_areaForm k) hA) = 0 := by
    refine mpullback_projContMDiffMap_injective Circle Q IB (𝓡 1) ?_
    rw [map_zero, SmoothForm.mpullback_mpullback_of_comp_eq _ _
      (contMDiff_id.prodMk contMDiff_const) (AssociatedBundle.contMDiff_chartedMk ∞ IB (𝓡 1) _)
      AssociatedBundle.zeroSection_comp_projContMDiffMap, mpullback_chartedMk_associatedForm]
    exact mpullback_prodMk_weinsteinForm_eq_zero A (PowerModel.momentMap_zero k)
  rw [modelForm_def, map_add, hω, add_zero, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_eq_self_of_eq_id _ ManifoldTotalSpace.projContMDiffMap_comp_zeroSection]

/-- The **model form restricts to the area form on the fibres**: for every point `q` of `Q`, its
pull-back along the fibre inclusion `z ↦ [q, z]` is the area form of `ℂ`. -/
@[simp]
theorem mpullback_fiber_modelForm (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (q : ManifoldTotalSpace Circle Q) :
    SmoothForm.mpullback (fun z : PowerModel k ↦ AssociatedBundle.chartedMk Circle _ Q (q, z))
        (AssociatedBundle.contMDiff_chartedMk_right ∞ IB (𝓡 1) _ q) (modelForm k τ hA) =
      PowerModel.areaForm k := by
  rw [modelForm_def, map_add, mpullback_associatedForm_fiber, add_eq_right,
    SmoothForm.mpullback_mpullback]
  -- The fibre inclusion followed by the projection is constant.
  rw [SmoothForm.mpullback_congr _ contMDiff_const (by funext z; simp :
      _ = fun _ : PowerModel k ↦ ((ManifoldTotalSpace.homeomorph Circle Q).symm q).proj),
    SmoothForm.mpullback_const]

/-- The pull-back of the model form to `Q × ℂ` along the quotient map `(q, z) ↦ [q, z]` is
`π_Q^* τ + σ + d ⟨μ, A⟩`: the pull-back of `τ` along the projection of `Q × ℂ` to `B`, plus
Weinstein's form. -/
@[simp]
theorem mpullback_chartedMk_modelForm (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) :
    SmoothForm.mpullback (AssociatedBundle.chartedMk Circle (PowerModel k) Q)
        (AssociatedBundle.contMDiff_chartedMk ∞ IB (𝓡 1) _) (modelForm k τ hA) =
      SmoothForm.mpullback Prod.fst contMDiff_fst
          (SmoothForm.mpullback _ (projContMDiffMap ∞ Circle Q IB (𝓡 1)).contMDiff τ) +
        weinsteinForm (PowerModel.areaForm k) (PowerModel.momentMap k)
          (PowerModel.isEquivariantMomentMap_neg_momentMap k).toIsMomentMap.contMDiff_of_neg A := by
  rw [modelForm_def, map_add, mpullback_chartedMk_associatedForm, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback]
  congr 1
  exact SmoothForm.mpullback_congr _ _ (funext fun p ↦ by simp) τ

/-- At a point `(q, 0)` of `Q × ℂ`, the pull-back of the model form along the quotient map is
`π_Q^* τ + σ`, with no other term: on tangent vectors `u = (u₁, u₂)` and `v = (v₁, v₂)` it is
`τ(dπ_Q u₁, dπ_Q v₁) + σ(u₂, v₂)`. -/
theorem bilinFormAt_mpullback_chartedMk_modelForm_zero (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (q : ManifoldTotalSpace Circle Q)
    (u v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ, PowerModel k)) (q, 0)) :
    (SmoothForm.mpullback (AssociatedBundle.chartedMk Circle (PowerModel k) Q)
        (AssociatedBundle.contMDiff_chartedMk ∞ IB (𝓡 1) _) (modelForm k τ hA)).bilinFormAt
        (q, 0) u v =
      τ.bilinFormAt (projContMDiffMap ∞ Circle Q IB (𝓡 1) q)
          (mfderiv (IB.prod (𝓡 1)) IB (projContMDiffMap ∞ Circle Q IB (𝓡 1)) q u.1)
          (mfderiv (IB.prod (𝓡 1)) IB (projContMDiffMap ∞ Circle Q IB (𝓡 1)) q v.1) +
        (PowerModel.areaForm k).bilinFormAt 0 u.2 v.2 := by
  have hβ := mextDerivₗ_momentPairing_apply_eq_zero (PowerModel.momentMap k)
    (PowerModel.isEquivariantMomentMap_neg_momentMap k).toIsMomentMap.contMDiff_of_neg A
    (p := (q, (0 : PowerModel k))) (PowerModel.momentMap_zero k)
    PowerModel.mvfderiv_momentMap_apply_zero u v
  rw [mpullback_chartedMk_modelForm, weinsteinForm_def, SmoothForm.bilinFormAt_add,
    SmoothForm.bilinFormAt_add, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.add_apply, SmoothForm.bilinFormAt_mpullback, SmoothForm.bilinFormAt_mpullback,
    SmoothForm.bilinFormAt_mpullback, LinearMap.BilinForm.comp_apply,
    LinearMap.BilinForm.comp_apply, LinearMap.BilinForm.comp_apply,
    SmoothForm.bilinFormAt_apply (mextDerivₗ _ 1 _), SmoothBundleForm.eval₂_apply, hβ, add_zero]
  simp only [ContinuousLinearMap.coe_coe]
  rw [TauCeti.mfderiv_fst_apply, TauCeti.mfderiv_fst_apply, TauCeti.mfderiv_snd_apply,
    TauCeti.mfderiv_snd_apply]

/-- **The model form is nondegenerate on the zero section.** For a two-form `τ` on `B`, a
connection form `A` on `Q` and any weight `k`, the model form `modelForm k τ hA` is nondegenerate
at the point `0_b` of the zero section of `PowerBundle Q k` whenever `τ` is nondegenerate at
`b`. -/
theorem nondegenerate_bilinFormAt_modelForm_zeroSection {τ : SmoothForm IB B ℝ 2}
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) {b : B} (hτ : (τ.bilinFormAt b).Nondegenerate) :
    ((modelForm k τ hA).bilinFormAt
      (ManifoldTotalSpace.zeroSection (PowerModel k) (PowerBundle Q k) b)).Nondegenerate := by
  obtain ⟨q, rfl⟩ : ∃ q, projContMDiffMap ∞ Circle Q IB (𝓡 1) q = b := by
    simpa using proj_surjective Circle Q b
  have hπ := isSubmersion_projContMDiffMap ∞ Circle Q IB (𝓡 1)
  set F := AssociatedBundle.chartedMk Circle (PowerModel k) Q
  set dπ := mfderiv (IB.prod (𝓡 1)) IB (projContMDiffMap ∞ Circle Q IB (𝓡 1)) q
  have hF : ContMDiff ((IB.prod (𝓡 1)).prod 𝓘(ℝ, PowerModel k)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      F :=
    AssociatedBundle.contMDiff_chartedMk ∞ IB (𝓡 1) _
  have hsurj : Function.Surjective
      (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ, PowerModel k)) (IB.prod 𝓘(ℝ, PowerModel k)) F (q, 0)) :=
    (AssociatedBundle.isSubmersion_chartedMk (IB := IB) (IG := 𝓡 1) (IF := 𝓘(ℝ, PowerModel k))
      (n := ∞) ENat.LEInfty.out).surjective_mfderiv (by simp) (q, 0)
  -- The quotient map sends `x ↦ (x, 0)` to the zero section composed with `π`.
  have hs : (fun z ↦ F (z, (0 : PowerModel k))) =
      ManifoldTotalSpace.zeroSection (PowerModel k) (PowerBundle Q k) ∘
        projContMDiffMap ∞ Circle Q IB (𝓡 1) :=
    AssociatedBundle.zeroSection_comp_projContMDiffMap.symm
  have hF0 : F (q, 0) = ManifoldTotalSpace.zeroSection (PowerModel k) (PowerBundle Q k)
      (projContMDiffMap ∞ Circle Q IB (𝓡 1) q) := congrFun hs q
  -- It suffices that the null space of the pull-back at `(q, 0)` is the kernel of `dF`, which it
  -- always contains.
  rw [← hF0, SmoothTwoForm.nondegenerate_bilinFormAt_iff_ker_bilinFormAt_mpullback hF hsurj]
  refine le_antisymm (fun u hu ↦ ?_) ?_
  swap
  · rw [SmoothTwoForm.ker_bilinFormAt_mpullback hF _ hsurj]
    exact (Submodule.comap_bot _).symm.le.trans (Submodule.comap_mono bot_le)
  have hval (v) := (bilinFormAt_mpullback_chartedMk_modelForm_zero τ hA q u v).symm.trans
    ((LinearMap.congr_fun (LinearMap.mem_ker.1 hu) v).trans (LinearMap.zero_apply v))
  -- The fibre component of `u` vanishes, since the area form is nondegenerate.
  have hu₂ : u.2 = 0 :=
    ((PowerModel.isSymplectic_areaForm k).isNondegenerate.nondegenerate_bilinFormAt 0).1 u.2
      fun w ↦ by
        have h := hval ((0 : TangentSpace (IB.prod (𝓡 1)) q), w)
        dsimp only at h
        rwa [map_zero, LinearMap.map_zero, zero_add] at h
  -- The base component of `u` is vertical, since `τ` is nondegenerate at `π q`.
  have hu₁ : dπ u.1 = 0 := hτ.1 _ fun a ↦ by
    obtain ⟨v, rfl⟩ := hπ.surjective_mfderiv (x := q) (by simp) a
    have h := hval (v, (0 : PowerModel k))
    dsimp only at h
    exact (add_zero _).symm.trans ((congrArg _ (map_zero _).symm).trans h)
  -- So `u = (u₁, 0)`, and `x ↦ [x, 0]` kills the vertical vector `u₁`.
  have h₁ (w : TangentSpace (IB.prod (𝓡 1)) q) (hw : dπ w = 0) :
      mfderiv (IB.prod (𝓡 1)) (IB.prod 𝓘(ℝ, PowerModel k)) (fun z ↦ F (z, (0 : PowerModel k)))
        q w = 0 := by
    rw [hs]
    exact (mfderiv_comp_apply q
      ((ManifoldTotalSpace.contMDiff_zeroSection _ _ ℝ IB (n := ∞)).mdifferentiableAt (by simp))
      (hπ.contMDiff.mdifferentiableAt (by simp)) w).trans ((congrArg _ hw).trans (map_zero _))
  refine LinearMap.mem_ker.2
    ((mfderiv_prod_eq_add_apply (hF.mdifferentiableAt (by simp))).trans ?_)
  exact (congrArg (· + _) (h₁ _ hu₁)).trans
    ((zero_add _).trans ((congrArg _ hu₂).trans (map_zero _)))

/-! ### The model form in polar coordinates -/

section Polar

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

open Real

/-- The real line `r ↦ r` of the model fibre `PowerModel k`. -/
private def realLine (k : ℤ) : ℝ →L[ℝ] PowerModel k :=
  (PowerModel.toComplexReal (k := k)).symm.toContinuousLinearMap.comp Complex.ofRealCLM

private theorem realLine_apply (r : ℝ) : realLine k r = PowerModel.toComplex.symm r := by
  simp [realLine]

variable {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) ℝ 1}

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [∀ b, MulAction Circleᵐᵒᵖ (Q b)]
  [PrincipalBundle Circle Q] in
/-- On `Q × ℝ`, read in `Q × ℂ` through the real line, the pairing `⟨μ, A⟩` of the moment map
with the `𝔤`-valued form `α · circleLieGenerator` is `(k r² / 2) α`. -/
private theorem mpullback_prodMap_realLine_momentPairing :
    SmoothForm.mpullback (Prod.map id (realLine k))
        (contMDiff_id.prodMap (realLine k).contMDiff)
        (momentPairing (PowerModel.momentMap k)
          (PowerModel.isEquivariantMomentMap_neg_momentMap k).toIsMomentMap.contMDiff_of_neg
          (SmoothForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ
            (M₁ := EuclideanSpace ℝ (Fin 1)) circleLieGenerator) α)) =
      SmoothForm.funSMulₗ ((2⁻¹ : ℝ) • ContMDiffMap.snd ^ 2)
        (SmoothForm.mpullback Prod.fst contMDiff_fst ((k : ℝ) • α)) := by
  rw [mpullback_prodMap_id_momentPairing (realLine k).contMDiff]
  refine SmoothBundleForm.ext_eval₁ fun p w ↦ ?_
  rw [momentPairing_apply, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
    SmoothForm.mpullback_apply_one, mfderiv_fst_apply]
  simp [toSpanSingleton_circleLieGenerator_apply, realLine_apply]
  field_simp

variable (Q k) in
/-- The **disc bundle of area `1/k`** in `PowerBundle Q k`: the open set of the points `v` of the
total space with `π k ‖v‖² < 1`. For `k ≤ 0` it is the whole total space. -/
def discBundleOpens :
    TopologicalSpace.Opens (ManifoldTotalSpace (PowerModel k) (PowerBundle Q k)) where
  carrier := (ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm ⁻¹'
    {v | π * k * ‖v.snd‖ ^ 2 < 1}
  is_open' := (isOpen_lt (continuous_const.mul
    ((ContinuousFiberNorm.continuous_norm (F := PowerModel k) (E := PowerBundle Q k)).pow 2))
      continuous_const).preimage (ManifoldTotalSpace.homeomorph _ _).symm.continuous

/-- A point of the total space lies in the disc bundle of area `1/k` exactly when `π k ‖v‖² < 1`
for the vector `v` it represents. -/
theorem mem_discBundleOpens {x : ManifoldTotalSpace (PowerModel k) (PowerBundle Q k)} :
    x ∈ discBundleOpens Q k ↔
      π * k * ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm x).snd‖ ^ 2
        < 1 :=
  Iff.rfl

/-- The point of the total space that a vector `v` of `PowerBundle Q k` represents lies in the
disc bundle of area `1/k` exactly when `π k ‖v‖² < 1`. -/
@[simp]
theorem homeomorph_mem_discBundleOpens (v : TotalSpace (PowerModel k) (PowerBundle Q k)) :
    ManifoldTotalSpace.homeomorph _ _ v ∈ discBundleOpens Q k ↔ π * k * ‖v.snd‖ ^ 2 < 1 := by
  rw [mem_discBundleOpens, Homeomorph.symm_apply_apply]

variable (IB Q k) in
/-- The **zero section of `PowerBundle Q k` into the disc bundle** of area `1/k`, as a smooth
embedding of `B` into the open set `discBundleOpens Q k`: the zero section
`Bundle.zeroSectionEmbedding`, read in the charted copy of the total space and corestricted. -/
def discBundleZeroSection :
    SmoothEmbedding IB (IB.prod 𝓘(ℝ, PowerModel k)) ∞ B (discBundleOpens Q k) :=
  ((Bundle.zeroSectionEmbedding IB (PowerModel k) (PowerBundle Q k) (by simp))
      |>.transDiffeomorphOfBoundaryless
        (ManifoldTotalSpace.homeomorphDiffeomorph ∞ IB (PowerModel k) (PowerBundle Q k))
        (by simp)).codRestrict (discBundleOpens Q k) fun b ↦ by
    simp [Bundle.zeroSection]

/-- The point `discBundleZeroSection IB Q k b` of the disc bundle is the point `0_b` of the zero
section `TauCeti.ManifoldTotalSpace.zeroSection`. -/
@[simp]
theorem val_discBundleZeroSection_apply (b : B) :
    (discBundleZeroSection IB Q k b : ManifoldTotalSpace (PowerModel k) (PowerBundle Q k)) =
      ManifoldTotalSpace.zeroSection (PowerModel k) (PowerBundle Q k) b := by
  simp [discBundleZeroSection, ManifoldTotalSpace.zeroSection_def]

/-- Followed by the inclusion of the disc bundle, `discBundleZeroSection IB Q k` is the zero section
`TauCeti.ManifoldTotalSpace.zeroSection`. -/
theorem val_comp_discBundleZeroSection :
    Subtype.val ∘ discBundleZeroSection IB Q k =
      ManifoldTotalSpace.zeroSection (PowerModel k) (PowerBundle Q k) :=
  funext val_discBundleZeroSection_apply

variable (Q k) in
/-- The **polar map** into the disc bundle of area `1/k`: a unitary frame `φ` of a fibre of
`PowerBundle Q k` and `r : ℝ` go to the point `r • φ 1` of the disc bundle where `π k r² < 1`,
and to the point `0` of the fibre of `φ` elsewhere. -/
def discBundlePolar
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    discBundleOpens Q k :=
  if h : π * k * p.2 ^ 2 < 1 then
    ⟨ManifoldTotalSpace.homeomorph _ _ (Bundle.sphereScale p), by simpa using h⟩
  else
    ⟨ManifoldTotalSpace.homeomorph _ _ (Bundle.sphereScale (p.1, 0)), by simp⟩

theorem discBundlePolar_def
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    discBundlePolar Q k p =
      if h : π * k * p.2 ^ 2 < 1 then
        ⟨ManifoldTotalSpace.homeomorph _ _ (Bundle.sphereScale p), by simpa using h⟩
      else
        ⟨ManifoldTotalSpace.homeomorph _ _ (Bundle.sphereScale (p.1, 0)), by simp⟩ :=
  (rfl)

/-- Where `π k r² < 1`, the polar map is `(φ, r) ↦ r • φ 1`. -/
theorem val_discBundlePolar
    {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ}
    (hp : π * k * p.2 ^ 2 < 1) :
    (discBundlePolar Q k p : ManifoldTotalSpace (PowerModel k) (PowerBundle Q k)) =
      ManifoldTotalSpace.homeomorph _ _ (Bundle.sphereScale p) := by
  simp only [discBundlePolar_def, hp, ↓reduceDIte]

/-- The polar map lies over the base point of the frame. -/
@[simp]
theorem proj_discBundlePolar
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    ((ManifoldTotalSpace.homeomorph _ _).symm
        (discBundlePolar Q k p : ManifoldTotalSpace (PowerModel k) (PowerBundle Q k))).proj =
      ((ManifoldTotalSpace.homeomorph _ _).symm p.1).proj := by
  rw [discBundlePolar_def]
  split_ifs <;> rw [Homeomorph.symm_apply_apply, Bundle.proj_sphereScale]

variable (IB) in
/-- The polar map sends `(φ, 0)` to the point of the zero section over the base point of `φ`. -/
theorem discBundlePolar_zero
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)) :
    discBundlePolar Q k (φ, 0) =
      discBundleZeroSection IB Q k ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj := by
  refine Subtype.ext ?_
  rw [val_discBundlePolar (by simp), val_discBundleZeroSection_apply,
    ManifoldTotalSpace.zeroSection_def, Bundle.zeroSection_def, Bundle.sphereScale_def, zero_smul]

/-- The vector of the point `discBundlePolar Q k (φ, r)` has norm `|r|` where `π k r² < 1`, and
norm `0` elsewhere. -/
theorem norm_snd_discBundlePolar
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm
        (discBundlePolar Q k p : ManifoldTotalSpace (PowerModel k) (PowerBundle Q k))).snd‖ =
      if π * k * p.2 ^ 2 < 1 then |p.2| else 0 := by
  by_cases h : π * k * p.2 ^ 2 < 1
  · rw [ite_eq_left h, val_discBundlePolar h, Homeomorph.symm_apply_apply, Bundle.norm_sphereScale]
  · rw [ite_eq_right h, discBundlePolar_def, dite_eq_right h, Homeomorph.symm_apply_apply,
      Bundle.norm_sphereScale, abs_zero]

/-- **Every point of the disc bundle is a polar point.** A point of the disc bundle whose vector
is `v` is `discBundlePolar Q k (φ, ‖v‖)` for some unitary frame `φ` of the fibre of `v`. -/
theorem exists_discBundlePolar_norm_eq (y : discBundleOpens Q k) :
    ∃ φ, discBundlePolar Q k (φ, ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
      (PowerBundle Q k)).symm y).snd‖) = y := by
  set v := (ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm y
  have hy : π * k * ‖v.snd‖ ^ 2 < 1 := mem_discBundleOpens.1 y.property
  refine ⟨ManifoldTotalSpace.homeomorph _ _
    ⟨v.proj, Bundle.normalizedFrame (F := PowerModel k) v.snd⟩, Subtype.ext ?_⟩
  rw [val_discBundlePolar hy, Bundle.sphereScale_homeomorph_normalizedFrame]
  exact (ManifoldTotalSpace.homeomorph _ _).apply_symm_apply y.val

variable (IB) in
/-- A point of the disc bundle whose vector has norm `0` is the point of the zero section over
its base point. -/
theorem eq_discBundleZeroSection_of_norm_eq_zero {v : discBundleOpens Q k}
    (hv : ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm v).snd‖ = 0) :
    v = discBundleZeroSection IB Q k
      ((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm v).proj := by
  obtain ⟨φ, hφ⟩ := exists_discBundlePolar_norm_eq v
  rw [hv] at hφ
  rw [← hφ, proj_discBundlePolar]
  exact discBundlePolar_zero IB φ

/-- A set of points of the disc bundle that contains the polar points `discBundlePolar Q k (φ, r)`
for every frame `φ` and every `0 ≤ r ≤ ε` contains each point whose vector has norm at most `ε`. -/
theorem mem_of_forall_discBundlePolar_mem {S : Set (discBundleOpens Q k)} {ε : ℝ}
    (hS : ∀ φ, ∀ r ∈ Set.Icc 0 ε, discBundlePolar Q k (φ, r) ∈ S) {y : discBundleOpens Q k}
    (hy : ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm y).snd‖ ≤ ε) :
    y ∈ S := by
  obtain ⟨φ, hφ⟩ := exists_discBundlePolar_norm_eq y
  rw [← hφ]
  exact hS φ _ ⟨norm_nonneg _, hy⟩

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
variable (IB Q k) in
/-- **The polar map is smooth** on the open set `{π k r² < 1}`. -/
theorem contMDiffOn_discBundlePolar :
    ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (discBundlePolar Q k) {p | π * k * p.2 ^ 2 < 1} := by
  refine (TauCeti.ContMDiffOn.subtypeVal_comp_iff _ _ _).1 ?_
  refine (((ManifoldTotalSpace.contMDiff_homeomorph ∞ _ _ IB).comp
    (Bundle.contMDiff_sphereScale IB ∞)).contMDiffOn).congr fun p hp ↦ ?_
  exact val_discBundlePolar hp

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
variable (IB) in
include IB in
/-- For an open set `U` of the disc bundle, the points `(φ, r)` with `π k r² < 1` that the polar
map sends into `U` form an open set. -/
theorem isOpen_inter_preimage_discBundlePolar {U : Set (discBundleOpens Q k)} (hU : IsOpen U) :
    IsOpen ({p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ |
      π * k * p.2 ^ 2 < 1} ∩ discBundlePolar Q k ⁻¹' U) :=
  (contMDiffOn_discBundlePolar IB Q k).continuousOn.isOpen_inter_preimage
    (isOpen_lt (by fun_prop) continuous_const) hU

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
variable (IB) in
/-- The polar map is smooth at every point `(φ, r)` with `π k r² < 1`. -/
theorem contMDiffAt_discBundlePolar
    {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ}
    (hp : π * k * p.2 ^ 2 < 1) :
    ContMDiffAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (discBundlePolar Q k) p :=
  (contMDiffOn_discBundlePolar IB Q k).contMDiffAt
    ((isOpen_lt (continuous_const.mul (continuous_snd.pow 2)) continuous_const).mem_nhds hp)

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
variable (IB) in
/-- The polar map is differentiable at every point `(φ, r)` with `π k r² < 1`. -/
theorem mdifferentiableAt_discBundlePolar
    {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ}
    (hp : π * k * p.2 ^ 2 < 1) :
    MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (discBundlePolar Q k) p :=
  (contMDiffAt_discBundlePolar IB hp).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
variable (IB Q k) in
/-- **Polar coordinates on the disc bundle.** The polar map `discBundlePolar Q k`, restricted to
the frames `φ` and radii `r` with `0 < r` and `π k r² < 1`, is a smooth diffeomorphism onto the
points of the disc bundle of area `1/k` whose vector `v` is nonzero. Its inverse sends `v` to
its normalized frame and its norm, as the inverse of the polar coordinates
`Bundle.sphereScalePartialDiffeomorph` does. -/
def discBundlePolarPartialDiffeomorph :
    PartialDiffeomorph ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ)
      (discBundleOpens Q k) ∞ where
  toFun := discBundlePolar Q k
  invFun y := (Bundle.sphereScalePartialDiffeomorph (PowerModel k) (PowerBundle Q k) IB ∞)
    |>.toPartialEquiv.symm ((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm y)
  source := {p | 0 < p.2 ∧ π * k * p.2 ^ 2 < 1}
  target :=
    {y | ((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm y).snd ≠ 0}
  map_source' p hp := by
    rw [Set.mem_ofPred_eq, val_discBundlePolar hp.2, Homeomorph.symm_apply_apply, Ne,
      Bundle.sphereScale_snd_eq_zero_iff]
    exact hp.1.ne'
  map_target' y hy :=
    ⟨by simpa using norm_pos_iff.2 hy, by simpa using mem_discBundleOpens.1 y.property⟩
  left_inv' p hp := by
    rw [val_discBundlePolar hp.2, Homeomorph.symm_apply_apply,
      ← Bundle.coe_sphereScalePartialDiffeomorph _ _ IB ∞]
    exact PartialEquiv.left_inv _ (by simp [hp.1])
  right_inv' y hy := by
    have hy' : π * k * ((Bundle.sphereScalePartialDiffeomorph (PowerModel k) (PowerBundle Q k)
        IB ∞).toPartialEquiv.symm ((ManifoldTotalSpace.homeomorph _ _).symm y)).2 ^ 2 < 1 := by
      simpa using mem_discBundleOpens.1 y.property
    refine Subtype.ext ?_
    rw [val_discBundlePolar hy', ← Bundle.coe_sphereScalePartialDiffeomorph _ _ IB ∞,
      PartialEquiv.right_inv _ (by simpa [mem_zeroSectionCompl] using hy)]
    exact (ManifoldTotalSpace.homeomorph _ _).apply_symm_apply y.val
  open_source := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_const.mul (continuous_snd.pow 2)) continuous_const)
  open_target := by
    convert (isOpen_zeroSectionCompl (PowerModel k) (PowerBundle Q k)).preimage
      ((ManifoldTotalSpace.homeomorph _ _).symm.continuous.comp continuous_subtypeVal) using 1
    ext y
    simp [mem_zeroSectionCompl]
  contMDiffOn_toFun := (contMDiffOn_discBundlePolar IB Q k).mono fun _ hp ↦ hp.2
  contMDiffOn_invFun :=
    (Bundle.sphereScalePartialDiffeomorph (PowerModel k) (PowerBundle Q k) IB ∞).symm.contMDiffOn
      |>.comp ((ManifoldTotalSpace.contMDiff_homeomorph_symm ∞ _ _ IB).comp
        contMDiff_subtypeVal).contMDiffOn fun _ hy ↦ by simpa [mem_zeroSectionCompl] using hy

section PolarPartialDiffeomorph

omit [FiniteDimensional ℝ EB] [IB.Boundaryless]

variable (IB Q k)

/-- The polar coordinates on the disc bundle are the polar map. -/
@[simp]
theorem coe_discBundlePolarPartialDiffeomorph :
    ⇑(discBundlePolarPartialDiffeomorph IB Q k) = discBundlePolar Q k :=
  (rfl)

/-- The polar coordinates on the disc bundle are defined where `0 < r` and `π k r² < 1`. -/
@[simp]
theorem discBundlePolarPartialDiffeomorph_source :
    (discBundlePolarPartialDiffeomorph IB Q k).source = {p | 0 < p.2 ∧ π * k * p.2 ^ 2 < 1} :=
  (rfl)

/-- The image of the polar coordinates on the disc bundle is the set of its points whose vector
is nonzero. -/
@[simp]
theorem discBundlePolarPartialDiffeomorph_target :
    (discBundlePolarPartialDiffeomorph IB Q k).target = {y : discBundleOpens Q k |
      ((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm y).snd ≠ 0} :=
  (rfl)

/-- A point of the disc bundle lies in the image of the polar coordinates exactly when its vector
has positive norm. -/
theorem mem_discBundlePolarPartialDiffeomorph_target_iff {y : discBundleOpens Q k} :
    y ∈ (discBundlePolarPartialDiffeomorph IB Q k).target ↔
      0 < ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm y).snd‖ := by
  rw [discBundlePolarPartialDiffeomorph_target, Set.mem_ofPred_eq, norm_pos_iff]

/-- The inverse of the polar coordinates on the disc bundle sends a point whose vector is `v` to
the normalized frame of `v` and its norm. -/
@[simp]
theorem discBundlePolarPartialDiffeomorph_symm_apply (y : discBundleOpens Q k) :
    (discBundlePolarPartialDiffeomorph IB Q k).toPartialEquiv.symm y =
      (ManifoldTotalSpace.homeomorph _ _
        ⟨((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm y).proj,
          Bundle.normalizedFrame (F := PowerModel k)
            ((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm y).snd⟩,
        ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm y).snd‖) :=
  Bundle.sphereScalePartialDiffeomorph_symm_apply _ _ IB ∞ _

end PolarPartialDiffeomorph

variable (Q k) in
/-- The norm `‖v‖` of the vector that a point of the disc bundle represents is continuous on the
disc bundle. -/
theorem continuous_norm_snd_discBundleOpens :
    Continuous fun x : discBundleOpens Q k ↦
      ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm x).snd‖ :=
  (ContinuousFiberNorm.continuous_norm (F := PowerModel k) (E := PowerBundle Q k)).comp
    ((ManifoldTotalSpace.homeomorph _ _).symm.continuous.comp continuous_subtypeVal)

variable (IB Q k) in
/-- Over a compact base, the parts `{v | ‖v‖ < r}` of the disc bundle of area `1/k`, for `r > 0`,
form a basis of the neighbourhoods of its zero section. -/
theorem hasBasis_nhdsSet_range_discBundleZeroSection [CompactSpace B] :
    (nhdsSet (Set.range (discBundleZeroSection IB Q k))).HasBasis (fun r : ℝ ↦ 0 < r) fun r ↦
      {x : discBundleOpens Q k |
        ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm x).snd‖ < r} := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IB) (n := ∞)
    (F := PowerModel k) (V := PowerBundle Q k)
  -- The disc bundle sits in the total space of `PowerBundle Q k` as an open subset, and its zero
  -- section is that of the bundle there.
  have hg := (ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm.isInducing.comp
    (Topology.IsInducing.subtypeVal (t := (discBundleOpens Q k : Set _)))
  rw [hg.nhdsSet_eq_comap, ← Set.range_comp]
  convert (hasBasis_nhdsSet_range_zeroSection (PowerModel k) (PowerBundle Q k)).comap _ using 4
  · exact funext fun b ↦ by simp [val_discBundleZeroSection_apply]
  · rfl

/-- **A band around the slice lands near the zero section.** Over a compact base, for every
neighbourhood `U` of the zero section of the disc bundle there is `δ > 0` such that each point
`(φ, r)` of `S × ℝ` with `|r| < δ` has `π k r² < 1` and is sent into `U` by the polar map. -/
theorem exists_pos_discBundlePolar_mem_of_mem_nhdsSet [CompactSpace B]
    {U : Set (discBundleOpens Q k)} (hU : U ∈ nhdsSet (Set.range (discBundleZeroSection IB Q k))) :
    ∃ δ, 0 < δ ∧
      ∀ p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ,
        |p.2| < δ → π * k * p.2 ^ 2 < 1 ∧ discBundlePolar Q k p ∈ U := by
  obtain ⟨r, hr, hrU⟩ := (hasBasis_nhdsSet_range_discBundleZeroSection IB Q k).mem_iff.1 hU
  -- Near `r = 0`, the inequality `π k r² < 1` holds.
  obtain ⟨ε, hε, hεk⟩ := Metric.eventually_nhds_iff.1 <|
    (show Continuous fun r : ℝ ↦ π * k * r ^ 2 by fun_prop).continuousAt.eventually
      (gt_mem_nhds (show π * k * (0 : ℝ) ^ 2 < 1 by simp))
  refine ⟨min r ε, lt_min hr hε, fun p hp ↦ ?_⟩
  have hpk : π * k * p.2 ^ 2 < 1 :=
    hεk (by rw [Real.dist_0_eq_abs]; exact hp.trans_le (min_le_right _ _))
  refine ⟨hpk, hrU ?_⟩
  rw [Set.mem_ofPred_eq, norm_snd_discBundlePolar, ite_eq_left hpk]
  exact hp.trans_le (min_le_left _ _)

/-- The restriction of the model form `modelForm k τ hA` to the disc bundle pulls back to `τ`
along the zero section `discBundleZeroSection IB Q k`. -/
@[simp]
theorem mpullback_discBundleZeroSection_modelForm (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) :
    SmoothForm.mpullback (discBundleZeroSection IB Q k) (discBundleZeroSection IB Q k).contMDiff
        (SmoothForm.mpullback (Subtype.val : discBundleOpens Q k → _) contMDiff_subtypeVal
          (modelForm k τ hA)) =
      τ := by
  rw [SmoothForm.mpullback_mpullback_of_comp_eq _ _
    (ManifoldTotalSpace.contMDiff_zeroSection _ _ ℝ IB) contMDiff_id
    (by rw [val_comp_discBundleZeroSection, Function.id_comp]),
    SmoothForm.mpullback_id, LinearMap.id_apply, mpullback_zeroSection_modelForm]

/-- **The model form in polar coordinates.** For `k ≠ 0`, a circle connection form `α` on `Q`
and a two-form `τ` on `B`, let `S` be the bundle of unitary frames of `PowerBundle Q k`, with its
connection form `A_S = sphereConnectionForm hα k`. The pull-back of the model form
`modelForm k τ _`, for the `𝔤`-valued connection form `α · circleLieGenerator`, along the polar
coordinates `(φ, r) ↦ r • φ 1` of `Bundle.sphereScale` is `p^* τ + d ((r² / 2) A_S)` on `S × ℝ`,
where `p` is the projection of `S × ℝ` to `B` and `r` the coordinate of `ℝ`.

The case `k = 0`, where `PowerBundle Q 0` is trivial, is left out. -/
theorem mpullback_sphereScale_modelForm (hk : k ≠ 0) (hα : IsCircleConnectionForm α)
    (τ : SmoothForm IB B ℝ 2) :
    SmoothForm.mpullback
        (fun p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦
          ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k) (Bundle.sphereScale p))
        ((ManifoldTotalSpace.contMDiff_homeomorph ∞ _ _ IB).comp
          (Bundle.contMDiff_sphereScale IB ∞))
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 hα)) =
      SmoothForm.mpullback Prod.fst contMDiff_fst
          (SmoothForm.mpullback
            (projContMDiffMap ∞ Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1))
            (projContMDiffMap ∞ Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB
              (𝓡 1)).contMDiff τ) +
        mextDerivₗ _ 1 (SmoothForm.funSMulₗ ((2⁻¹ : ℝ) • ContMDiffMap.snd ^ 2)
          (SmoothForm.mpullback Prod.fst contMDiff_fst (sphereConnectionForm hα k))) := by
  refine mpullback_prodMap_unitFrame_id_injective hk ?_
  -- Along `unitFrame k × id`, the scaling map is the quotient map on the real line of `ℂ`.
  have hcomp : (fun p ↦ ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)
      (Bundle.sphereScale p)) ∘ Prod.map (unitFrame (Q := Q) k) id =
      AssociatedBundle.chartedMk Circle _ Q ∘ Prod.map id (realLine k) :=
    funext fun ⟨q, r⟩ ↦ by
      simpa only [Function.comp_apply, Prod.map_apply, id_eq, realLine_apply] using
        homeomorph_sphereScale_unitFrame k q r
  -- Both sides become `π^* τ + d ((r² / 2) k α)` on `Q × ℝ`; the area form of `ℂ` pulls back to
  -- a two-form on `ℝ`, which vanishes.
  rw [SmoothForm.mpullback_mpullback_of_comp_eq _ _ (contMDiff_id.prodMap (realLine k).contMDiff)
      (AssociatedBundle.contMDiff_chartedMk ∞ IB (𝓡 1) _) hcomp,
    modelForm_def, map_add, map_add, mpullback_chartedMk_associatedForm, weinsteinForm_def,
    map_add, SmoothForm.mpullback_prodMap_mpullback_snd contMDiff_id (realLine k).contMDiff,
    SmoothForm.eq_zero_of_finrank_lt (by simp) (SmoothForm.mpullback _ _ (PowerModel.areaForm k)),
    map_zero, zero_add, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_prodMap_realLine_momentPairing, map_add,
    SmoothForm.mpullback_prodMap_mpullback_fst (contMDiff_unitFrame k) contMDiff_id,
    ← SmoothForm.mextDerivₗ_mpullback, SmoothForm.mpullback_funSMulₗ,
    SmoothForm.mpullback_prodMap_mpullback_fst (contMDiff_unitFrame k) contMDiff_id,
    mpullback_unitFrame_sphereConnectionForm, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  refine congrArg₂ (· + ·) (SmoothForm.mpullback_congr _ _ (funext fun p ↦ by simp) τ)
    (congrArg (fun g ↦ mextDerivₗ _ 1 (SmoothForm.funSMulₗ g _)) (ContMDiffMap.ext fun p ↦ ?_))
  refine Eq.trans ?_ (ContMDiffMap.comp_apply _ _ p).symm
  simp

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
variable (k) in
/-- The **model primitive** `λ₀ = (r² / 2 - c) A_S` on `S × ℝ`, for `c = (2 π k)⁻¹`, where `S` is
the bundle of unitary frames of `PowerBundle Q k`, `A_S = sphereConnectionForm hα k` its
connection form, pulled back along the projection to `S`, and `r` the coordinate of `ℝ`. -/
def spherePrimitive (hα : IsCircleConnectionForm α) :
    SmoothForm ((IB.prod (𝓡 1)).prod 𝓘(ℝ))
      (ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) ℝ 1 :=
  SmoothForm.funSMulₗ
    ((2⁻¹ : ℝ) • ContMDiffMap.snd ^ 2 - ContMDiffMap.const (2 * π * k : ℝ)⁻¹)
    (SmoothForm.mpullback Prod.fst contMDiff_fst (sphereConnectionForm hα k))

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
theorem spherePrimitive_def (hα : IsCircleConnectionForm α) :
    spherePrimitive k hα =
      SmoothForm.funSMulₗ
        ((2⁻¹ : ℝ) • ContMDiffMap.snd ^ 2 - ContMDiffMap.const (2 * π * k : ℝ)⁻¹)
        (SmoothForm.mpullback Prod.fst contMDiff_fst (sphereConnectionForm hα k)) :=
  (rfl)

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
/-- The model primitive is `(r² / 2) A_S - c A_S`, for `c = (2 π k)⁻¹`. -/
theorem spherePrimitive_eq_sub (hα : IsCircleConnectionForm α) :
    spherePrimitive k hα =
      SmoothForm.funSMulₗ ((2⁻¹ : ℝ) • ContMDiffMap.snd ^ 2)
          (SmoothForm.mpullback Prod.fst contMDiff_fst (sphereConnectionForm hα k)) -
        (2 * π * k : ℝ)⁻¹ •
          SmoothForm.mpullback Prod.fst contMDiff_fst (sphereConnectionForm hα k) := by
  rw [spherePrimitive_def, SmoothForm.funSMulₗ_sub, SmoothForm.funSMulₗ_const]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
/-- The model primitive takes the value `(r² / 2 - c) A_S(v₁)` on a tangent vector `v = (v₁, v₂)`
at `(φ, r)`, for `c = (2 π k)⁻¹`. -/
theorem spherePrimitive_apply (hα : IsCircleConnectionForm α)
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ)
    (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p) :
    (spherePrimitive k hα).val p ![v] =
      (p.2 ^ 2 / 2 - (2 * π * k)⁻¹) * (sphereConnectionForm hα k).val p.1 ![v.1] := by
  rw [spherePrimitive_def, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
    SmoothForm.mpullback_apply_one, mfderiv_fst_apply]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_pow,
    ContMDiffMap.const_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, ContMDiffMap.snd_apply,
    smul_eq_mul]
  ring

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
/-- **The model primitive on a slice.** The pull-back of `spherePrimitive k hα` along the slice
`φ ↦ (φ, r)` of `S × ℝ` is `(r² / 2 - c) A_S`, for `c = (2 π k)⁻¹` and
`A_S = sphereConnectionForm hα k`. -/
theorem mpullback_prodMk_spherePrimitive (hα : IsCircleConnectionForm α) (r : ℝ) :
    SmoothForm.mpullback
        (fun φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦ (φ, r))
        (contMDiff_id.prodMk contMDiff_const) (spherePrimitive k hα) =
      (r ^ 2 / 2 - (2 * π * k)⁻¹) • sphereConnectionForm hα k := by
  rw [spherePrimitive_def, SmoothForm.mpullback_funSMulₗ,
    SmoothForm.mpullback_mpullback_of_comp_eq (g := Prod.fst) _ _ contMDiff_id contMDiff_id rfl,
    SmoothForm.mpullback_id, LinearMap.id_apply, ← SmoothForm.funSMulₗ_const]
  refine congrArg (fun g ↦ SmoothForm.funSMulₗ g _) (ContMDiffMap.ext fun φ ↦ ?_)
  refine (ContMDiffMap.comp_apply _ _ φ).trans ?_
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_pow,
    ContMDiffMap.const_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, ContMDiffMap.snd_apply,
    smul_eq_mul, ContMDiffMap.coeFn_mk]
  ring

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
/-- **The model primitive on the slice `r = 0`.** The pull-back of `spherePrimitive k hα` along
the slice `φ ↦ (φ, 0)` of `S × ℝ` is `-(2 π k)⁻¹ A_S`, for `A_S = sphereConnectionForm hα k`. -/
theorem mpullback_prodMk_zero_spherePrimitive (hα : IsCircleConnectionForm α) :
    SmoothForm.mpullback
        (fun φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) ↦
          (φ, (0 : ℝ)))
        (contMDiff_id.prodMk contMDiff_const) (spherePrimitive k hα) =
      -(2 * π * k : ℝ)⁻¹ • sphereConnectionForm hα k := by
  rw [mpullback_prodMk_spherePrimitive, zero_pow two_ne_zero, zero_div, zero_sub]

/-- Under the curvature hypothesis `k F_α = -(2 π k) τ`, the pull-back of `A_S` to `S × ℝ` has
exterior derivative `-(2 π k) p^* τ`, where `p` is the projection of `S × ℝ` to `B`. -/
theorem mextDerivₗ_mpullback_fst_sphereConnectionForm (hα : IsCircleConnectionForm α)
    {τ : SmoothForm IB B ℝ 2} (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ) :
    mextDerivₗ _ 1 (SmoothForm.mpullback Prod.fst contMDiff_fst (sphereConnectionForm hα k) :
        SmoothForm ((IB.prod (𝓡 1)).prod 𝓘(ℝ))
          (ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) ℝ 1) =
      -(2 * π * k) • SmoothForm.mpullback Prod.fst contMDiff_fst
          (SmoothForm.mpullback
            (projContMDiffMap ∞ Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1))
            (projContMDiffMap ∞ Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB
              (𝓡 1)).contMDiff τ) := by
  rw [SmoothForm.mextDerivₗ_mpullback, mextDerivₗ_sphereConnectionForm, hcurv, _root_.map_smul,
    _root_.map_smul]

/-- **The model form in polar coordinates is exact.** For `k ≠ 0`, a circle connection form `α`
on `Q` and a two-form `τ` on `B` with `k F_α = -(2 π k) τ`, where `F_α` is the curvature of `α`,
the pull-back of the model form along the polar coordinates `Bundle.sphereScale` is the exterior
derivative of the model primitive `spherePrimitive k hα` on all of `S × ℝ`. -/
theorem mpullback_sphereScale_modelForm_eq_mextDerivₗ_spherePrimitive (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ) :
    SmoothForm.mpullback
        (fun p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦
          ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k) (Bundle.sphereScale p))
        ((ManifoldTotalSpace.contMDiff_homeomorph ∞ _ _ IB).comp
          (Bundle.contMDiff_sphereScale IB ∞))
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 hα)) =
      mextDerivₗ _ 1 (spherePrimitive k hα) := by
  have hc : (2 * π * k : ℝ)⁻¹ * (2 * π * k) = 1 :=
    inv_mul_cancel₀ (by simp [hk, Real.pi_ne_zero])
  rw [mpullback_sphereScale_modelForm hk hα τ, spherePrimitive_eq_sub, map_sub, _root_.map_smul,
    mextDerivₗ_mpullback_fst_sphereConnectionForm hα hcurv, smul_smul, mul_neg, hc, neg_smul,
    one_smul, sub_neg_eq_add, add_comm]

/-- **The exterior derivative of the model primitive.** For `k ≠ 0`, a circle connection form `α`
on `Q` and a two-form `τ` on `B` with `k F_α = -(2 π k) τ`, the model primitive
`λ₀ = (r² / 2 - (2 π k)⁻¹) A_S` has `d λ₀ = r dr ∧ A_S + (1 - π k r²) p^* τ` on `S × ℝ`, where
`r` is the coordinate of `ℝ` and `p` the projection of `S × ℝ` to `B`. -/
theorem mextDerivₗ_spherePrimitive (hk : k ≠ 0) (hα : IsCircleConnectionForm α)
    {τ : SmoothForm IB B ℝ 2} (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ) :
    mextDerivₗ _ 1 (spherePrimitive k hα) =
      SmoothForm.funSMulₗ ContMDiffMap.snd
          (SmoothForm.extDerivWedgeₗ ContMDiffMap.snd 1
            (SmoothForm.mpullback Prod.fst contMDiff_fst (sphereConnectionForm hα k))) +
        SmoothForm.funSMulₗ (1 - (π * k : ℝ) • ContMDiffMap.snd ^ 2)
          (SmoothForm.mpullback Prod.fst contMDiff_fst
            (SmoothForm.mpullback
              (projContMDiffMap ∞ Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1))
              (projContMDiffMap ∞ Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB
                (𝓡 1)).contMDiff τ)) := by
  have hc : (2 * π * k : ℝ)⁻¹ * (2 * π * k) = 1 :=
    inv_mul_cancel₀ (by simp [hk, Real.pi_ne_zero])
  rw [spherePrimitive_eq_sub, map_sub, _root_.map_smul, SmoothForm.mextDerivₗ_funSMulₗ,
    SmoothForm.extDerivWedgeₗ_eq_funSMulₗ_of_hasDerivAt (g := fun r ↦ 2⁻¹ * r ^ 2)
      (f := ContMDiffMap.snd) (g' := ContMDiffMap.snd)
      (fun p ↦ by simp) (fun p ↦ by simpa using (hasDerivAt_pow 2 p.2).const_mul (2⁻¹ : ℝ)),
    mextDerivₗ_mpullback_fst_sphereConnectionForm hα hcurv, add_sub_assoc]
  congr 1
  rw [_root_.map_smul, SmoothForm.funSMulₗ_smul, smul_smul, smul_smul, mul_neg, hc,
    SmoothForm.funSMulₗ_sub, SmoothForm.funSMulₗ_one, SmoothForm.funSMulₗ_smul]
  module

/-- **The exterior derivative of the model primitive, pointwise.** Under the hypotheses of
`mextDerivₗ_spherePrimitive`, at a point `(φ, r)` of `S × ℝ` the two-form `d λ₀` pairs the
tangent vectors `v = (v₁, v₂)` and `w = (w₁, w₂)` to
`r (v₂ A_S(w₁) - w₂ A_S(v₁)) + (1 - π k r²) τ(dp v₁, dp w₁)`, where `p` is the projection of `S`
to `B`. -/
theorem eval₂_mextDerivₗ_spherePrimitive (hk : k ≠ 0) (hα : IsCircleConnectionForm α)
    {τ : SmoothForm IB B ℝ 2} (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ)
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)) (r : ℝ)
    (v w : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (φ, r)) :
    (mextDerivₗ _ 1 (spherePrimitive k hα)).eval₂ (φ, r) v w =
      r * (v.2 * (sphereConnectionForm hα k).val φ ![w.1] -
          w.2 * (sphereConnectionForm hα k).val φ ![v.1]) +
        (1 - π * k * r ^ 2) * τ.eval₂ _
          (mfderiv (IB.prod (𝓡 1)) IB
            (projContMDiffMap ∞ Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1)) φ
            v.1)
          (mfderiv (IB.prod (𝓡 1)) IB
            (projContMDiffMap ∞ Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1)) φ
            w.1) := by
  rw [mextDerivₗ_spherePrimitive hk hα hcurv]
  simp only [SmoothBundleForm.eval₂_apply, Submodule.coe_add, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, SmoothForm.coe_funSMulₗ,
    ContinuousAlternatingMap.smul_apply, SmoothForm.extDerivWedgeₗ_apply, smul_eq_mul]
  rw [← SmoothBundleForm.eval₂_apply, SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
    mfderiv_fst_apply, mfderiv_fst_apply]
  simp only [Function.comp_id, Fin.cast_refl]
  rw [RoughForm.wedge_apply_one_one, mextDeriv_ofFunction_apply, mextDeriv_ofFunction_apply,
    show ⇑(ContMDiffMap.snd : C^∞⟮(IB.prod (𝓡 1)).prod 𝓘(ℝ), _; 𝓘(ℝ), ℝ⟯) = Prod.snd from
      funext ContMDiffMap.snd_apply, mfderiv_snd_apply, mfderiv_snd_apply]
  simp only [SmoothForm.mpullback_apply_one, SmoothBundleForm.eval₂_apply,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_pow, ContMDiffMap.coe_one,
    Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, Pi.one_apply, smul_eq_mul]
  rw [mfderiv_fst_apply, mfderiv_fst_apply, ContMDiffMap.snd_apply]

/-- **The exterior derivative of the model primitive is nondegenerate off the zero section and
the critical radius.** For `k ≠ 0`, a circle connection form `α` on `Q` and a two-form `τ` on `B`
with `k F_α = -(2 π k) τ`, the two-form `d λ₀` is nondegenerate at every point `(φ, r)` of
`S × ℝ` with `r ≠ 0` and `π k r² ≠ 1` over whose base point `τ` is nondegenerate. -/
theorem nondegenerate_bilinFormAt_mextDerivₗ_spherePrimitive (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ)
    {φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)} {r : ℝ}
    (hr : r ≠ 0) (hrk : π * k * r ^ 2 ≠ 1)
    (hτ : (τ.bilinFormAt (projContMDiffMap ∞ Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)
      IB (𝓡 1) φ)).Nondegenerate) :
    ((mextDerivₗ _ 1 (spherePrimitive k hα)).bilinFormAt (φ, r)).Nondegenerate := by
  set p := projContMDiffMap ∞ Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1)
  -- the fundamental vector field `X` at `φ`, vertical and with `A_S(X) = 1`
  set X := rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator φ
  have hAX :=
    (isCircleConnectionForm_sphereConnectionForm (k := k) hα).apply_rightFundamentalVectorField φ
  have hpX : mfderiv (IB.prod (𝓡 1)) IB p φ X = 0 := by
    rw [ManifoldTotalSpace.coe_projContMDiffMap,
      PrincipalBundle.mfderiv_proj_rightFundamentalVectorField]
  have hc : 1 - π * k * r ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hrk)
  rw [LinearMap.BilinForm.Nondegenerate,
    LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      (SmoothForm.isAlt_bilinFormAt _ (φ, r)).isRefl]
  intro v hv
  simp only [SmoothForm.bilinFormAt_apply, eval₂_mextDerivₗ_spherePrimitive hk hα hcurv] at hv
  -- Pairing with `(X, 0)` shows `v.2 = 0`.
  have h2 : v.2 = 0 := by
    have h := hv ((X, 0) : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (φ, r))
    dsimp only at h
    rw [hAX, hpX, ← SmoothForm.bilinFormAt_apply, map_zero, mul_one, zero_mul, sub_zero,
      mul_zero, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hr
  -- Pairing with `(u, 0)` shows that `v.1` is vertical, since `dp` is onto and `τ` nondegenerate.
  have h1 : mfderiv (IB.prod (𝓡 1)) IB p φ v.1 = 0 := by
    refine hτ.1 _ fun z ↦ ?_
    obtain ⟨u, rfl⟩ := (ManifoldTotalSpace.isSubmersion_projContMDiffMap ∞ Circle
      (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1)).surjective_mfderiv (by simp) φ z
    have h := hv ((u, 0) : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (φ, r))
    dsimp only at h
    rw [h2, zero_mul, zero_mul, sub_self, mul_zero, zero_add] at h
    rw [SmoothForm.bilinFormAt_apply]
    exact (mul_eq_zero.1 h).resolve_left hc
  -- So `v.1 = a X`, and pairing with `(0, 1)` shows `a = 0`.
  obtain ⟨a, ha⟩ := exists_eq_smul_rightFundamentalVectorField_of_mfderiv_proj_eq_zero (n := ∞)
    circleLieGenerator_ne_zero h1
  have ha0 : a = 0 := by
    have h := hv ((0, 1) : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (φ, r))
    dsimp only at h
    rw [h2, h1, ← SmoothForm.bilinFormAt_apply, map_zero, ha,
      ContinuousAlternatingMap.vecCons_smul, hAX] at h
    simpa [hr] using h
  -- The tangent space of `S × ℝ` is the product of those of `S` and `ℝ`, with the zero of the
  -- product, only by definition.
  exact Prod.ext (ha.trans (by rw [ha0, zero_smul]; rfl)) h2

/-- **The model form is nondegenerate off the zero section and the critical radius.** For
`k ≠ 0`, a circle connection form `α` on `Q` and a two-form `τ` on `B` with
`k F_α = -(2 π k) τ`, the model form `modelForm k τ _` is nondegenerate at every nonzero vector
`v` of `PowerBundle Q k` with `π k ‖v‖² ≠ 1` over whose base point `τ` is nondegenerate. This
holds in particular inside the disc bundle `π k ‖v‖² < 1`. -/
theorem nondegenerate_bilinFormAt_modelForm_of_snd_ne_zero (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {τ : SmoothForm IB B ℝ 2}
    (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ)
    {v : TotalSpace (PowerModel k) (PowerBundle Q k)} (hv : v.snd ≠ 0)
    (hvk : π * k * ‖v.snd‖ ^ 2 ≠ 1) (hτ : (τ.bilinFormAt v.proj).Nondegenerate) :
    ((modelForm k τ (isConnectionForm_mapCoeff_iff.2 hα)).bilinFormAt
      (ManifoldTotalSpace.homeomorph _ _ v)).Nondegenerate := by
  set Φ := Bundle.sphereScalePartialDiffeomorph (PowerModel k) (PowerBundle Q k) IB ∞
  have hvt : v ∈ Φ.target := by simpa [Φ, mem_zeroSectionCompl] using hv
  -- the polar coordinates `(φ, r)` of `v`, with `r = ‖v‖`
  set p := Φ.toPartialEquiv.symm v
  have hpv : Bundle.sphereScale p = v :=
    (congrFun (Bundle.coe_sphereScalePartialDiffeomorph _ _ IB ∞) p).symm.trans (Φ.right_inv hvt)
  have hp1 : projContMDiffMap ∞ Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) IB (𝓡 1) p.1 =
      v.proj := by
    simp [p, Φ]
  have hp2 : p.2 = ‖v.snd‖ := by simp [p, Φ]
  -- The polar coordinates followed by `homeomorph` are a local diffeomorphism at `p`.
  have hloc : IsLocalDiffeomorphAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun q : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦
        ManifoldTotalSpace.homeomorph _ _ (Bundle.sphereScale q)) p := by
    convert IsLocalDiffeomorphAt.comp
      (hg := (ManifoldTotalSpace.homeomorphDiffeomorph ∞ IB _ _).isLocalDiffeomorph _)
      (hf := PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ (Φ.map_target hvt)) using 1
    funext q
    simp [Φ]
  have hinv := hloc.isInvertible_mfderiv (by simp)
  -- So nondegeneracy at `v` is that of the pull-back `d λ₀` at `p`.
  have key := SmoothTwoForm.nondegenerate_bilinFormAt_mpullback_iff
    (p := fun q : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ ↦
      ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k) (Bundle.sphereScale q))
    ((ManifoldTotalSpace.contMDiff_homeomorph ∞ _ _ IB).comp (Bundle.contMDiff_sphereScale IB ∞))
    (modelForm k τ (isConnectionForm_mapCoeff_iff.2 hα)) ⟨hinv.injective, hinv.surjective⟩
  rw [mpullback_sphereScale_modelForm_eq_mextDerivₗ_spherePrimitive hk hα hcurv, hpv] at key
  exact key.1 (nondegenerate_bilinFormAt_mextDerivₗ_spherePrimitive hk hα hcurv
    (hp2 ▸ norm_ne_zero_iff.2 hv) (hp2 ▸ hvk) (hp1 ▸ hτ))

/-- **The model form is symplectic on the disc bundle of area `1/k`.** For `k ≠ 0`, a circle
connection form `α` on `Q` and a symplectic form `τ` on `B` with `k F_α = -(2 π k) τ`, the model
form `modelForm k τ _` restricts to a symplectic form on the open set `discBundleOpens Q k` of
the points `v` of `PowerBundle Q k` with `π k ‖v‖² < 1`. -/
theorem isSymplectic_mpullback_subtypeVal_modelForm (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {τ : SmoothForm IB B ℝ 2} (hτ : SmoothTwoForm.IsSymplectic τ)
    (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ) :
    SmoothTwoForm.IsSymplectic
      (SmoothForm.mpullback (Subtype.val : discBundleOpens Q k → _) contMDiff_subtypeVal
        (modelForm k τ (isConnectionForm_mapCoeff_iff.2 hα))) := by
  refine (isClosed_modelForm hτ.isClosed _).isSymplectic_mpullback_subtypeVal fun x hx ↦ ?_
  obtain ⟨v, rfl⟩ := (ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).surjective x
  rw [homeomorph_mem_discBundleOpens] at hx
  have hτv := hτ.isNondegenerate.nondegenerate_bilinFormAt v.proj
  by_cases hv : v.snd = 0
  · -- `v` is the point `0_b` of the zero section.
    obtain ⟨b, w⟩ := v
    obtain rfl : w = 0 := hv
    have h := nondegenerate_bilinFormAt_modelForm_zeroSection (k := k)
      (isConnectionForm_mapCoeff_iff.2 hα) hτv
    -- `Bundle.zeroSection _ _ b` is `⟨b, 0⟩` by definition.
    rwa [ManifoldTotalSpace.zeroSection_def] at h
  · exact nondegenerate_bilinFormAt_modelForm_of_snd_ne_zero hk hα hcurv hv hx.ne hτv

/-- **The zero section is a symplectic submanifold of the disc bundle.** For `k ≠ 0`, a circle
connection form `α` on `Q` and a symplectic form `τ` on `B` with `k F_α = -(2 π k) τ`, the zero
section `discBundleZeroSection IB Q k` has symplectic tangent images for the restriction of the
model form `modelForm k τ _` to the disc bundle of area `1/k`. -/
theorem hasSymplecticTangentImages_discBundleZeroSection (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {τ : SmoothForm IB B ℝ 2} (hτ : SmoothTwoForm.IsSymplectic τ)
    (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ) :
    SmoothTwoForm.IsNondegenerate.HasSymplecticTangentImages IB
      (isSymplectic_mpullback_subtypeVal_modelForm hk hα hτ hcurv).isNondegenerate
      (discBundleZeroSection IB Q k) :=
  ((SmoothTwoForm.IsNondegenerate.isNondegenerate_mpullback_iff
    (discBundleZeroSection IB Q k).contMDiff).1 (by simpa using hτ.isNondegenerate)).1

end Polar

/-! ### The normal bundle of the zero section of the disc bundle -/

section NormalBundle

open Real

/-- Followed by the inclusion of the disc bundle into the total space of `PowerBundle Q k`, the
zero section `discBundleZeroSection IB Q k` is the zero section `Bundle.zeroSectionEmbedding`. -/
theorem homeomorph_symm_comp_discBundleZeroSection :
    ((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm ∘ Subtype.val) ∘
        discBundleZeroSection IB Q k =
      Bundle.zeroSectionEmbedding IB (PowerModel k) (PowerBundle Q k) (n := ∞) (by simp) := by
  funext b
  simp [Bundle.coe_zeroSectionEmbedding, ManifoldTotalSpace.zeroSection_def]

variable (IB Q k) in
/-- **The normal bundle of the zero section of the disc bundle is the line bundle.** The
isomorphism from the normal space at `b` of the zero section `discBundleZeroSection IB Q k` of the
disc bundle onto the fibre of `PowerBundle Q k` over `b`: the derivative of the inclusion of the
disc bundle into the total space (`TauCeti.SmoothEmbedding.normalSpaceEquivOfComp`), followed by
the identification `SymplecticGeometry.Bundle.normalSpaceZeroSectionEquiv` of the normal spaces of
the zero section of a vector bundle with its fibres. -/
def discBundleZeroSectionNormalEquiv (b : B) :
    (discBundleZeroSection IB Q k).isImmersion.NormalSpace b ENat.coe_top_ne_zero ≃L[ℝ]
      PowerBundle Q k b :=
  ((discBundleZeroSection IB Q k).normalSpaceEquivOfComp
      (Bundle.zeroSectionEmbedding IB (PowerModel k) (PowerBundle Q k) (by simp))
      ENat.coe_top_ne_zero ENat.coe_top_ne_zero
      homeomorph_symm_comp_discBundleZeroSection b
      (ManifoldTotalSpace.isInvertible_mfderiv_homeomorph_symm_comp_subtypeVal _)).trans
    (Bundle.normalSpaceZeroSectionEquiv IB (PowerModel k) (PowerBundle Q k) (by simp) b)

/-- `discBundleZeroSectionNormalEquiv` is the composite of the two identifications. -/
theorem discBundleZeroSectionNormalEquiv_def (b : B) :
    discBundleZeroSectionNormalEquiv IB Q k b =
      ((discBundleZeroSection IB Q k).normalSpaceEquivOfComp
          (Bundle.zeroSectionEmbedding IB (PowerModel k) (PowerBundle Q k) (by simp))
          ENat.coe_top_ne_zero ENat.coe_top_ne_zero
          homeomorph_symm_comp_discBundleZeroSection b
          (ManifoldTotalSpace.isInvertible_mfderiv_homeomorph_symm_comp_subtypeVal _)).trans
        (Bundle.normalSpaceZeroSectionEquiv IB (PowerModel k) (PowerBundle Q k) (by simp) b) :=
  (rfl)

/-- `discBundleZeroSectionNormalEquiv` sends the normal class of a tangent vector `w` at `0_b` to
the vertical part of `w`, read in the total space of `PowerBundle Q k`. -/
theorem discBundleZeroSectionNormalEquiv_normalClass (b : B)
    (w : TangentSpace (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleZeroSection IB Q k b)) :
    discBundleZeroSectionNormalEquiv IB Q k b
        ((discBundleZeroSection IB Q k).isImmersion.normalClass b ENat.coe_top_ne_zero w) =
      TauCeti.Bundle.zeroSectionVerticalPart IB (PowerModel k) (PowerBundle Q k) b
        (mfderiv (IB.prod 𝓘(ℝ, PowerModel k)) (IB.prod 𝓘(ℝ, PowerModel k))
          (ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm
          (discBundleZeroSection IB Q k b) w) := by
  rw [discBundleZeroSectionNormalEquiv_def, ContinuousLinearEquiv.trans_apply,
    SmoothEmbedding.normalSpaceEquivOfComp_apply, SmoothEmbedding.normalMap_normalClass]
  refine (Bundle.normalSpaceZeroSectionEquiv_normalClass _ b _).trans (congrArg _ ?_)
  rw [tangentSpaceCast_apply,
    mfderiv_comp_apply _ ((ManifoldTotalSpace.contMDiff_homeomorph_symm (IB := IB) ∞
      (PowerModel k) (PowerBundle Q k) _).mdifferentiableAt (by simp))
      (contMDiff_subtypeVal.mdifferentiableAt (n := 1) (by simp)),
    TauCeti.Manifold.mfderiv_subtype_val_apply]

/-- Let `γ` be a map from a normed space into the total space of `PowerBundle Q k` which near `0`,
read in the total space, is `z ↦ L z` in the fibre over `b` for a continuous linear map `L`. Then
`discBundleZeroSectionNormalEquiv` sends the normal class of the derivative of `γ` at `0` on `z`
to `L z`. -/
theorem discBundleZeroSectionNormalEquiv_normalClass_mfderiv {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {b : B} {L : P →L[ℝ] PowerBundle Q k b}
    {γ : P → ManifoldTotalSpace (PowerModel k) (PowerBundle Q k)}
    (hL : (ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm ∘ γ =ᶠ[nhds 0]
      fun z ↦ TotalSpace.mk' (PowerModel k) b (L z)) (z : P) :
    discBundleZeroSectionNormalEquiv IB Q k b
        ((discBundleZeroSection IB Q k).isImmersion.normalClass b ENat.coe_top_ne_zero
          (mfderiv 𝓘(ℝ, P) (IB.prod 𝓘(ℝ, PowerModel k)) γ 0 z)) = L z := by
  set e := ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)
  -- `γ` passes through the point `0_b` of the zero section at `0`.
  have h0 : γ 0 = discBundleZeroSection IB Q k b :=
    e.symm.injective (hL.self_of_nhds.trans (by
      simp [e, ManifoldTotalSpace.zeroSection_def, Bundle.zeroSection]))
  -- Near `0`, `γ` is `e` composed with the fibre-linear map, so it is differentiable at `0`.
  have hγ : MDifferentiableAt 𝓘(ℝ, P) (IB.prod 𝓘(ℝ, PowerModel k)) γ 0 := by
    refine (((ManifoldTotalSpace.contMDiff_homeomorph (IB := IB) ∞ (PowerModel k)
      (PowerBundle Q k) _).mdifferentiableAt (by simp)).comp (0 : P)
      (Bundle.hasMFDerivAt_totalSpaceMk_comp (IB := IB) b L 0).mdifferentiableAt
      ).congr_of_eventuallyEq ?_
    filter_upwards [hL] with z hz
    simp only [Function.comp_apply] at hz ⊢
    rw [← hz]; exact (e.apply_symm_apply _).symm
  exact (discBundleZeroSectionNormalEquiv_normalClass b _).trans ((congrArg _
    ((mfderiv_comp_apply_of_eq 0 ((ManifoldTotalSpace.contMDiff_homeomorph_symm (IB := IB) ∞
      (PowerModel k) (PowerBundle Q k) _).mdifferentiableAt (by simp)) hγ h0 z).symm.trans
      (hL.mfderiv_apply_eq z))).trans
    (TauCeti.Bundle.zeroSectionVerticalPart_mfderiv_totalSpaceMk_comp (IB := IB) b L z))

/-- The inverse of `discBundleZeroSectionNormalEquiv` sends the class `[p, z]` of the fibre over
`b` to the normal class of the velocity at `0`, along `z`, of the fibre inclusion `z' ↦ [p, z']`
through `p`. -/
theorem discBundleZeroSectionNormalEquiv_symm_mk {b : B} (p : Q b) (z : PowerModel k) :
    (discBundleZeroSectionNormalEquiv IB Q k b).symm (AssociatedBundle.mk Circle p z) =
      (discBundleZeroSection IB Q k).isImmersion.normalClass b ENat.coe_top_ne_zero
        (mfderiv 𝓘(ℝ, PowerModel k) (IB.prod 𝓘(ℝ, PowerModel k))
          (fun z' ↦ AssociatedBundle.chartedMk Circle (PowerModel k) Q
            (ManifoldTotalSpace.homeomorph Circle Q ⟨b, p⟩, z')) 0 z) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, discBundleZeroSectionNormalEquiv_normalClass_mfderiv
    (L := (AssociatedBundle.mkContinuousLinearEquiv ℝ Circle (F := PowerModel k)
      p).toContinuousLinearMap) (.of_eq (funext fun z' ↦ by simp))]
  exact (AssociatedBundle.mkContinuousLinearEquiv_apply (𝕜 := ℝ) _ _).symm


variable (IB Q k) in
/-- The isomorphisms `discBundleZeroSectionNormalEquiv` form a smooth map from the total space of
the normal bundle of `discBundleZeroSection IB Q k`, with Tau Ceti's bundle structure
`TauCeti.SmoothEmbedding.normalSpaceFiberBundle` of model fibre `P₀`, to that of
`PowerBundle Q k`. -/
theorem contMDiff_discBundleZeroSectionNormalEquiv {P₀ : Type*} [NormedAddCommGroup P₀]
    [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
    (hP₀ : Module.finrank ℝ P₀ = Module.finrank ℝ (EB × PowerModel k) - Module.finrank ℝ EB) :
    letI := (discBundleZeroSection IB Q k).normalSpaceFiberBundle ENat.coe_top_ne_zero hP₀
    ContMDiff (IB.prod 𝓘(ℝ, P₀)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun p : TotalSpace P₀ (fun b ↦
          (discBundleZeroSection IB Q k).isImmersion.NormalSpace b ENat.coe_top_ne_zero) ↦
        TotalSpace.mk' (PowerModel k) (E := PowerBundle Q k) p.proj
          (discBundleZeroSectionNormalEquiv IB Q k p.proj p.snd)) := by
  have hdim : Module.finrank ℝ (PowerModel k) =
      Module.finrank ℝ (EB × PowerModel k) - Module.finrank ℝ EB := by
    rw [Module.finrank_prod, Nat.add_sub_cancel_left]
  let := (discBundleZeroSection IB Q k).normalSpaceFiberBundle ENat.coe_top_ne_zero hP₀
  let := (Bundle.zeroSectionEmbedding IB (PowerModel k) (PowerBundle Q k) (n := ∞)
    (by simp)).normalSpaceFiberBundle ENat.coe_top_ne_zero hdim
  let Ψ := (discBundleZeroSection IB Q k).normalBundleDiffeomorphOfComp
    (Bundle.zeroSectionEmbedding IB (PowerModel k) (PowerBundle Q k) (by simp))
    ENat.coe_top_ne_zero ENat.coe_top_ne_zero
    (fun b ↦ ManifoldTotalSpace.isInvertible_mfderiv_homeomorph_symm_comp_subtypeVal _)
    homeomorph_symm_comp_discBundleZeroSection (r := ∞) (by simp) (by simp) hP₀ hdim
    (ContMDiff.comp (ManifoldTotalSpace.contMDiff_homeomorph_symm (∞ + 1) (PowerModel k)
      (PowerBundle Q k) IB) contMDiff_subtypeVal)
  have h₂ := Bundle.contMDiff_normalSpaceZeroSectionEquiv (IB := IB) (F := PowerModel k)
    (V := PowerBundle Q k) (by simp) hdim
  exact (h₂.comp Ψ.contMDiff).congr fun p ↦ by
    -- Stated for `Ψ p` so that `rw` sees this file's instances, not the `haveI`s of Tau Ceti's.
    have hΨ : Ψ p = _ := SmoothEmbedding.normalBundleDiffeomorphOfComp_apply ..
    rw [Function.comp_apply, hΨ]
    simp only [discBundleZeroSectionNormalEquiv_def,
      TauCeti.SmoothEmbedding.normalSpaceEquivOfComp_apply, ContinuousLinearEquiv.trans_apply]


/-- At a point `(q, 0)`, the model form pairs the image of a horizontal vector `(u, 0)` under the
quotient map with that of a vertical vector `(0, z)` to zero. -/
private theorem eval₂_modelForm_chartedMk_inl_inr (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (q : ManifoldTotalSpace Circle Q)
    (u : TangentSpace (IB.prod (𝓡 1)) q) (z : PowerModel k) :
    (modelForm k τ hA).eval₂ (AssociatedBundle.chartedMk Circle (PowerModel k) Q (q, 0))
      (mfderiv (IB.prod (𝓡 1)) (IB.prod 𝓘(ℝ, PowerModel k))
        (fun x ↦ AssociatedBundle.chartedMk Circle (PowerModel k) Q (x, 0)) q u)
      (mfderiv 𝓘(ℝ, PowerModel k) (IB.prod 𝓘(ℝ, PowerModel k))
        (fun z' ↦ AssociatedBundle.chartedMk Circle (PowerModel k) Q (q, z')) 0 z) = 0 := by
  have hF : ContMDiff ((IB.prod (𝓡 1)).prod 𝓘(ℝ, PowerModel k)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (AssociatedBundle.chartedMk Circle (PowerModel k) Q) :=
    AssociatedBundle.contMDiff_chartedMk ∞ IB (𝓡 1) _
  have hd (v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ, PowerModel k)) (q, (0 : PowerModel k))) :=
    mfderiv_prod_eq_add_apply (v := v) (hF.mdifferentiableAt (x := (q, 0)) (by simp))
  set a : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ, PowerModel k)) (q, (0 : PowerModel k)) :=
    (u, 0) with ha
  set c : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ, PowerModel k)) (q, (0 : PowerModel k)) :=
    (0, z) with hc
  have h := bilinFormAt_mpullback_chartedMk_modelForm_zero τ hA q a c
  rw [SmoothForm.bilinFormAt_mpullback, LinearMap.BilinForm.comp_apply] at h
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [hd, hd] at h
  simp only [ha, hc] at h
  erw [ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero,
    add_zero, zero_add, LinearMap.map_zero₂, LinearMap.map_zero, add_zero,
    SmoothForm.bilinFormAt_apply] at h
  exact h

/-- At the point `0_b`, the restriction of the model form to the disc bundle pairs a tangent
vector of the zero section with a vertical vector to zero. -/
private theorem eval₂_mpullback_modelForm_tangent_vertical (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (q : ManifoldTotalSpace Circle Q) {b : B}
    (hb : projContMDiffMap ∞ Circle Q IB (𝓡 1) q = b) (u₀ : TangentSpace IB b) (z : PowerModel k) :
    (SmoothForm.mpullback (Subtype.val : discBundleOpens Q k → _) contMDiff_subtypeVal
        (modelForm k τ hA)).eval₂ (discBundleZeroSection IB Q k b)
      (mfderiv IB (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleZeroSection IB Q k) b u₀)
      (mfderiv 𝓘(ℝ, PowerModel k) (IB.prod 𝓘(ℝ, PowerModel k))
        (fun z' ↦ AssociatedBundle.chartedMk Circle (PowerModel k) Q (q, z')) 0 z) = 0 := by
  subst hb
  have hπ := isSubmersion_projContMDiffMap ∞ Circle Q IB (𝓡 1)
  obtain ⟨u, rfl⟩ := hπ.surjective_mfderiv (x := q) (by simp) u₀
  have hzs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, PowerModel k))
      (ManifoldTotalSpace.zeroSection (PowerModel k) (PowerBundle Q k))
      (projContMDiffMap ∞ Circle Q IB (𝓡 1) q) :=
    (ManifoldTotalSpace.contMDiff_zeroSection _ _ ℝ IB (n := ∞)).mdifferentiableAt (by simp)
  have hs : (fun x ↦ AssociatedBundle.chartedMk Circle (PowerModel k) Q (x, (0 : PowerModel k))) =
      ManifoldTotalSpace.zeroSection (PowerModel k) (PowerBundle Q k) ∘
        projContMDiffMap ∞ Circle Q IB (𝓡 1) :=
    AssociatedBundle.zeroSection_comp_projContMDiffMap.symm
  -- The tangent vector of the zero section is the image of the horizontal vector `(u, 0)`.
  have ht : mfderiv IB (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleZeroSection IB Q k)
      (projContMDiffMap ∞ Circle Q IB (𝓡 1) q)
      (mfderiv (IB.prod (𝓡 1)) IB (projContMDiffMap ∞ Circle Q IB (𝓡 1)) q u) =
      mfderiv (IB.prod (𝓡 1)) (IB.prod 𝓘(ℝ, PowerModel k))
        (fun x ↦ AssociatedBundle.chartedMk Circle (PowerModel k) Q (x, 0)) q u := by
    refine (TauCeti.Manifold.mfderiv_subtype_val_comp_apply _).symm.trans ?_
    rw [val_comp_discBundleZeroSection, hs]
    exact (mfderiv_comp_apply q hzs (hπ.contMDiff.mdifferentiableAt (by simp)) u).symm
  refine (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans ?_
  erw [TauCeti.Manifold.mfderiv_subtype_val_apply, TauCeti.Manifold.mfderiv_subtype_val_apply, ht]
  have hy : AssociatedBundle.chartedMk Circle (PowerModel k) Q (q, 0) =
      discBundleZeroSection IB Q k (projContMDiffMap ∞ Circle Q IB (𝓡 1) q) := by
    rw [val_discBundleZeroSection_apply]
    exact congrFun hs q
  generalize (discBundleZeroSection IB Q k (projContMDiffMap ∞ Circle Q IB (𝓡 1) q)).val = y
    at hy
  subst hy
  exact eval₂_modelForm_chartedMk_inl_inr τ hA q u z

/-- At the point `0_b`, the restriction of the model form to the disc bundle is the area form on
vertical vectors. -/
private theorem eval₂_mpullback_modelForm_vertical_vertical (τ : SmoothForm IB B ℝ 2)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) {b : B} (p : Q b) (z z' : PowerModel k) :
    (SmoothForm.mpullback (Subtype.val : discBundleOpens Q k → _) contMDiff_subtypeVal
        (modelForm k τ hA)).eval₂ (discBundleZeroSection IB Q k b)
      (mfderiv 𝓘(ℝ, PowerModel k) (IB.prod 𝓘(ℝ, PowerModel k))
        (fun z' ↦ AssociatedBundle.chartedMk Circle (PowerModel k) Q
          (ManifoldTotalSpace.homeomorph Circle Q ⟨b, p⟩, z')) 0 z)
      (mfderiv 𝓘(ℝ, PowerModel k) (IB.prod 𝓘(ℝ, PowerModel k))
        (fun z' ↦ AssociatedBundle.chartedMk Circle (PowerModel k) Q
          (ManifoldTotalSpace.homeomorph Circle Q ⟨b, p⟩, z')) 0 z') =
      (PowerModel.areaForm k).eval₂ 0 z z' := by
  set q := ManifoldTotalSpace.homeomorph Circle Q ⟨b, p⟩
  refine (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans ?_
  refine (congrArg₂ (SmoothBundleForm.eval₂ (modelForm k τ hA) _)
    (TauCeti.Manifold.mfderiv_subtype_val_apply _ _)
    (TauCeti.Manifold.mfderiv_subtype_val_apply _ _)).trans ?_
  have hy : AssociatedBundle.chartedMk Circle (PowerModel k) Q (q, 0) =
      discBundleZeroSection IB Q k b := by
    simp [q, ManifoldTotalSpace.zeroSection_def, AssociatedBundle.mk_zero, Bundle.zeroSection]
  generalize (discBundleZeroSection IB Q k b).val = y at hy
  subst hy
  exact (SmoothForm.eval₂_mpullback _ (AssociatedBundle.contMDiff_chartedMk_right ∞ IB (𝓡 1) _ q)
    (modelForm k τ hA) 0 z z').symm.trans (by rw [mpullback_fiber_modelForm])


variable {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) ℝ 1}

/-- **The normal symplectic form of the zero section of the disc bundle is the area form.** For
`k ≠ 0`, a circle connection form `α` on `Q` and a symplectic form `τ` on `B` with
`k F_α = -(2 π k) τ`, the normal symplectic form at `b` of the zero section
`discBundleZeroSection IB Q k`, for the restriction of the model form to the disc bundle, pairs the
normal vectors that `discBundleZeroSectionNormalEquiv` sends to `[p, z]` and `[p, z']` to the area
form `σ(z, z')` of the model fibre, for every `p` in the fibre of `Q` over `b`. -/
theorem symplecticNormalForm_discBundleZeroSection_symm_mk (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {τ : SmoothForm IB B ℝ 2} (hτ : SmoothTwoForm.IsSymplectic τ)
    (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ) {b : B} (p : Q b)
    (z z' : PowerModel k) :
    (discBundleZeroSection IB Q k).symplecticNormalForm
        (hasSymplecticTangentImages_discBundleZeroSection hk hα hτ hcurv) b ENat.coe_top_ne_zero
        ((discBundleZeroSectionNormalEquiv IB Q k b).symm (AssociatedBundle.mk Circle p z))
        ((discBundleZeroSectionNormalEquiv IB Q k b).symm (AssociatedBundle.mk Circle p z')) =
      (PowerModel.areaForm k).eval₂ 0 z z' := by
  rw [discBundleZeroSectionNormalEquiv_symm_mk, discBundleZeroSectionNormalEquiv_symm_mk]
  refine ((discBundleZeroSection IB Q k).symplecticNormalForm_normalClass_normalClass _ b _ _
    ((SmoothEmbedding.symplecticNormalSpace_def _ _ b _).ge
      (SymplecticForm.mem_orthogonal_iff.2 fun t ht ↦ ?_))).trans
      (eval₂_mpullback_modelForm_vertical_vertical τ _ p z z')
  obtain ⟨u₀, rfl⟩ := ht
  exact (SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply _ _ _ _).trans
    (eval₂_mpullback_modelForm_tangent_vertical τ _ _ (by simp) u₀ z')

/-- **The normal symplectic form of the zero section of the disc bundle is positive on complex
lines.** Under the hypotheses of `symplecticNormalForm_discBundleZeroSection_symm_mk`, for every
nonzero `ℓ` in the fibre of `PowerBundle Q k` over `b`, the normal symplectic form at `b` is
positive on the normal vectors that `discBundleZeroSectionNormalEquiv` sends to `ℓ` and `i • ℓ`. -/
theorem symplecticNormalForm_discBundleZeroSection_symm_pos (hk : k ≠ 0)
    (hα : IsCircleConnectionForm α) {τ : SmoothForm IB B ℝ 2} (hτ : SmoothTwoForm.IsSymplectic τ)
    (hcurv : (k : ℝ) • hα.curvature = -(2 * π * k) • τ) {b : B} {ℓ : PowerBundle Q k b}
    (hℓ : ℓ ≠ 0) :
    0 < (discBundleZeroSection IB Q k).symplecticNormalForm
        (hasSymplecticTangentImages_discBundleZeroSection hk hα hτ hcurv) b ENat.coe_top_ne_zero
        ((discBundleZeroSectionNormalEquiv IB Q k b).symm ℓ)
        ((discBundleZeroSectionNormalEquiv IB Q k b).symm (Complex.I • ℓ)) := by
  obtain ⟨p⟩ : Nonempty (Q b) := inferInstance
  obtain ⟨w, rfl⟩ := (frameEquiv (k := k) p).symm.surjective ℓ
  have hz : (PowerModel.toComplex.symm w : PowerModel k) ≠ 0 := by
    simpa using fun hw : w = 0 ↦ hℓ (by rw [hw, map_zero])
  rw [frameEquiv_symm_apply]
  generalize PowerModel.toComplex.symm w = z at hz ⊢
  rw [← AssociatedBundle.mk_smul_scalar,
    symplecticNormalForm_discBundleZeroSection_symm_mk hk hα hτ hcurv]
  rw [PowerModel.areaForm_def]
  erw [SymplecticForm.fromTangentSpace_constSmooth_apply, NormedSpace.fromTangentSpace_apply,
    NormedSpace.fromTangentSpace_apply, ← AlmostComplexStructure.ofComplexModule_apply]
  exact ((SymplecticForm.compatible_iff _ _).1 imInnerSymplecticForm_compatible).2 z hz


end NormalBundle

end PowerBundle

end SymplecticGeometry

end
