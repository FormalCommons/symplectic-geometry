/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Topology.VectorBundle.Associated.Pullback
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import SymplecticGeometry.Data.ENat.Basic
public import SymplecticGeometry.Topology.FiberBundle.Circle
import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.UnitVectors
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import SymplecticGeometry.Topology.VectorBundle.Associated.Pullback
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.Pullback.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Normal bundles identified with the restriction of a power bundle

Let `P → M` be a smooth principal `Circle`-bundle, `k` an integer and `ι : Z → M` a smooth
embedding of codimension `dim (PowerModel k)`, with a family `N` of continuous linear equivalences
from the normal spaces of `ι` (with Tau Ceti's vector bundle structure
`TauCeti.SmoothEmbedding.normalSpaceFiberBundle`) onto the fibres of `PowerBundle P k`, whose
inverses form a smooth map of total spaces. The typical case is the zero set of a section of
`PowerBundle P k` transverse to the zero section, with
`SymplecticGeometry.normalSpaceEquivOfTransverseSection`, or with
`SymplecticGeometry.normalSpaceEquivOfNormDbarLt` for a section whose derivative is dominated by
its complex-linear part. The normal bundle of `Z` is then identified with the line bundle
`PowerBundle (ι *ᵖ P) k` over `Z`: at `z`, Tau Ceti's pull-back comparison
`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv` identifies the fibre of
`PowerBundle (ι *ᵖ P) k` with that of `PowerBundle P k` at `ι z`, which the inverse of `N z`
sends onto the normal space. Both maps are smooth on total spaces, so together they form a
diffeomorphism of total spaces over the identity of `Z`, built with Tau Ceti's
`TauCeti.bundleDiffeomorph`.

Composed with the diffeomorphism `SymplecticGeometry.Bundle.circleBundleDiffeomorph` of the
unitary frames of `PowerBundle (ι *ᵖ P) k` with its unit vectors and with the inclusion of the
unit vectors in the total space, it gives a smooth embedding of the frames into the total space
of the normal bundle. Its image is the set of normal vectors that `N` sends to vectors of norm
one, that is, the unit normal circle bundle of `Z` for the fibre metric carried along `N`. The
normal spaces carry their quotient topology and no fibre inner product instances, so this circle
bundle is described as the image of an embedding rather than as a manifold of its own.

## Main declarations

* `SymplecticGeometry.powerBundleDiffeomorphNormalSpace`: the diffeomorphism of the total space
  of `PowerBundle (ι *ᵖ P) k` with that of the normal bundle of `Z`.
* `SymplecticGeometry.unitFrameToNormalSpace`: the map of the unitary frames of
  `PowerBundle (ι *ᵖ P) k` to the normal bundle of `Z`, a frame `φ` going to the image of `φ 1`.
* `SymplecticGeometry.isSmoothEmbedding_unitFrameToNormalSpace`,
  `SymplecticGeometry.range_unitFrameToNormalSpace`,
  `SymplecticGeometry.proj_unitFrameToNormalSpace`: it is a smooth embedding over the identity
  of `Z`, onto the normal vectors sent to vectors of norm one by `N`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Theorem 2
-/

public section

open scoped Manifold ContDiff
open Function Module Set TauCeti TauCeti.OrthonormalFrameBundle Bundle Manifold

namespace SymplecticGeometry

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

variable {E H : Type*} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace E' Z] [IsManifold 𝓘(ℝ, E') ∞ Z] {k : ℤ}
  (ι : SmoothEmbedding 𝓘(ℝ, E') I ∞ Z M)
  (hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E)
  (N : ∀ z, ι.isImmersion.NormalSpace z ENat.coe_top_ne_zero ≃L[ℝ] PowerBundle P k (ι z))
  (hN : letI := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero (hdim :=
      Nat.eq_sub_of_add_eq' hE)
    ContMDiff (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) ∞
      fun w : TotalSpace (PowerModel k) ((ι : Z → M) *ᵖ (PowerBundle P k)) ↦
        TotalSpace.mk' (PowerModel k)
          (E := fun z ↦ ι.isImmersion.NormalSpace z ENat.coe_top_ne_zero)
          w.proj ((N w.proj).symm w.snd))

/-- **The line bundle over a submanifold as its normal bundle.** For a smooth embedding
`ι : Z → M` of codimension `dim (PowerModel k)` and a family `N` of continuous linear equivalences
of the normal spaces of `ι` with the fibres of `PowerBundle P k`, whose inverses form a smooth map
of total spaces, the diffeomorphism from the total space of `PowerBundle (ι *ᵖ P) k` onto that of
the normal bundle of `Z` (with Tau Ceti's `TauCeti.SmoothEmbedding.normalSpaceFiberBundle`), over
the identity of `Z`, whose map of fibres at `z` is the pull-back comparison
`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv` followed by the inverse of `N z`
(`SymplecticGeometry.powerBundleDiffeomorphNormalSpace_apply`). -/
noncomputable def powerBundleDiffeomorphNormalSpace :
    letI := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
      (Nat.eq_sub_of_add_eq' hE)
    TotalSpace (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ≃ₘ⟮
        𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k), 𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)⟯
      TotalSpace (PowerModel k) fun z ↦ ι.isImmersion.NormalSpace z ENat.coe_top_ne_zero :=
  letI := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
    (Nat.eq_sub_of_add_eq' hE)
  haveI := ι.normalSpaceVectorBundle (P := PowerModel k) ENat.coe_top_ne_zero
    (Nat.eq_sub_of_add_eq' hE)
  bundleDiffeomorph
    (fun z ↦ (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
      (F := PowerModel k) ℝ ι.toContMDiffMap z).trans (N z).symm)
    ((hN.comp (AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv
        (n := ∞) (IB' := 𝓘(ℝ, E')) (𝕜' := ℝ) (f := ι.toContMDiffMap))).congr fun p ↦
      congrArg (TotalSpace.mk' (PowerModel k) p.proj) (ContinuousLinearEquiv.trans_apply _ _ _))

omit [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] in
/-- `SymplecticGeometry.powerBundleDiffeomorphNormalSpace` sends a vector of the fibre of
`PowerBundle (ι *ᵖ P) k` at `z` to the inverse image under `N z` of its image under the
pull-back comparison. -/
theorem powerBundleDiffeomorphNormalSpace_apply
    (p : TotalSpace (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k)) :
    letI := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
      (Nat.eq_sub_of_add_eq' hE)
    powerBundleDiffeomorphNormalSpace ι hE N hN p =
      ⟨p.proj, (N p.proj).symm
        (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P) (F := PowerModel k)
          ℝ ι.toContMDiffMap p.proj p.snd)⟩ := by
  let := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
    (Nat.eq_sub_of_add_eq' hE)
  have := ι.normalSpaceVectorBundle (P := PowerModel k) ENat.coe_top_ne_zero
    (Nat.eq_sub_of_add_eq' hE)
  rw [powerBundleDiffeomorphNormalSpace, bundleDiffeomorph_apply]
  exact congrArg (TotalSpace.mk' (PowerModel k) p.proj) (ContinuousLinearEquiv.trans_apply _ _ _)

omit [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] in
/-- The inverse of `SymplecticGeometry.powerBundleDiffeomorphNormalSpace` sends a normal vector
at `z` to the inverse image, under the pull-back comparison, of its image under `N z`. -/
theorem powerBundleDiffeomorphNormalSpace_symm_apply
    (v : TotalSpace (PowerModel k) fun z ↦ ι.isImmersion.NormalSpace z ENat.coe_top_ne_zero) :
    letI := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
      (Nat.eq_sub_of_add_eq' hE)
    (powerBundleDiffeomorphNormalSpace ι hE N hN).symm v =
      ⟨v.proj, (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
        (F := PowerModel k) ℝ ι.toContMDiffMap v.proj).symm (N v.proj v.snd)⟩ := by
  let := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
    (Nat.eq_sub_of_add_eq' hE)
  have := ι.normalSpaceVectorBundle (P := PowerModel k) ENat.coe_top_ne_zero
    (Nat.eq_sub_of_add_eq' hE)
  rw [powerBundleDiffeomorphNormalSpace, bundleDiffeomorph_symm_apply]
  exact congrArg (TotalSpace.mk' (PowerModel k) v.proj)
    (ContinuousLinearEquiv.symm_trans_apply _ _ _)

omit [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] in
/-- `SymplecticGeometry.powerBundleDiffeomorphNormalSpace` lies over the identity of `Z`. -/
theorem proj_powerBundleDiffeomorphNormalSpace
    (p : TotalSpace (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k)) :
    letI := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
      (Nat.eq_sub_of_add_eq' hE)
    (powerBundleDiffeomorphNormalSpace ι hE N hN p).proj = p.proj := by
  let := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
    (Nat.eq_sub_of_add_eq' hE)
  rw [powerBundleDiffeomorphNormalSpace_apply]

/-- **The unitary frames of the line bundle over a submanifold as unit normal vectors.** For a
smooth embedding `ι : Z → M` and normal-space equivalences `N` as in
`SymplecticGeometry.powerBundleDiffeomorphNormalSpace`, the map from the unitary frames of
`PowerBundle (ι *ᵖ P) k` to the total space of the normal bundle of `Z` that sends a frame `φ` to
the image of its unit vector `φ 1` under that diffeomorphism
(`SymplecticGeometry.unitFrameToNormalSpace_homeomorph`). -/
noncomputable def unitFrameToNormalSpace :
    ManifoldTotalSpace Circle
        (Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ) →
      TotalSpace (PowerModel k) fun z ↦ ι.isImmersion.NormalSpace z ENat.coe_top_ne_zero :=
  letI := Bundle.UnitVectors.levelSetChartedSpace (F := PowerModel k)
    (V := PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) 𝓘(ℝ, E') (n := ∞) (by simp)
  fun p ↦ powerBundleDiffeomorphNormalSpace ι hE N hN
    (Bundle.circleBundleDiffeomorph 𝓘(ℝ, E') (n := ∞) (by simp) p).val

/-- `SymplecticGeometry.unitFrameToNormalSpace` sends a unitary frame `φ` at `z` to the image of
`φ 1` under `SymplecticGeometry.powerBundleDiffeomorphNormalSpace`. -/
theorem unitFrameToNormalSpace_homeomorph
    (p : TotalSpace Circle (Fiber ℂ (PowerModel k)
      (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ)) :
    unitFrameToNormalSpace ι hE N hN (ManifoldTotalSpace.homeomorph _ _ p) =
      powerBundleDiffeomorphNormalSpace ι hE N hN ⟨p.proj, p.snd.frame 1⟩ := by
  rw [unitFrameToNormalSpace, Bundle.coe_circleBundleDiffeomorph_homeomorph]

/-- `SymplecticGeometry.unitFrameToNormalSpace` lies over the identity of `Z`. -/
@[simp]
theorem proj_unitFrameToNormalSpace
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k)
      (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ)) :
    (unitFrameToNormalSpace ι hE N hN p).proj =
      ManifoldTotalSpace.proj Circle (Fiber ℂ (PowerModel k)
        (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ) p := by
  obtain ⟨q, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective p
  rw [unitFrameToNormalSpace_homeomorph, proj_powerBundleDiffeomorphNormalSpace,
    ManifoldTotalSpace.proj_homeomorph]

/-- **The unitary frames embed in the normal bundle.**
`SymplecticGeometry.unitFrameToNormalSpace` is a smooth embedding of the unitary frames of
`PowerBundle (ι *ᵖ P) k` in the total space of the normal bundle of `Z`. -/
theorem isSmoothEmbedding_unitFrameToNormalSpace :
    letI := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
      (Nat.eq_sub_of_add_eq' hE)
    IsSmoothEmbedding (𝓘(ℝ, E').prod (𝓡 1)) (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) ∞
      (unitFrameToNormalSpace ι hE N hN) := by
  let := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
    (Nat.eq_sub_of_add_eq' hE)
  let := ι.normalSpaceVectorBundle (P := PowerModel k) ENat.coe_top_ne_zero
    (Nat.eq_sub_of_add_eq' hE)
  have := ι.normalSpaceContMDiffVectorBundle (P := PowerModel k) (m := ∞) ENat.coe_top_ne_zero
    (by simp) (Nat.eq_sub_of_add_eq' hE)
  let V := PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k
  let := Bundle.UnitVectors.levelSetChartedSpace (F := PowerModel k) (V := V) 𝓘(ℝ, E') (n := ∞)
    (by simp)
  have := Bundle.UnitVectors.isManifold_levelSetChartedSpace (F := PowerModel k) (V := V) 𝓘(ℝ, E')
    (n := ∞) (by simp)
  let C := Bundle.circleBundleDiffeomorph 𝓘(ℝ, E') (F := PowerModel k) (V := V) (n := ∞)
    (by simp)
  have hj : unitFrameToNormalSpace ι hE N hN =
      powerBundleDiffeomorphNormalSpace ι hE N hN ∘ (fun p ↦ p.val) ∘ C :=
    funext fun p ↦ by rw [unitFrameToNormalSpace, comp_apply, comp_apply]
  rw [hj]
  exact isSmoothEmbedding_diffeomorph_comp (isSmoothEmbedding_comp_diffeomorph_of_boundaryless C
    (by simp) (Bundle.UnitVectors.isSmoothEmbedding_val_levelSetChartedSpace (F := PowerModel k)
      (V := V) 𝓘(ℝ, E') (n := ∞) (by simp))) (powerBundleDiffeomorphNormalSpace ι hE N hN)

/-- **The image of the unitary frames is the unit normal circle bundle.** The range of
`SymplecticGeometry.unitFrameToNormalSpace` is the set of normal vectors that `N` sends to vectors
of norm one. -/
theorem range_unitFrameToNormalSpace :
    range (unitFrameToNormalSpace ι hE N hN) = {v | ‖N v.proj v.snd‖ = 1} := by
  let := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
    (Nat.eq_sub_of_add_eq' hE)
  let V := PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k
  let := Bundle.UnitVectors.levelSetChartedSpace (F := PowerModel k) (V := V) 𝓘(ℝ, E') (n := ∞)
    (by simp)
  let C := Bundle.circleBundleDiffeomorph 𝓘(ℝ, E') (F := PowerModel k) (V := V) (n := ∞)
    (by simp)
  let B := powerBundleDiffeomorphNormalSpace ι hE N hN
  have hj (p) : unitFrameToNormalSpace ι hE N hN p =
      powerBundleDiffeomorphNormalSpace ι hE N hN (C p).val := by
    rw [unitFrameToNormalSpace]
  ext v
  constructor
  · rintro ⟨p, rfl⟩
    rw [mem_ofPred_eq, hj, powerBundleDiffeomorphNormalSpace_apply]
    exact (congrArg norm ((N _).apply_symm_apply _)).trans
        ((AssociatedBundle.norm_pullbackContinuousLinearEquiv _ _ _).trans (C p).norm_val)
  · intro hv
    have hu : ‖(B.symm v).snd‖ = 1 := by
      rw [powerBundleDiffeomorphNormalSpace_symm_apply]
      exact (AssociatedBundle.norm_pullbackContinuousLinearEquiv_symm (G := Circle) (P := P)
        (F := PowerModel k) (𝕜 := ℝ) _ _ _).trans hv
    refine ⟨C.symm (Bundle.UnitVectors.mk (B.symm v) hu), ?_⟩
    rw [hj, Diffeomorph.apply_symm_apply, Bundle.UnitVectors.val_mk, Diffeomorph.apply_symm_apply]

end SymplecticGeometry

end
