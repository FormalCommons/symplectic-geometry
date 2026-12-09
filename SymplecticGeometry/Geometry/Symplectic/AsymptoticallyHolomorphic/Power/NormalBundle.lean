/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.NormalSpace
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle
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
# The normal bundle of the zero set of a section of a power bundle

Let `P → M` be a smooth principal `Circle`-bundle, `k` an integer and `s` a smooth section of
`PowerBundle P k` transverse to the zero section, with zero set `Z` and inclusion
`ι = TauCeti.SmoothEmbedding.ofTransverseSection …`. The normal bundle of `Z` (with Tau Ceti's
vector bundle structure `TauCeti.SmoothEmbedding.normalSpaceFiberBundle`) is then identified with
the line bundle `PowerBundle (ι *ᵖ P) k` over `Z`: at `z`, Tau Ceti's pull-back comparison
`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv` identifies the fibre of
`PowerBundle (ι *ᵖ P) k` with that of `PowerBundle P k` at `ι z`, which the inverse of the
normal-space equivalence `SymplecticGeometry.normalSpaceEquivOfTransverseSection` sends onto the
normal space. Both maps are diffeomorphisms of total spaces over the identity of `Z`
(`TauCeti.AssociatedBundle.pullbackTotalSpaceDiffeomorph` and the inverse of
`SymplecticGeometry.normalSpaceDiffeomorphOfTransverseSection`), and their composite is the
identification.

Composed with the diffeomorphism `SymplecticGeometry.Bundle.circleBundleDiffeomorph` of the
unitary frames of `PowerBundle (ι *ᵖ P) k` with its unit vectors and with the inclusion of the
unit vectors in the total space, it gives a smooth embedding of the frames into the total space
of the normal bundle. Its image is the set of normal vectors of norm one for the fibre metric
carried from `PowerBundle P k` (`SymplecticGeometry.normalSpaceMetricOfTransverseSection`), that
is, the unit normal circle bundle of `Z`. The normal spaces carry their quotient topology and no
fibre inner product instances, so this circle bundle is described as the image of an embedding
rather than as a manifold of its own.

## Main declarations

* `SymplecticGeometry.powerBundleDiffeomorphNormalSpace`: the diffeomorphism of the total space
  of `PowerBundle (ι *ᵖ P) k` with that of the normal bundle of `Z`.
* `SymplecticGeometry.unitFrameToNormalSpace`: the map of the unitary frames of
  `PowerBundle (ι *ᵖ P) k` to the normal bundle of `Z`, a frame `φ` going to the image of `φ 1`.
* `SymplecticGeometry.isSmoothEmbedding_unitFrameToNormalSpace`,
  `SymplecticGeometry.range_unitFrameToNormalSpace`,
  `SymplecticGeometry.proj_unitFrameToNormalSpace`: it is a smooth embedding over the identity
  of `Z`, onto the normal vectors sent to vectors of norm one by the normal-space equivalence.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Theorem 2
-/

public section

open scoped Manifold ContDiff
open Function Module Set TauCeti TauCeti.OrthonormalFrameBundle Bundle Manifold

namespace SymplecticGeometry

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

variable {E H : Type*} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {k : ℤ} {s : Π x, PowerBundle P k x}
  (hsm : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞ fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
  (hs : ∀ x, s x = 0 → Surjective (sectionLinearization (F := PowerModel k) I _root_.id s x))
  (hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E)

/-- **The line bundle over a zero set as its normal bundle.** For a smooth section `s` of
`PowerBundle P k` transverse to the zero section, with inclusion `ι` of its zero set `Z`, the
diffeomorphism from the total space of `PowerBundle (ι *ᵖ P) k` onto that of the normal bundle of
`Z` (with Tau Ceti's `TauCeti.SmoothEmbedding.normalSpaceFiberBundle`), over the identity of `Z`,
whose map of fibres at `z` is the pull-back comparison
`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv` followed by the inverse of the
normal-space equivalence `SymplecticGeometry.normalSpaceEquivOfTransverseSection` at `z`
(`SymplecticGeometry.powerBundleDiffeomorphNormalSpace_apply`). -/
noncomputable def powerBundleDiffeomorphNormalSpace :
    letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
    haveI := isManifold_transverseZeroSet ENat.coe_top_ne_zero hsm hs hE
    letI ι := SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs hE
    letI := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
      (Nat.eq_sub_of_add_eq' hE)
    TotalSpace (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ≃ₘ⟮
        𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k), 𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)⟯
      TotalSpace (PowerModel k) fun z ↦ ι.isImmersion.NormalSpace z ENat.coe_top_ne_zero :=
  letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
  haveI := isManifold_transverseZeroSet ENat.coe_top_ne_zero hsm hs hE
  letI := (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs
    hE).normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero (Nat.eq_sub_of_add_eq' hE)
  (AssociatedBundle.pullbackTotalSpaceDiffeomorph ∞ 𝓘(ℝ, E') (G := Circle) (P := P)
    (F := PowerModel k)
    (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs hE).toContMDiffMap).trans
    (normalSpaceDiffeomorphOfTransverseSection ENat.coe_top_ne_zero hsm hs hE (k := ∞)
      (show (∞ : ℕ∞ω) + 1 ≤ ∞ from le_rfl)).symm

/-- `SymplecticGeometry.powerBundleDiffeomorphNormalSpace` sends a vector of the fibre of
`PowerBundle (ι *ᵖ P) k` at `z` to the inverse image, under the normal-space equivalence at `z`,
of its image under the pull-back comparison. -/
theorem powerBundleDiffeomorphNormalSpace_apply
    (p : letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
      TotalSpace (PowerModel k) (PowerBundle (((SmoothEmbedding.ofTransverseSection
        ENat.coe_top_ne_zero hsm hs hE).toContMDiffMap : _ → M) *ᵖ P) k)) :
    letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
    haveI := isManifold_transverseZeroSet ENat.coe_top_ne_zero hsm hs hE
    letI := (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs
      hE).normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
        (Nat.eq_sub_of_add_eq' hE)
    powerBundleDiffeomorphNormalSpace hsm hs hE p =
      ⟨p.proj, (normalSpaceEquivOfTransverseSection ENat.coe_top_ne_zero hsm hs hE p.proj).symm
        (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P) (F := PowerModel k)
          ℝ (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs hE).toContMDiffMap
          p.proj p.snd)⟩ := by
  let := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
  have := isManifold_transverseZeroSet ENat.coe_top_ne_zero hsm hs hE
  let := (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs
    hE).normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero (Nat.eq_sub_of_add_eq' hE)
  -- The diffeomorphism is the pull-back comparison followed by the inverse of
  -- `normalSpaceDiffeomorphOfTransverseSection`. `Diffeomorph.coe_trans` does not rewrite it:
  -- the target of the first and the source of the second are the same type only up to unfolding,
  -- so `h.trans` applies the composite to `p` by its definition.
  have h := normalSpaceDiffeomorphOfTransverseSection_symm_apply ENat.coe_top_ne_zero hsm hs hE
    (k := ∞) (show (∞ : ℕ∞ω) + 1 ≤ ∞ from le_rfl)
    ((AssociatedBundle.pullbackTotalSpaceDiffeomorph ∞ 𝓘(ℝ, E') (G := Circle) (P := P)
      (F := PowerModel k)
      (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs hE).toContMDiffMap p))
  refine h.trans ?_
  rw [AssociatedBundle.coe_pullbackTotalSpaceDiffeomorph, AssociatedBundle.pullbackHomeomorph_apply,
    AssociatedBundle.pullbackContinuousLinearEquiv_apply]

/-- The inverse of `SymplecticGeometry.powerBundleDiffeomorphNormalSpace` sends a normal vector
at `z` to the inverse image, under the pull-back comparison, of its image under the normal-space
equivalence at `z`. -/
theorem powerBundleDiffeomorphNormalSpace_symm_apply
    (v : letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
      TotalSpace (PowerModel k) fun z ↦
        (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs
          hE).isImmersion.NormalSpace z ENat.coe_top_ne_zero) :
    letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
    haveI := isManifold_transverseZeroSet ENat.coe_top_ne_zero hsm hs hE
    letI := (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs
      hE).normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
        (Nat.eq_sub_of_add_eq' hE)
    (powerBundleDiffeomorphNormalSpace hsm hs hE).symm v =
      ⟨v.proj, (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
        (F := PowerModel k) ℝ
          (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs hE).toContMDiffMap
          v.proj).symm
        (normalSpaceEquivOfTransverseSection ENat.coe_top_ne_zero hsm hs hE v.proj v.snd)⟩ := by
  let := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
  have := isManifold_transverseZeroSet ENat.coe_top_ne_zero hsm hs hE
  let := (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs
    hE).normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero (Nat.eq_sub_of_add_eq' hE)
  -- As in `powerBundleDiffeomorphNormalSpace_apply`, `h'.trans` applies the inverse of the
  -- composite to `v` by its definition.
  have h := normalSpaceDiffeomorphOfTransverseSection_apply ENat.coe_top_ne_zero hsm hs hE
    (k := ∞) (show (∞ : ℕ∞ω) + 1 ≤ ∞ from le_rfl) v
  have h' := congrArg (AssociatedBundle.pullbackTotalSpaceDiffeomorph ∞ 𝓘(ℝ, E') (G := Circle)
      (P := P) (F := PowerModel k)
      (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs hE).toContMDiffMap).symm h
  refine h'.trans ?_
  rw [AssociatedBundle.coe_pullbackTotalSpaceDiffeomorph_symm,
    AssociatedBundle.pullbackHomeomorph_symm_apply]
  exact congrArg (TotalSpace.mk' (PowerModel k) v.proj)
    (AssociatedBundle.pullbackContinuousLinearEquiv_symm_apply _ _ _).symm

/-- `SymplecticGeometry.powerBundleDiffeomorphNormalSpace` lies over the identity of the zero
set. -/
theorem proj_powerBundleDiffeomorphNormalSpace
    (p : letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
      TotalSpace (PowerModel k) (PowerBundle (((SmoothEmbedding.ofTransverseSection
        ENat.coe_top_ne_zero hsm hs hE).toContMDiffMap : _ → M) *ᵖ P) k)) :
    letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
    haveI := isManifold_transverseZeroSet ENat.coe_top_ne_zero hsm hs hE
    letI := (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs
      hE).normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
        (Nat.eq_sub_of_add_eq' hE)
    (powerBundleDiffeomorphNormalSpace hsm hs hE p).proj = p.proj := by
  let := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
  have := isManifold_transverseZeroSet ENat.coe_top_ne_zero hsm hs hE
  let := (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs
    hE).normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero (Nat.eq_sub_of_add_eq' hE)
  rw [powerBundleDiffeomorphNormalSpace_apply]

/-- **The unitary frames of the line bundle over a zero set as unit normal vectors.** For a
smooth section `s` of `PowerBundle P k` transverse to the zero section, with inclusion `ι` of its
zero set `Z`, the map from the unitary frames of `PowerBundle (ι *ᵖ P) k` to the total space of
the normal bundle of `Z` that sends a frame `φ` to the image of its unit vector `φ 1` under
`SymplecticGeometry.powerBundleDiffeomorphNormalSpace`
(`SymplecticGeometry.unitFrameToNormalSpace_homeomorph`). -/
noncomputable def unitFrameToNormalSpace :
    letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
    letI ι := SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs hE
    ManifoldTotalSpace Circle
        (Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ) →
      TotalSpace (PowerModel k) fun z ↦ ι.isImmersion.NormalSpace z ENat.coe_top_ne_zero :=
  letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
  haveI := isManifold_transverseZeroSet ENat.coe_top_ne_zero hsm hs hE
  letI := Bundle.UnitVectors.levelSetChartedSpace (F := PowerModel k)
    (V := PowerBundle (((SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs
      hE).toContMDiffMap : _ → M) *ᵖ P) k) 𝓘(ℝ, E') (n := ∞) (by simp)
  fun p ↦ powerBundleDiffeomorphNormalSpace hsm hs hE
    (Bundle.circleBundleDiffeomorph 𝓘(ℝ, E') (n := ∞) (by simp) p).val

/-- `SymplecticGeometry.unitFrameToNormalSpace` sends a unitary frame `φ` at `z` to the image of
`φ 1` under `SymplecticGeometry.powerBundleDiffeomorphNormalSpace`. -/
theorem unitFrameToNormalSpace_homeomorph
    (p : letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
      TotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle
        (((SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs
          hE).toContMDiffMap : _ → M) *ᵖ P) k) ℂ)) :
    letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
    unitFrameToNormalSpace hsm hs hE (ManifoldTotalSpace.homeomorph _ _ p) =
      powerBundleDiffeomorphNormalSpace hsm hs hE ⟨p.proj, p.snd.frame 1⟩ := by
  let := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
  have := isManifold_transverseZeroSet ENat.coe_top_ne_zero hsm hs hE
  rw [unitFrameToNormalSpace, Bundle.coe_circleBundleDiffeomorph_homeomorph]

/-- `SymplecticGeometry.unitFrameToNormalSpace` lies over the identity of the zero set. -/
@[simp]
theorem proj_unitFrameToNormalSpace
    (p : letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle
        (((SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs
          hE).toContMDiffMap : _ → M) *ᵖ P) k) ℂ)) :
    letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
    (unitFrameToNormalSpace hsm hs hE p).proj =
      ManifoldTotalSpace.proj Circle (Fiber ℂ (PowerModel k) (PowerBundle
        (((SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs
          hE).toContMDiffMap : _ → M) *ᵖ P) k) ℂ) p := by
  let := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
  obtain ⟨q, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective p
  rw [unitFrameToNormalSpace_homeomorph, proj_powerBundleDiffeomorphNormalSpace,
    ManifoldTotalSpace.proj_homeomorph]

/-- **The unitary frames embed in the normal bundle.**
`SymplecticGeometry.unitFrameToNormalSpace` is a smooth embedding of the unitary frames of
`PowerBundle (ι *ᵖ P) k` in the total space of the normal bundle of the zero set. -/
theorem isSmoothEmbedding_unitFrameToNormalSpace :
    letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
    haveI := isManifold_transverseZeroSet ENat.coe_top_ne_zero hsm hs hE
    letI := (SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs
      hE).normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
        (Nat.eq_sub_of_add_eq' hE)
    IsSmoothEmbedding (𝓘(ℝ, E').prod (𝓡 1)) (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) ∞
      (unitFrameToNormalSpace hsm hs hE) := by
  let := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
  have := isManifold_transverseZeroSet ENat.coe_top_ne_zero hsm hs hE
  let ι := SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs hE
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
  have hj : unitFrameToNormalSpace hsm hs hE =
      powerBundleDiffeomorphNormalSpace hsm hs hE ∘ (fun p ↦ p.val) ∘ C :=
    funext fun p ↦ by rw [unitFrameToNormalSpace, comp_apply, comp_apply]
  rw [hj]
  exact isSmoothEmbedding_diffeomorph_comp (isSmoothEmbedding_comp_diffeomorph_of_boundaryless C
    (by simp) (Bundle.UnitVectors.isSmoothEmbedding_val_levelSetChartedSpace (F := PowerModel k)
      (V := V) 𝓘(ℝ, E') (n := ∞) (by simp))) (powerBundleDiffeomorphNormalSpace hsm hs hE)

/-- **The image of the unitary frames is the unit normal circle bundle.** The range of
`SymplecticGeometry.unitFrameToNormalSpace` is the set of normal vectors that the normal-space
equivalence `SymplecticGeometry.normalSpaceEquivOfTransverseSection` sends to vectors of norm
one: the unit vectors of the fibre metric
`SymplecticGeometry.normalSpaceMetricOfTransverseSection`
(`SymplecticGeometry.normalSpaceMetricOfTransverseSection_inner_self`). -/
theorem range_unitFrameToNormalSpace :
    letI := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
    range (unitFrameToNormalSpace hsm hs hE) =
      {v | ‖normalSpaceEquivOfTransverseSection ENat.coe_top_ne_zero hsm hs hE v.proj v.snd‖ =
        1} := by
  let := transverseZeroSetChartedSpace ENat.coe_top_ne_zero hsm hs hE
  have := isManifold_transverseZeroSet ENat.coe_top_ne_zero hsm hs hE
  let ι := SmoothEmbedding.ofTransverseSection ENat.coe_top_ne_zero hsm hs hE
  let := ι.normalSpaceFiberBundle (P := PowerModel k) ENat.coe_top_ne_zero
    (Nat.eq_sub_of_add_eq' hE)
  let V := PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k
  let := Bundle.UnitVectors.levelSetChartedSpace (F := PowerModel k) (V := V) 𝓘(ℝ, E') (n := ∞)
    (by simp)
  let C := Bundle.circleBundleDiffeomorph 𝓘(ℝ, E') (F := PowerModel k) (V := V) (n := ∞)
    (by simp)
  let B := powerBundleDiffeomorphNormalSpace hsm hs hE
  have hj (p) : unitFrameToNormalSpace hsm hs hE p =
      powerBundleDiffeomorphNormalSpace hsm hs hE (C p).val := by
    rw [unitFrameToNormalSpace]
  ext v
  constructor
  · rintro ⟨p, rfl⟩
    rw [mem_ofPred_eq, hj, powerBundleDiffeomorphNormalSpace_apply]
    exact (congrArg norm ((normalSpaceEquivOfTransverseSection ENat.coe_top_ne_zero hsm hs hE
      _).apply_symm_apply _)).trans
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
