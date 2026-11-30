/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Module.Determinant
public import SymplecticGeometry.Geometry.Manifold.Degree.Torus
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.UnitVectors
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.AssociatedBundle
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Pullback
public import TauCeti.Geometry.Manifold.Quotient.AssociatedBundle
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Classification
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
import SymplecticGeometry.Topology.VectorBundle.Pullback
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# The flat sphere bundle over the torus and its pull-backs

This file builds the flat `S²`-bundle over the torus `Circle × Circle` of McDuff–Salamon,
Exercises 6.2.8 and 6.2.9, as a bundle associated with a finite covering. The covering is the
square map of the torus, a quotient covering map for its kernel, the Klein four-group
`{±1} × {±1}`, read as a map onto the surface `ClosedConnectedOrientedSurface.torus`
(`SymplecticGeometry.ClosedConnectedOrientedSurface.isQuotientCoveringMap_npow_torus`,
`Degree/Torus.lean`, from `Circle.isQuotientCoveringMap_prod_npow`).

## The representation of the deck group

The Klein four-group `K` of the square map acts on `ℝ³` by
`(k₁, k₂) ↦ diag(Re k₁, Re k₂, Re (k₁ k₂))`, a group of commuting half-turns
(`SymplecticGeometry.kleinFourRep`, `SymplecticGeometry.coe_kleinFourRep`). Its values preserve the
inner product (`SymplecticGeometry.inner_kleinFourRep_apply`), since a diagonal matrix with
entries `±1` is orthogonal, and have determinant one (`SymplecticGeometry.det_kleinFourRep`).

## The sphere bundle and its atlas

The bundle associated with `kleinFourRep` is the flat rank-three bundle
`SymplecticGeometry.flatVectorBundleCore` over the torus. Its transitions are locally constant,
so it is smooth (Tau Ceti's `IsQuotientCoveringMap.isContMDiff_associatedCore`), and since they
are isometries, the inner product of `ℝ³` on its fibres makes it a smooth Riemannian bundle
(`IsQuotientCoveringMap.isContMDiffRiemannianBundle_associatedCore`,
`Riemannian/AssociatedBundle.lean`). Its unit vectors form the flat sphere bundle
`SymplecticGeometry.flatSphereBundle`, a smooth manifold as a regular level set
(`TauCeti.sphereBundleChartedSpace`, `TauCeti.isManifold_sphereBundle`). Its atlas
`SymplecticGeometry.flatSphereBundle.atlas` with fibre `OnePoint ℂ` is
`SymplecticGeometry.Bundle.unitVectorsAtlas` (`SphereBundle/UnitVectors.lean`); since the charts
of the flat bundle preserve the norms of the fibres and its transitions have determinant one, the
atlas is smooth (`SymplecticGeometry.flatSphereBundle.isContMDiff_atlas`) with structure group
`diffPlus` (`SymplecticGeometry.flatSphereBundle.hasStructureGroup_atlas`). So the
classification `SymplecticGeometry.exists_diffeomorph_prod_xor_ruledSurface` applies to it.
Over each point, the determinant of the coordinate changes is
`SymplecticGeometry.det_coordChangeL_trivializationAt_flatVectorBundleCore`.

## Two sections and the unit section

By Tau Ceti's `IsQuotientCoveringMap.associatedSectionEquiv`, sections of the flat bundle are
`kleinFourRep`-equivariant functions on `Circle × Circle`. The functions
`s(w) = (Im w₁, Im w₂, Re (w₁ w₂))` and `t(w) = (Re w₁, Re w₂, 0)`
(`SymplecticGeometry.flatLiftS`, `SymplecticGeometry.flatLiftT`) are equivariant
(`SymplecticGeometry.flatLiftS_smul`, `SymplecticGeometry.flatLiftT_smul`), and give the
sections `SymplecticGeometry.flatSectionS` and `SymplecticGeometry.flatSectionT`. These are smooth
(`SymplecticGeometry.contMDiff_flatSectionS`, `SymplecticGeometry.contMDiff_flatSectionT`), by
`IsQuotientCoveringMap.contMDiff_section_associatedCore_iff` for the square map, a local
diffeomorphism (`SymplecticGeometry.ClosedConnectedOrientedSurface.isLocalDiffeomorph_npow_torus`).
The section `s` vanishes nowhere (`SymplecticGeometry.flatSectionS_ne_zero`): where
`Im w₁ = Im w₂ = 0`, both `w₁` and `w₂` are `±1`, and so is `Re (w₁ w₂)`. Normalized for the
fixed Euclidean fibre metric, it gives the smooth unit section `ŝ = s / ‖s‖` of the flat sphere
bundle, `SymplecticGeometry.flatSphereBundle.unitSection`
(`SymplecticGeometry.flatSphereBundle.contMDiff_unitSection`), smooth since the inclusion of the
sphere bundle into the total space is a smooth embedding (Tau Ceti's
`TauCeti.isSmoothEmbedding_coe_sphereBundle`).

## The pull-back to a surface

For a closed connected oriented surface `S` and a smooth map `f : S → torus`, the flat sphere
bundle pulls back to `S` as the unit vectors `SymplecticGeometry.flatSphereBundle.pullback f` of
the pulled-back vector bundle `f *ᵖ flatVectorBundleCore.Fiber`, whose fibre over `x` is that of
the flat bundle over `f x`, with the same inner product. It maps continuously to the flat sphere
bundle over `f` (`SymplecticGeometry.flatSphereBundle.pullback.lift`,
`SymplecticGeometry.flatSphereBundle.pullback.proj_lift`,
`SymplecticGeometry.flatSphereBundle.pullback.continuous_lift`). Since the vector bundle, not the
sphere bundle, is pulled back, the construction above applies again over `S`: the pull-back is a
smooth vector bundle (Mathlib's `ContMDiffVectorBundle.pullback`) and a smooth Riemannian bundle
(`Bundle.Pullback.instIsContMDiffRiemannianBundle`, `Riemannian/Pullback.lean`), so its unit
vectors are a smooth manifold, and its charts are the pull-backs of those of the flat bundle.
These preserve the norms, and over `x` their coordinate changes are those of the flat bundle over
`f x` (`Bundle.Trivialization.coordChangeL_pullback`), of determinant one. So the atlas
`SymplecticGeometry.flatSphereBundle.pullback.atlas f`, again `unitVectorsAtlas`, is smooth
(`SymplecticGeometry.flatSphereBundle.pullback.isContMDiff_atlas`) with structure group
`diffPlus` (`SymplecticGeometry.flatSphereBundle.pullback.hasStructureGroup_atlas`). Examples at
the end of the file apply `SymplecticGeometry.verticalChernNumber` and the classification to it.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercises 6.2.8 and 6.2.9.
-/

public section

open scoped RealInnerProductSpace

namespace SymplecticGeometry

/-- The kernel `{±1} × {±1}` of the square map of the torus. -/
local notation "K" => MonoidHom.ker (powMonoidHom (α := Circle × Circle) 2)

/-- The coordinates of an element of `K` are real. -/
private theorem im_coe_fst_eq_zero (k : K) : (k.val.1 : ℂ).im = 0 :=
  (Circle.im_coe_eq_zero_iff _).2 ((Circle.sq_eq_one_iff _).1 (congrArg Prod.fst k.property))

private theorem im_coe_snd_eq_zero (k : K) : (k.val.2 : ℂ).im = 0 :=
  (Circle.im_coe_eq_zero_iff _).2 ((Circle.sq_eq_one_iff _).1 (congrArg Prod.snd k.property))

/-- The signs `(Re k₁, Re k₂, Re (k₁ k₂))` of `k = (k₁, k₂) ∈ K`, as a homomorphism. -/
private noncomputable def kleinFourSign : K →* (Fin 3 → ℝ) where
  toFun k := ![(k.val.1 : ℂ).re, (k.val.2 : ℂ).re, ((k.val.1 : ℂ) * k.val.2).re]
  map_one' := by
    funext i
    fin_cases i <;> simp
  map_mul' k l := by
    have h₁ := im_coe_fst_eq_zero k
    have h₂ := im_coe_snd_eq_zero k
    have h₃ := im_coe_fst_eq_zero l
    have h₄ := im_coe_snd_eq_zero l
    funext i
    fin_cases i <;> simp [Complex.mul_re, Complex.mul_im, h₁, h₂, h₃, h₄]; ring

/-- The signs of an element of `K` are `±1`, the unitary elements of `ℝ`. -/
private theorem kleinFourSign_mem_unitary (k : K) (i : Fin 3) :
    ![(k.val.1 : ℂ).re, (k.val.2 : ℂ).re, ((k.val.1 : ℂ) * k.val.2).re] i ∈ unitary ℝ := by
  rw [Unitary.mem_iff_self_mul_star]
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.fst k.property) with h₁ | h₁ <;>
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.snd k.property) with h₂ | h₂ <;>
  fin_cases i <;> simp [h₁, h₂]

/-- The representation of the Klein four-group `K = {±1} × {±1}`, the kernel of the square map of
the torus, on `ℝ³` by the commuting half-turns `(k₁, k₂) ↦ diag(Re k₁, Re k₂, Re (k₁ k₂))`. -/
noncomputable def kleinFourRep :
    K →* (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))ˣ :=
  (Units.map ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)).toRingEquiv.toMonoidHom.comp
    (Matrix.diagonalRingHom (Fin 3) ℝ).toMonoidHom)).comp kleinFourSign.toHomUnits

/-- `kleinFourRep (k₁, k₂)` is the operator of the diagonal matrix
`diag(Re k₁, Re k₂, Re (k₁ k₂))`. -/
theorem coe_kleinFourRep (k : K) :
    (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal
        ![(k.val.1 : ℂ).re, (k.val.2 : ℂ).re, ((k.val.1 : ℂ) * k.val.2).re]) :=
  (rfl)

/-- `kleinFourRep (k₁, k₂)` multiplies the coordinates by `Re k₁`, `Re k₂` and `Re (k₁ k₂)`. -/
theorem kleinFourRep_apply (k : K) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v i =
      ![(k.val.1 : ℂ).re, (k.val.2 : ℂ).re, ((k.val.1 : ℂ) * k.val.2).re] i * v i := by
  rw [coe_kleinFourRep]
  exact (congrFun (Matrix.ofLp_toEuclideanCLM _ v) i).trans (Matrix.mulVec_diagonal _ _ i)

/-- The values of `kleinFourRep` preserve the inner product of `ℝ³`. -/
theorem inner_kleinFourRep_apply (k : K) (v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪(kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v,
      (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w⟫ = ⟪v, w⟫ := by
  rw [coe_kleinFourRep]
  exact Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.1
    (Matrix.diagonal_mem_unitary.2 (Pi.mem_unitary_iff.2 (kleinFourSign_mem_unitary k))) v w

/-- The values of `kleinFourRep` preserve the norm of `ℝ³`. -/
theorem norm_kleinFourRep_apply (k : K) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, inner_kleinFourRep_apply, ← norm_eq_sqrt_real_inner]

/-- The values of `kleinFourRep` have determinant one. -/
theorem det_kleinFourRep (k : K) :
    (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det = 1 := by
  rw [coe_kleinFourRep, Matrix.det_toEuclideanCLM_diagonal, Fin.prod_univ_three]
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.fst k.property) with h₁ | h₁ <;>
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.snd k.property) with h₂ | h₂ <;>
  simp [h₁, h₂]

/-! ### The flat sphere bundle over the torus -/

open _root_.Bundle Module TauCeti ClosedConnectedOrientedSurface
open scoped Manifold ContDiff

/-- The flat rank-three bundle over the torus: the bundle `(Circle × Circle) ×_K ℝ³` associated
with `kleinFourRep` and the square map `w ↦ w²` of `Circle × Circle` onto `torus`, a quotient
covering map for `K`
(`SymplecticGeometry.ClosedConnectedOrientedSurface.isQuotientCoveringMap_npow_torus`). -/
noncomputable abbrev flatVectorBundleCore :
    VectorBundleCore ℝ torus (EuclideanSpace ℝ (Fin 3)) (Circle × Circle) :=
  (isQuotientCoveringMap_npow_torus 2).associatedCore kleinFourRep

/-- With the inner product of `ℝ³` on its fibres, the flat rank-three bundle over the torus is a
smooth Riemannian bundle, since `kleinFourRep` acts by isometries. -/
instance {n : ℕ∞ω} :
    IsContMDiffRiemannianBundle (𝓡 2) n (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber :=
  (isQuotientCoveringMap_npow_torus 2).isContMDiffRiemannianBundle_associatedCore _
    norm_kleinFourRep_apply

/-- The fibre metric of the flat rank-three bundle over the torus is continuous. -/
instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ∞)

/-- The coordinate changes of the charts `trivializationAt ℝ³ _ b` of the flat rank-three bundle
have determinant one: over each point they are values of `kleinFourRep`. -/
theorem det_coordChangeL_trivializationAt_flatVectorBundleCore {b b' x : torus}
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b).baseSet)
    (hx' :
      x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b').baseSet) :
    LinearMap.det ((trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber
      b).coordChangeL ℝ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b')
        x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  -- Over `x`, the linear coordinate change is a value of `kleinFourRep`.
  have h := flatVectorBundleCore.trivializationAt_coordChangeL ⟨hx, hx'⟩
  rw [IsQuotientCoveringMap.associatedCore_coordChange] at h
  -- `ContinuousLinearMap.det` is the abbreviation `LinearMap.det` of the underlying linear map.
  have h' := congrArg ContinuousLinearMap.det h
  rwa [det_kleinFourRep] at h'

/-- The **flat sphere bundle** over the torus: the unit vectors of the flat rank-three bundle
`flatVectorBundleCore`, for the inner product of `ℝ³` on its fibres. -/
@[expose] def flatSphereBundle : Type :=
  {p : TotalSpace (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber // ‖p.snd‖ = 1}

namespace flatSphereBundle

/-- The flat sphere bundle carries the topology of a subspace of the total space. -/
noncomputable instance : TopologicalSpace flatSphereBundle :=
  inferInstanceAs (TopologicalSpace
    {p : TotalSpace (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber // ‖p.snd‖ = 1})

/-- The charts of the flat sphere bundle as a regular level set of the squared fibre norm in the
total space of `flatVectorBundleCore` (`TauCeti.sphereBundleChartedSpace`). -/
noncomputable instance : ChartedSpace
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
    flatSphereBundle :=
  sphereBundleChartedSpace (F := EuclideanSpace ℝ (Fin 3)) (V := flatVectorBundleCore.Fiber)
    (contMDiff_const (I := 𝓡 2) (c := (1 : ℝ))) (n := ∞) (by simp) fun _ ↦ one_pos

/-- The flat sphere bundle is a smooth manifold (`TauCeti.isManifold_sphereBundle`). -/
instance : IsManifold
    𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞
    flatSphereBundle :=
  isManifold_sphereBundle (F := EuclideanSpace ℝ (Fin 3)) (V := flatVectorBundleCore.Fiber)
    (contMDiff_const (I := 𝓡 2) (c := (1 : ℝ))) (n := ∞) (by simp) fun _ ↦ one_pos

/-- The projection of the flat sphere bundle onto the torus. -/
@[expose] def proj (p : flatSphereBundle) : torus :=
  p.val.proj

/-- The projection of a unit vector is the base point of the underlying vector. -/
theorem proj_def (p : flatSphereBundle) : proj p = p.val.proj :=
  (rfl)

/-- The atlas of the flat sphere bundle with fibre the Riemann sphere `OnePoint ℂ`: the atlas
`SymplecticGeometry.Bundle.unitVectorsAtlas` of the unit vectors of `flatVectorBundleCore`, whose
chart at `b` is `trivializationAt ℝ³ _ b` on unit vectors followed on the fibre by the inverse of
`roundSphereDiffeomorph`. -/
noncomputable def atlas : MapFiber.Atlas (OnePoint ℂ) proj :=
  SymplecticGeometry.Bundle.unitVectorsAtlas flatVectorBundleCore.Fiber

/-- The atlas of the flat sphere bundle is `unitVectorsAtlas` of `flatVectorBundleCore`. -/
theorem atlas_def :
    atlas = SymplecticGeometry.Bundle.unitVectorsAtlas flatVectorBundleCore.Fiber :=
  (rfl)

/-- The charts `trivializationAt ℝ³ _ b` of the flat rank-three bundle preserve the norms of the
fibres. -/
private theorem norm_trivializationAt_snd (b : torus)
    (q : TotalSpace (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber) :
    ‖(trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b q).2‖ =
      ‖q.snd‖ :=
  (isQuotientCoveringMap_npow_torus 2).norm_trivializationAt_associatedCore_snd _
    norm_kleinFourRep_apply b q

/-- The atlas of the flat sphere bundle is smooth. -/
theorem isContMDiff_atlas :
    atlas.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) :=
  SymplecticGeometry.Bundle.isContMDiff_unitVectorsAtlas (I := 𝓡 2) flatVectorBundleCore.Fiber
    fun b q _ ↦ norm_trivializationAt_snd b q

/-- The coordinate changes of the atlas of the flat sphere bundle are orientation-preserving
diffeomorphisms of `OnePoint ℂ`: they are the half-turns `kleinFourRep k`, which have determinant
one, read on the Riemann sphere. -/
theorem hasStructureGroup_atlas : atlas.HasStructureGroup diffPlus :=
  SymplecticGeometry.Bundle.hasStructureGroup_unitVectorsAtlas flatVectorBundleCore.Fiber
    (fun b q _ ↦ norm_trivializationAt_snd b q) fun _ _ _ ↦
      det_coordChangeL_trivializationAt_flatVectorBundleCore

end flatSphereBundle

/-! ### The sections `s` and `t` of the flat bundle and the unit section -/

/-- The `kleinFourRep`-equivariant function `w ↦ (Im w₁, Im w₂, Re (w₁ w₂))` on `Circle × Circle`
of the section `flatSectionS` of the flat rank-three bundle. -/
noncomputable def flatLiftS (w : Circle × Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(w.1 : ℂ).im, (w.2 : ℂ).im, ((w.1 : ℂ) * w.2).re]

/-- The `kleinFourRep`-equivariant function `w ↦ (Re w₁, Re w₂, 0)` on `Circle × Circle` of the
section `flatSectionT` of the flat rank-three bundle. -/
noncomputable def flatLiftT (w : Circle × Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(w.1 : ℂ).re, (w.2 : ℂ).re, 0]

/-- `flatLiftS w` is `(Im w₁, Im w₂, Re (w₁ w₂))`. -/
theorem flatLiftS_def (w : Circle × Circle) :
    flatLiftS w = !₂[(w.1 : ℂ).im, (w.2 : ℂ).im, ((w.1 : ℂ) * w.2).re] :=
  (rfl)

/-- `flatLiftT w` is `(Re w₁, Re w₂, 0)`. -/
theorem flatLiftT_def (w : Circle × Circle) :
    flatLiftT w = !₂[(w.1 : ℂ).re, (w.2 : ℂ).re, 0] :=
  (rfl)

/-- `flatLiftS` is equivariant for the action of `K` on `Circle × Circle` and `kleinFourRep`. -/
theorem flatLiftS_smul (k : K) (w : Circle × Circle) :
    flatLiftS (k • w) =
      (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (flatLiftS w) := by
  have h₁ := im_coe_fst_eq_zero k
  have h₂ := im_coe_snd_eq_zero k
  ext i
  rw [kleinFourRep_apply, Submonoid.smul_def, smul_eq_mul]
  fin_cases i <;> simp [flatLiftS_def, Complex.mul_re, Complex.mul_im, h₁, h₂]; ring

/-- `flatLiftT` is equivariant for the action of `K` on `Circle × Circle` and `kleinFourRep`. -/
theorem flatLiftT_smul (k : K) (w : Circle × Circle) :
    flatLiftT (k • w) =
      (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (flatLiftT w) := by
  have h₁ := im_coe_fst_eq_zero k
  have h₂ := im_coe_snd_eq_zero k
  ext i
  rw [kleinFourRep_apply, Submonoid.smul_def, smul_eq_mul]
  fin_cases i <;> simp [flatLiftT_def, Complex.mul_re, h₁, h₂]

/-- `flatLiftS` vanishes nowhere: where `Im w₁ = Im w₂ = 0`, the coordinates `w₁, w₂` are `±1`,
and so is `Re (w₁ w₂)`. -/
theorem flatLiftS_ne_zero (w : Circle × Circle) : flatLiftS w ≠ 0 := by
  intro h
  have h₁ : (w.1 : ℂ).im = 0 := by simpa [flatLiftS_def] using congrArg (· 0) h
  have h₂ : (w.2 : ℂ).im = 0 := by simpa [flatLiftS_def] using congrArg (· 1) h
  have h₃ : ((w.1 : ℂ) * w.2).re = 0 := by simpa [flatLiftS_def] using congrArg (· 2) h
  rcases (Circle.im_coe_eq_zero_iff _).1 h₁ with e₁ | e₁ <;>
    rcases (Circle.im_coe_eq_zero_iff _).1 h₂ with e₂ | e₂ <;> simp [e₁, e₂] at h₃

/-- `flatLiftS` is smooth on the torus. -/
theorem contMDiff_flatLiftS :
    ContMDiff (M := torus) (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ flatLiftS := by
  refine ContDiff.contMDiff (f := fun z : ℂ × ℂ ↦ !₂[z.1.im, z.2.im, (z.1 * z.2).re]) ?_
    |>.comp contMDiff_coe_prod_torus
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_snd
  · exact Complex.reCLM.contDiff.comp (contDiff_fst.mul contDiff_snd)

/-- `flatLiftT` is smooth on the torus. -/
theorem contMDiff_flatLiftT :
    ContMDiff (M := torus) (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ flatLiftT := by
  refine ContDiff.contMDiff (f := fun z : ℂ × ℂ ↦ !₂[z.1.re, z.2.re, (0 : ℝ)]) ?_
    |>.comp contMDiff_coe_prod_torus
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact contDiff_const

/-- The section `s` of the flat rank-three bundle whose equivariant function on `Circle × Circle`
is `flatLiftS`, `w ↦ (Im w₁, Im w₂, Re (w₁ w₂))`. -/
noncomputable def flatSectionS : ∀ x, flatVectorBundleCore.Fiber x :=
  ((isQuotientCoveringMap_npow_torus 2).associatedSectionEquiv kleinFourRep).symm
    ⟨flatLiftS, flatLiftS_smul⟩

/-- The section `t` of the flat rank-three bundle whose equivariant function on `Circle × Circle`
is `flatLiftT`, `w ↦ (Re w₁, Re w₂, 0)`. -/
noncomputable def flatSectionT : ∀ x, flatVectorBundleCore.Fiber x :=
  ((isQuotientCoveringMap_npow_torus 2).associatedSectionEquiv kleinFourRep).symm
    ⟨flatLiftT, flatLiftT_smul⟩

/-- The equivariant function of `flatSectionS` is `flatLiftS`. -/
@[simp]
theorem associatedSectionEquiv_flatSectionS :
    ((isQuotientCoveringMap_npow_torus 2).associatedSectionEquiv kleinFourRep flatSectionS :
      Circle × Circle → EuclideanSpace ℝ (Fin 3)) = flatLiftS := by
  rw [flatSectionS, Equiv.apply_symm_apply]

/-- The equivariant function of `flatSectionT` is `flatLiftT`. -/
@[simp]
theorem associatedSectionEquiv_flatSectionT :
    ((isQuotientCoveringMap_npow_torus 2).associatedSectionEquiv kleinFourRep flatSectionT :
      Circle × Circle → EuclideanSpace ℝ (Fin 3)) = flatLiftT := by
  rw [flatSectionT, Equiv.apply_symm_apply]

/-- The section `flatSectionS` is smooth. -/
theorem contMDiff_flatSectionS :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) x (flatSectionS x) := by
  -- The cover `Circle × Circle` carries the charts of the torus.
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) torus)
  rw [(isQuotientCoveringMap_npow_torus 2).contMDiff_section_associatedCore_iff kleinFourRep
    (isLocalDiffeomorph_npow_torus two_ne_zero) le_rfl, associatedSectionEquiv_flatSectionS]
  exact contMDiff_flatLiftS

/-- The section `flatSectionT` is smooth. -/
theorem contMDiff_flatSectionT :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) x (flatSectionT x) := by
  -- The cover `Circle × Circle` carries the charts of the torus.
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) torus)
  rw [(isQuotientCoveringMap_npow_torus 2).contMDiff_section_associatedCore_iff kleinFourRep
    (isLocalDiffeomorph_npow_torus two_ne_zero) le_rfl, associatedSectionEquiv_flatSectionT]
  exact contMDiff_flatLiftT

/-- The section `flatSectionS` vanishes nowhere. -/
theorem flatSectionS_ne_zero (x : torus) : flatSectionS x ≠ 0 := by
  obtain ⟨w, rfl⟩ := (isQuotientCoveringMap_npow_torus 2).surjective x
  have h := (isQuotientCoveringMap_npow_torus 2).associatedSectionEquiv_apply_eq_zero_iff
    kleinFourRep flatSectionS w
  rw [associatedSectionEquiv_flatSectionS] at h
  exact fun h₀ ↦ flatLiftS_ne_zero w (h.2 h₀)

namespace flatSphereBundle

/-- The unit section `ŝ = s / ‖s‖` of the flat sphere bundle, for the Euclidean fibre metric of
the flat rank-three bundle. -/
noncomputable def unitSection (x : torus) : flatSphereBundle :=
  ⟨⟨x, ‖flatSectionS x‖⁻¹ • flatSectionS x⟩, norm_smul_inv_norm (𝕜 := ℝ) (flatSectionS_ne_zero x)⟩

/-- The unit section at `x` is `‖s x‖⁻¹ • s x` in the fibre over `x`. -/
theorem unitSection_def (x : torus) :
    unitSection x = ⟨⟨x, ‖flatSectionS x‖⁻¹ • flatSectionS x⟩,
      norm_smul_inv_norm (𝕜 := ℝ) (flatSectionS_ne_zero x)⟩ :=
  (rfl)

/-- The vector of the unit section at `x` is `‖s x‖⁻¹ • s x`, in the fibre over `x`. -/
@[simp]
theorem val_unitSection (x : torus) :
    (unitSection x).val = ⟨x, ‖flatSectionS x‖⁻¹ • flatSectionS x⟩ :=
  (rfl)

/-- The unit section is a section of the flat sphere bundle. -/
@[simp]
theorem proj_unitSection (x : torus) : proj (unitSection x) = x :=
  (rfl)

/-- The unit section of the flat sphere bundle is smooth. -/
theorem contMDiff_unitSection :
    ContMDiff (𝓡 2)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞
      unitSection := by
  -- The charts of `flatSphereBundle` are those of the unit vectors as a regular level set.
  let := sphereBundleChartedSpace (F := EuclideanSpace ℝ (Fin 3)) (V := flatVectorBundleCore.Fiber)
    (contMDiff_const (I := 𝓡 2) (c := (1 : ℝ))) (n := ∞) (by simp) fun _ ↦ one_pos
  exact (isSmoothEmbedding_coe_sphereBundle (F := EuclideanSpace ℝ (Fin 3))
    (V := flatVectorBundleCore.Fiber) (contMDiff_const (I := 𝓡 2) (c := (1 : ℝ))) (n := ∞)
    (by simp) fun _ ↦ one_pos).contMDiff_iff_comp.2
      (contMDiff_flatSectionS.inv_norm_smul_bundle flatSectionS_ne_zero)

/-- The vertical Chern number of `SymplecticGeometry.verticalChernNumber` is defined for the unit
section of the flat sphere bundle. -/
noncomputable example : ℤ :=
  verticalChernNumber isContMDiff_atlas hasStructureGroup_atlas unitSection contMDiff_unitSection

end flatSphereBundle

/-! ### The pull-back of the flat sphere bundle to a surface -/

variable {S : ClosedConnectedOrientedSurface} (f : C^∞⟮𝓡 2, S; 𝓡 2, torus⟯)

/-- The pull-back of the flat sphere bundle along a smooth map `f : S → torus`: the unit vectors
of the pull-back `f *ᵖ flatVectorBundleCore.Fiber` of the flat rank-three bundle, whose fibre over
`x` is the fibre of `flatVectorBundleCore` over `f x` with the inner product of `ℝ³`. -/
@[expose] def flatSphereBundle.pullback : Type :=
  {p : TotalSpace (EuclideanSpace ℝ (Fin 3)) ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) //
    ‖p.snd‖ = 1}

namespace flatSphereBundle.pullback

/-- The pull-back of the flat sphere bundle carries the topology of a subspace of the total
space. -/
noncomputable instance : TopologicalSpace (pullback f) :=
  inferInstanceAs (TopologicalSpace
    {p : TotalSpace (EuclideanSpace ℝ (Fin 3)) ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) //
      ‖p.snd‖ = 1})

/-- The charts of the pull-back of the flat sphere bundle as a regular level set of the squared
fibre norm in the total space of `f *ᵖ flatVectorBundleCore.Fiber`
(`TauCeti.sphereBundleChartedSpace`), which is a smooth Riemannian bundle over `S`
(`Bundle.Pullback.instIsContMDiffRiemannianBundle`). -/
noncomputable instance : ChartedSpace
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
    (pullback f) :=
  sphereBundleChartedSpace (F := EuclideanSpace ℝ (Fin 3))
    (V := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber)
    (contMDiff_const (I := 𝓡 2) (c := (1 : ℝ))) (n := ∞) (by simp) fun _ ↦ one_pos

/-- The pull-back of the flat sphere bundle is a smooth manifold
(`TauCeti.isManifold_sphereBundle`). -/
instance : IsManifold
    𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞
    (pullback f) :=
  isManifold_sphereBundle (F := EuclideanSpace ℝ (Fin 3))
    (V := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber)
    (contMDiff_const (I := 𝓡 2) (c := (1 : ℝ))) (n := ∞) (by simp) fun _ ↦ one_pos

/-- The projection of the pull-back of the flat sphere bundle onto `S`. -/
@[expose] def proj (p : pullback f) : S :=
  p.val.proj

/-- The projection of a unit vector of the pull-back is the base point of the underlying
vector. -/
theorem proj_def (p : pullback f) : proj f p = p.val.proj :=
  (rfl)

/-- The map of the pull-back of the flat sphere bundle to the flat sphere bundle over `f`: a unit
vector of the fibre over `x` is a unit vector of the fibre of the flat bundle over `f x`. -/
def lift (p : pullback f) : flatSphereBundle :=
  ⟨Pullback.lift f p.val, p.property⟩

/-- The map to the flat sphere bundle is `Bundle.Pullback.lift f` on the underlying vectors. -/
theorem lift_def (p : pullback f) : lift f p = ⟨Pullback.lift f p.val, p.property⟩ :=
  (rfl)

/-- The map to the flat sphere bundle lies over `f`. -/
@[simp]
theorem proj_lift (p : pullback f) : flatSphereBundle.proj (lift f p) = f (proj f p) := by
  rw [flatSphereBundle.proj_def, lift_def, proj_def, Pullback.lift_proj]

/-- The map to the flat sphere bundle is continuous. -/
theorem continuous_lift : Continuous (lift f) :=
  ((Pullback.continuous_lift _ _ f).comp continuous_subtypeVal).subtype_mk _

/-- The atlas of the pull-back of the flat sphere bundle with fibre the Riemann sphere
`OnePoint ℂ`: the atlas `SymplecticGeometry.Bundle.unitVectorsAtlas` of the unit vectors of
`f *ᵖ flatVectorBundleCore.Fiber`, whose chart at `x` is the pull-back of the chart
`trivializationAt ℝ³ _ (f x)` of the flat rank-three bundle, on unit vectors, followed on the
fibre by the inverse of `roundSphereDiffeomorph`. -/
noncomputable def atlas : MapFiber.Atlas (OnePoint ℂ) (proj f) :=
  SymplecticGeometry.Bundle.unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)

/-- The atlas of the pull-back of the flat sphere bundle is `unitVectorsAtlas` of
`f *ᵖ flatVectorBundleCore.Fiber`. -/
theorem atlas_def :
    atlas f = SymplecticGeometry.Bundle.unitVectorsAtlas
      ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) :=
  (rfl)

/-- The charts `trivializationAt ℝ³ _ x` of the pull-back of the flat rank-three bundle preserve
the norms of the fibres, as the charts of the flat bundle at `f x` do. -/
private theorem norm_trivializationAt_snd (x : S)
    (q : TotalSpace (EuclideanSpace ℝ (Fin 3)) ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)) :
    ‖(trivializationAt (EuclideanSpace ℝ (Fin 3))
      ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x q).2‖ = ‖q.snd‖ := by
  rw [Pullback.trivializationAt_snd]
  exact (isQuotientCoveringMap_npow_torus 2).norm_trivializationAt_associatedCore_snd _
    norm_kleinFourRep_apply (f x) (Pullback.lift f q)

/-- The atlas of the pull-back of the flat sphere bundle is smooth. -/
theorem isContMDiff_atlas :
    (atlas f).IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) :=
  SymplecticGeometry.Bundle.isContMDiff_unitVectorsAtlas (I := 𝓡 2)
    ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) fun x q _ ↦ norm_trivializationAt_snd f x q

/-- The coordinate changes of the atlas of the pull-back of the flat sphere bundle are
orientation-preserving diffeomorphisms of `OnePoint ℂ`: over `x` they are those of the flat sphere
bundle over `f x`, the half-turns `kleinFourRep k` read on the Riemann sphere. -/
theorem hasStructureGroup_atlas : (atlas f).HasStructureGroup diffPlus := by
  refine SymplecticGeometry.Bundle.hasStructureGroup_unitVectorsAtlas _
    (fun x q _ ↦ norm_trivializationAt_snd f x q) fun b b' x hx hx' ↦ ?_
  -- The charts of the pull-back are the pull-backs of the charts of the flat bundle
  -- (`FiberBundle.pullback`), whose base sets are preimages under `f`.
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.pullback_baseSet, Set.mem_preimage] at hx hx' ⊢
  rw [Trivialization.coordChangeL_pullback]
  exact det_coordChangeL_trivializationAt_flatVectorBundleCore hx hx'

/-- The vertical Chern number of `SymplecticGeometry.verticalChernNumber` is defined for the
sections of the pull-back of the flat sphere bundle. -/
noncomputable example (s : S → pullback f)
    (hs : ContMDiff (𝓡 2)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞ s) :
    ℤ :=
  verticalChernNumber (isContMDiff_atlas f) (hasStructureGroup_atlas f) s hs

/-- The classification `SymplecticGeometry.exists_diffeomorph_prod_xor_ruledSurface` applies to
the pull-back of the flat sphere bundle: it is diffeomorphic over `S` to exactly one of
`S × OnePoint ℂ` and `ruledSurface S`. -/
example :
    Xor (∃ Φ : pullback f ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 3)) - 1) → ℝ), (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ (S × OnePoint ℂ),
          ∀ y, (Φ y).1 = proj f y)
      (∃ Φ : pullback f ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 3)) - 1) → ℝ), (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ ruledSurface S,
          ∀ y, ruledSurface.proj S (Φ y) = proj f y) :=
  exists_diffeomorph_prod_xor_ruledSurface (isContMDiff_atlas f) (hasStructureGroup_atlas f)

end flatSphereBundle.pullback

end SymplecticGeometry

end
