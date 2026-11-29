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
import SymplecticGeometry.Topology.Circle.PowerCover
public import TauCeti.Geometry.Manifold.Quotient.AssociatedBundle
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The flat sphere bundle over the torus

This file builds the flat `S²`-bundle over the torus `Circle × Circle` of McDuff–Salamon,
Exercises 6.2.8 and 6.2.9, as a bundle associated with a finite covering. The covering is the
square map of the torus, a quotient covering map for its kernel, the Klein four-group
`{±1} × {±1}` (`Circle.isQuotientCoveringMap_prod_npow`, `Topology/Circle/PowerCover.lean`),
read as a map onto the surface `ClosedConnectedOrientedSurface.torus`
(`SymplecticGeometry.isQuotientCoveringMap_sq_torus`).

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

/-- The square map `w ↦ w²` of `Circle × Circle`, onto the surface `torus`, is a quotient covering
map for its kernel `K`. -/
theorem isQuotientCoveringMap_sq_torus :
    IsQuotientCoveringMap (X := torus) (fun w : Circle × Circle ↦ w ^ 2) K :=
  Circle.isQuotientCoveringMap_prod_npow 2

/-- The flat rank-three bundle over the torus: the bundle `(Circle × Circle) ×_K ℝ³` associated
with `kleinFourRep` and the square map `w ↦ w²` of `Circle × Circle` onto `torus`, a quotient
covering map for `K` (`SymplecticGeometry.isQuotientCoveringMap_sq_torus`). -/
noncomputable abbrev flatVectorBundleCore :
    VectorBundleCore ℝ torus (EuclideanSpace ℝ (Fin 3)) (Circle × Circle) :=
  isQuotientCoveringMap_sq_torus.associatedCore kleinFourRep

/-- With the inner product of `ℝ³` on its fibres, the flat rank-three bundle over the torus is a
smooth Riemannian bundle, since `kleinFourRep` acts by isometries. -/
instance {n : ℕ∞ω} :
    IsContMDiffRiemannianBundle (𝓡 2) n (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber :=
  isQuotientCoveringMap_sq_torus.isContMDiffRiemannianBundle_associatedCore _
    norm_kleinFourRep_apply

/-- The fibre metric of the flat rank-three bundle over the torus is continuous. -/
instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ∞)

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
  isQuotientCoveringMap_sq_torus.norm_trivializationAt_associatedCore_snd _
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
theorem hasStructureGroup_atlas : atlas.HasStructureGroup diffPlus := by
  refine SymplecticGeometry.Bundle.hasStructureGroup_unitVectorsAtlas flatVectorBundleCore.Fiber
    (fun b q _ ↦ norm_trivializationAt_snd b q) fun b b' x hx hx' ↦ ?_
  -- Over `x`, the linear coordinate change is a value of `kleinFourRep`.
  rw [show ((trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b).coordChangeL
      ℝ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b') x :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      flatVectorBundleCore.coordChange (flatVectorBundleCore.indexAt b)
        (flatVectorBundleCore.indexAt b') x from
    LinearMap.ext (VectorBundleCore.trivializationAt_coordChange_eq _ ⟨hx, hx'⟩),
    IsQuotientCoveringMap.associatedCore_coordChange]
  exact det_kleinFourRep _

end flatSphereBundle

end SymplecticGeometry

end
