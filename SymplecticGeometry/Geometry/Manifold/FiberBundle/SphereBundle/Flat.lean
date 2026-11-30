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
@[expose] def lift (p : pullback f) : flatSphereBundle :=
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
