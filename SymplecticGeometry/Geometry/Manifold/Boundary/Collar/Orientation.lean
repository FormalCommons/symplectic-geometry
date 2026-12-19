/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import SymplecticGeometry.Geometry.Manifold.Boundary.Charts
public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Interior
public import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
public import SymplecticGeometry.Geometry.Manifold.Instances.HalfLine.Orientation
import SymplecticGeometry.Geometry.Manifold.Orientation.Sign

/-!
# A smooth collar and the induced boundary orientation

Let `M` be a manifold modelled on the half-space `𝓡∂ (n + 1)`, oriented by `o`, and let
`c : ∂M × [0, 1) → M` be a smooth collar (`TauCeti.SmoothCollar`). Orient `∂M` by Tau Ceti's
induced orientation `boundaryOrientation o`, with the outward vector first, the depth parameter
`[0, 1)` by its standard orientation
`SymplecticGeometry.EuclideanHalfSpace.normalIioOpensOrientation 1`, and `∂M × [0, 1)` by their
product, with the boundary directions first. This file shows that `c` has orientation sign
`(-1) ^ (n + 1)` at every point: it preserves orientation when `n` is odd, as for surfaces, and
reverses it when `n` is even.

At a point `(y, 0)` of the zero slice, the derivative of `c` restricts on the first factor to
the derivative of the inclusion of the boundary, since `c (y, 0) = y`, and sends the unit vector
`∂ₜ` of the depth parameter to a vector whose normal coordinate is positive, so that `-dc(∂ₜ)`
points outward. The normal coordinate of `c` read in the chart at `y` is nonnegative and vanishes
at `(y, 0)`; Fermat's rule on the positive tangent cone of the model makes its derivative
nonnegative on `∂ₜ` and zero on the boundary directions, and invertibility of the derivative
excludes zero. This adapts the proof of `TauCeti.tangentCoordChange_normal_nonneg` and
`TauCeti.tangentCoordChange_normal_pos` from chart transitions to collars. The ordered image
basis `(dc(b₁), …, dc(bₙ), dc(∂ₜ))` differs from the outward-first basis
`(-dc(∂ₜ), dc(b₁), …, dc(bₙ))` of `boundaryOrientation_spec` by a cyclic permutation of sign
`(-1) ^ n` and one negation. The orientation sign is constant on a preconnected set where the
derivative is invertible (`IsPreconnected.orientationSign_eq`)
and each slice `{y} × [0, 1)` is preconnected, so the sign at `(y, 0)` holds on the whole slice.

## Main results

* `TauCeti.SmoothCollar.mfderiv_comp_inl`: on the zero slice, the derivative of a collar along
  the boundary directions is the derivative of the inclusion of the boundary.
* `TauCeti.SmoothCollar.isOutwardPointing_neg_mfderiv_inr`: on the zero slice, minus the image of
  the depth direction points outward.
* `TauCeti.SmoothCollar.orientationSign_eq_neg_one_pow`: the orientation sign of a collar is
  `(-1) ^ (n + 1)`.
* `TauCeti.SmoothCollar.isOrientationPreservingAt_of_odd`,
  `TauCeti.SmoothCollar.isOrientationReversingAt_of_even`: a collar preserves orientation when
  `n` is odd and reverses it when `n` is even.
* `TauCeti.SmoothCollar.orientationSign_interiorMap`: the collar on positive depth, as a map
  `c.interiorMap` between the boundaryless models (`Boundary/Collar/Interior.lean`), has the
  same sign `(-1) ^ (n + 1)`, for the orientations of the charted interiors carried by
  `TauCeti.Manifold.Orientation.toInterior`. The inclusions of the charted interiors preserve
  orientation (`TauCeti.Manifold.Orientation.isOrientationPreservingAt_subtypeVal_toInterior`),
  so its sign is that of the collar.

## References

* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218,
  2013, Chapter 15 (the induced orientation on the boundary, and product orientations).
* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 4, §6 (collars).
-/

public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothCollar

open _root_.TauCeti.EuclideanHalfSpace SymplecticGeometry.EuclideanHalfSpace

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (c : SmoothCollar n k M)

/-- On the zero slice, the derivative of a smooth collar along the boundary directions is the
derivative of the inclusion of the boundary. -/
theorem mfderiv_comp_inl (hk : k ≠ 0) (y : (𝓡∂ (n + 1)).boundary M) :
    (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c (y, normalIioOpensZero one_pos)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 1))) =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) y := by
  let g : (𝓡∂ (n + 1)).boundary M → (𝓡∂ (n + 1)).boundary M × normalIioOpens 1 :=
    fun x ↦ (x, normalIioOpensZero one_pos)
  have hg : MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) g y :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hcg : c ∘ g = Subtype.val := funext c.apply_zero
  rw [← hcg, mfderiv_comp y ((c.contMDiff _).mdifferentiableAt hk) hg]
  congr 1
  -- `inl` is `id.prod 0`, between the model spaces, which are the tangent spaces.
  exact ((hasMFDerivAt_id y).prodMk (hasMFDerivAt_const _ y)).mfderiv.symm

/-- On the zero slice, the image of the depth direction under the derivative of a smooth collar
has positive normal coordinate. -/
private theorem proj_zero_mfderiv_inr_pos (hk : k ≠ 0) (y : (𝓡∂ (n + 1)).boundary M) :
    0 < EuclideanSpace.proj (0 : Fin (n + 1))
      (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c (y, normalIioOpensZero one_pos)
        (0, EuclideanSpace.single 0 1)) := by
  set I := (𝓡 n).prod (𝓡∂ 1)
  set p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 := (y, normalIioOpensZero one_pos)
  set z := extChartAt I p p
  obtain ⟨D, hD⟩ := (c.isLocalDiffeomorph p).isInvertible_mfderiv hk
  rw [← hD]
  let π : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  -- The normal coordinate of the derivative, on the model space of the product.
  let L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    π.comp (D : TangentSpace I p →L[ℝ] TangentSpace (𝓡∂ (n + 1)) (c p))
  -- The normal coordinate of `c`, read in the charts at `p` and at `c p = y`.
  let f := π ∘ writtenInExtChartAt I (𝓡∂ (n + 1)) p c
  have hF : HasFDerivWithinAt f L (range I) z := by
    have hc := ((c.contMDiff p).mdifferentiableAt hk).hasMFDerivAt
    rw [← hD] at hc
    exact π.hasFDerivAt.comp_hasFDerivWithinAt z hc.2
  have hcp : c p ∈ (𝓡∂ (n + 1)).boundary M := by
    rw [show c p = y from c.apply_zero y]
    exact y.property
  have hmin : IsLocalMinOn f (range I) z := Filter.Eventually.of_forall fun w ↦ by
    simp only [f, z, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
    simpa only [extChartAt_coe, Function.comp_apply, modelWithCornersEuclideanHalfSpace_toFun, π,
      PiLp.proj_apply] using
      normal_le_of_mem_boundary hcp (mem_chart_source _ (c p))
        (c ((extChartAt I p).symm w))
  have hzr : z ∈ range I := Manifold.extChartAt_mem_range I p p
  have hcone (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) (hv : 0 ≤ v.2 0) :
      v ∈ posTangentConeAt (range I) z := by
    apply mem_posTangentConeAt_of_segment_subset
    apply I.convex_range.segment_subset hzr
    rw [ModelWithCorners.range_prod] at hzr ⊢
    simp only [modelWithCornersSelf_coe, range_id, range_modelWithCornersEuclideanHalfSpace,
      mem_prod, mem_univ, true_and, mem_ofPred_eq, Prod.snd_add, PiLp.add_apply] at hzr ⊢
    linarith
  have h1 := hmin.hasFDerivWithinAt_nonneg hF (hcone (0, EuclideanSpace.single 0 1) (by simp))
  have h2 (u : EuclideanSpace ℝ (Fin n)) : L (u, 0) = 0 :=
    hmin.hasFDerivWithinAt_eq_zero hF (hcone (u, 0) (by simp)) (hcone (-(u, 0)) (by simp))
  refine lt_of_le_of_ne h1 fun h0 ↦ ?_
  replace h0 : L (0, EuclideanSpace.single 0 1) = 0 := h0.symm
  have hall (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) : L w = 0 := by
    have hw : w = (w.1, 0) + w.2 0 • (0, EuclideanSpace.single 0 1) := by
      ext i <;> [simp; (fin_cases i; simp)]
    rw [hw, map_add, map_smul, h2, h0, smul_zero, add_zero]
  -- `L` is `π ∘ D` on the model space of the product, which is the tangent space at `p`.
  let e : TangentSpace (𝓡∂ (n + 1)) (c p) := EuclideanSpace.single 0 1
  have h3 : π (D (D.symm e)) = 0 := hall _
  rw [D.apply_symm_apply] at h3
  simp [π, e] at h3

/-- On the zero slice of a smooth collar, minus the image of the depth direction `∂ₜ` under the
derivative points outward. -/
theorem isOutwardPointing_neg_mfderiv_inr (hk : k ≠ 0) (y : (𝓡∂ (n + 1)).boundary M) :
    IsOutwardPointing (y : M)
      (-mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c (y, normalIioOpensZero one_pos)
        (0, EuclideanSpace.single 0 1)) :=
  (isOutwardPointing_neg_iff_proj y.property).2 (c.proj_zero_mfderiv_inr_pos hk y)

variable [IsManifold (𝓡∂ (n + 1)) 1 M]

variable (o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)))

/-- The orientation sign of a smooth collar at a point `(y, 0)` of its zero slice. -/
private theorem orientationSign_mk_normalIioOpensZero (hk : k ≠ 0)
    (y : (𝓡∂ (n + 1)).boundary M) :
    Manifold.Orientation.orientationSign
      ((boundaryOrientation o).prod (normalIioOpensOrientation 1)) o c
        (y, normalIioOpensZero one_pos) = (-1) ^ (n + 1) := by
  set p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 := (y, normalIioOpensZero one_pos)
  have hcp : c p = (y : M) := c.apply_zero y
  have ho : o.orientationAt (c p) = o.orientationAt (y : M) := by rw [hcp]
  obtain ⟨D, hD⟩ := (c.isLocalDiffeomorph p).isInvertible_mfderiv hk
  -- The standard bases of the two factors, and their product basis of the tangent space at `p`.
  let b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) y) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let e : Module.Basis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) p.2) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  have he0 : (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0 =
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    simp
  have hlast : ((b.prod e).reindex finSumFinEquiv) (Fin.last n) =
      (0, EuclideanSpace.single 0 1) := by
    rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_last]
    exact Prod.ext (Module.Basis.prod_apply_inr_fst _ _ _)
      ((Module.Basis.prod_apply_inr_snd _ _ _).trans he0)
  have hcast (j : Fin n) : ((b.prod e).reindex finSumFinEquiv) j.castSucc = (b j, 0) := by
    rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castSucc]
    exact Prod.ext (Module.Basis.prod_apply_inl_fst _ _ _) (Module.Basis.prod_apply_inl_snd _ _ _)
  let B₀ : Module.Basis (Fin (n + 1)) ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) p) :=
    (b.prod e).reindex finSumFinEquiv
  -- Its image under the derivative, and the outward-first basis of `boundaryOrientation_spec`.
  let B := B₀.map D.toLinearEquiv
  have hB (i) : mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c p (B₀ i) = B i := by
    simp only [B, Module.Basis.map_apply, ← hD, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv]
  let B' := (B.reindex (finRotate (n + 1))).unitsSMul (Function.update 1 0 (-1))
  have hrot0 : (finRotate (n + 1)).symm 0 = Fin.last n :=
    (Equiv.symm_apply_eq _).2 finRotate_last.symm
  have hrot (j : Fin n) : (finRotate (n + 1)).symm j.succ = j.castSucc :=
    (Equiv.symm_apply_eq _).2 (Fin.ext (by simp))
  have hB'0 : B' 0 =
      -mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c p (0, EuclideanSpace.single 0 1) := by
    have h : B' 0 = -B (Fin.last n) := by
      simp only [B', Module.Basis.unitsSMul_apply, Function.update_self,
        Module.Basis.reindex_apply, hrot0]
      rw [Units.neg_smul, one_smul]
    rw [h, ← hB]
    congr 2
  have hB'succ (j : Fin n) : B' j.succ =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) y (b j) := by
    have h : B' j.succ = B j.castSucc := by
      simp only [B', Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, hrot,
        Function.update_of_ne (Fin.succ_ne_zero j), Pi.one_apply, one_smul]
    rw [h, ← hB, ← c.mfderiv_comp_inl hk y]
    -- Unfold the composite with `inl` to an application of the derivative.
    change (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c p) (B₀ j.castSucc) =
      (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c p) (ContinuousLinearMap.inl ℝ _ _ (b j))
    congr 1
    exact hcast j
  have hB' : ⇑B' = Fin.cons
      (-mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c p (0, EuclideanSpace.single 0 1))
      (fun i ↦ mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) y
        (b i)) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    -- `Fin.cons` evaluates on `0` and on successors by definition.
    · exact hB'0
    · exact hB'succ j
  have hspec := boundaryOrientation_spec o y (c.isOutwardPointing_neg_mfderiv_inr hk y) b B' hB'
  have hprod := Manifold.Orientation.orientation_eq_orientationAt_prod_iff
    (boundaryOrientation o) (normalIioOpensOrientation 1) (x := p) b e
  have he : e.orientation = (normalIioOpensOrientation 1).orientationAt p.2 :=
    (orientationAt_normalIioOpensOrientation _).symm
  simp only [he, iff_true] at hprod
  -- Moving the last vector to the front has sign `(-1) ^ n`, and negating it one more sign.
  have hsign : B'.orientation = -((-1 : ℝˣ) ^ n • B.orientation) := by
    rw [Module.Basis.orientation_neg_single, ← Fin.cycleRange_last,
      Module.Basis.orientation_reindex_cycleRange, Fin.val_last]
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, one_smul] at hsign
    rw [Manifold.Orientation.orientationSign_of_isOrientationReversingAt, hn.add_one.neg_one_pow]
    rw [Manifold.Orientation.isOrientationReversingAt_iff_of_basis B₀ B hB, ho]
    have h : B.orientation = -B'.orientation := by
      rw [hsign, neg_neg (G := Orientation ℝ (TangentSpace (𝓡∂ (n + 1)) (c p)) (Fin (n + 1)))]
    rw [h]
    exact hprod.trans (hspec.trans
      (neg_inj (G := Orientation ℝ (TangentSpace (𝓡∂ (n + 1)) (c p)) (Fin (n + 1)))).symm)
  · rw [hn.neg_one_pow, Module.Ray.neg_units_smul, one_smul,
      neg_neg (G := Orientation ℝ (TangentSpace (𝓡∂ (n + 1)) (c p)) (Fin (n + 1)))] at hsign
    rw [Manifold.Orientation.orientationSign_of_isOrientationPreservingAt, hn.add_one.neg_one_pow]
    rw [Manifold.Orientation.isOrientationPreservingAt_iff_of_basis B₀ B hB, ho, ← hsign]
    exact hprod.trans hspec

/-- **The orientation sign of a smooth collar.** Orient `∂M` by the outward-first boundary
orientation of `o`, `[0, 1)` by its standard orientation, and `∂M × [0, 1)` by their product,
with the boundary directions first. Then a `C^k` smooth collar `c`, `k ≠ 0`, has orientation sign
`(-1) ^ (n + 1)` at every point. -/
theorem orientationSign_eq_neg_one_pow (hk : k ≠ 0)
    (q : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1) :
    Manifold.Orientation.orientationSign
      ((boundaryOrientation o).prod (normalIioOpensOrientation 1)) o c q = (-1) ^ (n + 1) := by
  obtain ⟨y, t⟩ := q
  -- The slice `{y} × [0, 1)` is preconnected, as `[0, 1)` is.
  have hS : IsPreconnected (range fun s : normalIioOpens 1 ↦ (y, s)) :=
    isPreconnected_range (continuous_const.prodMk continuous_id)
  refine (hS.orientationSign_eq
    (fun p _ ↦ (c.contMDiff p).of_le (ENat.one_le_iff_ne_zero_withTop.2 hk))
    (fun p _ ↦ (c.isLocalDiffeomorph p).isInvertible_mfderiv hk) (mem_range_self t)
    (mem_range_self (normalIioOpensZero one_pos))).trans ?_
  exact c.orientationSign_mk_normalIioOpensZero o hk y

/-- When `n` is odd, as for surfaces, a smooth collar preserves orientation at every point, from
the product of the boundary orientation and the standard orientation of `[0, 1)`. -/
theorem isOrientationPreservingAt_of_odd (hk : k ≠ 0) (hn : Odd n)
    (q : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1) :
    Manifold.Orientation.IsOrientationPreservingAt
      ((boundaryOrientation o).prod (normalIioOpensOrientation 1)) o c q := by
  rw [← Manifold.Orientation.orientationSign_eq_one_iff,
    c.orientationSign_eq_neg_one_pow o hk, hn.add_one.neg_one_pow]

/-- When `n` is even, a smooth collar reverses orientation at every point, from the product of
the boundary orientation and the standard orientation of `[0, 1)`. -/
theorem isOrientationReversingAt_of_even (hk : k ≠ 0) (hn : Even n)
    (q : (𝓡∂ (n + 1)).boundary M × normalIioOpens 1) :
    Manifold.Orientation.IsOrientationReversingAt
      ((boundaryOrientation o).prod (normalIioOpensOrientation 1)) o c q := by
  rw [← Manifold.Orientation.orientationSign_eq_neg_one_iff,
    c.orientationSign_eq_neg_one_pow o hk, hn.add_one.neg_one_pow]

open Manifold.Orientation in
/-- **The orientation sign of a collar between the boundaryless models.** Orient the charted
interior of `M` by the restriction of `o`, and the charted interior of `[0, 1)` by the
restriction of its standard orientation, each carried by `toInterior`. Then the collar on
positive depth `c.interiorMap`, `k ≠ 0`, has orientation sign `(-1) ^ (n + 1)` at every point,
from the product of the boundary orientation and the orientation of the interior of `[0, 1)`. -/
theorem orientationSign_interiorMap (hk : k ≠ 0)
    (p : (𝓡∂ (n + 1)).boundary M × (𝓡∂ 1).interior (normalIioOpens 1)) :
    orientationSign ((boundaryOrientation o).prod ((normalIioOpensOrientation 1).restrict
        ((𝓡∂ 1).interiorOpens (normalIioOpens 1))).toInterior)
      (o.restrict ((𝓡∂ (n + 1)).interiorOpens M)).toInterior c.interiorMap p =
      (-1) ^ (n + 1) := by
  -- The inclusions of the interiors preserve orientation, so the sign is that of
  -- `Subtype.val ∘ c.interiorMap = c ∘ Prod.map id Subtype.val`, which is the sign of `c`.
  have h := orientationSign_comp (o := (boundaryOrientation o).prod
      ((normalIioOpensOrientation 1).restrict ((𝓡∂ 1).interiorOpens (normalIioOpens 1))).toInterior)
    (o' := (o.restrict ((𝓡∂ (n + 1)).interiorOpens M)).toInterior) (o'' := o)
    ((ModelWithCorners.contMDiff_subtypeVal_interior (𝓡∂ (n + 1)) (n := 1) _).mdifferentiableAt
      one_ne_zero)
    ((c.contMDiff_interiorMap p).mdifferentiableAt hk)
  rw [orientationSign_of_isOrientationPreservingAt
    (isOrientationPreservingAt_subtypeVal_toInterior _ _), one_mul,
    subtypeVal_comp_interiorMap] at h
  rw [← h, orientationSign_comp (o' := (boundaryOrientation o).prod (normalIioOpensOrientation 1))
    ((c.contMDiff _).mdifferentiableAt hk)
    (mdifferentiableAt_id.prodMap
      ((ModelWithCorners.contMDiff_subtypeVal_interior (𝓡∂ 1) (n := 1) _).mdifferentiableAt
        one_ne_zero)),
    orientationSign_of_isOrientationPreservingAt
      ((isOrientationPreservingAt_id _ _).prodMap
        (isOrientationPreservingAt_subtypeVal_toInterior _ _)),
    mul_one, c.orientationSign_eq_neg_one_pow o hk]

end SmoothCollar

end TauCeti
