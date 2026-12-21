/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CoordinateDisc.Basic
public import SymplecticGeometry.Geometry.Manifold.Orientation.Complex
public import TauCeti.Geometry.Manifold.Orientation.Euclidean.Basic
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import SymplecticGeometry.LinearAlgebra.Complex.Orientation
import SymplecticGeometry.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Coordinate discs from charts

An open partial homeomorphism `e` from `M` to a real normed space `F` gives coordinate discs
(`SymplecticGeometry.CoordinateDisc`) of the form `z ↦ e.symm (c + r • L z)`, for a linear
isometry `L : ℂ ≃ₗᵢ[ℝ] F`, when they preserve orientation. Their discs are the images under
`e.symm` of the balls of radius `r` about `c`, and their coordinate is `Cⁿ` where `e` is. These
facts hold for every coordinate disc of that form.

On a `C¹` surface `M` charted on `ℝ²` with an orientation
`o : TauCeti.Manifold.Orientation (𝓡 2) M (Fin 2)`, every chart `e` that preserves orientation
gives coordinate discs for `o.toHomologicalOrientation`: for a ball `B(c, r)` in the target of
`e`, the map `z ↦ e⁻¹(c + (r / 2) (re z, im z))` is one, centred at `e⁻¹(c)`. The identification
`z ↦ (re z, im z)` of `ℂ` with `ℝ²` carries the standard orientation of `ℂ` to that of `ℝ²`
(`Complex.orientation_map_orthonormalBasisOneI_repr`), and the local orientation of a smooth
orientation can be read in any chart whose derivative matches the orientations
(`TauCeti.Manifold.Orientation.toHomologicalOrientation_apply_eq_localOrientationOfOrientedChart`).
The disc `ofChart` has the form above, with `L = Complex.orthonormalBasisOneI.repr` and radius
`r / 2`, so its discs, its image and the smoothness of its coordinate are special cases.

## Main definitions

* `SymplecticGeometry.CoordinateDisc.ofChart`: the coordinate disc of an orientation-preserving
  chart of a smoothly oriented surface, on a ball in its target.

## Main results

* `SymplecticGeometry.CoordinateDisc.image_norm_lt_of_apply_eq`,
  `SymplecticGeometry.CoordinateDisc.image_norm_le_of_apply_eq`,
  `SymplecticGeometry.CoordinateDisc.range_of_apply_eq`,
  `SymplecticGeometry.CoordinateDisc.coord_eq_of_apply_eq`,
  `SymplecticGeometry.CoordinateDisc.contMDiffOn_coord_of_apply_eq`: for a coordinate disc
  `z ↦ e.symm (c + r • L z)`, with `L` a linear isometry, the images of the balls about the
  centre, its image, and its coordinate, which is `Cⁿ` on the image when `e` is `Cⁿ` on its
  source.
* `SymplecticGeometry.CoordinateDisc.contMDiffOn_symm_add_smul`,
  `SymplecticGeometry.CoordinateDisc.contMDiff_of_apply_eq`: when `e.symm` is `Cⁿ` on the ball of
  radius `2 * r` about `c`, the map `w ↦ e.symm (c + r • L w)` is `Cⁿ` on the ball of radius `2`
  of `ℂ`, and so such a disc is `Cⁿ`.
* `SymplecticGeometry.CoordinateDisc.ofChart_apply`,
  `SymplecticGeometry.CoordinateDisc.ofChart_apply_zero`: the formula of `ofChart`, and its centre.
* `SymplecticGeometry.CoordinateDisc.contMDiffOn_coord_ofChart`: for a chart of the maximal atlas,
  the coordinate of `ofChart` is smooth on its range.
* `SymplecticGeometry.CoordinateDisc.contMDiff_ofChart`: for a chart of the maximal atlas, `ofChart`
  is smooth.
* `SymplecticGeometry.CoordinateDisc.contMDiffOn_symm_add_smul_orthonormalBasisOneI_repr`: for a
  chart of the maximal atlas, the formula of `ofChart` is smooth on the ball of radius `2` of `ℂ`.
* `SymplecticGeometry.CoordinateDisc.disc_ofChart`,
  `SymplecticGeometry.CoordinateDisc.openDisc_ofChart`: the closed and the open disc of `ofChart`
  are the images under `e.symm` of the closed and the open ball of radius `r / 2` about `c`.
* `SymplecticGeometry.CoordinateDisc.range_ofChart`,
  `SymplecticGeometry.CoordinateDisc.range_ofChart_subset_source`: the image of `ofChart` is the
  image under `e.symm` of the ball of radius `r` about `c`, inside the source of `e`.
* `SymplecticGeometry.CoordinateDisc.isOrientationPreservingAt_add_smul_orthonormalBasisOneI_repr`:
  the parametrization `w ↦ c + (r / 2) (re w, im w)` of `ofChart` preserves the smooth
  orientations.

## Implementation notes

The proof that `ofChart` preserves orientation adapts that of Tau Ceti's
`TauCeti.comap_complexHomologicalOrientation`: the chart `e`, read through the parametrization,
turns the disc into the inclusion of the ball, and
`OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart` compares the local
orientations of the two charts.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7,
  where the first Chern number of a bundle over a surface is computed from trivializations over a
  disc and over its complement.
-/

public section

noncomputable section

open Module Topology TauCeti ComplexConjugate
open scoped Manifold

namespace SymplecticGeometry

/-! ### Coordinate discs given by a rescaled chart -/

namespace CoordinateDisc

variable {M : Type} [TopologicalSpace M] [T2Space M] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {o : HomologicalOrientation M E 2}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a linear isometry `L : ℂ ≃ₗᵢ[ℝ] F` and `r > 0`, the map `w ↦ c + r • L w` sends each
point of the ball of radius `2` into the ball of radius `2 * r` about `c`. -/
theorem add_smul_mem_ball_two_mul (L : ℂ ≃ₗᵢ[ℝ] F) (c : F) {r : ℝ} (hr : 0 < r) (z : ball) :
    c + r • L z ∈ Metric.ball c (2 * r) :=
  L.image_add_smul_ball c hr 2 ▸
    Set.mem_image_of_mem _ (by simpa using mem_ball_iff.1 z.property)

/-- For a linear isometry `L : ℂ ≃ₗᵢ[ℝ] F` and `r > 0`, the map `w ↦ c + (r / 2) • L w` sends each
point of the ball of radius `2` into the ball of radius `r` about `c`. -/
theorem add_half_smul_mem_ball (L : ℂ ≃ₗᵢ[ℝ] F) (c : F) {r : ℝ} (hr : 0 < r) (z : ball) :
    c + (r / 2) • L z ∈ Metric.ball c r :=
  Metric.ball_subset_ball (mul_div_cancel₀ r two_ne_zero).le
    (add_smul_mem_ball_two_mul L c (half_pos hr) z)

variable {φ : CoordinateDisc o} {e : OpenPartialHomeomorph M F} {c : F} {r : ℝ}
  {L : ℂ ≃ₗᵢ[ℝ] F}

/-- If `φ z = e.symm (c + r • L z)` for a linear isometry `L`, then for `s ≤ 2` the image under
`φ` of the points `‖z‖ < s` is the image under `e.symm` of the open ball of radius `s * r`
about `c`. -/
theorem image_norm_lt_of_apply_eq (hφ : ∀ z, φ z = e.symm (c + r • L z)) (hr : 0 < r) {s : ℝ}
    (hs : s ≤ 2) : φ '' {z | ‖(z : ℂ)‖ < s} = e.symm '' Metric.ball c (s * r) := by
  rw [show ⇑φ = e.symm ∘ (fun w ↦ c + r • L w) ∘ (↑) from funext hφ, Set.image_comp,
    Set.image_comp, image_val_setOfPred_norm_lt hs, L.image_add_smul_ball c hr]

/-- If `φ z = e.symm (c + r • L z)` for a linear isometry `L`, then for `s < 2` the image under
`φ` of the points `‖z‖ ≤ s` is the image under `e.symm` of the closed ball of radius `s * r`
about `c`. -/
theorem image_norm_le_of_apply_eq (hφ : ∀ z, φ z = e.symm (c + r • L z)) (hr : 0 < r) {s : ℝ}
    (hs : s < 2) : φ '' {z | ‖(z : ℂ)‖ ≤ s} = e.symm '' Metric.closedBall c (s * r) := by
  rw [show ⇑φ = e.symm ∘ (fun w ↦ c + r • L w) ∘ (↑) from funext hφ, Set.image_comp,
    Set.image_comp, image_val_setOfPred_norm_le hs, L.image_add_smul_closedBall c hr]

/-- If `φ z = e.symm (c + r • L z)` for a linear isometry `L`, then the image of `φ` is the image
under `e.symm` of the open ball of radius `2 * r` about `c`. -/
theorem range_of_apply_eq (hφ : ∀ z, φ z = e.symm (c + r • L z)) (hr : 0 < r) :
    Set.range φ = e.symm '' Metric.ball c (2 * r) := by
  rw [← image_norm_lt_of_apply_eq hφ hr le_rfl, ← Set.image_univ]
  congr 1
  exact (Set.eq_univ_of_forall fun z ↦ mem_ball_iff.1 z.property).symm

/-- If `φ z = e.symm (c + r • L z)` for a linear isometry `L`, and the ball of radius `2 * r`
about `c` lies in the target of `e`, then on the image of `φ` the coordinate of `φ` is
`x ↦ L⁻¹ (r⁻¹ • (e x - c))`. -/
theorem coord_eq_of_apply_eq (hφ : ∀ z, φ z = e.symm (c + r • L z)) (hr : 0 < r)
    (hc : Metric.ball c (2 * r) ⊆ e.target) {x : M} (hx : x ∈ Set.range φ) :
    φ.coord x = L.symm (r⁻¹ • (e x - c)) := by
  obtain ⟨z, rfl⟩ := hx
  have hz : c + r • L z ∈ e.target := hc (add_smul_mem_ball_two_mul L c hr z)
  rw [coord_apply, hφ, e.right_inv hz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne',
    one_smul, LinearIsometryEquiv.symm_apply_apply]

/-- If `φ z = e.symm (c + r • L z)` for a linear isometry `L`, the ball of radius `2 * r` about
`c` lies in the target of `e`, and `e` is `Cⁿ` on its source for a model `I` of `M`, then the
coordinate of `φ` is `Cⁿ` on the image of `φ`. -/
theorem contMDiffOn_coord_of_apply_eq {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [ChartedSpace HM M]
    {n : WithTop ℕ∞} (hφ : ∀ z, φ z = e.symm (c + r • L z)) (hr : 0 < r)
    (hc : Metric.ball c (2 * r) ⊆ e.target) (he : ContMDiffOn I 𝓘(ℝ, F) n e e.source) :
    ContMDiffOn I 𝓘(ℝ, ℂ) n φ.coord (Set.range φ) := by
  have hA : ContDiff ℝ n fun y : F ↦ L.symm (r⁻¹ • (y - c)) :=
    L.symm.toContinuousLinearEquiv.contDiff.comp
      ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  refine ((hA.contMDiff.comp_contMDiffOn he).mono ?_).congr
    fun x hx ↦ coord_eq_of_apply_eq hφ hr hc hx
  rw [range_of_apply_eq hφ hr]
  rintro _ ⟨y, hy, rfl⟩
  exact e.map_target (hc hy)

omit [T2Space M] in
/-- For a linear isometry `L : ℂ ≃ₗᵢ[ℝ] F` and `r > 0`, if `e.symm` is `Cⁿ` on the ball of radius
`2 * r` about `c` for a model `I` of `M`, then `w ↦ e.symm (c + r • L w)` is `Cⁿ` on the ball of
radius `2` of `ℂ`. -/
theorem contMDiffOn_symm_add_smul {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [ChartedSpace HM M]
    {n : WithTop ℕ∞} (L : ℂ ≃ₗᵢ[ℝ] F) (hr : 0 < r)
    (he : ContMDiffOn 𝓘(ℝ, F) I n e.symm (Metric.ball c (2 * r))) :
    ContMDiffOn 𝓘(ℝ, ℂ) I n (fun w : ℂ ↦ e.symm (c + r • L w)) (ball : Set ℂ) :=
  he.comp (contDiff_const.add
      (L.toContinuousLinearEquiv.contDiff.const_smul r)).contMDiff.contMDiffOn
    fun z hz ↦ add_smul_mem_ball_two_mul L c hr ⟨z, hz⟩

/-- If `φ z = e.symm (c + r • L z)` for a linear isometry `L`, and `e.symm` is `Cⁿ` on the ball
of radius `2 * r` about `c` for a model `I` of `M`, then `φ` is `Cⁿ` as a map from the ball of
`ℂ`. -/
theorem contMDiff_of_apply_eq {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [ChartedSpace HM M]
    {n : WithTop ℕ∞} (hφ : ∀ z, φ z = e.symm (c + r • L z)) (hr : 0 < r)
    (he : ContMDiffOn 𝓘(ℝ, F) I n e.symm (Metric.ball c (2 * r))) :
    ContMDiff 𝓘(ℝ, ℂ) I n φ :=
  ((contMDiffOn_symm_add_smul L hr he).comp_contMDiff contMDiff_subtypeVal
    Subtype.property).congr hφ

end CoordinateDisc

/-! ### Coordinate discs from oriented charts -/

namespace CoordinateDisc

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) 1 M] {o : Manifold.Orientation (𝓡 2) M (Fin 2)}

/-- The linear part `w ↦ (r / 2) (re w, im w)` of the parametrization of a coordinate disc from a
chart. -/
private def ofChartLinearEquiv {r : ℝ} (hr : 0 < r) : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (r / 2) (by positivity)))

/-- The affine homeomorphism `w ↦ c + (r / 2) (re w, im w)`, which sends the ball of radius `2`
into the ball of radius `r` about `c` (`add_half_smul_mem_ball`). -/
private def ofChartHomeomorph (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (ofChartLinearEquiv hr).toHomeomorph.trans (Homeomorph.addLeft c)

private theorem ofChartHomeomorph_apply (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (w : ℂ) : ofChartHomeomorph c hr w = c + (r / 2) • Complex.orthonormalBasisOneI.repr w :=
  (rfl)

private theorem hasFDerivAt_ofChartHomeomorph_symm (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ofChartHomeomorph c hr).symm
      ((ofChartLinearEquiv hr).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) y := by
  have h := ((ofChartLinearEquiv hr).symm.hasFDerivAt (x := -c + y)).comp y
    ((hasFDerivAt_id y).const_add (-c))
  rwa [ContinuousLinearMap.comp_id] at h

private theorem hasFDerivAt_ofChartHomeomorph (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (w : ℂ) :
    HasFDerivAt (ofChartHomeomorph c hr)
      ((ofChartLinearEquiv hr) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) w :=
  -- By definition, `ofChartHomeomorph c hr` is `ofChartLinearEquiv hr` followed by `c + ·`.
  ((ofChartLinearEquiv hr).hasFDerivAt (x := w)).const_add c

/-- The linear part of the parametrization carries the standard orientation of `ℂ` to that of
`ℝ²`: it is `Complex.orthonormalBasisOneI.repr` followed by a positive homothety. -/
private theorem orientation_map_ofChartLinearEquiv {r : ℝ} (hr : 0 < r) :
    Complex.orientation.map (Fin 2) (ofChartLinearEquiv hr).toLinearEquiv =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := by
  have hs : ((ContinuousLinearEquiv.smulLeft (Units.mk0 (r / 2) (by positivity))) :
      EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearEquiv =
        LinearEquiv.smulOfNeZero ℝ _ (r / 2) (by positivity) := by
    ext
    simp
  -- The underlying linear equivalence of `Complex.orthonormalBasisOneI.repr`, through either
  -- coercion.
  have hrepr : Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toLinearEquiv =
      Complex.orthonormalBasisOneI.repr.toLinearEquiv :=
    (rfl)
  rw [ofChartLinearEquiv, ContinuousLinearEquiv.trans_toLinearEquiv, Orientation.map_trans,
    hrepr, Complex.orientation_map_orthonormalBasisOneI_repr, hs,
    Orientation.map_smulOfNeZero_of_pos _ (by positivity)]

/-- **The parametrization of a coordinate disc from a chart preserves orientation.** For `r > 0`,
the map `w ↦ c + (r / 2) (re w, im w)` from the ball of radius `2` of `ℂ` to `ℝ²` preserves
orientation at every point, from the standard orientation of `ℂ` restricted to the ball to the
standard orientation of `ℝ²`. -/
theorem isOrientationPreservingAt_add_smul_orthonormalBasisOneI_repr
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (z : ball) :
    Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.complex.restrict ball)
      (Manifold.Orientation.euclideanSpace 2)
      (fun w : ball ↦ c + (r / 2) • Complex.orthonormalBasisOneI.repr (w : ℂ)) z := by
  have hf : (fun w : ball ↦ c + (r / 2) • Complex.orthonormalBasisOneI.repr (w : ℂ)) =
      ofChartHomeomorph c hr ∘ Subtype.val :=
    funext fun w ↦ (ofChartHomeomorph_apply c hr w).symm
  rw [hf]
  refine Manifold.Orientation.IsOrientationPreservingAt.comp ?_
    (Manifold.Orientation.isOrientationPreservingAt_restrict _ ball z)
  refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _ _ _
    (ofChartLinearEquiv hr) (hasFDerivAt_ofChartHomeomorph c hr z).hasMFDerivAt.mfderiv.symm).2 ?_
  rw [Manifold.Orientation.orientationAt_complex, Manifold.Orientation.orientationAt_euclideanSpace]
  exact orientation_map_ofChartLinearEquiv hr

/-- At a point `x` where the chart `e` preserves orientation, the local orientation of `o` is the
one selected by the standard orientation of `ℂ` in `e` read through the parametrization. -/
private theorem toHomologicalOrientation_apply_ofChart
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) {x : M}
    (he : o.IsOrientationPreservingAt (Manifold.Orientation.euclideanSpace 2) e x)
    (hx : x ∈ (e.transHomeomorph (ofChartHomeomorph c hr).symm).source) :
    o.toHomologicalOrientation finrank_euclideanSpace_fin x =
      (e.transHomeomorph (ofChartHomeomorph c hr).symm).localOrientationOfOrientedChart hx
        Complex.orientation Complex.finrank_real_complex := by
  obtain ⟨D, hD, hω⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 he
  -- `D` is the derivative of `e` at `x`, between tangent spaces that are `ℝ²`.
  let D' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := D
  have hfd : HasFDerivAt (e ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm)
      (D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (chartAt (EuclideanSpace ℝ (Fin 2)) x x) :=
    TauCeti.hasMFDerivAt_iff_hasFDerivAt_comp_chartAt_symm.1
      (hD ▸ (mdifferentiableAt_of_isInvertible_mfderiv ⟨D, hD⟩).hasMFDerivAt)
  have h := (hasFDerivAt_ofChartHomeomorph_symm c hr _).comp _ hfd
  rw [ContinuousLinearEquiv.comp_coe] at h
  refine Manifold.Orientation.toHomologicalOrientation_apply_eq_localOrientationOfOrientedChart
    finrank_euclideanSpace_fin o Complex.finrank_real_complex _ hx _ h ?_
  -- The orientation of `ℝ²` that `D` gives goes to that of `ℂ`.
  have key (ω : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
      (hω : ω.map (Fin 2) D'.toLinearEquiv =
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) :
      ω.map (Fin 2) (D'.trans (ofChartLinearEquiv hr).symm).toLinearEquiv =
        Complex.orientation := by
    rw [ContinuousLinearEquiv.trans_toLinearEquiv, ContinuousLinearEquiv.toLinearEquiv_symm,
      Orientation.map_trans, hω, ← Orientation.map_symm, Equiv.symm_apply_eq,
      orientation_map_ofChartLinearEquiv]
  exact key _ (hω.trans (Manifold.Orientation.orientationAt_euclideanSpace 2 _))

/-- **The coordinate disc of an oriented chart.** Let `e` be a chart of a smoothly oriented surface
`M` that preserves orientation at every point of its source, from `o` to the standard orientation
of `ℝ²`, and let the ball of radius `r` about `c` lie in its target. Then
`z ↦ e.symm (c + (r / 2) (re z, im z))` is a coordinate disc for `o.toHomologicalOrientation`,
with centre `e.symm c` (`ofChart_apply_zero`). The identification `z ↦ (re z, im z)`
(`Complex.orthonormalBasisOneI.repr`) carries the standard
orientation of `ℂ` to that of `ℝ²`. -/
def ofChart (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hc : Metric.ball c r ⊆ e.target)
    (he : ∀ x ∈ e.source,
      o.IsOrientationPreservingAt (Manifold.Orientation.euclideanSpace 2) e x) :
    CoordinateDisc (o.toHomologicalOrientation finrank_euclideanSpace_fin) where
  toFun z := e.symm (ofChartHomeomorph c hr z)
  isOpenEmbedding' := by
    refine e.symm.isOpenEmbedding_comp ((ofChartHomeomorph c hr).isOpenEmbedding.comp
      ball.isOpen.isOpenEmbedding_subtypeVal) ?_
    rintro _ ⟨z, rfl⟩
    simp only [ofChartHomeomorph_apply]
    exact hc (add_half_smul_mem_ball _ c hr z)
  localOrientationEquiv_apply' z := by
    have hmem (w : ball) : ofChartHomeomorph c hr w ∈ e.target := by
      rw [ofChartHomeomorph_apply]
      exact hc (add_half_smul_mem_ball _ c hr w)
    have hz := hmem z
    have hx : e.symm (ofChartHomeomorph c hr z) ∈
        (e.transHomeomorph (ofChartHomeomorph c hr).symm).source := by
      simpa using e.map_target hz
    apply Subtype.ext
    rw [toHomologicalOrientation_apply_ofChart e c hr (he _ (e.map_target hz)) hx,
      TauCeti.complexHomologicalOrientation_apply, IsOpenEmbedding.coe_localOrientationEquiv,
      localHomologyIsoOfIsOpenEmbedding_hom]
    -- Read through the parametrization, `e` sends the disc to the inclusion of the ball.
    refine OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart _ _ _ _ _
      (mem_chart_source ℂ z) hx (Filter.Eventually.of_forall fun w ↦ ?_) _
    simp [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe,
      e.right_inv (hmem w)]

private theorem ofChart_apply_eq (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hc : Metric.ball c r ⊆ e.target)
    (he : ∀ x ∈ e.source,
      o.IsOrientationPreservingAt (Manifold.Orientation.euclideanSpace 2) e x) (z : ball) :
    ofChart e hr hc he z = e.symm (ofChartHomeomorph c hr z) :=
  (rfl)

/-- The coordinate disc of a chart is `z ↦ e.symm (c + (r / 2) (re z, im z))`. -/
@[simp]
theorem ofChart_apply (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hc : Metric.ball c r ⊆ e.target)
    (he : ∀ x ∈ e.source,
      o.IsOrientationPreservingAt (Manifold.Orientation.euclideanSpace 2) e x) (z : ball) :
    ofChart e hr hc he z = e.symm (c + (r / 2) • Complex.orthonormalBasisOneI.repr z) :=
  (ofChart_apply_eq e hr hc he z).trans (congrArg e.symm (ofChartHomeomorph_apply c hr z))

/-- The coordinate of the coordinate disc of a chart `e` of the maximal `Cⁿ` atlas is `Cⁿ` on its
range: there it is `e` followed by an affine map. -/
theorem contMDiffOn_coord_ofChart {n : WithTop ℕ∞} [IsManifold (𝓡 2) n M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))) {c : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr : 0 < r) (hc : Metric.ball c r ⊆ e.target)
    (he : ∀ x ∈ e.source,
      o.IsOrientationPreservingAt (Manifold.Orientation.euclideanSpace 2) e x)
    (he' : e ∈ IsManifold.maximalAtlas (𝓡 2) n M) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) n (ofChart e hr hc he).coord (Set.range (ofChart e hr hc he)) :=
  contMDiffOn_coord_of_apply_eq (L := Complex.orthonormalBasisOneI.repr)
    (ofChart_apply e hr hc he) (half_pos hr) (by rwa [mul_div_cancel₀ r two_ne_zero])
    (contMDiffOn_of_mem_maximalAtlas he')

omit [T2Space M] [IsManifold (𝓡 2) 1 M] in
/-- For a chart `e` of the maximal `Cⁿ` atlas of `M` and a ball `B(c, r)` in its target, the map
`z ↦ e.symm (c + (r / 2) (re z, im z))` is `Cⁿ` on the ball of radius `2` of `ℂ`. On that ball
it is the coordinate disc `ofChart e hr hc he` (`ofChart_apply`). -/
theorem contMDiffOn_symm_add_smul_orthonormalBasisOneI_repr {n : WithTop ℕ∞}
    [IsManifold (𝓡 2) n M] (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hc : Metric.ball c r ⊆ e.target)
    (he' : e ∈ IsManifold.maximalAtlas (𝓡 2) n M) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) n
      (fun z : ℂ ↦ e.symm (c + (r / 2) • Complex.orthonormalBasisOneI.repr z)) (ball : Set ℂ) :=
  contMDiffOn_symm_add_smul Complex.orthonormalBasisOneI.repr (half_pos hr)
    ((contMDiffOn_symm_of_mem_maximalAtlas he').mono (by rwa [mul_div_cancel₀ r two_ne_zero]))

/-- The coordinate disc of a chart `e` of the maximal `Cⁿ` atlas of `M` is `Cⁿ`. -/
theorem contMDiff_ofChart {n : WithTop ℕ∞} [IsManifold (𝓡 2) n M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))) {c : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr : 0 < r) (hc : Metric.ball c r ⊆ e.target)
    (he : ∀ x ∈ e.source,
      o.IsOrientationPreservingAt (Manifold.Orientation.euclideanSpace 2) e x)
    (he' : e ∈ IsManifold.maximalAtlas (𝓡 2) n M) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) n (ofChart e hr hc he) :=
  ((contMDiffOn_symm_add_smul_orthonormalBasisOneI_repr e hr hc he').comp_contMDiff
    contMDiff_subtypeVal Subtype.property).congr fun z ↦ (ofChart_apply e hr hc he z).symm

/-- The centre of the coordinate disc of a chart is `e.symm c`. -/
theorem ofChart_apply_zero (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hc : Metric.ball c r ⊆ e.target)
    (he : ∀ x ∈ e.source,
      o.IsOrientationPreservingAt (Manifold.Orientation.euclideanSpace 2) e x) :
    ofChart e hr hc he 0 = e.symm c := by
  simp

/-- The closed disc of the coordinate disc of a chart is the image under `e.symm` of the closed
ball of radius `r / 2` about `c`. -/
@[simp]
theorem disc_ofChart (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hc : Metric.ball c r ⊆ e.target)
    (he : ∀ x ∈ e.source,
      o.IsOrientationPreservingAt (Manifold.Orientation.euclideanSpace 2) e x) :
    (ofChart e hr hc he).disc = e.symm '' Metric.closedBall c (r / 2) := by
  rw [disc_def, image_norm_le_of_apply_eq (L := Complex.orthonormalBasisOneI.repr)
    (ofChart_apply e hr hc he) (half_pos hr) one_lt_two, one_mul]

/-- The open disc of the coordinate disc of a chart is the image under `e.symm` of the open ball
of radius `r / 2` about `c`. -/
@[simp]
theorem openDisc_ofChart (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hc : Metric.ball c r ⊆ e.target)
    (he : ∀ x ∈ e.source,
      o.IsOrientationPreservingAt (Manifold.Orientation.euclideanSpace 2) e x) :
    (ofChart e hr hc he).openDisc = e.symm '' Metric.ball c (r / 2) := by
  rw [openDisc_def, image_norm_lt_of_apply_eq (L := Complex.orthonormalBasisOneI.repr)
    (ofChart_apply e hr hc he) (half_pos hr) one_le_two, one_mul]

/-- The image of the coordinate disc of a chart is the image under `e.symm` of the ball of radius
`r` about `c`. -/
@[simp]
theorem range_ofChart (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hc : Metric.ball c r ⊆ e.target)
    (he : ∀ x ∈ e.source,
      o.IsOrientationPreservingAt (Manifold.Orientation.euclideanSpace 2) e x) :
    Set.range (ofChart e hr hc he) = e.symm '' Metric.ball c r := by
  rw [range_of_apply_eq (L := Complex.orthonormalBasisOneI.repr) (ofChart_apply e hr hc he)
    (half_pos hr), mul_div_cancel₀ r two_ne_zero]

/-- The image of the coordinate disc of a chart lies in the source of the chart. -/
theorem range_ofChart_subset_source (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hc : Metric.ball c r ⊆ e.target)
    (he : ∀ x ∈ e.source,
      o.IsOrientationPreservingAt (Manifold.Orientation.euclideanSpace 2) e x) :
    Set.range (ofChart e hr hc he) ⊆ e.source := by
  rw [range_ofChart]
  exact (e.mapsTo_symm.mono_left hc).image_subset

end CoordinateDisc
end SymplecticGeometry

end
