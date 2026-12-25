/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.PL.Map
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import SymplecticGeometry.Topology.PL.Triangulation.Prod
import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# The corner-rounding map of the plane

Collars of the boundaries of two spaces give a collar of the boundary of their product by
rounding the corner where the two collars meet. This file gives the piecewise-linear map of the
plane that does it, stated without cells.

The map `SymplecticGeometry.cornerRounding` is the homeomorphism of `ℝ × ℝ` given by
`(x, y) ↦ (y, max x (y + x / 2))`, with inverse `(a, b) ↦ (min b (2 * (b - a)), a)`. The line
`y = x / 2` cuts the plane into two closed half-planes, and the map is affine on each: it is
`(x, y) ↦ (y, x)` where `y ≤ x / 2` (`SymplecticGeometry.cornerRounding_of_le`) and
`(x, y) ↦ (y, y + x / 2)` where `x / 2 ≤ y` (`SymplecticGeometry.cornerRounding_of_ge`). So it is
piecewise linear, and so is its inverse (`SymplecticGeometry.isPLOn_cornerRounding`,
`SymplecticGeometry.isPLOn_cornerRounding_symm`).

On the rectangle `[0, 1] × [0, 1/2]`, cut by its diagonal through `(0, 0)` into two triangles, it
is the map affine on each triangle that sends the corners `(0, 0)`, `(1, 0)`, `(0, 1/2)`,
`(1, 1/2)` to `(0, 0)`, `(0, 1)`, `(1/2, 1/2)`, `(1/2, 1)`. It carries the rectangle onto the
trapezoid `{(a, b) | 0 ≤ a ≤ 1/2, a ≤ b ≤ 1}`
(`SymplecticGeometry.image_cornerRounding_Icc_prod_Icc`), and its values on three edges of the
rectangle are `(b, 0) ↦ (0, b)`, `(1, u) ↦ (u, 1)` and `(0, u) ↦ (u, u)`
(`SymplecticGeometry.cornerRounding_mk_zero`, `SymplecticGeometry.cornerRounding_one_mk`,
`SymplecticGeometry.cornerRounding_zero_mk`). These are what the gluing of two collars uses.

Along the side of the corner where one collar runs at depth `u / 4`, the other collar is pushed
inwards: its parameter `b` becomes `max b (u / 4 + b / 2)`, the second coordinate of
`cornerRounding (b, u / 4)`. On the standard `1`-simplex `Δ¹`, parametrized by the unit interval
through `Convexity.StdSimplex.homeomorphI`, this is `SymplecticGeometry.collarPushParam`. For a
fixed time `u` it is strictly increasing in `b`
(`SymplecticGeometry.collarPushParam_injective`), the identity at `u = 0`
(`SymplecticGeometry.collarPushParam_single_zero`) and for `b ≥ 1/2`
(`SymplecticGeometry.collarPushParam_of_le`), and it is piecewise linear from the product
triangulation of `Δ¹ × Δ¹` to that of `Δ¹` (`SymplecticGeometry.isPLMap_collarPushParam`).

Tau Ceti's `TauCeti.quadrantFoldHomeomorph`, `(a, b, z) ↦ (min a b, a - b, z)`, is a corner fold
of another shape. It is a homeomorphism of `ℝ × (ℝ × E)` for an arbitrary topological space `E`,
with no statement of piecewise linearity, and composing it with affine maps to get the values
above would take more than the direct definition, so the map is defined directly.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

open Set TauCeti

namespace SymplecticGeometry

/-- The affine map `(x, y) ↦ (y, x)`: the corner-rounding map where `y ≤ x / 2`, and its inverse
where `2 * a ≤ b`. -/
private noncomputable def cornerRoundingSwap : ℝ × ℝ →ᴬ[ℝ] ℝ × ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).toContinuousAffineMap

/-- The affine map `(x, y) ↦ (y, y + x / 2)`: the corner-rounding map where `x / 2 ≤ y`. -/
private noncomputable def cornerRoundingAbove : ℝ × ℝ →ᴬ[ℝ] ℝ × ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ +
    (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)).toContinuousAffineMap

/-- The affine map `(a, b) ↦ (2 * (b - a), a)`: the inverse of the corner-rounding map where
`b ≤ 2 * a`. -/
private noncomputable def cornerRoundingSymmBelow : ℝ × ℝ →ᴬ[ℝ] ℝ × ℝ :=
  (((2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ)).toContinuousAffineMap

/-- The functional `(x, y) ↦ y - x / 2`. -/
private noncomputable def cornerRoundingSide : ℝ × ℝ →ᴬ[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ -
    (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap

/-- The functional `(a, b) ↦ 2 * a - b`. -/
private noncomputable def cornerRoundingSymmSide : ℝ × ℝ →ᴬ[ℝ] ℝ :=
  ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap

private theorem cornerRoundingSwap_apply (p : ℝ × ℝ) : cornerRoundingSwap p = (p.2, p.1) := by
  simp [cornerRoundingSwap]

private theorem cornerRoundingAbove_apply (p : ℝ × ℝ) :
    cornerRoundingAbove p = (p.2, p.2 + p.1 / 2) := by
  simp [cornerRoundingAbove, div_eq_inv_mul]

private theorem cornerRoundingSymmBelow_apply (q : ℝ × ℝ) :
    cornerRoundingSymmBelow q = (2 * (q.2 - q.1), q.1) := by
  simp [cornerRoundingSymmBelow]

private theorem cornerRoundingSide_apply (p : ℝ × ℝ) :
    cornerRoundingSide p = p.2 - p.1 / 2 := by
  simp [cornerRoundingSide, div_eq_inv_mul]

private theorem cornerRoundingSymmSide_apply (q : ℝ × ℝ) :
    cornerRoundingSymmSide q = 2 * q.1 - q.2 := by
  simp [cornerRoundingSymmSide]

/-- The corner-rounding map: the homeomorphism `(x, y) ↦ (y, max x (y + x / 2))` of the plane,
with inverse `(a, b) ↦ (min b (2 * (b - a)), a)`. It is affine on each side of the line
`y = x / 2`, and carries the rectangle `[0, 1] × [0, 1/2]` onto the trapezoid
`{(a, b) | 0 ≤ a ≤ 1/2, a ≤ b ≤ 1}`. -/
noncomputable def cornerRounding : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.2, max p.1 (p.2 + p.1 / 2))
  invFun q := (min q.2 (2 * (q.2 - q.1)), q.1)
  left_inv p := by
    obtain ⟨x, y⟩ := p
    ext
    · rcases le_total y (x / 2) with h | h
      · simp only [max_eq_left (by linarith : y + x / 2 ≤ x)]
        exact min_eq_left (by linarith)
      · simp only [max_eq_right (by linarith : x ≤ y + x / 2)]
        rw [min_eq_right (by linarith)]
        ring
    · rfl
  right_inv q := by
    obtain ⟨a, b⟩ := q
    ext
    · rfl
    · rcases le_total (2 * a) b with h | h
      · simp only [min_eq_left (by linarith : b ≤ 2 * (b - a))]
        exact max_eq_left (by linarith)
      · simp only [min_eq_right (by linarith : 2 * (b - a) ≤ b)]
        rw [max_eq_right (by linarith)]
        ring
  continuous_toFun :=
    continuous_snd.prodMk (continuous_fst.max (continuous_snd.add (continuous_fst.div_const _)))
  continuous_invFun :=
    (continuous_snd.min (continuous_const.mul (continuous_snd.sub continuous_fst))).prodMk
      continuous_fst

@[simp]
theorem cornerRounding_apply (p : ℝ × ℝ) :
    cornerRounding p = (p.2, max p.1 (p.2 + p.1 / 2)) :=
  (rfl)

@[simp]
theorem cornerRounding_symm_apply (q : ℝ × ℝ) :
    cornerRounding.symm q = (min q.2 (2 * (q.2 - q.1)), q.1) :=
  (rfl)

/-- Where `y ≤ x / 2`, the corner-rounding map is `(x, y) ↦ (y, x)`. -/
theorem cornerRounding_of_le {p : ℝ × ℝ} (hp : p.2 ≤ p.1 / 2) :
    cornerRounding p = (p.2, p.1) := by
  rw [cornerRounding_apply, max_eq_left (by linarith)]

/-- Where `x / 2 ≤ y`, the corner-rounding map is `(x, y) ↦ (y, y + x / 2)`. -/
theorem cornerRounding_of_ge {p : ℝ × ℝ} (hp : p.1 / 2 ≤ p.2) :
    cornerRounding p = (p.2, p.2 + p.1 / 2) := by
  rw [cornerRounding_apply, max_eq_right (by linarith)]

/-- The corner-rounding map is piecewise linear. -/
theorem isPLOn_cornerRounding : IsPLOn cornerRounding univ := by
  refine isPLOn_of_inter_of_inter (isConvexPolyhedron_setOf_le cornerRoundingSide)
    (isConvexPolyhedron_setOf_le (-cornerRoundingSide)) (fun p _ => ?_)
    ((isPLOn_continuousAffineMap cornerRoundingSwap _).congr fun p hp => ?_)
    ((isPLOn_continuousAffineMap cornerRoundingAbove _).congr fun p hp => ?_)
  · simpa using le_total (cornerRoundingSide p) 0
  · have hp : p.2 - p.1 / 2 ≤ 0 := cornerRoundingSide_apply p ▸ hp.2
    rw [cornerRoundingSwap_apply, cornerRounding_of_le (by linarith)]
  · have hp : -(p.2 - p.1 / 2) ≤ 0 := cornerRoundingSide_apply p ▸ hp.2
    rw [cornerRoundingAbove_apply, cornerRounding_of_ge (by linarith)]

/-- The inverse of the corner-rounding map is piecewise linear. -/
theorem isPLOn_cornerRounding_symm : IsPLOn cornerRounding.symm univ := by
  refine isPLOn_of_inter_of_inter (isConvexPolyhedron_setOf_le cornerRoundingSymmSide)
    (isConvexPolyhedron_setOf_le (-cornerRoundingSymmSide)) (fun q _ => ?_)
    ((isPLOn_continuousAffineMap cornerRoundingSwap _).congr fun q hq => ?_)
    ((isPLOn_continuousAffineMap cornerRoundingSymmBelow _).congr fun q hq => ?_)
  · simpa using le_total (cornerRoundingSymmSide q) 0
  · have hq : 2 * q.1 - q.2 ≤ 0 := cornerRoundingSymmSide_apply q ▸ hq.2
    rw [cornerRoundingSwap_apply, cornerRounding_symm_apply, min_eq_left (by linarith)]
  · have hq : -(2 * q.1 - q.2) ≤ 0 := cornerRoundingSymmSide_apply q ▸ hq.2
    rw [cornerRoundingSymmBelow_apply, cornerRounding_symm_apply, min_eq_right (by linarith)]

/-- The corner-rounding map sends `(b, 0)` to `(0, b)` for `0 ≤ b`: it carries the edge
`[0, 1] × {0}` of the rectangle onto the edge `{0} × [0, 1]` of the trapezoid. -/
theorem cornerRounding_mk_zero {b : ℝ} (hb : 0 ≤ b) : cornerRounding (b, 0) = (0, b) :=
  cornerRounding_of_le (by simp only; linarith)

/-- The corner-rounding map sends `(1, u)` to `(u, 1)` for `u ≤ 1/2`: it carries the edge
`{1} × [0, 1/2]` of the rectangle onto the edge `[0, 1/2] × {1}` of the trapezoid. -/
theorem cornerRounding_one_mk {u : ℝ} (hu : u ≤ 1 / 2) : cornerRounding (1, u) = (u, 1) :=
  cornerRounding_of_le hu

/-- The corner-rounding map sends `(0, u)` to `(u, u)` for `0 ≤ u`: it carries the edge
`{0} × [0, 1/2]` of the rectangle onto the diagonal edge of the trapezoid. -/
theorem cornerRounding_zero_mk {u : ℝ} (hu : 0 ≤ u) : cornerRounding (0, u) = (u, u) := by
  rw [cornerRounding_of_ge (by simpa using hu)]
  simp

/-- The corner-rounding map carries the rectangle `[0, 1] × [0, 1/2]` onto the trapezoid
`{(a, b) | 0 ≤ a ≤ 1/2, a ≤ b ≤ 1}`. -/
theorem image_cornerRounding_Icc_prod_Icc :
    cornerRounding '' (Icc 0 1 ×ˢ Icc 0 (1 / 2)) =
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 1 / 2 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1} := by
  rw [cornerRounding.image_eq_preimage_symm]
  ext ⟨a, b⟩
  simp only [mem_preimage, cornerRounding_symm_apply, mem_prod, mem_Icc, le_min_iff,
    min_le_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨-, h2⟩, h3⟩, h4, h5⟩
    refine ⟨h4, h5, by linarith, ?_⟩
    rcases h3 with h3 | h3 <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, Or.inl h4⟩, h1, h2⟩

/-! ### Pushing the parameter of a collar -/

open Convexity AbstractSimplicialComplex

/-- The **push of a collar parameter** by a time `u`: the point of the standard `1`-simplex `Δ¹`
with parameter `max b (u / 4 + b / 2)`, the second coordinate of `cornerRounding (b, u / 4)`,
where `b` and `u` are the parameters of the two given points of `Δ¹` in the unit interval
(`Convexity.StdSimplex.homeomorphI`). For a fixed time it is a strictly increasing map of
`[0, 1]` into itself, the identity at time `0` and on `[1/2, 1]`. -/
noncomputable def collarPushParam (p : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    StdSimplex ℝ (Fin 2) :=
  StdSimplex.homeomorphI.symm ⟨max (StdSimplex.homeomorphI p.1 : ℝ)
      ((StdSimplex.homeomorphI p.2 : ℝ) / 4 + (StdSimplex.homeomorphI p.1 : ℝ) / 2), by
    obtain ⟨hb₀, hb₁⟩ := (StdSimplex.homeomorphI p.1).property
    obtain ⟨-, hu₁⟩ := (StdSimplex.homeomorphI p.2).property
    exact ⟨le_max_of_le_left hb₀, max_le hb₁ (by linarith)⟩⟩

/-- The parameter of the push of a collar parameter `b` by a time `u` is
`max b (u / 4 + b / 2)`. -/
@[simp]
theorem coe_homeomorphI_collarPushParam (p : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)) :
    (StdSimplex.homeomorphI (collarPushParam p) : ℝ) =
      max (StdSimplex.homeomorphI p.1 : ℝ)
        ((StdSimplex.homeomorphI p.2 : ℝ) / 4 + (StdSimplex.homeomorphI p.1 : ℝ) / 2) := by
  rw [collarPushParam, Homeomorph.apply_symm_apply]

/-- The push of a collar parameter `b ≥ 1/2` is `b`, at every time. -/
theorem collarPushParam_of_le {p : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)}
    (hp : 1 / 2 ≤ (StdSimplex.homeomorphI p.1 : ℝ)) : collarPushParam p = p.1 := by
  refine StdSimplex.homeomorphI.injective (Subtype.ext ?_)
  rw [coe_homeomorphI_collarPushParam, max_eq_left]
  linarith [(StdSimplex.homeomorphI p.2).property.2]

/-- At time `0`, the push of a collar parameter is the identity. -/
@[simp]
theorem collarPushParam_single_zero (b : StdSimplex ℝ (Fin 2)) :
    collarPushParam (b, StdSimplex.single 0) = b := by
  refine StdSimplex.homeomorphI.injective (Subtype.ext ?_)
  rw [coe_homeomorphI_collarPushParam, StdSimplex.homeomorphI_single_zero, max_eq_left]
  simp only [Set.Icc.coe_zero]
  linarith [(StdSimplex.homeomorphI b).property.1]

/-- The push of the collar parameter `0` by a time `u` has parameter `u / 4`. -/
theorem coe_homeomorphI_collarPushParam_single_zero_left (u : StdSimplex ℝ (Fin 2)) :
    (StdSimplex.homeomorphI (collarPushParam (StdSimplex.single 0, u)) : ℝ) =
      (StdSimplex.homeomorphI u : ℝ) / 4 := by
  rw [coe_homeomorphI_collarPushParam, StdSimplex.homeomorphI_single_zero, Set.Icc.coe_zero,
    max_eq_right (by linarith [(StdSimplex.homeomorphI u).property.1])]
  ring

/-- For a fixed time, the push of a collar parameter is strictly increasing in the
parameter. -/
theorem collarPushParam_lt_collarPushParam {b b' : StdSimplex ℝ (Fin 2)}
    (h : (StdSimplex.homeomorphI b : ℝ) < StdSimplex.homeomorphI b') (u : StdSimplex ℝ (Fin 2)) :
    (StdSimplex.homeomorphI (collarPushParam (b, u)) : ℝ) <
      StdSimplex.homeomorphI (collarPushParam (b', u)) := by
  simp only [coe_homeomorphI_collarPushParam]
  exact max_lt_max h (by linarith)

/-- For a fixed time, the push of a collar parameter is injective in the parameter. -/
theorem collarPushParam_injective (u : StdSimplex ℝ (Fin 2)) :
    Function.Injective fun b => collarPushParam (b, u) := by
  intro b b' h
  refine StdSimplex.homeomorphI.injective (Subtype.ext ?_)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (collarPushParam_lt_collarPushParam hlt u).ne
      (congrArg (fun x => (StdSimplex.homeomorphI x : ℝ)) h)
  · exact (collarPushParam_lt_collarPushParam hlt u).ne'
      (congrArg (fun x => (StdSimplex.homeomorphI x : ℝ)) h)

/-- The push of a collar parameter is piecewise linear from the product of two standard
`1`-simplices to the standard `1`-simplex: in barycentric coordinates it is an affine map
composed with the corner-rounding map, which is piecewise linear (`isPLOn_cornerRounding`). -/
theorem isPLMap_collarPushParam :
    ((OrderedTriangulation.stdSimplex (Fin 2)).prod
      (OrderedTriangulation.stdSimplex (Fin 2))).IsPLMap
      (OrderedTriangulation.stdSimplex (Fin 2)) collarPushParam := by
  have h (y : Realization ((OrderedTriangulation.stdSimplex (Fin 2)).prod
      (OrderedTriangulation.stdSimplex (Fin 2))).K) :=
    OrderedTriangulation.coord_prod_e_eq_marginals (OrderedTriangulation.stdSimplex (Fin 2))
      (OrderedTriangulation.stdSimplex (Fin 2)) y
  simp only [OrderedTriangulation.marginals_apply, Prod.mk.injEq, OrderedTriangulation.coord_apply,
    OrderedTriangulation.coe_stdSimplex_e_symm_apply] at h
  -- The parameters of the two factors, and the corner-rounding map, in coordinates.
  let L : (Fin 2 ×ₗ Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.proj (1 : Fin 2)).comp (OrderedTriangulation.marginalFst
      (OrderedTriangulation.stdSimplex (Fin 2)) (OrderedTriangulation.stdSimplex (Fin 2)))).prod
      (((ContinuousLinearMap.proj (1 : Fin 2)).comp
        (OrderedTriangulation.marginalSnd (OrderedTriangulation.stdSimplex (Fin 2))
          (OrderedTriangulation.stdSimplex (Fin 2)))).smulRight (1 / 4 : ℝ))
  -- The affine map `r ↦ (1 - r, r)` onto the line of `Δ¹`.
  let B : ℝ →ᴬ[ℝ] (Fin 2 → ℝ) :=
    ContinuousAffineMap.lineMap (Pi.single 0 1) (Pi.single 1 1)
  refine OrderedTriangulation.isPLMap_iff.mpr ⟨B ∘ Prod.snd ∘ cornerRounding ∘ L, ?_, fun x => ?_⟩
  · refine (isPLOn_continuousAffineMap B univ).comp ?_ fun _ _ => mem_univ _
    refine ((isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
      univ).comp isPLOn_cornerRounding fun _ _ => mem_univ _).comp
      (isPLOn_continuousAffineMap L.toContinuousAffineMap _) fun _ _ => mem_univ _
  · obtain ⟨y', rfl⟩ := ((OrderedTriangulation.stdSimplex (Fin 2)).prod
      (OrderedTriangulation.stdSimplex (Fin 2))).e.surjective x
    rw [OrderedTriangulation.coord_e_apply]
    obtain ⟨h₁, h₂⟩ := h y'
    set q := ((OrderedTriangulation.stdSimplex (Fin 2)).prod
      (OrderedTriangulation.stdSimplex (Fin 2))).e y'
    have hL : L y'.val = ((StdSimplex.homeomorphI q.1 : ℝ),
        (StdSimplex.homeomorphI q.2 : ℝ) / 4) := by
      rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.proj_apply,
        StdSimplex.homeomorphI_apply_coe, StdSimplex.homeomorphI_apply_coe, smul_eq_mul,
        congrFun h₁ (1 : Fin 2), congrFun h₂ (1 : Fin 2)]
      exact Prod.ext rfl (div_eq_mul_one_div _ _).symm
    -- The two weights of the push, which sum to one.
    have hw₁ : (collarPushParam q).weights 1 = max (StdSimplex.homeomorphI q.1 : ℝ)
        ((StdSimplex.homeomorphI q.2 : ℝ) / 4 + (StdSimplex.homeomorphI q.1 : ℝ) / 2) := by
      rw [← StdSimplex.homeomorphI_apply_coe, coe_homeomorphI_collarPushParam]
    have hw : (collarPushParam q).weights 0 + (collarPushParam q).weights 1 = 1 :=
      (collarPushParam q).total_fin_two
    refine Eq.trans ?_ ((OrderedTriangulation.coord_apply _ _).trans (congrArg DFunLike.coe
      (OrderedTriangulation.coe_stdSimplex_e_symm_apply (collarPushParam q)))).symm
    refine funext fun i : Fin 2 => ?_
    simp only [Function.comp_apply, hL, cornerRounding_apply]
    fin_cases i
    · simp [B, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module]
      linarith
    · simp [B, hw₁, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module]

end SymplecticGeometry

end
