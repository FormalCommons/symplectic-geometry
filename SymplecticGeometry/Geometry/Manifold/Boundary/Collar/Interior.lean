/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
import SymplecticGeometry.Geometry.Manifold.Boundary.Charts
import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Collar coordinates on the interior

Let `W` be a manifold with boundary, modelled on the half-space `EuclideanHalfSpace (n + 1)`, and
`c : ∂W × [0, 1) → W` a `C^k` collar of its boundary. A collar point `c (x, t)` is an interior
point of `W` exactly when its depth `t` is positive. This file gives the inverse of the collar on
the interior of `W`, as Tau Ceti's charted interior `(𝓡∂ (n + 1)).interior W` over `ℝⁿ⁺¹`: on
the open subset `c.interiorRange` of the points covered by the collar, the collar
coordinates `c.interiorCoord` form a `C^k` local diffeomorphism into `∂W × [0, 1)` that
takes values of positive depth. Gluings of other manifolds to the interior of `W` along the
collar, such as attaching an end (`Boundary/Collar/End.lean`) or capping boundary circles with
discs (`Gluing/CapDiscs/Basic.lean`), are built on these coordinates.

In the other direction, the collar restricted to positive depth, `c.interiorMap`, is a map
between boundaryless models: from `∂W` times Tau Ceti's charted interior of `[0, 1)`, over
`ℝⁿ × ℝ¹`, to the charted interior of `W`, over `ℝⁿ⁺¹`. It is a `C^k` open embedding. Its
orientation sign is in `Boundary/Collar/Orientation.lean`.

Finally, `c.complCollar` reads `c` as a collar, in the sense of Tau Ceti's `TauCeti.IsCollar`, of
the complement of the range of the inclusion of the interior, with depths in the real interval
`[0, 1)`: the form of the boundary that Tau Ceti's relative fundamental class of a compact `W`
uses. It is `c` after the identification of that complement with `(𝓡∂ (n + 1)).boundary W`
(`ModelWithCorners.compl_range_subtypeVal_interior`) and `homeomorphNormalIioOpens`, as in Tau
Ceti's `TauCeti.SmoothCollar.isCollar`.

## Main definitions

* `TauCeti.SmoothCollar.interiorRange`: the part of the charted interior of `W`, over
  `ℝⁿ⁺¹`, covered by the collar.
* `TauCeti.SmoothCollar.interiorCoord`: the collar coordinates of a point of it.
* `TauCeti.SmoothCollar.interiorMap`: the collar on positive depth, into the charted interior of
  `W`.
* `TauCeti.SmoothCollar.complCollar`: the collar of the complement of the range of the inclusion
  of the interior.

## Main results

* `TauCeti.SmoothCollar.apply_mem_interior_iff_pos`: a collar point is interior exactly when
  its depth is positive, rather than nonzero as in Tau Ceti's
  `TauCeti.SmoothCollar.apply_mem_interior_iff`.
* `TauCeti.SmoothCollar.apply_interiorCoord`: the collar sends the collar coordinates of a
  point back to the point.
* `TauCeti.SmoothCollar.isLocalDiffeomorph_interiorCoord`: the collar coordinates are a
  smooth local diffeomorphism.
* `TauCeti.SmoothCollar.isOpenEmbedding_interiorMap`,
  `TauCeti.SmoothCollar.contMDiff_interiorMap`: the collar on positive depth is a `C^k` open
  embedding between the boundaryless models.
* `TauCeti.SmoothCollar.isCollar_complCollar`: `c.complCollar` is a collar.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 4, §6 (collars).
-/

public section

open Set Function TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.SmoothCollar
open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  {k : WithTop ℕ∞} (c : SmoothCollar n k W)

/-- A collar point lies in the interior exactly when its depth is positive. -/
theorem apply_mem_interior_iff_pos (p : ↥((𝓡∂ (n + 1)).boundary W) × normalIioOpens 1) :
    c p ∈ (𝓡∂ (n + 1)).interior W ↔ 0 < (p.2 : EuclideanHalfSpace 1).val 0 := by
  rw [apply_mem_interior_iff, ((p.2 : EuclideanHalfSpace 1).property).lt_iff_ne']

/-- The collar undoes the inverse of its diffeomorphism onto its image. -/
@[simp] theorem apply_diffeomorphOpensRange_symm (w : c.opensRange) :
    c (c.diffeomorphOpensRange.symm w) = w := by
  rw [← coe_diffeomorphOpensRange_apply, Diffeomorph.apply_symm_apply]

/-- The part of the charted interior of `W`, modelled on `ℝⁿ⁺¹`, covered by the
collar: the points `c (x, t)` with `t > 0`. -/
def interiorRange : Opens ((𝓡∂ (n + 1)).interior W) :=
  ⟨Subtype.val ⁻¹' range c, c.isOpen_range.preimage continuous_subtypeVal⟩

theorem mem_interiorRange {q : (𝓡∂ (n + 1)).interior W} :
    q ∈ c.interiorRange ↔ q.val ∈ range c := Iff.rfl

/-- A point of `c.interiorRange` lies in the image of the collar. -/
theorem val_mem_opensRange (q : c.interiorRange) : q.val.val ∈ c.opensRange :=
  c.mem_opensRange.2 (c.mem_interiorRange.1 q.property)

/-- The collar coordinates `(x, t)` of a point `c (x, t)` of the interior covered by the
collar. -/
def interiorCoord (q : c.interiorRange) :
    ↥((𝓡∂ (n + 1)).boundary W) × normalIioOpens 1 :=
  c.diffeomorphOpensRange.symm ⟨q.val.val, c.val_mem_opensRange q⟩

theorem interiorCoord_def (q : c.interiorRange) :
    c.interiorCoord q = c.diffeomorphOpensRange.symm ⟨q.val.val, c.val_mem_opensRange q⟩ :=
  (rfl)

@[simp] theorem apply_interiorCoord (q : c.interiorRange) :
    c (c.interiorCoord q) = q.val.val :=
  c.apply_diffeomorphOpensRange_symm _

/-- The collar coordinates of a point are the unique preimage of the point under the collar. -/
theorem interiorCoord_eq_iff {q : c.interiorRange}
    {p : ↥((𝓡∂ (n + 1)).boundary W) × normalIioOpens 1} :
    c.interiorCoord q = p ↔ c p = q.val.val :=
  ⟨fun h ↦ h ▸ c.apply_interiorCoord q,
    fun h ↦ c.injective (by rw [apply_interiorCoord, h])⟩

theorem continuous_interiorCoord : Continuous c.interiorCoord :=
  c.diffeomorphOpensRange.symm.continuous.comp
    (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _)

/-- The collar coordinates of a point of the interior have positive depth. -/
theorem interiorCoord_snd_pos (q : c.interiorRange) :
    0 < ((c.interiorCoord q).2 : EuclideanHalfSpace 1).val 0 := by
  rw [← apply_mem_interior_iff_pos, apply_interiorCoord]
  exact q.val.property

/-- The collar coordinates are a `C^k` local diffeomorphism from the interior, modelled on
`ℝⁿ⁺¹`, to `∂W × [0, 1)`. -/
theorem isLocalDiffeomorph_interiorCoord [IsManifold (𝓡∂ (n + 1)) 1 W] :
    IsLocalDiffeomorph (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) k c.interiorCoord := by
  intro q
  have hg : IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡∂ (n + 1)) k
      (fun q : c.interiorRange ↦ (⟨q.val.val, c.val_mem_opensRange q⟩ : c.opensRange)) q := by
    refine IsLocalDiffeomorphAt.subtypeVal_comp_iff.1 ?_
    exact (isLocalDiffeomorph_subtype_val q).comp
      (hg := (𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior' _)
  exact hg.comp (hg := c.diffeomorphOpensRange.symm.isLocalDiffeomorph _)

/-! ### The collar on positive depth between the boundaryless models -/

/-- The collar on positive depth, as a continuous map between boundaryless models: from `∂W`,
modelled on `ℝⁿ`, times Tau Ceti's charted interior `(0, 1)` of the depth segment `[0, 1)`,
modelled on `ℝ¹`, to the charted interior of `W`, modelled on `ℝⁿ⁺¹`. It sends `(x, t)` to
`c (x, t)`. -/
def interiorMap : C(↥((𝓡∂ (n + 1)).boundary W) × (𝓡∂ 1).interior (normalIioOpens 1),
    (𝓡∂ (n + 1)).interior W) where
  toFun p := ⟨c (p.1, p.2.val), (c.apply_mem_interior_iff_pos _).2
    (mem_interior_opens_iff.1 p.2.property)⟩
  continuous_toFun := (c.continuous.comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _

/-- As a point of `W`, the value of `c.interiorMap` at `(x, t)` is `c (x, t)`. -/
@[simp] theorem coe_interiorMap_apply
    (p : ↥((𝓡∂ (n + 1)).boundary W) × (𝓡∂ 1).interior (normalIioOpens 1)) :
    (c.interiorMap p : W) = c (p.1, p.2.val) :=
  (rfl)

/-- Followed by the inclusion of the interior, `c.interiorMap` is the collar after the inclusion
of the interior of the depth segment. -/
theorem subtypeVal_comp_interiorMap :
    Subtype.val ∘ c.interiorMap = c ∘ Prod.map id Subtype.val :=
  funext c.coe_interiorMap_apply

/-- The collar on positive depth is an open embedding into the charted interior of `W`. -/
theorem isOpenEmbedding_interiorMap : IsOpenEmbedding c.interiorMap := by
  refine .of_comp _
    ((𝓡∂ (n + 1)).isOpen_interior_of_finiteDimensional W).isOpenEmbedding_subtypeVal ?_
  rw [subtypeVal_comp_interiorMap]
  exact c.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap
    ((𝓡∂ 1).isOpen_interior one_ne_zero).isOpenEmbedding_subtypeVal)

/-- The collar on positive depth is `C^k` between the boundaryless models `ℝⁿ × ℝ¹` and
`ℝⁿ⁺¹`. -/
theorem contMDiff_interiorMap :
    ContMDiff ((𝓡 n).prod (𝓡 1)) (𝓡 (n + 1)) k c.interiorMap :=
  ContMDiff.codRestrict_interior (c.contMDiff.comp (contMDiff_fst.prodMk
    ((ModelWithCorners.contMDiff_subtypeVal_interior (𝓡∂ 1)).comp contMDiff_snd))) _

/-! ### The collar of the complement of the interior -/

/-- The collar `c` as a collar of the complement `W ∖ int W` of the range of the inclusion of the
interior, with depths in the real interval `[0, 1)`: it sends `(z, t)` to `c (z, t)`, with `z`
read as a boundary point (`ModelWithCorners.compl_range_subtypeVal_interior`) and `t` read in
`normalIioOpens 1` through `homeomorphNormalIioOpens`. This is the form of collar that Tau Ceti's
results on the relative fundamental class of `W` take. -/
def complCollar :
    ↥((range (Subtype.val : (𝓡∂ (n + 1)).interior W → W))ᶜ) × Ico (0 : ℝ) 1 → W :=
  fun p ↦ c (Set.inclusion (𝓡∂ (n + 1)).compl_range_subtypeVal_interior.subset p.1,
    (homeomorphNormalIioOpens 1).symm p.2)

/-- The value of `c.complCollar` at `(z, t)` is `c` at `z`, read as a boundary point, and at the
depth `t`, read in `normalIioOpens 1`. -/
@[simp]
theorem complCollar_apply (z : ↥((range (Subtype.val : (𝓡∂ (n + 1)).interior W → W))ᶜ))
    (t : Ico (0 : ℝ) 1) :
    c.complCollar (z, t) =
      c (Set.inclusion (𝓡∂ (n + 1)).compl_range_subtypeVal_interior.subset z,
        (homeomorphNormalIioOpens 1).symm t) :=
  (rfl)

/-- `c.complCollar` is a collar of the complement of the range of the inclusion of the
interior. -/
theorem isCollar_complCollar :
    IsCollar (Subtype.val : ↥((range (Subtype.val : (𝓡∂ (n + 1)).interior W → W))ᶜ) → W)
      c.complCollar :=
  c.isCollar.comp_homeomorph
    (Homeomorph.setCongr (𝓡∂ (n + 1)).compl_range_subtypeVal_interior)

end TauCeti.SmoothCollar

end
