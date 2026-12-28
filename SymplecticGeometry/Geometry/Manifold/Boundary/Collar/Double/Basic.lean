/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.End
public import TauCeti.Geometry.Manifold.Gluing.Boundary.Double.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.OpenSubset
public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Local
import SymplecticGeometry.Geometry.Manifold.Boundary.Charts

/-!
# The double of a manifold along a smooth collar

For a manifold `W` with boundary, modelled on the half-space, and a smooth collar `c` of its
boundary, the double `c.Double` is defined as Tau Ceti's double `TauCeti.BoundaryDouble n W`,
the gluing `TauCeti.BoundaryPushout` of `W` with itself along the identity
of `∂W`: two copies of `W` glued along the boundary.
Its smooth structure, a manifold without boundary over `ℝⁿ⁺¹`, is Tau Ceti's
`TauCeti.BoundaryPushout.chartedSpace` and `TauCeti.BoundaryPushout.isManifold` for the collar
`c` on both sides. As a topological space it is the double `TauCeti.DoubleAlong` of `W` along
`∂W` (Tau Ceti's `TauCeti.BoundaryDouble.homeomorphDoubleAlong`), with the two copies of `W` as
`Double.inl` and `Double.inr`, Tau Ceti's `TauCeti.BoundaryDouble.inl` and
`TauCeti.BoundaryDouble.inr` as continuous maps. The topology of the double, which points of the
two copies agree and that the copies cover it, comes from Tau Ceti's lemmas on
`TauCeti.BoundaryDouble`.

The file describes the double by three open pieces: the two copies of the interior of `W`, as Tau
Ceti's charted interior `(𝓡∂ (n + 1)).interior W`, and the band, the range of Tau Ceti's seam
collar `TauCeti.BoundaryPushout.seamCollar`: the cylinder `∂W × (-1, 1)` whose point `(x, t)` is the
collar point `c (x, t)` of the first copy for `t ≥ 0`, and `c (x, -t)` of the second copy for
`t ≤ 0` (`TauCeti.BoundaryPushout.seamCollar_of_nonneg`, `seamCollar_of_nonpos`). That the
copies of the interior and the seam collar are smooth local diffeomorphisms into the double comes
from `TauCeti.BoundaryPushout.isLocalDiffeomorph_inl_interior`, `isLocalDiffeomorph_inr_interior`
and `isLocalDiffeomorph_seamCollar`; that they cover the double, from
`TauCeti.BoundaryPushout.compl_seam_eq_union_interiors`. Which points of the two copies lie in
the range of the seam collar comes from `TauCeti.BoundaryPushout.range_seamCollar` and
`TauCeti.SmoothCollar.coe_opensGlue`.

The type `c.Double` is a definition that keeps `c`, since its smooth structure depends on `c`:
Tau Ceti's atlas `TauCeti.SmoothCollar.doubleChartedSpace c` of `TauCeti.BoundaryDouble n W` is
not an instance, and here the atlas is one. The instance is written as
`TauCeti.BoundaryPushout.chartedSpace`, the body of `TauCeti.SmoothCollar.doubleChartedSpace c`:
that body is not exposed outside Tau Ceti, and Tau Ceti's lemmas on the seam collar and on the
copies of the interior are stated for `TauCeti.BoundaryPushout.chartedSpace`. Those lemmas, like
Tau Ceti's seam collar itself, are stated for the gluing along a diffeomorphism, here
`Diffeomorph.refl`; `Double.inl_eq_pushout_inl_refl` and `Double.inr_eq_pushout_inr_refl` give the
two copies of `W` in that form.

## Main definitions

* `TauCeti.SmoothCollar.Double`: the double of `W` along `c`, with its smooth structure
  `Double.instChartedSpace`, `Double.instIsManifold`.
* `TauCeti.SmoothCollar.Double.inl`, `Double.inr`: the two copies of `W`;
  `Double.inlInterior`, `Double.inrInterior`: the two copies of its interior.
* `TauCeti.BoundaryPushout.negDepth`: the reflection `t ↦ -t` of the signed depths, a
  diffeomorphism.
* `TauCeti.SmoothCollar.Double.bandProj`: the projection of the band onto `∂W`.

## Main results

* `TauCeti.SmoothCollar.Double.coe_inl`, `coe_inr`: the two copies of `W` are Tau Ceti's
  `TauCeti.BoundaryDouble.inl` and `TauCeti.BoundaryDouble.inr`; `inl_def`, `inr_def`: they are
  Tau Ceti's `pushout.inl` and `pushout.inr`, and `inl_eq_pushout_inl_refl`,
  `inr_eq_pushout_inr_refl` give them for the gluing along `Diffeomorph.refl`; `contMDiff_inl`,
  `contMDiff_inr`: both are smooth.
* `TauCeti.SmoothCollar.Double.isOpenEmbedding_inlInterior`, `isOpenEmbedding_inrInterior`,
  `isLocalDiffeomorph_inlInterior`, `isLocalDiffeomorph_inrInterior`.
* `TauCeti.SmoothCollar.Double.seamCollar_eq_inl`, `seamCollar_eq_inr`, `seamCollar_zero`:
  Tau Ceti's seam collar in terms of the two copies of `W`; `inl_apply_eq_seamCollar`,
  `inr_apply_eq_seamCollar`: collar points of the two copies on the seam collar;
  `range_seamCollar_eq_inl_image_union_inr_image`: the range of the seam collar is the union of
  the collars of the two copies; `inl_mem_range_seamCollar_iff`, `inr_mem_range_seamCollar_iff`:
  a point of either copy lies in that range exactly when it lies in the collar.
* `TauCeti.SmoothCollar.Double.range_inlInterior_union_range_inrInterior_union_range_seamCollar`:
  the three pieces cover the double; `disjoint_range_inlInterior_inrInterior`;
  `range_inlInterior`, `range_inrInterior`.
* `TauCeti.SmoothCollar.Double.seamCollar_mem_range_inlInterior_iff`,
  `seamCollar_mem_range_inrInterior_iff`: the point `(x, t)` of the seam collar lies on the first
  copy of the interior exactly when `0 < t`, and on the second exactly when `t < 0`;
  `dense_range_inlInterior_union_range_inrInterior`: the two copies are dense.
* `TauCeti.SmoothCollar.Double.bandProj_seamCollar`: the projection of the band sends the point
  `(x, t)` of Tau Ceti's seam collar to `x`; `contMDiffOn_bandProj`: it is smooth on the range of
  the seam collar; `bandProj_inl_coe`, `bandProj_inr_coe`: it fixes the points of the seam.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 8, §2 (gluing manifolds
  along boundaries by collars).
* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218,
  2013, Theorem 9.29 (attaching smooth manifolds along their boundaries).
-/

public section

open Set Function Topology Manifold TopologicalSpace SymplecticGeometry CategoryTheory Limits
open scoped Manifold ContDiff

noncomputable section

universe u

namespace TauCeti.BoundaryPushout

/-- The reflection `t ↦ -t` of the signed depths `(-1, 1)`, as a smooth diffeomorphism. -/
def negDepth : signedDepth ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ signedDepth :=
  (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.subtype fun t ↦ by
    rw [ContinuousLinearEquiv.coe_toDiffeomorph, ContinuousLinearEquiv.neg_apply]
    exact ⟨fun ht ↦ neg_mem_signedDepth ⟨t, ht⟩,
      fun ht ↦ neg_neg t ▸ neg_mem_signedDepth ⟨-t, ht⟩⟩

/-- The reflection `negDepth` sends the signed depth `t` to `-t`. -/
@[simp]
theorem coe_negDepth (t : signedDepth) : (negDepth t : ℝ) = -t := by
  rw [negDepth, Diffeomorph.subtype_apply_coe, ContinuousLinearEquiv.coe_toDiffeomorph,
    ContinuousLinearEquiv.neg_apply]

end TauCeti.BoundaryPushout

namespace TauCeti.SmoothCollar
open _root_.TauCeti.EuclideanHalfSpace SymplecticGeometry.EuclideanHalfSpace

variable {n : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

/-- The double of `W` along the smooth collar `c`: two copies of `W` glued by the identity along
the boundary `∂W`, Tau Ceti's double `TauCeti.BoundaryDouble n W`. The collar `c` determines its
smooth structure (`TauCeti.SmoothCollar.Double.instChartedSpace`). -/
@[expose, nolint unusedArguments]
def Double (_c : SmoothCollar n ∞ W) : Type u :=
  BoundaryDouble n W

variable (c : SmoothCollar n ∞ W)

instance : TopologicalSpace c.Double :=
  inferInstanceAs (TopologicalSpace (BoundaryDouble n W))

namespace Double

/-- The first copy of `W` in the double, Tau Ceti's `TauCeti.BoundaryDouble.inl` as a continuous
map. -/
def inl : C(W, c.Double) :=
  ⟨BoundaryDouble.inl, BoundaryDouble.isClosedEmbedding_inl.continuous⟩

/-- The second copy of `W` in the double, Tau Ceti's `TauCeti.BoundaryDouble.inr` as a continuous
map. -/
def inr : C(W, c.Double) :=
  ⟨BoundaryDouble.inr, BoundaryDouble.isClosedEmbedding_inr.continuous⟩

/-- The first copy of `W` in the double is Tau Ceti's first inclusion
`TauCeti.BoundaryDouble.inl`. -/
theorem coe_inl : ⇑(inl c) = BoundaryDouble.inl :=
  (rfl)

/-- The second copy of `W` in the double is Tau Ceti's second inclusion
`TauCeti.BoundaryDouble.inr`. -/
theorem coe_inr : ⇑(inr c) = BoundaryDouble.inr :=
  (rfl)

/-- The first copy of `W` is the inclusion `pushout.inl` of the first piece into Tau Ceti's
boundary gluing `TauCeti.BoundaryPushout`. -/
theorem inl_def : ⇑(inl c) = pushout.inl (BoundaryPushout.seamInl W)
    (BoundaryPushout.seamInr (Homeomorph.refl ((𝓡∂ (n + 1)).boundary W))) := by
  rw [coe_inl, BoundaryDouble.inl_eq_pushout_inl]

/-- The second copy of `W` is the inclusion `pushout.inr` of the second piece into Tau Ceti's
boundary gluing `TauCeti.BoundaryPushout`. -/
theorem inr_def : ⇑(inr c) = pushout.inr (BoundaryPushout.seamInl W)
    (BoundaryPushout.seamInr (Homeomorph.refl ((𝓡∂ (n + 1)).boundary W))) := by
  rw [coe_inr, BoundaryDouble.inr_eq_pushout_inr]

/-- The first copy of `W` is the inclusion `pushout.inl` of the first piece into Tau Ceti's
boundary gluing `TauCeti.BoundaryPushout` along the identity diffeomorphism of `∂W`, the form in
which Tau Ceti states its seam collar and the smooth structure of the gluing. -/
theorem inl_eq_pushout_inl_refl : ⇑(inl c) = pushout.inl (BoundaryPushout.seamInl W)
    (BoundaryPushout.seamInr
      (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph) := by
  rw [inl_def]
  -- The homeomorphism underlying `Diffeomorph.refl _ _ ∞` is `Homeomorph.refl _` by definition;
  -- no lemma can rewrite one into the other here, since the type of the pushout depends on it.
  rfl

/-- The second copy of `W` is the inclusion `pushout.inr` of the second piece into Tau Ceti's
boundary gluing `TauCeti.BoundaryPushout` along the identity diffeomorphism of `∂W`. -/
theorem inr_eq_pushout_inr_refl : ⇑(inr c) = pushout.inr (BoundaryPushout.seamInl W)
    (BoundaryPushout.seamInr
      (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph) := by
  rw [inr_def]
  -- As for `inl_eq_pushout_inl_refl`.
  rfl

/-- The two copies of a boundary point are the same point of the double. -/
theorem inl_coe_eq_inr (x : (𝓡∂ (n + 1)).boundary W) : inl c x = inr c x := by
  rw [coe_inl, coe_inr]
  exact BoundaryDouble.inl_eq_inr_of_mem_boundary x.property

/-- The first copy of `W` is injective. -/
theorem inl_injective : Injective (inl c) :=
  coe_inl c ▸ BoundaryDouble.isClosedEmbedding_inl.injective

/-- The second copy of `W` is injective. -/
theorem inr_injective : Injective (inr c) :=
  coe_inr c ▸ BoundaryDouble.isClosedEmbedding_inr.injective

/-- Two points of the first copy are equal exactly when the points of `W` are. -/
@[simp]
theorem inl_eq_inl_iff {x y : W} : inl c x = inl c y ↔ x = y := (inl_injective c).eq_iff

/-- Two points of the second copy are equal exactly when the points of `W` are. -/
@[simp]
theorem inr_eq_inr_iff {x y : W} : inr c x = inr c y ↔ x = y := (inr_injective c).eq_iff

/-- A point of the first copy is a point of the second exactly on the boundary. -/
@[simp]
theorem inl_eq_inr_iff {x y : W} : inl c x = inr c y ↔ x = y ∧ x ∈ (𝓡∂ (n + 1)).boundary W := by
  rw [coe_inl, coe_inr]
  -- The equation is in `c.Double`, which is `TauCeti.BoundaryDouble n W` by definition.
  exact BoundaryDouble.inl_eq_inr_iff

/-- Every point of the double lies on one of the two copies of `W`. -/
theorem exists_inl_or_inr (z : c.Double) : (∃ x, inl c x = z) ∨ ∃ x, inr c x = z := by
  -- `c.Double` is `TauCeti.BoundaryDouble n W` by definition.
  have hz : (z : BoundaryDouble n W) ∈ range BoundaryDouble.inl ∪ range BoundaryDouble.inr :=
    BoundaryDouble.range_inl_union_range_inr (n := n) (M := W) ▸ mem_univ _
  rw [coe_inl, coe_inr]
  exact hz

/-- A set is open in the double exactly when its preimages in both copies of `W` are open. -/
theorem isOpen_iff {s : Set c.Double} : IsOpen s ↔ IsOpen (inl c ⁻¹' s) ∧ IsOpen (inr c ⁻¹' s) := by
  -- Tau Ceti's homeomorphism, read on `c.Double`, whose topology is that of
  -- `TauCeti.BoundaryDouble n W` by definition.
  let h : c.Double ≃ₜ DoubleAlong ((𝓡∂ (n + 1)).boundary W) :=
    BoundaryDouble.homeomorphDoubleAlong n W
  have hl : h.symm ∘ DoubleAlong.inl _ = inl c := by
    rw [coe_inl]
    exact funext BoundaryDouble.homeomorphDoubleAlong_symm_inl
  have hr : h.symm ∘ DoubleAlong.inr _ = inr c := by
    rw [coe_inr]
    exact funext BoundaryDouble.homeomorphDoubleAlong_symm_inr
  rw [← h.symm.isOpen_preimage, ← hl, ← hr,
    preimage_comp, preimage_comp, ← isClosed_compl_iff,
    ← isClosed_compl_iff, ← isClosed_compl_iff, ← preimage_compl, ← preimage_compl,
    ← preimage_compl]
  exact DoubleAlong.isClosed_iff _ _

/-! ### The seam collar of the double -/

/-- At nonnegative depth `t`, the point `(x, t)` of Tau Ceti's seam collar is the collar point
of depth `t` over `x` in the first copy of `W`. -/
theorem seamCollar_eq_inl (x : (𝓡∂ (n + 1)).boundary W) {t : BoundaryPushout.signedDepth}
    (ht : 0 ≤ (t : ℝ)) :
    BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) (x, t) =
      inl c (c (x, (homeomorphNormalIioOpens 1).symm
        ⟨t, ht, BoundaryPushout.signedDepth_lt_one t⟩)) := by
  rw [BoundaryPushout.seamCollar_of_nonneg _ _ _ _ ht, inl_eq_pushout_inl_refl]

/-- At nonpositive depth `t`, the point `(x, t)` of Tau Ceti's seam collar is the collar point
of depth `-t` over `x` in the second copy of `W`. -/
theorem seamCollar_eq_inr (x : (𝓡∂ (n + 1)).boundary W) {t : BoundaryPushout.signedDepth}
    (ht : (t : ℝ) ≤ 0) :
    BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) (x, t) =
      inr c (c (x, (homeomorphNormalIioOpens 1).symm
        ⟨-(t : ℝ), neg_nonneg.2 ht, by linarith [BoundaryPushout.neg_one_lt_signedDepth t]⟩)) := by
  rw [BoundaryPushout.seamCollar_of_nonpos _ _ _ _ ht, inr_eq_pushout_inr_refl]
  -- The two sides differ only by the identity diffeomorphism of `∂W` applied to `x`.
  rfl

/-- The point of depth `0` of Tau Ceti's seam collar over `x` is the boundary point `x` of the
first copy of `W`. -/
theorem seamCollar_zero (x : (𝓡∂ (n + 1)).boundary W) :
    BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)
      (x, ⟨0, BoundaryPushout.mem_signedDepth.2 ⟨neg_one_lt_zero, one_pos⟩⟩) = inl c x := by
  rw [seamCollar_eq_inl c x le_rfl, ← c.apply_zero]
  congr 3
  exact homeomorphNormalIioOpens_symm_zero _

/-- The collar point `c (x, t)` of the first copy of `W` is the point of Tau Ceti's seam collar
over `x` at the depth of `t`. -/
theorem inl_apply_eq_seamCollar (x : (𝓡∂ (n + 1)).boundary W) (t : normalIioOpens 1) :
    inl c (c (x, t)) =
      BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)
        (x, ⟨(t : EuclideanHalfSpace 1).val 0, BoundaryPushout.mem_signedDepth.2
          ⟨by linarith [(t : EuclideanHalfSpace 1).property],
            mem_normalIioOpens.1 t.property⟩⟩) := by
  rw [seamCollar_eq_inl c x (t : EuclideanHalfSpace 1).property]
  congr 3
  exact ((homeomorphNormalIioOpens 1).symm_apply_eq.2 (Subtype.ext (by simp))).symm

/-- The collar point `c (x, t)` of the second copy of `W` is the point of Tau Ceti's seam collar
over `x` at the opposite of the depth of `t`. -/
theorem inr_apply_eq_seamCollar (x : (𝓡∂ (n + 1)).boundary W) (t : normalIioOpens 1) :
    inr c (c (x, t)) =
      BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)
        (x, ⟨-(t : EuclideanHalfSpace 1).val 0, BoundaryPushout.mem_signedDepth.2
          ⟨by linarith [mem_normalIioOpens.1 t.property],
            by linarith [(t : EuclideanHalfSpace 1).property]⟩⟩) := by
  rw [seamCollar_eq_inr c x (neg_nonpos.2 (t : EuclideanHalfSpace 1).property)]
  congr 3
  exact ((homeomorphNormalIioOpens 1).symm_apply_eq.2 (Subtype.ext (by simp))).symm

/-- The range of Tau Ceti's seam collar is the union of the collars of the two copies of `W`. -/
theorem range_seamCollar_eq_inl_image_union_inr_image :
    range (α := c.Double)
        (BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)) =
      inl c '' range c ∪ inr c '' range c := by
  rw [inl_eq_pushout_inl_refl, inr_eq_pushout_inr_refl]
  -- `exact` identifies `Set c.Double` with the set type of Tau Ceti's boundary pushout.
  exact (BoundaryPushout.range_seamCollar c c _).trans (SmoothCollar.coe_opensGlue c c _)

/-- A point of the first copy of `W` lies in the range of Tau Ceti's seam collar exactly when it
lies in the collar. -/
theorem inl_mem_range_seamCollar_iff {w : W} :
    inl c w ∈ range (α := c.Double)
        (BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)) ↔
      w ∈ range c := by
  rw [range_seamCollar_eq_inl_image_union_inr_image]
  refine ⟨?_, fun hw ↦ Or.inl ⟨w, hw, rfl⟩⟩
  rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
  · rwa [← (inl_eq_inl_iff c).1 h]
  · rwa [((inl_eq_inr_iff c).1 h.symm).1]

/-- A point of the second copy of `W` lies in the range of Tau Ceti's seam collar exactly when it
lies in the collar. -/
theorem inr_mem_range_seamCollar_iff {w : W} :
    inr c w ∈ range (α := c.Double)
        (BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)) ↔
      w ∈ range c := by
  rw [range_seamCollar_eq_inl_image_union_inr_image]
  refine ⟨?_, fun hw ↦ Or.inr ⟨w, hw, rfl⟩⟩
  rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
  · rwa [← ((inl_eq_inr_iff c).1 h).1]
  · rwa [← (inr_eq_inr_iff c).1 h]

variable [IsManifold (𝓡∂ (n + 1)) ∞ W]

/-! ### The copies of the interior -/

/-- The first copy of the interior of `W` in the double. -/
def inlInterior (p : (𝓡∂ (n + 1)).interior W) : c.Double :=
  inl c p.val

/-- The second copy of the interior of `W` in the double. -/
def inrInterior (p : (𝓡∂ (n + 1)).interior W) : c.Double :=
  inr c p.val

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
@[simp]
theorem inlInterior_apply (p : (𝓡∂ (n + 1)).interior W) : inlInterior c p = inl c p.val :=
  (rfl)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
@[simp]
theorem inrInterior_apply (p : (𝓡∂ (n + 1)).interior W) : inrInterior c p = inr c p.val :=
  (rfl)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The first copy of the interior of `W` is the image of the interior under `inl`. -/
theorem range_inlInterior : range (inlInterior c) = inl c '' (𝓡∂ (n + 1)).interior W := by
  rw [image_eq_range]
  exact congrArg range (funext (inlInterior_apply c))

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The second copy of the interior of `W` is the image of the interior under `inr`. -/
theorem range_inrInterior : range (inrInterior c) = inr c '' (𝓡∂ (n + 1)).interior W := by
  rw [image_eq_range]
  exact congrArg range (funext (inrInterior_apply c))

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem inlInterior_eq_domRestrict :
    inlInterior c = ((𝓡∂ (n + 1)).interior W).domRestrict
      (pushout.inl (BoundaryPushout.seamInl W) (BoundaryPushout.seamInr
        (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph)) :=
  funext fun p ↦ by rw [inlInterior_apply, inl_eq_pushout_inl_refl, domRestrict_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem inrInterior_eq_domRestrict :
    inrInterior c = ((𝓡∂ (n + 1)).interior W).domRestrict
      (pushout.inr (BoundaryPushout.seamInl W) (BoundaryPushout.seamInr
        (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph)) :=
  funext fun p ↦ by rw [inrInterior_apply, inr_eq_pushout_inr_refl, domRestrict_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The first copy of the interior of `W` is an open embedding into the double. -/
theorem isOpenEmbedding_inlInterior : IsOpenEmbedding (inlInterior c) := by
  rw [inlInterior_eq_domRestrict]
  exact BoundaryPushout.isOpenEmbedding_inl_interior _

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The second copy of the interior of `W` is an open embedding into the double. -/
theorem isOpenEmbedding_inrInterior : IsOpenEmbedding (inrInterior c) := by
  rw [inrInterior_eq_domRestrict]
  exact BoundaryPushout.isOpenEmbedding_inr_interior _

/-! ### The smooth structure -/

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The atlas of the double: Tau Ceti's atlas `TauCeti.BoundaryPushout.chartedSpace` of the
gluing of `W` with itself along the identity of `∂W`, for the collar `c` on both sides. This is
the body of Tau Ceti's `TauCeti.SmoothCollar.doubleChartedSpace c`, which is not exposed, so Tau
Ceti's lemmas on the seam collar and the copies of the interior, stated for
`TauCeti.BoundaryPushout.chartedSpace`, apply to this instance. -/
instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) c.Double :=
  BoundaryPushout.chartedSpace c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)

/-- The double of `W` along a smooth collar is a smooth manifold without boundary. -/
instance instIsManifold : IsManifold (𝓡 (n + 1)) ∞ c.Double :=
  BoundaryPushout.isManifold c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)

/-- The first copy of `W` is a smooth map into the double. -/
theorem contMDiff_inl : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ (inl c) := by
  rw [inl_eq_pushout_inl_refl]
  exact BoundaryPushout.contMDiff_inl c c _

/-- The second copy of `W` is a smooth map into the double. -/
theorem contMDiff_inr : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ (inr c) := by
  rw [inr_eq_pushout_inr_refl]
  exact BoundaryPushout.contMDiff_inr c c _

/-- The first copy of the interior of `W` is a smooth local diffeomorphism into the double. -/
theorem isLocalDiffeomorph_inlInterior :
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (inlInterior c) := by
  rw [inlInterior_eq_domRestrict]
  exact BoundaryPushout.isLocalDiffeomorph_inl_interior c c _

/-- The second copy of the interior of `W` is a smooth local diffeomorphism into the double. -/
theorem isLocalDiffeomorph_inrInterior :
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (inrInterior c) := by
  rw [inrInterior_eq_domRestrict]
  exact BoundaryPushout.isLocalDiffeomorph_inr_interior c c _

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The two copies of the interior of `W` and the range of Tau Ceti's seam collar cover the
double: off the seam, the copies of the interior cover it
(`TauCeti.BoundaryPushout.compl_seam_eq_union_interiors`), and the seam is the part of the seam
collar at depth `0` (`seamCollar_zero`). -/
theorem range_inlInterior_union_range_inrInterior_union_range_seamCollar :
    range (inlInterior c) ∪ range (inrInterior c) ∪
      range (α := c.Double) (BoundaryPushout.seamCollar c c
        (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)) = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  by_cases hz : z ∈ range fun x : (𝓡∂ (n + 1)).boundary W ↦ inl c x
  · obtain ⟨x, rfl⟩ := hz
    exact Or.inr ⟨_, seamCollar_zero c x⟩
  · simp only [inl_eq_pushout_inl_refl] at hz
    have h := (Set.ext_iff.1 (BoundaryPushout.compl_seam_eq_union_interiors
      (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph) z).1 hz
    rcases h with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl (Or.inl ⟨⟨w, hw⟩, by rw [inlInterior_apply, inl_eq_pushout_inl_refl]⟩)
    · exact Or.inl (Or.inr ⟨⟨w, hw⟩, by rw [inrInterior_apply, inr_eq_pushout_inr_refl]⟩)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The two copies of the interior of `W` are disjoint in the double. -/
theorem disjoint_range_inlInterior_inrInterior :
    Disjoint (range (inlInterior c)) (range (inrInterior c)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, h⟩
  rw [inlInterior_apply, inrInterior_apply] at h
  exact disjoint_left.1 (𝓡∂ (n + 1)).disjoint_interior_boundary p.property
    ((inl_eq_inr_iff c).1 h.symm).2

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The point `(x, t)` of Tau Ceti's seam collar lies on the first copy of the interior of `W`
exactly when `0 < t`. -/
theorem seamCollar_mem_range_inlInterior_iff
    (p : ↥((𝓡∂ (n + 1)).boundary W) × BoundaryPushout.signedDepth) :
    BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) p ∈
      range (inlInterior c) ↔ 0 < (p.2 : ℝ) := by
  refine ⟨fun ⟨q, hq⟩ ↦ BoundaryPushout.pos_of_seamCollar_eq_inl c c
    (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) (x := q) ?_, fun h ↦ ?_⟩
  · rw [← hq, inlInterior_apply, inl_eq_pushout_inl_refl]
  · rw [BoundaryPushout.seamCollar_eq_inl_depthPos c c _ h.le]
    exact ⟨⟨_, BoundaryPushout.apply_depthPos_mem_interior c h⟩,
      by rw [inlInterior_apply, inl_eq_pushout_inl_refl]⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The point `(x, t)` of Tau Ceti's seam collar lies on the second copy of the interior of `W`
exactly when `t < 0`. -/
theorem seamCollar_mem_range_inrInterior_iff
    (p : ↥((𝓡∂ (n + 1)).boundary W) × BoundaryPushout.signedDepth) :
    BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) p ∈
      range (inrInterior c) ↔ (p.2 : ℝ) < 0 := by
  refine ⟨fun ⟨q, hq⟩ ↦ BoundaryPushout.neg_of_seamCollar_eq_inr c c
    (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) (y := q) ?_, fun h ↦ ?_⟩
  · rw [← hq, inrInterior_apply, inr_eq_pushout_inr_refl]
  · rw [BoundaryPushout.seamCollar_eq_inr_depthNeg c c _ h.le]
    exact ⟨⟨_, BoundaryPushout.apply_depthNeg_mem_interior c _ h⟩,
      by rw [inrInterior_apply, inr_eq_pushout_inr_refl]⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The two copies of the interior of `W` are dense in the double, since the interior of `W` is
dense in `W` (`ModelWithCorners.dense_interior_of_finiteDimensional`) and every point of the
double lies on one of the two copies of `W`. -/
theorem dense_range_inlInterior_union_range_inrInterior :
    Dense (range (inlInterior c) ∪ range (inrInterior c)) := by
  intro z
  have hd := (𝓡∂ (n + 1)).dense_interior_of_finiteDimensional (M := W)
  rcases exists_inl_or_inr c z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact closure_mono subset_union_left (range_inlInterior c ▸
      map_mem_closure (inl c).continuous (hd x) fun _ h ↦ mem_image_of_mem _ h)
  · exact closure_mono subset_union_right (range_inrInterior c ▸
      map_mem_closure (inr c).continuous (hd x) fun _ h ↦ mem_image_of_mem _ h)

/-! ### The projection of the band onto the boundary -/

private instance : Nonempty (normalIioOpens 1) := ⟨normalIioOpensZero one_pos⟩

/-- The projection of the band of the double onto `∂W`: the collar point `c (x, t)` of either
copy of `W` goes to `x`. Off the band its values are junk, which needs a point of `∂W`. -/
def bandProj [Nonempty ((𝓡∂ (n + 1)).boundary W)] (z : c.Double) :
    (𝓡∂ (n + 1)).boundary W :=
  (invFun c (DoubleAlong.fold _ (BoundaryDouble.homeomorphDoubleAlong n W z))).1

variable [Nonempty ((𝓡∂ (n + 1)).boundary W)]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The projection of the band sends a collar point `c (x, t)` of the first copy to `x`. -/
@[simp]
theorem bandProj_inl_apply (p : ↥((𝓡∂ (n + 1)).boundary W) × normalIioOpens 1) :
    bandProj c (inl c (c p)) = p.1 := by
  rw [bandProj, coe_inl, BoundaryDouble.homeomorphDoubleAlong_inl, DoubleAlong.fold_inl,
    leftInverse_invFun c.injective]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The projection of the band sends a collar point `c (x, t)` of the second copy to `x`. -/
@[simp]
theorem bandProj_inr_apply (p : ↥((𝓡∂ (n + 1)).boundary W) × normalIioOpens 1) :
    bandProj c (inr c (c p)) = p.1 := by
  rw [bandProj, coe_inr, BoundaryDouble.homeomorphDoubleAlong_inr, DoubleAlong.fold_inr,
    leftInverse_invFun c.injective]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The projection of the band sends the point `(x, t)` of Tau Ceti's seam collar to `x`. -/
@[simp]
theorem bandProj_seamCollar (p : ↥((𝓡∂ (n + 1)).boundary W) × BoundaryPushout.signedDepth) :
    bandProj c (BoundaryPushout.seamCollar c c
      (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) p) = p.1 := by
  rcases le_total 0 (p.2 : ℝ) with h | h
  · rw [seamCollar_eq_inl c p.1 h, bandProj_inl_apply]
  · rw [seamCollar_eq_inr c p.1 h, bandProj_inr_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The projection of the band fixes a point `x` of the seam, seen in the first copy of `W`. -/
@[simp]
theorem bandProj_inl_coe (x : (𝓡∂ (n + 1)).boundary W) : bandProj c (inl c x) = x := by
  rw [← seamCollar_zero, bandProj_seamCollar]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The projection of the band fixes a point `x` of the seam, seen in the second copy of `W`. -/
@[simp]
theorem bandProj_inr_coe (x : (𝓡∂ (n + 1)).boundary W) : bandProj c (inr c x) = x := by
  rw [← inl_coe_eq_inr, bandProj_inl_coe]

/-- The projection of the band onto `∂W` is smooth on the range of Tau Ceti's seam collar. -/
theorem contMDiffOn_bandProj :
    ContMDiffOn (𝓡 (n + 1)) (𝓡 n) ∞ (bandProj c) (range (α := c.Double)
      (BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞))) := by
  rintro _ ⟨p, rfl⟩
  have hs : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) ∞ (N := c.Double)
      (BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)) :=
    BoundaryPushout.isLocalDiffeomorph_seamCollar c c _
  -- Read on the cylinder `∂W × (-1, 1)`, the projection is the first coordinate.
  have hcomp : bandProj c ∘ (BoundaryPushout.seamCollar c c
      (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) : _ → c.Double) = Prod.fst :=
    funext (bandProj_seamCollar c)
  refine (((hs p).contMDiffAt_comp_iff le_rfl).1 ?_).contMDiffWithinAt
  rw [hcomp]
  exact contMDiff_fst.contMDiffAt

end Double

end TauCeti.SmoothCollar

end
