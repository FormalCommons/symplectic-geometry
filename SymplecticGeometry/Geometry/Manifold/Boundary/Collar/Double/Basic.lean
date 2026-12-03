/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.End
public import TauCeti.Geometry.Manifold.Gluing.Boundary
public import TauCeti.Topology.Constructions.DoubleAlong.Separation
public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Local
public import TauCeti.Geometry.Manifold.Boundary.Interior
import Mathlib.Algebra.Order.Interval.Set.Group
import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Interior
import SymplecticGeometry.Geometry.Manifold.Boundary.Charts

/-!
# The double of a manifold along a smooth collar

For a manifold `W` with boundary, modelled on the half-space, and a smooth collar `c` of its
boundary, the double `c.Double` is Tau Ceti's gluing `TauCeti.BoundaryPushout` of `W` with
itself along the identity diffeomorphism of `∂W`: two copies of `W` glued along the boundary.
Its smooth structure, a manifold without boundary over `ℝⁿ⁺¹`, is Tau Ceti's
`TauCeti.BoundaryPushout.chartedSpace` and `TauCeti.BoundaryPushout.isManifold` for the collar
`c` on both sides. As a topological space it is the double `TauCeti.DoubleAlong` of `W` along
`∂W` (`Double.homeomorphDoubleAlong`), with the two copies of `W` as `Double.inl` and
`Double.inr`.

The file describes the double by three open pieces: the two copies of the interior of `W`, as Tau
Ceti's charted interior `(𝓡∂ (n + 1)).interior W`, and the range of Tau Ceti's seam collar
`TauCeti.BoundaryPushout.seamCollar`, the cylinder `∂W × (-1, 1)` whose point `(x, t)` is the
collar point `c (x, t)` of the first copy for `t ≥ 0`, and `c (x, -t)` of the second copy for
`t ≤ 0` (`TauCeti.BoundaryPushout.seamCollar_of_nonneg`, `seamCollar_of_nonpos`). That the
copies of the interior and the seam collar are smooth local diffeomorphisms into the double comes
from `TauCeti.BoundaryPushout.isLocalDiffeomorph_inl_interior`, `isLocalDiffeomorph_inr_interior`
and `isLocalDiffeomorph_seamCollar`; that they cover the double, from
`TauCeti.BoundaryPushout.compl_seam_eq_union_interiors`. Which points of the two copies lie in
the range of the seam collar comes from `TauCeti.BoundaryPushout.range_seamCollar` and
`TauCeti.SmoothCollar.coe_opensGlue`.

The type `c.Double` is a definition that keeps `c`, since its smooth structure depends on `c`.

## Main definitions

* `TauCeti.SmoothCollar.Double`: the double of `W` along `c`, with its smooth structure
  `Double.instChartedSpace`, `Double.instIsManifold`.
* `TauCeti.SmoothCollar.Double.inl`, `Double.inr`: the two copies of `W`;
  `Double.inlInterior`, `Double.inrInterior`: the two copies of its interior.
* `TauCeti.BoundaryPushout.negDepth`: the reflection `t ↦ -t` of the signed depths, a
  diffeomorphism.
* `TauCeti.SmoothCollar.Double.bandProj`: the projection of the band onto `∂W`.

## Main results

* `TauCeti.BoundaryPushout.seamInl_eq_ofHom_subtypeVal`,
  `TauCeti.BoundaryPushout.seamInr_refl_eq_ofHom_subtypeVal`: the first attaching map of
  Tau Ceti's gluing, and the second for the identity of the boundary, are the inclusion of `∂M`.
* `TauCeti.SmoothCollar.Double.inl_def`, `inr_def`: the two copies of `W` are Tau Ceti's
  `pushout.inl` and `pushout.inr`; `contMDiff_inl`, `contMDiff_inr`: both are smooth.
* `TauCeti.SmoothCollar.Double.isOpenEmbedding_inlInterior`, `isOpenEmbedding_inrInterior`,
  `isLocalDiffeomorph_inlInterior`, `isLocalDiffeomorph_inrInterior`.
* `TauCeti.BoundaryPushout.neg_mem_signedDepth`: the signed depths are symmetric about `0`.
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
  the seam collar.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 8, §2 (gluing manifolds
  along boundaries by collars).
* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218, 2013,
  Theorem 9.29 (attaching smooth manifolds along their boundaries).
-/

public section

open Set Function Topology Manifold TopologicalSpace SymplecticGeometry CategoryTheory Limits
open scoped Manifold ContDiff

noncomputable section

universe u

namespace TauCeti.BoundaryPushout

/-- The signed depths `(-1, 1)` are symmetric about `0`. -/
theorem neg_mem_signedDepth {t : ℝ} : -t ∈ signedDepth ↔ t ∈ signedDepth := by
  rw [mem_signedDepth, mem_signedDepth, Set.neg_mem_Ioo_iff, neg_neg]

/-- The reflection `t ↦ -t` of the signed depths `(-1, 1)`, as a smooth diffeomorphism. -/
def negDepth : signedDepth ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ signedDepth :=
  (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.subtype fun _ ↦ by
    rw [ContinuousLinearEquiv.coe_toDiffeomorph, ContinuousLinearEquiv.neg_apply,
      neg_mem_signedDepth]

/-- The reflection `negDepth` sends the signed depth `t` to `-t`. -/
@[simp]
theorem coe_negDepth (t : signedDepth) : (negDepth t : ℝ) = -t := by
  rw [negDepth, Diffeomorph.subtype_apply_coe, ContinuousLinearEquiv.coe_toDiffeomorph,
    ContinuousLinearEquiv.neg_apply]

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The first attaching map of Tau Ceti's boundary gluing is the inclusion of the boundary, as a
morphism of topological spaces. -/
theorem seamInl_eq_ofHom_subtypeVal :
    seamInl (n := n) M = TopCat.ofHom (ContinuousMap.subtypeVal ((𝓡∂ (n + 1)).boundary M)) := by
  ext x
  exact seamInl_apply x

/-- For the identity diffeomorphism of the boundary, the second attaching map of Tau Ceti's
boundary gluing is the inclusion of the boundary, as a morphism of topological spaces. -/
theorem seamInr_refl_eq_ofHom_subtypeVal (k : ℕ∞ω) :
    seamInr (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary M) k).toHomeomorph =
      TopCat.ofHom (ContinuousMap.subtypeVal ((𝓡∂ (n + 1)).boundary M)) := by
  ext x
  exact (seamInr_apply _ x).trans (by simp [Diffeomorph.coe_refl])

end TauCeti.BoundaryPushout

namespace TauCeti.SmoothCollar
open _root_.TauCeti.EuclideanHalfSpace SymplecticGeometry.EuclideanHalfSpace

variable {n : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

/-- The double of `W` along the smooth collar `c`: two copies of `W` glued by the identity along
the boundary `∂W`, Tau Ceti's boundary gluing `TauCeti.BoundaryPushout` of `W` with itself along
the identity diffeomorphism of `∂W`. The collar `c` determines its smooth structure
(`TauCeti.SmoothCollar.Double.instChartedSpace`). -/
@[expose, nolint unusedArguments]
def Double (_c : SmoothCollar n ∞ W) : Type u :=
  BoundaryPushout (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph

variable (c : SmoothCollar n ∞ W)

instance : TopologicalSpace c.Double :=
  inferInstanceAs (TopologicalSpace
    (BoundaryPushout (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph))

namespace Double

/-- The first copy of `W` in the double. -/
def inl : C(W, c.Double) :=
  (pushout.inl (BoundaryPushout.seamInl W)
    (BoundaryPushout.seamInr (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph)).hom

/-- The second copy of `W` in the double. -/
def inr : C(W, c.Double) :=
  (pushout.inr (BoundaryPushout.seamInl W)
    (BoundaryPushout.seamInr (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph)).hom

/-- The first copy of `W` is the inclusion `pushout.inl` of the first piece into Tau Ceti's
boundary gluing `TauCeti.BoundaryPushout`. -/
theorem inl_def : ⇑(inl c) = pushout.inl (BoundaryPushout.seamInl W)
    (BoundaryPushout.seamInr (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph) :=
  (rfl)

/-- The second copy of `W` is the inclusion `pushout.inr` of the second piece into Tau Ceti's
boundary gluing `TauCeti.BoundaryPushout`. -/
theorem inr_def : ⇑(inr c) = pushout.inr (BoundaryPushout.seamInl W)
    (BoundaryPushout.seamInr (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph) :=
  (rfl)

/-- The double is Tau Ceti's double `TauCeti.DoubleAlong` of `W` along its boundary: the two are
pushouts of the same maps. -/
def homeomorphDoubleAlong : c.Double ≃ₜ DoubleAlong ((𝓡∂ (n + 1)).boundary W) :=
  TopCat.homeoOfIso (pushout.congrHom BoundaryPushout.seamInl_eq_ofHom_subtypeVal
    (BoundaryPushout.seamInr_refl_eq_ofHom_subtypeVal ∞))

@[simp]
theorem homeomorphDoubleAlong_inl (x : W) :
    homeomorphDoubleAlong c (inl c x) = DoubleAlong.inl _ x := by
  have h : pushout.inl _ _ ≫ (pushout.congrHom BoundaryPushout.seamInl_eq_ofHom_subtypeVal
      (BoundaryPushout.seamInr_refl_eq_ofHom_subtypeVal (M := W) (n := n) ∞)).hom =
      pushout.inl _ _ := by simp
  rw [DoubleAlong.inl_eq_pushout_inl]
  -- `homeomorphDoubleAlong` is the map of `pushout.congrHom` by definition.
  exact ConcreteCategory.congr_hom h x

@[simp]
theorem homeomorphDoubleAlong_inr (x : W) :
    homeomorphDoubleAlong c (inr c x) = DoubleAlong.inr _ x := by
  have h : pushout.inr _ _ ≫ (pushout.congrHom BoundaryPushout.seamInl_eq_ofHom_subtypeVal
      (BoundaryPushout.seamInr_refl_eq_ofHom_subtypeVal (M := W) (n := n) ∞)).hom =
      pushout.inr _ _ := by simp
  rw [DoubleAlong.inr_eq_pushout_inr]
  -- `homeomorphDoubleAlong` is the map of `pushout.congrHom` by definition.
  exact ConcreteCategory.congr_hom h x

private theorem symm_comp_doubleAlong_inl :
    (homeomorphDoubleAlong c).symm ∘ DoubleAlong.inl _ = inl c :=
  funext fun x ↦ (homeomorphDoubleAlong c).symm_apply_eq.2 (homeomorphDoubleAlong_inl c x).symm

private theorem symm_comp_doubleAlong_inr :
    (homeomorphDoubleAlong c).symm ∘ DoubleAlong.inr _ = inr c :=
  funext fun x ↦ (homeomorphDoubleAlong c).symm_apply_eq.2 (homeomorphDoubleAlong_inr c x).symm

/-- The two copies of a boundary point are the same point of the double. -/
theorem inl_coe_eq_inr (x : (𝓡∂ (n + 1)).boundary W) : inl c x = inr c x := by
  rw [← (homeomorphDoubleAlong c).injective.eq_iff, homeomorphDoubleAlong_inl,
    homeomorphDoubleAlong_inr]
  exact DoubleAlong.inl_coe_eq_inr _ x

/-- The first copy of `W` is injective. -/
theorem inl_injective : Injective (inl c) := fun _ _ h ↦ by
  rw [← (homeomorphDoubleAlong c).injective.eq_iff, homeomorphDoubleAlong_inl,
    homeomorphDoubleAlong_inl] at h
  exact (DoubleAlong.inl_eq_inl_iff _).1 h

/-- The second copy of `W` is injective. -/
theorem inr_injective : Injective (inr c) := fun _ _ h ↦ by
  rw [← (homeomorphDoubleAlong c).injective.eq_iff, homeomorphDoubleAlong_inr,
    homeomorphDoubleAlong_inr] at h
  exact (DoubleAlong.inr_eq_inr_iff _).1 h

/-- Two points of the first copy are equal exactly when the points of `W` are. -/
@[simp]
theorem inl_eq_inl_iff {x y : W} : inl c x = inl c y ↔ x = y := (inl_injective c).eq_iff

/-- Two points of the second copy are equal exactly when the points of `W` are. -/
@[simp]
theorem inr_eq_inr_iff {x y : W} : inr c x = inr c y ↔ x = y := (inr_injective c).eq_iff

/-- A point of the first copy is a point of the second exactly on the boundary. -/
@[simp]
theorem inl_eq_inr_iff {x y : W} : inl c x = inr c y ↔ x = y ∧ x ∈ (𝓡∂ (n + 1)).boundary W := by
  rw [← (homeomorphDoubleAlong c).injective.eq_iff, homeomorphDoubleAlong_inl,
    homeomorphDoubleAlong_inr]
  exact DoubleAlong.inl_eq_inr_iff _

/-- Every point of the double lies on one of the two copies of `W`. -/
theorem exists_inl_or_inr (z : c.Double) : (∃ x, inl c x = z) ∨ ∃ x, inr c x = z := by
  obtain ⟨x, hx⟩ | ⟨x, hx⟩ := DoubleAlong.exists_inl_or_inr _ (homeomorphDoubleAlong c z)
  · exact .inl ⟨x, (homeomorphDoubleAlong c).injective (by rw [homeomorphDoubleAlong_inl, hx])⟩
  · exact .inr ⟨x, (homeomorphDoubleAlong c).injective (by rw [homeomorphDoubleAlong_inr, hx])⟩

/-- A set is open in the double exactly when its preimages in both copies of `W` are open. -/
theorem isOpen_iff {s : Set c.Double} : IsOpen s ↔ IsOpen (inl c ⁻¹' s) ∧ IsOpen (inr c ⁻¹' s) := by
  rw [← (homeomorphDoubleAlong c).symm.isOpen_preimage, ← symm_comp_doubleAlong_inl,
    ← symm_comp_doubleAlong_inr, preimage_comp, preimage_comp, ← isClosed_compl_iff,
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
  rw [BoundaryPushout.seamCollar_of_nonneg _ _ _ _ ht, inl_def]

/-- At nonpositive depth `t`, the point `(x, t)` of Tau Ceti's seam collar is the collar point
of depth `-t` over `x` in the second copy of `W`. -/
theorem seamCollar_eq_inr (x : (𝓡∂ (n + 1)).boundary W) {t : BoundaryPushout.signedDepth}
    (ht : (t : ℝ) ≤ 0) :
    BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) (x, t) =
      inr c (c (x, (homeomorphNormalIioOpens 1).symm
        ⟨-(t : ℝ), neg_nonneg.2 ht, by linarith [BoundaryPushout.neg_one_lt_signedDepth t]⟩)) := by
  rw [BoundaryPushout.seamCollar_of_nonpos _ _ _ _ ht, inr_def]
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
  rw [inl_def, inr_def]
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
  funext fun p ↦ by rw [inlInterior_apply, inl_def, domRestrict_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem inrInterior_eq_domRestrict :
    inrInterior c = ((𝓡∂ (n + 1)).interior W).domRestrict
      (pushout.inr (BoundaryPushout.seamInl W) (BoundaryPushout.seamInr
        (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph)) :=
  funext fun p ↦ by rw [inrInterior_apply, inr_def, domRestrict_apply]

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
gluing of `W` with itself along the identity of `∂W`, for the collar `c` on both sides. -/
instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) c.Double :=
  BoundaryPushout.chartedSpace c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)

/-- The double of `W` along a smooth collar is a smooth manifold without boundary. -/
instance instIsManifold : IsManifold (𝓡 (n + 1)) ∞ c.Double :=
  BoundaryPushout.isManifold c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)

/-- The first copy of `W` is a smooth map into the double. -/
theorem contMDiff_inl : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ (inl c) := by
  rw [inl_def]
  exact BoundaryPushout.contMDiff_inl c c _

/-- The second copy of `W` is a smooth map into the double. -/
theorem contMDiff_inr : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ (inr c) := by
  rw [inr_def]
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
  · simp only [inl_def] at hz
    have h := (Set.ext_iff.1 (BoundaryPushout.compl_seam_eq_union_interiors
      (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph) z).1 hz
    rcases h with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl (Or.inl ⟨⟨w, hw⟩, by rw [inlInterior_apply, inl_def]⟩)
    · exact Or.inl (Or.inr ⟨⟨w, hw⟩, by rw [inrInterior_apply, inr_def]⟩)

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
  obtain ⟨x, t⟩ := p
  constructor
  · rintro ⟨q, hq⟩
    by_contra h
    rw [seamCollar_eq_inr c x (not_lt.1 h), inlInterior_apply] at hq
    exact disjoint_left.1 (𝓡∂ (n + 1)).disjoint_interior_boundary q.property
      ((inl_eq_inr_iff c).1 hq).2
  · intro h
    rw [seamCollar_eq_inl c x h.le]
    refine ⟨⟨_, ?_⟩, by rw [inlInterior_apply]⟩
    rw [c.apply_mem_interior_iff_pos, coe_homeomorphNormalIioOpens_symm, normalRay_coe_apply]
    exact lt_max_of_lt_left h

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The point `(x, t)` of Tau Ceti's seam collar lies on the second copy of the interior of `W`
exactly when `t < 0`. -/
theorem seamCollar_mem_range_inrInterior_iff
    (p : ↥((𝓡∂ (n + 1)).boundary W) × BoundaryPushout.signedDepth) :
    BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) p ∈
      range (inrInterior c) ↔ (p.2 : ℝ) < 0 := by
  obtain ⟨x, t⟩ := p
  constructor
  · rintro ⟨q, hq⟩
    by_contra h
    rw [seamCollar_eq_inl c x (not_lt.1 h), inrInterior_apply] at hq
    obtain ⟨h₁, h₂⟩ := (inl_eq_inr_iff c).1 hq.symm
    exact disjoint_left.1 (𝓡∂ (n + 1)).disjoint_interior_boundary q.property (h₁ ▸ h₂)
  · intro h
    rw [seamCollar_eq_inr c x h.le]
    refine ⟨⟨_, ?_⟩, by rw [inrInterior_apply]⟩
    rw [c.apply_mem_interior_iff_pos, coe_homeomorphNormalIioOpens_symm, normalRay_coe_apply]
    exact lt_max_of_lt_left (neg_pos.2 h)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The two copies of the interior of `W` are dense in the double: the rest is the part of Tau
Ceti's seam collar at depth `0`, a limit of its points at positive depth. -/
theorem dense_range_inlInterior_union_range_inrInterior :
    Dense (range (inlInterior c) ∪ range (inrInterior c)) := by
  intro z
  rcases (range_inlInterior_union_range_inrInterior_union_range_seamCollar c ▸ mem_univ z :
    z ∈ range (inlInterior c) ∪ range (inrInterior c) ∪ range (α := c.Double)
      (BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)))
    with hz | ⟨⟨x, t⟩, rfl⟩
  · exact subset_closure hz
  rcases lt_or_ge (t : ℝ) 0 with h | h
  · exact subset_closure (Or.inr ((seamCollar_mem_range_inrInterior_iff c (x, t)).2 h))
  -- The depths `s > 0` accumulate at `t ≥ 0`, and their points lie on the first copy.
  have hc := BoundaryPushout.signedDepth.isOpen.isOpenMap_subtypeVal
    |>.preimage_closure_eq_closure_preimage continuous_subtypeVal (Ioi (0 : ℝ))
  rw [closure_Ioi] at hc
  have hf : Continuous fun s : BoundaryPushout.signedDepth ↦
      BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) (x, s) :=
    (BoundaryPushout.isOpenEmbedding_seamCollar _ _ _).continuous.comp
      (continuous_const.prodMk continuous_id)
  exact map_mem_closure (t := range (inlInterior c) ∪ range (inrInterior c)) (x := t) hf
    (hc.subset (mem_preimage.2 (mem_Ici.2 h)))
    fun s hs ↦ Or.inl ((seamCollar_mem_range_inlInterior_iff c (x, s)).2 hs)

/-! ### The projection of the band onto the boundary -/

private instance : Nonempty (normalIioOpens 1) := ⟨normalIioOpensZero one_pos⟩

/-- The projection of the band of the double onto `∂W`: the collar point `c (x, t)` of either
copy of `W` goes to `x`. Off the band its values are junk, which needs a point of `∂W`. -/
def bandProj [Nonempty ((𝓡∂ (n + 1)).boundary W)] (z : c.Double) :
    (𝓡∂ (n + 1)).boundary W :=
  (invFun c (DoubleAlong.fold _ (homeomorphDoubleAlong c z))).1

variable [Nonempty ((𝓡∂ (n + 1)).boundary W)]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The projection of the band sends a collar point `c (x, t)` of the first copy to `x`. -/
@[simp]
theorem bandProj_inl_apply (p : ↥((𝓡∂ (n + 1)).boundary W) × normalIioOpens 1) :
    bandProj c (inl c (c p)) = p.1 := by
  rw [bandProj, homeomorphDoubleAlong_inl, DoubleAlong.fold_inl, leftInverse_invFun c.injective]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The projection of the band sends a collar point `c (x, t)` of the second copy to `x`. -/
@[simp]
theorem bandProj_inr_apply (p : ↥((𝓡∂ (n + 1)).boundary W) × normalIioOpens 1) :
    bandProj c (inr c (c p)) = p.1 := by
  rw [bandProj, homeomorphDoubleAlong_inr, DoubleAlong.fold_inr, leftInverse_invFun c.injective]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The projection of the band sends the point `(x, t)` of Tau Ceti's seam collar to `x`. -/
@[simp]
theorem bandProj_seamCollar (p : ↥((𝓡∂ (n + 1)).boundary W) × BoundaryPushout.signedDepth) :
    bandProj c (BoundaryPushout.seamCollar c c
      (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) p) = p.1 := by
  rcases le_total 0 (p.2 : ℝ) with h | h
  · rw [seamCollar_eq_inl c p.1 h, bandProj_inl_apply]
  · rw [seamCollar_eq_inr c p.1 h, bandProj_inr_apply]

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
