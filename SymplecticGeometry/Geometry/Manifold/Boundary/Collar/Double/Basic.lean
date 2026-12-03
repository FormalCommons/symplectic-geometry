/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.End
public import TauCeti.Geometry.Manifold.Gluing.Boundary
public import TauCeti.Topology.Constructions.DoubleAlong.Separation
public import SymplecticGeometry.Geometry.Manifold.ModelTransport.Remodel
public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Local
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.ModelTransport.EuclideanSpace
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Interior
import SymplecticGeometry.Geometry.Manifold.Boundary.Charts
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset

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
Ceti's charted interior `(𝓡∂ (n + 1)).interior W`, and the band `(-1, 1) × ∂W`, re-modelled
along `EuclideanSpace.consDiffeomorph`. The point `(s, x)` of the band is the collar
point `c (x, -s)` of the first copy for `s ≤ 0`, and `c (x, s)` of the second copy for `s ≥ 0`:
the band map is defined as the point `(x, -s)` of Tau Ceti's seam collar
`TauCeti.BoundaryPushout.seamCollar` (`Double.bandMap_eq_seamCollar`), and its gluing formulas,
injectivity and openness come from `TauCeti.BoundaryPushout.seamCollar_of_nonneg`,
`seamCollar_of_nonpos` and `isOpenEmbedding_seamCollar`. That the three pieces are smooth local
diffeomorphisms into the double comes from
`TauCeti.BoundaryPushout.isLocalDiffeomorph_inl_interior`, `isLocalDiffeomorph_inr_interior`
and `isLocalDiffeomorph_seamCollar`; that they cover the double, from
`TauCeti.BoundaryPushout.compl_seam_eq_union_interiors`.

The type `c.Double` is a definition that keeps `c`, since its smooth structure depends on `c`.

## Main definitions

* `TauCeti.SmoothCollar.Double`: the double of `W` along `c`, with its smooth structure
  `Double.instChartedSpace`, `Double.instIsManifold`.
* `TauCeti.SmoothCollar.Double.inl`, `Double.inr`: the two copies of `W`;
  `Double.inlInterior`, `Double.inrInterior`: the two copies of its interior.
* `TauCeti.SmoothCollar.Double.bandMap`: the band `(-1, 1) × ∂W` in the double.
* `TauCeti.SmoothCollar.Double.BandPiece`, `Double.bandIncl`: the band `(-1, 1) × ∂W`, with
  `(-1, 1)` as Tau Ceti's `TauCeti.BoundaryPushout.signedDepth`, re-modelled on `ℝⁿ⁺¹`, and its
  map into the double, one of the three pieces.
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
* `TauCeti.SmoothCollar.Double.bandMap_eq_seamCollar`: the band is Tau Ceti's seam collar with
  the depth reflected; `bandMap_of_nonpos`, `bandMap_of_nonneg`: the gluing formulas;
  `inl_apply_eq_bandMap`, `inr_apply_eq_bandMap`: collar points of the two copies on the band;
  `injOn_bandMap`, `isOpen_bandMap_image`, `isLocalDiffeomorphOn_bandMap` on
  `(-1, 1) × ∂W`.
* `TauCeti.SmoothCollar.Double.bandIncl_remodelDiffeomorph`, `range_bandIncl`,
  `isOpenEmbedding_bandIncl`, `isLocalDiffeomorph_bandIncl`: the band piece is the band map read
  on `(-1, 1) × ∂W`, and an open embedding and a local diffeomorphism.
* `TauCeti.SmoothCollar.Double.range_inlInterior_union_range_inrInterior_union`: the three pieces
  cover the double; `disjoint_range_inlInterior_inrInterior`; `range_inlInterior`,
  `range_inrInterior`.
* `TauCeti.SmoothCollar.Double.bandMap_mem_range_inlInterior_iff`,
  `bandMap_mem_range_inrInterior_iff`: the point `(s, x)` of the band lies on the first copy of
  the interior exactly when `s < 0`, and on the second exactly when `0 < s`;
  `dense_range_inlInterior_union_range_inrInterior`: the two copies are dense.
* `TauCeti.SmoothCollar.Double.bandProj_bandMap`, `contMDiffOn_bandProj`.

## References

* M. W. Hirsch, *Differential Topology*, Springer GTM 33, 1976, Chapter 8, §2 (gluing manifolds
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
  simp only [mem_signedDepth, mem_Ioo]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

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

/-! ### The band as a subset of the double -/

open scoped Classical in
/-- The point `(s, x)` of the band `(-1, 1) × ∂W` in the double: the point `(x, -s)` of Tau Ceti's
seam collar `TauCeti.BoundaryPushout.seamCollar` (`bandMap_eq_seamCollar`), that is, the collar
point `c (x, -s)` of the first copy of `W` for `s ≤ 0`, and the collar point `c (x, s)` of the
second copy for `s ≥ 0`. Its values for `s ∉ (-1, 1)` are junk. -/
def bandMap (p : ℝ × (𝓡∂ (n + 1)).boundary W) : c.Double :=
  if h : -p.1 ∈ BoundaryPushout.signedDepth then
    BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)
      (p.2, ⟨-p.1, h⟩)
  else inl c p.2

/-- The point `(s, x)` of the band is the point `(x, -s)` of Tau Ceti's seam collar. -/
theorem bandMap_eq_seamCollar {s : ℝ} (hs : -s ∈ BoundaryPushout.signedDepth)
    (x : (𝓡∂ (n + 1)).boundary W) :
    bandMap c (s, x) =
      BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)
        (x, ⟨-s, hs⟩) := by
  simp only [bandMap, hs, ↓reduceDIte]
  -- The two sides differ only in the proofs that `-s` is a signed depth.
  rfl

/-- For `s ∈ (-1, 0]`, the point `(s, x)` of the band is the collar point `c (x, -s)` of the first
copy of `W`. -/
theorem bandMap_of_nonpos {s : ℝ} (hs : s ≤ 0) (hs' : -1 < s) (x : (𝓡∂ (n + 1)).boundary W) :
    bandMap c (s, x) = inl c (c (x, normalIioRay ⟨-s, by rw [mem_Iio]; linarith⟩)) := by
  have h : -s ∈ BoundaryPushout.signedDepth :=
    BoundaryPushout.neg_mem_signedDepth.2
      (BoundaryPushout.mem_signedDepth.2 ⟨hs', hs.trans_lt one_pos⟩)
  rw [bandMap_eq_seamCollar c h, BoundaryPushout.seamCollar_of_nonneg _ _ _ _ (neg_nonneg.2 hs),
    inl_def]
  congr 3
  exact Subtype.ext (by simp)

/-- For `s ∈ [0, 1)`, the point `(s, x)` of the band is the collar point `c (x, s)` of the second
copy of `W`. -/
theorem bandMap_of_nonneg {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (x : (𝓡∂ (n + 1)).boundary W) :
    bandMap c (s, x) = inr c (c (x, normalIioRay ⟨s, hs'⟩)) := by
  have h : -s ∈ BoundaryPushout.signedDepth :=
    BoundaryPushout.neg_mem_signedDepth.2
      (BoundaryPushout.mem_signedDepth.2 ⟨neg_one_lt_zero.trans_le hs, hs'⟩)
  rw [bandMap_eq_seamCollar c h, BoundaryPushout.seamCollar_of_nonpos _ _ _ _ (neg_nonpos.2 hs),
    inr_def]
  congr 3
  exact Subtype.ext (by simp)

/-- The point `(0, x)` of the band is the boundary point `x` of `W`. -/
@[simp]
theorem bandMap_zero (x : (𝓡∂ (n + 1)).boundary W) : bandMap c (0, x) = inl c x := by
  rw [bandMap_of_nonpos c le_rfl neg_one_lt_zero, ← c.apply_zero]
  congr 3
  exact Subtype.ext (by simp)

/-- The collar point `c (x, t)` of the first copy of `W` is the point `(-t, x)` of the band. -/
theorem inl_apply_eq_bandMap (x : (𝓡∂ (n + 1)).boundary W) (t : normalIioOpens 1) :
    inl c (c (x, t)) = bandMap c (-(t : EuclideanHalfSpace 1).val 0, x) := by
  have h1 := mem_normalIioOpens.1 t.property
  rw [bandMap_of_nonpos c (neg_nonpos.2 (t : EuclideanHalfSpace 1).property) (by linarith)]
  congr 3
  exact Subtype.ext (by simp [normalRay_normalCoord])

/-- The collar point `c (x, t)` of the second copy of `W` is the point `(t, x)` of the band. -/
theorem inr_apply_eq_bandMap (x : (𝓡∂ (n + 1)).boundary W) (t : normalIioOpens 1) :
    inr c (c (x, t)) = bandMap c ((t : EuclideanHalfSpace 1).val 0, x) := by
  rw [bandMap_of_nonneg c (t : EuclideanHalfSpace 1).property (mem_normalIioOpens.1 t.property)]
  congr 3
  exact Subtype.ext (by simp [normalRay_normalCoord])

/-- On `(-1, 1) × ∂W`, the band map is injective. -/
theorem injOn_bandMap : InjOn (bandMap c) (Ioo (-1) 1 ×ˢ univ) := by
  rintro ⟨s, x⟩ ⟨hs, -⟩ ⟨s', x'⟩ ⟨hs', -⟩ h
  rw [bandMap_eq_seamCollar c
      (BoundaryPushout.neg_mem_signedDepth.2 (BoundaryPushout.mem_signedDepth.2 hs)),
    bandMap_eq_seamCollar c
      (BoundaryPushout.neg_mem_signedDepth.2 (BoundaryPushout.mem_signedDepth.2 hs'))] at h
  have h' := (BoundaryPushout.isOpenEmbedding_seamCollar _ _ _).injective h
  simp only [Prod.mk.injEq, Subtype.mk.injEq, neg_inj] at h'
  rw [h'.1, h'.2]

/-- The point `(-t, x)` of `ℝ × ∂W` for the point `(x, t)` of Tau Ceti's cylinder around the
seam. -/
private def ofSeam (p : (𝓡∂ (n + 1)).boundary W × BoundaryPushout.signedDepth) :
    ℝ × (𝓡∂ (n + 1)).boundary W :=
  (-(p.2 : ℝ), p.1)

private theorem bandMap_ofSeam (p : (𝓡∂ (n + 1)).boundary W × BoundaryPushout.signedDepth) :
    bandMap c (ofSeam p) =
      BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) p := by
  rw [ofSeam, bandMap_eq_seamCollar c (by rw [neg_neg]; exact p.2.property)]
  congr 1
  exact Prod.ext rfl (Subtype.ext (neg_neg _))

/-- The band map sends open subsets of `(-1, 1) × ∂W` to open subsets of the double. -/
theorem isOpen_bandMap_image {U : Set (ℝ × (𝓡∂ (n + 1)).boundary W)}
    (hU : U ⊆ Ioo (-1) 1 ×ˢ univ) (ho : IsOpen U) : IsOpen (bandMap c '' U) := by
  have h : bandMap c '' U =
      BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞) ''
        (ofSeam ⁻¹' U) := by
    refine Subset.antisymm ?_ (image_subset_iff.2 fun p hp ↦ ⟨_, hp, bandMap_ofSeam c p⟩)
    rintro _ ⟨⟨s, x⟩, hp, rfl⟩
    refine ⟨(x, ⟨-s, BoundaryPushout.neg_mem_signedDepth.2
      (BoundaryPushout.mem_signedDepth.2 (hU hp).1)⟩), ?_,
      (bandMap_eq_seamCollar c _ x).symm⟩
    simpa [ofSeam] using hp
  rw [h]
  exact (BoundaryPushout.isOpenEmbedding_seamCollar _ _ _).isOpenMap _
    (ho.preimage ((continuous_subtypeVal.comp continuous_snd).neg.prodMk continuous_fst))

variable [IsManifold (𝓡∂ (n + 1)) ∞ W]

/-! ### The pieces -/

variable (n W) in
/-- The band `(-1, 1) × ∂W`, re-modelled on `ℝⁿ⁺¹` along `EuclideanSpace.consDiffeomorph`. -/
abbrev BandPiece : Type u :=
  Remodel (EuclideanSpace.consDiffeomorph n ∞)
    (BoundaryPushout.signedDepth × (𝓡∂ (n + 1)).boundary W)

/-- The coordinates `(s, x)` of a point of the band, as a point of `ℝ × ∂W`. -/
private def bandCoord : BandPiece n W → ℝ × (𝓡∂ (n + 1)).boundary W :=
  Prod.map Subtype.val id ∘ (remodelDiffeomorph (EuclideanSpace.consDiffeomorph n ∞) _).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem bandCoord_mem (q : BandPiece n W) : bandCoord q ∈ Ioo (-1) 1 ×ˢ univ :=
  ⟨BoundaryPushout.mem_signedDepth.1
    ((remodelDiffeomorph (EuclideanSpace.consDiffeomorph n ∞) _).symm q).1.property, trivial⟩

/-- The point of the double at a point `(s, x)` of the band, the point `bandMap c (s, x)`
(`bandIncl_remodelDiffeomorph`). -/
def bandIncl (q : BandPiece n W) : c.Double :=
  bandMap c (bandCoord q)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The point `(s, x)` of the band piece is the point `bandMap c (s, x)` of the double. -/
theorem bandIncl_remodelDiffeomorph
    (p : BoundaryPushout.signedDepth × (𝓡∂ (n + 1)).boundary W) :
    bandIncl c (remodelDiffeomorph (EuclideanSpace.consDiffeomorph n ∞) _ p) =
      bandMap c (p.1, p.2) := by
  rw [bandIncl, bandCoord, comp_apply, Diffeomorph.symm_apply_apply, Prod.map_apply, id_eq]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The band piece covers the image of `(-1, 1) × ∂W` under the band map. -/
theorem range_bandIncl : range (bandIncl c (n := n)) = bandMap c '' (Ioo (-1) 1 ×ˢ univ) := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨bandCoord q, bandCoord_mem q, rfl⟩
  · rintro ⟨⟨s, x⟩, hs, rfl⟩
    exact ⟨remodelDiffeomorph (EuclideanSpace.consDiffeomorph n ∞) _
      (⟨s, BoundaryPushout.mem_signedDepth.2 hs.1⟩, x), bandIncl_remodelDiffeomorph c _⟩

/-- The reflection `s ↦ -s` of Tau Ceti's signed depths `(-1, 1)`. -/
private def negDepth (s : BoundaryPushout.signedDepth) : BoundaryPushout.signedDepth :=
  ⟨-s, BoundaryPushout.neg_mem_signedDepth.2 s.property⟩

private theorem isLocalDiffeomorph_negDepth : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ negDepth := by
  have h : (Subtype.val ∘ negDepth : BoundaryPushout.signedDepth → ℝ) = Neg.neg ∘ Subtype.val :=
    funext fun s ↦ by rw [comp_apply, negDepth, comp_apply]
  rw [← IsLocalDiffeomorph.subtypeVal_comp_iff, h]
  exact fun s ↦ (isLocalDiffeomorph_subtype_val s).comp (hg := isLocalDiffeomorph_neg _)

/-- The point `(s, x)` of the band, as the point `(x, -s)` of Tau Ceti's cylinder around the
seam. -/
private def toSeam (p : BoundaryPushout.signedDepth × (𝓡∂ (n + 1)).boundary W) :
    (𝓡∂ (n + 1)).boundary W × BoundaryPushout.signedDepth :=
  (p.2, negDepth p.1)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem isLocalDiffeomorph_toSeam :
    IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ)) ∞ (toSeam (n := n) (W := W)) :=
  fun p ↦ ((isLocalDiffeomorph_negDepth p.1).prodMap (isLocalDiffeomorph_id p.2)).comp
    (hg := (Diffeomorph.prodComm 𝓘(ℝ) (𝓡 n) BoundaryPushout.signedDepth
      ((𝓡∂ (n + 1)).boundary W) ∞).isLocalDiffeomorph _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem bandIncl_eq_seamCollar (q : BandPiece n W) :
    bandIncl c q =
      BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)
        (toSeam ((remodelDiffeomorph (EuclideanSpace.consDiffeomorph n ∞) _).symm q)) := by
  rw [bandIncl, bandCoord, comp_apply, Prod.map_apply, id_eq, toSeam, negDepth,
    bandMap_eq_seamCollar c]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The band piece is an open embedding into the double. -/
theorem isOpenEmbedding_bandIncl : IsOpenEmbedding (bandIncl c (n := n)) := by
  have h : IsOpenEmbedding (toSeam (n := n) (W := W)) := by
    refine .of_continuous_injective_isOpenMap
      isLocalDiffeomorph_toSeam.isLocalHomeomorph.continuous ?_ isLocalDiffeomorph_toSeam.isOpenMap
    rintro ⟨s, x⟩ ⟨s', x'⟩ h
    simp only [toSeam, negDepth, Prod.mk.injEq, Subtype.mk.injEq, neg_inj] at h
    rw [Subtype.ext h.2, h.1]
  rw [show bandIncl c = _ from funext (bandIncl_eq_seamCollar c)]
  exact ((BoundaryPushout.isOpenEmbedding_seamCollar _ _ _).comp h).comp
    (remodelDiffeomorph (EuclideanSpace.consDiffeomorph n ∞) _).symm.toHomeomorph.isOpenEmbedding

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

/-- The band piece is a smooth local diffeomorphism into the double. -/
theorem isLocalDiffeomorph_bandIncl :
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (bandIncl c (n := n)) := by
  have hs : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) ∞ (N := c.Double)
      (BoundaryPushout.seamCollar c c (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞)) :=
    BoundaryPushout.isLocalDiffeomorph_seamCollar c c _
  exact fun q ↦
    (((remodelDiffeomorph (EuclideanSpace.consDiffeomorph n ∞) _).symm.isLocalDiffeomorph q).comp
      (hg := isLocalDiffeomorph_toSeam _)).comp (hg := hs _) |>.congr_of_eventuallyEq
      (.of_forall fun _ ↦ bandIncl_eq_seamCollar c _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
private theorem isLocalDiffeomorph_bandCoord :
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓘(ℝ).prod (𝓡 n)) ∞ (bandCoord (n := n) (W := W)) :=
  fun q ↦ ((remodelDiffeomorph (EuclideanSpace.consDiffeomorph n ∞) _).symm.isLocalDiffeomorph
    q).comp
    (hg := (isLocalDiffeomorph_subtype_val.prodMap isLocalDiffeomorph_id) _)

/-- On `(-1, 1) × ∂W`, the band map is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorphOn_bandMap :
    IsLocalDiffeomorphOn (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ (bandMap c) (Ioo (-1) 1 ×ˢ univ) := by
  rintro ⟨⟨s, x⟩, hs, -⟩
  let q : BandPiece n W :=
    remodelDiffeomorph (EuclideanSpace.consDiffeomorph n ∞)
      (BoundaryPushout.signedDepth × (𝓡∂ (n + 1)).boundary W)
      (⟨s, BoundaryPushout.mem_signedDepth.2 hs⟩, x)
  have h : IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (bandMap c ∘ bandCoord) q :=
    isLocalDiffeomorph_bandIncl c q
  have hq : bandCoord q = (s, x) := by
    simp only [q, bandCoord, comp_apply, Diffeomorph.symm_apply_apply, Prod.map_apply, id_eq]
  have := h.of_comp_right (isLocalDiffeomorph_bandCoord q)
  rwa [hq] at this

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The two copies of the interior of `W` and the band cover the double: off the seam, the copies
of the interior cover it (`TauCeti.BoundaryPushout.compl_seam_eq_union_interiors`), and the seam
is the middle of the band. -/
theorem range_inlInterior_union_range_inrInterior_union :
    range (inlInterior c) ∪ range (inrInterior c) ∪ bandMap c '' (Ioo (-1) 1 ×ˢ univ) = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  by_cases hz : z ∈ range fun x : (𝓡∂ (n + 1)).boundary W ↦ inl c x
  · obtain ⟨x, rfl⟩ := hz
    exact Or.inr ⟨(0, x), ⟨by norm_num, trivial⟩, bandMap_zero c x⟩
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
/-- A point `(s, x)` of the band lies on the first copy of the interior of `W` exactly when
`s < 0`. -/
theorem bandMap_mem_range_inlInterior_iff {s : ℝ} (hs : s ∈ Ioo (-1) 1)
    (x : (𝓡∂ (n + 1)).boundary W) : bandMap c (s, x) ∈ range (inlInterior c) ↔ s < 0 := by
  constructor
  · rintro ⟨q, hq⟩
    by_contra h
    rw [bandMap_of_nonneg c (not_lt.1 h) hs.2, inlInterior_apply] at hq
    exact disjoint_left.1 (𝓡∂ (n + 1)).disjoint_interior_boundary q.property
      ((inl_eq_inr_iff c).1 hq).2
  · intro h
    rw [bandMap_of_nonpos c h.le hs.1]
    refine ⟨⟨_, ?_⟩, by rw [inlInterior_apply]⟩
    rw [c.apply_mem_interior_iff_pos, normalIioRay_coe_apply_of_nonneg _ (by linarith)]
    linarith

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- A point `(s, x)` of the band lies on the second copy of the interior of `W` exactly when
`0 < s`. -/
theorem bandMap_mem_range_inrInterior_iff {s : ℝ} (hs : s ∈ Ioo (-1) 1)
    (x : (𝓡∂ (n + 1)).boundary W) : bandMap c (s, x) ∈ range (inrInterior c) ↔ 0 < s := by
  constructor
  · rintro ⟨q, hq⟩
    by_contra h
    rw [bandMap_of_nonpos c (not_lt.1 h) hs.1, inrInterior_apply] at hq
    obtain ⟨h₁, h₂⟩ := (inl_eq_inr_iff c).1 hq.symm
    exact disjoint_left.1 (𝓡∂ (n + 1)).disjoint_interior_boundary q.property (h₁ ▸ h₂)
  · intro h
    rw [bandMap_of_nonneg c h.le hs.2]
    refine ⟨⟨_, ?_⟩, by rw [inrInterior_apply]⟩
    rw [c.apply_mem_interior_iff_pos, normalIioRay_coe_apply_of_nonneg _ h.le]
    exact h

/-- The two copies of the interior of `W` are dense in the double: the rest is the middle
`bandMap c '' ({0} ×ˢ univ)` of the band, a limit of points `(s, x)` with `s < 0`. -/
theorem dense_range_inlInterior_union_range_inrInterior :
    Dense (range (inlInterior c) ∪ range (inrInterior c)) := by
  intro z
  rcases (range_inlInterior_union_range_inrInterior_union c ▸ mem_univ z :
    z ∈ range (inlInterior c) ∪ range (inrInterior c) ∪ bandMap c '' (Ioo (-1) 1 ×ˢ univ))
    with hz | ⟨⟨s, x⟩, ⟨hs, -⟩, rfl⟩
  · exact subset_closure hz
  rcases lt_trichotomy s 0 with h | rfl | h
  · exact subset_closure (Or.inl ((bandMap_mem_range_inlInterior_iff c hs x).2 h))
  · have hg : ContinuousAt (fun t : ℝ ↦ bandMap c (t, x)) 0 := by
      have hU : Ioo (-1) 1 ×ˢ univ ∈ 𝓝 ((0 : ℝ), x) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩
      exact (((isLocalDiffeomorphOn_bandMap c).contMDiffOn.continuousOn).continuousAt hU).comp
        (f := fun t : ℝ ↦ (t, x)) (Continuous.prodMk_left x).continuousAt
    -- The points `(t, x)` with `-1 < t < 0` lie on the first copy.
    have hmem : ∀ᶠ t in 𝓝[<] (0 : ℝ),
        bandMap c (t, x) ∈ range (inlInterior c) ∪ range (inrInterior c) := by
      filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
      exact Or.inl ((bandMap_mem_range_inlInterior_iff c ⟨ht.1, ht.2.trans one_pos⟩ x).2 ht.2)
    exact mem_closure_of_tendsto (hg.tendsto.mono_left nhdsWithin_le_nhds) hmem
  · exact subset_closure (Or.inr ((bandMap_mem_range_inrInterior_iff c hs x).2 h))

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
/-- The projection of the band sends the point `(s, x)` of the band to `x`. -/
theorem bandProj_bandMap {s : ℝ} (hs : s ∈ Ioo (-1) 1) (x : (𝓡∂ (n + 1)).boundary W) :
    bandProj c (bandMap c (s, x)) = x := by
  rcases le_total s 0 with h | h
  · rw [bandMap_of_nonpos c h hs.1, bandProj_inl_apply]
  · rw [bandMap_of_nonneg c h hs.2, bandProj_inr_apply]

/-- The projection of the band onto `∂W` is smooth on the band. -/
theorem contMDiffOn_bandProj :
    ContMDiffOn (𝓡 (n + 1)) (𝓡 n) ∞ (bandProj c) (bandMap c '' (Ioo (-1) 1 ×ˢ univ)) := by
  rw [← range_bandIncl]
  rintro _ ⟨q, rfl⟩
  -- Read on the band piece, the projection is the second coordinate.
  have hcomp : bandProj c ∘ bandIncl c = Prod.snd ∘ bandCoord (n := n) (W := W) := funext fun q ↦ by
    rw [comp_apply, bandIncl, bandProj_bandMap c (bandCoord_mem q).1, comp_apply]
  refine (((isLocalDiffeomorph_bandIncl c q).contMDiffAt_comp_iff le_rfl).1 ?_).contMDiffWithinAt
  rw [hcomp]
  exact (contMDiff_snd.comp isLocalDiffeomorph_bandCoord.contMDiff).contMDiffAt

end Double

end TauCeti.SmoothCollar

end
