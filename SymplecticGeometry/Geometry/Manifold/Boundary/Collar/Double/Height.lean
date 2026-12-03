/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
public import TauCeti.Geometry.Manifold.RegularValue
public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Double.Basic
import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Double.Topology
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The height function of the double

For a manifold `W` modelled on the half-space with a smooth collar `c`, the double `c.Double`
carries a smooth function `Double.height c : c.Double → ℝ` that splits it into its two copies of
`W`. It is read on Tau Ceti's seam collar
`TauCeti.BoundaryPushout.seamCollar c c (.refl _ _ _)`, the cylinder `∂W × (-1, 1)` around the
seam, which in Tau Ceti's convention meets the first copy of `W` at nonnegative depth: at the
point `(x, t)` the height is `smoothSign (-t)`, for the smooth odd function
`smoothSign : ℝ → ℝ` with `smoothSign s = s` for `|s| ≤ 1/4`, `smoothSign s = ±1` for
`±s ≥ 1/2`, and of the sign of `s`. Off the seam collar it is `-1` on the first copy of `W` and
`1` on the second. So `{height ≤ 0}` is the first copy of `W`, `{height < 0}` the first copy of
its interior and `{height = 0}` the common boundary, and `0` is a regular value.

## Main definitions

* `TauCeti.SmoothCollar.Double.height`: the height function of the double.
* `TauCeti.SmoothCollar.Double.homeomorphSublevel`: `W` is homeomorphic to `{height ≤ 0}`, by the
  first copy `Double.inl`.

## Main results

* `TauCeti.SmoothCollar.Double.contMDiff_height`: `height` is smooth, when `∂W` is compact and `W`
  is Hausdorff.
* `TauCeti.SmoothCollar.Double.isRegularValue_height_zero`: `0` is a regular value of `height`.
* `TauCeti.SmoothCollar.Double.preimage_height_Iic`, `preimage_height_Iio`,
  `preimage_height_zero`: the sublevel set, the strict sublevel set and the level set of `0`.
* `TauCeti.SmoothCollar.Double.image_interior_homeomorphSublevel`: `homeomorphSublevel` maps the
  interior of `W` onto `{height < 0}`.
* `TauCeti.SmoothCollar.Double.height_seamCollar`: the height of the point `(x, t)` of the seam
  collar is `smoothSign (-t)`.
* `TauCeti.SmoothCollar.Double.preimage_height_Iic_subset_range_inlInterior_union_range_seamCollar`,
  `preimage_height_Ici_subset_range_inrInterior_union_range_seamCollar`: `{height ≤ 0}` and
  `{height ≥ 0}` lie in the open sets made of a copy of the interior of `W` and the range of the
  seam collar, which cover the double and meet in that range.

## Implementation notes

Smoothness needs `∂W` compact: the part of the seam collar where `|t| ≤ 1/2` is then compact,
hence closed in the Hausdorff double, and off it `height` is locally constant on each copy of the
interior. Without compactness the collar points of depth `1/2` may accumulate at a point of `W`
outside the collar.

## References

* M. W. Hirsch, *Differential Topology*, Springer GTM 33, 1976, Chapter 8, §2 (gluing manifolds
  along boundaries by collars).
-/

public section

open Set Function Topology Manifold SymplecticGeometry
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.SmoothCollar.Double
open _root_.TauCeti.EuclideanHalfSpace BoundaryPushout

/-! ### The height function -/

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  (c : SmoothCollar n ∞ W)

open scoped Classical in
/-- The height function of the double `c.Double`: at the point `(x, t)` of Tau Ceti's seam collar
`seamCollar` it is `smoothSign (-t)`, a smooth function of `t` equal to `-t` for
`|t| ≤ 1/4`, to `-1` for `t ≥ 1/2` and to `1` for `t ≤ -1/2`, and of the sign of `-t`; off the
seam collar it is `-1` on the first copy of `W` and `1` on the second. -/
def height (z : c.Double) : ℝ :=
  if h : z ∈ range (α := c.Double) (seamCollar c c (.refl _ _ _)) then
    smoothSign (-(h.choose.2 : ℝ))
  else if z ∈ range (inl c) then -1 else 1

/-- The height of the point `(x, t)` of the seam collar is `smoothSign (-t)`. -/
theorem height_seamCollar (x : (𝓡∂ (n + 1)).boundary W) (t : signedDepth) :
    height c (seamCollar c c (.refl _ _ _) (x, t)) = smoothSign (-(t : ℝ)) := by
  have h : seamCollar c c (.refl _ _ _) (x, t) ∈
      range (α := c.Double) (seamCollar c c (.refl _ _ _)) :=
    mem_range_self _
  unfold height
  exact (dite_eq_left h).trans (congrArg (fun p ↦ smoothSign (-(p.2 : ℝ)))
    ((isOpenEmbedding_seamCollar _ _ _).injective h.choose_spec))

/-- Near depth `0`, the height of the point `(x, t)` of the seam collar is `-t`. -/
theorem height_seamCollar_of_abs_le (x : (𝓡∂ (n + 1)).boundary W)
    {t : signedDepth} (ht : |(t : ℝ)| ≤ 1 / 4) :
    height c (seamCollar c c (.refl _ _ _) (x, t)) = -t := by
  rw [height_seamCollar, smoothSign_of_abs_le (by rwa [abs_neg])]

/-- On the seam collar, the height is an odd function of the depth. -/
theorem height_seamCollar_negDepth (x : (𝓡∂ (n + 1)).boundary W)
    (t : signedDepth) :
    height c (seamCollar c c (.refl _ _ _) (x, negDepth t)) =
      -height c (seamCollar c c (.refl _ _ _) (x, t)) := by
  rw [height_seamCollar, height_seamCollar, coe_negDepth, smoothSign_neg]

/-- The height of the point `(x, t)` of the seam collar is `-1` for `t ≥ 1/2`. -/
theorem height_seamCollar_of_le (x : (𝓡∂ (n + 1)).boundary W)
    {t : signedDepth} (ht : 1 / 2 ≤ (t : ℝ)) :
    height c (seamCollar c c (.refl _ _ _) (x, t)) = -1 := by
  rw [height_seamCollar, smoothSign_of_le_neg (neg_le_neg ht)]

/-- The height of the point `(x, t)` of the seam collar is `1` for `t ≤ -1/2`. -/
theorem height_seamCollar_of_le_neg (x : (𝓡∂ (n + 1)).boundary W)
    {t : signedDepth} (ht : (t : ℝ) ≤ -(1 / 2)) :
    height c (seamCollar c c (.refl _ _ _) (x, t)) = 1 := by
  rw [height_seamCollar, smoothSign_of_le (le_neg_of_le_neg ht)]

/-- On the seam collar, the height is negative exactly where the depth is positive. -/
theorem height_seamCollar_lt_zero_iff (x : (𝓡∂ (n + 1)).boundary W)
    (t : signedDepth) : height c (seamCollar c c (.refl _ _ _) (x, t)) < 0 ↔ 0 < (t : ℝ) := by
  rw [height_seamCollar, smoothSign_lt_zero_iff, neg_lt_zero]

/-- On the seam collar, the height vanishes exactly where the depth does. -/
theorem height_seamCollar_eq_zero_iff (x : (𝓡∂ (n + 1)).boundary W)
    (t : signedDepth) : height c (seamCollar c c (.refl _ _ _) (x, t)) = 0 ↔ (t : ℝ) = 0 := by
  rw [height_seamCollar, smoothSign_eq_zero_iff, neg_eq_zero]

private theorem depth_eq_zero_iff (t : normalIioOpens 1) :
    (t : EuclideanHalfSpace 1).val 0 = 0 ↔ t = normalIioOpensZero one_pos := by
  rw [← Subtype.coe_inj, coe_normalIioOpensZero, EuclideanHalfSpace.eq_zero_iff]

/-- A point of the first copy of `W` lies on the seam collar exactly when it lies in the collar. -/
private theorem inl_mem_range_seamCollar_iff {w : W} :
    inl c w ∈ range (α := c.Double) (seamCollar c c (.refl _ _ _)) ↔ w ∈ range c := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, t⟩, h⟩
    rcases le_total 0 (t : ℝ) with h0 | h0
    · rw [seamCollar_eq_inl c x h0, inl_eq_inl_iff] at h
      exact ⟨_, h⟩
    · rw [seamCollar_eq_inr c x h0, eq_comm, inl_eq_inr_iff] at h
      exact ⟨_, h.1.symm⟩
  · rintro ⟨⟨x, t⟩, rfl⟩
    rw [inl_apply_eq_seamCollar]
    exact mem_range_self _

/-- A point of the second copy of `W` lies on the seam collar exactly when it lies in the
collar. -/
private theorem inr_mem_range_seamCollar_iff {w : W} :
    inr c w ∈ range (α := c.Double) (seamCollar c c (.refl _ _ _)) ↔ w ∈ range c := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, t⟩, h⟩
    rcases le_total 0 (t : ℝ) with h0 | h0
    · rw [seamCollar_eq_inl c x h0, inl_eq_inr_iff] at h
      exact ⟨_, h.1⟩
    · rw [seamCollar_eq_inr c x h0, inr_eq_inr_iff] at h
      exact ⟨_, h⟩
  · rintro ⟨⟨x, t⟩, rfl⟩
    rw [inr_apply_eq_seamCollar]
    exact mem_range_self _

/-- Away from the collar, the height of the first copy of `W` is `-1`. -/
theorem height_inl_of_notMem_range {w : W} (hw : w ∉ range c) : height c (inl c w) = -1 := by
  rw [height, dite_eq_right ((inl_mem_range_seamCollar_iff c).not.2 hw),
    ite_eq_left (mem_range_self w)]

/-- Away from the collar, the height of the second copy of `W` is `1`. -/
theorem height_inr_of_notMem_range {w : W} (hw : w ∉ range c) : height c (inr c w) = 1 := by
  have hl : inr c w ∉ range (inl c) := by
    rintro ⟨v, hv⟩
    obtain ⟨rfl, hb⟩ := (inl_eq_inr_iff c).1 hv
    exact hw (c.boundary_subset_range hb)
  rw [height, dite_eq_right ((inr_mem_range_seamCollar_iff c).not.2 hw), ite_eq_right hl]

/-- The height is nonpositive on the first copy of `W`, and vanishes there exactly on `∂W`. -/
private theorem height_inl_nonpos_and_eq_zero_iff (w : W) :
    height c (inl c w) ≤ 0 ∧ (height c (inl c w) = 0 ↔ w ∈ (𝓡∂ (n + 1)).boundary W) := by
  by_cases hw : w ∈ range c
  · obtain ⟨⟨x, t⟩, rfl⟩ := hw
    rw [inl_apply_eq_seamCollar, height_seamCollar_eq_zero_iff, height_seamCollar,
      smoothSign_nonpos_iff, neg_nonpos, c.apply_mem_boundary_iff, ← depth_eq_zero_iff]
    exact ⟨(t : EuclideanHalfSpace 1).property, Iff.rfl⟩
  · rw [height_inl_of_notMem_range c hw]
    exact ⟨by norm_num, by norm_num; exact fun h ↦ hw (c.boundary_subset_range h)⟩

/-- The height is nonnegative on the second copy of `W`, and vanishes there exactly on `∂W`. -/
private theorem height_inr_nonneg_and_eq_zero_iff (w : W) :
    0 ≤ height c (inr c w) ∧ (height c (inr c w) = 0 ↔ w ∈ (𝓡∂ (n + 1)).boundary W) := by
  by_cases hw : w ∈ range c
  · obtain ⟨⟨x, t⟩, rfl⟩ := hw
    rw [inr_apply_eq_seamCollar, height_seamCollar_eq_zero_iff, height_seamCollar,
      smoothSign_nonneg_iff, neg_neg, neg_eq_zero, c.apply_mem_boundary_iff,
      ← depth_eq_zero_iff]
    exact ⟨(t : EuclideanHalfSpace 1).property, Iff.rfl⟩
  · rw [height_inr_of_notMem_range c hw]
    exact ⟨by norm_num, by norm_num; exact fun h ↦ hw (c.boundary_subset_range h)⟩

/-- The height is nonpositive on the first copy of `W`. -/
theorem height_inl_nonpos (w : W) : height c (inl c w) ≤ 0 :=
  (height_inl_nonpos_and_eq_zero_iff c w).1

/-- The height vanishes on the first copy of `W` exactly on `∂W`. -/
theorem height_inl_eq_zero_iff {w : W} :
    height c (inl c w) = 0 ↔ w ∈ (𝓡∂ (n + 1)).boundary W :=
  (height_inl_nonpos_and_eq_zero_iff c w).2

/-- The height is nonnegative on the second copy of `W`. -/
theorem height_inr_nonneg (w : W) : 0 ≤ height c (inr c w) :=
  (height_inr_nonneg_and_eq_zero_iff c w).1

/-- The height vanishes on the second copy of `W` exactly on `∂W`. -/
theorem height_inr_eq_zero_iff {w : W} :
    height c (inr c w) = 0 ↔ w ∈ (𝓡∂ (n + 1)).boundary W :=
  (height_inr_nonneg_and_eq_zero_iff c w).2

/-- The sublevel set `{height ≤ 0}` is the first copy of `W`. -/
theorem preimage_height_Iic : height c ⁻¹' Iic 0 = range (inl c) := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases exists_inl_or_inr c z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact mem_range_self w
    · have hw := (height_inr_eq_zero_iff c).1 (le_antisymm hz (height_inr_nonneg c w))
      exact ⟨w, (inl_eq_inr_iff c).2 ⟨rfl, hw⟩⟩
  · rintro ⟨w, rfl⟩
    exact height_inl_nonpos c w

/-- The level set `{height = 0}` is the slice `∂W × {0}` of the seam collar. -/
theorem preimage_height_zero :
    height c ⁻¹' {0} =
      Set.image (β := c.Double) (seamCollar c c (.refl _ _ _))
        (univ ×ˢ (Subtype.val ⁻¹' {0})) := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hz : height c z = 0 := hz
    rcases exists_inl_or_inr c z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · have hw := (height_inl_eq_zero_iff c).1 hz
      exact ⟨(⟨w, hw⟩, ⟨0, _⟩), ⟨mem_univ _, mem_singleton 0⟩, seamCollar_zero c _⟩
    · have hw := (height_inr_eq_zero_iff c).1 hz
      exact ⟨(⟨w, hw⟩, ⟨0, _⟩), ⟨mem_univ _, mem_singleton 0⟩,
        (seamCollar_zero c _).trans ((inl_eq_inr_iff c).2 ⟨rfl, hw⟩)⟩
  · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
    exact (height_seamCollar_eq_zero_iff c x t).2 ht

/-- The manifold `W` is homeomorphic to the sublevel set `{height ≤ 0}` of the double, by its
first copy `inl`. -/
def homeomorphSublevel : W ≃ₜ height c ⁻¹' Iic 0 :=
  (isEmbedding_inl c).toHomeomorph.trans (Homeomorph.setCongr (preimage_height_Iic c).symm)

/-- The homeomorphism of `W` with `{height ≤ 0}` is the first copy `inl`. -/
@[simp]
theorem coe_homeomorphSublevel (w : W) : (homeomorphSublevel c w : c.Double) = inl c w :=
  (rfl)

variable [IsManifold (𝓡∂ (n + 1)) ∞ W]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The strict sublevel set `{height < 0}` is the first copy of the interior of `W`. -/
theorem preimage_height_Iio : height c ⁻¹' Iio 0 = range (inlInterior c) := by
  rw [range_inlInterior, ← (𝓡∂ (n + 1)).compl_boundary]
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hz : height c z < 0 := hz
    rcases exists_inl_or_inr c z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact mem_image_of_mem _ fun hw ↦ hz.ne ((height_inl_eq_zero_iff c).2 hw)
    · exact absurd hz (height_inr_nonneg c w).not_gt
  · rintro ⟨w, hw, rfl⟩
    exact (height_inl_nonpos c w).lt_of_ne fun h ↦ hw ((height_inl_eq_zero_iff c).1 h)

/-! ### The two open sets around the copies of `W` -/

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The first copy of the interior of `W` together with the seam collar is open in the double. -/
theorem isOpen_range_inlInterior_union_range_seamCollar :
    IsOpen (range (inlInterior c) ∪ range (α := c.Double) (seamCollar c c (.refl _ _ _))) :=
  (isOpenEmbedding_inlInterior c).isOpen_range.union
    (isOpenEmbedding_seamCollar _ _ _).isOpen_range

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The second copy of the interior of `W` together with the seam collar is open in the
double. -/
theorem isOpen_range_inrInterior_union_range_seamCollar :
    IsOpen (range (inrInterior c) ∪ range (α := c.Double) (seamCollar c c (.refl _ _ _))) :=
  (isOpenEmbedding_inrInterior c).isOpen_range.union
    (isOpenEmbedding_seamCollar _ _ _).isOpen_range

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The two copies of the interior of `W`, each with the seam collar, cover the double. -/
theorem range_inlInterior_union_range_seamCollar_union_range_inrInterior_union_range_seamCollar :
    (range (inlInterior c) ∪ range (α := c.Double) (seamCollar c c (.refl _ _ _))) ∪
      (range (inrInterior c) ∪ range (α := c.Double) (seamCollar c c (.refl _ _ _))) = univ := by
  rw [← range_inlInterior_union_range_inrInterior_union_range_seamCollar c]
  ext z
  simp only [mem_union]
  tauto

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The two copies of the interior of `W`, each with the seam collar, meet in the seam collar. -/
theorem range_inlInterior_union_range_seamCollar_inter_range_inrInterior_union_range_seamCollar :
    (range (inlInterior c) ∪ range (α := c.Double) (seamCollar c c (.refl _ _ _))) ∩
      (range (inrInterior c) ∪ range (α := c.Double) (seamCollar c c (.refl _ _ _))) =
        range (α := c.Double) (seamCollar c c (.refl _ _ _)) := by
  refine Subset.antisymm ?_ fun z hz ↦ ⟨Or.inr hz, Or.inr hz⟩
  rintro z ⟨hl | hl, hr | hr⟩
  · exact absurd hr ((disjoint_range_inlInterior_inrInterior c).notMem_of_mem_left hl)
  all_goals assumption

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The sublevel set `{height ≤ 0}` lies in the first copy of the interior of `W` together with
the seam collar. -/
theorem preimage_height_Iic_subset_range_inlInterior_union_range_seamCollar :
    height c ⁻¹' Iic 0 ⊆
      range (inlInterior c) ∪ range (α := c.Double) (seamCollar c c (.refl _ _ _)) := by
  intro z hz
  rcases (range_inlInterior_union_range_inrInterior_union_range_seamCollar c).symm ▸
    mem_univ z with (h | ⟨p, rfl⟩) | h
  · exact Or.inl h
  · rw [inrInterior_apply] at hz
    exact absurd ((height_inr_eq_zero_iff c).1 (le_antisymm hz (height_inr_nonneg c _)))
      (disjoint_left.1 (𝓡∂ (n + 1)).disjoint_interior_boundary p.property)
  · exact Or.inr h

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The superlevel set `{height ≥ 0}` lies in the second copy of the interior of `W` together
with the seam collar. -/
theorem preimage_height_Ici_subset_range_inrInterior_union_range_seamCollar :
    height c ⁻¹' Ici 0 ⊆
      range (inrInterior c) ∪ range (α := c.Double) (seamCollar c c (.refl _ _ _)) := by
  intro z hz
  rcases (range_inlInterior_union_range_inrInterior_union_range_seamCollar c).symm ▸
    mem_univ z with (h | h) | h
  · rw [← preimage_height_Iio c] at h
    exact absurd (mem_Ici.1 hz) (not_le.2 h)
  · exact Or.inl h
  · exact Or.inr h

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- On the seam collar, the height is `smoothSign` of the opposite of the depth. -/
private theorem height_comp_seamCollar :
    height c ∘ (seamCollar c c (.refl _ _ _)) = fun p ↦ smoothSign (-(p.2 : ℝ)) :=
  funext fun p ↦ height_seamCollar c p.1 p.2

/-- The height is smooth at the points of the seam collar. -/
private theorem contMDiffAt_height_seamCollar (p : (𝓡∂ (n + 1)).boundary W ×
    signedDepth) :
    ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ) ∞ (height c) ((seamCollar c c (.refl _ _ _)) p) := by
  have hd : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) ∞ (N := c.Double)
      (seamCollar c c (.refl _ _ _)) :=
    isLocalDiffeomorph_seamCollar c c _
  refine ((hd p).contMDiffAt_comp_iff le_rfl).1 ?_
  rw [height_comp_seamCollar]
  exact ((contDiff_smoothSign.comp contDiff_neg).contMDiff.comp
    (contMDiff_subtypeVal.comp contMDiff_snd)).contMDiffAt

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- Off the middle `|t| ≤ 1/2` of the seam collar, the height is `-1` on the first copy of the
interior of `W`. -/
private theorem height_eq_neg_one {z : c.Double} (hz : z ∈ range (inlInterior c))
    (hK : z ∉ Set.image (β := c.Double) (seamCollar c c (.refl _ _ _))
      (univ ×ˢ (Subtype.val ⁻¹' Icc (-(1 / 2)) (1 / 2)))) :
    height c z = -1 := by
  obtain ⟨p, rfl⟩ := hz
  rw [inlInterior_apply] at hK ⊢
  by_cases hw : p.val ∈ range c
  · obtain ⟨⟨x, t⟩, ht⟩ := hw
    rw [← ht, inl_apply_eq_seamCollar] at hK ⊢
    have h0 := (t : EuclideanHalfSpace 1).property
    refine height_seamCollar_of_le c x (le_of_lt ?_)
    by_contra h
    exact hK (mem_image_of_mem _ ⟨mem_univ _, by linarith, not_lt.1 h⟩)
  · exact height_inl_of_notMem_range c hw

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- Off the middle `|t| ≤ 1/2` of the seam collar, the height is `1` on the second copy of the
interior of `W`. -/
private theorem height_eq_one {z : c.Double} (hz : z ∈ range (inrInterior c))
    (hK : z ∉ Set.image (β := c.Double) (seamCollar c c (.refl _ _ _))
      (univ ×ˢ (Subtype.val ⁻¹' Icc (-(1 / 2)) (1 / 2)))) :
    height c z = 1 := by
  obtain ⟨p, rfl⟩ := hz
  rw [inrInterior_apply] at hK ⊢
  by_cases hw : p.val ∈ range c
  · obtain ⟨⟨x, t⟩, ht⟩ := hw
    rw [← ht, inr_apply_eq_seamCollar] at hK ⊢
    have h0 := (t : EuclideanHalfSpace 1).property
    refine height_seamCollar_of_le_neg c x (le_of_lt ?_)
    by_contra h
    exact hK (mem_image_of_mem _ ⟨mem_univ _, not_lt.1 h, by linarith⟩)
  · exact height_inr_of_notMem_range c hw

/-- The height function of the double is smooth, when `W` is Hausdorff with compact boundary. -/
theorem contMDiff_height [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)] :
    ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ (height c) := by
  have hI : IsCompact (Subtype.val ⁻¹' Icc (-(1 / 2) : ℝ) (1 / 2) :
      Set signedDepth) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2]
    · exact isCompact_Icc
    · exact fun s hs ↦ mem_signedDepth.2
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hK : IsClosed (Set.image (β := c.Double) (seamCollar c c (.refl _ _ _))
      (univ ×ˢ (Subtype.val ⁻¹' Icc (-(1 / 2) : ℝ) (1 / 2)))) :=
    IsCompact.isClosed (X := c.Double) ((isCompact_univ.prod hI).image
      (isOpenEmbedding_seamCollar _ _ _).continuous)
  intro z
  by_cases hz : z ∈ range (α := c.Double) (seamCollar c c (.refl _ _ _))
  · obtain ⟨p, rfl⟩ := hz
    exact contMDiffAt_height_seamCollar c p
  have hzK : z ∉ Set.image (β := c.Double) (seamCollar c c (.refl _ _ _))
      (univ ×ˢ (Subtype.val ⁻¹' Icc (-(1 / 2) : ℝ) (1 / 2))) :=
    fun h ↦ hz (image_subset_range _ _ h)
  rcases ((range_inlInterior_union_range_inrInterior_union_range_seamCollar c).symm ▸
    mem_univ z : z ∈ _) with (hl | hr) | hb
  · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hK.isOpen_compl.inter (isOpenEmbedding_inlInterior c).isOpen_range).mem_nhds
      ⟨hzK, hl⟩] with y hy
    exact height_eq_neg_one c hy.2 hy.1
  · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hK.isOpen_compl.inter (isOpenEmbedding_inrInterior c).isOpen_range).mem_nhds
      ⟨hzK, hr⟩] with y hy
    exact height_eq_one c hy.2 hy.1
  · exact absurd hb hz

/-- `0` is a regular value of the height function of the double. -/
theorem isRegularValue_height_zero : IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ) (height c) 0 := by
  refine isRegularValue_iff.2 fun z hz ↦ isRegularPoint_iff.2 ?_
  obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ :
      z ∈ Set.image (β := c.Double) (seamCollar c c (.refl _ _ _))
        (univ ×ˢ (Subtype.val ⁻¹' {0})) := by
    rw [← preimage_height_zero]; exact hz
  have ht : (t : ℝ) = 0 := ht
  have hd : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) ∞ (N := c.Double)
      (seamCollar c c (.refl _ _ _)) :=
    isLocalDiffeomorph_seamCollar c c _
  have hfst : height c ∘ (seamCollar c c (.refl _ _ _)) =ᶠ[𝓝 (x, t)]
      (Neg.neg ∘ (Subtype.val : signedDepth → ℝ)) ∘ Prod.snd := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      (continuous_subtypeVal.continuousAt.preimage_mem_nhds (Icc_mem_nhds
        (by rw [ht]; norm_num : -(1 / 4 : ℝ) < t) (by rw [ht]; norm_num : (t : ℝ) < 1 / 4)))]
      with p hp
    exact height_seamCollar_of_abs_le c p.1 (abs_le.2 hp)
  have h := (hd (x, t)).mfderiv_comp (I' := 𝓘(ℝ)) (by simp) (height c)
  rw [hfst.mfderiv_eq, mfderiv_comp_snd] at h
  intro r
  have hneg (v : ℝ) :
      mfderiv 𝓘(ℝ) 𝓘(ℝ) (Neg.neg ∘ (Subtype.val : signedDepth → ℝ)) t (-v) = v :=
    (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (-v)).trans
      ((DFunLike.congr_fun (ContinuousLinearMap.hasMFDerivAt (-.id ℝ ℝ)
        (x := (t : ℝ))).mfderiv (-v)).trans (neg_neg v))
  -- The left side of `h` at `(0, -r)` is `hneg`'s, through the composition with the second
  -- projection and the identification of the tangent spaces of `ℝ` at two equal points.
  exact ⟨_, (DFunLike.congr_fun h (0, -r)).symm.trans (hneg r)⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
/-- The homeomorphism of `W` with `{height ≤ 0}` maps the interior of `W` onto `{height < 0}`. -/
theorem image_interior_homeomorphSublevel :
    homeomorphSublevel c '' (𝓡∂ (n + 1)).interior W = Subtype.val ⁻¹' (height c ⁻¹' Iio 0) := by
  rw [preimage_height_Iio, range_inlInterior]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, (coe_homeomorphSublevel c w).symm⟩
  · rintro ⟨w, hw, hz⟩
    refine ⟨w, hw, Subtype.ext ?_⟩
    rw [coe_homeomorphSublevel, hz]

end TauCeti.SmoothCollar.Double

end
