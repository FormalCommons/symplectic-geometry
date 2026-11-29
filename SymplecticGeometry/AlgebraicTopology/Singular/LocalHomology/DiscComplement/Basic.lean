/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CoordinateDisc.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
import SymplecticGeometry.Analysis.Normed.Module.Ball.Collar
import SymplecticGeometry.Topology.Constructions.SumProd
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# The complement of disjoint coordinate discs

Let `φ i`, for `i` in a finite discrete type `ι`, be coordinate discs of a homologically oriented
surface `M` (`SymplecticGeometry.CoordinateDisc`) whose closed discs are pairwise disjoint.
Removing their open discs leaves the closed subset `X = discComplement φ` of `M`, a compact
surface with boundary when `M` is compact. Its interior is the open set
`discComplementInterior φ` of `M`, the complement of the closed discs, and its boundary is the
union of the boundary circles, parametrized by `discComplementBoundary φ hφ : ι × S¹ → X`.

This file puts `X` in the setting of Tau Ceti's relative fundamental class
(`TauCeti.HomologicalOrientation.fundamentalClassRel`): the inclusion of the interior into `X` is
an open embedding, its range is the complement of the boundary, and the boundary is collared
(`TauCeti.IsCollared`).

The collar of the boundary circle of `φ i` is the thin annulus `1 ≤ |z| < 1 + δᵢ` of the chart,
through `((i, z), t) ↦ φ i ((1 + δᵢ t) z)`. The widths `δᵢ ∈ (0, 1)` are chosen so that the
images `φ i (B(0, 1 + δᵢ))` are pairwise disjoint. They exist because the closed discs are
finitely many pairwise disjoint compact sets, so they have pairwise disjoint open neighbourhoods,
and each of these contains the image of a ball slightly larger than the unit ball. The map
`(z, t) ↦ (1 + δᵢ t) z` is a homeomorphism of `S¹ × [0, 1)` onto the annulus
(`homeomorphUnitSphereProdIco`); the analogous collar of the unit sphere in the closed unit
ball is `Metric.isCollared_inclusion_sphere_closedBall`. The collars of the
different discs are glued with `isOpenMap_prod_of_discrete_left`.

## Main definitions

* `SymplecticGeometry.discComplement φ`: the complement of the open discs.
* `SymplecticGeometry.discComplementInterior φ`: the complement of the closed discs, an open set.
* `SymplecticGeometry.discComplementBoundary φ hφ`: the boundary circles, as a map
  `ι × Circle → discComplement φ`.
* `SymplecticGeometry.discComplementBoundaryHomeomorph φ hφ`: the same map, as a homeomorphism
  of `ι × Circle` onto the boundary.

## Main results

* `SymplecticGeometry.isClosed_discComplement`, and `CompactSpace (discComplement φ)` when `M` is
  compact.
* `SymplecticGeometry.isOpenEmbedding_inclusion_discComplementInterior`: the inclusion of the
  interior is an open embedding.
* `SymplecticGeometry.range_inclusion_discComplementInterior`: its range is the complement of the
  boundary.
* `SymplecticGeometry.isCollared_discComplementBoundary`: the boundary is collared.
* `SymplecticGeometry.exists_pairwise_disjoint_image_ball`: the widths of the collars, with
  `SymplecticGeometry.disjoint_image_ball_disc` and
  `SymplecticGeometry.image_ball_inter_discComplement`, which say where the enlarged discs lie.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7,
  where the first Chern number of a bundle over a surface is computed from trivializations over
  discs and over their complement.
-/

public section

noncomputable section

open Set Topology Metric TauCeti Function

namespace SymplecticGeometry

variable {M : Type} [TopologicalSpace M] [T2Space M] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {o : HomologicalOrientation M E 2}
  {ι : Type*} (φ : ι → CoordinateDisc o)

/-! ### The complement of the open discs -/

/-- The complement of the open discs of a family of coordinate discs. -/
def discComplement : Set M :=
  (⋃ i, (φ i).openDisc)ᶜ

theorem discComplement_def : discComplement φ = (⋃ i, (φ i).openDisc)ᶜ :=
  (rfl)

@[simp]
theorem mem_discComplement_iff {x : M} : x ∈ discComplement φ ↔ ∀ i, x ∉ (φ i).openDisc := by
  simp [discComplement_def]

/-- A point `φ i w` of the complement of the open discs lies outside the open unit disc of the
chart: `1 ≤ ‖w‖`. -/
theorem one_le_norm_of_mem_discComplement {i : ι} {w : CoordinateDisc.ball}
    (hw : φ i w ∈ discComplement φ) : 1 ≤ ‖(w : ℂ)‖ :=
  not_lt.1 fun h ↦ (mem_discComplement_iff φ).1 hw i ((φ i).apply_mem_openDisc_iff.2 h)

theorem isClosed_discComplement : IsClosed (discComplement φ) :=
  (isOpen_iUnion fun i ↦ (φ i).isOpen_openDisc).isClosed_compl

instance [CompactSpace M] : CompactSpace (discComplement φ) :=
  isCompact_iff_compactSpace.1 (isClosed_discComplement φ).isCompact

/-- If the closed discs are pairwise disjoint, a point of the `i`-th open disc lies in the
`j`-th closed disc only for `j = i`. -/
theorem eq_of_mem_openDisc_of_mem_disc (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc))
    {i j : ι} {x : M} (hi : x ∈ (φ i).openDisc) (hj : x ∈ (φ j).disc) : i = j := by
  by_contra h
  exact (hφ h).notMem_of_mem_left ((φ i).openDisc_subset_disc hi) hj

/-- If the closed discs are pairwise disjoint and `ρ ≤ r`, the image under `φ i` of the
half-open annulus `r < ‖z‖ ≤ 1` misses the images `φ j '' {‖z‖ ≤ ρ}` of the closed discs of
radius `ρ`. -/
theorem image_annulus_subset_compl_iUnion_image (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc))
    (i : ι) {ρ r : ℝ} (hρr : ρ ≤ r) :
    φ i '' {z | r < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 1} ⊆ (⋃ j, φ j '' {z | ‖(z : ℂ)‖ ≤ ρ})ᶜ := by
  rintro _ ⟨z, hz, rfl⟩ hzC
  obtain ⟨j, w, hw : ‖(w : ℂ)‖ ≤ ρ, hwz⟩ := mem_iUnion.1 hzC
  obtain rfl := eq_of_mem_openDisc_of_mem_disc φ hφ
    ((φ j).apply_mem_openDisc_iff.2 (by linarith [hz.1, hz.2]))
    (hwz ▸ (φ i).apply_mem_disc_iff.2 hz.2)
  rw [(φ _).injective hwz] at hw
  linarith [hz.1]

/-- For `ρ < 1`, the closed discs `φ j '' {‖z‖ ≤ ρ}` of radius `ρ` lie in the union of the
open discs. -/
theorem iUnion_image_norm_le_subset_iUnion_openDisc {ρ : ℝ} (hρ : ρ < 1) :
    ⋃ j, φ j '' {z | ‖(z : ℂ)‖ ≤ ρ} ⊆ ⋃ i, (φ i).openDisc :=
  iUnion_mono fun i ↦ image_subset_iff.2 fun _ hz ↦
    (φ i).apply_mem_openDisc_iff.2 (hz.trans_lt hρ)

/-- If the closed discs are pairwise disjoint, so are the open discs. -/
theorem pairwise_disjoint_openDisc (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc)) :
    Pairwise (Disjoint on fun i ↦ (φ i).openDisc) :=
  hφ.mono fun _ _ h ↦ h.mono (φ _).openDisc_subset_disc (φ _).openDisc_subset_disc

/-- If the closed discs are pairwise disjoint, distinct discs have distinct centres. -/
theorem injective_apply_zero_of_pairwise_disjoint
    (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc)) : Injective fun i ↦ φ i 0 :=
  fun i j (hij : φ i 0 = φ j 0) ↦ eq_of_mem_openDisc_of_mem_disc φ hφ
    (φ i).apply_zero_mem_openDisc (hij ▸ (φ j).openDisc_subset_disc (φ j).apply_zero_mem_openDisc)

/-- If the closed discs are pairwise disjoint, the boundary circle of each disc lies in the
complement of the open discs. -/
theorem boundaryCircle_mem_discComplement (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc))
    (i : ι) (ζ : Circle) : (φ i).boundaryCircle ζ ∈ discComplement φ :=
  (mem_discComplement_iff φ).2 fun _ hj ↦ (φ i).boundaryCircle_notMem_openDisc ζ
    (eq_of_mem_openDisc_of_mem_disc φ hφ hj ((φ i).boundaryCircle_mem_disc ζ) ▸ hj)

section Boundary

variable [TopologicalSpace ι] [DiscreteTopology ι]

/-- The boundary circles of coordinate discs with pairwise disjoint closed discs, as a map from
`ι × S¹` to the complement of the open discs. -/
def discComplementBoundary (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc)) :
    C(ι × Circle, discComplement φ) where
  toFun p := ⟨(φ p.1).boundaryCircle p.2, boundaryCircle_mem_discComplement φ hφ p.1 p.2⟩
  continuous_toFun := (continuous_prod_of_discrete_left.2 fun i ↦
    (φ i).boundaryCircle.continuous).subtype_mk _

@[simp]
theorem coe_discComplementBoundary_apply (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc))
    (p : ι × Circle) : (discComplementBoundary φ hφ p : M) = (φ p.1).boundaryCircle p.2 :=
  (rfl)

end Boundary

/-! ### The complement of the closed discs -/

variable [Finite ι]

/-- The complement of the closed discs of finitely many coordinate discs, an open set: the
interior of `discComplement φ`. -/
def discComplementInterior : TopologicalSpace.Opens M :=
  ⟨(⋃ i, (φ i).disc)ᶜ,
    (isClosed_iUnion_of_finite fun i ↦ (φ i).isCompact_disc.isClosed).isOpen_compl⟩

@[simp]
theorem coe_discComplementInterior :
    (discComplementInterior φ : Set M) = (⋃ i, (φ i).disc)ᶜ :=
  (rfl)

@[simp]
theorem mem_discComplementInterior_iff {x : M} :
    x ∈ discComplementInterior φ ↔ ∀ i, x ∉ (φ i).disc := by
  simp [← SetLike.mem_coe]

theorem discComplementInterior_subset : (discComplementInterior φ : Set M) ⊆ discComplement φ :=
  compl_subset_compl.2 (iUnion_mono fun i ↦ (φ i).openDisc_subset_disc)

/-- The inclusion of the complement of the closed discs into the complement of the open discs is
an open embedding. -/
theorem isOpenEmbedding_inclusion_discComplementInterior :
    IsOpenEmbedding (inclusion (discComplementInterior_subset φ)) :=
  .inclusion (discComplementInterior_subset φ)
    ((discComplementInterior φ).isOpen.preimage continuous_subtypeVal)

variable [TopologicalSpace ι] [DiscreteTopology ι]

/-- The complement of the closed discs is the complement of the boundary circles in the
complement of the open discs. -/
theorem range_inclusion_discComplementInterior (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc)) :
    range (inclusion (discComplementInterior_subset φ)) =
      (range (discComplementBoundary φ hφ))ᶜ := by
  ext x
  simp only [mem_compl_iff, mem_range, Prod.exists, not_exists]
  constructor
  · rintro ⟨y, rfl⟩ i z h
    refine (mem_discComplementInterior_iff φ).1 y.property i ?_
    rw [← coe_inclusion (discComplementInterior_subset φ), ← h, coe_discComplementBoundary_apply]
    exact (φ i).boundaryCircle_mem_disc z
  · intro h
    refine ⟨⟨x, (mem_discComplementInterior_iff φ).2 fun i hi ↦ ?_⟩, rfl⟩
    obtain ⟨z, hz⟩ : (x : M) ∈ range (φ i).boundaryCircle :=
      (φ i).disc_diff_openDisc ▸ ⟨hi, (mem_discComplement_iff φ).1 x.property i⟩
    exact h i z (Subtype.ext hz)

/-! ### The collar of the boundary circles -/

/-- The point `(1 + δ t) z` of the ball of radius `2`, for `z` on the unit circle, `t ∈ [0, 1)`
and `δ ∈ (0, 1)`: the homeomorphism `homeomorphUnitSphereProdIco`, read in the ball. -/
private def annulusPoint {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (q : Circle × Ico (0 : ℝ) 1) :
    CoordinateDisc.ball :=
  let w := homeomorphUnitSphereProdIco (by linarith [hδ.1]) hδ.1.ne'
    (Circle.homeomorphSphere q.1, q.2)
  ⟨w, CoordinateDisc.mem_ball_iff.2
    (by linarith [((sub_div_mem_Ico_iff_of_pos hδ.1).1 w.property).2, hδ.2])⟩

private lemma coe_annulusPoint {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (q : Circle × Ico (0 : ℝ) 1) :
    (annulusPoint hδ q : ℂ) = (1 + δ * q.2) • (q.1 : ℂ) := by
  simp [annulusPoint, Circle.coe_homeomorphSphere_apply]

private lemma isEmbedding_annulusPoint {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    IsEmbedding (annulusPoint hδ) := by
  refine IsEmbedding.subtypeVal.of_comp_iff.1 ?_
  convert IsEmbedding.subtypeVal.comp
    ((homeomorphUnitSphereProdIco (by linarith [hδ.1]) hδ.1.ne').isEmbedding.comp
      (Circle.homeomorphSphere.isEmbedding.prodMap IsEmbedding.id)) using 1
  ext q
  simp [coe_annulusPoint, Circle.coe_homeomorphSphere_apply]

private lemma range_annulusPoint {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    range (annulusPoint hδ) = {z : CoordinateDisc.ball | 1 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1 + δ} := by
  ext w
  constructor
  · rintro ⟨q, rfl⟩
    exact (sub_div_mem_Ico_iff_of_pos hδ.1).1 (homeomorphUnitSphereProdIco (c := δ)
      (by linarith [hδ.1]) hδ.1.ne' (Circle.homeomorphSphere q.1, q.2)).property
  · intro hw
    obtain ⟨p, hp⟩ := (homeomorphUnitSphereProdIco (by linarith [hδ.1]) hδ.1.ne').surjective
      ⟨(w : ℂ), (sub_div_mem_Ico_iff_of_pos hδ.1).2 hw⟩
    exact ⟨(Circle.homeomorphSphere.symm p.1, p.2), Subtype.ext (by
      simpa [annulusPoint] using congrArg Subtype.val hp)⟩

omit [TopologicalSpace ι] [DiscreteTopology ι] in
/-- Finitely many coordinate discs with pairwise disjoint closed discs have widths `δ i ∈ (0, 1)`
such that the images under the coordinate discs of the balls of radius `1 + δ i` are pairwise
disjoint. -/
theorem exists_pairwise_disjoint_image_ball (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc)) :
    ∃ δ : ι → ℝ, (∀ i, δ i ∈ Ioo (0 : ℝ) 1) ∧
      Pairwise (Disjoint on fun i ↦ φ i '' {z | ‖(z : ℂ)‖ < 1 + δ i}) := by
  obtain ⟨U, hU, hUd⟩ := Pairwise.exists_mem_filter_basis_of_disjoint
    (hφ.mono fun i j h ↦ separatedNhds_iff_disjoint.1 <|
      SeparatedNhds.of_isCompact_isCompact (φ i).isCompact_disc (φ j).isCompact_disc h)
    fun i ↦ hasBasis_nhdsSet (φ i).disc
  have key : ∀ i, ∃ ε, 0 < ε ∧ ∀ z : CoordinateDisc.ball, ‖(z : ℂ)‖ < 1 + ε → φ i z ∈ U i := by
    intro i
    have ho : IsOpen (Subtype.val '' (φ i ⁻¹' U i) : Set ℂ) :=
      CoordinateDisc.ball.isOpen.isOpenMap_subtypeVal _ ((hU i).1.preimage (φ i).continuous)
    obtain ⟨r, hr, hrU⟩ := ho.exists_gt_closedBall_subset
      fun (z : ℂ) hz ↦ ⟨⟨z, CoordinateDisc.mem_ball_of_norm_le_one (mem_closedBall_zero_iff.1 hz)⟩,
        (hU i).2 ((φ i).apply_mem_disc_iff.2 (mem_closedBall_zero_iff.1 hz)), rfl⟩
    refine ⟨r - 1, by linarith, fun z hz ↦ ?_⟩
    obtain ⟨w, hw, hwz⟩ := hrU (mem_closedBall_zero_iff.2 (by linarith))
    rwa [Subtype.ext hwz] at hw
  choose ε hε hεU using key
  refine ⟨fun i ↦ min (ε i) (1 / 2), fun i ↦ ⟨lt_min (hε i) one_half_pos,
    (min_le_right _ _).trans_lt one_half_lt_one⟩, fun i j hij ↦ (hUd hij).mono ?_ ?_⟩ <;>
  · rintro _ ⟨z, hz, rfl⟩
    exact hεU _ z (hz.trans_le (by simp))

omit [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι] in
/-- If the images of the balls of radius `1 + δ i`, `δ i > 0`, are pairwise disjoint, the image
for `i` misses the closed disc of every other `φ j`. -/
theorem disjoint_image_ball_disc {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (hd : Pairwise (Disjoint on fun i ↦ φ i '' {z | ‖(z : ℂ)‖ < 1 + δ i})) {i j : ι}
    (hij : i ≠ j) : Disjoint (φ i '' {z | ‖(z : ℂ)‖ < 1 + δ i}) (φ j).disc :=
  (hd hij).mono_right ((φ j).disc_def ▸ image_mono fun _ hz ↦
    lt_of_le_of_lt hz (lt_add_of_pos_right 1 (hδ j)))

omit [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι] in
/-- If the images of the balls of radius `1 + δ i`, `δ i > 0`, are pairwise disjoint, the part
of the image for `i` in the complement of the open discs is the image of the annulus
`1 ≤ ‖z‖ < 1 + δ i`. -/
theorem image_ball_inter_discComplement {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (hd : Pairwise (Disjoint on fun i ↦ φ i '' {z | ‖(z : ℂ)‖ < 1 + δ i})) (i : ι) :
    φ i '' {z | ‖(z : ℂ)‖ < 1 + δ i} ∩ discComplement φ =
      φ i '' {z | 1 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1 + δ i} := by
  ext x
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hx⟩
    exact ⟨w, ⟨one_le_norm_of_mem_discComplement φ hx, hw⟩, rfl⟩
  · rintro ⟨w, ⟨h1, hw⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hw, (mem_discComplement_iff φ).2 fun j hj ↦ ?_⟩
    obtain rfl | hij := eq_or_ne j i
    · exact ((φ j).apply_mem_openDisc_iff.1 hj).not_ge h1
    · exact (disjoint_image_ball_disc φ hδ hd hij.symm).notMem_of_mem_left
        (mem_image_of_mem _ hw) ((φ j).openDisc_subset_disc hj)

/-- **The boundary circles of disjoint coordinate discs are collared** in the complement of the
open discs. The collar of the circle of `φ i` is a thin annulus `1 ≤ |z| < 1 + δᵢ` of the chart. -/
theorem isCollared_discComplementBoundary (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc)) :
    IsCollared (discComplementBoundary φ hφ) := by
  obtain ⟨δ, hδ, hd⟩ := exists_pairwise_disjoint_image_ball φ hφ
  have hsub (i : ι) (q : Circle × Ico (0 : ℝ) 1) :
      φ i (annulusPoint (hδ i) q) ∈ φ i '' {z | ‖(z : ℂ)‖ < 1 + δ i} :=
    mem_image_of_mem _ (range_annulusPoint (hδ i) ▸ mem_range_self q).2
  have hX (i : ι) (q : Circle × Ico (0 : ℝ) 1) :
      φ i (annulusPoint (hδ i) q) ∈ discComplement φ :=
    (image_ball_inter_discComplement φ (fun j ↦ (hδ j).1) hd i ▸
      mem_image_of_mem _ (range_annulusPoint (hδ i) ▸ mem_range_self q)).2
  let c : ι × (Circle × Ico (0 : ℝ) 1) → discComplement φ := fun p ↦
    ⟨φ p.1 (annulusPoint (hδ p.1) p.2), hX p.1 p.2⟩
  have hci (i : ι) : IsOpenEmbedding fun q ↦ c (i, q) := by
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1
      ((φ i).isOpenEmbedding.isEmbedding.comp (isEmbedding_annulusPoint (hδ i))), ?_⟩
    convert ((φ i).isOpen_image_ball (1 + δ i)).preimage continuous_subtypeVal using 1
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact hsub i q
    · rintro ⟨w, hw, hwx⟩
      have h1 : 1 ≤ ‖(w : ℂ)‖ := one_le_norm_of_mem_discComplement φ (hwx ▸ x.property)
      obtain ⟨q, hq⟩ : w ∈ range (annulusPoint (hδ i)) := range_annulusPoint (hδ i) ▸ ⟨h1, hw⟩
      exact ⟨q, Subtype.ext (by simp [c, hq, hwx])⟩
  have hc : IsOpenEmbedding c := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i ↦ (hci i).continuous) ?_
      (isOpenMap_prod_of_discrete_left.2 fun i ↦ (hci i).isOpenMap)
    rintro ⟨i, q⟩ ⟨j, q'⟩ h
    obtain rfl | hij := eq_or_ne i j
    · exact congrArg _ ((hci i).injective h)
    · exact absurd (congrArg Subtype.val h) ((hd hij).ne_of_mem (hsub i q) (hsub j q'))
  refine isCollared_iff.2 ⟨c ∘ Homeomorph.prodAssoc _ _ _,
    ⟨hc.comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding, fun p ↦ Subtype.ext ?_⟩⟩
  simp only [c, comp_apply, Homeomorph.prodAssoc_apply, coe_discComplementBoundary_apply,
    CoordinateDisc.boundaryCircle_apply]
  congr 1
  ext
  simp [coe_annulusPoint]

/-! ### The boundary as `ι × S¹` -/

/-- The boundary circles of disjoint coordinate discs, as a homeomorphism of `ι × S¹` onto the
boundary of the complement of the open discs: the complement there of the image of
`discComplementInterior φ`. -/
def discComplementBoundaryHomeomorph (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc)) :
    ι × Circle ≃ₜ ↥(range (inclusion (discComplementInterior_subset φ)))ᶜ :=
  (isCollared_discComplementBoundary φ hφ).isEmbedding.toHomeomorph.trans
    (.setCongr (by rw [range_inclusion_discComplementInterior φ hφ, compl_compl]))

/- The codomain is written here with `↥(discComplementInterior φ)` in place of
`↥↑(discComplementInterior φ)`: `simp` puts it in that form by `SetLike.coe_sort_coe` before it
tries this lemma, which would not match the definition's form. The explicit `DFunLike.coe` and
`range` arguments are needed because a type ascription leaves the term unchanged. -/
@[simp]
theorem coe_discComplementBoundaryHomeomorph_apply
    (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc)) (p : ι × Circle) :
    (@DFunLike.coe (ι × Circle ≃ₜ ↥(@range _ (discComplementInterior φ)
        (inclusion (discComplementInterior_subset φ)))ᶜ) _ _ _
        (discComplementBoundaryHomeomorph φ hφ) p : discComplement φ) =
      discComplementBoundary φ hφ p :=
  (rfl)

theorem coe_coe_discComplementBoundaryHomeomorph_apply
    (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc)) (p : ι × Circle) :
    ((discComplementBoundaryHomeomorph φ hφ p : discComplement φ) : M) =
      (φ p.1).boundaryCircle p.2 := by
  simp

/-- The inverse of `discComplementBoundaryHomeomorph φ hφ` sends the point
`(φ i).boundaryCircle z` of the boundary to `(i, z)`. -/
theorem discComplementBoundaryHomeomorph_symm_apply_eq
    (hφ : Pairwise (Disjoint on fun i ↦ (φ i).disc))
    {x : ↥(range (inclusion (discComplementInterior_subset φ)))ᶜ} {i : ι} {z : Circle}
    (hx : ((x : discComplement φ) : M) = (φ i).boundaryCircle z) :
    (discComplementBoundaryHomeomorph φ hφ).symm x = (i, z) := by
  rw [Homeomorph.symm_apply_eq]
  ext
  rw [hx, coe_coe_discComplementBoundaryHomeomorph_apply]

end SymplecticGeometry
