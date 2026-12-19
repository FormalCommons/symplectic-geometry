/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import SymplecticGeometry.Topology.Constructions.ULift

/-!
# Charts on the regular loci of an implicit atlas with boundary

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`, Pardon,
Definition 3.2.1) whose thickenings `X_I` live in a universe `Type w`. Its axiom of local product
charts, at `J = I`, says that the regular locus `X_I^reg` is a topological manifold of dimension
`n = d + m_I`, `m_I = ∑_(α ∈ I) dim E_α`, with boundary `X_I^reg ∩ ∂X_I`: near a regular point
off `∂X_I` there is a chart into `ℝⁿ` missing `∂X_I`, and near a regular point of `∂X_I` a chart
into the half-space `EuclideanHalfSpace n` in which `∂X_I` is the hyperplane `x₀ = 0`. This file
puts these charts together into a `ChartedSpace` on `X_I^reg` with a model with corners, so that
the orientation sheaf `SymplecticGeometry.orientationSheaf` of Pardon, Definition A.6.2, applies
to `X_I^reg`.

## The model

Both kinds of charts land in one model space,
`SymplecticGeometry.HalfSpaceOrSelf n`, the half-space `{x | 0 ≤ x₀}` of
`ULift.{w} (EuclideanSpace ℝ (Fin n))` cut out by `SymplecticGeometry.halfSpaceFunctionalOrZero n`.
For `n ≥ 1` this functional is the first coordinate `euclideanHalfSpaceFunctional n`, and the
model with corners `SymplecticGeometry.modelWithCornersHalfSpaceOrSelf n` is the library's
half-space model `ContinuousLinearMap.halfSpaceModelWithCorners`. In dimension `0` there is no
nonzero functional: the functional is `0`, the model space is the whole (one-point) space, and the
model is its identity. The `ULift` puts the model vector space in the universe of `X_I`, as
`orientationSheaf` asks. A point of the model space is sent into the interior of the range of the
model exactly when `n = 0` or its first coordinate is positive
(`SymplecticGeometry.modelWithCornersHalfSpaceOrSelf_mem_interior_range_iff`).

## The charts

* `TauCeti.ImplicitAtlasWithBoundary.exists_openPartialHomeomorph_of_mem_regLocus`: the two kinds
  of charts at a regular point, from the axiom `exists_openPartialHomeomorph` at `J = I`. As
  consequences, `d + m_I ≥ 0` wherever `X_I^reg` is nonempty
  (`TauCeti.ImplicitAtlasWithBoundary.nonneg_of_mem_regLocus`) and `X_I^reg` is empty where
  `d + m_I < 0` (`TauCeti.ImplicitAtlasWithBoundary.regLocus_eq_empty_of_neg`). These adapt Tau
  Ceti's `TauCeti.ImplicitAtlas.exists_openPartialHomeomorph_of_mem_regLocus`,
  `TauCeti.ImplicitAtlas.nonneg_of_mem_regLocus` and
  `TauCeti.ImplicitAtlas.regLocus_eq_empty_of_neg`
  for atlases without boundary.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusDim I`, the dimension `d + m_I` as a natural number.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusChartedSpace I`: the charted space on `X_I^reg`,
  modelled on `HalfSpaceOrSelf (regLocusDim I)`, a definition to be used as a local instance, as
  Tau Ceti's `TauCeti.ImplicitAtlas.ThickeningData.regLocusChartedSpace` is. A chart into `ℝⁿ`,
  `n ≥ 1`, is followed by an open embedding of `ℝⁿ` onto a ball in the open half-space
  (`OpenPartialHomeomorph.univBall`), so that it reads its points in the interior of the range of
  the model; a half-space chart is followed by the identification of `EuclideanHalfSpace n` with
  the model space. An empty `X_I^reg` gets the empty atlas.
* `TauCeti.ImplicitAtlasWithBoundary.interior_regLocus` and
  `TauCeti.ImplicitAtlasWithBoundary.boundary_regLocus`: the manifold interior of `X_I^reg`, in
  the sense of `ModelWithCorners.interior`, is the complement of `∂X_I`, and its manifold
  boundary is its intersection with `∂X_I`. So the action of `Γ_I`, which preserves `∂X_I`,
  preserves the interior (`TauCeti.ImplicitAtlasWithBoundary.act_mem_interior_regLocus_iff`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  and A.6.2.
-/

public section

open Set Topology TopologicalSpace

universe w

namespace SymplecticGeometry

/-! ### The model -/

/-- The first coordinate `x ↦ x 0` on `ULift (EuclideanSpace ℝ (Fin n))` for `n ≥ 1`, and the
zero functional for `n = 0`. -/
noncomputable def halfSpaceFunctionalOrZero :
    (n : ℕ) → StrongDual ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n)))
  | 0 => 0
  | m + 1 => euclideanHalfSpaceFunctional (m + 1)

@[simp]
theorem halfSpaceFunctionalOrZero_zero : halfSpaceFunctionalOrZero.{w} 0 = 0 :=
  (rfl)

@[simp]
theorem halfSpaceFunctionalOrZero_succ (m : ℕ) :
    halfSpaceFunctionalOrZero.{w} (m + 1) = euclideanHalfSpaceFunctional (m + 1) :=
  (rfl)

/-- In positive dimension the functional is nonzero. -/
theorem halfSpaceFunctionalOrZero_succ_ne_zero (m : ℕ) :
    halfSpaceFunctionalOrZero.{w} (m + 1) ≠ 0 := by
  rw [halfSpaceFunctionalOrZero_succ]
  exact euclideanHalfSpaceFunctional_ne_zero (m + 1)

/-- The model space of dimension `n`: the half-space `{x | 0 ≤ x 0}` of
`ULift (EuclideanSpace ℝ (Fin n))` for `n ≥ 1`, and all of it for `n = 0`. -/
abbrev HalfSpaceOrSelf (n : ℕ) : Type w :=
  {x : ULift.{w} (EuclideanSpace ℝ (Fin n)) | 0 ≤ halfSpaceFunctionalOrZero n x}

/-- In dimension `0` the model space is the whole space. -/
private noncomputable def halfSpaceOrSelfZeroHomeomorph :
    HalfSpaceOrSelf.{w} 0 ≃ₜ ULift.{w} (EuclideanSpace ℝ (Fin 0)) :=
  (Homeomorph.setCongr (by ext; simp)).trans (Homeomorph.Set.univ _)

/-- The model with corners of dimension `0`, the identity of the whole space. -/
private noncomputable def modelWithCornersHalfSpaceOrSelfZero :
    ModelWithCorners ℝ (ULift.{w} (EuclideanSpace ℝ (Fin 0))) (HalfSpaceOrSelf.{w} 0) :=
  ModelWithCorners.ofTargetUniv ℝ
    halfSpaceOrSelfZeroHomeomorph.toOpenPartialHomeomorph.toPartialEquiv (by simp) (by simp)
    halfSpaceOrSelfZeroHomeomorph.continuous halfSpaceOrSelfZeroHomeomorph.symm.continuous

/-- The model with corners of dimension `n` on `HalfSpaceOrSelf n`: the library's half-space model
`ContinuousLinearMap.halfSpaceModelWithCorners` of the first coordinate for `n ≥ 1`, and the
identity for `n = 0`. -/
noncomputable def modelWithCornersHalfSpaceOrSelf :
    (n : ℕ) → ModelWithCorners ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n))) (HalfSpaceOrSelf.{w} n)
  | 0 => modelWithCornersHalfSpaceOrSelfZero
  | m + 1 => (halfSpaceFunctionalOrZero (m + 1)).halfSpaceModelWithCorners
      (halfSpaceFunctionalOrZero_succ_ne_zero m)

/-- In dimension `m + 1`, the model is the half-space model of the first coordinate. -/
theorem modelWithCornersHalfSpaceOrSelf_succ (m : ℕ) :
    modelWithCornersHalfSpaceOrSelf.{w} (m + 1) =
      (halfSpaceFunctionalOrZero (m + 1)).halfSpaceModelWithCorners
        (halfSpaceFunctionalOrZero_succ_ne_zero m) :=
  (rfl)

/-- The model with corners `modelWithCornersHalfSpaceOrSelf n` is the inclusion of the
half-space. -/
@[simp]
theorem coe_modelWithCornersHalfSpaceOrSelf (n : ℕ) :
    ⇑(modelWithCornersHalfSpaceOrSelf.{w} n) = Subtype.val := by
  cases n with
  -- In dimension `0` the model is, by construction, the inclusion of the whole space.
  | zero => rfl
  | succ m => exact ContinuousLinearMap.coe_halfSpaceModelWithCorners _ _

/-- A point of the model space is sent into the interior of the range of the model exactly when
the dimension is `0` or its first coordinate is positive. -/
theorem modelWithCornersHalfSpaceOrSelf_mem_interior_range_iff {n : ℕ}
    (y : HalfSpaceOrSelf.{w} n) :
    modelWithCornersHalfSpaceOrSelf n y ∈ interior (range (modelWithCornersHalfSpaceOrSelf n)) ↔
      n = 0 ∨ 0 < halfSpaceFunctionalOrZero n y := by
  cases n with
  | zero => simp
  | succ m =>
    rw [modelWithCornersHalfSpaceOrSelf_succ,
      ContinuousLinearMap.interior_range_halfSpaceModelWithCorners]
    simp

/-- The model space contains an open copy of `ℝⁿ` in the interior of the range of the model: the
whole model space for `n = 0`, and a ball in the open half-space `{x | 0 < x 0}` for `n ≥ 1`. -/
private theorem exists_isOpenEmbedding_halfSpaceOrSelf (n : ℕ) :
    ∃ j : EuclideanSpace ℝ (Fin n) → HalfSpaceOrSelf.{w} n, IsOpenEmbedding j ∧
      ∀ v, n = 0 ∨ 0 < halfSpaceFunctionalOrZero n (j v) := by
  -- Corestrict an open embedding `u` into the ambient space whose range lies in the half-space.
  have key (u : EuclideanSpace ℝ (Fin n) → ULift.{w} (EuclideanSpace ℝ (Fin n)))
      (hu : IsOpenEmbedding u) (hpos : ∀ v, n = 0 ∨ 0 < halfSpaceFunctionalOrZero n (u v))
      (hnn : ∀ v, 0 ≤ halfSpaceFunctionalOrZero n (u v)) :
      ∃ j : EuclideanSpace ℝ (Fin n) → HalfSpaceOrSelf.{w} n, IsOpenEmbedding j ∧
        ∀ v, n = 0 ∨ 0 < halfSpaceFunctionalOrZero n (j v) := by
    let s : Set (ULift.{w} (EuclideanSpace ℝ (Fin n))) := {x | 0 ≤ halfSpaceFunctionalOrZero n x}
    refine ⟨codRestrict u s hnn, ⟨hu.isEmbedding.codRestrict _ _, ?_⟩, hpos⟩
    have : range (codRestrict u s hnn) = Subtype.val ⁻¹' range u := by
      ext y
      simp
    rw [this]
    exact hu.isOpen_range.preimage continuous_subtypeVal
  cases n with
  | zero =>
    exact key ULift.up Homeomorph.ulift.symm.isOpenEmbedding (fun _ ↦ Or.inl rfl) (by simp)
  | succ m =>
    let c : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 2
    have hpos (v : EuclideanSpace ℝ (Fin (m + 1))) :
        0 < halfSpaceFunctionalOrZero.{w} (m + 1)
          (ULift.up (OpenPartialHomeomorph.univBall c 1 v)) := by
      have hv : OpenPartialHomeomorph.univBall c 1 v ∈ Metric.ball c 1 := by
        rw [← OpenPartialHomeomorph.univBall_target c one_pos]
        exact (OpenPartialHomeomorph.univBall c 1).map_source
          (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ v)
      have h0 := (PiLp.norm_apply_le (OpenPartialHomeomorph.univBall c 1 v - c) 0).trans_lt
        (by rwa [← dist_eq_norm])
      simp only [halfSpaceFunctionalOrZero_succ, euclideanHalfSpaceFunctional_apply]
      simp only [PiLp.sub_apply, c, Real.norm_eq_abs] at h0
      simp at h0
      linarith [abs_lt.1 h0]
    exact key (fun v ↦ ULift.up (OpenPartialHomeomorph.univBall c 1 v))
      (Homeomorph.ulift.symm.isOpenEmbedding.comp
        ((OpenPartialHomeomorph.univBall c 1).isOpenEmbedding
          (OpenPartialHomeomorph.univBall_source c 1)))
      (fun v ↦ Or.inr (hpos v)) (fun v ↦ (hpos v).le)

end SymplecticGeometry

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The dimension of the regular locus `X_I^reg`: the expected dimension `d + m_I`,
`m_I = ∑_(α ∈ I) dim E_α`, as a natural number, and `0` where it is negative (then `X_I^reg` is
empty, `TauCeti.ImplicitAtlasWithBoundary.regLocus_eq_empty_of_neg`). -/
noncomputable def regLocusDim (_𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (I : Finset A) :
    ℕ :=
  (d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat

/-- The dimension of `X_I^reg` is `d + m_I`, as a natural number. -/
theorem regLocusDim_def (I : Finset A) :
    𝒜.regLocusDim I = (d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :=
  (rfl)

/-- At a regular point, the atlas's product model at `J = I` is a chart of dimension `d + m_I`,
either missing the boundary or a half-space chart in which the boundary is `x₀ = 0`. -/
theorem exists_openPartialHomeomorph_of_mem_regLocus {I : Finset A} {x : T I}
    (hx : x ∈ 𝒜.regLocus I) :
    (∃ n : ℕ, (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) ∧
        ∃ e : OpenPartialHomeomorph (T I) (EuclideanSpace ℝ (Fin n)),
          x ∈ e.source ∧ Disjoint e.source (𝒜.boundary I)) ∨
      (∃ n : ℕ, (n + 1 : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) ∧
        ∃ e : OpenPartialHomeomorph (T I) (EuclideanHalfSpace (n + 1)),
          x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ 𝒜.boundary I ↔ (e y).val 0 = 0) := by
  have hψ : 𝒜.footprintMap (subset_refl I) ⟨x, mem_kuranishiZeroSet_self _ x⟩ ∈ 𝒜.regLocus I := by
    rwa [𝒜.footprintMap_self]
  have : IsEmpty ↥(I \ I) := ⟨fun α ↦ by simpa using α.property⟩
  rcases 𝒜.exists_openPartialHomeomorph (subset_refl I) _ hψ with
    ⟨n, hn, e, hxe, hdisj, -⟩ | ⟨n, hn, e, hxe, hbd, -⟩
  · exact Or.inl ⟨n, hn, e.transHomeomorph (Homeomorph.prodUnique _ _), hxe, hdisj⟩
  · exact Or.inr ⟨n, hn, e.transHomeomorph (Homeomorph.prodUnique _ _), hxe, hbd⟩

/-- The expected dimension `d + m_I` is nonnegative wherever the regular locus `X_I^reg` is
nonempty. -/
theorem nonneg_of_mem_regLocus {I : Finset A} {x : T I} (hx : x ∈ 𝒜.regLocus I) :
    0 ≤ d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) := by
  rcases 𝒜.exists_openPartialHomeomorph_of_mem_regLocus hx with ⟨n, hn, -⟩ | ⟨n, hn, -⟩ <;> omega

/-- The regular locus `X_I^reg` is empty when the expected dimension `d + m_I` is negative. -/
theorem regLocus_eq_empty_of_neg {I : Finset A}
    (hI : d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) < 0) : 𝒜.regLocus I = ∅ :=
  eq_empty_of_forall_notMem fun _ hx ↦ (𝒜.nonneg_of_mem_regLocus hx).not_gt hI

/-- Each point of `X_I^reg` lies in the source of a chart of `X_I^reg` on the model space of
dimension `regLocusDim I`, in which a point lies on the boundary `∂X_I` exactly when the model
does not send it into the interior of its range. -/
private theorem exists_regLocusChart {I : Finset A} (x : 𝒜.regLocus I) :
    ∃ e : OpenPartialHomeomorph (𝒜.regLocus I) (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I)),
      x ∈ e.source ∧ ∀ y ∈ e.source, ((y : T I) ∈ 𝒜.boundary I ↔
        modelWithCornersHalfSpaceOrSelf _ (e y) ∉
          interior (range (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) := by
  let U : Opens (T I) := ⟨_, 𝒜.isOpen_regLocus I⟩
  have hU : Nonempty U := ⟨x⟩
  rcases 𝒜.exists_openPartialHomeomorph_of_mem_regLocus x.property with
    ⟨n, hn, e, hxe, hdisj⟩ | ⟨n, hn, e, hxe, hbd⟩
  · obtain ⟨j, hj, hjpos⟩ := exists_isOpenEmbedding_halfSpaceOrSelf.{w} n
    have hN : 𝒜.regLocusDim I = n := by rw [regLocusDim_def]; omega
    rw [hN]
    refine ⟨(e.subtypeRestr (s := U) hU).trans (hj.toOpenPartialHomeomorph j), ?_, fun y hy ↦ ?_⟩
    · simpa [OpenPartialHomeomorph.subtypeRestr_source] using hxe
    · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.subtypeRestr_source,
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
        mem_preimage] at hy
      rw [modelWithCornersHalfSpaceOrSelf_mem_interior_range_iff]
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
      exact iff_of_false (disjoint_left.1 hdisj hy) (not_not.2 (hjpos _))
  · have hN : 𝒜.regLocusDim I = n + 1 := by rw [regLocusDim_def]; omega
    rw [hN]
    let h : EuclideanHalfSpace (n + 1) ≃ₜ HalfSpaceOrSelf.{w} (n + 1) :=
      Homeomorph.ulift.symm.subtype fun z ↦ by simp [Homeomorph.coe_ulift_symm]
    refine ⟨(e.subtypeRestr (s := U) hU).trans h.toOpenPartialHomeomorph, ?_, fun y hy ↦ ?_⟩
    · simpa [OpenPartialHomeomorph.subtypeRestr_source] using hxe
    · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.subtypeRestr_source,
        Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
        mem_preimage] at hy
      rw [modelWithCornersHalfSpaceOrSelf_mem_interior_range_iff, hbd _ hy]
      have := (e y).property
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
        Homeomorph.toOpenPartialHomeomorph_apply, h,
        halfSpaceFunctionalOrZero_succ, euclideanHalfSpaceFunctional_apply,
        Nat.add_one_ne_zero, false_or, not_lt]
      rw [Homeomorph.subtype_apply_coe, Homeomorph.coe_ulift_symm,
        ULift.down_up, OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply]
      exact ⟨le_of_eq, fun h' ↦ le_antisymm h' this⟩

/-- **The charts of the regular locus** `X_I^reg` of an implicit atlas with boundary, modelled on
`HalfSpaceOrSelf (regLocusDim I)` with the model `modelWithCornersHalfSpaceOrSelf`. They come
from the atlas's local product model at `J = I`: at a point off the boundary `∂X_I` a chart reads
it in the interior of the range of the model, and at a point of `∂X_I` a half-space chart reads it
on the hyperplane `x₀ = 0`. So the manifold interior of `X_I^reg` is the complement of `∂X_I`
(`TauCeti.ImplicitAtlasWithBoundary.interior_regLocus`). -/
@[instance_reducible]
noncomputable def regLocusChartedSpace (I : Finset A) :
    ChartedSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I)) (𝒜.regLocus I) where
  atlas := range fun x ↦ (𝒜.exists_regLocusChart x).choose
  chartAt x := (𝒜.exists_regLocusChart x).choose
  mem_chart_source x := (𝒜.exists_regLocusChart x).choose_spec.1
  chart_mem_atlas x := mem_range_self x

/-- A point of `X_I^reg` lies on the boundary `∂X_I` exactly when the model does not send its
image under its chart into the interior of its range. -/
private theorem mem_boundary_iff_chartAt {I : Finset A} (x : 𝒜.regLocus I) :
    (x : T I) ∈ 𝒜.boundary I ↔
      modelWithCornersHalfSpaceOrSelf _ (@chartAt _ _ _ _ (𝒜.regLocusChartedSpace I) x x) ∉
        interior (range (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) :=
  (𝒜.exists_regLocusChart x).choose_spec.2 x (𝒜.exists_regLocusChart x).choose_spec.1

/-- **The manifold interior of the regular locus** `X_I^reg`, for the charts
`regLocusChartedSpace`, is the complement of the boundary `∂X_I`. -/
theorem interior_regLocus (I : Finset A) :
    @ModelWithCorners.interior _ _ _ _ _ _ _ (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
      (𝒜.regLocus I) _ (𝒜.regLocusChartedSpace I) =
        {x : 𝒜.regLocus I | (x : T I) ∉ 𝒜.boundary I} := by
  let := 𝒜.regLocusChartedSpace I
  ext x
  rw [ModelWithCorners.interior, mem_ofPred_eq, mem_ofPred_eq, 𝒜.mem_boundary_iff_chartAt, not_not,
    ModelWithCorners.IsInteriorPoint, extChartAt_coe, Function.comp_apply]

/-- **The manifold boundary of the regular locus** `X_I^reg`, for the charts
`regLocusChartedSpace`, is its intersection with the boundary `∂X_I`. -/
theorem boundary_regLocus (I : Finset A) :
    @ModelWithCorners.boundary _ _ _ _ _ _ _ (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
      (𝒜.regLocus I) _ (𝒜.regLocusChartedSpace I) =
        {x : 𝒜.regLocus I | (x : T I) ∈ 𝒜.boundary I} := by
  let := 𝒜.regLocusChartedSpace I
  rw [← ModelWithCorners.compl_interior, interior_regLocus]
  ext x
  simp

/-- The action of `Γ_I` on `X_I^reg` maps the manifold interior of `X_I^reg` to itself, as it maps
the boundary `∂X_I` to itself. -/
theorem act_mem_interior_regLocus_iff {I : Finset A} (g : (α : I) → Γ α) (x : 𝒜.regLocus I) :
    (⟨act I g x, 𝒜.act_mem_regLocus I g x x.property⟩ : 𝒜.regLocus I) ∈
        @ModelWithCorners.interior _ _ _ _ _ _ _
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocus I) _
          (𝒜.regLocusChartedSpace I) ↔
      x ∈ @ModelWithCorners.interior _ _ _ _ _ _ _
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocus I) _
          (𝒜.regLocusChartedSpace I) := by
  simp [interior_regLocus]

end TauCeti.ImplicitAtlasWithBoundary
