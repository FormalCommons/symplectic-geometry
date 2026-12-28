/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace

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

Both kinds of charts land in the model space `SymplecticGeometry.HalfSpaceOrSelf n` of
`SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace`, with the model with corners
`SymplecticGeometry.modelWithCornersHalfSpaceOrSelf n`: the half-space `{x | 0 ≤ x₀}` of
`ULift.{w} (EuclideanSpace ℝ (Fin n))` for `n ≥ 1`, and the whole one-point space for `n = 0`.
The `ULift` puts the model vector space in the universe of `X_I`, as `orientationSheaf` asks.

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
* `TauCeti.ImplicitAtlasWithBoundary.regLocusDim I`, the dimension `d + m_I` as a natural number,
  monotone in `I` (`TauCeti.ImplicitAtlasWithBoundary.regLocusDim_mono`). It depends only on the
  obstruction spaces and on `d`, not on the atlas
  (`TauCeti.ImplicitAtlasWithBoundary.regLocusDim_eq_regLocusDim`).
* `TauCeti.ImplicitAtlasWithBoundary.exists_openPartialHomeomorph_halfSpaceOrSelf`: for `I ⊆ J`,
  the local product charts of the axiom `exists_openPartialHomeomorph`, with their first factor
  read in the model space `HalfSpaceOrSelf (regLocusDim I)`, in which `∂X_J` is the set of points
  whose first factor the model does not send into the interior of its range. A first factor in
  `ℝⁿ` is followed by an open embedding of `ℝⁿ` into the interior of the range of the model
  (`SymplecticGeometry.exists_isOpenEmbedding_halfSpaceOrSelf`); a first factor in a half-space
  is followed by `SymplecticGeometry.euclideanHalfSpaceHomeomorphHalfSpaceOrSelf` onto the model
  space.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusChartedSpace I`: the charted space on `X_I^reg`,
  modelled on `HalfSpaceOrSelf (regLocusDim I)`, a definition to be used as a local instance, as
  Tau Ceti's `TauCeti.ImplicitAtlas.ThickeningData.regLocusChartedSpace` is. Its charts are the
  product charts above at `J = I`, whose second factor is a point. An empty `X_I^reg` gets the
  empty atlas.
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

/-- The dimension of the regular locus grows with the set of indices: for `I ⊆ J`,
`regLocusDim I ≤ regLocusDim J`. -/
theorem regLocusDim_mono {I J : Finset A} (h : I ⊆ J) : 𝒜.regLocusDim I ≤ 𝒜.regLocusDim J := by
  rw [regLocusDim_def, regLocusDim_def]
  exact Int.toNat_le_toNat ((add_le_add_iff_left d).2
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Int.natCast_nonneg _))

/-- The dimension `regLocusDim I` of the regular locus at `I` depends only on the obstruction
spaces `E_α` and on the virtual dimension `d`, so two atlases with the same `E` and `d` have the
same one. -/
theorem regLocusDim_eq_regLocusDim
    {Γ' : A → Type*} [∀ α, Group (Γ' α)] [∀ α, Finite (Γ' α)]
    {ρ' : ∀ α, Representation ℝ (Γ' α) (E α)}
    {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
    {act' : ∀ I : Finset A, ((α : I) → Γ' α) →* (T' I ≃ₜ T' I)}
    {X' : Type*} [TopologicalSpace X'] {bd' : Set X'}
    (𝒜' : ImplicitAtlasWithBoundary Γ' E ρ' T' act' X' bd' d) (I : Finset A) :
    𝒜'.regLocusDim I = 𝒜.regLocusDim I :=
  (rfl)

/-- For `I ⊆ J`, if `halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, so is
`halfSpaceFunctionalOrZero (regLocusDim J)` (`regLocusDim_mono`). -/
theorem halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim J) ≠ 0 := by
  rw [halfSpaceFunctionalOrZero_ne_zero_iff] at hf ⊢
  have := 𝒜.regLocusDim_mono h
  omega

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

/-- **Product charts on the model of `X_I^reg`.** For `I ⊆ J` and a point `x` of `Z_IJ` whose
footprint `ψ_IJ(x)` lies in `X_I^reg`, the atlas has a local product chart of `X_J` at `x` with
values in `HalfSpaceOrSelf (regLocusDim I) × E_(J ∖ I)`: its second factor is `s_(J ∖ I)`, and a
point of its source lies on the boundary `∂X_J` exactly when the model does not send its first
factor into the interior of its range. -/
theorem exists_openPartialHomeomorph_halfSpaceOrSelf {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap h x ∈ 𝒜.regLocus I) :
    ∃ e : OpenPartialHomeomorph (T J)
        (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I) × ((α : ↥(J \ I)) → E α)),
      x.val ∈ e.source ∧
        (∀ y ∈ e.source, y ∈ 𝒜.boundary J ↔ modelWithCornersHalfSpaceOrSelf _ (e y).1 ∉
          interior (range (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ∧
        ∀ y ∈ e.source, (e y).2 = kuranishiSdiff 𝒜.kuranishi I J y := by
  rcases 𝒜.exists_openPartialHomeomorph h x hx with
    ⟨n, hn, e, hxe, hdisj, hsnd⟩ | ⟨n, hn, e, hxe, hbd, hsnd⟩
  · obtain ⟨j, hj, hjpos⟩ := exists_isOpenEmbedding_halfSpaceOrSelf.{w} n
    have hN : 𝒜.regLocusDim I = n := by rw [regLocusDim_def]; omega
    rw [hN]
    let c := e.trans ((hj.toOpenPartialHomeomorph j).prod (OpenPartialHomeomorph.refl _))
    have hsrc : c.source = e.source := by simp [c]
    have happ (y : T J) : c y = (j (e y).1, (e y).2) := by simp [c]
    refine ⟨c, hsrc ▸ hxe, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hsrc] at hy
      rw [happ, modelWithCornersHalfSpaceOrSelf_mem_interior_range_iff]
      exact iff_of_false (disjoint_left.1 hdisj hy) (not_not.2 (hjpos _))
    · rw [hsrc] at hy
      rw [happ, hsnd y hy]
  · have hN : 𝒜.regLocusDim I = n + 1 := by rw [regLocusDim_def]; omega
    rw [hN]
    let c := e.transHomeomorph
      ((euclideanHalfSpaceHomeomorphHalfSpaceOrSelf.{w} n).prodCongr (Homeomorph.refl _))
    have hsrc : c.source = e.source := e.transHomeomorph_source _
    have happ (y : T J) :
        c y = (euclideanHalfSpaceHomeomorphHalfSpaceOrSelf.{w} n (e y).1, (e y).2) := by
      simp [c, Prod.map]
    refine ⟨c, hsrc ▸ hxe, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hsrc] at hy
      rw [happ, euclideanHalfSpaceHomeomorphHalfSpaceOrSelf_mem_interior_range_iff, not_not,
        hbd y hy]
    · rw [hsrc] at hy
      rw [happ, hsnd y hy]

/-- Each point of `X_I^reg` lies in the source of a chart of `X_I^reg` on the model space of
dimension `regLocusDim I`, in which a point lies on the boundary `∂X_I` exactly when the model
does not send it into the interior of its range. It is the product chart
`exists_openPartialHomeomorph_halfSpaceOrSelf` at `J = I`, whose second factor `E_∅` is a
point. -/
private theorem exists_regLocusChart {I : Finset A} (x : 𝒜.regLocus I) :
    ∃ e : OpenPartialHomeomorph (𝒜.regLocus I) (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I)),
      x ∈ e.source ∧ ∀ y ∈ e.source, ((y : T I) ∈ 𝒜.boundary I ↔
        modelWithCornersHalfSpaceOrSelf _ (e y) ∉
          interior (range (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) := by
  let U : Opens (T I) := ⟨_, 𝒜.isOpen_regLocus I⟩
  have hU : Nonempty U := ⟨x⟩
  have hψ : 𝒜.footprintMap (subset_refl I) ⟨x, mem_kuranishiZeroSet_self _ (x : T I)⟩ ∈
      𝒜.regLocus I := by
    rw [𝒜.footprintMap_self]
    exact x.property
  have : IsEmpty ↥(I \ I) := ⟨fun α ↦ by simpa using α.property⟩
  obtain ⟨e, hxe, hbd, -⟩ := 𝒜.exists_openPartialHomeomorph_halfSpaceOrSelf (subset_refl I) _ hψ
  refine ⟨(e.transHomeomorph (Homeomorph.prodUnique _ _)).subtypeRestr hU, ?_, fun y hy ↦ ?_⟩
  · simpa [OpenPartialHomeomorph.subtypeRestr_source] using hxe
  · simp only [OpenPartialHomeomorph.subtypeRestr_source,
      OpenPartialHomeomorph.transHomeomorph_source, mem_preimage] at hy
    rw [hbd _ hy, OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply,
      OpenPartialHomeomorph.transHomeomorph_apply, Homeomorph.coe_prodUnique, Function.comp_apply]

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
    letI := 𝒜.regLocusChartedSpace I
    (x : T I) ∈ 𝒜.boundary I ↔
      modelWithCornersHalfSpaceOrSelf _ (chartAt (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I)) x x) ∉
        interior (range (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) :=
  (𝒜.exists_regLocusChart x).choose_spec.2 x (𝒜.exists_regLocusChart x).choose_spec.1

/-- **The manifold interior of the regular locus** `X_I^reg`, for the charts
`regLocusChartedSpace`, is the complement of the boundary `∂X_I`. -/
theorem interior_regLocus (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)).interior (𝒜.regLocus I) =
      {x : 𝒜.regLocus I | (x : T I) ∉ 𝒜.boundary I} := by
  let := 𝒜.regLocusChartedSpace I
  ext x
  rw [ModelWithCorners.interior, mem_ofPred_eq, mem_ofPred_eq, 𝒜.mem_boundary_iff_chartAt, not_not,
    ModelWithCorners.IsInteriorPoint, extChartAt_coe, Function.comp_apply]

/-- **The manifold boundary of the regular locus** `X_I^reg`, for the charts
`regLocusChartedSpace`, is its intersection with the boundary `∂X_I`. -/
theorem boundary_regLocus (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)).boundary (𝒜.regLocus I) =
      {x : 𝒜.regLocus I | (x : T I) ∈ 𝒜.boundary I} := by
  let := 𝒜.regLocusChartedSpace I
  rw [← ModelWithCorners.compl_interior, interior_regLocus]
  ext x
  simp

/-- The action of `Γ_I` on `X_I^reg` maps the manifold interior of `X_I^reg` to itself, as it maps
the boundary `∂X_I` to itself. -/
theorem act_mem_interior_regLocus_iff {I : Finset A} (g : (α : I) → Γ α) (x : 𝒜.regLocus I) :
    letI := 𝒜.regLocusChartedSpace I
    (⟨act I g x, 𝒜.act_mem_regLocus I g x x.property⟩ : 𝒜.regLocus I) ∈
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)).interior (𝒜.regLocus I) ↔
      x ∈ (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)).interior (𝒜.regLocus I) := by
  simp [interior_regLocus]

end TauCeti.ImplicitAtlasWithBoundary
