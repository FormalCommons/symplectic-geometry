/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.TransAffine
public import TauCeti.Geometry.Symplectic.Manifold.Darboux
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
import SymplecticGeometry.Geometry.Symplectic.Manifold.SymplecticMap
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Manifold.NeighborhoodGerm

/-!
# Operations on Darboux charts

A Darboux chart of a closed two-form `σ` on `M` is here a smooth partial diffeomorphism `chart`
from `M` to a symplectic vector space `(F, form₀)` that pulls the constant form `form₀` back to
`σ` on its source: `σ.IsSymplecticChartOn form₀ chart chart.source`. The predicate
`TauCeti.SmoothTwoForm.IsSymplecticChartOn` asks this at the points of any set, for any map into
`F`, and needs no finite dimension; Tau Ceti's `TauCeti.SmoothTwoForm.IsDarbouxChart` is a
predicate of this kind for the standard target `(ι → ℝ) × (ι → ℝ)` only. This file composes such
charts with linear symplectomorphisms and with affine maps whose linear part preserves `form₀`,
restricts and shrinks them, and compares two of them.
Darboux charts with a prescribed value and derivative at a point are Tau Ceti's
`TauCeti.SmoothTwoForm.exists_darbouxChart_mvfderiv_eq` and
`TauCeti.SmoothTwoForm.exists_darbouxChart_mvfderiv_eq_of_isInteriorPoint`.

Any two charts that pull the same constant form back to `σ` have transition maps whose
derivatives preserve that form.

## Main definitions

* `TauCeti.SmoothTwoForm.IsSymplecticChartOn σ form₀ φ s`: at every point `x` of `s`,
  `σ_x v w = form₀ (dφ_x v) (dφ_x w)` for all tangent vectors `v` and `w` at `x`.

## Main results

* `TauCeti.SmoothTwoForm.trans_toDiffeomorph_darbouxChart`: composing a Darboux chart with a
  linear symplectomorphism gives a Darboux chart for the target form, with the composed
  derivative at every point.
* `TauCeti.SmoothTwoForm.transAffine_darbouxChart`: so does following a Darboux chart by an affine
  map `z ↦ A (z - p)` whose linear part `A` preserves the constant form.
* `TauCeti.SmoothTwoForm.isSymplecticMapOn_constSmooth_iff`: a map into `F` is a symplectic map
  to the constant form `form₀` on a set exactly when the pointwise Darboux-chart identity holds
  at each point of the set.
* `TauCeti.SmoothTwoForm.isSymplecticMapOn_constSmooth_symm` and
  `TauCeti.SmoothTwoForm.mpullback_symm_apply_eq_constSmooth`: the inverse of a Darboux chart is
  a symplectic map from the constant form on its target, by Tau Ceti's
  `PartialDiffeomorph.isSymplecticMapOn_symm`, so it pulls `σ` back to that form.
* `TauCeti.SmoothTwoForm.restrOpen_darbouxChart`: the restriction of a Darboux chart to an open
  set is a Darboux chart for the same constant form.
* `TauCeti.SmoothTwoForm.exists_darbouxChart_source_subset`: a Darboux chart can be shrunk, keeping
  its values, so that its source lies in a given neighbourhood of a point of it.
* `TauCeti.SymplecticForm.apply_fderiv_transition_eq`: the derivatives of transition maps between
  two Darboux charts for the same constant form preserve that form.
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_source_subset_of_finrank_eq`, and
  its form `..._of_isInteriorPoint` at an interior point: Darboux charts into any symplectic
  vector space of the dimension of the model, centred at a point and with source in a given
  neighbourhood of it: a chart of Tau Ceti's
  `IsSymplectic.exists_darbouxChart_of_symplecticForm_of_finrank_eq_of_isInteriorPoint`, shrunk
  by `exists_darbouxChart_source_subset`.
* `IsSymplectic.exists_darbouxChart_mvfderiv_eq_and_exists_and_apply_fderiv_transition_eq`:
  the Darboux theorem on a boundaryless symplectic manifold, for charts into a symplectic vector
  space of the dimension of the model: charts with a prescribed derivative at a point (Tau Ceti's
  `exists_darbouxChart_mvfderiv_eq`), charts centred at every point, and symplectic derivatives of
  their transition maps (`apply_fderiv_transition_eq`).
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_mem_maximalAtlas_mpullback_symm_eq_constSmooth`: on a
  symplectic manifold modelled on `E`, every point has a chart of the maximal smooth atlas, with
  source in a given neighbourhood, whose inverse pulls the form back to a constant form on `E`.

`trans_toDiffeomorph_darbouxChart` and its proof adapt Tau Ceti's private
`TauCeti.SmoothTwoForm.trans_toDiffeomorph_darboux`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Theorem 3.2.2 and Corollary 3.2.3.
-/

public section

open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- A map `φ` from `M` to a space `F` with a linear symplectic form `form₀` pulls the constant form
`form₀` back to the two-form `σ` at the points of `s`: `σ_x v w = form₀ (dφ_x v) (dφ_x w)` for every
`x ∈ s` and all tangent vectors `v` and `w` at `x`. A Darboux chart for `(σ, form₀)` is a partial
diffeomorphism `chart` with `σ.IsSymplecticChartOn form₀ chart chart.source`. -/
structure IsSymplecticChartOn (σ : SmoothTwoForm I M) (form₀ : SymplecticForm F) (φ : M → F)
    (s : Set M) : Prop where
  /-- At every point of `s`, `σ` is the pull-back of `form₀` along the derivative of `φ`. -/
  eval₂_eq : ∀ x ∈ s, ∀ v w : TangentSpace I x,
    σ.eval₂ x v w = form₀ (mvfderiv I φ x v) (mvfderiv I φ x w)

section IsSymplecticChartOn

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {σ : SmoothTwoForm I M}
  {form₀ : SymplecticForm F} {φ : M → F} {s t : Set M}

/-- `IsSymplecticChartOn` unfolded. -/
theorem isSymplecticChartOn_iff : σ.IsSymplecticChartOn form₀ φ s ↔ ∀ x ∈ s,
    ∀ v w : TangentSpace I x, σ.eval₂ x v w = form₀ (mvfderiv I φ x v) (mvfderiv I φ x w) :=
  ⟨fun h ↦ h.eval₂_eq, fun h ↦ ⟨h⟩⟩

/-- The condition on a set implies it on every subset. -/
theorem IsSymplecticChartOn.mono (h : σ.IsSymplecticChartOn form₀ φ s) (hts : t ⊆ s) :
    σ.IsSymplecticChartOn form₀ φ t :=
  ⟨fun x hx ↦ h.eval₂_eq x (hts hx)⟩

end IsSymplecticChartOn

/-- Composing a chart `chart` into `F₁` that pulls `form₁` back to `σ` with a linear
symplectomorphism `L : (F₁, form₁) ≃ (F₂, form₂)` gives a chart into `F₂` with the same source,
with values `L ∘ chart` and derivative `L ∘ d chart` at every point, which pulls `form₂` back to `σ`
on the source. -/
theorem trans_toDiffeomorph_darbouxChart {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {σ : SmoothTwoForm I M} {form₁ : SymplecticForm F₁} {form₂ : SymplecticForm F₂}
    {chart : PartialDiffeomorph I 𝓘(ℝ, F₁) M F₁ ∞}
    (hchart : σ.IsSymplecticChartOn form₁ chart chart.source)
    (L : F₁ ≃L[ℝ] F₂) (hL : SymplecticForm.IsSymplectomorphism form₁ form₂ L.toLinearEquiv) :
    let chart' := chart.trans L.toDiffeomorph.toPartialDiffeomorph
    chart'.source = chart.source ∧ (∀ x, chart' x = L (chart x)) ∧
      (∀ x, mvfderiv I chart' x = L.toContinuousLinearMap.comp (mvfderiv I chart x)) ∧
      σ.IsSymplecticChartOn form₂ chart' chart.source := by
  intro chart'
  have hsrc : chart'.source = chart.source := by simp [chart']
  have hcoe (y : M) : chart' y = L (chart y) := by simp [chart']
  have hderiv (x : M) :
      mvfderiv I chart' x = L.toContinuousLinearMap.comp (mvfderiv I chart x) := by
    ext v
    rw [show ⇑chart' = ⇑L ∘ ⇑chart from funext hcoe, L.mvfderiv_comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  refine ⟨hsrc, hcoe, hderiv, ⟨fun x hx v w ↦ ?_⟩⟩
  rw [hderiv x, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ← ContinuousLinearEquiv.coe_toLinearEquiv, hL.apply,
    hchart.eval₂_eq x hx v w]

/-- If a chart `φ` into `F` pulls the constant form `form₀` back to `σ` on its source, and `A`
preserves `form₀`, then the chart `φ.transAffine p A`, which is `φ` followed by
`z ↦ A (z - p)`, also pulls `form₀` back to `σ` on the source of `φ`. -/
theorem transAffine_darbouxChart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {σ : SmoothTwoForm I M} {form₀ : SymplecticForm F} {φ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞}
    (hφ : σ.IsSymplecticChartOn form₀ φ φ.source)
    (p : F) {A : F ≃L[ℝ] F} (hA : SymplecticForm.IsSymplectomorphism form₀ form₀ A.toLinearEquiv) :
    σ.IsSymplecticChartOn form₀ (φ.transAffine p A) φ.source := by
  have hτ : σ.IsSymplecticChartOn form₀ (φ.transSubRight p) (φ.transSubRight p).source :=
    ⟨fun y hy v w ↦ by rw [φ.mvfderiv_transSubRight p y, hφ.eval₂_eq y (by simpa using hy)]⟩
  rw [PartialDiffeomorph.transAffine_def]
  exact (trans_toDiffeomorph_darbouxChart hτ A hA).2.2.2.mono (by simp)

/-- A map `φ` into a finite-dimensional space `F` is a symplectic map from `σ` to the constant
form `form₀` on a set `s` if and only if `σ.IsSymplecticChartOn form₀ φ s`, that is,
`σ_x v w = form₀ (dφ_x v) (dφ_x w)` at every point `x` of `s`, for all tangent vectors `v` and `w`
at `x`. -/
theorem isSymplecticMapOn_constSmooth_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {σ : SmoothTwoForm I M} {form₀ : SymplecticForm F}
    {φ : M → F} {s : Set M} :
    σ.IsSymplecticMapOn form₀.constSmooth φ s ↔ σ.IsSymplecticChartOn form₀ φ s := by
  refine isSymplecticMapOn_iff.trans <| Iff.trans ?_ isSymplecticChartOn_iff.symm
  refine forall₂_congr fun x _ ↦ forall₂_congr fun v w ↦ ?_
  rw [SymplecticForm.eval₂_constSmooth_mfderiv_eq, eq_comm]

/-- If a chart `φ` into a finite-dimensional space `F` pulls the constant form `form₀` back to `σ`
on its source, then its inverse is a symplectic map from `form₀` to `σ` on its target. -/
theorem isSymplecticMapOn_constSmooth_symm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {σ : SmoothTwoForm I M} {form₀ : SymplecticForm F}
    {φ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞}
    (hφ : σ.IsSymplecticChartOn form₀ φ φ.source) :
    SmoothTwoForm.IsSymplecticMapOn form₀.constSmooth σ φ.symm φ.target :=
  φ.isSymplecticMapOn_symm (isSymplecticMapOn_constSmooth_iff.2 hφ) (by simp)

/-- If a chart `φ` into a finite-dimensional space `F` pulls the constant form `form₀` back to `σ`
on its source, then its inverse pulls `σ` back to the constant form `form₀` at every point of
its target. -/
theorem mpullback_symm_apply_eq_constSmooth {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {σ : SmoothTwoForm I M} {form₀ : SymplecticForm F}
    {φ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞}
    (hφ : σ.IsSymplecticChartOn form₀ φ φ.source)
    {z : F} (hz : z ∈ φ.target) :
    mpullback 𝓘(ℝ, F) I φ.symm σ.val z = form₀.constSmooth.val z :=
  (isSymplecticMapOn_constSmooth_symm hφ).mpullback_apply hz

/-- If a chart `φ` into `F` pulls the constant form `form₀` back to `σ` at the points of
`φ.source ∩ U`, for an open set `U`, then its restriction `φ.restrOpen U hU` pulls `form₀` back to
`σ` on its whole source, which is `φ.source ∩ U`. This is the pointwise form of Tau Ceti's
`PartialDiffeomorph.isSymplecticMapOn_restrOpen`. -/
theorem restrOpen_darbouxChart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {σ : SmoothTwoForm I M} {form₀ : SymplecticForm F} {φ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞}
    {U : Set M} (hU : IsOpen U) (hφ : σ.IsSymplecticChartOn form₀ φ (φ.source ∩ U)) :
    σ.IsSymplecticChartOn form₀ (φ.restrOpen U hU) (φ.restrOpen U hU).source :=
  ⟨fun x hx ↦ by simpa using hφ.eval₂_eq x (by simpa using hx)⟩

/-- If a chart `φ` into `F` pulls the constant form `form₀` back to `σ` on its source, and `s` is
a neighbourhood of a point `p` of that source, then there is a chart `ψ` with the same values as
`φ`, with `p ∈ ψ.source ⊆ s`, which still pulls `form₀` back to `σ` on its source. It is the
restriction of `φ` to the interior of `s`. -/
theorem exists_darbouxChart_source_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {σ : SmoothTwoForm I M} {form₀ : SymplecticForm F} {φ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞}
    (hφ : σ.IsSymplecticChartOn form₀ φ φ.source)
    {p : M} (hp : p ∈ φ.source) {s : Set M} (hs : s ∈ 𝓝 p) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞, p ∈ ψ.source ∧ ψ.source ⊆ s ∧ ⇑ψ = ⇑φ ∧
      σ.IsSymplecticChartOn form₀ ψ ψ.source := by
  refine ⟨φ.restrOpen (interior s) isOpen_interior, ?_, ?_, φ.coe_restrOpen _,
    restrOpen_darbouxChart isOpen_interior (hφ.mono Set.inter_subset_left)⟩
  · rw [PartialDiffeomorph.restrOpen_source]
    exact ⟨hp, mem_interior_iff_mem_nhds.2 hs⟩
  · rw [PartialDiffeomorph.restrOpen_source]
    exact Set.inter_subset_right.trans interior_subset

end SmoothTwoForm

namespace SymplecticForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let `φ` and `ψ` be charts into `F`, and `x` a point of both sources at which both pull the
constant form `form₀` back to the same two-form `σ`. Then the derivative of the transition map
`ψ ∘ φ⁻¹` at `φ x` preserves `form₀`. -/
theorem apply_fderiv_transition_eq (form₀ : SymplecticForm F) {σ : SmoothTwoForm I M}
    {φ ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞} {x : M} (hxφ : x ∈ φ.source)
    (hxψ : x ∈ ψ.source)
    (hφ : σ.IsSymplecticChartOn form₀ φ {x}) (hψ : σ.IsSymplecticChartOn form₀ ψ {x})
    (v w : F) :
    form₀ (fderiv ℝ (fun z ↦ ψ (φ.symm z)) (φ x) v)
        (fderiv ℝ (fun z ↦ ψ (φ.symm z)) (φ x) w) = form₀ v w := by
  have hx : φ.symm (φ x) = x := φ.left_inv hxφ
  have hw : φ x ∈ (φ.toOpenPartialHomeomorph.symm ≫ₕ ψ.toOpenPartialHomeomorph).source := by
    simp [φ.map_source hxφ, φ.left_inv hxφ, hxψ]
  have h := φ.apply_fderiv_symm_trans_eq_of_mvfderiv ψ (by simp) (fun a b ↦ form₀ a b) hw
    (by rw [hx]; intro a b; rw [← hφ.eval₂_eq x rfl, ← hψ.eval₂_eq x rfl]) v w
  simpa [OpenPartialHomeomorph.coe_trans, Function.comp_def] using h

end SymplecticForm

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Darboux charts with source in a neighbourhood of an interior point.** Let `(M, σ)` be a
symplectic manifold modelled on a finite-dimensional space `E`, let `form₀` be a symplectic form
on a finite-dimensional real space `W` of the dimension of `E`, and let `s` be a neighbourhood of
an interior point `p` of `M`. Then `p` lies in the source of a smooth partial diffeomorphism from
`M` to `W` whose source lies in `s`, which sends `p` to `0` and pulls `form₀` back to `σ` on its
source. -/
theorem IsSymplectic.exists_darbouxChart_source_subset_of_finrank_eq_of_isInteriorPoint
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hW : Module.finrank ℝ W = Module.finrank ℝ E) {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) (form₀ : SymplecticForm W) {p : M} (hp : I.IsInteriorPoint p)
    {s : Set M} (hs : s ∈ 𝓝 p) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞,
      p ∈ chart.source ∧ chart.source ⊆ s ∧ chart p = 0 ∧
        σ.IsSymplecticChartOn form₀ chart chart.source := by
  obtain ⟨chart, hpc, hp0, hchart⟩ :=
    hσ.exists_darbouxChart_of_symplecticForm_of_finrank_eq_of_isInteriorPoint hW form₀ hp
  obtain ⟨ψ, hpψ, hψs, hψ, hψpull⟩ := exists_darbouxChart_source_subset ⟨hchart⟩ hpc hs
  exact ⟨ψ, hpψ, hψs, by rw [hψ, hp0], hψpull⟩

/-- **Darboux charts with source in a given neighbourhood.** Let `(M, σ)` be a boundaryless
symplectic manifold modelled on a finite-dimensional space `E`, let `form₀` be a symplectic form
on a finite-dimensional real space `W` of the dimension of `E`, and let `s` be a neighbourhood of
a point `p` of `M`. Then `p` lies in the source of a smooth partial diffeomorphism from `M` to `W`
whose source lies in `s`, which sends `p` to `0` and pulls `form₀` back to `σ` on its source. -/
theorem IsSymplectic.exists_darbouxChart_source_subset_of_finrank_eq [BoundarylessManifold I M]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hW : Module.finrank ℝ W = Module.finrank ℝ E) {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) (form₀ : SymplecticForm W) {p : M} {s : Set M} (hs : s ∈ 𝓝 p) :
    ∃ chart : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞,
      p ∈ chart.source ∧ chart.source ⊆ s ∧ chart p = 0 ∧
        σ.IsSymplecticChartOn form₀ chart chart.source :=
  hσ.exists_darbouxChart_source_subset_of_finrank_eq_of_isInteriorPoint hW form₀
    BoundarylessManifold.isInteriorPoint hs

/-- **Darboux theorem with a prescribed derivative.** Let `(M, σ)` be a boundaryless symplectic
manifold modelled on a finite-dimensional space `E`, and let `form₀` be a symplectic form on a
finite-dimensional real space `W` of the dimension of `E`, such as the standard form
`SymplecticGeometry.stdForm (Fin n)` on `SymplecticGeometry.StdSpace (Fin n)` when `E` has
dimension `2 * n`. Call a smooth partial diffeomorphism from `M` to `W` a Darboux chart if it pulls
`form₀` back to `σ` at every point of its source. Then:
* for every point `p` and every linear isomorphism `A : T_p M ≃ W` with
  `form₀ (A v) (A w) = σ_p v w`, there is a Darboux chart `chart` with `p` in its source,
  `chart p = 0` and derivative `A` at `p`;
* every point `p` lies in the source of a Darboux chart sending `p` to `0`;
* for any two Darboux charts `φ` and `ψ` and any point `x` of both sources, the derivative of the
  transition map `ψ ∘ φ⁻¹` at `φ x` preserves `form₀`.

Milestone: *Darboux theorem with prescribed derivative* (`MVFAA`, `JE7CN@1`). -/
theorem IsSymplectic.exists_darbouxChart_mvfderiv_eq_and_exists_and_apply_fderiv_transition_eq
    [BoundarylessManifold I M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W]
    (hW : Module.finrank ℝ W = Module.finrank ℝ E) {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) (form₀ : SymplecticForm W) :
    (∀ (p : M) (A : TangentSpace I p ≃L[ℝ] W), (∀ v w, form₀ (A v) (A w) = σ.eval₂ p v w) →
      ∃ chart : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞,
        p ∈ chart.source ∧ chart p = 0 ∧ mvfderiv I chart p = A ∧
          σ.IsSymplecticChartOn form₀ chart chart.source) ∧
    (∀ p : M, ∃ chart : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞,
        p ∈ chart.source ∧ chart p = 0 ∧
          σ.IsSymplecticChartOn form₀ chart chart.source) ∧
    ∀ φ ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞,
      σ.IsSymplecticChartOn form₀ φ φ.source → σ.IsSymplecticChartOn form₀ ψ ψ.source →
      ∀ x ∈ φ.source, x ∈ ψ.source → ∀ v w : W,
        form₀ (fderiv ℝ (fun z ↦ ψ (φ.symm z)) (φ x) v)
          (fderiv ℝ (fun z ↦ ψ (φ.symm z)) (φ x) w) = form₀ v w :=
  ⟨fun p A hA ↦
      have ⟨chart, hp, hp0, hA', hchart⟩ := exists_darbouxChart_mvfderiv_eq hσ.isClosed p form₀ A hA
      ⟨chart, hp, hp0, hA', ⟨hchart⟩⟩,
    fun p ↦
      have ⟨chart, hp, hp0, hchart⟩ :=
        hσ.exists_darbouxChart_of_symplecticForm_of_finrank_eq hW form₀ p
      ⟨chart, hp, hp0, ⟨hchart⟩⟩,
    fun _ _ hφ hψ _ hxφ hxψ ↦ form₀.apply_fderiv_transition_eq hxφ hxψ
      (hφ.mono (Set.singleton_subset_iff.2 hxφ)) (hψ.mono (Set.singleton_subset_iff.2 hxψ))⟩

end SmoothTwoForm

namespace SmoothTwoForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A chart of the maximal atlas in which a symplectic form is constant.** Let `(M, σ)` be a
symplectic manifold modelled on a finite-dimensional real space `E`, `p : M`, and `s` a
neighbourhood of `p`. Then there are a chart `e` of the maximal smooth atlas of `M`, with
`p ∈ e.source ⊆ s` and `e p = 0`, and a linear symplectic form `form₀` on `E`, such that `e⁻¹`
pulls `σ` back to the constant form `form₀` at every point of `e.target`. -/
theorem IsSymplectic.exists_mem_maximalAtlas_mpullback_symm_eq_constSmooth
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSymplectic) (p : M) {s : Set M} (hs : s ∈ 𝓝 p) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, ∃ form₀ : SymplecticForm E,
      p ∈ e.source ∧ e.source ⊆ s ∧ e p = 0 ∧
        ∀ z ∈ e.target, mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm σ.val z = form₀.constSmooth.val z := by
  obtain ⟨χ, form₀, hp, hp0, hχ⟩ := hσ.exists_darbouxChart p
  obtain ⟨φ, hpφ, hφs, hφχ, hφ⟩ := exists_darbouxChart_source_subset ⟨hχ⟩ hp hs
  refine ⟨_, φ.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn φ.contMDiffOn_toFun
    φ.contMDiffOn_invFun, form₀, ?_, ?_, ?_, fun z hz ↦ ?_⟩
  · rwa [φ.toOpenPartialHomeomorph_source]
  · rwa [φ.toOpenPartialHomeomorph_source]
  · rwa [φ.toFun'_toOpenPartialHomeomorph, hφχ]
  · rw [φ.toOpenPartialHomeomorph_target] at hz
    rw [φ.coe_toOpenPartialHomeomorph_symm]
    exact mpullback_symm_apply_eq_constSmooth hφ hz

end SmoothTwoForm

end TauCeti

end
