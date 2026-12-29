/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer
public import TauCeti.Geometry.Manifold.GroupAction.EquivariantSlice
public import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.LinearAlgebra.Prod
public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct
import SymplecticGeometry.Geometry.Lie.FundamentalVectorField.Basic
import SymplecticGeometry.Geometry.Lie.Subgroup.BalancedProduct
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Submodule
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.GroupAction.Slice.Theorem

/-!
# The tube map of an orbit

Let a Lie group `G` act smoothly on a manifold `M`, and let `x : M` have stabilizer
`H = stabilizer G x`. A *linearizing chart* at `x` (`SymplecticGeometry.LinearizingChart`) is a
smooth partial diffeomorphism `e : M → T_x M` defined at `x`, with `e x = 0` and derivative the
identity at `x`, whose domain is `H`-invariant and in which every `h ∈ H` acts by its
differential `dh_x`.
When `H` is compact and `G`, `M` are finite-dimensional, such a chart exists by Bochner's
linearization theorem, as Tau Ceti proves in
`TauCeti.exists_equivariant_contMDiff_chart_of_isCompact_stabilizer`
(`SymplecticGeometry.LinearizingChart.nonempty`).

For a linear subspace `V` of `T_x M`, typically an `H`-invariant complement of the orbit
tangent space `𝔤 · x`, a *slice domain* (`SymplecticGeometry.LinearizingChart.SliceDomain`) is
an open subset `U` of `V` inside the target of `e` that is invariant under every `dh_x`, such as
`V ∩ e.target` when `V` is invariant
(`SymplecticGeometry.LinearizingChart.SliceDomain.interTarget`). Then:

* `H` acts on `U` by `h • v = dh_x v`; when `V` is finite-dimensional, smoothly for any
  manifold structure on `H` for which `H` acts smoothly on `M`, such as the closed-subgroup
  structure `TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`: in the chart,
  `dh_x v = e (h • e.symm v)`;
* the slice map `v ↦ e.symm v` is a smooth `H`-equivariant map `U → M`
  (`SymplecticGeometry.LinearizingChart.SliceDomain.sliceMap`);
* the *tube map* `[g, v] ↦ g • e.symm v` on the balanced product `G ×_H U`, Tau Ceti's
  `TauCeti.BalancedProduct.liftRightTranslation` of the slice map
  (`SymplecticGeometry.LinearizingChart.SliceDomain.tubeMap`), is smooth for the manifold
  structure `TauCeti.BalancedProduct.rightTranslationChartedSpace`, is `G`-equivariant and
  sends `[1, 0]` to `x`;
* composed with the differential at `(1, 0)` of the projection `π : G × U → G ×_H U`, a
  submersion, the differential of the tube map at `[1, 0]` is `(ξ, v) ↦ ξ_M(x) + v`, the
  differential at `(1, 0)` of `(g, v) ↦ g • e.symm v` on `G × V`. By Tau Ceti's
  `LinearMap.surjective_coprod_iff` and `TauCeti.InfinitesimalAction.apply_add_eq_zero_iff`,
  applied to the inclusion of `V`, it is onto `T_x M` when `V + 𝔤 · x = T_x M`, and it vanishes
  exactly on `𝔤_x × 0` when `V ∩ 𝔤 · x = 0`.

The equivariance `e.symm (dh_x v) = h • e.symm v` of the slice map
(`SymplecticGeometry.LinearizingChart.symm_mfderiv_smul`) and the derivative of `e.symm` at `0`
(`SymplecticGeometry.LinearizingChart.hasMFDerivAt_chart_symm`) adapt steps of the proof of Tau
Ceti's `TauCeti.exists_equivariant_slice_of_isCompact_stabilizer`, stated on their own.

A linearizing chart is stored as a smooth partial diffeomorphism
(`SymplecticGeometry.LinearizingChart.toPartialDiffeomorph`), so Mathlib's and Tau Ceti's
`PartialDiffeomorph` API applies to it; `SymplecticGeometry.LinearizingChart.chart` is the
underlying open partial homeomorphism. In the chart, the fundamental vector field of an element
`ξ` of the isotropy algebra `𝔤_x` is linear: for `A_ξ` the derivative at `t = 0` of
`t ↦ d(exp (t ξ))_x` (`TauCeti.isotropyLinearization`), differentiating
`exp (t ξ) • e.symm v = e.symm (d(exp (t ξ))_x v)` at `t = 0` gives
`X_ξ (e.symm v) = d(e.symm)_v (A_ξ v)`
(`SymplecticGeometry.LinearizingChart.fundamentalVectorField_symm`).

When `V` is a complement of `𝔤 · x`, the tube map is a local diffeomorphism at `[1, 0]`: its
differential there is onto by the above, and injective because `dπ` is onto and kills `𝔤_x × 0`,
along which `t ↦ (exp (t ξ), 0)` stays in the class `[1, 0]`. The inverse function theorem for a
bijective differential (`TauCeti.isLocalDiffeomorphAt_of_bijective_mfderiv`, in
`SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic`) applies. Local diffeomorphy of
the equivariant tube map is `G`-invariant (`SymplecticGeometry.isLocalDiffeomorphAt_smul_iff`),
so it holds at every `[g, v]` with `v` in a smaller slice domain `U'` around `0`; `U` itself
need not be small.

## Main definitions

* `SymplecticGeometry.LinearizingChart`: a chart at `x` in which the stabilizer acts linearly.
* `SymplecticGeometry.LinearizingChart.chart`: the chart as an open partial homeomorphism.
* `SymplecticGeometry.LinearizingChart.SliceDomain`: an invariant open subset of a subspace
  inside the target of the chart, with the action of the stabilizer.
* `SymplecticGeometry.LinearizingChart.SliceDomain.sliceMap`: the equivariant map
  `v ↦ e.symm v`.
* `SymplecticGeometry.LinearizingChart.SliceDomain.tubeMap`: the map `[g, v] ↦ g • e.symm v`
  out of `G ×_H U`.

## Main results

* `SymplecticGeometry.LinearizingChart.nonempty`: linearizing charts exist at points with
  compact stabilizer.
* `SymplecticGeometry.LinearizingChart.fundamentalVectorField_symm`: in a linearizing chart, the
  fundamental vector field of an element `ξ` of the isotropy algebra is `v ↦ A_ξ v`.
* `SymplecticGeometry.LinearizingChart.SliceDomain.instContMDiffSMul`: the stabilizer acts
  smoothly on a slice domain.
* `SymplecticGeometry.LinearizingChart.SliceDomain.contMDiff_tubeMap`,
  `SymplecticGeometry.LinearizingChart.SliceDomain.tubeMap_smul`,
  `SymplecticGeometry.LinearizingChart.SliceDomain.tubeMap_mk_one_zero`: the tube map is smooth,
  `G`-equivariant, and sends `[1, 0]` to `x`.
* `SymplecticGeometry.LinearizingChart.SliceDomain.mfderiv_tubeMap_mfderiv_quotientMk`: the
  differential of the tube map at `[1, 0]`, composed with that of the projection, is
  `(ξ, v) ↦ ξ_M(x) + v`.
* `SymplecticGeometry.LinearizingChart.SliceDomain.surjective_mfderiv_tubeMap_mfderiv_quotientMk`,
  `SymplecticGeometry.LinearizingChart.SliceDomain.mfderiv_tubeMap_mfderiv_quotientMk_eq_zero_iff`:
  this composite is onto `T_x M`, and has kernel `𝔤_x × 0`, for suitable `V`.
* `SymplecticGeometry.LinearizingChart.SliceDomain.isLocalDiffeomorphAt_tubeMap_mk_one`: for a
  complement `V` of `𝔤 · x`, the tube map is a local diffeomorphism at `[1, 0]`.
* `SymplecticGeometry.LinearizingChart.SliceDomain.exists_sliceDomain_isLocalDiffeomorphAt_tubeMap`:
  the tube map is a local diffeomorphism at every `[g, v]` with `v` in some slice domain around
  `0`.

## References

* [V. Guillemin and S. Sternberg, *Symplectic Techniques in Physics*][GuilleminSternberg1990],
  the tube `G ×_H V` around an orbit in the local normal form.
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, Section 2.4.
-/

public section

noncomputable section

open Function Set Manifold MulAction TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {G : Type*} [Group G] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]

variable (G I') in
/-- A **linearizing chart** at `x` for the action of `G` on `M`: a smooth partial diffeomorphism
`e` from `M` to the model space `E' = T_x M`, with `e x = 0` and derivative the identity at `x`,
whose source is invariant under the stabilizer of `x` and in which every `g` of the stabilizer
acts by its differential: `e (g • z) = dg_x (e z)`. -/
@[ext]
structure LinearizingChart (x : M) where
  /-- the chart, as a smooth partial diffeomorphism -/
  toPartialDiffeomorph : PartialDiffeomorph I' 𝓘(ℝ, E') M E' ∞
  mem_source : x ∈ toPartialDiffeomorph.source
  apply_self : toPartialDiffeomorph x = 0
  hasMFDerivAt :
    HasMFDerivAt I' 𝓘(ℝ, E') toPartialDiffeomorph x (ContinuousLinearMap.id ℝ E')
  smul_mem_source : ∀ g ∈ stabilizer G x, ∀ z ∈ toPartialDiffeomorph.source,
    g • z ∈ toPartialDiffeomorph.source
  apply_smul : ∀ g ∈ stabilizer G x, ∀ z ∈ toPartialDiffeomorph.source,
    toPartialDiffeomorph (g • z) =
      mfderiv I' I' (fun y : M ↦ g • y) x (toPartialDiffeomorph z)

namespace LinearizingChart

variable {x : M} (e : LinearizingChart G I' x)

/-- A linearizing chart as an open partial homeomorphism from `M` to `E'`. -/
def chart : OpenPartialHomeomorph M E' :=
  e.toPartialDiffeomorph.toOpenPartialHomeomorph

@[simp]
theorem toOpenPartialHomeomorph_toPartialDiffeomorph :
    e.toPartialDiffeomorph.toOpenPartialHomeomorph = e.chart :=
  (rfl)

@[simp]
theorem coe_toPartialDiffeomorph : ⇑e.toPartialDiffeomorph = e.chart :=
  (rfl)

theorem coe_toPartialDiffeomorph_symm : ⇑e.toPartialDiffeomorph.symm = e.chart.symm :=
  (rfl)

@[simp]
theorem toPartialDiffeomorph_source : e.toPartialDiffeomorph.source = e.chart.source :=
  (rfl)

@[simp]
theorem toPartialDiffeomorph_target : e.toPartialDiffeomorph.target = e.chart.target :=
  (rfl)

/-- The base point lies in the source of a linearizing chart at it. -/
@[simp]
theorem mem_chart_source : x ∈ e.chart.source :=
  e.mem_source

/-- A linearizing chart at `x` sends `x` to `0`. -/
@[simp]
theorem chart_apply_self : e.chart x = 0 :=
  e.apply_self

/-- A linearizing chart at `x` has derivative the identity at `x`. -/
theorem hasMFDerivAt_chart :
    HasMFDerivAt I' 𝓘(ℝ, E') e.chart x (ContinuousLinearMap.id ℝ E') :=
  e.hasMFDerivAt

/-- A linearizing chart at `x` has differential the identity at `x`. -/
@[simp]
theorem mfderiv_chart_self : mfderiv I' 𝓘(ℝ, E') e.chart x = ContinuousLinearMap.id ℝ E' :=
  e.hasMFDerivAt_chart.mfderiv

/-- The source of a linearizing chart at `x` is invariant under the stabilizer of `x`. -/
theorem smul_mem_chart_source {g : G} (hg : g ∈ stabilizer G x) {z : M}
    (hz : z ∈ e.chart.source) : g • z ∈ e.chart.source :=
  e.smul_mem_source g hg z hz

/-- In a linearizing chart at `x`, an element `g` of the stabilizer of `x` acts by its
differential at `x`. -/
theorem chart_apply_smul {g : G} (hg : g ∈ stabilizer G x) {z : M} (hz : z ∈ e.chart.source) :
    e.chart (g • z) = mfderiv I' I' (fun y : M ↦ g • y) x (e.chart z) :=
  e.apply_smul g hg z hz

/-- A linearizing chart is smooth on its source. -/
theorem contMDiffOn_chart : ContMDiffOn I' 𝓘(ℝ, E') ∞ e.chart e.chart.source :=
  e.toPartialDiffeomorph.contMDiffOn

/-- The inverse of a linearizing chart is smooth on its target. -/
theorem contMDiffOn_chart_symm : ContMDiffOn 𝓘(ℝ, E') I' ∞ e.chart.symm e.chart.target :=
  e.toPartialDiffeomorph.symm.contMDiffOn

/-- The inverse of a linearizing chart is differentiable at each point of its target. -/
theorem mdifferentiableAt_chart_symm {v : E'} (hv : v ∈ e.chart.target) :
    MDifferentiableAt 𝓘(ℝ, E') I' e.chart.symm v :=
  e.toPartialDiffeomorph.symm.mdifferentiableAt (by simp) hv

/-- The differential of the inverse of a linearizing chart is invertible at each point of its
target. -/
theorem isInvertible_mfderiv_chart_symm {v : E'} (hv : v ∈ e.chart.target) :
    (mfderiv 𝓘(ℝ, E') I' e.chart.symm v).IsInvertible :=
  e.toPartialDiffeomorph.symm.isInvertible_mfderiv (by simp) hv

/-- The origin lies in the target of a linearizing chart. -/
theorem zero_mem_target : (0 : E') ∈ e.chart.target :=
  e.chart_apply_self ▸ e.chart.map_source e.mem_chart_source

/-- The inverse of a linearizing chart at `x` sends `0` to `x`. -/
@[simp]
theorem symm_zero : e.chart.symm 0 = x := by
  rw [← e.chart_apply_self, e.chart.left_inv e.mem_chart_source]

/-- In a linearizing chart, the differential of `g` at `x` is `v ↦ e (g • e.symm v)` on the
target. -/
theorem mfderiv_smul_eq {g : G} (hg : g ∈ stabilizer G x) {v : E'} (hv : v ∈ e.chart.target) :
    mfderiv I' I' (fun y : M ↦ g • y) x v = e.chart (g • e.chart.symm v) := by
  rw [e.chart_apply_smul hg (e.chart.map_target hv), e.chart.right_inv hv]

/-- The target of a linearizing chart is invariant under the differentials of the stabilizer. -/
theorem mfderiv_smul_mem_target {g : G} (hg : g ∈ stabilizer G x) {v : E'}
    (hv : v ∈ e.chart.target) : mfderiv I' I' (fun y : M ↦ g • y) x v ∈ e.chart.target := by
  rw [e.mfderiv_smul_eq hg hv]
  exact e.chart.map_source (e.smul_mem_chart_source hg (e.chart.map_target hv))

/-- The inverse of a linearizing chart intertwines `dg_x` with `g`. -/
theorem symm_mfderiv_smul {g : G} (hg : g ∈ stabilizer G x) {v : E'}
    (hv : v ∈ e.chart.target) :
    e.chart.symm (mfderiv I' I' (fun y : M ↦ g • y) x v) = g • e.chart.symm v := by
  rw [e.mfderiv_smul_eq hg hv,
    e.chart.left_inv (e.smul_mem_chart_source hg (e.chart.map_target hv))]

/-- The inverse of a linearizing chart at `x` has derivative the identity at `0`. -/
theorem hasMFDerivAt_chart_symm :
    HasMFDerivAt 𝓘(ℝ, E') I' e.chart.symm 0 (ContinuousLinearMap.id ℝ E') :=
  have hd := e.mdifferentiableAt_chart_symm e.zero_mem_target
  hd.hasMFDerivAt.congr_mfderiv <| ContinuousLinearMap.ext
    (e.chart.mfderiv_symm_apply_of_hasMFDerivAt_id e.mem_chart_source e.chart_apply_self hd
      e.hasMFDerivAt_chart)

/-- The inverse of a linearizing chart at `x` has differential the identity at `0`. -/
@[simp]
theorem mfderiv_chart_symm_zero :
    mfderiv 𝓘(ℝ, E') I' e.chart.symm 0 = ContinuousLinearMap.id ℝ E' :=
  e.hasMFDerivAt_chart_symm.mfderiv

/-- The inverse of a linearizing chart at `x`, restricted to a subspace `V`, has derivative the
inclusion of `V` at `0`. -/
theorem hasMFDerivAt_chart_symm_comp_subtype (V : Submodule ℝ E') :
    HasMFDerivAt 𝓘(ℝ, V) I' (fun v : V ↦ e.chart.symm (v : E')) 0 V.subtypeL := by
  have h := e.hasMFDerivAt_chart_symm.comp (0 : V) V.subtypeL.hasMFDerivAt
  exact h.congr_mfderiv (ContinuousLinearMap.id_comp _)

section FundamentalVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I (minSmoothness ℝ 3) G] [BoundarylessManifold I G]
  [CompleteSpace E'] [I'.Boundaryless] [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M] [T2Space M]

/-- **Fundamental vector fields of the isotropy algebra in a linearizing chart.** For `ξ` in the
isotropy algebra of `x` and `v` in the target of a linearizing chart `e` at `x`, the fundamental
vector field of `ξ` at `e.symm v` is the image under the differential of `e.symm` at `v` of
`A_ξ v`, where `A_ξ` is the linearized isotropy action of `ξ` on `T_x M`
(`TauCeti.isotropyLinearization`). -/
theorem fundamentalVectorField_symm
    (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x) {v : E'}
    (hv : v ∈ e.chart.target) :
    fundamentalVectorField I' (ξ : GroupLieAlgebra I G) (e.chart.symm v) =
      mfderiv 𝓘(ℝ, E') I' e.chart.symm v (isotropyLinearization I' x ξ v) := by
  have : T2Space G := I.t2Space_of_lieGroup (minSmoothness ℝ 3)
  -- Differentiate `exp (t ξ) • e.symm v = e.symm (d(exp (t ξ))_x v)` at `t = 0`.
  have hcurve : (fun t : ℝ ↦ mulInvariantExp (t • (ξ : GroupLieAlgebra I G)) • e.chart.symm v) =
      fun t : ℝ ↦ e.chart.symm ((mfderiv I' I'
        (fun y : M ↦ mulInvariantExp (t • (ξ : GroupLieAlgebra I G)) • y) x : E' →L[ℝ] E') v) :=
    funext fun t ↦ (e.symm_mfderiv_smul (mulInvariantExp_smul_mem_stabilizer ξ t) hv).symm
  have h0 : (mfderiv I' I'
      (fun y : M ↦ mulInvariantExp ((0 : ℝ) • (ξ : GroupLieAlgebra I G)) • y) x : E' →L[ℝ] E')
        v = v := by
    rw [mfderiv_mulInvariantExp_zero_smul_smul]
    -- `ContinuousLinearMap.one_apply` does not match once the differential is read on `E'`.
    rfl
  have hsd : HasMFDerivAt 𝓘(ℝ, E') I' e.chart.symm ((mfderiv I' I'
      (fun y : M ↦ mulInvariantExp ((0 : ℝ) • (ξ : GroupLieAlgebra I G)) • y) x : E' →L[ℝ] E')
        v) (mfderiv 𝓘(ℝ, E') I' e.chart.symm v) := by
    rw [h0]
    exact (e.mdifferentiableAt_chart_symm hv).hasMFDerivAt
  -- The orbit curve, written as `t ↦ e.symm (d(exp (t ξ))_x v)`, has velocity
  -- `d(e.symm)_v (A_ξ v)` at `0`; Tau Ceti reads `ξ_M(e.symm v)` off that velocity.
  have hd : HasMFDerivAt 𝓘(ℝ) I'
      (fun t : ℝ ↦ mulInvariantExp (t • (ξ : GroupLieAlgebra I G)) • e.chart.symm v) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv 𝓘(ℝ, E') I' e.chart.symm v (isotropyLinearization I' x ξ v))) := by
    rw [hcurve]
    refine (hsd.comp (0 : ℝ) (hasDerivAt_mfderiv_mulInvariantExp_smul_smul_apply (I' := I') ξ
      v).hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
    ext
    -- Both sides are `d(e.symm)_v (A_ξ v)`, read through `TangentSpace` on either side; `simp`
    -- does not see through it, so the equation is closed as a term.
    exact (congrArg (mfderiv 𝓘(ℝ, E') I' e.chart.symm v) (one_smul ℝ _)).trans (one_smul ℝ _).symm
  have h := mfderiv_fundamentalVectorField_eq_of_hasMFDerivAt (f := id) mdifferentiableAt_id hd
  rwa [mfderiv_id, ContinuousLinearMap.id_apply] at h

end FundamentalVectorField

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField in
/-- **Linearizing charts exist at points with compact stabilizer**, for a smooth action of a
finite-dimensional real Lie group on a boundaryless manifold modelled on a complete space: this
is Tau Ceti's `TauCeti.exists_equivariant_contMDiff_chart_of_isCompact_stabilizer`. -/
theorem nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace G]
    [ChartedSpace H G] [LieGroup I ∞ G] [CompleteSpace E'] [I'.Boundaryless] [IsManifold I' ∞ M]
    [ContMDiffSMul I I' ∞ G M] (hx : IsCompact (stabilizer G x : Set G)) :
    Nonempty (LinearizingChart G I' x) := by
  obtain ⟨e, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    exists_equivariant_contMDiff_chart_of_isCompact_stabilizer (I' := I') I hx
  exact ⟨⟨⟨e.toPartialEquiv, e.open_source, e.open_target, h₃, h₄⟩, h₁, h₂, h₅,
    fun g hg z hz ↦ (h₆ g hg z hz).1, fun g hg z hz ↦ (h₆ g hg z hz).2⟩⟩

/-! ### Slice domains -/

/-- A **slice domain** for a linearizing chart `e` at `x` and a linear subspace `V` of `E'`: a
subset `U` of `V`, open in `V`, contained in the target of `e`, and invariant under the
differential `dg_x` of every `g` of the stabilizer of `x`. -/
@[ext]
structure SliceDomain (V : Submodule ℝ E') where
  /-- the subset of `E'` -/
  carrier : Set E'
  subset_slice : carrier ⊆ V
  isOpen : IsOpen ((↑) ⁻¹' carrier : Set V)
  subset_target : carrier ⊆ e.chart.target
  mfderiv_smul_mem : ∀ g ∈ stabilizer G x, ∀ v ∈ carrier,
    mfderiv I' I' (fun y : M ↦ g • y) x v ∈ carrier

namespace SliceDomain

variable {e} {V : Submodule ℝ E'} (U : SliceDomain e V)

/-- A slice domain as an open subset of `V`. -/
def toOpens : Opens V :=
  ⟨(↑) ⁻¹' U.carrier, U.isOpen⟩

instance : CoeSort (SliceDomain e V) (Type _) :=
  ⟨fun U ↦ U.toOpens⟩

@[simp]
theorem mem_toOpens_iff {v : V} : v ∈ U.toOpens ↔ (v : E') ∈ U.carrier :=
  Iff.rfl

theorem coe_mem (z : U) : ((z : V) : E') ∈ U.carrier :=
  z.property

theorem coe_mem_target (z : U) : ((z : V) : E') ∈ e.chart.target :=
  U.subset_target (U.coe_mem z)

variable (e) in
/-- For a subspace `V` invariant under the differentials of the stabilizer, `V ∩ e.target` is a
slice domain. -/
def interTarget
    (hV : ∀ g ∈ stabilizer G x, ∀ v ∈ V, mfderiv I' I' (fun y : M ↦ g • y) x v ∈ V) :
    SliceDomain e V where
  carrier := (V : Set E') ∩ e.chart.target
  subset_slice := inter_subset_left
  isOpen := by
    rw [preimage_inter, Subtype.coe_preimage_self, univ_inter]
    exact e.chart.open_target.preimage continuous_subtypeVal
  subset_target := inter_subset_right
  mfderiv_smul_mem g hg v hv := ⟨hV g hg v hv.1, e.mfderiv_smul_mem_target hg hv.2⟩

@[simp]
theorem carrier_interTarget
    (hV : ∀ g ∈ stabilizer G x, ∀ v ∈ V, mfderiv I' I' (fun y : M ↦ g • y) x v ∈ V) :
    (interTarget e hV).carrier = (V : Set E') ∩ e.chart.target :=
  (rfl)

theorem zero_mem_interTarget
    (hV : ∀ g ∈ stabilizer G x, ∀ v ∈ V, mfderiv I' I' (fun y : M ↦ g • y) x v ∈ V) :
    (0 : E') ∈ (interTarget e hV).carrier := by
  rw [carrier_interTarget]
  exact ⟨V.zero_mem, e.zero_mem_target⟩

/-- The stabilizer of `x` acts on a slice domain by `g • v = dg_x v`. -/
instance instSMul : SMul (stabilizer G x) U where
  smul g z := ⟨⟨mfderiv I' I' (fun y : M ↦ (g : G) • y) x ((z : V) : E'),
    U.subset_slice (U.mfderiv_smul_mem g g.property _ (U.coe_mem z))⟩,
    U.mem_toOpens_iff.2 (U.mfderiv_smul_mem g g.property _ (U.coe_mem z))⟩

@[simp]
theorem coe_smul (g : stabilizer G x) (z : U) :
    (((g • z : U) : V) : E') = mfderiv I' I' (fun y : M ↦ (g : G) • y) x ((z : V) : E') :=
  (rfl)

/-- In the chart, the action on a slice domain is `g • v = e (g • e.symm v)`. -/
theorem coe_smul_eq_chart (g : stabilizer G x) (z : U) :
    (((g • z : U) : V) : E') = e.chart ((g : G) • e.chart.symm ((z : V) : E')) := by
  rw [coe_smul, e.mfderiv_smul_eq g.property (U.coe_mem_target z)]

instance instMulAction : MulAction (stabilizer G x) U where
  one_smul z := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [coe_smul_eq_chart, OneMemClass.coe_one, one_smul, e.chart.right_inv (U.coe_mem_target z)]
  mul_smul g h z := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [coe_smul_eq_chart, coe_smul_eq_chart, coe_smul_eq_chart, Subgroup.coe_mul, mul_smul,
      e.chart.left_inv
        (e.smul_mem_chart_source h.property (e.chart.map_target (U.coe_mem_target z)))]

/-- The **slice map** `v ↦ e.symm v` of a slice domain, an equivariant map for the inclusion
of the stabilizer into `G`. -/
def sliceMap : U →ₑ[((↑) : stabilizer G x → G)] M where
  toFun z := e.chart.symm ((z : V) : E')
  map_smul' g z := by
    rw [coe_smul, e.symm_mfderiv_smul g.property (U.coe_mem_target z)]

@[simp]
theorem sliceMap_apply (z : U) : U.sliceMap z = e.chart.symm ((z : V) : E') :=
  (rfl)

/-- The inclusion of a slice domain into `E'` is smooth. -/
theorem contMDiff_coe : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E') ∞ fun z : U ↦ ((z : V) : E') :=
  V.subtypeL.contMDiff.comp contMDiff_subtypeVal

/-- The slice map is smooth. -/
theorem contMDiff_sliceMap : ContMDiff 𝓘(ℝ, V) I' ∞ U.sliceMap :=
  e.contMDiffOn_chart_symm.comp_contMDiff U.contMDiff_coe U.coe_mem_target

/-- At a point `z` of a slice domain of `V` with `z = 0` in `V`, the slice map has derivative the
inclusion of `V`. -/
theorem hasMFDerivAt_sliceMap {z : U} (hz : (z : V) = 0) :
    HasMFDerivAt 𝓘(ℝ, V) I' U.sliceMap z V.subtypeL := by
  have h := e.hasMFDerivAt_chart_symm_comp_subtype V
  rw [← hz] at h
  refine (U.contMDiff_sliceMap z |>.mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  -- The slice map is the restriction of `v ↦ e.symm v` to the open subset `U` of `V`.
  rw [← h.mfderiv]
  exact Manifold.mfderiv_comp_subtype_val_apply (f := fun v : V ↦ e.chart.symm (v : E')) v

/-- **The stabilizer acts smoothly on a slice domain** of a finite-dimensional subspace `V`, for
any manifold structure on the stabilizer for which its action on `M` is smooth. -/
instance instContMDiffSMul [TopologicalSpace G] [FiniteDimensional ℝ V] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {HF : Type*} [TopologicalSpace HF]
    {IF : ModelWithCorners ℝ F HF} [ChartedSpace HF (stabilizer G x)]
    [ContMDiffSMul IF I' ∞ (stabilizer G x) M] :
    ContMDiffSMul IF 𝓘(ℝ, V) ∞ (stabilizer G x) U where
  contMDiff_smul := by
    rw [← ContMDiff.subtypeVal_comp_iff,
      (Submodule.ClosedComplemented.of_finiteDimensional V).contMDiff_iff_subtypeL_comp]
    -- In the chart the action is `(g, z) ↦ e (g • e.symm z)`.
    simp only [comp_apply, Submodule.subtypeL_apply, coe_smul_eq_chart]
    refine e.contMDiffOn_chart.comp_contMDiff
      (contMDiff_fst.smul (U.contMDiff_sliceMap.comp contMDiff_snd)) fun q ↦ ?_
    exact e.smul_mem_chart_source q.1.property (e.chart.map_target (U.coe_mem_target q.2))

/-! ### The tube map -/

/-- The **tube map** `[g, v] ↦ g • e.symm v` of a slice domain `U`, out of the balanced product
`G ×_H U` of `G` with `U` over the stabilizer `H` of `x`. -/
def tubeMap : BalancedProduct (stabilizer G x) (stabilizer G x).RightTranslation U → M :=
  BalancedProduct.liftRightTranslation U.sliceMap

theorem tubeMap_def : U.tubeMap = BalancedProduct.liftRightTranslation U.sliceMap :=
  (rfl)

@[simp]
theorem tubeMap_mk (g : G) (z : U) :
    U.tubeMap (BalancedProduct.mk _ ((stabilizer G x).toRightTranslation g) z) =
      g • e.chart.symm ((z : V) : E') := by
  rw [tubeMap_def, BalancedProduct.liftRightTranslation_mk, sliceMap_apply]

/-- The tube map is `G`-equivariant. -/
@[simp]
theorem tubeMap_smul (g : G)
    (y : BalancedProduct (stabilizer G x) (stabilizer G x).RightTranslation U) :
    U.tubeMap (g • y) = g • U.tubeMap y :=
  BalancedProduct.liftRightTranslation_smul _ g y

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField in
/-- **The tube map is smooth**, for the manifold structure
`TauCeti.BalancedProduct.rightTranslationChartedSpace` on `G ×_H U`. Here `G` is a
finite-dimensional real Lie group acting smoothly on `M`, the stabilizer `H` of `x` is closed,
and `H` carries a Lie group structure for which it acts smoothly on `G` and on `M`; Tau Ceti's
closed-subgroup structure `TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed` is one
(`TauCeti.Lie.EmbeddedLieSubgroupData.contMDiffSMul`). -/
theorem contMDiff_tubeMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [ContMDiffSMul I I' ∞ G M] [IsClosed (stabilizer G x : Set G)] [FiniteDimensional ℝ V]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F (stabilizer G x)] [LieGroup 𝓘(ℝ, F) ∞ (stabilizer G x)]
    [ContMDiffSMul 𝓘(ℝ, F) I ∞ (stabilizer G x) G]
    [ContMDiffSMul 𝓘(ℝ, F) I' ∞ (stabilizer G x) M] :
    letI := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) U I 𝓘(ℝ, V) F
    ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) I' ∞ U.tubeMap :=
  BalancedProduct.contMDiff_liftRightTranslation U.contMDiff_sliceMap

/-- The tube map sends `[1, 0]` to `x`. -/
theorem tubeMap_mk_one_zero (h0 : (0 : E') ∈ U.carrier) :
    U.tubeMap (BalancedProduct.mk _ ((stabilizer G x).toRightTranslation 1)
      (⟨0, (U.mem_toOpens_iff).2 h0⟩ : U)) = x := by
  rw [tubeMap_mk, one_smul]
  exact e.symm_zero

/-! ### The differential of the tube map at `[1, 0]` -/

section Differential

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [ContMDiffSMul I I' ∞ G M]
  [IsClosed (stabilizer G x : Set G)] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F (stabilizer G x)] [LieGroup 𝓘(ℝ, F) ∞ (stabilizer G x)]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ (stabilizer G x) G]
  [ContMDiffSMul 𝓘(ℝ, F) I' ∞ (stabilizer G x) M] {z : U}

variable (F) in
/-- **The differential of the tube map at `[1, 0]`.** Composed with the differential at `(1, 0)`
of the projection `π : G × U → G ×_H U`, a submersion
(`TauCeti.BalancedProduct.isSubmersion_quotientMk_rightTranslation`), the differential of the tube
map at `[1, 0]` sends `(ξ, v)` to `ξ_M(x) + v`. Here `0` is any point `z` of `U` that is `0` in
`V`, and the hypotheses are those of `contMDiff_tubeMap`. -/
theorem mfderiv_tubeMap_mfderiv_quotientMk (hz : (z : V) = 0) (ξ : GroupLieAlgebra I G)
    (v : V) :
    letI := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) U I 𝓘(ℝ, V) F
    mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) I' U.tubeMap
        (Quotient.mk _ ((stabilizer G x).toRightTranslation 1, z))
        (mfderiv (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V))
          (Quotient.mk (orbitRel (stabilizer G x) ((stabilizer G x).RightTranslation × U)))
          ((stabilizer G x).toRightTranslation 1, z) (ξ, v)) =
      HAdd.hAdd (α := TangentSpace I' x) (β := TangentSpace I' x)
        (fundamentalVectorField I' ξ x) (v : E') := by
  have hσ := U.hasMFDerivAt_sliceMap hz
  rw [U.tubeMap_def]
  refine (BalancedProduct.mfderiv_liftRightTranslation_mfderiv_quotientMk hσ.mdifferentiableAt
    ξ v).trans ?_
  rw [hσ.mfderiv, sliceMap_apply, hz, ZeroMemClass.coe_zero, e.symm_zero]
  exact congrArg (fundamentalVectorField I' ξ x + ·) (V.subtypeL_apply v)

variable (F) in
/-- The composite of the differentials of the tube map at `[1, 0]` and of the projection
`G × U → G ×_H U` at `(1, 0)` is the differential at `(1, 0)` of the map
`(g, v) ↦ g • e.symm v` on `G × V`. -/
theorem mfderiv_tubeMap_mfderiv_quotientMk_eq_mfderiv_smul_symm (hz : (z : V) = 0)
    (ξ : GroupLieAlgebra I G) (v : V) :
    letI := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) U I 𝓘(ℝ, V) F
    mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) I' U.tubeMap
        (Quotient.mk _ ((stabilizer G x).toRightTranslation 1, z))
        (mfderiv (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V))
          (Quotient.mk (orbitRel (stabilizer G x) ((stabilizer G x).RightTranslation × U)))
          ((stabilizer G x).toRightTranslation 1, z) (ξ, v)) =
      mfderiv (I.prod 𝓘(ℝ, V)) I' (fun p : G × V ↦ p.1 • e.chart.symm (p.2 : E')) (1, 0)
        (ξ, v) := by
  have hσ := e.hasMFDerivAt_chart_symm_comp_subtype V
  refine (U.mfderiv_tubeMap_mfderiv_quotientMk F hz ξ v).trans
    (Eq.trans ?_ (mfderiv_smul_slice_apply hσ.mdifferentiableAt ξ v).symm)
  rw [hσ.mfderiv, ZeroMemClass.coe_zero, e.symm_zero]
  exact congrArg (fundamentalVectorField I' ξ x + ·) (V.subtypeL_apply v).symm

variable (F) in
/-- For a subspace `V` that spans `T_x M` together with the orbit tangent space `𝔤 · x`, the
composite of the differentials of the tube map at `[1, 0]` and of the projection
`G × U → G ×_H U` at `(1, 0)` is onto `T_x M`. -/
theorem surjective_mfderiv_tubeMap_mfderiv_quotientMk [CompleteSpace E'] [IsManifold I' ∞ M]
    (hV : (InfinitesimalAction.fundamental I G I' M).orbitTangent x ⊔ V = ⊤)
    (hz : (z : V) = 0) :
    letI := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) U I 𝓘(ℝ, V) F
    Surjective fun p : GroupLieAlgebra I G × V ↦
      mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) I' U.tubeMap
        (Quotient.mk _ ((stabilizer G x).toRightTranslation 1, z))
        (mfderiv (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V))
          (Quotient.mk (orbitRel (stabilizer G x) ((stabilizer G x).RightTranslation × U)))
          ((stabilizer G x).toRightTranslation 1, z) p) := by
  -- The inclusion of `V`, read as a map into `T_x M`, a type synonym of `E'`.
  let ι : V →ₗ[ℝ] TangentSpace I' x := V.subtype
  have hι : LinearMap.range ι = V := Submodule.range_subtype V
  intro (w : TangentSpace I' x)
  obtain ⟨⟨ξ, v⟩, hv⟩ :=
    (LinearMap.surjective_coprod_iff ((InfinitesimalAction.fundamental I G I' M).eval x) ι).2
      (by rw [← InfinitesimalAction.orbitTangent_eq_range, hι]; exact hV) w
  refine ⟨(ξ, v), (U.mfderiv_tubeMap_mfderiv_quotientMk F hz ξ v).trans ?_⟩
  rwa [LinearMap.coprod_apply, InfinitesimalAction.eval_apply,
    InfinitesimalAction.fundamental_apply] at hv

variable (F) in
/-- For a subspace `V` that meets the orbit tangent space `𝔤 · x` only in `0`, the composite of
the differentials of the tube map at `[1, 0]` and of the projection `G × U → G ×_H U` at `(1, 0)`
vanishes exactly on `𝔤_x × 0`, where `𝔤_x` is the isotropy algebra of `x`. -/
theorem mfderiv_tubeMap_mfderiv_quotientMk_eq_zero_iff [CompleteSpace E'] [IsManifold I' ∞ M]
    (hV : Disjoint ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) V)
    (hz : (z : V) = 0) (ξ : GroupLieAlgebra I G) (v : V) :
    letI := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) U I 𝓘(ℝ, V) F
    mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) I' U.tubeMap
        (Quotient.mk _ ((stabilizer G x).toRightTranslation 1, z))
        (mfderiv (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V))
          (Quotient.mk (orbitRel (stabilizer G x) ((stabilizer G x).RightTranslation × U)))
          ((stabilizer G x).toRightTranslation 1, z) (ξ, v)) = 0 ↔
      ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ∧ v = 0 := by
  rw [U.mfderiv_tubeMap_mfderiv_quotientMk F hz ξ v, ← InfinitesimalAction.fundamental_apply]
  -- The inclusion of `V`, read as a map into `T_x M`, a type synonym of `E'`.
  let ι : V →ₗ[ℝ] TangentSpace I' x := V.subtype
  have hι : LinearMap.range ι = V := Submodule.range_subtype V
  exact (InfinitesimalAction.fundamental I G I' M).apply_add_eq_zero_iff (L := ι)
    V.injective_subtype (by rw [hι]; exact hV)

variable (F) in
/-- **The tube map is a local diffeomorphism at `[1, 0]`** when `V` is a complement of the orbit
tangent space `𝔤 · x` in `T_x M`. Its differential there is onto, since its composite with the
differential of the projection `π : G × U → G ×_H U` is; and it is injective, since `dπ` is onto
and the composite vanishes only on `𝔤_x × 0`, which `dπ` kills
(`TauCeti.BalancedProduct.isLocalDiffeomorphAt_liftRightTranslation_mk_one`). Here `0` is any
point `z` of `U` that is `0` in `V`. -/
theorem isLocalDiffeomorphAt_tubeMap_mk_one [CompleteSpace E'] [IsManifold I' ∞ M] [T2Space M]
    [I'.Boundaryless] (hV : IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) V)
    (hz : (z : V) = 0) :
    letI := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) U I 𝓘(ℝ, V) F
    IsLocalDiffeomorphAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) I' ∞ U.tubeMap
      (Quotient.mk _ ((stabilizer G x).toRightTranslation 1, z)) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- The stabilizer fixes `z`, since its differentials fix `0`.
  have hfix : ∀ k : stabilizer G x, k • z = z := fun k ↦ by
    refine Subtype.ext (Subtype.ext ?_)
    rw [coe_smul, hz, ZeroMemClass.coe_zero]
    exact (mfderiv I' I' (fun y : M ↦ (k : G) • y) x).map_zero
  rw [tubeMap_def]
  refine BalancedProduct.isLocalDiffeomorphAt_liftRightTranslation_mk_one F isOpen_univ
    (mem_univ z) U.contMDiff_sliceMap.contMDiffOn hfix
    (U.surjective_mfderiv_tubeMap_mfderiv_quotientMk F hV.codisjoint.eq_top hz)
    fun ξ v hv ↦ ?_
  obtain ⟨hξ, rfl⟩ := (U.mfderiv_tubeMap_mfderiv_quotientMk_eq_zero_iff F hV.disjoint hz ξ v).1 hv
  exact ⟨TauCeti.Lie.mem_isotropy_fundamental_iff.1 hξ, rfl⟩

variable (F) in
/-- **The tube map is a local diffeomorphism near the orbit.** For a complement `V` of the orbit
tangent space `𝔤 · x` in `T_x M` and a slice domain `U` of `V` containing `0`, there is a smaller
slice domain `U'`, again containing `0`, such that the tube map of `U` is a local diffeomorphism at
every class `[g, v]` with `v ∈ U'`. Indeed it is one at `[1, 0]`
(`isLocalDiffeomorphAt_tubeMap_mk_one`), hence at `[1, v]` for `v` near `0`, and the set of such
`v` is invariant under the stabilizer because `[1, h • v] = h • [1, v]` and local diffeomorphy of
the equivariant tube map is `G`-invariant (`SymplecticGeometry.isLocalDiffeomorphAt_smul_iff`);
and Tau Ceti's
`TauCeti.BalancedProduct.isLocalDiffeomorphAt_liftRightTranslation_of_isLocalDiffeomorphAt_one`
then moves `[1, v]` to `[g, v] = g • [1, v]`. -/
theorem exists_sliceDomain_isLocalDiffeomorphAt_tubeMap [CompleteSpace E'] [IsManifold I' ∞ M]
    [T2Space M] [I'.Boundaryless]
    (hV : IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) V)
    (h0 : (0 : E') ∈ U.carrier) :
    letI := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) U I 𝓘(ℝ, V) F
    ∃ U' : SliceDomain e V, U'.carrier ⊆ U.carrier ∧ (0 : E') ∈ U'.carrier ∧
      ∀ (g : G) (z : U), ((z : V) : E') ∈ U'.carrier →
        IsLocalDiffeomorphAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) I' ∞ U.tubeMap
          (BalancedProduct.mk _ ((stabilizer G x).toRightTranslation g) z) := by
  let _ := BalancedProduct.rightTranslationChartedSpace (stabilizer G x) U I 𝓘(ℝ, V) F
  -- The points `z` of `U` at whose class `[1, z]` the tube map is a local diffeomorphism.
  let W : Set U := {z | IsLocalDiffeomorphAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) I' ∞
    U.tubeMap (BalancedProduct.mk _ ((stabilizer G x).toRightTranslation 1) z)}
  have hW : IsOpen W := by
    simp only [W, tubeMap_def]
    exact BalancedProduct.isOpen_setOfPred_isLocalDiffeomorphAt_liftRightTranslation_mk_one F
  have hinj : Injective fun z : U ↦ ((z : V) : E') :=
    Subtype.val_injective.comp Subtype.val_injective
  refine ⟨⟨(fun z : U ↦ ((z : V) : E')) '' W, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact (z : V).property
  · -- In `V`, this set is the image of the open subset `W` of the open set `U`.
    have h : ((↑) : V → E') ⁻¹' ((fun z : U ↦ ((z : V) : E')) '' W) = (↑) '' W := by
      ext v
      refine ⟨fun ⟨z, hz, hzv⟩ ↦ ⟨z, hz, Subtype.val_injective hzv⟩, ?_⟩
      rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    rw [h]
    exact U.toOpens.isOpen.isOpenMap_subtypeVal W hW
  · rintro _ ⟨z, -, rfl⟩
    exact U.coe_mem_target z
  · rintro g hg _ ⟨z, hz, rfl⟩
    have h : (⟨g, hg⟩ : stabilizer G x) • z ∈ W := by
      simp only [W, mem_ofPred_eq, tubeMap_def] at hz ⊢
      exact (BalancedProduct.isLocalDiffeomorphAt_liftRightTranslation_mk_one_smul_iff F _ z).2 hz
    have h' := mem_image_of_mem (fun z : U ↦ ((z : V) : E')) h
    rwa [U.coe_smul ⟨g, hg⟩ z] at h'
  · rintro _ ⟨z, -, rfl⟩
    exact U.coe_mem z
  · refine ⟨⟨0, U.mem_toOpens_iff.2 h0⟩, ?_, rfl⟩
    exact U.isLocalDiffeomorphAt_tubeMap_mk_one F hV rfl
  · rintro g z ⟨w, hw, hwz⟩
    obtain rfl := hinj hwz
    simp only [W, mem_ofPred_eq, tubeMap_def] at hw
    rw [tubeMap_def]
    exact BalancedProduct.isLocalDiffeomorphAt_liftRightTranslation_of_isLocalDiffeomorphAt_one hw g

end Differential

end SliceDomain

end LinearizingChart

end SymplecticGeometry

end
