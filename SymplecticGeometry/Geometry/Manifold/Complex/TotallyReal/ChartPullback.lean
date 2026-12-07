/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.LocalPullback
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pushforward
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# An almost complex structure read in the source of a partial diffeomorphism

Let `Ψ` be a smooth partial diffeomorphism from a manifold `N` into a manifold `M`, with source
`S`, and `J` a smooth almost complex structure on `M`. This file reads `J` on `S` in the forms in
which the construction of an integrable structure near a totally real disc, after
[CieliebakEliashberg2012], Proposition 8.12, uses it once everything has been moved into a chart
`Ψ` from `ℂⁿ`.

* As a field of linear maps of the tangent spaces of `N`: the field `Ψ⁻¹_* J`, Tau Ceti's
  `PartialDiffeomorph.pushforwardEndomorphism` of `J` by `Ψ.symm`. At each point `z` of `S`, the
  differential of `Ψ` carries it to `J`
  (`PartialDiffeomorph.mfderiv_apply_pushforwardEndomorphism_symm_apply`). When `N` is a normed
  space and `M` has no boundary, the field is smooth on `S`: it is the library's
  `TauCeti.SmoothAlmostComplexStructure.chartPushforward` of `J` along `Ψ.symm`
  (`TauCeti.SmoothAlmostComplexStructure.chartPushforward_toOpenPartialHomeomorph`), which is
  smooth on the target of `Ψ.symm`
  (`TauCeti.SmoothAlmostComplexStructure.contDiffOn_chartPushforward_toOpenPartialHomeomorph`).
* As a smooth almost complex structure on the open subspace `S`: the pullback of `J` along the
  local diffeomorphism `S → M` that `Ψ` restricts to (Tau Ceti's `localPullback`, along
  `Ψ.toDiffeomorphSourceTarget` followed by the inclusion of the target). It is the field above
  at every point (`localPullback_toDiffeomorphSourceTarget_apply`, in the namespace
  `TauCeti.SmoothAlmostComplexStructure` as the next two), and it is integrable on every open set
  of `S` that `Ψ` maps into an open set on which `J` is integrable
  (`isIntegrable_restrictOpen_localPullback_toDiffeomorphSourceTarget`, from the library's
  `IsIntegrable.localPullback_restrictOpen`).
* Through `Ψ` read as a partial diffeomorphism from the manifold `S` to `M`, Tau Ceti's
  `PartialDiffeomorph.subtypeRestr`, whose source is all of `S`
  (`PartialDiffeomorph.subtypeRestr_source_eq_univ`): its differential is that of `Ψ`
  (`PartialDiffeomorph.mfderiv_subtypeRestr_apply`), so it carries the pullback to `J` at every
  point (`mfderiv_subtypeRestr_apply_localPullback_toDiffeomorphSourceTarget`). This is the form
  that the step carrying a structure changed in the chart back to `M`,
  `TauCeti.SmoothAlmostComplexStructure.exists_eq_pushforward_of_isCompact`, takes.
* Maximal total reality moves through `Ψ`: a subspace `L` of the tangent space at `z` is maximal
  totally real for `Ψ⁻¹_* J` exactly when its image under the differential of `Ψ` is for `J` at
  `Ψ z` (`PartialDiffeomorph.isMaximalTotallyReal_pushforwardEndomorphism_symm_iff`, from Tau
  Ceti's `LinearEquiv.isMaximalTotallyReal_map_iff`). For `Ψ` from a normed space `G` and a
  continuous linear map `R` into `G`, such as the real points `Complex.piOfRealCLM` of `ℂⁿ`, the
  range of `R` is maximal totally real for `Ψ⁻¹_* J` at `R y` exactly when the tangent image of
  `Ψ ∘ R` at `y` is for `J`
  (`PartialDiffeomorph.isMaximalTotallyReal_pushforwardEndomorphism_symm_range_iff`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 8.12 and its proof.
-/

public section

open Set TopologicalSpace TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff

namespace PartialDiffeomorph

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]

/-- The restriction of a partial diffeomorphism `Φ` to an open set `U`, as a partial
diffeomorphism from `U`, has the differential of `Φ`. -/
theorem mfderiv_subtypeRestr_apply (Φ : PartialDiffeomorph IN I N M ∞) (U : Opens N)
    (hU : Nonempty U) (x : U) (v : TangentSpace IN x) :
    mfderiv IN I (Φ.subtypeRestr U hU) x v = mfderiv IN I Φ x v := by
  have h : ⇑(Φ.subtypeRestr U hU) = Φ ∘ Subtype.val := funext (Φ.subtypeRestr_apply U hU)
  rw [h]
  exact Manifold.mfderiv_comp_subtype_val_apply v

/-- The restriction of a partial diffeomorphism `Φ` to an open set inside its source is defined on
all of that set. -/
theorem subtypeRestr_source_eq_univ (Φ : PartialDiffeomorph IN I N M ∞) {U : Opens N}
    (hU : Nonempty U) (hUΦ : (U : Set N) ⊆ Φ.source) : (Φ.subtypeRestr U hU).source = univ := by
  rw [subtypeRestr_source, eq_univ_iff_forall]
  exact fun x ↦ hUΦ x.property

variable [IsManifold I ∞ M] (Ψ : PartialDiffeomorph IN I N M ∞)
  (J : SmoothAlmostComplexStructure I M)

/-- **The structure pushed forward by `Ψ⁻¹`, carried back by `Ψ`.** At each point `z` of the source
of a partial diffeomorphism `Ψ` from `N` to `M`, the differential of `Ψ` carries the field
`Ψ⁻¹_* J` at `z` to `J` at `Ψ z`. -/
theorem mfderiv_apply_pushforwardEndomorphism_symm_apply {z : N} (hz : z ∈ Ψ.source)
    (v : TangentSpace IN z) :
    mfderiv IN I Ψ z (Ψ.symm.pushforwardEndomorphism J z v) = J (Ψ z) (mfderiv IN I Ψ z v) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- Apply the differential of `Ψ⁻¹` at `Ψ z`, which is injective.
  apply (Ψ.symm.isInvertible_mfderiv hn (Ψ.map_source hz)).injective
  rw [Ψ.mfderiv_symm_apply_mfderiv_apply hn hz, pushforwardEndomorphism_apply]
  -- `Ψ.symm.symm` is `Ψ` by definition.
  rfl

/-- **Maximal total reality moves through a partial diffeomorphism.** At a point `z` of the source
of `Ψ`, a subspace `L` of the tangent space is maximal totally real for `Ψ⁻¹_* J` exactly when
its image under the differential of `Ψ` is maximal totally real for `J` at `Ψ z`. -/
theorem isMaximalTotallyReal_pushforwardEndomorphism_symm_iff {z : N} (hz : z ∈ Ψ.source)
    (L : Submodule ℝ (TangentSpace IN z)) :
    IsMaximalTotallyReal (Ψ.symm.pushforwardEndomorphism J z).toLinearMap L ↔
      IsMaximalTotallyReal (J.toEndomorphism (Ψ z)).toLinearMap
        (L.map (mfderiv IN I Ψ z).toLinearMap) := by
  obtain ⟨e, he⟩ := Ψ.isInvertible_mfderiv (by simp) hz
  rw [← he]
  refine (e.toLinearEquiv.isMaximalTotallyReal_map_iff (LinearMap.ext fun v ↦ ?_)).symm
  have h := Ψ.mfderiv_apply_pushforwardEndomorphism_symm_apply J hz v
  rw [← he] at h
  exact h.symm

/-- **Total reality of a linear slice, moved through a partial diffeomorphism.** Let `Ψ` be a
partial diffeomorphism from a normed space `G` into `M`, `R : F → G` a continuous linear map and
`y` a point with `R y` in the source of `Ψ`. The range of `R` is maximal totally real for
`Ψ⁻¹_* J` at `R y` exactly when the tangent image of `Ψ ∘ R` at `y` is maximal totally real for
`J` at `Ψ (R y)`. For `G = ℂⁿ` and the real points `R = Complex.piOfRealCLM`, this compares the
real subspace for the structure read in the chart with the image of the real points in `M`. -/
theorem isMaximalTotallyReal_pushforwardEndomorphism_symm_range_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Ψ : PartialDiffeomorph 𝓘(ℝ, G) I G M ∞)
    (R : F →L[ℝ] G) {y : F} (hy : R y ∈ Ψ.source) :
    IsMaximalTotallyReal (Ψ.symm.pushforwardEndomorphism J (R y)).toLinearMap
        (LinearMap.range R.toLinearMap) ↔
      IsMaximalTotallyReal (J.toEndomorphism (Ψ (R y))).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, F) I (Ψ ∘ R) y).toLinearMap) := by
  have h : LinearMap.range (mfderiv 𝓘(ℝ, F) I (Ψ ∘ R) y).toLinearMap =
      (LinearMap.range R.toLinearMap).map (mfderiv 𝓘(ℝ, G) I Ψ (R y)).toLinearMap := by
    rw [mfderiv_comp_continuousLinearMap R (Ψ.mdifferentiableAt (by simp) hy)]
    exact LinearMap.range_comp _ _
  rw [h]
  exact Ψ.isMaximalTotallyReal_pushforwardEndomorphism_symm_iff J hy _

end PartialDiffeomorph

namespace TauCeti.SmoothAlmostComplexStructure

variable {EN HN N E H M : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [FiniteDimensional ℝ EN] [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (Ψ : PartialDiffeomorph IN I N M ∞) (J : SmoothAlmostComplexStructure I M)

/-- **The pullback of `J` to the source of `Ψ` is the field `Ψ⁻¹_* J`.** The pullback of `J` along
`Ψ`, read as the diffeomorphism from its source onto its target followed by the inclusion of the
target, is at each point of the source the field that `Ψ⁻¹` pushes `J` forward to. -/
theorem localPullback_toDiffeomorphSourceTarget_apply
    (z : (⟨Ψ.source, Ψ.open_source⟩ : Opens N)) (v : TangentSpace IN z) :
    localPullback Ψ.toDiffeomorphSourceTarget.isLocalDiffeomorph_subtypeVal_comp J z v =
      Ψ.symm.pushforwardEndomorphism J z v := by
  apply (Ψ.isInvertible_mfderiv (by simp) z.property).injective
  exact (mfderiv_apply_localPullback_subtypeVal_comp Ψ.toDiffeomorphSourceTarget
    (fun x ↦ (Ψ.toDiffeomorphSourceTarget_apply_coe x).symm) J z v).trans
    (Ψ.mfderiv_apply_pushforwardEndomorphism_symm_apply J z.property v).symm

/-- **`Ψ`, defined on its source, carries the pullback to `J`.** Read as a partial diffeomorphism
from its source `S`, defined on all of `S` (`PartialDiffeomorph.subtypeRestr_source_eq_univ`), `Ψ`
has at every point a differential that carries the pullback of `J` to `S` to `J`. -/
theorem mfderiv_subtypeRestr_apply_localPullback_toDiffeomorphSourceTarget
    (hS : Nonempty (⟨Ψ.source, Ψ.open_source⟩ : Opens N))
    (z : (⟨Ψ.source, Ψ.open_source⟩ : Opens N)) (v : TangentSpace IN z) :
    mfderiv IN I (Ψ.subtypeRestr _ hS) z
        (localPullback Ψ.toDiffeomorphSourceTarget.isLocalDiffeomorph_subtypeVal_comp J z v) =
      J (Ψ.subtypeRestr _ hS z) (mfderiv IN I (Ψ.subtypeRestr _ hS) z v) := by
  rw [Ψ.mfderiv_subtypeRestr_apply, Ψ.mfderiv_subtypeRestr_apply,
    localPullback_toDiffeomorphSourceTarget_apply, Ψ.subtypeRestr_apply]
  exact Ψ.mfderiv_apply_pushforwardEndomorphism_symm_apply J z.property v

/-- **The pullback to the source of `Ψ` is integrable over the integrable region.** If `J` is
integrable on an open set `U₀` of `M`, then the pullback of `J` to the source of `Ψ` is integrable
on every open set of the source that `Ψ` maps into `U₀`. -/
theorem isIntegrable_restrictOpen_localPullback_toDiffeomorphSourceTarget {U₀ : Opens M}
    (hJ : (J.restrictOpen U₀).IsIntegrable) {O : Opens (⟨Ψ.source, Ψ.open_source⟩ : Opens N)}
    (hO : ∀ z ∈ O, Ψ z ∈ U₀) :
    ((localPullback Ψ.toDiffeomorphSourceTarget.isLocalDiffeomorph_subtypeVal_comp J).restrictOpen
      O).IsIntegrable :=
  (hJ.localPullback_restrictOpen _).restrictOpen_of_le fun z hz ↦ by
    rw [Opens.mem_comap, ContinuousMap.coe_mk, Ψ.toDiffeomorphSourceTarget_apply_coe]
    exact hO z hz

end TauCeti.SmoothAlmostComplexStructure

end
