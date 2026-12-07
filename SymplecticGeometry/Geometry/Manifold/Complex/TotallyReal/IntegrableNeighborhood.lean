/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.CayleyCutoff
public import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.FirstOrderExtension
import SymplecticGeometry.Analysis.Calculus.FDeriv.LineMap
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.RealPoints
import SymplecticGeometry.LinearAlgebra.Complex.Finrank
import SymplecticGeometry.LinearAlgebra.TotallyReal.Finrank
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Tames
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import TauCeti.Analysis.Normed.Module.TotallyReal
import TauCeti.Data.Set.Function
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.MetricSpace.HausdorffDistance
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Topology.OpenPartialHomeomorph.Compact
import SymplecticGeometry.Topology.OpenPartialHomeomorph.Thickening
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.ShiftRealPoints
import SymplecticGeometry.Analysis.Normed.Operator.ArrowCongr

/-!
# The integrable structure near a totally real disc, in a chart

This file works in `ι → ℂ`, whose real points are the image of the inclusion
`Complex.piOfRealCLM ι : (ι → ℝ) →L[ℝ] ι → ℂ`, `x ↦ (x i : ℂ)ᵢ`. It is the local part of
the construction, after [CieliebakEliashberg2012], Proposition 8.12, of an integrable complex
structure near a totally real disc that agrees with a given one where that one is integrable.

The first step interpolates, by a cutoff `c : (ι → ℝ) → ℝ` with values in `[0, 1]`, between the
inclusion of the real points and a map `φ` (a real analytic parametrization, in the
construction): the map `y ↦ AffineMap.lineMap (y i : ℂ)ᵢ (φ y) (c y)`, which is `φ` where
`c = 1` and the inclusion where `c = 0` (`AffineMap.lineMap_apply_one`,
`AffineMap.lineMap_apply_zero`). Its differentiability and its `C¹` distance to the inclusion are
the case `f = Complex.piOfRealCLM ι` of the general results
`DifferentiableAt.lineMap_of_mem_tsupport`,
`SymplecticGeometry.norm_lineMap_sub_le_of_mem_tsupport` and
`SymplecticGeometry.norm_fderiv_lineMap_sub_le_of_mem_tsupport`: where `φ` is `C¹`-close to the
inclusion on the closed support of `c`, so is the interpolated map, everywhere, with a loss of a
factor `1 + L`, `L` a bound on the derivative of `c`.

This file proves the next step: any map that is `C¹`-close enough to the inclusion on a
neighbourhood of a compact set `B` is injective on `B` and has maximal totally real tangent
images for a field of linear maps `J` that is continuous at the real points of `B` and for which
those real points are maximal totally real; how close depends only on `J` and `B`.

Applied to the interpolated map, this gives an `ε > 0`, fixed by `J`, `B` and the bound `L`
before `φ` is chosen, such that whenever `φ` is within `δ < ε` of the inclusion in value and
derivative on the closed support of `c`, the interpolated map is injective and maximal totally
real along `B`, within `δ` of the inclusion in value and within `(1 + L) * δ` in derivative.
When `φ` is smooth near the support of the cutoff and the cutoff is smooth, the interpolated map
is smooth everywhere, its derivative is injective (it is within `(1 + L) * δ < 1` of an
isometry), and it takes its values near the real points; so, with `ε` still fixed before `φ`,
it meets the hypotheses of the blended chart below for every holomorphic `Φ₁` that equals `φ` at
the real points of an open set on which the cutoff is `1`.

Finally, it gives the structure that a chart carries over from its model. Let `G` be a partial
diffeomorphism from `V × V`, with its standard structure `(v, w) ↦ (-w, v)` (Tau Ceti's
`AlmostComplexStructure.product`), into `W`, and let `S` be a nonempty open set of `W` with a
structure `J₁`. Read with values in `S`, as the inverse `(G.symm.subtypeRestr S hS).symm` of Tau
Ceti's restriction `PartialDiffeomorph.subtypeRestr` of `G⁻¹` to `S`, `G` pushes the standard
structure forward to Tau Ceti's field `PartialDiffeomorph.pushforwardEndomorphism`, defined on all
of `S`. On the points of `S` in the target of `G` this field is smooth (Tau Ceti's
`PartialDiffeomorph.contMDiffOn_pushforwardEndomorphism`) and integrable
(`PartialDiffeomorph.exists_isIntegrable_eq_pushforwardEndomorphism`). It is `J₁` at
the image of each point at which the differential of `G` is complex linear for `J₁` (Tau Ceti's
`PartialDiffeomorph.eq_pushforwardEndomorphism_of_mfderiv_apply`, with the differential of the
restriction from Tau Ceti's `OpenPartialHomeomorph.mfderiv_subtypeRestr_symm_apply`). Since
tameness by a smooth two-form of a continuous field is an open condition
(`TauCeti.SmoothTwoForm.isOpen_setOf_forall_eval₂_pos`), a two-form on `S` that tames `J₁`, such
as one compatible with it from `TauCeti.SmoothAlmostComplexStructure.exists_compatible`, also
tames this field on an open set of the target of `G` around those points.

The last step joins `J₁` to this field across a thin shell. Extended by `J₁` off the target of
`G`, the field is `SymplecticGeometry.pushforwardProductPiecewise`, written `J_G`. Given a smooth
two-form `σ` compatible with `J₁` that tames `J_G` on an open set `T` of the target, and a smooth
weight `κ : S → [0, 1]` with compact support in `T`, the new structure `J₁'` is the library's
Cayley cut-off `TauCeti.SmoothTwoForm.Compatible.cayleyCutoff` from `J₁` towards `J_G` with
weight `κ`. Let `P` be a closed set of `V` such that `G` is holomorphic for `J₁` at the points of
its source whose first coordinate is outside `P`, and let `Z₁` be the set of points of
`tsupport κ` of the form `G p` with `p.1 ∈ P`. Then `Z₁` is compact
(`OpenPartialHomeomorph.isCompact_inter_image_source_inter`), `J₁' = J₁` off `Z₁`
(`TauCeti.SmoothTwoForm.Compatible.almostComplexStructureAt_cayleyCutoff_of_eq`, the target being
`J₁` there), and `J₁'` is integrable on `interior {κ = 1}`, where it is `J_G`, the pushforward
of a constant structure
(`isIntegrable_restrictOpen_of_eq_pushforwardEndomorphism_constSmooth`, in
`TauCeti.SmoothAlmostComplexStructure`),
and on `U \ Z₁` for every open `U` on which `J₁` is integrable, where it is `J₁`; the two
combine by `TauCeti.SmoothAlmostComplexStructure.isIntegrable_restrictOpen_sup`.

Last, a disc `ρ : V → W` that is maximal totally real for `J₁` stays so for `J₁'`. Over `P`
the weight is `1` near `ρ x = G (x, 0)`, so `J₁' = J_G` there, and the differential of `G`
carries the first factor `V × {0}`, maximal totally real for the standard structure (Tau Ceti's
`TauCeti.Submodule.isMaximalTotallyReal_prod_top_bot_skewSwap`), to the image of `dρ`. Off `P`
the point `ρ x` is not in `Z₁`: where `ρ x = G (x, 0)`, because `G` is injective on its
source; elsewhere, because the support of the weight is taken away from the compact image under
`ρ` of the rest of the disc, which misses the image of the compact set where the weight is `1`
since `ρ` is injective. There `J₁' = J₁`.
At `ρ x` itself `J₁'` is `J`: over `P`, since `J_G` agrees there with `J` because `dG` at
`(x, 0)` is complex linear for `J`; off `P`, since `J₁' = J₁` there.

The disc is then moved back onto the real points. Let `h` be a diffeomorphism of `ι → ℂ`, such
as `SymplecticGeometry.shiftRealPoints ρ μ`, that is the identity off a compact set `C ⊆ S` and
sends `re x` to `ρ x`. An injective map that fixes every point off `C` maps `S` onto itself
(Tau Ceti's `Function.Injective.apply_mem_iff_of_eq_self`), so `h` restricts to a diffeomorphism
`h_S` of `S` (Tau Ceti's `Diffeomorph.subtype`), whose differential is that of `h`
(`TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq`). So the real subspace at `re x` is
maximal totally real for `h_S^* J` exactly when the image of the derivative of `h ∘ re` at `x` is
for `J` at `h (re x)`
(`SymplecticGeometry.isMaximalTotallyReal_pullback_subtype_range_piOfRealCLM_iff`). The pullback
`h_S^* J₁'` is
integrable on `h_S⁻¹ O₁` (`IsIntegrable.pullback_restrictOpen_of_mapsTo`, in
`TauCeti.SmoothAlmostComplexStructure`),
agrees with `J₁` off the compact set `h_S⁻¹ Z₁ ∪ C`
(`TauCeti.SmoothAlmostComplexStructure.pullback_apply_eq_of_notMem`), and makes the real subspace
maximal totally real at `re x`, since the differential of `h` carries it onto the image of `dρ`
(`TauCeti.SmoothAlmostComplexStructure.isMaximalTotallyReal_pullback_iff`).

The last theorem puts these steps together. Its `ε` is the least of the `ε` of the interpolated
disc and its chart, of a fraction of the `ε` of
`SymplecticGeometry.exists_pos_forall_exists_diffeomorph_coe_eq_shiftRealPoints` (the derivative
of `ρ - re` is only bounded by `(1 + L) * δ`), and of radii that keep the disc, which is within
`δ` of the inclusion, inside `S`, inside the integrable region off `P`, and inside the given
open set `O` along `K`. The shift `h = shiftRealPoints ρ μ` is the identity off the compact set
of points whose real part lies in the closed support of `ρ - re`, inside that of the cut-off,
and whose imaginary part lies in the closed support of `μ`; so the set off which the final
structure is `J₁` lies in `O`. Last, at a real point `re x` the final structure is the conjugate
`A⁻¹ ∘ J (ρ x) ∘ A` of `J` by the derivative `A` of `h` there
(`SymplecticGeometry.fderiv_apply_pullback_subtype_apply`, with the derivative of `h_S` from
`SymplecticGeometry.mfderiv_subtype_apply_eq_fderiv`), since `J₁'` is `J` at `ρ x`. Here `ρ x`
is within `δ` of `re x`, and `A` within `M * (1 + L) * δ + M' * δ` of the identity
(`SymplecticGeometry.norm_fderiv_shiftRealPoints_sub_id_le`), `M` and `M'` bounding `μ` and its
derivative. So one more term of the `min`, small against the uniform margin of
`IsCompact.exists_pos_forall_symm_comp_comp_mem` for `J` along the real points of `X`, makes the
final structure as close to `J` there as a given neighbourhood `𝒯` of its graph asks.

## Main results

* `SymplecticGeometry.exists_pos_injOn_and_isMaximalTotallyReal_of_near_piOfRealCLM`: maps
  `C¹`-close to the inclusion of the real points are injective and maximal totally real. The
  injectivity is `SymplecticGeometry.injOn_of_hasFDerivAt_of_norm_sub_ofReal_le`, the total
  reality Tau Ceti's `TauCeti.exists_pos_isMaximalTotallyReal_range_of_continuousOn`, which
  perturbs the subspace and the linear structure together.
* `SymplecticGeometry.exists_pos_forall_lineMap_piOfRealCLM_injOn_and_isMaximalTotallyReal`:
  the same for the interpolated map, with `ε` chosen before `φ` and the `C¹` distance of the
  interpolated map to the inclusion bounded by that of `φ`.
* `SymplecticGeometry.contMDiffOn_pushforwardEndomorphism_subtypeRestr_symm_product` and
  `SymplecticGeometry.exists_isIntegrable_eq_pushforwardEndomorphism_subtypeRestr_symm_product`:
  the pushforward of the standard structure by `G`, on `S`, is smooth and integrable on the
  target of `G`.
* `SymplecticGeometry.pushforwardEndomorphism_subtypeRestr_symm_product_apply_of_fderiv`: it is
  `J₁` where `G` is holomorphic for `J₁`.
* `exists_isOpen_forall_eval₂_pos_pushforwardEndomorphism_subtypeRestr_symm_product`, in
  `SymplecticGeometry`:
  a two-form taming `J₁` tames it on an open set containing the points where `G` is holomorphic
  for `J₁`.
* `SymplecticGeometry.pushforwardProductPiecewise`: the field `J_G`, with
  `SymplecticGeometry.contMDiffOn_pushforwardProductPiecewise` and
  `SymplecticGeometry.tames_pushforwardProductPiecewise`, which give the hypotheses of the Cayley
  cut-off.
* `almostComplexStructureAt_cayleyCutoff_pushforwardProductPiecewise_of_notMem`, in
  `SymplecticGeometry`:
  `J₁' = J₁` off `Z₁`.
* `SymplecticGeometry.isIntegrable_restrictOpen_cayleyCutoff_pushforwardProductPiecewise`:
  `J₁'` is integrable on every open set inside `interior {κ = 1} ∪ (U \ Z₁)`.
* `SymplecticGeometry.isMaximalTotallyReal_pushforwardProductPiecewise_range_fderiv_comp_inl`:
  the image of `V × {0}` under `dG` is maximal totally real for `J_G`.
* `exists_partialDiffeomorph_adaptedNormalBlend_comp_piEquivRealProdCLM_symm`, in
  `SymplecticGeometry`: for a disc `ρ` from `ι → ℝ` and a map `Φ₁` holomorphic for `J` that
  equals `ρ` at the real points over the support of the cut-off, the chart `G` of
  `SymplecticGeometry.exists_partialDiffeomorph_adaptedNormalBlend_of_holomorphicOn` with the
  properties that the next result asks of it.
* `exists_pos_forall_lineMap_piOfRealCLM_exists_partialDiffeomorph_adaptedNormalBlend`, in
  `SymplecticGeometry`: an `ε > 0`, fixed before the data `φ` and `Φ₁`, such that the
  interpolated disc of every `φ` that is `C¹`-close within `ε` to the inclusion is smooth,
  injective and maximal totally real along `B`, and has the blended chart of the previous result
  for every holomorphic `Φ₁` equal to `φ` at the real points where the cutoff is `1`.
* `SymplecticGeometry.exists_tames_isIntegrable_isMaximalTotallyReal_range`: a structure
  `J₁'` tamed by `σ`, equal to `J₁` off a compact set `Z₁` inside a given neighbourhood of the
  image of the compact set over `P`, integrable near the disc and off `Z₁` where `J₁` is, for
  which the disc is maximal totally real, and equal to `J` at the points of the disc.
* `SymplecticGeometry.exists_isIntegrable_isMaximalTotallyReal_range_piOfRealCLM_pullback`: its
  pullback by a diffeomorphism that is the identity off a compact subset of `S` and sends the real
  points onto the disc, integrable on the preimage, equal to `J₁` off a compact set, and for
  which the real points are maximal totally real.
* `exists_pos_forall_exists_isIntegrable_isMaximalTotallyReal_range_piOfRealCLM`, in
  `SymplecticGeometry`: the previous steps together. There is `ε > 0`, fixed before the data
  `φ` and `Φ₁`, such that each `φ` within `ε` of the inclusion and each holomorphic `Φ₁` equal
  to it at the real points of `A` give a structure integrable near the real points of `X`,
  for which they are maximal totally real, equal to `J₁` off a compact set inside `O`, and
  whose value at each real point `re x` of `X` lies, paired with `re x`, in a given
  neighbourhood `𝒯` of `(re x, J (re x))`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 8.
-/

public section

open Set Metric Function Filter Topology TauCeti

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]

/-- **Maps near the real points are injective and maximal totally real.** Let `B ⊆ ι → ℝ` be
compact and `U` an open neighbourhood of `B`, and let `J` be a field of real linear maps of
`ι → ℂ`, continuous at the real points `(x i : ℂ)ᵢ` of `B`, for which the real points
`Complex.piOfRealCLM ι` span a maximal totally real subspace there. Then there is `ε > 0`
such that every map `ρ : (ι → ℝ) → ι → ℂ` with derivative `ρ'` on `U` within `ε` of the
inclusion of the real points, and with values on `B` within `ε` of it, is injective on `B` and
has at each `x ∈ B` a tangent image `ρ' x` that is maximal totally real for `J (ρ x)`. -/
theorem exists_pos_injOn_and_isMaximalTotallyReal_of_near_piOfRealCLM
    {J : (ι → ℂ) → (ι → ℂ) →L[ℝ] ι → ℂ} {B U : Set (ι → ℝ)} (hB : IsCompact B)
    (hU : IsOpen U) (hBU : B ⊆ U) (hJc : ∀ x ∈ B, ContinuousAt J (Complex.piOfRealCLM ι x))
    (hJ : ∀ x ∈ B, IsMaximalTotallyReal (J (Complex.piOfRealCLM ι x)).toLinearMap
      (LinearMap.range (Complex.piOfRealCLM ι).toLinearMap)) :
    ∃ ε > 0, ∀ (ρ : (ι → ℝ) → ι → ℂ) (ρ' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℂ),
      (∀ x ∈ U, HasFDerivAt ρ (ρ' x) x) → (∀ x ∈ U, ‖ρ' x - Complex.piOfRealCLM ι‖ < ε) →
      (∀ x ∈ B, ‖ρ x - Complex.piOfRealCLM ι x‖ < ε) →
      InjOn ρ B ∧ ∀ x ∈ B, IsMaximalTotallyReal (J (ρ x)).toLinearMap
        (LinearMap.range (ρ' x).toLinearMap) := by
  set A := Complex.piOfRealCLM ι
  have hA : Injective A := Complex.piOfRealCLM_injective
  have hJA : ∀ x ∈ B, Injective ((J (A x)).comp A) := fun x hx ↦
    (hJ x hx).injective_comp_of_two_mul_finrank_eq hA
      (by simp [Module.finrank_fintype_fun_eq_card])
  -- The radius of the linear stability theorem along the real points of `B`.
  obtain ⟨ε₁, hε₁, hrad⟩ := exists_pos_isMaximalTotallyReal_range_of_continuousOn hB
    (continuousOn_const (c := A))
    (fun x hx ↦ ((hJc x hx).comp A.continuous.continuousAt).continuousWithinAt)
    (fun _ _ ↦ hA) hJA hJ
  -- A radius `η` on the values that keeps `J` within `ε₁` of its values at the real points.
  obtain ⟨η, hη, hJη⟩ := Metric.mem_uniformity_dist.1
    ((hB.image A.continuous).uniformContinuousAt_of_continuousAt J
      (by rintro _ ⟨x, hx, rfl⟩; exact hJc x hx) (Metric.dist_mem_uniformity hε₁))
  -- A thickening of `B` inside `U`, for the injectivity.
  obtain ⟨δ, hδ, hδU⟩ := hB.exists_thickening_subset_open hU hBU
  refine ⟨min (min (δ / 2) (1 / 2)) (min η ε₁), by positivity, fun ρ ρ' hρ hρ' hρB ↦ ⟨?_, ?_⟩⟩
  · refine injOn_of_hasFDerivAt_of_norm_sub_ofReal_le (fun x hx ↦ hρ x (hδU hx))
      (fun x hx ↦ ((hρ' x (hδU hx)).trans_le ?_).le) (fun x hx ↦ ?_)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (hρB x hx).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · intro x hx
    refine hrad x hx (ρ' x) (J (ρ x)) ((hρ' x (hBU hx)).trans_le ?_) ?_
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [← dist_eq_norm, dist_comm]
      refine hJη ?_ (mem_image_of_mem A hx)
      rw [dist_eq_norm, norm_sub_rev]
      exact (hρB x hx).trans_le ((min_le_right _ _).trans (min_le_left _ _))

/-- **The interpolated disc near the real points.** Let `B ⊆ ι → ℝ` be compact and `J` a field
of real linear maps of `ι → ℂ`, continuous at the real points of `B`, for which the real points
span a maximal totally real subspace there. Let `c : (ι → ℝ) → ℝ` be differentiable, with values
in `[0, 1]` and derivative of norm at most `L`. Then there is `ε > 0` such that, for every
`0 ≤ δ < ε` and every map `φ` that is differentiable at each point `x` of the closed support of
`c`, with value within `δ` of `(x i : ℂ)ᵢ` and derivative within `δ` of the inclusion
`Complex.piOfRealCLM ι` there, the interpolated map
`ρ x = AffineMap.lineMap (Complex.piOfRealCLM ι x) (φ x) (c x)` is injective on `B`, has at each
`x ∈ B` a tangent image maximal totally real for `J (ρ x)`, and satisfies, at every `x`,
`‖ρ x - (x i : ℂ)ᵢ‖ ≤ δ` and `‖fderiv ℝ (fun y ↦ ρ y - (y i : ℂ)ᵢ) x‖ ≤ (1 + L) * δ`. -/
theorem exists_pos_forall_lineMap_piOfRealCLM_injOn_and_isMaximalTotallyReal
    {J : (ι → ℂ) → (ι → ℂ) →L[ℝ] ι → ℂ} {B : Set (ι → ℝ)} (hB : IsCompact B)
    (hJc : ∀ x ∈ B, ContinuousAt J (Complex.piOfRealCLM ι x))
    (hJ : ∀ x ∈ B, IsMaximalTotallyReal (J (Complex.piOfRealCLM ι x)).toLinearMap
      (LinearMap.range (Complex.piOfRealCLM ι).toLinearMap))
    {c : (ι → ℝ) → ℝ} {L : ℝ} (hc : Differentiable ℝ c) (hc₀ : ∀ x, 0 ≤ c x)
    (hc₁ : ∀ x, c x ≤ 1) (hL : ∀ x, ‖fderiv ℝ c x‖ ≤ L) :
    ∃ ε > 0, ∀ (φ : (ι → ℝ) → ι → ℂ) (δ : ℝ), 0 ≤ δ → δ < ε →
      (∀ x ∈ tsupport c, DifferentiableAt ℝ φ x ∧
        ‖fderiv ℝ φ x - Complex.piOfRealCLM ι‖ ≤ δ ∧ ‖φ x - Complex.piOfRealCLM ι x‖ ≤ δ) →
      InjOn (fun x ↦ AffineMap.lineMap (Complex.piOfRealCLM ι x) (φ x) (c x)) B ∧
      (∀ x ∈ B, IsMaximalTotallyReal
        (J (AffineMap.lineMap (Complex.piOfRealCLM ι x) (φ x) (c x))).toLinearMap
        (LinearMap.range (fderiv ℝ (fun y ↦
          AffineMap.lineMap (Complex.piOfRealCLM ι y) (φ y) (c y)) x).toLinearMap)) ∧
      (∀ x, ‖AffineMap.lineMap (Complex.piOfRealCLM ι x) (φ x) (c x) -
        Complex.piOfRealCLM ι x‖ ≤ δ) ∧
      ∀ x, ‖fderiv ℝ (fun y ↦ AffineMap.lineMap (Complex.piOfRealCLM ι y) (φ y) (c y) -
        Complex.piOfRealCLM ι y) x‖ ≤ (1 + L) * δ := by
  set A := Complex.piOfRealCLM ι
  obtain ⟨ε₁, hε₁, hρ⟩ := exists_pos_injOn_and_isMaximalTotallyReal_of_near_piOfRealCLM hB
    isOpen_univ (subset_univ B) hJc hJ
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨ε₁ / (1 + L), by positivity, fun φ δ hδ hδε hφ ↦ ?_⟩
  set ρ := fun y ↦ AffineMap.lineMap (A y) (φ y) (c y)
  have hlt : (1 + L) * δ < ε₁ := by
    rw [lt_div_iff₀ (by positivity)] at hδε
    linarith
  have hρd (x : ι → ℝ) : DifferentiableAt ℝ ρ x :=
    A.differentiableAt.lineMap_of_mem_tsupport (fun hx ↦ (hφ x hx).1) (hc x)
  have hρ' (x : ι → ℝ) : ‖fderiv ℝ ρ x - A‖ ≤ (1 + L) * δ :=
    norm_fderiv_lineMap_sub_le_of_mem_tsupport hδ A.hasFDerivAt (hc x) (hc₀ x) (hc₁ x) (hL x)
      (hφ x)
  have hρv (x : ι → ℝ) : ‖ρ x - A x‖ ≤ δ :=
    norm_lineMap_sub_le_of_mem_tsupport hδ (hc₀ x) (hc₁ x) fun hx ↦ (hφ x hx).2.2
  obtain ⟨hinj, hmax⟩ := hρ ρ (fderiv ℝ ρ) (fun x _ ↦ (hρd x).hasFDerivAt)
    (fun x _ ↦ (hρ' x).trans_lt hlt) (fun x _ ↦ (hρv x).trans_lt (by nlinarith))
  refine ⟨hinj, hmax, hρv, fun x ↦ ?_⟩
  rw [fderiv_fun_sub (hρd x) A.differentiableAt, A.fderiv]
  exact hρ' x

/-! ### The pushforward of the standard structure by a chart into an open set -/

section Pushforward

open scoped Manifold ContDiff
open Bundle TopologicalSpace

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (G : PartialDiffeomorph 𝓘(ℝ, V × V) 𝓘(ℝ, W) (V × V) W ∞) (S : Opens W) (hS : Nonempty S)

/-- **The pushforward of the standard structure is smooth where it is meaningful.** Read with
values in an open set `S`, as the inverse of the restriction of `G⁻¹` to `S`, a partial
diffeomorphism `G` from `V × V` pushes the standard structure `(v, w) ↦ (-w, v)` forward to a
field on all of `S` that is smooth, as a section of the tangent endomorphism bundle of `S`, on the
points of `S` in the target of `G`. -/
theorem contMDiffOn_pushforwardEndomorphism_subtypeRestr_symm_product :
    ContMDiffOn 𝓘(ℝ, W) (𝓘(ℝ, W).prod 𝓘(ℝ, W →L[ℝ] W)) ∞
      (fun y : S ↦ TotalSpace.mk' (W →L[ℝ] W)
        (E := fun y : S ↦ TangentSpace 𝓘(ℝ, W) y →L[ℝ] TangentSpace 𝓘(ℝ, W) y) y
        ((G.symm.subtypeRestr S hS).symm.pushforwardEndomorphism
          (AlmostComplexStructure.product V).constSmooth y))
      (Subtype.val ⁻¹' G.target) := by
  have h : (G.symm.subtypeRestr S hS).symm.target = Subtype.val ⁻¹' G.target := by simp
  rw [← h]
  exact (G.symm.subtypeRestr S hS).symm.contMDiffOn_pushforwardEndomorphism _

/-- **The pushforward of the standard structure is integrable on the target.** On the open set of
the points of `S` in the target of `G`, the field that `G` pushes forward from the standard
structure `(v, w) ↦ (-w, v)` of `V × V` is, read on the tangent spaces of that open set, an
integrable smooth almost complex structure. -/
theorem exists_isIntegrable_eq_pushforwardEndomorphism_subtypeRestr_symm_product :
    ∃ K : SmoothAlmostComplexStructure 𝓘(ℝ, W)
        (Opens.mk (G.symm.subtypeRestr S hS).symm.target
          (G.symm.subtypeRestr S hS).symm.open_target),
      K.IsIntegrable ∧ ∀ x v, K x v = (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, W)) x).symm
        ((G.symm.subtypeRestr S hS).symm.pushforwardEndomorphism
          (AlmostComplexStructure.product V).constSmooth x
          (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, W)) x v)) :=
  (G.symm.subtypeRestr S hS).symm.exists_isIntegrable_eq_pushforwardEndomorphism
    (AlmostComplexStructure.isIntegrable_constSmooth _)

omit [FiniteDimensional ℝ W] in
/-- **`G` carries the standard structure to its pushforward.** At the image `G p` of a point `p`
of the source of `G` with `G p ∈ S`, the field that `G`, read with values in `S`, pushes forward
from the standard structure `(v, w) ↦ (-w, v)` of `V × V` sends `dG_p u` to `dG_p (-u.2, u.1)`. -/
theorem pushforwardEndomorphism_subtypeRestr_symm_product_fderiv_apply {p : V × V}
    (hp : p ∈ G.source) (hpS : G p ∈ S) (u : V × V) :
    (G.symm.subtypeRestr S hS).symm.pushforwardEndomorphism
        (AlmostComplexStructure.product V).constSmooth ⟨G p, hpS⟩ (fderiv ℝ G p u) =
      fderiv ℝ G p (AlmostComplexStructure.product V u) := by
  set Φ := (G.symm.subtypeRestr S hS).symm
  have hsrc : p ∈ Φ.source := by simpa [Φ] using ⟨hp, hpS⟩
  have htgt : p ∈ (G.symm.toOpenPartialHomeomorph.subtypeRestr hS).target := by
    rw [← PartialDiffeomorph.subtypeRestr_toOpenPartialHomeomorph,
      PartialDiffeomorph.toOpenPartialHomeomorph_target, PartialDiffeomorph.subtypeRestr_target]
    simpa using ⟨hp, hpS⟩
  have hpt : Φ p = ⟨G p, hpS⟩ :=
    Subtype.ext ((G.symm.coe_subtypeRestr_symm_apply S hS (by simpa using ⟨hp, hpS⟩)).trans
      (by simp))
  have hmf (u : TangentSpace 𝓘(ℝ, V × V) p) :
      mfderiv 𝓘(ℝ, V × V) 𝓘(ℝ, W) Φ p u = fderiv ℝ G p u := by
    have h := G.symm.toOpenPartialHomeomorph.mfderiv_subtypeRestr_symm_apply
      (I := 𝓘(ℝ, W)) (J := 𝓘(ℝ, V × V)) hS htgt u
    have hGG : (G.symm.toOpenPartialHomeomorph.symm : V × V → W) = G := by simp
    rw [← PartialDiffeomorph.subtypeRestr_toOpenPartialHomeomorph, hGG] at h
    exact h.trans ((mvfderiv_apply_eq_mfderiv_apply (F := W) _ _ _).symm.trans
      (mvfderiv_eq_fderiv_apply _ _ _))
  have key := Φ.pushforwardEndomorphism_mfderiv_apply
    (AlmostComplexStructure.product V).constSmooth hsrc u
  rw [hmf u, hmf] at key
  simp only [AlmostComplexStructure.constSmooth_apply] at key
  -- Move from the point `Φ p` of `S` to `⟨G p, hpS⟩`.
  have hmove : ∀ y : S, y = Φ p →
      Φ.pushforwardEndomorphism (AlmostComplexStructure.product V).constSmooth y
        (fderiv ℝ G p u) = fderiv ℝ G p (AlmostComplexStructure.product V u) := by
    rintro y rfl
    exact key
  exact hmove _ hpt.symm

omit [FiniteDimensional ℝ W] in
/-- **The pushforward of the standard structure agrees with `J₁` where `G` is holomorphic.** Let
`J₁` be a smooth almost complex structure on an open set `S` of `W`, given by a field `J` of
linear maps of `W`, and let `p` be a point of the source of `G` with `G p ∈ S` at which the
differential of `G` carries the standard structure `(v, w) ↦ (-w, v)` of `V × V` to `J (G p)`.
Then the field that `G`, read with values in `S`, pushes forward from the standard structure is
`J₁` at `G p`. -/
theorem pushforwardEndomorphism_subtypeRestr_symm_product_apply_of_fderiv
    {J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, W) S} {J : W → W →L[ℝ] W}
    (hJ : ∀ (y : S) (v : W), J₁ y v = J y v) {p : V × V} (hp : p ∈ G.source) (hpS : G p ∈ S)
    (hG : ∀ v w, fderiv ℝ G p (-w, v) = J (G p) (fderiv ℝ G p (v, w))) (v : W) :
    (G.symm.subtypeRestr S hS).symm.pushforwardEndomorphism
        (AlmostComplexStructure.product V).constSmooth ⟨G p, hpS⟩ v = J₁ ⟨G p, hpS⟩ v := by
  obtain ⟨u, rfl⟩ : ∃ u, fderiv ℝ G p u = v := by
    exact (G.isInvertible_fderiv (by simp) hp).surjective v
  rw [pushforwardEndomorphism_subtypeRestr_symm_product_fderiv_apply G S hS hp hpS,
    AlmostComplexStructure.product_apply, hG, hJ]

/-- **A form taming `J₁` tames the pushforward near the points where `G` is holomorphic.** Let
`σ` be a smooth two-form on an open set `S` of `W` that tames a smooth almost complex structure
`J₁` on `S`, given by a field `J` of linear maps of `W`. Then there is an open set `T` of points
of `S` in the target of `G` on which `σ` tames the field that `G`, read with values in `S`, pushes
forward from the standard structure `(v, w) ↦ (-w, v)` of `V × V`, and `T` contains `G p` for
every `p` in the source of `G` with `G p ∈ S` at which the differential of `G` carries the
standard structure to `J (G p)`. -/
theorem exists_isOpen_forall_eval₂_pos_pushforwardEndomorphism_subtypeRestr_symm_product
    {J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, W) S} {J : W → W →L[ℝ] W}
    (hJ : ∀ (y : S) (v : W), J₁ y v = J y v) {σ : SmoothTwoForm 𝓘(ℝ, W) S}
    (hσ : σ.Tames J₁) :
    ∃ T : Set S, IsOpen T ∧ T ⊆ Subtype.val ⁻¹' G.target ∧
      (∀ p ∈ G.source, ∀ hpS : G p ∈ S,
        (∀ v w, fderiv ℝ G p (-w, v) = J (G p) (fderiv ℝ G p (v, w))) → ⟨G p, hpS⟩ ∈ T) ∧
      ∀ y ∈ T, ∀ v : TangentSpace 𝓘(ℝ, W) y, v ≠ 0 → 0 < σ.eval₂ y v
        ((G.symm.subtypeRestr S hS).symm.pushforwardEndomorphism
          (AlmostComplexStructure.product V).constSmooth y v) := by
  have hU : IsOpen (Subtype.val ⁻¹' G.target : Set S) :=
    G.open_target.preimage continuous_subtypeVal
  refine ⟨_, σ.isOpen_setOf_forall_eval₂_pos hU
    (contMDiffOn_pushforwardEndomorphism_subtypeRestr_symm_product G S hS).continuousOn,
    fun y hy ↦ hy.1, fun p hp hpS hG ↦ ⟨G.map_source hp, fun v hv ↦ ?_⟩, fun y hy ↦ hy.2⟩
  rw [pushforwardEndomorphism_subtypeRestr_symm_product_apply_of_fderiv G S hS hJ hp hpS hG v]
  exact SmoothTwoForm.tames_iff.1 hσ _ v hv

/-! ### The Cayley cut-off from `J₁` towards the pushforward -/

open Classical in
/-- The field `J_G` of almost complex structures on the tangent spaces of `S`: at the points of
`S` in the target of `G`, the structure that `G`, read with values in `S`, pushes forward from
the standard structure `(v, w) ↦ (-w, v)` of `V × V`; at the other points of `S`, `J₁`. -/
noncomputable def pushforwardProductPiecewise (J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, W) S)
    (y : S) : AlmostComplexStructure (TangentSpace 𝓘(ℝ, W) y) :=
  if hy : y ∈ (G.symm.subtypeRestr S hS).symm.target then
    (G.symm.subtypeRestr S hS).symm.pushforwardAt (AlmostComplexStructure.product V).constSmooth hy
  else J₁.almostComplexStructureAt y

variable {G S hS}

omit [FiniteDimensional ℝ W] in
/-- On the points of `S` in the target of `G`, `J_G` is the pushforward of the standard
structure. -/
theorem pushforwardProductPiecewise_apply_of_mem {J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, W) S}
    {y : S} (hy : (y : W) ∈ G.target) (v : TangentSpace 𝓘(ℝ, W) y) :
    pushforwardProductPiecewise G S hS J₁ y v =
      (G.symm.subtypeRestr S hS).symm.pushforwardEndomorphism
        (AlmostComplexStructure.product V).constSmooth y v := by
  have hy' : y ∈ (G.symm.subtypeRestr S hS).symm.target := by
    simpa using hy
  simp only [pushforwardProductPiecewise, hy', ↓reduceDIte, PartialDiffeomorph.pushforwardAt_apply]

omit [FiniteDimensional ℝ W] in
/-- Off the target of `G`, `J_G` is `J₁`. -/
theorem pushforwardProductPiecewise_of_notMem {J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, W) S}
    {y : S} (hy : (y : W) ∉ G.target) :
    pushforwardProductPiecewise G S hS J₁ y = J₁.almostComplexStructureAt y := by
  have hy' : y ∉ (G.symm.subtypeRestr S hS).symm.target := by
    simpa using hy
  simp only [pushforwardProductPiecewise, hy', ↓reduceDIte]

omit [FiniteDimensional ℝ W] in
/-- **`J_G` agrees with `J₁` where `G` is holomorphic.** Let `J₁` be given by a field `J` of
linear maps of `W`, and let `y` be the image `G p` of a point `p` of the source of `G` at which
the differential of `G` carries the standard structure `(v, w) ↦ (-w, v)` of `V × V` to
`J (G p)`. Then `J_G` is `J₁` at `y`. -/
theorem pushforwardProductPiecewise_apply_of_fderiv
    {J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, W) S} {J : W → W →L[ℝ] W}
    (hJ : ∀ (y : S) (v : W), J₁ y v = J y v) {p : V × V} (hp : p ∈ G.source) {y : S}
    (hy : (y : W) = G p)
    (hG : ∀ v w, fderiv ℝ G p (-w, v) = J (G p) (fderiv ℝ G p (v, w)))
    (v : TangentSpace 𝓘(ℝ, W) y) :
    pushforwardProductPiecewise G S hS J₁ y v = J₁.almostComplexStructureAt y v := by
  obtain ⟨y, hyS⟩ := y
  dsimp only at hy
  subst hy
  rw [pushforwardProductPiecewise_apply_of_mem (G.map_source hp),
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  exact pushforwardEndomorphism_subtypeRestr_symm_product_apply_of_fderiv G S hS hJ hp hyS hG v

/-- `J_G` is smooth, as a section of the tangent endomorphism bundle of `S`, on the points of `S`
in the target of `G`. -/
theorem contMDiffOn_pushforwardProductPiecewise (J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, W) S) :
    ContMDiffOn 𝓘(ℝ, W) (𝓘(ℝ, W).prod 𝓘(ℝ, W →L[ℝ] W)) ∞
      (fun y : S ↦ TotalSpace.mk' (W →L[ℝ] W)
        (E := fun y : S ↦ TangentSpace 𝓘(ℝ, W) y →L[ℝ] TangentSpace 𝓘(ℝ, W) y) y
        (LinearMap.toContinuousLinearMap (pushforwardProductPiecewise G S hS J₁ y).toLinearMap))
      (Subtype.val ⁻¹' G.target) := by
  refine (contMDiffOn_pushforwardEndomorphism_subtypeRestr_symm_product G S hS).congr
    fun y hy ↦ ?_
  congr 1
  ext v
  exact pushforwardProductPiecewise_apply_of_mem hy v

omit [FiniteDimensional ℝ W] in
/-- A two-form compatible with `J₁` that tames the pushforward of the standard structure at the
points of a set `T` of points of `S` in the target of `G` tames `J_G` there. -/
theorem tames_pushforwardProductPiecewise {J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, W) S}
    {σ : SmoothTwoForm 𝓘(ℝ, W) S} (hσ : σ.Compatible J₁) {T : Set S}
    (hT : T ⊆ Subtype.val ⁻¹' G.target)
    (hσT : ∀ y ∈ T, ∀ v : TangentSpace 𝓘(ℝ, W) y, v ≠ 0 → 0 < σ.eval₂ y v
      ((G.symm.subtypeRestr S hS).symm.pushforwardEndomorphism
        (AlmostComplexStructure.product V).constSmooth y v)) :
    ∀ y ∈ T, (hσ.isNondegenerate.symplecticFormAt y).Tames
      (pushforwardProductPiecewise G S hS J₁ y) :=
  fun y hy v hv ↦ by
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      pushforwardProductPiecewise_apply_of_mem (hT hy)]
    exact hσT y hy v hv

omit [FiniteDimensional ℝ W] in
/-- **The real directions are maximal totally real for `J_G`.** At the image `G p` of a point
`p` of the source of `G`, the image under the differential of `G` of the first factor `V × {0}`
of `V × V` is maximal totally real for `J_G`. -/
theorem isMaximalTotallyReal_pushforwardProductPiecewise_range_fderiv_comp_inl
    {J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, W) S} {p : V × V} (hp : p ∈ G.source) {y : S}
    (hy : (y : W) = G p) :
    IsMaximalTotallyReal (pushforwardProductPiecewise G S hS J₁ y).toLinearMap
      (LinearMap.range ((fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ V V)).toLinearMap) := by
  obtain ⟨y, hyS⟩ := y
  dsimp only at hy
  subst hy
  set e := LinearEquiv.ofBijective (fderiv ℝ G p).toLinearMap
    (G.isInvertible_fderiv (by simp) hp).bijective
  have hrange : LinearMap.range ((fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ V V)).toLinearMap =
      ((⊤ : Submodule ℝ V).prod ⊥).map (fderiv ℝ G p).toLinearMap := by
    rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.coe_inl, LinearMap.range_comp,
      ← Submodule.map_top, Submodule.map_inl]
  have key : IsMaximalTotallyReal (pushforwardProductPiecewise G S hS J₁ ⟨G p, hyS⟩).toLinearMap
      (((⊤ : Submodule ℝ V).prod ⊥).map e.toLinearMap) := by
    refine (e.isMaximalTotallyReal_map_iff ?_).2
      Submodule.isMaximalTotallyReal_prod_top_bot_skewSwap
    refine LinearMap.ext fun u ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, LinearEquiv.ofBijective_apply,
      ContinuousLinearMap.coe_coe]
    -- `erw`: the tangent space at `⟨G p, hyS⟩` is `W` only up to unfolding `TangentSpace`.
    erw [pushforwardProductPiecewise_apply_of_mem (G.map_source hp),
      pushforwardEndomorphism_subtypeRestr_symm_product_fderiv_apply G S hS hp,
      AlmostComplexStructure.product_apply]
  exact hrange ▸ key

/-! The structure `J₁'` is
`hσ.cayleyCutoff (pushforwardProductPiecewise G S hS J₁) hJ κ hκ hT hJs hκs hsupp`, for a weight
`κ` supported in an open set `T` of points of `S` in the target of `G` on
which `σ` tames `J_G`; the proofs `hJ` and `hJs` come from
`tames_pushforwardProductPiecewise` and `contMDiffOn_pushforwardProductPiecewise`. -/

variable {J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, W) S} {σ : SmoothTwoForm 𝓘(ℝ, W) S}
  (hσ : σ.Compatible J₁) {T : Set S} {κ : S → ℝ} {hκ : ∀ y, κ y ∈ Icc 0 1} (hT : IsOpen T)
  {hJ : ∀ y ∈ T, (hσ.isNondegenerate.symplecticFormAt y).Tames
    (pushforwardProductPiecewise G S hS J₁ y)}
  {hJs : ContMDiffOn 𝓘(ℝ, W) (𝓘(ℝ, W).prod 𝓘(ℝ, W →L[ℝ] W)) ∞
    (fun y : S ↦ TotalSpace.mk' (W →L[ℝ] W)
      (E := fun y : S ↦ TangentSpace 𝓘(ℝ, W) y →L[ℝ] TangentSpace 𝓘(ℝ, W) y) y
      (LinearMap.toContinuousLinearMap
        (pushforwardProductPiecewise G S hS J₁ y).toLinearMap)) T}
  {hκs : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ) ∞ κ} {hsupp : tsupport κ ⊆ T}

/-- **The cut-off is `J₁` away from the points over `P`.** Let `P` be a set of `V` such that `G`
is holomorphic for `J₁` at every point `p` of its source with `G p ∈ S` and `p.1 ∉ P`. Then
`J₁'`, the Cayley cut-off from `J₁` towards `J_G` with weight `κ` supported in `T`, is `J₁` at
every point of `S` outside the set of points of `tsupport κ` of the form `G p`, `p` in the source
of `G` with `p.1 ∈ P`. -/
theorem almostComplexStructureAt_cayleyCutoff_pushforwardProductPiecewise_of_notMem
    (hTG : T ⊆ Subtype.val ⁻¹' G.target) {J : W → W →L[ℝ] W}
    (hJ₁ : ∀ (y : S) (v : W), J₁ y v = J y v) {P : Set V}
    (hG : ∀ p ∈ G.source, G p ∈ S → p.1 ∉ P →
      ∀ v w, fderiv ℝ G p (-w, v) = J (G p) (fderiv ℝ G p (v, w)))
    {y : S} (hy : y ∉ tsupport κ ∩ Subtype.val ⁻¹' (G '' (G.source ∩ Prod.fst ⁻¹' P))) :
    (hσ.cayleyCutoff _ hJ κ hκ hT hJs hκs hsupp).almostComplexStructureAt y =
      J₁.almostComplexStructureAt y := by
  by_cases hyκ : y ∈ tsupport κ
  · refine hσ.almostComplexStructureAt_cayleyCutoff_of_eq _ hJ hT hJs hκs hsupp fun hyT ↦ ?_
    have hyG := hTG hyT
    set p := G.symm y
    have hp : p ∈ G.source := G.map_target hyG
    have hpy : G p = y := G.right_inv hyG
    have hpP : p.1 ∉ P := fun hpP ↦ hy ⟨hyκ, p, ⟨hp, hpP⟩, hpy⟩
    ext v
    exact pushforwardProductPiecewise_apply_of_fderiv hJ₁ hp hpy.symm
      (hG p hp (hpy ▸ y.property) hpP) v
  · exact hσ.almostComplexStructureAt_cayleyCutoff_of_eq_zero _ hJ hT hJs hκs hsupp
      (image_eq_zero_of_notMem_tsupport hyκ)

/-- **The cut-off is integrable where the weight is one.** Let the weight `κ` be supported in an
open set `T` of points of `S` in the target of `G`. On the interior of the set where `κ` is `1`,
the Cayley cut-off `J₁'` from `J₁` towards `J_G` is integrable. -/
theorem isIntegrable_restrictOpen_cayleyCutoff_pushforwardProductPiecewise_interior
    (hTG : T ⊆ Subtype.val ⁻¹' G.target) :
    ((hσ.cayleyCutoff _ hJ κ hκ hT hJs hκs hsupp).restrictOpen
      ⟨interior {y | κ y = 1}, isOpen_interior⟩).IsIntegrable := by
  have hΦ : (G.symm.subtypeRestr S hS).symm.target = Subtype.val ⁻¹' G.target := by simp
  -- Points where `κ = 1` lie in `T`, so in the target of `G`.
  have hsub : interior {y | κ y = 1} ⊆ Subtype.val ⁻¹' G.target := fun y hy ↦
    hTG (hsupp (subset_tsupport κ (Function.mem_support.2 (by
      rw [show κ y = 1 from interior_subset hy]; exact one_ne_zero))))
  refine (hσ.cayleyCutoff _ hJ κ hκ hT hJs hκs hsupp
    ).isIntegrable_restrictOpen_of_eq_pushforwardEndomorphism_constSmooth _
    (AlmostComplexStructure.product V) (hΦ ▸ hsub) fun z hz w ↦ ?_
  rw [← SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    hσ.almostComplexStructureAt_cayleyCutoff_of_eq_one _ hJ hT hJs hκs hsupp (interior_subset hz)]
  exact pushforwardProductPiecewise_apply_of_mem (hsub hz) w

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- **The points over `P` in the support of the weight form a compact set.** Let `κ` have
compact support inside the points of `S` in the target of `G`, and let `P` be a closed set of
`V`. Then the set of points of `tsupport κ` of the form `G p`, `p` in the source of `G` with
`p.1 ∈ P`, is compact. -/
theorem isCompact_tsupport_inter_preimage_image_source_inter (hκc : HasCompactSupport κ)
    (hκG : tsupport κ ⊆ Subtype.val ⁻¹' G.target) {P : Set V} (hP : IsClosed P) :
    IsCompact (tsupport κ ∩ Subtype.val ⁻¹' (G '' (G.source ∩ Prod.fst ⁻¹' P))) := by
  refine Subtype.isCompact_iff.2 ?_
  rw [Set.image_inter_preimage]
  exact G.toOpenPartialHomeomorph.isCompact_inter_image_source_inter
    (Subtype.isCompact_iff.1 hκc) (by rintro _ ⟨y, hy, rfl⟩; exact hκG hy)
    (hP.preimage continuous_fst)

/-- **The cut-off is integrable near the disc and where `J₁` was.** Let `P` be a closed set of `V`
such that `G` is holomorphic for `J₁` at every point `p` of its source with `G p ∈ S` and
`p.1 ∉ P`, let `κ` have compact support inside an open set `T` of points of `S` in the target of
`G`, and let `J₁` be integrable on an open set `U` of `S`.
Let `Z₁` be the set of points of `tsupport κ` of the form `G p`, `p` in the source of `G` with
`p.1 ∈ P`. Then the Cayley cut-off `J₁'` from `J₁` towards `J_G` is integrable on every open set
inside `interior {κ = 1} ∪ (U \ Z₁)`. -/
theorem isIntegrable_restrictOpen_cayleyCutoff_pushforwardProductPiecewise
    (hTG : T ⊆ Subtype.val ⁻¹' G.target) (hκc : HasCompactSupport κ) {J : W → W →L[ℝ] W}
    (hJ₁ : ∀ (y : S) (v : W), J₁ y v = J y v) {P : Set V} (hP : IsClosed P)
    (hG : ∀ p ∈ G.source, G p ∈ S → p.1 ∉ P →
      ∀ v w, fderiv ℝ G p (-w, v) = J (G p) (fderiv ℝ G p (v, w)))
    {U : Opens S} (hU : (J₁.restrictOpen U).IsIntegrable) {O : Opens S}
    (hO : (O : Set S) ⊆ interior {y | κ y = 1} ∪
      ((U : Set S) \ (tsupport κ ∩ Subtype.val ⁻¹' (G '' (G.source ∩ Prod.fst ⁻¹' P))))) :
    ((hσ.cayleyCutoff _ hJ κ hκ hT hJs hκs hsupp).restrictOpen O).IsIntegrable := by
  set Z₁ := tsupport κ ∩ Subtype.val ⁻¹' (G '' (G.source ∩ Prod.fst ⁻¹' P))
  have hZ₁ : IsClosed Z₁ :=
    (isCompact_tsupport_inter_preimage_image_source_inter hκc (hsupp.trans hTG) hP).isClosed
  have h₁ := isIntegrable_restrictOpen_cayleyCutoff_pushforwardProductPiecewise_interior
    (G := G) (hS := hS) hσ hT (hκ := hκ) (hJ := hJ) (hJs := hJs) (hκs := hκs) (hsupp := hsupp) hTG
  have h₂ : ((hσ.cayleyCutoff _ hJ κ hκ hT hJs hκs hsupp).restrictOpen
      (U ⊓ ⟨Z₁ᶜ, hZ₁.isOpen_compl⟩)).IsIntegrable :=
    (hU.restrictOpen_of_le inf_le_left).restrictOpen_of_eqOn fun y hy v ↦ by
      rw [← SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        ← SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        almostComplexStructureAt_cayleyCutoff_pushforwardProductPiecewise_of_notMem hσ hT hTG
          hJ₁ hG hy.2]
  exact (SmoothAlmostComplexStructure.isIntegrable_restrictOpen_sup _ h₁ h₂).restrictOpen_of_le
    fun y hy ↦ (hO hy).imp id fun h ↦ ⟨h.1, h.2⟩

/-- **A structure integrable near the disc, for which the disc stays totally real.** Let `σ` be
compatible with `J₁`, given by a field `J` of linear maps of `W`, and let `J₁` be integrable on an
open set `U` of `S`. Let `P` be closed and `Q` open in `V`, with `G` holomorphic for `J₁` at the
points `p` of its source with `G p ∈ S` and `p.1 ∉ P`. Let `ρ : V → W` be continuous and
injective on a compact set `B`, with values in `S` there, and equal to `x ↦ G (x, 0)` on
`B ∩ Q`, with `(x, 0)` in the source of `G`. Let `K ⊆ B ∩ Q` be compact, with `dG` complex
linear for `J₁` at the points `(x, 0)`, `x ∈ K`, and let `X ⊆ B` be a set with `X ∩ P ⊆ K`.
Suppose that, at each `x ∈ X`, `ρ' x` is the restriction of `dG_(x, 0)` to `V × {0}` if
`x ∈ P`, and has a maximal totally real image for `J₁` if `x ∉ P`, in which case also
`ρ x ∈ U`. Then, for every open set `O ⊇ ρ '' K`, there are a smooth almost complex structure
`J₁'` on `S` tamed by `σ`, a compact set `Z₁` with `Z₁ ⊆ O` off which `J₁' = J₁`, and an open set
`O₁ ⊇ U \ Z₁` on which `J₁'` is integrable, such that, at each `x ∈ X`, `ρ x ∈ O₁`, the image
of `ρ' x` is maximal totally real for `J₁'`, and `J₁'` equals `J (ρ x)` at `ρ x`. -/
theorem exists_tames_isIntegrable_isMaximalTotallyReal_range
    (hσ : σ.Compatible J₁) {J : W → W →L[ℝ] W} (hJ₁ : ∀ (y : S) (v : W), J₁ y v = J y v)
    {P Q : Set V} (hP : IsClosed P) (hQ : IsOpen Q)
    (hG : ∀ p ∈ G.source, G p ∈ S → p.1 ∉ P →
      ∀ v w, fderiv ℝ G p (-w, v) = J (G p) (fderiv ℝ G p (v, w)))
    {U : Opens S} (hU : (J₁.restrictOpen U).IsIntegrable)
    {B K X : Set V} (hB : IsCompact B) (hK : IsCompact K) (hKB : K ⊆ B) (hKQ : K ⊆ Q)
    (hXB : X ⊆ B) (hXPK : X ∩ P ⊆ K) {ρ : V → W} {ρ' : V → V →L[ℝ] W}
    (hρc : ContinuousOn ρ B) (hρi : InjOn ρ B) (hBS : ∀ x ∈ B, ρ x ∈ S)
    (hρG : ∀ x ∈ B ∩ Q, (x, 0) ∈ G.source ∧ G (x, 0) = ρ x)
    (hGK : ∀ x ∈ K, ∀ v w,
      fderiv ℝ G (x, 0) (-w, v) = J (G (x, 0)) (fderiv ℝ G (x, 0) (v, w)))
    (hρ' : ∀ x ∈ X ∩ P, ρ' x = (fderiv ℝ G (x, 0)).comp (ContinuousLinearMap.inl ℝ V V))
    (hρJ : ∀ x ∈ X, x ∉ P →
      IsMaximalTotallyReal (J (ρ x)).toLinearMap (LinearMap.range (ρ' x).toLinearMap))
    (hXU : ∀ x (hx : x ∈ X), x ∉ P → (⟨ρ x, hBS x (hXB hx)⟩ : S) ∈ U)
    {O : Set W} (hO : IsOpen O) (hKO : ρ '' K ⊆ O) :
    ∃ (J₁' : SmoothAlmostComplexStructure 𝓘(ℝ, W) S) (Z₁ : Set S) (O₁ : Opens S),
      σ.Tames J₁' ∧ IsCompact Z₁ ∧ Subtype.val '' Z₁ ⊆ O ∧
      (∀ y ∉ Z₁, J₁'.almostComplexStructureAt y = J₁.almostComplexStructureAt y) ∧
      (U : Set S) \ Z₁ ⊆ O₁ ∧ (J₁'.restrictOpen O₁).IsIntegrable ∧
      ∀ x (hx : x ∈ X), (⟨ρ x, hBS x (hXB hx)⟩ : S) ∈ O₁ ∧
        IsMaximalTotallyReal (J₁'.almostComplexStructureAt ⟨ρ x, hBS x (hXB hx)⟩).toLinearMap
          (LinearMap.range (ρ' x).toLinearMap) ∧
        ∀ v, J₁'.almostComplexStructureAt ⟨ρ x, hBS x (hXB hx)⟩ v = J (ρ x) v := by
  -- `J₁'` is the Cayley cut-off from `J₁` towards `J_G`, with a weight `κ` that is `1` near
  -- `ρ '' K`, and `Z₁` is the set of the points over `P` in the support of `κ`.
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨J₁, ∅, U, hσ.tames, isCompact_empty, by simp, fun _ _ ↦ rfl, by simp, hU,
      fun x hx ↦ (IsEmpty.false (⟨ρ x, hBS x (hXB hx)⟩ : S)).elim⟩
  obtain ⟨T, hTo, hTG, hTmem, hTpos⟩ :=
    exists_isOpen_forall_eval₂_pos_pushforwardEndomorphism_subtypeRestr_symm_product G S hS hJ₁
      hσ.tames
  -- The image of `B \ Q` is compact, and misses `ρ '' K` since `ρ` is injective on `B`.
  set C := ρ '' (B \ Q)
  have hC : IsClosed C := ((hB.diff hQ).image_of_continuousOn (hρc.mono sdiff_subset)).isClosed
  set T' : Set S := T ∩ Subtype.val ⁻¹' (O ∩ Cᶜ)
  have hT'o : IsOpen T' :=
    hTo.inter ((hO.inter hC.isOpen_compl).preimage continuous_subtypeVal)
  have hT'G : T' ⊆ Subtype.val ⁻¹' G.target := fun y hy ↦ hTG hy.1
  have hKe : K ×ˢ {(0 : V)} ⊆ G.source := by
    rintro ⟨x, y⟩ ⟨hx, rfl⟩
    exact (hρG x ⟨hKB hx, hKQ hx⟩).1
  have hKT : G '' (K ×ˢ {(0 : V)}) ⊆ Subtype.val '' T' := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, rfl⟩, rfl⟩
    obtain ⟨hxs, hxρ⟩ := hρG x ⟨hKB hx, hKQ hx⟩
    have hS' : G (x, 0) ∈ S := by
      rw [hxρ]
      exact hBS x (hKB hx)
    refine ⟨⟨G (x, 0), hS'⟩, ⟨hTmem _ hxs hS' (hGK x hx), ?_, ?_⟩, rfl⟩
    · exact (congrArg (· ∈ O) hxρ).mpr (hKO (mem_image_of_mem ρ hx))
    · rintro ⟨z, ⟨hzB, hzQ⟩, hz⟩
      exact hzQ ((hρi hzB (hKB hx) (hz.trans hxρ)) ▸ hKQ hx)
  obtain ⟨δ, -, -, -, κ, hκs, hκ, hκ1, hκc, hsupp, -⟩ :=
    G.toOpenPartialHomeomorph.exists_pos_image_cthickening_subset_and_exists_contMDiff_cutoff
      (hK.prod isCompact_singleton) hKe hT'o hKT
  have hJ := tames_pushforwardProductPiecewise (hS := hS) hσ hT'G fun y hy ↦ hTpos y hy.1
  have hJs := (contMDiffOn_pushforwardProductPiecewise (G := G) (hS := hS) J₁).mono hT'G
  set Z₁ := tsupport κ ∩ Subtype.val ⁻¹' (G '' (G.source ∩ Prod.fst ⁻¹' P))
  have hZ₁ : IsCompact Z₁ :=
    isCompact_tsupport_inter_preimage_image_source_inter hκc (hsupp.trans hT'G) hP
  -- The points `ρ x`, `x ∈ X \ P`, are not in `Z₁`: by injectivity of `G` on its source over
  -- `Q`, and since `tsupport κ` misses `C` off `Q`.
  have hρZ : ∀ x (hx : x ∈ X), x ∉ P → (⟨ρ x, hBS x (hXB hx)⟩ : S) ∉ Z₁ := by
    rintro x hx hxP ⟨hκx, q, ⟨hq, hqP⟩, hqx⟩
    by_cases hxQ : x ∈ Q
    · obtain ⟨hxs, hxρ⟩ := hρG x ⟨hXB hx, hxQ⟩
      obtain rfl := G.injOn hq hxs (hqx.trans hxρ.symm)
      exact hxP hqP
    · exact (hsupp hκx).2.2 ⟨x, ⟨hXB hx, hxQ⟩, rfl⟩
  let O₁ : Opens S := ⟨interior {y | κ y = 1} ∪ ((U : Set S) ∩ Z₁ᶜ),
    isOpen_interior.union (U.isOpen.inter hZ₁.isClosed.isOpen_compl)⟩
  refine ⟨hσ.cayleyCutoff _ hJ κ hκ hT'o hJs hκs hsupp, Z₁, O₁,
    hσ.tames_cayleyCutoff _ hJ hT'o hJs hκs hsupp, hZ₁, ?_, fun y hy ↦
      almostComplexStructureAt_cayleyCutoff_pushforwardProductPiecewise_of_notMem hσ hT'o hT'G
        hJ₁ hG hy, fun y hy ↦ Or.inr hy,
    isIntegrable_restrictOpen_cayleyCutoff_pushforwardProductPiecewise hσ hT'o hT'G hκc hJ₁ hP
      hG hU fun _ h ↦ h, fun x hx ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hsupp hy.1).2.1
  by_cases hxP : x ∈ P
  · -- Over `P`, the weight is `1` near `ρ x`, so `J₁' = J_G` there, and `J_G = J` at `ρ x`
    -- since `dG` is complex linear for `J` at `(x, 0)`.
    have hxK := hXPK ⟨hx, hxP⟩
    obtain ⟨hxs, hxρ⟩ := hρG x ⟨hKB hxK, hKQ hxK⟩
    have h1 : (⟨ρ x, hBS x (hXB hx)⟩ : S) ∈ interior {y | κ y = 1} :=
      subset_interior_iff_mem_nhdsSet.2 hκ1
        ⟨(x, 0), self_subset_cthickening _ ⟨hxK, rfl⟩, hxρ⟩
    have hJG := hσ.almostComplexStructureAt_cayleyCutoff_of_eq_one _ hJ (hκ := hκ) hT'o hJs
      hκs hsupp (interior_subset h1)
    refine ⟨Or.inl h1, ?_, fun v ↦ ?_⟩
    · rw [hJG, hρ' x ⟨hx, hxP⟩]
      exact isMaximalTotallyReal_pushforwardProductPiecewise_range_fderiv_comp_inl hxs hxρ.symm
    · rw [hJG, pushforwardProductPiecewise_apply_of_fderiv hJ₁ hxs hxρ.symm (hGK x hxK),
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
      exact hJ₁ _ v
  · -- Off `P`, `J₁' = J₁ = J` at `ρ x`.
    have hJx : ∀ v, (hσ.cayleyCutoff _ hJ κ hκ hT'o hJs hκs hsupp).almostComplexStructureAt
        ⟨ρ x, hBS x (hXB hx)⟩ v = J (ρ x) v := fun v ↦ by
      rw [almostComplexStructureAt_cayleyCutoff_pushforwardProductPiecewise_of_notMem hσ hT'o
        hT'G hJ₁ hG (hρZ x hx hxP)]
      exact (SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ _ v).trans (hJ₁ _ v)
    refine ⟨Or.inr ⟨hXU x hx hxP, hρZ x hx hxP⟩, ?_, hJx⟩
    exact (LinearMap.ext hJx : _ = (J (ρ x)).toLinearMap) ▸ hρJ x hx hxP

end Pushforward

section BlendedChart

open scoped Manifold ContDiff

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **The blended chart of a disc.** Let `ρ : (ι → ℝ) → W` be smooth on an open `U`, `J` a field
of linear maps of `W` smooth on an open `Ω ⊇ ρ '' U`, and `K ⊆ U` compact, with `ρ` injective on
`K` with values in an open `S`, and, at each `x ∈ K`, `J (ρ x) ^ 2 = -1` and `Dρ x` injective
with image maximal totally real for `J (ρ x)`. Let `β` be smooth on `U` and equal to `1` off a
closed set `P`, and let `Φ₁ : (ι → ℂ) → W` be smooth and holomorphic for `J` on an open `Ω₁`,
such that, at each `x ∈ K` in the support of `β`, the real point `x` lies in `Ω₁` and `Φ₁`
equals `ρ` at the real points near `x`.

Then the blend `G = adaptedNormalBlend ρ J Φ β` of the adapted normal extension of `ρ` with
`Φ = Φ₁ ∘ (Complex.piEquivRealProdCLM ι).symm`, the map `Φ₁` read on `(ι → ℝ) × (ι → ℝ)`,
restricts to a smooth partial diffeomorphism with source containing `K ×ˢ {0}` and target in `S`,
and there is an open `Q ⊇ K` with `(x, 0)` in that source and `G (x, 0) = ρ x` for `x ∈ Q`. At the
points `x ∈ K`, the derivative of `G` at `(x, 0)` carries `(v, w) ↦ (-w, v)` to `J (G (x, 0))`
and restricts to `Dρ x` on the first factor, and `G` is holomorphic for `J` at every point of
its source whose first coordinate lies outside `P`. -/
theorem exists_partialDiffeomorph_adaptedNormalBlend_comp_piEquivRealProdCLM_symm
    {ρ : (ι → ℝ) → W} {J : W → W →L[ℝ] W} {β : (ι → ℝ) → ℝ} {Φ₁ : (ι → ℂ) → W}
    {U : Set (ι → ℝ)} {Ω S : Set W} {Ω₁ : Set (ι → ℂ)} {K P : Set (ι → ℝ)}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hΩ₁ : IsOpen Ω₁) (hS : IsOpen S)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hJ : ContDiffOn ℝ ∞ J Ω) (hρΩ : MapsTo ρ U Ω)
    (hK : IsCompact K) (hKU : K ⊆ U) (hρK : InjOn ρ K) (hρS : MapsTo ρ K S)
    (hsq : ∀ x ∈ K, ∀ v, J (ρ x) (J (ρ x) v) = -v)
    (hinj : ∀ x ∈ K, Function.Injective (fderiv ℝ ρ x))
    (htr : ∀ x ∈ K, IsMaximalTotallyReal (J (ρ x)).toLinearMap (fderiv ℝ ρ x).range)
    (hβ : ContDiffOn ℝ ∞ β U) (hP : IsClosed P) (hβP : ∀ x ∉ P, β x = 1)
    (hΦ₁ : ContDiffOn ℝ ∞ Φ₁ Ω₁)
    (hΦ₁hol : ∀ z ∈ Ω₁, ∀ u, fderiv ℝ Φ₁ z (Complex.I • u) = J (Φ₁ z) (fderiv ℝ Φ₁ z u))
    (hΦ₁K : ∀ x ∈ K, x ∈ tsupport β → Complex.piOfRealCLM ι x ∈ Ω₁ ∧
      ∀ᶠ x' in 𝓝 x, Φ₁ (Complex.piOfRealCLM ι x') = ρ x') :
    ∃ (G : PartialDiffeomorph 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) 𝓘(ℝ, W) ((ι → ℝ) × (ι → ℝ)) W ∞)
      (Q : Set (ι → ℝ)),
      ⇑G = adaptedNormalBlend ρ J (Φ₁ ∘ (Complex.piEquivRealProdCLM ι).symm) β ∧
      K ×ˢ {0} ⊆ G.source ∧ G.target ⊆ S ∧ IsOpen Q ∧ K ⊆ Q ∧
      (∀ x ∈ Q, (x, 0) ∈ G.source ∧ G (x, 0) = ρ x) ∧
      (∀ x ∈ K, ∀ v w,
        fderiv ℝ G (x, 0) (-w, v) = J (G (x, 0)) (fderiv ℝ G (x, 0) (v, w))) ∧
      (∀ x ∈ K, fderiv ℝ ρ x = (fderiv ℝ G (x, 0)).comp (ContinuousLinearMap.inl ℝ _ _)) ∧
      ∀ p ∈ G.source, p.1 ∉ P →
        ∀ v w, fderiv ℝ G p (-w, v) = J (G p) (fderiv ℝ G p (v, w)) := by
  set e := Complex.piEquivRealProdCLM ι
  set Φ := Φ₁ ∘ e.symm
  set t := e.symm ⁻¹' Ω₁
  have ht : IsOpen t := hΩ₁.preimage e.symm.continuous
  have hΦ : ContDiffOn ℝ ∞ Φ t := hΦ₁.comp e.symm.contDiff.contDiffOn fun _ h ↦ h
  have hΦhol : ∀ p ∈ t, ∀ v w, fderiv ℝ Φ p (-w, v) = J (Φ p) (fderiv ℝ Φ p (v, w)) :=
    fun p hp ↦ fderiv_comp_piEquivRealProdCLM_symm_intertwines p (hΦ₁hol _ hp)
  have hΦρ : ∀ x, (∀ᶠ x' in 𝓝 x, Φ₁ (Complex.piOfRealCLM ι x') = ρ x') →
      ∀ᶠ x' in 𝓝 x, Φ (x', 0) = ρ x' := fun x h ↦ h.mono fun x' hx' ↦ by
    simp only [Φ, e, Function.comp_apply, Complex.piEquivRealProdCLM_symm_mk_zero, hx']
  -- `Φ` agrees with the adapted normal extension to first order over `K ∩ tsupport β`
  have hΦK : ∀ x ∈ K, x ∈ tsupport β → (x, 0) ∈ t ∧ Φ (x, 0) = ρ x ∧
      HasFDerivAt Φ ((fderiv ℝ ρ x).coprod ((J (ρ x)).comp (fderiv ℝ ρ x))) (x, 0) := by
    intro x hx hxβ
    obtain ⟨hxΩ, hxρ⟩ := hΦ₁K x hx hxβ
    have hxt : (x, (0 : ι → ℝ)) ∈ t := by
      rwa [mem_preimage, Complex.piEquivRealProdCLM_symm_mk_zero]
    exact ⟨hxt, (hΦρ x hxρ).self_of_nhds, hasFDerivAt_coprod_fderiv_of_intertwines
      ((hΦ.contDiffAt (ht.mem_nhds hxt)).differentiableAt (by simp)) (hΦhol _ hxt) (hΦρ x hxρ)⟩
  have hρ' : ContDiffOn ℝ (∞ + 1) ρ U := by simpa using hρ
  obtain ⟨G, hG, hKG, -, hGS, hreal, hhol⟩ :=
    exists_partialDiffeomorph_adaptedNormalBlend_of_holomorphicOn (by simp) hU hΩ hS ht hρ' hJ
      hρΩ hΦ hΦhol hβ hK hKU hρK hρS hsq hinj htr hΦK
  have hQ : IsOpen ({x | ∀ᶠ x' in 𝓝 x, Φ₁ (Complex.piOfRealCLM ι x') = ρ x'} ∪
      (tsupport β)ᶜ) := isOpen_setOfPred_eventually_nhds.union (isClosed_tsupport β).isOpen_compl
  refine ⟨G, {x | (x, 0) ∈ G.source} ∩
      ({x | ∀ᶠ x' in 𝓝 x, Φ₁ (Complex.piOfRealCLM ι x') = ρ x'} ∪ (tsupport β)ᶜ), hG, hKG, hGS,
      (G.open_source.preimage (by fun_prop)).inter hQ, fun x hx ↦ ⟨hKG ⟨hx, rfl⟩, ?_⟩,
      fun x hx ↦ ⟨hx.1, ?_⟩, fun x hx ↦ (hreal x hx).1 ▸ (hreal x hx).2, fun x hx ↦ ?_,
      fun p hp hpP ↦ hhol p hp (hP.isOpen_compl.eventually_mem hpP |>.mono hβP)⟩
  · by_cases hxβ : x ∈ tsupport β
    exacts [Or.inl (hΦ₁K x hx hxβ).2, Or.inr hxβ]
  · rw [hG]
    refine adaptedNormalBlend_zero fun hβx ↦ ?_
    obtain h | h := hx.2
    · exact (hΦρ x h).self_of_nhds
    · exact absurd (subset_tsupport β hβx) h
  · have hxU := hU.mem_nhds (hKU hx)
    rw [hG, (hasFDerivAt_adaptedNormalBlend_zero ((hρ.contDiffAt hxU).of_le (by simp))
      (hJ.continuousOn.continuousAt (hΩ.mem_nhds (hρΩ (hKU hx))))
      ((hβ.contDiffAt hxU).differentiableAt (by simp)) fun hxβ ↦ (hΦK x hx hxβ).2).fderiv,
      ContinuousLinearMap.coprod_comp_inl]

end BlendedChart

section InterpolatedChart

open scoped Manifold ContDiff

/-- **The interpolated disc and its blended chart, for every `C¹`-close datum.** Let `J` be a
field of linear maps of `ι → ℂ`, smooth on an open `Ω`, with `J y ^ 2 = -1` for `y ∈ Ω`, and let
`S` be open. Let `K ⊆ B ⊆ ι → ℝ` be compact, with the real points `re x` of `B` in `Ω ∩ S` and
maximal totally real for `J (re x)`. Let `c` be a smooth cut-off with values in `[0, 1]` and
derivative of norm at most `L`, and `β` a smooth cut-off equal to `1` off a closed set `P`, and let
`c = 1` on an open set `A ⊇ K ∩ tsupport β`.

Then there is `ε > 0` such that the following holds for every `0 ≤ δ < ε` and every map `φ`
smooth on an open set containing the closed support of `c`, whose value and derivative are within
`δ` of those of the inclusion of the real points on that support. The interpolated disc
`ρ x = AffineMap.lineMap (re x) (φ x) (c x)` is smooth, injective on `B`, maximal totally real for
`J` at each `x ∈ B`, within `δ` of the inclusion in value and within `(1 + L) * δ` in derivative,
and equal to the inclusion where `c = 0`. And for every `Φ₁` smooth and holomorphic for `J` on an
open `Ω₁`, with `re x ∈ Ω₁` and `Φ₁ (re x) = φ x` for `x ∈ A`, the blend
`G = adaptedNormalBlend ρ J (Φ₁ ∘ (Complex.piEquivRealProdCLM ι).symm) β` restricts to a smooth
partial diffeomorphism with the properties of
`exists_partialDiffeomorph_adaptedNormalBlend_comp_piEquivRealProdCLM_symm`: its source contains
`K ×ˢ {0}` and its target lies in `S`; there is an open `Q ⊇ K` with `G (x, 0) = ρ x` for
`x ∈ Q`; at `x ∈ K` the derivative of `G` at `(x, 0)` intertwines `(v, w) ↦ (-w, v)` with `J`
and restricts to `Dρ x` on the first factor; and `G` is holomorphic for `J` at the points of its
source whose first coordinate lies outside `P`. -/
theorem exists_pos_forall_lineMap_piOfRealCLM_exists_partialDiffeomorph_adaptedNormalBlend
    {J : (ι → ℂ) → (ι → ℂ) →L[ℝ] ι → ℂ} {Ω S : Set (ι → ℂ)} (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hJ : ContDiffOn ℝ ∞ J Ω) (hsq : ∀ y ∈ Ω, ∀ v, J y (J y v) = -v)
    {B K : Set (ι → ℝ)} (hB : IsCompact B) (hK : IsCompact K) (hKB : K ⊆ B)
    (hBΩ : ∀ x ∈ B, Complex.piOfRealCLM ι x ∈ Ω ∩ S)
    (hJB : ∀ x ∈ B, IsMaximalTotallyReal (J (Complex.piOfRealCLM ι x)).toLinearMap
      (LinearMap.range (Complex.piOfRealCLM ι).toLinearMap))
    {c : (ι → ℝ) → ℝ} {L : ℝ} (hc : ContDiff ℝ ∞ c) (hc₀ : ∀ x, 0 ≤ c x)
    (hc₁ : ∀ x, c x ≤ 1) (hL : ∀ x, ‖fderiv ℝ c x‖ ≤ L)
    {β : (ι → ℝ) → ℝ} {P A : Set (ι → ℝ)} (hβ : ContDiff ℝ ∞ β) (hP : IsClosed P)
    (hβP : ∀ x ∉ P, β x = 1) (hA : IsOpen A) (hKA : K ∩ tsupport β ⊆ A)
    (hcA : ∀ x ∈ A, c x = 1) :
    ∃ ε > 0, ∀ (φ : (ι → ℝ) → ι → ℂ) (U : Set (ι → ℝ)) (δ : ℝ), IsOpen U → tsupport c ⊆ U →
      ContDiffOn ℝ ∞ φ U → 0 ≤ δ → δ < ε →
      (∀ x ∈ tsupport c, ‖fderiv ℝ φ x - Complex.piOfRealCLM ι‖ ≤ δ ∧
        ‖φ x - Complex.piOfRealCLM ι x‖ ≤ δ) →
      ∀ ρ : (ι → ℝ) → ι → ℂ,
        ρ = (fun x ↦ AffineMap.lineMap (Complex.piOfRealCLM ι x) (φ x) (c x)) →
      ContDiff ℝ ∞ ρ ∧ InjOn ρ B ∧
      (∀ x ∈ B, IsMaximalTotallyReal (J (ρ x)).toLinearMap
        (LinearMap.range (fderiv ℝ ρ x).toLinearMap)) ∧
      (∀ x, ‖ρ x - Complex.piOfRealCLM ι x‖ ≤ δ) ∧
      (∀ x, ‖fderiv ℝ (fun y ↦ ρ y - Complex.piOfRealCLM ι y) x‖ ≤ (1 + L) * δ) ∧
      (∀ x, c x = 0 → ρ x = Complex.piOfRealCLM ι x) ∧
      ∀ (Φ₁ : (ι → ℂ) → ι → ℂ) (Ω₁ : Set (ι → ℂ)), IsOpen Ω₁ → ContDiffOn ℝ ∞ Φ₁ Ω₁ →
        (∀ z ∈ Ω₁, ∀ u, fderiv ℝ Φ₁ z (Complex.I • u) = J (Φ₁ z) (fderiv ℝ Φ₁ z u)) →
        (∀ x ∈ A, Complex.piOfRealCLM ι x ∈ Ω₁ ∧ Φ₁ (Complex.piOfRealCLM ι x) = φ x) →
        ∃ (G : PartialDiffeomorph 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) 𝓘(ℝ, ι → ℂ)
            ((ι → ℝ) × (ι → ℝ)) (ι → ℂ) ∞) (Q : Set (ι → ℝ)),
          ⇑G = adaptedNormalBlend ρ J (Φ₁ ∘ (Complex.piEquivRealProdCLM ι).symm) β ∧
          K ×ˢ {0} ⊆ G.source ∧ G.target ⊆ S ∧ IsOpen Q ∧ K ⊆ Q ∧
          (∀ x ∈ Q, (x, 0) ∈ G.source ∧ G (x, 0) = ρ x) ∧
          (∀ x ∈ K, ∀ v w,
            fderiv ℝ G (x, 0) (-w, v) = J (G (x, 0)) (fderiv ℝ G (x, 0) (v, w))) ∧
          (∀ x ∈ K, fderiv ℝ ρ x = (fderiv ℝ G (x, 0)).comp (ContinuousLinearMap.inl ℝ _ _)) ∧
          ∀ p ∈ G.source, p.1 ∉ P →
            ∀ v w, fderiv ℝ G p (-w, v) = J (G p) (fderiv ℝ G p (v, w)) := by
  set E := Complex.piOfRealCLM ι
  have hJc : ∀ x ∈ B, ContinuousAt J (E x) := fun x hx ↦
    hJ.continuousOn.continuousAt (hΩ.mem_nhds (hBΩ x hx).1)
  obtain ⟨ε₁, hε₁, h₅⟩ := exists_pos_forall_lineMap_piOfRealCLM_injOn_and_isMaximalTotallyReal
    hB hJc hJB (hc.differentiable (by simp)) hc₀ hc₁ hL
  -- A radius that keeps a map near the real points of `B` inside `Ω ∩ S`.
  obtain ⟨r, hr, hrΩ⟩ := hB.exists_pos_forall_mem_of_norm_le (d := fun _ ↦ (0 : ℝ))
    continuousOn_const E.continuous.continuousOn (hΩ.inter hS) fun x hx _ ↦ hBΩ x hx
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨min ε₁ (min r (1 / (1 + L))), by positivity,
    fun φ U δ hU hcU hφ hδ hδε hφδ ρ hρ ↦ ?_⟩
  have hδ₁ : δ < ε₁ := hδε.trans_le (min_le_left _ _)
  have hδr : δ < r := hδε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδL : (1 + L) * δ < 1 := by
    have := hδε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rwa [lt_div_iff₀ (by positivity), mul_comm] at this
  obtain ⟨hinj, hmax, hval, hder⟩ : InjOn ρ B ∧
      (∀ x ∈ B, IsMaximalTotallyReal (J (ρ x)).toLinearMap
        (LinearMap.range (fderiv ℝ ρ x).toLinearMap)) ∧
      (∀ x, ‖ρ x - E x‖ ≤ δ) ∧ ∀ x, ‖fderiv ℝ (fun y ↦ ρ y - E y) x‖ ≤ (1 + L) * δ := by
    subst hρ
    exact h₅ φ δ hδ hδ₁ fun x hx ↦
      ⟨(hφ.contDiffAt (hU.mem_nhds (hcU hx))).differentiableAt (by simp), hφδ x hx⟩
  -- `ρ` is smooth: like `φ` on `U ⊇ tsupport c`, and equal to the inclusion near each point off
  -- `tsupport c`.
  have hρs : ContDiff ℝ ∞ ρ := contDiff_iff_contDiffAt.2 fun x ↦ by
    rw [hρ]
    exact E.contDiff.contDiffAt.lineMap_of_mem_tsupport
      (fun hx ↦ hφ.contDiffAt (hU.mem_nhds (hcU hx))) hc.contDiffAt
  have hρΩS : ∀ x ∈ B, ρ x ∈ Ω ∩ S := fun x hx ↦
    hrΩ x hx _ (by simpa using hr.le) (by rw [dist_eq_norm]; exact (hval x).trans hδr.le)
  have hρ0 : ∀ x, c x = 0 → ρ x = E x := fun x hx ↦ by simp [hρ, hx]
  refine ⟨hρs, hinj, hmax, hval, hder, hρ0, fun Φ₁ Ω₁ hΩ₁ hΦ₁ hΦ₁hol hΦA ↦ ?_⟩
  -- The derivative of `ρ` is within `(1 + L) * δ < 1` of the isometry `E`, so it is injective.
  have hDρ : ∀ x, Function.Injective (fderiv ℝ ρ x) := by
    intro x
    have hd : fderiv ℝ ρ x - E = fderiv ℝ (fun y ↦ ρ y - E y) x := by
      rw [fderiv_fun_sub (hρs.differentiable (by simp) x) E.differentiableAt, E.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hv₀ ↦
      ContinuousLinearMap.apply_add_ne_zero_of_forall_norm_le (f := E) (M := 1)
        (fun y ↦ by rw [one_mul, Complex.norm_piOfRealCLM_apply]) (by rwa [one_mul]) hv₀
        (w := (fderiv ℝ ρ x - E) v)
        (((fderiv ℝ ρ x - E).le_opNorm v).trans (by gcongr; exact hd ▸ hder x)) ?_
    simpa using hv
  refine exists_partialDiffeomorph_adaptedNormalBlend_comp_piEquivRealProdCLM_symm
    (U := ρ ⁻¹' Ω) (hΩ.preimage hρs.continuous) hΩ hΩ₁ hS hρs.contDiffOn hJ (fun _ h ↦ h) hK
    (fun x hx ↦ (hρΩS x (hKB hx)).1) (hinj.mono hKB) (fun x hx ↦ (hρΩS x (hKB hx)).2)
    (fun x hx ↦ hsq _ (hρΩS x (hKB hx)).1) (fun x _ ↦ hDρ x) (fun x hx ↦ hmax x (hKB hx))
    hβ.contDiffOn hP hβP hΦ₁ hΦ₁hol fun x hx hxβ ↦ ⟨(hΦA x (hKA ⟨hx, hxβ⟩)).1, ?_⟩
  filter_upwards [hA.mem_nhds (hKA ⟨hx, hxβ⟩)] with y hy
  rw [(hΦA y hy).2, hρ]
  simp [hcA y hy]

end InterpolatedChart

section ShiftPullback

open scoped Manifold ContDiff
open TopologicalSpace

variable {S : Opens (ι → ℂ)} {h : (ι → ℂ) ≃ₘ⟮𝓘(ℝ, ι → ℂ), 𝓘(ℝ, ι → ℂ)⟯ (ι → ℂ)}
  {C : Set (ι → ℂ)}

/-- Let `h` be a diffeomorphism of `ι → ℂ` that maps `S` onto itself, and `h_S` its restriction
to a diffeomorphism of `S` (Tau Ceti's `Diffeomorph.subtype`). At a point `y ∈ S`, the derivative
of `h_S` is that of `h`. -/
theorem mfderiv_subtype_apply_eq_fderiv (hhS : ∀ y, y ∈ S ↔ h y ∈ S) {y : ι → ℂ} (hy : y ∈ S)
    (v : ι → ℂ) :
    mfderiv 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, ι → ℂ) (h.subtype hhS) ⟨y, hy⟩ v = fderiv ℝ h y v := by
  refine (TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq (f := h.subtype hhS) (A := h)
    (funext fun y ↦ Diffeomorph.subtype_apply_coe _ _ y) _).trans ?_
  rw [mfderiv_eq_fderiv]
  -- `NormedSpace.fromTangentSpace` is the identity of `ι → ℂ` by definition.
  rfl

/-- Let `h` be a diffeomorphism of `ι → ℂ` that maps `S` onto itself, `h_S` its restriction to a
diffeomorphism of `S` (Tau Ceti's `Diffeomorph.subtype`), and `ρ'` the derivative of
`x' ↦ h (re x')` at a point `x` with `re x ∈ S`. Then the real subspace, the image of
`Complex.piOfRealCLM ι`, is maximal totally real for `h_S^* J` at `re x` exactly when the image
of `ρ'` is maximal totally real for `J` at `h_S (re x)`. -/
theorem isMaximalTotallyReal_pullback_subtype_range_piOfRealCLM_iff
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, ι → ℂ) S) (hhS : ∀ y, y ∈ S ↔ h y ∈ S)
    {x : ι → ℝ} (hxS : Complex.piOfRealCLM ι x ∈ S) {ρ' : (ι → ℝ) →L[ℝ] ι → ℂ}
    (hρ' : HasFDerivAt (fun x ↦ h (Complex.piOfRealCLM ι x)) ρ' x) :
    IsMaximalTotallyReal
        ((J.pullback (h.subtype hhS)).almostComplexStructureAt ⟨_, hxS⟩).toLinearMap
        (LinearMap.range (Complex.piOfRealCLM ι).toLinearMap) ↔
      IsMaximalTotallyReal (J.almostComplexStructureAt (h.subtype hhS ⟨_, hxS⟩)).toLinearMap
        (LinearMap.range ρ'.toLinearMap) := by
  have hd : ρ' = (fderiv ℝ h (Complex.piOfRealCLM ι x)).comp (Complex.piOfRealCLM ι) :=
    hρ'.unique (((mdifferentiable_iff_differentiable.1 (h.mdifferentiable (by simp))) _
      ).hasFDerivAt.comp x (Complex.piOfRealCLM ι).hasFDerivAt)
  have hdv (v : ι → ℝ) : mfderiv 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, ι → ℂ) (h.subtype hhS) ⟨_, hxS⟩
      (Complex.piOfRealCLM ι v) = ρ' v := by
    rw [mfderiv_subtype_apply_eq_fderiv, hd, ContinuousLinearMap.comp_apply]
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    SmoothAlmostComplexStructure.isMaximalTotallyReal_pullback_iff]
  congr! 2
  ext w
  simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, (hdv v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, hdv v⟩

/-- Let `h` be a diffeomorphism of `ι → ℂ` that maps `S` onto itself, and `h_S` its restriction
to a diffeomorphism of `S` (Tau Ceti's `Diffeomorph.subtype`). At a point `y ∈ S`, the derivative
of `h` at `y` carries the pullback `h_S^* J` at `y` to `J` at `h_S y`. -/
theorem fderiv_apply_pullback_subtype_apply (J : SmoothAlmostComplexStructure 𝓘(ℝ, ι → ℂ) S)
    (hhS : ∀ y, y ∈ S ↔ h y ∈ S) {y : ι → ℂ} (hy : y ∈ S) (v : ι → ℂ) :
    fderiv ℝ h y (J.pullback (h.subtype hhS) ⟨y, hy⟩ v) =
      J (h.subtype hhS ⟨y, hy⟩) (fderiv ℝ h y v) := by
  exact (mfderiv_subtype_apply_eq_fderiv hhS hy _).symm.trans
    ((SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _ _).trans
      (congrArg (J (h.subtype hhS ⟨y, hy⟩)) (mfderiv_subtype_apply_eq_fderiv hhS hy v)))

/-- **Pulling the structure back so that the real points become totally real.** Let `h` be a
diffeomorphism of `ι → ℂ` that is the identity off a compact set `C ⊆ S`, and so maps `S` onto
itself (`hhS`, which follows from Tau Ceti's `Function.Injective.apply_mem_iff_of_eq_self`), and
let `h_S` be its restriction to a diffeomorphism of `S` (Tau Ceti's `Diffeomorph.subtype`).
Let `J₁'` be a smooth almost complex structure on `S` that
agrees with `J₁` off a compact set `Z₁` and is integrable on an open set `O₁ ⊇ U \ Z₁`. Let
`X` be a set of `ι → ℝ` such that, at each `x ∈ X`, the point `ρ x = h (re x)` lies in `O₁` and
the image of `ρ' x`, the derivative of `x ↦ h (re x)`, is maximal totally real for `J₁'`.

Then the pullback `h_S^* J₁'` agrees with `J₁` off a compact set `Z₁''` whose image in `ι → ℂ`
lies in `Z₁ ∪ C`, and is integrable on an open set `O₁'' ⊇ U \ Z₁''` that contains the real
points `re x`, `x ∈ X`; at these points, the real subspace, the image of
`Complex.piOfRealCLM ι`, is maximal totally real for `h_S^* J₁'`. -/
theorem exists_isIntegrable_isMaximalTotallyReal_range_piOfRealCLM_pullback
    {J₁ J₁' : SmoothAlmostComplexStructure 𝓘(ℝ, ι → ℂ) S} {Z₁ : Set S} (hZ₁ : IsCompact Z₁)
    (hJ₁' : ∀ y ∉ Z₁, J₁'.almostComplexStructureAt y = J₁.almostComplexStructureAt y)
    {U O₁ : Opens S} (hUO₁ : (U : Set S) \ Z₁ ⊆ O₁) (hO₁ : (J₁'.restrictOpen O₁).IsIntegrable)
    (hC : IsCompact C) (hCS : C ⊆ S) (hhC : ∀ y ∉ C, h y = y)
    (hhS : ∀ y, y ∈ S ↔ h y ∈ S)
    {X : Set (ι → ℝ)} {ρ : (ι → ℝ) → ι → ℂ} {ρ' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℂ}
    (hXS : ∀ x ∈ X, ρ x ∈ S) (hhρ : ∀ x ∈ X, h (Complex.piOfRealCLM ι x) = ρ x)
    (hρ' : ∀ x ∈ X, HasFDerivAt (fun x ↦ h (Complex.piOfRealCLM ι x)) (ρ' x) x)
    (hXO₁ : ∀ x (hx : x ∈ X), (⟨ρ x, hXS x hx⟩ : S) ∈ O₁)
    (hρJ : ∀ x (hx : x ∈ X), IsMaximalTotallyReal
      (J₁'.almostComplexStructureAt ⟨ρ x, hXS x hx⟩).toLinearMap
      (LinearMap.range (ρ' x).toLinearMap)) :
    ∃ (Z₁'' : Set S) (O₁'' : Opens S), IsCompact Z₁'' ∧
      Subtype.val '' Z₁'' ⊆ Subtype.val '' Z₁ ∪ C ∧
      (∀ y ∉ Z₁'', (J₁'.pullback (h.subtype hhS)).almostComplexStructureAt y =
        J₁.almostComplexStructureAt y) ∧
      (U : Set S) \ Z₁'' ⊆ O₁'' ∧
      ((J₁'.pullback (h.subtype hhS)).restrictOpen O₁'').IsIntegrable ∧
      ∀ x ∈ X, ∃ hx : Complex.piOfRealCLM ι x ∈ S, (⟨_, hx⟩ : S) ∈ O₁'' ∧
        IsMaximalTotallyReal
          ((J₁'.pullback (h.subtype hhS)).almostComplexStructureAt ⟨_, hx⟩).toLinearMap
          (LinearMap.range (Complex.piOfRealCLM ι).toLinearMap) := by
  set hS := h.subtype hhS
  have hShC : ∀ y : S, (y : ι → ℂ) ∉ C → hS y = y := fun y hy ↦
    Subtype.ext ((Diffeomorph.subtype_apply_coe _ _ y).trans (hhC y hy))
  set Z₁'' : Set S := hS ⁻¹' Z₁ ∪ Subtype.val ⁻¹' C
  -- `h_S` moves no point off `C`, so a point of `Z₁''` off `C` is in `Z₁`.
  have hZ₁'' : ∀ y ∈ hS ⁻¹' Z₁, (y : ι → ℂ) ∉ C → y ∈ Z₁ := fun y hy hyC ↦ hShC y hyC ▸ hy
  refine ⟨Z₁'', ⟨hS ⁻¹' O₁, O₁.isOpen.preimage hS.continuous⟩,
    ((hS.toHomeomorph.isCompact_preimage).2 hZ₁).union
      (Subtype.isCompact_iff.2 (by
        rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])])),
    ?_, fun y hy ↦ ?_, fun y hy ↦ ?_,
    hO₁.pullback_restrictOpen_of_mapsTo hS fun _ hy ↦ hy, fun x hx ↦ ?_⟩
  · rintro _ ⟨y, hy | hy, rfl⟩
    · by_cases hyC : (y : ι → ℂ) ∈ C
      · exact Or.inr hyC
      · exact Or.inl ⟨y, hZ₁'' y hy hyC, rfl⟩
    · exact Or.inr hy
  · ext v
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    refine congrFun (SmoothAlmostComplexStructure.pullback_apply_eq_of_notMem hS
      (fun z hz ↦ funext fun w ↦ ?_) (hC.isClosed.preimage continuous_subtypeVal) hShC hy) v
    simpa using LinearMap.congr_fun (congrArg AlmostComplexStructure.toLinearMap (hJ₁' z hz)) w
  · -- Off `Z₁''`, `h_S` fixes the point, which lies in `U \ Z₁ ⊆ O₁`.
    have hyC : (y : ι → ℂ) ∉ C := fun h ↦ hy.2 (Or.inr h)
    rw [Opens.coe_mk, mem_preimage, hShC y hyC]
    exact hUO₁ ⟨hy.1, fun h ↦ hy.2 (Or.inl (by rwa [Set.mem_preimage, hShC y hyC]))⟩
  · -- `h` sends `re x` to `ρ x`, and its differential there sends the real subspace onto the
    -- image of `ρ' x`.
    have hxS : Complex.piOfRealCLM ι x ∈ S := (hhS _).2 ((hhρ x hx).symm ▸ hXS x hx)
    have hp : hS ⟨_, hxS⟩ = ⟨ρ x, hXS x hx⟩ :=
      Subtype.ext ((Diffeomorph.subtype_apply_coe _ _ _).trans (hhρ x hx))
    refine ⟨hxS, by rw [Opens.mem_mk, mem_preimage, hp]; exact hXO₁ x hx, ?_⟩
    rw [isMaximalTotallyReal_pullback_subtype_range_piOfRealCLM_iff J₁' hhS hxS (hρ' x hx), hp]
    exact hρJ x hx

end ShiftPullback

section Assembled

open scoped Manifold ContDiff
open TopologicalSpace

/-- **The integrable structure near the real disc, for every `C¹`-close datum.** Let `S` be an
open set of `ι → ℂ` with a smooth almost complex structure `J₁`, given by a field `J` of linear
maps smooth on `S`, a two-form `σ` compatible with `J₁`, and an open set `U₀` of `S` on which
`J₁` is integrable. Let `K ⊆ B` be compact sets of `ι → ℝ` with the real points `re x` of `B` in
`S` and maximal totally real for `J (re x)`, and `X ⊆ B` compact. Let `c` be a smooth compactly
supported cut-off with values in `[0, 1]` and derivative of norm at most `L`, `β` a smooth cut-off
equal to `1` off a closed set `P`, with `c = 1` on an open set `A ⊇ K ∩ tsupport β`, `X ∩ P ⊆ K`,
and `re x ∈ U₀` for `x ∈ B` off the interior of `P`. Let `μ` be a smooth compactly supported
function with `μ 0 = 1`, and `O` an open set of `ι → ℂ` that contains `re '' K` and every
point whose real part lies in `tsupport c` and whose imaginary part lies in `tsupport μ`; these
points are also assumed to lie in `S`. Last, let `𝒯` be a set of pairs of a point and a linear
map of `ι → ℂ` that is a neighbourhood of `(re x, J (re x))` for each `x ∈ X`.

Then there is `ε > 0` such that, for every `0 ≤ δ < ε`, every map `φ` smooth on an open set
containing `tsupport c` and within `δ` of the inclusion of the real points there in value and
derivative, and every `Φ₁` smooth and holomorphic for `J` on an open `Ω₁`, with `re x ∈ Ω₁` and
`Φ₁ (re x) = φ x` for `x ∈ A`, there are a smooth almost complex structure `J₁''` on `S`, a
compact set `Z` with image in `O` off which `J₁'' = J₁`, and an open set `O₁ ⊇ U₀ \ Z` on which
`J₁''` is integrable, such that at each `x ∈ X` the point `re x` lies in `O₁` and the real
subspace, the image of `Complex.piOfRealCLM ι`, is maximal totally real for `J₁''` there, and the
pair `(re x, J₁'' (re x))` lies in `𝒯`: so `J₁''` is as close to `J` along the real points of `X`
as `𝒯` asks.

The structure `J₁''` is the pullback, by `SymplecticGeometry.shiftRealPoints ρ μ`, of the Cayley
cut-off of `exists_tames_isIntegrable_isMaximalTotallyReal_range` for the interpolated disc `ρ`
and the blended chart of
`exists_pos_forall_lineMap_piOfRealCLM_exists_partialDiffeomorph_adaptedNormalBlend`. -/
theorem exists_pos_forall_exists_isIntegrable_isMaximalTotallyReal_range_piOfRealCLM
    {S : Opens (ι → ℂ)} {J₁ : SmoothAlmostComplexStructure 𝓘(ℝ, ι → ℂ) S}
    {σ : SmoothTwoForm 𝓘(ℝ, ι → ℂ) S} (hσ : σ.Compatible J₁)
    {J : (ι → ℂ) → (ι → ℂ) →L[ℝ] ι → ℂ} (hJ₁ : ∀ (y : S) (v : ι → ℂ), J₁ y v = J y v)
    (hJ : ContDiffOn ℝ ∞ J S) {U₀ : Opens S} (hU₀ : (J₁.restrictOpen U₀).IsIntegrable)
    {B K X : Set (ι → ℝ)} (hB : IsCompact B) (hK : IsCompact K) (hKB : K ⊆ B) (hXB : X ⊆ B)
    (hX : IsCompact X)
    (hBS : ∀ x ∈ B, Complex.piOfRealCLM ι x ∈ S)
    (hJB : ∀ x ∈ B, IsMaximalTotallyReal (J (Complex.piOfRealCLM ι x)).toLinearMap
      (LinearMap.range (Complex.piOfRealCLM ι).toLinearMap))
    {c : (ι → ℝ) → ℝ} {L : ℝ} (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hc₀ : ∀ x, 0 ≤ c x) (hc₁ : ∀ x, c x ≤ 1) (hL : ∀ x, ‖fderiv ℝ c x‖ ≤ L)
    {β : (ι → ℝ) → ℝ} {P A : Set (ι → ℝ)} (hβ : ContDiff ℝ ∞ β) (hP : IsClosed P)
    (hβP : ∀ x ∉ P, β x = 1) (hA : IsOpen A) (hKA : K ∩ tsupport β ⊆ A)
    (hcA : ∀ x ∈ A, c x = 1) (hXPK : X ∩ P ⊆ K)
    (hBU : ∀ x (hx : x ∈ B), x ∉ interior P → (⟨_, hBS x hx⟩ : S) ∈ U₀)
    {μ : (ι → ℝ) → ℝ} (hμ : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ) (hμ0 : μ 0 = 1)
    {O : Set (ι → ℂ)} (hO : IsOpen O) (hKO : ∀ x ∈ K, Complex.piOfRealCLM ι x ∈ O)
    (hcμ : ∀ z : ι → ℂ, (fun i ↦ (z i).re) ∈ tsupport c → (fun i ↦ (z i).im) ∈ tsupport μ →
      z ∈ S ∧ z ∈ O)
    {𝒯 : Set ((ι → ℂ) × ((ι → ℂ) →L[ℝ] ι → ℂ))}
    (h𝒯 : ∀ x ∈ X, 𝒯 ∈ 𝓝 (Complex.piOfRealCLM ι x, J (Complex.piOfRealCLM ι x))) :
    ∃ ε > 0, ∀ (φ : (ι → ℝ) → ι → ℂ) (U : Set (ι → ℝ)) (δ : ℝ), IsOpen U → tsupport c ⊆ U →
      ContDiffOn ℝ ∞ φ U → 0 ≤ δ → δ < ε →
      (∀ x ∈ tsupport c, ‖fderiv ℝ φ x - Complex.piOfRealCLM ι‖ ≤ δ ∧
        ‖φ x - Complex.piOfRealCLM ι x‖ ≤ δ) →
      ∀ (Φ₁ : (ι → ℂ) → ι → ℂ) (Ω₁ : Set (ι → ℂ)), IsOpen Ω₁ → ContDiffOn ℝ ∞ Φ₁ Ω₁ →
        (∀ z ∈ Ω₁, ∀ u, fderiv ℝ Φ₁ z (Complex.I • u) = J (Φ₁ z) (fderiv ℝ Φ₁ z u)) →
        (∀ x ∈ A, Complex.piOfRealCLM ι x ∈ Ω₁ ∧ Φ₁ (Complex.piOfRealCLM ι x) = φ x) →
        ∃ (J₁'' : SmoothAlmostComplexStructure 𝓘(ℝ, ι → ℂ) S) (Z : Set S) (O₁ : Opens S),
          IsCompact Z ∧ Subtype.val '' Z ⊆ O ∧
          (∀ y ∉ Z, J₁''.almostComplexStructureAt y = J₁.almostComplexStructureAt y) ∧
          (U₀ : Set S) \ Z ⊆ O₁ ∧ (J₁''.restrictOpen O₁).IsIntegrable ∧
          ∀ x ∈ X, ∃ hx : Complex.piOfRealCLM ι x ∈ S, (⟨_, hx⟩ : S) ∈ O₁ ∧
            IsMaximalTotallyReal (J₁''.almostComplexStructureAt ⟨_, hx⟩).toLinearMap
              (LinearMap.range (Complex.piOfRealCLM ι).toLinearMap) ∧
            (Complex.piOfRealCLM ι x,
              (J₁''.toEndomorphism ⟨_, hx⟩ : (ι → ℂ) →L[ℝ] ι → ℂ)) ∈ 𝒯 := by
  set E := Complex.piOfRealCLM ι
  have hsq : ∀ y ∈ (S : Set (ι → ℂ)), ∀ v, J y (J y v) = -v := fun y hy v ↦ by
    have := J₁.apply_apply ⟨y, hy⟩ v
    rwa [hJ₁, hJ₁] at this
  -- The `ε` of steps 5 and 6, and that of the shift of the real points.
  obtain ⟨ε₁, hε₁, h56⟩ :=
    exists_pos_forall_lineMap_piOfRealCLM_exists_partialDiffeomorph_adaptedNormalBlend
      S.isOpen S.isOpen hJ hsq hB hK hKB (fun x hx ↦ ⟨hBS x hx, hBS x hx⟩) hJB hc hc₀ hc₁ hL hβ
      hP hβP hA hKA hcA
  obtain ⟨ε₂, hε₂, h8⟩ :=
    exists_pos_forall_exists_diffeomorph_coe_eq_shiftRealPoints (k := ∞) (by simp) hμ hμc
  -- The margin `η` that keeps a conjugate of `J` near the real points of `X` inside `𝒯`, and
  -- bounds `M`, `M'` for `μ` and its derivative, which control the derivative of the shift.
  have hJc : ∀ y ∈ E '' X, ContinuousAt J y := by
    rintro _ ⟨x, hx, rfl⟩
    exact hJ.continuousOn.continuousAt (S.isOpen.mem_nhds (hBS x (hXB hx)))
  obtain ⟨η, hη, h𝒯η⟩ := (hX.image E.continuous).exists_pos_forall_symm_comp_comp_mem hJc
    (by rintro _ ⟨x, hx, rfl⟩; exact h𝒯 x hx)
  obtain ⟨M, hM⟩ := hμ.continuous.bounded_above_of_compact_support hμc
  obtain ⟨M', hM'⟩ := (hμ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hμc.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  -- Radii that keep a map near the inclusion inside `S`, `U₀` and `O` where it should be.
  obtain ⟨r₁, hr₁, hr₁S⟩ := hB.exists_pos_forall_mem_of_norm_le (d := fun _ ↦ (0 : ℝ))
    continuousOn_const E.continuous.continuousOn S.isOpen fun x hx _ ↦ hBS x hx
  obtain ⟨r₂, hr₂, hr₂U⟩ := (hB.diff isOpen_interior).exists_pos_forall_mem_of_norm_le
    (d := fun _ ↦ (0 : ℝ)) continuousOn_const E.continuous.continuousOn
    (S.isOpen.isOpenMap_subtypeVal _ U₀.isOpen)
    fun x hx _ ↦ ⟨⟨E x, hBS x hx.1⟩, hBU x hx.1 hx.2, rfl⟩
  obtain ⟨r₃, hr₃, hr₃O⟩ := hK.exists_pos_forall_mem_of_norm_le (d := fun _ ↦ (0 : ℝ))
    continuousOn_const E.continuous.continuousOn hO fun x hx _ ↦ hKO x hx
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨min ε₁ (min r₁ (min r₂ (min r₃ (min (ε₂ / (1 + L)) (η / (M * (1 + L) + M' + 1)))))),
    by positivity,
    fun φ U δ hU hcU hφ hδ hδε hφδ Φ₁ Ω₁ hΩ₁ hΦ₁ hΦhol hΦA ↦ ?_⟩
  simp only [lt_min_iff] at hδε
  obtain ⟨hδ₁, hδr₁, hδr₂, hδr₃, hδ₂, hδ₃⟩ := hδε
  -- Steps 5 and 6: the interpolated disc `ρ` and the blended chart `G`.
  set ρ := fun x ↦ AffineMap.lineMap (E x) (φ x) (c x)
  obtain ⟨hρs, hinj, hmax, hval, hder, hρ0, hG⟩ := h56 φ U δ hU hcU hφ hδ hδ₁ hφδ ρ rfl
  obtain ⟨G, Q, -, -, -, hQ, hKQ, hQG, hGK, hρG, hGP⟩ := hG Φ₁ Ω₁ hΩ₁ hΦ₁ hΦhol hΦA
  have hρS : ∀ x ∈ B, ρ x ∈ S := fun x hx ↦
    hr₁S x hx _ (by simpa using hr₁.le) (by rw [dist_eq_norm]; exact (hval x).trans hδr₁.le)
  have hXU : ∀ x (hx : x ∈ X), x ∉ P → (⟨ρ x, hρS x (hXB hx)⟩ : S) ∈ U₀ := fun x hx hxP ↦ by
    obtain ⟨y, hy, hyx⟩ := hr₂U x ⟨hXB hx, fun h ↦ hxP (interior_subset h)⟩ _
      (by simpa using hr₂.le) (by rw [dist_eq_norm]; exact (hval x).trans hδr₂.le)
    exact (Subtype.ext hyx : y = ⟨ρ x, _⟩) ▸ hy
  have hρO : ρ '' K ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact hr₃O x hx _ (by simpa using hr₃.le) (by rw [dist_eq_norm]; exact (hval x).trans hδr₃.le)
  -- Step 7: the Cayley cut-off `J₁'` from `J₁` towards the pushforward by `G`.
  obtain ⟨J₁', Z₁, O₁, -, hZ₁, hZ₁O, hJ₁', hUO₁, hO₁, hXO₁⟩ :=
    exists_tames_isIntegrable_isMaximalTotallyReal_range (G := G) hσ hJ₁ hP hQ
      (fun p hp _ hpP ↦ hGP p hp hpP) hU₀ hB hK hKB hKQ hXB hXPK (ρ' := fderiv ℝ ρ)
      hρs.continuous.continuousOn hinj hρS (fun x hx ↦ hQG x hx.2) hGK
      (fun x hx ↦ hρG x (hXPK hx)) (fun x hx _ ↦ hmax x (hXB hx)) hXU hO hρO
  -- Step 8: the shift `h` of the real points onto `ρ`, the identity off a compact `C ⊆ S ∩ O`.
  have hder₂ : (1 + L) * δ ≤ ε₂ := by
    rw [lt_div_iff₀ (by positivity), mul_comm] at hδ₂
    exact hδ₂.le
  obtain ⟨e, he⟩ := h8 ρ (hρs.sub E.contDiff)
    (fun x ↦ (hval x).trans (hδ₂.le.trans (div_le_self hε₂.le (by linarith))))
    fun x ↦ (hder x).trans hder₂
  have hsupp : tsupport (fun x ↦ ρ x - E x) ⊆ tsupport c :=
    closure_mono fun x hx h0 ↦ hx (sub_eq_zero.2 (hρ0 x h0))
  set C : Set (ι → ℂ) := {z | (fun i ↦ (z i).re) ∈ tsupport (fun x ↦ ρ x - E x) ∧
    (fun i ↦ (z i).im) ∈ tsupport μ}
  have hCc : IsCompact C := isCompact_shiftRealPoints_support
    (hcc.mono' ((subset_tsupport _).trans hsupp)) hμc
  have hCSO : ∀ z ∈ C, z ∈ S ∧ z ∈ O := fun z hz ↦ hcμ z (hsupp hz.1) hz.2
  have hhC : ∀ y ∉ C, e y = y := fun y hy ↦ by
    rw [he]
    exact shiftRealPoints_eq_self_of_notMem hy
  have hhS : ∀ y, y ∈ S ↔ e y ∈ S := fun y ↦
    (e.injective.apply_mem_iff_of_eq_self hhC (fun z hz ↦ (hCSO z hz).1) y).symm
  have hhρ : (fun x ↦ e (E x)) = ρ := funext fun x ↦ by
    rw [he]
    exact shiftRealPoints_ofReal hμ0 x
  obtain ⟨Z, O₁'', hZ, hZC, hJZ, hUZ, hO₁'', hX''⟩ :=
    exists_isIntegrable_isMaximalTotallyReal_range_piOfRealCLM_pullback hZ₁ hJ₁' hUO₁ hO₁ hCc
      (fun z hz ↦ (hCSO z hz).1) hhC hhS (X := X) (ρ := ρ) (fun x hx ↦ hρS x (hXB hx))
      (fun x _ ↦ congrFun hhρ x)
      (fun x _ ↦ hhρ ▸ (hρs.differentiable (by simp) x).hasFDerivAt)
      (fun x hx ↦ (hXO₁ x hx).1) fun x hx ↦ (hXO₁ x hx).2.1
  refine ⟨_, Z, O₁'', hZ, fun z hz ↦ ?_, hJZ, hUZ, hO₁'', fun x hx ↦ ?_⟩
  · rcases hZC hz with hz | hz
    · exact hZ₁O hz
    · exact (hCSO z hz).2
  obtain ⟨hxS, hxO, hxmax⟩ := hX'' x hx
  refine ⟨hxS, hxO, hxmax, ?_⟩
  -- Step 9: at `re x` the pullback is `A⁻¹ ∘ J (ρ x) ∘ A`, with `A` the derivative of the shift
  -- there, which lies within `M * (1 + L) * δ + M' * δ ≤ η` of the identity.
  let A : (ι → ℂ) ≃L[ℝ] ι → ℂ := e.mfderivToContinuousLinearEquiv (by simp) (E x)
  have hA : (A : (ι → ℂ) →L[ℝ] ι → ℂ) = fderiv ℝ e (E x) :=
    (e.mfderivToContinuousLinearEquiv_coe (by simp)).trans mfderiv_eq_fderiv
  have hre : Complex.piReCLM ι (E x) = x := by
    ext i
    simp [E, Complex.piReCLM_apply, Complex.piOfRealCLM_apply]
  have him : Complex.piImCLM ι (E x) = 0 := by
    ext i
    simp [E, Complex.piImCLM_apply, Complex.piOfRealCLM_apply]
  have hδη : δ * (M * (1 + L) + M' + 1) < η := by
    rwa [lt_div_iff₀ (by positivity)] at hδ₃
  have hδM := mul_nonneg hδ hM0
  have hδM' := mul_nonneg hδ hM'0
  have hδML := mul_nonneg hδM hL₀
  have hAη : ‖(A : (ι → ℂ) →L[ℝ] ι → ℂ) - ContinuousLinearMap.id ℝ (ι → ℂ)‖ ≤ η := by
    rw [hA, he]
    refine (norm_fderiv_shiftRealPoints_sub_id_le (z := E x) (a := δ) (b := (1 + L) * δ)
      (M := M) (M' := M')
      (by rw [hre]; exact (hρs.sub E.contDiff).differentiable (by simp) x)
      (hμ.differentiable (by simp) _) (by rw [hre]; exact hval x) (by rw [hre]; exact hder x)
      (by rw [him]; simpa using hM 0) (hM' _)).trans ?_
    nlinarith
  have hρη : ‖ρ x - E x‖ ≤ η := (hval x).trans (by nlinarith)
  have hp : e.subtype hhS ⟨E x, hxS⟩ = ⟨ρ x, hρS x (hXB hx)⟩ :=
    Subtype.ext ((Diffeomorph.subtype_apply_coe _ _ _).trans (congrFun hhρ x))
  have hv (v : ι → ℂ) : J₁'.pullback (e.subtype hhS) ⟨E x, hxS⟩ v = A.symm (J (ρ x) (A v)) := by
    have hAv (w : ι → ℂ) : A w = fderiv ℝ e (E x) w := by
      rw [← hA, ContinuousLinearEquiv.coe_coe]
    refine A.eq_symm_apply.2 ((hAv _).trans
      ((fderiv_apply_pullback_subtype_apply J₁' hhS hxS v).trans ?_))
    exact (J₁'.apply_congr hp _).trans
      (((SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ _ _).symm.trans
        ((hXO₁ x hx).2.2 _)).trans (congrArg (J (ρ x)) (hAv v).symm))
  have hconj : ((J₁'.pullback (e.subtype hhS)).toEndomorphism ⟨E x, hxS⟩ :
      (ι → ℂ) →L[ℝ] ι → ℂ) =
      (A.symm : (ι → ℂ) →L[ℝ] ι → ℂ) ∘L J (ρ x) ∘L (A : (ι → ℂ) →L[ℝ] ι → ℂ) :=
    ContinuousLinearMap.ext hv
  rw [hconj]
  exact h𝒯η (E x) ⟨x, hx, rfl⟩ (ρ x) hρη A hAη

end Assembled

end SymplecticGeometry

end
