/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.MetricSpace.Thickening
public import SymplecticGeometry.Analysis.Complex.Pi
public import TauCeti.LinearAlgebra.TotallyReal.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pushforward
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.RealPoints
import SymplecticGeometry.LinearAlgebra.Complex.Finrank
import SymplecticGeometry.LinearAlgebra.TotallyReal.Finrank
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Tames
import TauCeti.Analysis.Normed.Module.TotallyReal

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

## Main results

* `SymplecticGeometry.exists_pos_injOn_and_isMaximalTotallyReal_of_near_piOfRealCLM`: maps
  `C¹`-close to the inclusion of the real points are injective and maximal totally real. The
  injectivity is `SymplecticGeometry.injOn_of_hasFDerivAt_of_norm_sub_ofReal_le`, the total
  reality Tau Ceti's `TauCeti.exists_pos_isMaximalTotallyReal_range_of_continuousOn`, which
  perturbs the subspace and the linear structure together.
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
* `exists_pos_image_cthickening_subset_and_exists_contMDiff_cutoff`, in `SymplecticGeometry`:
  given an open set `T` of `S` around the image under `G` of a compact `K ×ˢ {0}`, a radius
  `δ` and a smooth weight `κ` on `S`, equal to `1` near the image of the closed
  `δ`-thickening of `K ×ˢ {0}` and with compact support inside `T` and inside the image of the
  open `2 δ`-thickening; the weight is the restriction of Tau Ceti's
  `IsCompact.exists_contDiff_cutoff` on `W`.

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
    · rw [← Complex.piOfRealCLM_apply]
      exact (hρB x hx).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · intro x hx
    refine hrad x hx (ρ' x) (J (ρ x)) ((hρ' x (hBU hx)).trans_le ?_) ?_
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [← dist_eq_norm, dist_comm]
      refine hJη ?_ (mem_image_of_mem A hx)
      rw [dist_eq_norm, norm_sub_rev]
      exact (hρB x hx).trans_le ((min_le_right _ _).trans (min_le_left _ _))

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
  have hint (u : V × V) : J₁ (Φ p) (fderiv ℝ G p u) =
      fderiv ℝ G p (AlmostComplexStructure.product V u) := by
    rw [AlmostComplexStructure.product_apply, hG, hJ, hpt]
  have key := Φ.eq_pushforwardEndomorphism_of_mfderiv_apply
    (AlmostComplexStructure.product V).constSmooth hsrc (A := J₁.toEndomorphism _) fun u ↦ by
      rw [hmf, hmf]
      exact (hint u).trans
        (congrArg (fderiv ℝ G p) (AlmostComplexStructure.constSmooth_apply _ p u).symm)
  -- Move from the point `Φ p` of `S` to `⟨G p, hpS⟩`.
  have hmove : ∀ y : S, y = Φ p →
      Φ.pushforwardEndomorphism (AlmostComplexStructure.product V).constSmooth y v = J₁ y v := by
    rintro y rfl
    exact (congrArg (fun A : W →L[ℝ] W ↦ A v) key).symm
  exact hmove _ hpt.symm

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

/-- **The radius and the weight of the cut-off near the image of a compact set.** Let `K ⊆ V` be
compact with `K ×ˢ {0}` in the source of `G`, and let `T` be an open set of points of an open set
`S` of `W` that contains every `G (x, 0)`, `x ∈ K`. Then there is `δ > 0` such that the closed
`2 δ`-thickening of `K ×ˢ {0}` lies in the source of `G` with its image under `G` in `T`, and a
smooth function `κ` on `S` with values in `[0, 1]` that is `1` on a neighbourhood of the image under
`G` of the closed `δ`-thickening of `K ×ˢ {0}`, whose closed support is compact and lies in `T`
and in the image under `G` of the open `2 δ`-thickening of `K ×ˢ {0}`. -/
theorem exists_pos_image_cthickening_subset_and_exists_contMDiff_cutoff {K : Set V}
    (hK : IsCompact K) (hKG : K ×ˢ {(0 : V)} ⊆ G.source) {T : Set S} (hT : IsOpen T)
    (hKT : G '' (K ×ˢ {(0 : V)}) ⊆ (↑) '' T) :
    ∃ δ > 0, cthickening (2 * δ) (K ×ˢ {(0 : V)}) ⊆ G.source ∧
      G '' cthickening (2 * δ) (K ×ˢ {(0 : V)}) ⊆ (↑) '' T ∧
      ∃ κ : S → ℝ, ContMDiff 𝓘(ℝ, W) 𝓘(ℝ) ∞ κ ∧ (∀ y, κ y ∈ Icc (0 : ℝ) 1) ∧
        (∀ᶠ y in 𝓝ˢ ((↑) ⁻¹' (G '' cthickening δ (K ×ˢ {(0 : V)}))), κ y = 1) ∧
        HasCompactSupport κ ∧ tsupport κ ⊆ T ∧
        tsupport κ ⊆ (↑) ⁻¹' (G '' thickening (2 * δ) (K ×ˢ {(0 : V)})) := by
  set K₀ := K ×ˢ {(0 : V)}
  have hK₀ : IsCompact K₀ := hK.prod isCompact_singleton
  have hGc := G.toOpenPartialHomeomorph.continuousOn
  have hTW : IsOpen ((↑) '' T : Set W) := S.isOpen.isOpenMap_subtypeVal _ hT
  -- The radius: twice it keeps the closed thickening in the source and its image in `T`.
  obtain ⟨ε, hε, hεU⟩ := hK₀.exists_cthickening_subset_open
    (hGc.isOpen_inter_preimage G.open_source hTW)
    (fun p hp ↦ ⟨hKG hp, hKT (mem_image_of_mem G hp)⟩)
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ > 0, ε = 2 * δ := ⟨ε / 2, by positivity, by ring⟩
  have hsrc : cthickening (2 * δ) K₀ ⊆ G.source := fun p hp ↦ (hεU hp).1
  have himT : G '' cthickening (2 * δ) K₀ ⊆ (↑) '' T :=
    image_subset_iff.2 fun p hp ↦ (hεU hp).2
  refine ⟨δ, hδ, hsrc, himT, ?_⟩
  -- The weight: a smooth cut-off on `W` between the two images, restricted to `S`.
  have hδ2 : δ ≤ 2 * δ := by linarith
  have hC : IsCompact (G '' cthickening δ K₀) :=
    hK₀.cthickening.image_of_continuousOn
      (hGc.mono ((cthickening_mono hδ2 _).trans hsrc))
  have hO : IsOpen (G '' thickening (2 * δ) K₀ ∩ (↑) '' T) :=
    (G.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_thickening
      ((thickening_subset_cthickening _ _).trans hsrc)).inter hTW
  have hCO : G '' cthickening δ K₀ ⊆ G '' thickening (2 * δ) K₀ ∩ (↑) '' T :=
    subset_inter (image_mono (cthickening_subset_thickening' (by positivity) (by linarith) _))
      ((image_mono (cthickening_mono hδ2 _)).trans himT)
  obtain ⟨ψ, hψ, hψr, hψ1, hψc, hψs⟩ := hC.exists_contDiff_cutoff hO hCO
  have hts : tsupport (ψ ∘ (↑) : S → ℝ) ⊆ (↑) ⁻¹' tsupport ψ :=
    closure_minimal (fun y hy ↦ subset_tsupport _ hy)
      ((isClosed_tsupport ψ).preimage continuous_subtypeVal)
  have hTs : (↑) ⁻¹' tsupport ψ ⊆ T := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := (hψs hy).2
    exact Subtype.val_injective hzy ▸ hz
  refine ⟨ψ ∘ (↑), (contMDiff_iff_contDiff.2 hψ).comp contMDiff_subtypeVal,
    fun y ↦ hψr (mem_range_self _), ?_, ?_, hts.trans hTs, fun y hy ↦ (hψs (hts hy)).1⟩
  · exact Filter.eventually_of_mem
      ((isOpen_interior.preimage continuous_subtypeVal).mem_nhdsSet.2 fun y hy ↦ hψ1 hy)
      fun y hy ↦ interior_subset hy
  · refine IsCompact.of_isClosed_subset ?_ (isClosed_tsupport _) hts
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.2 fun z hz ↦ ?_]
    · exact hψc
    · obtain ⟨y, -, rfl⟩ := (hψs hz).2
      exact y.property

end Pushforward

end SymplecticGeometry

end
