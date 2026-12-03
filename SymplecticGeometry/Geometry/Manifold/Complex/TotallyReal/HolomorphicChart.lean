/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.RealPoints
import SymplecticGeometry.Analysis.Normed.Operator.ComplexExtension
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.InverseFunction
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# A holomorphic chart near a compact set of real points

Let `M` be a complex manifold modelled on `𝓘(ℂ, E)`, with `E` of complex dimension `n`, and let
`φ : (ι → ℝ) → M` with `ι` of cardinality `n`. A holomorphic map `G : M → ι → ℂ` whose composite
with `φ` is close in `C¹` to the inclusion `x ↦ (x i : ℂ)ᵢ` of the real points is, near the image
of a compact set, injective with bijective complex differential: it is a holomorphic chart there.

## Main results

* `MDifferentiableAt.bijective_mfderiv_of_norm_fderiv_comp_sub_lt`: the complex differential of
  `G` at `φ x` is bijective once the real derivative of `G ∘ φ` at `x` is within `1 / 2` of the
  inclusion of the real points.
* `MDifferentiableOn.exists_pos_injOn_of_near`: given `K` compact inside the interior of `K'`,
  there is `ε > 0` such that every `G` holomorphic near `φ '' K'` with `G ∘ φ` within `ε` in `C¹`
  of the inclusion on `K'` is injective with bijective differential on an open neighbourhood of
  `φ '' K`.

By the chain rule, the real derivative of `G ∘ φ` factors through the complex differential of
`G`, which is therefore surjective, hence bijective, at the points of `φ '' K`
(`ContinuousLinearMap.surjective_of_norm_restrictScalars_comp_sub_lt`). `G ∘ φ` is injective
on `K` by `injOn_of_hasFDerivAt_of_norm_sub_ofReal_le`. Tau Ceti's holomorphic inverse function
theorem `MDifferentiableOn.isLocalDiffeomorphAt_of_bijective_mfderiv` and
`Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn` then give the neighbourhood.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Theorem 5.53.
-/

public section

open Set Metric Function
open scoped Manifold Topology

variable {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]

/-- Let `G : M → ι → ℂ` be holomorphic at `φ x` and `φ : (ι → ℝ) → M` real differentiable at
`x`, with `Fintype.card ι` the complex dimension of `M`. If the real derivative of `G ∘ φ` at
`x` is within `1 / 2` in operator norm of the inclusion of the real points, then the complex
differential of `G` at `φ x` is bijective. -/
theorem MDifferentiableAt.bijective_mfderiv_of_norm_fderiv_comp_sub_lt
    (hcard : Fintype.card ι = Module.finrank ℂ E) {G : M → ι → ℂ} {φ : (ι → ℝ) → M}
    {x : ι → ℝ} (hG : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G (φ x))
    (hφ : MDifferentiableAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x)
    (h : ‖fderiv ℝ (G ∘ φ) x - ContinuousLinearMap.piMap fun _ : ι ↦ Complex.ofRealCLM‖ < 1 / 2) :
    Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G (φ x)) := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero inferInstance
  -- the differentials of `G` and `φ`, read in the model spaces
  let D : E →L[ℂ] ι → ℂ :=
    (NormedSpace.fromTangentSpace (G (φ x))).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G (φ x)).comp
        (tangentSpaceCastModel 𝓘(ℂ, E) (φ x)).symm.toContinuousLinearMap)
  let T : (ι → ℝ) →L[ℝ] E :=
    (tangentSpaceCastModel 𝓘(ℝ, E) (φ x)).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x).comp
        (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap)
  -- the chain rule: the real derivative of `G ∘ φ` is the complex differential of `G` after the
  -- derivative of `φ`
  have hchain : HasFDerivAt (G ∘ φ) ((D.restrictScalars ℝ).comp T) x := by
    have hGR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℂ) G (φ x) := by
      simpa only [modelWithCornersSelf_restrictScalars] using hG.restrictScalars ℝ
    refine (mdifferentiableAt_iff_differentiableAt.1 (hGR.comp x hφ)).hasFDerivAt.congr_fderiv ?_
    ext1 v
    have h := mfderiv_comp_apply x hGR hφ ((NormedSpace.fromTangentSpace x).symm v)
    rw [mfderiv_eq_fderiv] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply] at h
    rw [ContinuousLinearEquiv.symm_apply_eq] at h
    simp only [D, T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_restrictScalars']
    rw [h]
    -- the two sides differ by the identifications of the tangent spaces with the model spaces
    exact hG.mfderiv_modelWithCornersSelf_restrictScalars_apply (R := ℝ) _
  have hs : Surjective D :=
    ContinuousLinearMap.surjective_of_norm_restrictScalars_comp_sub_lt (T := T) (by
      rwa [← hchain.fderiv])
  have hb : Bijective D :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_fintype_fun_eq_card, hcard])).2 hs, hs⟩
  simp only [D, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe] at hb
  rwa [EquivLike.comp_bijective, EquivLike.bijective_comp] at hb

/-- **A holomorphic chart near a compact set of real points.** Let `M` be a complex manifold of
dimension `Fintype.card ι`, `φ : (ι → ℝ) → M` differentiable on `K'`, and `K` a compact set
inside the interior of `K'`. There is `ε > 0` with the following property. Let `G : M → ι → ℂ`
be holomorphic on an open set `V` containing `φ '' K'`, such that at every point `x` of `K'` the
value of `G ∘ φ` is within `ε` of `(x i : ℂ)ᵢ` and its real derivative is within `ε` of the
inclusion of the real points. Then `G` is injective, with bijective complex differential, on an
open set `V'` with `φ '' K ⊆ V' ⊆ V`. -/
theorem MDifferentiableOn.exists_pos_injOn_of_near (hcard : Fintype.card ι = Module.finrank ℂ E)
    {φ : (ι → ℝ) → M} {K K' : Set (ι → ℝ)} (hφ : MDifferentiableOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ K')
    (hK : IsCompact K) (hKK' : K ⊆ interior K') :
    ∃ ε > (0 : ℝ), ∀ (G : M → ι → ℂ) (V : Set M), IsOpen V → φ '' K' ⊆ V →
      MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G V →
      (∀ x ∈ K', ‖G (φ x) - (fun i ↦ (x i : ℂ))‖ < ε ∧
        ‖fderiv ℝ (G ∘ φ) x - ContinuousLinearMap.piMap fun _ : ι ↦ Complex.ofRealCLM‖ < ε) →
      ∃ V', IsOpen V' ∧ φ '' K ⊆ V' ∧ V' ⊆ V ∧ InjOn G V' ∧
        ∀ y ∈ V', Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G y) := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero inferInstance
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open isOpen_interior hKK'
  refine ⟨min (1 / 2) (δ / 2), by positivity, fun G V hV hφV hG hclose ↦ ?_⟩
  have hφK' (u) (hu : u ∈ interior K') : MDifferentiableAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ u :=
    (hφ u (interior_subset hu)).mdifferentiableAt (mem_interior_iff_mem_nhds.1 hu)
  have hGV (u) (hu : u ∈ K') : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G (φ u) :=
    (hG _ (hφV (mem_image_of_mem φ hu))).mdifferentiableAt (hV.mem_nhds (hφV ⟨u, hu, rfl⟩))
  have hbij (x) (hx : x ∈ K) : Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G (φ x)) :=
    (hGV x (interior_subset (hKK' hx))).bijective_mfderiv_of_norm_fderiv_comp_sub_lt hcard
      (hφK' x (hKK' hx)) ((hclose x (interior_subset (hKK' hx))).2.trans_le (min_le_left _ _))
  have hdiff (u) (hu : u ∈ interior K') : DifferentiableAt ℝ (G ∘ φ) u := by
    have hGR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℂ) G (φ u) := by
      simpa only [modelWithCornersSelf_restrictScalars] using
        (hGV u (interior_subset hu)).restrictScalars ℝ
    exact mdifferentiableAt_iff_differentiableAt.1 (hGR.comp u (hφK' u hu))
  -- `G ∘ φ` is injective on `K`
  have hinj : InjOn (G ∘ φ) K :=
    injOn_of_hasFDerivAt_of_norm_sub_ofReal_le
      (fun u hu ↦ (hdiff u (hδK hu)).hasFDerivAt)
      (fun u hu ↦ ((hclose u (interior_subset (hδK hu))).2.trans_le (min_le_left _ _)).le)
      fun x hx ↦ (hclose x (interior_subset (hKK' hx))).1.trans_le (min_le_right _ _)
  have hφKV : φ '' K ⊆ V := (image_mono (hKK'.trans interior_subset)).trans hφV
  obtain ⟨W, hWo, hKW, hinjW, hloc⟩ :=
    Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn (n := 1) hinj.image_of_comp
      (hK.image_of_continuousOn fun x hx ↦ (hφK' x (hKK' hx)).continuousAt.continuousWithinAt)
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact hG.isLocalDiffeomorphAt_of_bijective_mfderiv (hV.mem_nhds (hφKV ⟨x, hx, rfl⟩))
          (hbij x hx))
  refine ⟨W ∩ V, hWo.inter hV, subset_inter hKW hφKV, inter_subset_right,
    hinjW.mono inter_subset_left, fun y hy ↦ ?_⟩
  exact (hG.isLocalDiffeomorphAt_iff_bijective_mfderiv (hV.mem_nhds hy.2) one_ne_zero).1
    (hloc ⟨y, hy.1⟩)

end
