/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import TauCeti.Analysis.Normed.Module.TotallyReal
import TauCeti.LinearAlgebra.TotallyReal.Finrank

/-!
# Stability of totally real maps under small changes of the map

Let `M` be a complex manifold, seen as a real manifold whose complex structure is Tau Ceti's
`ofComplexManifold E M`. This file shows that maximal total reality of the tangent images of a
real `C¹` map `φ : (ι → ℝ) → M` of half the real dimension of `M` survives `C¹`-small changes of
`φ` on compact sets.

Closeness is measured in finitely many holomorphic charts `e k ∈ atlas E M`, given in advance,
on compact sets `C k` that `φ` maps into the sources of the charts: this describes a basic
neighbourhood of `φ` for the compact-open `C¹` topology. Only the derivatives matter, so only
their closeness is assumed.

## Main results

* `SymplecticGeometry.isMaximalTotallyReal_range_mfderiv_iff_fderiv_chart_comp`: in a
  holomorphic chart `e`, the tangent image of a map `f` is maximal totally real exactly when the
  range of the derivative of `e ∘ f` is maximal totally real for multiplication by `i`. The real
  derivative of a holomorphic chart is a real linear isomorphism that commutes with `i`.
* `ContMDiffOn.exists_pos_isMaximalTotallyReal_of_near`: the stability theorem. On each `C k`
  it applies Tau Ceti's linear `TauCeti.exists_pos_isMaximalTotallyReal_range_of_continuousOn` to
  the continuous family `fderiv ℝ (e k ∘ φ)` and multiplication by `i`, and takes the least of the
  finitely many radii. Tau Ceti's `TauCeti.exists_pos_forall_isMaximalTotallyReal_of_isCompact`
  is the counterpart in which the almost complex structure moves and the map is fixed.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 5.
-/

public section

open Set Module TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace SymplecticGeometry

/-- In a holomorphic chart `e` of a complex manifold `M` whose source contains `f x`, the tangent
image at `x` of a real map `f`, differentiable at `x`, is maximal totally real for the complex
structure of `M` exactly when the range of the derivative at `x` of `e ∘ f` is maximal totally
real for multiplication by `i` on `E`. -/
theorem isMaximalTotallyReal_range_mfderiv_iff_fderiv_chart_comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {f : F → M} {x : F}
    (hx : f x ∈ e.source) (hf : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) f x) :
    IsMaximalTotallyReal ((ofComplexManifold E M).almostComplexStructureAt (f x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x).toLinearMap) ↔
      IsMaximalTotallyReal (Complex.I • ContinuousLinearMap.id ℝ E).toLinearMap
        (LinearMap.range (fderiv ℝ (e ∘ f) x).toLinearMap) := by
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (f x) := mdifferentiableAt_atlas he hx
  have hC : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e (f x) := mdifferentiableAt_atlas he hx
  have hext : (e.extend 𝓘(ℝ, E) : M → E) = e := by
    rw [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp]
  obtain ⟨D, hD⟩ : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (f x)).IsInvertible := by
    have h := isInvertible_mfderiv_extend
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) he) hx
    rwa [hext] at h
  have key (v : F) : fderiv ℝ (e ∘ f) x v = D (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x v) := by
    have h := congr($(mfderiv_comp x hR hf) v)
    rw [mfderiv_eq_fderiv, ← hD] at h
    -- `NormedSpace.fromTangentSpace` is the identity of `E`, by definition, and Mathlib states
    -- no lemma for its action; so `h` is the claim up to unfolding it.
    exact h
  refine (D.toLinearEquiv.isMaximalTotallyReal_map_iff
    (K := (Complex.I • ContinuousLinearMap.id ℝ E).toLinearMap)
    (LinearMap.ext fun v ↦ ?_)).symm.trans ?_
  · have h := hC.mfderiv_ofComplexManifold_apply v
    simp only [almostComplexStructureAt_toLinearMap,
      toEndomorphism_ofComplexManifold, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ← hD] at h ⊢
    -- The tangent spaces of `M` and of `E` are `E`, by definition, and `D` acts on them as on `E`.
    exact h.symm
  · have hr : LinearMap.range (fderiv ℝ (e ∘ f) x).toLinearMap =
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x).toLinearMap).map
          D.toLinearEquiv.toLinearMap := by
      -- Membership in a range and in an image, unfolded: the two sides live in `E`, which is the
      -- tangent space at `e (f x)` by definition, so `simp` sees no common form for them.
      ext w
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨_, ⟨y, rfl⟩, (key y).symm.trans hy⟩,
        fun ⟨_, ⟨y, hy⟩, hw⟩ ↦ ⟨y, (key y).trans (hy ▸ hw)⟩⟩
    rw [hr]
    -- `hr` identifies the two submodules of `E` up to the definition of the tangent space.
    exact Iff.rfl

end SymplecticGeometry

open SymplecticGeometry

/-- **Total reality is stable under `C¹`-small changes of the map.** Let `ι` have as many
elements as the complex dimension of `M`, and let `φ : (ι → ℝ) → M` be `C¹` on an open set `U`.
Let `e k`, for `k` in a finite type `κ`, be holomorphic charts of `M`, and `C k ⊆ U` compact
sets that `φ` maps into the sources of `e k`. If the tangent images of `φ` at the points of each
`C k` are maximal totally real for the complex structure of `M`, there is `ε > 0` such that so are
those of every map `ψ` that is differentiable at the points of each `C k`, maps `C k` into the
source of `e k`, and has `‖fderiv ℝ (e k ∘ ψ) x - fderiv ℝ (e k ∘ φ) x‖ < ε` for `x ∈ C k`. -/
theorem ContMDiffOn.exists_pos_isMaximalTotallyReal_of_near {ι κ : Type*} [Fintype ι] [Finite κ]
    (hι : Fintype.card ι = finrank ℂ E) {e : κ → OpenPartialHomeomorph M E}
    (he : ∀ k, e k ∈ atlas E M) {C : κ → Set (ι → ℝ)} (hC : ∀ k, IsCompact (C k))
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hCU : ∀ k, C k ⊆ U) {φ : (ι → ℝ) → M}
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) 1 φ U) (hφe : ∀ k, MapsTo φ (C k) (e k).source)
    (hφC : ∀ k, ∀ x ∈ C k,
      IsMaximalTotallyReal ((ofComplexManifold E M).almostComplexStructureAt (φ x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x).toLinearMap)) :
    ∃ ε > 0, ∀ ψ : (ι → ℝ) → M,
      (∀ k, ∀ x ∈ C k, MDifferentiableAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ψ x) →
      (∀ k, MapsTo ψ (C k) (e k).source) →
      (∀ k, ∀ x ∈ C k, ‖fderiv ℝ (e k ∘ ψ) x - fderiv ℝ (e k ∘ φ) x‖ < ε) →
      ∀ k, ∀ x ∈ C k,
        IsMaximalTotallyReal ((ofComplexManifold E M).almostComplexStructureAt (ψ x)).toLinearMap
          (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ψ x).toLinearMap) := by
  set Jc : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  have hJc : Function.Injective Jc := fun v w h ↦ by
    simpa [Jc, Complex.I_ne_zero] using h
  have hdim : 2 * finrank ℝ (ι → ℝ) = finrank ℝ E := by
    rw [Module.finrank_fintype_fun_eq_card, hι, finrank_real_of_complex, mul_comm]
  -- One radius for each chart, from the linear stability theorem along `C k`.
  have hrad (k : κ) : ∃ ε > 0, ∀ x ∈ C k, ∀ B : (ι → ℝ) →L[ℝ] E,
      ‖B - fderiv ℝ (e k ∘ φ) x‖ < ε →
        IsMaximalTotallyReal Jc.toLinearMap (LinearMap.range B.toLinearMap) := by
    have hW : IsOpen (U ∩ φ ⁻¹' (e k).source) :=
      hφ.continuousOn.isOpen_inter_preimage hU (e k).open_source
    have hd : ContDiffOn ℝ 1 (e k ∘ φ) (U ∩ φ ⁻¹' (e k).source) :=
      contMDiffOn_iff_contDiffOn.1 <|
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (he k))).comp
          (hφ.mono inter_subset_left) fun _ hx ↦ hx.2
    have hcont : ContinuousOn (fun x ↦ fderiv ℝ (e k ∘ φ) x) (C k) :=
      (hd.continuousOn_fderiv_of_isOpen hW le_rfl).mono fun x hx ↦ ⟨hCU k hx, hφe k hx⟩
    have hL (x : ι → ℝ) (hx : x ∈ C k) :
        IsMaximalTotallyReal Jc.toLinearMap
          (LinearMap.range (fderiv ℝ (e k ∘ φ) x).toLinearMap) :=
      (isMaximalTotallyReal_range_mfderiv_iff_fderiv_chart_comp (he k) (hφe k hx)
        ((hφ.mdifferentiableOn one_ne_zero x (hCU k hx)).mdifferentiableAt
          (hU.mem_nhds (hCU k hx)))).1 (hφC k x hx)
    have hA (x : ι → ℝ) (hx : x ∈ C k) : Function.Injective (fderiv ℝ (e k ∘ φ) x) :=
      IsMaximalTotallyReal.injective_of_two_mul_finrank_eq (hL x hx)
        (hJc.comp Subtype.val_injective) hdim
    obtain ⟨ε, hε, h⟩ := exists_pos_isMaximalTotallyReal_range_of_continuousOn (hC k) hcont
      (continuousOn_const (c := Jc)) hA
      (fun x hx ↦ by simpa only [ContinuousLinearMap.coe_comp] using hJc.comp (hA x hx)) hL
    exact ⟨ε, hε, fun x hx B hB ↦ h x hx B Jc hB (by simpa using hε)⟩
  choose ε hε hrad using hrad
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨1, one_pos, fun _ _ _ _ k ↦ isEmptyElim k⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min ε
  refine ⟨ε k₀, hε k₀, fun ψ hψ hψe hψφ k x hx ↦ ?_⟩
  exact (isMaximalTotallyReal_range_mfderiv_iff_fderiv_chart_comp (he k) (hψe k hx)
    (hψ k x hx)).2 (hrad k x hx _ ((hψφ k x hx).trans_le (hk₀ k)))
