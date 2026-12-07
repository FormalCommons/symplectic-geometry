/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import SymplecticGeometry.Analysis.Complex.Pi
public import SymplecticGeometry.Geometry.Manifold.Complex.OfIntegrable
import SymplecticGeometry.Geometry.Manifold.Complex.Complexification
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# The holomorphic extension of a real analytic map, read in a chart

Let `J` be a smooth almost complex structure on a real manifold `V` modelled on `𝓘(ℝ, E)`, with
`E` a finite-dimensional complex space, integrable on an open set `U₀`, and let `N` be the complex
manifold of `J` on `U₀`, with its map `e = IntegrableModel.val hJ : N → V`. Let `Ψ` be a partial
diffeomorphism from a real normed space `G` into `V`, and `J₁` a field of real linear maps of `G`
that the differential of `Ψ` carries to `J` at each point of its source: on that source, `J₁` is
the structure that `Ψ` pulls back from `J`.

A map `ψ : (ι → ℝ) → N` that is real analytic on an open set `U` extends holomorphically to an
open set of `ι → ℂ` whose real points are those of `U` (`ContMDiffOn.exists_complexification`).
This file reads that extension `Φ` in the chart `Ψ`: where `e ∘ Φ` takes its values in the target
of `Ψ`, the map `Φ₁ = Ψ⁻¹ ∘ e ∘ Φ` is smooth, and its differential carries multiplication by `i`
to `J₁` (`ContMDiffOn.exists_complexification_partialDiffeomorph_symm_comp_val`). The differential
of `Φ` commutes with `i` since `Φ` is holomorphic, that of `e` carries `i` to `J`
(`TauCeti.SmoothAlmostComplexStructure.IntegrableModel.isPseudoholomorphic_val`), and that of
`Ψ⁻¹` carries `J` to `J₁` (`PartialDiffeomorph.mfderiv_symm_apply_eq_of_mfderiv_apply`).

This is the form in which the construction of an integrable structure near a totally real disc,
after [CieliebakEliashberg2012], Proposition 8.12, uses a holomorphic extension: the hypotheses
on `Φ₁` of
`SymplecticGeometry.exists_pos_forall_exists_isIntegrable_isMaximalTotallyReal_range_piOfRealCLM`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 5.40 and Proposition 8.12.
-/

public section

open Set TopologicalSpace TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {V : Type*} [TopologicalSpace V] [ChartedSpace E V]
  {ι : Type*} [Fintype ι] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℝ, E) ∞ V] [T2Space V]

/-- **The holomorphic extension of a real analytic map into the complex manifold of `J`, read in a
chart.** Let `J` be integrable on an open set `U₀` of `V`, with complex manifold `N` and map
`e : N → V`, let `Ψ` be a partial diffeomorphism from `G` into `V` whose differential carries a
field `J₁` of linear maps of `G` to `J` on its source, and let `ψ : (ι → ℝ) → N` be real analytic
on an open set `U`, with `e ∘ ψ` mapping `U` into the target of `Ψ`. Then there are an open set
`Ω₁ ⊆ ι → ℂ` containing the real points of `U` and a map `Φ₁ : (ι → ℂ) → G`, smooth on `Ω₁`,
whose differential carries multiplication by `i` to `J₁` on `Ω₁`, and equal to `Ψ⁻¹ ∘ e ∘ ψ` at
the real points of `U`. -/
theorem _root_.ContMDiffOn.exists_complexification_partialDiffeomorph_symm_comp_val
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V} {U₀ : Opens V}
    {hJ : (J.restrictOpen U₀).IsIntegrable}
    {Ψ : PartialDiffeomorph 𝓘(ℝ, G) 𝓘(ℝ, E) G V ∞} {J₁ : G → G →L[ℝ] G}
    (hJ₁ : ∀ z ∈ Ψ.source, ∀ v, mfderiv 𝓘(ℝ, G) 𝓘(ℝ, E) Ψ z (J₁ z v) =
      J (Ψ z) (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, E) Ψ z v))
    {ψ : (ι → ℝ) → (J.restrictOpen U₀).IntegrableModel hJ} {U : Set (ι → ℝ)}
    (hψ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ω ψ U) (hU : IsOpen U)
    (hψΨ : ∀ x ∈ U, IntegrableModel.val hJ (ψ x) ∈ Ψ.target) :
    ∃ (Φ₁ : (ι → ℂ) → G) (Ω₁ : Set (ι → ℂ)), IsOpen Ω₁ ∧ ContDiffOn ℝ ∞ Φ₁ Ω₁ ∧
      (∀ z ∈ Ω₁, ∀ u, fderiv ℝ Φ₁ z (Complex.I • u) = J₁ (Φ₁ z) (fderiv ℝ Φ₁ z u)) ∧
      ∀ x ∈ U, Complex.piOfRealCLM ι x ∈ Ω₁ ∧
        Φ₁ (Complex.piOfRealCLM ι x) = Ψ.symm (IntegrableModel.val hJ (ψ x)) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have : T2Space ((J.restrictOpen U₀).IntegrableModel hJ) :=
    (IntegrableModel.homeomorph hJ).symm.t2Space
  set e := IntegrableModel.val hJ
  obtain ⟨W, hW, hWU, Φ, hΦ, hΦψ⟩ := hψ.exists_complexification hU
  have he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e := IntegrableModel.contMDiff_val hJ
  set Ω₁ := W ∩ Φ ⁻¹' (e ⁻¹' Ψ.target)
  have hΩ₁ : IsOpen Ω₁ :=
    hΦ.continuousOn.isOpen_inter_preimage hW (Ψ.open_target.preimage he.continuous)
  -- At each point of `Ω₁`, `Φ` is holomorphic, and hence real smooth.
  have hΦz (z : ι → ℂ) (hz : z ∈ Ω₁) : MDifferentiableAt 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, E) Φ z :=
    hΦ.mdifferentiableAt (hW.mem_nhds hz.1)
  have hΦR (z : ι → ℂ) (hz : z ∈ Ω₁) : ContMDiffAt 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, E) ∞ Φ z := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (((hΦ.contMDiffOn hW (n := ∞)) z hz.1).contMDiffAt (hW.mem_nhds hz.1)).restrictScalars ℝ
  have hΦ₁ (z : ι → ℂ) (hz : z ∈ Ω₁) :
      ContMDiffAt 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, G) ∞ (Ψ.symm ∘ e ∘ Φ) z :=
    ((Ψ.symm.contMDiffOn (e (Φ z)) hz.2).contMDiffAt (Ψ.open_target.mem_nhds hz.2)).comp z
      ((he (Φ z)).comp z (hΦR z hz))
  refine ⟨Ψ.symm ∘ e ∘ Φ, Ω₁, hΩ₁,
    fun z hz ↦ (contMDiffAt_iff_contDiffAt.1 (hΦ₁ z hz)).contDiffWithinAt, fun z hz u ↦ ?_,
    fun x hx ↦ ?_⟩
  · -- `e ∘ Φ` carries `i` to `J`, since `Φ` is holomorphic and `e` is pseudoholomorphic.
    have hP : IsPseudoholomorphicAt (ofComplexManifold (ι → ℂ) (ι → ℂ)) J (e ∘ Φ) z :=
      (isPseudoholomorphic_iff.1 (IntegrableModel.isPseudoholomorphic_val hJ) (Φ z)).comp
        (isPseudoholomorphicAt_ofComplexManifold_iff.2 (hΦz z hz))
    have hd : MDifferentiableAt 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, E) (e ∘ Φ) z :=
      ((he (Φ z)).comp z (hΦR z hz)).mdifferentiableAt hn
    have hf (u' : ι → ℂ) : fderiv ℝ (Ψ.symm ∘ e ∘ Φ) z u' =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) Ψ.symm (e (Φ z))
          (mfderiv 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, E) (e ∘ Φ) z u') := by
      refine Eq.trans ?_ (mfderiv_comp_apply z (Ψ.symm.mdifferentiableAt hn hz.2) hd u')
      rw [mfderiv_eq_fderiv]
      -- `NormedSpace.fromTangentSpace` is the identity of `ι → ℂ` and of `G`, by definition.
      rfl
    have hi := hP.mfderiv_apply_commute u
    rw [ofComplexManifold_apply] at hi
    rw [hf, hf, hi]
    exact Ψ.mfderiv_symm_apply_eq_of_mfderiv_apply hn hJ₁ hz.2 _
  · have hxW := (hWU x).2 hx
    have hre : Complex.piOfRealCLM ι x = fun i ↦ (x i : ℂ) := Complex.piOfRealCLM_apply x
    rw [hre]
    refine ⟨⟨hxW, ?_⟩, ?_⟩
    · simp only [mem_preimage, hΦψ x hx]
      exact hψΨ x hx
    · simp only [Function.comp_apply, hΦψ x hx]

end SymplecticGeometry

end
