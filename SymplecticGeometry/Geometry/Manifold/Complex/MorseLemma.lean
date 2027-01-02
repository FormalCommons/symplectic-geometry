/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Model
public import TauCeti.Geometry.Manifold.Morse.Basic
import SymplecticGeometry.Analysis.Calculus.Morse.RealPart.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Topology.OpenPartialHomeomorph.EventuallyEq
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Complex.QuadraticChart
import TauCeti.Analysis.Complex.Taylor.AveragedHessian
import TauCeti.Analysis.Matrix.ContinuousBilinearForm
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ExtChartAt.SelfModel
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# The holomorphic Morse lemma

Let `f : M → ℂ` be holomorphic near a point `p` of a complex manifold `M` modelled on a
finite-dimensional complex normed space `E`. The underlying real manifold of `M` is modelled on
`𝓘(ℝ, E)`, with the same charts, and the critical points of the real part `Re ∘ f` are those of
`f` (`MDifferentiableAt.mfderiv_re_eq_zero_iff`). This file shows that at a critical point `p` of
`f`, the real part has a nondegenerate critical point in Tau Ceti's sense exactly when the
complex Hessian of `f` read in the preferred chart at `p` is injective. This is the library's
`ContDiffAt.isNondegenerateCriticalPoint_re_iff` read in that chart.

Conversely, if `f` is written as `f p` plus the sum of squares `LefschetzModel.quadric` in a
holomorphic chart centred at `p`, after a complex linear change of coordinates, then the real part
of `f` has a nondegenerate critical point at `p`. In the model the origin is nondegenerate
(`LefschetzModel.manifoldMorseIndex_re_mul_quadric`), this survives the linear change of
coordinates and the added constant, and the library's
`TauCeti.isManifoldNondegenerateCriticalPoint_modelWithCornersSelf_iff_of_mem_maximalAtlas` reads
nondegeneracy in any chart of the real `C²` maximal atlas, to which a holomorphic chart belongs.

It also proves the holomorphic Morse lemma in the model space `E`: near a critical point with
injective complex Hessian, an analytic function is a constant plus the sum of squares
`LefschetzModel.quadric` in a biholomorphic chart followed by a linear isomorphism `E ≃L[ℂ] ℂⁿ`.
The proof reads the function in linear coordinates centred at the point, writes it with Tau
Ceti's analytic Taylor matrix (`TauCeti.exists_bounded_analytic_taylor_matrix`), reduces that
matrix to its value at the point by Tau Ceti's analytic chart
(`TauCeti.exists_bounded_analytic_quadratic_chart`), inverts the chart by Tau Ceti's analytic
inverse function theorem (`AnalyticAt.exists_openPartialHomeomorph`), and diagonalizes the
Hessian by `LefschetzModel.exists_linearEquiv_quadric_comp`.

Finally it proves the holomorphic Morse lemma on `M`: the model-space lemma, applied to `f` read in
the preferred chart at `p`, gives a biholomorphism `φ` of `E`, and the preferred chart followed by
`φ` is a chart of the maximal holomorphic atlas by Tau Ceti's
`TauCeti.trans_mem_maximalAtlas_of_contDiffAt`.

## Main results

* `TauCeti.isManifoldNondegenerateCriticalPoint_re_iff`: at a critical point `p` of a function `f`
  holomorphic near `p`, the real part of `f` has a nondegenerate critical point exactly when the
  complex Hessian of `f ∘ (extChartAt 𝓘(ℂ, E) p).symm` at `extChartAt 𝓘(ℂ, E) p p` is injective.
* `SymplecticGeometry.isManifoldNondegenerateCriticalPoint_re_of_eq_add_quadric`: if
  `f x = f p + LefschetzModel.quadric (A (e x))` on the source of a holomorphic chart `e` with
  `e p = 0`, for a complex linear equivalence `A`, then the real part of `f` has a nondegenerate
  critical point at `p`.
* `AnalyticAt.exists_openPartialHomeomorph_eq_add_quadric`: the holomorphic Morse lemma in `E`,
  with a chart whose source lies in a given neighbourhood of the point.
* `SymplecticGeometry.exists_mem_maximalAtlas_eq_add_quadric`: the holomorphic Morse lemma on a
  complex manifold, with a chart of the maximal atlas whose source lies in a given neighbourhood.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Princeton University Press, 1963.
-/

public section

open Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {f : M → ℂ} {p : M}

/-- **Nondegenerate critical points of the real part of a holomorphic function.** Let `f` be
holomorphic near a critical point `p` of a complex manifold modelled on a finite-dimensional
complex normed space `E`. Then the real part `x ↦ Re (f x)` has a nondegenerate critical point
at `p`, for the underlying real manifold, if and only if the complex Hessian of `f` read in the
preferred chart at `p`, as a map `E →L[ℂ] E →L[ℂ] ℂ`, is injective. -/
theorem isManifoldNondegenerateCriticalPoint_re_iff
    (hf : ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) f y)
    (hcrit : mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f p = 0) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun x ↦ (f x).re) p ↔
      Function.Injective
        (fderiv ℂ (fderiv ℂ (f ∘ (extChartAt 𝓘(ℂ, E) p).symm)) (extChartAt 𝓘(ℂ, E) p p)) := by
  have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) 2 f p :=
    (contMDiffAt_iff_eventually_mdifferentiableAt (by simp)).2 hf
  have hg : ContDiffAt ℂ 2 (f ∘ (extChartAt 𝓘(ℂ, E) p).symm) (extChartAt 𝓘(ℂ, E) p p) :=
    contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.1 hc
  have hcrit' : fderiv ℂ (f ∘ (extChartAt 𝓘(ℂ, E) p).symm) (extChartAt 𝓘(ℂ, E) p p) = 0 := by
    rw [← mvfderiv_eq_fderiv_comp_extChartAt_symm]
    exact mvfderiv_eq_zero_iff.2 hcrit
  rw [isManifoldNondegenerateCriticalPoint_iff, extChartAt_modelWithCornersSelf_eq,
    ← extChartAt_modelWithCornersSelf_eq (𝕜 := ℂ)]
  exact hg.isNondegenerateCriticalPoint_re_iff hcrit'

end TauCeti

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {f : M → ℂ} {p : M}

/-- **Nondegeneracy from the quadric normal form.** Let `e` be a holomorphic chart of `M` at `p`
with `e p = 0`, and `A : E ≃L[ℂ] (ι → ℂ)` a linear equivalence, such that
`f x = f p + ∑ i, (A (e x)) i ^ 2` on the source of `e`. Then the real part of `f` has a
nondegenerate critical point at `p`, for the underlying real manifold. -/
theorem isManifoldNondegenerateCriticalPoint_re_of_eq_add_quadric {ι : Type*} [Fintype ι]
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (hp : p ∈ e.source) (hep : e p = 0) (A : E ≃L[ℂ] (ι → ℂ))
    (hf : ∀ x ∈ e.source, f x = f p + LefschetzModel.quadric (A (e x))) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun x ↦ (f x).re) p := by
  have : IsManifold 𝓘(ℝ, E) 2 M :=
    (IsManifold.of_ne_zero 2 one_ne_zero ‹IsManifold 𝓘(ℂ, E) 1 M›).restrictScalars ℝ
  rw [isManifoldNondegenerateCriticalPoint_modelWithCornersSelf_iff_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero 2 (by simp) he) hp, hep]
  -- The model: the real part of the quadric, read through `A`, plus the constant `Re (f p)`.
  have hq : IsNondegenerateCriticalPoint (fun z : ι → ℂ ↦ (LefschetzModel.quadric z).re) 0 := by
    simpa [isManifoldNondegenerateCriticalPoint_modelSpace_iff] using
      (LefschetzModel.manifoldMorseIndex_re_mul_quadric (ι := ι) one_ne_zero).1
  have hA : IsNondegenerateCriticalPoint (fun y : E ↦ (LefschetzModel.quadric (A y)).re) 0 := by
    rw [← map_zero (A.restrictScalars' ℝ)] at hq
    have h := hq.comp (A.restrictScalars' ℝ).contDiff.contDiffAt
      (by rw [ContinuousLinearEquiv.fderiv]; exact ContinuousLinearMap.isInvertible_equiv)
    simpa [Function.comp_def] using h
  have hloc := e.comp_symm_eventuallyEq_of_eventuallyEq_comp (g := fun x ↦ (f x).re)
    (h := fun y ↦ (LefschetzModel.quadric (A y)).re + (f p).re) hp
    (eventually_of_mem (e.open_source.mem_nhds hp) fun x hx ↦ by simp [hf x hx, add_comm])
  rw [hep] at hloc
  exact ((isNondegenerateCriticalPoint_add_const_iff (f p).re).2 hA).congr_of_eventuallyEq
    hloc.symm

end SymplecticGeometry

section NormedSpace

open Metric Set SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The holomorphic Morse lemma on `Fin n → ℂ`, before the Hessian is diagonalized: near a
critical point `0` of an analytic `g` with injective complex Hessian `H`, the function `g` is
`g 0 + ½ H (h y) (h y)` for an analytic `h` with `h 0 = 0` and derivative the identity at `0`. -/
private theorem exists_analyticAt_eventually_eq_add_fderiv_fderiv {n : ℕ}
    {g : (Fin n → ℂ) → ℂ} (hg : AnalyticAt ℂ g 0) (hcrit : fderiv ℂ g 0 = 0)
    (hH : Function.Injective (fderiv ℂ (fderiv ℂ g) 0)) :
    ∃ h : (Fin n → ℂ) → Fin n → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧
      fderiv ℂ h 0 = ContinuousLinearMap.id ℂ _ ∧
      ∀ᶠ y in 𝓝 0, g y = g 0 + 2⁻¹ * fderiv ℂ (fderiv ℂ g) 0 (h y) (h y) := by
  set H := fderiv ℂ (fderiv ℂ g) 0
  -- A ball of radius `ε` on which `g` is analytic and bounded.
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hg.eventually_analyticAt.and
    (hg.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖g 0‖))))
  have hr : 0 < ε / 2 := half_pos hε
  have h2r : 2 * (ε / 2) = ε := by ring
  -- The Taylor matrix `B` of `g`, whose value at `0` is the matrix of `H`.
  obtain ⟨Mb, -, hT⟩ := TauCeti.exists_bounded_analytic_taylor_matrix n (ε / 2) (‖g 0‖ + 1)
  obtain ⟨B, hBa, hBb, hB0, hBs, hBeq⟩ := hT g
    (fun y hy ↦ (hball (by simpa [h2r] using hy)).1)
    (fun y hy ↦ (hball (by simpa [h2r] using hy)).2.le)
  have hB0' : B 0 = H.toBilinForm.toMatrix' := by
    rw [← ContinuousLinearMap.toMatrix₂'_eq_toMatrix']
    ext i j
    rw [hB0, ContinuousLinearMap.toMatrix₂'_apply, Matrix.of_apply, iteratedFDeriv_two_apply]
    simp [H]
  have hB0H (v w : Fin n → ℂ) : (B 0).toBilin' v w = H v w := by
    rw [hB0', Matrix.toBilin'_toMatrix', ContinuousLinearMap.toBilinForm_apply]
  have hdet : (B 0).det ≠ 0 := by
    rw [hB0', ← Matrix.separatingLeft_iff_det_ne_zero,
      LinearMap.BilinForm.separatingLeft_toMatrix'_iff]
    exact H.separatingLeft_toBilinForm_iff_injective.2 hH
  -- The chart `h` that carries the form `B y` at `y` to `B 0`.
  obtain ⟨R, _, hR, hRr, _, hC⟩ := TauCeti.exists_bounded_analytic_quadratic_chart
    (K := {B 0}) isCompact_singleton (by simpa using hdet) hr Mb
  obtain ⟨h, hha, -, hh0, hhd, hheq⟩ := hC B hBa hBb rfl hBs
  refine ⟨h, hha 0 (mem_ball_self hR), hh0, hhd,
    Filter.mem_of_superset (ball_mem_nhds 0 hR) fun y hy ↦ ?_⟩
  rw [Set.mem_ofPred_eq, hBeq y (ball_subset_ball hRr hy), hcrit, hheq y hy, hB0H]
  simp

/-- **The holomorphic Morse lemma in a normed space.** Let `g` be analytic at a critical point
`x₀` of a finite-dimensional complex normed space `E`, with injective complex Hessian. Then on
every neighbourhood `U` of `x₀` there is a biholomorphic chart `φ` of `E`, with source in `U`,
sending `x₀` to `0`, and a linear isomorphism `A : E ≃L[ℂ] ℂⁿ`, `n = dim E`, such that
`g x = g x₀ + ∑ᵢ (A (φ x))ᵢ ^ 2` on the source of `φ`. -/
theorem AnalyticAt.exists_openPartialHomeomorph_eq_add_quadric {g : E → ℂ} {x₀ : E}
    (hg : AnalyticAt ℂ g x₀) (hcrit : fderiv ℂ g x₀ = 0)
    (hH : Function.Injective (fderiv ℂ (fderiv ℂ g) x₀)) {U : Set E} (hU : U ∈ 𝓝 x₀) :
    ∃ (φ : OpenPartialHomeomorph E E) (A : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)),
      x₀ ∈ φ.source ∧ φ.source ⊆ U ∧ φ x₀ = 0 ∧ AnalyticOnNhd ℂ φ φ.source ∧
      AnalyticOnNhd ℂ φ.symm φ.target ∧
      ∀ x ∈ φ.source, g x = g x₀ + LefschetzModel.quadric (A (φ x)) := by
  set n := Module.finrank ℂ E
  set H := fderiv ℂ (fderiv ℂ g) x₀
  let e : E ≃L[ℂ] (Fin n → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  -- `g₀ y = g (e⁻¹ y + x₀)`, the reading of `g` in the coordinates `ψ x = e (x - x₀)`.
  let ψ : E ≃ₜ (Fin n → ℂ) := (Homeomorph.subRight x₀).trans e.toHomeomorph
  have hψ (x : E) : ψ x = e (x - x₀) := by simp [ψ]
  have hψs (y : Fin n → ℂ) : ψ.symm y = e.symm y + x₀ := by simp [ψ]
  set g₀ : (Fin n → ℂ) → ℂ := (fun z ↦ g (z + x₀)) ∘ e.symm with hg₀
  have hg₀ψ (x : E) : g₀ (ψ x) = g x := by simp [g₀, hψ]
  have hg₀a : AnalyticAt ℂ g₀ 0 :=
    (hg.comp_of_eq (analyticAt_id.add analyticAt_const) (by simp)).comp (e.symm.analyticAt 0)
  have hd₀ : fderiv ℂ g₀ 0 = 0 := by
    rw [hg₀, e.symm.comp_right_fderiv, fderiv_comp_add_right, map_zero, zero_add, hcrit,
      ContinuousLinearMap.zero_comp]
  have hH₀ (v w : Fin n → ℂ) : fderiv ℂ (fderiv ℂ g₀) 0 v w = H (e.symm v) (e.symm w) := by
    rw [hg₀, e.symm.fderiv_fderiv_comp_right_apply_apply, TauCeti.fderiv_fderiv_comp_add_right,
      map_zero, zero_add]
  have hHinj : Function.Injective (fderiv ℂ (fderiv ℂ g₀) 0) := by
    intro v w hvw
    refine e.symm.injective (hH (ContinuousLinearMap.ext fun u ↦ ?_))
    simpa [hH₀] using congr($hvw (e u))
  obtain ⟨h, hha, hh0, hhd, hev⟩ :=
    exists_analyticAt_eventually_eq_add_fderiv_fderiv hg₀a hd₀ hHinj
  -- The analytic inverse function theorem for `h`, with source where the formula holds and in
  -- the image of `U`.
  have hs : {y | g₀ y = g₀ 0 + 2⁻¹ * fderiv ℂ (fderiv ℂ g₀) 0 (h y) (h y)} ∩ ψ.symm ⁻¹' U ∈
      𝓝 (0 : Fin n → ℂ) :=
    inter_mem hev (ψ.symm.continuous.continuousAt.preimage_mem_nhds (by simpa [hψs] using hU))
  obtain ⟨Θ, hΘ, h0Θ, hΘs, hΘa, hΘi⟩ := hha.exists_openPartialHomeomorph
    (L := ContinuousLinearEquiv.refl ℂ _) (by rw [hhd, ContinuousLinearEquiv.coe_refl]) hs
  -- The normal form `A` of the quadratic form `½ H`.
  have hsymm (u v : E) : H u v = H v u :=
    (hg.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega u v
  obtain ⟨A, hA⟩ := LefschetzModel.exists_linearEquiv_quadric_comp
    (((2 : ℂ)⁻¹ • H.toBilinForm).toQuadraticMap) (by
      rw [QuadraticMap.associated_left_inverse _ (fun u v ↦ by simp [hsymm u v])]
      intro u hu
      exact H.separatingLeft_toBilinForm_iff_injective.2 hH u fun v ↦ by simpa using hu v)
  -- The chart `x ↦ e⁻¹ (h (e (x - x₀)))`.
  have hsource : ((ψ.transOpenPartialHomeomorph Θ).transHomeomorph e.symm.toHomeomorph).source =
      ψ ⁻¹' Θ.source := by simp
  have hφ (x : E) : ((ψ.transOpenPartialHomeomorph Θ).transHomeomorph e.symm.toHomeomorph) x =
      e.symm (h (ψ x)) := by simp [hΘ]
  refine ⟨(ψ.transOpenPartialHomeomorph Θ).transHomeomorph e.symm.toHomeomorph,
    A.toContinuousLinearEquiv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hsource, hψ] using h0Θ
  · intro x hx
    rw [hsource] at hx
    simpa [hψs, hψ] using (hΘs hx).2
  · simp [hψ, hh0, hΘ]
  · intro x hx
    rw [hsource] at hx
    rw [show ⇑((ψ.transOpenPartialHomeomorph Θ).transHomeomorph e.symm.toHomeomorph) =
      fun x ↦ e.symm (h (ψ x)) from funext hφ]
    refine (e.symm.analyticAt _).comp ((hΘa _ hx).comp ?_)
    rw [show ⇑ψ = fun x ↦ e (x - x₀) from funext hψ]
    exact (e.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  · intro y hy
    simp only [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
      Homeomorph.transOpenPartialHomeomorph_target, ← ContinuousLinearEquiv.toHomeomorph_symm,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.coe_toHomeomorph] at hy
    have hsy : ⇑((ψ.transOpenPartialHomeomorph Θ).transHomeomorph e.symm.toHomeomorph).symm =
        fun y ↦ e.symm (Θ.symm (e y)) + x₀ := by
      ext1 y
      simp [hψs]
    rw [hsy]
    exact (((e.symm.analyticAt _).comp (hΘi _ hy)).comp (e.analyticAt y)).add analyticAt_const
  · intro x hx
    rw [hsource] at hx
    have hx' : g₀ (ψ x) = g₀ 0 + 2⁻¹ * fderiv ℂ (fderiv ℂ g₀) 0 (h (ψ x)) (h (ψ x)) :=
      (hΘs hx).1
    rw [hφ, LinearEquiv.coe_toContinuousLinearEquiv',
      ← Function.comp_apply (f := LefschetzModel.quadric), ← hA, ← hg₀ψ, hx', hH₀]
    simp [g₀]

end NormedSpace

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {f : M → ℂ} {p : M}

/-- **The holomorphic Morse lemma.** Let `f` be holomorphic near a critical point `p` of a complex
manifold modelled on a finite-dimensional complex normed space `E`, and suppose that the real part
of `f` has a nondegenerate critical point at `p`, for the underlying real manifold. Then every
neighbourhood `s` of `p` contains the source of a holomorphic chart `e` at `p` with `e p = 0`, for
which there is a linear isomorphism `A : E ≃L[ℂ] ℂⁿ`, `n = dim E`, such that
`f x = f p + ∑ᵢ (A (e x))ᵢ ^ 2` on the source of `e`. -/
theorem exists_mem_maximalAtlas_eq_add_quadric
    (hf : ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) f y)
    (hcrit : mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f p = 0)
    (hnd : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun x ↦ (f x).re) p)
    {s : Set M} (hs : s ∈ 𝓝 p) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M,
      ∃ A : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ),
        p ∈ e.source ∧ e.source ⊆ s ∧ e p = 0 ∧
          ∀ x ∈ e.source, f x = f p + LefschetzModel.quadric (A (e x)) := by
  have : IsManifold 𝓘(ℂ, E) ∞ M := .of_ne_zero ∞ one_ne_zero inferInstance
  have := FiniteDimensional.completeSpace ℂ E
  set c := chartAt E p
  have hce : extChartAt 𝓘(ℂ, E) p = c.toPartialEquiv := extChartAt_modelWithCornersSelf_eq p
  have hpc : p ∈ c.source := mem_chart_source E p
  -- The reading `f ∘ c⁻¹` of `f` in the preferred chart at `p` is analytic and critical at `c p`.
  have hga : AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ, E) p).symm) (extChartAt 𝓘(ℂ, E) p p) :=
    (contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.1
      ((contMDiffAt_iff_eventually_mdifferentiableAt (n := ω) (by simp)).2 hf)).analyticAt
  have hgcrit : fderiv ℂ (f ∘ (extChartAt 𝓘(ℂ, E) p).symm) (extChartAt 𝓘(ℂ, E) p p) = 0 := by
    rw [← mvfderiv_eq_fderiv_comp_extChartAt_symm]
    exact mvfderiv_eq_zero_iff.2 hcrit
  have hU : (extChartAt 𝓘(ℂ, E) p).target ∩ (extChartAt 𝓘(ℂ, E) p).symm ⁻¹' s ∈
      𝓝 (extChartAt 𝓘(ℂ, E) p p) :=
    inter_mem (extChartAt_target_mem_nhds p) (extChartAt_preimage_mem_nhds hs)
  obtain ⟨φ, A, hφ0, hφU, hφp, hφa, hφsa, hφeq⟩ :=
    hga.exists_openPartialHomeomorph_eq_add_quadric hgcrit
      ((isManifoldNondegenerateCriticalPoint_re_iff hf hcrit).1 hnd) hU
  rw [hce] at hφ0 hφU hφp hφeq
  -- The chart `φ ∘ c`.
  refine ⟨c.trans φ, trans_mem_maximalAtlas_of_contDiffAt (IsManifold.chart_mem_maximalAtlas p)
    (fun z hz ↦ (hφa z hz).contDiffAt) (fun z hz ↦ (hφsa z hz).contDiffAt), A,
    ⟨hpc, hφ0⟩, fun x hx ↦ ?_, hφp, fun x hx ↦ ?_⟩
  · simpa [c.left_inv hx.1] using (hφU hx.2).2
  · simpa [c.left_inv hx.1, c.left_inv hpc] using hφeq (c x) hx.2

end SymplecticGeometry

end
