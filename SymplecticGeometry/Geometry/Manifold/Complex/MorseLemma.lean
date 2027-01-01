/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Model
public import TauCeti.Geometry.Manifold.Morse.Basic
import SymplecticGeometry.Analysis.Calculus.Morse.RealPart
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Topology.OpenPartialHomeomorph.EventuallyEq
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ExtChartAt.SelfModel
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.Hessian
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

## Main results

* `TauCeti.isManifoldNondegenerateCriticalPoint_re_iff`: at a critical point `p` of a function `f`
  holomorphic near `p`, the real part of `f` has a nondegenerate critical point exactly when the
  complex Hessian of `f ∘ (extChartAt 𝓘(ℂ, E) p).symm` at `extChartAt 𝓘(ℂ, E) p p` is injective.
* `SymplecticGeometry.isManifoldNondegenerateCriticalPoint_re_of_eq_add_quadric`: if
  `f x = f p + LefschetzModel.quadric (A (e x))` on the source of a holomorphic chart `e` with
  `e p = 0`, for a complex linear equivalence `A`, then the real part of `f` has a nondegenerate
  critical point at `p`.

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

end
