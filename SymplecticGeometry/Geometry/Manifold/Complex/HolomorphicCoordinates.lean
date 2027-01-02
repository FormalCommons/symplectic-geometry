/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Complex.InverseFunction
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Holomorphic functions as coordinates

On a complex manifold `M` modelled on a finite-dimensional complex normed space `E`, a map
`Φ : M → E` that is holomorphic near a point `x` and whose complex differential at `x` is
injective is a chart of the maximal holomorphic atlas near `x`, with a source inside any given
neighbourhood of `x`. In particular, holomorphic functions `h i : M → ℂ`, indexed by a finite
type `ι`, whose differentials at `x` are jointly injective, read through a linear equivalence
`(ι → ℂ) ≃L[ℂ] E`, are holomorphic coordinates near `x`.

Both results follow from Tau Ceti's holomorphic inverse function theorem,
`MDifferentiableOn.isLocalDiffeomorphAt_of_bijective_mfderiv`, and from
`IsLocalDiffeomorphAt.exists_mem_maximalAtlas_eqOn`, which makes a local diffeomorphism
`M → E` a chart with source in a given neighbourhood. The second result computes the components
of the differential of `y ↦ (h i y)ᵢ` with Tau Ceti's `TauCeti.mvfderiv_apply_apply`.

## Main results

* `MDifferentiableOn.exists_mem_maximalAtlas_eqOn_of_injective_mfderiv`: a holomorphic map
  `M → E` with injective differential at `x` is a holomorphic chart near `x`.
* `SymplecticGeometry.exists_mem_maximalAtlas_eqOn_of_injective_mfderiv_pi`: holomorphic functions
  with jointly injective differentials at `x` are holomorphic coordinates near `x`.

## References

* [R. C. Gunning and H. Rossi, *Analytic Functions of Several Complex Variables*][GunningRossi1965],
  Chapter I, §B (the holomorphic inverse function theorem).
-/

public section

open Function Set
open scoped ContDiff Manifold Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] {n : ℕ∞ω}
  [IsManifold 𝓘(ℂ, E) n M] {s W : Set M} {x : M}

/-- **Holomorphic maps with injective differential are charts.** Let `Φ : M → E` be holomorphic on
a neighbourhood `s` of `x`, with injective complex differential at `x`. Then for every
neighbourhood `W` of `x`, some chart `e` of the maximal `C^n` atlas of `M` (for any `n`, including
`ω`) has `x` in its source, its source inside `W`, and agrees with `Φ` on its source. -/
theorem MDifferentiableOn.exists_mem_maximalAtlas_eqOn_of_injective_mfderiv {Φ : M → E}
    (hΦ : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E) Φ s) (hs : s ∈ 𝓝 x)
    (hinj : Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) Φ x)) (hW : W ∈ 𝓝 x) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) n M, x ∈ e.source ∧ e.source ⊆ W ∧ EqOn e Φ e.source := by
  -- Both tangent spaces are `E`, so the injective differential is bijective.
  have : FiniteDimensional ℂ (TangentSpace 𝓘(ℂ, E) x) := inferInstanceAs (FiniteDimensional ℂ E)
  have : FiniteDimensional ℂ (TangentSpace 𝓘(ℂ, E) (Φ x)) :=
    inferInstanceAs (FiniteDimensional ℂ E)
  have hb : Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) Φ x) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) Φ x).toLinearMap)).1 hinj⟩
  exact (hΦ.isLocalDiffeomorphAt_of_bijective_mfderiv (n := n) hs hb
    ).exists_mem_maximalAtlas_eqOn hW

namespace SymplecticGeometry

/-- **Holomorphic coordinates from jointly injective differentials.** Let `h i : M → ℂ`, for `i` in
a finite type `ι`, be holomorphic on a neighbourhood `s` of `x`, with the differentials
`v ↦ (mfderiv (h i) x v)ᵢ` jointly injective, and let `L : (ι → ℂ) ≃L[ℂ] E`. Then for every
neighbourhood `W` of `x`, some chart `e` of the maximal `C^n` atlas of `M` (for any `n`, including
`ω`) has `x` in its source, its source inside `W`, and is `y ↦ L (h i y)ᵢ` on its source. Such an
`L` exists exactly when `Nat.card ι = Module.finrank ℂ E`
(`ContinuousLinearEquiv.ofFinrankEq`). -/
theorem exists_mem_maximalAtlas_eqOn_of_injective_mfderiv_pi {ι : Type*} [Finite ι]
    {h : ι → M → ℂ} (hh : ∀ i, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) (h i) s) (hs : s ∈ 𝓝 x)
    (hinj : Injective fun v i ↦ mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (h i) x v) (L : (ι → ℂ) ≃L[ℂ] E)
    (hW : W ∈ 𝓝 x) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) n M, x ∈ e.source ∧ e.source ⊆ W ∧
      ∀ y ∈ e.source, e y = L fun i ↦ h i y := by
  have := Fintype.ofFinite ι
  set G : M → ι → ℂ := fun y i ↦ h i y
  set L' : (ι → ℂ) →L[ℂ] E := L.toContinuousLinearMap
  have hG : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G s := mdifferentiableOn_pi_space_iff.2 hh
  have hGx : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G x := hG.mdifferentiableAt hs
  -- The differential of `G` has the differentials of the `h i` as components. Tau Ceti states this
  -- for `mvfderiv`, which is `mfderiv` followed by `fromTangentSpace`, the identity by definition.
  have hcomp (v : TangentSpace 𝓘(ℂ, E) x) (i : ι) :
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G x v i = mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (h i) x v :=
    TauCeti.mvfderiv_apply_apply hGx v i
  have hLG : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E) (L' ∘ G) s :=
    L'.mdifferentiable.comp_mdifferentiableOn hG
  have hinj' : Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (L' ∘ G) x) := by
    intro v w hvw
    rw [mfderiv_comp x L'.mdifferentiableAt hGx, ContinuousLinearMap.mfderiv_eq] at hvw
    simp only [L', ContinuousLinearEquiv.coe_coe] at hvw
    refine hinj (funext fun i ↦ ?_)
    simp only [← hcomp]
    exact congrFun (L.injective hvw) i
  obtain ⟨e, he, hxe, heW, hee⟩ :=
    hLG.exists_mem_maximalAtlas_eqOn_of_injective_mfderiv (n := n) hs hinj' hW
  exact ⟨e, he, hxe, heW, fun y hy ↦ by simpa [L', G] using hee hy⟩

end SymplecticGeometry

end
