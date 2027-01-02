/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Exact
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.ExtChartAt
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Basic
import SymplecticGeometry.Geometry.Symplectic.Lagrangian.Manifold

/-!
# Exact Lagrangian maps: sign of the primitive, composition and dimension zero

This file adds to Tau Ceti's `TauCeti/Geometry/Symplectic/Lagrangian/Exact.lean`, which defines
exact Lagrangian maps (`TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap`) for a
one-form `θ`, meant as a primitive of `σ = -dθ`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_neg_iff`: `f` is an exact
  Lagrangian map for `-θ` with primitive `-h` exactly when it is a Lagrangian map, `h` is
  smooth and `f^*θ = dh`. This translates between Tau Ceti's sign convention `σ = -dθ` and the
  convention `σ = dλ` of Liouville and Weinstein structures, where `λ = -θ`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap.comp_diffeomorph`: precomposing a
  differentiable exact Lagrangian map with a diffeomorphism `φ` of its source gives an exact
  Lagrangian map, with primitive `h ∘ φ`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap.comp_of_mpullback_eq`: following
  a smooth exact Lagrangian map by a smooth map `ψ` with `ψ^*θ' = θ` gives an exact Lagrangian
  map for `θ'` with the same primitive, when the composite has injective differentials and half
  the dimension of the target.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_of_subsingleton`: every map between
  zero-dimensional manifolds is an exact Lagrangian map, for every one-form `θ` and with every
  function as primitive.
-/

public section

namespace TauCeti

namespace SmoothTwoForm

namespace IsNondegenerate

open scoped _root_.Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {θ : SmoothForm I M ℝ 1} {f : N → M}
  {h : N → ℝ}

/-- **Change of sign of the primitive.** A map `f` is an exact Lagrangian map for the one-form
`-θ` with primitive `-h` exactly when it is a Lagrangian map, `h` is smooth, and `f^*θ = dh`. -/
theorem isExactLagrangianMap_neg_iff :
    hσ.IsExactLagrangianMap J (-θ) f (-h) ↔
      hσ.IsLagrangianMap J f ∧ ContMDiff J 𝓘(ℝ) ∞ h ∧
        mpullback J I f θ.val = mextDeriv (RoughForm.ofFunction J h) := by
  have hneg : ContMDiff J 𝓘(ℝ) ∞ (-h) ↔ ContMDiff J 𝓘(ℝ) ∞ h :=
    ⟨fun h' ↦ neg_neg h ▸ h'.neg, ContMDiff.neg⟩
  rw [isExactLagrangianMap_iff, hneg, NegMemClass.coe_neg, map_neg, RoughForm.ofFunction_neg,
    mextDeriv_neg, neg_inj]

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

/-- **Reparametrization.** Precomposing a differentiable exact Lagrangian map `f` with
primitive `h` with a diffeomorphism `φ` of the source gives an exact Lagrangian map with
primitive `h ∘ φ`. -/
theorem IsExactLagrangianMap.comp_diffeomorph [IsManifold J ∞ N] [IsManifold K ∞ P]
    (hL : hσ.IsExactLagrangianMap J θ f h) (hf : MDifferentiable J I f) (φ : P ≃ₘ⟮K, J⟯ N) :
    hσ.IsExactLagrangianMap K θ (f ∘ φ) (h ∘ φ) := by
  have hφ : MDifferentiable K J φ := φ.contMDiff.mdifferentiable (by simp)
  refine ⟨(isLagrangianMap_comp_diffeomorph_iff φ (by simp)).mpr hL.isLagrangianMap,
    hL.contMDiff_primitive.comp φ.contMDiff, ?_⟩
  rw [mpullback_comp hφ hf, hL.mpullback_eq,
    mpullback_mextDeriv_ofFunction hφ (hL.contMDiff_primitive.mdifferentiable (by simp))]

/-- **Pushforward along a map that pulls back the primitive.** Let `f` be a smooth exact
Lagrangian map for `θ` with primitive `h`, and `ψ : M → P` a smooth map with `ψ^*θ' = θ`, where
`θ'` is a one-form on `P` and `τ = -dθ'` is nondegenerate. If `ψ ∘ f` has injective
differentials and its source has half the dimension of `P`, then `ψ ∘ f` is an exact Lagrangian
map for `θ'`, with the same primitive `h`. -/
theorem IsExactLagrangianMap.comp_of_mpullback_eq [IsManifold J ∞ N] [IsManifold K ∞ P]
    [FiniteDimensional ℝ E''] {τ : SmoothTwoForm K P} {hτ : τ.IsNondegenerate}
    {θ' : SmoothForm K P ℝ 1} {ψ : M → P} (hL : hσ.IsExactLagrangianMap J θ f h)
    (hf : ContMDiff J I ∞ f) (hψ : ContMDiff I K ∞ ψ) (hψθ : SmoothForm.mpullback ψ hψ θ' = θ)
    (hτθ : τ = -mextDerivₗ K 1 θ') (hinj : ∀ x, Function.Injective (mfderiv J K (ψ ∘ f) x))
    (hdim : 2 * Module.finrank ℝ E' = Module.finrank ℝ E'') :
    hτ.IsExactLagrangianMap J θ' (ψ ∘ f) h := by
  rw [isExactLagrangianMap_iff_of_finrank hτθ (hψ.comp hf) hinj hdim,
    mpullback_comp (hf.mdifferentiable (by simp)) (hψ.mdifferentiable (by simp)),
    ← SmoothForm.coe_mpullback _ hψ, hψθ]
  exact ⟨hL.contMDiff_primitive, hL.mpullback_eq⟩

/-! ### Dimension zero -/

/-- **Maps between zero-dimensional manifolds.** When the model spaces of `N` and `M` are both
zero, every map `f : N → M` is an exact Lagrangian map for every one-form `θ`, with every function
`h : N → ℝ` as primitive: `N` is discrete, so `h` is smooth, and `f^*θ` and `dh` are one-forms on
the zero tangent spaces of `N`, hence both zero. -/
theorem isExactLagrangianMap_of_subsingleton [Subsingleton E] [Subsingleton E']
    (θ : SmoothForm I M ℝ 1) (f : N → M) (h : N → ℝ) :
    hσ.IsExactLagrangianMap J θ f h := by
  let : DiscreteTopology N := J.discreteTopology N
  exact ⟨isLagrangianMap_of_subsingleton f, contMDiff_of_discreteTopology, Subsingleton.elim _ _⟩

end IsNondegenerate

end SmoothTwoForm

end TauCeti

end
