/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.Basic

/-!
# The frozen perturbation term under the action of the groups of the data

A family `γ : (α : A) → α.val.Γ` of elements of the groups of the data acts on thickened maps:
`γ • x` has the curve, map, parameter and markings of `x`, and its isomorphism `φ α` is that of
`x` followed by the isomorphism of fibres `α.val.chart.fibreIso (γ α) (x.b α)`. This file shows
that the frozen perturbation term of `γ • x` is that of `x` read through the action of the
inverses `α.val.ρ (γ α)⁻¹` on the parameters, factor by factor. This is a step towards the
invariance of the regular locus of the thickened spaces under the action of the groups of the
data ([Pardon2016], Definitions 9.2.4 and 9.2.5).

* `SymplecticGeometry.StableMap.ThickenedMap.smul_frozenPerturbation`: the frozen term of `γ • x`
  is the frozen term of `x` composed with `ContinuousLinearMap.piMap` of the maps
  `α.val.ρ (γ α)⁻¹`. Each summand is a pullback along `x.φ α` followed by `fibreIso`; writing
  `e α` as `α.val.ρ (γ α) (α.val.ρ (γ α)⁻¹ (e α))`, the invariance of the pullback
  (`SymplecticGeometry.StableMap.Datum.pullback_trans_fibreIso`) removes `fibreIso`.
* `SymplecticGeometry.StableMap.ThickenedMap.frozenPerturbation_eq_smul_comp`: the converse
  form, the frozen term of `x` as that of `γ • x` composed with the maps `α.val.ρ (γ α)`, whose
  value at `x.e` is `(γ • x).e`; this is the form that
  `SymplecticGeometry.StableMap.IsRegularAt.of_comp` takes. It follows from the first by
  `SymplecticGeometry.StableMap.Perturbation.comp_piMap_ρ_inv_comp_piMap_ρ`: reading any
  perturbation term through the maps `α.val.ρ (γ α)⁻¹` and then through the maps `α.val.ρ (γ α)`
  gives it back.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.4 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableMap

open TauCeti

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

/-- Reading a perturbation term with parameters in `(α : A) → α.val.E` through the inverses
`α.val.ρ (γ α)⁻¹` and then through the maps `α.val.ρ (γ α)`, factor by factor, gives the term
back. -/
theorem Perturbation.comp_piMap_ρ_inv_comp_piMap_ρ {ι : Type*} {C : ι → Type*}
    [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)]
    {J : SmoothAlmostComplexStructure I M} {A : Finset (Datum I M g n)}
    (γ : (α : A) → α.val.Γ) (η : Perturbation C ((α : A) → α.val.E) J) :
    (η.comp (ContinuousLinearMap.piMap fun α : A ↦
        LinearMap.toContinuousLinearMap (α.val.ρ (γ α)⁻¹))).comp
      (ContinuousLinearMap.piMap fun α : A ↦
        LinearMap.toContinuousLinearMap (α.val.ρ (γ α))) = η := by
  rw [Perturbation.comp_comp]
  convert Perturbation.comp_id η
  ext e α
  simp

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

/-- **The frozen term under the action of the groups of the data.** For a family `γ` of elements
of the groups of the data of `A` and a thickened map `x`, the frozen perturbation term of `γ • x`
is that of `x` read on the parameters moved by `α.val.ρ (γ α)⁻¹` on the factor of each datum
`α`. -/
theorem smul_frozenPerturbation (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) :
    (γ • x).frozenPerturbation = x.frozenPerturbation.comp
      (ContinuousLinearMap.piMap fun α ↦ LinearMap.toContinuousLinearMap (α.val.ρ (γ α)⁻¹)) := by
  ext u z : 3
  refine ContinuousLinearMap.ext fun e ↦ ?_
  rw [Perturbation.toFun_comp, ContinuousLinearMap.comp_apply, frozenPerturbation_toFun_apply,
    frozenPerturbation_toFun_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_φ, ← (α.val.ρ).self_inv_apply (γ α) (e α), Datum.pullback_trans_fibreIso,
    ContinuousLinearMap.coe_piMap', Pi.map_apply, LinearMap.coe_toContinuousLinearMap', smul_p]
  -- The two sides differ only by the curve of `γ • x`, which is that of `x` (`smul_curve`) and
  -- cannot be rewritten, since the point `z` and the map `u` depend on it.
  rfl

/-- **The frozen term of `x` through that of `γ • x`.** For a family `γ` of elements of the
groups of the data of `A` and a thickened map `x`, the frozen perturbation term of `x` is that of
`γ • x` read on the parameters moved by `α.val.ρ (γ α)` on the factor of each datum `α`; this map
sends `x.e` to `(γ • x).e` (`ThickenedMap.smul_e`). -/
theorem frozenPerturbation_eq_smul_comp (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) :
    x.frozenPerturbation = (γ • x).frozenPerturbation.comp
      (ContinuousLinearMap.piMap fun α ↦ LinearMap.toContinuousLinearMap (α.val.ρ (γ α))) := by
  rw [smul_frozenPerturbation, Perturbation.comp_piMap_ρ_inv_comp_piMap_ρ]

end ThickenedMap

end StableMap

end SymplecticGeometry

end
