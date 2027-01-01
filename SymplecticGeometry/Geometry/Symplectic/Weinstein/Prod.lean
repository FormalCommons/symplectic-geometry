/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.Prod
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod
import SymplecticGeometry.Geometry.Manifold.Flow.Prod
import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Prod
import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Prod
import SymplecticGeometry.Topology.Maps.Proper

/-!
# Products of Weinstein structures

Let `(ω, X, f)` be a Weinstein structure on `M` and `(τ, Y, g)` one on `N`
(`SymplecticGeometry.IsWeinsteinStructure`). On `M × N`, the product form `pr₁^* ω + pr₂^* τ`,
the product field `(X, Y)` and the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` form a Weinstein
structure, provided that `g` is Morse (`TauCeti.IsMorse`)
(`SymplecticGeometry.IsWeinsteinStructure.prod`). Some such condition is needed: near a pair of
birth–death points the sum is, in suitable coordinates, `x³ + y³` plus a nondegenerate quadratic
form, whose critical point at the origin is neither nondegenerate nor of birth–death type.

The product `M × N` is read in the product charts with values in `E × F`
(`TauCeti.chartedSpaceProd` and `TauCeti.isManifold_chartedSpaceProd`, local instances), so
that it is a boundaryless manifold over `𝓘(ℝ, E × F)`, as `IsWeinsteinStructure` asks, and the
form is `TauCeti.SmoothTwoForm.prodSelf`, Tau Ceti's product form read over that model.

## Main declarations

* `SymplecticGeometry.IsWeinsteinStructure.prod`: the product of two Weinstein structures, the
  second with a Morse function, is a Weinstein structure.

## Implementation notes

Each condition comes from a lemma about products over the model `𝓘(ℝ, E × F)`. The form is
symplectic by `TauCeti.SmoothTwoForm.IsSymplectic.prodSelf`. The field is smooth by
`TauCeti.Manifold.contMDiff_prodVectorField_chartedSpaceProd`, Liouville by
`TauCeti.IsLiouvilleVectorField.prodSelf`, and complete by
`TauCeti.IsCompleteVectorField.prodVectorField_chartedSpaceProd`. The sum is proper by
`IsProperMap.comp_fst_add_comp_snd`, generalized Morse by
`SymplecticGeometry.IsGeneralizedMorse.comp_fst_add_comp_snd_chartedSpaceProd`, and the product
field is gradient-like for it by `SymplecticGeometry.IsGradientLike.prodVectorField`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Definition 11.10 (Weinstein structures)
-/

public section

open Set TauCeti TauCeti.Manifold
open scoped Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) (⊤ : ℕ∞) N]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace SymplecticGeometry

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
  {τ : SmoothTwoForm 𝓘(ℝ, F) N} {Y : (y : N) → TangentSpace 𝓘(ℝ, F) y} {g : N → ℝ}

namespace IsWeinsteinStructure

/-- **Products of Weinstein structures.** If `(ω, X, f)` is a Weinstein structure on `M` and
`(τ, Y, g)` one on `N` with `g` Morse, then the product form `pr₁^* ω + pr₂^* τ`, the product field
`(X, Y)` and the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` form a Weinstein structure on
`M × N`, in the product charts with values in `E × F`.

The Morse condition on `g` cannot simply be dropped: a sum of two birth–death points is neither
a nondegenerate nor a birth–death critical point. -/
theorem prod (hW : IsWeinsteinStructure ω X f) (hW' : IsWeinsteinStructure τ Y g)
    (hg : IsMorse 𝓘(ℝ, F) g) :
    IsWeinsteinStructure (ω.prodSelf τ) (prodVectorField X Y) (f ∘ Prod.fst + g ∘ Prod.snd) := by
  obtain ⟨a, ha⟩ := hW.bddBelow
  obtain ⟨b, hb⟩ := hW'.bddBelow
  exact ⟨hW.isSymplectic.prodSelf hW'.isSymplectic,
    contMDiff_prodVectorField_chartedSpaceProd hW.contMDiff_field hW'.contMDiff_field,
    hW.isLiouvilleVectorField.prodSelf hW'.isLiouvilleVectorField hW.isSymplectic.isClosed
      hW'.isSymplectic.isClosed hW.contMDiff_field hW'.contMDiff_field,
    hW.isCompleteVectorField.prodVectorField_chartedSpaceProd hW'.isCompleteVectorField,
    hW.isProperMap.comp_fst_add_comp_snd hW.bddBelow hW'.isProperMap hW'.bddBelow,
    ⟨a + b, by rintro _ ⟨p, rfl⟩; exact add_le_add (ha ⟨p.1, rfl⟩) (hb ⟨p.2, rfl⟩)⟩,
    hW.isGeneralizedMorse.comp_fst_add_comp_snd_chartedSpaceProd hg,
    hW.isGradientLike.prodVectorField hW'.isGradientLike
      (hW.isGeneralizedMorse.contMDiff.mdifferentiable (by simp))
      (hW'.isGeneralizedMorse.contMDiff.mdifferentiable (by simp))⟩

end IsWeinsteinStructure

end SymplecticGeometry

end
