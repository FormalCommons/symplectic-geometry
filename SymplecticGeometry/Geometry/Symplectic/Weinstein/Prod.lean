/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.Prod
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod
import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Prod
import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Prod
import SymplecticGeometry.Topology.Maps.Proper
import TauCeti.Geometry.Manifold.Flow.Prod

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

The form is symplectic by `TauCeti.SmoothTwoForm.IsSymplectic.prodSelf`. The field is smooth by
`TauCeti.Manifold.contMDiff_prodVectorField`, complete by
`TauCeti.IsCompleteVectorField.prodVectorField`, and Liouville since its interior product with
the product form is `pr₁^* (ι_X ω) + pr₂^* (ι_Y τ)`
(`TauCeti.SmoothTwoForm.interior_prodVectorField_prod_of_interior_eq`), a primitive of the
product form (`TauCeti.SmoothTwoForm.mextDeriv_mpullback_fst_add_mpullback_snd`). These
statements are for the product model `𝓘(ℝ, E).prod 𝓘(ℝ, F)`, equal to `𝓘(ℝ, E × F)`
(`modelWithCornersSelf_prod`) but not definitionally; they pass to `𝓘(ℝ, E × F)` through a
model `I₀` equal to the product model, which is then substituted, as in Tau Ceti's
`TauCeti.Manifold.contMDiff_prodVectorField_chartedSpaceProd`. The sum is proper by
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

/-- The conditions of a Weinstein structure on the field of a product, over any model `I₀` of
`M × N` equal to the product model, for a form with the values of the product form: the field is
smooth, Liouville and complete. -/
private theorem prod_field (hW : IsWeinsteinStructure ω X f)
    (hW' : IsWeinsteinStructure τ Y g) (I₀ : ModelWithCorners ℝ (E × F) (E × F))
    (hI : I₀ = 𝓘(ℝ, E).prod 𝓘(ℝ, F)) [IsManifold I₀ (⊤ : ℕ∞) (M × N)] (Ω : SmoothTwoForm I₀ (M × N))
    (hΩ : Ω.val = (ω.prod τ).val) :
    ContMDiff I₀ I₀.tangent (⊤ : ℕ∞) (T% (prodVectorField X Y)) ∧
      IsLiouvilleVectorField Ω.val (prodVectorField X Y) ∧
        IsCompleteVectorField (I := I₀) (prodVectorField X Y) := by
  subst hI
  obtain rfl : Ω = ω.prod τ := Subtype.ext hΩ
  have hZ := contMDiff_prodVectorField hW.contMDiff_field hW'.contMDiff_field
  refine ⟨hZ, ?_,
    hW.isCompleteVectorField.prodVectorField hW'.isCompleteVectorField⟩
  -- `ι_(X, Y) (ω ⊕ τ) = pr₁^* (ι_X ω) + pr₂^* (ι_Y τ)`, a primitive of `ω ⊕ τ`.
  have hX : RoughForm.interior X ω.val = (ω.interiorₗ hW.fieldSection).val := by
    rw [SmoothTwoForm.coe_interiorₗ, coe_fieldSection]
  have hY : RoughForm.interior Y τ.val = (τ.interiorₗ hW'.fieldSection).val := by
    rw [SmoothTwoForm.coe_interiorₗ, coe_fieldSection]
  rw [isLiouvilleVectorField_iff_mextDeriv_interior_eq (ω.prod τ).mdifferentiable
      (hZ.mdifferentiable (by simp))
      ((SmoothForm.isClosed_def _).1 (hW.isSymplectic.prod hW'.isSymplectic).isClosed),
    SmoothTwoForm.interior_prodVectorField_prod_of_interior_eq hX hY]
  exact SmoothTwoForm.mextDeriv_mpullback_fst_add_mpullback_snd (hX ▸ hW.mextDeriv_interior)
    (hY ▸ hW'.mextDeriv_interior)

/-- **Products of Weinstein structures.** If `(ω, X, f)` is a Weinstein structure on `M` and
`(τ, Y, g)` one on `N` with `g` Morse, then the product form `pr₁^* ω + pr₂^* τ`, the product field
`(X, Y)` and the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` form a Weinstein structure on
`M × N`, in the product charts with values in `E × F`.

The Morse condition on `g` cannot simply be dropped: a sum of two birth–death points is neither
a nondegenerate nor a birth–death critical point. -/
theorem prod (hW : IsWeinsteinStructure ω X f) (hW' : IsWeinsteinStructure τ Y g)
    (hg : IsMorse 𝓘(ℝ, F) g) :
    IsWeinsteinStructure (ω.prodSelf τ) (prodVectorField X Y) (f ∘ Prod.fst + g ∘ Prod.snd) := by
  obtain ⟨h₂, h₃, h₄⟩ := prod_field hW hW' _ modelWithCornersSelf_prod
    (ω.prodSelf τ) (funext (SmoothTwoForm.prodSelf_apply ω τ))
  obtain ⟨a, ha⟩ := hW.bddBelow
  obtain ⟨b, hb⟩ := hW'.bddBelow
  exact ⟨hW.isSymplectic.prodSelf hW'.isSymplectic, h₂, h₃, h₄,
    hW.isProperMap.comp_fst_add_comp_snd ⟨a, ha⟩ hW'.isProperMap ⟨b, hb⟩,
    ⟨a + b, by rintro _ ⟨p, rfl⟩; exact add_le_add (ha ⟨p.1, rfl⟩) (hb ⟨p.2, rfl⟩)⟩,
    hW.isGeneralizedMorse.comp_fst_add_comp_snd_chartedSpaceProd hg,
    hW.isGradientLike.prodVectorField hW'.isGradientLike
      (hW.isGeneralizedMorse.contMDiff.mdifferentiable (by simp))
      (hW'.isGeneralizedMorse.contMDiff.mdifferentiable (by simp))⟩

end IsWeinsteinStructure

end SymplecticGeometry

end
