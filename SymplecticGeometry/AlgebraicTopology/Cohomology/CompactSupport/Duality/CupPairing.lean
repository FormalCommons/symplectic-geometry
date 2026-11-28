/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.CupPairing
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
import SymplecticGeometry.AlgebraicTopology.Singular.FiniteCWType
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# Integral classes of degree one with cup pairing one

Let `M` be a compact manifold of dimension `n = p + 1` with a homological orientation, of finite
CW type, whose rational homology `H₁(M; ℚ)` is nonzero. Then there are integral classes
`α ∈ Hᵖ(M; ℤ)` and `β ∈ H¹(M; ℤ)` with `⟨α ⌣ β, [M]_ℤ⟩ = 1`
(`TauCeti.HomologicalOrientation.exists_singularCupPairing_intFundamentalClass_eq_one`).

The integral homology `H₁(M; ℤ)` maps onto `ℤ`
(`TauCeti.exists_surjective_singularHomology_int_of_nontrivial`); in degree one the Kronecker map
is an isomorphism `H¹(M; ℤ) ≃ Hom(H₁(M; ℤ), ℤ)` (`TopCat.singularKroneckerEquivOne`), so such a
surjection is a class `β`. Take `x ∈ H₁(M; ℤ)` with `⟨β, x⟩ = 1`; integral Poincaré duality
(`TauCeti.HomologicalOrientation.exists_forall_singularCupPairing_eq_singularKronecker`) gives
`α` with `⟨α ⌣ β, [M]_ℤ⟩ = ⟨β, x⟩ = 1`.

For a compact smooth oriented surface of positive genus the hypotheses hold with
`p = 1`, since a compact manifold has finite CW type (`TauCeti.FiniteCWType.of_isManifold`) and
the genus is half the rank of `H₁(M; ℚ)`
(`TauCeti.Manifold.Orientation.exists_singularCupPairing_intFundamentalClass_eq_one`).

## Main results

* `TauCeti.HomologicalOrientation.exists_singularCupPairing_intFundamentalClass_eq_one`: classes
  `α ∈ Hᵖ(M; ℤ)` and `β ∈ H¹(M; ℤ)` with `⟨α ⌣ β, [M]_ℤ⟩ = 1`.
* `TauCeti.Manifold.Orientation.exists_singularCupPairing_intFundamentalClass_eq_one`: classes
  `α, β ∈ H¹(S; ℤ)` with `⟨α ⌣ β, [S]_ℤ⟩ = 1` on an oriented surface `S` of positive genus.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (Poincaré
  duality and the cup product pairing).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicTopology Module
open scoped Manifold ContDiff

-- Integral singular cohomology is stated with the linear structure of `ModuleCat ℤ` as a category
-- of modules over a commutative ring, as in Tau Ceti's duality for the cup pairing.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

/-- On a compact manifold `M` of finite CW type and dimension `n = p + 1` with a homological
orientation, if the rational homology `H₁(M; ℚ)` is nonzero, there are integral classes
`α ∈ Hᵖ(M; ℤ)` and `β ∈ H¹(M; ℤ)` whose cup product takes the value `1` on the integral
fundamental class: `⟨α ⌣ β, [M]_ℤ⟩ = 1`. -/
theorem exists_singularCupPairing_intFundamentalClass_eq_one [FiniteCWType M] {p : ℕ}
    (h : p + 1 = n) (h₁ : Nontrivial (((singularChains ℚ).obj (TopCat.of M)).homology 1)) :
    ∃ (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p)
      (β : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1),
      (TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn) α β = 1 := by
  obtain ⟨f, hf⟩ := exists_surjective_singularHomology_int_of_nontrivial M 1 h₁
  obtain ⟨x, hx⟩ := hf 1
  set β := ((TopCat.of M).singularKroneckerEquivOne (𝟙_ (ModuleCat.{0} ℤ))).symm
    (ModuleCat.ofHom f)
  obtain ⟨α, hα⟩ := o.exists_forall_singularCupPairing_eq_singularKronecker hn h x
  refine ⟨α, β, (hα β).trans ?_⟩
  have hβ := ((TopCat.of M).singularKroneckerEquivOne (𝟙_ (ModuleCat.{0} ℤ))).apply_symm_apply
    (ModuleCat.ofHom f)
  rw [TopCat.singularKroneckerEquivOne_apply] at hβ
  exact congr($hβ x).trans hx

end TauCeti.HomologicalOrientation

namespace TauCeti.Manifold.Orientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- On a compact smooth surface `M` with an orientation `o` and of positive genus, there are
integral classes `α, β ∈ H¹(M; ℤ)` whose cup product takes the value `1` on the integral
fundamental class of the homological orientation of `o`: `⟨α ⌣ β, [M]_ℤ⟩ = 1`. -/
theorem exists_singularCupPairing_intFundamentalClass_eq_one
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)) (hn : finrank ℝ E = 2)
    (hg : 0 < surfaceGenus M) :
    ∃ α β : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) 1,
      (TopCat.of M).singularCupPairing ℤ rfl
        ((o.toHomologicalOrientation (n := 1) hn).intFundamentalClass hn) α β = 1 := by
  have := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  have hpos : 0 < finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)) := by
    rw [surfaceGenus_def] at hg
    omega
  have h₁ : Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)) := Module.nontrivial_of_finrank_pos hpos
  -- The genus is defined with the coefficients `ModuleCat.of ℚ ℚ`, which are the tensor unit
  -- `𝟙_ (ModuleCat ℚ)` of the singular chains `singularChains ℚ` by definition.
  exact HomologicalOrientation.exists_singularCupPairing_intFundamentalClass_eq_one _ hn rfl h₁

end TauCeti.Manifold.Orientation

end
