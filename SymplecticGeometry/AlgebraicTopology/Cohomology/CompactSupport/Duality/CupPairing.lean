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
# Integral classes with cup pairing one

Let `M` be a compact manifold of dimension `n = p + q` with a homological orientation, of finite
CW type, whose rational homology `H_q(M; ℚ)` is nonzero. Then there are integral classes
`α ∈ Hᵖ(M; ℤ)` and `β ∈ H^q(M; ℤ)` with `⟨α ⌣ β, [M]_ℤ⟩ = 1`
(`TauCeti.HomologicalOrientation.exists_singularCupPairing_intFundamentalClass_eq_one`).

The integral homology `H_q(M; ℤ)` maps onto `ℤ`
(`TauCeti.exists_surjective_singularHomology_int_of_nontrivial`). Over `ℤ` the Kronecker map
`H^q(M; ℤ) → Hom(H_q(M; ℤ), ℤ)` is onto (`TopCat.singularKronecker_surjective`), so such a
surjection is the Kronecker map of a class `β`. Take `x ∈ H_q(M; ℤ)` with `⟨β, x⟩ = 1`; integral
Poincaré duality
(`TauCeti.HomologicalOrientation.exists_forall_singularCupPairing_eq_singularKronecker`) gives
`α` with `⟨α ⌣ β, [M]_ℤ⟩ = ⟨β, x⟩ = 1`.

For a compact smooth oriented surface of positive genus the hypotheses hold with `p = q = 1`
(`TauCeti.Manifold.Orientation.exists_singularCupPairing_intFundamentalClass_eq_one`), since a
compact manifold has finite CW type (`TauCeti.FiniteCWType.of_isManifold`) and the genus is half
the rank of `H₁(M; ℚ)` (`TauCeti.surfaceGenus_def`).

## Main results

* `TauCeti.HomologicalOrientation.exists_singularCupPairing_intFundamentalClass_eq_one`: classes
  `α ∈ Hᵖ(M; ℤ)` and `β ∈ H^q(M; ℤ)` with `⟨α ⌣ β, [M]_ℤ⟩ = 1`.
* `TauCeti.Manifold.Orientation.exists_singularCupPairing_intFundamentalClass_eq_one`: classes
  `α, β ∈ H¹(S; ℤ)` with `⟨α ⌣ β, [S]_ℤ⟩ = 1` on an oriented surface `S` of positive genus.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (Poincaré
  duality and the cup product pairing).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicTopology Module
open scoped Manifold ContDiff

-- Cohomology with coefficients `ℤ` below has the structure `ModuleCat.instLinear`, as Tau Ceti's
-- duality for the cup pairing has. See the implementation notes of
-- `SymplecticGeometry/AlgebraicTopology/Cohomology/LinearCongr.lean`.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

/-- On a compact manifold `M` of finite CW type and dimension `n = p + q` with a homological
orientation, if the rational homology `H_q(M; ℚ)` is nonzero, there are integral classes
`α ∈ Hᵖ(M; ℤ)` and `β ∈ H^q(M; ℤ)` whose cup product takes the value `1` on the integral
fundamental class: `⟨α ⌣ β, [M]_ℤ⟩ = 1`. -/
theorem exists_singularCupPairing_intFundamentalClass_eq_one [FiniteCWType M] {p q : ℕ}
    (h : p + q = n) (h₁ : Nontrivial (((singularChains ℚ).obj (TopCat.of M)).homology q)) :
    ∃ (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p)
      (β : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) q),
      (TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn) α β = 1 := by
  obtain ⟨f, hf⟩ := exists_surjective_singularHomology_int_of_nontrivial M q h₁
  obtain ⟨x, hx⟩ := hf 1
  obtain ⟨β, hβ⟩ := (TopCat.of M).singularKronecker_surjective (𝟙_ (ModuleCat.{0} ℤ))
    (𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ) q (ModuleCat.ofHom f)
  obtain ⟨α, hα⟩ := o.exists_forall_singularCupPairing_eq_singularKronecker hn h x
  exact ⟨α, β, (hα β).trans (congr($hβ x).trans hx)⟩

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
  rw [surfaceGenus_def, singularHomologyFunctor_obj_obj] at hg
  exact HomologicalOrientation.exists_singularCupPairing_intFundamentalClass_eq_one
    (p := 1) (q := 1) _ hn rfl (Module.nontrivial_of_finrank_pos (R := ℚ) (by omega))

end TauCeti.Manifold.Orientation

end
