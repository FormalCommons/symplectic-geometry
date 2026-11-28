/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

/-!
# The fundamental class over `ℤ`

Tau Ceti gives a compact homologically oriented manifold `M` two fundamental classes in
`Hₙ(M; ℤ)`, the homology of singular chains over `ℤ` with coefficients the unit object `ℤ` of
`ModuleCat ℤ`:

* `TauCeti.HomologicalOrientation.intFundamentalClass`, the image of the fundamental class
  `[M] ∈ Hₙ(M; ULift ℤ)` under the coefficient isomorphism `TauCeti.uliftIntIso`;
* `TauCeti.HomologicalOrientation.fundamentalClassOver hn ℤ`, its image under the change of
  coefficient ring `TopCat.restrictScalarsHomologyMap` along `Int.castRingHom ℤ`.

This file shows that they are equal
(`TauCeti.HomologicalOrientation.fundamentalClassOver_int`), so that results stated for
`fundamentalClassOver` over any commutative ring, such as the degree formula for cup pairings,
apply to `intFundamentalClass`, for which Tau Ceti proves integral Poincaré duality.

The comparison holds for every class: on singular homology with coefficients in `ULift ℤ`, the
change of coefficient ring along `Int.castRingHom ℤ` is the map induced by `TauCeti.uliftIntIso`
(`TopCat.restrictScalarsHomologyMap_int_apply`), since both apply `x ↦ x.down` to the coefficient
of each simplex.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (the fundamental
  class) and Section 3.A (change of coefficients).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicTopology HomologicalComplex

namespace TopCat

/-- On singular homology with coefficients in `ULift ℤ`, the change of coefficient ring along
`Int.castRingHom ℤ` agrees with the map induced by the coefficient isomorphism
`TauCeti.uliftIntIso : ULift ℤ ≅ ℤ`. -/
theorem restrictScalarsHomologyMap_int_apply (X : TopCat.{0}) (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    X.restrictScalarsHomologyMap (Int.castRingHom ℤ) (ModuleCat.uliftUnitToRestrictScalars _) n x =
      (((singularHomologyFunctor (ModuleCat ℤ) n).map TauCeti.uliftIntIso.hom).app X).hom x := by
  set K := (toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ))
  set φ := X.restrictScalarsChainMap (Int.castRingHom ℤ) (ModuleCat.uliftUnitToRestrictScalars _)
  set ψ := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map TauCeti.uliftIntIso.hom).app
    (toSSet.obj X)
  -- Restriction of scalars along `Int.castRingHom ℤ` is the identity on elements.
  set e := ModuleCat.restrictScalarsId' (Int.castRingHom ℤ) (RingHom.ext_int _ _)
  have hc : ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℤ) ≫ e.hom.app (𝟙_ _) =
      TauCeti.uliftIntIso.hom := by
    ext x
    simp only [e, ModuleCat.restrictScalarsId', NatIso.ofComponents_hom_app, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    refine (ModuleCat.restrictScalarsId'App_hom_apply (Int.castRingHom ℤ) _ _ _).trans ?_
    exact (ModuleCat.uliftUnitToRestrictScalars_apply _ x).trans
      (Int.cast_id.trans (TauCeti.uliftIntIso_hom_apply x).symm)
  -- The two chain maps agree on chains.
  have hφ : φ.f n ≫ e.hom.app (K.X n) = ψ.f n := by
    refine SSet.chainComplex_hom_ext fun σ ↦ ?_
    rw [ιChainComplex_restrictScalarsChainMap_f_assoc, NatTrans.naturality, ← Category.assoc, hc,
      SSet.ιChainComplex_chainComplexFunctor_map_app_f, Functor.id_map]
  -- Compare the two maps on the class of a cycle `z`. The objects of the restricted complex are
  -- those of `K` on elements, so the steps are chained as terms.
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    (((toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ n)).1 inferInstance x
  have h1 := congr(($(X.homologyπ_restrictScalarsHomologyMap (Int.castRingHom ℤ)
    (ModuleCat.uliftUnitToRestrictScalars _) n)).hom z)
  have h2 := congr(($(homologyπ_naturality ψ n)).hom z)
  have h3 := congr(($((K.sc n).mapCyclesIso_hom_iCycles
    (ModuleCat.restrictScalars (Int.castRingHom ℤ)))).hom (cyclesMap φ n z))
  have h4 := congr(($(cyclesMap_i φ n)).hom z)
  have h5 := congr(($(cyclesMap_i ψ n)).hom z)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2 h3 h4 h5
  have hw : ((K.sc n).mapCyclesIso (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom
      (cyclesMap φ n z) = cyclesMap ψ n z :=
    (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance
      (h3.trans (h4.trans (congr(($hφ).hom _).trans h5.symm)))
  exact h1.trans ((congrArg (K.homologyπ n).hom hw).trans h2.symm)

end TopCat

namespace TauCeti.HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : Module.finrank ℝ E = n)

/-- The fundamental class over the ring `ℤ` is the integral fundamental class: both are the
fundamental class with its coefficients `ULift ℤ` read in `ℤ`. -/
@[simp]
theorem fundamentalClassOver_int : o.fundamentalClassOver hn ℤ = o.intFundamentalClass hn := by
  rw [fundamentalClassOver_def, intFundamentalClass_def]
  exact (TopCat.of M).restrictScalarsHomologyMap_int_apply n _

end TauCeti.HomologicalOrientation
