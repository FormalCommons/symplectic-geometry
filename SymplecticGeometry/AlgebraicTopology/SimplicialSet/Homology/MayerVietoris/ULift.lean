/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.ULift
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.MapCoefficients
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris.MapCoefficients

/-!
# The Mayer–Vietoris connecting morphism across universes

Tau Ceti's universe lift `SSet.uliftFunctor` preserves colimits, so it carries a pushout square
`sq` of simplicial sets in `SSet.{v}` to a pushout square `sq.map SSet.uliftFunctor` in
`SSet.{max v u}`, and it preserves monomorphisms (`SSet.mono_uliftFunctor_map`). This file shows
that the comparisons of simplicial homology across universes commute with Tau Ceti's
Mayer–Vietoris connecting morphism `SSet.mayerVietorisδ`:

* the relabelling `SSet.chainComplexUliftIso` of chains, for coefficients in any abelian category
  (`SSet.mayerVietorisδ_comp_homologyMap_chainComplexUliftIso_hom`);
* the comparison `SSet.uliftHomologyIso`, which also lifts the coefficient module
  (`SSet.map_mayerVietorisδ_comp_uliftHomologyIso_hom`).

The first is Mathlib's `HomologicalComplex.HomologySequence.δ_naturality` applied to the
relabelling of the Mayer–Vietoris short exact sequences; it follows the proof of Tau Ceti's
`SSet.mayerVietorisδ_naturality`, where both squares lie in one universe. The second combines it
with the library's `SSet.mayerVietorisδ_functor_naturality` for the lift of modules.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2, the
  Mayer–Vietoris sequences.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace SSet

variable {X₁ X₂ X₃ X₄ : SSet.{v}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
  (sq : IsPushout t l r b)

section Relabel

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{v} C] [HasCoproducts.{max v u} C]
  (R : C)

/-- The relabelling `SSet.chainComplexUliftIso` of the chains of the corners of a pushout square of
simplicial sets, as a map from its Mayer–Vietoris short complex of chain complexes to that of the
lifted square. -/
def mayerVietorisShortComplexUliftMap :
    (sq.map ((chainComplexFunctor.{v} C).obj R)).shortComplex ⟶
      ((sq.map uliftFunctor.{u}).map ((chainComplexFunctor.{max v u} C).obj R)).shortComplex where
  τ₁ := (X₁.chainComplexUliftIso.{v, u} R).hom
  τ₂ := biprod.map (X₂.chainComplexUliftIso.{v, u} R).hom (X₃.chainComplexUliftIso.{v, u} R).hom
  τ₃ := (X₄.chainComplexUliftIso.{v, u} R).hom
  comm₁₂ := by
    apply biprod.hom_ext <;>
      simp [CommSq.shortComplex, chainComplexMap_comp_chainComplexUliftIso_hom]
  comm₂₃ := by
    apply biprod.hom_ext' <;>
      simp [CommSq.shortComplex, chainComplexMap_comp_chainComplexUliftIso_hom]

@[simp]
lemma mayerVietorisShortComplexUliftMap_τ₁ :
    (mayerVietorisShortComplexUliftMap sq R).τ₁ = (X₁.chainComplexUliftIso.{v, u} R).hom :=
  (rfl)

@[simp]
lemma mayerVietorisShortComplexUliftMap_τ₂ :
    (mayerVietorisShortComplexUliftMap sq R).τ₂ =
      biprod.map (X₂.chainComplexUliftIso.{v, u} R).hom (X₃.chainComplexUliftIso.{v, u} R).hom :=
  (rfl)

@[simp]
lemma mayerVietorisShortComplexUliftMap_τ₃ :
    (mayerVietorisShortComplexUliftMap sq R).τ₃ = (X₄.chainComplexUliftIso.{v, u} R).hom :=
  (rfl)

variable [Mono t]

/-- The Mayer–Vietoris connecting morphism commutes with the relabelling
`SSet.chainComplexUliftIso` of chains across universes: for a pushout square `sq` of simplicial
sets with a monomorphism on top, the connecting morphism `Hₙ(X₄; R) ⟶ Hₘ(X₁; R)` followed by the
relabelling of `X₁` is the relabelling of `X₄` followed by the connecting morphism of the lifted
square. -/
@[reassoc]
theorem mayerVietorisδ_comp_homologyMap_chainComplexUliftIso_hom (n m : ℕ) (h : m + 1 = n) :
    mayerVietorisδ R sq n m h ≫
        HomologicalComplex.homologyMap (X₁.chainComplexUliftIso.{v, u} R).hom m =
      HomologicalComplex.homologyMap (X₄.chainComplexUliftIso.{v, u} R).hom n ≫
        mayerVietorisδ R (sq.map uliftFunctor.{u}) n m h := by
  have := HomologicalComplex.HomologySequence.δ_naturality
    (mayerVietorisShortComplexUliftMap sq R) (shortExact_mayerVietorisShortComplex R sq)
    (shortExact_mayerVietorisShortComplex R (sq.map uliftFunctor.{u})) n m h
  rwa [mayerVietorisShortComplexUliftMap_τ₁, mayerVietorisShortComplexUliftMap_τ₃,
    ← mayerVietorisδ_def R sq n m h, ← mayerVietorisδ_def R _ n m h] at this

end Relabel

section Module

variable {k : Type w} [Ring k]

/-- The comparison `SSet.uliftHomologyIso` is the identification
`SSet.homologyMapCoefficientsIso` of the lift of the homology with the homology with lifted
coefficients, followed by the relabelling `SSet.chainComplexUliftIso` of the simplices. -/
lemma uliftHomologyIso_hom_eq (X : SSet.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (X.uliftHomologyIso.{w, v, u} M n).hom =
      (homologyMapCoefficientsIso (ModuleCat.uliftFunctor.{u} k) M X n).hom ≫
        HomologicalComplex.homologyMap
          (X.chainComplexUliftIso.{v, u} ((ModuleCat.uliftFunctor.{u} k).obj M)).hom n := by
  rw [uliftHomologyIso_hom, homologyMapCoefficientsIso_hom, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, mapChainComplexUliftIso_hom]

variable [Mono t]

/-- **The comparison of simplicial homology across universes commutes with the Mayer–Vietoris
connecting morphism.** For a pushout square `sq` of simplicial sets in `SSet.{v}` with a
monomorphism on top and `M : ModuleCat.{v} k`, the universe lift of the connecting morphism
`Hₙ(X₄; M) ⟶ Hₘ(X₁; M)` followed by the comparison `SSet.uliftHomologyIso` for `X₁` is the
comparison for `X₄` followed by the connecting morphism of the lifted square
`sq.map SSet.uliftFunctor` with coefficients in the lift of `M`. -/
@[reassoc]
theorem map_mayerVietorisδ_comp_uliftHomologyIso_hom (M : ModuleCat.{v} k) (n m : ℕ)
    (h : m + 1 = n) :
    (ModuleCat.uliftFunctor.{u} k).map (mayerVietorisδ M sq n m h) ≫
        (X₁.uliftHomologyIso.{w, v, u} M m).hom =
      (X₄.uliftHomologyIso.{w, v, u} M n).hom ≫
        mayerVietorisδ ((ModuleCat.uliftFunctor.{u} k).obj M) (sq.map uliftFunctor.{u}) n m h := by
  rw [uliftHomologyIso_hom_eq, uliftHomologyIso_hom_eq, Category.assoc,
    ← mayerVietorisδ_comp_homologyMap_chainComplexUliftIso_hom,
    mayerVietorisδ_functor_naturality_assoc]

end Module

end SSet

end
