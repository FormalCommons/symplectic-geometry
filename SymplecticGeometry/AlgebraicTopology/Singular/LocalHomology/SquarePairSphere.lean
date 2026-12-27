/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Cubical.Triangulation
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.SquareClass
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology

/-!
# Two squares of the Riemann sphere through and around a point

Write `α : I² → OnePoint ℂ` for the singular square `(s, t) ↦ s + t i`
(`SymplecticGeometry.complexUnitSquare`) read in the Riemann sphere. If a singular square `β`
agrees with `α` on the boundary of `I²`, the difference of the ordered triangulations
`TauCeti.SingularCube.orderedChain` of `α` and `β` is a cycle
(`TauCeti.SingularCube.d_orderedChain_sub_orderedChain_of_eqOn_boundary`). This file shows that
when `β` misses a point `p` of the open unit square, the class of this cycle in
`H₂(OnePoint ℂ; ℤ)` is **minus** the fundamental class of the complex orientation of the sphere
(`SymplecticGeometry.homologyClass_orderedChain_sub_eq_neg_complexFundamentalClass`).

A class of `H₂(OnePoint ℂ; ℤ)` is determined by its image in the local homology at `p`
(`TauCeti.singularHomologyToLocalHomology_injective`). There the fundamental class is the local
orientation of the complex structure, the chain of `β` vanishes since `β` lies in
`OnePoint ℂ ∖ {p}` (`TopPair.singularHomologyπ_moduleCatKerHomologyClass_orderedChain_sub`), and
the chain of `α` is the image under the inclusion `ℂ → OnePoint ℂ` of the
class of `complexUnitSquare` in `H₂(ℂ, ℂ ∖ {p})`, which is minus the local orientation of `ℂ` at
`p` (`SymplecticGeometry.homologyπ_orderedCycleOfCube_complexUnitSquare`). The inclusion carries
the local orientation of `ℂ` at `p` to that of the sphere at `p`
(`TauCeti.localHomologyMap_coe_complexHomologicalOrientation`), as both are read in the affine
chart. The minus sign is Tau Ceti's orientation convention, as `SquareClass.lean` explains.

The argument adapts the proof of Tau Ceti's `TauCeti.uliftIntIso_complexFundamentalClass_eq`,
which compares the fundamental class of the sphere with the class of the standard sphere at the
point `0`, and the comparison of local orientations adapts its private lemma
`uliftIntSingularHomologyIso_hom_complexHomologicalOrientation_zero`, the case `p = 0`.

## Main results

* `TauCeti.localHomologyMap_coe_complexHomologicalOrientation`: the inclusion `ℂ → OnePoint ℂ`
  carries the canonical local orientation of `ℂ` at `p` to that of the Riemann sphere at `p`.
* `SymplecticGeometry.homologyClass_orderedChain_sub_eq_neg_complexFundamentalClass`: the class
  of `orderedChain α - orderedChain β` is minus the fundamental class of the Riemann sphere.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3: local orientations
  and fundamental classes of closed manifolds.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory OnePoint Set
open scoped unitInterval

namespace TauCeti

/-- **The inclusion of `ℂ` in the Riemann sphere preserves the canonical local orientations.** The
inclusion `ℂ → OnePoint ℂ` carries the canonical local orientation of `ℂ` at `p` to that of the
Riemann sphere at `p`, through the map of local homology `H₂(ℂ, ℂ ∖ {p}) → H₂(S², S² ∖ {p})`. -/
theorem localHomologyMap_coe_complexHomologicalOrientation (p : ℂ) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩
        (S := {p}) (T := {(p : OnePoint ℂ)}) (fun _ h ↦ coe_injective h) 2
        (complexHomologicalOrientation ℂ p).val =
      (complexHomologicalOrientation (OnePoint ℂ) p).val := by
  rw [complexHomologicalOrientation_apply_of_mem_maximalAtlas (k := 1)
      (StructureGroupoid.id_mem_maximalAtlas _) (OpenPartialHomeomorph.mem_refl_source p),
    complexHomologicalOrientation_apply_of_mem_maximalAtlas (k := 1) affineChart_mem_maximalAtlas
      (by simp [affineChart_source])]
  -- In the affine chart, the inclusion `ℂ → OnePoint ℂ` is the identity.
  exact OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart Complex.orientation
    Complex.finrank_real_complex ⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩
    (OpenPartialHomeomorph.refl ℂ) affineChart
    (OpenPartialHomeomorph.mem_refl_source p) _
    (Filter.Eventually.of_forall fun z ↦ affineChart_coe z) _

end TauCeti

namespace SymplecticGeometry

open TauCeti

/-- **A square through `p` minus a square around `p` is minus the fundamental class.** Let
`α : I² → OnePoint ℂ` be the square `(s, t) ↦ s + t i` read in the Riemann sphere, and let `β` be a
singular square that agrees with `α` on the boundary of `I²` and misses a point `p` of the open
unit square. Then the class in `H₂(OnePoint ℂ; ℤ)` of the cycle `orderedChain α - orderedChain β`
is minus the fundamental class of the complex orientation of the Riemann sphere, read with
coefficients `ℤ`. The square `α` preserves orientation; the minus sign is Tau Ceti's orientation
convention, as in `SymplecticGeometry.homologyπ_orderedCycleOfCube_complexUnitSquare`. -/
theorem homologyClass_orderedChain_sub_eq_neg_complexFundamentalClass
    {β : SingularCube (TopCat.of (OnePoint ℂ)) 2}
    (hβ : EqOn ((⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩ : C(ℂ, OnePoint ℂ)).comp
      complexUnitSquare) β (Cube.boundary (Fin 2)))
    {p : ℂ} (hp : p ∈ openSquare) (hβp : (p : OnePoint ℂ) ∉ range β) :
    (eqToHom (singularHomologyFunctor_obj_obj ℤ (TopCat.of (OnePoint ℂ)) 2).symm).hom
        (((singularChains ℤ).obj (TopCat.of (OnePoint ℂ))).moduleCatKerHomologyClass (by simp)
          ⟨(SingularCube.orderedChain (X := TopCat.of (OnePoint ℂ))
              ((⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩ : C(ℂ, OnePoint ℂ)).comp
                complexUnitSquare) (ModuleCat.of ℤ ℤ)).hom 1 -
            (SingularCube.orderedChain β (ModuleCat.of ℤ ℤ)).hom 1,
            SingularCube.d_orderedChain_sub_orderedChain_of_eqOn_boundary hβ⟩) =
      -(((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
          (TopCat.of (OnePoint ℂ))).hom (complexFundamentalClass (OnePoint ℂ)) := by
  set j : C(ℂ, OnePoint ℂ) := ⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩
  set o := complexHomologicalOrientation (OnePoint ℂ)
  set P := TopPair.ofSubset ({(p : OnePoint ℂ)}ᶜ : Set (TopCat.of (OnePoint ℂ)))
  have hj : MapsTo (TopCat.ofHom j : TopCat.of ℂ ⟶ TopCat.of (OnePoint ℂ)) ({p}ᶜ : Set ℂ)
      ({(p : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) := fun _ hz h ↦ hz (coe_injective h)
  -- The fundamental class restricts at `p` to the local orientation `o p`.
  have hF : P.singularHomologyπ (ModuleCat.of ℤ ℤ) 2
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
          (TopCat.of (OnePoint ℂ))).hom (complexFundamentalClass (OnePoint ℂ))) =
        (TopPair.uliftIntSingularHomologyIso P 2).hom (o p).val := by
    rw [complexFundamentalClass_def, ← HomologicalOrientation.intFundamentalClass_def,
      ← HomologicalOrientation.uliftIntHomologyIso_hom_fundamentalClass]
    refine (TopPair.uliftIntSingularHomologyIso_hom_singularHomologyπ_apply P 2 _).symm.trans ?_
    rw [← singularHomologyToLocalHomology_eq_singularHomologyπ,
      HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]
  have hα : MapsTo (j.comp complexUnitSquare) (Cube.boundary (Fin 2)) (range P.map) := by
    rw [TopPair.range_ofSubset_map]
    exact fun v hv h ↦ complexUnitSquare_ne_of_mem_boundary hp hv (coe_injective h)
  have hβ' : range β ⊆ range P.map := by
    rw [TopPair.range_ofSubset_map]
    rintro _ ⟨v, rfl⟩ h
    exact hβp ⟨v, h⟩
  rw [eqToHom_singularHomologyFunctor_obj_obj_symm_apply]
  refine singularHomologyToLocalHomology_injective (ModuleCat.of ℤ ℤ) (E := ℂ)
    Complex.finrank_real_complex (p : OnePoint ℂ) ?_
  refine (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ _).trans
    (Eq.trans ?_ (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ _).symm)
  have hR : (P.singularHomologyπ (ModuleCat.of ℤ ℤ) 2).hom
      (-(((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
          (TopCat.of (OnePoint ℂ))).hom (complexFundamentalClass (OnePoint ℂ))) =
        -(TopPair.uliftIntSingularHomologyIso P 2).hom (o p).val :=
    (map_neg _ _).trans (congrArg _ hF)
  refine (TopPair.singularHomologyπ_moduleCatKerHomologyClass_orderedChain_sub (m := 1) hβ hα
    hβ').trans (Eq.trans ?_ hR.symm)
  -- The square `α` is the image of `complexUnitSquare` under the inclusion of pairs.
  have he : (TopPair.Hom.fst (TopPair.ofSubsetMap (TopCat.ofHom j) hj)).hom.comp
      complexUnitSquare = j.comp complexUnitSquare := by
    rw [TopPair.ofSubsetMap_fst, TopCat.hom_ofHom]
  have hcyc : HomologicalComplex.cyclesMap ((TopPair.ofSubset ({p}ᶜ : Set (TopCat.of ℂ))
      ).singularChainComplexMap (TopPair.ofSubsetMap (TopCat.ofHom j) hj) (ModuleCat.of ℤ ℤ)) 2
        (TopPair.orderedCycleOfCube ℤ complexUnitSquare (mapsTo_complexUnitSquare_boundary hp)) =
      TopPair.orderedCycleOfCube ℤ (j.comp complexUnitSquare) hα := by
    rw [TopPair.cyclesMap_orderedCycleOfCube _ _ _ (he ▸ hα)]
    congr 1
  have hloc := localHomologyMap_coe_complexHomologicalOrientation p
  -- `rw` does not match `localHomologyMap_def` against `hloc` up to reducible unfolding.
  erw [localHomologyMap_def] at hloc
  refine (congrArg _ hcyc.symm).trans ?_
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  have hmap : HomologicalComplex.homologyMap ((TopPair.ofSubset ({p}ᶜ : Set (TopCat.of ℂ))
      ).singularChainComplexMap (TopPair.ofSubsetMap (TopCat.ofHom j) hj) (ModuleCat.of ℤ ℤ)) 2 =
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom j) hj)
          (ModuleCat.of ℤ ℤ) 2 := by
    rw [TopPair.singularHomologyMap, SSetPair.homologyMap]
  rw [hmap, homologyπ_orderedCycleOfCube_complexUnitSquare hp, ← ConcreteCategory.comp_apply,
    ← TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom,
    ConcreteCategory.comp_apply, map_neg, map_neg, hloc]

end SymplecticGeometry

end
