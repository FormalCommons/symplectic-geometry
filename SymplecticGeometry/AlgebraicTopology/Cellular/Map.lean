/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Map

/-!
# Cellular chain maps of equal cellular maps

Tau Ceti attaches to a cellular map `f` between relative CW complexes, together with a proof `hf`
that it is cellular, a chain map `TauCeti.cellularChainComplexMap C C' hf R` of cellular chain
complexes. This file records that the chain map depends only on `f`: equal cellular maps give
equal chain maps, whatever the cellularity proofs. This lets one rewrite the map inside a
cellular chain map, for instance along an equality of composites.

## Main results

* `TauCeti.cellularChainComplexMap_congr`: equal cellular maps induce equal cellular chain maps.
  It is the chain-level form of Tau Ceti's `TauCeti.cellularChainGroupMap_congr`.
* `TauCeti.cellularChainComplexMapIso`: two cellular maps that are inverse to each other induce
  inverse isomorphisms of cellular chain complexes, by Tau Ceti's
  `TauCeti.cellularChainComplexMap_comp` and `TauCeti.cellularChainComplexMap_id`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 (cellular maps and
  cellular chains).
-/

public section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

variable {X Y : Type w} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {D : Set X} {E : Set Y} (C : Set X) [RelCWComplex C D] (C' : Set Y) [RelCWComplex C' E]

/-- Equal cellular maps induce equal chain maps between the cellular chain complexes. -/
theorem cellularChainComplexMap_congr {f₁ f₂ : TopCat.of C ⟶ TopCat.of C'}
    (hf₁ : IsCellular C C' f₁) (hf₂ : IsCellular C C' f₂) (h : f₁ = f₂)
    {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) :
    cellularChainComplexMap C C' hf₁ R = cellularChainComplexMap C C' hf₂ R := by
  subst h
  rfl

variable {C C'} in
/-- Two cellular maps `f : C ⟶ C'` and `g : C' ⟶ C` that are inverse to each other induce an
isomorphism of cellular chain complexes, with the chain map of `f` as its morphism and that of
`g` as its inverse. -/
noncomputable def cellularChainComplexMapIso {f : TopCat.of C ⟶ TopCat.of C'}
    {g : TopCat.of C' ⟶ TopCat.of C} (hf : IsCellular C C' f) (hg : IsCellular C' C g)
    (hfg : f ≫ g = 𝟙 _) (hgf : g ≫ f = 𝟙 _)
    {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) :
    cellularChainComplex C R ≅ cellularChainComplex C' R where
  hom := cellularChainComplexMap C C' hf R
  inv := cellularChainComplexMap C' C hg R
  hom_inv_id := by
    rw [← cellularChainComplexMap_comp,
      cellularChainComplexMap_congr _ _ _ (isCellular_id C) hfg, cellularChainComplexMap_id]
  inv_hom_id := by
    rw [← cellularChainComplexMap_comp,
      cellularChainComplexMap_congr _ _ _ (isCellular_id C') hgf, cellularChainComplexMap_id]

section MapIso

variable {C C'} {f : TopCat.of C ⟶ TopCat.of C'} {g : TopCat.of C' ⟶ TopCat.of C}
  (hf : IsCellular C C' f) (hg : IsCellular C' C g) (hfg : f ≫ g = 𝟙 _) (hgf : g ≫ f = 𝟙 _)
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The morphism of `TauCeti.cellularChainComplexMapIso` is the cellular chain map of `f`. -/
@[simp]
theorem cellularChainComplexMapIso_hom :
    (cellularChainComplexMapIso hf hg hfg hgf R).hom = cellularChainComplexMap C C' hf R :=
  (rfl)

/-- The inverse of `TauCeti.cellularChainComplexMapIso` is the cellular chain map of `g`. -/
@[simp]
theorem cellularChainComplexMapIso_inv :
    (cellularChainComplexMapIso hf hg hfg hgf R).inv = cellularChainComplexMap C' C hg R :=
  (rfl)

end MapIso

end TauCeti

end
