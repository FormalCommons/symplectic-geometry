/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram

/-!
# Additivity of the flag complex and of the flag total

For interval diagrams with values in a preadditive category, the chain map of flag complexes
induced by a sum of maps is the sum of the induced chain maps
(`TauCeti.IntervalDiagram.flagComplexMap_add`), since it acts summand by summand; so the flag
complex functor `TauCeti.IntervalDiagram.flagComplexFunctor` is additive. For diagrams of chain
complexes the same holds for the flag total (`TauCeti.IntervalDiagram.totalMap_add`), checked on
the summand of each flag and degree, and `TauCeti.IntervalDiagram.totalFunctor` is additive.
Tau Ceti shows only that these functors preserve zero morphisms; this file is modelled on its
`TauCeti.Algebra.Homology.TotalComplex.Additive`, which proves the same for totalization
(`HomologicalComplex₂.total.map_add`).

As a consequence, integer multiples pass to flag complexes and flag totals
(`TauCeti.IntervalDiagram.flagComplexMap_zsmul`, `TauCeti.IntervalDiagram.totalMap_zsmul`).
This is how a sign, such as `(-1)^n` on every value of a diagram, passes to the flag total.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), Appendix A.7.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti.IntervalDiagram

variable {S : Type w} [PartialOrder S]

section FlagComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {A B : IntervalDiagram S C}

/-- The chain map of flag complexes induced by a sum of maps of interval diagrams is the sum of
the induced chain maps. -/
@[simp]
theorem flagComplexMap_add (α β : A ⟶ B) :
    flagComplexMap (α + β) = flagComplexMap α + flagComplexMap β := by
  ext
  simp [NatTrans.app_add]

instance : (flagComplexFunctor S C).Additive where
  map_add := flagComplexMap_add _ _

/-- The chain map of flag complexes induced by an integer multiple `m • α` of a map of interval
diagrams is `m` times the chain map induced by `α`. -/
@[simp]
theorem flagComplexMap_zsmul (m : ℤ) (α : A ⟶ B) :
    flagComplexMap (m • α) = m • flagComplexMap α :=
  (flagComplexFunctor S C).map_zsmul

end FlagComplex

section Total

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteCoproducts D]
  [HasCoproducts.{w} D] {A B : IntervalDiagram S (ChainComplex D ℕ)}

/-- The chain map of flag totals induced by a sum of maps of interval diagrams of chain complexes
is the sum of the induced chain maps. -/
@[simp]
theorem totalMap_add (α β : A ⟶ B) : totalMap (α + β) = totalMap α + totalMap β := by
  -- `totalMap` is not exposed, so the sum is checked on the summand of each flag and degree.
  ext n : 1
  refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
  simp [Preadditive.comp_add]

instance : (totalFunctor S D).Additive where
  map_add := totalMap_add _ _

/-- The chain map of flag totals induced by an integer multiple `m • α` of a map of interval
diagrams of chain complexes is `m` times the chain map induced by `α`. -/
@[simp]
theorem totalMap_zsmul (m : ℤ) (α : A ⟶ B) : totalMap (m • α) = m • totalMap α :=
  (totalFunctor S D).map_zsmul

end Total

end TauCeti.IntervalDiagram
