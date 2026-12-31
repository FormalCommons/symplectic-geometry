/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram

/-!
# Integer multiples of maps of interval diagrams

For a map `α : A ⟶ B` of interval diagrams with values in a preadditive category and an integer
`m`, the chain map of flag complexes induced by `m • α` is `m` times the one induced by `α`
(`TauCeti.IntervalDiagram.flagComplexMap_zsmul`), since it acts summand by summand. For diagrams
of chain complexes the same holds for the chain map of flag totals
(`TauCeti.IntervalDiagram.totalMap_zsmul`), on the summand of each flag and degree.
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

/-- The chain map of flag complexes induced by an integer multiple `m • α` of a map of interval
diagrams is `m` times the chain map induced by `α`. -/
@[simp]
theorem flagComplexMap_zsmul {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    {A B : IntervalDiagram S C} (m : ℤ) (α : A ⟶ B) :
    flagComplexMap (m • α) = m • flagComplexMap α := by
  ext
  simp [NatTrans.app_zsmul]

/-- The chain map of flag totals induced by an integer multiple `m • α` of a map of interval
diagrams of chain complexes is `m` times the chain map induced by `α`. -/
@[simp]
theorem totalMap_zsmul {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteCoproducts D]
    [HasCoproducts.{w} D] {A B : IntervalDiagram S (ChainComplex D ℕ)} (m : ℤ) (α : A ⟶ B) :
    totalMap (m • α) = m • totalMap α := by
  ext n : 1
  refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
  simp

end TauCeti.IntervalDiagram
