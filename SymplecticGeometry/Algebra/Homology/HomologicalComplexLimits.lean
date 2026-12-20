/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Limits and colimits of homological complexes

Homological complexes in a category with products of a given size have products of that size,
computed degreewise (`HomologicalComplex.hasProducts_of_hasProducts`). Mathlib gives the limits
of each shape separately; this instance packages them as `Limits.HasProducts`, which Tau Ceti's
Čech complexes ask for. Tau Ceti's `TauCeti.CategoryTheory.hasProducts_cochainComplex` is the
case of `ℤ`-indexed cochain complexes.

For a single diagram of homological complexes whose colimit is computed degreewise, forming the
short complex in a degree preserves that colimit
(`HomologicalComplex.preservesColimit_shortComplexFunctor`), and a differential of the colimit
vanishes when it vanishes on every complex of the diagram (`HomologicalComplex.colimit_d_eq_zero`).
Mathlib's instance for `HomologicalComplex.shortComplexFunctor'` asks for all colimits of the
shape.

In an abelian category, cokernels of complexes are computed degreewise, so the cokernel of a
morphism of complexes is projective in each degree where the cokernel of its component is
(`HomologicalComplex.projective_cokernel_X`).
-/

public section

open CategoryTheory Limits

universe w

namespace HomologicalComplex

/-- Homological complexes in a category with products have products, computed degreewise. -/
instance hasProducts_of_hasProducts {C : Type*} [Category* C] [HasZeroMorphisms C]
    {ι : Type*} {c : ComplexShape ι} [HasProducts.{w} C] :
    HasProducts.{w} (HomologicalComplex C c) where

section Colimit

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {J : Type*} [Category* J]
  {ι : Type*} {c : ComplexShape ι} (F : J ⥤ HomologicalComplex C c)
  [∀ i, HasColimit (F ⋙ eval C c i)]

/-- Forming the short complex in degree `i` preserves the colimit of a diagram of homological
complexes whose colimit is computed degreewise. -/
instance preservesColimit_shortComplexFunctor (i : ι) :
    PreservesColimit F (shortComplexFunctor C c i) :=
  preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
    (ShortComplex.isColimitOfIsColimitπ _
      (isColimitOfPreserves (eval C c (c.prev i)) (colimit.isColimit F))
      (isColimitOfPreserves (eval C c i) (colimit.isColimit F))
      (isColimitOfPreserves (eval C c (c.next i)) (colimit.isColimit F)))

/-- The differential `i ⟶ j` of the colimit of a diagram of homological complexes, computed
degreewise, vanishes when it vanishes on every complex of the diagram. -/
theorem colimit_d_eq_zero {i j : ι} (hF : ∀ k, (F.obj k).d i j = 0) : (colimit F).d i j = 0 :=
  (isColimitOfPreserves (eval C c i) (colimit.isColimit F)).hom_ext fun k ↦ by
    dsimp
    rw [comp_zero, Hom.comm, hF, zero_comp]

end Colimit

/-- In an abelian category, the cokernel of a morphism of complexes `f` is projective in degree
`p` if the cokernel of `f.f p` is, since evaluation in degree `p` preserves cokernels. -/
instance projective_cokernel_X {C : Type*} [Category* C] [Abelian C] {ι : Type*}
    {c : ComplexShape ι} {K L : HomologicalComplex C c} (f : K ⟶ L) (p : ι)
    [Projective (cokernel (f.f p))] : Projective ((cokernel f).X p) :=
  Projective.of_iso (PreservesCokernel.iso (eval C c p) f).symm
    (inferInstanceAs (Projective (cokernel (f.f p))))

end HomologicalComplex

end
