/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Algebra.Homology.ShortComplex.HomologyCofork
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits

/-!
# Homology in the top degree commutes with colimits

Homology does not commute with colimits in general, but the opcycles do: the opcycles of a short
complex are the cokernel of its first map, and cokernels commute with colimits. So does the
homology in a degree `i` of complexes whose differential out of `i` vanishes, since there it is
the opcycles. This holds for cochain complexes strictly bounded above by `n`, in degree `n`.

## Main results

* `CategoryTheory.ShortComplex.preservesColimit_opcyclesFunctor`: the opcycles of short complexes
  in an abelian category preserve every colimit whose components exist.
* `HomologicalComplex.preservesColimit_opcyclesFunctor`: the same for the opcycles in a degree
  of homological complexes, for a diagram whose colimit is computed degreewise.
* `HomologicalComplex.preservesColimit_homologyFunctor_of_d_eq_zero`: homology in degree `i`
  preserves the colimit of a diagram of complexes whose differentials out of `i` vanish.
* `CochainComplex.preservesColimit_homologyFunctor_of_isStrictlyLE`: homology in degree `n`
  preserves the colimit of a diagram of cochain complexes strictly bounded above by `n`.

## Implementation notes

The proof of `CategoryTheory.ShortComplex.preservesColimit_opcyclesFunctor` is that of Mathlib's
instance `PreservesColimitsOfShape J (ShortComplex.opcyclesFunctor C)` in
`Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible`, which asks for
exact colimits of shape `J`; for one diagram, preservation of colimits is closed under cokernels
without it.
-/

public section

open CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C] {J : Type*} [Category* J]

namespace CategoryTheory.ShortComplex

/-- The opcycles of short complexes in an abelian category preserve the colimit of a diagram
whose three components have colimits: the opcycles functor is the cokernel of `π₁ ⟶ π₂`, and
both `π₁` and `π₂` preserve this colimit. -/
instance preservesColimit_opcyclesFunctor (G : J ⥤ ShortComplex C) [HasColimit (G ⋙ π₁)]
    [HasColimit (G ⋙ π₂)] [HasColimit (G ⋙ π₃)] : PreservesColimit G (opcyclesFunctor C) :=
  (ObjectProperty.preservesColimit G).prop_of_isColimit (isColimitOpcyclesFunctorCofork C) (by
    rintro (_ | _)
    all_goals
      dsimp
      infer_instance)

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι} (F : J ⥤ HomologicalComplex C c)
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

/-- The opcycles in degree `i` preserve the colimit of a diagram of homological complexes whose
colimit is computed degreewise. -/
instance preservesColimit_opcyclesFunctor (i : ι) :
    PreservesColimit F (opcyclesFunctor C c i) :=
  -- The components of `F ⋙ shortComplexFunctor C c i` are those of `F` in degrees `c.prev i`,
  -- `i` and `c.next i`, and `opcyclesFunctor C c i` is by definition the opcycles of the short
  -- complex in degree `i`, as in Mathlib's instances for these functors.
  have : HasColimit ((F ⋙ shortComplexFunctor C c i) ⋙ ShortComplex.π₁) :=
    inferInstanceAs (HasColimit (F ⋙ eval C c (c.prev i)))
  have : HasColimit ((F ⋙ shortComplexFunctor C c i) ⋙ ShortComplex.π₂) :=
    inferInstanceAs (HasColimit (F ⋙ eval C c i))
  have : HasColimit ((F ⋙ shortComplexFunctor C c i) ⋙ ShortComplex.π₃) :=
    inferInstanceAs (HasColimit (F ⋙ eval C c (c.next i)))
  inferInstanceAs (PreservesColimit F (shortComplexFunctor C c i ⋙ ShortComplex.opcyclesFunctor C))

/-- The differential `i ⟶ j` of the colimit of a diagram of homological complexes, computed
degreewise, vanishes when it vanishes on every complex of the diagram. -/
theorem colimit_d_eq_zero {i j : ι} (hF : ∀ k, (F.obj k).d i j = 0) : (colimit F).d i j = 0 :=
  (isColimitOfPreserves (eval C c i) (colimit.isColimit F)).hom_ext fun k ↦ by
    dsimp
    rw [comp_zero, Hom.comm, hF, zero_comp]

/-- Homology in degree `i` preserves the colimit of a diagram of homological complexes, computed
degreewise, whose differentials out of `i` vanish: there it agrees with the opcycles, which
preserve colimits. -/
theorem preservesColimit_homologyFunctor_of_d_eq_zero {i j : ι} (hj : c.next i = j)
    (hF : ∀ k, (F.obj k).d i j = 0) : PreservesColimit F (homologyFunctor C c i) := by
  have (k : J) : IsIso ((Functor.whiskerLeft F (natTransHomologyι C c i)).app k) :=
    by simpa using (F.obj k).isIso_homologyι i j hj (hF k)
  have : IsIso ((colimit F).homologyι i) :=
    (colimit F).isIso_homologyι i j hj (colimit_d_eq_zero F hF)
  have : IsIso (Functor.whiskerLeft F (natTransHomologyι C c i)) :=
    NatIso.isIso_of_isIso_app _
  let α : F ⋙ homologyFunctor C c i ≅ F ⋙ opcyclesFunctor C c i :=
    asIso (Functor.whiskerLeft F (natTransHomologyι C c i))
  refine preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
    (IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv α _).symm
      (isColimitOfPreserves (opcyclesFunctor C c i) (colimit.isColimit F)))
      (Cocone.ext (asIso ((colimit F).homologyι i)).symm fun k ↦ ?_))
  simp [α, ← homologyι_naturality_assoc]

end HomologicalComplex

namespace CochainComplex

/-- Homology in degree `n` preserves the colimit of a diagram of cochain complexes strictly
bounded above by `n`, computed degreewise. -/
theorem preservesColimit_homologyFunctor_of_isStrictlyLE (F : J ⥤ CochainComplex C ℤ)
    [∀ i, HasColimit (F ⋙ HomologicalComplex.eval C _ i)] (n : ℤ)
    [∀ k, (F.obj k).IsStrictlyLE n] :
    PreservesColimit F (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) :=
  HomologicalComplex.preservesColimit_homologyFunctor_of_d_eq_zero F (j := n + 1) (by simp)
    fun k ↦ ((F.obj k).isZero_of_isStrictlyLE n (n + 1)).eq_of_tgt _ _

end CochainComplex
