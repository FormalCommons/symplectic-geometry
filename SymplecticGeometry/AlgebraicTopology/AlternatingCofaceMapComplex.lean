/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Whiskering
import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex

/-!
# The alternating coface map complex and additive functors

For an additive functor `F : C ⥤ D` between preadditive categories, forming the alternating
coface map complex of a cosimplicial object commutes with applying `F`:
`AlgebraicTopology.alternatingCofaceMapComplexCompMapHomologicalComplexIso` is a natural
isomorphism between `alternatingCofaceMapComplex C ⋙ F.mapHomologicalComplex _` and
`(Functor.whiskeringRight SimplexCategory C D).obj F ⋙ alternatingCofaceMapComplex D`, whose
components in each degree are identities
(`AlgebraicTopology.alternatingCofaceMapComplexCompMapHomologicalComplexIso_hom_app_f`,
`AlgebraicTopology.alternatingCofaceMapComplexCompMapHomologicalComplexIso_inv_app_f`).

This is the cosimplicial counterpart of Mathlib's
`AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso`, and its proof is the
same. Mathlib has `CosimplicialObject.whiskering` only for augmented cosimplicial objects, so the
statement uses `Functor.whiskeringRight`.
-/

public section

open CategoryTheory

namespace AlgebraicTopology

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]

/-- Forming the alternating coface map complex commutes with an additive functor `F`: the
complex of `X ⋙ F` is the image under `F` of the complex of `X`, with identity components. -/
def alternatingCofaceMapComplexCompMapHomologicalComplexIso (F : C ⥤ D) [F.Additive] :
    alternatingCofaceMapComplex C ⋙ F.mapHomologicalComplex _ ≅
      (Functor.whiskeringRight SimplexCategory C D).obj F ⋙ alternatingCofaceMapComplex D :=
  NatIso.ofComponents
    (fun X ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _)
      fun i j (hij : i + 1 = j) ↦ by
        subst hij
        refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
        have h : F.map (∑ j : Fin (i + 2), (-1 : ℤ) ^ (j : ℕ) • X.δ j) =
            ∑ j : Fin (i + 2), (-1 : ℤ) ^ (j : ℕ) • CosimplicialObject.δ (X ⋙ F) j := by
          rw [F.map_sum]
          simp only [Functor.map_zsmul]
          -- The cofaces of `X ⋙ F` are the images under `F` of those of `X` by definition.
          rfl
        exact (AlternatingCofaceMapComplex.obj_d_eq (X ⋙ F) i).trans
          (h.symm.trans (congrArg F.map (AlternatingCofaceMapComplex.obj_d_eq X i)).symm))
    fun f ↦ by
      ext n
      -- In each degree both sides are `F.map (f.app ⦋n⦌)`, composed with identities.
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The components of `alternatingCofaceMapComplexCompMapHomologicalComplexIso` are
identities. -/
@[simp]
lemma alternatingCofaceMapComplexCompMapHomologicalComplexIso_hom_app_f (F : C ⥤ D)
    [F.Additive] (X : CosimplicialObject C) (n : ℕ) :
    ((alternatingCofaceMapComplexCompMapHomologicalComplexIso F).hom.app X).f n = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `alternatingCofaceMapComplexCompMapHomologicalComplexIso`
are identities. -/
@[simp]
lemma alternatingCofaceMapComplexCompMapHomologicalComplexIso_inv_app_f (F : C ⥤ D)
    [F.Additive] (X : CosimplicialObject C) (n : ℕ) :
    ((alternatingCofaceMapComplexCompMapHomologicalComplexIso F).inv.app X).f n = 𝟙 _ :=
  (rfl)

end AlgebraicTopology

end
