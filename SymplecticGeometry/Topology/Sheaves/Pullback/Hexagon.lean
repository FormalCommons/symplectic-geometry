/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp

/-!
# Two chains of identifications of iterated sheaf pullbacks

For a diagram of continuous maps whose two outer paths `S → Y` agree, this file compares two
chains of the identifications `TopCat.Sheaf.pullbackCompIsoOfComm` and
`TopCat.Sheaf.pullbackCompIsoOfEq` between the iterated sheaf pullbacks along them: both reduce to
the identification `TopCat.Sheaf.pullbackCompCompIsoOfEq` of a triple pullback with the pullback
along the composite.

## Main results

* `TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_hexagon`: the two chains agree.
-/

public section

universe v u

open CategoryTheory TopologicalSpace Opposite Limits

namespace TopCat.Sheaf

variable {A : Type u} [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- **Two chains of identifications of iterated pullbacks agree.** Let `f : S ⟶ D`,
`g₁ : D ⟶ C`, `h₁ : C ⟶ Y`, `g₂ : D ⟶ B`, `h₂ : B ⟶ Y`, `f' : S ⟶ P`, `g₃ : P ⟶ B`, `k₃ : P ⟶ Y`,
`β : S ⟶ N`, `j : N ⟶ C` and `d : N ⟶ P` be continuous maps with `g₁ ≫ h₁ = g₂ ≫ h₂`,
`f ≫ g₂ = f' ≫ g₃`, `g₃ ≫ h₂ = k₃`, `f ≫ g₁ = β ≫ j`, `j ≫ h₁ = d ≫ k₃` and `β ≫ d = f'`. For a
sheaf `F` on `Y`, two isomorphisms `f^* g₁^* h₁^* F ≅ f'^* k₃^* F` agree: the one through
`f^* g₂^* h₂^* F` and `f'^* g₃^* h₂^* F`, and the one through `β^* j^* h₁^* F` and
`β^* d^* k₃^* F`. -/
theorem pullbackCompIsoOfComm_hom_app_hexagon {S D C B Y P N : TopCat.{v}} (f : S ⟶ D)
    (g₁ : D ⟶ C) (h₁ : C ⟶ Y) (g₂ : D ⟶ B) (h₂ : B ⟶ Y) (f' : S ⟶ P) (g₃ : P ⟶ B) (k₃ : P ⟶ Y)
    (β : S ⟶ N) (j : N ⟶ C) (d : N ⟶ P) (w₁ : g₁ ≫ h₁ = g₂ ≫ h₂) (wm : f ≫ g₂ = f' ≫ g₃)
    (w₃ : g₃ ≫ h₂ = k₃) (w₀ : f ≫ g₁ = β ≫ j) (w₄ : j ≫ h₁ = d ≫ k₃) (w₅ : β ≫ d = f')
    (F : Y.Sheaf A) :
    (pullback A f).map ((pullbackCompIsoOfComm A w₁).hom.app F) ≫
      (pullbackCompIsoOfComm A wm).hom.app ((pullback A h₂).obj F) ≫
      (pullback A f').map ((pullbackCompIsoOfEq A w₃).hom.app F) =
    (pullbackCompIsoOfComm A w₀).hom.app ((pullback A h₁).obj F) ≫
      (pullback A β).map ((pullbackCompIsoOfComm A w₄).hom.app F) ≫
      (pullbackCompIsoOfEq A w₅).hom.app ((pullback A k₃).obj F) := by
  subst w₃ w₅
  -- compose both sides with the identification `(β ≫ d)^* (g₃ ≫ h₂)^* ≅ (β ≫ d ≫ g₃ ≫ h₂)^*`;
  -- then both are the identification of a triple pullback with the pullback along the composite
  rw [← cancel_mono ((pullbackCompIsoOfEq A (f := β ≫ d) (g := g₃ ≫ h₂) rfl).hom.app F)]
  simp [pullbackCompIsoOfComm_hom_app]

end TopCat.Sheaf

end
