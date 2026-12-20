/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import SymplecticGeometry.Topology.Sheaves.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# The base change morphism of a pushforward

Consider a commutative square of continuous maps
```
  X' --i'--> X
  |          |
  f'         f
  v          v
  Y' --i---> Y
```
that is, `f' ≫ i = i' ≫ f`. For a sheaf `G` on `Y'`, the base change morphism is the morphism
`f^* i_* G ⟶ i'_* f'^* G` of sheaves on `X`, for Mathlib's sheaf pullback `TopCat.Sheaf.pullback`
and sheaf pushforward `TopCat.Sheaf.pushforward`. It is the mate, for the adjunctions
`f'^* ⊣ f'_*` and `f^* ⊣ f_*` (`TopCat.Sheaf.pullbackPushforwardAdjunction`), of the natural
isomorphism `i_* f'_* ≅ f_* i'_*` between the pushforwards along the two sides of the square
(`TopCat.Sheaf.pushforwardCompPushforwardIso`). Concretely, its adjoint transpose
`i_* G ⟶ f_* i'_* f'^* G` is the pushforward along `i` of the unit `G ⟶ f'_* f'^* G`, followed
by that isomorphism. Being a mate, it is a natural transformation between the composite functors
`i_* ⋙ f^*` and `f'^* ⋙ i'_*`, so it is natural in `G`.

The main case is that of an open `V` of `Y`, its preimage `U = f⁻¹ V`, the restriction
`f⁻¹ V → V` of `f`, and the inclusions of `U` and `V`; then the morphism is
`f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G`.

## Main declarations

* `TopCat.Sheaf.pullbackPushforwardBaseChange`: the base change morphism
  `f^* i_* ⟶ i'_* f'^*` of a commutative square, as a natural transformation.
* `TopCat.Sheaf.homEquiv_pullbackPushforwardBaseChange_app`: its adjoint transpose is the
  pushforward of the unit of `f'` followed by `TopCat.Sheaf.pushforwardCompPushforwardIso`;
  `TopCat.Sheaf.pullbackPushforwardUnit_comp_pullbackPushforwardBaseChange_app` says the same on
  underlying presheaves, with `TopCat.Sheaf.pullbackPushforwardUnit`.
* `TopologicalSpace.Opens.ofHom_restrictPreimage_comp_inclusion'`: the square formed by the
  restriction of `f` over an open `V` and the inclusions of `V` and `f⁻¹ V` commutes.
* `TopologicalSpace.Opens.pullbackPushforwardBaseChange`: the base change morphism of that square.
-/

public section

open CategoryTheory TopologicalSpace Opposite Limits

universe u v

namespace TopCat.Sheaf

variable (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {X X' Y Y' : TopCat.{v}}
  {f' : X' ⟶ Y'} {i : Y' ⟶ Y} {i' : X' ⟶ X} {f : X ⟶ Y}

/-- The base change morphism `f^* i_* G ⟶ i'_* f'^* G` of a commutative square
`f' ≫ i = i' ≫ f` of continuous maps, natural in the sheaf `G` on `Y'`: the mate, for the
adjunctions `f'^* ⊣ f'_*` and `f^* ⊣ f_*`, of the identification `i_* f'_* ≅ f_* i'_*` of the
pushforwards along the two sides of the square. Its adjoint transpose is described by
`TopCat.Sheaf.homEquiv_pullbackPushforwardBaseChange_app`. -/
noncomputable def pullbackPushforwardBaseChange (h : f' ≫ i = i' ≫ f) :
    pushforward A i ⋙ pullback A f ⟶ pullback A f' ⋙ pushforward A i' :=
  (mateEquiv (pullbackPushforwardAdjunction A f') (pullbackPushforwardAdjunction A f)).symm
    (pushforwardCompPushforwardIso A h).hom

/-- The adjoint transpose `i_* G ⟶ f_* i'_* f'^* G`, under `f^* ⊣ f_*`, of the base change
morphism at `G` is the pushforward along `i` of the unit `G ⟶ f'_* f'^* G` of `f'^* ⊣ f'_*`,
followed by the identification `i_* f'_* ≅ f_* i'_*`. Since the transpose is a bijection, this
determines the base change morphism. -/
theorem homEquiv_pullbackPushforwardBaseChange_app (h : f' ≫ i = i' ≫ f) (G : Y'.Sheaf A) :
    (pullbackPushforwardAdjunction A f).homEquiv ((pushforward A i).obj G)
        ((pushforward A i').obj ((pullback A f').obj G))
        ((pullbackPushforwardBaseChange A h).app G) =
      (pushforward A i).map ((pullbackPushforwardAdjunction A f').unit.app G) ≫
        (pushforwardCompPushforwardIso A h).hom.app ((pullback A f').obj G) := by
  rw [Adjunction.homEquiv_unit]
  exact (unit_mateEquiv_symm (pullbackPushforwardAdjunction A f')
    (pullbackPushforwardAdjunction A f) (pushforwardCompPushforwardIso A h).hom G).symm

/-- On underlying presheaves: the unit `i_* G ⟶ f_* f^* i_* G` followed by the pushforward along
`f` of the base change morphism at `G` is the pushforward along `i` of the unit
`G ⟶ f'_* f'^* G`, followed by the identification `i_* f'_* ≅ f_* i'_*`. -/
@[reassoc]
theorem pullbackPushforwardUnit_comp_pullbackPushforwardBaseChange_app (h : f' ≫ i = i' ≫ f)
    (G : Y'.Sheaf A) :
    pullbackPushforwardUnit f ((pushforward A i).obj G) ≫
        (Presheaf.pushforward A f).map ((pullbackPushforwardBaseChange A h).app G).hom =
      (Presheaf.pushforward A i).map (pullbackPushforwardUnit f' G) ≫
        ((pushforwardCompPushforwardIso A h).hom.app ((pullback A f').obj G)).hom := by
  have := congrArg (fun φ ↦ φ.hom) (homEquiv_pullbackPushforwardBaseChange_app A h G)
  rw [Adjunction.homEquiv_unit] at this
  rw [pullbackPushforwardUnit_def, pullbackPushforwardUnit_def]
  exact this

end TopCat.Sheaf

namespace TopologicalSpace.Opens

variable {X Y : TopCat.{v}}

/-- For a continuous map `f : X ⟶ Y` and an open `V` of `Y`, the restriction `f⁻¹ V → V` of `f`
followed by the inclusion of `V` is the inclusion of `f⁻¹ V` followed by `f`. -/
theorem ofHom_restrictPreimage_comp_inclusion' (f : X ⟶ Y) (V : Opens Y) :
    (TopCat.ofHom (f.hom.restrictPreimage V) : TopCat.of ((Opens.map f).obj V) ⟶ TopCat.of V) ≫
      V.inclusion' = ((Opens.map f).obj V).inclusion' ≫ f :=
  rfl

variable (A : Type u) [Category.{v} A] {FA : A → A → Type*} {CA : A → Type v}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{v} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- For a continuous map `f : X ⟶ Y` and an open `V` of `Y`, with `U = f⁻¹ V`, the base change
morphism `f^* (j_V)_* G ⟶ (j_U)_* (f|_U)^* G`, natural in the sheaf `G` on `V`, where `j_V` and
`j_U` are the inclusions of `V` and `U` and `f|_U : U → V` is the restriction of `f`. It is
`TopCat.Sheaf.pullbackPushforwardBaseChange` for the square
`TopologicalSpace.Opens.ofHom_restrictPreimage_comp_inclusion'`. -/
noncomputable def pullbackPushforwardBaseChange (f : X ⟶ Y) (V : Opens Y) :
    TopCat.Sheaf.pushforward A V.inclusion' ⋙ TopCat.Sheaf.pullback A f ⟶
      TopCat.Sheaf.pullback A (TopCat.ofHom (f.hom.restrictPreimage V) :
          TopCat.of ((Opens.map f).obj V) ⟶ TopCat.of V) ⋙
        TopCat.Sheaf.pushforward A ((Opens.map f).obj V).inclusion' :=
  TopCat.Sheaf.pullbackPushforwardBaseChange A (ofHom_restrictPreimage_comp_inclusion' f V)

theorem pullbackPushforwardBaseChange_def (f : X ⟶ Y) (V : Opens Y) :
    pullbackPushforwardBaseChange A f V =
      TopCat.Sheaf.pullbackPushforwardBaseChange A (ofHom_restrictPreimage_comp_inclusion' f V) :=
  (rfl)

end TopologicalSpace.Opens

end
