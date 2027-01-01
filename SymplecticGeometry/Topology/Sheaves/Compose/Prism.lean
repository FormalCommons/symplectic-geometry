/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Compose.Basic
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp

/-!
# Moving a composed functor through a prism of pullbacks

Consider continuous maps `js' : Ys' ⟶ X'`, `jt' : Yt' ⟶ X'`, `ι' : Ys' ⟶ Yt'` with
`ι' ≫ jt' = js'`, the same without primes, and maps `φs : Ys' ⟶ Ys`, `φt : Yt' ⟶ Yt`,
`q : X' ⟶ X` that make the three square faces of this triangular prism commute. Let
`Gs Gt : A ⥤ B` be functors between concrete categories that preserve filtered colimits, and
`c : Gs ⟶ Gt` a natural transformation. For sheaves `G` on `X'` and `F` on `X` with values in `A`
and a morphism `θ : G ⟶ q^* F`, the morphism `θ` can be transported to a morphism from
`Gs ∘ js'^* G` to `ι'^* φt^* (Gt ∘ jt^* F)` in two ways: through `Ys` and the square
`φs ≫ ι = ι' ≫ φt`, or through `Yt'`. This file shows that they agree.

## Main declarations

In the namespace `TopCat.Sheaf`:

* `sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_of_prism`: the two transports agree;
* `sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_of_prism_comp`: the same, followed by
  morphisms out of `Gt ∘ jt^* F` on `Yt` and the pullbacks of morphisms out of their pullbacks,
  related by a commutative square.

The proof moves the composed functor past the square by
`TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app_of_comm`, and compares the
identifications of iterated pullbacks as `TopCat.Sheaf.pullbackCompIsoOfEq_prism_of_comm` does.
-/

public section

open CategoryTheory Limits

universe u v w

namespace TopCat.Sheaf

variable {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {FB : B → B → Type*} {CB : B → Type u} [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)]
  [ConcreteCategory.{u} B FB] [HasColimits B] [HasLimits B]
  [PreservesLimits (CategoryTheory.forget B)] [PreservesFilteredColimits (CategoryTheory.forget B)]
  [(CategoryTheory.forget B).ReflectsIsomorphisms]
  {Gs Gt : A ⥤ B} [∀ X : TopCat.{u}, (Opens.grothendieckTopology X).HasSheafCompose Gs]
  [∀ X : TopCat.{u}, (Opens.grothendieckTopology X).HasSheafCompose Gt]
  [PreservesFilteredColimits Gs] [PreservesFilteredColimits Gt]
  {Ys' Yt' X' Ys Yt X : TopCat.{u}} {ι' : Ys' ⟶ Yt'}
  {jt' : Yt' ⟶ X'} {js' : Ys' ⟶ X'} {ι : Ys ⟶ Yt} {jt : Yt ⟶ X} {js : Ys ⟶ X} {φs : Ys' ⟶ Ys}
  {φt : Yt' ⟶ Yt} {q : X' ⟶ X}

/-- **Moving a composed functor through a prism of pullbacks.** For continuous maps with
`ι' ≫ jt' = js'`, `ι ≫ jt = js`, `js' ≫ q = φs ≫ js`, `jt' ≫ q = φt ≫ jt` and
`φs ≫ ι = ι' ≫ φt`, a morphism `θ : G ⟶ q^* F` and a natural transformation `c : Gs ⟶ Gt`, two
morphisms `Gs ∘ js'^* G ⟶ ι'^* φt^* (Gt ∘ jt^* F)` agree. One applies `θ` and the face of `js'`,
moves `Gs` out of the pullback along `φs`, applies `c`, rewrites `js` as `ι ≫ jt`, moves `Gt` out
of the pullback along `ι`, and crosses the face of `φs` and `ι'`. The other applies `c`, rewrites
`js'` as `ι' ≫ jt'`, moves `Gt` out of the pullback along `ι'`, and then pulls back along `ι'` the
morphism that applies `θ` and the face of `jt'` and moves `Gt` out of the pullback along `φt`. -/
theorem sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_of_prism
    (hs' : ι' ≫ jt' = js') (h : ι ≫ jt = js)
    (hS : js' ≫ q = φs ≫ js) (hT : jt' ≫ q = φt ≫ jt) (hι : φs ≫ ι = ι' ≫ φt)
    (c : Gs ⟶ Gt) (G : X'.Sheaf A) (F : X.Sheaf A) (θ : G ⟶ (pullback A q).obj F) :
    (sheafCompose _ Gs).map ((pullback A js').map θ) ≫
      (sheafCompose _ Gs).map ((pullbackCompIsoOfComm A hS).hom.app F) ≫
      (pullbackSheafComposeIso Gs φs).inv.app ((pullback A js).obj F) ≫
      (pullback B φs).map ((sheafCompose_map _ c).app ((pullback A js).obj F)) ≫
      (pullback B φs).map ((sheafCompose _ Gt).map ((pullbackCompIsoOfEq A h).inv.app F)) ≫
      (pullback B φs).map ((pullbackSheafComposeIso Gt ι).inv.app ((pullback A jt).obj F)) ≫
      (pullbackCompIsoOfComm B hι).hom.app ((sheafCompose _ Gt).obj ((pullback A jt).obj F)) =
    (sheafCompose_map _ c).app ((pullback A js').obj G) ≫
      (sheafCompose _ Gt).map ((pullbackCompIsoOfEq A hs').inv.app G) ≫
      (pullbackSheafComposeIso Gt ι').inv.app ((pullback A jt').obj G) ≫
      (pullback B ι').map ((sheafCompose _ Gt).map ((pullback A jt').map θ)) ≫
      (pullback B ι').map ((sheafCompose _ Gt).map ((pullbackCompIsoOfComm A hT).hom.app F)) ≫
      (pullback B ι').map ((pullbackSheafComposeIso Gt φt).inv.app ((pullback A jt).obj F)) := by
  -- move `c` to the front on the left, and cancel it
  rw [pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app_assoc]
  -- unfold `(js^* ⋙ φs^*).obj F`, the target of the face `hS`, to `φs^* (js^* F)`, where `c`
  -- is applied
  simp only [Functor.comp_obj]
  rw [(sheafCompose_map _ c).naturality_assoc, (sheafCompose_map _ c).naturality_assoc]
  congr 1
  -- move `θ` to the front on the right, and cancel it
  conv_rhs => rw [pullbackSheafComposeIso_inv_naturality_assoc, ← Functor.map_comp_assoc,
    ← pullbackCompIsoOfEq_inv_naturality, Functor.map_comp_assoc]
  congr 1
  -- move `Gt` past the square `hι` on the left and past `ι'` on the right
  rw [pullbackSheafComposeIso_inv_naturality_assoc]
  rw [pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app_of_comm_assoc Gt hι]
  rw [pullbackCompIsoOfComm_hom_app (w := hι)]
  simp only [Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id]
  conv_rhs => rw [pullbackSheafComposeIso_inv_naturality_assoc]
  simp only [← Functor.map_comp_assoc]
  congr 2
  -- what is left is a coherence of the identifications of iterated pullbacks
  rw [← cancel_mono ((pullbackCompCompIsoOfEq A (f := ι') (g := φt) (h := jt) rfl).hom.app F)]
  simp only [pullbackCompIsoOfComm_hom_app, Functor.comp_obj, Category.assoc,
    pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    pullbackCompIsoOfEq_hom_app_comp_hom_app,
    pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app, Functor.map_comp,
    pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app]
  rw [pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq _ _ hS, Iso.hom_inv_id_app_assoc]

/-- `sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_of_prism`, continued by a morphism
`N : Gt ∘ jt^* F ⟶ Ot` and by morphisms `Bσ : ι^* Ot ⟶ Os`, `Rs : φs^* Os ⟶ Os'`,
`Rt : φt^* Ot ⟶ Ot'` and `B' : ι'^* Ot' ⟶ Os'` such that `φs^* Bσ ≫ Rs` is the identification
`φs^* ι^* ≅ ι'^* φt^*` followed by `ι'^* Rt ≫ B'`. The first transport, with `ι^* N ≫ Bσ` pulled
back along `φs` and then `Rs` in place of the last identification, agrees with the second one
followed by `ι'^*` of `φt^* N ≫ Rt` and by `B'`. -/
theorem sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_of_prism_comp
    (hs' : ι' ≫ jt' = js') (h : ι ≫ jt = js)
    (hS : js' ≫ q = φs ≫ js) (hT : jt' ≫ q = φt ≫ jt) (hι : φs ≫ ι = ι' ≫ φt)
    (c : Gs ⟶ Gt) (G : X'.Sheaf A) (F : X.Sheaf A) (θ : G ⟶ (pullback A q).obj F)
    {Ot : Yt.Sheaf B} {Os : Ys.Sheaf B} {Ot' : Yt'.Sheaf B} {Os' : Ys'.Sheaf B}
    (N : (sheafCompose _ Gt).obj ((pullback A jt).obj F) ⟶ Ot)
    (Bσ : (pullback B ι).obj Ot ⟶ Os) (Rt : (pullback B φt).obj Ot ⟶ Ot')
    (Rs : (pullback B φs).obj Os ⟶ Os') (B' : (pullback B ι').obj Ot' ⟶ Os')
    (hB : (pullback B φs).map Bσ ≫ Rs =
      (pullbackCompIsoOfComm B hι).hom.app Ot ≫ (pullback B ι').map Rt ≫ B') :
    (sheafCompose _ Gs).map ((pullback A js').map θ ≫ (pullbackCompIsoOfComm A hS).hom.app F) ≫
      (pullbackSheafComposeIso Gs φs).inv.app ((pullback A js).obj F) ≫
      ((pullback B φs).map
        ((sheafCompose_map _ c).app ((pullback A js).obj F) ≫
          (sheafCompose _ Gt).map ((pullbackCompIsoOfEq A h).inv.app F) ≫
          (pullbackSheafComposeIso Gt ι).inv.app ((pullback A jt).obj F) ≫
          (pullback B ι).map N ≫ Bσ) ≫ Rs) =
    (sheafCompose_map _ c).app ((pullback A js').obj G) ≫
      (sheafCompose _ Gt).map ((pullbackCompIsoOfEq A hs').inv.app G) ≫
      (pullbackSheafComposeIso Gt ι').inv.app ((pullback A jt').obj G) ≫
      (pullback B ι').map
        ((sheafCompose _ Gt).map ((pullback A jt').map θ ≫
            (pullbackCompIsoOfComm A hT).hom.app F) ≫
          (pullbackSheafComposeIso Gt φt).inv.app ((pullback A jt).obj F) ≫
          (pullback B φt).map N ≫ Rt) ≫ B' := by
  simp only [Functor.map_comp, Category.assoc]
  rw [hB, pullbackCompIsoOfComm_hom_naturality_assoc,
    reassoc_of% (sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_of_prism
      hs' h hS hT hι c G F θ)]

end TopCat.Sheaf

end
