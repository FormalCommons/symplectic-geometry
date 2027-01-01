/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import SymplecticGeometry.Topology.Sheaves.Compose.Basic
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp

/-!
# Moving a twist through a cube of pullbacks

Consider continuous maps `js' : Ys' ⟶ X'`, `jt' : Yt' ⟶ X'`, `ι' : Ys' ⟶ Yt'` with
`ι' ≫ jt' = js'`, the same without primes, and maps `φs : Ys' ⟶ Ys`, `φt : Yt' ⟶ Yt`,
`q : X' ⟶ X` that make the three other faces of the cube commute. For sheaves of `k`-modules `G`
on `X'` and `F` on `X`, a morphism `θ : G ⟶ q^* F` and a twist `Hom(M, -) = ihom M` that
preserves filtered colimits, the morphism `θ` can be transported inside the twist to a morphism
from `Hom(M, js'^* G)` to `ι'^* φt^* Hom(M, jt^* F)` in two ways: through `Ys` and the square
`φs ≫ ι = ι' ≫ φt`, or through `Yt'`. This file shows that they agree, also after a
precomposition `pre c` that changes the twist.

## Main declarations

In the namespace `TopCat.Sheaf`:

* `sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_pre_of_cube`: the two transports agree;
* `sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_pre_of_cube_comp`: the same, followed by
  morphisms out of `Hom(M, jt^* F)` on `Yt` and the pullbacks of morphisms out of their
  pullbacks, related by a commutative square.

The proof moves the twist past the square by
`TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app_of_comm`, and compares the
identifications of iterated pullbacks as `TopCat.Sheaf.pullbackCompIsoOfEq_prism_of_comm` does.
-/

public section

open CategoryTheory MonoidalClosed

universe u

namespace TopCat.Sheaf

variable {k : Type u} [CommRing k] {Ys' Yt' X' Ys Yt X : TopCat.{u}} {ι' : Ys' ⟶ Yt'}
  {jt' : Yt' ⟶ X'} {js' : Ys' ⟶ X'} {ι : Ys ⟶ Yt} {jt : Yt ⟶ X} {js : Ys ⟶ X} {φs : Ys' ⟶ Ys}
  {φt : Yt' ⟶ Yt} {q : X' ⟶ X}

/-- **Moving a twist through a cube of pullbacks.** For a cube of continuous maps whose faces are
`ι' ≫ jt' = js'`, `ι ≫ jt = js`, `js' ≫ q = φs ≫ js`, `jt' ≫ q = φt ≫ jt` and
`φs ≫ ι = ι' ≫ φt`, a morphism `θ : G ⟶ q^* F` and `c : Mt ⟶ Ms`, two morphisms
`Hom(Ms, js'^* G) ⟶ ι'^* φt^* Hom(Mt, jt^* F)` agree. One applies `θ` and the face of `js'`,
moves the twist out of the pullback along `φs`, precomposes with `c`, rewrites `js` as `ι ≫ jt`,
moves the twist out of the pullback along `ι`, and crosses the face of `φs` and `ι'`. The other
precomposes with `c`, rewrites `js'` as `ι' ≫ jt'`, moves the twist out of the pullback along
`ι'`, and then pulls back along `ι'` the morphism that applies `θ` and the face of `jt'` and moves
the twist out of the pullback along `φt`. -/
theorem sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_pre_of_cube
    (hs' : ι' ≫ jt' = js') (h : ι ≫ jt = js)
    (hS : js' ≫ q = φs ≫ js) (hT : jt' ≫ q = φt ≫ jt) (hι : φs ≫ ι = ι' ≫ φt)
    {Ms Mt : ModuleCat.{u} k} [Limits.PreservesFilteredColimits (ihom Ms)]
    [Limits.PreservesFilteredColimits (ihom Mt)] (c : Mt ⟶ Ms)
    (G : TopCat.Sheaf (ModuleCat.{u} k) X')
    (F : TopCat.Sheaf (ModuleCat.{u} k) X) (θ : G ⟶ (pullback (ModuleCat.{u} k) q).obj F) :
    (sheafCompose _ (ihom Ms)).map ((pullback (ModuleCat.{u} k) js').map θ) ≫
      (sheafCompose _ (ihom Ms)).map ((pullbackCompIsoOfComm (ModuleCat.{u} k) hS).hom.app F) ≫
      (pullbackSheafComposeIso (ihom Ms) φs).inv.app
        ((pullback (ModuleCat.{u} k) js).obj F) ≫
      (pullback (ModuleCat.{u} k) φs).map
        ((sheafCompose_map _ (pre c)).app ((pullback (ModuleCat.{u} k) js).obj F)) ≫
      (pullback (ModuleCat.{u} k) φs).map ((sheafCompose _ (ihom Mt)).map
        ((pullbackCompIsoOfEq (ModuleCat.{u} k) h).inv.app F)) ≫
      (pullback (ModuleCat.{u} k) φs).map ((pullbackSheafComposeIso (ihom Mt) ι).inv.app
        ((pullback (ModuleCat.{u} k) jt).obj F)) ≫
      (pullbackCompIsoOfComm (ModuleCat.{u} k) hι).hom.app
        ((sheafCompose _ (ihom Mt)).obj ((pullback (ModuleCat.{u} k) jt).obj F)) =
    (sheafCompose_map _ (pre c)).app ((pullback (ModuleCat.{u} k) js').obj G) ≫
      (sheafCompose _ (ihom Mt)).map ((pullbackCompIsoOfEq (ModuleCat.{u} k) hs').inv.app G) ≫
      (pullbackSheafComposeIso (ihom Mt) ι').inv.app
        ((pullback (ModuleCat.{u} k) jt').obj G) ≫
      (pullback (ModuleCat.{u} k) ι').map ((sheafCompose _ (ihom Mt)).map
        ((pullback (ModuleCat.{u} k) jt').map θ)) ≫
      (pullback (ModuleCat.{u} k) ι').map ((sheafCompose _ (ihom Mt)).map
        ((pullbackCompIsoOfComm (ModuleCat.{u} k) hT).hom.app F)) ≫
      (pullback (ModuleCat.{u} k) ι').map ((pullbackSheafComposeIso (ihom Mt) φt).inv.app
        ((pullback (ModuleCat.{u} k) jt).obj F)) := by
  -- move the precomposition with `c` to the front on the left, and cancel it
  rw [pullbackSheafComposeIso_inv_app_comp_pullback_map_sheafCompose_map_app_assoc]
  -- `rw` does not match `sheafCompose_map` against the two forms of the composite functors
  erw [(sheafCompose_map _ (pre c)).naturality_assoc,
    (sheafCompose_map _ (pre c)).naturality_assoc]
  congr 1
  -- move `θ` to the front on the right, and cancel it
  conv_rhs => rw [pullbackSheafComposeIso_inv_naturality_assoc, ← Functor.map_comp_assoc,
    ← pullbackCompIsoOfEq_inv_naturality, Functor.map_comp_assoc]
  congr 1
  -- move the twist past the square `hι` on the left and past `ι'` on the right
  rw [pullbackSheafComposeIso_inv_naturality_assoc]
  -- `erw`: the lemma is stated at `ι^* (jt^* F)`, the goal has `(jt^* ⋙ ι^*).obj F`
  erw [pullbackSheafComposeIso_inv_app_comp_pullback_map_inv_app_of_comm_assoc (ihom Mt) hι]
  rw [pullbackCompIsoOfComm_hom_app (w := hι)]
  simp only [Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]
  -- `erw`: the identity sits at an object written through a composite functor
  erw [Category.comp_id]
  conv_rhs => rw [pullbackSheafComposeIso_inv_naturality_assoc]
  simp only [← Functor.map_comp_assoc]
  congr 2
  -- what is left is a coherence of the identifications of iterated pullbacks
  rw [← cancel_mono ((pullbackCompCompIsoOfEq (ModuleCat.{u} k) (f := ι') (g := φt) (h := jt)
    rfl).hom.app F)]
  simp only [pullbackCompIsoOfComm_hom_app, Functor.comp_obj, Category.assoc,
    pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app,
    pullbackCompIsoOfEq_hom_app_comp_hom_app,
    pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app, Functor.map_comp,
    pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app]
  rw [pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq _ _ hS, Iso.hom_inv_id_app_assoc]

/-- `sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_pre_of_cube`, continued by a morphism
`N : Hom(Mt, jt^* F) ⟶ Ot` and by morphisms `Bσ : ι^* Ot ⟶ Os`, `Rs : φs^* Os ⟶ Os'`,
`Rt : φt^* Ot ⟶ Ot'` and `B' : ι'^* Ot' ⟶ Os'` such that `φs^* Bσ ≫ Rs` is the identification
`φs^* ι^* ≅ ι'^* φt^*` followed by `ι'^* Rt ≫ B'`. The first transport, with `ι^* N ≫ Bσ` pulled
back along `φs` and then `Rs` in place of the last identification, agrees with the second one
followed by `ι'^*` of `φt^* N ≫ Rt` and by `B'`. -/
theorem sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_pre_of_cube_comp
    (hs' : ι' ≫ jt' = js') (h : ι ≫ jt = js)
    (hS : js' ≫ q = φs ≫ js) (hT : jt' ≫ q = φt ≫ jt) (hι : φs ≫ ι = ι' ≫ φt)
    {Ms Mt : ModuleCat.{u} k} [Limits.PreservesFilteredColimits (ihom Ms)]
    [Limits.PreservesFilteredColimits (ihom Mt)] (c : Mt ⟶ Ms)
    (G : TopCat.Sheaf (ModuleCat.{u} k) X')
    (F : TopCat.Sheaf (ModuleCat.{u} k) X) (θ : G ⟶ (pullback (ModuleCat.{u} k) q).obj F)
    {Ot : TopCat.Sheaf (ModuleCat.{u} k) Yt} {Os : TopCat.Sheaf (ModuleCat.{u} k) Ys}
    {Ot' : TopCat.Sheaf (ModuleCat.{u} k) Yt'} {Os' : TopCat.Sheaf (ModuleCat.{u} k) Ys'}
    (N : (sheafCompose _ (ihom Mt)).obj ((pullback (ModuleCat.{u} k) jt).obj F) ⟶ Ot)
    (Bσ : (pullback (ModuleCat.{u} k) ι).obj Ot ⟶ Os)
    (Rt : (pullback (ModuleCat.{u} k) φt).obj Ot ⟶ Ot')
    (Rs : (pullback (ModuleCat.{u} k) φs).obj Os ⟶ Os')
    (B' : (pullback (ModuleCat.{u} k) ι').obj Ot' ⟶ Os')
    (hB : (pullback (ModuleCat.{u} k) φs).map Bσ ≫ Rs =
      (pullbackCompIsoOfComm (ModuleCat.{u} k) hι).hom.app Ot ≫
        (pullback (ModuleCat.{u} k) ι').map Rt ≫ B') :
    (sheafCompose _ (ihom Ms)).map ((pullback (ModuleCat.{u} k) js').map θ ≫
        (pullbackCompIsoOfComm (ModuleCat.{u} k) hS).hom.app F) ≫
      (pullbackSheafComposeIso (ihom Ms) φs).inv.app
        ((pullback (ModuleCat.{u} k) js).obj F) ≫
      ((pullback (ModuleCat.{u} k) φs).map
        ((sheafCompose_map _ (pre c)).app ((pullback (ModuleCat.{u} k) js).obj F) ≫
          (sheafCompose _ (ihom Mt)).map ((pullbackCompIsoOfEq (ModuleCat.{u} k) h).inv.app F) ≫
          (pullbackSheafComposeIso (ihom Mt) ι).inv.app
            ((pullback (ModuleCat.{u} k) jt).obj F) ≫
          (pullback (ModuleCat.{u} k) ι).map N ≫ Bσ) ≫ Rs) =
    (sheafCompose_map _ (pre c)).app ((pullback (ModuleCat.{u} k) js').obj G) ≫
      (sheafCompose _ (ihom Mt)).map ((pullbackCompIsoOfEq (ModuleCat.{u} k) hs').inv.app G) ≫
      (pullbackSheafComposeIso (ihom Mt) ι').inv.app
        ((pullback (ModuleCat.{u} k) jt').obj G) ≫
      (pullback (ModuleCat.{u} k) ι').map
        ((sheafCompose _ (ihom Mt)).map ((pullback (ModuleCat.{u} k) jt').map θ ≫
            (pullbackCompIsoOfComm (ModuleCat.{u} k) hT).hom.app F) ≫
          (pullbackSheafComposeIso (ihom Mt) φt).inv.app
            ((pullback (ModuleCat.{u} k) jt).obj F) ≫
          (pullback (ModuleCat.{u} k) φt).map N ≫ Rt) ≫ B' := by
  simp only [Functor.map_comp, Category.assoc]
  rw [hB, pullbackCompIsoOfComm_hom_naturality_assoc,
    reassoc_of% (sheafCompose_map_comp_pullbackSheafComposeIso_inv_app_pre_of_cube
      hs' h hS hT hι c G F θ)]

end TopCat.Sheaf

end
