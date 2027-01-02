/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.KPresheaf
public import SymplecticGeometry.Topology.Category.TopCat.Proper
public import SymplecticGeometry.Topology.Sets.Compacts
public import TauCeti.Topology.Sheaves.KSheaf.Pullback

/-!
# Pushforward of K-presheaves along composites, equal maps and homeomorphisms

Mathlib's `TopCat.KSheaf.pushforwardComp` compares pushforward along a composite with the
composite of pushforwards for K-sheaves only. This file gives the same for K-presheaves,
`TopCat.KPresheaf.pushforwardComp`, whose components are identities, together with
`TopCat.KPresheaf.pushforwardEq`, which identifies the pushforwards along two equal proper maps.
For a homeomorphism `e : X ≃ₜ Y`, the value of the pushforward along `e` at a compact `K ⊆ Y` is
that at `e⁻¹(K)`, and the value of Tau Ceti's pullback `TopCat.KPresheaf.pullback` along `e.symm`
is that at `e.symm(K)`; these compact sets are equal
(`TopologicalSpace.Compacts.properPreimage_eq_map_symm`), and
`TopCat.KPresheaf.pushforwardIsoPullbackSymm` is the resulting natural isomorphism. The
components of `pushforwardEq` are maps of the K-presheaf along equalities of compact sets. Those of
`pushforwardIsoPullbackSymm` and `pushforwardIsoPullbackSymmComp` are stated as `eqToHom` between
the values of the two functors, so that `simp` composes them with each other (`eqToHom_trans`);
`pushforwardIsoPullbackSymm_hom_app_app_eq_map` gives the form with `P.map`. All three are
precompositions with isomorphisms of functors on compact sets: the identity of `K ↦ (f ≫ g)⁻¹(K)`
for `pushforwardComp`, and `Compacts.properPreimageOpIsoMapSymm e` for
`pushforwardIsoPullbackSymm`, as `pushforwardComp_eq`, `pushforwardEq_def` and
`pushforwardIsoPullbackSymm_def` state. In a linear category, pushforward commutes with scalar
multiplication of maps (`TopCat.KPresheaf.pushforward_map_smul`), as Tau Ceti's
`TopCat.KPresheaf.pullback_map_smul` says for pullback; its proof is the same.

The comparison of pushforward of sheaves with pushforward of K-sheaves is in
`SymplecticGeometry.Topology.Sheaves.KSheaf.Pushforward`.

## Main definitions

* `TopCat.KPresheaf.pushforwardComp`, `TopCat.KPresheaf.pushforwardEq`: pushforward of
  K-presheaves along a composite and along equal maps.
* `TopCat.KPresheaf.pushforwardIsoPullbackSymm`: pushforward of K-presheaves along a homeomorphism
  is pullback along its inverse.
* `TopCat.KPresheaf.pushforwardIsoPullbackSymmComp`: pushforward along a map `e ≫ g ≫ i`, with `e`
  a homeomorphism, is pullback along `e.symm` followed by pushforward along `g` and then `i`.
  Its components are `eqToHom` along equalities of the values of the K-presheaf
  (`TopCat.KPresheaf.pushforwardIsoPullbackSymmComp_hom_app_app`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.3, Definition A.3.4.
-/

public section

universe w v u

open CategoryTheory Opposite TopologicalSpace

namespace TopCat.KPresheaf

variable {A : Type u} [Category.{v} A] {X Y Z : TopCat.{w}}

/-- The pushforward of K-presheaves along a proper map commutes with scalar multiplication of
maps, in a linear category. -/
@[simp]
theorem pushforward_map_smul {R : Type*} [Semiring R] [Preadditive A] [Linear R A] {f : X ⟶ Y}
    (pf : IsProperMap f) {P Q : KPresheaf A X} (r : R) (φ : P ⟶ Q) :
    (pushforward f pf).map (r • φ) = r • (pushforward f pf).map φ :=
  NatTrans.ext (funext fun _ ↦ rfl)

/-- **Pushforward of K-presheaves along a composite.** For proper maps `f : X ⟶ Y` and
`g : Y ⟶ Z`, pushing a K-presheaf forward along `f` and then along `g` is pushing it forward along
`f ≫ g`: both take the value of `P` at `f⁻¹(g⁻¹(K))` on a compact `K ⊆ Z`. -/
def pushforwardComp {f : X ⟶ Y} (pf : IsProperMap f) {g : Y ⟶ Z} (pg : IsProperMap g) :
    pushforward (A := A) f pf ⋙ pushforward g pg ≅ pushforward (f ≫ g) (pg.comp pf) :=
  Iso.refl _

/-- The components of `pushforwardComp` are identities. -/
@[simp]
theorem pushforwardComp_hom_app_app {f : X ⟶ Y} (pf : IsProperMap f) {g : Y ⟶ Z}
    (pg : IsProperMap g) (P : KPresheaf A X) (K : (Compacts Z)ᵒᵖ) :
    ((pushforwardComp pf pg).hom.app P).app K = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `pushforwardComp` are identities. -/
@[simp]
theorem pushforwardComp_inv_app_app {f : X ⟶ Y} (pf : IsProperMap f) {g : Y ⟶ Z}
    (pg : IsProperMap g) (P : KPresheaf A X) (K : (Compacts Z)ᵒᵖ) :
    ((pushforwardComp pf pg).inv.app P).app K = 𝟙 _ :=
  (rfl)

/-- `pushforwardComp` is the precomposition with the identity of the functor on compact sets
`K ↦ f⁻¹(g⁻¹(K))`. -/
theorem pushforwardComp_eq {f : X ⟶ Y} (pf : IsProperMap f) {g : Y ⟶ Z} (pg : IsProperMap g) :
    pushforwardComp (A := A) pf pg =
      (Functor.whiskeringLeft _ _ A).mapIso
        (Iso.refl (Compacts.properPreimage_mono (pg.comp pf)).functor.op) := by
  rw [Functor.mapIso_refl]
  -- `pushforwardComp` is `Iso.refl _` by definition, of a functor equal by definition
  rfl

/-- **Pushforward of K-presheaves along equal maps.** For equal proper maps `f = f'`, the
pushforwards along `f` and along `f'` agree, through the maps of `P` between its values at the
equal compact sets `f⁻¹(K) = f'⁻¹(K)`. -/
def pushforwardEq {f f' : X ⟶ Y} (h : f = f') (pf : IsProperMap f) (pf' : IsProperMap f') :
    pushforward (A := A) f pf ≅ pushforward f' pf' :=
  -- both pushforwards are precomposition, so an isomorphism of the functors on compact sets,
  -- whose morphisms are unique, gives this one
  (Functor.whiskeringLeft _ _ A).mapIso
    (NatIso.ofComponents (fun _ ↦ eqToIso (by subst h; rfl)) fun _ ↦ Subsingleton.elim _ _)

/-- The component of `pushforwardEq` at `P` and `K` is the map of `P` from its value at
`f⁻¹(K)` to its value at `f'⁻¹(K)`. -/
@[simp]
theorem pushforwardEq_hom_app_app {f f' : X ⟶ Y} (h : f = f') (pf : IsProperMap f)
    (pf' : IsProperMap f') (P : KPresheaf A X) (K : (Compacts Y)ᵒᵖ) :
    ((pushforwardEq h pf pf').hom.app P).app K = P.map (eqToHom (by subst h; rfl)) :=
  (rfl)

/-- The component of the inverse of `pushforwardEq` at `P` and `K` is the map of `P` from its
value at `f'⁻¹(K)` to its value at `f⁻¹(K)`. -/
@[simp]
theorem pushforwardEq_inv_app_app {f f' : X ⟶ Y} (h : f = f') (pf : IsProperMap f)
    (pf' : IsProperMap f') (P : KPresheaf A X) (K : (Compacts Y)ᵒᵖ) :
    ((pushforwardEq h pf pf').inv.app P).app K = P.map (eqToHom (by subst h; rfl)) :=
  (rfl)

/-- `pushforwardEq h pf pf'` is the precomposition with the isomorphism of the functors on compact
sets `K ↦ f⁻¹(K)` and `K ↦ f'⁻¹(K)` whose components are the equalities `f⁻¹(K) = f'⁻¹(K)`. -/
theorem pushforwardEq_def {f f' : X ⟶ Y} (h : f = f') (pf : IsProperMap f)
    (pf' : IsProperMap f') :
    pushforwardEq (A := A) h pf pf' =
      (Functor.whiskeringLeft _ _ A).mapIso
        (NatIso.ofComponents (F := (Compacts.properPreimage_mono pf).functor.op)
          (G := (Compacts.properPreimage_mono pf').functor.op)
          (fun _ ↦ eqToIso (by subst h; rfl)) fun _ ↦ Subsingleton.elim _ _) :=
  (rfl)

/-- `pushforwardEq` for the equality `f = f` is the identity. -/
@[simp]
theorem pushforwardEq_rfl {f : X ⟶ Y} (pf pf' : IsProperMap f) :
    pushforwardEq (A := A) rfl pf pf' = Iso.refl _ := by
  refine Iso.ext (NatTrans.ext (funext fun P ↦ NatTrans.ext (funext fun K ↦ ?_)))
  simp

/-- **Pushforward along a homeomorphism is pullback along its inverse.** For a homeomorphism
`e : X ≃ₜ Y`, pushing a K-presheaf `P` on `X` forward along `e` is, naturally in `P`, pulling it
back along `e.symm`: on a compact `K ⊆ Y` the two take the values of `P` at the equal compact sets
`e⁻¹(K)` and `e.symm(K)`, and the components are the maps of `P` between them. -/
def pushforwardIsoPullbackSymm (e : X ≃ₜ Y) :
    pushforward (A := A) (ofHom e.toContinuousMap) e.isProperMap ≅
      pullback (ofHom e.symm.toContinuousMap) :=
  -- as for `pushforwardEq`, both sides are precomposition with functors on compact sets
  (Functor.whiskeringLeft _ _ A).mapIso (Compacts.properPreimageOpIsoMapSymm e)

/-- `pushforwardIsoPullbackSymm e` is the precomposition with
`Compacts.properPreimageOpIsoMapSymm e`, the isomorphism of the functors on compact sets
`K ↦ e⁻¹(K)` and `K ↦ e.symm(K)`. -/
theorem pushforwardIsoPullbackSymm_def (e : X ≃ₜ Y) :
    pushforwardIsoPullbackSymm (A := A) e =
      (Functor.whiskeringLeft _ _ A).mapIso (Compacts.properPreimageOpIsoMapSymm e) :=
  (rfl)

/-- For a homeomorphism `e : X ≃ₜ Y`, the values at a compact `K ⊆ Y` of the pushforward of `P`
along `e` and of its pullback along `e.symm` are equal: they are the values of `P` at the equal
compact sets `e⁻¹(K)` and `e.symm(K)`. -/
theorem pushforward_obj_obj_eq_pullback_symm_obj_obj (e : X ≃ₜ Y) (P : KPresheaf A X)
    (K : (Compacts Y)ᵒᵖ) :
    ((pushforward (ofHom e.toContinuousMap) e.isProperMap).obj P).obj K =
      ((pullback (ofHom e.symm.toContinuousMap)).obj P).obj K :=
  congrArg P.obj (congrArg op (Compacts.properPreimage_eq_map_symm e K.unop))

/-- The component of `pushforwardIsoPullbackSymm e` at `P` and `K` is `eqToHom` along the
equality of the values of the two functors at `K`
(`pushforward_obj_obj_eq_pullback_symm_obj_obj`). In this form `simp` combines it with other such
components (`eqToHom_trans`). -/
@[simp]
theorem pushforwardIsoPullbackSymm_hom_app_app (e : X ≃ₜ Y) (P : KPresheaf A X)
    (K : (Compacts Y)ᵒᵖ) :
    ((pushforwardIsoPullbackSymm e).hom.app P).app K =
      eqToHom (pushforward_obj_obj_eq_pullback_symm_obj_obj e P K) := by
  rw [pushforwardIsoPullbackSymm_def, Functor.mapIso_hom, Functor.whiskeringLeft_map_app_app,
    Compacts.properPreimageOpIsoMapSymm_hom_app]
  -- `P.map` of an `eqToHom` is an `eqToHom` between the values of `P`; these are the values of the
  -- two functors only up to unfolding `pushforward` and `pullback`
  exact eqToHom_map _ _

/-- The component of the inverse of `pushforwardIsoPullbackSymm e` at `P` and `K` is `eqToHom`
along the equality of the values of the two functors at `K`, read from right to left. -/
@[simp]
theorem pushforwardIsoPullbackSymm_inv_app_app (e : X ≃ₜ Y) (P : KPresheaf A X)
    (K : (Compacts Y)ᵒᵖ) :
    ((pushforwardIsoPullbackSymm e).inv.app P).app K =
      eqToHom (pushforward_obj_obj_eq_pullback_symm_obj_obj e P K).symm := by
  rw [pushforwardIsoPullbackSymm_def, Functor.mapIso_inv, Functor.whiskeringLeft_map_app_app,
    Compacts.properPreimageOpIsoMapSymm_inv_app]
  -- `P.map` of an `eqToHom` is an `eqToHom` between the values of `P`; these are the values of the
  -- two functors only up to unfolding `pushforward` and `pullback`
  exact eqToHom_map _ _

/-- The component of `pushforwardIsoPullbackSymm e` at `P` and `K` is the map of `P` from its
value at `e⁻¹(K)` to its value at `e.symm(K)`. This is `pushforwardIsoPullbackSymm_hom_app_app`
written with `P.map`, for combining the component with other maps of `P` by `Functor.map_comp`. -/
theorem pushforwardIsoPullbackSymm_hom_app_app_eq_map (e : X ≃ₜ Y) (P : KPresheaf A X)
    (K : (Compacts Y)ᵒᵖ) :
    ((pushforwardIsoPullbackSymm e).hom.app P).app K =
      P.map (eqToHom (congrArg op (Compacts.properPreimage_eq_map_symm e K.unop))) := by
  -- `rw` closes the goal by `rfl`: the images of `K` under `e.symm` and under
  -- `(ofHom e.symm.toContinuousMap).hom` agree by definition
  rw [pushforwardIsoPullbackSymm_def, Functor.mapIso_hom, Functor.whiskeringLeft_map_app_app,
    Compacts.properPreimageOpIsoMapSymm_hom_app]

/-- **Pushforward along a map that factors through a homeomorphism.** For a homeomorphism
`e : X ≃ₜ Y` and proper maps `g : Y ⟶ Z`, `i : Z ⟶ W` and `f : X ⟶ W` with `f = e ≫ g ≫ i`,
pushing a K-presheaf forward along `f` is, naturally, pulling it back along `e.symm`, pushing it
forward along `g` and then along `i`. It is `pushforwardEq h`, the inverse of `pushforwardComp`
for `e` and `g ≫ i`, `pushforwardIsoPullbackSymm e`, and the inverse of `pushforwardComp` for `g`
and `i`. -/
def pushforwardIsoPullbackSymmComp {W : TopCat.{w}} (e : X ≃ₜ Y) {g : Y ⟶ Z} (pg : IsProperMap g)
    {i : Z ⟶ W} (pi : IsProperMap i) {f : X ⟶ W} (pf : IsProperMap f)
    (h : f = ofHom e.toContinuousMap ≫ g ≫ i) :
    pushforward (A := A) f pf ≅
      pullback (ofHom e.symm.toContinuousMap) ⋙ pushforward g pg ⋙ pushforward i pi :=
  -- `e.isProperMap_ofHom`, whose type is stated through `ofHom`, lets `simp` rewrite the
  -- components of `pushforwardComp` for `e` in the proofs of the component lemmas below
  pushforwardEq h pf ((pi.comp pg).comp e.isProperMap_ofHom) ≪≫
    (pushforwardComp (f := ofHom e.toContinuousMap) e.isProperMap_ofHom (g := g ≫ i)
      (pi.comp pg)).symm ≪≫
    Functor.isoWhiskerRight (pushforwardIsoPullbackSymm e) _ ≪≫
    Functor.isoWhiskerLeft _ (pushforwardComp pg pi).symm

/-- `pushforwardIsoPullbackSymmComp e pg pi pf h` is `pushforwardEq h`, then the inverse of
`pushforwardComp` for `e` and `g ≫ i`, then `pushforwardIsoPullbackSymm e`, then the inverse of
`pushforwardComp` for `g` and `i`. -/
theorem pushforwardIsoPullbackSymmComp_def {W : TopCat.{w}} (e : X ≃ₜ Y) {g : Y ⟶ Z}
    (pg : IsProperMap g) {i : Z ⟶ W} (pi : IsProperMap i) {f : X ⟶ W} (pf : IsProperMap f)
    (h : f = ofHom e.toContinuousMap ≫ g ≫ i) :
    pushforwardIsoPullbackSymmComp (A := A) e pg pi pf h =
      pushforwardEq h pf ((pi.comp pg).comp e.isProperMap_ofHom) ≪≫
        (pushforwardComp (f := ofHom e.toContinuousMap) e.isProperMap_ofHom (g := g ≫ i)
          (pi.comp pg)).symm ≪≫
        Functor.isoWhiskerRight (pushforwardIsoPullbackSymm e) _ ≪≫
        Functor.isoWhiskerLeft _ (pushforwardComp pg pi).symm :=
  (rfl)

/-- The component of `pushforwardIsoPullbackSymmComp e pg pi pf h` at `P` and `K` is `eqToHom`
along the equality of the values of the two functors at `K`, which are the values of `P` at the
equal compact sets `f⁻¹(K)` and `e.symm((g ≫ i)⁻¹(K))`. In this form `simp` combines it with other
such components (`eqToHom_trans`). -/
@[simp]
theorem pushforwardIsoPullbackSymmComp_hom_app_app {W : TopCat.{w}} (e : X ≃ₜ Y) {g : Y ⟶ Z}
    (pg : IsProperMap g) {i : Z ⟶ W} (pi : IsProperMap i) {f : X ⟶ W} (pf : IsProperMap f)
    (h : f = ofHom e.toContinuousMap ≫ g ≫ i) (P : KPresheaf A X) (K : (Compacts W)ᵒᵖ) :
    ((pushforwardIsoPullbackSymmComp e pg pi pf h).hom.app P).app K =
      eqToHom (by
        subst h
        exact congrArg P.obj (congrArg op (Compacts.properPreimage_eq_map_symm e
          (Compacts.properPreimage (pi.comp pg) K.unop)))) := by
  subst h
  simp only [pushforward_obj_obj, hom_comp, hom_ofHom, ContinuousMap.comp_assoc,
    ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap, Functor.comp_obj,
    pushforwardIsoPullbackSymmComp_def, pushforwardEq_rfl, Iso.refl_trans, Iso.trans_hom,
    Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, NatTrans.naturality, Functor.comp_map,
    pushforwardComp_inv_app_app, pushforward_map_app, pushforwardIsoPullbackSymm_hom_app_app,
    Category.id_comp]
  -- the identity is typed at the value of the pushforward of `P` along `e` at `(g ≫ i)⁻¹(K)`, and
  -- the `eqToHom` at the value of `P` at `e⁻¹(g⁻¹(i⁻¹(K)))`: the two agree only by unfolding
  -- `pushforward` and `Compacts.properPreimage`, so `Category.id_comp` applies only up to that
  exact Category.id_comp _

/-- The component of the inverse of `pushforwardIsoPullbackSymmComp e pg pi pf h` at `P` and `K`
is `eqToHom` along the equality of the values of the two functors at `K`, read from right to
left. -/
@[simp]
theorem pushforwardIsoPullbackSymmComp_inv_app_app {W : TopCat.{w}} (e : X ≃ₜ Y) {g : Y ⟶ Z}
    (pg : IsProperMap g) {i : Z ⟶ W} (pi : IsProperMap i) {f : X ⟶ W} (pf : IsProperMap f)
    (h : f = ofHom e.toContinuousMap ≫ g ≫ i) (P : KPresheaf A X) (K : (Compacts W)ᵒᵖ) :
    ((pushforwardIsoPullbackSymmComp e pg pi pf h).inv.app P).app K =
      eqToHom (by
        subst h
        exact (congrArg P.obj (congrArg op (Compacts.properPreimage_eq_map_symm e
          (Compacts.properPreimage (pi.comp pg) K.unop)))).symm) := by
  subst h
  simp only [Functor.comp_obj, pushforward_obj_obj, hom_comp, hom_ofHom, ContinuousMap.comp_assoc,
    ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap, pushforwardIsoPullbackSymmComp_def,
    pushforwardEq_rfl, Iso.refl_trans, Iso.trans_inv, Functor.isoWhiskerLeft_inv, Iso.symm_inv,
    Functor.isoWhiskerRight_inv, Category.assoc, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, pushforwardComp_hom_app_app, pushforward_map_app,
    pushforwardIsoPullbackSymm_inv_app_app, Category.id_comp]
  -- as above, the identity and the `eqToHom` are typed at values of `P` that agree only by
  -- unfolding `Compacts.properPreimage`
  exact Category.comp_id _

end TopCat.KPresheaf

end
