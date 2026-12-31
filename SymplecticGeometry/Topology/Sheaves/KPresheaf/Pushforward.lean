/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.KPresheaf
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
`TopCat.KPresheaf.pushforwardIsoPullbackSymm` is the resulting natural isomorphism. Its
components, and those of `pushforwardEq`, are maps of the K-presheaf along equalities of compact
sets. All three are precompositions with isomorphisms of functors on compact sets: the identity
of `K ↦ (f ≫ g)⁻¹(K)` for `pushforwardComp`, and `Compacts.properPreimageOpIsoMapSymm e` for
`pushforwardIsoPullbackSymm`, as `pushforwardComp_eq`, `pushforwardEq_eq` and
`pushforwardIsoPullbackSymm_eq` state. In a linear category, pushforward commutes with scalar
multiplication of maps (`TopCat.KPresheaf.pushforward_map_smul`), as Tau Ceti's
`TopCat.KPresheaf.pullback_map_smul` says for pullback; its proof is the same.

The comparison of pushforward of sheaves with pushforward of K-sheaves is in
`SymplecticGeometry.Topology.Sheaves.KSheaf.Pushforward`.

## Main definitions

* `TopCat.KPresheaf.pushforwardComp`, `TopCat.KPresheaf.pushforwardEq`: pushforward of
  K-presheaves along a composite and along equal maps.
* `TopCat.KPresheaf.pushforwardIsoPullbackSymm`: pushforward of K-presheaves along a homeomorphism
  is pullback along its inverse.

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
  refine Iso.ext (NatTrans.ext (funext fun P ↦ NatTrans.ext (funext fun K ↦ ?_)))
  simp only [pushforwardComp_hom_app_app, Functor.mapIso_hom, Iso.refl_hom,
    Functor.whiskeringLeft_map_app_app, NatTrans.id_app, P.map_id]
  -- the identities are typed through `f⁻¹(g⁻¹(K))` and `(f ≫ g)⁻¹(K)`, equal by definition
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
theorem pushforwardEq_eq {f f' : X ⟶ Y} (h : f = f') (pf : IsProperMap f)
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
theorem pushforwardIsoPullbackSymm_eq (e : X ≃ₜ Y) :
    pushforwardIsoPullbackSymm (A := A) e =
      (Functor.whiskeringLeft _ _ A).mapIso (Compacts.properPreimageOpIsoMapSymm e) :=
  (rfl)

/-- The component of `pushforwardIsoPullbackSymm e` at `P` and `K` is the map of `P` from its
value at `e⁻¹(K)` to its value at `e.symm(K)`. -/
@[simp]
theorem pushforwardIsoPullbackSymm_hom_app_app (e : X ≃ₜ Y) (P : KPresheaf A X)
    (K : (Compacts Y)ᵒᵖ) :
    ((pushforwardIsoPullbackSymm e).hom.app P).app K =
      P.map (eqToHom (congrArg op (Compacts.properPreimage_eq_map_symm e K.unop))) := by
  simp only [pushforwardIsoPullbackSymm_eq, Functor.mapIso_hom,
    Functor.whiskeringLeft_map_app_app, Compacts.properPreimageOpIsoMapSymm_hom_app]
  -- the images of `K` under `e.symm` and under `(ofHom e.symm.toContinuousMap).hom` agree by
  -- definition
  rfl

/-- The component of the inverse of `pushforwardIsoPullbackSymm e` at `P` and `K` is the map of
`P` from its value at `e.symm(K)` to its value at `e⁻¹(K)`. -/
@[simp]
theorem pushforwardIsoPullbackSymm_inv_app_app (e : X ≃ₜ Y) (P : KPresheaf A X)
    (K : (Compacts Y)ᵒᵖ) :
    ((pushforwardIsoPullbackSymm e).inv.app P).app K =
      P.map (eqToHom (congrArg op (Compacts.properPreimage_eq_map_symm e K.unop)).symm) := by
  simp only [pushforwardIsoPullbackSymm_eq, Functor.mapIso_inv,
    Functor.whiskeringLeft_map_app_app, Compacts.properPreimageOpIsoMapSymm_inv_app]
  -- the images of `K` under `e.symm` and under `(ofHom e.symm.toContinuousMap).hom` agree by
  -- definition
  rfl

end TopCat.KPresheaf

end
