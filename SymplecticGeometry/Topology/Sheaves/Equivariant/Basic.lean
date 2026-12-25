/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Sheaves.Functors
public import SymplecticGeometry.Topology.Category.TopCat.Invariant
public import SymplecticGeometry.Topology.Sheaves.FixedPoints
public import SymplecticGeometry.Topology.Sheaves.Pushforward
public import TauCeti.Algebra.Category.ModuleCat.Invariants
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# Equivariant sheaves and invariant sections of a pushforward

Let a monoid `G` act on a space `Y` by homeomorphisms, through a monoid hom
`ρ : G →* (Y ≃ₜ Y)`. A `G`-equivariant structure on a sheaf `F` on `Y` is a family of
isomorphisms `ρ(g)_* F ≅ F`, one for each `g : G`, such that the one of `1` is the comparison of
the pushforward along `ρ(1) = id` with `F`, and the one of `g * h` is the composite
`ρ(g h)_* F = ρ(g)_* ρ(h)_* F ≅ ρ(g)_* F ≅ F` of the pushforward of the one of `h` with the one of
`g`. On sections, the isomorphism of `g` maps `F(ρ(g)⁻¹ V)` to `F(V)`.

For a continuous map `p : Y → X` with `p ∘ ρ(g) = p` for all `g`, each `g` acts on the sections
`F(p⁻¹ U)` of the pushforward `p_* F`, since `ρ(g)⁻¹(p⁻¹ U) = p⁻¹ U`. The sections over `U` that
every `g` fixes form a sheaf of `k`-modules on `X`, the sheaf of invariant sections of `p_* F`.
It is the subsheaf `TopCat.Sheaf.fixedPoints` of `p_* F`, built in
`SymplecticGeometry/Topology/Sheaves/FixedPoints.lean`, of the sections that these endomorphisms
fix.

## Main declarations

* `SymplecticGeometry.EquivariantStructure`: a `G`-equivariant structure on a sheaf, with the
  components of its conditions (`EquivariantStructure.iso_one_hom_app`,
  `EquivariantStructure.iso_mul_hom_app`), and the structure `EquivariantStructure.trivial` of any
  sheaf for the trivial action. Along a monoid hom `π : H →* G`, a `G`-equivariant structure
  restricts to an `H`-equivariant one for the action `ρ ∘ π` (`EquivariantStructure.comap`).
* `SymplecticGeometry.EquivariantStructure.pushforwardAction`: the endomorphism of `p_* F` by
  which `g` acts. It is an action (`EquivariantStructure.pushforwardAction_one`,
  `EquivariantStructure.pushforwardAction_mul`), a monoid hom
  `EquivariantStructure.pushforwardActionHom` to the endomorphisms of `p_* F`, and so a functor
  `SingleObj G ⥤ X.Sheaf (ModuleCat k)` by `CategoryTheory.SingleObj.functor`.
* `SymplecticGeometry.EquivariantStructure.translate`: the translate by `g` of a section of `F`
  over `p⁻¹ U`, the action of `g` on the sections of `p_* F` over `U` read as sections of `F`
  (`EquivariantStructure.pushforwardObjObjIso_hom_pushforwardAction_app_apply`). For a fixed `U`,
  the translates form a representation of `G` (`EquivariantStructure.translateRep`).
* `SymplecticGeometry.EquivariantStructure.invariantPushforward`: the sheaf of invariant sections
  of `p_* F`. Its sections over `U` are identified, by
  `EquivariantStructure.invariantPushforwardObjEquiv`, with the submodule
  `EquivariantStructure.invariantSubmodule` of the sections of `F` over `p⁻¹ U` that every `g`
  fixes (`EquivariantStructure.mem_invariantSubmodule_iff`), and through it its restriction maps
  are those of `F` (`EquivariantStructure.coe_invariantPushforwardObjEquiv_map_apply`). For
  equal maps `p₁ = p₂` the two sheaves are isomorphic
  (`EquivariantStructure.invariantPushforwardIsoOfEq`). For the trivial action it is `p_* F`
  (`EquivariantStructure.invariantPushforwardTrivialIso`).
  The sheaf of invariant sections, with its inclusion `EquivariantStructure.invariantPushforwardι`
  (`EquivariantStructure.invariantPushforwardCone`), is a limit of the action of `G` on `p_* F`
  (`EquivariantStructure.isLimitInvariantPushforwardCone`), the form in which Tau Ceti's
  comparison `TauCeti.Topology.isIso_limit_post_sheafToPresheaf_comp_cechCohomology` of the Čech
  cohomology of invariants with the invariants of Čech cohomology applies to it. For invariant
  maps with `p ≫ f = q`, the pushforward along `f`, which preserves these limits, takes the
  invariant sections of `p_* F` to those of `q_* F`
  (`EquivariantStructure.invariantPushforwardPushforwardIso`), restricting sections along
  `p⁻¹ (f⁻¹ D) = q⁻¹ D`; its inverse restricts them back along the same equality
  (`coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIso_inv_app_apply`).

## Implementation notes

`EquivariantStructure.invariantSubmodule` is a submodule of the sections of `F` over `p⁻¹ U`
rather than of those of `p_* F` over `U`: `simp` rewrites the type of the latter into the former
by Mathlib's lemmas on `TopCat.Sheaf.pushforward`, so a `simp` lemma that mentions it is not in
`simp` normal form. For the same reason, the element-level `simp` lemmas of the sheaf of invariant
sections are stated through `EquivariantStructure.invariantPushforwardObjEquiv` and not through
its inclusion into `p_* F`. That identification is a linear equivalence rather than an
isomorphism in `ModuleCat`, since `simp` does not find a lemma whose left-hand side has a term of
type `ModuleCat.of k N`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016]: the virtual orientation sheaf
  of an implicit atlas is glued from sheaves of invariant sections of this kind, of orientation
  sheaves of the charts twisted by the dual orientation lines of the obstruction spaces.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u v

namespace SymplecticGeometry

open TopCat

variable {G : Type*} [Monoid G] {Y : TopCat.{u}} (ρ : G →* (Y ≃ₜ Y))

/-- The homeomorphism `ρ g` of `Y`, as a morphism of topological spaces. -/
abbrev actionHom (g : G) : Y ⟶ Y :=
  TopCat.ofHom (ρ g).toContinuousMap

theorem actionHom_one : actionHom ρ 1 = 𝟙 Y := by
  ext y
  simp [actionHom]

theorem actionHom_mul (g h : G) : actionHom ρ (g * h) = actionHom ρ h ≫ actionHom ρ g := by
  ext y
  simp [actionHom]

theorem map_actionHom_one_obj (V : Opens Y) : (Opens.map (actionHom ρ 1)).obj V = V := by
  rw [actionHom_one]
  rfl

theorem map_actionHom_mul_obj (g h : G) (V : Opens Y) :
    (Opens.map (actionHom ρ (g * h))).obj V =
      (Opens.map (actionHom ρ h)).obj ((Opens.map (actionHom ρ g)).obj V) := by
  rw [actionHom_mul]
  rfl

theorem actionHom_eq_id {g : G} (h : ρ g = 1) : actionHom ρ g = 𝟙 Y := by
  ext y
  simp [actionHom, h]

/-- For `g` with `ρ g = 1`, the preimage under `ρ g` of an open set is the open set itself. -/
theorem map_actionHom_obj_of_eq_one {g : G} (h : ρ g = 1) (V : Opens Y) :
    (Opens.map (actionHom ρ g)).obj V = V := by
  rw [actionHom_eq_id ρ h, Opens.map_id_obj]

section Group

variable {G : Type*} [Group G] {X : TopCat.{u}}

/-- For a group action, `σ(g⁻¹)⁻¹ (σ(g)⁻¹ V) = V`. -/
theorem map_actionHom_inv_map_actionHom_obj (σ : G →* (X ≃ₜ X)) (g : G) (V : Opens X) :
    (Opens.map (actionHom σ g⁻¹)).obj ((Opens.map (actionHom σ g)).obj V) = V := by
  rw [← Opens.map_comp_obj, ← actionHom_mul, mul_inv_cancel, actionHom_one]
  -- `Opens.map (𝟙 X)` is the identity functor by definition
  rfl

end Group

section Invariant

variable {ρ} {X : TopCat.{u}} (p : Y ⟶ X)

theorem actionHom_comp_eq (hp : ∀ g y, p (ρ g y) = p y) (g : G) : actionHom ρ g ≫ p = p := by
  ext y
  exact hp g y

/-- For `p` with `p ∘ ρ g = p`, the preimage under `ρ g` of the preimage `p⁻¹ U` is `p⁻¹ U`. -/
theorem map_actionHom_obj_map_obj (hp : ∀ g y, p (ρ g y) = p y) (g : G) (U : Opens X) :
    (Opens.map (actionHom ρ g)).obj ((Opens.map p).obj U) = (Opens.map p).obj U := by
  rw [← Opens.map_comp_obj, actionHom_comp_eq p hp g]

/-- A map `p` with `p ∘ ρ g = p` for all `g` is equivariant for the trivial action of `G` on its
target, the form of hypothesis that `EquivariantStructure.pullback` takes. -/
theorem apply_eq_one_apply (hp : ∀ g y, p (ρ g y) = p y) :
    ∀ g y, p (ρ g y) = (1 : G →* (X ≃ₜ X)) g (p y) := fun g y ↦ by
  rw [MonoidHom.one_apply, Homeomorph.one_apply]
  exact hp g y

end Invariant

section EquivariantMap

variable {ρ} {X : TopCat.{u}} {σ : G →* (X ≃ₜ X)} (f : X ⟶ Y)

/-- A map `f` with `f ∘ σ(g) = ρ(g) ∘ f` gives a commutative square of morphisms. -/
theorem actionHom_comp_eq_comp_actionHom (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    actionHom σ g ≫ f = f ≫ actionHom ρ g := by
  ext x
  exact hf g x

/-- For `f` with `f ∘ σ(g) = ρ(g) ∘ f`, the preimages `f⁻¹ (ρ(g)⁻¹ U)` and `σ(g)⁻¹ (f⁻¹ U)`
agree. -/
theorem map_map_actionHom_obj (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) (U : Opens Y) :
    (Opens.map f).obj ((Opens.map (actionHom ρ g)).obj U) =
      (Opens.map (actionHom σ g)).obj ((Opens.map f).obj U) := by
  rw [← Opens.map_comp_obj, ← Opens.map_comp_obj, actionHom_comp_eq_comp_actionHom f hf]

end EquivariantMap

variable {C : Type*} [Category* C]

/-- A `G`-equivariant structure on a sheaf `F` on `Y`, for an action `ρ` of `G` on `Y` by
homeomorphisms: for each `g : G`, an isomorphism `iso g : ρ(g)_* F ≅ F`, such that `iso 1` is the
comparison of the pushforward along `ρ 1 = id` with `F`, and `iso (g * h)` is the pushforward
along `ρ g` of `iso h` followed by `iso g`, through the comparison
`ρ(g h)_* F = ρ(g)_* ρ(h)_* F`. On sections, `iso g` maps `F(ρ(g)⁻¹ V)` to `F(V)`. -/
@[ext]
structure EquivariantStructure (F : Y.Sheaf C) where
  /-- The isomorphism `ρ(g)_* F ≅ F` attached to `g`. -/
  iso (g : G) : (Presheaf.pushforward C (actionHom ρ g)).obj F.obj ≅ F.obj
  /-- The isomorphism of `1` is the comparison of the pushforward along `ρ 1 = id` with `F`. -/
  iso_one : (iso 1).hom =
    (Presheaf.pushforwardEq (actionHom_one ρ) F.obj).hom ≫ (Presheaf.Pushforward.id F.obj).hom
  /-- The isomorphism of `g * h` is the pushforward of that of `h` followed by that of `g`. -/
  iso_mul (g h : G) : (iso (g * h)).hom =
    (Presheaf.pushforwardEq (actionHom_mul ρ g h) F.obj).hom ≫
      (Presheaf.Pushforward.comp (actionHom ρ h) (actionHom ρ g) F.obj).hom ≫
      (Presheaf.pushforward C (actionHom ρ g)).map (iso h).hom ≫ (iso g).hom

namespace EquivariantStructure

section General

variable {ρ} {F : Y.Sheaf C} (e : EquivariantStructure ρ F)

/-- The isomorphism of `1` maps a section of `F` over `ρ(1)⁻¹ V = V` to itself. -/
theorem iso_one_hom_app (V : Opens Y) :
    (e.iso 1).hom.app (op V) =
      F.obj.map (eqToHom (congrArg op (map_actionHom_one_obj ρ V))) := by
  rw [e.iso_one, NatTrans.comp_app, Presheaf.pushforwardEq_hom_app]
  -- the component of `Pushforward.id` is an identity only after unfolding the pushforward
  exact Category.comp_id _

/-- The isomorphism of `g * h` on sections over `V` is that of `h` over `ρ(g)⁻¹ V` followed by
that of `g` over `V`. -/
theorem iso_mul_hom_app (g h : G) (V : Opens Y) :
    (e.iso (g * h)).hom.app (op V) =
      F.obj.map (eqToHom (congrArg op (map_actionHom_mul_obj ρ g h V))) ≫
        (e.iso h).hom.app (op ((Opens.map (actionHom ρ g)).obj V)) ≫
          (e.iso g).hom.app (op V) := by
  rw [e.iso_mul, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    Presheaf.pushforwardEq_hom_app]
  -- the component of `Pushforward.comp` is an identity only after unfolding the pushforwards,
  -- and the two sides then differ only by `unop (op _)`
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- The inverse of the isomorphism of `1` maps a section of `F` over `V` to itself, over
`ρ(1)⁻¹ V = V`. -/
theorem iso_one_inv_app (V : Opens Y) :
    (e.iso 1).inv.app (op V) =
      F.obj.map (eqToHom (congrArg op (map_actionHom_one_obj ρ V).symm)) := by
  rw [← cancel_epi ((e.iso 1).hom.app (op V)), Iso.hom_inv_id_app, iso_one_hom_app,
    ← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
  -- the identities of objects of `ρ(1)_* F` and of `F` agree only by unfolding the pushforward
  rfl

/-- The inverse of the isomorphism of `g * h` on sections over `V` is that of `g` over `V`
followed by that of `h` over `ρ(g)⁻¹ V`. -/
@[reassoc]
theorem iso_mul_inv_app (g h : G) (V : Opens Y) :
    (e.iso (g * h)).inv.app (op V) =
      (e.iso g).inv.app (op V) ≫ (e.iso h).inv.app (op ((Opens.map (actionHom ρ g)).obj V)) ≫
        F.obj.map (eqToHom (congrArg op (map_actionHom_mul_obj ρ g h V).symm)) := by
  rw [← cancel_epi ((e.iso (g * h)).hom.app (op V)), Iso.hom_inv_id_app, iso_mul_hom_app]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
  -- the identities of objects of `ρ(g h)_* F` and of `F` agree only by unfolding the pushforward
  rfl

/-- The isomorphism of an element `g = 1` maps a section of `F` over `ρ(g)⁻¹ V = V` to itself. -/
theorem iso_hom_app_of_eq_one {g : G} (hg : g = 1) (V : Opens Y) :
    (e.iso g).hom.app (op V) =
      F.obj.map (eqToHom (congrArg op (by rw [hg]; exact map_actionHom_one_obj ρ V))) := by
  subst hg
  exact e.iso_one_hom_app V

/-- The inverse of the isomorphism of an element `g = 1` maps a section of `F` over `V` to
itself, over `ρ(g)⁻¹ V = V`. -/
theorem iso_inv_app_of_eq_one {g : G} (hg : g = 1) (V : Opens Y) :
    (e.iso g).inv.app (op V) =
      F.obj.map (eqToHom (congrArg op (by rw [hg]; exact (map_actionHom_one_obj ρ V).symm))) := by
  subst hg
  exact e.iso_one_inv_app V

/-- The isomorphism of an element `x = g * h` on sections over `V` is that of `h` over
`ρ(g)⁻¹ V` followed by that of `g` over `V`. -/
theorem iso_hom_app_of_eq_mul {x : G} (g h : G) (hx : x = g * h) (V : Opens Y) :
    (e.iso x).hom.app (op V) =
      F.obj.map (eqToHom (congrArg op (by rw [hx]; exact map_actionHom_mul_obj ρ g h V))) ≫
        (e.iso h).hom.app (op ((Opens.map (actionHom ρ g)).obj V)) ≫
          (e.iso g).hom.app (op V) := by
  subst hx
  exact e.iso_mul_hom_app g h V

variable (ρ) in
/-- An equivariant structure from isomorphisms `ρ(g)_* F ≅ F` that satisfy the conditions on
sections of `iso_one_hom_app` and `iso_mul_hom_app`. -/
def mk' (iso : ∀ g : G, (Presheaf.pushforward C (actionHom ρ g)).obj F.obj ≅ F.obj)
    (iso_one_hom_app : ∀ V : Opens Y, (iso 1).hom.app (op V) =
      F.obj.map (eqToHom (congrArg op (map_actionHom_one_obj ρ V))))
    (iso_mul_hom_app : ∀ (g h : G) (V : Opens Y), (iso (g * h)).hom.app (op V) =
      F.obj.map (eqToHom (congrArg op (map_actionHom_mul_obj ρ g h V))) ≫
        (iso h).hom.app (op ((Opens.map (actionHom ρ g)).obj V)) ≫ (iso g).hom.app (op V)) :
    EquivariantStructure ρ F where
  iso := iso
  iso_one := by
    ext ⟨V⟩
    rw [NatTrans.comp_app, Presheaf.pushforwardEq_hom_app]
    -- the component of `Pushforward.id` is an identity only after unfolding the pushforward
    exact (iso_one_hom_app V).trans (Category.comp_id _).symm
  iso_mul g h := by
    ext ⟨V⟩
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforwardEq_hom_app]
    -- the component of `Pushforward.comp` is an identity only after unfolding the pushforwards
    exact (iso_mul_hom_app g h V).trans (congrArg (_ ≫ ·) (Category.id_comp _)).symm

@[simp]
theorem mk'_iso (iso : ∀ g : G, (Presheaf.pushforward C (actionHom ρ g)).obj F.obj ≅ F.obj)
    (h₁ h₂) (g : G) : (mk' ρ iso h₁ h₂).iso g = iso g := (rfl)

variable (ρ F) in
/-- For the trivial action, every sheaf has the equivariant structure whose isomorphism of `g`
identifies the sections over `ρ(g)⁻¹ V = V` with those over `V`. -/
def trivial (hρ : ∀ g, ρ g = 1) : EquivariantStructure ρ F :=
  mk' ρ (fun g ↦ NatIso.ofComponents
      (fun V ↦ F.obj.mapIso (eqToIso (congrArg op (map_actionHom_obj_of_eq_one ρ (hρ g) V.unop))))
      -- both sides are restrictions of `F`, along morphisms between the same two opens
      fun _ ↦ (F.obj.map_comp _ _).symm.trans
        ((congrArg F.obj.map (Subsingleton.elim _ _)).trans (F.obj.map_comp _ _)))
    (fun _ ↦ rfl) fun g h V ↦ by
      simp only [NatIso.ofComponents_hom_app, Functor.mapIso_hom, eqToIso.hom,
        ← Functor.map_comp]
      exact congrArg F.obj.map (Subsingleton.elim _ _)

theorem trivial_iso_hom_app (hρ : ∀ g, ρ g = 1) (g : G) (V : Opens Y) :
    ((trivial ρ F hρ).iso g).hom.app (op V) =
      F.obj.map (eqToHom (congrArg op (map_actionHom_obj_of_eq_one ρ (hρ g) V))) := (rfl)

/-- The inverse of the isomorphism of `g` of the trivial structure identifies the sections over
`V` with those over `ρ(g)⁻¹ V = V`. -/
theorem trivial_iso_inv_app (hρ : ∀ g, ρ g = 1) (g : G) (V : Opens Y) :
    ((trivial ρ F hρ).iso g).inv.app (op V) =
      F.obj.map (eqToHom (congrArg op (map_actionHom_obj_of_eq_one ρ (hρ g) V).symm)) := by
  rw [← cancel_epi (((trivial ρ F hρ).iso g).hom.app (op V)), Iso.hom_inv_id_app,
    trivial_iso_hom_app, ← Functor.map_comp, eqToHom_trans, eqToHom_refl]
  exact (F.obj.map_id _).symm

variable {H : Type*} [Monoid H]

/-- The restriction of a `G`-equivariant structure along a monoid hom `π : H →* G`: the
`H`-equivariant structure for the action `ρ ∘ π`, whose isomorphism of `h` is that of `π h`. -/
def comap (π : H →* G) : EquivariantStructure (ρ.comp π) F :=
  mk' (ρ.comp π) (fun h ↦ e.iso (π h)) (fun V ↦ e.iso_hom_app_of_eq_one (map_one π) V)
    fun g h V ↦ e.iso_hom_app_of_eq_mul (π g) (π h) (map_mul π g h) V

/-- The isomorphism of `h` of the restriction along `π` is that of `π h`. -/
@[simp]
theorem comap_iso (π : H →* G) (h : H) : (e.comap π).iso h = e.iso (π h) :=
  mk'_iso _ _ _ h

/-- Restricting along the identity of `G` changes nothing. -/
@[simp]
theorem comap_id : e.comap (MonoidHom.id G) = e := by
  ext g : 2
  rw [comap_iso]
  -- `MonoidHom.id_apply` cannot be rewritten: the type of `e.iso` depends on the element
  rfl

end General

section Invariants

variable {ρ} {k : Type v} [Ring k] {X : TopCat.{u}}
variable {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (p : Y ⟶ X)

/-- Let `s` be a section of `F` over `ρ(g)⁻¹ V` that vanishes on an open `N`. Its image under the
isomorphism of `g`, a section over `V`, vanishes on every open `M ⊆ V` with `ρ(g)⁻¹ M ⊆ N`. -/
theorem iso_hom_app_map_eq_zero (g : G) {V N M : Opens Y}
    (s : F.obj.obj (op ((Opens.map (actionHom ρ g)).obj V)))
    (hN : N ≤ (Opens.map (actionHom ρ g)).obj V) (h0 : F.obj.map (homOfLE hN).op s = 0)
    (hM : M ≤ V) (hMN : (Opens.map (actionHom ρ g)).obj M ≤ N) :
    F.obj.map (homOfLE hM).op ((e.iso g).hom.app (op V) s) = 0 := by
  have h : F.obj.map ((Opens.map (actionHom ρ g)).map (homOfLE hM)).op s = 0 := by
    rw [Subsingleton.elim ((Opens.map (actionHom ρ g)).map (homOfLE hM)).op
      ((homOfLE hN).op ≫ (homOfLE hMN).op), F.obj.map_comp, ConcreteCategory.comp_apply, h0,
      map_zero]
  rw [← NatTrans.naturality_apply, Presheaf.pushforward_obj_map]
  exact (congrArg _ h).trans (map_zero _)

/-- The endomorphism of the pushforward `p_* F` by which `g` acts, for a map `p` with
`p ∘ ρ g = p`: on sections over `U`, it identifies `F(p⁻¹ U)` with `F(ρ(g)⁻¹ (p⁻¹ U))` and applies
the isomorphism of `g`. It is an endomorphism of the underlying presheaf of the sheaf `p_* F`,
the form that `TopCat.Sheaf.fixedPoints` takes. -/
def pushforwardAction (hp : ∀ g y, p (ρ g y) = p y) (g : G) :
    ((Sheaf.pushforward _ p).obj F).obj ⟶ ((Sheaf.pushforward _ p).obj F).obj :=
  (Presheaf.pushforwardEq (actionHom_comp_eq p hp g).symm F.obj).hom ≫
    (Presheaf.Pushforward.comp (actionHom ρ g) p F.obj).hom ≫
    (Presheaf.pushforward _ p).map (e.iso g).hom

/-- On sections over `U`, read through `TopCat.Sheaf.pushforwardObjObjIso` as the sections of `F`
over `p⁻¹ U`, the action of `g` restricts along `ρ(g)⁻¹ (p⁻¹ U) = p⁻¹ U` and applies the
isomorphism of `g`. -/
theorem pushforwardAction_app (hp : ∀ g y, p (ρ g y) = p y) (g : G) (U : Opens X) :
    (e.pushforwardAction p hp g).app (op U) =
      (Sheaf.pushforwardObjObjIso p F U).hom ≫
        F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) ≫
        (e.iso g).hom.app (op ((Opens.map p).obj U)) ≫ (Sheaf.pushforwardObjObjIso p F U).inv :=
  -- `Pushforward.comp` is an identity and the sides differ by `unop (op _)`; a term, since
  -- rewriting with `pushforwardObjObjIso_hom_def` gives a goal that typechecks only by unfolding
  ((congrArg (· ≫ _) (Presheaf.pushforwardEq_hom_app _ _ _)).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm).trans
    (congrArg₂ (fun a b ↦ a ≫ _ ≫ _ ≫ b) (Sheaf.pushforwardObjObjIso_hom_def p F U).symm
      (Sheaf.pushforwardObjObjIso_inv_def p F U).symm)

/-- The translate by `g` of a section `s` of `F` over `p⁻¹ U`, for a map `p` with `p ∘ ρ g = p`:
`s`, read as a section over `ρ(g)⁻¹ (p⁻¹ U) = p⁻¹ U`, mapped by the isomorphism of `g`. It is
the action of `g` on the sections of `p_* F` over `U`, read through
`TopCat.Sheaf.pushforwardObjObjIso` (`pushforwardObjObjIso_hom_pushforwardAction_app_apply`). -/
def translate (hp : ∀ g y, p (ρ g y) = p y) (g : G) (U : Opens X) :
    F.obj.obj (op ((Opens.map p).obj U)) →ₗ[k] F.obj.obj (op ((Opens.map p).obj U)) :=
  (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) ≫
    (e.iso g).hom.app (op ((Opens.map p).obj U))).hom

theorem translate_def (hp : ∀ g y, p (ρ g y) = p y) (g : G) (U : Opens X) :
    e.translate p hp g U =
      (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) ≫
        (e.iso g).hom.app (op ((Opens.map p).obj U))).hom :=
  (rfl)

theorem translate_apply (hp : ∀ g y, p (ρ g y) = p y) (g : G) (U : Opens X)
    (s : F.obj.obj (op ((Opens.map p).obj U))) :
    e.translate p hp g U s = (e.iso g).hom.app (op ((Opens.map p).obj U))
      (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) s) := by
  rw [translate_def, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- Let `s` be a section of `F` over `p⁻¹ V` that vanishes on an open `N ⊆ p⁻¹ V`. Its translate
by `g` vanishes on every open `M ⊆ p⁻¹ V` with `ρ(g)⁻¹ M ⊆ N`. -/
theorem map_translate_eq_zero (hp : ∀ g y, p (ρ g y) = p y) (g : G) {V : Opens X} {N M : Opens Y}
    (hN : N ≤ (Opens.map p).obj V) (hM : M ≤ (Opens.map p).obj V)
    (hMN : (Opens.map (actionHom ρ g)).obj M ≤ N) (s : F.obj.obj (op ((Opens.map p).obj V)))
    (hs : F.obj.map (homOfLE hN).op s = 0) :
    F.obj.map (homOfLE hM).op (e.translate p hp g V s) = 0 := by
  rw [translate_apply]
  refine e.iso_hom_app_map_eq_zero g _ (hN.trans (map_actionHom_obj_map_obj p hp g V).ge) ?_
    hM hMN
  rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp]
  exact (congrArg (F.obj.map · s) (Subsingleton.elim _ _)).trans hs

/-- Read through `TopCat.Sheaf.pushforwardObjObjIso` as sections of `F` over `p⁻¹ U`, the action
of `g` on the sections of `p_* F` over `U` is the translate by `g`. -/
theorem pushforwardObjObjIso_hom_pushforwardAction_app_apply (hp : ∀ g y, p (ρ g y) = p y)
    (g : G) (U : Opens X) (s : ((Sheaf.pushforward _ p).obj F).obj.obj (op U)) :
    (Sheaf.pushforwardObjObjIso p F U).hom ((e.pushforwardAction p hp g).app (op U) s) =
      e.translate p hp g U ((Sheaf.pushforwardObjObjIso p F U).hom s) := by
  rw [pushforwardAction_app, translate_def]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]

/-- If `ρ(g)` fixes every open set and the isomorphism of `g` maps each section of `F` over
`ρ(g)⁻¹ V = V` to itself, then `g` acts on `p_* F` as the identity. -/
theorem pushforwardAction_eq_id (hp : ∀ g y, p (ρ g y) = p y) (g : G)
    (hV : ∀ V : Opens Y, (Opens.map (actionHom ρ g)).obj V = V)
    (hg : ∀ V : Opens Y, (e.iso g).hom.app (op V) = F.obj.map (eqToHom (congrArg op (hV V)))) :
    e.pushforwardAction p hp g = 𝟙 _ := by
  ext U : 2
  rw [pushforwardAction_app, hg, ← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id, NatTrans.id_app]

/-- The unit of `G` acts on `p_* F` as the identity. -/
@[simp]
theorem pushforwardAction_one (hp : ∀ g y, p (ρ g y) = p y) :
    e.pushforwardAction p hp 1 = 𝟙 _ :=
  e.pushforwardAction_eq_id p hp 1 (map_actionHom_one_obj ρ) e.iso_one_hom_app

/-- The action on `p_* F` is a left action: `g * h` acts as `h` followed by `g`. -/
theorem pushforwardAction_mul (hp : ∀ g y, p (ρ g y) = p y) (g h : G) :
    e.pushforwardAction p hp (g * h) =
      e.pushforwardAction p hp h ≫ e.pushforwardAction p hp g := by
  ext U : 2
  rw [NatTrans.comp_app, pushforwardAction_app, pushforwardAction_app, pushforwardAction_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.cancel_iso_hom_left]
  rw [iso_mul_hom_app, Category.assoc, ← (e.iso h).hom.naturality_assoc,
    Presheaf.pushforward_obj_map, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  exact congrArg (· ≫ _) (congrArg F.obj.map (Subsingleton.elim _ _))

/-- The translate by the unit of `G` is the identity. -/
@[simp]
theorem translate_one (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) :
    e.translate p hp 1 U = LinearMap.id := by
  ext s
  rw [← (Sheaf.pushforwardObjObjIso p F U).inv_hom_id_apply s,
    ← pushforwardObjObjIso_hom_pushforwardAction_app_apply, pushforwardAction_one,
    NatTrans.id_app, LinearMap.id_apply, ConcreteCategory.id_apply]

/-- Translating by `g * h` is translating by `h`, then by `g`. -/
theorem translate_mul (hp : ∀ g y, p (ρ g y) = p y) (g h : G) (U : Opens X) :
    e.translate p hp (g * h) U = e.translate p hp g U ∘ₗ e.translate p hp h U := by
  ext s
  rw [LinearMap.comp_apply, ← (Sheaf.pushforwardObjObjIso p F U).inv_hom_id_apply s,
    ← pushforwardObjObjIso_hom_pushforwardAction_app_apply,
    ← pushforwardObjObjIso_hom_pushforwardAction_app_apply,
    ← pushforwardObjObjIso_hom_pushforwardAction_app_apply, pushforwardAction_mul,
    NatTrans.comp_app, ConcreteCategory.comp_apply]

/-- The translates of the sections of `F` over `p⁻¹ U`, as a representation of `G`: `g` acts by
`translate p hp g U`. -/
def translateRep (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) :
    Representation k G (F.obj.obj (op ((Opens.map p).obj U))) where
  toFun g := e.translate p hp g U
  map_one' := e.translate_one p hp U
  map_mul' g h := e.translate_mul p hp g h U

@[simp]
theorem translateRep_apply (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) (g : G) :
    e.translateRep p hp U g = e.translate p hp g U :=
  (rfl)

/-- The action commutes with pushing forward further: for continuous maps `f : X ⟶ Z` and
`q : Y ⟶ Z` with `p ≫ f = q`, the identification `TopCat.Sheaf.pushforwardCompIsoOfEq` of
`f_* p_* F` with `q_* F` takes the pushforward along `f` of the action of `g` on `p_* F` to the
action of `g` on `q_* F`. -/
theorem pushforward_map_pushforwardAction_comp_pushforwardCompIsoOfEq_hom_app
    (hp : ∀ g y, p (ρ g y) = p y) {Z : TopCat.{u}} {f : X ⟶ Z} {q : Y ⟶ Z}
    (hpq : p ≫ f = q) (g : G) :
    (Sheaf.pushforward _ f).map (ObjectProperty.homMk (e.pushforwardAction p hp g)) ≫
        (Sheaf.pushforwardCompIsoOfEq _ hpq).hom.app F =
      (Sheaf.pushforwardCompIsoOfEq _ hpq).hom.app F ≫
        ObjectProperty.homMk (e.pushforwardAction q (hpq ▸ comp_apply_eq_of_apply_eq hp f) g) := by
  ext ⟨W⟩ : 3
  rw [← cancel_mono (Sheaf.pushforwardObjObjIso q F W).hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc,
    Sheaf.pushforwardCompIsoOfEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom,
    Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc, ObjectProperty.homMk_hom,
    ObjectProperty.homMk_hom, pushforwardAction_app, pushforwardAction_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Sheaf.pushforwardCompIsoOfEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom_assoc]
  rw [← (e.iso g).hom.naturality, Presheaf.pushforward_obj_map, ← F.obj.map_comp_assoc,
    ← F.obj.map_comp_assoc]
  -- two restrictions of `F` between the same opens agree
  exact congrArg (_ ≫ _ ≫ F.obj.map · ≫ _) (Subsingleton.elim _ _)

/-- The action of `G` on the sheaf `p_* F`, as a monoid hom to its endomorphisms. Through
`CategoryTheory.SingleObj.functor`, it is a functor `SingleObj G ⥤ X.Sheaf (ModuleCat k)`. -/
def pushforwardActionHom (hp : ∀ g y, p (ρ g y) = p y) :
    G →* End ((Sheaf.pushforward _ p).obj F) where
  toFun g := .of (ObjectProperty.homMk (e.pushforwardAction p hp g))
  map_one' := by
    ext1
    exact ObjectProperty.hom_ext _ (e.pushforwardAction_one p hp)
  map_mul' g h := by
    ext1
    exact ObjectProperty.hom_ext _ (e.pushforwardAction_mul p hp g h)

theorem pushforwardActionHom_apply_asHom_hom (hp : ∀ g y, p (ρ g y) = p y) (g : G) :
    (e.pushforwardActionHom p hp g).asHom.hom = e.pushforwardAction p hp g :=
  (rfl)

/-- The endomorphism by which `g` acts on `p_* F`, read in the category of sheaves, is the
morphism of sheaves with underlying morphism `pushforwardAction p hp g`. -/
@[simp]
theorem pushforwardActionHom_apply_asHom (hp : ∀ g y, p (ρ g y) = p y) (g : G) :
    (e.pushforwardActionHom p hp g).asHom = ObjectProperty.homMk (e.pushforwardAction p hp g) :=
  (rfl)

/-- The sheaf on `X` of the `G`-invariant sections of the pushforward `p_* F` of a
`G`-equivariant sheaf `F` along a map `p` with `p ∘ ρ g = p` for all `g`: its sections over `U`
are identified with the sections of `F` over `p⁻¹ U` that every `g` fixes
(`invariantPushforwardObjEquiv`, `mem_invariantSubmodule_iff`), and its restriction maps are
those of `F` (`coe_invariantPushforwardObjEquiv_map_apply`). -/
@[expose] def invariantPushforward (hp : ∀ g y, p (ρ g y) = p y) : X.Sheaf (ModuleCat.{u} k) :=
  ((Sheaf.pushforward _ p).obj F).fixedPoints (e.pushforwardAction p hp)

theorem invariantPushforward_def (hp : ∀ g y, p (ρ g y) = p y) :
    e.invariantPushforward p hp =
      ((Sheaf.pushforward _ p).obj F).fixedPoints (e.pushforwardAction p hp) := (rfl)

/-- The inclusion of the sheaf of invariant sections into `p_* F`. -/
def invariantPushforwardι (hp : ∀ g y, p (ρ g y) = p y) :
    e.invariantPushforward p hp ⟶ (Sheaf.pushforward _ p).obj F :=
  Sheaf.fixedPointsι _ _

theorem invariantPushforwardι_def (hp : ∀ g y, p (ρ g y) = p y) :
    e.invariantPushforwardι p hp = eqToHom (e.invariantPushforward_def p hp) ≫
      Sheaf.fixedPointsι ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp) :=
  (Category.id_comp _).symm

/-- Every `g` fixes the invariant sections. -/
theorem invariantPushforwardι_hom_comp (hp : ∀ g y, p (ρ g y) = p y) (g : G) :
    (e.invariantPushforwardι p hp).hom ≫ e.pushforwardAction p hp g =
      (e.invariantPushforwardι p hp).hom :=
  Sheaf.fixedPointsι_hom_comp _ _ g

/-- The inclusion of the sheaf of invariant sections into `p_* F` is a monomorphism. -/
instance mono_invariantPushforwardι (hp : ∀ g y, p (ρ g y) = p y) :
    Mono (e.invariantPushforwardι p hp) :=
  Sheaf.mono_fixedPointsι ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp)

/-- The cone over the action of `G` on `p_* F` whose point is the sheaf of invariant sections
and whose legs are its inclusion into `p_* F`: the cone `TopCat.Sheaf.fixedPointsCone` of the
action, with its point written as `invariantPushforward`. It is `implicit_reducible`, as
`CategoryTheory.SingleObj.functor` is, so that its point and its legs unify with
`invariantPushforward` and `invariantPushforwardι` in the lemmas of Mathlib about limit cones. -/
@[expose, simps, implicit_reducible]
def invariantPushforwardCone (hp : ∀ g y, p (ρ g y) = p y) :
    Limits.Cone (SingleObj.functor (e.pushforwardActionHom p hp)) where
  pt := e.invariantPushforward p hp
  π := SingleObj.natTrans (e.invariantPushforwardι p hp) fun g ↦ by
    ext1
    simp only [Functor.const_obj_map, SingleObj.functor_map,
      ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.id_hom, pushforwardActionHom_apply_asHom_hom]
    -- `simp` leaves an identity and a composite of the presheaf category, which
    -- `Category.id_comp` and `invariantPushforwardι_hom_comp` see through
    exact (Category.id_comp _).trans (e.invariantPushforwardι_hom_comp p hp g).symm

/-- The sheaf of invariant sections of `p_* F`, with its inclusion, is a limit of the action of
`G` on `p_* F`. -/
def isLimitInvariantPushforwardCone (hp : ∀ g y, p (ρ g y) = p y) :
    Limits.IsLimit (e.invariantPushforwardCone p hp) :=
  -- `invariantPushforwardCone` is `TopCat.Sheaf.fixedPointsCone` of the action, with its point
  -- and its legs unfolded
  Sheaf.isLimitFixedPointsCone _

/-- The lift of a cone `s` to the sheaf of invariant sections, followed by the inclusion into
`p_* F`, is the leg of `s`. -/
@[reassoc (attr := simp)]
theorem isLimitInvariantPushforwardCone_lift_comp_invariantPushforwardι
    (hp : ∀ g y, p (ρ g y) = p y)
    (s : Limits.Cone (SingleObj.functor (e.pushforwardActionHom p hp))) :
    (e.isLimitInvariantPushforwardCone p hp).lift s ≫ e.invariantPushforwardι p hp =
      s.π.app (SingleObj.star G) :=
  (e.isLimitInvariantPushforwardCone p hp).fac s _

/-- The restriction maps of the sheaf of invariant sections are those of `F`: included into
`p_* F` and read through `TopCat.Sheaf.pushforwardObjObjIso` as sections of `F`, the restriction
of an invariant section along `V ⊆ U` is its restriction along `p⁻¹ V ⊆ p⁻¹ U`. -/
theorem pushforwardObjObjIso_hom_invariantPushforwardι_hom_app_map
    (hp : ∀ g y, p (ρ g y) = p y) {U V : Opens X} (f : op U ⟶ op V)
    (s : (e.invariantPushforward p hp).obj.obj (op U)) :
    (Sheaf.pushforwardObjObjIso p F V).hom ((e.invariantPushforwardι p hp).hom.app (op V)
        ((e.invariantPushforward p hp).obj.map f s)) =
      F.obj.map ((Opens.map p).op.map f) ((Sheaf.pushforwardObjObjIso p F U).hom
        ((e.invariantPushforwardι p hp).hom.app (op U) s)) := by
  rw [NatTrans.naturality_apply, ← ConcreteCategory.comp_apply,
    Sheaf.pushforwardObjObjIso_hom_naturality, ConcreteCategory.comp_apply]

/-- The sections of `F` over `p⁻¹ U` that every `g` fixes (`mem_invariantSubmodule_iff`), as a
submodule: the image, under the identification `TopCat.Sheaf.pushforwardObjObjIso` of the sections
of `p_* F` over `U` with those of `F` over `p⁻¹ U`, of the sections of `p_* F` that every `g`
fixes. They are the sections of the sheaf of invariant sections over `U`
(`invariantPushforwardObjEquiv`). -/
def invariantSubmodule (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) :
    Submodule k (F.obj.obj (op ((Opens.map p).obj U))) :=
  (Sheaf.fixedPointsSubmodule ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp) U).map
    ((Sheaf.pushforwardObjObjIso p F U).toLinearEquiv : _ →ₗ[k] _)

theorem invariantSubmodule_def (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) :
    e.invariantSubmodule p hp U =
      (Sheaf.fixedPointsSubmodule ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp) U).map
        ((Sheaf.pushforwardObjObjIso p F U).toLinearEquiv : _ →ₗ[k] _) :=
  (rfl)

/-- A section `s` of `F` over `p⁻¹ U` lies in `invariantSubmodule`, that is, is an invariant
section over `U`, if and only if every `g` fixes it: its translate by `g` is `s`. -/
theorem mem_invariantSubmodule_iff (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X)
    (s : F.obj.obj (op ((Opens.map p).obj U))) :
    s ∈ e.invariantSubmodule p hp U ↔ ∀ g, e.translate p hp g U s = s := by
  rw [invariantSubmodule_def, Submodule.mem_map_equiv, Iso.toLinearEquiv_symm,
    Iso.toLinearEquiv_apply, Iso.symm_hom]
  refine Sheaf.mem_fixedPointsSubmodule_iff.trans (forall_congr' fun g ↦ ?_)
  have hinj := (ConcreteCategory.bijective_of_isIso (Sheaf.pushforwardObjObjIso p F U).hom).1
  rw [← hinj.eq_iff, pushforwardObjObjIso_hom_pushforwardAction_app_apply, Iso.inv_hom_id_apply]

/-- A section `s` of `F` over `p⁻¹ U` is invariant if and only if, for every `g`, the inverse of
the isomorphism of `g` maps it to its restriction to `ρ(g)⁻¹ (p⁻¹ U) = p⁻¹ U`. -/
theorem mem_invariantSubmodule_iff_iso_inv (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X)
    (s : F.obj.obj (op ((Opens.map p).obj U))) :
    s ∈ e.invariantSubmodule p hp U ↔
      ∀ g, (e.iso g).inv.app (op ((Opens.map p).obj U)) s =
        F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) s := by
  rw [mem_invariantSubmodule_iff]
  refine forall_congr' fun g ↦ ?_
  rw [translate_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · conv_lhs => rw [← h]
    exact ((e.iso g).app _).hom_inv_id_apply _
  · rw [← h]
    exact ((e.iso g).app _).inv_hom_id_apply _

/-- The sections of the sheaf of invariant sections over `U` are the elements of
`invariantSubmodule`: the sections of `F` over `p⁻¹ U` that every `g` fixes. A section goes to
its image under the inclusion into `p_* F`, read as a section of `F` through
`TopCat.Sheaf.pushforwardObjObjIso` (`coe_invariantPushforwardObjEquiv_apply`). -/
def invariantPushforwardObjEquiv (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) :
    (e.invariantPushforward p hp).obj.obj (op U) ≃ₗ[k] e.invariantSubmodule p hp U :=
  (Sheaf.fixedPointsObjEquiv _ _ U).trans
    ((Sheaf.pushforwardObjObjIso p F U).toLinearEquiv.submoduleMap _)

/-- Read in `invariantSubmodule`, an invariant section over `U` is its image under the inclusion
into `p_* F`, read as a section of `F` over `p⁻¹ U`. -/
theorem coe_invariantPushforwardObjEquiv_apply (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X)
    (s : (e.invariantPushforward p hp).obj.obj (op U)) :
    ((e.invariantPushforwardObjEquiv p hp U) s : F.obj.obj (op ((Opens.map p).obj U))) =
      (Sheaf.pushforwardObjObjIso p F U).hom ((e.invariantPushforwardι p hp).hom.app (op U) s) :=
  -- `invariantPushforwardObjEquiv` is `fixedPointsObjEquiv` followed by the map that
  -- `pushforwardObjObjIso` induces on submodules, and `invariantPushforwardι` is `fixedPointsι`
  congrArg (Sheaf.pushforwardObjObjIso p F U).hom (Sheaf.coe_fixedPointsObjEquiv_apply _ _ U s)

/-- The inclusion into `p_* F` of the invariant section that an element `s` of
`invariantSubmodule` defines is `s`, read as a section of `F` over `p⁻¹ U`. -/
theorem
    pushforwardObjObjIso_hom_invariantPushforwardι_hom_app_invariantPushforwardObjEquiv_symm_apply
    (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) (s : e.invariantSubmodule p hp U) :
    (Sheaf.pushforwardObjObjIso p F U).hom ((e.invariantPushforwardι p hp).hom.app (op U)
      ((e.invariantPushforwardObjEquiv p hp U).symm s)) = s := by
  rw [← coe_invariantPushforwardObjEquiv_apply, LinearEquiv.apply_symm_apply]

/-- An invariant section is determined by its image in `p_* F`. -/
theorem invariantPushforwardι_hom_app_injective (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) :
    Function.Injective ((e.invariantPushforwardι p hp).hom.app (op U)) :=
  Sheaf.fixedPointsι_hom_app_injective _ _ U

/-- The restriction maps of the sheaf of invariant sections are those of `F`: read in
`invariantSubmodule`, the restriction of an invariant section along `V ⊆ U` is its restriction
along `p⁻¹ V ⊆ p⁻¹ U`. -/
@[simp]
theorem coe_invariantPushforwardObjEquiv_map_apply (hp : ∀ g y, p (ρ g y) = p y)
    {U V : Opens X} (f : op U ⟶ op V) (s : (e.invariantPushforward p hp).obj.obj (op U)) :
    ((e.invariantPushforwardObjEquiv p hp V) ((e.invariantPushforward p hp).obj.map f s) :
        F.obj.obj (op ((Opens.map p).obj V))) =
      F.obj.map ((Opens.map p).op.map f)
        ((e.invariantPushforwardObjEquiv p hp U) s : F.obj.obj (op ((Opens.map p).obj U))) := by
  rw [coe_invariantPushforwardObjEquiv_apply, coe_invariantPushforwardObjEquiv_apply,
    pushforwardObjObjIso_hom_invariantPushforwardι_hom_app_map]

/-- The invariant sections are stable under the restriction maps of `F`. -/
theorem map_mem_invariantSubmodule (hp : ∀ g y, p (ρ g y) = p y) {U V : Opens X}
    (f : op U ⟶ op V) {s : F.obj.obj (op ((Opens.map p).obj U))}
    (hs : s ∈ e.invariantSubmodule p hp U) :
    F.obj.map ((Opens.map p).op.map f) s ∈ e.invariantSubmodule p hp V := by
  have := e.coe_invariantPushforwardObjEquiv_map_apply p hp f
    ((e.invariantPushforwardObjEquiv p hp U).symm ⟨s, hs⟩)
  rw [LinearEquiv.apply_symm_apply] at this
  exact this ▸ Subtype.property _

/-- An invariant section of `p_* F` over `U`, read as a section `d` of `F` over `p⁻¹ U`, that
vanishes on an open `N` also vanishes on every open `M` with `ρ(g)⁻¹ M ⊆ N` for some `g`:
`d` is its own image under the isomorphism of `g`, which maps the restriction of `d` to
`ρ(g)⁻¹ M` to that to `M`. -/
theorem map_eq_zero_of_mem_invariantSubmodule (hp : ∀ g y, p (ρ g y) = p y) {U : Opens X}
    {d : F.obj.obj (op ((Opens.map p).obj U))} (hd : d ∈ e.invariantSubmodule p hp U)
    {N M : Opens Y} (hN : N ≤ (Opens.map p).obj U) (h0 : F.obj.map (homOfLE hN).op d = 0)
    (hM : M ≤ (Opens.map p).obj U) (g : G) (hMN : (Opens.map (actionHom ρ g)).obj M ≤ N) :
    F.obj.map (homOfLE hM).op d = 0 := by
  rw [← (e.mem_invariantSubmodule_iff p hp U d).1 hd g]
  exact e.map_translate_eq_zero p hp g hN hM hMN d h0

/-- The restriction maps of the sheaf of invariant sections are those of `F`: the restriction of
the invariant section that an element `s` of `invariantSubmodule` defines is the one that the
restriction of `s` along `p⁻¹ V ⊆ p⁻¹ U` defines. -/
@[simp]
theorem invariantPushforward_map_invariantPushforwardObjEquiv_symm_apply
    (hp : ∀ g y, p (ρ g y) = p y) {U V : Opens X} (f : op U ⟶ op V)
    (s : e.invariantSubmodule p hp U) :
    (e.invariantPushforward p hp).obj.map f ((e.invariantPushforwardObjEquiv p hp U).symm s) =
      (e.invariantPushforwardObjEquiv p hp V).symm
        ⟨F.obj.map ((Opens.map p).op.map f) (s : F.obj.obj (op ((Opens.map p).obj U))),
          e.map_mem_invariantSubmodule p hp f s.property⟩ := by
  apply (e.invariantPushforwardObjEquiv p hp V).injective
  rw [LinearEquiv.apply_symm_apply]
  ext1
  rw [coe_invariantPushforwardObjEquiv_map_apply, LinearEquiv.apply_symm_apply]

/-- For equal maps `p₁ = p₂`, the sheaves of invariant sections of the pushforwards of `F` along
them are isomorphic, by `eqToIso`. On sections it restricts along `p₂⁻¹ U = p₁⁻¹ U`
(`coe_invariantPushforwardObjEquiv_invariantPushforwardIsoOfEq_hom_app_apply`). -/
def invariantPushforwardIsoOfEq {p₁ p₂ : Y ⟶ X} (hp₁ : ∀ g y, p₁ (ρ g y) = p₁ y)
    (hp₂ : ∀ g y, p₂ (ρ g y) = p₂ y) (h : p₁ = p₂) :
    e.invariantPushforward p₁ hp₁ ≅ e.invariantPushforward p₂ hp₂ :=
  eqToIso (by subst h; rfl)

theorem invariantPushforwardIsoOfEq_def {p₁ p₂ : Y ⟶ X} (hp₁ : ∀ g y, p₁ (ρ g y) = p₁ y)
    (hp₂ : ∀ g y, p₂ (ρ g y) = p₂ y) (h : p₁ = p₂) :
    e.invariantPushforwardIsoOfEq hp₁ hp₂ h = eqToIso (by subst h; rfl) :=
  (rfl)

/-- The inverse of `invariantPushforwardIsoOfEq` for `p₁ = p₂` is the isomorphism for
`p₂ = p₁`. -/
@[simp]
theorem invariantPushforwardIsoOfEq_symm {p₁ p₂ : Y ⟶ X} (hp₁ : ∀ g y, p₁ (ρ g y) = p₁ y)
    (hp₂ : ∀ g y, p₂ (ρ g y) = p₂ y) (h : p₁ = p₂) :
    (e.invariantPushforwardIsoOfEq hp₁ hp₂ h).symm =
      e.invariantPushforwardIsoOfEq hp₂ hp₁ h.symm := by
  subst h
  simp [invariantPushforwardIsoOfEq_def]

/-- The inverse of `invariantPushforwardIsoOfEq` for `p₁ = p₂` is the forward morphism of the
isomorphism for `p₂ = p₁`. -/
@[simp]
theorem invariantPushforwardIsoOfEq_inv {p₁ p₂ : Y ⟶ X} (hp₁ : ∀ g y, p₁ (ρ g y) = p₁ y)
    (hp₂ : ∀ g y, p₂ (ρ g y) = p₂ y) (h : p₁ = p₂) :
    (e.invariantPushforwardIsoOfEq hp₁ hp₂ h).inv =
      (e.invariantPushforwardIsoOfEq hp₂ hp₁ h.symm).hom := by
  subst h
  simp [invariantPushforwardIsoOfEq_def]

/-- For the equality `rfl : p = p`, `invariantPushforwardIsoOfEq` is the identity isomorphism. -/
@[simp]
theorem invariantPushforwardIsoOfEq_refl (hp : ∀ g y, p (ρ g y) = p y) :
    e.invariantPushforwardIsoOfEq hp hp rfl = Iso.refl _ := by
  simp [invariantPushforwardIsoOfEq_def]

/-- Composing `invariantPushforwardIsoOfEq` for `p₁ = p₂` with the isomorphism for `p₂ = p₃`
gives the isomorphism for `p₁ = p₃`. -/
@[reassoc (attr := simp)]
theorem invariantPushforwardIsoOfEq_hom_comp_hom {p₁ p₂ p₃ : Y ⟶ X}
    (hp₁ : ∀ g y, p₁ (ρ g y) = p₁ y) (hp₂ : ∀ g y, p₂ (ρ g y) = p₂ y)
    (hp₃ : ∀ g y, p₃ (ρ g y) = p₃ y) (h : p₁ = p₂) (h' : p₂ = p₃) :
    (e.invariantPushforwardIsoOfEq hp₁ hp₂ h).hom ≫ (e.invariantPushforwardIsoOfEq hp₂ hp₃ h').hom =
      (e.invariantPushforwardIsoOfEq hp₁ hp₃ (h.trans h')).hom := by
  subst h h'
  simp

/-- Read in `invariantSubmodule`, the isomorphism `invariantPushforwardIsoOfEq` for `p₁ = p₂` maps
an invariant section over `U` to the same section of `F`, restricted along the equality
`p₂⁻¹ U = p₁⁻¹ U`. -/
@[simp]
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardIsoOfEq_hom_app_apply
    {p₁ p₂ : Y ⟶ X} (hp₁ : ∀ g y, p₁ (ρ g y) = p₁ y) (hp₂ : ∀ g y, p₂ (ρ g y) = p₂ y)
    (h : p₁ = p₂) (U : Opens X) (s : (e.invariantPushforward p₁ hp₁).obj.obj (op U)) :
    ((e.invariantPushforwardObjEquiv p₂ hp₂ U)
        ((e.invariantPushforwardIsoOfEq hp₁ hp₂ h).hom.hom.app (op U) s) :
        F.obj.obj (op ((Opens.map p₂).obj U))) =
      F.obj.map (eqToHom (by rw [h]))
        ((e.invariantPushforwardObjEquiv p₁ hp₁ U) s : F.obj.obj (op ((Opens.map p₁).obj U))) := by
  subst h
  simp

/-- For the trivial action and its trivial equivariant structure, the sheaf of invariant sections
of `p_* F` is `p_* F` itself. -/
def invariantPushforwardTrivialIso (hρ : ∀ g, ρ g = 1) :
    (trivial ρ F hρ).invariantPushforward p (fun g y ↦ by simp [hρ g]) ≅
      (Sheaf.pushforward _ p).obj F :=
  Sheaf.fixedPointsIsoSelf _ _ fun g ↦
    (trivial ρ F hρ).pushforwardAction_eq_id p _ g (map_actionHom_obj_of_eq_one ρ (hρ g))
      (trivial_iso_hom_app hρ g)

section PushforwardIso

variable {Z : TopCat.{u}} {f : X ⟶ Z} {q : Y ⟶ Z}

/-- For a `G`-invariant map `p : Y ⟶ X` and continuous maps `f : X ⟶ Z` and `q : Y ⟶ Z` with
`p ≫ f = q`, so that `q` is `G`-invariant too (`TopCat.comp_apply_eq_of_apply_eq`), the
pushforward along `f` of the sheaf of invariant sections of `p_* F` is the sheaf of invariant
sections of `q_* F`, since pushforward preserves limits
(`TopCat.Sheaf.preservesLimitsOfShape_pushforward`). On sections over an open `D` of `Z`, it
restricts along `p⁻¹ (f⁻¹ D) = q⁻¹ D`
(`coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIso_hom_app_apply`). -/
noncomputable def invariantPushforwardPushforwardIso (hp : ∀ g y, p (ρ g y) = p y)
    (hpq : p ≫ f = q) :
    (Sheaf.pushforward _ f).obj (e.invariantPushforward p hp) ≅
      e.invariantPushforward q (hpq ▸ comp_apply_eq_of_apply_eq hp f) :=
  Limits.IsLimit.conePointsIsoOfNatIso
    (Limits.isLimitOfPreserves (Sheaf.pushforward _ f) (e.isLimitInvariantPushforwardCone p hp))
    (e.isLimitInvariantPushforwardCone q (hpq ▸ comp_apply_eq_of_apply_eq hp f))
    (NatIso.ofComponents (fun _ ↦ (Sheaf.pushforwardCompIsoOfEq _ hpq).app F) fun g ↦ by
      simp only [Functor.comp_map, SingleObj.functor_map, pushforwardActionHom_apply_asHom]
      exact e.pushforward_map_pushforwardAction_comp_pushforwardCompIsoOfEq_hom_app p hp hpq g)

theorem invariantPushforwardPushforwardIso_def (hp : ∀ g y, p (ρ g y) = p y)
    (hpq : p ≫ f = q) :
    e.invariantPushforwardPushforwardIso p hp hpq =
      Limits.IsLimit.conePointsIsoOfNatIso
        (Limits.isLimitOfPreserves (Sheaf.pushforward _ f)
          (e.isLimitInvariantPushforwardCone p hp))
        (e.isLimitInvariantPushforwardCone q (hpq ▸ comp_apply_eq_of_apply_eq hp f))
        (NatIso.ofComponents (fun _ ↦ (Sheaf.pushforwardCompIsoOfEq _ hpq).app F) fun g ↦ by
          simp only [Functor.comp_map, SingleObj.functor_map, pushforwardActionHom_apply_asHom]
          exact
            e.pushforward_map_pushforwardAction_comp_pushforwardCompIsoOfEq_hom_app p hp hpq g) :=
  (rfl)

/-- The isomorphism `invariantPushforwardPushforwardIso`, followed by the inclusion of the
invariant sections into `q_* F`, is the pushforward along `f` of the inclusion into `p_* F`,
followed by the identification `TopCat.Sheaf.pushforwardCompIsoOfEq` of `f_* p_* F` with
`q_* F`. -/
@[reassoc]
theorem invariantPushforwardPushforwardIso_hom_comp_invariantPushforwardι
    (hp : ∀ g y, p (ρ g y) = p y) (hpq : p ≫ f = q) :
    (e.invariantPushforwardPushforwardIso p hp hpq).hom ≫
        e.invariantPushforwardι q (hpq ▸ comp_apply_eq_of_apply_eq hp f) =
      (Sheaf.pushforward _ f).map (e.invariantPushforwardι p hp) ≫
        (Sheaf.pushforwardCompIsoOfEq _ hpq).hom.app F :=
  Limits.IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ (SingleObj.star G)

/-- On sections over an open `D` of `Z`, read through `invariantPushforwardObjEquiv` on both
sides, `invariantPushforwardPushforwardIso` takes an invariant section of `F` over `p⁻¹ (f⁻¹ D)`,
read as a section over `D` of the pushforward along `f` through
`TopCat.Sheaf.pushforwardObjObjIso`, to its restriction along the equality of that open with
`q⁻¹ D`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIso_hom_app_apply
    (hp : ∀ g y, p (ρ g y) = p y) (hpq : p ≫ f = q)
    (D : Opens Z) (s : (e.invariantPushforward p hp).obj.obj (op ((Opens.map f).obj D))) :
    (e.invariantPushforwardObjEquiv q (hpq ▸ comp_apply_eq_of_apply_eq hp f) D
        ((e.invariantPushforwardPushforwardIso p hp hpq).hom.hom.app (op D)
          ((Sheaf.pushforwardObjObjIso f (e.invariantPushforward p hp) D).inv s)) :
        F.obj.obj (op ((Opens.map q).obj D))) =
      F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, hpq]))
        (e.invariantPushforwardObjEquiv p hp ((Opens.map f).obj D) s :
          F.obj.obj (op ((Opens.map p).obj ((Opens.map f).obj D)))) := by
  have key := congrArg (fun φ ↦ φ.hom.app (op D) ≫ (Sheaf.pushforwardObjObjIso q F D).hom)
    (e.invariantPushforwardPushforwardIso_hom_comp_invariantPushforwardι p hp hpq)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    Sheaf.pushforwardCompIsoOfEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom,
    Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc] at key
  rw [← Iso.inv_comp_eq] at key
  rw [coe_invariantPushforwardObjEquiv_apply, coe_invariantPushforwardObjEquiv_apply]
  simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom key s

/-- On sections over an open `D` of `Z`, read through `invariantPushforwardObjEquiv` on both
sides, the inverse of `invariantPushforwardPushforwardIso` takes an invariant section of `F`
over `q⁻¹ D` to its restriction along the equality of that open with `p⁻¹ (f⁻¹ D)`, read as a
section over `D` of the pushforward along `f` through `TopCat.Sheaf.pushforwardObjObjIso`. -/
theorem coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIso_inv_app_apply
    (hp : ∀ g y, p (ρ g y) = p y) (hpq : p ≫ f = q)
    [Limits.PreservesLimitsOfShape (SingleObj G) (Sheaf.pushforward (ModuleCat.{u} k) f)]
    (D : Opens Z)
    (t : (e.invariantPushforward q (hpq ▸ comp_apply_eq_of_apply_eq hp f)).obj.obj (op D)) :
    (e.invariantPushforwardObjEquiv p hp ((Opens.map f).obj D)
        ((Sheaf.pushforwardObjObjIso f (e.invariantPushforward p hp) D).hom
          ((e.invariantPushforwardPushforwardIso p hp hpq).inv.hom.app (op D) t)) :
        F.obj.obj (op ((Opens.map p).obj ((Opens.map f).obj D)))) =
      F.obj.map (eqToHom (by rw [← Opens.map_comp_obj, hpq]))
        (e.invariantPushforwardObjEquiv q (hpq ▸ comp_apply_eq_of_apply_eq hp f) D t :
          F.obj.obj (op ((Opens.map q).obj D))) := by
  have key := e.coe_invariantPushforwardObjEquiv_invariantPushforwardPushforwardIso_hom_app_apply
    p hp hpq D ((Sheaf.pushforwardObjObjIso f (e.invariantPushforward p hp) D).hom
      ((e.invariantPushforwardPushforwardIso p hp hpq).inv.hom.app (op D) t))
  rw [Iso.hom_inv_id_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ObjectProperty.isoInv_hom_id_hom, NatTrans.id_app, ConcreteCategory.id_apply] at key
  rw [key]
  simp

end PushforwardIso

end Invariants

section InvariantsZero

/-! The step below goes through germs, so it needs the coefficient ring in the universe of the
sheaf, where the forgetful functor of `ModuleCat` preserves filtered colimits. -/

variable {ρ} {k : Type u} [Ring k] {X : TopCat.{u}}
variable {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (p : Y ⟶ X)

/-- An invariant section of `p_* F` over `U`, read as a section `d` of `F` over `p⁻¹ U`, is zero
if it vanishes on an open `N` whose translates `ρ(g) N` cover `p⁻¹ U`. -/
theorem eq_zero_of_mem_invariantSubmodule (hp : ∀ g y, p (ρ g y) = p y) {U : Opens X}
    {d : F.obj.obj (op ((Opens.map p).obj U))} (hd : d ∈ e.invariantSubmodule p hp U)
    {N : Opens Y} (hN : N ≤ (Opens.map p).obj U) (h0 : F.obj.map (homOfLE hN).op d = 0)
    (hcov : ∀ z ∈ (Opens.map p).obj U, ∃ n ∈ N, ∃ g, ρ g n = z) : d = 0 := by
  refine Presheaf.section_ext _ _ _ 0 fun z hz ↦ ?_
  obtain ⟨n, hn, g, rfl⟩ := hcov z hz
  let M : Opens Y := ⟨ρ g '' N, (ρ g).isOpenMap _ N.isOpen⟩
  have hM : M ≤ (Opens.map p).obj U := by
    rintro _ ⟨m, hm, rfl⟩
    exact (Opens.mem_map.2 ((hp g m).symm ▸ hN hm : p (ρ g m) ∈ U))
  have hMN : (Opens.map (actionHom ρ g)).obj M ≤ N := by
    rintro m ⟨m', hm', h⟩
    exact (ρ g).injective h ▸ hm'
  rw [map_zero, ← Presheaf.germ_res_apply _ (homOfLE hM) _ ⟨n, hn, rfl⟩,
    e.map_eq_zero_of_mem_invariantSubmodule p hp hd hN h0 hM g hMN, map_zero]

end InvariantsZero

end EquivariantStructure

end SymplecticGeometry

end
