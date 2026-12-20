/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Sheaves.Functors
public import SymplecticGeometry.CategoryTheory.Sites.Whiskering
public import SymplecticGeometry.Topology.Homeomorph.RestrictAction
public import SymplecticGeometry.Topology.Sheaves.Stalks
public import SymplecticGeometry.Topology.Sheaves.Submodule
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import SymplecticGeometry.Topology.Sheaves.Presheaf

/-!
# Equivariant sheaves, invariant sections of a pushforward, pullbacks, and twists by a line

Let a monoid `G` act on a space `Y` by homeomorphisms, through a monoid hom
`ρ : G →* (Y ≃ₜ Y)`. A `G`-equivariant structure on a sheaf `F` on `Y` is a family of
isomorphisms `ρ(g)_* F ≅ F`, one for each `g : G`, such that the one of `1` is the comparison of
the pushforward along `ρ(1) = id` with `F`, and the one of `g * h` is the composite
`ρ(g h)_* F = ρ(g)_* ρ(h)_* F ≅ ρ(g)_* F ≅ F` of the pushforward of the one of `h` with the one of
`g`. On sections, the isomorphism of `g` maps `F(ρ(g)⁻¹ V)` to `F(V)`.

For a continuous map `p : Y → X` with `p ∘ ρ(g) = p` for all `g`, each `g` acts on the sections
`F(p⁻¹ U)` of the pushforward `p_* F`, since `ρ(g)⁻¹(p⁻¹ U) = p⁻¹ U`. The sections over `U` that
every `g` fixes form a sheaf of `k`-modules on `X`, the sheaf of invariant sections of `p_* F`.
It is a sheaf for a general reason: the sections of a sheaf of modules that a family of
endomorphisms of the sheaf fixes form a subsheaf, since being fixed can be checked locally.

For an action `σ` of `G` on a second space `X` and a continuous map `f : X → Y` with
`f ∘ σ(g) = ρ(g) ∘ f` for all `g`, the pullback `f^* F` of a `G`-equivariant sheaf is
`G`-equivariant. Since the sections of `f^* F` are not explicit, the action of `g` is built
through the adjunction `f^* ⊣ f_*`: the morphism `f^* F ⟶ σ(g)_* f^* F` is the transpose of
`F ≅ ρ(g)_* F ⟶ ρ(g)_* f_* f^* F = f_* σ(g)_* f^* F`, the isomorphism of `g` followed by the
pushforward of the unit. Two morphisms out of `f^* F` agree as soon as they agree after the
unit, which reduces the conditions on `1` and on products to the corresponding conditions for
`F`. For a group `G`, the morphism of `g⁻¹` gives the inverse. The case of the inclusion of a
subset `Z` that every `ρ g` maps into itself is the restriction of `F` to `Z`, with the
restricted action.

For a commutative ring `k`, a group `G`, and a `k`-module `L` on which `G` acts linearly, a
`G`-equivariant sheaf of `k`-modules `F` can be twisted by the dual of `L`: the sheaf `Hom(L, F)`,
whose sections over `V` are the linear maps `L → F(V)`, is a sheaf because `Hom(L, -)` is a right
adjoint, and `g` acts on it by `φ ↦ e_g ∘ φ ∘ g⁻¹`. For `L` finitely generated and projective it
is the tensor product of `F` with the dual of `L`, sectionwise, by Mathlib's `dualTensorHomEquiv`.

## Main declarations

* `TopCat.Sheaf.fixedPoints`: the subsheaf of the sections of a sheaf of modules that each of a
  family of endomorphisms fixes, cut out by the local family of submodules
  `TopCat.Sheaf.fixedPointsSubsheaf`, with its sections `TopCat.Sheaf.mem_fixedPointsSubmodule_iff`,
  its inclusion `TopCat.Sheaf.fixedPointsι`, and the factorization `TopCat.Sheaf.fixedPointsLift`
  through it of a morphism into the sheaf that each endomorphism fixes; for a family of identities
  it is the whole sheaf (`TopCat.Sheaf.fixedPointsIsoSelf`).
* `TopCat.Sheaf.isLimitFixedPointsCone`: for an action `J : SingleObj G ⥤ X.Sheaf (ModuleCat k)`
  of a monoid, the subsheaf of the sections that every `g` fixes, with its inclusion
  (`TopCat.Sheaf.fixedPointsCone`), is a limit of `J`: it is the sheaf of invariants of `J`.
* `SymplecticGeometry.EquivariantStructure`: a `G`-equivariant structure on a sheaf, with the
  components of its conditions (`EquivariantStructure.iso_one_hom_app`,
  `EquivariantStructure.iso_mul_hom_app`), and the structure `EquivariantStructure.trivial` of any
  sheaf for the trivial action.
* `SymplecticGeometry.EquivariantStructure.pushforwardAction`: the endomorphism of `p_* F` by
  which `g` acts. It is an action (`EquivariantStructure.pushforwardAction_one`,
  `EquivariantStructure.pushforwardAction_mul`), a monoid hom
  `EquivariantStructure.pushforwardActionHom` to the endomorphisms of `p_* F`, and so a functor
  `SingleObj G ⥤ X.Sheaf (ModuleCat k)` by `CategoryTheory.SingleObj.functor`.
* `SymplecticGeometry.EquivariantStructure.invariantPushforward`: the sheaf of invariant sections
  of `p_* F`, with its sections `EquivariantStructure.invariantSubmodule`
  (`EquivariantStructure.mem_invariantSubmodule_iff`) and its restriction maps
  (`EquivariantStructure.pushforwardObjObjIso_hom_invariantPushforwardι_hom_app_map`), both
  read through the identification `TopCat.Sheaf.pushforwardObjObjIso` of the sections of `p_* F`
  over `U` with those of `F` over `p⁻¹ U`. For the trivial action it is `p_* F`
  (`EquivariantStructure.invariantPushforwardTrivialIso`).
  The sheaf of invariant sections, with its inclusion `EquivariantStructure.invariantPushforwardι`
  (`EquivariantStructure.invariantPushforwardCone`), is a limit of the action of `G` on `p_* F`
  (`EquivariantStructure.isLimitInvariantPushforwardCone`), the form in which Tau Ceti's
  comparison `TauCeti.Topology.isIso_limit_post_sheafToPresheaf_comp_cechCohomology` of the Čech
  cohomology of invariants with the invariants of Čech cohomology applies to it.
* `SymplecticGeometry.EquivariantStructure.pullbackAction`: for a map `f` with
  `f ∘ σ(g) = ρ(g) ∘ f`, the morphism `f^* F ⟶ σ(g)_* f^* F` by which `g` acts on the pullback,
  characterized on the images of sections of `F` under the unit
  (`EquivariantStructure.pullbackPushforwardUnit_app_comp_pullbackAction_app`) and on germs
  (`EquivariantStructure.pullbackAction_hom_app_germ_stalkPullbackIso_hom`): there `g` acts
  through the equivariant structure of `F`.
* `SymplecticGeometry.EquivariantStructure.pullback`: for a group `G`, the equivariant structure
  of `f^* F`, whose isomorphism of `g` has inverse `pullbackAction`, read through
  `TopCat.Sheaf.pushforwardObjIso` (`EquivariantStructure.pullback_iso_inv`), and is the action
  of `g⁻¹` on sections
  (`EquivariantStructure.pullback_iso_hom_app`).
* `SymplecticGeometry.EquivariantStructure.restrict`: the restriction of an equivariant sheaf to
  a subset that each `ρ g` maps into itself, for the restricted action `TopCat.restrictAction`
  (`EquivariantStructure.restrict_def`), with its action on stalks
  (`EquivariantStructure.restrict_iso_inv_app_germ_stalkPullbackIso_hom`).
* `SymplecticGeometry.EquivariantStructure.twist`: the equivariant structure of the twist
  `Hom(L, F)` of an equivariant sheaf `F` by the dual of a module `L` with a linear action, with the
  action on sections (`EquivariantStructure.twist_iso_hom_app_apply`); for `L = k` with the trivial
  action, the identification `CategoryTheory.Sheaf.sheafComposeIhomUnitIso` of `Hom(k, F)` with
  `F` intertwines it with the structure of `F`
  (`EquivariantStructure.twist_trivial_iso_hom_app_comp`).

## Implementation notes

The sheaf `TopCat.Sheaf.fixedPoints`, its inclusion `TopCat.Sheaf.fixedPointsι` and the lift
`TopCat.Sheaf.fixedPointsLift` are those of the general construction
`TopCat.Sheaf.Submodule.toSheaf`, `TopCat.Sheaf.Submodule.ι` and `TopCat.Sheaf.Submodule.lift`
of `SymplecticGeometry/Topology/Sheaves/Submodule.lean`, applied to the fixed sections.
The cone `TopCat.Sheaf.fixedPointsCone` and its limit property `TopCat.Sheaf.isLimitFixedPointsCone`
adapt `ModuleCat.invariantsCone` and `ModuleCat.isLimitInvariantsCone` of Tau Ceti's
`TauCeti/Algebra/Category/ModuleCat/Invariants.lean` from modules to sheaves of modules, with the
same steps.

The sections of a sheaf pushforward `σ(g)_* f^* F` over `V` are those of `f^* F` over
`σ(g)⁻¹ V` only after unfolding `TopCat.Sheaf.pushforward`. So the components of `pullbackAction`
are composed with the identification `TopCat.Sheaf.pushforwardObjObjIso` in the statements about
them, and `pullbackIso` reads `pullbackAction` through `TopCat.Sheaf.pushforwardObjIso`; then
every statement and every goal of the proofs typechecks without unfolding. The morphisms of
sheaves between pushforwards that the proofs compare with `pullbackAction` are built from their
components in the same way.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016]: the virtual orientation sheaf
  of an implicit atlas is glued from sheaves of invariant sections of this kind, of orientation
  sheaves of the charts twisted by the dual orientation lines of the obstruction spaces.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u v

namespace TopCat.Sheaf

section Pushforward

variable {C : Type*} [Category* C] {X Y : TopCat.{u}}

/-- The sections of the pushforward `f_* F` of a sheaf over `U` are the sections of `F` over
`f⁻¹ U`. The two objects are equal by definition; the isomorphism names the identification, so
that statements that mix them typecheck without unfolding `TopCat.Sheaf.pushforward`. -/
def pushforwardObjObjIso (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    ((pushforward C f).obj F).obj.obj (op U) ≅ F.obj.obj (op ((Opens.map f).obj U)) :=
  Iso.refl _

/-- The underlying presheaf of the pushforward `f_* F` of a sheaf is the pushforward of the
underlying presheaf of `F`. The two are equal by definition; the isomorphism names the
identification, so that a morphism into the sheaf `f_* F` can be composed into a morphism of
presheaves into `f_* F.obj` without unfolding `TopCat.Sheaf.pushforward`. -/
def pushforwardObjIso (f : X ⟶ Y) (F : X.Sheaf C) :
    ((pushforward C f).obj F).obj ≅ (Presheaf.pushforward C f).obj F.obj :=
  Iso.refl _

/-- On sections over `U`, the identification `TopCat.Sheaf.pushforwardObjIso` is
`TopCat.Sheaf.pushforwardObjObjIso`. -/
theorem pushforwardObjIso_hom_app (f : X ⟶ Y) (F : X.Sheaf C) (U : Opens Y) :
    (pushforwardObjIso f F).hom.app (op U) = (pushforwardObjObjIso f F U).hom :=
  (rfl)

/-- The identification of the sections of `f_* F` over `U` with those of `F` over `f⁻¹ U` is
natural: it takes the restriction maps of `f_* F` to those of `F`. -/
@[reassoc]
theorem pushforwardObjObjIso_hom_naturality (f : X ⟶ Y) (F : X.Sheaf C) {U V : Opens Y}
    (i : op U ⟶ op V) :
    ((pushforward C f).obj F).obj.map i ≫ (pushforwardObjObjIso f F V).hom =
      (pushforwardObjObjIso f F U).hom ≫ F.obj.map ((Opens.map f).op.map i) := by
  simp [pushforwardObjObjIso]

/-- The identification `TopCat.Sheaf.pushforwardObjObjIso` is natural in the sheaf: it takes the
component over `U` of the pushforward of a morphism `α` to the component of `α` over `f⁻¹ U`. -/
@[reassoc]
theorem pushforward_map_hom_app_comp_pushforwardObjObjIso_hom (f : X ⟶ Y) {F F' : X.Sheaf C}
    (α : F ⟶ F') (U : Opens Y) :
    ((pushforward C f).map α).hom.app (op U) ≫ (pushforwardObjObjIso f F' U).hom =
      (pushforwardObjObjIso f F U).hom ≫ α.hom.app (op ((Opens.map f).obj U)) :=
  -- both sides are the component of `α` over `f⁻¹ U`, up to identities that hold only after
  -- unfolding the pushforward
  (Category.comp_id _).trans (Category.id_comp _).symm

end Pushforward

variable {k : Type v} [Ring k] {X : TopCat.{u}}

section FixedPoints

variable (F : X.Sheaf (ModuleCat.{u} k)) {ι : Type*} (φ : ι → (F.obj ⟶ F.obj))

/-- The sections of `F` over `U` that every endomorphism `φ i` fixes, as a submodule. -/
def fixedPointsSubmodule (U : Opens X) : _root_.Submodule k (F.obj.obj (op U)) :=
  ⨅ i, LinearMap.eqLocus ((φ i).app (op U)).hom LinearMap.id

variable {F φ} in
theorem mem_fixedPointsSubmodule_iff {U : Opens X} {s : F.obj.obj (op U)} :
    s ∈ fixedPointsSubmodule F φ U ↔ ∀ i, (φ i).app (op U) s = s := by
  simp [fixedPointsSubmodule]

variable {F φ} in
theorem map_mem_fixedPointsSubmodule {U V : Opens X} (f : op U ⟶ op V) {s : F.obj.obj (op U)}
    (hs : s ∈ fixedPointsSubmodule F φ U) : F.obj.map f s ∈ fixedPointsSubmodule F φ V := by
  rw [mem_fixedPointsSubmodule_iff] at hs ⊢
  intro i
  rw [NatTrans.naturality_apply, hs i]

/-- The sections of `F` that every endomorphism `φ i` fixes, as a family of submodules that is
stable under restriction and local: a section is fixed if it is fixed near each point. -/
def fixedPointsSubsheaf : F.Submodule where
  obj := fixedPointsSubmodule F φ
  map_mem f _ hs := map_mem_fixedPointsSubmodule f hs
  mem_of_locally_mem {U} s h := by
    choose V iV hxV hV using h
    rw [mem_fixedPointsSubmodule_iff]
    intro i
    refine eq_of_locally_eq' F (fun x : U ↦ V x.val x.property) _ (fun x ↦ iV x.val x.property)
      (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV x hx⟩) _ _ fun x ↦ ?_
    rw [← NatTrans.naturality_apply]
    exact (mem_fixedPointsSubmodule_iff.mp (hV x.val x.property)) i

@[simp]
theorem fixedPointsSubsheaf_obj (U : Opens X) :
    (fixedPointsSubsheaf F φ).obj U = fixedPointsSubmodule F φ U := (rfl)

/-- The subsheaf of the sections of a sheaf of modules `F` that every endomorphism `φ i` of `F`
fixes: its sections over `U` are the sections `s` of `F` over `U` with `φ i s = s` for all `i`
(`mem_fixedPointsSubmodule_iff`), and its restriction maps are those of `F`. -/
@[expose] def fixedPoints : X.Sheaf (ModuleCat.{u} k) :=
  (fixedPointsSubsheaf F φ).toSheaf

theorem fixedPoints_obj_obj (U : Opens X) :
    (fixedPoints F φ).obj.obj (op U) = ModuleCat.of k (fixedPointsSubmodule F φ U) := (rfl)

@[simp]
theorem fixedPoints_map_apply_coe {U V : Opens X} (f : op U ⟶ op V)
    (s : (fixedPoints F φ).obj.obj (op U)) :
    Subtype.val ((fixedPoints F φ).obj.map f s) = F.obj.map f (Subtype.val s) :=
  (rfl)

/-- The inclusion of the subsheaf of fixed sections into `F`. -/
def fixedPointsι : fixedPoints F φ ⟶ F :=
  (fixedPointsSubsheaf F φ).ι

@[simp]
theorem fixedPointsι_hom_app_apply (U : Opens X) (s : (fixedPoints F φ).obj.obj (op U)) :
    (fixedPointsι F φ).hom.app (op U) s = Subtype.val s :=
  Submodule.ι_hom_app_apply _ U s

/-- The inclusion of the subsheaf of fixed sections takes its values in the fixed sections. -/
theorem fixedPointsι_hom_app_apply_mem (U : Opens X) (s : (fixedPoints F φ).obj.obj (op U)) :
    (fixedPointsι F φ).hom.app (op U) s ∈ fixedPointsSubmodule F φ U :=
  Submodule.ι_hom_app_apply_mem _ U s

theorem fixedPointsι_hom_comp (i : ι) : (fixedPointsι F φ).hom ≫ φ i = (fixedPointsι F φ).hom := by
  ext U s
  rw [NatTrans.comp_app_apply]
  exact mem_fixedPointsSubmodule_iff.mp (fixedPointsι_hom_app_apply_mem F φ U.unop s) i

instance : Mono (fixedPointsι F φ) :=
  inferInstanceAs (Mono (fixedPointsSubsheaf F φ).ι)

variable {F φ} in
/-- A morphism `f : H ⟶ F` with `f ≫ φ i = f` for every `i` takes its values in the fixed
sections, so it factors through the subsheaf of fixed sections. -/
def fixedPointsLift {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F) (hf : ∀ i, f.hom ≫ φ i = f.hom) :
    H ⟶ fixedPoints F φ :=
  Submodule.lift (N := fixedPointsSubsheaf F φ) f fun U s ↦
    mem_fixedPointsSubmodule_iff.mpr fun i ↦ by rw [← NatTrans.comp_app_apply, hf i]

variable {F φ} in
@[simp]
theorem fixedPointsLift_hom_app_apply_coe {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F)
    (hf : ∀ i, f.hom ≫ φ i = f.hom) (U : Opens X) (s : H.obj.obj (op U)) :
    Subtype.val ((fixedPointsLift f hf).hom.app (op U) s) = f.hom.app (op U) s :=
  Submodule.lift_hom_app_apply_coe _ _ U s

variable {F φ} in
@[reassoc (attr := simp)]
theorem fixedPointsLift_comp_fixedPointsι {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F)
    (hf : ∀ i, f.hom ≫ φ i = f.hom) : fixedPointsLift f hf ≫ fixedPointsι F φ = f :=
  Submodule.lift_ι _ _

variable {F φ} in
/-- The factorization through the subsheaf of fixed sections is unique. -/
theorem fixedPointsLift_unique {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F)
    (hf : ∀ i, f.hom ≫ φ i = f.hom) (g : H ⟶ fixedPoints F φ) (hg : g ≫ fixedPointsι F φ = f) :
    g = fixedPointsLift f hf :=
  Submodule.lift_unique _ _ g hg

/-- If every `φ i` is the identity, every section is fixed, and the subsheaf of fixed sections is
`F` itself, by its inclusion. -/
def fixedPointsIsoSelf (h : ∀ i, φ i = 𝟙 F.obj) : fixedPoints F φ ≅ F where
  hom := fixedPointsι F φ
  inv := fixedPointsLift (𝟙 F) fun i ↦ by rw [h i, Category.comp_id]
  hom_inv_id := by
    rw [← cancel_mono (fixedPointsι F φ), Category.assoc, fixedPointsLift_comp_fixedPointsι,
      Category.comp_id, Category.id_comp]

@[simp]
theorem fixedPointsIsoSelf_hom (h : ∀ i, φ i = 𝟙 F.obj) :
    (fixedPointsIsoSelf F φ h).hom = fixedPointsι F φ := (rfl)

section SingleObj

variable {G : Type*} [Monoid G] (J : SingleObj G ⥤ X.Sheaf (ModuleCat.{u} k))

/-- For an action `J` of a monoid `G` on a sheaf of modules, the cone over `J` whose point is the
subsheaf of the sections that every element of `G` fixes, with its inclusion. It is
`implicit_reducible`, as `CategoryTheory.SingleObj.functor` is, so that its point unifies with
`fixedPoints` in the lemmas that `simps` and `reassoc` generate. -/
@[expose, simps, implicit_reducible]
def fixedPointsCone : Limits.Cone J where
  pt := fixedPoints (J.obj (SingleObj.star G)) fun g : G ↦ (J.map g).hom
  π := SingleObj.natTrans (fixedPointsι _ _) fun g ↦ by
    ext1
    simp [fixedPointsι_hom_comp]

/-- The subsheaf of the sections that every element of `G` fixes is the limit of the action
`J : SingleObj G ⥤ X.Sheaf (ModuleCat k)`: the invariants of the action. -/
def isLimitFixedPointsCone : Limits.IsLimit (fixedPointsCone J) where
  lift s := fixedPointsLift (s.π.app (SingleObj.star G)) fun g ↦ by
    rw [← ObjectProperty.FullSubcategory.comp_hom, s.w g]
  fac s _ := fixedPointsLift_comp_fixedPointsι _ _
  uniq s m hm := fixedPointsLift_unique _ _ m (hm (SingleObj.star G))

theorem isLimitFixedPointsCone_lift (s : Limits.Cone J) :
    (isLimitFixedPointsCone J).lift s =
      fixedPointsLift (H := s.pt) (s.π.app (SingleObj.star G)) fun g ↦ by
        rw [← ObjectProperty.FullSubcategory.comp_hom, s.w g] :=
  (rfl)

/-- The lift into the subsheaf of fixed sections, followed by its inclusion, is the leg of the
cone at the object of `SingleObj G`. -/
@[simp, reassoc]
theorem isLimitFixedPointsCone_lift_comp_fixedPointsι (s : Limits.Cone J) :
    (isLimitFixedPointsCone J).lift s ≫ fixedPointsι _ _ = s.π.app (SingleObj.star G) :=
  (isLimitFixedPointsCone J).fac s (SingleObj.star G)

end SingleObj

end FixedPoints

end TopCat.Sheaf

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

section Invariant

variable {ρ} {X : TopCat.{u}} (p : Y ⟶ X)

theorem actionHom_comp_eq (hp : ∀ g y, p (ρ g y) = p y) (g : G) : actionHom ρ g ≫ p = p := by
  ext y
  exact hp g y

/-- For `p` with `p ∘ ρ g = p`, the preimage under `ρ g` of the preimage `p⁻¹ U` is `p⁻¹ U`. -/
theorem map_actionHom_obj_map_obj (hp : ∀ g y, p (ρ g y) = p y) (g : G) (U : Opens X) :
    (Opens.map (actionHom ρ g)).obj ((Opens.map p).obj U) = (Opens.map p).obj U := by
  rw [← Opens.map_comp_obj, actionHom_comp_eq p hp g]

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

end General

section Invariants

variable {ρ} {k : Type v} [Ring k] {X : TopCat.{u}}
variable {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (p : Y ⟶ X)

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
  -- `pushforwardObjObjIso` and `Pushforward.comp` are identities, and the sides differ by
  -- `unop (op _)`; a term, since `pushforwardAction` unfolds only to a morphism of presheaves,
  -- whose sources and targets are those of the sheaf `p_* F` only after unfolding
  (congrArg (· ≫ _) (Presheaf.pushforwardEq_hom_app _ _ _)).trans rfl

/-- The unit of `G` acts on `p_* F` as the identity. -/
@[simp]
theorem pushforwardAction_one (hp : ∀ g y, p (ρ g y) = p y) :
    e.pushforwardAction p hp 1 = 𝟙 _ := by
  ext U : 2
  rw [pushforwardAction_app, iso_one_hom_app, ← Functor.map_comp_assoc, eqToHom_trans,
    eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id,
    NatTrans.id_app]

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

@[simp]
theorem pushforwardActionHom_apply_asHom_hom (hp : ∀ g y, p (ρ g y) = p y) (g : G) :
    (e.pushforwardActionHom p hp g).asHom.hom = e.pushforwardAction p hp g :=
  (rfl)

/-- The sheaf on `X` of the `G`-invariant sections of the pushforward `p_* F` of a
`G`-equivariant sheaf `F` along a map `p` with `p ∘ ρ g = p` for all `g`: its sections over `U`
are the sections of `F` over `p⁻¹ U` that every `g` fixes (`mem_invariantSubmodule_iff`), and
its restriction maps are those of `F`
(`pushforwardObjObjIso_hom_invariantPushforwardι_hom_app_map`). -/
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
instance (hp : ∀ g y, p (ρ g y) = p y) : Mono (e.invariantPushforwardι p hp) :=
  Sheaf.instMonoModuleCatFixedPointsι ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp)

/-- The cone over the action of `G` on `p_* F` whose point is the sheaf of invariant sections
and whose legs are its inclusion into `p_* F`. It is `implicit_reducible`, as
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
  -- the two cones have the same point and the same legs, by definition
  (Sheaf.isLimitFixedPointsCone _).ofIsoLimit
    (Limits.Cone.ext (Iso.refl _) fun _ ↦ (Category.id_comp _).symm)

/-- The lift of a cone `s` to the sheaf of invariant sections, followed by the inclusion into
`p_* F`, is the leg of `s`. -/
@[reassoc (attr := simp)]
theorem isLimitInvariantPushforwardCone_lift_comp_invariantPushforwardι
    (hp : ∀ g y, p (ρ g y) = p y)
    (s : Limits.Cone (SingleObj.functor (e.pushforwardActionHom p hp))) :
    (e.isLimitInvariantPushforwardCone p hp).lift s ≫ e.invariantPushforwardι p hp =
      s.π.app (SingleObj.star G) :=
  (e.isLimitInvariantPushforwardCone p hp).fac s _

/-- The sections of `p_* F` over `U` that every `g` fixes, as a submodule: the sections of the
sheaf of invariant sections over `U` (`invariantPushforward_obj_obj`). Read through
`TopCat.Sheaf.pushforwardObjObjIso`, they are the sections of `F` over `p⁻¹ U` that every `g`
fixes (`mem_invariantSubmodule_iff`). -/
def invariantSubmodule (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) :
    Submodule k (((Sheaf.pushforward _ p).obj F).obj.obj (op U)) :=
  Sheaf.fixedPointsSubmodule ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp) U

theorem invariantSubmodule_def (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) :
    e.invariantSubmodule p hp U =
      Sheaf.fixedPointsSubmodule ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp) U :=
  (rfl)

/-- The sections of the sheaf of invariant sections over `U` are the elements of
`invariantSubmodule`: the sections of `p_* F` over `U` that every `g` fixes. -/
theorem invariantPushforward_obj_obj (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) :
    (e.invariantPushforward p hp).obj.obj (op U) = ModuleCat.of k (e.invariantSubmodule p hp U) :=
  (rfl)

/-- A section `s` of `F` over `p⁻¹ U`, as a section of `p_* F` over `U`, lies in
`invariantSubmodule`, that is, is a section of the sheaf of invariant sections over `U`, if and
only if every `g` fixes it: identified with a section over `ρ(g)⁻¹ (p⁻¹ U) = p⁻¹ U`, the
isomorphism of `g` maps it to itself. -/
theorem mem_invariantSubmodule_iff (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X)
    (s : F.obj.obj (op ((Opens.map p).obj U))) :
    (Sheaf.pushforwardObjObjIso p F U).inv s ∈ e.invariantSubmodule p hp U ↔
      ∀ g, (e.iso g).hom.app (op ((Opens.map p).obj U))
        (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) s) = s := by
  rw [invariantSubmodule_def]
  refine Sheaf.mem_fixedPointsSubmodule_iff.trans (forall_congr' fun g ↦ ?_)
  rw [pushforwardAction_app, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    Iso.inv_hom_id_apply]
  exact (ConcreteCategory.bijective_of_isIso _).injective.eq_iff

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

/-- For the trivial action and its trivial equivariant structure, the sheaf of invariant sections
of `p_* F` is `p_* F` itself. -/
def invariantPushforwardTrivialIso (hρ : ∀ g, ρ g = 1) :
    (trivial ρ F hρ).invariantPushforward p (fun g y ↦ by simp [hρ g]) ≅
      (Sheaf.pushforward _ p).obj F :=
  Sheaf.fixedPointsIsoSelf _ _ fun g ↦ by
    ext ⟨U⟩ : 2
    rw [pushforwardAction_app, trivial_iso_hom_app, ← Functor.map_comp_assoc, eqToHom_trans,
      eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id,
      NatTrans.id_app]

end Invariants

section Pullback

variable {ρ} {X : TopCat.{u}} {σ : G →* (X ≃ₜ X)}
  {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [Limits.HasColimits A]
  [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {F : Y.Sheaf A} (e : EquivariantStructure ρ F) (f : X ⟶ Y)

/-- The transpose `F ⟶ f_* σ(g)_* f^* F` of the action of `g` on the pullback `f^* F`: the
isomorphism `F ≅ ρ(g)_* F` of `g`, followed by the pushforward along `ρ g` of the unit
`F ⟶ f_* f^* F`, read through `f ∘ σ(g) = ρ(g) ∘ f`. -/
noncomputable def pullbackActionTranspose (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    F.obj ⟶ (Presheaf.pushforward A f).obj
      ((Presheaf.pushforward A (actionHom σ g)).obj ((Sheaf.pullback A f).obj F).obj) :=
  (e.iso g).inv ≫ (Presheaf.pushforward A (actionHom ρ g)).map (Sheaf.pullbackPushforwardUnit f F) ≫
    (Presheaf.Pushforward.comp f (actionHom ρ g) _).inv ≫
      (Presheaf.pushforwardEq (actionHom_comp_eq_comp_actionHom f hf g).symm _).hom ≫
        (Presheaf.Pushforward.comp (actionHom σ g) f _).hom

/-- On sections over `U`, `pullbackActionTranspose` is the inverse of the isomorphism of `g`
followed by the unit over `ρ(g)⁻¹ U`, read over `f⁻¹ (ρ(g)⁻¹ U) = σ(g)⁻¹ (f⁻¹ U)`. -/
theorem pullbackActionTranspose_app (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) (U : Opens Y) :
    (e.pullbackActionTranspose f hf g).app (op U) =
      (e.iso g).inv.app (op U) ≫
        (Sheaf.pullbackPushforwardUnit f F).app (op ((Opens.map (actionHom ρ g)).obj U)) ≫
          ((Sheaf.pullback A f).obj F).obj.map
            (eqToHom (congrArg op (map_map_actionHom_obj f hf g U))) := by
  rw [pullbackActionTranspose, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    NatTrans.comp_app, Presheaf.pushforwardEq_hom_app]
  -- the comparisons of pushforwards along composites are identities only after unfolding the
  -- pushforwards, so the goals that `Pushforward.comp_hom_app` would produce are ill-typed
  exact whisker_eq _ (whisker_eq _ ((Category.id_comp _).trans (Category.comp_id _)))

/-- The action of `g` on the pullback `f^* F` of a `G`-equivariant sheaf `F` along a map
`f` with `f ∘ σ(g) = ρ(g) ∘ f`, as a morphism `f^* F ⟶ σ(g)_* f^* F`: the morphism that the
adjunction between pullback and pushforward attaches to `pullbackActionTranspose`. -/
noncomputable def pullbackAction (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    (Sheaf.pullback A f).obj F ⟶
      (Sheaf.pushforward A (actionHom σ g)).obj ((Sheaf.pullback A f).obj F) :=
  ((Sheaf.pullbackPushforwardAdjunction A f).homEquiv _ _).symm
    (ObjectProperty.homMk (e.pullbackActionTranspose f hf g))

/-- `pullbackAction` is the transpose of `pullbackActionTranspose`: the unit followed by the
pushforward of `pullbackAction` is `pullbackActionTranspose`. -/
theorem pullbackPushforwardUnit_comp_pullbackAction (hf : ∀ g x, f (σ g x) = ρ g (f x))
    (g : G) : Sheaf.pullbackPushforwardUnit f F ≫
      (Presheaf.pushforward A f).map (e.pullbackAction f hf g).hom =
        e.pullbackActionTranspose f hf g :=
  Sheaf.pullbackPushforwardUnit_comp_homEquiv_symm f _

/-- On the image under the unit `F ⟶ f_* f^* F` of a section of `F` over `U`, `g` acts on the
pullback through `e`: by the inverse of the isomorphism of `g`, followed by the unit over
`ρ(g)⁻¹ U`. The sections of `σ(g)_* f^* F` over `f⁻¹ U` are read through
`TopCat.Sheaf.pushforwardObjObjIso` as those of `f^* F` over `σ(g)⁻¹ (f⁻¹ U)`. -/
@[reassoc]
theorem pullbackPushforwardUnit_app_comp_pullbackAction_app (hf : ∀ g x, f (σ g x) = ρ g (f x))
    (g : G) (U : Opens Y) :
    (Sheaf.pullbackPushforwardUnit f F).app (op U) ≫
      (e.pullbackAction f hf g).hom.app (op ((Opens.map f).obj U)) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g) _ _).hom =
      (e.iso g).inv.app (op U) ≫
        (Sheaf.pullbackPushforwardUnit f F).app (op ((Opens.map (actionHom ρ g)).obj U)) ≫
          ((Sheaf.pullback A f).obj F).obj.map
            (eqToHom (congrArg op (map_map_actionHom_obj f hf g U))) :=
  -- `pushforwardObjObjIso` is an identity, and the component of the pushforward along `f` of a
  -- morphism is its component on preimages; both hold only after unfolding, so this is a term
  (Category.assoc _ _ _).symm.trans <| (Category.comp_id _).trans <|
    (NatTrans.congr_app (e.pullbackPushforwardUnit_comp_pullbackAction f hf g) (op U)).trans
      (e.pullbackActionTranspose_app f hf g U)

/-- The element `1` acts on the pullback by the identity: on sections over `V`, its action,
read through `TopCat.Sheaf.pushforwardObjObjIso`, is the restriction along `σ(1)⁻¹ V = V`. -/
theorem pullbackAction_hom_app_of_eq_one (hf : ∀ g x, f (σ g x) = ρ g (f x)) {g : G}
    (hg : g = 1) (V : Opens X) :
    (e.pullbackAction f hf g).hom.app (op V) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g) _ V).hom =
      ((Sheaf.pullback A f).obj F).obj.map
        (eqToHom (congrArg op (by rw [hg]; exact (map_actionHom_one_obj σ V).symm))) := by
  subst hg
  -- the restriction along `σ(1)⁻¹ W = W`, as a morphism of sheaves
  let β : (Sheaf.pullback A f).obj F ⟶
      (Sheaf.pushforward A (actionHom σ 1)).obj ((Sheaf.pullback A f).obj F) :=
    ObjectProperty.homMk
      { app W := ((Sheaf.pullback A f).obj F).obj.map
            (eqToHom (congrArg op (map_actionHom_one_obj σ W.unop).symm)) ≫
          (Sheaf.pushforwardObjObjIso (actionHom σ 1) _ W.unop).inv
        naturality W W' i := by
          rw [← cancel_mono (Sheaf.pushforwardObjObjIso (actionHom σ 1) _ W'.unop).hom]
          simp only [Category.assoc, Sheaf.pushforwardObjObjIso_hom_naturality,
            Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, ← Functor.map_comp]
          exact congrArg _ (Subsingleton.elim _ _) }
  have hβ_app (W : (Opens X)ᵒᵖ) : β.hom.app W ≫
      (Sheaf.pushforwardObjObjIso (actionHom σ 1) _ W.unop).hom =
        ((Sheaf.pullback A f).obj F).obj.map
          (eqToHom (congrArg op (map_actionHom_one_obj σ W.unop).symm)) :=
    -- a term, since the components of `β` are those of its underlying morphism of presheaves
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))
  have hβ : e.pullbackAction f hf 1 = β := by
    refine Sheaf.pullback_hom_ext f (NatTrans.ext (funext fun ⟨U⟩ ↦ ?_))
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app,
      Presheaf.pushforward_map_app,
      ← cancel_mono (Sheaf.pushforwardObjObjIso (actionHom σ 1) _ ((Opens.map f).obj U)).hom,
      Category.assoc, Category.assoc, pullbackPushforwardUnit_app_comp_pullbackAction_app,
      iso_one_inv_app, hβ_app, (Sheaf.pullbackPushforwardUnit f F).naturality_assoc,
      Presheaf.pushforward_obj_map, ← Functor.map_comp]
    exact congrArg (_ ≫ ·) (congrArg _ (Subsingleton.elim _ _))
  rw [hβ]
  exact hβ_app (op V)

/-- The action of `g * h` on the pullback, on sections over `V`, is that of `g` over `V` followed by
that of `h` over `σ(g)⁻¹ V`, each read through `TopCat.Sheaf.pushforwardObjObjIso`, and the
restriction along `σ(h)⁻¹ (σ(g)⁻¹ V) = σ(g h)⁻¹ V`. -/
@[reassoc]
theorem pullbackAction_mul_hom_app (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g h : G)
    (V : Opens X) :
    (e.pullbackAction f hf (g * h)).hom.app (op V) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ (g * h)) _ V).hom =
      (e.pullbackAction f hf g).hom.app (op V) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g) _ V).hom ≫
        (e.pullbackAction f hf h).hom.app (op ((Opens.map (actionHom σ g)).obj V)) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ h) _ _).hom ≫
          ((Sheaf.pullback A f).obj F).obj.map
            (eqToHom (congrArg op (map_actionHom_mul_obj σ g h V).symm)) := by
  -- the comparison `σ(g)_* σ(h)_* f^* F ⟶ σ(g h)_* f^* F`, as a morphism of sheaves
  let γ : (Sheaf.pushforward A (actionHom σ g)).obj
        ((Sheaf.pushforward A (actionHom σ h)).obj ((Sheaf.pullback A f).obj F)) ⟶
      (Sheaf.pushforward A (actionHom σ (g * h))).obj ((Sheaf.pullback A f).obj F) :=
    ObjectProperty.homMk
      { app W := (Sheaf.pushforwardObjObjIso (actionHom σ g) _ W.unop).hom ≫
          (Sheaf.pushforwardObjObjIso (actionHom σ h) _ _).hom ≫
          ((Sheaf.pullback A f).obj F).obj.map
            (eqToHom (congrArg op (map_actionHom_mul_obj σ g h W.unop).symm)) ≫
          (Sheaf.pushforwardObjObjIso (actionHom σ (g * h)) _ W.unop).inv
        naturality W W' i := by
          rw [← cancel_mono (Sheaf.pushforwardObjObjIso (actionHom σ (g * h)) _ W'.unop).hom]
          simp only [Category.assoc, Sheaf.pushforwardObjObjIso_hom_naturality,
            Sheaf.pushforwardObjObjIso_hom_naturality_assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
            Category.comp_id, ← Functor.map_comp]
          exact congrArg (_ ≫ _ ≫ ·) (congrArg _ (Subsingleton.elim _ _)) }
  have hγ_app (W : (Opens X)ᵒᵖ) : γ.hom.app W ≫
      (Sheaf.pushforwardObjObjIso (actionHom σ (g * h)) _ W.unop).hom =
        (Sheaf.pushforwardObjObjIso (actionHom σ g) _ W.unop).hom ≫
          (Sheaf.pushforwardObjObjIso (actionHom σ h) _ _).hom ≫
          ((Sheaf.pullback A f).obj F).obj.map
            (eqToHom (congrArg op (map_actionHom_mul_obj σ g h W.unop).symm)) := by
    -- the components of `γ` are those of its underlying morphism of presheaves
    simp only [γ, ObjectProperty.homMk_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcomp : e.pullbackAction f hf (g * h) =
      e.pullbackAction f hf g ≫
        (Sheaf.pushforward A (actionHom σ g)).map (e.pullbackAction f hf h) ≫ γ := by
    refine Sheaf.pullback_hom_ext f (NatTrans.ext (funext fun ⟨U⟩ ↦ ?_))
    rw [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app,
      Presheaf.pushforward_map_app, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, NatTrans.comp_app,
      ← cancel_mono
        (Sheaf.pushforwardObjObjIso (actionHom σ (g * h)) _ ((Opens.map f).obj U)).hom]
    simp only [Category.assoc]
    rw [hγ_app, Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc,
      pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc,
      pullbackPushforwardUnit_app_comp_pullbackAction_app, iso_mul_inv_app_assoc,
      (e.pullbackAction f hf h).hom.naturality_assoc,
      Sheaf.pushforwardObjObjIso_hom_naturality_assoc]
    -- the naturality square names the open `f⁻¹ (ρ(g)⁻¹ U)` as `(Opens.map f).op.obj _`
    simp only [Functor.op_obj, Opposite.unop_op]
    rw [pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc,
      (Sheaf.pullbackPushforwardUnit f F).naturality_assoc, Presheaf.pushforward_obj_map]
    simp only [← Functor.map_comp]
    exact congrArg (_ ≫ _ ≫ _ ≫ ·) (congrArg _ (Subsingleton.elim _ _))
  rw [hcomp, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc, hγ_app,
    Sheaf.pushforward_map_hom_app_comp_pushforwardObjObjIso_hom_assoc]

/-- For `g * h = 1`, the action of `g` followed by that of `h`, each read through
`TopCat.Sheaf.pushforwardObjObjIso`, is the restriction of the sections of the pullback over `V`
to those over `σ(h)⁻¹ (σ(g)⁻¹ V) = V`. -/
@[reassoc]
theorem pullbackAction_hom_app_comp_hom_app_of_mul_eq_one (hf : ∀ g x, f (σ g x) = ρ g (f x))
    {g h : G} (hgh : g * h = 1) (V : Opens X) :
    (e.pullbackAction f hf g).hom.app (op V) ≫
      (Sheaf.pushforwardObjObjIso (actionHom σ g) _ V).hom ≫
      (e.pullbackAction f hf h).hom.app (op ((Opens.map (actionHom σ g)).obj V)) ≫
      (Sheaf.pushforwardObjObjIso (actionHom σ h) _ _).hom =
      ((Sheaf.pullback A f).obj F).obj.map (eqToHom (congrArg op
        ((map_actionHom_obj_of_eq_one σ (by rw [hgh, map_one]) V).symm.trans
          (map_actionHom_mul_obj σ g h V)))) := by
  rw [← cancel_mono (((Sheaf.pullback A f).obj F).obj.map
      (eqToHom (congrArg op (map_actionHom_mul_obj σ g h V).symm))),
    Category.assoc, Category.assoc, Category.assoc, ← e.pullbackAction_mul_hom_app f hf g h V,
    e.pullbackAction_hom_app_of_eq_one f hf hgh, ← Functor.map_comp]
  exact congrArg _ (Subsingleton.elim _ _)

/-- On germs, `g` acts on the pullback through `e`: for a section `s` of `F` over `U` and a point
`x` with `σ g x ∈ f⁻¹ U`, the germ at `x` of the image under `pullbackAction` of the pullback of
`s`, read as a section over `σ(g)⁻¹ (f⁻¹ U)` through `TopCat.Sheaf.pushforwardObjObjIso` and in
the stalk of `F` at `f x` through `TopCat.Sheaf.stalkPullbackIso`, is the germ at `f x` of the
image of `s` under the inverse of the isomorphism of `g` of `e`. -/
theorem pullbackAction_hom_app_germ_stalkPullbackIso_hom (hf : ∀ g x, f (σ g x) = ρ g (f x))
    (g : G) (U : Opens Y) (x : X)
    (hx : x ∈ (Opens.map (actionHom σ g)).obj ((Opens.map f).obj U)) :
    (Sheaf.pullbackPushforwardUnit f F).app (op U) ≫
      (e.pullbackAction f hf g).hom.app (op ((Opens.map f).obj U)) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g) _ _).hom ≫
        ((Sheaf.pullback A f).obj F).presheaf.germ _ x hx ≫ (Sheaf.stalkPullbackIso f F x).hom =
      (e.iso g).inv.app (op U) ≫ F.presheaf.germ ((Opens.map (actionHom ρ g)).obj U) (f x)
        (by simpa [actionHom, ← hf] using hx) := by
  rw [pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc]
  -- the restriction followed by the germ is a germ, and its image in the stalk of `F` is a germ
  refine whisker_eq _ (Eq.trans ?_ (Sheaf.germ_stalkPullbackIso_hom f F x _
    (by rwa [map_map_actionHom_obj f hf])))
  exact whisker_eq _ (Presheaf.germ_res'_assoc _ _ _ _ _)

end Pullback

section Twist

variable {G : Type*} [Group G] {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [CommRing k]
  {F : Y.Sheaf (ModuleCat.{u} k)} {L : Type u} [AddCommGroup L] [Module k L]

/-- The isomorphism of `g` of the twist of `F` by a module `L` with a linear action `σ`: on
sections over `V`, it maps `φ : L ⟶ F(ρ(g)⁻¹ V)` to `σ(g⁻¹) ≫ φ ≫ e_g`, where `e_g` is the
isomorphism of `g` of `e` (`twist_iso_hom_app_apply`). -/
def twistIso (e : EquivariantStructure ρ F) (σ : Representation k G L) (g : G) :
    (Presheaf.pushforward _ (actionHom ρ g)).obj
        ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F).obj ≅
      ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F).obj :=
  Functor.isoWhiskerRight (e.iso g) (ihom (ModuleCat.of k L)) ≪≫
    Functor.isoWhiskerLeft F.obj (MonoidalClosed.internalHom.mapIso
      (LinearMap.GeneralLinearGroup.toLinearEquiv (σ.asGroupHom g⁻¹)).toModuleIso.op)

@[simp]
theorem twistIso_hom_app (e : EquivariantStructure ρ F) (σ : Representation k G L) (g : G)
    (V : Opens Y) :
    (e.twistIso σ g).hom.app (op V) =
      (ihom (ModuleCat.of k L)).map ((e.iso g).hom.app (op V)) ≫
        (MonoidalClosed.pre (ModuleCat.ofHom (σ g⁻¹))).app (F.obj.obj (op V)) :=
  (rfl)

/-- **The twist of an equivariant sheaf of modules by the dual of a line.** For a commutative ring
`k`, a group `G` acting on `Y` through `ρ`, a sheaf of `k`-modules `F` with a `G`-equivariant
structure `e`, and a `k`-module `L` with a linear action `σ` of `G`, the sheaf
`Hom(L, F) = (sheafCompose _ (ihom L)).obj F`, whose sections over `V` are the linear maps
`L ⟶ F(V)` with the restriction maps of `F`, gets the `G`-equivariant structure whose isomorphism
of `g` maps `φ : L ⟶ F(ρ(g)⁻¹ V)` to `σ(g⁻¹) ≫ φ ≫ e_g` (`twist_iso_hom_app_apply`).

This is the twist `F ⊗ L^∨` of `F` by the dual `L^∨ = Hom(L, k)` with the contragredient action:
for `L` finitely generated and projective, Mathlib's map `dualTensorHom : L^∨ ⊗ M → Hom(L, M)`,
`λ ⊗ s ↦ (v ↦ λ(v) • s)`, is bijective (`dualTensorHomEquiv`), and with `M = F(V)` it commutes
with the restriction maps and with the actions. For every `L`, `Hom(L, F)` is a sheaf, as
`Hom(L, -)` preserves limits, which the sectionwise tensor product with `L^∨` need not do. -/
def twist (e : EquivariantStructure ρ F) (σ : Representation k G L) :
    EquivariantStructure ρ ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F) :=
  mk' ρ (e.twistIso σ)
    (fun V ↦ by
      rw [twistIso_hom_app, e.iso_one_hom_app, inv_one, map_one, Module.End.one_eq_id,
        ModuleCat.ofHom_id, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id]
      simp only [sheafCompose_obj_obj, Functor.comp_map])
    fun g h V ↦ by
      rw [twistIso_hom_app, twistIso_hom_app, twistIso_hom_app, e.iso_mul_hom_app, mul_inv_rev,
        map_mul, Module.End.mul_eq_comp, ModuleCat.ofHom_comp, MonoidalClosed.pre_map,
        NatTrans.comp_app, Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc, sheafCompose_obj_obj, Functor.comp_map]
      rw [(MonoidalClosed.pre (ModuleCat.ofHom (σ h⁻¹))).naturality_assoc]

@[simp]
theorem twist_iso (e : EquivariantStructure ρ F) (σ : Representation k G L) (g : G) :
    (e.twist σ).iso g = e.twistIso σ g :=
  (rfl)

/-- On a section `φ : L ⟶ F(ρ(g)⁻¹ V)`, the isomorphism of `g` of the twist is
`v ↦ e_g (φ (σ(g⁻¹) v))`. -/
theorem twist_iso_hom_app_apply (e : EquivariantStructure ρ F) (σ : Representation k G L)
    (g : G) (V : Opens Y)
    (φ : ModuleCat.of k L ⟶ F.obj.obj (op ((Opens.map (actionHom ρ g)).obj V))) :
    (((e.twist σ).iso g).hom.app (op V) φ).hom =
      ((e.iso g).hom.app (op V)).hom ∘ₗ φ.hom ∘ₗ σ g⁻¹ :=
  (rfl)

/-- For the trivial action of `G` on `k`, the identification of `Hom(k, F)` with `F`
(`CategoryTheory.Sheaf.sheafComposeIhomUnitIso`) intertwines the isomorphism of `g` of the twisted
structure with that of `e`: twisting by `k` with the trivial action changes nothing. -/
theorem twist_trivial_iso_hom_app_comp (e : EquivariantStructure ρ F) (g : G) (V : Opens Y) :
    ((e.twist (Representation.trivial k G k)).iso g).hom.app (op V) ≫
        (Sheaf.sheafComposeIhomUnitIso F).hom.hom.app (op V) =
      (Sheaf.sheafComposeIhomUnitIso F).hom.hom.app (op ((Opens.map (actionHom ρ g)).obj V)) ≫
        (e.iso g).hom.app (op V) := by
  ext φ
  -- a term: a section of `Hom(k, F)` is a linear map out of `k` only after unfolding, so the
  -- goals that `rw` would produce do not typecheck without it
  exact (Sheaf.sheafComposeIhomUnitIso_hom_hom_app_apply _ _ _).trans
    ((congrArg (fun f ↦ f 1) (e.twist_iso_hom_app_apply _ g V φ)).trans
      (congrArg ((e.iso g).hom.app (op V))
        (Sheaf.sheafComposeIhomUnitIso_hom_hom_app_apply _ _ _).symm))

end Twist

end EquivariantStructure

end SymplecticGeometry

namespace SymplecticGeometry

open TopCat

section Group

variable {G : Type*} [Group G] {X Y : TopCat.{u}}

/-- For a group action, `σ(g⁻¹)⁻¹ (σ(g)⁻¹ V) = V`. -/
theorem map_actionHom_inv_map_actionHom_obj (σ : G →* (X ≃ₜ X)) (g : G) (V : Opens X) :
    (Opens.map (actionHom σ g⁻¹)).obj ((Opens.map (actionHom σ g)).obj V) = V := by
  rw [← Opens.map_comp_obj, ← actionHom_mul, mul_inv_cancel, actionHom_one]
  -- `Opens.map (𝟙 X)` is the identity functor by definition
  rfl

namespace EquivariantStructure

variable {σ : G →* (X ≃ₜ X)} {ρ : G →* (Y ≃ₜ Y)}
  {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [Limits.HasColimits A]
  [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {F : Y.Sheaf A} (e : EquivariantStructure ρ F) (f : X ⟶ Y)

/-- The isomorphism `σ(g)_* f^* F ≅ f^* F` of the equivariant structure on the pullback: its
inverse is `pullbackAction` of `g`, read through `TopCat.Sheaf.pushforwardObjIso`, and on sections
over `V` its forward map is `pullbackAction` of `g⁻¹` over `σ(g)⁻¹ V`, followed by the restriction
along `σ(g⁻¹)⁻¹ (σ(g)⁻¹ V) = V`. -/
noncomputable def pullbackIso (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    (Presheaf.pushforward A (actionHom σ g)).obj ((Sheaf.pullback A f).obj F).obj ≅
      ((Sheaf.pullback A f).obj F).obj where
  hom :=
    { app V := (e.pullbackAction f hf g⁻¹).hom.app (op ((Opens.map (actionHom σ g)).obj V.unop)) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g⁻¹) _ _).hom ≫
        ((Sheaf.pullback A f).obj F).obj.map
          (eqToHom (congrArg op (map_actionHom_inv_map_actionHom_obj σ g V.unop)))
      naturality V W i := by
        rw [Presheaf.pushforward_obj_map, (e.pullbackAction f hf g⁻¹).hom.naturality_assoc,
          Sheaf.pushforwardObjObjIso_hom_naturality_assoc]
        simp only [Category.assoc, ← Functor.map_comp]
        exact congrArg (_ ≫ _ ≫ ·) (congrArg _ (Subsingleton.elim _ _)) }
  inv := (e.pullbackAction f hf g).hom ≫ (Sheaf.pushforwardObjIso (actionHom σ g) _).hom
  hom_inv_id := by
    refine NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.id_app, Sheaf.pushforwardObjIso_hom_app]
    simp only [Category.assoc]
    rw [(e.pullbackAction f hf g).hom.naturality_assoc,
      Sheaf.pushforwardObjObjIso_hom_naturality,
      pullbackAction_hom_app_comp_hom_app_of_mul_eq_one_assoc e f hf (inv_mul_cancel g)]
    exact Presheaf.map_comp_map_eq_id _ _ _
  inv_hom_id := by
    refine NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.id_app, Sheaf.pushforwardObjIso_hom_app]
    simp only [Category.assoc]
    rw [pullbackAction_hom_app_comp_hom_app_of_mul_eq_one_assoc e f hf (mul_inv_cancel g)]
    exact Presheaf.map_comp_map_eq_id _ _ _

theorem pullbackIso_inv (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    (e.pullbackIso f hf g).inv =
      (e.pullbackAction f hf g).hom ≫ (Sheaf.pushforwardObjIso (actionHom σ g) _).hom := (rfl)

/-- On sections over `V`, the inverse of `pullbackIso` of `g` is the action of `g` over `V`,
read through `TopCat.Sheaf.pushforwardObjObjIso`. -/
@[reassoc]
theorem pullbackIso_inv_app (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) (V : Opens X) :
    (e.pullbackIso f hf g).inv.app (op V) =
      (e.pullbackAction f hf g).hom.app (op V) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g) _ V).hom := (rfl)

/-- On sections over `V`, the forward map of `pullbackIso` of `g` is the action of `g⁻¹` over
`σ(g)⁻¹ V`, read through `TopCat.Sheaf.pushforwardObjObjIso`, followed by the restriction along
`σ(g⁻¹)⁻¹ (σ(g)⁻¹ V) = V`. -/
theorem pullbackIso_hom_app (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) (V : Opens X) :
    (e.pullbackIso f hf g).hom.app (op V) =
      (e.pullbackAction f hf g⁻¹).hom.app (op ((Opens.map (actionHom σ g)).obj V)) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g⁻¹) _ _).hom ≫
        ((Sheaf.pullback A f).obj F).obj.map
          (eqToHom (congrArg op (map_actionHom_inv_map_actionHom_obj σ g V))) := (rfl)

/-- The pullback `f^* F` of a `G`-equivariant sheaf `F` along a `G`-equivariant map `f` is
`G`-equivariant: the isomorphism `σ(g)_* f^* F ≅ f^* F` of `g` is `pullbackIso`, whose inverse
`pullbackAction` is characterized on the images of sections of `F` by
`pullbackPushforwardUnit_app_comp_pullbackAction_app`: there `g` acts through `e`. -/
noncomputable def pullback (hf : ∀ g x, f (σ g x) = ρ g (f x)) :
    EquivariantStructure σ ((Sheaf.pullback A f).obj F) :=
  mk' σ (e.pullbackIso f hf)
    (fun V ↦ by
      rw [← cancel_epi ((e.pullbackIso f hf 1).inv.app (op V)), Iso.inv_hom_id_app,
        pullbackIso_inv_app, e.pullbackAction_hom_app_of_eq_one f hf rfl]
      exact (Presheaf.map_comp_map_eq_id _ _ _).symm)
    (fun g h V ↦ by
      rw [← cancel_epi ((e.pullbackIso f hf (g * h)).inv.app (op V)), Iso.inv_hom_id_app,
        pullbackIso_inv_app, Category.assoc, e.pullbackAction_mul_hom_app_assoc f hf g h V]
      simp only [Presheaf.map_comp_map_eq_id_assoc]
      rw [← pullbackIso_inv_app_assoc e f hf g, ← pullbackIso_inv_app_assoc e f hf h,
        Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app])

theorem pullback_iso_inv (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    ((e.pullback f hf).iso g).inv =
      (e.pullbackAction f hf g).hom ≫ (Sheaf.pushforwardObjIso (actionHom σ g) _).hom := (rfl)

/-- On sections over `V`, the isomorphism of `g` of `pullback` is the action of `g⁻¹` over
`σ(g)⁻¹ V`, read through `TopCat.Sheaf.pushforwardObjObjIso`, followed by the restriction along
`σ(g⁻¹)⁻¹ (σ(g)⁻¹ V) = V`. -/
theorem pullback_iso_hom_app (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) (V : Opens X) :
    ((e.pullback f hf).iso g).hom.app (op V) =
      (e.pullbackAction f hf g⁻¹).hom.app (op ((Opens.map (actionHom σ g)).obj V)) ≫
        (Sheaf.pushforwardObjObjIso (actionHom σ g⁻¹) _ _).hom ≫
        ((Sheaf.pullback A f).obj F).obj.map
          (eqToHom (congrArg op (map_actionHom_inv_map_actionHom_obj σ g V))) := (rfl)

/-- The restriction of a `G`-equivariant sheaf `F` on `Y` to a subset `Z` that each `ρ g` maps
into itself: the pullback of `F` along the inclusion `Z → Y`, with the equivariant structure
`EquivariantStructure.pullback` for the restricted action `TopCat.restrictAction ρ Z hZ`. -/
noncomputable def restrict (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    EquivariantStructure (restrictAction ρ Z hZ)
      ((Sheaf.pullback A (ofHom (ContinuousMap.subtypeVal Z))).obj F) :=
  e.pullback _ (ofHom_subtypeVal_restrictAction ρ Z hZ)

theorem restrict_def (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    e.restrict Z hZ =
      e.pullback (ofHom (ContinuousMap.subtypeVal Z)) (ofHom_subtypeVal_restrictAction ρ Z hZ) :=
  (rfl)

theorem restrict_iso_inv (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) (g : G) :
    ((e.restrict Z hZ).iso g).inv =
      (e.pullbackAction _ (ofHom_subtypeVal_restrictAction ρ Z hZ) g).hom ≫
        (Sheaf.pushforwardObjIso (actionHom (restrictAction ρ Z hZ) g) _).hom := (rfl)

/-- On stalks, `g` acts on the restriction of `F` to `Z` through `e`: for a section `s` of `F`
over `U` and a point `z` of `Z` with `ρ g z ∈ U`, the germ at `z` of the image of the
restriction of `s` under the inverse of the isomorphism of `g`, read in the stalk of `F` at `z`
through `TopCat.Sheaf.stalkPullbackIso`, is the germ at `z` of the image of `s` under the
inverse of the isomorphism of `g` of `e`. -/
theorem restrict_iso_inv_app_germ_stalkPullbackIso_hom (Z : Set Y)
    (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) (g : G) (U : Opens Y) (z : TopCat.of Z)
    (hz : z ∈ (Opens.map (actionHom (restrictAction ρ Z hZ) g)).obj
      ((Opens.map (ofHom (ContinuousMap.subtypeVal Z))).obj U)) :
    (Sheaf.pullbackPushforwardUnit (ofHom (ContinuousMap.subtypeVal Z)) F).app (op U) ≫
      ((e.restrict Z hZ).iso g).inv.app
          (op ((Opens.map (ofHom (ContinuousMap.subtypeVal Z))).obj U)) ≫
        ((Sheaf.pullback A (ofHom (ContinuousMap.subtypeVal Z))).obj F).presheaf.germ _ z hz ≫
          (Sheaf.stalkPullbackIso (ofHom (ContinuousMap.subtypeVal Z)) F z).hom =
      (e.iso g).inv.app (op U) ≫ F.presheaf.germ ((Opens.map (actionHom ρ g)).obj U)
        (ofHom (ContinuousMap.subtypeVal Z) z)
        (by rw [← map_map_actionHom_obj _ (ofHom_subtypeVal_restrictAction ρ Z hZ)] at hz
            exact hz) := by
  rw [restrict_iso_inv, NatTrans.comp_app, Sheaf.pushforwardObjIso_hom_app, Category.assoc]
  exact e.pullbackAction_hom_app_germ_stalkPullbackIso_hom _ _ g U z hz

end EquivariantStructure

/-- The germ description of the restriction, for a sheaf of modules restricted to an open subset
`W` that the action maps into itself. -/
example {k : Type u} [CommRing k] {G : Type*} [Group G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)}
    {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (W : Opens Y)
    (hW : ∀ g, Set.MapsTo (ρ g) W W) (g : G) (U : Opens Y) (z : TopCat.of (W : Set Y))
    (hz : z ∈ (Opens.map (actionHom (restrictAction ρ W hW) g)).obj
      ((Opens.map (ofHom (ContinuousMap.subtypeVal (W : Set Y)))).obj U))
    (hz' : (z : Y) ∈ (Opens.map (actionHom ρ g)).obj U) :
    (Sheaf.pullbackPushforwardUnit (ofHom (ContinuousMap.subtypeVal (W : Set Y))) F).app (op U) ≫
      ((e.restrict W hW).iso g).inv.app
          (op ((Opens.map (ofHom (ContinuousMap.subtypeVal (W : Set Y)))).obj U)) ≫
        ((Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (W : Set Y)))).obj F).presheaf.germ
            _ z hz ≫
          (Sheaf.stalkPullbackIso (ofHom (ContinuousMap.subtypeVal (W : Set Y))) F z).hom =
      (e.iso g).inv.app (op U) ≫ F.presheaf.germ ((Opens.map (actionHom ρ g)).obj U) (z : Y) hz' :=
  e.restrict_iso_inv_app_germ_stalkPullbackIso_hom W hW g U z hz

end Group

end SymplecticGeometry

end
