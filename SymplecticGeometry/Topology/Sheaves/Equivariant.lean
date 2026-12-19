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
public import SymplecticGeometry.Topology.Sheaves.Submodule
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Equivariant sheaves, invariant sections of a pushforward, and twists by a line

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

/-- The identification of the sections of `f_* F` over `U` with those of `F` over `f⁻¹ U` is
natural: it takes the restriction maps of `f_* F` to those of `F`. -/
@[reassoc]
theorem pushforwardObjObjIso_hom_naturality (f : X ⟶ Y) (F : X.Sheaf C) {U V : Opens Y}
    (i : op U ⟶ op V) :
    ((pushforward C f).obj F).obj.map i ≫ (pushforwardObjObjIso f F V).hom =
      (pushforwardObjObjIso f F U).hom ≫ F.obj.map ((Opens.map f).op.map i) := by
  simp [pushforwardObjObjIso]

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

theorem fixedPointsι_hom_comp (i : ι) : (fixedPointsι F φ).hom ≫ φ i = (fixedPointsι F φ).hom := by
  ext U s
  rw [NatTrans.comp_app_apply, fixedPointsι_hom_app_apply]
  exact (mem_fixedPointsSubmodule_iff.mp s.property) i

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
subsheaf of the sections that every element of `G` fixes, with its inclusion. -/
@[expose, simps]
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
  rw [e.iso_one]
  simp only [NatTrans.comp_app, Presheaf.pushforwardEq_hom_app, Presheaf.Pushforward.id_hom_app]
  exact Category.comp_id _

/-- The isomorphism of `g * h` on sections over `V` is that of `h` over `ρ(g)⁻¹ V` followed by
that of `g` over `V`. -/
theorem iso_mul_hom_app (g h : G) (V : Opens Y) :
    (e.iso (g * h)).hom.app (op V) =
      F.obj.map (eqToHom (congrArg op (map_actionHom_mul_obj ρ g h V))) ≫
        (e.iso h).hom.app (op ((Opens.map (actionHom ρ g)).obj V)) ≫
          (e.iso g).hom.app (op V) := by
  rw [e.iso_mul]
  simp only [NatTrans.comp_app, Presheaf.pushforwardEq_hom_app,
    Presheaf.Pushforward.comp_hom_app]
  erw [Category.id_comp]
  -- the two sides differ only by `unop (op _)` and by the proofs inside `eqToHom`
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
    simp only [NatTrans.comp_app, Presheaf.pushforwardEq_hom_app, Presheaf.Pushforward.id_hom_app]
    exact (iso_one_hom_app V).trans (Category.comp_id _).symm
  iso_mul g h := by
    ext ⟨V⟩
    simp only [NatTrans.comp_app, Presheaf.pushforwardEq_hom_app,
      Presheaf.Pushforward.comp_hom_app]
    erw [Category.id_comp]
    exact iso_mul_hom_app g h V

@[simp]
theorem mk'_iso (iso : ∀ g : G, (Presheaf.pushforward C (actionHom ρ g)).obj F.obj ≅ F.obj)
    (h₁ h₂) (g : G) : (mk' ρ iso h₁ h₂).iso g = iso g := (rfl)

variable (ρ F) in
/-- For the trivial action, every sheaf has the equivariant structure whose isomorphism of `g`
identifies the sections over `ρ(g)⁻¹ V = V` with those over `V`. -/
def trivial (hρ : ∀ g, ρ g = 1) : EquivariantStructure ρ F :=
  mk' ρ (fun g ↦ NatIso.ofComponents
      (fun V ↦ F.obj.mapIso (eqToIso (by rw [actionHom_eq_id ρ (hρ g)]; rfl)))
      fun _ ↦ by
        simp only [Functor.mapIso_hom, eqToIso.hom, ← Functor.map_comp]
        exact (F.obj.map_comp _ _).symm.trans (congrArg F.obj.map (Subsingleton.elim _ _)))
    (fun _ ↦ rfl) fun g h V ↦ by
      simp only [NatIso.ofComponents_hom_app, Functor.mapIso_hom, eqToIso.hom,
        ← Functor.map_comp]
      exact congrArg F.obj.map (Subsingleton.elim _ _)

theorem trivial_iso_hom_app (hρ : ∀ g, ρ g = 1) (g : G) (V : Opens Y) :
    ((trivial ρ F hρ).iso g).hom.app (op V) =
      F.obj.map (eqToHom (by rw [actionHom_eq_id ρ (hρ g)]; rfl)) := (rfl)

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
        (e.iso g).hom.app (op ((Opens.map p).obj U)) ≫ (Sheaf.pushforwardObjObjIso p F U).inv := by
  dsimp only [pushforwardAction, Sheaf.pushforward_obj_val]
  simp only [NatTrans.comp_app, Presheaf.pushforwardEq_hom_app, Presheaf.Pushforward.comp_hom_app]
  -- `pushforwardObjObjIso` is the identity, and the sides differ by `unop (op _)` and identities
  rfl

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
  (Sheaf.isLimitFixedPointsCone _).ofIsoLimit (Limits.Cone.ext (Iso.refl _))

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
  have h := congrArg (fun f ↦ f 1)
    (e.twist_iso_hom_app_apply (Representation.trivial k G k) g V φ)
  simp only [Representation.trivial_apply, LinearMap.comp_apply] at h
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, Sheaf.sheafComposeIhomUnitIso_hom_hom_app_apply,
    Sheaf.sheafComposeIhomUnitIso_hom_hom_app_apply, h]

end Twist

end EquivariantStructure

end SymplecticGeometry

end
