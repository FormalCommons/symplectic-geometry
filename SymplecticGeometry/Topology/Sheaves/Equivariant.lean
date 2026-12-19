/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Topology.Sheaves.Functors
public import SymplecticGeometry.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Equivariant sheaves, invariant sections of a pushforward, and pullbacks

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

## Main declarations

* `TopCat.Sheaf.fixedPoints`: the subsheaf of the sections of a sheaf of modules that each of a
  family of endomorphisms fixes, with its sections `TopCat.Sheaf.mem_fixedPointsSubmodule_iff`,
  its inclusion `TopCat.Sheaf.fixedPointsι`, and the factorization `TopCat.Sheaf.fixedPointsLift`
  through it of a morphism into the sheaf that each endomorphism fixes; for a family of identities
  it is the whole sheaf (`TopCat.Sheaf.fixedPointsIsoSelf`).
* `SymplecticGeometry.EquivariantStructure`: a `G`-equivariant structure on a sheaf, with the
  components of its conditions (`EquivariantStructure.iso_one_hom_app`,
  `EquivariantStructure.iso_mul_hom_app`), and the structure `EquivariantStructure.trivial` of any
  sheaf for the trivial action.
* `SymplecticGeometry.EquivariantStructure.pushforwardAction`: the endomorphism of `p_* F` by
  which `g` acts.
* `SymplecticGeometry.EquivariantStructure.invariantPushforward`: the sheaf of invariant sections
  of `p_* F`, with its sections `EquivariantStructure.invariantSubmodule`
  (`EquivariantStructure.mem_invariantSubmodule_iff`) and its restriction maps
  (`EquivariantStructure.invariantPushforward_map_apply_coe`). For the trivial action it is `p_* F`
  (`EquivariantStructure.invariantPushforwardTrivialIso`).
* `SymplecticGeometry.EquivariantStructure.pullbackAction`: for a map `f` with
  `f ∘ σ(g) = ρ(g) ∘ f`, the morphism `f^* F ⟶ σ(g)_* f^* F` by which `g` acts on the pullback,
  characterized on the images of sections of `F` under the unit
  (`EquivariantStructure.pullbackPushforwardUnit_app_comp_pullbackAction_app`) and on germs
  (`EquivariantStructure.pullbackAction_hom_app_germ_stalkPullbackIso_hom`): there `g` acts
  through the equivariant structure of `F`.
* `SymplecticGeometry.EquivariantStructure.pullback`: for a group `G`, the equivariant structure
  of `f^* F`, whose isomorphism of `g` has inverse `pullbackAction`
  (`EquivariantStructure.pullback_iso_inv`).
* `SymplecticGeometry.restrictAction`: the action of a group on a subset that each `ρ g` maps
  into itself, and `SymplecticGeometry.EquivariantStructure.restrict`, the restriction of an
  equivariant sheaf to such a subset (`EquivariantStructure.restrict_def`).

## Implementation notes

The inclusion `TopCat.Sheaf.fixedPointsι`, its `Mono` instance, the lift
`TopCat.Sheaf.fixedPointsLift` and `TopCat.Sheaf.fixedPointsLift_comp_fixedPointsι` adapt
`CategoryTheory.Sheaf.supportedSubmoduleι`, `CategoryTheory.Sheaf.mono_supportedSubmoduleι`,
`CategoryTheory.Sheaf.supportedSubmoduleLift` and `CategoryTheory.Sheaf.supportedSubmoduleLift_ι`
of Tau Ceti's `TauCeti/Topology/Sheaves/SupportedCohomology/Sections.lean`, from the subsheaf of
sections with support in a closed set to the subsheaf of fixed sections, with the same steps.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016]: the virtual orientation sheaf
  of an implicit atlas is glued from sheaves of invariant sections of this kind.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u v

namespace TopCat.Sheaf

variable {k : Type v} [Ring k] {X : TopCat.{u}}

section FixedPoints

variable (F : X.Sheaf (ModuleCat.{u} k)) {ι : Type*} (φ : ι → (F.obj ⟶ F.obj))

/-- The sections of `F` over `U` that every endomorphism `φ i` fixes, as a submodule. -/
def fixedPointsSubmodule (U : Opens X) : Submodule k (F.obj.obj (op U)) :=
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

/-- The presheaf of the sections of `F` that every endomorphism `φ i` fixes. -/
@[expose] def fixedPointsPresheaf : X.Presheaf (ModuleCat.{u} k) where
  obj U := ModuleCat.of k (fixedPointsSubmodule F φ U.unop)
  map f := ModuleCat.ofHom <| (F.obj.map f).hom.restrict fun _ hs ↦
    map_mem_fixedPointsSubmodule f hs
  map_id U := by ext; simp
  map_comp f g := by ext; simp

theorem isSheaf_fixedPointsPresheaf : (fixedPointsPresheaf F φ).IsSheaf := by
  rw [Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι' U sf hsf
  have hcomp : Presheaf.IsCompatible F.obj U fun i ↦ (sf i).val := fun i j ↦
    congr_arg Subtype.val (hsf i j)
  obtain ⟨s, hs, hsu⟩ := existsUnique_gluing F U _ hcomp
  have hfix : s ∈ fixedPointsSubmodule F φ (iSup U) := by
    rw [mem_fixedPointsSubmodule_iff]
    intro i
    refine eq_of_locally_eq F U _ _ fun j ↦ ?_
    rw [← NatTrans.naturality_apply, hs j]
    exact (mem_fixedPointsSubmodule_iff.mp (sf j).property) i
  refine ⟨⟨s, hfix⟩, fun j ↦ Subtype.ext (hs j), fun t ht ↦ Subtype.ext (hsu t.val fun j ↦ ?_)⟩
  exact congr_arg Subtype.val (ht j)

/-- The subsheaf of the sections of a sheaf of modules `F` that every endomorphism `φ i` of `F`
fixes: its sections over `U` are the sections `s` of `F` over `U` with `φ i s = s` for all `i`
(`mem_fixedPointsSubmodule_iff`), and its restriction maps are those of `F`. -/
@[expose] def fixedPoints : X.Sheaf (ModuleCat.{u} k) :=
  ⟨fixedPointsPresheaf F φ, isSheaf_fixedPointsPresheaf F φ⟩

theorem fixedPoints_obj_obj (U : Opens X) :
    (fixedPoints F φ).obj.obj (op U) = ModuleCat.of k (fixedPointsSubmodule F φ U) := (rfl)

@[simp]
theorem fixedPoints_map_apply_coe {U V : Opens X} (f : op U ⟶ op V)
    (s : (fixedPoints F φ).obj.obj (op U)) :
    Subtype.val ((fixedPoints F φ).obj.map f s) = F.obj.map f (Subtype.val s) :=
  (rfl)

/-- The inclusion of the subsheaf of fixed sections into `F`. -/
def fixedPointsι : fixedPoints F φ ⟶ F :=
  ObjectProperty.homMk
    { app U := ModuleCat.ofHom (fixedPointsSubmodule F φ U.unop).subtype
      naturality _ _ _ := rfl }

@[simp]
theorem fixedPointsι_hom_app_apply (U : Opens X) (s : (fixedPoints F φ).obj.obj (op U)) :
    (fixedPointsι F φ).hom.app (op U) s = Subtype.val s := (rfl)

theorem fixedPointsι_hom_comp (i : ι) : (fixedPointsι F φ).hom ≫ φ i = (fixedPointsι F φ).hom := by
  ext U s
  exact (mem_fixedPointsSubmodule_iff.mp s.property) i

instance : Mono (fixedPointsι F φ) := by
  have (U : (Opens X)ᵒᵖ) : Mono ((fixedPointsι F φ).hom.app U) :=
    ConcreteCategory.mono_of_injective _ Subtype.val_injective
  have : Mono (fixedPointsι F φ).hom := NatTrans.mono_of_mono_app _
  exact Sheaf.Hom.mono_of_presheaf_mono _ _ _

variable {F φ} in
/-- A morphism `f : H ⟶ F` with `f ≫ φ i = f` for every `i` takes its values in the fixed
sections, so it factors through the subsheaf of fixed sections. -/
def fixedPointsLift {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F) (hf : ∀ i, f.hom ≫ φ i = f.hom) :
    H ⟶ fixedPoints F φ :=
  ObjectProperty.homMk
    { app U := ModuleCat.ofHom <| LinearMap.codRestrict _ (f.hom.app U).hom fun s ↦
        mem_fixedPointsSubmodule_iff.mpr fun i ↦ by
          rw [← NatTrans.comp_app_apply, hf i]
      naturality _ _ g := by
        ext s
        exact Subtype.ext (NatTrans.naturality_apply f.hom g s) }

variable {F φ} in
@[simp]
theorem fixedPointsLift_hom_app_apply_coe {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F)
    (hf : ∀ i, f.hom ≫ φ i = f.hom) (U : Opens X) (s : H.obj.obj (op U)) :
    Subtype.val ((fixedPointsLift f hf).hom.app (op U) s) = f.hom.app (op U) s := (rfl)

variable {F φ} in
@[reassoc (attr := simp)]
theorem fixedPointsLift_comp_fixedPointsι {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F)
    (hf : ∀ i, f.hom ≫ φ i = f.hom) : fixedPointsLift f hf ≫ fixedPointsι F φ = f := by
  ext U s
  exact fixedPointsLift_hom_app_apply_coe f hf U.unop s

variable {F φ} in
/-- The factorization through the subsheaf of fixed sections is unique. -/
theorem fixedPointsLift_unique {H : X.Sheaf (ModuleCat.{u} k)} (f : H ⟶ F)
    (hf : ∀ i, f.hom ≫ φ i = f.hom) (g : H ⟶ fixedPoints F φ) (hg : g ≫ fixedPointsι F φ = f) :
    g = fixedPointsLift f hf := by
  rw [← cancel_mono (fixedPointsι F φ), hg, fixedPointsLift_comp_fixedPointsι]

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
the isomorphism of `g`. -/
def pushforwardAction (hp : ∀ g y, p (ρ g y) = p y) (g : G) :
    (Presheaf.pushforward _ p).obj F.obj ⟶ (Presheaf.pushforward _ p).obj F.obj :=
    (Presheaf.pushforwardEq (actionHom_comp_eq p hp g).symm F.obj).hom ≫
      (Presheaf.Pushforward.comp (actionHom ρ g) p F.obj).hom ≫
      (Presheaf.pushforward _ p).map (e.iso g).hom

theorem pushforwardAction_hom_app (hp : ∀ g y, p (ρ g y) = p y) (g : G) (U : Opens X) :
    (e.pushforwardAction p hp g).app (op U) =
      F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) ≫
        (e.iso g).hom.app (op ((Opens.map p).obj U)) := by
  simp only [pushforwardAction, NatTrans.comp_app, Presheaf.pushforwardEq_hom_app,
    Presheaf.Pushforward.comp_hom_app]
  erw [Category.id_comp]
  -- the two sides differ only by `unop (op _)` and by the proofs inside `eqToHom`
  rfl

/-- The sheaf on `X` of the `G`-invariant sections of the pushforward `p_* F` of a
`G`-equivariant sheaf `F` along a map `p` with `p ∘ ρ g = p` for all `g`: its sections over `U`
are the sections of `F` over `p⁻¹ U` that every `g` fixes (`mem_invariantSubmodule_iff`), and
its restriction maps are those of `F` (`invariantPushforward_map_apply_coe`). -/
@[expose] def invariantPushforward (hp : ∀ g y, p (ρ g y) = p y) : X.Sheaf (ModuleCat.{u} k) :=
  ((Sheaf.pushforward _ p).obj F).fixedPoints (e.pushforwardAction p hp)

theorem invariantPushforward_def (hp : ∀ g y, p (ρ g y) = p y) :
    e.invariantPushforward p hp =
      ((Sheaf.pushforward _ p).obj F).fixedPoints (e.pushforwardAction p hp) := (rfl)

/-- The sections of `F` over `p⁻¹ U` that every `g` fixes, as a submodule: the sections of the
sheaf of invariant sections over `U` (`invariantPushforward_obj_obj`). -/
def invariantSubmodule (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) :
    Submodule k (F.obj.obj (op ((Opens.map p).obj U))) :=
  Sheaf.fixedPointsSubmodule ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp) U

theorem invariantSubmodule_def (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) :
    e.invariantSubmodule p hp U =
      Sheaf.fixedPointsSubmodule ((Sheaf.pushforward _ p).obj F) (e.pushforwardAction p hp) U :=
  (rfl)

/-- The sections of the sheaf of invariant sections over `U` are the elements of
`invariantSubmodule`: the sections of `F` over `p⁻¹ U` that every `g` fixes. -/
theorem invariantPushforward_obj_obj (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X) :
    (e.invariantPushforward p hp).obj.obj (op U) = ModuleCat.of k (e.invariantSubmodule p hp U) :=
  (rfl)

/-- A section of `F` over `p⁻¹ U` lies in `invariantSubmodule`, that is, is a section of the sheaf
of invariant sections over `U`, if and only if every `g` fixes it: identified with a section over
`ρ(g)⁻¹ (p⁻¹ U) = p⁻¹ U`, the isomorphism of `g` maps it to itself. -/
theorem mem_invariantSubmodule_iff (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X)
    (s : F.obj.obj (op ((Opens.map p).obj U))) :
    s ∈ e.invariantSubmodule p hp U ↔
      ∀ g, (e.iso g).hom.app (op ((Opens.map p).obj U))
        (F.obj.map (eqToHom (congrArg op (map_actionHom_obj_map_obj p hp g U).symm)) s) = s := by
  rw [invariantSubmodule_def]
  refine Sheaf.mem_fixedPointsSubmodule_iff.trans (forall_congr' fun g ↦ ?_)
  rw [pushforwardAction_hom_app]
  rfl

@[simp]
theorem invariantPushforward_map_apply_coe (hp : ∀ g y, p (ρ g y) = p y) {U V : Opens X}
    (f : op U ⟶ op V) (s : (e.invariantPushforward p hp).obj.obj (op U)) :
    Subtype.val ((e.invariantPushforward p hp).obj.map f s) =
      F.obj.map ((Opens.map p).op.map f) (Subtype.val s) :=
  (rfl)

/-- For the trivial action and its trivial equivariant structure, the sheaf of invariant sections
of `p_* F` is `p_* F` itself. -/
def invariantPushforwardTrivialIso (hρ : ∀ g, ρ g = 1) :
    (trivial ρ F hρ).invariantPushforward p (fun g y ↦ by simp [hρ g]) ≅
      (Sheaf.pushforward _ p).obj F :=
  Sheaf.fixedPointsIsoSelf _ _ fun g ↦ by
    ext ⟨U⟩ s
    simp [pushforwardAction_hom_app, trivial_iso_hom_app, ← Functor.map_comp]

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
  simp only [pullbackActionTranspose, NatTrans.comp_app, Presheaf.pushforwardEq_hom_app,
    Presheaf.Pushforward.comp_hom_app, Presheaf.Pushforward.comp_inv_app]
  -- the comparisons of pushforwards along composites are identities, up to unfolding
  erw [Category.id_comp, Category.comp_id]
  rfl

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
`ρ(g)⁻¹ U`. -/
theorem pullbackPushforwardUnit_app_comp_pullbackAction_app (hf : ∀ g x, f (σ g x) = ρ g (f x))
    (g : G) (U : Opens Y) :
    (Sheaf.pullbackPushforwardUnit f F).app (op U) ≫
      (e.pullbackAction f hf g).hom.app (op ((Opens.map f).obj U)) =
      (e.iso g).inv.app (op U) ≫
        (Sheaf.pullbackPushforwardUnit f F).app (op ((Opens.map (actionHom ρ g)).obj U)) ≫
          ((Sheaf.pullback A f).obj F).obj.map
            (eqToHom (congrArg op (map_map_actionHom_obj f hf g U))) := by
  rw [← pullbackActionTranspose_app, ← pullbackPushforwardUnit_comp_pullbackAction]
  -- the component of the pushforward of a morphism along `f` is its component on preimages
  rfl

/-- `pullbackPushforwardUnit_app_comp_pullbackAction_app`, followed by a morphism `k`. -/
theorem pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc
    (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) (U : Opens Y) {Z : A}
    (k : ((Sheaf.pushforward A (actionHom σ g)).obj ((Sheaf.pullback A f).obj F)).obj.obj
      (op ((Opens.map f).obj U)) ⟶ Z) :
    (Sheaf.pullbackPushforwardUnit f F).app (op U) ≫
      (e.pullbackAction f hf g).hom.app (op ((Opens.map f).obj U)) ≫ k =
      (e.iso g).inv.app (op U) ≫
        (Sheaf.pullbackPushforwardUnit f F).app (op ((Opens.map (actionHom ρ g)).obj U)) ≫
          ((Sheaf.pullback A f).obj F).obj.map
            (eqToHom (congrArg op (map_map_actionHom_obj f hf g U))) ≫ k :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ k) (pullbackPushforwardUnit_app_comp_pullbackAction_app e f hf g U)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

/-- The element `1` acts on the pullback by the identity: on sections over `V`, its action
identifies the sections over `V` with those over `σ(1)⁻¹ V = V`. -/
theorem pullbackAction_hom_app_of_eq_one (hf : ∀ g x, f (σ g x) = ρ g (f x)) {g : G}
    (hg : g = 1) (V : Opens X) :
    (e.pullbackAction f hf g).hom.app (op V) =
      ((Sheaf.pullback A f).obj F).obj.map
        (eqToHom (congrArg op (by rw [hg]; exact (map_actionHom_one_obj σ V).symm))) := by
  subst hg
  have h : (e.pullbackAction f hf 1).hom =
      (Presheaf.Pushforward.id _).inv ≫ (Presheaf.pushforwardEq (actionHom_one σ).symm _).hom := by
    refine congrArg (fun φ ↦ φ.hom) (Sheaf.pullback_hom_ext f (α := e.pullbackAction f hf 1)
      (β := ObjectProperty.homMk ((Presheaf.Pushforward.id _).inv ≫
        (Presheaf.pushforwardEq (actionHom_one σ).symm _).hom)) ?_)
    refine NatTrans.ext (funext fun ⟨U⟩ ↦ ?_)
    simp only [NatTrans.comp_app, Presheaf.pushforward_map_app]
    rw [pullbackPushforwardUnit_app_comp_pullbackAction_app, iso_one_inv_app]
    have hn := (Sheaf.pullbackPushforwardUnit f F).naturality
      (eqToHom (congrArg op (map_actionHom_one_obj ρ U).symm))
    rw [reassoc_of% hn]
    simp only [Presheaf.pushforward_obj_obj, Presheaf.pushforward_obj_map, ← Functor.map_comp,
      ObjectProperty.homMk_hom]
    -- the identity comparison of the pushforward along `σ 1` matches only up to unfolding
    erw [Category.id_comp]
    congr 2
  rw [h]
  simp only [NatTrans.comp_app, Presheaf.pushforwardEq_hom_app, Presheaf.Pushforward.id_inv_app]
  exact Category.id_comp _

/-- The action of `g * h` on the pullback, on sections over `V`, is that of `g` over `V` followed by
that of `h` over `σ(g)⁻¹ V`. -/
theorem pullbackAction_mul_hom_app (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g h : G)
    (V : Opens X) :
    (e.pullbackAction f hf (g * h)).hom.app (op V) =
      (e.pullbackAction f hf g).hom.app (op V) ≫
        (e.pullbackAction f hf h).hom.app (op ((Opens.map (actionHom σ g)).obj V)) ≫
          ((Sheaf.pullback A f).obj F).obj.map
            (eqToHom (congrArg op (map_actionHom_mul_obj σ g h V).symm)) := by
  have key : e.pullbackAction f hf (g * h) =
      e.pullbackAction f hf g ≫
        (Sheaf.pushforward A (actionHom σ g)).map (e.pullbackAction f hf h) ≫
        ObjectProperty.homMk (Y := (Sheaf.pushforward A (actionHom σ (g * h))).obj
          ((Sheaf.pullback A f).obj F))
          { app W := ((Sheaf.pullback A f).obj F).obj.map
              (eqToHom (congrArg op (map_actionHom_mul_obj σ g h W.unop).symm))
            naturality W W' i := by
              simp only [Presheaf.pushforward_obj_obj, Presheaf.pushforward_obj_map,
                Sheaf.pushforward_obj_val, ← Functor.map_comp]
              rfl } := by
    refine Sheaf.pullback_hom_ext f ?_
    refine NatTrans.ext (funext fun ⟨U⟩ ↦ ?_)
    have hp (W : Opens X) : ((Sheaf.pushforward A (actionHom σ g)).map
        (e.pullbackAction f hf h)).hom.app (op W) =
    -- the component of a pushforward along `σ g` is the component on preimages, by definition
          (e.pullbackAction f hf h).hom.app (op ((Opens.map (actionHom σ g)).obj W)) := rfl
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      Presheaf.pushforward_map_app, hp, ObjectProperty.homMk_hom]
    have hn := (Sheaf.pullbackPushforwardUnit f F).naturality
      (eqToHom (congrArg op (map_actionHom_mul_obj ρ g h U).symm))
    have hφ := (e.pullbackAction f hf h).hom.naturality
      (eqToHom (congrArg op (map_map_actionHom_obj f hf g U)))
    simp only [pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc]
    -- the naturality square of the action of `h`, whose objects are pushforwards up to unfolding
    erw [reassoc_of% hφ]
    simp only [pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc]
    simp only [pullbackPushforwardUnit_app_comp_pullbackAction_app, iso_mul_inv_app_assoc]
    simp only [reassoc_of% hn]
    simp only [Presheaf.pushforward_obj_obj, Presheaf.pushforward_obj_map, ← Functor.map_comp]
    congr 3
    dsimp only [Sheaf.pushforward_obj_val, Presheaf.pushforward_obj_map]
    simp only [← Functor.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)
  rw [key]
  simp only [NatTrans.comp_app, ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom,
    Sheaf.pushforward_map]
  -- what remains is the component of `key`, with pushforwards unfolded
  rfl

/-- For `g * h = 1`, the action of `g` followed by that of `h` identifies the sections of the
pullback over `V` with those over `σ(h)⁻¹ (σ(g)⁻¹ V) = V`. -/
theorem pullbackAction_hom_app_comp_hom_app_of_mul_eq_one (hf : ∀ g x, f (σ g x) = ρ g (f x))
    {g h : G} (hgh : g * h = 1) (V : Opens X) :
    (e.pullbackAction f hf g).hom.app (op V) ≫
      (e.pullbackAction f hf h).hom.app (op ((Opens.map (actionHom σ g)).obj V)) =
      ((Sheaf.pullback A f).obj F).obj.map (eqToHom (congrArg op (by
        rw [← Opens.map_comp_obj, ← actionHom_mul, hgh, actionHom_one]; rfl))) := by
  have h1 := e.pullbackAction_mul_hom_app f hf g h V
  rw [e.pullbackAction_hom_app_of_eq_one f hf hgh] at h1
  -- `h1` gives the composite followed by a restriction along an equality; undo the latter
  have key {W₁ W₂ W₃ W₄ : A} (a : W₁ ⟶ W₂) (b : W₂ ⟶ W₃) (c : W₃ ⟶ W₄) (c' : W₄ ⟶ W₃)
      (d : W₁ ⟶ W₄) (hc : c ≫ c' = 𝟙 W₃) (h : d = a ≫ b ≫ c) : a ≫ b = d ≫ c' := by
    rw [h, Category.assoc, Category.assoc, hc, Category.comp_id]
  refine (key _ _ _ (((Sheaf.pullback A f).obj F).obj.map
    (eqToHom (congrArg op (map_actionHom_mul_obj σ g h V)))) _ ?_ h1).trans ?_
  · rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
    -- identities of objects written through `Presheaf.pushforward` and through preimages
    rfl
  · rw [← Functor.map_comp, eqToHom_trans]

/-- On germs, `g` acts on the pullback through `e`: for a section `s` of `F` over `U` and a point
`x` with `σ g x ∈ f⁻¹ U`, the germ at `x` of the image under `pullbackAction` of the pullback of
`s`, read in the stalk of `F` at `f x` through `TopCat.Sheaf.stalkPullbackIso`, is the germ at
`f x` of the image of `s` under the isomorphism of `g` of `e`. -/
theorem pullbackAction_hom_app_germ_stalkPullbackIso_hom (hf : ∀ g x, f (σ g x) = ρ g (f x))
    (g : G) (U : Opens Y) (x : X)
    (hx : x ∈ (Opens.map (actionHom σ g)).obj ((Opens.map f).obj U)) :
    (Sheaf.pullbackPushforwardUnit f F).app (op U) ≫
      (e.pullbackAction f hf g).hom.app (op ((Opens.map f).obj U)) ≫
        ((Sheaf.pullback A f).obj F).presheaf.germ _ x hx ≫ (Sheaf.stalkPullbackIso f F x).hom =
      (e.iso g).inv.app (op U) ≫ F.presheaf.germ ((Opens.map (actionHom ρ g)).obj U) (f x)
        (by simpa [actionHom, ← hf] using hx) := by
  -- the continuation `k` of the lemma is typed through the sheaf pushforward along `σ g`
  erw [pullbackPushforwardUnit_app_comp_pullbackAction_app_assoc]
  have key {W₁ W₂ W₃ W₄ W₅ : A} (b : W₁ ⟶ W₂) (c : W₂ ⟶ W₃) (m : W₃ ⟶ W₄) (m' : W₂ ⟶ W₄)
      (i : W₄ ⟶ W₅) (r : W₁ ⟶ W₅) (hc : c ≫ m = m') (h : b ≫ m' ≫ i = r) :
      b ≫ c ≫ m ≫ i = r := by
    rw [← h, ← hc, Category.assoc]
  exact congrArg (_ ≫ ·) (key _ _ _ _ _ _ (Presheaf.germ_res' _ _ _ _)
    (Sheaf.germ_stalkPullbackIso_hom f F x _ _))

end Pullback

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

/-- The action of a group `G` on a subset `Z` of `Y` that each `ρ g` maps into itself: on `Z`,
`g` acts by the restriction of `ρ g`, a homeomorphism of `Z` with inverse the restriction of
`ρ g⁻¹`. -/
def restrictAction (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    G →* (Z ≃ₜ Z) where
  toFun g := (ρ g).subtype fun y ↦ ⟨fun hy ↦ hZ g hy, fun hy ↦ by
    simpa [← Homeomorph.mul_apply, ← map_mul] using hZ g⁻¹ hy⟩
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp]
theorem restrictAction_apply_coe (ρ : G →* (Y ≃ₜ Y)) (Z : Set Y)
    (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) (g : G) (z : Z) :
    (restrictAction ρ Z hZ g z : Y) = ρ g z := (rfl)

namespace EquivariantStructure

variable {σ : G →* (X ≃ₜ X)} {ρ : G →* (Y ≃ₜ Y)}
  {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [Limits.HasColimits A]
  [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {F : Y.Sheaf A} (e : EquivariantStructure ρ F) (f : X ⟶ Y)

/-- The isomorphism `σ(g)_* f^* F ≅ f^* F` of the equivariant structure on the pullback: its
inverse is `pullbackAction` of `g`, and its forward map is the pushforward along `σ g` of
`pullbackAction` of `g⁻¹`, read through `σ(g⁻¹)⁻¹ (σ(g)⁻¹ V) = V`. -/
noncomputable def pullbackIso (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    (Presheaf.pushforward A (actionHom σ g)).obj ((Sheaf.pullback A f).obj F).obj ≅
      ((Sheaf.pullback A f).obj F).obj where
  hom := (Presheaf.pushforward A (actionHom σ g)).map (e.pullbackAction f hf g⁻¹).hom ≫
    { app V := ((Sheaf.pullback A f).obj F).obj.map
        (eqToHom (congrArg op (map_actionHom_inv_map_actionHom_obj σ g V.unop)))
      naturality V W i := by
        simp only [Presheaf.pushforward_obj_obj, Presheaf.pushforward_obj_map,
          Sheaf.pushforward_obj_val, ← Functor.map_comp]
        rfl }
  inv := (e.pullbackAction f hf g).hom
  hom_inv_id := by
    refine NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)
    have hφ := (e.pullbackAction f hf g).hom.naturality
      (eqToHom (congrArg op (map_actionHom_inv_map_actionHom_obj σ g V)))
    change ((e.pullbackAction f hf g⁻¹).hom.app (op ((Opens.map (actionHom σ g)).obj V)) ≫
      ((Sheaf.pullback A f).obj F).obj.map
        (eqToHom (congrArg op (map_actionHom_inv_map_actionHom_obj σ g V)))) ≫
      (e.pullbackAction f hf g).hom.app (op V) = 𝟙 _
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφ).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (pullbackAction_hom_app_comp_hom_app_of_mul_eq_one e f hf (inv_mul_cancel g) _)).trans ?_)))
    exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (Subsingleton.elim _ _)).trans (CategoryTheory.Functor.map_id _ _))
  inv_hom_id := by
    refine NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)
    change (e.pullbackAction f hf g).hom.app (op V) ≫
      (e.pullbackAction f hf g⁻¹).hom.app (op ((Opens.map (actionHom σ g)).obj V)) ≫
      ((Sheaf.pullback A f).obj F).obj.map
        (eqToHom (congrArg op (map_actionHom_inv_map_actionHom_obj σ g V))) = 𝟙 _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (pullbackAction_hom_app_comp_hom_app_of_mul_eq_one e f hf (mul_inv_cancel g) _)).trans ?_)
    exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (Subsingleton.elim _ _)).trans (CategoryTheory.Functor.map_id _ _))

theorem pullbackIso_inv (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    (e.pullbackIso f hf g).inv = (e.pullbackAction f hf g).hom := (rfl)

/-- The pullback `f^* F` of a `G`-equivariant sheaf `F` along a `G`-equivariant map `f` is
`G`-equivariant: the isomorphism `σ(g)_* f^* F ≅ f^* F` of `g` is `pullbackIso`, whose inverse
`pullbackAction` is characterized on the images of sections of `F` by
`pullbackPushforwardUnit_app_comp_pullbackAction_app`: there `g` acts through `e`. -/
noncomputable def pullback (hf : ∀ g x, f (σ g x) = ρ g (f x)) :
    EquivariantStructure σ ((Sheaf.pullback A f).obj F) :=
  mk' σ (e.pullbackIso f hf)
    (fun V ↦ by
      rw [← cancel_epi ((e.pullbackIso f hf 1).inv.app (op V)), Iso.inv_hom_id_app,
        pullbackIso_inv, e.pullbackAction_hom_app_of_eq_one f hf rfl]
      exact ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
        ((congrArg _ (Subsingleton.elim _ _)).trans (CategoryTheory.Functor.map_id _ _))).symm)
    (fun g h V ↦ by
      rw [← cancel_epi ((e.pullbackIso f hf (g * h)).inv.app (op V)), Iso.inv_hom_id_app,
        pullbackIso_inv, e.pullbackAction_mul_hom_app f hf g h V]
      have hh := (e.pullbackIso f hf h).inv_hom_id_app (op ((Opens.map (actionHom σ g)).obj V))
      have hg := (e.pullbackIso f hf g).inv_hom_id_app (op V)
      rw [pullbackIso_inv] at hh hg
      have key {W₁ W₂ W₃ W₄ : A} (a : W₁ ⟶ W₂) (b : W₂ ⟶ W₃) (c : W₃ ⟶ W₄) (d : W₄ ⟶ W₃)
          (k : W₃ ⟶ W₂) (l : W₂ ⟶ W₁) (hcd : c ≫ d = 𝟙 _) (hbk : b ≫ k = 𝟙 _)
          (hal : a ≫ l = 𝟙 _) : 𝟙 _ = (a ≫ b ≫ c) ≫ d ≫ k ≫ l := by
        simp [reassoc_of% hcd, reassoc_of% hbk, hal]
      exact key _ _ _ _ _ _ ((((Sheaf.pullback A f).obj F).obj.map_comp _ _).symm.trans
        ((congrArg _ (Subsingleton.elim _ _)).trans (((Sheaf.pullback A f).obj F).obj.map_id _)))
        hh hg)

theorem pullback_iso_inv (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) :
    ((e.pullback f hf).iso g).inv = (e.pullbackAction f hf g).hom := (rfl)

/-- The restriction of a `G`-equivariant sheaf `F` on `Y` to a subset `Z` that each `ρ g` maps
into itself: the pullback of `F` along the inclusion `Z → Y`, with the equivariant structure
`EquivariantStructure.pullback` for the restricted action `restrictAction ρ Z hZ`. -/
noncomputable def restrict (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    EquivariantStructure (restrictAction ρ Z hZ)
      ((Sheaf.pullback A (TopCat.ofHom (ContinuousMap.subtypeVal Z))).obj F) :=
  e.pullback _ fun g z ↦ restrictAction_apply_coe ρ Z hZ g z

theorem restrict_def (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) :
    e.restrict Z hZ = e.pullback (TopCat.ofHom (ContinuousMap.subtypeVal Z))
      (fun g z ↦ restrictAction_apply_coe ρ Z hZ g z) := (rfl)

end EquivariantStructure

end Group

end SymplecticGeometry

end
