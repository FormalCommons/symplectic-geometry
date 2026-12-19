/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Topology.Sheaves.Functors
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
* `SymplecticGeometry.EquivariantStructure.twist`: the equivariant structure of the twist
  `Hom(L, F)` of an equivariant sheaf `F` by the dual of a line `L` with a linear action, with the
  action on sections (`EquivariantStructure.twist_iso_hom_app_apply`); for `L = k` with the trivial
  action, the identification `TopCat.Sheaf.sheafComposeIhomSelfIso` of `Hom(k, F)` with `F`
  intertwines it with the structure of `F` (`EquivariantStructure.twist_trivial_iso_hom_app_comp`).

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
  of an implicit atlas is glued from sheaves of invariant sections of this kind, of orientation
  sheaves of the charts twisted by the dual orientation lines of the obstruction spaces.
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

section IhomSelf

variable {R : Type u} [CommRing R] {Y : TopCat.{u}} (F : Y.Sheaf (ModuleCat.{u} R))

/-- The sheaf `Hom(R, F)` of linear maps from `R` to the sections of a sheaf of `R`-modules `F`
is `F`: a section `φ : R ⟶ F(V)` corresponds to the section `φ 1` of `F`. -/
def sheafComposeIhomSelfIso : (sheafCompose _ (ihom (ModuleCat.of R R))).obj F ≅ F :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun _ ↦ (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R _)).toModuleIso)
    fun _ ↦ rfl

variable {F} in
theorem sheafComposeIhomSelfIso_hom_app_apply (U : (Opens Y)ᵒᵖ)
    (φ : ((sheafCompose _ (ihom (ModuleCat.of R R))).obj F).obj.obj U) :
    (sheafComposeIhomSelfIso F).hom.hom.app U φ = (φ : ModuleCat.of R R ⟶ F.obj.obj U).hom 1 :=
  (rfl)

end IhomSelf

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

section Twist

variable {G : Type*} [Group G] {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [CommRing k]
  {F : Y.Sheaf (ModuleCat.{u} k)} {L : Type u} [AddCommGroup L] [Module k L]

/-- The isomorphism of `g` of the twist of `F` by a line `L` with a linear action `σ`: on
sections over `V`, it maps `φ : L ⟶ F(ρ(g)⁻¹ V)` to `σ(g⁻¹) ≫ φ ≫ e_g`, where `e_g` is the
isomorphism of `g` of `e` (`twist_iso_hom_app_apply`). -/
def twistIso (e : EquivariantStructure ρ F) (σ : Representation k G L) (g : G) :
    (Presheaf.pushforward _ (actionHom ρ g)).obj
        ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F).obj ≅
      ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F).obj :=
  Functor.isoWhiskerRight (e.iso g) (ihom (ModuleCat.of k L)) ≪≫
    Functor.isoWhiskerLeft F.obj (MonoidalClosed.internalHom.mapIso
      (LinearMap.GeneralLinearGroup.toLinearEquiv (σ.asGroupHom g⁻¹)).toModuleIso.op)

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
(`TopCat.Sheaf.sheafComposeIhomSelfIso`) intertwines the isomorphism of `g` of the twisted
structure with that of `e`: twisting by `k` with the trivial action changes nothing. -/
theorem twist_trivial_iso_hom_app_comp (e : EquivariantStructure ρ F) (g : G) (V : Opens Y) :
    ((e.twist (Representation.trivial k G k)).iso g).hom.app (op V) ≫
        (Sheaf.sheafComposeIhomSelfIso F).hom.hom.app (op V) =
      (Sheaf.sheafComposeIhomSelfIso F).hom.hom.app (op ((Opens.map (actionHom ρ g)).obj V)) ≫
        (e.iso g).hom.app (op V) := by
  ext φ
  have h := congrArg (fun f ↦ f 1)
    (e.twist_iso_hom_app_apply (Representation.trivial k G k) g V φ)
  simp only [Representation.trivial_apply, LinearMap.comp_apply] at h
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, Sheaf.sheafComposeIhomSelfIso_hom_app_apply,
    Sheaf.sheafComposeIhomSelfIso_hom_app_apply, h]

end Twist

end EquivariantStructure

end SymplecticGeometry

end
