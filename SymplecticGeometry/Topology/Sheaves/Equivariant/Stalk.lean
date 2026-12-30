/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Basic
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Pullback
public import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# The action on the stalk at a fixed point of an equivariant sheaf

Let a monoid `G` act on a space `Y` by homeomorphisms, through `ρ : G →* (Y ≃ₜ Y)`, and let `e`
be a `G`-equivariant structure on a sheaf `F` on `Y`, with values in a category with colimits.
An element `g` that fixes a point `y` acts on the stalk `F_y`: the isomorphism `ρ(g)_* F ≅ F` of
`g` gives, through the library's `TopCat.Presheaf.stalkIsoOfPushforwardIso` for the homeomorphism
`ρ g`, an isomorphism `F_y ≅ F_{ρ g y}`, and `F_{ρ g y}` is `F_y` since `ρ g y = y`. On germs,
it sends the germ at `y` of a section `s` over `ρ(g)⁻¹ V` to the germ at `y` of the image of `s`
over `V` under the isomorphism of `g`. The neutral element acts by the identity, and the action of
a product `g * h` of two elements that fix `y` is that of `h` followed by that of `g`, so that
the stabilizer of `y` acts on `F_y` on the left. For the trivial action, the trivial equivariant
structure acts by the identity on every stalk, and an equivariant morphism commutes with the
actions on the stalks. At any point `x`, fixed or not, the square that makes a morphism
equivariant commutes on the stalk at `ρ g x` exactly when the morphism commutes with the stalk
isomorphisms `F_x ≅ F_{ρ g x}` of `g`. In a concrete category whose forgetful functor
preserves filtered colimits, such as modules over a ring, an element that fixes `y` and fixes the
germ at `y` of a section fixes that section near `y`, through Mathlib's
`TopCat.Presheaf.germ_eq`.

For a group `G`, the stalk isomorphisms survive pullback: if `f : X → Y` intertwines an action
`σ` on `X` with `ρ`, the isomorphism between the stalk of `F` at `f x` and that of `f^* F` at
`x` carries the stalk isomorphism of `g` for `e`, from the stalk at `f x` to that at
`ρ g (f x) = f (σ g x)`, to that for the pulled-back structure. Both sides are computed on germs
of sections of `F`, whose images under the unit `F ⟶ f_* f^* F` the pulled-back structure moves
as `e` moves them. If `g` fixes `x`, then `g` fixes `f x`, and since that isomorphism commutes
with the identifications of stalks at equal points, it carries the action of `g` for `e` to its
action for the pulled-back structure. The restriction to an invariant subset is the case of an
inclusion.

For an equivariant sheaf to be pulled back from the quotient, every stabilizer must act trivially
on its stalk. For a finite group acting on a Hausdorff space, this condition is also sufficient.
Pardon works with equivariant sheaves on spaces with finite group actions in Appendix A of
[Pardon2016].

## Main definitions and results

* `SymplecticGeometry.EquivariantStructure.stalkAction`: for `g` with `ρ g y = y`, the
  endomorphism of the stalk of `F` at `y` by which `g` acts, an isomorphism
  (`EquivariantStructure.isIso_stalkAction`), computed on germs by
  `EquivariantStructure.germ_stalkAction`.
* `SymplecticGeometry.EquivariantStructure.stalkAction_one` and
  `SymplecticGeometry.EquivariantStructure.stalkAction_mul`: it is an action of the stabilizer.
* `SymplecticGeometry.EquivariantStructure.trivial_stalkAction`: the trivial structure acts by the
  identity on stalks.
* `SymplecticGeometry.EquivariantStructure.IsHom.stalkFunctor_map_comp_stalkAction`: an equivariant
  morphism commutes with the actions on the stalks.
* `EquivariantStructure.stalkFunctor_map_pushforward_map_comp_iso_hom_eq_iff`: the square of
  `EquivariantStructure.IsHom` commutes on a stalk exactly when the morphism commutes with the
  stalk isomorphisms of `g`.
* `SymplecticGeometry.EquivariantStructure.exists_iso_hom_app_map_eq_map_of_stalkAction_germ_eq`:
  an element that fixes `y` and the germ at `y` of a section fixes that section near `y`; in
  particular (`EquivariantStructure.exists_iso_hom_app_map_eq_map_of_stalkAction_eq_id`), one that
  acts by the identity on the stalk at `y` fixes each section near `y`.
* `SymplecticGeometry.EquivariantStructure.stalkPullbackIso_hom_comp_pullback_stalkAction` and
  `SymplecticGeometry.EquivariantStructure.stalkPullbackIso_hom_comp_restrict_stalkAction`: the
  action on the stalks of a pulled-back or restricted equivariant sheaf is that of the original
  sheaf, through `TopCat.Sheaf.stalkPullbackIso`; so one acts by the identity exactly when the
  other does (`EquivariantStructure.pullback_stalkAction_eq_id_iff`,
  `EquivariantStructure.restrict_stalkAction_eq_id_iff`).
* `EquivariantStructure.stalkPullbackIso_hom_comp_stalkIsoOfPushforwardIso_pullback_iso_hom`:
  the stalk isomorphisms of `g` of a pulled-back structure are those of the original structure.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016]
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u v

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Monoid G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)}
  {C : Type v} [Category.{u} C] [Limits.HasColimits.{u} C] {F : Y.Sheaf C}
  (e : EquivariantStructure ρ F)

/-- For an element `g` that fixes a point `y`, the endomorphism of the stalk of `F` at `y` by
which `g` acts: the isomorphism `F_y ≅ F_{ρ g y}` that the isomorphism `ρ(g)_* F ≅ F` of `g`
induces on stalks (`TopCat.Presheaf.stalkIsoOfPushforwardIso`), followed by the identification
of `F_{ρ g y}` with `F_y`. -/
noncomputable def stalkAction {g : G} {y : Y} (hg : ρ g y = y) :
    F.presheaf.stalk y ⟶ F.presheaf.stalk y :=
  (Presheaf.stalkIsoOfPushforwardIso (ρ g).isInducing (e.iso g) y).hom ≫
    eqToHom (congrArg F.presheaf.stalk (by simpa using hg))

theorem stalkAction_def {g : G} {y : Y} (hg : ρ g y = y) :
    e.stalkAction hg =
      (Presheaf.stalkIsoOfPushforwardIso (ρ g).isInducing (e.iso g) y).hom ≫
        eqToHom (congrArg F.presheaf.stalk (by simpa using hg)) :=
  (rfl)

instance isIso_stalkAction {g : G} {y : Y} (hg : ρ g y = y) : IsIso (e.stalkAction hg) := by
  rw [stalkAction_def]
  infer_instance

/-- On germs, `g` acts through its isomorphism `ρ(g)_* F ≅ F`: the germ at `y` of a section `s`
of `F` over `ρ(g)⁻¹ V` goes to the germ at `y` of the image of `s` over `V`. -/
@[reassoc (attr := simp)]
theorem germ_stalkAction {g : G} {y : Y} (hg : ρ g y = y) (V : Opens Y)
    (hy : y ∈ (Opens.map (actionHom ρ g)).obj V) :
    F.presheaf.germ ((Opens.map (actionHom ρ g)).obj V) y hy ≫ e.stalkAction hg =
      (e.iso g).hom.app (op V) ≫ F.presheaf.germ V y (by simpa [hg] using hy) := by
  rw [stalkAction_def]
  exact (Presheaf.germ_stalkIsoOfPushforwardIso_hom_assoc _ (e.iso g) V y _ _).trans
    (whisker_eq _ (Presheaf.germ_comp_eqToHom_stalk _ (by simpa using hg) _ _))

/-- If `g` fixes `y` and acts by the identity on the stalk at `y`, then the isomorphism of `g`
preserves germs at `y`: a section over `ρ(g)⁻¹ V` and its image over `V` have the same germ. -/
theorem iso_hom_app_germ_of_stalkAction_eq_id {g : G} {y : Y} (hg : ρ g y = y)
    (h : e.stalkAction hg = 𝟙 _) (V : Opens Y) (hy : y ∈ (Opens.map (actionHom ρ g)).obj V) :
    (e.iso g).hom.app (op V) ≫ F.presheaf.germ V y (by simpa [hg] using hy) =
      F.presheaf.germ ((Opens.map (actionHom ρ g)).obj V) y hy := by
  rw [← germ_stalkAction e hg V hy, h, Category.comp_id]

section Concrete

variable {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory.{u} C FC] [Limits.PreservesFilteredColimits (forget C)]

/-- If `g` fixes `y` and its action on the stalk of `F` at `y` fixes the germ of a section `s` of
`F` over an open `U ∋ y`, then `g` fixes `s` near `y`: there is an open `A ∋ y` such that, over
every open `M ⊆ A ∩ U` with `ρ(g)⁻¹ M ⊆ U`, the isomorphism of `g` maps the restriction of `s` to
`ρ(g)⁻¹ M` to the restriction of `s` to `M`. -/
theorem exists_iso_hom_app_map_eq_map_of_stalkAction_germ_eq {g : G} {y : Y} (hg : ρ g y = y)
    {U : Opens Y} (hy : y ∈ U) (s : ToType (F.obj.obj (op U)))
    (h : e.stalkAction hg (F.presheaf.germ U y hy s) = F.presheaf.germ U y hy s) :
    ∃ A : Opens Y, y ∈ A ∧ ∀ (M : Opens Y) (hMU : M ≤ U)
      (hgM : (Opens.map (actionHom ρ g)).obj M ≤ U), M ≤ A →
        (e.iso g).hom.app (op M) (F.obj.map (homOfLE hgM).op s) = F.obj.map (homOfLE hMU).op s := by
  -- the image of `U` under `ρ g`, whose preimage under `ρ g` is `U`
  let U' : Opens Y := ⟨ρ g '' U, (ρ g).isOpenMap _ U.isOpen⟩
  have hgU' : (Opens.map (actionHom ρ g)).obj U' ≤ U := fun z ⟨w, hw, hwz⟩ ↦
    (ρ g).injective hwz ▸ hw
  have hy' : y ∈ (Opens.map (actionHom ρ g)).obj U' := ⟨y, hy, by simp⟩
  have hgerm : F.presheaf.germ U' y ⟨y, hy, hg⟩
      ((e.iso g).hom.app (op U') (F.obj.map (homOfLE hgU').op s)) = F.presheaf.germ U y hy s := by
    rw [← ConcreteCategory.comp_apply, ← germ_stalkAction e hg U' hy', ConcreteCategory.comp_apply,
      Presheaf.germ_res_apply]
    exact h
  obtain ⟨A, hyA, iA, iU, hA⟩ := F.presheaf.germ_eq y _ hy _ s hgerm
  refine ⟨A, hyA, fun M hMU hgM hMA ↦ ?_⟩
  have hMU' : M ≤ U' := hMA.trans iA.le
  calc (e.iso g).hom.app (op M) (F.obj.map (homOfLE hgM).op s)
      = (e.iso g).hom.app (op M) (F.obj.map ((Opens.map (actionHom ρ g)).map (homOfLE hMU')).op
          (F.obj.map (homOfLE hgU').op s)) := by
        rw [← ConcreteCategory.comp_apply (F.obj.map (homOfLE hgU').op), ← F.obj.map_comp]
        rfl
    _ = F.obj.map (homOfLE hMU').op ((e.iso g).hom.app (op U') (F.obj.map (homOfLE hgU').op s)) :=
        NatTrans.naturality_apply (e.iso g).hom (homOfLE hMU').op _
    _ = F.obj.map (homOfLE hMA).op
          (F.obj.map iA.op ((e.iso g).hom.app (op U') (F.obj.map (homOfLE hgU').op s))) := by
        rw [← ConcreteCategory.comp_apply (F.obj.map iA.op), ← F.obj.map_comp]
        rfl
    _ = F.obj.map (homOfLE hMA).op (F.obj.map iU.op s) := congrArg _ hA
    _ = F.obj.map (homOfLE hMU).op s := by
        rw [← ConcreteCategory.comp_apply (F.obj.map iU.op), ← F.obj.map_comp]
        rfl

/-- If `g` fixes `y` and acts by the identity on the stalk of `F` at `y`, then a section `s` of `F`
over an open `U ∋ y` is fixed by `g` near `y`: there is an open `A ∋ y` such that, over every open
`M ⊆ A ∩ U` with `ρ(g)⁻¹ M ⊆ U`, the isomorphism of `g` maps the restriction of `s` to
`ρ(g)⁻¹ M` to the restriction of `s` to `M`. -/
theorem exists_iso_hom_app_map_eq_map_of_stalkAction_eq_id {g : G} {y : Y} (hg : ρ g y = y)
    (h : e.stalkAction hg = 𝟙 _) {U : Opens Y} (hy : y ∈ U) (s : ToType (F.obj.obj (op U))) :
    ∃ A : Opens Y, y ∈ A ∧ ∀ (M : Opens Y) (hMU : M ≤ U)
      (hgM : (Opens.map (actionHom ρ g)).obj M ≤ U), M ≤ A →
        (e.iso g).hom.app (op M) (F.obj.map (homOfLE hgM).op s) = F.obj.map (homOfLE hMU).op s :=
  e.exists_iso_hom_app_map_eq_map_of_stalkAction_germ_eq hg hy s
    (by rw [h, ConcreteCategory.id_apply])

end Concrete

/-- The neutral element acts by the identity on every stalk. -/
@[simp]
theorem stalkAction_one {y : Y} (h : ρ 1 y = y) : e.stalkAction h = 𝟙 _ := by
  refine Presheaf.stalk_hom_ext_of_isInducing (f := actionHom ρ 1) (ρ 1).isInducing _
    fun V hV ↦ ?_
  rw [germ_stalkAction e h V hV, iso_one_hom_app, Category.comp_id]
  exact F.presheaf.germ_res' _ _ _

/-- The action of a product `g * h` of two elements that fix `y` is that of `h` followed by that
of `g`. -/
theorem stalkAction_mul {g h : G} {y : Y} (hg : ρ g y = y) (hh : ρ h y = y)
    (hgh : ρ (g * h) y = y) : e.stalkAction hgh = e.stalkAction hh ≫ e.stalkAction hg := by
  refine Presheaf.stalk_hom_ext_of_isInducing (f := actionHom ρ (g * h)) (ρ (g * h)).isInducing _
    fun V hV ↦ ?_
  have hy : y ∈ (Opens.map (actionHom ρ g)).obj V := by simpa [hh] using hV
  rw [germ_stalkAction e hgh V hV, iso_mul_hom_app, Category.assoc, Category.assoc,
    ← germ_stalkAction e hg V hy, ← germ_stalkAction_assoc e hh _ (by simpa [hh] using hy),
    ← Category.assoc]
  exact congrArg (· ≫ _) (F.presheaf.germ_res' _ _ _)

/-- For the trivial action, the trivial equivariant structure acts by the identity on every
stalk. -/
@[simp]
theorem trivial_stalkAction (hρ : ∀ g, ρ g = 1) {g : G} {y : Y} (hg : ρ g y = y) :
    (trivial ρ F hρ).stalkAction hg = 𝟙 _ := by
  refine Presheaf.stalk_hom_ext_of_isInducing (f := actionHom ρ g) (ρ g).isInducing _
    fun V hV ↦ ?_
  rw [germ_stalkAction _ hg V hV, trivial_iso_hom_app, Category.comp_id]
  exact F.presheaf.germ_res' _ _ _

section IsHom

variable {F₁ F₂ : Y.Sheaf C} {e₁ : EquivariantStructure ρ F₁} {e₂ : EquivariantStructure ρ F₂}
  {φ : F₁ ⟶ F₂}

/-- An equivariant morphism commutes with the actions on the stalks at `y` of an element `g` that
fixes `y`. -/
@[reassoc]
theorem IsHom.stalkFunctor_map_comp_stalkAction (hφ : IsHom e₁ e₂ φ) {g : G} {y : Y}
    (hg : ρ g y = y) :
    (Presheaf.stalkFunctor C y).map φ.hom ≫ e₂.stalkAction hg =
      e₁.stalkAction hg ≫ (Presheaf.stalkFunctor C y).map φ.hom := by
  refine Presheaf.stalk_hom_ext_of_isInducing (f := actionHom ρ g) (ρ g).isInducing _
    fun V hV ↦ ?_
  rw [germ_stalkAction_assoc e₁ hg V hV, Presheaf.stalkFunctor_map_germ, ← hφ.comm_app_assoc,
    ← germ_stalkAction e₂ hg V hV]
  exact Presheaf.stalkFunctor_map_germ_assoc ..

/-- The square of `φ` and the isomorphisms of `g` (`EquivariantStructure.IsHom.comm`) commutes
on the stalk at `ρ g x` exactly when `φ` commutes on stalks with the stalk isomorphisms
`F_x ≅ F_{ρ g x}` of `g` (`TopCat.Presheaf.stalkIsoOfPushforwardIso`) of `e₁` and `e₂`. For
`g` that fixes `x`, the latter is `EquivariantStructure.IsHom.stalkFunctor_map_comp_stalkAction`
up to the identification of `F_{ρ g x}` with `F_x`. -/
theorem stalkFunctor_map_pushforward_map_comp_iso_hom_eq_iff (φ : F₁ ⟶ F₂) (g : G) (x : Y) :
    (Presheaf.stalkFunctor C (actionHom ρ g x)).map
        ((Presheaf.pushforward C (actionHom ρ g)).map φ.hom ≫ (e₂.iso g).hom) =
      (Presheaf.stalkFunctor C (actionHom ρ g x)).map ((e₁.iso g).hom ≫ φ.hom) ↔
    (Presheaf.stalkFunctor C x).map φ.hom ≫
        (Presheaf.stalkIsoOfPushforwardIso (ρ g).isInducing (e₂.iso g) x).hom =
      (Presheaf.stalkIsoOfPushforwardIso (ρ g).isInducing (e₁.iso g) x).hom ≫
        (Presheaf.stalkFunctor C (actionHom ρ g x)).map φ.hom := by
  have hP := Presheaf.stalkPushforwardIso_hom (f := actionHom ρ g) (ρ g).isInducing F₁.obj x
  -- the stalk map of `e₁.iso g`, for any proof that `actionHom ρ g` is inducing: with
  -- `(ρ g).isInducing`, whose type is that one only by unfolding, `rw` cannot rewrite
  have h₁ (hg : Topology.IsInducing (actionHom ρ g)) :
      (Presheaf.stalkFunctor C (actionHom ρ g x)).map (e₁.iso g).hom =
        (Presheaf.stalkPushforwardIso hg F₁.obj x).hom ≫
          (Presheaf.stalkIsoOfPushforwardIso hg (e₁.iso g) x).hom := by
    rw [Presheaf.stalkIsoOfPushforwardIso_def, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc,
      Functor.mapIso_hom]
  refine Iff.trans (Eq.congr ?_ ?_)
    (Iso.cancel_iso_hom_left (Presheaf.stalkPushforwardIso (ρ g).isInducing F₁.obj x) _ _)
  · exact (Presheaf.stalkFunctor_map_pushforward_map_comp_iso_hom (ρ g).isInducing _ _ x).trans
      (eq_whisker hP.symm _)
  · exact (Functor.map_comp _ _ _).trans ((eq_whisker (h₁ (ρ g).isInducing) _).trans
      (Category.assoc _ _ _))

end IsHom

end EquivariantStructure

namespace EquivariantStructure

variable {G : Type*} [Group G] {X Y : TopCat.{u}} {σ : G →* (X ≃ₜ X)} {ρ : G →* (Y ≃ₜ Y)}
  {A : Type*} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA] [Limits.HasColimits A]
  [Limits.HasLimits A] [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {F : Y.Sheaf A} (e : EquivariantStructure ρ F)

/-- Tau Ceti's `TopCat.Sheaf.stalkPullbackIso` commutes with the identifications of stalks
along an equality `x = x'` of points: that of the stalks of `F` at `f x` and `f x'`, and that of
the stalks of `f^* F` at `x` and `x'`. -/
@[reassoc]
theorem _root_.TopCat.Sheaf.eqToHom_comp_stalkPullbackIso_hom (f : X ⟶ Y) {x x' : X} (h : x = x') :
    eqToHom (congrArg F.presheaf.stalk (congrArg f h)) ≫ (Sheaf.stalkPullbackIso A f F x').hom =
      (Sheaf.stalkPullbackIso A f F x).hom ≫
        eqToHom (congrArg ((Sheaf.pullback A f).obj F).presheaf.stalk h) := by
  subst h
  simp

/-- On stalks, the isomorphism of `g` of the pullback `f^* F` is that of `F`: at a point `x`,
Tau Ceti's `TopCat.Sheaf.stalkPullbackIso` carries the isomorphism from the stalk of `F` at `f x`
to that at `ρ g (f x) = f (σ g x)`, induced by the isomorphism of `g` of `e`
(`TopCat.Presheaf.stalkIsoOfPushforwardIso`), to the isomorphism from the stalk of `f^* F` at `x`
to that at `σ g x`, induced by the isomorphism of `g` of `e.pullback f hf`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkIsoOfPushforwardIso_pullback_iso_hom (f : X ⟶ Y)
    (hf : ∀ g x, f (σ g x) = ρ g (f x)) (g : G) (x : X) :
    (Sheaf.stalkPullbackIso A f F x).hom ≫
        (Presheaf.stalkIsoOfPushforwardIso (σ g).isInducing ((e.pullback f hf).iso g) x).hom =
      (Presheaf.stalkIsoOfPushforwardIso (ρ g).isInducing (e.iso g) (f x)).hom ≫
        eqToHom (congrArg F.presheaf.stalk (hf g x).symm) ≫
        (Sheaf.stalkPullbackIso A f F (σ g x)).hom := by
  refine Presheaf.stalk_hom_ext_of_isInducing (f := actionHom ρ g) (ρ g).isInducing _
    fun V hV ↦ ?_
  have hx' : x ∈ (Opens.map (actionHom σ g)).obj ((Opens.map f).obj V) := by
    rw [← map_map_actionHom_obj f hf]
    exact hV
  have hσx : f (σ g x) ∈ V := by
    rw [hf]
    exact hV
  refine Eq.trans ?_ (Presheaf.germ_stalkIsoOfPushforwardIso_hom_assoc (ρ g).isInducing
    (e.iso g) V (f x) hV _).symm
  rw [Sheaf.germ_stalkPullbackIso_hom_assoc f F x _ hV, ← Presheaf.germ_res' _
      (eqToHom (congrArg op (map_map_actionHom_obj f hf g V))) x hx', Category.assoc]
  -- `refine`: the stalk isomorphism takes `IsInducing` of `σ g`, which is that of
  -- `actionHom σ g` only by unfolding, so `rw` cannot rewrite it
  refine Eq.trans (whisker_eq _ (whisker_eq _
    (Presheaf.germ_stalkIsoOfPushforwardIso_hom (σ g).isInducing _ ((Opens.map f).obj V) x
      hx'))) ?_
  rw [pullbackPushforwardUnit_app_comp_pullback_iso_hom_app_assoc]
  refine whisker_eq _ (Eq.symm ?_)
  -- `exact`: the germs are at `ρ g (f x)` and `σ g x`, which are the points of the goal,
  -- `actionHom ρ g (f x)` and `actionHom σ g x`, only by unfolding `actionHom`
  exact (Presheaf.germ_comp_eqToHom_stalk_assoc F.presheaf (hf g x).symm V hV _).trans
    (Sheaf.germ_stalkPullbackIso_hom f F (σ g x) V hσx)

/-- On stalks, `g` acts on the pullback `f^* F` as it acts on `F`: for `g` that fixes `x`, and
so fixes `f x`, Tau Ceti's `TopCat.Sheaf.stalkPullbackIso`, from the stalk of `F` at `f x` to
that of `f^* F` at `x`, carries the action of `g` for `e` to its action for `e.pullback f hf`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_pullback_stalkAction (f : X ⟶ Y)
    (hf : ∀ g x, f (σ g x) = ρ g (f x)) {g : G} {x : X} (hx : σ g x = x) :
    (Sheaf.stalkPullbackIso A f F x).hom ≫ (e.pullback f hf).stalkAction hx =
      e.stalkAction (show ρ g (f x) = f x by rw [← hf, hx]) ≫
        (Sheaf.stalkPullbackIso A f F x).hom := by
  rw [stalkAction_def, stalkAction_def]
  -- `refine`: the stalk isomorphisms take `IsInducing` of `ρ g`, which is that of
  -- `actionHom ρ g` only by unfolding, so `rw [Category.assoc]` cannot rewrite around them
  refine (e.stalkPullbackIso_hom_comp_stalkIsoOfPushforwardIso_pullback_iso_hom_assoc f hf g x
    _).trans ((Category.assoc _ _ _).trans
      (Eq.trans (whisker_eq _ ?_) (Category.assoc _ _ _).symm))
  exact (Category.assoc _ _ _).trans ((whisker_eq _
    (Sheaf.eqToHom_comp_stalkPullbackIso_hom f hx).symm).trans (eqToHom_trans_assoc _ _ _))

/-- For `g` that fixes `x`, `g` acts on the stalk of the pullback `f^* F` at `x` by the identity
exactly when it acts on the stalk of `F` at `f x` by the identity. -/
theorem pullback_stalkAction_eq_id_iff (f : X ⟶ Y) (hf : ∀ g x, f (σ g x) = ρ g (f x)) {g : G}
    {x : X} (hx : σ g x = x) :
    (e.pullback f hf).stalkAction hx = 𝟙 _ ↔
      e.stalkAction (show ρ g (f x) = f x by rw [← hf, hx]) = 𝟙 _ := by
  have h := e.stalkPullbackIso_hom_comp_pullback_stalkAction f hf hx
  rw [← Iso.eq_inv_comp] at h
  rw [h, Iso.inv_comp_eq, Category.comp_id, ← cancel_mono (Sheaf.stalkPullbackIso A f F x).hom,
    Category.id_comp]

/-- On stalks, `g` acts on the restriction of `F` to a subset `Z` that each `ρ g` maps into
itself as it acts on `F`: for `g` that fixes a point `z` of `Z`, Tau Ceti's
`TopCat.Sheaf.stalkPullbackIso` carries the action of `g` on the stalk of `F` at `z` to its
action for `e.restrict Z hZ`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_restrict_stalkAction (Z : Set Y)
    (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) {g : G} {z : TopCat.of Z}
    (hz : restrictAction ρ Z hZ g z = z) :
    (Sheaf.stalkPullbackIso A (ofHom (ContinuousMap.subtypeVal Z)) F z).hom ≫
        (e.restrict Z hZ).stalkAction hz =
      e.stalkAction ((ofHom_subtypeVal_restrictAction ρ Z hZ g z).symm.trans (congrArg _ hz)) ≫
        (Sheaf.stalkPullbackIso A (ofHom (ContinuousMap.subtypeVal Z)) F z).hom := by
  rw [restrict_def]
  exact e.stalkPullbackIso_hom_comp_pullback_stalkAction _ _ hz

/-- For `g` that fixes a point `z` of `Z`, `g` acts on the stalk at `z` of the restriction of `F`
to `Z` by the identity exactly when it acts on the stalk of `F` at `z` by the identity. -/
theorem restrict_stalkAction_eq_id_iff (Z : Set Y) (hZ : ∀ g, Set.MapsTo (ρ g) Z Z) {g : G}
    {z : TopCat.of Z} (hz : restrictAction ρ Z hZ g z = z) :
    (e.restrict Z hZ).stalkAction hz = 𝟙 _ ↔
      e.stalkAction
        ((ofHom_subtypeVal_restrictAction ρ Z hZ g z).symm.trans (congrArg _ hz)) = 𝟙 _ := by
  rw [restrict_def]
  exact e.pullback_stalkAction_eq_id_iff _ _ hz

end EquivariantStructure

end SymplecticGeometry

end
