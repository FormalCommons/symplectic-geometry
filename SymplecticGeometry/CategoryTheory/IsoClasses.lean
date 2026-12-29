/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.ObjectProperty.Basic
import TauCeti.Topology.CategoryTheory.IsomorphismClasses

/-!
# Isomorphism classes of the objects of a groupoid

For a groupoid `C`, `CategoryTheory.Groupoid.IsoClasses C` is the set of isomorphism classes of
its objects, the quotient of `C` by `CategoryTheory.isIsomorphicSetoid`. For a property `P` of
the objects of `C`, `CategoryTheory.ObjectProperty.IsoClasses P` is the set of isomorphism
classes of the objects that satisfy `P`: the quotient of the subtype `{x // P x}` by the
restriction of `isIsomorphicSetoid C`.

Both come with the same API, stated with the arrows `x ⟶ y` of the groupoid: the class `mk` of an
object, the criterion `mk_eq_mk_iff` for two classes to agree, the induction principle `ind`,
the surjectivity of `mk`, the instances saying when there are no classes or some class, and the
functions `lift` on classes defined by functions on objects that are constant along arrows, and
the functions `liftSubtype` that define in the same way a function on a set `S` of classes, from
a function on the objects whose class lies in `S` that may use that membership, and the map
`map F` of classes induced by a functor `F` between groupoids, injective when `F` is full
(`map_injective`) and compatible with identities and composites (`map_id`, `map_comp`). For a
property `P`, each class also has a chosen object,
`ObjectProperty.IsoClasses.out`, whose class is the given one (`mk_out`) and which has an arrow
to every object of the class (`nonempty_hom_out_mk`).

For a property `P`, `ObjectProperty.IsoClasses.mulAction` makes an action of a monoid `G` on the
objects of `C` that keeps `P` into a `MulAction` on `P.IsoClasses`. The action on objects need
only carry arrows to arrows and satisfy its laws up to arrows `1 • x ⟶ x` and
`(γ * δ) • x ⟶ γ • δ • x`, as the actions of the groups of thickening data on thickened maps and
on thickened trajectories do.

The criterion for the full quotient is Tau Ceti's `TauCeti.isomorphismClassesMk_eq_iff`. When `C`
and `D` lie in the same universes, `Groupoid.IsoClasses.map F` is Mathlib's
`isomorphismClasses.map`, and its injectivity is Tau Ceti's
`CategoryTheory.Functor.isomorphismClasses_map_injective`. Both take a single pair of universes,
so here the map is defined through `lift` for groupoids in any universes, and the proofs of the two
`map_injective` adapt Tau Ceti's proof of `isomorphismClasses_map_injective`.
-/

public section

namespace CategoryTheory

universe w v v' v'' u u' u''

variable {C : Type u} [Groupoid.{v} C] {D : Type u'} [Groupoid.{v'} D]
  {E : Type u''} [Groupoid.{v''} E]

namespace Groupoid

variable (C) in
/-- The isomorphism classes of the objects of a groupoid `C`: the quotient of its objects by
`isIsomorphicSetoid C`. -/
def IsoClasses : Type u :=
  Quotient (isIsomorphicSetoid C)

namespace IsoClasses

/-- The isomorphism class of an object of the groupoid. -/
def mk (x : C) : IsoClasses C :=
  Quotient.mk _ x

/-- Two objects have the same class exactly when there is an arrow from one to the other. -/
theorem mk_eq_mk_iff {x y : C} : mk x = mk y ↔ Nonempty (x ⟶ y) :=
  TauCeti.isomorphismClassesMk_eq_iff

/-- Objects joined by an arrow have the same class. -/
theorem mk_eq_mk_of_hom {x y : C} (e : x ⟶ y) : mk x = mk y :=
  mk_eq_mk_iff.2 ⟨e⟩

/-- **Induction on classes**: a property of the classes that holds for the class of every object
holds for every class. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : IsoClasses C → Prop} (h : ∀ x, motive (mk x)) (c : IsoClasses C) :
    motive c :=
  Quotient.ind h c

/-- Every class is the class of an object. -/
theorem mk_surjective : Function.Surjective (mk : C → IsoClasses C) :=
  Quotient.mk_surjective

/-- A groupoid without objects has no classes. -/
instance [IsEmpty C] : IsEmpty (IsoClasses C) :=
  ⟨fun c ↦ c.ind isEmptyElim⟩

/-- A groupoid with an object has a class. -/
instance [Nonempty C] : Nonempty (IsoClasses C) :=
  Nonempty.map mk ‹_›

/-- **Functions on classes**, from functions on the objects that take the same value at the
source and the target of each arrow. -/
def lift {β : Sort w} (f : C → β) (hf : ∀ x y, (x ⟶ y) → f x = f y) : IsoClasses C → β :=
  Quotient.lift f fun x y ⟨e⟩ ↦ hf x y e.hom

/-- The function `lift f hf` takes the value `f x` at the class of `x`. -/
@[simp]
theorem lift_mk {β : Sort w} (f : C → β) (hf : ∀ x y, (x ⟶ y) → f x = f y) (x : C) :
    lift f hf (mk x) = f x :=
  (rfl)

/-- **Functions on a set of classes**: for a set `S` of classes, the function on `S` defined by a
function `f x hS` on the objects whose class lies in `S`, which may depend on the proof `hS` of
that membership and takes the same value at the source and the target of each arrow. -/
def liftSubtype {S : Set (IsoClasses C)} {β : Sort w} (f : ∀ x, mk x ∈ S → β)
    (hf : ∀ x y hS hS', (x ⟶ y) → f x hS = f y hS') : S → β :=
  fun c ↦ Quotient.hrecOn (motive := fun c ↦ c ∈ S → β) c.val f
    (fun _ _ ⟨e⟩ ↦ Function.hfunext (congrArg (· ∈ S) (mk_eq_mk_of_hom e.hom))
      fun hS hS' _ ↦ heq_of_eq (hf _ _ hS hS' e.hom)) c.property

/-- The function `liftSubtype f hf` takes the value `f x hS` at the class of `x`. -/
@[simp]
theorem liftSubtype_mk {S : Set (IsoClasses C)} {β : Sort w} (f : ∀ x, mk x ∈ S → β)
    (hf : ∀ x y hS hS', (x ⟶ y) → f x hS = f y hS') (x : C) (hS : mk x ∈ S) :
    liftSubtype f hf ⟨mk x, hS⟩ = f x hS :=
  (rfl)

/-- **The map induced by a functor** `F : C ⥤ D` between groupoids: the class of `x` goes to the
class of `F.obj x` (`map_mk`). When `C` and `D` lie in the same universes, it is Mathlib's
`isomorphismClasses.map`. -/
def map (F : C ⥤ D) : IsoClasses C → IsoClasses D :=
  lift (fun x ↦ mk (F.obj x)) fun _ _ e ↦ mk_eq_mk_of_hom (F.map e)

/-- The map `map F` sends the class of `x` to the class of `F.obj x`. -/
@[simp]
theorem map_mk (F : C ⥤ D) (x : C) : map F (mk x) = mk (F.obj x) :=
  lift_mk _ _ x

/-- The identity functor induces the identity map of classes. -/
@[simp]
theorem map_id : map (𝟭 C) = id := by
  funext c
  induction c with | h x => simp

/-- The map induced by a composite of functors is the composite of the maps they induce. -/
theorem map_comp (F : C ⥤ D) (G : D ⥤ E) : map (F ⋙ G) = map G ∘ map F := by
  funext c
  induction c with | h x => simp

/-- **The map induced by a full functor is injective**: objects whose images are joined by an
arrow are joined by an arrow, the preimage of that arrow under `F`. -/
theorem map_injective (F : C ⥤ D) [F.Full] : Function.Injective (map F) := by
  intro c c' h
  induction c with | h x => ?_
  induction c' with | h y => ?_
  rw [map_mk, map_mk, mk_eq_mk_iff] at h
  obtain ⟨f⟩ := h
  exact mk_eq_mk_of_hom (F.preimage f)

end IsoClasses

end Groupoid

namespace ObjectProperty

/-- The isomorphism classes of the objects of a groupoid `C` that satisfy the property `P`: the
quotient of the subtype `{x // P x}` by the restriction of `isIsomorphicSetoid C`. -/
def IsoClasses (P : ObjectProperty C) : Type u :=
  Quotient ((isIsomorphicSetoid C).comap (Subtype.val : {x // P x} → C))

namespace IsoClasses

variable {P : ObjectProperty C}

/-- The isomorphism class of an object that satisfies `P`. -/
def mk (x : C) (hx : P x) : P.IsoClasses :=
  Quotient.mk _ ⟨x, hx⟩

/-- Two objects that satisfy `P` have the same class exactly when there is an arrow from one to
the other. -/
theorem mk_eq_mk_iff {x y : C} (hx : P x) (hy : P y) : mk x hx = mk y hy ↔ Nonempty (x ⟶ y) :=
  Quotient.eq.trans ((Setoid.comap_rel _ _ _ _).trans Groupoid.isIsomorphic_iff_nonempty_hom)

/-- Objects that satisfy `P` and are joined by an arrow have the same class. -/
theorem mk_eq_mk_of_hom {x y : C} (hx : P x) (hy : P y) (e : x ⟶ y) : mk x hx = mk y hy :=
  (mk_eq_mk_iff hx hy).2 ⟨e⟩

/-- **Induction on classes**: a property of the classes that holds for the class of every object
satisfying `P` holds for every class. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : P.IsoClasses → Prop} (h : ∀ x hx, motive (mk x hx)) (c : P.IsoClasses) :
    motive c :=
  Quotient.ind (fun x ↦ h x.val x.property) c

/-- Every class is the class of an object that satisfies `P`. -/
theorem exists_mk_eq (c : P.IsoClasses) : ∃ x hx, mk x hx = c :=
  ind (fun x hx ↦ ⟨x, hx, rfl⟩) c

/-- A chosen object of the class `c`. -/
noncomputable def out (c : P.IsoClasses) : C :=
  (Quotient.out c).val

/-- The chosen object of a class satisfies `P`. -/
theorem prop_out (c : P.IsoClasses) : P c.out :=
  (Quotient.out c).property

/-- The class of the chosen object of `c` is `c`. -/
@[simp]
theorem mk_out (c : P.IsoClasses) : mk c.out c.prop_out = c :=
  Quotient.out_eq c

/-- The chosen object of the class of `x` has an arrow to `x`. -/
theorem nonempty_hom_out_mk {x : C} (hx : P x) : Nonempty ((mk x hx).out ⟶ x) :=
  (mk_eq_mk_iff _ hx).mp (mk_out _)

/-- The map sending an object of the subtype `{x // P x}` to its class is surjective. -/
theorem mk_surjective : Function.Surjective (fun x : {x // P x} ↦ mk x.val x.property) :=
  Quotient.mk_surjective

/-- If no object satisfies `P`, there are no classes. -/
instance [IsEmpty {x // P x}] : IsEmpty P.IsoClasses :=
  ⟨fun c ↦ c.ind fun x hx ↦ isEmptyElim (⟨x, hx⟩ : {x // P x})⟩

/-- If some object satisfies `P`, there is a class. -/
instance [Nonempty {x // P x}] : Nonempty P.IsoClasses :=
  Nonempty.map (fun x : {x // P x} ↦ mk x.val x.property) ‹_›

/-- **Functions on classes**, from functions on the objects satisfying `P` that take the same
value at the source and the target of each arrow. -/
def lift {β : Sort w} (f : ∀ x, P x → β) (hf : ∀ x y hx hy, (x ⟶ y) → f x hx = f y hy) :
    P.IsoClasses → β :=
  Quotient.lift (fun x ↦ f x.val x.property) fun x y ⟨e⟩ ↦
    hf x.val y.val x.property y.property e.hom

/-- The function `lift f hf` takes the value `f x hx` at the class of `x`. -/
@[simp]
theorem lift_mk {β : Sort w} (f : ∀ x, P x → β) (hf : ∀ x y hx hy, (x ⟶ y) → f x hx = f y hy)
    (x : C) (hx : P x) : lift f hf (mk x hx) = f x hx :=
  (rfl)

/-- **Functions on a set of classes**: for a set `S` of classes, the function on `S` defined by a
function `f x hx hS` on the objects whose class lies in `S`, which may depend on the proof `hS`
of that membership and takes the same value at the source and the target of each arrow. -/
def liftSubtype {S : Set P.IsoClasses} {β : Sort w} (f : ∀ x hx, mk x hx ∈ S → β)
    (hf : ∀ x y hx hy hS hS', (x ⟶ y) → f x hx hS = f y hy hS') : S → β :=
  fun c ↦ Quotient.hrecOn (motive := fun c ↦ c ∈ S → β) c.val (fun x ↦ f x.val x.property)
    (fun x y ⟨e⟩ ↦ Function.hfunext
      (congrArg (· ∈ S) (mk_eq_mk_of_hom x.property y.property e.hom))
      fun hS hS' _ ↦ heq_of_eq (hf _ _ _ _ hS hS' e.hom)) c.property

/-- The function `liftSubtype f hf` takes the value `f x hx hS` at the class of `x`. -/
@[simp]
theorem liftSubtype_mk {S : Set P.IsoClasses} {β : Sort w} (f : ∀ x hx, mk x hx ∈ S → β)
    (hf : ∀ x y hx hy hS hS', (x ⟶ y) → f x hx hS = f y hy hS') (x : C) (hx : P x)
    (hS : mk x hx ∈ S) : liftSubtype f hf ⟨mk x hx, hS⟩ = f x hx hS :=
  (rfl)

/-- **The map induced by a functor** `F : C ⥤ D` between groupoids that sends the objects
satisfying `P` to objects satisfying `Q` (`hF`): the class of `x` goes to the class of `F.obj x`
(`map_mk`). -/
def map {Q : ObjectProperty D} (F : C ⥤ D) (hF : ∀ x, P x → Q (F.obj x)) :
    P.IsoClasses → Q.IsoClasses :=
  lift (fun x hx ↦ mk (F.obj x) (hF x hx)) fun _ _ _ _ e ↦ mk_eq_mk_of_hom _ _ (F.map e)

/-- The map `map F hF` sends the class of `x` to the class of `F.obj x`. -/
@[simp]
theorem map_mk {Q : ObjectProperty D} (F : C ⥤ D) (hF : ∀ x, P x → Q (F.obj x)) (x : C)
    (hx : P x) : map F hF (mk x hx) = mk (F.obj x) (hF x hx) :=
  lift_mk _ _ x hx

/-- The identity functor induces the identity map of classes. -/
@[simp]
theorem map_id : map (𝟭 C) (fun _ hx ↦ hx) = (id : P.IsoClasses → P.IsoClasses) := by
  funext c
  induction c with | h x hx => simp

/-- The map induced by a composite of functors is the composite of the maps they induce. -/
theorem map_comp {Q : ObjectProperty D} {R : ObjectProperty E} (F : C ⥤ D) (G : D ⥤ E)
    (hF : ∀ x, P x → Q (F.obj x)) (hG : ∀ y, Q y → R (G.obj y)) :
    map (F ⋙ G) (fun x hx ↦ hG _ (hF x hx)) = map G hG ∘ map F hF := by
  funext c
  induction c with | h x hx => simp

/-- **The map induced by a full functor is injective**: objects whose images are joined by an
arrow are joined by an arrow, the preimage of that arrow under `F`. -/
theorem map_injective {Q : ObjectProperty D} (F : C ⥤ D) [F.Full]
    (hF : ∀ x, P x → Q (F.obj x)) : Function.Injective (map F hF) := by
  intro c c' h
  induction c with | h x hx => ?_
  induction c' with | h y hy => ?_
  rw [map_mk, map_mk, mk_eq_mk_iff] at h
  obtain ⟨f⟩ := h
  exact mk_eq_mk_of_hom _ _ (F.preimage f)

section Action

variable {G : Type*} [SMul G C]

/-- **The action on classes** of an action of `G` on the objects of `C` that keeps `P` (`hP`) and
carries arrows to arrows (`map`): `γ` sends the class of `x` to the class of `γ • x`
(`smul_mk`). -/
abbrev smul (hP : ∀ (γ : G) x, P x → P (γ • x))
    (map : ∀ (γ : G) {x y : C}, (x ⟶ y) → (γ • x ⟶ γ • y)) : SMul G P.IsoClasses where
  smul γ := lift (fun x hx ↦ mk (γ • x) (hP γ x hx)) fun _ _ _ _ e ↦ mk_eq_mk_of_hom _ _ (map γ e)

/-- The action `smul hP map` sends the class of `x` to the class of `γ • x`. -/
theorem smul_mk (hP : ∀ (γ : G) x, P x → P (γ • x))
    (map : ∀ (γ : G) {x y : C}, (x ⟶ y) → (γ • x ⟶ γ • y)) (γ : G) (x : C) (hx : P x) :
    letI := smul hP map
    γ • mk x hx = mk (γ • x) (hP γ x hx) :=
  lift_mk _ _ x hx

/-- **A `MulAction` on classes**: for a monoid `G`, the action `smul hP map` on the classes of the
objects satisfying `P` is a `MulAction` when the action on objects satisfies its laws up to
arrows, `one x : 1 • x ⟶ x` and `mul γ δ x : (γ * δ) • x ⟶ γ • δ • x`. -/
abbrev mulAction [Monoid G] (hP : ∀ (γ : G) x, P x → P (γ • x))
    (map : ∀ (γ : G) {x y : C}, (x ⟶ y) → (γ • x ⟶ γ • y))
    (one : ∀ x : C, (1 : G) • x ⟶ x) (mul : ∀ (γ δ : G) (x : C), (γ * δ) • x ⟶ γ • δ • x) :
    MulAction G P.IsoClasses where
  toSMul := smul hP map
  one_smul c := by
    induction c with | h x hx => ?_
    rw [smul_mk]
    exact mk_eq_mk_of_hom _ _ (one x)
  mul_smul γ δ c := by
    induction c with | h x hx => ?_
    rw [smul_mk, smul_mk, smul_mk]
    exact mk_eq_mk_of_hom _ _ (mul γ δ x)

end Action

end IsoClasses

end ObjectProperty

end CategoryTheory

end
