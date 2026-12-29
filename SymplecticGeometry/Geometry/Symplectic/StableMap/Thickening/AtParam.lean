/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Unfoldable
import SymplecticGeometry.CategoryTheory.Endomorphism

/-!
# The thickened spaces at one parameter of a family

For a family `Jfam : P → SmoothAlmostComplexStructure I M` and a parameter `p : P`, the constant
family `fun _ : PUnit ↦ Jfam p` has the structure `Jfam p` at its one parameter. This file
identifies its thickened spaces with the fibres over `p` of those of `Jfam`. The thickened
spaces are those of [Pardon2016], Definition 9.2.4, with a parameter as in
`StableMap/Thickening.lean`.

* `SymplecticGeometry.StableMap.ThickenedMap.toFamily p x`: a thickened map `x` of the constant
  family is a thickened map of `Jfam` with the same fields and parameter `p`, since its thickened
  equation is already stated for `Jfam p`. So `toFamily p` keeps the curve and reflects arrows
  (`ThickenedMap.keepsCurve_toFamily`, `ThickenedMap.keepsCurve_toFamily_reflectsArrows`), and
  `ThickenedMap.keepCurveFunctor` makes it a fully faithful functor
  (`ThickenedMap.fullyFaithfulToFamilyFunctor`), which keeps the finiteness of automorphism groups
  (`ThickenedMap.finite_aut_toFamily_iff`). Its image is the set of thickened maps with
  parameter `p`: such a map is `toFamily p` of `ThickenedMap.ofFamily`.
* `SymplecticGeometry.StableMap.thickenedToFamily A p`, the induced map of thickened spaces, and
  `SymplecticGeometry.StableMap.thickenedAtParamEquiv`, the bijection onto
  `thickened.param A ⁻¹' {p}`, for every finite set `A` of data.
* The map commutes with the action of the groups of the data (`thickenedToFamily_smul`,
  `thickenedToFamily_act`), with the Kuranishi maps (`kuranishi_thickenedToFamily`,
  `liftKuranishi_thickenedToFamily`), with the footprint maps on the zero sets
  (`footprintMap_thickenedToFamily`, `footprintMapZeroSet_thickenedToFamily`), and with the graph
  maps up to the first coordinate (`graph_thickenedToFamily`).
* `SymplecticGeometry.StableMap.thickenedAtParamHomeomorph`: for `A ≠ ∅` both thickened spaces
  carry the topologies induced by their graph maps, which differ only in the parameter, so the
  bijection is a homeomorphism onto the subspace `thickened.param A ⁻¹' {p}`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.4.
-/

public noncomputable section

open scoped Manifold ContDiff
open CategoryTheory TauCeti TauCeti.NodalGluing Topology

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M}
  {β : secondHomology M} {A : Finset (Datum I M g n)}

namespace ThickenedMap

variable (p : P)

-- Exposed, as `ThickenedMap.restrict` is, so that the curve of `toFamily p x` is that of `x` in
-- the types of its fields.
/-- **A thickened map of the constant family at `p`, as a thickened map of the family**: the same
smooth nodal map, vectors and presentations, with parameter `p`. Its thickened equation is that
of `x`, which is stated for the structure `Jfam p`. -/
@[expose] def toFamily (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A) : ThickenedMap Jfam β A where
  toSmoothNodalMap := x.toSmoothNodalMap
  p := p
  e := x.e
  presentation := x.presentation
  delbar_add_sum_eq_zero := x.delbar_add_sum_eq_zero
  isTransverse := x.isTransverse
  range_marking_point_inr := x.range_marking_point_inr

section Fields

variable (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A)

@[simp]
theorem toFamily_toSmoothNodalMap : (toFamily p x).toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

theorem toFamily_curve : (toFamily p x).curve = x.curve :=
  (rfl)

@[simp]
theorem toFamily_u : (toFamily p x).u = x.u :=
  (rfl)

@[simp]
theorem toFamily_p : (toFamily p x).p = p :=
  (rfl)

@[simp]
theorem toFamily_e : (toFamily p x).e = x.e :=
  (rfl)

@[simp]
theorem toFamily_presentation (α : A) : (toFamily p x).presentation α = x.presentation α :=
  (rfl)

/-- The image in the charts of `toFamily p x` is that of `x`. -/
@[simp]
theorem toFamily_chartImage : (toFamily p x).chartImage = x.chartImage :=
  TopologicalSpace.Compacts.ext (by
    rw [PresentedMap.coe_chartImage, PresentedMap.coe_chartImage]
    -- Both sides are the same range, over the curve of `x`, which is that of `toFamily p x`.
    rfl)

/-- The graph of `toFamily p x` is that of `x` with the parameter `p` in place of the point of
`PUnit`. -/
theorem toFamily_graph : (toFamily p x).graph = (p, x.graph.2) := by
  rw [PresentedMap.graph_def, PresentedMap.graph_def, toFamily_p, toFamily_chartImage, toFamily_e]

/-- `toFamily p` commutes with the action of the groups of the data. -/
theorem toFamily_smul (γ : (α : A) → α.val.Γ) : toFamily p (γ • x) = γ • toFamily p x :=
  (rfl)

/-- `toFamily p` commutes with the restriction to a subset of the data. -/
theorem toFamily_restrict {B : Finset (Datum I M g n)} (h : A ⊆ B)
    (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β B) (hx : ∀ α : B, α.val ∉ A → x.e α = 0) :
    toFamily p (x.restrict h hx) = (toFamily p x).restrict h hx :=
  (rfl)

end Fields

/-- **The thickened map of the constant family at `p`** of a thickened map `x` of the family with
parameter `p`: the same smooth nodal map, vectors and presentations. Its thickened equation is
that of `x`, read through `x.p = p`. -/
@[expose] def ofFamily (x : ThickenedMap Jfam β A) (hx : x.p = p) :
    ThickenedMap (fun _ : PUnit ↦ Jfam p) β A where
  toSmoothNodalMap := x.toSmoothNodalMap
  p := PUnit.unit
  e := x.e
  presentation := x.presentation
  delbar_add_sum_eq_zero := hx ▸ x.delbar_add_sum_eq_zero
  isTransverse := x.isTransverse
  range_marking_point_inr := x.range_marking_point_inr

@[simp]
theorem ofFamily_toSmoothNodalMap (x : ThickenedMap Jfam β A) (hx : x.p = p) :
    (ofFamily p x hx).toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

@[simp]
theorem ofFamily_e (x : ThickenedMap Jfam β A) (hx : x.p = p) : (ofFamily p x hx).e = x.e :=
  (rfl)

@[simp]
theorem ofFamily_presentation (x : ThickenedMap Jfam β A) (hx : x.p = p) (α : A) :
    (ofFamily p x hx).presentation α = x.presentation α :=
  (rfl)

/-- A thickened map of the family with parameter `p` is the image under `toFamily p` of its
thickened map of the constant family. -/
@[simp]
theorem toFamily_ofFamily (x : ThickenedMap Jfam β A) (hx : x.p = p) :
    toFamily p (ofFamily p x hx) = x :=
  ThickenedMap.ext rfl hx.symm rfl fun _ ↦ HEq.rfl

@[simp]
theorem ofFamily_toFamily (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A) :
    ofFamily p (toFamily p x) rfl = x :=
  ThickenedMap.ext rfl (Subsingleton.elim _ _) rfl fun _ ↦ HEq.rfl

variable {p} {x y z : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A}

variable (p) in
/-- **`toFamily p` keeps the curve**: it keeps the smooth nodal map, the presentations and the
vectors, and the parameter of its image is always `p`. -/
theorem keepsCurve_toFamily : KeepsCurve (toFamily (Jfam := Jfam) (β := β) (A := A) p) where
  toElements_eq x := congrArg SmoothNodalMap.toElements (toFamily_toSmoothNodalMap p x)
  p_eq _ := (toFamily_p p _).trans (toFamily_p p _).symm
  e_eq f := (toFamily_e p _).trans ((e_eq_of_hom f).trans (toFamily_e p _).symm)
  chartPoint_eq f := by
    -- `eqToHom_refl` applies only up to unfolding `toFamily`, whose curve is that of `x`.
    erw [keepCurveHom, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact chartPoint_map_hom_apply f

variable (p) in
/-- **`toFamily p` reflects arrows**: the constant family has one parameter, and the vectors and
the presentations of `x` are those of `toFamily p x`. -/
theorem keepsCurve_toFamily_reflectsArrows :
    (keepsCurve_toFamily (Jfam := Jfam) (β := β) (A := A) p).ReflectsArrows where
  p_eq _ := Subsingleton.elim _ _
  e_eq f := (toFamily_e p _).symm.trans ((e_eq_of_hom f).trans (toFamily_e p _))
  chartPoint_eq f := by
    -- `eqToHom_refl` applies only up to unfolding `toFamily`, whose curve is that of `x`.
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact chartPoint_map_hom_apply f

variable (Jfam β A p) in
/-- The functor from the groupoid of thickened maps of the constant family at `p` to that of the
family (`keepCurveFunctor`): it sends `x` to `toFamily p x`, keeping the isomorphisms of curves. -/
@[expose, reducible] def toFamilyFunctor :
    ThickenedMap (fun _ : PUnit ↦ Jfam p) β A ⥤ ThickenedMap Jfam β A :=
  keepCurveFunctor (keepsCurve_toFamily p)

variable (Jfam β A p) in
@[simp]
theorem toFamilyFunctor_obj (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A) :
    (toFamilyFunctor Jfam β A p).obj x = toFamily p x :=
  (rfl)

/-- An arrow of thickened maps of the constant family is an arrow between their images under
`toFamily p`, with the same isomorphism of curves. -/
def toFamilyHom (f : x ⟶ y) : toFamily p x ⟶ toFamily p y :=
  (toFamilyFunctor Jfam β A p).map f

variable (Jfam β A p) in
@[simp]
theorem toFamilyFunctor_map (f : x ⟶ y) : (toFamilyFunctor Jfam β A p).map f = toFamilyHom f :=
  (rfl)

@[simp]
theorem homToElements_toFamilyHom_hom (f : x ⟶ y) :
    (homToElements (toFamilyHom f)).hom = (homToElements f).hom := by
  rw [toFamilyHom, homToElements_keepCurveFunctor_map, keepCurveHom]
  -- `eqToHom_refl` applies only up to unfolding `toFamily`, whose curve is that of `x`.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

@[simp]
theorem toFamilyHom_id (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A) :
    toFamilyHom (𝟙 x) = 𝟙 (toFamily p x) :=
  (toFamilyFunctor Jfam β A p).map_id x

@[simp]
theorem toFamilyHom_comp (f : x ⟶ y) (f' : y ⟶ z) :
    toFamilyHom (f ≫ f') = toFamilyHom f ≫ toFamilyHom f' :=
  (toFamilyFunctor Jfam β A p).map_comp f f'

variable (Jfam β A p) in
/-- **The functor `toFamilyFunctor` is fully faithful**, since `toFamily p` reflects arrows. -/
def fullyFaithfulToFamilyFunctor : (toFamilyFunctor Jfam β A p).FullyFaithful :=
  (keepsCurve_toFamily_reflectsArrows p).fullyFaithful

/-- An arrow between the images under `toFamily p` of two thickened maps of the constant family is
an arrow between them, with the same isomorphism of curves. -/
def homOfToFamilyHom (f : toFamily p x ⟶ toFamily p y) : x ⟶ y :=
  (fullyFaithfulToFamilyFunctor Jfam β A p).preimage f

@[simp]
theorem homToElements_homOfToFamilyHom_hom (f : toFamily p x ⟶ toFamily p y) :
    (homToElements (homOfToFamilyHom f)).hom = (homToElements f).hom := by
  rw [homOfToFamilyHom, fullyFaithfulToFamilyFunctor,
    KeepsCurve.ReflectsArrows.fullyFaithful_preimage, homToElements_homMk]
  -- `eqToHom_refl` applies only up to unfolding `toFamily`, whose curve is that of `x`.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

@[simp]
theorem toFamilyHom_homOfToFamilyHom (f : toFamily p x ⟶ toFamily p y) :
    toFamilyHom (homOfToFamilyHom f) = f :=
  (fullyFaithfulToFamilyFunctor Jfam β A p).map_preimage f

@[simp]
theorem homOfToFamilyHom_toFamilyHom (f : x ⟶ y) : homOfToFamilyHom (toFamilyHom f) = f :=
  (fullyFaithfulToFamilyFunctor Jfam β A p).preimage_map f

instance : (toFamilyFunctor Jfam β A p).Full :=
  (fullyFaithfulToFamilyFunctor Jfam β A p).full

instance : (toFamilyFunctor Jfam β A p).Faithful :=
  (fullyFaithfulToFamilyFunctor Jfam β A p).faithful

variable (p) in
/-- **`toFamily p` keeps the finiteness of the automorphism group**, since `toFamilyFunctor` is
fully faithful. -/
theorem finite_aut_toFamily_iff (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A) :
    Finite (Aut (toFamily p x)) ↔ Finite (Aut x) := by
  rw [← toFamilyFunctor_obj Jfam β A p x]
  exact (fullyFaithfulToFamilyFunctor Jfam β A p).finite_aut_iff x

end ThickenedMap

/-! ### The map of thickened spaces -/

variable (p : P)

variable (A) in
/-- **The map of thickened spaces at a parameter**: the class of a thickened map `x` of the
constant family at `p` goes to the class of `ThickenedMap.toFamily p x` in the thickened space of
the family (`thickenedToFamily_mk`). -/
def thickenedToFamily :
    thickened (fun _ : PUnit ↦ Jfam p) g n β A → thickened Jfam g n β A :=
  ObjectProperty.IsoClasses.lift
    (fun x hx ↦ ObjectProperty.IsoClasses.mk (ThickenedMap.toFamily p x)
      ((ThickenedMap.finite_aut_toFamily_iff p x).mpr hx))
    fun _ _ _ _ f ↦ ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _ (ThickenedMap.toFamilyHom f)

@[simp]
theorem thickenedToFamily_mk (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A)
    (hx : Finite (Aut x)) :
    thickenedToFamily A p (ObjectProperty.IsoClasses.mk x hx) =
      ObjectProperty.IsoClasses.mk (ThickenedMap.toFamily p x)
        ((ThickenedMap.finite_aut_toFamily_iff p x).mpr hx) :=
  ObjectProperty.IsoClasses.lift_mk _ _ x hx

/-- The image of a point under `thickenedToFamily A p` has parameter `p`. -/
@[simp]
theorem thickened.param_thickenedToFamily (c : thickened (fun _ : PUnit ↦ Jfam p) g n β A) :
    thickened.param A (thickenedToFamily A p c) = p := by
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx => rw [thickenedToFamily_mk, thickened.param_mk, ThickenedMap.toFamily_p]

/-- Distinct points of the thickened space of the constant family at `p` have distinct images,
since `ThickenedMap.toFamilyFunctor` is full. -/
theorem thickenedToFamily_injective :
    Function.Injective (thickenedToFamily (Jfam := Jfam) (g := g) (n := n) (β := β) A p) := by
  intro c c' h
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  induction c' using ObjectProperty.IsoClasses.ind with | h y hy => ?_
  rw [thickenedToFamily_mk, thickenedToFamily_mk, ObjectProperty.IsoClasses.mk_eq_mk_iff] at h
  obtain ⟨f⟩ := h
  exact ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _ (ThickenedMap.homOfToFamilyHom f)

/-- The image of `thickenedToFamily A p` is the set of points of parameter `p`. -/
theorem range_thickenedToFamily :
    Set.range (thickenedToFamily (Jfam := Jfam) (g := g) (n := n) (β := β) A p) =
      thickened.param A ⁻¹' {p} := by
  refine Set.Subset.antisymm ?_ fun c hc ↦ ?_
  · rintro _ ⟨c, rfl⟩
    exact thickened.param_thickenedToFamily p c
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  have hp : x.p = p := by
    simpa only [Set.mem_preimage, thickened.param_mk, Set.mem_singleton_iff] using hc
  refine ⟨ObjectProperty.IsoClasses.mk (ThickenedMap.ofFamily p x hp) ?_, ?_⟩
  · rw [← ThickenedMap.finite_aut_toFamily_iff p, ThickenedMap.toFamily_ofFamily]
    exact hx
  · simp only [thickenedToFamily_mk, ThickenedMap.toFamily_ofFamily]

/-- **The thickened space of the constant family at `p` is the fibre over `p`**: the bijection
from the thickened space of `fun _ : PUnit ↦ Jfam p` onto the points of the thickened space of
`Jfam` with parameter `p`, given by `thickenedToFamily A p`. -/
def thickenedAtParamEquiv (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ)
    (β : secondHomology M) (A : Finset (Datum I M g n)) (p : P) :
    thickened (fun _ : PUnit ↦ Jfam p) g n β A ≃
      thickened.param (Jfam := Jfam) (β := β) A ⁻¹' {p} :=
  (Equiv.ofInjective _ (thickenedToFamily_injective p)).trans
    (_root_.Set.equivOfEq (range_thickenedToFamily p))

@[simp]
theorem coe_thickenedAtParamEquiv_apply (c : thickened (fun _ : PUnit ↦ Jfam p) g n β A) :
    (thickenedAtParamEquiv Jfam g n β A p c : thickened Jfam g n β A) =
      thickenedToFamily A p c :=
  (rfl)

/-- The bijection `thickenedAtParamEquiv` on classes. -/
@[simp]
theorem thickenedAtParamEquiv_mk (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A)
    (hx : Finite (Aut x)) :
    thickenedAtParamEquiv Jfam g n β A p (ObjectProperty.IsoClasses.mk x hx) =
      ⟨ObjectProperty.IsoClasses.mk (ThickenedMap.toFamily p x)
        ((ThickenedMap.finite_aut_toFamily_iff p x).mpr hx),
        by rw [Set.mem_preimage, thickened.param_mk, ThickenedMap.toFamily_p,
          Set.mem_singleton_iff]⟩ :=
  Subtype.ext (thickenedToFamily_mk p x hx)

/-- The inverse of `thickenedAtParamEquiv` on classes: the class of a thickened map `x` of the
family with parameter `p` goes to the class of `ThickenedMap.ofFamily p x`. -/
theorem thickenedAtParamEquiv_symm_mk (x : ThickenedMap Jfam β A) (hx : Finite (Aut x))
    (hp : ObjectProperty.IsoClasses.mk x hx ∈ thickened.param A ⁻¹' {p}) :
    (thickenedAtParamEquiv Jfam g n β A p).symm ⟨ObjectProperty.IsoClasses.mk x hx, hp⟩ =
      ObjectProperty.IsoClasses.mk (ThickenedMap.ofFamily p x
          (by simpa only [Set.mem_preimage, thickened.param_mk, Set.mem_singleton_iff] using hp))
        ((ThickenedMap.finite_aut_toFamily_iff p _).mp
          (by rwa [ThickenedMap.toFamily_ofFamily])) := by
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (by simp only [coe_thickenedAtParamEquiv_apply, thickenedToFamily_mk,
    ThickenedMap.toFamily_ofFamily])

/-! ### Commutation with the structure of the thickened spaces -/

/-- **The map at a parameter commutes with the action** of the groups of the data. -/
@[simp]
theorem thickenedToFamily_smul (γ : (α : A) → α.val.Γ)
    (c : thickened (fun _ : PUnit ↦ Jfam p) g n β A) :
    thickenedToFamily A p (γ • c) = γ • thickenedToFamily A p c := by
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx =>
    simp only [thickened.smul_mk, thickenedToFamily_mk, ThickenedMap.toFamily_smul]

/-- **The map at a parameter commutes with the Kuranishi maps.** -/
@[simp]
theorem kuranishi_thickenedToFamily (α : A) (c : thickened (fun _ : PUnit ↦ Jfam p) g n β A) :
    kuranishi A α (thickenedToFamily A p c) = kuranishi A α c := by
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx => rw [thickenedToFamily_mk, kuranishi_mk, kuranishi_mk, ThickenedMap.toFamily_e]

/-- The map at a parameter commutes with the Kuranishi maps with lifted values. -/
theorem liftKuranishi_thickenedToFamily (α : A)
    (c : thickened (fun _ : PUnit ↦ Jfam p) g n β A) :
    liftKuranishi Jfam β A α (thickenedToFamily A p c) =
      liftKuranishi (fun _ : PUnit ↦ Jfam p) β A α c := by
  rw [liftKuranishi_apply, liftKuranishi_apply, kuranishi_thickenedToFamily]

/-- A point lies in a zero set of the Kuranishi maps exactly when its image under the map at a
parameter does. -/
theorem thickenedToFamily_mem_kuranishiZeroSet_iff {B : Finset (Datum I M g n)}
    {c : thickened (fun _ : PUnit ↦ Jfam p) g n β B} :
    thickenedToFamily B p c ∈
        kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B ↔
      c ∈ kuranishiZeroSet
        (fun J α ↦ kuranishi (Jfam := fun _ : PUnit ↦ Jfam p) (β := β) J α) A B := by
  simp only [mem_kuranishiZeroSet, kuranishi_thickenedToFamily]

/-- **The map at a parameter commutes with the footprint maps**: for `A ⊆ B`, the footprint map
of the family at the image of a point of the zero set is the image of its footprint. -/
theorem footprintMap_thickenedToFamily {B : Finset (Datum I M g n)} (h : A ⊆ B)
    (c : kuranishiZeroSet
      (fun J α ↦ kuranishi (Jfam := fun _ : PUnit ↦ Jfam p) (β := β) J α) A B) :
    footprintMap (Jfam := Jfam) h
        ⟨thickenedToFamily B p c.val, thickenedToFamily_mem_kuranishiZeroSet_iff p |>.mpr
          c.property⟩ =
      thickenedToFamily A p (footprintMap h c) := by
  obtain ⟨c, hc⟩ := c
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx =>
    simp only [thickenedToFamily_mk, footprintMap_mk, ThickenedMap.toFamily_restrict]

/-- **The map at a parameter commutes with the footprint maps between zero sets**: for
`A ⊆ C ⊆ B`. -/
theorem footprintMapZeroSet_thickenedToFamily {B C : Finset (Datum I M g n)} (hAC : A ⊆ C)
    (hCB : C ⊆ B) (c : kuranishiZeroSet
      (fun J α ↦ kuranishi (Jfam := fun _ : PUnit ↦ Jfam p) (β := β) J α) A B) :
    (footprintMapZeroSet (Jfam := Jfam) hAC hCB
        ⟨thickenedToFamily B p c.val, thickenedToFamily_mem_kuranishiZeroSet_iff p |>.mpr
          c.property⟩ : thickened Jfam g n β C) =
      thickenedToFamily C p (footprintMapZeroSet hAC hCB c) := by
  rw [coe_footprintMapZeroSet, coe_footprintMapZeroSet]
  exact footprintMap_thickenedToFamily p hCB ⟨c.val, _⟩

/-- **The graph maps at a parameter**: the graph of the image of a point under the map at `p` is
`p` followed by the image in the charts and the vectors of the graph of that point. -/
theorem graph_thickenedToFamily (c : thickened (fun _ : PUnit ↦ Jfam p) g n β A) :
    graph Jfam β A (thickenedToFamily A p c) = (p, (graph (fun _ : PUnit ↦ Jfam p) β A c).2) := by
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx => rw [thickenedToFamily_mk, graph_mk, graph_mk, ThickenedMap.toFamily_graph]

/-- The graph of a point of the thickened space of the constant family at `p` is the point of
`PUnit` followed by the image in the charts and the vectors of the graph of its image. -/
theorem graph_eq_graph_thickenedToFamily (c : thickened (fun _ : PUnit ↦ Jfam p) g n β A) :
    graph (fun _ : PUnit ↦ Jfam p) β A c =
      (PUnit.unit, (graph Jfam β A (thickenedToFamily A p c)).2) := by
  rw [graph_thickenedToFamily]

/-! ### The homeomorphism -/

variable [TopologicalSpace P]

/-- **The map at a parameter commutes with the action** `act` of the groups of the data. -/
theorem thickenedToFamily_act (γ : (α : A) → α.val.Γ)
    (c : thickened (fun _ : PUnit ↦ Jfam p) g n β A) :
    thickenedToFamily A p (act (fun _ : PUnit ↦ Jfam p) β A γ c) =
      act Jfam β A γ (thickenedToFamily A p c) := by
  rw [act_apply, act_apply, thickenedToFamily_smul]

/-- **The map at a parameter is an embedding** for a set of data that is not empty: through the
graph maps, which are embeddings, it replaces the point of `PUnit` by `p`. -/
theorem isEmbedding_thickenedToFamily (hA : A ≠ ∅) :
    IsEmbedding (thickenedToFamily (Jfam := Jfam) (g := g) (n := n) (β := β) A p) := by
  refine ⟨?_, thickenedToFamily_injective p⟩
  refine (isEmbedding_graph (Jfam := Jfam) (β := β) hA).isInducing.of_comp_iff.mp ?_
  have h : graph Jfam β A ∘ thickenedToFamily A p =
      (fun q ↦ (p, q)) ∘ Prod.snd ∘ graph (fun _ : PUnit ↦ Jfam p) β A :=
    funext (graph_thickenedToFamily p)
  rw [h]
  exact (isEmbedding_prodMkRight p).isInducing.comp
    ((Homeomorph.punitProd _).isInducing.comp (isEmbedding_graph hA).isInducing)

/-- **The thickened space of the constant family at `p` is homeomorphic to the fibre over `p`**,
for a set of data that is not empty: the bijection `thickenedAtParamEquiv` is a homeomorphism onto
the subspace `thickened.param A ⁻¹' {p}` of the thickened space of the family. -/
def thickenedAtParamHomeomorph (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ)
    (β : secondHomology M) {A : Finset (Datum I M g n)} (p : P) (hA : A ≠ ∅) :
    thickened (fun _ : PUnit ↦ Jfam p) g n β A ≃ₜ
      thickened.param (Jfam := Jfam) (β := β) A ⁻¹' {p} :=
  (thickenedAtParamEquiv Jfam g n β A p).toHomeomorphOfIsInducing
    (IsInducing.subtypeVal.of_comp_iff.mp (isEmbedding_thickenedToFamily p hA).isInducing)

@[simp]
theorem toEquiv_thickenedAtParamHomeomorph (hA : A ≠ ∅) :
    (thickenedAtParamHomeomorph Jfam g n β p hA).toEquiv = thickenedAtParamEquiv Jfam g n β A p :=
  (rfl)

@[simp]
theorem coe_thickenedAtParamHomeomorph (hA : A ≠ ∅) :
    ⇑(thickenedAtParamHomeomorph Jfam g n β p hA) = thickenedAtParamEquiv Jfam g n β A p :=
  (rfl)

@[simp]
theorem coe_thickenedAtParamHomeomorph_symm (hA : A ≠ ∅) :
    ⇑(thickenedAtParamHomeomorph Jfam g n β p hA).symm =
      (thickenedAtParamEquiv Jfam g n β A p).symm :=
  (rfl)

end StableMap

end SymplecticGeometry

end
