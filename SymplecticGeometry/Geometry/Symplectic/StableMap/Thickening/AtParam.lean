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
  (`ThickenedMap.fullyFaithfulToFamilyFunctor`), which keeps the finiteness and the triviality of
  automorphism groups (`ThickenedMap.finite_aut_toFamily_iff`,
  `ThickenedMap.subsingleton_aut_toFamily_iff`). Its image is the set of thickened maps with
  parameter `p`: such a map is `toFamily p` of `ThickenedMap.ofFamily`.
* `SymplecticGeometry.StableMap.thickenedToFamily A p`, the induced map of thickened spaces, and
  `SymplecticGeometry.StableMap.thickenedAtParamEquiv`, the bijection onto
  `thickened.param A ⁻¹' {p}`, for every finite set `A` of data.
* The map commutes with the action of the groups of the data (`thickenedToFamily_smul`,
  `thickenedToFamily_act`), with the Kuranishi maps (`kuranishi_thickenedToFamily`,
  `liftKuranishi_thickenedToFamily`), with the footprint maps on the zero sets
  (`footprintMap_thickenedToFamily`, `footprintMapZeroSet_thickenedToFamily`), and with the graph
  maps up to the first coordinate (`graph_thickenedToFamily`).
* The same holds for the relabelled actions, the relabelled Kuranishi maps, the zero sets, the
  footprint maps and the Kuranishi maps of `T \ S` of the unfoldable data of
  `StableMap/Thickening/Unfoldable.lean` (`thickenedToFamily_relabelAct`,
  `relabelKuranishi_liftKuranishi_thickenedToFamily`,
  `thickenedToFamily_mem_kuranishiZeroSet_relabelKuranishi_liftKuranishi_iff`,
  `unfoldableFootprintMap_thickenedToFamily`,
  `kuranishiSdiff_relabelKuranishi_liftKuranishi_thickenedToFamily`).
* `SymplecticGeometry.StableMap.thickenedAtParamHomeomorph`: for `A ≠ ∅` both thickened spaces
  carry the topologies induced by their graph maps, which differ only in the parameter, so the
  bijection is a homeomorphism onto the subspace `thickened.param A ⁻¹' {p}`.

The same holds for the moduli spaces.

* `SymplecticGeometry.StableMap.toFamily p x`: a stable map of the constant family is a stable
  map of `Jfam` with parameter `p`, through a fully faithful functor
  (`SymplecticGeometry.StableMap.fullyFaithfulToFamilyFunctor`) whose image is the set of stable
  maps with parameter `p` (`SymplecticGeometry.StableMap.ofFamily`). The induced map of moduli
  spaces `SymplecticGeometry.StableMap.moduliToFamily p` gives the bijection
  `SymplecticGeometry.StableMap.moduliAtParamEquiv` onto `moduli.param ⁻¹' {p}`, which is
  `thickenedAtParamEquiv` for no data through `thickenedEmptyEquiv`
  (`coe_moduliAtParamEquiv_thickenedEmptyEquiv`).
* `SymplecticGeometry.StableMap.moduliAtParamHomeomorph`: when the points of `P` are closed, this
  bijection is a homeomorphism for the Gromov topologies. The map of moduli spaces is continuous,
  since through the footprint maps from the zero sets of one datum it is the map at `p` of these
  zero sets (`thickenedToFamilyZeroSet`), and it is closed, since that map of zero sets is a
  closed embedding onto the fibre over `p` (`isClosedEmbedding_thickenedToFamilyZeroSet`).
* `SymplecticGeometry.StableMap.isEmbedding_thickenedToFamily_empty`: so the map at a parameter
  for no data is an embedding too, and with `isEmbedding_thickenedToFamily` it is one for every
  set of data (`isEmbedding_thickenedToFamily_of_t1Space`). The bijection `thickenedAtParamEquiv`
  is then a homeomorphism onto the fibre for every set of data
  (`SymplecticGeometry.StableMap.thickenedAtParamHomeomorphOfT1Space`), which for no data
  `thickenedEmptyHomeomorph` carries to `moduliAtParamHomeomorph`
  (`coe_moduliAtParamHomeomorph_thickenedEmptyHomeomorph`).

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

variable {p} {x y : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A}

/-- Read through `toFamily p`, which keeps the curve, the isomorphism of curves of `f : x ⟶ y`
is that of `f`. -/
theorem keepCurveHom_toFamily (h : ∀ x, (toFamily p x).toElements = ((𝟭 _).obj x).toElements)
    (f : x ⟶ y) : keepCurveHom h f = homToElements f := by
  rw [keepCurveHom_def, Functor.id_map]
  -- `eqToHom_refl` applies only up to unfolding `toFamily`, whose curve is that of `x`.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The isomorphism of curves of an arrow `toFamily p x ⟶ toFamily p y`, read as one between the
curves of `x` and `y`, is that of the arrow. -/
theorem eqToHom_comp_homToElements_comp_eqToHom_toFamily
    (h : ∀ x, (toFamily p x).toElements = x.toElements) (f : toFamily p x ⟶ toFamily p y) :
    eqToHom (h x).symm ≫ homToElements f ≫ eqToHom (h y) = homToElements f := by
  -- `eqToHom_refl` applies only up to unfolding `toFamily`, whose curve is that of `x`.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

variable (p) in
/-- **`toFamily p` keeps the curve**: it keeps the smooth nodal map, the presentations and the
vectors, and the parameter of its image is always `p`. -/
theorem keepsCurve_toFamily : KeepsCurve (𝟭 _) (toFamily (Jfam := Jfam) (β := β) (A := A) p) where
  toElements_eq x := congrArg SmoothNodalMap.toElements (toFamily_toSmoothNodalMap p x)
  p_eq _ := (toFamily_p p _).trans (toFamily_p p _).symm
  e_eq f := (toFamily_e p _).trans ((e_eq_of_hom f).trans (toFamily_e p _).symm)
  chartPoint_eq f := by
    rw [keepCurveHom_toFamily]
    exact chartPoint_map_hom_apply f

variable (p) in
/-- **`toFamily p` reflects arrows**: the constant family has one parameter, and the vectors and
the presentations of `x` are those of `toFamily p x`. -/
theorem keepsCurve_toFamily_reflectsArrows :
    (keepsCurve_toFamily (Jfam := Jfam) (β := β) (A := A) p).ReflectsArrows where
  p_eq _ := Subsingleton.elim _ _
  e_eq f := (toFamily_e p _).symm.trans ((e_eq_of_hom f).trans (toFamily_e p _))
  chartPoint_eq f := by
    rw [eqToHom_comp_homToElements_comp_eqToHom_toFamily]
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

variable (Jfam β A p) in
/-- **The functor `toFamilyFunctor` is fully faithful**, since `toFamily p` reflects arrows. -/
def fullyFaithfulToFamilyFunctor : (toFamilyFunctor Jfam β A p).FullyFaithful :=
  (keepsCurve_toFamily_reflectsArrows p).fullyFaithful

instance : (toFamilyFunctor Jfam β A p).Full :=
  (fullyFaithfulToFamilyFunctor Jfam β A p).full

instance : (toFamilyFunctor Jfam β A p).Faithful :=
  (fullyFaithfulToFamilyFunctor Jfam β A p).faithful

variable (p) in
/-- **`toFamily p` keeps the finiteness of the automorphism group**, since `toFamilyFunctor` is
fully faithful. -/
theorem finite_aut_toFamily_iff (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A) :
    Finite (Aut (toFamily p x)) ↔ Finite (Aut x) :=
  (fullyFaithfulToFamilyFunctor Jfam β A p).finite_aut_iff x

variable (p) in
/-- **`toFamily p` keeps the triviality of the automorphism group**, since `toFamilyFunctor` is
fully faithful. -/
theorem subsingleton_aut_toFamily_iff (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β A) :
    Subsingleton (Aut (toFamily p x)) ↔ Subsingleton (Aut x) :=
  (fullyFaithfulToFamilyFunctor Jfam β A p).subsingleton_aut_iff x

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
    fun _ _ _ _ f ↦
      ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _
        ((ThickenedMap.toFamilyFunctor Jfam β A p).map f)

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
  exact ObjectProperty.IsoClasses.mk_eq_mk_of_hom _ _
    ((ThickenedMap.fullyFaithfulToFamilyFunctor Jfam β A p).preimage f)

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

variable (A) in
/-- **The map at a parameter on the zero sets** of the Kuranishi maps of the data of `B` outside
`A`: `thickenedToFamily B p`, which keeps these zero sets
(`thickenedToFamily_mem_kuranishiZeroSet_iff`). -/
def thickenedToFamilyZeroSet {B : Finset (Datum I M g n)} :
    kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := fun _ : PUnit ↦ Jfam p) (β := β) J α) A B →
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := Jfam) (β := β) J α) A B :=
  fun c ↦ ⟨thickenedToFamily B p c.val,
    (thickenedToFamily_mem_kuranishiZeroSet_iff p).mpr c.property⟩

@[simp]
theorem coe_thickenedToFamilyZeroSet {B : Finset (Datum I M g n)}
    (c : kuranishiZeroSet
      (fun J α ↦ kuranishi (Jfam := fun _ : PUnit ↦ Jfam p) (β := β) J α) A B) :
    (thickenedToFamilyZeroSet A p c : thickened Jfam g n β B) = thickenedToFamily B p c.val :=
  (rfl)

/-- `thickenedToFamilyZeroSet` on classes: the class of a thickened map `x` of the zero set goes
to the class of `ThickenedMap.toFamily p x`. -/
theorem thickenedToFamilyZeroSet_mk {B : Finset (Datum I M g n)}
    (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β B) (hx : Finite (Aut x))
    (hc : ObjectProperty.IsoClasses.mk x hx ∈
      kuranishiZeroSet (fun J α ↦ kuranishi (Jfam := fun _ : PUnit ↦ Jfam p) (β := β) J α) A B) :
    thickenedToFamilyZeroSet A p ⟨ObjectProperty.IsoClasses.mk x hx, hc⟩ =
      ⟨ObjectProperty.IsoClasses.mk (ThickenedMap.toFamily p x)
          ((ThickenedMap.finite_aut_toFamily_iff p x).mpr hx),
        thickenedToFamily_mk p x hx ▸ (thickenedToFamily_mem_kuranishiZeroSet_iff p).mpr hc⟩ :=
  Subtype.ext (thickenedToFamily_mk p x hx)

/-- The image of `thickenedToFamilyZeroSet A p` is the set of points of parameter `p`. -/
theorem range_thickenedToFamilyZeroSet {B : Finset (Datum I M g n)} :
    Set.range (thickenedToFamilyZeroSet (Jfam := Jfam) (β := β) A p (B := B)) =
      (fun c ↦ thickened.param B c.val) ⁻¹' {p} := by
  refine Set.Subset.antisymm ?_ fun c hc ↦ ?_
  · rintro _ ⟨c, rfl⟩
    rw [Set.mem_preimage, coe_thickenedToFamilyZeroSet, thickened.param_thickenedToFamily,
      Set.mem_singleton_iff]
  have hc' : c.val ∈ thickened.param B ⁻¹' {p} := hc
  rw [← range_thickenedToFamily] at hc'
  obtain ⟨w, hw⟩ := hc'
  have hw' : w ∈ kuranishiZeroSet
      (fun J α ↦ kuranishi (Jfam := fun _ : PUnit ↦ Jfam p) (β := β) J α) A B :=
    (thickenedToFamily_mem_kuranishiZeroSet_iff p).mp (hw ▸ c.property)
  exact ⟨⟨w, hw'⟩, Subtype.ext (by rw [coe_thickenedToFamilyZeroSet, hw])⟩

/-- **The map at a parameter commutes with the footprint maps**: for `A ⊆ B`, the footprint map
of the family at the image of a point of the zero set is the image of its footprint. -/
theorem footprintMap_thickenedToFamily {B : Finset (Datum I M g n)} (h : A ⊆ B)
    (c : kuranishiZeroSet
      (fun J α ↦ kuranishi (Jfam := fun _ : PUnit ↦ Jfam p) (β := β) J α) A B) :
    footprintMap h (thickenedToFamilyZeroSet A p c) = thickenedToFamily A p (footprintMap h c) := by
  obtain ⟨c, hc⟩ := c
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx =>
    simp only [thickenedToFamilyZeroSet_mk, thickenedToFamily_mk, footprintMap_mk,
      ThickenedMap.toFamily_restrict]

/-- **The map at a parameter commutes with the footprint maps between zero sets**: for
`A ⊆ C ⊆ B`. -/
theorem footprintMapZeroSet_thickenedToFamily {B C : Finset (Datum I M g n)} (hAC : A ⊆ C)
    (hCB : C ⊆ B) (c : kuranishiZeroSet
      (fun J α ↦ kuranishi (Jfam := fun _ : PUnit ↦ Jfam p) (β := β) J α) A B) :
    (footprintMapZeroSet hAC hCB (thickenedToFamilyZeroSet A p c) : thickened Jfam g n β C) =
      thickenedToFamily C p (footprintMapZeroSet hAC hCB c) := by
  rw [coe_footprintMapZeroSet, coe_footprintMapZeroSet, ← footprintMap_thickenedToFamily]
  exact congrArg (footprintMap hCB) (Subtype.ext (by simp only [coe_thickenedToFamilyZeroSet]))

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

/-! ### The moduli space -/

section Moduli

/-- **A stable map of the constant family at `p`, as a stable map of the family**: the same smooth
nodal map, with parameter `p`. It is pseudoholomorphic for `Jfam p`, as `x` is. -/
-- Exposed, as `ThickenedMap.toFamily` is, so that the curve of `toFamily p x` is that of `x` in
-- the types of its fields.
@[expose] def toFamily (x : StableMap (fun _ : PUnit ↦ Jfam p) g n β) : StableMap Jfam g n β where
  toSmoothNodalMap := x.toSmoothNodalMap
  p := p
  isPseudoholomorphic := x.isPseudoholomorphic
  finite_isotropy := x.finite_isotropy

@[simp]
theorem toFamily_toSmoothNodalMap (x : StableMap (fun _ : PUnit ↦ Jfam p) g n β) :
    (toFamily p x).toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

@[simp]
theorem toFamily_p (x : StableMap (fun _ : PUnit ↦ Jfam p) g n β) : (toFamily p x).p = p :=
  (rfl)

/-- **The stable map of the constant family at `p`** of a stable map `x` of the family with
parameter `p`: the same smooth nodal map. It is pseudoholomorphic for `Jfam p` since `x.p = p`. -/
@[expose] def ofFamily (x : StableMap Jfam g n β) (hx : x.p = p) :
    StableMap (fun _ : PUnit ↦ Jfam p) g n β where
  toSmoothNodalMap := x.toSmoothNodalMap
  p := PUnit.unit
  isPseudoholomorphic := hx ▸ x.isPseudoholomorphic
  finite_isotropy := x.finite_isotropy

@[simp]
theorem ofFamily_toSmoothNodalMap (x : StableMap Jfam g n β) (hx : x.p = p) :
    (ofFamily p x hx).toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

/-- A stable map of the family with parameter `p` is the image under `toFamily p` of its stable
map of the constant family. -/
@[simp]
theorem toFamily_ofFamily (x : StableMap Jfam g n β) (hx : x.p = p) :
    toFamily p (ofFamily p x hx) = x :=
  StableMap.ext (by rw [toFamily_toSmoothNodalMap, ofFamily_toSmoothNodalMap])
    (by rw [toFamily_p, hx])

@[simp]
theorem ofFamily_toFamily (x : StableMap (fun _ : PUnit ↦ Jfam p) g n β) :
    ofFamily p (toFamily p x) rfl = x :=
  StableMap.ext ((ofFamily_toSmoothNodalMap p _ _).trans (toFamily_toSmoothNodalMap p x))
    (Subsingleton.elim _ _)

section Hom

variable {p} {x y z : StableMap (fun _ : PUnit ↦ Jfam p) g n β}

/-- An arrow of stable maps of the constant family is an arrow between their images under
`toFamily p`, with the same arrow of the map groupoid. -/
def toFamilyHom (f : x ⟶ y) : toFamily p x ⟶ toFamily p y :=
  homMk rfl (homToElements f : x.toElements ⟶ y.toElements)

@[simp]
theorem homToElements_toFamilyHom (f : x ⟶ y) : homToElements (toFamilyHom f) = homToElements f :=
  homToElements_homMk _ _

/-- An arrow between the images under `toFamily p` of two stable maps of the constant family is
an arrow between them, with the same arrow of the map groupoid. -/
def homOfToFamilyHom (f : toFamily p x ⟶ toFamily p y) : x ⟶ y :=
  homMk (Subsingleton.elim _ _)
    (homToElements f : (toFamily p x).toElements ⟶ (toFamily p y).toElements)

@[simp]
theorem homToElements_homOfToFamilyHom (f : toFamily p x ⟶ toFamily p y) :
    homToElements (homOfToFamilyHom f) = homToElements f :=
  homToElements_homMk _ _

@[simp]
theorem toFamilyHom_id (x : StableMap (fun _ : PUnit ↦ Jfam p) g n β) :
    toFamilyHom (𝟙 x) = 𝟙 (toFamily p x) :=
  hom_ext (by
    rw [homToElements_toFamilyHom, homToElements_id, homToElements_id]
    -- The identity of `x.toElements` is that of `(toFamily p x).toElements`
    -- (`toFamily_toSmoothNodalMap`), which occurs in its type, so that lemma cannot rewrite it.
    rfl)

@[simp]
theorem toFamilyHom_comp (f : x ⟶ y) (f' : y ⟶ z) :
    toFamilyHom (f ≫ f') = toFamilyHom f ≫ toFamilyHom f' :=
  hom_ext (by
    simp only [homToElements_toFamilyHom, homToElements_comp]
    -- The composite is the same on both sides; the objects of the map groupoid of
    -- `toFamily p x` and `x` agree only by definition (`toFamily_toSmoothNodalMap`).
    rfl)

@[simp]
theorem toFamilyHom_homOfToFamilyHom (f : toFamily p x ⟶ toFamily p y) :
    toFamilyHom (homOfToFamilyHom f) = f :=
  hom_ext (by rw [homToElements_toFamilyHom, homToElements_homOfToFamilyHom])

@[simp]
theorem homOfToFamilyHom_toFamilyHom (f : x ⟶ y) : homOfToFamilyHom (toFamilyHom f) = f :=
  hom_ext (by rw [homToElements_homOfToFamilyHom, homToElements_toFamilyHom])

variable (Jfam β p) in
/-- The functor from the groupoid of stable maps of the constant family at `p` to that of the
family: it sends `x` to `toFamily p x` and an arrow `f` to `toFamilyHom f`. -/
@[expose, simps]
def toFamilyFunctor : StableMap (fun _ : PUnit ↦ Jfam p) g n β ⥤ StableMap Jfam g n β where
  obj := toFamily p
  map := toFamilyHom
  map_id := toFamilyHom_id
  map_comp := toFamilyHom_comp

variable (Jfam β p) in
/-- **The functor `toFamilyFunctor` is fully faithful**: an arrow between the images of two
stable maps of the constant family is the image of exactly one arrow between them, namely
`homOfToFamilyHom f`. -/
def fullyFaithfulToFamilyFunctor :
    (toFamilyFunctor (g := g) (n := n) Jfam β p).FullyFaithful where
  preimage := homOfToFamilyHom
  map_preimage := toFamilyHom_homOfToFamilyHom
  preimage_map := homOfToFamilyHom_toFamilyHom

instance : (toFamilyFunctor (g := g) (n := n) Jfam β p).Full :=
  (fullyFaithfulToFamilyFunctor Jfam β p).full

instance : (toFamilyFunctor (g := g) (n := n) Jfam β p).Faithful :=
  (fullyFaithfulToFamilyFunctor Jfam β p).faithful

end Hom

/-- **The map of moduli spaces at a parameter**: the class of a stable map `x` of the constant
family at `p` goes to the class of `toFamily p x` in the moduli space of the family
(`moduliToFamily_mk`). -/
def moduliToFamily : moduli (fun _ : PUnit ↦ Jfam p) g n β → moduli Jfam g n β :=
  Groupoid.IsoClasses.lift (fun x ↦ Groupoid.IsoClasses.mk (toFamily p x))
    fun _ _ f ↦ Groupoid.IsoClasses.mk_eq_mk_of_hom (toFamilyHom f)

@[simp]
theorem moduliToFamily_mk (x : StableMap (fun _ : PUnit ↦ Jfam p) g n β) :
    moduliToFamily p (Groupoid.IsoClasses.mk x) = Groupoid.IsoClasses.mk (toFamily p x) :=
  Groupoid.IsoClasses.lift_mk _ _ x

/-- The image of a point under `moduliToFamily p` has parameter `p`. -/
@[simp]
theorem moduli.param_moduliToFamily (c : moduli (fun _ : PUnit ↦ Jfam p) g n β) :
    (moduliToFamily p c).param = p := by
  induction c using Groupoid.IsoClasses.ind with
  | h x => rw [moduliToFamily_mk, moduli.param_mk, toFamily_p]

/-- Distinct points of the moduli space of the constant family at `p` have distinct images, since
`toFamilyFunctor` is full. -/
theorem moduliToFamily_injective :
    Function.Injective (moduliToFamily (Jfam := Jfam) (g := g) (n := n) (β := β) p) := by
  intro c c' h
  induction c using Groupoid.IsoClasses.ind with | h x => ?_
  induction c' using Groupoid.IsoClasses.ind with | h y => ?_
  rw [moduliToFamily_mk, moduliToFamily_mk, Groupoid.IsoClasses.mk_eq_mk_iff] at h
  obtain ⟨f⟩ := h
  exact Groupoid.IsoClasses.mk_eq_mk_of_hom (homOfToFamilyHom f)

/-- The image of `moduliToFamily p` is the set of points of parameter `p`. -/
theorem range_moduliToFamily :
    Set.range (moduliToFamily (Jfam := Jfam) (g := g) (n := n) (β := β) p) =
      moduli.param ⁻¹' {p} := by
  refine Set.Subset.antisymm ?_ fun c hc ↦ ?_
  · rintro _ ⟨c, rfl⟩
    exact moduli.param_moduliToFamily p c
  induction c using Groupoid.IsoClasses.ind with | h x => ?_
  have hp : x.p = p := by
    simpa only [Set.mem_preimage, moduli.param_mk, Set.mem_singleton_iff] using hc
  exact ⟨Groupoid.IsoClasses.mk (ofFamily p x hp), by rw [moduliToFamily_mk, toFamily_ofFamily]⟩

/-- **The moduli space of the constant family at `p` is the fibre over `p`**: the bijection from
the moduli space of `fun _ : PUnit ↦ Jfam p` onto the points of the moduli space of `Jfam` with
parameter `p`, given by `moduliToFamily p`. -/
def moduliAtParamEquiv (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ)
    (β : secondHomology M) (p : P) :
    moduli (fun _ : PUnit ↦ Jfam p) g n β ≃
      moduli.param (Jfam := Jfam) (g := g) (n := n) (β := β) ⁻¹' {p} :=
  (Equiv.ofInjective _ (moduliToFamily_injective p)).trans
    (_root_.Set.equivOfEq (range_moduliToFamily p))

@[simp]
theorem coe_moduliAtParamEquiv_apply (c : moduli (fun _ : PUnit ↦ Jfam p) g n β) :
    (moduliAtParamEquiv Jfam g n β p c : moduli Jfam g n β) = moduliToFamily p c :=
  (rfl)

/-- The bijection `moduliAtParamEquiv` on classes. -/
@[simp]
theorem moduliAtParamEquiv_mk (x : StableMap (fun _ : PUnit ↦ Jfam p) g n β) :
    moduliAtParamEquiv Jfam g n β p (Groupoid.IsoClasses.mk x) =
      ⟨Groupoid.IsoClasses.mk (toFamily p x),
        by rw [Set.mem_preimage, moduli.param_mk, toFamily_p, Set.mem_singleton_iff]⟩ :=
  Subtype.ext (moduliToFamily_mk p x)

/-- The inverse of `moduliAtParamEquiv` on classes: the class of a stable map `x` of the family
with parameter `p` goes to the class of `ofFamily p x`. -/
theorem moduliAtParamEquiv_symm_mk (x : StableMap Jfam g n β)
    (hp : Groupoid.IsoClasses.mk x ∈ moduli.param ⁻¹' {p}) :
    (moduliAtParamEquiv Jfam g n β p).symm ⟨Groupoid.IsoClasses.mk x, hp⟩ =
      Groupoid.IsoClasses.mk (ofFamily p x
        (by simpa only [Set.mem_preimage, moduli.param_mk, Set.mem_singleton_iff] using hp)) := by
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (by rw [coe_moduliAtParamEquiv_apply, moduliToFamily_mk, toFamily_ofFamily])

/-- The image under `toFamily p` of the stable map of a thickened map for no data is the stable
map of its image under `ThickenedMap.toFamily p`. -/
theorem toFamily_toStableMap
    (x : ThickenedMap (fun _ : PUnit ↦ Jfam p) β (∅ : Finset (Datum I M g n)))
    (hx : Finite (Aut x)) :
    toFamily p (x.toStableMap hx) =
      (ThickenedMap.toFamily p x).toStableMap ((ThickenedMap.finite_aut_toFamily_iff p x).mpr hx) :=
  StableMap.ext
    (by rw [toFamily_toSmoothNodalMap, ThickenedMap.toStableMap_toSmoothNodalMap,
      ThickenedMap.toStableMap_toSmoothNodalMap, ThickenedMap.toFamily_toSmoothNodalMap])
    (by rw [ThickenedMap.toStableMap_p, toFamily_p, ThickenedMap.toFamily_p])

/-- **The maps at a parameter of the thickened space of no data and of the moduli space agree**
through `thickenedEmptyEquiv`. -/
theorem thickenedEmptyEquiv_thickenedToFamily
    (c : thickened (fun _ : PUnit ↦ Jfam p) g n β ∅) :
    thickenedEmptyEquiv Jfam g n β (thickenedToFamily ∅ p c) =
      moduliToFamily p (thickenedEmptyEquiv (fun _ : PUnit ↦ Jfam p) g n β c) := by
  induction c using ObjectProperty.IsoClasses.ind with
  | h x hx =>
    rw [thickenedToFamily_mk, thickenedEmptyEquiv_mk, thickenedEmptyEquiv_mk, moduliToFamily_mk,
      toFamily_toStableMap]

/-- The bijection `moduliAtParamEquiv` is that of the thickened spaces of no data,
`thickenedAtParamEquiv`, through `thickenedEmptyEquiv`. -/
theorem coe_moduliAtParamEquiv_thickenedEmptyEquiv
    (c : thickened (fun _ : PUnit ↦ Jfam p) g n β ∅) :
    (moduliAtParamEquiv Jfam g n β p (thickenedEmptyEquiv (fun _ : PUnit ↦ Jfam p) g n β c) :
        moduli Jfam g n β) =
      thickenedEmptyEquiv Jfam g n β (thickenedAtParamEquiv Jfam g n β ∅ p c) := by
  rw [coe_moduliAtParamEquiv_apply, coe_thickenedAtParamEquiv_apply,
    thickenedEmptyEquiv_thickenedToFamily]

/-- The footprint map to the thickened space of no data, read in the moduli space, commutes with
the maps at a parameter. -/
theorem thickenedEmptyEquiv_footprintMap_thickenedToFamilyZeroSet {B : Finset (Datum I M g n)}
    (c : kuranishiZeroSet
      (fun J α ↦ kuranishi (Jfam := fun _ : PUnit ↦ Jfam p) (β := β) J α) ∅ B) :
    thickenedEmptyEquiv Jfam g n β
        (footprintMap (Finset.empty_subset B) (thickenedToFamilyZeroSet ∅ p c)) =
      moduliToFamily p (thickenedEmptyEquiv (fun _ : PUnit ↦ Jfam p) g n β
        (footprintMap (Finset.empty_subset B) c)) := by
  rw [footprintMap_thickenedToFamily, thickenedEmptyEquiv_thickenedToFamily]

end Moduli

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

/-! ### The relabelled Kuranishi maps of the unfoldable data -/

section Unfoldable

open scoped UnfoldableDatum
open ImplicitAtlas

variable {𝒰 : ∀ r, Set (CurveChart g n r)} {S T : Finset (UnfoldableDatum I M 𝒰)}

omit [TopologicalSpace P] in
/-- A point lies in a zero set of the relabelled Kuranishi maps of the unfoldable data exactly when
its image under the map at a parameter does (`thickenedToFamily_mem_kuranishiZeroSet_iff`). -/
theorem thickenedToFamily_mem_kuranishiZeroSet_relabelKuranishi_liftKuranishi_iff
    {c : thickened (fun _ : PUnit ↦ Jfam p) g n β (T.map (Function.Embedding.subtype _))} :
    thickenedToFamily _ p c ∈ 𝒵[Jfam, β] S T ↔ c ∈ 𝒵[fun _ : PUnit ↦ Jfam p, β] S T := by
  rw [kuranishiZeroSet_relabelKuranishi_liftKuranishi,
    kuranishiZeroSet_relabelKuranishi_liftKuranishi]
  exact thickenedToFamily_mem_kuranishiZeroSet_iff p

/-- **The map at a parameter commutes with the footprint maps of the unfoldable data**
(`footprintMap_thickenedToFamily`). -/
theorem unfoldableFootprintMap_thickenedToFamily (h : S ⊆ T)
    (c : 𝒵[fun _ : PUnit ↦ Jfam p, β] S T) :
    unfoldableFootprintMap h ⟨thickenedToFamily _ p c.val,
        (thickenedToFamily_mem_kuranishiZeroSet_relabelKuranishi_liftKuranishi_iff p).2
          c.property⟩ =
      thickenedToFamily _ p (unfoldableFootprintMap h c) := by
  rw [unfoldableFootprintMap_apply, unfoldableFootprintMap_apply,
    ← footprintMap_thickenedToFamily]
  exact congrArg _ (Subtype.ext (by rw [coe_thickenedToFamilyZeroSet]))

/-- **The map at a parameter commutes with the relabelled actions** of the groups of the
unfoldable data (`thickenedToFamily_smul`). -/
theorem thickenedToFamily_relabelAct (γ : (α : S) → α.val.val.Γ)
    (c : thickened (fun _ : PUnit ↦ Jfam p) g n β (S.map (Function.Embedding.subtype _))) :
    thickenedToFamily _ p
        (relabelAct (Function.Embedding.subtype _) (act (fun _ : PUnit ↦ Jfam p) β) S γ c) =
      relabelAct (Function.Embedding.subtype _) (act Jfam β) S γ (thickenedToFamily _ p c) := by
  rw [relabelAct_act_apply, relabelAct_act_apply, thickenedToFamily_smul]

omit [TopologicalSpace P] in
/-- **The map at a parameter commutes with the relabelled Kuranishi maps** of the unfoldable data
(`liftKuranishi_thickenedToFamily`). -/
theorem relabelKuranishi_liftKuranishi_thickenedToFamily (α : S)
    (c : thickened (fun _ : PUnit ↦ Jfam p) g n β (S.map (Function.Embedding.subtype _))) :
    𝒦[Jfam, β] S α (thickenedToFamily _ p c) = 𝒦[fun _ : PUnit ↦ Jfam p, β] S α c := by
  rw [relabelKuranishi_apply, relabelKuranishi_apply, liftKuranishi_thickenedToFamily]

omit [TopologicalSpace P] in
/-- **The map at a parameter commutes with the relabelled Kuranishi maps of `T \ S`** of the
unfoldable data (`kuranishi_thickenedToFamily`). -/
theorem kuranishiSdiff_relabelKuranishi_liftKuranishi_thickenedToFamily
    [DecidableEq (UnfoldableDatum I M 𝒰)]
    (c : thickened (fun _ : PUnit ↦ Jfam p) g n β (T.map (Function.Embedding.subtype _))) :
    kuranishiSdiff (E := fun α ↦ ULift (Datum.E (Function.Embedding.subtype _ α))) 𝒦[Jfam, β]
        S T (thickenedToFamily _ p c) =
      kuranishiSdiff (E := fun α ↦ ULift (Datum.E (Function.Embedding.subtype _ α)))
        𝒦[fun _ : PUnit ↦ Jfam p, β] S T c := by
  funext α
  rw [kuranishiSdiff_relabelKuranishi_liftKuranishi, kuranishiSdiff_relabelKuranishi_liftKuranishi,
    kuranishi_thickenedToFamily]

end Unfoldable

/-! ### The moduli space with the Gromov topology -/

/-- `thickenedToFamilyZeroSet A p` is an embedding for a set `B` of data that is not empty. -/
theorem isEmbedding_thickenedToFamilyZeroSet {B : Finset (Datum I M g n)} (hB : B ≠ ∅) :
    IsEmbedding (thickenedToFamilyZeroSet (Jfam := Jfam) (β := β) A p (B := B)) :=
  (isEmbedding_thickenedToFamily p hB).restrict fun _ hc ↦
    (thickenedToFamily_mem_kuranishiZeroSet_iff p).mpr hc

/-- `thickenedToFamilyZeroSet A p` is a closed embedding for a set `B` of data that is not
empty, when the points of `P` are closed: its image is the fibre over `p` of the parameter. -/
theorem isClosedEmbedding_thickenedToFamilyZeroSet [T1Space P] {B : Finset (Datum I M g n)}
    (hB : B ≠ ∅) :
    IsClosedEmbedding (thickenedToFamilyZeroSet (Jfam := Jfam) (β := β) A p (B := B)) := by
  refine ⟨isEmbedding_thickenedToFamilyZeroSet p hB, ?_⟩
  rw [range_thickenedToFamilyZeroSet]
  exact isClosed_singleton.preimage (thickened.continuous_param.comp continuous_subtypeVal)

/-- **The map of moduli spaces at a parameter is continuous** for the Gromov topologies: through
the footprint maps from the zero sets of one datum, it is the map at `p` of these zero sets. -/
theorem continuous_moduliToFamily :
    Continuous (moduliToFamily (Jfam := Jfam) (g := g) (n := n) (β := β) p) := by
  refine continuous_moduli_iff.mpr fun α ↦ ?_
  simp only [← thickenedEmptyEquiv_footprintMap_thickenedToFamilyZeroSet]
  exact (continuous_thickenedEmptyEquiv_footprintMap α).comp
    (isEmbedding_thickenedToFamilyZeroSet p (Finset.singleton_nonempty α).ne_empty).continuous

/-- **The map of moduli spaces at a parameter is closed**, when the points of `P` are closed:
the preimage of the image of a closed set under a footprint map from a zero set of one datum is
the image of its preimage under the closed embedding `thickenedToFamilyZeroSet`. -/
theorem isClosedMap_moduliToFamily [T1Space P] :
    IsClosedMap (moduliToFamily (Jfam := Jfam) (g := g) (n := n) (β := β) p) := by
  intro C hC
  refine isClosed_moduli_iff.mpr fun α ↦ ?_
  have h : (fun z ↦ thickenedEmptyEquiv Jfam g n β (footprintMap (Finset.empty_subset {α}) z)) ⁻¹'
        (moduliToFamily p '' C) =
      thickenedToFamilyZeroSet ∅ p '' ((fun z ↦ thickenedEmptyEquiv (fun _ : PUnit ↦ Jfam p)
        g n β (footprintMap (Finset.empty_subset {α}) z)) ⁻¹' C) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨c, hc, hcz⟩
      have hz : z ∈ Set.range (thickenedToFamilyZeroSet ∅ p) := by
        have hp := congrArg moduli.param hcz
        rw [moduli.param_moduliToFamily, moduli.param_thickenedEmptyEquiv,
          thickened.param_footprintMap] at hp
        rw [range_thickenedToFamilyZeroSet, Set.mem_preimage, Set.mem_singleton_iff, hp]
      obtain ⟨w, rfl⟩ := hz
      refine ⟨w, ?_, rfl⟩
      rw [thickenedEmptyEquiv_footprintMap_thickenedToFamilyZeroSet] at hcz
      rwa [← moduliToFamily_injective p hcz]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, hw, (thickenedEmptyEquiv_footprintMap_thickenedToFamilyZeroSet p w).symm⟩
  rw [h]
  exact (isClosedEmbedding_thickenedToFamilyZeroSet p (Finset.singleton_nonempty α).ne_empty
    ).isClosedMap _ (hC.preimage (continuous_thickenedEmptyEquiv_footprintMap α))

/-- **The map of moduli spaces at a parameter is a closed embedding**, when the points of `P` are
closed. -/
theorem isClosedEmbedding_moduliToFamily [T1Space P] :
    IsClosedEmbedding (moduliToFamily (Jfam := Jfam) (g := g) (n := n) (β := β) p) :=
  .of_continuous_injective_isClosedMap (continuous_moduliToFamily p) (moduliToFamily_injective p)
    (isClosedMap_moduliToFamily p)

/-- **The moduli space of the constant family at `p` is homeomorphic to the fibre over `p`**, with
the Gromov topologies, when the points of `P` are closed: the bijection `moduliAtParamEquiv` is a
homeomorphism onto the subspace `moduli.param ⁻¹' {p}` of the moduli space of the family. -/
def moduliAtParamHomeomorph [T1Space P] (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ)
    (β : secondHomology M) (p : P) :
    moduli (fun _ : PUnit ↦ Jfam p) g n β ≃ₜ
      moduli.param (Jfam := Jfam) (g := g) (n := n) (β := β) ⁻¹' {p} :=
  (moduliAtParamEquiv Jfam g n β p).toHomeomorphOfIsInducing
    (IsInducing.subtypeVal.of_comp_iff.mp (isClosedEmbedding_moduliToFamily p).isInducing)

section T1

variable [T1Space P]

@[simp]
theorem toEquiv_moduliAtParamHomeomorph :
    (moduliAtParamHomeomorph Jfam g n β p).toEquiv = moduliAtParamEquiv Jfam g n β p :=
  (rfl)

@[simp]
theorem coe_moduliAtParamHomeomorph :
    ⇑(moduliAtParamHomeomorph Jfam g n β p) = moduliAtParamEquiv Jfam g n β p :=
  (rfl)

@[simp]
theorem coe_moduliAtParamHomeomorph_symm :
    ⇑(moduliAtParamHomeomorph Jfam g n β p).symm = (moduliAtParamEquiv Jfam g n β p).symm :=
  (rfl)

/-- **The map at a parameter is an embedding for no data**, when the points of `P` are closed:
through `thickenedEmptyHomeomorph`, it is the map of moduli spaces at `p`. -/
theorem isEmbedding_thickenedToFamily_empty :
    IsEmbedding (thickenedToFamily (Jfam := Jfam) (g := g) (n := n) (β := β) ∅ p) := by
  have h : thickenedToFamily (Jfam := Jfam) (g := g) (n := n) (β := β) ∅ p =
      (thickenedEmptyHomeomorph Jfam g n β).symm ∘ moduliToFamily p ∘
        thickenedEmptyHomeomorph (fun _ : PUnit ↦ Jfam p) g n β := by
    funext c
    rw [Function.comp_apply, Function.comp_apply, coe_thickenedEmptyHomeomorph,
      coe_thickenedEmptyHomeomorph_symm, ← thickenedEmptyEquiv_thickenedToFamily,
      Equiv.symm_apply_apply]
  rw [h]
  exact (thickenedEmptyHomeomorph Jfam g n β).symm.isEmbedding.comp
    ((isClosedEmbedding_moduliToFamily p).isEmbedding.comp
      (thickenedEmptyHomeomorph _ g n β).isEmbedding)

/-- **The map at a parameter is an embedding** for every set of data, empty or not, when the
points of `P` are closed (`isEmbedding_thickenedToFamily`, `isEmbedding_thickenedToFamily_empty`).
-/
theorem isEmbedding_thickenedToFamily_of_t1Space :
    IsEmbedding (thickenedToFamily (Jfam := Jfam) (g := g) (n := n) (β := β) A p) := by
  rcases eq_or_ne A ∅ with rfl | hA
  · exact isEmbedding_thickenedToFamily_empty p
  · exact isEmbedding_thickenedToFamily p hA

/-- **The thickened space of the constant family at `p` is homeomorphic to the fibre over `p`**,
for every set of data, empty or not, when the points of `P` are closed: the bijection
`thickenedAtParamEquiv` is a homeomorphism onto the subspace `thickened.param A ⁻¹' {p}` of the
thickened space of the family. -/
def thickenedAtParamHomeomorphOfT1Space (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ)
    (β : secondHomology M) (A : Finset (Datum I M g n)) (p : P) :
    thickened (fun _ : PUnit ↦ Jfam p) g n β A ≃ₜ
      thickened.param (Jfam := Jfam) (β := β) A ⁻¹' {p} :=
  (thickenedAtParamEquiv Jfam g n β A p).toHomeomorphOfIsInducing
    (IsInducing.subtypeVal.of_comp_iff.mp (isEmbedding_thickenedToFamily_of_t1Space p).isInducing)

@[simp]
theorem toEquiv_thickenedAtParamHomeomorphOfT1Space :
    (thickenedAtParamHomeomorphOfT1Space Jfam g n β A p).toEquiv =
      thickenedAtParamEquiv Jfam g n β A p :=
  (rfl)

@[simp]
theorem coe_thickenedAtParamHomeomorphOfT1Space :
    ⇑(thickenedAtParamHomeomorphOfT1Space Jfam g n β A p) = thickenedAtParamEquiv Jfam g n β A p :=
  (rfl)

@[simp]
theorem coe_thickenedAtParamHomeomorphOfT1Space_symm :
    ⇑(thickenedAtParamHomeomorphOfT1Space Jfam g n β A p).symm =
      (thickenedAtParamEquiv Jfam g n β A p).symm :=
  (rfl)

/-- The homeomorphism `moduliAtParamHomeomorph` is `thickenedAtParamHomeomorphOfT1Space` for no
data through `thickenedEmptyHomeomorph`. -/
theorem coe_moduliAtParamHomeomorph_thickenedEmptyHomeomorph
    (c : thickened (fun _ : PUnit ↦ Jfam p) g n β ∅) :
    (moduliAtParamHomeomorph Jfam g n β p
        (thickenedEmptyHomeomorph (fun _ : PUnit ↦ Jfam p) g n β c) : moduli Jfam g n β) =
      thickenedEmptyHomeomorph Jfam g n β
        (thickenedAtParamHomeomorphOfT1Space Jfam g n β ∅ p c) := by
  rw [coe_moduliAtParamHomeomorph, coe_thickenedEmptyHomeomorph, coe_thickenedEmptyHomeomorph,
    coe_thickenedAtParamHomeomorphOfT1Space, coe_moduliAtParamEquiv_thickenedEmptyEquiv]

end T1

end StableMap

end SymplecticGeometry

end
