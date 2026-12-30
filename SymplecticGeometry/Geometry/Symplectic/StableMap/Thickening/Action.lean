/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.KeepCurve
public import TauCeti.RepresentationTheory.Continuous.Intertwining
public import TauCeti.RepresentationTheory.Pi.External
import SymplecticGeometry.CategoryTheory.Endomorphism

/-!
# The action of the groups of the data on thickened maps

This file defines the action of the groups of the thickening data on the thickened maps
(`SymplecticGeometry.StableMap.ThickenedMap`) and on the thickened spaces
(`SymplecticGeometry.StableMap.thickened`) of `StableMap/Thickening.lean`
([Pardon2016], Definition 9.2.4).

A family `γ` of elements of the groups of the data acts on the thickened maps (an `SMul`
instance): `γ α` acts on the presentation at each datum `α` (`ThickenedMap.smul_presentation`),
moving `b α` by `γ α` and composing `φ α` with the isomorphism of fibres
`CurveChart.fibreIso (γ α) (b α)`, and `α.ρ (γ α)` acts on `e α`. On the vectors, this is the
continuous linear equivalence
`(Representation.externalPi fun α ↦ α.val.ρ).toContinuousLinearEquiv γ` given by Tau Ceti's
external product of the representations of the data
(`ThickenedMap.externalPi_toContinuousLinearEquiv_e`). The thickened equation is kept because
the pullback of the perturbation is invariant
(`SymplecticGeometry.StableMap.Datum.pullback_perturbation_trans_fibreIso`). The action carries
arrows to arrows (the functor `SymplecticGeometry.StableMap.ThickenedMap.smulFunctor`), and it
is a `MulAction`, since the action on presentations is one
(`SymplecticGeometry.CurveChart.Presentation`) and the representations of the data are
multiplicative.
It is `ThickenedMap.keepCurveFunctor` of `StableMap/Thickening/KeepCurve.lean` for a map that
keeps the curve (`ThickenedMap.KeepsCurve`; the builder takes its source to be any category with
a functor to thickened maps, here the identity), fully faithful as the action reflects arrows
(`ThickenedMap.KeepsCurve.ReflectsArrows`), so the action keeps the finiteness of the automorphism
group (`ThickenedMap.finite_aut_smul_iff`) and descends to a `MulAction` on the thickened space
(`thickened.smul_mk`), for which the
Kuranishi maps are equivariant (`SymplecticGeometry.StableMap.kuranishi_act`).

The action of the groups of the data moves the image in the charts by the homeomorphism
`SymplecticGeometry.StableMap.chartSMulHomeomorph`, made of their actions on the total spaces of
the charts (`SymplecticGeometry.StableMap.ThickenedMap.chartImage_smul`,
`SymplecticGeometry.StableMap.graph_smul`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.4.
-/

public noncomputable section

open scoped Manifold ContDiff
open CategoryTheory TauCeti TauCeti.NodalGluing

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M}
  {β : secondHomology M} {A : Finset (Datum I M g n)}

/-- The action of a family `γ` of elements of the groups of the data of `A` on `M` times the
total spaces of the charts of the data: trivial on `M`, and by `γ α` on the total space of the
chart of each datum `α`. -/
def chartSMulHomeomorph (γ : (α : A) → α.val.Γ) :
    M × ((α : A) → α.val.chart.X) ≃ₜ M × ((α : A) → α.val.chart.X) :=
  (Homeomorph.refl M).prodCongr (Homeomorph.piCongrRight fun α ↦ Homeomorph.smul (γ α))

@[simp]
theorem chartSMulHomeomorph_apply (γ : (α : A) → α.val.Γ) (q : M × ((α : A) → α.val.chart.X)) :
    chartSMulHomeomorph γ q = (q.1, fun α ↦ γ α • q.2 α) := by
  ext <;> simp [chartSMulHomeomorph]

namespace ThickenedMap

/-- **The action of the groups of the data on thickened maps.** A family `γ` of elements of the
groups of the data of `A` moves the point `b α` of the base of the chart of `α` to
`γ α • b α`, the isomorphism `φ α` to `φ α` followed by the isomorphism `fibreIso (γ α) (b α)`
of fibres, and the vector `e α` to `α.ρ (γ α) (e α)`, and keeps the map, the parameter and the
markings. It is a `MulAction` (the instance below), since the action on the presentation at each
datum is one. -/
instance : SMul ((α : A) → α.val.Γ) (ThickenedMap Jfam β A) where
  smul γ x :=
    { x with
      e := fun α ↦ α.val.ρ (γ α) (x.e α)
      presentation := fun α ↦ γ α • x.presentation α
      delbar_add_sum_eq_zero := fun z ↦ by
        simpa only [CurveChart.Presentation.φ_smul, Datum.pullback_perturbation_trans_fibreIso]
            using
          x.delbar_add_sum_eq_zero z }

section Fields

variable (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A)

@[simp]
theorem smul_toSmoothNodalMap : (γ • x).toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

theorem smul_curve : (γ • x).curve = x.curve :=
  (rfl)

@[simp]
theorem smul_u : (γ • x).u = x.u :=
  (rfl)

@[simp]
theorem smul_p : (γ • x).p = x.p :=
  (rfl)

@[simp]
theorem smul_e (α : A) : (γ • x).e α = α.val.ρ (γ α) (x.e α) :=
  (rfl)

/-- The continuous linear equivalence by which `γ` acts on the product of the obstruction spaces,
through the external product of the representations of the data, sends the vectors of `x` to
those of `γ • x`. -/
theorem externalPi_toContinuousLinearEquiv_e :
    (Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ x.e = (γ • x).e :=
  funext fun α ↦ by
    rw [Representation.toContinuousLinearEquiv_apply, Representation.externalPi_apply, smul_e]

/-- The presentation of `γ • x` at a datum `α` is that of `x` moved by `γ α`
(`CurveChart.Presentation.chartPoint_smul` gives its points in the chart). -/
@[simp]
theorem smul_presentation (α : A) : (γ • x).presentation α = γ α • x.presentation α :=
  (rfl)

/-- The image in the charts of `γ • x` is the image of that of `x` under the action of `γ α` on
the total space of the chart of each datum `α`. -/
theorem chartImage_smul :
    (γ • x).chartImage = x.chartImage.map (chartSMulHomeomorph γ)
      (chartSMulHomeomorph γ).continuous := by
  refine TopologicalSpace.Compacts.ext ?_
  rw [TopologicalSpace.Compacts.coe_map, PresentedMap.coe_chartImage, PresentedMap.coe_chartImage,
    ← Set.range_comp]
  exact congrArg Set.range (funext fun w ↦ by simp)

end Fields

/-- **The action of the groups of the data on thickened maps is a `MulAction`**: the
representations `α.ρ` are multiplicative on the vectors, and the action on the presentation at
each datum is a `MulAction` (`CurveChart.Presentation`). -/
instance : MulAction ((α : A) → α.val.Γ) (ThickenedMap Jfam β A) where
  one_smul x := ThickenedMap.ext (by simp) (by simp) (funext fun α ↦ by simp)
    fun α ↦ heq_of_eq (by rw [smul_presentation, Pi.one_apply, one_smul])
  mul_smul γ δ x := ThickenedMap.ext (by simp) (by simp) (funext fun α ↦ by simp)
    fun α ↦ heq_of_eq (by rw [smul_presentation, smul_presentation, smul_presentation,
      Pi.mul_apply, mul_smul])

variable {x y : ThickenedMap Jfam β A}

/-- Read through the action of `γ`, which keeps the curve, the isomorphism of curves of
`f : x ⟶ y` is that of `f`. -/
@[simp]
theorem keepCurveHom_smul (γ : (α : A) → α.val.Γ)
    (h : ∀ x : ThickenedMap Jfam β A, (γ • x).toElements = ((𝟭 _).obj x).toElements)
    (f : x ⟶ y) : keepCurveHom h f = homToElements f := by
  simp [keepCurveHom_eq]

/-- **The action of `γ` keeps the curve**, and moves the data of both ends of an arrow alike. -/
theorem keepsCurve_smul (γ : (α : A) → α.val.Γ) :
    KeepsCurve (𝟭 _) fun x : ThickenedMap Jfam β A ↦ γ • x where
  toElements_eq x := congrArg SmoothNodalMap.toElements (smul_toSmoothNodalMap γ x)
  p_eq f := (smul_p γ _).trans ((p_eq_of_hom f).trans (smul_p γ _).symm)
  e_eq f := funext fun α ↦ by rw [smul_e, smul_e, e_eq_of_hom f]
  chartPoint_eq f α w := by simp

/-- **The action of `γ` reflects arrows**: it is injective on the vectors and in the charts. -/
theorem keepsCurve_smul_reflectsArrows (γ : (α : A) → α.val.Γ) :
    (keepsCurve_smul (Jfam := Jfam) (β := β) γ).ReflectsArrows where
  p_eq f := (smul_p γ _).symm.trans ((p_eq_of_hom f).trans (smul_p γ _))
  e_eq f := ((Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ).injective
    (by rw [externalPi_toContinuousLinearEquiv_e, externalPi_toContinuousLinearEquiv_e,
      e_eq_of_hom f])
  chartPoint_eq f α w := smul_left_cancel (γ α) (by simpa using chartPoint_map_hom_apply f α w)

/-- The action of `γ` as a functor on the groupoid of thickened maps (`keepCurveFunctor`). -/
@[expose, reducible] def smulFunctor (γ : (α : A) → α.val.Γ) :
    ThickenedMap Jfam β A ⥤ ThickenedMap Jfam β A :=
  keepCurveFunctor (keepsCurve_smul γ)

theorem smulFunctor_obj (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) :
    (smulFunctor γ).obj x = γ • x :=
  (rfl)

/-- The functor `ThickenedMap.smulFunctor γ` is fully faithful. -/
noncomputable def fullyFaithfulSmulFunctor (γ : (α : A) → α.val.Γ) :
    (smulFunctor (Jfam := Jfam) (β := β) γ).FullyFaithful :=
  (keepsCurve_smul_reflectsArrows γ).fullyFaithful

instance (γ : (α : A) → α.val.Γ) : (smulFunctor (Jfam := Jfam) (β := β) γ).Full :=
  (fullyFaithfulSmulFunctor γ).full

instance (γ : (α : A) → α.val.Γ) : (smulFunctor (Jfam := Jfam) (β := β) γ).Faithful :=
  (fullyFaithfulSmulFunctor γ).faithful

/-- **The action keeps the finiteness of the automorphism group**: `γ • x` has finite
automorphism group exactly when `x` has, since `smulFunctor γ` is full and faithful. -/
theorem finite_aut_smul_iff (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) :
    Finite (Aut (γ • x)) ↔ Finite (Aut x) :=
  (fullyFaithfulSmulFunctor γ).finite_aut_iff x

/-- **The action keeps the triviality of the automorphism group**: `γ • x` has a trivial
automorphism group exactly when `x` has, since `smulFunctor γ` is full and faithful. -/
theorem subsingleton_aut_smul_iff (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) :
    Subsingleton (Aut (γ • x)) ↔ Subsingleton (Aut x) :=
  (fullyFaithfulSmulFunctor γ).subsingleton_aut_iff x

end ThickenedMap

/-- **The action of the groups of the data on the thickened space**: a family `γ` of elements of
the groups of the data of `A` sends the class of a thickened map `x` to the class of `γ • x`
(`thickened.smul_mk`). It is the action `ObjectProperty.IsoClasses.mulAction` defined by the
action on thickened maps, which carries arrows to arrows (`ThickenedMap.smulFunctor`), keeps the
finiteness of the automorphism group (`ThickenedMap.finite_aut_smul_iff`) and satisfies its laws,
since the action on thickened maps is a `MulAction`. -/
instance : MulAction ((α : A) → α.val.Γ) (thickened Jfam g n β A) :=
  ObjectProperty.IsoClasses.mulAction (fun γ x hx ↦ (ThickenedMap.finite_aut_smul_iff γ x).mpr hx)
    (fun γ _ _ e ↦ (ThickenedMap.smulFunctor γ).map e) (fun x ↦ eqToHom (one_smul _ x))
    fun γ δ x ↦ eqToHom (mul_smul γ δ x)

@[simp]
theorem thickened.smul_mk (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A)
    (hx : Finite (Aut x)) :
    γ • (ObjectProperty.IsoClasses.mk x hx : thickened Jfam g n β A) =
      ObjectProperty.IsoClasses.mk (γ • x) ((ThickenedMap.finite_aut_smul_iff γ x).mpr hx) :=
  ObjectProperty.IsoClasses.smul_mk _ _ γ x hx

/-- **The Kuranishi map is equivariant**: the Kuranishi map of a datum `α` of `A` intertwines the
action of a family `γ` on the thickened space with the representation of `γ α` on the obstruction
space of `α`. This is the form of the field `TauCeti.ImplicitAtlas.Core.kuranishi_act`. -/
@[simp]
theorem kuranishi_act (α : A) (γ : (α : A) → α.val.Γ) (c : thickened Jfam g n β A) :
    kuranishi A α (γ • c) = α.val.ρ (γ α) (kuranishi A α c) := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [thickened.smul_mk, kuranishi_mk, kuranishi_mk, ThickenedMap.smul_e]

/-- The graph map of `γ • c`: the same parameter, the image in the charts moved by the action of
`γ α` on the total space of the chart of each datum `α`, and the vectors moved by the action
of `γ` on the obstruction spaces, through the external product of the representations. -/
theorem graph_smul (γ : (α : A) → α.val.Γ) (c : thickened Jfam g n β A) :
    graph Jfam β A (γ • c) =
      ((graph Jfam β A c).1, (graph Jfam β A c).2.1.map (chartSMulHomeomorph γ)
        (chartSMulHomeomorph γ).continuous,
        (Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ
          (graph Jfam β A c).2.2) := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [thickened.smul_mk, graph_mk, graph_mk, PresentedMap.graph_def, PresentedMap.graph_def,
    ThickenedMap.smul_p, ThickenedMap.chartImage_smul,
    ThickenedMap.externalPi_toContinuousLinearEquiv_e]


end StableMap

end SymplecticGeometry

end
