/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Basic
public import TauCeti.CategoryTheory.Functor.LiftFaithful

/-!
# Functors to thickened maps that keep the curve

This file builds functors into the groupoid of thickened maps
(`SymplecticGeometry.StableMap.ThickenedMap`) out of maps of objects that change the data of a
thickened map but not its smooth nodal map. For a functor `Φ` from a category `C` to thickened
maps and a map `G` from the objects of `C` to thickened maps, possibly of another family, class
or set of data:

* `ThickenedMap.keepCurveHom`: when `G c` has the smooth nodal map of `Φ.obj c` for every `c`,
  the isomorphism of curves of `Φ.map f`, transported along these equalities to an arrow of the
  map groupoid between `G c` and `G c'`. It keeps identities and composites (`keepCurveHom_id`,
  `keepCurveHom_comp`).
* `ThickenedMap.KeepsCurve Φ G`: `G` keeps the curve of `Φ` when, moreover, each of these
  arrows of the map groupoid is an arrow of thickened maps.
* `ThickenedMap.keepCurveFunctor`: the functor `C ⥤ ThickenedMap` that it gives, sending `c` to
  `G c`. It is Tau Ceti's `CategoryTheory.Functor.liftOfFaithful` of `Φ ⋙ toElementsFunctor`
  along the faithful functor `toElementsFunctor` (`ThickenedMap.faithful_toElementsFunctor`), so
  its functor laws come from those of `Φ`.
* `ThickenedMap.KeepsCurve.ReflectsArrows.fullyFaithful`: for `Φ` the identity, this functor is
  fully faithful when `G` also reflects arrows.

The action of the groups of the data (`StableMap/Thickening/Action.lean`) and the restriction to a
subset of the data (`StableMap/Thickening/Restrict.lean`) are built this way. The functor
`SymplecticGeometry.Floer.ThickenedTrajectory.keepPreTrajectoryFunctor` of thickened Floer
trajectories is built in the same way.
-/

public noncomputable section

open scoped Manifold ContDiff
open CategoryTheory TauCeti TauCeti.NodalGluing

namespace SymplecticGeometry

namespace StableMap

namespace ThickenedMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M}
  {β : secondHomology M} {A : Finset (Datum I M g n)}

variable {P' : Type} {Jfam' : P' → SmoothAlmostComplexStructure I M} {β' : secondHomology M}
  {A' : Finset (Datum I M g n)} {C : Type*} [Category C] {Φ : C ⥤ ThickenedMap Jfam β A}
  {G : C → ThickenedMap Jfam' β' A'} {c c' : C}

/-- The isomorphism of curves of `Φ.map f`, for `f : c ⟶ c'`, as an arrow of the map groupoid
between `G c` and `G c'`, when `G` keeps the smooth nodal map of `Φ` (`hG`): `homToElements
(Φ.map f)` transported along `hG`. -/
def keepCurveHom (hG : ∀ c, (G c).toElements = (Φ.obj c).toElements) (f : c ⟶ c') :
    (G c).toElements ⟶ (G c').toElements :=
  eqToHom (hG c) ≫ homToElements (Φ.map f) ≫ eqToHom (hG c').symm

theorem keepCurveHom_def (hG : ∀ c, (G c).toElements = (Φ.obj c).toElements) (f : c ⟶ c') :
    keepCurveHom hG f = eqToHom (hG c) ≫ homToElements (Φ.map f) ≫ eqToHom (hG c').symm :=
  (rfl)

/-- `keepCurveHom hG` keeps identities. -/
@[simp]
theorem keepCurveHom_id (hG : ∀ c, (G c).toElements = (Φ.obj c).toElements) (c : C) :
    keepCurveHom hG (𝟙 c) = 𝟙 _ := by
  simp [keepCurveHom_def]

/-- `keepCurveHom hG` keeps composites. -/
@[simp]
theorem keepCurveHom_comp (hG : ∀ c, (G c).toElements = (Φ.obj c).toElements) {c'' : C}
    (f : c ⟶ c') (f' : c' ⟶ c'') :
    keepCurveHom hG (f ≫ f') = keepCurveHom hG f ≫ keepCurveHom hG f' := by
  simp [keepCurveHom_def]

variable (Φ G) in
/-- A map `G` from the objects of a category `C` to thickened maps, possibly of another family,
class or set of data, **keeps the curve** of a functor `Φ` from `C` to thickened maps when `G c`
has the smooth nodal map of `Φ.obj c` and, for each arrow `f : c ⟶ c'`, the isomorphism of curves
of `Φ.map f` is an arrow `G c ⟶ G c'`: the parameters and vectors of `G c` and `G c'` agree, and
it intertwines their points in the charts. For `Φ` the identity, `G` is a map of thickened maps. -/
structure KeepsCurve : Prop where
  toElements_eq (c : C) : (G c).toElements = (Φ.obj c).toElements
  p_eq {c c' : C} : (c ⟶ c') → (G c).p = (G c').p
  e_eq {c c' : C} : (c ⟶ c') → (G c).e = (G c').e
  chartPoint_eq {c c' : C} (f : c ⟶ c') (α : A') (w : Σ i, (G c).curve.X i) :
    ((G c').presentation α).chartPoint (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ (G c).curve.marking (G c').curve.marking)
        (keepCurveHom toElements_eq f).hom w) = ((G c).presentation α).chartPoint w

/-- **The functor of a map that keeps the curve**: it sends `c` to `G c` and an arrow `f` to the
arrow with the isomorphism of curves of `Φ.map f`; the lift of `Φ ⋙ toElementsFunctor` along the
faithful functor `toElementsFunctor` (`CategoryTheory.Functor.liftOfFaithful`). -/
@[expose] def keepCurveFunctor (hG : KeepsCurve Φ G) :
    C ⥤ ThickenedMap Jfam' β' A' :=
  Functor.liftOfFaithful (Φ ⋙ toElementsFunctor Jfam β A) (toElementsFunctor Jfam' β' A') G
    (fun c ↦ eqToIso (hG.toElements_eq c)) fun _ _ f ↦
      ⟨homMk (keepCurveHom hG.toElements_eq f) (hG.p_eq f) (hG.e_eq f) (hG.chartPoint_eq f), by
        rw [toElementsFunctor_map, homToElements_homMk, keepCurveHom_def, Functor.comp_map,
          toElementsFunctor_map, eqToIso.hom, eqToIso.inv]⟩

@[simp]
theorem keepCurveFunctor_obj (hG : KeepsCurve Φ G) (c : C) : (keepCurveFunctor hG).obj c = G c :=
  (rfl)

/-- The isomorphism of curves of the image of `f` under `keepCurveFunctor hG` is that of `Φ.map f`,
read through the equalities `hG.toElements_eq` (`keepCurveHom`). -/
@[simp]
theorem homToElements_keepCurveFunctor_map (hG : KeepsCurve Φ G) (f : c ⟶ c') :
    -- Stated at the type of the right side: the type of the left side agrees with it only up
    -- to unfolding `keepCurveFunctor`, so `simp` could not close the `a = a` it leaves at
    -- that type.
    @Eq ((G c).toElements ⟶ (G c').toElements) (homToElements ((keepCurveFunctor hG).map f) :)
      (keepCurveHom hG.toElements_eq f) := by
  rw [← toElementsFunctor_map]
  unfold keepCurveFunctor
  rw [Functor.map_liftOfFaithful_map, Functor.comp_map, toElementsFunctor_map, eqToIso.hom,
    eqToIso.inv, keepCurveHom_def]

/-- The functor of a map that keeps the curve of a faithful functor `Φ` is faithful. -/
instance faithful_keepCurveFunctor [Φ.Faithful] (hG : KeepsCurve Φ G) :
    (keepCurveFunctor hG).Faithful := by
  unfold keepCurveFunctor
  infer_instance

variable {G : ThickenedMap Jfam β A → ThickenedMap Jfam' β' A'}

/-- A map that keeps the curve **reflects arrows** when, conversely, the isomorphism of curves of
each arrow `G x ⟶ G y` is an arrow `x ⟶ y`. -/
structure KeepsCurve.ReflectsArrows (hG : KeepsCurve (𝟭 _) G) : Prop where
  p_eq {x y : ThickenedMap Jfam β A} : (G x ⟶ G y) → x.p = y.p
  e_eq {x y : ThickenedMap Jfam β A} : (G x ⟶ G y) → x.e = y.e
  chartPoint_eq {x y : ThickenedMap Jfam β A} (f : G x ⟶ G y) (α : A) (w : Σ i, x.curve.X i) :
    (y.presentation α).chartPoint (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
        (eqToHom (hG.toElements_eq x).symm ≫ homToElements f ≫
          eqToHom (hG.toElements_eq y)).hom w) = (x.presentation α).chartPoint w

/-- **The functor of a map that keeps the curve and reflects arrows is full**: an arrow
`G x ⟶ G y` is the image of the arrow `x ⟶ y` with the same isomorphism of curves. -/
theorem KeepsCurve.ReflectsArrows.full {hG : KeepsCurve (𝟭 _) G} (h : hG.ReflectsArrows) :
    (keepCurveFunctor hG).Full :=
  (Functor.full_liftOfFaithful_iff _ _ _ _ _).2 fun _ _ f ↦
    ⟨homMk (eqToHom (hG.toElements_eq _).symm ≫ homToElements f ≫ eqToHom (hG.toElements_eq _))
      (h.p_eq f) (h.e_eq f) (h.chartPoint_eq f), by
        rw [Functor.comp_map, Functor.id_map, toElementsFunctor_map, homToElements_homMk,
          toElementsFunctor_map, eqToIso.inv, eqToIso.hom]⟩

/-- **The functor of a map that keeps the curve and reflects arrows is fully faithful**
(`KeepsCurve.ReflectsArrows.full`). -/
def KeepsCurve.ReflectsArrows.fullyFaithful {hG : KeepsCurve (𝟭 _) G} (h : hG.ReflectsArrows) :
    (keepCurveFunctor hG).FullyFaithful :=
  have := h.full
  .ofFullyFaithful _

end ThickenedMap

end StableMap

end SymplecticGeometry

end
