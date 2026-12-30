/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Basic
import SymplecticGeometry.CategoryTheory.NatIso

/-!
# Functors to thickened maps that keep the curve

This file builds functors into the groupoid of thickened maps
(`SymplecticGeometry.StableMap.ThickenedMap`) out of maps of objects that change the data of a
thickened map but not its smooth nodal map. For a functor `Φ` from a category `C` to thickened
maps and a map `G` from the objects of `C` to thickened maps, possibly of another family, class
or set of data:

* `ThickenedMap.keepCurveHom`: when `G c` has the smooth nodal map of `Φ.obj c` for every `c`,
  the isomorphism of curves of `Φ.map f`, as an arrow of the map groupoid between `G c` and
  `G c'`. It is defined by `CategoryTheory.Functor.copyObj`, so it keeps identities and
  composites (`keepCurveHom_id`, `keepCurveHom_comp`), and it is `homToElements (Φ.map f)`
  transported along the equalities of curves (`keepCurveHom_eq`).
* `ThickenedMap.KeepsCurve Φ G`: `G` keeps the curve of `Φ` when, moreover, each of these
  arrows of the map groupoid is an arrow of thickened maps.
* `ThickenedMap.keepCurveFunctor`: the functor `C ⥤ ThickenedMap` that it gives, sending `c` to
  `G c`.
* `ThickenedMap.KeepsCurve.ReflectsArrows.fullyFaithful`: for `Φ` the identity, this functor is
  fully faithful when `G` also reflects arrows.

The action of the groups of the data (`StableMap/Thickening/Action.lean`) and the restriction to a
subset of the data (`StableMap/Thickening/Restrict.lean`) are built this way. The builder is that
of `SymplecticGeometry.Floer.ThickenedTrajectory.keepPreTrajectoryFunctor` for thickened Floer
trajectories.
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
between `G c` and `G c'`, when `G` keeps the smooth nodal map of `Φ` (`hG`): the arrow of `f`
under the functor `Φ ⋙ toElementsFunctor` with its objects replaced by the equal objects
`(G c).toElements` (`CategoryTheory.Functor.copyObj`), which is `homToElements (Φ.map f)`
transported along `hG` (`keepCurveHom_eq`). -/
@[expose] def keepCurveHom (hG : ∀ c, (G c).toElements = (Φ.obj c).toElements) (f : c ⟶ c') :
    (G c).toElements ⟶ (G c').toElements :=
  ((Φ ⋙ toElementsFunctor Jfam β A).copyObj (fun c ↦ (G c).toElements)
    fun c ↦ eqToIso (hG c).symm).map f

theorem keepCurveHom_def (hG : ∀ c, (G c).toElements = (Φ.obj c).toElements) (f : c ⟶ c') :
    keepCurveHom hG f = ((Φ ⋙ toElementsFunctor Jfam β A).copyObj (fun c ↦ (G c).toElements)
      fun c ↦ eqToIso (hG c).symm).map f :=
  (rfl)

/-- `keepCurveHom hG f` is `homToElements (Φ.map f)` transported along `hG`. -/
theorem keepCurveHom_eq (hG : ∀ c, (G c).toElements = (Φ.obj c).toElements) (f : c ⟶ c') :
    keepCurveHom hG f = eqToHom (hG c) ≫ homToElements (Φ.map f) ≫ eqToHom (hG c').symm := by
  rw [keepCurveHom_def, Functor.copyObj_eqToIso_map, Functor.comp_map, toElementsFunctor_map]

/-- `keepCurveHom hG` keeps identities, as the functor it is built from does. -/
@[simp]
theorem keepCurveHom_id (hG : ∀ c, (G c).toElements = (Φ.obj c).toElements) (c : C) :
    keepCurveHom hG (𝟙 c) = 𝟙 _ := by
  -- The objects of the copy are `(G c).toElements` by definition (`Functor.copyObj_obj`); the
  -- identity depends on them, so that lemma does not rewrite the result of `map_id`.
  rw [keepCurveHom_def]
  exact CategoryTheory.Functor.map_id _ c

/-- `keepCurveHom hG` keeps composites, as the functor it is built from does. -/
@[simp]
theorem keepCurveHom_comp (hG : ∀ c, (G c).toElements = (Φ.obj c).toElements) {c'' : C}
    (f : c ⟶ c') (f' : c' ⟶ c'') :
    keepCurveHom hG (f ≫ f') = keepCurveHom hG f ≫ keepCurveHom hG f' := by
  simp only [keepCurveHom_def]
  exact CategoryTheory.Functor.map_comp _ f f'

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
arrow with the isomorphism of curves of `Φ.map f`. -/
@[expose] def keepCurveFunctor (hG : KeepsCurve Φ G) :
    C ⥤ ThickenedMap Jfam' β' A' where
  obj := G
  map f := homMk (keepCurveHom hG.toElements_eq f) (hG.p_eq f) (hG.e_eq f) (hG.chartPoint_eq f)
  map_id c := hom_ext (by rw [homToElements_homMk, homToElements_id, keepCurveHom_id])
  map_comp f f' := hom_ext (by
    rw [homToElements_homMk, homToElements_comp, homToElements_homMk, homToElements_homMk,
      keepCurveHom_comp])

@[simp]
theorem keepCurveFunctor_obj (hG : KeepsCurve Φ G) (c : C) : (keepCurveFunctor hG).obj c = G c :=
  (rfl)

/-- The isomorphism of curves of the image of `f` under `keepCurveFunctor hG` is that of `Φ.map f`,
read through the equalities `hG.toElements_eq` (`keepCurveHom`). -/
@[simp]
theorem homToElements_keepCurveFunctor_map (hG : KeepsCurve Φ G) (f : c ⟶ c') :
    homToElements ((keepCurveFunctor hG).map f) = keepCurveHom hG.toElements_eq f :=
  homToElements_homMk _ (hG.p_eq f) (hG.e_eq f) (hG.chartPoint_eq f)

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

/-- **The functor of a map that keeps the curve and reflects arrows is fully faithful**: the
preimage of an arrow `G x ⟶ G y` is the arrow `x ⟶ y` with the same isomorphism of curves. -/
@[expose, simps preimage]
def KeepsCurve.ReflectsArrows.fullyFaithful {hG : KeepsCurve (𝟭 _) G} (h : hG.ReflectsArrows) :
    (keepCurveFunctor hG).FullyFaithful where
  preimage f := homMk (eqToHom (hG.toElements_eq _).symm ≫ homToElements f ≫
    eqToHom (hG.toElements_eq _)) (h.p_eq f) (h.e_eq f) (h.chartPoint_eq f)
  -- The `eqToHom`s of the preimage are typed with `G x`, and `simp` matches them with
  -- `(keepCurveFunctor hG).obj x` only once `keepCurveFunctor` is unfolded, in the type of `f` too;
  -- `keepCurveFunctor_obj` does not rewrite the type of `f`.
  map_preimage f := hom_ext (by dsimp only [keepCurveFunctor] at f ⊢; simp [keepCurveHom_eq])
  preimage_map f := hom_ext (by dsimp only [keepCurveFunctor]; simp [keepCurveHom_eq])


end ThickenedMap

end StableMap

end SymplecticGeometry

end
