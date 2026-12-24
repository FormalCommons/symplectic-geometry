/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Symplectic.StableMap.CurveIso
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularHom.Frozen
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularHom.MarkTerm

/-!
# Regularity for the perturbation term of the regular locus under an arrow of thickened maps
Let `f : x ⟶ y` be an arrow of thickened maps, with underlying isomorphism of curves
`ε = (ThickenedMap.homToElements f).hom`, and let `w` be a family of unfoldings at the base points
`(y.presentation α).b`, transported along the equalities
`(x.presentation α).b = (y.presentation α).b` (`ThickenedMap.b_eq_of_hom`) to a family at the points
`(x.presentation α).b`. This file shows that the map and the vectors of `x` are a regular point of
the perturbation term of the regular locus (`ThickenedMap.regPerturbation`) exactly when those of
`y` are, so that the regular locus of the thickened spaces is well defined on isomorphism classes
([Pardon2016], Definitions 9.2.3 and 9.2.5).

## Main results

* `SymplecticGeometry.StableMap.ThickenedMap.regPerturbation_toFun_comp_hom`: the perturbation
  terms of the regular locus of `x` and `y` are related by `ε`, in the form of the hypothesis of
  `SymplecticGeometry.StableMap.isRegularAt_comp_iso_iff`. It is the sum of the relations for the
  frozen terms (`ThickenedMap.frozenPerturbation_toFun_comp_hom`) and for the mark terms
  (`ThickenedMap.markPerturbation_toFun_comp_hom`).
* `SymplecticGeometry.StableMap.ThickenedMap.isRegularAt_regPerturbation_iff_of_hom`: `(x.u, x.e)`
  is a regular point of `x.regPerturbation` exactly when `(y.u, y.e)` is one of
  `y.regPerturbation`, by `isRegularAt_comp_iso_iff`, since `y.u ∘ ε = x.u` and `x.e = y.e`. The
  two terms are for the structures `Jfam x.p` and `Jfam y.p`, which agree since `x.p = y.p`
  (`ThickenedMap.p_eq_of_hom`).
* `ThickenedMap.exists_isRegularAt_regPerturbation_iff_of_hom`: for an arrow `x ⟶ y` of
  thickened maps, there is a family of unfoldings at which `x` is regular exactly when there is
  one at which `y` is regular; this is the form in which the regular locus descends along
  `ObjectProperty.IsoClasses.lift`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.3 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableMap

open CategoryTheory TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} {x y : ThickenedMap Jfam β A} [FiniteDimensional ℝ F]
  [T2Space M]

/-- **The perturbation terms of the regular locus under an arrow of thickened maps.** For an arrow
`f : x ⟶ y` of thickened maps with underlying isomorphism of curves `ε` and a family `w` of
unfoldings at the points `(y.presentation α).b`, transported along
`(x.presentation α).b = (y.presentation α).b` to the points `(x.presentation α).b`, the perturbation
term of the regular locus of `x` at `v ∘ ε`, `z` and `e` is that of `y` at `v`, `ε z` and `e`,
composed with the real derivative of `ε` at `z`. This is the hypothesis on the perturbation terms of
`SymplecticGeometry.StableMap.isRegularAt_comp_iso_iff`. -/
theorem regPerturbation_toFun_comp_hom (f : x ⟶ y)
    (w : ∀ α : A, α.val.chart.Unfolding (y.presentation α).b)
    (v : (Σ i, y.curve.X i) → M) (z : Σ i, x.curve.X i) (e : (α : A) → α.val.E) :
    (x.regPerturbation fun α ↦ (b_eq_of_hom f α).symm ▸ w α).toFun
        (v ∘ (homToElements f).hom.toIso) z e =
      ((y.regPerturbation w).toFun v ((homToElements f).hom.toIso z) e).comp
        ((homToElements f).hom.toIso.realMFDeriv z) := by
  rw [regPerturbation_toFun_apply, regPerturbation_toFun_apply, add_apply, add_apply,
    ContinuousLinearMap.add_comp, frozenPerturbation_toFun_comp_hom,
    markPerturbation_toFun_comp_hom]

omit [FiniteDimensional ℝ F] [T2Space M] in
/-- Regularity for perturbation terms related by an isomorphism of nodal curves, for structures
`Jfam p` and `Jfam q` of a family at equal parameters. A step of
`isRegularAt_regPerturbation_iff_of_hom`, whose two terms are for `Jfam x.p` and `Jfam y.p`. -/
private theorem isRegularAt_comp_iso_iff_of_eq {ι ι' Flag Flag' : Type*}
    {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
    [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] {C' : ι' → Type*} [∀ i, TopologicalSpace (C' i)]
    [∀ i, ChartedSpace ℂ (C' i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C' i)]
    {d : FlagPairData ι Flag C} {d' : FlagPairData ι' Flag' C'} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : NodalGluing.Iso 𝓘(ℂ) ∞ d d') {p q : P}
    (hpq : p = q) {η : Perturbation C E (Jfam p)} {η' : Perturbation C' E (Jfam q)}
    (hη : ∀ (v : (Σ j, C' j) → M) (z : Σ i, C i) (e : E),
      η.toFun (v ∘ ε) z e = (η'.toFun v (ε z) e).comp (ε.realMFDeriv z))
    {u' : (Σ j, C' j) → M} {e : E} :
    IsRegularAt d η (u' ∘ ε) e ↔ IsRegularAt d' η' u' e := by
  subst hpq
  exact isRegularAt_comp_iso_iff ε hη

/-- **Regularity for the perturbation term of the regular locus under an arrow of thickened maps.**
For an arrow `f : x ⟶ y` of thickened maps and a family `w` of unfoldings at the points
`(y.presentation α).b`, transported along `(x.presentation α).b = (y.presentation α).b` to the
points `(x.presentation α).b`, the map and the vectors of `x` are a regular point
(`StableMap.IsRegularAt`, for the nodes of the curve of `x`) of `ThickenedMap.regPerturbation x` for
the transported family exactly when the map and the vectors of `y` are one of
`ThickenedMap.regPerturbation y w`, for the nodes of the curve of `y`. -/
theorem isRegularAt_regPerturbation_iff_of_hom (f : x ⟶ y)
    (w : ∀ α : A, α.val.chart.Unfolding (y.presentation α).b) :
    IsRegularAt x.curve.data (x.regPerturbation fun α ↦ (b_eq_of_hom f α).symm ▸ w α) x.u x.e ↔
      IsRegularAt y.curve.data (y.regPerturbation w) y.u y.e := by
  have hu : y.u ∘ (homToElements f).hom.toIso = x.u := by
    rw [AuxiliaryIso.coe_toIso]
    exact AuxiliaryMarkedCurve.val_comp_hom (homToElements f)
  rw [← hu, e_eq_of_hom f]
  exact isRegularAt_comp_iso_iff_of_eq _ (p_eq_of_hom f) (regPerturbation_toFun_comp_hom f w)

/-- **Regularity for the perturbation term of the regular locus is invariant under isomorphisms of
thickened maps.** For an arrow `f : x ⟶ y` of thickened maps, there is a family of unfoldings at the
points `(x.presentation α).b` for which the map and the vectors of `x` are a regular point of
`ThickenedMap.regPerturbation x` exactly when there is a family at the points `(y.presentation α).b`
for which those of `y` are one of `ThickenedMap.regPerturbation y`. -/
theorem exists_isRegularAt_regPerturbation_iff_of_hom (f : x ⟶ y) :
    (∃ w : ∀ α : A, α.val.chart.Unfolding (x.presentation α).b,
        IsRegularAt x.curve.data (x.regPerturbation w) x.u x.e) ↔
      ∃ w : ∀ α : A, α.val.chart.Unfolding (y.presentation α).b,
        IsRegularAt y.curve.data (y.regPerturbation w) y.u y.e :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨_, (isRegularAt_regPerturbation_iff_of_hom (inv f) w).2 hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨_, (isRegularAt_regPerturbation_iff_of_hom f w).2 hw⟩⟩

end ThickenedMap

end StableMap

end SymplecticGeometry

end
