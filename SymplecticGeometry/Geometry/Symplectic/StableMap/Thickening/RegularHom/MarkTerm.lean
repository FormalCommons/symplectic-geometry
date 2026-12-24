/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularHom.MarkDirection
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularHom.PullbackIsoDeriv

/-!
# The mark term under an arrow of thickened maps
Let `f : x ⟶ y` be an arrow of thickened maps, with underlying isomorphism of curves
`ε = (ThickenedMap.homToElements f).hom`, and let `w` be a family of unfoldings at the base points
`(y.presentation α).b`, transported along the equalities
`(x.presentation α).b = (y.presentation α).b` (`ThickenedMap.b_eq_of_hom`) to a family at the points
`(x.presentation α).b`. This file shows that the mark terms of `x` and `y` (`ThickenedMap.markTerm`,
`ThickenedMap.markPerturbation`) are related by `ε`, a step towards the invariance of the regular
locus of the thickened spaces under isomorphisms of thickened maps ([Pardon2016], Definitions 9.2.3
and 9.2.5).

## Main results

* `SymplecticGeometry.StableMap.ThickenedMap.markTerm_comp_hom`: for every map `v` from the
  normalization of `y`, the mark term of `x` at `z` for the values of `v ∘ ε` is the mark term of
  `y` at `ε z` for the values of `v`, composed with the real derivative of `ε` at `z`. The
  extra marks of `x` are carried by `ε` to those of `y` up to a permutation `σ`
  (`ThickenedMap.apply_marking_point_inr`); the motions of the marks then agree after
  reindexing (`ThickenedMap.markDirection_comp_perm_symm_hom`), and the mark terms in a fixed
  direction are related by `ε` (`ThickenedMap.markTermIn_hom`).
* `SymplecticGeometry.StableMap.ThickenedMap.markPerturbation_toFun_comp_hom`: the same for the
  sums over the data, `x.markPerturbation` and `y.markPerturbation`, in the form of the
  hypothesis of `SymplecticGeometry.StableMap.isRegularAt_comp_iso_iff`. The two perturbations
  are for the structures `Jfam x.p` and `Jfam y.p`, but the values of a perturbation do not
  depend on its structure, so the relation is stated without the equality `x.p = y.p`.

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

/-- **The mark terms of a datum under an arrow of thickened maps.** For an arrow `f : x ⟶ y` of
thickened maps with underlying isomorphism of curves `ε`, a family `w` of unfoldings at the points
`(y.presentation α).b`, transported along `(x.presentation α).b = (y.presentation α).b` to the
points `(x.presentation α).b`, and a map `v` from the normalization of the curve of `y`, the mark
term of `x` for `α` at `z`, at the value of `v ∘ ε` at `z` and its values at the extra marks of `x`,
is the mark term of `y` for `α` at `ε z`, at the value of `v` at `ε z` and its values at the extra
marks of `y`, composed with the real derivative of `ε` at `z`. -/
theorem markTerm_comp_hom (f : x ⟶ y) (w : ∀ α : A, α.val.chart.Unfolding (y.presentation α).b)
    (α : A)
    (v : (Σ i, y.curve.X i) → M) (z : Σ i, x.curve.X i) (e : α.val.E) :
    x.markTerm (fun α ↦ (b_eq_of_hom f α).symm ▸ w α) α z (v ((homToElements f).hom.toIso z))
        (fun k ↦ v ((homToElements f).hom.toIso ((x.presentation α).marking.point (.inr k)))) e =
      (y.markTerm w α ((homToElements f).hom.toIso z) (v ((homToElements f).hom.toIso z))
        (fun k ↦ v ((y.presentation α).marking.point (.inr k))) e).comp
          ((homToElements f).hom.toIso.realMFDeriv z) := by
  have hu : y.u ∘ DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
      (homToElements f).hom = x.u :=
    AuxiliaryMarkedCurve.val_comp_hom (homToElements f)
  -- The values of `v ∘ ε` at the extra marks of `x` are those of `v` at the extra marks of `y`,
  -- reindexed by the permutation of the extra marks that `ε` induces.
  have hys : (fun k ↦ v ((homToElements f).hom.toIso ((x.presentation α).marking.point (.inr k)))) =
      (fun k ↦ v ((y.presentation α).marking.point (.inr k))) ∘ (markingIso _ hu α).perm := funext
          fun k ↦ by
    rw [AuxiliaryIso.coe_toIso, apply_marking_point_inr _ hu α k, Function.comp_apply]
  rw [hys, markTerm_def, markTerm_def, markDirection_comp_perm_symm_hom f α,
    markTermIn_hom f w α]

/-- **The mark term under an arrow of thickened maps.** For an arrow `f : x ⟶ y` of thickened maps
with underlying isomorphism of curves `ε` and a family `w` of unfoldings at the points
`(y.presentation α).b`, transported along `(x.presentation α).b = (y.presentation α).b` to the
points `(x.presentation α).b`, the mark term of `x` at `v ∘ ε`, `z` and `e` is the mark term of `y`
at `v`, `ε z` and `e`, composed with the real derivative of `ε` at `z`. This is the hypothesis on
the perturbation terms of `SymplecticGeometry.StableMap.isRegularAt_comp_iso_iff`. -/
theorem markPerturbation_toFun_comp_hom [T2Space M] (f : x ⟶ y)
    (w : ∀ α : A, α.val.chart.Unfolding (y.presentation α).b)
    (v : (Σ i, y.curve.X i) → M) (z : Σ i, x.curve.X i) (e : (α : A) → α.val.E) :
    (x.markPerturbation fun α ↦ (b_eq_of_hom f α).symm ▸ w α).toFun
        (v ∘ (homToElements f).hom.toIso) z e =
      ((y.markPerturbation w).toFun v ((homToElements f).hom.toIso z) e).comp
        ((homToElements f).hom.toIso.realMFDeriv z) := by
  simp only [markPerturbation_toFun_apply, Function.comp_apply, markTerm_comp_hom f w,
    ContinuousLinearMap.finsetSum_comp]

end ThickenedMap

end StableMap

end SymplecticGeometry

end
