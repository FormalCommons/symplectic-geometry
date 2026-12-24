/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularHom.Marks
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart

/-!
# The frozen perturbation term under an arrow of thickened maps
Let `f : x ⟶ y` be an arrow of thickened maps, with underlying isomorphism of curves
`ε = (ThickenedMap.homToElements f).hom`. This file relates the pullbacks of the perturbations of a
datum `α` along `(x.presentation α).φ` and `(y.presentation α).φ` through `ε`, a step towards the
invariance of the regular locus of the thickened spaces under isomorphisms of thickened maps
([Pardon2016], Definitions 9.2.3 and 9.2.5).
The proof reads `ε` as an arrow from the curve marked by `(x.presentation α).marking` to the one
marked by `(y.presentation α).marking` (`SymplecticGeometry.StableMap.ThickenedMap.markingIso`),
since `y.u ∘ ε = x.u` (`TauCeti.NodalGluing.AuxiliaryMarkedCurve.val_comp_hom`).

* `SymplecticGeometry.StableMap.ThickenedMap.pullback_comp_hom`: for every map `v` from the
  normalization of `y`, the pullback along `(x.presentation α).φ` for `v ∘ ε` at `z` is the pullback
  along `(y.presentation α).φ` for `v` at `ε z`, composed with the differential of `ε` at `z`. The
  isomorphisms `(x.presentation α).φ` and `(y.presentation α).φ` land in the fibres over
  `(x.presentation α).b` and `(y.presentation α).b`, which are equal only propositionally
  (`ThickenedMap.b_eq_of_hom`); `markingIso ε _ α` followed by `(y.presentation α).φ` is
  `(x.presentation α).φ` followed by the `eqToHom` of this equality
  (`ThickenedMap.markingIso_trans_φ`), so `SymplecticGeometry.CurveChart.pullback_comp_eqToHom`
  removes it, and `CurveChart.pullback_trans` splits off the differential of `ε`.
* `SymplecticGeometry.StableMap.ThickenedMap.pullbackPerturbation_toFun_comp_hom`: the same for the
  perturbation terms `Datum.pullbackPerturbation J α (x.presentation α).φ` and
  `Datum.pullbackPerturbation J α (y.presentation α).φ`, for any almost complex structure `J` of
  `M`, in the form of the hypothesis of `SymplecticGeometry.StableMap.isRegularAt_comp_iso_iff`: the
  derivative of `ε` is complex linear, so it commutes with taking antilinear parts
  (`TauCeti.IsComplexLinear.complexAntilinearPart_comp_right`).
* `SymplecticGeometry.StableMap.ThickenedMap.frozenPerturbation_toFun_comp_hom`: the same for the
  frozen terms `x.frozenPerturbation` and `y.frozenPerturbation`, the sums of these terms over
  the data. They are for the structures `Jfam x.p` and `Jfam y.p`, which agree since
  `x.p = y.p` (`ThickenedMap.p_eq_of_hom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.3 and 9.2.5.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace StableMap

open CategoryTheory TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} {x y : ThickenedMap Jfam β A}

/-- **The pullback along `(x.presentation α).φ` is the pullback along `(y.presentation α).φ` through
an arrow.** For an arrow `f : x ⟶ y` of thickened maps with underlying isomorphism of nodal curves
`ε`, every map `v` from the normalization of the curve of `y` and every point `z`, the pullback of
the perturbation of `e` along `(x.presentation α).φ`, for `v ∘ ε`, at `z`, is the pullback along
`(y.presentation α).φ`, for `v`, at `ε z`, composed with the differential of `ε` at `z`. -/
theorem pullback_comp_hom (f : x ⟶ y) (α : A) (e : α.val.E) (v : (Σ i, y.curve.X i) → M)
    (z : Σ i, x.curve.X i) :
    α.val.chart.pullback (α.val.perturbation e).val (x.presentation α).φ
        (v ∘ (homToElements f).hom.toIso) z =
      α.val.chart.pullback (α.val.perturbation e).val (y.presentation α).φ v
          ((homToElements f).hom.toIso z) ∘ₗ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (homToElements f).hom.toIso z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ]
            TangentSpace 𝓘(ℝ, ℂ) ((homToElements f).hom.toIso z)) := by
  set ε := markingIso _ (AuxiliaryMarkedCurve.val_comp_hom (homToElements f)) α
  -- `ε` followed by `(y.presentation α).φ` is `(x.presentation α).φ` followed by the arrow
  -- `eqToHom` of `(x.presentation α).b = (y.presentation α).b`
  -- (`markingIso_trans_φ`), which does not change the pullback.
  have h : α.val.chart.pullback (α.val.perturbation e).val (ε.trans (y.presentation α).φ) (v ∘ ε) z
      =
      α.val.chart.pullback (α.val.perturbation e).val (x.presentation α).φ (v ∘ ε) z := by
    refine Eq.trans ?_ (α.val.chart.pullback_comp_eqToHom (α.val.perturbation e).val
      (b_eq_of_hom f α) (D := ⟨_, _, _, _, (x.presentation α).marking⟩) (x.presentation α).φ (v ∘ ε)
          z)
    rw [markingIso_trans_φ f α, AuxiliaryMarkedCurve.comp_def]
  rw [← toIso_markingIso _ (AuxiliaryMarkedCurve.val_comp_hom (homToElements f)) α,
    AuxiliaryIso.coe_toIso, ← h, α.val.chart.pullback_trans,
    α.val.chart.pullback_eq_pullback_const (α.val.perturbation e).val (y.presentation α).φ v]
  -- The two sides differ only by `Function.comp_apply` and the abbreviation `ε`.
  rfl

/-- **The perturbation terms along `(x.presentation α).φ` and `(y.presentation α).φ` are related by
an arrow.** For an arrow `f : x ⟶ y` of thickened maps with underlying isomorphism of nodal curves
`ε` and an almost complex structure `J` of `M`, the perturbation term of `α` along
`(x.presentation α).φ` at `v ∘ ε`, `z` and `e` is the one along `(y.presentation α).φ` at `v`, `ε z`
and `e`, composed with the real derivative of `ε` at `z`. This is the hypothesis on the perturbation
terms of `SymplecticGeometry.StableMap.isRegularAt_comp_iso_iff`. -/
theorem pullbackPerturbation_toFun_comp_hom (f : x ⟶ y) (α : A)
    (J : SmoothAlmostComplexStructure I M) (v : (Σ i, y.curve.X i) → M) (z : Σ i, x.curve.X i)
    (e : α.val.E) :
    (α.val.pullbackPerturbation J (x.presentation α).φ).toFun (v ∘ (homToElements f).hom.toIso) z e
        =
      ((α.val.pullbackPerturbation J (y.presentation α).φ).toFun v ((homToElements f).hom.toIso z)
          e).comp
        ((homToElements f).hom.toIso.realMFDeriv z) := by
  rw [Datum.pullbackPerturbation_toFun_apply, Datum.pullbackPerturbation_toFun_apply,
    pullback_comp_hom f α e v z, ← Iso.realMFDeriv_def]
  ext w
  exact LinearMap.congr_fun (((homToElements f).hom.toIso.isComplexLinear_realMFDeriv
    z).complexAntilinearPart_comp_right _) w

/-- **The frozen terms under an arrow of thickened maps.** For an arrow `f : x ⟶ y` of thickened
maps with underlying isomorphism of curves `ε`, the frozen perturbation term of `x` at `v ∘ ε`,
`z` and `e` is that of `y` at `v`, `ε z` and `e`, composed with the real derivative of `ε` at
`z`. This is the hypothesis on the perturbation terms of
`SymplecticGeometry.StableMap.isRegularAt_comp_iso_iff`. -/
theorem frozenPerturbation_toFun_comp_hom (f : x ⟶ y) (v : (Σ i, y.curve.X i) → M)
    (z : Σ i, x.curve.X i) (e : (α : A) → α.val.E) :
    x.frozenPerturbation.toFun (v ∘ (homToElements f).hom.toIso) z e =
      (y.frozenPerturbation.toFun v ((homToElements f).hom.toIso z) e).comp
        ((homToElements f).hom.toIso.realMFDeriv z) := by
  rw [frozenPerturbation_toFun_apply, frozenPerturbation_toFun_apply, p_eq_of_hom f,
    ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Datum.pullbackPerturbation_toFun_apply, ← Datum.pullbackPerturbation_toFun_apply,
    pullbackPerturbation_toFun_comp_hom f]

end ThickenedMap

end StableMap

end SymplecticGeometry

end
