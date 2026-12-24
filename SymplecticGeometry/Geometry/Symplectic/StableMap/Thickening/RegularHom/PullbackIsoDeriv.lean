/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularHom.Marks
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart

/-!
# The derivative in the marks of the pullback under an arrow of thickened maps
Let `f : x ⟶ y` be an arrow of thickened maps, with underlying isomorphism of curves
`ε = (ThickenedMap.homToElements f).hom`, and let `w` be a family of unfoldings at the base points
`(y.presentation α).b`. Transporting `w α` along the equality
`(x.presentation α).b = (y.presentation α).b` (`ThickenedMap.b_eq_of_hom`) gives an unfolding at
`(x.presentation α).b`. This file shows that the derivative in the marks of the pullback of a
perturbation (`CurveChart.pullbackIsoDeriv`) for the transported unfolding at
`(x.presentation α).φ z` is the one for `w α` at `(y.presentation α).φ (ε z)`, a step towards the
invariance of the regular locus of the thickened spaces under isomorphisms of thickened maps
([Pardon2016], Definitions 9.2.3 and 9.2.5).

## Main results

* `SymplecticGeometry.StableMap.ThickenedMap.pullbackIsoDeriv_φ_hom`: the statement for an arrow
  of thickened maps. It is the transport along an equality of base points,
  `SymplecticGeometry.CurveChart.pullbackIsoDeriv_eqRec`, once `ThickenedMap.φ_hom_apply` writes
  `(y.presentation α).φ (ε z)` as the image of `(x.presentation α).φ z` under `eqToHom`.
* `SymplecticGeometry.StableMap.ThickenedMap.markTermIn_hom`: the mark terms in a fixed direction
  of the auxiliary marks (`ThickenedMap.markTermIn`), for the transported family of unfoldings,
  are related by the real derivative of `ε`, as the perturbation terms are in
  `ThickenedMap.pullbackPerturbation_toFun_comp_hom`. The derivative of `ε` is complex linear, so
  it commutes with taking antilinear parts.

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
  {A : Finset (Datum I M g n)} {x y : ThickenedMap Jfam β A}

/-- **The derivative in the marks under an arrow of thickened maps.** For an arrow `f : x ⟶ y` of
thickened maps with underlying isomorphism of curves `ε`, a datum `α` and an unfolding `w` at
`(y.presentation α).b`, the derivative in the marks of the pullback of the perturbation of `e` for
the unfolding at `(x.presentation α).b` transported from `w` along
`(x.presentation α).b = (y.presentation α).b`, at `(x.presentation α).φ z`, is the one for `w` at
`(y.presentation α).φ (ε z)`. -/
theorem pullbackIsoDeriv_φ_hom (f : x ⟶ y) (α : A) (e : α.val.E)
    (w : α.val.chart.Unfolding (y.presentation α).b) (z : Σ i, x.curve.X i) (q : M) :
    α.val.chart.pullbackIsoDeriv (α.val.perturbation e).val ((b_eq_of_hom f α).symm ▸ w)
        ((x.presentation α).φ z) q =
      α.val.chart.pullbackIsoDeriv (α.val.perturbation e).val w
        ((y.presentation α).φ
            (DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
          (homToElements f).hom z)) q := by
  rw [φ_hom_apply f, ← CurveChart.pullbackIsoDeriv_eqRec _ (b_eq_of_hom f α)]

/-- **The mark terms in a given direction under an arrow of thickened maps.** For an arrow
`f : x ⟶ y` of thickened maps with underlying isomorphism of curves `ε` and a family `w` of
unfoldings at the points `(y.presentation α).b`, transported along
`(x.presentation α).b = (y.presentation α).b` to the points `(x.presentation α).b`, the mark term of
`x` at `z` in a direction `d` of the auxiliary marks is the mark term of `y` at `ε z` in the same
direction, composed with the real derivative of `ε` at `z`. -/
theorem markTermIn_hom (f : x ⟶ y) (w : ∀ α : A, α.val.chart.Unfolding (y.presentation α).b) (α : A)
    (z : Σ i, x.curve.X i) (q : M) (d : Fin α.val.r → ℂ) (e : α.val.E) :
    x.markTermIn (fun α ↦ (b_eq_of_hom f α).symm ▸ w α) α z q d e =
      (y.markTermIn w α ((homToElements f).hom.toIso z) q d e).comp
        ((homToElements f).hom.toIso.realMFDeriv z) := by
  rw [markTermIn_apply, markTermIn_apply, AuxiliaryIso.coe_toIso, pullbackIsoDeriv_φ_hom f,
    mfderiv_φ_eq_comp_hom f α z, p_eq_of_hom f]
  ext v
  -- The linear map is given explicitly: with `_`, elaboration times out.
  exact LinearMap.congr_fun (((homToElements f).hom.toIso.isComplexLinear_realMFDeriv
    z).complexAntilinearPart_comp_right
      (((α.val.chart.pullbackIsoDeriv (α.val.perturbation e).val (w α)
          ((y.presentation α).φ ((homToElements f).hom.toIso z)) q d).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (y.presentation α).φ ((homToElements f).hom.toIso z)) : ℂ →L[ℝ]
            F) :
          ℂ →ₗ[ℝ] F)) v

end ThickenedMap

end StableMap

end SymplecticGeometry

end
