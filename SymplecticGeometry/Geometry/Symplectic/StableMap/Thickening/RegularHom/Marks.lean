/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreIso

/-!
# The extra marks under an arrow of thickened maps
Let `f : x ⟶ y` be an arrow of thickened maps, with underlying isomorphism of curves
`ε = (ThickenedMap.homToElements f).hom`, so that `y.u ∘ ε = x.u`
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.val_comp_hom`). For each datum `α`, `ε` is an arrow
`ThickenedMap.markingIso ε _ α` from the curve marked by `(x.presentation α).marking` to the one
marked by `(y.presentation α).marking`. This file compares the isomorphisms `(x.presentation α).φ`
and `(y.presentation α).φ` to the fibres of the chart of `α` through this arrow, a step towards the
invariance of the regular locus of the thickened spaces under isomorphisms of thickened maps
([Pardon2016], Definitions 9.2.3 and 9.2.5).

## Main results

* `SymplecticGeometry.StableMap.ThickenedMap.symm_trans_markingIso_trans_φ`: the arrow
  `(x.presentation α).φ.symm.trans ((markingIso ε _ α).trans (y.presentation α).φ)` from the fibre
  over `(x.presentation α).b` to the fibre over `(y.presentation α).b` is the arrow `eqToHom` given
  by the equality of base points `ThickenedMap.b_eq_of_hom f α`. It fixes every point of the total
  space of the chart (`ThickenedMap.chartPoint_map_hom_apply`), so
  `SymplecticGeometry.CurveChart.exists_eq_eqToHom_of_fibreHomeomorph` applies.
* `SymplecticGeometry.StableMap.ThickenedMap.markingIso_trans_φ`,
  `SymplecticGeometry.StableMap.ThickenedMap.φ_hom_apply`: the same, as `markingIso` followed by
  `(y.presentation α).φ`, and point by point.
* `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_φ_eq_comp_hom`: the real derivative of
  `(x.presentation α).φ` at `z` is that of `(y.presentation α).φ` at `ε z` composed with the real
  derivative of `ε` at `z`, by the chain rule `TauCeti.NodalGluing.AuxiliaryIso.mfderiv_trans` for
  `(y.presentation α).φ` after `markingIso`, whose isomorphism of curves is `ε`: by
  `markingIso_trans_φ`, the composite is `(x.presentation α).φ` followed by an arrow `eqToHom`
  between the fibres, which does not change the derivative
  (`TauCeti.NodalGluing.AuxiliaryMarkedCurve.mfderiv_trans_eqToHom`).
* `SymplecticGeometry.StableMap.ThickenedMap.apply_marking_point_inr`: an isomorphism `e` of the
  marked curves with `y.u ∘ e = x.u` sends the `k`-th extra mark of `x` for `α` to the `σ k`-th
  one of `y`, where `σ` is the permutation of `markingIso e he α`; for `e = ε` this is the case
  of the arrow `f`.
* `SymplecticGeometry.StableMap.ThickenedMap.perm_markingIso_trans_perm_φ`: the permutations of the
  extra marks satisfy `σ.trans (y.presentation α).φ.perm = (x.presentation α).φ.perm` for the
  permutation `σ` of `markingIso ε _ α`, since an arrow `eqToHom` has the identity permutation
  (`TauCeti.NodalGluing.AuxiliaryMarkedCurve.perm_eqToHom`).

## Unfoldings at the base points of `x` and of `y`
A family `w` of unfoldings `CurveChart.Unfolding (y.presentation α).b` gives one at the points
`(x.presentation α).b` by the plain transport `(ThickenedMap.b_eq_of_hom f α).symm ▸ w α`; no named
transport is introduced. The open set `U` of an unfolding at `b` lies in the tuples of points of the
normalization of the curve over `b`, a type that depends on `b`, so the lemmas that would say what
the `U`, `base` and `iso` of a named transport are could only be stated with a cast of that type,
and would restate the transport. A statement that compares data of `(b_eq_of_hom f α).symm ▸ w α` at
a point `(x.presentation α).φ z` with data of `w α` at `(y.presentation α).φ (ε z)` is reduced
instead to one unfolding and one point: `φ_hom_apply` writes `(y.presentation α).φ (ε z)` as the
image of `(x.presentation α).φ z` under `eqToHom`, and after generalizing `(y.presentation α).b` and
`subst` of the equality of base points, both the transport and `eqToHom` are identities.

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

/-- **The arrow between the fibres induced by an arrow of thickened maps is an identity.** For an
arrow `f : x ⟶ y` of thickened maps with underlying isomorphism of curves `ε` and a datum `α`, the
arrow `(x.presentation α).φ.symm.trans ((markingIso ε _ α).trans (y.presentation α).φ)` from the
curve over `(x.presentation α).b` to the curve over `(y.presentation α).b` is the arrow `eqToHom`
given by the equality `(x.presentation α).b = (y.presentation α).b`. -/
theorem symm_trans_markingIso_trans_φ (f : x ⟶ y) (α : A) :
    ((x.presentation α).φ.symm.trans
        ((markingIso _ (AuxiliaryMarkedCurve.val_comp_hom (homToElements f)) α).trans
            (y.presentation α).φ) :
        α.val.chart.fibre (x.presentation α).b ⟶ α.val.chart.fibre (y.presentation α).b) =
      eqToHom (congrArg α.val.chart.fibre (b_eq_of_hom f α)) := by
  obtain ⟨_, h⟩ := α.val.chart.exists_eq_eqToHom_of_fibreHomeomorph
    ((x.presentation α).φ.symm.trans
        ((markingIso _ (AuxiliaryMarkedCurve.val_comp_hom (homToElements f)) α).trans
            (y.presentation α).φ))
      fun q ↦ by
      obtain ⟨w, rfl⟩ := Quotient.exists_rep q
      obtain ⟨z, rfl⟩ := EquivLike.surjective (x.presentation α).φ w
      rw [Iso.gluedCurveHomeomorph_mk, AuxiliaryIso.coe_toIso, AuxiliaryIso.trans_apply,
        AuxiliaryIso.symm_apply_apply, AuxiliaryIso.trans_apply,
        ← CurveChart.pointOf_def, ← CurveChart.pointOf_def,
        ← CurveChart.Presentation.chartPoint_apply, ← CurveChart.Presentation.chartPoint_apply,
        coe_markingIso, chartPoint_map_hom_apply]
  exact h

/-- **An arrow of thickened maps intertwines the isomorphisms to the fibres**, up to the equality of
base points: for an arrow `f : x ⟶ y` with underlying isomorphism of curves `ε`, the point
`(y.presentation α).φ (ε z)` of the curve over `(y.presentation α).b` is the image of
`(x.presentation α).φ z` under the arrow `eqToHom` given by
`(x.presentation α).b = (y.presentation α).b`. -/
theorem φ_hom_apply (f : x ⟶ y) (α : A) (z : Σ i, x.curve.X i) :
    (y.presentation α).φ (DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
      (homToElements f).hom z) =
      DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ (α.val.chart.fibre (x.presentation α).b).marking
        (α.val.chart.fibre (y.presentation α).b).marking)
        (eqToHom (congrArg α.val.chart.fibre (b_eq_of_hom f α))) ((x.presentation α).φ z) := by
  rw [← symm_trans_markingIso_trans_φ f α, AuxiliaryIso.trans_apply,
    AuxiliaryIso.symm_apply_apply, AuxiliaryIso.trans_apply, coe_markingIso]

/-- **An arrow of thickened maps intertwines the isomorphisms to the fibres**, as arrows: for an
arrow `f : x ⟶ y` with underlying isomorphism of curves `ε`, the arrow `markingIso ε _ α` followed
by `(y.presentation α).φ` is `(x.presentation α).φ` followed by the arrow `eqToHom` given by
`(x.presentation α).b = (y.presentation α).b`. -/
theorem markingIso_trans_φ (f : x ⟶ y) (α : A) :
    (markingIso _ (AuxiliaryMarkedCurve.val_comp_hom (homToElements f)) α).trans
        (y.presentation α).φ =
      (x.presentation α).φ.trans (eqToHom (congrArg α.val.chart.fibre (b_eq_of_hom f α))) := by
  rw [← symm_trans_markingIso_trans_φ f α, ← AuxiliaryIso.trans_assoc,
    AuxiliaryIso.self_trans_symm, AuxiliaryIso.refl_trans]

/-- **The differential of `(x.presentation α).φ` through an arrow of thickened maps.** For an arrow
`f : x ⟶ y` with underlying isomorphism of curves `ε`, the real derivative of `(x.presentation α).φ`
at `z` is that of `(y.presentation α).φ` at `ε z` composed with the real derivative of `ε` at `z`,
all three read as maps `ℂ →L[ℝ] ℂ`. -/
theorem mfderiv_φ_eq_comp_hom (f : x ⟶ y) (α : A) (z : Σ i, x.curve.X i) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.presentation α).φ z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (y.presentation α).φ ((homToElements f).hom.toIso z)).comp
        ((homToElements f).hom.toIso.realMFDeriv z) := by
  -- Read the isomorphism of curves as that of the arrow `markingIso` between the curves marked by
  -- `(x.presentation α).marking` and `(y.presentation α).marking`; following `(x.presentation α).φ`
  -- by the arrow `eqToHom` between the fibres does not change its derivative, and the composite is
  -- `markingIso` followed by `(y.presentation α).φ`, so that the chain rule for arrows applies.
  rw [← toIso_markingIso _ (AuxiliaryMarkedCurve.val_comp_hom (homToElements f)) α,
    ← AuxiliaryMarkedCurve.mfderiv_trans_eqToHom (congrArg _ (b_eq_of_hom f α)) (x.presentation α).φ
        z,
    ← markingIso_trans_φ, AuxiliaryIso.mfderiv_trans, Iso.realMFDeriv_def]
  -- `rfl`: `Iso.realMFDeriv` types its codomain as the tangent space at the component point
  -- `(e z).2`, while `mfderiv` on the sigma type uses the tangent space at `e z`. Both are `ℂ`,
  -- so the two sides agree only once `TangentSpace` is unfolded.
  rfl

/-- **The extra marks under an isomorphism of thickened maps**: an isomorphism `e` of the marked
curves of `x` and `y` with `y.u ∘ e = x.u` sends the `k`-th extra mark of `x` for a datum `α` to
the `σ k`-th extra mark of `y` for `α`, where `σ` is the permutation of `markingIso e he α`. -/
theorem apply_marking_point_inr (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
    (he : y.u ∘ e = x.u) (α : A) (k : Fin α.val.r) :
    e ((x.presentation α).marking.point (.inr k)) =
      (y.presentation α).marking.point (.inr ((markingIso e he α).perm k)) := by
  rw [← (markingIso e he α).apply_inr k, coe_markingIso]

/-- **The permutations of the extra marks under an arrow of thickened maps**: for the permutation
`σ` of `markingIso ε _ α`, the permutation of `(x.presentation α).φ` is `σ` followed by the
permutation of `(y.presentation α).φ`. -/
theorem perm_markingIso_trans_perm_φ (f : x ⟶ y) (α : A) :
    (markingIso _ (AuxiliaryMarkedCurve.val_comp_hom (homToElements f)) α).perm.trans
        (y.presentation α).φ.perm =
      (x.presentation α).φ.perm := by
  have h := congrArg (AuxiliaryIso.perm (m := (α.val.chart.fibre (x.presentation α).b).marking)
    (m' := (α.val.chart.fibre (y.presentation α).b).marking)) (symm_trans_markingIso_trans_φ f α)
  rw [AuxiliaryMarkedCurve.perm_eqToHom, AuxiliaryIso.perm_trans, AuxiliaryIso.perm_trans,
    AuxiliaryIso.perm_symm, Equiv.Perm.one_def, Equiv.trans_eq_refl_iff_symm_eq,
    Equiv.symm_symm] at h
  exact h.symm

end ThickenedMap

end StableMap

end SymplecticGeometry

end
