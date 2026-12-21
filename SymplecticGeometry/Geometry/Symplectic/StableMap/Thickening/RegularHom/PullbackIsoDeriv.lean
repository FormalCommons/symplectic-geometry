/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.MarkTerm
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.RegularHom.Marks
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart

/-!
# The derivative in the marks of the pullback under an arrow of thickened maps

Let `f : x ⟶ y` be an arrow of thickened maps, with underlying isomorphism of curves
`ε = (ThickenedMap.homToElements f).hom`, and let `w` be a family of unfoldings at the base points
`y.b α`. Transporting `w α` along the equality `x.b α = y.b α` (`ThickenedMap.b_eq_of_hom`) gives
an unfolding at `x.b α`. This file shows that the derivative in the marks of the pullback of a
perturbation (`Datum.pullbackIsoDeriv`) for the transported unfolding at `x.φ α z` is the one for
`w α` at `y.φ α (ε z)`, a step towards the invariance of the regular locus of the thickened spaces
under isomorphisms of thickened maps ([Pardon2016], Definitions 9.2.3 and 9.2.5).

## Main results

* `SymplecticGeometry.StableMap.Datum.pullbackIsoDeriv_eqRec`: for an equality of base points
  `h : b = b'` and an unfolding `w` at `b'`, the derivative in the marks for the transport
  `h.symm ▸ w` at a point `z` of the curve over `b` is the one for `w` at the image of `z` under
  the arrow `eqToHom` given by `h`. After `subst h`, both the transport and `eqToHom` are
  identities.
* `SymplecticGeometry.StableMap.ThickenedMap.pullbackIsoDeriv_φ_hom`: the statement for an arrow
  of thickened maps, where `ThickenedMap.φ_hom_apply` writes `y.φ α (ε z)` as the image of
  `x.φ α z` under `eqToHom`.
* `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_φ_eq_comp_hom`: the real derivative of
  `x.φ α` at `z` is that of `y.φ α` at `ε z` composed with the real derivative of `ε` at `z`, by
  the chain rule for `y.φ α ∘ ε`, which is `x.φ α` once the equality of base points is
  substituted.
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

namespace Datum

/-- **The derivative in the marks along a transported unfolding.** For an equality `h : b = b'`
of base points of the chart of a datum `α` and an unfolding `w` at `b'`, the derivative in the
marks of the pullback of the perturbation of `e` for the unfolding `h.symm ▸ w` at `b`, at a
point `z` of the curve over `b`, is the one for `w` at the image of `z` under the arrow
`eqToHom` from the curve over `b` to the curve over `b'`. -/
theorem pullbackIsoDeriv_eqRec (α : Datum I M g n) (e : α.E) {b b' : α.chart.B} (h : b = b')
    (w : α.chart.Unfolding b') (z : Σ i, (α.chart.fibre b).X i) (q : M) :
    α.pullbackIsoDeriv e (h.symm ▸ w) z q =
      α.pullbackIsoDeriv e w
        (DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ (α.chart.fibre b).marking
          (α.chart.fibre b').marking) (eqToHom (congrArg α.chart.fibre h)) z) q := by
  subst h
  rw [eqToHom_refl, AuxiliaryMarkedCurve.id_def, AuxiliaryIso.refl_apply]

end Datum

namespace ThickenedMap

variable {P : Type} {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} {x y : ThickenedMap Jfam β A}

/-- **The derivative in the marks under an arrow of thickened maps.** For an arrow `f : x ⟶ y` of
thickened maps with underlying isomorphism of curves `ε`, a datum `α` and an unfolding `w` at
`y.b α`, the derivative in the marks of the pullback of the perturbation of `e` for the unfolding
at `x.b α` transported from `w` along `x.b α = y.b α`, at `x.φ α z`, is the one for `w` at
`y.φ α (ε z)`. -/
theorem pullbackIsoDeriv_φ_hom (f : x ⟶ y) (α : A) (e : α.val.E)
    (w : α.val.chart.Unfolding (y.b α)) (z : Σ i, x.curve.X i) (q : M) :
    α.val.pullbackIsoDeriv e ((b_eq_of_hom f α).symm ▸ w) (x.φ α z) q =
      α.val.pullbackIsoDeriv e w
        (y.φ α (DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
          (homToElements f).hom z)) q := by
  rw [φ_hom_apply f, ← Datum.pullbackIsoDeriv_eqRec _ _ (b_eq_of_hom f α)]

/-- **The differential of `x.φ α` through an arrow of thickened maps.** For an arrow `f : x ⟶ y`
with underlying isomorphism of curves `ε`, the real derivative of `x.φ α` at `z` is that of
`y.φ α` at `ε z` composed with the real derivative of `ε` at `z`, all three read as maps
`ℂ →L[ℝ] ℂ`. -/
theorem mfderiv_φ_eq_comp_hom (f : x ⟶ y) (α : A) (z : Σ i, x.curve.X i) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (y.φ α) ((homToElements f).hom.toIso z)).comp
        ((homToElements f).hom.toIso.realMFDeriv z) := by
  set ε := (homToElements f).hom.toIso
  -- Generalize the base point `y.b α`, so that the equality of base points can be substituted.
  have key : ∀ {b} (h : x.b α = b) (ψ : AuxiliaryIso 𝓘(ℂ) ∞ (y.marking α)
      (α.val.chart.fibre b).marking), (∀ z, ψ (ε z) = DFunLike.coe
        (F := AuxiliaryIso 𝓘(ℂ) ∞ (α.val.chart.fibre (x.b α)).marking
          (α.val.chart.fibre b).marking) (eqToHom (congrArg α.val.chart.fibre h)) (x.φ α z)) →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (ε z)).comp (ε.realMFDeriv z) := by
    intro b h ψ hψ
    subst h
    simp only [eqToHom_refl, AuxiliaryMarkedCurve.id_def, AuxiliaryIso.refl_apply] at hψ
    have hc : (x.φ α : (Σ i, x.curve.X i) → _) = ψ ∘ ε := funext fun z ↦ (hψ z).symm
    rw [hc, Iso.realMFDeriv_def, ← AuxiliaryIso.coe_toIso ψ]
    exact mfderiv_comp z (ψ.toIso.mdifferentiableAt_real (ε z)) (ε.mdifferentiableAt_real z)
  exact key (b_eq_of_hom f α) (y.φ α) fun z ↦ φ_hom_apply f α z

/-- **The mark terms in a given direction under an arrow of thickened maps.** For an arrow
`f : x ⟶ y` of thickened maps with underlying isomorphism of curves `ε` and a family `w` of
unfoldings at the points `y.b α`, transported along `x.b α = y.b α` to the points `x.b α`, the
mark term of `x` at `z` in a direction `d` of the auxiliary marks is the mark term of `y` at
`ε z` in the same direction, composed with the real derivative of `ε` at `z`. -/
theorem markTermIn_hom (f : x ⟶ y) (w : ∀ α : A, α.val.chart.Unfolding (y.b α)) (α : A)
    (z : Σ i, x.curve.X i) (q : M) (d : Fin α.val.r → ℂ) (e : α.val.E) :
    x.markTermIn (fun α ↦ (b_eq_of_hom f α).symm ▸ w α) α z q d e =
      (y.markTermIn w α ((homToElements f).hom.toIso z) q d e).comp
        ((homToElements f).hom.toIso.realMFDeriv z) := by
  rw [markTermIn_apply, markTermIn_apply, AuxiliaryIso.coe_toIso, pullbackIsoDeriv_φ_hom f,
    mfderiv_φ_eq_comp_hom f α z, p_eq_of_hom f]
  ext v
  exact LinearMap.congr_fun (((homToElements f).hom.toIso.isComplexLinear_realMFDeriv
    z).complexAntilinearPart_comp_right
      (((α.val.pullbackIsoDeriv e (w α) (y.φ α ((homToElements f).hom.toIso z)) q d).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (y.φ α) ((homToElements f).hom.toIso z)) : ℂ →L[ℝ] F) :
          ℂ →ₗ[ℝ] F)) v
end ThickenedMap

end StableMap

end SymplecticGeometry

end
