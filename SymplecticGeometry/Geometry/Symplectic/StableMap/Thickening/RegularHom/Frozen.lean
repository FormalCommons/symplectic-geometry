/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart

/-!
# The frozen perturbation term under an arrow of thickened maps

Let `f : x ⟶ y` be an arrow of thickened maps, with underlying isomorphism of curves
`ε = (ThickenedMap.homToElements f).hom`. This file relates the pullbacks of the perturbations of
a datum `α` along `x.φ α` and `y.φ α` through `ε`, a step towards the invariance of the regular
locus of the thickened spaces under isomorphisms of thickened maps ([Pardon2016],
Definitions 9.2.3 and 9.2.5).

* `SymplecticGeometry.StableMap.ThickenedMap.markingIsoOfHom f α`: the arrow `ε` read as an arrow
  of curves marked by `x.marking α` and `y.marking α`. Since `y.u ∘ ε = x.u`, it carries the points
  that `x.u` sends into the divisor of `α` onto those that `y.u` sends there, so
  `TauCeti.NodalGluing.AuxiliaryIso.ofImageRangeEq` applies, as for
  `SymplecticGeometry.StableMap.ThickenedMap.isotropyToAuxiliaryAut`.
* `SymplecticGeometry.StableMap.ThickenedMap.pullback_comp_hom`: for every map `v` from the
  normalization of `y`, the pullback along `x.φ α` for `v ∘ ε` at `z` is the pullback along
  `y.φ α` for `v` at `ε z`, composed with the differential of `ε` at `z`. The isomorphisms
  `x.φ α` and `y.φ α` land in the fibres over `x.b α` and `y.b α`, which are equal only
  propositionally (`ThickenedMap.b_eq_of_hom`); the arrow
  `(x.φ α).symm.trans ((markingIsoOfHom f α).trans (y.φ α))` between these fibres fixes every
  point of the total space of the chart (`ThickenedMap.chartPoint_map_hom_apply`), so
  `SymplecticGeometry.StableMap.Datum.pullback_trans_eq_of_fibreHomeomorph` removes it, and
  `Datum.pullback_trans` splits off the differential of `ε`.
* `SymplecticGeometry.StableMap.ThickenedMap.pullbackPerturbation_toFun_comp_hom`: the same for
  the perturbation terms `Datum.pullbackPerturbation J α (x.φ α)` and
  `Datum.pullbackPerturbation J α (y.φ α)`, for any almost complex structure `J` of `M`, in the
  form of the hypothesis of `SymplecticGeometry.StableMap.isRegularAt_comp_iso_iff`: the
  derivative of `ε` is complex linear, so it commutes with taking antilinear parts
  (`TauCeti.IsComplexLinear.complexAntilinearPart_comp_right`).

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

/-- **An arrow of thickened maps as an arrow of the curves marked for a datum.** The isomorphism
of curves underlying an arrow `f : x ⟶ y` carries the points that `x.u` sends into the divisor
of `α` onto those that `y.u` sends there, so it is an arrow from the curve marked by
`x.marking α` to the curve marked by `y.marking α`. It acts as `(homToElements f).hom`
(`ThickenedMap.coe_markingIsoOfHom`). -/
def markingIsoOfHom (f : x ⟶ y) (α : A) :
    AuxiliaryIso 𝓘(ℂ) ∞ (x.marking α) (y.marking α) :=
  AuxiliaryIso.ofImageRangeEq (homToElements f).hom.toIso
    (fun a ↦ by rw [x.marking_point_inl, y.marking_point_inl, AuxiliaryIso.coe_toIso,
      AuxiliaryIso.apply_inl])
    (by rw [x.range_marking_point_inr, y.range_marking_point_inr, AuxiliaryIso.coe_toIso,
      image_transversePoints_of_hom (homToElements f)])

/-- The isomorphism of nodal curves underlying `markingIsoOfHom f α` is that of the isomorphism of
curves underlying `f`. -/
@[simp]
theorem toIso_markingIsoOfHom (f : x ⟶ y) (α : A) :
    (markingIsoOfHom f α).toIso = (homToElements f).hom.toIso :=
  AuxiliaryIso.toIso_ofImageRangeEq ..

/-- The arrow `markingIsoOfHom f α` acts as the isomorphism of curves underlying `f`. -/
@[simp]
theorem coe_markingIsoOfHom (f : x ⟶ y) (α : A) :
    ⇑(markingIsoOfHom f α) =
      DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
        (homToElements f).hom :=
  AuxiliaryIso.coe_ofImageRangeEq ..

/-- **The pullback along `x.φ α` is the pullback along `y.φ α` through an arrow.** For an arrow
`f : x ⟶ y` of thickened maps with underlying isomorphism of nodal curves `ε`, every map `v` from
the normalization of the curve of `y` and every point `z`, the pullback of the perturbation of `e`
along `x.φ α`, for `v ∘ ε`, at `z`, is the pullback along `y.φ α`, for `v`, at `ε z`, composed with
the differential of `ε` at `z`. -/
theorem pullback_comp_hom (f : x ⟶ y) (α : A) (e : α.val.E) (v : (Σ i, y.curve.X i) → M)
    (z : Σ i, x.curve.X i) :
    α.val.pullback e (x.φ α) (v ∘ (homToElements f).hom.toIso) z =
      α.val.pullback e (y.φ α) v ((homToElements f).hom.toIso z) ∘ₗ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (homToElements f).hom.toIso z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ]
            TangentSpace 𝓘(ℝ, ℂ) ((homToElements f).hom.toIso z)) := by
  set ε := markingIsoOfHom f α
  -- The arrow between the fibres over `x.b α` and `y.b α` that `ε` induces through the `φ α`
  -- fixes every point of the total space of the chart, so it can be removed.
  have hfib := α.val.pullback_trans_eq_of_fibreHomeomorph e (x.φ α)
    ((x.φ α).symm.trans (ε.trans (y.φ α))) (x.φ α) (fun _ ↦ rfl) (fun w ↦ by
      obtain ⟨z', rfl⟩ := EquivLike.surjective (x.φ α) w
      rw [AuxiliaryIso.trans_apply, AuxiliaryIso.symm_apply_apply, AuxiliaryIso.trans_apply,
        ← chartPoint_def, ← chartPoint_def, coe_markingIsoOfHom, chartPoint_map_hom_apply])
    (v ∘ ε)
  have hcongr : α.val.pullback e ((x.φ α).trans ((x.φ α).symm.trans (ε.trans (y.φ α)))) =
      α.val.pullback e (ε.trans (y.φ α)) :=
    funext fun u ↦ α.val.pullback_congr e (funext fun w ↦ by
      simp only [AuxiliaryIso.trans_apply, AuxiliaryIso.symm_apply_apply]) u
  rw [← toIso_markingIsoOfHom f α, AuxiliaryIso.coe_toIso, ← hfib, hcongr, α.val.pullback_trans,
    α.val.pullback_eq_pullback_const e (y.φ α) v]
  -- The two sides differ only by `Function.comp_apply` and the abbreviation `ε`.
  rfl

/-- **The perturbation terms along `x.φ α` and `y.φ α` are related by an arrow.** For an arrow
`f : x ⟶ y` of thickened maps with underlying isomorphism of nodal curves `ε` and an almost
complex structure `J` of `M`, the perturbation term of `α` along `x.φ α` at `v ∘ ε`, `z` and `e`
is the one along `y.φ α` at `v`, `ε z` and `e`, composed with the real derivative of `ε` at `z`.
This is the hypothesis on the perturbation terms of
`SymplecticGeometry.StableMap.isRegularAt_comp_iso_iff`. -/
theorem pullbackPerturbation_toFun_comp_hom (f : x ⟶ y) (α : A)
    (J : SmoothAlmostComplexStructure I M) (v : (Σ i, y.curve.X i) → M) (z : Σ i, x.curve.X i)
    (e : α.val.E) :
    (α.val.pullbackPerturbation J (x.φ α)).toFun (v ∘ (homToElements f).hom.toIso) z e =
      ((α.val.pullbackPerturbation J (y.φ α)).toFun v ((homToElements f).hom.toIso z) e).comp
        ((homToElements f).hom.toIso.realMFDeriv z) := by
  rw [Datum.pullbackPerturbation_toFun_apply, Datum.pullbackPerturbation_toFun_apply,
    pullback_comp_hom f α e v z, ← Iso.realMFDeriv_def]
  ext w
  exact LinearMap.congr_fun (((homToElements f).hom.toIso.isComplexLinear_realMFDeriv
    z).complexAntilinearPart_comp_right _) w

end ThickenedMap

end StableMap

end SymplecticGeometry

end
