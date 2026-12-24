/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Perturbation
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.PullbackTangentBundle

/-!
# The perturbation term on a cylinder is smooth in the target point

On the cylinder `i` of a trajectory domain, at a point with coordinates `z = (s, t)`, the
perturbation term `ThickeningDatum.cylinderPerturbation` of a datum, evaluated at the constant
map with value `y`, is a real linear map from `ℝ × ℝ` to `T_y M`. This file shows that for a
fixed vector `w` of `ℝ × ℝ` its value on `w` is smooth in `(z, y)`, and so a smooth section of
`TM` in `y` for each `z`:

* `SymplecticGeometry.Floer.ThickeningDatum.contMDiff_uncurry_cylinderPerturbation_tangentBundle`:
  the map `(z, y) ↦ (y, α.cylinderPerturbation h m e φ (fun _ ↦ y) i z w)` is smooth from
  `(ℝ × ℝ) × M` to `TM`.
* `SymplecticGeometry.Floer.ThickeningDatum.contMDiff_cylinderPerturbation_tangentBundle`: the
  map `y ↦ (y, α.cylinderPerturbation h m e φ (fun _ ↦ y) i z w)` is smooth from `M` to `TM`.
* `SymplecticGeometry.Floer.ThickeningDatum.cylinderPerturbation_eq_const`: at `z` the term
  depends on the map only through its value at the point `z`, so it is the term at that constant
  map.

On the segment of the datum the term is the pullback of the perturbation at the point
`Complex.cylinderExp z` of the cylinder, on the tangent vector `OnePoint.cylinderExpDeriv z w`, so
this is `SymplecticGeometry.CurveChart.contMDiff_pullback_tangentBundle` restricted to these
tangent vectors; off the segment the term vanishes. Both cases are handled at once by
`SymplecticGeometry.Floer.TrajectoryDomain.contMDiff_segmentSphereTerm_tangentBundle`, applied
at the sphere `D.cylinders i` and composed with the tangent vectors
`OnePoint.cylinderExpDeriv z w`, smooth in `z` by
`OnePoint.contMDiff_cylinderExpDeriv_tangentBundle`. The proof follows
that of
`SymplecticGeometry.Floer.ThickeningDatum.contMDiff_spherePerturbation_tangentBundle`, the
counterpart on the spheres.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2.
-/

public section

open TauCeti TauCeti.NodalGluing
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

namespace ThickeningDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E E}
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : TauCeti.SmoothTwoForm I M} {k : ℕ} (α : ThickeningDatum ω k)
  {D : TrajectoryDomain} {a b : Fin (D.length + 2)} (h : a < b)
  {m : Marking (D.segment a b h).data (Fin 2 ⊕ Fin α.r)} {b₀ : α.chart.B}

/-- The perturbation term of a datum on a cylinder at `z` depends on the map `u` only through its
value at the point `z` of the cylinder. -/
theorem cylinderPerturbation_eq_const (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (u : D.punctured → M)
    (i : Fin (D.length + 1)) (z : ℝ × ℝ) :
    α.cylinderPerturbation h m e φ u i z =
      α.cylinderPerturbation h m e φ (fun _ ↦ u (D.cylinderPoint i z)) i z := by
  rw [cylinderPerturbation_def, cylinderPerturbation_def]

variable (m) in
/-- **The perturbation term of a datum on a cylinder is smooth in the point of the cylinder and
the target point.** On the cylinder `i` of `D`, the map that sends a pair `(z, y)` of coordinates
`z` on the cylinder and a point `y` of `M` to the value on the vector `w` of the perturbation term
`α.cylinderPerturbation h m e φ` at `z` and at the constant map with value `y` is smooth from
`(ℝ × ℝ) × M` to `TM`. -/
theorem contMDiff_uncurry_cylinderPerturbation_tangentBundle (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (i : Fin (D.length + 1))
    (w : ℝ × ℝ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent (⊤ : ℕ∞) fun q : (ℝ × ℝ) × M ↦
      (⟨q.2, α.cylinderPerturbation h m e φ (fun _ ↦ q.2) i q.1 w⟩ : TangentBundle I M) := by
  refine ((TrajectoryDomain.contMDiff_segmentSphereTerm_tangentBundle
      (fun q ↦ α.chart.pullback (α.perturbation e).val φ fun _ ↦ q)
      (α.chart.contMDiff_pullback_tangentBundle
        (α.chart.perturbationForms_le_smoothRelativeForms (α.perturbation e).property)
        (α.chart.perturbationForms_le_relativeFormsVanishingNear_nodes (α.perturbation e).property)
        φ) (D.cylinders i)).comp
      (((OnePoint.contMDiff_cylinderExpDeriv_tangentBundle w).comp contMDiff_fst).prodMk
        contMDiff_snd)).congr fun q ↦ ?_
  rw [cylinderPerturbation_def, TrajectoryDomain.segmentCylinderTerm_def]
  simp only [Function.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]

variable (m) in
/-- **The perturbation term of a datum on a cylinder is smooth in the target point.** On the
cylinder `i` of `D`, at the point with coordinates `z`, the map that sends a point `y` of `M` to
the value on the vector `w` of the perturbation term `α.cylinderPerturbation h m e φ` at the
constant map with value `y` is a smooth section of `TM`. -/
theorem contMDiff_cylinderPerturbation_tangentBundle (e : α.E)
    (φ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) m (α.chart.fibre b₀).marking) (i : Fin (D.length + 1))
    (z w : ℝ × ℝ) :
    ContMDiff I I.tangent (⊤ : ℕ∞) fun y : M ↦
      (⟨y, α.cylinderPerturbation h m e φ (fun _ ↦ y) i z w⟩ : TangentBundle I M) :=
  (α.contMDiff_uncurry_cylinderPerturbation_tangentBundle h m e φ i w).comp
    (contMDiff_const.prodMk contMDiff_id)

end ThickeningDatum

end Floer

end SymplecticGeometry

end
