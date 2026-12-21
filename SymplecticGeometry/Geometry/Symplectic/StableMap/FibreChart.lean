/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
import SymplecticGeometry.Geometry.Manifold.Submersion.FibreChart
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Fibre charts of a family of nodal curves

Off the nodes, the projection of a family of nodal curves `F : NodalCurveFamily I B X Y` is a
submersion from the smooth locus `Y`, of dimension `dim B + 2`, to the base `B`
(`NodalCurveFamily.isSubmersion_proj_comp_incl`). Near any point `y₀` of `Y` the local normal
form of a submersion therefore gives a fibre chart
(`SymplecticGeometry.NodalCurveFamily.exists_fibreChart`): a partial diffeomorphism `σ` from a
box `V ×ˢ D` of `B × ℂ` onto an open neighbourhood of `y₀` in `Y`, over the base. It is a
diffeomorphism onto its image, with smooth inverse, which a smooth open embedding over the base
need not be. With such a `σ`, `PartialDiffeomorph.fibreTransport σ b` moves the part of a fibre
in the image of `σ` to the fibre over `b`, smoothly in `b`; its lemmas are in
`SymplecticGeometry/Geometry/Manifold/Submersion/FibreChart.lean`, for the map
`F.proj ∘ F.incl`.

The complement of `E` in `E × ℂ` that a submersion comes with is isomorphic to `ℂ`, by Tau Ceti's
`TauCeti.nonempty_continuousLinearEquiv_of_prod_continuousLinearEquiv`, so the fibre coordinate
of the chart can be taken in `ℂ`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012]
-/

public section

open Manifold Set
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace NodalCurveFamily

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (ModelProd H ℂ) Y] [IsManifold (I.prod 𝓘(ℝ, ℂ)) ∞ Y]

/-- **Fibre charts of a family of nodal curves.** For a base modelled without boundary on a
finite-dimensional space, around each point `y₀` of the smooth locus there are open sets
`V ∋ proj (incl y₀)` of the base and `D` of `ℂ` and a smooth partial diffeomorphism `σ` from
`V ×ˢ D` onto an open neighbourhood of `y₀` in the smooth locus, over the base:
`proj (incl (σ q)) = q.1` for `q ∈ V ×ˢ D`. -/
theorem exists_fibreChart [I.Boundaryless] [FiniteDimensional ℝ E]
    (F : NodalCurveFamily I B X Y) (y₀ : Y) :
    ∃ (V : Set B) (D : Set ℂ)
      (σ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) (B × ℂ) Y ∞),
      IsOpen V ∧ F.proj (F.incl y₀) ∈ V ∧ IsOpen D ∧ σ.source = V ×ˢ D ∧ y₀ ∈ σ.target ∧
      ∀ q ∈ σ.source, F.proj (F.incl (σ q)) = q.1 := by
  have h := (F.isSubmersion_proj_comp_incl.isSubmersionAt y₀).isSubmersionAtOfComplement_complement
  obtain ⟨e⟩ := TauCeti.nonempty_continuousLinearEquiv_of_prod_continuousLinearEquiv h.equiv.symm
    (ContinuousLinearEquiv.refl ℝ (E × ℂ))
  exact (h.trans_F e).exists_fibreChart

end NodalCurveFamily

end SymplecticGeometry

end
