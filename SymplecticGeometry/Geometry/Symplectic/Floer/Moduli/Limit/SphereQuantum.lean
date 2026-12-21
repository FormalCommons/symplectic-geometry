/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
import TauCeti.Geometry.Symplectic.Floer.Compactness.Quantization.Sphere

/-!
# A uniform energy quantum for the spheres of a family of Floer data

Let `M` be a compact boundaryless Hausdorff manifold with a closed two-form `ω`, and let
`σ : Floer.JHSimplex ω n` be a family of Floer data over the `n`-simplex. There is `ħ > 0` such
that, for every point `b` of the simplex, every smooth sphere `u : OnePoint ℂ → M` that is
pseudoholomorphic for `σ.J b` and not constant has energy `TauCeti.SmoothTwoForm.energy` at least
`ħ` (`SymplecticGeometry.Floer.JHSimplex.exists_pos_forall_le_energy`). The energy is that of the
spheres of a trajectory, `SymplecticGeometry.Floer.Trajectory.sphereEnergy`: the energy for the
complex structure and the complex orientation of the Riemann sphere.

The bound is Tau Ceti's `TauCeti.SmoothTwoForm.exists_pos_forall_le_sphereIntegral_parametric`,
with the energy read as the integral of `ω` over the class of the sphere by
`TauCeti.SmoothTwoForm.energy_eq_sphereIntegral`. That theorem asks for a family of structures
that is jointly `C²` on an open set of parameters containing the compact set, while a family of
Floer data is smooth on the simplex itself, through an extension `J'` that `ContDiffOn` sees only
there (`Floer.JHSimplex.exists_contDiffOn_J`). We pass between the two by reparametrizing the
simplex: the map `z ↦ baryToSimplexCoords n (z_i ^ 2 / ∑ⱼ z_j ^ 2)` is smooth on the open set of
nonzero `z : Fin (n + 1) → ℝ`, takes its values in the simplex, and maps a compact set onto it
(`SymplecticGeometry.exists_contDiffOn_mapsTo_surjOn_orderPolytope`, in
`SymplecticGeometry.Analysis.Convex.OrderedSimplex`). The family `J' ∘ φ` is
then smooth on an open set of parameters, and Tau Ceti's theorem applies to it.

## Main results

* `SymplecticGeometry.Floer.JHSimplex.exists_pos_forall_le_energy`: the uniform energy quantum
  for the nonconstant pseudoholomorphic spheres of the structures of a family of Floer data.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  §4.1, the lower bound for the energy of nonconstant pseudoholomorphic spheres.
-/

public section

open Finset Set TauCeti
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

namespace JHSimplex

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {n : ℕ}

/-- **A uniform energy quantum for the spheres of a family of Floer data.** Let `ω` be a closed
two-form on a compact boundaryless Hausdorff manifold `M`, and `σ` a family of Floer data over the
`n`-simplex. There is `ħ > 0` such that for every point `b` of the simplex, every smooth sphere
`u : OnePoint ℂ → M` that is pseudoholomorphic for `σ.J b` and not constant has energy at least
`ħ`, the energy for the complex structure and the complex orientation of the Riemann sphere. -/
theorem exists_pos_forall_le_energy (hω : ω.IsClosed) (σ : JHSimplex ω n) :
    ∃ ħ > 0, ∀ (b : orderPolytope (Fin n)) (u : OnePoint ℂ → M),
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u →
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (σ.J b) u →
        (¬ ∀ z z', u z = u z') →
          ħ ≤ ω.energy (σ.J b) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
              (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
            u := by
  obtain ⟨J', hJ'σ, hJ'⟩ := σ.exists_contDiffOn_J
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφU, hφC⟩ := exists_contDiffOn_mapsTo_surjOn_orderPolytope n
  -- On `U`, the family `J' ∘ φ` takes the values of `σ.J`, so it is tamed by `ω` there.
  have hJφ (p : Fin (n + 1) → ℝ) (hp : p ∈ U) : J' (φ p) = σ.J ⟨φ p, hφU hp⟩ :=
    hJ'σ ⟨φ p, hφU hp⟩
  obtain ⟨ħ, hħ, h⟩ := SmoothTwoForm.exists_pos_forall_le_sphereIntegral_parametric hω
    (J := fun p ↦ J' (φ p)) hU hCU hC
    (fun α ↦ by
      refine (((hJ' α).of_le (by simp)).comp
        ((hφ.of_le (by simp)).prodMap contDiffOn_id) ?_).congr ?_
      · exact fun q hq ↦ ⟨hφU hq.1, hq.2⟩
      · intro q _
        simp)
    (fun p hp ↦ by rw [hJφ p (hCU hp)]; exact σ.tames _)
  refine ⟨ħ, hħ, fun b u hu hhol hnc ↦ ?_⟩
  obtain ⟨p, hp, hpb⟩ := hφC b.property
  have hb : σ.J b = J' (φ p) := by
    rw [hJφ p (hCU hp)]
    exact congrArg σ.J (Subtype.ext hpb.symm)
  rw [hb] at hhol ⊢
  rw [SmoothTwoForm.energy_eq_sphereIntegral hω hu hhol]
  exact h hp u hu hhol hnc

end JHSimplex

end Floer

end SymplecticGeometry

end
