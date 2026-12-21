/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
import SymplecticGeometry.Analysis.Convex.OrderPolytope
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
(`SymplecticGeometry.exists_contDiffOn_mapsTo_surjOn_orderPolytope`). The family `J' ∘ φ` is
then smooth on an open set of parameters, and Tau Ceti's theorem applies to it.

## Main results

* `SymplecticGeometry.exists_contDiffOn_mapsTo_surjOn_orderPolytope`: a smooth map from an open
  set of a normed space into the simplex `orderPolytope (Fin n)` that maps a compact subset onto
  it.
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

/-- **The simplex is a smooth image of a compact set in an open set.** There are an open set `U`
of `Fin (n + 1) → ℝ`, a compact set `C ⊆ U` and a map `φ`, smooth on `U`, that maps `U` into the
simplex `orderPolytope (Fin n)` and `C` onto it. The map is
`z ↦ baryToSimplexCoords n (z_i ^ 2 / ∑ⱼ z_j ^ 2)` on the nonzero `z`, and `C` is the set of
square roots of the barycentric coordinates of the points of the simplex. -/
theorem exists_contDiffOn_mapsTo_surjOn_orderPolytope (n : ℕ) :
    ∃ (U C : Set (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → Fin n → ℝ), IsOpen U ∧ C ⊆ U ∧
      IsCompact C ∧ ContDiffOn ℝ (⊤ : ℕ∞) φ U ∧ MapsTo φ U (orderPolytope (Fin n)) ∧
      SurjOn φ C (orderPolytope (Fin n)) := by
  set U : Set (Fin (n + 1) → ℝ) := {z | ∑ j, z j ^ 2 ≠ 0}
  set r : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun b i ↦ √(simplexCoordsToBary n b i)
  set φ : (Fin (n + 1) → ℝ) → Fin n → ℝ :=
    fun z ↦ baryToSimplexCoords n fun i ↦ z i ^ 2 / ∑ j, z j ^ 2
  have hr (b : Fin n → ℝ) (hb : b ∈ orderPolytope (Fin n)) :
      (fun i ↦ r b i ^ 2) = simplexCoordsToBary n b :=
    funext fun i ↦ Real.sq_sqrt (simplexCoordsToBary_nonneg hb i)
  have hrsum (b : Fin n → ℝ) (hb : b ∈ orderPolytope (Fin n)) : ∑ j, r b j ^ 2 = 1 := by
    rw [show ∑ j, r b j ^ 2 = ∑ j, simplexCoordsToBary n b j from
      sum_congr rfl fun j _ ↦ congrFun (hr b hb) j, sum_simplexCoordsToBary]
  refine ⟨U, r '' orderPolytope (Fin n), φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · rintro _ ⟨b, hb, rfl⟩
    simp only [U, mem_ofPred_eq, hrsum b hb]
    exact one_ne_zero
  · exact isCompact_orderPolytope.image (continuous_pi fun i ↦
      ((continuous_apply i).comp (simplexCoordsToBary n).continuous_of_finiteDimensional).sqrt)
  · refine (LinearMap.toContinuousLinearMap (baryToSimplexCoords n)).contDiff.comp_contDiffOn ?_
    refine contDiffOn_pi.2 fun i ↦ ?_
    exact ContDiffOn.div (by fun_prop) (by fun_prop) fun z hz ↦ hz
  · intro z hz
    refine baryToSimplexCoords_mem_orderPolytope (fun i ↦ by positivity) ?_
    rw [← sum_div]
    exact div_self hz
  · rintro b hb
    refine ⟨r b, mem_image_of_mem r hb, ?_⟩
    simp only [φ, hrsum b hb, div_one]
    rw [hr b hb, baryToSimplexCoords_simplexCoordsToBary]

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
