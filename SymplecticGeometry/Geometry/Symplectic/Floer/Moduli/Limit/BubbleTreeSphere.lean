/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.OnePoint

/-!
# The levels of a bubble tree are pseudoholomorphic spheres

A level of Tau Ceti's bubble tree (`TauCeti.SmoothTwoForm.IsBubbleLevel`) records a map
`v : ℝ × ℝ → M` of the plane, `C¹` and `J₀`-holomorphic, with integrable area density, with a
limit `q` at infinity, and whose expression `y ↦ v(y⁻¹)` in the chart at infinity, filled with `q`
at `0`, is smooth and `J₀`-holomorphic near `0`. This file reads these data as a map of the
Riemann sphere: the map `V : OnePoint ℂ → M` equal to `v` on the plane, read in the real
coordinates `Complex.equivRealProdCLM`, and to `q` at `∞`, is smooth and pseudoholomorphic for the
complex structure of the Riemann sphere and `J₀`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint`). Both
properties are tested in the two charts of the Riemann sphere (`TauCeti.contMDiff_onePoint_iff`,
`TauCeti.isPseudoholomorphic_onePoint_iff`): on the plane, a `C¹` `J₀`-holomorphic map is smooth
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero`), and at `∞` the
level records what is needed. No removal of singularities is needed, so neither tameness nor
compactness of `M` is assumed.

When `ω` is closed and `M` is compact and Hausdorff, the energy `TauCeti.SmoothTwoForm.energy` of
`V`, and the symplectic area of its class `V_*[S²] ∈ π₂(M, q)`, are the area
`∫ ω(∂ₛv, ∂ₜv)` of `v` over the plane
(`TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint_energy_eq`),
by Tau Ceti's `TauCeti.SmoothTwoForm.energy_eq_sphereIntegral` and
`TauCeti.SmoothTwoForm.sphereIntegral_eq_integral_eval₂_of_forall_eq`.

Each level of a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) is such a level, by the
constructor `TauCeti.SmoothTwoForm.IsBubbleTree.intro`, so both statements apply to every level of
a tree; no statement about trees is needed.

The proof of the first statement follows the end of the proof of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_cocompact_and_contMDiff_onePoint`
(`TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere`), which builds the same sphere once the
singularity at infinity is removed, and the end of the proof of
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint`, for the
plane chart.

## Main results

* `TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint`: the map of
  a level, extended by its limit at infinity, is a smooth pseudoholomorphic sphere.
* `TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint_energy_eq`:
  for a closed `ω` on a compact manifold, its energy and the area of its class are the area of the
  map of the level over the plane.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.5 (removal of singularities), Section 2.2 (the energy of a pseudoholomorphic sphere)
  and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

/-- **The sphere of a level of a bubble tree.** Let `v` be the map of a level of a bubble tree,
with limit `q` at infinity, holomorphic for the frozen structure `J₀`. Then the map `V` of the
Riemann sphere `OnePoint ℂ` into `M` which is `v` on the plane, read in the real coordinates
`Complex.equivRealProdCLM`, and `q` at `∞`, is smooth and pseudoholomorphic for the complex
structure of the Riemann sphere and `J₀`. -/
theorem IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) :
    ∃ V : OnePoint ℂ → M, (∀ z : ℂ, V z = v (equivRealProdCLM z)) ∧ V ∞ = q ∧
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) V ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ V := by
  -- On the plane, the `C¹` `J₀`-holomorphic map `v` is smooth.
  have hvs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v := contMDiffOn_univ.1 <|
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero J₀ isOpen_univ
      h.contMDiff.contMDiffOn fun y _ ↦ h.isComplexLinearMap y
  set g : ℝ × ℝ → M := update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q
  set D : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹
  have h0D : equivRealProdCLM 0 ∈ D := by
    rw [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact mem_ball_self (by norm_num)
  have hgD := h.contMDiffOn_inv.contMDiffAt
    ((isOpen_ball.preimage equivRealProdCLM.symm.continuous).mem_nhds h0D)
  -- In the inverted chart of the Riemann sphere, the extension of `v` by `q` at `∞` is the filled
  -- map `g` read in complex coordinates.
  have hg : (fun x : OnePoint ℂ ↦ x.elim q fun z ↦ v (equivRealProdCLM z)) ∘ invChart.symm =
      g ∘ equivRealProdCLM := by
    funext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [comp_apply, invChart_symm_zero, elim_infty, map_zero, g, update_self]
    · have hz' : equivRealProdCLM z ≠ 0 := (map_ne_zero_iff _ equivRealProdCLM.injective).2 hz
      simp only [comp_apply, invChart_symm_of_ne_zero hz, elim_some, g, update_of_ne hz',
        Complex.realChart_apply, ContinuousLinearEquiv.symm_apply_apply]
  -- The filled map `g` is `J₀`-holomorphic at `0`.
  have hgh₀ : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.product ℝ) J₀ g
      (equivRealProdCLM 0) := by
    refine isPseudoholomorphicAt_iff_isComplexLinearMap.2
      ⟨_, (hgD.mdifferentiableAt (by simp)).hasMFDerivAt, ?_⟩
    rw [SmoothAlmostComplexStructure.product_almostComplexStructureAt, ← perturbedMFDeriv_zero]
    exact h.isComplexLinearMap_inv _ h0D
  -- On the plane, `v` is `J₀`-holomorphic.
  have hvh (y : ℝ × ℝ) : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.product ℝ) J₀ v y := by
    refine isPseudoholomorphicAt_iff_isComplexLinearMap.2
      ⟨_, ((hvs y).mdifferentiableAt (by simp)).hasMFDerivAt, ?_⟩
    rw [SmoothAlmostComplexStructure.product_almostComplexStructureAt, ← perturbedMFDeriv_zero]
    exact h.isComplexLinearMap y
  have hRs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) equivRealProdCLM :=
    equivRealProdCLM.contDiff.contMDiff
  have hRe := isPseudoholomorphic_iff.1 isPseudoholomorphic_equivRealProdCLM
  exact ⟨fun x ↦ x.elim q fun z ↦ v (equivRealProdCLM z), fun _ ↦ rfl, rfl,
    contMDiff_onePoint_iff.2 ⟨hvs.comp hRs, hg ▸ hgD.comp 0 (hRs 0)⟩,
    isPseudoholomorphic_onePoint_iff.2
      ⟨isPseudoholomorphic_iff.2 fun z ↦ (hvh _).comp (hRe z),
        hg ▸ hgh₀.comp (hRe 0)⟩⟩

attribute [local instance] Complex.finrank_real_complex_fact in
/-- **The energy of the sphere of a level of a bubble tree is the area of the level.** Let `ω` be
a closed two-form on a compact Hausdorff manifold `M`, and let `v` be the map of a level of a
bubble tree, with limit `q` at infinity, holomorphic for the frozen structure `J₀`. Then the map
`V` of the Riemann sphere which is `v` on the plane, read in the real coordinates
`Complex.equivRealProdCLM`, and `q` at `∞`, is smooth and pseudoholomorphic, and both its energy
and the integral of `ω` over its class `V_*[S²] ∈ π₂(M, q)` are the area `∫ ω(∂ₛv, ∂ₜv)` of `v`
over the plane. -/
theorem IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint_energy_eq [CompactSpace M]
    [T2Space M] (hω : ω.IsClosed) (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) :
    ∃ V : OnePoint ℂ → M, (∀ z : ℂ, V z = v (equivRealProdCLM z)) ∧ V ∞ = q ∧
      ∃ hV : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) V,
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ V ∧
      ω.energy J₀ (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
            (finCongr ((finrank_real_of_complex ℂ).symm.trans
              Complex.finrank_real_complex))) V =
        ∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y ∧
      sphereIntegral ω.val (V ∞) (HomotopyGroup.map ⟨V, hV.continuous⟩ rfl ⟦riemannSphereSquare⟧) =
        ∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y := by
  obtain ⟨V, hVv, hVq, hV, hVh⟩ := h.exists_contMDiff_isPseudoholomorphic_onePoint
  have harea : sphereIntegral ω.val (V ∞)
      (HomotopyGroup.map ⟨V, hV.continuous⟩ rfl ⟦riemannSphereSquare⟧) =
        ∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y := by
    simp only [floerEnergyDensity_zero]
    exact sphereIntegral_eq_integral_eval₂_of_forall_eq hω hV hVv
  exact ⟨V, hVv, hVq, hV, hVh, (energy_eq_sphereIntegral hω hV hVh).trans harea, harea⟩

end TauCeti.SmoothTwoForm

end
