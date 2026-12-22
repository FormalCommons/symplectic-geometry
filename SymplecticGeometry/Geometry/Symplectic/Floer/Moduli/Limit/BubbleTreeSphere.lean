/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
import SymplecticGeometry.Geometry.Symplectic.Manifold.Energy.Sphere

/-!
# The levels of a bubble tree are pseudoholomorphic spheres

A level of Tau Ceti's bubble tree (`TauCeti.SmoothTwoForm.IsBubbleLevel`) records a map
`v : ℝ × ℝ → M` of the plane, `C¹` and `J₀`-holomorphic, with integrable area density, with a
limit `q` at infinity, and whose expression `y ↦ v(y⁻¹)` in the chart at infinity, filled with `q`
at `0`, is smooth and `J₀`-holomorphic near `0`. This file reads these data as a map of the
Riemann sphere: the map `V : OnePoint ℂ → M` equal to `v` on the plane, read in the real
coordinates `Complex.equivRealProdCLM`, and to `q` at `∞`, is smooth and pseudoholomorphic for the
complex structure of the Riemann sphere and `J₀`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint`). This is
`TauCeti.SmoothTwoForm.exists_contMDiff_isPseudoholomorphic_onePoint_of_contMDiffAt_inv`, whose
hypotheses are fields of the level. No removal of singularities is needed, so neither tameness nor
compactness of `M` is assumed.

The energy `TauCeti.SmoothTwoForm.energy` of `V` is the area `∫ ω(∂ₛv, ∂ₜv)` of `v` over the
plane, for every two-form `ω`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint_energy_eq`),
by `TauCeti.SmoothTwoForm.energy_eq_integral_eval₂_of_forall_eq`. When `ω` is closed and `M` is
compact and Hausdorff, the symplectic area of the class `V_*[S²] ∈ π₂(M, q)` is that area too
(`TauCeti.SmoothTwoForm.IsBubbleLevel.exists_isPseudoholomorphic_onePoint_sphereIntegral_eq`),
by Tau Ceti's `TauCeti.SmoothTwoForm.sphereIntegral_eq_integral_eval₂_of_forall_eq`.

Each level of a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) is such a level, by the
constructor `TauCeti.SmoothTwoForm.IsBubbleTree.intro`, so these statements apply to every level of
a tree; no statement about trees is needed.

## Main results

* `TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint`: the map of
  a level, extended by its limit at infinity, is a smooth pseudoholomorphic sphere.
* `TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint_infty_eq`:
  when a second level, with limit `q''` at infinity, is attached to a first at `z`, `v z = q''`,
  the sphere of the second takes at `∞` the value of the sphere of the first at `z`.
* `TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint_energy_eq`:
  its energy is the area of the map of the level over the plane.
* `TauCeti.SmoothTwoForm.IsBubbleLevel.exists_isPseudoholomorphic_onePoint_sphereIntegral_eq`:
  for a closed `ω` on a compact manifold, so is the area of its class.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.5 (removal of singularities), Section 2.2 (the energy of a pseudoholomorphic sphere)
  and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Metric OnePoint Set Topology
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
  have h0 : (0 : ℝ × ℝ) ∈ equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹ := by
    rw [mem_preimage, map_zero]
    exact mem_ball_self (by norm_num)
  exact exists_contMDiff_isPseudoholomorphic_onePoint_of_contMDiffAt_inv h.contMDiff
    h.isComplexLinearMap (h.contMDiffOn_inv.contMDiffAt
      ((isOpen_ball.preimage equivRealProdCLM.symm.continuous).mem_nhds h0))
    (h.isComplexLinearMap_inv 0 h0)

/-- **The spheres of two attached levels meet.** Let `v` be the map of a level of a bubble tree and
`v''` that of a second level, with limit `q''` at infinity, and let the second be attached to the
first at a point `z` of the plane, `v z = q''`, as the levels of
`TauCeti.SmoothTwoForm.IsAttachedBubbleTree` are. Then the spheres `V` and `V''` of the two levels,
as in `TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint`, satisfy
`V'' ∞ = V z`, `z` read in `ℂ` through `Complex.equivRealProdCLM`. -/
theorem IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint_infty_eq
    {Ks'' Kt'' : ℕ → ℝ × ℝ → M → ℝ} {J₀'' : SmoothAlmostComplexStructure I M}
    {u'' : ℕ → ℝ × ℝ → M} {σ s'' : ℕ → ℝ × ℝ} {κ ε'' : ℕ → ℝ} {z : ℝ × ℝ}
    {Z'' : Finset (ℝ × ℝ)} {v'' : ℝ × ℝ → M} {q'' : M} {m'' : ℝ × ℝ → ℝ} {a'' : ℝ}
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
    (h'' : IsBubbleLevel ω Ks'' Kt'' J₀'' e u'' σ κ z ε'' s'' Z'' v'' q'' m'' a'')
    (hz : v z = q'') :
    ∃ V V'' : OnePoint ℂ → M, (∀ w : ℂ, V w = v (equivRealProdCLM w)) ∧ V ∞ = q ∧
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) V ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ V ∧
      (∀ w : ℂ, V'' w = v'' (equivRealProdCLM w)) ∧ V'' ∞ = q'' ∧
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) V'' ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀''
        V'' ∧
      V'' ∞ = V (equivRealProdCLM.symm z : ℂ) := by
  obtain ⟨V, hVv, hVq, hV, hVh⟩ := h.exists_contMDiff_isPseudoholomorphic_onePoint
  obtain ⟨V'', hVv'', hVq'', hV'', hVh''⟩ := h''.exists_contMDiff_isPseudoholomorphic_onePoint
  refine ⟨V, V'', hVv, hVq, hV, hVh, hVv'', hVq'', hV'', hVh'', ?_⟩
  rw [hVq'', hVv, ContinuousLinearEquiv.apply_symm_apply, hz]

attribute [local instance] Complex.finrank_real_complex_fact in
/-- **The energy of the sphere of a level of a bubble tree is the area of the level.** Let `ω` be
a two-form on `M`, and let `v` be the map of a level of a bubble tree, with limit `q` at infinity,
holomorphic for the frozen structure `J₀`. Then the map `V` of the Riemann sphere which is `v` on
the plane, read in the real coordinates `Complex.equivRealProdCLM`, and `q` at `∞`, is smooth and
pseudoholomorphic, and its energy is the area `∫ ω(∂ₛv, ∂ₜv)` of `v` over the plane. -/
theorem IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint_energy_eq
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) :
    ∃ V : OnePoint ℂ → M, (∀ z : ℂ, V z = v (equivRealProdCLM z)) ∧ V ∞ = q ∧
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) V ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ V ∧
      ω.energy J₀ (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
            (finCongr ((finrank_real_of_complex ℂ).symm.trans
              Complex.finrank_real_complex))) V =
        ∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y := by
  obtain ⟨V, hVv, hVq, hV, hVh⟩ := h.exists_contMDiff_isPseudoholomorphic_onePoint
  refine ⟨V, hVv, hVq, hV, hVh, ?_⟩
  simp only [floerEnergyDensity_zero]
  exact energy_eq_integral_eval₂_of_forall_eq hV hVh hVv

attribute [local instance] Complex.finrank_real_complex_fact in
/-- **The class of the sphere of a level of a bubble tree has the area of the level.** Let `ω` be
a closed two-form on a compact Hausdorff manifold `M`, and let `v` be the map of a level of a
bubble tree, with limit `q` at infinity, holomorphic for the frozen structure `J₀`. Then the map
`V` of the Riemann sphere which is `v` on the plane, read in the real coordinates
`Complex.equivRealProdCLM`, and `q` at `∞`, is smooth and pseudoholomorphic, and both its energy
and the integral of `ω` over its class `V_*[S²] ∈ π₂(M, q)` are the area `∫ ω(∂ₛv, ∂ₜv)` of `v`
over the plane. -/
theorem IsBubbleLevel.exists_isPseudoholomorphic_onePoint_sphereIntegral_eq
    [CompactSpace M] [T2Space M] (hω : ω.IsClosed)
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) :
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
  obtain ⟨V, hVv, hVq, hV, hVh, hE⟩ := h.exists_contMDiff_isPseudoholomorphic_onePoint_energy_eq
  refine ⟨V, hVv, hVq, hV, hVh, hE, ?_⟩
  simp only [floerEnergyDensity_zero]
  exact sphereIntegral_eq_integral_eval₂_of_forall_eq hω hV hVv

end TauCeti.SmoothTwoForm

end
