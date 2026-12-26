/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainInduction
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field

/-!
# The gluing through several boxes: the entrance slices and exit hypersurfaces as sections

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`. The step
of a tower of charts (`SymplecticGeometry.BoxChainData.IsGluingTower`) through box `j + 1` cuts
the chains by the entrance slice `{y | pr ((D.B (j + 1)).readStable y) ∈ H}`, for a map `pr` into
a finite-dimensional space `W` and a subspace `H` of `W`. At the entrance point
`x₁ = φ (T (j + 1)) (w j)` of the broken orbit into box `j + 1`, the slice coordinate
`ψ = pr ∘ (D.B (j + 1)).readStable` is `C¹`, vanishes, and its derivative `v` along `-∇f` is
nonzero and spans a complement of `H`.

So `H` is a hyperplane, the kernel of a continuous linear form `ℓ` with `ℓ v = 1`
(`Submodule.exists_continuousLinearMap_apply_eq_zero_iff_of_isCompl_span_singleton`), and the
slice is the zero level of the real function `ℓ ∘ ψ`, which is `C¹` at `x₁` with derivative `1`
along the orbit of `x₁` (`SymplecticGeometry.exists_apply_eq_zero_iff_and_deriv_eq_one`). Since
`ℓ ∘ ψ` has a nonzero derivative at `x₁`, its zero level is a hypersurface near `x₁`, which the
slice coordinate `ψ` alone, valued in `W`, does not show. Its pullback `ℓ ∘ ψ ∘ φ (T (j + 1))`
is then a section at the exit point `w j` of the broken orbit from box `j`, since the time map
is `C¹` (`SymplecticGeometry.contMDiff_negGradientFlow_apply`) and commutes with the flow
(`Flow.apply_comm`). These are the hypotheses on the sections
of `SymplecticGeometry.eventually_flowTransition_neg_mgradient` and
`SymplecticGeometry.eventually_flowTransition_neg_mgradient_level`.

The hypotheses of the step through box `j + 1` are fields of `IsGluingTower.succ`, and a proof of
a tower through `k + 1` boxes holds those of every earlier step inside it; they are recovered by
induction on the tower (`SymplecticGeometry.BoxChainData.IsGluingTower.exists_slice`), since a
later step changes the transition time only at its own box and the exit point only at the box
before it.

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_slice`: for every box `j + 1 ≤ k` of a
  tower through `k + 1` boxes, the slice data `pr`, `H` of the step through box `j + 1`, with the
  hypotheses on them at the entrance point `φ (T (j + 1)) (w j)`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_sections`: for every such box, a linear
  form `ℓ` such that the entrance slice of box `j + 1` is the zero level of
  `ℓ ∘ pr ∘ (D.B (j + 1)).readStable`, which is a section at the entrance point, and its pullback
  by `φ (T (j + 1))` is a section at the exit point `w j` of box `j`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3, §1
  (transversal sections and flow boxes).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace Submodule

/-- **A complement of a line is the kernel of a linear form.** If a subspace `K` of a
finite-dimensional space `W` is a complement of the line spanned by a vector `v ≠ 0`, there is a
continuous linear form `ℓ` on `W` whose zeros are the points of `K`, with `ℓ v = 1`. -/
theorem exists_continuousLinearMap_apply_eq_zero_iff_of_isCompl_span_singleton
    {𝕜 W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W] {v : W} {K : Submodule 𝕜 W} (hv : v ≠ 0)
    (hK : IsCompl (𝕜 ∙ v) K) :
    ∃ ℓ : W →L[𝕜] 𝕜, (∀ y, ℓ y = 0 ↔ y ∈ K) ∧ ℓ v = 1 := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton 𝕜 W v) := smul_left_injective 𝕜 hv
  have hK' : IsCompl (LinearMap.range (LinearMap.toSpanSingleton 𝕜 W v)) K := by
    rwa [LinearMap.range_toSpanSingleton]
  refine ⟨LinearMap.toContinuousLinearMap
    (LinearMap.linearProjOfIsCompl K (LinearMap.toSpanSingleton 𝕜 W v) hinj hK'),
    fun y ↦ ?_, ?_⟩
  · rw [LinearMap.coe_toContinuousLinearMap', ← LinearMap.mem_ker,
      LinearMap.ker_linearProjOfIsCompl]
  · simpa [LinearMap.coe_toContinuousLinearMap'] using
      LinearMap.linearProjOfIsCompl_apply_left K _ hinj hK' 1

end Submodule

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **A transverse slice is the zero level of a section.** Let `ψ : M → W`, into a
finite-dimensional space, be `C¹` at `x₁`, with nonzero derivative `v` along `-∇f` at `x₁`, and
let `H` be a complement of the line spanned by `v`. Then there is a continuous linear form `ℓ` on
`W` such that the slice `ψ ⁻¹' H` is the zero level of `ℓ ∘ ψ`, the function `ℓ ∘ ψ` is `C¹` at
`x₁`, and its derivative along the orbit of `x₁` under the negative gradient flow is `1` at time
`0`. -/
theorem exists_apply_eq_zero_iff_and_deriv_eq_one (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {ψ : M → W}
    {x₁ : M} {H : Submodule ℝ W} (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W) 1 ψ x₁)
    (hw : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      mvfderiv 𝓘(ℝ, E) ψ x₁ (-mgradient 𝓘(ℝ, E) f x₁) ≠ 0)
    (hK : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      IsCompl (ℝ ∙ mvfderiv 𝓘(ℝ, E) ψ x₁ (-mgradient 𝓘(ℝ, E) f x₁)) H) :
    ∃ ℓ : W →L[ℝ] ℝ, (∀ y, ℓ (ψ y) = 0 ↔ ψ y ∈ H) ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ (ψ y)) x₁ ∧
      deriv (fun s ↦ ℓ (ψ (negGradientFlow g hf s x₁))) 0 = 1 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨ℓ, hℓH, hℓv⟩ :=
    Submodule.exists_continuousLinearMap_apply_eq_zero_iff_of_isCompl_span_singleton hw hK
  have hℓψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ (ψ y)) x₁ :=
    ℓ.contMDiff.contMDiffAt.comp x₁ hψ
  refine ⟨ℓ, fun y ↦ hℓH (ψ y), hℓψ, ?_⟩
  rw [← mvfderiv_neg_mgradient_eq_deriv_comp_negGradientFlow g hf
    (hℓψ.mdifferentiableAt one_ne_zero)]
  rwa [← Function.comp_def, ℓ.mvfderiv_comp_apply (hψ.mdifferentiableAt one_ne_zero)]

variable {g}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {k : ℕ} {a : ℝ}
  {Y : Type u} [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (k + 1))}
  {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {X : Type u}
  [TopologicalSpace X] {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
  {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
  {T₀ : ℝ}

namespace IsGluingTower

/-- **The slice data of every step of a tower.** Let `ht` be a chart of the induction through
`k + 1` boxes (`BoxChainData.IsGluingTower`) with exit points `w` and transition times `T`. For
every box `j + 1 ≤ k` there are a finite-dimensional space `W`, a map `pr` from the stable factor
of box `j + 1` to `W` and a subspace `H` of `W` such that, at the entrance point
`x₁ = φ (T (j + 1)) (w j)` of box `j + 1`, the slice coordinate `pr ∘ (D.B (j + 1)).readStable`
is `C¹`, vanishes, and has a nonzero derivative along `-∇f` spanning a complement of `H`: the
hypotheses `hπ`, `hπ0`, `hK`, `hw` of the step through box `j + 1`. -/
theorem exists_slice (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) {j : ℕ}
    (hj : j < k) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
      (pr : (D.B (j + 1)).stable → W) (H : Submodule ℝ W),
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W) 1 (fun y ↦ pr ((D.B (j + 1)).readStable y))
        (negGradientFlow g hf (T (j + 1)) (w j)) ∧
      pr ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) (w j))) = 0 ∧
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩;
        IsCompl (ℝ ∙ mvfderiv 𝓘(ℝ, E) (fun y ↦ pr ((D.B (j + 1)).readStable y))
          (negGradientFlow g hf (T (j + 1)) (w j))
          (-mgradient 𝓘(ℝ, E) f (negGradientFlow g hf (T (j + 1)) (w j)))) H) ∧
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩;
        mvfderiv 𝓘(ℝ, E) (fun y ↦ pr ((D.B (j + 1)).readStable y))
          (negGradientFlow g hf (T (j + 1)) (w j))
          (-mgradient 𝓘(ℝ, E) f (negGradientFlow g hf (T (j + 1)) (w j))) ≠ 0) := by
  induction ht with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ _ _ _ _ _ _ _ _ _ _ _ hπ hπ0 hK hw _ _ _ _ ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hj.ne]
      exact ih hj
    · rw [Function.update_self, Function.update_self]
      exact ⟨_, _, _, inferInstance, _, _, hπ, hπ0, hK, hw⟩

/-- **The entrance slice and the exit hypersurface of every box of a tower are sections.** Let
`ht` be a chart of the induction through `k + 1` boxes (`BoxChainData.IsGluingTower`) with exit
points `w` and transition times `T`, and `j + 1 ≤ k`. With the slice data `pr`, `H` of the step
through box `j + 1` (`BoxChainData.IsGluingTower.exists_slice`), there is a continuous linear
form `ℓ` on the slice space such that, for `h = ℓ ∘ pr ∘ (D.B (j + 1)).readStable` and the
entrance point `x₁ = φ (T (j + 1)) (w j)` of box `j + 1`:
* the entrance slice `{y | pr ((D.B (j + 1)).readStable y) ∈ H}` is the zero level of `h`, and
  `h x₁ = 0`;
* `h` is `C¹` at `x₁`, and its derivative along the orbit of `x₁` is nonzero at time `0`;
* the pullback `h ∘ φ (T (j + 1))`, whose zero level is the exit hypersurface of box `j`, is
  `C¹` at the exit point `w j` of box `j`, and its derivative along the orbit of `w j` is nonzero
  at time `0`.

So `h` and its pullback are sections through `x₁` and `w j` in the sense of
`SymplecticGeometry.eventually_flowTransition_neg_mgradient`. -/
theorem exists_sections (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀) {j : ℕ}
    (hj : j < k) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
      (pr : (D.B (j + 1)).stable → W) (H : Submodule ℝ W) (ℓ : W →L[ℝ] ℝ),
      (∀ y, ℓ (pr ((D.B (j + 1)).readStable y)) = 0 ↔ pr ((D.B (j + 1)).readStable y) ∈ H) ∧
      ℓ (pr ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) (w j)))) = 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable y)))
        (negGradientFlow g hf (T (j + 1)) (w j)) ∧
      deriv (fun s ↦ ℓ (pr ((D.B (j + 1)).readStable
        (negGradientFlow g hf s (negGradientFlow g hf (T (j + 1)) (w j)))))) 0 ≠ 0 ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1
        (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y)))) (w j) ∧
      deriv (fun s ↦ ℓ (pr ((D.B (j + 1)).readStable
        (negGradientFlow g hf (T (j + 1)) (negGradientFlow g hf s (w j)))))) 0 ≠ 0 := by
  obtain ⟨W, _, _, _, pr, H, hπ, hπ0, hK, hw⟩ := ht.exists_slice hj
  obtain ⟨ℓ, hℓH, hℓ, hℓv⟩ := exists_apply_eq_zero_iff_and_deriv_eq_one g hf hπ hw hK
  have hv : deriv (fun s ↦ ℓ (pr ((D.B (j + 1)).readStable
      (negGradientFlow g hf s (negGradientFlow g hf (T (j + 1)) (w j)))))) 0 ≠ 0 := by
    rw [hℓv]
    exact one_ne_zero
  refine ⟨W, _, _, inferInstance, pr, H, ℓ, hℓH, by rw [hπ0, map_zero], hℓ, hv,
    hℓ.comp (w j) (contMDiff_negGradientFlow_apply g hf le_rfl hf _).contMDiffAt, ?_⟩
  simpa only [(negGradientFlow g hf).apply_comm (T (j + 1))] using hv

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
