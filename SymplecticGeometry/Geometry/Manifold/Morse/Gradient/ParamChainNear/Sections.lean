/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainStages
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
along the orbit of `x₁`
(`SymplecticGeometry.exists_continuousLinearMap_contMDiffAt_deriv_comp_negGradientFlow_eq_one`).
Since `ℓ ∘ ψ` has a nonzero derivative at `x₁`, its zero level is a hypersurface near `x₁`, which
the slice coordinate `ψ` alone, valued in `W`, does not show. Its pullback
`ℓ ∘ ψ ∘ φ (T (j + 1))` is then a section at the exit point `w j` of the broken orbit from box `j`,
since the time map is `C¹` (`SymplecticGeometry.contMDiff_negGradientFlow_apply`) and commutes
with the flow (`Flow.apply_comm`). These are the hypotheses on the sections
of `SymplecticGeometry.eventually_flowTransition_neg_mgradient` and
`SymplecticGeometry.eventually_flowTransition_neg_mgradient_level`.

The hypotheses of the step through box `j + 1` are fields of `IsGluingTower.succ`. For the last
step of a tower they are read off by cases on its proof
(`SymplecticGeometry.BoxChainData.IsGluingTower.exists_slice_last`), together with the identity
of the disc `Γ (j + 1)` with `BoxChainData.succDisc μ' Γ' pr`, which ties `pr` to the chains of
the tower, and the set `N` of the step, on which the slice is crossed only once. An earlier step
is the last step of a stage of the tower
(`SymplecticGeometry.BoxChainData.IsGluingTower.exists_stage`), and the stage has the transition
time, the exit point and the disc of the tower at that box
(`SymplecticGeometry.BoxChainData.IsGluingTower.exists_slice`).

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_slice_last`: for a tower through `k + 2`
  boxes, the slice data `pr`, `H` of its last step, with the hypotheses on them at the entrance
  point `φ (T (k + 1)) (w k)`, the disc `Γ (k + 1)` as `BoxChainData.succDisc` of `pr`, and the
  set `N` of that step, in terms of the tower's chart.
* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_slice`: for every box `j + 1 ≤ k` of a
  tower through `k + 1` boxes, the slice data `pr`, `H` of the step through box `j + 1`, with the
  hypotheses on them at the entrance point `φ (T (j + 1)) (w j)` and the disc `Γ (j + 1)` as
  `BoxChainData.succDisc` of `pr`.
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

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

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

/-- **The slice data of the last step of a tower.** Let `ht` be a chart of the induction through
`k + 2` boxes (`BoxChainData.IsGluingTower`) with exit points `w`, radii `r`, transition times `T`
and discs `Γ`; it is the step through box `k + 1` from a chart through `k + 1` boxes. That step
has a finite-dimensional space `W`, a map `pr` from the stable factor of box `k + 1` to `W` and a
subspace `H` of `W` such that:
* at the entrance point `x₁ = φ (T (k + 1)) (w k)` of box `k + 1`, the slice coordinate
  `pr ∘ (D.B (k + 1)).readStable` is `C¹`, vanishes, and has a nonzero derivative along `-∇f`
  spanning a complement of `H` (the hypotheses `hπ`, `hπ0`, `hK`, `hw` of the step);
* the disc `Γ (k + 1)` of box `k + 1` is `BoxChainData.succDisc μ' Γ' pr` for this `pr`, for the
  data of `ht`, some member map `μ'` on the chains through `k + 1` boxes and some discs `Γ'`;
* some set `N` contains the entrance point into box `k + 1` of every value of the chart `P` on its
  cube, and two points of `N` on one orbit, both with slice coordinate in `H`, are joined only by
  the time `0` (the hypotheses `hNP'` and `hN` of the step). -/
theorem exists_slice_last {G₁ : Set (Chains M (k + 2))}
    {P₁ : (Fin (k + 2) → ℝ) × Y × (D.B (k + 1)).unstable → Chains M (k + 2)}
    {m₁ : (Fin (k + 2) → ℝ) × Y → X} {μ₁ : Chains M (k + 2) → X}
    {γ₁ : X → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    {h₁ : X → ℝ → (D.B (k + 1)).unstable → (D.B (k + 1)).stable}
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ (k + 1) a S G₁ P₁ A m₁ μ₁ γ₁ h₁ T₀) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
      (pr : (D.B (k + 1)).stable → W) (H : Submodule ℝ W),
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W) 1 (fun y ↦ pr ((D.B (k + 1)).readStable y))
        (negGradientFlow g hf (T (k + 1)) (w k)) ∧
      pr ((D.B (k + 1)).readStable (negGradientFlow g hf (T (k + 1)) (w k))) = 0 ∧
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩;
        IsCompl (ℝ ∙ mvfderiv 𝓘(ℝ, E) (fun y ↦ pr ((D.B (k + 1)).readStable y))
          (negGradientFlow g hf (T (k + 1)) (w k))
          (-mgradient 𝓘(ℝ, E) f (negGradientFlow g hf (T (k + 1)) (w k)))) H) ∧
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩;
        mvfderiv 𝓘(ℝ, E) (fun y ↦ pr ((D.B (k + 1)).readStable y))
          (negGradientFlow g hf (T (k + 1)) (w k))
          (-mgradient 𝓘(ℝ, E) f (negGradientFlow g hf (T (k + 1)) (w k))) ≠ 0) ∧
      (∃ (X' : Type u) (μ' : Chains M (k + 1) → X')
        (Γ' : ℝ → X' → W → (D.B (k + 1)).unstable → (D.B (k + 1)).stable),
        Γ (k + 1) =
          ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).succDisc μ' Γ' pr) ∧
      ∃ N : Set M,
        (∀ q ∈ (univ.pi fun _ ↦ Icc 0 a) ×ˢ (S ×ˢ closedBall 0 (r (k + 1))),
          ((P₁ q).2.2 (Fin.last (k + 1))).1 ∈ N) ∧
        ∀ y ∈ N, ∀ s, negGradientFlow g hf s y ∈ N → pr ((D.B (k + 1)).readStable y) ∈ H →
          pr ((D.B (k + 1)).readStable (negGradientFlow g hf s y)) ∈ H → s = 0 := by
  cases ht with
  | @succ w ρ₀ r T Γ _ _ _ _ _ _ _ X' _ _ _ μ' _ _ _ W _ _ _ z pr H ρ₂ r' T' _ _ _ _ _ _ Γ' _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ hπ hπ0 hK hw _ _ hNP' hN =>
    refine ⟨W, _, _, inferInstance, pr, H, ?_, ?_, ?_, ?_, ⟨X', μ', Γ', ?_⟩, _, ?_, hN⟩
    · simpa only [Function.update_self] using hπ
    · simpa only [Function.update_self] using hπ0
    · rw [Function.update_self, Function.update_self]
      exact hK
    · rw [Function.update_self, Function.update_self]
      exact hw
    · -- `updateBox` is the structure update of the three fields at box `k + 1`, so after the
      -- update both sides are the same data, and `rw` closes the goal by `rfl`.
      rw [Function.update_self]
    · simpa only [Function.update_self] using hNP'

/-- **The slice data of every step of a tower.** Let `ht` be a chart of the induction through
`k + 1` boxes (`BoxChainData.IsGluingTower`) with exit points `w`, transition times `T` and discs
`Γ`. For every box `j + 1 ≤ k` there are a finite-dimensional space `W`, a map `pr` from the stable
factor of box `j + 1` to `W` and a subspace `H` of `W`, those of the step through box `j + 1`,
such that
* at the entrance point `x₁ = φ (T (j + 1)) (w j)` of box `j + 1`, the slice coordinate
  `pr ∘ (D.B (j + 1)).readStable` is `C¹`, vanishes, and has a nonzero derivative along `-∇f`
  spanning a complement of `H`: the hypotheses `hπ`, `hπ0`, `hK`, `hw` of that step;
* the disc `Γ (j + 1)` of box `j + 1` is `BoxChainData.succDisc μ' Γ' pr` for this `pr`, for the
  data of `ht`, some member map `μ'` and some discs `Γ'`.

The proof takes the stage of `ht` through `j + 2` boxes
(`BoxChainData.IsGluingTower.exists_stage`) and its last step
(`BoxChainData.IsGluingTower.exists_slice_last`), which also gives that step's set `N`, in terms
of the stage's chart. -/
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
          (-mgradient 𝓘(ℝ, E) f (negGradientFlow g hf (T (j + 1)) (w j))) ≠ 0) ∧
      ∃ (X' : Type u) (μ' : Chains M (j + 1) → X')
        (Γ' : ℝ → X' → W → (D.B (j + 1)).unstable → (D.B (j + 1)).stable),
        Γ (j + 1) =
          ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).succDisc μ' Γ' pr := by
  obtain ⟨w', ρ₀', r', T', Γ'', _, _, _, _, _, _, _, _, _, _, _, _, _, _, ht', hfield, hw', -,
    -⟩ := ht.exists_stage (l := j + 1) hj
  obtain ⟨-, -, hT, hΓ⟩ := hfield (j + 1) le_rfl
  obtain ⟨W, _, _, _, pr, H, hπ, hπ0, hK, hw, ⟨X', μ', Γ', hΓ'⟩, -⟩ := ht'.exists_slice_last
  rw [hT, hw' j j.lt_succ_self] at hπ hπ0 hK hw
  refine ⟨W, _, _, inferInstance, pr, H, hπ, hπ0, hK, hw, X', μ', Γ', ?_⟩
  rw [← hΓ, hΓ', succDisc_with_eq μ' Γ' pr hT]

/-- **The entrance slice and the exit hypersurface of every box of a tower are sections.** Let
`ht` be a chart of the induction through `k + 1` boxes (`BoxChainData.IsGluingTower`) with exit
points `w`, transition times `T` and discs `Γ`, and `j + 1 ≤ k`. With the slice data `pr`, `H` of
the step through box `j + 1` (`BoxChainData.IsGluingTower.exists_slice`), so that the disc
`Γ (j + 1)` is `BoxChainData.succDisc μ' Γ' pr` for some `μ'` and `Γ'`, there is a continuous
linear form `ℓ` on the slice space such that, for `h = ℓ ∘ pr ∘ (D.B (j + 1)).readStable` and the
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
      (∃ (X' : Type u) (μ' : Chains M (j + 1) → X')
        (Γ' : ℝ → X' → W → (D.B (j + 1)).unstable → (D.B (j + 1)).stable),
        Γ (j + 1) =
          ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).succDisc μ' Γ' pr) ∧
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
  obtain ⟨W, _, _, _, pr, H, hπ, hπ0, hK, hw, hΓ⟩ := ht.exists_slice hj
  obtain ⟨ℓ, hℓH, hℓ, hℓv⟩ :=
    exists_continuousLinearMap_contMDiffAt_deriv_comp_negGradientFlow_eq_one g hf hπ hw hK
  have hv : deriv (fun s ↦ ℓ (pr ((D.B (j + 1)).readStable
      (negGradientFlow g hf s (negGradientFlow g hf (T (j + 1)) (w j)))))) 0 ≠ 0 := by
    rw [hℓv]
    exact one_ne_zero
  refine ⟨W, _, _, inferInstance, pr, H, ℓ, hΓ, hℓH, by rw [hπ0, map_zero], hℓ, hv,
    hℓ.comp (w j) (contMDiff_negGradientFlow_apply g hf le_rfl hf _).contMDiffAt, ?_⟩
  simpa only [(negGradientFlow g hf).apply_comm (T (j + 1))] using hv

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
