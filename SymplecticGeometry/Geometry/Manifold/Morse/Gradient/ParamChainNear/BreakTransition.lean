/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Sections
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamCube
public import TauCeti.Geometry.Manifold.Flow.HittingTime
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelTransition

/-!
# The gluing through several boxes: the exit and entrance of the chart at an interior break

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of `f`, and let
`ht` be a tower of charts through `k + 1` boxes (`SymplecticGeometry.BoxChainData.IsGluingTower`)
with exit points `w`, transition times `T` and chart `P`. Between box `j` and box `j + 1`, `j < k`,
its step through box `j + 1` cuts the chains by an entrance slice, which is the zero level of a
section `hEnt = ℓ ∘ pr ∘ (D.B (j + 1)).readStable` through `φ (T (j + 1)) (w j)`; its pullback
`hEx = hEnt ∘ φ (T (j + 1))` is a section through `w j`
(`SymplecticGeometry.BoxChainData.IsGluingTower.exists_sections`). The theorem here takes these
section data as hypotheses, so that a caller who unpacks `exists_sections` once can use its
conclusions together with the other clauses for the same `ℓ`.

Every value of `P` on its cube follows the flow, so it enters box `j + 1` at the image under
`φ (T (j + 1))` of its exit point `p` from box `j` (`SymplecticGeometry.BoxChainData.FollowsFlow`),
and this entrance point lies in the slice. So `hEx p = 0 = hEx (w j)`, and for every time `t₁`
and `z = φ t₁ (w j)`, once `p` is close to `w j`, the transition `R` of `p` to the level
`{f = f z}` is a point of the orbit of `p` on that level from which the transitions to the two
sections give back `p` and the entrance point into box `j + 1`
(`SymplecticGeometry.eventually_flowTransition_neg_mgradient_level_of_apply_eq`). These
transitions are built from `f`, the metric, `w j`, `t₁` and the two sections only, so they do not
depend on the value of the chart.

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_flowTransition_level`: for `j < k` and
  the sections `hEnt` and `hEx` at the break between box `j` and box `j + 1`, for every `t₁`,
  near `w j`, the exit point from box `j` and the entrance point into box `j + 1` of every
  value of `P` on its cube are the transitions to `hEx` and to `hEnt` of a point of its orbit on
  the level through `φ t₁ (w j)`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3, §1
  (transversal sections and flow boxes).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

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

/-- **The exit and entrance of the chart at an interior break are transitions of a point on a
level.** Let `ht` be a chart of the induction through `k + 1` boxes
(`BoxChainData.IsGluingTower`) with exit points `w`, radii `r`, transition times `T` and chart
`P`, and `j < k`. Let `pr` map the stable factor of box `j + 1` to a finite-dimensional space,
`H` be a subspace there and `ℓ` a continuous linear form, as given by
`BoxChainData.IsGluingTower.exists_sections`, and `hEnt = ℓ ∘ pr ∘ (D.B (j + 1)).readStable`.
Assume that
* the slice `{y | pr ((D.B (j + 1)).readStable y) ∈ H}` is the zero level of `hEnt`, and
  `hEnt` vanishes at `φ (T (j + 1)) (w j)`, is `C¹` there, and its derivative along the orbit
  of that point is nonzero at time `0`;
* the entrance point into box `j + 1` of every value of `P` on its cube
  `paramCube (Icc 0 a) S (r k)` lies in the slice.

Then for every time `t₁` and `z = φ t₁ (w j)`, there is a neighbourhood `U` of `w j` such that
for every `q` in the cube whose exit point `p` from box `j` lies in `U`, the transition
`R = flowTransition (-∇f) f t₁ (w j) p` lies on the level `{f = f z}` and on the orbit of `p`,
the transition `flowTransition (-∇f) hEx (-t₁) z` to the exit hypersurface
`hEx = hEnt ∘ φ (T (j + 1))` carries `R` to `p`, and the transition
`flowTransition (-∇f) hEnt (T (j + 1) - t₁) z` to the entrance slice carries `R` to the
entrance point of `P q` into box `j + 1`. -/
theorem exists_flowTransition_level (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀)
    {j : ℕ} (hj : j < k) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {pr : (D.B (j + 1)).stable → W} {H : Submodule ℝ W} {ℓ : W →L[ℝ] ℝ}
    (hℓH : ∀ y, ℓ (pr ((D.B (j + 1)).readStable y)) = 0 ↔ pr ((D.B (j + 1)).readStable y) ∈ H)
    (hℓ0 : ℓ (pr ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) (w j)))) = 0)
    (hℓ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable y)))
      (negGradientFlow g hf (T (j + 1)) (w j)))
    (hv : deriv (fun s ↦ ℓ (pr ((D.B (j + 1)).readStable
      (negGradientFlow g hf s (negGradientFlow g hf (T (j + 1)) (w j)))))) 0 ≠ 0)
    (hPk : ∀ q ∈ paramCube (Icc 0 a) S (r k),
      pr ((D.B (j + 1)).readStable ((P q).2.2 ⟨j + 1, by omega⟩).1) ∈ H) (t₁ : ℝ) :
    ∃ U ∈ 𝓝 (w j),
      ∀ q ∈ paramCube (Icc 0 a) S (r k),
        ((P q).2.2 ⟨j, by omega⟩).2 ∈ U →
        letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        f (flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ (w j) ((P q).2.2 ⟨j, by omega⟩).2) =
            f (negGradientFlow g hf t₁ (w j)) ∧
          flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ (w j) ((P q).2.2 ⟨j, by omega⟩).2 ∈
            (negGradientFlow g hf).orbit ((P q).2.2 ⟨j, by omega⟩).2 ∧
          ((P q).2.2 ⟨j, by omega⟩).2 = flowTransition (-mgradient 𝓘(ℝ, E) f)
            (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable (negGradientFlow g hf (T (j + 1)) y))))
            (-t₁) (negGradientFlow g hf t₁ (w j))
            (flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ (w j) ((P q).2.2 ⟨j, by omega⟩).2) ∧
          ((P q).2.2 ⟨j + 1, by omega⟩).1 = flowTransition (-mgradient 𝓘(ℝ, E) f)
            (fun y ↦ ℓ (pr ((D.B (j + 1)).readStable y))) (T (j + 1) - t₁)
            (negGradientFlow g hf t₁ (w j))
            (flowTransition (-mgradient 𝓘(ℝ, E) f) f t₁ (w j) ((P q).2.2 ⟨j, by omega⟩).2) := by
  refine ⟨_, eventually_flowTransition_neg_mgradient_level_of_apply_eq g hf t₁ hℓ hv,
    fun q hq hU ↦ ?_⟩
  -- The entrance point into box `j + 1` of `P q` is the image of its exit point from box `j`.
  have hent : ((P q).2.2 ⟨j + 1, by omega⟩).1 =
      negGradientFlow g hf (T (j + 1)) ((P q).2.2 ⟨j, by omega⟩).2 :=
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.isGluingChart.isParamChart.mem_paramChains q hq)).entrance_succ ⟨j, hj⟩
  have hPq := hPk q hq
  rw [hent] at hPq ⊢
  exact hU (by rw [hℓ0]; exact (hℓH _).2 hPq)

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
