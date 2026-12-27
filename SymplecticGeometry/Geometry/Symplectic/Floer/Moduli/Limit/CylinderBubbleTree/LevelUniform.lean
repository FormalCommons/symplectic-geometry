/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.NeckUniform
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeLevel.Uniform

/-!
# The readings at a level of a tree of shifted cylinders are close to its sphere

Let `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` be the shifted cylinder maps of a sequence of
Floer trajectories, with bubbling points `z ∈ Z` of masses `m z`, and let `T` be a balanced tree
of spheres of the rescalings `w ↦ u_{χ k}(0 + 1 • w)` at `z`, along a subsequence `χ`, whose
spheres are attached to each other, as
`exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap`
gives. For a level `i` of `T`, write `pₖ = T.s i k + T.ε i k • T.w i` for the point at which it
is found, at the scale `T.ε i k`, and `Aₖ = T.levelRescale i k` for its rescaling, whose inverse
is `T.levelCoord i k`. This file shows that, for a gap below the threshold of the neck bounds of
`NeckUniform.lean`, for every `ε > 0`, every small enough `ρ > 0`, every `ρ' > 0`, and all large
`k`, measured through `e`, the maps `u_{χ k}` composed with `Aₖ` are within `ε` of the sphere of
`i` on the disc of radius `T.ε i k * ρ` about `pₖ` off the discs of radius `ρ'` about the
children's points, and `u_{χ k}` and the sphere of `i` are within `ε` of its value at `∞` on and
outside the annulus `T.ε i k * ρ / 2 ≤ dist · pₖ ≤ T.ε i k * ρ`.

This is the counterpart for trajectory cylinders of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.LevelUniform`, which
does the same for the trees of the readings of a sphere component.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_eventually_forall_dist_lt_sphere_level_cylinderMap`: the three bounds at
  every level of a balanced, attached tree at a bubbling point of the shifted cylinders, for a gap
  below the threshold of the neck bounds `exists_pos_forall_eventually_forall_dist_lt_cylinderMap`.

## Proof

The proof adapts that of the library's
`SymplecticGeometry.Floer.Trajectory.exists_pos_forall_eventually_forall_dist_lt_sphere_level`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/SphereBubbleTree/LevelUniform.lean`).
The bounds hold for a level of any tree of spheres whose neck has a small image
(`TauCeti.SmoothTwoForm.BubbleTreeSpheres.eventually_forall_dist_lt_sphere_of_neck`, in
`BubbleTreeLevel/Uniform.lean`). The neck bounds of
`exists_pos_forall_eventually_forall_dist_lt_cylinderMap` give that hypothesis: the bound on the
neck above the root at the root, and the bound on the neck below the parent at any other level,
where the place of the level is the parent's image of `T.w i`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint

open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **The readings at a level of a tree of shifted cylinders are close to its sphere.** Under the
hypotheses of `exists_pos_forall_tendsto_sphere_root_cylinderMap`, write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` and
`K_k (s, t) = σ.flowLineHamiltonian ℓ_k (c_k + s, t)`. There is `η₁ > 0` with the following
property. Let `η < η₁`, let `χ` be a subsequence, `z ∈ Z`, and let `T` be a
`TauCeti.SmoothTwoForm.BubbleTreeSpheres` of the rescalings `w ↦ u_{χ k}(0 + 1 • w)`, for the
energies of the data `0`, `K_{χ k} dt` and the structure `σ.J (ℓ (z.1))`, with roots that are
`SymplecticGeometry.IsConvergentRoot` for `z`, the root of centres `0`, scales `1` and point `z`,
and the mass `m z`, balanced for `η`, whose spheres are attached to each other. For a level `j`
of `T`, write `pₖ = T.s j k + T.ε j k • T.w j` for the point at which it is found (`z` at the
root), and `Aₖ = T.levelRescale j k` for its rescaling, whose inverse is `T.levelCoord j k`. Then,
for every `ε > 0`, every small enough `ρ > 0`, every `ρ' > 0` and all large `k`, measured through
`e`:

* `u_{χ k} (Aₖ y)` is within `ε` of the sphere of `j` at `y`, for every `y` with
  `dist (Aₖ y) pₖ ≤ T.ε j k * ρ` and `ρ' ≤ dist y (T.w j')` for every child `j'` of `j`;
* `u_{χ k}` is within `ε` of the sphere of `j` at `∞` on the annulus
  `T.ε j k * ρ / 2 ≤ dist · pₖ ≤ T.ε j k * ρ`;
* the sphere of `j` at `y` is within `ε` of its value at `∞`, for every `y` with
  `T.ε j k * ρ / 2 ≤ dist (Aₖ y) pₖ`. -/
theorem exists_pos_forall_eventually_forall_dist_lt_sphere_level_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)}
    {x : (k : ℕ) → Trajectory σ γx (γy k) (β k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y))) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
      T.IsBalanced η → T.IsAttached T.sphere → ∀ j : T.ι,
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ ρ in 𝓝[>] 0, ∀ ρ' > 0, ∀ᶠ k in atTop,
        (∀ y, dist (T.levelRescale j k y) (T.s j k + T.ε j k • T.w j) ≤ T.ε j k * ρ →
          (∀ j', T.parent j' = Option.some j → ρ' ≤ dist y (T.w j')) →
          dist (e ((x (χ k)).cylinderMap (i (χ k))
              (c (χ k) + (T.levelRescale j k y).1, (T.levelRescale j k y).2)))
            (e (T.sphere j (equivRealProdCLM.symm y))) < ε) ∧
        (∀ y, T.ε j k * ρ / 2 ≤ dist y (T.s j k + T.ε j k • T.w j) →
          dist y (T.s j k + T.ε j k • T.w j) ≤ T.ε j k * ρ →
          dist (e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + y.1, y.2)))
            (e (T.sphere j ∞)) < ε) ∧
        ∀ y, T.ε j k * ρ / 2 ≤ dist (T.levelRescale j k y) (T.s j k + T.ε j k • T.w j) →
          dist (e (T.sphere j (equivRealProdCLM.symm y))) (e (T.sphere j ∞)) < ε := by
  obtain ⟨δ₀, hδ₀, h⟩ :=
    exists_pos_forall_eventually_forall_dist_lt_cylinderMap he he_inj hZ hvper hvint hm
  refine ⟨δ₀, hδ₀, fun η hη χ hχ z hz T hT hTa j ε hε ↦ ?_⟩
  refine T.eventually_forall_dist_lt_sphere_of_neck he.continuous j (T.prop j).eventually_pos
    (fun ε hε ↦ ?_) hε
  -- The neck of `j` is the root neck, or the neck below `j` in its parent.
  refine (h hη hχ hz T hT hTa hε).mono fun ρ hρ ↦ hρ.mono fun C hC ↦
    hC.mono fun k hk y hy hyC ↦ ?_
  rcases hpar : T.parent j with _ | j'
  · obtain rfl := (T.parent_eq_none_iff j).1 hpar
    exact hk.1 y (by simpa using hy) hyC
  · refine hk.2 hpar y ?_ hyC
    rwa [T.ε_eq_of_parent_eq_some hpar, T.s_eq_of_parent_eq_some hpar,
      ← SmoothTwoForm.BubbleTreeLevels.levelCoord_def] at hy

end SymplecticGeometry.Floer.Trajectory

end
