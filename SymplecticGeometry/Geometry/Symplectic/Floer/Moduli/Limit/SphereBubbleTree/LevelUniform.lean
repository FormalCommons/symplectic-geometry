/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.NeckUniform
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeLevel.Uniform

/-!
# The readings at a level of a tree of a sphere component's limit are close to its sphere

Let `L` be a `SymplecticGeometry.Floer.ChartBubbleTreeLimit` of the readings of sphere components
of Floer trajectories in one chart, `z` a bubbling point of `L`, and `T` a balanced tree of
spheres of the readings at `z` whose spheres are attached to each other. For a level `i` of `T`,
write `pₖ = T.s i k + T.ε i k • T.w i` for the point at which it is found, at the scale
`T.ε i k`, and `Aₖ` for its rescaling, whose inverse is `T.levelCoord i k`. This file shows that,
for a gap below the threshold of the neck bounds of `NeckUniform.lean`, for every `ε > 0`, every
small enough `ρ > 0`, every `ρ' > 0`, and all large `k`, measured through `e`, the readings
composed with `Aₖ` are within `ε` of the sphere of `i` on the disc of radius `T.ε i k * ρ` about
`pₖ` off the discs of radius `ρ'` about the children's points, and the readings and the sphere
of `i` are within `ε` of its value at `∞` on and outside the annulus
`T.ε i k * ρ / 2 ≤ dist · pₖ ≤ T.ε i k * ρ`.

These are the closeness hypotheses under which a disc piece of a sphere component about `pₖ`
carries the class of the sphere of `i` and of the disc pieces about its children.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_eventually_forall_dist_lt_sphere_level`:
  the three bounds at every level of a balanced, attached tree at a bubbling point of a
  `SymplecticGeometry.Floer.ChartBubbleTreeLimit` of the readings of sphere components, for a gap
  below the threshold of the neck bounds
  `exists_pos_forall_eventually_forall_dist_lt_of_chartBubbleTreeLimit`, in the same namespace.
  It is stated for one chart, so that it applies to both charts of a `SphereBubbleTreeLimit`.

## Proof

The bounds hold for a level of any tree of spheres whose neck has a small image
(`TauCeti.SmoothTwoForm.BubbleTreeSpheres.eventually_forall_dist_lt_sphere_of_neck`, in
`BubbleTreeLevel/Uniform.lean`). The neck bounds of
`exists_pos_forall_eventually_forall_dist_lt_of_chartBubbleTreeLimit` give that hypothesis: the
bound on the neck above the root at the root, and the bound on the neck below the parent at any
other level, where the place of the level is the parent's image of `T.w i`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function OnePoint Metric Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold
open SymplecticGeometry (IsConvergentRoot)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The readings at a level of a tree of a limit in one chart are close to its sphere.** Let
`σ` be a family of Floer data over the simplex, `e : M → F` an injective `C¹` map and `J₀` a
structure on `M`. There is `δ₀ > 0` with the following property. Let `x k` be trajectories and
`a k` a sphere component of each, read through smooth diffeomorphisms `g k` of the Riemann sphere,
pseudoholomorphic for its complex structure, and the restriction `c` to `ℂ` of a Möbius
transformation. Let `L` be a `ChartBubbleTreeLimit` of these readings `u k`, for `J₀` and a gap
`η < δ₀`, `z` a bubbling point of `L` in its disc, and `T` a balanced tree of spheres of the
readings at `z`, with centres `0`, scales `1` and the mass of `z`, whose spheres are attached to
each other. For a level `i` of `T`, write `pₖ = T.s i k + T.ε i k • T.w i` for the point at which
it is found (`z` at the root), and
`Aₖ y = T.s i k + T.ε i k • T.s' i k + (T.ε i k * T.ε' i k) • y` for its rescaling, whose inverse
is `T.levelCoord i k`. Then, for every `ε > 0`, every small enough `ρ > 0`, every `ρ' > 0` and all
large `k`, measured through `e`:

* `u k (Aₖ y)` is within `ε` of the sphere of `i` at `y`, for every `y` with
  `dist (Aₖ y) pₖ ≤ T.ε i k * ρ` and `ρ' ≤ dist y (T.w j)` for every child `j` of `i`;
* `u k` is within `ε` of the sphere of `i` at `∞` on the annulus
  `T.ε i k * ρ / 2 ≤ dist · pₖ ≤ T.ε i k * ρ`;
* the sphere of `i` at `y` is within `ε` of its value at `∞`, for every `y` with
  `T.ε i k * ρ / 2 ≤ dist (Aₖ y) pₖ`. -/
theorem exists_pos_forall_eventually_forall_dist_lt_sphere_level
    (σ : JHSimplex ω n) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (J₀ : SmoothAlmostComplexStructure I M) :
    ∃ δ₀ > 0, ∀ ⦃γx : ℕ → periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
      ⦃γy : ℕ → periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))⦄
      ⦃x : ∀ k, Trajectory σ (γx k) (γy k) (β k)⦄
      ⦃a : ∀ k, {v // v ∉ range (x k).domain.cylinders}⦄
      ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ k, IsPseudoholomorphic OnePoint.almostComplexStructure
        OnePoint.almostComplexStructure (g k)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ A : GL (Fin 2) ℂ, ∀ z, c z = A • (z : OnePoint ℂ)) →
      ∀ ⦃δ η : ℝ⦄ ⦃v₀ : ℂ → M⦄ ⦃ρ₀ : ℝ⦄
        (L : ChartBubbleTreeLimit ω J₀ e δ η
          (fun k y ↦ (x k).sphereMap (a k).property (g k (c (equivRealProdCLM.symm y)))) v₀ ρ₀),
      η < δ₀ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.bubblingZ →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun k y ↦ (x k).sphereMap (a k).property (g k (c (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.m z),
      T.IsBalanced η → T.IsAttached T.sphere → ∀ i : T.ι,
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ ρ in 𝓝[>] 0, ∀ ρ' > 0, ∀ᶠ k in atTop,
        (∀ y, dist (T.s i k + T.ε i k • T.s' i k + (T.ε i k * T.ε' i k) • y)
            (T.s i k + T.ε i k • T.w i) ≤ T.ε i k * ρ →
          (∀ j, T.parent j = Option.some i → ρ' ≤ dist y (T.w j)) →
          dist (e ((x k).sphereMap (a k).property (g k (c (equivRealProdCLM.symm
              (T.s i k + T.ε i k • T.s' i k + (T.ε i k * T.ε' i k) • y))))))
            (e (T.sphere i (equivRealProdCLM.symm y))) < ε) ∧
        (∀ y, T.ε i k * ρ / 2 ≤ dist y (T.s i k + T.ε i k • T.w i) →
          dist y (T.s i k + T.ε i k • T.w i) ≤ T.ε i k * ρ →
          dist (e ((x k).sphereMap (a k).property (g k (c (equivRealProdCLM.symm y)))))
            (e (T.sphere i ∞)) < ε) ∧
        ∀ y, T.ε i k * ρ / 2 ≤ dist (T.s i k + T.ε i k • T.s' i k + (T.ε i k * T.ε' i k) • y)
            (T.s i k + T.ε i k • T.w i) →
          dist (e (T.sphere i (equivRealProdCLM.symm y))) (e (T.sphere i ∞)) < ε := by
  obtain ⟨δ₀, hδ₀, h⟩ :=
    exists_pos_forall_eventually_forall_dist_lt_of_chartBubbleTreeLimit σ he he_inj J₀
  refine ⟨δ₀, hδ₀, fun γx γy β x a g hg c hc δ η v₀ ρ₀ L hη z hz T hT hTa i ε hε ↦ ?_⟩
  refine T.eventually_forall_dist_lt_sphere_of_neck he.continuous i (T.prop i).eventually_pos
    (fun ε hε ↦ ?_) hε
  -- The neck of `i` is the root neck, or the neck below `i` in its parent.
  refine (h hg hc L hη hz T hT hTa hε).mono fun ρ hρ ↦ hρ.mono fun C hC ↦
    hC.mono fun k hk y hy hyC ↦ ?_
  rcases hpar : T.parent i with _ | i'
  · obtain rfl := (T.parent_eq_none_iff i).1 hpar
    exact hk.1 y (by simpa using hy) hyC
  · refine hk.2 hpar y ?_ hyC
    rwa [T.ε_eq_of_parent_eq_some hpar, T.s_eq_of_parent_eq_some hpar,
      ← SmoothTwoForm.BubbleTreeLevels.levelCoord_def] at hy

end SymplecticGeometry.Floer.Trajectory

end
