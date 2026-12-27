/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.DoubleDisc.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SpherePinch
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.LevelUniform
import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.DoubleDisc.Pinch
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeLevel.DiscClass

/-!
# A small disc about a bubbling point of shifted cylinders carries its tree

Let `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` be the shifted cylinder maps of a sequence of
Floer trajectories, with bubbling points `z ∈ Z` of masses `m z`, and let `T` be a balanced tree
of spheres of the rescalings `w ↦ u_{χ k}(0 + 1 • w)` at `z`, along a subsequence `χ`, whose
spheres are attached to each other, as
`exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap`
gives. Read the plane of `u_k` as `ℂ` through `(s, t) ↦ s + t i`, write `z'` for `z` read in `ℂ`,
and `c₀ = T.sphere T.root ∞` for the value of the root sphere at `∞`, which is the limit at `z` of
the limit cylinder.

This file shows that, for a gap below the threshold of the neck bounds of `NeckUniform.lean`, for
an equiconnecting map `l` of `M` on `W`, every small enough `ρ > 0` and all large `k`, the
following holds for every map `w` of the Riemann sphere that agrees with the reading of `u_{χ k}`
on the closed disc `closedBall z' ρ`. The map `w` is `W`-close to `c₀` on the annulus
`ρ / 2 ≤ ‖y - z'‖ ≤ ρ`. Let `F` be `w` pinched to `c₀` on that annulus
(`SymplecticGeometry.spherePinch`), and made constant `c₀` inside the middle circle of radius
`3 ρ / 4` (`SymplecticGeometry.sphereCutOuter`). Then the doubled disc
(`SymplecticGeometry.doubledDisc`) about `z'` of radius `ρ`, with `F` on the disc and the reading
of `u_{χ k}` on its image under the inversion in the circle, has spherical class
`-∑ j, sphericalClass (T.sphere j)`.

This is the input that the change of a cylinder on small discs
(`SymplecticGeometry.CylinderClass.mk_eq_sum_sphericalClass_doubledDisc_vadd_mk`) needs at a
bubbling point: the class of cylinders of `u_{χ k}` is that of the cylinder with `F` in its place
on the disc, shifted by minus the classes of the tree, and `F` is close to the limit cylinder
near `z`.

## Proof

* The statement for any tree of spheres whose levels have the three bounds,
  `eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum` in the namespace
  `TauCeti.SmoothTwoForm.BubbleTreeSpheres` (`BubbleTreeLevel/DiscClass.lean`), with the bounds of
  `exists_pos_forall_eventually_forall_dist_lt_sphere_level_cylinderMap` (`LevelUniform.lean`),
  gives the closeness on the annulus and the class `∑ j, sphericalClass (T.sphere j)` of the disc
  piece of the pinched map. The sphere components' counterpart,
  `exists_pos_forall_eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum`
  (`SphereBubbleTree/DiscClass.lean`), is the same step.
* The doubled disc of `F` and `w` has minus the class of that disc piece
  (`SymplecticGeometry.sphericalClass_doubledDisc_spherePinch`), and it depends on the second map
  only on the closed disc (`SymplecticGeometry.doubledDisc_congr`), where `w` is the reading.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_eventually_sphericalClass_doubledDisc_eq_neg_sum_cylinderMap`

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint

open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot doubledDisc sphericalClass sphereCutOuter spherePinch
  spherePinch_apply_coe_of_mem_sphere)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **A small disc about a bubbling point of shifted cylinders carries the classes of its tree.**
Under the hypotheses of `exists_pos_forall_eventually_forall_dist_lt_sphere_level_cylinderMap`,
write `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)`, and let `l` be an equiconnecting map of
`M` on `W`. There is `η₁ > 0` with the following property. Let `η < η₁`, let `χ` be a
subsequence, `z ∈ Z`, and let `T` be a tree of spheres at `z` as in that theorem, balanced for
`η`, whose spheres are attached to each other. Write `z'` for `z` read in `ℂ` and `c₀` for the
value of the root sphere of `T` at `∞`.

Then for every small enough `ρ > 0` and all large `k`, every map `w` of the Riemann sphere that
agrees with `y ↦ u_{χ k} (y.re, y.im)` on `closedBall z' ρ` is `W`-close to `c₀` on the annulus
`ρ / 2 ≤ ‖y - z'‖ ≤ ρ`, and the doubled disc about `z'` of radius `ρ`, with `w` pinched to `c₀`
on that annulus and constant `c₀` inside the circle of radius `3 ρ / 4` on the disc, and with
`y ↦ u_{χ k} (y.re, y.im)` on its image under the inversion, has spherical class
`-∑ j, sphericalClass (T.sphere j)`. -/
theorem exists_pos_forall_eventually_sphericalClass_doubledDisc_eq_neg_sum_cylinderMap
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
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y)))
    {W : Set (M × M)} {l : M × M → unitInterval → M} (h : TauCeti.IsEquiconnecting W l) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
      T.IsBalanced η → T.IsAttached T.sphere →
      ∀ᶠ ρ in 𝓝[>] 0, ∀ hρ : 0 < ρ, ∀ᶠ k in atTop, ∀ w : C(OnePoint ℂ, M),
        (∀ y ∈ closedBall (equivRealProdCLM.symm z) ρ,
          w y = (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + y.re, y.im)) →
        ∃ hw : ∀ y : ℂ, ρ / 2 ≤ ‖y - equivRealProdCLM.symm z‖ →
            ‖y - equivRealProdCLM.symm z‖ ≤ ρ → (w y, T.sphere T.root ∞) ∈ W,
          ∀ hF hu hFu, sphericalClass (doubledDisc (equivRealProdCLM.symm z) hρ
            (fun y ↦ sphereCutOuter
              (spherePinch h w (equivRealProdCLM.symm z) (ρ / 2) ρ (T.sphere T.root ∞) hw)
              (equivRealProdCLM.symm z) ((ρ / 2 + ρ) / 2) (T.sphere T.root ∞)
              (fun _ hy ↦ spherePinch_apply_coe_of_mem_sphere h w hw (half_lt_self hρ) hy) y)
            (fun y ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + y.re, y.im)) hF hu hFu) =
          -∑ j, sphericalClass ⟨T.sphere j, (T.contMDiff_sphere j).continuous⟩ := by
  obtain ⟨δ₀, hδ₀, hlev⟩ :=
    exists_pos_forall_eventually_forall_dist_lt_sphere_level_cylinderMap he he_inj hZ hvper hvint
      hm
  refine ⟨δ₀, hδ₀, fun η hη χ hχ z hz T hT hTa ↦ ?_⟩
  -- The closeness on the annulus and the class of the disc piece of the pinched map.
  filter_upwards [T.eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum he.continuous he_inj
    h hTa fun j _ hε ↦ hlev hη hχ hz T hT hTa j hε] with ρ hρ' hρ
  filter_upwards [hρ' hρ] with k hk
  intro w hwu
  obtain ⟨hw, hcl⟩ := hk w hwu
  refine ⟨hw, fun hF hu hFu ↦ ?_⟩
  set z' := equivRealProdCLM.symm z
  set P := spherePinch h w z' (ρ / 2) ρ (T.sphere T.root ∞) hw
  have hPc : ∀ y ∈ sphere z' ((ρ / 2 + ρ) / 2), P y = T.sphere T.root ∞ :=
    fun _ hy ↦ spherePinch_apply_coe_of_mem_sphere h w hw (half_lt_self hρ) hy
  -- Replace the reading by `w` on the second copy of the disc.
  have hw₀ : ContinuousOn (fun y : ℂ ↦ w y) (closedBall z' ρ) :=
    (w.continuous.comp OnePoint.continuous_coe).continuousOn
  have hFw : EqOn (fun y : ℂ ↦ sphereCutOuter P z' ((ρ / 2 + ρ) / 2) (T.sphere T.root ∞) hPc y)
      (fun y ↦ w y) (sphere z' ρ) := fun y hy ↦
    (hFu hy).trans (hwu y (sphere_subset_closedBall hy)).symm
  rw [doubledDisc_congr z' hρ hF hu hFu hF hw₀ hFw (eqOn_refl _ _) fun y hy ↦ (hwu y hy).symm,
    sphericalClass_doubledDisc_spherePinch h w hw (half_lt_self hρ) hρ (by positivity) hF hFw
      (fun y hy ↦ sphereCutOuter_apply_coe_of_mem_closedBall P hPc hy)
      (fun y _ hy ↦ sphereCutOuter_apply_coe_of_notMem_ball P hPc (by
        rw [mem_ball, not_lt]; exact hy)), neg_inj]
  exact hcl

end SymplecticGeometry.Floer.Trajectory

end
