/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Close
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.DiscClass
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.PinchDiscs
import SymplecticGeometry.Topology.Homotopy.CylinderLoopHomotopy
import SymplecticGeometry.Topology.Homotopy.Equiconnecting

/-!
# The class of cylinders of one level of a limit of Floer trajectories

Let `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` be the shifted cylinder maps of a sequence of
Floer trajectories. Suppose that they converge, locally uniformly through `e`, to a continuous
cylinder `v` off the translates of its bubbling points `Z`, that `v` runs from the loop `γ₀` to the
loop `γ₁`, and that the loops of `u_k` at the two ends converge to `γ₀` and `γ₁` uniformly in `k`:
for every `ε > 0` there is `R` such that, for all large `k`, the loop of `u_k` at a height
`s ≤ -R` is `ε`-close to `γ₀`, and at a height `s ≥ R` to `γ₁`. These are the hypotheses that a
single level, without breaking, gives. Let `T z` be balanced trees of spheres at the points
`z ∈ Z`, along a subsequence `χ`, whose spheres are attached to each other and to `v`, as
`exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap`
gives.

This file shows that, for an equiconnecting map `l` of `M` on `W` and all large `k`, the end loops
of the cylinder `i_{χ k}` of `x_{χ k}` are `W`-close to `γ₀` and `γ₁`, and that its class of
cylinders (`SymplecticGeometry.Floer.PreTrajectory.cylinderClass`), minus the class of `v`
between the classes along the connecting paths of the end loops
(`SymplecticGeometry.CylinderClass.ofEquiconnecting`), is minus the sum of the spherical classes
of all the spheres of the trees, in the second homology of `M`.

## Proof

* Choose an open strip `c < im < c + 1` that holds `Z` and meets no other translate of `Z`, and a
  radius `ρ` so small that the closed discs about the points of `Z` lie in the strip, are
  disjoint, `v` stays close on each to its value at the centre, which is the value of the root
  sphere at `∞`, and the disc about each point carries the classes of its tree
  (`exists_pos_forall_eventually_sphericalClass_doubledDisc_eq_neg_sum_cylinderMap`).
* On the closed strip, off the discs of radius `ρ / 2`, the cylinders `u_k` are close to `v` for
  large `k`: on a compact piece `|s| ≤ R` by the local uniform convergence, and for `|s| ≥ R`
  since both are close to the end loops (`eventually_forall_dist_apply_lt_of_forall_tendsto`).
* So the comparison of a cylinder close to another off small discs
  (`SymplecticGeometry.CylinderClass.exists_coe_ofAsymptotic_vsub_eq_sum_sphericalClass_doubledDisc`)
  writes the difference of the classes as the sum of the classes of the doubled discs, each of
  which is minus the sum of the classes of its tree. Translating the cylinder does not change its
  class (`SymplecticGeometry.CylinderClass.ofAsymptotic_comp_add`).

## Main results

* `SymplecticGeometry.eventually_forall_dist_apply_lt_of_forall_tendsto`: a periodic cylinder
  whose loops converge jointly in `t` to a loop is uniformly close to it.

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_eventually_coe_cylinderClass_vsub_eq_neg_sum_sphericalClass`: the class of
  cylinders of one level.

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

namespace SymplecticGeometry

/-- **A periodic cylinder whose loops converge to a loop is uniformly close to it.** Let
`w : ℝ × ℝ → X` be continuous and `1`-periodic in `t`, and suppose that `w (s, t)` tends to the
loop of `x` at `t ∈ [0, 1]` as `s` tends to `l` and `t` to its limit. Then, measured through a
continuous map `e` into a metric space, `w (s, t)` is `ε`-close to `x t` for all `t` and all `s`
near `l`. -/
theorem eventually_forall_dist_apply_lt_of_forall_tendsto {X F : Type*} [TopologicalSpace X]
    [PseudoMetricSpace F] {e : X → F} (he : Continuous e) {w : ℝ × ℝ → X} (hw : Continuous w)
    (hper : ∀ s t, w (s, t + 1) = w (s, t)) {x : C(AddCircle (1 : ℝ), X)} {l : Filter ℝ}
    (h : ∀ t : unitInterval, Tendsto w (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t : ℝ, dist (e (w (s, t))) (e (x t)) < ε := by
  have hT := ((ContinuousMap.continuous_postcomp ⟨e, he⟩).tendsto _).comp
    (tendsto_cylinderLoops_of_forall_tendsto hw h)
  filter_upwards [Metric.tendsto_nhds.1 hT ε hε] with s hs t
  have hft : Int.fract t ∈ unitInterval := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hw' : w (s, t) = w (s, Int.fract t) := by
    rw [Int.fract, ← (show Periodic (fun t ↦ w (s, t)) 1 from hper s).sub_int_mul_eq ⌊t⌋,
      mul_one]
  have hx : x t = x.toLoop ⟨Int.fract t, hft⟩ := by
    rw [ContinuousMap.toLoop_apply, mul_one, AddCircle.coe_fract]
  rw [hw', hx]
  have hd := (ContinuousMap.dist_apply_le_dist (⟨Int.fract t, hft⟩ : unitInterval)).trans_lt hs
  simpa only [comp_apply, ContinuousMap.comp_apply, cylinderLoops_apply, ContinuousMap.coe_mk,
    Path.coe_toContinuousMap] using hd

namespace Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **The class of cylinders of one level, without breaking.** Under the hypotheses of
`exists_pos_forall_eventually_forall_dist_lt_sphere_level_cylinderMap`, write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)`. Suppose moreover that:

* the limit `v` is continuous, and its loops tend to the loop `γ₀` as `s → -∞` and to `γ₁` as
  `s → +∞`;
* the `u_k` converge to `v`, locally uniformly through `e`, at the points `y` with
  `(y.1, Int.fract y.2) ∉ Z`;
* the loops of `u_k` at the ends converge to `γ₀` and `γ₁` uniformly in `k`: for every `ε > 0`
  there is `R` such that, for all large `k`, `u_k (s, t)` is `ε`-close to `γ₀ t` for `s ≤ -R` and
  to `γ₁ t` for `s ≥ R`, measured through `e`.

These last hypotheses are what a level without breaking gives at the two ends of its cylinder. Let
`l` be an equiconnecting map of `M` on `W`. There is `η₁ > 0` with the following property. Let
`η < η₁`, `χ` a subsequence, and for each `z ∈ Z` let `T z` be a tree of spheres at `z` as in
that theorem, balanced for `η`, whose spheres are attached to each other, and such that `v y`
tends to the value at `∞` of the root sphere of `T z` as `y → z`, `y ≠ z`.

Then for all large `k`, the loops at the two ends of the cylinder `i_{χ k}` of `x_{χ k}` are
`W`-close to `γ₀` and `γ₁`, and the class of cylinders of that cylinder, minus the class along
the connecting paths from its first end loop to `γ₀`, followed by the class of `v`, followed by
the reverse of the class along the connecting paths from its second end loop to `γ₁`, is minus
the sum of the spherical classes of all the spheres of the trees `T z`, in the second homology of
`M`. -/
theorem exists_pos_forall_eventually_coe_cylinderClass_vsub_eq_neg_sum_sphericalClass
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
    {γ₀ γ₁ : C(AddCircle (1 : ℝ), M)} (hv : Continuous v)
    (hv₀ : ∀ t : unitInterval, Tendsto v (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀.toLoop t)))
    (hv₁ : ∀ t : unitInterval, Tendsto v (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁.toLoop t)))
    (hconv : TendstoLocallyUniformlyOn
      (fun k y ↦ e ((x k).cylinderMap (i k) (c k + y.1, y.2))) (fun y ↦ e (v y)) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hend₀ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≤ -R, ∀ t : ℝ,
      dist (e ((x k).cylinderMap (i k) (c k + s, t))) (e (γ₀ t)) < ε)
    (hend₁ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≥ R, ∀ t : ℝ,
      dist (e ((x k).cylinderMap (i k) (c k + s, t))) (e (γ₁ t)) < ε)
    {W : Set (M × M)} {l : M × M → unitInterval → M} (h : TauCeti.IsEquiconnecting W l) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
      ∀ T : ∀ z : Z, SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z.1) (fun _ ↦ 0) (fun _ ↦ 1) z.1 (m z.1),
      (∀ z, (T z).IsBalanced η) → (∀ z, (T z).IsAttached (T z).sphere) →
      (∀ z, Tendsto v (𝓝[≠] z.1) (𝓝 ((T z).sphere (T z).root ∞))) →
      ∀ᶠ k in atTop,
        ∃ (h₀ : ∀ θ, ((x (χ k)).loop (i (χ k)).castSucc θ, γ₀ θ) ∈ W)
          (h₁ : ∀ θ, ((x (χ k)).loop (i (χ k)).succ θ, γ₁ θ) ∈ W),
          ↑((x (χ k)).cylinderClass (i (χ k)) -ᵥ
              (CylinderClass.ofEquiconnecting h _ _ h₀).trans
                ((CylinderClass.ofAsymptotic hv
                    (fun s ↦ by simpa using (hvper s 0).symm) hv₀ hv₁).trans
                  (CylinderClass.ofEquiconnecting h _ _ h₁).symm) :
              torusClasses
                (ZerothHomotopy.mk ((x (χ k)).loop (i (χ k)).castSucc))) =
            ((-∑ z : Z, ∑ j, sphericalClass
                ⟨(T z).sphere j, ((T z).contMDiff_sphere j).continuous⟩ :
                sphericalClasses M 1) :
              ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) := by
  sorry

end Floer.Trajectory

end SymplecticGeometry

end
