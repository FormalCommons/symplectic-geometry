/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Close
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.DiscClass
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.PinchDiscs
import SymplecticGeometry.Topology.Algebra.Order.Floor
import SymplecticGeometry.Topology.Homotopy.CylinderLoopHomotopy
import SymplecticGeometry.Topology.MetricSpace.CylinderStrip
import SymplecticGeometry.Topology.Homotopy.Equiconnecting
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr

/-!
# The class of cylinders of one level of a limit of Floer trajectories

Let `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` be the shifted cylinder maps of a sequence of
Floer trajectories. Suppose that they converge, locally uniformly through `e`, to a continuous
cylinder `v` off the translates of its bubbling points `Z`, that `v` runs from the loop `γ₀` to the
loop `γ₁`, and that the loops of `u_k` at the two ends converge to `γ₀` and `γ₁` uniformly in `k`:
for every `ε > 0` there is `R` such that, for all large `k`, the loop of `u_k` at a height
`s ≤ -R` is `ε`-close to `γ₀`, and at a height `s ≥ R` to `γ₁`. These end hypotheses are what a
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

The same holds for the piece of the cylinder between two heights `a_k < b_k` with
`a_k - c_k → -∞` and `b_k - c_k → +∞`, the cylinder clamped to those heights, when the end
hypotheses are asked only on the piece: for `a_k - c_k ≤ s ≤ -R` and for `R ≤ s ≤ b_k - c_k`. Its
class (`SymplecticGeometry.CylinderClass.ofAsymptotic`) then takes the place of the class of
cylinders, and the loops of `x_k` at the heights `a_k` and `b_k`
(`SymplecticGeometry.cylinderLoopAt`) the place of the end loops. On a chain of levels this is what
the inner levels have, whose cylinders run on into other levels beyond their necks.

Both are cases of one statement about any cylinders `U k` with limit loops at both ends that,
on each band `|s| ≤ K`, agree with `u_k` for all large `k`, and that tend to `γ₀` and `γ₁` at
their ends uniformly in `k`.

## Proof

* Choose an open strip `c < im < c + 1` that holds `Z` and meets no other translate of `Z`
  (`SymplecticGeometry.exists_forall_mem_Ioo_and_mem_of_fract_mem`), and a radius `ρ` so small
  that the disc about each point carries the classes of its tree
  (`exists_pos_forall_eventually_sphericalClass_doubledDisc_eq_neg_sum_cylinderMap`), and the
  closed discs about the points of `Z` lie in the strip, are disjoint, and `v` stays close on each
  to its value at the centre, which is the value of the root sphere at `∞`
  (`SymplecticGeometry.eventually_closedBall_subset_and_pairwise_disjoint_and_dist_lt`).
* On the closed strip, off the discs of radius `ρ / 2`, the cylinders `u_k` are close to `v` for
  large `k` (`SymplecticGeometry.eventually_forall_dist_lt_of_tendstoLocallyUniformlyOn`): on a
  compact piece `|s| ≤ R` by the local uniform convergence, and for `|s| ≥ R` since both are close
  to the end loops (`TauCeti.tendstoUniformly_comp_of_forall_tendsto`). So `u_k` is close to the
  value at the centre on the annulus `ρ / 2 ≤ ‖q - z‖ ≤ ρ`
  (`SymplecticGeometry.dist_lt_of_half_le_norm_sub_of_norm_sub_le`), and its end loops are close
  to `γ₀` and `γ₁` (`SymplecticGeometry.dist_le_of_tendsto_of_eventually_forall_dist_le`).
* So the comparison of a cylinder close to another off small discs
  (`CylinderClass.exists_coe_ofAsymptotic_vsub_eq_sum_sphericalClass_doubledDisc`, in the namespace
  `SymplecticGeometry`)
  writes the difference of the classes as the sum of the classes of the doubled discs, each of
  which is minus the sum of the classes of its tree. Translating the cylinder does not change its
  class (`SymplecticGeometry.CylinderClass.ofAsymptotic_comp_add`).
* The cylinders `U k` converge to `v` locally uniformly as the `u_k` do, since near each point they
  agree with them for all large `k` (Tau Ceti's
  `TendstoLocallyUniformlyOn.congr_eventually_eqOn`), and on the small discs they are the `u_k`,
  so that the doubled discs of `U k` are those of `u_k`
  (`SymplecticGeometry.doubledDisc_congr`).
* For the clamped piece, on a band `|s| ≤ K` it is `u_k` once `a_k - c_k ≤ -K` and
  `K ≤ b_k - c_k`; below `-R` it is `u_k` at a height in `[a_k - c_k, -R]`, and above `R` at a
  height in `[R, b_k - c_k]`, so the end hypotheses on the piece give those on all of it.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_eventually_coe_ofAsymptotic_vsub_eq_neg_sum_sphericalClass`: the class of
  cylinders that agree with the `u_k` on bounded heights.
* `exists_pos_forall_eventually_coe_cylinderClass_vsub_eq_neg_sum_sphericalClass`: the class of
  cylinders of one level.
* `exists_pos_forall_eventually_coe_ofAsymptotic_clamp_vsub_eq_neg_sum_sphericalClass`: the class
  of one level on a piece of a cylinder between two heights.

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

namespace Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **The class of cylinders that agree with a converging sequence of Floer cylinders on bounded
heights.** Under the hypotheses of
`exists_pos_forall_eventually_forall_dist_lt_sphere_level_cylinderMap`, write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)`, and suppose that the limit `v` is continuous, runs
from the loop `γ₀` to the loop `γ₁`, and that the `u_k` converge to `v`, locally uniformly through
`e`, at the points `y` with `(y.1, Int.fract y.2) ∉ Z`. Let `U k` be continuous cylinders of period
one in `t`, with limit loops `α₀ k` at `-∞` and `α₁ k` at `+∞`, such that:

* on each band `|s| ≤ K`, `U k` agrees with `u_k` for all large `k`;
* the cylinders `U k` converge to `γ₀` and `γ₁` at their ends uniformly in `k`: for every `ε > 0`
  there is `R` such that, for all large `k`, `U k (s, t)` is `ε`-close to `γ₀ t` for `s ≤ -R` and
  to `γ₁ t` for `s ≥ R`, measured through `e`.

Let `l` be an equiconnecting map of `M` on `W`. There is `η₁ > 0` with the following property. Let
`η < η₁`, `χ` a subsequence, and for each `z ∈ Z` let `T z` be a tree of spheres at `z` along `χ`,
balanced for `η`, whose spheres are attached to each other, and such that `v y` tends to the value
at `∞` of the root sphere of `T z` as `y → z`, `y ≠ z`.

Then for all large `k`, the loops `α₀ (χ k)` and `α₁ (χ k)` are `W`-close to `γ₀` and `γ₁`, and the
class of `U (χ k)`, minus the class along the connecting paths from `α₀ (χ k)` to `γ₀`, followed by
the class of `v`, followed by the reverse of the class along the connecting paths from `α₁ (χ k)`
to `γ₁`, is minus the sum of the spherical classes of all the spheres of the trees `T z`, in the
second homology of `M`. -/
theorem exists_pos_forall_eventually_coe_ofAsymptotic_vsub_eq_neg_sum_sphericalClass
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
    {α₀ α₁ : ℕ → C(AddCircle (1 : ℝ), M)} {U : ℕ → ℝ × ℝ → M} (hU : ∀ k, Continuous (U k))
    (hUper : ∀ k s t, U k (s, t + 1) = U k (s, t))
    (hU₀ : ∀ k, ∀ t : unitInterval, Tendsto (U k) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ((α₀ k).toLoop t)))
    (hU₁ : ∀ k, ∀ t : unitInterval, Tendsto (U k) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ((α₁ k).toLoop t)))
    (hUeq : ∀ K, ∀ᶠ k in atTop, ∀ s t, |s| ≤ K →
      U k (s, t) = (x k).cylinderMap (i k) (c k + s, t))
    (hend₀ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≤ -R, ∀ t : ℝ,
      dist (e (U k (s, t))) (e (γ₀ t)) < ε)
    (hend₁ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≥ R, ∀ t : ℝ,
      dist (e (U k (s, t))) (e (γ₁ t)) < ε)
    {W : Set (M × M)} {l : M × M → unitInterval → M} (h : TauCeti.IsEquiconnecting W l) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
      ∀ T : ∀ z : Z, SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.val.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m z.val),
      (∀ z, (T z).IsBalanced η) → (∀ z, (T z).IsAttached (T z).sphere) →
      (∀ z, Tendsto v (𝓝[≠] z.val) (𝓝 ((T z).sphere (T z).root ∞))) →
      ∀ᶠ k in atTop,
        ∃ (h₀ : ∀ θ, (α₀ (χ k) θ, γ₀ θ) ∈ W) (h₁ : ∀ θ, (α₁ (χ k) θ, γ₁ θ) ∈ W),
          ↑(CylinderClass.ofAsymptotic (hU (χ k))
                (fun s ↦ by simpa using (hUper (χ k) s 0).symm) (hU₀ (χ k)) (hU₁ (χ k)) -ᵥ
              (CylinderClass.ofEquiconnecting h _ _ h₀).trans
                ((CylinderClass.ofAsymptotic hv
                    (fun s ↦ by simpa using (hvper s 0).symm) hv₀ hv₁).trans
                  (CylinderClass.ofEquiconnecting h _ _ h₁).symm) :
              torusClasses (ZerothHomotopy.mk (α₀ (χ k)))) =
            ((-∑ z : Z, ∑ j, sphericalClass
                ⟨(T z).sphere j, ((T z).contMDiff_sphere j).continuous⟩ :
                sphericalClasses M 1) :
              ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) := by
  classical
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨δ, hδ, hδW⟩ :=
    h.exists_pos_forall_dist_lt_imp_mem_and_dist_apply_lt he.continuous he_inj one_pos
  have hεW : ∀ p q, dist (e p) (e q) < δ → (p, q) ∈ W := fun p q hpq ↦ (hδW p q hpq).1
  obtain ⟨ε', hε', hε'δ, hpinch⟩ :=
    CylinderClass.exists_coe_ofAsymptotic_vsub_eq_sum_sphericalClass_doubledDisc (ι := Z)
      he.continuous he_inj h hδ hεW
  obtain ⟨η₁, hη₁, hdisc⟩ :=
    exists_pos_forall_eventually_sphericalClass_doubledDisc_eq_neg_sum_cylinderMap he he_inj hZ
      hvper hvint hm h
  -- The cylinders `U k` converge to `v` as the `u_k` do, since they agree on bounded heights.
  have hconvU : TendstoLocallyUniformlyOn (fun k y ↦ e (U k y)) (fun y ↦ e (v y)) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} :=
    hconv.congr_eventually_eqOn fun y _ ↦ ⟨{y' | |y'.1| < |y.1| + 1},
      mem_nhdsWithin_of_mem_nhds <| (isOpen_lt (continuous_abs.comp continuous_fst)
        continuous_const).mem_nhds (lt_add_one _),
      (hUeq (|y.1| + 1)).mono fun _ hk y' hy' ↦ by
        simp only [hk y'.1 y'.2 (le_of_lt hy')]⟩
  refine ⟨η₁, hη₁, fun η hη χ hχ T hTb hTa hTv ↦ ?_⟩
  set p : Z → M := fun z ↦ (T z).sphere (T z).root ∞
  set zc : Z → ℂ := fun z ↦ equivRealProdCLM.symm z.val
  -- The limit takes at each bubbling point the value of the root sphere of its tree at `∞`.
  have hvz : ∀ z : Z, v z.val = p z := fun z ↦
    tendsto_nhds_unique ((hv.tendsto _).mono_left nhdsWithin_le_nhds) (hTv z)
  -- An open strip `c₀ < im < c₀ + 1` that holds `Z` and meets no other translate of `Z`, and
  -- disjoint discs of radius `ρ` in it about the points of `Z`, which carry the classes of the
  -- trees and on which `v` stays close to its values at the centres.
  obtain ⟨c₀, hZc, hstrip⟩ := exists_forall_mem_Ioo_and_mem_of_fract_mem hZ
  obtain ⟨ρ, hρD, ⟨hDs, hdisj, hvp⟩, hρ⟩ :=
    ((eventually_all.2 fun z : Z ↦ hdisc hη hχ z.prop (T z) (hTb z) (hTa z)).and
      ((eventually_closedBall_subset_and_pairwise_disjoint_and_dist_lt hZc
        (he.continuous.comp hv) (half_pos hε')).and self_mem_nhdsWithin)).exists
  have hρ : 0 < ρ := hρ
  -- The discs lie in bounded heights.
  have hball : ∀ z : Z, ∀ q ∈ closedBall (zc z) ρ, |q.re| ≤ |z.val.1| + ρ := fun z q hq ↦ by
    have h₁ := Complex.abs_re_le_norm (q - zc z)
    have h₂ : (zc z).re = z.val.1 := by simp [zc]
    rw [Complex.sub_re, h₂] at h₁
    have := mem_closedBall_iff_norm.1 hq
    have := abs_sub_abs_le_abs_sub q.re z.val.1
    linarith
  -- Heights beyond which the cylinders `U k` are close to the end loops.
  obtain ⟨R₀, hR₀⟩ := hend₀ (ε' / 4) (by positivity)
  obtain ⟨R₁, hR₁⟩ := hend₁ (ε' / 4) (by positivity)
  -- On the strip, off the small discs, the cylinders `U k` are close to `v` for large `k`.
  have hcl := eventually_forall_dist_lt_of_tendstoLocallyUniformlyOn hconvU hstrip hend₀ hend₁
    (tendstoUniformly_comp_of_forall_tendsto he.continuous hvper hv₀)
    (tendstoUniformly_comp_of_forall_tendsto he.continuous hvper hv₁) (half_pos hε')
    (half_pos hρ)
  filter_upwards [eventually_all.2 fun z ↦ hρD z hρ, hχ.tendsto_atTop.eventually hcl,
    hχ.tendsto_atTop.eventually hR₀, hχ.tendsto_atTop.eventually hR₁,
    eventually_all.2 fun z : Z ↦ hχ.tendsto_atTop.eventually (hUeq (|z.val.1| + ρ))]
    with k hkD hkc hk₀ hk₁ hkU
  have hclose : ∀ q : ℂ, q.im ∈ Icc c₀ (c₀ + 1) → (∀ z : Z, ρ / 2 ≤ ‖q - zc z‖) →
      dist (e (U (χ k) (q.re, q.im))) (e (v (q.re, q.im))) < ε' / 2 := fun q hq hqz ↦
    hkc (q.re, q.im) hq fun z hz ↦ by
      rw [← Complex.equivRealProdCLM_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact hqz ⟨z, hz⟩
  have hax : ∀ θ, dist (e (α₀ (χ k) θ)) (e (γ₀ θ)) < δ := fun θ ↦
    (dist_le_of_tendsto_of_eventually_forall_dist_le he.continuous (hU₀ (χ k))
      (eventually_atBot.2 ⟨-R₀, fun s hs t ↦ (hk₀ s hs t).le⟩) θ).trans_lt (by linarith)
  have hby : ∀ θ, dist (e (α₁ (χ k) θ)) (e (γ₁ θ)) < δ := fun θ ↦
    (dist_le_of_tendsto_of_eventually_forall_dist_le he.continuous (hU₁ (χ k))
      (eventually_atTop.2 ⟨R₁, fun s hs t ↦ (hk₁ s hs t).le⟩) θ).trans_lt (by linarith)
  -- The hypotheses of the comparison off the discs.
  have huv : ∀ q : ℂ, q.im ∈ Icc c₀ (c₀ + 1) → (∀ z : Z, q ∉ closedBall (zc z) ρ) →
      dist (e (U (χ k) (q.re, q.im))) (e (v (q.re, q.im))) < ε' := fun q hq hqz ↦
    (hclose q hq fun z ↦ by
      have := hqz z
      rw [mem_closedBall_iff_norm, not_le] at this
      linarith).trans (half_lt_self hε')
  have hvp' : ∀ z : Z, ∀ q ∈ closedBall (zc z) ρ,
      dist (e (v (q.re, q.im))) (e (p z)) < ε' / 2 := fun z q hq ↦ hvz z ▸ hvp z q hq
  have hup : ∀ (z : Z) (q : ℂ), ρ / 2 ≤ ‖q - zc z‖ → ‖q - zc z‖ ≤ ρ →
      dist (e (U (χ k) (q.re, q.im))) (e (p z)) < ε' := fun _ _ h₁ h₂ ↦
    dist_lt_of_half_le_norm_sub_of_norm_sub_le (f := fun q ↦ e (U (χ k) (q.re, q.im)))
      (p := fun z ↦ e (p z)) hDs hdisj hclose hvp' h₁ h₂
  -- The sphere maps that agree with `u` on the discs, where `u` is the shifted cylinder of
  -- `x_{χ k}`.
  have hcu : ∀ z : Z, ContinuousOn (fun q : ℂ ↦ U (χ k) (q.re, q.im)) (closedBall (zc z) ρ) :=
    fun _ ↦ ((hU (χ k)).comp (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn
  have hux : ∀ z : Z, EqOn (fun q : ℂ ↦ U (χ k) (q.re, q.im))
      (fun q ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + q.re, q.im)) (closedBall (zc z) ρ) :=
    fun z q hq ↦ hkU z q.re q.im (hball z q hq)
  set w : Z → C(OnePoint ℂ, M) := fun z ↦
    doubledDisc (zc z) hρ _ _ (hcu z) (hcu z) (eqOn_refl _ _)
  have hwu : ∀ z : Z, ∀ q ∈ closedBall (zc z) ρ, w z q = U (χ k) (q.re, q.im) := fun z q hq ↦
    doubledDisc_coe_of_mem_closedBall _ _ _ _ _ hq
  have hkey := hpinch (hU (χ k)) (fun s ↦ by simpa using (hUper (χ k) s 0).symm) (hU₀ (χ k))
    (hU₁ (χ k)) hv
    (fun s ↦ by simpa using (hvper s 0).symm) hv₀ hv₁ hax hby (hUper (χ k)) hvper hρ hDs hdisj huv
    (fun z q hq ↦ (hvp' z q hq).trans (half_lt_self hε')) hup w hwu _ fun _ ↦ rfl
  refine ⟨fun θ ↦ hεW _ _ (hax θ), fun θ ↦ hεW _ _ (hby θ), ?_⟩
  rw [hkey, ← Finset.sum_neg_distrib (G := sphericalClasses M 1)]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  obtain ⟨_, hcl⟩ := hkD z (w z) fun q hq ↦ (hwu z q hq).trans (hux z hq)
  have hcx : ContinuousOn (fun q : ℂ ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + q.re, q.im))
      (closedBall (zc z) ρ) :=
    ((x (χ k)).continuous_cylinderMap _).comp_continuousOn (by fun_prop)
  -- On the disc, `U (χ k)` is the shifted cylinder of `x_{χ k}`.
  refine (congrArg sphericalClass ?_).trans (hcl ?_ hcx ?_)
  · exact doubledDisc_congr _ _ _ _ _ _ _ _ (eqOn_refl _ _) (hux z)
  · exact ((ContinuousMap.continuous _).comp OnePoint.continuous_coe).continuousOn
  intro q hq
  exact (sphereCutOuter_spherePinch_apply_coe_of_mem_sphere h (w z) _ (half_lt_self hρ) hq).trans
    ((hwu z q (sphere_subset_closedBall hq)).trans (hux z (sphere_subset_closedBall hq)))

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
          (σ.J (ℓ.curve z.val.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m z.val),
      (∀ z, (T z).IsBalanced η) → (∀ z, (T z).IsAttached (T z).sphere) →
      (∀ z, Tendsto v (𝓝[≠] z.val) (𝓝 ((T z).sphere (T z).root ∞))) →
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
  -- The shifted cylinders `u_k` and their ends.
  have hu : ∀ k, Continuous fun q : ℝ × ℝ ↦ (x k).cylinderMap (i k) (c k + q.1, q.2) := fun k ↦
    (x k).continuous_cylinderMap _ |>.comp
      ((continuous_const.add continuous_fst).prodMk continuous_snd)
  have h₀ : ∀ k, ∀ t : unitInterval,
      Tendsto (fun q : ℝ × ℝ ↦ (x k).cylinderMap (i k) (c k + q.1, q.2)) (atBot ×ˢ 𝓝 (t : ℝ))
        (𝓝 (((x k).loop (i k).castSucc).toLoop t)) := fun k t ↦
    ((x k).tendsto_cylinderMap_atBot _ t).comp
      ((tendsto_atBot_add_const_left _ _ tendsto_id).prodMap tendsto_id)
  have h₁ : ∀ k, ∀ t : unitInterval,
      Tendsto (fun q : ℝ × ℝ ↦ (x k).cylinderMap (i k) (c k + q.1, q.2)) (atTop ×ˢ 𝓝 (t : ℝ))
        (𝓝 (((x k).loop (i k).succ).toLoop t)) := fun k t ↦
    ((x k).tendsto_cylinderMap_atTop _ t).comp
      ((tendsto_atTop_add_const_left _ _ tendsto_id).prodMap tendsto_id)
  obtain ⟨η₁, hη₁, H⟩ :=
    exists_pos_forall_eventually_coe_ofAsymptotic_vsub_eq_neg_sum_sphericalClass he he_inj hZ
      hvper hvint hm hv hv₀ hv₁ hconv hu (fun k _ _ ↦ (x k).cylinderMap_add_one _ _ _) h₀ h₁
      (fun _ ↦ .of_forall fun _ _ _ _ ↦ rfl) hend₀ hend₁ h
  refine ⟨η₁, hη₁, fun η hη χ hχ T hTb hTa hTv ↦ ?_⟩
  filter_upwards [H hη hχ T hTb hTa hTv] with k ⟨hk₀, hk₁, hk⟩
  refine ⟨hk₀, hk₁, ?_⟩
  -- Translating the cylinder of `x_{χ k}` does not change its class.
  have hcls : (x (χ k)).cylinderClass (i (χ k)) = CylinderClass.ofAsymptotic (hu (χ k))
      (fun s ↦ ((x (χ k)).cylinderMap_one _ _).symm) (h₀ (χ k)) (h₁ (χ k)) := by
    rw [PreTrajectory.cylinderClass_def,
      ← CylinderClass.ofAsymptotic_comp_add _ _ _ _ (c (χ k))]
    exact CylinderClass.ofAsymptotic_congr _ _ _ _ fun q ↦ by simp only [add_comm]
  rw [hcls]
  exact hk

/-- **The class of one level on a piece of a cylinder between two heights.** Under the
hypotheses of `exists_pos_forall_eventually_coe_cylinderClass_vsub_eq_neg_sum_sphericalClass`,
except those on the ends, let `a k ≤ b k` be heights with `a k - c k → -∞` and `b k - c k → +∞`,
and consider the piece of the cylinder `i_k` of `x_k` between them, shifted by `c k`: the cylinder
`(s, t) ↦ x_k.cylinderMap i_k (max (min (c_k + s) (b_k)) (a_k), t)`, which is the loop of `x_k` at
the height `a k` for `s ≤ a k - c k` and its loop at the height `b k` for `s ≥ b k - c k`. Suppose
that the `u_k` converge to `γ₀` and `γ₁` on the part of the piece beyond `± R`, uniformly in `k`:
for every `ε > 0` there is `R` such that, for all large `k`, `u_k (s, t)` is `ε`-close to `γ₀ t`
for `a k - c k ≤ s ≤ -R` and to `γ₁ t` for `R ≤ s ≤ b k - c k`, measured through `e`.

Then the conclusion of that theorem holds with the class of the piece in place of the class of
cylinders of `x_{χ k}`, and with the loops of `x_{χ k}` at the heights `a (χ k)` and `b (χ k)` in
place of its end loops. -/
theorem exists_pos_forall_eventually_coe_ofAsymptotic_clamp_vsub_eq_neg_sum_sphericalClass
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
    {a b : ℕ → ℝ} (hab : ∀ k, a k ≤ b k) (ha : Tendsto (fun k ↦ a k - c k) atTop atBot)
    (hb : Tendsto (fun k ↦ b k - c k) atTop atTop)
    (hend₀ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s, a k - c k ≤ s → s ≤ -R → ∀ t : ℝ,
      dist (e ((x k).cylinderMap (i k) (c k + s, t))) (e (γ₀ t)) < ε)
    (hend₁ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s, R ≤ s → s ≤ b k - c k → ∀ t : ℝ,
      dist (e ((x k).cylinderMap (i k) (c k + s, t))) (e (γ₁ t)) < ε)
    {W : Set (M × M)} {l : M × M → unitInterval → M} (h : TauCeti.IsEquiconnecting W l) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
      ∀ T : ∀ z : Z, SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.val.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m z.val),
      (∀ z, (T z).IsBalanced η) → (∀ z, (T z).IsAttached (T z).sphere) →
      (∀ z, Tendsto v (𝓝[≠] z.val) (𝓝 ((T z).sphere (T z).root ∞))) →
      ∀ᶠ k in atTop,
        ∃ (h₀ : ∀ θ, (cylinderLoopAt ((x (χ k)).continuous_cylinderMap (i (χ k)))
              (fun s ↦ ((x (χ k)).cylinderMap_one _ s).symm) (a (χ k)) θ, γ₀ θ) ∈ W)
          (h₁ : ∀ θ, (cylinderLoopAt ((x (χ k)).continuous_cylinderMap (i (χ k)))
              (fun s ↦ ((x (χ k)).cylinderMap_one _ s).symm) (b (χ k)) θ, γ₁ θ) ∈ W),
          ↑(CylinderClass.ofAsymptotic
                (w := fun q : ℝ × ℝ ↦ (x (χ k)).cylinderMap (i (χ k))
                  (max (min (c (χ k) + q.1) (b (χ k))) (a (χ k)), q.2))
                (((x (χ k)).continuous_cylinderMap _).comp
                  (f := fun q : ℝ × ℝ ↦ (max (min (c (χ k) + q.1) (b (χ k))) (a (χ k)), q.2))
                  (by fun_prop))
                (fun s ↦ ((x (χ k)).cylinderMap_one _ _).symm)
                (tendsto_toLoop_cylinderLoopAt _ _
                    (g := fun s ↦ max (min (c (χ k) + s) (b (χ k))) (a (χ k)))
                  ((eventually_le_atBot (a (χ k) - c (χ k))).mono fun s hs ↦ by
                    rw [min_eq_left (by linarith [hab (χ k)]), max_eq_right (by linarith)]))
                (tendsto_toLoop_cylinderLoopAt _ _
                    (g := fun s ↦ max (min (c (χ k) + s) (b (χ k))) (a (χ k)))
                  ((eventually_ge_atTop (b (χ k) - c (χ k))).mono fun s hs ↦ by
                    rw [min_eq_right (by linarith), max_eq_left (hab (χ k))])) -ᵥ
              (CylinderClass.ofEquiconnecting h _ _ h₀).trans
                ((CylinderClass.ofAsymptotic hv
                    (fun s ↦ by simpa using (hvper s 0).symm) hv₀ hv₁).trans
                  (CylinderClass.ofEquiconnecting h _ _ h₁).symm) :
              torusClasses (ZerothHomotopy.mk (cylinderLoopAt
                ((x (χ k)).continuous_cylinderMap (i (χ k)))
                (fun s ↦ ((x (χ k)).cylinderMap_one _ s).symm) (a (χ k))))) =
            ((-∑ z : Z, ∑ j, sphericalClass
                ⟨(T z).sphere j, ((T z).contMDiff_sphere j).continuous⟩ :
                sphericalClasses M 1) :
              ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) := by
  have hloop : ∀ k s, (x k).cylinderMap (i k) (s, 0) = (x k).cylinderMap (i k) (s, 1) :=
    fun k s ↦ ((x k).cylinderMap_one _ s).symm
  refine exists_pos_forall_eventually_coe_ofAsymptotic_vsub_eq_neg_sum_sphericalClass he he_inj
    hZ hvper hvint hm hv hv₀ hv₁ hconv
    (U := fun k q ↦ (x k).cylinderMap (i k) (max (min (c k + q.1) (b k)) (a k), q.2))
    (α₀ := fun k ↦ cylinderLoopAt ((x k).continuous_cylinderMap (i k)) (hloop k) (a k))
    (α₁ := fun k ↦ cylinderLoopAt ((x k).continuous_cylinderMap (i k)) (hloop k) (b k))
    (fun k ↦ ((x k).continuous_cylinderMap _).comp
      (f := fun q : ℝ × ℝ ↦ (max (min (c k + q.1) (b k)) (a k), q.2)) (by fun_prop))
    (fun k _ _ ↦ (x k).cylinderMap_add_one _ _ _)
    (fun k ↦ tendsto_toLoop_cylinderLoopAt _ _ (g := fun s ↦ max (min (c k + s) (b k)) (a k))
      ((eventually_le_atBot (a k - c k)).mono fun s hs ↦ by
        rw [min_eq_left (by linarith [hab k]), max_eq_right (by linarith)]))
    (fun k ↦ tendsto_toLoop_cylinderLoopAt _ _ (g := fun s ↦ max (min (c k + s) (b k)) (a k))
      ((eventually_ge_atTop (b k - c k)).mono fun s hs ↦ by
        rw [min_eq_right (by linarith), max_eq_left (hab k)]))
    (fun K ↦ ?_) (fun ε hε ↦ ?_) (fun ε hε ↦ ?_) h
  -- On the band `|s| ≤ K` the piece is the whole cylinder, once `a k - c k ≤ -K ≤ K ≤ b k - c k`.
  · filter_upwards [ha.eventually (eventually_le_atBot (-K)),
      hb.eventually (eventually_ge_atTop K)] with k hak hbk s t hs
    rw [abs_le] at hs
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  -- Below `-R` the piece is the cylinder at a height in `[a k - c k, -R]`.
  · obtain ⟨R, hR⟩ := hend₀ ε hε
    refine ⟨R, ?_⟩
    filter_upwards [hR, ha.eventually (eventually_le_atBot (-R)),
      hb.eventually (eventually_ge_atTop (-R))] with k hk hak hbk s hs t
    rcases le_total (c k + s) (a k) with h' | h'
    · rw [min_eq_left (by linarith), max_eq_right h']
      simpa using hk (a k - c k) le_rfl hak t
    · rw [min_eq_left (by linarith), max_eq_left h']
      exact hk s (by linarith) hs t
  -- Above `R` the piece is the cylinder at a height in `[R, b k - c k]`.
  · obtain ⟨R, hR⟩ := hend₁ ε hε
    refine ⟨R, ?_⟩
    filter_upwards [hR, ha.eventually (eventually_le_atBot R),
      hb.eventually (eventually_ge_atTop R)] with k hk hak hbk s hs t
    rcases le_total (c k + s) (b k) with h' | h'
    · rw [min_eq_left h', max_eq_left (by linarith)]
      exact hk s hs (by linarith) t
    · rw [min_eq_right h', max_eq_left (hab k)]
      simpa using hk (b k - c k) hbk le_rfl t

end Floer.Trajectory

end SymplecticGeometry

end
