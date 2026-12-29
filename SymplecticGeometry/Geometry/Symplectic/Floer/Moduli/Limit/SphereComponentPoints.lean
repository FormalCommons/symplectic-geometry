/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentTrees
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Uniform

/-!
# The points of the sphere components that correspond to points of their limit spheres

Let `L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x v g` be the limit of
the sphere components `v k` of Floer trajectories `x k`, read through diffeomorphisms `g k` of the
Riemann sphere. Call a point `w : ℂ` *regular* for `L` if it is a bubbling point of neither chart:
`equivRealProdCLM w ∉ L.affine.bubblingZ`, and, if `w ≠ 0`,
`equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ`. These are the bubbling points that carry mass and
trees of spheres; a point of `L.affine.Z` or `L.atInfty.Z` outside them may still be regular,
since the other chart covers it. A regular `w` names the point `g k w` of the component `v k`.
This file shows that the maps of the components at these points converge to the limit sphere
`L.w₀`:

* locally uniformly on the set of regular points, through `e`
  (`SphereBubbleTreeLimit.tendstoLocallyUniformlyOn_sphereMap_coe`), and so uniformly on each of
  its compact subsets (`TendstoLocallyUniformlyOn.tendstoUniformlyOn`);
* along points `y k → w` of the Riemann sphere, for a regular `w` and an inducing `e`
  (`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_coe_of_notMem`).

For the limits of all the sphere components of a sequence of trajectories at once
(`SymplecticGeometry.Floer.Trajectory.SphereComponentLimits`, such as the field `spheres` of a
`SymplecticGeometry.Floer.BubblingLimit.ChainLimit`), the points `g ν a q` of the components
`f ν a` are moreover pairwise distinct (`SphereComponentLimits.prodMk_val_f_g_inj`), and the
point `g ν a w` of a `w : ℂ` is never the node of `f ν a` toward its parent
(`SphereComponentLimits.g_coe_ne_flagPoint_parentDart`), which is `g ν a ∞`; the point
`g ν a (invChart.symm w)` of the chart at `∞` is that node exactly when `w = 0`
(`SphereComponentLimits.g_invChart_symm_ne_flagPoint_parentDart_iff`). These hold for every
`ν`, not only eventually; so points `g ν a (p ν)` and `g ν a' (q ν)` whose arguments tend to
distinct points of the Riemann sphere, or that lie on distinct components, are eventually
distinct (`SphereComponentLimits.eventually_prodMk_val_f_g_ne_of_tendsto`). With the results
above, applied to the limit `L a` of each component, they give the root level of the points of
the sequence that correspond to points of the limits of its sphere components; the limit sphere
`(L a).w₀` is the root sphere of the tree of `L a`
(`SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sphere_root`).

The special points of a component are its nodes toward its parent and toward its children
(`TrajectoryDomain.mem_marking_specialPoints_iff`), so points `g ν a (p ν)` that are eventually
neither are eventually not special points
(`SphereComponentLimits.eventually_g_notMem_specialPoints`). Read through `g ν a`, the node toward
a child tends to `∞`, to a point of `ℂ`, or to a bubbling point of one of the two charts of `L a`,
by the place of the child in the tree of `L a` (`SphereBubbleTreeLimit.IsChildPlacement`). So for a
regular `w : ℂ` that is not the limit of the nodes of a child placed at the root level, the point
`g ν a w` is eventually not a special point of `f ν a`
(`SphereComponentLimits.eventually_g_coe_notMem_specialPoints`).

## Main results

* `Floer.Trajectory.SphereBubbleTreeLimit.tendstoLocallyUniformlyOn_sphereMap_coe`:
  the locally uniform convergence on the regular points.
* `Floer.Trajectory.SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_coe_of_notMem`:
  the convergence along moving points.
* `SymplecticGeometry.Floer.Trajectory.SphereComponentLimits.prodMk_val_f_g_inj`,
  `SymplecticGeometry.Floer.Trajectory.SphereComponentLimits.g_coe_ne_flagPoint_parentDart` and
  `SphereComponentLimits.g_invChart_symm_ne_flagPoint_parentDart_iff`: the points are distinct,
  and which of them are the nodes toward the parents.
* `SphereComponentLimits.eventually_prodMk_val_f_g_ne_of_tendsto`: points of the components
  that tend to distinct points of the Riemann sphere, or that lie on distinct components, are
  eventually distinct.
* `SphereComponentLimits.eventually_g_notMem_specialPoints`: points of a component that are
  eventually neither the node toward its parent nor a node toward a child are eventually not
  special points.
* `SphereComponentLimits.eventually_g_coe_notMem_specialPoints`: the regular points of the root
  level, other than the limits of the nodes of children placed there, are eventually not special
  points of the components.

## Proof

In the closed disc of radius `ρ` of a chart, its points of `Z` are those of `bubblingZ`
(`ChartBubbleTreeLimit.equivRealProdCLM_mem_bubblingZ_iff_of_norm_le`). So a regular `w` with
`‖w‖ ≤ L.r` is a point of the disc of radius `2` of the affine chart that is not in
`L.affine.Z`. Otherwise `w ≠ 0` and `‖w⁻¹‖ < L.r⁻¹ < 2`, and `w = invChart.symm w⁻¹` is the
image of a point of the disc of radius `2` of the chart at `∞` that is not in `L.atInfty.Z`
(`SphereBubbleTreeLimit.notMem_affine_Z_or_notMem_atInfty_Z`). So the results come from the
convergence in the two charts:
`SphereBubbleTreeLimit.tendstoLocallyUniformlyOn_image_union` and the moving-point lemmas
`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_coe` and
`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_invChart_symm`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the Möbius transformations attached to the components of a limit stable map.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Complex Filter Function Metric OnePoint Set Topology TauCeti NodalGluing
open scoped Manifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] {σ : JHSimplex ω n}

namespace SphereBubbleTreeLimit

variable {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {δ η : ℝ} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}
  {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
  (L : SphereBubbleTreeLimit e δ η x v g)

/-- **The maps of the components converge locally uniformly at the regular points.** For a
sphere limit `L`, the maps `w ↦ e ((x k).sphereMap (v k).property (g k w))` on `ℂ` converge to
`w ↦ e (L.w₀ w)` locally uniformly on the set of the points `w` that are bubbling points of
neither chart: `equivRealProdCLM w ∉ L.affine.bubblingZ`, and
`equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ` if `w ≠ 0`. -/
theorem tendstoLocallyUniformlyOn_sphereMap_coe :
    TendstoLocallyUniformlyOn (fun k (w : ℂ) ↦ e ((x k).sphereMap (v k).property (g k w)))
      (fun w ↦ e (L.w₀ w)) atTop
      {w | equivRealProdCLM w ∉ L.affine.bubblingZ ∧
        (w ≠ 0 → equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ)} := by
  refine L.tendstoLocallyUniformlyOn_image_union.comp _ (fun w ⟨hw, hw'⟩ ↦ ?_)
    continuous_coe.continuousOn
  rcases L.notMem_affine_Z_or_notMem_atInfty_Z hw hw' with ⟨hr, hZ⟩ | ⟨hw0, hr, hZ⟩
  · refine Or.inl ⟨equivRealProdCLM w, ⟨?_, hZ⟩, ?_⟩
    · rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply, mem_ball_zero_iff]
    · simp only [ContinuousLinearEquiv.symm_apply_apply]
  · refine Or.inr ⟨equivRealProdCLM w⁻¹, ⟨?_, hZ⟩, ?_⟩
    · rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply, mem_ball_zero_iff]
    · simp only [ContinuousLinearEquiv.symm_apply_apply]
      exact invChart_symm_inv hw0

/-- **The maps of the components along moving points tending to a regular point.** For a sphere
limit `L` with an inducing `e`, and a point `w : ℂ` that is a bubbling point of neither chart
(`equivRealProdCLM w ∉ L.affine.bubblingZ`, and `equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ` if
`w ≠ 0`), if points `y k` of the Riemann sphere tend to `w`, then the values of the maps of the
components `v k` at `g k (y k)` tend to `L.w₀ w`. -/
theorem tendsto_sphereMap_of_tendsto_coe_of_notMem (he : IsInducing e) {y : ℕ → OnePoint ℂ}
    {w : ℂ} (hy : Tendsto y atTop (𝓝 (w : OnePoint ℂ)))
    (hw : equivRealProdCLM w ∉ L.affine.bubblingZ)
    (hw' : w ≠ 0 → equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ) :
    Tendsto (fun k ↦ (x k).sphereMap (v k).property (g k (y k))) atTop
      (𝓝 (L.w₀ (w : OnePoint ℂ))) := by
  rcases L.notMem_affine_Z_or_notMem_atInfty_Z hw hw' with ⟨hr, hZ⟩ | ⟨hw0, hr, hZ⟩
  · exact L.tendsto_sphereMap_of_tendsto_coe he hy hr hZ
  · rw [← invChart_symm_inv hw0] at hy ⊢
    exact L.tendsto_sphereMap_of_tendsto_invChart_symm he hy hr hZ

end SphereBubbleTreeLimit

namespace SphereComponentLimits

variable {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {e : M → F} {δ : ℝ}
  {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {c : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
  {τ : ℕ → Fin N → ℝ} (S : SphereComponentLimits e δ y c τ)

/-- **The points of the components named by the reparametrizations are distinct.** The point
`S.g ν a q` of the component `S.f ν a` of the domain of `y ν` is the point `S.g ν a' q'` of the
component `S.f ν a'` exactly when `a = a'` and `q = q'`. -/
theorem prodMk_val_f_g_inj (ν : ℕ) {a a' : Fin S.k} {q q' : OnePoint ℂ} :
    ((S.f ν a : (y ν).domain.V), S.g ν a q) = ((S.f ν a' : (y ν).domain.V), S.g ν a' q') ↔
      a = a' ∧ q = q' := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hq⟩ ↦ ha ▸ hq ▸ rfl⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain rfl := (S.f ν).injective (Subtype.ext h₁)
  exact ⟨rfl, (S.g ν a).injective h₂⟩

/-- **Points of the components with distinct limits are eventually distinct.** Let `p ν` and
`q ν` be points of the Riemann sphere that tend to `P` and `Q`. If the components `a` and `a'`
differ, or if `P ≠ Q`, then eventually the point `S.g ν a (p ν)` of the component `S.f ν a`
differs from the point `S.g ν a' (q ν)` of the component `S.f ν a'`
(`SphereComponentLimits.prodMk_val_f_g_inj`). -/
theorem eventually_prodMk_val_f_g_ne_of_tendsto {a a' : Fin S.k} {p q : ℕ → OnePoint ℂ}
    {P Q : OnePoint ℂ} (hp : Tendsto p atTop (𝓝 P)) (hq : Tendsto q atTop (𝓝 Q))
    (h : a ≠ a' ∨ P ≠ Q) :
    ∀ᶠ ν in atTop, ((S.f ν a : (y ν).domain.V), S.g ν a (p ν)) ≠
      ((S.f ν a' : (y ν).domain.V), S.g ν a' (q ν)) := by
  rcases h with h | h
  · exact .of_forall fun ν e ↦ h ((S.prodMk_val_f_g_inj ν).1 e).1
  · filter_upwards [(hp.prodMk_nhds hq).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h)] with ν hν e
    exact hν ((S.prodMk_val_f_g_inj ν).1 e).2

/-- **The points of the components named by points of `ℂ` are not the nodes toward the
parents.** For `w : ℂ`, the point `S.g ν a w` of the component `S.f ν a` differs from the point
of that component at its node toward its parent, which is `S.g ν a ∞` (`g_apply_infty`). -/
theorem g_coe_ne_flagPoint_parentDart (ν : ℕ) (a : Fin S.k) (w : ℂ) :
    S.g ν a w ≠ (flagPoint (y ν).domain.data ((y ν).domain.parentDart (S.f ν a))).2 := by
  rw [← S.g_apply_infty]
  exact (S.g ν a).injective.ne (coe_ne_infty w)

/-- **The points of the components named in the chart at `∞` that are not the nodes toward the
parents.** For `w : ℂ`, the point `S.g ν a (invChart.symm w)` of the component `S.f ν a` differs
from the point of that component at its node toward its parent, `S.g ν a ∞`, exactly when
`w ≠ 0`. -/
theorem g_invChart_symm_ne_flagPoint_parentDart_iff (ν : ℕ) (a : Fin S.k) {w : ℂ} :
    S.g ν a (invChart.symm w) ≠
        (flagPoint (y ν).domain.data ((y ν).domain.parentDart (S.f ν a))).2 ↔ w ≠ 0 := by
  rw [← S.g_apply_infty]
  refine ⟨fun h hw ↦ h (by rw [hw, invChart_symm_zero]), fun hw h ↦ ?_⟩
  rw [invChart_symm_of_ne_zero hw] at h
  exact coe_ne_infty _ ((S.g ν a).injective h)

/-- **A criterion for points of a component not to be special points.** Let `p ν` be points of the
Riemann sphere. Suppose that eventually `S.g ν a (p ν)` is not the node of the component `S.f ν a`
toward its parent, and that for every child `b` of `a`, eventually the node of `S.f ν a` toward
`S.f ν b`, read through `S.g ν a`, is not `p ν`. Then eventually `S.g ν a (p ν)` is not a special
point of `S.f ν a`. -/
theorem eventually_g_notMem_specialPoints {a : Fin S.k} {p : ℕ → OnePoint ℂ}
    (hpar : ∀ᶠ ν in atTop,
      S.g ν a (p ν) ≠ (flagPoint (y ν).domain.data ((y ν).domain.parentDart (S.f ν a))).2)
    (hch : ∀ b : {b // S.p b = Option.some a}, ∀ᶠ ν in atTop,
      (S.g ν a).symm ((y ν).domain.flagPointToward (S.f ν a) (S.f ν b.val)) ≠ p ν) :
    ∀ᶠ ν in atTop, S.g ν a (p ν) ∉ (y ν).domain.marking.specialPoints (S.f ν a) := by
  filter_upwards [hpar, eventually_all.2 hch] with ν hp hν hmem
  rcases (y ν).domain.mem_marking_specialPoints_iff.1 hmem with h | ⟨v, hv, h⟩
  · exact hp h
  · obtain ⟨b, rfl⟩ := (S.f ν).surjective v
    rw [S.parent_eq] at hv
    refine hν ⟨b, Option.map_injective (S.f ν).injective hv⟩ ?_
    rw [← h, Diffeomorph.symm_apply_apply]

/-- **The points of the root level are eventually not special points.** Let `w : ℂ` be a bubbling
point of neither chart of the limit `S.L a` of the component `a`
(`equivRealProdCLM w ∉ (S.L a).affine.bubblingZ`, and
`equivRealProdCLM w⁻¹ ∉ (S.L a).atInfty.bubblingZ` if `w ≠ 0`), and suppose that no child `b` of
`a` has its place in the tree `S.S a` by the second case of `BubbleLevelTree.IsChildPlace` with
the limit `w`: that is, it is never the case that no child of the root of `S.S a` is found at `w`,
the nodes of `b` on `S.f ν a`, read through `S.g ν a`, tend to `w`, and the value at `∞` of the
limit of `b` is that of the root sphere of `S.S a` at `w`. Then eventually the point `S.g ν a w`
is not a special point of the component `S.f ν a`: it is neither its node toward its parent nor
one toward a child. -/
theorem eventually_g_coe_notMem_specialPoints {a : Fin S.k} {w : ℂ}
    (hw : equivRealProdCLM w ∉ (S.L a).affine.bubblingZ)
    (hw' : w ≠ 0 → equivRealProdCLM w⁻¹ ∉ (S.L a).atInfty.bubblingZ)
    (hne : ∀ b : {b // S.p b = Option.some a},
      ¬ ((∀ c, (S.S a).parent c = Option.some (S.S a).root →
          (S.S a).w c ≠ equivRealProdCLM w) ∧
        Tendsto (fun ν ↦ (S.g ν a).symm ((y ν).domain.flagPointToward (S.f ν a) (S.f ν b.val)))
          atTop (𝓝 (w : OnePoint ℂ)) ∧
        (S.L b.val).w₀ ∞ = S.u a (S.S a).root w)) :
    ∀ᶠ ν in atTop, S.g ν a w ∉ (y ν).domain.marking.specialPoints (S.f ν a) := by
  -- The node toward each child, read through `S.g ν a`, tends to a point other than `w`.
  have hlim (b : {b // S.p b = Option.some a}) : ∃ l : OnePoint ℂ, l ≠ w ∧
      Tendsto (fun ν ↦ (S.g ν a).symm ((y ν).domain.flagPointToward (S.f ν a) (S.f ν b.val)))
        atTop (𝓝 l) := by
    obtain ⟨_, _, _, _, -, -, hC⟩ :=
      SphereBubbleTreeLimit.isChildPlacement_iff.1 (S.isChildPlacement a)
    rcases BubbleLevelTree.isChildPlace_iff.1 (hC b) with
      h | ⟨q, hqT, hq, hv⟩ | ⟨z, hz, -⟩ | ⟨z, hz, -, -⟩
    · exact ⟨∞, infty_ne_coe w, h⟩
    · refine ⟨q, fun e ↦ hne b ?_, hq⟩
      obtain rfl := coe_injective e
      exact ⟨hqT, hq, hv⟩
    · refine ⟨_, fun e ↦ hw ?_, hz⟩
      rw [← coe_injective e, ContinuousLinearEquiv.apply_symm_apply]
      exact z.property
    · refine ⟨_, fun e ↦ ?_, hz⟩
      by_cases h0 : equivRealProdCLM.symm z.val = 0
      · rw [h0, invChart_symm_zero] at e
        exact infty_ne_coe w e
      · rw [invChart_symm_of_ne_zero h0] at e
        obtain rfl := coe_injective e
        refine hw' (inv_ne_zero h0) ?_
        rw [inv_inv, ContinuousLinearEquiv.apply_symm_apply]
        exact z.property
  refine S.eventually_g_notMem_specialPoints (p := fun _ ↦ (w : OnePoint ℂ))
    (.of_forall fun ν ↦ S.g_coe_ne_flagPoint_parentDart ν a w) fun b ↦ ?_
  obtain ⟨l, hl, h⟩ := hlim b
  exact h.eventually_ne hl

end SphereComponentLimits

end SymplecticGeometry.Floer.Trajectory

end
