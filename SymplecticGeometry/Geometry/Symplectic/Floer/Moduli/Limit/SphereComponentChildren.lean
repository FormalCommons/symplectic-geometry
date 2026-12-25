/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingPointChildren
import SymplecticGeometry.Topology.Sequences

/-!
# The children of a sphere component, sorted by the levels and necks of the tree of its limit

Let `L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x a g` be the limit of
sphere components `a ν` of Floer trajectories `x ν`, read through diffeomorphisms `g ν` of the
Riemann sphere, and `T : SymplecticGeometry.Floer.BubbleLevelTree 0`, with spheres `u`, a tree of
`L` with root sphere `L.w₀` that carries, at each bubbling point `z` of the affine chart with
`|z| < L.r` and at each bubbling point `z` of the chart at `∞` with `|z| < L.r⁻¹`, a tree of
spheres embedded in it, as
`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`
(`SphereBubbleTree/Graft.lean`) gives.

For a finite family of children `b k ν` of `a ν`, whose values at their node toward `a ν`
converge, this file finds one subsequence along which each child falls in exactly one of these
places of `T`:

* its point on `a ν` tends to `∞`, the node of `a ν` toward its parent;
* its point tends to a point `q` of `ℂ` at which no tree of `T` is grafted, and the limit of its
  values is the value of the root sphere of `T` at `q`;
* its point tends to a bubbling point of the affine chart, and the child is placed in a level or
  a neck of the tree grafted there, as
  `exists_pos_forall_exists_strictMono_level_of_mem_affine_Z`
  (`BubblingPointChildren.lean`) says;
* its point tends to a bubbling point of the chart at `∞`, and the child is placed as
  `exists_pos_forall_exists_strictMono_level_of_mem_atInfty_Z`
  says.

## Proof

The Riemann sphere is compact, so along any subsequence the points of the finitely many children
converge after a further one, and `extraction_forall_of_forall_tendsto`
(`SymplecticGeometry/Topology/Sequences.lean`) reduces the statement to the children whose points
tend to one point `q` along a subsequence `ψ`, since each case persists along further
subsequences. Every point `q` is `∞`, a bubbling point of one of the two charts in its disc, or a
point of `ℂ` off these (`SphereBubbleTreeLimit.eq_infty_or_exists_mem_Z_or_tendsto_sphereMap`): a
finite point `w` with `|w| ≤ L.r` is read in the affine chart, where no bubbling point lies on the
circle of radius `L.r`, and one with `|w| > L.r` in the chart at `∞`, where `|w⁻¹| < L.r⁻¹`. Off
the bubbling points, the values of `a ν` converge to `L.w₀`
(`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_coe` and
`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_invChart_symm`, `MovingPoint.lean`). At a
bubbling point, the theorems of `BubblingPointChildren.lean` are applied to the limit and the tree
read along `ψ` (`SphereBubbleTreeLimit.compStrictMono`,
`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`), whose readings at a level are those of
the tree at the steps of `ψ`.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `SphereBubbleTreeLimit.eq_infty_or_exists_mem_Z_or_tendsto_sphereMap`:
  every point of the Riemann sphere is `∞`, a bubbling point of one of the two charts in its disc,
  or a point at which the reparametrized components converge to the limit sphere along moving
  points;
* `exists_pos_forall_exists_strictMono_comp_level_of_mem_affine_Z` and
  `exists_pos_forall_exists_strictMono_comp_level_of_mem_atInfty_Z`:
  the theorems of `BubblingPointChildren.lean` for children whose points, given in the Riemann
  sphere, tend to the bubbling point only along a subsequence;
* `exists_pos_forall_exists_strictMono_level_of_bubbleLevelTree`:
  along one subsequence, each child of a finite family is in one of the four cases above.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function Metric OnePoint Set Topology TauCeti NodalGluing
open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot)
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (σ : JHSimplex ω n)
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
variable {σ} in
/-- **The points of the Riemann sphere, sorted by the bubbling points of a sphere component's
limit.** Let `L` be a `SphereBubbleTreeLimit` of the components `v ν` read through `g ν`, with
an inducing `e`, such that `0` is not a bubbling point of the chart at `∞`. Every point `q` of the
Riemann sphere is `∞`, or a bubbling point `z` of the affine chart with `|z| < L.r`, or the point
of a bubbling point `z` of the chart at `∞` with `|z| < L.r⁻¹`, or a point `w` of `ℂ` that is
neither of these, at which the values of the components, at points `g ν (y ν)` with `y ν → w`,
tend to the value of the limit sphere `L.w₀` at `w`. -/
theorem SphereBubbleTreeLimit.eq_infty_or_exists_mem_Z_or_tendsto_sphereMap
    {γx' : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
    {γy' : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β' : ∀ k, CylinderClass (periodicSolutionLoop (γy' k)) (periodicSolutionLoop (γx' k))}
    {e : M → F} {δ η : ℝ} {x : ∀ k, Trajectory σ (γx' k) (γy' k) (β' k)}
    {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (L : SphereBubbleTreeLimit e δ η x v g) (he : IsInducing e) (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z)
    (q : OnePoint ℂ) :
    q = ∞ ∨
      (∃ z, (z ∈ L.affine.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r) ∧
        q = (equivRealProdCLM.symm z : OnePoint ℂ)) ∨
      (∃ z, (z ∈ L.atInfty.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r⁻¹) ∧
        q = invChart.symm (equivRealProdCLM.symm z)) ∨
      ∃ w : ℂ, q = w ∧
        (∀ z ∈ L.affine.Z, ‖equivRealProdCLM.symm z‖ < L.r → z ≠ equivRealProdCLM w) ∧
        (∀ z ∈ L.atInfty.Z, ‖equivRealProdCLM.symm z‖ < L.r⁻¹ →
          equivRealProdCLM (equivRealProdCLM.symm z)⁻¹ ≠ equivRealProdCLM w) ∧
        ∀ ⦃y : ℕ → OnePoint ℂ⦄, Tendsto y atTop (𝓝 (w : OnePoint ℂ)) →
          Tendsto (fun k ↦ (x k).sphereMap (v k).property (g k (y k))) atTop (𝓝 (L.w₀ w)) := by
  rcases eq_or_ne q ∞ with hq | hq
  · exact .inl hq
  obtain ⟨w, rfl⟩ := ne_infty_iff_exists.1 hq
  have hr := L.one_lt_r
  have hr' : L.r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hB0 {z} (hz : z ∈ L.atInfty.Z) : equivRealProdCLM.symm z ≠ 0 := fun h ↦ hL <| by
    simpa [show z = 0 from equivRealProdCLM.symm.injective (by simpa using h)] using hz
  by_cases hwA : equivRealProdCLM w ∈ L.affine.Z ∧ ‖w‖ < L.r
  · refine .inr (.inl ⟨_, ?_, by rw [ContinuousLinearEquiv.symm_apply_apply]⟩)
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  by_cases hwr : ‖w‖ ≤ L.r
  · -- Off the bubbling points of the affine chart, none of which lies on the circle `|w| = L.r`.
    have hwZ : equivRealProdCLM w ∉ L.affine.Z := fun h ↦ hwA ⟨h, hwr.lt_of_ne <| by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using L.affine.norm_ne _ h⟩
    refine .inr (.inr (.inr ⟨w, rfl, fun z hz _ h ↦ hwZ (h ▸ hz), fun z hz hzr h ↦ ?_,
      fun y hy ↦ L.tendsto_sphereMap_of_tendsto_coe he hy (by linarith [L.r_lt_two]) hwZ⟩))
    have h' : (equivRealProdCLM.symm z)⁻¹ = w := equivRealProdCLM.injective h
    have : L.r < ‖w‖ := by
      rw [← h', norm_inv]
      exact (lt_inv_comm₀ (norm_pos_iff.2 (hB0 hz)) (by linarith)).1 hzr
    linarith
  -- Beyond the circle `|w| = L.r`, the point `w⁻¹` of the chart at `∞` lies in its disc.
  rw [not_le] at hwr
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hwr
    linarith
  have hwi : invChart.symm w⁻¹ = (w : OnePoint ℂ) := by
    rw [invChart_symm_of_ne_zero (inv_ne_zero hw0), inv_inv]
  have hwn : ‖w⁻¹‖ < L.r⁻¹ := by
    rw [norm_inv]
    exact inv_strictAnti₀ (by linarith) hwr
  by_cases hwB : equivRealProdCLM w⁻¹ ∈ L.atInfty.Z
  · exact .inr (.inr (.inl ⟨_, ⟨hwB, by rwa [ContinuousLinearEquiv.symm_apply_apply]⟩,
      by rw [ContinuousLinearEquiv.symm_apply_apply, hwi]⟩))
  refine .inr (.inr (.inr ⟨w, rfl, fun z _ hzr h ↦ ?_, fun z hz _ h ↦ hwB ?_, fun y hy ↦ ?_⟩))
  · rw [h, ContinuousLinearEquiv.symm_apply_apply] at hzr
    linarith
  · have h' : (equivRealProdCLM.symm z)⁻¹ = w := equivRealProdCLM.injective h
    rw [← h', inv_inv, ContinuousLinearEquiv.apply_symm_apply]
    exact hz
  · have h := L.tendsto_sphereMap_of_tendsto_invChart_symm he (hwi.symm ▸ hy) (by linarith) hwB
    rwa [hwi] at h

/-- **The children at a bubbling point of the affine chart, along any subsequence.** This is
`exists_pos_forall_exists_strictMono_level_of_mem_affine_Z` for children whose points `y k ν` on
`a ν` are given in the Riemann sphere and are only known to tend to the bubbling point `z` along
a subsequence `ψ`: there is a further subsequence `ψ'` along which every such child is placed, in
the levels and necks of `S` and of `T`, as there, its points being read in the affine chart. -/
theorem exists_pos_forall_exists_strictMono_comp_level_of_mem_affine_Z {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type*⦄ [Countable κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν)) →
      ∀ ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g ν)) →
      ∀ ⦃g' : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ k ν, g' k ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (b k ν))).2) →
      ∀ ⦃v : κ → M⦄, (∀ k, Tendsto (fun ν ↦ (x ν).sphereMap (b k ν).property (g' k ν ∞)) atTop
        (𝓝 (v k))) →
      ∀ ⦃δ η : ℝ⦄ (L : SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy)
        (β := fun _ ↦ β) e δ η x a g), η < δ₀ L.b₀ →
      ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.affine.Z → ‖equivRealProdCLM.symm z‖ < L.r →
      ∀ (T : BubbleLevelTree 0) ⦃u : T.ι → OnePoint ℂ → M⦄, u T.root = L.w₀ →
      ∀ (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y)))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.affine.m z)),
      S.IsBalanced η → S.IsAttached S.sphere → S.sphere S.root ∞ = L.w₀ (equivRealProdCLM.symm z) →
      ∀ ⦃f : S.ι → T.ι⦄, (∀ j ≠ S.root, T.w (f j) = S.w j) →
      (∀ i j, S.parent j = Option.some i → T.parent (f j) = Option.some (f i)) →
      (∀ j, u (f j) = S.sphere j) →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∀ k,
        Tendsto (fun n ↦ y k (ψ n)) atTop (𝓝 (equivRealProdCLM.symm z : OnePoint ℂ)) →
        (∃ i, ∃ q ∉ S.Z i, Tendsto (fun n ↦ S.levelCoord i ((ψ ∘ ψ') n)
            (equivRealProdCLM (affineChart (y k ((ψ ∘ ψ') n))))) atTop (𝓝 q) ∧
          v k = u (f i) (equivRealProdCLM.symm q)) ∨
        (Tendsto (fun n ↦ S.s S.root ((ψ ∘ ψ') n) +
            S.ε S.root ((ψ ∘ ψ') n) • S.s' S.root ((ψ ∘ ψ') n)) atTop (𝓝 z) ∧
          Tendsto (fun n ↦ ‖S.levelCoord S.root ((ψ ∘ ψ') n)
            (equivRealProdCLM (affineChart (y k ((ψ ∘ ψ') n))))‖) atTop atTop ∧
          v k = u T.root (equivRealProdCLM.symm z) ∧ v k = u (f S.root) ∞) ∨
        ∃ i j, S.parent j = Option.some i ∧ T.parent (f j) = Option.some (f i) ∧
          T.w (f j) = S.w j ∧
          Tendsto (fun n ↦ S.levelCoord i ((ψ ∘ ψ') n)
            (equivRealProdCLM (affineChart (y k ((ψ ∘ ψ') n))))) atTop (𝓝 (S.w j)) ∧
          Tendsto (fun n ↦ S.s' j ((ψ ∘ ψ') n)) atTop (𝓝 (S.w j)) ∧
          Tendsto (fun n ↦ ‖S.levelCoord j ((ψ ∘ ψ') n)
            (equivRealProdCLM (affineChart (y k ((ψ ∘ ψ') n))))‖) atTop atTop ∧
          v k = u (f i) (equivRealProdCLM.symm (S.w j)) ∧ v k = u (f j) ∞ := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_pos_forall_exists_strictMono_level_of_mem_affine_Z σ (γx := γx)
    (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hab g hg g' hg' v hv δ η L hη z hz hzr T u hu S hSb hSa hSr f
    hfw hfp hfu y hy ψ hψ ↦ ?_⟩
  have hP := IsConvergentRoot.comp_strictMono (c₀ := z) hψ
  -- The children whose points tend to `z` along `ψ`, and their points in the affine chart.
  let κ' := {k // Tendsto (fun n ↦ y k (ψ n)) atTop (𝓝 (equivRealProdCLM.symm z : OnePoint ℂ))}
  have hyz (k : κ') :
      Tendsto (fun n ↦ equivRealProdCLM (affineChart (y k.val (ψ n)))) atTop (𝓝 z) := by
    have h := (equivRealProdCLM.continuous.tendsto _).comp
      ((affineChart.continuousAt (x := (equivRealProdCLM.symm z : OnePoint ℂ))
        (by simp [affineChart_source])).tendsto.comp k.property)
    simpa only [Function.comp_def, affineChart_coe, ContinuousLinearEquiv.apply_symm_apply]
      using h
  have hy' (k : κ') : ∀ᶠ ν in atTop, g (ψ ν) (equivRealProdCLM.symm
      (equivRealProdCLM (affineChart (y k.val (ψ ν))))) =
      (x (ψ ν)).domain.flagPointToward (a (ψ ν)) (b k.val (ψ ν)) := by
    filter_upwards [hψ.tendsto_atTop.eventually (hy k.val),
      k.property.eventually_ne (coe_ne_infty _)] with ν hν hne
    rw [ContinuousLinearEquiv.symm_apply_apply, coe_affineChart_of_ne_infty hne, hν]
  -- The theorem along `ψ`, for the limit and the tree read along `ψ`.
  obtain ⟨ψ', hψ', H⟩ := h (x := fun ν ↦ x (ψ ν)) (a := fun ν ↦ a (ψ ν)) (κ := κ')
    (b := fun k ν ↦ b k.val (ψ ν)) (fun k ν ↦ hab k.val _) (fun ν ↦ hg _)
    (g' := fun k ν ↦ g' k.val (ψ ν)) (fun k ν ↦ hg' k.val _) (v := fun k ↦ v k.val)
    (fun k ↦ (hv k.val).comp hψ.tendsto_atTop) (L.compStrictMono hψ) hη hz hzr T hu
    (S.compStrictMono hψ hP) ((S.isBalanced_compStrictMono_iff hψ hP).2 hSb)
    ((S.isAttached_compStrictMono_iff hψ hP).2 hSa) hSr hfw hfp hfu hyz hy'
  refine ⟨ψ', hψ', fun k hk ↦ ?_⟩
  have H := H ⟨k, hk⟩
  -- The readings at the levels of the tree read along `ψ` are those of `S` at the steps of `ψ`.
  simp only [SmoothTwoForm.BubbleTreeLevels.levelCoord_def] at H ⊢
  exact H

/-- **The children at a bubbling point of the chart at `∞`, along any subsequence.** This is
`exists_pos_forall_exists_strictMono_level_of_mem_atInfty_Z` for children whose points `y k ν` on
`a ν` are given in the Riemann sphere and are only known to tend to the point of the bubbling
point `z` along a subsequence `ψ`: there is a further subsequence `ψ'` along which every such
child is placed, in the levels and necks of `S` and of `T`, as there, its points being read in
the chart at `∞`, and in the affine chart in the root neck. -/
theorem exists_pos_forall_exists_strictMono_comp_level_of_mem_atInfty_Z {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type*⦄ [Countable κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν)) →
      ∀ ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g ν)) →
      ∀ ⦃g' : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ k ν, g' k ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (b k ν))).2) →
      ∀ ⦃v : κ → M⦄, (∀ k, Tendsto (fun ν ↦ (x ν).sphereMap (b k ν).property (g' k ν ∞)) atTop
        (𝓝 (v k))) →
      ∀ ⦃δ η : ℝ⦄ (L : SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy)
        (β := fun _ ↦ β) e δ η x a g), η < δ₀ L.b₀ →
      ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.atInfty.Z → equivRealProdCLM.symm z ≠ 0 →
      ‖equivRealProdCLM.symm z‖ < L.r⁻¹ →
      ∀ (T : BubbleLevelTree 0) ⦃u : T.ι → OnePoint ℂ → M⦄, u T.root = L.w₀ →
      ∀ (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property
            (g ν (invChart.symm (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.atInfty.m z)),
      S.IsBalanced η → S.IsAttached S.sphere →
      S.sphere S.root ∞ = L.w₀ (invChart.symm (equivRealProdCLM.symm z)) →
      ∀ ⦃f : S.ι → T.ι⦄, T.w (f S.root) = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹ →
      (∀ j ≠ S.root, T.w (f j) = S.w j) →
      (∀ i j, S.parent j = Option.some i → T.parent (f j) = Option.some (f i)) →
      (∀ j, u (f j) = S.sphere j) →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∀ k,
        Tendsto (fun n ↦ y k (ψ n)) atTop (𝓝 (invChart.symm (equivRealProdCLM.symm z))) →
        (∃ i, ∃ q ∉ S.Z i, Tendsto (fun n ↦ S.levelCoord i ((ψ ∘ ψ') n)
            (equivRealProdCLM (invChart (y k ((ψ ∘ ψ') n))))) atTop (𝓝 q) ∧
          v k = u (f i) (equivRealProdCLM.symm q)) ∨
        (Tendsto (fun n ↦ equivRealProdCLM (equivRealProdCLM.symm
            (S.s S.root ((ψ ∘ ψ') n) + S.ε S.root ((ψ ∘ ψ') n) • S.s' S.root ((ψ ∘ ψ') n)))⁻¹)
            atTop (𝓝 (T.w (f S.root))) ∧
          Tendsto (fun n ↦ equivRealProdCLM (affineChart (y k ((ψ ∘ ψ') n)))) atTop
            (𝓝 (T.w (f S.root))) ∧
          Tendsto (fun n ↦ ‖S.levelCoord S.root ((ψ ∘ ψ') n)
            (equivRealProdCLM (invChart (y k ((ψ ∘ ψ') n))))‖) atTop atTop ∧
          v k = u T.root (invChart.symm (equivRealProdCLM.symm z)) ∧ v k = u (f S.root) ∞) ∨
        ∃ i j, S.parent j = Option.some i ∧ T.parent (f j) = Option.some (f i) ∧
          T.w (f j) = S.w j ∧
          Tendsto (fun n ↦ S.levelCoord i ((ψ ∘ ψ') n)
            (equivRealProdCLM (invChart (y k ((ψ ∘ ψ') n))))) atTop (𝓝 (S.w j)) ∧
          Tendsto (fun n ↦ S.s' j ((ψ ∘ ψ') n)) atTop (𝓝 (S.w j)) ∧
          Tendsto (fun n ↦ ‖S.levelCoord j ((ψ ∘ ψ') n)
            (equivRealProdCLM (invChart (y k ((ψ ∘ ψ') n))))‖) atTop atTop ∧
          v k = u (f i) (equivRealProdCLM.symm (S.w j)) ∧ v k = u (f j) ∞ := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_pos_forall_exists_strictMono_level_of_mem_atInfty_Z σ (γx := γx)
    (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hab g hg g' hg' v hv δ η L hη z hz hz₀ hzr T u hu S hSb hSa hSr
    f hfr hfw hfp hfu y hy ψ hψ ↦ ?_⟩
  have hP := IsConvergentRoot.comp_strictMono (c₀ := z) hψ
  have hsrc : invChart.symm (equivRealProdCLM.symm z) ∈ (invChart (𝕜 := ℂ)).source :=
    invChart.map_target (by simp [invChart_target])
  -- The children whose points tend to the point of `z` along `ψ`, and their points in the chart
  -- at `∞`.
  let κ' := {k // Tendsto (fun n ↦ y k (ψ n)) atTop (𝓝 (invChart.symm (equivRealProdCLM.symm z)))}
  have hyz (k : κ') :
      Tendsto (fun n ↦ equivRealProdCLM (invChart (y k.val (ψ n)))) atTop (𝓝 z) := by
    have h := (equivRealProdCLM.continuous.tendsto _).comp
      ((invChart.continuousAt hsrc).tendsto.comp k.property)
    simpa only [Function.comp_def, invChart.right_inv (by simp [invChart_target] :
      equivRealProdCLM.symm z ∈ (invChart (𝕜 := ℂ)).target),
      ContinuousLinearEquiv.apply_symm_apply] using h
  have hy' (k : κ') : ∀ᶠ ν in atTop, g (ψ ν) (invChart.symm (equivRealProdCLM.symm
      (equivRealProdCLM (invChart (y k.val (ψ ν)))))) =
      (x (ψ ν)).domain.flagPointToward (a (ψ ν)) (b k.val (ψ ν)) := by
    filter_upwards [hψ.tendsto_atTop.eventually (hy k.val),
      k.property.eventually (invChart.open_source.mem_nhds hsrc)] with ν hν hmem
    rw [ContinuousLinearEquiv.symm_apply_apply, invChart.left_inv hmem, hν]
  -- The theorem along `ψ`, for the limit and the tree read along `ψ`.
  obtain ⟨ψ', hψ', H⟩ := h (x := fun ν ↦ x (ψ ν)) (a := fun ν ↦ a (ψ ν)) (κ := κ')
    (b := fun k ν ↦ b k.val (ψ ν)) (fun k ν ↦ hab k.val _) (fun ν ↦ hg _)
    (g' := fun k ν ↦ g' k.val (ψ ν)) (fun k ν ↦ hg' k.val _) (v := fun k ↦ v k.val)
    (fun k ↦ (hv k.val).comp hψ.tendsto_atTop) (L.compStrictMono hψ) hη hz hz₀ hzr T hu
    (S.compStrictMono hψ hP) ((S.isBalanced_compStrictMono_iff hψ hP).2 hSb)
    ((S.isAttached_compStrictMono_iff hψ hP).2 hSa) hSr hfr hfw hfp hfu hyz hy'
  refine ⟨ψ', hψ', fun k hk ↦ ?_⟩
  have H := H ⟨k, hk⟩
  -- As in the affine chart; the inverse of the reading in the chart at `∞` is the affine one.
  simp only [SmoothTwoForm.BubbleTreeLevels.levelCoord_def,
    ContinuousLinearEquiv.symm_apply_apply, inv_invChart] at H ⊢
  exact H

/-- **The children of a sphere component, sorted by the levels and necks of the tree of its
limit.** Let `σ` be a family of Floer data over the simplex and `e : M → F` an injective `C¹`
map. There is a positive function `δ₀` on the simplex with the following property.

Let `x ν` be trajectories of one type `(σ, γx, γy, β)`, `a ν` a sphere component of each, read
through smooth diffeomorphisms `g ν` of the Riemann sphere, pseudoholomorphic for its complex
structure, and `L` a `SphereBubbleTreeLimit` of these readings with gap `η < δ₀ L.b₀`, such that
`0` is not a bubbling point of the chart at `∞`. Let `T : BubbleLevelTree 0` be a tree with
spheres `u`, the root sphere being `L.w₀`, and for each bubbling point `z` of the affine chart
with `|z| < L.r` let `SA z` be a tree of spheres of the readings at `z`, balanced for `η`,
attached, whose root sphere takes at `∞` the value of `L.w₀` at `z`, with a map `fA z` from its
levels to those of `T` that sends its root to a level found at `z`, keeps the points of the other
levels and the parent relation, and carries its spheres to those of `T`; and let `SB z`, `fB z`
be the same at the bubbling points `z` of the chart at `∞` with `|z| < L.r⁻¹`, the root of
`SB z` being sent to a level found at the point `1 / z` of the affine chart. Such data are
given by `SphereBubbleTreeLimit.exists_bubbleLevelTree`. Let `b k ν`, for `k` in a finite type, be
children of `a ν`, read through `g' k ν` with their node toward `a ν` at `∞`, whose values there
tend to `v k`, and let `y k ν` be the point of `b k ν` on `a ν`, read through `g ν`, eventually.

Then there is one subsequence `φ` along which, for every `k`, one of the following holds:

* `y k` tends to `∞`;
* `y k` tends to a point `q` of `ℂ` at which no level of `T` is grafted on its root, and `v k`
  is the value of the root sphere of `T` at `q`;
* `y k` tends to a bubbling point `z` of the affine chart, and, read in the affine chart, is
  placed in `SA z` and `T` as in the conclusion of
  `exists_pos_forall_exists_strictMono_level_of_mem_affine_Z`;
* `y k` tends to the point of a bubbling point `z` of the chart at `∞`, and, read in that chart,
  is placed in `SB z` and `T` as in the conclusion of
  `exists_pos_forall_exists_strictMono_level_of_mem_atInfty_Z`. -/
theorem exists_pos_forall_exists_strictMono_level_of_bubbleLevelTree {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type*⦄ [Finite κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν)) →
      ∀ ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g ν)) →
      ∀ ⦃g' : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ k ν, g' k ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (b k ν))).2) →
      ∀ ⦃v : κ → M⦄, (∀ k, Tendsto (fun ν ↦ (x ν).sphereMap (b k ν).property (g' k ν ∞)) atTop
        (𝓝 (v k))) →
      ∀ ⦃δ η : ℝ⦄ (L : SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy)
        (β := fun _ ↦ β) e δ η x a g), η < δ₀ L.b₀ → (0 : ℝ × ℝ) ∉ L.atInfty.Z →
      ∀ (T : BubbleLevelTree 0) ⦃u : T.ι → OnePoint ℂ → M⦄, u T.root = L.w₀ →
      ∀ (SA : (z : {z // z ∈ L.affine.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r}) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y)))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val)),
      (∀ z, (SA z).IsBalanced η) → (∀ z, (SA z).IsAttached (SA z).sphere) →
      (∀ z, (SA z).sphere (SA z).root ∞ = L.w₀ (equivRealProdCLM.symm z.val)) →
      ∀ (fA : ∀ z, (SA z).ι → T.ι), (∀ z, T.w (fA z (SA z).root) = z.val) →
      (∀ z, ∀ j ≠ (SA z).root, T.w (fA z j) = (SA z).w j) →
      (∀ z i j, (SA z).parent j = Option.some i → T.parent (fA z j) = Option.some (fA z i)) →
      (∀ z j, u (fA z j) = (SA z).sphere j) →
      ∀ (SB : (z : {z // z ∈ L.atInfty.Z ∧ ‖equivRealProdCLM.symm z‖ < L.r⁻¹}) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property
            (g ν (invChart.symm (equivRealProdCLM.symm y))))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val)),
      (∀ z, (SB z).IsBalanced η) → (∀ z, (SB z).IsAttached (SB z).sphere) →
      (∀ z, (SB z).sphere (SB z).root ∞ = L.w₀ (invChart.symm (equivRealProdCLM.symm z.val))) →
      ∀ (fB : ∀ z, (SB z).ι → T.ι),
      (∀ z, T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹) →
      (∀ z, ∀ j ≠ (SB z).root, T.w (fB z j) = (SB z).w j) →
      (∀ z i j, (SB z).parent j = Option.some i → T.parent (fB z j) = Option.some (fB z i)) →
      (∀ z j, u (fB z j) = (SB z).sphere j) →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
        Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 ∞) ∨
        (∃ q : ℂ, (∀ z, T.w (fA z (SA z).root) ≠ equivRealProdCLM q) ∧
          (∀ z, T.w (fB z (SB z).root) ≠ equivRealProdCLM q) ∧
          Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 (q : OnePoint ℂ)) ∧ v k = u T.root q) ∨
        (∃ z, Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 (equivRealProdCLM.symm z.val : OnePoint ℂ)) ∧
          ((∃ i, ∃ q ∉ (SA z).Z i, Tendsto (fun n ↦ (SA z).levelCoord i (φ n)
              (equivRealProdCLM (affineChart (y k (φ n))))) atTop (𝓝 q) ∧
            v k = u (fA z i) (equivRealProdCLM.symm q)) ∨
          (Tendsto (fun n ↦ (SA z).s (SA z).root (φ n) +
              (SA z).ε (SA z).root (φ n) • (SA z).s' (SA z).root (φ n)) atTop (𝓝 z.val) ∧
            Tendsto (fun n ↦ ‖(SA z).levelCoord (SA z).root (φ n)
              (equivRealProdCLM (affineChart (y k (φ n))))‖) atTop atTop ∧
            v k = u T.root (equivRealProdCLM.symm z.val) ∧ v k = u (fA z (SA z).root) ∞) ∨
          ∃ i j, (SA z).parent j = Option.some i ∧ T.parent (fA z j) = Option.some (fA z i) ∧
            T.w (fA z j) = (SA z).w j ∧
            Tendsto (fun n ↦ (SA z).levelCoord i (φ n)
              (equivRealProdCLM (affineChart (y k (φ n))))) atTop (𝓝 ((SA z).w j)) ∧
            Tendsto (fun n ↦ (SA z).s' j (φ n)) atTop (𝓝 ((SA z).w j)) ∧
            Tendsto (fun n ↦ ‖(SA z).levelCoord j (φ n)
              (equivRealProdCLM (affineChart (y k (φ n))))‖) atTop atTop ∧
            v k = u (fA z i) (equivRealProdCLM.symm ((SA z).w j)) ∧ v k = u (fA z j) ∞)) ∨
        ∃ z, Tendsto (fun n ↦ y k (φ n)) atTop (𝓝 (invChart.symm (equivRealProdCLM.symm z.val))) ∧
          ((∃ i, ∃ q ∉ (SB z).Z i, Tendsto (fun n ↦ (SB z).levelCoord i (φ n)
              (equivRealProdCLM (invChart (y k (φ n))))) atTop (𝓝 q) ∧
            v k = u (fB z i) (equivRealProdCLM.symm q)) ∨
          (Tendsto (fun n ↦ equivRealProdCLM (equivRealProdCLM.symm
              ((SB z).s (SB z).root (φ n) +
                (SB z).ε (SB z).root (φ n) • (SB z).s' (SB z).root (φ n)))⁻¹) atTop
              (𝓝 (T.w (fB z (SB z).root))) ∧
            Tendsto (fun n ↦ equivRealProdCLM (affineChart (y k (φ n)))) atTop
              (𝓝 (T.w (fB z (SB z).root))) ∧
            Tendsto (fun n ↦ ‖(SB z).levelCoord (SB z).root (φ n)
              (equivRealProdCLM (invChart (y k (φ n))))‖) atTop atTop ∧
            v k = u T.root (invChart.symm (equivRealProdCLM.symm z.val)) ∧
            v k = u (fB z (SB z).root) ∞) ∨
          ∃ i j, (SB z).parent j = Option.some i ∧ T.parent (fB z j) = Option.some (fB z i) ∧
            T.w (fB z j) = (SB z).w j ∧
            Tendsto (fun n ↦ (SB z).levelCoord i (φ n)
              (equivRealProdCLM (invChart (y k (φ n))))) atTop (𝓝 ((SB z).w j)) ∧
            Tendsto (fun n ↦ (SB z).s' j (φ n)) atTop (𝓝 ((SB z).w j)) ∧
            Tendsto (fun n ↦ ‖(SB z).levelCoord j (φ n)
              (equivRealProdCLM (invChart (y k (φ n))))‖) atTop atTop ∧
            v k = u (fB z i) (equivRealProdCLM.symm ((SB z).w j)) ∧ v k = u (fB z j) ∞) := by
  obtain ⟨δA, hδA, hA⟩ := exists_pos_forall_exists_strictMono_comp_level_of_mem_affine_Z σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  obtain ⟨δB, hδB, hB⟩ := exists_pos_forall_exists_strictMono_comp_level_of_mem_atInfty_Z σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨fun b ↦ min (δA b) (δB b), fun b ↦ lt_min (hδA b) (hδB b), fun x a κ _ b hab g hg g'
    hg' v hv δ η L hη hL0 T u hu SA hSAb hSAa hSAr fA hfAr hfAw hfAp hfAu SB hSBb hSBa hSBr fB
    hfBr hfBw hfBp hfBu y hy ↦ ?_⟩
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have hind : IsInducing e := (he.continuous.isClosedEmbedding he_inj).isInducing
  -- The values of `a` at the point of a child converge to the limit of the child.
  have hva (k : κ) : Tendsto (fun ν ↦ (x ν).sphereMap (a ν).property (g ν (y k ν))) atTop
      (𝓝 (v k)) :=
    (hv k).congr' <| (hy k).mono fun ν hν ↦ by
      -- Both values are those of `x ν` at the node joining `a ν` and `b k ν`.
      dsimp only
      rw [hg', hν, PreTrajectory.sphereMap_flagPoint_parentDart_of_parent_eq_some _ (hab k ν)]
  refine extraction_forall_of_forall_tendsto (y := y) ?_ fun ψ hψ q ↦ ?_
  · -- Each case persists along further subsequences.
    intro k φ χ hχ h
    have hχ' := hχ.tendsto_atTop
    rcases h with h | ⟨q, hqA, hqB, hq, hv'⟩ | ⟨z, hz, ⟨i, q, hq, hi, hv'⟩ | ⟨hc, hr, hv₁, hv₂⟩ |
        ⟨i, j, hij, hp, hw, hi, hs, hj, hv₁, hv₂⟩⟩ |
      ⟨z, hz, ⟨i, q, hq, hi, hv'⟩ | ⟨hc, hc', hr, hv₁, hv₂⟩ |
        ⟨i, j, hij, hp, hw, hi, hs, hj, hv₁, hv₂⟩⟩
    · exact .inl (h.comp hχ')
    · exact .inr (.inl ⟨q, hqA, hqB, hq.comp hχ', hv'⟩)
    · exact .inr (.inr (.inl ⟨z, hz.comp hχ', .inl ⟨i, q, hq, hi.comp hχ', hv'⟩⟩))
    · exact .inr (.inr (.inl ⟨z, hz.comp hχ', .inr (.inl ⟨hc.comp hχ', hr.comp hχ', hv₁, hv₂⟩)⟩))
    · exact .inr (.inr (.inl ⟨z, hz.comp hχ', .inr (.inr ⟨i, j, hij, hp, hw, hi.comp hχ',
        hs.comp hχ', hj.comp hχ', hv₁, hv₂⟩)⟩))
    · exact .inr (.inr (.inr ⟨z, hz.comp hχ', .inl ⟨i, q, hq, hi.comp hχ', hv'⟩⟩))
    · exact .inr (.inr (.inr ⟨z, hz.comp hχ', .inr (.inl ⟨hc.comp hχ', hc'.comp hχ',
        hr.comp hχ', hv₁, hv₂⟩)⟩))
    · exact .inr (.inr (.inr ⟨z, hz.comp hχ', .inr (.inr ⟨i, j, hij, hp, hw, hi.comp hχ',
        hs.comp hχ', hj.comp hχ', hv₁, hv₂⟩)⟩))
  -- The children whose points tend to `q` along `ψ`, by the place of `q`.
  rcases (L.compStrictMono hψ).eq_infty_or_exists_mem_Z_or_tendsto_sphereMap hind hL0 q with
    rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨w, rfl, hwA, hwB, hw⟩
  · exact ⟨id, strictMono_id, fun k hk ↦ .inl hk⟩
  · obtain ⟨ψ', hψ', H⟩ := hA hab hg hg' hv L (hη.trans_le (min_le_left _ _)) hz.1 hz.2 T hu
      (SA ⟨z, hz⟩) (hSAb _) (hSAa _) (hSAr _) (hfAw _) (hfAp _) (hfAu _) hy hψ
    exact ⟨ψ', hψ', fun k hk ↦ .inr (.inr (.inl ⟨⟨z, hz⟩, hk.comp hψ'.tendsto_atTop, H k hk⟩))⟩
  · have hz₀ : equivRealProdCLM.symm z ≠ 0 := fun h ↦ hL0 <| by
      simpa [show z = 0 from equivRealProdCLM.symm.injective (by simpa using h)] using hz.1
    obtain ⟨ψ', hψ', H⟩ := hB hab hg hg' hv L (hη.trans_le (min_le_right _ _)) hz.1 hz₀ hz.2 T
      hu (SB ⟨z, hz⟩) (hSBb _) (hSBa _) (hSBr _) (hfBr _) (hfBw _) (hfBp _) (hfBu _) hy hψ
    exact ⟨ψ', hψ', fun k hk ↦ .inr (.inr (.inr ⟨⟨z, hz⟩, hk.comp hψ'.tendsto_atTop, H k hk⟩))⟩
  · -- Off the bubbling points, the limit of the child is the value of the root sphere.
    exact ⟨id, strictMono_id, fun k hk ↦ .inr (.inl ⟨w,
      fun z ↦ (hfAr z).symm ▸ hwA _ z.property.1 z.property.2,
      fun z ↦ (hfBr z).symm ▸ hwB _ z.property.1 z.property.2, hk,
      hu ▸ tendsto_nhds_unique ((hva k).comp hψ.tendsto_atTop) (hw hk)⟩)⟩

end SymplecticGeometry.Floer.Trajectory

end
