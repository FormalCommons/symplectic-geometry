/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ChildNeck

/-!
# The children at a bubbling point of a sphere component's limit

Let `L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x a g` be the limit of
sphere components `a ν` of Floer trajectories `x ν`, read through diffeomorphisms `g ν` of the
Riemann sphere, and let `T : SymplecticGeometry.Floer.BubbleLevelTree 0`, with spheres `u`, be a
tree of `L` that carries, at a bubbling point `z` of `L.affine` or of `L.atInfty`, a tree of
spheres `S` embedded in it by `f`, as
`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`
(`SphereBubbleTree/Graft.lean`) gives.

For children `b k ν` of `a ν` whose points on `a ν`, in the chart of `z`, tend to `z`, and whose
values at their node toward `a ν` converge, this file finds one subsequence along which each child
is seen at a finite point of a level of `S`, or falls in the neck between the limit sphere and
the root of `S`, or in the neck below a level of `S`, and it states these three cases in the
levels, the points and the spheres of `T`, through `f`. In the two neck cases it also gives the
convergence of the centre of the lower level, read in the coordinates of the upper one, to the
point of the neck: these centres and the points of the children are the points that
`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_spliceAllNeckTrees`
(`AllNeckRescalingTrees.lean`) asks for in a neck. For a point of the chart at `∞`, the level
above the root neck is the root of `T`, whose coordinates are those of the affine chart, so there
the centre and the points are read through `w ↦ 1 / w`.

## Proof

The three cases are those of
`SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_parent_eq_some`
(`ChildNeck.lean`), applied to a chart limit and `S`: to `L.affine` with the inclusion of `ℂ` in
the Riemann sphere (the action of the identity of `GL (Fin 2) ℂ`) as chart, and to `L.atInfty`
with `OnePoint.invChart.symm`, a Möbius transformation by `OnePoint.invChart_symm_eq_smul`. The
centres of a level converge to its point (`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_center`);
at the root of `S`, whose centres are `0` and whose scales are `1`, the composed centre is the
centre of the level itself. In the chart at `∞`, `z ≠ 0`, so `w ↦ 1 / w` is continuous at `z`
(`TauCeti.Complex.contDiffAt_realChart_inv`).

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_mem_Z`:
  the three cases for a bubbling point of a chart limit read through any Möbius chart, the common
  step of the next two results;
* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_mem_affine_Z`:
  along one subsequence, every child at a bubbling point `z` of the affine chart is seen at a
  level `f i` of `T`, or falls in the neck above `f S.root`, or in the neck above `f j` for a
  level `j` of `S` other than its root, with the limits of the children at their nodes, the
  points and the centres in that neck;
* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_mem_atInfty_Z`:
  the same at a bubbling point of the chart at `∞`, with the root neck read in the affine chart;
* `exists_pos_forall_exists_strictMono_comp_level_of_mem_affine_Z`
  and `exists_pos_forall_exists_strictMono_comp_level_of_mem_atInfty_Z`: the previous two results
  for children whose points are given in the Riemann sphere and tend to the bubbling point only
  along a subsequence. They apply those results to the limit and the tree read along the
  subsequence (`SphereBubbleTreeLimit.compStrictMono`,
  `TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`), whose readings at a level are those
  of the tree at the steps of the subsequence.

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

/-- **The children at a bubbling point of a chart, in the levels and necks of a tree that carries
the tree of spheres at that point.** Let `σ` be a family of Floer data over the simplex and
`e : M → F` an injective `C¹` map. There is a positive function `δ₀` on the simplex with the
following property.

Let `x ν` be trajectories of one type `(σ, γx, γy, β)`, `a ν` a sphere component of each, read
through smooth diffeomorphisms `g ν` of the Riemann sphere, pseudoholomorphic for its complex
structure, and the restriction `c` to `ℂ` of a Möbius transformation, in the real coordinates
`Complex.equivRealProdCLM`. Let `L` be a `ChartBubbleTreeLimit` of these readings, for the
structure `σ.J b₀` at a point `b₀` of the simplex, a limit `v₀`, a radius `ρ` and a gap
`η < δ₀ b₀`, and `z` a bubbling point of `L` in the disc of radius `ρ`. Let `T` be a tree with
spheres `u`, and `S` a tree of spheres of the readings at `z`, balanced for `η`, attached, whose
root sphere takes at `∞` the value `v₀ z`, with a map `f` from the levels of `S` to those of `T`
that keeps the points of the levels other than the root and the parent relation, and carries the
spheres of `S` to those of `T`. Let `b k ν`, for `k` in a countable type, be children of `a ν`,
read through `g' k ν` with their node toward `a ν` at `∞`, whose values there tend to `v k`, and
let `y k ν`, tending to `z`, be the point of `b k ν` on `a ν` in the chart, eventually.

Then there is one subsequence `φ` along which, for every `k`, one of the following holds, where
`S.levelCoord i n` reads a point at the level `i`:

* the readings of `y k` at a level `i` of `S` tend to a point `q` that is not a bubbling point of
  `i`, and `v k` is the value of the sphere of `f i` at `q`;
* the composed centres of the root of `S` tend to `z`, the readings of `y k` at the root of `S`
  tend to `∞`, and `v k` is the value `v₀ z` of the limit at `z`, which is also the value at `∞`
  of the sphere of `f S.root`;
* for a level `j` of `S` with parent `i`, the level `f j` of `T` is a child of `f i` found at
  `S.w j`; the readings of `y k` at `i` and the centres `S.s' j` of `j` tend to `S.w j`, the
  readings of `y k` at `j` tend to `∞`, and `v k` is the value at `S.w j` of the sphere of `f i`,
  which is also the value at `∞` of the sphere of `f j`. -/
theorem exists_pos_forall_exists_strictMono_level_of_mem_Z {e : M → F}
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
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ A : GL (Fin 2) ℂ, ∀ z, c z = A • (z : OnePoint ℂ)) →
      ∀ ⦃b₀ : orderPolytope (Fin n)⦄ ⦃δ η : ℝ⦄ ⦃v₀ : ℂ → M⦄ ⦃ρ : ℝ⦄
        (L : ChartBubbleTreeLimit ω (σ.J b₀) e δ η
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y)))) v₀ ρ),
      η < δ₀ b₀ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.Z → z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) ρ →
      ∀ ⦃p : ℝ × ℝ⦄ (T : BubbleLevelTree p) ⦃u : T.ι → OnePoint ℂ → M⦄
        (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.m z)),
      S.IsBalanced η → S.IsAttached S.sphere → S.sphere S.root ∞ = v₀ (equivRealProdCLM.symm z) →
      ∀ ⦃f : S.ι → T.ι⦄, (∀ j ≠ S.root, T.w (f j) = S.w j) →
      (∀ i j, S.parent j = Option.some i → T.parent (f j) = Option.some (f i)) →
      (∀ j, u (f j) = S.sphere j) →
      ∀ ⦃y : κ → ℕ → ℝ × ℝ⦄, (∀ k, Tendsto (y k) atTop (𝓝 z)) →
      (∀ k, ∀ᶠ ν in atTop, g ν (c (equivRealProdCLM.symm (y k ν))) =
        (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
        (∃ i, ∃ q ∉ S.Z i, Tendsto (fun n ↦ S.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 q) ∧
          v k = u (f i) (equivRealProdCLM.symm q)) ∨
        (Tendsto (fun n ↦ S.s S.root (φ n) + S.ε S.root (φ n) • S.s' S.root (φ n)) atTop
            (𝓝 z) ∧
          Tendsto (fun n ↦ ‖S.levelCoord S.root (φ n) (y k (φ n))‖) atTop atTop ∧
          v k = v₀ (equivRealProdCLM.symm z) ∧ v k = u (f S.root) ∞) ∨
        ∃ i j, S.parent j = Option.some i ∧ T.parent (f j) = Option.some (f i) ∧
          T.w (f j) = S.w j ∧
          Tendsto (fun n ↦ S.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 (S.w j)) ∧
          Tendsto (fun n ↦ S.s' j (φ n)) atTop (𝓝 (S.w j)) ∧
          Tendsto (fun n ↦ ‖S.levelCoord j (φ n) (y k (φ n))‖) atTop atTop ∧
          v k = u (f i) (equivRealProdCLM.symm (S.w j)) ∧ v k = u (f j) ∞ := by
  choose δ₀ hδ₀ h using fun b : orderPolytope (Fin n) ↦
    exists_pos_forall_exists_strictMono_level_of_parent_eq_some σ he he_inj (σ.J b)
  refine ⟨δ₀, hδ₀, fun x a κ _ b hab g hg g' hg' v hv c hc b₀ δ η v₀ ρ L hη z hz hzρ p T u S hSb
    hSa hSr f hfw hfp hfu y hyz hy ↦ ?_⟩
  obtain ⟨φ, hφ, H⟩ := h b₀ hab hg hg' hv hc L hη hz hzρ S hSb hSa hSr hyz hy
  refine ⟨φ, hφ, fun k ↦ ?_⟩
  rcases H k with ⟨i, q, hq, hi, hvk⟩ | ⟨hr, hv₀, hvr⟩ | ⟨i, j, hij, -, hi, hj, hvi, hvj⟩
  · exact .inl ⟨i, q, hq, hi, (hfu i).symm ▸ hvk⟩
  · -- At the root of `S`, the centres are `0` and the scales `1`.
    have hc := (S.isBubbleLevel S.root).tendsto_center.comp hφ.tendsto_atTop
    refine .inr (.inl ⟨?_, hr, hv₀, (hfu _).symm ▸ hvr⟩)
    simpa only [S.s_root, S.ε_root, S.w_root, zero_add, one_smul, Function.comp_def] using hc
  · have hj₀ : j ≠ S.root := fun h ↦ by simp [h] at hij
    exact .inr (.inr ⟨i, j, hij, hfp i j hij, hfw j hj₀, hi,
      (S.isBubbleLevel j).tendsto_center.comp hφ.tendsto_atTop, hj, (hfu i).symm ▸ hvi,
      (hfu j).symm ▸ hvj⟩)

/-- **The children at a bubbling point of the affine chart, in the levels and necks of the tree
of a sphere component's limit.** Let `σ` be a family of Floer data over the simplex and `e : M → F`
an injective `C¹` map. There is a positive function `δ₀` on the simplex with the following
property.

Let `x ν` be trajectories of one type `(σ, γx, γy, β)`, `a ν` a sphere component of each, read
through smooth diffeomorphisms `g ν` of the Riemann sphere, pseudoholomorphic for its complex
structure, and `L` a `SphereBubbleTreeLimit` of these readings with gap `η < δ₀ L.b₀`.
Let `z` be a bubbling point of `L.affine` with `|z| < L.r`, `T : BubbleLevelTree 0` a tree with
spheres `u`, the root sphere being `L.w₀`, and `S` a tree of spheres of the readings at `z`,
balanced for `η`, attached, whose root sphere takes at `∞` the value of `L.w₀` at `z`, with a map
`f` from the levels of `S` to those of `T` that keeps the points of the levels other than the root
and the parent relation, and carries the spheres of `S` to those of `T`. Let `b k ν`, for `k` in
a countable type, be children of `a ν`, read through `g' k ν` with their node toward `a ν` at `∞`,
whose values there tend to `v k`, and let `y k ν`, tending to `z`, be the point of `b k ν` on
`a ν` in the affine chart, eventually.

Then there is one subsequence `φ` along which, for every `k`, one of the following holds, where
`S.levelCoord i n` reads a point at the level `i`:

* the readings of `y k` at a level `i` of `S` tend to a point `q` that is not a bubbling point of
  `i`, and `v k` is the value of the sphere of `f i` at `q`;
* the composed centres of the root of `S` tend to `z`, as the points `y k` do, the readings of
  `y k` at the root of `S` tend to `∞`, and `v k` is the value at `z` of the root sphere of `T`,
  which is also the value at `∞` of the sphere of `f S.root`;
* for a level `j` of `S` with parent `i`, the level `f j` of `T` is a child of `f i` found at
  `S.w j`; the readings of `y k` at `i` and the centres `S.s' j` of `j`, which are the readings of
  its composed centres at `i` (`BubbleTreeLevels.levelCoord_of_parent_eq_some`), tend to `S.w j`,
  the readings of `y k` at `j` tend to `∞`, and `v k` is the value at `S.w j` of the sphere of
  `f i`, which is also the value at `∞` of the sphere of `f j`.

The limits of
`Floer.Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`
(`SphereComponentLimits.lean`) meet the bound on the gap when that theorem is given
`θ = δ₀ / 2`: their gaps are at most `θ b₀ < δ₀ b₀` at their limit point `b₀` of the simplex. -/
theorem exists_pos_forall_exists_strictMono_level_of_mem_affine_Z {e : M → F}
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
      ∀ ⦃y : κ → ℕ → ℝ × ℝ⦄, (∀ k, Tendsto (y k) atTop (𝓝 z)) →
      (∀ k, ∀ᶠ ν in atTop, g ν (equivRealProdCLM.symm (y k ν)) =
        (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
        (∃ i, ∃ q ∉ S.Z i, Tendsto (fun n ↦ S.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 q) ∧
          v k = u (f i) (equivRealProdCLM.symm q)) ∨
        (Tendsto (fun n ↦ S.s S.root (φ n) + S.ε S.root (φ n) • S.s' S.root (φ n)) atTop
            (𝓝 z) ∧
          Tendsto (fun n ↦ ‖S.levelCoord S.root (φ n) (y k (φ n))‖) atTop atTop ∧
          v k = u T.root (equivRealProdCLM.symm z) ∧ v k = u (f S.root) ∞) ∨
        ∃ i j, S.parent j = Option.some i ∧ T.parent (f j) = Option.some (f i) ∧
          T.w (f j) = S.w j ∧
          Tendsto (fun n ↦ S.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 (S.w j)) ∧
          Tendsto (fun n ↦ S.s' j (φ n)) atTop (𝓝 (S.w j)) ∧
          Tendsto (fun n ↦ ‖S.levelCoord j (φ n) (y k (φ n))‖) atTop atTop ∧
          v k = u (f i) (equivRealProdCLM.symm (S.w j)) ∧ v k = u (f j) ∞ := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_pos_forall_exists_strictMono_level_of_mem_Z σ he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hab g hg g' hg' v hv δ η L hη z hz hzr T u hu S hSb hSa hSr f
    hfw hfp hfu y hyz hy ↦ ?_⟩
  obtain ⟨φ, hφ, H⟩ := h hab hg hg' hv (c := fun z ↦ (z : OnePoint ℂ))
    ⟨1, fun _ ↦ (one_smul _ _).symm⟩ L.affine hη hz (mem_ball_zero_iff.2 hzr) T S hSb hSa hSr
    hfw hfp hfu hyz hy
  exact ⟨φ, hφ, fun k ↦ (H k).imp_right <| Or.imp_left fun ⟨hc, hr, hv₀, hvr⟩ ↦
    ⟨hc, hr, hu ▸ hv₀, hvr⟩⟩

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

/-- **The children at a bubbling point of the chart at `∞`, in the levels and necks of the tree
of a sphere component's limit.** Let `σ` be a family of Floer data over the simplex and `e : M → F`
an injective `C¹` map. There is a positive function `δ₀` on the simplex with the following
property.

Let `x ν`, `a ν`, `g ν` and `L` be as in
`exists_pos_forall_exists_strictMono_level_of_mem_affine_Z`, with gap `η < δ₀ L.b₀`. Let
`z ≠ 0` be a bubbling point of `L.atInfty` with `|z| < L.r⁻¹`, `T : BubbleLevelTree 0` a tree
with spheres `u`, the root sphere being `L.w₀`, and `S` a tree of spheres at `z` of the readings
of `a ν` in the chart at `∞` (through `OnePoint.invChart.symm`), balanced for `η`, attached, whose
root sphere takes at `∞` the value of `L.w₀` at the point `z` of the chart at `∞`, with a map `f`
from the levels of `S` to those of `T` that sends the root of `S` to the point `1 / z` of the
affine chart, keeps the points of the other levels and the parent relation, and carries the
spheres of `S` to those of `T`. Let
`b k ν`, `g' k ν` and `v k` be children of `a ν` as there, and let `y k ν`, tending to `z`, be the
point of `b k ν` on `a ν` in the chart at `∞`, eventually. If `y' k ν` are those points in the
affine chart, then `y k ν = 1 / y' k ν` serves, and `1 / y k ν = y' k ν`.

Then there is one subsequence `φ` along which, for every `k`, one of the following holds, where
`S.levelCoord i n` reads a point at the level `i`:

* the readings of `y k` at a level `i` of `S` tend to a point `q` that is not a bubbling point of
  `i`, and `v k` is the value of the sphere of `f i` at `q`;
* the inverses `1 / ·` of the composed centres of the root of `S` and of the points `y k`, which
  are the readings in the affine chart, the coordinates of the root of `T`, tend to the point
  `T.w (f S.root)` of `f S.root`; the readings of `y k` at the root of `S` tend to `∞`; and `v k`
  is the value of the root sphere of `T` at the point `z` of the chart at `∞`, which is also the
  value at `∞` of the sphere of `f S.root`;
* for a level `j` of `S` with parent `i`, as in the third case of
  `exists_pos_forall_exists_strictMono_level_of_mem_affine_Z`, in the coordinates of `S`.

The limits of
`Floer.Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`
(`SphereComponentLimits.lean`) meet the bound on the gap when that theorem is given
`θ = δ₀ / 2`. -/
theorem exists_pos_forall_exists_strictMono_level_of_mem_atInfty_Z {e : M → F}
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
      ∀ ⦃y : κ → ℕ → ℝ × ℝ⦄, (∀ k, Tendsto (y k) atTop (𝓝 z)) →
      (∀ k, ∀ᶠ ν in atTop, g ν (invChart.symm (equivRealProdCLM.symm (y k ν))) =
        (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
        (∃ i, ∃ q ∉ S.Z i, Tendsto (fun n ↦ S.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 q) ∧
          v k = u (f i) (equivRealProdCLM.symm q)) ∨
        (Tendsto (fun n ↦ equivRealProdCLM (equivRealProdCLM.symm
            (S.s S.root (φ n) + S.ε S.root (φ n) • S.s' S.root (φ n)))⁻¹) atTop
            (𝓝 (T.w (f S.root))) ∧
          Tendsto (fun n ↦ equivRealProdCLM (equivRealProdCLM.symm (y k (φ n)))⁻¹) atTop
            (𝓝 (T.w (f S.root))) ∧
          Tendsto (fun n ↦ ‖S.levelCoord S.root (φ n) (y k (φ n))‖) atTop atTop ∧
          v k = u T.root (invChart.symm (equivRealProdCLM.symm z)) ∧ v k = u (f S.root) ∞) ∨
        ∃ i j, S.parent j = Option.some i ∧ T.parent (f j) = Option.some (f i) ∧
          T.w (f j) = S.w j ∧
          Tendsto (fun n ↦ S.levelCoord i (φ n) (y k (φ n))) atTop (𝓝 (S.w j)) ∧
          Tendsto (fun n ↦ S.s' j (φ n)) atTop (𝓝 (S.w j)) ∧
          Tendsto (fun n ↦ ‖S.levelCoord j (φ n) (y k (φ n))‖) atTop atTop ∧
          v k = u (f i) (equivRealProdCLM.symm (S.w j)) ∧ v k = u (f j) ∞ := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_pos_forall_exists_strictMono_level_of_mem_Z σ he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hab g hg g' hg' v hv δ η L hη z hz hz₀ hzr T u hu S hSb hSa hSr f
    hfr hfw hfp hfu y hyz hy ↦ ?_⟩
  obtain ⟨φ, hφ, H⟩ := h hab hg hg' hv ⟨_, invChart_symm_eq_smul⟩ L.atInfty hη hz
    (mem_ball_zero_iff.2 hzr) T S hSb hSa hSr hfw hfp hfu hyz hy
  -- The point `z` is not `0`, so `w ↦ 1 / w`, in real coordinates, is continuous at `z`.
  have hinv {w : ℕ → ℝ × ℝ} (hw : Tendsto w atTop (𝓝 z)) :
      Tendsto (fun n ↦ equivRealProdCLM (equivRealProdCLM.symm (w n))⁻¹) atTop
        (𝓝 (T.w (f S.root))) := by
    simpa only [Function.comp_def, TauCeti.Complex.realChart_apply, hfr] using
      (TauCeti.Complex.contDiffAt_realChart_inv hz₀ (n := 0)).continuousAt.tendsto.comp hw
  exact ⟨φ, hφ, fun k ↦ (H k).imp_right <| Or.imp_left fun ⟨hc, hr, hv₀, hvr⟩ ↦
    ⟨hinv hc, hinv ((hyz k).comp hφ.tendsto_atTop), hr, hu ▸ hv₀, hvr⟩⟩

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

end SymplecticGeometry.Floer.Trajectory

end
