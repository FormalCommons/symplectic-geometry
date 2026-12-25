/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ChildNeck

/-!
# The children at a bubbling point of the affine chart of a sphere component's limit

Let `L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x a g` be the limit of
sphere components `a ν` of Floer trajectories `x ν`, read through diffeomorphisms `g ν` of the
Riemann sphere, and let `T : SymplecticGeometry.Floer.BubbleLevelTree 0`, with spheres `u`, be a
tree of `L` that carries, at a bubbling point `z` of `L.affine`, a tree of spheres `S` embedded in
it by `f`, as `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`
(`SphereBubbleTree/Graft.lean`) gives.

For children `b k ν` of `a ν` whose points on `a ν`, in the affine chart, tend to `z`, and whose
values at their node toward `a ν` converge, this file finds one subsequence along which each child
is seen at a finite point of a level of `S`, or falls in the neck between the limit sphere and
the root of `S`, or in the neck below a level of `S`, and it states these three cases in the
levels, the points and the spheres of `T`, through `f`. In the two neck cases it also gives the
convergence of the centre of the lower level, read in the coordinates of the upper one, to the
point of the neck: these centres and the points of the children are the points that
`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_spliceAllNeckTrees`
(`AllNeckRescalingTrees.lean`) asks for in a neck.

## Proof

The three cases are those of
`SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_parent_eq_some`
(`ChildNeck.lean`), applied to `L.affine` and `S` with the inclusion of `ℂ` in the Riemann sphere
(the action of the identity of `GL (Fin 2) ℂ`) as chart. The centres of a level converge to its
point (`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_center`); at the root of `S`, whose centres are
`0` and whose scales are `1`, the composed centre is the centre of the level itself.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_mem_affine_Z`:
  along one subsequence, every child at `z` is seen at a level `f i` of `T`, or falls in the neck
  above `f S.root`, or in the neck above `f j` for a level `j` of `S` other than its root, with
  the limits of the children at their nodes, the points and the centres in that neck.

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
  choose δ₀ hδ₀ h using fun b : orderPolytope (Fin n) ↦
    exists_pos_forall_exists_strictMono_level_of_parent_eq_some σ he he_inj (σ.J b)
  refine ⟨δ₀, hδ₀, fun x a κ _ b hab g hg g' hg' v hv δ η L hη z hz hzr T u hu S hSb hSa hSr f
    hfw hfp hfu y hyz hy ↦ ?_⟩
  obtain ⟨φ, hφ, H⟩ := h L.b₀ hab hg hg' hv (c := fun z ↦ (z : OnePoint ℂ))
    ⟨1, fun _ ↦ (one_smul _ _).symm⟩ L.affine hη hz (mem_ball_zero_iff.2 hzr) S hSb hSa hSr
    hyz hy
  refine ⟨φ, hφ, fun k ↦ ?_⟩
  rcases H k with ⟨i, q, hq, hi, hvk⟩ | ⟨hr, hv₀, hvr⟩ | ⟨i, j, hij, -, hi, hj, hvi, hvj⟩
  · exact .inl ⟨i, q, hq, hi, (hfu i).symm ▸ hvk⟩
  · -- At the root of `S`, the centres are `0` and the scales `1`.
    have hc := (S.isBubbleLevel S.root).tendsto_center.comp hφ.tendsto_atTop
    refine .inr (.inl ⟨?_, hr, hu ▸ hv₀, (hfu _).symm ▸ hvr⟩)
    simpa only [S.s_root, S.ε_root, S.w_root, zero_add, one_smul, Function.comp_def] using hc
  · have hj₀ : j ≠ S.root := fun h ↦ by simp [h] at hij
    exact .inr (.inr ⟨i, j, hij, hfp i j hij, hfw j hj₀, hi,
      (S.isBubbleLevel j).tendsto_center.comp hφ.tendsto_atTop, hj, (hfu i).symm ▸ hvi,
      (hfu j).symm ▸ hvj⟩)

end SymplecticGeometry.Floer.Trajectory

end
