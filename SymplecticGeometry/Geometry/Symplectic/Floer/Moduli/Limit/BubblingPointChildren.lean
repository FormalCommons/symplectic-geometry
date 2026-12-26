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

For children `b k ν` of `a ν` whose points on `a ν` tend to `z` along a given subsequence, and
whose values at their node toward `a ν` converge, this file finds one further subsequence along
which each child is seen at a finite point of a level of `S`, or falls in the neck between the
limit sphere and the root of `S`, or in the neck below a level of `S`, and it states these three
cases in the levels, the points and the spheres of `T`, through `f`. The cases carry no centres,
since their convergence holds along every subsequence. In the neck below a level `j` other than
the root, the centres `S.s' j`, read in the coordinates of the parent of `j`, tend to the point
of the neck (`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_center`): these centres and the points
of the children are the points that
`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_spliceAllNeckTrees`
(`AllNeckRescalingTrees.lean`) asks for in a neck. In the neck above the root of `S`, the
composed centres of the root tend to `z`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_mul_scale_and_tendsto_add_smul`). For a point of
the chart at `∞`, the level above the root neck is the root of `T`, whose coordinates are those
of the affine chart, so there these centres and the points are read through `w ↦ 1 / w`, and
`exists_pos_forall_exists_strictMono_comp_level_of_mem_atInfty_Z` states both readings.

## Proof

The three cases are those of
`SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_parent_eq_some`
(`ChildNeck.lean`), applied to a chart limit and `S`: to `L.affine` with the inclusion of `ℂ` in
the Riemann sphere (the action of the identity of `GL (Fin 2) ℂ`) as chart and
`OnePoint.affineChart` as its inverse, and to `L.atInfty` with `OnePoint.invChart.symm`, a Möbius
transformation by `OnePoint.invChart_symm_eq_smul`, and its inverse `OnePoint.invChart`. The
composed centres of a level whose root converges to `z` tend to `z`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_mul_scale_and_tendsto_add_smul`). In the chart at
`∞`, `z ≠ 0`, so `w ↦ 1 / w` is continuous at `z` (`TauCeti.Complex.contDiffAt_realChart_inv`).

## Main definitions

* `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit`: moving points of the plane are
  seen at a level of a family of levels `S`, in the neck above a level of `S` other than its root,
  or in the neck above its root, read in a tree `T` through a map `f` of levels.

## Main results

* `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckSphereLimit.isLevelOrNeckLimit`: points
  placed in the levels of `S` with maps that `f` carries to the spheres of `T` are placed in `T`
  through `f`;
* `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit.exists_level_or_neck`: a placement
  gives the data of a level of `T`, with a limit point at which no child of the level is found,
  or of a neck of `T`, with centres that the points eventually avoid;
* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_mem_Z`:
  the three cases for a bubbling point of a chart limit read through any Möbius chart;
* `exists_pos_forall_exists_strictMono_comp_level_of_mem_Z`: the same along a further
  subsequence of any subsequence, for points given in the Riemann sphere and read through an
  inverse of the Möbius chart near the bubbling point, the common step of the next two results;
* `exists_pos_forall_exists_strictMono_comp_level_of_mem_affine_Z`:
  for children whose points, given in the Riemann sphere, tend to a bubbling point `z` of the
  affine chart along a subsequence, along one further subsequence every such child is seen at a
  level `f i` of `T`, or falls in the neck above `f S.root`, or in the neck above `f j` for a
  level `j` of `S` other than its root, with the limits of the children at their nodes and their
  points in that neck;
* `exists_pos_forall_exists_strictMono_comp_level_of_mem_atInfty_Z`:
  the same at a bubbling point of the chart at `∞`, with the root neck read in the affine chart.

The step along a subsequence applies the first result to the limit and the tree read along the
subsequence (`SymplecticGeometry.Floer.ChartBubbleTreeLimit.compStrictMono`,
`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`), whose readings at a level are those of
the tree at the steps of the subsequence
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.isLevelOrNeckLimit_compStrictMono_iff`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function Metric OnePoint Set Topology TauCeti NodalGluing
open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot)
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.BubbleTreeLevels

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F] {ω : SmoothTwoForm I M}
  {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}
  {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ}
  {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ} (S : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)
  {p : ℝ × ℝ} (T : SymplecticGeometry.Floer.BubbleLevelTree p) (U : T.ι → OnePoint ℂ → M)
  (f : S.ι → T.ι)

/-- **A moving point placed at a level or in a neck of a tree that carries the levels `S`.** Let
`f` send the levels of `S` to those of a tree `T` with spheres `U`. Points `Y n` of the plane, read
along the subsequence `φ`, with a limit `v` of values, are placed in `T` when one of the following
holds:

* their readings at a level `i` of `S` tend to a point `q` that is not a bubbling point of `i`,
  and `v` is the value of the sphere of `f i` at `q`;
* their readings at the root of `S` tend to `∞`, and `v` is the value at `∞` of the sphere of
  `f S.root`: the points fall in the neck above the root of `S`;
* for a level `j` of `S` with parent `i`, the level `f j` of `T` is a child of `f i` found at
  `S.w j`; the readings of the points at `i` tend to `S.w j`, the readings at `j` tend to `∞`,
  and `v` is the value at `S.w j` of the sphere of `f i`, which is also the value at `∞` of the
  sphere of `f j`: the points fall in the neck above `f j`.

The centres `S.s' j` of `j` tend to `S.w j` along every subsequence
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_center`), so the last case does not record them. -/
def IsLevelOrNeckLimit (φ : ℕ → ℕ) (Y : ℕ → ℝ × ℝ) (v : M) : Prop :=
  (∃ i, ∃ q ∉ S.Z i, Tendsto (fun n ↦ S.levelCoord i (φ n) (Y (φ n))) atTop (𝓝 q) ∧
      v = U (f i) (equivRealProdCLM.symm q)) ∨
    (Tendsto (fun n ↦ ‖S.levelCoord S.root (φ n) (Y (φ n))‖) atTop atTop ∧
      v = U (f S.root) ∞) ∨
    ∃ i j, S.parent j = Option.some i ∧ T.parent (f j) = Option.some (f i) ∧
      T.w (f j) = S.w j ∧
      Tendsto (fun n ↦ S.levelCoord i (φ n) (Y (φ n))) atTop (𝓝 (S.w j)) ∧
      Tendsto (fun n ↦ ‖S.levelCoord j (φ n) (Y (φ n))‖) atTop atTop ∧
      v = U (f i) (equivRealProdCLM.symm (S.w j)) ∧ v = U (f j) ∞

variable {S T U f} {φ : ℕ → ℕ} {Y : ℕ → ℝ × ℝ} {v : M}

/-- The three cases of `IsLevelOrNeckLimit`. -/
theorem isLevelOrNeckLimit_iff :
    S.IsLevelOrNeckLimit T U f φ Y v ↔
      (∃ i, ∃ q ∉ S.Z i, Tendsto (fun n ↦ S.levelCoord i (φ n) (Y (φ n))) atTop (𝓝 q) ∧
          v = U (f i) (equivRealProdCLM.symm q)) ∨
        (Tendsto (fun n ↦ ‖S.levelCoord S.root (φ n) (Y (φ n))‖) atTop atTop ∧
          v = U (f S.root) ∞) ∨
        ∃ i j, S.parent j = Option.some i ∧ T.parent (f j) = Option.some (f i) ∧
          T.w (f j) = S.w j ∧
          Tendsto (fun n ↦ S.levelCoord i (φ n) (Y (φ n))) atTop (𝓝 (S.w j)) ∧
          Tendsto (fun n ↦ ‖S.levelCoord j (φ n) (Y (φ n))‖) atTop atTop ∧
          v = U (f i) (equivRealProdCLM.symm (S.w j)) ∧ v = U (f j) ∞ :=
  Iff.rfl

/-- **A placement persists along further subsequences.** -/
theorem IsLevelOrNeckLimit.comp (h : S.IsLevelOrNeckLimit T U f φ Y v) {χ : ℕ → ℕ}
    (hχ : Tendsto χ atTop atTop) : S.IsLevelOrNeckLimit T U f (φ ∘ χ) Y v := by
  rw [isLevelOrNeckLimit_iff] at h ⊢
  rcases h with ⟨i, q, hq, hi, hv⟩ | ⟨hn, hv⟩ | ⟨i, j, hij, hp, hw, hi, hj, hv₁, hv₂⟩
  · exact .inl ⟨i, q, hq, hi.comp hχ, hv⟩
  · exact .inr (.inl ⟨hn.comp hχ, hv⟩)
  · exact .inr (.inr ⟨i, j, hij, hp, hw, hi.comp hχ, hj.comp hχ, hv₁, hv₂⟩)

/-- **Placements for the levels read along a subsequence.** Points placed by the levels
`S.compStrictMono hχ hP` read along `χ`, at the steps `φ n`, are the points placed by `S` at the
steps `χ (φ n)`. -/
theorem isLevelOrNeckLimit_compStrictMono_iff {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w) :
    (S.compStrictMono hχ hP).IsLevelOrNeckLimit T U f φ (Y ∘ χ) v ↔
      S.IsLevelOrNeckLimit T U f (χ ∘ φ) Y v := by
  refine (isLevelOrNeckLimit_iff (S := S.compStrictMono hχ hP) (f := f)).trans
    (Iff.trans ?_ isLevelOrNeckLimit_iff.symm)
  simp only [levelCoord_compStrictMono, compStrictMono_Z,
    compStrictMono_toBubbleLevelTree, Function.comp_apply]

/-- **A placement in the levels of `S` is a placement in a tree that carries them.** Let `f` send
the levels of `S` to those of `T`, keeping the points of the levels other than the root and the
parent relation, and carrying the maps `V` given for the levels of `S` to the spheres `U` of `T`.
Points placed in `S` with `V` along a subsequence `φ`
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckSphereLimit`) are placed in `T` through
`f`. -/
theorem IsLevelOrNeckSphereLimit.isLevelOrNeckLimit {V : S.ι → OnePoint ℂ → M}
    (h : S.IsLevelOrNeckSphereLimit V φ Y v)
    (hfw : ∀ j ≠ S.root, T.w (f j) = S.w j)
    (hfp : ∀ i j, S.parent j = Option.some i → T.parent (f j) = Option.some (f i))
    (hfU : ∀ j, U (f j) = V j) : S.IsLevelOrNeckLimit T U f φ Y v := by
  rw [isLevelOrNeckSphereLimit_iff] at h
  rw [isLevelOrNeckLimit_iff]
  rcases h with ⟨i, q, hq, hi, hv⟩ | ⟨hr, hv⟩ | ⟨i, j, hij, hi, hj, hvi, hvj⟩
  · exact .inl ⟨i, q, hq, hi, (hfU i).symm ▸ hv⟩
  · exact .inr (.inl ⟨hr, (hfU _).symm ▸ hv⟩)
  · have hj₀ : j ≠ S.root := fun h ↦ by simp [h] at hij
    exact .inr (.inr ⟨i, j, hij, hfp i j hij, hfw j hj₀, hi, hj, (hfU i).symm ▸ hvi,
      (hfU j).symm ▸ hvj⟩)

/-- **The level or neck data of a placement.** Let `f` send the levels of `S` to those of `T`,
keeping the points of the levels other than the root, and let every child of a level `f i` in
`T` be the image of a child of `i` in `S`. A placement of points `Y` along a subsequence `φ` that
tends to `∞`, with a limit `v`, gives one of the following:

* a level `i` of `S` at which the readings of the points tend to a point `q` at which no child of
  `f i` in `T` is found, and `v` is the value of the sphere of `f i` at `q`;
* the readings at the root of `S` tend to `∞`, `v` is the value at `∞` of the sphere of
  `f S.root`, and eventually the points differ from the composed centres of the root;
* for a level `j` of `S` with parent `i`, the level `f j` of `T` is a child of `f i` found at
  `S.w j`; the readings of the points at `i` and the centres `S.s' j` of `j` both tend to
  `S.w j`, eventually they differ, and `v` is the value at `∞` of the sphere of `f j`.

These are the data of a tree hung on a level of `T`, or put into a neck of `T`, in
`Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`
(`BubbleTreeHang/Necks.lean`). -/
theorem IsLevelOrNeckLimit.exists_level_or_neck (h : S.IsLevelOrNeckLimit T U f φ Y v)
    (hφ : Tendsto φ atTop atTop) (hfw : ∀ j ≠ S.root, T.w (f j) = S.w j)
    (hfc : ∀ i c, T.parent c = Option.some (f i) → ∃ j, S.parent j = Option.some i ∧ c = f j) :
    (∃ i q, Tendsto (fun n ↦ S.levelCoord i (φ n) (Y (φ n))) atTop (𝓝 q) ∧
        (∀ c, T.parent c = Option.some (f i) → T.w c ≠ q) ∧
        v = U (f i) (equivRealProdCLM.symm q)) ∨
      (Tendsto (fun n ↦ ‖S.levelCoord S.root (φ n) (Y (φ n))‖) atTop atTop ∧
        v = U (f S.root) ∞ ∧
        ∀ᶠ n in atTop, Y (φ n) ≠ S.s S.root (φ n) + S.ε S.root (φ n) • S.s' S.root (φ n)) ∨
      ∃ i j, S.parent j = Option.some i ∧ T.parent (f j) = Option.some (f i) ∧
        T.w (f j) = S.w j ∧
        Tendsto (fun n ↦ S.levelCoord i (φ n) (Y (φ n))) atTop (𝓝 (S.w j)) ∧
        Tendsto (fun n ↦ S.s' j (φ n)) atTop (𝓝 (S.w j)) ∧
        (∀ᶠ n in atTop, S.levelCoord i (φ n) (Y (φ n)) ≠ S.s' j (φ n)) ∧
        v = U (f j) ∞ := by
  rw [isLevelOrNeckLimit_iff] at h
  rcases h with ⟨i, q, hq, hi, hv⟩ | ⟨hr, hv⟩ | ⟨i, j, hij, hp, hw, hi, hj, -, hv⟩
  · -- A child of `f i` is the image of a child `j` of `i`, found at the bubbling point `S.w j`.
    refine .inl ⟨i, q, hi, fun c hc hcq ↦ ?_, hv⟩
    obtain ⟨j, hij, rfl⟩ := hfc i c hc
    have hj₀ : j ≠ S.root := fun h ↦ by simp [h] at hij
    exact hq (by rw [← hcq, hfw j hj₀]; exact S.mapsTo_w i hij)
  · -- At the composed centre of the root, the reading at the root is `0`.
    refine .inr (.inl ⟨hr, hv, (hr.eventually_gt_atTop 0).mono fun n hn hY ↦ ?_⟩)
    rw [levelCoord_def, hY, sub_self, smul_zero, norm_zero] at hn
    exact lt_irrefl _ hn
  · exact .inr (.inr ⟨i, j, hij, hp, hw, hi, (S.isBubbleLevel j).tendsto_center.comp hφ,
      S.eventually_levelCoord_ne_s'_of_parent_eq_some hij hj, hv⟩)

end TauCeti.SmoothTwoForm.BubbleTreeLevels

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
spheres `u`, and `S` a tree of spheres of the readings at `z`, balanced for `η`, attached, with a
map `f` from the levels of `S` to those of `T` that keeps the points of the levels other than the
root and the parent relation, and carries the spheres of `S` to those of `T`. Let `b k ν`, for
`k` in a countable type, be children of `a ν`, read through `g' k ν` with their node toward `a ν`
at `∞`, whose values there tend to `v k`, and let `y k ν`, tending to `z`, be the point of `b k ν`
on `a ν` in the chart, eventually.

Then there is one subsequence `φ` along which, for every `k`, the points `y k` with the limit
`v k` are placed in `T` as `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit` says: at a
level of `S`, in the neck above a level of `S` other than its root, or in the neck above the root
of `S`. In the last case, `v k` is the value of the sphere of `f S.root` at `∞`, which is `v₀ z`
when the root sphere of `S` takes that value there; the composed centres of the root of `S` tend
to `z` along every subsequence
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_mul_scale_and_tendsto_add_smul`). -/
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
      S.IsBalanced η → S.IsAttached S.sphere →
      ∀ ⦃f : S.ι → T.ι⦄, (∀ j ≠ S.root, T.w (f j) = S.w j) →
      (∀ i j, S.parent j = Option.some i → T.parent (f j) = Option.some (f i)) →
      (∀ j, u (f j) = S.sphere j) →
      ∀ ⦃y : κ → ℕ → ℝ × ℝ⦄, (∀ k, Tendsto (y k) atTop (𝓝 z)) →
      (∀ k, ∀ᶠ ν in atTop, g ν (c (equivRealProdCLM.symm (y k ν))) =
        (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, S.IsLevelOrNeckLimit T u f φ (y k) (v k) := by
  choose δ₀ hδ₀ h using fun b : orderPolytope (Fin n) ↦
    exists_pos_forall_exists_strictMono_level_of_parent_eq_some σ he he_inj (σ.J b)
  refine ⟨δ₀, hδ₀, fun x a κ _ b hab g hg g' hg' v hv c hc b₀ δ η v₀ ρ L hη z hz hzρ p T u S hSb
    hSa f hfw hfp hfu y hyz hy ↦ ?_⟩
  obtain ⟨φ, hφ, H⟩ := h b₀ hab hg hg' hv hc L hη hz hzρ S hSb hSa hyz hy
  exact ⟨φ, hφ, fun k ↦ (H k).isLevelOrNeckLimit hfw hfp hfu⟩

/-- **The children at a bubbling point of a chart, in the levels and necks of a tree that carries
the tree of spheres at that point, along any subsequence.** Let `σ` be a family of Floer data over
the simplex and `e : M → F` an injective `C¹` map. There is a positive function `δ₀` on the
simplex with the following property.

Let `x ν`, `a ν`, `g ν`, the Möbius transformation `c`, the chart limit `L`, its bubbling point
`z`, the trees `T` and `S`, the map `f`, and the children `b k ν` with `g' k ν` and `v k` be as in
`exists_pos_forall_exists_strictMono_level_of_mem_Z`. Let `χ` be an inverse of `c` near the point
`c z` of the Riemann sphere: continuous at `c z`, with `χ (c z) = z` and `c (χ w) = w` for `w`
near `c z`. Let `y k ν` be the point of `b k ν` on `a ν` in the Riemann sphere, eventually, and
`ψ` a subsequence.

Then there is a further subsequence `ψ'` along which, for every `k` whose points `y k` tend to
`c z` along `ψ`, these points read through `χ`, with the limit `v k`, are placed in `T` as
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit` says. -/
theorem exists_pos_forall_exists_strictMono_comp_level_of_mem_Z {e : M → F}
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
      ∀ ⦃χ : OnePoint ℂ → ℂ⦄, ContinuousAt χ (c (equivRealProdCLM.symm z)) →
      χ (c (equivRealProdCLM.symm z)) = equivRealProdCLM.symm z →
      (∀ᶠ w in 𝓝 (c (equivRealProdCLM.symm z)), c (χ w) = w) →
      ∀ ⦃p : ℝ × ℝ⦄ (T : BubbleLevelTree p) ⦃u : T.ι → OnePoint ℂ → M⦄
        (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.m z)),
      S.IsBalanced η → S.IsAttached S.sphere →
      ∀ ⦃f : S.ι → T.ι⦄, (∀ j ≠ S.root, T.w (f j) = S.w j) →
      (∀ i j, S.parent j = Option.some i → T.parent (f j) = Option.some (f i)) →
      (∀ j, u (f j) = S.sphere j) →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∀ k,
        Tendsto (fun n ↦ y k (ψ n)) atTop (𝓝 (c (equivRealProdCLM.symm z))) →
        S.IsLevelOrNeckLimit T u f (ψ ∘ ψ') (fun n ↦ equivRealProdCLM (χ (y k n))) (v k) := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_pos_forall_exists_strictMono_level_of_mem_Z σ (γx := γx)
    (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hab g hg g' hg' v hv c hc b₀ δ η v₀ ρ L hη z hz hzρ χ hχ hχc hcχ
    p T u S hSb hSa f hfw hfp hfu y hy ψ hψ ↦ ?_⟩
  have hP := IsConvergentRoot.comp_strictMono (c₀ := z) hψ
  -- The children whose points tend to `c z` along `ψ`, and their points read through `χ`.
  let κ' := {k // Tendsto (fun n ↦ y k (ψ n)) atTop (𝓝 (c (equivRealProdCLM.symm z)))}
  have hyz (k : κ') : Tendsto (fun n ↦ equivRealProdCLM (χ (y k.val (ψ n)))) atTop (𝓝 z) := by
    simpa only [Function.comp_def, hχc, ContinuousLinearEquiv.apply_symm_apply] using
      (equivRealProdCLM.continuous.tendsto _).comp (hχ.tendsto.comp k.property)
  have hy' (k : κ') : ∀ᶠ ν in atTop, g (ψ ν) (c (equivRealProdCLM.symm
      (equivRealProdCLM (χ (y k.val (ψ ν)))))) =
      (x (ψ ν)).domain.flagPointToward (a (ψ ν)) (b k.val (ψ ν)) := by
    filter_upwards [hψ.tendsto_atTop.eventually (hy k.val), k.property.eventually hcχ]
      with ν hν hcν
    rw [ContinuousLinearEquiv.symm_apply_apply, hcν, hν]
  -- The step along `ψ`, for the chart limit and the tree read along `ψ`.
  obtain ⟨ψ', hψ', H⟩ := h (x := fun ν ↦ x (ψ ν)) (a := fun ν ↦ a (ψ ν)) (κ := κ')
    (b := fun k ν ↦ b k.val (ψ ν)) (fun k ν ↦ hab k.val _) (fun ν ↦ hg _)
    (g' := fun k ν ↦ g' k.val (ψ ν)) (fun k ν ↦ hg' k.val _) (v := fun k ↦ v k.val)
    (fun k ↦ (hv k.val).comp hψ.tendsto_atTop) hc (L.compStrictMono hψ) hη hz hzρ T
    (S.compStrictMono hψ hP) ((S.isBalanced_compStrictMono_iff hψ hP).2 hSb)
    ((S.isAttached_compStrictMono_iff hψ hP).2 hSa) hfw hfp hfu hyz hy'
  refine ⟨ψ', hψ', fun k hk ↦ ?_⟩
  -- The readings at the levels of the tree read along `ψ` are those of `S` at the steps of `ψ`.
  exact (SmoothTwoForm.BubbleTreeLevels.isLevelOrNeckLimit_compStrictMono_iff hψ hP
    (Y := fun n ↦ equivRealProdCLM (χ (y k n)))).1 (H ⟨k, hk⟩)

/-- **The children at a bubbling point of the affine chart, in the levels and necks of the tree
of a sphere component's limit, along any subsequence.** Let `σ` be a family of Floer data over the
simplex and `e : M → F` an injective `C¹` map. There is a positive function `δ₀` on the simplex
with the following property.

Let `x ν` be trajectories of one type `(σ, γx, γy, β)`, `a ν` a sphere component of each, read
through smooth diffeomorphisms `g ν` of the Riemann sphere, pseudoholomorphic for its complex
structure, and `L` a `SphereBubbleTreeLimit` of these readings with gap `η < δ₀ L.b₀`.
Let `z` be a bubbling point of `L.affine` with `|z| < L.r`, `T : BubbleLevelTree 0` a tree with
spheres `u`, and `S` a tree of spheres of the readings at `z`, balanced for `η`, attached, with a
map `f` from the levels of `S` to those of `T` that keeps the points of the levels other than the
root and the parent relation, and carries the spheres of `S` to those of `T`. Let `b k ν`, for
`k` in a countable type, be children of `a ν`, read through `g' k ν` with their node toward `a ν`
at `∞`, whose values there tend to `v k`, let `y k ν` be the point of `b k ν` on `a ν` in the
Riemann sphere, eventually, and let `ψ` be a subsequence.

Then there is a further subsequence `ψ'` along which, for every `k` whose points `y k` tend to `z`
along `ψ`, these points read in the affine chart, with the limit `v k`, are placed in `T` as
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit` says. In the neck above the root of
`S`, the composed centres of that root tend to `z`, as the points `y k` do
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_mul_scale_and_tendsto_add_smul`). In the neck above
a level `j` other than the root, the centres `S.s' j` are the readings of the composed centres of
`j` at its parent (`BubbleTreeLevels.levelCoord_of_parent_eq_some`).

Taking `ψ = id` places, along one subsequence, every child whose points tend to `z`. The limits of
`Floer.Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`
(`SphereComponentLimits.lean`) meet the bound on the gap when that theorem is given
`θ = δ₀ / 2`: their gaps are at most `θ b₀ < δ₀ b₀` at their limit point `b₀` of the simplex. -/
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
      ∀ (T : BubbleLevelTree 0) ⦃u : T.ι → OnePoint ℂ → M⦄
        (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y)))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.affine.m z)),
      S.IsBalanced η → S.IsAttached S.sphere →
      ∀ ⦃f : S.ι → T.ι⦄, (∀ j ≠ S.root, T.w (f j) = S.w j) →
      (∀ i j, S.parent j = Option.some i → T.parent (f j) = Option.some (f i)) →
      (∀ j, u (f j) = S.sphere j) →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∀ k,
        Tendsto (fun n ↦ y k (ψ n)) atTop (𝓝 (equivRealProdCLM.symm z : OnePoint ℂ)) →
        S.IsLevelOrNeckLimit T u f (ψ ∘ ψ') (fun n ↦ equivRealProdCLM (affineChart (y k n)))
          (v k) := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_pos_forall_exists_strictMono_comp_level_of_mem_Z σ (γx := γx)
    (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hab g hg g' hg' v hv δ η L hη z hz hzr T u S hSb hSa f hfw hfp
    hfu y hy ψ hψ ↦ ?_⟩
  -- The chart is the inclusion of `ℂ`, the action of the identity, with inverse `affineChart`.
  exact h hab hg hg' hv (c := fun z ↦ (z : OnePoint ℂ))
    ⟨1, fun _ ↦ (one_smul _ _).symm⟩ L.affine hη hz (mem_ball_zero_iff.2 hzr)
    (affineChart.continuousAt (by simp [affineChart_source])) (affineChart_coe _)
    ((eventually_ne_nhds (coe_ne_infty _)).mono fun _ hw ↦ coe_affineChart_of_ne_infty hw) T S
    hSb hSa hfw hfp hfu hy hψ

/-- **The children at a bubbling point of the chart at `∞`, in the levels and necks of the tree
of a sphere component's limit, along any subsequence.** Let `σ` be a family of Floer data over the
simplex and `e : M → F` an injective `C¹` map. There is a positive function `δ₀` on the simplex
with the following property.

Let `x ν`, `a ν`, `g ν` and `L` be as in
`exists_pos_forall_exists_strictMono_comp_level_of_mem_affine_Z`, with gap `η < δ₀ L.b₀`. Let
`z ≠ 0` be a bubbling point of `L.atInfty` with `|z| < L.r⁻¹`, `T : BubbleLevelTree 0` a tree
with spheres `u`, and `S` a tree of spheres at `z` of the readings of `a ν` in the chart at `∞`
(through `OnePoint.invChart.symm`), balanced for `η`, attached, with a map `f` from the levels of
`S` to those of `T` that sends the root of `S` to the point `1 / z` of the affine chart, keeps the
points of the other levels and the parent relation, and carries the spheres of `S` to those of
`T`. Let `b k ν`, `g' k ν`, `v k`, the points `y k ν` of `b k ν` on `a ν` in the Riemann sphere
and the subsequence `ψ` be as there.

Then the inverses `1 / ·` of the composed centres of the root of `S` tend to the point
`T.w (f S.root)` of `f S.root`, and there is a further subsequence `ψ'` along which, for every `k`
whose points `y k` tend to the point of `z` along `ψ`, these points read in the chart at `∞`, with
the limit `v k`, are placed in `T` as `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit`
says, and the points `y k` read in the affine chart, the coordinates of the root of `T`, tend to
`T.w (f S.root)` too.

The limits of
`Floer.Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`
(`SphereComponentLimits.lean`) meet the bound on the gap when that theorem is given
`θ = δ₀ / 2`. -/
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
      ∀ (T : BubbleLevelTree 0) ⦃u : T.ι → OnePoint ℂ → M⦄
        (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property
            (g ν (invChart.symm (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.atInfty.m z)),
      S.IsBalanced η → S.IsAttached S.sphere →
      ∀ ⦃f : S.ι → T.ι⦄, T.w (f S.root) = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹ →
      (∀ j ≠ S.root, T.w (f j) = S.w j) →
      (∀ i j, S.parent j = Option.some i → T.parent (f j) = Option.some (f i)) →
      (∀ j, u (f j) = S.sphere j) →
      Tendsto (fun n ↦ equivRealProdCLM (equivRealProdCLM.symm
          (S.s S.root n + S.ε S.root n • S.s' S.root n))⁻¹) atTop (𝓝 (T.w (f S.root))) ∧
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∀ k,
        Tendsto (fun n ↦ y k (ψ n)) atTop (𝓝 (invChart.symm (equivRealProdCLM.symm z))) →
        S.IsLevelOrNeckLimit T u f (ψ ∘ ψ') (fun n ↦ equivRealProdCLM (invChart (y k n))) (v k) ∧
          Tendsto (fun n ↦ equivRealProdCLM (affineChart (y k ((ψ ∘ ψ') n)))) atTop
            (𝓝 (T.w (f S.root))) := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_pos_forall_exists_strictMono_comp_level_of_mem_Z σ (γx := γx)
    (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hab g hg g' hg' v hv δ η L hη z hz hz₀ hzr T u S hSb hSa f hfr
    hfw hfp hfu ↦ ?_⟩
  have hzt : equivRealProdCLM.symm z ∈ (invChart (𝕜 := ℂ)).target := by simp [invChart_target]
  have hsrc : invChart.symm (equivRealProdCLM.symm z) ∈ (invChart (𝕜 := ℂ)).source :=
    invChart.map_target hzt
  -- The point `z` is not `0`, so `w ↦ 1 / w`, in real coordinates, is continuous at `z`.
  have hinv {w : ℕ → ℝ × ℝ} (hw : Tendsto w atTop (𝓝 z)) :
      Tendsto (fun n ↦ equivRealProdCLM (equivRealProdCLM.symm (w n))⁻¹) atTop
        (𝓝 (T.w (f S.root))) := by
    simpa only [Function.comp_def, TauCeti.Complex.realChart_apply, hfr] using
      (TauCeti.Complex.contDiffAt_realChart_inv hz₀ (n := 0)).continuousAt.tendsto.comp hw
  refine ⟨hinv ((S.isBubbleLevel S.root).tendsto_mul_scale_and_tendsto_add_smul
    (S.prop S.root)).2, fun y hy ψ hψ ↦ ?_⟩
  -- The chart `OnePoint.invChart.symm` is a Möbius transformation, with inverse `invChart`.
  obtain ⟨ψ', hψ', H⟩ := h hab hg hg' hv ⟨_, invChart_symm_eq_smul⟩ L.atInfty hη hz
    (mem_ball_zero_iff.2 hzr) (invChart.continuousAt hsrc) (invChart.right_inv hzt)
    (invChart.eventually_left_inverse hsrc) T S hSb hSa hfw hfp hfu hy hψ
  refine ⟨ψ', hψ', fun k hk ↦ ⟨H k hk, ?_⟩⟩
  -- The inverse of the reading in the chart at `∞` is the reading in the affine chart.
  have hw : Tendsto (fun n ↦ equivRealProdCLM (invChart (y k ((ψ ∘ ψ') n)))) atTop (𝓝 z) := by
    simpa only [Function.comp_def, invChart.right_inv hzt,
      ContinuousLinearEquiv.apply_symm_apply] using (equivRealProdCLM.continuous.tendsto _).comp
        ((invChart.continuousAt hsrc).tendsto.comp (hk.comp hψ'.tendsto_atTop))
  simpa only [ContinuousLinearEquiv.symm_apply_apply, inv_invChart] using hinv hw

end SymplecticGeometry.Floer.Trajectory

end
