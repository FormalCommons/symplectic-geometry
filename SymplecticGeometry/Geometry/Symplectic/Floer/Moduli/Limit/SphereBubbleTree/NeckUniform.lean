/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSubsequence
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Neck
import SymplecticGeometry.Topology.MetricSpace.Pseudo.Subsequence

/-!
# The necks of the trees of spheres of a sphere component's limit have small images

Let `a ν` be sphere components of Floer trajectories `x ν`, read through smooth diffeomorphisms
`g ν` of the Riemann sphere, pseudoholomorphic for its complex structure, and the restriction `c`
to `ℂ` of a Möbius transformation, in the real coordinates `Complex.equivRealProdCLM`. Let `L` be
a `SymplecticGeometry.Floer.ChartBubbleTreeLimit` of these readings, `z` a bubbling point of `L`
in its disc, and `T` a balanced tree of spheres of the readings at `z`, attached to each other,
as `SymplecticGeometry.Floer.ChartBubbleTreeLimit.hasAttachedBubbleTree` gives. For a gap of `L`
below a threshold that depends only on `σ`, `e` and the structure `J₀` of `L`, this file shows
that the readings map the neck annuli of `T` into small balls, measured through `e`, uniformly in
the point of the annulus, for all large `ν`:

* the root neck: the points `y` with `dist y z ≤ ρ` whose reading at the root of `T` has norm at
  least `C` are mapped near the value of the root sphere at `∞`;
* the neck below a level `j` with parent `i`: the points whose reading at `i` lies within `ρ` of
  the point `T.w j` at which `j` is found, and whose reading at `j` has norm at least `C`, are
  mapped near the value of the sphere of `j` at `∞`.

Every `ρ > 0` small enough and `C` large enough serve, so the radii can be taken together with
any other condition of the same kind, such as the separation of the discs about the bubbling
points along which a sphere is cut. For a sphere component's limit
`L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x a g`, the two charts are
`L.affine`, with `c` the inclusion of `ℂ`, and `L.atInfty`, with `c = OnePoint.invChart.symm`;
`J₀ = σ.J L.b₀`, so that the threshold for the gap becomes a positive function of `L.b₀`; and the
trees are those of `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.exists_affine` and
`exists_atInfty`, whose root spheres take at `∞` the value of `L.w₀` at the bubbling point. The
limits of
`Floer.Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`
meet such a bound, since that theorem bounds the gap by any positive function of `b₀`.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_eventually_forall_dist_lt_sphere_root_of_chartBubbleTreeLimit`: the root
  neck;
* `exists_pos_forall_eventually_forall_dist_lt_sphere_of_parent_eq_some`: the neck below one
  level;
* `exists_pos_forall_eventually_forall_dist_lt_of_chartBubbleTreeLimit`: one threshold for the
  gap, and radii `ρ` and `C` that serve for the root neck and for the necks below all the levels
  of `T` at once;
* `exists_pos_forall_eventually_forall_dist_lt_of_sphereBubbleTreeLimit`: the same for the trees
  at the bubbling points of both charts of a `SphereBubbleTreeLimit`, with a threshold that is a
  positive function of the limit point `L.b₀` of the simplex.

## Proof

The radii are found by contradiction
(`Metric.eventually_nhdsGT_eventually_atTop_eventually_forall_dist_lt`): if, for each `m`, the
annulus for `ρ = 1 / (m + 1)` and `C = m` held a point mapped at least `ε` away for infinitely
many `ν`, these points along a subsequence would be moving points in the neck, whose values tend
to the attaching point by the library's pointwise statements
`Floer.JHSimplex.exists_pos_forall_tendsto_sphere_root_of_chartBubbleTreeLimit` and
`Floer.JHSimplex.exists_pos_forall_tendsto_sphere_of_parent_eq_some_onePoint`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/SphereBubbleTree/Neck.lean`), applied
to the subsequence of the spheres, the limit `L.compStrictMono` and the tree `T.compStrictMono`.
Their thresholds do not depend on the spheres, so one threshold serves for every subsequence. The
tree has finitely many levels, so one `ρ` and one `C` serve for all of them.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function OnePoint Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold
open SymplecticGeometry (IsConvergentRoot)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The root neck of a tree of a limit in one chart has a small image.** Let `σ` be a family of
Floer data over the simplex and `e : M → F` an injective `C¹` map. There is `δ₀ > 0` with the
following property. Let `x ν` be trajectories and `a ν` a sphere component of each, read through
smooth diffeomorphisms `g ν` of the Riemann sphere, pseudoholomorphic for its complex structure,
and the restriction `c` to `ℂ` of a Möbius transformation. Let `L` be a `ChartBubbleTreeLimit` of
these readings, for a structure `J₀` and a gap `η < δ₀`, `z` a bubbling point of `L` in its disc,
and `T` a balanced tree of spheres of the readings at `z`, with centres `0`, scales `1` and the
mass of `z`. Then, for every `ε > 0`, every small enough `ρ > 0` and every large enough `C`, for
all large `ν`, every point `y` with `dist y z ≤ ρ` whose reading at the root of `T` has norm at
least `C` is mapped by the reading of `a ν` within `ε` of the root sphere at `∞`, measured
through `e`. -/
theorem exists_pos_forall_eventually_forall_dist_lt_sphere_root_of_chartBubbleTreeLimit
    (σ : JHSimplex ω n) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ > 0, ∀ ⦃γx : ℕ → periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
      ⦃γy : ℕ → periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : ∀ ν, CylinderClass (periodicSolutionLoop (γy ν)) (periodicSolutionLoop (γx ν))⦄
      ⦃x : ∀ ν, Trajectory σ (γx ν) (γy ν) (β ν)⦄
      ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g ν)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ A : GL (Fin 2) ℂ, ∀ z, c z = A • (z : OnePoint ℂ)) →
      ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃δ η : ℝ⦄ ⦃v₀ : ℂ → M⦄ ⦃ρ₀ : ℝ⦄
        (L : ChartBubbleTreeLimit ω J₀ e δ η
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y)))) v₀ ρ₀),
      η < δ₀ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.bubblingZ →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.m z), T.IsBalanced η →
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ ν in atTop, ∀ y,
        dist y z ≤ ρ → C ≤ ‖T.levelCoord T.root ν y‖ →
        dist (e ((x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y)))))
          (e (T.sphere T.root ∞)) < ε := by
  obtain ⟨δ₀, hδ₀, hroot⟩ :=
    JHSimplex.exists_pos_forall_tendsto_sphere_root_of_chartBubbleTreeLimit σ he he_inj
  refine ⟨δ₀, hδ₀, fun γx γy β x a g hg c hc J₀ δ η v₀ ρ₀ L hη z hz T hT ε hε ↦ ?_⟩
  refine Metric.eventually_nhdsGT_eventually_atTop_eventually_forall_dist_lt
    (r := fun _ y ↦ y) (s := fun ν y ↦ ‖T.levelCoord T.root ν y‖) (fun φ hφ y hy hy' ↦ ?_) hε
  -- Along `φ`, `T` is a balanced tree of the readings of the spheres of `x ∘ φ`.
  have hP := IsConvergentRoot.comp_strictMono (c₀ := z) hφ
  have hlim := hroot
    (w := fun m p ↦ (x (φ m)).sphereMap (a (φ m)).property (g (φ m) p))
    (fun m ↦ ((x (φ m)).contMDiff_sphereMap (a (φ m)).property).comp (g (φ m)).contMDiff)
    (fun m ↦ ((x (φ m)).isPseudoholomorphic_sphereMap (a (φ m)).property).comp (hg (φ m))) hc
    (L.compStrictMono hφ) hη (by rwa [ChartBubbleTreeLimit.compStrictMono_bubblingZ])
    (T.compStrictMono hφ hP) ((T.isBalanced_compStrictMono_iff hφ hP).2 hT) hy
    ((T.tendsto_norm_levelCoord_compStrictMono_iff hφ hP).2 hy')
  rwa [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere] at hlim

/-- **The neck below a level of a tree of a limit in one chart has a small image.** Let `σ` be a
family of Floer data over the simplex, `e : M → F` an injective `C¹` map and `J₀` a structure on
`M`. There is `δ₀ > 0` with the following property. Let `x ν` be trajectories and `a ν` a sphere
component of each, read through smooth diffeomorphisms `g ν` of the Riemann sphere,
pseudoholomorphic for its complex structure, and the restriction `c` to `ℂ` of a Möbius
transformation. Let `L` be a `ChartBubbleTreeLimit` of these readings, for `J₀` and a gap
`η < δ₀`, `z` a bubbling point of `L` in its disc, `T` a balanced tree of spheres of the readings
at `z`, with centres `0`, scales `1` and the mass of `z`, and `i`, `j` levels with
`T.parent j = some i`. Then, for every `ε > 0`, every small enough `ρ > 0` and every large enough
`C`, for all large `ν`, every point whose reading at `i` lies within `ρ` of `T.w j` and whose
reading at `j` has norm at least `C` is mapped by the reading of `a ν` within `ε` of the sphere of
`i` at `T.w j`, measured through `e`. When the spheres of `T` are attached to each other, that is
the sphere of `j` at `∞`. -/
theorem exists_pos_forall_eventually_forall_dist_lt_sphere_of_parent_eq_some
    (σ : JHSimplex ω n) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (J₀ : SmoothAlmostComplexStructure I M) :
    ∃ δ₀ > 0, ∀ ⦃γx : ℕ → periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
      ⦃γy : ℕ → periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : ∀ ν, CylinderClass (periodicSolutionLoop (γy ν)) (periodicSolutionLoop (γx ν))⦄
      ⦃x : ∀ ν, Trajectory σ (γx ν) (γy ν) (β ν)⦄
      ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g ν)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ A : GL (Fin 2) ℂ, ∀ z, c z = A • (z : OnePoint ℂ)) →
      ∀ ⦃δ η : ℝ⦄ ⦃v₀ : ℂ → M⦄ ⦃ρ₀ : ℝ⦄
        (L : ChartBubbleTreeLimit ω J₀ e δ η
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y)))) v₀ ρ₀),
      η < δ₀ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.bubblingZ →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.m z), T.IsBalanced η →
      ∀ ⦃i j : T.ι⦄, T.parent j = Option.some i →
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ ν in atTop, ∀ y,
        dist (T.levelCoord i ν y) (T.w j) ≤ ρ → C ≤ ‖T.levelCoord j ν y‖ →
        dist (e ((x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y)))))
          (e (T.sphere i (equivRealProdCLM.symm (T.w j)))) < ε := by
  -- The bubbling points of `L` lie in the disc of radius `2`.
  obtain ⟨δ₀, hδ₀, hpar⟩ :=
    JHSimplex.exists_pos_forall_tendsto_sphere_of_parent_eq_some_onePoint σ he he_inj J₀ 2
  refine ⟨δ₀, hδ₀, fun γx γy β x a g hg c hc δ η v₀ ρ₀ L hη z hz T hT i j hij ε hε ↦ ?_⟩
  refine Metric.eventually_nhdsGT_eventually_atTop_eventually_forall_dist_lt
    (r := fun ν y ↦ T.levelCoord i ν y) (s := fun ν y ↦ ‖T.levelCoord j ν y‖)
    (fun φ hφ y hy hy' ↦ ?_) hε
  -- Along `φ`, `T` is a balanced tree of the readings of the spheres of `x ∘ φ`.
  have hP := IsConvergentRoot.comp_strictMono (c₀ := z) hφ
  have hlim := hpar
    (w := fun m p ↦ (x (φ m)).sphereMap (a (φ m)).property (g (φ m) p))
    (fun m ↦ ((x (φ m)).contMDiff_sphereMap (a (φ m)).property).comp (g (φ m)).contMDiff)
    (fun m ↦ ((x (φ m)).isPseudoholomorphic_sphereMap (a (φ m)).property).comp (hg (φ m))) hc
    hη (L.subset_ball (ChartBubbleTreeLimit.mem_Z_of_mem_bubblingZ hz))
    (T.compStrictMono hφ hP) ((T.isBalanced_compStrictMono_iff hφ hP).2 hT) hij (y := y)
    (by rw [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_w,
      SmoothTwoForm.BubbleTreeSpheres.tendsto_levelCoord_compStrictMono_iff]; exact hy)
    ((T.tendsto_norm_levelCoord_compStrictMono_iff hφ hP).2 hy')
  rwa [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere,
    SmoothTwoForm.BubbleTreeSpheres.compStrictMono_w] at hlim

/-- **The necks of a tree of a limit in one chart have small images.** Let `σ` be a family of
Floer data over the simplex, `e : M → F` an injective `C¹` map and `J₀` a structure on `M`. There
is `δ₀ > 0` with the following property. Let `x ν` be trajectories and `a ν` a sphere component
of each, read through smooth diffeomorphisms `g ν` of the Riemann sphere, pseudoholomorphic for
its complex structure, and the restriction `c` to `ℂ` of a Möbius transformation. Let `L` be a
`ChartBubbleTreeLimit` of these readings, for `J₀` and a gap `η < δ₀`, `z` a bubbling point of
`L` in its disc, and `T` a balanced tree of spheres of the readings at `z`, with centres `0`,
scales `1` and the mass of `z`, whose spheres are attached to each other. Then, for every
`ε > 0`, every small enough `ρ > 0` and every large enough `C`, for all large `ν`, the reading
of `a ν` maps, within `ε` measured through `e`:

* every point `y` with `dist y z ≤ ρ` whose reading at the root of `T` has norm at least `C` near
  the root sphere at `∞`;
* for all levels `i`, `j` with `T.parent j = some i`, every point whose reading at `i` lies within
  `ρ` of `T.w j` and whose reading at `j` has norm at least `C` near the sphere of `j` at `∞`. -/
theorem exists_pos_forall_eventually_forall_dist_lt_of_chartBubbleTreeLimit
    (σ : JHSimplex ω n) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (J₀ : SmoothAlmostComplexStructure I M) :
    ∃ δ₀ > 0, ∀ ⦃γx : ℕ → periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
      ⦃γy : ℕ → periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : ∀ ν, CylinderClass (periodicSolutionLoop (γy ν)) (periodicSolutionLoop (γx ν))⦄
      ⦃x : ∀ ν, Trajectory σ (γx ν) (γy ν) (β ν)⦄
      ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g ν)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ A : GL (Fin 2) ℂ, ∀ z, c z = A • (z : OnePoint ℂ)) →
      ∀ ⦃δ η : ℝ⦄ ⦃v₀ : ℂ → M⦄ ⦃ρ₀ : ℝ⦄
        (L : ChartBubbleTreeLimit ω J₀ e δ η
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y)))) v₀ ρ₀),
      η < δ₀ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.bubblingZ →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.m z),
      T.IsBalanced η → T.IsAttached T.sphere →
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ ν in atTop,
        (∀ y, dist y z ≤ ρ → C ≤ ‖T.levelCoord T.root ν y‖ →
          dist (e ((x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y)))))
            (e (T.sphere T.root ∞)) < ε) ∧
        ∀ ⦃i j : T.ι⦄, T.parent j = Option.some i → ∀ y,
          dist (T.levelCoord i ν y) (T.w j) ≤ ρ → C ≤ ‖T.levelCoord j ν y‖ →
          dist (e ((x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y)))))
            (e (T.sphere j ∞)) < ε := by
  obtain ⟨δ₁, hδ₁, hroot⟩ :=
    exists_pos_forall_eventually_forall_dist_lt_sphere_root_of_chartBubbleTreeLimit σ he he_inj
  obtain ⟨δ₂, hδ₂, hpar⟩ :=
    exists_pos_forall_eventually_forall_dist_lt_sphere_of_parent_eq_some σ he he_inj J₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun γx γy β x a g hg c hc δ η v₀ ρ₀ L hη z hz T hT hTa ε hε ↦ ?_⟩
  -- The neck below each level, with the sphere of `j` at `∞` as the attaching point.
  have hchild (i j : T.ι) : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ ν in atTop,
      T.parent j = Option.some i → ∀ y,
        dist (T.levelCoord i ν y) (T.w j) ≤ ρ → C ≤ ‖T.levelCoord j ν y‖ →
        dist (e ((x ν).sphereMap (a ν).property (g ν (c (equivRealProdCLM.symm y)))))
          (e (T.sphere j ∞)) < ε := by
    by_cases hij : T.parent j = Option.some i
    · rw [BubbleLevelTree.isAttached_iff.1 hTa hij]
      exact (hpar hg hc L (hη.trans_le (min_le_right _ _)) hz T hT hij hε).mono fun _ h ↦
        h.mono fun _ h ↦ h.mono fun _ h _ ↦ h
    · exact .of_forall fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ h ↦ absurd h hij
  -- The tree has finitely many levels, so one `ρ` and one `C` serve for all of them.
  filter_upwards [hroot hg hc L (hη.trans_le (min_le_left _ _)) hz T hT hε,
    eventually_all.2 fun i ↦ eventually_all.2 (hchild i)] with ρ hρr hρc
  filter_upwards [hρr, eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ hρc i j] with C hCr hCc
  filter_upwards [hCr, eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ hCc i j] with ν hνr hνc
  exact ⟨hνr, fun i j hij ↦ hνc i j hij⟩

/-- **The necks of the trees of a sphere component's limit have small images.** Let `σ` be a
family of Floer data over the simplex and `e : M → F` an injective `C¹` map. There is a positive
function `δ₀` on the simplex with the following property. Let `x ν` be trajectories and `a ν` a
sphere component of each, read through smooth diffeomorphisms `g ν` of the Riemann sphere,
pseudoholomorphic for its complex structure, and let `L` be a `SphereBubbleTreeLimit` of these
components with gap `η < δ₀ L.b₀`. Let `z` be a bubbling point of `L.affine` with `|z| < L.r`, or
of `L.atInfty` with `|z| < L.r⁻¹`, and `S` a tree of spheres of the readings of `a ν` in that
chart at `z`, balanced for `η` and attached, as `IsBubbleLevelTreeOf.exists_affine` and
`IsBubbleLevelTreeOf.exists_atInfty` give. Then, for every `ε > 0`, every small enough `ρ > 0` and
every large enough `C`, for all large `ν`, the reading of `a ν` in that chart maps, within `ε`
measured through `e`, every point `y` with `dist y z ≤ ρ` whose reading at the root of `S` has
norm at least `C` near the root sphere of `S` at `∞`, and, for all levels `i`, `j` of `S` with
`S.parent j = some i`, every point whose reading at `i` lies within `ρ` of `S.w j` and whose
reading at `j` has norm at least `C` near the sphere of `j` at `∞`. -/
theorem exists_pos_forall_eventually_forall_dist_lt_of_sphereBubbleTreeLimit
    (σ : JHSimplex ω n) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
      ⦃γy : ℕ → periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : ∀ ν, CylinderClass (periodicSolutionLoop (γy ν)) (periodicSolutionLoop (γx ν))⦄
      ⦃x : ∀ ν, Trajectory σ (γx ν) (γy ν) (β ν)⦄
      ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g ν)) →
      ∀ ⦃δ η : ℝ⦄ (L : SphereBubbleTreeLimit e δ η x a g), η < δ₀ L.b₀ →
      (∀ ⦃z : ℝ × ℝ⦄, z ∈ L.affine.bubblingZ →
        ∀ S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
            (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y)))
            (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.affine.m z),
        S.IsBalanced η → S.IsAttached S.sphere →
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ ν in atTop,
          (∀ y, dist y z ≤ ρ → C ≤ ‖S.levelCoord S.root ν y‖ →
            dist (e ((x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y))))
              (e (S.sphere S.root ∞)) < ε) ∧
          ∀ ⦃i j : S.ι⦄, S.parent j = Option.some i → ∀ y,
            dist (S.levelCoord i ν y) (S.w j) ≤ ρ → C ≤ ‖S.levelCoord j ν y‖ →
            dist (e ((x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y))))
              (e (S.sphere j ∞)) < ε) ∧
      ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.atInfty.bubblingZ →
        ∀ S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
            (fun ν y ↦ (x ν).sphereMap (a ν).property
              (g ν (invChart.symm (equivRealProdCLM.symm y))))
            (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.atInfty.m z),
        S.IsBalanced η → S.IsAttached S.sphere →
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ ν in atTop,
          (∀ y, dist y z ≤ ρ → C ≤ ‖S.levelCoord S.root ν y‖ →
            dist (e ((x ν).sphereMap (a ν).property
                (g ν (invChart.symm (equivRealProdCLM.symm y)))))
              (e (S.sphere S.root ∞)) < ε) ∧
          ∀ ⦃i j : S.ι⦄, S.parent j = Option.some i → ∀ y,
            dist (S.levelCoord i ν y) (S.w j) ≤ ρ → C ≤ ‖S.levelCoord j ν y‖ →
            dist (e ((x ν).sphereMap (a ν).property
                (g ν (invChart.symm (equivRealProdCLM.symm y)))))
              (e (S.sphere j ∞)) < ε := by
  -- The threshold for the structure `σ.J b` at each point `b` of the simplex.
  choose δ₀ hδ₀ h using fun b : orderPolytope (Fin n) ↦
    exists_pos_forall_eventually_forall_dist_lt_of_chartBubbleTreeLimit
      σ he he_inj (σ.J b)
  refine ⟨δ₀, hδ₀, fun γx γy β x a g hg δ η L hη ↦ ⟨fun z hz S hSb hSa ε hε ↦ ?_,
    fun z hz S hSb hSa ε hε ↦ ?_⟩⟩
  · -- The affine chart is the inclusion of `ℂ`, the action of the identity.
    exact h L.b₀ hg (c := fun z ↦ (z : OnePoint ℂ)) ⟨1, fun _ ↦ (one_smul _ _).symm⟩ L.affine hη
      hz S hSb hSa hε
  · -- The chart at `∞` is the action of the matrix that swaps the two coordinates.
    exact h L.b₀ hg (c := invChart.symm) ⟨_, invChart_symm_eq_smul⟩ L.atInfty hη hz S hSb hSa hε

end SymplecticGeometry.Floer.Trajectory

end
