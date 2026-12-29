/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Graft
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentChildren

/-!
# Where the children of a sphere component fall in a tree of its limit

Let `L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x a g` be the limit of
sphere components `a ν` of Floer trajectories `x ν`, read through diffeomorphisms `g ν` of the
Riemann sphere, and `T : SymplecticGeometry.Floer.BubbleLevelTree 0`, with spheres `u`, a tree of
`L` with its trees at the bubbling points
(`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf`, `Graft.lean`).

This file records, as one predicate `SphereBubbleTreeLimit.IsChildPlacement`, where a finite family
of children of `a ν`, with points `y k ν` on `a ν` and limits `v k`, falls in `T` along a
subsequence `φ`: there are trees `SA z` and `SB z` at the bubbling points of the two charts of
`L`, embedded in `T` as `IsBubbleLevelTreeOf.exists_affine` and
`IsBubbleLevelTreeOf.exists_atInfty` give them, such that every child falls in `T` in one of the
four ways of `BubbleLevelTree.IsChildPlace` (`LevelOrNeck.lean`) for these trees, as
`Trajectory.exists_pos_forall_exists_strictMono_isChildPlace`
(`SphereComponentChildren.lean`) finds them. All the children share the trees `SA z` and
`SB z`, so that their places can be compared in the coordinates of one level of `T`.

## Proof

The predicate persists along further subsequences, since the place of each child does
(`BubbleLevelTree.IsChildPlace.comp`).
Along a strictly monotone `χ`, it becomes the same predicate, along the whole sequence, for the
limit read along `χ` (`SphereBubbleTreeLimit.compStrictMono`) and the children read along `χ`:
the limit along `χ` has the same bubbling points, its trees are those of `L` read along `χ`, and
the place of each child carries over to them (`BubbleLevelTree.IsChildPlace.compStrictMono`,
reindexed by `BubbleLevelTree.IsChildPlace.comp_surjective`). Of the four cases of a place, only
the last two change, by
`TauCeti.SmoothTwoForm.BubbleTreeLevels.isLevelOrNeckLimit_compStrictMono_iff`.

For the existence along a further subsequence of any subsequence `ψ`, choose the trees `SA z`,
`SB z` and their embeddings from `IsBubbleLevelTreeOf.exists_affine` and
`IsBubbleLevelTreeOf.exists_atInfty`, and apply
`exists_pos_forall_exists_strictMono_isChildPlace` to them and to `ψ`.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `SphereBubbleTreeLimit.IsChildPlacement`: where a finite family of children falls in `T` along
  a subsequence;
* `SphereBubbleTreeLimit.IsChildPlacement.comp`: it persists along further subsequences;
* `SphereBubbleTreeLimit.IsChildPlacement.compStrictMono`: it carries over to the limit read along
  a subsequence;
* `exists_pos_forall_exists_strictMono_isChildPlacement`: it holds along a further subsequence of
  any subsequence.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.
-/

public section

open Filter Function OnePoint Set Topology TauCeti
open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot)
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {δ η : ℝ} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}
  {a : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}

/-- **Where a finite family of children falls in a tree of the limit, along a subsequence.** Let
`T`, with spheres `u`, be a rooted tree of bubble levels pinned at `0`, and let `y k ν`, for `k`
in a type `κ`, be points of the Riemann sphere (the points of children of `a ν` on `a ν`, read
through `g ν`), with limits `v k`. The predicate says that there are:

* for every bubbling point `z` of `L.affine` with `|z| < L.r`, a balanced, stable tree of
  attached spheres `SA z` whose root sphere takes at `∞` the value of `L.w₀` at `z`, and an
  embedding `fA z` of its levels that makes it a full subtree of `T` with its spheres
  (`IsFullSubtreeEmbedding`) and sends its root to a child of the root of `T` found at `z`;
* for every bubbling point `z` of `L.atInfty` with `|z| < L.r⁻¹`, the same `SB z`, `fB z`, the
  root sphere taking at `∞` the value of `L.w₀` at `OnePoint.invChart.symm z`, and the root
  being sent to a child of the root of `T` found at the point `1 / z` of the affine chart;

such that, along `φ`, every `y k`, with its limit `v k`, falls in `T` in one of the four ways of
`BubbleLevelTree.IsChildPlace`: it tends to `∞`; or it tends to a point `q` of `ℂ` that is not
the point of any child of the root of `T`, and `v k` is the value of the root sphere of `T` at
`q`; or it is placed in one of the trees `SA z` or `SB z` and in `T`.

These are the trees of `IsBubbleLevelTreeOf.exists_affine` and
`IsBubbleLevelTreeOf.exists_atInfty`, and the cases of
`Trajectory.exists_pos_forall_exists_strictMono_isChildPlace`, with the same trees for
all the children. -/
def IsChildPlacement (L : SphereBubbleTreeLimit e δ η x a g) (T : BubbleLevelTree 0)
    (u : T.ι → OnePoint ℂ → M) {κ : Type*} (y : κ → ℕ → OnePoint ℂ) (v : κ → M)
    (φ : ℕ → ℕ) : Prop :=
  ∃ (SA : (z : L.affine.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (a k).property (g k (equivRealProdCLM.symm y)))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val))
    (fA : ∀ z, (SA z).ι ↪ T.ι)
    (SB : (z : L.atInfty.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (a k).property
          (g k (OnePoint.invChart.symm (equivRealProdCLM.symm y))))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val))
    (fB : ∀ z, (SB z).ι ↪ T.ι),
    (∀ z, (SA z).IsBalanced η ∧ (SA z).IsStable ∧ (SA z).IsAttached (SA z).sphere ∧
      (SA z).sphere (SA z).root ∞ = L.w₀ (equivRealProdCLM.symm z.val) ∧
      T.IsFullSubtreeEmbedding u (SA z).toBubbleLevelTree (SA z).sphere (fA z) ∧
      T.parent (fA z (SA z).root) = Option.some T.root ∧ T.w (fA z (SA z).root) = z.val) ∧
    (∀ z, (SB z).IsBalanced η ∧ (SB z).IsStable ∧ (SB z).IsAttached (SB z).sphere ∧
      (SB z).sphere (SB z).root ∞ = L.w₀ (OnePoint.invChart.symm (equivRealProdCLM.symm z.val)) ∧
      T.IsFullSubtreeEmbedding u (SB z).toBubbleLevelTree (SB z).sphere (fB z) ∧
      T.parent (fB z (SB z).root) = Option.some T.root ∧
      T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹) ∧
    ∀ k, T.IsChildPlace u (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ fA z)
      (fun z ↦ (SB z).toBubbleTreeLevels) (fun z ↦ fB z) φ (y k) (v k)

variable {L : SphereBubbleTreeLimit e δ η x a g} {T : BubbleLevelTree 0}
  {u : T.ι → OnePoint ℂ → M} {κ : Type*} {y : κ → ℕ → OnePoint ℂ} {v : κ → M} {φ : ℕ → ℕ}

/-- The trees and the places of the children in `IsChildPlacement`. -/
theorem isChildPlacement_iff :
    L.IsChildPlacement T u y v φ ↔
      ∃ (SA : (z : L.affine.bubblingZ) →
          SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
            (fun k y ↦ (x k).sphereMap (a k).property (g k (equivRealProdCLM.symm y)))
            (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val))
        (fA : ∀ z, (SA z).ι ↪ T.ι)
        (SB : (z : L.atInfty.bubblingZ) →
          SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
            (fun k y ↦ (x k).sphereMap (a k).property
              (g k (OnePoint.invChart.symm (equivRealProdCLM.symm y))))
            (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val))
        (fB : ∀ z, (SB z).ι ↪ T.ι),
        (∀ z, (SA z).IsBalanced η ∧ (SA z).IsStable ∧ (SA z).IsAttached (SA z).sphere ∧
          (SA z).sphere (SA z).root ∞ = L.w₀ (equivRealProdCLM.symm z.val) ∧
          T.IsFullSubtreeEmbedding u (SA z).toBubbleLevelTree (SA z).sphere (fA z) ∧
          T.parent (fA z (SA z).root) = Option.some T.root ∧ T.w (fA z (SA z).root) = z.val) ∧
        (∀ z, (SB z).IsBalanced η ∧ (SB z).IsStable ∧ (SB z).IsAttached (SB z).sphere ∧
          (SB z).sphere (SB z).root ∞ =
            L.w₀ (OnePoint.invChart.symm (equivRealProdCLM.symm z.val)) ∧
          T.IsFullSubtreeEmbedding u (SB z).toBubbleLevelTree (SB z).sphere (fB z) ∧
          T.parent (fB z (SB z).root) = Option.some T.root ∧
          T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹) ∧
        ∀ k, T.IsChildPlace u (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ fA z)
          (fun z ↦ (SB z).toBubbleTreeLevels) (fun z ↦ fB z) φ (y k) (v k) :=
  Iff.rfl

/-- **The places of the children persist along further subsequences.** If a finite family of
children falls in `T` along `φ` (`IsChildPlacement`), it does so along `φ ∘ χ` for every `χ`
that tends to infinity, such as a strictly monotone one, with the same trees. -/
theorem IsChildPlacement.comp (h : L.IsChildPlacement T u y v φ) {χ : ℕ → ℕ}
    (hχ : Tendsto χ atTop atTop) : L.IsChildPlacement T u y v (φ ∘ χ) := by
  obtain ⟨SA, fA, SB, fB, hA, hB, hk⟩ := h
  exact ⟨SA, fA, SB, fB, hA, hB, fun k ↦ (hk k).comp hχ⟩

/-- **The places of the children, for the limit read along a subsequence.** If a family of
children falls in `T` along a strictly monotone `χ` (`IsChildPlacement`), then the same children
read along `χ` fall in `T` for the limit read along `χ` (`SphereBubbleTreeLimit.compStrictMono`),
along the whole sequence. -/
theorem IsChildPlacement.compStrictMono {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (h : L.IsChildPlacement T u y v χ) :
    (L.compStrictMono hχ).IsChildPlacement T u (fun k n ↦ y k (χ n)) v id := by
  obtain ⟨SA, fA, SB, fB, hA, hB, hk⟩ := h
  -- The limit along `χ` has the same bubbling points; its trees are those of `L` read along `χ`.
  have hA' (z : (L.compStrictMono hχ).affine.bubblingZ) : z.val ∈ L.affine.bubblingZ :=
    L.affine.compStrictMono_bubblingZ hχ ▸ z.property
  have hB' (z : (L.compStrictMono hχ).atInfty.bubblingZ) : z.val ∈ L.atInfty.bubblingZ :=
    L.atInfty.compStrictMono_bubblingZ hχ ▸ z.property
  have hP (z : ℝ × ℝ) := IsConvergentRoot.comp_strictMono (c₀ := z) hχ
  refine ⟨fun z ↦ (SA ⟨z.val, hA' z⟩).compStrictMono hχ (hP z.val), fun z ↦ fA ⟨z.val, hA' z⟩,
    fun z ↦ (SB ⟨z.val, hB' z⟩).compStrictMono hχ (hP z.val), fun z ↦ fB ⟨z.val, hB' z⟩,
    fun z ↦ ?_, fun z ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨hb, hs, ha, hr, hf, hpr, hw⟩ := hA ⟨z.val, hA' z⟩
    obtain ⟨hb', hs', ha', hr'⟩ :=
      (SA ⟨z.val, hA' z⟩).isBalanced_and_isStable_and_isAttached_compStrictMono hχ (hP z.val) hb
        hs ha
    refine ⟨hb', hs', ha', (congrFun hr' ∞).trans hr, ?_⟩
    simpa only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels,
      SmoothTwoForm.BubbleTreeLevels.compStrictMono_toBubbleLevelTree,
      SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere] using ⟨hf, hpr, hw⟩
  · obtain ⟨hb, hs, ha, hr, hf, hpr, hw⟩ := hB ⟨z.val, hB' z⟩
    obtain ⟨hb', hs', ha', hr'⟩ :=
      (SB ⟨z.val, hB' z⟩).isBalanced_and_isStable_and_isAttached_compStrictMono hχ (hP z.val) hb
        hs ha
    refine ⟨hb', hs', ha', (congrFun hr' ∞).trans hr, ?_⟩
    simpa only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels,
      SmoothTwoForm.BubbleTreeLevels.compStrictMono_toBubbleLevelTree,
      SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere] using ⟨hf, hpr, hw⟩
  -- The places along `χ` are places of the children read along `χ`, along `id`, for the trees
  -- read along `χ`, indexed by the bubbling points of the limit along `χ`. The predicate takes
  -- the trees of levels of the trees of spheres read along `χ`; these are the trees of levels
  -- read along `χ` by definition (`BubbleTreeSpheres.compStrictMono_toBubbleTreeLevels`), and a
  -- rewrite is not possible here, since the types of the maps of levels depend on the trees.
  exact ((hk k).compStrictMono hχ (fun z ↦ hP z.val) (fun z ↦ hP z.val)).comp_surjective
    (eA := fun z ↦ ⟨z.val, hA' z⟩)
    (fun z ↦ ⟨⟨z.val, (L.affine.compStrictMono_bubblingZ hχ).symm ▸ z.property⟩, rfl⟩)
    (eB := fun z ↦ ⟨z.val, hB' z⟩)
    (fun z ↦ ⟨⟨z.val, (L.atInfty.compStrictMono_bubblingZ hχ).symm ▸ z.property⟩, rfl⟩)

end SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

namespace SymplecticGeometry.Floer.Trajectory

open Metric NodalGluing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (σ : JHSimplex ω n)
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **Where the children of a sphere component fall in a tree of its limit, along a further
subsequence of any subsequence.** Let `σ` be a family of Floer data over the simplex and
`e : M → F` an injective `C¹` map. There is a positive function `δ₀` on the simplex with the
following property.

Let `x ν` be trajectories of one type `(σ, γx, γy, β)`, `a ν` a sphere component of each, read
through smooth diffeomorphisms `g ν` of the Riemann sphere, pseudoholomorphic for its complex
structure, and `L` a `SphereBubbleTreeLimit` of these readings with gap `η < δ₀ L.b₀`, such that
`0` is not a bubbling point of the chart at `∞`. Let `T`, with spheres `u`, be a tree of `L` with
its trees at the bubbling points (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`). Let `b k ν`, for
`k` in a finite type, be children of `a ν`, read through `g' k ν` with their node toward `a ν` at
`∞`, whose values there tend to `v k`, and let `y k ν` be the point of `b k ν` on `a ν`, read
through `g ν`, eventually.

Then every strictly monotone `ψ` has a strictly monotone `ψ'` such that the children fall in `T`
along `ψ ∘ ψ'` (`SphereBubbleTreeLimit.IsChildPlacement`). -/
theorem exists_pos_forall_exists_strictMono_isChildPlacement {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type*⦄ [Finite κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν)) →
      ∀ ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic OnePoint.almostComplexStructure
        OnePoint.almostComplexStructure (g ν)) →
      ∀ ⦃g' : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ k ν, g' k ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (b k ν))).2) →
      ∀ ⦃v : κ → M⦄, (∀ k, Tendsto (fun ν ↦ (x ν).sphereMap (b k ν).property (g' k ν ∞)) atTop
        (𝓝 (v k))) →
      ∀ ⦃δ η : ℝ⦄ (L : SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy)
        (β := fun _ ↦ β) e δ η x a g), η < δ₀ L.b₀ → (0 : ℝ × ℝ) ∉ L.atInfty.Z →
      ∀ ⦃T : BubbleLevelTree 0⦄ ⦃u : T.ι → OnePoint ℂ → M⦄, L.IsBubbleLevelTreeOf T u →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ L.IsChildPlacement T u y v (ψ ∘ ψ') := by
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_isChildPlace σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hab g hg g' hg' v hv δ η L hη hL0 T u hT y hy ψ hψ ↦ ?_⟩
  choose SA hSAb hSAs hSAa hSAr fA hfA hrA hwA using
    fun z : L.affine.bubblingZ ↦ hT.exists_affine z.val z.property
  choose SB hSBb hSBs hSBa hSBr fB hfB hrB hwB using
    fun z : L.atInfty.bubblingZ ↦ hT.exists_atInfty z.val z.property
  obtain ⟨-, H'⟩ := H hab hg hg' hv L hη hL0 T hT.sphere_root SA hSAb hSAa (fun z ↦ fA z)
    (fun z ↦ (hfA z).toIsLevelMap) SB hSBb hSBa (fun z ↦ fB z) hwB (fun z ↦ (hfB z).toIsLevelMap)
    hT.w_of_parent_eq_some_root
  obtain ⟨ψ', hψ', hk⟩ := H' hy hψ
  exact ⟨ψ', hψ', SA, fA, SB, fB,
    fun z ↦ ⟨hSAb z, hSAs z, hSAa z, hSAr z, hfA z, hrA z, hwA z⟩,
    fun z ↦ ⟨hSBb z, hSBs z, hSBa z, hSBr z, hfB z, hrB z, hwB z⟩, hk⟩

end SymplecticGeometry.Floer.Trajectory

end
