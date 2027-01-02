/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeLevelSources
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreePseudoholomorphic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.ChildTrees
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Graft
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeContraction
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeHang.LevelSources
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.AllNeckTreeSpheres
import SymplecticGeometry.Topology.Compactification.OnePoint.Basic

/-!
# One sphere component's limit, merged with the trees of its children

Let `a ν` be a sphere component of Floer trajectories `x ν`, with a limit
`L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit` that does not bubble at `∞`, and
let each of its children `b k ν`, finitely many, come with a tree `S k` of attached spheres `V k`,
stable, whose root sphere takes at `∞` the limit `v k` of the values of the child at its node
toward `a ν`. This file gives, along a subsequence, one tree of attached spheres made of all of
these: one step of the merge of the limits of all the sphere components into a tree.

It starts from a tree `T` of `L`, with root sphere `L.w₀` and the trees of the bubbling points of
both charts hanging from the root (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), such as
`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`
(`Graft.lean`) gives; the theorem takes `T` as given, so that a caller can fix one tree of `L`
for all its uses. It composes two results:

* `Trajectory.exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees`
  (`ChildTrees.lean`): the trees `S k` placed in `T`. A child whose point on `a ν` tends to a point
  of the root level of `T` or of another of its levels that does not bubble is grafted there, under
  constant levels where several children meet; a child whose point falls into a neck of `T` is put
  in that neck, under constant levels;
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_root_contraction`: the root of the result is
  erased when its sphere, `L.w₀`, is constant and it has fewer than two children. The other levels
  are stable already, and the trees `S k` pass to the new tree by
  `SymplecticGeometry.Floer.BubbleLevelTree.exists_embedding_comp_eq`.

The first result also says where each level of the tree with the children placed comes from: a
level of `T`, a level of some `S k`, or a constant level of a tree of rescaled differences
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`), either of the points of the children
that meet at one point of a level of `T`, or of the centre of a neck of `T` and the points of the
children that fall into it. `BubbleLevelTree.LevelsAndNecksSplice.exists_levelSources`
records this account as `SymplecticGeometry.Floer.BubbleLevelTree.LevelSources`, with the
level of `T` at which each of these trees sits, which its points are read at, and the embeddings
of its constant levels, whose parents and bubbling points it keeps. This account is
`SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice.IsSplice.levelSources`
(`BubbleTreeHang/LevelSources.lean`), whose hypothesis that the constant levels of a tree hung at a
point of a level of `T` are not levels of `T` is
`SymplecticGeometry.Floer.BubbleLevelTree.HangAndSplice.ιP_ne_ιT`, passed by
`SymplecticGeometry.Floer.BubbleLevelTree.LevelSources.mono` to the trees `S k` indexed by the
placed children together, and to the readings at each level of the points of all these
children. The contraction is injective, keeps parents and misses at
most the root, so the account passes to the new tree by
`SymplecticGeometry.Floer.BubbleLevelTree.LevelSources.comap`; only the root of `T` can
be lost, and only when `L.w₀` is constant.

Every child is placed. The theorem assumes that the points `y k ν` of the children, read through
`g ν`, eventually lie in the open unit disc of the affine chart, as
`Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`
(`SphereComponentLimits/Exists.lean`) arranges. The first result places every child whose point
does not tend to `∞`, the node of `a ν` toward its parent; a point that stays in the closed unit
disc does not tend to `∞`, so no child is left out, and the new tree holds the trees of all the
children.

A child whose tree has a constant root sphere needs no special treatment: that root has at least
two children by the stability of `S k`, and stays so in the new tree. Only the root of the new
tree can be constant with fewer than two children, and it is erased as above; then the new root
sphere is no longer `L.w₀`, but it takes the same value at `∞`. If the new tree had a single
level with a constant sphere, nothing is erased and that level is the whole tree.

## Main results

* `BubbleLevelTree.LevelsAndNecksSplice.exists_levelSources`: where each level of the tree with
  the children placed comes from, as `BubbleLevelTree.LevelSources`.
* `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children`: when the points of
  the children eventually lie in the open unit disc, the tree of one sphere component's limit
  with the trees of its children: its spheres are attached, and smooth and pseudoholomorphic
  when those of the children's trees are; its root sphere is `L.w₀` or has the value of `L.w₀`
  at `∞`, every constant level has at least two children, and the tree of every child is a full
  subtree.
  Moreover, for any given tree of `L` with its trees at the bubbling points
  (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), the non-constant spheres of the new tree are
  those of the given tree and of the trees of the children, with the same maps, and so the sum
  over the spheres of the new tree of any function on maps that vanishes on constant maps is its
  sum over the spheres of the given tree plus its sums over the spheres of the trees of the
  children. For the energy, with
  `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy`, this says that the energies of the
  spheres of the new tree add up to the energy of `L.w₀`, the masses of its bubbling points and
  the energies of the trees of the children. Finally, each level of the new tree is a level of
  the given tree, a level of the tree of one of the children, or a constant level of a tree of
  rescaled differences, sitting at a level of the given tree, of the points of the children on
  the component, or of these and the centre of a neck below that level, read through `g ν` and the
  coordinates of that level. A tree whose base point is the bubbling point of a child of its level
  has the centre of that child among its points, and where one of its points other than that
  centre is the reading of the point of a child of the component, the reading of that point at
  the child level tends to `∞` in norm.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer.BubbleLevelTree.LevelsAndNecksSplice

variable {M : Type} [TopologicalSpace M] {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M}
  {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ} {p : T.ι → ℕ → ℝ × ℝ} {κ : Type}
  {y : κ → ℕ → OnePoint ℂ} {v : κ → M} {S : κ → BubbleLevelTree 0}
  {V : ∀ k, (S k).ι → OnePoint ℂ → M}

/-- **Where each level of the tree with the children put in comes from.** The tree
`C.hang.splicedTree (S ·)` of `C`, with its spheres `C.hang.splicedSphere (V ·)`, has
an account of its levels (`LevelSources`) along `C.hang.φ` with every level of `T`, sent to the
image of its image in `C.hang.R`; with the trees `S k` of the children of `C.s` and `C.t`, by
their embeddings `spliceAllNeckTreesEmbedding`; and with the trees of rescaled differences
`C.hang.P k` and those in the necks. The points of a tree at a level `c` of `T` are readings
`Rd c (C.φ ν) (y j (C.φ ν))` at `c` of the points of children `j` of `C.s` or `C.t`, and centres
`p c' (C.φ ν)` of children `c'` of `c` in `T`. A tree at a level of `T` whose base point is the
bubbling point `T.w c₁` of a child `c₁` of that level has the centres `p c₁ (C.φ ν)` among its
points. Such a tree is the neck tree above `c₁`. When the points of the children are eventually
finite, then at the indices where a point of it other than the centre of `c₁` is the reading at
`c` of the point of a child `j`, the readings `Rd c₁ (C.φ ν) (y j (C.φ ν))` of that point at
`c₁` tend to `∞` in norm. The centre of `c₁` itself is left out: nothing keeps a child on the
level `c₁` from having its reading at `c` equal to that centre infinitely often, while its readings
at `c₁` converge. The account is `HangAndSplice.IsSplice.levelSources` of `C.hang`, with every
level of `T`. -/
theorem exists_levelSources [DecidableEq κ] (C : T.LevelsAndNecksSplice u Rd p y v S V)
    (hy : ∀ j, ∀ᶠ ν in atTop, y j ν ≠ ∞) :
    ∃ C' : (C.hang.splicedTree fun a : C.t ↦ S a).LevelSources
        (C.hang.splicedSphere fun a : C.t ↦ V a)
        T u (fun k : {k // k ∈ C.s ∪ C.t} ↦ S k)
        (fun k ↦ C.hang.R.spliceAllNeckTreesEmbedding (C.hang.ιT ∘ C.nt) C.hang.hleaf S C.hang.ιS
          ⟨k, Finset.mem_union.1 k.property⟩) C.hang.φ
        (fun c ↦ {z | (∃ j ∈ C.s ∪ C.t, z = fun ν ↦ Rd c (C.φ ν) (y j (C.φ ν))) ∨
          ∃ c', T.parent c' = Option.some c ∧ z = fun ν ↦ p c' (C.φ ν)}),
      (∀ c, ∃ hc : c ∈ C'.D, C'.ιT ⟨c, hc⟩ =
        C.hang.splicedInl (fun a : C.t ↦ S a) (C.hang.ιT c)) ∧
      (∀ k c₁, T.parent c₁ = Option.some (C'.level k) → C'.wP k = T.w c₁ →
        ∃ i, C'.zP k i = fun ν ↦ p c₁ (C.φ ν)) ∧
      ∀ k c₁, T.parent c₁ = Option.some (C'.level k) → C'.wP k = T.w c₁ → ∀ i j,
        Tendsto (fun ν ↦ ‖Rd c₁ (C.φ ν) (y j (C.φ ν))‖)
          (atTop ⊓ 𝓟 {ν | C'.zP k i ν = Rd (C'.level k) (C.φ ν) (y j (C.φ ν)) ∧
            C'.zP k i ν ≠ p c₁ (C.φ ν)}) atTop := by
  classical
  have hdisj := C.hang.ιP_ne_ιT C.isLevelsAndNecks.isLevelData
  have hq := C.isLevelsAndNecks.isLevelData.w_ne
  have hm := C.isLevelsAndNecks.parent_eq
  -- A tree at the bubbling point of a child `c₁` is the neck tree above `c₁`. A point of it other
  -- than the centre of `c₁` is the reading of a child `a` of that neck; where the reading of `j`
  -- agrees with it, `j` and `a` have the same point, since the readings are eventually injective
  -- on the finite points, and the readings of `a` at `c₁` tend to `∞` in norm.
  have hdiv : ∀ k c₁, T.parent c₁ = Option.some ((C.isSplice.levelSources hdisj hq hm).level k) →
      (C.isSplice.levelSources hdisj hq hm).wP k = T.w c₁ → ∀ i j,
      Tendsto (fun ν ↦ ‖Rd c₁ (C.φ ν) (y j (C.φ ν))‖)
        (atTop ⊓ 𝓟 {ν | (C.isSplice.levelSources hdisj hq hm).zP k i ν =
            Rd ((C.isSplice.levelSources hdisj hq hm).level k) (C.φ ν) (y j (C.φ ν)) ∧
          (C.isSplice.levelSources hdisj hq hm).zP k i ν ≠ p c₁ (C.φ ν)}) atTop := by
    intro k c₁ hc₁ hw i j
    rcases C.isSplice.levelSources_zP_eq_or_exists hdisj hq hm k c₁ hc₁ hw i with h | ⟨a, ha, h⟩
    · -- At the centre of `c₁`, the set of indices is empty.
      simp only [h, ne_eq, not_true_eq_false, and_false, ofPred_false, principal_empty,
        inf_bot_eq]
      exact tendsto_bot
    · have hmk : C.mt a = (C.isSplice.levelSources hdisj hq hm).level k :=
        Option.some_injective _ ((hm a).symm.trans (by rw [ha]; exact hc₁))
      have hev := C.strictMono_φ.tendsto_atTop.eventually
        (C.eventually_injOn_Rd.and ((hy j).and (hy a)))
      refine ((C.isLevelsAndNecks.tendsto_norm a).mono_left inf_le_left).congr' ?_
      filter_upwards [hev.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self _)]
        with ν ⟨hinj, hj, ha'⟩ ⟨heq, _⟩
      rw [h, ← hmk] at heq
      rw [← ha, hinj _ ha' hj heq]
  refine ⟨(C.isSplice.levelSources hdisj hq hm).mono ?_ ?_, fun c ↦ ⟨mem_univ c, rfl⟩,
    -- `mono` keeps the trees, their levels, base points and points (`mono_level`, `mono_wP`,
    -- `mono_zP`, all `rfl`); the types of `k` and `i` depend on these fields, so the fact is
    -- passed on as it is rather than rewritten.
    C.isSplice.exists_levelSources_zP_eq hdisj hq hm, hdiv⟩
  · -- The tree of a child of `C.s` or `C.t` has the same embedding in both accounts.
    rintro (b | a) j
    · exact ⟨⟨b, Finset.mem_union_left _ b.property⟩, j,
        (C.spliceAllNeckTreesEmbedding_apply_of_mem_s b j).trans
          (spliceAllNeckTreesInlEmbedding_apply ..).symm⟩
    · exact ⟨⟨a, Finset.mem_union_right _ a.property⟩, j,
        (C.spliceAllNeckTreesEmbedding_apply_of_mem_t a j).trans
          (spliceAllNeckTreesInrEmbedding_apply ..).symm⟩
  · -- The points of the children of `C.s` and `C.t` are read at their levels.
    rintro c z (⟨b, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨c', hc', rfl⟩)
    · exact Or.inl ⟨b, Finset.mem_union_left _ b.property, rfl⟩
    · exact Or.inl ⟨a, Finset.mem_union_right _ a.property, rfl⟩
    · exact Or.inr ⟨c', hc', rfl⟩

end SymplecticGeometry.Floer.BubbleLevelTree.LevelsAndNecksSplice

namespace SymplecticGeometry.Floer.Trajectory

open Metric TauCeti NodalGluing BubbleLevelTree
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (σ : JHSimplex ω n)
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **A sphere component's limit, merged with the trees of its children.** There is a positive
function `δ₀` on the simplex with the following property. Let `x ν` be trajectories, `a ν` a
sphere component with distinct children `b k ν`, for `k` in a finite type, `g ν` Möbius maps,
`g' k ν` parametrizations of the children sending `∞` to their nodes toward `a ν`, along which the
children tend to `v k` at these nodes, and `L` a limit of the reparametrized components `a ν`, for
`η < δ₀ L.b₀`, that does not bubble at `∞`. Let `y k ν` be the point of the child `b k ν` on
`a ν`, read through `g ν`, which eventually lies in the open unit disc of the affine chart, and
let each child `k` come with a tree `S k` of attached spheres
`V k` whose root sphere takes the value `v k` at `∞`, on which every level with a constant
sphere has at least two children, and whose spheres are smooth and `σ.J L.b₀`-holomorphic. Let
`T`, with spheres `u`, be a tree of `L` with its trees at the bubbling points
(`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), such as
`SphereBubbleTreeLimit.exists_bubbleLevelTree` gives, and let `SA z` and `SB z` be trees of `L` at
its bubbling points in the two charts, embedded in `T` by `fA z` and `fB z`
(`SphereBubbleTreeLimit.IsTreeAt`), such as `IsBubbleLevelTreeOf.exists_affine` and
`IsBubbleLevelTreeOf.exists_atInfty` give.

Then there are a subsequence `φ` and a tree `R` with spheres `U` such that:

* the root sphere is `L.w₀`, or `L.w₀` is constant and the root sphere takes its value at `∞`;
* the spheres are smooth, `σ.J L.b₀`-holomorphic and attached;
* every level with a constant sphere has at least two children, unless `R` has a single level,
  whose sphere is `L.w₀`, constant;
* the tree `S k` of every child `k` is a full subtree of `R` (`IsFullSubtreeEmbedding`),
  by an embedding `ι k` that keeps parents, children, the bubbling points of the levels other
  than the root of `S k`, and the spheres;
* the non-constant spheres of `R` are those of `T` and of all the trees `S k`, with the
  same maps (`HasSameSpheres`);
* there are readings `D.R c ν` of the points of the sphere in the coordinates of each level `c`
  of `T`, with centres `D.p c ν` (`BubbleLevelTree.ReadingsAndCentres`): the affine chart at the
  root, and the level coordinates of `SA z` and `SB z` on their levels;
* `φ` is `φ₁ ∘ ψ₁` for strictly increasing `φ₁` and `ψ₁`;
* there is an account `C` of where the levels of `R` come from (`LevelSources`): the levels of
  a set `C.D` of levels of `T` embed into `R` by `C.ιT` with their spheres `u`, and a level of
  `T` outside `C.D` is its root, and `L.w₀` is then constant; there is a family of trees
  `C.P k` of rescaled differences along `ψ₁` (`IsRescalingTree`), each at a level
  `c = C.level k` of `T`, whose root has centres tending to its base point `C.wP k`, of points
  `C.zP k i`, each of which is the reading
  `D.R c (φ₁ ν) (y j (φ₁ ν))` at `c` of the point of a child `j`, or the centre
  `D.p c' (φ₁ ν)` of a child `c'` of `c` in `T`; the levels of `C.P k` other than its leaves go
  injectively into `R` by `C.ιP k` (`IsPlacedConstLevelsMap`), a child to a child of the image
  of its parent and the root below the image of `c` when `c` is in `C.D` and to the root of `R`
  otherwise, with one constant sphere for each tree and, away from the root of `R`, the bubbling
  points of `C.P k`, the levels `C.ρP k b` of `R` taking the places of its leaves; and every
  level of `R` is `C.ιT c`, `ι k j` for a level `j` of some `S k`, or
  `C.ιP k x`;
* if the base point `C.wP k` of a tree is the bubbling point `T.w c₁` of a child `c₁` of its
  level `C.level k` in `T`, then the centre `D.p c₁ (φ₁ ν)` of `c₁` is one of its points
  `C.zP k i`, and along the indices `ν` at which a point `C.zP k i` other than that centre is
  the reading `D.R (C.level k) (φ₁ ν) (y j (φ₁ ν))` of the point of a child `j`, the reading
  `D.R c₁ (φ₁ ν) (y j (φ₁ ν))` of that point at `c₁` tends to `∞` in norm.

So, by `HasSameSpheres.hasSphereSum`, for every function `f` from maps to an additive commutative
monoid that vanishes on constant maps, such as the energy, the sum of `f` over the spheres of `R`
is its sum over the spheres of `T` plus its sums over the spheres of all the trees `S k`. For
the energy, this identity and `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy`
say that the energies of the spheres of `R` add up to `L.totalEnergy`, the energy of `L.w₀` plus
the masses of the bubbling points of both charts of `L`, plus the energies of the spheres of all
the trees `S k`.

Like every account, `C` gives one choice of witnesses for the constant levels
`⋃ k, range (C.ιP k)` of `R`, with sources among the levels of `T` and points among the readings
and centres allowed at their source (`LevelSources.isConstRescaledLevelsAcross_iUnion_range_ιP`).
-/
theorem exists_pos_forall_exists_strictMono_bubbleLevelTree_children {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type⦄ [Finite κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ ν, Injective (b · ν)) →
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
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      (∀ k, ∀ᶠ ν in atTop, ∃ z : ℂ, ‖z‖ < 1 ∧ y k ν = z) →
      ∀ ⦃S : κ → BubbleLevelTree 0⦄ ⦃V : ∀ k, (S k).ι → OnePoint ℂ → M⦄,
      (∀ k, (S k).IsStablePseudoholomorphic (σ.J L.b₀) (V k) (v k)) →
      ∀ ⦃T : BubbleLevelTree 0⦄ ⦃u : T.ι → OnePoint ℂ → M⦄, L.IsBubbleLevelTreeOf T u →
      ∀ ⦃SA : (z : L.affine.bubblingZ) →
          SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
            (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y)))
            (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val)⦄
        ⦃fA : ∀ z, (SA z).ι ↪ T.ι⦄, (∀ z, L.IsTreeAt T u (↑) z.val (SA z) (fA z)) →
      ∀ ⦃SB : (z : L.atInfty.bubblingZ) →
          SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
            (fun ν y ↦ (x ν).sphereMap (a ν).property
              (g ν (invChart.symm (equivRealProdCLM.symm y))))
            (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val)⦄
        ⦃fB : ∀ z, (SB z).ι ↪ T.ι⦄,
      (∀ z, L.IsTreeAt T u invChart.symm (equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹)
        (SB z) (fB z)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
          (U R.root = L.w₀ ∨ (∀ z z', L.w₀ z = L.w₀ z') ∧ U R.root ∞ = L.w₀ ∞) ∧
          (∀ X, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X)) ∧
          (∀ X, IsPseudoholomorphic OnePoint.almostComplexStructure
            (σ.J L.b₀) (U X)) ∧
          R.IsAttached U ∧
          ((∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∨
            (∀ c, c = R.root) ∧ U R.root = L.w₀ ∧ ∀ z z', L.w₀ z = L.w₀ z') ∧
          ∃ ι : ∀ k, (S k).ι ↪ R.ι,
          (∀ k, R.IsFullSubtreeEmbedding U (S k) (V k) (ι k)) ∧
          HasSameSpheres U (Sum.elim u (Sigma.uncurry V)) ∧
          ∃ D : T.ReadingsAndCentres (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ fA z)
              (fun z ↦ (SB z).toBubbleTreeLevels) (fun z ↦ fB z),
          ∃ φ₁ ψ₁ : ℕ → ℕ, StrictMono φ₁ ∧ StrictMono ψ₁ ∧ φ = φ₁ ∘ ψ₁ ∧
          ∃ C : R.LevelSources U T u S ι ψ₁
            (fun c ↦ {z | (∃ j, z = fun ν ↦ D.R c (φ₁ ν) (y j (φ₁ ν))) ∨
              ∃ c', T.parent c' = Option.some c ∧ z = fun ν ↦ D.p c' (φ₁ ν)}),
            (∀ c ∉ C.D, c = T.root ∧ ∀ z z', L.w₀ z = L.w₀ z') ∧
            (∀ k c₁, T.parent c₁ = Option.some (C.level k) → C.wP k = T.w c₁ →
              ∃ i, C.zP k i = fun ν ↦ D.p c₁ (φ₁ ν)) ∧
            ∀ k c₁, T.parent c₁ = Option.some (C.level k) → C.wP k = T.w c₁ → ∀ i j,
              Tendsto (fun ν ↦ ‖D.R c₁ (φ₁ ν) (y j (φ₁ ν))‖)
                (atTop ⊓ 𝓟 {ν | C.zP k i ν = D.R (C.level k) (φ₁ ν) (y j (φ₁ ν)) ∧
                  C.zP k i ν ≠ D.p c₁ (φ₁ ν)}) atTop := by
  classical
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg g' hg' v hv δ η L hη hL0 y hy hdisc S V hV
    T u hTu SA fA hA SB fB hB ↦ ?_⟩
  obtain ⟨D, ⟨C⟩⟩ :=
    H hb hab hg hg' hv L hη hL0 T hTu.sphere_root hTu.isAttached hTu.two_le_natCard SA
      (fun z ↦ (hA z).isBalanced) (fun z ↦ (hA z).isAttached) fA
      (fun z ↦ (hA z).isFullSubtreeEmbedding) (fun z ↦ (hA z).parent_root)
      (fun z ↦ (hA z).w_root) SB (fun z ↦ (hB z).isBalanced) (fun z ↦ (hB z).isAttached) fB
      (fun z ↦ (hB z).isFullSubtreeEmbedding) (fun z ↦ (hB z).parent_root)
      (fun z ↦ (hB z).w_root) hTu.w_of_parent_eq_some_root hy
      fun k ↦ (hV k).toIsStableAttached
  -- Smoothness and pseudoholomorphy hold for constant maps, so they pass to the new tree.
  have hQ := C.forall_sphere (Q := fun w ↦ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w ∧ IsPseudoholomorphic
      OnePoint.almostComplexStructure (σ.J L.b₀) w)
    (fun m ↦ ⟨contMDiff_const, isPseudoholomorphic_const _ _ m⟩)
    (fun c ↦ ⟨hTu.contMDiff c, hTu.isPseudoholomorphic c⟩)
    fun k j ↦ ⟨(hV k).contMDiff j, (hV k).isPseudoholomorphic j⟩
  -- Where each level of the tree with the children placed comes from.
  -- The points of the children are eventually finite, since they lie in the unit disc.
  obtain ⟨C₀, hD₀, hcentre, hdiv⟩ := C.exists_levelSources fun k ↦
    (hdisc k).mono fun ν ⟨z, _, hz⟩ ↦ hz ▸ coe_ne_infty z
  -- Every tree of rescaled differences hangs below a level of `T`, so its levels have parents.
  have hP₀ := C₀.parent_ιP_ne_none fun k ↦ (hD₀ (C₀.level k)).1
  -- The root sphere of the tree with the children placed is `L.w₀`.
  have hW0 :
      C.hang.splicedSphere (fun a : C.t ↦ V a) (C.hang.splicedTree (fun a : C.t ↦ S a)).root =
        L.w₀ := by
    rw [C.root_eq, C.hang.splicedSphere_splicedInl_ιT, hTu.sphere_root]
  -- The non-constant spheres, with the children of `s ∪ t`.
  have hsameF := C.isSplice.hasSameSpheres.trans ((hasSameSpheres_sumElim_assoc _ _ _).trans
    (HasSameSpheres.rfl.sumElim (hasSameSpheres_sumElim_sigma_union V
      (Finset.disjoint_coe.1 C.isLevelsAndNecks.disjoint))))
  -- Every child is in `s ∪ t`: the point of a child outside would tend to `∞`, but the points stay
  -- in the closed unit disc, which misses `∞`.
  have hall (k : κ) : k ∈ C.s ∪ C.t := by
    by_contra hk
    exact ne_infty_of_tendsto_of_eventually_mem_image
      (isCompact_closedBall (0 : ℂ) 1).closure
      ((C.isLevelsAndNecks.tendsto_infty k (Finset.notMem_union.1 hk).1
        (Finset.notMem_union.1 hk).2).comp C.hang.strictMono_φ.tendsto_atTop)
      (((C.strictMono_φ.comp C.hang.strictMono_φ).tendsto_atTop.eventually (hdisc k)).mono
        fun ν ⟨z, hz, hzy⟩ ↦ ⟨z, mem_closedBall_zero_iff.2 hz.le, hzy.symm⟩) rfl
  -- The children, as they index the embeddings of their trees.
  let mem (k : κ) : {k // k ∈ C.s ∨ k ∈ C.t} := ⟨k, Finset.mem_union.1 (hall k)⟩
  -- The non-constant spheres, with all the children.
  have hsame := hsameF.trans (HasSameSpheres.rfl.sumElim
    (hasSameSpheres_sigma_subtype_of_forall_const V fun k hk ↦ (hk (hall k)).elim))
  -- The points at the levels of `T`, with all the children.
  have hZ (c : T.ι) : {z | (∃ j ∈ C.s ∪ C.t, z = fun ν ↦ D.R c (C.φ ν) (y j (C.φ ν))) ∨
        ∃ c', T.parent c' = Option.some c ∧ z = fun ν ↦ D.p c' (C.φ ν)} ⊆
      {z | (∃ j, z = fun ν ↦ D.R c (C.φ ν) (y j (C.φ ν))) ∨
        ∃ c', T.parent c' = Option.some c ∧ z = fun ν ↦ D.p c' (C.φ ν)} :=
    fun _ hz ↦ hz.imp (fun ⟨j, _, h⟩ ↦ ⟨j, h⟩) id
  by_cases hne :
      (∃ X, X ≠ (C.hang.splicedTree (fun a : C.t ↦ S a)).root) ∨
        ¬ ∀ z z', L.w₀ z = L.w₀ z'
  · -- Erase the root if it is constant with fewer than two children.
    obtain ⟨T', f, hf, hrange, hrange', hpar, hroot', hw', hatt', hinfty, hstab', hsame'⟩ :=
      exists_root_contraction _ C.isSplice.isAttached C.two_le_natCard (by rwa [hW0])
    choose ι' hfι hι' using fun k : {k // k ∈ C.s ∨ k ∈ C.t} ↦
      exists_embedding_comp_eq hf hrange hpar hw' (C.isFullSubtreeEmbedding k) (C.root_ne k)
    -- The root is kept unless its sphere `L.w₀` is constant.
    have hr : _ ∈ range f ∨ ∀ z z', L.w₀ z = L.w₀ z' :=
      or_iff_not_imp_left.2 fun h ↦ by_contra fun hc ↦ h (hrange'.2 fun h' ↦ (hc (hW0 ▸ h')).elim)
    let C' := C₀.comap hf hrange hpar hw' hP₀
      (ι' := fun k : {k // k ∈ C.s ∪ C.t} ↦ ι' ⟨k, Finset.mem_union.1 k.property⟩)
      fun k j ↦ hfι ⟨k, Finset.mem_union.1 k.property⟩ j
    refine ⟨C.φ ∘ C.hang.φ, C.strictMono_φ.comp C.hang.strictMono_φ, T', _, ?_,
      fun X ↦ (hQ (f X)).1, fun X ↦ (hQ (f X)).2, hatt', .inl hstab'.two_le_natCard,
      fun k ↦ ι' (mem k), fun k ↦ hι' (mem k), hsame'.trans hsame, D, C.φ, C.hang.φ,
      C.strictMono_φ, C.hang.strictMono_φ, rfl,
      C'.mono (fun k j ↦ ⟨k.val, j, rfl⟩) hZ, fun c hc ↦ ?_,
      -- `comap` and `mono` keep the trees, their levels, base points and points, by `rfl`.
      hcentre, hdiv⟩
    · -- If the root was erased, its sphere `L.w₀` is constant.
      exact hroot'.imp (fun h ↦ by rw [h, hW0]) fun h ↦ ⟨hW0 ▸ h.2, by rw [hinfty, hW0]⟩
    · -- A level of `T` lost in the contraction is its root, and `L.w₀` is then constant.
      rw [LevelSources.mono_D] at hc
      obtain ⟨hc₀, hc₁⟩ := hD₀ c
      have hcf := C₀.ιT_notMem_range_of_notMem_comap_D hc₀ hc
      rw [hc₁] at hcf
      have hcr : c = T.root := by_contra fun h ↦ hcf (hrange _ (spliceAllNeckTreesInl_ne_root
        (C.hang.isHangEmbedding.root_eq ▸ fun e ↦ h (C.hang.ιT.injective e))))
      subst hcr
      exact ⟨rfl, hr.resolve_left (by rw [C.root_eq]; exact hcf)⟩
  · -- The tree has a single level, with a constant sphere.
    push Not at hne
    exact ⟨C.φ ∘ C.hang.φ, C.strictMono_φ.comp C.hang.strictMono_φ, _, _,
      .inl hW0,
      fun X ↦ (hQ X).1, fun X ↦ (hQ X).2, C.isSplice.isAttached, .inr ⟨hne.1, hW0, hne.2⟩,
      fun k ↦ C.hang.R.spliceAllNeckTreesEmbedding (C.hang.ιT ∘ C.nt) C.hang.hleaf S C.hang.ιS
        (mem k),
      fun k ↦ C.isFullSubtreeEmbedding (mem k), hsame, D, C.φ, C.hang.φ, C.strictMono_φ,
      C.hang.strictMono_φ, rfl, C₀.mono (fun k j ↦ ⟨k.val, j, rfl⟩) hZ,
      fun c hc ↦ (hc (hD₀ c).1).elim, hcentre, hdiv⟩

end SymplecticGeometry.Floer.Trajectory


end
