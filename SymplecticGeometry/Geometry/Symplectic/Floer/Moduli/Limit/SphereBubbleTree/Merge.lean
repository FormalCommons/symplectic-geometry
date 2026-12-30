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
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.AllNeckTreeSpheres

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
of its constant levels, whose parents and bubbling points it keeps; the constant levels of a
tree hung at a point of a level of `T` are not levels of `T`, by
`SymplecticGeometry.Floer.BubbleLevelTree.IsConstLevelsEmbedding.apply_ne_apply`, since no child
of that level is found at that point. The contraction is injective, keeps parents and misses at
most the root, so the account passes to the new tree by
`SymplecticGeometry.Floer.BubbleLevelTree.LevelSources.comap`; only the root of `T` can
be lost, and only when `L.w₀` is constant.

Two kinds of children need a word.

* A child whose point on `a ν` tends to `∞`, the node of `a ν` toward its parent, is not placed:
  its tree is not in the new tree, and its spheres are not in the sum of energies. The theorem
  returns the set of the other children, so that the step for the parent of `a ν` can put these
  trees into the neck between the parent and `a ν`.
* A child whose tree has a constant root sphere needs no special treatment: that root has at least
  two children by the stability of `S k`, and stays so in the new tree. Only the root of the new
  tree can be constant with fewer than two children, and it is erased as above; then the new root
  sphere is no longer `L.w₀`, but it takes the same value at `∞`. If the new tree had a single
  level with a constant sphere, nothing is erased and that level is the whole tree.

## Main results

* `BubbleLevelTree.LevelsAndNecksSplice.exists_levelSources`: where each level of the tree with
  the children placed comes from, as `BubbleLevelTree.LevelSources`.
* `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children`:
  the tree of one sphere component's limit with the trees of its children: its spheres are
  attached, and smooth and pseudoholomorphic when those of the children's trees are; its root
  sphere is `L.w₀` or has the value of `L.w₀` at `∞`, every constant level has at least two
  children, and the tree of every child whose point does not tend to `∞` is a full subtree.
  Moreover, for any given tree of `L` with its trees at the bubbling points
  (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), the non-constant spheres of the new tree are
  those of the given tree and of the trees of these children, with the same maps, and so the sum
  over the spheres of the new tree of any function on maps that vanishes on constant maps is its
  sum over the spheres of the given tree plus its sums over the spheres of the trees of these
  children. For the energy, with
  `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy`, this says that the energies of the
  spheres of the new tree add up to the energy of `L.w₀`, the masses of its bubbling points and
  the energies of the trees of these children. Finally, each level of the new tree is a level of
  the given tree, a level of the tree of one of these children, or a constant level of a tree of
  rescaled differences, sitting at a level of the given tree, of the points of the children on
  the component, or of these and the centre of a neck below that level, read through `g ν` and the
  coordinates of that level.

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
`C.hang.R.spliceAllNeckTrees (C.hang.ιT ∘ C.nt) C.hang.hleaf (S ·)` of `C`, with its spheres, has
an account of its levels (`LevelSources`) along `C.hang.φ` with every level of `T`, sent to the
image of its image in `C.hang.R`; with the trees `S k` of the children of `C.s` and `C.t`, by
their embeddings `spliceAllNeckTreesEmbedding`; and with the trees of rescaled differences
`C.hang.P k` and those in the necks. The points of a tree at a level `c` of `T` are readings
`Rd c (C.φ ν) (y j (C.φ ν))` at `c` of the points of children `j` of `C.s` or `C.t`, and centres
`p c' (C.φ ν)` of children `c'` of `c` in `T`. -/
theorem exists_levelSources [DecidableEq κ] (C : T.LevelsAndNecksSplice u Rd p y v S V) :
    ∃ C' : (C.hang.R.spliceAllNeckTrees (C.hang.ιT ∘ C.nt) C.hang.hleaf
          fun a : C.t ↦ S a).LevelSources
        (replaceLeavesSphere
          (spliceNecksSphere C.hang.U fun (r : range (C.hang.ιT ∘ C.nt)) _ _ ↦ C.hang.U r ∞)
          fun a : C.t ↦ V a)
        T u (fun k : {k // k ∈ C.s ∪ C.t} ↦ S k)
        (fun k ↦ C.hang.R.spliceAllNeckTreesEmbedding (C.hang.ιT ∘ C.nt) C.hang.hleaf S C.hang.ιS
          ⟨k, Finset.mem_union.1 k.property⟩) C.hang.φ
        (fun c ↦ {z | (∃ j ∈ C.s ∪ C.t, z = fun ν ↦ Rd c (C.φ ν) (y j (C.φ ν))) ∨
          ∃ c', T.parent c' = Option.some c ∧ z = fun ν ↦ p c' (C.φ ν)}),
      ∀ c, ∃ hc : c ∈ C'.D, C'.ιT ⟨c, hc⟩ =
        C.hang.R.spliceAllNeckTreesInl (C.hang.ιT ∘ C.nt) C.hang.hleaf (fun a : C.t ↦ S a)
          (C.hang.ιT c) := by
  classical
  -- No constant level of a tree `C.hang.P k` is a level of `T`, so none is below a neck.
  have hdisj (k) (x : {x // x ∉ range (C.hang.eP k)}) :
      C.hang.ιP k x ∉ range (C.hang.ιT ∘ C.nt) := by
    obtain ⟨⟨b, hb⟩⟩ := (Nat.card_pos_iff.1 (Nat.zero_lt_of_lt k.property)).1
    rintro ⟨a, ha⟩
    refine (C.hang.isConstLevelsEmbedding_P k).apply_ne_apply C.hang.isHangEmbedding.inl
      (C.hang.isRescalingTree_P k).parent_ne_some_apply (fun j hj ↦ ?_) x (C.nt a) ha.symm
    rw [← hb.2]
    exact C.isLevelsAndNecks.isLevelData.w_ne b j (by rw [hb.1]; exact hj)
  refine ⟨{
    D := univ
    ιT := ⟨fun c ↦ C.hang.R.spliceAllNeckTreesInl (C.hang.ιT ∘ C.nt) C.hang.hleaf
        (fun a : C.t ↦ S a) (C.hang.ιT c.val),
      fun c c' h ↦ Subtype.ext (C.hang.ιT.injective (spliceAllNeckTreesInl_injective _ _ _ _ h))⟩
    sphere_ιT := fun c ↦ (replaceLeavesSphere_spliceAllNeckTreesInl ..).trans
      (C.hang.isHangEmbedding.inl.sphere_eq c.val)
    κP := {k : T.ι × (ℝ × ℝ) // 1 < Nat.card {b // C.l b = k.1 ∧ C.q b = k.2}} ⊕ C.t
    wP := Sum.elim (fun k ↦ k.val.2) fun a ↦ C.hang.R.w (C.hang.ιT (C.nt a))
    P := fun | .inl k => C.hang.P k | .inr a => C.hang.Rn ⟨C.hang.ιT (C.nt a), a, rfl⟩
    level := Sum.elim (fun k ↦ k.val.1) C.mt
    mP := Sum.elim (fun k ↦ {b // C.l b = k.val.1 ∧ C.q b = k.val.2})
      fun a ↦ Option {a' // (C.hang.ιT ∘ C.nt) a' = C.hang.ιT (C.nt a)}
    eP := fun | .inl k => C.hang.eP k | .inr a => C.hang.en ⟨C.hang.ιT (C.nt a), a, rfl⟩
    zP := fun
      | .inl _ => fun b ν ↦ Rd (C.l b.val) (C.φ ν) (y b.val (C.φ ν))
      | .inr a => fun x ν ↦ x.elim (p (C.nt a) (C.φ ν)) fun a' ↦
          Rd (C.mt a'.val) (C.φ ν) (y a'.val (C.φ ν))
    zP_mem := ?_
    cP := fun | .inl k => C.hang.cP k | .inr a => C.hang.cn ⟨C.hang.ιT (C.nt a), a, rfl⟩
    εP := fun | .inl k => C.hang.εP k | .inr a => C.hang.εn ⟨C.hang.ιT (C.nt a), a, rfl⟩
    isRescalingTree := fun
      | .inl k => C.hang.isRescalingTree_P k
      | .inr a => by
        -- The neck tree is built at `T.w (C.nt a)`, which `C.hang.ιT` keeps as a bubbling point.
        dsimp only [Sum.elim_inr]
        convert C.hang.isRescalingTree_Rn a using 1
        exact C.hang.isHangEmbedding.inl.w_eq (C.nt a)
    ιP := fun
      | .inl k => fun x ↦ C.hang.R.spliceAllNeckTreesInl (C.hang.ιT ∘ C.nt) C.hang.hleaf
          (fun a : C.t ↦ S a) (C.hang.ιP k x)
      | .inr a => fun x ↦ C.hang.R.spliceAllNeckTreesNeck (C.hang.ιT ∘ C.nt) C.hang.hleaf
          (fun a : C.t ↦ S a) ⟨C.hang.ιT (C.nt a), a, rfl⟩ x.val x.property
    m := Sum.elim (fun k ↦ u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ))
      fun a ↦ C.hang.U (C.hang.ιT (C.nt a)) ∞
    isConstLevelsMap := fun k ↦ ⟨?_, ?_, ?_, ?_⟩
    w_eq := ?_
    exists_eq := fun X ↦ ?_ }, fun c ↦ ⟨trivial, rfl⟩⟩
  · rintro (k | a) i
    · exact Or.inl ⟨i.val.val, Finset.mem_union_left _ i.val.property, by simp [i.property.1]⟩
    · rcases i with _ | ⟨a', ha'⟩
      · exact Or.inr ⟨C.nt a, C.isLevelsAndNecks.parent_eq a, rfl⟩
      · have hm : C.mt a' = C.mt a := Option.some_injective _ <| by
          rw [← C.isLevelsAndNecks.parent_eq, ← C.isLevelsAndNecks.parent_eq,
            C.hang.ιT.injective ha']
        exact Or.inl ⟨a'.val, Finset.mem_union_right _ a'.property, by simp [hm]⟩
  · rcases k with k | a <;> intro x x' h
    · exact (C.hang.isConstLevelsEmbedding_P k).injective
        (spliceAllNeckTreesInl_injective _ _ _ _ h)
    · exact Subtype.ext (eq_of_heq ((spliceAllNeckTreesNeck_inj ..).1 h).2)
  · -- Both sides are images of the level of the tree, by the embedding `ιT` built above.
    rw [dite_eq_left (mem_univ _)]
    rcases k with k | a <;> intro x hx
    · dsimp only
      rw [spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem (hdisj k x),
        (C.hang.isConstLevelsEmbedding_P k).parent_eq_of_parent_eq_none x hx]
      rfl
    · obtain ⟨x, hx'⟩ := x
      obtain rfl := ((C.hang.Rn _).parent_eq_none_iff x).1 hx
      dsimp only
      rw [spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_root,
        C.hang.isHangEmbedding.inl.parent_eq, C.isLevelsAndNecks.parent_eq a]
      rfl
  · rcases k with k | a <;> intro x x' hx
    · dsimp only
      rw [spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem (hdisj k x),
        (C.hang.isConstLevelsEmbedding_P k).parent_eq_of_parent_eq_some x x' hx, Option.map_some]
    · exact spliceAllNeckTrees_parent_spliceAllNeckTreesNeck_of_parent_eq_some x.property hx
  · rcases k with k | a <;> intro x
    · exact (replaceLeavesSphere_spliceAllNeckTreesInl ..).trans
        ((C.hang.isConstLevelsEmbedding_P k).sphere_eq x)
    · exact replaceLeavesSphere_spliceAllNeckTreesNeck ..
  · rintro (k | a) x -
    · exact (spliceAllNeckTrees_w_spliceAllNeckTreesInl_of_notMem (hdisj k x)).trans
        ((C.hang.isConstLevelsEmbedding_P k).w_eq x)
    · exact spliceAllNeckTrees_w_spliceAllNeckTreesNeck ..
  · obtain ⟨c, h, -⟩ | ⟨k, j, h, -⟩ | ⟨k, x, h, -⟩ | ⟨a, x, hx, h, -⟩ := C.exists_eq X
    · exact .inl ⟨⟨c, trivial⟩, h⟩
    · exact .inr (.inl ⟨⟨k, Finset.mem_union.2 k.property⟩, j, h⟩)
    · exact .inr (.inr ⟨.inl k, x, h⟩)
    · exact .inr (.inr ⟨.inr a, ⟨x, hx⟩, h⟩)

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
`a ν`, read through `g ν`, and let each child `k` come with a tree `S k` of attached spheres
`V k` whose root sphere takes the value `v k` at `∞`, on which every level with a constant
sphere has at least two children, and whose spheres are smooth and `σ.J L.b₀`-holomorphic. Let
`T`, with spheres `u`, be a tree of `L` with its trees at the bubbling points
(`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`), such as
`SphereBubbleTreeLimit.exists_bubbleLevelTree` gives.

Then there are a subsequence `φ` and a finite set `s` of children, such that the point of every
child outside `s` tends to `∞` along `φ`, and a tree `R` with spheres `U` such that:

* the root sphere is `L.w₀`, or `L.w₀` is constant and the root sphere takes its value at `∞`;
* the spheres are smooth, `σ.J L.b₀`-holomorphic and attached;
* every level with a constant sphere has at least two children, unless `R` has a single level,
  whose sphere is `L.w₀`, constant;
* the tree `S k` of every child `k` of `s` is a full subtree of `R` (`IsFullSubtreeEmbedding`),
  by an embedding `ι k` that keeps parents, children, the bubbling points of the levels other
  than the root of `S k`, and the spheres;
* the non-constant spheres of `R` are those of `T` and of the trees `S k` for `k` in `s`,
  with the same maps (`HasSameSpheres`);
* there are trees `SA z` and `SB z` of `L` at its bubbling points, embedded in `T` by `fA z` and
  `fB z` (`SphereBubbleTreeLimit.IsTreeAt`), and readings `Rd c ν` of the points of the sphere
  in the coordinates of each level `c` of `T`, with centres `p c ν`: the affine chart at the
  root, and the level coordinates of `SA z` and `SB z` on their levels;
* `φ` is `φ₁ ∘ ψ₁` for strictly increasing `φ₁` and `ψ₁`;
* there is an account `C` of where the levels of `R` come from (`LevelSources`): the levels of
  a set `C.D` of levels of `T` embed into `R` by `C.ιT` with their spheres `u`, and a level of
  `T` outside `C.D` is its root, and `L.w₀` is then constant; there is a family of trees
  `C.P k` of rescaled differences along `ψ₁` (`IsRescalingTree`), each at a level
  `c = C.level k` of `T`, whose root has centres tending to its base point `C.wP k`, of points
  `C.zP k i`, each of which is the reading
  `Rd c (φ₁ ν) (y j (φ₁ ν))` at `c` of the point of a child `j` of `s`, or the centre
  `p c' (φ₁ ν)` of a child `c'` of `c` in `T`; the levels of `C.P k` other than its leaves go
  injectively into `R` by `C.ιP k` (`IsConstLevelsMap`), a child to a child of the image of its
  parent and the root below the image of `c` when `c` is in `C.D` and to the root of `R`
  otherwise, with one constant sphere for each tree and, away from the root of `R`, the bubbling
  points of `C.P k`; and every level of `R` is `C.ιT c`, `ι k j` for a level `j` of some `S k`
  with `k` in `s`, or `C.ιP k x`.

So, by `HasSameSpheres.hasSphereSum`, for every function `f` from maps to an additive commutative
monoid that vanishes on constant maps, such as the energy, the sum of `f` over the spheres of `R`
is its sum over the spheres of `T` plus its sums over the spheres of the trees `S k` for `k` in
`s`. For the energy, this identity and `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy`
say that the energies of the spheres of `R` add up to `L.totalEnergy`, the energy of `L.w₀` plus
the masses of the bubbling points of both charts of `L`, plus the energies of the spheres of the
trees `S k` for `k` in `s`. -/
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
      ∀ ⦃S : κ → BubbleLevelTree 0⦄ ⦃V : ∀ k, (S k).ι → OnePoint ℂ → M⦄,
      (∀ k, (S k).IsStablePseudoholomorphic (σ.J L.b₀) (V k) (v k)) →
      ∀ ⦃T : BubbleLevelTree 0⦄ ⦃u : T.ι → OnePoint ℂ → M⦄, L.IsBubbleLevelTreeOf T u →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s : Finset κ,
        (∀ k ∉ s, Tendsto (fun ν ↦ y k (φ ν)) atTop (𝓝 ∞)) ∧
        ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
          (U R.root = L.w₀ ∨ (∀ z z', L.w₀ z = L.w₀ z') ∧ U R.root ∞ = L.w₀ ∞) ∧
          (∀ X, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X)) ∧
          (∀ X, IsPseudoholomorphic OnePoint.almostComplexStructure
            (σ.J L.b₀) (U X)) ∧
          R.IsAttached U ∧
          ((∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}) ∨
            (∀ c, c = R.root) ∧ U R.root = L.w₀ ∧ ∀ z z', L.w₀ z = L.w₀ z') ∧
          ∃ ι : ∀ k : {k // k ∈ s}, (S k).ι ↪ R.ι,
          (∀ k : {k // k ∈ s}, R.IsFullSubtreeEmbedding U (S k) (V k) (ι k)) ∧
          HasSameSpheres U (Sum.elim u (Sigma.uncurry fun k : {k // k ∈ s} ↦ V k)) ∧
          ∃ (SA : (z : L.affine.bubblingZ) →
              SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
                (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y)))
                (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val))
            (fA : ∀ z, (SA z).ι ↪ T.ι), (∀ z, L.IsTreeAt T u (↑) z.val (SA z) (fA z)) ∧
          ∃ (SB : (z : L.atInfty.bubblingZ) →
              SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
                (fun ν y ↦ (x ν).sphereMap (a ν).property
                  (g ν (invChart.symm (equivRealProdCLM.symm y))))
                (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val))
            (fB : ∀ z, (SB z).ι ↪ T.ι),
            (∀ z, L.IsTreeAt T u invChart.symm (equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹)
              (SB z) (fB z)) ∧
          ∃ (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (p : T.ι → ℕ → ℝ × ℝ),
            (∀ n y, Rd T.root n y = equivRealProdCLM (affineChart y)) ∧
            (∀ z i n y, Rd (fA z i) n y =
              (SA z).levelCoord i n (equivRealProdCLM (affineChart y))) ∧
            (∀ z i n y, Rd (fB z i) n y =
              (SB z).levelCoord i n (equivRealProdCLM (invChart y))) ∧
            (∀ z, ∀ j ≠ (SA z).root, p (fA z j) = (SA z).s' j) ∧
            (∀ z ν, p (fA z (SA z).root) ν =
              (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν) ∧
            (∀ z, ∀ j ≠ (SB z).root, p (fB z j) = (SB z).s' j) ∧
            (∀ z ν, p (fB z (SB z).root) ν = equivRealProdCLM (equivRealProdCLM.symm
              ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹) ∧
          ∃ φ₁ ψ₁ : ℕ → ℕ, StrictMono φ₁ ∧ StrictMono ψ₁ ∧ φ = φ₁ ∘ ψ₁ ∧
          ∃ C : R.LevelSources U T u (fun k : {k // k ∈ s} ↦ S k) ι ψ₁
            (fun c ↦ {z | (∃ j ∈ s, z = fun ν ↦ Rd c (φ₁ ν) (y j (φ₁ ν))) ∨
              ∃ c', T.parent c' = Option.some c ∧ z = fun ν ↦ p c' (φ₁ ν)}),
            ∀ c ∉ C.D, c = T.root ∧ ∀ z z', L.w₀ z = L.w₀ z' := by
  classical
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg g' hg' v hv δ η L hη hL0 y hy S V hV
    T u hTu ↦ ?_⟩
  choose SA fA hA using fun z : L.affine.bubblingZ ↦ hTu.exists_affine z.val z.property
  choose SB fB hB using fun z : L.atInfty.bubblingZ ↦ hTu.exists_atInfty z.val z.property
  obtain ⟨Rd, p, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀, ⟨C⟩⟩ :=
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
  obtain ⟨C₀, hD₀⟩ := C.exists_levelSources
  -- Every tree of rescaled differences hangs below a level of `T`, so its levels have parents.
  have hP₀ (k) (x : {x // x ∉ range (C₀.eP k)}) :
      (C.hang.R.spliceAllNeckTrees (C.hang.ιT ∘ C.nt) C.hang.hleaf fun a : C.t ↦ S a).parent
        (C₀.ιP k x) ≠ none := by
    have h := C₀.isConstLevelsMap k
    rw [dite_eq_left (hD₀ (C₀.level k)).1] at h
    exact h.parent_ne_none (C₀.isRescalingTree k).parent_ne_some_apply x
  -- The root sphere of the tree with the children placed is `L.w₀`.
  have hW0 : replaceLeavesSphere
      (spliceNecksSphere C.hang.U fun (r : range (C.hang.ιT ∘ C.nt)) _ _ ↦ C.hang.U r ∞)
      (fun a : C.t ↦ V a)
      (C.hang.R.spliceAllNeckTrees (C.hang.ιT ∘ C.nt) C.hang.hleaf (fun a : C.t ↦ S a)).root =
        L.w₀ := by
    rw [C.root_eq, replaceLeavesSphere_spliceAllNeckTreesInl, C.hang.isHangEmbedding.inl.sphere_eq,
      hTu.sphere_root]
  -- The non-constant spheres, with the children of `s ∪ t`.
  have hsameF := C.isSplice.hasSameSpheres.trans ((hasSameSpheres_sumElim_assoc _ _ _).trans
    (HasSameSpheres.rfl.sumElim (hasSameSpheres_sumElim_sigma_union V
      (Finset.disjoint_coe.1 C.isLevelsAndNecks.disjoint))))
  have hinf' (k : κ) (hk : k ∉ C.s ∪ C.t) :
      Tendsto (fun ν ↦ y k ((C.φ ∘ C.hang.φ) ν)) atTop (𝓝 ∞) :=
    (C.isLevelsAndNecks.tendsto_infty k (Finset.notMem_union.1 hk).1
      (Finset.notMem_union.1 hk).2).comp C.hang.strictMono_φ.tendsto_atTop
  -- The children of `s ∪ t`, as they index the embeddings of their trees.
  let mem (k : {k // k ∈ C.s ∪ C.t}) : {k // k ∈ C.s ∨ k ∈ C.t} :=
    ⟨k, Finset.mem_union.1 k.property⟩
  by_cases hne :
      (∃ X, X ≠ (C.hang.R.spliceAllNeckTrees (C.hang.ιT ∘ C.nt) C.hang.hleaf
        (fun a : C.t ↦ S a)).root) ∨
        ¬ ∀ z z', L.w₀ z = L.w₀ z'
  · -- Erase the root if it is constant with fewer than two children.
    obtain ⟨T', f, hf, hrange, hrange', hpar, hroot', hw', hatt', hinfty, hstab', hsame'⟩ :=
      exists_root_contraction _ C.isSplice.isAttached C.two_le_natCard (by rwa [hW0])
    choose ι' hfι hι' using fun k : {k // k ∈ C.s ∨ k ∈ C.t} ↦
      exists_embedding_comp_eq hf hrange hpar hw' (C.isFullSubtreeEmbedding k) (C.root_ne k)
    -- The root is kept unless its sphere `L.w₀` is constant.
    have hr : _ ∈ range f ∨ ∀ z z', L.w₀ z = L.w₀ z' :=
      or_iff_not_imp_left.2 fun h ↦ by_contra fun hc ↦ h (hrange'.2 fun h' ↦ (hc (hW0 ▸ h')).elim)
    let C' := C₀.comap hf hrange hpar hw' hP₀ (ι' := fun k ↦ ι' (mem k)) fun k j ↦ hfι (mem k) j
    refine ⟨C.φ ∘ C.hang.φ, C.strictMono_φ.comp C.hang.strictMono_φ, C.s ∪ C.t, hinf', T', _, ?_,
      fun X ↦ (hQ (f X)).1, fun X ↦ (hQ (f X)).2, hatt', .inl hstab'.two_le_natCard,
      fun k ↦ ι' (mem k), fun k ↦ hι' (mem k), hsame'.trans hsameF, SA, fA, hA, SB, fB, hB, Rd, p,
      hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀, C.φ, C.hang.φ, C.strictMono_φ, C.hang.strictMono_φ, rfl,
      C', fun c hc ↦ ?_⟩
    · -- If the root was erased, its sphere `L.w₀` is constant.
      exact hroot'.imp (fun h ↦ by rw [h, hW0]) fun h ↦ ⟨hW0 ▸ h.2, by rw [hinfty, hW0]⟩
    · -- A level of `T` lost in the contraction is its root, and `L.w₀` is then constant.
      obtain ⟨hc₀, hc₁⟩ := hD₀ c
      have hcf := C₀.ιT_notMem_range_of_notMem_comap_D hc₀ hc
      rw [hc₁] at hcf
      have hcr : c = T.root := by_contra fun h ↦ hcf (hrange _ (spliceAllNeckTreesInl_ne_root
        (C.hang.isHangEmbedding.root_eq ▸ fun e ↦ h (C.hang.ιT.injective e))))
      subst hcr
      exact ⟨rfl, hr.resolve_left (by rw [C.root_eq]; exact hcf)⟩
  · -- The tree has a single level, with a constant sphere.
    push Not at hne
    exact ⟨C.φ ∘ C.hang.φ, C.strictMono_φ.comp C.hang.strictMono_φ, C.s ∪ C.t, hinf', _, _,
      .inl hW0,
      fun X ↦ (hQ X).1, fun X ↦ (hQ X).2, C.isSplice.isAttached, .inr ⟨hne.1, hW0, hne.2⟩,
      fun k ↦ C.hang.R.spliceAllNeckTreesEmbedding (C.hang.ιT ∘ C.nt) C.hang.hleaf S C.hang.ιS
        (mem k),
      fun k ↦ C.isFullSubtreeEmbedding (mem k), hsameF, SA, fA, hA, SB, fB, hB, Rd, p, hR, hRA,
      hRB, hpA, hpA₀, hpB, hpB₀, C.φ, C.hang.φ, C.strictMono_φ, C.hang.strictMono_φ, rfl, C₀,
      fun c hc ↦ (hc (hD₀ c).1).elim⟩

end SymplecticGeometry.Floer.Trajectory


end
