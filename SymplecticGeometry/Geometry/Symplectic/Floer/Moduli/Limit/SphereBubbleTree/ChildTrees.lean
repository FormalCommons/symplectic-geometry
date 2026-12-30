/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeStable
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Children

/-!
# The trees of a sphere component's children, hung in the tree of its limit

Let `T : SymplecticGeometry.Floer.BubbleLevelTree 0`, with attached spheres `u`, be the tree of
a sphere component's limit, as `SphereBubbleTreeLimit.exists_bubbleLevelTree` (`Graft.lean`)
gives it, and let each child `k` of the sphere component come with a tree `S k` of attached
spheres `V k`, whose root sphere takes at `∞` the limit `v k` of the child at its node toward the
sphere component.

`Trajectory.exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees` puts these trees
into `T`, along one subsequence. It composes two theorems:

* `Trajectory.exists_pos_forall_exists_strictMono_isLevelsAndNecks` (`Children.lean`), which sorts
  the children along a subsequence `φ` into those whose points tend to `∞`, those on a level of
  `T` (the set `s`) and those in a neck of `T` (the set `t`), with level and neck data
  (`BubbleLevelTree.IsLevelsAndNecks`);
* `BubbleLevelTree.exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees`
  (`BubbleTreeHang/Necks.lean`), applied to the readings of the points of the children along `φ`,
  which hangs the trees of `s` on their levels, giving a tree `R` into which `T` embeds, and puts
  the trees of `t` into the necks of `R` above the levels of `T` that `t` falls into.

The children whose points tend to `∞` are left out: their trees are not in the new tree, and
their spheres are not in its sum of energies.

## Main definitions

* `BubbleLevelTree.LevelsAndNecksSplice`: the data of the trees of the children put on the levels
  and into the necks of `T`, with `HangAndSplice.IsSplice` for the resulting tree.

## Main results

* `BubbleLevelTree.LevelsAndNecksSplice.root_eq`, `.isFullSubtreeEmbedding`, `.root_ne` and
  `.exists_eq`: the root of the resulting tree, the trees of the children as full subtrees of it,
  and where each of its levels comes from, with its sphere.
* `BubbleLevelTree.LevelsAndNecksSplice.spliceAllNeckTreesEmbedding_apply_of_mem_s` and
  `.spliceAllNeckTreesEmbedding_apply_of_mem_t`: the embedding of the tree of a child of `s`, or of
  `t`, in the resulting tree, through `hang.R` or at the leaves of a neck tree.
* `BubbleLevelTree.LevelsAndNecksSplice.forall_sphere`: every sphere of the resulting tree has
  each property of maps that constant maps, the spheres of `T` and those of the children's trees
  have.
* `Trajectory.exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees`: the trees of
  the children on the levels and in the necks of `T`, in one tree with attached spheres, stable
  away from the image of the root of `T`, with the tree of every child not tending to `∞` as a
  full subtree, whose non-constant spheres are those of `T` and of the trees of these children,
  with the same maps, so that its sum of energies is that of `T` plus those of the trees of
  these children (`HasSameSpheres.hasSphereSum`). Every property of maps that constant maps,
  the spheres of `T` and those of the trees of the children have, such as smoothness or
  pseudoholomorphy, holds for all of its spheres. Each of its levels comes from a level of `T`,
  from a level of the tree of a child, or, with a constant sphere, from a level that is not a
  leaf of a tree of rescaled differences: one for several children meeting at a point of a level
  of `T`, or one in a neck.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open SymplecticGeometry (IsConvergentRoot)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer.BubbleLevelTree

/-- **The trees `S k` of children put on the levels and into the necks of a tree `T`.** Let
`T` carry the spheres `u`, let `Rd c ν` read the points of the level `c` of `T` at time `ν`,
with centres `p c ν`, and let each child `k` of a type `κ` come with points `y k ν`, a limit
`v k` and a tree `S k` with spheres `V k`. The structure gathers:

* a subsequence `φ` and finite sets `s` and `t` of children, with levels `l b` and limits `q b`
  for the children of `s` and levels `nt a` with parents `mt a` for those of `t`, such that the
  children are sorted along `φ` as `IsLevelsAndNecks` says: those outside `s` and `t` tend to
  `∞`, those of `s` lie on the levels `l b` and those of `t` in the necks above the levels
  `nt a`;
* a datum `hang` of `HangAndSplice` for the readings of these children along `φ`: a further
  subsequence `hang.φ`, the tree `hang.R` with the trees of `s` hung on the levels of `T`, its
  embeddings, and the trees of rescaled differences on its levels and in its necks.

The tree `hang.R.spliceAllNeckTrees (hang.ιT ∘ nt) hang.hleaf (S ·)`, which puts the trees `S a`
of the children of `t` at the leaves of the trees in the necks, with the spheres of `hang.R`, of
the `S a` and constant ones on the other levels of the neck trees, then satisfies
`HangAndSplice.IsSplice` (`isSplice`), and has at least two children at every level other than
its root with a constant sphere (`two_le_natCard`). Its root is the image of the root of `T`
(`root_eq`); each `S k` for `k` in `s` or `t` is a full subtree by
`spliceAllNeckTreesEmbedding hang.ιS` (`isFullSubtreeEmbedding`) that does not send the root of
`S k` to the root (`root_ne`); and each of its levels comes from a level of `T`, of some `S k`,
of some `hang.P k` or of some neck tree (`exists_eq`). -/
structure LevelsAndNecksSplice {M : Type} [TopologicalSpace M] (T : BubbleLevelTree 0)
    (u : T.ι → OnePoint ℂ → M) (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (p : T.ι → ℕ → ℝ × ℝ)
    {κ : Type} (y : κ → ℕ → OnePoint ℂ) (v : κ → M) (S : κ → BubbleLevelTree 0)
    (V : ∀ k, (S k).ι → OnePoint ℂ → M) where
  /-- The subsequence along which the children are sorted. -/
  φ : ℕ → ℕ
  strictMono_φ : StrictMono φ
  /-- The children on the levels of `T`. -/
  s : Finset κ
  /-- The children in the necks of `T`. -/
  t : Finset κ
  /-- The level of each child of `s`. -/
  l : s → T.ι
  /-- The limit of the points of each child of `s`, on its level. -/
  q : s → ℝ × ℝ
  /-- The level above whose neck each child of `t` falls. -/
  nt : t → T.ι
  /-- The parent of `nt a`, on which the points of `a` are read. -/
  mt : t → T.ι
  isLevelsAndNecks : T.IsLevelsAndNecks u Rd p y v φ s t l q nt mt
  /-- The trees of `s` hung on the levels of `T`, and the trees of rescaled differences on its
  levels and in its necks, along a further subsequence. -/
  hang : T.HangAndSplice u l (fun b ν ↦ Rd (l b) (φ ν) (y b (φ ν))) q (fun b : s ↦ S b)
    (fun b ↦ V b) nt (fun j ν ↦ p j (φ ν)) fun a ν ↦ Rd (mt a) (φ ν) (y a (φ ν))
  /-- The trees of the children of `t`, put into the necks of `hang.R`, satisfy
  `HangAndSplice.IsSplice`. -/
  isSplice : hang.IsSplice (fun a : t ↦ S a) fun a : t ↦ V a
  /-- Every level other than the root with a constant sphere has at least two children. -/
  two_le_natCard : ∀ X,
    X ≠ (hang.R.spliceAllNeckTrees (hang.ιT ∘ nt) hang.hleaf (fun a : t ↦ S a)).root →
    (∀ z z',
      replaceLeavesSphere
          (spliceNecksSphere hang.U fun (r : range (hang.ιT ∘ nt)) _ _ ↦ hang.U r ∞)
          (fun a : t ↦ V a) X z =
        replaceLeavesSphere
          (spliceNecksSphere hang.U fun (r : range (hang.ιT ∘ nt)) _ _ ↦ hang.U r ∞)
          (fun a : t ↦ V a) X z') →
    2 ≤ Nat.card {k // (hang.R.spliceAllNeckTrees (hang.ιT ∘ nt) hang.hleaf
      (fun a : t ↦ S a)).parent k = Option.some X}

namespace LevelsAndNecksSplice

variable {M : Type} [TopologicalSpace M] {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M}
  {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ} {p : T.ι → ℕ → ℝ × ℝ} {κ : Type}
  {y : κ → ℕ → OnePoint ℂ} {v : κ → M} {S : κ → BubbleLevelTree 0}
  {V : ∀ k, (S k).ι → OnePoint ℂ → M}

/-- **The root of the tree with the children put in is the image of the root of `T`.** No child
of `C.t` falls into the neck above the root of `T`, since each level `C.nt a` has a parent. -/
theorem root_eq (C : T.LevelsAndNecksSplice u Rd p y v S V) :
    (C.hang.R.spliceAllNeckTrees (C.hang.ιT ∘ C.nt) C.hang.hleaf (fun a : C.t ↦ S a)).root =
      C.hang.R.spliceAllNeckTreesInl (C.hang.ιT ∘ C.nt) C.hang.hleaf (fun a : C.t ↦ S a)
        (C.hang.ιT T.root) :=
  C.hang.isHangEmbedding.inl.spliceAllNeckTrees_root_of_forall_ne
    (fun a ha ↦ by simpa [ha] using C.isLevelsAndNecks.parent_eq a) C.hang.hleaf _

/-- **The tree `S k` of each child `k` of `C.s` or `C.t` is a full subtree of the tree with the
children put in**, by `spliceAllNeckTreesEmbedding C.hang.ιS`, with its spheres. -/
theorem isFullSubtreeEmbedding (C : T.LevelsAndNecksSplice u Rd p y v S V)
    (k : {k // k ∈ C.s ∨ k ∈ C.t}) :
    (C.hang.R.spliceAllNeckTrees (C.hang.ιT ∘ C.nt) C.hang.hleaf
        (fun a : C.t ↦ S a)).IsFullSubtreeEmbedding
      (replaceLeavesSphere
        (spliceNecksSphere C.hang.U fun (r : range (C.hang.ιT ∘ C.nt)) _ _ ↦ C.hang.U r ∞)
        (fun a : C.t ↦ V a))
      (S k) (V k)
      (C.hang.R.spliceAllNeckTreesEmbedding (C.hang.ιT ∘ C.nt) C.hang.hleaf S C.hang.ιS k) :=
  isFullSubtreeEmbedding_spliceAllNeckTreesEmbedding C.isSplice.isFullSubtreeEmbedding_S
    C.isSplice.isFullSubtreeEmbedding_N k

/-- **No tree `S k` of a child has its root at the root of the tree with the children put in.** -/
theorem root_ne (C : T.LevelsAndNecksSplice u Rd p y v S V) (k : {k // k ∈ C.s ∨ k ∈ C.t}) :
    C.hang.R.spliceAllNeckTreesEmbedding (C.hang.ιT ∘ C.nt) C.hang.hleaf S C.hang.ιS k
        (S k).root ≠
      (C.hang.R.spliceAllNeckTrees (C.hang.ιT ∘ C.nt) C.hang.hleaf (fun a : C.t ↦ S a)).root :=
  spliceAllNeckTreesEmbedding_root_ne (fun b ↦ by
    rw [C.hang.isHangEmbedding.root_eq]
    exact C.hang.isHangEmbedding.inr_ne_inl b _ _) k

/-- **The tree `S b` of a child of `C.s` enters the tree with the children put in through
`C.hang.R`**: its embedding `spliceAllNeckTreesEmbedding C.hang.ιS` is `C.hang.ιS b` followed by
`spliceAllNeckTreesInl`. -/
theorem spliceAllNeckTreesEmbedding_apply_of_mem_s (C : T.LevelsAndNecksSplice u Rd p y v S V)
    (b : C.s) (j : (S b).ι) :
    C.hang.R.spliceAllNeckTreesEmbedding (C.hang.ιT ∘ C.nt) C.hang.hleaf S C.hang.ιS
        ⟨b, .inl b.property⟩ j =
      C.hang.R.spliceAllNeckTreesInl (C.hang.ιT ∘ C.nt) C.hang.hleaf (fun a : C.t ↦ S a)
        (C.hang.ιS b j) :=
  spliceAllNeckTreesEmbedding_apply_of_mem C.hang.ιS ⟨b, .inl b.property⟩ b.property j

/-- **The tree `S a` of a child of `C.t` enters the tree with the children put in at the
leaves of a neck tree**: its embedding `spliceAllNeckTreesEmbedding C.hang.ιS` is
`spliceAllNeckTreesInr` at `a`, since `a` is not in `C.s`. -/
theorem spliceAllNeckTreesEmbedding_apply_of_mem_t (C : T.LevelsAndNecksSplice u Rd p y v S V)
    (a : C.t) (j : (S a).ι) :
    C.hang.R.spliceAllNeckTreesEmbedding (C.hang.ιT ∘ C.nt) C.hang.hleaf S C.hang.ιS
        ⟨a, .inr a.property⟩ j =
      C.hang.R.spliceAllNeckTreesInr (C.hang.ιT ∘ C.nt) C.hang.hleaf (fun a : C.t ↦ S a) a j :=
  spliceAllNeckTreesEmbedding_apply_of_notMem C.hang.ιS ⟨a, .inr a.property⟩
    (Finset.disjoint_right.1 (Finset.disjoint_coe.1 C.isLevelsAndNecks.disjoint) a.property) j

/-- **Where each level of the tree with the children put in comes from, with its sphere.** Each
level is the image of a level `c` of `T`, with the sphere `u c`; of a level `j` of a tree `S k`
of a child of `C.s` or `C.t`, with the sphere `V k j`; of a constant level of a tree
`C.hang.P k` of rescaled differences, with the constant sphere at the value of `u k.1` at `k.2`;
or of a level of the neck tree above `C.nt a` outside its leaves, with the constant sphere at
the value of `u (C.nt a)` at `∞`. -/
theorem exists_eq (C : T.LevelsAndNecksSplice u Rd p y v S V)
    (X : (C.hang.R.spliceAllNeckTrees (C.hang.ιT ∘ C.nt) C.hang.hleaf (fun a : C.t ↦ S a)).ι) :
    (∃ c, C.hang.R.spliceAllNeckTreesInl (C.hang.ιT ∘ C.nt) C.hang.hleaf (fun a : C.t ↦ S a)
        (C.hang.ιT c) = X ∧
      replaceLeavesSphere
        (spliceNecksSphere C.hang.U fun (r : range (C.hang.ιT ∘ C.nt)) _ _ ↦ C.hang.U r ∞)
        (fun a : C.t ↦ V a) X = u c) ∨
    (∃ k j,
      C.hang.R.spliceAllNeckTreesEmbedding (C.hang.ιT ∘ C.nt) C.hang.hleaf S C.hang.ιS k j = X ∧
      replaceLeavesSphere
        (spliceNecksSphere C.hang.U fun (r : range (C.hang.ιT ∘ C.nt)) _ _ ↦ C.hang.U r ∞)
        (fun a : C.t ↦ V a) X = V k j) ∨
    (∃ k x, C.hang.R.spliceAllNeckTreesInl (C.hang.ιT ∘ C.nt) C.hang.hleaf (fun a : C.t ↦ S a)
        (C.hang.ιP k x) = X ∧
      replaceLeavesSphere
        (spliceNecksSphere C.hang.U fun (r : range (C.hang.ιT ∘ C.nt)) _ _ ↦ C.hang.U r ∞)
        (fun a : C.t ↦ V a) X = fun _ ↦ u k.val.1 (equivRealProdCLM.symm k.val.2 : ℂ)) ∨
    ∃ a x hx, C.hang.R.spliceAllNeckTreesNeck (C.hang.ιT ∘ C.nt) C.hang.hleaf
        (fun a : C.t ↦ S a) ⟨C.hang.ιT (C.nt a), a, rfl⟩ x hx = X ∧
      replaceLeavesSphere
        (spliceNecksSphere C.hang.U fun (r : range (C.hang.ιT ∘ C.nt)) _ _ ↦ C.hang.U r ∞)
        (fun a : C.t ↦ V a) X = fun _ ↦ u (C.nt a) ∞ := by
  have K := C.isSplice
  obtain ⟨c, rfl⟩ | ⟨b, j, rfl⟩ | ⟨k, x, rfl⟩ | ⟨a, x, hx, rfl⟩ | ⟨a, j, rfl⟩ := K.exists_eq X
  · exact .inl ⟨c, rfl, K.sphere_inl_ιT c⟩
  · refine .inr (.inl ⟨⟨b, .inl b.property⟩, j, C.spliceAllNeckTreesEmbedding_apply_of_mem_s b j,
      ?_⟩)
    simpa using (K.isFullSubtreeEmbedding_S b).sphere_eq j
  · exact .inr (.inr (.inl ⟨k, x, rfl, K.sphere_inl_ιP k x⟩))
  · exact .inr (.inr (.inr ⟨a, x, hx, rfl, K.sphere_neck a x hx⟩))
  · refine .inr (.inl ⟨⟨a, .inr a.property⟩, j, C.spliceAllNeckTreesEmbedding_apply_of_mem_t a j,
      ?_⟩)
    simp

/-- **Every sphere of the tree with the children put in has each property of maps that holds for
the constant maps, the spheres `u c` of `T` and the spheres `V k j` of the trees `S k`**, such as
smoothness or pseudoholomorphy. -/
theorem forall_sphere (C : T.LevelsAndNecksSplice u Rd p y v S V)
    {Q : (OnePoint ℂ → M) → Prop} (hc : ∀ m, Q fun _ ↦ m) (hu : ∀ c, Q (u c))
    (hV : ∀ k j, Q (V k j))
    (X : (C.hang.R.spliceAllNeckTrees (C.hang.ιT ∘ C.nt) C.hang.hleaf (fun a : C.t ↦ S a)).ι) :
    Q (replaceLeavesSphere
      (spliceNecksSphere C.hang.U fun (r : range (C.hang.ιT ∘ C.nt)) _ _ ↦ C.hang.U r ∞)
      (fun a : C.t ↦ V a) X) := by
  obtain ⟨c, -, h⟩ | ⟨k, j, -, h⟩ | ⟨k, x, -, h⟩ | ⟨a, x, hx, -, h⟩ := C.exists_eq X <;>
    rw [h]
  exacts [hu c, hV k j, hc _, hc _]

end LevelsAndNecksSplice

end SymplecticGeometry.Floer.BubbleLevelTree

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

/-- **The trees of a sphere component's children, on the levels and in the necks of the tree of
its limit.** Take the setting of `exists_pos_forall_exists_strictMono_isLevelsAndNecks`, with a
positive function `δ₀` on the simplex, trajectories `x ν`, a sphere component `a ν` with distinct
children `b k ν`, a limit `L` with a tree `T` of spheres `u` and trees `SA z` and `SB z` embedded
in it, and the points `y k ν` of the children on `a ν`. Assume moreover that the spheres `u` are
attached, that every level of `T` other than its root with a constant sphere has at least two
children, and that each child `k` comes with a tree `S k` of attached spheres `V k` whose root
sphere takes at `∞` the limit `v k`, and on which every level with a constant sphere has at least
two children.

Then there are readings `D.R` and centres `D.p` (`BubbleLevelTree.ReadingsAndCentres`) as in
`exists_pos_forall_exists_strictMono_isLevelsAndNecks`, and the trees `S k` of the children on the
levels and in the necks of `T`, put into one tree along a subsequence as
`BubbleLevelTree.LevelsAndNecksSplice` says. Each property of maps that holds for constant maps,
the spheres of `T` and those of the `S k` holds for every sphere of that tree
(`BubbleLevelTree.LevelsAndNecksSplice.forall_sphere`). -/
theorem exists_pos_forall_exists_strictMono_graft_levels_spliceAllNeckTrees {e : M → F}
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
      ∀ (T : BubbleLevelTree 0) ⦃u : T.ι → OnePoint ℂ → M⦄, u T.root = L.w₀ → T.IsAttached u →
      (∀ c ≠ T.root, (∀ z z', u c z = u c z') →
        2 ≤ Nat.card {d // T.parent d = Option.some c}) →
      ∀ (SA : (z : L.affine.bubblingZ) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y)))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val)),
      (∀ z, (SA z).IsBalanced η) → (∀ z, (SA z).IsAttached (SA z).sphere) →
      ∀ (fA : ∀ z, (SA z).ι ↪ T.ι),
      (∀ z, T.IsFullSubtreeEmbedding u (SA z).toBubbleLevelTree (SA z).sphere (fA z)) →
      (∀ z, T.parent (fA z (SA z).root) = Option.some T.root) →
      (∀ z, T.w (fA z (SA z).root) = z.val) →
      ∀ (SB : (z : L.atInfty.bubblingZ) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (a ν).property
            (g ν (invChart.symm (equivRealProdCLM.symm y))))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val)),
      (∀ z, (SB z).IsBalanced η) → (∀ z, (SB z).IsAttached (SB z).sphere) →
      ∀ (fB : ∀ z, (SB z).ι ↪ T.ι),
      (∀ z, T.IsFullSubtreeEmbedding u (SB z).toBubbleLevelTree (SB z).sphere (fB z)) →
      (∀ z, T.parent (fB z (SB z).root) = Option.some T.root) →
      (∀ z, T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹) →
      (∀ c, T.parent c = Option.some T.root →
        (∃ z ∈ L.affine.bubblingZ, T.w c = z) ∨
        ∃ z ∈ L.atInfty.bubblingZ, T.w c = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹) →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      ∀ ⦃S : κ → BubbleLevelTree 0⦄ ⦃V : ∀ k, (S k).ι → OnePoint ℂ → M⦄,
      (∀ k, (S k).IsStableAttached (V k) (v k)) →
      ∃ D : T.ReadingsAndCentres (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ fA z)
          (fun z ↦ (SB z).toBubbleTreeLevels) (fun z ↦ fB z),
        Nonempty (T.LevelsAndNecksSplice u D.R D.p y v S V) := by
  classical
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_isLevelsAndNecks σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg g' hg' v hv δ η L hη hL0 T u hu huA huS SA hSAb hSAa
    fA hfA hrA hwA SB hSBb hSBa fB hfB hrB hfBr hTr y hy S V hSV ↦ ?_⟩
  have hV (k : κ) := (hSV k).isAttached
  have hVr (k : κ) := (hSV k).apply_root_infty
  have hVS (k : κ) := (hSV k).isStable.two_le_natCard
  obtain ⟨D, φ, hφ, s, t, l, q, nt, mt, hD⟩ :=
    H hb hab hg hg' hv L hη hL0 T hu SA hSAb hSAa fA hfA hrA hwA SB hSBb hSBa fB hfB hrB hfBr hTr
      hy
  obtain ⟨s, rfl⟩ : ∃ s' : Finset κ, ↑s' = s := ⟨s.toFinite.toFinset, Set.Finite.coe_toFinset _⟩
  obtain ⟨t, rfl⟩ : ∃ t' : Finset κ, ↑t' = t := ⟨t.toFinite.toFinset, Set.Finite.coe_toFinset _⟩
  have hVr' : (fun b : (↑s : Set κ) ↦ v b) = fun b : (↑s : Set κ) ↦ V b (S b).root ∞ :=
    funext fun b ↦ (hVr b).symm
  have hl := hD.isLevelData
  rw [hVr'] at hl
  obtain ⟨G, hG⟩ :=
    exists_strictMono_isRescalingTree_graft_levels_spliceAllNeckTrees T huA l
      (fun b ↦ hV b) hl nt hD.isNeckData
  have K := hG (fun a : t ↦ S a) (fun a ↦ hV a) fun a ↦ by rw [hVr, hD.apply_eq]
  -- No level of a neck is the root of `T`, so the root of the new tree is that of `G.R`.
  have hroot := G.isHangEmbedding.inl.spliceAllNeckTrees_root_of_forall_ne (n := nt)
    (fun a ha ↦ by simpa [ha] using hD.parent_eq a) G.hleaf fun a : t ↦ S a
  exact ⟨D, ⟨{
    φ := φ, strictMono_φ := hφ, s := s, t := t, l := l, q := q, nt := nt, mt := mt
    isLevelsAndNecks := hD, hang := G, isSplice := K
    two_le_natCard := fun X hX ↦ K.two_le_natCard (fun b ↦ ⟨hVS b⟩) (fun a ↦ ⟨hVS a⟩) X
      fun c hc ↦ huS c (by
        rintro rfl
        exact hX (hroot.trans hc).symm) }⟩⟩

end SymplecticGeometry.Floer.Trajectory

end
