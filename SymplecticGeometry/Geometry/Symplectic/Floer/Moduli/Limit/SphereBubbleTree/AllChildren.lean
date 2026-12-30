/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Merge
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ReplaceLeavesEmbedding
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RescalingTreeJoin
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint

/-!
# One sphere component's limit, merged with the trees of all its children

`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children` (`Merge.lean`) merges
the limit `L` of a sphere component `a ν` with the trees `S k` of those of its children whose
points on `a ν` do not tend to `∞`, and its tree may be a single constant level that is not
stable. This file gives a merge step that leaves out no child and always has a stable tree, so
that it can be applied again at the parent of `a ν`.

The point of a child `k` that tends to `∞` gives `v k = L.w₀ ∞`: the values of the child at its
node toward `a ν` are those of `a ν` at the point of the child, and these tend to `L.w₀ ∞` since
`∞` does not bubble (`SphereBubbleTreeLimit.tendsto_sphereMap_of_tendsto_invChart_symm`, as in
`SphereBubbleTreeLimit.w₀_infty_eq_of_parent_eq_some`). So the tree of `Merge.lean` and the trees
`S k` of these children all have root spheres with the value `L.w₀ ∞` at `∞`.

These trees are joined where they meet in the limit. Read in the chart at `∞` of `a ν`
(`OnePoint.invChart`), the points `y k ν` of these children tend to `0`, which stands for the
point `∞` and so for the tree of `Merge.lean`. The points are eventually pairwise distinct and
distinct from `0`: distinct children are attached at distinct points
(`SymplecticGeometry.Floer.TrajectoryDomain.injOn_invChart_of_apply_eq_flagPointToward`), and
no child at the node of `a ν` along its `parentDart`, which `g ν` sends `∞` to
(`SymplecticGeometry.Floer.TrajectoryDomain.flagPoint_parentDart_ne_flagPointToward`). With at
least two trees, along a further subsequence, the points form a tree of rescaled differences
(`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`), and the trees are put in place of its
leaves, with the constant sphere `L.w₀ ∞` on its other levels
(`SymplecticGeometry.Floer.BubbleLevelTree.exists_isStableAttached_isFullSubtreeEmbedding`):
these constant levels are the ghost spheres between the limit of `a ν` and the children whose
points come together at `∞`, as in the proof of Theorem 5.3.1 of [McDuffSalamon2012]. With one
tree, that tree is kept. Either way each joined tree is a full subtree of the result, and with
several trees the result is the tree of rescaled differences with its leaves replaced
(`SymplecticGeometry.Floer.BubbleLevelTree.IsReplaceLeavesEmbedding`).

The tree of `Merge.lean` is left out when it is a single constant level: then the spheres of the
tree of `L` and of the trees of the children whose points do not tend to `∞` are all constant,
and only the points of the children are joined. If nothing is then left, every sphere of a tree
of `L` and of the trees of the children is constant. This is stated as an identification of their
non-constant spheres with those of the empty family (`SphereSum.lean`).

In both cases the theorem identifies the non-constant spheres with their maps
(`SymplecticGeometry.Floer.HasSameSpheres`): those of the joined tree are those of the tree of
`L` and of the trees of all the children. This is the identification of `Merge.lean` together
with that of the join, regrouped by `SphereSum.lean`. It gives the sums of functions that vanish
on constant maps (`SymplecticGeometry.Floer.HasSameSpheres.hasSphereSum_sumElim_sigma`). The
energy is one (`SmoothTwoForm.energy_const`), and its sum over the tree of spheres of `L` is
`L.totalEnergy`, the energy of `L.w₀` plus the masses of the bubbling points of `L`
(`SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy`).

## Main results

* `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const`: along a
  subsequence that depends on a given tree of spheres of `L`, either a stable tree of smooth,
  pseudoholomorphic, attached spheres whose root sphere takes the value `L.w₀ ∞` at `∞` and whose
  non-constant spheres are those of the tree of `L` and of the trees of all the children, in which
  the tree of `Merge.lean`, unless it is a single constant level, and the trees of the children
  whose points tend to `∞` are full subtrees, and which, when there are several of these, is the
  tree of rescaled differences of their points in the chart at `∞` with its leaves replaced by
  them, and each level of which is a level of the tree of `L`, a level of the tree of a child, or
  a constant level of a tree of rescaled differences of the points of the children on `a ν`; or
  every sphere of these trees is constant.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer.Trajectory

open TauCeti NodalGluing BubbleLevelTree
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (σ : JHSimplex ω n)
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- The points `y k` of distinct children `b k` of `a`, read in the chart at `∞` through `g`,
which sends `∞` to the node of `a` along its `parentDart`, are pairwise distinct and distinct
from `0`, when none of them is `0`. -/
private theorem injective_optionElim_invChart {D : TrajectoryDomain} {ι : Type*}
    {a : {v // v ∉ range D.cylinders}} {b : ι → {v // v ∉ range D.cylinders}}
    (hb : Injective b) (hab : ∀ k, D.parent (b k) = Option.some a) {g : OnePoint ℂ → OnePoint ℂ}
    (hginf : g ∞ = (flagPoint D.data (D.parentDart a)).2) {y : ι → OnePoint ℂ}
    (hy0 : ∀ k, y k ≠ ((0 : ℂ) : OnePoint ℂ)) (hy : ∀ k, g (y k) = D.flagPointToward a (b k)) :
    Injective fun i : Option ι ↦ i.elim (0 : ℝ × ℝ) fun k ↦ equivRealProdCLM (invChart (y k)) := by
  have hinj : Injective fun k ↦ equivRealProdCLM (invChart (y k)) := fun k k' h ↦
    TrajectoryDomain.injOn_invChart_of_apply_eq_flagPointToward hb hab hy (hy0 k) (hy0 k') h
  have hne (k : ι) : equivRealProdCLM (invChart (y k)) ≠ 0 := fun h0 ↦ by
    have hne : y k ≠ ∞ := fun h ↦
      TrajectoryDomain.flagPoint_parentDart_ne_flagPointToward (hab k)
        (by rw [← hginf, ← h]; exact hy k)
    exact invChart_ne_zero hne (hy0 k) ((map_eq_zero_iff _ equivRealProdCLM.injective).1 h0)
  exact Option.injective_iff.2 ⟨hinj, by rintro ⟨k, hk⟩; exact hne k hk⟩

omit [I.Boundaryless] [TopologicalSpace M] [CompactSpace M] in
/-- **Where the levels of a joined tree come from.** Let `R₀` be a tree with spheres `U₀`, in
which the trees `S k`, `k ∈ s`, are full subtrees through `ι k`, with an account `C` of its
levels from a tree `T` (`BubbleLevelTree.LevelSources`), whose trees of rescaled differences are
along `ψ₁` and have points that are sequences `z ∘ φ₁` with `Y z`, and which has every level of
`T` but its root. Let `R` be a tree with spheres `U` in which `R₀`, indexed by `none`, and the
trees `S k`, `k ∉ s`, indexed by `some k`, are full subtrees through `ιS`, for the indices of a
set `A` that has every `some k` and has `none` unless `R₀` is a single level with a constant
sphere. Let every level of `R` be a level of one of these trees, or a constant level of a tree of
rescaled differences along `Φ ∘ φ'`, with `Φ = φ₁ ∘ ψ₁`, of points `z` with `Y z`, mapped into
`R` as `BubbleLevelTree.IsConstLevelsMap` says.

If the levels of `T` other than its root and the trees `S k` are stable, then the levels of `T`
that `C` has, when `none ∈ A`, and all the trees `S k` sit in `R` with their spheres, a level of
`T` left out is its root, and every level of `R` is one of these, or a constant level of such a
tree of rescaled differences. -/
private theorem exists_levels_of_join {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M}
    (hT : ∀ c, c ≠ T.root → (∀ z z', u c z = u c z') →
      2 ≤ Nat.card {d // T.parent d = Option.some c})
    {κ : Type} {s : Finset κ} {S : κ → BubbleLevelTree 0} {V : ∀ k, (S k).ι → OnePoint ℂ → M}
    (hS : ∀ k, (S k).IsStable (V k)) {R₀ : BubbleLevelTree 0} {U₀ : R₀.ι → OnePoint ℂ → M}
    {ι : ∀ k : {k // k ∈ s}, (S k).ι ↪ R₀.ι}
    (hι : ∀ k : {k // k ∈ s}, R₀.IsFullSubtreeEmbedding U₀ (S k) (V k) (ι k))
    {φ₁ ψ₁ Φ : ℕ → ℕ} (hφ₁ : StrictMono φ₁) (hΦ : Φ = φ₁ ∘ ψ₁) {Z : T.ι → Set (ℕ → ℝ × ℝ)}
    (C : R₀.LevelSources U₀ T u (fun k : {k // k ∈ s} ↦ S k) ι ψ₁ Z)
    (hCD : ∀ c ∉ C.D, c = T.root) {Y : (ℕ → ℝ × ℝ) → Prop}
    (hZ : ∀ c, ∀ z ∈ Z c, ∃ z', z = (fun ν ↦ z' (φ₁ ν)) ∧ Y z')
    {A : Set (Option {k // k ∉ s})} (hsomeA : ∀ k, Option.some k ∈ A)
    (hnoneA : none ∉ A → (∀ c, c = R₀.root) ∧ ∀ z z', U₀ R₀.root z = U₀ R₀.root z')
    {R : BubbleLevelTree 0} {U : R.ι → OnePoint ℂ → M}
    {ιS : ∀ i : A, (i.val.elim R₀ fun k ↦ S k).ι ↪ R.ι}
    (hfull : ∀ i : A, R.IsFullSubtreeEmbedding U (i.val.elim R₀ fun k ↦ S k)
      (@Option.rec {k // k ∉ s} (fun i ↦ (i.elim R₀ fun k ↦ S k).ι → OnePoint ℂ → M) U₀
        (fun k ↦ V k) i.val) (ιS i))
    {φ' : ℕ → ℕ} (hφ' : StrictMono φ')
    (hcov : ∀ X, (∃ i j, ιS i j = X) ∨
      ∃ (wQ : ℝ × ℝ) (Q : BubbleLevelTree wQ) (τ : Type) (eQ : τ ↪ Q.ι)
        (zQ : τ → ℕ → ℝ × ℝ) (cQ : Q.ι → ℕ → ℝ × ℝ) (εQ : Q.ι → ℕ → ℝ)
        (ιQ : {x // x ∉ range eQ} → R.ι) (B : Option R.ι) (m : M),
        Q.IsRescalingTree zQ wQ (Φ ∘ φ') eQ cQ εQ ∧ (∀ i, Y (zQ i)) ∧
        R.IsConstLevelsMap U Q eQ B m ιQ ∧ X ∈ range ιQ) :
    ∃ (D : Set T.ι) (ιT : D ↪ R.ι) (ιK : ∀ k, (S k).ι ↪ R.ι),
      (∀ c, U (ιT c) = u c) ∧ (∀ c ∉ D, c = T.root ∧ (c ∉ C.D ∨ none ∉ A)) ∧
      (∀ k, R.IsFullSubtreeEmbedding U (S k) (V k) (ιK k)) ∧
      ∀ X, (∃ c, ιT c = X) ∨ (∃ k j, ιK k j = X) ∨
      ∃ (wQ : ℝ × ℝ) (Q : BubbleLevelTree wQ) (τ : Type) (eQ : τ ↪ Q.ι)
        (zQ : τ → ℕ → ℝ × ℝ) (cQ : Q.ι → ℕ → ℝ × ℝ) (εQ : Q.ι → ℕ → ℝ)
        (ιQ : {x // x ∉ range eQ} → R.ι) (B : Option R.ι) (m : M),
        Q.IsRescalingTree zQ wQ (Φ ∘ φ') eQ cQ εQ ∧ (∀ i, Y (zQ i)) ∧
        R.IsConstLevelsMap U Q eQ B m ιQ ∧ X ∈ range ιQ := by
  classical
  -- A child whose point does not tend to `∞` makes the merged tree more than one constant
  -- level, so that tree is joined.
  have hnone (k : {k // k ∈ s}) : none ∈ A := by
    by_contra h
    obtain ⟨hone, hc⟩ := hnoneA h
    have h2 := (hS k).two_le_natCard (S k).root fun z z' ↦ by
      rw [← (hι k).sphere_eq, hone (ι k _)]; exact hc z z'
    have : Subsingleton {d // (S k).parent d = Option.some (S k).root} :=
      ⟨fun d d' ↦ Subtype.ext ((ι k).injective ((hone _).trans (hone _).symm))⟩
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  -- The levels of `T` that the merged tree has, when it is joined.
  let D : Set T.ι := {c | c ∈ C.D ∧ none ∈ A}
  let ιT : D ↪ R.ι := ⟨fun c ↦ ιS ⟨none, c.property.2⟩ (C.ιT ⟨c, c.property.1⟩), fun c c' h ↦
    Subtype.ext (Subtype.mk.inj (C.ιT.injective ((ιS _).injective h)))⟩
  have hιT (c : D) : U (ιT c) = u c :=
    ((hfull ⟨none, c.property.2⟩).sphere_eq _).trans (C.sphere_ιT _)
  -- A level of `T` that is lost is its root, and `L.w₀` is then constant.
  have hD (c : T.ι) (hc : c ∉ D) : c = T.root ∧ (c ∉ C.D ∨ none ∉ A) := by
    by_cases hcD : c ∈ C.D
    · have hA : none ∉ A := fun h ↦ hc ⟨hcD, h⟩
      obtain ⟨hone, hc'⟩ := hnoneA hA
      refine ⟨by_contra fun hcr ↦ ?_, .inr hA⟩
      have h2 := hT c hcr fun z z' ↦ by
        rw [← C.sphere_ιT ⟨c, hcD⟩, hone (C.ιT _)]; exact hc' z z'
      have hd (d : {d // T.parent d = Option.some c}) : d.val ∈ C.D := by
        by_contra h'
        have hd := d.property
        rw [hCD d.val h', parent_root] at hd
        cases hd
      have : Subsingleton {d // T.parent d = Option.some c} :=
        ⟨fun d d' ↦ Subtype.ext (Subtype.mk.inj (C.ιT.injective
          ((hone (C.ιT ⟨d, hd d⟩)).trans (hone (C.ιT ⟨d', hd d'⟩)).symm)))⟩
      have := Finite.card_le_one_iff_subsingleton.2 this
      omega
    · exact ⟨hCD c hcD, .inl hcD⟩
  -- The trees of all the children in the joined tree.
  let ιK (k : κ) : (S k).ι ↪ R.ι :=
    if hk : k ∈ s then (ι ⟨k, hk⟩).trans (ιS ⟨none, hnone ⟨k, hk⟩⟩)
    else ιS ⟨Option.some ⟨k, hk⟩, hsomeA _⟩
  have hιK_mem (k : κ) (hk : k ∈ s) :
      ιK k = (ι ⟨k, hk⟩).trans (ιS ⟨none, hnone ⟨k, hk⟩⟩) := dite_eq_left hk
  have hιK_not (k : κ) (hk : k ∉ s) : ιK k = ιS ⟨Option.some ⟨k, hk⟩, hsomeA _⟩ := dite_eq_right hk
  have hK (k : κ) : R.IsFullSubtreeEmbedding U (S k) (V k) (ιK k) := by
    by_cases hk : k ∈ s
    · rw [hιK_mem k hk]; exact (hι ⟨k, hk⟩).trans (hfull ⟨none, hnone ⟨k, hk⟩⟩)
    · rw [hιK_not k hk]; exact hfull ⟨Option.some ⟨k, hk⟩, hsomeA _⟩
  -- The points of the trees of rescaled differences of `C`, before the reindexing by `φ₁`.
  choose zC hzC hzC' using fun k i ↦ hZ _ _ (C.zP_mem k i)
  -- The trees of rescaled differences of `C` stay such trees along `φ₁ ∘ ψ₁ ∘ φ'`.
  have hCresc (k : C.κP) : (C.P k).IsRescalingTree (zC k) (C.wP k) (Φ ∘ φ') (C.eP k)
      (fun j n ↦ C.cP k j (invFun φ₁ n)) (fun j n ↦ C.εP k j (invFun φ₁ n)) := by
    have h : (fun i ν ↦ zC k i (φ₁ ν)) = C.zP k := funext fun i ↦ (hzC k i).symm
    rw [hΦ]
    exact ((h ▸ C.isRescalingTree k).of_comp hφ₁.injective).comp_strictMono hφ'
  -- Each level of a joined tree is a level of `T`, of a tree `S k`, or a constant level of a
  -- tree of rescaled differences of `C`.
  have hSij (i : A) (j) : (∃ c, ιT c = ιS i j) ∨ (∃ k j', ιK k j' = ιS i j) ∨
      ∃ (wQ : ℝ × ℝ) (Q : BubbleLevelTree wQ) (τ : Type) (eQ : τ ↪ Q.ι)
        (zQ : τ → ℕ → ℝ × ℝ) (cQ : Q.ι → ℕ → ℝ × ℝ) (εQ : Q.ι → ℕ → ℝ)
        (ιQ : {x // x ∉ range eQ} → R.ι) (B : Option R.ι) (m : M),
        Q.IsRescalingTree zQ wQ (Φ ∘ φ') eQ cQ εQ ∧
        (∀ i, Y (zQ i)) ∧
        R.IsConstLevelsMap U Q eQ B m ιQ ∧ ιS i j ∈ range ιQ := by
    obtain ⟨_ | k, hi⟩ := i
    · rcases C.exists_eq j with ⟨c, rfl⟩ | ⟨k, j', rfl⟩ | ⟨k, x, rfl⟩
      · exact .inl ⟨⟨c, c.property, hi⟩, rfl⟩
      · refine .inr (.inl ⟨k, j', ?_⟩)
        rw [hιK_mem k k.property]
        rfl
      · obtain ⟨B, hB⟩ := (C.isConstLevelsMap k).exists_map_isLevelMap
          (hfull ⟨none, hi⟩).toIsLevelMap
        exact .inr (.inr ⟨_, C.P k, C.mP k, C.eP k, zC k, _, _, _, B, C.m k, hCresc k,
          hzC' k, hB, x, rfl⟩)
    · refine .inr (.inl ⟨k, j, ?_⟩)
      rw [hιK_not k k.property]
      rfl
  refine ⟨D, ιT, ιK, hιT, hD, hK, fun X ↦ ?_⟩
  rcases hcov X with ⟨i, j, rfl⟩ | h
  · exact hSij i j
  · exact .inr (.inr h)

/-- **A sphere component's limit, merged with the trees of all its children.** There is a
positive function `δ₀` on the simplex with the following property. Let `x ν` be trajectories,
`a ν` a sphere component with distinct children `b k ν`, for `k` in a finite type, `g ν` Möbius
maps sending `∞` to the node of `a ν` along its `parentDart`, toward its parent or its attached
cylinder, `g' k ν` parametrizations of the children sending `∞` to their nodes toward `a ν`, along
which the children tend to `v k` at these nodes, and `L` a limit of the reparametrized components
`a ν`, for `η < δ₀ L.b₀`, that does not bubble at `∞`. Let `y k ν` be the point of the child
`b k ν` on `a ν`, read through `g ν`, and let each child `k` come with a tree `S k` of attached
spheres `V k` whose root sphere takes the value `v k` at `∞`, on which every level with a
constant sphere has at least two children, and whose spheres are smooth and
`σ.J L.b₀`-holomorphic. Let `T`, with spheres `u`, be a tree of `L` with its trees at the bubbling
points (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`).

Then, along a subsequence `φ`, one of the following holds:

* there are a finite set `t` of children, every child outside `t` having points `y k (φ ν)` that
  tend to `∞`, and the tree `R₀` with spheres `U₀` of `Merge.lean`: attached, with root sphere
  `L.w₀`, or with `L.w₀` constant and root sphere taking the value `L.w₀ ∞` at `∞`, in which each
  `S k` for `k ∈ t` is a full subtree with its spheres (`BubbleLevelTree.IsFullSubtreeEmbedding`),
  and whose non-constant spheres correspond one to one, with the same maps, to the non-constant
  spheres `u` and those of the trees `S k` for `k ∈ t`. Index `R₀` by `none` and `S k`, for
  `k ∉ t`, by `some k`. There are a set `A` of these indices, holding every `some k`, and holding
  `none` unless `R₀` is a single level whose sphere is `L.w₀`, which is constant, and a tree `R`
  with spheres `U` that are attached, smooth and `σ.J L.b₀`-holomorphic, whose root sphere takes
  the value `L.w₀ ∞` at `∞`, on which every level with a constant sphere has at least two children,
  such that:
  * the non-constant spheres of `R` correspond one to one, with the same maps, to the non-constant
    spheres `u` and those of all the trees `S k`, and so, for every function `f` on maps
    `OnePoint ℂ → M`, with values in an additive commutative monoid, that vanishes on constant
    maps, the sum of `f` over the spheres `U` is its sum over the spheres `u` plus its sum over
    the spheres of all the trees `S k`;
  * every tree of `A` is a full subtree of `R` with its spheres, through `ιS`;
  * either `A` has one element and every level of `R` is a level of its tree; or `A` has at least
    two elements, and there is a tree `P` of rescaled differences
    (`BubbleLevelTree.IsRescalingTree`), along `φ`, of the points of `A`, read in the chart at `∞`
    and in the coordinates `Complex.equivRealProdCLM` (`0` for `none`, the image of
    `invChart (y k ν)` for `some k`), such that `R` is `P` with the leaf of each index replaced by
    its tree and the constant sphere `L.w₀ ∞` on the other levels of `P`
    (`BubbleLevelTree.IsReplaceLeavesEmbedding`);
  * with the trees `SA z`, `SB z` of `L` at its bubbling points in the two charts, their
    embeddings `fA z`, `fB z` into `T` (`SphereBubbleTreeLimit.IsTreeAt`), and readings `Rd`
    and centres `p` of the levels of `T`, given as in `Merge.lean`: the levels of a set `D` of
    levels of `T` go into `R` through `ιT` with their spheres, a level of `T` outside `D` is its
    root, and `L.w₀` is then constant; every tree `S k` is a full subtree of `R` with its
    spheres, through `ιK k`; and every level of `R` is `ιT c`, `ιK k j`, or the image of a
    level other than a leaf of a tree `Q` of rescaled differences along `φ`, whose levels other
    than its leaves go into `R` with their parents and a constant sphere
    (`BubbleLevelTree.IsConstLevelsMap`), and whose points are `0`, the points
    `invChart (y k ν)` in the coordinates `Complex.equivRealProdCLM`, the readings
    `Rd c ν (y k ν)` at a level `c` of `T`, or the centres `p c'` of the children `c'` of a level
    of `T`: the trees of `Merge.lean` at the levels of `T`, and the tree `P`;
* every sphere `u c` and every sphere of every tree `S k` is constant, and so, for every such
  `f`, its sum over the spheres `u` plus its sum over the spheres of all the trees `S k` is
  `0`.

For the energy, `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy` turns the sum over the
spheres `u` into `L.totalEnergy`, the energy of `L.w₀` plus the masses of the bubbling points
of both charts of `L`.

Unlike `exists_pos_forall_exists_strictMono_bubbleLevelTree_children`, this does not say that the
root sphere of `R` is `L.w₀`. -/
theorem exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type⦄ [Fintype κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ ν, Injective (b · ν)) →
      (∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν)) →
      ∀ ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic OnePoint.almostComplexStructure
        OnePoint.almostComplexStructure (g ν)) →
      (∀ ν, g ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (a ν))).2) →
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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ((∃ (t : Finset κ) (R₀ : BubbleLevelTree 0) (U₀ : R₀.ι → OnePoint ℂ → M),
          (∀ k ∉ t, Tendsto (fun ν ↦ y k (φ ν)) atTop (𝓝 ∞)) ∧
          (U₀ R₀.root = L.w₀ ∨ (∀ z z', L.w₀ z = L.w₀ z') ∧ U₀ R₀.root ∞ = L.w₀ ∞) ∧
          R₀.IsAttached U₀ ∧
          (∃ ι₀ : ∀ k : {k // k ∈ t}, (S k).ι ↪ R₀.ι,
            ∀ k : {k // k ∈ t}, R₀.IsFullSubtreeEmbedding U₀ (S k) (V k) (ι₀ k)) ∧
          HasSameSpheres U₀ (Sum.elim u (Sigma.uncurry fun k : {k // k ∈ t} ↦ V k)) ∧
          ∃ A : Set (Option {k // k ∉ t}), (∀ k, Option.some k ∈ A) ∧
          (none ∉ A → (∀ c, c = R₀.root) ∧ U₀ R₀.root = L.w₀ ∧ ∀ z z', L.w₀ z = L.w₀ z') ∧
          ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M)
            (ιS : ∀ i : A, (i.val.elim R₀ fun k ↦ S k).ι ↪ R.ι),
            R.IsStablePseudoholomorphic (σ.J L.b₀) U (L.w₀ ∞) ∧
            HasSameSpheres U (Sum.elim u (Sigma.uncurry V)) ∧
            (∀ i : A, R.IsFullSubtreeEmbedding U (i.val.elim R₀ fun k ↦ S k)
              (@Option.rec {k // k ∉ t} (fun i ↦ (i.elim R₀ fun k ↦ S k).ι → OnePoint ℂ → M) U₀
                (fun k ↦ V k) i.val) (ιS i)) ∧
            ((Subsingleton A ∧ ∃ i, ∀ X, ∃ j, X = ιS i j) ∨
              Nontrivial A ∧ ∃ (P : BubbleLevelTree 0) (eP : A ↪ P.ι) (c : P.ι → ℕ → ℝ × ℝ)
                (ε : P.ι → ℕ → ℝ),
                P.IsRescalingTree (fun i ν ↦ i.val.elim 0 fun k ↦
                  equivRealProdCLM (invChart (y k ν))) 0 φ eP c ε ∧
                ∃ ιP, R.IsReplaceLeavesEmbedding U P eP (L.w₀ ∞)
                  (fun i ↦ @Option.rec {k // k ∉ t}
                    (fun i ↦ (i.elim R₀ fun k ↦ S k).ι → OnePoint ℂ → M)
                    U₀ (fun k ↦ V k) i.val) ιS ιP) ∧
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
          ∃ (D : Set T.ι) (ιT : D ↪ R.ι) (ιK : ∀ k, (S k).ι ↪ R.ι),
            (∀ c, U (ιT c) = u c) ∧ (∀ c ∉ D, c = T.root ∧ ∀ z z', L.w₀ z = L.w₀ z') ∧
            (∀ k, R.IsFullSubtreeEmbedding U (S k) (V k) (ιK k)) ∧
            ∀ X, (∃ c, ιT c = X) ∨ (∃ k j, ιK k j = X) ∨
              ∃ (wQ : ℝ × ℝ) (Q : BubbleLevelTree wQ) (τ : Type) (eQ : τ ↪ Q.ι)
                (zQ : τ → ℕ → ℝ × ℝ) (cQ : Q.ι → ℕ → ℝ × ℝ) (εQ : Q.ι → ℕ → ℝ)
                (ιQ : {x // x ∉ range eQ} → R.ι) (B : Option R.ι) (m : M),
                Q.IsRescalingTree zQ wQ φ eQ cQ εQ ∧
                (∀ i, zQ i = (fun _ ↦ 0) ∨
                  (∃ k, zQ i = fun ν ↦ equivRealProdCLM (invChart (y k ν))) ∨
                  ∃ c, (∃ k, zQ i = fun ν ↦ Rd c ν (y k ν)) ∨
                    ∃ c', T.parent c' = Option.some c ∧ zQ i = p c') ∧
                R.IsConstLevelsMap U Q eQ B m ιQ ∧ X ∈ range ιQ) ∨
          HasSameSpheres (Empty.elim : Empty → OnePoint ℂ → M) (Sum.elim u (Sigma.uncurry V))) := by
  classical
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_bubbleLevelTree_children σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg hginf g' hg' v hv δ η L hη hL0 y hy S V hV
    T u hT ↦ ?_⟩
  obtain ⟨φ, hφ, s, hinf, R, U, hroot, hUs, hUJ, hUA, hstab, ι, hι, hsame, SA, fA, hSA, SB, fB,
    hSB, Rd, p, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀, φ₁, ψ₁, hφ₁, -, hφeq, C, hCD⟩ :=
    H hb hab hg hg' hv L hη hL0 hy hV hT
  -- The root sphere of the merged tree takes the value `L.w₀ ∞` at `∞`.
  have hUinf : U R.root ∞ = L.w₀ ∞ := by
    rcases hroot with h | h
    · rw [h]
    · exact h.2
  -- The root sphere of the tree of a child whose point tends to `∞` takes that value too.
  have hvinf (k : κ) (hk : k ∉ s) : V k (S k).root ∞ = L.w₀ ∞ := by
    have : T2Space M := (he.continuous.isClosedEmbedding he_inj).isEmbedding.t2Space
    have hind : IsInducing e := (he.continuous.isClosedEmbedding he_inj).isInducing
    have hlim := (L.compStrictMono hφ).tendsto_sphereMap_of_tendsto_invChart_symm hind
      (y := fun ν ↦ y k (φ ν)) (z := 0) (by rw [invChart_symm_zero]; exact hinf k hk)
      (by simp) (by rwa [map_zero])
    rw [invChart_symm_zero, SphereBubbleTreeLimit.compStrictMono_w₀] at hlim
    rw [(hV k).apply_root_infty]
    refine tendsto_nhds_unique ((hv k).comp hφ.tendsto_atTop) (hlim.congr' ?_)
    filter_upwards [hφ.tendsto_atTop.eventually (hy k)] with ν hν
    simp only [comp_apply]
    rw [hν, hg', (x (φ ν)).sphereMap_flagPoint_parentDart_of_parent_eq_some (hab k (φ ν))]
  -- The points of the children outside `s`, read in the chart at `∞`.
  set w : {k // k ∉ s} → ℕ → ℝ × ℝ := fun k ν ↦ equivRealProdCLM (invChart (y k ν))
  -- They tend to `0`, the point `∞` read in that chart.
  have hw0 (k : {k // k ∉ s}) : Tendsto (fun ν ↦ w k (φ ν)) atTop (𝓝 0) := by
    have h := (equivRealProdCLM.continuous.tendsto _).comp
      (tendsto_invChart_of_tendsto_infty (hinf k k.property))
    rwa [map_zero] at h
  -- Eventually they and `0` are pairwise distinct: a child is attached neither at the point of
  -- another child nor at the node of `a ν` toward its parent, which is `g ν ∞`.
  have hz : ∀ᶠ ν in atTop,
      Injective fun i : Option {k // k ∉ s} ↦ i.elim (0 : ℝ × ℝ) fun k ↦ w k (φ ν) := by
    filter_upwards [eventually_all.2 fun k : {k // k ∉ s} ↦
      ((hinf k k.property).eventually_ne (infty_ne_coe 0)).and
        (hφ.tendsto_atTop.eventually (hy k))] with ν hν
    exact injective_optionElim_invChart (b := fun k : {k // k ∉ s} ↦ b k (φ ν))
      (fun k k' h ↦ Subtype.ext (hb (φ ν) h)) (fun k ↦ hab k (φ ν)) (hginf _)
      (fun k ↦ (hν k).1) fun k ↦ (hν k).2
  -- The constant maps are smooth and pseudoholomorphic, so these properties pass to a tree each of
  -- whose spheres is constant or a sphere of a family of trees with smooth, pseudoholomorphic
  -- spheres.
  have hregC (m : M) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (fun _ : OnePoint ℂ ↦ m) ∧
      IsPseudoholomorphic OnePoint.almostComplexStructure
        (σ.J L.b₀) (fun _ : OnePoint ℂ ↦ m) :=
    ⟨contMDiff_const, isPseudoholomorphic_const _ _ m⟩
  -- The spheres of `u` and of all the trees `S k` are those of `u` and of the trees with `k ∈ s`,
  -- followed by those of the trees with `k ∉ s`.
  have hsplit : HasSameSpheres
      (Sum.elim (Sum.elim u (Sigma.uncurry fun k : {k // k ∈ s} ↦ V k))
        (Sigma.uncurry fun k : {k // k ∉ s} ↦ V k)) (Sum.elim u (Sigma.uncurry V)) :=
    (hasSameSpheres_sumElim_assoc _ _ _).trans
      (HasSameSpheres.rfl.sumElim (hasSameSpheres_sumElim_sigma_subtype V (· ∈ s)))
  -- The merged tree and the trees of the children outside `s`, with `none` for the merged tree.
  let S' : Option {k // k ∉ s} → BubbleLevelTree 0 := fun i ↦ i.elim R fun k ↦ S k
  let V' : ∀ i, (S' i).ι → OnePoint ℂ → M :=
    fun i ↦ @Option.rec _ (fun i ↦ (S' i).ι → OnePoint ℂ → M) U (fun k ↦ V k) i
  -- The trees that are joined: the merged tree is left out when it is not stable, and then it is
  -- a single constant level.
  set A : Set (Option {k // k ∉ s}) := {i | i ≠ none ∨
    ∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = Option.some c}}
  have hsomeA (k : {k // k ∉ s}) : Option.some k ∈ A := .inl (Option.some_ne_none k)
  have hnoneA (h : none ∉ A) : (∀ c, c = R.root) ∧ U R.root = L.w₀ ∧ ∀ z z', L.w₀ z = L.w₀ z' :=
    hstab.resolve_left fun hex ↦ h (.inr hex)
  -- The trees left out have only constant spheres.
  have hconst (i : Option {k // k ∉ s}) (hi : i ∉ A) : ∀ X, ∃ m, V' i X = fun _ ↦ m := by
    obtain rfl : i = none := by simpa [A] using (not_or.1 hi).1
    obtain ⟨hone, hW, hc⟩ := hnoneA hi
    exact fun X ↦ ⟨L.w₀ ∞, by simp only [V']; rw [hone X, hW]; exact funext fun z ↦ hc z ∞⟩
  -- The spheres of the trees of `A` are those of `u` and of all the trees `S k`.
  have hsameA : HasSameSpheres (Sigma.uncurry fun i : A ↦ V' i) (Sum.elim u (Sigma.uncurry V)) :=
    (hasSameSpheres_sigma_subtype_of_forall_const V' hconst).trans <|
      (hasSameSpheres_sumElim_sigma_option V').symm.trans <| (hsame.sumElim .rfl).trans hsplit
  by_cases hA : Nonempty A
  · -- Join the trees of `A`, through the tree of rescaled differences of their points in the
    -- chart at `∞`, with `0` for the merged tree.
    obtain ⟨φ', hφ', R', U', ιS, hR', hsame', hlev, hfull, halt⟩ :=
      exists_isStableAttached_isFullSubtreeEmbedding (s := A)
        (z := fun i ν ↦ i.val.elim (0 : ℝ × ℝ) fun k ↦ w k (φ ν))
        (hz.mono fun _ h ↦ h.comp Subtype.val_injective) (q := 0)
        (fun i ↦ by
          obtain ⟨_ | k, -⟩ := i
          exacts [tendsto_const_nhds, hw0 k])
        0 (S := fun i ↦ S' i.val) (V := fun i ↦ V' i.val) (m := L.w₀ ∞) fun i ↦ by
          obtain ⟨_ | k, hi⟩ := i
          · exact ⟨hUA, hUinf, ⟨hi.resolve_left fun h ↦ h rfl⟩⟩
          · exact ⟨(hV k).isAttached, hvinf k k.property, (hV k).isStable⟩
    have hreg' (X : R'.ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U' X) ∧
        IsPseudoholomorphic OnePoint.almostComplexStructure (σ.J L.b₀) (U' X) := by
      rcases hlev X with ⟨⟨_ | k, _⟩, j, h⟩ | h
      · rw [h]; exact ⟨hUs j, hUJ j⟩
      · rw [h]; exact ⟨(hV k).contMDiff j, (hV k).isPseudoholomorphic j⟩
      · rw [h]; exact hregC _
    -- The points of the trees of rescaled differences.
    let Y : (ℕ → ℝ × ℝ) → Prop := fun z ↦ z = (fun _ ↦ 0) ∨
      (∃ k, z = fun ν ↦ equivRealProdCLM (invChart (y k ν))) ∨
      ∃ c, (∃ k, z = fun ν ↦ Rd c ν (y k ν)) ∨ ∃ c', T.parent c' = Option.some c ∧ z = p c'
    obtain ⟨D, ιT, ιK, hιT, hD, hK, hcov⟩ := exists_levels_of_join hT.two_le_natCard
      (fun k ↦ (hV k).isStable) hι hφ₁ hφeq C (fun c hc ↦ (hCD c hc).1) (Y := Y)
      (fun c z hz ↦ hz.elim (fun ⟨j, _, h⟩ ↦ ⟨_, h, .inr (.inr ⟨c, .inl ⟨j, rfl⟩⟩)⟩)
        fun ⟨c', hc', h⟩ ↦ ⟨_, h, .inr (.inr ⟨c, .inr ⟨c', hc', rfl⟩⟩)⟩)
      hsomeA (fun h ↦ ⟨(hnoneA h).1, (hnoneA h).2.1 ▸ (hnoneA h).2.2⟩) hfull hφ' fun X ↦ by
        rcases halt with ⟨-, i, hi⟩ | ⟨-, P, eP, c, ε, hP, ιP, hRP⟩
        · obtain ⟨j, rfl⟩ := hi X
          exact .inl ⟨i, j, rfl⟩
        · rcases hRP.exists_eq X with ⟨i, j, rfl⟩ | ⟨x, rfl⟩
          · exact .inl ⟨i, j, rfl⟩
          · refine .inr ⟨0, P, A, eP, _, _, _, ιP, none, L.w₀ ∞, IsRescalingTree.of_comp
              (z := fun (i : A) ν ↦ i.val.elim (0 : ℝ × ℝ) fun k ↦ w k ν) hφ.injective hP,
              fun i ↦ ?_, hRP.toIsConstLevelsMap, x, rfl⟩
            obtain ⟨_ | k, -⟩ := i
            exacts [.inl rfl, .inr (.inl ⟨k.val, rfl⟩)]
    refine ⟨φ ∘ φ', hφ.comp hφ', .inl ⟨s, R, U,
      fun k hk ↦ (hinf k hk).comp hφ'.tendsto_atTop, hroot, hUA, ⟨ι, hι⟩, hsame, A, hsomeA, hnoneA,
      R', U', ιS, isStablePseudoholomorphic_iff.2 ⟨hR', hreg'⟩, hsame'.trans hsameA, hfull, ?_,
      SA, fA, hSA, SB, fB, hSB, Rd, p, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀, D, ιT, ιK, hιT,
      fun c hc ↦ ⟨(hD c hc).1, (hD c hc).2.elim (fun h ↦ (hCD c h).2) fun h ↦ (hnoneA h).2.2⟩,
      hK, hcov⟩⟩
    rcases halt with h | ⟨hA2, P, eP, c, ε, hP, ιP, hRP⟩
    · exact .inl h
    · exact .inr ⟨hA2, P, eP, _, _, IsRescalingTree.of_comp (z := fun (i : A) ν ↦
        i.val.elim (0 : ℝ × ℝ) fun k ↦ w k ν) hφ.injective hP, ιP, hRP⟩
  · -- No tree is left, so every sphere is constant.
    have h0 : HasSameSpheres (Empty.elim : Empty → OnePoint ℂ → M)
        (Sum.elim u (Sigma.uncurry V)) :=
      (hasSameSpheres_of_forall_const isEmptyElim fun x ↦ (hA ⟨x.1⟩).elim).trans hsameA
    exact ⟨φ, hφ, .inr h0⟩

end SymplecticGeometry.Floer.Trajectory

end
