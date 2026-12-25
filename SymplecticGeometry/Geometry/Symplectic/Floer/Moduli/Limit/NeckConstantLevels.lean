/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSplice
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree

/-!
# Constant levels in a neck of a tree of spheres

Let `T : BubbleLevelTree w₀` be a rooted tree of bubble levels with attached spheres `u`, and `j`
a level of `T`. The *neck above `j`* is the neck between `j` and its parent level `i`, at the
bubbling point `T.w j` of `i`; when `j` is the root of `T` it is the neck between the root and the
sphere above `T`, at the point `w₀ = T.w j`. Sphere components may fall in this neck: read in the
coordinates of the level above, their points `y a ν` tend to `T.w j`, while read in those of `j`
they tend to `∞`. This file puts a tree of constant levels into the neck, with the components as
leaves, as in the proof of Theorem 5.3.1 of McDuff and Salamon.

## The rescaling

Let `p ν` be the centre of the level `j` read in the coordinates of the level above, so that
`p ν → T.w j` too. The points `p ν` and `y a ν`, for `a` in a finite nonempty type `s`, are taken
pairwise distinct for each `ν`. The tree of rescaled differences of these points
(`SymplecticGeometry.Floer.exists_strictMono_bubbleLevelTree_of_tendsto`, a
`SymplecticGeometry.Floer.BubbleLevelTree.IsRescalingTree`) gives along a subsequence a tree `R`,
pinned at `T.w j`, whose leaves are the elements of `Option s`: `none` for the centre of `j`, and
`some a` for the component `a`. Its other levels are constant levels: each is a cluster of the
points, with as centre one of its points and as scale its diameter; components that come together
faster than a cluster's scale lie below a smaller cluster, so components seen at different depths
of the neck give a chain of constant levels, and components at the same depth with distinct
limit positions are siblings. Every constant level has at least two children.

The tree `R` is spliced into the edge above `j`
(`SymplecticGeometry.Floer.BubbleLevelTree.splice`), at its leaf `none`, which `j` replaces. On
the spliced tree the levels of `T` keep their spheres, the leaf of `R` at `some a` carries the
limit sphere `v a` of the component `a`, and every other level of `R` carries the constant map at
`u j ∞` (`SymplecticGeometry.Floer.BubbleLevelTree.neckSphere`). When `v a ∞ = u j ∞` for every
component, which is what the neck theorems
`SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_parent_eq_some`
and
`SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_parent_eq_none`
give, the spheres stay attached.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.neckSphere`: the spheres on the levels of `R`, the
  limit spheres of the components on their leaves and a constant map elsewhere.

## Main results

* `SymplecticGeometry.Floer.exists_strictMono_bubbleLevelTree_option_of_tendsto`: along a
  subsequence, the tree of rescaled differences of the centre of `j` and the points of the
  components, with its leaves indexed by `Option s`.
* `SymplecticGeometry.Floer.BubbleLevelTree.isAttached_splice_neckSphere`: the spheres of the
  spliced tree are attached.
* `SymplecticGeometry.Floer.BubbleLevelTree.sum_splice_neckSphere`: a sum over the spheres of
  the spliced tree of a function that vanishes on the constant map, such as the energy, is the
  sum over `T` plus the sum over the components.
* `SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_splice`: along a
  subsequence, the tree of rescaled differences of the centre of `j` and the points of the
  components, spliced into the neck above `j`, with these properties; every inserted constant
  level has at least two children there
  (`SymplecticGeometry.Floer.BubbleLevelTree.natCard_parent_eq_some_le_natCard_splice_inr`), and
  the components are leaves of it
  (`SymplecticGeometry.Floer.BubbleLevelTree.splice_parent_ne_some_spliceInr`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open Filter Function Set Topology
open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

section NeckSphere

variable {w₁ : ℝ × ℝ} {R : BubbleLevelTree w₁} {s M : Type*}

/-- **The spheres on a tree of constant levels with components as leaves.** Given an embedding
`e` of `Option s` into the levels of `R`, the level `e (some a)` carries the sphere `v a`, and
every other level, `e none` included, the constant map at `m`. -/
def neckSphere (e : Option s ↪ R.ι) (v : s → OnePoint ℂ → M) (m : M) : R.ι → OnePoint ℂ → M :=
  extend (fun a ↦ e (some a)) v fun _ _ ↦ m

theorem neckSphere_def (e : Option s ↪ R.ι) (v : s → OnePoint ℂ → M) (m : M) :
    neckSphere e v m = extend (fun a ↦ e (some a)) v fun _ _ ↦ m :=
  (rfl)

/-- The level of the component `a` carries its sphere `v a`. -/
@[simp]
theorem neckSphere_apply_some (e : Option s ↪ R.ι) (v : s → OnePoint ℂ → M) (m : M) (a : s) :
    neckSphere e v m (e (some a)) = v a :=
  (e.injective.comp (Option.some_injective _)).extend_apply _ _ _

/-- A level that is not the level of a component carries the constant map at `m`. -/
theorem neckSphere_of_ne (e : Option s ↪ R.ι) (v : s → OnePoint ℂ → M) (m : M) {r : R.ι}
    (hr : ∀ a, e (some a) ≠ r) : neckSphere e v m r = fun _ ↦ m :=
  extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hr a ha

/-- The level `e none` carries the constant map at `m`. -/
@[simp]
theorem neckSphere_none (e : Option s ↪ R.ι) (v : s → OnePoint ℂ → M) (m : M) :
    neckSphere e v m (e none) = fun _ ↦ m :=
  neckSphere_of_ne e v m fun _ h ↦ Option.some_ne_none _ (e.injective h)

/-- A level outside the range of `e` carries the constant map at `m`. -/
theorem neckSphere_of_notMem_range (e : Option s ↪ R.ι) (v : s → OnePoint ℂ → M) (m : M)
    {r : R.ι} (hr : r ∉ range e) : neckSphere e v m r = fun _ ↦ m :=
  neckSphere_of_ne e v m fun a h ↦ hr ⟨some a, h⟩

/-- **The spheres of `neckSphere` are attached** when the levels `e (some a)` of the
components have no children and every sphere `v a` takes the value `m` at `∞`. -/
theorem isAttached_neckSphere {e : Option s ↪ R.ι} {v : s → OnePoint ℂ → M} {m : M}
    (hleaf : ∀ a r, R.parent r ≠ some (e (some a))) (hv : ∀ a, v a ∞ = m) :
    R.IsAttached (neckSphere e v m) := by
  refine isAttached_iff.2 fun r p hrp ↦ ?_
  rw [neckSphere_of_ne e v m fun a h ↦ hleaf a r (h ▸ hrp)]
  by_cases hr : ∃ a, e (some a) = r
  · obtain ⟨a, rfl⟩ := hr
    rw [neckSphere_apply_some, hv]
  · rw [neckSphere_of_ne e v m fun a h ↦ hr ⟨a, h⟩]

end NeckSphere

variable {w₀ : ℝ × ℝ} {T : BubbleLevelTree w₀} {j : T.ι} {R : BubbleLevelTree (T.w j)}
  {s M : Type*} {e : Option s ↪ R.ι}

/-- **The spheres of a tree of constant levels spliced into the neck above `j` are attached.**
Let the root of `R` be outside the range of `e`, and the levels in the range of `e` have no
children. With attached spheres `u` on `T`, and spheres `v a` on the components that take at `∞`
the value of the sphere of `j` at `∞`, the levels of `T` with their spheres, the components with
theirs, and the other levels of `R` with the constant map at `u j ∞` form attached spheres on the
tree spliced at the leaf `e none`. -/
theorem isAttached_splice_neckSphere (hroot : R.root ∉ range e)
    (hleaf : ∀ a r, R.parent r ≠ some (e a)) {u : T.ι → OnePoint ℂ → M}
    (hu : T.IsAttached u) {v : s → OnePoint ℂ → M} (hv : ∀ a, v a ∞ = u j ∞) :
    (T.splice j R (e none) (hleaf none)).IsAttached
      (spliceSphere u (neckSphere e v (u j ∞))) := by
  refine isAttached_spliceSphere hu (isAttached_neckSphere (fun a ↦ hleaf (some a)) hv)
    (fun i hi ↦ ?_) fun p hp ↦ ?_
  · rw [neckSphere_of_notMem_range e v _ hroot]
    exact hu.apply_infty hi
  · rw [neckSphere_of_ne e v _ fun a h ↦ hleaf (some a) (e none) (h ▸ hp)]

/-- **The sum over the spheres of the spliced tree is unchanged apart from the components.** For
a function `f` of the spheres that vanishes on the constant map at `u j ∞`, such as the energy,
the sum of `f` over the spheres of the spliced tree is its sum over the spheres of `T` plus its
sum over the spheres of the components.

As in `sum_spliceSphere`, the `Fintype` instance on the levels of the spliced tree is an implicit
argument, so that the lemma applies to a sum written with the tree's own instance. -/
theorem sum_splice_neckSphere [Fintype s] (hleaf : ∀ a r, R.parent r ≠ some (e a))
    {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β) (u : T.ι → OnePoint ℂ → M)
    (v : s → OnePoint ℂ → M) {_ : Fintype (T.splice j R (e none) (hleaf none)).ι}
    (hf : f (fun _ ↦ u j ∞) = 0) :
    ∑ x : (T.splice j R (e none) (hleaf none)).ι,
        f (spliceSphere u (neckSphere e v (u j ∞)) x) =
      ∑ a, f (u a) + ∑ a, f (v a) := by
  classical
  rw [sum_spliceSphere]
  congr 1
  refine (Fintype.sum_of_injective (fun a ↦ ⟨e (some a),
      fun h ↦ Option.some_ne_none a (e.injective h)⟩)
    (fun a b h ↦ Option.some_injective _ (e.injective (congrArg Subtype.val h))) _ _
    (fun r hr ↦ ?_) fun a ↦ by rw [neckSphere_apply_some]).symm
  rw [neckSphere_of_ne e v _ fun a h ↦ hr ⟨a, Subtype.ext h⟩, hf]

/-- **The tree of rescaled differences of a centre and finitely many points.** Let `p ν` and
`y a ν`, for `a` in a finite nonempty type `s`, be pairwise distinct for each `ν` and tend to `q`.
Then along a subsequence `φ` there are a rooted tree of bubble levels `R`, pinned at `w₀`, an
embedding `e` of `Option s` into its levels (`none` for `p`, `some a` for `y a`), and centres `c`
and scales `ε` of its levels that form a tree of rescaled differences of these points. This is
`SymplecticGeometry.Floer.exists_strictMono_bubbleLevelTree_of_tendsto` for the points indexed by
`Option s`, of which there are at least two. -/
theorem _root_.SymplecticGeometry.Floer.exists_strictMono_bubbleLevelTree_option_of_tendsto
    {s : Type} [Finite s] [Nonempty s] {p : ℕ → ℝ × ℝ} {y : s → ℕ → ℝ × ℝ}
    (hinj : ∀ ν, Injective fun a : Option s ↦ a.elim (p ν) (y · ν)) {q : ℝ × ℝ}
    (hp : Tendsto p atTop (𝓝 q)) (hy : ∀ a, Tendsto (y a) atTop (𝓝 q)) (w₀ : ℝ × ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : BubbleLevelTree w₀) (e : Option s ↪ R.ι)
      (c : R.ι → ℕ → ℝ × ℝ) (ε : R.ι → ℕ → ℝ),
      R.IsRescalingTree (fun a ν ↦ a.elim (p ν) (y · ν)) q φ e c ε := by
  have := Fintype.ofFinite s
  exact exists_strictMono_bubbleLevelTree_of_tendsto Fintype.one_lt_card hinj
    (fun a ↦ a.rec hp hy) w₀

/-- **Constant levels in the neck above a level of a tree of spheres.** Let `T` be a rooted tree
of bubble levels with attached spheres `u`, and `j` a level of `T`. Let `p ν` (the centre of `j`)
and `y a ν` (the points of the components `a`, for `a` in a finite nonempty type `s`), read in the
coordinates of the level above `j`, be pairwise distinct for each `ν` and tend to `T.w j`, and let
the limit sphere `v a` of each component take at `∞` the value of the sphere of `j` at `∞`.

Then along a subsequence `φ` there are a tree `R` of rescaled differences of these points, pinned
at `T.w j`, with its embedding `e` of `Option s` (`none` for the centre of `j`), and centres and
scales of its levels (`IsRescalingTree`), such that the tree `T.splice j R (e none) _`, which
puts `R` into the neck above `j` with `j` in place of the leaf `e none`, has the following
properties for the spheres `spliceSphere u (neckSphere e v (u j ∞))`, which are those of `T` on
the levels of `T`, `v a` on the level of the component `a`, and constant at `u j ∞` on the other
levels of `R`, all seen in the spliced tree through `spliceInl` and `spliceInr`:

* they are attached;
* every inserted constant level has at least two children;
* the components are leaves;
* the sum over them of a function `f` of the spheres that vanishes on the constant map at
  `u j ∞` is the sum over the spheres of `T` plus the sum over the components. -/
theorem exists_strictMono_isRescalingTree_splice {s : Type} [Fintype s] [Nonempty s]
    (T : BubbleLevelTree w₀) (j : T.ι) {p : ℕ → ℝ × ℝ} {y : s → ℕ → ℝ × ℝ}
    (hinj : ∀ ν, Injective fun a : Option s ↦ a.elim (p ν) (y · ν))
    (hp : Tendsto p atTop (𝓝 (T.w j))) (hy : ∀ a, Tendsto (y a) atTop (𝓝 (T.w j)))
    {u : T.ι → OnePoint ℂ → M} (hu : T.IsAttached u) {v : s → OnePoint ℂ → M}
    (hv : ∀ a, v a ∞ = u j ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : BubbleLevelTree (T.w j)) (e : Option s ↪ R.ι)
      (c : R.ι → ℕ → ℝ × ℝ) (ε : R.ι → ℕ → ℝ),
      R.IsRescalingTree (fun a ν ↦ a.elim (p ν) (y · ν)) (T.w j) φ e c ε ∧
      ∃ hleaf : ∀ a r, R.parent r ≠ some (e a),
        (T.splice j R (e none) (hleaf none)).IsAttached
          (spliceSphere u (neckSphere e v (u j ∞))) ∧
        (∀ r : {r : R.ι // r ≠ e none}, r.val ∉ range e →
          2 ≤ Nat.card {b // (T.splice j R (e none) (hleaf none)).parent b =
            some (T.spliceInr j R (e none) (hleaf none) r)}) ∧
        (∀ (a : s) (h : e (some a) ≠ e none) (b : (T.splice j R (e none) (hleaf none)).ι),
          (T.splice j R (e none) (hleaf none)).parent b ≠
            some (T.spliceInr j R (e none) (hleaf none) ⟨e (some a), h⟩)) ∧
        ∀ {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β), f (fun _ ↦ u j ∞) = 0 →
          ∑ x ∈ @Finset.univ _ (T.splice j R (e none) (hleaf none)).fintype,
            f (spliceSphere u (neckSphere e v (u j ∞)) x) =
              ∑ a, f (u a) + ∑ a, f (v a) := by
  obtain ⟨φ, hφ, R, e, c, ε, hR⟩ :=
    exists_strictMono_bubbleLevelTree_option_of_tendsto hinj hp hy (T.w j)
  refine ⟨φ, hφ, R, e, c, ε, hR, hR.parent_ne_some_apply,
    isAttached_splice_neckSphere hR.root_notMem_range hR.parent_ne_some_apply hu hv,
    ?_, ?_, fun f hf ↦ sum_splice_neckSphere _ f u v hf⟩
  · intro r hr
    exact (hR.two_le_natCard hr).trans (natCard_parent_eq_some_le_natCard_splice_inr r)
  · intro a _ b
    exact splice_parent_ne_some_spliceInr (hR.parent_ne_some_apply (some a)) b

end SymplecticGeometry.Floer.BubbleLevelTree

end
