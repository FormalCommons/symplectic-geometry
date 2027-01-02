/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEmbedding
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeGraft

/-!
# The tree of spheres of one sphere component's limit, with its trees at the bubbling points

Let `L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x v g` be the limit of
reparametrized sphere components of Floer trajectories, with limit sphere `L.w₀`, and suppose that
it does not bubble at `∞`: `(0 : ℝ × ℝ) ∉ L.atInfty.Z`. Each bubbling point of `L.affine` in the
disc of radius `L.r`, and of `L.atInfty` in the disc of radius `L.r⁻¹`, carries a balanced,
stable tree of spheres `S`, attached to each other and, at the root, to the limit sphere
(`SymplecticGeometry.Floer.ChartBubbleTreeLimit.hasAttachedBubbleTree`); the other bubbling points
carry no mass (`SymplecticGeometry.Floer.ChartBubbleTreeLimit.support_subset`).

This file merges them into one rooted tree of bubble levels
`SymplecticGeometry.Floer.BubbleLevelTree 0`, with spheres: its root carries `L.w₀`, and each tree
`S`, pinned at its point (`SymplecticGeometry.Floer.BubbleLevelTree.recenter`), is grafted onto
the root (`SymplecticGeometry.Floer.BubbleLevelTree.graft`) at the coordinate of its point in the
affine chart: a point `z` of the affine chart at `z`, and a point `z ≠ 0` of the chart at `∞` at
`1 / z`. The points of the two charts lie on either side of the circle of radius `L.r`, so the
grafts are at distinct points.

The children of the component, which `L` does not see, are placed afterwards; so the root level
of this tree may be constant with fewer than two children, and only its other levels are shown to
be stable.

## Main definitions

* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsTreeAt`: a tree of spheres at a
  bubbling point of one chart of `L`, with an embedding of its levels, is a tree of `L` at that
  point hanging from the root of a tree of bubble levels with spheres.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf`: a tree of
  bubble levels with spheres is the tree of spheres of `L` with its trees at the bubbling points.

## Main results

* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`: the tree
  of spheres of `L` with its trees at the bubbling points (`IsBubbleLevelTreeOf`): its spheres
  are smooth, pseudoholomorphic and attached, its root sphere is `L.w₀`, every other level with
  a constant sphere has at least two children, the sum of the energies of its spheres is the
  limit of the energies of the components, and each tree at a bubbling point is a subtree hanging
  from the root at that point, with the same spheres, and with its root sphere taking at `∞` the
  value of the limit sphere at that point; so the limits at their nodes of the children in the
  root neck of such a tree, which
  `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_parent_eq_some`
  (`ChildNeck.lean`) gives as that value of the root sphere, are values of the limit sphere.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsTreeAt.compStrictMono`: such a
  tree at a bubbling point, read along a subsequence, is one of `L` taken along it, with the same
  embedding.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsTreeAt.parent_apply_eq_some`: the
  parent in `T` of the image of a level of such a tree is the root of `T`, for the root, or the
  image of the level's parent.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf.compStrictMono`:
  such a tree, with the same spheres, is still one of `L` taken along a subsequence
  (`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.compStrictMono`), with each tree at
  a bubbling point read along it and kept with its embedding.
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_eq`: for a
  tree as `exists_bubbleLevelTree` gives, with a choice of its trees at the bubbling points of
  both charts, a sum over its spheres, such as of their energies or of their classes, is the term
  of `L.w₀` plus the sums over the spheres of these trees, since every level other than the root
  is the image of exactly one level of one of them
  (`SymplecticGeometry.Floer.BubbleLevelTree.bijective_optionElim_sigma`).
* `Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf.eq_root_or_mem_range`: every level of
  such a tree is its root or the image of a level of one of any given trees of `L` at the
  bubbling points (`IsTreeAt`).
* `Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf.exists_of_parent_eq_some`: a child
  of a level of such a tree hangs from the root as the root of one of these trees, or it and its
  parent are the images of a level and its parent in one of them.
* `Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf.eq_root_or_exists_isTreeAt`:
  every level of such a tree comes from the sequence: it is the root, with the limit sphere, or a
  level, with its sphere, of a tree of `L` at a bubbling point (`IsTreeAt`), whose levels carry
  centres and scales on the components.
* The trees that `exists_bubbleLevelTree` hangs at distinct bubbling points occupy disjoint sets
  of levels, none of them the root, so the levels of all of them map injectively into those of
  the tree: `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.injective_sumElim_sigma`,
  from `SymplecticGeometry.Floer.BubbleLevelTree.injective_sumElim_sigma`, and
  `SymplecticGeometry.Floer.BubbleLevelTree.root_notMem_range_sumElim_sigma`
  (`BubbleTreeCurve.lean`), since the points at which they are grafted are distinct
  (`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.injective_sumElim_bubblingZ`,
  `Limit.lean`); `IsBubbleLevelTreeOf.sum_eq` uses these distinct points to tell the roots of the
  trees apart.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Metric Set TauCeti
open scoped Manifold OnePoint TauCeti.ComplexManifold
open SymplecticGeometry (complexCurveOrientation)

namespace SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {δ η : ℝ} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}
  {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}

/-- **A tree of spheres of `L` at a bubbling point, with its embedding.** Let `S` be a tree of
spheres at a point `z` of one chart of the `SphereBubbleTreeLimit` `L`, read through
`c : ℂ → OnePoint ℂ` (the inclusion of `ℂ` for `L.affine`, `OnePoint.invChart.symm` for
`L.atInfty`), and `f` an embedding of its levels into those of a rooted tree of bubble levels `T`,
pinned at `0`, with spheres `u`. Then `S`, with `f`, is a tree of `L` at `z` hanging from the root
of `T` at the point `p` of the affine chart when:

* `S` is an attached tree whose root sphere takes at `∞` the value of `L.w₀` at the point `c z` of
  the Riemann sphere (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.IsAttachedTree`): it is balanced
  for `η`, stable, and its spheres are attached to each other;
* `f` makes `S` a full subtree of `T` with the spheres of `S` (`IsFullSubtreeEmbedding`);
* `f` sends the root of `S` to a child of the root of `T` found at `p`.

For `L.affine`, `p` is `z`; for `L.atInfty`, `p` is the point `1 / z` of the affine chart. -/
structure IsTreeAt (L : SphereBubbleTreeLimit e δ η x v g) (T : BubbleLevelTree 0)
    (u : T.ι → OnePoint ℂ → M) (c : ℂ → OnePoint ℂ) (p : ℝ × ℝ) {z : ℝ × ℝ} {m : ℝ}
    (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
      (fun k y ↦ (x k).sphereMap (v k).property (g k (c (equivRealProdCLM.symm y))))
      (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z m)
    (f : S.ι ↪ T.ι) : Prop
    extends S.IsAttachedTree η (L.w₀ (c (equivRealProdCLM.symm z))) where
  /-- The tree is a full subtree of `T`, with its spheres. -/
  isFullSubtreeEmbedding : T.IsFullSubtreeEmbedding u S.toBubbleLevelTree S.sphere f
  /-- The root of the tree is sent to a child of the root of `T`. -/
  parent_root : T.parent (f S.root) = some T.root
  /-- The root of the tree is sent to a level found at `p`. -/
  w_root : T.w (f S.root) = p

/-- **A tree of `L` at a bubbling point stays one along a subsequence.** If `S`, with the
embedding `f`, is a tree of `L` at a bubbling point (`IsTreeAt`), then `S` read along a strictly
increasing `χ` (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`), with the same
embedding, is one of `L` taken along `χ` (`SphereBubbleTreeLimit.compStrictMono`). -/
theorem IsTreeAt.compStrictMono {L : SphereBubbleTreeLimit e δ η x v g} {T : BubbleLevelTree 0}
    {u : T.ι → OnePoint ℂ → M} {c : ℂ → OnePoint ℂ} {p z : ℝ × ℝ} {m : ℝ}
    {S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
      (fun k y ↦ (x k).sphereMap (v k).property (g k (c (equivRealProdCLM.symm y))))
      (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z m}
    {f : S.ι ↪ T.ι} (h : L.IsTreeAt T u c p S f) {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    (L.compStrictMono hχ).IsTreeAt T u c p
      (S.compStrictMono hχ (IsConvergentRoot.comp_strictMono hχ)) f :=
  ⟨(S.isAttachedTree_compStrictMono_iff hχ _).2 h.toIsAttachedTree,
    h.isFullSubtreeEmbedding, h.parent_root, h.w_root⟩

/-- **A parent of a level of a tree of `L` at a bubbling point.** If `S`, with the embedding `f`,
is a tree of `L` at a bubbling point (`IsTreeAt`) and `a` is the parent in `T` of the image of a
level `j` of `S`, then either `j` is the root of `S` and `a` is the root of `T`, or `j` has a
parent `i` in `S` whose image is `a`. -/
theorem IsTreeAt.parent_apply_eq_some {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} {c : ℂ → OnePoint ℂ} {p z : ℝ × ℝ}
    {m : ℝ}
    {S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
      (fun k y ↦ (x k).sphereMap (v k).property (g k (c (equivRealProdCLM.symm y))))
      (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z m}
    {f : S.ι ↪ T.ι} (h : L.IsTreeAt T u c p S f) {j : S.ι} {a : T.ι}
    (ha : T.parent (f j) = some a) :
    (j = S.root ∧ a = T.root) ∨ ∃ i, S.parent j = some i ∧ f i = a := by
  by_cases hj : j = S.root
  · subst hj
    exact .inl ⟨rfl, Option.some_injective _ (ha.symm.trans h.parent_root)⟩
  · obtain ⟨i, hi⟩ := S.exists_parent_eq_some hj
    exact .inr ⟨i, hi, Option.some_injective _
      ((h.isFullSubtreeEmbedding.parent_eq j i hi).symm.trans ha)⟩

/-- **Trees hanging at the bubbling points of `L` map jointly injectively.** Let `L` not bubble at
`∞`, and let `fA z` and `fB z` be injective maps from the levels of trees `SA z` and `SB z`,
indexed by the bubbling points of `L.affine` and of `L.atInfty`, to those of a tree `T`, each
sending the parent of a level to the parent of its image, and the root of each tree to a child of
the root of `T`: found at `z` for `SA z`, and at the point `1 / z` of the affine chart for `SB z`.
Then the map from the levels of all these trees to those of `T` is injective. -/
theorem injective_sumElim_sigma {w₀ : ℝ × ℝ} (L : SphereBubbleTreeLimit e δ η x v g)
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) {T : BubbleLevelTree w₀}
    {SA : (z : L.affine.bubblingZ) → BubbleLevelTree z.val}
    {SB : (z : L.atInfty.bubblingZ) → BubbleLevelTree z.val}
    {fA : ∀ z, (SA z).ι → T.ι} {fB : ∀ z, (SB z).ι → T.ι}
    (hfA : ∀ z, Function.Injective (fA z)) (hfB : ∀ z, Function.Injective (fB z))
    (hpA : ∀ z j i, (SA z).parent j = some i → T.parent (fA z j) = some (fA z i))
    (hpB : ∀ z j i, (SB z).parent j = some i → T.parent (fB z j) = some (fB z i))
    (hrA : ∀ z, T.parent (fA z (SA z).root) = some T.root)
    (hrB : ∀ z, T.parent (fB z (SB z).root) = some T.root)
    (hwA : ∀ z, T.w (fA z (SA z).root) = z.val)
    (hwB : ∀ z, T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹) :
    Function.Injective (Sum.elim (fun x : Σ z, (SA z).ι ↦ fA x.1 x.2)
      fun x : Σ z, (SB z).ι ↦ fB x.1 x.2) := by
  refine T.injective_sumElim_sigma hfA hfB hpA hpB hrA hrB fun k k' h ↦
    L.injective_sumElim_bubblingZ hL ?_
  have hw : T.w ∘ Sum.elim (fun z ↦ fA z (SA z).root) (fun z ↦ fB z (SB z).root) =
      Sum.elim (fun z : L.affine.bubblingZ ↦ z.val)
        fun z : L.atInfty.bubblingZ ↦ equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹ := by
    ext1 (z | z)
    exacts [hwA z, hwB z]
  rw [← congrFun hw k, ← congrFun hw k']
  exact congrArg T.w h

/-- A rooted tree of bubble levels `T`, pinned at `0`, with spheres `u a` of its levels, is a tree
of spheres of the `SphereBubbleTreeLimit` `L` with its trees at the bubbling points when:

* the root sphere is `L.w₀`;
* the spheres are smooth, pseudoholomorphic for `σ.J L.b₀`, and attached;
* every level other than the root whose sphere is constant has at least two children;
* the energies of the spheres sum to the energy of `L.w₀` plus the masses of the bubbling points
  of `L.affine` and `L.atInfty`;
* every child of the root is found at a bubbling point `z` of `L.affine` with `|z| < L.r`, or at
  the point `1 / z` of the affine chart for a bubbling point `z` of `L.atInfty` with
  `|z| < L.r⁻¹`;
* every bubbling point `z` of `L.affine` with `|z| < L.r` carries a tree of spheres `S` with an
  embedding `f` of its levels into those of `T` that is a tree of `L` at `z` hanging from the
  root of `T` at `z` (`IsTreeAt`, for the inclusion of `ℂ` in the Riemann sphere);
* likewise every bubbling point `z` of `L.atInfty` with `|z| < L.r⁻¹`, for the chart
  `OnePoint.invChart.symm`, its tree hanging from the root of `T` at the point `1 / z` of the
  affine chart.

Each `S`, with `L.affine` or `L.atInfty`, is in the form that
`Floer.Trajectory.exists_pos_forall_exists_strictMono_level_of_parent_eq_some` takes, with the
chart `c` there the inclusion of `ℂ` (the identity of `GL (Fin 2) ℂ`) for `L.affine`, and
`OnePoint.invChart.symm` (`OnePoint.invChart_symm_eq_smul`) for `L.atInfty`. -/
structure IsBubbleLevelTreeOf (L : SphereBubbleTreeLimit e δ η x v g) (T : BubbleLevelTree 0)
    (u : T.ι → OnePoint ℂ → M) : Prop where
  /-- The root sphere is the limit sphere. -/
  sphere_root : u T.root = L.w₀
  /-- The spheres are smooth. -/
  contMDiff (a : T.ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (u a)
  /-- The spheres are pseudoholomorphic for `σ.J L.b₀`. -/
  isPseudoholomorphic (a : T.ι) :
    IsPseudoholomorphic OnePoint.almostComplexStructure
      (σ.J L.b₀) (u a)
  /-- The spheres are attached. -/
  isAttached : T.IsAttached u
  /-- Every level other than the root with a constant sphere has at least two children. -/
  two_le_natCard (a : T.ι) : a ≠ T.root → (∀ z z', u a z = u a z') →
    2 ≤ Nat.card {b // T.parent b = some a}
  /-- The energies of the spheres sum to the energy of the limit sphere plus the masses of the
  bubbling points of both charts. -/
  sum_energy : ∑ a, ω.energy (σ.J L.b₀)
      OnePoint.almostComplexStructure
      (complexCurveOrientation ℂ (OnePoint ℂ)) (u a) = L.totalEnergy
  /-- Every child of the root is found at a bubbling point of the affine chart in the disc of
  radius `L.r`, or at `1 / z` for a bubbling point `z` of the chart at `∞` in the disc of radius
  `L.r⁻¹`. -/
  w_of_parent_eq_some_root (c : T.ι) : T.parent c = some T.root →
    (∃ z ∈ L.affine.bubblingZ, T.w c = z) ∨
      ∃ z ∈ L.atInfty.bubblingZ, T.w c = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹
  /-- Every bubbling point `z` of the affine chart in the disc of radius `L.r` carries a tree of
  `L` at `z`, hanging from the root of `T` at `z`. -/
  exists_affine (z : ℝ × ℝ) : z ∈ L.affine.bubblingZ →
    ∃ (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property (g k (equivRealProdCLM.symm y)))
        (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.affine.m z)) (f : S.ι ↪ T.ι),
      L.IsTreeAt T u (↑) z S f
  /-- Every bubbling point `z` of the chart at `∞` in the disc of radius `L.r⁻¹` carries a tree of
  `L` at `z`, hanging from the root of `T` at the point `1 / z` of the affine chart. -/
  exists_atInfty (z : ℝ × ℝ) : z ∈ L.atInfty.bubblingZ →
    ∃ (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property
          (g k (OnePoint.invChart.symm (equivRealProdCLM.symm y))))
        (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.atInfty.m z)) (f : S.ι ↪ T.ι),
      L.IsTreeAt T u OnePoint.invChart.symm (equivRealProdCLM (equivRealProdCLM.symm z)⁻¹) S f

/-- **A tree of spheres of `L` stays one along a subsequence.** If `T`, with the spheres `u`, is a
tree of spheres of `L` with its trees at the bubbling points, then it is one of `L` taken along a
strictly increasing `χ` (`SphereBubbleTreeLimit.compStrictMono`), with the same spheres: the limit
sphere, the bubbling points and the total energy do not change, and each tree at a bubbling point,
read along `χ` (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`), keeps its levels, its
spheres and its embedding into `T`. -/
theorem IsBubbleLevelTreeOf.compStrictMono {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} (hT : L.IsBubbleLevelTreeOf T u)
    {χ : ℕ → ℕ} (hχ : StrictMono χ) : (L.compStrictMono hχ).IsBubbleLevelTreeOf T u where
  sphere_root := by rw [compStrictMono_w₀]; exact hT.sphere_root
  contMDiff := hT.contMDiff
  isPseudoholomorphic := by rw [compStrictMono_b₀]; exact hT.isPseudoholomorphic
  isAttached := hT.isAttached
  two_le_natCard := hT.two_le_natCard
  sum_energy := by rw [compStrictMono_b₀, compStrictMono_totalEnergy]; exact hT.sum_energy
  w_of_parent_eq_some_root c hc := by
    simpa only [compStrictMono_b₀, compStrictMono_w₀, compStrictMono_r, compStrictMono_affine,
      compStrictMono_atInfty, ChartBubbleTreeLimit.compStrictMono_bubblingZ] using
      hT.w_of_parent_eq_some_root c hc
  exists_affine z hz := by
    simp only [compStrictMono_b₀, compStrictMono_w₀, compStrictMono_r, compStrictMono_affine,
      ChartBubbleTreeLimit.compStrictMono_bubblingZ, ChartBubbleTreeLimit.compStrictMono_m] at hz ⊢
    obtain ⟨S, f, h⟩ := hT.exists_affine z hz
    exact ⟨S.compStrictMono hχ (IsConvergentRoot.comp_strictMono hχ), f, h.compStrictMono hχ⟩
  exists_atInfty z hz := by
    simp only [compStrictMono_b₀, compStrictMono_w₀, compStrictMono_r, compStrictMono_atInfty,
      ChartBubbleTreeLimit.compStrictMono_bubblingZ, ChartBubbleTreeLimit.compStrictMono_m] at hz ⊢
    obtain ⟨S, f, h⟩ := hT.exists_atInfty z hz
    exact ⟨S.compStrictMono hχ (IsConvergentRoot.comp_strictMono hχ), f, h.compStrictMono hχ⟩

/-- **The tree of spheres of a sphere component's limit, with its trees at the bubbling points.**
Let `L` be a `SphereBubbleTreeLimit` that does not bubble at `∞`. There are a rooted tree of bubble
levels `T`, pinned at `0`, and spheres `u` of its levels that form a tree of `L` with its trees at
the bubbling points (`IsBubbleLevelTreeOf`). The total energy of these spheres, in
`IsBubbleLevelTreeOf.sum_energy`, is the limit of the energies of the components
(`SphereBubbleTreeLimit.tendsto_sphereEnergy_totalEnergy`). -/
theorem exists_bubbleLevelTree (L : SphereBubbleTreeLimit e δ η x v g)
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) :
    ∃ (T : BubbleLevelTree 0) (u : T.ι → OnePoint ℂ → M), L.IsBubbleLevelTreeOf T u := by
  classical
  -- The bubbling points that carry a tree, in each chart.
  set A := L.affine.bubblingZ
  set B := L.atInfty.bubblingZ
  have hB0 (z : B) : equivRealProdCLM.symm z.val ≠ 0 :=
    equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ hL z.property
  choose SA hSA using fun z : A ↦
    hasAttachedBubbleTree_iff.1
      (ChartBubbleTreeLimit.hasAttachedBubbleTree_of_mem_bubblingZ z.property)
  choose SB hSB using fun z : B ↦
    hasAttachedBubbleTree_iff.1
      (ChartBubbleTreeLimit.hasAttachedBubbleTree_of_mem_bubblingZ z.property)
  -- The points of the grafts, in the affine chart, and the trees grafted there.
  let pt : A ⊕ B → ℝ × ℝ :=
    Sum.elim (fun z ↦ z.val) fun z ↦ equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹
  have hpt : pt.Injective := L.injective_sumElim_bubblingZ hL
  let S : (k : A ⊕ B) → BubbleLevelTree (pt k) := fun k ↦
    match k with
    | .inl z => (SA z).toBubbleLevelTree.recenter _
    | .inr z => (SB z).toBubbleLevelTree.recenter _
  let w : (k : A ⊕ B) → (S k).ι → OnePoint ℂ → M := fun k ↦
    match k with
    | .inl z => (SA z).sphere
    | .inr z => (SB z).sphere
  let T := (BubbleLevelTree.single 0).graft (fun _ ↦ ()) pt S (fun _ _ _ h ↦ hpt h)
    (fun _ _ h ↦ by simp at h)
  let u := BubbleLevelTree.graftSphere (T := BubbleLevelTree.single 0) (site := fun _ ↦ ())
    (hpt := fun _ _ _ h ↦ hpt h) (hw := fun _ _ h ↦ by simp at h) (fun _ ↦ L.w₀) w
  -- Each tree at a bubbling point is a full subtree of `T`; its root hangs from the root of `T`
  -- (`graft_parent_graftInr_root`).
  have hsub (k : A ⊕ B) := BubbleLevelTree.isFullSubtreeEmbedding_graftInr
    (T := BubbleLevelTree.single 0) (pt := pt) (S := S) (site := fun _ ↦ ())
    (hpt := fun _ _ _ h ↦ hpt h) (hw := fun _ _ h ↦ by simp at h) (fun _ ↦ L.w₀) w k
  refine ⟨T, u, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [u, T]
  · refine BubbleLevelTree.forall_graftSphere_of_forall (fun _ ↦ L.contMDiff) fun k j ↦ ?_
    rcases k with z | z
    exacts [(SA z).contMDiff_sphere j, (SB z).contMDiff_sphere j]
  · refine BubbleLevelTree.forall_graftSphere_of_forall (fun _ ↦ L.isPseudoholomorphic)
      fun k j ↦ ?_
    rcases k with z | z
    exacts [(SA z).isPseudoholomorphic_sphere j, (SB z).isPseudoholomorphic_sphere j]
  · refine BubbleLevelTree.isAttached_graftSphere
      (BubbleLevelTree.isAttached_iff.2 fun _ _ h ↦ by simp at h) (fun k ↦ ?_) (fun k ↦ ?_)
    · rcases k with z | z
      · exact (BubbleLevelTree.isAttached_recenter_iff _ _).2 (hSA z).isAttached
      · exact (BubbleLevelTree.isAttached_recenter_iff _ _).2 (hSB z).isAttached
    · rcases k with z | z
      · simpa [w, S, pt] using (hSA z).sphere_root_infty
      · have h := (hSB z).sphere_root_infty
        rw [OnePoint.invChart_symm_of_ne_zero (hB0 z)] at h
        simpa only [w, S, pt, Sum.elim_inr, ContinuousLinearEquiv.symm_apply_apply] using h
  · -- The only level of `single 0` grafts to the root of `T`, which the claim leaves out.
    refine fun a ha hu ↦ BubbleLevelTree.two_le_natCard_graft_of_graftSphere_eq a
      (fun _ hi _ ↦ absurd (hi ▸ by simp [T]) ha) (fun k ↦ ?_) hu
    rcases k with z | z
    · exact (BubbleLevelTree.isStable_recenter_iff _).2 ((SA z).isStable_sphere (hSA z).isStable)
    · exact (BubbleLevelTree.isStable_recenter_iff _).2 ((SB z).isStable_sphere (hSB z).isStable)
  · rw [totalEnergy_def, BubbleLevelTree.sum_graftSphere, Fintype.sum_sum_type,
      ← L.affine.sum_bubblingZ_m, ← L.atInfty.sum_bubblingZ_m, ← Finset.sum_coe_sort A,
      ← Finset.sum_coe_sort B]
    simp only [Finset.univ_unique, Finset.sum_singleton, w]
    congr 2
    · exact Finset.sum_congr rfl fun z _ ↦ (SA z).eq_sum_energy.symm
    · exact Finset.sum_congr rfl fun z _ ↦ (SB z).eq_sum_energy.symm
  · -- The root of `single 0` has no children, so those of the root of `T` are the grafted roots.
    intro c hc
    simp only [T, BubbleLevelTree.graft_root] at hc
    obtain ⟨i, -, hi⟩ | ⟨k, -, rfl⟩ := BubbleLevelTree.graft_parent_eq_some_graftInl_iff.1 hc
    · simp at hi
    rcases k with z | z
    · exact .inl ⟨z.val, z.property, (BubbleLevelTree.graft_w_graftInr ..).trans (S _).w_root⟩
    · exact .inr ⟨z.val, z.property, (BubbleLevelTree.graft_w_graftInr ..).trans (S _).w_root⟩
  · intro z hzA
    have h := (BubbleLevelTree.isFullSubtreeEmbedding_recenter_iff _).1 (hsub (.inl ⟨z, hzA⟩))
    refine ⟨SA ⟨z, hzA⟩, _, hSA _, h, ?_, ?_⟩ <;> rw [BubbleLevelTree.graftInrEmbedding_apply]
    exacts [(BubbleLevelTree.graft_parent_graftInr_root ..).trans
        (congrArg some (BubbleLevelTree.graft_root ..).symm),
      (BubbleLevelTree.graft_w_graftInr ..).trans (S _).w_root]
  · intro z hzB
    have h := (BubbleLevelTree.isFullSubtreeEmbedding_recenter_iff _).1 (hsub (.inr ⟨z, hzB⟩))
    refine ⟨SB ⟨z, hzB⟩, _, hSB _, h, ?_, ?_⟩ <;> rw [BubbleLevelTree.graftInrEmbedding_apply]
    exacts [(BubbleLevelTree.graft_parent_graftInr_root ..).trans
        (congrArg some (BubbleLevelTree.graft_root ..).symm),
      (BubbleLevelTree.graft_w_graftInr ..).trans (S _).w_root]

/-- **The levels of the tree of `L` are its root and the trees at the bubbling points.** Let `T`,
with spheres `u`, be a tree of spheres of a `SphereBubbleTreeLimit` `L` that does not bubble at
`∞`, with its trees at the bubbling points (`IsBubbleLevelTreeOf`). Choose, for every bubbling
point `z` of `L.affine` with `|z| < L.r`, a tree of spheres `SA z` and an embedding `fA z` of its
levels as in `IsBubbleLevelTreeOf.exists_affine`, and likewise `SB z` and `fB z` for every
bubbling point `z` of `L.atInfty` with `|z| < L.r⁻¹`, as in `IsBubbleLevelTreeOf.exists_atInfty`.
Then, for every function `φ` of spheres into an additive commutative monoid, the sum of `φ` over
the spheres of `T` is its value at `L.w₀` plus its sums over the spheres of the trees `SA z` and
`SB z`. -/
theorem IsBubbleLevelTreeOf.sum_eq {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} (hT : L.IsBubbleLevelTreeOf T u)
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z)
    (SA : (z : L.affine.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property (g k (equivRealProdCLM.symm y)))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val))
    (fA : ∀ z, (SA z).ι ↪ T.ι)
    (hfA : ∀ z, T.IsFullSubtreeEmbedding u (SA z).toBubbleLevelTree (SA z).sphere (fA z))
    (hrA : ∀ z, T.parent (fA z (SA z).root) = some T.root)
    (hwA : ∀ z, T.w (fA z (SA z).root) = z.val)
    (SB : (z : L.atInfty.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property
          (g k (OnePoint.invChart.symm (equivRealProdCLM.symm y))))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val))
    (fB : ∀ z, (SB z).ι ↪ T.ι)
    (hfB : ∀ z, T.IsFullSubtreeEmbedding u (SB z).toBubbleLevelTree (SB z).sphere (fB z))
    (hrB : ∀ z, T.parent (fB z (SB z).root) = some T.root)
    (hwB : ∀ z, T.w (fB z (SB z).root) = equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹)
    {β : Type*} [AddCommMonoid β] (φ : (OnePoint ℂ → M) → β) :
    ∑ a, φ (u a) =
      φ L.w₀ + (∑ z, ∑ j, φ ((SA z).sphere j) + ∑ z, ∑ j, φ ((SB z).sphere j)) := by
  -- The trees of both charts, as one family.
  let κ := L.affine.bubblingZ ⊕ L.atInfty.bubblingZ
  let S : (k : κ) → BubbleLevelTree (Sum.elim Subtype.val Subtype.val k) := fun k ↦
    match k with
    | .inl z => (SA z).toBubbleLevelTree
    | .inr z => (SB z).toBubbleLevelTree
  let V : (k : κ) → (S k).ι → OnePoint ℂ → M := fun k ↦
    match k with
    | .inl z => (SA z).sphere
    | .inr z => (SB z).sphere
  let f : (k : κ) → (S k).ι ↪ T.ι := fun k ↦
    match k with
    | .inl z => fA z
    | .inr z => fB z
  have hf (k : κ) : T.IsFullSubtreeEmbedding u (S k) (V k) (f k) := by
    rcases k with z | z
    exacts [hfA z, hfB z]
  have hr (k : κ) : T.parent (f k (S k).root) = some T.root := by
    rcases k with z | z
    exacts [hrA z, hrB z]
  have hw (k : κ) : T.w (f k (S k).root) = Sum.elim (fun z : L.affine.bubblingZ ↦ z.val)
      (fun z : L.atInfty.bubblingZ ↦ equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹) k := by
    rcases k with z | z
    exacts [hwA z, hwB z]
  -- The roots of the trees hang from the root of `T` at distinct points.
  have hinj : Function.Injective fun k ↦ f k (S k).root := fun k k' h ↦
    L.injective_sumElim_bubblingZ hL ((hw k).symm.trans ((congrArg T.w h).trans (hw k')))
  -- Every child of the root is the root of one of the trees, found at the same point.
  have hcov (c : T.ι) (hc : T.parent c = some T.root) : ∃ k, f k (S k).root = c := by
    rcases hT.w_of_parent_eq_some_root c hc with ⟨z, hz, hw⟩ | ⟨z, hz, hw⟩
    · exact ⟨.inl ⟨z, hz⟩,
        T.injOn_w T.root (hrA _) hc ((hwA _).trans hw.symm)⟩
    · exact ⟨.inr ⟨z, hz⟩,
        T.injOn_w T.root (hrB _) hc ((hwB _).trans hw.symm)⟩
  rw [BubbleLevelTree.sum_eq_add_sum_sum_of_isFullSubtreeEmbedding hf hr hinj hcov φ,
    hT.sphere_root, Fintype.sum_sum_type]

/-- **Every level of the tree of `L` is the root or lies in one of given trees at the bubbling
points.** Let `T`, with spheres `u`, be a tree of spheres of `L` with its trees at the bubbling
points (`IsBubbleLevelTreeOf`), and let `SA z`, `fA z` and `SB z`, `fB z` be trees of `L` at the
bubbling points `z` of the affine chart and of the chart at `∞` (`IsTreeAt`). Then every level
`a` of `T` is its root or the image of a level of one of these trees.

The child of the root above `a` is found at a bubbling point (`w_of_parent_eq_some_root`); the
root of the tree given there hangs from the root of `T` at the same point, so it is that child
(`BubbleLevelTree.injOn_w`), and that tree, a full subtree, holds every descendant of its root. -/
theorem IsBubbleLevelTreeOf.eq_root_or_mem_range {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} (hT : L.IsBubbleLevelTreeOf T u)
    {SA : (z : L.affine.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property (g k (equivRealProdCLM.symm y)))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val)}
    {fA : ∀ z, (SA z).ι ↪ T.ι} (hA : ∀ z, L.IsTreeAt T u (↑) z.val (SA z) (fA z))
    {SB : (z : L.atInfty.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property
          (g k (OnePoint.invChart.symm (equivRealProdCLM.symm y))))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val)}
    {fB : ∀ z, (SB z).ι ↪ T.ι}
    (hB : ∀ z, L.IsTreeAt T u OnePoint.invChart.symm
      (equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹) (SB z) (fB z))
    (a : T.ι) : a = T.root ∨ (∃ z i, fA z i = a) ∨ ∃ z i, fB z i = a := by
  by_cases ha : a = T.root
  · exact .inl ha
  obtain ⟨c, hc, hca⟩ := T.exists_parent_eq_some_root_isAncestor ha
  rcases hT.w_of_parent_eq_some_root c hc with ⟨z, hz, hw⟩ | ⟨z, hz, hw⟩
  · have h := hA ⟨z, hz⟩
    obtain rfl : fA ⟨z, hz⟩ (SA ⟨z, hz⟩).root = c :=
      T.injOn_w T.root h.parent_root hc (h.w_root.trans hw.symm)
    exact .inr (.inl ⟨_, h.isFullSubtreeEmbedding.toIsChildCovering.mem_range_of_isAncestor hca⟩)
  · have h := hB ⟨z, hz⟩
    obtain rfl : fB ⟨z, hz⟩ (SB ⟨z, hz⟩).root = c :=
      T.injOn_w T.root h.parent_root hc (h.w_root.trans hw.symm)
    exact .inr (.inr ⟨_, h.isFullSubtreeEmbedding.toIsChildCovering.mem_range_of_isAncestor hca⟩)

/-- **A parent and its child in the tree of `L`.** Let `T`, with spheres `u`, be a tree of spheres
of `L` with its trees at the bubbling points (`IsBubbleLevelTreeOf`), and let `SA z`, `fA z` and
`SB z`, `fB z` be trees of `L` at the bubbling points `z` of the affine chart and of the chart at
`∞` (`IsTreeAt`). If `c` is the parent of `c₁` in `T`, then either `c₁` is the image of the root
of one of these trees and `c` is the root of `T`, or `c₁` and `c` are the images of a level `j`
and of its parent `i` in one of these trees.

The level `c₁` is not the root of `T`, so it is the image of a level `j` of one of these trees
(`IsBubbleLevelTreeOf.eq_root_or_mem_range`), and `IsTreeAt.parent_apply_eq_some` in that tree
gives `c`. -/
theorem IsBubbleLevelTreeOf.exists_of_parent_eq_some {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} (hT : L.IsBubbleLevelTreeOf T u)
    {SA : (z : L.affine.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property (g k (equivRealProdCLM.symm y)))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val)}
    {fA : ∀ z, (SA z).ι ↪ T.ι} (hA : ∀ z, L.IsTreeAt T u (↑) z.val (SA z) (fA z))
    {SB : (z : L.atInfty.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun k y ↦ (x k).sphereMap (v k).property
          (g k (OnePoint.invChart.symm (equivRealProdCLM.symm y))))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val)}
    {fB : ∀ z, (SB z).ι ↪ T.ι}
    (hB : ∀ z, L.IsTreeAt T u OnePoint.invChart.symm
      (equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹) (SB z) (fB z))
    {c c₁ : T.ι} (hc : T.parent c₁ = some c) :
    (∃ z, fA z (SA z).root = c₁ ∧ c = T.root) ∨
      (∃ z j i, (SA z).parent j = some i ∧ fA z j = c₁ ∧ fA z i = c) ∨
      (∃ z, fB z (SB z).root = c₁ ∧ c = T.root) ∨
      ∃ z j i, (SB z).parent j = some i ∧ fB z j = c₁ ∧ fB z i = c := by
  rcases hT.eq_root_or_mem_range hA hB c₁ with rfl | ⟨z, j, rfl⟩ | ⟨z, j, rfl⟩
  · simp at hc
  · rcases (hA z).parent_apply_eq_some hc with ⟨rfl, rfl⟩ | ⟨i, hi, rfl⟩
    exacts [.inl ⟨z, rfl, rfl⟩, .inr (.inl ⟨z, j, i, hi, rfl, rfl⟩)]
  · rcases (hB z).parent_apply_eq_some hc with ⟨rfl, rfl⟩ | ⟨i, hi, rfl⟩
    exacts [.inr (.inr (.inl ⟨z, rfl, rfl⟩)), .inr (.inr (.inr ⟨z, j, i, hi, rfl, rfl⟩))]

/-- **Every level of the tree of `L` comes from the sequence.** Let `T`, with spheres `u`, be a
tree of spheres of a `SphereBubbleTreeLimit` `L` with its trees at the bubbling points
(`IsBubbleLevelTreeOf`). Then every level `a` of `T` is its root, whose sphere is the limit
sphere `L.w₀` (`IsBubbleLevelTreeOf.sphere_root`), or it is the image `f j` of a level `j` of a
tree of spheres `S` of `L` at a bubbling point `z` (`IsTreeAt`), of the affine chart in the disc
of radius `L.r` or of the chart at `∞` in the disc of radius `L.r⁻¹`; the sphere of `a` is then
the sphere `S.sphere j` of that level (`IsFullSubtreeEmbedding.sphere_eq`), the limit of the
components read at the centres and scales of `j` in `S`. -/
theorem IsBubbleLevelTreeOf.eq_root_or_exists_isTreeAt {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} (hT : L.IsBubbleLevelTreeOf T u)
    (a : T.ι) :
    a = T.root ∨
      (∃ z ∈ L.affine.bubblingZ,
        ∃ (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
          (σ.J L.b₀) e
          (fun k y ↦ (x k).sphereMap (v k).property (g k (equivRealProdCLM.symm y)))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.affine.m z)) (f : S.ι ↪ T.ι),
          L.IsTreeAt T u (↑) z S f ∧ ∃ j, f j = a) ∨
      ∃ z ∈ L.atInfty.bubblingZ,
        ∃ (S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
          (σ.J L.b₀) e
          (fun k y ↦ (x k).sphereMap (v k).property
            (g k (OnePoint.invChart.symm (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.atInfty.m z)) (f : S.ι ↪ T.ι),
          L.IsTreeAt T u OnePoint.invChart.symm (equivRealProdCLM (equivRealProdCLM.symm z)⁻¹)
            S f ∧ ∃ j, f j = a := by
  choose SA fA hA using fun z : L.affine.bubblingZ ↦ hT.exists_affine z.val z.property
  choose SB fB hB using fun z : L.atInfty.bubblingZ ↦ hT.exists_atInfty z.val z.property
  rcases hT.eq_root_or_mem_range hA hB a with ha | ⟨z, j, hj⟩ | ⟨z, j, hj⟩
  exacts [.inl ha, .inr (.inl ⟨z.val, z.property, SA z, fA z, hA z, j, hj⟩),
    .inr (.inr ⟨z.val, z.property, SB z, fB z, hB z, j, hj⟩)]

end SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

end
