/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeLevel.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbling
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentTrees
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum

/-!
# A bubbling limit of a sequence of trajectories with a chain of levels

Let `y ν` be Floer trajectories of type `(σ, γx, γy, β)`, all with `L + 1` cylinders, and let
each cylinder `r` carry shifts `c r i ν` for levels `i : Fin (K r + 1)`. This file defines
`SymplecticGeometry.Floer.BubblingLimit.ChainLimit`, the data and properties that exhibit a
`SymplecticGeometry.Floer.BubblingLimit` `B` as the limit of the `y ν` along these levels: a
numbering of the levels of `B` by the levels of the chains, the convergence of the shifted
cylinders to the levels of `B` off finitely many bubbling points (`IsCylinderLevelLimit`), the
limits of the sphere components with their trees of spheres
(`Trajectory.SphereComponentLimits`, as `Trajectory.SphereComponentTrees` holds them), the trees
of spheres of the shifted cylinders at the bubbling points (`BubbleTreeSpheres`), with the
places in them of the root components attached there (`ChainLimit.isLevelOrNeckLimit_T`) and
the convergence of the shifted cylinders in their necks (`ChainLimit.tendsto_sphere_root_T`,
`ChainLimit.tendsto_sphere_of_parent_eq_some_T`), which sphere of these each non-constant
sphere of the trees of `B` is (`HasSameSpheres`), where
each level of the trees of `B`, ghost levels included, comes from
(`ChainLimit.isLevelSourceOfMem_of_mem_Z`, `ChainLimit.isLevelSourceOfNotMem_of_mem_P`), and the
convergence of the energies.

It bundles the conclusion of
`SymplecticGeometry.Floer.Trajectory.exists_strictMono_bubblingLimit_tendsto_energy`, which gives
such data along a subsequence of any sequence of stable trajectories of bounded energy with a
chain of levels, in the way that `IsCylinderLevelLimit` bundles the conclusion for one level. The
trees at the bubbling points are data (`ChainLimit.T`), so that their centres and scales, which
`BubbleTreeSpheres` has through `SmoothTwoForm.BubbleTreeLevels`, can be used. The structure
also records that no energy is lost away from the levels, in the numbering `lev`
(`ChainLimit.energyOn_lt`), and, through `Trajectory.SphereComponentLimits.tendsto_sum` of its
field `spheres`, that the energies of the sphere components attached at a point of a level,
with their descendants, tend to the total energies of their limits.

## Main definitions

* `SymplecticGeometry.Floer.BubblingLimit.ChainLimit`: the data above.

## Main results

* `SymplecticGeometry.Floer.BubblingLimit.ChainLimit.hasSphereSum_of_mem_Z`,
  `SymplecticGeometry.Floer.BubblingLimit.ChainLimit.hasSphereSum_of_mem_P`,
  `SymplecticGeometry.Floer.BubblingLimit.ChainLimit.hasSphereSum_empty`: the sums over the
  spheres of the trees of `B`, read off the identification of their non-constant spheres
  (`HasSameSpheres.hasSphereSum_sumElim_sigma_finset_sigma_subtype`).
* `SymplecticGeometry.Floer.BubblingLimit.ChainLimit.setOf_notMem_Z_subset`: the points of a level
  of `B` off its points of attachment lie off the translates of the bubbling points `Z i`, where
  the level converges (`ChainLimit.isCylinderLevelLimit`).
* `SymplecticGeometry.Floer.BubblingLimit.ChainLimit.exists_forall_mem_of_mem_P_of_isStable`: on
  stable trajectories, at a point of attachment over `P i`, the tree of rescaled differences
  behind a level whose points are the lifts has every lift among its points.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the convergence of a sequence of curves to a stable map.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function Set Topology TauCeti NodalGluing
open scoped Manifold OnePoint TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.BubblingLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M] {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
/-- `B.ChainLimit e E₀ y hL c`: data exhibiting the bubbling limit `B` as the limit of the
trajectories `y ν`, all with `L + 1` cylinders (`hL`), along the levels given by the shifts
`c r i ν` of the cylinders `r` (the levels `i : Fin (K r + 1)` of each cylinder). Write `r_ν` for
the cylinder `r` of `y ν`, read through `hL ν`. The data are:

* a numbering `lev` of the levels of `B` by the levels `(r, i)` of the chains, a threshold
  `δ > 0`, disjoint finite sets `Z i` (the bubbling points) and `P i` of the strip
  `ℝ × [0, 1)`, and masses `m i`, such that the cylinders of the level `lev i`, shifted by
  `c (lev i)`, converge to the level `i` of `B` with the bubbling points `Z i` and masses `m i`
  (`IsCylinderLevelLimit`), no energy is lost away from the levels, and the points of attachment
  of the level `i` of `B` are the images in `ℝ × ℝ/ℤ` of `Z i ∪ P i`;
* the limits of the sphere components, `spheres` (`Trajectory.SphereComponentLimits`, with
  threshold `δS > 0`): a forest `p` on `Fin k` and numberings `f ν` of the sphere components of
  `y ν` by `Fin k` that carry `p` to their parent maps; the component `a` is attached to the
  cylinder of the level `lev (i a)`, at points that tend, after the shift, to `(s₀ a, t₀ a)`;
  read through Möbius maps `g ν a` that send `∞` to its node toward its parent, it converges to
  `L a` (`SphereBubbleTreeLimit` with gap `η a`), which does not bubble at `∞`, whose value at
  `∞` is the limit of those of the components, and whose tree of spheres is `(S a, u a)`, in
  which the children of `a` have their places (`SphereBubbleTreeLimit.IsChildPlacement`); the
  energies of the components attached at a point, with their descendants, tend to the total
  energies of their limits;
* for each bubbling point `z ∈ Z i`, a tree `T i z` of spheres of the shifted cylinders at `z`,
  with mass `m i z`, which is `η' i`-balanced (for the gaps `spheres.η'`), stable and
  attached, at whose root sphere's value at `∞` the map of the level `i` of `B` tends at `z`
  (`SmoothTwoForm.BubbleTreeSpheres.IsBubblingTree`), in which each root component `a` on the
  level `i` whose point of attachment tends to `z` has its place: its shifted points of
  attachment, lifted to the plane, with the value of `L a` at `∞`, are placed at a level or in a
  neck of `T i z` (`SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit`); and in the necks of
  `T i z` the shifted cylinders converge after `e`: at points that tend to `z` and whose readings
  at the root tend to infinity, to the root sphere at `∞`, and at points whose readings at a level
  tend to the point where a child level is found and whose readings at the child tend to
  infinity, to the sphere of the level at that point;
* at a point of attachment of `B` over `z ∈ Z i`, the non-constant spheres of the tree of `B`
  are, with the same maps, those of `T i z` and those of the spheres `u d` of the descendants
  `d` of the roots attached at `z` on that level (`HasSameSpheres`); at a point over `z ∈ P i`,
  they are those of the spheres `u d` alone; a root attached at no point of attachment of `B`
  carries no energy, and all the spheres `u d` of its descendants are constant;
* at a point of attachment of `B` over `z ∈ Z i ∪ P i`, every level of the tree of `B` is a level
  of `T i z` (only for `z ∈ Z i`) or of a tree `S d` of such a descendant `d`, with its sphere,
  or a constant level of a tree of rescaled differences (`BubbleLevelTree.IsConstRescaledLevel`)
  whose points are the lifts to the plane of the shifted points of attachment of the roots
  attached at `z`, read at a level or in a neck of `T i z` when `z ∈ Z i`, or the points of the
  merged trees of these roots, read in the coordinates of the sphere components
  (`Trajectory.IsMergedTreePoint`); for points read at a level `c` of `T i z`, its constant
  sphere takes the value of `(T i z).sphere c` at the base point of the tree of rescaled
  differences, and for points read in the neck above a level `n`, that of `(T i z).sphere n` at
  `∞`; over `z ∈ P i`, when the points are the lifts themselves, it takes the value of the map
  of the level `i` of `B` at the base point; `Trajectory.SphereComponentLimits.IsLevelSourceOfMem`
  and `Trajectory.SphereComponentLimits.IsLevelSourceOfNotMem` say this;
* the energies of the `y ν` tend to the energy of the trajectory of `B`.

`Trajectory.exists_strictMono_bubblingLimit_tendsto_energy` gives such data along a subsequence of
a sequence of stable trajectories with a chain of levels. -/
structure ChainLimit (e : M → F) (E₀ : ℝ) (y : ℕ → Trajectory σ γx γy β) {L : ℕ}
    (hL : ∀ ν, (y ν).domain.length = L) {K : Fin (L + 1) → ℕ}
    (c : ∀ r, Fin (K r + 1) → ℕ → ℝ) (B : BubblingLimit σ γx γy β) where
  /-- The numbering of the levels of `B` by the levels of the chains. -/
  lev : Fin (B.k + 1) ≃ Σ r, Fin (K r + 1)
  /-- The threshold of the convergence of the levels. -/
  δ : ℝ
  /-- The bubbling points of the levels, in the strip `ℝ × [0, 1)`. -/
  Z : Fin (B.k + 1) → Finset (ℝ × ℝ)
  /-- The points of attachment of the levels that are not bubbling points, in the strip
  (`ChainLimit.disjoint_Z_P`). -/
  P : Fin (B.k + 1) → Finset (ℝ × ℝ)
  /-- The masses of the bubbling points. -/
  m : Fin (B.k + 1) → ℝ × ℝ → ℝ
  /-- The threshold of the convergence of the levels is positive. -/
  δ_pos : 0 < δ
  /-- The shifted cylinders of the level `lev i` converge to the level `i` of `B`, off the
  bubbling points `Z i`, with the masses `m i`. -/
  isCylinderLevelLimit (i : Fin (B.k + 1)) : Trajectory.IsCylinderLevelLimit e δ E₀ y
    (fun ν ↦ Fin.cast (congrArg (· + 1) (hL ν).symm) (lev i).1)
    (fun ν ↦ c (lev i).1 (lev i).2 ν) (B.flowLine i) (Z i) (B.cylinderMap i) (m i)
  /-- No energy is lost away from the levels: for every `ε > 0`, eventually the energy of `y ν`
  at distance more than some `R` from all the shifts of the levels of each cylinder is less
  than `ε`. -/
  energyOn_lt : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀, (y ν).energyOn (fun q ↦ {s | ∀ l,
    Fin.cast (congrArg (· + 1) (hL ν).symm) (lev l).1 = q →
      R < |s - c (lev l).1 (lev l).2 ν|}) < ε
  /-- The bubbling points and the other points of attachment lie in the strip `ℝ × [0, 1)`. -/
  subset_univ_prod_Ico (i : Fin (B.k + 1)) :
    ((Z i ∪ P i : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1
  /-- No point of `P i` is a bubbling point of the level `i`. -/
  disjoint_Z_P (i : Fin (B.k + 1)) : Disjoint (Z i) (P i)
  /-- The points of attachment of the level `i` of `B` are the images of `Z i ∪ P i`. -/
  Z_eq (i : Fin (B.k + 1)) : B.Z i = (Z i ∪ P i).image fun z ↦ (z.1, (z.2 : AddCircle (1 : ℝ)))
  /-- The threshold of the convergence of the sphere components. -/
  δS : ℝ
  /-- The threshold of the convergence of the sphere components is positive. -/
  δS_pos : 0 < δS
  /-- The sphere components of the `y ν`: their forest, their numberings, their levels (a level
  `i` of `B` stands for the level `lev i` of the chains), their attachment limits, their limits
  with threshold `δS` and their trees of spheres, with the places of the children in them, the
  gaps `η' i` of the trees `T` below, and the convergence of the energies of the components
  attached at a point. -/
  spheres : Trajectory.SphereComponentLimits e δS y
    (fun ν i ↦ Fin.cast (congrArg (· + 1) (hL ν).symm) (lev i).1)
    (fun ν i ↦ c (lev i).1 (lev i).2 ν)
  /-- The tree of spheres of the shifted cylinders of the level `i` at a bubbling point `z`,
  with mass `m i z`. -/
  T (i : Fin (B.k + 1)) (z : Z i) : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
    (fun ν w ↦ σ.flowLineHamiltonian ((y ν).flowLine
      (Fin.cast (congrArg (· + 1) (hL ν).symm) (lev i).1)) (c (lev i).1 (lev i).2 ν + w.1, w.2))
    (σ.J ((B.flowLine i).curve z.val.1)) e
    (fun ν w ↦ (y ν).cylinderMap (Fin.cast (congrArg (· + 1) (hL ν).symm) (lev i).1)
      (c (lev i).1 (lev i).2 ν + w.1, w.2))
    (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m i z.val)
  /-- The trees at the bubbling points of the level `i` are bubbling trees of the map of the
  level `i` of `B` for the gap `spheres.η' i`: they are balanced for it, stable and attached, and
  at a bubbling point `z` the map of the level tends to the value at `∞` of the root sphere of
  the tree at `z`. -/
  isBubblingTree_T (i : Fin (B.k + 1)) (z : Z i) :
    (T i z).IsBubblingTree (spheres.η' i) (B.cylinderMap i)
  /-- Each root component `a` on the level `i` has its place in the tree `T i z` at a bubbling
  point `z` to which its point of attachment tends: for points `Y ν` of the plane that tend to
  `z` and give the coordinates of the point of attachment of `spheres.f ν a`, shifted by the
  shift of the level (`TrajectoryDomain.IsAttachmentLift`), the points `Y ν`, with the value at
  `∞` of the limit of `a` (the limit of the values of the components at their node toward the
  cylinder), are placed at a level or in a neck of `T i z`
  (`SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit`, along the whole sequence). -/
  isLevelOrNeckLimit_T (i : Fin (B.k + 1)) (z : Z i) (a : Fin spheres.k) (ha : spheres.p a = none)
    (hai : spheres.i a = i) (Y : ℕ → ℝ × ℝ)
    (hY : TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain) (fun ν ↦ spheres.f ν a)
      (fun ν ↦ c (lev i).1 (lev i).2 ν) z.val Y) :
    (T i z).IsLevelOrNeckLimit (T i z).toBubbleLevelTree (T i z).sphere id id Y
      ((spheres.L a).w₀ ∞)
  /-- The shifted cylinders converge in the neck between the level `i` of `B` and the root of the
  tree `T i z` at a bubbling point `z`: for points `p ν → z` of the plane whose readings at the
  root of `T i z` tend to infinity in norm, the shifted cylinders of the level `lev i` at `p ν`,
  after `e`, tend to `e` of the root sphere of `T i z` at `∞`. -/
  tendsto_sphere_root_T (i : Fin (B.k + 1)) (z : Z i) ⦃p : ℕ → ℝ × ℝ⦄
    (hp : Tendsto p atTop (𝓝 z.val))
    (hp' : Tendsto (fun ν ↦ ‖(T i z).levelCoord (T i z).root ν (p ν)‖) atTop atTop) :
    Tendsto (fun ν ↦ e ((y ν).cylinderMap (Fin.cast (congrArg (· + 1) (hL ν).symm) (lev i).1)
      (c (lev i).1 (lev i).2 ν + (p ν).1, (p ν).2))) atTop
      (𝓝 (e ((T i z).sphere (T i z).root ∞)))
  /-- The shifted cylinders converge in the neck between a level `a` of the tree `T i z` at a
  bubbling point `z` and a child level `b` of `a`: for points `p ν` of the plane whose readings at
  `a` tend to the point `(T i z).w b` at which `b` is found and whose readings at `b` tend to
  infinity in norm, the shifted cylinders of the level `lev i` at `p ν`, after `e`, tend to `e`
  of the sphere of `a` at `(T i z).w b`, read in the complex coordinate. -/
  tendsto_sphere_of_parent_eq_some_T (i : Fin (B.k + 1)) (z : Z i) ⦃a b : (T i z).ι⦄
    (hab : (T i z).parent b = some a) ⦃p : ℕ → ℝ × ℝ⦄
    (hpa : Tendsto (fun ν ↦ (T i z).levelCoord a ν (p ν)) atTop (𝓝 ((T i z).w b)))
    (hpb : Tendsto (fun ν ↦ ‖(T i z).levelCoord b ν (p ν)‖) atTop atTop) :
    Tendsto (fun ν ↦ e ((y ν).cylinderMap (Fin.cast (congrArg (· + 1) (hL ν).symm) (lev i).1)
      (c (lev i).1 (lev i).2 ν + (p ν).1, (p ν).2))) atTop
      (𝓝 (e ((T i z).sphere a (Complex.equivRealProdCLM.symm ((T i z).w b)))))
  /-- At a point `q` of attachment of `B` over a bubbling point `z`, the non-constant spheres of
  the tree of `B` at `q` are, with the same maps, those of the tree `T` at `z` and those of the
  trees of the root components attached at `z` and of their descendants. -/
  hasSameSpheres_of_mem_Z (q : Σ i, B.Z i) (z : ℝ × ℝ) (hz : z ∈ Z q.1)
    (hq : (z.1, (z.2 : AddCircle (1 : ℝ))) = q.2.val) :
    HasSameSpheres (B.sphere q) (Sum.elim (T q.1 ⟨z, hz⟩).sphere (Sigma.uncurry
      fun a : rootComponentsAt spheres.p spheres.i spheres.s₀ spheres.t₀ q.1 z ↦
        Sigma.uncurry fun d : {d // IsAncestor spheres.p a.val d} ↦ spheres.u d))
  /-- At a point `q` of attachment of `B` over a point `z ∈ P i`, the non-constant spheres of the
  tree of `B` at `q` are, with the same maps, those of the trees of the root components attached
  at `z` and of their descendants. -/
  hasSameSpheres_of_mem_P (q : Σ i, B.Z i) (z : ℝ × ℝ) (hz : z ∈ P q.1)
    (hq : (z.1, (z.2 : AddCircle (1 : ℝ))) = q.2.val) :
    HasSameSpheres (B.sphere q) (Sigma.uncurry
      fun a : rootComponentsAt spheres.p spheres.i spheres.s₀ spheres.t₀ q.1 z ↦
        Sigma.uncurry fun d : {d // IsAncestor spheres.p a.val d} ↦ spheres.u d)
  /-- At a point `q` of attachment of `B` over a bubbling point `z`, every level of the tree of
  `B` at `q` is a level of the tree `T` at `z` or of a tree of a root component attached at `z` or
  of one of its descendants, with its sphere, or a constant level of a tree of rescaled
  differences whose points come from `T` or from the merged tree of such a root component
  (`Trajectory.SphereComponentLimits.IsLevelSourceOfMem`). From the readings at a level `c` of
  `T`, its constant sphere takes the value `T.sphere c (equivRealProdCLM.symm wQ)` at the base
  point `wQ` of the tree of rescaled differences, and `wQ` is not a bubbling point of `c`
  (`wQ ∉ T.Z c`); from the readings in the neck above a level `n`, the value `T.sphere n ∞`,
  and `wQ` is then `T.w n`, and the readings at `n` of its points other than the centre of `n`
  tend to infinity in norm. -/
  isLevelSourceOfMem_of_mem_Z (q : Σ i, B.Z i) (z : ℝ × ℝ) (hz : z ∈ Z q.1)
      (hq : (z.1, (z.2 : AddCircle (1 : ℝ))) = q.2.val) :
    spheres.IsLevelSourceOfMem q.1 z (T q.1 ⟨z, hz⟩) (B.tree q) (B.sphere q)
  /-- At a point `q` of attachment of `B` over a point `z ∈ P i`, every level of the tree of `B`
  at `q` is a level of a tree of a root component attached at `z` or of one of its descendants,
  with its sphere, or a constant level of a tree of rescaled differences whose points are the
  lifts of the points of attachment of these root components or come from the merged tree of one
  of them (`Trajectory.SphereComponentLimits.IsLevelSourceOfNotMem`). From the lifts, the
  constant sphere takes the value `B.cylinderMap q.1 wQ` at the base point `wQ` of the tree of
  rescaled differences, and that tree has among its points the lift of every such root component
  below which some sphere of the trees of the components is not constant. -/
  isLevelSourceOfNotMem_of_mem_P (q : Σ i, B.Z i) (z : ℝ × ℝ) (hz : z ∈ P q.1)
      (hq : (z.1, (z.2 : AddCircle (1 : ℝ))) = q.2.val) :
    spheres.IsLevelSourceOfNotMem q.1 z (B.cylinderMap q.1) (B.tree q) (B.sphere q)
  /-- A root component attached at no point of attachment of `B` carries no energy: the total
  energies of the limits of its descendants add up to `0`. -/
  sum_totalEnergy_eq_zero (a : Fin spheres.k) (ha : spheres.p a = none)
    (hZ : (spheres.s₀ a, spheres.t₀ a) ∉ B.Z (spheres.i a)) :
    ∑ d with IsAncestor spheres.p a d, (spheres.L d).totalEnergy = 0
  /-- A root component attached at no point of attachment of `B` leaves no spheres: every sphere
  of the trees of its descendants is constant. -/
  exists_u_eq_const (a : Fin spheres.k) (ha : spheres.p a = none)
    (hZ : (spheres.s₀ a, spheres.t₀ a) ∉ B.Z (spheres.i a)) (d : Fin spheres.k)
    (hd : IsAncestor spheres.p a d) (j : (spheres.S d).ι) : ∃ x, spheres.u d j = fun _ ↦ x
  /-- The energies of the `y ν` tend to the energy of the trajectory of `B`. -/
  tendsto_energy : Tendsto (fun ν ↦ (y ν).energy) atTop (𝓝 B.toTrajectory.energy)

namespace ChainLimit

variable {e : M → F} {E₀ : ℝ} {y : ℕ → Trajectory σ γx γy β} {L : ℕ}
  {hL : ∀ ν, (y ν).domain.length = L} {K : Fin (L + 1) → ℕ} {c : ∀ r, Fin (K r + 1) → ℕ → ℝ}
  {B : BubblingLimit σ γx γy β}

omit [I.Boundaryless] [CompactSpace M] [T2Space M] [NormedSpace ℝ F]

/-- The points `p` whose image in `ℝ × ℝ/ℤ` is not a point of attachment of the level `i` of `B`
lie off the translates of the bubbling points `h.Z i`, where the level converges. -/
theorem setOf_notMem_Z_subset (h : B.ChainLimit e E₀ y hL c) (i : Fin (B.k + 1)) :
    {p : ℝ × ℝ | (p.1, (p.2 : AddCircle (1 : ℝ))) ∉ B.Z i} ⊆
      {p : ℝ × ℝ | (p.1, Int.fract p.2) ∉ h.Z i} := by
  intro p hp hZ
  refine hp ?_
  rw [h.Z_eq i, Finset.mem_image]
  exact ⟨_, Finset.mem_union_left _ hZ, by rw [AddCircle.coe_fract]⟩

/-- **A point of `h.P i` is not over a bubbling point.** It lies in the strip `ℝ × [0, 1)`, so it
is its own representative there, and `h.P i` and `h.Z i` are disjoint. -/
theorem fract_notMem_Z_of_mem_P (h : B.ChainLimit e E₀ y hL c) {i : Fin (B.k + 1)} {z : ℝ × ℝ}
    (hz : z ∈ h.P i) : (z.1, Int.fract z.2) ∉ h.Z i := by
  have hz' := (h.subset_univ_prod_Ico i (Finset.mem_coe.2 (Finset.mem_union_right _ hz))).2
  rw [Int.fract_eq_self.2 hz']
  exact Finset.disjoint_right.1 (h.disjoint_Z_P i) hz

/-- **The points of `h.Z i ∪ h.P i` are told apart in `ℝ × ℝ/ℤ`.** They lie in the strip
`ℝ × [0, 1)`, on which the map `(s, t) ↦ (s, t mod 1)` is injective. -/
theorem injOn_Z_union_P (h : B.ChainLimit e E₀ y hL c) (i : Fin (B.k + 1)) :
    InjOn (fun z : ℝ × ℝ ↦ (z.1, (z.2 : AddCircle (1 : ℝ)))) ↑(h.Z i ∪ h.P i) :=
  ((injOn_id univ).prodMap (by simpa using AddCircle.injOn_coe_Ico (p := (1 : ℝ)) 0)).mono
    (h.subset_univ_prod_Ico i)

open Classical in
/-- At a point `q` of attachment of `B` over a bubbling point `z`, the sums over the spheres of
the tree of `B` at `q` are those over the spheres of the tree `T` at `z` and over the spheres of
the trees of the root components attached at `z`, with their descendants. -/
theorem hasSphereSum_of_mem_Z (h : B.ChainLimit e E₀ y hL c) (q : Σ i, B.Z i) (z : ℝ × ℝ)
    (hz : z ∈ h.Z q.1) (hq : (z.1, (z.2 : AddCircle (1 : ℝ))) = q.2.val) :
    HasSphereSum.{0} (B.sphere q) fun φ ↦ ∑ X, φ ((h.T q.1 ⟨z, hz⟩).sphere X) +
      ∑ a ∈ rootComponentsAt h.spheres.p h.spheres.i h.spheres.s₀ h.spheres.t₀ q.1 z,
        ∑ d with IsAncestor h.spheres.p a d, ∑ j, φ (h.spheres.u d j) :=
  (h.hasSameSpheres_of_mem_Z q z hz hq).hasSphereSum_sumElim_sigma_finset_sigma_subtype
    (q := fun a d ↦ IsAncestor h.spheres.p a d) (V := fun _ d ↦ h.spheres.u d)

open Classical in
/-- At a point `q` of attachment of `B` over a point `z ∈ P i`, the sums over the spheres of the
tree of `B` at `q` are those over the spheres of the trees of the root components attached at
`z`, with their descendants. -/
theorem hasSphereSum_of_mem_P (h : B.ChainLimit e E₀ y hL c) (q : Σ i, B.Z i) (z : ℝ × ℝ)
    (hz : z ∈ h.P q.1) (hq : (z.1, (z.2 : AddCircle (1 : ℝ))) = q.2.val) :
    HasSphereSum.{0} (B.sphere q) fun φ ↦
      ∑ a ∈ rootComponentsAt h.spheres.p h.spheres.i h.spheres.s₀ h.spheres.t₀ q.1 z,
        ∑ d with IsAncestor h.spheres.p a d, ∑ j, φ (h.spheres.u d j) :=
  (h.hasSameSpheres_of_mem_P q z hz hq).hasSphereSum_sigma_finset_sigma_subtype
    (q := fun a d ↦ IsAncestor h.spheres.p a d) (V := fun _ d ↦ h.spheres.u d)

/-- **On stable trajectories, the tree behind a ghost level from the lifts has every lift among
its points.** Let `q` be a point of attachment of `B` over a point `z ∈ P i`, let `ω` be closed,
and let every `y ν` be stable. Then there are lifts `Y a` of the shifted points of attachment of
the root components `a` attached at `z`, and embeddings `ιE a d` of sets of levels of the trees
of their descendants `d` into the tree of `B` at `q` that keep the spheres, such that every level
of the tree of `B` at `q` not of this kind is a constant level of a tree of rescaled differences
whose points all come from one source. When that source is the lifts, the constant sphere takes
the value `B.cylinderMap q.1 wQ` at the base point `wQ`, and the points of the tree include every
`Y a`. This strengthens the field `isLevelSourceOfNotMem_of_mem_P`: on stable trajectories every
root has a sphere below it that is not constant
(`Trajectory.SphereComponentLimits.exists_isAncestor_ne_const`). -/
theorem exists_forall_mem_of_mem_P_of_isStable [I.Boundaryless] [CompactSpace M] [T2Space M]
    (h : B.ChainLimit e E₀ y hL c) (hω : ω.IsClosed) (hy : ∀ ν, (y ν).IsStable)
    (q : Σ i, B.Z i) (z : ℝ × ℝ) (hz : z ∈ h.P q.1)
    (hq : (z.1, (z.2 : AddCircle (1 : ℝ))) = q.2.val) :
    ∃ Y : rootComponentsAt h.spheres.p h.spheres.i h.spheres.s₀ h.spheres.t₀ q.1 z →
        ℕ → ℝ × ℝ,
        (∀ a, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain)
          (fun ν ↦ h.spheres.f ν a.val) (fun ν ↦ c (h.lev q.1).1 (h.lev q.1).2 ν) z (Y a)) ∧
      ∃ (E : rootComponentsAt h.spheres.p h.spheres.i h.spheres.s₀ h.spheres.t₀ q.1 z →
          ∀ d, Set (h.spheres.S d).ι) (ιE : ∀ a d, E a d ↪ (B.tree q).ι),
        (∀ a d, IsAncestor h.spheres.p a.val d → ∀ c, B.sphere q (ιE a d c) = h.spheres.u d c) ∧
      ∀ X, (∃ (a : rootComponentsAt h.spheres.p h.spheres.i h.spheres.s₀ h.spheres.t₀ q.1 z)
          (d : Fin h.spheres.k), IsAncestor h.spheres.p a.val d ∧ ∃ c, ιE a d c = X) ∨
        (B.tree q).IsConstRescaledLevelWithPoints (B.sphere q) id
          (Sum.elim (fun (_ : Unit) w ↦ ∃ a, w = Y a)
            fun s : Σ _ : rootComponentsAt h.spheres.p h.spheres.i h.spheres.s₀ h.spheres.t₀
              q.1 z, Trajectory.MergedTreeSource h.spheres.S ↦
              Trajectory.IsMergedTreePoint y h.spheres.p (fun ν ↦ h.spheres.f ν) h.spheres.g
                h.spheres.L h.spheres.S h.spheres.u s.1.val s.2)
          (Sum.elim (fun _ wQ m ↦ m = B.cylinderMap q.1 wQ) fun _ _ _ ↦ True)
          (Sum.elim (fun (_ : Unit) W ↦ ∀ a, Y a ∈ W) fun _ _ ↦ True) X :=
  (h.isLevelSourceOfNotMem_of_mem_P q z hz hq).exists_forall_mem_of_isStable hω hy

open Classical in
/-- A root component attached at no point of attachment of `B` leaves no spheres: the sums over
the spheres of the trees of its descendants vanish. -/
theorem hasSphereSum_empty (h : B.ChainLimit e E₀ y hL c) (a : Fin h.spheres.k)
    (ha : h.spheres.p a = none) (hZ : (h.spheres.s₀ a, h.spheres.t₀ a) ∉ B.Z (h.spheres.i a)) :
    HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
      fun φ ↦ ∑ d with IsAncestor h.spheres.p a d, ∑ j, φ (h.spheres.u d j) :=
  (hasSameSpheres_of_forall_const isEmptyElim
    (V := Sigma.uncurry fun d : {d // IsAncestor h.spheres.p a d} ↦ h.spheres.u d)
    fun x ↦ h.exists_u_eq_const a ha hZ x.1 x.1.property x.2).hasSphereSum_sigma_subtype

end ChainLimit

end SymplecticGeometry.Floer.BubblingLimit

end
