/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbling
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Graft
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum

/-!
# A bubbling limit of a sequence of trajectories with a chain of levels

Let `y ν` be Floer trajectories of type `(σ, γx, γy, β)`, all with `L + 1` cylinders, and let
each cylinder `r` carry shifts `c r i ν` for levels `i : Fin (K r + 1)`. This file defines
`SymplecticGeometry.Floer.BubblingLimit.ChainLimit`, the data and properties that exhibit a
`SymplecticGeometry.Floer.BubblingLimit` `B` as the limit of the `y ν` along these levels: a
numbering of the levels of `B` by the levels of the chains, the convergence of the shifted
cylinders to the levels of `B` off finitely many bubbling points (`IsCylinderLevelLimit`), the
limits of the sphere components (`SphereBubbleTreeLimit`) with their trees of spheres, the trees
of spheres of the shifted cylinders at the bubbling points (`BubbleTreeSpheres`), how the spheres
of the trees of `B` are made of these (`HasSphereSum`), and the convergence of the energies.

It bundles the conclusion of
`SymplecticGeometry.Floer.Trajectory.exists_strictMono_bubblingLimit_tendsto_energy`, which gives
such data along a subsequence of any sequence of stable trajectories of bounded energy with a
chain of levels, in the way that `IsCylinderLevelLimit` bundles the conclusion for one level. The
trees at the bubbling points are data (`ChainLimit.T`), so that their centres and scales, which
`BubbleTreeSpheres` has through `SmoothTwoForm.BubbleTreeLevels`, can be used. Besides what
that theorem stated before, the structure keeps two facts of its proof: no energy is lost away
from the levels (`ChainLimit.energyOn_lt`), and the energies of the sphere components attached
at a point converge (`ChainLimit.tendsto_sum`).

## Main definitions

* `SymplecticGeometry.Floer.BubblingLimit.ChainLimit`: the data above.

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
  `δ > 0`, finite sets `Z i` (the bubbling points) and `P i` of the strip `ℝ × [0, 1)`, and
  masses `m i`, such that the cylinders of the level `lev i`, shifted by `c (lev i)`, converge to
  the level `i` of `B` with the bubbling points `Z i` and masses `m i` (`IsCylinderLevelLimit`),
  no energy is lost away from the levels, and the points of attachment of the level `i` of `B`
  are the images in `ℝ × ℝ/ℤ` of `Z i ∪ P i`;
* a forest `p` on `Fin kS` and numberings `f ν` of the sphere components of `y ν` by `Fin kS`
  that carry `p` to their parent maps; the component `a` is attached to the cylinder of the
  level `lev (iS a)`, at points that tend, after the shift, to `(s₀ a, t₀ a)`; read through
  Möbius maps `g ν a` that send `∞` to its node toward its parent, it converges to `SL a`
  (`SphereBubbleTreeLimit` with threshold `δS` and gap `η a`), which does not bubble at `∞`,
  whose value at `∞` is the limit of those of the components, and whose tree of spheres is
  `(S a, u a)`; the energies of the components attached at a point, with their descendants,
  tend to the total energies of their limits;
* for each bubbling point `z ∈ Z i`, a tree `T i z` of spheres of the shifted cylinders at `z`,
  with mass `m i z`, which is `η' i`-balanced, stable and attached, at whose root sphere's value
  at `∞` the map of the level `i` of `B` tends at `z`;
* at a point of attachment of `B` over `z ∈ Z i`, the sums over the spheres of the tree of `B`
  are those over the spheres of `T i z` and over the spheres `u d` of the descendants `d` of the
  roots attached at `z` on that level (`HasSphereSum`); at a point over `z ∈ P i`, they are
  those over the spheres `u d` alone; a root attached at no point of attachment of `B` carries
  no energy and no spheres;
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
  /-- The points of attachment of the levels that are not bubbling points, in the strip. -/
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
  /-- The points of attachment of the level `i` of `B` are the images of `Z i ∪ P i`. -/
  Z_eq (i : Fin (B.k + 1)) : B.Z i = (Z i ∪ P i).image fun z ↦ (z.1, (z.2 : AddCircle (1 : ℝ)))
  /-- The threshold of the convergence of the sphere components. -/
  δS : ℝ
  /-- The number of sphere components. -/
  kS : ℕ
  /-- The parent map of the forest of the sphere components. -/
  p : Fin kS → Option (Fin kS)
  /-- The numbering of the sphere components of `y ν` by `Fin kS`. -/
  f : ∀ ν, Fin kS ≃ {v // v ∉ range (y ν).domain.cylinders}
  /-- The level of `B` at whose cylinder each component is attached. -/
  iS : Fin kS → Fin (B.k + 1)
  /-- The limit of the `s`-coordinate of the attachment point of each component, relative to the
  shift of its level. -/
  s₀ : Fin kS → ℝ
  /-- The limit of the `t`-coordinate of the attachment point of each component. -/
  t₀ : Fin kS → AddCircle (1 : ℝ)
  /-- The Möbius maps through which the components are read. -/
  g : ℕ → Fin kS → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ
  /-- The gaps of the limits of the components. -/
  η : Fin kS → ℝ
  /-- The limits of the components. -/
  SL (a : Fin kS) :
    Trajectory.SphereBubbleTreeLimit e δS (η a) y (fun ν ↦ f ν a) (fun ν ↦ g ν a)
  /-- The trees of spheres of the limits of the components. -/
  S : Fin kS → BubbleLevelTree 0
  /-- The spheres of the trees `S`. -/
  u (d : Fin kS) : (S d).ι → OnePoint ℂ → M
  /-- The threshold of the convergence of the sphere components is positive. -/
  δS_pos : 0 < δS
  /-- `f ν` carries `p` to the parent map of the components of `y ν`. -/
  parent_eq (ν : ℕ) (a : Fin kS) : (y ν).domain.parent (f ν a) = (p a).map (f ν)
  /-- Each component is attached to the cylinder of its level. -/
  attachedIndex_eq (ν : ℕ) (a : Fin kS) :
    (y ν).domain.attachedIndex (f ν a) = Fin.cast (congrArg (· + 1) (hL ν).symm) (lev (iS a)).1
  /-- The shifted `s`-coordinates of the attachment points tend to `s₀`. -/
  tendsto_attachmentPoint_fst (a : Fin kS) :
    Tendsto (fun ν ↦ (OnePoint.cylinderCoord ((y ν).domain.attachmentPoint (f ν a))).1 -
      c (lev (iS a)).1 (lev (iS a)).2 ν) atTop (𝓝 (s₀ a))
  /-- The `t`-coordinates of the attachment points tend to `t₀`. -/
  tendsto_attachmentPoint_snd (a : Fin kS) :
    Tendsto (fun ν ↦ (OnePoint.cylinderCoord ((y ν).domain.attachmentPoint (f ν a))).2) atTop
      (𝓝 (t₀ a))
  /-- `g ν a` sends `∞` to the node of `f ν a` toward its parent. -/
  g_apply_infty (ν : ℕ) (a : Fin kS) :
    g ν a ∞ = (flagPoint (y ν).domain.data ((y ν).domain.parentDart (f ν a))).2
  /-- The Möbius maps are pseudoholomorphic. -/
  isPseudoholomorphic_g (ν : ℕ) (a : Fin kS) :
    IsPseudoholomorphic OnePoint.almostComplexStructure OnePoint.almostComplexStructure (g ν a)
  /-- The gaps of the limits of the components are positive. -/
  η_pos (a : Fin kS) : 0 < η a
  /-- The limits of the components do not bubble at `∞`. -/
  zero_notMem_atInfty_Z (a : Fin kS) : (0 : ℝ × ℝ) ∉ (SL a).atInfty.Z
  /-- The values of the components at `∞` tend to those of their limits. -/
  tendsto_sphereMap (a : Fin kS) :
    Tendsto (fun ν ↦ (y ν).sphereMap (f ν a).property (g ν a ∞)) atTop (𝓝 ((SL a).w₀ ∞))
  /-- `S d`, with the spheres `u d`, is a tree of spheres of `SL d`. -/
  isBubbleLevelTreeOf (d : Fin kS) : (SL d).IsBubbleLevelTreeOf (S d) (u d)
  /-- The energies of the root components attached at a point of a level, with their
  descendants, tend to the total energies of their limits. -/
  tendsto_sum (i : Fin (B.k + 1)) (z : ℝ × ℝ) :
    Tendsto (fun ν ↦ ∑ a with p a = none ∧ iS a = i ∧ s₀ a = z.1 ∧ t₀ a = z.2,
        ∑ d with IsAncestor p a d, (y ν).sphereEnergy (f ν d).property) atTop
      (𝓝 (∑ a with p a = none ∧ iS a = i ∧ s₀ a = z.1 ∧ t₀ a = z.2,
        ∑ d with IsAncestor p a d, (SL d).totalEnergy))
  /-- The gaps of the trees of the shifted cylinders at the bubbling points. -/
  η' : Fin (B.k + 1) → ℝ
  /-- The tree of spheres of the shifted cylinders of the level `i` at a bubbling point `z`,
  with mass `m i z`. -/
  T (i : Fin (B.k + 1)) (z : Z i) : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
    (fun ν w ↦ σ.flowLineHamiltonian ((y ν).flowLine
      (Fin.cast (congrArg (· + 1) (hL ν).symm) (lev i).1)) (c (lev i).1 (lev i).2 ν + w.1, w.2))
    (σ.J ((B.flowLine i).curve z.val.1)) e
    (fun ν w ↦ (y ν).cylinderMap (Fin.cast (congrArg (· + 1) (hL ν).symm) (lev i).1)
      (c (lev i).1 (lev i).2 ν + w.1, w.2))
    (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m i z.val)
  /-- The gaps of the trees at the bubbling points are positive. -/
  η'_pos (i : Fin (B.k + 1)) : 0 < η' i
  /-- The trees at the bubbling points of the level `i` are `η' i`-balanced. -/
  isBalanced_T (i : Fin (B.k + 1)) (z : Z i) : (T i z).IsBalanced (η' i)
  /-- The trees at the bubbling points are stable. -/
  isStable_T (i : Fin (B.k + 1)) (z : Z i) : (T i z).IsStable
  /-- The trees at the bubbling points are attached. -/
  isAttached_T (i : Fin (B.k + 1)) (z : Z i) : (T i z).IsAttached (T i z).sphere
  /-- At a bubbling point `z`, the map of the level of `B` tends to the value at `∞` of the root
  sphere of the tree at `z`. -/
  tendsto_cylinderMap_T (i : Fin (B.k + 1)) (z : Z i) :
    Tendsto (B.cylinderMap i) (𝓝[≠] z.val) (𝓝 ((T i z).sphere (T i z).root ∞))
  /-- At a point `y` of attachment of `B` over a bubbling point `z`, the sums over the spheres of
  the tree of `B` at `y` are those over the spheres of the tree `T` at `z` and over the spheres of
  the trees of the components attached at `z`, with their descendants. -/
  hasSphereSum_of_mem_Z (y : Σ i, B.Z i) (z : ℝ × ℝ) (hz : z ∈ Z y.1)
    (hy : (z.1, (z.2 : AddCircle (1 : ℝ))) = y.2.val) :
    HasSphereSum.{0} (B.sphere y) fun φ ↦ ∑ q, φ ((T y.1 ⟨z, hz⟩).sphere q) +
      ∑ a with p a = none ∧ iS a = y.1 ∧ s₀ a = z.1 ∧ t₀ a = z.2,
        ∑ d with IsAncestor p a d, ∑ c, φ (u d c)
  /-- At a point `y` of attachment of `B` over a point `z ∈ P i`, the sums over the spheres of the
  tree of `B` at `y` are those over the spheres of the trees of the components attached at `z`,
  with their descendants. -/
  hasSphereSum_of_mem_P (y : Σ i, B.Z i) (z : ℝ × ℝ) (hz : z ∈ P y.1)
    (hy : (z.1, (z.2 : AddCircle (1 : ℝ))) = y.2.val) :
    HasSphereSum.{0} (B.sphere y) fun φ ↦
      ∑ a with p a = none ∧ iS a = y.1 ∧ s₀ a = z.1 ∧ t₀ a = z.2,
        ∑ d with IsAncestor p a d, ∑ c, φ (u d c)
  /-- A root component attached at no point of attachment of `B` carries no energy: the total
  energies of the limits of its descendants add up to `0`. -/
  sum_totalEnergy_eq_zero (a : Fin kS) (ha : p a = none) (hZ : (s₀ a, t₀ a) ∉ B.Z (iS a)) :
    ∑ d with IsAncestor p a d, (SL d).totalEnergy = 0
  /-- A root component attached at no point of attachment of `B` leaves no spheres: the sums over
  the spheres of the trees of its descendants vanish. -/
  hasSphereSum_empty (a : Fin kS) (ha : p a = none) (hZ : (s₀ a, t₀ a) ∉ B.Z (iS a)) :
    HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
      fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c)
  /-- The energies of the `y ν` tend to the energy of the trajectory of `B`. -/
  tendsto_energy : Tendsto (fun ν ↦ (y ν).energy) atTop (𝓝 B.toTrajectory.energy)

end SymplecticGeometry.Floer.BubblingLimit

end
