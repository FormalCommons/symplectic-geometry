/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import SymplecticGeometry.Topology.Algebra.GroupAction.Orbit
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import SymplecticGeometry.Topology.Covering.Quotient
import TauCeti.Topology.Algebra.Group.Shear

/-!
# The Borel construction of an orbit

Let `Circle` act continuously and transitively on a Hausdorff space $Y$, and let $y \in Y$ have
finite stabilizer $S$. For the circle pair $(Y, \emptyset)$, the map
$ES^1 \to B(Y) = (Y \times ES^1)/S^1$, $e \mapsto [(y, e)]$, from the universal space
`circleUniversalSpace` to the Borel construction `circleBorel.baseSpace`, is a quotient covering
map for the action of $S$ on $ES^1$ restricted from that of `Circle`
(`circleBorel.isQuotientCoveringMap_of_isPretransitive`). So $B(Y)$ is the quotient $ES^1/S$.
The case of interest is the orbit of a point $x$ of a Hausdorff space with a continuous action of
`Circle` whose stabilizer is finite (`circleBorel.isQuotientCoveringMap_orbit`).

The proof checks the fields of `IsQuotientCoveringMap`. Two points $[(y, e)]$ and $[(y, e')]$
agree exactly when $e = z \cdot e'$ for some $z$ fixing $y$. The map is surjective since the
action on $Y$ is transitive, and it is open: the image of an open set $U$ is the image in $B(Y)$
of the image of $S^1 \times U$ under $(z, e) \mapsto (z \cdot y, z \cdot e)$, which is open
because the orbit map $z \mapsto z \cdot y$ is open (Mathlib's `isOpenMap_smul_of_sigmaCompact`,
as $Y$ is the image of the compact group `Circle`, hence compact Hausdorff and Baire) and the
quotient map of a group action is open. The rest is the case of a free action of a finite group
on a Hausdorff space (`Topology.IsQuotientMap.isQuotientCoveringMap_of_finite`); Mathlib's
`Topology.IsQuotientMap.isQuotientCoveringMap_of_properlyDiscontinuousSMul` does not apply, since
`circleUniversalSpace` is not locally compact.

The group $S$ and the space $ES^1$ both live in `Type`, whatever the universe of $Y$.

## Main results

* `SymplecticGeometry.circleBorel.isQuotientCoveringMap_of_isPretransitive`: for a transitive
  action on a Hausdorff space, $e \mapsto [(y, e)]$ is a quotient covering map for the stabilizer
  of $y$, if it is finite.
* `SymplecticGeometry.circleBorel.isQuotientCoveringMap_orbit`: the same for the orbit of a point
  with finite stabilizer in a Hausdorff space.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Lemma 8.1.3][Pardon2016]
-/

public section

open Set MulAction CategoryTheory

universe u

namespace SymplecticGeometry.circleBorel

open CirclePair

section Pretransitive

variable (Y : Type u) [TopologicalSpace Y] [MulAction Circle Y] [ContinuousSMul Circle Y]
  [IsPretransitive Circle Y] [T2Space Y] (y : Y)

/-- Let `Circle` act continuously and transitively on a Hausdorff space $Y$, and let $y \in Y$
have finite stabilizer $S$. For the circle pair $(Y, \emptyset)$, the map
$e \mapsto [(y, e)]$ from $ES^1$ to the Borel construction $B(Y) = (Y \times ES^1)/S^1$ is a
quotient covering map for the action of $S$ on $ES^1$. -/
theorem isQuotientCoveringMap_of_isPretransitive [Finite (stabilizer Circle y)] :
    IsQuotientCoveringMap
      (fun e : circleUniversalSpace ↦
        quotientMap (CirclePair.of (TopCat.of Y) ∅ fun _ ↦ mapsTo_empty _ _)
          ((ofHomeomorph (TopCat.of Y) ∅ fun _ ↦ mapsTo_empty _ _).symm y, ULift.up e))
      (stabilizer Circle y) := by
  set P := CirclePair.of (TopCat.of Y) ∅ fun _ ↦ mapsTo_empty _ _
  set h := ofHomeomorph (TopCat.of Y) ∅ fun _ ↦ mapsTo_empty _ _
  -- The point `(a, e)` of `E(Y) = Y × ES¹`.
  let ι : Y → circleUniversalSpace → totalSpace P := fun a e ↦ (h.symm a, ULift.up e)
  -- Unfold the map to `quotientMap P ∘ ι y`, the form in which the steps below are stated.
  change IsQuotientCoveringMap (fun e ↦ quotientMap P (ι y e)) _
  have hsmul (g : Circle) (a : Y) (e : circleUniversalSpace) :
      g • ι a e = ι (g • a) (g • e) := by
    refine totalSpace.ext ?_ ?_
    · rw [smul_fst, of_act_fst_apply']
      exact congrArg (fun b ↦ h.symm (g • b)) (h.apply_symm_apply a)
    · rw [smul_snd]
      exact ULift.ext (ULift.smul_down (ULift.up.{u} e) g)
  have hfib {e₁ e₂ : circleUniversalSpace} :
      quotientMap P (ι y e₁) = quotientMap P (ι y e₂) ↔ e₁ ∈ orbit (stabilizer Circle y) e₂ := by
    rw [quotientMap_eq_quotientMap_iff, mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      rw [hsmul] at hg
      refine ⟨⟨g, mem_stabilizer_iff.2 (h.symm.injective (congrArg Prod.fst hg))⟩, ?_⟩
      rw [Subgroup.mk_smul]
      exact congrArg (fun p ↦ p.2.down) hg
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact ⟨g, by rw [hsmul, hg, Subgroup.mk_smul]⟩
  -- `Y` is the image of the compact group `Circle`, so the orbit map is open.
  have : CompactSpace Y := by
    refine ⟨?_⟩
    have := isCompact_range (f := fun g : Circle ↦ g • y) (by fun_prop)
    rwa [range_eq_univ.2 (exists_smul_eq Circle y)] at this
  have hopen : IsOpenMap fun q : Circle × circleUniversalSpace ↦ ι (q.1 • y) (q.1 • q.2) := by
    have hshear : IsOpenMap fun q : Circle × circleUniversalSpace ↦ (q.1, q.1 • q.2) := by
      convert (TauCeti.prodSMulHomeomorph (Y := circleUniversalSpace) (id : Circle → Circle)
        continuous_id).isOpenMap using 1
      funext q
      simp
    exact ((h.symm.prodCongr Homeomorph.ulift.symm).isOpenMap.comp
      ((isOpenMap_smul_of_sigmaCompact y).prodMap IsOpenMap.id)).comp hshear
  have himage (U : Set circleUniversalSpace) : (fun e ↦ quotientMap P (ι y e)) '' U =
      quotientMap P '' ((fun q : Circle × circleUniversalSpace ↦ ι (q.1 • y) (q.1 • q.2)) ''
        (univ ×ˢ U)) := by
    ext q
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨ι y e, ⟨(1, e), ⟨trivial, he⟩, by simp only [one_smul]⟩, rfl⟩
    · rintro ⟨_, ⟨⟨g, e⟩, ⟨-, he⟩, rfl⟩, rfl⟩
      exact ⟨e, he, by simp only [← hsmul, quotientMap_smul]⟩
  have hq : IsOpenQuotientMap fun e ↦ quotientMap P (ι y e) := by
    refine ⟨fun q ↦ ?_, ?_, fun U hU ↦ ?_⟩
    · obtain ⟨p, rfl⟩ := quotientMap_surjective P q
      obtain ⟨a, e, rfl⟩ : ∃ a e, ι a e = p :=
        ⟨h p.1, p.2.down, Prod.ext (h.symm_apply_apply _) rfl⟩
      obtain ⟨g, rfl⟩ := exists_smul_eq Circle y a
      exact ⟨g⁻¹ • e, by rw [← quotientMap_smul P g, hsmul, smul_inv_smul]⟩
    · exact (quotientMap P).hom.continuous.comp (continuous_const.prodMk continuous_uliftUp)
    · rw [himage, coe_quotientMap]
      exact isOpenQuotientMap_quotientMk.isOpenMap _ (hopen _ (isOpen_univ.prod hU))
  exact hq.isQuotientMap.isQuotientCoveringMap_of_finite hfib

end Pretransitive

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] (x : X)

/-- Let `Circle` act continuously on a Hausdorff space, and let $x$ be a point with finite
stabilizer $S$. For the circle pair of the orbit $O$ of $x$ with empty subspace, the map
$e \mapsto [(x, e)]$ from $ES^1$ to the Borel construction $B(O) = (O \times ES^1)/S^1$ is a
quotient covering map for the action of $S$ on $ES^1$. -/
theorem isQuotientCoveringMap_orbit [Finite (stabilizer Circle x)] :
    IsQuotientCoveringMap
      (fun e : circleUniversalSpace ↦
        quotientMap (CirclePair.of (TopCat.of (orbit Circle x)) ∅ fun _ ↦ mapsTo_empty _ _)
          ((ofHomeomorph (TopCat.of (orbit Circle x)) ∅ fun _ ↦ mapsTo_empty _ _).symm
            ⟨x, mem_orbit_self x⟩, ULift.up e))
      (stabilizer Circle x) := by
  have hS : stabilizer Circle (⟨x, mem_orbit_self x⟩ : orbit Circle x) = stabilizer Circle x :=
    Subgroup.ext fun _ ↦ by
      rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff, orbit.coe_smul]
  have : Finite (stabilizer Circle (⟨x, mem_orbit_self x⟩ : orbit Circle x)) := hS ▸ ‹_›
  exact (IsQuotientCoveringMap.subgroup_congr _ _ _ _ hS).1
    (isQuotientCoveringMap_of_isPretransitive (orbit Circle x) _)

end SymplecticGeometry.circleBorel

end
