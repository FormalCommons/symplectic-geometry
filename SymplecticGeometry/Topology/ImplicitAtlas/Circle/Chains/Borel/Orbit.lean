/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import SymplecticGeometry.AlgebraicTopology.Singular.QuotientCovering
public import SymplecticGeometry.Topology.Algebra.GroupAction.Orbit
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Basic
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import SymplecticGeometry.GroupTheory.GroupAction.Orbit
import SymplecticGeometry.Topology.Covering.Quotient
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Group.Shear
import TauCeti.Topology.Covering.Quotient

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
as $Y$ is an orbit of the compact group `Circle` (Tau Ceti's `TauCeti.isCompact_orbit`), hence
compact Hausdorff and Baire) and the
quotient map of a group action is open. The rest is the case of a free action of a finite group
on a Hausdorff space (`Topology.IsQuotientMap.isQuotientCoveringMap_of_finite`); Mathlib's
`Topology.IsQuotientMap.isQuotientCoveringMap_of_properlyDiscontinuousSMul` does not apply, since
`circleUniversalSpace` is not locally compact.

The group $S$ and the space $ES^1$ both live in `Type`, whatever the universe of $Y$. Lifted to
the universe of $Y$ (`circleBorel.isQuotientCoveringMap_orbit_ulift`), the covering meets Tau
Ceti's comparison of the singular (co)homology of the base of a quotient covering of a contractible
space with the group (co)homology of the group, through
`IsQuotientCoveringMap.subsingleton_singularCohomology_succ_of_isUnit_natCard`. So when the order
of $S$ is a unit of $R$, the Borel construction of the orbit has no singular cohomology with
coefficients in an $R$-module in positive degree, in particular none in degree $2$, where the
Euler class of its Borel line bundle lies
(`circleBorel.subsingleton_singularCohomology_succ_orbit`), and no singular homology with
coefficients in $R$ in positive degree
(`circleBorel.subsingleton_singularHomology_succ_orbit`).

## Main results

* `SymplecticGeometry.circleBorel.isQuotientCoveringMap_of_isPretransitive`: for a transitive
  action on a Hausdorff space, $e \mapsto [(y, e)]$ is a quotient covering map for the stabilizer
  of $y$, if it is finite.
* `SymplecticGeometry.circleBorel.isQuotientCoveringMap_orbit`: the same for the orbit of a point
  with finite stabilizer in a Hausdorff space.
* `SymplecticGeometry.circleBorel.subsingleton_singularCohomology_succ_orbit`: if the
  order (`Nat.card`) of the stabilizer is a unit of $R$, the Borel construction of the orbit has no
  singular cohomology in positive degree with coefficients in an $R$-module;
  `SymplecticGeometry.circleBorel.subsingleton_singularHomology_succ_orbit` is the same for
  singular homology with coefficients in $R$.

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
  have : CompactSpace Y := ⟨orbit_eq_univ Circle y ▸ TauCeti.isCompact_orbit y⟩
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
    stabilizer_coe_orbit _
  have : Finite (stabilizer Circle (⟨x, mem_orbit_self x⟩ : orbit Circle x)) := hS ▸ ‹_›
  exact (IsQuotientCoveringMap.subgroup_congr _ _ _ _ hS).1
    (isQuotientCoveringMap_of_isPretransitive (orbit Circle x) _)

/-- The covering of `isQuotientCoveringMap_orbit`, with its covering space and its group lifted to
the universe of the space: the map $e \mapsto [(x, e)]$ from `ULift circleUniversalSpace`, the
second factor of the total space of the Borel construction, is a quotient covering map for the
action of `ULift` of the stabilizer of $x$. -/
theorem isQuotientCoveringMap_orbit_ulift [Finite (stabilizer Circle x)] :
    IsQuotientCoveringMap
      (fun e : ULift.{u} circleUniversalSpace ↦
        quotientMap (CirclePair.of (TopCat.of (orbit Circle x)) ∅ fun _ ↦ mapsTo_empty _ _)
          ((ofHomeomorph (TopCat.of (orbit Circle x)) ∅ fun _ ↦ mapsTo_empty _ _).symm
            ⟨x, mem_orbit_self x⟩, e))
      (ULift.{u} (stabilizer Circle x)) :=
  ((isQuotientCoveringMap_orbit x).comp_homeomorph Homeomorph.ulift fun _ _ ↦ rfl).ulift

/-- Let `Circle` act continuously on a Hausdorff space, and let $x$ be a point whose stabilizer
has order (`Nat.card`) a unit of the commutative ring $R$. Then the Borel construction $B(O)$ of
the orbit $O$ of $x$ has no singular cohomology in positive degree with coefficients in any
$R$-module $M$: $H^{n+1}(B(O); M) = 0$. In degree $2$, this is where the Euler class of the Borel
line bundle of $O$ lives. The stabilizer need not be assumed finite: if it is infinite, its
`Nat.card` is $0$, and the hypothesis makes $R$ the zero ring. -/
theorem subsingleton_singularCohomology_succ_orbit (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] (h : IsUnit (Nat.card (stabilizer Circle x) : R)) (n : ℕ) :
    Subsingleton ((baseSpace (CirclePair.of (TopCat.of (orbit Circle x)) ∅
      fun _ ↦ mapsTo_empty _ _)).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R M)
        (n + 1)) := by
  cases finite_or_infinite (stabilizer Circle x)
  · have : ContractibleSpace (TopCat.of (ULift.{u} circleUniversalSpace)) :=
      Homeomorph.ulift.contractibleSpace
    have hp := isQuotientCoveringMap_orbit_ulift x
    exact IsQuotientCoveringMap.subsingleton_singularCohomology_succ_of_isUnit_natCard
      (p := TopCat.ofHom ⟨_, hp.continuous⟩) (by simpa using hp) R M (by rwa [Nat.card_ulift]) n
  · rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, isUnit_zero_iff] at h
    have := subsingleton_of_zero_eq_one h
    exact Module.subsingleton R _

/-- Let `Circle` act continuously on a Hausdorff space, and let $x$ be a point whose stabilizer
has order (`Nat.card`) a unit of the commutative ring $R$. Then the Borel construction $B(O)$ of
the orbit $O$ of $x$ has no singular homology in positive degree with coefficients in $R$:
$H_{n+1}(B(O); R) = 0$. As in `subsingleton_singularCohomology_succ_orbit`, the stabilizer need
not be assumed finite. -/
theorem subsingleton_singularHomology_succ_orbit (R : Type u) [CommRing R]
    (h : IsUnit (Nat.card (stabilizer Circle x) : R)) (n : ℕ) :
    Subsingleton (((TauCeti.singularChains R).obj (baseSpace
      (CirclePair.of (TopCat.of (orbit Circle x)) ∅ fun _ ↦ mapsTo_empty _ _))).homology
        (n + 1)) := by
  cases finite_or_infinite (stabilizer Circle x)
  · have : ContractibleSpace (TopCat.of (ULift.{u} circleUniversalSpace)) :=
      Homeomorph.ulift.contractibleSpace
    have hp := isQuotientCoveringMap_orbit_ulift x
    exact IsQuotientCoveringMap.subsingleton_singularHomology_succ_of_isUnit_natCard
      (p := TopCat.ofHom ⟨_, hp.continuous⟩) (by simpa using hp) R (by rwa [Nat.card_ulift]) n
  · rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, isUnit_zero_iff] at h
    have := subsingleton_of_zero_eq_one h
    exact Module.subsingleton R _

end SymplecticGeometry.circleBorel

end
