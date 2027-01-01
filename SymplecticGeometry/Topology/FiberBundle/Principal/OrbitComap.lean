/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitFiber
public import Mathlib.GroupTheory.GroupAction.Blocks
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.Topology.Algebra.GroupAction.Orbit.Trivialization
import SymplecticGeometry.Topology.Algebra.GroupAction.Quotient
import TauCeti.GroupTheory.GroupAction.Orbit.Invariant
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Orbit spaces of spaces over a principal orbit bundle

Let a commutative group `G`, with a topology in which inversion is continuous, act on spaces `X`
and `Y`, continuously on `X`, and suppose the orbit projection `Y → Y ⧸ G` is a principal
`G`-bundle, given in Tau Ceti's terms by an atlas `A` of its local trivializations for which the
orbit fibres `SymplecticGeometry.OrbitFiber G Y` form a `TauCeti.PrincipalBundle`. Then for every
continuous equivariant map `φ : X → Y` the orbit projection `X → X ⧸ G` is a principal `G`-bundle
too.

A chart `t` of `A`, over an open set `U` of orbits of `Y`, sends `y` to `(⟦y⟧, u y)` with
`u (g • y) = u y * g` (`SymplecticGeometry.OrbitFiber.trivialization_apply_smul`). Over the
preimage of `U` under the map of orbit spaces `φ.orbitRelQuotientMap`, the map `x ↦ u (φ x)` is
again continuous and equivariant, so Tau Ceti's `TauCeti.orbitTrivialization` makes it a chart
of the orbit projection of `X` (`SymplecticGeometry.orbitTrivializationComap`). The same works for
a map `ψ : X → Y` that is continuous and equivariant only on an open invariant set `S` of `X`,
over the orbits of the points `x ∈ S` with `ψ x` over `U`
(`SymplecticGeometry.orbitTrivializationComapOn`, over `SymplecticGeometry.orbitBaseSetComapOn`);
`orbitTrivializationComap` is its case `S = univ`. These charts form
the atlas `SymplecticGeometry.orbitAtlasComap`, and they are equivariant, so the orbit fibres of
`X` form a principal bundle (`SymplecticGeometry.principalBundle_orbitAtlasComap`), by
`SymplecticGeometry.OrbitFiber.principalBundle_iff`.

The main example is the diagonal action on a product `X × X'` with `φ = Prod.fst`
(`SymplecticGeometry.HasPrincipalOrbitBundle.prod`): the space of the product of two circle
MF-sets of Pardon [Pardon2016, §8.7] is of this kind, and needs only that the first factor has a
principal orbit bundle.

## Main definitions

* `SymplecticGeometry.orbitBaseSetComapOn`: the set of orbits of the points `x ∈ S` such that
  `ψ x` lies over a given set of orbits of `Y`.
* `SymplecticGeometry.orbitTrivializationComapOn`: the chart of the orbit projection of `X` over
  it given by an equivariant chart of the orbit projection of `Y` and a map `X → Y` that is
  continuous and equivariant on an open invariant set `S`.
* `SymplecticGeometry.orbitTrivializationComap`: the chart of the orbit projection of `X` given
  by an equivariant chart of the orbit projection of `Y` and a continuous equivariant map
  `X → Y`.
* `SymplecticGeometry.orbitAtlasComap`: the atlas of these charts.

## Main results

* `SymplecticGeometry.principalBundle_orbitAtlasComap`: the orbit fibres of `X` form a principal
  `G`-bundle for the atlas `orbitAtlasComap`.
* `SymplecticGeometry.HasPrincipalOrbitBundle.comap`,
  `SymplecticGeometry.HasPrincipalOrbitBundle.prod`: the orbit projection of `X` is a principal
  `G`-bundle (`SymplecticGeometry.HasPrincipalOrbitBundle`), for an equivariant map to `Y` and for
  the diagonal action on a product.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open Bundle MulAction Set TauCeti
open scoped Pointwise

namespace SymplecticGeometry

variable {G X Y : Type*}

section BaseSet

variable [Group G] [MulAction G X] [MulAction G Y] {S : Set X} {ψ : X → Y}

variable (S ψ) in
/-- The set of orbits of `X` of the points `x ∈ S` such that `ψ x` lies over the set `U` of
orbits of `Y`: the image of `S ∩ ψ ⁻¹' (Quotient.mk _ ⁻¹' U)` in the orbit space of `X`. -/
def orbitBaseSetComapOn (U : Set (Quotient (orbitRel G Y))) : Set (Quotient (orbitRel G X)) :=
  Quotient.mk _ '' (S ∩ ψ ⁻¹' (Quotient.mk _ ⁻¹' U))

variable (S ψ) in
theorem orbitBaseSetComapOn_def (U : Set (Quotient (orbitRel G Y))) :
    orbitBaseSetComapOn S ψ U = Quotient.mk _ '' (S ∩ ψ ⁻¹' (Quotient.mk _ ⁻¹' U)) :=
  (rfl)

/-- If `S` is invariant and `ψ` is equivariant on `S`, the preimage of
`orbitBaseSetComapOn S ψ U` in `X` is the set of points `x ∈ S` such that `ψ x` lies over `U`. -/
theorem preimage_orbitBaseSetComapOn (hS : IsInvariantBlock G S)
    (hψ : ∀ g : G, ∀ x ∈ S, ψ (g • x) = g • ψ x) (U : Set (Quotient (orbitRel G Y))) :
    Quotient.mk (orbitRel G X) ⁻¹' orbitBaseSetComapOn S ψ U =
      S ∩ ψ ⁻¹' (Quotient.mk _ ⁻¹' U) := by
  refine isInvariantBlock_iff_preimage_image_quotientMk.1 fun g ↦ ?_
  rintro _ ⟨x, ⟨hxS, hxU⟩, rfl⟩
  refine ⟨hS g (smul_mem_smul_set hxS), ?_⟩
  rwa [mem_preimage, mem_preimage, hψ g x hxS, orbitRel.Quotient.quotient_smul_eq]

/-- If `S` is invariant and `ψ` is equivariant on `S`, the orbit of `x` lies in
`orbitBaseSetComapOn S ψ U` if and only if `x ∈ S` and `ψ x` lies over `U`. -/
theorem mk_mem_orbitBaseSetComapOn_iff (hS : IsInvariantBlock G S)
    (hψ : ∀ g : G, ∀ x ∈ S, ψ (g • x) = g • ψ x) {U : Set (Quotient (orbitRel G Y))} {x : X} :
    Quotient.mk (orbitRel G X) x ∈ orbitBaseSetComapOn S ψ U ↔
      x ∈ S ∧ Quotient.mk (orbitRel G Y) (ψ x) ∈ U := by
  rw [← mem_preimage, preimage_orbitBaseSetComapOn hS hψ]
  rfl

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The set of orbits of the points of an open invariant set `S` is open in the orbit space. -/
theorem _root_.IsOpen.image_quotientMk_of_isInvariantBlock (hSo : IsOpen S)
    (hS : IsInvariantBlock G S) : IsOpen (Quotient.mk (orbitRel G X) '' S) :=
  isQuotientMap_quotient_mk'.isOpen_preimage.1 <|
    (isInvariantBlock_iff_preimage_image_quotientMk.1 hS).symm ▸ hSo

/-- If `S` is open and invariant and `ψ` is continuous and equivariant on `S`, then
`orbitBaseSetComapOn S ψ U` is open for every open set `U` of orbits of `Y`. -/
theorem isOpen_orbitBaseSetComapOn (hSo : IsOpen S) (hS : IsInvariantBlock G S)
    (hψc : ContinuousOn ψ S) (hψ : ∀ g : G, ∀ x ∈ S, ψ (g • x) = g • ψ x)
    {U : Set (Quotient (orbitRel G Y))} (hU : IsOpen U) :
    IsOpen (orbitBaseSetComapOn S ψ U) := by
  have h : IsOpen (Quotient.mk (orbitRel G X) ⁻¹' orbitBaseSetComapOn S ψ U) := by
    rw [preimage_orbitBaseSetComapOn hS hψ]
    exact hψc.isOpen_inter_preimage hSo (hU.preimage continuous_quot_mk)
  exact isQuotientMap_quotient_mk'.isOpen_preimage.1 h

end BaseSet

variable [CommGroup G] [MulAction G X] [MulAction G Y]

variable [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]

variable [ContinuousInv G] [ContinuousSMul G X]

/-- The chart of the orbit projection `X → X ⧸ G` given by a chart `t` of the orbit projection of
`Y` that turns the action into multiplication on the fibre coordinate, and a map `ψ : X → Y` that
is continuous and equivariant on an open invariant set `S`: over the orbits of the points
`x ∈ S` such that `ψ x` lies over the base set of `t`, it sends `x` to its orbit together with
the fibre coordinate of `ψ x` in `t`. -/
def orbitTrivializationComapOn (t : Trivialization G (Quotient.mk (orbitRel G Y)))
    (ht : ∀ y, Quotient.mk _ y ∈ t.baseSet → ∀ g : G, (t (g • y)).2 = (t y).2 * g)
    (S : Set X) (hSo : IsOpen S) (hS : IsInvariantBlock G S) (ψ : X → Y)
    (hψc : ContinuousOn ψ S) (hψ : ∀ g : G, ∀ x ∈ S, ψ (g • x) = g • ψ x) :
    Trivialization G (Quotient.mk (orbitRel G X)) :=
  orbitTrivialization (orbitBaseSetComapOn S ψ t.baseSet)
    (isOpen_orbitBaseSetComapOn hSo hS hψc hψ t.open_baseSet) (fun x ↦ (t (ψ x)).2)
    (by
      rw [preimage_orbitBaseSetComapOn hS hψ]
      exact continuous_snd.comp_continuousOn <| t.continuousOn_toFun.comp
        (hψc.mono inter_subset_left) fun _ hx ↦ t.mem_source.2 hx.2)
    (fun g x hx ↦ by
      rw [preimage_orbitBaseSetComapOn hS hψ] at hx
      rw [hψ g x hx.1, ht _ hx.2, mul_comm])

section ApplyOn

variable {t : Trivialization G (Quotient.mk (orbitRel G Y))}
  {ht : ∀ y, Quotient.mk _ y ∈ t.baseSet → ∀ g : G, (t (g • y)).2 = (t y).2 * g}
  {S : Set X} {hSo : IsOpen S} {hS : IsInvariantBlock G S} {ψ : X → Y} {hψc : ContinuousOn ψ S}
  {hψ : ∀ g : G, ∀ x ∈ S, ψ (g • x) = g • ψ x}

/-- The chart `orbitTrivializationComapOn t ht S hSo hS ψ hψc hψ` sends `x` to its orbit together
with the fibre coordinate of `ψ x` in `t`. -/
@[simp]
theorem orbitTrivializationComapOn_apply (x : X) :
    orbitTrivializationComapOn t ht S hSo hS ψ hψc hψ x =
      (Quotient.mk (orbitRel G X) x, (t (ψ x)).2) :=
  orbitTrivialization_apply x

/-- The base set of `orbitTrivializationComapOn t ht S hSo hS ψ hψc hψ` is
`orbitBaseSetComapOn S ψ t.baseSet`. -/
@[simp]
theorem orbitTrivializationComapOn_baseSet :
    (orbitTrivializationComapOn t ht S hSo hS ψ hψc hψ).baseSet =
      orbitBaseSetComapOn S ψ t.baseSet :=
  orbitTrivialization_baseSet

/-- The chart `orbitTrivializationComapOn t ht S hSo hS ψ hψc hψ` turns the action of `G` on `X`
into multiplication on the fibre coordinate. -/
theorem orbitTrivializationComapOn_apply_smul (g : G) {x : X}
    (hx : Quotient.mk _ x ∈ (orbitTrivializationComapOn t ht S hSo hS ψ hψc hψ).baseSet) :
    (orbitTrivializationComapOn t ht S hSo hS ψ hψc hψ (g • x)).2 =
      (orbitTrivializationComapOn t ht S hSo hS ψ hψc hψ x).2 * g := by
  rw [orbitTrivializationComapOn_baseSet, mk_mem_orbitBaseSetComapOn_iff hS hψ] at hx
  simp only [orbitTrivializationComapOn_apply, hψ g x hx.1, ht _ hx.2]

end ApplyOn

/-- The chart of the orbit projection `X → X ⧸ G` given by a chart `t` of the orbit projection of
`Y` that turns the action into multiplication on the fibre coordinate, and a continuous
equivariant map `φ : X → Y`: over the orbits that `φ` sends into the base set of `t`, it sends `x`
to its orbit together with the fibre coordinate of `φ x` in `t`. It is the chart
`orbitTrivializationComapOn` for the invariant set `univ`. -/
def orbitTrivializationComap (t : Trivialization G (Quotient.mk (orbitRel G Y)))
    (ht : ∀ y, Quotient.mk _ y ∈ t.baseSet → ∀ g : G, (t (g • y)).2 = (t y).2 * g)
    (φ : X →[G] Y) (hφ : Continuous φ) : Trivialization G (Quotient.mk (orbitRel G X)) :=
  orbitTrivializationComapOn t ht univ isOpen_univ IsFixedBlock.univ.isInvariantBlock φ
    hφ.continuousOn fun g x _ ↦ map_smul φ g x

section Apply

variable {t : Trivialization G (Quotient.mk (orbitRel G Y))}
  {ht : ∀ y, Quotient.mk _ y ∈ t.baseSet → ∀ g : G, (t (g • y)).2 = (t y).2 * g}
  {φ : X →[G] Y} {hφ : Continuous φ}

/-- The chart `orbitTrivializationComap t ht φ hφ` sends `x` to its orbit together with the fibre
coordinate of `φ x` in `t`. -/
@[simp]
theorem orbitTrivializationComap_apply (x : X) :
    orbitTrivializationComap t ht φ hφ x = (Quotient.mk (orbitRel G X) x, (t (φ x)).2) :=
  orbitTrivializationComapOn_apply x

/-- The base set of `orbitTrivializationComap t ht φ hφ` is the preimage of the base set of `t`
under the map of orbit spaces induced by `φ`. -/
@[simp]
theorem orbitTrivializationComap_baseSet :
    (orbitTrivializationComap t ht φ hφ).baseSet = φ.orbitRelQuotientMap ⁻¹' t.baseSet := by
  ext b
  induction b using Quotient.inductionOn with | h x => ?_
  rw [orbitTrivializationComap, orbitTrivializationComapOn_baseSet,
    mk_mem_orbitBaseSetComapOn_iff IsFixedBlock.univ.isInvariantBlock fun g x _ ↦ map_smul φ g x,
    mem_preimage, MulActionHom.orbitRelQuotientMap_mk, and_iff_right (mem_univ x)]

/-- The chart `orbitTrivializationComap t ht φ hφ` turns the action of `G` on `X` into
multiplication on the fibre coordinate. -/
theorem orbitTrivializationComap_apply_smul (g : G) {x : X}
    (hx : Quotient.mk _ x ∈ (orbitTrivializationComap t ht φ hφ).baseSet) :
    (orbitTrivializationComap t ht φ hφ (g • x)).2 =
      (orbitTrivializationComap t ht φ hφ x).2 * g :=
  orbitTrivializationComapOn_apply_smul g hx

end Apply

variable (A : MapFiber.Atlas G (Quotient.mk (orbitRel G Y)))
  (hA : letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G Y)) (φ : X →[G] Y)
  (hφ : Continuous φ)

/-- The atlas of the orbit projection `X → X ⧸ G` given by an atlas `A` of the orbit projection of
`Y` for which the orbit fibres of `Y` form a principal bundle, and a continuous equivariant map
`φ : X → Y`: at an orbit `b` of `X` it takes the chart `orbitTrivializationComap` of the chart of
`A` at the image of `b`. -/
def orbitAtlasComap : MapFiber.Atlas G (Quotient.mk (orbitRel G X)) :=
  MapFiber.Atlas.ofTrivAt
    (fun b ↦ orbitTrivializationComap (A.trivAt (φ.orbitRelQuotientMap b))
      (fun _ hy ↦ OrbitFiber.trivialization_apply_smul A hA (A.trivAt_mem_charts _) hy) φ hφ)
    fun b ↦ by
      rw [orbitTrivializationComap_baseSet, mem_preimage]
      exact A.mem_baseSet_trivAt _

/-- At an orbit `b` of `X`, the atlas `orbitAtlasComap A hA φ hφ` takes the chart
`orbitTrivializationComap` of the chart of `A` at the image of `b`. -/
theorem trivAt_orbitAtlasComap (b : Quotient (orbitRel G X)) :
    (orbitAtlasComap A hA φ hφ).trivAt b =
      orbitTrivializationComap (A.trivAt (φ.orbitRelQuotientMap b))
        (fun _ hy ↦ OrbitFiber.trivialization_apply_smul A hA (A.trivAt_mem_charts _) hy) φ hφ :=
  by rw [orbitAtlasComap, MapFiber.Atlas.trivAt_ofTrivAt]

/-- Every chart of `orbitAtlasComap A hA φ hφ` is a chart `orbitTrivializationComap`. -/
theorem mem_charts_orbitAtlasComap {t : Trivialization G (Quotient.mk (orbitRel G X))}
    (ht : t ∈ (orbitAtlasComap A hA φ hφ).charts) :
    ∃ (t' : Trivialization G (Quotient.mk (orbitRel G Y)))
      (ht' : ∀ y, Quotient.mk _ y ∈ t'.baseSet → ∀ g : G, (t' (g • y)).2 = (t' y).2 * g),
      orbitTrivializationComap t' ht' φ hφ = t := by
  rw [orbitAtlasComap, MapFiber.Atlas.charts_ofTrivAt] at ht
  obtain ⟨b, rfl⟩ := ht
  exact ⟨_, _, rfl⟩

/-- **A space over a principal orbit bundle is a principal orbit bundle.** Let `A` be an atlas of
the orbit projection `Y → Y ⧸ G` for which the orbit fibres of `Y` form a principal `G`-bundle,
and `φ : X → Y` a continuous equivariant map. Then the orbit fibres of `X`, with the atlas
`orbitAtlasComap A hA φ hφ`, form a principal `G`-bundle. -/
theorem principalBundle_orbitAtlasComap :
    letI := (orbitAtlasComap A hA φ hφ).fiberBundle
    PrincipalBundle G (OrbitFiber G X) :=
  (OrbitFiber.principalBundle_iff _).2 fun t ht _ hx g ↦ by
    obtain ⟨t', ht', rfl⟩ := mem_charts_orbitAtlasComap A hA φ hφ ht
    exact orbitTrivializationComap_apply_smul g hx

/-- If the orbit projection of `Y` is a principal `G`-bundle, so is the orbit projection of every
space `X` with a continuous equivariant map to `Y`. -/
theorem HasPrincipalOrbitBundle.comap (h : HasPrincipalOrbitBundle G Y) (φ : X →[G] Y)
    (hφ : Continuous φ) : HasPrincipalOrbitBundle G X :=
  let ⟨A, hA⟩ := hasPrincipalOrbitBundle_def.1 h
  .intro (orbitAtlasComap A hA φ hφ) (principalBundle_orbitAtlasComap A hA φ hφ)

/-- **The diagonal action on a product.** If the orbit projection of `X` is a principal
`G`-bundle, then so is the orbit projection of `X × X'` for the diagonal action, for any space
`X'` with a continuous action of `G`. -/
theorem HasPrincipalOrbitBundle.prod {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (h : HasPrincipalOrbitBundle G X) (X' : Type*) [TopologicalSpace X']
    [MulAction G X'] [ContinuousSMul G X'] : HasPrincipalOrbitBundle G (X × X') :=
  h.comap (MulActionHom.fst G X X') MulActionHom.continuous_fst

end SymplecticGeometry

end
