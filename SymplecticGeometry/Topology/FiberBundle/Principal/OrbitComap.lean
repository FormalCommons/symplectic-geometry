/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitFiber
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.Topology.Algebra.GroupAction.Orbit.Trivialization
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
of the orbit projection of `X` (`SymplecticGeometry.orbitTrivializationComap`). These charts form
the atlas `SymplecticGeometry.orbitAtlasComap`, and they are equivariant, so the orbit fibres of
`X` form a principal bundle (`SymplecticGeometry.principalBundle_orbitAtlasComap`). The proof that
they form a principal bundle repeats that of `SymplecticGeometry.principalBundle_milnorOrbitAtlas`
for the charts given by Milnor labels.

The main example is the diagonal action on a product `X × X'` with `φ = Prod.fst`
(`SymplecticGeometry.exists_principalBundle_prod`): the space of the product of two circle
MF-sets of Pardon [Pardon2016, §8.7] is of this kind, and needs only that the first factor has a
principal orbit bundle.

## Main definitions

* `SymplecticGeometry.orbitTrivializationComap`: the chart of the orbit projection of `X` given
  by an equivariant chart of the orbit projection of `Y` and a continuous equivariant map
  `X → Y`.
* `SymplecticGeometry.orbitAtlasComap`: the atlas of these charts.

## Main results

* `SymplecticGeometry.OrbitFiber.trivialization_apply_smul`: the charts of a principal orbit
  bundle are equivariant, read on points of the space.
* `SymplecticGeometry.principalBundle_orbitAtlasComap`: the orbit fibres of `X` form a principal
  `G`-bundle for the atlas `orbitAtlasComap`.
* `SymplecticGeometry.exists_principalBundle_comap`,
  `SymplecticGeometry.exists_principalBundle_prod`: the existence statements, for an equivariant
  map and for the diagonal action on a product.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open Bundle MulAction MulOpposite Set TauCeti

namespace SymplecticGeometry

variable {G X Y : Type*} [CommGroup G] [TopologicalSpace G] [MulAction G X] [MulAction G Y]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- The charts of an atlas of the orbit projection `Y → Y ⧸ G` for which the orbit fibres form a
principal `G`-bundle turn the action of `G` on `Y` into multiplication on the fibre
coordinate. -/
theorem OrbitFiber.trivialization_apply_smul (A : MapFiber.Atlas G (Quotient.mk (orbitRel G Y)))
    (hA : letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G Y))
    {t : Trivialization G (Quotient.mk (orbitRel G Y))} (ht : t ∈ A.charts) {y : Y}
    (hy : Quotient.mk _ y ∈ t.baseSet) (g : G) : (t (g • y)).2 = (t y).2 * g := by
  let := A.fiberBundle
  have : MemTrivializationAtlas t.toMapFiber := ⟨(A.mem_trivializationAtlas_iff _).2 ⟨t, ht, rfl⟩⟩
  have h := t.toMapFiber.snd_apply_smul (by rwa [t.toMapFiber_baseSet])
    (⟨y, rfl⟩ : OrbitFiber G Y (Quotient.mk _ y)) g
  simpa only [Trivialization.toMapFiber_apply, MapFiber.totalSpaceHomeomorph_apply,
    OrbitFiber.coe_op_smul] using h

variable [ContinuousInv G] [ContinuousSMul G X]

/-- The chart of the orbit projection `X → X ⧸ G` given by a chart `t` of the orbit projection of
`Y` that turns the action into multiplication on the fibre coordinate, and a continuous
equivariant map `φ : X → Y`: over the orbits that `φ` sends into the base set of `t`, it sends `x`
to its orbit together with the fibre coordinate of `φ x` in `t`. -/
def orbitTrivializationComap (t : Trivialization G (Quotient.mk (orbitRel G Y)))
    (ht : ∀ y, Quotient.mk _ y ∈ t.baseSet → ∀ g : G, (t (g • y)).2 = (t y).2 * g)
    (φ : X →[G] Y) (hφ : Continuous φ) : Trivialization G (Quotient.mk (orbitRel G X)) :=
  orbitTrivialization (φ.orbitRelQuotientMap ⁻¹' t.baseSet)
    (t.open_baseSet.preimage (φ.continuous_orbitRelQuotientMap hφ)) (fun x ↦ (t (φ x)).2)
    (by
      refine (continuous_snd.comp_continuousOn t.continuousOn_toFun).comp hφ.continuousOn
        fun x hx ↦ ?_
      simp only [mem_preimage, MulActionHom.orbitRelQuotientMap_mk] at hx
      exact t.mem_source.2 hx)
    (fun g x hx ↦ by
      simp only [mem_preimage, MulActionHom.orbitRelQuotientMap_mk] at hx
      rw [map_smul, ht _ hx, mul_comm])

section Apply

variable {t : Trivialization G (Quotient.mk (orbitRel G Y))}
  {ht : ∀ y, Quotient.mk _ y ∈ t.baseSet → ∀ g : G, (t (g • y)).2 = (t y).2 * g}
  {φ : X →[G] Y} {hφ : Continuous φ}

/-- The chart `orbitTrivializationComap t ht φ hφ` sends `x` to its orbit together with the fibre
coordinate of `φ x` in `t`. -/
@[simp]
theorem orbitTrivializationComap_apply (x : X) :
    orbitTrivializationComap t ht φ hφ x = (Quotient.mk (orbitRel G X) x, (t (φ x)).2) :=
  orbitTrivialization_apply x

/-- The base set of `orbitTrivializationComap t ht φ hφ` is the preimage of the base set of `t`
under the map of orbit spaces induced by `φ`. -/
@[simp]
theorem orbitTrivializationComap_baseSet :
    (orbitTrivializationComap t ht φ hφ).baseSet = φ.orbitRelQuotientMap ⁻¹' t.baseSet :=
  orbitTrivialization_baseSet

/-- The chart `orbitTrivializationComap t ht φ hφ` turns the action of `G` on `X` into
multiplication on the fibre coordinate. -/
theorem orbitTrivializationComap_apply_smul (g : G) {x : X}
    (hx : Quotient.mk _ x ∈ (orbitTrivializationComap t ht φ hφ).baseSet) :
    (orbitTrivializationComap t ht φ hφ (g • x)).2 =
      (orbitTrivializationComap t ht φ hφ x).2 * g := by
  rw [orbitTrivializationComap_baseSet, mem_preimage, MulActionHom.orbitRelQuotientMap_mk] at hx
  simp only [orbitTrivializationComap_apply, map_smul, ht _ hx]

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
  letI := toMulOpposite G X
  (orbitAtlasComap A hA φ hφ).principalBundle quotientMk_toMulOpposite_smul
    fun t ht x hx g ↦ by
      obtain ⟨t', ht', rfl⟩ := mem_charts_orbitAtlasComap A hA φ hφ ht
      rw [toMulOpposite_op_smul]
      exact orbitTrivializationComap_apply_smul g hx

/-- If the orbit projection of `Y` is a principal `G`-bundle, so is the orbit projection of every
space `X` with a continuous equivariant map to `Y`. -/
theorem exists_principalBundle_comap (φ : X →[G] Y) (hφ : Continuous φ)
    (h : ∃ A : MapFiber.Atlas G (Quotient.mk (orbitRel G Y)),
      letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G Y)) :
    ∃ A : MapFiber.Atlas G (Quotient.mk (orbitRel G X)),
      letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨orbitAtlasComap A hA φ hφ, principalBundle_orbitAtlasComap A hA φ hφ⟩

/-- **The diagonal action on a product.** If the orbit projection of `X` is a principal
`G`-bundle, then so is the orbit projection of `X × X'` for the diagonal action, for any space
`X'` with a continuous action of `G`. -/
theorem exists_principalBundle_prod {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (X' : Type*) [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
    (h : ∃ A : MapFiber.Atlas G (Quotient.mk (orbitRel G X)),
      letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X)) :
    ∃ A : MapFiber.Atlas G (Quotient.mk (orbitRel G (X × X'))),
      letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G (X × X')) :=
  exists_principalBundle_comap (MulActionHom.fst G X X') continuous_fst h

end SymplecticGeometry

end
