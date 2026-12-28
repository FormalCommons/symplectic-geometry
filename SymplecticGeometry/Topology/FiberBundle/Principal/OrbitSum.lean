/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitFiber
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Topology.Algebra.GroupAction.Orbit.Trivialization
import SymplecticGeometry.GroupTheory.GroupAction.Quotient
import SymplecticGeometry.Topology.Algebra.MulAction

/-!
# The orbit bundle of an action on a sum

Let a commutative group `G`, with a topology in which inversion is continuous, act continuously
on spaces `X` and `Y`, and so summandwise on `X ⊕ Y` (Mathlib's
`Mathlib.Algebra.Group.Action.Sum`; its continuity is `Sum.continuousSMul`). The orbits of
`X ⊕ Y` are those of `X` and those of `Y` (Tau Ceti's `TauCeti.MulAction.orbitRelQuotientSumEquiv`).
If the orbit projections of `X` and of `Y` are principal `G`-bundles, given in Tau Ceti's terms
by atlases for which the orbit fibres (`SymplecticGeometry.OrbitFiber`) form a
`TauCeti.PrincipalBundle`, then so is the orbit projection of `X ⊕ Y`.

A chart `t` of the orbit projection of `X`, over an open set `U` of orbits, sends `x` to
`(⟦x⟧, u x)` with `u (g • x) = u x * g` (`SymplecticGeometry.OrbitFiber.trivialization_apply_smul`).
Over the orbits of `X ⊕ Y` that come from `U`, which form an open set, the map that is `u` on the
left summand and `1` on the right one is continuous and equivariant, so Tau Ceti's
`TauCeti.orbitTrivialization` makes it a chart of the orbit projection of `X ⊕ Y`
(`SymplecticGeometry.orbitTrivializationInl`); the charts of `Y` give charts
`SymplecticGeometry.orbitTrivializationInr` in the same way. These form the atlas
`SymplecticGeometry.orbitAtlasSum`, whose charts are equivariant, so its orbit fibres form a
principal bundle by `SymplecticGeometry.OrbitFiber.principalBundle_iff`. The construction follows
that of `SymplecticGeometry.orbitAtlasComap`.

The action of `G` on itself by left multiplication has a single orbit, trivialized by the
coordinate `g ↦ g` (`SymplecticGeometry.orbitTrivializationSelf`). So the orbit projection of
`X ⊕ G`, a space that is never empty, is a principal `G`-bundle as soon as that of `X` is
(`SymplecticGeometry.exists_principalBundle_sum_self`).

## Main definitions

* `SymplecticGeometry.orbitTrivializationInl`, `SymplecticGeometry.orbitTrivializationInr`: the
  charts of the orbit projection of `X ⊕ Y` given by equivariant charts of `X` and of `Y`.
* `SymplecticGeometry.orbitAtlasSum`: the atlas of these charts.
* `SymplecticGeometry.orbitTrivializationSelf`: the global chart of the orbit projection of `G`.

## Main results

* `SymplecticGeometry.principalBundle_orbitAtlasSum`: the orbit fibres of `X ⊕ Y` form a principal
  `G`-bundle for the atlas `orbitAtlasSum`.
* `SymplecticGeometry.exists_principalBundle_sum`,
  `SymplecticGeometry.exists_principalBundle_self`,
  `SymplecticGeometry.exists_principalBundle_sum_self`: the existence statements, for `X ⊕ Y`,
  for `G` and for `X ⊕ G`.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4.
-/

public section

noncomputable section

open Bundle MulAction Set TauCeti Topology

namespace SymplecticGeometry

variable {G X Y : Type*}

section Sum

variable [CommGroup G] [MulAction G X] [MulAction G Y] [TopologicalSpace X] [TopologicalSpace Y]

/-- The quotient topology on the orbits of `X ⊕ Y` makes the orbit projection a quotient map. This
is Mathlib's `isQuotientMap_quotient_mk'`, for `Quotient.mk`, which is `Quotient.mk'` up to
unfolding. -/
private theorem isQuotientMap_mk_sum : IsQuotientMap (Quotient.mk (orbitRel G (X ⊕ Y))) :=
  isQuotientMap_quotient_mk'

variable [TopologicalSpace G] [ContinuousInv G] [ContinuousSMul G X] [ContinuousSMul G Y]

/-- The chart of the orbit projection of `X ⊕ Y` given by a chart `t` of the orbit projection of
`X` that turns the action into multiplication on the fibre coordinate: over the orbits of `X ⊕ Y`
that come from the base set of `t`, it sends `Sum.inl x` to its orbit together with the fibre
coordinate of `x` in `t`. -/
def orbitTrivializationInl (t : Trivialization G (Quotient.mk (orbitRel G X)))
    (ht : ∀ x, Quotient.mk _ x ∈ t.baseSet → ∀ g : G, (t (g • x)).2 = (t x).2 * g) :
    Trivialization G (Quotient.mk (orbitRel G (X ⊕ Y))) :=
  orbitTrivialization (MulAction.orbitRelQuotientSumEquiv ⁻¹' (Sum.inl '' t.baseSet))
    (isQuotientMap_mk_sum.isOpen_preimage.1 <| by
      rw [preimage_mk_preimage_orbitRelQuotientSumEquiv_image_inl]
      exact isOpenMap_inl _ (t.open_baseSet.preimage continuous_quot_mk))
    (Sum.elim (fun x ↦ (t x).2) fun _ ↦ 1)
    (by
      rw [preimage_mk_preimage_orbitRelQuotientSumEquiv_image_inl,
        IsEmbedding.inl.isInducing.continuousOn_image_iff, Sum.elim_comp_inl]
      exact continuous_snd.comp_continuousOn
        (t.continuousOn_toFun.mono fun x hx ↦ t.mem_source.2 hx))
    (fun g z hz ↦ by
      rw [preimage_mk_preimage_orbitRelQuotientSumEquiv_image_inl] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      rw [Sum.smul_inl, Sum.elim_inl, Sum.elim_inl, ht x hx, mul_comm])

/-- The chart of the orbit projection of `X ⊕ Y` given by a chart `t` of the orbit projection of
`Y` that turns the action into multiplication on the fibre coordinate: over the orbits of `X ⊕ Y`
that come from the base set of `t`, it sends `Sum.inr y` to its orbit together with the fibre
coordinate of `y` in `t`. -/
def orbitTrivializationInr (t : Trivialization G (Quotient.mk (orbitRel G Y)))
    (ht : ∀ y, Quotient.mk _ y ∈ t.baseSet → ∀ g : G, (t (g • y)).2 = (t y).2 * g) :
    Trivialization G (Quotient.mk (orbitRel G (X ⊕ Y))) :=
  orbitTrivialization (MulAction.orbitRelQuotientSumEquiv ⁻¹' (Sum.inr '' t.baseSet))
    (isQuotientMap_mk_sum.isOpen_preimage.1 <| by
      rw [preimage_mk_preimage_orbitRelQuotientSumEquiv_image_inr]
      exact isOpenMap_inr _ (t.open_baseSet.preimage continuous_quot_mk))
    (Sum.elim (fun _ ↦ 1) fun y ↦ (t y).2)
    (by
      rw [preimage_mk_preimage_orbitRelQuotientSumEquiv_image_inr,
        IsEmbedding.inr.isInducing.continuousOn_image_iff, Sum.elim_comp_inr]
      exact continuous_snd.comp_continuousOn
        (t.continuousOn_toFun.mono fun y hy ↦ t.mem_source.2 hy))
    (fun g z hz ↦ by
      rw [preimage_mk_preimage_orbitRelQuotientSumEquiv_image_inr] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [Sum.smul_inr, Sum.elim_inr, Sum.elim_inr, ht y hy, mul_comm])

section Apply

variable {t : Trivialization G (Quotient.mk (orbitRel G X))}
  {ht : ∀ x, Quotient.mk _ x ∈ t.baseSet → ∀ g : G, (t (g • x)).2 = (t x).2 * g}
  {s : Trivialization G (Quotient.mk (orbitRel G Y))}
  {hs : ∀ y, Quotient.mk _ y ∈ s.baseSet → ∀ g : G, (s (g • y)).2 = (s y).2 * g}

variable (Y) in
/-- The chart `orbitTrivializationInl t ht` sends `Sum.inl x` to its orbit together with the fibre
coordinate of `x` in `t`. -/
@[simp]
theorem orbitTrivializationInl_apply_inl (x : X) :
    orbitTrivializationInl (Y := Y) t ht (Sum.inl x) =
      (Quotient.mk (orbitRel G (X ⊕ Y)) (Sum.inl x), (t x).2) :=
  orbitTrivialization_apply _

variable (X) in
/-- The chart `orbitTrivializationInr s hs` sends `Sum.inr y` to its orbit together with the fibre
coordinate of `y` in `s`. -/
@[simp]
theorem orbitTrivializationInr_apply_inr (y : Y) :
    orbitTrivializationInr (X := X) s hs (Sum.inr y) =
      (Quotient.mk (orbitRel G (X ⊕ Y)) (Sum.inr y), (s y).2) :=
  orbitTrivialization_apply _

variable (Y) in
/-- The base set of `orbitTrivializationInl t ht` is the set of orbits of `X ⊕ Y` that come from
the base set of `t`. -/
@[simp]
theorem orbitTrivializationInl_baseSet :
    (orbitTrivializationInl (Y := Y) t ht).baseSet =
      MulAction.orbitRelQuotientSumEquiv ⁻¹' (Sum.inl '' t.baseSet) :=
  orbitTrivialization_baseSet

variable (X) in
/-- The base set of `orbitTrivializationInr s hs` is the set of orbits of `X ⊕ Y` that come from
the base set of `s`. -/
@[simp]
theorem orbitTrivializationInr_baseSet :
    (orbitTrivializationInr (X := X) s hs).baseSet =
      MulAction.orbitRelQuotientSumEquiv ⁻¹' (Sum.inr '' s.baseSet) :=
  orbitTrivialization_baseSet

variable (Y) in
/-- The chart `orbitTrivializationInl t ht` turns the action of `G` on `X ⊕ Y` into
multiplication on the fibre coordinate. -/
theorem orbitTrivializationInl_apply_smul (g : G) {z : X ⊕ Y}
    (hz : Quotient.mk _ z ∈ (orbitTrivializationInl (Y := Y) t ht).baseSet) :
    (orbitTrivializationInl t ht (g • z)).2 = (orbitTrivializationInl t ht z).2 * g := by
  rw [orbitTrivializationInl_baseSet, ← mem_preimage,
    preimage_mk_preimage_orbitRelQuotientSumEquiv_image_inl] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [Sum.smul_inl, orbitTrivializationInl_apply_inl, orbitTrivializationInl_apply_inl, ht x hx]

variable (X) in
/-- The chart `orbitTrivializationInr s hs` turns the action of `G` on `X ⊕ Y` into
multiplication on the fibre coordinate. -/
theorem orbitTrivializationInr_apply_smul (g : G) {z : X ⊕ Y}
    (hz : Quotient.mk _ z ∈ (orbitTrivializationInr (X := X) s hs).baseSet) :
    (orbitTrivializationInr s hs (g • z)).2 = (orbitTrivializationInr s hs z).2 * g := by
  rw [orbitTrivializationInr_baseSet, ← mem_preimage,
    preimage_mk_preimage_orbitRelQuotientSumEquiv_image_inr] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [Sum.smul_inr, orbitTrivializationInr_apply_inr, orbitTrivializationInr_apply_inr, hs y hy]

end Apply

variable (A : MapFiber.Atlas G (Quotient.mk (orbitRel G X)))
  (hA : letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X))
  (B : MapFiber.Atlas G (Quotient.mk (orbitRel G Y)))
  (hB : letI := B.fiberBundle; PrincipalBundle G (OrbitFiber G Y))

/-- The atlas of the orbit projection of `X ⊕ Y` given by atlases `A` and `B` of the orbit
projections of `X` and `Y` for which the orbit fibres form principal bundles: at an orbit that
comes from an orbit `a` of `X` it takes the chart `orbitTrivializationInl` of the chart of `A` at
`a`, and at an orbit that comes from an orbit `c` of `Y` the chart `orbitTrivializationInr` of the
chart of `B` at `c`. -/
def orbitAtlasSum : MapFiber.Atlas G (Quotient.mk (orbitRel G (X ⊕ Y))) :=
  MapFiber.Atlas.ofTrivAt
    (fun b ↦ Sum.elim
      (fun a ↦ orbitTrivializationInl (A.trivAt a)
        (fun _ hx ↦ OrbitFiber.trivialization_apply_smul A hA (A.trivAt_mem_charts _) hx))
      (fun c ↦ orbitTrivializationInr (B.trivAt c)
        (fun _ hy ↦ OrbitFiber.trivialization_apply_smul B hB (B.trivAt_mem_charts _) hy))
      (MulAction.orbitRelQuotientSumEquiv b))
    fun b ↦ by
      rcases h : MulAction.orbitRelQuotientSumEquiv b with a | c
      · rw [Sum.elim_inl, orbitTrivializationInl_baseSet, mem_preimage, h]
        exact mem_image_of_mem _ (A.mem_baseSet_trivAt a)
      · rw [Sum.elim_inr, orbitTrivializationInr_baseSet, mem_preimage, h]
        exact mem_image_of_mem _ (B.mem_baseSet_trivAt c)

/-- At an orbit `b` of `X ⊕ Y`, the atlas `orbitAtlasSum A hA B hB` takes the chart
`orbitTrivializationInl` of the chart of `A` at `a` if `b` comes from an orbit `a` of `X`, and the
chart `orbitTrivializationInr` of the chart of `B` at `c` if `b` comes from an orbit `c` of `Y`. -/
theorem trivAt_orbitAtlasSum (b : Quotient (orbitRel G (X ⊕ Y))) :
    (orbitAtlasSum A hA B hB).trivAt b = Sum.elim
      (fun a ↦ orbitTrivializationInl (A.trivAt a)
        (fun _ hx ↦ OrbitFiber.trivialization_apply_smul A hA (A.trivAt_mem_charts _) hx))
      (fun c ↦ orbitTrivializationInr (B.trivAt c)
        (fun _ hy ↦ OrbitFiber.trivialization_apply_smul B hB (B.trivAt_mem_charts _) hy))
      (MulAction.orbitRelQuotientSumEquiv b) := by
  rw [orbitAtlasSum, MapFiber.Atlas.trivAt_ofTrivAt]

/-- Every chart of `orbitAtlasSum A hA B hB` is a chart `orbitTrivializationInl` or a chart
`orbitTrivializationInr`. -/
theorem mem_charts_orbitAtlasSum {t : Trivialization G (Quotient.mk (orbitRel G (X ⊕ Y)))}
    (ht : t ∈ (orbitAtlasSum A hA B hB).charts) :
    (∃ (t' : Trivialization G (Quotient.mk (orbitRel G X)))
        (ht' : ∀ x, Quotient.mk _ x ∈ t'.baseSet → ∀ g : G, (t' (g • x)).2 = (t' x).2 * g),
        orbitTrivializationInl t' ht' = t) ∨
      ∃ (s : Trivialization G (Quotient.mk (orbitRel G Y)))
        (hs : ∀ y, Quotient.mk _ y ∈ s.baseSet → ∀ g : G, (s (g • y)).2 = (s y).2 * g),
        orbitTrivializationInr s hs = t := by
  rw [orbitAtlasSum, MapFiber.Atlas.charts_ofTrivAt] at ht
  obtain ⟨b, rfl⟩ := ht
  beta_reduce
  rcases MulAction.orbitRelQuotientSumEquiv b with a | c
  · rw [Sum.elim_inl]
    exact Or.inl ⟨_, _, rfl⟩
  · rw [Sum.elim_inr]
    exact Or.inr ⟨_, _, rfl⟩

/-- **The orbit bundle of a sum.** Let `A` and `B` be atlases of the orbit projections of `X` and
`Y` for which their orbit fibres form principal `G`-bundles. Then the orbit fibres of `X ⊕ Y`,
with the atlas `orbitAtlasSum A hA B hB`, form a principal `G`-bundle. -/
theorem principalBundle_orbitAtlasSum :
    letI := (orbitAtlasSum A hA B hB).fiberBundle
    PrincipalBundle G (OrbitFiber G (X ⊕ Y)) :=
  (OrbitFiber.principalBundle_iff _).2 fun t ht _ hz g ↦ by
    rcases mem_charts_orbitAtlasSum A hA B hB ht with ⟨t', ht', rfl⟩ | ⟨s, hs, rfl⟩
    · exact orbitTrivializationInl_apply_smul Y g hz
    · exact orbitTrivializationInr_apply_smul X g hz

/-- If the orbit projections of `X` and of `Y` are principal `G`-bundles, so is the orbit
projection of `X ⊕ Y`. -/
theorem exists_principalBundle_sum
    (hX : ∃ A : MapFiber.Atlas G (Quotient.mk (orbitRel G X)),
      letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X))
    (hY : ∃ B : MapFiber.Atlas G (Quotient.mk (orbitRel G Y)),
      letI := B.fiberBundle; PrincipalBundle G (OrbitFiber G Y)) :
    ∃ A : MapFiber.Atlas G (Quotient.mk (orbitRel G (X ⊕ Y))),
      letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G (X ⊕ Y)) := by
  obtain ⟨A, hA⟩ := hX
  obtain ⟨B, hB⟩ := hY
  exact ⟨orbitAtlasSum A hA B hB, principalBundle_orbitAtlasSum A hA B hB⟩

end Sum

section Self

section Group

variable (G) [Group G] [TopologicalSpace G] [ContinuousMul G] [ContinuousInv G]

/-- The global chart of the orbit projection of `G`, acting on itself by left multiplication:
it sends `g` to its orbit, the only one, together with the coordinate `g`. -/
def orbitTrivializationSelf : Trivialization G (Quotient.mk (orbitRel G G)) :=
  orbitTrivialization univ isOpen_univ id continuousOn_id fun g h _ ↦ smul_eq_mul g h

/-- The chart `orbitTrivializationSelf G` sends `g` to its orbit together with `g`. -/
@[simp]
theorem orbitTrivializationSelf_apply (g : G) :
    orbitTrivializationSelf G g = (Quotient.mk (orbitRel G G) g, g) :=
  orbitTrivialization_apply g

/-- The chart `orbitTrivializationSelf G` is defined over the whole orbit space. -/
@[simp]
theorem orbitTrivializationSelf_baseSet : (orbitTrivializationSelf G).baseSet = univ :=
  orbitTrivialization_baseSet

end Group

variable (G) [CommGroup G] [TopologicalSpace G] [ContinuousMul G] [ContinuousInv G]

/-- The orbit projection of a commutative group acting on itself by left multiplication is a
principal bundle, for the atlas whose only chart is `orbitTrivializationSelf G`. -/
theorem exists_principalBundle_self :
    ∃ A : MapFiber.Atlas G (Quotient.mk (orbitRel G G)),
      letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G G) :=
  ⟨MapFiber.Atlas.ofTrivAt (fun _ ↦ orbitTrivializationSelf G) fun b ↦ by
      rw [orbitTrivializationSelf_baseSet]
      exact mem_univ b,
    (OrbitFiber.principalBundle_iff _).2 fun t ht h _ g ↦ by
      rw [MapFiber.Atlas.charts_ofTrivAt] at ht
      obtain ⟨_, rfl⟩ := ht
      rw [orbitTrivializationSelf_apply, orbitTrivializationSelf_apply, smul_eq_mul, mul_comm]⟩

variable [MulAction G X] [TopologicalSpace X] [ContinuousSMul G X] in
/-- **The orbit bundle of `X ⊕ G`.** If the orbit projection of `X` is a principal `G`-bundle,
then so is the orbit projection of `X ⊕ G`, on which `G` acts on `X` and by left multiplication
on itself. -/
theorem exists_principalBundle_sum_self
    (h : ∃ A : MapFiber.Atlas G (Quotient.mk (orbitRel G X)),
      letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G X)) :
    ∃ A : MapFiber.Atlas G (Quotient.mk (orbitRel G (X ⊕ G))),
      letI := A.fiberBundle; PrincipalBundle G (OrbitFiber G (X ⊕ G)) :=
  exists_principalBundle_sum h (exists_principalBundle_self G)

end Self

end SymplecticGeometry

end
