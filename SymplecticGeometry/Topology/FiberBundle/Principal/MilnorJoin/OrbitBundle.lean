/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Group.Action.Opposite
public import TauCeti.Topology.Algebra.GroupAction.OrbitTrivialization
public import TauCeti.Topology.FiberBundle.MapFiber
public import SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.LeftAction
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Orbit spaces of spaces over Milnor's total space

Let a commutative group `G`, with a topology in which inversion is continuous, act continuously
on a space `X`, and let `f : X → TauCeti.MilnorTotalSpace G` be a continuous equivariant map, for
the left action of `G` on Milnor's total space that multiplies the vertex labels
(`TauCeti.MilnorTotalSpace.instMulActionOfComm`). Then the projection `X → X ⧸ G` to the orbit
space is a principal `G`-bundle. Over the open set of orbits whose points have positive `i`-th
Milnor weight under `f`, the `i`-th label `x ↦ label i (f x)` is equivariant, and so trivializes
the projection there (`TauCeti.orbitTrivialization`). This repeats, for `X` in place of
`MilnorTotalSpace G` and with labels read through `f`, the charts
`TauCeti.milnorTrivialization` of Milnor's universal bundle, whose fibres are trivialized by the
same labels. The standard example is the Borel construction: `X = Y × MilnorTotalSpace G` with
the diagonal action and `f` the second projection.

The principal bundle is stated in Tau Ceti's terms. The fibres of the projection,
`TauCeti.MapFiber`, form a fibre bundle by the atlas `SymplecticGeometry.milnorOrbitAtlas` of these
charts (`TauCeti.MapFiber.Atlas.fiberBundle`); a principal bundle has a right action, which is
the action of `G` itself read through `MulOpposite.opMulEquiv` (`MulAction.toMulOpposite`, from
`SymplecticGeometry.Algebra.Group.Action.Opposite`), since `G` is commutative; and the charts are
equivariant for it (`TauCeti.MapFiber.Atlas.principalBundle`). The orbit projection preserves
this right action (`MulAction.quotientMk_toMulOpposite_smul`, from the same file), so it restricts
to the fibres. The family of fibres `SymplecticGeometry.OrbitFiber G X` carries this restricted
action as an instance, so that statements about the principal bundle need only the fibre bundle
structure of the atlas as a local instance. Tau Ceti's `TauCeti.orbitRelFiber` is the analogous
family for a group that need not be commutative; it lives on a type copy of `X`, with the right
action `x · g = g⁻¹ • x`, and so is not the family of fibres of `Quotient.mk (orbitRel G X)` that
the charts here trivialize.

## Main definitions and results

* `SymplecticGeometry.OrbitFiber`: the fibres of the orbit projection `X → X ⧸ G`, with the right
  action of `G` as an instance, by which `g : Gᵐᵒᵖ` acts as `unop g` acts on `X`
  (`SymplecticGeometry.OrbitFiber.coe_smul`, `SymplecticGeometry.OrbitFiber.coe_op_smul`).
* `SymplecticGeometry.milnorOrbitBaseSet`: the open set of orbits with positive `i`-th weight.
* `SymplecticGeometry.milnorOrbitTrivialization`: the chart over it.
* `SymplecticGeometry.milnorOrbitAtlas`: the atlas of these charts, which at an orbit takes the
  chart of the least index at which the orbit has positive weight (`trivAt_milnorOrbitAtlas`).
* `SymplecticGeometry.principalBundle_milnorOrbitAtlas`: the fibres of the orbit projection form
  a principal `G`-bundle.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4.
-/

public section

noncomputable section

open Bundle MulAction MulOpposite Set TauCeti

namespace SymplecticGeometry

variable {G X : Type*} [CommGroup G] [MulAction G X] {f : X → MilnorTotalSpace G}

variable (G X) in
/-- The fibres of the orbit projection `X → X ⧸ G` of an action of a commutative group `G`: the
fibre over an orbit is the orbit itself, as a subtype of `X`. It carries, as an instance, the
right action of `G` by `op g • x = g • x`. -/
abbrev OrbitFiber : Quotient (orbitRel G X) → Type _ :=
  MapFiber (Quotient.mk (orbitRel G X))

/-- The right action of a commutative group `G` on the fibres of the orbit projection
`X → X ⧸ G`, by `op g • x = g • x`. -/
instance (b : Quotient (orbitRel G X)) : MulAction Gᵐᵒᵖ (OrbitFiber G X b) :=
  letI := toMulOpposite G X
  MapFiber.mulAction quotientMk_toMulOpposite_smul b

/-- On the fibres of the orbit projection, `g : Gᵐᵒᵖ` acts as `unop g` acts on `X`. -/
@[simp high] theorem OrbitFiber.coe_smul {b : Quotient (orbitRel G X)} (g : Gᵐᵒᵖ)
    (x : OrbitFiber G X b) : ((g • x : OrbitFiber G X b) : X) = g.unop • (x : X) := by
  simp [toMulOpposite_smul_def]

/-- On the fibres of the orbit projection, `G` acts on the right as it acts on `X`. -/
theorem OrbitFiber.coe_op_smul {b : Quotient (orbitRel G X)} (g : G) (x : OrbitFiber G X b) :
    ((op g • x : OrbitFiber G X b) : X) = g • (x : X) := by
  simp only [OrbitFiber.coe_smul, unop_op]

variable (f) in
/-- The set of orbits of `X` whose points have positive `i`-th Milnor weight under `f`: the image
of `f ⁻¹' coordSet G i` in the orbit space. -/
def milnorOrbitBaseSet (i : ℕ) : Set (Quotient (orbitRel G X)) :=
  Quotient.mk _ '' (f ⁻¹' MilnorTotalSpace.coordSet G i)

theorem milnorOrbitBaseSet_def (i : ℕ) :
    milnorOrbitBaseSet f i = Quotient.mk _ '' (f ⁻¹' MilnorTotalSpace.coordSet G i) :=
  (rfl)

/-- For an equivariant `f`, the orbit of `x` lies in `milnorOrbitBaseSet f i` if and only if
`f x` has positive `i`-th weight. -/
theorem mk_mem_milnorOrbitBaseSet_iff (hf_smul : ∀ (g : G) (x : X), f (g • x) = g • f x)
    {i : ℕ} {x : X} :
    Quotient.mk (orbitRel G X) x ∈ milnorOrbitBaseSet f i ↔
      f x ∈ MilnorTotalSpace.coordSet G i := by
  rw [milnorOrbitBaseSet_def]
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  obtain ⟨g, rfl⟩ := MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 hyx.symm
  rwa [mem_preimage, hf_smul, MilnorTotalSpace.smul_mem_coordSet_iff'] at hy

/-- For an equivariant `f`, the preimage of `milnorOrbitBaseSet f i` in `X` is
`f ⁻¹' coordSet G i`. -/
theorem preimage_milnorOrbitBaseSet (hf_smul : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (i : ℕ) :
    Quotient.mk (orbitRel G X) ⁻¹' milnorOrbitBaseSet f i = f ⁻¹' MilnorTotalSpace.coordSet G i :=
  ext fun _ ↦ mk_mem_milnorOrbitBaseSet_iff hf_smul

variable [TopologicalSpace G] [TopologicalSpace X]

/-- For a continuous equivariant `f`, the set `milnorOrbitBaseSet f i` of orbits is open. -/
theorem isOpen_milnorOrbitBaseSet (hf : Continuous f)
    (hf_smul : ∀ (g : G) (x : X), f (g • x) = g • f x) (i : ℕ) :
    IsOpen (milnorOrbitBaseSet f i) := by
  have h : IsOpen (Quotient.mk (orbitRel G X) ⁻¹' milnorOrbitBaseSet f i) := by
    rw [preimage_milnorOrbitBaseSet hf_smul]
    exact (MilnorTotalSpace.isOpen_coordSet i).preimage hf
  exact isQuotientMap_quotient_mk'.isOpen_preimage.1 h

variable [ContinuousInv G] [ContinuousSMul G X]

variable (f) in
/-- The chart of the orbit projection `X → X ⧸ G` over the orbits with positive `i`-th weight
under `f`: it sends `x` to its orbit together with the `i`-th label of `f x`. -/
def milnorOrbitTrivialization (hf : Continuous f)
    (hf_smul : ∀ (g : G) (x : X), f (g • x) = g • f x) (i : ℕ) :
    Trivialization G (Quotient.mk (orbitRel G X)) :=
  orbitTrivialization (milnorOrbitBaseSet f i) (isOpen_milnorOrbitBaseSet hf hf_smul i)
    (fun x ↦ MilnorTotalSpace.label i (f x))
    (by
      rw [preimage_milnorOrbitBaseSet hf_smul]
      exact (MilnorTotalSpace.continuousOn_label i).comp hf.continuousOn fun _ hx ↦ hx)
    (fun g x hx ↦ by
      rw [preimage_milnorOrbitBaseSet hf_smul] at hx
      rw [hf_smul, MilnorTotalSpace.label_smul g hx])

variable {hf : Continuous f} {hf_smul : ∀ (g : G) (x : X), f (g • x) = g • f x}

/-- The chart `milnorOrbitTrivialization f hf hf_smul i` sends `x` to its orbit and the `i`-th
label of `f x`. -/
@[simp]
theorem milnorOrbitTrivialization_apply (i : ℕ) (x : X) :
    milnorOrbitTrivialization f hf hf_smul i x =
      (Quotient.mk (orbitRel G X) x, MilnorTotalSpace.label i (f x)) :=
  orbitTrivialization_apply x

/-- The base of the chart of index `i` is the set of orbits with positive `i`-th weight. -/
@[simp]
theorem milnorOrbitTrivialization_baseSet (i : ℕ) :
    (milnorOrbitTrivialization f hf hf_smul i).baseSet = milnorOrbitBaseSet f i :=
  orbitTrivialization_baseSet

/-- The chart `milnorOrbitTrivialization` turns the action of `G` on `X` into multiplication on
the fibre coordinate. -/
theorem milnorOrbitTrivialization_apply_smul (i : ℕ) (g : G) {x : X}
    (hx : Quotient.mk (orbitRel G X) x ∈ milnorOrbitBaseSet f i) :
    (milnorOrbitTrivialization f hf hf_smul i (g • x)).2 =
      (milnorOrbitTrivialization f hf hf_smul i x).2 * g := by
  rw [milnorOrbitTrivialization, orbitTrivialization_apply_smul g hx, mul_comm]

variable (f) in
/-- The atlas of the orbit projection `X → X ⧸ G` formed by the charts
`milnorOrbitTrivialization f hf hf_smul i`; at an orbit it chooses the chart of the least `i` at
which the orbit has positive weight. -/
def milnorOrbitAtlas (hf : Continuous f) (hf_smul : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    MapFiber.Atlas G (Quotient.mk (orbitRel G X)) := by
  classical
  exact MapFiber.Atlas.ofTrivAt
    (fun b ↦ milnorOrbitTrivialization f hf hf_smul
      (Nat.find (MilnorTotalSpace.exists_weight_pos (f b.out))))
    fun b ↦ by
      have h := (mk_mem_milnorOrbitBaseSet_iff hf_smul).2 <| MilnorTotalSpace.mem_coordSet_iff.2
        (Nat.find_spec (MilnorTotalSpace.exists_weight_pos (f b.out)))
      rwa [Quotient.out_eq, ← milnorOrbitTrivialization_baseSet (hf := hf)] at h

open scoped Classical in
/-- At an orbit `b`, the atlas `milnorOrbitAtlas` takes the chart of the least index `i` at which
`f b.out` has positive `i`-th weight. -/
theorem trivAt_milnorOrbitAtlas (b : Quotient (orbitRel G X)) :
    (milnorOrbitAtlas f hf hf_smul).trivAt b = milnorOrbitTrivialization f hf hf_smul
      (Nat.find (MilnorTotalSpace.exists_weight_pos (f b.out))) := by
  rw [milnorOrbitAtlas, MapFiber.Atlas.trivAt_ofTrivAt]

/-- Every chart of `milnorOrbitAtlas` is one of the charts `milnorOrbitTrivialization`. -/
theorem mem_charts_milnorOrbitAtlas {t : Trivialization G (Quotient.mk (orbitRel G X))}
    (ht : t ∈ (milnorOrbitAtlas f hf hf_smul).charts) :
    ∃ i, milnorOrbitTrivialization f hf hf_smul i = t := by
  rw [milnorOrbitAtlas, MapFiber.Atlas.charts_ofTrivAt] at ht
  obtain ⟨b, rfl⟩ := ht
  exact ⟨_, rfl⟩

variable (f hf hf_smul) in
/-- **A space over Milnor's total space is a principal bundle over its orbit space.** For a
continuous action on `X` of a commutative group `G` with continuous inversion, and a continuous
equivariant map `f : X → MilnorTotalSpace G`, the fibres of the orbit projection `X → X ⧸ G`,
with the atlas `milnorOrbitAtlas f hf hf_smul` and with `G` acting on the right as it acts on the
left (the instance on `OrbitFiber G X`), form a principal `G`-bundle. -/
theorem principalBundle_milnorOrbitAtlas :
    letI := (milnorOrbitAtlas f hf hf_smul).fiberBundle
    PrincipalBundle G (OrbitFiber G X) :=
  letI := toMulOpposite G X
  (milnorOrbitAtlas f hf hf_smul).principalBundle quotientMk_toMulOpposite_smul fun t ht x hx g ↦ by
    obtain ⟨i, rfl⟩ := mem_charts_milnorOrbitAtlas ht
    rw [milnorOrbitTrivialization_baseSet] at hx
    rw [toMulOpposite_op_smul]
    exact milnorOrbitTrivialization_apply_smul i g hx

end SymplecticGeometry

end
