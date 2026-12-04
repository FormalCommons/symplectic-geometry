/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction

/-!
# Pseudoholomorphic maps into open subsets

Tau Ceti restricts a smooth almost complex structure `L` on `Y` to an open subset `U` as
`L.restrictOpen U`, and shows that the inclusion of `U` is pseudoholomorphic
(`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_subtype_val`). Its differentials are
injective (`TauCeti.Manifold.mfderiv_subtype_val_injective`), so by Tau Ceti's
`TauCeti.IsPseudoholomorphicAt.of_comp` a map `u` into `U` is pseudoholomorphic into
`L.restrictOpen U` exactly when `Subtype.val ∘ u` is pseudoholomorphic into `L`.

## Main results

* `TauCeti.isPseudoholomorphicAt_restrictOpen_iff`: a map into an open subset `U` is
  pseudoholomorphic at a point into `L.restrictOpen U` exactly when its composite with the
  inclusion of `U` is pseudoholomorphic there into `L`.
* `TauCeti.IsPseudoholomorphicOn.mapsToRestrict`: a map pseudoholomorphic on an open subset `U`
  that sends `U` into an open subset `V` restricts to a pseudoholomorphic map from `U` to `V`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 2.1
-/

public section

open scoped ContDiff

namespace TauCeti

variable {E H X E' H' Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I (⊤ : ℕ∞) X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
  [IsManifold I' (⊤ : ℕ∞) Y]
  {J : SmoothAlmostComplexStructure I X} {L : SmoothAlmostComplexStructure I' Y} {u : X → Y}
  {x : X}

/-- A map `u` into an open subset `U` is pseudoholomorphic at `x` into the restriction
`L.restrictOpen U` exactly when its composition with the inclusion of `U` is pseudoholomorphic at
`x` into `L`. -/
@[simp]
theorem isPseudoholomorphicAt_restrictOpen_iff {U : TopologicalSpace.Opens Y} {u : X → U} :
    IsPseudoholomorphicAt J (L.restrictOpen U) u x ↔
      IsPseudoholomorphicAt J L (Subtype.val ∘ u) x :=
  ⟨fun h ↦ (isPseudoholomorphic_iff.1 (L.isPseudoholomorphic_subtype_val U) (u x)).comp h,
    fun h ↦ h.of_comp (isPseudoholomorphic_iff.1 (L.isPseudoholomorphic_subtype_val U) (u x))
      (Manifold.mfderiv_subtype_val_injective (u x))
      (Manifold.mdifferentiableAt_subtype_val_comp_iff.1 h.mdifferentiableAt)⟩

/-- A map `u` pseudoholomorphic from `J` to `L` on an open subset `U` that sends `U` into an open
subset `V` restricts to a map `U → V` pseudoholomorphic from `J.restrictOpen U` to
`L.restrictOpen V`. -/
theorem IsPseudoholomorphicOn.mapsToRestrict {U : TopologicalSpace.Opens X}
    {V : TopologicalSpace.Opens Y} (hu : IsPseudoholomorphicOn J L u U) (h : Set.MapsTo u U V) :
    IsPseudoholomorphic (J.restrictOpen U) (L.restrictOpen V) (h.restrict u U V) :=
  isPseudoholomorphic_iff.2 fun x ↦ isPseudoholomorphicAt_restrictOpen_iff.2 <| by
    rw [Set.MapsTo.restrict_commutes]
    exact ((isPseudoholomorphicOn_iff.1 hu x x.property).isPseudoholomorphicAt_of_mem_nhds
      (U.isOpen.mem_nhds x.property)).comp
        ((J.isPseudoholomorphic_subtype_val U).isPseudoholomorphicAt x)

end TauCeti

end
