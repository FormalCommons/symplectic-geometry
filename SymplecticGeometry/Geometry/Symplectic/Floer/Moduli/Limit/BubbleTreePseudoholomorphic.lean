/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeStable
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic

/-!
# Stable attached trees of pseudoholomorphic spheres

A tree of bubble levels `R : BubbleLevelTree w₀` with maps `U : R.ι → OnePoint ℂ → M` on the
spheres of its levels is a stable attached tree of `J`-holomorphic spheres with root value `m`
(`SymplecticGeometry.Floer.BubbleLevelTree.IsStablePseudoholomorphic`) when it is a stable
attached tree of spheres with root value `m` (`BubbleLevelTree.IsStableAttached`) and every map
`U X` is smooth and pseudoholomorphic from the standard complex structure of the Riemann sphere
to the almost complex structure `J` of `M`. These are the trees of spheres that the limits of
pseudoholomorphic curves leave at a point.

The statements of `Limit/SphereBubbleTree/` that merge such trees with the tree of a limit
sphere carry these properties together, with the sums of functions over the spheres
(`SymplecticGeometry.Floer.HasSphereSum`), which are kept apart since they differ at each use.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.IsStablePseudoholomorphic`: a stable attached tree of
  spheres with a given root value whose spheres are smooth and `J`-holomorphic.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.isStablePseudoholomorphic_recenter_iff`: pinning the
  root of the tree at another point does not change the property.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open scoped Manifold OnePoint TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.BubbleLevelTree

open TauCeti

variable {w₀ : ℝ × ℝ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- **A stable attached tree of `J`-holomorphic spheres with root value `m`**: maps `U` on the
spheres of the levels of `R` that form a stable attached tree of spheres with root value `m`
(`IsStableAttached`), each of which is smooth and pseudoholomorphic from the standard complex
structure of the Riemann sphere to `J`. -/
structure IsStablePseudoholomorphic (R : BubbleLevelTree w₀) (J : SmoothAlmostComplexStructure I M)
    (U : R.ι → OnePoint ℂ → M) (m : M) : Prop extends R.IsStableAttached U m where
  /-- The spheres are smooth. -/
  contMDiff (X : R.ι) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X)
  /-- The spheres are `J`-holomorphic. -/
  isPseudoholomorphic (X : R.ι) :
    IsPseudoholomorphic OnePoint.almostComplexStructure J (U X)

theorem isStablePseudoholomorphic_iff {R : BubbleLevelTree w₀}
    {J : SmoothAlmostComplexStructure I M} {U : R.ι → OnePoint ℂ → M} {m : M} :
    R.IsStablePseudoholomorphic J U m ↔ R.IsStableAttached U m ∧
      ∀ X, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (U X) ∧
        IsPseudoholomorphic OnePoint.almostComplexStructure J
          (U X) :=
  ⟨fun h ↦ ⟨h.toIsStableAttached, fun X ↦ ⟨h.contMDiff X, h.isPseudoholomorphic X⟩⟩,
    fun h ↦ ⟨h.1, fun X ↦ (h.2 X).1, fun X ↦ (h.2 X).2⟩⟩

/-- **Pinning the root does not change the property**: `U` is a stable attached tree of
`J`-holomorphic spheres with root value `m` on `R.recenter w₁` exactly when it is on `R`
(`isStableAttached_recenter_iff`). -/
@[simp]
theorem isStablePseudoholomorphic_recenter_iff {R : BubbleLevelTree w₀}
    {J : SmoothAlmostComplexStructure I M} {U : R.ι → OnePoint ℂ → M} {m : M} (w₁ : ℝ × ℝ) :
    (R.recenter w₁).IsStablePseudoholomorphic J U m ↔ R.IsStablePseudoholomorphic J U m := by
  simp only [isStablePseudoholomorphic_iff, isStableAttached_recenter_iff]

end SymplecticGeometry.Floer.BubbleLevelTree

end
