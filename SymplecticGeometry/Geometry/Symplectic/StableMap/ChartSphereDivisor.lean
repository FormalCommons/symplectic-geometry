/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.ChartSphere
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Basic

/-!
# Small spheres in a chart as divisors

Let `M` be a smooth manifold without boundary, modelled on `E` with `finrank ℝ E = k + 2`. Fix a
point `x : M`, an injective continuous linear map `A : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E`, a
radius `r ≠ 0`, an open subset `U` of `E` and `s ∈ U`, such that the sphere
`y ↦ chartSphereCoord I x A r y s` lies in the target of the extended chart at `x`. Then the
sphere `y ↦ chartSphereFamily I x A r U (y, s)` of the family of `ChartSphere.lean` is a smooth
embedding of the unit sphere of `EuclideanSpace ℝ (Fin (k + 1))`, a compact boundaryless manifold
of dimension `k`, so it parametrizes a divisor of `M`
(`SymplecticGeometry.StableMap.Divisor.Parametrization.chartSphere`). That divisor is the image
of the sphere (`carrier_toDivisor_chartSphere`), so it lies in every set that contains the sphere
(`carrier_toDivisor_chartSphere_subset`), and it has empty boundary
(`boundary_toDivisor_chartSphere`).

`SymplecticGeometry.exists_pos_chartSphereFamily_ball` gives a choice of `r` and of `U` for which
the hypotheses hold for every `s ∈ U` and the spheres lie in a given neighbourhood `W` of `x`.

In this library these divisors are the small divisors of the stabilization of stable maps
([Pardon2016], Lemma 9.2.7).

## Main definitions

* `SymplecticGeometry.StableMap.Divisor.Parametrization.chartSphere`: a sphere of the family as a
  parametrized divisor.

## Main results

* `SymplecticGeometry.StableMap.Divisor.Parametrization.carrier_toDivisor_chartSphere`: its
  divisor is the image of the sphere.
* `SymplecticGeometry.StableMap.Divisor.Parametrization.carrier_toDivisor_chartSphere_subset`:
  its divisor lies in every set that contains the sphere.
* `SymplecticGeometry.StableMap.Divisor.Parametrization.boundary_toDivisor_chartSphere`: its
  divisor has empty boundary.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma 9.2.7.
-/

public section

noncomputable section

open Set Metric Module TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableMap

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] [IsManifold I ∞ M] {k : ℕ}

/-- **A small sphere in a chart as a parametrized divisor.** For `M` modelled on `E` with
`finrank ℝ E = k + 2`, `A` injective and `r ≠ 0`, if the sphere `y ↦ chartSphereCoord I x A r y s`
lies in the target of the extended chart at `x`, the smooth embedding
`y ↦ chartSphereFamily I x A r U (y, s)` of the unit sphere of `EuclideanSpace ℝ (Fin (k + 1))`,
with its model `𝓡 k`, parametrizes a divisor of `M`.

The body is exposed so that other files can read the parametrizing manifold as the sphere and the
embedding as the sphere of the family (`chartSphere_ι_apply`). -/
@[expose]
def Divisor.Parametrization.chartSphere (hE : finrank ℝ E = k + 2) (x : M)
    {A : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E} (hA : Function.Injective A) {r : ℝ} (hr : r ≠ 0)
    (U : TopologicalSpace.Opens E) (s : U)
    (hs : ∀ y, chartSphereCoord I x A r y s ∈ (extChartAt I x).target) :
    Divisor.Parametrization I M :=
  haveI : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  { F := EuclideanSpace ℝ (Fin k)
    G := EuclideanSpace ℝ (Fin k)
    N := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
    J := 𝓡 k
    ι := SmoothEmbedding.ofIsSmoothEmbedding (fun y ↦ chartSphereFamily I x A r U (y, s))
      (isSmoothEmbedding_chartSphereFamily_fst (by simp) hA hr s hs)
    finrank_add_two _ := by rw [finrank_euclideanSpace_fin, hE] }

variable {hE : finrank ℝ E = k + 2} {x : M} {A : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E}
  {hA : Function.Injective A} {r : ℝ} {hr : r ≠ 0} {U : TopologicalSpace.Opens E} {s : U}
  {hs : ∀ y, chartSphereCoord I x A r y s ∈ (extChartAt I x).target}

/-- The embedding of `Divisor.Parametrization.chartSphere` sends `y` to
`chartSphereFamily I x A r U (y, s)`. -/
@[simp]
theorem Divisor.Parametrization.chartSphere_ι_apply
    (y : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    (chartSphere hE x hA hr U s hs).ι y = chartSphereFamily I x A r U (y, s) :=
  SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ y

/-- The divisor of `Divisor.Parametrization.chartSphere` is the image of the sphere
`y ↦ chartSphereFamily I x A r U (y, s)`. -/
theorem Divisor.Parametrization.carrier_toDivisor_chartSphere :
    (chartSphere hE x hA hr U s hs).toDivisor.carrier =
      range fun y ↦ chartSphereFamily I x A r U (y, s) := by
  rw [carrier_toDivisor]
  exact congrArg range (funext chartSphere_ι_apply)

/-- The divisor of `Divisor.Parametrization.chartSphere` lies in every set `W` that contains the
sphere `y ↦ chartSphereFamily I x A r U (y, s)`. -/
theorem Divisor.Parametrization.carrier_toDivisor_chartSphere_subset {W : Set M}
    (hW : ∀ y, chartSphereFamily I x A r U (y, s) ∈ W) :
    (chartSphere hE x hA hr U s hs).toDivisor.carrier ⊆ W := by
  rw [carrier_toDivisor_chartSphere]
  exact range_subset_iff.2 hW

/-- The divisor of `Divisor.Parametrization.chartSphere` has empty boundary, since the sphere has
none. -/
theorem Divisor.Parametrization.boundary_toDivisor_chartSphere :
    (chartSphere hE x hA hr U s hs).toDivisor.boundary = ∅ :=
  (chartSphere hE x hA hr U s hs).boundary_toDivisor_eq_empty_iff.2 (inferInstanceAs
    (BoundarylessManifold (𝓡 k) (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)))

end StableMap

end SymplecticGeometry

end
