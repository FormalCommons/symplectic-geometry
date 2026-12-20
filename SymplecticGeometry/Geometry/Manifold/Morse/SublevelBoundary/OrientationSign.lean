/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
public import TauCeti.Geometry.Manifold.Morse.Stable.Manifold
public import TauCeti.LinearAlgebra.Orientation.Basis
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import SymplecticGeometry.LinearAlgebra.Orientation.Basic
import SymplecticGeometry.LinearAlgebra.Orientation.Basis

/-!
# The sign of a Morse orientation in the normalized chart

Let `φ` be a Morse chart of `f` at `x`, of Morse index `k`. The normalized coordinates
`TauCeti.MorseChart.normalizedCoord φ` sort the coordinates of `φ` by weight, negative weights
first, and divide them by `√2`. Restricted to the vectors whose coordinates of positive weight
vanish, they identify the space `{i // φ.weight i < 0} → ℝ` of coordinates of negative weight
with the first `k` Euclidean coordinates. This file names that identification and, for orientation
data `𝔬 : TauCeti.MorseOrientation f X`, the sign `±1` by which it compares the orientation
`𝔬.orientation p` at a critical point `p` with the standard orientation of
`EuclideanSpace ℝ (Fin k)`, the space of the disc `D^k` of the cell of `p`.

## Main declarations

* `TauCeti.MorseChart.negativeWeightEquiv`: the `j`-th coordinate of negative weight in the sorted
  order, as an equivalence `Fin k ≃ {i // φ.weight i < 0}`.
* `TauCeti.MorseChart.negativeNormalizedCoord`: the linear equivalence from the coordinates of
  negative weight onto `EuclideanSpace ℝ (Fin k)`, with
  `TauCeti.MorseChart.normalizedCoord_negativeExtend`: it is the restriction of the normalized
  coordinates, and `TauCeti.MorseChart.normalizedCoord_symm_piLpExtendByZero`: the same, solved
  for the inverse of the normalized coordinates.
* `TauCeti.MorseOrientation.normalizedSign`: the sign in `ℤˣ` at a critical point `p`, with
  `TauCeti.MorseOrientation.map_orientation_eq_normalizedSign_smul` (its defining property),
  `TauCeti.MorseOrientation.normalizedSign_eq_of_map_eq` (it is the only such sign),
  `TauCeti.MorseOrientation.normalizedSign_eq_one_or_eq_neg_one`,
  `TauCeti.MorseOrientation.normalizedSign_reverse` (reversing the orientations on a set negates
  the sign exactly there) and
  `TauCeti.MorseOrientation.normalizedSign_eq_one_iff_of_manifoldMorseIndex_eq_zero` (at index `0`
  the sign reads whether the orientation is the positive one).

Milnor (§7) builds the cellular chain complex of a Morse function from oriented descending discs,
and Hutchings (§2.3) orients the unstable manifolds to define the Morse complex over `ℤ`. The sign
of this file translates such an orientation, given in the coordinates of a Morse chart, into the
sign by which the standard oriented disc `D^k` enters as a cell.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3.
-/

public section

open Module
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace MorseChart

variable {f : M → ℝ} {x : M} (φ : MorseChart E f x)

/-- The `j`-th coordinate of negative weight of a Morse chart of index `k`, for `j < k`, in the
order of `Tuple.sort φ.weight`: the coordinate that `TauCeti.MorseChart.normalizedCoord` puts at
position `j`. -/
noncomputable def negativeWeightEquiv :
    Fin (manifoldMorseIndex 𝓘(ℝ, E) f x) ≃ {i // φ.weight i < 0} :=
  (Fin.castLEquiv manifoldMorseIndex_le_finrank).trans
    ((Tuple.sort φ.weight).subtypeEquiv fun j ↦ by
      rw [weight_sort_apply]; split_ifs with h <;> simp [h])

/-- The `j`-th coordinate of negative weight is the coordinate at position `j` of the sorted
order. -/
@[simp]
theorem coe_negativeWeightEquiv (j : Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) :
    (φ.negativeWeightEquiv j : Fin (finrank ℝ E)) =
      Tuple.sort φ.weight (Fin.castLE manifoldMorseIndex_le_finrank j) :=
  (rfl)

/-- The coordinates of negative weight of a Morse chart of index `k`, sorted as in
`TauCeti.MorseChart.normalizedCoord`, divided by `√2` and read in `EuclideanSpace ℝ (Fin k)`. It is
the restriction of the normalized coordinates to the vectors whose coordinates of positive weight
vanish (`TauCeti.MorseChart.normalizedCoord_negativeExtend`). -/
noncomputable def negativeNormalizedCoord :
    ({i // φ.weight i < 0} → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) :=
  (LinearEquiv.funCongrLeft ℝ ℝ φ.negativeWeightEquiv).trans
    ((LinearEquiv.smulOfNeZero ℝ _ (√2)⁻¹ (by positivity)).trans
      (EuclideanSpace.equiv (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) ℝ).symm.toLinearEquiv)

/-- The `j`-th negative normalized coordinate is the `j`-th coordinate of negative weight divided
by `√2`. -/
@[simp]
theorem negativeNormalizedCoord_apply (c : {i // φ.weight i < 0} → ℝ)
    (j : Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) :
    φ.negativeNormalizedCoord c j = (√2)⁻¹ * c (φ.negativeWeightEquiv j) := by
  simp [negativeNormalizedCoord, LinearEquiv.funCongrLeft_apply]

/-- **The negative normalized coordinates are induced by the normalized coordinates.** On the
vector whose coordinates of negative weight are `c` and whose other coordinates vanish, the
normalized coordinates are `φ.negativeNormalizedCoord c` extended by zero from the first `k`
coordinates, as in Tau Ceti's Morse cell maps. -/
theorem normalizedCoord_negativeExtend [FiniteDimensional ℝ E] (c : {i // φ.weight i < 0} → ℝ) :
    φ.normalizedCoord (φ.negativeExtend c) =
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb manifoldMorseIndex_le_finrank)
        (φ.negativeNormalizedCoord c) := by
  ext i
  rw [LinearIsometry.piLpExtendByZero_castLEEmb_apply, normalizedCoord_apply]
  split_ifs with h
  · rw [negativeNormalizedCoord_apply]
    congr 1
    exact φ.coord_negativeExtend_of_weight_neg c (φ.negativeWeightEquiv ⟨i, h⟩)
  · rw [φ.coord_negativeExtend_of_not_weight_neg c (by rw [weight_sort_apply]; simp [h]),
      mul_zero]

/-- The inverse of the normalized coordinates of a Morse chart of index `k`, on the vector `v`
of `ℝᵏ` extended by zero, is the vector whose coordinates of negative weight are those of the
inverse of the negative normalized coordinates on `v`, and whose other coordinates vanish. -/
theorem normalizedCoord_symm_piLpExtendByZero [FiniteDimensional ℝ E]
    (v : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) :
    φ.normalizedCoord.symm
        (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb manifoldMorseIndex_le_finrank) v) =
      φ.negativeExtend (φ.negativeNormalizedCoord.symm v) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, normalizedCoord_negativeExtend,
    LinearEquiv.apply_symm_apply]

end MorseChart

namespace MorseOrientation

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (𝔬 : MorseOrientation f X)

/-- The **sign of a Morse orientation in the normalized chart** at a critical point `p` of index
`k`: `1` if `TauCeti.MorseChart.negativeNormalizedCoord` of the chart `𝔬.chart p` carries the
orientation `𝔬.orientation p` of the coordinates of negative weight to the standard orientation of
`EuclideanSpace ℝ (Fin k)`, and `-1` otherwise. -/
noncomputable def normalizedSign (p : criticalPoints 𝓘(ℝ, E) f) : ℤˣ :=
  Orientation.signBasis
    (Orientation.map _ (𝔬.chart p).negativeNormalizedCoord (𝔬.orientation p))
    (EuclideanSpace.basisFun (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) ℝ).toBasis

/-- The sign compares the transported orientation with that of the standard basis. -/
theorem normalizedSign_def (p : criticalPoints 𝓘(ℝ, E) f) :
    𝔬.normalizedSign p = Orientation.signBasis
      (Orientation.map _ (𝔬.chart p).negativeNormalizedCoord (𝔬.orientation p))
      (EuclideanSpace.basisFun (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) ℝ).toBasis :=
  (rfl)

/-- **The defining property of the sign**: the negative normalized coordinates carry the
orientation `𝔬.orientation p` to the sign times the standard orientation of
`EuclideanSpace ℝ (Fin k)`. -/
theorem map_orientation_eq_normalizedSign_smul (p : criticalPoints 𝓘(ℝ, E) f) :
    Orientation.map _ (𝔬.chart p).negativeNormalizedCoord (𝔬.orientation p) =
      Units.map (Int.castRingHom ℝ).toMonoidHom (𝔬.normalizedSign p) •
        (EuclideanSpace.basisFun (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) ℝ).toBasis.orientation :=
  (Orientation.signBasis_smul_orientation _ _).symm

/-- **The sign is determined by its defining property**: if the negative normalized coordinates
carry `𝔬.orientation p` to `u` times the standard orientation, the sign is `u`. -/
theorem normalizedSign_eq_of_map_eq {p : criticalPoints 𝓘(ℝ, E) f} {u : ℤˣ}
    (h : Orientation.map _ (𝔬.chart p).negativeNormalizedCoord (𝔬.orientation p) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u •
        (EuclideanSpace.basisFun (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) ℝ).toBasis.orientation) :
    𝔬.normalizedSign p = u :=
  Orientation.signBasis_eq_iff_eq_smul.2 h

/-- The sign is `1` or `-1`. -/
theorem normalizedSign_eq_one_or_eq_neg_one (p : criticalPoints 𝓘(ℝ, E) f) :
    𝔬.normalizedSign p = 1 ∨ 𝔬.normalizedSign p = -1 :=
  Int.units_eq_one_or _

/-- **Reversing the orientations on `S` negates the sign exactly at the points of `S`.** -/
theorem normalizedSign_reverse (S : Set (criticalPoints 𝓘(ℝ, E) f)) [DecidablePred (· ∈ S)]
    (p : criticalPoints 𝓘(ℝ, E) f) :
    (𝔬.reverse S).normalizedSign p = if p ∈ S then -𝔬.normalizedSign p else 𝔬.normalizedSign p := by
  -- `(𝔬.reverse S).chart` is `𝔬.chart` by definition (`reverse_chart`), and the type of
  -- `(𝔬.reverse S).orientation p` depends on it, so the sign is restated over `𝔬.chart p`.
  have hsign : (𝔬.reverse S).normalizedSign p = Orientation.signBasis
      (Orientation.map _ (𝔬.chart p).negativeNormalizedCoord ((𝔬.reverse S).orientation p))
      (EuclideanSpace.basisFun (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) ℝ).toBasis :=
    (rfl)
  rw [hsign, reverse_orientation]
  split_ifs
  · rw [Orientation.map_neg, Orientation.signBasis_neg, normalizedSign_def]
  · rw [normalizedSign_def]

/-- **At index `0` the sign reads the orientation**: both spaces are zero-dimensional, and the sign
is `1` exactly when `𝔬.orientation p` is the positive orientation. -/
theorem normalizedSign_eq_one_iff_of_manifoldMorseIndex_eq_zero {p : criticalPoints 𝓘(ℝ, E) f}
    (h : manifoldMorseIndex 𝓘(ℝ, E) f p = 0) :
    haveI : IsEmpty (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) := h ▸ Fin.isEmpty'
    𝔬.normalizedSign p = 1 ↔ 𝔬.orientation p = positiveOrientation := by
  have : IsEmpty (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) := h ▸ Fin.isEmpty'
  rw [normalizedSign_def, Orientation.signBasis_eq_one_iff, Basis.orientation_isEmpty,
    Orientation.map_eq_positiveOrientation_iff]

end MorseOrientation

end TauCeti

end
