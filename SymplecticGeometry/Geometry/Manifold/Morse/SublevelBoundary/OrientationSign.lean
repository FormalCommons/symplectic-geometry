/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.LinearAlgebra.Orientation.Basis
public import SymplecticGeometry.Geometry.Manifold.Morse.NormalizedChart
import SymplecticGeometry.LinearAlgebra.Orientation.Basic
import SymplecticGeometry.LinearAlgebra.Orientation.Basis

/-!
# The sign of a Morse orientation in the normalized chart

Let `φ` be a Morse chart of `f` at `x`, of Morse index `k`. The linear equivalence
`TauCeti.MorseChart.negativeNormalizedCoord φ` identifies the space `{i // φ.weight i < 0} → ℝ` of
coordinates of negative weight with `EuclideanSpace ℝ (Fin k)`, as the restriction of the
normalized coordinates of `φ`. For orientation data `𝔬 : TauCeti.MorseOrientation f X`, this file
names the sign `±1` by which that identification compares the orientation `𝔬.orientation p` at a
critical point `p` with the standard orientation of `EuclideanSpace ℝ (Fin k)`, the space of the
disc `D^k` of the cell of `p`.

## Main declarations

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
