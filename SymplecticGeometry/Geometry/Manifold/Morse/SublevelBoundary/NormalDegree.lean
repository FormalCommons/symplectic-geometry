/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.DiskBoundarySphere
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Euclidean
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.TrajectoryPoints
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.DomRestrict

/-!
# The normal degree of the pushed-down attaching sphere

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold `M`, let `φ` be a
Morse chart at a critical point `p` with normalized chart `ψ`, and let `φ_q` be a Morse chart at a
second point `q`. For `w` on the unit sphere `S` of `EuclideanSpace ℝ (Fin (m + 1))`, write
`σ_d w = hX.levelPoint d (ψ.morseCellMap hk ε w)` for the point of the orbit of the attaching
sphere of `p` on the level `d`, and `ν_q` for the first `m` coordinates of the normalized chart of
`φ_q`: when `q` has index `m`, these are the coordinates of negative weight, and `ν_q` is the map
`TauCeti.MorseOrientation.BandCellChoice.negativeCoord` for the charts of a band.

The *normal degree* of the pushed-down sphere at `q`, on an open set `W ⊆ S`, is the local degree
at `0` of `ν_q ∘ σ_d : W → ℝᵐ`, for the orientation of `S` from the disc pair
(`TauCeti.diskBoundarySphereOrientation`) restricted to `W`, and for the homological orientation
`TauCeti.HomologicalOrientation.euclideanSpace m` of `ℝᵐ` given by its standard orientation.

The intended use is Milnor's computation of the boundary of the cellular chain complex of a
Morse function: when `p` has index `m + 1` and `q` has index `m`, the normal degree should count
with signs the trajectories from `p` to `q` through `W`. The definition does not ensure this, and
nothing here proves it. Off the source of the chart at `q`, `ν_q` takes junk values, which may
vanish at points on no trajectory to `q`; inside it, a zero of `ν_q` on the level `d` lies on the
stable manifold of `q` only when `X` is linear in that chart, `d` lies just below `f q`, and
`σ_d` sends `W` into the chart source.

## Main declarations

* `TauCeti.IsAdaptedPseudoGradient.normalMap`: the map `ν_q ∘ σ_d` on the sphere.
* `TauCeti.IsAdaptedPseudoGradient.normalDegree`: its local degree at `0` on `W`, set to `0` where
  the map is not continuous on `W`, with `TauCeti.IsAdaptedPseudoGradient.normalDegree_def`.
* `TauCeti.IsAdaptedPseudoGradient.continuousOn_normalMap`: the map is continuous on a set that
  the push-down sends into the chart source at `q`.
* `TauCeti.IsAdaptedPseudoGradient.normalDegree_eq_of_le`: the normal degree does not change when
  `W` is shrunk to an open set that keeps the zeros of the map.
* `TauCeti.IsAdaptedPseudoGradient.normalDegree_eq_sum_localIndex`: when the map has finitely
  many zeros in `W`, the normal degree is the sum of its local indices at them.

The shrinking lemma is an instance of
`TauCeti.HomologicalOrientation.localDegree_domRestrict_eq_of_le`, the form of excision for a map
that is continuous only on an open set.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §7.
-/

public section

noncomputable section

open Function Metric Set Module TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {p q : M} (φ : MorseChart E f p)
  (φq : MorseChart E f q) {m : ℕ} (hk : m + 1 ≤ finrank ℝ E) (ε d : ℝ)

/-- The **normal map** of the attaching sphere of `p` pushed down to the level `d`, at `q`: the
map `ν_q ∘ σ_d` that sends `w` on the unit sphere of `ℝᵐ⁺¹` to the first `m` normalized
coordinates at `q` of the point on the level `d` of the orbit of `ψ⁻¹(√ε • (w, 0))`, where `ψ` is
the normalized chart of `φ`. It is meaningful where that point lies in the chart source at `q`. -/
def normalMap (w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) : EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.take ((Nat.le_succ m).trans hk)
    (φq.normalizedChart
      (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w)))

theorem normalMap_def (w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    hX.normalMap φ φq hk ε d w =
      EuclideanSpace.take ((Nat.le_succ m).trans hk)
        (φq.normalizedChart
          (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))) :=
  (rfl)

open scoped Classical in
/-- The **normal degree** of the attaching sphere of `p` pushed down to the level `d`, at `q`, on
an open subset `W` of the unit sphere `S` of `ℝᵐ⁺¹`: the local degree at `0` of the normal map
`ν_q ∘ σ_d` restricted to `W`, for the orientation `TauCeti.diskBoundarySphereOrientation m` of
`S` restricted to `W` and the standard homological orientation
`TauCeti.HomologicalOrientation.euclideanSpace m` of `ℝᵐ`. It is `0` when the normal map is not
continuous on `W`. -/
def normalDegree (W : Opens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) : ℤ :=
  if h : ContinuousOn (hX.normalMap φ φq hk ε d) W then
    ((diskBoundarySphereOrientation m).comap W.isOpenEmbedding').localDegree
      (HomologicalOrientation.euclideanSpace m) finrank_euclideanSpace_fin
      ⟨(W : Set _).domRestrict (hX.normalMap φ φq hk ε d), h.domRestrict⟩ 0
  else 0

variable {W : Opens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)}

/-- Where the normal map is continuous on `W`, the normal degree is the local degree at `0` of its
restriction to `W`. -/
theorem normalDegree_def (h : ContinuousOn (hX.normalMap φ φq hk ε d) W) :
    hX.normalDegree φ φq hk ε d W =
      ((diskBoundarySphereOrientation m).comap W.isOpenEmbedding').localDegree
        (HomologicalOrientation.euclideanSpace m) finrank_euclideanSpace_fin
        ⟨(W : Set _).domRestrict (hX.normalMap φ φq hk ε d), h.domRestrict⟩ 0 := by
  rw [normalDegree, dite_eq_left h]

/-- Where the normal map is not continuous on `W`, the normal degree is `0`. -/
theorem normalDegree_of_not_continuousOn (h : ¬ContinuousOn (hX.normalMap φ φq hk ε d) W) :
    hX.normalDegree φ φq hk ε d W = 0 := by
  rw [normalDegree, dite_eq_right h]

/-- **The normal map is continuous where the pushed-down sphere stays in the chart at `q`.** Under
the hypotheses of `TauCeti.IsAdaptedPseudoGradient.continuousOn_levelPoint_morseCellMap_sphere`,
if the push-down `σ_d` sends every point of a set `s` of the sphere into the source of the chart
`φ_q`, the normal map is continuous on `s`. -/
theorem continuousOn_normalMap {s : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)}
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = m + 1) (hε : 0 < ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (finrank ℝ E), m + 1 ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.toOpenPartialHomeomorph.target)
    (hd : d ≤ f p - ε)
    (hgap : ∀ r ∈ criticalPoints 𝓘(ℝ, E) f, f r ∉ Icc d (f p - ε))
    (hs : ∀ w ∈ s, hX.levelPoint d
      (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w) ∈ φq.toChart.source) :
    ContinuousOn (hX.normalMap φ φq hk ε d) s := by
  rw [show hX.normalMap φ φq hk ε d = _ from funext (hX.normalMap_def φ φq hk ε d)]
  have hσ : Continuous fun w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w) :=
    (hX.continuousOn_levelPoint_morseCellMap_sphere φ hφ hk hkp hε hdisc hd hgap).comp_continuous
      continuous_subtypeVal fun w ↦ w.property
  have hψ : ContinuousOn φq.normalizedChart φq.toChart.source := by
    rw [← φq.normalizedChart_source]
    exact φq.normalizedChart.toOpenPartialHomeomorph.continuousOn
  exact (EuclideanSpace.continuous_take _).comp_continuousOn (hψ.comp hσ.continuousOn hs)

/-- **Shrinking the domain of the normal degree.** If the normal map is continuous on `W`, and
`V ≤ W` is an open set which contains every zero of the normal map in `W`, then the normal
degree on `V` is the normal degree on `W`. -/
theorem normalDegree_eq_of_le {V : Opens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)}
    (hVW : V ≤ W) (h : ContinuousOn (hX.normalMap φ φq hk ε d) W)
    (hzero : ∀ w ∈ W, hX.normalMap φ φq hk ε d w = 0 → w ∈ V) :
    hX.normalDegree φ φq hk ε d V = hX.normalDegree φ φq hk ε d W := by
  rw [normalDegree_def _ _ _ _ _ _ (h.mono hVW), normalDegree_def _ _ _ _ _ _ h]
  exact HomologicalOrientation.localDegree_domRestrict_eq_of_le _ _ _ finrank_euclideanSpace_fin
    hVW h fun w hw ↦ hzero w hw.2 hw.1

/-- **The normal degree as a sum of local indices.** If the normal map is continuous on `W` and
has finitely many zeros there, the normal degree on `W` is the total, over these zeros, of the
local indices of the map restricted to `W`, for the orientation of the sphere restricted to `W`. -/
theorem normalDegree_eq_sum_localIndex (h : ContinuousOn (hX.normalMap φ φq hk ε d) W)
    (hfin : ((W : Set _).domRestrict (hX.normalMap φ φq hk ε d) ⁻¹' {0}).Finite) :
    hX.normalDegree φ φq hk ε d W =
      ∑ w ∈ hfin.toFinset, ((diskBoundarySphereOrientation m).comap W.isOpenEmbedding').localIndex
        (HomologicalOrientation.euclideanSpace m)
        ⟨(W : Set _).domRestrict (hX.normalMap φ φq hk ε d), h.domRestrict⟩ w := by
  rw [normalDegree_def _ _ _ _ _ _ h]
  exact HomologicalOrientation.localDegree_eq_sum_localIndex _ _ finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin _ hfin

end IsAdaptedPseudoGradient

end TauCeti

end
