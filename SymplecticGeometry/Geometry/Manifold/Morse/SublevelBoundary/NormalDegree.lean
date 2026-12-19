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
public import SymplecticGeometry.Geometry.Manifold.Morse.NormalizedChart
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.DomRestrict
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Local

/-!
# The normal degree of the pushed-down attaching sphere

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold `M`, let `φ` be a
Morse chart at a critical point `p` with normalized chart `ψ`, and let `φ_q` be a Morse chart at a
second point `q`. For `w` on the unit sphere `S` of `EuclideanSpace ℝ (Fin (m + 1))`, write
`σ_d w = hX.levelPoint d (ψ.morseCellMap hk ε w)` for the point of the orbit of the attaching
sphere of `p` on the level `d` (`TauCeti.IsAdaptedPseudoGradient.pushedMorseSphereMap`), and
`ν_q` for the first `m` coordinates of the normalized chart of `φ_q`
(`TauCeti.MorseChart.normalizedChartTake`): when `q` has index `m`, these are the coordinates of
negative weight, and for the charts of a band `ν_q` is
`TauCeti.MorseOrientation.negativeCoord`.

The *normal degree* of the pushed-down sphere at `q`, on an open set `W ⊆ S`, is the local degree
at `0` of `ν_q ∘ σ_d : W → ℝᵐ`, for the orientation of `S` from the disc pair
(`TauCeti.diskBoundarySphereOrientation`) restricted to `W`, and for the homological orientation
`TauCeti.HomologicalOrientation.euclideanSpace m` of `ℝᵐ` given by its standard orientation.

The intended use is Milnor's computation of the boundary of the cellular chain complex of a
Morse function: when `p` has index `m + 1` and `q` has index `m`, the normal degree should count
with signs the trajectories from `p` to `q` through `W`. The definition does not ensure this by
itself: off the source of the chart at `q`, `ν_q` takes junk values, which may vanish at points
on no trajectory to `q`. Inside the source, when `q` has index `m` and `X` is linear in the
chart `φ_q`, the zeros are controlled. On the level `d`, `f = f q + ‖ψ_q‖²` where `ν_q` vanishes,
so the zeros lie on the sphere of radius `√(d - f q)` of the normalized chart `ψ_q`, and they form
a compact set once the part of that sphere where `ν_q` vanishes lies in the chart's target. Near
`q`, the stable set `W^s(q)` is the set where `ν_q` vanishes, so the zeros close to `q` in the
chart are the points that `σ_d` sends to `W^s(q)`; these are finitely many when `X` is
Morse–Smale. Whether every point that `σ_d` sends to `W^s(q)` is close to `q` in the chart is not
proved here.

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
* `TauCeti.IsAdaptedPseudoGradient.isCompact_setOfPred_normalMap_eq_zero`: the zeros of the map in
  the chart source at `q` form a compact set, and
  `TauCeti.IsAdaptedPseudoGradient.norm_normalizedChart_levelPoint_eq_sqrt`: they lie on the
  sphere of radius `√(d - f q)` of the normalized chart at `q`.
* `TauCeti.IsAdaptedPseudoGradient.exists_forall_normalMap_eq_zero_iff_mem_stableSet`: close to
  `q` in the chart, the zeros of the map are the points that `σ_d` sends to `W^s(q)`, and
  `TauCeti.IsAdaptedPseudoGradient.finite_setOfPred_normalMap_eq_zero`: under the Morse–Smale
  condition, these are finitely many, on any ball around `q` on which `ν_q` vanishes only on
  `W^s(q)`; the radius of such a ball does not depend on the level `d`.

The shrinking lemma is an instance of
`TauCeti.HomologicalOrientation.localDegree_domRestrict_eq_of_le`, the form of excision for a map
that is continuous only on an open set. The description of `W^s(q)` near `q` is
`TauCeti.IsAdaptedPseudoGradient.exists_forall_mem_stableSet_iff_take_normalizedChart_eq_zero`
(`SymplecticGeometry/Geometry/Manifold/Morse/PseudoGradient/Local.lean`), and the formula for
`f` where `ν_q` vanishes is `TauCeti.MorseChart.apply_eq_add_norm_sq_of_take_eq_zero`
(`SymplecticGeometry/Geometry/Manifold/Morse/DescendingCell.lean`).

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
coordinates at `q` (`TauCeti.MorseChart.normalizedChartTake`) of the point on the level `d` of the
orbit of `ψ⁻¹(√ε • (w, 0))` (`TauCeti.IsAdaptedPseudoGradient.pushedMorseSphereMap`), where `ψ` is
the normalized chart of `φ`. It is meaningful where that point lies in the chart source at `q`. -/
def normalMap (w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) : EuclideanSpace ℝ (Fin m) :=
  φq.normalizedChartTake ((Nat.le_succ m).trans hk) (hX.pushedMorseSphereMap φ hk ε d w)

theorem normalMap_def (w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    hX.normalMap φ φq hk ε d w =
      φq.normalizedChartTake ((Nat.le_succ m).trans hk) (hX.pushedMorseSphereMap φ hk ε d w) :=
  (rfl)

/-- The normal map is the first `m` normalized coordinates at `q` of the point on the level `d` of
the orbit of `ψ⁻¹(√ε • (w, 0))`. -/
theorem normalMap_eq_take (w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    hX.normalMap φ φq hk ε d w =
      EuclideanSpace.take ((Nat.le_succ m).trans hk)
        (φq.normalizedChart
          (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))) := by
  rw [normalMap_def, MorseChart.normalizedChartTake_def, Function.comp_apply,
    pushedMorseSphereMap_apply]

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
the hypotheses of `TauCeti.IsAdaptedPseudoGradient.continuous_pushedMorseSphereMap`, if the
push-down `σ_d` sends every point of a set `s` of the sphere into the source of the chart `φ_q`,
the normal map is continuous on `s`. -/
theorem continuousOn_normalMap {s : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)}
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = m + 1) (hε : 0 < ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (finrank ℝ E), m + 1 ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.toOpenPartialHomeomorph.target)
    (hd : d ≤ f p - ε)
    (hgap : ∀ r ∈ criticalPoints 𝓘(ℝ, E) f, f r ∉ Icc d (f p - ε))
    (hs : ∀ w ∈ s, hX.pushedMorseSphereMap φ hk ε d w ∈ φq.toChart.source) :
    ContinuousOn (hX.normalMap φ φq hk ε d) s := by
  rw [show hX.normalMap φ φq hk ε d = _ from funext (hX.normalMap_def φ φq hk ε d)]
  exact (φq.continuousOn_normalizedChartTake _).comp
    (hX.continuous_pushedMorseSphereMap φ hφ hk hkp hε hdisc hd hgap).continuousOn hs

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

/-- **The zeros of the normal map near `q` are the points of the pushed-down sphere on
`W^s(q)`.** Let `q` have index `m`, and let `X` be the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in the Morse
chart `φ_q`. There is a radius `ρ > 0` such that, at every level, a point `w` of the sphere whose
push-down `σ_d w` lies in the source of `φ_q` at normalized norm less than `ρ` is a zero of the
normal map exactly when `σ_d w` lies in the stable set of `q`. -/
theorem exists_forall_normalMap_eq_zero_iff_mem_stableSet
    (hφq : ∀ y ∈ φq.toChart.source, φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hmq : manifoldMorseIndex 𝓘(ℝ, E) f q = m) :
    ∃ ρ > 0, ∀ (c : ℝ) (w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
      hX.levelPoint c (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w) ∈
        φq.toChart.source →
      ‖φq.normalizedChart
          (hX.levelPoint c (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))‖ <
        ρ →
      (hX.normalMap φ φq hk ε c w = 0 ↔
        hX.levelPoint c (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w) ∈
          hX.flow.stableSet q) := by
  obtain ⟨ρ, hρ, hs⟩ :=
    hX.exists_forall_mem_stableSet_iff_take_normalizedChart_eq_zero φq hφq hmq
      ((Nat.le_succ m).trans hk)
  exact ⟨ρ, hρ, fun c w hw hwρ ↦ by rw [normalMap_eq_take, hs _ hw hwρ]⟩

section Sphere

variable {φ hk ε d}
variable (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = m + 1) (hε : 0 < ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (finrank ℝ E), m + 1 ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.toOpenPartialHomeomorph.target)
    (hd : d ≤ f p - ε)
    (hgap : ∀ r ∈ criticalPoints 𝓘(ℝ, E) f, f r ∉ Icc d (f p - ε))
    (hmq : manifoldMorseIndex 𝓘(ℝ, E) f q = m)
include hφ hkp hε hdisc hd hgap hmq

/-- **The zeros of the normal map lie on a sphere of the chart at `q`.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.continuousOn_normalMap`, let `q` have index `m`. If the push-down
`σ_d w` lies in the source of the chart `φ_q` and the normal map vanishes at `w`, then the
normalized chart `ψ_q` has norm `√(d - f q)` at `σ_d w`. -/
theorem norm_normalizedChart_levelPoint_eq_sqrt {w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hw : hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w) ∈
      φq.toChart.source)
    (h0 : hX.normalMap φ φq hk ε d w = 0) :
    ‖φq.normalizedChart
        (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))‖ =
      √(d - f q) := by
  have hf := ((hX.bijOn_levelPoint_morseCellMap_sphere_unstableSet_inter_level φ hφ hk hkp hε
    hdisc hd hgap).mapsTo w.property).2
  rw [normalMap_eq_take] at h0
  have h := φq.apply_eq_add_norm_sq_of_take_eq_zero hmq _ hw h0
  rw [show d - f q = _ ^ 2 by rw [← hf.out, h, add_sub_cancel_left],
    Real.sqrt_sq (norm_nonneg _)]

/-- **The zeros of the normal map form a compact set.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.continuousOn_normalMap`, let `q` have index `m`, and let the
points of the sphere of radius `√(d - f q)` whose first `m` coordinates vanish lie in the target
of the normalized chart `ψ_q`. Then the points `w` of the unit sphere of `ℝᵐ⁺¹` whose push-down
`σ_d w` lies in the source of the chart `φ_q` and at which the normal map vanishes form a compact
set. -/
theorem isCompact_setOfPred_normalMap_eq_zero
    (hsph : sphere 0 √(d - f q) ∩ {v | EuclideanSpace.take ((Nat.le_succ m).trans hk) v = 0} ⊆
      φq.normalizedChart.target) :
    IsCompact {w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
      hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w) ∈
        φq.toChart.source ∧ hX.normalMap φ φq hk ε d w = 0} := by
  set e := φq.normalizedChart.toOpenPartialHomeomorph
  have hsrc : e.source = φq.toChart.source := φq.normalizedChart_source
  set K := e.symm '' (sphere 0 √(d - f q) ∩
    {v | EuclideanSpace.take ((Nat.le_succ m).trans hk) v = 0})
  have hK : IsCompact K :=
    ((isCompact_sphere _ _).inter_right
      (isClosed_eq (EuclideanSpace.continuous_take _) continuous_const)).image_of_continuousOn
      (e.continuousOn_symm.mono hsph)
  have hσ : Continuous fun w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w) :=
    (hX.continuousOn_levelPoint_morseCellMap_sphere φ hφ hk hkp hε hdisc hd hgap).comp_continuous
      continuous_subtypeVal fun w ↦ w.property
  convert (hK.isClosed.preimage hσ).isCompact using 1
  ext w
  constructor
  · rintro ⟨hw, h0⟩
    refine ⟨e (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w)),
      ⟨?_, ?_⟩, e.left_inv (hsrc ▸ hw)⟩
    · exact mem_sphere_zero_iff_norm.2
        (hX.norm_normalizedChart_levelPoint_eq_sqrt φq hφ hkp hε hdisc hd hgap hmq hw h0)
    · rw [normalMap_eq_take] at h0
      exact h0
  · rintro ⟨v, ⟨hv, hv0⟩, hvw⟩
    simp only at hvw
    have hvt := hsph ⟨hv, hv0⟩
    refine ⟨hsrc ▸ hvw ▸ e.map_target hvt, ?_⟩
    rw [normalMap_eq_take]
    have : e (e.symm v) = v := e.right_inv hvt
    rw [hvw, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at this
    rw [← hv0, ← this]

/-- **Finitely many zeros near `q`.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.continuousOn_normalMap`, let `f` be Morse, `X` Morse–Smale, `q`
of index `m`, and `f q < d`. Let `ρ` be a radius such that every point `y` of the source of `φ_q`
with `‖ψ_q y‖ < ρ` at which the first `m` normalized coordinates vanish lies in `W^s(q)`; the
condition does not involve `d`, and
`TauCeti.IsAdaptedPseudoGradient.exists_forall_mem_stableSet_iff_take_normalizedChart_eq_zero`
gives such a `ρ > 0` when `X` is the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in `φ_q`. Then the points `w`
of the sphere whose push-down `σ_d w` lies in the source of `φ_q` at normalized norm less than `ρ`
and at which the normal map vanishes are finitely many. -/
theorem finite_setOfPred_normalMap_eq_zero (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hqd : f q < d) {ρ : ℝ}
    (hρ : ∀ y ∈ φq.toChart.source, ‖φq.normalizedChart y‖ < ρ →
      EuclideanSpace.take ((Nat.le_succ m).trans hk) (φq.normalizedChart y) = 0 →
      y ∈ hX.flow.stableSet q) :
    {w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
      hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w) ∈
        φq.toChart.source ∧
      ‖φq.normalizedChart
          (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))‖ <
        ρ ∧ hX.normalMap φ φq hk ε d w = 0}.Finite := by
  have hfin := hX.finite_sphere_levelPoint_morseCellMap_mem_stableSet φ hφ hk hkp hε hdisc h hf
    (by rw [hmq]) hqd hd hgap
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro w ⟨hw, hwρ, h0⟩
  rw [normalMap_eq_take] at h0
  exact ⟨w.property, hρ _ hw hwρ h0⟩


end Sphere

end IsAdaptedPseudoGradient

end TauCeti

end
