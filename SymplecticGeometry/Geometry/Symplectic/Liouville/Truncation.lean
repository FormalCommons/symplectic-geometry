/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Liouville.Domain
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Sublevel
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelBoundary
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback

/-!
# Truncations of the completion of a strong filling

Let `(W, σ, Y)` be a strong filling with compact boundary, and `Ŵ` its completion
(`SymplecticGeometry.IsStrongFilling.Completion`), with the end `(-ε, ∞) × ∂W`,
`ε = h.collarWidth`, on which the Liouville field `Ŷ` is `∂_s`. This file builds a smooth
function `f : Ŵ → ℝ` that is the end coordinate `s` wherever `s ≥ -ε / 4`, and shows that for
every `T ≥ 0` its sublevel `{f ≤ T}`, the part of the completion where the end coordinate is at
most `T`, is a strong filling whose field is Liouville everywhere, when `(W, σ, Y)` is one.

The function (`SymplecticGeometry.IsStrongFilling.completionHeight`) is the function of the end
coordinate `SymplecticGeometry.IsStrongFilling.endCoordComp g`, for `g` Tau Ceti's smooth lower
truncation `TauCeti.smoothLowerTruncation (-ε / 2) (-ε / 4)`: it is constant on
`(-∞, -ε / 2]` and the identity on `[-ε / 4, ∞)`. Hence `f` is smooth, it equals `s` at the
points `(s, x)` of the end with `s ≥ -ε / 4`, it is below `-ε / 4` everywhere else, and its
derivative along `Ŷ` is `1` where `s > -ε / 4`. So every `T ≥ 0` is a regular value of `f`, with
`df(Ŷ) = 1` on the level `f = T`, and `SymplecticGeometry.isStrongFilling_scalarRegularSublevel`
applies to the sublevel with the symplectic form `ω̂` and the Liouville field `Ŷ`.

Tau Ceti treats the same questions for its completions `TauCeti.IsLiouvilleCompletion`, with
Liouville field `Z` and radial coordinate `r`. Outside the domain `W`, `r` is smooth
(`TauCeti.IsLiouvilleCompletion.contMDiffAt_log_liouvilleRadialCoordinate`,
`TauCeti.IsLiouvilleCompletion.contMDiffAt_liouvilleRadialCoordinate`,
`TauCeti.IsLiouvilleCompletion.contMDiffOn_liouvilleRadialCoordinate`) with `dr(Z) = r`
(`TauCeti.IsLiouvilleCompletion.mvfderiv_liouvilleRadialCoordinate_apply`), and the sublevels
`{r ≤ c}`, `c ≥ 1`, are Liouville domains
(`TauCeti.IsLiouvilleCompletion.isLiouvilleDomain_setOf_liouvilleRadialCoordinate_le`).
`TauCeti.smoothLogLiouvilleGraphFunction` is the same construction as `completionHeight` in Tau
Ceti's setting: the smooth lower truncation `TauCeti.smoothLowerTruncation a b` of the logarithm
of a radial function (there, `r / f` for a Liouville graph), smooth on the whole completion, with
the values above `b` regular. These results are not used here, for three reasons. The radial
coordinate is only continuous on the frontier of `W`, so it does not cover the level `T = 0`. The
bridge `SymplecticGeometry.IsStrongFilling.isLiouvilleCompletion_completion` from the completion
of a strong filling to Tau Ceti's completions needs `W` compact, which this file does not assume.
And Tau Ceti's sublevels are subsets of a boundaryless manifold, not manifolds with boundary with
a strong filling (`SymplecticGeometry.IsStrongFilling`), which is what the library works with.
Here the proofs go through `SymplecticGeometry.IsStrongFilling.endCoordComp`, smooth on the whole
completion by construction, and the manifold structure of the sublevel comes from Tau Ceti's
regular sublevel atlas `TauCeti.scalarRegularSublevelChartedSpace`.

The level `{f = T}` is the slice `{T} × ∂W` of the end, so the smooth map `x ↦ (T, x)` from `∂W`
to the completion parametrizes it. A left inverse is the second coordinate of the inverse of the
end map, which is smooth on the image of the end since the end map is an injective local
diffeomorphism there (`TauCeti.IsLocalDiffeomorphOn.contMDiffOn_invFunOn`). So
`TauCeti.boundaryScalarRegularSublevelDiffeomorphOfLeftInverse` makes `x ↦ (T, x)` a
diffeomorphism from `∂W` onto the boundary of `{f ≤ T}`; when `∂W` is empty, so is that boundary.

## Main definitions

* `SymplecticGeometry.IsStrongFilling.completionHeight`: a smooth function on the completion,
  equal to the end coordinate on `[-ε / 4, ∞) × ∂W`.
* `SymplecticGeometry.IsStrongFilling.truncationChartedSpace`: for `T ≥ 0`, the atlas of the
  truncation `{f ≤ T}`, Tau Ceti's regular sublevel atlas; with it the truncation is a manifold
  with boundary (`SymplecticGeometry.IsStrongFilling.isManifold_truncationChartedSpace`).
* `SymplecticGeometry.IsStrongFilling.truncationBoundaryDiffeomorph`: for `T ≥ 0`, the
  diffeomorphism from `∂W` onto the boundary of the truncation `{f ≤ T}` sending `x` to the
  point `(T, x)` of the end
  (`SymplecticGeometry.IsStrongFilling.coe_truncationBoundaryDiffeomorph_apply`).
* `SymplecticGeometry.IsStrongFilling.completionGlue`: the continuous map on the completion
  glued from a continuous map on `W` and one on `[0, ∞) × ∂W` that agree on `∂W`
  (`SymplecticGeometry.IsStrongFilling.completionGlue_toCompletion`,
  `SymplecticGeometry.IsStrongFilling.completionGlue_completionEnd`).

## Main results

* `SymplecticGeometry.IsStrongFilling.completionHeight_completionEnd`,
  `SymplecticGeometry.IsStrongFilling.completionHeight_lt_of_notMem`: its values.
* `SymplecticGeometry.IsStrongFilling.isRegularValue_completionHeight`: every `T ≥ 0` is a
  regular value of it, and its derivative along `Ŷ` is `1` on the level `T`
  (`SymplecticGeometry.IsStrongFilling.mvfderiv_completionHeight_of_eq`).
* `SymplecticGeometry.IsStrongFilling.isStrongFilling_setOfPred_completionHeight_le`: for `T ≥ 0`,
  the sublevel `{f ≤ T}` is a strong filling, whose primitive `ι_{Y'} σ'` is the pull-back of
  `-completionPrimitive` along the inclusion
  (`SymplecticGeometry.IsStrongFilling.interior_mpullback_completionField_completionForm`).
* `SymplecticGeometry.IsStrongFilling.setOfPred_completionHeight_le`,
  `SymplecticGeometry.IsStrongFilling.setOfPred_completionHeight_lt`,
  `SymplecticGeometry.IsStrongFilling.setOfPred_completionHeight_eq`: for `T ≥ 0`, the sets
  `{f ≤ T}`, `{f < T}` and `{f = T}` in terms of `W`, its interior and the end, and
  `SymplecticGeometry.IsStrongFilling.setOfPred_completionHeight_nonpos`: `{f ≤ 0}` is the image of
  `W`, and `SymplecticGeometry.IsStrongFilling.range_completionEnd_zero`: the image of `W` has
  as frontier the slice `{0} × ∂W` of the end.
* `SymplecticGeometry.IsStrongFilling.isCompact_setOfPred_completionHeight_le`: when `W` is compact,
  every sublevel `{f ≤ T}` is compact, and so is the subtype
  (`SymplecticGeometry.IsStrongFilling.compactSpace_setOfPred_completionHeight_le`). For `T ≥ 0` the
  sublevel is the image of `W` together with a compact slab of the end, and for smaller `T` it is
  a closed subset of `{f ≤ 0}`.
* `SymplecticGeometry.IsStrongFilling.interior_setOfPred_completionHeight_le`,
  `SymplecticGeometry.IsStrongFilling.mem_interior_setOfPred_completionHeight_le_iff`,
  `SymplecticGeometry.IsStrongFilling.boundary_setOfPred_completionHeight_le`: the charted interior
  of the truncation is the part over `{f < T}`, and its boundary the part over the slice
  `{T} × ∂W` of the end.
* `IsStrongFilling.completionHeight_flowOf_completionField_completionEnd_zero`: from time
  `-collarWidth / 4` on, the trajectory of the Liouville field from a boundary point has height
  equal to the time.
* `IsStrongFilling.completionHeight_flowOf_completionField_completionEnd_zero_lt`: when `W` is
  compact and `Y` is Liouville on all of `W`, the trajectory of the Liouville field from a
  boundary point stays below the height `T > 0` before time `T`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  the completion on p. 148, and Definition 3.5.38 (strong fillings)
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §11.1, for the exhaustion of a Liouville manifold by compact Liouville domains
-/

public section

open Set Function TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W]

variable {σ : SmoothTwoForm (𝓡∂ (n + 1)) W} {U : Set W}
  {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

namespace IsStrongFilling

section

variable [CompactSpace ((𝓡∂ (n + 1)).boundary W)] (h : IsStrongFilling σ U Y)

/-- A smooth function on the completion that is the end coordinate `s` at the points `(s, x)` of
the end with `s ≥ -ε / 4`, `ε = h.collarWidth`, and below `-ε / 4` elsewhere: the function of
the end coordinate `endCoordComp g` for the smooth lower truncation
`g = TauCeti.smoothLowerTruncation (-ε / 2) (-ε / 4)`. -/
noncomputable def completionHeight : h.Completion → ℝ :=
  h.endCoordComp (smoothLowerTruncation (-h.collarWidth / 2) (-h.collarWidth / 4))

theorem completionHeight_def :
    h.completionHeight =
      h.endCoordComp (smoothLowerTruncation (-h.collarWidth / 2) (-h.collarWidth / 4)) :=
  (rfl)

/-- The function `completionHeight` is smooth. -/
theorem contMDiff_completionHeight : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ h.completionHeight :=
  h.contMDiff_endCoordComp (k := ⊤) (contDiff_smoothLowerTruncation _ _) fun _ hs ↦ by
    rw [smoothLowerTruncation_of_le_left (by linarith [h.collarWidth_pos]) hs,
      smoothLowerTruncation_of_le_left (by linarith [h.collarWidth_pos]) le_rfl]

variable {h}

/-- At the point `(s, x)` of the end with `s ≥ -ε / 4`, the function `completionHeight` is the
end coordinate `s`. -/
theorem completionHeight_completionEnd {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : -h.collarWidth / 4 ≤ q.1) : h.completionHeight (h.completionEnd q) = q.1 := by
  rw [completionHeight_def, endCoordComp_completionEnd _ (by linarith [h.collarWidth_pos]),
    smoothLowerTruncation_of_right_le (by linarith [h.collarWidth_pos]) hq]

/-- Off the image of `[-ε / 4, ∞) × ∂W`, the function `completionHeight` is below `-ε / 4`. -/
theorem completionHeight_lt_of_notMem {z : h.Completion}
    (hz : z ∉ h.completionEnd '' (Ici (-h.collarWidth / 4) ×ˢ univ)) :
    h.completionHeight z < -h.collarWidth / 4 := by
  have hab : -h.collarWidth / 2 < -h.collarWidth / 4 := by linarith [h.collarWidth_pos]
  by_cases hz' : z ∈ h.completionEnd '' (Ioi (-h.collarWidth) ×ˢ univ)
  · obtain ⟨q, hq, rfl⟩ := hz'
    rw [completionHeight_def, endCoordComp_completionEnd _ hq.1]
    exact smoothLowerTruncation_lt_of_lt hab
      (lt_of_not_ge fun hle ↦ hz ⟨q, ⟨hle, trivial⟩, rfl⟩)
  · rw [completionHeight_def, endCoordComp_of_notMem_image_Ioi _ hz']
    exact smoothLowerTruncation_lt_of_lt hab hab

/-- Off the image of `[-ε / 4, ∞) × ∂W`, the function `completionHeight` is negative. -/
theorem completionHeight_neg_of_notMem {z : h.Completion}
    (hz : z ∉ h.completionEnd '' (Ici (-h.collarWidth / 4) ×ˢ univ)) :
    h.completionHeight z < 0 :=
  (completionHeight_lt_of_notMem hz).trans (by linarith [h.collarWidth_pos])

/-- A point where `completionHeight` is at least `-ε / 4` is the point `(s, x)` of the end with
`s` this value. -/
theorem exists_completionEnd_eq_of_le_completionHeight {z : h.Completion}
    (hz : -h.collarWidth / 4 ≤ h.completionHeight z) :
    ∃ x : (𝓡∂ (n + 1)).boundary W, h.completionEnd (h.completionHeight z, x) = z := by
  by_contra hne
  refine (completionHeight_lt_of_notMem fun ⟨q, hq, hqz⟩ ↦ hne ⟨q.2, ?_⟩).not_ge hz
  rw [← hqz, completionHeight_completionEnd hq.1]

/-- At the point `(s, x)` of the end with `s > -ε / 4`, the derivative of `completionHeight`
along the Liouville field of the completion is `1`. -/
theorem mvfderiv_completionHeight_completionEnd {q : ℝ × (𝓡∂ (n + 1)).boundary W}
    (hq : -h.collarWidth / 4 < q.1) :
    mvfderiv (𝓡 (n + 1)) h.completionHeight (h.completionEnd q)
      (h.completionField (h.completionEnd q)) = 1 := by
  -- Near `q.1`, the truncation is the identity.
  have hid : smoothLowerTruncation (-h.collarWidth / 2) (-h.collarWidth / 4) =ᶠ[𝓝 q.1] id :=
    Filter.eventually_of_mem (Ioi_mem_nhds hq) fun _ ht ↦
      smoothLowerTruncation_of_right_le (by linarith [h.collarWidth_pos]) (le_of_lt ht)
  rw [completionHeight_def, mvfderiv_endCoordComp_completionEnd
    (by linarith [h.collarWidth_pos])
      ((contDiff_smoothLowerTruncation _ _ (n := 1)).differentiable one_ne_zero _),
      hid.deriv_eq, deriv_id]

/-- On a level `T ≥ 0` of `completionHeight`, its derivative along the Liouville field of the
completion is `1`. -/
theorem mvfderiv_completionHeight_of_eq {T : ℝ} (hT : 0 ≤ T) {z : h.Completion}
    (hz : h.completionHeight z = T) :
    mvfderiv (𝓡 (n + 1)) h.completionHeight z (h.completionField z) = 1 := by
  have hε := h.collarWidth_pos
  obtain ⟨x, hx⟩ := exists_completionEnd_eq_of_le_completionHeight (h := h) (z := z)
    (by linarith)
  rw [← hx]
  exact mvfderiv_completionHeight_completionEnd (by simp only; linarith)

/-- Every `T ≥ 0` is a regular value of `completionHeight`. -/
theorem isRegularValue_completionHeight {T : ℝ} (hT : 0 ≤ T) :
    IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ) h.completionHeight T :=
  isRegularValue_iff.2 fun z hz ↦
    isRegularPoint_iff_mvfderiv_ne_zero.2 fun h0 ↦ by
      simpa [h0] using mvfderiv_completionHeight_of_eq hT hz

/-- For `c ≥ -ε / 4`, the level `c` of `completionHeight` is the slice `{c} × ∂W` of the end. -/
theorem setOfPred_completionHeight_eq {c : ℝ} (hc : -h.collarWidth / 4 ≤ c) :
    {z | h.completionHeight z = c} = h.completionEnd '' ({c} ×ˢ univ) := by
  ext z
  rw [mem_ofPred_eq]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_completionEnd_eq_of_le_completionHeight (h := h)
      (hc.trans_eq hz.symm)
    exact ⟨(c, x), ⟨rfl, trivial⟩, by rw [← hx, hz]⟩
  · rintro ⟨q, ⟨hq, -⟩, rfl⟩
    exact (completionHeight_completionEnd (hc.trans_eq hq.symm)).trans hq

/-- The sublevel `{f ≤ 0}` of `f = completionHeight` is the image of `W`. -/
theorem setOfPred_completionHeight_nonpos :
    {z | h.completionHeight z ≤ 0} = range h.toCompletion := by
  have hab : -h.collarWidth / 2 < -h.collarWidth / 4 := by linarith [h.collarWidth_pos]
  have hc : -h.collarWidth / 4 ≤ 0 := by linarith [h.collarWidth_pos]
  rw [completionHeight_def]
  exact h.setOfPred_endCoordComp_nonpos fun _ _ ↦ by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, smoothLowerTruncation_lt_iff hab hc,
      smoothLowerTruncation_eq_iff hab hc]

variable (h) in
/-- The boundary of `W`, included in the completion as the slice `{0} × ∂W` of the end, is the
frontier of the image of `W`. -/
theorem range_completionEnd_zero :
    range (fun x : (𝓡∂ (n + 1)).boundary W ↦ h.completionEnd (0, x)) =
      frontier (range h.toCompletion) := by
  rw [← h.setOfPred_completionHeight_nonpos, IsRegularValue.frontier_setOfPred_le
    (isRegularValue_completionHeight le_rfl)
    (isClosed_le h.contMDiff_completionHeight.continuous continuous_const)
    (isOpen_lt h.contMDiff_completionHeight.continuous continuous_const)
    fun _ _ ↦ BoundarylessManifold.isInteriorPoint,
    setOfPred_completionHeight_eq (by linarith [h.collarWidth_pos]), singleton_prod, image_image,
    image_univ]

/-- On the image of `W`, the function `completionHeight` is at most `0`. -/
theorem completionHeight_toCompletion_nonpos (p : W) :
    h.completionHeight (h.toCompletion p) ≤ 0 :=
  (setOfPred_completionHeight_nonpos (h := h)).ge (mem_range_self p)

/-- Where `completionHeight` is nonnegative, the retraction onto `W` is a boundary point. -/
theorem completionRetraction_mem_boundary {z : h.Completion} (hz : 0 ≤ h.completionHeight z) :
    h.completionRetraction z ∈ (𝓡∂ (n + 1)).boundary W := by
  obtain ⟨x, hx⟩ := exists_completionEnd_eq_of_le_completionHeight
    ((by linarith [h.collarWidth_pos] : -h.collarWidth / 4 ≤ 0).trans hz)
  rw [← hx, h.completionRetraction_completionEnd hz]
  exact x.property

variable (h) in
/-- **Maps out of the completion, glued from `W` and the end.** Given a continuous map `j` on
`W` and a map `g` on `ℝ × ∂W`, continuous on `[0, ∞) × ∂W` and equal to `j` on `{0} × ∂W`, the
continuous map on the completion that is `j` on `W` and `g` at the points `(s, x)` of the end
with `s ≥ 0` (`completionGlue_toCompletion`, `completionGlue_completionEnd`). It is
`g (f z, r z)` where `f = completionHeight` is nonnegative, `r` being the retraction onto `W`,
and `j (r z)` elsewhere. -/
noncomputable def completionGlue {X : Type*} [TopologicalSpace X] (j : C(W, X))
    (g : ℝ × (𝓡∂ (n + 1)).boundary W → X) (hg : ContinuousOn g (Ici 0 ×ˢ univ))
    (hgj : ∀ x, g (0, x) = j x) : C(h.Completion, X) where
  toFun z := if hz : 0 ≤ h.completionHeight z then
      g (h.completionHeight z, ⟨h.completionRetraction z, completionRetraction_mem_boundary hz⟩)
    else j (h.completionRetraction z)
  continuous_toFun := by
    have hf := h.contMDiff_completionHeight.continuous
    let G : h.Completion → X := fun z ↦ if hz : 0 ≤ h.completionHeight z then
      g (h.completionHeight z, ⟨h.completionRetraction z, completionRetraction_mem_boundary hz⟩)
      else j (h.completionRetraction z)
    -- On the closed set `{0 ≤ f}`, the map is `g` composed with a continuous map.
    have hG : ContinuousOn G {z | 0 ≤ h.completionHeight z} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hg.comp_continuous ((hf.comp continuous_subtypeVal).prodMk
        ((h.completionRetraction.continuous.comp continuous_subtypeVal).subtype_mk
          fun z ↦ completionRetraction_mem_boundary z.property))
        fun z ↦ ⟨z.property, trivial⟩).congr
        fun z ↦ by
          simp only [Function.comp_apply, Set.domRestrict, G]
          rw [dite_eq_left (show 0 ≤ h.completionHeight z from z.property)]
    refine (continuous_if_le (f := fun _ ↦ (0 : ℝ)) continuous_const hf hG
      (j.continuous.comp h.completionRetraction.continuous).continuousOn
      fun z hz ↦ ?_).congr fun z ↦ ?_
    · simp only [G, Function.comp_apply]
      rw [dite_eq_left hz.le]
      have hb := completionRetraction_mem_boundary hz.le
      calc g (h.completionHeight z, ⟨h.completionRetraction z, _⟩)
          = g (0, ⟨h.completionRetraction z, hb⟩) := congrArg g (Prod.ext hz.symm rfl)
        _ = j (h.completionRetraction z) := hgj _
    · simp only [G]
      split_ifs <;> rfl

theorem completionGlue_def {X : Type*} [TopologicalSpace X] (j : C(W, X))
    (g : ℝ × (𝓡∂ (n + 1)).boundary W → X) (hg : ContinuousOn g (Ici 0 ×ˢ univ))
    (hgj : ∀ x, g (0, x) = j x) (z : h.Completion) :
    h.completionGlue j g hg hgj z = if hz : 0 ≤ h.completionHeight z then
      g (h.completionHeight z, ⟨h.completionRetraction z, completionRetraction_mem_boundary hz⟩)
    else j (h.completionRetraction z) :=
  (rfl)

/-- On `W`, the glued map `completionGlue j g` is `j`. -/
@[simp]
theorem completionGlue_toCompletion {X : Type*} [TopologicalSpace X] (j : C(W, X))
    (g : ℝ × (𝓡∂ (n + 1)).boundary W → X) (hg : ContinuousOn g (Ici 0 ×ˢ univ))
    (hgj : ∀ x, g (0, x) = j x) (p : W) :
    h.completionGlue j g hg hgj (h.toCompletion p) = j p := by
  rw [completionGlue_def]
  split_ifs with hz
  · have h0 := le_antisymm (completionHeight_toCompletion_nonpos p) hz
    have hp := completionRetraction_mem_boundary hz
    simp only [h.completionRetraction_toCompletion] at hp
    calc g (h.completionHeight (h.toCompletion p), ⟨h.completionRetraction _, _⟩)
        = g (0, ⟨p, hp⟩) := by simp only [h0, h.completionRetraction_toCompletion]
      _ = j p := hgj _
  · rw [h.completionRetraction_toCompletion]

/-- At the point `(s, x)` of the end with `s ≥ 0`, the glued map `completionGlue j g` is
`g (s, x)`. -/
theorem completionGlue_completionEnd {X : Type*} [TopologicalSpace X] (j : C(W, X))
    (g : ℝ × (𝓡∂ (n + 1)).boundary W → X) (hg : ContinuousOn g (Ici 0 ×ˢ univ))
    (hgj : ∀ x, g (0, x) = j x) {s : ℝ} (hs : 0 ≤ s) (x : (𝓡∂ (n + 1)).boundary W) :
    h.completionGlue j g hg hgj (h.completionEnd (s, x)) = g (s, x) := by
  have hfs : h.completionHeight (h.completionEnd (s, x)) = s :=
    completionHeight_completionEnd (by linarith [h.collarWidth_pos])
  rw [completionGlue_def, dite_eq_left (by rw [hfs]; exact hs)]
  congr 1
  exact Prod.ext hfs (Subtype.ext (h.completionRetraction_completionEnd hs x))

/-- At the image of an interior point of `W`, the function `completionHeight` is negative. -/
theorem completionHeight_toCompletion_neg {p : W} (hp : p ∈ (𝓡∂ (n + 1)).interior W) :
    h.completionHeight (h.toCompletion p) < 0 := by
  refine (completionHeight_toCompletion_nonpos p).lt_of_ne fun h0 ↦ ?_
  obtain ⟨q, ⟨hq, -⟩, hqp⟩ :=
    (setOfPred_completionHeight_eq (h := h) (by linarith [h.collarWidth_pos])).subset h0
  have hq0 : q.1 = 0 := mem_singleton_iff.1 hq
  obtain ⟨-, rfl⟩ := (h.completionEnd_eq_toCompletion_iff (by linarith [h.collarWidth_pos])).1 hqp
  exact h.fst_ne_zero_of_collarFlow_mem_interior hp hq0

/-- **The truncation as a set.** For `T ≥ 0`, the sublevel `{f ≤ T}` of
`f = completionHeight` is the image of `W` together with the slab `[0, T] × ∂W` of the end. -/
theorem setOfPred_completionHeight_le {T : ℝ} (hT : 0 ≤ T) :
    {z | h.completionHeight z ≤ T} =
      range h.toCompletion ∪ h.completionEnd '' (Icc 0 T ×ˢ univ) := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases (h.range_toCompletion_union.symm ▸ mem_univ z :
      z ∈ range h.toCompletion ∪ h.completionEnd '' (Ioi 0 ×ˢ univ)) with hz' | ⟨q, ⟨hq, -⟩, rfl⟩
    · exact Or.inl hz'
    · rw [mem_ofPred_eq,
        completionHeight_completionEnd (by linarith [h.collarWidth_pos, mem_Ioi.1 hq])] at hz
      exact Or.inr ⟨q, ⟨⟨(mem_Ioi.1 hq).le, hz⟩, trivial⟩, rfl⟩
  · rintro (⟨p, rfl⟩ | ⟨q, ⟨hq, -⟩, rfl⟩)
    · exact (completionHeight_toCompletion_nonpos p).trans hT
    · rw [mem_ofPred_eq, completionHeight_completionEnd (by linarith [h.collarWidth_pos, hq.1])]
      exact hq.2

/-- For `T ≥ 0`, the strict sublevel `{f < T}` of `f = completionHeight` is the image of the
interior of `W` together with the slab `[0, T) × ∂W` of the end. -/
theorem setOfPred_completionHeight_lt {T : ℝ} (hT : 0 ≤ T) :
    {z | h.completionHeight z < T} =
      h.toCompletion '' (𝓡∂ (n + 1)).interior W ∪ h.completionEnd '' (Ico 0 T ×ˢ univ) := by
  have hε := h.collarWidth_pos
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · by_cases hz' : z ∈ h.completionEnd '' (Ici 0 ×ˢ univ)
    · obtain ⟨q, ⟨hq0, -⟩, rfl⟩ := hz'
      rw [mem_ofPred_eq, completionHeight_completionEnd (by linarith [mem_Ici.1 hq0])] at hz
      exact Or.inr ⟨q, ⟨⟨hq0, hz⟩, trivial⟩, rfl⟩
    · exact Or.inl (h.exists_mem_interior_toCompletion_eq_of_notMem hz')
  · rintro (⟨p, hp, rfl⟩ | ⟨q, ⟨hq, -⟩, rfl⟩)
    · exact (completionHeight_toCompletion_neg hp).trans_le hT
    · rw [mem_ofPred_eq, completionHeight_completionEnd (by linarith [hq.1])]
      exact hq.2

variable (h) in
/-- The atlas of the truncation `{f ≤ T}`, `f = completionHeight`, for `T ≥ 0`: Tau Ceti's atlas
`TauCeti.scalarRegularSublevelChartedSpace` on the sublevel of `f` at its regular value `T`
(`SymplecticGeometry.IsStrongFilling.isRegularValue_completionHeight`), which makes it a manifold
with boundary modelled on the half-space of dimension `n + 1`
(`SymplecticGeometry.IsStrongFilling.isManifold_truncationChartedSpace`). It is reducible, so
that Tau Ceti's results about that atlas apply to it. -/
noncomputable abbrev truncationChartedSpace {T : ℝ} (hT : 0 ≤ T) :
    ChartedSpace (EuclideanHalfSpace (n + 1)) {z | h.completionHeight z ≤ T} :=
  scalarRegularSublevelChartedSpace (h.contMDiff_completionHeight.of_le ENat.LEInfty.out)
    (isRegularValue_completionHeight hT) finrank_euclideanSpace_fin

/-- The atlas `truncationChartedSpace` is Tau Ceti's regular sublevel atlas. -/
theorem truncationChartedSpace_def {T : ℝ} (hT : 0 ≤ T) :
    h.truncationChartedSpace hT =
      scalarRegularSublevelChartedSpace (h.contMDiff_completionHeight.of_le ENat.LEInfty.out)
        (isRegularValue_completionHeight hT) finrank_euclideanSpace_fin :=
  rfl

/-- For `T ≥ 0`, the truncation `{f ≤ T}`, `f = completionHeight`, with the atlas
`truncationChartedSpace`, is a smooth manifold with boundary. -/
theorem isManifold_truncationChartedSpace {T : ℝ} (hT : 0 ≤ T) :
    letI := h.truncationChartedSpace hT
    IsManifold (𝓡∂ (n + 1)) ∞ {z | h.completionHeight z ≤ T} :=
  isManifold_scalarRegularSublevel (isRegularValue_completionHeight hT) finrank_euclideanSpace_fin
    (by simp) h.contMDiff_completionHeight

/-- For `T ≥ 0`, the charted interior of the truncation `{f ≤ T}`, `f = completionHeight`, with
the atlas `truncationChartedSpace`, consists of its points in the image of the interior of `W` or
in the slab `[0, T) × ∂W` of the end. -/
theorem interior_setOfPred_completionHeight_le {T : ℝ} (hT : 0 ≤ T) :
    letI := h.truncationChartedSpace hT
    (𝓡∂ (n + 1)).interior {z | h.completionHeight z ≤ T} =
      Subtype.val ⁻¹'
        (h.toCompletion '' (𝓡∂ (n + 1)).interior W ∪ h.completionEnd '' (Ico 0 T ×ˢ univ)) := by
  rw [interior_scalarRegularSublevel (isRegularValue_completionHeight hT)
    finrank_euclideanSpace_fin (by simp) h.contMDiff_completionHeight,
    ← setOfPred_completionHeight_lt hT, preimage_ofPred_eq]

/-- For `T ≥ 0`, a point of the truncation `{f ≤ T}`, `f = completionHeight`, lies in its charted
interior, for the atlas `truncationChartedSpace`, exactly when `f < T` there. -/
theorem mem_interior_setOfPred_completionHeight_le_iff {T : ℝ} (hT : 0 ≤ T)
    (z : {z | h.completionHeight z ≤ T}) :
    letI := h.truncationChartedSpace hT
    z ∈ (𝓡∂ (n + 1)).interior {z | h.completionHeight z ≤ T} ↔ h.completionHeight z < T := by
  rw [interior_setOfPred_completionHeight_le hT, mem_preimage, ← setOfPred_completionHeight_lt hT,
    mem_ofPred_eq]

variable (h) in
/-- For `ψ` the flow of the Liouville field of the completion and `u ≥ -collarWidth / 4`, the
point `ψ_u (0, x)` of the end has height `u`. -/
theorem completionHeight_flowOf_completionField_completionEnd_zero {u : ℝ}
    (hu : -h.collarWidth / 4 ≤ u) (x : (𝓡∂ (n + 1)).boundary W) :
    h.completionHeight (flowOf h.completionField u (h.completionEnd (0, x))) = u := by
  have hε := h.collarWidth_pos
  rw [h.flowOf_completionField_completionEnd (neg_lt_zero.2 hε) (by linarith), zero_add,
    completionHeight_completionEnd (by linarith)]

/-- For `T ≥ 0`, the boundary of the truncation `{f ≤ T}`, `f = completionHeight`, with the
atlas `truncationChartedSpace`, consists of its points in the slice `{T} × ∂W` of the end. -/
theorem boundary_setOfPred_completionHeight_le {T : ℝ} (hT : 0 ≤ T) :
    letI := h.truncationChartedSpace hT
    (𝓡∂ (n + 1)).boundary {z | h.completionHeight z ≤ T} =
      Subtype.val ⁻¹' (h.completionEnd '' ({T} ×ˢ univ)) := by
  rw [boundary_scalarRegularSublevel (isRegularValue_completionHeight hT)
    finrank_euclideanSpace_fin (by simp) h.contMDiff_completionHeight,
    ← setOfPred_completionHeight_eq (by linarith [h.collarWidth_pos]), preimage_ofPred_eq]

open Classical in
variable (h) in
/-- **The boundary of a truncation is `∂W`.** For `T ≥ 0`, the boundary of the truncation
`{f ≤ T}` of the completion, `f = completionHeight`, with the atlas `truncationChartedSpace` and
the boundary atlas, is diffeomorphic to the boundary `∂W` of `W` by the map sending `x` to the
point `(T, x)` of the end. -/
noncomputable def truncationBoundaryDiffeomorph {T : ℝ} (hT : 0 ≤ T) :
    letI := h.truncationChartedSpace hT
    (𝓡∂ (n + 1)).boundary W ≃ₘ⟮𝓡 n, 𝓡 n⟯ (𝓡∂ (n + 1)).boundary {z | h.completionHeight z ≤ T} :=
  letI := h.truncationChartedSpace hT
  have hε := h.collarWidth_pos
  have hS (x : (𝓡∂ (n + 1)).boundary W) : (T, x) ∈ Ioi (-h.collarWidth) ×ˢ univ :=
    ⟨by simp only [mem_Ioi]; linarith, trivial⟩
  have hlevel (z : h.Completion) :
      h.completionHeight z = T ↔ ∃ x : (𝓡∂ (n + 1)).boundary W, h.completionEnd (T, x) = z := by
    rw [← mem_ofPred_eq (p := fun z ↦ h.completionHeight z = T),
      setOfPred_completionHeight_eq (by linarith)]
    constructor
    · rintro ⟨⟨s, x⟩, ⟨rfl, -⟩, hx⟩
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨(T, x), ⟨rfl, trivial⟩, hx⟩
  have hg := h.contMDiff_completionEnd_mk (T := T) (by linarith)
  -- The inverse of the end map, which `invFunOn` defines only when `∂W` is nonempty.
  if hW : Nonempty ((𝓡∂ (n + 1)).boundary W) then
    boundaryScalarRegularSublevelDiffeomorphOfLeftInverse (isRegularValue_completionHeight hT)
      finrank_euclideanSpace_fin (by simp) h.contMDiff_completionHeight hg hlevel
      ((contMDiff_snd.comp_contMDiffOn (h.isLocalDiffeomorphOn_completionEnd.contMDiffOn_invFunOn
        (isOpen_Ioi.prod isOpen_univ) h.injOn_completionEnd)).mono
        (by rintro _ ⟨x, rfl⟩; exact ⟨(T, x), hS x, rfl⟩))
      fun x ↦ congrArg Prod.snd (h.injOn_completionEnd.leftInvOn_invFunOn (hS x))
  else
    haveI : IsEmpty ((𝓡∂ (n + 1)).boundary W) := not_nonempty_iff.1 hW
    haveI : IsEmpty ((𝓡∂ (n + 1)).boundary {z | h.completionHeight z ≤ T}) := ⟨fun q ↦ by
      obtain ⟨⟨_, x⟩, -, -⟩ := (boundary_setOfPred_completionHeight_le hT).le q.property
      exact isEmptyElim x⟩
    Diffeomorph.empty

/-- The diffeomorphism `truncationBoundaryDiffeomorph` sends `x` to the point `(T, x)` of the
end. -/
@[simp]
theorem coe_truncationBoundaryDiffeomorph_apply {T : ℝ} (hT : 0 ≤ T)
    (x : (𝓡∂ (n + 1)).boundary W) :
    ((h.truncationBoundaryDiffeomorph hT x : {z | h.completionHeight z ≤ T}) : h.Completion) =
      h.completionEnd (T, x) := by
  rw [truncationBoundaryDiffeomorph, dite_eq_left ⟨x⟩]
  simp

/-- **The truncations of the completion are strong fillings.** For a strong filling
`(W, σ, Y)` with `U = univ` and compact boundary, and `T ≥ 0`, the sublevel `{f ≤ T}` of the
function `f = completionHeight` on the completion, with the atlas `truncationChartedSpace`, the
pull-back of the symplectic form of the completion and the pull-back of its Liouville field along
the inclusion, is a strong filling whose field is Liouville everywhere. -/
theorem isStrongFilling_setOfPred_completionHeight_le (h : IsStrongFilling σ univ Y) {T : ℝ}
    (hT : 0 ≤ T) :
    letI := h.truncationChartedSpace hT
    haveI := h.isManifold_truncationChartedSpace hT
    IsStrongFilling
      (SmoothForm.mpullback Subtype.val
        (contMDiff_subtypeVal_scalarRegularSublevel (isRegularValue_completionHeight hT)
          finrank_euclideanSpace_fin (by simp) h.contMDiff_completionHeight) h.completionForm)
      univ (VectorField.mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) Subtype.val h.completionField) :=
  isStrongFilling_scalarRegularSublevel finrank_euclideanSpace_fin h.isSymplectic_completionForm
    h.contMDiff_completionField h.isLiouvilleVectorField_completionField
    h.contMDiff_completionHeight (isRegularValue_completionHeight hT) fun _ hz ↦ by
      rw [mvfderiv_completionHeight_of_eq hT hz]
      exact one_pos

/-- **The primitive of a truncation.** For `T ≥ 0`, on the truncation `{completionHeight ≤ T}` with
the atlas `truncationChartedSpace`, the primitive `ι_{Y'} σ'` of the strong filling of
`isStrongFilling_setOfPred_completionHeight_le`, where `σ'` and `Y'` are the pull-backs of
`completionForm` and `completionField` along the inclusion, is the pull-back of
`-completionPrimitive` along the inclusion. -/
theorem interior_mpullback_completionField_completionForm {T : ℝ} (hT : 0 ≤ T) :
    letI := h.truncationChartedSpace hT
    haveI := h.isManifold_truncationChartedSpace hT
    RoughForm.interior
        (VectorField.mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) Subtype.val h.completionField)
        (SmoothForm.mpullback Subtype.val
          (contMDiff_subtypeVal_scalarRegularSublevel (isRegularValue_completionHeight hT)
            finrank_euclideanSpace_fin (by simp) h.contMDiff_completionHeight)
          h.completionForm).val =
      (SmoothForm.mpullback Subtype.val
          (contMDiff_subtypeVal_scalarRegularSublevel (isRegularValue_completionHeight hT)
            finrank_euclideanSpace_fin (by simp) h.contMDiff_completionHeight)
          (-h.completionPrimitive)).val := by
  let _ := h.truncationChartedSpace hT
  have _ := h.isManifold_truncationChartedSpace hT
  have hY (y : {z | h.completionHeight z ≤ T}) :
      mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) Subtype.val y
        (VectorField.mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) Subtype.val h.completionField y) =
      h.completionField y :=
    VectorField.mfderiv_apply_mpullback (isInvertible_mfderiv_subtypeVal_scalarRegularSublevel
      (h.contMDiff_completionHeight.of_le (by simp)) (isRegularValue_completionHeight hT)
      finrank_euclideanSpace_fin y) _
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, ← mpullback_interior _ _ _ _ hY,
    h.interior_completionField_completionForm]

/-- On the truncation `{f ≤ T}`, `T ≥ 0`, of the completion, `f = completionHeight`, with the
atlas `truncationChartedSpace`, the restriction of `f` has derivative `1` along the pull-back of
the Liouville field of the completion at every point where `f ≥ 0`. -/
theorem mvfderiv_completionHeight_comp_subtypeVal_of_nonneg {T : ℝ} (hT : 0 ≤ T)
    {z : {z | h.completionHeight z ≤ T}} (hz : 0 ≤ h.completionHeight z) :
    letI := h.truncationChartedSpace hT
    mvfderiv (𝓡∂ (n + 1)) (h.completionHeight ∘ Subtype.val) z
        (VectorField.mpullback (𝓡∂ (n + 1)) (𝓡 (n + 1)) Subtype.val h.completionField z) =
      1 := by
  let _ := h.truncationChartedSpace hT
  have _ := h.isManifold_truncationChartedSpace hT
  rw [VectorField.mvfderiv_comp_apply_mpullback
    ((h.contMDiff_completionHeight _).mdifferentiableAt (by simp))
    (isInvertible_mfderiv_subtypeVal_scalarRegularSublevel
      (h.contMDiff_completionHeight.of_le (by simp)) (isRegularValue_completionHeight hT)
      finrank_euclideanSpace_fin z)]
  exact mvfderiv_completionHeight_of_eq hz rfl

end

/-! ### Compact `W` -/

variable [CompactSpace W]

/-- When `W` is compact, every sublevel `{f ≤ T}` of `f = completionHeight` is compact, for
every real `T`, negative ones included. -/
theorem isCompact_setOfPred_completionHeight_le {h : IsStrongFilling σ U Y} (T : ℝ) :
    IsCompact {z | h.completionHeight z ≤ T} := by
  have hK : IsCompact {z | h.completionHeight z ≤ max T 0} := by
    rw [setOfPred_completionHeight_le (le_max_right T 0)]
    exact (isCompact_range h.contMDiff_toCompletion.continuous).union
      (h.isCompact_completionEnd_image_Icc (by linarith [h.collarWidth_pos]))
  exact hK.of_isClosed_subset
    (isClosed_le h.contMDiff_completionHeight.continuous continuous_const)
    fun _ hz ↦ le_trans hz (le_max_left T 0)

/-- When `W` is compact, every truncation `{f ≤ T}` of the completion, `f = completionHeight`,
is a compact space. -/
instance compactSpace_setOfPred_completionHeight_le {h : IsStrongFilling σ U Y} (T : ℝ) :
    CompactSpace {z | h.completionHeight z ≤ T} :=
  isCompact_iff_compactSpace.1 (isCompact_setOfPred_completionHeight_le T)

/-- **The flow-out of the boundary stays below a positive height before that time.** For a
strong filling `(W, σ, Y)` with `Y` Liouville on all of `W` and `W` compact, `ψ` the flow of the
Liouville field of its completion, and `0 < T`, the point `ψ_u (0, x)` with `u < T` lies in the
strict sublevel `{completionHeight < T}`. -/
theorem completionHeight_flowOf_completionField_completionEnd_zero_lt
    (h : IsStrongFilling σ univ Y) {T u : ℝ} (hT : 0 < T) (hu : u < T)
    (x : (𝓡∂ (n + 1)).boundary W) :
    h.completionHeight (flowOf h.completionField u (h.completionEnd (0, x))) < T := by
  rcases le_or_gt u 0 with hu0 | hu0
  · -- Up to time `0` the flow stays in the image of `W`, where the height is nonpositive.
    obtain ⟨p, hp⟩ := (h.isLiouvilleCompletion_completion.flowOf_mem_iff_of_mem_frontier
      h.interior_completionField_completionForm
      (h.range_completionEnd_zero ▸ mem_range_self x)).2 hu0
    rw [← hp]
    exact (completionHeight_toCompletion_nonpos p).trans_lt hT
  · rw [h.completionHeight_flowOf_completionField_completionEnd_zero
      (by linarith [h.collarWidth_pos]) x]
    exact hu

end IsStrongFilling

end SymplecticGeometry

end
