/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Liouville.Domain
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Sublevel
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelBoundary
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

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

The boundary of `{f ≤ T}` is the slice `{T} × ∂W` of the end, so `x ↦ (T, x)` is a bijection
from `∂W` onto it. It is smooth because its composite with the inclusion of the boundary into the
completion is (`TauCeti.contMDiff_iff_comp_coe_boundary_scalarRegularSublevel`). Its inverse is
the second coordinate of the inverse of the end map, which is smooth on the image of the end
since the end map is an injective local diffeomorphism there
(`TauCeti.IsLocalDiffeomorphOn.contMDiffOn_invFunOn`).

## Main definitions

* `SymplecticGeometry.IsStrongFilling.completionHeight`: a smooth function on the completion,
  equal to the end coordinate on `[-ε / 4, ∞) × ∂W`.
* `SymplecticGeometry.IsStrongFilling.truncationBoundaryDiffeomorph`: for `T ≥ 0`, the
  diffeomorphism from `∂W` onto the boundary of the truncation `{f ≤ T}` sending `x` to the
  point `(T, x)` of the end
  (`SymplecticGeometry.IsStrongFilling.coe_truncationBoundaryDiffeomorph_apply`).

## Main results

* `SymplecticGeometry.IsStrongFilling.completionHeight_completionEnd`,
  `SymplecticGeometry.IsStrongFilling.completionHeight_lt_of_notMem`: its values.
* `SymplecticGeometry.IsStrongFilling.isRegularValue_completionHeight`: every `T ≥ 0` is a
  regular value of it, and its derivative along `Ŷ` is `1` on the level `T`
  (`SymplecticGeometry.IsStrongFilling.mvfderiv_completionHeight_of_eq`).
* `SymplecticGeometry.IsStrongFilling.isStrongFilling_setOf_completionHeight_le`: for `T ≥ 0`,
  the sublevel `{f ≤ T}` is a strong filling.
* `SymplecticGeometry.IsStrongFilling.setOf_completionHeight_le`,
  `SymplecticGeometry.IsStrongFilling.setOf_completionHeight_lt`,
  `SymplecticGeometry.IsStrongFilling.setOf_completionHeight_eq`: for `T ≥ 0`, the sets
  `{f ≤ T}`, `{f < T}` and `{f = T}` in terms of `W`, its interior and the end, and
  `SymplecticGeometry.IsStrongFilling.setOf_completionHeight_nonpos`: `{f ≤ 0}` is the image of
  `W`.
* `SymplecticGeometry.IsStrongFilling.interior_setOf_completionHeight_le`,
  `SymplecticGeometry.IsStrongFilling.boundary_setOf_completionHeight_le`: the charted interior
  of the truncation is the part over `{f < T}`, and its boundary the part over the slice
  `{T} × ∂W` of the end.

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
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)]

variable {σ : SmoothTwoForm (𝓡∂ (n + 1)) W} {U : Set W}
  {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

namespace IsStrongFilling

variable (h : IsStrongFilling σ U Y)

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
theorem setOf_completionHeight_eq {c : ℝ} (hc : -h.collarWidth / 4 ≤ c) :
    {z | h.completionHeight z = c} = h.completionEnd '' ({c} ×ˢ univ) := by
  ext z
  rw [mem_ofPred_eq]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_completionEnd_eq_of_le_completionHeight (h := h)
      (hc.trans_eq hz.symm)
    exact ⟨(c, x), ⟨rfl, trivial⟩, by rw [← hx, hz]⟩
  · rintro ⟨q, ⟨hq, -⟩, rfl⟩
    exact (completionHeight_completionEnd (hc.trans_eq hq.symm)).trans hq

/-- On the image of `W`, the function `completionHeight` is at most `0`. -/
theorem completionHeight_toCompletion_nonpos (p : W) :
    h.completionHeight (h.toCompletion p) ≤ 0 := by
  have hε := h.collarWidth_pos
  by_cases hp : h.toCompletion p ∈ h.completionEnd '' (Ici (-h.collarWidth / 4) ×ˢ univ)
  · obtain ⟨q, ⟨hq, -⟩, hqp⟩ := hp
    rw [← hqp, completionHeight_completionEnd hq]
    exact ((h.completionEnd_eq_toCompletion_iff (by linarith [mem_Ici.1 hq])).1 hqp).1
  · exact (completionHeight_neg_of_notMem hp).le

/-- At the image of an interior point of `W`, the function `completionHeight` is negative. -/
theorem completionHeight_toCompletion_neg {p : W} (hp : p ∈ (𝓡∂ (n + 1)).interior W) :
    h.completionHeight (h.toCompletion p) < 0 := by
  refine (completionHeight_toCompletion_nonpos p).lt_of_ne fun h0 ↦ ?_
  obtain ⟨q, ⟨hq, -⟩, hqp⟩ :=
    (setOf_completionHeight_eq (h := h) (by linarith [h.collarWidth_pos])).subset h0
  have hq0 : q.1 = 0 := mem_singleton_iff.1 hq
  obtain ⟨-, rfl⟩ := (h.completionEnd_eq_toCompletion_iff (by linarith [h.collarWidth_pos])).1 hqp
  exact h.fst_ne_zero_of_collarFlow_mem_interior hp hq0

/-- **The truncation as a set.** For `T ≥ 0`, the sublevel `{f ≤ T}` of
`f = completionHeight` is the image of `W` together with the slab `[0, T] × ∂W` of the end. -/
theorem setOf_completionHeight_le {T : ℝ} (hT : 0 ≤ T) :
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

/-- The sublevel `{f ≤ 0}` of `f = completionHeight` is the image of `W`. -/
theorem setOf_completionHeight_nonpos :
    {z | h.completionHeight z ≤ 0} = range h.toCompletion := by
  rw [setOf_completionHeight_le le_rfl, union_eq_left]
  rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
  rw [show q = (0, q.2) from Prod.ext (le_antisymm hq.2 hq.1) rfl, completionEnd_zero]
  exact mem_range_self _

/-- For `T ≥ 0`, the strict sublevel `{f < T}` of `f = completionHeight` is the image of the
interior of `W` together with the slab `[0, T) × ∂W` of the end. -/
theorem setOf_completionHeight_lt {T : ℝ} (hT : 0 ≤ T) :
    {z | h.completionHeight z < T} =
      h.toCompletion '' (𝓡∂ (n + 1)).interior W ∪ h.completionEnd '' (Ico 0 T ×ˢ univ) := by
  have hε := h.collarWidth_pos
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases h.exists_completionEnd_or_toCompletion z with ⟨q, ⟨hq, -⟩, rfl⟩ | hp
    · rcases lt_or_ge q.1 0 with hq0 | hq0
      · exact Or.inl ⟨h.collarFlow q, h.collarFlow_mem_interior ⟨hq, hq0⟩ q.2,
          (h.completionEnd_eq_toCompletion ⟨hq, hq0.le⟩ q.2).symm⟩
      · rw [mem_ofPred_eq, completionHeight_completionEnd (by linarith)] at hz
        exact Or.inr ⟨q, ⟨⟨hq0, hz⟩, trivial⟩, rfl⟩
    · exact Or.inl hp
  · rintro (⟨p, hp, rfl⟩ | ⟨q, ⟨hq, -⟩, rfl⟩)
    · exact (completionHeight_toCompletion_neg hp).trans_le hT
    · rw [mem_ofPred_eq, completionHeight_completionEnd (by linarith [hq.1])]
      exact hq.2

/-- For `T ≥ 0`, the charted interior of the truncation `{f ≤ T}`, `f = completionHeight`, with
Tau Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace`, consists of its points in the image
of the interior of `W` or in the slab `[0, T) × ∂W` of the end. -/
theorem interior_setOf_completionHeight_le {T : ℝ} (hT : 0 ≤ T) :
    letI := scalarRegularSublevelChartedSpace (h.contMDiff_completionHeight.of_le (by simp))
      (isRegularValue_completionHeight hT) finrank_euclideanSpace_fin
    (𝓡∂ (n + 1)).interior {z | h.completionHeight z ≤ T} =
      Subtype.val ⁻¹'
        (h.toCompletion '' (𝓡∂ (n + 1)).interior W ∪ h.completionEnd '' (Ico 0 T ×ˢ univ)) := by
  rw [interior_scalarRegularSublevel (isRegularValue_completionHeight hT)
    finrank_euclideanSpace_fin (by simp) h.contMDiff_completionHeight,
    ← setOf_completionHeight_lt hT, preimage_ofPred_eq]

/-- For `T ≥ 0`, the boundary of the truncation `{f ≤ T}`, `f = completionHeight`, with Tau
Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace`, consists of its points in the slice
`{T} × ∂W` of the end. -/
theorem boundary_setOf_completionHeight_le {T : ℝ} (hT : 0 ≤ T) :
    letI := scalarRegularSublevelChartedSpace (h.contMDiff_completionHeight.of_le (by simp))
      (isRegularValue_completionHeight hT) finrank_euclideanSpace_fin
    (𝓡∂ (n + 1)).boundary {z | h.completionHeight z ≤ T} =
      Subtype.val ⁻¹' (h.completionEnd '' ({T} ×ˢ univ)) := by
  rw [boundary_scalarRegularSublevel (isRegularValue_completionHeight hT)
    finrank_euclideanSpace_fin (by simp) h.contMDiff_completionHeight,
    ← setOf_completionHeight_eq (by linarith [h.collarWidth_pos]), preimage_ofPred_eq]

/-- For `T ≥ 0`, the point `(T, x)` of the end, as a point of the truncation `{f ≤ T}`,
`f = completionHeight`, lies on its boundary. -/
private theorem completionEnd_mem_boundary_setOf_completionHeight_le {T : ℝ} (hT : 0 ≤ T)
    (x : (𝓡∂ (n + 1)).boundary W) :
    letI := scalarRegularSublevelChartedSpace (h.contMDiff_completionHeight.of_le (by simp))
      (isRegularValue_completionHeight hT) finrank_euclideanSpace_fin
    (⟨h.completionEnd (T, x), (completionHeight_completionEnd
        (by simp only; linarith [h.collarWidth_pos])).le⟩ : {z | h.completionHeight z ≤ T}) ∈
      (𝓡∂ (n + 1)).boundary {z | h.completionHeight z ≤ T} := by
  rw [boundary_setOf_completionHeight_le hT]
  exact ⟨(T, x), ⟨rfl, trivial⟩, rfl⟩

variable (h) in
/-- **The boundary of a truncation is `∂W`.** For `T ≥ 0`, the boundary of the truncation
`{f ≤ T}` of the completion, `f = completionHeight`, with Tau Ceti's atlas
`TauCeti.scalarRegularSublevelChartedSpace` and the boundary atlas, is diffeomorphic to the
boundary `∂W` of `W` by the map sending `x` to the point `(T, x)` of the end. -/
noncomputable def truncationBoundaryDiffeomorph {T : ℝ} (hT : 0 ≤ T) :
    letI := scalarRegularSublevelChartedSpace (h.contMDiff_completionHeight.of_le (by simp))
      (isRegularValue_completionHeight hT) finrank_euclideanSpace_fin
    (𝓡∂ (n + 1)).boundary W ≃ₘ⟮𝓡 n, 𝓡 n⟯ (𝓡∂ (n + 1)).boundary {z | h.completionHeight z ≤ T} :=
  letI := scalarRegularSublevelChartedSpace (h.contMDiff_completionHeight.of_le (by simp))
    (isRegularValue_completionHeight hT) finrank_euclideanSpace_fin
  have hε := h.collarWidth_pos
  have hreg := isRegularValue_completionHeight (h := h) hT
  have hS (x : (𝓡∂ (n + 1)).boundary W) : (T, x) ∈ Ioi (-h.collarWidth) ×ˢ univ :=
    ⟨by simp only [mem_Ioi]; linarith, trivial⟩
  let g : (𝓡∂ (n + 1)).boundary W → (𝓡∂ (n + 1)).boundary {z | h.completionHeight z ≤ T} :=
    fun x ↦ ⟨_, completionEnd_mem_boundary_setOf_completionHeight_le hT x⟩
  have hbij : Bijective g := by
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · have := Subtype.ext_iff.1 (Subtype.ext_iff.1 hxy)
      exact congrArg Prod.snd (h.injOn_completionEnd (hS x) (hS y) this)
    · obtain ⟨⟨s, x⟩, ⟨hs, -⟩, hx⟩ := (boundary_setOf_completionHeight_le hT).le z.property
      obtain rfl : s = T := hs
      exact ⟨x, Subtype.ext (Subtype.ext hx)⟩
  let e := Equiv.ofBijective g hbij
  { toEquiv := e
    contMDiff_toFun := by
      refine (contMDiff_iff_comp_coe_boundary_scalarRegularSublevel hreg finrank_euclideanSpace_fin
        (by simp) h.contMDiff_completionHeight le_rfl).2 ?_
      exact h.contMDiffOn_completionEnd.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) hS
    contMDiff_invFun := by
      rcases isEmpty_or_nonempty ((𝓡∂ (n + 1)).boundary W) with hW | hW
      · exact fun z ↦ isEmptyElim (e.symm z)
      have hι := (isSmoothEmbedding_coe_boundary_scalarRegularSublevel hreg
        finrank_euclideanSpace_fin (by simp) h.contMDiff_completionHeight).contMDiff
      have hinv := h.isLocalDiffeomorphOn_completionEnd.contMDiffOn_invFunOn
        (isOpen_Ioi.prod isOpen_univ) h.injOn_completionEnd
      have key := contMDiff_snd.comp (hinv.comp_contMDiff hι fun z ↦ by
        obtain ⟨x, rfl⟩ := e.surjective z
        exact ⟨(T, x), hS x, rfl⟩)
      convert key using 1
      funext z
      obtain ⟨x, rfl⟩ := e.surjective z
      rw [comp_apply, comp_apply, e.symm_apply_apply]
      exact (congrArg Prod.snd (h.injOn_completionEnd.leftInvOn_invFunOn (hS x))).symm }

/-- The diffeomorphism `truncationBoundaryDiffeomorph` sends `x` to the point `(T, x)` of the
end. -/
@[simp]
theorem coe_truncationBoundaryDiffeomorph_apply {T : ℝ} (hT : 0 ≤ T)
    (x : (𝓡∂ (n + 1)).boundary W) :
    ((h.truncationBoundaryDiffeomorph hT x : {z | h.completionHeight z ≤ T}) : h.Completion) =
      h.completionEnd (T, x) :=
  (rfl)

/-- **The truncations of the completion are strong fillings.** For a strong filling
`(W, σ, Y)` with `U = univ` and compact boundary, and `T ≥ 0`, the sublevel `{f ≤ T}` of the
function `f = completionHeight` on the completion, with Tau Ceti's atlas
`TauCeti.scalarRegularSublevelChartedSpace`, the pull-back of the symplectic form of the
completion and the pull-back of its Liouville field along the inclusion, is a strong filling whose
field is Liouville everywhere. -/
theorem isStrongFilling_setOf_completionHeight_le (h : IsStrongFilling σ univ Y) {T : ℝ}
    (hT : 0 ≤ T) :
    letI := scalarRegularSublevelChartedSpace (h.contMDiff_completionHeight.of_le (by simp))
      (isRegularValue_completionHeight hT) finrank_euclideanSpace_fin
    haveI := isManifold_scalarRegularSublevel (isRegularValue_completionHeight hT)
      finrank_euclideanSpace_fin (by simp) h.contMDiff_completionHeight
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

end IsStrongFilling

end SymplecticGeometry

end
