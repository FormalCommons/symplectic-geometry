/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import Mathlib.MeasureTheory.Integral.Prod
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Prod
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Support
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.LinearAlgebra.Basis.Fin

/-!
# The integral of a product of top forms

Let `B` and `F` be oriented boundaryless manifolds of dimensions `m` and `n`, and let `β` and `γ`
be continuous compactly supported top forms on `B` and on `F`. This file proves the splitting

`∫_{B × F} pr₁^* β ∧ pr₂^* γ = (∫_B β) (∫_F γ)`

for the product orientation `TauCeti.Manifold.Orientation.prod` of `B × F`, in which the tangent
directions of `B` come first, first when `β` is supported in the source of one chart of `B` and `γ`
in the source of one chart of `F`
(`TauCeti.integralTopForm_wedge_mpullback_fst_snd_of_tsupport_subset_chart`), then, for Hausdorff
`B` and `F`, in general (`TauCeti.integralTopForm_wedge_mpullback_fst_snd`). The forms are rough
forms of class `C⁰` rather than smooth forms, so that the pieces `ρ • β` of a form cut by a
partition of unity are forms of the same kind.

The chart-wise proof works in the product of the two charts, whose target is the product of
their targets.
On the block basis `(b₁, 0), …, (b_m, 0), (0, b'₁), …, (0, b'_n)` of `E × E'` the chart coefficient
of `pr₁^* β ∧ pr₂^* γ` is the product of the chart coefficients of `β` on `b` and of `γ` on `b'`
(`TauCeti.mpullback_extChartAt_prod_symm_wedge_mpullback_fst_snd_apply`, which follows from the
block-frame value `TauCeti.RoughForm.wedge_mpullback_fst_snd_apply_append`), the chart sign of
the product lift is the product of the chart signs, and the Haar measure of the block basis is the
product of the Haar measures; Fubini's theorem then splits the chart integral. This adapts the
proof of Tau Ceti's
`TauCeti.integralTopForm_wedge_mpullback_fst_of_tsupport_subset_chart`
(`TauCeti/Geometry/Manifold/DeRham/Integration/FiberFlux.lean`), which treats a product `M × ℂ` with
a form on `M × ℂ` that need not be a wedge of pullbacks, to a product of two arbitrary
factors.

The general case cuts `β` and `γ` into finitely many chart-supported pieces with a continuous
partition of unity (`TauCeti.IsSmoothForm.exists_eq_sum_tsupport_subset`), expands the wedge of
pullbacks as a double sum (`TauCeti.RoughForm.sum_wedge`, `TauCeti.RoughForm.wedge_sum`), and
integrates term by term with `TauCeti.integralTopForm_sum`, as in the proof of Tau Ceti's
`TauCeti.integralTopForm_mextDeriv_eq_zero_of_disjoint_boundary`. No factor need be connected,
compact or nonempty.

When `β` has compact support in an open set `U` of `B`, the splitting over `U × F` with the
restriction of `β` to `U` follows by Tau Ceti's change of variables
`Topology.IsOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt` along the
inclusion of `U`, oriented as a subset of `B`.

## Main results

* `TauCeti.mpullback_extChartAt_prod_symm_wedge_mpullback_fst_snd_apply`: in the product chart,
  the coefficient of `pr₁^* β ∧ pr₂^* γ` on a block basis is the product of the coefficients of
  `β` and of `γ`.
* `TauCeti.integralTopForm_wedge_mpullback_fst_snd_of_tsupport_subset_chart`: the splitting
  `∫ pr₁^* β ∧ pr₂^* γ = (∫ β) (∫ γ)` for `β` and `γ` supported in one chart each.
* `TauCeti.integralTopForm_wedge_mpullback_fst_snd`: the splitting for all continuous compactly
  supported `β` and `γ` on Hausdorff manifolds.
* `TauCeti.integralTopForm_wedge_mpullback_fst_mpullback_subtypeVal_snd`: the splitting
  `∫_{U × F} pr₁^* (β|_U) ∧ pr₂^* θ = (∫_B β) (∫_F θ)` for a smooth `β` with compact support in
  an open set `U` of `B`, with `U` oriented as a subset of `B`.

## References

* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §3 (integration
  of top forms on oriented manifolds)
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E E' H H' B F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace F] [ChartedSpace H' F]
  [IsManifold I 1 B] [IsManifold J 1 F] [I.Boundaryless] [J.Boundaryless]

/-- **The chart coefficient of a wedge of pullbacks from the two factors.** On the target of the
product chart at `p`, the pullback of `pr₁^* β ∧ pr₂^* γ` along the inverse product chart takes on
the block basis `(b₁, 0), …, (b_m, 0), (0, b'₁), …, (0, b'_n)` the product of the values of the
chart pullbacks of `β` on `b` and of `γ` on `b'`. -/
theorem mpullback_extChartAt_prod_symm_wedge_mpullback_fst_snd_apply {m n : ℕ}
    (β : RoughForm I B ℝ m) (γ : RoughForm J F ℝ n) (p : B × F) {y : E × E'}
    (hy : y ∈ (extChartAt (I.prod J) p).target) (b : Module.Basis (Fin m) ℝ E)
    (b' : Module.Basis (Fin n) ℝ E') :
    mpullback 𝓘(ℝ, E × E') (I.prod J) (extChartAt (I.prod J) p).symm
        (RoughForm.wedge (mpullback (I.prod J) I Prod.fst β) (mpullback (I.prod J) J Prod.snd γ))
        y ((b.prod b').reindex finSumFinEquiv) =
      mpullback 𝓘(ℝ, E) I (extChartAt I p.1).symm β y.1 b *
        mpullback 𝓘(ℝ, E') J (extChartAt J p.2).symm γ y.2 b' := by
  -- The basis vectors are tangent vectors of the model `E × E'` only up to unfolding
  -- `TangentSpace`, so the evaluation lemma is applied with `erw`.
  erw [mpullback_apply, mpullback_apply, mpullback_apply]
  have hv : (fun i ↦ mfderiv 𝓘(ℝ, E × E') (I.prod J) (extChartAt (I.prod J) p).symm y
      (((b.prod b').reindex finSumFinEquiv) i)) =
      Fin.append (fun i ↦ ((mfderiv 𝓘(ℝ, E) I (extChartAt I p.1).symm y.1 (b i), 0) : E × E'))
        fun j ↦ ((0, mfderiv 𝓘(ℝ, E') J (extChartAt J p.2).symm y.2 (b' j)) : E × E') := by
    funext i
    rw [Module.Basis.coe_prod_reindex_finSumFinEquiv, mfderiv_extChartAt_symm_prod_apply hy]
    induction i using Fin.addCases
    · simp only [Fin.append_left]
      exact Prod.ext rfl (map_zero _)
    · simp only [Fin.append_right]
      exact Prod.ext (map_zero _) rfl
  rw [hv]
  exact (RoughForm.wedge_mpullback_fst_snd_apply_append β γ _ _ _).trans
    (by rw [extChartAt_prod_symm_apply])

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- **The integral of a product of top forms, in one chart of each factor.** Let `β` and `γ` be
continuous compactly supported top forms on oriented boundaryless manifolds `B` and `F`, with the
support of `β` in the source of the chart at `x₀` and that of `γ` in the source of the chart at
`y₀`. Then `∫_{B × F} pr₁^* β ∧ pr₂^* γ = (∫_B β) (∫_F γ)` for the product orientation. -/
theorem integralTopForm_wedge_mpullback_fst_snd_of_tsupport_subset_chart {m n : ℕ}
    (o : Manifold.Orientation I B (Fin m)) (o' : Manifold.Orientation J F (Fin n))
    {β : RoughForm I B ℝ m} {γ : RoughForm J F ℝ n} (hβ : IsSmoothForm I 0 β)
    (hγ : IsSmoothForm J 0 γ) (hβc : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) β))
    (hγc : IsCompact (_root_.tsupport (α := E' [⋀^Fin n]→L[ℝ] ℝ) γ)) {x₀ : B} {y₀ : F}
    (hβx : _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) β ⊆ (chartAt H x₀).source)
    (hγy : _root_.tsupport (α := E' [⋀^Fin n]→L[ℝ] ℝ) γ ⊆ (chartAt H' y₀).source) :
    integralTopForm (o.prod o')
        (RoughForm.wedge (mpullback (I.prod J) I Prod.fst β) (mpullback (I.prod J) J Prod.snd γ)) =
      integralTopForm o β * integralTopForm o' γ := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace E' := borel E'
  let : BorelSpace E' := ⟨rfl⟩
  -- Bases of `E` and `E'`, and lifts of the orientations whose models these bases orient.
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  let b' := Module.finBasisOfFinrankEq ℝ E' (by simpa using o'.card_eq.symm)
  obtain ⟨l, rfl, hb⟩ := o.exists_lift_modelOrientation_eq b.orientation
  obtain ⟨l', rfl, hb'⟩ := o'.exists_lift_modelOrientation_eq b'.orientation
  rw [Manifold.Orientation.prod_mk]
  let P := (b.prod b').reindex finSumFinEquiv
  have hP : P.orientation = (l.prod l').modelOrientation := by
    rw [Manifold.OrientationLift.prod_modelOrientation, hb, hb']
    exact (Orientation.prod_basis_orientation b b' _ _).symm
  set φ := RoughForm.wedge (mpullback (I.prod J) I Prod.fst β)
    (mpullback (I.prod J) J Prod.snd γ)
  have hφs : IsSmoothForm (I.prod J) 0 φ :=
    (hβ.mpullback contMDiff_fst).wedge (hγ.mpullback contMDiff_snd)
  have hsupp := RoughForm.tsupport_wedge_mpullback_fst_snd_subset β γ
  have hc := RoughForm.isCompact_tsupport_wedge_mpullback_fst_snd hβc hγc
  have hs : _root_.tsupport (α := (E × E') [⋀^Fin (m + n)]→L[ℝ] ℝ) φ ⊆
      (chartAt (ModelProd H H') (x₀, y₀)).source := by
    refine hsupp.trans fun q hq ↦ ?_
    simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using
      And.intro (hβx hq.1) (hγy hq.2)
  -- The product chart has the product target, with the product Haar measure.
  have htarget : (extChartAt (I.prod J) (x₀, y₀)).target =
      (extChartAt I x₀).target ×ˢ (extChartAt J y₀).target := by
    rw [extChartAt_prod, PartialEquiv.prod_target]
  have hmeas : P.addHaar = b.addHaar.prod b'.addHaar := by
    simp only [P, Module.Basis.addHaar_reindex, Module.Basis.prod_addHaar]
  have hint := ((l.prod l').integrable_signedInChartAt_iff_mpullback φ P (x₀, y₀) P.addHaar).mp
    ((l.prod l').integrable_signedInChartAt hφs P (x₀, y₀) hc
      (by simpa only [extChartAt_source] using hs))
  rw [htarget, hmeas] at hint
  -- Fubini's theorem in the product chart.
  rw [integralTopForm_of_tsupport_subset_chart (l.prod l') hφs hc (x₀, y₀) hs P hP,
    integralTopForm_of_tsupport_subset_chart l hβ hβc x₀ hβx b hb.symm,
    integralTopForm_of_tsupport_subset_chart l' hγ hγc y₀ hγy b' hb'.symm,
    htarget, hmeas, setIntegral_prod _ hint, ← integral_mul_const]
  refine setIntegral_congr_fun (isOpen_extChartAt_target x₀).measurableSet fun a ha ↦ ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (isOpen_extChartAt_target y₀).measurableSet fun c hc ↦ ?_
  have hac : (a, c) ∈ (extChartAt (I.prod J) (x₀, y₀)).target := by
    rw [htarget]
    exact ⟨ha, hc⟩
  -- The block basis is a frame of `E × E'`, a tangent space only up to unfolding, hence `erw`.
  erw [mpullback_extChartAt_prod_symm_wedge_mpullback_fst_snd_apply β γ (x₀, y₀) hac b b',
    extChartAt_prod_symm_apply, Manifold.OrientationLift.prod_signAt_of_mem l l'
      (by simpa only [extChartAt_source] using (extChartAt I x₀).map_target ha)
      (by simpa only [extChartAt_source] using (extChartAt J y₀).map_target hc)]
  push_cast
  ring


section Global

variable [T2Space B] [T2Space F]

/-- **The integral of a product of top forms.** Let `β` and `γ` be continuous compactly supported
top forms on oriented Hausdorff boundaryless manifolds `B` and `F`. Then
`∫_{B × F} pr₁^* β ∧ pr₂^* γ = (∫_B β) (∫_F γ)` for the product orientation. -/
theorem integralTopForm_wedge_mpullback_fst_snd {m n : ℕ}
    (o : Manifold.Orientation I B (Fin m)) (o' : Manifold.Orientation J F (Fin n))
    {β : RoughForm I B ℝ m} {γ : RoughForm J F ℝ n} (hβ : IsSmoothForm I 0 β)
    (hγ : IsSmoothForm J 0 γ) (hβc : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) β))
    (hγc : IsCompact (_root_.tsupport (α := E' [⋀^Fin n]→L[ℝ] ℝ) γ)) :
    integralTopForm (o.prod o')
        (RoughForm.wedge (mpullback (I.prod J) I Prod.fst β) (mpullback (I.prod J) J Prod.snd γ)) =
      integralTopForm o β * integralTopForm o' γ := by
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  let b' := Module.finBasisOfFinrankEq ℝ E' (by simpa using o'.card_eq.symm)
  let P := (b.prod b').reindex finSumFinEquiv
  obtain ⟨s, β', hβ', hβ'c, hβ's, rfl⟩ := hβ.exists_eq_sum_tsupport_subset hβc _
    fun x ↦ chart_source_mem_nhds H x
  obtain ⟨t, γ', hγ', hγ'c, hγ't, rfl⟩ := hγ.exists_eq_sum_tsupport_subset hγc _
    fun y ↦ chart_source_mem_nhds H' y
  -- The wedge of pullbacks is additive in each factor.
  have hsum : RoughForm.wedge (mpullback (I.prod J) I Prod.fst (∑ i, β' i))
      (mpullback (I.prod J) J Prod.snd (∑ j, γ' j)) = ∑ i, ∑ j,
        RoughForm.wedge (mpullback (I.prod J) I Prod.fst (β' i))
          (mpullback (I.prod J) J Prod.snd (γ' j)) := by
    rw [mpullback_sum, mpullback_sum, RoughForm.sum_wedge]
    simp only [RoughForm.wedge_sum]
  have hint : ∀ i j, IntegrableTopForm (RoughForm.wedge (mpullback (I.prod J) I Prod.fst (β' i))
      (mpullback (I.prod J) J Prod.snd (γ' j))) := fun i j ↦
    (((hβ' i).mpullback contMDiff_fst).wedge ((hγ' j).mpullback contMDiff_snd)).integrableTopForm
      (RoughForm.isCompact_tsupport_wedge_mpullback_fst_snd (hβ'c i) (hγ'c j)) P
  rw [hsum, integralTopForm_sum _ _ _ fun i _ ↦ IntegrableTopForm.sum P _ _ fun j _ ↦ hint i j,
    integralTopForm_sum _ _ _ fun i _ ↦ (hβ' i).integrableTopForm (hβ'c i) b,
    integralTopForm_sum _ _ _ fun j _ ↦ (hγ' j).integrableTopForm (hγ'c j) b', Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integralTopForm_sum _ _ _ fun j _ ↦ hint i j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    integralTopForm_wedge_mpullback_fst_snd_of_tsupport_subset_chart o o' (hβ' i) (hγ' j)
      (hβ'c i) (hγ'c j) (hβ's i) (hγ't j)

/-- **The integral of a product of top forms, with the first factor restricted to an open set.**
Let `U` be an open set of `B`, oriented as a subset of `(B, o)`. For a smooth `m`-form `β` on `B`
with compact support in `U`, with restriction `β|_U` to `U`, and a continuous compactly supported
`n`-form `θ` on `F`, `∫_{U × F} pr₁^* (β|_U) ∧ pr₂^* θ = (∫_B β) (∫_F θ)`. -/
theorem integralTopForm_wedge_mpullback_fst_mpullback_subtypeVal_snd [IsManifold I ∞ B]
    {m n : ℕ} (o : Manifold.Orientation I B (Fin m)) (o' : Manifold.Orientation J F (Fin n))
    {U : TopologicalSpace.Opens B} {β : SmoothForm I B ℝ m}
    (hβc : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) β.val))
    (hβU : _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) β.val ⊆ U) {θ : RoughForm J F ℝ n}
    (hθ : IsSmoothForm J 0 θ) (hθc : IsCompact (_root_.tsupport (α := E' [⋀^Fin n]→L[ℝ] ℝ) θ)) :
    integralTopForm ((o.restrict U).prod o')
        (RoughForm.wedge (mpullback (I.prod J) I (Prod.fst : U × F → U)
          (SmoothForm.mpullback (Subtype.val : U → B) contMDiff_subtypeVal β).val)
          (mpullback (I.prod J) J Prod.snd θ)) =
      integralTopForm o β.val * integralTopForm o' θ := by
  have hrange : range (Subtype.val : U → B) = U := Subtype.range_coe
  set γ := SmoothForm.mpullback (Subtype.val : U → B) contMDiff_subtypeVal β
  have hγc : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) γ.val) := by
    refine (U.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hβc
      (hβU.trans hrange.ge)).of_isClosed_subset (isClosed_tsupport _) ?_
    rw [SmoothForm.coe_mpullback]
    exact RoughForm.tsupport_mpullback_subset_preimage continuous_subtypeVal β.val
  rw [integralTopForm_wedge_mpullback_fst_snd (o.restrict U) o' (γ.isSmoothForm.of_le bot_le)
      hθ hγc hθc, SmoothForm.coe_mpullback,
    Topology.IsOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
      (f := (Subtype.val : U → B)) U.isOpen.isOpenEmbedding_subtypeVal
      (Manifold.Orientation.isOrientationPreservingAt_restrict o U) (hβU.trans hrange.ge)]

end Global

end TauCeti
