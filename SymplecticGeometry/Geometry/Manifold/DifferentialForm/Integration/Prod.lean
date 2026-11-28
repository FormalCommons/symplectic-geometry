/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
import Mathlib.MeasureTheory.Integral.Prod
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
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
partition of unity (`TauCeti.IsSmoothForm.exists_eq_sum_tsupport_subset`, whose proof is that of
Tau Ceti's `TauCeti.IntegrableTopForm.exists_eq_sum_tsupport_subset` for continuous forms in place
of integrable ones), expands the wedge of pullbacks as a double sum, and integrates term by term
with `TauCeti.integralTopForm_sum`, as in the proof of Tau Ceti's
`TauCeti.integralTopForm_mextDeriv_eq_zero_of_disjoint_boundary`. No factor need be connected,
compact or nonempty.

## Main results

* `TauCeti.mpullback_extChartAt_prod_symm_wedge_mpullback_fst_snd_apply`: in the product chart,
  the coefficient of `pr₁^* β ∧ pr₂^* γ` on a block basis is the product of the coefficients of
  `β` and of `γ`.
* `TauCeti.integralTopForm_wedge_mpullback_fst_snd_of_tsupport_subset_chart`: the splitting
  `∫ pr₁^* β ∧ pr₂^* γ = (∫ β) (∫ γ)` for `β` and `γ` supported in one chart each.
* `TauCeti.IsSmoothForm.exists_eq_sum_tsupport_subset`: a continuous compactly supported form on a
  Hausdorff manifold is a finite sum of continuous compactly supported forms, each supported in a
  given neighbourhood of a point.
* `TauCeti.integralTopForm_wedge_mpullback_fst_snd`: the splitting for all continuous compactly
  supported `β` and `γ` on Hausdorff manifolds.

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

omit [I.Boundaryless] in
/-- **A partition of unity localizes a compactly supported continuous form.** If every point `x`
of a Hausdorff manifold has a neighbourhood `V x`, then a continuous compactly supported form `φ`
is a finite sum of continuous compactly supported forms, indexed by the points `x` of a finite
set, each supported in `V x`. -/
theorem IsSmoothForm.exists_eq_sum_tsupport_subset {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {k : ℕ} {n : WithTop ℕ∞} {φ : RoughForm I B G k} (hφ : IsSmoothForm I n φ)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] G) φ)) (V : B → Set B)
    (hV : ∀ x, V x ∈ 𝓝 x) :
    ∃ (t : Finset B) (φ' : t → RoughForm I B G k), (∀ i, IsSmoothForm I 0 (φ' i)) ∧
      (∀ i, IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] G) (φ' i))) ∧
      (∀ i, _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] G) (φ' i) ⊆ V i) ∧ φ = ∑ i, φ' i := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace H B
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x ↦ interior (V x)) (fun _ ↦ isOpen_interior)
    fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hV x)⟩
  obtain ⟨ρ, hρ, -⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space
    hc (fun x : t ↦ interior (V x)) (fun _ ↦ isOpen_interior) (locallyFinite_of_finite _)
    fun x hx ↦ by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  refine ⟨t, fun i x ↦ ρ i x • φ x, fun i ↦ hφ.fun_smul_of_continuous (ρ i).continuous,
    fun i ↦ hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _),
    fun i ↦ (tsupport_smul_subset_left _ _).trans ((hρ i).trans interior_subset), ?_⟩
  exact (φ.eq_sum_fun_smul (fun i : t ↦ ρ i) fun x hx ↦ by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one hx).trans (Finset.sum_fn _ _).symm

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
    simp only [mpullback_sum]
    let L : RoughForm (I.prod J) (B × F) ℝ m →+ RoughForm (I.prod J) (B × F) ℝ (m + n) :=
      AddMonoidHom.mk' (fun ψ ↦ ψ.wedge (∑ j, mpullback (I.prod J) J Prod.snd (γ' j)))
        fun ψ ψ' ↦ RoughForm.wedge_add_left ψ ψ' _
    let R (ψ : RoughForm (I.prod J) (B × F) ℝ m) :
        RoughForm (I.prod J) (B × F) ℝ n →+ RoughForm (I.prod J) (B × F) ℝ (m + n) :=
      AddMonoidHom.mk' (fun χ ↦ ψ.wedge χ) fun χ χ' ↦ RoughForm.wedge_add_right ψ χ χ'
    exact (map_sum L _ _).trans (Finset.sum_congr rfl fun i _ ↦ map_sum (R _) _ _)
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

end Global

end TauCeti
