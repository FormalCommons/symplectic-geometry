/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import SymplecticGeometry.Analysis.Sobolev.Cylinder.JetInhomogeneous
import SymplecticGeometry.Order.Filter.AtTopBot.Prod
import SymplecticGeometry.Topology.Algebra.Periodic
import SymplecticGeometry.Topology.VectorBundle.Tendsto

/-!
# Weighted preimages of smooth targets are smooth and decay on the cylinders

Let `x` be a thickened Floer trajectory, `Φ` frames along its cylinders, `κ` an admissible weight
of rate `δ` and `2 < p < ∞`. On a cylinder `i`, the weighted realization `sobolevL w Φ hf 𝒜 κ p`
sends an element `u` of `sobolevDomain Φ 𝒜 κ p` to the operator `weightedOperatorL` of the field
`(Φ i).weightedCoeff κ` on its component `ζ = u.val.1 i ∈ W1p F p`, plus the term of finite rank
`weightedFiniteTermL` at `Q = sobolevPointEvalL Φ 𝒜 κ p u`. This file shows that if that image is
the class of a smooth map `g`, of period one in `t`, then the continuous representative of `ζ` is
smooth, and that the section `z ↦ Φ i z (e^{-κ(s)} ζ(z))` that `ζ` stands for tends to zero as
`|s| → ∞`.

## Main results

* `Floer.ThickenedTrajectory.IsAdmissibleWeight.exists_forall_le`: an admissible weight is
  bounded below.
* `Floer.ThickenedTrajectory.contDiff_continuousValue_of_sobolevL_fst_ae_eq`: if the image of
  `u` on the cylinder `i` is the class of a smooth map `g` of period one in `t`, the continuous
  representative of `u.val.1 i` is smooth.
* `Floer.ThickenedTrajectory.contMDiff_weightedEvalL_of_sobolevL_fst_ae_eq`: the same for a
  target `η` as in `IsRegularAt` (smooth into the tangent bundle, of period one in `t`), read in
  the frame and weighted; then the weighted value `z ↦ Φ i z (e^{-κ(s)} ζ(z))` of `u.val.1 i`
  (`CylinderFrame.weightedEvalL`) is smooth into the tangent bundle of `M`.
* `Floer.ThickenedTrajectory.IsAdmissibleWeight.tendsto_exp_neg_smul_continuousValue`: for every
  `ζ ∈ W1p F p`, `z ↦ e^{-κ(s)} ζ(z)` tends to zero as `|s| → ∞`.
* `Floer.ThickenedTrajectory.CylinderFrame.tendsto_totalSpace_mk_apply_zero`: if `v : ℝ × ℝ → F`
  has period one in `t` and tends to zero as `|s| → ∞`, the vector field `z ↦ Φ z (v z)` tends to
  the zero section of `TM`; the converse of `CylinderFrame.tendsto_toEquiv_symm_apply_zero`.
* `Floer.ThickenedTrajectory.IsAdmissibleWeight.tendsto_weightedEvalL`: for every
  `ζ ∈ W1p F p`, the weighted value `z ↦ Φ i z (e^{-κ(s)} ζ(z))` tends to the zero section of
  `TM` as `|s| → ∞`.

## Proof

The image of `u` on the cylinder is `weightedOperatorL (u.val.1 i)` plus the class of
`z ↦ e^{κ(s)} (Φ i z)⁻¹ (x.cylinderFiniteTerm w i z Q)` (`sobolevL_apply`,
`CylinderFrame.coeFn_weightedFiniteTermL`). That map is smooth, since the term of finite rank is
smooth into the tangent bundle (`contMDiff_cylinderFiniteTerm_tangentBundle`) and the frame reads
smooth vector fields smoothly (`CylinderFrame.contDiff_toEquiv_symm_apply`), and it has period
one in `t` (`cylinderFiniteTerm_add_one`). So `u.val.1 i` solves `D ζ = g - (that map)` almost
everywhere on the strip, where `D` is the operator of `(Φ i).weightedCoeff κ`, a field of the form
`∂ₛ + i ∂ₜ + B` (`CylinderFrame.weightedCoeff_apply_zero_fst`) with smooth `B`. The library's
inhomogeneous regularity `TauCeti.CylinderSobolev.contDiff_continuousValue_of_jetOperator_ae_eq`
(`Analysis/Sobolev/Cylinder/JetInhomogeneous`) applies.

The decay holds for every element of `W1p F p`: its continuous representative tends to zero as
`|s| → ∞` (`TauCeti.CylinderSobolev.tendsto_continuousValue_comap_fst_cocompact`), and `e^{-κ}` is
bounded, since an admissible weight is decreasing for `s ≤ -R` and increasing for `R ≤ s`. In
the tangent bundle, near each point `(±∞, t₀)` the vectors `Φ z w` tend to those of the limit frame
jointly in `w` and `z` (`Bundle.tendsto_prod_mk_apply_of_forall_tendsto`), so `Φ z (v z)` tends to
the zero vector at the limit orbit; periodicity in `t` makes this uniform in `t`
(`Function.Periodic.tendsto_prod_top_of_forall_mem_Icc`), as in the proof of
`CylinderFrame.tendsto_toEquiv_symm_apply_prod_top`.

The smoothness is the cylinder step of the proof of Lemma 9.2.9 of Pardon, as in
`SymplecticGeometry.StableMap.LinearizationSplitting.exists_linearization_eq_of_sobolevL_eq`
(`StableMap/Sobolev/Regularity.lean`) for stable maps, with the weighted spaces of the cylinders.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma 9.2.9.
-/

public noncomputable section

open Set Filter TauCeti MeasureTheory
open TauCeti.StripSobolev (stripMeasure)

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold VectorBundle.ComplexToReal

/-- **An admissible weight is bounded below**: it is continuous, decreasing on `(-∞, -R]` and
increasing on `[R, ∞)`, where its derivative is `-δ` and `δ`. -/
theorem IsAdmissibleWeight.exists_forall_le {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ}
    (h : IsAdmissibleWeight Φ κ δ) : ∃ C, ∀ s, C ≤ κ s := by
  obtain ⟨R, hR⟩ := h.exists_deriv_eq
  have hc : Continuous κ := h.contDiff.continuous
  have hd : Differentiable ℝ κ := h.contDiff.differentiable (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|R|) (b := |R|)).bddBelow_image hc.continuousOn
  have hRle : R ≤ |R| := le_abs_self R
  have hmem : ∀ s ∈ Icc (-|R|) |R|, C ≤ κ s := fun s hs ↦ hC ⟨s, hs, rfl⟩
  refine ⟨C, fun s ↦ ?_⟩
  rcases le_or_gt s (-|R|) with hs | hs
  · have hanti : AntitoneOn κ (Iic (-|R|)) := antitoneOn_of_deriv_nonpos (convex_Iic _)
      hc.continuousOn hd.differentiableOn fun y hy ↦ by
        rw [interior_Iic] at hy
        rw [(hR y).1 (by linarith [mem_Iio.1 hy])]
        exact neg_nonpos.2 h.pos.le
    exact (hmem _ ⟨le_rfl, by linarith [abs_nonneg R]⟩).trans (hanti hs (mem_Iic.2 le_rfl) hs)
  rcases le_or_gt s |R| with hs' | hs'
  · exact hmem s ⟨hs.le, hs'⟩
  · have hmono : MonotoneOn κ (Ici |R|) := monotoneOn_of_deriv_nonneg (convex_Ici _)
      hc.continuousOn hd.differentiableOn fun y hy ↦ by
        rw [interior_Ici] at hy
        rw [(hR y).2 (hRle.trans (mem_Ioi.1 hy).le)]
        exact h.pos.le
    exact (hmem _ ⟨by linarith [abs_nonneg R], le_rfl⟩).trans
      (hmono (mem_Ici.2 le_rfl) hs'.le hs'.le)

/-- **Sections of the weighted space decay at the ends.** For an admissible weight `κ` and
`2 < p < ∞`, for every `ζ ∈ W1p F p`, the map `z ↦ e^{-κ(s)} ζ(z)`, where `ζ(z)` is the
continuous representative of `ζ`, tends to zero as `|s| → ∞`: this is the reading in a frame of
the section `Φ i (e^{-κ} ζ)` of the weighted space that `ζ` stands for. -/
theorem IsAdmissibleWeight.tendsto_exp_neg_smul_continuousValue [CompleteSpace F]
    {Φ : ∀ i, x.CylinderFrame i F}
    {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hpt : p ≠ ⊤) (ζ : CylinderSobolev.W1p F p) :
    Tendsto (fun z : ℝ × ℝ ↦ Real.exp (-κ z.1) • CylinderSobolev.continuousValue p ζ z)
      (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) (𝓝 0) := by
  obtain ⟨C, hC⟩ := h.exists_forall_le
  have hcomap : comap (fun z : ℝ × ℝ ↦ |z.1|) atTop = comap Prod.fst (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop, ← comap_abs_atTop, comap_comap, Function.comp_def]
  rw [hcomap]
  have hv := CylinderSobolev.tendsto_continuousValue_comap_fst_cocompact hp hpt ζ
  refine squeeze_zero_norm (fun z ↦ ?_) (by simpa using hv.norm.const_mul (Real.exp (-C)))
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (hC z.1))) (norm_nonneg _)

namespace CylinderFrame

variable {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F)

/-- **A field with coordinates tending to zero tends to the zero section.** Let the frame `Φ` tend
in `C¹`, along a filter `l` on `s` and on each vector, to a loop of unitary frames `ψ` along a
loop `γ`. If `v : ℝ × ℝ → F` has period one in `t` and tends to `0` along `l ×ˢ ⊤`, then the
vector field `z ↦ Φ z (v z)` along the cylinder tends to the zero section of `TM` along
`l ×ˢ ⊤`. This is the converse of `CylinderFrame.tendsto_toEquiv_symm_apply_prod_top`. -/
theorem tendsto_totalSpace_mk_apply_prod_top {l : Filter ℝ}
    {J : SmoothAlmostComplexStructure I M} {γ : ℝ → M} {ψ : ℝ → F →L[ℝ] E}
    (hψ : IsUnitaryLoopFrame «ω» J γ ψ)
    (hl : ∀ a, TendstoLoopC1 I.tangent
      (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z a⟩ : TangentBundle I M))
      (fun t ↦ ⟨γ t, ψ t a⟩) l)
    {v : ℝ × ℝ → F} (hv : Tendsto v (l ×ˢ ⊤) (𝓝 0))
    (hper : ∀ z : ℝ × ℝ, v (z.1, z.2 + 1) = v z) :
    Tendsto (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z (v z)⟩ : TangentBundle I M))
      (l ×ˢ ⊤) (𝓝ˢ (range (Bundle.zeroSection E (TangentSpace I)))) := by
  have := Φ.finiteDimensional
  refine Function.Periodic.tendsto_prod_top_of_forall_mem_Icc one_pos (fun z ↦ ?_)
    fun t₀ _ ↦ ?_
  · simp only [apply_add_one, hper]
    exact Bundle.TotalSpace.ext (congrArg x.u (x.domain.cylinderPoint_add_one i z.1 z.2)) HEq.rfl
  -- Near `(s, t₀)`, the vectors `Φ z w` tend to `ψ t₀ w` jointly in `w` and `z`.
  have h := (Bundle.tendsto_prod_mk_apply_of_forall_tendsto (F := E) (E := TangentSpace I)
    (b := fun z : ℝ × ℝ ↦ x.u (x.domain.cylinderPoint i z)) (A := fun z ↦ Φ z) (A₀ := ψ t₀)
    (fun a ↦ (hl a).tendsto (t₀ := t₀) (hψ.continuous a).continuousAt) 0).comp
    ((hv.mono_left (prod_mono le_rfl le_top)).prodMk tendsto_id)
  exact h.mono_right (nhds_le_nhdsSet
    ⟨γ t₀, congrArg (Bundle.TotalSpace.mk' E (γ t₀)) (ψ t₀).map_zero.symm⟩)

/-- **A field with coordinates tending to zero at both ends tends to the zero section.** If
`v : ℝ × ℝ → F` has period one in `t` and tends to `0` as `|s| → ∞`, then the vector field
`z ↦ Φ z (v z)` along the cylinder tends to the zero section of `TM` as `|s| → ∞`. This is the
converse of `CylinderFrame.tendsto_toEquiv_symm_apply_zero`. -/
theorem tendsto_totalSpace_mk_apply_zero {v : ℝ × ℝ → F}
    (hv : Tendsto v (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) (𝓝 0))
    (hper : ∀ z : ℝ × ℝ, v (z.1, z.2 + 1) = v z) :
    Tendsto (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), Φ z (v z)⟩ : TangentBundle I M))
      (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop)
      (𝓝ˢ (range (Bundle.zeroSection E (TangentSpace I)))) := by
  rw [comap_abs_fst_atTop] at hv ⊢
  exact (Φ.tendsto_totalSpace_mk_apply_prod_top Φ.isUnitaryLoopFrame_limitFrameAtBot
      Φ.tendstoLoopC1_limitFrameAtBot (hv.mono_left le_sup_left) hper).sup
    (Φ.tendsto_totalSpace_mk_apply_prod_top Φ.isUnitaryLoopFrame_limitFrameAtTop
      Φ.tendstoLoopC1_limitFrameAtTop (hv.mono_left le_sup_right) hper)

end CylinderFrame

/-- **Sections of the weighted space tend to the zero section at the ends.** For an admissible
weight `κ` and `2 < p < ∞`, for every `ζ ∈ W1p F p`, the vector field
`z ↦ Φ i z (e^{-κ(s)} ζ(z))` along the cylinder `i` that `ζ` stands for
(`CylinderFrame.weightedEvalL`) tends to the zero section of `TM` as `|s| → ∞`. -/
theorem IsAdmissibleWeight.tendsto_weightedEvalL [CompleteSpace F]
    {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ⊤) (i : Fin (x.domain.length + 1))
    (ζ : CylinderSobolev.W1p F p) :
    Tendsto (fun z ↦ (⟨x.u (x.domain.cylinderPoint i z), (Φ i).weightedEvalL κ p z ζ⟩ :
        TangentBundle I M))
      (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop)
      (𝓝ˢ (range (Bundle.zeroSection E (TangentSpace I)))) := by
  simp only [CylinderFrame.weightedEvalL_apply]
  exact (Φ i).tendsto_totalSpace_mk_apply_zero (h.tendsto_exp_neg_smul_continuousValue hp hpt ζ)
    fun z ↦ by rw [CylinderSobolev.continuousValue_add_one hp hpt]

variable [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))
  {Φ : ∀ i, x.CylinderFrame i F}
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (hf : ∀ a y, f a y = x.u (x.domain.spherePoint a.property y))
  {𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber}
  {κ : ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (2 < p)]

/-- **Weighted preimages of smooth maps are smooth on a cylinder.** Let `κ` be an admissible
weight, `2 < p < ∞`, `u` an element of `sobolevDomain Φ 𝒜 κ p` and `i` a cylinder of the domain
of `x`. If the weighted realization `sobolevL w Φ hf 𝒜 κ p` sends `u`, on `i`, to the class of a
smooth map `g : ℝ × ℝ → F` of period one in `t`, then the continuous representative of the
component `u.val.1 i ∈ W1p F p` is smooth. -/
theorem contDiff_continuousValue_of_sobolevL_fst_ae_eq {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ)
    (hp : p ≠ ⊤) (u : sobolevDomain Φ 𝒜 κ p) (i : Fin (x.domain.length + 1)) {g : ℝ × ℝ → F}
    (hg : ContDiff ℝ ∞ g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hu : (sobolevL w Φ hf 𝒜 κ p u).1 i =ᵐ[stripMeasure] g) :
    ContDiff ℝ ∞ (CylinderSobolev.continuousValue p (u.val.1 i)) := by
  have := (Φ i).finiteDimensional_complex
  have hκc : Continuous κ := hκ.contDiff.continuous
  obtain ⟨C, hC⟩ := hκ.exists_norm_deriv_le
  obtain ⟨Q, hQ⟩ : ∃ Q, sobolevPointEvalL Φ 𝒜 κ p u = Q := ⟨_, rfl⟩
  have hsum : (sobolevL w Φ hf 𝒜 κ p u).1 i =
      (Φ i).weightedOperatorL κ p (u.val.1 i) + (Φ i).weightedFiniteTermL w κ p Q := by
    rw [sobolevL_apply, hQ]
  -- The term of finite rank, read in the frame and weighted, is smooth.
  have hk : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦
      Real.exp (κ z.1) • (Φ i z).inverse (x.cylinderFiniteTerm w i z Q) := by
    simp only [(Φ i).inverse_apply]
    exact (Real.contDiff_exp.comp (hκ.contDiff.comp contDiff_fst)).smul
      ((Φ i).contDiff_toEquiv_symm_apply le_rfl
        (x.contMDiff_cylinderFiniteTerm_tangentBundle w i Q))
  refine CylinderSobolev.contDiff_continuousValue_of_jetOperator_ae_eq Fact.out hp (ℓ := ⊤)
    le_top ((hκ.contDiff_weightedCoeff i).clm_comp contDiff_const)
    ((Φ i).weightedCoeff_add_one κ) ((Φ i).weightedCoeff_apply_zero_fst κ)
    ((Φ i).memLp_weightedCoeff hC) (hg.sub hk)
    (fun s t ↦ by simp only [hgper, cylinderFiniteTerm_add_one, CylinderFrame.apply_add_one])
    (u.val.1 i) ?_
  -- The elliptic part is the image minus the term of finite rank.
  rw [hsum] at hu
  filter_upwards [hu, Lp.coeFn_add ((Φ i).weightedOperatorL κ p (u.val.1 i))
    ((Φ i).weightedFiniteTermL w κ p Q), (Φ i).coeFn_weightedFiniteTermL w hκc p Q]
    with z h₁ h₂ h₃
  rw [← h₁, h₂, Pi.add_apply, h₃, add_sub_cancel_right, CylinderFrame.weightedOperatorL_apply]

/-- **Weighted preimages of smooth targets are smooth into the tangent bundle on a cylinder.**
Let `κ` be an admissible weight, `2 < p < ∞`, `u` an element of `sobolevDomain Φ 𝒜 κ p` and `η` a
vector field along the cylinder `i`, smooth into the tangent bundle of `M` and of period one in
`t`, as a target of `IsRegularAt`. If `sobolevL w Φ hf 𝒜 κ p` sends `u`, on `i`, to the class of
its weighted reading `z ↦ e^{κ(s)} (Φ i z)⁻¹ (η z)`, then the vector field
`z ↦ Φ i z (e^{-κ(s)} ζ(z))` that `ζ = u.val.1 i` stands for (`CylinderFrame.weightedEvalL`) is
smooth into the tangent bundle of `M`. -/
theorem contMDiff_weightedEvalL_of_sobolevL_fst_ae_eq {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ)
    (hp : p ≠ ⊤) (u : sobolevDomain Φ 𝒜 κ p) (i : Fin (x.domain.length + 1))
    {η : ∀ z : ℝ × ℝ, TangentSpace I (x.u (x.domain.cylinderPoint i z))}
    (hη : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞)
      fun z : ℝ × ℝ ↦ (⟨x.u (x.domain.cylinderPoint i z), η z⟩ : TangentBundle I M))
    (hηper : ∀ z : ℝ × ℝ, η (z.1, z.2 + 1) = η z)
    (hu : (sobolevL w Φ hf 𝒜 κ p u).1 i =ᵐ[stripMeasure]
      fun z ↦ Real.exp (κ z.1) • (Φ i z).inverse (η z)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent (⊤ : ℕ∞) fun z : ℝ × ℝ ↦
      (⟨x.u (x.domain.cylinderPoint i z), (Φ i).weightedEvalL κ p z (u.val.1 i)⟩ :
        TangentBundle I M) := by
  have hg : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ Real.exp (κ z.1) • (Φ i z).inverse (η z) := by
    have heq : (fun z : ℝ × ℝ ↦ Real.exp (κ z.1) • (Φ i z).inverse (η z)) =
        fun z ↦ Real.exp (κ z.1) • ((Φ i).toEquiv z).symm (η z) :=
      funext fun z ↦ congrArg _ ((Φ i).inverse_apply z (η z))
    rw [heq]
    exact (Real.contDiff_exp.comp (hκ.contDiff.comp contDiff_fst)).smul
      ((Φ i).contDiff_toEquiv_symm_apply le_rfl hη)
  have hξ := contDiff_continuousValue_of_sobolevL_fst_ae_eq w hf hκ hp u i hg
    (fun s t ↦ by rw [CylinderFrame.apply_add_one, hηper (s, t)]) hu
  refine ((Φ i).contMDiff_totalSpace_mk_toEquiv_apply.comp (contMDiff_id.prodMk
      ((Real.contDiff_exp.comp (hκ.contDiff.comp contDiff_fst).neg).smul hξ).contMDiff)).congr
    fun z ↦ ?_
  rw [Function.comp_apply, CylinderFrame.toEquiv_apply, x.cylinderMap_apply,
    CylinderFrame.weightedEvalL_apply]
  simp only [id_eq, Function.comp_apply, Pi.smul_apply']

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
