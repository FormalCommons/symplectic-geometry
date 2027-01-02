/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import SymplecticGeometry.Analysis.Sobolev.Strip.PeriodicDensity
import SymplecticGeometry.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Sobolev.SmoothCutoff

/-!
# The Sobolev space `W^{k,p}` of the cylinder

The space `SymplecticGeometry.CylinderSobolev.Wkp F p k` of sections of the trivial bundle with
fibre `F` over the cylinder `ℝ × S¹`, with `k` derivatives in `Lᵖ`, represented on the strip
`ℝ × [0, 1]`. As Tau Ceti's `TauCeti.CylinderSobolev.W1p` is for one derivative, it is a closure
of jets of test sections in `Lᵖ` of the strip, now with the iterated jet
`z ↦ (D⁰ ξ z, …, Dᵏ ξ z)` in place of `(ξ, ∂ₛ ξ, ∂ₜ ξ)`. For `1 ≤ p < ∞` it is the completion of
the test sections in the `W^{k,p}` norm.

## Main definitions

* `SymplecticGeometry.CylinderSobolev.smoothTestSection F`: smooth maps `ℝ × ℝ → F`, of period
  one in `t`, vanishing for `|s|` large. They are test sections in Tau Ceti's sense
  (`smoothTestSection_le_testSection`), and so is each `z ↦ Dʲ ξ z v`
  (`iteratedFDeriv_apply_mem_smoothTestSection`). In the namespace `TauCeti.CylinderSobolev`,
  every test section lies in every `Lᵖ` of the strip
  (`memLp_stripMeasure_of_mem_testSection`) and its iterated derivatives vanish for `|s|` large
  (`exists_iteratedFDeriv_eq_zero_of_mem_testSection`), as do those of every map
  `ℝ × ℝ → F` that vanishes for `|s| ≥ R` (`SymplecticGeometry.iteratedFDeriv_eq_zero_of_lt_abs`).
  For every `1 ≤ p ≤ ∞`, the value map of Tau Ceti's `W1p` agrees with its value map on the
  strip (`valueL_eq_strip_toStripW1p`), so it is injective (`valueL_injective'`).
* `SymplecticGeometry.CylinderSobolev.IteratedJet F k`, the fibre
  `∀ j : Fin (k + 1), ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ ℝ × ℝ) F`, and
  `iteratedJet k ξ z`, the iterated jet of `ξ` at `z`, which lies in every `Lᵖ` of the strip for a
  `Cᵏ` map vanishing for `|s|` large (`memLp_iteratedJet_of_contDiff`), so for a smooth test
  section (`memLp_iteratedJet`).
* `SymplecticGeometry.CylinderSobolev.Wkp F p k`: the closure in `Lᵖ` of the iterated jets of
  the test sections, with `Wkp.toWkp`, the class of a test section, which has dense range
  (`Wkp.denseRange_toWkp`, and the induction principle `Wkp.induction`).
* `Wkp.lowerOrderL : Wkp F p (k + 1) →L[ℝ] Wkp F p k`, which forgets the top order;
  `Wkp.firstOrderL : Wkp F p (k + 1) →L[ℝ] W1p F p`, which reads the orders `0` and `1` as
  `(ξ, ∂ₛ ξ, ∂ₜ ξ)`; and `Wkp.toLpL : Wkp F p k →L[ℝ] Lp F p stripMeasure`, the order `0`.
* `Wkp.sliceL j hj v : Wkp F p (k + 1) →L[ℝ] W1p F p`, for `j ≤ k` and vectors `v`, which sends
  the class of `ξ` to the class of `z ↦ Dʲ ξ z v`, read from the orders `j` and `j + 1` by the
  fibre map `IteratedJet.sliceL`. `Wkp.firstOrderL` is its case `j = 0`.

## Main results

* `Wkp.lowerOrderL_injective`, `Wkp.firstOrderL_injective`, `Wkp.toLpL_injective`: for `F`
  complete, an element of `W^{k,p}` is determined by its lower orders, by its `W^{1,p}` part
  and by its value.
* `toLp_iteratedJet_mem_Wkp`: for `1 ≤ p < ∞`, a smooth map `ℝ × ℝ → F` of period one in `t`
  whose iterated jet of order `k` is in `Lᵖ` of the strip defines an element of `Wkp F p k`, as
  Tau Ceti's `TauCeti.CylinderSobolev.toLp_jet_mem_W1p` does for `k = 1`. For a smooth test
  section and every `p` this is `iteratedJetLp_mem_Wkp`, since `iteratedJetLp` sends the section
  to the class of its iterated jet (`iteratedJetLp_apply`).
* `toLp_iteratedJet_mem_Wkp_of_contDiff`: for `F` complete, the same holds for a map of class
  `Cᵏ` only.
* `Wkp.denseRange_toLpL`: for `1 ≤ p < ∞`, the values of the elements of `W^{k,p}` are dense in
  `Lᵖ(ℝ × [0, 1], F)`, since they include the classes of the smooth test sections, which are
  dense by `TauCeti.StripSobolev.dense_contDiff_periodic_eventually_eq_zero`.

## Proof

Let `x ∈ Wkp F p (k + 1)` have vanishing orders `0, …, k`. For fixed vectors `v`, the element
`Wkp.sliceL k _ v x` of `W1p F p`, read from the orders `k` and `k + 1` of `x`, has value `0`, so it
vanishes (`TauCeti.CylinderSobolev.valueL_injective'`, for every `p`). Hence the top order of `x`
vanishes on all tuples of basis vectors, hence vanishes
(`Module.Basis.ext_multilinear`). The other injectivity statements follow, since the value of
`W^{1,p}` composed with `firstOrderL` is `toLpL`, and `toLpL` factors through `lowerOrderL`.

The definition of `smoothTestSection` and the periodicity of the derivatives in
`iteratedFDeriv_apply_mem_smoothTestSection` follow Tau Ceti's
`TauCeti.CylinderSobolev.testSection` and `TauCeti.CylinderSobolev.jet_add_one_of_periodic`.
`valueL_eq_strip_toStripW1p` and `valueL_injective'` follow Tau Ceti's proofs of
`TauCeti.CylinderSobolev.valueL_eq_strip` and `TauCeti.CylinderSobolev.valueL_injective`, the case
`p = 2`, through the injective inclusion `TauCeti.CylinderSobolev.toStripW1p` and
`TauCeti.StripSobolev.valueL_injective`.
`Wkp.denseRange_toWkp` and `Wkp.induction` follow Tau Ceti's
`TauCeti.StripSobolev.denseRange_toJetClosure` and `TauCeti.StripSobolev.jetClosure_induction`.
`toLp_iteratedJet_mem_Wkp` follows Tau Ceti's proof of `TauCeti.CylinderSobolev.toLp_jet_mem_W1p`:
the section is cut off by `φ (s / (n + 1))` for a bump function `φ` of `s`, and the cut-off jets
converge in `Lᵖ`. Here the convergence of each order is Tau Ceti's
`TauCeti.tendsto_eLpNorm_iteratedFDeriv_cutoff_sub`, with the cutoff `(s, t) ↦ φ s`, which depends
on `s` only, so that the cut-off sections keep their period.
`toLp_iteratedJet_mem_Wkp_of_contDiff` runs the same cutoff argument, and mollifies the cut-off
sections, which are only of class `Cᵏ`: their convolutions `ρₙ ⋆ ξ` with Tau Ceti's normalized
bumps `ContDiffBump.shrinking` are smooth test sections (`normed_convolution_mem_smoothTestSection`,
from `ContDiffBump.contDiff_normed_convolution` and `ContDiffBump.normed_convolution_eq_of_eqOn`),
their derivatives are the convolutions of those of `ξ`
(`ContDiffBump.iteratedFDeriv_normed_convolution`), and these converge in `Lᵖ` of the strip by
Tau Ceti's `TauCeti.tendsto_eLpNorm_normed_convolution_sub_restrict`.
Sobolev spaces on surfaces are treated in [McDuffSalamon2012, Appendix B].

## References

* [D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012]
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open TauCeti.StripSobolev (jet jet_apply stripMeasure jetLp coeFn_jetLp)
open TauCeti.CylinderSobolev (testSection mem_testSection_iff W1p)
open scoped ENNReal

namespace SymplecticGeometry

/-- The iterated derivatives of a map `ℝ × ℝ → V` that vanishes for `|s| ≥ R` vanish for
`|s| > R`. -/
theorem iteratedFDeriv_eq_zero_of_lt_abs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ξ : ℝ × ℝ → V} {R : ℝ} (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) {z : ℝ × ℝ} (hz : R < |z.1|)
    (j : ℕ) : iteratedFDeriv ℝ j ξ z = 0 := by
  have hU : {w : ℝ × ℝ | R < |w.1|} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds hz
  have h : ξ =ᶠ[𝓝 z] fun _ ↦ 0 :=
    Filter.eventually_of_mem hU fun w (hw : R < |w.1|) ↦ hR w.1 w.2 hw.le
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]

end SymplecticGeometry

open SymplecticGeometry (iteratedFDeriv_eq_zero_of_lt_abs)

namespace TauCeti.CylinderSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ξ : ℝ × ℝ → V}

/-- The iterated derivatives of a test section vanish for `|s|` large. -/
theorem exists_iteratedFDeriv_eq_zero_of_mem_testSection (hξ : ξ ∈ testSection V) :
    ∃ R, ∀ z : ℝ × ℝ, R < |z.1| → ∀ j, iteratedFDeriv ℝ j ξ z = 0 := by
  obtain ⟨-, -, R, hR⟩ := mem_testSection_iff.1 hξ
  exact ⟨R, fun z hz j ↦ iteratedFDeriv_eq_zero_of_lt_abs hR hz j⟩

/-- A test section lies in every `Lᵖ` of the strip. -/
theorem memLp_stripMeasure_of_mem_testSection (hξ : ξ ∈ testSection V) (q : ℝ≥0∞) :
    MemLp ξ q stripMeasure := by
  obtain ⟨hξc, -, R, hR⟩ := mem_testSection_iff.1 hξ
  exact TauCeti.StripSobolev.memLp_stripMeasure_of_continuous hξc.continuous
    (fun z hz ↦ hR z.1 z.2 hz.le) q

section ValueL

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The value of an element of `W^{1,p}` of the cylinder is its value as an element of
`W^{1,p}` of the strip with free boundary conditions, for every `1 ≤ p ≤ ∞`. Tau Ceti's
`TauCeti.CylinderSobolev.valueL_eq_strip` is the case `p = 2`. -/
theorem valueL_eq_strip_toStripW1p (x : W1p V p) :
    valueL p x = TauCeti.StripSobolev.valueL ⊤ ⊤ p (toStripW1p V p x) := by
  refine Lp.ext ((coeFn_valueL x).trans ?_)
  filter_upwards [TauCeti.StripSobolev.coeFn_valueL (toStripW1p V p x)] with z hz
  rw [hz, coe_toStripW1p]

/-- **An element of `W^{1,p}` of the cylinder is determined by its value**, for every
`1 ≤ p ≤ ∞`: the value map `(ξ, ξ_s, ξ_t) ↦ ξ` is injective on `W1p V p`. Tau Ceti's
`TauCeti.CylinderSobolev.valueL_injective` is the case `p = 2`. -/
theorem valueL_injective' [CompleteSpace V] : Function.Injective (valueL (V := V) p) :=
  fun x y h ↦ (toStripW1p V p).injective <|
    TauCeti.StripSobolev.valueL_injective (F₀ := ⊤) (F₁ := ⊤) <| by
      rw [← valueL_eq_strip_toStripW1p, ← valueL_eq_strip_toStripW1p, h]

end ValueL

end TauCeti.CylinderSobolev

open TauCeti.CylinderSobolev (exists_iteratedFDeriv_eq_zero_of_mem_testSection
  memLp_stripMeasure_of_mem_testSection)

namespace SymplecticGeometry.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Smooth test sections -/

variable (F) in
/-- The smooth test sections of the trivial bundle with fibre `F` over the cylinder: smooth maps
`ξ : ℝ × ℝ → F` of period one in `t` that vanish for `|s|` large. -/
def smoothTestSection : Submodule ℝ (ℝ × ℝ → F) where
  carrier := {ξ | ContDiff ℝ (⊤ : ℕ∞) ξ ∧ (∀ s t, ξ (s, t + 1) = ξ (s, t)) ∧
    ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0}
  zero_mem' := ⟨contDiff_const, fun _ _ ↦ rfl, 0, fun _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro ξ η ⟨hξ, hξp, R, hR⟩ ⟨hη, hηp, R', hR'⟩
    refine ⟨hξ.add hη, fun s t ↦ by simp [hξp, hηp], max R R', fun s t hs ↦ ?_⟩
    simp [hR s t ((le_max_left _ _).trans hs), hR' s t ((le_max_right _ _).trans hs)]
  smul_mem' := by
    rintro c ξ ⟨hξ, hξp, R, hR⟩
    exact ⟨contDiff_const.smul hξ, fun s t ↦ by simp [hξp], R, fun s t hs ↦ by simp [hR s t hs]⟩

/-- Membership in the smooth test sections. -/
theorem mem_smoothTestSection_iff {ξ : ℝ × ℝ → F} : ξ ∈ smoothTestSection F ↔
    ContDiff ℝ (⊤ : ℕ∞) ξ ∧ (∀ s t, ξ (s, t + 1) = ξ (s, t)) ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0 :=
  Iff.rfl

variable {ξ : ℝ × ℝ → F}

/-- A smooth test section is a test section in Tau Ceti's sense, of class `C²`. -/
theorem smoothTestSection_le_testSection : smoothTestSection F ≤ testSection F :=
  fun _ ⟨hξ, hξp, hR⟩ ↦ mem_testSection_iff.2 ⟨contDiff_infty.1 hξ 2, hξp, hR⟩

/-- A smooth test section is of class `Cⁿ` for every `n : ℕ`. -/
theorem contDiff_of_mem_smoothTestSection (hξ : ξ ∈ smoothTestSection F) (n : ℕ) :
    ContDiff ℝ n ξ :=
  contDiff_infty.1 hξ.1 n

/-- A smooth test section lies in every `Lᵖ` of the strip. -/
theorem memLp_of_mem_smoothTestSection (hξ : ξ ∈ smoothTestSection F) (q : ℝ≥0∞) :
    MemLp ξ q stripMeasure :=
  memLp_stripMeasure_of_mem_testSection (smoothTestSection_le_testSection hξ) q

/-- **The derivatives of a smooth test section, at fixed vectors, are smooth test sections.** -/
theorem iteratedFDeriv_apply_mem_smoothTestSection (hξ : ξ ∈ smoothTestSection F) (j : ℕ)
    (v : Fin j → ℝ × ℝ) : (fun z ↦ iteratedFDeriv ℝ j ξ z v) ∈ smoothTestSection F := by
  obtain ⟨R, hR⟩ :=
    exists_iteratedFDeriv_eq_zero_of_mem_testSection (smoothTestSection_le_testSection hξ)
  refine ⟨?_, fun s t ↦ ?_, R + 1, fun s t hs ↦ ?_⟩
  · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × ℝ) F v).contDiff.comp
      (contDiff_infty.2 fun n ↦
        (contDiff_of_mem_smoothTestSection hξ (n + j)).iteratedFDeriv_right (by norm_cast))
  · dsimp only
    have hper : (fun z ↦ ξ (z + ((0 : ℝ), (1 : ℝ)))) = ξ :=
      funext fun ⟨s, t⟩ ↦ by simpa using hξ.2.1 s t
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := ξ) j ((0 : ℝ), (1 : ℝ)) (s, t)
    rw [hper] at h
    simp only [Prod.mk_add_mk, add_zero] at h
    rw [← h]
  · dsimp only
    rw [hR (s, t) (by simp only; linarith) j, zero_apply]

/-! ### Iterated jets -/

variable (F) in
/-- The fibre of the iterated jets of order `k` of maps `ℝ × ℝ → F`: the families
`(a₀, …, aₖ)` of continuous `j`-multilinear maps `(ℝ × ℝ)ʲ → F`. -/
abbrev IteratedJet (k : ℕ) : Type _ :=
  ∀ j : Fin (k + 1), ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ ℝ × ℝ) F

/-- The iterated jet `(D⁰ ξ z, …, Dᵏ ξ z)` of a map `ξ : ℝ × ℝ → F` at `z`. -/
def iteratedJet (k : ℕ) (ξ : ℝ × ℝ → F) (z : ℝ × ℝ) : IteratedJet F k :=
  fun j ↦ iteratedFDeriv ℝ j ξ z

@[simp]
theorem iteratedJet_apply (k : ℕ) (ξ : ℝ × ℝ → F) (z : ℝ × ℝ) (j : Fin (k + 1)) :
    iteratedJet k ξ z j = iteratedFDeriv ℝ j ξ z :=
  (rfl)

/-- The iterated jet of order `k` of a sum of `Cᵏ` maps is the sum of their iterated jets. -/
theorem iteratedJet_add {k : ℕ} {η : ℝ × ℝ → F} (hξ : ContDiff ℝ k ξ) (hη : ContDiff ℝ k η) :
    iteratedJet k (ξ + η) = iteratedJet k ξ + iteratedJet k η := by
  ext z j : 2
  have hj : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
  exact iteratedFDeriv_add_apply (hξ.of_le hj).contDiffAt (hη.of_le hj).contDiffAt

/-- The iterated jet of order `k` of a multiple of a `Cᵏ` map is the multiple of its iterated
jet. -/
theorem iteratedJet_smul {k : ℕ} (c : ℝ) (hξ : ContDiff ℝ k ξ) :
    iteratedJet k (c • ξ) = c • iteratedJet k ξ := by
  ext z j : 2
  have hj : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
  exact iteratedFDeriv_const_smul_apply (hξ.of_le hj).contDiffAt

/-- The iterated jet of order `k` of a `Cᵏ` map is continuous. -/
theorem continuous_iteratedJet {k : ℕ} (hξ : ContDiff ℝ k ξ) : Continuous (iteratedJet k ξ) :=
  continuous_pi fun j ↦ hξ.continuous_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_iff.1 j.isLt)

/-- The iterated jet of order `k` of a `Cᵏ` map that vanishes for `|s| ≥ R` lies in every `Lᵖ`
of the strip. -/
theorem memLp_iteratedJet_of_contDiff {k : ℕ} {R : ℝ} (hξ : ContDiff ℝ k ξ)
    (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) (p : ℝ≥0∞) : MemLp (iteratedJet k ξ) p stripMeasure :=
  TauCeti.StripSobolev.memLp_stripMeasure_of_continuous (continuous_iteratedJet hξ)
    (fun _ hz ↦ funext fun j ↦ iteratedFDeriv_eq_zero_of_lt_abs hR hz j) p

/-- The iterated jet of a smooth test section lies in every `Lᵖ` of the strip. -/
theorem memLp_iteratedJet (hξ : ξ ∈ smoothTestSection F) (k : ℕ) (p : ℝ≥0∞) :
    MemLp (iteratedJet k ξ) p stripMeasure := by
  obtain ⟨-, -, R, hR⟩ := mem_smoothTestSection_iff.1 hξ
  exact memLp_iteratedJet_of_contDiff (contDiff_of_mem_smoothTestSection hξ k) hR p

/-! ### The space `W^{k,p}` -/

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- The `Lᵖ` iterated jet of order `k` of a smooth test section. -/
def iteratedJetLp : smoothTestSection F →ₗ[ℝ] Lp (IteratedJet F k) p stripMeasure where
  toFun ξ := (memLp_iteratedJet ξ.property k p).toLp _
  map_add' ξ η := by
    simp only [Submodule.coe_add,
      iteratedJet_add (contDiff_of_mem_smoothTestSection ξ.property k)
        (contDiff_of_mem_smoothTestSection η.property k)]
    exact MemLp.toLp_add _ _
  map_smul' c ξ := by
    simp only [SetLike.val_smul,
      iteratedJet_smul c (contDiff_of_mem_smoothTestSection ξ.property k), RingHom.id_apply]
    exact MemLp.toLp_const_smul _ _

variable {p k}

omit [Fact (1 ≤ p)] in
/-- The `Lᵖ` iterated jet of a smooth test section is the class of its iterated jet. -/
theorem iteratedJetLp_apply (ξ : smoothTestSection F) :
    iteratedJetLp p k ξ = (memLp_iteratedJet ξ.property k p).toLp (iteratedJet k (ξ : ℝ × ℝ → F)) :=
  (rfl)

omit [Fact (1 ≤ p)] in
/-- The `Lᵖ` iterated jet of a smooth test section is represented by its iterated jet. -/
theorem coeFn_iteratedJetLp (ξ : smoothTestSection F) :
    iteratedJetLp p k ξ =ᵐ[stripMeasure] iteratedJet k (ξ : ℝ × ℝ → F) :=
  MemLp.coeFn_toLp (memLp_iteratedJet ξ.property k p)

variable (F p k) in
/-- **The Sobolev space `W^{k,p}` of the cylinder.** The closure in
`Lᵖ(ℝ × [0, 1], IteratedJet F k)` of the iterated jets `(ξ, Dξ, …, Dᵏξ)` of smooth test sections.
For `1 ≤ p < ∞` it is the Sobolev space `W^{k,p}(ℝ × S¹, F)`, the completion of the test
sections in the `W^{k,p}` norm. -/
def Wkp : Submodule ℝ (Lp (IteratedJet F k) p stripMeasure) :=
  (LinearMap.range (iteratedJetLp (F := F) p k)).topologicalClosure

variable (F p k) in
theorem Wkp_def :
    Wkp F p k = (LinearMap.range (iteratedJetLp (F := F) p k)).topologicalClosure :=
  (rfl)

variable (F p k) in
/-- `Wkp F p k` is a closed subspace of `Lᵖ`. -/
theorem isClosed_Wkp : IsClosed (Wkp F p k : Set (Lp (IteratedJet F k) p stripMeasure)) :=
  Submodule.isClosed_topologicalClosure _

/-- The `Lᵖ` iterated jet of a smooth test section lies in `Wkp`. -/
theorem iteratedJetLp_mem_Wkp (ξ : smoothTestSection F) : iteratedJetLp p k ξ ∈ Wkp F p k :=
  Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ ξ)

/-- A continuous linear map that sends the iterated jets of the smooth test sections into a
closed subspace `T` sends all of `Wkp F p k` into `T`. -/
theorem Wkp_le_comap {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (L : Lp (IteratedJet F k) p stripMeasure →L[ℝ] E) {T : Submodule ℝ E}
    (hT : IsClosed (T : Set E)) (h : ∀ ξ, L (iteratedJetLp p k ξ) ∈ T) :
    Wkp F p k ≤ T.comap (L : Lp (IteratedJet F k) p stripMeasure →ₗ[ℝ] E) :=
  Submodule.topologicalClosure_minimal _ (by rintro _ ⟨ξ, rfl⟩; exact h ξ)
    (hT.preimage L.continuous)

namespace Wkp

variable (p k) in
/-- The class in `W^{k,p}` of a smooth test section. -/
def toWkp : smoothTestSection F →ₗ[ℝ] Wkp F p k :=
  (iteratedJetLp p k).codRestrict _ iteratedJetLp_mem_Wkp

@[simp]
theorem coe_toWkp (ξ : smoothTestSection F) :
    (toWkp p k ξ : Lp (IteratedJet F k) p stripMeasure) = iteratedJetLp p k ξ :=
  (rfl)

variable (F p k) in
/-- The classes of the smooth test sections are dense in `W^{k,p}`. -/
theorem denseRange_toWkp : DenseRange (toWkp (F := F) p k) := by
  rw [DenseRange, Subtype.dense_iff, ← range_comp]
  simp only [Function.comp_def, coe_toWkp]
  rw [Wkp_def, Submodule.topologicalClosure_coe, LinearMap.coe_range]

/-- A closed property of elements of `W^{k,p}` that holds for the classes of all smooth test
sections holds for every element. -/
@[elab_as_elim]
theorem induction {P : Wkp F p k → Prop} (hP : IsClosed {x | P x})
    (h : ∀ ξ : smoothTestSection F, P (toWkp p k ξ)) (x : Wkp F p k) : P x :=
  (denseRange_toWkp F p k).induction_on x hP h

end Wkp

/-! ### Sections with iterated jets in `Lᵖ` -/

open Metric ContinuousLinearMap Convolution in
/-- The convolution of a normalized bump function centred at `0` with a continuous map
`ξ : ℝ × ℝ → F` of period one in `t` that vanishes for `|s|` large is a smooth test section. -/
theorem normed_convolution_mem_smoothTestSection (ρ : ContDiffBump (0 : ℝ × ℝ))
    (hξ : Continuous ξ) (hper : ∀ s t, ξ (s, t + 1) = ξ (s, t)) {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) :
    ρ.normed volume ⋆[lsmul ℝ ℝ, volume] ξ ∈ smoothTestSection F := by
  refine ⟨ρ.contDiff_normed_convolution hξ.locallyIntegrable, fun s t ↦ ?_, R + ρ.rOut,
    fun s t hs ↦ ?_⟩
  · simp only [convolution_def]
    congr 1 with w
    obtain ⟨a, b⟩ := w
    simp only [Prod.mk_sub_mk, show t + 1 - b = t - b + 1 by ring, hper]
  · rw [ContDiffBump.normed_convolution_eq_of_eqOn (g₂ := 0) ρ fun w hw ↦ ?_,
      convolution_zero, Pi.zero_apply]
    have hw1 : |w.1 - s| < ρ.rOut := by
      have := mem_ball.1 hw
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at this
      exact this.1
    obtain ⟨a, b⟩ := w
    exact hR a b (by simp only at hw1; linarith [abs_sub_abs_le_abs_sub s a, abs_sub_comm a s])

open Metric ContinuousLinearMap Convolution in
/-- The mollification step of `toLp_iteratedJet_mem_Wkp_of_contDiff`: the case of a map that
vanishes for `|s|` large. -/
private theorem toLp_iteratedJet_mem_Wkp_of_eq_zero [CompleteSpace F] (hpt : p ≠ ∞)
    (hξ : ContDiff ℝ k ξ) (hper : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    (hR : ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0) (hj : MemLp (iteratedJet k ξ) p stripMeasure) :
    hj.toLp (iteratedJet k ξ) ∈ Wkp F p k := by
  obtain ⟨R, hR⟩ := hR
  -- The mollifications `ζ n = ρₙ ⋆ ξ` by normalized bumps of radius at most `1 / (n + 1)` are
  -- smooth test sections.
  set ρ : ℕ → ContDiffBump (0 : ℝ × ℝ) := fun n ↦ ContDiffBump.shrinking one_pos n
  set ζ : ℕ → ℝ × ℝ → F := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] ξ with hζ
  have hmem (n : ℕ) : ζ n ∈ smoothTestSection F :=
    normed_convolution_mem_smoothTestSection (ρ n) hξ.continuous hper hR
  -- Their iterated jets converge to that of `ξ` in `Lᵖ`, order by order, since the derivatives of
  -- `ζ n` are the mollifications of those of `ξ`.
  refine (isClosed_Wkp F p k).mem_of_tendsto (b := atTop)
    (f := fun n : ℕ ↦ iteratedJetLp p k ⟨_, hmem n⟩) ?_
    (Eventually.of_forall fun n ↦ iteratedJetLp_mem_Wkp _)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_sub_pi (f := fun n ↦ iteratedJet k (ζ n)) (Fact.out : 1 ≤ p)
    (fun n ↦ (continuous_iteratedJet
      (contDiff_of_mem_smoothTestSection (hmem n) k)).aestronglyMeasurable)
    (continuous_iteratedJet hξ).aestronglyMeasurable fun j ↦ ?_).congr fun n ↦
      eLpNorm_congr_ae (((coeFn_iteratedJetLp _).sub hj.coeFn_toLp).symm)
  have hjk : ((j : ℕ) : WithTop ℕ∞) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
  simp only [iteratedJet_apply, hζ, ContDiffBump.iteratedFDeriv_normed_convolution hξ _ hjk]
  refine TauCeti.tendsto_eLpNorm_normed_convolution_sub_restrict hpt
    (ContDiffBump.tendsto_rOut_shrinking one_pos) one_pos ?_
  -- The derivative `Dʲ ξ` is in `Lᵖ` of the band `ℝ × (-1, 2)`: it is continuous, and vanishes
  -- there outside the compact set `K`.
  have hg : Continuous (iteratedFDeriv ℝ j ξ) := hξ.continuous_iteratedFDeriv hjk
  set K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-1) 2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hgK := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
    (hg.continuousOn.memLp_restrict_of_subset_isCompact (μ := volume) hK hK.measurableSet
      subset_rfl p)
  refine (hgK.mono_measure Measure.restrict_le_self).ae_eq ?_
  filter_upwards [ae_restrict_mem isOpen_thickening.measurableSet] with z hz
  by_cases hzK : z ∈ K
  · rw [indicator_of_mem hzK]
  rw [indicator_of_notMem hzK, iteratedFDeriv_eq_zero_of_lt_abs hR]
  obtain ⟨y, ⟨-, hy⟩, hzy⟩ := mem_thickening_iff.1 hz
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hzy
  contrapose! hzK
  exact ⟨abs_le.1 hzK, by constructor <;> linarith [abs_lt.1 hzy.2, hy.1, hy.2]⟩

/-- The cutoff step of `toLp_iteratedJet_mem_Wkp` and `toLp_iteratedJet_mem_Wkp_of_contDiff`: a
`Cᴺ` map `ξ`, periodic in `t` with period one, whose iterated jet of order `k ≤ N` is in `Lᵖ`
gives an element of `Wkp F p k`, for `1 ≤ p < ∞`, provided that every such map vanishing for `|s|`
large does. -/
private theorem toLp_iteratedJet_mem_Wkp_of_forall {N : ℕ∞} (hkN : (k : ℕ∞) ≤ N)
    (hpt : p ≠ ∞) (hξ : ContDiff ℝ N ξ) (hper : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    (hj : MemLp (iteratedJet k ξ) p stripMeasure)
    (H : ∀ η : ℝ × ℝ → F, ContDiff ℝ N η → (∀ s t, η (s, t + 1) = η (s, t)) →
      (∃ R, ∀ s t, R ≤ |s| → η (s, t) = 0) → ∀ hη : MemLp (iteratedJet k η) p stripMeasure,
        hη.toLp (iteratedJet k η) ∈ Wkp F p k) :
    hj.toLp (iteratedJet k ξ) ∈ Wkp F p k := by
  have hkN : (k : WithTop ℕ∞) ≤ N := by exact_mod_cast hkN
  -- The cut-off sections `φ (s / (n + 1)) ξ`, for a bump function `φ` equal to `1` for
  -- `|s| ≤ 1` and to `0` for `|s| ≥ 2`, are `Cᴺ`, periodic and vanish for `|s|` large.
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set χ : ℝ × ℝ → ℝ := φ ∘ ContinuousLinearMap.fst ℝ ℝ ℝ with hχ_def
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := φ.contDiff.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
  have hχ1 : χ =ᶠ[𝓝 0] 1 := by
    filter_upwards [(continuous_fst.continuousAt (x := (0 : ℝ × ℝ))).eventually
      φ.eventuallyEq_one] with z hz
    simpa [hχ_def] using hz
  have hB (i : ℕ) : ∃ B, ∀ z, ‖iteratedFDeriv ℝ i χ z‖ ≤ B := by
    obtain ⟨B, hB⟩ := ((φ.contDiff (n := i)).continuous_iteratedFDeriv
      le_rfl).bounded_above_of_compact_support (φ.hasCompactSupport.iteratedFDeriv i)
    exact ⟨B, fun z ↦ (Prod.norm_iteratedFDeriv_comp_fst (f := φ) z).trans_le (hB _)⟩
  choose B hB using hB
  set η : ℕ → ℝ × ℝ → F := fun n w ↦ χ (((n : ℝ) + 1)⁻¹ • w) • ξ w with hη
  have hηc (n : ℕ) : ContDiff ℝ N (η n) :=
    ((hχ.of_le (by exact_mod_cast le_top)).comp (contDiff_const_smul _)).smul hξ
  have hηp (n : ℕ) : ∀ s t, η n (s, t + 1) = η n (s, t) := fun s t ↦ by simp [hη, hχ_def, hper]
  have hηR (n : ℕ) : ∀ s t : ℝ, 2 * ((n : ℝ) + 1) ≤ |s| → η n (s, t) = 0 := fun s t hs ↦ by
    have h0 : φ (((n : ℝ) + 1)⁻¹ * s) = 0 := by
      refine φ.zero_of_le_dist ?_
      rw [Real.dist_0_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
      exact (le_inv_mul_iff₀ (by positivity)).2 (by rw [mul_comm]; exact hs)
    simp [hη, hχ_def, h0]
  have hηj (n : ℕ) : MemLp (iteratedJet k (η n)) p stripMeasure :=
    memLp_iteratedJet_of_contDiff ((hηc n).of_le hkN) (hηR n) p
  -- Their iterated jets converge to that of `ξ` in `Lᵖ`, order by order.
  refine (isClosed_Wkp F p k).mem_of_tendsto (b := atTop)
    (f := fun n : ℕ ↦ (hηj n).toLp (iteratedJet k (η n))) ?_
    (Eventually.of_forall fun n ↦ H _ (hηc n) (hηp n) ⟨_, hηR n⟩ (hηj n))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_sub_pi (f := fun n ↦ iteratedJet k (η n)) (Fact.out : 1 ≤ p)
    (fun n ↦ (continuous_iteratedJet ((hηc n).of_le hkN)).aestronglyMeasurable)
    (continuous_iteratedJet (hξ.of_le hkN)).aestronglyMeasurable
    fun j ↦ ?_).congr fun n ↦
      eLpNorm_congr_ae (((hηj n).coeFn_toLp.sub hj.coeFn_toLp).symm)
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
  exact TauCeti.tendsto_eLpNorm_iteratedFDeriv_cutoff_sub hpt
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) (hχ.of_le (by simp)) hχ1
    (fun i _ ↦ hB i) (hξ.of_le ((by exact_mod_cast hjk : ((j : ℕ) : WithTop ℕ∞) ≤ k).trans hkN))
    fun i hi ↦ by
      simpa using (memLp_pi_iff.1 hj) ⟨i, by omega⟩

/-- **Smooth sections with `Lᵖ` iterated jets lie in `W^{k,p}`.** If a smooth map
`ξ : ℝ × ℝ → F` of period one in `t` has its iterated jet `(ξ, Dξ, …, Dᵏξ)` in `Lᵖ` of the
strip, `1 ≤ p < ∞`, the class of that jet lies in `Wkp F p k`, although `ξ` need not vanish for
`|s|` large. This is the order-`k` analogue of Tau Ceti's
`TauCeti.CylinderSobolev.toLp_jet_mem_W1p`. For `F` complete, `ξ` need only be of class `Cᵏ`
(`toLp_iteratedJet_mem_Wkp_of_contDiff`). -/
theorem toLp_iteratedJet_mem_Wkp (hpt : p ≠ ∞) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    (hper : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (hj : MemLp (iteratedJet k ξ) p stripMeasure) :
    hj.toLp (iteratedJet k ξ) ∈ Wkp F p k :=
  toLp_iteratedJet_mem_Wkp_of_forall le_top hpt hξ hper hj
    fun η hη hηp hηR _ ↦ by
      simpa only [iteratedJetLp_apply] using iteratedJetLp_mem_Wkp (p := p) (k := k)
        ⟨η, hη, hηp, hηR⟩

/-- **`Cᵏ` sections with `Lᵖ` iterated jets lie in `W^{k,p}`.** If a map `ξ : ℝ × ℝ → F` of class
`Cᵏ` and of period one in `t` has its iterated jet `(ξ, Dξ, …, Dᵏξ)` in `Lᵖ` of the strip,
`1 ≤ p < ∞`, and `F` is complete, the class of that jet lies in `Wkp F p k`. -/
theorem toLp_iteratedJet_mem_Wkp_of_contDiff [CompleteSpace F] (hpt : p ≠ ∞)
    (hξ : ContDiff ℝ k ξ) (hper : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    (hj : MemLp (iteratedJet k ξ) p stripMeasure) :
    hj.toLp (iteratedJet k ξ) ∈ Wkp F p k :=
  toLp_iteratedJet_mem_Wkp_of_forall le_rfl hpt hξ hper hj
    fun _ hη hηp hηR hηj ↦ toLp_iteratedJet_mem_Wkp_of_eq_zero hpt hη hηp hηR hηj

/-! ### Maps on the fibres -/

namespace IteratedJet

variable (F k) in
/-- Forgetting the top order of an iterated jet. -/
def lowerOrderL : IteratedJet F (k + 1) →L[ℝ] IteratedJet F k :=
  ContinuousLinearMap.pi fun j : Fin (k + 1) ↦
    ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin (k + 2) ↦ ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ ℝ × ℝ) F)
      j.castSucc

@[simp]
theorem lowerOrderL_apply (a : IteratedJet F (k + 1)) (j : Fin (k + 1)) :
    lowerOrderL F k a j = a j.castSucc :=
  (rfl)

variable (F k) in
/-- The order-`0` part of an iterated jet, as a vector of `F`. -/
def valueL : IteratedJet F k →L[ℝ] F :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ ℝ × ℝ) F Fin.elim0).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin (k + 1) ↦ ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ ℝ × ℝ) F)
      ⟨0, k.succ_pos⟩)

theorem valueL_apply (a : IteratedJet F k) : valueL F k a = a ⟨0, k.succ_pos⟩ Fin.elim0 :=
  (rfl)

variable (F k) in
/-- For `j ≤ k` and fixed vectors `v`, the orders `j` and `j + 1` of an iterated jet read as
`(aⱼ v, aⱼ₊₁ ((1, 0), v), aⱼ₊₁ ((0, 1), v))`: on the iterated jet of `ξ`, the jet
`(η, ∂ₛ η, ∂ₜ η)` of `η = fun z ↦ Dʲ ξ z v` (`sliceL_iteratedJet`). -/
def sliceL (j : ℕ) (hj : j < k + 1) (v : Fin j → ℝ × ℝ) : IteratedJet F (k + 1) →L[ℝ] F × F × F :=
  let d : IteratedJet F (k + 1) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ ℝ × ℝ) F :=
    ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin (k + 2) ↦ ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ ℝ × ℝ) F)
      ⟨j + 1, by omega⟩
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × ℝ) F v).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun i : Fin (k + 2) ↦ ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ ℝ × ℝ) F)
        ⟨j, by omega⟩)).prod
    (((ContinuousMultilinearMap.apply ℝ _ F (Fin.cons ((1 : ℝ), (0 : ℝ)) v)).comp d).prod
      ((ContinuousMultilinearMap.apply ℝ _ F (Fin.cons ((0 : ℝ), (1 : ℝ)) v)).comp d))

theorem sliceL_apply (j : ℕ) (hj : j < k + 1) (v : Fin j → ℝ × ℝ) (a : IteratedJet F (k + 1)) :
    sliceL F k j hj v a = (a ⟨j, by omega⟩ v, a ⟨j + 1, by omega⟩ (Fin.cons (1, 0) v),
      a ⟨j + 1, by omega⟩ (Fin.cons (0, 1) v)) :=
  (rfl)

/-- On the iterated jet of `ξ`, `sliceL` at `v` is the jet of `z ↦ Dʲ ξ z v`. -/
theorem sliceL_iteratedJet {j : ℕ} (hj : j < k + 1) (v : Fin j → ℝ × ℝ) {z : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j ξ) z) :
    sliceL F k j hj v (iteratedJet (k + 1) ξ z) = jet (fun w ↦ iteratedFDeriv ℝ j ξ w v) z := by
  have h (e : ℝ × ℝ) : iteratedFDeriv ℝ (j + 1) ξ z (Fin.cons e v) =
      fderiv ℝ (fun w ↦ iteratedFDeriv ℝ j ξ w v) z e := by
    rw [iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply hd,
      Fin.cons_zero, Fin.tail_cons]
  rw [sliceL_apply, jet_apply, ← h, ← h]
  simp only [iteratedJet_apply]

variable (F k) in
/-- The orders `0` and `1` of an iterated jet, read as `(ξ, ∂ₛ ξ, ∂ₜ ξ)`: the case `j = 0` of
`sliceL`. -/
def firstOrderL : IteratedJet F (k + 1) →L[ℝ] F × F × F :=
  sliceL F k 0 k.succ_pos Fin.elim0

theorem firstOrderL_def : firstOrderL F k = sliceL F k 0 k.succ_pos Fin.elim0 :=
  (rfl)

theorem firstOrderL_apply (a : IteratedJet F (k + 1)) :
    firstOrderL F k a = (a ⟨0, by omega⟩ Fin.elim0, a ⟨1, by omega⟩ fun _ ↦ (1, 0),
      a ⟨1, by omega⟩ fun _ ↦ (0, 1)) := by
  have h (e : ℝ × ℝ) : (Fin.cons e Fin.elim0 : Fin 1 → ℝ × ℝ) = fun _ ↦ e :=
    funext fun i ↦ by rw [Fin.fin_one_eq_zero i, Fin.cons_zero]
  rw [firstOrderL_def, sliceL_apply, h, h]

@[simp]
theorem fst_firstOrderL (a : IteratedJet F (k + 1)) :
    (firstOrderL F k a).1 = valueL F (k + 1) a := by
  rw [firstOrderL_apply, valueL_apply]

@[simp]
theorem fst_snd_firstOrderL (a : IteratedJet F (k + 1)) :
    (firstOrderL F k a).2.1 = a ⟨1, by omega⟩ fun _ ↦ (1, 0) := by
  rw [firstOrderL_apply]

@[simp]
theorem snd_snd_firstOrderL (a : IteratedJet F (k + 1)) :
    (firstOrderL F k a).2.2 = a ⟨1, by omega⟩ fun _ ↦ (0, 1) := by
  rw [firstOrderL_apply]

@[simp]
theorem valueL_lowerOrderL (a : IteratedJet F (k + 1)) :
    valueL F k (lowerOrderL F k a) = valueL F (k + 1) a :=
  (rfl)

@[simp]
theorem valueL_iteratedJet (z : ℝ × ℝ) : valueL F k (iteratedJet k ξ z) = ξ z := by
  rw [valueL_apply, iteratedJet_apply]
  exact iteratedFDeriv_zero_apply _

@[simp]
theorem lowerOrderL_iteratedJet (z : ℝ × ℝ) :
    lowerOrderL F k (iteratedJet (k + 1) ξ z) = iteratedJet k ξ z :=
  (rfl)

@[simp]
theorem firstOrderL_iteratedJet (z : ℝ × ℝ) :
    firstOrderL F k (iteratedJet (k + 1) ξ z) = jet ξ z := by
  rw [firstOrderL_apply, jet_apply]
  refine Prod.ext (iteratedFDeriv_zero_apply _) (Prod.ext ?_ ?_) <;>
    exact iteratedFDeriv_one_apply _

end IteratedJet

/-! ### The maps on `W^{k,p}` -/

/-- A continuous linear map on the fibres, applied to the `Lᵖ` iterated jet of a smooth test
section, is represented by its value on the iterated jet. -/
theorem coeFn_compLpL_iteratedJetLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : IteratedJet F k →L[ℝ] E) (ξ : smoothTestSection F) :
    g.compLpL p stripMeasure (iteratedJetLp p k ξ) =ᵐ[stripMeasure]
      fun z ↦ g (iteratedJet k (ξ : ℝ × ℝ → F) z) := by
  filter_upwards [g.coeFn_compLpL (iteratedJetLp p k ξ), coeFn_iteratedJetLp (p := p) (k := k) ξ]
    with z h₁ h₂
  rw [h₁, h₂]

namespace Wkp

variable (F p k) in
/-- **Forgetting the top order**, `W^{k+1,p} → W^{k,p}`: `(ξ, …, Dᵏ⁺¹ξ) ↦ (ξ, …, Dᵏξ)`. -/
def lowerOrderL : Wkp F p (k + 1) →L[ℝ] Wkp F p k :=
  (((IteratedJet.lowerOrderL F k).compLpL p stripMeasure).comp
      (Wkp F p (k + 1)).subtypeL).codRestrict (Wkp F p k) fun x ↦
    Submodule.mem_comap.1 <| Wkp_le_comap ((IteratedJet.lowerOrderL F k).compLpL p stripMeasure)
      (isClosed_Wkp F p k) (fun ξ ↦ by
      have h : (IteratedJet.lowerOrderL F k).compLpL p stripMeasure (iteratedJetLp p (k + 1) ξ) =
          iteratedJetLp p k ξ := Lp.ext <| by
        filter_upwards [coeFn_compLpL_iteratedJetLp (p := p) (IteratedJet.lowerOrderL F k) ξ,
          coeFn_iteratedJetLp (p := p) (k := k) ξ] with z h₁ h₂
        rw [h₁, h₂, IteratedJet.lowerOrderL_iteratedJet]
      rw [h]
      exact iteratedJetLp_mem_Wkp ξ) x.property

theorem coe_lowerOrderL (x : Wkp F p (k + 1)) :
    (lowerOrderL F p k x : Lp (IteratedJet F k) p stripMeasure) =
      (IteratedJet.lowerOrderL F k).compLpL p stripMeasure x :=
  (rfl)

/-- The lower orders of an element of `W^{k+1,p}` are represented by the lower orders of its
iterated jet. -/
theorem coeFn_lowerOrderL (x : Wkp F p (k + 1)) :
    (lowerOrderL F p k x : Lp (IteratedJet F k) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ IteratedJet.lowerOrderL F k ((x : Lp (IteratedJet F (k + 1)) p stripMeasure) z) := by
  rw [coe_lowerOrderL]
  exact (IteratedJet.lowerOrderL F k).coeFn_compLpL _

/-- Forgetting the top order of the class of a smooth test section gives its class one order
lower. -/
@[simp]
theorem lowerOrderL_toWkp (ξ : smoothTestSection F) :
    lowerOrderL F p k (toWkp p (k + 1) ξ) = toWkp p k ξ := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_lowerOrderL (toWkp p (k + 1) ξ), coeFn_iteratedJetLp (p := p) (k := k) ξ,
    coeFn_iteratedJetLp (p := p) (k := k + 1) ξ] with z h₁ h₂ h₃
  rw [h₁, coe_toWkp, h₃, coe_toWkp, h₂, IteratedJet.lowerOrderL_iteratedJet]

variable (F p k) in
/-- **The value** of an element of `W^{k,p}`, its order `0`, in `Lᵖ(ℝ × [0, 1], F)`. -/
def toLpL : Wkp F p k →L[ℝ] Lp F p stripMeasure :=
  ((IteratedJet.valueL F k).compLpL p stripMeasure).comp (Wkp F p k).subtypeL

theorem coe_toLpL (x : Wkp F p k) :
    toLpL F p k x = (IteratedJet.valueL F k).compLpL p stripMeasure x :=
  (rfl)

/-- The value of an element of `W^{k,p}` is represented by the order `0` of its iterated jet. -/
theorem coeFn_toLpL (x : Wkp F p k) :
    toLpL F p k x =ᵐ[stripMeasure]
      fun z ↦ IteratedJet.valueL F k ((x : Lp (IteratedJet F k) p stripMeasure) z) := by
  rw [coe_toLpL]
  exact (IteratedJet.valueL F k).coeFn_compLpL _

/-- The value of the class of a smooth test section is the class of the section. -/
@[simp]
theorem toLpL_toWkp (ξ : smoothTestSection F) :
    toLpL F p k (toWkp p k ξ) = (memLp_of_mem_smoothTestSection ξ.property p).toLp ξ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpL (toWkp p k ξ), coeFn_iteratedJetLp (p := p) (k := k) ξ,
    (memLp_of_mem_smoothTestSection ξ.property p).coeFn_toLp] with z h₁ h₂ h₃
  rw [h₁, coe_toWkp, h₂, h₃, IteratedJet.valueL_iteratedJet]

/-- The value does not see the top order. -/
@[simp]
theorem toLpL_lowerOrderL (x : Wkp F p (k + 1)) :
    toLpL F p k (lowerOrderL F p k x) = toLpL F p (k + 1) x := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLpL (lowerOrderL F p k x), coeFn_toLpL x, coeFn_lowerOrderL x]
    with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, IteratedJet.valueL_lowerOrderL]

/-- The orders `0` and `1` of the `Lᵖ` iterated jet of a smooth test section are its `Lᵖ` jet
`(ξ, ∂ₛ ξ, ∂ₜ ξ)`. -/
theorem compLpL_firstOrderL_iteratedJetLp (ξ : smoothTestSection F) :
    (IteratedJet.firstOrderL F k).compLpL p stripMeasure (iteratedJetLp p (k + 1) ξ) =
      jetLp p (testSection F) (Submodule.inclusion smoothTestSection_le_testSection ξ) :=
  Lp.ext <| by
    filter_upwards [coeFn_compLpL_iteratedJetLp (p := p) (IteratedJet.firstOrderL F k) ξ,
      coeFn_jetLp p (Submodule.inclusion smoothTestSection_le_testSection ξ)] with z h₁ h₂
    rw [h₁, h₂, Submodule.coe_inclusion, IteratedJet.firstOrderL_iteratedJet]

/-- The image under `IteratedJet.sliceL` of the `Lᵖ` iterated jet of a smooth test section `ξ` is
the `Lᵖ` jet of the test section `z ↦ Dʲ ξ z v`. -/
theorem compLpL_sliceL_iteratedJetLp {j : ℕ} (hj : j < k + 1) (v : Fin j → ℝ × ℝ)
    (ξ : smoothTestSection F) :
    (IteratedJet.sliceL F k j hj v).compLpL p stripMeasure (iteratedJetLp p (k + 1) ξ) =
      jetLp p (testSection F) ⟨_, smoothTestSection_le_testSection
        (iteratedFDeriv_apply_mem_smoothTestSection ξ.property j v)⟩ :=
  Lp.ext <| by
    filter_upwards [coeFn_compLpL_iteratedJetLp (p := p) (IteratedJet.sliceL F k j hj v) ξ,
      coeFn_jetLp p (⟨_, smoothTestSection_le_testSection
        (iteratedFDeriv_apply_mem_smoothTestSection ξ.property j v)⟩ : testSection F)]
      with z h₁ h₂
    rw [h₁, h₂, IteratedJet.sliceL_iteratedJet hj v
      ((contDiff_of_mem_smoothTestSection ξ.property (j + 1)).differentiable_iteratedFDeriv
        (by norm_cast; omega) z)]

variable (F p k) in
/-- For `j ≤ k` and fixed vectors `v`, the element of Tau Ceti's `W^{1,p}` read from the orders
`j` and `j + 1` of an element of `W^{k+1,p}` by `IteratedJet.sliceL`. On the class of a smooth
test section `ξ` it is the class of `z ↦ Dʲ ξ z v` (`sliceL_toWkp`). -/
def sliceL (j : ℕ) (hj : j < k + 1) (v : Fin j → ℝ × ℝ) : Wkp F p (k + 1) →L[ℝ] W1p F p :=
  (((IteratedJet.sliceL F k j hj v).compLpL p stripMeasure).comp
      (Wkp F p (k + 1)).subtypeL).codRestrict (W1p F p) fun x ↦
    Submodule.mem_comap.1 <| Wkp_le_comap ((IteratedJet.sliceL F k j hj v).compLpL p stripMeasure)
      (TauCeti.StripSobolev.isClosed_jetClosure p (testSection F)) (fun ξ ↦ by
      rw [compLpL_sliceL_iteratedJetLp, ← TauCeti.StripSobolev.coe_toJetClosure]
      exact Submodule.coe_mem _) x.property

theorem coe_sliceL (j : ℕ) (hj : j < k + 1) (v : Fin j → ℝ × ℝ) (x : Wkp F p (k + 1)) :
    (sliceL F p k j hj v x : Lp (F × F × F) p stripMeasure) =
      (IteratedJet.sliceL F k j hj v).compLpL p stripMeasure x :=
  (rfl)

/-- `sliceL` is represented by `IteratedJet.sliceL` applied to the iterated jet. -/
theorem coeFn_sliceL (j : ℕ) (hj : j < k + 1) (v : Fin j → ℝ × ℝ) (x : Wkp F p (k + 1)) :
    (sliceL F p k j hj v x : Lp (F × F × F) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ IteratedJet.sliceL F k j hj v
        ((x : Lp (IteratedJet F (k + 1)) p stripMeasure) z) := by
  rw [coe_sliceL]
  exact (IteratedJet.sliceL F k j hj v).coeFn_compLpL _

/-- On the class of a smooth test section `ξ`, `sliceL` at `v` is the class in `W^{1,p}` of the
test section `z ↦ Dʲ ξ z v`. -/
@[simp]
theorem sliceL_toWkp (j : ℕ) (hj : j < k + 1) (v : Fin j → ℝ × ℝ) (ξ : smoothTestSection F) :
    sliceL F p k j hj v (toWkp p (k + 1) ξ) =
      TauCeti.CylinderSobolev.toW1p p ⟨_, smoothTestSection_le_testSection
        (iteratedFDeriv_apply_mem_smoothTestSection ξ.property j v)⟩ :=
  Subtype.ext <| by
    rw [coe_sliceL, coe_toWkp, compLpL_sliceL_iteratedJetLp,
      TauCeti.StripSobolev.coe_toJetClosure]

variable (F p k) in
/-- **The `W^{1,p}` part** of an element of `W^{k+1,p}`: its orders `0` and `1`, read as
`(ξ, ∂ₛ ξ, ∂ₜ ξ)`, an element of Tau Ceti's `TauCeti.CylinderSobolev.W1p F p`. It is `sliceL`
for `j = 0`. -/
def firstOrderL : Wkp F p (k + 1) →L[ℝ] W1p F p :=
  sliceL F p k 0 k.succ_pos Fin.elim0

theorem firstOrderL_def : firstOrderL F p k = sliceL F p k 0 k.succ_pos Fin.elim0 :=
  (rfl)

theorem coe_firstOrderL (x : Wkp F p (k + 1)) :
    (firstOrderL F p k x : Lp (F × F × F) p stripMeasure) =
      (IteratedJet.firstOrderL F k).compLpL p stripMeasure x := by
  rw [firstOrderL_def, coe_sliceL, IteratedJet.firstOrderL_def]

/-- The `W^{1,p}` part of an element of `W^{k+1,p}` is represented by the orders `0` and `1` of
its iterated jet. -/
theorem coeFn_firstOrderL (x : Wkp F p (k + 1)) :
    (firstOrderL F p k x : Lp (F × F × F) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ IteratedJet.firstOrderL F k ((x : Lp (IteratedJet F (k + 1)) p stripMeasure) z) := by
  rw [coe_firstOrderL]
  exact (IteratedJet.firstOrderL F k).coeFn_compLpL _

/-- The `W^{1,p}` part of the class of a smooth test section is its class in `W^{1,p}`. -/
@[simp]
theorem firstOrderL_toWkp (ξ : smoothTestSection F) :
    firstOrderL F p k (toWkp p (k + 1) ξ) =
      TauCeti.CylinderSobolev.toW1p p (Submodule.inclusion smoothTestSection_le_testSection ξ) :=
  by rw [firstOrderL_def, sliceL_toWkp]; congr 2

/-- The value of the `W^{1,p}` part of an element of `W^{k+1,p}` is its value. -/
@[simp]
theorem valueL_firstOrderL (x : Wkp F p (k + 1)) :
    TauCeti.CylinderSobolev.valueL p (firstOrderL F p k x) = toLpL F p (k + 1) x := by
  refine Lp.ext ?_
  filter_upwards [TauCeti.CylinderSobolev.coeFn_valueL (firstOrderL F p k x),
    coeFn_firstOrderL x, coeFn_toLpL x] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, IteratedJet.fst_firstOrderL]

/-! ### Injectivity -/

private theorem ae_lowerOrderL_eq_zero {x : Wkp F p (k + 1)} (hx : lowerOrderL F p k x = 0) :
    ∀ᵐ z ∂stripMeasure,
      IteratedJet.lowerOrderL F k ((x : Lp (IteratedJet F (k + 1)) p stripMeasure) z) = 0 := by
  have h0 : (lowerOrderL F p k x : Lp (IteratedJet F k) p stripMeasure) =ᵐ[stripMeasure] 0 := by
    rw [hx, ZeroMemClass.coe_zero]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [coeFn_lowerOrderL x, h0] with z h₁ h₂
  rw [← h₁, h₂, Pi.zero_apply]

/-- If the orders `0, …, k` of `x ∈ W^{k+1,p}` vanish, then so does `sliceL` at order `k`: its
value is the order `k`, and an element of `W^{1,p}` is determined by its value. -/
private theorem sliceL_eq_zero [CompleteSpace F] {x : Wkp F p (k + 1)}
    (hx : lowerOrderL F p k x = 0) (v : Fin k → ℝ × ℝ) :
    sliceL F p k k k.lt_succ_self v x = 0 := by
  refine TauCeti.CylinderSobolev.valueL_injective' ?_
  rw [map_zero]
  refine Lp.ext ?_
  filter_upwards [TauCeti.CylinderSobolev.coeFn_valueL (sliceL F p k k k.lt_succ_self v x),
    coeFn_sliceL k k.lt_succ_self v x, ae_lowerOrderL_eq_zero hx,
    Lp.coeFn_zero F p stripMeasure] with z h₁ h₂ h₃ h₄
  have h := congrArg (fun a ↦ a (Fin.last k) v) h₃
  rw [IteratedJet.lowerOrderL_apply] at h
  rw [h₁, h₂, h₄, IteratedJet.sliceL_apply, Pi.zero_apply]
  exact h

/-- **An element of `W^{k+1,p}` is determined by its orders up to `k`.** If the orders
`0, …, k` of `x ∈ W^{k+1,p}` vanish, so does its order `k + 1`. -/
theorem eq_zero_of_lowerOrderL_eq_zero [CompleteSpace F] {x : Wkp F p (k + 1)}
    (hx : lowerOrderL F p k x = 0) : x = 0 := by
  set X := (x : Lp (IteratedJet F (k + 1)) p stripMeasure)
  have hlow := ae_lowerOrderL_eq_zero hx
  have hslice : ∀ᵐ z ∂stripMeasure, ∀ v : Fin k → Fin 2,
      IteratedJet.sliceL F k k k.lt_succ_self (fun i ↦ Module.Basis.finTwoProd ℝ (v i)) (X z) = 0 :=
    ae_all_iff.2 fun v ↦ by
      have h0 : (sliceL F p k k k.lt_succ_self (fun i ↦ Module.Basis.finTwoProd ℝ (v i)) x :
          Lp (F × F × F) p stripMeasure) =ᵐ[stripMeasure] 0 := by
        rw [sliceL_eq_zero hx, ZeroMemClass.coe_zero]
        exact Lp.coeFn_zero _ _ _
      filter_upwards [coeFn_sliceL k k.lt_succ_self _ x, h0] with z h₁ h₂
      rw [← h₁, h₂, Pi.zero_apply]
  have hX : X =ᵐ[stripMeasure] 0 := by
    filter_upwards [hlow, hslice] with z h₁ h₂
    rw [Pi.zero_apply]
    -- The top order vanishes on the tuples `(e, u)` of basis vectors, by `sliceL`.
    have key : ∀ (u : Fin k → Fin 2) (e : Fin 2),
        X z ⟨k + 1, by omega⟩ (Fin.cons (Module.Basis.finTwoProd ℝ e)
          fun i ↦ Module.Basis.finTwoProd ℝ (u i)) = 0 := by
      intro u e
      have hu := h₂ u
      rw [IteratedJet.sliceL_apply, Prod.mk_eq_zero, Prod.mk_eq_zero] at hu
      fin_cases e
      · simpa [Module.Basis.finTwoProd_zero] using hu.2.1
      · simpa [Module.Basis.finTwoProd_one] using hu.2.2
    refine funext fun j ↦ Fin.lastCases ?_ (fun i ↦ congrFun h₁ i) j
    refine ContinuousMultilinearMap.toMultilinearMap_injective
      (Module.Basis.ext_multilinear (fun _ ↦ Module.Basis.finTwoProd ℝ)
        fun (w : Fin (k + 1) → Fin 2) ↦ ?_)
    have h := key (Fin.tail w) (w 0)
    rw [show (Fin.cons (Module.Basis.finTwoProd ℝ (w 0))
        fun i ↦ Module.Basis.finTwoProd ℝ (Fin.tail w i) : Fin (k + 1) → ℝ × ℝ) =
        fun i ↦ Module.Basis.finTwoProd ℝ (w i) from
      Fin.cons_self_tail fun i ↦ Module.Basis.finTwoProd ℝ (w i)] at h
    exact h
  exact Subtype.ext (Lp.ext (hX.trans (Lp.coeFn_zero _ _ _).symm))

/-- **Forgetting the top order is injective** on `W^{k+1,p}`: an element is determined by its
orders up to `k`. -/
theorem lowerOrderL_injective [CompleteSpace F] : Function.Injective (lowerOrderL F p k) :=
  (injective_iff_map_eq_zero _).2 fun _ ↦ eq_zero_of_lowerOrderL_eq_zero

/-- On `W^{0,p}`, the value is injective: the iterated jet of order `0` is the value. -/
private theorem toLpL_injective_zero : Function.Injective (toLpL F p 0) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext (Lp.ext ?_)
  have h0 : toLpL F p 0 x =ᵐ[stripMeasure] 0 := by
    rw [hx]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [coeFn_toLpL x, h0, Lp.coeFn_zero (IteratedJet F 0) p stripMeasure]
    with z h₁ h₂ h₃
  rw [ZeroMemClass.coe_zero, h₃, Pi.zero_apply]
  refine funext fun ⟨j, hj⟩ ↦ ?_
  obtain rfl : j = 0 := by omega
  ext m
  rw [Subsingleton.elim m Fin.elim0]
  rw [h₁, IteratedJet.valueL_apply] at h₂
  exact h₂

/-- **An element of `W^{k,p}` is determined by its value.** -/
theorem toLpL_injective [CompleteSpace F] : Function.Injective (toLpL F p k) := by
  induction k with
  | zero => exact toLpL_injective_zero
  | succ k ih =>
    exact fun x y h ↦ lowerOrderL_injective (ih (by rwa [toLpL_lowerOrderL, toLpL_lowerOrderL]))

/-- **An element of `W^{k+1,p}` is determined by its `W^{1,p}` part.** -/
theorem firstOrderL_injective [CompleteSpace F] : Function.Injective (firstOrderL F p k) :=
  fun x y h ↦ toLpL_injective (by rw [← valueL_firstOrderL, ← valueL_firstOrderL, h])

/-- **The value map of `W^{k,p}` has dense range** in `Lᵖ(ℝ × [0, 1], F)` for `1 ≤ p < ∞`: its
range contains the classes of the smooth test sections, which are dense. -/
theorem denseRange_toLpL (hp : p ≠ ⊤) : DenseRange (toLpL F p k) := by
  refine (TauCeti.StripSobolev.dense_contDiff_periodic_eventually_eq_zero hp).mono ?_
  rintro f ⟨g, hfg, hg, hgp, R, hR⟩
  refine ⟨toWkp p k ⟨g, hg, hgp, R, fun s t hs ↦ hR (s, t) hs⟩, ?_⟩
  rw [toLpL_toWkp]
  exact Lp.ext ((MemLp.coeFn_toLp _).trans hfg.symm)

end Wkp

end SymplecticGeometry.CylinderSobolev

end
