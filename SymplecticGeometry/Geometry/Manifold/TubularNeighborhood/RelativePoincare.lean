/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.TubularNeighborhood.RelativePoincare
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Opens
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.NestedOpens
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Opens
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.ExtDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.DifferentialForm.Support

/-!
# Relative primitives near an embedded submanifold

This file derives, from Tau Ceti's relative Poincaré lemma
`TauCeti.SmoothEmbedding.exists_isSmoothForm_relative_primitive`, two kinds of primitives of
closed forms near the image of a smooth embedding, a primitive of a form that is closed only
on an open set, and a primitive of a difference of closed forms that vanishes near a closed set
on which the two forms agree.

**The difference of two closed forms.** Let `f : Q → M` be an embedding into a boundaryless
Hausdorff second-countable manifold, and let `η₀`, `η₁` be closed smooth `(k + 1)`-forms on `M`
with the same pullback to `Q`. Then on a tube `W` around `f(Q)`, inside any given open set
containing `f(Q)`, there is a smooth `k`-form `β` with `dβ = η₁ - η₀` on `W` that vanishes along
`f(Q)`. Its coordinate expressions have zero derivative at each point `f q` at which `η₁` and `η₀`
agree as forms on `T_{f q} M`. This is the first step of the relative Moser theorems
([McDuffSalamon2017], Lemma 3.2.1 and Exercise 3.2.6; [CannasdaSilva2001Lectures], Theorem 7.4). The
proof applies the relative Poincaré lemma to `η₁ - η₀` and bundles the primitive as a smooth form
on the tube, as Tau Ceti's
`TauCeti.SmoothTwoForm.exists_diffeomorph_fix_embedding_eventually_mpullback_eq` does inside its
proof.

**A form closed on an open set.** Let `θ` be a smooth `(k + 1)`-form on `M` and `U` an open set
on which `θ` is closed and at whose points `f q` it vanishes. Then on an open set `W` with
`f(Q) ∩ U ⊆ W ⊆ U`, `θ` has a smooth primitive that vanishes at each point `f q` of `W` and whose
coordinate expressions have zero derivative there. The proof applies the relative Poincaré lemma
on the open submanifold `U` to the restriction `f⁻¹(U) → U` of `f`, and pulls the primitive
back from the tube in `U` to its image `W` in `M` along the diffeomorphism
`TopologicalSpace.Opens.diffeomorphImageVal`; Tau Ceti's
`TauCeti.hasFDerivWithinAt_inChartAt_mpullback_of_apply_eq_zero` shows that this pullback keeps
the zero first jet at the points `f q`.

**Vanishing near a set where the forms agree.** Let `f`, `η₀` and `η₁` be as in the first
theorem, of degree `k + 2`, let `O₁` be an open set on which `η₁ = η₀`, and `L ⊆ O₁` closed.
Then the primitive `β` of `η₁ - η₀` can be chosen to vanish along `f(Q)` and on an open set
`O' ⊇ L`, on an open set `W` that contains `f(Q)` and `O'` and lies in `O ∪ O'` for any given
open `O ⊇ f(Q)`. The proof corrects the primitive `β₀` of the first theorem: on `O₁` it is
closed, so the second theorem, applied on the tube of `β₀`, gives a primitive `φ` of `β₀` near
`f(Q) ∩ O₁` with a zero first jet along `f(Q)`. For a cut-off `χ` equal to `1` near `L` and
supported in `O₁`, the form `β₀ - d(χ φ)` vanishes where `χ = 1`, and still at the points
`f q` (`TauCeti.mextDeriv_fun_smul_apply_eq_zero`); it is glued with `0` near `L`
(`TauCeti.RoughForm.exists_eq_sub_mextDeriv_and_eq_zero`). The cut-off step follows that of
Tau Ceti's `TauCeti.exists_eventuallyEq_mextDerivₗ`, for forms with values in `F` and with
control at the points `f q`.

**Prescribed pullback.** Let `f : Q → M` be a smooth embedding of boundaryless
finite-dimensional manifolds, with `M` Hausdorff and second countable, let `θ` be a closed smooth
`(k + 1)`-form on `M`, and let `β` be a smooth `k`-form on `Q` with `dβ = f^* θ`. Then on an open
neighbourhood of `f(Q)`, `θ` has a smooth primitive whose pullback along `f` is `β`.
For `β = 0` its conclusion `f^* γ = 0` is weaker than that of the relative Poincaré lemma, whose
primitive vanishes along the image as an ambient tensor and has a first-jet property there; the
theorem generalizes the pullback condition to an arbitrary `β`. The proof follows the converse
half of McDuff–Salamon's Proposition 3.5.31 ([McDuffSalamon2017]):

* `TauCeti.SmoothEmbedding.exists_mextDerivₗ_eq_and_mpullback_eq_of_leftInverse`: the theorem for
  an embedding with a smooth left inverse `ρ`. The closed forms `θ` and `d(ρ^* β)` both pull back
  to `dβ` along `f`, so the primitive of their difference from the first theorem gives a form `μ`
  vanishing along `f`, and `ρ^* β + μ` is the primitive sought.
The theorem itself applies the case of a left inverse on the open neighbourhood where the smooth
retraction of `TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction` is defined, and extends the
primitive to `M` with the restriction lemmas `TauCeti.mpullback_subtypeVal_surjective`,
`TauCeti.contMDiffAt_mpullback_subtypeVal_iff` and `TauCeti.mpullback_subtypeVal_mextDeriv`.

## Main results

* `TauCeti.SmoothEmbedding.exists_smoothForm_relative_primitive_sub`: the primitive of `η₁ - η₀`
  on a tube around `f(Q)`.
* `TauCeti.SmoothEmbedding.exists_smoothForm_relative_primitive_of_isOpen`: a primitive, near
  `f(Q) ∩ U`, of a form closed on an open set `U` and vanishing at the points `f q` of `U`.
* `TauCeti.SmoothEmbedding.exists_smoothForm_relative_primitive_sub_eq_zero_of_eqOn`: the
  primitive of `η₁ - η₀`, vanishing along `f(Q)` and near a closed set where `η₁ = η₀`.
* `TauCeti.RoughForm.exists_eq_sub_mextDeriv_and_eq_zero`: correcting a form by an exact form on
  an open set and gluing it with zero on another.
* `TauCeti.SmoothEmbedding.exists_mextDeriv_eq_and_mpullback_eq`: a primitive of `θ` near
  `f(Q)` whose pullback along `f` is `β`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
* [A. Cannas da Silva, *Lectures on Symplectic Geometry*][CannasdaSilva2001Lectures]
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti

section Glue

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Filter Topology in
/-- **Correcting a form by an exact form and gluing it with zero.** Let `W₂` and `O'` be open
sets of `M`, `b` a `(k + 1)`-form smooth at the points of `W₂` with `db = θ` there, and `c` a
`k`-form smooth on `W₂` with `dc = b` at the points of `W₂ ∩ O'`, where `θ` vanishes on `O'`.
Then there is a form `B` that is `b - dc` at the points of `W₂` and zero at those of `O'`; it is
smooth at the points of `W₂ ∪ O'`, with `dB = θ` there. -/
theorem RoughForm.exists_eq_sub_mextDeriv_and_eq_zero {k : ℕ} {b : RoughForm I M F (k + 1)}
    {c : RoughForm I M F k} {θ : RoughForm I M F (k + 2)} {W₂ O' : Set M} (hW₂ : IsOpen W₂)
    (hO' : IsOpen O')
    (hb : ∀ x ∈ W₂, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (b y)) x)
    (hc : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (c y)) W₂)
    (hcb : ∀ x ∈ W₂ ∩ O', mextDeriv c x = b x) (hdb : ∀ x ∈ W₂, mextDeriv b x = θ x)
    (hθ : ∀ x ∈ O', θ x = 0) :
    ∃ B : RoughForm I M F (k + 1), (∀ x ∈ W₂, B x = b x - mextDeriv c x) ∧ (∀ x ∈ O', B x = 0) ∧
      ∀ x ∈ W₂ ∪ O', ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (B y)) x ∧ mextDeriv B x = θ x := by
  obtain ⟨B, hBdef⟩ : ∃ B : RoughForm I M F (k + 1), B = (b - mextDeriv c).indicator O'ᶜ :=
    ⟨_, rfl⟩
  have hB (z : M) (hz : z ∈ W₂) : B z = b z - mextDeriv c z := by
    by_cases hzO : z ∈ O'
    · rw [hBdef, RoughForm.indicator_apply_of_notMem _ (show z ∉ O'ᶜ from not_not.2 hzO),
        hcb z ⟨hz, hzO⟩, sub_self]
    · rw [hBdef, RoughForm.indicator_apply_of_mem _ (show z ∈ O'ᶜ from hzO), Pi.sub_apply]
  have hBO' (z : M) (hz : z ∈ O') : B z = 0 := by
    rw [hBdef, RoughForm.indicator_apply_of_notMem _ (show z ∉ O'ᶜ from not_not.2 hz)]
  have hBW₂ (x : M) (hx : x ∈ W₂) : ∀ᶠ z in 𝓝 x, B z = (b - mextDeriv c) z := by
    filter_upwards [hW₂.mem_nhds hx] with z hz
    exact (hB z hz).trans (Pi.sub_apply _ _ _).symm
  have hBO'ev (x : M) (hx : x ∈ O') : ∀ᶠ z in 𝓝 x, B z = 0 := by
    filter_upwards [hO'.mem_nhds hx] with z hz
    exact hBO' z hz
  have hdc : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (mextDeriv c y)) W₂ :=
    contMDiffOn_mextDeriv_of_isOpen hW₂ (n := ∞) (hc.of_le (by simp))
  refine ⟨B, hB, hBO', fun x hx ↦ ?_⟩
  rcases hx with hx | hx
  · have hs := (hb x hx).sub_section (hdc.contMDiffAt (hW₂.mem_nhds hx))
    have hd₁ := b.differentiableWithinAt_inChartAt (s := univ)
      ((hb x hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    have hd₂ := (mextDeriv c).differentiableWithinAt_inChartAt (s := univ)
      ((hdc.contMDiffAt (hW₂.mem_nhds hx)).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    rw [preimage_univ, univ_inter] at hd₁ hd₂
    refine ⟨hs.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [hBW₂ x hx] with z hz
      rw [hz]
    · rw [mextDeriv_congr_of_eventuallyEq (hBW₂ x hx), mextDeriv_sub hd₁ hd₂,
        mextDeriv_mextDeriv_of_isOpen hW₂ (hc.of_le (by simp)) hx, sub_zero, hdb x hx]
  · refine ⟨((IsSmoothForm.zero (I := I) (M := M) (F := F) (k := k + 1) ∞).contMDiff x)
        |>.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [hBO'ev x hx] with z hz
      rw [hz, Pi.zero_apply]
    · rw [mextDeriv_apply_eq_zero_of_eventuallyEq_zero (hBO'ev x hx), hθ x hx]

end Glue

namespace SmoothEmbedding


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

open TopologicalSpace in
/-- **A relative primitive of a difference of closed forms on a tube.** Let `f : Q → M` be a
smooth embedding and let `η₀`, `η₁` be closed smooth `(k + 1)`-forms on `M` with
`f^* η₁ = f^* η₀`. For every open set `O ⊇ f(Q)` there are an open set `W` with
`f(Q) ⊆ W ⊆ O` and a smooth `k`-form `β` on `W` with `dβ = η₁|_W - η₀|_W`, such that `β`
vanishes at every point `f q`, and the chart expression of `β` at `f q` has zero derivative
whenever `η₁` and `η₀` agree at `f q`. -/
theorem exists_smoothForm_relative_primitive_sub (f : SmoothEmbedding J I ∞ Q M) {k : ℕ}
    {η₀ η₁ : SmoothForm I M F (k + 1)} (h₀ : η₀.IsClosed) (h₁ : η₁.IsClosed)
    (hf : SmoothForm.mpullback f f.contMDiff η₁ = SmoothForm.mpullback f f.contMDiff η₀)
    {O : Set M} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ (W : Opens M) (_ : (W : Set M) ⊆ O) (hfW : range f ⊆ W) (β : SmoothForm I W F k),
      mextDeriv β.val =
        (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal η₁ -
          SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal η₀).val ∧
      (∀ q, β.val ⟨f q, hfW (mem_range_self q)⟩ = 0) ∧
      ∀ q, η₁.val (f q) = η₀.val (f q) →
        HasFDerivAt (RoughForm.inChartAt β.val ⟨f q, hfW (mem_range_self q)⟩)
          (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F)
          (extChartAt I (⟨f q, hfW (mem_range_self q)⟩ : W) ⟨f q, hfW (mem_range_self q)⟩) := by
  have hf0 : mpullback (F := F) J I f (η₁ - η₀).val = 0 := by
    have h := (SmoothForm.mpullback_eq_iff f.contMDiff (φ := η₁ - η₀) (ψ := 0)).1 <| by
      rw [map_sub, sub_eq_zero.2 hf]
    rwa [ZeroMemClass.coe_zero] at h
  obtain ⟨W, hWO, hfW, hprim⟩ := f.exists_isSmoothForm_relative_primitive (F := F) hO hfO
  obtain ⟨β, hβ, hdβ, hβ0, hβ1⟩ := hprim (r := ⊤) le_top (η₁ - η₀).isSmoothForm
    ((SmoothForm.isClosed_def _).1 (h₁.sub h₀)) hf0
  refine ⟨W, hWO, hfW, ⟨β, hβ.mem_smoothBundleForms⟩, ?_, hβ0, fun q hq ↦ hβ1 q ?_⟩
  · rw [hdβ, ← map_sub]
    exact (SmoothForm.coe_mpullback _ _ _).symm
  · rw [SmoothBundleForm.sub_apply, hq, sub_self]

open TopologicalSpace in
/-- **A relative primitive of a form closed on an open set.** Let `f : Q → M` be a smooth
embedding, `U ⊆ M` open, and `θ` a smooth `(k + 1)`-form on `M` that is closed at every point of
`U` and vanishes at every point `f q` in `U`. Then there are an open set `W` with
`f(Q) ∩ U ⊆ W ⊆ U` and a smooth `k`-form `φ` on `W` with `dφ = θ|_W`, such that `φ` vanishes at
every point `f q` of `W` and its chart expression at each such point has zero derivative. -/
theorem exists_smoothForm_relative_primitive_of_isOpen (f : SmoothEmbedding J I ∞ Q M) {k : ℕ}
    {θ : SmoothForm I M F (k + 1)} {U : Set M} (hU : IsOpen U)
    (hθU : ∀ x ∈ U, mextDeriv θ.val x = 0) (hθf : ∀ q, f q ∈ U → θ.val (f q) = 0) :
    ∃ (W : Opens M) (_ : (W : Set M) ⊆ U) (hfW : range f ∩ U ⊆ W) (φ : SmoothForm I W F k),
      mextDeriv φ.val = (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal θ).val ∧
      (∀ q (hq : f q ∈ U), φ.val ⟨f q, hfW ⟨mem_range_self q, hq⟩⟩ = 0) ∧
      ∀ q (hq : f q ∈ U),
        HasFDerivAt (RoughForm.inChartAt φ.val ⟨f q, hfW ⟨mem_range_self q, hq⟩⟩)
          (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F)
          (extChartAt I (⟨f q, hfW ⟨mem_range_self q, hq⟩⟩ : W)
            ⟨f q, hfW ⟨mem_range_self q, hq⟩⟩) := by
  -- The restriction `g : f⁻¹(U) → U` of `f`, and the restriction `η` of `θ` to `U`.
  let V : Opens M := ⟨U, hU⟩
  let P : Opens Q := ⟨f ⁻¹' U, hU.preimage f.contMDiff.continuous⟩
  let g : SmoothEmbedding J I ∞ P V :=
    (f.compLocalDiffeomorph Subtype.val isLocalDiffeomorph_subtype_val
      Topology.IsEmbedding.subtypeVal).codRestrict V fun p ↦ by
        rw [compLocalDiffeomorph_apply]
        exact p.property
  have hg (p : P) : (g p : M) = f p := by
    rw [val_codRestrict_apply, compLocalDiffeomorph_apply]
  let η := mpullback (F := F) I I (Subtype.val : V → M) θ.val
  have hηx (x : V) : η x = θ.val x := mpullback_subtype_val_apply _ x
  have hη : IsSmoothForm I ∞ η := by
    simpa only [SmoothForm.coe_mpullback] using
      (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal θ).isSmoothForm
  have hdη : mextDeriv η = 0 := by
    rw [← mpullback_subtypeVal_mextDeriv]
    funext x
    rw [mpullback_subtype_val_apply, hθU x x.property]
    -- `0 x` and `0` are the zero of the fibre, reached through two instances of `Zero`.
    rfl
  have hgη : mpullback J I g η = 0 :=
    funext fun p ↦ mpullback_apply_eq_zero (by rw [hηx, hg]; exact hθf p p.property)
  -- A relative primitive `β` of `η` on a tube `T` in `U`.
  obtain ⟨T, -, hgT, hprim⟩ := g.exists_isSmoothForm_relative_primitive (F := F) isOpen_univ
    (subset_univ _)
  obtain ⟨β, hβ, hdβ, hβ0, hβ1⟩ := hprim (r := ⊤) le_top hη hdη hgη
  have hfT (q : Q) (hq : f q ∈ U) : (⟨f q, hq⟩ : V) ∈ T := by
    have h := hgT (mem_range_self (⟨q, hq⟩ : P))
    rwa [show g ⟨q, hq⟩ = ⟨f q, hq⟩ from Subtype.ext (hg _)] at h
  -- `φ` is the transport of `β` from `T` to its image `W` in `M`.
  let W := Opens.imageVal T
  let e := Opens.diffeomorphImageVal (I := I) (n := ∞) T
  have hfW : range f ∩ U ⊆ W := by
    rintro _ ⟨⟨q, rfl⟩, hq⟩
    exact Opens.mem_imageVal.2 ⟨hq, hfT q hq⟩
  have he (q : Q) (hq : f q ∈ U) :
      e.symm ⟨f q, hfW ⟨mem_range_self q, hq⟩⟩ = ⟨g ⟨q, hq⟩, hgT (mem_range_self _)⟩ :=
    Subtype.ext (Subtype.ext (by
      rw [Opens.coe_diffeomorphImageVal_symm_apply]; exact (hg ⟨q, hq⟩).symm))
  let β' : SmoothForm I T F k := ⟨β, hβ.mem_smoothBundleForms⟩
  have hdβ' : mextDerivₗ I k β' = SmoothForm.mpullback (Subtype.val : T → V) contMDiff_subtypeVal
      (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal θ) :=
    Subtype.ext (by rw [mextDerivₗ_apply, SmoothForm.coe_mpullback,
      SmoothForm.coe_mpullback]; exact hdβ)
  refine ⟨W, Opens.imageVal_le T, hfW, SmoothForm.mpullback e.symm e.symm.contMDiff β', ?_,
    fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback, hdβ',
      SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
    have hc : (Subtype.val ∘ Subtype.val ∘ e.symm : W → M) = Subtype.val :=
      funext (Opens.coe_diffeomorphImageVal_symm_apply T)
    simp only [hc]
  · rw [SmoothForm.coe_mpullback]
    exact mpullback_apply_eq_zero (by rw [he]; exact hβ0 ⟨q, hq⟩)
  · rw [SmoothForm.coe_mpullback]
    have h := hasFDerivWithinAt_inChartAt_mpullback_of_apply_eq_zero
      (e.symm.contMDiff.contMDiffAt.of_le (by simp)) (φ := β)
      (x := ⟨f q, hfW ⟨mem_range_self q, hq⟩⟩) (by rw [he]; exact hβ0 ⟨q, hq⟩) (by
        rw [he, I.range_eq_univ, hasFDerivWithinAt_univ]
        exact hβ1 ⟨q, hq⟩ (by rw [hηx, hg]; exact hθf q hq))
    rwa [I.range_eq_univ, hasFDerivWithinAt_univ] at h

open TopologicalSpace Filter Topology in
/-- **A relative primitive vanishing near a set where the forms agree.** Let `f : Q → M` be a
smooth embedding and let `η₀`, `η₁` be closed smooth `(k + 2)`-forms on `M` with
`f^* η₁ = f^* η₀`. Let `O ⊇ f(Q)` be open, `O₁` an open set on which `η₁ = η₀`, and `L ⊆ O₁`
closed. Then there are open sets `W` and `O'` with `f(Q) ⊆ W`, `L ⊆ O' ⊆ O₁ ∩ W` and
`W ⊆ O ∪ O'`, and a smooth `(k + 1)`-form `β` on `W` with `dβ = η₁|_W - η₀|_W`, such that `β`
vanishes at every point `f q` and at every point of `O'`. -/
theorem exists_smoothForm_relative_primitive_sub_eq_zero_of_eqOn
    (f : SmoothEmbedding J I ∞ Q M) {k : ℕ} {η₀ η₁ : SmoothForm I M F (k + 2)}
    (h₀ : η₀.IsClosed) (h₁ : η₁.IsClosed)
    (hf : SmoothForm.mpullback f f.contMDiff η₁ = SmoothForm.mpullback f f.contMDiff η₀)
    {O O₁ L : Set M} (hO : IsOpen O) (hfO : range f ⊆ O) (hO₁ : IsOpen O₁)
    (hη : ∀ x ∈ O₁, η₁.val x = η₀.val x) (hL : IsClosed L) (hLO₁ : L ⊆ O₁) :
    ∃ (W : Opens M) (O' : Set M), IsOpen O' ∧ L ⊆ O' ∧ O' ⊆ O₁ ∩ W ∧ (W : Set M) ⊆ O ∪ O' ∧
      ∃ (hfW : range f ⊆ W) (β : SmoothForm I W F (k + 1)),
        mextDeriv β.val =
          (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal η₁ -
            SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal η₀).val ∧
        (∀ q, β.val ⟨f q, hfW (mem_range_self q)⟩ = 0) ∧
        ∀ x : W, (x : M) ∈ O' → β.val x = 0 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- A relative primitive `β₀` of `η₁ - η₀` on a tube `W₀`.
  obtain ⟨W₀, hW₀O, hfW₀, β₀, hdβ₀, hβ₀f, -⟩ :=
    f.exists_smoothForm_relative_primitive_sub (F := F) h₀ h₁ hf hO hfO
  have hdβ₀x (x : W₀) : mextDeriv β₀.val x = η₁.val x - η₀.val x := by
    rw [hdβ₀, SmoothBundleForm.sub_apply, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
      mpullback_subtype_val_apply, mpullback_subtype_val_apply]
    -- The subtraction in the fibre of `W₀` at `x` and in that of `M` at `x` is the same.
    rfl
  -- On `W₀ ∩ O₁` the form `β₀` is closed, so it has a relative primitive `φ` there.
  let f₀ : SmoothEmbedding J I ∞ Q W₀ := f.codRestrict W₀ fun q ↦ hfW₀ (mem_range_self q)
  have hf₀ (q : Q) : ((f₀ q : W₀) : M) = f q := f.val_codRestrict_apply _ _ q
  let U : Set W₀ := Subtype.val ⁻¹' O₁
  obtain ⟨W₁', -, hfW₁', φ, hdφ, hφf, hφf'⟩ :=
    f₀.exists_smoothForm_relative_primitive_of_isOpen (θ := β₀)
      (hO₁.preimage continuous_subtypeVal) (U := U)
      (fun x hx ↦ by
        rw [hdβ₀x, hη x hx, sub_self]
        -- The zero of the fibre of `W₀` at `x` and that of `M` at `x` are the same.
        rfl)
      (fun q _ ↦ by
        rw [show f₀ q = ⟨f q, hfW₀ (mem_range_self q)⟩ from Subtype.ext (hf₀ q)]
        exact hβ₀f q)
  -- A cut-off `χ` equal to `1` near `L` and supported in `O₁`.
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    hO₁.isClosed_compl hL (disjoint_compl_left_iff_subset.mpr hLO₁)
  let O' : Set M := interior {x | χ x = 1}
  have hχO' (x : M) (hx : x ∈ O') : χ x = 1 := interior_subset hx
  have hO'χ : O' ⊆ tsupport χ := fun x hx ↦ subset_tsupport _ (by simp [hχO' x hx])
  have hχO₁ : tsupport χ ⊆ O₁ := fun x hx ↦ by
    by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 ((nhds_le_nhdsSet (show x ∈ O₁ᶜ from h)) hχ0) hx
  -- The open sets `W₁ ⊆ W₂ ⊆ W`.
  let W₁ : Opens M := Opens.imageVal W₁'
  have hW₁W₀ : (W₁ : Set M) ⊆ W₀ := Opens.imageVal_le W₁'
  let W₂ : Set M := (W₀ ∩ (tsupport χ)ᶜ) ∪ W₁
  have hW₂ : IsOpen W₂ := (W₀.isOpen.inter (isClosed_tsupport _).isOpen_compl).union W₁.isOpen
  have hW₂W₀ : W₂ ⊆ W₀ := union_subset inter_subset_left hW₁W₀
  have hfW₁ (q : Q) (hq : f q ∈ O₁) : f q ∈ W₁ := by
    have h := hfW₁' ⟨mem_range_self q, show ((f₀ q : W₀) : M) ∈ O₁ by rw [hf₀]; exact hq⟩
    exact Opens.mem_imageVal.2 ⟨hfW₀ (mem_range_self q), by
      rwa [show f₀ q = ⟨f q, hfW₀ (mem_range_self q)⟩ from Subtype.ext (hf₀ q)] at h⟩
  have hfW₂ : range f ⊆ W₂ := by
    rintro _ ⟨q, rfl⟩
    by_cases hq : f q ∈ tsupport χ
    · exact Or.inr (hfW₁ q (hχO₁ hq))
    · exact Or.inl ⟨hfW₀ (mem_range_self q), hq⟩
  let W : Opens M := ⟨W₂ ∪ O', hW₂.union isOpen_interior⟩
  -- The forms `b₀ = β₀` and `c = χ φ` on `M`, extended by zero.
  let b₀ : RoughForm I M F (k + 1) := RoughForm.extendByZeroOfOpens β₀.val
  let φ' : RoughForm I M F k :=
    RoughForm.extendByZeroOfOpens (RoughForm.extendByZeroOfOpens φ.val)
  let c : RoughForm I M F k := fun x ↦ χ x • φ' x
  have hb₀ (x : M) (hx : x ∈ W₀) : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (b₀ y)) x :=
    (contMDiffAt_mpullback_subtypeVal_iff (U := W₀) b₀ ⟨x, hx⟩).1 (by
      rw [RoughForm.mpullback_subtypeVal_extendByZeroOfOpens]; exact β₀.contMDiff _)
  have hφ' (x : M) (hx : x ∈ W₁) : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ' y)) x := by
    obtain ⟨hx₀, hx₁⟩ := Opens.mem_imageVal.1 hx
    refine (contMDiffAt_mpullback_subtypeVal_iff (U := W₀) φ' ⟨x, hx₀⟩).1 ?_
    rw [RoughForm.mpullback_subtypeVal_extendByZeroOfOpens]
    refine (contMDiffAt_mpullback_subtypeVal_iff (U := W₁') _ ⟨⟨x, hx₀⟩, hx₁⟩).1 ?_
    rw [RoughForm.mpullback_subtypeVal_extendByZeroOfOpens]
    exact φ.contMDiff _
  have hc : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (c y)) W₂ := by
    intro x hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases hx with ⟨-, hx⟩ | hx
    · refine ((IsSmoothForm.zero (I := I) (M := M) (F := F) (k := k) ∞).contMDiff x)
        |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp only [c, hy, Pi.zero_apply, zero_smul]
    · exact (χ.contMDiff.of_le (mod_cast le_top) x).smul_section (hφ' x hx)
  -- On `W₁` the form `φ'` is a primitive of `b₀`.
  have hdφ' (z : M) (hz : z ∈ W₁) : mextDeriv φ' z = b₀ z := by
    obtain ⟨hz₀, hz₁⟩ := Opens.mem_imageVal.1 hz
    have h : mextDeriv φ.val ⟨⟨z, hz₀⟩, hz₁⟩ = β₀.val ⟨z, hz₀⟩ := by
      rw [hdφ, SmoothForm.coe_mpullback, mpullback_subtype_val_apply]
    exact ((RoughForm.mextDeriv_extendByZeroOfOpens_coe (U := W₀) _ ⟨z, hz₀⟩).trans
      (RoughForm.mextDeriv_extendByZeroOfOpens_coe (U := W₁') _ ⟨⟨z, hz₀⟩, hz₁⟩)).trans
      (h.trans (RoughForm.extendByZeroOfOpens_apply_of_mem _ hz₀).symm)
  -- On `O' ∩ W₂ ⊆ W₁`, `χ = 1`, so `dc = dφ' = b₀`; `B = b₀ - dc` glued with `0` on `O'`.
  have hcb (z : M) (hz : z ∈ W₂ ∩ O') : mextDeriv c z = b₀ z := by
    have hz₁ : z ∈ W₁ := hz.1.resolve_left fun h ↦ h.2 (hO'χ hz.2)
    refine (mextDeriv_congr_of_eventuallyEq ?_).trans (hdφ' z hz₁)
    filter_upwards [isOpen_interior.mem_nhds hz.2] with y hy
    simp only [c, hχO' y hy, one_smul]
  obtain ⟨B, hB, hBO', hBW⟩ := RoughForm.exists_eq_sub_mextDeriv_and_eq_zero
    (θ := η₁.val - η₀.val) hW₂ isOpen_interior (fun x hx ↦ hb₀ x (hW₂W₀ hx)) hc hcb
    (fun x hx ↦ (RoughForm.mextDeriv_extendByZeroOfOpens_coe (U := W₀) _ ⟨x, hW₂W₀ hx⟩).trans
      (hdβ₀x _))
    (fun x hx ↦ by rw [Pi.sub_apply, hη x (hχO₁ (hO'χ hx)), sub_self])
  -- `dc` vanishes at the points `f q`.
  have hdcf (q : Q) : mextDeriv c (f q) = 0 := by
    by_cases hq : f q ∈ tsupport χ
    · have hqU : f₀ q ∈ U := show ((f₀ q : W₀) : M) ∈ O₁ by rw [hf₀]; exact hχO₁ hq
      have hc' : c = RoughForm.extendByZeroOfOpens (RoughForm.extendByZeroOfOpens
          (fun y : W₁' ↦ χ ((y : W₀) : M) • φ.val y)) := by
        rw [RoughForm.extendByZeroOfOpens_fun_smul (fun y : W₀ ↦ χ (y : M)),
          RoughForm.extendByZeroOfOpens_fun_smul]
      have h0 : mextDeriv (fun y : W₁' ↦ χ ((y : W₀) : M) • φ.val y)
          ⟨f₀ q, hfW₁' ⟨mem_range_self q, hqU⟩⟩ = 0 :=
        mextDeriv_fun_smul_apply_eq_zero (hφf q hqU) (hφf' q hqU).hasFDerivWithinAt
          ((χ.contMDiff.mdifferentiable (by simp)).comp
            (mdifferentiable_subtypeVal.comp mdifferentiable_subtypeVal) _)
      have h := (RoughForm.mextDeriv_extendByZeroOfOpens_coe (U := W₀)
        (RoughForm.extendByZeroOfOpens (fun y : W₁' ↦ χ ((y : W₀) : M) • φ.val y)) (f₀ q)).trans
        ((RoughForm.mextDeriv_extendByZeroOfOpens_coe (U := W₁') _
          ⟨f₀ q, hfW₁' ⟨mem_range_self q, hqU⟩⟩).trans h0)
      rw [hc', ← hf₀]
      exact h
    · exact mextDeriv_apply_eq_zero_of_eventuallyEq_zero (by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hq] with y hy
        simp only [c, hy, Pi.zero_apply, zero_smul])
  -- `β` is the restriction of `B` to `W`.
  obtain ⟨β, hβ⟩ : ∃ β : SmoothForm I W F (k + 1),
      β.val = mpullback I I (Subtype.val : W → M) B :=
    ⟨⟨_, (isSmoothForm_mpullback_subtypeVal_of_contMDiffOn
      fun x hx ↦ (hBW x hx).1.contMDiffWithinAt).mem_smoothBundleForms⟩, rfl⟩
  refine ⟨W, O', isOpen_interior, subset_interior_iff_mem_nhdsSet.2 hχ1,
    fun x hx ↦ ⟨hχO₁ (hO'χ hx), Or.inr hx⟩,
    fun x hx ↦ hx.elim (fun h ↦ Or.inl (hW₀O (hW₂W₀ h))) Or.inr,
    fun x hx ↦ Or.inl (hfW₂ hx), β, ?_, fun q ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hβ, ← mpullback_subtypeVal_mextDeriv]
    funext x
    rw [mpullback_subtype_val_apply, (hBW x x.property).2, Pi.sub_apply, SmoothBundleForm.sub_apply,
      SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, mpullback_subtype_val_apply,
      mpullback_subtype_val_apply]
    -- The subtraction in the fibre of `W` at `x` and in that of `M` at `x` is the same.
    rfl
  · rw [hβ, mpullback_subtype_val_apply, hB (f q) (hfW₂ (mem_range_self q)), hdcf q, sub_zero]
    exact (RoughForm.extendByZeroOfOpens_apply_of_mem _ _).trans (hβ₀f q)
  · rw [hβ, mpullback_subtype_val_apply]
    exact hBO' x hx

/-- **Primitives with prescribed pullback, given a smooth retraction.** Let `f : Q → M` be a
smooth embedding with a smooth left inverse `ρ : M → Q`, `θ` a closed smooth `(k + 1)`-form on `M`
and `β` a smooth `k`-form on `Q` with `dβ = f^* θ`. Then on some open neighbourhood `W` of the
image of `f`, `θ` has a smooth primitive `ξ` whose pullback along `f` is `β`. -/
theorem exists_mextDerivₗ_eq_and_mpullback_eq_of_leftInverse (f : SmoothEmbedding J I ∞ Q M)
    {ρ : M → Q} (hρ : ContMDiff I J ∞ ρ) (hρf : ρ ∘ f = _root_.id) {k : ℕ}
    {θ : SmoothForm I M F (k + 1)} (hθ : θ.IsClosed) {β : SmoothForm J Q F k}
    (hβ : mextDerivₗ J k β = SmoothForm.mpullback f f.contMDiff θ) :
    ∃ W : TopologicalSpace.Opens M, ∃ hfW : ∀ x, f x ∈ W, ∃ ξ : SmoothForm I W F k,
      mextDerivₗ I k ξ = SmoothForm.mpullback Subtype.val contMDiff_subtypeVal θ ∧
      SmoothForm.mpullback (f.codRestrict W hfW) (f.codRestrict W hfW).contMDiff ξ = β := by
  let βM := SmoothForm.mpullback ρ hρ β
  have hfβM : SmoothForm.mpullback f f.contMDiff βM = β := by
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_eq_self_of_eq_id _ hρf]
  -- The closed forms `θ` and `d(ρ^* β)` have the same pullback `dβ` along `f`, so on a tube `W`
  -- their difference has a primitive `μ` vanishing along `f`.
  obtain ⟨W, -, hfW, μ, hdμ, hμ0, -⟩ := f.exists_smoothForm_relative_primitive_sub
    (SmoothForm.isClosed_mextDerivₗ βM) hθ
    (by rw [← SmoothForm.mextDerivₗ_mpullback, hfβM, hβ]) isOpen_univ (subset_univ _)
  have hval : ContMDiff I I ∞ (Subtype.val : W → M) := contMDiff_subtypeVal
  have hf' : ∀ x, f x ∈ W := fun x ↦ hfW (mem_range_self x)
  -- The primitive is `ρ^* β + μ`.
  refine ⟨W, hf', SmoothForm.mpullback Subtype.val hval βM + μ, ?_, ?_⟩
  · rw [map_add, SmoothForm.mextDerivₗ_mpullback,
      show mextDerivₗ I k μ = _ from Subtype.ext ((mextDerivₗ_apply ..).trans hdμ),
      add_sub_cancel]
  · rw [map_add, SmoothForm.mpullback_mpullback]
    simp only [f.val_comp_codRestrict W hf']
    rw [hfβM, add_eq_left]
    refine (SmoothForm.mpullback_eq_iff _).2 (funext fun x ↦ mpullback_apply_eq_zero ?_)
    rw [show f.codRestrict W hf' x = ⟨f x, hf' x⟩ from Subtype.ext (f.val_codRestrict_apply ..),
      hμ0]

/-- **Primitives with prescribed pullback near an embedded submanifold.** Let `f : Q → M` be a
smooth embedding, `θ` a closed smooth `(k + 1)`-form on `M` and `β` a smooth `k`-form on `Q` with
`dβ = f^* θ`. Then there are an open neighbourhood `U` of the image of `f` and a `k`-form `γ` on
`M`, smooth at every point of `U`, with `dγ = θ` on `U` and `f^* γ = β`. -/
theorem exists_mextDeriv_eq_and_mpullback_eq (f : SmoothEmbedding J I ∞ Q M) {k : ℕ}
    {θ : SmoothForm I M F (k + 1)} (hθ : θ.IsClosed) {β : SmoothForm J Q F k}
    (hβ : mextDerivₗ J k β = SmoothForm.mpullback f f.contMDiff θ) :
    ∃ U : Set M, IsOpen U ∧ range f ⊆ U ∧ ∃ γ : RoughForm I M F k,
      (∀ x ∈ U, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (γ y)) x) ∧
      (∀ x ∈ U, mextDeriv γ x = θ.val x) ∧ mpullback J I f γ = β.val := by
  rcases isEmpty_or_nonempty Q with hM | hM
  · exact ⟨∅, isOpen_empty, by simp [range_eq_empty], 0, by simp, by simp,
      funext fun x ↦ isEmptyElim x⟩
  obtain ⟨W, hW, hfW, -, r, hr, hrf⟩ := f.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  -- On the open submanifold `T = W`, the map `r` is a smooth retraction.
  let T : TopologicalSpace.Opens M := ⟨W, hW⟩
  have hval : ContMDiff I I ∞ (Subtype.val : T → M) := contMDiff_subtypeVal
  have hρ : ContMDiff I J ∞ (fun y : T ↦ r y) := contMDiff_subtype_iff.2 hr
  have hfT : ∀ x, f x ∈ T := fun x ↦ hfW (mem_range_self x)
  let j := f.codRestrict T hfT
  have hvj : Subtype.val ∘ j = f := f.val_comp_codRestrict T hfT
  obtain ⟨W', hjW', ξ, hdξ, hjξ⟩ := j.exists_mextDerivₗ_eq_and_mpullback_eq_of_leftInverse hρ
    (funext fun x ↦ (congrArg r (f.val_codRestrict_apply T hfT x)).trans (hrf x))
    (hθ.mpullback _ hval) (by rw [hβ, SmoothForm.mpullback_mpullback]; simp only [hvj])
  -- Extend `ξ` from `W'` to `T`, then to `M`; both extensions are smooth at the points of `W'`.
  obtain ⟨γ', hγ'⟩ := mpullback_subtypeVal_surjective W' ξ.val
  obtain ⟨γ, hγ⟩ := mpullback_subtypeVal_surjective T γ'
  have hγs (w : W') :
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (γ' y)) (w : T) ∧
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (γ y)) ((w : T) : M) := by
    have h₁ := (contMDiffAt_mpullback_subtypeVal_iff γ' w).1 (hγ' ▸ ξ.contMDiff w)
    exact ⟨h₁, (contMDiffAt_mpullback_subtypeVal_iff γ (w : T)).1 (hγ ▸ h₁)⟩
  refine ⟨TopologicalSpace.Opens.imageVal W',
    (TopologicalSpace.Opens.imageVal W').isOpen, ?_⟩
  rw [TopologicalSpace.Opens.coe_imageVal]
  refine ⟨fun _ ⟨x, hx⟩ ↦ ⟨j x, hjW' x, hx ▸ congrFun hvj x⟩, γ,
    fun _ ⟨t, ht, h⟩ ↦ h ▸ (hγs ⟨t, ht⟩).2, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have e := congrFun (mpullback_subtypeVal_mextDeriv (U := W') γ') ⟨t, ht⟩
    rw [hγ', ← mextDerivₗ_apply, hdξ, SmoothForm.coe_mpullback, mpullback_subtype_val_apply,
      SmoothForm.coe_mpullback, mpullback_subtype_val_apply, mpullback_subtype_val_apply] at e
    rw [← e, ← hγ, ← mpullback_subtypeVal_mextDeriv, mpullback_subtype_val_apply]
  · let j' := j.codRestrict W' hjW'
    have hf' : f = (Subtype.val ∘ Subtype.val) ∘ j' := by
      rw [Function.comp_assoc, j.val_comp_codRestrict W' hjW', hvj]
    rw [hf', mpullback_comp (j'.contMDiff.mdifferentiable (by simp))
      (mdifferentiable_subtypeVal.comp
        mdifferentiable_subtypeVal),
      mpullback_comp mdifferentiable_subtypeVal
        mdifferentiable_subtypeVal, hγ, hγ',
      ← SmoothForm.coe_mpullback _ j'.contMDiff, hjξ]


end SmoothEmbedding

end TauCeti

end
