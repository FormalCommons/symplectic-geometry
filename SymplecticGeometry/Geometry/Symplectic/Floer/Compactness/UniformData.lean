/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold

/-!
# Floer data over a parameter, regular and uniformly tame over a window

The compactness theorems for solutions of the Floer equation whose data `J_p`, `K_{s,p}`,
`K_{t,p}` depend on a parameter `p` all ask the same of the data: they are `C²` near the window,
and over a window `C × D` of parameters and domain points the structures are tamed by `ω`, tame
uniformly when measured through a map `e : M → F` (such as the Whitney embedding), and the
Hamiltonian vector fields are bounded through `e`. This file bundles these conditions into the
structure `TauCeti.SmoothTwoForm.IsNondegenerate.IsUniformFloerData`, so that those theorems take
one hypothesis. The windows themselves, compact or a neighbourhood of a point, stay separate
hypotheses of the theorems that use them.

## Main definitions and results

* `IsNondegenerate.IsUniformFloerData hω e J Ks Kt W C D c B`: the data are jointly `C²` in the
  parameter, the domain point and the chart coordinate on the open set `W ⊇ C × D`, and over
  `C × D` the structures are tamed by `ω`, with `c ‖d e v‖² ≤ ω(v, J v)` and the pushforwards
  `d e (X_{K_s})`, `d e (X_{K_t})` at most `B`.
* `IsNondegenerate.IsUniformFloerData.mono`: the conditions pass to smaller windows.
* `IsNondegenerate.isUniformFloerData_const`: data that do not depend on the parameter satisfy
  the conditions over every window of parameters, whenever they satisfy the hypotheses of Tau
  Ceti's compactness theorems for fixed data over all of `M`, such as
  `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_mapsTo`,
  in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 8.1 (inhomogeneous equations).
-/

public section

open Function Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ω : SmoothTwoForm I M}

namespace IsNondegenerate

/-- **Floer data over a parameter, regular and uniformly tame over a window.** The structures
`J_p(z, ·)` and the Hamiltonian vector fields of `K_{s,p}(z)` and `K_{t,p}(z)`, read in the chart
at every point, are jointly `C²` on `W × (extChartAt I α).target` for an open set
`W ⊆ P × (ℝ × ℝ)` containing `C × D`; and for `p ∈ C` and `z ∈ D` the structure `J_p(z, x)` is
tamed by `ω` at every `x`, with `c ‖d e v‖² ≤ ω(v, J_p(z, x) v)` for a constant `c > 0`, and the
pushforwards `d e (X_{K_{s,p}(z)})`, `d e (X_{K_{t,p}(z)})` have norm at most `B`. -/
structure IsUniformFloerData (hω : ω.IsNondegenerate) (e : M → F)
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (Ks Kt : P → ℝ × ℝ → M → ℝ) (W : Set (P × (ℝ × ℝ))) (C : Set P) (D : Set (ℝ × ℝ))
    (c B : ℝ) : Prop where
  /-- The set on which the data are `C²` is open. -/
  isOpen : IsOpen W
  /-- The window lies in the set on which the data are `C²`. -/
  prod_subset : C ×ˢ D ⊆ W
  /-- The structures, read in the chart at every point, are `C²` on `W`. -/
  contDiffOn_almostComplex : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
    (W ×ˢ (extChartAt I α).target)
  /-- The Hamiltonian vector fields of `K_s`, read in the chart at every point, are `C²` on
  `W`. -/
  contDiffOn_hamiltonianVectorField_s : ∀ α,
    ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target)
  /-- The Hamiltonian vector fields of `K_t`, read in the chart at every point, are `C²` on
  `W`. -/
  contDiffOn_hamiltonianVectorField_t : ∀ α,
    ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target)
  /-- The structures are tamed by `ω` over the window. -/
  tames : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)
  /-- The constant of uniform tameness is positive. -/
  pos : 0 < c
  /-- The structures are uniformly tame through `e` over the window. -/
  mul_norm_sq_le : ∀ p ∈ C, ∀ z ∈ D, ∀ x v,
    c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v)
  /-- The pushforwards by `e` of the Hamiltonian vector fields of `K_s` are bounded by `B` over
  the window. -/
  norm_le_s : ∀ p ∈ C, ∀ z ∈ D, ∀ x,
    ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B
  /-- The pushforwards by `e` of the Hamiltonian vector fields of `K_t` are bounded by `B` over
  the window. -/
  norm_le_t : ∀ p ∈ C, ∀ z ∈ D, ∀ x,
    ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B

variable {hω : ω.IsNondegenerate} {e : M → F}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} {C C' : Set P} {D D' : Set (ℝ × ℝ)}
  {c B : ℝ}

/-- The conditions on the data over a window hold over every smaller window. -/
theorem IsUniformFloerData.mono (h : hω.IsUniformFloerData e J Ks Kt W C D c B) (hC : C' ⊆ C)
    (hD : D' ⊆ D) : hω.IsUniformFloerData e J Ks Kt W C' D' c B where
  isOpen := h.isOpen
  prod_subset := (prod_mono hC hD).trans h.prod_subset
  contDiffOn_almostComplex := h.contDiffOn_almostComplex
  contDiffOn_hamiltonianVectorField_s := h.contDiffOn_hamiltonianVectorField_s
  contDiffOn_hamiltonianVectorField_t := h.contDiffOn_hamiltonianVectorField_t
  tames p hp z hz := h.tames p (hC hp) z (hD hz)
  pos := h.pos
  mul_norm_sq_le p hp z hz := h.mul_norm_sq_le p (hC hp) z (hD hz)
  norm_le_s p hp z hz := h.norm_le_s p (hC hp) z (hD hz)
  norm_le_t p hp z hz := h.norm_le_t p (hC hp) z (hD hz)

/-- **Data that do not depend on the parameter.** Let `J`, `K_s`, `K_t` be Floer data on the
domain, `C²` in the domain point and the chart coordinate on an open set `U ⊇ D`, with `J` tamed
by `ω` over `D`, `c ‖d e v‖² ≤ ω(v, J v)` for some `c > 0`, and the pushforwards
`d e (X_{K_s})`, `d e (X_{K_t})` at most `B` over `D`: the conditions on the data in Tau Ceti's
compactness theorems for fixed data, with the compact set `K = univ` of `M`. Then the same data,
taken as constant in a parameter, satisfy `IsUniformFloerData` on `univ ×ˢ U` over `C × D`, for
every window `C` of parameters. -/
theorem isUniformFloerData_const
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Ks Kt : ℝ × ℝ → M → ℝ}
    {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α,
      ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks) (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α,
      ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt) (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) (C : Set P) :
    hω.IsUniformFloerData e (fun _ ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) (univ ×ˢ U) C D c B where
  isOpen := isOpen_univ.prod hU
  prod_subset := prod_mono (subset_univ C) hDU
  contDiffOn_almostComplex α :=
    Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ hq ↦ ⟨hq.1.2, hq.2⟩
  contDiffOn_hamiltonianVectorField_s α :=
    contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α)
      fun _ (hq : _ ∈ (univ ×ˢ U) ×ˢ _) ↦ ⟨hq.1.2, hq.2⟩
  contDiffOn_hamiltonianVectorField_t α :=
    contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α)
      fun _ (hq : _ ∈ (univ ×ˢ U) ×ˢ _) ↦ ⟨hq.1.2, hq.2⟩
  tames _ _ z hz := hJt z hz
  pos := hc
  mul_norm_sq_le _ _ z hz := hJc z hz
  norm_le_s _ _ z hz := hBs z hz
  norm_le_t _ _ z hz := hBt z hz

end IsNondegenerate

end TauCeti.SmoothTwoForm

end
