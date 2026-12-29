/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.LinearAlgebra.Complex.LinearPart
import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Trivialization
import SymplecticGeometry.Topology.FiberBundle.Basic
import SymplecticGeometry.Topology.VectorBundle.Coordinates
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization.Smul

/-!
# The derivative of a family of sections along a family of maps from a nodal curve

To differentiate `∂bar_J` along a family of maps `u t`, one differentiates a family of sections
`s t z : T_z C →L[ℝ] T_{u t z} M` at `t = 0`, whose target fibre moves with `t`. At a zero,
`s 0 z = 0`, the derivative is defined without a connection. Here
`SymplecticGeometry.StableMap.sectionDeriv u s z` is Tau Ceti's
`TauCeti.sectionLinearization` of `t ↦ s t z`, a section along `t ↦ u t z` of Mathlib's bundle
of continuous linear maps from the trivial bundle with fibre `ℂ` to the tangent bundle, taken on
the unit tangent vector of `ℝ` at `0`. Its properties:

* `SymplecticGeometry.StableMap.sectionDeriv_eq_inverse_comp_deriv`: at a zero, it is the
  derivative at `0` of the reading `SymplecticGeometry.StableMap.sectionInChart y u s z` of the
  family in the extended chart of `M` at any `y`, followed by the inverse of the derivative of
  that chart at `u 0 z`; so it does not depend on the chart. This is Tau Ceti's
  `TauCeti.sectionLinearization_eq_symmL_comp`, read through the trivialization at `y`.
  In the chart at `u 0 z` itself, `SymplecticGeometry.StableMap.sectionDeriv_eq_deriv_self`
  holds without the zero; along a constant family of maps it is the plain derivative of the
  sections (`SymplecticGeometry.StableMap.sectionDeriv_const`);
* `SymplecticGeometry.StableMap.sectionDeriv_add`, `SymplecticGeometry.StableMap.sectionDeriv_smul`
  and `SymplecticGeometry.StableMap.sectionDeriv_zero`, with the finite sums of
  `SymplecticGeometry.StableMap.sectionDeriv_sum`: it is real-linear in the family, by the
  linearity of the linearization of a section of any vector bundle
  (`TauCeti.sectionLinearization_add`, `TauCeti.sectionLinearization_smul`, from
  `SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization`), since the reading of
  the family in a chart is its fibre coordinate in the preferred trivialization
  (`SymplecticGeometry.StableMap.trivializationAt_snd_eventuallyEq_sectionInChart`). The reading
  itself is linear in the family at each time, as the continuous linear map
  `SymplecticGeometry.StableMap.sectionInChartL` applied to `s t z`, which on any map `L` and
  vector `v` gives the chart derivative of `L v`
  (`SymplecticGeometry.StableMap.sectionInChartL_apply_apply`);
* `SymplecticGeometry.StableMap.sectionDeriv_congr_of_eventuallyEq`: it depends only on the
  germ of the family at `t = 0`;
* `SymplecticGeometry.StableMap.isComplexAntilinear_sectionDeriv`: at a zero, if the `s t z` are
  antilinear for `J (u t z)`, then so is the derivative, for `J (u 0 z)`: the derivative of the
  factor `J (u t z)` drops out, by Tau Ceti's zero-value product rule
  `TauCeti.mvfderiv_eq_comp_of_eventuallyEq_clm_apply`.

This is the vertical differential of McDuff and Salamon, Appendix A.3, whose independence of the
trivialization at a zero is Tau Ceti's `TauCeti.sectionLinearization_eq_symmL_comp`.


## Through a moving parameter

* `SymplecticGeometry.StableMap.sectionDeriv_eq_sectionDeriv_add_mfderiv`: for a family of the
  form `s t z = G (y t) (u t z)`, with `y t` a point of a manifold `P` moving differentiably and
  `G` differentiable in the trivialization of the tangent bundle at `u 0 z`, the derivative of
  `s` is that of the family with the parameter frozen at `y 0`, plus the derivative of
  `p ↦ G p (u 0 z)` on the velocity of `y`. Both sides are read in the chart at `u 0 z`
  (`SymplecticGeometry.StableMap.sectionDeriv_eq_deriv_self`), where this is the chain rule
  through `t ↦ (y t, u t z)`, split into partial derivatives
  (`MDifferentiableAt.hasMFDerivAt_comp_prodMk`). It serves to differentiate a perturbation term
  along an unfolding, which also moves the parameter on which the term depends, such as the
  positions of marks. Its first step,
  `SymplecticGeometry.StableMap.sectionInChart_eventuallyEq_continuousLinearMapAt_comp`, reads
  such a family in the chart at `u 0 z` as `G` followed by the trivialization at `u 0 z`, and
  `SymplecticGeometry.StableMap.differentiableAt_sectionInChart_of_eventuallyEq` deduces that this
  reading is differentiable at `0`. It specializes
  `SymplecticGeometry.StableMap.sectionInChart_eventuallyEq_continuousLinearMapAt_comp_self`,
  which reads any family in that chart through the trivialization at `u 0 z`.
* `SymplecticGeometry.StableMap.sectionDeriv_eq_sectionDeriv_add_smul_mfderiv_comp`: for the
  antilinear part `s t z = ½ (L t z + Jp (y t) (u t z) ∘ L t z ∘ j)` of a family `L` for a
  structure `Jp p` that moves with a parameter `p = y t`, the derivative of `s` is that of the
  same family with the structure frozen at `Jp (y 0)`, plus `½ J̇ ∘ L 0 z ∘ j`, where `J̇` is the
  derivative of `p ↦ Jp p (u 0 z)` on the velocity of `y`. In the chart at `u 0 z` the two
  families differ by `½` of the difference of the two structures, which vanishes at `t = 0`,
  composed with `L` and `j`, so Tau Ceti's zero-value product rule
  `HasFDerivWithinAt.clm_apply_of_eq_zero` leaves only the derivative of that difference, a
  partial derivative by `MDifferentiableAt.hasMFDerivAt_comp_prodMk_sub`. When `Jp p` squares to
  `-1`, `J̇` anticommutes with `Jp (y 0)` (`HasMFDerivAt.apply_mul_eq_neg_mul_apply`).

## Antilinear parts of terms that vanish

* `SymplecticGeometry.StableMap.hasDerivAt_sectionInChart_sum_complexAntilinearPart`: for a
  family `J t w` of endomorphisms of the tangent spaces of `M` along `u t w`, continuous at `0`
  in tangent coordinates at `z`, and finitely many families of terms whose readings at `z` in the
  trivialization at `u 0 z` vanish at `0`, the chart reading at `u 0 z` of the sum of the
  antilinear parts `½ (L + J t w ∘ L ∘ j w)` of the terms has at `0` the derivative given by the
  antilinear parts, for `J 0 z`, of their derivatives: the motion of `J` does not enter. The
  trivialization carries `J t z` to its expression in tangent coordinates
  (`ContinuousLinearMap.inCoordinates_apply_trivializationAt`), and the antilinear part becomes
  an operator continuous at `0` (`TauCeti.complexAntilinearPartContinuousLinearMap`) applied to
  a sum that vanishes at `0` (`HasFDerivWithinAt.clm_apply_of_eq_zero`). It is the sphere
  counterpart of `SymplecticGeometry.hasDerivAt_trivializationAt_sum_apply_add_apply`, and
  serves for the extra terms that a thickened operator ([Pardon2016], §10 and Appendix C) adds to
  the Cauchy–Riemann section on the spheres of a Floer trajectory.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix A.3.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C, for the thickened operator.
-/

public section

open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticGeometry

namespace StableMap

open TauCeti TauCeti.Manifold

section SectionDeriv

open Bundle

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I 1 M]
  {ι : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]

/-- A family `s t z : T_z C →L[ℝ] T_{u t z} M` of maps along a family `u t` of maps from the
normalization, read in the extended chart of `M` at `y`: at `t`, the map `s t z` followed by the
derivative of that chart at `u t z`, a map `ℂ →L[ℝ] E'` whose type no longer depends on `t`. -/
def sectionInChart (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) (t : ℝ) :
    ℂ →L[ℝ] E' :=
  (mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u t z)).comp (s t z)

omit [IsManifold I 1 M] in
/-- The definition of the reading of a family of sections in a chart. -/
theorem sectionInChart_def (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) (t : ℝ) :
    sectionInChart y u s z t = (mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u t z)).comp (s t z) :=
  (rfl)

omit [IsManifold I 1 M] in
/-- The chart reading of a family of sections on a vector: the image of `s t z v` under the
derivative of the extended chart at `y`. -/
theorem sectionInChart_apply (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) (t : ℝ)
    (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    sectionInChart y u s z t v = mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u t z) (s t z v) :=
  (rfl)

/-- The chart reading of a family of sections at the point `z` and the time `t`, as a continuous
linear map of the section: a map `T_z C →L[ℝ] T_{u t z} M` followed by the derivative at `u t z`
of the extended chart of `M` at `y`. Applied to `s t z`, it is `sectionInChart y u s z t`
(`StableMap.sectionInChartL_apply`). -/
def sectionInChartL (y : M) (u : ℝ → (Σ i, C i) → M) (z : Σ i, C i) (t : ℝ) :
    (TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) →L[ℝ] ℂ →L[ℝ] E' :=
  ContinuousLinearMap.compL ℝ ℂ E' E' (mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u t z))

omit [IsManifold I 1 M] in
theorem sectionInChartL_def (y : M) (u : ℝ → (Σ i, C i) → M) (z : Σ i, C i) (t : ℝ) :
    sectionInChartL (I := I) y u z t =
      ContinuousLinearMap.compL ℝ ℂ E' E' (mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u t z)) :=
  (rfl)

omit [IsManifold I 1 M] in
/-- The bundled chart reading applied to `s t z` is the chart reading of the family `s`. -/
@[simp]
theorem sectionInChartL_apply (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) (t : ℝ) :
    sectionInChartL y u z t (s t z) = sectionInChart y u s z t :=
  (rfl)

omit [IsManifold I 1 M] in
/-- The bundled chart reading of a map `L : T_z C →L[ℝ] T_{u t z} M`, on a vector `v`, is the image
of `L v` under the derivative at `u t z` of the extended chart at `y`. -/
@[simp]
theorem sectionInChartL_apply_apply (y : M) (u : ℝ → (Σ i, C i) → M) (z : Σ i, C i) (t : ℝ)
    (L : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    sectionInChartL y u z t L v = mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u t z) (L v) :=
  (rfl)

omit [IsManifold I 1 M] in
/-- The chart reading of a sum of families is the sum of their chart readings. -/
theorem sectionInChart_add (y : M) (u : ℝ → (Σ i, C i) → M)
    (s s' : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) :
    sectionInChart y u (fun t z ↦ s t z + s' t z) z =
      fun t ↦ sectionInChart y u s z t + sectionInChart y u s' z t :=
  funext fun t ↦ map_add (sectionInChartL y u z t) (s t z) (s' t z)

omit [IsManifold I 1 M] in
/-- The chart reading of a real multiple of a family is that multiple of its chart reading. -/
theorem sectionInChart_smul (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (c : ℝ) (z : Σ i, C i) :
    sectionInChart y u (fun t z ↦ c • s t z) z = fun t ↦ c • sectionInChart y u s z t :=
  funext fun t ↦ map_smul (sectionInChartL y u z t) c (s t z)

omit [IsManifold I 1 M] in
/-- The chart reading of a finite sum of families is the sum of their chart readings. -/
theorem sectionInChart_sum {κ : Type*} (S : Finset κ) (y : M) (u : ℝ → (Σ i, C i) → M)
    (s : κ → ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) :
    sectionInChart y u (fun t z ↦ ∑ k ∈ S, s k t z) z =
      fun t ↦ ∑ k ∈ S, sectionInChart y u (s k) z t :=
  funext fun t ↦ map_sum (sectionInChartL y u z t) (fun k ↦ s k t z) S

/-- The **derivative at `t = 0` of a family of sections** `s t z : T_z C →L[ℝ] T_{u t z} M` over
the normalization, at the point `z`: a map `T_z C →L[ℝ] T_{u 0 z} M`. It is Tau Ceti's
linearization of `t ↦ s t z`, as a section along `t ↦ u t z` of the bundle of continuous linear
maps from the trivial bundle with fibre `ℂ` to the tangent bundle of `M`, on the unit tangent
vector of `ℝ` at `0`. At a zero, `s 0 z = 0`, it does not depend on the chart in which it is
computed (`sectionDeriv_eq_inverse_comp_deriv`). -/
def sectionDeriv (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) :
    TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z) :=
  sectionLinearization 𝓘(ℝ) (F := ℂ →L[ℝ] E')
    (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y) (fun t ↦ u t z) (fun t ↦ s t z) 0 (1 : ℝ)

/-- The definition of the derivative of a family of sections. -/
theorem sectionDeriv_def (u : ℝ → (Σ i, C i) → M)
    (s : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)) (z : Σ i, C i) :
    sectionDeriv u s z = sectionLinearization 𝓘(ℝ) (F := ℂ →L[ℝ] E')
      (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y) (fun t ↦ u t z) (fun t ↦ s t z) 0
        (1 : ℝ) :=
  (rfl)

variable {u : ℝ → (Σ i, C i) → M}
  {s s' : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)} {z : Σ i, C i}

/-- **The derivative of a family of sections depends only on its germ at `t = 0`**: two families
along the same family of maps that agree at `z` for `t` near `0` have the same derivative at `z`.
No continuity or differentiability is needed. -/
theorem sectionDeriv_congr_of_eventuallyEq (h : ∀ᶠ t in 𝓝 0, s t z = s' t z) :
    sectionDeriv u s z = sectionDeriv u s' z := by
  rw [sectionDeriv_def, sectionDeriv_def, sectionLinearization_congr (I := 𝓘(ℝ, ℝ))
    (F := ℂ →L[ℝ] E') (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y) h]

/-- Near `t = 0`, the fibre coordinate of `t ↦ s t z` in the preferred trivialization at `y` of
the bundle of continuous linear maps from the trivial bundle with fibre `ℂ` to the tangent bundle
is the reading of the family in the extended chart of `M` at `y`, for a family along a family of
maps continuous at `0` with `u 0 z` in the chart at `y`. -/
theorem trivializationAt_snd_eventuallyEq_sectionInChart (y : M)
    (hy : u 0 z ∈ (chartAt H' y).source) (hu : ContinuousAt (fun t ↦ u t z) 0) :
    (fun t ↦ (trivializationAt (ℂ →L[ℝ] E') (fun x ↦ Trivial M ℂ x →L[ℝ] TangentSpace I x) y
      ⟨u t z, s t z⟩).2) =ᶠ[nhds 0] sectionInChart y u s z := by
  filter_upwards [hu.preimage_mem_nhds ((chartAt H' y).open_source.mem_nhds hy)] with t ht
  exact TangentBundle.trivializationAt_hom_trivial_snd (F := ℂ) y ht (s t z)

/-- **The derivative of a family of sections in a chart.** At a zero, `s 0 z = 0`, of a family
along a family of maps continuous at `0`, if the reading of the family in the extended chart of
`M` at `y` is differentiable at `0`, the derivative of the family is the derivative of that
reading at `0`, followed by the inverse of the derivative of the chart at `u 0 z`, for every `y`
whose chart contains `u 0 z`. In particular it does not depend on `y`. -/
theorem sectionDeriv_eq_inverse_comp_deriv (y : M) (hy : u 0 z ∈ (chartAt H' y).source)
    (hu : ContinuousAt (fun t ↦ u t z) 0) (hs : DifferentiableAt ℝ (sectionInChart y u s z) 0)
    (h0 : s 0 z = 0) :
    sectionDeriv u s z = (mfderiv I 𝓘(ℝ, E') (extChartAt I y) (u 0 z)).inverse.comp
      (deriv (sectionInChart y u s z) 0 :) := by
  set e := trivializationAt (ℂ →L[ℝ] E') (fun x ↦ Trivial M ℂ x →L[ℝ] TangentSpace I x) y
  have he : u 0 z ∈ e.baseSet := by simpa [e] using hy
  have hev : (fun t ↦ (e ⟨u t z, s t z⟩).2) =ᶠ[nhds 0] sectionInChart y u s z :=
    trivializationAt_snd_eventuallyEq_sectionInChart y hy hu
  rw [sectionDeriv_def, sectionLinearization_eq_symmL_comp hu he
    (hs.mdifferentiableAt.congr_of_eventuallyEq hev) h0, hev.mvfderiv_eq]
  exact (congrArg (e.symmL ℝ (u 0 z)) (mvfderiv_apply_one_eq_deriv _ _)).trans
    (TangentBundle.symmL_trivializationAt_hom_trivial_apply y hy _)

/-- In the extended chart of `M` at `u 0 z`, whose derivative at `u 0 z` is the identity, the
derivative of a family of sections along a family of maps continuous at `0` is the derivative at
`0` of the reading of the family in that chart, both read as maps `ℂ →L[ℝ] E'`. This needs
neither a zero nor differentiability: it is the definition, read in this chart. -/
theorem sectionDeriv_eq_deriv_self (hu : ContinuousAt (fun t ↦ u t z) 0) :
    sectionDeriv u s z = (deriv (sectionInChart (u 0 z) u s z) 0 :) := by
  have hx := mem_chart_source H' (u 0 z)
  have hev := trivializationAt_snd_eventuallyEq_sectionInChart (s := s) (u 0 z) hx hu
  rw [sectionDeriv_def, sectionLinearization_def (IM := 𝓘(ℝ, ℝ)) (F := ℂ →L[ℝ] E')
    (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y) (b := fun t ↦ u t z)
    (s := fun t ↦ s t z) (x := 0), hev.mvfderiv_eq]
  refine (congrArg (Trivialization.symmL ℝ _ (u 0 z)) (mvfderiv_apply_one_eq_deriv _ _)).trans ?_
  rw [TangentBundle.symmL_trivializationAt_hom_trivial_apply _ hx]
  -- The derivative of the chart at its centre is the identity, and so is its inverse.
  have hinv (w : E') : (mfderiv I 𝓘(ℝ, E') (extChartAt I (u 0 z)) (u 0 z)).inverse w = w := by
    refine (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).inverse_apply_eq.2 ?_
    rw [mfderiv_extChartAt_self]
    exact (ContinuousLinearMap.id_apply w).symm
  ext w
  exact (ContinuousLinearMap.comp_apply _ _ _).trans (hinv _)

/-- Along a constant family of maps `t ↦ u₀`, the derivative of a family of sections `s t` along
`u₀` is the derivative at `0` of `t ↦ s t z`, read as a map `ℝ → ℂ →L[ℝ] E'`. -/
theorem sectionDeriv_const (u₀ : (Σ i, C i) → M)
    (s : ∀ (_ : ℝ) z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u₀ z)) (z : Σ i, C i) :
    sectionDeriv (fun _ ↦ u₀) s z = (deriv (F := ℂ →L[ℝ] E') (fun t ↦ s t z) 0 :) := by
  -- In the chart at `u₀ z`, whose derivative there is the identity, the reading is `s · z`.
  have hread : sectionInChart (u₀ z) (fun _ : ℝ ↦ u₀) s z = fun t ↦ s t z := by
    funext t
    rw [sectionInChart_def, mfderiv_extChartAt_self]
    exact ContinuousLinearMap.id_comp _
  rw [sectionDeriv_eq_deriv_self continuousAt_const, hread]

/-- The derivative of a sum of families of sections is the sum of their derivatives, for families
along a family of maps continuous at `0` whose readings in the chart at `u 0 z` are
differentiable at `0`. -/
theorem sectionDeriv_add (hu : ContinuousAt (fun t ↦ u t z) 0)
    (hs : DifferentiableAt ℝ (sectionInChart (u 0 z) u s z) 0)
    (hs' : DifferentiableAt ℝ (sectionInChart (u 0 z) u s' z) 0) :
    sectionDeriv u (fun t z ↦ s t z + s' t z) z = sectionDeriv u s z + sectionDeriv u s' z := by
  have hx := mem_chart_source H' (u 0 z)
  have h := sectionLinearization_add (IM := 𝓘(ℝ)) (F := ℂ →L[ℝ] E')
    (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y) hu
    (hs.mdifferentiableAt.congr_of_eventuallyEq
      (trivializationAt_snd_eventuallyEq_sectionInChart (u 0 z) hx hu))
    (hs'.mdifferentiableAt.congr_of_eventuallyEq
      (trivializationAt_snd_eventuallyEq_sectionInChart (u 0 z) hx hu))
  -- The fibres `TangentSpace 𝓘(ℝ, ℂ) z.2` of `s` and `Trivial M ℂ (u t z)` of the bundle are both
  -- `ℂ`, so `h` applies to `sectionDeriv` only up to that identification.
  exact (congrArg (fun L ↦ L (1 : ℝ)) h).trans (IsAddApply.add_apply _ _ _)

/-- The derivative of a real multiple of a family of sections is that multiple of its
derivative, for a family along a family of maps continuous at `0`. -/
theorem sectionDeriv_smul (hu : ContinuousAt (fun t ↦ u t z) 0) (c : ℝ) :
    sectionDeriv u (fun t z ↦ c • s t z) z = c • sectionDeriv u s z := by
  -- As in `sectionDeriv_add`, the fibres of `s` and of the bundle agree only up to unfolding.
  exact (congrArg (fun L ↦ L (1 : ℝ)) (sectionLinearization_smul (I := 𝓘(ℝ))
    (F := ℂ →L[ℝ] E') (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y)
    (s := fun t ↦ s t z) hu c)).trans (IsSMulApply.smul_apply _ _ _)

/-- The zero family of sections, along a family of maps continuous at `0`, has derivative `0`. -/
@[simp]
theorem sectionDeriv_zero (hu : ContinuousAt (fun t ↦ u t z) 0) :
    sectionDeriv (I := I) u (fun _ _ ↦ 0) z = 0 :=
  congrArg (fun L ↦ L (1 : ℝ)) (sectionLinearization_zero (IM := 𝓘(ℝ, ℝ))
    (F := ℂ →L[ℝ] E') (E := fun y ↦ Trivial M ℂ y →L[ℝ] TangentSpace I y) (x := 0) hu)

/-- The derivative of a finite sum of families of sections is the sum of their derivatives, for
families along a family of maps continuous at `0` whose readings in the chart at `u 0 z` are
differentiable at `0`. -/
theorem sectionDeriv_sum {κ : Type*} (S : Finset κ)
    {s : κ → ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)}
    (hu : ContinuousAt (fun t ↦ u t z) 0)
    (hs : ∀ k ∈ S, DifferentiableAt ℝ (sectionInChart (u 0 z) u (s k) z) 0) :
    sectionDeriv u (fun t z ↦ ∑ k ∈ S, s k t z) z = ∑ k ∈ S, sectionDeriv u (s k) z := by
  rw [sectionDeriv_eq_deriv_self hu, sectionInChart_sum, deriv_fun_sum hs]
  exact Finset.sum_congr rfl fun k _ ↦ (sectionDeriv_eq_deriv_self hu).symm

/-- **The derivative of a family of antilinear sections is antilinear.** Let `s` be a family of
sections, with a zero at `t = 0`, along a family of maps continuous at `0`. If, for `t` near `0`,
each `s t z` is complex antilinear from `j` to `J (u t z)`, then its derivative is complex
antilinear from `j` to `J (u 0 z)`. The variation of `J (u t z)` contributes nothing, since
`s 0 z = 0`. -/
theorem isComplexAntilinear_sectionDeriv [IsManifold I ∞ M] (J : SmoothAlmostComplexStructure I M)
    {j : TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2}
    (hu : ContinuousAt (fun t ↦ u t z) 0) (h0 : s 0 z = 0)
    (hj : ∀ᶠ t in nhds 0,
      IsComplexAntilinear j (J.almostComplexStructureAt (u t z)).toLinearMap (s t z).toLinearMap) :
    IsComplexAntilinear j (J.almostComplexStructureAt (u 0 z)).toLinearMap
      (sectionDeriv u s z).toLinearMap := by
  set A := sectionInChart (u 0 z) u s z with hA
  by_cases hs : DifferentiableAt ℝ A 0
  swap
  · rw [sectionDeriv_eq_deriv_self hu, ← hA, deriv_zero_of_not_differentiableAt hs,
      ContinuousLinearMap.toLinearMap_zero]
    exact isComplexAntilinear_zero
  -- `Jc t` is `J (u t z)` read in the extended chart at `u 0 z`.
  set Jc : ℝ → E' →L[ℝ] E' := fun t ↦ J.inChart (u 0 z) (extChartAt I (u 0 z) (u t z))
  have hsrc : ∀ᶠ t in nhds 0, u t z ∈ (extChartAt I (u 0 z)).source :=
    hu.preimage_mem_nhds ((isOpen_extChartAt_source (u 0 z)).mem_nhds (mem_extChartAt_source _))
  have hJc : ContinuousAt Jc 0 := by
    have hc : ContinuousAt (fun t ↦ extChartAt I (u 0 z) (u t z)) 0 :=
      (continuousAt_extChartAt (u 0 z)).comp (f := fun t ↦ u t z) hu
    rw [← continuousWithinAt_univ]
    refine ((J.contDiffOn_inChart (u 0 z)).continuousOn _
      (mem_extChartAt_target (u 0 z))).comp_of_preimage_mem_nhdsWithin_of_eq
        hc.continuousWithinAt ?_ rfl
    rw [nhdsWithin_univ]
    filter_upwards [hsrc] with t ht using (extChartAt I (u 0 z)).map_source ht
  -- Near `0`, the antilinearity of `s t z` reads `A t (j v) = -Jc t (A t v)` in the chart.
  have hkey : ∀ᶠ t in nhds 0, ∀ v, A t (j v) = -(Jc t (A t v)) := by
    filter_upwards [hj, hsrc] with t ht hb v
    have h := ht.apply v
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] at h
    simp only [ContinuousLinearMap.coe_coe] at h
    -- The inverse chart derivative undoes the chart derivative.
    have hc : mfderivWithin 𝓘(ℝ, E') I (extChartAt I (u 0 z)).symm (Set.range I)
        (extChartAt I (u 0 z) (u t z))
          (mfderiv I 𝓘(ℝ, E') (extChartAt I (u 0 z)) (u t z) (s t z v)) = s t z v := by
      have := congrArg (fun L ↦ L (s t z v))
        (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hb)
      -- `this` is the claim up to `ContinuousLinearMap.comp_apply` and
      -- `ContinuousLinearMap.id_apply`, which neither `rw` nor `simp` can use here: the two sides
      -- are vectors of tangent spaces at `u t z` and at its image under the chart and its inverse.
      exact this
    refine (sectionInChart_apply _ _ _ _ _ _).trans
      ((congrArg _ h).trans ((map_neg _ _).trans (congrArg Neg.neg ?_)))
    refine Eq.symm ((J.inChart_extChartAt_apply_eq_mfderiv _ hb _).trans ?_)
    exact congrArg (fun w ↦ mfderiv I 𝓘(ℝ, E') (extChartAt I (u 0 z)) (u t z) (J (u t z) w))
      ((congrArg _ (sectionInChart_apply _ _ _ _ _ _)).trans hc)
  have hA0 : A 0 = 0 := by
    rw [hA, sectionInChart_def, h0]
    exact ContinuousLinearMap.comp_zero _
  have hJc0 : Jc 0 = J.toEndomorphism (u 0 z) := J.inChart_extChartAt_self (u 0 z)
  have hderiv (v : TangentSpace 𝓘(ℝ, ℂ) z.2) : deriv A 0 (j v) = -(J (u 0 z) (deriv A 0 v)) := by
    have happ (w : ℂ) : deriv (fun t ↦ A t w) 0 = deriv A 0 w := by
      rw [deriv_clm_apply hs (differentiableAt_const w), deriv_const, map_zero, add_zero]
    have hg : DifferentiableAt ℝ (fun t ↦ A t v) 0 := hs.clm_apply (differentiableAt_const _)
    have hfg : (fun t ↦ (-Jc t) (A t v)) =ᶠ[nhds 0] fun t ↦ A t (j v) := by
      filter_upwards [hkey] with t ht
      exact (ht v).symm
    have h := congrArg (fun L ↦ L (1 : ℝ)) (mvfderiv_eq_comp_of_eventuallyEq_clm_apply hfg
      hJc.neg hg.mdifferentiableAt ((congrArg (fun L : ℂ →L[ℝ] E' ↦ L v) hA0).trans (zero_apply v)))
    simp only [mvfderiv_apply_one_eq_deriv] at h
    refine (happ (j v)).symm.trans (h.trans ((congrArg (-Jc 0)
      (mvfderiv_apply_one_eq_deriv _ _)).trans ?_))
    exact (congrArg (fun w ↦ -(Jc 0 w)) (happ v)).trans
      (congrArg (fun L : E' →L[ℝ] E' ↦ -(L (deriv A 0 v))) hJc0)
  rw [sectionDeriv_eq_deriv_self hu, ← hA]
  refine isComplexAntilinear_of_apply fun v ↦ ?_
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  exact hderiv v

section Parameter

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {s₀ : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z)}

/-- **A family of sections read in the chart at `u 0 z`.** For a family along a family of maps
continuous at `0`, for `t` near `0` the reading of `s` in the extended chart of `M` at `u 0 z` is
`s t z` followed by the trivialization of the tangent bundle at `u 0 z`. -/
theorem sectionInChart_eventuallyEq_continuousLinearMapAt_comp_self
    (hu : ContinuousAt (fun t ↦ u t z) 0) :
    sectionInChart (u 0 z) u s z =ᶠ[𝓝 0] fun t ↦
      (trivializationAt E' (TangentSpace I) (u 0 z)).continuousLinearMapAt ℝ (u t z) ∘L s t z := by
  have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), u t z ∈ (chartAt H' (u 0 z)).source :=
    hu.preimage_mem_nhds ((chartAt H' (u 0 z)).open_source.mem_nhds (mem_chart_source H' (u 0 z)))
  filter_upwards [hsrc] with t ht
  rw [sectionInChart_def, ← TangentBundle.continuousLinearMapAt_trivializationAt ht]
  -- `TangentBundle.continuousLinearMapAt_trivializationAt` leaves the same composite.
  rfl

omit [TopologicalSpace P] in
/-- **A family of sections through a moving parameter, read in a chart.** Let
`G p q : ℂ →L[ℝ] T_q M` depend on a point `p` of `P` and on `q : M`, and let `t ↦ u t z` be
continuous at `0`. If `s t z = G (y t) (u t z)` for `t` near `0`, then for `t` near `0` the reading
of `s` in the extended chart of `M` at `u 0 z` is `G (y t) (u t z)` followed by the trivialization
of the tangent bundle at `u 0 z`. -/
theorem sectionInChart_eventuallyEq_continuousLinearMapAt_comp
    (G : P → ∀ q : M, ℂ →L[ℝ] TangentSpace I q) {y : ℝ → P}
    (hu : ContinuousAt (fun t ↦ u t z) 0) (hs : ∀ᶠ t in 𝓝 0, s t z = G (y t) (u t z)) :
    sectionInChart (u 0 z) u s z =ᶠ[𝓝 0] fun t ↦
      (trivializationAt E' (TangentSpace I) (u 0 z)).continuousLinearMapAt ℝ (u t z) ∘L
        G (y t) (u t z) := by
  filter_upwards [sectionInChart_eventuallyEq_continuousLinearMapAt_comp_self (s := s) hu, hs]
    with t ht hst
  rw [ht, hst]

/-- **A family of sections through a moving parameter is differentiable in a chart.** Let
`G p q : ℂ →L[ℝ] T_q M` depend on a point `p` of a manifold `P` and on `q : M`, with its reading
in the trivialization of the tangent bundle at `u 0 z` differentiable at `(y 0, u 0 z)`, and let
`t ↦ y t` and `t ↦ u t z` be differentiable at `0`. If `s t z = G (y t) (u t z)` for `t` near
`0`, then the reading of `s` in the extended chart of `M` at `u 0 z` is differentiable at `0`. -/
theorem differentiableAt_sectionInChart_of_eventuallyEq
    (G : P → ∀ q : M, ℂ →L[ℝ] TangentSpace I q) {y : ℝ → P}
    (hG : MDifferentiableAt (IP.prod I) 𝓘(ℝ, ℂ →L[ℝ] E')
      (fun x : P × M ↦ (trivializationAt E' (TangentSpace I) (u 0 z)).continuousLinearMapAt ℝ
        x.2 ∘L G x.1 x.2) (y 0, u 0 z))
    (hy : MDifferentiableAt 𝓘(ℝ) IP y 0) (hu : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t z) 0)
    (hs : ∀ᶠ t in 𝓝 0, s t z = G (y t) (u t z)) :
    DifferentiableAt ℝ (sectionInChart (u 0 z) u s z) 0 := by
  have h := mdifferentiableAt_iff_differentiableAt.1 (hG.comp 0 (hy.prodMk hu))
  exact h.congr_of_eventuallyEq
    (sectionInChart_eventuallyEq_continuousLinearMapAt_comp G hu.continuousAt hs)

/-- **The derivative of a family of sections through a moving parameter.** Let
`G p q : ℂ →L[ℝ] T_q M` depend on a point `p` of a manifold `P` and on `q : M`, and let
`q₀ = u 0 z`. Suppose that the reading `(p, q) ↦ τ_q ∘ G p q` of `G` in the trivialization `τ`
of the tangent bundle at `q₀` is differentiable at `(y 0, q₀)`, and that `t ↦ y t` and
`t ↦ u t z` are differentiable at `0`. If `s t z = G (y t) (u t z)` and
`s₀ t z = G (y 0) (u t z)` for `t` near `0`, then the derivative of `s` at `z` is that of `s₀`,
in which the parameter is frozen at `y 0`, plus the derivative of `p ↦ G p q₀` at `y 0` on the
velocity of `y` at `0`: the sum of the two partial derivatives. -/
theorem sectionDeriv_eq_sectionDeriv_add_mfderiv (G : P → ∀ q : M, ℂ →L[ℝ] TangentSpace I q)
    {y : ℝ → P}
    (hG : MDifferentiableAt (IP.prod I) 𝓘(ℝ, ℂ →L[ℝ] E')
      (fun x : P × M ↦ (trivializationAt E' (TangentSpace I) (u 0 z)).continuousLinearMapAt ℝ
        x.2 ∘L G x.1 x.2) (y 0, u 0 z))
    (hy : MDifferentiableAt 𝓘(ℝ) IP y 0) (hu : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t z) 0)
    (hs : ∀ᶠ t in 𝓝 0, s t z = G (y t) (u t z))
    (hs₀ : ∀ᶠ t in 𝓝 0, s₀ t z = G (y 0) (u t z)) :
    sectionDeriv u s z =
      HAdd.hAdd (α := TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z))
        (β := TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z))
        (sectionDeriv u s₀ z)
        (mfderiv (M' := ℂ →L[ℝ] E') IP 𝓘(ℝ, ℂ →L[ℝ] E') (fun p ↦ G p (u 0 z)) (y 0)
          (mfderiv 𝓘(ℝ) IP y 0 (1 : ℝ))) := by
  set q₀ := u 0 z
  set Φ : P × M → ℂ →L[ℝ] E' := fun x ↦
    (trivializationAt E' (TangentSpace I) q₀).continuousLinearMapAt ℝ x.2 ∘L G x.1 x.2
  -- In the chart at `q₀`, the two families read as `Φ` along `t ↦ (y t, u t z)` and
  -- `t ↦ (y 0, u t z)`; `Φ` is the composite of that lemma by its definition.
  have h₁ : sectionInChart q₀ u s z =ᶠ[𝓝 0] fun t ↦ Φ (y t, u t z) :=
    sectionInChart_eventuallyEq_continuousLinearMapAt_comp G hu.continuousAt hs
  have h₂ : sectionInChart q₀ u s₀ z =ᶠ[𝓝 0] fun t ↦ Φ (y 0, u t z) :=
    sectionInChart_eventuallyEq_continuousLinearMapAt_comp (y := fun _ ↦ y 0) G hu.continuousAt
      hs₀
  have hG₂ : MDifferentiableAt I 𝓘(ℝ, ℂ →L[ℝ] E') (fun q ↦ Φ (y 0, q)) q₀ :=
    hG.comp q₀ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  -- The chain rule through `t ↦ (y t, u t z)`, split into the two partial derivatives.
  have hd₁ : deriv (fun t ↦ Φ (y t, u t z)) 0 =
      mfderiv IP 𝓘(ℝ, ℂ →L[ℝ] E') (fun p ↦ Φ (p, q₀)) (y 0) (mfderiv 𝓘(ℝ) IP y 0 (1 : ℝ)) +
        mfderiv I 𝓘(ℝ, ℂ →L[ℝ] E') (fun q ↦ Φ (y 0, q)) q₀
          (mfderiv 𝓘(ℝ) I (fun t ↦ u t z) 0 (1 : ℝ)) := by
    rw [← mvfderiv_apply_one_eq_deriv]
    refine (congrArg (fun L ↦ L (1 : ℝ))
      (hG.hasMFDerivAt_comp_prodMk hy.hasMFDerivAt hu.hasMFDerivAt).mfderiv).trans ?_
    exact (IsAddApply.add_apply _ _ _).trans (congrArg₂ _ (ContinuousLinearMap.comp_apply _ _ _)
      (ContinuousLinearMap.comp_apply _ _ _))
  have hd₂ : deriv (fun t ↦ Φ (y 0, u t z)) 0 =
      mfderiv I 𝓘(ℝ, ℂ →L[ℝ] E') (fun q ↦ Φ (y 0, q)) q₀
        (mfderiv 𝓘(ℝ) I (fun t ↦ u t z) 0 (1 : ℝ)) := by
    rw [← mvfderiv_apply_one_eq_deriv]
    exact (congrArg (fun L ↦ L (1 : ℝ))
      (hG₂.hasMFDerivAt.comp (0 : ℝ) hu.hasMFDerivAt).mfderiv).trans
        (ContinuousLinearMap.comp_apply _ _ _)
  have hself : (fun p ↦ Φ (p, q₀)) = fun p ↦ G p q₀ := by
    funext p
    ext v
    exact Manifold.continuousLinearMapAt_trivializationAt_self q₀ _
  rw [sectionDeriv_eq_deriv_self hu.continuousAt, sectionDeriv_eq_deriv_self hu.continuousAt,
    h₁.deriv_eq, h₂.deriv_eq, hd₁, hd₂, hself]
  exact add_comm _ _

open ContinuousLinearMap in
/-- **The derivative of an antilinear part whose structure moves with a parameter.** Let
`Jp p q : T_q M →L[ℝ] T_q M` depend on a point `p` of a manifold `P` and on `q : M`, let
`q₀ = u 0 z`, and suppose that the reading `(p, q) ↦ τ_q ∘ Jp p q ∘ τ_q⁻¹` of `Jp` in the
trivialization `τ` of the tangent bundle at `q₀` is differentiable at `(y 0, q₀)`, that
`t ↦ y t` and `t ↦ u t z` are differentiable at `0`, and that the reading of a family
`L t z : T_z C →L[ℝ] T_{u t z} M` in the chart at `q₀` is continuous at `0`. Let
`s t z = ½ (L t z + Jp (y t) (u t z) ∘ L t z ∘ j)` and
`s₀ t z = ½ (L t z + Jp (y 0) (u t z) ∘ L t z ∘ j)`, in which the parameter of the structure is
frozen at `y 0`, for `t` near `0`. If the reading of `s` or of `s₀` in the chart at `q₀` is
differentiable at `0`, then the derivative of `s` at `z` is that of `s₀` plus `½ J̇ ∘ L 0 z ∘ j`,
where `J̇` is the derivative of `p ↦ Jp p q₀` at `y 0` on the velocity of `y` at `0`. The motion
of the point `u t z` does not enter the extra term, since the two structures agree at `t = 0`. -/
theorem sectionDeriv_eq_sectionDeriv_add_smul_mfderiv_comp
    (Jp : P → ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q) {y : ℝ → P}
    (L : ∀ t z, TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u t z))
    (j : TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2)
    (hJ : MDifferentiableAt (IP.prod I) 𝓘(ℝ, E' →L[ℝ] E')
      (fun x : P × M ↦ inCoordinates E' (TangentSpace I) E' (TangentSpace I) (u 0 z) x.2 (u 0 z)
        x.2 (Jp x.1 x.2)) (y 0, u 0 z))
    (hy : MDifferentiableAt 𝓘(ℝ) IP y 0) (hu : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ u t z) 0)
    (hL : ContinuousAt (sectionInChart (u 0 z) u L z) 0)
    (hs : ∀ᶠ t in 𝓝 0, s t z = (2⁻¹ : ℝ) • (L t z + Jp (y t) (u t z) ∘L L t z ∘L j))
    (hs₀ : ∀ᶠ t in 𝓝 0, s₀ t z = (2⁻¹ : ℝ) • (L t z + Jp (y 0) (u t z) ∘L L t z ∘L j))
    (hd : DifferentiableAt ℝ (sectionInChart (u 0 z) u s z) 0 ∨
      DifferentiableAt ℝ (sectionInChart (u 0 z) u s₀ z) 0) :
    sectionDeriv u s z =
      HAdd.hAdd (α := TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z))
        (β := TangentSpace 𝓘(ℝ, ℂ) z.2 →L[ℝ] TangentSpace I (u 0 z))
        (sectionDeriv u s₀ z)
        ((2⁻¹ : ℝ) • (mfderiv (M' := E' →L[ℝ] E') IP 𝓘(ℝ, E' →L[ℝ] E') (fun p ↦ Jp p (u 0 z))
          (y 0) (mfderiv 𝓘(ℝ) IP y 0 (1 : ℝ)) ∘L L 0 z ∘L j)) := by
  set q₀ := u 0 z
  set τ := trivializationAt E' (TangentSpace I) q₀
  set Φ : P × M → E' →L[ℝ] E' := fun x ↦
    inCoordinates E' (TangentSpace I) E' (TangentSpace I) q₀ x.2 q₀ x.2 (Jp x.1 x.2)
  set A := sectionInChart q₀ u L z with hA
  -- `j`, as a map of `ℂ`, the model of the tangent space of `C z.1`.
  set jc : ℂ →L[ℝ] ℂ := j
  -- The difference of the two structures, read in the chart at `q₀`; it vanishes at `t = 0`.
  set K : ℝ → E' →L[ℝ] E' := fun t ↦ Φ (y t, u t z) - Φ (y 0, u t z)
  have hbase : ∀ᶠ t in 𝓝 (0 : ℝ), u t z ∈ τ.baseSet :=
    hu.continuousAt.preimage_mem_nhds
      (τ.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' q₀))
  -- For `T` with a left inverse `S`, `T ∘ ½ (L + J ∘ L ∘ j)` is `T ∘ ½ (L + J₀ ∘ L ∘ j)` plus
  -- `½` of the difference of the conjugates `T ∘ J ∘ S` and `T ∘ J₀ ∘ S`, composed with
  -- `T ∘ L ∘ j`.
  have halg (T S : E' →L[ℝ] E') (hST : ∀ v, S (T v) = v) (L : ℂ →L[ℝ] E') (J J₀ : E' →L[ℝ] E')
      (j : ℂ →L[ℝ] ℂ) :
      T ∘L ((2⁻¹ : ℝ) • (L + J ∘L L ∘L j)) = T ∘L ((2⁻¹ : ℝ) • (L + J₀ ∘L L ∘L j)) +
        (2⁻¹ : ℝ) • ((T ∘L J ∘L S - T ∘L J₀ ∘L S) ∘L ((T ∘L L) ∘L j)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, sub_apply, map_add,
      map_smul, hST]
    module
  -- In the chart, `s` reads as `s₀` plus `½ K t ∘ A t ∘ j`.
  have hread : sectionInChart q₀ u s z =ᶠ[𝓝 0]
      fun t ↦ sectionInChart q₀ u s₀ z t + (2⁻¹ : ℝ) • (K t ∘L (A t ∘L jc)) := by
    filter_upwards [sectionInChart_eventuallyEq_continuousLinearMapAt_comp_self (s := s)
      hu.continuousAt, sectionInChart_eventuallyEq_continuousLinearMapAt_comp_self (s := s₀)
      hu.continuousAt, sectionInChart_eventuallyEq_continuousLinearMapAt_comp_self (s := L)
      hu.continuousAt, hs, hs₀, hbase] with t h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, h₂, h₄, h₅, hA, h₃]
    -- `K t` unfolds to the conjugates of the two structures by `τ`, through `inCoordinates`.
    exact halg _ _ (τ.symmL_continuousLinearMapAt h₆) _ _ _ _
  -- The derivative of `K` at `0` is the partial derivative of `Φ` in the parameter: those in
  -- the point cancel. It is taken as a map `ℝ →L[ℝ] E' →L[ℝ] E'` rather than into tangent spaces,
  -- so that the operations on it are those of `E' →L[ℝ] E'`.
  set Dp : ℝ →L[ℝ] E' →L[ℝ] E' :=
    (mfderiv IP 𝓘(ℝ, E' →L[ℝ] E') (fun p ↦ Φ (p, q₀)) (y 0)).comp (mfderiv 𝓘(ℝ) IP y 0)
  have hK : HasFDerivAt K Dp 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1
      (hJ.hasMFDerivAt_comp_prodMk_sub hy.hasMFDerivAt hu.hasMFDerivAt)
  have hK0 : K 0 = 0 := sub_self _
  -- The zero-value product rule: the motion of `A` drops out since `K 0 = 0`.
  set c : ℝ → (E' →L[ℝ] E') →L[ℝ] ℂ →L[ℝ] E' := fun t ↦
    (ContinuousLinearMap.compL ℝ ℂ E' E').flip (A t ∘L jc)
  have hc : ContinuousAt c 0 :=
    (ContinuousLinearMap.compL ℝ ℂ E' E').flip.continuous.continuousAt.comp
      (f := fun t ↦ A t ∘L jc) (hL.clm_comp continuousAt_const)
  have hD : HasFDerivAt (fun t ↦ (2⁻¹ : ℝ) • (K t ∘L (A t ∘L jc)))
      ((2⁻¹ : ℝ) • (c 0).comp Dp) 0 :=
    (hasFDerivWithinAt_univ.1 (HasFDerivWithinAt.clm_apply_of_eq_zero (s := Set.univ)
      hc.continuousWithinAt hK.hasFDerivWithinAt hK0)).const_smul (2⁻¹ : ℝ)
  have hs₀d : DifferentiableAt ℝ (sectionInChart q₀ u s₀ z) 0 := by
    refine hd.elim (fun hsd ↦ ?_) id
    refine (hsd.sub hD.differentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [hread] with t ht
    rw [Pi.sub_apply, ht, add_sub_cancel_right]
  have hderiv := ((hs₀d.hasDerivAt.add hD.hasDerivAt).congr_of_eventuallyEq hread).deriv
  have hA0 : A 0 = L 0 z := by
    rw [hA, sectionInChart_def, mfderiv_extChartAt_self]
    exact ContinuousLinearMap.id_comp _
  have hself : (fun p ↦ Φ (p, q₀)) = fun p ↦ Jp p q₀ := by
    funext p
    exact inCoordinates_tangentSpace_self q₀ q₀ (Jp p q₀)
  have hJd : (mfderiv IP 𝓘(ℝ, E' →L[ℝ] E') (fun p ↦ Φ (p, q₀)) (y 0)
      (mfderiv 𝓘(ℝ) IP y 0 (1 : ℝ)) : E' →L[ℝ] E') = mfderiv (M' := E' →L[ℝ] E') IP
        𝓘(ℝ, E' →L[ℝ] E') (fun p ↦ Jp p q₀) (y 0) (mfderiv 𝓘(ℝ) IP y 0 (1 : ℝ)) := by
    rw [hself]
    rfl
  -- The extra term, by the definitions of `c` and of the operations on continuous linear maps.
  have hextra : ((2⁻¹ : ℝ) • (c 0).comp Dp) (1 : ℝ) = (2⁻¹ : ℝ) •
        ((mfderiv (M' := E' →L[ℝ] E') IP 𝓘(ℝ, E' →L[ℝ] E') (fun p ↦ Jp p q₀) (y 0)
          (mfderiv 𝓘(ℝ) IP y 0 (1 : ℝ)) : E' →L[ℝ] E') ∘L (A 0 ∘L jc)) := by
    rw [← hJd]
    rfl
  rw [sectionDeriv_eq_deriv_self hu.continuousAt, sectionDeriv_eq_deriv_self hu.continuousAt,
    ← hA0]
  exact hderiv.trans (congrArg (fun X ↦ deriv (sectionInChart q₀ u s₀ z) 0 + X) hextra)

end Parameter

/-- **The derivative of a sum of antilinear parts at a zero.** Let `t ↦ u t z` be continuous at
`0`, `j w` an endomorphism of the tangent space of the normalization at `w`, and `J t w` an
endomorphism of the tangent space of `M` at `u t w` whose expression at `z` in the tangent
coordinates at `u 0 z` is continuous at `0`. Let `L k t w` be finitely many families of maps from
the tangent space at `w` to that of `M` at `u t w`, such that at `z`, read in the trivialization of
the tangent bundle of `M` at `u 0 z`, each `L k t z` vanishes at `t = 0` and has there the
derivative `S k`. Then the chart reading at `u 0 z` of the family of sums over `k` of the
antilinear parts `½ (L k t w + J t w ∘ L k t w ∘ j w)` has at `0` the derivative: the sum of the
antilinear parts of the `S k` for `j z` and `J 0 z`. Since the terms vanish at `0`, the motion of
`J` does not enter. -/
theorem hasDerivAt_sectionInChart_sum_complexAntilinearPart {κ : Type*} [Fintype κ]
    (hu : ContinuousAt (fun t ↦ u t z) 0)
    (j : ∀ w : Σ i, C i, TangentSpace 𝓘(ℝ, ℂ) w.2 →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) w.2)
    (J : ∀ t w, TangentSpace I (u t w) →L[ℝ] TangentSpace I (u t w))
    (hJ : ContinuousAt (fun t ↦ ContinuousLinearMap.inCoordinates E' (TangentSpace I) E'
      (TangentSpace I) (u 0 z) (u t z) (u 0 z) (u t z) (J t z)) 0)
    (L : κ → ∀ t w, TangentSpace 𝓘(ℝ, ℂ) w.2 →ₗ[ℝ] TangentSpace I (u t w))
    (S : κ → TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u 0 z))
    (hL : ∀ k, HasDerivAt (fun t ↦
      ((trivializationAt E' (TangentSpace I) (u 0 z)).continuousLinearMapAt ℝ (u t z) ∘L
        LinearMap.toContinuousLinearMap (L k t z) : ℂ →L[ℝ] E'))
      (LinearMap.toContinuousLinearMap (S k) : ℂ →L[ℝ] E') 0)
    (hL0 : ∀ k, ((trivializationAt E' (TangentSpace I) (u 0 z)).continuousLinearMapAt ℝ (u 0 z) ∘L
        LinearMap.toContinuousLinearMap (L k 0 z) : ℂ →L[ℝ] E') = 0) :
    HasDerivAt (sectionInChart (u 0 z) u (fun t w ↦ LinearMap.toContinuousLinearMap
        (∑ k, complexAntilinearPart (j w) (J t w).toLinearMap (L k t w))) z)
      (LinearMap.toContinuousLinearMap
        (∑ k, complexAntilinearPart (j z) (J 0 z).toLinearMap (S k)) : ℂ →L[ℝ] E') 0 := by
  set e := trivializationAt E' (TangentSpace I) (u 0 z)
  set T : ∀ q : M, TangentSpace I q →L[ℝ] E' := fun q ↦ e.continuousLinearMapAt ℝ q
  -- The structure read in the tangent coordinates at `u 0 z`.
  set Jc : ℝ → E' →L[ℝ] E' := fun t ↦ ContinuousLinearMap.inCoordinates E' (TangentSpace I) E'
    (TangentSpace I) (u 0 z) (u t z) (u 0 z) (u t z) (J t z)
  set jc : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (j z)
  -- The antilinear part for `jc` and `Jc t`, as a family of operators continuous at `0`.
  set K : ℝ → (ℂ →L[ℝ] E') →L[ℝ] ℂ →L[ℝ] E' := fun t ↦
    complexAntilinearPartContinuousLinearMap jc (Jc t)
  have hK : ContinuousAt K 0 := continuousAt_const.complexAntilinearPartContinuousLinearMap hJ
  -- The sum of the terms read in the trivialization at `u 0 z`.
  set D : ℝ → ℂ →L[ℝ] E' := fun t ↦ ∑ k, T (u t z) ∘L LinearMap.toContinuousLinearMap (L k t z)
  have hD : HasDerivAt D (∑ k, (LinearMap.toContinuousLinearMap (S k) : ℂ →L[ℝ] E')) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hL k
  have hD0 : D 0 = 0 := Finset.sum_eq_zero fun k _ ↦ hL0 k
  have hKD : HasDerivAt (fun t ↦ K t (D t))
      (K 0 (∑ k, (LinearMap.toContinuousLinearMap (S k) : ℂ →L[ℝ] E'))) 0 := by
    have h := hasFDerivWithinAt_univ.1
      (hD.hasFDerivAt.hasFDerivWithinAt.clm_apply_of_eq_zero hK.continuousWithinAt hD0)
    simpa using h.hasDerivAt
  -- On the base set, the trivialization carries the antilinear part for `J t z` to that for
  -- `Jc t`.
  have hα (t : ℝ) (ht : u t z ∈ e.baseSet)
      (F : TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u t z)) (y : TangentSpace 𝓘(ℝ, ℂ) z.2) :
      T (u t z) (complexAntilinearPart (j z) (J t z).toLinearMap F y) =
        K t (T (u t z) ∘L LinearMap.toContinuousLinearMap F) y := by
    have hc (v : TangentSpace I (u t z)) : Jc t (T (u t z) v) = T (u t z) (J t z v) := by
      have h := ContinuousLinearMap.inCoordinates_apply_trivializationAt ht ht (J t z) v
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ ht, ← e.continuousLinearMapAt_apply_of_mem ℝ ht]
        at h
      exact h
    refine Eq.trans ?_ ((complexAntilinearPartContinuousLinearMap_apply_apply jc (Jc t)
      (T (u t z) ∘L LinearMap.toContinuousLinearMap F) y).trans
      (complexAntilinearPart_apply _ _ _ y)).symm
    rw [complexAntilinearPart_apply, map_smul, map_add, ContinuousLinearMap.coe_coe, ← hc]
    -- `T (u t z) ∘L LinearMap.toContinuousLinearMap F` sends `y` to `T (u t z) (F y)`; the
    -- tangent spaces, which are `ℂ` and `E'`, hide this from `simp` and `rw`.
    rfl
  refine (hKD.congr_deriv ?_).congr_of_eventuallyEq ?_
  · -- At `u 0 z`, the trivialization at `u 0 z` is the identity.
    have hT (v : TangentSpace I (u 0 z)) : T (u 0 z) v = v :=
      continuousLinearMapAt_trivializationAt_self (u 0 z) v
    refine ContinuousLinearMap.ext fun (y : TangentSpace 𝓘(ℝ, ℂ) z.2) ↦ ?_
    have key (k : κ) : K 0 (LinearMap.toContinuousLinearMap (S k)) y =
        complexAntilinearPart (j z) (J 0 z).toLinearMap (S k) y := by
      have e1 : (LinearMap.toContinuousLinearMap (S k) : ℂ →L[ℝ] E') =
          T (u 0 z) ∘L LinearMap.toContinuousLinearMap (S k) :=
        ContinuousLinearMap.ext fun y ↦ (hT _).symm
      rw [e1]
      exact (hα 0 (FiberBundle.mem_baseSet_trivializationAt' (u 0 z)) (S k) y).symm.trans (hT _)
    rw [map_sum]
    refine (map_sum (ContinuousLinearMap.apply ℝ E' (E' := ℂ) y) _ Finset.univ).trans ?_
    refine (Finset.sum_congr rfl fun k _ ↦ key k).trans ?_
    -- `LinearMap.toContinuousLinearMap F y` is `F y`, and the sum is read on tangent spaces.
    exact (LinearMap.sum_apply _ _ _).symm
  · filter_upwards [sectionInChart_eventuallyEq_continuousLinearMapAt_comp_self (s := fun t w ↦
      LinearMap.toContinuousLinearMap
        (∑ k, complexAntilinearPart (j w) (J t w).toLinearMap (L k t w))) hu,
      hu.eventually_mem_baseSet_trivializationAt E' (TangentSpace I)] with t h ht
    rw [h]
    refine ContinuousLinearMap.ext fun (y : TangentSpace 𝓘(ℝ, ℂ) z.2) ↦ ?_
    refine (ContinuousLinearMap.comp_apply _ _ _).trans ?_
    simp only [D, map_sum]
    refine Eq.trans ?_ (map_sum (ContinuousLinearMap.apply ℝ E' (E' := ℂ) y) _ Finset.univ).symm
    refine (congrArg (T (u t z))
      (map_sum (ContinuousLinearMap.apply ℝ E' (E' := ℂ) y) _ Finset.univ)).trans ?_
    refine (map_sum (T (u t z)) _ _).trans ?_
    exact Finset.sum_congr rfl fun k _ ↦ hα t ht _ y

end SectionDeriv

end StableMap

end SymplecticGeometry

end
