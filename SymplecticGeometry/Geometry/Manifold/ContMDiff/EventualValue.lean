/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import SymplecticGeometry.Topology.LocallyEventuallyConst

/-!
# Smoothness of the eventual value of a locally eventually constant sequence

The eventual value `SymplecticGeometry.eventualValue f` of a sequence `f` that is eventually
constant near each point (`SymplecticGeometry.IsLocallyEventuallyConst`) agrees near each point
with a term of the sequence. Since smoothness is local, the eventual value of a sequence of `C^n`
maps between manifolds is `C^n`, and so is the eventual value of a sequence of `C^n` sections of a
bundle, such as vector fields or endomorphism fields of the tangent bundle.

## Main results

* `SymplecticGeometry.IsLocallyEventuallyConst.contMDiff_eventualValue`: the eventual value of
  `C^n` maps is `C^n`.
* `SymplecticGeometry.IsLocallyEventuallyConst.contMDiff_totalSpaceMk_eventualValue`: the eventual
  value of `C^n` sections of a bundle is a `C^n` section.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Bundle Filter
open scoped Manifold Topology

namespace SymplecticGeometry.IsLocallyEventuallyConst

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The eventual value of a locally eventually constant sequence of `C^n` maps between manifolds
is `C^n`. -/
theorem contMDiff_eventualValue {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] {f : ℕ → M → N} (hf : IsLocallyEventuallyConst f)
    (h : ∀ k, ContMDiff I I' n (f k)) : ContMDiff I I' n (eventualValue f) := fun x ↦ by
  obtain ⟨k₀, hk₀⟩ := (isLocallyEventuallyConst_def f).1 hf x
  exact (h k₀ x).congr_of_eventuallyEq (eventuallyEq_eventualValue hk₀ le_rfl)

/-- The eventual value of a locally eventually constant sequence of `C^n` sections of a bundle
with fibre model `F` is a `C^n` section. -/
theorem contMDiff_totalSpaceMk_eventualValue {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [ChartedSpace (ModelProd H F) (TotalSpace F V)] {s : ℕ → ∀ x, V x}
    (hs : IsLocallyEventuallyConst s)
    (h : ∀ k, ContMDiff I (I.prod 𝓘(𝕜, F)) n fun x ↦ TotalSpace.mk' F x (s k x)) :
    ContMDiff I (I.prod 𝓘(𝕜, F)) n fun x ↦ TotalSpace.mk' F x (eventualValue s x) := fun x ↦ by
  obtain ⟨k₀, hk₀⟩ := (isLocallyEventuallyConst_def s).1 hs x
  exact (h k₀ x).congr_of_eventuallyEq
    ((eventuallyEq_eventualValue hk₀ le_rfl).mono fun _ hy ↦ congrArg (TotalSpace.mk _) hy)

end SymplecticGeometry.IsLocallyEventuallyConst

end
