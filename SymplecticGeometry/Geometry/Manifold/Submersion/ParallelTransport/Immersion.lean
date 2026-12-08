/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.Basic
public import TauCeti.Geometry.Manifold.Immersion.Basic
import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.Smooth
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Moving an immersion along the fibres of a proper map to the line

Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → ℝ` from a
finite-dimensional boundaryless Hausdorff manifold, and let `ι : M → P` be an injective `C^n`
immersion from a boundaryless manifold onto the fibre `f ⁻¹' {0}`. Transporting `ι x` along the
line from `0` to `t` gives a `C^n` map `Ψ : ℝ × M → P` with `Ψ (0, ·) = ι` whose slice at each `t`
is an injective immersion onto the fibre over `t`
(`TauCeti.IsEhresmannConnection.exists_contMDiff_forall_range_eq_preimage_singleton`).

Its smoothness is `TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransport_param_endTime`.
Each slice agrees with a diffeomorphism of `P` on the fibre over `0`
(`TauCeti.IsEhresmannConnection.exists_diffeomorph_eqOn_parallelTransport`), which carries that
fibre onto the fibre over `t`; composing `ι` with it keeps it an injective immersion
(`Diffeomorph.isImmersion_comp`).

This is Ehresmann's argument for the local triviality of a proper submersion, along a line.

## References

* C. Ehresmann, *Les connexions infinitésimales dans un espace fibré différentiable*, Colloque de
  topologie (espaces fibrés), Bruxelles (1950), 29–55.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsEhresmannConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [I.Boundaryless]
  [T2Space P]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IM.Boundaryless]
  {n : ℕ∞} [IsManifold IM n M] {f : P → ℝ} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I 𝓘(ℝ, ℝ) n f D)

include hD in
/-- **An immersion onto a fibre moves through the fibres.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → ℝ` of finite-dimensional boundaryless
Hausdorff manifolds, and `ι : M → P` an injective `C^n` immersion from a boundaryless manifold
with range the fibre `f ⁻¹' {0}`. There is a `C^n` map `Ψ : ℝ × M → P` with `Ψ (0, x) = ι x`
whose slice `Ψ (t, ·)` at each `t` is an injective immersion with range the fibre `f ⁻¹' {t}`. -/
theorem exists_contMDiff_forall_range_eq_preimage_singleton (hn : 1 ≤ n)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (n + 1) f) (hfp : IsProperMap f) {ι : M → P}
    (hι : Manifold.IsImmersion IM I n ι) (hιi : Injective ι) (hιr : range ι = f ⁻¹' {0}) :
    ∃ Ψ : ℝ × M → P, ContMDiff (𝓘(ℝ, ℝ).prod IM) I n Ψ ∧ (∀ x, Ψ (0, x) = ι x) ∧
      ∀ t, Manifold.IsImmersion IM I n (fun x ↦ Ψ (t, x)) ∧ Injective (fun x ↦ Ψ (t, x)) ∧
        range (fun x ↦ Ψ (t, x)) = f ⁻¹' {t} := by
  have hn' : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hι0 (x : M) : f (ι x) = 0 := by
    simpa using hιr.subset (mem_range_self x)
  have hT := hD.contMDiffOn_parallelTransport_param_endTime (IN := 𝓘(ℝ, ℝ)) (N := ℝ) hn hf hfp
    isOpen_univ (Γ := Prod.snd) (contMDiff_snd (M := ℝ) (N := ℝ)).contMDiffOn 0
  refine ⟨fun p ↦ hD.parallelTransport (fun u ↦ u) 0 p.1 (ι p.2),
    hT.comp_contMDiff (((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_fst).prodMk
      (hι.contMDiff.comp contMDiff_snd)) fun q ↦ ⟨mem_univ _, hι0 q.2⟩,
    fun x ↦ parallelTransport_self _ _ _ _, fun t ↦ ?_⟩
  -- On the fibre over `0`, transport from `0` to `t` is a diffeomorphism `Ψ` of `P`.
  obtain ⟨Ψ, hΨe, hΨi⟩ := hD.exists_diffeomorph_eqOn_parallelTransport hn hf hfp (γ := fun u ↦ u)
    contMDiff_id 0 t
  have hΨι : (fun x ↦ hD.parallelTransport (fun u ↦ u) 0 t (ι x)) = Ψ ∘ ι :=
    funext fun x ↦ (hΨe (hι0 x)).symm
  rw [hΨι, range_comp, hιr]
  exact ⟨Ψ.isImmersion_comp hn' hι, Ψ.injective.comp hιi, hΨi⟩

end IsEhresmannConnection

end TauCeti

end
