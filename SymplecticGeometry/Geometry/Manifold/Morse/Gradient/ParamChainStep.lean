/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.ParamChains
import SymplecticGeometry.Data.Fin.Tuple.Set

/-!
# Continuous families of chains with box parameters, one box further

This file proves the bookkeeping step of the induction on the number `k` of boxes in the gluing
through several boxes of `SymplecticGeometry.BoxChainData`. Let `P` be a map, continuous on
`[0, a] ^ k × S`, that sends `(τ, x)` to a chain through the first `k` boxes with box
parameters `τ` (`SymplecticGeometry.BoxChainData.paramChains`). Given a continuous change of
variables `σ` from `[0, a'] ^ (k + 1) × S'` into `S`, with `a' ≤ a`, and a continuous map `F`
whose value at `(τ', x')` is a piece of box `k` with parameter `τ' k` and free exit, along the
entrance disc of the chain `c = P (Fin.init τ', σ (τ', x'))`, entering box `k` at the image of
the last point of `c` under the transition, the chain `c` followed by the piece
`F (τ', x')` is a chain through the first `k + 1` boxes with box parameters `τ'`, and depends
continuously on `(τ', x')`.

Nothing about the flow, the boxes or the discs is used: the membership is
`SymplecticGeometry.BoxChainData.mem_pieceChains_snoc`, and the continuity that of `Fin.init`
and `Fin.snoc`.

## Main results

* `SymplecticGeometry.BoxChainData.continuousOn_snoc_and_mem_paramChains`: the chains of `P`
  extended by the pieces of `F` form a continuous family of chains through `k + 1` boxes.
* `SymplecticGeometry.BoxChainData.param_mem_of_mem_pieceChains`,
  `SymplecticGeometry.BoxChainData.param_mem_of_snoc_mem_pieceChains`: the parameters of a chain
  with parameters in `I`, and those of its first `k` boxes, lie in `I`;
  `SymplecticGeometry.BoxChainData.param_mem_pi_of_snoc_mem_pieceChains` puts the latter in
  `I' ^ k` for any `I' ⊇ I`.
* `SymplecticGeometry.BoxChainData.mem_paramChains_of_snoc_mem_paramChains_updateBox`: the first
  `k + 1` pieces of a chain of the data with box `k + 1` updated are a chain of the data before
  the update; `SymplecticGeometry.BoxChainData.init_mem_paramChains_of_mem_paramChains_updateBox`
  states the same for `Chains.init`.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

/-- **A continuous family of chains with box parameters, one box further.** Let `P` be
continuous on `[0, a] ^ k × S`, with `P (τ, x)` a chain through the first `k` boxes along the
entrance discs `Γ`, with box parameters `τ` in `I` (`BoxChainData.paramChains`). Let `σ` be
continuous on `[0, a'] ^ (k + 1) × S'` with values in `S`, where `a' ≤ a`, and write
`c = P (Fin.init τ', σ (τ', x'))`. Let `F` be continuous on the same set, with `F (τ', x')` a
piece of box `k` with parameter `τ' k` and free exit along the entrance disc
`Γ k c.1 (Fin.init τ') c.2.2 (τ' k)` (`BoxChainData.boxPieces`), whose entrance point is the
image of the last point of `c` under `negGradientFlow g hf (D.T k)`.

Then `(τ', x') ↦ (c.1, τ', Fin.snoc c.2.2 (F (τ', x')))`, the chain `c` followed by the piece
`F (τ', x')`, is continuous on `[0, a'] ^ (k + 1) × S'`, and if `[0, a'] ⊆ I` its values are
chains through the first `k + 1` boxes along `Γ`, with box parameters `τ'` in `I`. -/
theorem continuousOn_snoc_and_mem_paramChains {Y Y' : Type*} [TopologicalSpace Y]
    [TopologicalSpace Y'] {I : Set ℝ} {k : ℕ} {a a' : ℝ} (ha : a' ≤ a) (hI : Icc 0 a' ⊆ I)
    {S : Set Y} {S' : Set Y'} {P : (Fin k → ℝ) × Y → Chains M k}
    (hPc : ContinuousOn P ((univ.pi fun _ ↦ Icc 0 a) ×ˢ S))
    (hP : ∀ τ ∈ univ.pi (fun _ : Fin k ↦ Icc 0 a), ∀ x ∈ S,
      P (τ, x) ∈ D.paramChains Γ I k ∧ (P (τ, x)).2.1 = τ)
    {σ : (Fin (k + 1) → ℝ) × Y' → Y}
    (hσc : ContinuousOn σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ S'))
    (hσ : MapsTo σ ((univ.pi fun _ ↦ Icc 0 a') ×ˢ S') S)
    {F : (Fin (k + 1) → ℝ) × Y' → M × M}
    (hFc : ContinuousOn F ((univ.pi fun _ ↦ Icc 0 a') ×ˢ S'))
    (hF : ∀ τ' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a'), ∀ x' ∈ S',
      F (τ', x') ∈ D.boxPieces k (Γ k (P (Fin.init τ', σ (τ', x'))).1 (Fin.init τ')
        (P (Fin.init τ', σ (τ', x'))).2.2 (τ' (Fin.last k))) univ (τ' (Fin.last k)) ∧
      (F (τ', x')).1 = negGradientFlow g hf (D.T k)
        (chainEnd (P (Fin.init τ', σ (τ', x'))).1 (P (Fin.init τ', σ (τ', x'))).2.2)) :
    ContinuousOn (fun q : (Fin (k + 1) → ℝ) × Y' ↦ ((P (Fin.init q.1, σ q)).1, q.1,
        (Fin.snoc (P (Fin.init q.1, σ q)).2.2 (F q) : Fin (k + 1) → M × M)))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ S') ∧
    ∀ τ' ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a'), ∀ x' ∈ S',
      ((P (Fin.init τ', σ (τ', x'))).1, τ',
        (Fin.snoc (P (Fin.init τ', σ (τ', x'))).2.2 (F (τ', x')) : Fin (k + 1) → M × M)) ∈
        D.paramChains Γ I (k + 1) := by
  -- `Fin.init` maps the cube `[0, a'] ^ (k + 1)` into the cube `[0, a] ^ k`.
  have hinit : MapsTo Fin.init (univ.pi fun _ : Fin (k + 1) ↦ Icc 0 a')
      (univ.pi fun _ : Fin k ↦ Icc 0 a) :=
    mapsTo_finInit_univ_pi fun _ ↦ Icc_subset_Icc_right ha
  have hc : ContinuousOn (fun q : (Fin (k + 1) → ℝ) × Y' ↦ P (Fin.init q.1, σ q))
      ((univ.pi fun _ ↦ Icc 0 a') ×ˢ S') :=
    hPc.comp (continuous_fst.finInit.continuousOn.prodMk hσc)
      fun q hq ↦ ⟨hinit hq.1, hσ hq⟩
  refine ⟨(continuous_fst.comp_continuousOn hc).prodMk (continuousOn_fst.prodMk
    (((continuous_snd.comp continuous_snd).comp_continuousOn hc).finSnoc hFc)),
    fun τ' hτ' x' hx' ↦ ?_⟩
  obtain ⟨hmem, hτ⟩ := hP _ (hinit hτ') _ (hσ (mk_mem_prod hτ' hx'))
  obtain ⟨hFm, hF1⟩ := hF τ' hτ' x' hx'
  set c := P (Fin.init τ', σ (τ', x'))
  -- The chain `c` has parameters `Fin.init τ'`, so `c = (c.1, Fin.init τ', c.2.2)`.
  have hcmem : (c.1, Fin.init τ', c.2.2) ∈ D.paramChains Γ I k := by
    rw [← hτ]
    exact hmem
  have h := D.mem_pieceChains_snoc.2 ⟨hcmem, hI (hτ' _ (mem_univ _)), hFm, hF1⟩
  rwa [Fin.snoc_init_self] at h

section Param

variable {P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)}

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The parameters of a chain with parameters in `I` lie in `I`. -/
theorem param_mem_of_mem_pieceChains {I : Set ℝ} {k : ℕ} {x : Chains M k}
    (hx : x ∈ D.pieceChains P I k) (j : Fin k) : x.2.1 j ∈ I :=
  (D.mem_pieceChains_iff.1 hx j).1

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The parameters of the first `k` boxes of a chain `(x₀, snoc τ s, snoc p q)` through `k + 1`
boxes with parameters in `I` lie in `I`. -/
theorem param_mem_of_snoc_mem_pieceChains {I : Set ℝ} {k : ℕ} {x₀ : M} {τ : Fin k → ℝ}
    {s : ℝ} {p : Fin k → M × M} {q : M × M}
    (hx : (x₀, (Fin.snoc τ s : Fin (k + 1) → ℝ), (Fin.snoc p q : Fin (k + 1) → M × M)) ∈
      D.pieceChains P I (k + 1)) (j : Fin k) : τ j ∈ I :=
  D.param_mem_of_mem_pieceChains (D.mem_pieceChains_snoc.1 hx).1 j

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The parameters of the first `k` boxes of a chain `(x₀, snoc τ s, snoc p q)` through `k + 1`
boxes with parameters in `I` form a point of `I' ^ k`, for any `I'` containing `I`. -/
theorem param_mem_pi_of_snoc_mem_pieceChains {I I' : Set ℝ} {k : ℕ} {x₀ : M}
    {τ : Fin k → ℝ} {s : ℝ} {p : Fin k → M × M} {q : M × M}
    (hx : (x₀, (Fin.snoc τ s : Fin (k + 1) → ℝ), (Fin.snoc p q : Fin (k + 1) → M × M)) ∈
      D.pieceChains P I (k + 1)) (hI : I ⊆ I') : τ ∈ univ.pi fun _ ↦ I' :=
  fun j _ ↦ hI (D.param_mem_of_snoc_mem_pieceChains hx j)

end Param

/-- **The chain of the first `k + 1` pieces, for the data before the update.** For a chain `c`
through the first `k + 2` boxes with box parameters in `I`, for the data
`D.updateBox (k + 1) ρ r T` and the discs `Γ` with the disc of box `k + 1` replaced by `Γ₁`, the
chain `c.init` of its first point and first `k + 1` pieces lies in `D.paramChains Γ I (k + 1)`:
these chains see neither box `k + 1` nor its disc. -/
theorem init_mem_paramChains_of_mem_paramChains_updateBox {I : Set ℝ} {k : ℕ} {ρ r T : ℝ}
    {Γ₁ : M → (Fin (k + 1) → ℝ) → (Fin (k + 1) → M × M) → ℝ → (D.B (k + 1)).unstable →
      (D.B (k + 1)).stable}
    {c : Chains M (k + 2)}
    (hc : c ∈ (D.updateBox (k + 1) ρ r T).paramChains (Function.update Γ (k + 1) Γ₁) I (k + 2)) :
    c.init ∈ D.paramChains Γ I (k + 1) := by
  have hpre : c.init ∈ (D.updateBox (k + 1) ρ r T).paramChains
      (Function.update Γ (k + 1) Γ₁) I (k + 1) :=
    ((D.updateBox (k + 1) ρ r T).mem_pieceChains_succ.1 hc).1
  rwa [(D.updateBox (k + 1) ρ r T).paramChains_update_of_le _ le_rfl,
    D.paramChains_updateBox _ _ _ le_rfl] at hpre

/-- **The first `k + 1` pieces of a chain through `k + 2` boxes, for the data before the
update.** A chain `(x₀, snoc τ b, snoc p q)` through the first `k + 2` boxes with box parameters
in `I`, for the data `D.updateBox (k + 1) ρ r T` and the discs `Γ` with the disc of box `k + 1`
replaced by `Γ₁`, has its first point and first `k + 1` pieces in `D.paramChains Γ I (k + 1)`.
This is `BoxChainData.init_mem_paramChains_of_mem_paramChains_updateBox` for a chain written
with `Fin.snoc`. -/
theorem mem_paramChains_of_snoc_mem_paramChains_updateBox {I : Set ℝ} {k : ℕ} {ρ r T : ℝ}
    {Γ₁ : M → (Fin (k + 1) → ℝ) → (Fin (k + 1) → M × M) → ℝ → (D.B (k + 1)).unstable →
      (D.B (k + 1)).stable}
    {x₀ : M} {τ : Fin (k + 1) → ℝ} {p : Fin (k + 1) → M × M} {b : ℝ} {q : M × M}
    (hx : (x₀, (Fin.snoc τ b : Fin (k + 2) → ℝ), (Fin.snoc p q : Fin (k + 2) → M × M)) ∈
      (D.updateBox (k + 1) ρ r T).paramChains (Function.update Γ (k + 1) Γ₁) I (k + 2)) :
    (x₀, τ, p) ∈ D.paramChains Γ I (k + 1) := by
  rw [← Chains.init_snoc x₀ τ b p q]
  exact D.init_mem_paramChains_of_mem_paramChains_updateBox hx

end BoxChainData

end SymplecticGeometry

end
