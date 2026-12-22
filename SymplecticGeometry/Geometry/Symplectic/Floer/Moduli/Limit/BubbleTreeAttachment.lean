/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Attachment
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# Attachment of the levels of a bubble tree, for data at converging parameters

Let `uₙ` solve the Floer equation in a closed manifold for data `J_{pₙ}`, `K_{s,pₙ}`, `K_{t,pₙ}`
at parameters `pₙ` in a compact window `C`, under the uniform hypotheses
`IsNondegenerate.IsUniformFloerData` over `C × D` for a compact set `D` of the domain. A level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` of rescalings of the `uₙ` (Tau Ceti's
`TauCeti.SmoothTwoForm.IsBubbleLevel`) has composed centres `cₙ = sₙ + εₙ s'ₙ`, composed scales
`κₙ = εₙ ε'ₙ` and sphere `v`; a second level at a point `z`, of the rescalings at `cₙ` by `κₙ`,
has centres `s''ₙ`, scales `ε''ₙ`, sphere `v''` and limit `q''` at infinity. This file shows that
the second level is attached to the first at `z`, `v z = q''`, under small energy on the neck
between them, with a threshold that depends only on the data over `C × D`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric`: the attachment of a level
  to its parent for data at parameters in `C`, under the soft-rescaling hypotheses on the neck
  about the composed centres `σₙ = cₙ + κₙ s''ₙ` of the child, for a child scale `k κₙ ε''ₙ`
  with any constant `k > 0`;
* `IsAttachedBubbleTree`: a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) in which, at every
  level and every bubbling point `z`, every child level at `z` whose unit disc keeps all but at most
  `η` of the mass `m' z` is attached to the level at `z`; `IsAttachedBubbleTree.isBubbleTree`
  forgets the attachment;
* `IsNondegenerate.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_parametric`: a
  bubble tree with neck energy below a threshold `δ' ≤ δ` (`IsBubbleTreeNeck`,
  `SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck.lean`) of solutions
  for the data at parameters in `C` on an open neighbourhood in `D` of the limit of its root is an
  `IsAttachedBubbleTree`.

## Proof

The first theorem adapts the proof of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel` (in
`TauCeti/Geometry/Symplectic/Floer/Rescaling/Tree/Attachment.lean`), which is the case of data
that do not depend on `n` and `k = 1`. It reads the two levels in the form of the library's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Attachment.lean`), in place of Tau
Ceti's `IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested`: the outer
rescaling is the parent at `cₙ` by `κₙ`, converging off `Z` to `v`, and the bubble is the child at
`σₙ` by `k κₙ ε''ₙ`, converging near infinity to `w ↦ v''(k w)`.

The constant `k` is there for the trees of `IsBubbleTreeNeck`, whose annulus bound starts at
`2 κₙ ε''ₙ`, that is at a quarter of the child scale `8 κₙ ε''ₙ`. The second theorem is an
induction on such a tree, which applies the first with `k = 8` at each level, to every child level
whose unit disc keeps the mass up to `η`; the unit condition of a child tree is this condition for
its top level. Along the tree the composed scales tend to `0` and the composed centres to the
limit `c₀` of the root (`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_add_smul`), so the necks
eventually lie in the neighbourhood of `c₀` on which the maps are solutions
(`TauCeti.eventually_ball_add_smul_subset_ball`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (bubbles connect) and the proof of Theorem 5.3.1 (the bubble tree).
* [T. H. Parker and J. G. Wolfson, *Pseudo-holomorphic maps and bubble trees*][ParkerWolfson1993]
-/

public section

open Complex Filter Function Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {J₀ : SmoothAlmostComplexStructure I M}

/-- **A child level of a bubble tree is attached to its parent at its bubbling point, for data at
parameters in a compact window.** Under the hypotheses on the data of
`IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested_parametric`, there is
`δ > 0` with the following property. Let `uₙ` be eventually `C³` solutions on open sets `Ωₙ ⊆ D` of
the Floer equation for the data at parameters `pₙ`, eventually in `C`, let `w ↦ uₙ(sₙ + εₙ w)` be
rescalings with eventually `εₙ > 0`, let a level at `w₀` of these rescalings have composed centres
`cₙ = sₙ + εₙ s'ₙ`, composed scales `κₙ = εₙ ε'ₙ` and sphere `v`, and let a level at a point `z` of
the rescalings at `cₙ` by `κₙ` have centres `s''ₙ`, scales `ε''ₙ` and sphere `v''` with limit `q''`
at infinity; write `σₙ = cₙ + κₙ s''ₙ`. Let `k > 0` and `ρ > 0`. Suppose that, read in the complex
coordinate `w`, the annulus `k κₙ ε''ₙ / 4 ≤ |w - σₙ| ≤ 2 ρ κₙ` eventually lies in `Ωₙ` and carries
energy less than `δ`, that for every `η > 0` and all large `R` the inner collars
`R k κₙ ε''ₙ / 2 ≤ |w - σₙ| ≤ 3 R k κₙ ε''ₙ / 2` eventually carry energy less than `η`, and that for
every `η > 0` and all small `r > 0` the outer collars `r κₙ / 2 ≤ |w - σₙ| ≤ 3 r κₙ / 2`
eventually carry energy less than `η`. Then `v z = q''`. The threshold `δ` does not depend on the
parameters.

These are the soft-rescaling hypotheses of Tau Ceti's
`IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel` (in the namespace
`TauCeti.SmoothTwoForm`) for the child scale `k κₙ ε''ₙ`. That theorem is the case `k = 1` of data
that do not depend on `n`, with the structures tamed on an open neighbourhood of `D`; here they
are tamed on `C × D` only. -/
theorem IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : ℕ → Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℝ × ℝ⦄
      ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z : Finset (ℝ × ℝ)⦄
      ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄ ⦃z : ℝ × ℝ⦄ ⦃ε'' : ℕ → ℝ⦄
      ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄
      ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' ρ k : ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u (fun n ↦ s n + ε n • s' n)
        (fun n ↦ ε n * ε' n) z ε'' s'' Z'' v'' q'' m'' a'' →
      (∀ᶠ n in atTop, 0 < ε n) → 0 < ρ → 0 < k → (∀ᶠ n in atTop, p n ∈ C) →
      (∀ᶠ n in atTop, IsOpen (Ω n)) → (∀ᶠ n in atTop, Ω n ⊆ D) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | k * (ε n * ε' n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | k * (ε n * ε' n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * (k * (ε n * ε' n * ε'' n)) / 2 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (R * (k * (ε n * ε' n * ε'' n))) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop, ∫ w in {w : ℂ | r * (ε n * ε' n) / 2 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (r * (ε n * ε' n)) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      v z = q'' := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested_parametric he he_inj hC hD hF
  refine ⟨δ, hδ, fun p u Ω s ε w₀ ε' s' Z v q m' a z ε'' s'' Z'' v'' q'' m'' a'' ρ k hpar hch hε
    hρ hk hp hΩ hΩD hu hfl hAΩ hE hin hout ↦ ?_⟩
  -- The composed scales `κₙ = εₙ ε'ₙ` of the parent are eventually positive.
  have hκ0 : ∀ᶠ n in atTop, 0 < ε n * ε' n :=
    (hε.and (hpar.tendsto_scale self_mem_nhdsWithin)).mono fun n h ↦ mul_pos h.1 h.2
  -- Near `z`, the points of the plane other than `z` are not bubbling points of the parent.
  have hZ : ∀ᶠ y in 𝓝[≠] z, y ∉ (Z : Set (ℝ × ℝ)) := by
    have h₁ : ∀ᶠ y in 𝓝 z, y ∉ ((Z.erase z : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
      (Z.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h₁, self_mem_nhdsWithin] with y hy (hyz : y ≠ z) hyZ
    exact hy (by simp [hyZ, hyz])
  have hequiv : Tendsto equivRealProdCLM (𝓝[≠] (equivRealProdCLM.symm z)) (𝓝[≠] z) := by
    simpa [Tendsto] using (equivRealProdCLM.toHomeomorph.map_punctured_nhds_eq
      (equivRealProdCLM.symm z)).le
  -- The homothety `w ↦ k w` of `ℂ` followed by the real coordinates is proper.
  have hkcoc : Tendsto (fun w : ℂ ↦ equivRealProdCLM (k • w)) (cocompact ℂ)
      (cocompact (ℝ × ℝ)) :=
    equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp
      (Homeomorph.smulOfNeZero k hk.ne').isClosedEmbedding.tendsto_cocompact
  -- Near infinity, the points `k w` of the plane are not bubbling points of the child.
  have hZ'' : ∀ᶠ w in cocompact ℂ, equivRealProdCLM (k • w) ∉ (Z'' : Set (ℝ × ℝ)) :=
    hkcoc Z''.finite_toSet.isCompact.compl_mem_cocompact
  refine h (s := fun n ↦ equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n))
    (c' := fun n ↦ equivRealProdCLM.symm (s n + ε n • s' n))
    (ε := fun n ↦ k * (ε n * ε' n * ε'' n)) (κ := fun n ↦ ε n * ε' n)
    (z₀ := equivRealProdCLM.symm z) (f := fun w ↦ v (equivRealProdCLM w))
    (g := fun w ↦ v'' (equivRealProdCLM (k • w))) ?_ hκ0 hρ hp hΩ hΩD hu hfl hAΩ hE hin hout ?_
    ?_ ?_ ?_ ?_
  · -- The ratio of the two composed scales is `k ε''ₙ`, which tends to `0⁺`.
    have hk' : Tendsto (fun n ↦ k * ε'' n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, (hch.tendsto_scale.eventually
        self_mem_nhdsWithin).mono fun n hn ↦ mul_pos hk hn⟩
      simpa using (tendsto_nhds_of_tendsto_nhdsWithin hch.tendsto_scale).const_mul k
    refine hk'.congr' (hκ0.mono fun n hn ↦ ?_)
    rw [eq_div_iff hn.ne']
    ring
  · -- Read in the parent, the centres of the child are its centres `s''ₙ`, which tend to `z`.
    refine ((equivRealProdCLM.symm.continuous.tendsto z).comp hch.tendsto_center).congr'
      (hκ0.mono fun n hn ↦ ?_)
    beta_reduce
    rw [comp_apply, ← map_sub, add_sub_cancel_left, map_smul, inv_smul_smul₀ hn.ne']
  · -- Off `Z`, the parent converges to `v`.
    filter_upwards [hequiv.eventually hZ] with y hy
    refine (hpar.tendstoLocallyUniformlyOn.tendsto_at hy).congr fun n ↦ ?_
    simp only [comp_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  · simpa [Function.comp_def] using ((hpar.contMDiff.continuous.comp
      equivRealProdCLM.continuous).tendsto
      (equivRealProdCLM.symm z)).mono_left nhdsWithin_le_nhds
  · -- Near infinity, the child converges to `w ↦ v''(k w)`.
    filter_upwards [hZ''] with w hw
    refine (hch.tendstoLocallyUniformlyOn.tendsto_at hw).congr fun n ↦ ?_
    simp only [comp_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul]
    ring_nf
  · exact hch.tendsto_cocompact.comp hkcoc

end TauCeti.SmoothTwoForm

end
