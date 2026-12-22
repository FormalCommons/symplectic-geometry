/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck
import SymplecticGeometry.Geometry.Symplectic.Floer.Rescaling.Tree.Gap

/-!
# Bubble trees with small neck energy at all the bubbling points of a family

`SymplecticGeometry/Geometry/Symplectic/Floer/Rescaling/Tree/Gap.lean` gives, for Floer solutions
of a family of data at converging parameters, a threshold `η₁ > 0` such that every gap
`η ∈ (0, η₁]` is the mass gap of bubble trees at all the points of a finite set `Z` of bubbling
points, along one subsequence. The file
`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck.lean` shows that a
bubble tree of such solutions with mass gap `η < δ` has neck energy below `δ`. This file puts the
two together.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTreeNeck_parametric`: there
  is `η₁ > 0` such that, for every threshold `δ` and every gap `η` with `0 < η ≤ η₁` and `η < δ`,
  one subsequence carries, at every point of `Z`, a bubble tree with mass gap `η` and neck energy
  below `δ` (`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`).

## Proof

The subsequence and the trees are those of
`IsNondegenerate.exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric`.
Each tree has root scales `1` and root centres `0` at a point `z` of the open set `U` on which the
solutions are defined, so `IsBubbleTree.isBubbleTreeNeck_of_parametric` applies to it, with the
neighbourhood `U` of `z` and the neighbourhood `W` of `(p₀, z)` on which the data are of class
`C²`. Its tameness hypothesis holds for all large `n`, since the parameters eventually lie in the
neighbourhood `C` of `p₀` on which the structures are tamed by `ω`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree) and Section 4.7 (the soft rescaling).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {Ks Kt : P → ℝ × ℝ → M → ℝ} {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Bubble trees with small neck energy at all the bubbling points at once, for a family of
data.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric`,
there is `η₁ > 0` such that for every threshold `δ` and every gap `η` with `0 < η ≤ η₁` and
`η < δ` there is one subsequence `φ` along which every point `z` of the finite set `Z` of bubbling
points carries a bubble tree of mass `m z` with mass gap `η` and neck energy below `δ`
(`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`), for the structure `J₀ = J_{p₀}(z, ·)` frozen at `z`
and the energies of the data at the parameters `p_{φ n}`. The underlying bubble trees are given by
`IsBubbleTreeNeck.isBubbleTree`. -/
theorem exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTreeNeck_parametric
    (hω : ω.IsNondegenerate)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))}
    {C : Set P} {p₀ : P} {U : Set (ℝ × ℝ)} (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hU : IsOpen U)
    (hCU : C ×ˢ U ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ U → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ D, IsCompact D → D ⊆ U → ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {p : ℕ → P} (hp : Tendsto p atTop (𝓝 p₀)) {u : ℕ → ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    {m f : ℝ × ℝ → ℝ} (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
      (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) U)
    (hZU : ↑Z ⊆ U)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p₀ z x v = J₀ x v)
    (hf : IntegrableOn f (U \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ η₁ > 0, ∀ ⦃δ η : ℝ⦄, 0 < η → η ≤ η₁ → η < δ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z,
      ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J p₀ z x v = J₀ x v) ∧
        IsBubbleTreeNeck ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e η δ (u ∘ φ)
          (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  obtain ⟨η₁, hη₁, htree⟩ :=
    hω.exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric he he_inj
      hW hC hU hCU hJ hXs hXt hJt hJc hB hp hu hfl hint hZU hJ₀ hf hm hm₀
  refine ⟨η₁, hη₁, fun δ η hη hηη₁ hηδ ↦ ?_⟩
  obtain ⟨φ, hφ, hT⟩ := htree hη hηη₁
  have hpφ : Tendsto (p ∘ φ) atTop (𝓝 p₀) := hp.comp hφ.tendsto_atTop
  refine ⟨φ, hφ, fun z hz ↦ ?_⟩
  obtain ⟨J₀, hJ₀z, hTz⟩ := hT z hz
  refine ⟨J₀, hJ₀z, ?_⟩
  -- The tree at `z` is rooted at `0 + 1 • z = z`, inside the open set `U`.
  exact hTz.isBubbleTreeNeck_of_parametric (p := p ∘ φ) (J := fun n ↦ J (p (φ n))) (c₀ := z)
    hηδ (.of_forall fun _ ↦ one_pos) tendsto_const_nhds (by simp) hpφ hω
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt) he_inj
    (hW.mem_nhds (hCU ⟨mem_of_mem_nhds hC, hZU hz⟩)) (fun x ↦ (hXs x).continuousOn)
    (fun x ↦ (hXt x).continuousOn) (hU.mem_nhds (hZU hz))
    ((hpφ.eventually hC).mono fun n hn y hy x ↦ hJt _ hn y hy x)
    (fun n ↦ (hu (φ n)).mdifferentiableOn (by simp)) (fun n ↦ hfl (φ n)) (fun n ↦ hint (φ n))

end TauCeti.SmoothTwoForm.IsNondegenerate

end
