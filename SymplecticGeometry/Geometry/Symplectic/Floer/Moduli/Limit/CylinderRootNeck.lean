/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Basic
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Energy
import SymplecticGeometry.MeasureTheory.Integral.ConcentrationAnnulus
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Energy of the neck between the limit cylinder and the root level of a bubble tree

The bubble trees of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Basic` sit at the
bubbling points `z ∈ Z` of shifted cylinder maps `uₖ` that converge off `Z` to a map `v` and
concentrate a mass `m z` at `z`. Their root level is a level of the rescalings at centres `0` and
scales `1` at `z`, with scales `ε'ₖ → 0` and centres `s'ₖ → z`. Its parent is not a level of the
tree but the sequence `uₖ` itself, and `TauCeti.SmoothTwoForm.IsBubbleTreeNeck` does not bound the
energy of the neck between `v` and this root level. This file does, with the identity rescaling
as the outer one: for annuli of `ℂ` about `s'ₖ`, read through `Complex.equivRealProdCLM`, the
energy of `uₖ` is small on the outer collars `r / 2 ≤ |w - s'ₖ| ≤ 3 r / 2` for small `r`, less
than a threshold `δ` on the annulus `2 ε'ₖ ≤ |w - s'ₖ| ≤ 2 ρ` for small `ρ` when the mass `m z`
exceeds the energy of the unit disc of the level by less than `δ`, and small on the inner
collars `R ε'ₖ / 2 ≤ |w - s'ₖ| ≤ 3 R ε'ₖ / 2` for large `R`. From these three bounds it follows,
below a threshold `δ₀` fixed in advance, that the energy of the necks `R ε'ₖ ≤ |w - s'ₖ| ≤ r`
tends to `0` for large `R` and then small `r`.

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap`: for trajectories, a limit
  and masses as in
  `exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_cylinderMap`, along any
  subsequence and for any level at `z ∈ Z` of the rescalings at centres `0` and scales `1`, the
  three bounds above on the outer collars, the annulus and the inner collars;
* `exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_and_annulus_cylinderMap`:
  the trees of
  `exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_cylinderMap`, along the
  same subsequence, together with these three bounds at every level of the rescalings at centres
  `0` and scales `1` at each point of `Z`, such as the root level of the tree there;
* `exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_cylinderMap`: there is
  `δ₀ > 0` such that, along any subsequence and for any level at `z ∈ Z` of these rescalings
  whose unit disc keeps the mass `m z` up to a gap `η < δ ≤ δ₀`, the necks between the limit and
  the level carry vanishing energy. This is the hypothesis `hneck₀` of
  `TauCeti.SmoothTwoForm.IsBubbleTree.exists_eq_sum_integral_of_tendsto` at the centres `0` and
  the scales `1`.

## Proof

The outer collars and the annulus are bounded by
`MeasureTheory.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball` and
`MeasureTheory.eventually_setIntegral_annulus_lt_of_setIntegral_ball_eq`
(`SymplecticGeometry/MeasureTheory/Integral/ConcentrationAnnulus.lean`), at the centres `0` and the
scales `1`, for the energy densities of the `uₖ` and of `v`. The masses are a hypothesis of the
theorem on the trees; the energy density of `v` has period one in `t` and is integrable over the
strip, so it is integrable near `z`; and the energy densities of the `uₖ` are continuous and
nonnegative, as those of solutions of the Floer equation for the data of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderData`.

The inner collars come from
`TauCeti.SmoothTwoForm.IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop`,
which needs the energy densities of the rescaled maps to converge off the bubbling points of the
level. The data of the `uₖ` are `σ.cylinderKt φ rₖ` at parameters `rₖ` in a compact set, which
need not converge along the given subsequence. Every subsequence has a further one along which
they do, and along it
`TauCeti.SmoothTwoForm.IsBubbleLevel.tendstoLocallyUniformlyOn_floerEnergyDensity_of_tendsto`
gives the convergence of the densities, since the centres of the level converge to `z` and its
scales tend to `0`. Tau Ceti's subsequence principle
`TauCeti.tendstoLocallyUniformlyOn_of_forall_exists_subseq` then gives it along the whole
subsequence.

The vanishing of the neck energy is the library's
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_floer_nested_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Energy.lean`) about the
centres `s'ₖ`, with the outer scales `1` and the ratios `ε'ₖ`, fed with the three bounds above. Its
data are `σ.cylinderJ φ`, `0` and `σ.cylinderKt φ` at the parameters `rₖ`, uniform over `C × D`
for a closed ball `D` about `0` whose interior holds `Z`
(`Floer.JHSimplex.exists_isUniformFloerData_cylinderJ_cylinderKt`), with the open ball for the
domains. These choices, and the argument that the annuli eventually lie in that ball, follow the
proof of the library's
`exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_tendsto_cylinderMap`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/CylinderBubbleTree/Attachment.lean`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the soft rescaling) and the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold

open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {p : DiscCappedOrbit ω (σ.vertexH 0)} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

omit [NormedSpace ℝ F] in
/-- **The neck between the limit and a root level, for shifted cylinders.** Let `e : M → F` be
continuous and injective, and let the trajectories `x_k`, the map `v`, the finite set `Z` and the
masses `m` be as in `exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_cylinderMap`
(neither the convergence of the starting points nor the positivity of the masses is needed). Write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)`. Let `χ` be a subsequence, `z ∈ Z`, and let a
level of the rescalings `w ↦ u_{χ k}(0 + 1 • w)` at `z` have scales `ε'ₖ`, centres `s'ₖ` and
unit-disc energy `a`, for the energies of the data `0`, `K_{χ k} dt` and a structure `J₀`. Then,
for annuli of `ℂ` about `s'ₖ`, read through `Complex.equivRealProdCLM`:

* for every `η' > 0` and small `r > 0`, the annuli `r / 2 ≤ |w - s'ₖ| ≤ 3 r / 2` eventually carry
  energy less than `η'`;
* if `m z ≤ a + η` and `η < δ`, then for small `ρ > 0` the annuli `2 ε'ₖ ≤ |w - s'ₖ| ≤ 2 ρ`
  eventually carry energy less than `δ`;
* for every `η' > 0` and large `R`, the annuli `R ε'ₖ / 2 ≤ |w - s'ₖ| ≤ 3 R ε'ₖ / 2` eventually
  carry energy less than `η'`.

These are the bounds of `TauCeti.SmoothTwoForm.IsSmallNeck`, the condition of `IsBubbleTreeNeck`
at each pair, for the pair formed by the identity rescaling, as the outer level, and the given
level. -/
theorem eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap
    (he : Continuous e) (he_inj : Injective e)
    {q : ℕ → DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {x : (k : ℕ) → Trajectory σ p (q k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y)))
    {χ : ℕ → ℕ} (hχ : StrictMono χ) {z : ℝ × ℝ} (hz : z ∈ Z)
    {J₀ : SmoothAlmostComplexStructure I M} {ε' : ℕ → ℝ} {s' : ℕ → ℝ × ℝ} {Z' : Finset (ℝ × ℝ)}
    {v' : ℝ × ℝ → M} {q' : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}
    (hc : SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0)
      (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
      J₀ e (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
      (fun _ ↦ 1) z ε' s' Z' v' q' m' a) :
    (∀ η' > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
      ∫ w in {w : ℂ | r / 2 ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
          ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 3 * r / 2},
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (equivRealProdCLM w) < η') ∧
    (∀ ⦃η δ : ℝ⦄, m z ≤ a + η → η < δ → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ k in atTop,
      ∫ w in {w : ℂ | 2 * ε' k ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
          ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 2 * ρ},
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (equivRealProdCLM w) < δ) ∧
    (∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ k in atTop,
      ∫ w in {w : ℂ | R * ε' k / 2 ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
          ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 3 * (R * ε' k) / 2},
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (equivRealProdCLM w) < η') := by
  -- A parametrization of the simplex, smooth on an open set and onto from a compact subset, and
  -- parameters of the shifted cylinders.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  choose r hrC hr' hKt using fun k ↦ (x k).exists_mem_cylinderKt_eq hφC (i k) (c k)
  -- The energy densities of the shifted cylinders are continuous and nonnegative.
  have hcont (k : ℕ) : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
      (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2))) := by
    rw [← hKt k]
    exact σ.continuous_floerEnergyDensity_cylinderKt φ (r k)
      (((x k).contMDiff_cylinderMap_comp_add (i k) (c k)).of_le (by simp))
  have hnn (k : ℕ) (y : ℝ × ℝ) : 0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
      (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y := by
    rw [← hKt k]
    exact σ.floerEnergyDensity_nonneg_of_isComplexLinearMap_cylinderJ φ
      ((x k).isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt φ (i k) (hr' k) y)
  have hint (k : ℕ) (y : ℝ × ℝ) (R : ℝ) : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
      (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2))) (ball y R) :=
    ((hcont k).continuousOn.integrableOn_compact (isCompact_closedBall y R)).mono_set
      ball_subset_closedBall
  have hloc : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))) (ball z r) ∧
      0 ≤ᵐ[volume.restrict (ball z r)] ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) :=
    .of_forall fun r ↦ .of_forall fun k ↦ ⟨hint (χ k) z r, .of_forall (hnn (χ k))⟩
  -- The energy density of the limit has period one in `t`, so it is integrable near `z`.
  have hf : IntegrableAtFilter
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v) (𝓝 z) := by
    refine ⟨univ ×ˢ Ioo (-1) 1, prod_mem_nhds univ_mem
      (Ioo_mem_nhds (by linarith [(hZ hz).2.1]) (hZ hz).2.2), ?_⟩
    refine (integrableOn_prod_Ico_sub_add_of_periodic (μ := volume) (s := univ) (a := 0)
      (ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl)
        (σ.flowLineHamiltonian_add_one ℓ) hvper) (by rwa [zero_add])).mono_set ?_
    exact fun y hy ↦ ⟨mem_univ _, by simpa using Ioo_subset_Ico_self hy.2⟩
  have hmz := (hm z hz).mono fun _ h ↦ h.comp hχ.tendsto_atTop
  have hcen : Tendsto s' atTop (𝓝 z) := hc.tendsto_center
  have hscale : Tendsto ε' atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hc.tendsto_scale
  -- The general bounds at the centres `0` and the scales `1`, with `0 + 1 • z` and `1 * r`
  -- simplified.
  have h1 : ∀ᶠ _k : ℕ in atTop, (0 : ℝ) < 1 := .of_forall fun _ ↦ one_pos
  have hout := fun (g : ℕ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) z m ↦
    eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball (g := g) (f := f) (z := z)
      (m := m) (c := fun _ ↦ 0) (κ := fun _ ↦ 1)
  have hann := fun (g : ℕ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) z m ↦
    eventually_setIntegral_annulus_lt_of_setIntegral_ball_eq (g := g) (f := f) (z := z)
      (m := m) (c := fun _ ↦ 0) (κ := fun _ ↦ 1)
  simp only [zero_add, one_smul, one_mul, mul_one] at hout hann
  refine ⟨hout _ _ _ _ h1 hf hmz hloc hcen,
    fun η δ hmη hηδ ↦ hann _ _ _ _ h1 hf hmz hloc hcen hscale
      (by simpa only [zero_add, one_smul, one_mul] using hc.eventually_setIntegral_ball_eq) hmη hηδ,
      ?_⟩
  -- The inner collars: the energy densities of the rescaled maps converge off `Z'`, since every
  -- subsequence has a further one along which the parameters converge.
  have hinner := hc.eventually_setIntegral_annulus_lt_atTop
    (by simpa only [one_mul] using hc.tendsto_scale.eventually self_mem_nhdsWithin)
    (.of_forall fun R ↦ .of_forall fun k ↦ hint (χ k) _ _)
  simp only [zero_add, one_smul, one_mul, mul_zero] at hinner
  refine hinner (tendstoLocallyUniformlyOn_of_forall_exists_subseq
    (Finset.isClosed _).isOpen_compl.isLocallyClosed fun ψ hψ ↦ ?_)
  obtain ⟨r₁, hr₁C, ψ', hψ', hrψ⟩ := hC.tendsto_subseq fun k ↦ hrC (χ (ψ k))
  have hc' := hc.comp_strictMono (hψ.comp hψ')
  have hKtψ : (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k)))
      (c (χ k) + w.1, w.2)) ∘ (ψ ∘ ψ') = fun k ↦ σ.cylinderKt φ (r (χ (ψ (ψ' k)))) :=
    funext fun k ↦ (hKt _).symm
  rw [hKtψ] at hc'
  refine ⟨ψ', hψ', ?_⟩
  have := SmoothTwoForm.IsBubbleLevel.tendstoLocallyUniformlyOn_floerEnergyDensity_of_tendsto
    (Ks := fun _ _ _ ↦ 0) (Kt := σ.cylinderKt φ) (p := fun k ↦ r (χ (ψ (ψ' k)))) hc' hrψ
    (by simpa only [comp_def, zero_add, one_smul] using hcen.comp (hψ.comp hψ').tendsto_atTop)
    (by simpa only [comp_def, one_mul] using hscale.comp (hψ.comp hψ').tendsto_atTop)
    isCompact_univ (W := U ×ˢ univ) (prod_mem_nhds (hU.mem_nhds (hCU hr₁C)) univ_mem)
    (fun α _ ↦ (ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero α (n := 0)).continuousOn)
    (fun α _ ↦ (σ.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_cylinderKt (k := 0)
      (hφ.of_le (by simp)) α).continuousOn)
    he.continuousOn he_inj.injOn univ_mem
    (fun k ↦ (((x (χ (ψ (ψ' k)))).contMDiff_cylinderMap_comp_add (i (χ (ψ (ψ' k))))
      (c (χ (ψ (ψ' k))))).mdifferentiable (by simp)).mdifferentiableOn)
    (fun _ ↦ mapsTo_univ _ _) (mapsTo_univ _ _)
  simpa only [comp_apply, hKt, zero_add, one_smul, one_mul, mul_zero] using this

/-- **Bubble trees with small neck energy, and the neck at their roots, for shifted cylinders.**
Under the hypotheses of
`exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_cylinderMap`,
there is `η₁ > 0` such that for every threshold `δ` and every gap `η` with `0 < η ≤ η₁` and
`η < δ` there is one subsequence `χ` along which every `z ∈ Z` carries a bubble tree of mass `m z`
with mass gap `η` and neck energy below `δ`, as in that theorem, and along which every level at
`z` of the rescalings `w ↦ u_{χ k}(0 + 1 • w)`, with scales `ε'ₖ`, centres `s'ₖ` and unit-disc
energy `a`, satisfies the bounds of
`eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap` on the outer collars, the
annulus when `m z ≤ a + η`, and the inner collars, about `s'ₖ`. The root level of the tree at `z`
is such a level, and its unit condition is `m z ≤ a + η`. -/
theorem exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_and_annulus_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {q : ℕ → DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {x : (k : ℕ) → Trajectory σ p (q k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hℓ : Tendsto (fun k ↦ (x k).flowLine (i k) (c k)) atTop (𝓝 (ℓ 0)))
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ η₁ > 0, ∀ ⦃δ η : ℝ⦄, 0 < η → η ≤ η₁ → η < δ → ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z,
      SmoothTwoForm.IsBubbleTreeNeck ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (σ.J (ℓ.curve z.1)) e η δ
        (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z (m z) ∧
      ∀ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄
        ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
        SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
          (fun _ ↦ 1) z ε' s' Z' v' q' m' a →
        (∀ η' > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
          ∫ w in {w : ℂ | r / 2 ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
              ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 3 * r / 2},
            ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k)))
                (c (χ k) + w.1, w.2))
              (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
              (equivRealProdCLM w) < η') ∧
        (m z ≤ a + η → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ k in atTop,
          ∫ w in {w : ℂ | 2 * ε' k ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
              ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 2 * ρ},
            ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k)))
                (c (χ k) + w.1, w.2))
              (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
              (equivRealProdCLM w) < δ) ∧
        (∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ k in atTop,
          ∫ w in {w : ℂ | R * ε' k / 2 ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
              ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 3 * (R * ε' k) / 2},
            ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k)))
                (c (χ k) + w.1, w.2))
              (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
              (equivRealProdCLM w) < η') := by
  obtain ⟨η₁, hη₁, htree⟩ :=
    exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_cylinderMap he he_inj hℓ hZ
      hvper hvint hm hm₀
  refine ⟨η₁, hη₁, fun δ η hη hηη₁ hηδ ↦ ?_⟩
  obtain ⟨χ, hχ, hT⟩ := htree hη hηη₁ hηδ
  refine ⟨χ, hχ, fun z hz ↦ ⟨hT z hz, fun ε' s' Z' v' q' m' a hc ↦ ?_⟩⟩
  obtain ⟨houter, hannulus, hinner⟩ :=
    eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap he.continuous he_inj hZ hvper
      hvint hm hχ hz hc
  exact ⟨houter, fun hmη ↦ hannulus hmη hηδ, hinner⟩

/-- **No energy is lost in the neck between the limit and a root level, for shifted cylinders.**
Let `e : M → F` be `C¹` and injective, and let the trajectories `x_k`, the map `v`, the finite set
`Z` and the masses `m` be as in `eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap`.
Write `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)`. There is `δ₀ > 0` with the following
property. Let `χ` be a subsequence, `z ∈ Z`, and let a level of the rescalings
`w ↦ u_{χ k}(0 + 1 • w)` at `z` have scales `ε'ₖ`, centres `s'ₖ` and unit-disc energy `a`, for the
energies of the data `0`, `K_{χ k} dt` and a structure `J₀`. If `m z ≤ a + η` for some `η < δ`
with `δ ≤ δ₀`, then for every `η' > 0`, for large `R` and then small `r > 0`, the necks
`R ε'ₖ ≤ |w - s'ₖ| ≤ r` of `ℂ`, read through `Complex.equivRealProdCLM`, eventually carry energy
less than `η'`.

This is the hypothesis `hneck₀` of
`TauCeti.SmoothTwoForm.IsBubbleTree.exists_eq_sum_integral_of_tendsto` at the centres `0` and the
scales `1`, with `0 + 1 • s'ₖ`, `1 * ε'ₖ` and `r * 1` simplified. None of the soft-rescaling
hypotheses of Tau Ceti's neck theorem
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`
is taken: the bounds on the collars and on the annulus come from
`eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap`, the Floer equation and the
regularity of the `u_k` from the trajectories, and the annuli lie in a fixed ball about `0` that
holds `Z` once the centres `s'ₖ` are close to `z`. The threshold `δ₀` does not depend on `J₀`, the
subsequence or the level. -/
theorem exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {q : ℕ → DiscCappedOrbit ω (σ.vertexH (Fin.last n))} {x : (k : ℕ) → Trajectory σ p (q k)}
    {i : (k : ℕ) → Fin ((x k).domain.length + 1)} {c : ℕ → ℝ} {ℓ : SimplexFlowLine n}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) v y))) :
    ∃ δ₀ > 0, ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
        ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        J₀ e (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z ε' s' Z' v' q' m' a →
      ∀ ⦃η δ : ℝ⦄, m z ≤ a + η → η < δ → δ ≤ δ₀ →
      ∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
        ∫ w in {w : ℂ | R * ε' k ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
            ‖w - equivRealProdCLM.symm (s' k)‖ ≤ r},
          ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
            (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
            (equivRealProdCLM w) < η' := by
  -- A parametrization of the simplex, parameters of the shifted cylinders in a compact set `C`,
  -- and data uniform over `C × D` for a closed ball `D` about `0` whose interior holds `Z`.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  replace hφ : ContDiffOn ℝ 2 (fun r ↦ (φ r : Fin n → ℝ)) U := hφ.of_le (by simp)
  choose r hrC hr' hKt using fun k ↦ (x k).exists_mem_cylinderKt_eq hφC (i k) (c k)
  obtain ⟨S, hS⟩ := Z.finite_toSet.isBounded.subset_ball (0 : ℝ × ℝ)
  obtain ⟨c', B, hFU⟩ := σ.exists_isUniformFloerData_cylinderJ_cylinderKt hU hφ he
  have hF := hFU.mono hCU (subset_univ (closedBall (0 : ℝ × ℝ) S))
  obtain ⟨δ₀, hδ₀, hneck⟩ :=
    σ.isNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_floer_nested_parametric
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S) hF
  refine ⟨δ₀, hδ₀, fun χ hχ z hz J₀ ε' s' Z' v' q' m' a hc η δ hmη hηδ hδ η' hη' ↦ ?_⟩
  obtain ⟨hout, hann, hin⟩ :=
    eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap he.continuous he_inj hZ hvper
      hvint hm hχ hz hc
  -- For `ρ < R₀ / 3`, the annuli `|w - s'ₖ| ≤ 2 ρ` eventually lie in the ball `ball 0 S`.
  obtain ⟨R₀, hR₀, hR₀S⟩ := Metric.isOpen_iff.1 isOpen_ball z (hS hz)
  have hsub : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
      ∀ w ∈ {w : ℂ | 2 * (1 * ε' k) ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
        ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 2 * (ρ * 1)},
        equivRealProdCLM w ∈ ball (0 : ℝ × ℝ) S := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hR₀ three_pos)] with ρ hρ
    filter_upwards [hc.tendsto_center (ball_mem_nhds z (div_pos hR₀ three_pos))] with k hk w hw
    refine hR₀S ?_
    rw [mem_preimage, mem_ball] at hk
    rw [mem_ball]
    have h1 := (norm_equivRealProdCLM_sub_le w (s' k)).trans hw.2
    rw [← dist_eq_norm] at h1
    linarith [dist_triangle (equivRealProdCLM w) (s' k) z, hρ.2]
  have h := hneck (p := r ∘ χ)
    (u := fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
    (Ω := fun _ ↦ ball 0 S) (σ := s') (κ := fun _ ↦ 1) (ε'' := ε') hc.tendsto_scale
    (.of_forall fun _ ↦ one_pos) hδ (.of_forall fun k ↦ hrC (χ k))
    (.of_forall fun _ ↦ isOpen_ball) (.of_forall fun _ ↦ ball_subset_closedBall)
    (.of_forall fun k ↦
      (((x (χ k)).contMDiff_cylinderMap_comp_add (i (χ k)) (c (χ k))).of_le (by simp)).contMDiffOn)
    (.of_forall fun k y _ ↦
      (x (χ k)).isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt φ (i (χ k)) (hr' (χ k)) y)
    ?_ hsub ?_ ?_ η' hη'
  · simpa only [comp_apply, hKt, one_mul, mul_one] using h
  · simpa only [comp_apply, hKt, mul_one] using hout
  · filter_upwards [hann hmη hηδ] with ρ hρ
    simpa only [comp_apply, hKt, one_mul, mul_one] using hρ
  · simpa only [comp_apply, hKt, one_mul] using hin

end SymplecticGeometry.Floer.Trajectory

end
