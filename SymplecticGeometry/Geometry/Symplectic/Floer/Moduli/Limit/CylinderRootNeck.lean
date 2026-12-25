/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Basic
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Energy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.NeckPoint
import TauCeti.MeasureTheory.Integral.IntegrableOn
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
* `exists_isUniformFloerData_closedBall_forall_isBubbleLevel_cylinderMap`: data uniform over a
  closed ball about `0` whose interior holds `Z`, at parameters of the shifted cylinders, together
  with, along any subsequence and for any level at `z ∈ Z` of these rescalings, the regularity and
  the Floer equation of the shifted cylinders and the three bounds above, for these data. The
  next two theorems, and the attachment of the roots in
  `SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Attachment`,
  start from it;
* `exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_cylinderMap`: there is
  `δ₀ > 0` such that, along any subsequence and for any level at `z ∈ Z` of these rescalings
  whose unit disc keeps the mass `m z` up to a gap `η < δ ≤ δ₀`, the necks between the limit and
  the level carry vanishing energy. This is the hypothesis `hneck₀` of
  `TauCeti.SmoothTwoForm.IsBubbleTree.exists_eq_sum_integral_of_tendsto` at the centres `0` and
  the scales `1`.
* `exists_pos_forall_tendsto_of_isBubbleLevel_cylinderMap`: below the same kind of threshold,
  points `yₖ → z` in the neck between the limit and such a level, whose readings at the level
  tend to infinity, have values tending to the limit `q'` of the level at `∞`.

## Proof

The outer collars and the annulus are bounded by the library's
`TauCeti.SmoothTwoForm.IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Basic.lean`), for the
energy densities of the `uₖ` and of `v`. The masses are a hypothesis of the
theorem on the trees; the energy density of `v` has period one in `t` and is integrable over the
strip, so it is integrable near `z`
(`TauCeti.SmoothTwoForm.integrableAtFilter_floerEnergyDensity_of_periodic`); and the energy
densities of the `uₖ` are continuous and nonnegative, as those of solutions of the Floer
equation for the data of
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
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_zero_one`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Energy.lean`), fed with
the three bounds above. Its data are `σ.cylinderJ φ`, `0` and `σ.cylinderKt φ` at the parameters
`rₖ`, uniform over `C × D` for a closed ball `D` about `0` whose interior holds `Z`
(`exists_isUniformFloerData_closedBall_forall_eventually_contMDiffOn_cylinderMap`, which gives
the regularity and the Floer equation of the shifted cylinders too), with the open ball, which
holds `z`, as the domain. These data, with the level and the three bounds written for them, are
`exists_isUniformFloerData_closedBall_forall_isBubbleLevel_cylinderMap`, which the library's
`exists_pos_forall_lt_forall_strictMono_tendsto_nhdsNE_of_isBubbleLevel_cylinderMap`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/CylinderBubbleTree/Attachment.lean`)
uses too.

The limit of the values in the neck is the library's
`IsNondegenerate.exists_pos_forall_tendsto_of_isBubbleLevel_zero_one`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/NeckPoint.lean`), for the same data
and the same three bounds, as in the proof of the library's
`Floer.JHSimplex.exists_pos_forall_tendsto_of_isBubbleLevel_onePoint`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/SphereRootNeck.lean`) for spheres.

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
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
      [NormedAddCommGroup F] [NormedSpace ℝ F]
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
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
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
    exact (x k).continuous_floerEnergyDensity_cylinderKt_cylinderMap φ (r k) (i k) (c k)
  have hnn (k : ℕ) (y : ℝ × ℝ) : 0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
      (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2)) y := by
    rw [← hKt k]
    exact σ.floerEnergyDensity_nonneg_of_isComplexLinearMap_cylinderJ φ
      ((x k).isComplexLinearMap_cylinderJ_perturbedMFDeriv_cylinderKt φ (i k) (hr' k) y)
  have hint (k : ℕ) (y : ℝ × ℝ) (R : ℝ) : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2))
      (fun w ↦ (x k).cylinderMap (i k) (c k + w.1, w.2))) (ball y R) :=
    (hcont k).continuousOn.integrableOn_ball
  have hloc : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))) (ball z r) ∧
      0 ≤ᵐ[volume.restrict (ball z r)] ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) :=
    .of_forall fun r ↦ .of_forall fun k ↦ ⟨hint (χ k) z r, .of_forall (hnn (χ k))⟩
  -- The energy density of the limit has period one in `t`, so it is integrable near `z`.
  have hf := ω.integrableAtFilter_floerEnergyDensity_of_periodic (fun _ _ ↦ rfl)
    (σ.flowLineHamiltonian_add_one _) hvper hvint (hZ hz).2
  have hmz := (hm z hz).mono fun _ h ↦ h.comp hχ.tendsto_atTop
  have hcen : Tendsto s' atTop (𝓝 z) := hc.tendsto_center
  have hscale : Tendsto ε' atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hc.tendsto_scale
  obtain ⟨hout, hann⟩ :=
    hc.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball hf hmz hloc
  refine ⟨hout, fun η δ hmη hηδ ↦ hann hmη hηδ, ?_⟩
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
    (.of_forall fun k ↦ (((x (χ (ψ (ψ' k)))).contMDiff_cylinderMap_comp_add (i (χ (ψ (ψ' k))))
      (c (χ (ψ (ψ' k))))).mdifferentiable (by simp)).mdifferentiableOn)
    (.of_forall fun _ ↦ mapsTo_univ _ _) (mapsTo_univ _ _)
  simpa only [comp_apply, hKt, zero_add, one_smul, one_mul, mul_zero] using this

/-- **Uniform data and the root-neck bounds in parametric form, for shifted cylinders.** Let
`e : M → F` be `C¹` and injective, and let the trajectories `x_k`, the map `v`, the finite set `Z`
and the masses `m` be as in `eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap`. Write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)`. There are a compact set `C` of parameters, a map
`φ` from the parameters to the simplex, parameters `r_k ∈ C` at which the Hamiltonian
`σ.cylinderKt φ r_k` at `(s, t)` is that along the flow line of the cylinder `i_k` at
`(c_k + s, t)`, a radius `S` with `Z ⊆ ball 0 S`, and constants `c'`, `B` and a set `W` such
that the data `σ.cylinderJ φ`, `0`, `σ.cylinderKt φ` satisfy `IsUniformFloerData` on `W` over the
window `C × closedBall 0 S`, and such that for every subsequence `χ`, every `z ∈ Z` and every
level of the rescalings `w ↦ u_{χ k}(0 + 1 • w)` at `z`, for the Hamiltonians along the flow
lines and a structure `J₀`:

* the same level is one for the Hamiltonians `σ.cylinderKt φ r_{χ k}`;
* on `ball 0 S`, eventually in `k`, the `u_{χ k}` are `C³` and solve the Floer equation for the
  data `σ.cylinderJ φ r_{χ k}`, `σ.cylinderKt φ r_{χ k} dt`;
* the bounds of `eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap` on the outer
  collars, the annulus and the inner collars hold for the energies of these data.

These are the data and the hypotheses on the maps and the neck that the library's parametric
theorems on the neck between the identity rescaling and a level take, such as
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_zero_one`;
the data do not depend on the subsequence or the level. -/
theorem exists_isUniformFloerData_closedBall_forall_isBubbleLevel_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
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
    ∃ (C : Set (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n))
      (r : ℕ → Fin (n + 1) → ℝ) (S c' B : ℝ) (W : Set ((Fin (n + 1) → ℝ) × (ℝ × ℝ))),
      IsCompact C ∧ (∀ k, r k ∈ C) ∧
      (∀ k, σ.cylinderKt φ (r k) =
        fun w ↦ σ.flowLineHamiltonian ((x k).flowLine (i k)) (c k + w.1, w.2)) ∧
      (Z : Set (ℝ × ℝ)) ⊆ ball 0 S ∧
      σ.isNondegenerate.IsUniformFloerData e (σ.cylinderJ φ) (fun _ _ _ ↦ 0) (σ.cylinderKt φ) W
        C (closedBall 0 S) c' B ∧
      ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z →
      ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
        ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
        J₀ e (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z ε' s' Z' v' q' m' a →
      SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun k ↦ σ.cylinderKt φ (r (χ k)))
        J₀ e (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (fun _ ↦ 0)
        (fun _ ↦ 1) z ε' s' Z' v' q' m' a ∧
      (∀ᶠ k in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3
        (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) (ball (0 : ℝ × ℝ) S)) ∧
      (∀ᶠ k in atTop, ∀ w ∈ ball (0 : ℝ × ℝ) S,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (σ.cylinderJ φ (r (χ k)) w ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (σ.cylinderKt φ (r (χ k)))
          (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) w).toLinearMap) ∧
      (∀ η' > 0, ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ k in atTop,
        ∫ w in {w : ℂ | ρ / 2 ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
            ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 3 * ρ / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (r (χ k)))
            (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
            (equivRealProdCLM w) < η') ∧
      (∀ ⦃η δ : ℝ⦄, m z ≤ a + η → η < δ → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ k in atTop,
        ∫ w in {w : ℂ | 2 * ε' k ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
            ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 2 * ρ},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (r (χ k)))
            (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
            (equivRealProdCLM w) < δ) ∧
      (∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ k in atTop,
        ∫ w in {w : ℂ | R * ε' k / 2 ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
            ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 3 * (R * ε' k) / 2},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.cylinderKt φ (r (χ k)))
            (fun w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
            (equivRealProdCLM w) < η') := by
  -- A parametrization of the simplex, parameters of the shifted cylinders in a compact set `C`,
  -- and data uniform over `C × D` for a closed ball `D` about `0` whose interior holds `Z`. Along
  -- any subsequence, the Hamiltonians of the shifted cylinders are those of the data at the
  -- parameters, and the shifted cylinders are smooth solutions of the Floer equation for them.
  obtain ⟨C, φ, r, S, c', B, W, hC, hrC, -, hKt, hS, hF, hreg⟩ :=
    exists_isUniformFloerData_closedBall_forall_eventually_contMDiffOn_cylinderMap (x := x) he i c
      Z
  refine ⟨C, φ, r, S, c', B, W, hC, hrC, hKt, hS, hF,
    fun χ hχ z hz J₀ ε' s' Z' v' q' m' a hl ↦ ?_⟩
  obtain ⟨hout, hann, hin⟩ :=
    eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap he.continuous he_inj hZ hvper
      hvint hm hχ hz hl
  obtain ⟨hK, hu, hfl, -⟩ := hreg χ
  exact ⟨hK ▸ hl, hu, hfl, by simpa only [hKt] using hout,
    fun η δ hmη hηδ ↦ by simpa only [hKt] using hann hmη hηδ, by simpa only [hKt] using hin⟩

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
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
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
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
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
  obtain ⟨C, φ, r, S, _, _, _, hC, hrC, hKt, hS, hF, hbd⟩ :=
    exists_isUniformFloerData_closedBall_forall_isBubbleLevel_cylinderMap he he_inj hZ hvper
      hvint hm
  obtain ⟨δ₀, hδ₀, hneck⟩ :=
    σ.isNondegenerate.exists_pos_forall_eventually_setIntegral_neck_lt_of_isBubbleLevel_zero_one
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S) hF
  refine ⟨δ₀, hδ₀, fun χ hχ z hz J₀ ε' s' Z' v' q' m' a hc η δ hmη hηδ hδ η' hη' ↦ ?_⟩
  obtain ⟨hc', hu, hfl, hout, hann, hin⟩ := hbd hχ hz hc
  simpa only [hKt] using hneck (p := fun k ↦ r (χ k)) (U := ball 0 S) hc' hδ
    (.of_forall fun k ↦ hrC (χ k)) isOpen_ball ball_subset_closedBall (hS hz) hu hfl hout
    (hann hmη hηδ) hin η' hη'

/-- **Points in the neck between the limit and a root level, for shifted cylinders, tend to the
level's value at `∞`.** Let `e : M → F` be `C¹` and injective, and let the trajectories `x_k`, the
map `v`, the finite set `Z` and the masses `m` be as in
`eventually_setIntegral_annulus_lt_of_isBubbleLevel_cylinderMap`. Write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` and
`K_k (s, t) = σ.flowLineHamiltonian ((x_k).flowLine i_k) (c_k + s, t)`. There is `δ₀ > 0` with
the following property. Let `χ` be a subsequence, `z ∈ Z`, and let a level of the
rescalings `w ↦ u_{χ k}(0 + 1 • w)` at `z` have scales `ε'ₖ`, centres `s'ₖ`, limit `q'` at `∞`
and unit-disc energy `a`, for the energies of the data `0`, `K_{χ k} dt` and a structure `J₀`.
If `m z ≤ a + η` for some `η < δ` with `δ ≤ δ₀`, then every sequence of points `yₖ → z` with
`‖(ε'ₖ)⁻¹ • (yₖ - s'ₖ)‖ → ∞`, points of the neck between `u` and the level, has
`e (u_{χ k} yₖ) → e q'`.

This is the counterpart for shifted cylinders of
`Floer.JHSimplex.exists_pos_forall_tendsto_of_isBubbleLevel_onePoint`. The threshold `δ₀` does
not depend on `J₀`, the subsequence, the level or the points. -/
theorem exists_pos_forall_tendsto_of_isBubbleLevel_cylinderMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1} {β
        : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)} {x : (k : ℕ) →
        Trajectory σ γx (γy k) (β k)}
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
      ∀ ⦃η δ : ℝ⦄, m z ≤ a + η → η < δ → δ ≤ δ₀ → ∀ ⦃y : ℕ → ℝ × ℝ⦄,
      Tendsto y atTop (𝓝 z) → Tendsto (fun k ↦ ‖(ε' k)⁻¹ • (y k - s' k)‖) atTop atTop →
      Tendsto (fun k ↦ e ((x (χ k)).cylinderMap (i (χ k)) (c (χ k) + (y k).1, (y k).2)))
        atTop (𝓝 (e q')) := by
  -- A parametrization of the simplex, parameters of the shifted cylinders in a compact set `C`,
  -- and data uniform over `C × D` for a closed ball `D` about `0` whose interior holds `Z`.
  obtain ⟨C, φ, r, S, _, _, _, hC, hrC, -, hS, hF, hbd⟩ :=
    exists_isUniformFloerData_closedBall_forall_isBubbleLevel_cylinderMap he he_inj hZ hvper
      hvint hm
  obtain ⟨δ₀, hδ₀, hneck⟩ :=
    σ.isNondegenerate.exists_pos_forall_tendsto_of_isBubbleLevel_zero_one
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S) hF
  refine ⟨δ₀, hδ₀, fun χ hχ z hz J₀ ε' s' Z' v' q' m' a hl η δ hmη hηδ hδ y hy hy' ↦ ?_⟩
  obtain ⟨hl', hu, hfl, hout, hann, hin⟩ := hbd hχ hz hl
  exact hneck (p := fun k ↦ r (χ k))
    (u := fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2)) hl' hδ
    (.of_forall fun k ↦ hrC (χ k)) isOpen_ball ball_subset_closedBall (hS hz) hu hfl hout
    (hann hmη hηδ) hin hy hy'

end SymplecticGeometry.Floer.Trajectory

end
