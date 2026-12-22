/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Basic
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData
import SymplecticGeometry.Geometry.Symplectic.Floer.Rescaling.Tree.Gap

/-!
# Bubble trees at the bubbling points of a sequence of spheres over the simplex

Let `σ` be a family of Floer data over the `n`-simplex on a closed manifold `M`, and let `w_k` be
smooth spheres, pseudoholomorphic for the complex structure of the Riemann sphere and the
structures `σ.J b_k`, with `b_k → b₀`. Read `w_k` in the two charts of the Riemann sphere, the
affine chart and the chart `OnePoint.invChart.symm` at `∞`, in the real coordinates
`Complex.equivRealProdCLM`. The compactness theorem of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereCompactness` finds a subsequence
along which each reading converges off a finite set of bubbling points, `Z` for the affine reading
and `Z'` for the reading at `∞`, each carrying a mass.

This file proves that there is `η₁ > 0` such that, for every gap `η` with `0 < η ≤ η₁`, a further
subsequence, chosen after `η`, carries at the bubbling points of both readings, all at once, a
bubble tree of the mass of that point with mass gap `η` (Tau Ceti's
`TauCeti.SmoothTwoForm.IsBubbleTree`), for the limit structure `σ.J b₀`. Given moreover a
threshold `δ > η`, the subsequence can be chosen so that these trees have neck energy below `δ`
(`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`). The points of `Z` are coordinates in the affine
chart and those of `Z'` coordinates in the chart at `∞`, so a bubbling point at `∞` is the origin
of `Z'`, and its tree is one of the reading at `∞`.

## Main results

In the namespace `SymplecticGeometry.Floer.JHSimplex`, for spheres `w_k` as above and the masses
of points of `Z` in an open set `V` and of `Z'` in an open set `V'`:

* `exists_pos_forall_le_exists_strictMono_isBubbleTree_onePoint`: the trees with mass gap `η`;
* `exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_onePoint`: the trees with mass gap `η`
  and neck energy below `δ`, for every `δ > η`.

In the namespace `SymplecticGeometry.Floer.Trajectory`, the same for the sphere components of a
sequence of trajectories, reparametrized by pseudoholomorphic diffeomorphisms of the Riemann
sphere, with the limit, the radius `r` and the masses that
`exists_pos_forall_tendsto_sphereMap_comp_subseq_off_finset` gives, on the discs `|z| < r` of the
affine chart and `|z| < r⁻¹` of the chart at `∞`:

* `exists_pos_forall_le_exists_strictMono_isBubbleTree_sphereMap`;
* `exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_sphereMap`.

## Proof

The readings of the spheres solve the Floer equation for the data `σ.J (φ p)`, `0`, `0` of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData`, at parameters `p_k` of a
parametrization `φ` of the simplex, smooth on an open set and onto the simplex from a compact set
(`SymplecticGeometry.exists_contDiffOn_forall_exists_eq_orderPolytope`), with `φ p_k = b_k`;
along a subsequence `p_k` converges to some `p₀`, and then `φ p₀ = b₀`. The parametric theorem
with one small gap, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric`
(`SymplecticGeometry.Geometry.Symplectic.Floer.Rescaling.Tree.Gap`), applies to each reading,
and gives a threshold that serves every subsequence. So the trees of the affine reading are found
along a subsequence, those of the reading at `∞` along a further one, and the former stay trees
along it (`TauCeti.SmoothTwoForm.IsBubbleTree.comp_strictMono`). The trees then have neck energy
below `δ` by `TauCeti.SmoothTwoForm.IsBubbleTree.isBubbleTreeNeck_of_parametric`
(`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Basic`), by one
argument for both charts: on the plane, the chart at `∞` is a Möbius transformation
(`OnePoint.invChart_symm_eq_smul`), so the reading there is the affine reading of the sphere
after that transformation, which is again smooth and pseudoholomorphic.

This follows the proof of
`Floer.Trajectory.exists_pos_forall_le_exists_strictMono_forall_mem_isBubbleTreeNeck_cylinderMap`
(`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Basic`), which does
the same for the shifted cylinders of trajectories, in one chart.

For trajectories, a sphere component composed with a pseudoholomorphic diffeomorphism is smooth
and pseudoholomorphic for the structure of `σ` at its point of attachment
(`Floer.Trajectory.isPseudoholomorphic_sphereMap`). The energy density of the limit reading is
integrable on the disc off the bubbling points, because there the limit reading agrees with the
reading of the smooth limit sphere, whose energy density is integrable
(`TauCeti.SmoothTwoForm.integrableOn_floerEnergyDensity_of_eqOn`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the soft rescaling) and the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

/-- One chart of `exists_pos_forall_le_exists_strictMono_isBubbleTree_onePoint`: the parametric
theorem with one small gap, for the readings `u k` of the spheres in a chart, which solve the
Floer equation for the data `σ.J (φ (p k))`, `0`, `0` with `p k → p₀`. -/
private theorem exists_pos_forall_le_forall_strictMono_exists_isBubbleTree_of_reading
    (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {U : Set (Fin (n + 1) → ℝ)} {φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n)} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U) {p : ℕ → Fin (n + 1) → ℝ}
    {p₀ : Fin (n + 1) → ℝ} (hp₀ : p₀ ∈ U) (hp : Tendsto p atTop (𝓝 p₀))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hfl : ∀ k y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((σ.J (φ (p k))).almostComplexStructureAt (u k y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k) y).toLinearMap)
    (hint : ∀ k, Integrable (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k)))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z))
    (hm : ∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)))
    (hm₀ : ∀ z ∈ Z, z ∈ V → 0 < m z) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z, z ∈ V →
        SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J (φ p₀)) e η
          (u ∘ (ψ ∘ χ)) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  classical
  obtain ⟨c, B, hF⟩ := σ.exists_isUniformFloerData_J_comp hU hφ he
  have hZV : ↑(Z.filter (· ∈ V)) ⊆ V := fun z hz ↦ (Finset.mem_filter.1 hz).2
  have hVZ : V \ ↑(Z.filter (· ∈ V)) = V \ ↑Z := by
    rw [Finset.coe_filter]
    exact sdiff_inter_self_eq_sdiff
  open SmoothTwoForm.IsNondegenerate in
  obtain ⟨η₁, hη₁, htree⟩ :=
    exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric
      σ.isNondegenerate
      (J := fun p _ x ↦ (σ.J (φ p)).almostComplexStructureAt x) (Ks := fun _ _ _ ↦ 0)
      (Kt := fun _ _ _ ↦ 0) (W := U ×ˢ univ) (C := U) (p₀ := p₀) (U := V) (p := p) (u := u)
      (Z := Z.filter (· ∈ V)) (m := m)
      (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj (hU.mem_nhds hp₀) hV
      (fun D _ _ ↦ ⟨c, B, hF.mono subset_rfl (subset_univ D)⟩) hp
      (fun k ↦ (hu k).contMDiffOn) (fun k y _ ↦ hfl k y) (fun k ↦ (hint k).integrableOn) hZV
      (fun _ _ ↦ ⟨σ.J (φ p₀),
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply _⟩) (hVZ ▸ hvint)
      (fun z hz ↦ hm z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2)
      (fun z hz ↦ hm₀ z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2)
  refine ⟨η₁, hη₁, fun η hη hηη₁ ψ hψ ↦ ?_⟩
  obtain ⟨χ, hχ, hT⟩ := htree hη hηη₁ ψ hψ
  refine ⟨χ, hχ, fun z hz hzV ↦ ?_⟩
  obtain ⟨J₀, hJ₀, hTz⟩ := hT z (Finset.mem_filter.2 ⟨hz, hzV⟩)
  -- The structure frozen at `z` is `σ.J (φ p₀)`.
  obtain rfl : J₀ = σ.J (φ p₀) :=
    SmoothAlmostComplexStructure.ext fun x w ↦ ((hJ₀ x w).symm.trans
      (SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ _ _))
  exact hTz

/-- A bubble tree with zero Hamiltonians, rooted at `z` with root scales `1` and root centres `0`,
of the readings `y ↦ w_k (c y)` in real coordinates of smooth spheres `w_k`, holomorphic for the
complex structure of the Riemann sphere and the structures `σ.J (b k)`, in a map
`c : ℂ → OnePoint ℂ` that is the restriction to `ℂ` of a Möbius transformation `g • ·`, such as
the affine chart or the chart `invChart.symm` at `∞`, has neck energy below every threshold
`δ > η`: the case of
`TauCeti.SmoothTwoForm.IsBubbleTree.isBubbleTreeNeck_of_parametric` with no parameters. -/
private theorem isBubbleTreeNeck_of_isBubbleTree (σ : JHSimplex ω n)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {b : ℕ → orderPolytope (Fin n)}
    {w : ℕ → OnePoint ℂ → M} (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k))
    {c : ℂ → OnePoint ℂ} (hc : ∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ))
    {J₀ : SmoothAlmostComplexStructure I M} {η δ m : ℝ} {z : ℝ × ℝ} (hηδ : η < δ)
    (h : SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e η
      (fun k y ↦ w k (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z m) :
    SmoothTwoForm.IsBubbleTreeNeck ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e η δ
      (fun k y ↦ w k (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z m := by
  -- In the chart `c`, the reading of `w_k` is the affine reading of `w_k ∘ (g • ·)`.
  obtain ⟨g, hg⟩ := hc
  have hwu (k : ℕ) (z : ℂ) : (fun x ↦ w k (g • x)) z =
      (fun y ↦ w k (c (equivRealProdCLM.symm y))) (equivRealProdCLM z) := by
    simp only [ContinuousLinearEquiv.symm_apply_apply, hg]
  have hw' (k : ℕ) : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (fun x ↦ w k (g • x)) :=
    (hw k).comp (contMDiff_const_smul (M := OnePoint ℂ) g)
  have hhol' (k : ℕ) : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k))
      (fun x ↦ w k (g • x)) :=
    (hhol k).comp (isPseudoholomorphic_const_smul (M := OnePoint ℂ) g)
  exact h.isBubbleTreeNeck_of_parametric (Ks := fun (_ : ℝ) _ _ ↦ 0) (Kt := fun (_ : ℝ) _ _ ↦ 0)
    (J := fun k _ x ↦ (σ.J (b k)).almostComplexStructureAt x) (p := fun _ ↦ 0) (p₀ := 0)
    hηδ (IsConvergentRoot.zero_one z) tendsto_const_nhds σ.isNondegenerate
    he.continuous he_inj univ_mem
    (fun x ↦ (ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero x (n := 0)).continuousOn)
    (fun x ↦ (ω.contDiffOn_hamiltonianVectorFieldInChartAt_zero x (n := 0)).continuousOn)
    univ_mem (.of_forall fun k _ _ x ↦ σ.tames_symplecticFormAt_J (b k) x)
    (.of_forall fun k ↦ ((contMDiff_of_onePoint_of_forall_eq (hw' k) (hwu k)).mdifferentiable
      (by simp)).mdifferentiableOn)
    (.of_forall fun k y _ ↦ SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq ω
      (hhol' k) (hwu k) y)
    (.of_forall fun k ↦
      (SmoothTwoForm.integrable_floerEnergyDensity_zero_of_forall_eq (hw' k) (hwu k)).integrableOn)

/-- **Bubble trees at the bubbling points of a sequence of spheres over the simplex.** Let `σ` be
a family of Floer data over the `n`-simplex on a compact boundaryless manifold `M`, and
`e : M → F` an injective `C¹` map into a normed space. Let `w_k` be smooth spheres,
pseudoholomorphic for the complex structure of the Riemann sphere and `σ.J b_k`, with `b_k → b₀`.
Write `u_k` for the reading `y ↦ w_k y` of `w_k` in the affine chart and `u'_k` for its reading
`y ↦ w_k (invChart.symm y)` in the chart at `∞`, in the real coordinates
`Complex.equivRealProdCLM`. Let `V`, `V'` be open sets and `Z`, `Z'` finite sets whose points in
`V`, resp. `V'`, carry masses `m z > 0`, resp. `m' z > 0`: for small `ε > 0`, the energies of
`u_k` over `ball z ε` converge to `m z` plus the energy of a map `v` over the punctured ball, and
likewise for `u'_k`, `m'` and `v'`, where the energy densities of `v` and `v'` are integrable on
`V \ Z` and `V' \ Z'`.

Then there is `η₁ > 0` such that for every `η` with `0 < η ≤ η₁` there is one subsequence `χ`
along which every point `z` of `Z` in `V` carries a bubble tree of mass `m z` with mass gap `η`
for the rescalings `y ↦ u_{χ k}(0 + 1 • y)`, and every point `z` of `Z'` in `V'` one of mass
`m' z` for the `u'_{χ k}`, for the zero Hamiltonians and the limit structure `σ.J b₀`.

These are the convergence `b_k → b₀` and the masses that
`exists_pos_forall_tendsto_onePoint_subseq_off_finset` gives along its subsequence, with `V` and
`V'` the discs `|z| < r` and `|z| < r⁻¹` for the radius `r` that it also gives. -/
theorem exists_pos_forall_le_exists_strictMono_isBubbleTree_onePoint (σ : JHSimplex ω n)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {b : ℕ → orderPolytope (Fin n)}
    {b₀ : orderPolytope (Fin n)} (hb : Tendsto b atTop (𝓝 b₀)) {w : ℕ → OnePoint ℂ → M}
    (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k))
    {V V' : Set (ℝ × ℝ)} (hV : IsOpen V) (hV' : IsOpen V') {Z Z' : Finset (ℝ × ℝ)}
    {v v' : ℝ × ℝ → M} {m m' : ℝ × ℝ → ℝ}
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z))
    (hvint' : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v') (V' \ ↑Z'))
    (hm : ∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (equivRealProdCLM.symm y)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)))
    (hm' : ∀ z ∈ Z', z ∈ V' → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (invChart.symm (equivRealProdCLM.symm y))) y) atTop
      (𝓝 (m' z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y)))
    (hm₀ : ∀ z ∈ Z, z ∈ V → 0 < m z) (hm₀' : ∀ z ∈ Z', z ∈ V' → 0 < m' z) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (∀ z ∈ Z, z ∈ V →
        SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η
          (fun k y ↦ w (χ k) (equivRealProdCLM.symm y)) (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
      (∀ z ∈ Z', z ∈ V' →
        SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η
          (fun k y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y))) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m' z)) := by
  -- A parametrization of the simplex, smooth on an open set and onto from a compact subset.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  replace hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U := hφ.of_le (by simp)
  -- Parameters of the structures, converging along a subsequence to `p₀` with `φ p₀ = b₀`.
  choose p hpC hφp using fun k ↦ hφC (b k)
  obtain ⟨p₀, hp₀C, ψ₀, hψ₀, hp₀⟩ := hC.tendsto_subseq hpC
  have hφp₀ : φ p₀ = b₀ := by
    refine tendsto_nhds_unique (tendsto_subtype_rng.2 ((hφ.continuousOn.continuousAt
      (hU.mem_nhds (hCU hp₀C))).tendsto.comp hp₀)) ?_
    simpa only [comp_def, hφp] using hb.comp hψ₀.tendsto_atTop
  -- The two readings of the spheres.
  set u : ℕ → ℝ × ℝ → M := fun k y ↦ w k (equivRealProdCLM.symm y) with hu_def
  set u' : ℕ → ℝ × ℝ → M := fun k y ↦ w k (invChart.symm (equivRealProdCLM.symm y))
    with hu'_def
  have hwu (k : ℕ) (z : ℂ) : w k z = u k (equivRealProdCLM z) := by
    simp only [hu_def, ContinuousLinearEquiv.symm_apply_apply]
  have hwu' (k : ℕ) (z : ℂ) : w k (invChart.symm z) = u' k (equivRealProdCLM z) := by
    simp only [hu'_def, ContinuousLinearEquiv.symm_apply_apply]
  have hhol' (k : ℕ) : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (φ (p k))) (w k) :=
    (hφp k).symm ▸ hhol k
  -- The trees of each reading, along further subsequences of any subsequence of `ψ₀`.
  obtain ⟨η₁, hη₁, htree⟩ := exists_pos_forall_le_forall_strictMono_exists_isBubbleTree_of_reading
    σ he he_inj hU hφ (hCU hp₀C) hp₀ (u := fun k ↦ u (ψ₀ k))
    (fun k ↦ contMDiff_of_onePoint_of_forall_eq (hw _) (hwu _))
    (fun k ↦ SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_eq ω (hhol' _)
      (hwu _))
    (fun k ↦ SmoothTwoForm.integrable_floerEnergyDensity_zero_of_forall_eq (hw _) (hwu _)) hV
    hvint (fun z hz hzV ↦ (hm z hz hzV).mono fun _ h ↦ h.comp hψ₀.tendsto_atTop) hm₀
  obtain ⟨η₁', hη₁', htree'⟩ :=
    exists_pos_forall_le_forall_strictMono_exists_isBubbleTree_of_reading
    σ he he_inj hU hφ (hCU hp₀C) hp₀ (u := fun k ↦ u' (ψ₀ k))
    (fun k ↦ contMDiff_of_onePoint_of_forall_invChart_symm_eq (hw _) (hwu' _))
    (fun k ↦ SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_invChart_symm_eq ω
      (hhol' _) (hwu' _))
    (fun k ↦ SmoothTwoForm.integrable_floerEnergyDensity_zero_of_forall_invChart_symm_eq (hw _)
      (hwu' _)) hV' hvint' (fun z hz hzV ↦ (hm' z hz hzV).mono fun _ h ↦
        h.comp hψ₀.tendsto_atTop) hm₀'
  refine ⟨min η₁ η₁', lt_min hη₁ hη₁', fun η hη hηη₁ ↦ ?_⟩
  -- The affine chart first, then the chart at `∞` along a further subsequence.
  obtain ⟨χ₁, hχ₁, hT⟩ := htree hη (hηη₁.trans (min_le_left _ _)) id strictMono_id
  obtain ⟨χ₂, hχ₂, hT'⟩ := htree' hη (hηη₁.trans (min_le_right _ _)) χ₁ hχ₁
  rw [hφp₀] at hT hT'
  exact ⟨ψ₀ ∘ χ₁ ∘ χ₂, hψ₀.comp (hχ₁.comp hχ₂),
    fun z hz hzV ↦ (hT z hz hzV).comp_strictMono hχ₂, hT'⟩

/-- **Bubble trees with small neck energy at the bubbling points of a sequence of spheres over the
simplex.** Under the hypotheses of `exists_pos_forall_le_exists_strictMono_isBubbleTree_onePoint`,
there is `η₁ > 0` such that for every threshold `δ` and every gap `η` with `0 < η ≤ η₁` and
`η < δ` there is one subsequence `χ` along which every point `z` of `Z` in `V` carries a bubble
tree of mass `m z` with mass gap `η` and neck energy below `δ`
(`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`) for the affine readings `y ↦ w_{χ k} y`, and every
point `z` of `Z'` in `V'` one of mass `m' z` for the readings `y ↦ w_{χ k} (invChart.symm y)` at
`∞`, for the zero Hamiltonians and the limit structure `σ.J b₀`. -/
theorem exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_onePoint (σ : JHSimplex ω n)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {b : ℕ → orderPolytope (Fin n)}
    {b₀ : orderPolytope (Fin n)} (hb : Tendsto b atTop (𝓝 b₀)) {w : ℕ → OnePoint ℂ → M}
    (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k))
    {V V' : Set (ℝ × ℝ)} (hV : IsOpen V) (hV' : IsOpen V') {Z Z' : Finset (ℝ × ℝ)}
    {v v' : ℝ × ℝ → M} {m m' : ℝ × ℝ → ℝ}
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z))
    (hvint' : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v') (V' \ ↑Z'))
    (hm : ∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (equivRealProdCLM.symm y)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)))
    (hm' : ∀ z ∈ Z', z ∈ V' → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (invChart.symm (equivRealProdCLM.symm y))) y) atTop
      (𝓝 (m' z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y)))
    (hm₀ : ∀ z ∈ Z, z ∈ V → 0 < m z) (hm₀' : ∀ z ∈ Z', z ∈ V' → 0 < m' z) :
    ∃ η₁ > 0, ∀ ⦃δ η : ℝ⦄, 0 < η → η ≤ η₁ → η < δ → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (∀ z ∈ Z, z ∈ V →
        SmoothTwoForm.IsBubbleTreeNeck ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η δ
          (fun k y ↦ w (χ k) (equivRealProdCLM.symm y)) (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
      (∀ z ∈ Z', z ∈ V' →
        SmoothTwoForm.IsBubbleTreeNeck ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η δ
          (fun k y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y))) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m' z)) := by
  obtain ⟨η₁, hη₁, htree⟩ := σ.exists_pos_forall_le_exists_strictMono_isBubbleTree_onePoint he
    he_inj hb hw hhol hV hV' hvint hvint' hm hm' hm₀ hm₀'
  refine ⟨η₁, hη₁, fun δ η hη hηη₁ hηδ ↦ ?_⟩
  obtain ⟨χ, hχ, hT, hT'⟩ := htree hη hηη₁
  exact ⟨χ, hχ,
    fun z hz hzV ↦ isBubbleTreeNeck_of_isBubbleTree σ he he_inj (b := b ∘ χ)
      (w := fun k ↦ w (χ k)) (fun k ↦ hw _) (fun k ↦ hhol _) (c := fun z : ℂ ↦ (z : OnePoint ℂ))
      ⟨1, fun z ↦ (one_smul _ _).symm⟩ hηδ (hT z hz hzV),
    fun z hz hzV ↦ isBubbleTreeNeck_of_isBubbleTree σ he he_inj (b := b ∘ χ)
      (w := fun k ↦ w (χ k)) (fun k ↦ hw _) (fun k ↦ hhol _) ⟨_, invChart_symm_eq_smul⟩ hηδ
      (hT' z hz hzV)⟩

end SymplecticGeometry.Floer.JHSimplex

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n} {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- The hypotheses of `JHSimplex.exists_pos_forall_le_exists_strictMono_isBubbleTree_onePoint`
for the spheres `x_k.sphereMap hv_k ∘ g_k`, the Euclidean discs `D_r` and `D_{r⁻¹}` (`D_s` being
`|z| < s` in the real coordinates `Complex.equivRealProdCLM`), and the readings `v₀`, `v₀'` off
`Z`, `Z'` on `D_2` of a smooth sphere `w₀`: the spheres are smooth and pseudoholomorphic for the
structures `σ.J` at the points of the simplex that the flow lines of the `x_k` reach at the
attachment points of the `v_k`, the discs are open, and the energy densities of `v₀` and `v₀'` are
integrable on `D_r \ Z` and `D_{r⁻¹} \ Z'`. -/
private theorem contMDiff_isPseudoholomorphic_integrableOn_sphereMap_comp
    {p : ℕ → DiscCappedOrbit ω (σ.vertexH 0)} {q : ℕ → DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
    {x : ∀ k, Trajectory σ (p k) (q k)} {v : ∀ k, (x k).domain.V}
    (hv : ∀ k, v k ∉ range (x k).domain.cylinders)
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (hg : ∀ k, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g k))
    {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) {Z Z' : Finset (ℝ × ℝ)} {v₀ v₀' : ℝ × ℝ → M}
    {w₀ : OnePoint ℂ → M} (hw₀ : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w₀)
    (hw₀v : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
      w₀ (equivRealProdCLM.symm y) = v₀ y)
    (hw₀v' : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
      w₀ (invChart.symm (equivRealProdCLM.symm y)) = v₀' y) :
    (∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) ((x k).sphereMap (hv k) ∘ g k)) ∧
    (∀ k, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (σ.J (((x k).flowLine ((x k).domain.attachedIndex (v k))).curve
        (OnePoint.cylinderCoord ((x k).domain.attachmentPoint (v k))).1))
      ((x k).sphereMap (hv k) ∘ g k)) ∧
    IsOpen (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r) ∧
    IsOpen (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹) ∧
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀)
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r \ ↑Z) ∧
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀')
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ \ ↑Z') := by
  have hDo (s : ℝ) : IsOpen (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) s) :=
    isOpen_ball.preimage equivRealProdCLM.symm.continuous
  have hr' : r⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  refine ⟨fun k ↦ ((x k).contMDiff_sphereMap (hv k)).comp (g k).contMDiff,
    fun k ↦ ((x k).isPseudoholomorphic_sphereMap (hv k)).comp (hg k), hDo r, hDo r⁻¹, ?_, ?_⟩
  · exact SmoothTwoForm.integrableOn_floerEnergyDensity_of_eqOn
      ((hDo r).sdiff Z.finite_toSet.isClosed)
      (SmoothTwoForm.integrable_floerEnergyDensity_zero_of_forall_eq hw₀ fun _ ↦ by
        simp only [ContinuousLinearEquiv.symm_apply_apply]).integrableOn
      fun y hy ↦ hw₀v y ⟨preimage_mono (ball_subset_ball hr2.le) hy.1, hy.2⟩
  · exact SmoothTwoForm.integrableOn_floerEnergyDensity_of_eqOn
      ((hDo r⁻¹).sdiff Z'.finite_toSet.isClosed)
      (SmoothTwoForm.integrable_floerEnergyDensity_zero_of_forall_invChart_symm_eq hw₀ fun _ ↦ by
        simp only [ContinuousLinearEquiv.symm_apply_apply]).integrableOn
      fun y hy ↦ hw₀v' y ⟨preimage_mono (ball_subset_ball hr') hy.1, hy.2⟩

/-- **Bubble trees at the bubbling points of the sphere components of trajectories.** Let `M` be a
compact boundaryless manifold, `σ` a family of Floer data over the `n`-simplex, and `e : M → F`
an injective `C¹` map into a normed space. Let `x_k` be trajectories of types `(σ, p_k, q_k)`,
`v_k` components of their domains that are not cylinders, and `g_k` diffeomorphisms of the
Riemann sphere that are pseudoholomorphic for its complex structure, and write
`w_k = x_k.sphereMap hv_k ∘ g_k`. Write `D_s` for the Euclidean disc `|z| < s` in the real
coordinates `Complex.equivRealProdCLM`. Let the points of the simplex that the flow lines of
the `x_k` reach at the attachment points of the `v_k` converge to `b₀`, let `1 < r < 2`, and let
`w₀` be a smooth sphere whose readings in the affine chart and in the chart `invChart.symm` at `∞`
are `v₀` off a finite set `Z` and `v₀'` off a finite set `Z'`, on `D_2`. Let every point `z` of
`Z` in `D_r` carry a mass `m z > 0`: for small `ε > 0`, the energies of the affine readings of the
`w_k` over `ball z ε` converge to `m z` plus the energy of `v₀` over the punctured ball; and
likewise every point of `Z'` in `D_{r⁻¹}`, with `m'`, the readings at `∞` and `v₀'`.

Then there is `η₁ > 0` such that for every `η` with `0 < η ≤ η₁` there is one subsequence `χ`
along which every point `z` of `Z` in `D_r` carries a bubble tree of mass `m z` with mass gap `η`
for the affine readings of the `w_{χ k}`, and every point `z` of `Z'` in `D_{r⁻¹}` one of mass
`m' z` for their readings at `∞`, for the zero Hamiltonians and the structure `σ.J b₀`.

These are the convergence, the limit sphere and the masses that
`exists_pos_forall_tendsto_sphereMap_comp_subseq_off_finset` gives along its subsequence, so the
trees are found along a further subsequence of it. -/
theorem exists_pos_forall_le_exists_strictMono_isBubbleTree_sphereMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {p : ℕ → DiscCappedOrbit ω (σ.vertexH 0)} {q : ℕ → DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
    {x : ∀ k, Trajectory σ (p k) (q k)} {v : ∀ k, (x k).domain.V}
    (hv : ∀ k, v k ∉ range (x k).domain.cylinders)
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (hg : ∀ k, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g k))
    {b₀ : orderPolytope (Fin n)}
    (hb : Tendsto (fun k ↦ ((x k).flowLine ((x k).domain.attachedIndex (v k))).curve
      (OnePoint.cylinderCoord ((x k).domain.attachmentPoint (v k))).1) atTop (𝓝 b₀))
    {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) {Z Z' : Finset (ℝ × ℝ)} {v₀ v₀' : ℝ × ℝ → M}
    {m m' : ℝ × ℝ → ℝ} {w₀ : OnePoint ℂ → M} (hw₀ : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w₀)
    (hw₀v : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
      w₀ (equivRealProdCLM.symm y) = v₀ y)
    (hw₀v' : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
      w₀ (invChart.symm (equivRealProdCLM.symm y)) = v₀' y)
    (hm : ∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r →
      ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ (x k).sphereMap (hv k) (g k (equivRealProdCLM.symm y))) y)
        atTop (𝓝 (m z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀ y)))
    (hm' : ∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ →
      ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ (x k).sphereMap (hv k) (g k (invChart.symm (equivRealProdCLM.symm y)))) y)
        atTop (𝓝 (m' z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀' y)))
    (hm₀ : ∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r → 0 < m z)
    (hm₀' : ∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ → 0 < m' z) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r →
        SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η
          (fun k y ↦ (x (χ k)).sphereMap (hv (χ k)) (g (χ k) (equivRealProdCLM.symm y)))
          (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
      (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ →
        SmoothTwoForm.IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η
          (fun k y ↦ (x (χ k)).sphereMap (hv (χ k))
            (g (χ k) (invChart.symm (equivRealProdCLM.symm y))))
          (fun _ ↦ 0) (fun _ ↦ 1) z (m' z)) := by
  obtain ⟨hw, hhol, hD, hD', hvint, hvint'⟩ :=
    contMDiff_isPseudoholomorphic_integrableOn_sphereMap_comp hv hg hr1 hr2 hw₀ hw₀v hw₀v'
  exact σ.exists_pos_forall_le_exists_strictMono_isBubbleTree_onePoint he he_inj hb hw hhol hD hD'
    hvint hvint' hm hm' hm₀ hm₀'

/-- **Bubble trees with small neck energy at the bubbling points of the sphere components of
trajectories.** Under the hypotheses of
`exists_pos_forall_le_exists_strictMono_isBubbleTree_sphereMap`, there is `η₁ > 0` such that for
every threshold `δ` and every gap `η` with `0 < η ≤ η₁` and `η < δ` there is one subsequence `χ`
along which every point `z` of `Z` in `D_r` carries a bubble tree of mass `m z` with mass gap `η`
and neck energy below `δ` (`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`) for the affine readings of
the spheres `w_{χ k} = x_{χ k}.sphereMap hv_{χ k} ∘ g_{χ k}`, and every point `z` of `Z'` in
`D_{r⁻¹}` one of mass `m' z` for their readings at `∞`, for the zero Hamiltonians and the
structure `σ.J b₀`. -/
theorem exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_sphereMap
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {p : ℕ → DiscCappedOrbit ω (σ.vertexH 0)} {q : ℕ → DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
    {x : ∀ k, Trajectory σ (p k) (q k)} {v : ∀ k, (x k).domain.V}
    (hv : ∀ k, v k ∉ range (x k).domain.cylinders)
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
    (hg : ∀ k, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g k))
    {b₀ : orderPolytope (Fin n)}
    (hb : Tendsto (fun k ↦ ((x k).flowLine ((x k).domain.attachedIndex (v k))).curve
      (OnePoint.cylinderCoord ((x k).domain.attachmentPoint (v k))).1) atTop (𝓝 b₀))
    {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) {Z Z' : Finset (ℝ × ℝ)} {v₀ v₀' : ℝ × ℝ → M}
    {m m' : ℝ × ℝ → ℝ} {w₀ : OnePoint ℂ → M} (hw₀ : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w₀)
    (hw₀v : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
      w₀ (equivRealProdCLM.symm y) = v₀ y)
    (hw₀v' : ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
      w₀ (invChart.symm (equivRealProdCLM.symm y)) = v₀' y)
    (hm : ∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r →
      ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ (x k).sphereMap (hv k) (g k (equivRealProdCLM.symm y))) y)
        atTop (𝓝 (m z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀ y)))
    (hm' : ∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ →
      ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ (x k).sphereMap (hv k) (g k (invChart.symm (equivRealProdCLM.symm y)))) y)
        atTop (𝓝 (m' z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀' y)))
    (hm₀ : ∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r → 0 < m z)
    (hm₀' : ∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ → 0 < m' z) :
    ∃ η₁ > 0, ∀ ⦃δ η : ℝ⦄, 0 < η → η ≤ η₁ → η < δ → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r →
        SmoothTwoForm.IsBubbleTreeNeck ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η δ
          (fun k y ↦ (x (χ k)).sphereMap (hv (χ k)) (g (χ k) (equivRealProdCLM.symm y)))
          (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
      (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ →
        SmoothTwoForm.IsBubbleTreeNeck ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η δ
          (fun k y ↦ (x (χ k)).sphereMap (hv (χ k))
            (g (χ k) (invChart.symm (equivRealProdCLM.symm y))))
          (fun _ ↦ 0) (fun _ ↦ 1) z (m' z)) := by
  obtain ⟨hw, hhol, hD, hD', hvint, hvint'⟩ :=
    contMDiff_isPseudoholomorphic_integrableOn_sphereMap_comp hv hg hr1 hr2 hw₀ hw₀v hw₀v'
  exact σ.exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_onePoint he he_inj hb hw hhol hD
    hD' hvint hvint' hm hm' hm₀ hm₀'

end SymplecticGeometry.Floer.Trajectory

end
