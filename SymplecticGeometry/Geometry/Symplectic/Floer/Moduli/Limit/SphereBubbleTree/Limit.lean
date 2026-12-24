/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbling
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeAttachment
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Attachment
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Energy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The sphere limit with its attached trees of spheres, along one subsequence

For smooth spheres `w_k`, pseudoholomorphic for the structures `σ.J b_k` of a family of Floer
data over the simplex, read in the two charts of the Riemann sphere in the real coordinates
`Complex.equivRealProdCLM` (the affine chart, with bubbling points `Z`, and the chart
`OnePoint.invChart.symm` at `∞`, with bubbling points `Z'`), this file puts together, along one
subsequence, the limit of the spheres off the bubbling points and, at each bubbling point, a
balanced `TauCeti.SmoothTwoForm.BubbleTreeSpheres` whose spheres are attached to each other and to
the limit:

* the energies of the spheres of the levels of the tree at a bubbling point sum to its mass, and
  each level whose map is constant has at least two bubbling points
  (`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Energy`);
* the sphere of each level other than the root takes at `∞` the value of the sphere of its parent
  at the point where the level is found;
* the sphere of the root takes at `∞` the value of the limit sphere `w₀` at the bubbling point.

## Main results

* `Floer.JHSimplex.exists_pos_forall_le_exists_strictMono_bubbleTreeSpheres_onePoint`: for
  spheres over the simplex whose readings converge off the bubbling points to the readings of a
  continuous sphere `w₀`, there is `η₁ > 0` such that for every gap `0 < η ≤ η₁` there is one
  subsequence along which every bubbling point of either chart carries such a tree.
* `Floer.Trajectory.exists_pos_forall_exists_le_exists_strictMono_bubbleTreeSpheres_sphereMap`:
  for the sphere components of a sequence of trajectories of bounded energy, reparametrized by
  pseudoholomorphic diffeomorphisms of the Riemann sphere, the smooth limit sphere `w₀` of
  `Floer.Trajectory.exists_pos_forall_tendsto_sphereMap_comp_subseq_off_finset`, and, for every
  gap small enough, one subsequence along which the spheres converge to `w₀` off the bubbling
  points, their energies converge to the energy of `w₀` plus the masses, and every bubbling point
  carries such a tree.

## Proof

The trees are those of
`Floer.JHSimplex.exists_pos_forall_le_exists_strictMono_isBubbleTree_and_eq_sum_energy_onePoint`,
taken along a subsequence on which parameters `p_k` of the structures, with `σ.J (φ p_k) = σ.J b_k`
and `p_k` in a compact set, converge
(`SymplecticGeometry.exists_isCompact_forall_exists_tendsto_subseq_orderPolytope`). In each
chart, as in that file, the readings solve the Floer equation for the uniform data of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData` on a ball that holds the
bubbling points. The attachment of a level to its parent is then the library's
`IsNondegenerate.exists_pos_forall_sphere_infty_eq_of_parent_eq_some_parametric`, in the namespace
`TauCeti.SmoothTwoForm`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeAttachment.lean`), which
needs the parameters to converge. The root of the tree at `z` is a level of the identity rescaling
at `z` whose normalisation keeps the mass of `z` up to the gap (the field `unit` of
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsBalanced`), so the limit `v` of the readings tends to the
value of the root at `∞` near `z`
(`Floer.JHSimplex.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_onePoint`), and that is the
value of `w₀` at `z` (`Floer.JHSimplex.eq_of_tendsto_nhdsNE_of_forall_eq`). The gap is taken
below the thresholds of these theorems in both charts.

For trajectories, the limit sphere, the bubbling points and their masses come from
`Floer.Trajectory.exists_pos_forall_tendsto_sphereMap_comp_subseq_off_finset`, and the trees from
the theorem over the simplex, applied to the reparametrized spheres along its subsequence; the
convergence off the bubbling points, of the masses and of the energies passes to the further
subsequence.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (bubbles connect) and the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold
open SymplecticGeometry (complexCurveOrientation)

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

/-- One chart of `exists_pos_forall_le_exists_strictMono_bubbleTreeSpheres_onePoint`: for the
readings `y ↦ w_k (c y)` of smooth spheres `w_k`, pseudoholomorphic for the structures
`σ.J (φ (p k))` with `p k ∈ C` and `p k → p₀`, in a map `c` that is the restriction to `ℂ` of a
Möbius transformation, converging off `Z` to `v`, the reading of a continuous sphere `w₀`, there
is, for every structure `J₀` on `M`, a `δ₀ > 0` such that, along any subsequence and for every gap
`η < δ₀`, every balanced `BubbleTreeSpheres` for `J₀` at a bubbling point `z ∈ Z ∩ V` of mass
`m z` has each sphere attached to its parent, and its root attached to `w₀`. -/
private theorem exists_pos_forall_sphere_infty_eq_of_reading (σ : JHSimplex ω n)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {U C : Set (Fin (n + 1) → ℝ)} {φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n)} (hU : IsOpen U)
    (hCU : C ⊆ U) (hC : IsCompact C) (hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U)
    {p : ℕ → Fin (n + 1) → ℝ} {p₀ : Fin (n + 1) → ℝ} (hpC : ∀ k, p k ∈ C)
    (hp : Tendsto p atTop (𝓝 p₀))
    {w : ℕ → OnePoint ℂ → M} (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (φ (p k))) (w k))
    {c : ℂ → OnePoint ℂ} (hc : ∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z))
    (hm : ∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (c (equivRealProdCLM.symm y))) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)))
    (hv : ∀ y ∈ V \ ↑Z,
      Tendsto (fun k ↦ w k (c (equivRealProdCLM.symm y))) atTop (𝓝 (v y)))
    {w₀ : OnePoint ℂ → M} (hw₀ : Continuous w₀)
    (hw₀v : ∀ y ∈ V \ ↑Z, w₀ (c (equivRealProdCLM.symm y)) = v y)
    (J₀ : SmoothAlmostComplexStructure I M) :
    ∃ δ₀ > 0, ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃η : ℝ⦄, η < δ₀ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z → z ∈ V →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (IsConvergentRoot z) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m z), T.IsBalanced η →
        (∀ ⦃a b : T.ι⦄, T.parent a = Option.some b →
          T.sphere a ∞ = T.sphere b (equivRealProdCLM.symm (T.w a))) ∧
        T.sphere T.root ∞ = w₀ (c (equivRealProdCLM.symm z)) := by
  -- Data uniform over `C × D` for a closed ball `D` about `0` whose interior holds `Z`.
  obtain ⟨S, c₀, B, -, hS, hF⟩ :=
    σ.exists_pos_subset_ball_isUniformFloerData_J_comp_closedBall hU hCU hφ he Z
  -- The thresholds of the attachment of a level to its parent and of the root to the limit.
  obtain ⟨δa, hδa, hatt⟩ :=
    σ.isNondegenerate.exists_pos_forall_sphere_infty_eq_of_parent_eq_some_parametric (J₀ := J₀)
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S) hF
  obtain ⟨δb, hδb, hroot⟩ :=
    σ.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_onePoint (b := φ ∘ p) he he_inj hw hhol
      hc hV hvint hm hv
  refine ⟨min δa δb, lt_min hδa hδb, fun χ hχ η hηδ z hz hzV T hT ↦ ⟨fun a b hab ↦ ?_, ?_⟩⟩
  · exact hatt (p := p ∘ χ) (Ω := ball 0 S) (hηδ.trans_le (min_le_left _ _))
      (hp.comp hχ.tendsto_atTop) (.of_forall fun k ↦ hpC _) isOpen_ball ball_subset_closedBall
      (hS hz)
      (.of_forall fun k ↦
        ((contMDiff_of_onePoint_of_exists_forall_eq_smul (hw (χ k)) hc).of_le
          (by simp)).contMDiffOn)
      (.of_forall fun k y _ ↦
        SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_exists_forall_eq_smul ω
          (hhol (χ k)) hc y)
      (.of_forall fun k ↦ (SmoothTwoForm.integrable_floerEnergyDensity_zero_of_exists_forall_eq_smul
        (hw (χ k)) hc).integrableOn)
      T hT hab
  · -- The root is a level of the identity rescaling at `z` that keeps the mass `m z` up to `η`.
    have hl := T.isBubbleLevel T.root
    rw [T.s_root, T.ε_root, T.w_root] at hl
    have hunit := (hT.unit T.root).2
    rw [T.mass_root] at hunit
    rw [T.sphere_infty]
    exact (eq_of_tendsto_nhdsNE_of_forall_eq he.continuous he_inj hw₀ hc hV hw₀v hzV
      (hroot hχ hz hzV hl hunit (hηδ.trans_le (min_le_right _ _)))).symm

/-- **The bubble trees of spheres over the simplex, with their spheres attached.** Under the
hypotheses of `exists_pos_forall_le_exists_strictMono_isBubbleTree_and_eq_sum_energy_onePoint`,
let `w₀ : OnePoint ℂ → M` be continuous, and suppose that, at every `y ∈ V \ Z`, the affine
readings `w_k y` converge to `v y` and `w₀ y = v y`, and that, at every `y ∈ V' \ Z'`, the readings
`w_k (invChart.symm y)` at `∞` converge to `v' y` and `w₀ (invChart.symm y) = v' y`. There is
`η₁ > 0` such that for every gap `η` with `0 < η ≤ η₁` there is one subsequence `χ` along which
every point `z` of `Z` in `V` carries a `TauCeti.SmoothTwoForm.BubbleTreeSpheres` `T` of the affine
readings of the `w_{χ k}`, for the zero Hamiltonians, the structure `σ.J b₀`, the root at `z` with
centres `0` and scales `1` and the mass `m z`, such that:

* `T` is `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsBalanced` for `η`; as for every
  `BubbleTreeSpheres`, the energies of its spheres sum to `m z`
  (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.eq_sum_energy`);
* each level of `T` whose map is constant has at least two bubbling points;
* for levels `a` and `b` with `T.parent a = some b`, the sphere of `a` at `∞` is the sphere of `b`
  at the point `T.w a` where `a` is found, read in `ℂ`;
* the sphere of the root at `∞` is `w₀ z`, with `z` read in `ℂ` through
  `Complex.equivRealProdCLM`.

The same holds, along the same subsequence, at every point `z` of `Z'` in `V'`, for the readings at
`∞` and the masses `m'`, with `w₀ (invChart.symm z)` in the last point. -/
theorem exists_pos_forall_le_exists_strictMono_bubbleTreeSpheres_onePoint
    (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {b : ℕ → orderPolytope (Fin n)} {b₀ : orderPolytope (Fin n)} (hb : Tendsto b atTop (𝓝 b₀))
    {w : ℕ → OnePoint ℂ → M} (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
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
    (hm₀ : ∀ z ∈ Z, z ∈ V → 0 < m z) (hm₀' : ∀ z ∈ Z', z ∈ V' → 0 < m' z)
    {w₀ : OnePoint ℂ → M} (hw₀ : Continuous w₀)
    (hv : ∀ y ∈ V \ ↑Z,
      Tendsto (fun k ↦ w k (equivRealProdCLM.symm y)) atTop (𝓝 (v y)))
    (hv' : ∀ y ∈ V' \ ↑Z',
      Tendsto (fun k ↦ w k (invChart.symm (equivRealProdCLM.symm y))) atTop (𝓝 (v' y)))
    (hw₀v : ∀ y ∈ V \ ↑Z, w₀ (equivRealProdCLM.symm y) = v y)
    (hw₀v' : ∀ y ∈ V' \ ↑Z', w₀ (invChart.symm (equivRealProdCLM.symm y)) = v' y) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (∀ z ∈ Z, z ∈ V →
        ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
            (fun k y ↦ w (χ k) (equivRealProdCLM.symm y)) (IsConvergentRoot z) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m z),
          T.IsBalanced η ∧ (∀ j, (∀ y y', T.v j y = T.v j y') → 2 ≤ (T.Z j).card) ∧
          (∀ ⦃a b : T.ι⦄, T.parent a = Option.some b →
            T.sphere a ∞ = T.sphere b (equivRealProdCLM.symm (T.w a))) ∧
          T.sphere T.root ∞ = w₀ (equivRealProdCLM.symm z)) ∧
      (∀ z ∈ Z', z ∈ V' →
        ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
            (fun k y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y))) (IsConvergentRoot z)
            (fun _ ↦ 0) (fun _ ↦ 1) z (m' z),
          T.IsBalanced η ∧ (∀ j, (∀ y y', T.v j y = T.v j y') → 2 ≤ (T.Z j).card) ∧
          (∀ ⦃a b : T.ι⦄, T.parent a = Option.some b →
            T.sphere a ∞ = T.sphere b (equivRealProdCLM.symm (T.w a))) ∧
          T.sphere T.root ∞ = w₀ (invChart.symm (equivRealProdCLM.symm z))) := by
  -- A parametrization of the simplex, smooth on an open set and onto from a compact subset, and
  -- parameters of the structures, converging along a subsequence `ψ₀`.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ :=
    exists_isCompact_forall_exists_tendsto_subseq_orderPolytope n
  replace hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U := hφ.of_le (by simp)
  obtain ⟨p, p₀, ψ₀, hpC, hφp, -, hψ₀, hp₀, -⟩ := hφC b
  have hhol' (k : ℕ) : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (φ (p (ψ₀ k))))
      (w (ψ₀ k)) := by
    rw [hφp]
    exact hhol _
  have hmψ := fun z hz hzV ↦ (hm z hz hzV).mono fun _ h ↦ h.comp hψ₀.tendsto_atTop
  have hmψ' := fun z hz hzV ↦ (hm' z hz hzV).mono fun _ h ↦ h.comp hψ₀.tendsto_atTop
  -- The balanced trees along further subsequences of `ψ₀`, and the thresholds of the attachment
  -- in each chart.
  obtain ⟨η₁, hη₁, htree⟩ :=
    σ.exists_pos_forall_le_exists_strictMono_isBubbleTree_and_eq_sum_energy_onePoint he he_inj
      (hb.comp hψ₀.tendsto_atTop) (w := fun k ↦ w (ψ₀ k)) (fun k ↦ hw _) (fun k ↦ hhol _) hV hV'
      hvint hvint' hmψ hmψ' hm₀ hm₀'
  obtain ⟨δ, hδ, hatt⟩ := exists_pos_forall_sphere_infty_eq_of_reading σ he he_inj hU hCU hC hφ
    (p := p ∘ ψ₀) (fun k ↦ hpC _) hp₀ (w := fun k ↦ w (ψ₀ k)) (fun k ↦ hw _) hhol'
    (c := fun z : ℂ ↦ (z : OnePoint ℂ)) exists_forall_coe_eq_smul hV hvint hmψ
    (fun y hy ↦ (hv y hy).comp hψ₀.tendsto_atTop) hw₀ hw₀v (σ.J b₀)
  obtain ⟨δ', hδ', hatt'⟩ := exists_pos_forall_sphere_infty_eq_of_reading σ he he_inj hU hCU hC
    hφ (p := p ∘ ψ₀) (fun k ↦ hpC _) hp₀ (w := fun k ↦ w (ψ₀ k)) (fun k ↦ hw _) hhol'
    ⟨_, invChart_symm_eq_smul⟩ hV' hvint' hmψ' (fun y hy ↦ (hv' y hy).comp hψ₀.tendsto_atTop)
    hw₀ hw₀v' (σ.J b₀)
  have hδδ : 0 < min δ δ' := lt_min hδ hδ'
  refine ⟨min η₁ (min δ δ' / 2), lt_min hη₁ (half_pos hδδ), fun η hη hηη₁ ↦ ?_⟩
  have hηδ : η < min δ δ' := (hηη₁.trans (min_le_right _ _)).trans_lt (half_lt_self hδδ)
  obtain ⟨χ, hχ, hT, hT'⟩ := htree hη (hηη₁.trans (min_le_left _ _))
  refine ⟨ψ₀ ∘ χ, hψ₀.comp hχ, fun z hz hzV ↦ ?_, fun z hz hzV ↦ ?_⟩
  · obtain ⟨-, T, hTb, hT2⟩ := hT z hz hzV
    exact ⟨T, hTb, hT2, hatt hχ (hηδ.trans_le (min_le_left _ _)) hz hzV T hTb⟩
  · obtain ⟨-, T, hTb, hT2⟩ := hT' z hz hzV
    exact ⟨T, hTb, hT2, hatt' hχ (hηδ.trans_le (min_le_right _ _)) hz hzV T hTb⟩

end SymplecticGeometry.Floer.JHSimplex

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped Classical in
/-- **The limit of the sphere components of trajectories, with its attached trees of spheres,
along one subsequence.** Let `σ` be a family of Floer data over the `n`-simplex on a compact
boundaryless manifold `M`, and `e : M → F` an injective `C¹` map into a normed space. There is a
threshold `δ > 0` with the following property.

Let `x_k` be Floer trajectories of types `(σ, γx k, γy k, β k)` with energies `Trajectory.energy` at
most `E₀`, `v_k` components of their domains that are not cylinders, and `g_k` diffeomorphisms of
the Riemann sphere that are pseudoholomorphic for its complex structure; write
`w_k = x_k.sphereMap hv_k ∘ g_k`, `b_k` for the point of the simplex at the point of attachment of
`v_k`, and `D_s` for the Euclidean disc `|z| < s` in the real coordinates
`Complex.equivRealProdCLM`. Then there are a point `b₀` of the simplex, a radius `r ∈ (1, 2)`,
finite sets `Z ⊆ D_2` and `Z' ⊆ D_2` of bubbling points, none on the circles `|z| = r` and
`|z| = r⁻¹` respectively, maps `v₀`, `v₀'`, `C¹` with integrable energy densities off `Z` and `Z'`
on `D_2`, masses `m`, `m'`, at least `δ` at the points of `Z` in `D_r` and of `Z'` in `D_{r⁻¹}`,
and a smooth sphere `w₀`, pseudoholomorphic for the complex structure of the Riemann sphere and
`σ.J b₀`, whose readings in the affine chart and in the chart `invChart.symm` at `∞` are `v₀` off
`Z` and `v₀'` off `Z'` on `D_2`, and there is `η₁ > 0`, such that for every gap `η` with
`0 < η ≤ η₁` there is one subsequence `ψ` along which:

* `b_k → b₀`;
* off `Z`, the affine readings of the `w_k` converge to `v₀` in the sense of
  `SymplecticGeometry.TendstoLocallyC1On`, and their energy densities converge locally uniformly
  to that of `v₀`; likewise in the chart at `∞`, off `Z'`, with `v₀'`;
* every point `z` of `Z` in `D_r` carries the mass `m z`: for small `ε > 0`, the energies of the
  affine readings over `ball z ε` converge to `m z` plus the energy of `v₀` over the punctured
  ball; likewise at the points of `Z'` in `D_{r⁻¹}`, with `m'` and `v₀'`;
* the energies `Trajectory.sphereEnergy` of the `v_k` converge to the energy of `w₀` plus the
  masses of the points of `Z` in `D_r` and of `Z'` in `D_{r⁻¹}`;
* every point `z` of `Z` in `D_r` carries a `TauCeti.SmoothTwoForm.BubbleTreeSpheres` `T` of the
  affine readings of the `w_k`, for the zero Hamiltonians, the structure `σ.J b₀`, the root at `z`
  with centres `0` and scales `1` and the mass `m z`, that is
  `TauCeti.SmoothTwoForm.BubbleTreeLevels.IsBalanced` for `η`, whose spheres have energies summing
  to `m z` (as for every such family), whose levels with a constant map have at least two
  bubbling points, whose spheres take at `∞` the value of the sphere of their parent at the
  point where they are found, and whose root sphere takes at `∞` the value `w₀ z`; likewise at
  every point `z` of `Z'` in `D_{r⁻¹}`, for the readings at `∞` and the masses `m'`, with the
  value `w₀ (invChart.symm z)`.

This puts together `exists_pos_forall_tendsto_sphereMap_comp_subseq_off_finset` and
`Floer.JHSimplex.exists_pos_forall_le_exists_strictMono_bubbleTreeSpheres_onePoint`. -/
theorem exists_pos_forall_exists_le_exists_strictMono_bubbleTreeSpheres_sphereMap
    (σ : JHSimplex ω n) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
      ⦃γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))⦄
      ⦃x : ∀ k, Trajectory σ (γx k) (γy k) (β k)⦄
      ⦃v : ∀ k, (x k).domain.V⦄ (hv : ∀ k, v k ∉ range (x k).domain.cylinders)
      ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄ ⦃E₀ : ℝ⦄,
      (∀ k, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (g k)) →
      (∀ k, (x k).energy ≤ E₀) →
      ∃ (b₀ : orderPolytope (Fin n)) (r : ℝ) (Z Z' : Finset (ℝ × ℝ)) (v₀ v₀' : ℝ × ℝ → M)
        (m m' : ℝ × ℝ → ℝ) (w₀ : OnePoint ℂ → M),
        1 < r ∧ r < 2 ∧
        ↑Z ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 ∧
        ↑Z' ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 ∧
        (∀ z ∈ Z, ‖equivRealProdCLM.symm z‖ ≠ r) ∧ (∀ z ∈ Z', ‖equivRealProdCLM.symm z‖ ≠ r⁻¹) ∧
        -- The limit sphere and its readings.
        ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w₀ ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (σ.J b₀) w₀ ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z,
          w₀ (equivRealProdCLM.symm y) = v₀ y) ∧
        (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z',
          w₀ (invChart.symm (equivRealProdCLM.symm y)) = v₀' y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v₀ (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀)
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v₀' (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀')
          (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
        (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r → δ ≤ m z) ∧
        (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ → δ ≤ m' z) ∧
        ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          Tendsto (fun k ↦ ((x (ψ k)).flowLine ((x (ψ k)).domain.attachedIndex (v (ψ k)))).curve
            (OnePoint.cylinderCoord ((x (ψ k)).domain.attachmentPoint (v (ψ k)))).1) atTop
            (𝓝 b₀) ∧
          -- The convergence off the bubbling points.
          TendstoLocallyC1On I e
            (fun k y ↦ (x (ψ k)).sphereMap (hv (ψ k)) (g (ψ k) (equivRealProdCLM.symm y))) v₀
            atTop (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
          TendstoLocallyUniformlyOn
            (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
              (fun y ↦ (x (ψ k)).sphereMap (hv (ψ k)) (g (ψ k) (equivRealProdCLM.symm y))))
            (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀) atTop
            (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z) ∧
          TendstoLocallyC1On I e
            (fun k y ↦ (x (ψ k)).sphereMap (hv (ψ k))
              (g (ψ k) (invChart.symm (equivRealProdCLM.symm y)))) v₀'
            atTop (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
          TendstoLocallyUniformlyOn
            (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
              (fun y ↦ (x (ψ k)).sphereMap (hv (ψ k))
                (g (ψ k) (invChart.symm (equivRealProdCLM.symm y)))))
            (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀') atTop
            (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z') ∧
          -- The masses and the energy.
          (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r →
            ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                  (fun y ↦ (x (ψ k)).sphereMap (hv (ψ k)) (g (ψ k) (equivRealProdCLM.symm y))) y)
              atTop (𝓝 (m z + ∫ y in ball z ε \ {z},
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀ y))) ∧
          (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ →
            ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
                  (fun y ↦ (x (ψ k)).sphereMap (hv (ψ k))
                    (g (ψ k) (invChart.symm (equivRealProdCLM.symm y)))) y)
              atTop (𝓝 (m' z + ∫ y in ball z ε \ {z},
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀' y))) ∧
          Tendsto (fun k ↦ (x (ψ k)).sphereEnergy (hv (ψ k))) atTop
            (𝓝 (ω.energy (σ.J b₀)
                (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
                (complexCurveOrientation ℂ (OnePoint ℂ)) w₀ +
              ((∑ z ∈ Z with z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r, m z) +
                ∑ z ∈ Z' with z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹, m' z))) ∧
          -- The trees of spheres at the bubbling points, attached.
          (∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r →
            ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
                (fun k y ↦ (x (ψ k)).sphereMap (hv (ψ k)) (g (ψ k) (equivRealProdCLM.symm y)))
                (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m z),
              T.IsBalanced η ∧ (∀ j, (∀ y y', T.v j y = T.v j y') → 2 ≤ (T.Z j).card) ∧
              (∀ ⦃a b : T.ι⦄, T.parent a = Option.some b →
                T.sphere a ∞ = T.sphere b (equivRealProdCLM.symm (T.w a))) ∧
              T.sphere T.root ∞ = w₀ (equivRealProdCLM.symm z)) ∧
          (∀ z ∈ Z', z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ →
            ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
                (fun k y ↦ (x (ψ k)).sphereMap (hv (ψ k))
                  (g (ψ k) (invChart.symm (equivRealProdCLM.symm y))))
                (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m' z),
              T.IsBalanced η ∧ (∀ j, (∀ y y', T.v j y = T.v j y') → 2 ≤ (T.Z j).card) ∧
              (∀ ⦃a b : T.ι⦄, T.parent a = Option.some b →
                T.sphere a ∞ = T.sphere b (equivRealProdCLM.symm (T.w a))) ∧
              T.sphere T.root ∞ = w₀ (invChart.symm (equivRealProdCLM.symm z))) := by
  obtain ⟨δ, hδ, H⟩ :=
    exists_pos_forall_tendsto_sphereMap_comp_subseq_off_finset σ he he_inj
  refine ⟨δ, hδ, fun γx γy β x v hv g E₀ hg hE ↦ ?_⟩
  obtain ⟨ψ, b₀, r, Z, Z', v₀, v₀', m, m', w₀, hψ, hb, hr1, hr2, hZ, hZ', hZr, hZr', hw₀C, hw₀hol,
      hw₀, hw₀', hv₀, hconv, hint, hdens, hv₀', hconv', hint', hdens', hm, hm', hlim⟩ :=
    H hv hg hE
  -- The spheres along `ψ`, and the bubbling points in `D_r` and `D_{r⁻¹}`.
  obtain ⟨hw, hhol, hD, hD', hvint, hvint'⟩ :=
    contMDiff_isPseudoholomorphic_integrableOn_sphereMap_comp (fun k ↦ hv (ψ k))
      (fun k ↦ hg (ψ k)) hr1 hr2 hint hint'
  have hr' : r⁻¹ ≤ 2 := (inv_le_one_of_one_le₀ hr1.le).trans one_le_two
  have hsub : equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 :=
    preimage_mono (ball_subset_ball hr2.le)
  have hsub' : equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) r⁻¹ ⊆
      equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 :=
    preimage_mono (ball_subset_ball hr')
  obtain ⟨η₁, hη₁, htree⟩ :=
    σ.exists_pos_forall_le_exists_strictMono_bubbleTreeSpheres_onePoint he he_inj hb hw hhol hD
      hD' hvint hvint' (fun z hz hzr ↦ (hm z hz hzr).2) (fun z hz hzr ↦ (hm' z hz hzr).2)
      (fun z hz hzr ↦ hδ.trans_le (hm z hz hzr).1) (fun z hz hzr ↦ hδ.trans_le (hm' z hz hzr).1)
      hw₀C.continuous
      (fun y hy ↦ hconv.tendsto_apply y (sdiff_subset_sdiff_left hsub hy))
      (fun y hy ↦ hconv'.tendsto_apply y (sdiff_subset_sdiff_left hsub' hy))
      (fun y hy ↦ hw₀ y (sdiff_subset_sdiff_left hsub hy))
      (fun y hy ↦ hw₀' y (sdiff_subset_sdiff_left hsub' hy))
  refine ⟨b₀, r, Z, Z', v₀, v₀', m, m', w₀, hr1, hr2, hZ, hZ', hZr, hZr', hw₀C, hw₀hol, hw₀, hw₀',
    hv₀, hint, hv₀', hint', fun z hz hzr ↦ (hm z hz hzr).1, fun z hz hzr ↦ (hm' z hz hzr).1, η₁,
    hη₁, fun η hη hηη₁ ↦ ?_⟩
  obtain ⟨χ, hχ, hT, hT'⟩ := htree hη hηη₁
  have hχt := hχ.tendsto_atTop
  exact ⟨ψ ∘ χ, hψ.comp hχ, hb.comp hχt, hconv.comp_tendsto hχt,
    hdens.comp_tendsto hχt, hconv'.comp_tendsto hχt,
    hdens'.comp_tendsto hχt,
    fun z hz hzr ↦ (hm z hz hzr).2.mono fun _ h ↦ h.comp hχt,
    fun z hz hzr ↦ (hm' z hz hzr).2.mono fun _ h ↦ h.comp hχt, hlim.comp hχt, hT, hT'⟩

end SymplecticGeometry.Floer.Trajectory

end
