/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSubsequence
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbling
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Equation
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeAttachment
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Attachment
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Energy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData
public import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart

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

* `SymplecticGeometry.Floer.HasAttachedBubbleTree`: a balanced and stable tree of spheres at a
  bubbling point, whose spheres are attached to each other and whose root takes a given value at
  `∞`; it passes to subsequences
  (`SymplecticGeometry.Floer.HasAttachedBubbleTree.comp_strictMono`).
* `Floer.JHSimplex.exists_pos_forall_le_exists_strictMono_bubbleTreeSpheres_onePoint`: for
  spheres over the simplex whose readings converge off the bubbling points to the readings of a
  continuous sphere `w₀`, there is `η₁ > 0` such that for every gap `0 < η ≤ η₁` there is one
  subsequence along which every bubbling point of either chart carries such a tree.
* `SymplecticGeometry.Floer.ChartBubbleTreeLimit`: the readings of sphere components in one chart
  converge off finitely many bubbling points, which carry masses and attached trees of spheres;
  it passes to subsequences (`SymplecticGeometry.Floer.ChartBubbleTreeLimit.compStrictMono`).
  Its bubbling points inside the radius, which carry the trees, are the Finset
  `SymplecticGeometry.Floer.ChartBubbleTreeLimit.bubblingZ`; a subsequence keeps them
  (`SymplecticGeometry.Floer.ChartBubbleTreeLimit.compStrictMonoBubblingZEquiv`).
* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit`: reparametrized sphere components
  of a sequence of trajectories converge to a limit sphere, in both charts, with the convergence
  of the energy; it passes to subsequences
  (`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.compStrictMono`). The limit of the
  energies, the energy of the limit sphere plus the masses of the bubbling points, is
  `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.totalEnergy`.
* `Floer.Trajectory.exists_pos_forall_exists_forall_le_exists_strictMono_sphereBubbleTreeLimit`:
  for the sphere components of a sequence of trajectories of bounded energy, reparametrized by
  pseudoholomorphic diffeomorphisms of the Riemann sphere, the smooth limit sphere `w₀` of
  `Floer.Trajectory.exists_pos_forall_tendsto_sphereMap_comp_subseq_off_finset`, and, for every
  gap small enough, one subsequence along which the spheres have a `SphereBubbleTreeLimit` with
  that limit sphere: only the subsequence and the trees depend on the gap.

## Proof

The trees are those of
`Floer.JHSimplex.exists_pos_forall_le_exists_strictMono_isBubbleTree_and_eq_sum_energy_onePoint`,
taken along a subsequence on which parameters `p_k` of the structures, with `σ.J (φ p_k) = σ.J b_k`
and `p_k` in a compact set, converge
(`SymplecticGeometry.exists_isCompact_forall_exists_tendsto_subseq_orderPolytope`). In each
chart, as in that file, the readings solve the Floer equation for the uniform data of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData` on a disc of `ℂ` about
`0` that holds the bubbling points. The attachment of a level to its parent is then the library's
`IsNondegenerate.exists_pos_forall_isAttached_sphere_parametric`, in the namespace
`TauCeti.SmoothTwoForm`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeAttachment.lean`), which
needs the parameters to converge. The root of the tree at `z` is a level of the identity rescaling
at `z` whose normalisation keeps the mass of `z` up to the gap (the field `unit` of
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsBalanced`), so the reading of `w₀`, the limit of the
readings, tends to the value of the root at `∞` near `z`
(`Floer.JHSimplex.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_onePoint`), and that is the
value of `w₀` at `z` by continuity of `w₀`. The gap is taken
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

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {F : Type*} [NormedAddCommGroup F]

/-- **An attached tree of spheres at a bubbling point.** For maps `u k : ℝ × ℝ → M`, a point `z`,
a mass `m`, a gap `η` and a point `p` of `M`, there is a
`TauCeti.SmoothTwoForm.BubbleTreeSpheres` `T` of the `u k`, for the zero Hamiltonians, the
structure `J`, the root at `z` with centres `0` and scales `1` and the mass `m`, which is an
attached tree with root value `p` for `η`
(`TauCeti.SmoothTwoForm.BubbleTreeSpheres.IsAttachedTree`): balanced for `η` and stable, whose
spheres are attached to each other, and whose root sphere takes the value `p` at `∞`. -/
def HasAttachedBubbleTree (ω : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (e : M → F) (η : ℝ) (u : ℕ → ℝ × ℝ → M) (z : ℝ × ℝ) (m : ℝ) (p : M) : Prop :=
  ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J e u
      (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z m, T.IsAttachedTree η p

variable {J : SmoothAlmostComplexStructure I M} {e : M → F} {η : ℝ} {u : ℕ → ℝ × ℝ → M}
  {z : ℝ × ℝ} {m : ℝ} {p : M}

/-- The definition of `HasAttachedBubbleTree`. -/
theorem hasAttachedBubbleTree_iff : HasAttachedBubbleTree ω J e η u z m p ↔
    ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J e u
        (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z m, T.IsAttachedTree η p :=
  Iff.rfl

/-- An attached tree of spheres of the maps `u k` gives one of the `u (χ k)`, for a strictly
increasing `χ`: the tree read along `χ` (`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`).
-/
theorem HasAttachedBubbleTree.comp_strictMono (h : HasAttachedBubbleTree ω J e η u z m p)
    {χ : ℕ → ℕ} (hχ : StrictMono χ) : HasAttachedBubbleTree ω J e η (fun k ↦ u (χ k)) z m p := by
  have hP := IsConvergentRoot.comp_strictMono (c₀ := z) hχ
  obtain ⟨T, hT⟩ := hasAttachedBubbleTree_iff.1 h
  exact hasAttachedBubbleTree_iff.2
    ⟨T.compStrictMono hχ hP, (T.isAttachedTree_compStrictMono_iff hχ hP).2 hT⟩

end SymplecticGeometry.Floer

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

/-- One chart of `exists_pos_forall_le_exists_strictMono_bubbleTreeSpheres_onePoint`: for the
readings `y ↦ w_k (c y)` of smooth spheres `w_k`, pseudoholomorphic for the structures
`σ.J (φ (p k))` with `p k ∈ C` and `p k → p₀`, in a map `c` that is the restriction to `ℂ` of a
Möbius transformation, converging off `Z` to the reading `y ↦ w₀ (c y)` of a continuous sphere
`w₀`, there is, for every structure `J₀` on `M`, a `δ₀ > 0` such that, along any subsequence
and for every gap `η < δ₀`, every `BubbleTreeSpheres` for `J₀` at a bubbling point `z ∈ Z ∩ V`
of mass `m z` that is balanced for `η` and stable is an attached tree
(`TauCeti.SmoothTwoForm.BubbleTreeSpheres.IsAttachedTree`) whose root takes at `∞` the value of
`w₀` at `c z`. -/
private theorem exists_pos_forall_sphere_infty_eq_of_reading (σ : JHSimplex ω n)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {U C : Set (Fin (n + 1) → ℝ)} {φ : (Fin (n + 1) → ℝ) → orderPolytope (Fin n)} (hU : IsOpen U)
    (hCU : C ⊆ U) (hC : IsCompact C) (hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U)
    {p : ℕ → Fin (n + 1) → ℝ} {p₀ : Fin (n + 1) → ℝ} (hpC : ∀ k, p k ∈ C)
    (hp : Tendsto p atTop (𝓝 p₀))
    {w : ℕ → OnePoint ℂ → M} (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      OnePoint.almostComplexStructure (σ.J (φ (p k))) (w k))
    {c : ℂ → OnePoint ℂ} (hc : ∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {Z : Finset (ℝ × ℝ)} {m : ℝ × ℝ → ℝ}
    {w₀ : OnePoint ℂ → M} (hw₀ : Continuous w₀)
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun y ↦ w₀ (c (equivRealProdCLM.symm y)))) (V \ ↑Z))
    (hm : ∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (c (equivRealProdCLM.symm y))) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w₀ (c (equivRealProdCLM.symm y))) y)))
    (hv : ∀ y ∈ V \ ↑Z, Tendsto (fun k ↦ w k (c (equivRealProdCLM.symm y))) atTop
      (𝓝 (w₀ (c (equivRealProdCLM.symm y)))))
    (J₀ : SmoothAlmostComplexStructure I M) :
    ∃ δ₀ > 0, ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃η : ℝ⦄, η < δ₀ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z → z ∈ V →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (IsConvergentRoot z) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m z), T.IsBalanced η → T.IsStable →
        T.IsAttachedTree η (w₀ (c (equivRealProdCLM.symm z))) := by
  -- A disc of `ℂ` about `0` whose real coordinates hold `Z`, and data uniform over
  -- `C × closedBall 0 R`, which holds that disc.
  obtain ⟨R, hZR⟩ := exists_subset_preimage_equivRealProdCLM_symm_ball Z.finite_toSet.isBounded
  obtain ⟨c₀, B, hF⟩ := σ.exists_isUniformFloerData_J_comp_closedBall hU hCU hφ he R
  -- The thresholds of the attachment of a level to its parent and of the root to the limit.
  obtain ⟨δa, hδa, hatt⟩ :=
    σ.isNondegenerate.exists_pos_forall_isAttached_sphere_parametric (J₀ := J₀)
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 R) hF
  obtain ⟨δb, hδb, hroot⟩ :=
    σ.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_onePoint he he_inj R
  refine ⟨min δa δb, lt_min hδa hδb, fun χ hχ η hηδ z hz hzV T hT hTs ↦ ⟨⟨hT, hTs, ?_⟩, ?_⟩⟩
  · obtain ⟨hsm, hlin, hint⟩ :=
      σ.eventually_contMDiffOn_and_isComplexLinearMap_and_integrableOn_onePoint
        (fun k ↦ hw (χ k)) (fun k ↦ hhol (χ k)) (p := p ∘ χ) (fun _ ↦ rfl) hc
        (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R)
    exact hatt (p := p ∘ χ) (hηδ.trans_le (min_le_left _ _)) (hp.comp hχ.tendsto_atTop)
      (.of_forall fun k ↦ hpC _) (isOpen_ball.preimage equivRealProdCLM.symm.continuous)
      (preimage_equivRealProdCLM_symm_ball_subset_closedBall R) (hZR (Finset.mem_coe.2 hz)) hsm
      hlin hint T hT
  · -- The root is a level of the identity rescaling at `z` that keeps the mass `m z` up to `η`.
    have hl := T.isBubbleLevel T.root
    rw [T.s_root, T.ε_root, T.w_root] at hl
    have hunit := (hT.unit T.root).2
    rw [T.mass_root] at hunit
    rw [T.sphere_infty]
    have : T2Space M := .of_injective_continuous he_inj he.continuous
    -- By continuity of `w₀`, the limit of its reading at `z` is its value at `z`.
    obtain ⟨g, hg⟩ := hc
    have hcont : Continuous fun y : ℝ × ℝ ↦ w₀ (c (equivRealProdCLM.symm y)) := by
      simp only [hg]
      exact hw₀.comp ((continuous_const_smul g).comp
        (continuous_coe.comp equivRealProdCLM.symm.continuous))
    exact tendsto_nhds_unique (hroot (b := φ ∘ p) hw hhol ⟨g, hg⟩ hV hvint hm hv hχ hz hzV
        (hZR (Finset.mem_coe.2 hz)) hl hunit
        (hηδ.trans_le (min_le_right _ _)))
      ((hcont.tendsto z).mono_left nhdsWithin_le_nhds)

/-- **The bubble trees of spheres over the simplex, with their spheres attached.** Under the
hypotheses of `exists_pos_forall_le_exists_strictMono_isBubbleTree_and_eq_sum_energy_onePoint`,
let `w₀ : OnePoint ℂ → M` be continuous, and suppose that, at every `y ∈ V \ Z`, the affine
readings `w_k y` converge to `w₀ y`, and that, at every `y ∈ V' \ Z'`, the readings
`w_k (invChart.symm y)` at `∞` converge to `w₀ (invChart.symm y)`. There is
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

That is, `z` has a `SymplecticGeometry.Floer.HasAttachedBubbleTree` of the value `w₀ z`.

The same holds, along the same subsequence, at every point `z` of `Z'` in `V'`, for the readings at
`∞` and the masses `m'`, with `w₀ (invChart.symm z)` in the last point. -/
theorem exists_pos_forall_le_exists_strictMono_bubbleTreeSpheres_onePoint
    (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {b : ℕ → orderPolytope (Fin n)} {b₀ : orderPolytope (Fin n)} (hb : Tendsto b atTop (𝓝 b₀))
    {w : ℕ → OnePoint ℂ → M} (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      OnePoint.almostComplexStructure (σ.J (b k)) (w k))
    {V V' : Set (ℝ × ℝ)} (hV : IsOpen V) (hV' : IsOpen V') {Z Z' : Finset (ℝ × ℝ)}
    {m m' : ℝ × ℝ → ℝ} {w₀ : OnePoint ℂ → M} (hw₀ : Continuous w₀)
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun y ↦ w₀ (equivRealProdCLM.symm y))) (V \ ↑Z))
    (hvint' : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun y ↦ w₀ (invChart.symm (equivRealProdCLM.symm y)))) (V' \ ↑Z'))
    (hm : ∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (equivRealProdCLM.symm y)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w₀ (equivRealProdCLM.symm y)) y)))
    (hm' : ∀ z ∈ Z', z ∈ V' → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (invChart.symm (equivRealProdCLM.symm y))) y) atTop
      (𝓝 (m' z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w₀ (invChart.symm (equivRealProdCLM.symm y))) y)))
    (hm₀ : ∀ z ∈ Z, z ∈ V → 0 < m z) (hm₀' : ∀ z ∈ Z', z ∈ V' → 0 < m' z)
    (hv : ∀ y ∈ V \ ↑Z, Tendsto (fun k ↦ w k (equivRealProdCLM.symm y)) atTop
      (𝓝 (w₀ (equivRealProdCLM.symm y))))
    (hv' : ∀ y ∈ V' \ ↑Z', Tendsto (fun k ↦ w k (invChart.symm (equivRealProdCLM.symm y))) atTop
      (𝓝 (w₀ (invChart.symm (equivRealProdCLM.symm y))))) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (∀ z ∈ Z, z ∈ V →
        HasAttachedBubbleTree ω (σ.J b₀) e η (fun k y ↦ w (χ k) (equivRealProdCLM.symm y)) z
          (m z) (w₀ (equivRealProdCLM.symm z))) ∧
      (∀ z ∈ Z', z ∈ V' →
        HasAttachedBubbleTree ω (σ.J b₀) e η
          (fun k y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y))) z (m' z)
          (w₀ (invChart.symm (equivRealProdCLM.symm z)))) := by
  -- A parametrization of the simplex, smooth on an open set and onto from a compact subset, and
  -- parameters of the structures, converging along a subsequence `ψ₀`.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ :=
    exists_isCompact_forall_exists_tendsto_subseq_orderPolytope n
  replace hφ : ContDiffOn ℝ 2 (fun p ↦ (φ p : Fin n → ℝ)) U := hφ.of_le (by simp)
  obtain ⟨p, p₀, ψ₀, hpC, hφp, -, hψ₀, hp₀, -⟩ := hφC b
  have hhol' (k : ℕ) : IsPseudoholomorphic
      OnePoint.almostComplexStructure (σ.J (φ (p (ψ₀ k))))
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
    (c := fun z : ℂ ↦ (z : OnePoint ℂ)) exists_forall_coe_eq_smul hV hw₀ hvint hmψ
    (fun y hy ↦ (hv y hy).comp hψ₀.tendsto_atTop) (σ.J b₀)
  obtain ⟨δ', hδ', hatt'⟩ := exists_pos_forall_sphere_infty_eq_of_reading σ he he_inj hU hCU hC
    hφ (p := p ∘ ψ₀) (fun k ↦ hpC _) hp₀ (w := fun k ↦ w (ψ₀ k)) (fun k ↦ hw _) hhol'
    ⟨_, invChart_symm_eq_smul⟩ hV' hw₀ hvint' hmψ'
    (fun y hy ↦ (hv' y hy).comp hψ₀.tendsto_atTop) (σ.J b₀)
  have hδδ : 0 < min δ δ' := lt_min hδ hδ'
  refine ⟨min η₁ (min δ δ' / 2), lt_min hη₁ (half_pos hδδ), fun η hη hηη₁ ↦ ?_⟩
  have hηδ : η < min δ δ' := (hηη₁.trans (min_le_right _ _)).trans_lt (half_lt_self hδδ)
  obtain ⟨χ, hχ, hT, hT'⟩ := htree hη (hηη₁.trans (min_le_left _ _))
  refine ⟨ψ₀ ∘ χ, hψ₀.comp hχ, fun z hz hzV ↦ ?_, fun z hz hzV ↦ ?_⟩
  · obtain ⟨-, T, hTb, hTs⟩ := hT z hz hzV
    exact hasAttachedBubbleTree_iff.2
      ⟨T, hatt hχ (hηδ.trans_le (min_le_left _ _)) hz hzV T hTb hTs⟩
  · obtain ⟨-, T, hTb, hTs⟩ := hT' z hz hzV
    exact hasAttachedBubbleTree_iff.2
      ⟨T, hatt' hχ (hηδ.trans_le (min_le_right _ _)) hz hzV T hTb hTs⟩

end SymplecticGeometry.Floer.JHSimplex

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}

/-! ### The limit of the readings of a sphere component in one chart -/

/-- **The limit of the readings of a sphere component in one chart, with its trees of spheres.**
For maps `u k : ℝ × ℝ → M`, the readings of sphere components in a chart of the Riemann sphere, a
map `w : ℂ → M`, the reading of a limit sphere in that chart, a radius `ρ`, a bound `δ` and a
gap `η`, write `D_s` for the Euclidean disc `|z| < s` in the real coordinates
`Complex.equivRealProdCLM`, and call `y ↦ w (equivRealProdCLM.symm y)` the reading of `w` in
them. This structure gives a finite set `Z ⊆ D_2` of bubbling points, none on the circle
`|z| = ρ`, and masses `m`, which vanish off the points of `Z` in `D_ρ`, such that:

* off `Z`, on `D_2`, the reading of `w` is `C¹` and has integrable energy density, and the `u k`
  converge to it in the sense of `SymplecticGeometry.TendstoLocallyC1On`, with their energy
  densities converging locally uniformly to that of the reading of `w`;
* every point `z` of `Z` in `D_ρ` has mass `m z ≥ δ`: for small `ε > 0`, the energies of the
  `u k` over `ball z ε` converge to `m z` plus the energy of the reading of `w` over the
  punctured ball;
* every point `z` of `Z` in `D_ρ` carries a `TauCeti.SmoothTwoForm.BubbleTreeSpheres` `T` of the
  `u k`, for the zero Hamiltonians, the structure `J`, the root at `z` with centres `0` and scales
  `1` and the mass `m z`, which is balanced for `η` and stable, whose spheres are attached to each
  other, and whose root sphere takes at `∞` the value of `w` at `z`. -/
@[ext]
structure ChartBubbleTreeLimit (ω : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
    (e : M → F) (δ η : ℝ) (u : ℕ → ℝ × ℝ → M) (w : ℂ → M) (ρ : ℝ) where
  /-- The bubbling points. -/
  Z : Finset (ℝ × ℝ)
  /-- The masses at the bubbling points. -/
  m : ℝ × ℝ → ℝ
  /-- The bubbling points lie in the disc of radius `2`. -/
  subset_ball : ↑Z ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2
  /-- No bubbling point lies on the circle of radius `ρ`. -/
  norm_ne : ∀ z ∈ Z, ‖equivRealProdCLM.symm z‖ ≠ ρ
  /-- The masses vanish off the bubbling points in the disc of radius `ρ`. -/
  support_subset : support m ⊆ ↑Z ∩ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) ρ
  /-- The reading of `w` is `C¹` off the bubbling points. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (fun y ↦ w (equivRealProdCLM.symm y))
    (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z)
  /-- The energy density of the reading of `w` is integrable off the bubbling points. -/
  integrableOn : IntegrableOn
    (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) fun y ↦ w (equivRealProdCLM.symm y))
    (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z)
  /-- The masses of the bubbling points in the disc of radius `ρ` are at least `δ`. -/
  le_mass : ∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) ρ → δ ≤ m z
  /-- The maps converge to the reading of `w` in `C¹` off the bubbling points. -/
  tendstoLocallyC1On : TendstoLocallyC1On I e u (fun y ↦ w (equivRealProdCLM.symm y)) atTop
    (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z)
  /-- The energy densities converge locally uniformly off the bubbling points. -/
  tendstoLocallyUniformlyOn_floerEnergyDensity : TendstoLocallyUniformlyOn
    (fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k))
    (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) fun y ↦ w (equivRealProdCLM.symm y)) atTop
    (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 \ ↑Z)
  /-- Each bubbling point in the disc of radius `ρ` carries its mass. -/
  tendsto_setIntegral_ball : ∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) ρ →
    ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k) y)
      atTop (𝓝 (m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w (equivRealProdCLM.symm y)) y))
  /-- Each bubbling point in the disc of radius `ρ` carries a balanced, stable tree of spheres,
  attached to each other and, at the root, to `w`. -/
  hasAttachedBubbleTree : ∀ z ∈ Z, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) ρ →
    HasAttachedBubbleTree ω J e η u z (m z) (w (equivRealProdCLM.symm z))

namespace ChartBubbleTreeLimit

variable {J : SmoothAlmostComplexStructure I M} {e : M → F} {δ η : ℝ} {u : ℕ → ℝ × ℝ → M}
  {w : ℂ → M} {ρ : ℝ} (L : ChartBubbleTreeLimit ω J e δ η u w ρ) {χ : ℕ → ℕ} (hχ : StrictMono χ)

/-- **The limit in one chart along a subsequence.** For a strictly increasing `χ : ℕ → ℕ`, a
`ChartBubbleTreeLimit` of the maps `u k` gives one of the `u (χ k)`, with the same bubbling
points and masses, the trees read along `χ`
(`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`). -/
@[expose] def compStrictMono :
    ChartBubbleTreeLimit ω J e δ η (fun k ↦ u (χ k)) w ρ where
  Z := L.Z
  m := L.m
  subset_ball := L.subset_ball
  norm_ne := L.norm_ne
  support_subset := L.support_subset
  contMDiffOn := L.contMDiffOn
  integrableOn := L.integrableOn
  le_mass := L.le_mass
  tendstoLocallyC1On := L.tendstoLocallyC1On.comp_tendsto hχ.tendsto_atTop
  tendstoLocallyUniformlyOn_floerEnergyDensity :=
    TendstoLocallyUniformlyOn.comp_tendsto
      (F := fun k ↦ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k))
      L.tendstoLocallyUniformlyOn_floerEnergyDensity hχ.tendsto_atTop
  tendsto_setIntegral_ball z hz hzρ :=
    (L.tendsto_setIntegral_ball z hz hzρ).mono fun _ h ↦ h.comp hχ.tendsto_atTop
  hasAttachedBubbleTree z hz hzρ := (L.hasAttachedBubbleTree z hz hzρ).comp_strictMono hχ

omit [FiniteDimensional ℝ E] in
@[simp]
theorem compStrictMono_Z : (L.compStrictMono hχ).Z = L.Z :=
  rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem compStrictMono_m : (L.compStrictMono hχ).m = L.m :=
  rfl

/-! ### The bubbling points inside the radius -/

/-- The bubbling points `z` of `L` with `|z| < ρ`: those that carry a tree of spheres. -/
noncomputable def bubblingZ : Finset (ℝ × ℝ) :=
  L.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < ρ

omit [FiniteDimensional ℝ E] in
theorem bubblingZ_def : L.bubblingZ = L.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < ρ :=
  (rfl)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem compStrictMono_bubblingZ : (L.compStrictMono hχ).bubblingZ = L.bubblingZ := by
  rw [bubblingZ_def, bubblingZ_def, compStrictMono_Z]

/-- **The bubbling points along a subsequence are those of `L`** (`compStrictMono_bubblingZ`), as
an equivalence of their subtypes that keeps each point. It carries an index of the trees of the
limit along `χ` to an index of the trees of `L`, where a rewrite cannot, since the types of the
trees depend on the index. -/
@[expose] def compStrictMonoBubblingZEquiv : (L.compStrictMono hχ).bubblingZ ≃ L.bubblingZ :=
  Equiv.subtypeEquivRight fun _ ↦ by rw [compStrictMono_bubblingZ]

omit [FiniteDimensional ℝ E] in
@[simp]
theorem coe_compStrictMonoBubblingZEquiv (z : (L.compStrictMono hχ).bubblingZ) :
    (L.compStrictMonoBubblingZEquiv hχ z : ℝ × ℝ) = z :=
  (rfl)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem coe_compStrictMonoBubblingZEquiv_symm (z : L.bubblingZ) :
    ((L.compStrictMonoBubblingZEquiv hχ).symm z : ℝ × ℝ) = z :=
  (rfl)

omit [FiniteDimensional ℝ E] in
/-- **Only the bubbling points in the disc of radius `ρ` carry mass**: the sum of the masses over
`L.bubblingZ` is their sum over all of `Z`, since the masses vanish off that disc
(`support_subset`). -/
theorem sum_bubblingZ_m : ∑ z ∈ L.bubblingZ, L.m z = ∑ z ∈ L.Z, L.m z := by
  rw [bubblingZ_def]
  exact Finset.sum_filter_of_ne fun _ _ hz ↦ mem_ball_zero_iff.1 (L.support_subset hz).2

variable {L} {z : ℝ × ℝ}

omit [FiniteDimensional ℝ E] in
@[simp]
theorem mem_bubblingZ_iff : z ∈ L.bubblingZ ↔ z ∈ L.Z ∧ ‖equivRealProdCLM.symm z‖ < ρ := by
  rw [bubblingZ_def, Finset.mem_filter]

omit [FiniteDimensional ℝ E] in
theorem mem_Z_of_mem_bubblingZ (hz : z ∈ L.bubblingZ) : z ∈ L.Z :=
  (mem_bubblingZ_iff.1 hz).1

omit [FiniteDimensional ℝ E] in
theorem norm_lt_of_mem_bubblingZ (hz : z ∈ L.bubblingZ) : ‖equivRealProdCLM.symm z‖ < ρ :=
  (mem_bubblingZ_iff.1 hz).2

omit [FiniteDimensional ℝ E] in
/-- In the closed disc of radius `ρ`, the bubbling points of `L` are the points of
`L.bubblingZ`, since none lies on the circle of radius `ρ` (`norm_ne`). -/
theorem mem_bubblingZ_iff_of_norm_le (hz : ‖equivRealProdCLM.symm z‖ ≤ ρ) :
    z ∈ L.bubblingZ ↔ z ∈ L.Z :=
  ⟨mem_Z_of_mem_bubblingZ, fun h ↦ mem_bubblingZ_iff.2 ⟨h, hz.lt_of_ne (L.norm_ne z h)⟩⟩

omit [FiniteDimensional ℝ E] in
/-- `mem_bubblingZ_iff_of_norm_le` for the point of `ℝ × ℝ` of a complex number `w` with
`‖w‖ ≤ ρ`. -/
theorem equivRealProdCLM_mem_bubblingZ_iff_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    equivRealProdCLM w ∈ L.bubblingZ ↔ equivRealProdCLM w ∈ L.Z :=
  mem_bubblingZ_iff_of_norm_le (by rwa [ContinuousLinearEquiv.symm_apply_apply])

omit [FiniteDimensional ℝ E] in
/-- The points of `L.bubblingZ` lie in the disc of radius `ρ`. -/
theorem mem_ball_of_mem_bubblingZ (hz : z ∈ L.bubblingZ) :
    equivRealProdCLM.symm z ∈ ball (0 : ℂ) ρ :=
  mem_ball_zero_iff.2 (norm_lt_of_mem_bubblingZ hz)

omit [FiniteDimensional ℝ E] in
/-- Each point of `L.bubblingZ` carries its mass (`ChartBubbleTreeLimit.tendsto_setIntegral_ball`,
stated on membership in `L.bubblingZ`). -/
theorem tendsto_setIntegral_ball_of_mem_bubblingZ (hz : z ∈ L.bubblingZ) :
    ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) (u k) y)
      atTop (𝓝 (L.m z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w (equivRealProdCLM.symm y)) y)) :=
  L.tendsto_setIntegral_ball z (mem_Z_of_mem_bubblingZ hz) (mem_ball_of_mem_bubblingZ hz)

omit [FiniteDimensional ℝ E] in
/-- Each point of `L.bubblingZ` carries a balanced, stable tree of spheres attached to `w`
(`ChartBubbleTreeLimit.hasAttachedBubbleTree`, stated on membership in `L.bubblingZ`). -/
theorem hasAttachedBubbleTree_of_mem_bubblingZ (hz : z ∈ L.bubblingZ) :
    HasAttachedBubbleTree ω J e η u z (L.m z) (w (equivRealProdCLM.symm z)) :=
  L.hasAttachedBubbleTree z (mem_Z_of_mem_bubblingZ hz) (mem_ball_of_mem_bubblingZ hz)

end ChartBubbleTreeLimit

namespace Trajectory

/-! ### The limit of one sphere component with its trees of spheres -/

open scoped Classical in
/-- **The limit of a sphere component with its trees of spheres.** For trajectories `x k`,
components `v k` of their domains that are not cylinders, diffeomorphisms `g k` of the Riemann
sphere, a bound `δ` and a gap `η`, write `w_k = (x k).sphereMap (v k).property ∘ g k` and `D_s`
for the Euclidean disc `|z| < s` in the real coordinates `Complex.equivRealProdCLM`. This
structure gives a point `b₀` of the simplex, a radius `r ∈ (1, 2)` and a smooth sphere `w₀`,
pseudoholomorphic for the complex structure of the Riemann sphere and `σ.J b₀`, such that:

* the point of the simplex at the attachment point of `v k` tends to `b₀`;
* the readings of the `w_k` in the affine chart have the limit `w₀`, in the sense of
  `SymplecticGeometry.Floer.ChartBubbleTreeLimit` for the radius `r`, with bubbling points `Z`
  and masses `m` (`affine`); likewise their readings in the chart `invChart.symm` at `∞`, for the
  radius `r⁻¹`, with bubbling points `Z'` and masses `m'` (`atInfty`); the masses are at least
  `δ` and the trees balanced for `η`;
* the energies `Trajectory.sphereEnergy` of the `v k` converge to the energy of `w₀` plus the
  masses of the points of `Z` and of `Z'`, which vanish off `D_r` and `D_{r⁻¹}` respectively.

`exists_pos_forall_exists_forall_le_exists_strictMono_sphereBubbleTreeLimit` gives such a limit
along a subsequence. -/
structure SphereBubbleTreeLimit (e : M → F) (δ η : ℝ)
    (x : ∀ k, Trajectory σ (γx k) (γy k) (β k))
    (v : ∀ k, {v // v ∉ range (x k).domain.cylinders})
    (g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ) where
  /-- The limit point of the simplex. -/
  b₀ : orderPolytope (Fin n)
  /-- The radius that separates the two charts. -/
  r : ℝ
  /-- The limit sphere. -/
  w₀ : OnePoint ℂ → M
  /-- The radius is greater than `1`. -/
  one_lt_r : 1 < r
  /-- The radius is less than `2`. -/
  r_lt_two : r < 2
  /-- The limit sphere is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w₀
  /-- The limit sphere is pseudoholomorphic for `σ.J b₀`. -/
  isPseudoholomorphic :
    IsPseudoholomorphic OnePoint.almostComplexStructure
      (σ.J b₀) w₀
  /-- The point of the simplex at the attachment point tends to `b₀`. -/
  tendsto_curve : Tendsto (fun k ↦ ((x k).flowLine ((x k).domain.attachedIndex (v k))).curve
      (OnePoint.cylinderCoord ((x k).domain.attachmentPoint (v k))).1) atTop (𝓝 b₀)
  /-- The limit in the affine chart. -/
  affine : ChartBubbleTreeLimit ω (σ.J b₀) e δ η
    (fun k y ↦ (x k).sphereMap (v k).property (g k (equivRealProdCLM.symm y))) (fun z ↦ w₀ z) r
  /-- The limit in the chart at `∞`. -/
  atInfty : ChartBubbleTreeLimit ω (σ.J b₀) e δ η
    (fun k y ↦ (x k).sphereMap (v k).property (g k (invChart.symm (equivRealProdCLM.symm y))))
    (fun z ↦ w₀ (invChart.symm z)) r⁻¹
  /-- The energies converge to the energy of the limit sphere plus the masses
  (`SphereBubbleTreeLimit.totalEnergy`, by `tendsto_sphereEnergy_totalEnergy`). -/
  tendsto_sphereEnergy : Tendsto (fun k ↦ (x k).sphereEnergy (v k).property) atTop
    (𝓝 (ω.energy (σ.J b₀) OnePoint.almostComplexStructure
        (complexCurveOrientation ℂ (OnePoint ℂ)) w₀ +
      ((∑ z ∈ affine.Z, affine.m z) + ∑ z ∈ atInfty.Z, atInfty.m z)))

namespace SphereBubbleTreeLimit

variable {e : M → F} {δ η : ℝ} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}
  {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}
  (L : SphereBubbleTreeLimit e δ η x v g) {χ : ℕ → ℕ} (hχ : StrictMono χ)

/-- The radius of a sphere limit is positive. -/
theorem r_pos : 0 < L.r :=
  one_pos.trans L.one_lt_r

/-- The radius `L.r⁻¹` of the chart at `∞` of a sphere limit is less than `2`. -/
theorem inv_r_lt_two : L.r⁻¹ < 2 :=
  (inv_lt_one_of_one_lt₀ L.one_lt_r).trans one_lt_two

/-- **A regular point is read in one of the two charts.** If `w : ℂ` is a bubbling point of
neither chart of a sphere limit `L` (`equivRealProdCLM w ∉ L.affine.bubblingZ`, and
`equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ` if `w ≠ 0`), then `w` lies in the disc of radius `2`
of the affine chart and off `L.affine.Z`, or `w ≠ 0` and `w⁻¹` lies in the disc of radius `2` of
the chart at `∞` and off `L.atInfty.Z`. -/
theorem notMem_affine_Z_or_notMem_atInfty_Z {w : ℂ}
    (hw : equivRealProdCLM w ∉ L.affine.bubblingZ)
    (hw' : w ≠ 0 → equivRealProdCLM w⁻¹ ∉ L.atInfty.bubblingZ) :
    (‖w‖ < 2 ∧ equivRealProdCLM w ∉ L.affine.Z) ∨
      (w ≠ 0 ∧ ‖w⁻¹‖ < 2 ∧ equivRealProdCLM w⁻¹ ∉ L.atInfty.Z) := by
  rcases le_or_gt ‖w‖ L.r with hr | hr
  · -- In the closed disc of radius `L.r`, `w` is read in the affine chart.
    exact .inl ⟨hr.trans_lt L.r_lt_two, fun hZ ↦
      hw ((ChartBubbleTreeLimit.equivRealProdCLM_mem_bubblingZ_iff_of_norm_le hr).2 hZ)⟩
  · -- Outside it, `w⁻¹` is read in the chart at `∞`, at `‖w⁻¹‖ < L.r⁻¹`.
    have hw0 : w ≠ 0 := norm_pos_iff.1 (L.r_pos.trans hr)
    have hinv : ‖w⁻¹‖ < L.r⁻¹ := by
      rw [norm_inv]
      exact inv_strictAnti₀ L.r_pos hr
    exact .inr ⟨hw0, hinv.trans L.inv_r_lt_two, fun hZ ↦ hw' hw0
      ((ChartBubbleTreeLimit.equivRealProdCLM_mem_bubblingZ_iff_of_norm_le hinv.le).2 hZ)⟩

/-- **The limit of a sphere component along a subsequence.** For a strictly increasing
`χ : ℕ → ℕ`, a `SphereBubbleTreeLimit` of the components `v k` read through `g k` gives one of
the `v (χ k)` read through `g (χ k)`: the limit point, the radius, the limit sphere, the bubbling
points and the masses are the same, and the trees are read along `χ`
(`SymplecticGeometry.Floer.ChartBubbleTreeLimit.compStrictMono`). -/
@[expose] noncomputable def compStrictMono :
    SphereBubbleTreeLimit e δ η (fun k ↦ x (χ k)) (fun k ↦ v (χ k)) (fun k ↦ g (χ k)) where
  b₀ := L.b₀
  r := L.r
  w₀ := L.w₀
  one_lt_r := L.one_lt_r
  r_lt_two := L.r_lt_two
  contMDiff := L.contMDiff
  isPseudoholomorphic := L.isPseudoholomorphic
  tendsto_curve := L.tendsto_curve.comp hχ.tendsto_atTop
  affine := L.affine.compStrictMono hχ
  atInfty := L.atInfty.compStrictMono hχ
  tendsto_sphereEnergy := L.tendsto_sphereEnergy.comp hχ.tendsto_atTop

@[simp]
theorem compStrictMono_b₀ : (L.compStrictMono hχ).b₀ = L.b₀ :=
  rfl

@[simp]
theorem compStrictMono_r : (L.compStrictMono hχ).r = L.r :=
  rfl

@[simp]
theorem compStrictMono_w₀ : (L.compStrictMono hχ).w₀ = L.w₀ :=
  rfl

@[simp]
theorem compStrictMono_affine : (L.compStrictMono hχ).affine = L.affine.compStrictMono hχ :=
  rfl

@[simp]
theorem compStrictMono_atInfty : (L.compStrictMono hχ).atInfty = L.atInfty.compStrictMono hχ :=
  rfl

/-- **The total energy of a sphere limit.** The energy of the limit sphere `L.w₀` for `σ.J L.b₀`
plus the masses of the bubbling points of both charts. The energies of the components converge to
it (`tendsto_sphereEnergy_totalEnergy`). -/
noncomputable def totalEnergy : ℝ :=
  ω.energy (σ.J L.b₀) OnePoint.almostComplexStructure
      (complexCurveOrientation ℂ (OnePoint ℂ)) L.w₀ +
    ((∑ z ∈ L.affine.Z, L.affine.m z) + ∑ z ∈ L.atInfty.Z, L.atInfty.m z)

theorem totalEnergy_def : L.totalEnergy =
    ω.energy (σ.J L.b₀) OnePoint.almostComplexStructure
        (complexCurveOrientation ℂ (OnePoint ℂ)) L.w₀ +
      ((∑ z ∈ L.affine.Z, L.affine.m z) + ∑ z ∈ L.atInfty.Z, L.atInfty.m z) :=
  (rfl)

/-- The energies of the components converge to the total energy of the limit: the field
`tendsto_sphereEnergy`, stated with `totalEnergy`. -/
theorem tendsto_sphereEnergy_totalEnergy :
    Tendsto (fun k ↦ (x k).sphereEnergy (v k).property) atTop (𝓝 L.totalEnergy) := by
  rw [totalEnergy_def]
  exact L.tendsto_sphereEnergy

@[simp]
theorem compStrictMono_totalEnergy : (L.compStrictMono hχ).totalEnergy = L.totalEnergy := by
  simp [totalEnergy_def]

variable {L} in
/-- If `L` does not bubble at `∞`, no bubbling point of its chart at `∞` inside the radius is
`0`. -/
theorem equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ {z : ℝ × ℝ}
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) (hz : z ∈ L.atInfty.bubblingZ) :
    equivRealProdCLM.symm z ≠ 0 :=
  equivRealProdCLM.symm.map_ne_zero_iff.2
    (ne_of_mem_of_not_mem (ChartBubbleTreeLimit.mem_Z_of_mem_bubblingZ hz) hL)

variable {L} in
/-- A bubbling point of the affine chart of `L` differs from the point of the Riemann sphere that
`invChart.symm` gives to a bubbling point of its chart at `∞`, since the first lies in the disc
of radius `L.r` and the second in that of radius `L.r⁻¹`
(`OnePoint.coe_ne_invChart_symm_of_norm_le_of_norm_lt`). -/
theorem coe_ne_invChart_symm_of_mem_bubblingZ {z z' : ℝ × ℝ}
    (hz : z ∈ L.affine.bubblingZ) (hz' : z' ∈ L.atInfty.bubblingZ) :
    ((equivRealProdCLM.symm z : ℂ) : OnePoint ℂ) ≠ invChart.symm (equivRealProdCLM.symm z') :=
  coe_ne_invChart_symm_of_norm_le_of_norm_lt
    (ChartBubbleTreeLimit.norm_lt_of_mem_bubblingZ hz).le
    (ChartBubbleTreeLimit.norm_lt_of_mem_bubblingZ hz')

/-- **The bubbling points of both charts, read in the affine chart, are distinct.** If `L` does
not bubble at `∞`, the bubbling points `z` of `L.affine` and the points `1 / z` of the affine
chart, for the bubbling points `z` of `L.atInfty`, form together an injective family: the former
lie in the disc of radius `L.r` and the latter come from points `z ≠ 0` of the disc of radius
`L.r⁻¹` of the chart at `∞` (`OnePoint.injective_sumElim_coe_invChart_symm`). -/
theorem injective_sumElim_bubblingZ (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) :
    Function.Injective (Sum.elim (fun z : L.affine.bubblingZ ↦ z.val)
      fun z : L.atInfty.bubblingZ ↦ equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹) := by
  refine Function.Injective.of_comp (f := fun p ↦ ((equivRealProdCLM.symm p : ℂ) : OnePoint ℂ)) ?_
  convert OnePoint.injective_sumElim_coe_invChart_symm
    (equivRealProdCLM.symm.injective.comp Subtype.val_injective)
    (equivRealProdCLM.symm.injective.comp Subtype.val_injective)
    (fun z ↦ (ChartBubbleTreeLimit.norm_lt_of_mem_bubblingZ z.property).le)
    (fun z ↦ ChartBubbleTreeLimit.norm_lt_of_mem_bubblingZ z.property) using 1
  ext (z | z)
  · rfl
  · simp only [Function.comp_apply, Sum.elim_inr, ContinuousLinearEquiv.symm_apply_apply,
      OnePoint.invChart_symm_of_ne_zero
        (equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ hL z.property)]

end SphereBubbleTreeLimit

end Trajectory

end SymplecticGeometry.Floer

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The limit of the sphere components of trajectories, with its attached trees of spheres.**
Let `σ` be a family of Floer data over the `n`-simplex on a compact boundaryless manifold `M`,
and `e : M → F` an injective `C¹` map into a normed space. There is a threshold `δ > 0` with the
following property.

Let `x_k` be Floer trajectories of types `(σ, γx k, γy k, β k)` with energies `Trajectory.energy` at
most `E₀`, `v_k` components of their domains that are not cylinders, and `g_k` diffeomorphisms of
the Riemann sphere that are pseudoholomorphic for its complex structure. Then there are a point
`b₀` of the simplex, a radius `r`, a sphere `w₀`, finite sets `Z` and `Z'`, masses `m` and `m'`,
and `η₁ > 0`, such that for every gap `η` with `0 < η ≤ η₁` there are a subsequence `ψ` and a
`SphereBubbleTreeLimit e δ η` of the `v (ψ k)`, read through the `g (ψ k)`, whose limit point,
radius, limit sphere, bubbling points and masses, in the affine chart and in the chart at `∞`,
are these: only the subsequence and the trees of spheres depend on `η`.

This puts together `exists_pos_forall_tendsto_sphereMap_comp_subseq_off_finset` and
`Floer.JHSimplex.exists_pos_forall_le_exists_strictMono_bubbleTreeSpheres_onePoint`. -/
theorem exists_pos_forall_exists_forall_le_exists_strictMono_sphereBubbleTreeLimit
    (σ : JHSimplex ω n) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
      ⦃γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))⦄
      ⦃x : ∀ k, Trajectory σ (γx k) (γy k) (β k)⦄
      (v : ∀ k, {v // v ∉ range (x k).domain.cylinders})
      ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄ ⦃E₀ : ℝ⦄,
      (∀ k, IsPseudoholomorphic OnePoint.almostComplexStructure
        OnePoint.almostComplexStructure (g k)) →
      (∀ k, (x k).energy ≤ E₀) →
      ∃ (b₀ : orderPolytope (Fin n)) (r : ℝ) (w₀ : OnePoint ℂ → M) (Z Z' : Finset (ℝ × ℝ))
        (m m' : ℝ × ℝ → ℝ), ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L : SphereBubbleTreeLimit e δ η (fun k ↦ x (ψ k))
          (fun k ↦ v (ψ k)) (fun k ↦ g (ψ k)),
          L.b₀ = b₀ ∧ L.r = r ∧ L.w₀ = w₀ ∧ L.affine.Z = Z ∧ L.atInfty.Z = Z' ∧
          L.affine.m = m ∧ L.atInfty.m = m' := by
  obtain ⟨δ, hδ, H⟩ :=
    exists_pos_forall_tendsto_sphereMap_comp_subseq_off_finset σ he he_inj
  refine ⟨δ, hδ, fun γx γy β x v g E₀ hg hE ↦ ?_⟩
  have hv (k : ℕ) := (v k).property
  obtain ⟨ψ, b₀, r, Z, Z', m, m', w₀, hψ, hb, hr1, hr2, hZ, hZ', hZr, hZr', hw₀C, hw₀hol,
      hu₀, hconv, hint, hdens, hu₀', hconv', hint', hdens', hsupp, hsupp', hm, hm', hlim⟩ :=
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
      hD' hw₀C.continuous hvint hvint' (fun z hz hzr ↦ (hm z hz hzr).2)
      (fun z hz hzr ↦ (hm' z hz hzr).2) (fun z hz hzr ↦ hδ.trans_le (hm z hz hzr).1)
      (fun z hz hzr ↦ hδ.trans_le (hm' z hz hzr).1)
      (fun y hy ↦ hconv.tendsto_apply y (sdiff_subset_sdiff_left hsub hy))
      (fun y hy ↦ hconv'.tendsto_apply y (sdiff_subset_sdiff_left hsub' hy))
  refine ⟨b₀, r, w₀, Z, Z', m, m', η₁, hη₁, fun η hη hηη₁ ↦ ?_⟩
  obtain ⟨χ, hχ, hT, hT'⟩ := htree hη hηη₁
  have hχt := hχ.tendsto_atTop
  exact ⟨ψ ∘ χ, hψ.comp hχ,
    { b₀, r, w₀
      one_lt_r := hr1
      r_lt_two := hr2
      contMDiff := hw₀C
      isPseudoholomorphic := hw₀hol
      tendsto_curve := hb.comp hχt
      affine :=
        { Z, m
          subset_ball := hZ
          norm_ne := hZr
          support_subset := hsupp
          contMDiffOn := hu₀
          integrableOn := hint
          le_mass z hz hzr := (hm z hz hzr).1
          tendstoLocallyC1On := hconv.comp_tendsto hχt
          tendstoLocallyUniformlyOn_floerEnergyDensity := hdens.comp_tendsto hχt
          tendsto_setIntegral_ball z hz hzr := (hm z hz hzr).2.mono fun _ h ↦ h.comp hχt
          hasAttachedBubbleTree := hT }
      atInfty :=
        { Z := Z'
          m := m'
          subset_ball := hZ'
          norm_ne := hZr'
          support_subset := hsupp'
          contMDiffOn := hu₀'
          integrableOn := hint'
          le_mass z hz hzr := (hm' z hz hzr).1
          tendstoLocallyC1On := hconv'.comp_tendsto hχt
          tendstoLocallyUniformlyOn_floerEnergyDensity := hdens'.comp_tendsto hχt
          tendsto_setIntegral_ball z hz hzr := (hm' z hz hzr).2.mono fun _ h ↦ h.comp hχt
          hasAttachedBubbleTree := hT' }
      tendsto_sphereEnergy := hlim.comp hχt },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end SymplecticGeometry.Floer.Trajectory

end
