/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Close
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.DiscClass
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.PinchDiscs
import SymplecticGeometry.Topology.Homotopy.CylinderLoopHomotopy
import SymplecticGeometry.Topology.Homotopy.Equiconnecting

/-!
# The class of cylinders of one level of a limit of Floer trajectories

Let `u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)` be the shifted cylinder maps of a sequence of
Floer trajectories. Suppose that they converge, locally uniformly through `e`, to a continuous
cylinder `v` off the translates of its bubbling points `Z`, that `v` runs from the loop `γ₀` to the
loop `γ₁`, and that the loops of `u_k` at the two ends converge to `γ₀` and `γ₁` uniformly in `k`:
for every `ε > 0` there is `R` such that, for all large `k`, the loop of `u_k` at a height
`s ≤ -R` is `ε`-close to `γ₀`, and at a height `s ≥ R` to `γ₁`. These are the hypotheses that a
single level, without breaking, gives. Let `T z` be balanced trees of spheres at the points
`z ∈ Z`, along a subsequence `χ`, whose spheres are attached to each other and to `v`, as
`exists_pos_forall_le_exists_strictMono_forall_mem_isAttachedBubbleTree_and_spheres_cylinderMap`
gives.

This file shows that, for an equiconnecting map `l` of `M` on `W` and all large `k`, the end loops
of the cylinder `i_{χ k}` of `x_{χ k}` are `W`-close to `γ₀` and `γ₁`, and that its class of
cylinders (`SymplecticGeometry.Floer.PreTrajectory.cylinderClass`), minus the class of `v`
between the classes along the connecting paths of the end loops
(`SymplecticGeometry.CylinderClass.ofEquiconnecting`), is minus the sum of the spherical classes
of all the spheres of the trees, in the second homology of `M`.

## Proof

* Choose an open strip `c < im < c + 1` that holds `Z` and meets no other translate of `Z`, and a
  radius `ρ` so small that the closed discs about the points of `Z` lie in the strip, are
  disjoint, `v` stays close on each to its value at the centre, which is the value of the root
  sphere at `∞`, and the disc about each point carries the classes of its tree
  (`exists_pos_forall_eventually_sphericalClass_doubledDisc_eq_neg_sum_cylinderMap`).
* On the closed strip, off the discs of radius `ρ / 2`, the cylinders `u_k` are close to `v` for
  large `k`: on a compact piece `|s| ≤ R` by the local uniform convergence, and for `|s| ≥ R`
  since both are close to the end loops (`eventually_forall_dist_apply_lt_of_forall_tendsto`).
* So the comparison of a cylinder close to another off small discs
  (`CylinderClass.exists_coe_ofAsymptotic_vsub_eq_sum_sphericalClass_doubledDisc`, in the namespace
  `SymplecticGeometry`)
  writes the difference of the classes as the sum of the classes of the doubled discs, each of
  which is minus the sum of the classes of its tree. Translating the cylinder does not change its
  class (`SymplecticGeometry.CylinderClass.ofAsymptotic_comp_add`).

## Main results

* `SymplecticGeometry.eventually_forall_dist_apply_lt_of_forall_tendsto`: a periodic cylinder
  whose loops converge jointly in `t` to a loop is uniformly close to it.

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_eventually_coe_cylinderClass_vsub_eq_neg_sum_sphericalClass`: the class of
  cylinders of one level.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint

open Complex (equivRealProdCLM)

namespace SymplecticGeometry

/-- **A periodic cylinder whose loops converge to a loop is uniformly close to it.** Let
`w : ℝ × ℝ → X` be continuous and `1`-periodic in `t`, and suppose that `w (s, t)` tends to the
loop of `x` at `t ∈ [0, 1]` as `s` tends to `l` and `t` to its limit. Then, measured through a
continuous map `e` into a metric space, `w (s, t)` is `ε`-close to `x t` for all `t` and all `s`
near `l`. -/
theorem eventually_forall_dist_apply_lt_of_forall_tendsto {X F : Type*} [TopologicalSpace X]
    [PseudoMetricSpace F] {e : X → F} (he : Continuous e) {w : ℝ × ℝ → X} (hw : Continuous w)
    (hper : ∀ s t, w (s, t + 1) = w (s, t)) {x : C(AddCircle (1 : ℝ), X)} {l : Filter ℝ}
    (h : ∀ t : unitInterval, Tendsto w (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t : ℝ, dist (e (w (s, t))) (e (x t)) < ε := by
  have hT := ((ContinuousMap.continuous_postcomp ⟨e, he⟩).tendsto _).comp
    (tendsto_cylinderLoops_of_forall_tendsto hw h)
  filter_upwards [Metric.tendsto_nhds.1 hT ε hε] with s hs t
  have hft : Int.fract t ∈ unitInterval := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hw' : w (s, t) = w (s, Int.fract t) := by
    rw [Int.fract, ← (show Periodic (fun t ↦ w (s, t)) 1 from hper s).sub_int_mul_eq ⌊t⌋,
      mul_one]
  have hx : x t = x.toLoop ⟨Int.fract t, hft⟩ := by
    rw [ContinuousMap.toLoop_apply, mul_one, AddCircle.coe_fract]
  rw [hw', hx]
  have hd := (ContinuousMap.dist_apply_le_dist (⟨Int.fract t, hft⟩ : unitInterval)).trans_lt hs
  simpa only [comp_apply, ContinuousMap.comp_apply, cylinderLoops_apply, ContinuousMap.coe_mk,
    Path.coe_toContinuousMap] using hd

/-- **A strip that holds a finite set of the unit strip and none of its other translates.** For a
finite set `Z` of points of `ℝ × [0, 1)` there is `c` such that every point of `Z` has its second
coordinate in `(c, c + 1)`, and every point `y` with second coordinate in `[c, c + 1]` whose
reduction `(y.1, Int.fract y.2)` lies in `Z` lies itself in `Z`. -/
theorem exists_forall_mem_Ioo_and_mem_of_fract_mem {Z : Finset (ℝ × ℝ)}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) :
    ∃ c : ℝ, (∀ z ∈ Z, z.2 ∈ Ioo c (c + 1)) ∧
      ∀ y : ℝ × ℝ, y.2 ∈ Icc c (c + 1) → (y.1, Int.fract y.2) ∈ Z → y ∈ Z := by
  obtain ⟨τ, hτ1, hτ⟩ : ∃ τ : ℝ, τ < 1 ∧ ∀ z ∈ Z, z.2 ≤ τ := by
    refine ⟨(insert 0 (Z.image Prod.snd)).max' (by simp), ?_,
      fun z hz ↦ Finset.le_max' _ _ (by simpa using Or.inr ⟨z.1, hz⟩)⟩
    rcases Finset.mem_insert.1 (Finset.max'_mem (insert 0 (Z.image Prod.snd)) (by simp))
      with h0 | hmem
    · rw [h0]; exact one_pos
    · obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 hmem
      rw [← hz']; exact (hZ hz).2.2
  refine ⟨(τ - 1) / 2, fun z hz ↦ ⟨by linarith [(hZ hz).2.1], by linarith [hτ z hz]⟩,
    fun y hy hmem ↦ ?_⟩
  have hfl := Int.fract_add_floor y.2
  have hw2 : Int.fract y.2 ≤ τ := hτ _ hmem
  rcases lt_trichotomy ⌊y.2⌋ 0 with hn | hn | hn
  · have : (⌊y.2⌋ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 hn
    linarith [hy.1]
  · have hy' : (y.1, Int.fract y.2) = y := by
      ext
      · rfl
      · rw [hn, Int.cast_zero, add_zero] at hfl; exact hfl
    rwa [hy'] at hmem
  · have : (1 : ℝ) ≤ ⌊y.2⌋ := by exact_mod_cast hn
    linarith [hy.2, Int.fract_nonneg y.2]

/-- **Locally uniform convergence off the translates of a finite set, with uniform ends, is
uniform on a strip off small discs.** Let `f k` converge to `g` locally uniformly at the points
`y` with `(y.1, Int.fract y.2) ∉ Z`, and let the strip `c ≤ y.2 ≤ c + 1` meet the translates of
`Z` only in `Z`. Suppose that `f k (s, t)` is close to `α t` for `s ≤ -R` and to `β t` for
`s ≥ R`, uniformly in `t` and for all large `k`, where `R` depends only on the bound, and that
`g (s, t)` tends to `α t` as `s → -∞` and to `β t` as `s → +∞`, uniformly in `t`. Then, for
every `ε > 0`, `ρ > 0` and all large `k`, `f k` is `ε`-close to `g` at every point of the strip
whose distance in `ℂ` from each point of `Z` is at least `ρ`. -/
theorem eventually_forall_dist_lt_of_tendstoLocallyUniformlyOn {ι F : Type*}
    [PseudoMetricSpace F] {l : Filter ι} {f : ι → ℝ × ℝ → F} {g : ℝ × ℝ → F}
    {Z : Finset (ℝ × ℝ)} {c : ℝ} {α β : ℝ → F}
    (hconv : TendstoLocallyUniformlyOn f g l {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hZ : ∀ y : ℝ × ℝ, y.2 ∈ Icc c (c + 1) → (y.1, Int.fract y.2) ∈ Z → y ∈ Z)
    (hf₀ : ∀ ε > 0, ∃ R, ∀ᶠ k in l, ∀ s ≤ -R, ∀ t, dist (f k (s, t)) (α t) < ε)
    (hf₁ : ∀ ε > 0, ∃ R, ∀ᶠ k in l, ∀ s ≥ R, ∀ t, dist (f k (s, t)) (β t) < ε)
    (hg₀ : ∀ ε > 0, ∀ᶠ s in atBot, ∀ t, dist (g (s, t)) (α t) < ε)
    (hg₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, dist (g (s, t)) (β t) < ε)
    {ε : ℝ} (hε : 0 < ε) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k in l, ∀ y : ℝ × ℝ, y.2 ∈ Icc c (c + 1) →
      (∀ z ∈ Z, ρ ≤ ‖equivRealProdCLM.symm y - equivRealProdCLM.symm z‖) →
      dist (f k y) (g y) < ε := by
  obtain ⟨R₀, hR₀⟩ := hf₀ (ε / 2) (half_pos hε)
  obtain ⟨R₁, hR₁⟩ := hf₁ (ε / 2) (half_pos hε)
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.1 (hg₀ (ε / 2) (half_pos hε))
  obtain ⟨R₃, hR₃⟩ := eventually_atTop.1 (hg₁ (ε / 2) (half_pos hε))
  set R := max (max R₀ R₁) (max (-R₂) R₃)
  have hR₀R : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR₁R : R₁ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR₂R : -R₂ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₃R : R₃ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  -- The compact piece `|s| ≤ R` of the strip off the discs, where the convergence is uniform.
  set K : Set (ℝ × ℝ) := (Icc (-R) R ×ˢ Icc c (c + 1)) ∩
    {y | ∀ z : Z, ρ ≤ ‖equivRealProdCLM.symm y - equivRealProdCLM.symm z.val‖}
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun z ↦ isClosed_le continuous_const
      (continuous_norm.comp (equivRealProdCLM.symm.continuous.sub continuous_const))
  have hKsub : K ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := by
    rintro y ⟨⟨-, hy2⟩, hyz⟩ hmem
    have := hyz ⟨y, hZ y hy2 hmem⟩
    simp only [sub_self, norm_zero] at this
    linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 ((hconv.mono hKsub).tendstoUniformlyOn hK) ε hε,
    hR₀, hR₁] with k hkU hk₀ hk₁
  intro y hy hyz
  by_cases hR' : y.1 ∈ Icc (-R) R
  · rw [dist_comm]
    exact hkU y ⟨⟨hR', hy⟩, fun z ↦ hyz z.val z.prop⟩
  · rcases not_and_or.1 hR' with hs | hs
    · replace hs : y.1 ≤ -R := (not_le.1 hs).le
      calc dist (f k y) (g y) ≤ dist (f k (y.1, y.2)) (α y.2) + dist (α y.2) (g (y.1, y.2)) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hk₀ y.1 (by linarith) y.2)
            (by rw [dist_comm]; exact hR₂ y.1 (by linarith) y.2)
        _ = ε := add_halves ε
    · replace hs : R ≤ y.1 := (not_le.1 hs).le
      calc dist (f k y) (g y) ≤ dist (f k (y.1, y.2)) (β y.2) + dist (β y.2) (g (y.1, y.2)) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hk₁ y.1 (by linarith) y.2)
            (by rw [dist_comm]; exact hR₃ y.1 (by linarith) y.2)
        _ = ε := add_halves ε

namespace Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **The class of cylinders of one level, without breaking.** Under the hypotheses of
`exists_pos_forall_eventually_forall_dist_lt_sphere_level_cylinderMap`, write
`u_k (s, t) = x_k.cylinderMap i_k (c_k + s, t)`. Suppose moreover that:

* the limit `v` is continuous, and its loops tend to the loop `γ₀` as `s → -∞` and to `γ₁` as
  `s → +∞`;
* the `u_k` converge to `v`, locally uniformly through `e`, at the points `y` with
  `(y.1, Int.fract y.2) ∉ Z`;
* the loops of `u_k` at the ends converge to `γ₀` and `γ₁` uniformly in `k`: for every `ε > 0`
  there is `R` such that, for all large `k`, `u_k (s, t)` is `ε`-close to `γ₀ t` for `s ≤ -R` and
  to `γ₁ t` for `s ≥ R`, measured through `e`.

These last hypotheses are what a level without breaking gives at the two ends of its cylinder. Let
`l` be an equiconnecting map of `M` on `W`. There is `η₁ > 0` with the following property. Let
`η < η₁`, `χ` a subsequence, and for each `z ∈ Z` let `T z` be a tree of spheres at `z` as in
that theorem, balanced for `η`, whose spheres are attached to each other, and such that `v y`
tends to the value at `∞` of the root sphere of `T z` as `y → z`, `y ≠ z`.

Then for all large `k`, the loops at the two ends of the cylinder `i_{χ k}` of `x_{χ k}` are
`W`-close to `γ₀` and `γ₁`, and the class of cylinders of that cylinder, minus the class along
the connecting paths from its first end loop to `γ₀`, followed by the class of `v`, followed by
the reverse of the class along the connecting paths from its second end loop to `γ₁`, is minus
the sum of the spherical classes of all the spheres of the trees `T z`, in the second homology of
`M`. -/
theorem exists_pos_forall_eventually_coe_cylinderClass_vsub_eq_neg_sum_sphericalClass
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
    {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop γx)}
    {x : (k : ℕ) → Trajectory σ γx (γy k) (β k)}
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
    {γ₀ γ₁ : C(AddCircle (1 : ℝ), M)} (hv : Continuous v)
    (hv₀ : ∀ t : unitInterval, Tendsto v (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀.toLoop t)))
    (hv₁ : ∀ t : unitInterval, Tendsto v (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁.toLoop t)))
    (hconv : TendstoLocallyUniformlyOn
      (fun k y ↦ e ((x k).cylinderMap (i k) (c k + y.1, y.2))) (fun y ↦ e (v y)) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hend₀ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≤ -R, ∀ t : ℝ,
      dist (e ((x k).cylinderMap (i k) (c k + s, t))) (e (γ₀ t)) < ε)
    (hend₁ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≥ R, ∀ t : ℝ,
      dist (e ((x k).cylinderMap (i k) (c k + s, t))) (e (γ₁ t)) < ε)
    {W : Set (M × M)} {l : M × M → unitInterval → M} (h : TauCeti.IsEquiconnecting W l) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, η < η₁ → ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ →
      ∀ T : ∀ z : Z, SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
          (fun k w ↦ σ.flowLineHamiltonian ((x (χ k)).flowLine (i (χ k))) (c (χ k) + w.1, w.2))
          (σ.J (ℓ.curve z.val.1)) e
          (fun k w ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + w.1, w.2))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m z.val),
      (∀ z, (T z).IsBalanced η) → (∀ z, (T z).IsAttached (T z).sphere) →
      (∀ z, Tendsto v (𝓝[≠] z.val) (𝓝 ((T z).sphere (T z).root ∞))) →
      ∀ᶠ k in atTop,
        ∃ (h₀ : ∀ θ, ((x (χ k)).loop (i (χ k)).castSucc θ, γ₀ θ) ∈ W)
          (h₁ : ∀ θ, ((x (χ k)).loop (i (χ k)).succ θ, γ₁ θ) ∈ W),
          ↑((x (χ k)).cylinderClass (i (χ k)) -ᵥ
              (CylinderClass.ofEquiconnecting h _ _ h₀).trans
                ((CylinderClass.ofAsymptotic hv
                    (fun s ↦ by simpa using (hvper s 0).symm) hv₀ hv₁).trans
                  (CylinderClass.ofEquiconnecting h _ _ h₁).symm) :
              torusClasses
                (ZerothHomotopy.mk ((x (χ k)).loop (i (χ k)).castSucc))) =
            ((-∑ z : Z, ∑ j, sphericalClass
                ⟨(T z).sphere j, ((T z).contMDiff_sphere j).continuous⟩ :
                sphericalClasses M 1) :
              ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) := by
  classical
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨δ, hδ, hδW⟩ :=
    h.exists_pos_forall_dist_lt_imp_mem_and_dist_apply_lt he.continuous he_inj one_pos
  have hεW : ∀ p q, dist (e p) (e q) < δ → (p, q) ∈ W := fun p q hpq ↦ (hδW p q hpq).1
  obtain ⟨ε', hε', hε'δ, hpinch⟩ :=
    CylinderClass.exists_coe_ofAsymptotic_vsub_eq_sum_sphericalClass_doubledDisc (ι := Z)
      he.continuous he_inj h hδ hεW
  obtain ⟨η₁, hη₁, hdisc⟩ :=
    exists_pos_forall_eventually_sphericalClass_doubledDisc_eq_neg_sum_cylinderMap he he_inj hZ
      hvper hvint hm h
  refine ⟨η₁, hη₁, fun η hη χ hχ T hTb hTa hTv ↦ ?_⟩
  set p : Z → M := fun z ↦ (T z).sphere (T z).root ∞
  set zc : Z → ℂ := fun z ↦ equivRealProdCLM.symm z.val with hzc_def
  -- The limit takes at each bubbling point the value of the root sphere of its tree at `∞`.
  have hvz : ∀ z : Z, v z.val = p z := fun z ↦
    tendsto_nhds_unique ((hv.tendsto _).mono_left nhdsWithin_le_nhds) (hTv z)
  -- The reading of a map of `ℝ × ℝ` in `ℂ`.
  have hre : ∀ q : ℂ, ((q.re, q.im) : ℝ × ℝ) = equivRealProdCLM q := fun q ↦ rfl
  have hzc : ∀ z : Z, ((zc z).re, (zc z).im) = z.val := fun z ↦ by
    rw [hre, hzc_def]; exact equivRealProdCLM.apply_symm_apply z.val
  -- An open strip `c₀ < im < c₀ + 1` that holds `Z` and meets no other translate of `Z`.
  obtain ⟨c₀, hZc, hstrip⟩ := exists_forall_mem_Ioo_and_mem_of_fract_mem hZ
  -- Radii on which `v` stays close to its values at the bubbling points.
  have hvc : ∀ z : Z, ∃ r > 0, ∀ q : ℂ, dist q (zc z) < r →
      dist (e (v (q.re, q.im))) (e (p z)) < ε' / 2 := fun z ↦ by
    have hcont : Continuous fun q : ℂ ↦ e (v (q.re, q.im)) :=
      he.continuous.comp (hv.comp (Complex.continuous_re.prodMk Complex.continuous_im))
    have := Metric.continuousAt_iff.1 (hcont.continuousAt (x := zc z)) (ε' / 2) (half_pos hε')
    simpa only [hzc, hvz] using this
  choose r hr hrv using hvc
  -- A radius `ρ` for the discs.
  have hlt : ∀ a > (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < a := fun a ha ↦
    nhdsWithin_le_nhds (eventually_lt_nhds ha)
  have hE1 := eventually_all.2 fun z : Z ↦ hdisc hη hχ z.prop (T z) (hTb z) (hTa z)
  have hE2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z : Z, ρ < r z :=
    eventually_all.2 fun z ↦ hlt _ (hr z)
  have hE3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z : Z, ρ < z.val.2 - c₀ ∧ ρ < c₀ + 1 - z.val.2 :=
    eventually_all.2 fun z ↦ (hlt _ (by linarith [(hZc z.val z.prop).1])).and
      (hlt _ (by linarith [(hZc z.val z.prop).2]))
  have hE4 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z z' : Z, z ≠ z' → ρ + ρ < dist (zc z) (zc z') := by
    refine eventually_all.2 fun z ↦ eventually_all.2 fun z' ↦ ?_
    by_cases hzz : z = z'
    · exact .of_forall fun _ h ↦ (h hzz).elim
    · have hd : 0 < dist (zc z) (zc z') :=
        dist_pos.2 fun h ↦ hzz (Subtype.ext (equivRealProdCLM.symm.injective h))
      filter_upwards [hlt _ (half_pos hd)] with ρ hρ _
      linarith
  obtain ⟨ρ, hρD, hρr, hρs, hρd, hρ⟩ :=
    (hE1.and (hE2.and (hE3.and (hE4.and self_mem_nhdsWithin)))).exists
  have hρ : 0 < ρ := hρ
  have hzc2 : ∀ z : Z, (zc z).im = z.val.2 := fun z ↦ congrArg Prod.snd (hzc z)
  have hDs : ∀ z : Z, closedBall (zc z) ρ ⊆ Complex.im ⁻¹' Ioo c₀ (c₀ + 1) := by
    intro z q hq
    have h1 := (Complex.abs_im_le_norm (q - zc z)).trans (mem_closedBall_iff_norm.1 hq)
    rw [Complex.sub_im, hzc2, abs_le] at h1
    obtain ⟨h2, h3⟩ := hρs z
    exact ⟨by linarith, by linarith⟩
  have hdisj : Pairwise fun z z' : Z ↦ Disjoint (closedBall (zc z) ρ) (closedBall (zc z') ρ) :=
    fun z z' hne ↦ closedBall_disjoint_closedBall (hρd z z' hne)
  -- Heights beyond which the cylinders `u_k` are close to the end loops.
  obtain ⟨R₀, hR₀⟩ := hend₀ (ε' / 4) (by positivity)
  obtain ⟨R₁, hR₁⟩ := hend₁ (ε' / 4) (by positivity)
  -- On the strip, off the small discs, the cylinders `u_k` are close to `v` for large `k`.
  have hcl := eventually_forall_dist_lt_of_tendstoLocallyUniformlyOn hconv hstrip hend₀ hend₁
    (fun ε hε ↦ eventually_forall_dist_apply_lt_of_forall_tendsto he.continuous hv hvper hv₀ hε)
    (fun ε hε ↦ eventually_forall_dist_apply_lt_of_forall_tendsto he.continuous hv hvper hv₁ hε)
    (half_pos hε') (half_pos hρ)
  filter_upwards [eventually_all.2 fun z ↦ hρD z hρ, hχ.tendsto_atTop.eventually hcl,
    hχ.tendsto_atTop.eventually hR₀, hχ.tendsto_atTop.eventually hR₁] with k hkD hkc hk₀ hk₁
  set u : ℝ × ℝ → M := fun q ↦ (x (χ k)).cylinderMap (i (χ k)) (c (χ k) + q.1, q.2)
  have hsymm : ∀ q : ℂ, equivRealProdCLM.symm (q.re, q.im) = q := fun q ↦ by
    rw [hre, ContinuousLinearEquiv.symm_apply_apply]
  have hclose : ∀ q : ℂ, q.im ∈ Icc c₀ (c₀ + 1) → (∀ z : Z, ρ / 2 ≤ ‖q - zc z‖) →
      dist (e (u (q.re, q.im))) (e (v (q.re, q.im))) < ε' / 2 := fun q hq hqz ↦
    hkc (q.re, q.im) hq fun z hz ↦ by rw [hsymm]; exact hqz ⟨z, hz⟩
  -- The cylinder `u` and its ends.
  have hu : Continuous u := (x (χ k)).continuous_cylinderMap _ |>.comp
    ((continuous_const.add continuous_fst).prodMk continuous_snd)
  have hloop : ∀ s, u (s, 0) = u (s, 1) := fun s ↦ ((x (χ k)).cylinderMap_one _ _).symm
  have h₀ : ∀ t : unitInterval, Tendsto u (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (((x (χ k)).loop (i (χ k)).castSucc).toLoop t)) := fun t ↦
    ((x (χ k)).tendsto_cylinderMap_atBot _ t).comp
      ((tendsto_atBot_add_const_left _ _ tendsto_id).prodMap tendsto_id)
  have h₁ : ∀ t : unitInterval, Tendsto u (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (((x (χ k)).loop (i (χ k)).succ).toLoop t)) := fun t ↦
    ((x (χ k)).tendsto_cylinderMap_atTop _ t).comp
      ((tendsto_atTop_add_const_left _ _ tendsto_id).prodMap tendsto_id)
  have hax : ∀ θ, dist (e ((x (χ k)).loop (i (χ k)).castSucc θ)) (e (γ₀ θ)) < δ := by
    intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hlim : Tendsto (fun s ↦ e (u (s, t))) atBot
        (𝓝 (e ((x (χ k)).loop (i (χ k)).castSucc t))) := by
      rw [PreTrajectory.loop_coe]
      exact (he.continuous.tendsto _).comp (((x (χ k)).tendsto_cylinderMap_atBot_nhds _ t).comp
        ((tendsto_atBot_add_const_left _ _ tendsto_id).prodMk tendsto_const_nhds))
    have hle : dist (e ((x (χ k)).loop (i (χ k)).castSucc t)) (e (γ₀ t)) ≤ ε' / 4 :=
      le_of_tendsto (hlim.dist tendsto_const_nhds)
        (eventually_atBot.2 ⟨-R₀, fun s hs ↦ (hk₀ s hs t).le⟩)
    linarith
  have hby : ∀ θ, dist (e ((x (χ k)).loop (i (χ k)).succ θ)) (e (γ₁ θ)) < δ := by
    intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hlim : Tendsto (fun s ↦ e (u (s, t))) atTop
        (𝓝 (e ((x (χ k)).loop (i (χ k)).succ t))) := by
      rw [PreTrajectory.loop_coe]
      exact (he.continuous.tendsto _).comp (((x (χ k)).tendsto_cylinderMap_atTop_nhds _ t).comp
        ((tendsto_atTop_add_const_left _ _ tendsto_id).prodMk tendsto_const_nhds))
    have hle : dist (e ((x (χ k)).loop (i (χ k)).succ t)) (e (γ₁ t)) ≤ ε' / 4 :=
      le_of_tendsto (hlim.dist tendsto_const_nhds)
        (eventually_atTop.2 ⟨R₁, fun s hs ↦ (hk₁ s hs t).le⟩)
    linarith
  -- The hypotheses of the comparison off the discs.
  have huv : ∀ q : ℂ, q.im ∈ Icc c₀ (c₀ + 1) → (∀ z : Z, q ∉ closedBall (zc z) ρ) →
      dist (e (u (q.re, q.im))) (e (v (q.re, q.im))) < ε' := fun q hq hqz ↦
    (hclose q hq fun z ↦ by
      have := hqz z
      rw [mem_closedBall_iff_norm, not_le] at this
      linarith).trans (half_lt_self hε')
  have hvp' : ∀ z : Z, ∀ q ∈ closedBall (zc z) ρ,
      dist (e (v (q.re, q.im))) (e (p z)) < ε' / 2 := fun z q hq ↦
    hrv z q ((mem_closedBall.1 hq).trans_lt (hρr z))
  have hup : ∀ (z : Z) (q : ℂ), ρ / 2 ≤ ‖q - zc z‖ → ‖q - zc z‖ ≤ ρ →
      dist (e (u (q.re, q.im))) (e (p z)) < ε' := by
    intro z q hq₁ hq₂
    have hqD : q ∈ closedBall (zc z) ρ := mem_closedBall_iff_norm.2 hq₂
    have hqs := hDs z hqD
    have hqz : ∀ z' : Z, ρ / 2 ≤ ‖q - zc z'‖ := by
      intro z'
      by_cases hzz : z = z'
      · exact hzz ▸ hq₁
      · by_contra hlt'
        rw [not_le] at hlt'
        exact (hdisj hzz).ne_of_mem hqD (mem_closedBall_iff_norm.2 (by linarith)) rfl
    calc _ ≤ dist (e (u (q.re, q.im))) (e (v (q.re, q.im))) +
          dist (e (v (q.re, q.im))) (e (p z)) := dist_triangle _ _ _
      _ < ε' / 2 + ε' / 2 :=
        add_lt_add (hclose q ⟨hqs.1.le, hqs.2.le⟩ hqz) (hvp' z q hqD)
      _ = ε' := add_halves ε'
  -- The sphere maps that agree with `u` on the discs.
  have hcu : ∀ z : Z, ContinuousOn (fun q : ℂ ↦ u (q.re, q.im)) (closedBall (zc z) ρ) :=
    fun _ ↦ (hu.comp (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn
  set w : Z → C(OnePoint ℂ, M) := fun z ↦
    doubledDisc (zc z) hρ _ _ (hcu z) (hcu z) (eqOn_refl _ _)
  have hwu : ∀ z : Z, ∀ q ∈ closedBall (zc z) ρ, w z q = u (q.re, q.im) := fun z q hq ↦
    doubledDisc_coe_of_mem_closedBall _ _ _ _ _ hq
  have hkey := hpinch hu hloop h₀ h₁ hv (fun s ↦ by simpa using (hvper s 0).symm) hv₀ hv₁ hax hby
    (fun s t ↦ (x (χ k)).cylinderMap_add_one _ _ _) hvper hρ hDs hdisj huv
    (fun z q hq ↦ (hvp' z q hq).trans (half_lt_self hε')) hup w hwu _
    fun _ ↦ rfl
  refine ⟨fun θ ↦ hεW _ _ (hax θ), fun θ ↦ hεW _ _ (hby θ), ?_⟩
  -- Translating the cylinder of `x_{χ k}` does not change its class.
  have hcls : (x (χ k)).cylinderClass (i (χ k)) = CylinderClass.ofAsymptotic hu hloop h₀ h₁ := by
    rw [PreTrajectory.cylinderClass_def,
      ← CylinderClass.ofAsymptotic_comp_add _ _ _ _ (c (χ k))]
    exact CylinderClass.ofAsymptotic_congr _ _ _ _ fun q ↦ by simp only [u, add_comm]
  rw [hcls, hkey, ← Finset.sum_neg_distrib (G := sphericalClasses M 1)]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  obtain ⟨_, hcl⟩ := hkD z (w z) (hwu z)
  exact hcl _ _ _

end Floer.Trajectory

end SymplecticGeometry

end
