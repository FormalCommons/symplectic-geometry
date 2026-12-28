/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.Class
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.OfLevels
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ChainLevels
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelLimits
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelPointTrees
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelStable
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentTrees
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.TrajectoryEnergyLimit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderLevelSmooth

/-!
# The bubbling limit of a sequence of trajectories with a chain of levels, along a subsequence

Let `x ν` be stable Floer trajectories of type `(σ, γx, γy, β)` with energies at most `E₀` and a
constant number `L + 1` of cylinders, and let each cylinder `r` carry a chain of levels
(`SymplecticGeometry.IsLevelChain`): shifts `c r i ν`, periodic solutions `o r j` between the
levels, joined along periodic solutions `g r` at the ends of the cylinders, limit flow lines
`ℓ r i` of the shifted flow lines, with the vertices of the periodic solutions at their ends, no
energy lost away from the levels, and a lower bound on the energy near each level. This file
shows that, along a subsequence, the trajectories have a `SymplecticGeometry.Floer.BubblingLimit`
whose trajectory carries the limit of their energies.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_strictMono_bubblingLimit_tendsto_energy`: the
  statement above.

## Proof

The steps are those of the theorems of the earlier files, put together:

1. the levels are numbered by one index through `finSigmaFinEquiv`, and their limits are taken
   along one subsequence (`exists_pos_forall_tendsto_cylinderMap_chain_subseq_off_finset`);
   their flow lines are the given `ℓ r i`, since a flow line is determined by its value at `0`;
2. the trees of the sphere components of the trajectories
   (`exists_pos_forall_exists_strictMono_tendsto_sum_isAncestor_and_bubbleLevelTree`) show that
   each limit cylinder has a limit at each of its bubbling points, so it can be made smooth
   (`IsCylinderLevelLimit.exists_eqOn_contMDiff_floerOperator_eq_zero`);
3. the class theorem `exists_pos_forall_val_vsub_chain_eq_neg_sum_sphericalClass` gives its
   thresholds, and the trees of the sphere components are taken again with these thresholds;
   `exists_bubbleTreeSpheres_finset_bubbleLevelTree_of_forall_mem` gives the points and trees
   of the levels;
4. the class identity, the energy limit `tendsto_energy_of_chain_of_bubbleLevelTree` and the
   bubbling points of the levels whose limits do not depend on `s`
   (`IsStripLevelLimit.nonempty_of_forall_apply_eq`) give the data of
   `BubblingLimit.ofLevels`, whose energy is read by `BubblingLimit.energy_toTrajectory_ofLevels`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where subsequences are taken one after another.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M] {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **The bubbling limit of a sequence of trajectories, along a subsequence.** Let `ω` be a closed
two-form on a compact boundaryless Hausdorff manifold `M`, `σ` a family of Floer data over the
`n`-simplex, `e : M → F` an injective `C¹` map into a normed space, and `x ν` stable trajectories
of type `(σ, γx, γy, β)` with energies at most `E₀`, all with `L + 1` cylinders (`hL`).

The chain of levels is a hypothesis, as the breaking of trajectories is to give it: on each
cylinder `r`, shifts `c r i ν` for the levels `i : Fin (K r + 1)` and periodic solutions `o r j`
for `j : Fin (K r + 2)` forming a chain of levels through `e` (`hchain`), joined along the
periodic solutions `g r` from `γy` to `γx` (`ho₀`, `ho₁`, `hg₀`, `hg₁`); no energy lost away from
the levels (`hlost`); flow lines `ℓ r i`, limits of the shifted flow lines at `0` (`hℓ`), from
the vertex of `o r i` to that of `o r (i + 1)` (`hstart`, `hend`); and, at each level, energy at
least some `ħ > 0` over some compact set of the shifted cylinders, eventually (`hħ`). These give
the fields `tendsto_atBot`, `tendsto_atTop` (through `hchain`), `fst_orbit_castSucc`,
`fst_orbit_succ` (through `hstart`, `hend`), `vsub_chain_ofAsymptotic` (through `hchain` and
`hlost`) and `nonempty_of_cylinderMap_eq` (through `hħ`) of the limit.

Then there are a strictly monotone `ψ` and a bubbling limit `B` such that the energies of
`x (ψ ν)` tend to the energy of the trajectory of `B`. -/
theorem exists_strictMono_bubblingLimit_tendsto_energy (hω : ω.IsClosed)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {E₀ : ℝ}
    (x : ℕ → Trajectory σ γx γy β) (hx : ∀ ν, (x ν).IsStable) (hE : ∀ ν, (x ν).energy ≤ E₀)
    {L : ℕ} (hL : ∀ ν, (x ν).domain.length = L) {K : Fin (L + 1) → ℕ}
    (c : ∀ r, Fin (K r + 1) → ℕ → ℝ)
    (o : ∀ r, Fin (K r + 2) →
      Σ w : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH w t)) 1)
    (g : Fin (L + 2) →
      Σ w : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH w t)) 1)
    (ho₀ : ∀ r, o r 0 = g r.castSucc) (ho₁ : ∀ r, o r (Fin.last _) = g r.succ)
    (hg₀ : g 0 = ⟨Fin.last n, γy⟩) (hg₁ : g (Fin.last _) = ⟨0, γx⟩)
    (hchain : ∀ r, IsLevelChain e
      (fun ν ↦ (x ν).cylinderMap (Fin.cast (congrArg (· + 1) (hL ν).symm) r)) (c r)
      (fun j ↦ periodicSolutionLoop (o r j).2))
    (hlost : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀, (x ν).energyOn (fun q ↦ {s | ∀ r i,
      Fin.cast (congrArg (· + 1) (hL ν).symm) r = q → R < |s - c r i ν|}) < ε)
    (ℓ : ∀ r, Fin (K r + 1) → SimplexFlowLine n)
    (hℓ : ∀ r i, Tendsto (fun ν ↦ (x ν).flowLine (Fin.cast (congrArg (· + 1) (hL ν).symm) r)
      (c r i ν)) atTop (𝓝 (ℓ r i 0)))
    (hstart : ∀ r j, (o r j.castSucc).1 = (ℓ r j).startVertex)
    (hend : ∀ r j, (o r j.succ).1 = (ℓ r j).endVertex)
    (hħ : ∀ r i, ∃ S : Set (ℝ × ℝ), IsCompact S ∧ ∃ ħ > 0, ∀ᶠ ν in atTop,
      ħ ≤ ∫ y in S, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ σ.flowLineHamiltonian
          ((x ν).flowLine (Fin.cast (congrArg (· + 1) (hL ν).symm) r)) (c r i ν + w.1, w.2))
        (fun w ↦ (x ν).cylinderMap (Fin.cast (congrArg (· + 1) (hL ν).symm) r)
          (c r i ν + w.1, w.2)) y) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ B : BubblingLimit σ γx γy β,
      Tendsto (fun ν ↦ (x (ψ ν)).energy) atTop (𝓝 B.toTrajectory.energy) := by
  classical
  -- The levels, numbered by one index.
  set N := ∑ r, (K r + 1) - 1 with hN_def
  have hN : N + 1 = ∑ r, (K r + 1) :=
    Nat.sub_add_cancel (Finset.sum_pos (fun r _ ↦ Nat.succ_pos (K r)) Finset.univ_nonempty)
  let lev : Fin (N + 1) ≃ Σ r, Fin (K r + 1) := (finCongr hN).trans finSigmaFinEquiv.symm
  have hlev : ∀ i, finSigmaFinEquiv (lev i) = i.cast hN := fun i ↦ by simp [lev]
  -- 1. The limits of the levels along one subsequence.
  obtain ⟨δ, hδ, HLL⟩ := exists_pos_forall_tendsto_cylinderMap_chain_subseq_off_finset
    (σ := σ) (γx := γx) hω he he_inj
  obtain ⟨ψ₁, ℓ₀, Z₀, v₀, m₀, hψ₁, hLL⟩ := HLL (γy := fun _ ↦ γy) (β := fun _ ↦ β) (x := x) hE
    (fun ν j ↦ Fin.cast (congrArg (· + 1) (hL ν).symm) (lev j).1)
    (fun ν j ↦ c (lev j).1 (lev j).2 ν)
  -- The limits read on the chains of the cylinders.
  set Z : ∀ r, Fin (K r + 1) → Finset (ℝ × ℝ) := fun r i ↦ Z₀ (lev.symm ⟨r, i⟩) with hZ_def
  set v : ∀ r, Fin (K r + 1) → ℝ × ℝ → M := fun r i ↦ v₀ (lev.symm ⟨r, i⟩) with hv_def
  set m : ∀ r, Fin (K r + 1) → ℝ × ℝ → ℝ := fun r i ↦ m₀ (lev.symm ⟨r, i⟩) with hm_def
  have hcyl₀ := isCylinderLevelLimit_symm_apply (x := fun ν ↦ x (ψ₁ ν))
    (c := fun r i ν ↦ c r i (ψ₁ ν)) (fun ν ↦ hL (ψ₁ ν)) lev hLL
  -- Their flow lines are the given ones, since a flow line is determined by its value at `0`.
  have hcyl : ∀ r i, IsCylinderLevelLimit e δ E₀ (fun ν ↦ x (ψ₁ ν))
      (fun ν ↦ Fin.cast (congrArg (· + 1) (hL (ψ₁ ν)).symm) r) (fun ν ↦ c r i (ψ₁ ν))
      (ℓ r i) (Z r i) (v r i) (m r i) := fun r i ↦ by
    have hℓeq : ℓ₀ (lev.symm ⟨r, i⟩) = ℓ r i := SimplexFlowLine.ext_apply_zero
      (tendsto_nhds_unique (hcyl₀ r i).tendsto_flowLine
        ((hℓ r i).comp hψ₁.tendsto_atTop))
    exact hℓeq ▸ hcyl₀ r i
  -- No energy is lost away from the levels, along `ψ₁` and in the flat numbering.
  have hlostF : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀, (x (ψ₁ ν)).energyOn (fun q ↦ {s | ∀ l,
      Fin.cast (congrArg (· + 1) (hL (ψ₁ ν)).symm) (lev l).1 = q →
        R < |s - c (lev l).1 (lev l).2 (ψ₁ ν)|}) < ε := by
    intro ε hε
    obtain ⟨R, ν₀, h⟩ := hlost ε hε
    refine ⟨R, ν₀, fun ν hν ↦ ?_⟩
    convert h (ψ₁ ν) (hν.trans (hψ₁.id_le ν)) using 3 with q
    ext s
    refine ⟨fun h r i ↦ ?_, fun h l ↦ h _ _⟩
    have := h (lev.symm ⟨r, i⟩)
    rwa [Equiv.apply_symm_apply] at this
  -- 2. The trees of the sphere components, once with any thresholds: the limit cylinders have
  -- limits at their bubbling points.
  obtain ⟨δS, hδS, HS⟩ := exists_pos_forall_exists_strictMono_tendsto_sum_isAncestor_and_bubbleLevelTree
    σ hω he he_inj
  have hlimF := fun (w : ∀ r, Fin (K r + 1) → ℝ × ℝ → M)
      (hcyl : ∀ r i, IsCylinderLevelLimit e δ E₀ (fun ν ↦ x (ψ₁ ν))
      (fun ν ↦ Fin.cast (congrArg (· + 1) (hL (ψ₁ ν)).symm) r) (fun ν ↦ c r i (ψ₁ ν))
      (ℓ r i) (Z r i) (w r i) (m r i)) ↦
    HS (fun ν ↦ x (ψ₁ ν)) (fun ν ↦ hx _) (fun ν ↦ hE _)
      (fun ν j ↦ Fin.cast (congrArg (· + 1) (hL (ψ₁ ν)).symm) (lev j).1)
      (fun ν j ↦ c (lev j).1 (lev j).2 (ψ₁ ν)) hlostF
      (ℓ := fun j ↦ ℓ (lev j).1 (lev j).2) (Z := fun j ↦ Z (lev j).1 (lev j).2)
      (v := fun j ↦ w (lev j).1 (lev j).2) (m := fun j ↦ m (lev j).1 (lev j).2)
      (fun j ↦ (hcyl _ _).tendsto_flowLine) (fun j ↦ (hcyl _ _).subset_univ_prod_Ico)
      (fun j ↦ (hcyl _ _).periodic) (fun j ↦ (hcyl _ _).integrableOn)
      (fun j ↦ (hcyl _ _).tendsto_setIntegral_ball)
      (fun j z hz ↦ hδ.trans_le ((hcyl _ _).le_mass z hz))
      (fun j ↦ (hcyl _ _).tendstoLocallyC1On.tendstoLocallyUniformlyOn_comp)
  have hlim : ∀ r i, ∀ z ∈ Z r i, ∃ q, Tendsto (v r i) (𝓝[≠] z) (𝓝 q) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hT⟩ :=
      hlimF v hcyl (fun _ ↦ (one_pos : (0 : ℝ) < 1)) (fun _ ↦ (one_pos : (0 : ℝ) < 1))
    have key : ∀ a : Σ r, Fin (K r + 1), ∀ z ∈ Z a.1 a.2, ∃ q, Tendsto (v a.1 a.2) (𝓝[≠] z) (𝓝 q) := by
      intro a
      obtain ⟨j, rfl⟩ := lev.surjective a
      intro z hz
      obtain ⟨T, -, -, -, hTv, -⟩ := (hT j z).2.1 hz
      exact ⟨_, hTv⟩
    exact fun r i ↦ key ⟨r, i⟩
  -- The limit cylinders made smooth.
  choose v' hv'eq hv'per hv'smooth hv'floer hv'lim hcyl' using
    fun r i ↦ (hcyl r i).exists_eqOn_contMDiff_floerOperator_eq_zero (hlim r i)
  have hconv' : ∀ r j, TendstoLocallyUniformlyOn
      (fun k y ↦ e ((x (ψ₁ k)).cylinderMap (Fin.cast (congrArg (· + 1) (hL (ψ₁ k)).symm) r)
        (c r j (ψ₁ k) + y.1, y.2))) (fun y ↦ e (v' r j y)) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z r j} :=
    fun r j ↦ (hcyl' r j).tendstoLocallyC1On.tendstoLocallyUniformlyOn_comp
  have hchain' := fun r ↦ (hchain r).comp_tendsto hψ₁.tendsto_atTop
  -- 3. The thresholds of the class theorem.
  obtain ⟨η₁, hη₁, δ₀, hδ₀, HC⟩ := exists_pos_forall_val_vsub_chain_eq_neg_sum_sphericalClass
    he he_inj (x := fun ν ↦ x (ψ₁ ν)) (fun ν ↦ hL (ψ₁ ν)) (c := fun r i ν ↦ c r i (ψ₁ ν))
    (ℓ := ℓ) (Z := Z) (v := v') (m := m) (fun r j ↦ (hcyl' r j).subset_univ_prod_Ico) hv'per
    (fun r j ↦ (hcyl' r j).integrableOn) (fun r j ↦ (hcyl' r j).tendsto_setIntegral_ball)
    (γ := fun r j ↦ periodicSolutionLoop (o r j).2) (fun r j ↦ (hv'smooth r j).continuous)
    hconv' hchain' (g := fun r ↦ periodicSolutionLoop (g r).2)
    (fun r ↦ congrArg (fun x ↦ periodicSolutionLoop x.2) (ho₀ r))
    (fun r ↦ congrArg (fun x ↦ periodicSolutionLoop x.2) (ho₁ r))
    (congrArg (fun x ↦ periodicSolutionLoop x.2) hg₀)
    (congrArg (fun x ↦ periodicSolutionLoop x.2) hg₁)
  -- The trees of the sphere components with these thresholds.
  obtain ⟨ψ₂, kS, p, f, iS, s₀, t₀, g', ηS, SL, S, u, η', hψ₂, hp, -, hg', hSL, hSu, hη', hT⟩ :=
    hlimF v' hcyl' (θ := δ₀) hδ₀ (θ' := fun _ ↦ η₁) (fun _ ↦ hη₁)
  -- The points and trees of the levels.
  obtain ⟨TF, P, R, U, hTF, hZP, hRZ, hRP, hEZ, hEP, hEroot, hSZ, hSP, hSroot⟩ :=
    exists_bubbleTreeSpheres_finset_bubbleLevelTree_of_forall_mem
      (x := fun ν ↦ x (ψ₁ ν)) (ψ := ψ₂)
      (c := fun ν j ↦ Fin.cast (congrArg (· + 1) (hL (ψ₁ ν)).symm) (lev j).1)
      (τ := fun ν j ↦ c (lev j).1 (lev j).2 (ψ₁ ν)) (ℓ := fun j ↦ ℓ (lev j).1 (lev j).2)
      (Z := fun j ↦ Z (lev j).1 (lev j).2) (v := fun j ↦ v' (lev j).1 (lev j).2)
      (m := fun j ↦ m (lev j).1 (lev j).2) (D := fun d ↦ (SL d).totalEnergy)
      (fun j ↦ (hcyl' _ _).subset_univ_prod_Ico) (fun j z hz ↦ (hT j z).2.1 hz)
      (fun j z hz ↦ (hT j z).2.2 hz)
  -- The trees of the shifted cylinders, read on the chains of the cylinders.
  obtain ⟨Tc, hTc⟩ : ∃ Tc : ∀ a : Σ r, Fin (K r + 1), ∀ z : Z a.1 a.2,
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (ψ₁ (ψ₂ k))).flowLine
          (Fin.cast (congrArg (· + 1) (hL (ψ₁ (ψ₂ k))).symm) a.1))
          (c a.1 a.2 (ψ₁ (ψ₂ k)) + w.1, w.2))
        (σ.J ((ℓ a.1 a.2).curve z.val.1)) e
        (fun k w ↦ (x (ψ₁ (ψ₂ k))).cylinderMap
          (Fin.cast (congrArg (· + 1) (hL (ψ₁ (ψ₂ k))).symm) a.1)
          (c a.1 a.2 (ψ₁ (ψ₂ k)) + w.1, w.2))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m a.1 a.2 z.val),
      ∀ j, Tc (lev j) = TF j :=
    ⟨Equiv.piCongrLeft _ lev TF, fun j ↦ Equiv.piCongrLeft_apply_apply _ _ _ _⟩
  have hTc' : ∀ a : Σ r, Fin (K r + 1), ∀ z, (Tc a z).IsBalanced (η' (lev.symm a)) ∧
      (Tc a z).IsAttached (Tc a z).sphere ∧
      Tendsto (v' a.1 a.2) (𝓝[≠] z.val) (𝓝 ((Tc a z).sphere (Tc a z).root ∞)) := by
    intro a
    obtain ⟨j, rfl⟩ := lev.surjective a
    intro z
    rw [hTc, Equiv.symm_apply_apply]
    exact ⟨(hTF j z).1, (hTF j z).2.2.1, (hTF j z).2.2.2⟩
  -- 4. The class identity.
  have hU : ∀ j, ∀ z ∈ Z (lev j).1 (lev j).2 ∪ P j, (R j z).IsStablePseudoholomorphic
      (σ.J ((ℓ (lev j).1 (lev j).2).curve z.1)) (U j z) (v' (lev j).1 (lev j).2 z) := by
    intro j z hz
    rcases Finset.mem_union.1 hz with h | h
    · have hval := tendsto_nhds_unique (hTF j ⟨z, h⟩).2.2.2
        (((hv'smooth _ _).continuous.tendsto z).mono_left nhdsWithin_le_nhds)
      exact hval ▸ hRZ j ⟨z, h⟩
    · exact hRP j z h
  have hβ := HC (η := fun r i ↦ η' (lev.symm ⟨r, i⟩)) (fun r i ↦ (hη' _).2) hψ₂
    (fun r i z ↦ Tc ⟨r, i⟩ z) (fun r i z ↦ (hTc' ⟨r, i⟩ z).1) (fun r i z ↦ (hTc' ⟨r, i⟩ z).2.1)
    (fun r i z ↦ (hTc' ⟨r, i⟩ z).2.2) f hp g' (fun k a ↦ (hg' k a).2) ηS SL
    (fun a ↦ (hSL a).2.1) (fun a ↦ (hSL a).2.2.1) S u hSu lev iS s₀ t₀ P R U
    (fun j z hz X ↦ ((hU j z hz).contMDiff X).continuous)
    (fun j z ↦ by rw [hTc]; exact hSZ j z) hSP hSroot
  -- 5. The energies.
  have hEn := tendsto_energy_of_chain_of_bubbleLevelTree hω (fun ν ↦ x (ψ₁ ν))
    (fun ν j ↦ Fin.cast (congrArg (· + 1) (hL (ψ₁ ν)).symm) (lev j).1)
    (fun ν j ↦ c (lev j).1 (lev j).2 (ψ₁ ν)) hlostF
    (eventually_lt_abs_sub_of_cast_eq (x := fun ν ↦ x (ψ₁ ν)) (fun ν ↦ hL (ψ₁ ν)) hchain' lev)
    (ℓ := fun j ↦ ℓ (lev j).1 (lev j).2) (Z := fun j ↦ Z (lev j).1 (lev j).2)
    (v := fun j ↦ v' (lev j).1 (lev j).2) (m := fun j ↦ m (lev j).1 (lev j).2)
    (fun j ↦ (hcyl' _ _).subset_univ_prod_Ico) (fun j ↦ hv'per _ _)
    (fun j ↦ (hcyl' _ _).integrableOn) (fun j ↦ (hcyl' _ _).tendsto_setIntegral_ball)
    (fun j ↦ (hcyl' _ _).tendstoLocallyUniformlyOn) hψ₂ f hp iS s₀ t₀
    (fun d ↦ (SL d).totalEnergy) (fun j z ↦ (hT j z).1) R U P hEZ hEP hEroot
  -- 6. The levels whose limits do not depend on `s` have bubbling points.
  have hne : ∀ i, (∀ s s', ℓ (lev i).1 (lev i).2 s = ℓ (lev i).1 (lev i).2 s') →
      (∀ s s' t, v' (lev i).1 (lev i).2 (s, t) = v' (lev i).1 (lev i).2 (s', t)) →
      (Z (lev i).1 (lev i).2 ∪ P i).Nonempty := by
    intro i _ hvc
    obtain ⟨S', hS', ħ, hħ0, hev⟩ := hħ (lev i).1 (lev i).2
    exact ((hcyl' _ _).nonempty_of_forall_apply_eq hS' hħ0
      (hψ₁.tendsto_atTop.eventually hev) hvc).mono Finset.subset_union_left
  -- 7. The bubbling limit.
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, BubblingLimit.ofLevels hN lev hlev ℓ v' hv'per hv'smooth
    hv'floer o g ho₀ ho₁ hg₀ hg₁ hstart hend
    (fun r j t ↦ (hchain' r).tendsto_atBot_prod_nhds_toLoop he.continuous he_inj (hconv' r) j t)
    (fun r j t ↦ (hchain' r).tendsto_atTop_prod_nhds_toLoop he.continuous he_inj (hconv' r) j t)
    Z P hZP R U hU hβ hne, ?_⟩
  rw [BubblingLimit.energy_toTrajectory_ofLevels]
  exact hEn

end SymplecticGeometry.Floer.Trajectory

end
