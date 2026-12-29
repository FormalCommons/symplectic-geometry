/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.ChainLimit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ChainLevels
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.Class
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.OfLevels
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderLevelSmooth
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelLimits
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelPointTrees
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelStable
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentTrees
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.TrajectoryEnergyLimit
import SymplecticGeometry.Topology.Instances.AddCircle.EquivIco

/-!
# The bubbling limit of a sequence of trajectories with a chain of levels, along a subsequence

Let `x ν` be stable Floer trajectories of type `(σ, γx, γy, β)` with energies at most `E₀` and a
constant number `L + 1` of cylinders, and let each cylinder `r` carry a chain of levels
(`SymplecticGeometry.IsLevelChain`): shifts `c r i ν`, periodic solutions `o r j` between the
levels, joined along periodic solutions `g r` at the ends of the cylinders, limit flow lines
`ℓ r i` of the shifted flow lines, with the vertices of the periodic solutions at their ends, no
energy lost away from the levels, and a lower bound on the energy near each level. This file
shows that, along a subsequence, the trajectories converge to a
`SymplecticGeometry.Floer.BubblingLimit` `B`: the levels of `B` are those of the chains, with the
given flow lines, and the shifted cylinders converge to the maps of its levels off finitely many
bubbling points (`IsCylinderLevelLimit`); the sphere components of the trajectories converge,
through Möbius maps, to trees of spheres attached at points of the levels; the trees of `B` are
made of the trees of spheres of the shifted cylinders at the bubbling points and of the limits of
the sphere components attached there: each non-constant sphere of a tree of `B` is one of
these, with the same map (`HasSameSpheres`); and
the energy of the trajectory of `B` is the limit of the energies. The conclusion is stated through
`SymplecticGeometry.Floer.BubblingLimit.ChainLimit`, which bundles these data.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_strictMono_bubblingLimit_tendsto_energy`: the
  statement above.

## Proof

The steps are those of the theorems of the earlier files, put together:

1. the levels are numbered by one index through `finSigmaFinEquiv`, and their limits are taken
   along one subsequence (`exists_pos_forall_tendsto_cylinderMap_chain_subseq_off_finset`);
   their flow lines are the given `ℓ r i`, since a flow line is determined by its value at `0`;
2. each limit cylinder has a limit at every point, by the removal of singularities
   (`IsCylinderLevelLimit.exists_tendsto_nhdsNE`), so it can be made smooth
   (`IsCylinderLevelLimit.exists_eqOn_contMDiff_floerOperator_eq_zero`);
3. the class theorem `exists_pos_forall_val_vsub_chain_eq_neg_sum_sphericalClass` gives its
   thresholds, and with these thresholds the trees of the sphere components of the trajectories
   are taken (`exists_pos_forall_nonempty_sphereComponentTrees`);
   `exists_bubbleTreeSpheres_finset_bubbleLevelTree_of_forall_mem` gives the points and trees
   of the levels;
4. the class identity, the energy limit `tendsto_energy_of_chain_of_bubbleLevelTree` and the
   bubbling points of the levels whose limits do not depend on `s`
   (`IsStripLevelLimit.nonempty_of_forall_apply_eq`) give the data of
   `BubblingLimit.ofLevels`, whose energy is read by `BubblingLimit.energy_toTrajectory_ofLevels`;
   the convergence of the levels, of the sphere components and of the trees that the steps give
   is kept in the conclusion, a `BubblingLimit.ChainLimit`, read on the trees of `ofLevels`
   through `BubblingLimit.hasSameSpheres_sphere_ofLevels`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where subsequences are taken one after another.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti NodalGluing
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

/-- The first step of `exists_strictMono_bubblingLimit_tendsto_energy`: a numbering `lev` of the
levels of the chains by `Fin (N + 1)`, which `finSigmaFinEquiv` carries to `Fin.cast hN`, and a
subsequence along which the shifted cylinders of the levels converge off finitely many bubbling
points (`IsCylinderLevelLimit`), over the given flow lines `ℓ r i`. No energy is lost away from
the levels along the subsequence, in the numbering `lev`. -/
private theorem exists_strictMono_isCylinderLevelLimit (hω : ω.IsClosed)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {E₀ : ℝ}
    (x : ℕ → Trajectory σ γx γy β) (hE : ∀ ν, (x ν).energy ≤ E₀)
    {L : ℕ} (hL : ∀ ν, (x ν).domain.length = L) {K : Fin (L + 1) → ℕ}
    (c : ∀ r, Fin (K r + 1) → ℕ → ℝ) (ℓ : ∀ r, Fin (K r + 1) → SimplexFlowLine n)
    (hℓ : ∀ r i, Tendsto (fun ν ↦ (x ν).flowLine (Fin.cast (congrArg (· + 1) (hL ν).symm) r)
      (c r i ν)) atTop (𝓝 (ℓ r i 0)))
    (hlost : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀, (x ν).energyOn (fun q ↦ {s | ∀ r i,
      Fin.cast (congrArg (· + 1) (hL ν).symm) r = q → R < |s - c r i ν|}) < ε) :
    ∃ (N : ℕ) (hN : N + 1 = ∑ r, (K r + 1)) (lev : Fin (N + 1) ≃ Σ r, Fin (K r + 1))
      (ψ : ℕ → ℕ) (δ : ℝ) (Z : ∀ r, Fin (K r + 1) → Finset (ℝ × ℝ))
      (v : ∀ r, Fin (K r + 1) → ℝ × ℝ → M) (m : ∀ r, Fin (K r + 1) → ℝ × ℝ → ℝ),
      (∀ i, finSigmaFinEquiv (lev i) = i.cast hN) ∧ StrictMono ψ ∧ 0 < δ ∧
      (∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀, (x (ψ ν)).energyOn (fun q ↦ {s | ∀ l,
        Fin.cast (congrArg (· + 1) (hL (ψ ν)).symm) (lev l).1 = q →
          R < |s - c (lev l).1 (lev l).2 (ψ ν)|}) < ε) ∧
      ∀ r i, IsCylinderLevelLimit e δ E₀ (fun ν ↦ x (ψ ν))
        (fun ν ↦ Fin.cast (congrArg (· + 1) (hL (ψ ν)).symm) r) (fun ν ↦ c r i (ψ ν))
        (ℓ r i) (Z r i) (v r i) (m r i) := by
  -- The levels, numbered by one index.
  set N := ∑ r, (K r + 1) - 1
  have hN : N + 1 = ∑ r, (K r + 1) :=
    Nat.sub_add_cancel (Finset.sum_pos (fun r _ ↦ Nat.succ_pos (K r)) Finset.univ_nonempty)
  let lev : Fin (N + 1) ≃ Σ r, Fin (K r + 1) := (finCongr hN).trans finSigmaFinEquiv.symm
  -- No energy is lost away from the levels, in the flat numbering.
  have hlostF : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀, (x ν).energyOn (fun q ↦ {s | ∀ l,
      Fin.cast (congrArg (· + 1) (hL ν).symm) (lev l).1 = q →
        R < |s - c (lev l).1 (lev l).2 ν|}) < ε :=
    (forall_exists_energyOn_lt_iff_equiv (γy := fun _ ↦ γy) (β := fun _ ↦ β) hL lev).1 hlost
  -- The limits of the levels along one subsequence.
  obtain ⟨δ, hδ, HLL⟩ := exists_pos_forall_tendsto_cylinderMap_chain_subseq_off_finset
    (σ := σ) (γx := γx) hω he he_inj
  obtain ⟨ψ₁, ℓ₀, Z₀, v₀, m₀, hψ₁, hLL⟩ := HLL (γy := fun _ ↦ γy) (β := fun _ ↦ β) (x := x) hE
    (fun ν j ↦ Fin.cast (congrArg (· + 1) (hL ν).symm) (lev j).1)
    (fun ν j ↦ c (lev j).1 (lev j).2 ν)
  -- The limits read on the chains of the cylinders.
  set Z : ∀ r, Fin (K r + 1) → Finset (ℝ × ℝ) := fun r i ↦ Z₀ (lev.symm ⟨r, i⟩)
  set v : ∀ r, Fin (K r + 1) → ℝ × ℝ → M := fun r i ↦ v₀ (lev.symm ⟨r, i⟩)
  set m : ∀ r, Fin (K r + 1) → ℝ × ℝ → ℝ := fun r i ↦ m₀ (lev.symm ⟨r, i⟩)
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
  exact ⟨N, hN, lev, ψ₁, δ, Z, v, m, fun i ↦ by simp [lev], hψ₁, hδ, fun ε hε ↦
    let ⟨R, ν₀, h⟩ := hlostF ε hε; ⟨R, ν₀, fun ν hν ↦ h _ (hν.trans (hψ₁.id_le ν))⟩, hcyl⟩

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

Then there are a strictly monotone `ψ` and a bubbling limit `B` with data
`h : B.ChainLimit e E₀ (fun ν ↦ x (ψ ν)) (fun ν ↦ hL (ψ ν)) (fun r i ν ↦ c r i (ψ ν))`
(`BubblingLimit.ChainLimit`), whose level `i` has the flow line `ℓ (h.lev i)`. Thus, along
`ψ`, the shifted cylinders of the level `h.lev i` converge to the level `i` of `B` off its
bubbling points, the sphere components converge through Möbius maps to trees of spheres
attached at points of the levels (`ChainLimit.spheres`), the trees of spheres of the shifted
cylinders at the bubbling points (`ChainLimit.T`) and the trees of the components make up
the trees of `B`, each non-constant sphere of `B` being one of theirs with the same map
(`ChainLimit.hasSameSpheres_of_mem_Z`, `ChainLimit.hasSameSpheres_of_mem_P`), and the energies
of `x (ψ ν)` tend to the energy of the trajectory of `B`. -/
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
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (B : BubblingLimit σ γx γy β)
      (h : B.ChainLimit e E₀ (fun ν ↦ x (ψ ν)) (fun ν ↦ hL (ψ ν)) (fun r i ν ↦ c r i (ψ ν))),
      ∀ i, B.flowLine i = ℓ (h.lev i).1 (h.lev i).2 := by
  -- 1. The levels, numbered by one index, and their limits along one subsequence.
  obtain ⟨N, hN, lev, ψ₁, δ, Z, v, m, hlev, hψ₁, hδ, hlostF', hcyl⟩ :=
    exists_strictMono_isCylinderLevelLimit hω he he_inj x hE hL c ℓ hℓ hlost
  -- 2. The limit cylinders have limits at all points, so they can be made smooth.
  choose v' _ hv'per hv'smooth hv'floer _ hcyl' using
    fun r i ↦ (hcyl r i).exists_eqOn_contMDiff_floerOperator_eq_zero he he_inj
  have hconv' := fun r j ↦ (hcyl' r j).tendstoLocallyC1On.tendstoLocallyUniformlyOn_comp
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
  obtain ⟨δS, hδS, HS⟩ :=
    exists_pos_forall_nonempty_sphereComponentTrees σ hω he he_inj
  obtain ⟨H⟩ :=
    HS (fun ν ↦ x (ψ₁ ν)) (fun ν ↦ hx _) (fun ν ↦ hE _)
      (fun ν j ↦ Fin.cast (congrArg (· + 1) (hL (ψ₁ ν)).symm) (lev j).1)
      (fun ν j ↦ c (lev j).1 (lev j).2 (ψ₁ ν)) hlostF'
      (ℓ := fun j ↦ ℓ (lev j).1 (lev j).2) (Z := fun j ↦ Z (lev j).1 (lev j).2)
      (v := fun j ↦ v' (lev j).1 (lev j).2) (m := fun j ↦ m (lev j).1 (lev j).2)
      (fun j ↦ (hcyl' _ _).tendsto_flowLine) (fun j ↦ (hcyl' _ _).subset_univ_prod_Ico)
      (fun j ↦ (hcyl' _ _).periodic) (fun j ↦ (hcyl' _ _).integrableOn)
      (fun j ↦ (hcyl' _ _).tendsto_setIntegral_ball)
      (fun j z hz ↦ hδ.trans_le ((hcyl' _ _).le_mass z hz))
      (fun j ↦ (hcyl' _ _).tendstoLocallyC1On.tendstoLocallyUniformlyOn_comp)
      (θ := δ₀) hδ₀ (θ' := fun _ ↦ η₁) (fun _ ↦ hη₁)
  -- The points and trees of the levels.
  obtain ⟨TF, P, R, U, hTF, hZP, hRZ, hRP, hEZ, hEP, hEroot, hQZ, hQP, hQroot⟩ :=
    exists_bubbleTreeSpheres_finset_bubbleLevelTree_of_forall_mem
      (x := fun ν ↦ x (ψ₁ ν)) (ψ := H.ψ)
      (c := fun ν j ↦ Fin.cast (congrArg (· + 1) (hL (ψ₁ ν)).symm) (lev j).1)
      (τ := fun ν j ↦ c (lev j).1 (lev j).2 (ψ₁ ν)) (ℓ := fun j ↦ ℓ (lev j).1 (lev j).2)
      (Z := fun j ↦ Z (lev j).1 (lev j).2) (v := fun j ↦ v' (lev j).1 (lev j).2)
      (m := fun j ↦ m (lev j).1 (lev j).2) (D := fun d ↦ (H.toLimits.L d).totalEnergy)
      (fun j ↦ (hcyl' _ _).subset_univ_prod_Ico) H.exists_of_mem H.of_notMem
  -- The sphere sums of the trees of the levels, from the identification of their spheres.
  classical
  have hSZ : ∀ j (z : Z (lev j).1 (lev j).2), HasSphereSum.{0} (U j z) _ := fun j z ↦
    (hQZ j z).hasSphereSum_sumElim_sigma_subtype_sigma_subtype
      (q := fun a d ↦ IsAncestor H.toLimits.p a d) (V := fun _ d ↦ H.toLimits.u d)
  have hSP : ∀ j, ∀ z ∈ P j, HasSphereSum.{0} (U j z) _ := fun j z hz ↦
    (hQP j z hz).hasSphereSum_sigma_subtype_sigma_subtype
      (q := fun a d ↦ IsAncestor H.toLimits.p a d) (V := fun _ d ↦ H.toLimits.u d)
  have hSroot : ∀ a ha haZ haP, HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M) _ :=
    fun a ha haZ haP ↦ (hasSameSpheres_of_forall_const isEmptyElim
      (fun ⟨⟨d, hd⟩, c⟩ ↦ hQroot a ha haZ haP d hd c)
      (V := Sigma.uncurry fun d : {d // IsAncestor H.toLimits.p a d} ↦
        H.toLimits.u d)).hasSphereSum_sigma_subtype
  -- The trees of the shifted cylinders, read on the chains of the cylinders.
  obtain ⟨Tc, hTc⟩ : ∃ Tc : ∀ a : Σ r, Fin (K r + 1), ∀ z : Z a.1 a.2,
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (ψ₁ (H.ψ k))).flowLine
          (Fin.cast (congrArg (· + 1) (hL (ψ₁ (H.ψ k))).symm) a.1))
          (c a.1 a.2 (ψ₁ (H.ψ k)) + w.1, w.2))
        (σ.J ((ℓ a.1 a.2).curve z.val.1)) e
        (fun k w ↦ (x (ψ₁ (H.ψ k))).cylinderMap
          (Fin.cast (congrArg (· + 1) (hL (ψ₁ (H.ψ k))).symm) a.1)
          (c a.1 a.2 (ψ₁ (H.ψ k)) + w.1, w.2))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m a.1 a.2 z.val),
      ∀ j, Tc (lev j) = TF j :=
    ⟨Equiv.piCongrLeft _ lev TF, fun j ↦ Equiv.piCongrLeft_apply_apply _ _ _ _⟩
  have hTc' : ∀ a : Σ r, Fin (K r + 1), ∀ z,
      (Tc a z).IsBubblingTree (H.toLimits.η' (lev.symm a)) (v' a.1 a.2) :=
    lev.surjective.forall.2 fun j z ↦ by
      rw [hTc, Equiv.symm_apply_apply]; exact hTF j z
  -- 4. The class identity.
  have hU : ∀ j, ∀ z ∈ Z (lev j).1 (lev j).2 ∪ P j, (R j z).IsStablePseudoholomorphic
      (σ.J ((ℓ (lev j).1 (lev j).2).curve z.1)) (U j z) (v' (lev j).1 (lev j).2 z) := fun j z hz ↦
    (Finset.mem_union.1 hz).elim (fun h ↦ tendsto_nhds_unique (hTF j ⟨z, h⟩).tendsto
      (((hv'smooth _ _).continuous.tendsto z).mono_left nhdsWithin_le_nhds) ▸ hRZ j ⟨z, h⟩)
      (hRP j z)
  have hβ := HC (η := fun r i ↦ H.toLimits.η' (lev.symm ⟨r, i⟩)) (fun r i ↦ H.η'_lt _)
    H.strictMono (fun r i z ↦ Tc ⟨r, i⟩ z) (fun r i z ↦ (hTc' ⟨r, i⟩ z).isBalanced)
    (fun r i z ↦ (hTc' ⟨r, i⟩ z).isAttached) (fun r i z ↦ (hTc' ⟨r, i⟩ z).tendsto) H.toLimits.f
    H.toLimits.parent_eq H.toLimits.g H.toLimits.isPseudoholomorphic_g H.toLimits.η H.toLimits.L
    H.η_lt H.toLimits.zero_notMem_atInfty_Z H.toLimits.S H.toLimits.u
    H.toLimits.isBubbleLevelTreeOf lev H.toLimits.i H.toLimits.s₀ H.toLimits.t₀ P R U
    (fun j z hz X ↦ ((hU j z hz).contMDiff X).continuous)
    (fun j z ↦ by rw [hTc]; exact hSZ j z)
    (fun j z hz ↦ ⟨(hEP j z hz).1, (hEP j z hz).2.1, hSP j z hz⟩) hSroot
  -- 5. The energies.
  have hEn := tendsto_energy_of_chain_of_bubbleLevelTree hω (fun ν ↦ x (ψ₁ ν))
    (fun ν j ↦ Fin.cast (congrArg (· + 1) (hL (ψ₁ ν)).symm) (lev j).1)
    (fun ν j ↦ c (lev j).1 (lev j).2 (ψ₁ ν)) hlostF'
    (eventually_lt_abs_sub_of_cast_eq (x := fun ν ↦ x (ψ₁ ν)) (fun ν ↦ hL (ψ₁ ν)) hchain' lev)
    (ℓ := fun j ↦ ℓ (lev j).1 (lev j).2) (Z := fun j ↦ Z (lev j).1 (lev j).2)
    (v := fun j ↦ v' (lev j).1 (lev j).2) (m := fun j ↦ m (lev j).1 (lev j).2)
    (fun j ↦ (hcyl' _ _).subset_univ_prod_Ico) (fun j ↦ hv'per _ _)
    (fun j ↦ (hcyl' _ _).integrableOn) (fun j ↦ (hcyl' _ _).tendsto_setIntegral_ball)
    (fun j ↦ (hcyl' _ _).tendstoLocallyUniformlyOn) H.strictMono H.toLimits.f
    H.toLimits.parent_eq H.toLimits.i H.toLimits.s₀ H.toLimits.t₀
    (fun d ↦ (H.toLimits.L d).totalEnergy) H.toLimits.tendsto_sum R U P hEZ hEP hEroot
  -- 6. The levels whose limits do not depend on `s` have bubbling points.
  have hne : ∀ i, (∀ s s', ℓ (lev i).1 (lev i).2 s = ℓ (lev i).1 (lev i).2 s') →
      (∀ s s' t, v' (lev i).1 (lev i).2 (s, t) = v' (lev i).1 (lev i).2 (s', t)) →
      (Z (lev i).1 (lev i).2 ∪ P i).Nonempty := fun i ↦ by
    obtain ⟨S', hS', ħ, hħ0, hev⟩ := hħ (lev i).1 (lev i).2
    exact fun _ hvc ↦ ((hcyl' _ _).nonempty_of_forall_apply_eq hS' hħ0
      (hψ₁.tendsto_atTop.eventually hev) hvc).mono Finset.subset_union_left
  -- 7. The bubbling limit, and what it is the limit of.
  refine ⟨ψ₁ ∘ H.ψ, hψ₁.comp H.strictMono, BubblingLimit.ofLevels hN lev hlev ℓ v'
    hv'per hv'smooth hv'floer o g ho₀ ho₁ hg₀ hg₁ hstart hend
    (fun r j t ↦ (hchain' r).tendsto_atBot_prod_nhds_toLoop he.continuous he_inj (hconv' r) j t)
    (fun r j t ↦ (hchain' r).tendsto_atTop_prod_nhds_toLoop he.continuous he_inj (hconv' r) j t)
    Z P hZP R U hU hβ hne,
    { lev := lev
      δ := δ
      Z := fun i ↦ Z (lev i).1 (lev i).2
      P := P
      m := fun i ↦ m (lev i).1 (lev i).2
      δ_pos := hδ
      isCylinderLevelLimit := fun i ↦ (hcyl' _ _).comp_tendsto H.strictMono.tendsto_atTop
      energyOn_lt := fun ε hε ↦
        let ⟨R, ν₀, h⟩ := hlostF' ε hε
        ⟨R, ν₀, fun ν hν ↦ h _ (hν.trans (H.strictMono.id_le ν))⟩
      subset_univ_prod_Ico := hZP
      Z_eq := fun _ ↦ rfl
      δS := δS
      δS_pos := hδS
      spheres := H.toLimits
      T := TF
      isBubblingTree_T := hTF
      hasSameSpheres_of_mem_Z := by
        rintro ⟨i, q, _⟩ z hz rfl
        exact BubblingLimit.hasSameSpheres_sphere_ofLevels (Finset.mem_union_left _ hz)
          (hQZ i ⟨z, hz⟩)
      hasSameSpheres_of_mem_P := by
        rintro ⟨i, q, _⟩ z hz rfl
        exact BubblingLimit.hasSameSpheres_sphere_ofLevels (Finset.mem_union_right _ hz)
          (hQP i z hz)
      sum_totalEnergy_eq_zero := fun a ha hmem ↦
        have hZ := fun h ↦ hmem (Finset.mem_image.2 ⟨(H.toLimits.s₀ a,
          (AddCircle.equivIco 1 0 (H.toLimits.t₀ a) : ℝ)), h,
          Prod.ext rfl AddCircle.coe_equivIco⟩)
        hEroot a ha (hZ ∘ Finset.mem_union_left _) (hZ ∘ Finset.mem_union_right _)
      exists_u_eq_const := fun a ha hmem ↦
        have hZ := fun h ↦ hmem (Finset.mem_image.2 ⟨(H.toLimits.s₀ a,
          (AddCircle.equivIco 1 0 (H.toLimits.t₀ a) : ℝ)), h,
          Prod.ext rfl AddCircle.coe_equivIco⟩)
        hQroot a ha (hZ ∘ Finset.mem_union_left _) (hZ ∘ Finset.mem_union_right _)
      tendsto_energy := by rwa [BubblingLimit.energy_toTrajectory_ofLevels] },
    fun _ ↦ rfl⟩

end SymplecticGeometry.Floer.Trajectory

end
