/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.OfLevels
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ChainLevels
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Graft
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.Class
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
the sphere components attached there, in the sense of their sphere sums (`HasSphereSum`); and
the energy of the trajectory of `B` is the limit of the energies.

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
   `BubblingLimit.ofLevels`, whose energy is read by `BubblingLimit.energy_toTrajectory_ofLevels`;
   the convergence of the levels, of the sphere components and of the trees that the steps give
   is kept in the conclusion, read on the trees of `ofLevels` through
   `BubblingLimit.hasSphereSum_sphere_ofLevels`.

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

/-- The first steps of `exists_strictMono_bubblingLimit_tendsto_energy`: along one subsequence,
the shifted cylinders of the levels of the chains, numbered by `lev`, converge off finitely many
bubbling points (`IsCylinderLevelLimit`), over the given flow lines `ℓ r i`, to maps of period
one in `t` that are smooth and solve the Floer equation. No energy is lost away from the levels
along the subsequence, in the numbering `lev`. -/
private theorem exists_strictMono_isCylinderLevelLimit_contMDiff (hω : ω.IsClosed)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {E₀ : ℝ}
    (x : ℕ → Trajectory σ γx γy β) (hx : ∀ ν, (x ν).IsStable) (hE : ∀ ν, (x ν).energy ≤ E₀)
    {L : ℕ} (hL : ∀ ν, (x ν).domain.length = L) {K : Fin (L + 1) → ℕ}
    (c : ∀ r, Fin (K r + 1) → ℕ → ℝ) (ℓ : ∀ r, Fin (K r + 1) → SimplexFlowLine n)
    (hℓ : ∀ r i, Tendsto (fun ν ↦ (x ν).flowLine (Fin.cast (congrArg (· + 1) (hL ν).symm) r)
      (c r i ν)) atTop (𝓝 (ℓ r i 0)))
    (hlost : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀, (x ν).energyOn (fun q ↦ {s | ∀ r i,
      Fin.cast (congrArg (· + 1) (hL ν).symm) r = q → R < |s - c r i ν|}) < ε)
    {N : ℕ} (lev : Fin (N + 1) ≃ Σ r, Fin (K r + 1)) :
    ∃ (ψ : ℕ → ℕ) (δ : ℝ) (Z : ∀ r, Fin (K r + 1) → Finset (ℝ × ℝ))
      (v : ∀ r, Fin (K r + 1) → ℝ × ℝ → M) (m : ∀ r, Fin (K r + 1) → ℝ × ℝ → ℝ),
      StrictMono ψ ∧ 0 < δ ∧
      (∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀, (x (ψ ν)).energyOn (fun q ↦ {s | ∀ l,
        Fin.cast (congrArg (· + 1) (hL (ψ ν)).symm) (lev l).1 = q →
          R < |s - c (lev l).1 (lev l).2 (ψ ν)|}) < ε) ∧
      (∀ r i, IsCylinderLevelLimit e δ E₀ (fun ν ↦ x (ψ ν))
        (fun ν ↦ Fin.cast (congrArg (· + 1) (hL (ψ ν)).symm) r) (fun ν ↦ c r i (ψ ν))
        (ℓ r i) (Z r i) (v r i) (m r i)) ∧
      (∀ r i s t, v r i (s, t + 1) = v r i (s, t)) ∧
      (∀ r i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (v r i)) ∧
      ∀ r i z, ω.floerOperator (fun z x ↦ (σ.J ((ℓ r i).curve z.1)).toEndomorphism x)
        (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ r i)) (v r i) z = 0 := by
  -- No energy is lost away from the levels, in the flat numbering, and along subsequences.
  have hlostF : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀, (x ν).energyOn (fun q ↦ {s | ∀ l,
      Fin.cast (congrArg (· + 1) (hL ν).symm) (lev l).1 = q →
        R < |s - c (lev l).1 (lev l).2 ν|}) < ε := by
    intro ε hε
    obtain ⟨R, ν₀, h⟩ := hlost ε hε
    refine ⟨R, ν₀, fun ν hν ↦ ?_⟩
    convert h ν hν using 3 with q
    ext s
    refine ⟨fun h r i ↦ ?_, fun h l ↦ h _ _⟩
    have := h (lev.symm ⟨r, i⟩)
    rwa [Equiv.apply_symm_apply] at this
  have hlostF' : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀,
      (x (ψ ν)).energyOn (fun q ↦ {s | ∀ l,
        Fin.cast (congrArg (· + 1) (hL (ψ ν)).symm) (lev l).1 = q →
          R < |s - c (lev l).1 (lev l).2 (ψ ν)|}) < ε := fun ψ hψ ε hε ↦
    let ⟨R, ν₀, h⟩ := hlostF ε hε; ⟨R, ν₀, fun ν hν ↦ h _ (hν.trans (hψ.id_le ν))⟩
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
  -- The trees of the sphere components, with any thresholds: the limit cylinders have limits at
  -- their bubbling points.
  obtain ⟨_, -, HS⟩ :=
    exists_pos_forall_exists_strictMono_tendsto_sum_isAncestor_and_bubbleLevelTree
    σ hω he he_inj
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hT⟩ :=
    HS (fun ν ↦ x (ψ₁ ν)) (fun ν ↦ hx _) (fun ν ↦ hE _)
      (fun ν j ↦ Fin.cast (congrArg (· + 1) (hL (ψ₁ ν)).symm) (lev j).1)
      (fun ν j ↦ c (lev j).1 (lev j).2 (ψ₁ ν)) (hlostF' ψ₁ hψ₁)
      (ℓ := fun j ↦ ℓ (lev j).1 (lev j).2) (Z := fun j ↦ Z (lev j).1 (lev j).2)
      (v := fun j ↦ v (lev j).1 (lev j).2) (m := fun j ↦ m (lev j).1 (lev j).2)
      (fun j ↦ (hcyl _ _).tendsto_flowLine) (fun j ↦ (hcyl _ _).subset_univ_prod_Ico)
      (fun j ↦ (hcyl _ _).periodic) (fun j ↦ (hcyl _ _).integrableOn)
      (fun j ↦ (hcyl _ _).tendsto_setIntegral_ball)
      (fun j z hz ↦ hδ.trans_le ((hcyl _ _).le_mass z hz))
      (fun j ↦ (hcyl _ _).tendstoLocallyC1On.tendstoLocallyUniformlyOn_comp)
      (fun _ ↦ (one_pos : (0 : ℝ) < 1)) (fun _ ↦ (one_pos : (0 : ℝ) < 1))
  have hlim : ∀ r i, ∀ z ∈ Z r i, ∃ q, Tendsto (v r i) (𝓝[≠] z) (𝓝 q) := by
    have key : ∀ a : Σ r, Fin (K r + 1), ∀ z ∈ Z a.1 a.2,
        ∃ q, Tendsto (v a.1 a.2) (𝓝[≠] z) (𝓝 q) := by
      intro a
      obtain ⟨j, rfl⟩ := lev.surjective a
      intro z hz
      obtain ⟨T, -, -, -, hTv, -⟩ := (hT j z).2.1 hz
      exact ⟨_, hTv⟩
    exact fun r i ↦ key ⟨r, i⟩
  -- The limit cylinders made smooth.
  choose v' _ hv'per hv'smooth hv'floer _ hcyl' using
    fun r i ↦ (hcyl r i).exists_eqOn_contMDiff_floerOperator_eq_zero (hlim r i)
  exact ⟨ψ₁, δ, Z, v', m, hψ₁, hδ, hlostF' ψ₁ hψ₁, hcyl', hv'per, hv'smooth, hv'floer⟩

open Classical in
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

Then there are a strictly monotone `ψ`, a bubbling limit `B`, a numbering `lev` of its levels
by the levels of the chains, thresholds `δ, δS > 0`, finite sets `Z i` and `P i` of the strip
`ℝ × [0, 1)`, masses `m i` and gaps `η' i > 0`, such that, along `ψ`:

* the level `i` of `B` has the flow line `ℓ (lev i)`, and the cylinders of `lev i`, shifted by
  `c (lev i)`, converge to its map with the bubbling points `Z i` and masses `m i`
  (`IsCylinderLevelLimit` with threshold `δ`);
* the points of attachment of the level `i` of `B` are the images in `ℝ × ℝ/ℤ` of `Z i ∪ P i`;
* there are a forest `p` and equivalences `f ν` between its vertices and the sphere components
  of `x (ψ ν)` that carry `p` to their parent map; the component `f ν a` is attached to the
  cylinder of the level `lev (iS a)`, at points that tend, after the shift, to `(s₀ a, t₀ a)`;
  read through Möbius maps `g ν a` that send `∞` to its node toward its parent, it converges to
  `SL a` (`SphereBubbleTreeLimit` with threshold `δS`), which does not bubble at `∞`, whose
  value at `∞` is the limit of those of the components, and whose tree of spheres is `(S a, u a)`;
* at a point `y` of attachment of `B` over `z ∈ Z i`, there is an `η' i`-balanced, stable,
  attached tree `T` of spheres of the shifted cylinders at `z`, with mass `m i z`, at whose
  root sphere's value at `∞` the map of the level `i` of `B` tends at `z`; the sums over the
  spheres of the tree of `B` at `y` are those over the spheres of `T` and over the spheres
  `u d` of the descendants `d` of the roots `a` attached at `z` on that level;
* at a point `y` over `z ∈ P i`, the sums over the spheres of the tree of `B` at `y` are those
  over the spheres `u d` of the descendants of the roots attached at `z`;
* a root `a` attached at no point of attachment of `B` carries no energy: the total energies of
  the `SL d` of its descendants add up to `0`, and the sums over their spheres vanish;
* the energies of `x (ψ ν)` tend to the energy of the trajectory of `B`. -/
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
      (lev : Fin (B.k + 1) ≃ Σ r, Fin (K r + 1)) (δ : ℝ) (Z P : Fin (B.k + 1) → Finset (ℝ × ℝ))
      (m : Fin (B.k + 1) → ℝ × ℝ → ℝ) (η' : Fin (B.k + 1) → ℝ),
      0 < δ ∧ (∀ i, 0 < η' i) ∧
      -- The levels of `B` are those of the chains, the limits of the shifted cylinders.
      (∀ i, B.flowLine i = ℓ (lev i).1 (lev i).2) ∧
      (∀ i, IsCylinderLevelLimit e δ E₀ (fun ν ↦ x (ψ ν))
        (fun ν ↦ Fin.cast (congrArg (· + 1) (hL (ψ ν)).symm) (lev i).1)
        (fun ν ↦ c (lev i).1 (lev i).2 (ψ ν)) (B.flowLine i) (Z i) (B.cylinderMap i) (m i)) ∧
      -- The points of attachment of `B`: the bubbling points `Z i` and the points `P i`.
      (∀ i, ((Z i ∪ P i : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) ∧
      (∀ i, B.Z i = (Z i ∪ P i).image fun z ↦ (z.1, (z.2 : AddCircle (1 : ℝ)))) ∧
      -- The sphere components of `x (ψ ν)` and their limits.
      ∃ (δS : ℝ) (kS : ℕ) (p : Fin kS → Option (Fin kS))
        (f : ∀ ν, Fin kS ≃ {v // v ∉ range (x (ψ ν)).domain.cylinders})
        (iS : Fin kS → Fin (B.k + 1)) (s₀ : Fin kS → ℝ) (t₀ : Fin kS → AddCircle (1 : ℝ))
        (g : ℕ → Fin kS → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ) (η : Fin kS → ℝ)
        (SL : ∀ a, SphereBubbleTreeLimit e δS (η a) (fun ν ↦ x (ψ ν)) (fun ν ↦ f ν a)
          (fun ν ↦ g ν a))
        (S : Fin kS → BubbleLevelTree 0) (u : ∀ d, (S d).ι → OnePoint ℂ → M),
        0 < δS ∧ (∀ ν a, (x (ψ ν)).domain.parent (f ν a) = (p a).map (f ν)) ∧
        (∀ a, (∀ ν, (x (ψ ν)).domain.attachedIndex (f ν a) =
            Fin.cast (congrArg (· + 1) (hL (ψ ν)).symm) (lev (iS a)).1) ∧
          Tendsto (fun ν ↦ (OnePoint.cylinderCoord
            ((x (ψ ν)).domain.attachmentPoint (f ν a))).1 - c (lev (iS a)).1 (lev (iS a)).2 (ψ ν))
            atTop (𝓝 (s₀ a)) ∧
          Tendsto (fun ν ↦ (OnePoint.cylinderCoord
            ((x (ψ ν)).domain.attachmentPoint (f ν a))).2) atTop (𝓝 (t₀ a))) ∧
        (∀ ν a, g ν a ∞ =
            (flagPoint (x (ψ ν)).domain.data ((x (ψ ν)).domain.parentDart (f ν a))).2 ∧
          IsPseudoholomorphic OnePoint.almostComplexStructure
            OnePoint.almostComplexStructure (g ν a)) ∧
        (∀ a, 0 < η a ∧ (0 : ℝ × ℝ) ∉ (SL a).atInfty.Z ∧
          Tendsto (fun ν ↦ (x (ψ ν)).sphereMap (f ν a).property (g ν a ∞)) atTop
            (𝓝 ((SL a).w₀ ∞))) ∧
        (∀ d, (SL d).IsBubbleLevelTreeOf (S d) (u d)) ∧
        -- The trees of `B`, at a point `y` of attachment, the image of a point `z` of the strip.
        (∀ y : Σ i, B.Z i, ∀ z ∈ Z y.1, (z.1, (z.2 : AddCircle (1 : ℝ))) = y.2.val →
          ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
            (fun ν w ↦ σ.flowLineHamiltonian ((x (ψ ν)).flowLine
              (Fin.cast (congrArg (· + 1) (hL (ψ ν)).symm) (lev y.1).1))
              (c (lev y.1).1 (lev y.1).2 (ψ ν) + w.1, w.2))
            (σ.J ((B.flowLine y.1).curve z.1)) e
            (fun ν w ↦ (x (ψ ν)).cylinderMap
              (Fin.cast (congrArg (· + 1) (hL (ψ ν)).symm) (lev y.1).1)
              (c (lev y.1).1 (lev y.1).2 (ψ ν) + w.1, w.2))
            (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m y.1 z),
          T.IsBalanced (η' y.1) ∧ T.IsStable ∧ T.IsAttached T.sphere ∧
          Tendsto (B.cylinderMap y.1) (𝓝[≠] z) (𝓝 (T.sphere T.root ∞)) ∧
          HasSphereSum.{0} (B.sphere y) fun φ ↦ ∑ q, φ (T.sphere q) +
            ∑ a with p a = none ∧ iS a = y.1 ∧ s₀ a = z.1 ∧ t₀ a = z.2,
              ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) ∧
        (∀ y : Σ i, B.Z i, ∀ z ∈ P y.1, (z.1, (z.2 : AddCircle (1 : ℝ))) = y.2.val →
          HasSphereSum.{0} (B.sphere y) fun φ ↦
            ∑ a with p a = none ∧ iS a = y.1 ∧ s₀ a = z.1 ∧ t₀ a = z.2,
              ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) ∧
        (∀ a, p a = none → (s₀ a, t₀ a) ∉ B.Z (iS a) →
          ∑ d with IsAncestor p a d, (SL d).totalEnergy = 0 ∧
          HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
            fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) ∧
        -- The energies.
        Tendsto (fun ν ↦ (x (ψ ν)).energy) atTop (𝓝 B.toTrajectory.energy) := by
  -- The levels, numbered by one index.
  set N := ∑ r, (K r + 1) - 1
  have hN : N + 1 = ∑ r, (K r + 1) :=
    Nat.sub_add_cancel (Finset.sum_pos (fun r _ ↦ Nat.succ_pos (K r)) Finset.univ_nonempty)
  let lev : Fin (N + 1) ≃ Σ r, Fin (K r + 1) := (finCongr hN).trans finSigmaFinEquiv.symm
  have hlev : ∀ i, finSigmaFinEquiv (lev i) = i.cast hN := fun i ↦ by simp [lev]
  -- 1, 2. The limits of the levels along one subsequence, made smooth.
  obtain ⟨ψ₁, δ, Z, v', m, hψ₁, hδ, hlostF', hcyl', hv'per, hv'smooth, hv'floer⟩ :=
    exists_strictMono_isCylinderLevelLimit_contMDiff hω he he_inj x hx hE hL c ℓ hℓ hlost lev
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
    exists_pos_forall_exists_strictMono_tendsto_sum_isAncestor_and_bubbleLevelTree σ hω he he_inj
  obtain ⟨ψ₂, kS, p, f, iS, s₀, t₀, g', ηS, SL, S, u, η', hψ₂, hp, hiS, hg', hSL, hSu, hη', hT⟩ :=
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
    · exact tendsto_nhds_unique (hTF j ⟨z, h⟩).2.2.2
        (((hv'smooth _ _).continuous.tendsto z).mono_left nhdsWithin_le_nhds) ▸ hRZ j ⟨z, h⟩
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
    (fun ν j ↦ c (lev j).1 (lev j).2 (ψ₁ ν)) hlostF'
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
      (Z (lev i).1 (lev i).2 ∪ P i).Nonempty := fun i ↦ by
    obtain ⟨S', hS', ħ, hħ0, hev⟩ := hħ (lev i).1 (lev i).2
    exact fun _ hvc ↦ ((hcyl' _ _).nonempty_of_forall_apply_eq hS' hħ0
      (hψ₁.tendsto_atTop.eventually hev) hvc).mono Finset.subset_union_left
  -- 7. The bubbling limit, and what it is the limit of.
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, BubblingLimit.ofLevels hN lev hlev ℓ v' hv'per hv'smooth
    hv'floer o g ho₀ ho₁ hg₀ hg₁ hstart hend
    (fun r j t ↦ (hchain' r).tendsto_atBot_prod_nhds_toLoop he.continuous he_inj (hconv' r) j t)
    (fun r j t ↦ (hchain' r).tendsto_atTop_prod_nhds_toLoop he.continuous he_inj (hconv' r) j t)
    Z P hZP R U hU hβ hne, lev, δ, fun i ↦ Z (lev i).1 (lev i).2, P,
    fun i ↦ m (lev i).1 (lev i).2, η', hδ, fun i ↦ (hη' i).1, fun _ ↦ rfl,
    fun i ↦ (hcyl' _ _).comp_tendsto hψ₂.tendsto_atTop, hZP, fun _ ↦ rfl, δS, kS, p, f, iS,
    s₀, t₀, g', ηS, SL, S, u, hδS, hp, hiS, hg', fun a ↦ ⟨(hSL a).1, (hSL a).2.2⟩, hSu, ?_, ?_,
    ?_, ?_⟩
  · rintro ⟨i, q, hq⟩ z hz rfl
    exact ⟨TF i ⟨z, hz⟩, (hTF i ⟨z, hz⟩).1, (hTF i ⟨z, hz⟩).2.1, (hTF i ⟨z, hz⟩).2.2.1,
      (hTF i ⟨z, hz⟩).2.2.2,
      BubblingLimit.hasSphereSum_sphere_ofLevels (Finset.mem_union_left _ hz) hq (hSZ i ⟨z, hz⟩)⟩
  · rintro ⟨i, q, hq⟩ z hz rfl
    exact BubblingLimit.hasSphereSum_sphere_ofLevels (Finset.mem_union_right _ hz) hq
      (hSP i z hz).2.2
  · intro a ha hmem
    have hZ := fun h ↦ hmem (Finset.mem_image.2 ⟨(s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)), h,
      Prod.ext rfl AddCircle.coe_equivIco⟩)
    exact ⟨hEroot a ha (hZ ∘ Finset.mem_union_left _) (hZ ∘ Finset.mem_union_right _),
      hSroot a ha (hZ ∘ Finset.mem_union_left _) (hZ ∘ Finset.mem_union_right _)⟩
  · rwa [BubblingLimit.energy_toTrajectory_ofLevels]

end SymplecticGeometry.Floer.Trajectory

end
