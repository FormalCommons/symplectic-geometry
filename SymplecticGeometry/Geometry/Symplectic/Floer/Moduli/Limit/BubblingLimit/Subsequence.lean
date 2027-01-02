/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.ChainLimit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ChainLevels
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeSubsequence
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.Class
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.OfLevels
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Neck
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderLevelSmooth
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelLimits
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelPointTrees
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelStable
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootComponentLevel
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentTrees.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.TrajectoryEnergyLimit
import SymplecticGeometry.Topology.Instances.AddCircle.EquivIco
import SymplecticGeometry.Topology.Instances.AddCircle.Lift
import TauCeti.Order.Filter.AtTopBot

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
these, with the same map (`HasSameSpheres`); each root component attached at a bubbling point
has its place, at a level or in a neck, in the tree of spheres of the shifted cylinders there
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit`); every level of the trees of `B`,
ghost levels included, is a level of a tree of spheres of the shifted cylinders or of a tree of a
sphere component, with its sphere, or a constant level of a tree of rescaled differences
(`ChainLimit.isLevelSourceOfMem_of_mem_Z`, `ChainLimit.isLevelSourceOfNotMem_of_mem_P`); and the
energy of the trajectory of `B` is the limit of the energies. The conclusion is stated through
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
   are taken (`exists_pos_forall_nonempty_sphereComponentTrees`), below the thresholds of
   `exists_pos_forall_exists_strictMono_level_of_parent_eq_none` for the levels too, and below
   those of `exists_pos_forall_tendsto_nhdsNE_and_tendsto_sphere_cylinderMap`, which hold along
   every subsequence and so give the convergence in the necks of the trees at the bubbling
   points, read along the final subsequence;
   `exists_bubbleTreeSpheres_finset_bubbleLevelTree_of_forall_mem` gives the points and trees
   of the levels;
4. the class identity, the energy limit `tendsto_energy_of_chain_of_bubbleLevelTree` and the
   bubbling points of the levels whose limits do not depend on `s`
   (`IsStripLevelLimit.nonempty_of_forall_apply_eq`) give the data of
   `BubblingLimit.ofLevels`, whose energy is read by `BubblingLimit.energy_toTrajectory_ofLevels`;
   the convergence of the levels, of the sphere components and of the trees that the steps give
   is kept in the conclusion, a `BubblingLimit.ChainLimit`, read on the trees of `ofLevels`
   through `BubblingLimit.hasSameSpheres_sphere_ofLevels`;
5. `exists_pos_forall_exists_strictMono_level_of_parent_eq_none` places the root components at
   each bubbling point in the tree there along a further subsequence, and these places persist
   along further subsequences (`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit.comp`),
   so one subsequence `χ₂` serves all the bubbling points (`TauCeti.extraction_forall_of_finite`),
   as for the children of the sphere components in
   `exists_pos_forall_nonempty_sphereComponentTrees`;
   two lifts of the points of attachment that tend to the same point eventually agree
   (`AddCircle.eventuallyEq_of_coe_eq_of_tendsto`), so the places hold for every such lift. The
   rest is read along `χ₂`: the limits of the sphere components by
   `Trajectory.SphereComponentLimits.compStrictMono`, and the trees at the bubbling points by
   `TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`. The source of each level of the
   trees of the points of the levels, which step 3 gives, is carried to the trees of `ofLevels`
   along the equivalence of `BubblingLimit.exists_equiv_isFullSubtreeEmbedding_ofLevels_image`
   (`Trajectory.SphereComponentLimits.IsLevelSourceOfMem.map_isFullSubtreeEmbedding` and its
   analogue for `IsLevelSourceOfNotMem`) and read along `χ₂`
   (`Trajectory.SphereComponentLimits.IsLevelSourceOfMem.compStrictMono` and its analogue).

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

omit [I.Boundaryless] [CompactSpace M] [T2Space M] [NormedSpace ℝ F] in
/-- The step of `exists_strictMono_bubblingLimit_tendsto_energy` that places the root components
in the trees at the bubbling points of the levels. Let `Hl` hold the limits of the sphere
components of `y ν`, with levels `j : Fin N` on the cylinders `cyl ν j` with shifts `τ ν j`, and
let `TF j z` be trees of spheres of the shifted cylinders at the points `z ∈ Zs j`, such that
`hroot` places, along a further subsequence, any countable family of root components of
`y (χ k)` on the level `j` whose shifted points of attachment have lifts tending to `z`
(`TrajectoryDomain.IsAttachmentLift`), as
`exists_pos_forall_exists_strictMono_level_of_parent_eq_none` does. Then along one subsequence
`χ₂`, every root component `a` on a level `j` has its place in `TF j z`, read along `χ₂`, for
every lift of its shifted points of attachment that tends to `z`. -/
private theorem exists_strictMono_forall_isLevelOrNeckLimit_compStrictMono
    {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {cyl : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
    {τ : ℕ → Fin N → ℝ} {ℓ : Fin N → SimplexFlowLine n} {Zs : Fin N → Finset (ℝ × ℝ)}
    {m : Fin N → ℝ × ℝ → ℝ} {δS : ℝ} (Hl : SphereComponentLimits e δS y cyl τ)
    (TF : ∀ j (z : Zs j), SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
      (fun ν w ↦ σ.flowLineHamiltonian ((y ν).flowLine (cyl ν j)) (τ ν j + w.1, w.2))
      (σ.J ((ℓ j).curve z.val.1)) e (fun ν w ↦ (y ν).cylinderMap (cyl ν j) (τ ν j + w.1, w.2))
      (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m j z.val))
    (hroot : ∀ j (z : Zs j) ⦃χ : ℕ → ℕ⦄ (hχ : StrictMono χ) ⦃κ : Type⦄ [Countable κ]
      ⦃a : κ → ∀ k, {v // v ∉ range (y (χ k)).domain.cylinders}⦄,
      (∀ l k, (y (χ k)).domain.parent (a l k) = none) →
      (∀ l k, (y (χ k)).domain.attachedIndex (a l k) = cyl (χ k) j) →
      ∀ ⦃Y : κ → ℕ → ℝ × ℝ⦄, (∀ l, TrajectoryDomain.IsAttachmentLift
        (fun k ↦ (y (χ k)).domain) (a l) (fun k ↦ τ (χ k) j) z.val (Y l)) →
      ∀ ⦃q : κ → M⦄, (∀ l, Tendsto (fun k ↦ (y (χ k)).sphereMap (a l k).property
        (flagPoint (y (χ k)).domain.data ((y (χ k)).domain.parentDart (a l k))).2) atTop
          (𝓝 (q l))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ l,
        ((TF j z).compStrictMono hχ (IsConvergentRoot.comp_strictMono hχ)).IsLevelOrNeckLimit
          (TF j z).toBubbleLevelTree (TF j z).sphere id φ (Y l) (q l)) :
    ∃ χ₂ : ℕ → ℕ, ∃ hχ₂ : StrictMono χ₂, ∀ j (z : Zs j) (a : Fin Hl.k), Hl.p a = none →
      Hl.i a = j → ∀ Y : ℕ → ℝ × ℝ, TrajectoryDomain.IsAttachmentLift
        (fun ν ↦ (y (χ₂ ν)).domain) (fun ν ↦ Hl.f (χ₂ ν) a) (fun ν ↦ τ (χ₂ ν) j) z.val Y →
      ((TF j z).compStrictMono hχ₂ (IsConvergentRoot.comp_strictMono hχ₂)).IsLevelOrNeckLimit
        (TF j z).toBubbleLevelTree (TF j z).sphere id id Y ((Hl.L a).w₀ ∞) := by
  -- The shifted points of attachment of the root components at `z`, lifted to the plane.
  have hlift : ∀ j (z : Zs j) (a : rootComponentsAt Hl.p Hl.i Hl.s₀ Hl.t₀ j z.val),
      ∃ Y : ℕ → ℝ × ℝ, TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y ν).domain)
        (fun ν ↦ Hl.f ν a.val) (fun ν ↦ τ ν j) z.val Y := by
    rintro j z ⟨a, ha⟩
    obtain ⟨-, rfl, hs, ht⟩ := mem_rootComponentsAt.1 ha
    exact Hl.exists_lift_attachmentPoint a hs ht
  choose Y hY using hlift
  have hP (z : ℝ × ℝ) {χ : ℕ → ℕ} (hχ : StrictMono χ) :=
    IsConvergentRoot.comp_strictMono (c₀ := z) hχ
  -- One subsequence for all the bubbling points: the places persist along subsequences.
  obtain ⟨χ₂, hχ₂, hC⟩ := TauCeti.extraction_forall_of_finite (ι := Σ j, Zs j)
    (P := fun jz χ ↦ ∀ a, (TF jz.1 jz.2).IsLevelOrNeckLimit (TF jz.1 jz.2).toBubbleLevelTree
      (TF jz.1 jz.2).sphere id χ (Y jz.1 jz.2 a) ((Hl.L a.val).w₀ ∞))
    (fun ⟨j, z⟩ χ hχ ↦ by
      obtain ⟨φ, hφ, hpl⟩ := hroot j z hχ
        (κ := rootComponentsAt Hl.p Hl.i Hl.s₀ Hl.t₀ j z.val)
        (a := fun a k ↦ Hl.f (χ k) a.val)
        (fun a k ↦ (Hl.parent_eq (χ k) a.val).trans
          (by rw [(mem_rootComponentsAt.1 a.property).1, Option.map_none]))
        (fun a k ↦ (Hl.attachedIndex_eq (χ k) a.val).trans
          (by rw [(mem_rootComponentsAt.1 a.property).2.1]))
        (Y := fun a k ↦ Y j z a (χ k)) (fun a ↦ (hY j z a).comp_strictMono hχ)
        (q := fun a ↦ (Hl.L a.val).w₀ ∞)
        fun a ↦ ((Hl.tendsto_sphereMap a.val).comp hχ.tendsto_atTop).congr fun k ↦ by
          rw [Function.comp_apply, Hl.g_apply_infty]
      exact ⟨φ, hφ, fun a ↦ (SmoothTwoForm.BubbleTreeLevels.isLevelOrNeckLimit_compStrictMono_iff
        hχ (hP z.val hχ)).1 (hpl a)⟩)
    fun _ _ _ hχ' h a ↦ (h a).comp hχ'.tendsto_atTop
  refine ⟨χ₂, hχ₂, fun j z a ha hai Y' ⟨hY'z, hY'⟩ ↦ ?_⟩
  subst hai
  -- The component is attached at `z`, since `Y'` tends to `z`.
  have hY'l : TrajectoryDomain.IsAttachmentLift (fun ν ↦ (y (χ₂ ν)).domain)
      (fun ν ↦ Hl.f (χ₂ ν) a) (fun ν ↦ τ (χ₂ ν) (Hl.i a)) z.val Y' := ⟨hY'z, hY'⟩
  have hs : Hl.s₀ a = z.val.1 := tendsto_nhds_unique
    ((Hl.tendsto_attachmentPoint_fst a).comp hχ₂.tendsto_atTop) hY'l.tendsto_cylinderCoord_fst_sub
  have ht : Hl.t₀ a = z.val.2 := tendsto_nhds_unique
    ((Hl.tendsto_attachmentPoint_snd a).comp hχ₂.tendsto_atTop) hY'l.tendsto_cylinderCoord_snd
  set a' : rootComponentsAt Hl.p Hl.i Hl.s₀ Hl.t₀ (Hl.i a) z.val :=
    ⟨a, mem_rootComponentsAt.2 ⟨ha, rfl, hs, ht⟩⟩
  -- `Y'` and the lift chosen above eventually agree.
  have hpair (ν : ℕ) := ((hY _ z a').cylinderCoord_eq (χ₂ ν)).symm.trans (hY' ν)
  refine ((SmoothTwoForm.BubbleTreeLevels.isLevelOrNeckLimit_compStrictMono_iff (φ := id) hχ₂
    (hP z.val hχ₂)).2 (hC ⟨_, z⟩ a')).congr tendsto_id ?_
  filter_upwards [AddCircle.eventuallyEq_of_coe_eq_of_tendsto
    (Eventually.of_forall fun ν ↦ congrArg Prod.snd (hpair ν))
    ((continuous_snd.tendsto _).comp ((hY _ z a').tendsto.comp hχ₂.tendsto_atTop))
    ((continuous_snd.tendsto _).comp hY'z)] with ν hν
  exact Prod.ext (add_left_cancel (congrArg Prod.fst (hpair ν))) hν

omit [T2Space M] in
/-- The thresholds and the places of the root components of
`exists_strictMono_bubblingLimit_tendsto_energy`. Let the shifted cylinders of `y` at the levels
`j : Fin N` converge off bubbling points (`IsCylinderLevelLimit`). There are thresholds
`η₂ j > 0` with the following property. Let `Hl` hold the limits of the sphere components along
a subsequence `ψ`, with the gaps of the levels below `η₂`, and let each `TF j z` be a bubbling
tree of the shifted cylinders at a bubbling point `z` of the level `j`, with the gap of that
level. Then along one further subsequence `χ₂`, every root component `a` on a level `j` has its
place in `TF j z`, read along `χ₂`, for every lift of its shifted points of attachment that
tends to `z`. -/
private theorem exists_pos_forall_exists_strictMono_forall_isLevelOrNeckLimit
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {δ E₀ : ℝ}
    {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {cyl : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
    {τ : ℕ → Fin N → ℝ} {ℓ : Fin N → SimplexFlowLine n} {Z : Fin N → Finset (ℝ × ℝ)}
    {v : Fin N → ℝ × ℝ → M} {m : Fin N → ℝ × ℝ → ℝ}
    (hcyl : ∀ j, IsCylinderLevelLimit e δ E₀ y (fun ν ↦ cyl ν j) (fun ν ↦ τ ν j) (ℓ j) (Z j)
      (v j) (m j)) :
    ∃ η₂ : Fin N → ℝ, (∀ j, 0 < η₂ j) ∧ ∀ ⦃δS : ℝ⦄ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
      ∀ Hl : SphereComponentLimits e δS (fun ν ↦ y (ψ ν)) (fun ν ↦ cyl (ψ ν)) (fun ν ↦ τ (ψ ν)),
      (∀ j, Hl.η' j < η₂ j) →
      ∀ TF : ∀ j (z : Z j), SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
        (fun ν w ↦ σ.flowLineHamiltonian ((y (ψ ν)).flowLine (cyl (ψ ν) j))
          (τ (ψ ν) j + w.1, w.2))
        (σ.J ((ℓ j).curve z.val.1)) e
        (fun ν w ↦ (y (ψ ν)).cylinderMap (cyl (ψ ν) j) (τ (ψ ν) j + w.1, w.2))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m j z.val),
      (∀ j z, (TF j z).IsBubblingTree (Hl.η' j) (v j)) →
      ∃ χ₂ : ℕ → ℕ, ∃ hχ₂ : StrictMono χ₂, ∀ j (z : Z j) (a : Fin Hl.k), Hl.p a = none →
        Hl.i a = j → ∀ Y : ℕ → ℝ × ℝ, TrajectoryDomain.IsAttachmentLift
          (fun ν ↦ (y (ψ (χ₂ ν))).domain) (fun ν ↦ Hl.f (χ₂ ν) a) (fun ν ↦ τ (ψ (χ₂ ν)) j)
          z.val Y →
        ((TF j z).compStrictMono hχ₂ (IsConvergentRoot.comp_strictMono hχ₂)).IsLevelOrNeckLimit
          (TF j z).toBubbleLevelTree (TF j z).sphere id id Y ((Hl.L a).w₀ ∞) := by
  choose η₂ hη₂ Hroot using fun j ↦
    exists_pos_forall_exists_strictMono_level_of_parent_eq_none he he_inj
      (γy := fun _ ↦ γy) (β := fun _ ↦ β) (x := y) (i := fun ν ↦ cyl ν j) (c := fun ν ↦ τ ν j)
      (hcyl j).subset_univ_prod_Ico (hcyl j).periodic (hcyl j).integrableOn
      (hcyl j).tendsto_setIntegral_ball (hcyl j).tendstoLocallyC1On.tendsto_apply
  refine ⟨η₂, hη₂, fun δS ψ hψ Hl hη TF hTF ↦ ?_⟩
  exact exists_strictMono_forall_isLevelOrNeckLimit_compStrictMono Hl TF
    fun j z χ hχ _ _ _ hpar hidx _ hY ↦
      have hT := ((TF j z).isBubblingTree_compStrictMono_iff hχ
        (IsConvergentRoot.comp_strictMono hχ)).2 (hTF j z)
      (Hroot j (hη j) (hψ.comp hχ) z.property _ hT.isBalanced hT.isAttached).2 hpar hidx hY

omit [T2Space M] in
/-- The class identity of `exists_strictMono_bubblingLimit_tendsto_energy`: the class theorem
`exists_pos_forall_val_vsub_chain_eq_neg_sum_sphericalClass`, read on the trees of the sphere
components `H` (`SphereComponentTrees`) of the levels numbered by `lev`, and on trees `TF` of the
shifted cylinders at the points `Z` and trees `R j z` with maps `U j z` at the points `Z ∪ P` of
the levels, as `exists_bubbleTreeSpheres_finset_bubbleLevelTree_of_forall_mem` gives them.

There are `η₁ > 0` and positive thresholds `δ₀` on the simplex with the following property. Let
the gaps of `H` lie below `δ₀` and those of its levels below `θ' ≤ η₁`, let each `TF j z` be a
bubbling tree with the gap of the level `j`, let the points of `P j` lie in `ℝ × [0, 1)` off
`Z`, let the non-constant spheres of each `U j z` be those of `TF j z` (for `z ∈ Z`) and of the
trees of the components attached at `z` (`HasSameSpheres`), and let the components attached at
no point of `Z ∪ P` have only constant spheres. Then `β` minus the class of the chain of the
limit cylinders is minus the sum of the classes of the spheres of the maps `U j z`. -/
private theorem exists_pos_forall_sphereComponentTrees_val_vsub_chain_eq_neg_sum_sphericalClass
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {x : ℕ → Trajectory σ γx γy β} {L : ℕ} (hL : ∀ k, (x k).domain.length = L)
    {K : Fin (L + 1) → ℕ} {c : ∀ r, Fin (K r + 1) → ℕ → ℝ}
    {ℓ : ∀ r, Fin (K r + 1) → SimplexFlowLine n} {Z : ∀ r, Fin (K r + 1) → Finset (ℝ × ℝ)}
    {v : ∀ r, Fin (K r + 1) → ℝ × ℝ → M} {m : ∀ r, Fin (K r + 1) → ℝ × ℝ → ℝ}
    (hZ : ∀ r j, (Z r j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    (hvper : ∀ r j s t, v r j (s, t + 1) = v r j (s, t))
    (hvint : ∀ r j, IntegrableOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ r j)) (v r j))
        (univ ×ˢ Ico 0 1))
    (hm : ∀ r j, ∀ z ∈ Z r j, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ σ.flowLineHamiltonian
            ((x k).flowLine (Fin.cast (congrArg (· + 1) (hL k).symm) r)) (c r j k + w.1, w.2))
          (fun w ↦ (x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r)
            (c r j k + w.1, w.2)) y) atTop
      (𝓝 (m r j z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ r j)) (v r j) y)))
    (hv : ∀ r j, Continuous (v r j))
    (hconv : ∀ r j, TendstoLocallyUniformlyOn
      (fun k y ↦ e ((x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r)
        (c r j k + y.1, y.2))) (fun y ↦ e (v r j y)) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z r j})
    {o : ∀ r, Fin (K r + 2) →
      Σ w : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH w t)) 1}
    {g : Fin (L + 2) →
      Σ w : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH w t)) 1}
    (hchain : ∀ r, IsLevelChain e
      (fun k ↦ (x k).cylinderMap (Fin.cast (congrArg (· + 1) (hL k).symm) r)) (c r)
      (fun j ↦ periodicSolutionLoop (o r j).2))
    (ho₀ : ∀ r, o r 0 = g r.castSucc) (ho₁ : ∀ r, o r (Fin.last _) = g r.succ)
    (hg₀ : g 0 = ⟨Fin.last n, γy⟩) (hg₁ : g (Fin.last _) = ⟨0, γx⟩)
    {N : ℕ} (lev : Fin N ≃ Σ r, Fin (K r + 1)) :
    ∃ η₁ > 0, ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃δS : ℝ⦄ ⦃θ' : Fin N → ℝ⦄, (∀ j, θ' j ≤ η₁) →
      ∀ (H : SphereComponentTrees e δS x
          (fun ν j ↦ Fin.cast (congrArg (· + 1) (hL ν).symm) (lev j).1)
          (fun ν j ↦ c (lev j).1 (lev j).2 ν) (fun j ↦ ℓ (lev j).1 (lev j).2)
          (fun j ↦ Z (lev j).1 (lev j).2) (fun j ↦ v (lev j).1 (lev j).2)
          (fun j ↦ m (lev j).1 (lev j).2) δ₀ θ')
        (TF : ∀ j (z : Z (lev j).1 (lev j).2), SmoothTwoForm.BubbleTreeSpheres ω
          (fun _ _ _ ↦ 0)
          (fun ν w ↦ σ.flowLineHamiltonian ((x (H.ψ ν)).flowLine
            (Fin.cast (congrArg (· + 1) (hL (H.ψ ν)).symm) (lev j).1))
            (c (lev j).1 (lev j).2 (H.ψ ν) + w.1, w.2))
          (σ.J ((ℓ (lev j).1 (lev j).2).curve z.val.1)) e
          (fun ν w ↦ (x (H.ψ ν)).cylinderMap
            (Fin.cast (congrArg (· + 1) (hL (H.ψ ν)).symm) (lev j).1)
            (c (lev j).1 (lev j).2 (H.ψ ν) + w.1, w.2))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m (lev j).1 (lev j).2 z.val))
        (P : Fin N → Finset (ℝ × ℝ)) (R : Fin N → ℝ × ℝ → BubbleLevelTree 0)
        (U : ∀ j z, (R j z).ι → OnePoint ℂ → M)
        (hU : ∀ j, ∀ z ∈ Z (lev j).1 (lev j).2 ∪ P j, ∀ X, Continuous (U j z X)),
      (∀ j z, (TF j z).IsBubblingTree (H.toLimits.η' j) (v (lev j).1 (lev j).2)) →
      (∀ j (z : Z (lev j).1 (lev j).2), HasSameSpheres (U j z) (Sum.elim (TF j z).sphere
        (Sigma.uncurry fun a : rootComponentsAt H.toLimits.p H.toLimits.i H.toLimits.s₀
            H.toLimits.t₀ j z.val ↦
          Sigma.uncurry fun d : {d // IsAncestor H.toLimits.p a.val d} ↦ H.toLimits.u d))) →
      (∀ j, ∀ z ∈ P j, z ∈ univ ×ˢ Ico 0 1 ∧ z ∉ Z (lev j).1 (lev j).2) →
      (∀ j, ∀ z ∈ P j, HasSameSpheres (U j z) (Sigma.uncurry
        fun a : rootComponentsAt H.toLimits.p H.toLimits.i H.toLimits.s₀ H.toLimits.t₀ j z ↦
          Sigma.uncurry fun d : {d // IsAncestor H.toLimits.p a.val d} ↦ H.toLimits.u d)) →
      (∀ a, H.toLimits.p a = none →
        (H.toLimits.s₀ a, (AddCircle.equivIco 1 0 (H.toLimits.t₀ a) : ℝ)) ∉
          Z (lev (H.toLimits.i a)).1 (lev (H.toLimits.i a)).2 →
        (H.toLimits.s₀ a, (AddCircle.equivIco 1 0 (H.toLimits.t₀ a) : ℝ)) ∉
          P (H.toLimits.i a) →
        ¬HasNonconstSphereBelow H.toLimits.p H.toLimits.u a) →
      (β -ᵥ (CylinderClass.chain (fun r ↦ periodicSolutionLoop (g r).2) fun r ↦
          (CylinderClass.chain (fun j ↦ periodicSolutionLoop (o r j).2) fun j ↦
            CylinderClass.ofAsymptotic (hv r j) (fun s ↦ by simpa using (hvper r j s 0).symm)
              ((hchain r).tendsto_atBot_prod_nhds_toLoop he.continuous he_inj (hconv r) j)
              ((hchain r).tendsto_atTop_prod_nhds_toLoop he.continuous he_inj (hconv r) j)).cast
            (congrArg (fun x ↦ periodicSolutionLoop x.2) (ho₀ r))
            (congrArg (fun x ↦ periodicSolutionLoop x.2) (ho₁ r))).cast
          (congrArg (fun x ↦ periodicSolutionLoop x.2) hg₀)
          (congrArg (fun x ↦ periodicSolutionLoop x.2) hg₁)).val =
        -(∑ j, ∑ z : ↥(Z (lev j).1 (lev j).2 ∪ P j), ∑ X,
          sphericalClass ⟨U j z X, hU j z z.property X⟩).val := by
  obtain ⟨η₁, hη₁, δ₀, hδ₀, HC⟩ := exists_pos_forall_val_vsub_chain_eq_neg_sum_sphericalClass
    he he_inj hL hZ hvper hvint hm hv hconv hchain (g := fun r ↦ periodicSolutionLoop (g r).2)
    (fun r ↦ by rw [ho₀]) (fun r ↦ by rw [ho₁]) (by rw [hg₀]) (by rw [hg₁])
  refine ⟨η₁, hη₁, δ₀, hδ₀, fun δS θ' hθ' H TF P R U hU hTF hQZ hP hQP hQroot ↦ ?_⟩
  classical
  -- The trees of the shifted cylinders, read on the chains of the cylinders.
  obtain ⟨Tc, hTc⟩ : ∃ Tc : ∀ a : Σ r, Fin (K r + 1), ∀ z : Z a.1 a.2,
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
        (fun k w ↦ σ.flowLineHamiltonian ((x (H.ψ k)).flowLine
          (Fin.cast (congrArg (· + 1) (hL (H.ψ k)).symm) a.1))
          (c a.1 a.2 (H.ψ k) + w.1, w.2))
        (σ.J ((ℓ a.1 a.2).curve z.val.1)) e
        (fun k w ↦ (x (H.ψ k)).cylinderMap
          (Fin.cast (congrArg (· + 1) (hL (H.ψ k)).symm) a.1)
          (c a.1 a.2 (H.ψ k) + w.1, w.2))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m a.1 a.2 z.val),
      ∀ j, Tc (lev j) = TF j :=
    ⟨Equiv.piCongrLeft _ lev TF, fun j ↦ Equiv.piCongrLeft_apply_apply _ _ _ _⟩
  have hTc' : ∀ a : Σ r, Fin (K r + 1), ∀ z,
      (Tc a z).IsBubblingTree (H.toLimits.η' (lev.symm a)) (v a.1 a.2) :=
    lev.surjective.forall.2 fun j z ↦ by rw [hTc, Equiv.symm_apply_apply]; exact hTF j z
  -- The sums over the spheres of the trees are read off the identification of their spheres.
  exact HC (η := fun r i ↦ H.toLimits.η' (lev.symm ⟨r, i⟩))
    (fun r i ↦ (H.η'_lt _).trans_le (hθ' _))
    H.strictMono (fun r i z ↦ Tc ⟨r, i⟩ z) (fun r i z ↦ (hTc' ⟨r, i⟩ z).isBalanced)
    (fun r i z ↦ (hTc' ⟨r, i⟩ z).isAttached) (fun r i z ↦ (hTc' ⟨r, i⟩ z).tendsto) H.toLimits.f
    H.toLimits.parent_eq H.toLimits.g H.toLimits.isPseudoholomorphic_g H.toLimits.η H.toLimits.L
    H.η_lt H.toLimits.zero_notMem_atInfty_Z H.toLimits.S H.toLimits.u
    H.toLimits.isBubbleLevelTreeOf lev H.toLimits.i H.toLimits.s₀ H.toLimits.t₀ P R U hU
    (fun j z ↦ by
      rw [hTc]
      exact (hQZ j z).hasSphereSum_sumElim_sigma_finset_sigma_subtype
        (q := fun a d ↦ IsAncestor H.toLimits.p a d) (V := fun _ d ↦ H.toLimits.u d))
    (fun j z hz ↦ ⟨(hP j z hz).1, (hP j z hz).2,
      (hQP j z hz).hasSphereSum_sigma_finset_sigma_subtype
        (q := fun a d ↦ IsAncestor H.toLimits.p a d) (V := fun _ d ↦ H.toLimits.u d)⟩)
    fun a ha haZ haP ↦ (hasSameSpheres_of_forall_const isEmptyElim
      fun ⟨⟨d, hd⟩, c⟩ ↦
        not_hasNonconstSphereBelow_iff.1 (hQroot a ha haZ haP) d hd c).hasSphereSum_sigma_subtype

omit [I.Boundaryless] [CompactSpace M] [T2Space M] [NormedSpace ℝ F] in
open Classical in
/-- The last step of `exists_strictMono_bubblingLimit_tendsto_energy`: the assembly of the bubbling
limit `BubblingLimit.ofLevels` of the data of the levels and of its `BubblingLimit.ChainLimit`,
along a subsequence `χ₂` of a sequence `y`. The data are those that the earlier steps give for
`y`: the convergence of the levels (`hcyl`) and of the energies away from them (`hlost`), the
limits `Hl` of the sphere components, the trees `TF` of the shifted cylinders at the bubbling
points with the places `hplace` of the root components in them along `χ₂`, the identification of
the spheres and the sources of the levels of the trees `R` (`hQZ`, `hQP`, `hLZ`, `hLP`), the
root components attached at no point of the levels (`hEroot`, `hQroot`), and the limit `hEn` of
the energies. -/
private theorem exists_chainLimit_comp_strictMono {e : M → F} {E₀ : ℝ}
    {y : ℕ → Trajectory σ γx γy β} {L : ℕ} {hL : ∀ ν, (y ν).domain.length = L}
    {K : Fin (L + 1) → ℕ} {c : ∀ r, Fin (K r + 1) → ℕ → ℝ} {N : ℕ}
    (hN : N + 1 = ∑ r, (K r + 1)) (lev : Fin (N + 1) ≃ Σ r, Fin (K r + 1))
    (hlev : ∀ i, finSigmaFinEquiv (lev i) = i.cast hN)
    (ℓ : ∀ r, Fin (K r + 1) → SimplexFlowLine n) (v : ∀ r, Fin (K r + 1) → ℝ × ℝ → M)
    (hvper : ∀ r j s t, v r j (s, t + 1) = v r j (s, t))
    (hv : ∀ r j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (v r j))
    (hfloer : ∀ r j z, ω.floerOperator
      (fun z x ↦ (σ.J ((ℓ r j).curve z.1)).toEndomorphism x) (fun _ _ ↦ 0)
      (σ.flowLineHamiltonian (ℓ r j)) (v r j) z = 0)
    (o : ∀ r, Fin (K r + 2) →
      Σ w : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH w t)) 1)
    (g : Fin (L + 2) →
      Σ w : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH w t)) 1)
    (ho₀ : ∀ r, o r 0 = g r.castSucc) (ho₁ : ∀ r, o r (Fin.last _) = g r.succ)
    (hg₀ : g 0 = ⟨Fin.last n, γy⟩) (hg₁ : g (Fin.last _) = ⟨0, γx⟩)
    (hstart : ∀ r j, (o r j.castSucc).1 = (ℓ r j).startVertex)
    (hend : ∀ r j, (o r j.succ).1 = (ℓ r j).endVertex)
    (hv₀ : ∀ r j (t : unitInterval), Tendsto (v r j) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((periodicSolutionLoop (o r j.castSucc).2).toLoop t)))
    (hv₁ : ∀ r j (t : unitInterval), Tendsto (v r j) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 ((periodicSolutionLoop (o r j.succ).2).toLoop t)))
    (Z : ∀ r, Fin (K r + 1) → Finset (ℝ × ℝ)) (P : Fin (N + 1) → Finset (ℝ × ℝ))
    (hZP : ∀ i, ((Z (lev i).1 (lev i).2 ∪ P i : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
      univ ×ˢ Ico 0 1)
    (hPZ : ∀ i, Disjoint (Z (lev i).1 (lev i).2) (P i))
    (R : Fin (N + 1) → ℝ × ℝ → BubbleLevelTree 0) (U : ∀ i z, (R i z).ι → OnePoint ℂ → M)
    (hU : ∀ i, ∀ z ∈ Z (lev i).1 (lev i).2 ∪ P i, (R i z).IsStablePseudoholomorphic
      (σ.J ((ℓ (lev i).1 (lev i).2).curve z.1)) (U i z) (v (lev i).1 (lev i).2 z))
    (hβ : (β -ᵥ (CylinderClass.chain (fun r ↦ periodicSolutionLoop (g r).2) fun r ↦
        (CylinderClass.chain (fun j ↦ periodicSolutionLoop (o r j).2) fun j ↦
          CylinderClass.ofAsymptotic (hv r j).continuous
            (fun s ↦ by simpa using (hvper r j s 0).symm) (hv₀ r j) (hv₁ r j)).cast
          (congrArg (fun x ↦ periodicSolutionLoop x.2) (ho₀ r))
          (congrArg (fun x ↦ periodicSolutionLoop x.2) (ho₁ r))).cast
        (congrArg (fun x ↦ periodicSolutionLoop x.2) hg₀)
        (congrArg (fun x ↦ periodicSolutionLoop x.2) hg₁)).val =
      -(∑ i, ∑ z : ↥(Z (lev i).1 (lev i).2 ∪ P i), ∑ X,
        sphericalClass ⟨U i z X, ((hU i z z.property).contMDiff X).continuous⟩).val)
    (hne : ∀ i, (∀ s s', ℓ (lev i).1 (lev i).2 s = ℓ (lev i).1 (lev i).2 s') →
      (∀ s s' t, v (lev i).1 (lev i).2 (s, t) = v (lev i).1 (lev i).2 (s', t)) →
      (Z (lev i).1 (lev i).2 ∪ P i).Nonempty)
    {δ : ℝ} {m : ∀ r, Fin (K r + 1) → ℝ × ℝ → ℝ} (hδ : 0 < δ)
    (hcyl : ∀ i, IsCylinderLevelLimit e δ E₀ y
      (fun ν ↦ Fin.cast (congrArg (· + 1) (hL ν).symm) (lev i).1)
      (fun ν ↦ c (lev i).1 (lev i).2 ν) (ℓ (lev i).1 (lev i).2) (Z (lev i).1 (lev i).2)
      (v (lev i).1 (lev i).2) (m (lev i).1 (lev i).2))
    (hlost : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀, (y ν).energyOn (fun q ↦ {s | ∀ l,
      Fin.cast (congrArg (· + 1) (hL ν).symm) (lev l).1 = q →
        R < |s - c (lev l).1 (lev l).2 ν|}) < ε)
    {δS : ℝ} (hδS : 0 < δS) (Hl : SphereComponentLimits e δS y
      (fun ν j ↦ Fin.cast (congrArg (· + 1) (hL ν).symm) (lev j).1)
      (fun ν j ↦ c (lev j).1 (lev j).2 ν))
    (TF : ∀ j (z : Z (lev j).1 (lev j).2), SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
      (fun ν w ↦ σ.flowLineHamiltonian ((y ν).flowLine
        (Fin.cast (congrArg (· + 1) (hL ν).symm) (lev j).1)) (c (lev j).1 (lev j).2 ν + w.1, w.2))
      (σ.J ((ℓ (lev j).1 (lev j).2).curve z.val.1)) e
      (fun ν w ↦ (y ν).cylinderMap (Fin.cast (congrArg (· + 1) (hL ν).symm) (lev j).1)
        (c (lev j).1 (lev j).2 ν + w.1, w.2))
      (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m (lev j).1 (lev j).2 z.val))
    (hTF : ∀ j z, (TF j z).IsBubblingTree (Hl.η' j) (v (lev j).1 (lev j).2))
    {χ₂ : ℕ → ℕ} (hχ₂ : StrictMono χ₂)
    (hplace : ∀ j (z : Z (lev j).1 (lev j).2) (a : Fin Hl.k), Hl.p a = none →
      Hl.i a = j → ∀ Y : ℕ → ℝ × ℝ, TrajectoryDomain.IsAttachmentLift
        (fun ν ↦ (y (χ₂ ν)).domain) (fun ν ↦ Hl.f (χ₂ ν) a)
        (fun ν ↦ c (lev j).1 (lev j).2 (χ₂ ν)) z.val Y →
      ((TF j z).compStrictMono hχ₂ (IsConvergentRoot.comp_strictMono hχ₂)).IsLevelOrNeckLimit
        (TF j z).toBubbleLevelTree (TF j z).sphere id id Y ((Hl.L a).w₀ ∞))
    (hnroot : ∀ j (z : Z (lev j).1 (lev j).2) ⦃p : ℕ → ℝ × ℝ⦄, Tendsto p atTop (𝓝 z.val) →
      Tendsto (fun ν ↦ ‖((TF j z).compStrictMono hχ₂
        (IsConvergentRoot.comp_strictMono hχ₂)).levelCoord (TF j z).root ν (p ν)‖) atTop atTop →
      Tendsto (fun ν ↦ e ((y (χ₂ ν)).cylinderMap
        (Fin.cast (congrArg (· + 1) (hL (χ₂ ν)).symm) (lev j).1)
        (c (lev j).1 (lev j).2 (χ₂ ν) + (p ν).1, (p ν).2))) atTop
        (𝓝 (e ((TF j z).sphere (TF j z).root ∞))))
    (hnpar : ∀ j (z : Z (lev j).1 (lev j).2) ⦃a b : (TF j z).ι⦄, (TF j z).parent b = some a →
      ∀ ⦃p : ℕ → ℝ × ℝ⦄, Tendsto (fun ν ↦ ((TF j z).compStrictMono hχ₂
        (IsConvergentRoot.comp_strictMono hχ₂)).levelCoord a ν (p ν)) atTop (𝓝 ((TF j z).w b)) →
      Tendsto (fun ν ↦ ‖((TF j z).compStrictMono hχ₂
        (IsConvergentRoot.comp_strictMono hχ₂)).levelCoord b ν (p ν)‖) atTop atTop →
      Tendsto (fun ν ↦ e ((y (χ₂ ν)).cylinderMap
        (Fin.cast (congrArg (· + 1) (hL (χ₂ ν)).symm) (lev j).1)
        (c (lev j).1 (lev j).2 (χ₂ ν) + (p ν).1, (p ν).2))) atTop
        (𝓝 (e ((TF j z).sphere a (Complex.equivRealProdCLM.symm ((TF j z).w b))))))
    (hQZ : ∀ j (z : Z (lev j).1 (lev j).2), HasSameSpheres (U j z) (Sum.elim (TF j z).sphere
      (Sigma.uncurry fun a : rootComponentsAt Hl.p Hl.i Hl.s₀ Hl.t₀ j z.val ↦
        Sigma.uncurry fun d : {d // IsAncestor Hl.p a.val d} ↦ Hl.u d)))
    (hQP : ∀ j, ∀ z ∈ P j, HasSameSpheres (U j z) (Sigma.uncurry
      fun a : rootComponentsAt Hl.p Hl.i Hl.s₀ Hl.t₀ j z ↦
        Sigma.uncurry fun d : {d // IsAncestor Hl.p a.val d} ↦ Hl.u d))
    (hLZ : ∀ j (z : Z (lev j).1 (lev j).2), Hl.IsLevelSourceOfMem j z.val (TF j z) (R j z) (U j z))
    (hLP : ∀ j, ∀ z ∈ P j,
      Hl.IsLevelSourceOfNotMem j z (v (lev j).1 (lev j).2) (R j z) (U j z))
    (hEroot : ∀ a, Hl.p a = none →
      (Hl.s₀ a, (AddCircle.equivIco 1 0 (Hl.t₀ a) : ℝ)) ∉ Z (lev (Hl.i a)).1 (lev (Hl.i a)).2 →
      (Hl.s₀ a, (AddCircle.equivIco 1 0 (Hl.t₀ a) : ℝ)) ∉ P (Hl.i a) →
      ∑ d with IsAncestor Hl.p a d, (Hl.L d).totalEnergy = 0)
    (hQroot : ∀ a, Hl.p a = none →
      (Hl.s₀ a, (AddCircle.equivIco 1 0 (Hl.t₀ a) : ℝ)) ∉ Z (lev (Hl.i a)).1 (lev (Hl.i a)).2 →
      (Hl.s₀ a, (AddCircle.equivIco 1 0 (Hl.t₀ a) : ℝ)) ∉ P (Hl.i a) →
      ¬HasNonconstSphereBelow Hl.p Hl.u a)
    (hEn : Tendsto (fun ν ↦ (y ν).energy) atTop
      (𝓝 (∑ i, ((∫ z in univ ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (ℓ (lev i).1 (lev i).2)) (v (lev i).1 (lev i).2) z) +
        ∑ z ∈ Z (lev i).1 (lev i).2 ∪ P i, ∑ X,
          ω.energy (σ.J ((ℓ (lev i).1 (lev i).2).curve z.1)) OnePoint.almostComplexStructure
            (complexCurveOrientation ℂ (OnePoint ℂ)) (U i z X))))) :
    ∃ (B : BubblingLimit σ γx γy β)
      (h : B.ChainLimit e E₀ (fun ν ↦ y (χ₂ ν)) (fun ν ↦ hL (χ₂ ν)) (fun r i ν ↦ c r i (χ₂ ν))),
      ∀ i, B.flowLine i = ℓ (h.lev i).1 (h.lev i).2 := by
  -- A root component attached at no point of `B` has its lifted point in neither `Z` nor `P`.
  have hZ a (hmem : (Hl.s₀ a, Hl.t₀ a) ∉ (Z (lev (Hl.i a)).1 (lev (Hl.i a)).2 ∪ P (Hl.i a)).image
      fun z ↦ (z.1, (z.2 : AddCircle (1 : ℝ)))) :
      (Hl.s₀ a, (AddCircle.equivIco 1 0 (Hl.t₀ a) : ℝ)) ∉ Z (lev (Hl.i a)).1 (lev (Hl.i a)).2 ∧
        (Hl.s₀ a, (AddCircle.equivIco 1 0 (Hl.t₀ a) : ℝ)) ∉ P (Hl.i a) :=
    Finset.notMem_union.1 fun h ↦
      hmem (Finset.mem_image.2 ⟨_, h, Prod.ext rfl AddCircle.coe_equivIco⟩)
  refine ⟨BubblingLimit.ofLevels hN lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend
    hv₀ hv₁ Z P hZP R U hU hβ hne,
    { lev, δ, P, δS, δ_pos := hδ, δS_pos := hδS, subset_univ_prod_Ico := hZP, Z_eq := fun _ ↦ rfl
      disjoint_Z_P := hPZ
      Z := fun i ↦ Z (lev i).1 (lev i).2
      m := fun i ↦ m (lev i).1 (lev i).2
      isCylinderLevelLimit := fun i ↦ (hcyl i).comp_tendsto hχ₂.tendsto_atTop
      energyOn_lt := fun ε hε ↦
        let ⟨R, ν₀, h⟩ := hlost ε hε
        ⟨R, ν₀, fun ν hν ↦ h _ (hν.trans (hχ₂.id_le ν))⟩
      spheres := Hl.compStrictMono hχ₂
      T := fun i z ↦ (TF i z).compStrictMono hχ₂ (IsConvergentRoot.comp_strictMono hχ₂)
      isBubblingTree_T := fun i z ↦
        ((TF i z).isBubblingTree_compStrictMono_iff hχ₂ (IsConvergentRoot.comp_strictMono hχ₂)).2
          (hTF i z)
      isLevelOrNeckLimit_T := hplace
      tendsto_sphere_root_T := hnroot
      tendsto_sphere_of_parent_eq_some_T := hnpar
      hasSameSpheres_of_mem_Z := by
        rintro ⟨i, q, _⟩ z hz rfl
        exact BubblingLimit.hasSameSpheres_sphere_ofLevels (Finset.mem_union_left _ hz)
          (hQZ i ⟨z, hz⟩)
      hasSameSpheres_of_mem_P := by
        rintro ⟨i, q, _⟩ z hz rfl
        exact BubblingLimit.hasSameSpheres_sphere_ofLevels (Finset.mem_union_right _ hz)
          (hQP i z hz)
      -- The sources of the levels of `R i z`, carried to the tree of the limit along the
      -- equivalence of `exists_equiv_isFullSubtreeEmbedding_ofLevels_image`, read along `χ₂`.
      isLevelSourceOfMem_of_mem_Z := by
        rintro ⟨i, q, _⟩ z hz rfl
        obtain ⟨ε, hε, -⟩ := BubblingLimit.exists_equiv_isFullSubtreeEmbedding_ofLevels_image
          (Finset.mem_union_left _ hz)
        exact ((hLZ i ⟨z, hz⟩).map_isFullSubtreeEmbedding hε ε.symm.surjective).compStrictMono
          hχ₂ _
      isLevelSourceOfNotMem_of_mem_P := by
        rintro ⟨i, q, _⟩ z hz rfl
        obtain ⟨ε, hε, -⟩ := BubblingLimit.exists_equiv_isFullSubtreeEmbedding_ofLevels_image
          (Finset.mem_union_right _ hz)
        -- The map of the level is `v (lev i).1 (lev i).2` by `BubblingLimit.cylinderMap_ofLevels`,
        -- which is `rfl`; it cannot be rewritten, since `lev` there is typed by the number of
        -- levels of the limit.
        exact ((hLP i z hz).map_isFullSubtreeEmbedding hε ε.symm.surjective).compStrictMono hχ₂
      sum_totalEnergy_eq_zero := fun a ha hmem ↦ by
        simp only [BubblingLimit.k_ofLevels, SphereComponentLimits.compStrictMono_p,
          SphereComponentLimits.compStrictMono_η, SphereComponentLimits.compStrictMono_f,
          SphereComponentLimits.compStrictMono_g, SphereComponentLimits.compStrictMono_L,
          SphereBubbleTreeLimit.compStrictMono_totalEnergy]
        exact hEroot a ha (hZ a hmem).1 (hZ a hmem).2
      exists_u_eq_const := fun a ha hmem ↦
        not_hasNonconstSphereBelow_iff.1 (hQroot a ha (hZ a hmem).1 (hZ a hmem).2)
      tendsto_energy := by
        rw [BubblingLimit.energy_toTrajectory_ofLevels]; exact hEn.comp hχ₂.tendsto_atTop },
    fun _ ↦ rfl⟩

omit [T2Space M] in
/-- The trees of the sphere components of `exists_strictMono_bubblingLimit_tendsto_energy`: the
theorem `exists_pos_forall_nonempty_sphereComponentTrees`, for levels `j : Fin N` of `y` whose
shifted cylinders converge off bubbling points (`IsCylinderLevelLimit`) with masses at least
`δ > 0` at the bubbling points. -/
private theorem exists_pos_forall_nonempty_sphereComponentTrees_of_isCylinderLevelLimit
    (hω : ω.IsClosed) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δS > 0, ∀ ⦃E₀ δ : ℝ⦄ (y : ℕ → Trajectory σ γx γy β), (∀ ν, (y ν).IsStable) →
      (∀ ν, (y ν).energy ≤ E₀) → ∀ ⦃N : ℕ⦄ (cyl : ∀ ν, Fin N → Fin ((y ν).domain.length + 1))
      (τ : ℕ → Fin N → ℝ), (∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀,
        (y ν).energyOn (fun j ↦ {s | ∀ l, cyl ν l = j → R < |s - τ ν l|}) < ε) →
      ∀ ⦃ℓ : Fin N → SimplexFlowLine n⦄ ⦃Z : Fin N → Finset (ℝ × ℝ)⦄ ⦃v : Fin N → ℝ × ℝ → M⦄
        ⦃m : Fin N → ℝ × ℝ → ℝ⦄, 0 < δ →
      (∀ j, IsCylinderLevelLimit e δ E₀ y (fun ν ↦ cyl ν j) (fun ν ↦ τ ν j) (ℓ j) (Z j) (v j)
        (m j)) →
      ∀ ⦃θ : orderPolytope (Fin n) → ℝ⦄, (∀ b, 0 < θ b) → ∀ ⦃θ' : Fin N → ℝ⦄, (∀ j, 0 < θ' j) →
      Nonempty (SphereComponentTrees e δS y cyl τ ℓ Z v m θ θ') := by
  obtain ⟨δS, hδS, HS⟩ := exists_pos_forall_nonempty_sphereComponentTrees σ hω he he_inj
  exact ⟨δS, hδS, fun E₀ δ y hy hE N cyl τ hlost ℓ Z v m hδ hcyl θ hθ θ' hθ' ↦
    HS y hy hE cyl τ hlost (fun j ↦ (hcyl j).tendsto_flowLine)
      (fun j ↦ (hcyl j).subset_univ_prod_Ico) (fun j ↦ (hcyl j).periodic)
      (fun j ↦ (hcyl j).integrableOn) (fun j ↦ (hcyl j).tendsto_setIntegral_ball)
      (fun j z hz ↦ hδ.trans_le ((hcyl j).le_mass z hz))
      (fun j ↦ (hcyl j).tendstoLocallyC1On.tendstoLocallyUniformlyOn_comp) hθ hθ'⟩

omit [NormedSpace ℝ F] in
open Classical in
/-- The energy limit of `exists_strictMono_bubblingLimit_tendsto_energy`: the theorem
`tendsto_energy_of_chain_of_bubbleLevelTree`, read on the limits `hcyl` of the shifted cylinders
of the levels and on the limits of the sphere components that `H` holds, whose total energies
are the energies of the trees. -/
private theorem tendsto_energy_of_sphereComponentTrees (hω : ω.IsClosed) {δ E₀ δS : ℝ}
    {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {cyl : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
    {τ : ℕ → Fin N → ℝ} {ℓ : Fin N → SimplexFlowLine n} {Z : Fin N → Finset (ℝ × ℝ)}
    {v : Fin N → ℝ × ℝ → M} {m : Fin N → ℝ × ℝ → ℝ}
    (hcyl : ∀ j, IsCylinderLevelLimit e δ E₀ y (fun ν ↦ cyl ν j) (fun ν ↦ τ ν j) (ℓ j) (Z j)
      (v j) (m j))
    (hlost : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀,
      (y ν).energyOn (fun i ↦ {s | ∀ l, cyl ν l = i → R < |s - τ ν l|}) < ε)
    (hsep : ∀ j l, j ≠ l → ∀ R, ∀ᶠ ν in atTop, cyl ν j = cyl ν l → R < |τ ν j - τ ν l|)
    {θ : orderPolytope (Fin n) → ℝ} {θ' : Fin N → ℝ}
    (H : SphereComponentTrees e δS y cyl τ ℓ Z v m θ θ')
    (R : Fin N → ℝ × ℝ → BubbleLevelTree 0) (U : ∀ j z, (R j z).ι → OnePoint ℂ → M)
    (P : Fin N → Finset (ℝ × ℝ))
    (hRZ : ∀ j, ∀ z ∈ Z j, ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
        OnePoint.almostComplexStructure (complexCurveOrientation ℂ (OnePoint ℂ)) (U j z X) =
      m j z + ∑ a ∈ rootComponentsAt H.toLimits.p H.toLimits.i H.toLimits.s₀ H.toLimits.t₀ j z,
        ∑ d with IsAncestor H.toLimits.p a d, (H.toLimits.L d).totalEnergy)
    (hP : ∀ j, ∀ z ∈ P j, z ∈ univ ×ˢ Ico 0 1 ∧ z ∉ Z j ∧ ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
        OnePoint.almostComplexStructure (complexCurveOrientation ℂ (OnePoint ℂ)) (U j z X) =
      ∑ a ∈ rootComponentsAt H.toLimits.p H.toLimits.i H.toLimits.s₀ H.toLimits.t₀ j z,
        ∑ d with IsAncestor H.toLimits.p a d, (H.toLimits.L d).totalEnergy)
    (hroot : ∀ a, H.toLimits.p a = none →
      (H.toLimits.s₀ a, (AddCircle.equivIco 1 0 (H.toLimits.t₀ a) : ℝ)) ∉ Z (H.toLimits.i a) →
      (H.toLimits.s₀ a, (AddCircle.equivIco 1 0 (H.toLimits.t₀ a) : ℝ)) ∉ P (H.toLimits.i a) →
      ∑ d with IsAncestor H.toLimits.p a d, (H.toLimits.L d).totalEnergy = 0) :
    Tendsto (fun ν ↦ (y (H.ψ ν)).energy) atTop
      (𝓝 (∑ j, ((∫ y in univ ×ˢ Icc 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ j)) (v j) y) +
        ∑ z ∈ Z j ∪ P j, ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
          OnePoint.almostComplexStructure (complexCurveOrientation ℂ (OnePoint ℂ))
            (U j z X)))) :=
  tendsto_energy_of_chain_of_bubbleLevelTree hω y cyl τ hlost hsep
    (fun j ↦ (hcyl j).subset_univ_prod_Ico) (fun j ↦ (hcyl j).periodic)
    (fun j ↦ (hcyl j).integrableOn) (fun j ↦ (hcyl j).tendsto_setIntegral_ball)
    (fun j ↦ (hcyl j).tendstoLocallyUniformlyOn) H.strictMono H.toLimits.f H.toLimits.parent_eq
    H.toLimits.i H.toLimits.s₀ H.toLimits.t₀ _ H.toLimits.tendsto_sum R U P hRZ hP hroot

/-- The steps of `exists_strictMono_bubblingLimit_tendsto_energy` after the first two, for the
sequence `y` along which the first step makes the shifted cylinders of the levels converge, and
for the smooth limits `v` that the second step gives (`hcyl`). The levels are numbered by `lev`,
as in the first step, and the hypotheses of the main theorem are read on `y`. Then there are a
strictly monotone `ψ` and a bubbling limit `B` with data
`h : B.ChainLimit e E₀ (fun ν ↦ y (ψ ν)) (fun ν ↦ hL (ψ ν)) (fun r i ν ↦ c r i (ψ ν))`, whose
level `i` has the flow line `ℓ (h.lev i)`. -/
private theorem exists_strictMono_chainLimit_of_isCylinderLevelLimit (hω : ω.IsClosed)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {E₀ : ℝ}
    (y : ℕ → Trajectory σ γx γy β) (hy : ∀ ν, (y ν).IsStable) (hE : ∀ ν, (y ν).energy ≤ E₀)
    {L : ℕ} (hL : ∀ ν, (y ν).domain.length = L) {K : Fin (L + 1) → ℕ}
    (c : ∀ r, Fin (K r + 1) → ℕ → ℝ)
    (o : ∀ r, Fin (K r + 2) →
      Σ w : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH w t)) 1)
    (g : Fin (L + 2) →
      Σ w : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH w t)) 1)
    (ho₀ : ∀ r, o r 0 = g r.castSucc) (ho₁ : ∀ r, o r (Fin.last _) = g r.succ)
    (hg₀ : g 0 = ⟨Fin.last n, γy⟩) (hg₁ : g (Fin.last _) = ⟨0, γx⟩)
    (hchain : ∀ r, IsLevelChain e
      (fun ν ↦ (y ν).cylinderMap (Fin.cast (congrArg (· + 1) (hL ν).symm) r)) (c r)
      (fun j ↦ periodicSolutionLoop (o r j).2))
    (ℓ : ∀ r, Fin (K r + 1) → SimplexFlowLine n)
    (hstart : ∀ r j, (o r j.castSucc).1 = (ℓ r j).startVertex)
    (hend : ∀ r j, (o r j.succ).1 = (ℓ r j).endVertex)
    (hħ : ∀ r i, ∃ S : Set (ℝ × ℝ), IsCompact S ∧ ∃ ħ > 0, ∀ᶠ ν in atTop,
      ħ ≤ ∫ w in S, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ σ.flowLineHamiltonian
          ((y ν).flowLine (Fin.cast (congrArg (· + 1) (hL ν).symm) r)) (c r i ν + w.1, w.2))
        (fun w ↦ (y ν).cylinderMap (Fin.cast (congrArg (· + 1) (hL ν).symm) r)
          (c r i ν + w.1, w.2)) w)
    {N : ℕ} (hN : N + 1 = ∑ r, (K r + 1)) (lev : Fin (N + 1) ≃ Σ r, Fin (K r + 1))
    (hlev : ∀ i, finSigmaFinEquiv (lev i) = i.cast hN)
    (hlost : ∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀, (y ν).energyOn (fun q ↦ {s | ∀ l,
      Fin.cast (congrArg (· + 1) (hL ν).symm) (lev l).1 = q →
        R < |s - c (lev l).1 (lev l).2 ν|}) < ε)
    {δ : ℝ} (hδ : 0 < δ) (Z : ∀ r, Fin (K r + 1) → Finset (ℝ × ℝ))
    (v : ∀ r, Fin (K r + 1) → ℝ × ℝ → M) (m : ∀ r, Fin (K r + 1) → ℝ × ℝ → ℝ)
    (hvper : ∀ r j s t, v r j (s, t + 1) = v r j (s, t))
    (hv : ∀ r j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (v r j))
    (hfloer : ∀ r j z, ω.floerOperator
      (fun z x ↦ (σ.J ((ℓ r j).curve z.1)).toEndomorphism x) (fun _ _ ↦ 0)
      (σ.flowLineHamiltonian (ℓ r j)) (v r j) z = 0)
    (hcyl : ∀ r i, IsCylinderLevelLimit e δ E₀ y
      (fun ν ↦ Fin.cast (congrArg (· + 1) (hL ν).symm) r) (c r i) (ℓ r i) (Z r i) (v r i)
      (m r i)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (B : BubblingLimit σ γx γy β)
      (h : B.ChainLimit e E₀ (fun ν ↦ y (ψ ν)) (fun ν ↦ hL (ψ ν)) (fun r i ν ↦ c r i (ψ ν))),
      ∀ i, B.flowLine i = ℓ (h.lev i).1 (h.lev i).2 := by
  have hconv := fun r j ↦ (hcyl r j).tendstoLocallyC1On.tendstoLocallyUniformlyOn_comp
  have hcylF := fun j : Fin (N + 1) ↦ hcyl (lev j).1 (lev j).2
  -- The thresholds for the places of the root components, and those of the class identity.
  obtain ⟨η₂, hη₂, Hplace⟩ :=
    exists_pos_forall_exists_strictMono_forall_isLevelOrNeckLimit he he_inj
      (τ := fun ν j ↦ c (lev j).1 (lev j).2 ν) hcylF
  obtain ⟨η₁, hη₁, δ₀, hδ₀, HC⟩ :=
    exists_pos_forall_sphereComponentTrees_val_vsub_chain_eq_neg_sum_sphericalClass he he_inj hL
      (ℓ := ℓ) (Z := Z) (v := v) (m := m) (fun r j ↦ (hcyl r j).subset_univ_prod_Ico) hvper
      (fun r j ↦ (hcyl r j).integrableOn) (fun r j ↦ (hcyl r j).tendsto_setIntegral_ball)
      (fun r j ↦ (hv r j).continuous) hconv hchain ho₀ ho₁ hg₀ hg₁ lev
  -- The thresholds for the convergence in the necks of the trees at the bubbling points.
  choose η₃ hη₃ Hneck using fun j ↦
    exists_pos_forall_tendsto_nhdsNE_and_tendsto_sphere_cylinderMap he he_inj
      (hcylF j).subset_univ_prod_Ico (hcylF j).periodic (hcylF j).integrableOn
      (hcylF j).tendsto_setIntegral_ball (hcylF j).tendstoLocallyC1On.tendsto_apply
  -- The trees of the sphere components with these thresholds.
  obtain ⟨δS, hδS, HS⟩ :=
    exists_pos_forall_nonempty_sphereComponentTrees_of_isCylinderLevelLimit hω he he_inj
  obtain ⟨H⟩ := HS y hy hE _ _ hlost hδ hcylF hδ₀ (θ' := fun j ↦ min η₁ (min (η₂ j) (η₃ j)))
    fun j ↦ lt_min hη₁ (lt_min (hη₂ j) (hη₃ j))
  -- The points and trees of the levels, with the source of each level of the trees.
  obtain ⟨TF, P, R, U, hTF, hZP, hRZ, hRP, hEZ, hEP, hEroot, hQZ, hQP, hQroot, hLZ, hLP⟩ :=
    exists_bubbleTreeSpheres_finset_bubbleLevelTree_of_forall_mem (x := y) (ψ := H.ψ)
      (c := fun ν j ↦ Fin.cast (congrArg (· + 1) (hL ν).symm) (lev j).1)
      (τ := fun ν j ↦ c (lev j).1 (lev j).2 ν) (ℓ := fun j ↦ ℓ (lev j).1 (lev j).2)
      (Z := fun j ↦ Z (lev j).1 (lev j).2) (v := fun j ↦ v (lev j).1 (lev j).2)
      (m := fun j ↦ m (lev j).1 (lev j).2) (D := fun d ↦ (H.toLimits.L d).totalEnergy)
      (fun j ↦ (hcylF j).subset_univ_prod_Ico) H.exists_of_mem H.of_notMem
  -- The class identity.
  have hU : ∀ j, ∀ z ∈ Z (lev j).1 (lev j).2 ∪ P j, (R j z).IsStablePseudoholomorphic
      (σ.J ((ℓ (lev j).1 (lev j).2).curve z.1)) (U j z) (v (lev j).1 (lev j).2 z) := fun j z hz ↦
    (Finset.mem_union.1 hz).elim (fun h ↦ tendsto_nhds_unique (hTF j ⟨z, h⟩).tendsto
      (((hv _ _).continuous.tendsto z).mono_left nhdsWithin_le_nhds) ▸ hRZ j ⟨z, h⟩)
      (hRP j z)
  have hβ := HC (fun j ↦ min_le_left _ _) H TF P R U
    (fun j z hz X ↦ ((hU j z hz).contMDiff X).continuous) hTF hQZ
    (fun j z hz ↦ ⟨(hEP j z hz).1, (hEP j z hz).2.1⟩) hQP hQroot
  -- The places of the root components at the bubbling points, along one further subsequence.
  obtain ⟨χ₂, hχ₂, hplace⟩ :=
    Hplace H.strictMono H.toLimits
      (fun j ↦ (H.η'_lt j).trans_le ((min_le_right _ _).trans (min_le_left _ _))) TF hTF
  -- The trees at the bubbling points, read along `χ₂`, are balanced for gaps below the thresholds
  -- of the necks, so the shifted cylinders converge in their necks.
  have hneck (j : Fin (N + 1)) (z : Z (lev j).1 (lev j).2) :=
    Hneck j ((H.η'_lt j).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      (H.strictMono.comp hχ₂) z.property
      ((TF j z).compStrictMono hχ₂ (IsConvergentRoot.comp_strictMono hχ₂))
      (((TF j z).isBubblingTree_compStrictMono_iff hχ₂
        (IsConvergentRoot.comp_strictMono hχ₂)).2 (hTF j z)).isBalanced
  -- The bubbling limit, and what it is the limit of, along `χ₂`.
  obtain ⟨B, h, hB⟩ := exists_chainLimit_comp_strictMono (y := fun ν ↦ y (H.ψ ν))
    (hL := fun ν ↦ hL (H.ψ ν)) (c := fun r i ν ↦ c r i (H.ψ ν)) (E₀ := E₀)
    hN lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend
    (fun r j t ↦ (hchain r).tendsto_atBot_prod_nhds_toLoop he.continuous he_inj (hconv r) j t)
    (fun r j t ↦ (hchain r).tendsto_atTop_prod_nhds_toLoop he.continuous he_inj (hconv r) j t)
    Z P hZP (fun i ↦ Finset.disjoint_right.2 fun _ hz ↦ (hEP i _ hz).2.1) R U hU hβ
    -- The levels whose limits do not depend on `s` have bubbling points.
    (fun i _ hvc ↦ let ⟨_, hS', _, hħ0, hev⟩ := hħ (lev i).1 (lev i).2
      ((hcylF i).nonempty_of_forall_apply_eq hS' hħ0 hev hvc).mono Finset.subset_union_left)
    hδ (fun i ↦ (hcylF i).comp_tendsto H.strictMono.tendsto_atTop)
    (fun ε hε ↦ let ⟨R, ν₀, h⟩ := hlost ε hε
      ⟨R, ν₀, fun ν hν ↦ h _ (hν.trans (H.strictMono.id_le ν))⟩)
    hδS H.toLimits TF hTF hχ₂ hplace (fun j z ↦ (hneck j z).2.1) (fun j z ↦ (hneck j z).2.2)
    hQZ hQP hLZ hLP hEroot hQroot
    (tendsto_energy_of_sphereComponentTrees hω hcylF hlost
      (eventually_lt_abs_sub_of_cast_eq hL hchain lev) H R U P hEZ hEP hEroot)
  exact ⟨fun ν ↦ H.ψ (χ₂ ν), H.strictMono.comp hχ₂, B, h, hB⟩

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
(`ChainLimit.hasSameSpheres_of_mem_Z`, `ChainLimit.hasSameSpheres_of_mem_P`), every level of
the trees of `B` comes from these trees or from points of the sequence
(`ChainLimit.isLevelSourceOfMem_of_mem_Z`, `ChainLimit.isLevelSourceOfNotMem_of_mem_P`), the root
components attached at a bubbling point have their places in the tree there
(`ChainLimit.isLevelOrNeckLimit_T`), the shifted cylinders converge in the necks of the trees at
the bubbling points (`ChainLimit.tendsto_sphere_root_T`,
`ChainLimit.tendsto_sphere_of_parent_eq_some_T`), and the energies of `x (ψ ν)` tend to the
energy of the trajectory of `B`. -/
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
  -- 1. The levels, numbered by one index, and their limits along one subsequence `ψ₁`.
  obtain ⟨N, hN, lev, ψ₁, δ, Z, v, m, hlev, hψ₁, hδ, hlostF, hcyl⟩ :=
    exists_strictMono_isCylinderLevelLimit hω he he_inj x hE hL c ℓ hℓ hlost
  -- 2. The limit cylinders have limits at all points, so they can be made smooth.
  choose v' _ hv'per hv'smooth hv'floer _ hcyl' using
    fun r i ↦ (hcyl r i).exists_eqOn_contMDiff_floerOperator_eq_zero he he_inj
  -- The other steps, along `ψ₁`.
  obtain ⟨ψ, hψ, B, h, hB⟩ := exists_strictMono_chainLimit_of_isCylinderLevelLimit hω he he_inj
    (fun ν ↦ x (ψ₁ ν)) (fun ν ↦ hx _) (fun ν ↦ hE _) (fun ν ↦ hL (ψ₁ ν))
    (fun r i ν ↦ c r i (ψ₁ ν)) o g ho₀ ho₁ hg₀ hg₁
    (fun r ↦ (hchain r).comp_tendsto hψ₁.tendsto_atTop) ℓ hstart hend
    (fun r i ↦ let ⟨S, hS, ħ, hħ0, hev⟩ := hħ r i
      ⟨S, hS, ħ, hħ0, hψ₁.tendsto_atTop.eventually hev⟩)
    hN lev hlev hlostF hδ Z v' m hv'per hv'smooth hv'floer hcyl'
  exact ⟨fun ν ↦ ψ₁ (ψ ν), hψ₁.comp hψ, B, h, hB⟩

end SymplecticGeometry.Floer.Trajectory

end
