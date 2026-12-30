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
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderLevelSmooth
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelLimits
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelPointTrees
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.LevelStable
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.RootComponentLevel
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentTrees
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
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit`); and the energy of the trajectory
of `B` is the limit of the energies. The conclusion is stated through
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
   `exists_pos_forall_exists_strictMono_level_of_parent_eq_none` for the levels too;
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
   and read along `χ₂` (`BubbleLevelTree.IsConstRescaledLevel.reindex`), as
   `exists_pos_forall_nonempty_sphereComponentTrees` reads it along its own subsequence.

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
`y (χ k)` on the level `j` whose lifted shifted points of attachment tend to `z`, as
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
      ∀ ⦃Y : κ → ℕ → ℝ × ℝ⦄, (∀ l k, OnePoint.cylinderCoord
        ((y (χ k)).domain.attachmentPoint (a l k)) =
          (τ (χ k) j + (Y l k).1, ((Y l k).2 : AddCircle (1 : ℝ)))) →
      (∀ l, Tendsto (Y l) atTop (𝓝 z.val)) →
      ∀ ⦃q : κ → M⦄, (∀ l, Tendsto (fun k ↦ (y (χ k)).sphereMap (a l k).property
        (flagPoint (y (χ k)).domain.data ((y (χ k)).domain.parentDart (a l k))).2) atTop
          (𝓝 (q l))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ l,
        ((TF j z).compStrictMono hχ (IsConvergentRoot.comp_strictMono hχ)).IsLevelOrNeckLimit
          (TF j z).toBubbleLevelTree (TF j z).sphere id φ (Y l) (q l)) :
    ∃ χ₂ : ℕ → ℕ, ∃ hχ₂ : StrictMono χ₂, ∀ j (z : Zs j) (a : Fin Hl.k), Hl.p a = none →
      Hl.i a = j → ∀ Y : ℕ → ℝ × ℝ, (∀ ν, OnePoint.cylinderCoord
        ((y (χ₂ ν)).domain.attachmentPoint (Hl.f (χ₂ ν) a)) =
          (τ (χ₂ ν) j + (Y ν).1, ((Y ν).2 : AddCircle (1 : ℝ)))) → Tendsto Y atTop (𝓝 z.val) →
      ((TF j z).compStrictMono hχ₂ (IsConvergentRoot.comp_strictMono hχ₂)).IsLevelOrNeckLimit
        (TF j z).toBubbleLevelTree (TF j z).sphere id id Y ((Hl.L a).w₀ ∞) := by
  -- The shifted points of attachment of the root components at `z`, lifted to the plane.
  have hlift : ∀ j (z : Zs j) (a : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.val.1 ∧
      Hl.t₀ a = z.val.2}), ∃ Y : ℕ → ℝ × ℝ, (∀ ν, OnePoint.cylinderCoord
        ((y ν).domain.attachmentPoint (Hl.f ν a.val)) =
          (τ ν j + (Y ν).1, ((Y ν).2 : AddCircle (1 : ℝ)))) ∧ Tendsto Y atTop (𝓝 z.val) := by
    rintro j z ⟨a, -, rfl, hs, ht⟩
    exact Hl.exists_lift_attachmentPoint a hs ht
  choose Y hY hYz using hlift
  have hP (z : ℝ × ℝ) {χ : ℕ → ℕ} (hχ : StrictMono χ) :=
    IsConvergentRoot.comp_strictMono (c₀ := z) hχ
  -- One subsequence for all the bubbling points: the places persist along subsequences.
  obtain ⟨χ₂, hχ₂, hC⟩ := TauCeti.extraction_forall_of_finite (ι := Σ j, Zs j)
    (P := fun jz χ ↦ ∀ a, (TF jz.1 jz.2).IsLevelOrNeckLimit (TF jz.1 jz.2).toBubbleLevelTree
      (TF jz.1 jz.2).sphere id χ (Y jz.1 jz.2 a) ((Hl.L a.val).w₀ ∞))
    (fun ⟨j, z⟩ χ hχ ↦ by
      obtain ⟨φ, hφ, hpl⟩ := hroot j z hχ
        (κ := {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.val.1 ∧ Hl.t₀ a = z.val.2})
        (a := fun a k ↦ Hl.f (χ k) a.val)
        (fun a k ↦ (Hl.parent_eq (χ k) a.val).trans (by rw [a.property.1, Option.map_none]))
        (fun a k ↦ (Hl.attachedIndex_eq (χ k) a.val).trans (by rw [a.property.2.1]))
        (Y := fun a ↦ Y j z a ∘ χ) (fun a k ↦ hY j z a (χ k))
        (fun a ↦ (hYz j z a).comp hχ.tendsto_atTop) (q := fun a ↦ (Hl.L a.val).w₀ ∞)
        fun a ↦ ((Hl.tendsto_sphereMap a.val).comp hχ.tendsto_atTop).congr fun k ↦ by
          rw [Function.comp_apply, Hl.g_apply_infty]
      exact ⟨φ, hφ, fun a ↦ (SmoothTwoForm.BubbleTreeLevels.isLevelOrNeckLimit_compStrictMono_iff
        hχ (hP z.val hχ)).1 (hpl a)⟩)
    fun _ _ _ hχ' h a ↦ (h a).comp hχ'.tendsto_atTop
  refine ⟨χ₂, hχ₂, fun j z a ha hai Y' hY' hY'z ↦ ?_⟩
  subst hai
  -- The component is attached at `z`, since `Y'` tends to `z`.
  have hs : Hl.s₀ a = z.val.1 := by
    refine tendsto_nhds_unique ((Hl.tendsto_attachmentPoint_fst a).comp hχ₂.tendsto_atTop) ?_
    refine ((continuous_fst.tendsto _).comp hY'z).congr fun ν ↦ ?_
    simp [hY' ν]
  have ht : Hl.t₀ a = z.val.2 := by
    refine tendsto_nhds_unique ((Hl.tendsto_attachmentPoint_snd a).comp hχ₂.tendsto_atTop) ?_
    refine (((AddCircle.continuous_mk' 1).tendsto _).comp
      ((continuous_snd.tendsto _).comp hY'z)).congr fun ν ↦ ?_
    simp [hY' ν]
  set a' : {b // Hl.p b = none ∧ Hl.i b = Hl.i a ∧ Hl.s₀ b = z.val.1 ∧ Hl.t₀ b = z.val.2} :=
    ⟨a, ha, rfl, hs, ht⟩
  -- `Y'` and the lift chosen above eventually agree.
  have hpair (ν : ℕ) := (hY _ z a' (χ₂ ν)).symm.trans (hY' ν)
  refine ((SmoothTwoForm.BubbleTreeLevels.isLevelOrNeckLimit_compStrictMono_iff (φ := id) hχ₂
    (hP z.val hχ₂)).2 (hC ⟨_, z⟩ a')).congr tendsto_id ?_
  filter_upwards [AddCircle.eventuallyEq_of_coe_eq_of_tendsto
    (Eventually.of_forall fun ν ↦ congrArg Prod.snd (hpair ν))
    ((continuous_snd.tendsto _).comp ((hYz _ z a').comp hχ₂.tendsto_atTop))
    ((continuous_snd.tendsto _).comp hY'z)] with ν hν
  exact Prod.ext (add_left_cancel (congrArg Prod.fst (hpair ν))) hν

omit [I.Boundaryless] [CompactSpace M] [T2Space M] [NormedSpace ℝ F] in
/-- The step of `exists_strictMono_bubblingLimit_tendsto_energy` that gives the field
`BubblingLimit.ChainLimit.exists_levelSource_of_mem_Z`. Let `R` be a tree with spheres `U` at a
point `z` of the level `j`, every level of which is a level of the tree `T` of the shifted
cylinders at `z`, a level of a tree `Hl.S d` of a descendant `d` of a root component `a`
attached at `z`, or a constant level of a tree of rescaled differences whose points come from
`T` or from the merged tree of such an `a`, as `SphereComponentTrees.exists_of_mem` says. Let
`ε` match the levels of a tree `R'` with spheres `U'` with those of `R`, so that `ε.symm` is a
full subtree embedding. Then the same holds of `R'`, along a strictly increasing `χ`: for the
trajectories, the limits of the sphere components and the tree `T` read along `χ`. -/
private theorem exists_levelSource_compStrictMono_of_equiv
    {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {cyl : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
    {τ : ℕ → Fin N → ℝ} {δS : ℝ} (Hl : SphereComponentLimits e δS y cyl τ) {j : Fin N}
    {z : ℝ × ℝ} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
    {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ}
    {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ} (T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀
      w₀ m)
    {R R' : BubbleLevelTree 0} {U : R.ι → OnePoint ℂ → M} {U' : R'.ι → OnePoint ℂ → M}
    (ε : R'.ι ≃ R.ι) (hε : R'.IsFullSubtreeEmbedding U' R U ε.symm.toEmbedding) {χ : ℕ → ℕ}
    (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    (h : ∃ Y : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2} → ℕ → ℝ × ℝ,
        (∀ a, Tendsto (Y a) atTop (𝓝 z) ∧ ∀ ν, OnePoint.cylinderCoord
          ((y ν).domain.attachmentPoint (Hl.f ν a)) =
            (τ ν j + (Y a ν).1, ((Y a ν).2 : AddCircle (1 : ℝ)))) ∧
      ∃ ιT : T.ι ↪ R.ι, (∀ c, U (ιT c) = T.sphere c) ∧
      ∃ (E : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2} →
          ∀ d, Set (Hl.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
        (∀ a d, IsAncestor Hl.p a.val d → ∀ c, U (ιE a d c) = Hl.u d c) ∧
      ∀ X, (∃ c, ιT c = X) ∨
        (∃ (a : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2})
          (d : Fin Hl.k), IsAncestor Hl.p a.val d ∧ ∃ c, ιE a d c = X) ∨
        R.IsConstRescaledLevel U id (Sum.elim (T.IsLevelOrNeckPoint Y)
          fun s : Σ _ : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2},
              Σ d, Option (Hl.S d).ι ↦
            IsMergedTreePoint y Hl.p (fun ν ↦ Hl.f ν) Hl.g Hl.L Hl.S Hl.u s.1.val s.2) X) :
    ∃ Y : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2} → ℕ → ℝ × ℝ,
        (∀ a, Tendsto (Y a) atTop (𝓝 z) ∧ ∀ ν, OnePoint.cylinderCoord
          ((y (χ ν)).domain.attachmentPoint (Hl.f (χ ν) a)) =
            (τ (χ ν) j + (Y a ν).1, ((Y a ν).2 : AddCircle (1 : ℝ)))) ∧
      ∃ ιT : T.ι ↪ R'.ι, (∀ c, U' (ιT c) = T.sphere c) ∧
      ∃ (E : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2} →
          ∀ d, Set (Hl.S d).ι) (ιE : ∀ a d, E a d ↪ R'.ι),
        (∀ a d, IsAncestor Hl.p a.val d → ∀ c, U' (ιE a d c) = Hl.u d c) ∧
      ∀ X, (∃ c, ιT c = X) ∨
        (∃ (a : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2})
          (d : Fin Hl.k), IsAncestor Hl.p a.val d ∧ ∃ c, ιE a d c = X) ∨
        R'.IsConstRescaledLevel U' id (Sum.elim ((T.compStrictMono hχ hP).IsLevelOrNeckPoint Y)
          fun s : Σ _ : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2},
              Σ d, Option (Hl.S d).ι ↦
            IsMergedTreePoint (fun ν ↦ y (χ ν)) Hl.p (fun ν ↦ Hl.f (χ ν)) (fun ν ↦ Hl.g (χ ν))
              (fun a ↦ (Hl.L a).compStrictMono hχ) Hl.S Hl.u s.1.val s.2) X := by
  obtain ⟨Y, hY, ιT, hιT, E, ιE, hιE, hX⟩ := h
  refine ⟨fun a ν ↦ Y a (χ ν), fun a ↦ ⟨(hY a).1.comp hχ.tendsto_atTop, fun ν ↦ (hY a).2 _⟩,
    ιT.trans ε.symm.toEmbedding, fun c ↦ (hε.sphere_eq _).trans (hιT c), E,
    fun a d ↦ (ιE a d).trans ε.symm.toEmbedding,
    fun a d had c ↦ (hε.sphere_eq _).trans (hιE a d had c), fun X ↦ ?_⟩
  obtain ⟨X, rfl⟩ := ε.symm.surjective X
  rcases hX X with ⟨c, rfl⟩ | ⟨a, d, had, c, rfl⟩ | h
  · exact .inl ⟨c, rfl⟩
  · exact .inr (.inl ⟨a, d, had, c, rfl⟩)
  -- The level holds along `id`, so along `χ`; it is read in the indexing of `χ`
  -- (`BubbleLevelTree.IsConstRescaledLevel.reindex`), with the sources read along `χ`.
  refine .inr (.inr (BubbleLevelTree.IsConstRescaledLevel.map_isLevelMap hε.toIsLevelMap
    ((h.comp_strictMono hχ).reindex (χ := χ) (φ := id) id fun s w hw ↦ ?_)))
  rcases s with s | s
  · exact hw.compStrictMono hχ hP
  · exact hw.compStrictMono hχ

omit [I.Boundaryless] [CompactSpace M] [T2Space M] [NormedSpace ℝ F] in
/-- The step of `exists_strictMono_bubblingLimit_tendsto_energy` that gives the field
`BubblingLimit.ChainLimit.exists_levelSource_of_mem_P`: as
`exists_levelSource_compStrictMono_of_equiv`, at a point `z` of the level `j` that does not
bubble, where the levels of `R` come from the trees `Hl.S d` and from the constant levels of
trees of rescaled differences whose points are the lifts `Y a` or come from the merged trees, as
`SphereComponentTrees.of_notMem` says. -/
private theorem exists_levelSource_compStrictMono_of_equiv_of_notMem
    {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {cyl : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
    {τ : ℕ → Fin N → ℝ} {δS : ℝ} (Hl : SphereComponentLimits e δS y cyl τ) {j : Fin N}
    {z : ℝ × ℝ} {R R' : BubbleLevelTree 0} {U : R.ι → OnePoint ℂ → M}
    {U' : R'.ι → OnePoint ℂ → M} (ε : R'.ι ≃ R.ι)
    (hε : R'.IsFullSubtreeEmbedding U' R U ε.symm.toEmbedding) {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (h : ∃ Y : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2} → ℕ → ℝ × ℝ,
        (∀ a, Tendsto (Y a) atTop (𝓝 z) ∧ ∀ ν, OnePoint.cylinderCoord
          ((y ν).domain.attachmentPoint (Hl.f ν a)) =
            (τ ν j + (Y a ν).1, ((Y a ν).2 : AddCircle (1 : ℝ)))) ∧
      ∃ (E : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2} →
          ∀ d, Set (Hl.S d).ι) (ιE : ∀ a d, E a d ↪ R.ι),
        (∀ a d, IsAncestor Hl.p a.val d → ∀ c, U (ιE a d c) = Hl.u d c) ∧
      ∀ X, (∃ (a : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2})
          (d : Fin Hl.k), IsAncestor Hl.p a.val d ∧ ∃ c, ιE a d c = X) ∨
        R.IsConstRescaledLevel U id (Sum.elim (fun (_ : Unit) w ↦ ∃ a, w = Y a)
          fun s : Σ _ : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2},
              Σ d, Option (Hl.S d).ι ↦
            IsMergedTreePoint y Hl.p (fun ν ↦ Hl.f ν) Hl.g Hl.L Hl.S Hl.u s.1.val s.2) X) :
    ∃ Y : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2} → ℕ → ℝ × ℝ,
        (∀ a, Tendsto (Y a) atTop (𝓝 z) ∧ ∀ ν, OnePoint.cylinderCoord
          ((y (χ ν)).domain.attachmentPoint (Hl.f (χ ν) a)) =
            (τ (χ ν) j + (Y a ν).1, ((Y a ν).2 : AddCircle (1 : ℝ)))) ∧
      ∃ (E : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2} →
          ∀ d, Set (Hl.S d).ι) (ιE : ∀ a d, E a d ↪ R'.ι),
        (∀ a d, IsAncestor Hl.p a.val d → ∀ c, U' (ιE a d c) = Hl.u d c) ∧
      ∀ X, (∃ (a : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2})
          (d : Fin Hl.k), IsAncestor Hl.p a.val d ∧ ∃ c, ιE a d c = X) ∨
        R'.IsConstRescaledLevel U' id (Sum.elim (fun (_ : Unit) w ↦ ∃ a, w = Y a)
          fun s : Σ _ : {a // Hl.p a = none ∧ Hl.i a = j ∧ Hl.s₀ a = z.1 ∧ Hl.t₀ a = z.2},
              Σ d, Option (Hl.S d).ι ↦
            IsMergedTreePoint (fun ν ↦ y (χ ν)) Hl.p (fun ν ↦ Hl.f (χ ν)) (fun ν ↦ Hl.g (χ ν))
              (fun a ↦ (Hl.L a).compStrictMono hχ) Hl.S Hl.u s.1.val s.2) X := by
  obtain ⟨Y, hY, E, ιE, hιE, hX⟩ := h
  refine ⟨fun a ν ↦ Y a (χ ν), fun a ↦ ⟨(hY a).1.comp hχ.tendsto_atTop, fun ν ↦ (hY a).2 _⟩, E,
    fun a d ↦ (ιE a d).trans ε.symm.toEmbedding,
    fun a d had c ↦ (hε.sphere_eq _).trans (hιE a d had c), fun X ↦ ?_⟩
  obtain ⟨X, rfl⟩ := ε.symm.surjective X
  rcases hX X with ⟨a, d, had, c, rfl⟩ | h
  · exact .inl ⟨a, d, had, c, rfl⟩
  -- As in `exists_levelSource_compStrictMono_of_equiv`.
  refine .inr (BubbleLevelTree.IsConstRescaledLevel.map_isLevelMap hε.toIsLevelMap
    ((h.comp_strictMono hχ).reindex (χ := χ) (φ := id) id fun s w hw ↦ ?_))
  rcases s with s | s
  · obtain ⟨a, rfl⟩ := hw
    exact ⟨a, rfl⟩
  · exact hw.compStrictMono hχ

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
(`ChainLimit.exists_levelSource_of_mem_Z`, `ChainLimit.exists_levelSource_of_mem_P`), the root
components attached at a bubbling point have their places in the tree there
(`ChainLimit.isLevelOrNeckLimit_T`), and the energies of `x (ψ ν)` tend to the energy of the
trajectory of `B`. -/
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
  -- The thresholds for placing the root components in the trees at the bubbling points.
  have hind : IsInducing e := (he.continuous.isClosedEmbedding he_inj).isInducing
  choose η₂ hη₂ Hroot using fun j : Fin (N + 1) ↦
    exists_pos_forall_exists_strictMono_level_of_parent_eq_none he he_inj
      (γy := fun _ ↦ γy) (β := fun _ ↦ β) (x := fun ν ↦ x (ψ₁ ν))
      (i := fun ν ↦ Fin.cast (congrArg (· + 1) (hL (ψ₁ ν)).symm) (lev j).1)
      (c := fun ν ↦ c (lev j).1 (lev j).2 (ψ₁ ν)) (ℓ := ℓ (lev j).1 (lev j).2)
      (hcyl' _ _).subset_univ_prod_Ico (hcyl' _ _).periodic (hcyl' _ _).integrableOn
      (hcyl' _ _).tendsto_setIntegral_ball
      fun y hy ↦ hind.tendsto_nhds_iff.2 ((hconv' _ _).tendsto_at hy)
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
      (θ := δ₀) hδ₀ (θ' := fun j ↦ min η₁ (η₂ j)) (fun j ↦ lt_min hη₁ (hη₂ j))
  -- The points and trees of the levels, with the source of each level of the trees.
  obtain ⟨TF, P, R, U, hTF, hZP, hRZ, hRP, hEZ, hEP, hEroot, hQZ, hQP, hQroot, hLZ, hLP⟩ :=
    exists_bubbleTreeSpheres_finset_bubbleLevelTree_of_forall_mem
      (x := fun ν ↦ x (ψ₁ ν)) (ψ := H.ψ)
      (c := fun ν j ↦ Fin.cast (congrArg (· + 1) (hL (ψ₁ ν)).symm) (lev j).1)
      (τ := fun ν j ↦ c (lev j).1 (lev j).2 (ψ₁ ν)) (ℓ := fun j ↦ ℓ (lev j).1 (lev j).2)
      (Z := fun j ↦ Z (lev j).1 (lev j).2) (v := fun j ↦ v' (lev j).1 (lev j).2)
      (m := fun j ↦ m (lev j).1 (lev j).2) (D := fun d ↦ (H.toLimits.L d).totalEnergy)
      (fun j ↦ (hcyl' _ _).subset_univ_prod_Ico) H.exists_of_mem H.of_notMem
  classical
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
  -- The sums over the spheres of the trees are read off the identification of their spheres.
  have hβ := HC (η := fun r i ↦ H.toLimits.η' (lev.symm ⟨r, i⟩))
    (fun r i ↦ (H.η'_lt _).trans_le (min_le_left _ _))
    H.strictMono (fun r i z ↦ Tc ⟨r, i⟩ z) (fun r i z ↦ (hTc' ⟨r, i⟩ z).isBalanced)
    (fun r i z ↦ (hTc' ⟨r, i⟩ z).isAttached) (fun r i z ↦ (hTc' ⟨r, i⟩ z).tendsto) H.toLimits.f
    H.toLimits.parent_eq H.toLimits.g H.toLimits.isPseudoholomorphic_g H.toLimits.η H.toLimits.L
    H.η_lt H.toLimits.zero_notMem_atInfty_Z H.toLimits.S H.toLimits.u
    H.toLimits.isBubbleLevelTreeOf lev H.toLimits.i H.toLimits.s₀ H.toLimits.t₀ P R U
    (fun j z hz X ↦ ((hU j z hz).contMDiff X).continuous)
    (fun j z ↦ by rw [hTc]; exact (hQZ j z).hasSphereSum_sumElim_sigma_subtype_sigma_subtype)
    (fun j z hz ↦ ⟨(hEP j z hz).1, (hEP j z hz).2.1,
      (hQP j z hz).hasSphereSum_sigma_subtype_sigma_subtype⟩)
    fun a ha haZ haP ↦ (hasSameSpheres_of_forall_const isEmptyElim
      fun ⟨⟨d, hd⟩, c⟩ ↦ hQroot a ha haZ haP d hd c).hasSphereSum_sigma_subtype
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
  -- 7. The places of the root components at the bubbling points in the trees there, along one
  -- further subsequence `χ₂`.
  obtain ⟨χ₂, hχ₂, hplace⟩ := exists_strictMono_forall_isLevelOrNeckLimit_compStrictMono
    (ℓ := fun j ↦ ℓ (lev j).1 (lev j).2) (Zs := fun j ↦ Z (lev j).1 (lev j).2)
    (m := fun j ↦ m (lev j).1 (lev j).2) H.toLimits TF fun j z χ hχ ↦
      have hT := ((TF j z).isBubblingTree_compStrictMono_iff hχ
        (IsConvergentRoot.comp_strictMono hχ)).2 (hTF j z)
      (Hroot j ((H.η'_lt j).trans_le (min_le_right _ _)) (H.strictMono.comp hχ) z.property _
        hT.isBalanced hT.isAttached).2
  have hHχ₂ : StrictMono fun ν ↦ H.ψ (χ₂ ν) := H.strictMono.comp hχ₂
  -- 8. The bubbling limit, and what it is the limit of, along `χ₂`.
  refine ⟨fun ν ↦ ψ₁ (H.ψ (χ₂ ν)), hψ₁.comp hHχ₂, BubblingLimit.ofLevels hN lev hlev ℓ v'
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
      isCylinderLevelLimit := fun i ↦ (hcyl' _ _).comp_tendsto hHχ₂.tendsto_atTop
      energyOn_lt := fun ε hε ↦
        let ⟨R, ν₀, h⟩ := hlostF' ε hε
        ⟨R, ν₀, fun ν hν ↦ h _ (hν.trans (hHχ₂.id_le ν))⟩
      subset_univ_prod_Ico := hZP
      Z_eq := fun _ ↦ rfl
      δS := δS
      δS_pos := hδS
      spheres := H.toLimits.compStrictMono hχ₂
      T := fun i z ↦ (TF i z).compStrictMono hχ₂ (IsConvergentRoot.comp_strictMono hχ₂)
      isBubblingTree_T := fun i z ↦
        ((TF i z).isBubblingTree_compStrictMono_iff hχ₂ (IsConvergentRoot.comp_strictMono hχ₂)).2
          (hTF i z)
      isLevelOrNeckLimit_T := hplace
      hasSameSpheres_of_mem_Z := by
        rintro ⟨i, q, _⟩ z hz rfl
        exact BubblingLimit.hasSameSpheres_sphere_ofLevels (Finset.mem_union_left _ hz)
          (hQZ i ⟨z, hz⟩)
      hasSameSpheres_of_mem_P := by
        rintro ⟨i, q, _⟩ z hz rfl
        exact BubblingLimit.hasSameSpheres_sphere_ofLevels (Finset.mem_union_right _ hz)
          (hQP i z hz)
      -- The sources of the levels of `R i z`, carried to the tree of the limit along the
      -- equivalence of `BubblingLimit.exists_equiv_isFullSubtreeEmbedding_ofLevels_image` and
      -- read along `χ₂`.
      exists_levelSource_of_mem_Z := by
        rintro ⟨i, q, _⟩ z hz rfl
        exact (BubblingLimit.exists_equiv_isFullSubtreeEmbedding_ofLevels_image
          (Finset.mem_union_left _ hz)).elim fun ε hε ↦
            exists_levelSource_compStrictMono_of_equiv H.toLimits (TF i ⟨z, hz⟩) ε hε.1 hχ₂
              (IsConvergentRoot.comp_strictMono hχ₂) (hLZ i ⟨z, hz⟩)
      exists_levelSource_of_mem_P := by
        rintro ⟨i, q, _⟩ z hz rfl
        exact (BubblingLimit.exists_equiv_isFullSubtreeEmbedding_ofLevels_image
          (Finset.mem_union_right _ hz)).elim fun ε hε ↦
            exists_levelSource_compStrictMono_of_equiv_of_notMem H.toLimits ε hε.1 hχ₂
              (hLP i z hz)
      sum_totalEnergy_eq_zero := fun a ha hmem ↦ by
        have hZ := fun h ↦ hmem (Finset.mem_image.2 ⟨(H.toLimits.s₀ a,
          (AddCircle.equivIco 1 0 (H.toLimits.t₀ a) : ℝ)), h,
          Prod.ext rfl AddCircle.coe_equivIco⟩)
        simp only [BubblingLimit.k_ofLevels, SphereComponentLimits.compStrictMono_p,
          SphereComponentLimits.compStrictMono_η, SphereComponentLimits.compStrictMono_f,
          SphereComponentLimits.compStrictMono_g, SphereComponentLimits.compStrictMono_L,
          SphereBubbleTreeLimit.compStrictMono_totalEnergy]
        exact hEroot a ha (hZ ∘ Finset.mem_union_left _) (hZ ∘ Finset.mem_union_right _)
      exists_u_eq_const := fun a ha hmem ↦
        have hZ := fun h ↦ hmem (Finset.mem_image.2 ⟨(H.toLimits.s₀ a,
          (AddCircle.equivIco 1 0 (H.toLimits.t₀ a) : ℝ)), h,
          Prod.ext rfl AddCircle.coe_equivIco⟩)
        hQroot a ha (hZ ∘ Finset.mem_union_left _) (hZ ∘ Finset.mem_union_right _)
      tendsto_energy := by
        have h := hEn.comp hχ₂.tendsto_atTop
        rwa [BubblingLimit.energy_toTrajectory_ofLevels] },
    fun _ ↦ rfl⟩

end SymplecticGeometry.Floer.Trajectory

end
