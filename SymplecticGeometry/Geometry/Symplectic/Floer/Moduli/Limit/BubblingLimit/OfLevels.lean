/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.Basic
import SymplecticGeometry.Algebra.BigOperators.Fin
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Chain
import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.Data.Fin.PartialProd

/-!
# A bubbling limit from the limit data of the levels and the trees of spheres

The analysis of a sequence of Floer trajectories with `L + 1` cylinders produces, on each
cylinder `r`, a chain of `K r + 1` levels `j`, each with a limit flow line `ℓ r j`, a limit map
`v r j : ℝ × ℝ → M` and finitely many bubbling points in the strip `ℝ × [0, 1)`, and at those
points trees of pseudoholomorphic spheres. None of these data is a sequence. This file assembles
them into a `SymplecticGeometry.Floer.BubblingLimit`, `BubblingLimit.ofLevels`, whose chain of
levels is the chains of the cylinders put end to end, in order.

The levels are numbered by `Fin (k + 1)` through an equivalence `lev` with the pairs `⟨r, j⟩`
that agrees with Mathlib's lexicographic numbering `finSigmaFinEquiv`, as in
`SymplecticGeometry.CylinderClass.cast_chain_eq_chain_cast_chain`. The periodic solutions at
the ends of the levels are given cylinder by cylinder, `o r j`, joined along the periodic
solutions `g r` at the ends of the cylinders; `SymplecticGeometry.Floer.blockEnds` lists them
along the flat numbering (`blockEnds_castSucc`, `blockEnds_succ`).

The points of the level `i` are the finite set `Z (lev i) ∪ P i` of the strip, where `Z` are the
bubbling points of the limit cylinders and `P` the further points that come from the sphere
components of the trajectories, in the form of
`Trajectory.exists_pos_forall_val_vsub_chain_eq_neg_sum_sphericalClass`
(`Limit/BubblingLimit/Class.lean`). The limit records them as points of `ℝ × ℝ/ℤ`, the images
under `(s, t) ↦ (s, ↑t)`, which is injective on the strip; its trees and spheres at a point `p`
are those at the point `(p.1, t)` of the strip with `t ∈ [0, 1)` the representative of `p.2`.

The class field of the limit comes from the class identity in the form that
`Trajectory.exists_pos_forall_val_vsub_chain_eq_neg_sum_sphericalClass` concludes with, by
`SymplecticGeometry.CylinderClass.cast_chain_eq_chain_cast_chain` and the reindexing of the sum
of spherical classes along the points.

## Main definitions

* `SymplecticGeometry.Floer.blockEnds`: the ends of chains numbered by blocks, along the flat
  numbering.
* `SymplecticGeometry.Floer.BubblingLimit.ofLevels`: the bubbling limit of the data.

## Main results

* `SymplecticGeometry.Floer.blockEnds_succ`: the end of the flat level `i` is the end of the
  level `lev i` of its block.
* `SymplecticGeometry.Floer.BubblingLimit.k_ofLevels`,
  `SymplecticGeometry.Floer.BubblingLimit.flowLine_ofLevels`,
  `SymplecticGeometry.Floer.BubblingLimit.cylinderMap_ofLevels`,
  `SymplecticGeometry.Floer.BubblingLimit.orbit_ofLevels`,
  `SymplecticGeometry.Floer.BubblingLimit.Z_ofLevels`,
  `SymplecticGeometry.Floer.BubblingLimit.tree_ofLevels`,
  `SymplecticGeometry.Floer.BubblingLimit.sphere_ofLevels`: the fields of the limit read as the
  data.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 5.3, for bubble trees.
-/

public noncomputable section

open Filter Set TauCeti
open scoped Manifold Topology OnePoint

namespace SymplecticGeometry.Floer

/-! ### The ends of chains numbered by blocks -/

section Blocks

variable {α : Type*} {L k : ℕ} {K : Fin (L + 1) → ℕ} (lev : Fin (k + 1) ≃ Σ r, Fin (K r + 1))
  (o : ∀ r, Fin (K r + 2) → α) (g : Fin (L + 2) → α)

/-- **The ends of chains numbered by blocks.** Let each block `r` of levels have ends
`o r 0, …, o r (K r + 1)`, and let the levels be numbered by `Fin (k + 1)` through `lev`. The
start of the flat level `i` is the start `o r j` of the level `⟨r, j⟩ = lev i`, and the end of the
last level is `g (L + 1)`. -/
def blockEnds : Fin (k + 2) → α :=
  Fin.lastCases (g (Fin.last _)) fun i ↦ o (lev i).1 (lev i).2.castSucc

@[simp]
theorem blockEnds_castSucc (i : Fin (k + 1)) :
    blockEnds lev o g i.castSucc = o (lev i).1 (lev i).2.castSucc :=
  Fin.lastCases_castSucc i

@[simp]
theorem blockEnds_last : blockEnds lev o g (Fin.last _) = g (Fin.last _) :=
  Fin.lastCases_last

/-- **A level numbered by blocks, from its number.** If `lev` numbers the pairs `⟨r, j⟩`
lexicographically (it agrees with `finSigmaFinEquiv`), then the flat level numbered `j` past the
start `Fin.partialSum (K · + 1) r` of block `r` is the level `⟨r, j⟩`. -/
theorem eq_mk_of_finSigmaFinEquiv_eq_cast (h : k + 1 = ∑ r, (K r + 1))
    (hlev : ∀ i, finSigmaFinEquiv (lev i) = i.cast h) {i : Fin (k + 1)} {r : Fin (L + 1)}
    {j : Fin (K r + 1)} (hi : (i : ℕ) = Fin.partialSum (fun r ↦ K r + 1) r.castSucc + j) :
    lev i = ⟨r, j⟩ := by
  refine finSigmaFinEquiv.injective (Fin.ext ?_)
  rw [hlev, Fin.val_cast, Fin.val_finSigmaFinEquiv_eq_partialSum, hi]

/-- **The first end** of the flat numbering is the start `g 0` of the first block, if `lev`
numbers the pairs `⟨r, j⟩` lexicographically and the first block starts at `g 0`. -/
theorem blockEnds_zero (h : k + 1 = ∑ r, (K r + 1))
    (hlev : ∀ i, finSigmaFinEquiv (lev i) = i.cast h) (ho₀ : ∀ r, o r 0 = g r.castSucc) :
    blockEnds lev o g 0 = g 0 := by
  rw [← Fin.castSucc_zero, blockEnds_castSucc,
    eq_mk_of_finSigmaFinEquiv_eq_cast lev h hlev (r := 0) (j := 0) (by simp)]
  exact (ho₀ 0).trans (congrArg g Fin.castSucc_zero)

/-- **The end of a flat level is the end of its level in its block.** If `lev` numbers the
pairs `⟨r, j⟩` lexicographically (it agrees with `finSigmaFinEquiv`), and the blocks are joined
along `g`, that is `o r 0 = g r` and `o r (K r + 1) = g (r + 1)`, then the end of the flat level
`i` is the end `o r (j + 1)` of the level `⟨r, j⟩ = lev i`. -/
theorem blockEnds_succ (h : k + 1 = ∑ r, (K r + 1))
    (hlev : ∀ i, finSigmaFinEquiv (lev i) = i.cast h) (ho₀ : ∀ r, o r 0 = g r.castSucc)
    (ho₁ : ∀ r, o r (Fin.last _) = g r.succ) (i : Fin (k + 1)) :
    blockEnds lev o g i.succ = o (lev i).1 (lev i).2.succ := by
  -- block `r` starts at the level `s r.castSucc` of the flat chain
  set s := Fin.partialSum fun r ↦ K r + 1
  have hsucc (r : Fin (L + 1)) : s r.succ = s r.castSucc + (K r + 1) :=
    Fin.partialSum_succ (fun r ↦ K r + 1) r
  have hsL : s (Fin.last (L + 1)) = k + 1 :=
    (Fin.partialSum_last fun r ↦ K r + 1).trans h.symm
  have hle (r : Fin (L + 1)) : s r.castSucc + (K r + 1) ≤ k + 1 :=
    hsL ▸ Fin.partialSum_castSucc_add_le (fun _ ↦ Nat.zero_le _) r
  have hval (i : Fin (k + 1)) : (i : ℕ) = s (lev i).1.castSucc + (lev i).2 := by
    have := congrArg Fin.val (hlev i)
    rw [Fin.val_finSigmaFinEquiv_eq_partialSum, Fin.val_cast] at this
    exact this.symm
  have hlev' (r : Fin (L + 1)) (j : ℕ) (hj : j < K r + 1) (hi : s r.castSucc + j < k + 1) :
      lev ⟨s r.castSucc + j, hi⟩ = ⟨r, ⟨j, hj⟩⟩ :=
    eq_mk_of_finSigmaFinEquiv_eq_cast lev h hlev rfl
  rcases hr : lev i with ⟨r, j⟩
  have hi := hval i
  rw [hr] at hi
  dsimp only at hi ⊢
  by_cases hj : (j : ℕ) < K r
  · have hlt : s r.castSucc + (j + 1) < k + 1 := by have := hle r; omega
    rw [show i.succ = (⟨s r.castSucc + (j + 1), hlt⟩ : Fin (k + 1)).castSucc from
      Fin.ext (by simp [hi]; omega), blockEnds_castSucc, hlev' r (j + 1) (by omega) hlt]
    exact congrArg (o r) (Fin.ext rfl)
  · have hjK : (j : ℕ) = K r := by omega
    rcases Fin.eq_castSucc_or_eq_last r with ⟨r, rfl⟩ | rfl
    · -- the next level is the first level of the next block
      have hs : s r.succ.castSucc = s r.castSucc.castSucc + (K r.castSucc + 1) := by
        rw [← hsucc, Fin.succ_castSucc]
      have hlt : s r.succ.castSucc + 0 < k + 1 := by have := hle r.succ; omega
      rw [show i.succ = (⟨s r.succ.castSucc + 0, hlt⟩ : Fin (k + 1)).castSucc from
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega), blockEnds_castSucc,
        hlev' r.succ 0 (by omega) hlt, show j.succ = Fin.last _ from Fin.ext (by simp [hjK]), ho₁,
        Fin.succ_castSucc, ← ho₀]
      exact congrArg (o r.succ) (Fin.ext (by simp))
    · -- the last level of the last block is the last flat level
      have hs := hsucc (Fin.last L)
      rw [Fin.succ_last, hsL] at hs
      rw [show i.succ = Fin.last _ from Fin.ext (by simp [hi]; omega), blockEnds_last,
        show j.succ = Fin.last _ from Fin.ext (by simp [hjK]), ho₁, Fin.succ_last]

end Blocks

/-! ### The bubbling limit of the data -/

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- A point of the strip `ℝ × [0, 1)` is the representative in the strip of its image in
`ℝ × ℝ/ℤ`. -/
theorem fst_equivIco_coe_of_mem_strip {z : ℝ × ℝ} (hz : z ∈ univ ×ˢ Ico (0 : ℝ) 1) :
    (z.1, (AddCircle.equivIco 1 0 (z.2 : AddCircle (1 : ℝ)) : ℝ)) = z := by
  refine Prod.ext rfl ?_
  rw [AddCircle.equivIco_coe_of_mem (by simpa using hz.2)]

namespace BubblingLimit

variable {L k : ℕ} {K : Fin (L + 1) → ℕ}

/-- **The bubbling limit of the limit data of the levels and of the trees of spheres.** The data
are `L + 1` cylinders `r`, each with a chain of `K r + 1` levels `j`, numbered by `Fin (k + 1)`
through `lev`, which agrees with `finSigmaFinEquiv`; for each level, a flow line `ℓ r j` and a
smooth map `v r j`, of period one in `t`, solving the Floer equation along `ℓ r j` and converging
at its ends to the loops of the periodic solutions `o r j` and `o r (j + 1)`, whose vertices are
the ends of `ℓ r j`; the periodic solutions `g r` at which the chains of the cylinders meet, from
`γy` to `γx`; for each flat level `i`, the finite set `Z (lev i) ∪ P i` of points of the strip
`ℝ × [0, 1)` and at each of its points `z` a tree `R i z` of spheres `U i z` forming a stable
attached tree of pseudoholomorphic spheres whose root takes at `∞` the value of the map of the
level at `z`; the class identity `hβ`; and the nonemptiness `hne` of the points of a level whose
flow line is constant and whose map does not depend on `s`.

The chain of the limit is the chains of the cylinders put end to end, and its points of
attachment are the images of the points of the strip in `ℝ × ℝ/ℤ`. -/
@[expose]
def ofLevels (h : k + 1 = ∑ r, (K r + 1)) (lev : Fin (k + 1) ≃ Σ r, Fin (K r + 1))
    (hlev : ∀ i, finSigmaFinEquiv (lev i) = i.cast h)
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
    (Z : ∀ r, Fin (K r + 1) → Finset (ℝ × ℝ)) (P : Fin (k + 1) → Finset (ℝ × ℝ))
    (hZP : ∀ i, ((Z (lev i).1 (lev i).2 ∪ P i : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
      univ ×ˢ Ico 0 1)
    (R : Fin (k + 1) → ℝ × ℝ → BubbleLevelTree 0) (U : ∀ i z, (R i z).ι → OnePoint ℂ → M)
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
      (Z (lev i).1 (lev i).2 ∪ P i).Nonempty) :
    BubblingLimit σ γx γy β where
  k := k
  flowLine i := ℓ (lev i).1 (lev i).2
  cylinderMap i := v (lev i).1 (lev i).2
  cylinderMap_add_one i := hvper _ _
  contMDiff_cylinderMap i := hv _ _
  floerOperator_cylinderMap i := hfloer _ _
  orbit := blockEnds lev o g
  orbit_zero := by rw [blockEnds_zero lev o g h hlev ho₀, hg₀]
  orbit_last := by rw [blockEnds_last, hg₁]
  fst_orbit_castSucc i := by rw [blockEnds_castSucc, hstart]
  fst_orbit_succ i := by rw [blockEnds_succ lev o g h hlev ho₀ ho₁, hend]
  tendsto_atBot i t := by
    rw [blockEnds_castSucc]
    exact hv₀ _ _ t
  tendsto_atTop i t := by
    rw [blockEnds_succ lev o g h hlev ho₀ ho₁]
    exact hv₁ _ _ t
  Z i := (Z (lev i).1 (lev i).2 ∪ P i).image fun z ↦ (z.1, (z.2 : AddCircle (1 : ℝ)))
  tree x := R x.1 (x.2.val.1, AddCircle.equivIco 1 0 x.2.val.2)
  sphere x := U x.1 (x.2.val.1, AddCircle.equivIco 1 0 x.2.val.2)
  isStablePseudoholomorphic x := by
    obtain ⟨z, hz, hzp⟩ := Finset.mem_image.1 x.2.property
    have hmem : (x.2.val.1, (AddCircle.equivIco 1 0 x.2.val.2 : ℝ)) ∈
        Z (lev x.1).1 (lev x.1).2 ∪ P x.1 := by
      rw [← hzp]
      simpa only [fst_equivIco_coe_of_mem_strip (hZP _ hz)] using hz
    convert hU x.1 _ hmem using 1
    conv_lhs => rw [← AddCircle.coe_equivIco (y := x.2.val.2) (a := 0)]
    exact Function.Periodic.lift_coe _ _
  vsub_chain_ofAsymptotic := by
    have hx := congrArg (fun x ↦ periodicSolutionLoop x.2) (blockEnds_zero lev o g h hlev ho₀)
    have hy := congrArg (fun x ↦ periodicSolutionLoop x.2) (blockEnds_last lev o g)
    refine Eq.trans (congrArg (fun c ↦ (β -ᵥ c).val) ?_) (hβ.trans ?_)
    · rw [← CylinderClass.cast_cast hx hy]
      exact congrArg (CylinderClass.cast _ _)
        (CylinderClass.cast_chain_eq_chain_cast_chain h lev hlev
          (γ := fun r j ↦ periodicSolutionLoop (o r j).2)
          (c := fun r j ↦ CylinderClass.ofAsymptotic (hv r j).continuous
            (fun s ↦ by simpa using (hvper r j s 0).symm) (hv₀ r j) (hv₁ r j))
          (g := fun r ↦ periodicSolutionLoop (g r).2)
          (f := fun j ↦ periodicSolutionLoop (blockEnds lev o g j).2)
          (fun r ↦ congrArg (fun x ↦ periodicSolutionLoop x.2) (ho₀ r))
          (fun r ↦ congrArg (fun x ↦ periodicSolutionLoop x.2) (ho₁ r))
          (fun i ↦ congrArg (fun x ↦ periodicSolutionLoop x.2) (blockEnds_castSucc lev o g i))
          (fun i ↦ congrArg (fun x ↦ periodicSolutionLoop x.2)
            (blockEnds_succ lev o g h hlev ho₀ ho₁ i))
          (fun i ↦ CylinderClass.ofAsymptotic_eq_cast _ _ _ _ (fun _ ↦ rfl) _ _) hx hy)
    · refine congrArg (fun c : sphericalClasses M 1 ↦ -c.val) ?_
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      -- the points of the strip and their images in `ℝ × ℝ/ℤ`
      let e : ((Z (lev i).1 (lev i).2 ∪ P i).image
          fun z ↦ (z.1, (z.2 : AddCircle (1 : ℝ))) : Finset _) ≃
          (Z (lev i).1 (lev i).2 ∪ P i : Finset _) :=
        { toFun p := ⟨(p.val.1, AddCircle.equivIco 1 0 p.val.2), by
            obtain ⟨z, hz, hzp⟩ := Finset.mem_image.1 p.property
            rw [← hzp]
            simpa only [fst_equivIco_coe_of_mem_strip (hZP _ hz)] using hz⟩
          invFun z := ⟨(z.val.1, z.val.2), Finset.mem_image_of_mem _ z.property⟩
          left_inv p := Subtype.ext (Prod.ext rfl (AddCircle.coe_equivIco))
          right_inv z := Subtype.ext (fst_equivIco_coe_of_mem_strip (hZP _ z.property)) }
      exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  nonempty_of_cylinderMap_eq i hℓ hv' := (hne i hℓ hv').image _

section Reading

variable {h : k + 1 = ∑ r, (K r + 1)} {lev : Fin (k + 1) ≃ Σ r, Fin (K r + 1)}
  {hlev : ∀ i, finSigmaFinEquiv (lev i) = i.cast h} {ℓ : ∀ r, Fin (K r + 1) → SimplexFlowLine n}
  {v : ∀ r, Fin (K r + 1) → ℝ × ℝ → M} {hvper : ∀ r j s t, v r j (s, t + 1) = v r j (s, t)}
  {hv : ∀ r j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (v r j)}
  {hfloer : ∀ r j z, ω.floerOperator
    (fun z x ↦ (σ.J ((ℓ r j).curve z.1)).toEndomorphism x) (fun _ _ ↦ 0)
    (σ.flowLineHamiltonian (ℓ r j)) (v r j) z = 0}
  {o : ∀ r, Fin (K r + 2) →
    Σ w : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH w t)) 1}
  {g : Fin (L + 2) →
    Σ w : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH w t)) 1}
  {ho₀ : ∀ r, o r 0 = g r.castSucc} {ho₁ : ∀ r, o r (Fin.last _) = g r.succ}
  {hg₀ : g 0 = ⟨Fin.last n, γy⟩} {hg₁ : g (Fin.last _) = ⟨0, γx⟩}
  {hstart : ∀ r j, (o r j.castSucc).1 = (ℓ r j).startVertex}
  {hend : ∀ r j, (o r j.succ).1 = (ℓ r j).endVertex}
  {hv₀ : ∀ r j (t : unitInterval), Tendsto (v r j) (atBot ×ˢ 𝓝 (t : ℝ))
    (𝓝 ((periodicSolutionLoop (o r j.castSucc).2).toLoop t))}
  {hv₁ : ∀ r j (t : unitInterval), Tendsto (v r j) (atTop ×ˢ 𝓝 (t : ℝ))
    (𝓝 ((periodicSolutionLoop (o r j.succ).2).toLoop t))}
  {Z : ∀ r, Fin (K r + 1) → Finset (ℝ × ℝ)} {P : Fin (k + 1) → Finset (ℝ × ℝ)}
  {hZP : ∀ i, ((Z (lev i).1 (lev i).2 ∪ P i : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1}
  {R : Fin (k + 1) → ℝ × ℝ → BubbleLevelTree 0} {U : ∀ i z, (R i z).ι → OnePoint ℂ → M}
  {hU : ∀ i, ∀ z ∈ Z (lev i).1 (lev i).2 ∪ P i, (R i z).IsStablePseudoholomorphic
    (σ.J ((ℓ (lev i).1 (lev i).2).curve z.1)) (U i z) (v (lev i).1 (lev i).2 z)}
  {hβ : (β -ᵥ (CylinderClass.chain (fun r ↦ periodicSolutionLoop (g r).2) fun r ↦
      (CylinderClass.chain (fun j ↦ periodicSolutionLoop (o r j).2) fun j ↦
        CylinderClass.ofAsymptotic (hv r j).continuous
          (fun s ↦ by simpa using (hvper r j s 0).symm) (hv₀ r j) (hv₁ r j)).cast
        (congrArg (fun x ↦ periodicSolutionLoop x.2) (ho₀ r))
        (congrArg (fun x ↦ periodicSolutionLoop x.2) (ho₁ r))).cast
      (congrArg (fun x ↦ periodicSolutionLoop x.2) hg₀)
      (congrArg (fun x ↦ periodicSolutionLoop x.2) hg₁)).val =
    -(∑ i, ∑ z : ↥(Z (lev i).1 (lev i).2 ∪ P i), ∑ X,
      sphericalClass ⟨U i z X, ((hU i z z.property).contMDiff X).continuous⟩).val}
  {hne : ∀ i, (∀ s s', ℓ (lev i).1 (lev i).2 s = ℓ (lev i).1 (lev i).2 s') →
    (∀ s s' t, v (lev i).1 (lev i).2 (s, t) = v (lev i).1 (lev i).2 (s', t)) →
    (Z (lev i).1 (lev i).2 ∪ P i).Nonempty}

/-- The limit has one level for each flat level `i : Fin (k + 1)`. -/
@[simp]
theorem k_ofLevels : (ofLevels (σ := σ) (γx := γx) (γy := γy) (β := β) h lev hlev ℓ v hvper hv
    hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P hZP R U hU hβ hne).k = k :=
  rfl

/-- The flow line of the level `i` of the limit is that of the level `lev i`. -/
@[simp]
theorem flowLine_ofLevels (i : Fin (k + 1)) :
    (ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P hZP R U
      hU hβ hne).flowLine i = ℓ (lev i).1 (lev i).2 :=
  rfl

/-- The map of the level `i` of the limit is that of the level `lev i`. -/
@[simp]
theorem cylinderMap_ofLevels (i : Fin (k + 1)) :
    (ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P hZP R U
      hU hβ hne).cylinderMap i = v (lev i).1 (lev i).2 :=
  rfl

/-- The periodic solutions of the limit are those of the levels, along the flat numbering. -/
@[simp]
theorem orbit_ofLevels :
    (ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P hZP R U
      hU hβ hne).orbit = blockEnds lev o g :=
  rfl

/-- The points of attachment of the level `i` of the limit are the images in `ℝ × ℝ/ℤ` of the
points `Z (lev i) ∪ P i` of the strip. -/
@[simp]
theorem Z_ofLevels (i : Fin (k + 1)) :
    (ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P hZP R U
      hU hβ hne).Z i =
      (Z (lev i).1 (lev i).2 ∪ P i).image fun z ↦ (z.1, (z.2 : AddCircle (1 : ℝ))) :=
  rfl

/-- The tree of the limit at a point `p` of the level `i` is the tree `R i` at the point of
the strip over `p`. -/
@[simp]
theorem tree_ofLevels (x : (i : Fin (k + 1)) × ((Z (lev i).1 (lev i).2 ∪ P i).image
      fun z : ℝ × ℝ ↦ (z.1, (z.2 : AddCircle (1 : ℝ))) : Finset _)) :
    (ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P hZP R U
      hU hβ hne).tree x = R x.1 (x.2.val.1, AddCircle.equivIco 1 0 x.2.val.2) :=
  rfl

/-- The spheres of the limit at a point `p` of the level `i` are the spheres `U i` at the point
of the strip over `p`. -/
@[simp]
theorem sphere_ofLevels (x : (i : Fin (k + 1)) × ((Z (lev i).1 (lev i).2 ∪ P i).image
      fun z : ℝ × ℝ ↦ (z.1, (z.2 : AddCircle (1 : ℝ))) : Finset _)) :
    (ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P hZP R U
      hU hβ hne).sphere x = U x.1 (x.2.val.1, AddCircle.equivIco 1 0 x.2.val.2) :=
  rfl

end Reading

end BubblingLimit

end SymplecticGeometry.Floer

end
