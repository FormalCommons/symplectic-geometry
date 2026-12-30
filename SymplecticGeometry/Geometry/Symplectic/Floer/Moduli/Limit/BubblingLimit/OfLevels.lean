/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.Energy
public import SymplecticGeometry.Algebra.BigOperators.Fin
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEmbedding
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Chain
import SymplecticGeometry.Topology.Instances.AddCircle.EquivIco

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
solutions `g r` at the ends of the cylinders; `Fin.blockEnds` lists them along the flat numbering
(`Fin.blockEnds_castSucc`, `Fin.blockEnds_succ`).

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

* `SymplecticGeometry.Floer.BubblingLimit.ofLevels`: the bubbling limit of the data.

## Main results

* `SymplecticGeometry.Floer.BubblingLimit.k_ofLevels`,
  `SymplecticGeometry.Floer.BubblingLimit.flowLine_ofLevels`,
  `SymplecticGeometry.Floer.BubblingLimit.cylinderMap_ofLevels`,
  `SymplecticGeometry.Floer.BubblingLimit.orbit_ofLevels`,
  `SymplecticGeometry.Floer.BubblingLimit.Z_ofLevels`,
  `SymplecticGeometry.Floer.BubblingLimit.tree_ofLevels`,
  `SymplecticGeometry.Floer.BubblingLimit.sphere_ofLevels`: the fields of the limit read as the
  data.
* `SymplecticGeometry.Floer.BubblingLimit.tree_sphere_ofLevels_image_of`: the tree and the
  spheres of the limit at the image of a point of the strip have every property of the tree
  `R` and the spheres `U` there, such as the source of each level;
  `SymplecticGeometry.Floer.BubblingLimit.exists_equiv_isFullSubtreeEmbedding_ofLevels_image`
  matches the levels of that tree with those of `R` there by an equivalence that is a full
  subtree embedding in each direction, along which the sources of the levels are carried.
* `SymplecticGeometry.Floer.BubblingLimit.hasSameSpheres_sphere_ofLevels_image`: the
  non-constant spheres of the tree of the limit at the image of a point of the strip are those
  of the spheres `U` there; `SymplecticGeometry.Floer.BubblingLimit.hasSphereSum_sphere_ofLevels`
  and `SymplecticGeometry.Floer.BubblingLimit.hasSameSpheres_sphere_ofLevels` read sums and
  identifications of non-constant spheres across it.
* `SymplecticGeometry.Floer.BubblingLimit.energy_toTrajectory_ofLevels`: the energy of the
  trajectory of the limit, read from `BubblingLimit.energy_toTrajectory`
  (`Limit/BubblingLimit/Energy.lean`) as a sum over the flat levels `i` and the points of
  `Z (lev i) ∪ P i`; up to the numbering of the levels, this is the right side of
  `Trajectory.tendsto_energy_of_chain_of_bubbleLevelTree` (`Limit/TrajectoryEnergyLimit.lean`).
  The sum over the points of the limit is carried to the strip along `(s, t) ↦ (s, ↑t)`, which
  is injective on `ℝ × [0, 1)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 5.3, for bubble trees.
-/

public noncomputable section

open Filter Set TauCeti
open scoped Manifold Topology OnePoint TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer

/-! ### The bubbling limit of the data -/

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

namespace BubblingLimit

attribute [local instance] Complex.finrank_real_complex_fact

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
attachment are the images of the points of the strip in `ℝ × ℝ/ℤ`.

The definition is exposed, so that other files see that the number of levels `k` of the limit
is `k`, and can use a flat index `i : Fin (k + 1)` as a level of the limit. -/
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
  orbit := Fin.blockEnds lev o g
  orbit_zero := by rw [Fin.blockEnds_zero lev o g h hlev ho₀, hg₀]
  orbit_last := by rw [Fin.blockEnds_last, hg₁]
  fst_orbit_castSucc i := by rw [Fin.blockEnds_castSucc, hstart]
  fst_orbit_succ i := by rw [Fin.blockEnds_succ lev o g h hlev ho₀ ho₁, hend]
  tendsto_atBot i t := by
    rw [Fin.blockEnds_castSucc]
    exact hv₀ _ _ t
  tendsto_atTop i t := by
    rw [Fin.blockEnds_succ lev o g h hlev ho₀ ho₁]
    exact hv₁ _ _ t
  Z i := (Z (lev i).1 (lev i).2 ∪ P i).image fun z ↦ (z.1, (z.2 : AddCircle (1 : ℝ)))
  tree x := R x.1 (x.2.val.1, AddCircle.equivIco 1 0 x.2.val.2)
  sphere x := U x.1 (x.2.val.1, AddCircle.equivIco 1 0 x.2.val.2)
  isStablePseudoholomorphic x := by
    have hmem := AddCircle.mk_fst_equivIco_snd_mem_of_mem_image (c := 0)
      (fun z hz ↦ by simpa using (hZP x.1 hz).2) x.2.property
    convert hU x.1 _ hmem using 1
    conv_lhs => rw [← AddCircle.coe_equivIco (y := x.2.val.2) (a := 0)]
    exact Function.Periodic.lift_coe _ _
  vsub_chain_ofAsymptotic := by
    have hx := congrArg (fun x ↦ periodicSolutionLoop x.2) (Fin.blockEnds_zero lev o g h hlev ho₀)
    have hy := congrArg (fun x ↦ periodicSolutionLoop x.2) (Fin.blockEnds_last lev o g)
    refine Eq.trans (congrArg (fun c ↦ (β -ᵥ c).val) ?_) (hβ.trans ?_)
    · rw [← CylinderClass.cast_cast hx hy]
      exact congrArg (CylinderClass.cast _ _)
        (CylinderClass.cast_chain_eq_chain_cast_chain h lev hlev
          (γ := fun r j ↦ periodicSolutionLoop (o r j).2)
          (c := fun r j ↦ CylinderClass.ofAsymptotic (hv r j).continuous
            (fun s ↦ by simpa using (hvper r j s 0).symm) (hv₀ r j) (hv₁ r j))
          (g := fun r ↦ periodicSolutionLoop (g r).2)
          (f := fun j ↦ periodicSolutionLoop (Fin.blockEnds lev o g j).2)
          (fun r ↦ congrArg (fun x ↦ periodicSolutionLoop x.2) (ho₀ r))
          (fun r ↦ congrArg (fun x ↦ periodicSolutionLoop x.2) (ho₁ r))
          (fun i ↦ congrArg (fun x ↦ periodicSolutionLoop x.2) (Fin.blockEnds_castSucc lev o g i))
          (fun i ↦ congrArg (fun x ↦ periodicSolutionLoop x.2)
            (Fin.blockEnds_succ lev o g h hlev ho₀ ho₁ i))
          (fun i ↦ CylinderClass.ofAsymptotic_eq_cast _ _ _ _ (fun _ ↦ rfl) _ _) hx hy)
    · refine congrArg (fun c : sphericalClasses M 1 ↦ -c.val) ?_
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      -- the points of the strip and their images in `ℝ × ℝ/ℤ`
      refine (Fintype.sum_equiv (AddCircle.imageMkEquivOfMem (c := (0 : ℝ))
        fun z hz ↦ by simpa using (hZP i hz).2) _ _ fun y ↦ ?_).symm
      rw [AddCircle.imageMkEquivOfMem_apply]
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
      hU hβ hne).orbit = Fin.blockEnds lev o g :=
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

/-- The tree and the spheres of the limit at the image `(z.1, ↑z.2)` of a point `z` of
`Z (lev i) ∪ P i` are the tree `R i z` and the spheres `U i z`: every property `Φ` of a tree of
spheres that `R i z` and `U i z` have, such as the source of each of its levels, holds for them
too. -/
theorem tree_sphere_ofLevels_image_of {i : Fin (k + 1)} {z : ℝ × ℝ}
    (hz : z ∈ Z (lev i).1 (lev i).2 ∪ P i)
    {Φ : ∀ T : BubbleLevelTree 0, (T.ι → OnePoint ℂ → M) → Prop} (hΦ : Φ (R i z) (U i z)) :
    Φ ((ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P hZP R
        U hU hβ hne).tree
          ⟨i, (z.1, (z.2 : AddCircle (1 : ℝ))), Finset.mem_image_of_mem _ hz⟩)
      ((ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P hZP R
        U hU hβ hne).sphere
          ⟨i, (z.1, (z.2 : AddCircle (1 : ℝ))), Finset.mem_image_of_mem _ hz⟩) := by
  -- `tree_ofLevels` and `sphere_ofLevels`, whose proofs are `rfl`: they do not rewrite here,
  -- since the level `i` is typed by `Fin (k + 1)` rather than by the levels of the limit.
  change Φ (R i (z.1, (AddCircle.equivIco 1 0 (z.2 : AddCircle (1 : ℝ)) : ℝ)))
    (U i (z.1, (AddCircle.equivIco 1 0 (z.2 : AddCircle (1 : ℝ)) : ℝ)))
  rwa [AddCircle.mk_fst_equivIco_coe_snd_of_mem (by simpa using (hZP i hz).2)]

/-- **The levels of the tree of the limit at a point.** The levels of the tree of the limit at
the image `(z.1, ↑z.2)` of a point `z` of `Z (lev i) ∪ P i` match those of the tree `R i z` along
an equivalence `ε` that, in each direction, is a full subtree embedding: it keeps bubbling points,
parents and spheres, and covers children. So `IsFullSubtreeEmbedding.toIsLevelMap` and
`BubbleLevelTree.IsConstRescaledLevel.map_isLevelMap` carry the source of a level of `R i z` to
its image in the tree of the limit, and back. -/
theorem exists_equiv_isFullSubtreeEmbedding_ofLevels_image {i : Fin (k + 1)} {z : ℝ × ℝ}
    (hz : z ∈ Z (lev i).1 (lev i).2 ∪ P i) :
    ∃ ε : ((ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P
        hZP R U hU hβ hne).tree
          ⟨i, (z.1, (z.2 : AddCircle (1 : ℝ))), Finset.mem_image_of_mem _ hz⟩).ι ≃ (R i z).ι,
      BubbleLevelTree.IsFullSubtreeEmbedding
        ((ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P
          hZP R U hU hβ hne).tree
            ⟨i, (z.1, (z.2 : AddCircle (1 : ℝ))), Finset.mem_image_of_mem _ hz⟩)
        ((ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P
          hZP R U hU hβ hne).sphere
            ⟨i, (z.1, (z.2 : AddCircle (1 : ℝ))), Finset.mem_image_of_mem _ hz⟩)
        (R i z) (U i z) ε.symm.toEmbedding ∧
      (R i z).IsFullSubtreeEmbedding (U i z)
        ((ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P
          hZP R U hU hβ hne).tree
            ⟨i, (z.1, (z.2 : AddCircle (1 : ℝ))), Finset.mem_image_of_mem _ hz⟩)
        ((ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P
          hZP R U hU hβ hne).sphere
            ⟨i, (z.1, (z.2 : AddCircle (1 : ℝ))), Finset.mem_image_of_mem _ hz⟩)
        ε.toEmbedding :=
  tree_sphere_ofLevels_image_of hz
    (Φ := fun T V ↦ ∃ ε : T.ι ≃ (R i z).ι,
      T.IsFullSubtreeEmbedding V (R i z) (U i z) ε.symm.toEmbedding ∧
        (R i z).IsFullSubtreeEmbedding (U i z) T V ε.toEmbedding)
    ⟨Equiv.refl _, BubbleLevelTree.IsFullSubtreeEmbedding.refl _ _,
      BubbleLevelTree.IsFullSubtreeEmbedding.refl _ _⟩

/-- The non-constant spheres of the tree of the limit at the image `(z.1, ↑z.2)` of a point `z`
of `Z (lev i) ∪ P i` are those of the spheres `U i z`, with the same maps. -/
theorem hasSameSpheres_sphere_ofLevels_image {i : Fin (k + 1)} {z : ℝ × ℝ}
    (hz : z ∈ Z (lev i).1 (lev i).2 ∪ P i) :
    HasSameSpheres ((ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀
      hv₁ Z P hZP R U hU hβ hne).sphere
      ⟨i, (z.1, (z.2 : AddCircle (1 : ℝ))), Finset.mem_image_of_mem _ hz⟩) (U i z) :=
  tree_sphere_ofLevels_image_of hz (Φ := fun _ V ↦ HasSameSpheres V (U i z))
    (HasSameSpheres.refl _)

/-- The sums over the spheres of the tree of the limit at the image `(z.1, ↑z.2)` of a point `z`
of `Z (lev i) ∪ P i` are the sums over the spheres `U i z`. -/
theorem hasSphereSum_sphere_ofLevels {i : Fin (k + 1)} {z : ℝ × ℝ}
    (hz : z ∈ Z (lev i).1 (lev i).2 ∪ P i)
    {D : ∀ {β : Type} [AddCommMonoid β], ((OnePoint ℂ → M) → β) → β}
    (hD : HasSphereSum (U i z) D) :
    HasSphereSum ((ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁
      Z P hZP R U hU hβ hne).sphere
      ⟨i, (z.1, (z.2 : AddCircle (1 : ℝ))), Finset.mem_image_of_mem _ hz⟩) D :=
  (hasSameSpheres_sphere_ofLevels_image hz).hasSphereSum.trans hD

/-- The non-constant spheres of the tree of the limit at the image `(z.1, ↑z.2)` of a point `z`
of `Z (lev i) ∪ P i` are those of any family `V` whose non-constant spheres are those of the
spheres `U i z`, with the same maps. -/
theorem hasSameSpheres_sphere_ofLevels {i : Fin (k + 1)} {z : ℝ × ℝ}
    (hz : z ∈ Z (lev i).1 (lev i).2 ∪ P i) {κ : Type*} {V : κ → OnePoint ℂ → M}
    (hV : HasSameSpheres (U i z) V) :
    HasSameSpheres ((ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀
      hv₁ Z P hZP R U hU hβ hne).sphere
      ⟨i, (z.1, (z.2 : AddCircle (1 : ℝ))), Finset.mem_image_of_mem _ hz⟩) V :=
  (hasSameSpheres_sphere_ofLevels_image hz).trans hV

/-- **The energy of the trajectory of the bubbling limit of the data**: the sum, over the flat
levels `i`, of the integral over `ℝ × [0, 1]` of the Floer energy density of the map
`v (lev i)` along the flow line `ℓ (lev i)`, and, over the points `z` of `Z (lev i) ∪ P i`, of
Tau Ceti's energies of the spheres `U i z X` of the tree at `z`, for the almost complex structure
of `σ` at the point `ℓ (lev i) z.1` of the flow line and the complex structure and orientation of
the Riemann sphere. -/
theorem energy_toTrajectory_ofLevels :
    (ofLevels h lev hlev ℓ v hvper hv hfloer o g ho₀ ho₁ hg₀ hg₁ hstart hend hv₀ hv₁ Z P hZP R U
      hU hβ hne).toTrajectory.energy =
      ∑ i, ((∫ z in univ ×ˢ Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (ℓ (lev i).1 (lev i).2)) (v (lev i).1 (lev i).2) z) +
        ∑ z ∈ Z (lev i).1 (lev i).2 ∪ P i, ∑ X,
          ω.energy (σ.J ((ℓ (lev i).1 (lev i).2).curve z.1)) OnePoint.almostComplexStructure
            (complexCurveOrientation ℂ (OnePoint ℂ)) (U i z X)) := by
  rw [energy_toTrajectory, Finset.sum_add_distrib, Fintype.sum_sigma]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  -- the energies of the spheres of the tree `R i w` at a point `w` of the strip
  let G (w : ℝ × ℝ) : ℝ := ∑ X, ω.energy (σ.J ((ℓ (lev i).1 (lev i).2).curve w.1))
    OnePoint.almostComplexStructure (complexCurveOrientation ℂ (OnePoint ℂ)) (U i w X)
  -- The tree and the spheres of the limit at a point `y` are those at `(y.1, t)`, `t` the
  -- representative of `y.2` in `[0, 1)`. This holds by the definition of `ofLevels`, which
  -- `tree_ofLevels` and `sphere_ofLevels` cannot rewrite under the dependent sum over the tree.
  refine (Finset.sum_coe_sort _ fun y : ℝ × AddCircle (1 : ℝ) ↦
    G (y.1, AddCircle.equivIco 1 0 y.2)).trans ?_
  exact Finset.sum_image_mk_addCircle_equivIco (c := (0 : ℝ))
    (fun z hz ↦ by simpa using (hZP i hz).2) G

end Reading

end BubblingLimit

end SymplecticGeometry.Floer

end
