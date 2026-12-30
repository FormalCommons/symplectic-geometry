/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreePseudoholomorphic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Levels
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum

/-!
# The points and the trees of the levels of a bubbling limit

`Trajectory.exists_pos_forall_nonempty_sphereComponentTrees`
(`Limit/SphereComponentTrees.lean`) describes, point by point, what the limit of a sequence of
Floer trajectories holds on each of its levels `j`: at a bubbling point `z ∈ Z j` of the limit
cylinder, a tree `T` of spheres of the shifted cylinders and a merged tree `R` of spheres `U`; at
a point off `Z j`, either such a merged tree, or the vanishing of the energies of the root
components that fall there and of their descendants, whose spheres are then all constant.

This file turns those clauses, for fixed data, into the data that a bubbling limit is built from:
the trees `T j z` at the points of `Z j`; for each level `j`, a finite set `P j` of points of the
strip `ℝ × [0, 1)` off `Z j`; and the trees `R j z` with their spheres `U j z` at the points of
`Z j ∪ P j`. A root component `a` is read at the point `(s₀ a, t)` of the strip, `t` the
representative of `t₀ a` in `[0, 1)`. Its conclusion is in the form of the hypotheses of

* `Trajectory.tendsto_energy_of_chain_of_bubbleLevelTree` (`Limit/TrajectoryEnergyLimit.lean`):
  `hRZ`, `hP` and `hroot`;
* `BubblingLimit.ofLevels` (`Limit/BubblingLimit/OfLevels.lean`): `hZP`, and `hU` at the points
  of `P j`; at a point `z` of `Z j`, the root sphere of `R j z` takes at `∞` the value
  `(T j z).sphere (T j z).root ∞`, the limit of `v j` at `z`.

Every root component `a` that lies neither on a point of `Z (i a)` nor on one of `P (i a)` has,
with its descendants, total energy `0`.

Whatever further property the clauses give of the tree at a point, such as the source of each of
its levels in `SphereComponentTrees`, is carried to the tree `R j z` chosen there: the theorem
takes it as predicates `LZ` and `LP` of the trees, and concludes them for every `R j z`.

The conclusion also identifies the non-constant spheres of `U j z`, one to one and with the same
maps, with those of `T j z` and of the spheres of the root components at `z` and of their
descendants (`SymplecticGeometry.Floer.HasSameSpheres`); those of a root component on no such
point, and of its descendants, are all constant. The three `HasSphereSum` hypotheses of
`Trajectory.exists_pos_forall_val_vsub_chain_eq_neg_sum_sphericalClass`
(`Limit/BubblingLimit/Class.lean`) follow from these by `HasSameSpheres.hasSphereSum`.

## Main results

* `Trajectory.exists_bubbleTreeSpheres_finset_bubbleLevelTree_of_forall_mem`: the trees `T`, the
  points `P` and the trees `R`, `U` of the levels, with the identification of the non-constant
  spheres of each `U j z` and the properties `LZ`, `LP` that the hypotheses give of its tree.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function OnePoint Set Topology
open SymplecticGeometry (complexCurveOrientation IsConvergentRoot)
open TauCeti (SmoothTwoForm IsAncestor)

namespace SymplecticGeometry.Floer

/-- **The points of the levels at which trees are given.** Let `Z j` be finite sets of points of
the levels `j : Fin N`, and let `p` be a forest on `Fin k` whose roots `a` lie on the levels `i a`
at the points `(s₀ a, t₀ a)` of `ℝ × ℝ/ℤ`. Suppose that data `QZ j z` are given at every point
`z ∈ Z j`, and that at every point `z` off `Z j` (read in `ℝ × [0, 1)`) either data `QP j z` are
given or every root placed at `z` satisfies `V`.

Then there are finite sets `P j` of points of `ℝ × [0, 1)` off `Z j` and a choice of data that
satisfies `QZ j z` at the points of `Z j` and `QP j z` at the points of `P j`, such that every
root placed neither at a point of `Z (i a)` nor at one of `P (i a)` satisfies `V`. -/
theorem exists_finset_of_forall_notMem {N k : ℕ} {G : Type*} {H : G → Type*}
    {Z : Fin N → Finset (ℝ × ℝ)} {p : Fin k → Option (Fin k)} {i : Fin k → Fin N}
    {s₀ : Fin k → ℝ} {t₀ : Fin k → AddCircle (1 : ℝ)} {QZ : ∀ j, ∀ z ∈ Z j, ∀ g, H g → Prop}
    {QP : Fin N → ℝ × ℝ → ∀ g, H g → Prop} {V : Fin k → Prop}
    (hne : Fin N → Nonempty (Σ g, H g)) (hB : ∀ j z (hz : z ∈ Z j), ∃ g h, QZ j z hz g h)
    (hN : ∀ j (z : ℝ × ℝ), (z.1, Int.fract z.2) ∉ Z j →
      (∃ g h, QP j z g h) ∨ ∀ a, p a = none → i a = j → s₀ a = z.1 → t₀ a = z.2 → V a) :
    ∃ (P : Fin N → Finset (ℝ × ℝ)) (g : Fin N → ℝ × ℝ → G) (h : ∀ j z, H (g j z)),
      (∀ j z (hz : z ∈ Z j), QZ j z hz (g j z) (h j z)) ∧
      (∀ j, ∀ z ∈ P j, z ∈ univ ×ˢ Ico 0 1 ∧ z ∉ Z j ∧ QP j z (g j z) (h j z)) ∧
      ∀ a, p a = none → (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ Z (i a) →
        (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ P (i a) → V a := by
  classical
  -- The point of the strip `ℝ × [0, 1)` of a root.
  set pt : Fin k → ℝ × ℝ := fun a ↦ (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ))
  have hpt_mem (a : Fin k) : (pt a).2 ∈ Ico (0 : ℝ) 1 := by
    simpa using (AddCircle.equivIco 1 0 (t₀ a)).property
  -- At each point, data for `QZ` on `Z j`, and for `QP` off `Z j` wherever there are some.
  have H' (j : Fin N) (z : ℝ × ℝ) : ∃ g h, (∀ hz : z ∈ Z j, QZ j z hz g h) ∧
      (z ∉ Z j → (∃ g h, QP j z g h) → QP j z g h) := by
    by_cases hz : z ∈ Z j
    · obtain ⟨g, h, hq⟩ := hB j z hz
      exact ⟨g, h, fun _ ↦ hq, fun h' ↦ (h' hz).elim⟩
    by_cases hq : ∃ g h, QP j z g h
    · obtain ⟨g, h, hq⟩ := hq
      exact ⟨g, h, fun h' ↦ (hz h').elim, fun _ _ ↦ hq⟩
    · obtain ⟨⟨g, h⟩⟩ := hne j
      exact ⟨g, h, fun h' ↦ (hz h').elim, fun _ h' ↦ (hq h').elim⟩
  choose g h hg using H'
  refine ⟨fun j ↦ {a | p a = none ∧ i a = j ∧ pt a ∉ Z j ∧ ∃ g h, QP j (pt a) g h}.toFinset.image
    pt, g, h, fun j z hz ↦ (hg j z).1 hz, fun j z hz ↦ ?_, fun a ha haZ haP ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨-, rfl, haZ, hq⟩ := Set.mem_toFinset.1 ha
    exact ⟨⟨mem_univ _, hpt_mem a⟩, haZ, (hg _ _).2 haZ hq⟩
  · have hq : ¬∃ g h, QP (i a) (pt a) g h := fun hq ↦
      haP (Finset.mem_image.2 ⟨a, Set.mem_toFinset.2 ⟨ha, rfl, haZ, hq⟩, rfl⟩)
    have hfr : ((pt a).1, Int.fract (pt a).2) = pt a := by
      rw [Int.fract_eq_self.2 (hpt_mem a)]
    exact (hN (i a) (pt a) (by rwa [hfr])).resolve_left hq a ha rfl rfl
      AddCircle.coe_equivIco.symm

namespace Trajectory

open TauCeti
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F]
  {σ : JHSimplex ω n} {e : M → F}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

open Classical in
/-- **The points and the trees of the levels of a bubbling limit.** Take levels `j : Fin N`
of a sequence of trajectories `x (ψ ν)`, with limit cylinders `v j` over flow lines `ℓ j`,
bubbling points `Z j ⊆ ℝ × [0, 1)` with masses `m j`, gaps `η' j`, and a forest `p` of sphere
components on the levels `i a` at the points `(s₀ a, t₀ a)`, with numbers `D d` and spheres
`u d`. Suppose that, at every point `z` of `Z j`, there are a tree `T` of spheres of the shifted
cylinders and a tree `R` of spheres `U` as below that also satisfy `LZ j z T R U` (`hB`), and
that at every point `z` off `Z j` either there is a tree `R` of spheres `U` as below that also
satisfies `LP j z R U`, or the roots at `z` are as in the last item below (`hN`). The fields
`SphereComponentTrees.exists_of_mem` and `SphereComponentTrees.of_notMem` have this form, with
`D d` in place of `(L d).totalEnergy` and with `LZ` and `LP` the sources of the levels of `R`
that they give; a `SphereComponentTrees` is what `exists_pos_forall_nonempty_sphereComponentTrees`
gives.
Write `A j z` for the roots `a` with `i a = j`, `s₀ a = z.1` and `t₀ a` the class of
`z.2`.

Then there are trees `T j z` of spheres of the shifted cylinders at the points `z` of `Z j`,
`η' j`-balanced, stable, attached, with `v j` tending at `z` to the value at `∞` of their root
sphere (`SmoothTwoForm.BubbleTreeSpheres.IsBubblingTree`); finite sets `P j ⊆ ℝ × [0, 1)`
disjoint from `Z j`; and trees `R j z` with spheres `U j z` such that:

* at `z ∈ Z j`, `R j z` is a stable tree of pseudoholomorphic spheres whose root sphere takes the
  value of the root of `T j z` at `∞`, of energy `m j z + ∑ a ∈ A j z, ∑ d ≥ a, D d`, and whose
  non-constant spheres are, one to one and with the same maps, those of `T j z` and of the `u d`,
  `a ∈ A j z`, `d ≥ a`;
* at `z ∈ P j`, `R j z` is a stable tree of pseudoholomorphic spheres whose root sphere takes the
  value `v j z` at `∞`, of energy `∑ a ∈ A j z, ∑ d ≥ a, D d`, and whose non-constant spheres
  are, one to one and with the same maps, those of the `u d`, `a ∈ A j z`, `d ≥ a`;
* a root `a` placed on no point of `Z (i a) ∪ P (i a)` has `∑ d ≥ a, D d = 0`, and the spheres
  `u d`, `d ≥ a`, are constant;
* `LZ j z (T j z) (R j z) (U j z)` holds at `z ∈ Z j`, and `LP j z (R j z) (U j z)` at `z ∈ P j`.

The conclusion repeats some of these facts, so that each of its clauses but the last five is a
hypothesis of `tendsto_energy_of_chain_of_bubbleLevelTree` or of `BubblingLimit.ofLevels` in the
form that they take it. The next three state the identification of the spheres, and the last two
carry `LZ` and `LP`. -/
theorem exists_bubbleTreeSpheres_finset_bubbleLevelTree_of_forall_mem
    {x : ℕ → Trajectory σ γx γy β} {ψ : ℕ → ℕ} {N : ℕ}
    {c : ∀ ν, Fin N → Fin ((x ν).domain.length + 1)} {τ : ℕ → Fin N → ℝ}
    {ℓ : Fin N → SimplexFlowLine n} {Z : Fin N → Finset (ℝ × ℝ)} {v : Fin N → ℝ × ℝ → M}
    {m : Fin N → ℝ × ℝ → ℝ} {η' : Fin N → ℝ} {k : ℕ} {p : Fin k → Option (Fin k)}
    {i : Fin k → Fin N} {s₀ : Fin k → ℝ} {t₀ : Fin k → AddCircle (1 : ℝ)} {D : Fin k → ℝ}
    {κ : Fin k → Type} {u : ∀ d, κ d → OnePoint ℂ → M}
    {LZ : ∀ j, ∀ z ∈ Z j, SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
        (fun ν w ↦ σ.flowLineHamiltonian ((x (ψ ν)).flowLine (c (ψ ν) j))
          (τ (ψ ν) j + w.1, w.2))
        (σ.J ((ℓ j).curve z.1)) e
        (fun ν w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2))
        (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m j z) →
      ∀ R : BubbleLevelTree 0, (R.ι → OnePoint ℂ → M) → Prop}
    {LP : Fin N → ℝ × ℝ → ∀ R : BubbleLevelTree 0, (R.ι → OnePoint ℂ → M) → Prop}
    (hZ : ∀ j, (Z j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    (hB : ∀ j z (hz : z ∈ Z j), ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
        (fun ν w ↦ σ.flowLineHamiltonian ((x (ψ ν)).flowLine (c (ψ ν) j))
          (τ (ψ ν) j + w.1, w.2))
        (σ.J ((ℓ j).curve z.1)) e
        (fun ν w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2))
        (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (m j z),
      T.IsBubblingTree (η' j) (v j) ∧
      ∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
      R.IsStablePseudoholomorphic (σ.J ((ℓ j).curve z.1)) U (T.sphere T.root ∞) ∧
      ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
          OnePoint.almostComplexStructure
          (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
        m j z + ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
          ∑ d with IsAncestor p a d, D d ∧
      HasSameSpheres U (Sum.elim T.sphere (Sigma.uncurry
        fun a : {a // p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2} ↦
          Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d)) ∧
      LZ j z hz T R U)
    (hN : ∀ j (z : ℝ × ℝ), (z.1, Int.fract z.2) ∉ Z j →
      (∃ (R : BubbleLevelTree 0) (U : R.ι → OnePoint ℂ → M),
        R.IsStablePseudoholomorphic (σ.J ((ℓ j).curve z.1)) U (v j z) ∧
        ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
            OnePoint.almostComplexStructure
            (complexCurveOrientation ℂ (OnePoint ℂ)) (U X) =
          ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
            ∑ d with IsAncestor p a d, D d ∧
        HasSameSpheres U (Sigma.uncurry
          fun a : {a // p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2} ↦
            Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d) ∧
        LP j z R U) ∨
      ∀ a, p a = none → i a = j → s₀ a = z.1 → t₀ a = z.2 →
        ∑ d with IsAncestor p a d, D d = 0 ∧
        ∀ d, IsAncestor p a d → ∀ c, ∃ m, u d c = fun _ ↦ m) :
    ∃ (T : ∀ j, ∀ z : Z j, SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0)
        (fun ν w ↦ σ.flowLineHamiltonian ((x (ψ ν)).flowLine (c (ψ ν) j))
          (τ (ψ ν) j + w.1, w.2))
        (σ.J ((ℓ j).curve z.val.1)) e
        (fun ν w ↦ (x (ψ ν)).cylinderMap (c (ψ ν) j) (τ (ψ ν) j + w.1, w.2))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (m j z.val))
      (P : Fin N → Finset (ℝ × ℝ)) (R : Fin N → ℝ × ℝ → BubbleLevelTree 0)
      (U : ∀ j z, (R j z).ι → OnePoint ℂ → M),
      -- The trees of spheres of the shifted cylinders at the bubbling points.
      (∀ j z, (T j z).IsBubblingTree (η' j) (v j)) ∧
      -- The points of the levels, and the trees there, as `BubblingLimit.ofLevels` takes them.
      (∀ j, ((Z j ∪ P j : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) ∧
      (∀ j (z : Z j), (R j z).IsStablePseudoholomorphic (σ.J ((ℓ j).curve z.val.1)) (U j z)
        ((T j z).sphere (T j z).root ∞)) ∧
      (∀ j, ∀ z ∈ P j, (R j z).IsStablePseudoholomorphic (σ.J ((ℓ j).curve z.1)) (U j z)
        (v j z)) ∧
      -- The energies, as `tendsto_energy_of_chain_of_bubbleLevelTree` takes them.
      (∀ j, ∀ z ∈ Z j, ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
          OnePoint.almostComplexStructure (complexCurveOrientation ℂ (OnePoint ℂ)) (U j z X) =
        m j z + ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
          ∑ d with IsAncestor p a d, D d) ∧
      (∀ j, ∀ z ∈ P j, z ∈ univ ×ˢ Ico 0 1 ∧ z ∉ Z j ∧ ∑ X, ω.energy (σ.J ((ℓ j).curve z.1))
          OnePoint.almostComplexStructure (complexCurveOrientation ℂ (OnePoint ℂ)) (U j z X) =
        ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2, ∑ d with IsAncestor p a d, D d) ∧
      (∀ a, p a = none → (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ Z (i a) →
        (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ P (i a) →
        ∑ d with IsAncestor p a d, D d = 0) ∧
      -- The non-constant spheres of the trees `R j z`: those of `T j z` at a point of `Z j`, and
      -- those of the `u d` of the roots there and their descendants.
      (∀ j (z : Z j), HasSameSpheres (U j z) (Sum.elim (T j z).sphere (Sigma.uncurry
        fun a : {a // p a = none ∧ i a = j ∧ s₀ a = z.val.1 ∧ t₀ a = z.val.2} ↦
          Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d))) ∧
      (∀ j, ∀ z ∈ P j, HasSameSpheres (U j z) (Sigma.uncurry
        fun a : {a // p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2} ↦
          Sigma.uncurry fun d : {d // IsAncestor p a.val d} ↦ u d)) ∧
      (∀ a, p a = none → (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ Z (i a) →
        (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ P (i a) →
        ∀ d, IsAncestor p a d → ∀ c, ∃ m, u d c = fun _ ↦ m) ∧
      -- What `hB` and `hN` say beyond this of the trees at the points of `Z j` and `P j`, such
      -- as where their levels come from.
      (∀ j (z : Z j), LZ j z z.property (T j z) (R j z) (U j z)) ∧
      ∀ j, ∀ z ∈ P j, LP j z (R j z) (U j z) := by
  choose T hT using hB
  obtain ⟨P, R, U, hRZ, hP, hroot⟩ := exists_finset_of_forall_notMem
    (H := fun R : BubbleLevelTree 0 ↦ R.ι → OnePoint ℂ → M)
    (fun j ↦ ⟨⟨BubbleLevelTree.single 0, fun _ _ ↦ v j 0⟩⟩) (fun j z hz ↦ (hT j z hz).2) hN
  refine ⟨fun j z ↦ T j z z.property, P, R, U, fun j z ↦ (hT j z z.property).1,
    fun j ↦ ?_, fun j z ↦ (hRZ j z z.property).1,
    fun j z hz ↦ (hP j z hz).2.2.1, fun j z hz ↦ (hRZ j z hz).2.1,
    fun j z hz ↦ ⟨(hP j z hz).1, (hP j z hz).2.1, (hP j z hz).2.2.2.1⟩,
    fun a ha haZ haP ↦ (hroot a ha haZ haP).1, fun j z ↦ (hRZ j z z.property).2.2.1,
    fun j z hz ↦ (hP j z hz).2.2.2.2.1, fun a ha haZ haP ↦ (hroot a ha haZ haP).2,
    fun j z ↦ (hRZ j z z.property).2.2.2, fun j z hz ↦ (hP j z hz).2.2.2.2.2⟩
  rw [Finset.coe_union, Set.union_subset_iff]
  exact ⟨hZ j, fun z hz ↦ (hP j z hz).1⟩

end Trajectory

end SymplecticGeometry.Floer

end
