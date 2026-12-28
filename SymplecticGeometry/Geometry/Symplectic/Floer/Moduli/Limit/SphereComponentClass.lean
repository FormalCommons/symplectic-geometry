/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Class
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereSum
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Parent
public import TauCeti.Combinatorics.DepthFirstForest.Basic
import SymplecticGeometry.Combinatorics.ParentForest

/-!
# The spherical classes of the sphere components of a sequence of trajectories

Let `x ν` be Floer trajectories whose sphere components have a fixed combinatorial type, a forest
`Fin k` with parent map `p`, each component `a` with a limit `L a`
(`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit`) and a tree of spheres `u a` of that
limit, and let the root components be placed on levels `i a : Fin N` at points `(s₀ a, t₀ a)`.
Let trees of spheres `U j z` sit at the points `z` of finite sets `Z j ∪ P j` of the strips of
the levels, where `Z j` are the bubbling points of the limit cylinders, with trees `V j z` of the
limit cylinders at the points of `Z j`, and suppose that the spheres are related as
`Trajectory.exists_pos_forall_exists_strictMono_tendsto_sum_isAncestor_and_bubbleLevelTree`
(`Limit/SphereComponentTrees.lean`) relates them, by `SymplecticGeometry.Floer.HasSphereSum`.
This file shows that, when the gaps of the `L a` are below a threshold on the simplex, for all
large `ν` the spherical classes of the sphere components of `x ν` add up to

`∑ j, (∑ z ∈ Z j ∪ P j, classes of the spheres U j z - ∑ z ∈ Z j, classes of the spheres V j z)`.

This is the form in which the identity can be added to that of the cylinders
(`Limit/ChainClass.lean`), whose right side is minus the classes of the spheres of the trees of
the limit cylinders at their bubbling points; the points `Z j ∪ P j` are those of the energy
identity `Trajectory.tendsto_energy_of_chain_of_bubbleLevelTree`
(`Limit/TrajectoryEnergyLimit.lean`).

## Proof

For each component, `Trajectory.exists_pos_forall_eventually_sphericalClass_sphereMap_eq_sum`
(`Limit/SphereBubbleTree/Class.lean`) gives its class as the sum of the classes of the spheres of
its tree, for all large `ν`; there are finitely many components. The sum over the components
splits over the roots (`SymplecticGeometry.sum_eq_sum_parent_eq_none_sum_isAncestor`), and the
roots are grouped by their level and point (`Finset.sum_eq_sum_sum_filter_coe_eq_of_eq_zero`).
The `HasSphereSum` clauses, applied to the spherical class, which vanishes on constant maps
(`SymplecticGeometry.sphericalClass_const`), give the groups at the points of `Z j ∪ P j`, and
say that the other roots contribute `0`. The grouping of the roots follows the proof of
`Trajectory.tendsto_energy_of_chain_of_bubbleLevelTree`.

## Main results

* `Finset.sum_eq_sum_sum_filter_coe_eq_of_eq_zero`: a sum over points with levels and points of
  `ℝ × AddCircle 1` as a sum over the levels and finitely many points of their strips.
* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_eventually_sum_sphericalClass_sphereMap`:
  the class identity.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1, on how the homology class passes to the limit.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter Function Set
open scoped Manifold TauCeti.ComplexManifold

open Classical in
/-- Let the points `a ∈ s` have levels `i a : Fin N` and points `(s₀ a, t₀ a)` of
`ℝ × AddCircle 1`, and let `Q j` be finite sets of the strip `ℝ × [0, 1)`. If `G` vanishes at
every `a ∈ s` whose point, read in the strip, is not in `Q (i a)`, then the sum of `G` over `s` is
the sum over the levels `j` and the points `z ∈ Q j` of the sums of `G` over the `a ∈ s` on the
level `j` at `z`. -/
theorem Finset.sum_eq_sum_sum_filter_coe_eq_of_eq_zero {α β : Type*} [AddCommMonoid β] {N : ℕ}
    (s : Finset α) (i : α → Fin N) (s₀ : α → ℝ) (t₀ : α → AddCircle (1 : ℝ))
    {Q : Fin N → Finset (ℝ × ℝ)} (hQ : ∀ j, (Q j : Set (ℝ × ℝ)) ⊆ Set.univ ×ˢ Set.Ico 0 1)
    (G : α → β) (hG : ∀ a ∈ s, (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ Q (i a) → G a = 0) :
    ∑ a ∈ s, G a = ∑ j, ∑ z ∈ Q j, ∑ a ∈ s with i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2, G a := by
  set r : α → ℝ × ℝ := fun a ↦ (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ))
  -- At a point of the strip, the points that fall there are those placed there by `r`.
  have hfilt (j : Fin N) (z : ℝ × ℝ) (hz : z ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1) :
      s.filter (fun a ↦ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2) =
        (s.filter fun a ↦ i a = j).filter (r · = z) := by
    have hz2 : z.2 ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hz.2
    refine Finset.ext fun a ↦ ?_
    simp only [Finset.mem_filter, r, Prod.ext_iff]
    constructor
    · rintro ⟨ha, h2, h3, h4⟩
      exact ⟨⟨ha, h2⟩, h3, by rw [h4, AddCircle.equivIco_coe_of_mem hz2]⟩
    · rintro ⟨⟨ha, h2⟩, h3, h4⟩
      exact ⟨ha, h2, h3, by rw [← h4, AddCircle.coe_equivIco]⟩
  -- On one level, the groups at the points of `Q j` hold every point where `G` does not vanish.
  have hlevel (j : Fin N) :
      ∑ z ∈ Q j, ∑ a ∈ s with i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2, G a =
        ∑ a ∈ s with i a = j, G a := by
    rw [Finset.sum_congr rfl fun z hz ↦ by rw [hfilt j z (hQ j hz)],
      Finset.sum_fiberwise_eq_sum_filter, ← Finset.sum_filter_add_sum_filter_not
        (s.filter fun a ↦ i a = j) (r · ∈ Q j),
      Finset.sum_eq_zero (s := Finset.filter (r · ∉ Q j) _), add_zero]
    intro a ha
    simp only [Finset.mem_filter] at ha
    obtain ⟨⟨ha, rfl⟩, hQa⟩ := ha
    exact hG a ha hQa
  simp only [hlevel]
  exact (Finset.sum_fiberwise s i G).symm

namespace SymplecticGeometry.Floer.Trajectory

open TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
/-- **The spherical classes of the sphere components of a sequence of trajectories, from the
trees of their limits.** Let `σ` be a family of Floer data over the simplex and `e : M → F` an
injective `C¹` map. There is a positive function `δ₀` on the simplex with the following property.

Let `x ν` be trajectories of type `(σ, γx, γy, β)`, `f ν` equivalences between `Fin k` and their
sphere components carrying a parent map `p` to the parent map of the components, `g ν a`
diffeomorphisms of the Riemann sphere, pseudoholomorphic for its complex structure, and `L a`
limits of the components `f ν a` read through `g ν a`, with gaps `η a < δ₀ (L a).b₀`, that do not
bubble at `∞`, with trees of spheres `(S a, u a)` (`IsBubbleLevelTreeOf`). Let the components
`a` have levels `i a : Fin N` and points `(s₀ a, t₀ a)`. Let `Z j` be finite sets of the strip
`ℝ × [0, 1)`, and `P j` finite sets of the strip off `Z j`. At each `z`, let `U j z` be the
spheres of a tree `R j z`, continuous at the points of `Z j ∪ P j`, and at each `z ∈ Z j` let
`V j z` be a finite family of continuous spheres. Writing `A j z` for the set of root components
`a` with `i a = j`, `s₀ a = z.1` and `t₀ a` the class of `z.2`, suppose that, for every function
`φ` on maps of the sphere that vanishes on constant maps (`HasSphereSum`):

* at `z ∈ Z j`, the sum of `φ` over the spheres `U j z` is its sum over the spheres `V j z` plus
  its sums over the spheres `u d` of the `a ∈ A j z` and of their descendants `d`;
* at `z ∈ P j`, the sum of `φ` over the spheres `U j z` is its sums over the spheres `u d` of the
  `a ∈ A j z` and of their descendants `d`;
* for every root component `a` whose point `(s₀ a, t)`, `t` the representative in `[0, 1)` of
  `t₀ a`, lies neither in `Z (i a)` nor in `P (i a)`, the sums of `φ` over the spheres `u d` of `a`
  and of its descendants `d` add up to `0`.

Then, for all large `ν`, the sum of the spherical classes of the sphere components of `x ν` is
the sum over the levels `j` of the classes of the spheres `U j z` at the points of `Z j ∪ P j`
minus the classes of the spheres `V j z` at the points of `Z j`.

All this is what
`exists_pos_forall_exists_strictMono_tendsto_sum_isAncestor_and_bubbleLevelTree`
(`Limit/SphereComponentTrees.lean`) gives for `x ∘ ψ`, with `δ₀` as its threshold `θ`, the trees
`T` of the limit cylinders at the bubbling points as `V`, and as `P j` the points off `Z j` of the
root components on the level `j` at which it gives a tree. -/
theorem exists_pos_forall_eventually_sum_sphericalClass_sphereMap
    (σ : JHSimplex ω n) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
        ⦃γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
        ⦃β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)⦄
        (x : ℕ → Trajectory σ γx γy β) ⦃k : ℕ⦄ ⦃p : Fin k → Option (Fin k)⦄
        (f : ∀ ν, Fin k ≃ {v // v ∉ range (x ν).domain.cylinders}),
        (∀ ν a, (x ν).domain.parent (f ν a) = (p a).map (f ν)) →
        ∀ (g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ),
        (∀ ν a, IsPseudoholomorphic OnePoint.almostComplexStructure
          OnePoint.almostComplexStructure (g ν a)) →
        ∀ ⦃δ : ℝ⦄ (η : Fin k → ℝ)
          (L : ∀ a, SphereBubbleTreeLimit e δ (η a) x (fun ν ↦ f ν a) (fun ν ↦ g ν a)),
        (∀ a, η a < δ₀ (L a).b₀) → (∀ a, (0 : ℝ × ℝ) ∉ (L a).atInfty.Z) →
        ∀ (S : Fin k → BubbleLevelTree 0) (u : ∀ d, (S d).ι → OnePoint ℂ → M)
          (hSu : ∀ d, (L d).IsBubbleLevelTreeOf (S d) (u d))
          ⦃N : ℕ⦄ (i : Fin k → Fin N) (s₀ : Fin k → ℝ) (t₀ : Fin k → AddCircle (1 : ℝ))
          (Z P : Fin N → Finset (ℝ × ℝ)), (∀ j, (Z j : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) →
        ∀ (R : Fin N → ℝ × ℝ → BubbleLevelTree 0) (U : ∀ j z, (R j z).ι → OnePoint ℂ → M)
          (hU : ∀ j, ∀ z ∈ Z j ∪ P j, ∀ X, Continuous (U j z X))
          ⦃κ : ∀ j, Z j → Type⦄ [∀ j z, Fintype (κ j z)] (V : ∀ j z, κ j z → OnePoint ℂ → M)
          (hV : ∀ j z q, Continuous (V j z q)),
        (∀ j (z : Z j), HasSphereSum.{0} (U j z) fun φ ↦ ∑ q, φ (V j z q) +
          ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.val.1 ∧ t₀ a = z.val.2,
            ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) →
        (∀ j, ∀ z ∈ P j, z ∈ univ ×ˢ Ico 0 1 ∧ z ∉ Z j ∧
          HasSphereSum.{0} (U j z) fun φ ↦
            ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
              ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) →
        (∀ a, p a = none → (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ Z (i a) →
          (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ P (i a) →
          HasSphereSum.{0} (Empty.elim : Empty → OnePoint ℂ → M)
            fun φ ↦ ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) →
        ∀ᶠ ν in atTop, ∑ a, sphericalClass ((x ν).sphereMap (f ν a).property) =
          ∑ j, (∑ z : ↥(Z j ∪ P j), ∑ X, sphericalClass ⟨U j z X, hU j z z.property X⟩ -
            ∑ z : Z j, ∑ q, sphericalClass ⟨V j z q, hV j z q⟩) := by
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_eventually_sphericalClass_sphereMap_eq_sum σ he he_inj
  refine ⟨δ₀, hδ₀, fun γx γy β x k p f hp g hg δ η L hη hL0 S u hSu N i s₀ t₀ Z P hZ R U hU κ _
    V hV hRZ hP hroot ↦ ?_⟩
  -- The class of each component, for all large `ν`.
  have hcl (a : Fin k) := H (γx := fun _ ↦ γx) (γy := fun _ ↦ γy) (β := fun _ ↦ β) (x := x)
    (v := fun ν ↦ f ν a) (g := fun ν ↦ g ν a) (fun ν ↦ hg ν a) (L a) (hη a) (hL0 a) (hSu a)
  -- The spherical class, extended by `0` to the maps that are not continuous.
  set φ : (OnePoint ℂ → M) → sphericalClasses M 1 := fun w ↦
    if hw : Continuous w then sphericalClass ⟨w, hw⟩ else 0
  have hφ (w : OnePoint ℂ → M) (hw : Continuous w) : sphericalClass ⟨w, hw⟩ = φ w :=
    by simp only [φ, hw, dite_true]
  have hφ0 (m : M) : φ (fun _ ↦ m) = 0 :=
    (hφ _ continuous_const).symm.trans (sphericalClass_const m)
  -- `p` has no cycles, since `f 0` carries it to the parent map of a trajectory.
  have hwf : WellFounded fun a b : Fin k ↦ p a = some b :=
    Subrelation.wf (fun {a b} h ↦ by simp only [InvImage]; rw [hp, h, Option.map_some])
      (InvImage.wf (f 0) (x 0).domain.wellFounded_parent)
  have hdisj (j : Fin N) : Disjoint (Z j) (P j) :=
    Finset.disjoint_right.2 fun z hz ↦ (hP j z hz).2.1
  -- On one level, the classes of the trees at `Z j ∪ P j` are those of the trees `V` and of the
  -- root components that fall at those points with their descendants.
  have hlevel (j : Fin N) :
      ∑ z : ↥(Z j ∪ P j), ∑ X, sphericalClass ⟨U j z X, hU j z z.property X⟩ =
        ∑ z : Z j, ∑ q, sphericalClass ⟨V j z q, hV j z q⟩ +
          ∑ z ∈ Z j ∪ P j, ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
            ∑ d with IsAncestor p a d, ∑ c, φ (u d c) := by
    calc ∑ z : ↥(Z j ∪ P j), ∑ X, sphericalClass ⟨U j z X, hU j z z.property X⟩
        = ∑ z ∈ Z j ∪ P j, ∑ X, φ (U j z X) := by
          rw [← Finset.sum_coe_sort (Z j ∪ P j)]
          exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun X _ ↦ hφ _ _
      _ = ∑ z : Z j, ∑ X, φ (U j z X) + ∑ z ∈ P j, ∑ X, φ (U j z X) := by
          rw [Finset.sum_union (hdisj j), ← Finset.sum_coe_sort (Z j)]
      _ = ∑ z : Z j, (∑ q, φ (V j z q) +
            ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.val.1 ∧ t₀ a = z.val.2,
              ∑ d with IsAncestor p a d, ∑ c, φ (u d c)) +
          ∑ z ∈ P j, ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2,
            ∑ d with IsAncestor p a d, ∑ c, φ (u d c) := by
          congr 1
          · exact Finset.sum_congr rfl fun z _ ↦ (hRZ j z).sum_eq φ hφ0
          · exact Finset.sum_congr rfl fun z hz ↦ (hP j z hz).2.2.sum_eq φ hφ0
      _ = _ := by
          rw [Finset.sum_add_distrib, add_assoc, Finset.sum_union (hdisj j),
            ← Finset.sum_coe_sort (Z j) (fun z ↦ ∑ a with p a = none ∧ i a = j ∧ s₀ a = z.1 ∧
              t₀ a = z.2, ∑ d with IsAncestor p a d, ∑ c, φ (u d c))]
          congr 1
          exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun q _ ↦ (hφ _ _).symm
  filter_upwards [eventually_all.2 hcl] with ν hν
  simp only [hlevel, add_sub_cancel_left]
  rw [Finset.sum_congr rfl fun a _ ↦ (hν a).trans
      (Finset.sum_congr rfl fun c _ ↦ hφ (u a c) ((hSu a).contMDiff c).continuous),
    sum_eq_sum_parent_eq_none_sum_isAncestor hwf,
    Finset.sum_eq_sum_sum_filter_coe_eq_of_eq_zero _ i s₀ t₀ (Q := fun j ↦ Z j ∪ P j) ?_ _ ?_]
  · simp only [Finset.filter_filter]
  · intro j z hz
    rcases Finset.mem_union.1 hz with hz | hz
    exacts [hZ j hz, (hP j z hz).1]
  · intro a ha haQ
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_union, not_or] at haQ
    exact (hroot a ha.2 haQ.1 haQ.2).eq_zero_of_isEmpty φ hφ0

end SymplecticGeometry.Floer.Trajectory

end
