/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Graft
import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.Reparametrization
import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.DiscClass
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Uniform
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Geometry.Manifold.LocallyEquiconnected

/-!
# The spherical class of a sphere component is that of the tree of spheres of its limit

Let `L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x v g` be the limit of
the sphere components `v k` of Floer trajectories `x k`, read through diffeomorphisms `g k` of the
Riemann sphere that are pseudoholomorphic for its complex structure, and suppose that `L` does
not bubble at `∞`. Let `(T, u)` be a tree of spheres of `L` with its trees at the bubbling points
(`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf`). This file shows
that, when the gap `η` of `L` is below a threshold that depends only on the limit point `L.b₀` of
the simplex, the sphere map `(x k).sphereMap (v k).property` has, for all large `k`, the spherical
class `∑ a, sphericalClass (u a)`. The threshold is that of the neck bounds of `NeckUniform.lean`
for the structure `σ.J L.b₀`. This is no restriction on which limits exist: in the namespace
`SymplecticGeometry.Floer.Trajectory`, in
`exists_pos_forall_exists_forall_le_exists_strictMono_sphereBubbleTreeLimit`
the limit point is chosen before the gap, which may then be taken as small as needed.

## Proof

This follows McDuff and Salamon's proof that the homology class is preserved under Gromov
convergence, [McDuffSalamon2012], Theorem 5.3.1. The induction down the tree is not done here:
it is in the statement for one disc, in the namespace `SymplecticGeometry.Floer.Trajectory`,
`exists_pos_forall_eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum`
(`DiscClass.lean`), which handles a whole tree of spheres at a bubbling point at once. This file
only treats the root:

1. The reparametrization `g k` is a holomorphic bijection of the Riemann sphere
   (`TauCeti.isPseudoholomorphic_ofComplexManifold_iff`), so it does
   not change the class (`SymplecticGeometry.sphericalClass_comp_of_mdifferentiable_of_injective`).
2. The maps `w k = (x k).sphereMap (v k).property ∘ g k` converge to `L.w₀` uniformly off small
   discs about the bubbling points of both charts
   (`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.tendstoUniformlyOn_compl_bubblingZ`).
   Those discs are balls for the sup norm of `ℝ × ℝ`; a ball of radius `ρ / 4` there lies in the
   ball of radius `ρ / 2` of `ℂ` (`TauCeti.norm_equivRealProdCLM_symm_le_two_mul`).
3. So, for small `ρ` and large `k`, the class of `w k` is that of `L.w₀` plus the classes of its
   disc pieces about the bubbling points of both charts
   (`SymplecticGeometry.exists_pos_sphericalClass_eq_add_sum_sphereCutDisc_spherePinch`); its
   hypothesis that the points of the two charts are distinct comes from the inversion mapping the
   punctured disc of radius `L.r⁻¹` outside the closed disc of radius `L.r`
   (`TauCeti.mapsTo_inv_ball_diff_singleton_compl_closedBall`).
4. Each disc piece has the sum of the classes of the spheres of the tree at its point
   (`DiscClass.lean`, with the trees of `IsBubbleLevelTreeOf.exists_affine` and
   `IsBubbleLevelTreeOf.exists_atInfty`), and the sum over the spheres of `T` splits in the same
   way (`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_eq`).

The equiconnecting map used for the pinching comes from Tau Ceti's
`Manifold.locallyEquiconnectedSpace`; the class does not depend on it.

## Main results

* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_eventually_sphericalClass_sphereMap_eq_sum`

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Complex Filter Function Metric OnePoint Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold
open SymplecticGeometry (sphericalClass sphereCutDisc spherePinch
  spherePinch_apply_coe_of_mem_sphere)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The class of a disc piece pinched to `c` on the annulus `ρ / 2 ≤ ‖y - z‖ ≤ ρ` and cut along
its middle circle depends on `c` only through its value: this lets the value of the limit sphere
at a bubbling point stand for the value at `∞` of the root sphere of the tree there. -/
private theorem sphericalClass_sphereCutDisc_spherePinch_congr {X : Type} [TopologicalSpace X]
    {W : Set (X × X)} {l : X × X → unitInterval → X} (h : IsEquiconnecting W l)
    (w : C(OnePoint ℂ, X)) (z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {c c' : X} (hc : c = c')
    (hw : ∀ y : ℂ, ρ / 2 ≤ ‖y - z‖ → ‖y - z‖ ≤ ρ → (w y, c) ∈ W)
    (hw' : ∀ y : ℂ, ρ / 2 ≤ ‖y - z‖ → ‖y - z‖ ≤ ρ → (w y, c') ∈ W) :
    sphericalClass (sphereCutDisc (spherePinch h w z (ρ / 2) ρ c hw) z ((ρ / 2 + ρ) / 2) c
        (by positivity) fun _ hy ↦ spherePinch_apply_coe_of_mem_sphere h w hw
          (half_lt_self hρ) hy) =
      sphericalClass (sphereCutDisc (spherePinch h w z (ρ / 2) ρ c' hw') z ((ρ / 2 + ρ) / 2) c'
        (by positivity) fun _ hy ↦ spherePinch_apply_coe_of_mem_sphere h w hw'
          (half_lt_self hρ) hy) := by
  subst hc
  rfl

/-- **The spherical class of a sphere component is that of the tree of spheres of its limit.**
Let `σ` be a family of Floer data over the simplex and `e : M → F` an injective `C¹` map. There
is a positive function `δ₀` on the simplex with the following property. Let `x k` be
trajectories, `v k` a sphere component of each, and `g k` diffeomorphisms of the Riemann sphere,
pseudoholomorphic for its complex structure. Let `L` be a `SphereBubbleTreeLimit` of the `v k`
read through the `g k`, with gap `η < δ₀ L.b₀`, that does not bubble at `∞`, and let `(T, u)` be
a tree of spheres of `L` with its trees at the bubbling points (`IsBubbleLevelTreeOf`). Then for
all large `k` the spherical class of the sphere map of `v k` is the sum of the spherical classes
of the spheres `u a`. -/
theorem exists_pos_forall_eventually_sphericalClass_sphereMap_eq_sum
    (σ : JHSimplex ω n) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
        ⦃γy : ℕ → periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
        ⦃β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))⦄
        ⦃x : ∀ k, Trajectory σ (γx k) (γy k) (β k)⦄
        ⦃v : ∀ k, {v // v ∉ range (x k).domain.cylinders}⦄
        ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
        (∀ k, IsPseudoholomorphic OnePoint.almostComplexStructure
          OnePoint.almostComplexStructure (g k)) →
        ∀ ⦃δ η : ℝ⦄ (L : SphereBubbleTreeLimit e δ η x v g), η < δ₀ L.b₀ →
        (0 : ℝ × ℝ) ∉ L.atInfty.Z →
        ∀ ⦃T : BubbleLevelTree 0⦄ ⦃u : T.ι → OnePoint ℂ → M⦄ (hT : L.IsBubbleLevelTreeOf T u),
        ∀ᶠ k in atTop, sphericalClass ((x k).sphereMap (v k).property) =
          ∑ a, sphericalClass ⟨u a, (hT.contMDiff a).continuous⟩ := by
  classical
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have := Manifold.locallyEquiconnectedSpace I M
  obtain ⟨W, l, h⟩ := LocallyEquiconnectedSpace.exists_isEquiconnecting (X := M)
  choose δ₀ hδ₀ hdisc using fun b : orderPolytope (Fin n) ↦
    exists_pos_forall_eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum σ he he_inj
      (σ.J b) h
  refine ⟨δ₀, hδ₀, fun γx γy β x v g hg δ η L hη hL T u hT ↦ ?_⟩
  -- The inversion `τ` of the Riemann sphere, which reads the chart at `∞`.
  set A : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) (by simp)
  set τ : C(OnePoint ℂ, OnePoint ℂ) := ⟨fun p ↦ A • p, continuous_const_smul A⟩
  have hτ : ∀ y : ℂ, τ y = invChart.symm y := fun y ↦ (invChart_symm_eq_smul y).symm
  -- The sphere maps read through `g k` have the same classes.
  set w : ℕ → C(OnePoint ℂ, M) := fun k ↦
    ((x k).sphereMap (v k).property).comp ⟨g k, (g k).continuous⟩
  have hw : ∀ k, sphericalClass ((x k).sphereMap (v k).property) = sphericalClass (w k) :=
    fun k ↦ (sphericalClass_comp_of_mdifferentiable_of_injective
      (isPseudoholomorphic_ofComplexManifold_iff.1 (hg k))
      (g k).injective _).symm
  -- The class of a sphere near `L.w₀` off small discs about the bubbling points.
  set V : C(OnePoint ℂ, M) := ⟨L.w₀, L.contMDiff.continuous⟩
  have hζξ : ∀ i ∈ L.affine.bubblingZ, ∀ j ∈ L.atInfty.bubblingZ,
      ((equivRealProdCLM.symm i : ℂ) : OnePoint ℂ) ≠ invChart.symm (equivRealProdCLM.symm j) := by
    intro i hi j hj hij
    have hj0 :=
      SphereBubbleTreeLimit.equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ hL hj
    rw [invChart_symm_of_ne_zero hj0] at hij
    have hi' : (equivRealProdCLM.symm j)⁻¹ ∈ closedBall (0 : ℂ) L.r := by
      rw [← OnePoint.coe_injective hij]
      exact mem_closedBall_zero_iff.2 (ChartBubbleTreeLimit.norm_lt_of_mem_bubblingZ hi).le
    exact mapsTo_inv_ball_diff_singleton_compl_closedBall L.r
      ⟨mem_ball_zero_iff.2 (ChartBubbleTreeLimit.norm_lt_of_mem_bubblingZ hj), hj0⟩ hi'
  obtain ⟨ρ₀, hρ₀, ε, hε, Hs⟩ := exists_pos_sphericalClass_eq_add_sum_sphereCutDisc_spherePinch h
    he.continuous he_inj V hτ (fun z ↦ equivRealProdCLM.symm z) L.affine.bubblingZ
    (fun z ↦ equivRealProdCLM.symm z) L.atInfty.bubblingZ
    equivRealProdCLM.symm.injective.injOn equivRealProdCLM.symm.injective.injOn hζξ
  -- The trees at the bubbling points of both charts.
  choose SA hbalA _hstabA hattA hrootA fA hfA hrA hwA using
    fun z : L.affine.bubblingZ ↦ hT.exists_affine z.val z.property
  choose SB hbalB _hstabB hattB hrootB fB hfB hrB hwB using
    fun z : L.atInfty.bubblingZ ↦ hT.exists_atInfty z.val z.property
  -- The discs about the bubbling points carry the classes of their trees.
  have hA := fun z : L.affine.bubblingZ ↦ hdisc L.b₀ hg (c := fun y : ℂ ↦ (y : OnePoint ℂ))
    ⟨1, fun y ↦ (one_smul _ _).symm⟩ (w := w) (fun _ _ ↦ by simp [w]) L.affine hη z.property (SA z)
    (hbalA z) (hattA z)
  have hB := fun z : L.atInfty.bubblingZ ↦ hdisc L.b₀ hg (c := invChart.symm)
    ⟨A, invChart_symm_eq_smul⟩ (w := fun k ↦ (w k).comp τ)
    (fun _ _ ↦ by simp [w, hτ]) L.atInfty hη z.property (SB z)
    (hbalB z) (hattB z)
  obtain ⟨ρ, ⟨hA', hB'⟩, hρρ₀, hρ⟩ := (((eventually_all.2 hA).and (eventually_all.2 hB)).and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hρ₀)).and
      self_mem_nhdsWithin)).exists
  have hρ : 0 < ρ := mem_Ioi.1 hρ
  -- The uniform convergence off the balls of radius `ρ / 4` of `ℝ × ℝ`.
  have hU := Metric.tendstoUniformlyOn_iff.1
    (L.tendstoUniformlyOn_compl_bubblingZ (ρ := ρ / 4) (by positivity)) ε hε
  filter_upwards [eventually_all.2 fun z ↦ hA' z hρ, eventually_all.2 fun z ↦ hB' z hρ, hU]
    with k hkA hkB hkU
  -- A ball of radius `ρ / 4` of `ℝ × ℝ` lies in the ball of radius `ρ / 2` of `ℂ`.
  have hball : ∀ z y : ℝ × ℝ, y ∈ ball z (ρ / 4) →
      equivRealProdCLM.symm y ∈ ball (equivRealProdCLM.symm z) (ρ / 2) := fun z y hy ↦ by
    rw [mem_ball, dist_eq_norm, ← map_sub]
    rw [mem_ball, dist_eq_norm] at hy
    linarith [norm_equivRealProdCLM_symm_le_two_mul (y - z)]
  obtain ⟨_, _, hcl⟩ := Hs ρ hρ hρρ₀ (w k) fun p hpA hpB ↦ by
    rw [dist_comm]
    refine hkU p ?_
    simp only [mem_compl_iff, mem_union, mem_iUnion, mem_image, not_or, not_exists, not_and]
    exact ⟨fun z hz y hy hyp ↦ hpA z hz ⟨_, hball z y hy, hyp⟩,
      fun z hz y hy hyp ↦ hpB z hz ⟨_, hball z y hy, hyp⟩⟩
  -- The sum over the spheres of `T` splits along the trees.
  set φ : (OnePoint ℂ → M) → sphericalClasses M 1 := fun f ↦
    if hf : Continuous f then sphericalClass ⟨f, hf⟩ else 0
  have hφ : ∀ (f : OnePoint ℂ → M) (hf : Continuous f), φ f = sphericalClass ⟨f, hf⟩ :=
    fun f hf ↦ by simp only [φ, hf, dite_true]
  rw [hw k, hcl, Finset.sum_congr rfl fun a _ ↦ (hφ (u a) _).symm,
    hT.sum_eq hL SA fA hfA hrA hwA SB fB hfB hrB hwB φ, hφ L.w₀ L.contMDiff.continuous,
    add_assoc]
  congr 2
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    obtain ⟨hwz, hz⟩ := hkA z
    refine (sphericalClass_sphereCutDisc_spherePinch_congr h (w k) _ hρ (hrootA z).symm _
      hwz).trans (hz.trans ?_)
    exact Finset.sum_congr rfl fun j _ ↦ (hφ _ _).symm
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    obtain ⟨hwz, hz⟩ := hkB z
    refine (sphericalClass_sphereCutDisc_spherePinch_congr h ((w k).comp τ) _ hρ
      (hrootB z).symm _ hwz).trans (hz.trans ?_)
    exact Finset.sum_congr rfl fun j _ ↦ (hφ _ _).symm

end SymplecticGeometry.Floer.Trajectory

end
