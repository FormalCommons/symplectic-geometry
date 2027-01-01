/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeEnergy
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbling
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereLevel
import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Mobius
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Dilation
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.NotBubbling
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.Compactification.OnePoint.Nhds
import TauCeti.Topology.Sequences.Basic

/-!
# The limits of the sphere components of a fixed combinatorial type, along one subsequence

Let `x ν` be stable Floer trajectories of bounded energy on a compact boundaryless manifold with a
closed `ω`, with a chain of levels along them between which no energy is lost.
`SymplecticGeometry.Floer.Trajectory.exists_strictMono_parent_eq_optionMap_attachedIndex_eq`
gives a subsequence along which their sphere components form one forest `Fin k`, with a parent
map `p`, identified with the sphere components of each `x ν` by equivalences `f ν`, each
component on a fixed level with converging attachment coordinates. This file finds, along one
further subsequence, the limit of every component of that forest at once.

For a single component, the limit is that of
`Floer.Trajectory.exists_pos_forall_exists_forall_le_exists_strictMono_sphereBubbleTreeLimit`:
a smooth pseudoholomorphic limit sphere, its bubbling points in the two charts of the Riemann
sphere with their masses, the convergence of the energy of the component to the energy of the
limit plus the masses, and at each bubbling point a balanced, stable tree of spheres, attached to
each other and to the limit sphere. The structure
`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit` collects these data along a
sequence, its part in each chart of the Riemann sphere being a
`SymplecticGeometry.Floer.ChartBubbleTreeLimit`, and they pass to every subsequence
(`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.compStrictMono`), the trees by
`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`.

## The reparametrizations

A sphere component is read through a Möbius transformation `g ν a` of the Riemann sphere, which is
pseudoholomorphic on both sides
(`SymplecticGeometry.exists_diffeomorphSmul_GL_infty_eq_and_isPseudoholomorphic`), chosen so that
`g ν a ∞` is the point of the component `f ν a` at its node toward its parent, the flag point of
`SymplecticGeometry.Floer.TrajectoryDomain.parentDart`; for a root of the forest, this is the node
toward the cylinder to which it is attached. So, in the reparametrized sphere, the node toward the
parent sits at `∞`. This leaves the freedom of a dilation `z ↦ λ z`, which fixes `∞`. It is
taken large enough for two purposes. First, each reparametrized component has energy less than
`δ / 2` on the unit ball of the chart at `∞`, which holds for every large enough real `λ`
(`SmoothTwoForm.exists_pos_forall_le_setIntegral_abs_floerEnergyDensity_zero_dilation_lt`).
Second, the nodes of `f ν a` toward its children, read through `(g ν a).symm`, lie in the open
unit disc of the affine chart. A component has finitely many children, and none of them is
attached at the node toward the parent
(`SymplecticGeometry.Floer.TrajectoryDomain.flagPoint_parentDart_ne_flagPointToward`), so this
holds for every large enough `λ` too
(`Diffeomorph.exists_pos_forall_le_norm_exists_norm_lt_dilation_smul_eq`). As every bubbling
point carries a mass of at least `δ`, the point `∞` then does not bubble
(`SymplecticGeometry.Floer.ChartBubbleTreeLimit.notMem_Z_of_setIntegral_le`), and the values of
the components at the node toward the parent converge to the value of the limit sphere at `∞`
(`SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.tendsto_sphereMap_infty`).

The points of `f ν a` toward the other components, in particular at its nodes toward its
children, are read through `(g ν a).symm`; as `OnePoint ℂ` is compact, they converge along a
subsequence. The limit of the node toward a child lies in the closed unit disc, so it is not `∞`.

## Proof

The components are treated one at a time: the theorem for one component is applied along the
subsequence found for the earlier ones, with a gap of the trees below its threshold and below
`θ b₀`, for the limit point `b₀` of the simplex that the theorem gives before the gap is chosen,
and the earlier conclusions pass to the new subsequence. As there are finitely many components,
one subsequence serves all (`TauCeti.extraction_forall_of_finite`).

Nothing is merged here: a child whose point on its parent tends to a bubbling point of the parent,
or to the limit of the point of a sibling, is recorded as it is; a later step merges such
components.

## Main results

* `Floer.Trajectory.exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit`:
  along one subsequence, the sphere components have a fixed combinatorial type and fixed levels,
  and every one of them, read through the reparametrization above, has such a limit, which does
  not bubble at `∞`; the points toward the other components and the values at the node toward the
  parent converge too, and the points toward the children lie in the open unit disc of the affine
  chart, so that their limits are not `∞`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree), where subsequences are taken one after another.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories.
-/

public section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology TauCeti NodalGluing
open SymplecticGeometry.StableCurve
open scoped Manifold TauCeti.ComplexManifold
open SymplecticGeometry (complexCurveOrientation IsConvergentRoot)
open scoped Matrix.Norms.Operator

-- The topology on matrices for which the Möbius transformations `Diffeomorph.smul` are smooth,
-- as in `SymplecticGeometry.exists_diffeomorphSmul_GL_infty_eq_and_isPseudoholomorphic`.
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace SymplecticGeometry.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F]

namespace Trajectory

/-- **The limits of the sphere components of a fixed combinatorial type, along one
subsequence.** Let `σ` be a family of Floer data over the `n`-simplex for a closed two-form `ω` on
a compact boundaryless manifold, and `e : M → F` an injective `C¹` map into a normed space. There
is `δ > 0` with the following property.

Let `x ν` be stable trajectories of type `(σ, γx, γy, β)`, for any `γx`, `γy` and `β`, of energy
at most `E₀`, and `L` levels along them, the level `l` on the cylinder `c ν l` of `x ν` with the
shift `τ ν l`, such that no energy is lost between the levels, as in
`exists_strictMono_parent_eq_optionMap_attachedIndex_eq`, let `η₀ > 0`, and let `θ` be a
positive function on the simplex. Then there are a strictly monotone `φ : ℕ → ℕ`, a number `k`,
a map `p : Fin k → Option (Fin k)`, equivalences
`f ν` between `Fin k` and the components of the domain of `x (φ ν)` that are not cylinders,
levels `i a`, reals `s₀ a`, points `t₀ a` of the circle, diffeomorphisms `g ν a` of the Riemann
sphere, points `ζ a b` of the Riemann sphere and gaps `η a` such that:

* `f ν` carries `p` to the parent map of the domain of `x (φ ν)`; the component `f ν a` is
  attached to the cylinder `c (φ ν) (i a)`, and the coordinates `(s, t)` of its attachment point
  satisfy `s - τ (φ ν) (i a) → s₀ a` and `t → t₀ a`;
* `g ν a` is pseudoholomorphic for the complex structure of the Riemann sphere and takes `∞` to the
  point of `f ν a` at its node toward its parent (toward its cylinder, for a root);
* for all `a` and `b`, the point of `f ν a` toward `f ν b`, read through `(g ν a).symm`, tends to
  `ζ a b`; for a child `b` of `a`, this is the point where `b` is attached to `a`;
* for every `ν` and every child `b` of `a`, that point lies in the open unit disc `‖z‖ < 1` of
  the affine chart, so that `ζ a b ≠ ∞`;
* for every `a`, `0 < η a ≤ η₀`, and the components `f ν a`, read through `g ν a`, have a limit
  sphere with bubbling points, masses at least `δ`, trees of spheres balanced for `η a` and the
  convergence of their energies (`SphereBubbleTreeLimit`), whose limit point `b₀` of the simplex
  has `η a ≤ θ b₀`; so the gap meets a threshold that depends on the structure `σ.J b₀` of the
  trees;
* for every `a`, the centre `0` of the chart at `∞` is not a bubbling point of that limit, and the
  values of the components `f ν a` at their node toward their parent, the points `g ν a ∞`,
  tend to the value at `∞` of the limit sphere.

Children whose points tend to a bubbling point of their parent, or to the limit of the point of a
sibling, are not merged. -/
theorem exists_pos_forall_exists_strictMono_parent_eq_nonempty_sphereBubbleTreeLimit
    [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] (σ : JHSimplex ω n) (hω : ω.IsClosed)
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
      ⦃γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)⦄
      ⦃E₀ : ℝ⦄ (x : ℕ → Trajectory σ γx γy β), (∀ ν, (x ν).IsStable) →
      (∀ ν, (x ν).energy ≤ E₀) → ∀ ⦃L : ℕ⦄ (c : ∀ ν, Fin L → Fin ((x ν).domain.length + 1))
      (τ : ℕ → Fin L → ℝ), (∀ ε > 0, ∃ R ν₀, ∀ ν ≥ ν₀,
        (x ν).energyOn (fun j ↦ {s | ∀ l, c ν l = j → R < |s - τ ν l|}) < ε) →
      ∀ ⦃η₀ : ℝ⦄, 0 < η₀ → ∀ ⦃θ : orderPolytope (Fin n) → ℝ⦄, (∀ b, 0 < θ b) →
      ∃ (φ : ℕ → ℕ) (k : ℕ) (p : Fin k → Option (Fin k))
        (f : ∀ ν, Fin k ≃ {v // v ∉ range (x (φ ν)).domain.cylinders})
        (i : Fin k → Fin L) (s₀ : Fin k → ℝ) (t₀ : Fin k → AddCircle (1 : ℝ))
        (g : ℕ → Fin k → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ)
        (ζ : Fin k → Fin k → OnePoint ℂ) (η : Fin k → ℝ), StrictMono φ ∧
        -- The combinatorial type and the levels.
        (∀ ν a, (x (φ ν)).domain.parent (f ν a) = (p a).map (f ν)) ∧
        (∀ a, (∀ ν, (x (φ ν)).domain.attachedIndex (f ν a) = c (φ ν) (i a)) ∧
          Tendsto (fun ν ↦ (OnePoint.cylinderCoord
            ((x (φ ν)).domain.attachmentPoint (f ν a))).1 - τ (φ ν) (i a)) atTop (𝓝 (s₀ a)) ∧
          Tendsto (fun ν ↦ (OnePoint.cylinderCoord
            ((x (φ ν)).domain.attachmentPoint (f ν a))).2) atTop (𝓝 (t₀ a))) ∧
        -- The reparametrizations: `∞` goes to the node toward the parent.
        (∀ ν a, g ν a ∞ =
            (flagPoint (x (φ ν)).domain.data ((x (φ ν)).domain.parentDart (f ν a))).2 ∧
          IsPseudoholomorphic OnePoint.almostComplexStructure
            OnePoint.almostComplexStructure (g ν a)) ∧
        -- The points toward the other components, read through the reparametrizations.
        (∀ a b, Tendsto (fun ν ↦ (g ν a).symm
          ((x (φ ν)).domain.flagPointToward (f ν a) (f ν b))) atTop (𝓝 (ζ a b))) ∧
        -- The nodes toward the children lie in the open unit disc, so their limits are not `∞`.
        (∀ ν a b, p b = Option.some a → ∃ z : ℂ, ‖z‖ < 1 ∧
          (g ν a).symm ((x (φ ν)).domain.flagPointToward (f ν a) (f ν b)) = z) ∧
        (∀ a b, p b = Option.some a → ζ a b ≠ ∞) ∧
        -- Each component: its limit sphere, bubbling points, masses, energy and trees.
        -- No component bubbles at `∞`, so its values at the node tend to its limit sphere's.
        ∀ a, 0 < η a ∧ η a ≤ η₀ ∧ ∃ L : SphereBubbleTreeLimit e δ (η a) (fun ν ↦ x (φ ν))
          (fun ν ↦ f ν a) (fun ν ↦ g ν a), η a ≤ θ L.b₀ ∧ (0 : ℝ × ℝ) ∉ L.atInfty.Z ∧
          Tendsto (fun ν ↦ (x (φ ν)).sphereMap (f ν a).property (g ν a ∞)) atTop
            (𝓝 (L.w₀ ∞)) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨δ, hδ, H⟩ :=
    exists_pos_forall_exists_forall_le_exists_strictMono_sphereBubbleTreeLimit σ he he_inj
  refine ⟨δ, hδ, fun γx γy β E₀ x hx hE L c τ hlost η₀ hη₀ θ hθ ↦ ?_⟩
  -- The combinatorial type and the levels, along `φ₀`.
  obtain ⟨φ₀, k, p, f₀, i, s₀, t₀, hφ₀, hp, hlev⟩ :=
    exists_strictMono_parent_eq_optionMap_attachedIndex_eq hω x hx hE c τ hlost
  -- The reparametrizations, Möbius transformations taking `∞` to the node toward the parent,
  -- each composed with a dilation large enough that the sphere has energy less than `δ / 2` on
  -- the unit ball of the chart at `∞`, and that the given points `r j`, the nodes toward the
  -- children, none of them at the node toward the parent, lie in the open unit disc of the affine
  -- chart.
  have hmob (q : OnePoint ℂ) {w : OnePoint ℂ → M} (hw : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) w)
      {ι : Type} [Finite ι] {r : ι → OnePoint ℂ} (hr : ∀ j, r j ≠ q) :
      ∃ g : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ,
      g ∞ = q ∧ IsPseudoholomorphic
        OnePoint.almostComplexStructure
        OnePoint.almostComplexStructure g ∧
      ∫ y in ball (0 : ℝ × ℝ) 1, |ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun y ↦ w (g (invChart.symm (equivRealProdCLM.symm y)))) y| < δ / 2 ∧
      ∀ j, ∃ z : ℂ, ‖z‖ < 1 ∧ g.symm (r j) = z := by
    obtain ⟨A, hA, -⟩ := exists_diffeomorphSmul_GL_infty_eq_and_isPseudoholomorphic q
    rw [Diffeomorph.smul_apply] at hA
    obtain ⟨R₁, hR₁, hB⟩ :=
      SmoothTwoForm.exists_pos_forall_le_setIntegral_abs_floerEnergyDensity_zero_dilation_lt
        (ω := ω) hw A isBounded_ball (half_pos hδ)
    obtain ⟨R₂, -, hD⟩ := Diffeomorph.exists_pos_forall_le_norm_exists_norm_lt_dilation_smul_eq
      (q := fun j ↦ A⁻¹ • r j) fun j h ↦ hr j (hA ▸ inv_smul_eq_iff.1 h)
    have ht : 0 < max R₁ R₂ := hR₁.trans_le (le_max_left _ _)
    set a : ({0}ᶜ : Set ℂ) := ⟨((max R₁ R₂ : ℝ) : ℂ), by simpa using ht.ne'⟩
    set g : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ :=
      Diffeomorph.smul 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) 𝓘(ℝ, ℂ) _ (A * Diffeomorph.dilation a)
    refine ⟨g, ?_, isPseudoholomorphic_diffeomorphSmul _,
      by simpa only [g, Diffeomorph.smul_apply] using hB (le_max_left _ _) rfl, fun j ↦ ?_⟩
    · rw [Diffeomorph.smul_apply, mul_smul, Diffeomorph.dilation_smul_infty, hA]
    · obtain ⟨z, hz, hzr⟩ := hD a (by simp [a, abs_of_pos ht]) j
      refine ⟨z, hz, ?_⟩
      rw [← g.symm_apply_apply z, Diffeomorph.smul_apply, mul_smul, hzr, smul_inv_smul]
  choose G hG hGhol hGsmall hGdisc using fun ν a ↦
    hmob (flagPoint (x (φ₀ ν)).domain.data ((x (φ₀ ν)).domain.parentDart (f₀ ν a))).2
      ((x (φ₀ ν)).contMDiff_sphereMap (f₀ ν a).property)
      (r := fun b : {b // p b = Option.some a} ↦
        (x (φ₀ ν)).domain.flagPointToward (f₀ ν a) (f₀ ν b))
      fun b ↦ (TrajectoryDomain.flagPoint_parentDart_ne_flagPointToward
        (by rw [hp, b.property, Option.map_some])).symm
  -- The points toward the other components converge in the compact sphere along `χ`.
  obtain ⟨χ, hχ, hζ⟩ := Set.countable_univ.exists_strictMono_forall_tendsto isCompact_univ
    (g := fun ν (ab : Fin k × Fin k) ↦ (G ν ab.1).symm
      ((x (φ₀ ν)).domain.flagPointToward (f₀ ν ab.1) (f₀ ν ab.2))) fun _ _ _ ↦ mem_univ _
  choose ζ _ hζ using fun ab ↦ hζ ab (mem_univ ab)
  -- Every component along one further subsequence `ψ`, treating them one at a time.
  obtain ⟨ψ, hψ, hQ⟩ := extraction_forall_of_finite
    (P := fun a ψ ↦ ∃ η, 0 < η ∧ η ≤ η₀ ∧ ∃ L : SphereBubbleTreeLimit e δ η
      (fun ν ↦ x (φ₀ (χ (ψ ν)))) (fun ν ↦ f₀ (χ (ψ ν)) a) (fun ν ↦ G (χ (ψ ν)) a), η ≤ θ L.b₀)
    (fun a ψ _ ↦ by
      -- The limit point `b₀` of the simplex is known before the gap is chosen, so the gap can
      -- be taken below `θ b₀`.
      obtain ⟨b₀, _, _, _, _, _, _, η₁, hη₁, h⟩ := H (γx := fun _ ↦ γx) (γy := fun _ ↦ γy)
        (β := fun _ ↦ β) (x := fun ν ↦ x (φ₀ (χ (ψ ν))))
        (fun ν ↦ f₀ (χ (ψ ν)) a) (g := fun ν ↦ G (χ (ψ ν)) a) (fun _ ↦ hGhol _ _)
        (fun _ ↦ hE _)
      have hpos : 0 < min (min η₀ (θ b₀)) η₁ := lt_min (lt_min hη₀ (hθ b₀)) hη₁
      obtain ⟨χ', hχ', L, hLb, -⟩ := h hpos (min_le_right _ _)
      exact ⟨χ', hχ', _, hpos, (min_le_left _ _).trans (min_le_left _ _), L,
        hLb.symm ▸ (min_le_left _ _).trans (min_le_right _ _)⟩)
    fun _ _ _ hχ' ⟨η, hη, hηη₀, L, hL⟩ ↦
      ⟨η, hη, hηη₀, L.compStrictMono hχ', by rwa [SphereBubbleTreeLimit.compStrictMono_b₀]⟩
  choose η hη hηη₀ hQ using hQ
  -- No component bubbles at `∞`: its readings have energy less than `δ / 2` on the unit ball of
  -- the chart at `∞`, while every bubbling point carries a mass of at least `δ`.
  have hinfty (a : Fin k) : ∃ L : SphereBubbleTreeLimit e δ (η a) (fun ν ↦ x (φ₀ (χ (ψ ν))))
      (fun ν ↦ f₀ (χ (ψ ν)) a) (fun ν ↦ G (χ (ψ ν)) a), η a ≤ θ L.b₀ ∧
      (0 : ℝ × ℝ) ∉ L.atInfty.Z ∧
      Tendsto (fun ν ↦ (x (φ₀ (χ (ψ ν)))).sphereMap (f₀ (χ (ψ ν)) a).property
        (G (χ (ψ ν)) a ∞)) atTop (𝓝 (L.w₀ ∞)) := by
    obtain ⟨L, hLθ⟩ := hQ a
    have h0 : (0 : ℝ × ℝ) ∉ L.atInfty.Z := by
      refine L.atInfty.notMem_Z_of_setIntegral_le (by simpa using L.r_pos)
        one_pos (half_lt_self hδ) (.of_forall fun ν ↦ ?_)
      have hv := (f₀ (χ (ψ ν)) a).property
      have hw := ((x (φ₀ (χ (ψ ν)))).contMDiff_sphereMap hv).comp (G (χ (ψ ν)) a).contMDiff
      have hhol :=
        ((x (φ₀ (χ (ψ ν)))).isPseudoholomorphic_sphereMap hv).comp (hGhol (χ (ψ ν)) a)
      exact ⟨fun y _ ↦ (σ.tames _).floerEnergyDensity_nonneg_of_exists_forall_eq_smul hhol
          ⟨_, invChart_symm_eq_smul⟩ y,
        (SmoothTwoForm.integrable_floerEnergyDensity_zero_of_exists_forall_eq_smul (ω := ω) hw
          ⟨_, invChart_symm_eq_smul⟩).integrableOn,
        ((le_abs_self _).trans abs_integral_le_integral_abs).trans (hGsmall _ a).le⟩
    exact ⟨L, hLθ, h0, L.tendsto_sphereMap_infty h0⟩
  choose L hLθ hL0 hL using hinfty
  -- The limits of the nodes toward the children lie in the closed unit disc, which misses `∞`.
  have hζinf (a b : Fin k) (h : p b = Option.some a) : ζ (a, b) ≠ ∞ := by
    have hK : IsClosed (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 1) :=
      ((isCompact_closedBall (0 : ℂ) 1).image continuous_coe).isClosed
    obtain ⟨z, -, hz⟩ := hK.mem_of_tendsto (hζ (a, b)) (.of_forall fun ν ↦ by
      obtain ⟨z, hz, hzr⟩ := hGdisc (χ ν) a ⟨b, h⟩
      exact ⟨z, mem_closedBall_zero_iff.2 hz.le, hzr.symm⟩)
    exact hz ▸ coe_ne_infty z
  have hχψ := (hχ.comp hψ).tendsto_atTop
  exact ⟨φ₀ ∘ χ ∘ ψ, k, p, fun ν ↦ f₀ (χ (ψ ν)), i, s₀, t₀, fun ν ↦ G (χ (ψ ν)),
    fun a b ↦ ζ (a, b), η, hφ₀.comp (hχ.comp hψ), fun ν ↦ hp _,
    fun a ↦ ⟨fun ν ↦ (hlev a).1 _, (hlev a).2.1.comp hχψ, (hlev a).2.2.comp hχψ⟩,
    fun ν a ↦ ⟨hG _ _, hGhol _ _⟩, fun a b ↦ (hζ (a, b)).comp hψ.tendsto_atTop,
    fun ν a b h ↦ hGdisc _ a ⟨b, h⟩, fun a b h ↦ hζinf a b h,
    fun a ↦ ⟨hη a, hηη₀ a, L a, hLθ a, hL0 a, hL a⟩⟩

end Trajectory

end SymplecticGeometry.Floer

end
