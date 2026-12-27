/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SpherePinch
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.LevelUniform
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeLevel.DiscClass

/-!
# A small disc about a bubbling point of a sphere component's limit carries its tree

Let `w k : C(OnePoint ℂ, M)` be maps of the Riemann sphere whose values on `ℂ` are the sphere
components of Floer trajectories, read through smooth diffeomorphisms `g k` of the Riemann sphere,
pseudoholomorphic for its complex structure, and the restriction `c` to `ℂ` of a Möbius
transformation. Let `L` be a `SymplecticGeometry.Floer.ChartBubbleTreeLimit` of their readings in
the real coordinates `Complex.equivRealProdCLM`, `z` a bubbling point of `L`, and `T` a balanced
tree of spheres of the readings at `z` whose spheres are attached to each other, such as
`SymplecticGeometry.Floer.ChartBubbleTreeLimit.hasAttachedBubbleTree` gives.

This file shows that, for a gap of `L` below the threshold of the neck bounds of
`NeckUniform.lean`, for an equiconnecting map `l` of `M` on `W`, every small enough `ρ > 0` and
all large `k`, the map `w k` is `W`-close to `c₀ = T.sphere T.root ∞` on the annulus
`ρ / 2 ≤ ‖y - z‖ ≤ ρ`, and the disc piece (`SymplecticGeometry.sphereCutDisc`) about `z` of `w k`
pinched to `c₀` on that annulus (`SymplecticGeometry.spherePinch`), cut along its middle circle,
has the spherical class `∑ i, sphericalClass (T.sphere i)`. Taking `c` to be the inclusion of
`ℂ` or `OnePoint.invChart.symm`, this applies to both charts of a sphere component's limit.

## Proof

This is the statement for any tree of spheres whose levels have the three bounds,
`TauCeti.SmoothTwoForm.BubbleTreeSpheres.eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum`
(`BubbleTreeLevel/DiscClass.lean`), applied to `w k`, which agrees with the reading everywhere.
The bounds are those of
`SymplecticGeometry.Floer.Trajectory.exists_pos_forall_eventually_forall_dist_lt_sphere_level`
(`LevelUniform.lean`).

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum`

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Complex Filter Function OnePoint Metric Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold
open SymplecticGeometry (IsConvergentRoot sphericalClass sphereCutDisc spherePinch
  spherePinch_apply_coe_of_mem_sphere)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A small disc about a bubbling point of a limit in one chart carries the classes of its
tree.** Let `σ` be a family of Floer data over the simplex, `e : M → F` an injective `C¹` map,
`J₀` a structure on `M` and `l` an equiconnecting map of `M` on `W`. There is `δ₀ > 0` with the
following property. Let `x k` be trajectories and `a k` a sphere component of each, read through
smooth diffeomorphisms `g k` of the Riemann sphere, pseudoholomorphic for its complex structure,
and the restriction `c` to `ℂ` of a Möbius transformation, and let `w k : C(OnePoint ℂ, M)` agree
on `ℂ` with these readings. Let `L` be a `ChartBubbleTreeLimit` of the readings in real
coordinates, for `J₀` and a gap `η < δ₀`, `z` a bubbling point of `L` in its disc, and `T` a
balanced tree of spheres of the readings at `z`, with centres `0`, scales `1` and the mass of `z`,
whose spheres are attached to each other. Write `z'` for `z` read in `ℂ` and `c₀` for the value
of the root sphere of `T` at `∞`.

Then for every small enough `ρ > 0` and all large `k`, the map `w k` is `W`-close to `c₀` on the
annulus `ρ / 2 ≤ ‖y - z'‖ ≤ ρ`, and the disc piece about `z'` of `w k` pinched to `c₀` on that
annulus, cut along the circle of radius `3 ρ / 4`, has the spherical class
`∑ i, sphericalClass (T.sphere i)`. -/
theorem exists_pos_forall_eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum
    (σ : JHSimplex ω n) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (J₀ : SmoothAlmostComplexStructure I M) {W : Set (M × M)} {l : M × M → unitInterval → M}
    (h : TauCeti.IsEquiconnecting W l) :
    ∃ δ₀ > 0, ∀ ⦃γx : ℕ → periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
      ⦃γy : ℕ → periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))⦄
      ⦃x : ∀ k, Trajectory σ (γx k) (γy k) (β k)⦄
      ⦃a : ∀ k, {v // v ∉ range (x k).domain.cylinders}⦄
      ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ k, IsPseudoholomorphic OnePoint.almostComplexStructure
        OnePoint.almostComplexStructure (g k)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ A : GL (Fin 2) ℂ, ∀ z, c z = A • (z : OnePoint ℂ)) →
      ∀ ⦃w : ℕ → C(OnePoint ℂ, M)⦄,
      (∀ k (y : ℂ), w k y = (x k).sphereMap (a k).property (g k (c y))) →
      ∀ ⦃δ η : ℝ⦄ ⦃v₀ : ℂ → M⦄ ⦃ρ₀ : ℝ⦄
        (L : ChartBubbleTreeLimit ω J₀ e δ η
          (fun k y ↦ (x k).sphereMap (a k).property (g k (c (equivRealProdCLM.symm y)))) v₀ ρ₀),
      η < δ₀ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.bubblingZ →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun k y ↦ (x k).sphereMap (a k).property (g k (c (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.m z),
      T.IsBalanced η → T.IsAttached T.sphere →
      ∀ᶠ ρ in 𝓝[>] 0, ∀ hρ : 0 < ρ, ∀ᶠ k in atTop,
        ∃ hw : ∀ y : ℂ, ρ / 2 ≤ ‖y - equivRealProdCLM.symm z‖ →
            ‖y - equivRealProdCLM.symm z‖ ≤ ρ → (w k y, T.sphere T.root ∞) ∈ W,
          sphericalClass (sphereCutDisc
            (spherePinch h (w k) (equivRealProdCLM.symm z) (ρ / 2) ρ (T.sphere T.root ∞) hw)
            (equivRealProdCLM.symm z) ((ρ / 2 + ρ) / 2) (T.sphere T.root ∞) (by positivity)
            fun _ hy ↦ spherePinch_apply_coe_of_mem_sphere h (w k) hw (half_lt_self hρ) hy) =
          ∑ i, sphericalClass ⟨T.sphere i, (T.contMDiff_sphere i).continuous⟩ := by
  obtain ⟨δ₀, hδ₀, hlev⟩ :=
    exists_pos_forall_eventually_forall_dist_lt_sphere_level σ he he_inj J₀
  refine ⟨δ₀, hδ₀, fun γx γy β x a g hg c hc w hW δ η v₀ ρ₀ L hη z hz T hT hTa ↦ ?_⟩
  filter_upwards [T.eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum he.continuous he_inj
    h hTa fun j _ hε ↦ hlev hg hc L hη hz T hT hTa j hε] with ρ hρ' hρ
  filter_upwards [hρ' hρ] with k hk
  exact hk (w k) fun y _ ↦ by rw [hW, ContinuousLinearEquiv.symm_apply_apply]

end SymplecticGeometry.Floer.Trajectory

end
