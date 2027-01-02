/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Perturbation
import TauCeti.Geometry.Manifold.Morse.Persistence

/-!
# Perturbations that keep the critical points

Let `f` and `g` be `C²` functions on a boundaryless finite-dimensional real manifold and `K` a
compact set such that every critical point of `f` in `K` is nondegenerate and is also a critical
point of `g`. Then for all small `t`, the critical points of `f + t • g` in `K` are those of `f`,
and they are nondegenerate for `f + t • g`
(`TauCeti.eventually_forall_mem_criticalPoints_add_smul_imp_mem`). So a perturbation that is
critical where `f` is changes the values of `f` at its critical points without moving them or
adding new ones.

The proof combines two results of Tau Ceti. Near a critical point `p` of `f`, the family
`t ↦ f + t • g` is continuous into the `C²` functions with the weak Whitney topology
(`ContMDiffMap.manifoldWeakWhitneyCurry`), and every function close to `f` has exactly one
critical point near `p`, nondegenerate
(`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_mem_nhds_eventually_criticalPoint`); since
`p` is a critical point of every `f + t • g`, it is that point. The rest of `K` is compact and
contains no critical point of `f`, so it contains none of `f + t • g` for small `t`
(`IsCompact.eventually_disjoint_criticalPoints_add_smul`).

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 1.
-/

public section

open Filter Set
open scoped Manifold Topology TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {f g : M → ℝ}

/-- **Perturbations that are critical at the critical points keep them.** Let `f` and `g` be `C²`
functions on a boundaryless finite-dimensional manifold and `K` a compact set such that every
critical point of `f` in `K` is nondegenerate and is a critical point of `g`. Then for every `t`
close to `0`, each critical point of `f + t • g` in `K` is a critical point of `f`, and is
nondegenerate for `f + t • g`. -/
theorem eventually_forall_mem_criticalPoints_add_smul_imp_mem (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) {K : Set M} (hK : IsCompact K)
    (hnd : ∀ x ∈ K, x ∈ criticalPoints I f → IsManifoldNondegenerateCriticalPoint I f x)
    (hcrit : ∀ x ∈ K, x ∈ criticalPoints I f → x ∈ criticalPoints I g) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, x ∈ criticalPoints I (f + t • g) →
      x ∈ criticalPoints I f ∧ IsManifoldNondegenerateCriticalPoint I (f + t • g) x := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  set S := criticalPoints I f ∩ K
  have hS : S.Finite :=
    finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint (hf.of_le one_le_two)
      hK fun x hx ↦ hnd x hx.2 hx.1
  -- The points of `S` are critical points of every `f + t • g`.
  have hScrit (t : ℝ) (p : M) (hp : p ∈ S) : p ∈ criticalPoints I (f + t • g) := by
    rw [mem_criticalPoints, mvfderiv_add (hf.mdifferentiableAt two_ne_zero)
      ((hg.mdifferentiableAt two_ne_zero).const_smul t), mvfderiv_const_smul_field,
      mem_criticalPoints.1 hp.1, mem_criticalPoints.1 (hcrit p hp.2 hp.1), smul_zero, add_zero]
  -- The family `t ↦ f + t • g` of `C²` functions, continuous in the weak Whitney topology.
  set F : ℝ × M → ℝ := fun q ↦ f q.2 + q.1 * g q.2
  have hF : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 F :=
    (hf.comp contMDiff_snd).add (contMDiff_fst.mul (hg.comp contMDiff_snd))
  set Fc := ContMDiffMap.manifoldWeakWhitneyCurry (⟨F, hF⟩ : C^2⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯)
  have hFc (t : ℝ) : ⇑(Fc t) = f + t • g := funext fun x ↦ by
    rw [show Fc t x = F (t, x) from ContMDiffMap.manifoldWeakWhitneyCurry_apply _ t x,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  -- Near each `p ∈ S`, the members close to `f` have exactly one critical point, nondegenerate.
  have hloc (p : M) (hp : p ∈ S) : ∃ V ∈ 𝓝 p, ∀ᶠ t in 𝓝 (0 : ℝ), ∃ y ∈ V,
      IsManifoldNondegenerateCriticalPoint I (f + t • g) y ∧
        ∀ z ∈ V, z ∈ criticalPoints I (f + t • g) → z = y := by
    have hnd0 : IsManifoldNondegenerateCriticalPoint I (Fc 0) p := by
      rw [hFc, zero_smul, add_zero]
      exact hnd p hp.2 hp.1
    obtain ⟨V, hV, -, -, hVg⟩ := hnd0.exists_mem_nhds_eventually_criticalPoint le_rfl univ_mem
    refine ⟨V, hV, ?_⟩
    filter_upwards [(Fc.continuous.tendsto 0).eventually (hVg univ univ_mem univ univ_mem)]
      with t ht
    obtain ⟨y, hy, -, hyn, -, huniq⟩ := ht
    rw [hFc] at hyn huniq
    exact ⟨y, hy.1, hyn, huniq⟩
  choose! V hV hVt using hloc
  -- Away from the `V p`, no critical point appears in `K`.
  set R := K \ ⋃ p ∈ S, interior (V p)
  have hR : IsCompact R := hK.diff (isOpen_biUnion fun _ _ ↦ isOpen_interior)
  have hRf : Disjoint R (criticalPoints I f) := by
    refine disjoint_left.2 fun x hx hxc ↦ hx.2 (mem_biUnion ⟨hxc, hx.1⟩ ?_)
    exact mem_interior_iff_mem_nhds.2 (hV x ⟨hxc, hx.1⟩)
  have hreg := hR.eventually_disjoint_criticalPoints_add_smul
    (fun x _ ↦ (hf.of_le one_le_two).contMDiffAt) (fun x _ ↦ (hg.of_le one_le_two).contMDiffAt)
    hRf
  filter_upwards [(eventually_all_finite hS).2 hVt, hreg] with t hVt' hregt x hx hxc
  by_cases hxV : x ∈ ⋃ p ∈ S, interior (V p)
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxV
    obtain ⟨y, -, hyn, huniq⟩ := hVt' p hp
    obtain rfl := huniq p (mem_of_mem_nhds (hV p hp)) (hScrit t p hp)
    obtain rfl := huniq x (interior_subset hxp) hxc
    exact ⟨hp.1, hyn⟩
  · exact absurd hxc (disjoint_left.1 hregt ⟨hx, hxV⟩)

end TauCeti

end
