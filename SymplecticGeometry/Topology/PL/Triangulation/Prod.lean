/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.PL.Triangulation.Basic
import SymplecticGeometry.LinearAlgebra.Finsupp.Pi
import SymplecticGeometry.Topology.Algebra.Monoid.FunOnFinite
import TauCeti.Topology.PL.Product
import TauCeti.Topology.PL.Simplicial

/-!
# Products of piecewise-linear maps of ordered triangulations

For ordered triangulations `s'` of `M'` and `t'` of `N'`, a pair `fun x => (f x, g x)` of
piecewise-linear maps is piecewise linear into the product triangulation `s'.prod t'`
(`OrderedTriangulation.IsPLMap.prodMk`). With the projections, which are piecewise linear by
`OrderedTriangulation.isPLMap_fst` and `OrderedTriangulation.isPLMap_snd`, this gives the
product `Prod.map f g` of piecewise-linear maps (`OrderedTriangulation.IsPLMap.prodMap`) and the
product of piecewise-linear homeomorphisms (`OrderedTriangulation.PLHomeomorph.prod`).

The content is that the identification of the realization of the staircase product with the
product of the realizations is piecewise linear in the direction from the product of the
realizations. In barycentric coordinates the other direction is the linear map that takes the
two marginals, and it is injective on the coordinate image of the staircase product, which is
the polyhedron of a finite geometric complex. So, as in the proof of
`OrderedTriangulation.IsPLMap.symm`, Tau Ceti's
`Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn` makes a left inverse of it
piecewise affine on the image, which is the product of the coordinate images of the factors.
The pair of the two coordinate maps is piecewise linear by Tau Ceti's `TauCeti.IsPLOn.prodMk`.

## Main results

* `OrderedTriangulation.IsPLMap.prodMk`: a pair of piecewise-linear maps is piecewise linear
  into the product triangulation.
* `OrderedTriangulation.IsPLMap.prodMap`: a product of piecewise-linear maps is piecewise linear
  between the product triangulations.
* `OrderedTriangulation.PLHomeomorph.prod`: the product of two piecewise-linear homeomorphisms,
  on `Homeomorph.prodCongr`, with `coe_prod`, `prod_symm`, `prod_trans` and `refl_prod_refl`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §8.7.1
-/

public section

namespace SymplecticGeometry

namespace OrderedTriangulation

open Set AbstractSimplicialComplex

universe u v w u' v' w' u''

variable {M : Type u} {M' : Type v} {N' : Type w} [TopologicalSpace M] [TopologicalSpace M']
  [TopologicalSpace N']

/-- **A pair of piecewise-linear maps is piecewise linear into the product triangulation.** If
`f` is piecewise linear from `s` to `s'` and `g` from `s` to `t'`, then `fun x => (f x, g x)` is
piecewise linear from `s` to `s'.prod t'`. -/
theorem IsPLMap.prodMk {s : OrderedTriangulation M} {s' : OrderedTriangulation M'}
    {t' : OrderedTriangulation N'} {f : M → M'} {g : M → N'} (hf : s.IsPLMap s' f)
    (hg : s.IsPLMap t' g) : s.IsPLMap (s'.prod t') fun x => (f x, g x) := by
  -- The coordinate spaces are normed with the sup norm, which needs `Fintype` instances.
  have := Fintype.ofFinite s'.ι
  have := Fintype.ofFinite t'.ι
  have := Fintype.ofFinite (s'.prod t').ι
  obtain ⟨F, hF, hFf⟩ := isPLMap_iff.mp hf
  obtain ⟨G, hG, hGg⟩ := isPLMap_iff.mp hg
  -- The coordinate image of the product triangulation, the polyhedron of a finite complex.
  set R := range fun y : Realization (s'.prod t').K => (y.val : (s'.prod t').ι → ℝ)
  obtain ⟨L, hLfin, hL⟩ := (s'.prod t').K.exists_space_eq_range_coe
  -- The two marginals, as a linear map of coordinate spaces.
  let μ : ((s'.prod t').ι → ℝ) →L[ℝ] (s'.ι → ℝ) × (t'.ι → ℝ) :=
    (FunOnFinite.continuousLinearMap ℝ ℝ fun p : (s'.prod t').ι => (ofLex p).1).prod
      (FunOnFinite.continuousLinearMap ℝ ℝ fun p : (s'.prod t').ι => (ofLex p).2)
  -- On the realization of the product, `μ` reads the coordinates of the two factors.
  have hμ (y : Realization (s'.prod t').K) : μ y.val =
      (((s'.e.symm ((s'.prod t').e y).1).val : s'.ι → ℝ),
        ((t'.e.symm ((s'.prod t').e y).2).val : t'.ι → ℝ)) := by
    rw [symm_prod_e_fst_val, symm_prod_e_snd_val]
    dsimp only [μ]
    rw [ContinuousLinearMap.prod_apply, FunOnFinite.coe_continuousLinearMap,
      FunOnFinite.coe_continuousLinearMap, FunOnFinite.linearMap_coe, FunOnFinite.linearMap_coe]
  -- `μ` is injective on `R`: a point of the product is determined by its two factors.
  have hinj : InjOn μ R := by
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
    rw [hμ, hμ, Prod.mk.injEq] at h
    have h₁ := s'.e.symm.injective (Subtype.ext (DFunLike.coe_injective h.1))
    have h₂ := t'.e.symm.injective (Subtype.ext (DFunLike.coe_injective h.2))
    rw [(s'.prod t').e.injective (Prod.ext h₁ h₂)]
  obtain ⟨H, hH⟩ : ∃ H, LeftInvOn H μ R := ⟨_, hinj.leftInvOn_invFunOn⟩
  have hpa := Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn hLfin
    (TauCeti.isPLOn_continuousAffineMap μ.toContinuousAffineMap _) (by rwa [hL])
  rw [hL] at hpa
  -- The point of the product over a point of `M`, and its coordinates.
  have hpt (y : Realization s.K) : (F y.val, G y.val) = μ
      ((s'.prod t').e.symm (f (s.e y), g (s.e y))).val := by
    rw [hμ, Homeomorph.apply_symm_apply, hFf, hGg]
  refine isPLMap_iff.mpr
    ⟨H ∘ fun z => (F z, G z), hpa.isPLOn.comp (hF.prodMk hG) ?_, fun y => ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, mem_range_self _, (hpt y).symm⟩
  · rw [Function.comp_apply, hpt, hH (mem_range_self _)]

/-- **A product of piecewise-linear maps is piecewise linear.** If `f` is piecewise linear from
`s` to `s'` and `g` from `t` to `t'`, then `Prod.map f g` is piecewise linear from `s.prod t` to
`s'.prod t'`. -/
theorem IsPLMap.prodMap {N : Type u'} {N'' : Type v'} [TopologicalSpace N] [TopologicalSpace N'']
    {s : OrderedTriangulation M} {t : OrderedTriangulation N} {s' : OrderedTriangulation M'}
    {t' : OrderedTriangulation N''} {f : M → M'} {g : N → N''} (hf : s.IsPLMap s' f)
    (hg : t.IsPLMap t' g) : (s.prod t).IsPLMap (s'.prod t') (Prod.map f g) :=
  (hf.comp (isPLMap_fst s t)).prodMk (hg.comp (isPLMap_snd s t))

namespace PLHomeomorph

variable {N : Type u'} {N'' : Type v'} [TopologicalSpace N] [TopologicalSpace N'']
  {s : OrderedTriangulation M} {t : OrderedTriangulation N} {s' : OrderedTriangulation M'}
  {t' : OrderedTriangulation N''}

/-- The product of two piecewise-linear homeomorphisms, a piecewise-linear homeomorphism between
the product triangulations. -/
protected def prod (f : PLHomeomorph s s') (g : PLHomeomorph t t') :
    PLHomeomorph (s.prod t) (s'.prod t') where
  toHomeomorph := f.toHomeomorph.prodCongr g.toHomeomorph
  isPLMap := f.isPLMap.prodMap g.isPLMap

@[simp]
theorem prod_toHomeomorph (f : PLHomeomorph s s') (g : PLHomeomorph t t') :
    (f.prod g).toHomeomorph = f.toHomeomorph.prodCongr g.toHomeomorph :=
  (rfl)

@[simp]
theorem coe_prod (f : PLHomeomorph s s') (g : PLHomeomorph t t') :
    ⇑(f.prod g) = Prod.map f g := by
  rw [← coe_toHomeomorph, prod_toHomeomorph, Homeomorph.coe_prodCongr, coe_toHomeomorph,
    coe_toHomeomorph]

@[simp]
theorem prod_symm (f : PLHomeomorph s s') (g : PLHomeomorph t t') :
    (f.prod g).symm = f.symm.prod g.symm :=
  toHomeomorph_injective (by simp)

@[simp]
theorem refl_prod_refl (s : OrderedTriangulation M) (t : OrderedTriangulation N) :
    (PLHomeomorph.refl s).prod (PLHomeomorph.refl t) = PLHomeomorph.refl (s.prod t) :=
  ext fun _ => by simp

theorem prod_trans {M'' : Type w'} {N''' : Type u''} [TopologicalSpace M''] [TopologicalSpace N''']
    {s'' : OrderedTriangulation M''} {t'' : OrderedTriangulation N'''}
    (f : PLHomeomorph s s') (g : PLHomeomorph t t') (f' : PLHomeomorph s' s'')
    (g' : PLHomeomorph t' t'') :
    (f.prod g).trans (f'.prod g') = (f.trans f').prod (g.trans g') :=
  ext fun _ => Prod.ext (by simp) (by simp)

end PLHomeomorph

end OrderedTriangulation

end SymplecticGeometry

end
