/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Module
public import TauCeti.Geometry.Manifold.DeRham.MayerVietoris
public import TauCeti.Geometry.Manifold.SmoothSingular.SingularCohomology
public import SymplecticGeometry.Geometry.Manifold.SmoothSingular.SmallSubcomplex

/-!
# Integration and the Mayer–Vietoris sequences

Let `U` and `V` be open subsets of a smooth manifold `M`, and `W = U ⊔ V`. This file compares
the de Rham Mayer–Vietoris sequence `Ω^•(W) ⟶ Ω^•(U) ⊞ Ω^•(V) ⟶ Ω^•(U ⊓ V)`
(`TauCeti.mayerVietorisShortComplex`) with the cochain Mayer–Vietoris sequence
(`SSet.mayerVietorisCochainShortComplex`) of the pushout square of smooth singular subcomplexes
of `U ⊓ V`, `U`, `V` and of the smooth simplices of `M` lying in `U` or in `V`
(`TauCeti.isPushout_smoothSingularSubcomplex_inter_smallSmoothSingularSubcomplex`), with real
coefficients.

The map of simplicial sets `TauCeti.smallSmoothSingularSubcomplexToSup`
(`SymplecticGeometry/Geometry/Manifold/SmoothSingular/SmallSubcomplex.lean`) sends the corner of
that pushout square to the smooth singular simplices of `W`; on `U` (resp. `V`) it restricts to
the map of smooth singular subcomplexes induced by the inclusion of `U` (resp. `V`) in `W`.

Integration of forms over smooth simplices (`TauCeti.deRhamIntegration`) on `U`, `V` and `U ⊓ V`,
and on `W` followed by restriction along that map, is a morphism of short complexes
(`TauCeti.deRhamIntegrationMayerVietoris`). Both sequences take "restriction to `U` minus
restriction to `V`" for their second map, so no sign enters. The naturality of the connecting
morphism of the homology sequence then shows that integration intertwines the de Rham
Mayer–Vietoris connecting map `TauCeti.deRhamCohomology.mayerVietorisδ` with the cochain
Mayer–Vietoris connecting map `SSet.mayerVietorisCochainδ`, with sign `+1`
(`TauCeti.deRhamCohomology.ofHom_mayerVietorisδ_comp_homologyMap_deRhamIntegration`).
These hold for any two open sets, which need not cover `M`. The comparison of
the de Rham and the singular connecting maps under `TauCeti.deRhamHom`, for `U ⊔ V = ⊤`, is Tau
Ceti's `TauCeti.deRhamHom_map_mayerVietorisδ`.

The restriction maps of the two Mayer–Vietoris sequences, `H^n(M) → H^n(U) × H^n(V)` and
`H^n(U) × H^n(V) → H^n(U ⊓ V)`, are pullbacks along inclusions, so the de Rham homomorphism
commutes with them by its naturality `TauCeti.deRhamHom_map`
(`TauCeti.singularCohomologyMayerVietorisToProd_deRhamHom`,
`TauCeti.singularCohomologyMayerVietorisFromProd_deRhamHom`).

The proofs about integration follow Tau Ceti's `TauCeti.smoothMayerVietorisδ_ι` and
`SSet.mayerVietorisCochainδ_naturality`, which build a morphism of short complexes and apply
`HomologicalComplex.HomologySequence.δ_naturality` in the same way.

## Main results

* `TauCeti.deRhamIntegrationMayerVietoris`: integration as a morphism from the de Rham
  Mayer–Vietoris sequence to the cochain Mayer–Vietoris sequence of small smooth simplices.
* `TauCeti.deRhamCohomology.ofHom_mayerVietorisδ_comp_homologyMap_deRhamIntegration`: integration
  commutes with the two Mayer–Vietoris connecting maps.
* `TauCeti.singularCohomologyMayerVietorisToProd_deRhamHom`,
  `TauCeti.singularCohomologyMayerVietorisFromProd_deRhamHom`: the de Rham homomorphism commutes
  with the restriction maps of the de Rham and the singular Mayer–Vietoris sequences.

## References

* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Graduate Texts in Mathematics
  218, Springer, 2013, Chapter 18, proof of Theorem 18.14.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]

section Integration

variable [IsManifold I 2 M]

/-- **Integration maps the de Rham Mayer–Vietoris sequence to small smooth cochains.** For open
sets `U` and `V` of `M`, integration over smooth simplices on `U`, on `V` and on `U ⊓ V`, and on
`U ⊔ V` followed by restriction along `TauCeti.smallSmoothSingularSubcomplexToSup`, is a morphism
from the Mayer–Vietoris short complex of de Rham complexes to the cochain Mayer–Vietoris short
complex, with real coefficients, of the pushout square
`TauCeti.isPushout_smoothSingularSubcomplex_inter_smallSmoothSingularSubcomplex`. -/
def deRhamIntegrationMayerVietoris (U V : Opens M) :
    mayerVietorisShortComplex I U V ⟶
      SSet.mayerVietorisCochainShortComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
        (isPushout_smoothSingularSubcomplex_inter_smallSmoothSingularSubcomplex I U V).toCommSq
    where
  τ₁ := deRhamIntegration I (U ⊔ V : Opens M) ≫
    SSet.cochainComplexMap (smallSmoothSingularSubcomplexToSup I U V)
  τ₂ := biprod.map (deRhamIntegration I U) (deRhamIntegration I V)
  τ₃ := deRhamIntegration I (U ⊓ V : Opens M)
  comm₁₂ := by
    unfold mayerVietorisShortComplex
    apply biprod.hom_ext <;>
      simp [deRhamIntegration_naturality, ← SSet.cochainComplexMap_comp]
  comm₂₃ := by
    unfold mayerVietorisShortComplex
    apply biprod.hom_ext' <;>
      simp [deRhamIntegration_naturality]

-- Not `@[simp]`: the left side has the type of a morphism between the objects of the two short
-- complexes, which is the type of the right side only after unfolding them, so `simp` cannot close
-- the goal that the rewrite leaves.
/-- The first component of `TauCeti.deRhamIntegrationMayerVietoris` is integration on `U ⊔ V`
followed by restriction to the smooth simplices lying in `U` or in `V`. -/
theorem deRhamIntegrationMayerVietoris_τ₁ (U V : Opens M) :
    (deRhamIntegrationMayerVietoris I U V).τ₁ = deRhamIntegration I (U ⊔ V : Opens M) ≫
      SSet.cochainComplexMap (smallSmoothSingularSubcomplexToSup I U V) := (rfl)

-- Not `@[simp]`: the left side has the type of a morphism between the objects of the two short
-- complexes, which is the type of the right side only after unfolding them, so `simp` cannot close
-- the goal that the rewrite leaves.
/-- The second component of `TauCeti.deRhamIntegrationMayerVietoris` is integration on `U`
and on `V`. -/
theorem deRhamIntegrationMayerVietoris_τ₂ (U V : Opens M) :
    (deRhamIntegrationMayerVietoris I U V).τ₂ =
      biprod.map (deRhamIntegration I U) (deRhamIntegration I V) := (rfl)

-- Not `@[simp]`: the left side has the type of a morphism between the objects of the two short
-- complexes, which is the type of the right side only after unfolding them, so `simp` cannot close
-- the goal that the rewrite leaves.
/-- The third component of `TauCeti.deRhamIntegrationMayerVietoris` is integration on
`U ⊓ V`. -/
theorem deRhamIntegrationMayerVietoris_τ₃ (U V : Opens M) :
    (deRhamIntegrationMayerVietoris I U V).τ₃ = deRhamIntegration I (U ⊓ V : Opens M) := (rfl)

end Integration

namespace deRhamCohomology

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Integration commutes with the Mayer–Vietoris connecting maps.** For open sets `U` and `V`
of `M`, the de Rham Mayer–Vietoris connecting map `H^n_dR(U ⊓ V) → H^{n+1}_dR(U ⊔ V)` followed by
integration on `U ⊔ V` and restriction to the smooth simplices lying in `U` or in `V` equals
integration on `U ⊓ V` followed by the cochain Mayer–Vietoris connecting map of the pushout square
`TauCeti.isPushout_smoothSingularSubcomplex_inter_smallSmoothSingularSubcomplex`. The sign is
`+1`. -/
theorem ofHom_mayerVietorisδ_comp_homologyMap_deRhamIntegration (U V : Opens M) (n : ℕ) :
    ModuleCat.ofHom (mayerVietorisδ I U V n) ≫
        HomologicalComplex.homologyMap (deRhamIntegration I (U ⊔ V : Opens M)) (n + 1) ≫
          HomologicalComplex.homologyMap
            (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
              (smallSmoothSingularSubcomplexToSup I U V)) (n + 1) =
      HomologicalComplex.homologyMap (deRhamIntegration I (U ⊓ V : Opens M)) n ≫
        SSet.mayerVietorisCochainδ (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
          (isPushout_smoothSingularSubcomplex_inter_smallSmoothSingularSubcomplex I U V) n
          (n + 1) := by
  rw [← HomologicalComplex.homologyMap_comp, ← deRhamIntegrationMayerVietoris_τ₁,
    ← deRhamIntegrationMayerVietoris_τ₃, ofHom_mayerVietorisδ,
    SSet.mayerVietorisCochainδ_def (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) _ n (n + 1)]
  exact HomologicalComplex.HomologySequence.δ_naturality (deRhamIntegrationMayerVietoris I U V)
    _ _ n (n + 1) rfl

end deRhamCohomology

section Restriction

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  (U V : Opens M)

/-- **The de Rham homomorphism commutes with the restrictions to `U` and `V`.** For open sets `U`
and `V` of `M` and a de Rham class `c` of `M`, the singular Mayer–Vietoris map
`H^n(M) → H^n(U) × H^n(V)`, with real coefficients, sends the de Rham homomorphism of `c` to the
pair of the de Rham homomorphisms of the restrictions of `c` to `U` and to `V`. -/
theorem singularCohomologyMayerVietorisToProd_deRhamHom [SigmaCompactSpace M]
    [SigmaCompactSpace U] [SigmaCompactSpace V] (n : ℕ) (c : deRhamCohomology I M n) :
    TopCat.singularCohomologyMayerVietorisToProd (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
        (X := TopCat.of M) U V n (deRhamHom I M n c) =
      (deRhamHom I U n (deRhamCohomology.map Subtype.val contMDiff_subtypeVal n c),
        deRhamHom I V n (deRhamCohomology.map Subtype.val contMDiff_subtypeVal n c)) := by
  rw [TopCat.singularCohomologyMayerVietorisToProd_apply, deRhamHom_map, deRhamHom_map]
  -- The inclusions of `U` and of `V` in `M`, as continuous maps and as smooth maps, agree.
  rfl

/-- **The de Rham homomorphism commutes with the differences of restrictions to `U ⊓ V`.** For
open sets `U` and `V` of `M`, a de Rham class `a` of `U` and a de Rham class `b` of `V`, the
singular Mayer–Vietoris map `H^n(U) × H^n(V) → H^n(U ⊓ V)`, with real coefficients, sends the
pair of the de Rham homomorphisms of `a` and `b` to the de Rham homomorphism of the difference of
the restrictions of `a` and `b` to `U ⊓ V`, which is the image of `(a, b)` under the de Rham
Mayer–Vietoris map `TauCeti.deRhamCohomology.mayerVietorisFromProd`. -/
theorem singularCohomologyMayerVietorisFromProd_deRhamHom [SigmaCompactSpace U]
    [SigmaCompactSpace V] [SigmaCompactSpace (U ⊓ V : Opens M)] (n : ℕ)
    (a : deRhamCohomology I U n) (b : deRhamCohomology I V n) :
    TopCat.singularCohomologyMayerVietorisFromProd (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
        (X := TopCat.of M) U V n (deRhamHom I U n a, deRhamHom I V n b) =
      deRhamHom I (U ⊓ V : Opens M) n (deRhamCohomology.mayerVietorisFromProd I U V n (a, b)) := by
  rw [TopCat.singularCohomologyMayerVietorisFromProd_apply,
    deRhamCohomology.mayerVietorisFromProd_apply, map_sub, deRhamHom_map, deRhamHom_map]
  -- The inclusions of `U ⊓ V` in `U` and in `V`, as continuous maps and as smooth maps, agree.
  rfl

end Restriction

end TauCeti
