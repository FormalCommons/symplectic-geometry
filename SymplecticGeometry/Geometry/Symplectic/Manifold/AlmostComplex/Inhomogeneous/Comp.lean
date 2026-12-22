/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# Reparametrizing domain-dependent hom sections along the domain

This file is a part of Tau Ceti's file
`TauCeti/Geometry/Symplectic/Manifold/AlmostComplex/Inhomogeneous/Comp.lean`, as of the commit
`9417c6f053` of Tau Ceti, from which it was copied (the file was last changed in Tau Ceti's
commit `f16a1e54ae`). It contains two steps of the construction of Tau Ceti's
`TauCeti.InhomogeneousTerm.comp`, and not that construction itself, which the library takes
from Tau Ceti:

* `TauCeti.InhomogeneousTerm.compField`: the field `(x, y) ↦ A(g x, y) ∘ dg_x` of a hom section
  `A` over `P × M` reparametrized along a map `g : Q → P`;
* `TauCeti.InhomogeneousTerm.contMDiff_compField`: that field is a jointly `Cⁿ` hom section
  when `g` is `C^{n+1}`.

They are stated under their Tau Ceti names and namespace, with Tau Ceti's statements, proofs and
docstrings. The changes are these: they are public, where Tau Ceti's are `private`, and
`compField` is `@[expose]`, so that other files can evaluate it, since
`SymplecticGeometry/Geometry/Symplectic/StableMap/Thickening/Equivariant.lean` reparametrizes
hom sections that are not inhomogeneous terms; the variables of the section that they do not use
are left out, and the imports are those that they need. Because of the first change, a move of
Tau Ceti past this commit keeps this file: it can be deleted only once Tau Ceti makes these
declarations public.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B (inhomogeneous Cauchy--Riemann equations).
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M EP HP P EQ HQ Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]
  {n : ℕ∞}

namespace InhomogeneousTerm

variable [FiniteDimensional ℝ EP] [FiniteDimensional ℝ EQ]

/-- The field `(x, y) ↦ ν(g x, y) ∘ dg_x` underlying the reparametrization of an inhomogeneous
term along `g`. -/
@[expose] def compField (A : DomainDependentHomSection I M IP P n) (g : Q → P) (q : Q × M) :
    TangentSpace IQ q.1 →L[ℝ] TangentSpace I q.2 :=
  A.tangentHom (g q.1, q.2) ∘L mfderiv IQ IP g q.1

/-- The field `(x, y) ↦ ν(g x, y) ∘ dg_x` is a jointly `Cⁿ` Hom section when `g` is `C^{n+1}`. -/
theorem contMDiff_compField (A : DomainDependentHomSection I M IP P n) {g : Q → P}
    (hg : ContMDiff IQ IP (n + 1) g) :
    ContMDiff (IQ.prod I) ((IQ.prod I).prod 𝓘(ℝ, EQ →L[ℝ] E)) n
      (fun q : Q × M ↦ TotalSpace.mk' (EQ →L[ℝ] E)
        (E := fun q : Q × M ↦ horizontalTangentBundle I M IQ Q q →L[ℝ]
          verticalTangentBundle I M IQ Q q) q (compField A g q)) := by
  refine (TauCeti.contMDiff_hom_bundle_iff (E₁ := horizontalTangentBundle I M IQ Q)
    (E₂ := verticalTangentBundle I M IQ Q) (compField A g)).2 ?_
  have hg' : ContMDiff IQ IP n g := hg.of_le le_self_add
  -- Push a horizontal vector at `(x, y)` forward along `dg_x` to a horizontal vector at
  -- `(g x, y)`.
  have hT : ContMDiff (IQ.prod 𝓘(ℝ, EQ)) (IP.prod 𝓘(ℝ, EP)) n (tangentMap IQ IP g) :=
    hg.contMDiff_tangentMap le_rfl
  have hS : ContMDiff ((IQ.prod I).prod 𝓘(ℝ, EQ)) ((IP.prod I).prod 𝓘(ℝ, EP)) n
      (fun p : TotalSpace EQ (horizontalTangentBundle I M IQ Q) ↦
        (⟨(g p.proj.1, p.proj.2), mfderiv IQ IP g p.proj.1 p.snd⟩ :
          TotalSpace EP (horizontalTangentBundle I M IP P))) := by
    refine (Bundle.Pullback.contMDiff_iff
      (ContMDiffMap.fst : C^∞⟮IP.prod I, P × M; IP, P⟯) contMDiff_fst).2 ⟨?_, ?_⟩
    · exact (hg'.comp (contMDiff_fst.comp (contMDiff_proj _))).prodMk
        (contMDiff_snd.comp (contMDiff_proj _))
    · exact hT.comp (Bundle.Pullback.contMDiff_lift
        (ContMDiffMap.fst : C^∞⟮IQ.prod I, Q × M; IQ, Q⟯) contMDiff_fst)
  -- Apply `A` there and read the result as a vector tangent to `M`.
  have hA := (TauCeti.contMDiff_hom_bundle_iff (E₁ := horizontalTangentBundle I M IP P)
    (E₂ := verticalTangentBundle I M IP P) A.tangentHom).1 A.contMDiff_tangentHom
  have hV := (Bundle.Pullback.contMDiff_lift
    (ContMDiffMap.snd : C^∞⟮IP.prod I, P × M; I, M⟯) contMDiff_snd).comp (hA.comp hS)
  exact (Bundle.Pullback.contMDiff_iff
    (ContMDiffMap.snd : C^∞⟮IQ.prod I, Q × M; I, M⟯) contMDiff_snd).2
      ⟨contMDiff_proj _, hV⟩

end InhomogeneousTerm

end TauCeti

end
