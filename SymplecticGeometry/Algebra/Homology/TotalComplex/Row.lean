/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly
import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# The total complex of a double complex concentrated in one row

For a double complex `L` indexed by `ℤ × ℤ` whose rows `L.flip.X q` vanish for `q ≠ c`, the total
complex of `L` is the row `c` shifted by `-c`
(`HomologicalComplex₂.shiftFlipXIsoTotalOfIsZero`), naturally in `L`. This is Tau Ceti's
`HomologicalComplex₂.shiftIsoTotalOfIsZero`, for a double complex concentrated in one column,
applied to the flip of `L`, followed by Mathlib's isomorphism
`HomologicalComplex₂.totalFlipIso` between the total complexes of `L.flip` and `L`.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C]
  (L : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [L.HasTotal (ComplexShape.up ℤ)] (c : ℤ) (hL : ∀ q, q ≠ c → IsZero (L.flip.X q))

/-- The total complex of a double complex concentrated in the row `c` is that row shifted by
`-c`. -/
noncomputable def shiftFlipXIsoTotalOfIsZero :
    (L.flip.X c)⟦-c⟧ ≅ L.total (ComplexShape.up ℤ) :=
  L.flip.shiftIsoTotalOfIsZero c hL ≪≫ L.totalFlipIso (ComplexShape.up ℤ)

omit [L.HasTotal (ComplexShape.up ℤ)] in
/-- The isomorphism `shiftFlipXIsoTotalOfIsZero` is natural in double complexes concentrated in
the row `c`. -/
@[reassoc]
lemma shiftFlipXIsoTotalOfIsZero_hom_naturality
    {K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
    [K.HasTotal (ComplexShape.up ℤ)] [L.HasTotal (ComplexShape.up ℤ)]
    (hK : ∀ q, q ≠ c → IsZero (K.flip.X q)) (f : K ⟶ L) :
    (((flipFunctor C _ _).map f).f c)⟦-c⟧' ≫ (L.shiftFlipXIsoTotalOfIsZero c hL).hom =
      (K.shiftFlipXIsoTotalOfIsZero c hK).hom ≫ total.map f (ComplexShape.up ℤ) := by
  simp only [shiftFlipXIsoTotalOfIsZero, Iso.trans_hom, Category.assoc,
    ← total_map_flip_totalFlipIso_hom]
  exact shiftIsoTotalOfIsZero_hom_naturality_assoc
    ((flipFunctor C _ _).obj L) c hL hK ((flipFunctor C _ _).map f) _

end HomologicalComplex₂

end
