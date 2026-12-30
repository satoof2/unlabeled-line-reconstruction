module

public import Unlabeled.SevenJet
public import Unlabeled.EightJet

/-!
# Concrete certificates for Lemma 8

Both fields use the same integer input and the same free columns. The kernel matrices
are constructed over the target field. The conclusions here concern the algebraic
variations at the two appendix inputs, before passage to a generic point.
-/

@[expose] public noncomputable section
namespace Unlabeled.JetCert

open Modular JetInput SevenJet EightJet CubicPencil Matrix

abbrev Residue := ZMod certPrime

/-- Prefix and full ranks, camera ranks in view order, and all normalization pivots. -/
structure Ranks (L : Type*) [Field L] : Prop where
  prefix7 : (F7.map (Int.cast : ℤ → L)).rank = 56
  full7 : (J7.map (Int.cast : ℤ → L)).rank = 68
  cameras7 :
    (T7v0.map (Int.cast : ℤ → L)).rank = 11 ∧
    (T7v1.map (Int.cast : ℤ → L)).rank = 11 ∧
    (T7v2.map (Int.cast : ℤ → L)).rank = 11 ∧
    (T7v3.map (Int.cast : ℤ → L)).rank = 11 ∧
    (T7v4.map (Int.cast : ℤ → L)).rank = 11
  pivots7 : Units7 L
  prefix8 : (F8.map (Int.cast : ℤ → L)).rank = 48
  full8 : (J8.map (Int.cast : ℤ → L)).rank = 61
  cameras8 :
    (T8v0.map (Int.cast : ℤ → L)).rank = 11 ∧
    (T8v1.map (Int.cast : ℤ → L)).rank = 11 ∧
    (T8v2.map (Int.cast : ℤ → L)).rank = 11 ∧
    (T8v3.map (Int.cast : ℤ → L)).rank = 11
  pivots8 : Units8 L

theorem ranks_mod : Ranks Residue :=
  ⟨F7_rank_mod, J7_rank_mod, ⟨T7v0_rank_mod, T7v1_rank_mod, T7v2_rank_mod,
    T7v3_rank_mod, T7v4_rank_mod⟩, units7_mod, F8_rank_mod, J8_rank_mod,
    ⟨T8v0_rank_mod, T8v1_rank_mod, T8v2_rank_mod, T8v3_rank_mod⟩, units8_mod⟩

variable (L : Type*) [Field L]

/-- The four cubics use the two normalized kernel columns and the appendix row triples. -/
def pencilForms := forms (varB8 L fun i => V8 L i 0) (varB8 L fun i => V8 L i 1)
  CubicPencil.rows CubicPencil.cols

structure Pencil : Prop where
  evaluation : (tableB8 L).det ≠ 0
  coefficients : (coeffs (varB8 L fun i => V8 L i 0) (varB8 L fun i => V8 L i 1)
    CubicPencil.rows CubicPencil.cols).det ≠ 0
  independent : LinearIndependent L (pencilForms L)
  span : Submodule.span L (Set.range (pencilForms L)) =
    MvPolynomial.homogeneousSubmodule (Fin 2) L 3
  directions : ∀ a b : L, a ≠ 0 ∨ b ≠ 0 →
    3 ≤ (a • varB8 L (fun i => V8 L i 0) + b • varB8 L (fun i => V8 L i 1)).rank

theorem pencil_of_det (h : (tableB8 L).det ≠ 0) : Pencil L :=
  ⟨h, coeffs_det_ne_zero h, linearIndependent_forms h, appendix_span h,
    appendix_three_le_rank h⟩

/-- Values before clearing the denominators of the normalized solutions. -/
structure Appendix : Prop where
  prime : Nat.Prime certPrime
  ranks : Ranks Residue
  border7 : (S7.map (Int.cast : ℤ → Residue)).det = 226526
  border8 : (S8.map (Int.cast : ℤ → Residue)).det = 882741
  flat7 : (minorA7 Residue).det = 775314
  flat8 : (minorA8 Residue).det = 692652
  join8 : (minorJ8 Residue).det = 758919
  entry7 : varB7 Residue (fun i => V7 Residue i 0) 0 0 = 747319
  values : tableB8 Residue =
    !![299041, 765004, 388552, 129736; 466432, 5604, 411661, 152058;
       231352, 454851, 187808, 663404; 755634, 169993, 665778, 451324]
  determinant : (tableB8 Residue).det = 947358
  pencil : Pencil Residue

theorem appendix : Appendix :=
  ⟨prime_certPrime, ranks_mod, S7_det, S8_det, minorA7_mod, minorA8_mod, minorJ8_mod,
    varB7_mod, tableB8_mod, det_tableB8_mod, pencil_of_det _ (by
      rw [det_tableB8_mod]
      decide +kernel)⟩

structure TestA : Prop where
  minor7 : (minorA7 L).det ≠ 0
  rank7 : 2 ≤ (flatA7 L).rank
  minor8 : (minorA8 L).det ≠ 0
  rank8 : 3 ≤ (flatA8 L).rank
  imageMinor : (minorJ8 L).det ≠ 0
  images : Submodule.span L (Set.range (joinA8 L).row) =
    (conormal8 L).map (K8 L).vecMulLinear
  quotientDim : Module.finrank L ((conormal8 L).map (K8 L).vecMulLinear) = 2
  imageRank : (joinA8 L).rank = 2

structure TestB : Prop where
  entry7 : varB7 L (fun i => V7 L i 0) 0 0 ≠ 0
  pencil8 : Pencil L
  kernel7 : ∀ v : Fin 57 → L, F7.map (Int.cast : ℤ → L) *ᵥ v = 0 → v ≠ 0 →
    1 ≤ (varB7 L v).rank
  kernel8 : ∀ v : Fin 50 → L, F8.map (Int.cast : ℤ → L) *ᵥ v = 0 → v ≠ 0 →
    3 ≤ (varB8 L v).rank

variable [CharZero L]

theorem ranks : Ranks L :=
  ⟨F7_rank L, J7_rank L, ⟨T7v0_rank L, T7v1_rank L, T7v2_rank L, T7v3_rank L,
    T7v4_rank L⟩, units7 L, F8_rank L, J8_rank L,
    ⟨T8v0_rank L, T8v1_rank L, T8v2_rank L, T8v3_rank L⟩, units8 L⟩

theorem testA : TestA L :=
  ⟨minorA7_ne L, two_le_rank_flatA7 L, minorA8_ne L, three_le_rank_flatA8 L,
    minorJ8_ne L, span_joinA8 L, finrank_map_conormal8 L, rank_joinA8 L⟩

theorem testB : TestB L :=
  ⟨varB7_V7_ne L, pencil_of_det L (tableB8_ne L),
    fun _ => one_le_rank_varB7, fun _ => three_le_rank_varB8⟩

/-- The two concrete inputs for the genericity argument of Lemma 8. -/
theorem certificate : Appendix ∧ Ranks L ∧ TestA L ∧ TestB L :=
  ⟨appendix, ranks L, testA L, testB L⟩

end Unlabeled.JetCert
