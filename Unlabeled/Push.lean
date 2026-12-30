module

public import Unlabeled.BundleRelation

/-! # Proposition 11. Counting the specified restricted zeros. -/

@[expose] public noncomputable section
namespace Unlabeled.Push
open Module Bigraded ResidualSystem.Restricted ResidualChart
open scoped LinearAlgebra.Projectivization

variable {J : Finset (Fin 9)} {x y : Bundle.Tracks ℂ}

/-- The fixed input is used throughout the two graded sequences. -/
theorem specified (e : Param (2-J.card) J x) (f : Param (2-J.card) J y)
    (z : Bundle.Tracks ℂ) (p : Fin 9 → Fin 3) (h : J.card ≤ 2)
    (hs : FiniteSimple e f z p h) :
    (Nat.card (ZeroSet e f z p) : ℤ) =
      Count.bicoeff (2-J.card) (2-J.card) Count.segre := by
  obtain ⟨B,hB⟩ := BundleRelation.diagonal e f z p h hs
  exact HilbertSum.eq_bicoeff_segre_of_eventually_const (N₀ := B) (by omega) hB

private theorem projective_one {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (hd : finrank ℂ V = 1) :
    Subsingleton (ℙ ℂ V) ∧ Nonempty (ℙ ℂ V) := by
  let := finrank_pos_iff.mp (show 0 < finrank ℂ V by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  refine ⟨⟨fun a b => ?_⟩,⟨Projectivization.mk ℂ v hv⟩⟩
  induction a using Projectivization.ind with
  | h u hu =>
    induction b using Projectivization.ind with
    | h w hw =>
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
        ((finrank_eq_one_iff_of_ne_zero' w hw).mp hd u)

theorem base_one : Nat.card (ProductBase 0) = 1 := by
  obtain ⟨hs,⟨v⟩⟩ := projective_one (V := I 0 → ℂ) (by simp [I])
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun _ _ => Prod.ext (hs.elim _ _) (hs.elim _ _)⟩,⟨(v,v)⟩⟩

variable (e : Param 0 J x) (f : Param 0 J y) (z : Bundle.Tracks ℂ) (p : Fin 9 → Fin 3)

/-- The residual linear map on the quotient fiber. -/
def quotientRows (h : J.card ≤ 2) (a : ProductBase 0) :=
  (rows z p h x y).comp (Bundle.includeE (qrow e (point a)) (rrow f (point a)))

theorem kernel_eq (h : J.card ≤ 2) (a : ProductBase 0) :
    LinearMap.ker (quotientRows e f z p h a) = solution e f z p (point a) := by
  ext1 g
  exact (LinearMap.mem_ker.trans (rows_zero e f z p h a g))

variable [Finite (ZeroSet e f z p)]

/-- For two prescribed base tracks the fourteen rows on the fifteen-dimensional
quotient have a one-dimensional kernel at the unique base point. -/
theorem kernel_one (hJ : J.card = 2) (a : ProductBase 0) :
    finrank ℂ (Space e f z p a) = 1 := by
  have h : J.card ≤ 2 := hJ.le
  obtain ⟨i,j,hi,hj⟩ := pivots e f (point a)
  have hd := (Bundle.fiber_ranks (q := qrow e (point a)) (r := rrow f (point a))
    (fun he => hi (congrFun he i)) (fun he => hj (congrFun he j))).2
  have he := (quotientRows e f z p h a).finrank_range_add_finrank_ker
  rw [hd,kernel_eq] at he
  have hr := (LinearMap.range (quotientRows e f z p h a)).finrank_le
  rw [show finrank ℂ (Output J) = 14 by simp [Output,hJ]] at hr
  have hu := (ResidualSystem.Restricted.finite e f z p).1 a
  unfold Space at hu ⊢
  omega

theorem fiber_one (hJ : J.card = 2) (a : ProductBase 0) :
    Nat.card (ℙ ℂ (Space e f z p a)) = 1 :=
  Nat.card_eq_one_iff_unique.mpr (projective_one (kernel_one e f z p hJ a))

theorem pair_card (hJ : J.card = 2) : Nat.card (ZeroSet e f z p) = 1 := by
  obtain ⟨hs,⟨a⟩⟩ := Nat.card_eq_one_iff_unique.mp base_one
  obtain ⟨_,⟨v⟩⟩ := Nat.card_eq_one_iff_unique.mp (fiber_one e f z p hJ a)
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun _ _ => (ResidualSystem.Restricted.finite e f z p).2 (hs.elim _ _)⟩,⟨⟨a,v⟩⟩⟩

theorem pair_check (hJ : J.card = 2) :
    (Nat.card (ZeroSet e f z p) : ℤ) = Count.bicoeff 0 0 Count.segre := by
  rw [pair_card e f z p hJ,Count.bicoeff_segre_zero,Int.natCast_one]

end Unlabeled.Push
