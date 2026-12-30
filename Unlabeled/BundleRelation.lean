module

public import Unlabeled.ZeroDegree
public import Unlabeled.BundleSum

/-! # Proposition 11. Alternating dimensions for the specified residual system. -/

@[expose] public noncomputable section
namespace Unlabeled.BundleRelation
open ResidualSystem.Restricted ResidualChart HilbertSum

variable {J : Finset (Fin 9)} {x y : Bundle.Tracks ℂ}
    (e : Param (2-J.card) J x) (f : Param (2-J.card) J y)
    (z : Bundle.Tracks ℂ) (p : Fin 9 → Fin 3) (hJ : J.card ≤ 2)

/-- One threshold works for both base degrees and all fiber degrees.
The finite set of specified zeros may be empty. -/
theorem restricted_sum (hs : FiniteSimple e f z p hJ) :
    ∃ B : ℕ, ∀ N M : ℕ, B ≤ N → B ≤ M →
      tripleSum (2-J.card) N M = (Nat.card (ZeroSet e f z p) : ℤ) := by
  let := hs.1
  exact BundleSum.restricted_sum e f z p hJ
    (ZeroDegree.finiteSimple_large e f z p hJ hs)

/-- Diagonal specialization for HilbertSum.eq_bicoeff_segre_of_eventually_const. -/
theorem diagonal (hs : FiniteSimple e f z p hJ) :
    ∃ B : ℕ, ∀ n ≥ B, tripleSum (2-J.card) n n = (Nat.card (ZeroSet e f z p) : ℤ) := by
  obtain ⟨B,hB⟩ := restricted_sum e f z p hJ hs
  exact ⟨B,fun n hn => hB n n hn hn⟩

end Unlabeled.BundleRelation
