module

public import Unlabeled.Two
import Mathlib.Tactic.Module

@[expose] public noncomputable section
namespace Unlabeled.Transfer

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (A D : V →ₗ[F] V) (q r : V →ₗ[F] F)

/-- Equation (8) in the dual coordinates (7). -/
def T (x y : V) := r y • A x - q x • D y

theorem eliminate (x y : V) :
    r y • (A x, q x) - q x • (D y, r y) = (T A D q r x y, (0 : F)) := by
  ext <;> simp [T, mul_comm]

theorem zero_eval (x y : V) (hx : q x = 0) (hy : r y = 0) :
    T A D q r x y = 0 := by simp [T, hx, hy]

theorem zero_constraint (x y : V) (h : T A D q r x y = 0) (z : V) :
    ∃ c : F, T A D q r x y = c • z := ⟨0, by simp [h]⟩

/-- The image of the kernel is not contained in any one-dimensional space. -/
def Wide (B : V →ₗ[F] V) (s : V →ₗ[F] F) : Prop :=
  ∀ w : V, ∃ u, s u = 0 ∧ ∀ c : F, B u ≠ c • w

private theorem cancelScale {a b : F} (ha : a ≠ 0) {v w : V}
    (h : a • v = b • w) : v = (a⁻¹ * b) • w := by
  rw [mul_smul, ← h, inv_smul_smul₀ ha]

theorem left_slice (hd : Wide D r) (x : V) :
    (∃ w : V, ∀ y, ∃ c : F, T A D q r x y = c • w) ↔ q x = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    by_contra hn
    obtain ⟨y, hy, hy'⟩ := hd w
    obtain ⟨c, hc⟩ := hw y
    apply hy' ((q x)⁻¹ * -c)
    apply cancelScale hn
    simpa [T, hy] using congrArg Neg.neg hc
  · exact fun h => ⟨A x, fun y => ⟨r y, by simp [T, h]⟩⟩

theorem right_slice (ha : Wide A q) (y : V) :
    (∃ w : V, ∀ x, ∃ c : F, T A D q r x y = c • w) ↔ r y = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    by_contra hn
    obtain ⟨x, hx, hx'⟩ := ha w
    obtain ⟨c, hc⟩ := hw x
    exact hx' _ (cancelScale hn (by simpa [T, hx] using hc : r y • A x = c • w))
  · exact fun h => ⟨D y, fun x => ⟨-q x, by simp [T, h]⟩⟩

theorem residual (B E : V →ₗ[F] V) (k : F) (u v : V)
    (hu : q u = 1) (hv : r v = 1) :
    (∀ x y, T B E q r x y = k • T A D q r x y) ↔
    ∃ w : V, (∀ x, B x = k • A x + q x • w) ∧
      (∀ y, E y = k • D y + r y • w) := by
  constructor
  · intro h
    have hb (x : V) : B x = k • A x + q x • (E v - k • D v) := by
      have e := h x v
      simp only [T, hv, one_smul] at e
      rw [sub_eq_iff_eq_add.mp e]
      module
    refine ⟨_, hb, fun y => ?_⟩
    have e := h u y
    rw [T, T, hb, hu, one_smul, one_smul, one_smul] at e
    have ee := sub_eq_iff_eq_add.mp e
    have ey := eq_sub_of_add_eq ((add_comm _ _).trans ee.symm)
    rw [ey]
    module
  · rintro ⟨w, hb, he⟩ x y
    rw [T, T, hb, he]
    module

/-- Independent choices of world lines for three distinct labels. -/
theorem mixed111 {I L : Type*} [DecidableEq I] (i j k : I)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a b c : L) :
    ∃ f : I → L, f i = a ∧ f j = b ∧ f k = c :=
  ⟨fun t => if t = i then a else if t = j then b else c,
    by simp [Ne.symm ij, Ne.symm ik, Ne.symm jk]⟩

/-- The repeated label receives the common two-view lift. -/
theorem mixed21 {I L : Type*} [DecidableEq I] (i j : I)
    (ij : i ≠ j) (pair single : L) :
    ∃ f : I → L, f i = pair ∧ f j = single :=
  ⟨fun t => if t = i then pair else single, by simp [Ne.symm ij]⟩

end Unlabeled.Transfer
