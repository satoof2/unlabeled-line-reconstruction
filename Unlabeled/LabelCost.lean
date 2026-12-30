module

public import Unlabeled.LabeledUpper
public import Unlabeled.LabeledCollision
public import Unlabeled.KnownCameraBoundary
public import Unlabeled.LineErrors
import Mathlib.Tactic

/-! §9. The cost of losing the labels with the camera sequence supplied.
Both experiments recover the same unordered world and use the same
occurrence tables, per-label budgets and per-view caps. -/
@[expose] public section
namespace Unlabeled.LabelCost
open CappedErrors

variable {F : Type} [Field F] {n m b c : ℕ}

theorem threshold_gap (hn : 9 ≤ n) (b : ℕ) :
    (n+1)*b+2 = (2*b+2) + (n-1)*b := by
  have h : n+1 = 2+(n-1) := by omega
  rw [h,add_mul]
  omega

structure Comparison (F : Type) [Field F] (n m b c : ℕ) : Prop where
  known : Prefix.Prescribed (KnownSources F n m b c) ↔ 2*b+2 ≤ m
  unknown : Prefix.Prescribed (UnknownSources F n m b c) ↔ (n+1)*b+2 ≤ m
  gap : (n+1)*b+2 = (2*b+2) + (n-1)*b

/-- The thresholds are attained minima, including when zero views are allowed. -/
theorem minima (h : ∀ m, Comparison F n m b c) :
    IsLeast {m | Prefix.Prescribed (KnownSources F n m b c)} (2*b+2) ∧
    IsLeast {m | Prefix.Prescribed (UnknownSources F n m b c)} ((n+1)*b+2) ∧
    (n+1)*b+2 - (2*b+2) = (n-1)*b := by
  refine ⟨⟨(h _).known.mpr le_rfl,fun m hm => (h m).known.mp hm⟩,
    ⟨(h _).unknown.mpr le_rfl,fun m hm => (h m).unknown.mp hm⟩,?_⟩
  rw [(h 0).gap,Nat.add_sub_cancel_left]

/-- Exactly the view counts for which knowing the labels changes generic
recoverability. Both sides still receive the same cameras. -/
theorem separation (h : Comparison F n m b c) :
    (Prefix.Prescribed (KnownSources F n m b c) ∧
      ¬ Prefix.Prescribed (UnknownSources F n m b c)) ↔
    2*b+2 ≤ m ∧ m < 2*b+2 + (n-1)*b := by
  rw [h.known,h.unknown,h.gap,not_le]

theorem strict_gap (hn : 9 ≤ n) (hb : 1 ≤ b) :
    2*b+2 < (n+1)*b+2 := by
  rw [threshold_gap hn]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hb)

theorem UnknownBoundary.fixed (h : UnknownBoundary F n b) :
    FixedCollisions false F n (m0 n b) b 1 := by
  intro U V hu hv
  obtain ⟨s,t,R,A,B,hs,ht,ne,cam,_⟩ := h hu hv
  exact ⟨s,t,R,A,B,hs,ht,ne,cam,by simp⟩

theorem not_known (h : FixedCollisions true F n m b c) :
    ¬ Prefix.Prescribed (KnownSources F n m b c) := by
  intro hu
  obtain ⟨s,t,R,A,B,hs,_,ne,cam,hid⟩ := h hu hu
  obtain ⟨ha,hb⟩ := hid rfl
  exact ne (hs s rfl R A ha t cam B hb).symm

theorem not_unknown (h : FixedCollisions false F n m b c) :
    ¬ Prefix.Prescribed (UnknownSources F n m b c) := by
  intro hu
  obtain ⟨s,t,R,A,B,hs,_,ne,cam,_⟩ := h hu hu
  exact ne (hs s rfl R A t cam B).symm

theorem unknown_upper (h : LineErrors.Theorem14 F n m b c) (hm : (n+1)*b+2 ≤ m) :
    Prefix.Prescribed (UnknownSources F n m b c) :=
  (h.sharp.mpr hm).mono fun _ hx => sources_subset_unknown hx.2

theorem compare_thresholds [Infinite F] (hn : 9 ≤ n) (hb : 1 ≤ b)
    (hl : m ≤ 2*b+1 → FixedCollisions true F n m b c)
    (hu : m ≤ m0 n b → FixedCollisions false F n m b c)
    (h : LineErrors.Theorem14 F n m b c) : Comparison F n m b c := by
  refine ⟨⟨?_,known_upper hn hb⟩,⟨?_,unknown_upper h⟩,threshold_gap hn b⟩
  · intro hg
    by_contra! hlt
    exact not_known (hl (by omega)) hg
  · intro hg
    by_contra! hlt
    exact not_unknown (hu (by unfold m0; omega)) hg

theorem unknown_lower [Infinite F] (h : UnknownBoundary F n b)
    (hc : 1 ≤ c) (hm : m ≤ m0 n b) : FixedCollisions false F n m b c :=
  FixedCollisions.lower (UnknownBoundary.fixed h) hm hc

theorem complex (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hcn : c ≤ n) :
    Comparison ℂ n m b c :=
  compare_thresholds hn hb (known_lower_complex hn hb hc)
    (unknown_lower (unknown_boundary_complex hn hb) hc) (LineErrors.complex hn hb hc hcn)

theorem real (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hcn : c ≤ n) :
    Comparison ℝ n m b c :=
  compare_thresholds hn hb (known_lower_real hn hb hc)
    (unknown_lower (unknown_boundary_real hn hb) hc) (LineErrors.real hn hb hc hcn)

end Unlabeled.LabelCost
