module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Data.Fintype.BigOperators

/-! Simultaneous nonvanishing for the one-camera test of §9.5. -/

@[expose] public noncomputable section
namespace Unlabeled.DecoderGrid
open MvPolynomial
open scoped Classical

variable {K σ ι : Type*} [CommRing K] {κ : ι → Type*}

/-- Each condition has a component with a nonzero coefficient. -/
def CoeffTest (P : ∀ i, κ i → MvPolynomial σ K) : Prop :=
  ∀ i, ∃ j, ∃ m ∈ (P i j).support, (P i j).coeff m ≠ 0

/-- Components witnessing different conditions may have different indices. -/
def Satisfies (P : ∀ i, κ i → MvPolynomial σ K) (x : σ → K) : Prop :=
  ∀ i, ∃ j, eval x (P i j) ≠ 0

variable (P : ∀ i, κ i → MvPolynomial σ K)

theorem coeffTest_iff : CoeffTest P ↔ ∀ i, ∃ j, P i j ≠ 0 := by
  constructor
  · intro h i
    obtain ⟨j,m,_,hm⟩ := h i
    exact ⟨j, fun e => hm (by simp [e])⟩
  · intro h i
    obtain ⟨j,hj⟩ := h i
    obtain ⟨m,hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hj)
    exact ⟨j,m,hm,mem_support_iff.mp hm⟩

theorem coeffTest_of_point {x : σ → K} (h : Satisfies P x) : CoeffTest P := by
  apply (coeffTest_iff P).mpr
  intro i
  obtain ⟨j,hj⟩ := h i
  exact ⟨j,fun e => hj (by rw [e,map_zero])⟩

theorem empty_conditions [IsEmpty ι] (x : σ → K) : CoeffTest P ∧ Satisfies P x :=
  ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩

theorem empty_family (i : ι) [IsEmpty (κ i)] : ¬ CoeffTest P := by
  intro h
  obtain ⟨j,_⟩ := h i
  exact isEmptyElim j

variable [Fintype ι]

def selected (s : ∀ i, κ i) : MvPolynomial σ K := ∏ i, P i (s i)

theorem selected_eval (s : ∀ i, κ i) (x : σ → K) [IsDomain K] :
    eval x (selected P s) ≠ 0 ↔ ∀ i, eval x (P i (s i)) ≠ 0 := by
  rw [selected, map_prod, Finset.prod_ne_zero_iff]
  simp

theorem coeffTest_iff_selected [IsDomain K] :
    CoeffTest P ↔ ∃ s, selected P s ≠ 0 := by
  rw [coeffTest_iff]
  constructor
  · intro h
    choose s hs using h
    exact ⟨s, Finset.prod_ne_zero_iff.mpr fun i _ => hs i⟩
  · rintro ⟨s,hs⟩ i
    exact ⟨s i, Finset.prod_ne_zero_iff.mp hs i (Finset.mem_univ _)⟩

variable [Fintype σ] [IsDomain K]

/-- Arbitrary finite axes, with a separate strict degree bound on each axis. -/
theorem point_of_selected (s : ∀ i, κ i) (hs : selected P s ≠ 0)
    (axes : σ → Finset K) (hd : ∀ k, (selected P s).degreeOf k < (axes k).card) :
    ∃ x ∈ Fintype.piFinset axes, ∀ i, eval x (P i (s i)) ≠ 0 := by
  by_contra h
  apply hs
  apply eq_zero_of_eval_zero_at_prod_finset _ axes hd
  intro x hx
  by_contra he
  exact h ⟨x,Fintype.mem_piFinset.mpr hx,(selected_eval P s x).mp he⟩

theorem coeffTest_iff_point_infinite [Infinite K] : CoeffTest P ↔ ∃ x, Satisfies P x := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := (coeffTest_iff_selected P).mp h
    let axes := fun k => (Finset.range ((selected P s).degreeOf k + 1)).map
      (Infinite.natEmbedding K)
    obtain ⟨x,_,hx⟩ := point_of_selected P s hs axes (by simp [axes])
    exact ⟨x,fun i => ⟨s i,hx i⟩⟩
  · rintro ⟨x,hx⟩
    exact coeffTest_of_point P hx

variable [CharZero K]

def axis (K : Type*) [CommRing K] [CharZero K] (d : ℕ) : Finset K :=
  (Finset.range (d + 1)).map ⟨Nat.cast, Nat.cast_injective⟩

def grid (σ K : Type*) [Fintype σ] [CommRing K] [CharZero K] (d : ℕ) :
    Finset (σ → K) := Fintype.piFinset fun _ => axis K d

omit [IsDomain K] in
theorem grid_card (d : ℕ) :
    (grid σ K d).card = (d + 1) ^ Fintype.card σ := by
  simp [grid,axis]

omit [IsDomain K] in
theorem mem_grid (d : ℕ) (x : σ → K) :
    x ∈ grid σ K d ↔ ∀ k, ∃ a : ℕ, a ≤ d ∧ (a : K) = x k := by
  simp [grid,axis]

omit [IsDomain K] in
theorem grid_empty_variables [IsEmpty σ] (d : ℕ) : grid σ K d = {0} := by
  ext x
  rw [mem_grid, Finset.mem_singleton]
  exact ⟨fun _ => Subsingleton.elim _ _, fun _ k => isEmptyElim k⟩

theorem selected_grid (s : ∀ i, κ i) (hs : selected P s ≠ 0) {d : ℕ}
    (hd : (selected P s).totalDegree ≤ d) :
    ∃ x ∈ grid σ K d, ∀ i, eval x (P i (s i)) ≠ 0 := by
  apply point_of_selected P s hs (fun _ => axis K d)
  intro k
  simp only [axis, Finset.card_map, Finset.card_range]
  exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans hd)

theorem coeffTest_iff_selected_grid :
    CoeffTest P ↔ ∃ s, ∃ x ∈ grid σ K (selected P s).totalDegree,
      ∀ i, eval x (P i (s i)) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := (coeffTest_iff_selected P).mp h
    exact ⟨s,selected_grid P s hs le_rfl⟩
  · rintro ⟨s,x,_,hx⟩
    exact coeffTest_of_point P (x := x) fun i => ⟨s i,hx i⟩

theorem coeffTest_iff_grid_of_bound (d : ℕ) (hd : ∀ s, (selected P s).totalDegree ≤ d) :
    CoeffTest P ↔ ∃ x ∈ grid σ K d, Satisfies P x := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := (coeffTest_iff_selected P).mp h
    obtain ⟨x,hx,he⟩ := selected_grid P s hs (hd s)
    exact ⟨x,hx,fun i => ⟨s i,he i⟩⟩
  · rintro ⟨x,_,hx⟩
    exact coeffTest_of_point P hx

theorem coeffTest_iff_point : CoeffTest P ↔ ∃ x, Satisfies P x := by
  constructor
  · intro h
    obtain ⟨s,x,_,hx⟩ := (coeffTest_iff_selected_grid P).mp h
    exact ⟨x,fun i => ⟨s i,hx i⟩⟩
  · rintro ⟨x,hx⟩
    exact coeffTest_of_point P hx

theorem empty_variables [IsEmpty σ] : CoeffTest P ↔ Satisfies P 0 := by
  rw [coeffTest_iff_point]
  exact ⟨fun ⟨x,hx⟩ => Subsingleton.elim x (0 : σ → K) ▸ hx, fun h => ⟨0,h⟩⟩

variable [∀ i, Fintype (κ i)]

/-- A uniform degree bound computed before selecting components. -/
def bound : ℕ := ∑ i, Finset.univ.sup fun j => (P i j).totalDegree

omit [Fintype σ] [IsDomain K] [CharZero K] in
theorem selected_le_bound (s : ∀ i, κ i) : (selected P s).totalDegree ≤ bound P :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
    Finset.le_sup (f := fun j => (P i j).totalDegree) (Finset.mem_univ (s i)))

omit [IsDomain K] [CharZero K] [Fintype σ] in
theorem bound_empty [IsEmpty ι] : bound P = 0 := by simp [bound]

theorem coeffTest_iff_grid :
    CoeffTest P ↔ ∃ x ∈ grid σ K (bound P), Satisfies P x :=
  coeffTest_iff_grid_of_bound P _ (selected_le_bound P)

end Unlabeled.DecoderGrid
