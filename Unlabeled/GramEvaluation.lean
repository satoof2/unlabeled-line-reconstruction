module

public import Unlabeled.DetWorld
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Recovering trace data from the six-line determinant

The first three frames are vertical, horizontal and the identity graph. Matching
evaluations determine all edges. A further evaluation detects the cyclic triple trace.
-/
@[expose] public noncomputable section
namespace Unlabeled.GramEvaluation
open Matrix Det SixPerm
open scoped Classical
variable {K : Type*} [Field K]
abbrev Two (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev Triple (K : Type*) := Fin 3 → Two K

def lower (X : Triple K) : Fin 6 → Two K := ![1,0,1,X 0,X 1,X 2]

def upper (i : Fin 6) : Two K := if i = 0 then 0 else 1

def graphFrames (X : Triple K) : Frame6 K := fun i s =>
  ![upper i 0 s, upper i 1 s,
    lower X i 0 s, lower X i 1 s]

def matchingProduct (g : Fin 6 → Fin 6 → K) (p : Equiv.Perm (Fin 6)) :=
  ∏ k : Fin 3, g (p (pairIndex (k,0))) (p (pairIndex (k,1)))

private theorem compare (b : Fin 6 → Fin 6 → K)
    (hn : ∀ i j, i ≠ j → b i j ≠ 0) (hz : ∀ i, i ≠ 0 → b 0 i = 1)
    {c : K} (hp : ∀ p, matchingProduct b p = c)
    (i j k : Fin 6) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hik : i ≠ k) (hjk : j ≠ k) : b i k = b j k := by
  by_cases hij : i = j
  · rw [hij]
  have hf : Function.Injective (![0,1,2,3] : Fin 4 → Fin 6) := by
    intro a d
    revert a d
    decide
  have hg : Function.Injective (![0,i,j,k] : Fin 4 → Fin 6) := by
    intro a d
    fin_cases a <;> fin_cases d <;> simp_all <;> grind
  obtain ⟨p,h⟩ := Equiv.Perm.exists_extending_pair _ _ hf hg
  have eq := (hp (p * Equiv.swap 1 2)).trans (hp p).symm
  have h0 : p 0 = 0 := h 0
  have h1 : p 1 = i := h 1
  have h2 : p 2 = j := h 2
  have h3 : p 3 = k := h 3
  have prod (s : Equiv.Perm (Fin 6)) : matchingProduct b s =
      b (s 0) (s 1) * b (s 2) (s 3) * b (s 4) (s 5) := by
    rw [matchingProduct, Fin.prod_univ_three]
    rfl
  rw [prod, prod] at eq
  simp [Equiv.swap_apply_def,h0,h1,h2,h3,hz i hi,hz j hj] at eq
  exact eq.resolve_right (hn _ _ (p.injective.ne (by decide : (4 : Fin 6) ≠ 5)))

theorem normalized_edges_eq {g f : Fin 6 → Fin 6 → K} {c : K}
    (hg : ∀ i j, i ≠ j → g i j ≠ 0) (hf : ∀ i j, i ≠ j → f i j ≠ 0)
    (sg : ∀ i j, g i j = g j i) (sf : ∀ i j, f i j = f j i)
    (h0 : ∀ i, i ≠ 0 → f 0 i = g 0 i) (h12 : f 1 2 = g 1 2)
    (hp : ∀ p, matchingProduct f p = matchingProduct g p * c) :
    (∀ i j, i ≠ j → f i j = g i j) ∧ c = 1 := by
  let b := fun i j => f i j / g i j
  have hn : ∀ i j, i ≠ j → b i j ≠ 0 := fun i j h => div_ne_zero (hf i j h) (hg i j h)
  have hz : ∀ i, i ≠ 0 → b 0 i = 1 := fun i h => by
    unfold b; rw [h0 i h, div_self (hg _ _ h.symm)]
  have hs (i j) : b i j = b j i := by unfold b; rw [sf i j,sg i j]
  have he (p : Equiv.Perm (Fin 6)) : matchingProduct b p = c := by
    have h : matchingProduct g p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ =>
      hg _ _ (p.injective.ne (pairIndex.injective.ne (by simp)))
    rw [show matchingProduct b p = matchingProduct f p / matchingProduct g p from
      Finset.prod_div_distrib _ _, hp, mul_comm, mul_div_cancel_right₀ _ h]
  have h := compare b hn hz he
  have one : b 1 2 = 1 := by unfold b; rw [h12, div_self (hg _ _ (by decide))]
  have aux (k : Fin 6) (hk : k ≠ 0) (hk1 : k ≠ 1) : b 1 k = 1 := by
    rw [hs, h k 2 1 hk (by decide) (by decide) hk1 (by decide), hs 2, one]
  have all (i j : Fin 6) (hij : i ≠ j) : b i j = 1 := by
    by_cases hi : i = 0
    · subst i; exact hz _ hij.symm
    by_cases hj : j = 0
    · subst j; rw [hs,hz _ hi]
    by_cases hj1 : j = 1
    · subst j; rw [hs,aux _ hi hij]
    rw [h i 1 j hi (by decide) hj hij (Ne.symm hj1),aux _ hj hj1]
  refine ⟨fun i j hij => (div_eq_one_iff_eq (hg i j hij)).mp (all i j hij), ?_⟩
  rw [← he 1,matchingProduct]
  exact Finset.prod_eq_one fun k _ => all _ _ (pairIndex.injective.ne (by simp))


private theorem four (M : Matrix (Fin 4) (Fin 4) K) : M.det =
    (-1)^0 * M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2
      - M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1
      + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) +
    (-1)^1 * M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2
      - M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0
      + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
    (-1)^2 * M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1
      - M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0
      + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) +
    (-1)^3 * M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1
      - M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0
      + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin_three]
  rfl

def special : Reps6 K :=
  ![![0,1,0], ![1,0,0], ![0,0,1], ![1,1,0], ![0,1,1], ![1,0,1]]

-- Reorder whole pairs of columns, preserving the determinant sign.
private def perm : Equiv.Perm (Fin 12) :=
  Equiv.ofBijective ![6,7,0,1,8,9,4,5,2,3,10,11]
    (Finite.injective_iff_bijective.mp (by intro i j; revert i j; decide +kernel))

private theorem sign_perm : Equiv.Perm.sign perm = 1 := by
  let p : Equiv.Perm (Fin 6) := Equiv.ofBijective ![3,0,4,2,1,5]
    (Finite.injective_iff_bijective.mp (by intro i j; revert i j; decide +kernel))
  let a : Equiv.Perm (Fin 6 × Fin 2) := Equiv.prodCongrLeft fun _ => p
  have h : ∀ i, rows (a i) = perm (rows i) := by decide +kernel
  rw [Equiv.Perm.sign_eq_sign_of_equiv perm a rows.symm (by
    intro i
    apply rows.injective
    simp [h])]
  simp [a,Equiv.Perm.sign_prodCongrLeft]

private def U (A : Two K) : Matrix (Fin 4) (Fin 4) K :=
  !![0,0,1,0; 0,0,0,1; A 0 0,A 1 0,0,0; A 0 1,A 1 1,0,0]
private def V : Matrix (Fin 4) (Fin 4) K :=
  !![1,0,1,0; 0,1,0,1; 1,0,0,0; 0,1,0,0]
private def W (B C : Two K) : Matrix (Fin 4) (Fin 4) K :=
  !![0,0,B 0 0,B 1 0; 0,0,B 0 1,B 1 1;
     C 0 0,C 1 0,C 0 0,C 1 0; C 0 1,C 1 1,C 0 1,C 1 1]

private def split : Fin 4 ⊕ (Fin 4 ⊕ Fin 4) ≃ Fin 12 :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

set_option maxHeartbeats 2000000 in
/-- The first four equations remove coordinates 6,7,0,1. The next four
have unit pivots in 8,9,4,5, leaving a four by four Schur complement. -/
private theorem reduce (X : Triple K) :
    (cameraMatrix special (graphFrames X)).det =
    (W (X 1) (X 2) - V * U (X 0)).det := by
  let M := ((cameraMatrix special (graphFrames X)).submatrix id perm).submatrix split split
  have e : M = fromBlocks 1 0 (M.submatrix Sum.inr Sum.inl)
      (fromBlocks 1 (U (X 0)) V (W (X 1) (X 2))) := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j)
    all_goals try rfl
    all_goals
      fin_cases i <;> fin_cases j <;> unfold M <;>
        rw [submatrix_apply, submatrix_apply, cameraMatrix_apply] <;>
        first | exact zero_mul _ | exact one_mul _
  have h := congrArg Matrix.det e
  unfold M at h
  rw [det_submatrix_equiv_self, det_permute', sign_perm, det_fromBlocks_zero₁₂,
    det_one, one_mul, det_fromBlocks_one₁₁] at h
  simpa using h

def E (A B C : Two K) :=
  C.det * (1-B).det + A.det * (1-C).det +
  (C.trace - C.det) * ((1-B.trace)*A.trace + (A*B).trace) -
  (1-B.trace)*(A*C).trace

set_option maxHeartbeats 2000000 in
/-- The first four equations remove coordinates 6,7,0,1. The next four
have unit pivots in 8,9,4,5, leaving a four by four Schur complement. -/
private theorem reduced_formula (A B C : Two K) :
    (W B C - V * U A).det = E A B C - (C*A*B).trace := by
  rw [four]
  simp [U,V,W,E,trace_fin_two,det_fin_two,Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

theorem det_graph_special (X : Triple K) :
    (cameraMatrix special (graphFrames X)).det =
    E (X 0) (X 1) (X 2) - (X 2 * X 0 * X 1).trace := by
  rw [reduce,reduced_formula]

private def stack4 (P A Q B : Two K) : Matrix (Fin 4) (Fin 4) K :=
  !![P 0 0,P 1 0,A 0 0,A 1 0; P 0 1,P 1 1,A 0 1,A 1 1;
     Q 0 0,Q 1 0,B 0 0,B 1 0; Q 0 1,Q 1 1,B 0 1,B 1 1]

private theorem edge_stack (X : Triple K) (i j : Fin 6) :
    edge (graphFrames X) i j = (stack4 (upper i) (lower X i) (upper j) (lower X j)).det := by
  unfold edge
  congr 1
  ext r c
  fin_cases r <;> fin_cases c <;> rfl

private theorem edge_symm (X : Triple K) (i j : Fin 6) :
    edge (graphFrames X) i j = edge (graphFrames X) j i := by
  rw [edge_stack,edge_stack,four,four]
  simp [stack4]
  ring

theorem edge_zero (X : Triple K) (i : Fin 6) (hi : i ≠ 0) :
    edge (graphFrames X) 0 i = 1 := by
  rw [edge_stack, four]
  simp [stack4, upper, hi, lower]

theorem edge_graph (X : Triple K) (i j : Fin 6) (hi : i ≠ 0) (hj : j ≠ 0) :
    edge (graphFrames X) i j = (lower X i - lower X j).det := by
  rw [edge_stack, four, det_fin_two]
  simp [stack4, upper, hi, hj]
  ring

private theorem base_edge (X : Triple K) : edge (graphFrames X) 1 2 = 1 := by
  rw [edge_graph X 1 2 (by decide) (by decide)]
  simp [lower,det_fin_two]

theorem graph_edges_eq (X Y : Triple K) (hx : PairwiseSkew (graphFrames X))
    (hy : PairwiseSkew (graphFrames Y)) {c : K}
    (hp : ∀ h : Reps6 K, (cameraMatrix h (graphFrames Y)).det =
      (cameraMatrix h (graphFrames X)).det * c) :
    (∀ i j, i ≠ j → edge (graphFrames Y) i j = edge (graphFrames X) i j) ∧ c = 1 := by
  refine normalized_edges_eq hx hy (edge_symm X) (edge_symm Y)
    (fun i hi => (edge_zero Y i hi).trans (edge_zero X i hi).symm)
    ((base_edge Y).trans (base_edge X).symm) ?_
  intro p
  have e := hp (standard ∘ p.symm)
  rw [matching,matching] at e
  exact e

private theorem trace_identity (A : Two K) : A.trace = 1 + A.det - (1-A).det := by
  simp [trace_fin_two,det_fin_two]
  ring

private theorem pair_identity (A B : Two K) :
    (A*B).trace = (A-B).det - A.det - B.det + A.trace * B.trace := by
  simp [trace_fin_two,det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

/-- The ten quantities in the order used for simultaneous conjugacy.
The multiplier is on the right, as in the evaluation of Det.det_proportional. -/
theorem traces_of_proportional (X Y : Triple K) (hx : PairwiseSkew (graphFrames X))
    (hy : PairwiseSkew (graphFrames Y)) {c : K}
    (hp : ∀ h : Reps6 K, (cameraMatrix h (graphFrames Y)).det =
      (cameraMatrix h (graphFrames X)).det * c) :
    (X 0).trace = (Y 0).trace ∧ (X 0).det = (Y 0).det ∧
    (X 1).trace = (Y 1).trace ∧ (X 1).det = (Y 1).det ∧
    (X 2).trace = (Y 2).trace ∧ (X 2).det = (Y 2).det ∧
    (X 0 * X 1).trace = (Y 0 * Y 1).trace ∧
    (X 0 * X 2).trace = (Y 0 * Y 2).trace ∧
    (X 1 * X 2).trace = (Y 1 * Y 2).trace ∧
    (X 0 * X 1 * X 2).trace = (Y 0 * Y 1 * Y 2).trace := by
  obtain ⟨he,rfl⟩ := graph_edges_eq X Y hx hy hp
  have hd (i j : Fin 6) (hi : i ≠ 0) (hj : j ≠ 0) :
      (lower X i - lower X j).det = (lower Y i - lower Y j).det := by
    by_cases hij : i = j
    · subst i; simp
    rw [← edge_graph X i j hi hj, ← edge_graph Y i j hi hj, he i j hij]
  let f : Fin 3 → Fin 6 := ![3,4,5]
  have hf : ∀ i, f i ≠ 0 := by decide
  have get (Z : Triple K) (i) : lower Z (f i) = Z i := by fin_cases i <;> rfl
  have d (i) : (X i).det = (Y i).det := by
    have e := hd (f i) 1 (hf i) (by decide)
    rw [get,get,show lower X 1 = 0 from rfl,show lower Y 1 = 0 from rfl,sub_zero,sub_zero] at e
    exact e
  have s (i) : (1-X i).det = (1-Y i).det := by
    have e := hd 2 (f i) (by decide) (hf i)
    rw [get,get] at e
    exact e
  have t (i) : (X i).trace = (Y i).trace := by
    rw [trace_identity,trace_identity,d,s]
  have p (i j) : (X i * X j).trace = (Y i * Y j).trace := by
    have e := hd (f i) (f j) (hf i) (hf j)
    simp only [get] at e
    rw [pair_identity,pair_identity,e,d,d,t,t]
  refine ⟨t 0,d 0,t 1,d 1,t 2,d 2,p 0 1,p 0 2,p 1 2,?_⟩
  have h := hp special
  rw [mul_one,det_graph_special,det_graph_special] at h
  have ee : E (X 0) (X 1) (X 2) = E (Y 0) (Y 1) (Y 2) := by
    simp only [E,d,s,t,p]
  rw [ee] at h
  rw [trace_mul_cycle (X 0), trace_mul_cycle (Y 0)]
  exact (sub_right_inj.mp h).symm

end Unlabeled.GramEvaluation
