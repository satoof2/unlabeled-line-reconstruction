module

public import Unlabeled.DetWorld
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public noncomputable section
namespace Unlabeled.GramChart
open Matrix Det SixPerm Zariski
open scoped MatrixGroups

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev W (K : Type*) := Matrix (Fin 4) (Fin 4) K
abbrev Col (K : Type*) := Matrix (Fin 4) (Fin 2) K
abbrev split : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

def stack (A B : M R) : Col R := (fromRows A B).submatrix split.symm id
def up (P : Col R) : M R := P.submatrix (fun i => split (.inl i)) id
def low (P : Col R) : M R := P.submatrix (fun i => split (.inr i)) id
def join (P Q : Col R) : W R := (fromCols P Q).submatrix id split.symm
def diag2 (A B : M R) : W R := join (stack A 0) (stack 0 B)
abbrev vert (R : Type*) [CommRing R] : Col R := stack 0 1
abbrev graph (A : M R) := stack 1 A
abbrev frame (x : Fin 2 → Fin 4 → R) : Col R := (Matrix.of x)ᵀ

omit [CommRing R] in
@[simp] theorem stack_up (A B : M R) (i j) : stack A B (split (.inl i)) j = A i j := by
  simp [stack]
omit [CommRing R] in
@[simp] theorem stack_low (A B : M R) (i j) : stack A B (split (.inr i)) j = B i j := by
  simp [stack]
omit [CommRing R] in
@[simp] theorem up_stack (A B : M R) : up (stack A B) = A := by ext; simp [up]
omit [CommRing R] in
@[simp] theorem low_stack (A B : M R) : low (stack A B) = B := by ext; simp [low]
omit [CommRing R] in
@[simp] theorem stack_parts (P : Col R) : stack (up P) (low P) = P := by
  ext i j
  obtain ⟨i,rfl⟩ := split.surjective i
  cases i <;> simp [up,low]

theorem stack_mul (A B U : M R) : stack A B * U = stack (A*U) (B*U) := by
  ext i j
  obtain ⟨i,rfl⟩ := split.surjective i
  cases i <;> simp [Matrix.mul_apply]

theorem stack_smul (a : R) (A B : M R) : a • stack A B = stack (a • A) (a • B) := by
  ext i j
  obtain ⟨i,rfl⟩ := split.surjective i
  cases i <;> simp

omit [CommRing R] in
@[simp] theorem join_left (P Q : Col R) (i j) : join P Q i (split (.inl j)) = P i j := by
  simp [join]
omit [CommRing R] in
@[simp] theorem join_right (P Q : Col R) (i j) : join P Q i (split (.inr j)) = Q i j := by
  simp [join]

theorem join_stack (P Q : Col R) (A B : M R) :
    join P Q * stack A B = P*A + Q*B := by
  unfold join stack
  rw [submatrix_mul_equiv,submatrix_id_id,fromCols_mul_fromRows]

theorem diag_stack (A B C D : M R) :
    diag2 A B * stack C D = stack (A*C) (B*D) := by
  rw [diag2,join_stack,stack_mul,stack_mul,zero_mul,zero_mul]
  ext i j
  obtain ⟨i,rfl⟩ := split.surjective i
  cases i <;> simp

omit [CommRing R] in
theorem join_blocks (A B C D : M R) :
    (join (stack A C) (stack B D)).submatrix split split = fromBlocks A B C D := by
  ext i j
  cases i <;> cases j <;> simp

theorem det_diag (A B : M R) : (diag2 A B).det = A.det * B.det := by
  rw [diag2,← det_submatrix_equiv_self split,join_blocks,det_fromBlocks_zero₁₂]

theorem join_id : join (graph (0 : M R)) (vert R) = 1 := by
  ext i j
  obtain ⟨i,rfl⟩ := split.surjective i
  obtain ⟨j,rfl⟩ := split.surjective j
  cases i <;> cases j <;> simp [graph,vert,Matrix.one_apply]

theorem mul_join (G : W R) (P Q : Col R) : G * join P Q = join (G*P) (G*Q) := by
  ext i j
  obtain ⟨j,rfl⟩ := split.surjective j
  cases j <;> simp [Matrix.mul_apply]

theorem join_diag (P Q : Col R) (A B : M R) :
    join P Q * diag2 A B = join (P*A) (Q*B) := by
  simp [diag2,mul_join,join_stack]

theorem edge_join (x : Frames R) (i j : Fin 6) :
    edge x i j = (join (frame (x i)) (frame (x j))).det := by
  unfold edge
  rw [← det_transpose]
  congr 1
  ext a b
  fin_cases b <;> rfl

theorem edge_change (x y : Frames R) (G : W R) (U : Fin 6 → M R)
    (h : ∀ i, G * frame (x i) * U i = frame (y i)) (i j : Fin 6) :
    edge y i j = G.det * edge x i j * ((U i).det * (U j).det) := by
  rw [edge_join,edge_join,← h,← h,← join_diag,← mul_join,det_mul,det_mul,det_diag]

theorem skew_change {x y : Frames K} (G : GL (Fin 4) K) (U : Fin 6 → GL (Fin 2) K)
    (h : ∀ i, G.val * frame (x i) * (U i).val = frame (y i))
    (hs : PairwiseSkew x) : PairwiseSkew y := by
  intro i j hij
  rw [edge_change x y G.val (fun k => (U k).val) h]
  exact mul_ne_zero (mul_ne_zero ((isUnit_iff_isUnit_det _).mp G.isUnit).ne_zero (hs i j hij))
    (mul_ne_zero ((isUnit_iff_isUnit_det _).mp (U i).isUnit).ne_zero
      ((isUnit_iff_isUnit_det _).mp (U j).isUnit).ne_zero)

theorem graph_block_action (A : M K) (S : GL (Fin 2) K) :
    diag2 S.val S.val * graph A * (S⁻¹).val = graph (S.val*A*(S⁻¹).val) := by
  rw [graph,diag_stack,stack_mul,mul_one,Units.mul_inv,graph]

theorem stabilizer_blocks (G : W R) (A B C : M R)
    (hv : G * vert R = vert R * A)
    (hh : G * graph 0 = graph 0 * B)
    (hd : G * graph 1 = graph 1 * C) :
    G = diag2 C C ∧ A = C ∧ B = C := by
  have e : G = diag2 B A := by
    calc
      G = G * join (graph 0) (vert R) := by rw [join_id,mul_one]
      _ = _ := by rw [mul_join,hh,hv]; simp [graph,vert,stack_mul,diag2]
  rw [e,graph,diag_stack,stack_mul,mul_one,mul_one,one_mul] at hd
  have ha : A = C := by simpa using congrArg low hd
  have hb : B = C := by simpa using congrArg up hd
  exact ⟨by rw [e,ha,hb],ha,hb⟩

theorem det_eval_normalize (x y : Frames R) (G : W R) (U : Fin 6 → M R)
    (h : ∀ i, G * frame (x i) * U i = frame (y i)) (v : Reps6 R) :
    (cameraMatrix v y).det = (G.det ^ 3 * ∏ i, (U i).det) * (cameraMatrix v x).det := by
  let er := (Equiv.prodComm (Fin 2) (Fin 6)).trans rows
  let ec := (Equiv.prodComm (Fin 4) (Fin 3)).trans cols
  let L := (blockDiagonal fun i => (U i)ᵀ).submatrix er.symm er.symm
  let D := (blockDiagonal fun _ : Fin 3 => Gᵀ).submatrix ec.symm ec.symm
  have mid (k : Fin 12) (b : Fin 4) (a : Fin 3) :
      (cameraMatrix v x * D) k (ec (b,a)) =
        v (rows.symm k).1 a * (G * frame (x (rows.symm k).1)) b (rows.symm k).2 := by
    rw [Matrix.mul_apply,← Equiv.sum_comp ec,Fintype.sum_prod_type]
    simp [D,blockDiagonal_apply,cameraMatrix_apply,show ∀ t, cols.symm (ec t) = t.swap by
      intro t; simp [ec],Matrix.mul_apply,frame,Finset.mul_sum,mul_left_comm,mul_comm]
  have e : cameraMatrix v y = L * (cameraMatrix v x * D) := by
    ext k l
    obtain ⟨⟨s,i⟩,rfl⟩ := er.surjective k
    obtain ⟨⟨b,a⟩,rfl⟩ := ec.surjective l
    rw [Matrix.mul_apply,← Equiv.sum_comp er,Fintype.sum_prod_type]
    have hr (t) : rows.symm (er t) = t.swap := by simp [er]
    have hc (t) : cols.symm (ec t) = t.swap := by simp [ec]
    have he := congrArg (fun P : Col R => P b s) (h i).symm
    change y i s b = _ at he
    simp only [L,submatrix_apply,Equiv.symm_apply_apply,blockDiagonal_apply,mid,
      cameraMatrix_apply,hr,hc,Prod.swap_prod_mk,transpose_apply,he]
    simp [Matrix.mul_apply,Finset.mul_sum,mul_add,mul_left_comm,mul_comm]
  rw [e,det_mul,det_mul]
  simp [L,D,det_submatrix_equiv_self,det_blockDiagonal]
  ring

theorem basis_change {L : Line K} {P : Col K} (hb : L.IsBasis (P.col 0) (P.col 1))
    (U : GL (Fin 2) K) : L.IsBasis ((P * U.val).col 0) ((P * U.val).col 1) := by
  have le (Q : Col K) (V : M K) :
      Submodule.span K {(Q*V).col 0,(Q*V).col 1} ≤ Submodule.span K {Q.col 0,Q.col 1} := by
    have hm (i) : (Q*V).col i ∈ Submodule.span K {Q.col 0,Q.col 1} := by
      refine Submodule.mem_span_pair.mpr ⟨V 0 i,V 1 i,?_⟩
      funext k
      simp [Matrix.col,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
    exact Submodule.span_le.mpr (by rintro _ (rfl|rfl); exact hm 0; exact hm 1)
  change Submodule.span K _ = _
  rw [← hb]
  refine le_antisymm (le P U.val) ?_
  simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] using le (P*U.val) (U⁻¹).val

theorem world_action {L : Line K} {P : Col K} (hb : L.IsBasis (P.col 0) (P.col 1))
    (G : GL (Fin 4) K) (U : GL (Fin 2) K) :
    (G • L).IsBasis ((G.val * P * U.val).col 0) ((G.val * P * U.val).col 1) :=
  basis_change (P := G.val * P) (hb.smul G) U

def raw (P Q Y : Col R) := (join Q P).adjugate * Y
def factor (P Q L : Col R) := up (raw P Q L) * (low (raw P Q L)).adjugate
def transform (P Q L : Col R) :=
  diag2 ((low (raw P Q L)).det • (1 : M R)) (factor P Q L) * (join Q P).adjugate

theorem raw_first (P Q : Col R) : raw P Q P = (join Q P).det • vert R := by
  have e : join Q P * vert R = P := by simp [vert,join_stack]
  unfold raw
  conv_lhs => rhs; rw [← e]
  rw [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul]

theorem raw_second (P Q : Col R) : raw P Q Q = (join Q P).det • graph 0 := by
  have e : join Q P * graph 0 = Q := by simp [graph,join_stack]
  unfold raw
  conv_lhs => rhs; rw [← e]
  rw [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul]

theorem raw_up_ne {P Q Y : Col K} (h : (join Q P).det ≠ 0) (hy : (join Y P).det ≠ 0) :
    (up (raw P Q Y)).det ≠ 0 := by
  have ha : ((join Q P).adjugate * join Y P).det ≠ 0 := by
    rw [det_mul,det_adjugate]; exact mul_ne_zero (pow_ne_zero _ h) hy
  rw [mul_join] at ha
  change (join (raw P Q Y) (raw P Q P)).det ≠ 0 at ha
  rw [raw_first,vert,stack_smul,smul_zero,← stack_parts (raw P Q Y),
    ← det_submatrix_equiv_self split,join_blocks,det_fromBlocks_zero₁₂] at ha
  exact left_ne_zero_of_mul ha

theorem raw_low_ne {P Q Y : Col K} (h : (join Q P).det ≠ 0) (hy : (join Q Y).det ≠ 0) :
    (low (raw P Q Y)).det ≠ 0 := by
  have ha : ((join Q P).adjugate * join Q Y).det ≠ 0 := by
    rw [det_mul,det_adjugate]; exact mul_ne_zero (pow_ne_zero _ h) hy
  rw [mul_join] at ha
  change (join (raw P Q Q) (raw P Q Y)).det ≠ 0 at ha
  rw [raw_second,graph,stack_smul,smul_zero,← stack_parts (raw P Q Y),
    ← det_submatrix_equiv_self split,join_blocks,det_fromBlocks_zero₂₁] at ha
  exact right_ne_zero_of_mul ha

theorem transformed (P Q L Y : Col R) :
    transform P Q L * Y =
      stack ((low (raw P Q L)).det • up (raw P Q Y)) (factor P Q L * low (raw P Q Y)) := by
  rw [transform,Matrix.mul_assoc]
  change diag2 _ _ * raw P Q Y = _
  conv_lhs => rhs; rw [← stack_parts (raw P Q Y)]
  rw [diag_stack,Matrix.smul_mul,Matrix.one_mul]

theorem transform_ne {P Q L : Col K} (h : (join Q P).det ≠ 0)
    (hu : (up (raw P Q L)).det ≠ 0) (hl : (low (raw P Q L)).det ≠ 0) :
    (transform P Q L).det ≠ 0 := by
  simp [transform,det_diag,factor,det_mul,det_adjugate,h,hu,hl]

def ratio (P : Col K) := low P * (up P)⁻¹

theorem normalize_graph (P : Col K) (h : (up P).det ≠ 0) :
    P * (up P)⁻¹ = graph (ratio P) := by
  conv_lhs => lhs; rw [← stack_parts P]
  rw [stack_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)]
  rfl

def discr (A : M R) := A.trace ^ 2 - 4 * A.det
def regular (A B : M R) : Prop := discr A ≠ 0 ∧ (A*B-B*A).det ≠ 0
def numer (P : Col R) := low P * (up P).adjugate

theorem regular_ratio {P Q : Col K} (hp : (up P).det ≠ 0) (hq : (up Q).det ≠ 0)
    (h : regular (numer P) (numer Q)) : regular (ratio P) (ratio Q) := by
  have e (Y : Col K) (hy : (up Y).det ≠ 0) :
      numer Y = (up Y).det • ratio Y := by
    rw [numer,ratio,← Matrix.mul_smul,inv_def,Ring.inverse_eq_inv,
      smul_smul,mul_inv_cancel₀ hy,one_smul]
  rw [e P hp,e Q hq] at h
  obtain ⟨h1,h2⟩ := h
  constructor
  · intro he
    apply h1
    unfold discr at *
    rw [trace_smul,smul_eq_mul,det_smul,Fintype.card_fin]
    linear_combination (up P).det ^ 2 * he
  · intro he
    apply h2
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,smul_smul,mul_comm (up Q).det,← smul_sub,det_smul,he,mul_zero]

variable {n : ℕ}
abbrev Index (n : ℕ) := Fin 5 ↪ Fin n
abbrev Family (R : Type*) (n : ℕ) := Fin n → Fin 2 → Fin 4 → R

def change (x : Family R n) (j : Index n) :=
  transform (frame (x (j 0))) (frame (x (j 1))) (frame (x (j 2)))

def moved (x : Family R n) (j : Index n) (i : Fin n) := change x j * frame (x i)

structure Admissible (x : Family K n) (j : Index n) : Prop where
  base : (join (frame (x (j 1))) (frame (x (j 0)))).det ≠ 0
  third : (low (raw (frame (x (j 0))) (frame (x (j 1))) (frame (x (j 2))))).det ≠ 0
  unit : (change x j).det ≠ 0
  other : ∀ i, i ≠ j 0 → (up (moved x j i)).det ≠ 0

structure Normalized (x : Family K n) (j : Index n) where
  G : GL (Fin 4) K
  U : Fin n → GL (Fin 2) K
  A : Fin n → M K
  second : A (j 1) = 0
  third : A (j 2) = 1
  eqn : ∀ i, G.val * frame (x i) * (U i).val = if i = j 0 then vert K else graph (A i)

theorem first_shape (P Q L : Col K) (hh : (join Q P).det ≠ 0)
    (hg : (transform P Q L).det ≠ 0) :
    ∃ U : GL (Fin 2) K, transform P Q L * P * U.val = vert K := by
  let B := factor P Q L * ((join Q P).det • (1 : M K))
  have hb : B.det ≠ 0 := by
    rw [transform,det_mul,det_diag] at hg
    have h := right_ne_zero_of_mul (left_ne_zero_of_mul hg)
    simp [B,h,hh]
  refine ⟨(GeneralLinearGroup.mkOfDetNeZero B hb)⁻¹,?_⟩
  have he : transform P Q L * P = stack 0 B := by
    rw [transformed,raw_first,vert,stack_smul,up_stack,low_stack,smul_zero,smul_zero]
  rw [he,stack_mul,zero_mul]
  rw [GeneralLinearGroup.coe_inv]
  change stack 0 (B * B⁻¹) = _
  rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb)]

def normalize {x : Family K n} {j : Index n} (h : Admissible x j) : Normalized x j := by
  let G := GeneralLinearGroup.mkOfDetNeZero (change x j) h.unit
  have first : ∃ U : GL (Fin 2) K, moved x j (j 0) * U.val = vert K :=
    first_shape _ _ _ h.base h.unit
  have aux (i) : ∃ U : GL (Fin 2) K, moved x j i * U.val =
      if i = j 0 then vert K else graph (ratio (moved x j i)) := by
    by_cases hi : i = j 0
    · rw [ite_eq_left hi,hi]; exact first
    rw [ite_eq_right hi]
    refine ⟨(GeneralLinearGroup.mkOfDetNeZero _ (h.other i hi))⁻¹,?_⟩
    rw [GeneralLinearGroup.coe_inv]
    exact normalize_graph _ (h.other i hi)
  refine ⟨G,fun i => (aux i).choose,fun i => ratio (moved x j i),?_,?_,fun i => (aux i).choose_spec⟩
  · simp [ratio,moved,change,transformed,raw_second,graph,stack_smul]
  · have hne := h.other (j 2) (j.injective.ne (by decide))
    have e : low (moved x j (j 2)) = up (moved x j (j 2)) := by
      simp only [moved,change,transformed,low_stack,up_stack,factor,Matrix.mul_assoc,
        adjugate_mul,Matrix.mul_smul,mul_one]
    rw [ratio,e,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne)]

abbrev six : Index 6 := Fin.castLEEmb (by decide)

theorem admissible_skew {x : Frames K} (hs : PairwiseSkew x) : Admissible x six := by
  have he (i j : Fin 6) (h : i ≠ j) : (join (frame (x i)) (frame (x j))).det ≠ 0 :=
    (edge_join x i j) ▸ hs i j h
  have hh := he (six 1) (six 0) (by decide)
  have hl := raw_low_ne hh (he (six 1) (six 2) (by decide))
  refine ⟨hh,hl,transform_ne hh (raw_up_ne hh (he (six 2) (six 0) (by decide))) hl,?_⟩
  intro i hi
  have hu := raw_up_ne hh (he i (six 0) hi)
  rw [moved,change,transformed,up_stack,det_smul]
  exact mul_ne_zero (pow_ne_zero _ hl) hu

def normalizeSix {w : World K 6} {x : Frames K} (hw : SixPosition w)
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) : Normalized x six :=
  normalize (admissible_skew (hw.skew hb))

/-- Polynomial tests before any divisions. -/
def test (x : Family R n) (j : Index n) : R :=
  let P := frame (x (j 0))
  let Q := frame (x (j 1))
  let L := frame (x (j 2))
  let A := numer (moved x j (j 3))
  let B := numer (moved x j (j 4))
  (join Q P).det * (low (raw P Q L)).det * (change x j).det *
    (∏ i, if i = j 0 then 1 else (up (moved x j i)).det) *
    discr A * (A*B-B*A).det

theorem test_spec (x : Family K n) (j : Index n) :
    test x j ≠ 0 ↔ Admissible x j ∧
      regular (numer (moved x j (j 3))) (numer (moved x j (j 4))) := by
  simp only [test,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,
    forall_const,regular]
  constructor
  · rintro ⟨⟨⟨⟨⟨hb,ht⟩,hg⟩,ho⟩,ha⟩,hc⟩
    exact ⟨⟨hb,ht,hg,fun i hi => by simpa only [ite_eq_right hi] using ho i⟩,ha,hc⟩
  · rintro ⟨h,ha,hc⟩
    refine ⟨⟨⟨⟨⟨h.base,h.third⟩,h.unit⟩,fun i => ?_⟩,ha⟩,hc⟩
    split
    · exact one_ne_zero
    · exact h.other i ‹_›

section Maps
variable (f : R →+* S)
private theorem mapDet {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    f A.det = (A.map f).det := f.map_det A
private theorem mapAdj {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    A.adjugate.map f = (A.map f).adjugate := f.map_adjugate A
private theorem mapSub (A B : M R) : (A-B).map f = A.map f - B.map f := by
  ext; simp
private theorem mapTrace (A : M R) : f A.trace = (A.map f).trace := by
  simp [Matrix.trace]
private theorem mapDiag (a : R) (B : M R) :
    (diag2 (a • 1) B).map f = diag2 (f a • 1) (B.map f) := by
  ext i j
  obtain ⟨i,rfl⟩ := split.surjective i
  obtain ⟨j,rfl⟩ := split.surjective j
  cases i <;> cases j <;> simp [diag2,Matrix.one_apply,apply_ite f]
private theorem mapJoin (A B : Col R) : (join A B).map f = join (A.map f) (B.map f) := by
  ext i j
  obtain ⟨j,rfl⟩ := split.surjective j
  cases j <;> simp
private theorem mapUp (A : Col R) : (up A).map f = up (A.map f) := rfl
private theorem mapLow (A : Col R) : (low A).map f = low (A.map f) := rfl

theorem map_test (x : Family R n) (j : Index n) :
    f (test x j) = test (fun i s t => f (x i s t)) j := by
  simp only [test,discr,numer,moved,change,transform,factor,raw,map_mul,map_pow,map_prod,
    map_ofNat,map_sub,map_one,mapDet,mapAdj,mapSub,mapTrace,mapDiag,mapJoin,mapUp,mapLow,
    Matrix.map_mul,apply_ite f]
  rfl
end Maps

abbrev Vars (n : ℕ) := Fin n × Fin 2 × Fin 2

def pivots (j : Index n) (i : Fin n) : Equiv.Perm (Fin 4) :=
  if i = j 0 then Equiv.swap 0 2 * Equiv.swap 1 3 else 1

def chartFamily (j : Index n) (v : Vars n → R) : Family R n :=
  fun i => ![lineU (pivots j i) (fun k => v (i,k)),lineV (pivots j i) (fun k => v (i,k))]

theorem map_chartFamily (f : R →+* S) (j : Index n) (v : Vars n → R) :
    (fun i s t => f (chartFamily j v i s t)) = chartFamily j (f ∘ v) := by
  funext i s
  fin_cases s
  · exact map_lineU f (pivots j i) (fun k => v (i,k))
  · exact map_lineV f (pivots j i) (fun k => v (i,k))

def sampleA (R : Type*) [CommRing R] : M R := !![2,0;0,3]
def sampleB (R : Type*) [CommRing R] : M R := !![0,1;1,0]
def sample (j : Index n) (i : Fin n) : M R :=
  if i = j 2 then 1 else if i = j 3 then sampleA R else if i = j 4 then sampleB R else 0

def seed (j : Index n) (k : Vars n) : R := sample j k.1 k.2.1 k.2.2

theorem seed_frame (j : Index n) (i : Fin n) :
    frame (chartFamily j (seed (R := R) j) i) =
      if i = j 0 then vert R else graph (sample j i) := by
  by_cases h : i = j 0
  · subst i
    have e : (sample j (j 0) : M R) = 0 := by simp [sample,j.injective.eq_iff]
    rw [ite_eq_left rfl]
    ext r s
    obtain ⟨r,rfl⟩ := split.surjective r
    cases r with
    | inl r => fin_cases r <;> fin_cases s <;>
        simp [frame,chartFamily,pivots,lineU,lineV,seed,e,vert,split] <;> rfl
    | inr r => fin_cases r <;> fin_cases s <;>
        simp [frame,chartFamily,pivots,lineU,lineV,seed,e,vert,split] <;> rfl
  · rw [ite_eq_right h]
    ext r s
    obtain ⟨r,rfl⟩ := split.surjective r
    cases r with
    | inl r => fin_cases r <;> fin_cases s <;>
        simp [frame,chartFamily,pivots,h,lineU,lineV,seed,graph,split] <;> rfl
    | inr r => fin_cases r <;> fin_cases s <;>
        simp [frame,chartFamily,pivots,h,lineU,lineV,seed,graph,split] <;> rfl

theorem seed_test [CharZero K] (j : Index n) :
    test (chartFamily j (seed (R := K) j)) j ≠ 0 := by
  let x := chartFamily j (seed (R := K) j)
  have f0 : frame (x (j 0)) = vert K := by rw [show x = _ from rfl,seed_frame,ite_eq_left rfl]
  have f1 : frame (x (j 1)) = graph 0 := by unfold x; rw [seed_frame]; simp [sample,j.injective.eq_iff]
  have f2 : frame (x (j 2)) = graph 1 := by unfold x; rw [seed_frame]; simp [sample,j.injective.eq_iff]
  have f3 : frame (x (j 3)) = graph (sampleA K) := by unfold x; rw [seed_frame]; simp [sample,j.injective.eq_iff]
  have f4 : frame (x (j 4)) = graph (sampleB K) := by unfold x; rw [seed_frame]; simp [sample,j.injective.eq_iff]
  have hr : raw (frame (x (j 0))) (frame (x (j 1))) (frame (x (j 2))) = graph 1 := by
    rw [raw,f0,f1,f2,join_id,adjugate_one,Matrix.one_mul]
  have hg : change x j = 1 := by
    rw [change,transform,factor,hr,f1,f0,join_id,adjugate_one,graph,low_stack,up_stack,
      adjugate_one,det_one,one_smul,mul_one,mul_one]
    exact join_id
  have hm (i) : moved x j i = frame (x i) := by rw [moved,hg,Matrix.one_mul]
  apply (test_spec x j).mpr
  constructor
  · refine ⟨by rw [f1,f0,join_id,det_one]; exact one_ne_zero,
      by rw [hr,graph,low_stack,det_one]; exact one_ne_zero,
      by rw [hg,det_one]; exact one_ne_zero,?_⟩
    intro i hi
    rw [hm,show frame (x i) = graph (sample j i) from (seed_frame j i).trans (ite_eq_right hi),
      graph,up_stack,det_one]
    exact one_ne_zero
  · rw [hm,hm,f3,f4]
    simp only [numer,graph,up_stack,low_stack,adjugate_one,mul_one]
    norm_num [regular,discr,sampleA,sampleB,Matrix.trace,Matrix.det_fin_two,Matrix.mul_apply,
      Fin.sum_univ_two]

def Good (j : Index n) (w : World K n) : Prop :=
  ∃ (x : Family K n) (N : Normalized x j),
    (∀ i, (w i).IsBasis (x i 0) (x i 1)) ∧ regular (N.A (j 3)) (N.A (j 4))

open MvPolynomial Topology

theorem generic_normalized [CharZero K] (j : Index n) :
    GenericOn ((lineAtlas K).pi (Fin n)).topology {w | Good j w} Set.univ := by
  apply Atlas.genericOn_of_chart_genericIn _ (pivots j)
  let p : MvPolynomial (Vars n) K := test (chartFamily j X) j
  have e (z : Vars n → K) : eval z p = test (chartFamily j z) j := by
    unfold p
    rw [map_test,map_chartFamily,eval_comp_X]
  refine ⟨p,notMem_vanishingIdeal.mpr ⟨seed j,trivial,by rw [e]; exact seed_test j⟩,?_⟩
  intro z _ hz
  rw [e,test_spec] at hz
  refine ⟨chartFamily j z,normalize hz.1,fun i => ?_,?_⟩
  · exact lineChart_isBasis (pivots j i) (fun k => z (i,k))
  · exact regular_ratio (hz.1.other _ (j.injective.ne (by decide)))
      (hz.1.other _ (j.injective.ne (by decide))) hz.2

theorem irreducible_world [Infinite K] :
    @IsIrreducible _ ((lineAtlas K).pi (Fin n)).topology (Set.univ : Set (World K n)) := by
  let := ((lineAtlas K).pi (Fin n)).topology
  let := (sourceAtlas K n Empty).topology
  have hc : Continuous (Prod.fst : Source K n Empty → World K n) := by
    refine continuous_def.mpr fun U hu => (sourceAtlas K n Empty).isOpen_iff.mpr fun a => ?_
    let φ : Vars n → MvPolynomial (SourceVar n Empty) K := fun i => X (.inl i)
    convert isOpen_ratPoint_preimage 1 φ (((lineAtlas K).pi (Fin n)).isOpen_iff.mp hu a.1) using 1
    ext z
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,map_one,ne_eq,one_ne_zero,not_false_eq_true,true_and]
    have e : ratPoint 1 φ z = z ∘ Sum.inl := by funext i; simp [ratPoint,φ]
    rw [e]
    rfl
  have he : Prod.fst '' (Set.univ : Set (Source K n Empty)) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨(w,Empty.elim),trivial,rfl⟩
  rw [← he]
  exact isIrreducible_source.image _ hc.continuousOn

theorem generic_normalized_six [CharZero K] :
    GenericOn ((lineAtlas K).pi (Fin 6)).topology {w | SixPosition w ∧ Good six w} Set.univ :=
  GenericOn.inter irreducible_world genericSixWorld (generic_normalized six)

theorem generic_normalized_five [CharZero K] :
    GenericOn ((lineAtlas K).pi (Fin 5)).topology {w | Good (Function.Embedding.refl _) w} Set.univ :=
  generic_normalized _

namespace Normalized
variable {x : Family K n} {j : Index n} (N : Normalized x j)

def shape (i : Fin n) := if i = j 0 then vert K else graph (N.A i)
def out : Family K n := fun i s => (N.shape i).col s

theorem equation (i : Fin n) :
    N.G.val * frame (x i) * (N.U i).val = frame (N.out i) := N.eqn i

theorem basis {w : World K n} (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) (i : Fin n) :
    (N.G • w i).IsBasis (N.out i 0) (N.out i 1) := by
  have h := world_action (P := frame (x i)) (hb i) N.G (N.U i)
  rw [N.equation] at h
  exact h

section Six
variable {x : Frames K} (N : Normalized x six)

def triple : Fin 3 → M K := ![N.A 3,N.A 4,N.A 5]

theorem columns (i : Fin 6) (s : Fin 2) :
    let U : M K := if i = 0 then 0 else 1
    let D : Fin 6 → M K := ![1,0,1,N.triple 0,N.triple 1,N.triple 2]
    N.out i s = ![U 0 s,U 1 s,D i 0 s,D i 1 s] := by
  have h1 : N.A 1 = 0 := N.second
  have h2 : N.A 2 = 1 := N.third
  have hz : six 0 = 0 := rfl
  intro U D
  have eq : N.shape i = stack U (D i) := by
    fin_cases i <;> simp [shape,hz,U,D,triple,h1,h2,vert,graph]
  change (N.shape i).col s = _
  rw [eq]
  funext k
  fin_cases k <;> rfl

theorem skew (h : PairwiseSkew x) : PairwiseSkew N.out :=
  skew_change N.G N.U N.equation h

def multiplier := N.G.val.det ^ 3 * ∏ i, (N.U i).val.det

theorem multiplier_ne : N.multiplier ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ ((isUnit_iff_isUnit_det _).mp N.G.isUnit).ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  exact ((isUnit_iff_isUnit_det _).mp (N.U i).isUnit).ne_zero

theorem det_eval (h : Reps6 K) :
    (cameraMatrix h N.out).det = N.multiplier * (cameraMatrix h x).det :=
  det_eval_normalize x N.out _ _ N.equation h
end Six
end Normalized

/-- A linear map preserving a line acts through a two-column basis change. -/
theorem restrict_frame {L : Line K} {P : Col K} (hb : L.IsBasis (P.col 0) (P.col 1))
    (G : GL (Fin 4) K) (h : G • L = L) : ∃ A : M K, G.val * P = P * A := by
  have hmem (s : Fin 2) : (G.val * P).col s ∈ L.space := by
    have he := hb.smul G
    rw [h] at he
    rw [← he]
    apply Submodule.subset_span
    fin_cases s
    · exact Or.inl rfl
    · exact Or.inr rfl
  have he (s : Fin 2) : ∃ a b : K, a • P.col 0 + b • P.col 1 = (G.val * P).col s :=
    Submodule.mem_span_pair.mp (by rw [hb]; exact hmem s)
  choose a b e using he
  refine ⟨Matrix.of ![a,b],?_⟩
  ext i s
  simpa [Matrix.col,Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using (congrFun (e s) i).symm

theorem stabilizer_three {L₀ L₁ L₂ : Line K}
    (h₀ : L₀.IsBasis ((vert K).col 0) ((vert K).col 1))
    (h₁ : L₁.IsBasis ((graph 0).col 0) ((graph 0).col 1))
    (h₂ : L₂.IsBasis ((graph 1).col 0) ((graph 1).col 1))
    (G : GL (Fin 4) K) (e₀ : G • L₀ = L₀) (e₁ : G • L₁ = L₁) (e₂ : G • L₂ = L₂) :
    ∃ S : GL (Fin 2) K, G.val = diag2 S.val S.val := by
  obtain ⟨A,hA⟩ := restrict_frame h₀ G e₀
  obtain ⟨B,hB⟩ := restrict_frame h₁ G e₁
  obtain ⟨C,hC⟩ := restrict_frame h₂ G e₂
  have e := (stabilizer_blocks _ _ _ _ hA hB hC).1
  have h := ((isUnit_iff_isUnit_det _).mp G.isUnit).ne_zero
  rw [e,det_diag] at h
  exact ⟨GeneralLinearGroup.mkOfDetNeZero C (left_ne_zero_of_mul h),e⟩

def double (S : GL (Fin 2) K) : GL (Fin 4) K :=
  GeneralLinearGroup.mkOfDetNeZero (diag2 S.val S.val) (by
    have h := ((isUnit_iff_isUnit_det _).mp S.isUnit).ne_zero
    rw [det_diag]
    exact mul_ne_zero h h)

theorem restore_world {x y : Frames K} {w w' : World K 6}
    (N : Normalized x six) (N' : Normalized y six)
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    (hb' : ∀ i, (w' i).IsBasis (y i 0) (y i 1))
    (S : GL (Fin 2) K) (hs : ∀ i, S.val * N.triple i = N'.triple i * S.val) :
    ∃ g : PGL(4,K), w' = g • w := by
  have he (i : Fin 6) : (double S).val * N.shape i * (S⁻¹).val = N'.shape i := by
    change diag2 S.val S.val * N.shape i * (S⁻¹).val = N'.shape i
    unfold Normalized.shape
    split
    · rw [vert,diag_stack,stack_mul,mul_zero,mul_one,zero_mul,Units.mul_inv]
    · rename_i hi
      have h : S.val * N.A i = N'.A i * S.val := by
        fin_cases i
        · exact (hi rfl).elim
        · change S.val * N.A (six 1) = N'.A (six 1) * S.val
          rw [N.second,N'.second,mul_zero,zero_mul]
        · change S.val * N.A (six 2) = N'.A (six 2) * S.val
          rw [N.third,N'.third,mul_one,one_mul]
        · exact hs 0
        · exact hs 1
        · exact hs 2
      rw [graph_block_action,h,Matrix.mul_assoc,Units.mul_inv,mul_one]
  refine ⟨Matrix.ProjGenLinGroup.mk (N'.G⁻¹ * (double S * N.G)),funext fun i => ?_⟩
  change w' i = (N'.G⁻¹ * (double S * N.G)) • w i
  rw [mul_smul,mul_smul,eq_inv_smul_iff]
  have h := world_action (P := N.shape i) (N.basis hb i) (double S) S⁻¹
  rw [he] at h
  exact Line.ext ((N'.basis hb' i).symm.trans h)

end Unlabeled.GramChart
