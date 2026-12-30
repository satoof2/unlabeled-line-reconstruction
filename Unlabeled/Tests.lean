module

public import Unlabeled.Jets
public import Unlabeled.JetCert
public import Unlabeled.Constructible
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.FinCases

/-!
# Generic differential tests in the normalized chart (Lemma 8)

`seven_tests` and `eight_tests` give one principal open for all view orders.
The coordinates follow `normColEquiv`, with the world before the camera entries.
`cond7` and `cond8` use the common numerators from KernelScale. Their factors
include all denominators, so the solutions recover the actual derivatives.
The direction parameter in test B ranges over the full kernel of the prefix
differential. In particular no restriction to real or sampled slopes is needed.
-/

@[expose] public noncomputable section
namespace Unlabeled.Tests
open Matrix KernelScale JetInput CubicPencil
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

abbrev Idx (t m : ℕ) := NormIndex (Fin m) t
abbrev W (t : ℕ) := 2 + (3 + t * (2 * 2))
abbrev Y (t : ℕ) := (5+t)*2
variable {t m : ℕ} {R L : Type*} [CommRing R] [CommRing L]
variable (u : Idx t (m+1) → R)

def cam (j : Fin (m+1)) := normCamera (fun g => u (.inl (j,g)))
def lines := normLines (t := t) fun k => u (.inr k)
def jac {r : ℕ} (e : Fin r → Fin (m+1)) :=
  (incidence (fun j i => lineVec (cam u (e j)) (lines u i)) (cam u ∘ e) (lines u)
    (fun _ => normCameraDir) normWorldDir).submatrix (rowEquiv r (5+t)).symm (normColEquiv r t).symm
def move (g : Fin 11) (j : Fin (m+1)) : Matrix (Fin 3) (Fin 4) R :=
  if j = Fin.last m then normCameraDir g else 0
def dotJ (g : Fin 11) :=
  (SevenJet.incidenceDir (cam u) (move g) (lines u) (fun _ => normCameraDir) normWorldDir).submatrix
    (rowEquiv (m+1) (5+t)).symm (normColEquiv (m+1) t).symm

def dcam (k : Fin (W t + m * 11)) : Matrix (Fin 3) (Fin 4) R :=
  Sum.elim (fun q : Fin m × Fin 11 => if q.1.val = 0 then normCameraDir q.2 else 0)
    (fun _ => 0) ((normColEquiv m t).symm k)
def dlines (k : Fin (W t + m * 11)) : Fin (5+t) → Fin 2 → Fin 4 → R :=
  Sum.elim (fun _ : Fin m × Fin 11 => 0) (fun w => normWorldDir w) ((normColEquiv m t).symm k)
abbrev yEquiv (t : ℕ) : Fin (5+t) × Fin 2 ≃ Fin (Y t) := finProdFinEquiv
def Tpart (x : Fin (5+t) → Fin 2 → Fin 4 → R) :=
  (cameraBlock (fun i => lineVec (cam u 0) (lines u i)) x normCameraDir).submatrix
    (yEquiv t).symm id
def Upart (C : Matrix (Fin 3) (Fin 4) R) (x : Fin (5+t) → Fin 2 → Fin 4 → R) :=
  (imageBlock (fun _ => 2) C x).submatrix (yEquiv t).symm (yEquiv t).symm
def dotT (k : Fin (W t + m * 11)) := Tpart u (dlines (t := t) (m := m) k)
def dotU (k : Fin (W t + m * 11)) :=
  Upart (dcam (t := t) (m := m) k) (lines u) + Upart (cam u 0) (dlines (t := t) (m := m) k)

variable (f : R →+* L)
theorem map_jac {r : ℕ} (e : Fin r → Fin (m+1)) :
    (jac u e).map f = jac (f ∘ u) e := by
  unfold jac
  rw [← Matrix.submatrix_map]
  simp only [Function.comp_def, map_incidence_lineVec, cam, lines, map_normCamera,
    map_normCameraDir, map_normLines, map_normWorldDir]

private theorem map_dir (C E : Matrix (Fin 3) (Fin 4) R) (x : Fin 2 → Fin 4 → R) (i : Fin 3) :
    f (SevenJet.lineVecDir C E x i) =
    SevenJet.lineVecDir (C.map f) (E.map f) (fun s b => f (x s b)) i := by
  have a (M : Matrix (Fin 3) (Fin 4) R) (s : Fin 2) :
      (M.map f *ᵥ fun b => f (x s b)) = f ∘ (M *ᵥ x s) := funext fun j =>
    (RingHom.map_mulVec f M (x s) j).symm
  fin_cases i <;> simp [SevenJet.lineVecDir,a,cross_apply]

theorem map_dotJ (g : Fin 11) : (dotJ u g).map f = dotJ (f ∘ u) g := by
  have em (j : Fin (m+1)) : (move (R := R) g j).map f = move g j := by
    unfold move
    split <;> simp [map_normCameraDir, Matrix.map_zero]
  unfold dotJ SevenJet.incidenceDir
  rw [← Matrix.submatrix_map,Matrix.map_add f (map_add f)]
  simp only [map_incidence, map_dir, map_lineVec, em, cam, lines, map_normCamera,
    map_normCameraDir, map_normLines, map_normWorldDir, Pi.zero_apply, Matrix.map_zero _ (map_zero f)]
  rfl

theorem map_Tpart (x : Fin (5+t) → Fin 2 → Fin 4 → R) :
    (Tpart u x).map f = Tpart (f ∘ u) (fun i s b => f (x i s b)) := by
  unfold Tpart
  rw [← Matrix.submatrix_map]
  simp only [map_cameraBlock, map_lineVec, cam, lines, map_normCamera,
    map_normCameraDir, map_normLines, Function.comp_def]

theorem map_Upart (C : Matrix (Fin 3) (Fin 4) R) (x : Fin (5+t) → Fin 2 → Fin 4 → R) :
    (Upart C x).map f = Upart (C.map f) (fun i s b => f (x i s b)) := by
  unfold Upart
  rw [← Matrix.submatrix_map,map_imageBlock]

theorem map_dlines (k : Fin (W t + m*11)) (i : Fin (5+t)) (s : Fin 2) (b : Fin 4) :
    f (dlines (m := m) k i s b) = dlines (m := m) k i s b := by
  unfold dlines
  cases (normColEquiv m t).symm k <;> simp [map_normWorldDir]

theorem map_dcam (k : Fin (W t + m*11)) :
    (dcam (R := R) (t := t) (m := m) k).map f = dcam (t := t) (m := m) k := by
  unfold dcam
  cases (normColEquiv m t).symm k with
  | inr => simp [Matrix.map_zero]
  | inl a => simp only [Sum.elim_inl]; split <;> simp [map_normCameraDir,Matrix.map_zero]

abbrev Full (t m : ℕ) := Fin ((m+1) * Y t)
abbrev Short (t m : ℕ) := Fin (m * Y t)
abbrev Vars (t m : ℕ) := Fin (W t + m * 11)

structure Order (t m c k d b : ℕ) where
  h : Vars t (m+1) ⊕ Fin c ≃ Full t m
  v : Short t m ⊕ Fin d ≃ Vars t m
  z : Fin 11 ⊕ Fin b ≃ Fin (Y t)
  r : Fin c ⊕ Fin k ≃ Fin (Y t)
  first : Fin (Y t) → Full t m

def seven : Order 2 4 2 12 1 3 := ⟨split7,vSplit7,zSplit7,kSplit7,SevenJet.view7⟩
def eight : Order 3 3 3 13 2 5 := ⟨split8,vSplit8,zSplit8,kSplit8,EightJet.view8⟩
variable {c k d b : ℕ} (o : Order t m c k d b)
def S := bordered (jac u id) ((1 : Matrix (Full t m) (Full t m) R).submatrix id
  (o.h ∘ Sum.inr)) o.h.symm
def B (R : Type*) [CommRing R] := bordered (0 : Matrix (Fin c) (Vars t (m+1)) R) 1 o.h.symm
def D (g : Fin 11) := bordered (dotJ u g) 0 o.h.symm
def pre := jac u (@Fin.castSucc m)
def T := Tpart u (lines u)
def U := Upart (cam u 0) (lines u)
def sa := scaleA (S u o) (B o R) o.first o.r
def sb := scaleB (pre u) o.v (T u) o.z (U u)
def A := numA (S u o) (B o R) (D u o) o.first o.r
def N := numB (pre u) o.v (T u) o.z (U u) (dotT u) (dotU u)

theorem map_S : (S u o).map f = S (f ∘ u) o := by
  unfold S
  rw [bordered_map,map_jac,← Matrix.submatrix_map,Matrix.map_one _ (map_zero f) (map_one f)]
theorem map_B : (B o R).map f = B o L := by
  unfold B
  rw [bordered_map,Matrix.map_zero _ (map_zero f),Matrix.map_one _ (map_zero f) (map_one f)]
theorem map_D (g) : (D u o g).map f = D (f ∘ u) o g := by
  unfold D
  rw [bordered_map,map_dotJ,Matrix.map_zero _ (map_zero f)]
theorem map_T : (T u).map f = T (f ∘ u) := by
  simp only [T,map_Tpart,lines,map_normLines,Function.comp_def]
theorem map_U : (U u).map f = U (f ∘ u) := by
  simp only [U,map_Upart,cam,lines,map_normCamera,map_normLines,Function.comp_def]
theorem map_dotU (i) : (dotU u i).map f = dotU (f ∘ u) i := by
  simp only [dotU,Matrix.map_add f (map_add f),map_Upart,map_dlines,map_dcam,cam,lines,
    map_normCamera,map_normLines,Function.comp_def]
theorem map_dotT (i) : (dotT u i).map f = dotT (f ∘ u) i := by
  simp only [dotT,map_Tpart,map_dlines]
theorem map_sa : f (sa u o) = sa (f ∘ u) o := by rw [sa,scaleA_map,map_S,map_B]; rfl
theorem map_sb : f (sb u o) = sb (f ∘ u) o := by
  simp only [sb,pre,scaleB_map,map_jac,map_T,map_U]
theorem map_A (i) : (A u o i).map f = A (f ∘ u) o i := by
  simp only [A,numA_map,map_S,map_B,map_D]
theorem map_N (i) : (N u o i).map f = N (f ∘ u) o i := by
  simp only [N,numB_map,pre,map_jac,map_T,map_U,map_dotT,map_dotU]

def flat (M : Fin 11 → Matrix (Fin c) (Fin k) R) (r : Fin c → Fin 11)
    (s : Fin c → Fin (c*k)) := Matrix.of fun i j =>
  M (r i) (finProdFinEquiv.symm (s j)).1 (finProdFinEquiv.symm (s j)).2

def joined (M : Fin 11 → Matrix (Fin 3) (Fin 13) R) :=
  (Matrix.of fun x : Fin 11 × Fin 3 => M x.1 x.2).submatrix ![(0,0),(0,1)] ![0,1]

def cubic (M : Fin 2 → Matrix (Fin 5) (Fin 11) R) :=
  table (M 0) (M 1) CubicPencil.rows CubicPencil.cols

theorem map_cubic (M : Fin 2 → Matrix (Fin 5) (Fin 11) R) :
    (cubic M).map f = cubic (fun i => (M i).map f) := by
  ext i j
  have ha : f (dirA R j) = dirA L j := by fin_cases j <;> simp [dirA]
  have hb : f (dirB R j) = dirB L j := by fin_cases j <;> simp [dirB]
  simp only [cubic,table,of_apply,minors,Matrix.map_apply]
  refine (f.map_det _).trans ?_
  apply congrArg Matrix.det
  ext a b
  change f (_ + _) = _
  simp [ha,hb]

def cond7 (x : Idx 2 5 → R) :=
  sa x seven * sb x seven * (flat (A x seven) ![0,4] ![0,12]).det * N x seven 0 0 0
def cond8 (x : Idx 3 4 → R) :=
  sa x eight * sb x eight * (flat (A x eight) ![0,4,8] ![0,1,13]).det *
    (joined (A x eight)).det * (cubic (N x eight)).det

theorem map_flat (M : Fin 11 → Matrix (Fin c) (Fin k) R) (r s) :
    f (flat M r s).det = (flat (fun i => (M i).map f) r s).det := f.map_det _
theorem map_joined (M : Fin 11 → Matrix (Fin 3) (Fin 13) R) :
    f (joined M).det = (joined (fun i => (M i).map f)).det := f.map_det _
theorem map_N_entry (i j l) : f (N u o i j l) = N (f ∘ u) o i j l :=
  congrArg (fun M => M j l) (map_N u f o i)
theorem map_cond7 (x : Idx 2 5 → R) : f (cond7 x) = cond7 (f ∘ x) := by
  simp only [cond7,map_mul,map_sa,map_sb,map_flat,map_A,map_N_entry]
theorem map_cond8 (x : Idx 3 4 → R) : f (cond8 x) = cond8 (f ∘ x) := by
  have e : f (cubic (N x eight)).det = (cubic (N (f ∘ x) eight)).det := by
    refine (f.map_det _).trans (congrArg Matrix.det ?_)
    change (cubic _).map f = _
    rw [map_cubic]; simp only [map_N]
  simp only [cond8,map_mul,map_sa,map_sb,map_flat,map_A,map_joined,e]

def input (ht : W t ≤ 17) (hm : m ≤ 5) : Idx t m → ℤ :=
  Sum.elim (fun p => cameras (p.1.castLE hm) p.2) (fun i => world ((normVarEquiv t i).castLE ht))
def x7 : Idx 2 5 → ℤ := input (by decide) (by decide)
def x8 : Idx 3 4 → ℤ := input (by decide) (by decide)

theorem T7_eq : T x7 = T7v0 := SevenJet.camPart_input
theorem T8_eq : T x8 = T8v0 := EightJet.camPart_input
theorem dU7_eq : dotU x7 = SevenJet.dU7 := by
  have e : dcam (R := ℤ) (m := 4) (t := 2) = SevenJet.camDir := by
    funext k
    unfold dcam SevenJet.camDir
    cases (normColEquiv 4 2).symm k <;> simp
  unfold dotU
  rw [e]
  rfl
theorem dU8_eq : dotU x8 = EightJet.dU8 := by
  have e : dcam (R := ℤ) (m := 3) (t := 3) = EightJet.camDir := by
    funext k
    unfold dcam EightJet.camDir
    cases (normColEquiv 3 3).symm k <;> simp
  unfold dotU
  rw [e]
  rfl

theorem smul_flat (a : R) (M : Fin 11 → Matrix (Fin c) (Fin k) R) (r s) :
    flat (a • M) r s = a • flat M r s := rfl
theorem smul_joined (a : R) (M : Fin 11 → Matrix (Fin 3) (Fin 13) R) :
    joined (a • M) = a • joined M := rfl
theorem smul_cubic (a : R) (M : Fin 2 → Matrix (Fin 5) (Fin 11) R) :
    cubic (a • M) = a ^ 3 • cubic M := by
  ext i j
  simp only [cubic,table,minors,Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply]
  rw [smul_comm _ a,smul_comm (dirB R j) a,← smul_add,Matrix.submatrix_smul]
  simp only [Pi.smul_apply,det_smul,Fintype.card_fin,smul_eq_mul]

section Field
variable {K : Type*} [Field K] [CharZero K]
private theorem scale_ne {a : ℤ} (h : (a : ZMod Modular.certPrime) ≠ 0) :
    (a : K) ≠ 0 := fun e => h (by rw [Int.cast_eq_zero.mp e,Int.cast_zero])

open SevenJet in
theorem witness7 : cond7 (Int.castRingHom K ∘ x7) ≠ 0 := by
  let f := Int.castRingHom K
  have ha : sa (f ∘ x7) seven ≠ 0 := by
    rw [← map_sa]
    exact scale_ne (commonScaleA7 K).scale_ne_zero
  have hb : sb (f ∘ x7) seven ≠ 0 := by
    rw [← map_sb,sb,T7_eq]
    exact scale_ne (commonScaleB7 K).scale_ne_zero
  have ea : A (f ∘ x7) seven = sa (f ∘ x7) seven • varA7 K := by
    funext i
    rw [← map_A,← map_sa]
    exact Matrix.ext fun r s => (commonScaleA7 K).generic (i,r,s)
  have eb : N (f ∘ x7) seven 0 0 0 =
      sb (f ∘ x7) seven * varB7 K (fun k => V7 K k 0) 0 0 := by
    rw [← map_N_entry,← map_sb,N,sb,T7_eq,dU7_eq]
    exact (commonScaleB7 K).generic (0,0,0)
  change cond7 (f ∘ x7) ≠ 0
  rw [cond7,ea,smul_flat,det_smul,eb]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb)
    (mul_ne_zero (pow_ne_zero _ ha) (minorA7_ne K))) (mul_ne_zero hb (varB7_V7_ne K))

open EightJet in
theorem witness8 : cond8 (Int.castRingHom K ∘ x8) ≠ 0 := by
  let f := Int.castRingHom K
  have ha : sa (f ∘ x8) eight ≠ 0 := by
    rw [← map_sa]
    exact scale_ne (commonScaleA8 K).scale_ne_zero
  have hb : sb (f ∘ x8) eight ≠ 0 := by
    rw [← map_sb,sb,T8_eq]
    exact scale_ne (commonScaleB8 K).scale_ne_zero
  have ea : A (f ∘ x8) eight = sa (f ∘ x8) eight • varA8 K := by
    funext i
    rw [← map_A,← map_sa]
    exact Matrix.ext fun r s => (commonScaleA8 K).generic (i,r,s)
  have eb : N (f ∘ x8) eight =
      sb (f ∘ x8) eight • (fun i => varB8 K (fun k => V8 K k i)) := by
    funext i
    rw [← map_N,← map_sb,N,sb,T8_eq,dU8_eq]
    exact Matrix.ext fun r s => (commonScaleB8 K).generic (i,r,s)
  change cond8 (f ∘ x8) ≠ 0
  rw [cond8,ea,smul_flat,det_smul,smul_joined,det_smul,eb,smul_cubic,det_smul]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb)
    (mul_ne_zero (pow_ne_zero _ ha) (minorA8_ne K)))
    (mul_ne_zero (pow_ne_zero _ ha) (minorJ8_ne K)))
    (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hb)) (tableB8_ne K))
end Field

open Zariski
abbrev reorder {α : Type*} (π : Equiv.Perm (Fin m)) (x : Idx t m → α) : Idx t m → α :=
  Sum.elim (fun p => x (.inl (π p.1,p.2))) (fun i => x (.inr i))

section Generic
variable {K : Type*} [Field K] [CharZero K]

theorem all_orders {test : (Idx t m → K) → Prop} (x : Idx t m → K) (hx : test x)
    (p : (Idx t m → MvPolynomial (Idx t m) K) → MvPolynomial (Idx t m) K)
    (he : ∀ y z, MvPolynomial.eval y (p z) ≠ 0 ↔ test (MvPolynomial.eval y ∘ z)) :
    GenericIn {y | ∀ π, test (reorder π y)} Set.univ := by
  have step (π : Equiv.Perm (Fin m)) :
      GenericIn {y | test (reorder π y)} Set.univ := by
    let q := p (reorder π MvPolynomial.X)
    have eq (y : Idx t m → K) : MvPolynomial.eval y q ≠ 0 ↔ test (reorder π y) := by
      rw [show q = _ from rfl, he]
      have e : MvPolynomial.eval y ∘ reorder π (MvPolynomial.X (R := K) (σ := Idx t m)) =
          reorder π y := by funext i; cases i <;> simp [reorder]
      rw [e]
    refine ⟨q,notMem_vanishingIdeal.2 ⟨reorder π.symm x,trivial,(eq _).2 ?_⟩,
      fun y _ => (eq y).1⟩
    have e : reorder π (reorder π.symm x) = x := by funext i; cases i <;> simp [reorder]
    rwa [e]
  exact (GenericIn.iInter isIrred_univ step).mono fun _ h => Set.mem_iInter.1 h.1

theorem generic7 : GenericIn {x : Idx 2 5 → K | ∀ π, cond7 (reorder π x) ≠ 0} Set.univ :=
  all_orders (test := fun y => cond7 y ≠ 0) _ witness7 cond7
    fun y z => by rw [map_cond7]

theorem generic8 : GenericIn {x : Idx 3 4 → K | ∀ π, cond8 (reorder π x) ≠ 0} Set.univ :=
  all_orders (test := fun y => cond8 y ≠ 0) _ witness8 cond8
    fun y z => by rw [map_cond8]
end Generic

section Units
variable {K : Type*} [Field K] {x : Idx t (m+1) → K}

theorem unitsB (h : sb x o ≠ 0) :
    IsUnit (pivot (pre x) o.v).det ∧ IsUnit (pivot (T x)ᵀ o.z).det ∧ IsUnit (U x).det := by
  simp only [sb,scaleB,ne_eq,mul_eq_zero,not_or] at h
  exact ⟨isUnit_iff_ne_zero.2 h.1.2,isUnit_iff_ne_zero.2 h.1.1,isUnit_iff_ne_zero.2 h.2⟩

theorem unitsA (h : sa x o ≠ 0) :
    IsUnit (S x o).det ∧ IsUnit (pivot (((B o K) * (S x o)⁻¹).submatrix id o.first) o.r).det := by
  have hs : IsUnit (S x o).det := isUnit_iff_ne_zero.2 fun e => h (by simp [sa,scaleA,e])
  have em : B o K * (S x o)⁻¹ * S x o = B o K := by
    rw [Matrix.mul_assoc,nonsing_inv_mul _ hs,Matrix.mul_one]
  have en : numR (S x o) (B o K) o.first =
      (S x o).det • ((B o K * (S x o)⁻¹).submatrix id o.first) := by
    unfold numR
    rw [mul_adjugate_of_mul_eq em]
    rfl
  refine ⟨hs,isUnit_iff_ne_zero.2 fun e => h ?_⟩
  rw [sa,scaleA,scaleK,en,pivot_smul,det_smul,e,mul_zero,mul_zero]

def solA (h : sa x o ≠ 0) := SolutionA.ofIsUnit (S x o) (B o K) (D x o) o.first o.r
  (unitsA o h).1 (unitsA o h).2
def solB (h : sb x o ≠ 0) := SolutionB.ofIsUnit (pre x) o.v (T x) o.z (U x)
  (unitsB o h).1 (unitsB o h).2.1 (unitsB o h).2.2
theorem eq_A (h : sa x o ≠ 0) : A x o = sa x o • (solA o h).value :=
  funext fun i => (solA o h).numA_eq i
theorem eq_N (h : sb x o ≠ 0) : N x o = sb x o • (solB o h).value (dotT x) (dotU x) :=
  funext fun i => (solB o h).numB_eq _ _ i

theorem chart (h : ∀ π, sb (reorder π x) o ≠ 0) (j : Fin (m+1)) (i : Fin (5+t)) :
    lineVec (cam x j) (lines x i) 2 ≠ 0 := by
  have he := (unitsB o (h (Equiv.swap 0 j))).2.2.ne_zero
  rw [U,Upart,det_submatrix_equiv_self,det_imageBlock] at he
  have hi := (Finset.prod_ne_zero_iff.mp he) i (Finset.mem_univ _)
  have ec : cam (reorder (Equiv.swap 0 j) x) 0 = cam x j := by simp [cam,reorder]
  rw [ec] at hi
  exact right_ne_zero_of_mul hi
end Units

open Jets Module

section Linear
variable {K : Type*} [NontriviallyNormedField K] {ι ρ φ κ : Type*}
  [Fintype ι] [Fintype ρ] [Fintype φ]

theorem pivot_rank [DecidableEq ρ] {M : Matrix ρ ι K} {e : ρ ⊕ κ ≃ ι}
    (h : IsUnit (pivot M e).det) : M.rank = Fintype.card ρ :=
  le_antisymm M.rank_le_card_height (Modular.card_le_rank_of_minor M id _ h.ne_zero)

omit [Fintype ρ] in
theorem inj_of_rank {M : Matrix ρ ι K} (h : M.rank = Fintype.card ι) :
    Function.Injective fun v => M *ᵥ v := by
  change Function.Injective M.mulVecLin
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  have e := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at e
  change finrank K (LinearMap.range M.mulVecLin) = _ at h
  omega

theorem vec_inj_of_rank {M : Matrix ρ ι K} (h : M.rank = Fintype.card ρ) :
    Function.Injective fun v => v ᵥ* M := by
  intro a b he
  exact inj_of_rank (M := Mᵀ) (by rw [rank_transpose,h])
    (by simpa only [mulVec_transpose] using he)

theorem frame_eq {M : Matrix ρ ι K} {H : Matrix φ ρ K}
    (h : Function.Injective fun v => v ᵥ* H) (hz : H * M = 0)
    (hd : Fintype.card φ + M.rank = Fintype.card ρ) : Jets.rowSpace H = annih M := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨a,rfl⟩
    rw [mem_annih,vecMulLinear_apply,vecMul_vecMul,hz,vecMul_zero]
  rw [finrank_rowSpace h]
  have := finrank_annih M
  omega

theorem free_span [DecidableEq ρ] [DecidableEq φ] {M : Matrix ρ ι K} {e : ρ ⊕ φ ≃ ι}
    (h : IsUnit (pivot M e).det) {v : ι → K} (hv : M *ᵥ v = 0) :
    kernelMat M e *ᵥ (v ∘ e ∘ Sum.inr) = v := by
  have eq := eq_kernelMat_mul M e h (X := Matrix.of fun i (_ : Unit) => v i)
    (by ext i j; exact congrFun hv i)
  exact funext fun i => (congrArg (fun A => A i ()) eq).symm

omit [Fintype ρ] in
theorem normalized_inj [DecidableEq φ] {H : Matrix φ ρ K} {e : φ → ρ}
    (he : H.submatrix id e = 1) : Function.Injective fun a => a ᵥ* H := by
  intro a b h
  have eq : a ᵥ* H.submatrix id e = b ᵥ* H.submatrix id e :=
    funext fun i => congrFun h (e i)
  rwa [he,vecMul_one,vecMul_one] at eq

omit [Fintype ι] [Fintype ρ] in
theorem reindex_inj {G : Matrix φ ρ K} (h : Function.Injective fun v => v ᵥ* G)
    (e : ι ≃ ρ) : Function.Injective fun v => v ᵥ* G.submatrix id e := by
  intro a b he
  apply h
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun he j
end Linear

section Ranks
variable {K : Type*} [NontriviallyNormedField K] {x : Idx t (m+1) → K}
abbrev cut (x : Idx t (m+1) → K) : Idx t m → K := selectVar Fin.castSucc x
abbrev r2 {m t : ℕ} : Fin m → Fin (5+t) → Fin 3 := fun _ _ => 2

theorem full_rank (ha : sa x o ≠ 0) : (rawJ x).rank = W t + (m+1)*11 := by
  have h := (unitsA o ha).1
  rw [S,det_bordered] at h
  have e := pivot_rank h
  rw [rank_transpose,Fintype.card_fin] at e
  change ((rawJ x).submatrix (rowEquiv (m+1) (5+t)).symm (normColEquiv (m+1) t).symm).rank = _ at e
  rwa [rank_submatrix] at e

theorem short_rank (hb : sb x o ≠ 0) : (rawJ (cut x)).rank = m * Y t := by
  have e := pivot_rank (unitsB o hb).1
  rw [Fintype.card_fin] at e
  change ((rawJ (cut x)).submatrix (rowEquiv m (5+t)).symm (normColEquiv m t).symm).rank = _ at e
  rwa [rank_submatrix] at e

theorem full_inj (ha : sa x o ≠ 0) : Function.Injective fun v => rawJ x *ᵥ v := by
  apply inj_of_rank
  rw [full_rank o ha,Fintype.card_congr (normColEquiv (m+1) t),Fintype.card_fin]

theorem short_dim (hb : sb x o ≠ 0) :
    finrank K (LinearMap.ker (rawJ (cut x)).mulVecLin) = d := by
  have h := (rawJ (cut x)).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card,Fintype.card_congr (normColEquiv m t)] at h
  have e := Fintype.card_congr o.v
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at e
  have er := short_rank o hb
  change finrank K (LinearMap.range (rawJ (cut x)).mulVecLin) = _ at er
  rw [er] at h
  exact Nat.add_left_cancel (h.trans e.symm)
end Ranks

section Bridge
variable {K : Type*} [NontriviallyNormedField K] {x : Idx t (m+1) → K}
abbrev Rows (t m : ℕ) := IncRow (Fin (m+1)) (Fin (5+t))
abbrev View (t : ℕ) := Fin (5+t) × Fin 2

def Correct (o : Order t m c k d b) : Prop :=
  ∀ p : View t, rowEquiv (m+1) (5+t) (0,p) = o.first (yEquiv t p)

theorem seven_correct : Correct seven := by
  intro p
  apply Fin.ext
  simp [seven,SevenJet.view7,rowEquiv,yEquiv,finProdFinEquiv]
theorem eight_correct : Correct eight := by
  intro p
  apply Fin.ext
  simp [eight,EightJet.view8,rowEquiv,yEquiv,finProdFinEquiv]

def Hraw (M : Matrix (Fin c) (Full t m) K) :=
  M.submatrix id (rowEquiv (m+1) (5+t))
theorem Hraw_mul (M : Matrix (Fin c) (Full t m) K)
    (J : Matrix (Rows t m) (Idx t (m+1)) K) :
    Hraw M * J =
      (M * J.submatrix (rowEquiv (m+1) (5+t)).symm (normColEquiv (m+1) t).symm).submatrix
        id (normColEquiv (m+1) t) := by
  rw [← submatrix_mul_equiv _ _ _ (rowEquiv (m+1) (5+t)),submatrix_submatrix]
  simp [Hraw]

omit [NontriviallyNormedField K] in
theorem Hraw_first (ho : Correct o) (M : Matrix (Fin c) (Full t m) K) :
    (Hraw M).submatrix id (Prod.mk 0) =
      (M.submatrix id o.first).submatrix id (yEquiv t) := by
  ext i j
  simp [Hraw,ho j]

theorem move_eq (g : Fin 11) :
    dirCam (camDir (t := t) (Fin.last m) (Pi.single g (1 : K))) = move g := by
  funext j
  by_cases e : j = Fin.last m
  · subst j
    simp [move,dirCam,camDir,Pi.single_apply]
  rw [dirCam_camDir e,move,ite_eq_right e]

theorem dotJ_eq (g : Fin 11) :
    (incidenceJet (camOf (normLift x)) (move g) (linesOf (normLift x)) 0
      (fun _ => normCameraDir) normWorldDir).submatrix (rowEquiv (m+1) (5+t)).symm
        (normColEquiv (m+1) t).symm = dotJ x g := by
  have eq : incidenceJet (cam x) (move g) (lines x) 0 (fun _ => normCameraDir) normWorldDir =
      SevenJet.incidenceDir (cam x) (move g) (lines x) (fun _ => normCameraDir) normWorldDir := by
    ext ⟨j,i,s⟩ (⟨l,a⟩|w) <;>
      simp [incidenceJet,SevenJet.incidenceDir,lineVecJet,SevenJet.lineVecDir,
        incidence,cameraBlock,worldBlock]
  exact congrArg (fun A => A.submatrix (rowEquiv (m+1) (5+t)).symm
    (normColEquiv (m+1) t).symm) eq

theorem H_frame (ha : sa x o ≠ 0) :
    Function.Injective (fun a => a ᵥ* Hraw (solA o ha).H) ∧
      Jets.rowSpace (Hraw (solA o ha).H) = annih (rawJ x) := by
  let z := solA o ha
  obtain ⟨hz,he⟩ := (mul_bordered_eq_unit_iff _ _ _ _).1 z.H_mul
  have hi : Function.Injective fun a => a ᵥ* z.H := by
    intro a b h
    have hh := congrArg (fun v => v ᵥ* ((1 : Matrix (Full t m) (Full t m) K).submatrix id
      (o.h ∘ Sum.inr))) h
    simp only [vecMul_vecMul,he,vecMul_one] at hh
    exact hh
  have hi' := reindex_inj hi (rowEquiv (m+1) (5+t))
  refine ⟨hi',frame_eq hi' ?_ ?_⟩
  · rw [Hraw_mul]
    change (z.H * jac x id).submatrix id _ = _
    rw [hz]; rfl
  rw [full_rank o ha,Fintype.card_congr (rowEquiv (m+1) (5+t))]
  have e := Fintype.card_congr o.h
  rw [Fintype.card_sum,Fintype.card_fin] at e
  exact (Nat.add_comm _ _).trans e

theorem R_inj (ho : Correct o) (ha : sa x o ≠ 0) :
    Function.Injective fun a => a ᵥ* (Hraw (solA o ha).H).submatrix id (Prod.mk 0) := by
  rw [Hraw_first o ho]
  exact reindex_inj (vec_inj_of_rank (pivot_rank (unitsA o ha).2)) _

variable [CompleteSpace K]
variable {α : Fin (m+1) → Fin (5+t) → K}
theorem projection (ho : Correct o) (ha : sa x o ≠ 0) (hx : InChart r2 x)
    (hα : ∀ j i, α j i ≠ 0) :
    ∀ ξ ∈ conormal r2 α x, (∀ q, ξ (0,q) = 0) → ξ = 0 := by
  intro ξ hξ h0
  let ζ : Rows t m → K := fun p =>
    ((fun q => ξ (p.1,q)) ᵥ* (scaledU r2 α p.1 x)⁻¹) p.2
  have eq (j) : (fun q => ζ (j,q)) ᵥ* scaledU r2 α j x = fun q => ξ (j,q) := by
    change ((fun q => ξ (j,q)) ᵥ* (scaledU r2 α j x)⁻¹) ᵥ* _ = _
    rw [vecMul_vecMul,nonsing_inv_mul _ (isUnit_scaledU hx hα j),vecMul_one]
  have hz : ζ ∈ Jets.rowSpace (Hraw (solA o ha).H) := by
    rw [(H_frame o ha).2,← mem_conormal_iff hx hα]
    simp only [eq]; exact hξ
  obtain ⟨a,ea⟩ := hz
  change a ᵥ* _ = ζ at ea
  have az : a = 0 := by
    apply R_inj o ho ha
    simp only [zero_vecMul]
    funext q
    change (a ᵥ* Hraw (solA o ha).H) (0,q) = 0
    rw [ea]
    unfold ζ
    dsimp only
    rw [show (fun q => ξ (0,q)) = 0 from funext h0,zero_vecMul]; rfl
  rw [az,zero_vecMul] at ea
  funext ⟨j,q⟩
  have e := eq j
  rw [← ea] at e
  change (0 : View t → K) ᵥ* _ = _ at e
  rw [zero_vecMul] at e
  exact congrFun e.symm q
end Bridge

section ATest
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  {x : Idx t (m+1) → K} {α : Fin (m+1) → Fin (5+t) → K}

def ResultA (x : Idx t (m+1) → K) (α : Fin (m+1) → Fin (5+t) → K)
    (c : ℕ) (span : Prop) : Prop :=
  ∃ δ, HasSpaceDeriv (conormalP r2 α 0) x δ ∧
    c ≤ finrank K (LinearMap.range (δ ∘ₗ camDir (Fin.last m))) ∧
    (span → (⨆ a, LinearMap.range ((δ ∘ₗ camDir (Fin.last m)) a) :
      Submodule K ((View t → K) ⧸ conormalP r2 α 0 x)) =
      (conormalN r2 α 0 x).map (conormalP r2 α 0 x).mkQ)

theorem dimensionP (ho : Correct o) (ha : sa x o ≠ 0) (hx : InChart r2 x)
    (hα : ∀ j i, α j i ≠ 0) :
    finrank K (conormalP r2 α 0 x) = c := by
  have h := finrank_conormalP hx hα 0 (projection o ho ha hx hα)
  rw [full_rank o ha,Fintype.card_fin,mul_comm 2] at h
  have e := Fintype.card_congr o.h
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,add_comm] at e
  exact Nat.add_right_cancel (h.trans e.symm)

theorem dimensionN (ha : sa x o ≠ 0) (hx : InChart r2 x)
    (hα : ∀ j i, α j i ≠ 0) (j : Fin (m+1)) :
    finrank K (conormalN r2 α j x) = b := by
  have h := finrank_conormalN hx hα j
  rw [rank_rawT_of_full (full_inj o ha),mul_comm] at h
  have e := Fintype.card_congr o.z
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,add_comm] at e
  exact Nat.add_right_cancel (h.trans e.symm)

theorem test_A (ho : Correct o) (ha : sa x o ≠ 0) (hx : InChart r2 x)
    (hα : ∀ j i, α j i ≠ 0) (hm : (0 : Fin (m+1)) ≠ Fin.last m)
    (r : Fin c → Fin 11) (s : Fin c → Fin (c*k))
    (hf : (flat (A x o) r s).det ≠ 0) (span : Prop)
    (hs : span → ∃ (a : Fin 2 → Fin 11) (p : Fin 2 → Fin c) (q : Fin 2 → Fin k),
      b ≤ c + 2 ∧ (Matrix.of fun i j => A x o (a i) (p i) (q j)).det ≠ 0) :
    ResultA x α c span := by
  let z := solA o ha
  let G := z.K.submatrix (yEquiv t) id
  have block (M : Matrix (Fin c) (Full t m) K) :
      (Hraw M).submatrix id (Prod.mk 0) * G = M.submatrix id o.first * z.K := by
    rw [Hraw_first o ho]
    unfold G
    rw [submatrix_mul_equiv,submatrix_id_id]
  have kg : ∀ w, (Hraw z.H).submatrix id (Prod.mk 0) *ᵥ w = 0 → ∃ a, G *ᵥ a = w := by
    intro w hw
    rw [Hraw_first o ho,submatrix_mulVec_equiv,Function.comp_id] at hw
    have hp : IsUnit (pivot (z.H.submatrix id o.first) o.r).det := (unitsA o ha).2
    have eq := free_span hp hw
    refine ⟨(w ∘ (yEquiv t).symm) ∘ o.r ∘ Sum.inr,?_⟩
    exact funext fun i => (congrFun eq (yEquiv t i)).trans
      (congrArg w ((yEquiv t).symm_apply_apply i))
  obtain ⟨δ,hδ,hM⟩ := Jets.testA hx hα 0 (full_inj o ha) (projection o ho ha hx hα)
    (Hraw z.H) (H_frame o ha).1 (H_frame o ha).2 G ((block _).trans z.mul_K) kg
  have mat (g : Fin 11) : IsMatrixOf ((δ ∘ₗ camDir (Fin.last m)) (Pi.single g 1))
      ((Hraw z.H).submatrix id (Prod.mk 0) * scaledU r2 α 0 x)
      ((scaledU r2 α 0 x)⁻¹ * G) (z.value g) := by
    rw [show z.value g = _ from (block (z.dH g)).symm]
    apply hM _ hm
    rw [move_eq,Hraw_mul,Hraw_mul,dotJ_eq]
    have ed := ((mul_bordered_eq_deriv_iff _ _ _ _ _ _).1 (z.dH_mul g)).1
    change (z.dH g * jac x id).submatrix id _ = _
    rw [ed]; rfl
  refine ⟨δ,hδ,?_,?_⟩
  · rw [eq_A o ha,smul_flat,det_smul] at hf
    have he := card_le_rank_deriv (δ := δ ∘ₗ camDir (Fin.last m))
      (fun i => Pi.single (r i) 1) (fun i => mat (r i))
      (fun i => finProdFinEquiv.symm (s i)) (right_ne_zero_of_mul hf)
    rwa [Fintype.card_fin] at he
  intro hspan
  obtain ⟨a,p,q,hd,hn⟩ := hs hspan
  have hn' : (sa x o • (Matrix.of fun i j => z.value (a i) (p i) (q j))).det ≠ 0 := by
    rw [eq_A o ha] at hn
    exact hn
  rw [det_smul] at hn'
  have he := card_le_sum_images (δ := δ ∘ₗ camDir (Fin.last m))
    (fun i => Pi.single (a i) 1) (fun i => mat (a i)) p q (right_ne_zero_of_mul hn')
  rw [Fintype.card_fin] at he
  apply sum_testA_eq hx hα hm hδ
  rw [dimensionN o ha hx hα,dimensionP o ho ha hx hα]
  exact hd.trans (Nat.add_le_add_left he _)
end ATest

section BTest
variable {K : Type*} [NontriviallyNormedField K] {x : Idx t (m+1) → K}
variable [NeZero m]
def coeff (v : Idx t m → K) := v ∘ (normColEquiv m t).symm

theorem cam_sum (v : Idx t m → K) :
    dirCam v 0 = ∑ i, coeff v i • dcam (t := t) (m := m) i := by
  rw [← Equiv.sum_comp (normColEquiv m t),Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [coeff,dcam,dirCam]

omit [NeZero m] in
theorem lines_sum (v : Idx t m → K) (i : Fin (5+t)) (s : Fin 2) :
    dirLines v i s = ∑ j, coeff v j • dlines (t := t) (m := m) j i s := by
  rw [← Equiv.sum_comp (normColEquiv m t),Fintype.sum_sum_type]
  funext l
  simp [coeff,dlines,dirLines,Finset.sum_apply]

omit [NeZero m] in
theorem T_sum (v : Idx t m → K) :
    Tpart x (dirLines v) = ∑ i, coeff v i • dotT x i := by
  ext i j
  simp only [Tpart,dotT,submatrix_apply,cameraBlock,of_apply,lines_sum,mulVec_sum,
    mulVec_smul,dotProduct_sum,dotProduct_smul,Matrix.sum_apply,Matrix.smul_apply]

theorem U_sum (v : Idx t m → K) :
    (imageBlockJet (fun _ => 2) (cam x 0) (dirCam v 0) (lines x) (dirLines v)).submatrix
      (yEquiv t).symm (yEquiv t).symm = ∑ i, coeff v i • dotU x i := by
  ext i j
  by_cases h : ((yEquiv t).symm i).1 = ((yEquiv t).symm j).1
  · simp only [imageBlockJet,submatrix_apply,Matrix.add_apply,dotU,Upart,imageBlock,
      of_apply,h,ite_true,cam_sum,lines_sum,sum_mulVec,smul_mulVec,mulVec_sum,
      mulVec_smul,Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_add,Finset.sum_add_distrib]
  simp only [imageBlockJet,dotU,Upart,imageBlock,Matrix.sum_apply,submatrix_apply,Matrix.add_apply,of_apply,h,ite_false,Matrix.smul_apply,smul_zero,add_zero,Finset.sum_const_zero]

omit [NeZero m] in
theorem prefix_kernel {v : Idx t m → K} (hv : rawJ (cut x) *ᵥ v = 0) :
    pre x *ᵥ coeff v = 0 := by
  change (rawJ (cut x)).submatrix (rowEquiv m (5+t)).symm (normColEquiv m t).symm *ᵥ _ = _
  rw [submatrix_mulVec_equiv]
  simp [coeff,Function.comp_def,hv]
  rfl

variable (hb : sb x o ≠ 0)
def variation (hb : sb x o ≠ 0) (v : Vars t m → K) :=
  (solB o hb).Z * ((∑ i, v i • dotU x i) * (solB o hb).Y - ∑ i, v i • dotT x i)
omit [NeZero m] in
theorem var_comb (a b : K) (v w : Vars t m → K) :
    variation o hb (a • v + b • w) = a • variation o hb v + b • variation o hb w := by
  simp only [variation,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
    Finset.sum_add_distrib,← Finset.smul_sum,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_sub,
    Matrix.mul_add,Matrix.mul_smul,smul_sub]
  abel

def Zraw (hb : sb x o ≠ 0) := (solB o hb).Z.submatrix id (yEquiv t)
theorem Z_frame :
    Function.Injective (fun a => a ᵥ* Zraw o hb) ∧
    Jets.rowSpace (Zraw o hb) = annih (rawT 0 (cut x)) ∧
    Function.Injective (fun v => rawT 0 (cut x) *ᵥ v) := by
  have et : T x = (rawT 0 (cut x)).submatrix (yEquiv t).symm (Equiv.refl (Fin 11)) := by
    rfl
  have hr := pivot_rank (unitsB o hb).2.1
  rw [rank_transpose,et,rank_submatrix] at hr
  have hi := reindex_inj (normalized_inj (solB o hb).Z_free) (yEquiv t)
  refine ⟨hi,frame_eq hi ?_ ?_,inj_of_rank hr⟩
  · let Z := (solB o hb).Z
    have hz : Z * T x = 0 := (solB o hb).Z_mul
    have e := submatrix_mul_equiv Z (T x) id (yEquiv t) id
    rw [submatrix_id_id,hz,et,submatrix_submatrix] at e
    simpa [Zraw] using e
  rw [hr,Fintype.card_congr (yEquiv t),add_comm]
  exact (Fintype.card_sum.symm.trans (Fintype.card_congr o.z))

theorem variation_eq (hx : InChart r2 (cut x)) (v : Idx t m → K) :
    variation o hb (coeff v) = pencil r2 0 (cut x) (Zraw o hb) v := by
  let e := yEquiv t
  let z := solB o hb
  have et : T x = (rawT 0 (cut x)).submatrix e.symm id := by
    rfl
  have eu : U x = (rawU r2 0 (cut x)).submatrix e.symm e.symm := by
    rfl
  have ey : (rawU r2 0 (cut x))⁻¹ * rawT 0 (cut x) = z.Y.submatrix e id := by
    let Y₀ := z.Y
    have hy : U x * Y₀ = T x := z.mul_Y
    have h := submatrix_mul_equiv (U x) Y₀ e e id
    rw [hy,et,eu,submatrix_submatrix,submatrix_submatrix] at h
    simp at h
    rw [← h,← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_rawU hx 0),Matrix.one_mul]
  let du := imageBlockJet (fun _ => 2) (cam x 0) (dirCam v 0) (lines x) (dirLines v)
  let dt := cameraBlock (fun i => lineVec (cam x 0) (lines x i)) (dirLines v) normCameraDir
  unfold variation pencil
  rw [← U_sum,← T_sum,Matrix.mul_assoc _ (rawU _ _ _)⁻¹,ey]
  change z.Z * (du.submatrix e.symm e.symm * z.Y - dt.submatrix e.symm id) =
    z.Z.submatrix id e * (du * z.Y.submatrix e id - dt)
  have ed : du.submatrix e.symm e.symm * z.Y = (du * z.Y.submatrix e id).submatrix e.symm id := by
    rw [← submatrix_mul_equiv _ _ _ e.symm,submatrix_submatrix]
    simp
  rw [ed,Matrix.mul_sub,Matrix.mul_sub]
  have aux (M : Matrix (View t) (Fin 11) K) :
      z.Z * M.submatrix e.symm id = z.Z.submatrix id e * M := by
    rw [← submatrix_id_id (z.Z * M.submatrix e.symm id),← submatrix_mul_equiv _ _ _ e,
      submatrix_submatrix]
    simp
  rw [aux,aux]
end BTest

section Directions
variable {K : Type*} [NontriviallyNormedField K] {x : Idx t (m+1) → K}
  {hb : sb x o ≠ 0}

theorem solve (v : Vars t m → K) (hv : pre x *ᵥ v = 0) (hn : v ≠ 0) :
    ∃ a : Fin d → K, a ≠ 0 ∧ v = (solB o hb).V *ᵥ a := by
  have e : (solB o hb).V *ᵥ (v ∘ o.v ∘ Sum.inr) = v :=
    free_span (unitsB o hb).1 hv
  exact ⟨_,fun hz => hn (by rw [← e,hz,mulVec_zero]),e.symm⟩

theorem directions7 {x : Idx 2 5 → K} (hb : sb x seven ≠ 0)
    (he : N x seven 0 0 0 ≠ 0) (v : Vars 2 4 → K) (hv : pre x *ᵥ v = 0) (hn : v ≠ 0) :
    1 ≤ (variation seven hb v).rank := by
  obtain ⟨a,ha,ev⟩ := solve seven (hb := hb) v hv hn
  let w := fun i => (solB seven hb).V i 0
  have h0 : a 0 ≠ 0 := fun h => ha (funext fun i => by fin_cases i; exact h)
  have ew : v = a 0 • w + (0 : K) • w := by
    rw [zero_smul,add_zero,ev]
    funext i
    simp [mulVec,dotProduct,w,mul_comm]
  have hu : variation seven hb w 0 0 ≠ 0 := by
    rw [eq_N seven hb] at he
    exact right_ne_zero_of_mul (show sb x seven * variation seven hb w 0 0 ≠ 0 from he)
  have eh : variation seven hb v 0 0 ≠ 0 := by
    rw [ew,var_comb,zero_smul,add_zero,Matrix.smul_apply,smul_eq_mul]
    exact mul_ne_zero h0 hu
  simpa using Modular.card_le_rank_of_minor (variation seven hb v)
    (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) (by simpa using eh)

theorem directions8 {x : Idx 3 4 → K} (hb : sb x eight ≠ 0)
    (he : (cubic (N x eight)).det ≠ 0)
    (v : Vars 3 3 → K) (hv : pre x *ᵥ v = 0) (hn : v ≠ 0) :
    3 ≤ (variation eight hb v).rank := by
  obtain ⟨a,ha,ev⟩ := solve eight (hb := hb) v hv hn
  let w := fun j i => (solB eight hb).V i j
  have h0 : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra! h
    exact ha (funext fun i => by fin_cases i; exact h.1; exact h.2)
  have ew : v = a 0 • w 0 + a 1 • w 1 := by
    rw [ev]
    funext i
    simp [mulVec,dotProduct,Fin.sum_univ_two,w,mul_comm]
  rw [eq_N eight hb,smul_cubic,det_smul] at he
  rw [ew,var_comb]
  exact appendix_three_le_rank (right_ne_zero_of_mul he) _ _ h0

variable [NeZero m] [CompleteSpace K]
def ResultB (x : Idx t (m+1) → K) (α : Fin m → Fin (5+t) → K) (l : ℕ) : Prop :=
  ∃ δ, HasSpaceDeriv (conormalN r2 α 0) (cut x) δ ∧
    ∀ v ≠ 0, fderiv K (imaging r2 α ∘ normLift) (cut x) v = 0 →
      l ≤ finrank K (LinearMap.range (δ v))

theorem test_B (hb : sb x o ≠ 0) (hx : InChart r2 (cut x))
    {α : Fin m → Fin (5+t) → K} (hα : ∀ j i, α j i ≠ 0)
    {l : ℕ} (hh : ∀ v, pre x *ᵥ v = 0 → v ≠ 0 → l ≤ (variation o hb v).rank) :
    ResultB x α l := by
  obtain ⟨hi,hs,ht⟩ := Z_frame o hb
  obtain ⟨δ,hδ,hM⟩ := Jets.testB hx hα 0 ht (Zraw o hb) hi hs
  refine ⟨δ,hδ,fun v hv he => ?_⟩
  have hk := (fderiv_eq_zero_iff hx hα v).1 he
  rw [(hM v hk).rank_eq,← variation_eq o hb hx]
  refine hh _ (prefix_kernel hk) fun hz => hv ?_
  funext i
  exact (congrArg v ((normColEquiv m t).symm_apply_apply i)).symm.trans
    (congrFun hz (normColEquiv m t i))
end Directions

omit [CommRing R] in
private theorem join_eq (M : Fin 11 → Matrix (Fin 3) (Fin 13) R) :
    (Matrix.of fun i j : Fin 2 => M (![0,0] i) (![0,1] i) (![0,1] j)) = joined M := by
  ext i j
  fin_cases i <;> rfl

set_option maxHeartbeats 150000
section LemmaEight
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [NeZero m]
  {x : Idx t (m+1) → K}

def prefixScale (α : Fin (m+1) → Fin (5+t) → K) :=
  fun j : Fin m => α j.castSucc

/-- The two ranks refer to the actual differential in the image chart.
The three dimensions are those of the short kernel, N and P respectively. -/
structure Ranks (x : Idx t (m+1) → K) (α : Fin (m+1) → Fin (5+t) → K)
    (world short full d b c : ℕ) : Prop where
  worldDim : finrank K (NormVar t → K) = world
  prefixRank : finrank K (LinearMap.range
    (fderiv K (imaging r2 (prefixScale α) ∘ normLift) (cut x)).toLinearMap) = short
  fullRank : finrank K (LinearMap.range
    (fderiv K (imaging r2 α ∘ normLift) x).toLinearMap) = full
  surj : Function.Surjective (fderiv K (imaging r2 (prefixScale α) ∘ normLift) (cut x))
  inj : Function.Injective (fderiv K (imaging r2 α ∘ normLift) x)
  kernelDim : finrank K (LinearMap.ker
    (fderiv K (imaging r2 (prefixScale α) ∘ normLift) (cut x)).toLinearMap) = d
  cameras : ∀ j, (rawT j x).rank = 11
  cameraDiff : ∀ j, (Matrix.of fun q g => diffMat r2 α x (j,q) (.inl (j,g))).rank = 11
  dimN : ∀ j, finrank K (conormalN r2 α j x) = b
  dimP : finrank K (conormalP r2 α 0 x) = c
  project : ∀ ξ ∈ conormal r2 α x, (∀ q, ξ (0,q) = 0) → ξ = 0

omit [NeZero m] [CompleteSpace K] in
theorem chart_cut (hx : InChart r2 x) : InChart r2 (cut x) :=
  fun j i => hx j.castSucc i

omit [NeZero m] in
theorem ranks (ho : Correct o) (ha : sa x o ≠ 0) (hb : sb x o ≠ 0)
    (hx : InChart r2 x) {α : Fin (m+1) → Fin (5+t) → K} (hα : ∀ j i, α j i ≠ 0) :
    Ranks x α (W t) (m * Y t) (W t + (m+1)*11) d b c := by
  have hp : ∀ j i, prefixScale α j i ≠ 0 := fun j => hα j.castSucc
  refine ⟨?_,?_,?_,?_,?_,?_,rank_rawT_of_full (full_inj o ha),?_,dimensionN o ha hx hα,
    dimensionP o ho ha hx hα,projection o ho ha hx hα⟩
  · rw [finrank_fintype_fun_eq_card,Fintype.card_congr (normVarEquiv t),Fintype.card_fin]
  · rw [← rank_diffMat_eq_finrank_range,rank_diffMat (chart_cut hx) hp,short_rank o hb]
  · rw [← rank_diffMat_eq_finrank_range,rank_diffMat hx hα,full_rank o ha]
  · apply surjective_of_rank (chart_cut hx) hp
    rw [short_rank o hb,Fintype.card_congr (rowEquiv m (5+t)),Fintype.card_fin]
  · let f := (fderiv K (imaging r2 α ∘ normLift) x).toLinearMap
    have e := f.finrank_range_add_finrank_ker
    have r : finrank K (LinearMap.range f) = W t + (m+1)*11 := by
      unfold f
      rw [← rank_diffMat_eq_finrank_range,rank_diffMat hx hα,full_rank o ha]
    rw [r,finrank_fintype_fun_eq_card,Fintype.card_congr (normColEquiv (m+1) t),
      Fintype.card_fin] at e
    change Function.Injective f
    rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
    exact Nat.add_left_cancel e
  · let f := (fderiv K (imaging r2 (prefixScale α) ∘ normLift) (cut x)).toLinearMap
    have e := f.finrank_range_add_finrank_ker
    have r : finrank K (LinearMap.range f) = m * Y t := by
      unfold f
      rw [← rank_diffMat_eq_finrank_range,rank_diffMat (chart_cut hx) hp,short_rank o hb]
    rw [r,finrank_fintype_fun_eq_card,Fintype.card_congr (normColEquiv m t)] at e
    have ev := Fintype.card_congr o.v
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ev
    exact Nat.add_left_cancel (e.trans ev.symm)
  · intro j
    have e := finrank_annih (Matrix.of fun q g => diffMat r2 α x (j,q) (.inl (j,g)))
    have h := finrank_conormalN hx hα j
    rw [rank_rawT_of_full (full_inj o ha)] at h
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm] at e
    exact Nat.add_left_cancel (e.trans h.symm)

def Holds (x : Idx t (m+1) → K) (world short full d b c l : ℕ) (span : Prop) : Prop :=
  InChart r2 x ∧ ∀ α : Fin (m+1) → Fin (5+t) → K, (∀ j i, α j i ≠ 0) →
    Ranks x α world short full d b c ∧ ResultA x α (d+1) span ∧
      ResultB x (prefixScale α) l

omit [NeZero m] [CompleteSpace K] in
theorem chart_reorder (h : ∀ π, sb (reorder π x) o ≠ 0)
    (π : Equiv.Perm (Fin (m+1))) : InChart r2 (reorder π x) :=
  fun j i => chart o h (π j) i

variable [CharZero K]

/-- Lemma 8 for seven lines, simultaneously for all orders and nonzero image scales. -/
theorem seven_tests : GenericIn {x : Idx 2 5 → K |
    ∀ π, Holds (reorder π x) 13 56 68 1 3 2 1 False} Set.univ := by
  refine (generic7 (K := K)).mono ?_
  rintro x ⟨h,_⟩ π
  change ∀ π, cond7 (reorder π x) ≠ 0 at h
  simp only [cond7,ne_eq,mul_eq_zero,not_or] at h
  obtain ⟨⟨⟨ha,hb⟩,hf⟩,he⟩ := h π
  have hx := chart_reorder seven (fun p => (h p).1.1.2) π
  refine ⟨hx,fun α hα => ⟨ranks seven seven_correct ha hb hx hα,?_,?_⟩⟩
  · exact test_A seven seven_correct ha hx hα (by decide) ![0,4] ![0,12] hf False False.elim
  · exact test_B seven hb (chart_cut hx) (fun j => hα j.castSucc) (directions7 hb he)

/-- Lemma 8 for eight lines. The joint spanning assertion is separate from
the flattened rank. The lower bound three holds on the entire punctured kernel. -/
theorem eight_tests : GenericIn {x : Idx 3 4 → K |
    ∀ π, Holds (reorder π x) 17 48 61 2 5 3 3 True} Set.univ := by
  refine (generic8 (K := K)).mono ?_
  rintro x ⟨h,_⟩ π
  change ∀ π, cond8 (reorder π x) ≠ 0 at h
  simp only [cond8,ne_eq,mul_eq_zero,not_or] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hf⟩,hj⟩,he⟩ := h π
  have hx := chart_reorder eight (fun p => (h p).1.1.1.2) π
  refine ⟨hx,fun α hα => ⟨ranks eight eight_correct ha hb hx hα,?_,?_⟩⟩
  · refine test_A eight eight_correct ha hx hα (by decide) ![0,4,8] ![0,1,13] hf True
      (fun _ => ⟨![0,0],![0,1],![0,1],by decide,?_⟩)
    rw [join_eq]; exact hj
  · exact test_B eight hb (chart_cut hx) (fun j => hα j.castSucc) (directions8 hb he)

end LemmaEight
end Unlabeled.Tests
