module

public import Unlabeled.Model
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace Unlabeled.GramConjugacy
open Matrix

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev V := Fin 2 → ℂ

private def diag2 (a b : ℂ) : M := !![a,0;0,b]

private def inBasis (P : Mˣ) (X : M) : M := ↑P⁻¹ * X * (P : M)

private theorem basis_mul (P : Mˣ) (X Y : M) :
    inBasis P (X * Y) = inBasis P X * inBasis P Y := by
  simp [inBasis, mul_assoc]

private theorem basis_trace (P : Mˣ) (X : M) : trace (inBasis P X) = trace X :=
  trace_units_conj' P X

private theorem basis_det (P : Mˣ) (X : M) : (inBasis P X).det = X.det :=
  det_units_conj' P X

private theorem basis_eq (P : Mˣ) (X Y : M) :
    inBasis P X = Y ↔ X * (P : M) = (P : M) * Y := by
  constructor
  · rintro rfl
    simp [inBasis, ← mul_assoc]
  · intro h
    rw [inBasis,mul_assoc,h,← mul_assoc,Units.inv_mul,one_mul]

private theorem eigen (A : M) (a : ℂ) (h : a^2 - A.trace*a + A.det = 0) :
    ∃ u : V, u ≠ 0 ∧ A *ᵥ u = a • u := by
  have e : (A - a • (1 : M)).det = 0 := by
    simp [det_fin_two, trace_fin_two] at h ⊢
    linear_combination h
  obtain ⟨u,hu,eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at eq
  exact ⟨u,hu,eq⟩

private theorem roots (A : M) (h : A.trace^2 - 4*A.det ≠ 0) :
    ∃ a b : ℂ, a ≠ b ∧ a^2 - A.trace*a + A.det = 0 ∧ b^2 - A.trace*b + A.det = 0 := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (A.trace^2 - 4*A.det) (n := 2) (by decide)
  refine ⟨(A.trace+s)/2,(A.trace-s)/2,?_,?_,?_⟩
  · intro e
    have z : s = 0 := by linear_combination e
    exact h (by rw [← hs,z]; norm_num)
  · linear_combination hs / 4
  · linear_combination hs / 4

private theorem diagonalize (A : M) {a b : ℂ} (hne : a ≠ b)
    (ha : a^2 - A.trace*a + A.det = 0) (hb : b^2 - A.trace*b + A.det = 0) :
    ∃ P : Mˣ, inBasis P A = diag2 a b := by
  obtain ⟨u,hu,eu⟩ := eigen A a ha
  obtain ⟨v,hv,ev⟩ := eigen A b hb
  let W : M := Matrix.of fun i j => ![u i,v i] j
  have mul (x : V) : W *ᵥ x = x 0 • u + x 1 • v := by
    funext i
    simp [W,mulVec,dotProduct,Fin.sum_univ_two,mul_comm]
  have nz : W.det ≠ 0 := by
    intro h
    obtain ⟨x,hx,eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    rw [mul] at eq
    have e := congrArg (fun y => A *ᵥ y) eq
    simp only [mulVec_add,mulVec_smul,eu,ev,mulVec_zero] at e
    have z : (a-b) • (x 0 • u) = 0 := by
      rw [sub_smul,smul_comm a,smul_comm b,sub_eq_zero]
      rw [eq_neg_of_add_eq_zero_left e,smul_comm (x 1) b,smul_comm (x 0) b,
        eq_neg_of_add_eq_zero_left eq,smul_neg]
    have h0 := (smul_eq_zero.mp ((smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hne))).resolve_right hu
    rw [h0,zero_smul,zero_add] at eq
    have h1 := (smul_eq_zero.mp eq).resolve_right hv
    apply hx
    funext i
    fin_cases i <;> assumption
  let P : Mˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero W nz
  refine ⟨P,(basis_eq P _ _).mpr ?_⟩
  change A * W = W * diag2 a b
  ext i j
  fin_cases j
  · simpa [W,diag2,Matrix.mul_apply,mulVec,dotProduct,Fin.sum_univ_two,mul_comm] using congrFun eu i
  · simpa [W,diag2,Matrix.mul_apply,mulVec,dotProduct,Fin.sum_univ_two,mul_comm] using congrFun ev i

private theorem offdiag {a b : ℂ} {B : M}
    (h : (diag2 a b * B - B * diag2 a b).det ≠ 0) : B 0 1 ≠ 0 ∧ B 1 0 ≠ 0 := by
  constructor <;> intro z <;> apply h <;>
    simp [det_fin_two,Matrix.mul_apply,Fin.sum_univ_two,diag2,vecMul,dotProduct,z,mul_comm]

private theorem two_eq {a b x y u v : ℂ} (hne : a ≠ b)
    (h : x + y = u + v) (e : a*x + b*y = a*u + b*v) : x = u ∧ y = v := by
  have hx : x = u := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination e - b*h
  exact ⟨hx,add_left_cancel (hx ▸ h : u+y=u+v)⟩

private theorem diagonal_eq {a b : ℂ} {X Y : M} (hne : a ≠ b)
    (h : X.trace = Y.trace) (e : (diag2 a b * X).trace = (diag2 a b * Y).trace) :
    X 0 0 = Y 0 0 ∧ X 1 1 = Y 1 1 := by
  simp [trace_fin_two,vecMul,dotProduct,Fin.sum_univ_two,diag2] at h e
  exact two_eq hne h e

private theorem basis_comm (P : Mˣ) (A B : M) :
    (inBasis P A * inBasis P B - inBasis P B * inBasis P A).det = (A*B-B*A).det := by
  rw [← basis_mul,← basis_mul,← basis_det P (A*B-B*A)]
  simp only [inBasis,mul_sub,sub_mul]

private theorem base_scalar {a b : ℂ} (hne : a ≠ b) (B X : M) (nz : B 0 1 ≠ 0)
    (e : diag2 a b * X = X * diag2 a b) (f : B * X = X * B) :
    X = X 0 0 • (1 : M) := by
  have h01 : X 0 1 = 0 := by
    have t := congrArg (fun Y : M => Y 0 1) e
    simp [diag2,Matrix.mul_apply,Fin.sum_univ_two] at t
    apply (mul_eq_zero.mp (show (a-b)*X 0 1 = 0 by linear_combination t)).resolve_left
    exact sub_ne_zero.mpr hne
  have h10 : X 1 0 = 0 := by
    have t := congrArg (fun Y : M => Y 1 0) e
    simp [diag2,Matrix.mul_apply,Fin.sum_univ_two] at t
    apply (mul_eq_zero.mp (show (b-a)*X 1 0 = 0 by linear_combination t)).resolve_left
    exact sub_ne_zero.mpr hne.symm
  have h11 : X 1 1 = X 0 0 := by
    have t := congrArg (fun Y : M => Y 0 1) f
    simp [Matrix.mul_apply,Fin.sum_univ_two,h01] at t
    apply mul_left_cancel₀ nz
    linear_combination t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01,h10,h11]

/-- The joint centralizer of the first two graph matrices, without any sixth line. -/
theorem scalar_of_commute_pair (A B X : M)
    (disc : A.trace^2 - 4*A.det ≠ 0) (comm : (A*B-B*A).det ≠ 0)
    (ha : A*X = X*A) (hb : B*X = X*B) : ∃ c : ℂ, X = c • (1 : M) := by
  obtain ⟨a,b,ne,r,s⟩ := roots A disc
  obtain ⟨P,hp⟩ := diagonalize A ne r s
  have h := (basis_comm P A B).trans_ne comm
  rw [hp] at h
  have e := base_scalar ne (inBasis P B) (inBasis P X) (offdiag h).1
    (by rw [← hp,← basis_mul,← basis_mul,ha])
    (by rw [← basis_mul,← basis_mul,hb])
  refine ⟨inBasis P X 0 0,?_⟩
  have g := (basis_eq P X _).mp e
  have j := congrArg (fun Y : M => Y * (↑P⁻¹ : M)) g
  simpa [mul_assoc,Matrix.smul_mul,Matrix.mul_smul] using j

/-- All equalities are oriented from the unprimed to the primed triple. -/
structure TraceData (A B C A' B' C' : M) : Prop where
  ta : A.trace = A'.trace
  da : A.det = A'.det
  tb : B.trace = B'.trace
  db : B.det = B'.det
  tc : C.trace = C'.trace
  dc : C.det = C'.det
  ab : (A*B).trace = (A'*B').trace
  ac : (A*C).trace = (A'*C').trace
  bc : (B*C).trace = (B'*C').trace
  abc : (A*B*C).trace = (A'*B'*C').trace

private theorem transport {A B C A' B' C' : M} (h : TraceData A B C A' B' C') (P Q : Mˣ) :
    TraceData (inBasis P A) (inBasis P B) (inBasis P C)
      (inBasis Q A') (inBasis Q B') (inBasis Q C') := by
  constructor <;> simp only [← basis_mul,basis_trace,basis_det] <;>
    first | exact h.ta | exact h.da | exact h.tb | exact h.db | exact h.tc |
      exact h.dc | exact h.ab | exact h.ac | exact h.bc | exact h.abc

private theorem scale_intertwines {X Y : M} {u v : ℂ}
    (h0 : X 0 0 = Y 0 0) (h1 : X 1 1 = Y 1 1)
    (h2 : u * X 0 1 = Y 0 1 * v) (h3 : v * X 1 0 = Y 1 0 * u) :
    diag2 u v * X = Y * diag2 u v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two,diag2] <;>
    simp [h0,h1] <;> first | exact h2 | exact h3 | ring

private theorem match_diag {a b : ℂ} {B C B' C' : M} (hne : a ≠ b)
    (h : TraceData (diag2 a b) B C (diag2 a b) B' C')
    (nz : B 0 1 ≠ 0 ∧ B 1 0 ≠ 0) :
    ∃ U : Mˣ, (U : M) * diag2 a b = diag2 a b * (U : M) ∧
      (U : M) * B = B' * (U : M) ∧ (U : M) * C = C' * (U : M) := by
  obtain ⟨b0,b1⟩ := diagonal_eq hne h.tb h.ab
  obtain ⟨c0,c1⟩ := diagonal_eq hne h.tc h.ac
  have prod : B 0 1 * B 1 0 = B' 0 1 * B' 1 0 := by
    have e := h.db
    rw [det_fin_two,det_fin_two,b0,b1] at e
    linear_combination -e
  have nz' := mul_ne_zero_iff.mp (prod ▸ mul_ne_zero nz.1 nz.2 :
    B' 0 1 * B' 1 0 ≠ 0)
  have d : (diag2 (B' 0 1) (B 0 1)).det ≠ 0 := by
    simpa [diag2,det_fin_two] using mul_ne_zero nz'.1 nz.1
  let U : Mˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ d
  refine ⟨U,?_,?_,?_⟩
  · change diag2 (B' 0 1) (B 0 1) * _ = _ * diag2 (B' 0 1) (B 0 1)
    exact scale_intertwines rfl rfl (by simp [diag2]) (by simp [diag2])
  · change diag2 (B' 0 1) (B 0 1) * B = B' * diag2 (B' 0 1) (B 0 1)
    exact scale_intertwines b0 b1 rfl (prod.trans (mul_comm _ _))
  · have e := h.abc
    rw [mul_assoc,mul_assoc] at e
    obtain ⟨e0,e1⟩ := diagonal_eq hne h.bc e
    simp only [Matrix.mul_apply,Fin.sum_univ_two,b0,b1,c0,c1] at e0 e1
    have h10 := add_left_cancel e0
    have h01 := add_right_cancel e1
    change diag2 (B' 0 1) (B 0 1) * C = C' * diag2 (B' 0 1) (B 0 1)
    apply scale_intertwines c0 c1 _ (h10.trans (mul_comm _ _))
    apply mul_left_cancel₀ nz.2
    linear_combination B' 0 1 * h01 - C' 0 1 * prod

private theorem restore {P Q U : Mˣ} {X Y : M}
    (h : (U : M) * inBasis P X = inBasis Q Y * (U : M)) :
    ((Q * U * P⁻¹ : Mˣ) : M) * X = Y * ((Q * U * P⁻¹ : Mˣ) : M) := by
  have e := congrArg (fun Z : M => (Q : M) * Z * (↑P⁻¹ : M)) h
  simp only [inBasis,mul_assoc,Units.mul_inv,mul_one] at e
  rw [← mul_assoc (Q : M) (↑Q⁻¹ : M),Units.mul_inv,one_mul] at e
  simpa only [Units.val_mul,mul_assoc] using e

/-- The same ordered roots a,b are used for both eigenbases. Only the first pair
needs a commutator hypothesis. The third matrices may be arbitrary. -/
theorem exists_conj_of_trace_data (A B C A' B' C' : M)
    (disc : A.trace^2 - 4*A.det ≠ 0) (comm : (A*B-B*A).det ≠ 0)
    (h : TraceData A B C A' B' C') :
    ∃ S : Mˣ, (S : M)*A = A'*(S : M) ∧ (S : M)*B = B'*(S : M) ∧
      (S : M)*C = C'*(S : M) := by
  obtain ⟨a,b,ne,r,s⟩ := roots A disc
  obtain ⟨P,hp⟩ := diagonalize A ne r s
  obtain ⟨Q,hq⟩ := diagonalize A' ne (by rw [← h.ta,← h.da]; exact r)
    (by rw [← h.ta,← h.da]; exact s)
  have t := transport h P Q
  rw [hp,hq] at t
  have e := (basis_comm P A B).trans_ne comm
  rw [hp] at e
  obtain ⟨U,ea,eb,ec⟩ := match_diag ne t (offdiag e)
  refine ⟨Q*U*P⁻¹,restore ?_,restore eb,restore ec⟩
  rw [hp,hq]
  exact ea

/-- Indexed interface for the graph frames in Proposition 5. -/
theorem exists_conj_triple (X Y : Fin 3 → M)
    (disc : (X 0).trace^2 - 4*(X 0).det ≠ 0)
    (comm : (X 0 * X 1 - X 1 * X 0).det ≠ 0)
    (h : TraceData (X 0) (X 1) (X 2) (Y 0) (Y 1) (Y 2)) :
    ∃ S : Mˣ, ∀ i, (S : M) * X i = Y i * (S : M) := by
  obtain ⟨S,ha,hb,hc⟩ := exists_conj_of_trace_data _ _ _ _ _ _ disc comm h
  refine ⟨S,fun i => ?_⟩
  fin_cases i <;> assumption

end Unlabeled.GramConjugacy
