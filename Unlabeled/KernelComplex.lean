module

public import Unlabeled.EventualExact
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# The complex of the three kernel directions

`P_m` is the space of fiber polynomials of degree `m` in the 18 dual coordinates `U, V` of `F`.
The three columns of `K → F` give commuting directional derivatives. Left exterior multiplication
by `∑ e_s δ_s` is written in the bases `1`, `e_s`, `(e₂₃, e₃₁, e₁₂)`, `e₁₂₃`, so that the
differentials are `grad`, `curl` and `div`.
-/

@[expose] public section
noncomputable section
namespace Unlabeled.KernelComplex
open MvPolynomial Module Function

/-! ### Exterior multiplication and contraction in three directions -/

section Calculus
variable {A X Y Z : Type*} [CommRing A] [AddCommGroup X] [Module A X] [AddCommGroup Y]
  [Module A Y] [AddCommGroup Z] [Module A Z]

/-- Exterior degree `0 → 1`. -/
def grad (δ : Fin 3 → X →ₗ[A] Y) : X →ₗ[A] (Fin 3 → Y) := LinearMap.pi δ

/-- Exterior degree `1 → 2`. -/
def curl (δ : Fin 3 → X →ₗ[A] Y) : (Fin 3 → X) →ₗ[A] (Fin 3 → Y) :=
  LinearMap.pi ![δ 1 ∘ₗ LinearMap.proj 2 - δ 2 ∘ₗ LinearMap.proj 1,
    δ 2 ∘ₗ LinearMap.proj 0 - δ 0 ∘ₗ LinearMap.proj 2,
    δ 0 ∘ₗ LinearMap.proj 1 - δ 1 ∘ₗ LinearMap.proj 0]

/-- Exterior degree `2 → 3`. -/
def div (δ : Fin 3 → X →ₗ[A] Y) : (Fin 3 → X) →ₗ[A] Y :=
  δ 0 ∘ₗ LinearMap.proj 0 + δ 1 ∘ₗ LinearMap.proj 1 + δ 2 ∘ₗ LinearMap.proj 2

theorem grad_apply (δ : Fin 3 → X →ₗ[A] Y) (f : X) (s : Fin 3) : grad δ f s = δ s f := rfl

theorem curl_apply (δ : Fin 3 → X →ₗ[A] Y) (a : Fin 3 → X) :
    curl δ a = ![δ 1 (a 2) - δ 2 (a 1), δ 2 (a 0) - δ 0 (a 2), δ 0 (a 1) - δ 1 (a 0)] := by
  funext s; fin_cases s <;> rfl

theorem div_apply (δ : Fin 3 → X →ₗ[A] Y) (b : Fin 3 → X) :
    div δ b = δ 0 (b 0) + δ 1 (b 1) + δ 2 (b 2) := rfl

theorem curl_grad (δ : Fin 3 → X →ₗ[A] Y) (δ' : Fin 3 → Y →ₗ[A] Z)
    (h : ∀ i j x, δ' i (δ j x) = δ' j (δ i x)) (f : X) : curl δ' (grad δ f) = 0 := by
  rw [curl_apply]
  funext s
  fin_cases s <;> simp [grad_apply, h 1 2, h 2 0, h 0 1]

theorem div_curl (δ : Fin 3 → X →ₗ[A] Y) (δ' : Fin 3 → Y →ₗ[A] Z)
    (h : ∀ i j x, δ' i (δ j x) = δ' j (δ i x)) (a : Fin 3 → X) : div δ' (curl δ a) = 0 := by
  change δ' 0 (δ 1 (a 2) - δ 2 (a 1)) + δ' 1 (δ 2 (a 0) - δ 0 (a 2)) +
    δ' 2 (δ 0 (a 1) - δ 1 (a 0)) = 0
  rw [map_sub, map_sub, map_sub, h 1 0, h 2 0, h 2 1]
  abel

end Calculus

section Homotopy
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- Contraction `∑ w_s ι_s`, exterior degree `1 → 0`. -/
def dot (w : Fin 3 → S) (a : Fin 3 → S) : S := w 0 * a 0 + w 1 * a 1 + w 2 * a 2

/-- Contraction `∑ w_s ι_s`, exterior degree `2 → 1`. -/
def cross (w : Fin 3 → S) (b : Fin 3 → S) : Fin 3 → S :=
  ![b 1 * w 2 - b 2 * w 1, b 2 * w 0 - b 0 * w 2, b 0 * w 1 - b 1 * w 0]

/-- Contraction `∑ w_s ι_s`, exterior degree `3 → 2`. -/
def scalar (w : Fin 3 → S) (c : S) : Fin 3 → S := fun s => w s * c

variable (D : Fin 3 → Derivation A S S) (w : Fin 3 → S)

/-- The Euler operator `∑ w_s δ_s`. -/
def euler (f : S) : S := w 0 * D 0 f + w 1 * D 1 f + w 2 * D 2 f

/-- The directional derivatives as linear maps. -/
abbrev lin (s : Fin 3) : S →ₗ[A] S := (D s : S →ₗ[A] S)

variable {D w} (hw : ∀ i j, D i (w j) = if i = j then 1 else 0)

theorem anti_zero (f : S) : dot w (grad (lin D) f) = euler D w f := rfl

include hw

/-- In exterior degree `h` the anticommutator is the Euler operator plus `h`. -/
theorem anti_one (a : Fin 3 → S) (s : Fin 3) :
    grad (lin D) (dot w a) s + cross w (curl (lin D) a) s = euler D w (a s) + a s := by
  rw [curl_apply]
  fin_cases s <;>
    simp [grad_apply, dot, cross, euler, hw, Derivation.leibniz] <;> ring

theorem anti_two (b : Fin 3 → S) (s : Fin 3) :
    curl (lin D) (cross w b) s + scalar w (div (lin D) b) s = euler D w (b s) + 2 * b s := by
  rw [curl_apply, div_apply]
  fin_cases s <;>
    simp [scalar, cross, euler, hw, Derivation.leibniz] <;> ring

theorem anti_three (c : S) :
    div (lin D) (scalar w c) = euler D w c + 3 * c := by
  rw [div_apply]
  simp [scalar, euler, hw, Derivation.leibniz]
  ring

end Homotopy

/-! ### Polynomials of fiber degree `m - h` -/

section Hom
variable {σ A : Type*} [CommRing A]

theorem c_add (F E : MvPolynomial σ A) (d : σ →₀ ℕ) :
    (F + E).coeff d = F.coeff d + E.coeff d := by simp

theorem c_zero (d : σ →₀ ℕ) : (0 : MvPolynomial σ A).coeff d = 0 := by simp

variable (σ A) in
/-- Polynomials homogeneous of degree `m - h`; zero when `m < h`. -/
def Hom (m h : ℕ) : Submodule A (MvPolynomial σ A) where
  carrier := {F | ∀ d, F.coeff d ≠ 0 → d.degree + h = m}
  zero_mem' d hd := (hd (c_zero d)).elim
  add_mem' {F E} hF hE d hd := by
    by_cases h₁ : F.coeff d = 0
    · exact hE d fun h₂ => hd (by rw [c_add, h₁, h₂, add_zero])
    · exact hF d h₁
  smul_mem' a F hF d hd := hF d fun h => hd (by rw [coeff_smul, h, smul_zero])

variable {m h : ℕ} {F : MvPolynomial σ A}

theorem mem_hom : F ∈ Hom σ A m h ↔ ∀ d, F.coeff d ≠ 0 → d.degree + h = m := Iff.rfl

theorem hom_of_homogeneous {n : ℕ} (hF : F.IsHomogeneous n) (hn : n + h = m) :
    F ∈ Hom σ A m h := by
  rw [mem_hom]
  intro d hd
  by_contra hc
  exact hd (hF.coeff_eq_zero fun he => hc (he ▸ hn))

theorem homogeneous_of_hom {n : ℕ} (hF : F ∈ Hom σ A m h) (hn : n + h = m) :
    F.IsHomogeneous n := fun d hd => by
  have := mem_hom.1 hF d hd
  have he : Finsupp.weight 1 d = d.degree :=
    (DFunLike.congr_fun Finsupp.degree_eq_weight_one d).symm
  rw [he]
  omega

theorem hom_cases (hF : F ∈ Hom σ A m h) : F = 0 ∨ ∃ n, n + h = m ∧ F.IsHomogeneous n := by
  by_cases hm : h ≤ m
  · exact Or.inr ⟨m - h, by omega, homogeneous_of_hom hF (by omega)⟩
  · left
    ext d
    by_contra hd
    have := mem_hom.1 hF d fun h => hd (h.trans (c_zero d).symm)
    omega

theorem mem_hom_zero {n : ℕ} : F ∈ Hom σ A n 0 ↔ F.IsHomogeneous n :=
  ⟨fun hF => homogeneous_of_hom hF rfl, fun hF => hom_of_homogeneous hF rfl⟩

theorem pderiv_mem (hF : F ∈ Hom σ A m h) (i : σ) : pderiv i F ∈ Hom σ A m (h + 1) := by
  rw [mem_hom]
  intro d hd
  rw [coeff_pderiv] at hd
  have := mem_hom.1 hF _ (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.degree_single] at this
  omega

theorem X_mul_mem (hF : F ∈ Hom σ A m (h + 1)) (i : σ) : X i * F ∈ Hom σ A m h := by
  rcases hom_cases hF with rfl | ⟨n, hn, hF⟩
  · simp
  · exact hom_of_homogeneous ((isHomogeneous_X A i).mul hF) (by omega)

end Hom

/-! ### The split model -/

section Model
variable {A Y : Type*} [CommRing A]

/-- Degree in the three kernel variables. -/
def wdeg (d : Fin 3 ⊕ Y →₀ ℕ) : ℕ := d (.inl 0) + d (.inl 1) + d (.inl 2)

/-- Division of the part of `w`-degree `b` by `b + j`. -/
def scale (A Y : Type*) [CommRing A] (j : ℕ) :
    MvPolynomial (Fin 3 ⊕ Y) A →ₗ[A] MvPolynomial (Fin 3 ⊕ Y) A :=
  (basisMonomials (Fin 3 ⊕ Y) A).constr A fun d =>
    monomial d (Ring.inverse ((wdeg d + j : ℕ) : A))

theorem scale_monomial (j : ℕ) (d : Fin 3 ⊕ Y →₀ ℕ) (r : A) :
    scale A Y j (monomial d r) = monomial d (r * Ring.inverse ((wdeg d + j : ℕ) : A)) := by
  have h : monomial d r = r • basisMonomials (Fin 3 ⊕ Y) A d := by simp [smul_monomial]
  rw [h, map_smul, scale, Basis.constr_basis, smul_monomial, smul_eq_mul]

theorem coeff_scale (j : ℕ) (F : MvPolynomial (Fin 3 ⊕ Y) A) (d : Fin 3 ⊕ Y →₀ ℕ) :
    (scale A Y j F).coeff d = F.coeff d * Ring.inverse ((wdeg d + j : ℕ) : A) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, c_add, c_add, hp, hq, add_mul]
  | monomial e r =>
    rw [scale_monomial, coeff_monomial, coeff_monomial]
    split
    next h => rw [h]
    next => rw [zero_mul]

theorem scale_mem {m h : ℕ} {F : MvPolynomial (Fin 3 ⊕ Y) A} (hF : F ∈ Hom _ A m h) (j : ℕ) :
    scale A Y j F ∈ Hom _ A m h := by
  rw [mem_hom]
  intro d hd
  rw [coeff_scale] at hd
  exact mem_hom.1 hF d (left_ne_zero_of_mul hd)

theorem pderiv_scale (j : ℕ) (s : Fin 3) (F : MvPolynomial (Fin 3 ⊕ Y) A) :
    pderiv (.inl s) (scale A Y j F) = scale A Y (j + 1) (pderiv (.inl s) F) := by
  ext d
  rw [coeff_pderiv, coeff_scale, coeff_scale, coeff_pderiv]
  have h : wdeg (d + Finsupp.single (.inl s) 1) + j = wdeg d + (j + 1) := by
    fin_cases s <;> simp [wdeg] <;> omega
  rw [h]
  ring

/-- The directions of the split model are the partial derivatives in `w`. -/
abbrev partials (A Y : Type*) [CommRing A] (s : Fin 3) :
    Derivation A (MvPolynomial (Fin 3 ⊕ Y) A) (MvPolynomial (Fin 3 ⊕ Y) A) := pderiv (.inl s)

abbrev wvar (A Y : Type*) [CommRing A] (s : Fin 3) : MvPolynomial (Fin 3 ⊕ Y) A := X (.inl s)

theorem partials_wvar (i j : Fin 3) : partials A Y i (wvar A Y j) = if i = j then 1 else 0 := by
  classical
  rw [partials, wvar, pderiv_X, Pi.single_apply]
  simp [eq_comm]

/-- The Euler operator has eigenvalue the `w`-degree. -/
theorem euler_monomial (d : Fin 3 ⊕ Y →₀ ℕ) (r : A) :
    euler (partials A Y) (wvar A Y) (monomial d r) = monomial d (wdeg d * r) := by
  unfold euler partials wvar
  rw [X_mul_pderiv_monomial, X_mul_pderiv_monomial, X_mul_pderiv_monomial, ← add_smul, ← add_smul,
    ← map_nsmul, nsmul_eq_mul]
  rfl

variable (hA : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A))
include hA

theorem euler_scale {j : ℕ} (hj : j ≠ 0) (F : MvPolynomial (Fin 3 ⊕ Y) A) :
    euler (partials A Y) (wvar A Y) (scale A Y j F) + (j : MvPolynomial (Fin 3 ⊕ Y) A) *
      scale A Y j F = F := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    conv_rhs => rw [← hp, ← hq]
    simp only [euler, map_add]
    ring
  | monomial d r =>
    have hs (x : A) : (j : MvPolynomial (Fin 3 ⊕ Y) A) * monomial d x = monomial d ((j : A) * x) := by
      rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul]
    rw [scale_monomial, euler_monomial, hs, ← map_add, ← add_mul, ← Nat.cast_add, mul_left_comm, Ring.mul_inverse_cancel _ (hA _ (by omega)),
      mul_one]

variable {m : ℕ}

theorem model_one (a : Fin 3 → MvPolynomial (Fin 3 ⊕ Y) A) (ha : ∀ s, a s ∈ Hom _ A m 1)
    (h : curl (lin (partials A Y)) a = 0) :
    ∃ f ∈ Hom _ A m 0, grad (lin (partials A Y)) f = a := by
  refine ⟨dot (wvar A Y) fun s => scale A Y 1 (a s), ?_, funext fun s => ?_⟩
  · exact add_mem (add_mem (X_mul_mem (scale_mem (ha 0) 1) _) (X_mul_mem (scale_mem (ha 1) 1) _))
      (X_mul_mem (scale_mem (ha 2) 1) _)
  · have hc : curl (lin (partials A Y)) (fun s => scale A Y 1 (a s)) = 0 := by
      rw [curl_apply] at h ⊢
      funext t
      have ht := congrArg (scale A Y 2) (congrFun h t)
      fin_cases t <;> simpa [pderiv_scale] using ht
    have := anti_one partials_wvar (fun s => scale A Y 1 (a s)) s
    rw [hc] at this
    have he := euler_scale hA one_ne_zero (a s)
    rw [Nat.cast_one, one_mul, ← this] at he
    rw [← he]
    fin_cases s <;> simp [cross]

theorem model_two (b : Fin 3 → MvPolynomial (Fin 3 ⊕ Y) A) (hb : ∀ s, b s ∈ Hom _ A m 2)
    (h : div (lin (partials A Y)) b = 0) :
    ∃ a : Fin 3 → MvPolynomial (Fin 3 ⊕ Y) A, (∀ s, a s ∈ Hom _ A m 1) ∧
      curl (lin (partials A Y)) a = b := by
  refine ⟨cross (wvar A Y) fun s => scale A Y 2 (b s), fun s => ?_, funext fun s => ?_⟩
  · have hx (i j) : scale A Y 2 (b i) * wvar A Y j ∈ Hom _ A m 1 := by
      rw [mul_comm]; exact X_mul_mem (scale_mem (hb i) 2) _
    fin_cases s <;> exact sub_mem (hx _ _) (hx _ _)
  · have hc : div (lin (partials A Y)) (fun s => scale A Y 2 (b s)) = 0 := by
      rw [div_apply] at h ⊢
      simpa [pderiv_scale] using congrArg (scale A Y 3) h
    have := anti_two partials_wvar (fun s => scale A Y 2 (b s)) s
    rw [hc] at this
    have he := euler_scale hA two_ne_zero (b s)
    rw [Nat.cast_ofNat, ← this] at he
    rw [← he]
    simp [scalar]

theorem model_three (c : MvPolynomial (Fin 3 ⊕ Y) A) (hc : c ∈ Hom _ A m 3) :
    ∃ b : Fin 3 → MvPolynomial (Fin 3 ⊕ Y) A, (∀ s, b s ∈ Hom _ A m 2) ∧
      div (lin (partials A Y)) b = c := by
  refine ⟨scalar (wvar A Y) (scale A Y 3 c), fun s => X_mul_mem (scale_mem hc 3) _, ?_⟩
  rw [anti_three partials_wvar]
  exact_mod_cast euler_scale hA three_ne_zero c

/-- The common kernel consists of the polynomials in the quotient variables only. -/
theorem model_kernel (F : MvPolynomial (Fin 3 ⊕ Y) A) :
    (∀ s, partials A Y s F = 0) ↔ ∃ E : MvPolynomial Y A, rename .inr E = F := by
  constructor
  · intro h
    refine exists_rename_eq_of_vars_subset_range F _ Sum.inr_injective ?_
    intro x hx
    obtain ⟨d, hd, hx⟩ := (mem_vars_iff_mem_support x).1 hx
    rcases x with s | y
    · exfalso
      have hc := congrArg (fun P => P.coeff (d - Finsupp.single (.inl s) 1)) (h s)
      have hs : Finsupp.single (.inl s) 1 ≤ d := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hx)
      rw [coeff_pderiv, tsub_add_cancel_of_le hs, c_zero, ← Nat.cast_succ] at hc
      exact (mem_support_iff.1 hd) ((hA _ (Nat.succ_ne_zero _)).mul_left_eq_zero.1 hc)
    · exact ⟨y, rfl⟩
  · rintro ⟨E, rfl⟩ s
    refine pderiv_eq_zero_of_notMem_vars fun hs => ?_
    obtain ⟨y, _, hy⟩ := mem_vars_rename _ _ hs
    simp at hy

end Model

/-! ### Directional derivatives and linear changes of variables -/

/-- The nine coordinates `U` and the nine coordinates `V`. -/
abbrev G := Bigraded.V 8

section Direction
variable {A : Type*} [CommRing A]

/-- The derivative `∑ c_g ∂/∂X_g` as a linear map. -/
def dirLin (c : G → A) : MvPolynomial G A →ₗ[A] MvPolynomial G A :=
  ∑ g, c g • (pderiv (R := A) g).toLinearMap

theorem dirLin_apply (c : G → A) (F : MvPolynomial G A) :
    dirLin c F = ∑ g, c g • pderiv g F := by
  simp only [dirLin, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

/-- The derivative `∑ c_g ∂/∂X_g` along a column with coefficients in the base ring. -/
def dir (c : G → A) : Derivation A (MvPolynomial G A) (MvPolynomial G A) :=
  Derivation.mk' (dirLin c) fun a b => by
    rw [dirLin_apply, dirLin_apply, dirLin_apply, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Derivation.leibniz, smul_add, smul_comm (c g) a, smul_comm (c g) b]

theorem dir_apply (c : G → A) (F : MvPolynomial G A) : dir c F = ∑ g, c g • pderiv g F :=
  dirLin_apply c F

theorem dir_X (c : G → A) (g : G) : dir c (X g) = C (c g) := by
  rw [dir_apply, Finset.sum_eq_single g]
  · rw [pderiv_X_self, smul_eq_C_mul, mul_one]
  · intro b _ hb
    rw [pderiv_X_of_ne hb.symm, smul_zero]
  · simp

theorem dir_comm (c c' : G → A) (F : MvPolynomial G A) : dir c (dir c' F) = dir c' (dir c F) := by
  simp only [dir_apply, map_sum, Derivation.map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
  rw [pderiv_comm, smul_comm]

theorem dir_mem {m h : ℕ} {F : MvPolynomial G A} (hF : F ∈ Hom G A m h) (c : G → A) :
    dir c F ∈ Hom G A m (h + 1) := by
  rw [dir_apply]
  exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (pderiv_mem hF g)

/-- Linear substitution of variables. -/
def subst {τ τ' : Type*} [Fintype τ'] (M : Matrix τ τ' A) :
    MvPolynomial τ A →ₐ[A] MvPolynomial τ' A := aeval fun g => ∑ j, C (M g j) * X j

theorem subst_X {τ τ' : Type*} [Fintype τ'] (M : Matrix τ τ' A) (g : τ) :
    subst M (X g) = ∑ j, C (M g j) * X j := aeval_X _ _

theorem subst_C {τ τ' : Type*} [Fintype τ'] (M : Matrix τ τ' A) (a : A) :
    subst M (C a) = C a := by simp [subst, algebraMap_eq]

theorem subst_comp {τ τ' τ'' : Type*} [Fintype τ'] [Fintype τ''] (M : Matrix τ τ' A)
    (N : Matrix τ' τ'' A) : (subst N).comp (subst M) = subst (M * N) := by
  refine MvPolynomial.algHom_ext fun g => ?_
  rw [AlgHom.comp_apply, subst_X, subst_X, map_sum]
  simp only [map_mul, subst_C, subst_X, Matrix.mul_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem subst_one {τ : Type*} [Fintype τ] [DecidableEq τ] :
    subst (1 : Matrix τ τ A) = AlgHom.id A _ := by
  refine MvPolynomial.algHom_ext fun g => ?_
  rw [subst_X, Finset.sum_eq_single g]
  · simp
  · intro j _ hj
    simp [Matrix.one_apply_ne hj.symm]
  · simp

theorem subst_mem {τ τ' : Type*} [Fintype τ'] (M : Matrix τ τ' A) {m h : ℕ} {F : MvPolynomial τ A}
    (hF : F ∈ Hom τ A m h) : subst M F ∈ Hom τ' A m h := by
  rcases hom_cases hF with rfl | ⟨n, hn, hF⟩
  · simp
  · refine hom_of_homogeneous (n := 1 * n) (hF.aeval _ fun g => ?_) (by omega)
    exact IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (isHomogeneous_C _ (M g j)).mul (isHomogeneous_X A j)

end Direction

/-- A splitting of the three columns over `A`: an invertible matrix whose first three columns are
`c`. The remaining columns give the quotient coordinates. -/
structure Frame {A : Type*} [CommRing A] (c : Fin 3 → G → A) (Y : Type*) [Fintype Y]
    [DecidableEq Y] where
  mat : Matrix G (Fin 3 ⊕ Y) A
  inv : Matrix (Fin 3 ⊕ Y) G A
  mat_inv : mat * inv = 1
  inv_mat : inv * mat = 1
  col : ∀ s g, mat g (.inl s) = c s g

namespace Frame
variable {A : Type*} [CommRing A] {Y : Type*} [Fintype Y] [DecidableEq Y] {c : Fin 3 → G → A}
  (fr : Frame c Y)

/-- The change to the kernel variables `w` and the quotient variables `Y`. -/
def coords : MvPolynomial G A ≃ₐ[A] MvPolynomial (Fin 3 ⊕ Y) A :=
  AlgEquiv.ofAlgHom (subst fr.mat) (subst fr.inv)
    (by rw [subst_comp, fr.inv_mat, subst_one]) (by rw [subst_comp, fr.mat_inv, subst_one])

theorem coords_apply (F : MvPolynomial G A) : fr.coords F = subst fr.mat F := rfl

theorem coords_mem {m h : ℕ} {F : MvPolynomial G A} (hF : F ∈ Hom G A m h) :
    fr.coords F ∈ Hom _ A m h := subst_mem _ hF

theorem symm_mem {m h : ℕ} {F : MvPolynomial (Fin 3 ⊕ Y) A} (hF : F ∈ Hom _ A m h) :
    fr.coords.symm F ∈ Hom G A m h := subst_mem fr.inv hF

/-- In the split coordinates the kernel directions are the partial derivatives in `w`. -/
theorem chain (s : Fin 3) (F : MvPolynomial G A) :
    fr.coords (dir (c s) F) = partials A Y s (fr.coords F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [show dir (c s) (C a) = 0 from derivation_C _ _, map_zero, coords_apply, subst_C]
    exact (pderiv_C).symm
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p g hp =>
    have hX : partials A Y s (fr.coords (X g)) = C (c s g) := by
      rw [coords_apply, subst_X, map_sum, Finset.sum_eq_single (.inl s)]
      · rw [partials, pderiv_C_mul, pderiv_X_self, mul_one, fr.col]
      · intro j _ hj
        rw [partials, pderiv_C_mul, pderiv_X_of_ne hj, mul_zero]
      · simp
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, hX, dir_X, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp]
    congr 2
    exact subst_C _ _

end Frame

/-! ### Coefficient vectors -/

/-- Exponents of the fiber monomials of degree `m - h`; empty when `m < h`. -/
abbrev J (m h : ℕ) := {d : G →₀ ℕ // d.degree + h = m}

instance (m h : ℕ) : Finite (J m h) :=
  ((Finsupp.finite_of_degree_le (σ := G) m).subset
    (show {d : G →₀ ℕ | d.degree + h = m} ⊆ _ from fun d hd => by
      have hd : d.degree + h = m := hd
      change d.degree ≤ m
      omega)).to_subtype

instance (m h : ℕ) : Fintype (J m h) := Fintype.ofFinite _

section Vector
variable {A : Type*} [CommRing A] {m h : ℕ}

/-- The polynomial with given coefficients. -/
def poly (A : Type*) [CommRing A] (m h : ℕ) : (J m h → A) →ₗ[A] MvPolynomial G A :=
  ∑ d : J m h, (monomial d.1 : A →ₗ[A] MvPolynomial G A) ∘ₗ LinearMap.proj d

theorem coeff_poly (f : J m h → A) (e : G →₀ ℕ) :
    (poly A m h f).coeff e = if he : e.degree + h = m then f ⟨e, he⟩ else 0 := by
  classical
  simp only [poly, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, coeff_sum,
    coeff_monomial]
  split
  next he =>
    rw [Finset.sum_eq_single ⟨e, he⟩]
    · simp
    · intro d _ hd
      exact ite_eq_right fun h => hd (Subtype.ext h)
    · simp
  next he => exact Finset.sum_eq_zero fun d _ => ite_eq_right fun h' : d.1 = e => he (by rw [← h']; exact d.2)

theorem poly_mem (f : J m h → A) : poly A m h f ∈ Hom G A m h := by
  rw [mem_hom]
  intro d hd
  by_contra hc
  exact hd (by rw [coeff_poly, dite_eq_right hc])

/-- The coefficients in degree `m - h`. -/
def vec (A : Type*) [CommRing A] (m h : ℕ) : MvPolynomial G A →ₗ[A] (J m h → A) :=
  LinearMap.pi fun d => lcoeff A d.1

theorem vec_apply (F : MvPolynomial G A) (d : J m h) : vec A m h F d = F.coeff d.1 := rfl

theorem vec_poly (f : J m h → A) : vec A m h (poly A m h f) = f := by
  funext d
  rw [vec_apply, coeff_poly, dite_eq_left d.2]

theorem poly_injective : Injective (poly A m h) := LeftInverse.injective vec_poly

theorem poly_vec {F : MvPolynomial G A} (hF : F ∈ Hom G A m h) : poly A m h (vec A m h F) = F := by
  ext d
  rw [coeff_poly]
  split
  next => rfl
  next hd => by_contra hc; exact hd (mem_hom.1 hF d (Ne.symm hc))

/-- The three derivatives on coefficient vectors. -/
def dirs (c : Fin 3 → G → A) (m h : ℕ) (s : Fin 3) : (J m h → A) →ₗ[A] (J m (h + 1) → A) :=
  vec A m (h + 1) ∘ₗ (dir (c s) : MvPolynomial G A →ₗ[A] MvPolynomial G A) ∘ₗ poly A m h

variable (c : Fin 3 → G → A)

theorem poly_dirs (s : Fin 3) (f : J m h → A) :
    poly A m (h + 1) (dirs c m h s f) = dir (c s) (poly A m h f) :=
  poly_vec (dir_mem (poly_mem f) _)

theorem dirs_apply (s : Fin 3) (f : J m h → A) (d : J m (h + 1)) :
    dirs c m h s f d = ∑ g, c s g *
      (f ⟨d.1 + Finsupp.single g 1, by
        have := d.2; rw [map_add, Finsupp.degree_single]; omega⟩ * (d.1 g + 1)) := by
  change (dir (c s) (poly A m h f)).coeff d.1 = _
  rw [dir_apply, coeff_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [coeff_smul, coeff_pderiv, coeff_poly, dite_eq_left, smul_eq_mul]

theorem dirs_comm (i j : Fin 3) (f : J m h → A) :
    dirs c m (h + 1) i (dirs c m h j f) = dirs c m (h + 1) j (dirs c m h i f) := by
  apply poly_injective
  rw [poly_dirs, poly_dirs, poly_dirs, poly_dirs, dir_comm]

theorem mem_kernel (f : J m h → A) :
    f ∈ LinearMap.ker (grad (dirs c m h)) ↔ ∀ s, dir (c s) (poly A m h f) = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun s => ?_
  rw [← poly_dirs, grad_apply]
  exact (map_eq_zero_iff _ poly_injective).symm

end Vector

/-! ### Local exactness over a ring where the columns split -/

namespace Frame
variable {A : Type*} [CommRing A] {Y : Type*} [Fintype Y] [DecidableEq Y] {c : Fin 3 → G → A}
  (fr : Frame c Y) {m h : ℕ}

/-- Coefficient vectors read in the split coordinates. -/
def read (m h : ℕ) : (J m h → A) →ₗ[A] MvPolynomial (Fin 3 ⊕ Y) A :=
  fr.coords.toLinearMap ∘ₗ poly A m h

theorem read_apply (f : J m h → A) : fr.read m h f = fr.coords (poly A m h f) := rfl

theorem read_injective : Injective (fr.read m h) := fr.coords.injective.comp poly_injective

theorem read_mem (f : J m h → A) : fr.read m h f ∈ Hom _ A m h := fr.coords_mem (poly_mem f)

theorem read_surj {F : MvPolynomial (Fin 3 ⊕ Y) A} (hF : F ∈ Hom _ A m h) :
    ∃ f, fr.read m h f = F :=
  ⟨vec A m h (fr.coords.symm F), by
    rw [read_apply, poly_vec (fr.symm_mem hF), AlgEquiv.apply_symm_apply]⟩

theorem read_dirs (s : Fin 3) (f : J m h → A) :
    fr.read m (h + 1) (dirs c m h s f) = lin (partials A Y) s (fr.read m h f) := by
  rw [read_apply, poly_dirs, fr.chain]
  rfl

theorem read_curl (a : Fin 3 → J m h → A) :
    curl (lin (partials A Y)) (fun s => fr.read m h (a s)) =
      fun s => fr.read m (h + 1) (curl (dirs c m h) a s) := by
  rw [curl_apply, curl_apply]
  funext s
  fin_cases s <;> simp only [← read_dirs, ← map_sub] <;> rfl

theorem read_div (b : Fin 3 → J m h → A) :
    div (lin (partials A Y)) (fun s => fr.read m h (b s)) =
      fr.read m (h + 1) (div (dirs c m h) b) := by
  rw [div_apply, div_apply]
  simp only [← read_dirs, ← map_add]

variable (hA : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A))
include fr hA

theorem exact_one : Exact (grad (dirs c m 0)) (curl (dirs c m 1)) := by
  intro a
  refine ⟨fun ha => ?_, ?_⟩
  · obtain ⟨F, hF, h⟩ := model_one hA (fun s => fr.read m 1 (a s)) (fun s => fr.read_mem _) (by
      rw [read_curl, ha]; funext s; exact map_zero _)
    obtain ⟨f, rfl⟩ := fr.read_surj hF
    refine ⟨f, funext fun s => fr.read_injective ?_⟩
    rw [grad_apply, read_dirs]
    exact congrFun h s
  · rintro ⟨f, rfl⟩
    exact curl_grad _ _ (dirs_comm c) f

theorem exact_two : Exact (curl (dirs c m 1)) (div (dirs c m 2)) := by
  intro b
  refine ⟨fun hb => ?_, ?_⟩
  · obtain ⟨F, hF, h⟩ := model_two hA (fun s => fr.read m 2 (b s)) (fun s => fr.read_mem _) (by
      rw [read_div, hb]; exact map_zero _)
    choose a ha using fun s => fr.read_surj (hF s)
    refine ⟨a, funext fun s => fr.read_injective ?_⟩
    have := congrFun (fr.read_curl a) s
    rw [show (fun s => fr.read m 1 (a s)) = F from funext ha, h] at this
    exact this.symm
  · rintro ⟨a, rfl⟩
    exact div_curl _ _ (dirs_comm c) a

theorem surjective_div : Surjective (div (dirs c m 2)) := by
  intro x
  obtain ⟨F, hF, h⟩ := model_three hA (fr.read m 3 x) (fr.read_mem _)
  choose b hb using fun s => fr.read_surj (hF s)
  refine ⟨b, fr.read_injective ?_⟩
  rw [← read_div, show (fun s => fr.read m 2 (b s)) = F from funext hb, h]

/-- The local common kernel is the degree `m` part in the quotient variables. -/
theorem mem_kernel_iff (f : J m 0 → A) : f ∈ LinearMap.ker (grad (dirs c m 0)) ↔
    ∃ E : MvPolynomial Y A, E.IsHomogeneous m ∧ rename .inr E = fr.read m 0 f := by
  have h : f ∈ LinearMap.ker (grad (dirs c m 0)) ↔ ∀ s, partials A Y s (fr.read m 0 f) = 0 := by
    rw [LinearMap.mem_ker, funext_iff]
    refine forall_congr' fun s => ?_
    change grad (dirs c m 0) f s = 0 ↔ _
    rw [← map_eq_zero_iff _ fr.read_injective, grad_apply, read_dirs]
    rfl
  rw [h, model_kernel hA]
  refine exists_congr fun E => ⟨fun hE => ⟨?_, hE⟩, fun hE => hE.2⟩
  rw [← IsHomogeneous.rename_isHomogeneous_iff Sum.inr_injective, hE]
  exact mem_hom_zero.1 (fr.read_mem f)

omit hA in
/-- The coefficient vector of a polynomial in the quotient variables. -/
theorem lift_kernel (E : homogeneousSubmodule Y A m) :
    fr.read m 0 (vec A m 0 (fr.coords.symm (rename .inr E.1))) = rename .inr E.1 := by
  have hE : rename Sum.inr E.1 ∈ Hom (Fin 3 ⊕ Y) A m 0 :=
    mem_hom_zero.2 ((mem_homogeneousSubmodule _ _).1 E.2).rename_isHomogeneous
  rw [read_apply, poly_vec (fr.symm_mem hE), AlgEquiv.apply_symm_apply]

/-- The local form of `A_m`. -/
def kernelEquiv : homogeneousSubmodule Y A m ≃ₗ[A] LinearMap.ker (grad (dirs c m 0)) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict _ (vec A m 0 ∘ₗ fr.coords.symm.toLinearMap ∘ₗ
      (rename (R := A) (Sum.inr : Y → Fin 3 ⊕ Y)).toLinearMap ∘ₗ
        (homogeneousSubmodule Y A m).subtype) fun E =>
      (fr.mem_kernel_iff hA _).2 ⟨E.1, (mem_homogeneousSubmodule _ _).1 E.2,
        (fr.lift_kernel E).symm⟩)
    ⟨fun E E' h => by
      have h := congrArg (fun x => fr.read m 0 x.1) h
      change fr.read m 0 (vec A m 0 (fr.coords.symm (rename .inr E.1))) =
        fr.read m 0 (vec A m 0 (fr.coords.symm (rename .inr E'.1))) at h
      rw [lift_kernel, lift_kernel] at h
      exact Subtype.ext (rename_injective _ Sum.inr_injective h),
    fun f => by
      obtain ⟨E, hE, h⟩ := (fr.mem_kernel_iff hA f.1).1 f.2
      refine ⟨⟨E, (mem_homogeneousSubmodule _ _).2 hE⟩, Subtype.ext (fr.read_injective ?_)⟩
      exact (fr.lift_kernel ⟨E, (mem_homogeneousSubmodule _ _).2 hE⟩).trans h⟩

theorem read_kernelEquiv (E : homogeneousSubmodule Y A m) :
    fr.read m 0 (fr.kernelEquiv hA E).1 = rename .inr E.1 := fr.lift_kernel E

end Frame

/-! ### Transfer to localizations -/

section Localization
variable {B A : Type*} [CommRing B] [CommRing A] [Algebra B A] (S : Submonoid B)

/-- Extension of the coefficients of a column. -/
abbrev over (A : Type*) [CommRing A] [Algebra B A] (c : Fin 3 → G → B) : Fin 3 → G → A :=
  fun s g => algebraMap B A (c s g)

/-- Extension of coefficient vectors. -/
def ext (A : Type*) [CommRing A] [Algebra B A] (m h : ℕ) : (J m h → B) →ₗ[B] (J m h → A) :=
  LinearMap.pi fun d => Algebra.linearMap B A ∘ₗ LinearMap.proj d

/-- Extension in exterior degrees one and two. -/
def ext3 (A : Type*) [CommRing A] [Algebra B A] (m h : ℕ) :
    (Fin 3 → J m h → B) →ₗ[B] (Fin 3 → J m h → A) :=
  LinearMap.pi fun s => ext A m h ∘ₗ LinearMap.proj s

variable [IsLocalization S A] {m h : ℕ}

instance : IsLocalizedModule S (ext (B := B) A m h) :=
  IsLocalizedModule.pi S fun _ => Algebra.linearMap B A

instance : IsLocalizedModule S (ext3 (B := B) A m h) :=
  IsLocalizedModule.pi S fun _ => ext A m h

omit [IsLocalization S A] in
theorem ext_dirs (c : Fin 3 → G → B) (s : Fin 3) (f : J m h → B) :
    dirs (over A c) m h s (ext A m h f) = ext A m (h + 1) (dirs c m h s f) := by
  funext d
  change _ = algebraMap B A (dirs c m h s f d)
  rw [dirs_apply, dirs_apply, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul, map_mul, map_add, map_one, map_natCast]
  rfl

omit [IsLocalization S A] in
theorem map_eq {M N M' N' : Type*} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    [AddCommGroup M'] [Module B M'] [Module A M'] [IsScalarTower B A M']
    [AddCommGroup N'] [Module B N'] [Module A N'] [IsScalarTower B A N']
    (a : M →ₗ[B] M') [IsLocalizedModule S a] (b : N →ₗ[B] N') [IsLocalizedModule S b]
    (f : M →ₗ[B] N) (g : M' →ₗ[A] N') (h : ∀ x, g (a x) = b (f x)) :
    IsLocalizedModule.map S a b f = g.restrictScalars B := by
  refine IsLocalizedModule.linearMap_ext S a b (LinearMap.ext fun x => ?_)
  exact (IsLocalizedModule.map_apply S a b f x).trans (h x).symm

variable (c : Fin 3 → G → B)

theorem map_grad : IsLocalizedModule.map S (ext A m h) (ext3 A m (h + 1)) (grad (dirs c m h)) =
    (grad (dirs (over A c) m h)).restrictScalars B :=
  map_eq S _ _ _ _ fun f => funext fun s => ext_dirs c s f

theorem map_curl : IsLocalizedModule.map S (ext3 A m h) (ext3 A m (h + 1)) (curl (dirs c m h)) =
    (curl (dirs (over A c) m h)).restrictScalars B := by
  refine map_eq S _ _ _ _ fun a => ?_
  have h (i j : Fin 3) : dirs (over A c) m h i (ext3 A m h a j) =
      ext A m (h + 1) (dirs c m h i (a j)) := ext_dirs c i (a j)
  rw [curl_apply]
  simp only [h, ← map_sub]
  funext s
  change _ = ext A m _ (curl (dirs c m _) a s)
  rw [curl_apply]
  fin_cases s <;> rfl

theorem map_div : IsLocalizedModule.map S (ext3 A m h) (ext A m (h + 1)) (div (dirs c m h)) =
    (div (dirs (over A c) m h)).restrictScalars B := by
  refine map_eq S _ _ _ _ fun b => ?_
  have h (i j : Fin 3) : dirs (over A c) m h i (ext3 A m h b j) =
      ext A m (h + 1) (dirs c m h i (b j)) := ext_dirs c i (b j)
  rw [div_apply, div_apply, h, h, h, map_add, map_add]

/-- The localized common kernel is the common kernel over the localized ring. -/
def kernelExt : LinearMap.ker (grad (dirs c m 0)) →ₗ[B]
    LinearMap.ker (grad (dirs (over A c) m 0)) where
  toFun x := ⟨ext A m 0 x.1, by
    refine LinearMap.mem_ker.2 (funext fun s => ?_)
    have hx := congrFun (LinearMap.mem_ker.1 x.2) s
    change dirs (over A c) m 0 s (ext A m 0 x.1) = 0
    rw [ext_dirs, show dirs c m 0 s x.1 = 0 from hx, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

instance kernel_isLocalized : IsLocalizedModule S (kernelExt (A := A) (m := m) c) := by
  let g := grad (dirs c m 0)
  have hg (y : J m 0 → A) : IsLocalizedModule.map S (ext A m 0) (ext3 A m 1) g y =
      grad (dirs (over A c) m 0) y := LinearMap.congr_fun (map_grad S c) y
  let e : LinearMap.ker (IsLocalizedModule.map S (ext A m 0) (ext3 A m 1) g) ≃ₗ[B]
      LinearMap.ker (grad (dirs (over A c) m 0)) :=
    { toFun := fun x => ⟨x.1, LinearMap.mem_ker.2 ((hg x.1).symm.trans x.2)⟩
      invFun := fun x => ⟨x.1, LinearMap.mem_ker.2 ((hg x.1).trans x.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := LinearMap.toKerLocalized_isLocalizedModule A S (ext A m 0) (ext3 A m 1) g
  exact IsLocalizedModule.of_linearEquiv S (LinearMap.toKerIsLocalized S (ext A m 0) (ext3 A m 1) g) e

section Exactness
open EventualExact

omit [Algebra B A] [IsLocalization S A] in
theorem loc_injective {M N : Type*} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (f : M →ₗ[B] N) (hf : Injective f) : Injective (loc S f) :=
  (injective_iff S _ _ f).2 fun x hx =>
    ⟨1, S.one_mem, by rw [one_smul]; exact hf (hx.trans (map_zero f).symm)⟩

theorem loc_kernel {M N : Type*} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (f : M →ₗ[B] N) : Exact (loc S (LinearMap.ker f).subtype) (loc S f) :=
  (exact_iff S _ _ _ (LinearMap.ker f).subtype f).2
    ⟨fun x => ⟨1, S.one_mem, by rw [one_smul]; exact x.2⟩,
      fun y hy => ⟨1, S.one_mem, by rw [one_smul]; exact ⟨⟨y, hy⟩, rfl⟩⟩⟩

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {c} (fr : Frame (over A c) Y)
  (hA : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A))
include fr hA

theorem loc_one : Exact (loc S (grad (dirs c m 0))) (loc S (curl (dirs c m 1))) :=
  (exact_iff S _ _ _ _ _).2 ((exact_iff S (ext A m 0) (ext3 A m 1) (ext3 A m 2) _ _).1 (by
    rw [map_grad, map_curl]; exact fr.exact_one hA))

theorem loc_two : Exact (loc S (curl (dirs c m 1))) (loc S (div (dirs c m 2))) :=
  (exact_iff S _ _ _ _ _).2 ((exact_iff S (ext3 A m 1) (ext3 A m 2) (ext A m 3) _ _).1 (by
    rw [map_curl, map_div]; exact fr.exact_two hA))

theorem loc_three : Surjective (loc S (div (dirs c m 2))) :=
  (surjective_iff S _ _ _).2 ((surjective_iff S (ext3 A m 2) (ext A m 3) _).1 (by
    rw [map_div]; exact fr.surjective_div hA))

end Exactness

end Localization

/-! ### The bigraded sequence -/

open Bigraded EventualExact
variable {k : ℕ}

variable (k) in
/-- The columns of `K = O(-1,-1)³ → F = O(-1,0)⁹ ⊕ O(0,-1)⁹`. -/
structure Columns where
  c : Fin 3 → G → R k
  left : ∀ s i, c s (.inl i) ∈ piece k (0, 1)
  right : ∀ s i, c s (.inr i) ∈ piece k (1, 0)

variable (k) in
/-- `P_(m-h)[h,h]`: the monomial `U^α V^β` contributes the shift `(|α| + h, |β| + h)`. -/
def P (m h : ℕ) : GMod k := GMod.free fun d : J m h => deg d.1 + ((h : ℤ), (h : ℤ))

variable (k) in
/-- The three copies in exterior degrees one and two. -/
def P3 (m h : ℕ) : GMod k := GMod.pi fun _ : Fin 3 => P k m h

/-- Maps preserving homogeneous elements have bidegree zero. -/
theorem homogeneous_of_part {M N : GMod k} (f : M →ₗ[R k] N)
    (hf : ∀ u x, x ∈ M.part u → f x ∈ N.part u) : Homogeneous f := by
  classical
  intro u x
  obtain ⟨F, hF, hx⟩ := M.graded.sum_proj x
  have key (v : D) : N.grading.proj u (f (M.grading.proj v x)) =
      if v = u then f (M.grading.proj u x) else 0 := by
    have hv := hf v _ (M.grading.mem v x)
    split
    next h => subst h; exact N.grading.fix v _ hv
    next h => exact N.graded.ortho hv h
  change f (M.grading.proj u x) = N.grading.proj u (f x)
  have hs : N.grading.proj u (f x) = ∑ v ∈ F, if v = u then f (M.grading.proj u x) else 0 := by
    conv_lhs => rw [hx, map_sum, map_sum]
    exact Finset.sum_congr rfl fun v _ => key v
  rw [hs, Finset.sum_ite_eq']
  split
  next => rfl
  next h => rw [hF u h, map_zero]

namespace Columns
variable (C : Columns k) (m : ℕ)

theorem deg_single_left (i : I 8) : deg (k := 8) (Finsupp.single (.inl i) 1) = (1, 0) := by
  simp [deg_eq, Finsupp.single_apply]

theorem deg_single_right (i : I 8) : deg (k := 8) (Finsupp.single (.inr i) 1) = (0, 1) := by
  simp [deg_eq, Finsupp.single_apply]

theorem mem_P {m h : ℕ} {u : D} {x : J m h → R k} : x ∈ (P k m h).part u ↔
    ∀ d, x d ∈ piece k (u + (deg d.1 + ((h : ℤ), (h : ℤ)))) :=
  ⟨fun hx d => hx d trivial, fun hx d _ => hx d⟩

theorem shift_left (u v : D) (h : ℕ) :
    ((0, 1) : D) + (u + (v + (1, 0) + ((h : ℤ), (h : ℤ)))) =
      u + (v + (((h + 1 : ℕ) : ℤ), ((h + 1 : ℕ) : ℤ))) := by
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

theorem shift_right (u v : D) (h : ℕ) :
    ((1, 0) : D) + (u + (v + (0, 1) + ((h : ℤ), (h : ℤ)))) =
      u + (v + (((h + 1 : ℕ) : ℤ), ((h + 1 : ℕ) : ℤ))) := by
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

theorem mul_cast_mem {u : D} {y : R k} (hy : y ∈ piece k u) (n : ℕ) :
    y * ((n : R k) + 1) ∈ piece k u := by
  have h : y * ((n : R k) + 1) = ((n : ℂ) + 1) • y := by
    rw [smul_eq_C_mul, map_add, map_one, map_natCast, mul_comm]
  rw [h]
  exact Submodule.smul_mem _ _ hy

theorem dirs_part (h : ℕ) (s : Fin 3) {u : D} {x : J m h → R k} (hx : x ∈ (P k m h).part u) :
    dirs C.c m h s x ∈ (P k m (h + 1)).part u := by
  rw [mem_P] at hx ⊢
  intro d
  rw [dirs_apply]
  refine Submodule.sum_mem _ fun g _ => ?_
  have hd : (d.1 + Finsupp.single g 1).degree + h = m := by
    have := d.2; rw [map_add, Finsupp.degree_single]; omega
  have hy := mul_cast_mem (hx ⟨d.1 + Finsupp.single g 1, hd⟩) (d.1 g)
  rcases g with i | i
  · have ht := piece_mul (C.left s i) hy
    rw [deg_add, deg_single_left, shift_left] at ht
    exact ht
  · have ht := piece_mul (C.right s i) hy
    rw [deg_add, deg_single_right, shift_right] at ht
    exact ht

/-- The map `P_m → P_(m-1)[1,1]³`. -/
def d₀ : P k m 0 →ₗ[R k] P3 k m 1 := grad (dirs C.c m 0)

/-- The map `P_(m-1)[1,1]³ → P_(m-2)[2,2]³`. -/
def d₁ : P3 k m 1 →ₗ[R k] P3 k m 2 := curl (dirs C.c m 1)

/-- The map `P_(m-2)[2,2]³ → P_(m-3)[3,3]`. -/
def d₂ : P3 k m 2 →ₗ[R k] P k m 3 := div (dirs C.c m 2)

theorem d₀_homogeneous : Homogeneous (C.d₀ m) :=
  homogeneous_of_part _ fun _ _ hx s _ => C.dirs_part m 0 s hx

theorem d₁_homogeneous : Homogeneous (C.d₁ m) :=
  homogeneous_of_part _ fun u x hx s _ => by
    have h (i j : Fin 3) : dirs C.c m 1 i (x j) ∈ (P k m 2).part u :=
      C.dirs_part m 1 i (hx j trivial)
    match s with
    | 0 => exact Submodule.sub_mem _ (h 1 2) (h 2 1)
    | 1 => exact Submodule.sub_mem _ (h 2 0) (h 0 2)
    | 2 => exact Submodule.sub_mem _ (h 0 1) (h 1 0)

theorem d₂_homogeneous : Homogeneous (C.d₂ m) :=
  homogeneous_of_part _ fun u x hx => by
    have h (i j : Fin 3) : dirs C.c m 2 i (x j) ∈ (P k m 3).part u :=
      C.dirs_part m 2 i (hx j trivial)
    exact Submodule.add_mem _ (Submodule.add_mem _ (h _ _) (h _ _)) (h _ _)

/-- `A_m`, the common kernel of the three derivatives on `P_m`. It is not claimed to be free. -/
def kernel : GMod k := GMod.ker (C.d₀ m) (C.d₀_homogeneous m)

/-- `0 → A_m → P_m → P_(m-1)[1,1]³ → P_(m-2)[2,2]³ → P_(m-3)[3,3] → 0`. -/
def seq : Seq k 3 where
  obj i := match i with
    | 0 => C.kernel m
    | 1 => P k m 0
    | 2 => P3 k m 1
    | 3 => P3 k m 2
    | 4 => P k m 3
  map i := match i with
    | 0 => (LinearMap.ker (C.d₀ m)).subtype
    | 1 => C.d₀ m
    | 2 => C.d₁ m
    | 3 => C.d₂ m
  homogeneous i := match i with
    | 0 => GMod.sub_subtype _ _ _
    | 1 => C.d₀_homogeneous m
    | 2 => C.d₁_homogeneous m
    | 3 => C.d₂_homogeneous m

theorem isUnit_natCast (A : Type*) [CommRing A] [Algebra (R k) A] (n : ℕ) (hn : n ≠ 0) :
    IsUnit (n : A) := by
  have h : IsUnit (n : ℂ) := (Nat.cast_ne_zero.2 hn).isUnit
  simpa using (h.map (MvPolynomial.C (σ := V k))).map (algebraMap (R k) A)

/-- The first sequence is exact wherever the three columns split. -/
theorem exactOn (S : Submonoid (R k)) (A : Type*) [CommRing A] [Algebra (R k) A]
    [IsLocalization S A] {Y : Type*} [Fintype Y] [DecidableEq Y] (fr : Frame (over A C.c) Y) :
    (C.seq m).ExactOn S where
  first := loc_injective S (LinearMap.ker (C.d₀ m)).subtype Subtype.val_injective
  inner i := match i with
    | 0 => loc_kernel S (C.d₀ m)
    | 1 => loc_one S fr (isUnit_natCast (k := k) A)
    | 2 => loc_two S fr (isUnit_natCast (k := k) A)
  last := loc_three S fr (isUnit_natCast (k := k) A)

/-- Splittings over the standard opens give exactness in large bidegrees. -/
theorem large {Y : Type*} [Fintype Y] [DecidableEq Y]
    (h : ∀ i j : I k, Nonempty (Frame (over (Localization (.powers (den i j))) C.c) Y)) :
    Large (C.seq m).ExactIn :=
  (C.seq m).large fun i j => C.exactOn m _ _ (h i j).some

/-- Splittings in the local rings at the points of the base suffice. -/
theorem large_of_points {Y : Type*} [Fintype Y] [DecidableEq Y]
    (h : ∀ z : V k → ℂ, (∃ i, z (.inl i) ≠ 0) → (∃ j, z (.inr j) ≠ 0) →
      Nonempty (Frame (over (Localization (atPoint z)) C.c) Y)) :
    Large (C.seq m).ExactIn :=
  (C.seq m).large_of_points fun z hq hr => C.exactOn m _ _ (h z hq hr).some

/-- The dimension of `A_m` as the alternating sum of the free terms. -/
theorem finrank_kernel {u : D} (h : (C.seq m).ExactIn u) :
    (finrank ℂ ((C.kernel m).part u) : ℤ) =
      finrank ℂ ((P k m 0).part u) - 3 * finrank ℂ ((P k m 1).part u) +
        3 * finrank ℂ ((P k m 2).part u) - finrank ℂ ((P k m 3).part u) := by
  have hs := h.sum
  have h3 (h : ℕ) : finrank ℂ ((P3 k m h).part u) = 3 * finrank ℂ ((P k m h).part u) := by
    rw [P3, GMod.finrank_pi]; simp
  rw [Fin.sum_univ_five] at hs
  change (-1) ^ 0 * (finrank ℂ ((C.kernel m).part u) : ℤ) +
    (-1) ^ 1 * (finrank ℂ ((P k m 0).part u) : ℤ) + (-1) ^ 2 * (finrank ℂ ((P3 k m 1).part u) : ℤ) +
    (-1) ^ 3 * (finrank ℂ ((P3 k m 2).part u) : ℤ) +
    (-1) ^ 4 * (finrank ℂ ((P k m 3).part u) : ℤ) = 0 at hs
  rw [h3, h3] at hs
  push_cast at hs
  linarith

end Columns

/-! ### Multiplicities in the free terms -/

/-- There are `choose (8+p) 8 * choose (8+q) 8` monomials of bidegree `(p,q)`. -/
theorem card_deg (p q : ℕ) :
    Nat.card {d : G →₀ ℕ // deg d = ((p : ℤ), (q : ℤ))} = (8 + p).choose 8 * (8 + q).choose 8 := by
  rw [← Nat.card_congr (indices 8 p q), Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  rw [show 8 + 1 + p - 1 = 8 + p by omega, show 8 + 1 + q - 1 = 8 + q by omega,
    Nat.choose_symm_add, Nat.choose_symm_add]

/-- Degree in the variables `U`. -/
def degU (d : G →₀ ℕ) : ℕ := ∑ i, d (.inl i)

/-- Degree in the variables `V`. -/
def degV (d : G →₀ ℕ) : ℕ := ∑ i, d (.inr i)

theorem deg_eq_iff (d : G →₀ ℕ) (p q : ℕ) :
    deg d = ((p : ℤ), (q : ℤ)) ↔ (degU d, degV d) = (p, q) := by
  rw [deg_eq, Prod.mk.injEq, Prod.mk.injEq, Nat.cast_inj, Nat.cast_inj]
  rfl

theorem degree_eq (d : G →₀ ℕ) : d.degree = degU d + degV d := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]; rfl

theorem shift_nat (N M p q h : ℕ) : ((N : ℤ), (M : ℤ)) + (((p : ℤ), (q : ℤ)) + ((h : ℤ), (h : ℤ))) =
    (((N + p + h : ℕ) : ℤ), ((M + q + h : ℕ) : ℤ)) := by
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

/-- Monomials of total degree `n = m - h` with prescribed bidegree. -/
theorem card_fiber {m h n : ℕ} (hn : n + h = m) {x : ℕ × ℕ} (hx : x.1 + x.2 = n) :
    Nat.card {d : J m h // (degU d.1, degV d.1) = x} =
      (8 + x.1).choose 8 * (8 + x.2).choose 8 := by
  rw [← card_deg]
  refine Nat.card_congr
    { toFun := fun d => ⟨d.1.1, (deg_eq_iff _ _ _).2 d.2⟩
      invFun := fun d => ⟨⟨d.1, ?_⟩, (deg_eq_iff _ _ _).1 d.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hd := (deg_eq_iff _ _ _).1 d.2
  rw [degree_eq, show degU d.1 = x.1 from congrArg Prod.fst hd,
    show degV d.1 = x.2 from congrArg Prod.snd hd, hx, hn]

variable (k) in
/-- The dimension of `P_n[h,h]`, grouped by the bidegree of the fiber monomials. -/
theorem finrank_P {m h n : ℕ} (hn : n + h = m) (N M : ℕ) :
    finrank ℂ ((P k m h).part (N, M)) = ∑ x ∈ Finset.antidiagonal n,
      (8 + x.1).choose 8 * (8 + x.2).choose 8 * (H k (N + x.1 + h) * H k (M + x.2 + h)) := by
  classical
  have hdim := dim_free k (fun d : J m h => deg d.1 + ((h : ℤ), (h : ℤ))) ((N : ℤ), (M : ℤ))
    (fun d => N + degU d.1 + h) (fun d => M + degV d.1 + h) fun d => by
      rw [(deg_eq_iff d.1 _ _).2 rfl, shift_nat]
  refine hdim.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.antidiagonal n)
    (g := fun d : J m h => (degU d.1, degV d.1)) fun d _ => by
      have := d.2
      rw [degree_eq] at this
      exact Finset.mem_antidiagonal.2 (by dsimp only; omega)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_congr rfl fun d hd => by
    have hd := (Finset.mem_filter.1 hd).2
    rw [show degU d.1 = x.1 from congrArg Prod.fst hd,
      show degV d.1 = x.2 from congrArg Prod.snd hd],
    Finset.sum_const, smul_eq_mul, ← card_fiber hn (Finset.mem_antidiagonal.1 hx),
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

variable (k) in
/-- Terms of negative fiber degree vanish. -/
theorem finrank_P_of_lt {m h : ℕ} (hm : m < h) (u : D) : finrank ℂ ((P k m h).part u) = 0 := by
  have : IsEmpty (J m h) := ⟨fun d => by have := d.2; omega⟩
  have : Subsingleton (P k m h) := inferInstanceAs (Subsingleton (J m h → R k))
  exact Module.finrank_zero_of_subsingleton

end Unlabeled.KernelComplex
