module

public import Unlabeled.Modular
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Normalized kernels and common denominators (appendix, seven and eight lines)

A matrix `A` whose columns are split by `e : ρ ⊕ φ ≃ n` into pivot columns `P` (as many as there
are rows) and free columns `Q` has the kernel matrix `(-P⁻¹Q, I)`, in the original order of the
columns. `kernelNum` is the numerator `(-adj(P) Q, det(P) I)`, defined over any commutative ring
and compatible with ring homomorphisms.

The certificates use normalized kernels both modulo `p` and in characteristic zero. These are two
unrelated solutions of the same integer equations. There is no homomorphism `ℚ → ZMod p`, and none
is used: an integer numerator maps to both sides, and on each side it equals an integer scale times
the normalized value. This is the relation `CommonScale`. The scale is required to be nonzero
modulo `p`, and minors of the normalized values that are nonzero modulo `p` are then nonzero in
characteristic zero.

The denominators are kept apart.

* Test (A), `scaleA = s² k`. Here `s = det S` for the bordered matrix `S = [J E]`, and `k` is the
  pivot determinant of the numerator `s R` of the first view block `R` of the left kernel frame.
  So `k = s ^ c * det (pivot R)`, see `scaleK_eq`.
* Test (B), `scaleB = z f u`. Here `z` is the pivot determinant of `Tᵀ`, `f` that of the Jacobian
  `F` of the omitted-view map, and `u = det U₁`.

Nothing here refers to the numerical inputs of the certificates.
-/

@[expose] public section

open Matrix

namespace Unlabeled

namespace KernelScale

/-! ### Kernels with a chosen set of pivot columns -/

section Kernel

variable {R R' : Type*} [CommRing R] [CommRing R'] {l m n ρ φ : Type*}

/-- The pivot columns of `A`, in the order given by `e`. -/
def pivot (A : Matrix m n R) (e : ρ ⊕ φ ≃ n) : Matrix m ρ R := A.submatrix id (e ∘ Sum.inl)

/-- The free columns of `A`, in the order given by `e`. -/
def free (A : Matrix m n R) (e : ρ ⊕ φ ≃ n) : Matrix m φ R := A.submatrix id (e ∘ Sum.inr)

omit [CommRing R] [CommRing R'] in
theorem pivot_map (f : R → R') (A : Matrix m n R) (e : ρ ⊕ φ ≃ n) :
    pivot (A.map f) e = (pivot A e).map f := rfl

omit [CommRing R] [CommRing R'] in
theorem free_map (f : R → R') (A : Matrix m n R) (e : ρ ⊕ φ ≃ n) :
    free (A.map f) e = (free A e).map f := rfl

theorem pivot_smul (a : R) (A : Matrix m n R) (e : ρ ⊕ φ ≃ n) :
    pivot (a • A) e = a • pivot A e := rfl

omit [CommRing R] in
/-- Two matrices agree if they agree on the pivot rows and on the free rows. -/
theorem ext_split (e : ρ ⊕ φ ≃ n) {X Y : Matrix n l R}
    (hp : X.submatrix (e ∘ Sum.inl) id = Y.submatrix (e ∘ Sum.inl) id)
    (hf : X.submatrix (e ∘ Sum.inr) id = Y.submatrix (e ∘ Sum.inr) id) : X = Y := by
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  rcases i with i | i
  · exact congrFun (congrFun hp i) j
  · exact congrFun (congrFun hf i) j

variable [Fintype n] [Fintype ρ] [Fintype φ]

/-- The product `[P Q] (X₁, X₂) = P X₁ + Q X₂`. -/
theorem mul_eq_split (A : Matrix m n R) (e : ρ ⊕ φ ≃ n) (X : Matrix n l R) :
    A * X = pivot A e * X.submatrix (e ∘ Sum.inl) id +
      free A e * X.submatrix (e ∘ Sum.inr) id := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp,
    Fintype.sum_sum_type]
  rfl

variable [DecidableEq ρ] [DecidableEq φ]

/-- The kernel numerator `(-adj(P) Q, det(P) I)`, with rows in the original order. -/
def kernelNum (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) : Matrix n φ R :=
  (fromRows (-((pivot A e).adjugate * free A e)) ((pivot A e).det • 1)).submatrix e.symm id

/-- The normalized kernel matrix `(-P⁻¹ Q, I)`, with rows in the original order. -/
noncomputable def kernelMat (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) : Matrix n φ R :=
  (fromRows (-((pivot A e)⁻¹ * free A e)) 1).submatrix e.symm id

omit [Fintype n] [Fintype φ] in
theorem kernelNum_pivot (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) :
    (kernelNum A e).submatrix (e ∘ Sum.inl) id = -((pivot A e).adjugate * free A e) := by
  ext i j
  simp [kernelNum]

omit [Fintype n] [Fintype φ] in
theorem kernelNum_free (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) :
    (kernelNum A e).submatrix (e ∘ Sum.inr) id = (pivot A e).det • 1 := by
  ext i j
  simp [kernelNum]

omit [Fintype n] [Fintype φ] in
theorem kernelMat_pivot (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) :
    (kernelMat A e).submatrix (e ∘ Sum.inl) id = -((pivot A e)⁻¹ * free A e) := by
  ext i j
  simp [kernelMat]

omit [Fintype n] [Fintype φ] in
theorem kernelMat_free (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) :
    (kernelMat A e).submatrix (e ∘ Sum.inr) id = 1 := by
  ext i j
  simp [kernelMat]

/-- The columns of the numerator lie in the kernel, over any commutative ring. -/
theorem mul_kernelNum (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) : A * kernelNum A e = 0 := by
  rw [mul_eq_split A e, kernelNum_pivot, kernelNum_free, Matrix.mul_neg, ← Matrix.mul_assoc,
    mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    neg_add_cancel]

theorem mul_kernelMat (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) (h : IsUnit (pivot A e).det) :
    A * kernelMat A e = 0 := by
  rw [mul_eq_split A e, kernelMat_pivot, kernelMat_free, Matrix.mul_neg, ← Matrix.mul_assoc,
    mul_nonsing_inv _ h, Matrix.one_mul, Matrix.mul_one, neg_add_cancel]

/-- Every matrix of kernel vectors is determined by its free rows, up to the denominator. No
invertibility is assumed. -/
theorem det_smul_eq_kernelNum_mul (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) {X : Matrix n l R}
    (hX : A * X = 0) :
    (pivot A e).det • X = kernelNum A e * X.submatrix (e ∘ Sum.inr) id := by
  apply ext_split e
  · have h := congrArg ((pivot A e).adjugate * ·) hX
    simp only [mul_eq_split A e X, Matrix.mul_add, ← Matrix.mul_assoc, adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_zero] at h
    change (pivot A e).det • X.submatrix (e ∘ Sum.inl) id =
      (kernelNum A e).submatrix (e ∘ Sum.inl) id * X.submatrix (e ∘ Sum.inr) id
    rw [kernelNum_pivot, Matrix.neg_mul]
    exact eq_neg_of_add_eq_zero_left h
  · change (pivot A e).det • X.submatrix (e ∘ Sum.inr) id =
      (kernelNum A e).submatrix (e ∘ Sum.inr) id * X.submatrix (e ∘ Sum.inr) id
    rw [kernelNum_free, Matrix.smul_mul, Matrix.one_mul]

/-- The numerator is the denominator times any normalized solution. -/
theorem kernelNum_eq_smul (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) {X : Matrix n φ R}
    (hX : A * X = 0) (h1 : X.submatrix (e ∘ Sum.inr) id = 1) :
    kernelNum A e = (pivot A e).det • X := by
  rw [det_smul_eq_kernelNum_mul A e hX, h1, Matrix.mul_one]

theorem kernelNum_eq_smul_kernelMat (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n)
    (h : IsUnit (pivot A e).det) : kernelNum A e = (pivot A e).det • kernelMat A e :=
  kernelNum_eq_smul A e (mul_kernelMat A e h) (kernelMat_free A e)

/-- Kernel elements are the combinations of the columns of `kernelMat` with their free
coordinates as coefficients. -/
theorem eq_kernelMat_mul (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) (h : IsUnit (pivot A e).det)
    {X : Matrix n l R} (hX : A * X = 0) :
    X = kernelMat A e * X.submatrix (e ∘ Sum.inr) id := by
  have h' := det_smul_eq_kernelNum_mul A e hX
  rw [kernelNum_eq_smul_kernelMat A e h, Matrix.smul_mul] at h'
  exact h.smul_left_cancel.mp h'

/-- Uniqueness of the normalized kernel matrix. -/
theorem eq_kernelMat (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) (h : IsUnit (pivot A e).det)
    {X : Matrix n φ R} (hX : A * X = 0) (h1 : X.submatrix (e ∘ Sum.inr) id = 1) :
    X = kernelMat A e := by
  rw [eq_kernelMat_mul A e h hX, h1, Matrix.mul_one]

omit [Fintype n] [Fintype φ] in
/-- The numerator commutes with every ring homomorphism. -/
theorem kernelNum_map (f : R →+* R') (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) :
    (kernelNum A e).map f = kernelNum (A.map f) e := by
  have hadj : (pivot A e).adjugate.map f = ((pivot A e).map f).adjugate :=
    f.map_adjugate (pivot A e)
  have hdet : f (pivot A e).det = ((pivot A e).map f).det := f.map_det (pivot A e)
  apply ext_split e
  · change ((kernelNum A e).submatrix (e ∘ Sum.inl) id).map f = _
    have hneg (M : Matrix ρ φ R) : (-M).map f = -(M.map f) := by
      ext i j
      simp
    rw [kernelNum_pivot, kernelNum_pivot, pivot_map, free_map, hneg, Matrix.map_mul, hadj]
  · change ((kernelNum A e).submatrix (e ∘ Sum.inr) id).map f = _
    rw [kernelNum_free, kernelNum_free, pivot_map, ← hdet]
    ext i j
    simp [Matrix.one_apply, apply_ite f]

/-- The columns of `kernelMat` as a basis of the kernel, in the order of the free columns. -/
noncomputable def kernelBasis (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) (h : IsUnit (pivot A e).det) :
    Module.Basis φ R (LinearMap.ker A.mulVecLin) :=
  Module.Basis.ofEquivFun
    { toFun := fun v i => v.1 (e (Sum.inr i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨kernelMat A e *ᵥ w, by
        rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, mul_kernelMat A e h, zero_mulVec]⟩
      left_inv := fun v => by
        apply Subtype.ext
        have hv : A * replicateCol Unit v.1 = 0 := by
          ext i j
          exact congrFun (LinearMap.mem_ker.mp v.2) i
        ext i
        exact (congrFun (congrFun (eq_kernelMat_mul A e h hv) i) ()).symm
      right_inv := fun w => by
        have h1 := congrArg (· *ᵥ w) (kernelMat_free A e)
        simp only [one_mulVec] at h1
        exact h1 }

theorem kernelBasis_apply (A : Matrix ρ n R) (e : ρ ⊕ φ ≃ n) (h : IsUnit (pivot A e).det)
    (j : φ) : (kernelBasis A e h j : n → R) = fun i => kernelMat A e i j := by
  rw [kernelBasis, Module.Basis.coe_ofEquivFun]
  change kernelMat A e *ᵥ Pi.single j 1 = _
  rw [mulVec_single_one]
  rfl

/-! ### Left kernels -/

/-- The left kernel numerator of `A`, whose rows are split by `e` into pivot and free rows. -/
def leftKernelNum (A : Matrix n ρ R) (e : ρ ⊕ φ ≃ n) : Matrix φ n R := (kernelNum Aᵀ e)ᵀ

/-- The normalized left kernel frame of `A`. -/
noncomputable def leftKernelMat (A : Matrix n ρ R) (e : ρ ⊕ φ ≃ n) : Matrix φ n R :=
  (kernelMat Aᵀ e)ᵀ

theorem leftKernelNum_mul (A : Matrix n ρ R) (e : ρ ⊕ φ ≃ n) : leftKernelNum A e * A = 0 := by
  rw [← transpose_inj, transpose_mul, transpose_zero]
  exact mul_kernelNum Aᵀ e

theorem leftKernelMat_mul (A : Matrix n ρ R) (e : ρ ⊕ φ ≃ n) (h : IsUnit (pivot Aᵀ e).det) :
    leftKernelMat A e * A = 0 := by
  rw [← transpose_inj, transpose_mul, transpose_zero]
  exact mul_kernelMat Aᵀ e h

omit [Fintype n] [Fintype φ] in
theorem leftKernelMat_free (A : Matrix n ρ R) (e : ρ ⊕ φ ≃ n) :
    (leftKernelMat A e).submatrix id (e ∘ Sum.inr) = 1 := by
  rw [← transpose_inj, transpose_one]
  exact kernelMat_free Aᵀ e

theorem leftKernelNum_eq_smul (A : Matrix n ρ R) (e : ρ ⊕ φ ≃ n) {Z : Matrix φ n R}
    (hZ : Z * A = 0) (h1 : Z.submatrix id (e ∘ Sum.inr) = 1) :
    leftKernelNum A e = (pivot Aᵀ e).det • Z := by
  rw [← transpose_inj, transpose_smul]
  apply kernelNum_eq_smul Aᵀ e
  · rw [← transpose_mul, hZ, transpose_zero]
  · rw [← transpose_inj, transpose_one]
    exact h1

theorem eq_leftKernelMat (A : Matrix n ρ R) (e : ρ ⊕ φ ≃ n) (h : IsUnit (pivot Aᵀ e).det)
    {Z : Matrix φ n R} (hZ : Z * A = 0) (h1 : Z.submatrix id (e ∘ Sum.inr) = 1) :
    Z = leftKernelMat A e := by
  rw [← transpose_inj]
  apply eq_kernelMat Aᵀ e h
  · rw [← transpose_mul, hZ, transpose_zero]
  · rw [← transpose_inj, transpose_one]
    exact h1

omit [Fintype n] [Fintype φ] in
theorem leftKernelNum_map (f : R →+* R') (A : Matrix n ρ R) (e : ρ ⊕ φ ≃ n) :
    (leftKernelNum A e).map f = leftKernelNum (A.map f) e :=
  congrArg transpose (kernelNum_map f Aᵀ e)

/-- The rows of `leftKernelMat` as a basis of the left kernel. -/
noncomputable def leftKernelBasis (A : Matrix n ρ R) (e : ρ ⊕ φ ≃ n)
    (h : IsUnit (pivot Aᵀ e).det) : Module.Basis φ R (LinearMap.ker A.vecMulLinear) :=
  (kernelBasis Aᵀ e h).map (LinearEquiv.ofEq _ _ (by rw [mulVecLin_transpose]))

theorem leftKernelBasis_apply (A : Matrix n ρ R) (e : ρ ⊕ φ ≃ n)
    (h : IsUnit (pivot Aᵀ e).det) (j : φ) :
    (leftKernelBasis A e h j : n → R) = leftKernelMat A e j := by
  rw [leftKernelBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, kernelBasis_apply]
  rfl

/-! ### The integer numerator and normalized solutions in two rings -/

/-- The integer kernel numerator maps to the denominator times a normalized solution in any
commutative ring. Apply it to `ZMod p` and to a field of characteristic zero separately. -/
theorem intCast_kernelNum (K : Type*) [CommRing K] (A : Matrix ρ n ℤ) (e : ρ ⊕ φ ≃ n)
    {X : Matrix n φ K} (hX : A.map (Int.cast : ℤ → K) * X = 0)
    (h1 : X.submatrix (e ∘ Sum.inr) id = 1) :
    (kernelNum A e).map (Int.cast : ℤ → K) = ((pivot A e).det : K) • X := by
  have h := kernelNum_map (Int.castRingHom K) A e
  have hdet : ((pivot A e).det : K) = ((pivot A e).map (Int.cast : ℤ → K)).det :=
    (Int.castRingHom K).map_det (pivot A e)
  rw [hdet]
  exact h.trans (kernelNum_eq_smul _ e hX h1)

/-- The left kernel version of `intCast_kernelNum`. -/
theorem intCast_leftKernelNum (K : Type*) [CommRing K] (A : Matrix n ρ ℤ) (e : ρ ⊕ φ ≃ n)
    {Z : Matrix φ n K} (hZ : Z * A.map (Int.cast : ℤ → K) = 0)
    (h1 : Z.submatrix id (e ∘ Sum.inr) = 1) :
    (leftKernelNum A e).map (Int.cast : ℤ → K) = ((pivot Aᵀ e).det : K) • Z := by
  have h := leftKernelNum_map (Int.castRingHom K) A e
  have hdet : ((pivot Aᵀ e).det : K) = ((pivot Aᵀ e).map (Int.cast : ℤ → K)).det :=
    (Int.castRingHom K).map_det (pivot Aᵀ e)
  rw [hdet]
  exact h.trans (leftKernelNum_eq_smul _ e hZ h1)

end Kernel

/-! ### Values with a common integer scale -/

/-- The integers `N i` represent `a i` modulo `p` and `x i` in `K`, both with the same integer
factor `lam`, which is nonzero modulo `p`. The families `a` and `x` are not related otherwise. -/
structure CommonScale (p : ℕ) (K : Type*) [CommRing K] {X : Type*} (lam : ℤ) (N : X → ℤ)
    (a : X → ZMod p) (x : X → K) : Prop where
  scale_ne_zero : (lam : ZMod p) ≠ 0
  modular : ∀ i, (N i : ZMod p) = lam * a i
  generic : ∀ i, (N i : K) = lam * x i

namespace CommonScale

variable {p : ℕ} {K : Type*} [CommRing K] {X Y ι : Type*} {lam : ℤ} {N : X → ℤ}
  {a : X → ZMod p} {x : X → K}

/-- Selection of entries, with repetitions allowed. -/
theorem comp (h : CommonScale p K lam N a x) (g : Y → X) :
    CommonScale p K lam (N ∘ g) (a ∘ g) (x ∘ g) :=
  ⟨h.scale_ne_zero, fun i => h.modular (g i), fun i => h.generic (g i)⟩

/-- Integer linear combinations keep the scale. This gives the evaluations of a pencil. -/
theorem sum [Fintype ι] (h : CommonScale p K lam N a x) (w : Y → ι → ℤ) (g : Y → ι → X) :
    CommonScale p K lam (fun y => ∑ i, w y i * N (g y i))
      (fun y => ∑ i, (w y i : ZMod p) * a (g y i)) (fun y => ∑ i, (w y i : K) * x (g y i)) := by
  refine ⟨h.scale_ne_zero, fun y => ?_, fun y => ?_⟩
  · rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, h.modular]
    ring
  · rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, h.generic]
    ring

/-- Minors of order `r` have the common scale `lam ^ r`. For a determinant of minors apply this
twice. -/
theorem det [Fact p.Prime] [Fintype ι] [DecidableEq ι] (h : CommonScale p K lam N a x)
    (g : Y → ι → ι → X) :
    CommonScale p K (lam ^ Fintype.card ι) (fun y => (of fun i j => N (g y i j)).det)
      (fun y => (of fun i j => a (g y i j)).det) (fun y => (of fun i j => x (g y i j)).det) := by
  refine ⟨?_, fun y => ?_, fun y => ?_⟩
  · rw [Int.cast_pow]
    exact pow_ne_zero _ h.scale_ne_zero
  · rw [Int.cast_pow, ← det_smul]
    refine ((Int.castRingHom (ZMod p)).map_det _).trans (congrArg Matrix.det ?_)
    ext i j
    exact h.modular (g y i j)
  · rw [Int.cast_pow, ← det_smul]
    refine ((Int.castRingHom K).map_det _).trans (congrArg Matrix.det ?_)
    ext i j
    exact h.generic (g y i j)

/-- A value that is nonzero modulo `p` is nonzero in characteristic zero. -/
theorem ne_zero [Fact p.Prime] [CharZero K] (h : CommonScale p K lam N a x) {i : X}
    (hi : a i ≠ 0) : x i ≠ 0 := by
  intro hx
  have hN : (N i : K) = 0 := by rw [h.generic, hx, mul_zero]
  have hN' : (N i : ZMod p) = 0 := by rw [Int.cast_eq_zero.mp hN, Int.cast_zero]
  rw [h.modular] at hN'
  exact mul_ne_zero h.scale_ne_zero hi hN'

/-- Transfer of a minor. The hypothesis concerns the normalized residues, before the scale. -/
theorem det_ne_zero [Fact p.Prime] [CharZero K] [Fintype ι] [DecidableEq ι]
    (h : CommonScale p K lam N a x) (g : ι → ι → X)
    (hdet : (of fun i j => a (g i j)).det ≠ 0) : (of fun i j => x (g i j)).det ≠ 0 :=
  (h.det (Y := Unit) fun _ => g).ne_zero (i := ()) hdet

end CommonScale

/-! ### The bordered matrix `[J E]` -/

section Bordered

variable {R : Type*} [CommRing R] {c q r s : Type*}

/-- The matrix `[A C]` with columns indexed by `r` through `σ`. -/
def bordered (A : Matrix s q R) (C : Matrix s c R) (σ : r ≃ q ⊕ c) : Matrix s r R :=
  (fromCols A C).submatrix id σ

omit [CommRing R] in
theorem bordered_map {R' : Type*} (f : R → R') (A : Matrix s q R)
    (C : Matrix s c R) (σ : r ≃ q ⊕ c) :
    (bordered A C σ).map f = bordered (A.map f) (C.map f) σ := by
  ext i j
  simp only [bordered, Matrix.map_apply, submatrix_apply, id_eq]
  rcases σ j with k | k <;> rfl

/-- Equations for a bordered matrix are read blockwise. -/
theorem mul_bordered_eq_iff {t : Type*} [Fintype s] (X : Matrix t s R) (A : Matrix s q R)
    (C : Matrix s c R) (A' : Matrix t q R) (C' : Matrix t c R) (σ : r ≃ q ⊕ c) :
    X * bordered A C σ = bordered A' C' σ ↔ X * A = A' ∧ X * C = C' := by
  constructor
  · intro h
    constructor
    · ext i j
      simpa [bordered, Matrix.mul_apply] using congrFun (congrFun h i) (σ.symm (Sum.inl j))
    · ext i j
      simpa [bordered, Matrix.mul_apply] using congrFun (congrFun h i) (σ.symm (Sum.inr j))
  · rintro ⟨rfl, rfl⟩
    rw [bordered, bordered, ← mul_fromCols]
    rfl

/-- `H [J E] = [0 I]` says that `H` is a left kernel frame of `J` normalized by `H E = I`. -/
theorem mul_bordered_eq_unit_iff [Fintype s] [DecidableEq c] (H : Matrix c s R)
    (J : Matrix s q R) (E : Matrix s c R) (σ : r ≃ q ⊕ c) :
    H * bordered J E σ = bordered 0 1 σ ↔ H * J = 0 ∧ H * E = 1 :=
  mul_bordered_eq_iff H J E 0 1 σ

/-- `δH [J E] = -(H [δJ 0])` is the derivative of `H J = 0` and `H E = I`. -/
theorem mul_bordered_eq_deriv_iff [Fintype s] (H dH : Matrix c s R) (J dJ : Matrix s q R)
    (E : Matrix s c R) (σ : r ≃ q ⊕ c) :
    dH * bordered J E σ = -(H * bordered dJ 0 σ) ↔ dH * J = -(H * dJ) ∧ dH * E = 0 := by
  have h : -(H * bordered dJ (0 : Matrix s c R) σ) = bordered (-(H * dJ)) 0 σ := by
    rw [← Matrix.neg_mul, mul_bordered_eq_iff, Matrix.neg_mul, Matrix.mul_zero]
    exact ⟨rfl, rfl⟩
  rw [h, mul_bordered_eq_iff]

/-- If the border consists of the standard columns at the free rows, in this order, then the
bordered determinant is the pivot determinant of `Jᵀ`. -/
theorem det_bordered [Fintype s] [DecidableEq s] [Fintype q] [DecidableEq q] [Fintype c]
    [DecidableEq c] (J : Matrix s q R) (e : q ⊕ c ≃ s) :
    (bordered J ((1 : Matrix s s R).submatrix id (e ∘ Sum.inr)) e.symm).det =
      (pivot Jᵀ e).det := by
  rw [← det_submatrix_equiv_self e]
  have h : (bordered J ((1 : Matrix s s R).submatrix id (e ∘ Sum.inr)) e.symm).submatrix e e =
      fromBlocks (pivot Jᵀ e)ᵀ 0 (free Jᵀ e)ᵀ 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [bordered, pivot, free, Matrix.one_apply]
  rw [h, det_fromBlocks_zero₁₂, det_one, mul_one, det_transpose]

/-- With the same border the frame `H` is the normalized left kernel of `J`. -/
theorem eq_leftKernelMat_of_bordered [Fintype s] [DecidableEq s] [Fintype q] [DecidableEq q]
    [Fintype c] [DecidableEq c] {H : Matrix c s R} (J : Matrix s q R) (e : q ⊕ c ≃ s)
    (hs : IsUnit (bordered J ((1 : Matrix s s R).submatrix id (e ∘ Sum.inr)) e.symm).det)
    (hH : H * bordered J ((1 : Matrix s s R).submatrix id (e ∘ Sum.inr)) e.symm =
      bordered 0 1 e.symm) : H = leftKernelMat J e := by
  rw [det_bordered] at hs
  obtain ⟨h0, h1⟩ := (mul_bordered_eq_unit_iff H J _ e.symm).mp hH
  refine eq_leftKernelMat J e hs h0 ?_
  rw [← h1]
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

end Bordered

/-! ### Test (A): the scale `s² k` -/

section TestA

variable {R R' : Type*} [CommRing R] [CommRing R'] {c r y κ τ : Type*}
  [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c]

/-- The numerator `s R` of the block `R` of `H = B S⁻¹` in the columns `ι`. For the certificate
`B = [0 I]` and `ι` lists the rows of the first view. -/
def numR (S : Matrix r r R) (B : Matrix c r R) (ι : y → r) : Matrix c y R :=
  (B * S.adjugate).submatrix id ι

/-- The pivot determinant `k` of `s R`. -/
def scaleK (S : Matrix r r R) (B : Matrix c r R) (ι : y → r) (e : c ⊕ κ ≃ y) : R :=
  (pivot (numR S B ι) e).det

/-- The common scale `s² k` of test (A). -/
def scaleA (S : Matrix r r R) (B : Matrix c r R) (ι : y → r) (e : c ⊕ κ ≃ y) : R :=
  S.det ^ 2 * scaleK S B ι e

variable [Fintype y] [Fintype κ] [DecidableEq κ]

/-- The numerator of `δR K` in the direction `t`. The first factor is the numerator `s² δR`. It is
not the derivative of the numerator `s R`. -/
def numA (S : Matrix r r R) (B : Matrix c r R) (D : τ → Matrix r r R) (ι : y → r)
    (e : c ⊕ κ ≃ y) (t : τ) : Matrix c κ R :=
  (-(B * S.adjugate * D t) * S.adjugate).submatrix id ι * kernelNum (numR S B ι) e

/-- A normalized solution of the equations of test (A) over `R`: the frame `H`, its derivatives
`dH t` for the variations `D t` of `S`, and the normalized kernel `K` of the block of `H`. -/
structure SolutionA (S : Matrix r r R) (B : Matrix c r R) (D : τ → Matrix r r R) (ι : y → r)
    (e : c ⊕ κ ≃ y) where
  H : Matrix c r R
  H_mul : H * S = B
  dH : τ → Matrix c r R
  dH_mul : ∀ t, dH t * S = -(H * D t)
  K : Matrix y κ R
  mul_K : H.submatrix id ι * K = 0
  K_free : K.submatrix (e ∘ Sum.inr) id = 1

variable {S : Matrix r r R} {B : Matrix c r R} {D : τ → Matrix r r R} {ι : y → r}
  {e : c ⊕ κ ≃ y}

omit [Fintype c] [DecidableEq c] in
/-- `X S = Y` gives `Y adj(S) = det(S) X`. -/
theorem mul_adjugate_of_mul_eq {X Y : Matrix c r R} (h : X * S = Y) :
    Y * S.adjugate = S.det • X := by
  rw [← h, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]

namespace SolutionA

/-- The matrix `δR K` in the direction `t`. -/
def value (z : SolutionA S B D ι e) (t : τ) : Matrix c κ R := (z.dH t).submatrix id ι * z.K

omit [Fintype c] [DecidableEq c] [Fintype κ] in
theorem numR_eq (z : SolutionA S B D ι e) : numR S B ι = S.det • z.H.submatrix id ι := by
  rw [numR, mul_adjugate_of_mul_eq z.H_mul]
  rfl

/-- The numerator of the kernel of `s R` is `k K`. -/
theorem kernelNum_eq (z : SolutionA S B D ι e) :
    kernelNum (numR S B ι) e = scaleK S B ι e • z.K := by
  refine kernelNum_eq_smul _ e ?_ z.K_free
  rw [z.numR_eq, Matrix.smul_mul, z.mul_K, smul_zero]

omit [Fintype c] [DecidableEq c] [Fintype κ] in
/-- The numerator of the derivative is `s² δH`. -/
theorem deriv_eq (z : SolutionA S B D ι e) (t : τ) :
    -(B * S.adjugate * D t) * S.adjugate = S.det ^ 2 • z.dH t := by
  have h : -(B * S.adjugate * D t) = S.det • -(z.H * D t) := by
    rw [mul_adjugate_of_mul_eq z.H_mul, Matrix.smul_mul, smul_neg]
  rw [h, Matrix.smul_mul, mul_adjugate_of_mul_eq (z.dH_mul t), smul_smul, sq]

/-- All entries of `δR K`, in all directions, have the common scale `s² k`. -/
theorem numA_eq (z : SolutionA S B D ι e) (t : τ) :
    numA S B D ι e t = scaleA S B ι e • z.value t := by
  rw [numA, z.deriv_eq, z.kernelNum_eq]
  change (S.det ^ 2 • (z.dH t).submatrix id ι) * (scaleK S B ι e • z.K) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

omit [Fintype κ] in
/-- The pivot determinant of `s R` is `s ^ c` times that of `R`. -/
theorem scaleK_eq (z : SolutionA S B D ι e) :
    scaleK S B ι e = S.det ^ Fintype.card c * (pivot (z.H.submatrix id ι) e).det := by
  rw [scaleK, z.numR_eq, pivot_smul, det_smul]

omit [Fintype c] [DecidableEq c] [Fintype κ] in
/-- Reduction for the certificates. If `S X` is the extension by zero of selected columns of `K`,
then these columns of `δR K` are `-H (δS) X`. The matrix `δH` need not be computed. -/
theorem value_submatrix_eq {l : Type*} (z : SolutionA S B D ι e) (t : τ) (g : l → κ)
    {X : Matrix r l R}
    (hX : S * X = (1 : Matrix r r R).submatrix id ι * z.K.submatrix id g) :
    (z.value t).submatrix id g = -(z.H * D t * X) := by
  have h1 : (z.dH t).submatrix id ι = z.dH t * (1 : Matrix r r R).submatrix id ι := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  change (z.dH t).submatrix id ι * z.K.submatrix id g = _
  rw [h1, Matrix.mul_assoc, ← hX, ← Matrix.mul_assoc, z.dH_mul, Matrix.neg_mul]

/-- The solution given by inverse matrices. -/
noncomputable def ofIsUnit (S : Matrix r r R) (B : Matrix c r R) (D : τ → Matrix r r R)
    (ι : y → r) (e : c ⊕ κ ≃ y) (hs : IsUnit S.det)
    (hk : IsUnit (pivot ((B * S⁻¹).submatrix id ι) e).det) : SolutionA S B D ι e where
  H := B * S⁻¹
  H_mul := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hs, Matrix.mul_one]
  dH t := -(B * S⁻¹ * D t) * S⁻¹
  dH_mul t := by rw [Matrix.mul_assoc _ S⁻¹ S, nonsing_inv_mul _ hs, Matrix.mul_one]
  K := kernelMat ((B * S⁻¹).submatrix id ι) e
  mul_K := mul_kernelMat _ e hk
  K_free := kernelMat_free _ e

end SolutionA

omit [Fintype c] [DecidableEq c] [Fintype y] in
theorem numR_map (f : R →+* R') (S : Matrix r r R) (B : Matrix c r R) (ι : y → r) :
    (numR S B ι).map f = numR (S.map f) (B.map f) ι := by
  have hadj : S.adjugate.map f = (S.map f).adjugate := f.map_adjugate S
  rw [numR, numR, ← hadj, ← Matrix.map_mul]
  rfl

omit [Fintype y] [Fintype κ] [DecidableEq κ] in
theorem scaleA_map (f : R →+* R') (S : Matrix r r R) (B : Matrix c r R) (ι : y → r)
    (e : c ⊕ κ ≃ y) : f (scaleA S B ι e) = scaleA (S.map f) (B.map f) ι e := by
  have hadj : S.adjugate.map f = (S.map f).adjugate := f.map_adjugate S
  have hs : f S.det = (S.map f).det := f.map_det S
  have hR : (numR S B ι).map f = numR (S.map f) (B.map f) ι := by
    rw [numR, numR, ← hadj, ← Matrix.map_mul]
    rfl
  have hk : f (scaleK S B ι e) = scaleK (S.map f) (B.map f) ι e := by
    rw [scaleK, scaleK, ← hR, pivot_map]
    exact f.map_det _
  rw [scaleA, scaleA, map_mul, map_pow, hs, hk]

omit [Fintype κ] in
theorem numA_map (f : R →+* R') (S : Matrix r r R) (B : Matrix c r R) (D : τ → Matrix r r R)
    (ι : y → r) (e : c ⊕ κ ≃ y) (t : τ) :
    (numA S B D ι e t).map f =
      numA (S.map f) (B.map f) (fun t => (D t).map f) ι e t := by
  have hadj : S.adjugate.map f = (S.map f).adjugate := f.map_adjugate S
  have hd : (-(B * S.adjugate * D t) * S.adjugate).map f =
      -(B.map f * (S.map f).adjugate * (D t).map f) * (S.map f).adjugate := by
    have hneg (M : Matrix c r R) : (-M).map f = -(M.map f) := by
      ext i j
      simp
    rw [Matrix.map_mul, hneg, Matrix.map_mul, Matrix.map_mul, hadj]
  rw [numA, numA, Matrix.map_mul, kernelNum_map, numR_map, ← hd]
  rfl

/-- Transfer for test (A). The two solutions are independent of each other. The hypotheses on the
denominators are checked modulo `p` only, on `S` and on the block `R` of the modular frame. -/
theorem commonScaleA {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] {S : Matrix r r ℤ}
    {B : Matrix c r ℤ} {D : τ → Matrix r r ℤ} {ι : y → r} {e : c ⊕ κ ≃ y}
    (z : SolutionA (S.map (Int.cast : ℤ → ZMod p)) (B.map Int.cast)
      (fun t => (D t).map Int.cast) ι e)
    (w : SolutionA (S.map (Int.cast : ℤ → K)) (B.map Int.cast)
      (fun t => (D t).map Int.cast) ι e)
    (hs : (S.map (Int.cast : ℤ → ZMod p)).det ≠ 0)
    (hR : (pivot (z.H.submatrix id ι) e).det ≠ 0) :
    CommonScale p K (scaleA S B ι e) (fun x : τ × c × κ => numA S B D ι e x.1 x.2.1 x.2.2)
      (fun x => z.value x.1 x.2.1 x.2.2) (fun x => w.value x.1 x.2.1 x.2.2) := by
  have hp : ((scaleA S B ι e : ℤ) : ZMod p) =
      scaleA (S.map (Int.cast : ℤ → ZMod p)) (B.map Int.cast) ι e :=
    scaleA_map (Int.castRingHom (ZMod p)) S B ι e
  have hK : ((scaleA S B ι e : ℤ) : K) =
      scaleA (S.map (Int.cast : ℤ → K)) (B.map Int.cast) ι e :=
    scaleA_map (Int.castRingHom K) S B ι e
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · rw [hp, scaleA, z.scaleK_eq]
    exact mul_ne_zero (pow_ne_zero _ hs) (mul_ne_zero (pow_ne_zero _ hs) hR)
  · rw [hp]
    exact congrFun (congrFun
      ((numA_map (Int.castRingHom (ZMod p)) S B D ι e x.1).trans (z.numA_eq x.1)) x.2.1) x.2.2
  · rw [hK]
    exact congrFun (congrFun
      ((numA_map (Int.castRingHom K) S B D ι e x.1).trans (w.numA_eq x.1)) x.2.1) x.2.2

/-- The same modular checks give a solution in characteristic zero. -/
theorem nonempty_solutionA {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [CharZero K]
    {S : Matrix r r ℤ} {B : Matrix c r ℤ} {D : τ → Matrix r r ℤ} {ι : y → r} {e : c ⊕ κ ≃ y}
    (z : SolutionA (S.map (Int.cast : ℤ → ZMod p)) (B.map Int.cast)
      (fun t => (D t).map Int.cast) ι e)
    (hs : (S.map (Int.cast : ℤ → ZMod p)).det ≠ 0)
    (hR : (pivot (z.H.submatrix id ι) e).det ≠ 0) :
    Nonempty (SolutionA (S.map (Int.cast : ℤ → K)) (B.map Int.cast)
      (fun t => (D t).map Int.cast) ι e) := by
  have hsK : IsUnit (S.map (Int.cast : ℤ → K)).det :=
    (Modular.det_map_ne_zero_of_zmod p K hs).isUnit
  have hkp : ((pivot (numR S B ι) e).map (Int.cast : ℤ → ZMod p)).det ≠ 0 := by
    have h := congrArg (fun M => (pivot M e).det) (numR_map (Int.castRingHom (ZMod p)) S B ι)
    have h' : ((pivot (numR S B ι) e).map (Int.cast : ℤ → ZMod p)).det =
      scaleK (S.map (Int.cast : ℤ → ZMod p)) (B.map Int.cast) ι e := h
    rw [h', z.scaleK_eq]
    exact mul_ne_zero (pow_ne_zero _ hs) hR
  have hkK := Modular.det_map_ne_zero_of_zmod p K hkp
  have hnum : numR (S.map (Int.cast : ℤ → K)) (B.map Int.cast) ι =
      (S.map (Int.cast : ℤ → K)).det •
        (B.map (Int.cast : ℤ → K) * (S.map (Int.cast : ℤ → K))⁻¹).submatrix id ι := by
    rw [numR, mul_adjugate_of_mul_eq
      (X := B.map (Int.cast : ℤ → K) * (S.map (Int.cast : ℤ → K))⁻¹)]
    · rfl
    · rw [Matrix.mul_assoc, nonsing_inv_mul _ hsK, Matrix.mul_one]
  refine ⟨SolutionA.ofIsUnit _ _ _ ι e hsK (IsUnit.mk0 _ fun h0 => hkK ?_)⟩
  have h := congrArg (fun M => (pivot M e).det) (numR_map (Int.castRingHom K) S B ι)
  have h' : ((pivot (numR S B ι) e).map (Int.cast : ℤ → K)).det =
    (pivot (numR (S.map (Int.cast : ℤ → K)) (B.map Int.cast) ι) e).det := h
  rw [h', hnum, pivot_smul, det_smul, h0, mul_zero]

end TestA

/-! ### Test (B): the scale `z f u` -/

section TestB

variable {R R' : Type*} [CommRing R] [CommRing R'] {b d m n q y : Type*} [Fintype n]

/-- The derivative in the direction of column `j` of `V`, for a derivative that is linear with
values `dX k` on the coordinate directions. -/
def along (V : Matrix n d R) (dX : n → Matrix y q R) (j : d) : Matrix y q R :=
  ∑ k, V k j • dX k

theorem along_smul (a : R) (V : Matrix n d R) (dX : n → Matrix y q R) (j : d) :
    along (a • V) dX j = a • along V dX j := by
  simp only [along, Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul]

theorem along_map (f : R →+* R') (V : Matrix n d R) (dX : n → Matrix y q R) (j : d) :
    (along V dX j).map f = along (V.map f) (fun k => (dX k).map f) j := by
  ext i i'
  simp [along, Matrix.sum_apply]

variable [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d] [Fintype q] [DecidableEq q]
  [Fintype b] [DecidableEq b] [Fintype y] [DecidableEq y]

/-- The common scale `z f u` of test (B). -/
def scaleB (F : Matrix m n R) (eF : m ⊕ d ≃ n) (T : Matrix y q R) (eT : q ⊕ b ≃ y)
    (U : Matrix y y R) : R :=
  (pivot Tᵀ eT).det * (pivot F eF).det * U.det

/-- The numerator `Z* (δU adj(U₁) T - u δT)` in the direction of column `j` of `V*`. -/
def numB (F : Matrix m n R) (eF : m ⊕ d ≃ n) (T : Matrix y q R) (eT : q ⊕ b ≃ y)
    (U : Matrix y y R) (dT : n → Matrix y q R) (dU : n → Matrix y y R) (j : d) : Matrix b q R :=
  leftKernelNum T eT *
    (along (kernelNum F eF) dU j * (U.adjugate * T) - U.det • along (kernelNum F eF) dT j)

/-- A normalized solution of the equations of test (B) over `R`: the kernel `V` of `F`, the left
kernel frame `Z` of `T`, and `Y` with `U₁ Y = T`. -/
structure SolutionB (F : Matrix m n R) (eF : m ⊕ d ≃ n) (T : Matrix y q R) (eT : q ⊕ b ≃ y)
    (U : Matrix y y R) where
  V : Matrix n d R
  mul_V : F * V = 0
  V_free : V.submatrix (eF ∘ Sum.inr) id = 1
  Z : Matrix b y R
  Z_mul : Z * T = 0
  Z_free : Z.submatrix id (eT ∘ Sum.inr) = 1
  Y : Matrix y q R
  mul_Y : U * Y = T

variable {F : Matrix m n R} {eF : m ⊕ d ≃ n} {T : Matrix y q R} {eT : q ⊕ b ≃ y}
  {U : Matrix y y R}

namespace SolutionB

/-- The matrix `Z (δU U₁⁻¹ T - δT)` of (eq:pencil) in the direction of column `j` of `V`. -/
def value (z : SolutionB F eF T eT U) (dT : n → Matrix y q R) (dU : n → Matrix y y R) (j : d) :
    Matrix b q R :=
  z.Z * (along z.V dU j * z.Y - along z.V dT j)

/-- All entries in all kernel directions have the common scale `z f u`. -/
theorem numB_eq (z : SolutionB F eF T eT U) (dT : n → Matrix y q R) (dU : n → Matrix y y R)
    (j : d) : numB F eF T eT U dT dU j = scaleB F eF T eT U • z.value dT dU j := by
  have hY : U.adjugate * T = U.det • z.Y := by
    have h := congrArg (U.adjugate * ·) z.mul_Y
    simp only [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h
    exact h.symm
  rw [numB, hY, leftKernelNum_eq_smul T eT z.Z_mul z.Z_free,
    kernelNum_eq_smul F eF z.mul_V z.V_free, along_smul, along_smul, value, scaleB]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, smul_sub, smul_smul]
  congr 2 <;> ring

/-- The solution given by inverse matrices. -/
noncomputable def ofIsUnit (F : Matrix m n R) (eF : m ⊕ d ≃ n) (T : Matrix y q R)
    (eT : q ⊕ b ≃ y) (U : Matrix y y R) (hF : IsUnit (pivot F eF).det)
    (hT : IsUnit (pivot Tᵀ eT).det) (hU : IsUnit U.det) : SolutionB F eF T eT U where
  V := kernelMat F eF
  mul_V := mul_kernelMat F eF hF
  V_free := kernelMat_free F eF
  Z := leftKernelMat T eT
  Z_mul := leftKernelMat_mul T eT hT
  Z_free := leftKernelMat_free T eT
  Y := U⁻¹ * T
  mul_Y := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hU, Matrix.one_mul]

end SolutionB

omit [Fintype n] [Fintype d] [DecidableEq d] [Fintype b] [DecidableEq b] in
theorem scaleB_map (f : R →+* R') (F : Matrix m n R) (eF : m ⊕ d ≃ n) (T : Matrix y q R)
    (eT : q ⊕ b ≃ y) (U : Matrix y y R) :
    f (scaleB F eF T eT U) = scaleB (F.map f) eF (T.map f) eT (U.map f) := by
  have hT : f (pivot Tᵀ eT).det = (pivot (T.map f)ᵀ eT).det := f.map_det _
  have hF : f (pivot F eF).det = (pivot (F.map f) eF).det := f.map_det _
  have hU : f U.det = (U.map f).det := f.map_det _
  rw [scaleB, scaleB, map_mul, map_mul, hT, hF, hU]

omit [Fintype d] [Fintype b] in
theorem numB_map (f : R →+* R') (F : Matrix m n R) (eF : m ⊕ d ≃ n) (T : Matrix y q R)
    (eT : q ⊕ b ≃ y) (U : Matrix y y R) (dT : n → Matrix y q R) (dU : n → Matrix y y R)
    (j : d) :
    (numB F eF T eT U dT dU j).map f = numB (F.map f) eF (T.map f) eT (U.map f)
      (fun k => (dT k).map f) (fun k => (dU k).map f) j := by
  have hadj : U.adjugate.map f = (U.map f).adjugate := f.map_adjugate U
  have hU : f U.det = (U.map f).det := f.map_det U
  have hsub (M N : Matrix y q R) (a : R) : (M - a • N).map f = M.map f - f a • N.map f := by
    ext i i'
    simp
  rw [numB, numB, Matrix.map_mul, leftKernelNum_map, hsub, Matrix.map_mul, Matrix.map_mul,
    along_map, along_map, kernelNum_map, hadj, hU]

/-- Transfer for test (B). The three denominators are checked modulo `p` separately. -/
theorem commonScaleB {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] {F : Matrix m n ℤ}
    {eF : m ⊕ d ≃ n} {T : Matrix y q ℤ} {eT : q ⊕ b ≃ y} {U : Matrix y y ℤ}
    (dT : n → Matrix y q ℤ) (dU : n → Matrix y y ℤ)
    (z : SolutionB (F.map (Int.cast : ℤ → ZMod p)) eF (T.map Int.cast) eT (U.map Int.cast))
    (w : SolutionB (F.map (Int.cast : ℤ → K)) eF (T.map Int.cast) eT (U.map Int.cast))
    (hF : ((pivot F eF).map (Int.cast : ℤ → ZMod p)).det ≠ 0)
    (hT : ((pivot Tᵀ eT).map (Int.cast : ℤ → ZMod p)).det ≠ 0)
    (hU : (U.map (Int.cast : ℤ → ZMod p)).det ≠ 0) :
    CommonScale p K (scaleB F eF T eT U)
      (fun x : d × b × q => numB F eF T eT U dT dU x.1 x.2.1 x.2.2)
      (fun x => z.value (fun k => (dT k).map Int.cast) (fun k => (dU k).map Int.cast)
        x.1 x.2.1 x.2.2)
      (fun x => w.value (fun k => (dT k).map Int.cast) (fun k => (dU k).map Int.cast)
        x.1 x.2.1 x.2.2) := by
  have hp : ((scaleB F eF T eT U : ℤ) : ZMod p) =
      scaleB (F.map (Int.cast : ℤ → ZMod p)) eF (T.map Int.cast) eT (U.map Int.cast) :=
    scaleB_map (Int.castRingHom (ZMod p)) F eF T eT U
  have hK : ((scaleB F eF T eT U : ℤ) : K) =
      scaleB (F.map (Int.cast : ℤ → K)) eF (T.map Int.cast) eT (U.map Int.cast) :=
    scaleB_map (Int.castRingHom K) F eF T eT U
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · rw [hp]
    exact mul_ne_zero (mul_ne_zero hT hF) hU
  · rw [hp]
    exact congrFun (congrFun ((numB_map (Int.castRingHom (ZMod p)) F eF T eT U dT dU x.1).trans
      (z.numB_eq _ _ x.1)) x.2.1) x.2.2
  · rw [hK]
    exact congrFun (congrFun ((numB_map (Int.castRingHom K) F eF T eT U dT dU x.1).trans
      (w.numB_eq _ _ x.1)) x.2.1) x.2.2

/-- The same modular checks give a solution in characteristic zero. -/
theorem nonempty_solutionB (p : ℕ) (K : Type*) [Field K] [CharZero K]
    {F : Matrix m n ℤ} {eF : m ⊕ d ≃ n} {T : Matrix y q ℤ} {eT : q ⊕ b ≃ y} {U : Matrix y y ℤ}
    (hF : ((pivot F eF).map (Int.cast : ℤ → ZMod p)).det ≠ 0)
    (hT : ((pivot Tᵀ eT).map (Int.cast : ℤ → ZMod p)).det ≠ 0)
    (hU : (U.map (Int.cast : ℤ → ZMod p)).det ≠ 0) :
    Nonempty (SolutionB (F.map (Int.cast : ℤ → K)) eF (T.map Int.cast) eT (U.map Int.cast)) :=
  ⟨SolutionB.ofIsUnit _ eF _ eT _ (Modular.det_map_ne_zero_of_zmod p K hF).isUnit
    (Modular.det_map_ne_zero_of_zmod p K hT).isUnit
    (Modular.det_map_ne_zero_of_zmod p K hU).isUnit⟩

end TestB

/-! ### Order of the free columns on a small matrix -/

section Example

/-- Pivot column 1, free columns 0 and 2 in this order. -/
private def sampleSplit : Fin 1 ⊕ Fin 2 ≃ Fin 3 where
  toFun := Sum.elim ![1] ![0, 2]
  invFun := ![Sum.inr 0, Sum.inl 0, Sum.inr 1]
  left_inv := by decide
  right_inv := by decide

example : kernelNum !![(6 : ℤ), 2, 5] sampleSplit = !![2, 0; -6, -5; 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kernelNum, pivot, free, sampleSplit, Matrix.ofNat_apply]

end Example

end KernelScale

end Unlabeled
