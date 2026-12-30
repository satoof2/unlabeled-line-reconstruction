module

public import Unlabeled.Model
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The incidence matrix of the imaging equations (§§4–5, equation (5))

Everything is over a commutative ring, so that the same definitions serve the integer inputs, their
residues and the real or complex points. A line is given by two vectors `x 0, x 1`, a camera by a
`3 × 4` matrix.

* `lineVec C x` is `h = C x₀ × C x₁`, equal to `imageVec` over a field.
* `incidence h C x dC dx` is the matrix `J` of the functionals `hᵀ (δC) u + hᵀ C (δu)`. Rows are
  indexed by view, line and basis vector. The camera columns come first, a separate block for each
  view, and the world columns last. The representatives `h` are a separate argument.
* `cameraBlock` is the part `T` of one view with the lines fixed, `worldBlock` the part with the
  camera fixed.
* `imageBlock`, `imageMatrix` are the image part `U`. Its rows are the entries of `C x₀, C x₁` other
  than the coordinate `r` held fixed. The determinant of each block is `± h r` (`det_imageBlock`).

The variables enter through their directions `dC j g = ∂Cⱼ/∂g` and `dx k = ∂x/∂k`. For the raw
entries take `rawCamera, rawWorld`, for the normalized free variables of the seven and eight line
certificates take `normCameraDir, normWorldDir`. Any choice is a product with the raw matrix
(`incidence_eq_mul_variation`). All matrices commute with ring homomorphisms.

No statement here concerns derivatives of maps, and no numerical input is checked.
-/

@[expose] public section

open scoped Matrix

namespace Unlabeled

/-- Rows of the incidence matrix, indexed by view, line and basis vector. -/
abbrev IncRow (ι ν : Type*) := ι × ν × Fin 2

/-- Columns of the incidence matrix. The camera variables `γ` of every view precede the world
variables `κ`. -/
abbrev IncCol (ι γ κ : Type*) := (ι × γ) ⊕ κ

variable {R S : Type*} [CommRing R] [CommRing S] {ι ι' ν γ κ : Type*}

/-! ### Image coordinates -/

/-- The coordinates `h = C x₀ × C x₁` of the image of the line with basis `x`. -/
def lineVec (C : Matrix (Fin 3) (Fin 4) R) (x : Fin 2 → Fin 4 → R) : Fin 3 → R :=
  (C *ᵥ x 0) ⨯₃ (C *ᵥ x 1)

theorem lineVec_eq_imageVec {F : Type*} [Field F] (C : Matrix (Fin 3) (Fin 4) F)
    (x : Fin 2 → Fin 4 → F) : lineVec C x = imageVec C (x 0) (x 1) := rfl

/-- The incidence relations `hᵀ C xₛ = 0`. -/
theorem lineVec_dotProduct (C : Matrix (Fin 3) (Fin 4) R) (x : Fin 2 → Fin 4 → R) (s : Fin 2) :
    lineVec C x ⬝ᵥ (C *ᵥ x s) = 0 := by
  rw [dotProduct_comm]
  fin_cases s
  · exact dot_self_cross _ _
  · exact dot_cross_self _ _

theorem map_lineVec (f : R →+* S) (C : Matrix (Fin 3) (Fin 4) R) (x : Fin 2 → Fin 4 → R)
    (a : Fin 3) : f (lineVec C x a) = lineVec (C.map f) (fun s b => f (x s b)) a := by
  have h : ∀ s a, (C.map f *ᵥ fun b => f (x s b)) a = f ((C *ᵥ x s) a) :=
    fun s a => (RingHom.map_mulVec f C (x s) a).symm
  fin_cases a <;> simp [lineVec, cross_apply, h]

/-! ### The blocks of one view -/

/-- The camera part `T` of one view, with the lines fixed. The entry in row `(i, s)` and column `g`
is `hᵢᵀ (∂C/∂g) xᵢₛ`. -/
def cameraBlock (h : ν → Fin 3 → R) (x : ν → Fin 2 → Fin 4 → R)
    (dC : γ → Matrix (Fin 3) (Fin 4) R) : Matrix (ν × Fin 2) γ R :=
  Matrix.of fun p g => h p.1 ⬝ᵥ (dC g *ᵥ x p.1 p.2)

/-- The world part of one view, with the camera fixed. The entry in row `(i, s)` and column `k` is
`hᵢᵀ C (∂xᵢₛ/∂k)`. -/
def worldBlock (h : ν → Fin 3 → R) (C : Matrix (Fin 3) (Fin 4) R)
    (dx : κ → ν → Fin 2 → Fin 4 → R) : Matrix (ν × Fin 2) κ R :=
  Matrix.of fun p k => h p.1 ⬝ᵥ (C *ᵥ dx k p.1 p.2)

/-- The image part `U` of one view. The coordinate `r i` of the representative `hᵢ` is held fixed
and the columns of line `i` are the other two coordinates in increasing order. -/
def imageBlock [DecidableEq ν] (r : ν → Fin 3) (C : Matrix (Fin 3) (Fin 4) R)
    (x : ν → Fin 2 → Fin 4 → R) : Matrix (ν × Fin 2) (ν × Fin 2) R :=
  Matrix.of fun p q => if p.1 = q.1 then (C *ᵥ x p.1 p.2) ((r p.1).succAbove q.2) else 0

theorem cameraBlock_apply (h : ν → Fin 3 → R) (x : ν → Fin 2 → Fin 4 → R)
    (dC : γ → Matrix (Fin 3) (Fin 4) R) (i : ν) (s : Fin 2) (g : γ) :
    cameraBlock h x dC (i, s) g = ∑ a, ∑ b, h i a * x i s b * dC g a b := by
  simp only [cameraBlock, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem worldBlock_apply (h : ν → Fin 3 → R) (C : Matrix (Fin 3) (Fin 4) R)
    (dx : κ → ν → Fin 2 → Fin 4 → R) (i : ν) (s : Fin 2) (k : κ) :
    worldBlock h C dx (i, s) k = ∑ b, (∑ a, C a b * h i a) * dx k i s b := by
  simp only [worldBlock, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

theorem imageBlock_apply [DecidableEq ν] (r : ν → Fin 3) (C : Matrix (Fin 3) (Fin 4) R)
    (x : ν → Fin 2 → Fin 4 → R) (i i' : ν) (s t : Fin 2) :
    imageBlock r C x (i, s) (i', t) =
      if i = i' then (C *ᵥ x i s) ((r i).succAbove t) else 0 := rfl

/-! ### The whole matrix -/

/-- The incidence matrix `J` for representatives `h` of the images, cameras `C`, lines `x` and
directions `dC, dx` of the variables. -/
def incidence [DecidableEq ι] (h : ι → ν → Fin 3 → R) (C : ι → Matrix (Fin 3) (Fin 4) R)
    (x : ν → Fin 2 → Fin 4 → R) (dC : ι → γ → Matrix (Fin 3) (Fin 4) R)
    (dx : κ → ν → Fin 2 → Fin 4 → R) : Matrix (IncRow ι ν) (IncCol ι γ κ) R :=
  Matrix.of fun p => Sum.elim
    (fun q => if p.1 = q.1 then cameraBlock (h p.1) x (dC p.1) p.2 q.2 else 0)
    (fun k => worldBlock (h p.1) (C p.1) dx p.2 k)

/-- The image part `U` for all views. -/
def imageMatrix [DecidableEq ι] [DecidableEq ν] (r : ι → ν → Fin 3)
    (C : ι → Matrix (Fin 3) (Fin 4) R) (x : ν → Fin 2 → Fin 4 → R) :
    Matrix (IncRow ι ν) (IncRow ι ν) R :=
  Matrix.of fun p q => if p.1 = q.1 then imageBlock (r p.1) (C p.1) x p.2 q.2 else 0

section Entries

variable [DecidableEq ι] (h : ι → ν → Fin 3 → R) (C : ι → Matrix (Fin 3) (Fin 4) R)
  (x : ν → Fin 2 → Fin 4 → R) (dC : ι → γ → Matrix (Fin 3) (Fin 4) R)
  (dx : κ → ν → Fin 2 → Fin 4 → R)

theorem incidence_camera (j j' : ι) (p : ν × Fin 2) (g : γ) :
    incidence h C x dC dx (j, p) (.inl (j', g)) =
      if j = j' then cameraBlock (h j) x (dC j) p g else 0 := rfl

theorem incidence_camera_self (j : ι) (p : ν × Fin 2) (g : γ) :
    incidence h C x dC dx (j, p) (.inl (j, g)) = cameraBlock (h j) x (dC j) p g := by
  rw [incidence_camera, ite_eq_left rfl]

theorem incidence_camera_of_ne {j j' : ι} (hj : j ≠ j') (p : ν × Fin 2) (g : γ) :
    incidence h C x dC dx (j, p) (.inl (j', g)) = 0 := by
  rw [incidence_camera, ite_eq_right hj]

theorem incidence_world (j : ι) (p : ν × Fin 2) (k : κ) :
    incidence h C x dC dx (j, p) (.inr k) = worldBlock (h j) (C j) dx p k := rfl

/-- The block of view `j` in its own camera columns is `T`. -/
theorem incidence_submatrix_camera (j : ι) :
    (incidence h C x dC dx).submatrix (Prod.mk j) (fun g => .inl (j, g)) =
      cameraBlock (h j) x (dC j) := by
  ext p g
  exact incidence_camera_self h C x dC dx j p g

/-- Selecting views selects the corresponding rows and camera columns. In particular the matrix of
the first views is a submatrix of the matrix of all views. -/
theorem incidence_select [DecidableEq ι'] (e : ι' ↪ ι) :
    incidence (h ∘ e) (C ∘ e) x (dC ∘ e) dx =
      (incidence h C x dC dx).submatrix (Prod.map e id) (Sum.map (Prod.map e id) id) := by
  ext ⟨j, p⟩ (⟨j', g⟩ | k)
  · simp [incidence_camera, e.injective.eq_iff]
  · rfl

/-- Equation (5). A variation `v` of the variables is sent to `hᵀ (δC) xᵢₛ + hᵀ C (δxᵢₛ)`, where
`δC` and `δx` are the variations of the camera and of the lines given by `v`. -/
theorem incidence_mulVec [Fintype ι] [Fintype γ] [Fintype κ] (v : IncCol ι γ κ → R) (j : ι) (i : ν)
    (s : Fin 2) :
    (incidence h C x dC dx *ᵥ v) (j, i, s) =
      h j i ⬝ᵥ ((∑ g, v (.inl (j, g)) • dC j g) *ᵥ x i s) +
        h j i ⬝ᵥ (C j *ᵥ ∑ k, v (.inr k) • dx k i s) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single j (fun j' _ hj => by simp [incidence_camera_of_ne _ _ _ _ _ hj.symm])
      (by simp), Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [incidence_camera_self, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
    rfl
  · rw [Matrix.mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [incidence_world, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
    rfl

end Entries

/-! ### Raw variables and linear change of variables -/

/-- The directions of the twelve entries of a camera. -/
def rawCamera (q : Fin 3 × Fin 4) : Matrix (Fin 3) (Fin 4) R :=
  Matrix.of fun a b => if (a, b) = q then 1 else 0

/-- The directions of the entries of the basis vectors. -/
def rawWorld [DecidableEq ν] (q : ν × Fin 2 × Fin 4) (i : ν) (s : Fin 2) (b : Fin 4) : R :=
  if (i, s, b) = q then 1 else 0

theorem cameraBlock_raw (h : ν → Fin 3 → R) (x : ν → Fin 2 → Fin 4 → R) (i : ν) (s : Fin 2)
    (a : Fin 3) (b : Fin 4) : cameraBlock h x rawCamera (i, s) (a, b) = h i a * x i s b := by
  simp [cameraBlock_apply, rawCamera, ite_and]

theorem worldBlock_raw [DecidableEq ν] (h : ν → Fin 3 → R) (C : Matrix (Fin 3) (Fin 4) R)
    (i i' : ν) (s s' : Fin 2) (b : Fin 4) :
    worldBlock h C rawWorld (i, s) (i', s', b) =
      if i = i' ∧ s = s' then ∑ a, C a b * h i a else 0 := by
  by_cases hi : i = i' <;> by_cases hs : s = s' <;>
    simp [worldBlock_apply, rawWorld, hi, hs]

/-- The raw entries of the variations of a camera, one column for each variable. -/
def cameraVariation (dC : γ → Matrix (Fin 3) (Fin 4) R) : Matrix (Fin 3 × Fin 4) γ R :=
  Matrix.of fun q g => dC g q.1 q.2

/-- The raw entries of the variations of the lines, one column for each variable. -/
def worldVariation (dx : κ → ν → Fin 2 → Fin 4 → R) : Matrix (ν × Fin 2 × Fin 4) κ R :=
  Matrix.of fun q k => dx k q.1 q.2.1 q.2.2

/-- The change from the variables `γ, κ` to the raw entries for all views. -/
def variation [DecidableEq ι] (dC : ι → γ → Matrix (Fin 3) (Fin 4) R)
    (dx : κ → ν → Fin 2 → Fin 4 → R) :
    Matrix (IncCol ι (Fin 3 × Fin 4) (ν × Fin 2 × Fin 4)) (IncCol ι γ κ) R :=
  Matrix.fromBlocks
    (Matrix.of fun p q => if p.1 = q.1 then cameraVariation (dC p.1) p.2 q.2 else 0) 0 0
    (worldVariation dx)

theorem cameraBlock_eq_mul (h : ν → Fin 3 → R) (x : ν → Fin 2 → Fin 4 → R)
    (dC : γ → Matrix (Fin 3) (Fin 4) R) :
    cameraBlock h x dC = cameraBlock h x rawCamera * cameraVariation dC := by
  ext ⟨i, s⟩ g
  rw [cameraBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [cameraBlock_raw, cameraVariation, Matrix.of_apply]

theorem worldBlock_eq_mul [Fintype ν] [DecidableEq ν] (h : ν → Fin 3 → R)
    (C : Matrix (Fin 3) (Fin 4) R) (dx : κ → ν → Fin 2 → Fin 4 → R) :
    worldBlock h C dx = worldBlock h C rawWorld * worldVariation dx := by
  ext ⟨i, s⟩ k
  rw [worldBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, worldBlock_raw, worldVariation, Matrix.of_apply]
  rw [Finset.sum_eq_single i (fun i' _ hi => by simp [hi.symm]) (by simp),
    Finset.sum_eq_single s (fun s' _ hs => by simp [hs.symm]) (by simp)]
  simp

/-- The matrix in any variables is the raw matrix times the linear change of variables. -/
theorem incidence_eq_mul_variation [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    (h : ι → ν → Fin 3 → R) (C : ι → Matrix (Fin 3) (Fin 4) R) (x : ν → Fin 2 → Fin 4 → R)
    (dC : ι → γ → Matrix (Fin 3) (Fin 4) R) (dx : κ → ν → Fin 2 → Fin 4 → R) :
    incidence h C x dC dx = incidence h C x (fun _ => rawCamera) rawWorld * variation dC dx := by
  ext ⟨j, p⟩ (⟨j', g⟩ | k)
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Finset.sum_eq_single j (fun l _ hl => by simp [incidence_camera_of_ne _ _ _ _ _ hl.symm])
        (by simp)]
    by_cases hj : j = j'
    · subst hj
      simp [incidence_camera_self, variation, cameraBlock_eq_mul (h j) x (dC j), Matrix.mul_apply]
    · simp [incidence_camera_of_ne _ _ _ _ _ hj, variation, hj]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, incidence_world, variation,
      worldBlock_eq_mul (h j) (C j) dx]

/-! ### Determinants of the image part -/

/-- The block of one line has determinant `± h r`. -/
theorem det_imageBlock_line (C : Matrix (Fin 3) (Fin 4) R) (x : Fin 2 → Fin 4 → R) (r : Fin 3) :
    (Matrix.of fun s t => (C *ᵥ x s) (r.succAbove t) : Matrix (Fin 2) (Fin 2) R).det =
      (-1) ^ (r : ℕ) * lineVec C x r := by
  rw [Matrix.det_fin_two]
  fin_cases r <;> simp [lineVec, cross_apply, Fin.succAbove]

theorem det_imageBlock [Fintype ν] [DecidableEq ν] (r : ν → Fin 3) (C : Matrix (Fin 3) (Fin 4) R)
    (x : ν → Fin 2 → Fin 4 → R) :
    (imageBlock r C x).det = ∏ i, (-1) ^ (r i : ℕ) * lineVec C (x i) (r i) := by
  have h : imageBlock r C x = (Matrix.blockDiagonal fun i =>
      (Matrix.of fun s t => (C *ᵥ x i s) ((r i).succAbove t) : Matrix (Fin 2) (Fin 2) R)).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨i, s⟩ ⟨i', t⟩
    simp [imageBlock_apply, Matrix.blockDiagonal_apply]
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  exact Finset.prod_congr rfl fun i _ => det_imageBlock_line ..

theorem det_imageMatrix [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] (r : ι → ν → Fin 3)
    (C : ι → Matrix (Fin 3) (Fin 4) R) (x : ν → Fin 2 → Fin 4 → R) :
    (imageMatrix r C x).det =
      ∏ j, ∏ i, (-1) ^ (r j i : ℕ) * lineVec (C j) (x i) (r j i) := by
  have h : imageMatrix r C x = (Matrix.blockDiagonal fun j => imageBlock (r j) (C j) x).submatrix
      (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨j, p⟩ ⟨j', q⟩
    simp [imageMatrix, Matrix.blockDiagonal_apply]
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  exact Finset.prod_congr rfl fun j _ => det_imageBlock ..

/-! ### Change of coefficients -/

section Map

variable (f : R →+* S)

theorem map_cameraBlock (h : ν → Fin 3 → R) (x : ν → Fin 2 → Fin 4 → R)
    (dC : γ → Matrix (Fin 3) (Fin 4) R) :
    (cameraBlock h x dC).map f =
      cameraBlock (fun i a => f (h i a)) (fun i s b => f (x i s b)) fun g => (dC g).map f := by
  ext ⟨i, s⟩ g
  simp [cameraBlock_apply]

theorem map_worldBlock (h : ν → Fin 3 → R) (C : Matrix (Fin 3) (Fin 4) R)
    (dx : κ → ν → Fin 2 → Fin 4 → R) :
    (worldBlock h C dx).map f =
      worldBlock (fun i a => f (h i a)) (C.map f) fun k i s b => f (dx k i s b) := by
  ext ⟨i, s⟩ k
  simp [worldBlock_apply]

theorem map_imageBlock [DecidableEq ν] (r : ν → Fin 3) (C : Matrix (Fin 3) (Fin 4) R)
    (x : ν → Fin 2 → Fin 4 → R) :
    (imageBlock r C x).map f = imageBlock r (C.map f) fun i s b => f (x i s b) := by
  ext ⟨i, s⟩ ⟨i', t⟩
  rw [Matrix.map_apply, imageBlock_apply, imageBlock_apply, apply_ite f, map_zero,
    RingHom.map_mulVec]
  rfl

theorem map_incidence [DecidableEq ι] (h : ι → ν → Fin 3 → R) (C : ι → Matrix (Fin 3) (Fin 4) R)
    (x : ν → Fin 2 → Fin 4 → R) (dC : ι → γ → Matrix (Fin 3) (Fin 4) R)
    (dx : κ → ν → Fin 2 → Fin 4 → R) :
    (incidence h C x dC dx).map f =
      incidence (fun j i a => f (h j i a)) (fun j => (C j).map f) (fun i s b => f (x i s b))
        (fun j g => (dC j g).map f) fun k i s b => f (dx k i s b) := by
  ext ⟨j, p⟩ (⟨j', g⟩ | k)
  · rw [Matrix.map_apply, incidence_camera, incidence_camera, apply_ite f, map_zero,
      ← map_cameraBlock]
    rfl
  · rw [Matrix.map_apply, incidence_world, incidence_world, ← map_worldBlock]
    rfl

/-- The same with the cross products of the given bases as representatives. -/
theorem map_incidence_lineVec [DecidableEq ι] (C : ι → Matrix (Fin 3) (Fin 4) R)
    (x : ν → Fin 2 → Fin 4 → R) (dC : ι → γ → Matrix (Fin 3) (Fin 4) R)
    (dx : κ → ν → Fin 2 → Fin 4 → R) :
    (incidence (fun j i => lineVec (C j) (x i)) C x dC dx).map f =
      incidence (fun j i => lineVec ((C j).map f) fun s b => f (x i s b)) (fun j => (C j).map f)
        (fun i s b => f (x i s b)) (fun j g => (dC j g).map f) fun k i s b => f (dx k i s b) := by
  simp only [map_incidence, map_lineVec]

theorem map_imageMatrix [DecidableEq ι] [DecidableEq ν] (r : ι → ν → Fin 3)
    (C : ι → Matrix (Fin 3) (Fin 4) R) (x : ν → Fin 2 → Fin 4 → R) :
    (imageMatrix r C x).map f =
      imageMatrix r (fun j => (C j).map f) fun i s b => f (x i s b) := by
  ext ⟨j, p⟩ ⟨j', q⟩
  simp only [imageMatrix, Matrix.map_apply, Matrix.of_apply, apply_ite f, map_zero,
    ← map_imageBlock]

theorem map_rawCamera (q : Fin 3 × Fin 4) :
    (rawCamera q : Matrix (Fin 3) (Fin 4) R).map f = rawCamera q := by
  ext a b
  simp [rawCamera, apply_ite f]

theorem map_rawWorld [DecidableEq ν] (q : ν × Fin 2 × Fin 4) (i : ν) (s : Fin 2) (b : Fin 4) :
    f (rawWorld q i s b) = rawWorld q i s b := by
  simp [rawWorld, apply_ite f]

end Map

/-! ### Normalized variables for seven and eight lines -/

/-- Free variables of a normalized world of `5 + t` lines. In order these are the diagonal of the
fourth graph, the three entries of the fifth graph other than the lower left one, and all entries of
the remaining `t` graphs. The paper uses `t = 2, 3`. -/
abbrev NormVar (t : ℕ) := Fin 2 ⊕ Fin 3 ⊕ (Fin t × Fin 2 × Fin 2)

/-- The normalized world. The first two lines are coordinate planes, the others are the row spaces
of `[I | G]` with `G` the identity, diagonal, with lower left entry one, and arbitrary. -/
def normLines {t : ℕ} (w : NormVar t → R) : Fin (5 + t) → Fin 2 → Fin 4 → R :=
  Fin.addCases
    ![![![1, 0, 0, 0], ![0, 1, 0, 0]],
      ![![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![1, 0, 1, 0], ![0, 1, 0, 1]],
      ![![1, 0, w (.inl 0), 0], ![0, 1, 0, w (.inl 1)]],
      ![![1, 0, w (.inr (.inl 0)), w (.inr (.inl 1))], ![0, 1, 1, w (.inr (.inl 2))]]]
    fun q => ![![1, 0, w (.inr (.inr (q, 0, 0))), w (.inr (.inr (q, 0, 1)))],
      ![0, 1, w (.inr (.inr (q, 1, 0))), w (.inr (.inr (q, 1, 1)))]]

/-- The direction of the variable `k` in the normalized world. -/
def normWorldDir {t : ℕ} (k : NormVar t) (i : Fin (5 + t)) (s : Fin 2) (b : Fin 4) : R :=
  normLines (Pi.single k 1) i s b - normLines 0 i s b

/-- The camera with first eleven entries `z` in row order and last entry one. -/
def normCamera (z : Fin 11 → R) : Matrix (Fin 3) (Fin 4) R :=
  !![z 0, z 1, z 2, z 3; z 4, z 5, z 6, z 7; z 8, z 9, z 10, 1]

/-- The direction of the variable `g` in the normalized camera. -/
def normCameraDir (g : Fin 11) : Matrix (Fin 3) (Fin 4) R :=
  normCamera (Pi.single g 1) - normCamera 0

/-- The normalized world is affine in its variables with linear part `normWorldDir`. -/
theorem normLines_add {t : ℕ} (w v : NormVar t → R) (i : Fin (5 + t)) (s : Fin 2) (b : Fin 4) :
    normLines (w + v) i s b = normLines w i s b + ∑ k, v k * normWorldDir k i s b := by
  induction i using Fin.addCases with
  | left i =>
    fin_cases i <;> fin_cases s <;> fin_cases b <;>
      simp [normWorldDir, normLines, Pi.single_apply]
  | right q =>
    fin_cases s <;> fin_cases b <;>
      simp [normWorldDir, normLines, Pi.single_apply]

/-- The normalized camera is affine in its variables with linear part `normCameraDir`. -/
theorem normCamera_add (z v : Fin 11 → R) :
    normCamera (z + v) = normCamera z + ∑ g, v g • normCameraDir g := by
  ext a b
  rw [Matrix.add_apply, Matrix.sum_apply]
  fin_cases a <;> fin_cases b <;> simp [normCameraDir, normCamera, Pi.single_apply]

section NormMap

variable (f : R →+* S)

theorem map_normLines {t : ℕ} (w : NormVar t → R) (i : Fin (5 + t)) (s : Fin 2) (b : Fin 4) :
    f (normLines w i s b) = normLines (fun k => f (w k)) i s b := by
  induction i using Fin.addCases with
  | left i => fin_cases i <;> fin_cases s <;> fin_cases b <;> simp [normLines]
  | right q => fin_cases s <;> fin_cases b <;> simp [normLines]

theorem map_normWorldDir {t : ℕ} (k : NormVar t) (i : Fin (5 + t)) (s : Fin 2) (b : Fin 4) :
    f (normWorldDir k i s b) = normWorldDir k i s b := by
  have h : (fun l => f ((Pi.single k 1 : NormVar t → R) l)) = Pi.single k 1 := by
    ext l; simp [Pi.single_apply, apply_ite f]
  have h0 : (fun l => f ((0 : NormVar t → R) l)) = 0 := by ext; simp
  rw [normWorldDir, map_sub, map_normLines, map_normLines, h, h0, normWorldDir]

theorem map_normCamera (z : Fin 11 → R) :
    (normCamera z).map f = normCamera fun g => f (z g) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [normCamera]

theorem map_normCameraDir (g : Fin 11) :
    (normCameraDir g : Matrix (Fin 3) (Fin 4) R).map f = normCameraDir g := by
  have h : (fun l => f ((Pi.single g 1 : Fin 11 → R) l)) = Pi.single g 1 := by
    ext l; simp [Pi.single_apply, apply_ite f]
  have h0 : (fun l => f ((0 : Fin 11 → R) l)) = 0 := by ext; simp
  rw [normCameraDir, Matrix.map_sub f (map_sub f), map_normCamera, map_normCamera, h, h0,
    normCameraDir]

end NormMap

/-! ### Numbering of rows and columns

Zero-based positions as in the certificates of the paper. -/

/-- Rows in the order of view, line and basis vector. -/
def rowEquiv (m n : ℕ) : IncRow (Fin m) (Fin n) ≃ Fin (m * (n * 2)) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

theorem rowEquiv_val {m n : ℕ} (j : Fin m) (i : Fin n) (s : Fin 2) :
    (rowEquiv m n (j, i, s) : ℕ) = 2 * n * j + 2 * i + s := by
  simp [rowEquiv, finProdFinEquiv]; ring

/-- Raw columns, first the cameras in order of view, row and column, then the bases in order of
line, vector and coordinate. -/
def rawColEquiv (m n : ℕ) :
    IncCol (Fin m) (Fin 3 × Fin 4) (Fin n × Fin 2 × Fin 4) ≃ Fin (m * (3 * 4) + n * (2 * 4)) :=
  (Equiv.sumCongr (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)
    (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

theorem rawColEquiv_camera {m n : ℕ} (j : Fin m) (a : Fin 3) (b : Fin 4) :
    (rawColEquiv m n (.inl (j, a, b)) : ℕ) = 12 * j + 4 * a + b := by
  simp [rawColEquiv, finProdFinEquiv]; ring

theorem rawColEquiv_world {m n : ℕ} (i : Fin n) (s : Fin 2) (b : Fin 4) :
    (rawColEquiv m n (.inr (i, s, b)) : ℕ) = 12 * m + 8 * i + 4 * s + b := by
  simp [rawColEquiv, finProdFinEquiv]; ring

/-- The variables of the normalized world in the order of the certificates. -/
def normVarEquiv (t : ℕ) : NormVar t ≃ Fin (2 + (3 + t * (2 * 2))) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
    (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

theorem normVarEquiv_diag {t : ℕ} (a : Fin 2) : (normVarEquiv t (.inl a) : ℕ) = a := by
  simp [normVarEquiv]

theorem normVarEquiv_fifth {t : ℕ} (a : Fin 3) :
    (normVarEquiv t (.inr (.inl a)) : ℕ) = 2 + a := by
  simp [normVarEquiv]

theorem normVarEquiv_graph {t : ℕ} (q : Fin t) (s a : Fin 2) :
    (normVarEquiv t (.inr (.inr (q, s, a))) : ℕ) = 5 + 4 * q + 2 * s + a := by
  simp [normVarEquiv, finProdFinEquiv]; ring

/-- Normalized columns in the order of the seven and eight line certificates. There the world
columns come first, so this exchanges the two parts of `IncCol`. -/
def normColEquiv (m t : ℕ) :
    IncCol (Fin m) (Fin 11) (NormVar t) ≃ Fin (2 + (3 + t * (2 * 2)) + m * 11) :=
  (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (normVarEquiv t) finProdFinEquiv).trans finSumFinEquiv)

theorem normColEquiv_world {m t : ℕ} (k : NormVar t) :
    (normColEquiv m t (.inr k) : ℕ) = normVarEquiv t k := by
  simp [normColEquiv]

theorem normColEquiv_camera {m t : ℕ} (j : Fin m) (g : Fin 11) :
    (normColEquiv m t (.inl (j, g)) : ℕ) = 5 + 4 * t + 11 * j + g := by
  simp [normColEquiv, finProdFinEquiv]; ring

end Unlabeled
