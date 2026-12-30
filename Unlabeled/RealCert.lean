module

public import Unlabeled.Model
public import Unlabeled.ExactDet
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The explicit real input for nine lines in three views

The regular point used for the real matchings of nine lines. In dual world coordinates the
transposed cameras are the `4 × 3` matrices `P`, `Q`, `R`, with rows `(L, 0)`, `(u, 1)` for `P`,
rows `B`, `v` for `Q` and `R z = (z, 0)`. The entries `L₀₀` and `B₀₀` are fixed to `1`.

The `36` unknowns are, in this order, the free entries of `L` (5), `u` (2), the free entries of
`B` (8), `v` (3), each in row order, and the pairs `α i, β i` (18). The `36` equations are the
coordinates of `P x i - α i • Q y i - β i • R z i`, line by line.

The Jacobian `jac` is the matrix of the linear part of the residual, not a table. The table of
the certificate is compared with it. All determinants are exact integers with their signs.

The first image repeats its first four lines. The input is therefore not a valid scene, and
nothing here moves the images. Validity holds for the second and the third view.
-/

@[expose] public section

namespace Unlabeled

namespace RealCert

open Matrix

/-! ### The equations -/

section Equations

variable {K : Type*} [CommRing K]

/-- The transposed first camera. The constant `c` is `1` for the camera and `0` for a
direction. -/
def dualP (c : K) (p : Fin 36 → K) : Matrix (Fin 4) (Fin 3) K :=
  !![c, p 0, 0; p 1, p 2, 0; p 3, p 4, 0; p 5, p 6, c]

/-- The transposed second camera, with the same convention for `c`. -/
def dualQ (c : K) (p : Fin 36 → K) : Matrix (Fin 4) (Fin 3) K :=
  !![c, p 7, p 8; p 9, p 10, p 11; p 12, p 13, p 14; p 15, p 16, p 17]

/-- The transposed third camera. -/
def dualR : Matrix (Fin 4) (Fin 3) K := !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0]

/-- The coefficient `α i`. -/
def alpha (p : Fin 36 → K) (i : Fin 9) : K := p ⟨18 + 2 * i.val, by omega⟩

/-- The coefficient `β i`. -/
def beta (p : Fin 36 → K) (i : Fin 9) : K := p ⟨19 + 2 * i.val, by omega⟩

/-- The line of an equation. -/
def track (t : Fin 36) : Fin 9 := ⟨t.val / 4, by omega⟩

/-- The world coordinate of an equation. -/
def coord (t : Fin 36) : Fin 4 := ⟨t.val % 4, by omega⟩

/-- The `36` scalar equations as functions of the images and the unknowns. -/
def residual (x y z : Fin 9 → Fin 3 → K) (p : Fin 36 → K) (t : Fin 36) : K :=
  (dualP 1 p *ᵥ x (track t)) (coord t) -
    alpha p (track t) * (dualQ 1 p *ᵥ y (track t)) (coord t) -
    beta p (track t) * (dualR *ᵥ z (track t)) (coord t)

theorem dualP_add (c d : K) (p h : Fin 36 → K) :
    dualP (c + d) (p + h) = dualP c p + dualP d h := by
  ext k l; fin_cases k <;> fin_cases l <;> simp [dualP]

theorem dualQ_add (c d : K) (p h : Fin 36 → K) :
    dualQ (c + d) (p + h) = dualQ c p + dualQ d h := by
  ext k l; fin_cases k <;> fin_cases l <;> simp [dualQ]

theorem dualP_smul (a c : K) (h : Fin 36 → K) : dualP (a * c) (a • h) = a • dualP c h := by
  ext k l; fin_cases k <;> fin_cases l <;> simp [dualP]

theorem dualQ_smul (a c : K) (h : Fin 36 → K) : dualQ (a * c) (a • h) = a • dualQ c h := by
  ext k l; fin_cases k <;> fin_cases l <;> simp [dualQ]

/-- The part of `dualP *ᵥ x` that is linear in the unknowns. -/
def linP (x : Fin 3 → K) (k : Fin 4) : (Fin 36 → K) →ₗ[K] K where
  toFun h := (dualP 0 h *ᵥ x) k
  map_add' g h := by
    have e := dualP_add 0 0 g h
    rw [add_zero] at e
    rw [e, add_mulVec, Pi.add_apply]
  map_smul' a h := by
    have e := dualP_smul a 0 h
    rw [mul_zero] at e
    rw [e, smul_mulVec, Pi.smul_apply, RingHom.id_apply]

/-- The part of `dualQ *ᵥ y` that is linear in the unknowns. -/
def linQ (y : Fin 3 → K) (k : Fin 4) : (Fin 36 → K) →ₗ[K] K where
  toFun h := (dualQ 0 h *ᵥ y) k
  map_add' g h := by
    have e := dualQ_add 0 0 g h
    rw [add_zero] at e
    rw [e, add_mulVec, Pi.add_apply]
  map_smul' a h := by
    have e := dualQ_smul a 0 h
    rw [mul_zero] at e
    rw [e, smul_mulVec, Pi.smul_apply, RingHom.id_apply]

theorem dualP_mulVec_add (x : Fin 3 → K) (k : Fin 4) (p h : Fin 36 → K) :
    (dualP 1 (p + h) *ᵥ x) k = (dualP 1 p *ᵥ x) k + linP x k h := by
  have e := dualP_add 1 0 p h
  rw [add_zero] at e
  rw [e, add_mulVec]
  rfl

theorem dualQ_mulVec_add (y : Fin 3 → K) (k : Fin 4) (p h : Fin 36 → K) :
    (dualQ 1 (p + h) *ᵥ y) k = (dualQ 1 p *ᵥ y) k + linQ y k h := by
  have e := dualQ_add 1 0 p h
  rw [add_zero] at e
  rw [e, add_mulVec]
  rfl

/-- The linear part of the residual at `p`, as a function of the direction `h`. -/
def linear (x y z : Fin 9 → Fin 3 → K) (p : Fin 36 → K) :
    (Fin 36 → K) →ₗ[K] (Fin 36 → K) where
  toFun h t := linP (x (track t)) (coord t) h -
    (alpha p (track t) * linQ (y (track t)) (coord t) h +
      alpha h (track t) * (dualQ 1 p *ᵥ y (track t)) (coord t)) -
    beta h (track t) * (dualR *ᵥ z (track t)) (coord t)
  map_add' g h := by
    ext t
    simp only [map_add, Pi.add_apply, alpha, beta]
    ring
  map_smul' a h := by
    ext t
    simp only [map_smul, Pi.smul_apply, alpha, beta, smul_eq_mul, RingHom.id_apply]
    ring

/-- The residual is its value, its linear part and one explicit quadratic term. -/
theorem residual_add (x y z : Fin 9 → Fin 3 → K) (p h : Fin 36 → K) (t : Fin 36) :
    residual x y z (p + h) t = residual x y z p t + linear x y z p h t -
      alpha h (track t) * linQ (y (track t)) (coord t) h := by
  simp only [residual, dualP_mulVec_add, dualQ_mulVec_add, linear, LinearMap.coe_mk,
    AddHom.coe_mk, alpha, beta, Pi.add_apply]
  ring

/-- The Jacobian of the `36` equations in the `36` unknowns. -/
def jac (x y z : Fin 9 → Fin 3 → K) (p : Fin 36 → K) : Matrix (Fin 36) (Fin 36) K :=
  Matrix.of fun t c => linear x y z p (Pi.single c 1) t

theorem jac_eq_toMatrix' (x y z : Fin 9 → Fin 3 → K) (p : Fin 36 → K) :
    jac x y z p = LinearMap.toMatrix' (linear x y z p) := by
  ext t c
  simp only [jac, of_apply, LinearMap.toMatrix'_apply]

theorem jac_mulVec (x y z : Fin 9 → Fin 3 → K) (p h : Fin 36 → K) :
    jac x y z p *ᵥ h = linear x y z p h := by
  rw [jac_eq_toMatrix', LinearMap.toMatrix'_mulVec]

end Equations

/-! ### Change of coefficients -/

section Map

variable {K S : Type*} [CommRing K] [CommRing S] (f : K →+* S)

theorem dualP_map (c : K) (p : Fin 36 → K) : (dualP c p).map f = dualP (f c) (f ∘ p) := by
  ext k l; fin_cases k <;> fin_cases l <;> simp [dualP]

theorem dualQ_map (c : K) (p : Fin 36 → K) : (dualQ c p).map f = dualQ (f c) (f ∘ p) := by
  ext k l; fin_cases k <;> fin_cases l <;> simp [dualQ]

theorem dualR_map : (dualR : Matrix (Fin 4) (Fin 3) K).map f = dualR := by
  ext k l; fin_cases k <;> fin_cases l <;> simp [dualR]

theorem residual_map (x y z : Fin 9 → Fin 3 → K) (p : Fin 36 → K) (t : Fin 36) :
    residual (fun i => f ∘ x i) (fun i => f ∘ y i) (fun i => f ∘ z i) (f ∘ p) t =
      f (residual x y z p t) := by
  simp only [residual, map_sub, map_mul, RingHom.map_mulVec, dualP_map, dualQ_map, dualR_map,
    map_one, alpha, beta, Function.comp_apply]

theorem jac_map (x y z : Fin 9 → Fin 3 → K) (p : Fin 36 → K) :
    jac (fun i => f ∘ x i) (fun i => f ∘ y i) (fun i => f ∘ z i) (f ∘ p) =
      (jac x y z p).map f := by
  ext t c
  have hs : (Pi.single c 1 : Fin 36 → S) = f ∘ (Pi.single c 1 : Fin 36 → K) := by
    ext j
    by_cases h : j = c
    · subst h; simp
    · simp [h]
  simp only [jac, of_apply, map_apply, hs, linear, linP, linQ, LinearMap.coe_mk, AddHom.coe_mk,
    map_sub, map_add, map_mul, RingHom.map_mulVec, dualP_map, dualQ_map, dualR_map, map_one,
    map_zero, alpha, beta, Function.comp_apply]

end Map

/-! ### The derivative over a complete field -/

section Derivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- `linear` is the strict derivative of the residual in the unknowns, at fixed images. -/
theorem hasStrictFDerivAt_residual (x y z : Fin 9 → Fin 3 → 𝕜) (p : Fin 36 → 𝕜) :
    HasStrictFDerivAt (residual x y z) (LinearMap.toContinuousLinearMap (linear x y z p)) p := by
  rw [hasStrictFDerivAt_pi']
  intro t
  have hP : HasStrictFDerivAt (fun q => (dualP 1 q *ᵥ x (track t)) (coord t))
      (LinearMap.toContinuousLinearMap (linP (x (track t)) (coord t))) p := by
    have e : (fun q => (dualP 1 q *ᵥ x (track t)) (coord t)) = fun q =>
        (dualP 1 0 *ᵥ x (track t)) (coord t) +
          LinearMap.toContinuousLinearMap (linP (x (track t)) (coord t)) q := by
      ext q
      simpa using dualP_mulVec_add (x (track t)) (coord t) 0 q
    rw [e]
    exact (ContinuousLinearMap.hasStrictFDerivAt _).const_add _
  have hQ : HasStrictFDerivAt (fun q => (dualQ 1 q *ᵥ y (track t)) (coord t))
      (LinearMap.toContinuousLinearMap (linQ (y (track t)) (coord t))) p := by
    have e : (fun q => (dualQ 1 q *ᵥ y (track t)) (coord t)) = fun q =>
        (dualQ 1 0 *ᵥ y (track t)) (coord t) +
          LinearMap.toContinuousLinearMap (linQ (y (track t)) (coord t)) q := by
      ext q
      simpa using dualQ_mulVec_add (y (track t)) (coord t) 0 q
    rw [e]
    exact (ContinuousLinearMap.hasStrictFDerivAt _).const_add _
  have ha : HasStrictFDerivAt (fun q : Fin 36 → 𝕜 => alpha q (track t))
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 36 => 𝕜) _) p :=
    hasStrictFDerivAt_apply _ _
  have hb : HasStrictFDerivAt (fun q : Fin 36 → 𝕜 => beta q (track t))
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 36 => 𝕜) _) p :=
    hasStrictFDerivAt_apply _ _
  refine ((hP.sub (ha.mul hQ)).sub
    (hb.mul_const ((dualR *ᵥ z (track t)) (coord t)))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h => ?_
  simp [linear, alpha, beta, mul_comm]

end Derivative

/-! ### The three linear systems -/

section Systems

variable {K : Type*} [CommRing K]

/-- The coefficients of `z₂ (B y)ⱼ - zⱼ (B y)₂` in the rows of `B`. -/
def weightB (z : Fin 3 → K) (j e : Fin 3) : K :=
  (if e = j then z 2 else 0) - (if e = 2 then z j else 0)

/-- An equation for the free entries of `B`. -/
def rowB (y z : Fin 3 → K) (j : Fin 3) : Fin 8 → K :=
  ![weightB z j 0 * y 1, weightB z j 0 * y 2, weightB z j 1 * y 0, weightB z j 1 * y 1,
    weightB z j 1 * y 2, weightB z j 2 * y 0, weightB z j 2 * y 1, weightB z j 2 * y 2]

/-- An equation for the free entries of `L`, with `m` in the place of `B y × z`. -/
def rowL (m x : Fin 3 → K) : Fin 5 → K :=
  ![m 0 * x 1, m 1 * x 0, m 1 * x 1, m 2 * x 0, m 2 * x 1]

/-- An equation for `u` and `v`. -/
def rowUV (a : K) (x y : Fin 3 → K) : Fin 5 → K :=
  ![x 0, x 1, -a * y 0, -a * y 1, -a * y 2]

theorem rowB_dotProduct (y z : Fin 3 → K) (j : Fin 3) (p : Fin 36 → K) :
    rowB y z j ⬝ᵥ ![p 7, p 8, p 9, p 10, p 11, p 12, p 13, p 14] + weightB z j 0 * y 0 =
      z 2 * (dualQ 1 p *ᵥ y) j.castSucc - z j * (dualQ 1 p *ᵥ y) 2 := by
  fin_cases j <;>
    simp [rowB, weightB, dualQ, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem rowL_dotProduct (m x : Fin 3 → K) (p : Fin 36 → K) :
    rowL m x ⬝ᵥ ![p 0, p 1, p 2, p 3, p 4] + m 0 * x 0 =
      m ⬝ᵥ fun e : Fin 3 => (dualP 1 p *ᵥ x) e.castSucc := by
  simp [rowL, dualP, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- The last coordinate of the residual. The third camera does not enter it. -/
theorem rowUV_dotProduct (a : K) (x y : Fin 3 → K) (p : Fin 36 → K) :
    rowUV a x y ⬝ᵥ ![p 5, p 6, p 15, p 16, p 17] + x 2 =
      (dualP 1 p *ᵥ x) 3 - a * (dualQ 1 p *ᵥ y) 3 := by
  simp [rowUV, dualP, dualQ, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

end Systems

/-! ### The point -/

/-- The first image. The first four lines coincide. -/
def imgX (i : Fin 9) : Fin 3 → ℤ :=
  if i.val < 4 then ![0, 0, 1] else
    let s : ℤ := (i.val : ℤ) - 3
    ![1, s, s * s * (s + 1)]

/-- The first four lines of the second and the third image. -/
def frame (i : Fin 9) : Fin 3 → ℤ :=
  ![if i.val < 2 then 0 else -2, ((i.val % 2 : ℕ) : ℤ), 1]

/-- The second image. -/
def imgY (i : Fin 9) : Fin 3 → ℤ :=
  if i.val < 4 then frame i else
    let s : ℤ := (i.val : ℤ) - 3
    ![s, s * s - s * s * s, 1]

/-- The third image, `(1, s, 0) - s² y` on the last five lines. -/
def imgZ (i : Fin 9) : Fin 3 → ℤ :=
  if i.val < 4 then frame i else
    let s : ℤ := (i.val : ℤ) - 3
    ![1 - s * s * s, s - s * s * (s * s - s * s * s), -(s * s)]

/-- The unknowns at the point, `L = [e₀ e₁]`, `u = 0`, `B = 1`, `v = (1, 0, 1)` and the pairs
`α i, β i`. -/
def point (c : Fin 36) : ℤ :=
  [0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1,
    1, -1, 1, -1, -1, 1, -1, 1,
    1, 1, 4, 1, 9, 1, 16, 1, 25, 1].getD c.val 0

/-- The equations hold at the point. -/
theorem residual_point : ∀ t, residual imgX imgY imgZ point t = 0 := by decide +kernel

/-- The integer conditions behind the avoidance of the centers. -/
theorem nondegenerate : ∀ i, alpha point i ≠ 0 ∧ beta point i ≠ 0 ∧
    (dualQ 1 point *ᵥ imgY i) 2 = 1 ∧ (dualQ 1 point *ᵥ imgY i) 3 ≠ 0 ∧
    (dualP 1 point *ᵥ imgX i) 3 ≠ 0 ∧
    (dualP 1 point *ᵥ imgX i) 3 ≠
      (dualP 1 point *ᵥ imgX i) 0 + (dualP 1 point *ᵥ imgX i) 2 := by
  decide +kernel

/-- The first four lines of the second image are a projective frame. The third image has the
same first four lines. -/
theorem frame_independent : ∀ i j k : Fin 9, i.val < 4 → j.val < 4 → k.val < 4 →
    i ≠ j → j ≠ k → i ≠ k → imgY i ⬝ᵥ (imgY j ⨯₃ imgY k) ≠ 0 := by
  decide +kernel

theorem imgZ_eq_imgY : ∀ i : Fin 9, i.val < 4 → imgZ i = imgY i := by decide +kernel

/-- Lines of the first image coincide only among the first four. -/
theorem crossX_eq_zero_iff : ∀ i j, imgX i ⨯₃ imgX j = 0 ↔ i = j ∨ i.val < 4 ∧ j.val < 4 := by
  decide +kernel

theorem crossY_eq_zero_iff : ∀ i j, imgY i ⨯₃ imgY j = 0 ↔ i = j := by decide +kernel

theorem crossZ_eq_zero_iff : ∀ i j, imgZ i ⨯₃ imgZ j = 0 ↔ i = j := by decide +kernel

/-! ### Determinants of the linear systems -/

/-- The equations for `B` from the first four lines, two for each line. -/
def sysB : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun r =>
  rowB (imgY ⟨r.val / 2, by omega⟩) (imgZ ⟨r.val / 2, by omega⟩) ⟨r.val % 2, by omega⟩

/-- The equations for `L` from the last five lines, where `B = 1`. -/
def sysL : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun r =>
  rowL (imgY ⟨r.val + 4, by omega⟩ ⨯₃ imgZ ⟨r.val + 4, by omega⟩) (imgX ⟨r.val + 4, by omega⟩)

/-- The equations for `u` and `v` from the last five lines. -/
def sysUV : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun r =>
  rowUV (alpha point ⟨r.val + 4, by omega⟩) (imgX ⟨r.val + 4, by omega⟩)
    (imgY ⟨r.val + 4, by omega⟩)

theorem det_sysB : sysB.det = 16 := ExactDet.det_of_bareiss (by decide +kernel)

theorem det_sysL : sysL.det = -288 := ExactDet.det_of_bareiss (by decide +kernel)

theorem det_sysUV : sysUV.det = 4032 := ExactDet.det_of_bareiss (by decide +kernel)

/-! ### The full Jacobian -/

/-- The table of the certificate, written by its row and column rules. -/
def jacTable : Matrix (Fin 36) (Fin 36) ℤ := Matrix.of fun t c =>
  if c.val < 7 then
    if (c.val + 1) / 2 = t.val % 4 then imgX (track t) ⟨(c.val + 1) % 2, by omega⟩ else 0
  else if c.val < 18 then
    if (c.val - 6) / 3 = t.val % 4 then
      -alpha point (track t) * imgY (track t) ⟨(c.val - 6) % 3, by omega⟩ else 0
  else if (c.val - 18) / 2 = t.val / 4 then
    if c.val % 2 = 0 then -(dualQ 1 point *ᵥ imgY (track t)) (coord t)
    else -(dualR *ᵥ imgZ (track t)) (coord t)
  else 0

/-- The `36 × 36` comparisons between the linear part of the residual and the table. -/
theorem jacTable_check : ((List.finRange 36).all fun t => (List.finRange 36).all fun c =>
    decide (linear imgX imgY imgZ point (Pi.single c 1) t = jacTable t c)) = true := by
  decide +kernel

/-- The table is the Jacobian of the residual. -/
theorem jac_point : jac imgX imgY imgZ point = jacTable := by
  ext t c
  exact of_decide_eq_true (List.all_eq_true.1
    (List.all_eq_true.1 jacTable_check t (List.mem_finRange t)) c (List.mem_finRange c))

theorem det_jacTable : jacTable.det = -18579456 := ExactDet.det_of_bareiss (by decide +kernel)

/-- The exact determinant of the Jacobian at the point. -/
theorem det_jac : (jac imgX imgY imgZ point).det = -18579456 := by
  rw [jac_point, det_jacTable]

/-! ### The point over a ring or a field -/

/-- Integer coordinates in a ring. -/
def cast (K : Type*) [Ring K] {ι : Type*} (w : ι → ℤ) (l : ι) : K := (w l : K)

section Ring

variable (K : Type*) [CommRing K]

theorem residual_point_cast (t : Fin 36) :
    residual (fun i => cast K (imgX i)) (fun i => cast K (imgY i)) (fun i => cast K (imgZ i))
      (cast K point) t = 0 :=
  (residual_map (Int.castRingHom K) imgX imgY imgZ point t).trans
    ((congrArg _ (residual_point t)).trans (map_zero _))

theorem det_jac_cast :
    (jac (fun i => cast K (imgX i)) (fun i => cast K (imgY i)) (fun i => cast K (imgZ i))
      (cast K point)).det = -18579456 := by
  have h := (Int.castRingHom K).map_det (jac imgX imgY imgZ point)
  rw [det_jac] at h
  refine (congrArg Matrix.det (jac_map (Int.castRingHom K) imgX imgY imgZ point)).trans
    (h.symm.trans ?_)
  simp

end Ring

/-- Over a complete normed field of characteristic zero, in particular over `ℝ` and `ℂ`, the
residual has an invertible strict derivative in the unknowns at the point. -/
theorem exists_equiv_hasStrictFDerivAt (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] :
    ∃ e : (Fin 36 → 𝕜) ≃L[𝕜] (Fin 36 → 𝕜),
      HasStrictFDerivAt (residual (fun i => cast 𝕜 (imgX i)) (fun i => cast 𝕜 (imgY i))
        fun i => cast 𝕜 (imgZ i)) (e : (Fin 36 → 𝕜) →L[𝕜] (Fin 36 → 𝕜)) (cast 𝕜 point) := by
  let D := linear (fun i => cast 𝕜 (imgX i)) (fun i => cast 𝕜 (imgY i))
    (fun i => cast 𝕜 (imgZ i)) (cast 𝕜 point)
  have hD : LinearMap.det D ≠ 0 := by
    rw [← LinearMap.det_toMatrix', ← jac_eq_toMatrix', det_jac_cast]
    norm_num
  refine ⟨(LinearMap.equivOfDetNeZero D hD).toContinuousLinearEquiv, ?_⟩
  exact (hasStrictFDerivAt_residual _ _ _ _).congr_fderiv
    (ContinuousLinearMap.ext fun h => rfl)

/-! ### The cameras and the lines -/

/-- The three images. -/
def img : Fin 3 → Fin 9 → Fin 3 → ℤ := ![imgX, imgY, imgZ]

/-- The integer matrices of the three cameras. -/
def camMatrix : Fin 3 → Matrix (Fin 3) (Fin 4) ℤ :=
  ![(dualP 1 point)ᵀ, (dualQ 1 point)ᵀ, dualRᵀ]

/-- Right inverses of the camera matrices. -/
def camInverse : Fin 3 → Matrix (Fin 4) (Fin 3) ℤ :=
  ![!![1, 0, 0; 0, 1, 0; 0, 0, 0; 0, 0, 1], dualR, dualR]

/-- The first basis vector of a line. -/
def baseU (i : Fin 9) : Fin 4 → ℤ :=
  if i.val < 4 then ![1, 0, -frame i 0, 0] else
    let s : ℤ := (i.val : ℤ) - 3
    ![-s, 1, s * s * s, 0]

/-- The second basis vector of a line. -/
def baseV (i : Fin 9) : Fin 4 → ℤ :=
  if i.val < 4 then ![0, 1, -frame i 1, 0] else
    let s : ℤ := (i.val : ℤ) - 3
    ![-(s * s * (s + 1)), 0, s * (s * s * (s + 1)) - s - 1, 1]

/-- The factors between the cross products and the images. -/
def factor : Fin 3 → Fin 9 → ℤ :=
  ![fun _ => 1, ![1, 1, 1, 1, 1, 11, 35, 79, 149], ![1, 1, 1, 1, -2, -3, -4, -5, -6]]

theorem camMatrix_mul_inverse : ∀ j, camMatrix j * camInverse j = 1 := by decide +kernel

theorem cross_base : ∀ j i, (camMatrix j *ᵥ baseU i) ⨯₃ (camMatrix j *ᵥ baseV i) =
    factor j i • img j i := by decide +kernel

theorem factor_ne_zero : ∀ j i, factor j i ≠ 0 := by decide +kernel

theorem img_ne_zero : ∀ j i, img j i ≠ 0 := by decide +kernel

section Geometry

variable (K : Type*) [Field K]

theorem rank_camMatrix (j : Fin 3) : ((camMatrix j).map (Int.castRingHom K)).rank = 3 := by
  refine (Matrix.mulVec_surjective_iff_rank_eq_card.1 fun y =>
    ⟨(camInverse j).map (Int.castRingHom K) *ᵥ y, ?_⟩).trans (Fintype.card_fin 3)
  rw [mulVec_mulVec, ← Matrix.map_mul, camMatrix_mul_inverse,
    Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]

/-- The three cameras of the point. -/
def camera (j : Fin 3) : Camera K := Camera.mk' _ (rank_camMatrix K j)

theorem cast_cross (a b : Fin 3 → ℤ) : cast K (a ⨯₃ b) = cast K a ⨯₃ cast K b := by
  ext l
  fin_cases l <;> simp [cast, cross_apply]

theorem imageVec_cast (j : Fin 3) (i : Fin 9) :
    imageVec ((camMatrix j).map (Int.castRingHom K)) (cast K (baseU i)) (cast K (baseV i)) =
      (factor j i : K) • cast K (img j i) := by
  have h (w : Fin 4 → ℤ) : (camMatrix j).map (Int.castRingHom K) *ᵥ cast K w =
      cast K (camMatrix j *ᵥ w) := by
    ext l
    exact ((Int.castRingHom K).map_mulVec (camMatrix j) w l).symm
  rw [imageVec, h, h, ← cast_cross, cross_base]
  ext l
  simp [cast]

variable [CharZero K]

theorem cast_ne_zero {ι : Type*} {w : ι → ℤ} (h : w ≠ 0) : cast K w ≠ 0 := by
  intro h0
  apply h
  ext l
  exact Int.cast_eq_zero.1 (congrFun h0 l)

theorem imageVec_ne_zero (j : Fin 3) (i : Fin 9) :
    imageVec ((camMatrix j).map (Int.castRingHom K)) (cast K (baseU i)) (cast K (baseV i)) ≠
      0 := by
  rw [imageVec_cast]
  exact smul_ne_zero (Int.cast_ne_zero.2 (factor_ne_zero j i)) (cast_ne_zero K (img_ne_zero j i))

theorem base_independent (i : Fin 9) :
    LinearIndependent K ![cast K (baseU i), cast K (baseV i)] := by
  have h := crossProduct_ne_zero_iff_linearIndependent.1 (imageVec_ne_zero K 0 i)
  refine LinearIndependent.of_comp ((camMatrix 0).map (Int.castRingHom K)).mulVecLin ?_
  convert h using 1
  ext l
  fin_cases l <;> rfl

/-- The nine lines of the point. -/
def world : World K 9 := fun i => Line.ofBasis _ _ (base_independent K i)

/-- Every line is visible in every view. -/
theorem visible (j : Fin 3) (i : Fin 9) : Visible (camera K j) (world K i) :=
  (visible_mk'_iff (rank_camMatrix K j) (Line.ofBasis_isBasis _ _ _)).2 (imageVec_ne_zero K j i)

/-- No line meets a center. -/
theorem disjoint_center (j : Fin 3) (i : Fin 9) :
    Disjoint (world K i).space (camera K j).center :=
  (visible_iff_disjoint_center _ _).1 (visible K j i)

/-- The images of the lines are the prescribed ones. -/
theorem imageLine_eq (j : Fin 3) (i : Fin 9) :
    imageLine (camera K j) (world K i) (visible K j i) =
      Projectivization.mk K (cast K (img j i)) (cast_ne_zero K (img_ne_zero j i)) := by
  refine (imageLine_mk (rank_camMatrix K j) (Line.ofBasis_isBasis _ _ _) (visible K j i)).trans ?_
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨(factor j i : K), (imageVec_cast K j i).symm⟩

/-- Coincidence of two images is decided by the integer cross product. -/
theorem imageLine_eq_iff_cross (j : Fin 3) (i i' : Fin 9) :
    imageLine (camera K j) (world K i) (visible K j i) =
      imageLine (camera K j) (world K i') (visible K j i') ↔ img j i ⨯₃ img j i' = 0 := by
  have h0 := cast_ne_zero K (img_ne_zero j i)
  have h1 := cast_ne_zero K (img_ne_zero j i')
  rw [imageLine_eq, imageLine_eq, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    by_contra hc
    apply cast_ne_zero K hc
    rw [cast_cross, ← ha, map_smul, LinearMap.smul_apply, cross_self, smul_zero]
  · intro h
    have hc : cast K (img j i) ⨯₃ cast K (img j i') = 0 := by
      rw [← cast_cross, h]
      ext l
      simp [cast]
    have hd : ¬ LinearIndependent K ![cast K (img j i'), cast K (img j i)] := by
      rw [← crossProduct_ne_zero_iff_linearIndependent, not_not, ← cross_anticomm, hc, neg_zero]
    rw [LinearIndependent.pair_iff' h1] at hd
    push Not at hd
    exact hd

/-- In the first view exactly the first four lines have a common image. -/
theorem imageLine_first_eq_iff (i i' : Fin 9) :
    imageLine (camera K 0) (world K i) (visible K 0 i) =
      imageLine (camera K 0) (world K i') (visible K 0 i') ↔
        i = i' ∨ i.val < 4 ∧ i'.val < 4 :=
  (imageLine_eq_iff_cross K 0 i i').trans (crossX_eq_zero_iff i i')

/-- The first view is not valid. A perturbation has to separate the repeated lines. -/
theorem not_valid_first : ¬ Valid (camera K 0) (world K) := fun h =>
  absurd (h.injective ((imageLine_first_eq_iff K 0 1).2 (Or.inr (by decide)))) (by decide)

theorem valid_second : Valid (camera K 1) (world K) :=
  ⟨visible K 1, fun i i' h => (crossY_eq_zero_iff i i').1 ((imageLine_eq_iff_cross K 1 i i').1 h)⟩

theorem valid_third : Valid (camera K 2) (world K) :=
  ⟨visible K 2, fun i i' h => (crossZ_eq_zero_iff i i').1 ((imageLine_eq_iff_cross K 2 i i').1 h)⟩

end Geometry

end RealCert

end Unlabeled
