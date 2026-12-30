module

public import Unlabeled.Incidence
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
open scoped Matrix Topology
namespace Unlabeled

variable {K : Type*} [NontriviallyNormedField K] {ι ν : Type*}

abbrev RawIndex (ι ν : Type*) := IncCol ι (Fin 3 × Fin 4) (ν × Fin 2 × Fin 4)

def camOf (z : RawIndex ι ν → K) (j : ι) : Matrix (Fin 3) (Fin 4) K :=
  Matrix.of fun a b => z (.inl (j,a,b))

def linesOf (z : RawIndex ι ν → K) (i : ν) (s : Fin 2) (b : Fin 4) :=
  z (.inr (i,s,b))

variable (r : ι → ν → Fin 3) (α : ι → ν → K) (z : RawIndex ι ν → K)

def rawImage (z : RawIndex ι ν → K) (j : ι) (i : ν) :=
  lineVec (camOf z j) (linesOf z i)

def chartRep (j : ι) (i : ν) :=
  (α j i / rawImage z j i (r j i)) • rawImage z j i

def imaging (p : IncRow ι ν) :=
  chartRep r α z p.1 p.2.1 ((r p.1 p.2.1).succAbove p.2.2)

theorem chartRep_fixed (j : ι) (i : ν) (h : rawImage z j i (r j i) ≠ 0) :
    chartRep r α z j i (r j i) = α j i := div_mul_cancel₀ _ h

variable [Fintype ι] [Fintype ν]

private theorem dotDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    {I : Type*} [Fintype I] {x : E} (f g : E → I → K)
    (hf : ∀ a, DifferentiableAt K (fun y => f y a) x)
    (hg : ∀ a, DifferentiableAt K (fun y => g y a) x) (v : E) :
    fderiv K (fun y => f y ⬝ᵥ g y) x v =
      f x ⬝ᵥ (fun a => fderiv K (fun y => g y a) x v) +
      g x ⬝ᵥ (fun a => fderiv K (fun y => f y a) x v) := by
  unfold dotProduct
  rw [fderiv_fun_sum (A := fun a y => f y a * g y a) (fun a _ => (hf a).mul (hg a)),
    sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fderiv_fun_mul (hf a) (hg a)]
  rfl

private theorem projDiff (j : ι) (i : ν) (s : Fin 2) (a : Fin 3) :
    DifferentiableAt K (fun y => (camOf y j *ᵥ linesOf y i s) a) z := by
  simp only [Matrix.mulVec, dotProduct, camOf, Matrix.of_apply, linesOf]
  fun_prop

private theorem rawDiff (j : ι) (i : ν) (a : Fin 3) :
    DifferentiableAt K (fun y => rawImage y j i a) z := by
  fin_cases a <;> simp only [rawImage, lineVec, cross_apply] <;>
    exact ((projDiff z j i _ _).mul (projDiff z j i _ _)).sub
      ((projDiff z j i _ _).mul (projDiff z j i _ _))

private theorem repDiff (j : ι) (i : ν) (h : rawImage z j i (r j i) ≠ 0) (a : Fin 3) :
    DifferentiableAt K (fun y => chartRep r α y j i a) z :=
  by
    simp only [chartRep, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    exact ((differentiableAt_const (α j i)).mul ((rawDiff z j i (r j i)).inv h)).mul (rawDiff z j i a)

theorem imaging_diff (h : ∀ j i, rawImage z j i (r j i) ≠ 0) :
    DifferentiableAt K (imaging r α) z :=
  differentiableAt_pi.mpr fun _ => repDiff r α z _ _ (h _ _) _

private theorem fixedDiff (j : ι) (i : ν) (h : rawImage z j i (r j i) ≠ 0) :
    fderiv K (fun y => chartRep r α y j i (r j i)) z = 0 := by
  have he : (fun y => chartRep r α y j i (r j i)) =ᶠ[𝓝 z] fun _ => α j i := by
    filter_upwards [(rawDiff z j i (r j i)).continuousAt.eventually_ne h] with y hy
    exact div_mul_cancel₀ _ hy
  rw [he.fderiv_eq, fderiv_const_apply]

variable [DecidableEq ι] [DecidableEq ν]

theorem imaging_det_ne (h : ∀ j i, rawImage z j i (r j i) ≠ 0) :
    (imageMatrix r (camOf z) (linesOf z)).det ≠ 0 := by
  rw [det_imageMatrix]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (h j i)

theorem imaging_equation (h : ∀ j i, rawImage z j i (r j i) ≠ 0) (v : RawIndex ι ν → K) :
    imageMatrix r (camOf z) (linesOf z) *ᵥ fderiv K (imaging r α) z v =
      -(incidence (chartRep r α z) (camOf z) (linesOf z) (fun _ => rawCamera) rawWorld *ᵥ v) := by
  funext ⟨j,i,s⟩
  have hp : ∀ a, fderiv K (fun y => (camOf y j *ᵥ linesOf y i s) a) z v =
      (camOf z j *ᵥ linesOf v i s) a + (camOf v j *ᵥ linesOf z i s) a := by
    intro a
    unfold Matrix.mulVec
    rw [dotDiff (K := K) (x := z) (fun y => camOf y j a) (fun y => linesOf y i s)
      (by intros; unfold camOf; simp only [Matrix.of_apply]; fun_prop)
      (by intros; unfold linesOf; fun_prop)]
    rw [dotProduct_comm (linesOf z i s)]
    have pr (q : RawIndex ι ν) : fderiv K (fun y => y q) z v = v q :=
      ((ContinuousLinearMap.proj q : (RawIndex ι ν → K) →L[K] K).hasFDerivAt.fderiv ▸ rfl)
    simp only [camOf, linesOf, Matrix.of_apply, pr]
    rfl
  have e := dotDiff (fun y => chartRep r α y j i) (fun y => camOf y j *ᵥ linesOf y i s)
    (repDiff r α z j i (h j i)) (projDiff z j i s) v
  have ez : (fun y => chartRep r α y j i ⬝ᵥ (camOf y j *ᵥ linesOf y i s)) = fun _ => (0 : K) := by
    funext y
    simp [chartRep, rawImage, smul_dotProduct, lineVec_dotProduct]
  rw [ez, fderiv_const_apply, zero_apply] at e
  simp only [hp] at e
  have hc : (∑ g, v (.inl (j,g)) • rawCamera g) = camOf v j := by
    ext a b
    simp [Matrix.sum_apply, rawCamera, camOf, mul_ite]
  have hx : (∑ k, v (.inr k) • rawWorld k i s) = linesOf v i s := by
    ext b
    simp [rawWorld, linesOf, mul_ite]
  rw [Pi.neg_apply, incidence_mulVec, hc, hx, add_comm, ← dotProduct_add]
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  refine Eq.trans ?_ e.symm
  congr 1
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, imageMatrix, imageBlock,
    Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succAbove _ (r j i), fixedDiff r α z j i (h j i)]
  simp only [zero_apply, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← show fderiv K (fun y => imaging r α y (j,i,t)) z v =
      fderiv K (imaging r α) z v (j,i,t) by rw [fderiv_apply (imaging_diff r α z h)]; rfl]
  rfl


omit [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν] in
theorem chart_scale_ne (j : ι) (i : ν) (ha : α j i ≠ 0) (hw : rawImage z j i (r j i) ≠ 0) :
    α j i / rawImage z j i (r j i) ≠ 0 := div_ne_zero ha hw

omit [Fintype ι] [Fintype ν] [DecidableEq ν] in
theorem incidence_scale {γ κ : Type*} (dC : ι → γ → Matrix (Fin 3) (Fin 4) K)
    (dx : κ → ν → Fin 2 → Fin 4 → K) (j : ι) (i : ν) (s : Fin 2) (q : IncCol ι γ κ) :
    incidence (chartRep r α z) (camOf z) (linesOf z) dC dx (j,i,s) q =
    (α j i / rawImage z j i (r j i)) *
      incidence (rawImage z) (camOf z) (linesOf z) dC dx (j,i,s) q := by
  cases q <;> simp [incidence, cameraBlock, worldBlock, chartRep, smul_dotProduct, mul_ite]

def derivMatrix {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (D : (A → K) →L[K] (B → K)) : Matrix B A K :=
  Matrix.of fun p q => D (Pi.single q 1) p

theorem derivMatrix_mulVec {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (D : (A → K) →L[K] (B → K)) (v : A → K) : derivMatrix D *ᵥ v = D v := by
  have e : ∑ q, v q • (Pi.single q 1 : A → K) = v := by
    ext a
    simp [Pi.single_apply, mul_ite]
  conv => rhs; rw [← e, map_sum]
  ext p
  simp [Matrix.mulVec, dotProduct, derivMatrix, mul_comm]

theorem imaging_matrix (h : ∀ j i, rawImage z j i (r j i) ≠ 0) :
    imageMatrix r (camOf z) (linesOf z) * derivMatrix (fderiv K (imaging r α) z) =
      -incidence (chartRep r α z) (camOf z) (linesOf z) (fun _ => rawCamera) rawWorld := by
  ext p q
  have e := imaging_equation r α z h (Pi.single q 1)
  rw [Matrix.mulVec_single_one] at e
  exact congrFun e p

variable {t : ℕ}
abbrev NormIndex (ι : Type*) (t : ℕ) := IncCol ι (Fin 11) (NormVar t)

def normLift (u : NormIndex ι t → K) : RawIndex ι (Fin (5+t)) → K :=
  Sum.elim (fun p => normCamera (fun g => u (.inl (p.1,g))) p.2.1 p.2.2)
    (fun p => normLines (fun k => u (.inr k)) p.1 p.2.1 p.2.2)

def normVariation : Matrix (RawIndex ι (Fin (5+t))) (NormIndex ι t) K :=
  variation (fun _ => normCameraDir) normWorldDir

theorem normLift_add (u v : NormIndex ι t → K) :
    normLift (u+v) = normLift u + normVariation *ᵥ v := by
  funext q
  rcases q with ⟨j,a,b⟩ | ⟨i,s,b⟩
  · have e := congrArg (fun M : Matrix (Fin 3) (Fin 4) K => M a b)
      (normCamera_add (fun g => u (.inl (j,g))) (fun g => v (.inl (j,g))))
    simpa [normLift, normVariation, variation, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, cameraVariation, ite_mul, Finset.sum_ite_irrel, Matrix.sum_apply,
      mul_comm] using! e
  · simpa [normLift, normVariation, variation, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      worldVariation, mul_comm] using!
      normLines_add (fun k => u (.inr k)) (fun k => v (.inr k)) i s b

variable [CompleteSpace K]

theorem normLift_deriv (u : NormIndex ι t → K) :
    HasFDerivAt normLift (Matrix.toLin' normVariation).toContinuousLinearMap u := by
  have e : normLift (ι := ι) (t := t) (K := K) =
      fun v => normLift (0 : NormIndex ι t → K) +
        (Matrix.toLin' normVariation).toContinuousLinearMap v := by
    funext v
    simpa using normLift_add 0 v
  rw [e]
  exact (ContinuousLinearMap.hasFDerivAt _).const_add _

theorem normImaging_matrix (r' : ι → Fin (5+t) → Fin 3) (α' : ι → Fin (5+t) → K)
    (u : NormIndex ι t → K) (h : ∀ j i, rawImage (normLift u) j i (r' j i) ≠ 0) :
    imageMatrix r' (camOf (normLift u)) (linesOf (normLift u)) *
      derivMatrix (fderiv K (imaging r' α' ∘ normLift) u) =
      -incidence (chartRep r' α' (normLift u)) (camOf (normLift u)) (linesOf (normLift u))
        (fun _ => normCameraDir) normWorldDir := by
  rw [((imaging_diff r' α' _ h).hasFDerivAt.comp u (normLift_deriv u)).fderiv,
    incidence_eq_mul_variation]
  ext p q
  have e := imaging_equation r' α' _ h (normVariation *ᵥ Pi.single q 1)
  conv at e => rhs; rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  exact congrFun e p

end Unlabeled
