module

public import Unlabeled.RealCert
public import Unlabeled.DegreeCount
public import Unlabeled.DegreeReal
public import Unlabeled.Extra
import Mathlib.Data.Finsupp.Encodable
public import Unlabeled.OpenBox
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! Proposition 19. We transport a regular solution over the field generated
by the two free images, then perturb the repeated image without restrictions. -/
@[expose] public noncomputable section
namespace Unlabeled.RealMatch
open RealCert Matrix Filter
open scoped Matrix Topology Classical MatrixGroups

abbrev V := Fin 3
abbrev I := Fin 9
abbrev Raw (K : Type) := V → I → V → K
abbrev Params (K : Type) := Fin 36 → K
abbrev Data (K : Type) [Field K] (n : ℕ) := OrderedData K n V
variable {K S : Type} [CommRing K] [CommRing S]
def send (f : K →+* S) (x : Raw K) : Raw S := fun j i => f ∘ x j i

def res (x : Raw K) (p : Params K) := residual (x 0) (x 1) (x 2) p
def D (x : Raw K) (p : Params K) := jac (x 0) (x 1) (x 2) p
def cam (p : Params K) : V → Matrix V (Fin 4) K :=
  ![(dualP 1 p)ᵀ,(dualQ 1 p)ᵀ,dualRᵀ]
def other (j : V) : V := if j = 1 then 0 else 1
def plane (x : Raw K) (p : Params K) (j : V) (i : I) :=
  (cam p j)ᵀ *ᵥ x j i

def stack (x : Raw K) (p : Params K) (j : V) (i : I) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of (Fin.snoc (α := fun _ => Fin 4 → K) (cam p j).row (plane x p (other j) i))

def late (l : Fin 5) : I := ⟨l.val+4,by omega⟩
def early (r : Fin 8) : I := ⟨r.val/2,by omega⟩
def axis (r : Fin 8) : V := ⟨r.val%2,by omega⟩
def B (x : Raw K) : Matrix (Fin 8) (Fin 8) K :=
  Matrix.of fun r => rowB (x 1 (early r)) (x 2 (early r)) (axis r)
def q (x : Raw K) (p : Params K) (i : I) : V → K :=
  fun j => (dualQ 1 p *ᵥ x 1 i) j.castSucc
def L (x : Raw K) (p : Params K) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of fun r => rowL (q x p (late r) ⨯₃ x 2 (late r)) (x 0 (late r))
def W (x : Raw K) (p : Params K) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of fun r => rowUV (alpha p (late r)) (x 0 (late r)) (x 1 (late r))
def delta (x : Raw K) (p : Params K) (i : I) :=
  q x p i 0 * x 2 i 2 - q x p i 2 * x 2 i 0

def safe (x : Raw K) (p : Params K) :=
  (∏ i, beta p i) * ∏ j, ∏ i, (stack x p j i).det
def tests (x : Raw K) (p : Params K) :=
  safe x p * (D x p).det * (B x).det * (L x p).det * (W x p).det *
    (∏ i, alpha p i * (dualQ 1 p *ᵥ x 1 i) 2 * (dualQ 1 p *ᵥ x 1 i) 3) *
    ((∏ l, delta x p (late l)) * ∏ i, x 2 i 2)
def Reg (x : Raw K) (p : Params K) := res x p = 0 ∧ tests x p ≠ 0

section Change
variable (f : K →+* S) (x : Raw K) (p : Params K)

theorem map_cam (j : V) : cam (f ∘ p) j = (cam p j).map f := by
  fin_cases j <;> simp [cam,Matrix.transpose_map,dualP_map,dualQ_map,dualR_map]

theorem map_stack (j : V) (i : I) :
    stack (send f x) (f ∘ p) j i = (stack x p j i).map f := by
  ext a b
  induction a using Fin.lastCases with
  | cast a => simp only [stack,of_apply,Matrix.map_apply,Fin.snoc_castSucc,map_cam]; rfl
  | last =>
    simp only [stack,of_apply,Matrix.map_apply,Fin.snoc_last]; simp [plane,map_cam,send,Matrix.mulVec,dotProduct]

theorem map_B : B (send f x) = (B x).map f := by
  ext a b
  fin_cases b <;> simp [B,rowB,weightB,send] <;> split <;> simp [*]

theorem map_L : L (send f x) (f ∘ p) = (L x p).map f := by
  have h (i : I) : q (send f x) (f ∘ p) i = f ∘ q x p i := by
    funext j
    simp [q,send,RingHom.map_mulVec,dualQ_map]
  ext a b
  fin_cases b <;> simp [L,h,← map_cross,rowL,send]

theorem map_W : W (send f x) (f ∘ p) = (W x p).map f := by
  ext a b
  fin_cases b <;> simp [W,rowUV,send,alpha]

theorem map_safe : safe (send f x) (f ∘ p) = f (safe x p) := by
  simp only [safe,map_mul,map_prod,beta,Function.comp_apply,map_stack,RingHom.map_det]
  rfl

theorem map_tests : tests (send f x) (f ∘ p) = f (tests x p) := by
  have h : D (send f x) (f ∘ p) = (D x p).map f := jac_map f _ _ _ _
  simp only [tests,map_safe,h,map_B,map_L,map_W,map_mul,map_prod,RingHom.map_det,delta,
    q,alpha,Function.comp_apply,map_sub,RingHom.map_mulVec,dualQ_map,map_one,send]
  rfl

theorem reg_map (hi : Function.Injective f) :
    Reg (send f x) (f ∘ p) ↔ Reg x p := by
  have he : res (send f x) (f ∘ p) = f ∘ res x p := funext (residual_map f _ _ _ _)
  have hz (a) : f a = 0 ↔ a = 0 := by rw [← map_zero f,hi.eq_iff]
  simp [Reg,he,map_tests,hz,funext_iff]
end Change

theorem stack_cert : ∀ j i, (stack img point j i).det ≠ 0 := by decide +kernel
theorem delta_cert : ∀ l, delta img point (late l) ≠ 0 := by decide +kernel
theorem z_cert : ∀ i, img 2 i 2 ≠ 0 := by decide +kernel

theorem test_cert : tests img point ≠ 0 := by
  have hL : L img point = sysL := by
    have he : ∀ i, q img point i = imgY i := by decide +kernel
    unfold L
    simp only [he]
    rfl
  unfold tests safe
  rw [hL,show B img = sysB from rfl,show W img point = sysUV from rfl,
    show D img point = jac imgX imgY imgZ point from rfl,det_jac,det_sysB,det_sysL,det_sysUV]
  have h (i : I) : alpha point i * (dualQ 1 point *ᵥ img 1 i) 2 *
      (dualQ 1 point *ᵥ img 1 i) 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (nondegenerate i).1
      ((nondegenerate i).2.2.1.trans_ne one_ne_zero)) (nondegenerate i).2.2.2.1
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (nondegenerate i).2.1)
      (Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun i _ => stack_cert j i))
    (by decide)) (by decide)) (by decide)) (by decide)) (Finset.prod_ne_zero_iff.mpr fun i _ => h i))
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => delta_cert i)
        (Finset.prod_ne_zero_iff.mpr fun i _ => z_cert i))

def base := send (Int.castRingHom ℝ) img
def seed := RealCert.cast ℝ point
theorem initial : Reg base seed :=
  (reg_map (Int.castRingHom ℝ) img point (Int.cast_injective)).2
    ⟨funext residual_point,test_cert⟩


section IFT
open MvPolynomial
abbrev Pair := Raw ℝ × Params ℝ
abbrev Vars := (V × I × V) ⊕ Fin 36
def vec (u : Pair) : Vars → ℝ := Sum.elim (fun i => u.1 i.1 i.2.1 i.2.2) u.2
def varsX : Raw (MvPolynomial Vars ℝ) := fun j i k => X (.inl (j,i,k))
def varsP : Params (MvPolynomial Vars ℝ) := fun i => X (.inr i)
theorem evX (u : Pair) : send (eval (vec u)) varsX = u.1 := by
  funext j i k
  simp [send,varsX,vec]
theorem evP (u : Pair) : eval (vec u) ∘ varsP = u.2 := by
  funext j
  simp [varsP,vec]

theorem smooth (p : MvPolynomial Vars ℝ) :
    ContDiff ℝ 1 (fun u : Pair => eval (vec u) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    apply hp.mul
    cases i <;> simp only [vec,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

theorem test_cont : Continuous (fun u : Pair => tests u.1 u.2) := by
  have h := (smooth (tests varsX varsP)).continuous
  simpa only [← map_tests,evX,evP] using h

def total (u : Pair) := res u.1 u.2
theorem total_smooth : ContDiff ℝ 1 total := by
  refine contDiff_pi.mpr fun i => ?_
  have he (u : Pair) : eval (vec u) (res varsX varsP i) = total u i := by
    rw [← show res (send (eval (vec u)) varsX) (eval (vec u) ∘ varsP) i = eval (vec u) (res varsX varsP i) from
      residual_map (eval (vec u)) (varsX 0) (varsX 1) (varsX 2) varsP i,evX,evP]
    rfl
  simpa only [he] using smooth (res varsX varsP i)

variable {x : Raw ℝ} {p : Params ℝ}

theorem Reg.jac_ne (h : Reg x p) : (D x p).det ≠ 0 := by
  have e := h.2
  simp only [tests,ne_eq,mul_eq_zero,not_or] at e
  exact e.1.1.1.1.1.2

def graph (u : Pair) : Pair := (u.1,total u)
theorem local_lift (h : Reg x p) : ∀ᶠ y in 𝓝 x, ∃ b, Reg y b := by
  let a := (x,p)
  let T := fderiv ℝ total a
  have ht : HasStrictFDerivAt total T a :=
    total_smooth.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
  have hg := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := a)).prodMk ht
  have he (v : Params ℝ) : T (0,v) = D x p *ᵥ v := by
    have hh := ht.comp p ((hasStrictFDerivAt_const (𝕜 := ℝ) x p).prodMk
      (hasStrictFDerivAt_id (𝕜 := ℝ) p))
    have eq := hh.hasFDerivAt.unique (hasStrictFDerivAt_residual (x 0) (x 1) (x 2) p).hasFDerivAt
    rw [D,jac_mulVec]
    exact DFunLike.congr_fun eq v
  have hs : Function.Surjective ((ContinuousLinearMap.fst ℝ (Raw ℝ) (Params ℝ)).prod T) := by
    rintro ⟨u,v⟩
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h.jac_ne)
    obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (v - T (u,0))
    refine ⟨(u,w),Prod.ext rfl ?_⟩
    change T (u,w) = v
    rw [show (u,w) = (u,(0 : Params ℝ)) + ((0 : Raw ℝ),w) by simp,map_add,he,hw,add_sub_cancel]
  have hh : Filter.map graph (𝓝 a) = 𝓝 (x,0) := by
    have heq : graph a = (x,0) := Prod.ext rfl h.1
    rw [← heq]
    exact hg.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)
  let U := {u : Pair | tests u.1 u.2 ≠ 0}
  have hm : graph '' U ∈ 𝓝 (x,(0 : Params ℝ)) := by
    rw [← hh,Filter.mem_map]
    exact Filter.mem_of_superset (test_cont.continuousAt.eventually_ne h.2)
      (Set.subset_preimage_image _ _)
  have htend : Tendsto (fun y : Raw ℝ => (y,(0 : Params ℝ))) (𝓝 x) (𝓝 (x,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [htend hm] with y hy
  obtain ⟨⟨z,b⟩,hz,heq⟩ := hy
  obtain ⟨rfl,eq⟩ := Prod.mk.inj heq
  exact ⟨b,eq,hz⟩
end IFT


section Rational
variable {x : Raw ℝ} {p : Params ℝ}

theorem Reg.parts (h : Reg x p) :
    (safe x p ≠ 0 ∧ (D x p).det ≠ 0) ∧
    (B x).det ≠ 0 ∧ (L x p).det ≠ 0 ∧ (W x p).det ≠ 0 ∧
    (∀ i, (alpha p i ≠ 0 ∧ (dualQ 1 p *ᵥ x 1 i) 2 ≠ 0) ∧ (dualQ 1 p *ᵥ x 1 i) 3 ≠ 0) ∧
    (∀ l, delta x p (late l) ≠ 0) ∧ ∀ i, x 2 i 2 ≠ 0 := by
  have e := h.2
  simp only [tests,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const] at e
  exact ⟨e.1.1.1.1.1,e.1.1.1.1.2,e.1.1.1.2,e.1.1.2,e.1.2,e.2⟩

theorem Reg.eqn (h : Reg x p) (i : I) (k : Fin 4) :
    (dualP 1 p *ᵥ x 0 i) k =
      alpha p i * (dualQ 1 p *ᵥ x 1 i) k + beta p i * (dualR *ᵥ x 2 i) k := by
  let t : Fin 36 := ⟨4*i.val+k.val,by omega⟩
  have e := congrFun h.1 t
  have h1 : track t = i := Fin.ext (by simp [track,t]; omega)
  have h2 : coord t = k := Fin.ext (by simp [coord,t])
  simp only [res,RealCert.residual,h1,h2,Pi.zero_apply] at e
  linear_combination e

def ls (x : Raw ℝ) (p : Params ℝ) (i : I) : V → ℝ :=
  fun j => (dualP 1 p *ᵥ x 0 i) j.castSucc

theorem Reg.front (h : Reg x p) (i : I) :
    ls x p i = alpha p i • q x p i + beta p i • x 2 i := by
  funext j
  have e := h.eqn i j.castSucc
  have he : (dualR *ᵥ x 2 i) j.castSucc = x 2 i j := by
    fin_cases j <;> simp [dualR,mulVec,dotProduct,Fin.sum_univ_three]
  rw [he] at e
  exact e

theorem Reg.last (h : Reg x p) (i : I) :
    (dualP 1 p *ᵥ x 0 i) 3 = alpha p i * (dualQ 1 p *ᵥ x 1 i) 3 := by
  have he : (dualR *ᵥ x 2 i) 3 = 0 := by simp [dualR,mulVec,dotProduct,Fin.sum_univ_three]
  rw [h.eqn i 3,he,mul_zero,add_zero]

variable (E : IntermediateField ℚ ℝ)
theorem solve_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (hd : A.det ≠ 0) (ha : ∀ i j, A i j ∈ E) (hb : ∀ i, (A *ᵥ v) i ∈ E) :
    ∀ j, v j ∈ E := by
  let M : Matrix (Fin n) (Fin n) E := Matrix.of fun i j => ⟨_,ha i j⟩
  let b : Fin n → E := fun i => ⟨_,hb i⟩
  let f : E →+* ℝ := E.subtype
  have H : M.det ≠ 0 := by
    intro he
    have e := f.map_det M
    rw [he,map_zero] at e
    exact hd e.symm
  obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr H)) b
  have eq : f ∘ u = v := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd))
    funext i
    exact (f.map_mulVec M u i).symm.trans (congrArg (fun w => f (w i)) hu)
  rw [← eq]
  exact fun j => (u j).property

def Inside (x : Raw ℝ) := ∀ j i k, x j i k ∈ E
def Repeat (x : Raw ℝ) := ∀ i : I, i.val < 4 → x 0 i = ![0,0,1]

theorem recover_B (h : Reg x p) (hx : Inside E x) (hr : Repeat x) :
    ∀ i : Fin 36, 7 ≤ i.val → i.val ≤ 14 → p i ∈ E := by
  let v := ![p 7,p 8,p 9,p 10,p 11,p 12,p 13,p 14]
  have hw (i j k) : weightB (x 2 i) j k ∈ E := by
    unfold weightB
    exact E.sub_mem (by split <;> first | apply hx | exact E.zero_mem)
      (by split <;> first | apply hx | exact E.zero_mem)
  have ha (i j) : B x i j ∈ E := by
    fin_cases j <;> exact E.mul_mem (hw _ _ _) (hx _ _ _)
  have hb (r) : (B x *ᵥ v) r ∈ E := by
    let i := early r
    have he (j : V) : alpha p i * q x p i j + beta p i * x 2 i j = 0 := by
      change (alpha p i • q x p i + beta p i • x 2 i) j = 0
      rw [← h.front,ls,hr i (by unfold i early; simp; omega)]
      fin_cases j <;> simp [dualP,mulVec,dotProduct,Fin.sum_univ_three]
    have hz : x 2 i 2 * q x p i (axis r) - x 2 i (axis r) * q x p i 2 = 0 := by
      apply (mul_eq_zero.mp (show alpha p i * _ = 0 from ?_)).resolve_left
        (h.parts.2.2.2.2.1 i).1.1
      linear_combination (x 2 i 2) * he (axis r) - (x 2 i (axis r)) * he 2
    have H : (B x *ᵥ v) r + weightB (x 2 i) (axis r) 0 * x 1 i 0 = 0 :=
      (rowB_dotProduct _ _ _ p).trans hz
    rw [eq_neg_of_add_eq_zero_left H]
    exact E.neg_mem (E.mul_mem (hw _ _ _) (hx _ _ _))
  have hv := solve_mem E _ _ h.parts.2.1 ha hb
  intro i hi hj
  obtain ⟨k,hk⟩ : ∃ k : Fin 8, (fun l : Fin 8 => (⟨l.val + 7,by omega⟩ : Fin 36)) k = i :=
    ⟨⟨i.val-7,by omega⟩,Fin.ext (by simp;omega)⟩
  rw [← hk]
  have H : ∀ j : Fin 8, v j = p ⟨j.val+7,by omega⟩ := by intro j; fin_cases j <;> rfl
  exact H k ▸ hv k

theorem recover_L (h : Reg x p) (hx : Inside E x)
    (hq : ∀ i j, q x p i j ∈ E) : ∀ i : Fin 36, i.val ≤ 4 → p i ∈ E := by
  let m (i : I) := q x p i ⨯₃ x 2 i
  have hm (i j) : m i j ∈ E := by
    fin_cases j <;> simp only [m,cross_apply] <;>
      exact E.sub_mem (E.mul_mem (hq _ _) (hx _ _ _)) (E.mul_mem (hq _ _) (hx _ _ _))
  let v := ![p 0,p 1,p 2,p 3,p 4]
  have ha (i j) : L x p i j ∈ E := by
    fin_cases j <;> exact E.mul_mem (hm _ _) (hx _ _ _)
  have hb (r) : (L x p *ᵥ v) r ∈ E := by
    let i := late r
    have hz : m i ⬝ᵥ ls x p i = 0 := by
      rw [h.front,dotProduct_comm,add_dotProduct,smul_dotProduct,smul_dotProduct]
      simp [m,dot_self_cross,dot_cross_self]
    have H : (L x p *ᵥ v) r + m i 0 * x 0 i 0 = 0 :=
      (rowL_dotProduct _ _ p).trans hz
    rw [eq_neg_of_add_eq_zero_left H]
    exact E.neg_mem (E.mul_mem (hm _ _) (hx _ _ _))
  have hv := solve_mem E _ _ h.parts.2.2.1 ha hb
  intro i hi
  let k : Fin 5 := ⟨i.val,by omega⟩
  have he : v k = p i := by
    have hh : ∀ j : Fin 5, v j = p (j.castLE (by decide)) := by intro j; fin_cases j <;> rfl
    exact hh k
  exact he ▸ hv k


theorem recover_all (h : Reg x p) (hx : Inside E x) (hr : Repeat x) : ∀ i, p i ∈ E := by
  have hB := recover_B E h hx hr
  have hq (i j) : q x p i j ∈ E := by
    fin_cases j <;> simp [q,dualQ,mulVec,dotProduct,Fin.sum_univ_three] <;>
      repeat' first | apply E.add_mem | apply E.mul_mem | apply hx | exact hB _ (by decide) (by decide)
  have hL := recover_L E h hx hq
  have hs (i j) : ls x p i j ∈ E := by
    fin_cases j <;> simp [ls,dualP,mulVec,dotProduct,Fin.sum_univ_three] <;>
      repeat' first | apply E.add_mem | apply E.mul_mem | apply hx | exact hL _ (by decide)
  have ha (r) : alpha p (late r) ∈ E := by
    let i := late r
    have H : alpha p i =
        (ls x p i 0 * x 2 i 2 - ls x p i 2 * x 2 i 0) / delta x p i := by
      apply (eq_div_iff (h.parts.2.2.2.2.2.1 r)).2
      rw [h.front]
      simp only [delta,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [show late r = i from rfl,H]
    exact E.div_mem (E.sub_mem (E.mul_mem (hs _ _) (hx _ _ _)) (E.mul_mem (hs _ _) (hx _ _ _)))
      (E.sub_mem (E.mul_mem (hq _ _) (hx _ _ _)) (E.mul_mem (hq _ _) (hx _ _ _)))
  let v := ![p 5,p 6,p 15,p 16,p 17]
  have hw (r j) : W x p r j ∈ E := by
    fin_cases j <;> first | exact hx _ _ _ | exact E.mul_mem (E.neg_mem (ha _)) (hx _ _ _)
  have hb (r) : (W x p *ᵥ v) r ∈ E := by
    have H : (W x p *ᵥ v) r + x 0 (late r) 2 = 0 :=
      (rowUV_dotProduct _ _ _ p).trans (sub_eq_zero.mpr (h.last (late r)))
    rw [eq_neg_of_add_eq_zero_left H]
    exact E.neg_mem (hx _ _ _)
  have hv := solve_mem E _ _ h.parts.2.2.2.1 hw hb
  have ha' (i) : alpha p i ∈ E := by
    have H : alpha p i = (dualP 1 p *ᵥ x 0 i) 3 / (dualQ 1 p *ᵥ x 1 i) 3 :=
      (eq_div_iff (h.parts.2.2.2.2.1 i).2).2 (h.last i).symm
    rw [H]
    apply E.div_mem
    · simp [dualP,mulVec,dotProduct,Fin.sum_univ_three]
      exact E.add_mem (E.add_mem (E.mul_mem (hv 0) (hx _ _ _))
        (E.mul_mem (hv 1) (hx _ _ _))) (hx _ _ _)
    · simp [dualQ,mulVec,dotProduct,Fin.sum_univ_three]
      exact E.add_mem (E.add_mem (E.mul_mem (hv 2) (hx _ _ _))
        (E.mul_mem (hv 3) (hx _ _ _))) (E.mul_mem (hv 4) (hx _ _ _))
  have hb' (i) : beta p i ∈ E := by
    let j : V := 2
    have hj : x 2 i j ≠ 0 := h.parts.2.2.2.2.2.2 i
    have eq : beta p i = (ls x p i j - alpha p i * q x p i j) / x 2 i j := by
      apply (eq_div_iff hj).2
      rw [h.front]
      simp [add_comm]
    rw [eq]
    exact E.div_mem (E.sub_mem (hs _ _) (E.mul_mem (ha' _) (hq _ _))) (hx _ _ _)
  intro j
  by_cases hj : j.val < 18
  · by_cases h1 : j.val ≤ 4
    · exact hL j h1
    by_cases h2 : 7 ≤ j.val ∧ j.val ≤ 14
    · exact hB j h2.1 h2.2
    have : j = 5 ∨ j = 6 ∨ j = 15 ∨ j = 16 ∨ j = 17 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact hv 0
    · exact hv 1
    · exact hv 2
    · exact hv 3
    · exact hv 4
  let i : I := ⟨(j.val-18)/2,by omega⟩
  have he : j = ⟨18+2*i.val,by omega⟩ ∨ j = ⟨19+2*i.val,by omega⟩ := by
    simp [Fin.ext_iff,i]; omega
  rcases he with e|e
  · rw [e]; exact ha' i
  · rw [e]; exact hb' i
end Rational

section Permutations
open MvPolynomial
abbrev Free := V × I × V
abbrev Order (n : ℕ) := V → LinePerm n
def perm {n} (τ : Order n) (u : V → Fin n → V → ℝ) : V → Fin n → V → ℝ :=
  fun j i => u j (τ j i)
def repeated (u : Free → ℝ) : Raw ℝ :=
  fun j i k => if j = 0 then base 0 i k else u (j,i,k)

theorem dense_independent {σ : Type} [Fintype σ] : Dense {u : σ → ℝ | AlgebraicIndependent ℚ u} := by
  let T := {p : MvPolynomial σ ℚ // p ≠ 0}
  have : Countable (MvPolynomial σ ℚ) := Function.Injective.countable
    (f := (AddMonoidAlgebra.coeff : MvPolynomial σ ℚ → (σ →₀ ℕ) →₀ ℚ)) AddMonoidAlgebra.coeff_injective
  let f := MvPolynomial.map (σ := σ) (algebraMap ℚ ℝ)
  let A (p : T) := {u : σ → ℝ | eval u (f p.val) ≠ 0}
  have hd (p : T) : Dense (A p) := by
    apply dense_iff_inter_open.mpr
    intro U ho hn
    have hp : f p.val ≠ 0 := fun he => p.property
      ((MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective) (he.trans (map_zero f).symm))
    obtain ⟨u,hu,he⟩ := OpenBox.exists_eval_ne_zero_of_open_real ho hn hp
    exact ⟨u,hu,he⟩
  refine (dense_iInter_of_isOpen (f := A) (fun p => OpenBox.isOpen_setOf_eval_ne_zero (f p.val)) hd).mono ?_
  intro u hu
  change AlgebraicIndependent ℚ u
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hn
  apply Set.mem_iInter.mp hu (⟨p,hn⟩ : T)
  change eval u (MvPolynomial.map (algebraMap ℚ ℝ) p) = 0
  rw [eval_map]
  exact hp

def move (τ : Order 9) (a : Free) : Free := (a.1,τ a.1 a.2.1,a.2.2)
theorem move_inj (τ : Order 9) : Function.Injective (move τ) := by
  rintro ⟨j,i,l⟩ ⟨k,b,c⟩ he
  simp [move] at he
  obtain ⟨rfl,h,rfl⟩ := he
  simp_all

theorem rename_field {k : Type} [Field k] [Algebra k ℝ] {u : Free → ℝ}
    (hu : AlgebraicIndependent k u) (τ : Order 9) :
    ∃ f : IntermediateField.adjoin k (Set.range u) →+* ℝ, ∀ i : Free,
      f ⟨u i,IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩ = u (move τ i) := by
  let E := IntermediateField.adjoin k (Set.range u)
  let w : Free → E := fun i => ⟨u i,IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  have hw := hu.comp _ (move_inj τ)
  let F := IntermediateField.adjoin k (Set.range (u ∘ move τ))
  let f : E →+* ℝ := F.subtype.comp (hu.aevalEquivField.symm.trans hw.aevalEquivField).toRingEquiv.toRingHom
  refine ⟨f,fun i => ?_⟩
  change f (w i) = _
  ·
    let z := algebraMap (MvPolynomial Free k) (FractionRing (MvPolynomial Free k)) (X i)
    have h : w i = hu.aevalEquivField z := by
      apply Subtype.ext
      rw [show z = _ from rfl,hu.aevalEquivField_algebraMap_apply_coe,aeval_X]
    rw [h]
    change (hw.aevalEquivField (hu.aevalEquivField.symm (hu.aevalEquivField z)) : ℝ) = _
    rw [AlgEquiv.symm_apply_apply]
    exact (hw.aevalEquivField_algebraMap_apply_coe (X i)).trans (aeval_X _ _)
theorem transport {u : Free → ℝ} (hu : AlgebraicIndependent ℚ u)
    {p : Params ℝ} (hp : Reg (repeated u) p) (τ : Order 9) (hτ : τ 0 = 1) :
    ∃ b, Reg (perm τ (repeated u)) b := by
  let E := IntermediateField.adjoin ℚ (Set.range u)
  let w : Free → E := fun i => ⟨u i,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  obtain ⟨f,hf⟩ := rename_field hu τ
  change ∀ i, f (w i) = _ at hf
  let y : Raw E := fun j i k => if j = 0 then (img 0 i k : E) else w (j,i,k)
  have hy : send E.subtype y = repeated u := by
    funext j i k
    by_cases h : j = 0
    · simp [h,y,send,repeated,base]
    · simp [h,y,send,repeated,w]; rfl
  have he : send f y = perm τ (repeated u) := by
    funext j i k
    by_cases h : j = 0
    · simp [h,y,send,repeated,base,perm,hτ]
    · simp [h,y,send,repeated,perm,hf,move]
  have hr : Repeat (repeated u) := by
    intro i hi
    funext k
    fin_cases k <;> simp [repeated,base,send,img,imgX,hi]
  have hx : Inside E (repeated u) := by
    rw [← hy]
    exact fun j i k => (y j i k).property
  let a : Params E := fun j => ⟨_,recover_all E hp hx hr j⟩
  refine ⟨f ∘ a,?_⟩
  rw [← he,reg_map _ _ _ f.injective,← reg_map E.subtype y a (Subfield.subtype_injective _),hy]
  exact hp

theorem all_near :
    ∃ U : Set (Raw ℝ), IsOpen U ∧ (∃ x ∈ U, ∀ j i, x j i 2 ≠ 0) ∧
      ∀ x ∈ U, ∀ τ : Order 9, τ 0 = 1 → ∃ p, Reg (perm τ x) p := by
  let u : Free → ℝ := fun a => base a.1 a.2.1 a.2.2
  have he : repeated u = base := by
    funext j i k
    by_cases h : j = 0 <;> simp [repeated,h,u]
  have ht : Continuous repeated := by
    refine continuous_pi fun j => continuous_pi fun i => continuous_pi fun k => ?_
    by_cases h : j = 0 <;> simp [repeated,h] <;> fun_prop
  have h := ht.continuousAt (x := u)
  rw [ContinuousAt,he] at h
  obtain ⟨W,hw,ho,hu⟩ := mem_nhds_iff.mp (h (local_lift initial))
  obtain ⟨v,hv,ha⟩ := (dense_independent (σ := Free)).inter_open_nonempty W ho ⟨u,hu⟩
  obtain ⟨p,hp⟩ := hw hv
  have H : ∀ᶠ x in 𝓝 (repeated v), ∀ τ : Order 9, τ 0 = 1 → ∃ b, Reg (perm τ x) b := by
    refine eventually_all.2 fun τ => eventually_all.2 fun hτ => ?_
    obtain ⟨b,hb⟩ := transport ha hp τ hτ
    have hc : Continuous (perm τ) := by unfold perm; fun_prop
    exact hc.continuousAt.eventually (local_lift hb)
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp H
  refine ⟨U,ho,⟨_,hu,?_⟩,fun _ hx => hU hx⟩
  intro j i
  by_cases e : j = 0
  · have hn : ∀ l : I, img 0 l 2 ≠ 0 := by decide +kernel
    simp only [repeated,e,ite_true]
    exact (map_ne_zero_iff _ Int.cast_injective).mpr (hn i)
  · simp only [repeated,e,ite_false]
    exact AlgebraicIndependent.ne_zero ha _
end Permutations


section Geometry
variable {x : Raw ℝ} {p : Params ℝ}
theorem Reg.stack_ne (h : Reg x p) (j : V) (i : I) : (stack x p j i).det ≠ 0 := by
  have e := h.parts.1.1
  rw [safe,mul_ne_zero_iff] at e
  exact Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp e.2 j (Finset.mem_univ _)) i
    (Finset.mem_univ _)

theorem Reg.rank (h : Reg x p) (j : V) : (cam p j).rank = 3 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (h.stack_ne j 0))
  apply (Matrix.mulVec_surjective_iff_rank_eq_card.1 ?_).trans (Fintype.card_fin 3)
  intro y
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu
    (Fin.snoc (α := fun _ => ℝ) y 0)
  refine ⟨v,funext fun i => ?_⟩
  have e := congrFun hv i.castSucc
  simp only [stack,mulVec,of_apply,Fin.snoc_castSucc] at e
  exact e

def cameras (h : Reg x p) (j : V) := Camera.mk' _ (h.rank j)

theorem Reg.clear (h : Reg x p) (j : V) (i : I) {v : Fin 4 → ℝ}
    (hv : v ∈ (cameras h j).center) (he : plane x p (other j) i ⬝ᵥ v = 0) : v = 0 := by
  rw [cameras,Camera.center_mk',LinearMap.mem_ker,mulVecLin_apply] at hv
  apply Matrix.eq_zero_of_mulVec_eq_zero (h.stack_ne j i)
  funext a
  induction a using Fin.lastCases with
  | cast a =>
    simp only [stack,mulVec,of_apply,Fin.snoc_castSucc]
    exact congrFun hv a
  | last =>
    simp only [stack,mulVec,of_apply,Fin.snoc_last]
    exact he

def Represents {n} (u : V → Fin n → V → ℝ) (y : Data ℝ n) :=
  ∀ j i, ∃ h : u j i ≠ 0, y j i = Projectivization.mk ℝ _ h

theorem Reg.lift (h : Reg x p) {y : Data ℝ 9} (hy : Represents x y)
    (hi : ∀ j, Function.Injective (y j)) :
    ∃ s : Bundle.Nine ℝ, s.ordered = y := by
  have H (j : V) (i : I) (v : Fin 4 → ℝ) :
      v ∈ backproj (cameras h j) (y j i) ↔ plane x p j i ⬝ᵥ v = 0 := by
    obtain ⟨_,e⟩ := hy j i
    rw [e,cameras,backproj_mk]
    rfl
  have avoid (j : V) (i : I) :
      ¬ (cameras h j).center ≤ backproj (cameras h (other j)) (y (other j) i) := by
    intro he
    have hz : (cameras h j).center = ⊥ := eq_bot_iff.2 fun v hv =>
      h.clear j i hv ((H _ _ _).1 (he hv))
    have hc := (cameras h j).finrank_center
    rw [hz,finrank_bot] at hc
    omega
  have lift (i : I) : ∃ A : Line ℝ, ∀ j, ∃ hv : Visible (cameras h j) A,
      imageLine _ _ hv = y j i := by
    obtain ⟨A,⟨h0,h1,e0,e1⟩,_⟩ := existsUnique_line_of_distinct_centers
      (c₁ := cameras h 0) (c₂ := cameras h 1) (x₁ := y 0 i) (x₂ := y 1 i)
      (avoid 1 i) (avoid 0 i)
    have a0 (v) (hv : v ∈ A.space) := (H 0 i v).1 ((imageLine_eq_iff_le_backproj h0 _).1 e0 hv)
    have a1 (v) (hv : v ∈ A.space) := (H 1 i v).1 ((imageLine_eq_iff_le_backproj h1 _).1 e1 hv)
    have h2 : Visible (cameras h 2) A := by
      rw [visible_iff_disjoint_center,disjoint_iff]
      exact eq_bot_iff.2 fun v hv => h.clear 2 i hv.2 (a1 v hv.1)
    refine ⟨A,fun j => ?_⟩
    fin_cases j
    · exact ⟨h0,e0⟩
    · exact ⟨h1,e1⟩
    refine ⟨h2,(imageLine_eq_iff_le_backproj h2 _).2 fun v hv => (H _ _ _).2 ?_⟩
    have e : plane x p 0 i = alpha p i • plane x p 1 i + beta p i • plane x p 2 i :=
      funext (h.eqn i)
    have a := a0 v hv
    rw [e,add_dotProduct,smul_dotProduct,smul_dotProduct,a1 v hv,smul_zero,zero_add,
      smul_eq_mul] at a
    have hb := h.parts.1.1
    rw [safe,mul_ne_zero_iff] at hb
    exact (mul_eq_zero.mp a).resolve_left (Finset.prod_ne_zero_iff.mp hb.1 i (Finset.mem_univ _))
  choose w hw using lift
  choose hv he using hw
  exact ⟨⟨w,cameras h,fun j => ⟨fun i => hv i j,fun a b e =>
    hi j ((he a j).symm.trans (e.trans (he b j)))⟩⟩,funext fun j => funext fun i => he i j⟩
end Geometry


section Parity
open Bundle DegreeReal
open scoped LinearAlgebra.Projectivization

def RegularData (y : Data ℂ 9) :=
  DegreeCount.Common y ∧ ∀ s : Nine ℂ, s.ordered = y → Extra.Rigid s

theorem generic_regular :
    GenericOn (imageAtlas ℂ 9 V).topology
      {x | ∀ τ : Order 9, RegularData (relabel τ x)} Set.univ := by
  let U := Scene.toSource '' {s : Nine ℂ | Extra.Rigid s}
  have hi : IsPGLInvariant U := by
    apply isPGLInvariant_image_toSource_iff.mpr
    intro g s hs j d hd he
    have aux (w : World ℂ 9) (d : Camera ℂ) (u : Valid d w) (e : w = s.world)
        (ho : u.observation = s.observation j) : d = s.camera j := by
      subst w
      exact hs j d u ho
    exact inv_smul_eq_iff.mp (aux _ _ (hd.smul g⁻¹)
      (by rw [Scene.smul_world,inv_smul_smul])
      (by rw [hd.observation_smul,he,Scene.observation_smul]))
  have hu : GenericOn (sourceAtlas ℂ 9 V).topology U (validSet ℂ 9 V) := by
    refine (Extra.generic_rigid (n := 9) (by decide) 3).mono ?_
    rintro _ ⟨⟨s,rfl⟩,hs⟩
    exact ⟨s,hs s rfl,rfl⟩
  have ha := Extra.generic_all_lifts (n := 9) (k := 3) (by decide) (by decide)
    (by decide) DegreeCount.dominant (isPGLInvariant_validSet.inter hi) hu
  let := (imageAtlas ℂ 9 V).topology
  have ir := isIrreducible_orderedData (F := ℂ) 9 V
  have hc := GenericOn.iInter ir fun τ : Order 9 =>
    DegreeCount.generic_common.preimage_of_dominant (continuous_relabel τ) (Set.subset_univ _)
      (fun x _ => subset_closure ⟨relabel τ⁻¹ x,trivial,by
        rw [← relabel_mul,inv_mul_cancel]; rfl⟩)
  refine (ha.inter ir hc).mono ?_
  intro x hx τ
  refine ⟨Set.mem_iInter.mp hx.2.2 τ,fun s hs => ?_⟩
  obtain ⟨t,ht,he⟩ := (hx.2.1 τ).2 s hs
  exact Scene.toSource_injective he ▸ ht

theorem camera_injective : Function.Injective DegreeReal.camera := by
  intro a b he
  obtain ⟨z,hz⟩ := (Camera.mk'_eq_iff (rank_inc a) (rank_inc b)).1 he
  have hb : b.matrix ≠ 0 := b.point.rep_ne_zero
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show b.matrix.row ≠ 0 from hb)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  have e (k l) : z.val * inc (b.matrix k l) = inc (a.matrix k l) :=
    congrFun (congrFun hz k) l
  let u := a.matrix i j / b.matrix i j
  have eu : inc u = z.val := by
    unfold u
    rw [map_div₀,← e,mul_div_cancel_right₀ _ ((map_ne_zero inc).mpr (show b.matrix i j ≠ 0 from hj))]
  have hn : u ≠ 0 := fun h => z.ne_zero (eu.symm.trans (by rw [h,map_zero]))
  refine a.mk'_matrix.symm.trans (Eq.trans ((Camera.mk'_eq_iff _ _).2
    ⟨Units.mk0 u hn,?_⟩) b.mk'_matrix)
  ext k l
  apply inc.injective
  change inc (u * b.matrix k l) = _
  rw [map_mul,eu,e]

open Projectivization
open Transfer (V4)
private theorem map_vec (p : Camera ℝ) (v : V4 ℝ) :
    p.matrix.map inc *ᵥ (inc ∘ v) = row inc (p.matrix *ᵥ v) :=
  funext fun i => (inc.map_mulVec p.matrix v i).symm
private theorem complex_line (L : Line ℝ) :
    ∃ L' : Line ℂ, ∀ (p : Camera ℝ) (hv : Visible p L),
      ∃ hv' : Visible (DegreeReal.camera p) L', imageLine (DegreeReal.camera p) L' hv' = line inc (imageLine p L hv) := by
  obtain ⟨d,z,hz⟩ := (lineAtlas ℝ).cover L
  subst L
  let x := lineU d z
  let y := lineV d z
  have hw : (lineChart d z).IsBasis x y := lineChart_isBasis _ _
  have hw' : (lineChart d (inc ∘ z)).IsBasis (inc ∘ x) (inc ∘ y) := by
    unfold x y
    rw [map_lineU,map_lineV]
    exact lineChart_isBasis _ _
  refine ⟨lineChart d (inc ∘ z),fun p hv => ?_⟩
  have e : imageVec (p.matrix.map inc) (inc ∘ x) (inc ∘ y) =
      row inc (imageVec p.matrix x y) := by
    rw [imageVec,map_vec,map_vec]
    exact (map_cross inc _ _).symm
  have hv₀ : Visible (Camera.mk' _ p.rank_matrix) (lineChart d z) := by
    rw [p.mk'_matrix]; exact hv
  have hn := (visible_mk'_iff _ hw).mp hv₀
  have hv' := (visible_mk'_iff (rank_inc p) hw').mpr (e.trans_ne (row_ne inc hn))
  refine ⟨hv',?_⟩
  have hreal : imageLine p (lineChart d z) hv = mk ℝ _ hn := by
    have aux (q : Camera ℝ) (hq : q = p) (v : Visible q (lineChart d z)) :
        imageLine p (lineChart d z) hv = imageLine q (lineChart d z) v := by subst q; rfl
    exact (aux _ p.mk'_matrix hv₀).trans (imageLine_mk p.rank_matrix hw hv₀)
  change imageLine (Camera.mk' _ (rank_inc p)) _ hv' = line inc (imageLine p (lineChart d z) hv)
  rw [imageLine_mk _ hw',hreal,line_mk]
  exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by rw [one_smul,e]⟩

theorem rigid_real {s : Nine ℝ} (h : RegularData (complexInput s.ordered))
    (j : V) (d : Camera ℝ) (u : Valid d s.world) (ho : u.observation = s.observation j) :
    d = s.camera j := by
  choose w hw using fun i => complex_line (s.world i)
  choose v e using fun j i => hw i (s.camera j) ((s.valid j).visible i)
  have hv (l) : Valid (DegreeReal.camera (s.camera l)) w :=
    ⟨v l,fun i k he => (h.1.result.1.1 l).1 ((e l i).symm.trans (he.trans (e l k)))⟩
  let t : Nine ℂ := ⟨w,_,hv⟩
  have ht : t.ordered = complexInput s.ordered := funext fun l => funext (e l)
  obtain ⟨σ,hσ,_⟩ := ((s.valid j).observation_eq_iff u).1 ho
  choose vd ed using fun i => hw i d (u.visible i)
  have E (i) : imageLine _ _ (vd i) = t.ordered j (σ i) :=
    (ed i).trans ((congrArg (line inc) (hσ i)).trans (congrFun (congrFun ht j) (σ i)).symm)
  let ud : Valid (DegreeReal.camera d) t.world :=
    ⟨vd,fun a b he => σ.injective ((t.valid j).ordered_injective
      ((E a).symm.trans (he.trans (E b))))⟩
  apply camera_injective
  apply h.2 t ht j _ ud
  apply ((t.valid j).observation_eq_iff ud).2
  exact ⟨σ,E,fun _ he => Equiv.ext fun i =>
    (t.valid j).ordered_injective ((he i).symm.trans (E i))⟩

def Two (y : Data ℝ 9) :=
  ∃ s t : Nine ℝ, s.ordered = y ∧ t.ordered = y ∧ s.world.toClass ≠ t.world.toClass

theorem two_of_realized {y : Data ℝ 9} (h : RegularData (complexInput y))
    (s : Nine ℝ) (hs : s.ordered = y) : Two y := by
  subst y
  let r : Degree.Fiber s.ordered := ⟨Quotient.mk _ s,rfl⟩
  obtain ⟨⟨q,hq⟩,hne⟩ := second_class h.1.result h.1.coefficients
    (allLifts_of_ordinary h.1.ordinary) r
  induction q using Quotient.inductionOn with
  | _ t =>
    change t.ordered = s.ordered at hq
    refine ⟨s,t,rfl,hq,fun hw => hne ?_⟩
    obtain ⟨g,σ,hg⟩ := World.toClass_eq_iff.mp hw
    let a := (g⁻¹ • t).rename σ⁻¹
    have ha : a.world = s.world := by
      simp only [a,Scene.rename_world,Scene.smul_world,hg,inv_smul_smul]
      funext i
      simp
    have ho : t.observation = s.observation := by
      apply (s.observation_eq_iff t).2
      exact ⟨1,hq,fun τ ht => funext fun j => Equiv.ext fun i =>
        (s.valid j).ordered_injective (congrFun (congrFun (ht.symm.trans hq) j) i)⟩
    have he : a.observation = s.observation := by
      rw [Scene.observation_rename,Scene.observation_smul,ho]
    have eq : a = s := by
      refine Scene.ext ha (funext fun j => ?_)
      have aux (w : World ℝ 9) (d : Camera ℝ) (u : Valid d w) (e : w = s.world)
          (o : u.observation = s.observation j) : d = s.camera j := by
        subst w
        exact rigid_real h j d u o
      exact aux _ _ (a.valid j) ha (congrFun he j)
    have eo := congrArg Scene.ordered eq
    rw [Scene.ordered_rename,Scene.ordered_smul,hq] at eo
    have E : σ⁻¹ = 1 := Equiv.ext fun i =>
      (s.valid 0).ordered_injective (congrFun (congrFun eo 0) i)
    unfold a at eq
    rw [E,Scene.rename_one] at eq
    exact Subtype.ext (Quotient.sound ⟨g,(inv_smul_eq_iff.mp eq).symm⟩)
end Parity

open DegreeReal OpenBox Bundle Zariski
abbrev Coord (n : ℕ) := ImageVar n V → ℝ
def chart (n : ℕ) := (imageAtlas ℝ n V).chart (fun _ _ => 2)

theorem complex_chart (z : Coord 9) :
    complexInput (chart 9 z) = (imageAtlas ℂ 9 V).chart (fun _ _ => 2) (ofRealPi z) := by
  funext j i
  change line inc (projChart (LinearEquiv.refl ℝ (V → ℝ)) 2 (fun k => z (j,i,k))) =
    projChart (LinearEquiv.refl ℂ (V → ℂ)) 2 (fun k => inc (z (j,i,k)))
  rw [projChart,line_mk,projChart]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  exact ⟨1,by rw [one_smul]; exact (map_homog inc 2 (fun k => z (j,i,k))).symm⟩

theorem regular_open {U : Set (Coord 9)} (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧
      ∀ z ∈ W, ∀ τ : Order 9, RegularData (complexInput (relabel τ (chart 9 z))) := by
  let A := imageAtlas ℂ 9 V
  let r : V → I → V := fun _ _ => 2
  obtain ⟨O,ho,⟨y,_,hy⟩,hr⟩ := generic_regular
  have hh : (A.chart r ⁻¹' O).Nonempty := by
    let := A.topology
    obtain ⟨_,_,he,⟨z,rfl⟩⟩ := (isIrreducible_orderedData (F := ℂ) 9 V).isPreirreducible
      O _ ho (A.isOpen_range_chart r) ⟨_,trivial,hy⟩ ⟨_,trivial,0,rfl⟩
    exact ⟨z,he⟩
  obtain ⟨S,hs⟩ := isOpen_zariski_iff.1 (A.isOpen_iff.1 ho r)
  rw [hs] at hh
  obtain ⟨z,p,hp,hz⟩ := hh
  obtain ⟨a,ha,he⟩ := exists_eval_ofRealPi_ne_zero_of_open hu hn
    (show p ≠ 0 from fun e => hz (by rw [e,map_zero]))
  refine ⟨_,Set.inter_subset_left,hu.inter (isOpen_setOf_eval_ofRealPi_ne_zero p),
    ⟨a,ha,he⟩,?_⟩
  intro x hx τ
  have H : ofRealPi x ∈ A.chart r ⁻¹' O := by rw [hs]; exact ⟨p,hp,hx.2⟩
  change RegularData (relabel τ (complexInput (chart 9 x)))
  rw [complex_chart]
  exact hr ⟨trivial,H⟩ τ

def scaled (a : V → I → ℝ) (z : Coord 9) : Raw ℝ :=
  fun j i => a j i • homog 2 (fun k => z (j,i,k))

theorem nine :
    ∃ U : Set (Coord 9), IsOpen U ∧ U.Nonempty ∧
      ∀ z ∈ U, ∀ τ : Order 9, τ 0 = 1 → Two (relabel τ (chart 9 z)) := by
  obtain ⟨U,ho,⟨x,hx,hn⟩,hu⟩ := all_near
  let a := fun j i => x j i 2
  let z : Coord 9 := fun t => x t.1 t.2.1 ((2 : V).succAbove t.2.2) / a t.1 t.2.1
  have e : scaled a z = x := by
    funext j i
    apply funext
    refine (Fin.forall_iff_succAbove (2 : V)).2 ?_
    exact ⟨by simp [scaled,a],fun k => by simp [scaled,z,a,mul_div_cancel₀ _ (hn j i)]⟩
  have hc : Continuous (scaled a) := by
    refine continuous_pi fun j => continuous_pi fun i => continuous_pi ?_
    refine (Fin.forall_iff_succAbove (2 : V)).2 ?_
    exact ⟨by simp [scaled]; exact continuous_const,fun k => by simp [scaled]; fun_prop⟩
  obtain ⟨W,hw,hw₁,hw₂,hr⟩ := regular_open (ho.preimage hc) ⟨z,by change scaled a z ∈ U; rwa [e]⟩
  refine ⟨W,hw₁,hw₂,?_⟩
  intro u h τ hτ
  have H := hr u h τ
  obtain ⟨p,hp⟩ := hu _ (hw h) τ hτ
  have rep : Represents (scaled a u) (chart 9 u) := by
    intro j i
    have he : scaled a u j i 2 ≠ 0 := by simp [scaled,a,hn]
    have hm : scaled a u j i ≠ 0 := fun eq => he (congrFun eq 2)
    refine ⟨hm,Eq.symm ?_⟩
    apply (mk_eq_projChart_iff (LinearEquiv.refl ℝ (V → ℝ))
      (v := scaled a u j i) hm 2 (fun k => u (j,i,k))).2
    exact ⟨he,fun k => by simp [scaled,mul_comm]⟩
  obtain ⟨s,hs⟩ := hp.lift (y := relabel τ (chart 9 u))
    (fun j i => rep j (τ j i)) (fun j _ _ he => (H.1.result.1.1 j).1 (congrArg (line inc) he))
  exact two_of_realized H s hs

def extendOrder (σ : LinePerm 8) : LinePerm 9 :=
  (finSuccEquivLast.trans (Equiv.optionCongr σ)).trans finSuccEquivLast.symm

theorem extendOrder_apply (σ : LinePerm 8) (i : Fin 8) :
    extendOrder σ i.castSucc = (σ i).castSucc := by
  simp [extendOrder,finSuccEquivLast_castSucc,finSuccEquivLast_symm_some]

def grow (x : Coord 9) (y : Coord 8) : Coord 9 :=
  fun k => if h : k.2.1.val < 8 then y (k.1,⟨_,h⟩,k.2.2) else x k

theorem eight :
    ∃ U : Set (Coord 8), IsOpen U ∧ U.Nonempty ∧
      ∀ z ∈ U, ∀ τ : Order 8, τ 0 = 1 →
        ∃ s : Scene ℝ 8 V, s.ordered = relabel τ (chart 8 z) := by
  obtain ⟨U,ho,⟨x,hx⟩,hu⟩ := nine
  have hc : Continuous (grow x) := by
    refine continuous_pi fun k => ?_
    by_cases h : k.2.1.val < 8 <;> simp [grow,h] <;> fun_prop
  let y : Coord 8 := fun k => x (k.1,k.2.1.castSucc,k.2.2)
  have E : grow x y = x := by
    funext k
    unfold grow
    split
    · rfl
    · rfl
  refine ⟨_,ho.preimage hc,⟨y,by change grow x y ∈ U; rwa [E]⟩,?_⟩
  intro z hz τ hτ
  have he : extendOrder (τ 0) = 1 := by
    rw [hτ]
    ext i
    simp [extendOrder]
  obtain ⟨s,_,hs,_⟩ := hu _ hz (fun j => extendOrder (τ j)) he
  refine ⟨s.select Fin.castSuccEmb,?_⟩
  funext j i
  change s.ordered j i.castSucc = chart 8 z j (τ j i)
  rw [hs]
  change chart 9 (grow x z) j (extendOrder (τ j) i.castSucc) = _
  rw [extendOrder_apply]
  change projChart (LinearEquiv.refl ℝ (V → ℝ)) 2
    (fun k => grow x z (j,(τ j i).castSucc,k)) =
    projChart (LinearEquiv.refl ℝ (V → ℝ)) 2 (fun k => z (j,τ j i,k))
  simp [grow]

theorem count (n : ℕ) :
    Fintype.card {τ : Order n // τ 0 = 1} = (Nat.factorial n) ^ 2 :=
  card_correspondences n 3 (by decide)

end Unlabeled.RealMatch
