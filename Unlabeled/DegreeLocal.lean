module
public import Unlabeled.Degree
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Unlabeled.DegreeLocal
open Bundle Boundary BoundaryDimension BoundarySimple Degree Separating Filter Module
open scoped Topology Classical Matrix LinearAlgebra.Projectivization

abbrev Scene := ParamVec × Out × Out

def pack (a : Scene) (z : Out) : Point :=
  Sum.elim a.1 fun t => ![a.2.1,a.2.2,z] t.1 t.2.1 t.2.2

def dropZ : Point →L[ℂ] Scene :=
  (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)).prod
    ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun k =>
      ContinuousLinearMap.proj (.inr (0,i,k))).prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun k =>
      ContinuousLinearMap.proj (.inr (1,i,k))))

def images : Point →L[ℂ] InputVec :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inr j)

theorem pack_diff {z : Scene → Out} {a : Scene} (h : DifferentiableAt ℂ z a) :
    DifferentiableAt ℂ (fun b => pack b (z b)) a := by
  apply differentiableAt_pi.mpr
  rintro (j|⟨j,i,k⟩)
  · change DifferentiableAt ℂ (fun b : Scene => b.1 j) a
    fun_prop
  fin_cases j
  · change DifferentiableAt ℂ (fun b : Scene => b.2.1 i k) a
    fun_prop
  · change DifferentiableAt ℂ (fun b : Scene => b.2.2 i k) a
    fun_prop
  · exact differentiableAt_pi.mp (differentiableAt_pi.mp h i) k

variable (c : Bundle.Pivot)
def minor (a : Scene) (i : Fin 9) := value c i (pack a 0)
def Good (a : Scene) := ∀ i, minor c a i 0 ≠ 0
def predict (a : Scene) : Out := fun i j =>
  minor c a i ((0 : Fin 3).succAbove j) / minor c a i 0
def incidence (a : Scene) := pack a (predict c a)
def imaging := images ∘ incidence c

theorem residual (w : Point) (i : Fin 9) (j : Fin 2) :
    total c w i j = minor c (dropZ w) i ((0 : Fin 3).succAbove j) -
      data w (2,i,j) * minor c (dropZ w) i 0 := by
  change _ - homog (0 : Fin 3) (fun k : Fin 2 => data w (2,i,k))
    ((0 : Fin 3).succAbove j) * value c i w 0 = _
  rw [homog_succAbove]
  rfl

theorem left_inverse : Function.LeftInverse dropZ (incidence c) := fun _ => rfl

theorem on_graph {a : Scene} (ha : Good c a) : total c (incidence c a) = 0 := by
  ext i j
  rw [residual]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (ha i)).symm

theorem right_inverse {w : Point} (hw : Good c (dropZ w)) (hz : total c w = 0) :
    incidence c (dropZ w) = w := by
  funext t
  rcases t with j|⟨j,i,k⟩
  · rfl
  fin_cases j
  · rfl
  · rfl
  · have h := congrFun (congrFun hz i) k
    rw [residual] at h
    exact (div_eq_iff (hw i)).mpr (sub_eq_zero.mp h)

theorem minor_diff (a : Scene) (i : Fin 9) (j : Fin 3) :
    DifferentiableAt ℂ (fun b => minor c b i j) a := by
  obtain ⟨p,hp⟩ := polValue (F := ℂ) c i j
  simp only [minor,← hp]
  exact (hasStrictFDerivAt_eval p _).hasFDerivAt.differentiableAt.comp a
    (pack_diff (z := fun _ => 0) (by fun_prop))

theorem open_good : IsOpen {a | Good c a} := by
  simp only [Good,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (show Continuous (fun b => minor c b i 0) from
      Differentiable.continuous fun a => minor_diff c a i 0) continuous_const

theorem regular {a : Scene} (ha : Good c a) : DifferentiableAt ℂ (incidence c) a :=
  pack_diff (z := predict c) (differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr
    fun j => by
      simp only [predict,div_eq_mul_inv]
      exact (minor_diff c a i ((0 : Fin 3).succAbove j)).mul
        ((minor_diff c a i 0).inv (ha i)))

theorem imaging_bij {a : Scene} (ha : Good c a) (hu : Uniform (imaging c a)) :
    Function.Bijective (fderiv ℂ (imaging c) a) := by
  let w := incidence c a
  let L := fderiv ℂ (incidence c) a
  have hL : HasFDerivAt (incidence c) L a := (regular c ha).hasFDerivAt
  have hd : dropZ.comp L = ContinuousLinearMap.id ℂ Scene :=
    (dropZ.hasFDerivAt.comp a hL).unique (show HasFDerivAt id _ a from hasFDerivAt_id _)
  have he : total c ∘ incidence c =ᶠ[𝓝 a] fun _ => 0 :=
    Filter.mem_of_superset ((open_good c).mem_nhds ha) fun b hb => on_graph c hb
  have ht : (fderiv ℂ (total c) w).comp L = 0 :=
    ((total_strict c w).hasFDerivAt.comp a hL).unique
      ((hasFDerivAt_const (0 : Out) a).congr_of_eventuallyEq he)
  rw [show fderiv ℂ (imaging c) a = images.comp L from (images.hasFDerivAt.comp a hL).fderiv]
  have hi : Function.Injective (images.comp L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro d hd0
    have e : injectParam (par (L d)) = L d := by
      funext j
      cases j with
      | inl j => rfl
      | inr j => exact (congrFun hd0 j).symm
    have hb := (hu.2 c).2 a.1 (on_graph c ha)
    rw [(fixed_deriv c _ _).fderiv] at hb
    have hp : par (L d) = 0 := by
      apply hb.1
      rw [map_zero,ContinuousLinearMap.comp_apply,e]
      exact DFunLike.congr_fun ht d
    rw [hp,map_zero] at e
    change ContinuousLinearMap.id ℂ Scene d = 0
    rw [← hd,ContinuousLinearMap.comp_apply,← e,map_zero]
  have hdim : finrank ℂ Scene = finrank ℂ InputVec := by
    simp [Scene,ParamVec,ChartVars,Out,InputVec,NineVars,ImageVar,finrank_prod,finrank_pi_fintype]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

variable (u : InputVec) (s : ParamVec)
def coords := dropZ (Sum.elim s u)

theorem ordinary_open (hs : Solves (baseInput u) (mChart c s)) :
    Good c (coords u s) ∧ ∀ i, leftRow c s ⬝ᵥ xs u i ≠ 0 ∧ rightRow c s ⬝ᵥ ys u i ≠ 0 := by
  obtain ⟨q,r,t,hq,hr,ht⟩ := chart_scales c s
  suffices ∀ i, minor c (coords u s) i 0 ≠ 0 ∧
      leftRow c s ⬝ᵥ xs u i ≠ 0 ∧ rightRow c s ⬝ᵥ ys u i ≠ 0 from
    ⟨fun i => (this i).1,fun i => (this i).2⟩
  intro i
  obtain ⟨a,b,d,hx,hy,hz⟩ := reps u i
  obtain ⟨l,m,g,hg⟩ := hs.2 i
  rw [hq,← hx,smul_dotProduct,dotProduct_smul] at l
  rw [hr,← hy,smul_dotProduct,dotProduct_smul] at m
  rw [ht,← hx,← hy,← hz,map_smul,eval_scale,Units.smul_def] at hg
  refine ⟨?_,fun e => l (by simp [e]),fun e => m (by simp [e])⟩
  intro e
  change evaluate (xs u i) (ys u i) (raw c s) 0 = 0 at e
  have H := congrFun hg 0
  simp [Pi.smul_apply,e,show zs u i 0 = 1 by simp [zs],g.ne_zero,d.ne_zero] at H

theorem ordinary_chart (hu : Uniform u) (hs : Solves (baseInput u) (mChart c s)) :
    imaging c (coords u s) = u ∧ Function.Bijective (fderiv ℂ (imaging c) (coords u s)) := by
  have h := (ordinary_open c u s hs).1
  have e := right_inverse c (w := Sum.elim s u) h
    ((fixed_iff c u s).mpr (ordinary_mem hs).1)
  have E : imaging c (coords u s) = u := congrArg images e
  exact ⟨E,imaging_bij c h (E.symm ▸ hu : Uniform (imaging c (coords u s)))⟩

theorem project_surj {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (p : InputVec →L[ℂ] V) (hp : Function.Surjective p)
    (hu : Uniform u) (hs : Solves (baseInput u) (mChart c s)) :
    Function.Surjective (fderiv ℂ (p ∘ imaging c) (coords u s)) := by
  unfold imaging
  rw [fderiv_comp _ p.differentiableAt (images.differentiableAt.comp _
    (regular c (ordinary_open c u s hs).1)),ContinuousLinearMap.fderiv]
  exact hp.comp (ordinary_chart c u s hu hs).2.2

/-- Coordinates 0 and 3 of a world vector, with coordinates 1,2 free. -/
def cut (a b : Row ℂ) (U V : ℂ) (j : Fin 2) : ℂ × ℂ :=
  let k := (0 : Fin 3).succAbove j
  ((U*b k - V*a k)/(V*a 0-U*b 0),(b 0*a k-a 0*b k)/(V*a 0-U*b 0))

def plane (a : Row ℂ) (U : ℂ) (p : ℂ × ℂ) (t : Fin 2 → ℂ) :=
  a 0*p.1 + U*p.2 + ∑ j, a ((0 : Fin 3).succAbove j)*t j

theorem kernel_graph (a b : Row ℂ) (U V : ℂ) (h : V*a 0-U*b 0 ≠ 0)
    (p : ℂ × ℂ) (t : Fin 2 → ℂ) :
    plane a U p t = 0 ∧ plane b V p t = 0 ↔
      p = ∑ j, t j • cut a b U V j := by
  let q := ∑ j, t j • cut a b U V j
  have he : plane a U q t = 0 ∧ plane b V q t = 0 := by
    simp only [plane,q,Fin.sum_univ_two,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,cut]
    generalize hd : V*a 0-U*b 0 = d at *
    constructor <;> field_simp [h] <;> rw [← hd] <;> ring
  refine ⟨fun hp => ?_,fun e => e.symm ▸ he⟩
  change p = q
  obtain ⟨ha,hb⟩ := hp
  obtain ⟨hx,hy⟩ := he
  unfold plane at *
  apply Prod.ext
  · apply mul_left_cancel₀ h
    linear_combination V * ha - U * hb - V * hx + U * hy
  · apply mul_left_cancel₀ h
    linear_combination a 0 * hb - b 0 * ha - a 0 * hy + b 0 * hx

def U (i : Fin 9) := leftRow c s ⬝ᵥ xs u i
def V (i : Fin 9) := rightRow c s ⬝ᵥ ys u i
def basisPair (i : Fin 9) := cut (ax c u s i) (dy c u s i) (U c u s i) (V c u s i)
def detAt (i : Fin 9) := minor c (coords u s) i 0

theorem expansion (i : Fin 9) (k : Fin 3) :
    minor c (coords u s) i k =
      V c u s i * ax c u s i k - U c u s i * dy c u s i k :=
  congrFun (BoundaryDimension.eval_eq (leftRow c s) (rightRow c s)
    (xs u i) (ys u i) (sectionF c s)) k

def containment : Out := fun i j =>
  plane (zs u i) 0 (basisPair c u s i j) (Pi.single j 1)

theorem conversion (h : Good c (coords u s)) (i : Fin 9) (j : Fin 2) :
    containment c u s i j = -(fixed c u s i j) / detAt c u s i := by
  unfold containment plane basisPair cut fixed detAt
  rw [residual]
  change _ = -(minor c (coords u s) i ((0 : Fin 3).succAbove j) -
    u (2,i,j) * minor c (coords u s) i 0) / minor c (coords u s) i 0
  have hn := h i
  rw [expansion] at hn
  simp [Pi.single_apply,zs,expansion]
  rw [show homog (0 : Fin 3) (fun k => u (2,i,k)) j.succ = u (2,i,j) from homog_succAbove 0 _ j]
  field_simp
  ring

theorem det_diff (i : Fin 9) : DifferentiableAt ℂ (fun b => detAt c u b i) s := by
  have e : (fun b => detAt c u b i) = fun b => value c i (Sum.elim b u) 0 := rfl
  rw [e]
  obtain ⟨p,hp⟩ := polValue (F := ℂ) c i 0
  simp only [← hp]
  refine (hasStrictFDerivAt_eval p (Sum.elim s u)).hasFDerivAt.differentiableAt.comp s
    (f := fun b => Sum.elim b u) ?_
  · apply differentiableAt_pi.mpr
    rintro (j|j)
    · exact (ContinuousLinearMap.proj j : ParamVec →L[ℂ] ℂ).differentiableAt
    · exact differentiableAt_const _

theorem containment_bij (hu : Uniform u) (hs : Solves (baseInput u) (mChart c s)) :
    Function.Bijective (fderiv ℂ (containment c u) s) := by
  have hz := (fixed_iff c u s).mpr (ordinary_mem hs).1
  have hn := (ordinary_open c u s hs).1
  let R : Out →L[ℂ] Out := ContinuousLinearMap.pi fun i =>
    (-(detAt c u s i)⁻¹) • ContinuousLinearMap.proj i
  have eq : containment c u =ᶠ[𝓝 s] fun b i =>
      (-(detAt c u b i)⁻¹) • fixed c u b i := by
    have H : ∀ᶠ b in 𝓝 s, Good c (coords u b) :=
      eventually_all.mpr fun i => (det_diff c u s i).continuousAt.eventually_ne (hn i)
    filter_upwards [H] with b hb
    ext i j
    rw [conversion c u b hb]
    simp [div_eq_mul_inv,mul_comm]
  have D := fixed_deriv c u s
  have H : HasFDerivAt (containment c u) (R.comp (fderiv ℂ (fixed c u) s)) s := by
    apply HasFDerivAt.congr_of_eventuallyEq _ eq
    rw [show R.comp (fderiv ℂ (fixed c u) s) = ContinuousLinearMap.pi (fun i =>
      (-(detAt c u s i)⁻¹) • ((ContinuousLinearMap.proj i : Out →L[ℂ] (Fin 2 → ℂ)).comp
        (fderiv ℂ (fixed c u) s))) from rfl]
    apply hasFDerivAt_pi.mpr
    intro i
    have A := ((det_diff c u s i).inv (hn i)).neg.hasFDerivAt
    have B := (ContinuousLinearMap.proj i : Out →L[ℂ] (Fin 2 → ℂ)).hasFDerivAt.comp s
      D.differentiableAt.hasFDerivAt
    simpa [R,Function.comp_def,hz,ContinuousLinearMap.comp_smul,ContinuousLinearMap.smul_comp]
      using A.smul B
  rw [H.fderiv]
  have hr : Function.Bijective R := by
    have nz (i) : -(detAt c u s i)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hn i))
    constructor
    · intro x y h
      exact funext fun i => smul_right_injective _ (nz i) (congrFun h i)
    · intro y
      exact ⟨fun i => (-(detAt c u s i)⁻¹)⁻¹ • y i,funext fun i => smul_inv_smul₀ (nz i) _⟩
  exact hr.comp ((hu.2 c).2 s hz)

open Transfer DegreeFilter
open scoped MatrixGroups

def Lift (t : Nine ℂ) (p : Triple ℂ) :=
  ∃ N : Normal (t.camera 0) (t.camera 1) (t.camera 2), Presents N p

open ResidualSystem.Restricted
theorem empty_compare (e : Param 2 ∅ (xs u)) (f : Param 2 ∅ (ys u))
    (a : ResidualChart.Chart 2) (h : (∅ : Finset (Fin 9)).card ≤ 2)
    (hu : Uniform u) {v : ResidualChart.Vars 2} (hv : ResidualChart.Good e f a v)
    (hz : ResidualChart.residual e f a (zs u) piv h v = 0) :
    Function.Bijective (fderiv ℂ (ResidualChart.residual e f a (zs u) piv h) v) ∧
    ∀ d, fderiv ℂ (fixed a.2.2 u) (push u e f a v) (fderiv ℂ (push u e f a) v d) =
      insertRows h (fderiv ℂ (ResidualChart.residual e f a (zs u) piv h) v d) :=
  ⟨restricted_bij u e f a h hv hz (hu.2 _) rfl,derivative_square u e f a h hv⟩

section World
abbrev Basis2 := Fin 2 → ℂ × ℂ
abbrev CameraRows := Row ℂ →ₗ[ℂ] Row ℂ
abbrev Restriction := Row ℂ →ₗ[ℂ] (Fin 2 → ℂ)

def restrictTo (K : Basis2) (A : CameraRows) (q : Row ℂ) : Restriction :=
  LinearMap.pi fun j => ((LinearMap.proj ((0 : Fin 3).succAbove j)).comp A) +
    (K j).1 • ((LinearMap.proj 0).comp A) + (K j).2 • dotProductBilin ℂ ℂ q

def minor2 (L : Restriction) :=
  L ![0,1,0] 0 * L ![0,0,1] 1 - L ![0,0,1] 0 * L ![0,1,0] 1

def projectLine (L : Restriction) : Fin 2 → ℂ :=
  ![(L ![0,0,1] 0 * L ![1,0,0] 1 - L ![1,0,0] 0 * L ![0,0,1] 1) / minor2 L,
    (L ![1,0,0] 0 * L ![0,1,0] 1 - L ![0,1,0] 0 * L ![1,0,0] 1) / minor2 L]

theorem affine_eval (L : Restriction) (x : Fin 2 → ℂ) (i : Fin 2) :
    L (homog 0 x) i = L ![1,0,0] i + x 0 * L ![0,1,0] i + x 1 * L ![0,0,1] i := by
  have e : homog (0 : Fin 3) x = ![1,0,0] + x 0 • ![0,1,0] + x 1 • ![0,0,1] := by
    funext j
    revert j; rw [Fin.forall_iff_succAbove (0 : Fin 3)]; refine ⟨by simp,fun k => ?_⟩
    rw [homog_succAbove]
    fin_cases k <;> simp
  rw [e,map_add,map_add,map_smul,map_smul]
  rfl

theorem project_iff (L : Restriction) (h : minor2 L ≠ 0) (x : Fin 2 → ℂ) :
    L (homog 0 x) = 0 ↔ projectLine L = x := by
  constructor
  · intro he
    have e (i) := (affine_eval L x i).symm.trans (congrFun he i)
    simp only [Pi.zero_apply] at e
    funext i
    fin_cases i <;> simp [projectLine] <;> apply (div_eq_iff h).mpr <;> unfold minor2
    · linear_combination L ![0,0,1] 0 * e 1 - L ![0,0,1] 1 * e 0
    · linear_combination L ![0,1,0] 1 * e 0 - L ![0,1,0] 0 * e 1
  · rintro rfl
    funext i
    rw [affine_eval]
    fin_cases i <;> simp [projectLine] <;> field_simp [h] <;> unfold minor2 <;> ring

theorem minor2_ne (L : Restriction)
    (hi : ∀ x, x 0 = 0 → L x = 0 → x = 0) : minor2 L ≠ 0 := by
  intro h
  unfold minor2 at h
  have zero (i : Fin 2) :
      L ![0,0,1] i • ![0,1,0] - L ![0,1,0] i • ![0,0,1] = (0 : Row ℂ) := by
    apply hi _ (by simp)
    rw [map_sub,map_smul,map_smul]
    funext j
    fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination h | linear_combination -h
  apply one_ne_zero (α := ℂ)
  have e := hi ![0,0,1] rfl (funext fun i => by simpa using congrFun (zero i) 1)
  exact congrFun e 2

theorem independent (K : Basis2) (A : CameraRows) (q x b : Row ℂ) (v : ℂ)
    (hx : x 0 = 1) (inj : ∀ z, q ⬝ᵥ z = 0 → A z = 0 → z = 0)
    (off : ¬ ∃ z, A z = b ∧ q ⬝ᵥ z = v)
    (hd : v * A x 0 - (q ⬝ᵥ x)*b 0 ≠ 0)
    (ex : restrictTo K A q x = 0)
    (eb : ∀ j, b ((0 : Fin 3).succAbove j) + (K j).1*b 0 + (K j).2*v = 0) :
    minor2 (restrictTo K A q) ≠ 0 := by
  apply minor2_ne
  intro z hz ez
  let d := v * A x 0 - (q ⬝ᵥ x)*b 0
  let l := (v*A z 0 - (q ⬝ᵥ z)*b 0)/d
  let m := (A x 0*(q ⬝ᵥ z)-A z 0*(q ⬝ᵥ x))/d
  have hl : A z 0 = l*A x 0 + m*b 0 := by
    unfold l m; field_simp [show d ≠ 0 from hd]; unfold d; ring
  have hm : q ⬝ᵥ z = l*(q ⬝ᵥ x) + m*v := by
    unfold l m; field_simp [show d ≠ 0 from hd]; unfold d; ring
  have e : A z = l • A x + m • b := by
    funext k
    revert k; rw [Fin.forall_iff_succAbove (0 : Fin 3)]; refine ⟨hl,fun j => ?_⟩
    have E (y) (h : restrictTo K A q y = 0) :
        A y ((0 : Fin 3).succAbove j) + (K j).1 * A y 0 + (K j).2 * (q ⬝ᵥ y) = 0 :=
      congrFun h j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination E z ez - l * E x ex - m * eb j - (K j).1 * hl - (K j).2 * hm
  have f : A (z - l • x) = m • b := by rw [map_sub,map_smul,e,add_sub_cancel_left]
  have g : q ⬝ᵥ (z - l • x) = m*v := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,hm,add_sub_cancel_left]
  by_cases h : m = 0
  · have H := sub_eq_zero.mp (inj _ (by rw [g,h,zero_mul]) (by rw [f,h,zero_smul]))
    rw [H,Pi.smul_apply,smul_eq_mul,hx,mul_one] at hz
    rw [H,hz,zero_smul]
  · exact (off ⟨m⁻¹ • (z-l • x),by rw [map_smul,f,inv_smul_smul₀ h],
      by rw [dotProduct_smul,g,smul_eq_mul,inv_mul_cancel_left₀ h]⟩).elim

def firstL (K : Basis2) := restrictTo K (BoundaryDimension.left (sectionF c s)) (leftRow c s)
def secondL (K : Basis2) := restrictTo K (BoundaryDimension.right (sectionF c s)) (rightRow c s)
def VisiblePair (K : Basis2) := minor2 (firstL c s K) ≠ 0 ∧ minor2 (secondL c s K) ≠ 0

theorem pair_iff (i : Fin 9) (h : detAt c u s i ≠ 0) (K : Basis2) :
    firstL c s K (xs u i) = 0 ∧ secondL c s K (ys u i) = 0 ↔ K = basisPair c u s i := by
  unfold detAt at h
  rw [expansion] at h
  have E (j : Fin 2) :
      firstL c s K (xs u i) j = 0 ∧ secondL c s K (ys u i) j = 0 ↔
        K j = basisPair c u s i j := by
    have H := kernel_graph _ _ _ _ h (K j) (Pi.single j 1)
    simp [plane,Pi.single_apply] at H
    change ax c u s i ((0 : Fin 3).succAbove j) + (K j).1 * ax c u s i 0 +
      (K j).2 * U c u s i = 0 ∧ dy c u s i ((0 : Fin 3).succAbove j) +
      (K j).1 * dy c u s i 0 + (K j).2 * V c u s i = 0 ↔ _
    simpa [basisPair,add_comm,add_left_comm,add_assoc,mul_comm] using H
  exact ⟨fun ⟨a,b⟩ => funext fun j => (E j).mp ⟨congrFun a j,congrFun b j⟩,
    fun e => ⟨funext fun j => ((E j).mpr (congrFun e j)).1,
      funext fun j => ((E j).mpr (congrFun e j)).2⟩⟩

theorem world_inverse (i : Fin 9) (h : detAt c u s i ≠ 0) (K : Basis2)
    (hv : VisiblePair c s K) :
    projectLine (firstL c s K) = (fun k => u (0,i,k)) ∧
    projectLine (secondL c s K) = (fun k => u (1,i,k)) ↔ K = basisPair c u s i := by
  rw [← project_iff _ hv.1,← project_iff _ hv.2]
  exact pair_iff c u s i h K

theorem visible_pair (hs : Solves (baseInput u) (mChart c s))
    {n m : Row ℂ} {a b : ℂ} (hg : AllGood c s n m a b) (i : Fin 9)
    (hr : RegularRow (leftRow c s) (rightRow c s) (sectionF c s) n m a b
      (baseInput u 0 i).rep (baseInput u 1 i).rep (baseInput u 2 i).rep) :
    VisiblePair c s (basisPair c u s i) := by
  obtain ⟨l,r,t,hx,hy,hz⟩ := reps u i
  rw [← hx,← hy,← hz] at hr
  have H := hr.scale l⁻¹ r⁻¹ t⁻¹
  simp only [Units.val_inv_eq_inv_val,inv_smul_smul₀ l.ne_zero,
    inv_smul_smul₀ r.ne_zero,inv_smul_smul₀ t.ne_zero] at H
  obtain ⟨h,hq⟩ := ordinary_open c u s hs
  obtain ⟨offD,offA⟩ := H.avoid hg (hq i).1
  obtain ⟨e,f⟩ := (pair_iff c u s i (h i) _).mpr rfl
  have hd := h i
  rw [expansion] at hd
  refine ⟨independent _ _ _ (xs u i) (dy c u s i) (V c u s i)
    (homog_same _ _) hg.injA offA hd e (fun j => congrFun f j),
    independent _ _ _ (ys u i) (ax c u s i) (U c u s i)
    (homog_same _ _) hg.injD offD ?_ f (fun j => congrFun e j)⟩
  exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd))
end World

def Covered (p : Triple ℂ) :=
  ∃ (b : Bundle.Pivot) (y : ParamVec), mChart b y = p ∧
    Solves (baseInput u) (mChart b y) ∧ Good b (coords u y) ∧
    imaging b (coords u y) = u ∧ Function.Bijective (fderiv ℂ (imaging b) (coords u y)) ∧
    Function.Bijective (fderiv ℂ (containment b u) y) ∧
    (∀ i, VisiblePair b y (basisPair b u y i)) ∧
    ∃ (t : Nine ℂ) (N : Normal (t.camera 0) (t.camera 1) (t.camera 2)),
      t.ordered = baseInput u ∧ Realizes N (leftRow b y) (rightRow b y) (sectionF b y)

theorem cover (hu : Uniform u) (hh : Result (baseInput u)) {p : Triple ℂ}
    (hs : Solves (baseInput u) p) : Covered u p := by
  obtain ⟨b,y,rfl,n,m,l,k,hg,P,B,C,N,hr,hc⟩ := hh.2.1 p (ordinary_mem hs).1
  obtain ⟨he,hb⟩ := ordinary_chart b u y hu hs
  refine ⟨b,y,rfl,hs,(ordinary_open b u y hs).1,he,hb,containment_bij b u y hu hs,
    fun i => visible_pair b u y hs hg i (hc i).2,?_⟩
  choose w hw using fun i => lift_track (realized hr) hs i (hc i).1
  choose v eq using hw
  have hv (j : Fin 3) : Valid (cams P B C j) w := by
    refine ⟨fun i => v i j,fun i l e => (hh.1.1 j).1 ?_⟩
    exact (eq i j).symm.trans (e.trans (eq l j))
  exact ⟨⟨w,cams P B C,hv⟩,N,funext fun j => funext fun i => eq i j,hr⟩

private theorem scene_eq {s t : Nine ℂ} {N : Normal (t.camera 0) (t.camera 1) (t.camera 2)}
    (ho : Ordinary t N) (hc : s.camera = t.camera) (he : s.ordered = t.ordered) : s = t := by
  refine Unlabeled.Scene.ext (funext fun i => ?_) hc
  have h₀ : Clear (t.camera 0) (t.camera 1) (t.ordered 0 i) :=
    ho.2.1 (⟨(0,1),by decide⟩,i)
  have h₁ : Clear (t.camera 1) (t.camera 0) (t.ordered 1 i) :=
    ho.2.1 (⟨(1,0),by decide⟩,i)
  have aux (j : Fin 3) : ∃ v : Visible (t.camera j) (s.world i),
      imageLine (t.camera j) (s.world i) v = t.ordered j i := by
    rw [← hc,← he]
    exact ⟨(s.valid j).visible i,rfl⟩
  obtain ⟨v,e⟩ := aux 0
  obtain ⟨w,f⟩ := aux 1
  exact (existsUnique_line_of_distinct_centers h₀.not_le h₁.not_le).unique
    ⟨v,w,e,f⟩ ⟨(t.valid 0).visible i,(t.valid 1).visible i,rfl,rfl⟩

def LocalResult (h : Input ℂ) :=
  ∃ u, baseInput u = h ∧ Uniform u ∧
    (∀ p, Solves h p → Covered u p) ∧
    (∀ t : Nine ℂ, t.ordered = h → ∃ p, Solves h p ∧ Lift t p) ∧
    ∀ t v : Nine ℂ, t.ordered = h → v.ordered = h →
      ∀ p q, Lift t p → Lift v q → (p = q ↔ ∃ g : PGL(4,ℂ), g • t = v)

theorem generic_local :
    GenericOn (imageAtlas ℂ 9 (Fin 3)).topology {h | LocalResult h} Set.univ := by
  apply (generic_boundary_simple.inter (isIrreducible_orderedData 9 (Fin 3)) generic_bundle).mono
  rintro h ⟨_,hh,hb⟩
  change Result h at hh
  obtain ⟨u,rfl,hu,_⟩ := hh.2.2.2.2
  refine ⟨u,rfl,hu,fun _ => cover u hu hh,?_,?_⟩
  · intro t ht
    let N := normalizeTriple (t.camera 0) (t.camera 1) (t.camera 2)
    obtain ⟨_,_,_,_,hs⟩ := hb t ht N
    exact ⟨_,hs,N,_,_,_,rfl⟩
  rintro t v ht hv p q ⟨N,hn⟩ ⟨M,hm⟩
  constructor
  · rintro rfl
    have a := (hb t ht N).1.1
    have b := (hb v hv M).1
    obtain ⟨g,h₀,h₁,h₂⟩ := cameras_of_presentations (a 0 2 (by decide)) (a 1 2 (by decide))
      (b.1 0 2 (by decide)) (b.1 1 2 (by decide)) hn hm
    refine ⟨g,scene_eq b ?_ ?_⟩
    · funext j
      fin_cases j
      · exact h₀
      · exact h₁
      · exact h₂
    · rw [Unlabeled.Scene.ordered_smul,ht,hv]
  · rintro ⟨g,rfl⟩
    exact (presentations_of_cameras hn hm g rfl rfl rfl).symm


/-- Read the affine camera parameters from independently scaled representatives. -/
def readCamera (q r : Row ℂ) (T : Ambient ℂ) : ParamVec :=
  Sum.elim (fun i => q (c.1.succAbove i) / q c.1)
    (Sum.elim (fun i => r (c.2.1.succAbove i) / r c.2.1)
      (fun i => readAt c r T (c.2.2.succAbove i) / readAt c r T c.2.2))

theorem camera_inverse (a b d : ℂˣ) :
    let q := a.val • leftRow c s
    let r := b.val • rightRow c s
    let T := d.val • raw c s
    q c.1 ≠ 0 ∧ r c.2.1 ≠ 0 ∧ readAt c r T c.2.2 ≠ 0 ∧ readCamera c q r T = s := by
  dsimp only
  rw [readAt_scale,readAt_raw]
  refine ⟨?_,?_,?_,?_⟩
  · simp [leftRow,a.ne_zero]
  · simp [rightRow,b.ne_zero]
  · simp [fiberRow,b.ne_zero,d.ne_zero]
  funext j
  unfold readCamera
  rw [readAt_scale,readAt_raw]
  rcases j with j|j|j <;>
    simp [leftRow,rightRow,fiberRow,a.ne_zero,b.ne_zero,d.ne_zero]

/-- Both entries of the intersection basis and the predicted third image have
polynomial numerators over the very same principal open. -/
theorem rational_cut (i : Fin 9) (j : Fin 2) :
    ∃ P Q : Point → ℂ, Pol P ∧ Pol Q ∧ Pol (fun w : Point => value c i w 0) ∧
      ∀ w : Point, basisPair c (data w) (par w) i j =
        ((0 - P w) / value c i w 0,Q w / value c i w 0) ∧
        predict c (dropZ w) i j = P w / value c i w 0 := by
  let k := (0 : Fin 3).succAbove j
  have A := polL (F := ℂ) c Sum.inl (polImg i false)
  have B := polD (F := ℂ) c Sum.inl (polImg i true)
  refine ⟨_,_,polValue c i k,((B 0).mul (A k)).sub ((A 0).mul (B k)),polValue c i 0,
    fun w => ⟨?_,rfl⟩⟩
  change cut (ax c (data w) (par w) i) (dy c (data w) (par w) i)
    (U c (data w) (par w) i) (V c (data w) (par w) i) j =
    ((0 - minor c (coords (data w) (par w)) i k) / minor c (coords (data w) (par w)) i 0,
      _ / minor c (coords (data w) (par w)) i 0)
  rw [expansion,expansion,zero_sub,neg_sub]
  rfl

/-- The two free rows of the world graph use the two available input blocks. -/
def world (w : Point) (i : Fin 9) : Basis2 := fun j => (data w (0,i,j),data w (1,i,j))

theorem pol_restrict (i : Fin 9) (x : Row ℂ) (j : Fin 2) :
    Pol (fun w : Point => firstL c (par w) (world w i) x j) ∧
    Pol (fun w : Point => secondL c (par w) (world w i) x j) := by
  have X (k) : Pol (fun _ : Point => x k) := Pol.const _
  have a := polL c Sum.inl (X := fun _ => x) X
  have b := polD c Sum.inl (X := fun _ => x) X
  have p : Pol (fun w : Point => (world w i j).1) := Pol.var _
  have q : Pol (fun w : Point => (world w i j).2) := Pol.var _
  have add {f g : Point → ℂ} (hf : Pol f) (hg : Pol g) : Pol (fun w => f w + g w) := by
    simpa only [sub_sub_eq_add_sub,sub_zero] using hf.sub ((Pol.const 0).sub hg)
  exact ⟨add (add (a _) (p.mul (a 0))) (q.mul (Pol.dot (polQ c Sum.inl) X)),
    add (add (b _) (p.mul (b 0))) (q.mul (Pol.dot (polR c Sum.inl) X))⟩

theorem rational_projection (L : Point → Restriction)
    (h : ∀ x j, Pol (fun w => L w x j)) (j : Fin 2) :
    Pol (fun w => minor2 (L w)) ∧ ∃ P : Point → ℂ, Pol P ∧
      ∀ w, projectLine (L w) j = P w / minor2 (L w) := by
  refine ⟨((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _)),?_⟩
  fin_cases j
  · exact ⟨_,((h ![0,0,1] 0).mul (h ![1,0,0] 1)).sub
      ((h ![1,0,0] 0).mul (h ![0,0,1] 1)),fun _ => rfl⟩
  · exact ⟨_,((h ![1,0,0] 0).mul (h ![0,1,0] 1)).sub
      ((h ![0,1,0] 0).mul (h ![1,0,0] 1)),fun _ => rfl⟩

def liftWorld (a : Scene) : Scene :=
  let K := basisPair c (data (pack a 0)) a.1
  (a.1,fun i j => (K i j).1,fun i j => (K i j).2)

def see (a : Scene) := ∀ i, VisiblePair c a.1 (world (pack a 0) i)

def readWorld (a : Scene) : Scene :=
  (a.1,fun i => projectLine (firstL c a.1 (world (pack a 0) i)),
    fun i => projectLine (secondL c a.1 (world (pack a 0) i)))

def worldImaging (a : Scene) := images (pack (readWorld c a) (-a.2.1))

theorem world_chart (a b : Scene) (ha : Good c a) (hb : see c b) :
    readWorld c b = a ↔ liftWorld c a = b := by
  rcases a with ⟨s,x,y⟩
  rcases b with ⟨t,v,w⟩
  let u := data (pack (s,x,y) 0)
  constructor
  · intro e
    have E : t = s := congrArg Prod.fst e
    subst t
    have H (i) := (world_inverse c u s i (ha i) _ (hb i)).mp
      ⟨congrArg (fun a : Scene => a.2.1 i) e,congrArg (fun a : Scene => a.2.2 i) e⟩
    exact Prod.ext rfl (Prod.ext
      (funext fun i => funext fun j => congrArg Prod.fst (congrFun (H i).symm j))
      (funext fun i => funext fun j => congrArg Prod.snd (congrFun (H i).symm j)))
  · intro e
    have E : s = t := congrArg Prod.fst e
    subst t
    have H (i) := (world_inverse c u s i (ha i) _ (hb i)).mpr
      (show world (pack (s,v,w) 0) i = basisPair c u s i from
        congrArg (fun a : Scene => world (pack a 0) i) e.symm)
    exact Prod.ext rfl (Prod.ext (funext fun i => (H i).1) (funext fun i => (H i).2))

theorem diff_pol {P : Point → ℂ} (hp : Pol P) (a : Scene) :
    DifferentiableAt ℂ (fun b => P (pack b 0)) a := by
  obtain ⟨p,h⟩ := hp
  simp only [← h]
  exact (hasStrictFDerivAt_eval p _).hasFDerivAt.differentiableAt.comp a
    (pack_diff (z := fun _ => 0) (by fun_prop))

theorem lift_diff {a : Scene} (ha : Good c a) : DifferentiableAt ℂ (liftWorld c) a := by
  apply DifferentiableAt.prodMk (by exact differentiableAt_fst)
  apply DifferentiableAt.prodMk <;> apply differentiableAt_pi.mpr <;> intro i <;>
    apply differentiableAt_pi.mpr <;> intro j <;>
    obtain ⟨P,Q,hp,hq,hd,e⟩ := rational_cut c i j
  · change DifferentiableAt ℂ (fun b : Scene =>
      (basisPair c (data (pack b 0)) (par (pack b 0)) i j).1) a
    simp only [fun w => (e w).1,div_eq_mul_inv]
    exact ((differentiableAt_const _).sub (diff_pol hp a)).mul ((diff_pol hd a).inv (ha i))
  · change DifferentiableAt ℂ (fun b : Scene =>
      (basisPair c (data (pack b 0)) (par (pack b 0)) i j).2) a
    simp only [fun w => (e w).1,div_eq_mul_inv]
    exact (diff_pol hq a).mul ((diff_pol hd a).inv (ha i))

theorem projection_diff (L : Point → Restriction) (h : ∀ x j, Pol (fun w => L w x j))
    {a : Scene} (ha : minor2 (L (pack a 0)) ≠ 0) :
    DifferentiableAt ℂ (fun b => projectLine (L (pack b 0))) a := by
  apply differentiableAt_pi.mpr
  intro j
  obtain ⟨hd,P,hp,e⟩ := rational_projection L h j
  simp only [e,div_eq_mul_inv]
  exact (diff_pol hp a).mul ((diff_pol hd a).inv ha)

theorem read_diff {a : Scene} (ha : see c a) : DifferentiableAt ℂ (readWorld c) a := by
  apply DifferentiableAt.prodMk (by exact differentiableAt_fst)
  apply DifferentiableAt.prodMk <;> apply differentiableAt_pi.mpr <;> intro i
  · exact projection_diff (fun w => firstL c (par w) (world w i))
      (fun x j => (pol_restrict c i x j).1) (ha i).1
  · exact projection_diff (fun w => secondL c (par w) (world w i))
      (fun x j => (pol_restrict c i x j).2) (ha i).2

theorem open_see : IsOpen {a | see c a} := by
  have H (L : Point → Restriction) (h : ∀ x j, Pol (fun w => L w x j)) :
      IsOpen {a : Scene | minor2 (L (pack a 0)) ≠ 0} :=
    isOpen_ne_fun (show Continuous (fun a : Scene => minor2 (L (pack a 0))) from
      Differentiable.continuous fun a => diff_pol (rational_projection L h 0).1 a) continuous_const
  simp only [see,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (H (fun w => firstL c (par w) (world w i)) (fun x j => (pol_restrict c i x j).1)).inter
      (H (fun w => secondL c (par w) (world w i)) (fun x j => (pol_restrict c i x j).2))

theorem world_bij {a : Scene} (ha : Good c a) (hv : see c (liftWorld c a))
    (hu : Uniform (imaging c a)) :
    Function.Bijective (fderiv ℂ (worldImaging c) (liftWorld c a)) := by
  have E : worldImaging c ∘ liftWorld c =ᶠ[𝓝 a] imaging c := by
    filter_upwards [(open_good c).mem_nhds ha,
      (lift_diff c ha).continuousAt ((open_see c).mem_nhds hv)] with b hb h
    change images (pack (readWorld c (liftWorld c b)) _) = _
    rw [(world_chart c b _ hb h).mpr rfl]
    have e : -(liftWorld c b).2.1 = predict c b := by
      funext i j
      obtain ⟨P,Q,_,_,_,H⟩ := rational_cut c i j
      obtain ⟨f,g⟩ := H (pack b 0)
      change -(basisPair c (data (pack b 0)) (par (pack b 0)) i j).1 =
        predict c (dropZ (pack b 0)) i j
      rw [f,g]
      simp [neg_div]
    rw [e]
    rfl
  have D : DifferentiableAt ℂ (worldImaging c) (liftWorld c a) := by
    have W := read_diff c hv
    apply images.differentiableAt.comp (f := fun b => pack (readWorld c b) (-b.2.1))
    apply differentiableAt_pi.mpr
    rintro (j|⟨j,i,k⟩)
    · exact differentiableAt_pi.mp W.fst j
    fin_cases j
    · exact differentiableAt_pi.mp (differentiableAt_pi.mp W.snd.fst i) k
    · exact differentiableAt_pi.mp (differentiableAt_pi.mp W.snd.snd i) k
    · change DifferentiableAt ℂ (fun b : Scene => -b.2.1 i k) _
      fun_prop
  have F := E.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ D (lift_diff c ha)] at F
  have sur : Function.Surjective (fderiv ℂ (worldImaging c) (liftWorld c a)) := by
    intro y
    obtain ⟨x,hx⟩ := (imaging_bij c ha hu).2 y
    rw [← F] at hx
    exact ⟨_,hx⟩
  have dim : finrank ℂ Scene = finrank ℂ InputVec := by
    simp [Scene,ParamVec,ChartVars,Out,InputVec,NineVars,ImageVar,finrank_prod,finrank_pi_fintype]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩


def tangentEquiv {a : Scene} (ha : Good c a) (hv : see c (liftWorld c a))
    (hu : Uniform (imaging c a)) : Scene ≃ₗ[ℂ] InputVec :=
  LinearEquiv.ofBijective (fderiv ℂ (worldImaging c) (liftWorld c a)).toLinearMap
    (world_bij c ha hv hu)

theorem normalized_planes {P B C : Camera ℂ} {N : Normal P B C}
    (hr : Realizes N (leftRow c s) (rightRow c s) (sectionF c s)) :
    ∃ l r : ℂˣ, ∀ i,
      N.e (dualCam P (xs u i)) = l.val • (ax c u s i,U c u s i) ∧
      N.e (dualCam B (ys u i)) = r.val • (dy c u s i,V c u s i) ∧
      N.e (dualCam C (zs u i)) = (zs u i,0) := by
  obtain ⟨l,r,ha,hd,hq,hr⟩ := hr
  refine ⟨l,r,fun i => ⟨?_,?_,N.third _⟩⟩
  · rw [N.first,ha,hq]; rfl
  · rw [N.second,hd,hr]; rfl

theorem covered_world {p : Triple ℂ} (hu : Uniform u) (hp : Covered u p) :
    ∃ (b : Bundle.Pivot) (y : ParamVec), mChart b y = p ∧
      worldImaging b (liftWorld b (coords u y)) = u ∧
      Function.Bijective (fderiv ℂ (worldImaging b) (liftWorld b (coords u y))) := by
  obtain ⟨b,y,rfl,hs,ha,he,_,_,hv,_⟩ := hp
  have H : see b (liftWorld b (coords u y)) := hv
  refine ⟨b,y,rfl,?_,world_bij b ha H (he.symm ▸ hu)⟩
  unfold worldImaging
  rw [(world_chart b _ _ ha H).mpr rfl]
  have e : -(liftWorld b (coords u y)).2.1 = predict b (coords u y) := by
    funext i j
    obtain ⟨P,Q,_,_,_,h⟩ := rational_cut b i j
    obtain ⟨f,g⟩ := h (Sum.elim y u)
    change -(basisPair b u y i j).1 = predict b (coords u y) i j
    change basisPair b u y i j = _ at f
    change predict b (coords u y) i j = _ at g
    rw [f,g]
    simp [neg_div]
  rw [e]
  exact he

end Unlabeled.DegreeLocal
