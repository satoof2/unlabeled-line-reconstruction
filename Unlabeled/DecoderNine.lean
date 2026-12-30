module

public import Unlabeled.Bundle
public import Unlabeled.DecoderOracle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace Unlabeled.DecoderNine
open Bundle DecoderOracle MvPolynomial
open scoped Matrix

variable {R : Type*} [CommRing R]
private theorem map_raw {S : Type*} [CommRing S] (f : R →+* S)
    (p : Pivot) (x : ChartVars → R) (l i j : Fin 3) :
    f (raw p x l i j) = raw p (f ∘ x) l i j := by
  have hq : f ∘ leftRow p x = leftRow p (f ∘ x) := map_homog f _ _
  have hr : f ∘ rightRow p x = rightRow p (f ∘ x) := map_homog f _ _
  have ht : f ∘ fiberRow p x = fiberRow p (f ∘ x) := map_homog f _ _
  revert j
  refine (Fin.forall_iff_succAbove p.2.1).2 ⟨?_,?_⟩
  · simp [raw,present,liftFive,flat,← hq,← hr,← ht]
  · intro k
    simp [raw,present,liftFive,flat,← hq,← hr,← ht]

variable {F : Type} [Field F]

structure Input (F : Type) [Field F] where
  a : Fin 9 → Row F
  b : Fin 9 → Row F
  z : Fin 9 → Row F
  k : Fin 9 → Fin 3
  unit : ∀ i, z i (k i) = 1

abbrev Poly (F : Type) [Field F] := MvPolynomial ChartVars F

variable (d : Input F) (p : Pivot)

def value (x : ChartVars → F) (i : Fin 9) :=
  evaluate (d.a i) (d.b i) (raw p x)

def tensor (i : Fin 9) : Row (Poly F) :=
  evaluate (C ∘ d.a i) (C ∘ d.b i) (raw p X)

theorem eval_tensor (x : ChartVars → F) (i : Fin 9) (l : Fin 3) :
    eval x (tensor d p i l) = value d p x i l := by
  simp [tensor,value,evaluate,dotProduct,map_raw,show eval x ∘ X = x by ext; simp]

def system : System F ChartVars where
  equations := (List.ofFn fun i : Fin 9 => List.ofFn fun j : Fin 3 =>
    tensor d p i j - tensor d p i (d.k i) * C (d.z i j)).flatten
  nonzero := (List.ofFn fun i : Fin 9 =>
    [leftRow p X ⬝ᵥ (C ∘ d.a i), rightRow p X ⬝ᵥ (C ∘ d.b i),
      tensor d p i (d.k i)]).flatten

def Ordinary (x : ChartVars → F) : Prop :=
  ∀ i, leftRow p x ⬝ᵥ d.a i ≠ 0 ∧ rightRow p x ⬝ᵥ d.b i ≠ 0 ∧
    ∃ u : Fˣ, value d p x i = u • d.z i

theorem satisfies_iff (x : ChartVars → F) :
    (system d p).Satisfies x ↔ Ordinary d p x := by
  have he : (eval x : Poly F →+* F) ∘ X = x := by ext; simp
  have hl : eval x ∘ leftRow p X = leftRow p x := by
    have h : eval x ∘ leftRow p X = leftRow p (eval x ∘ X) := map_homog (eval x) _ _
    rwa [he] at h
  have hr : eval x ∘ rightRow p X = rightRow p x := by
    have h : eval x ∘ rightRow p X = rightRow p (eval x ∘ X) := map_homog (eval x) _ _
    rwa [he] at h
  have el (j : Fin 3) : eval x (leftRow p X j) = leftRow p x j := congrFun hl j
  have er (j : Fin 3) : eval x (rightRow p X j) = rightRow p x j := congrFun hr j
  have flatten {n : ℕ} (f : Fin n → List (Poly F)) (P : Poly F → Prop) :
      (∀ t ∈ (List.ofFn f).flatten, P t) ↔ ∀ i, ∀ t ∈ f i, P t := by
    constructor
    · exact fun h i t ht => h t (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,ht⟩)
    · intro h t ht
      obtain ⟨l,hl,ht⟩ := List.mem_flatten.mp ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact h i t ht
  have ofn {n : ℕ} (f : Fin n → Poly F) (P : Poly F → Prop) :
      (∀ t ∈ List.ofFn f, P t) ↔ ∀ i, P (f i) := by
    exact ⟨fun h i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩),fun h t ht => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      exact h i⟩
  simp only [System.Satisfies,system,flatten,ofn,List.forall_mem_cons,
    map_sub,map_mul,eval_C,eval_tensor,sub_eq_zero,dotProduct,map_sum,el,er,Function.comp_apply]
  constructor
  · rintro ⟨h,g⟩ i
    exact ⟨(g i).1,(g i).2.1,Units.mk0 _ (g i).2.2.1,funext (h i)⟩
  · intro h
    have aux (i : Fin 9) : value d p x i (d.k i) ≠ 0 ∧
        ∀ j, value d p x i j = value d p x i (d.k i) * d.z i j := by
      obtain ⟨u,hu⟩ := (h i).2.2
      simp [hu,Units.smul_def,d.unit]
    exact ⟨fun i => (aux i).2,fun i => ⟨(h i).1,(h i).2.1,(aux i).1,by simp⟩⟩

variable {ι : F →+* ℂ} (O : Oracle.{0} ι)

def roots : List (Pivot × (ChartVars → F)) :=
  (Finset.univ : Finset Pivot).toList.flatMap fun a =>
    (O.solve (system d a)).map (Prod.mk a)

theorem mem_roots (x : ChartVars → F) :
    (p,x) ∈ roots d O ↔ (system d p).Required ι x := by
  simp [roots,O.spec]

theorem roots_sound (x : ChartVars → F) (hx : (p,x) ∈ roots d O) :
    Ordinary d p x :=
  (satisfies_iff d p x).mp ((system d p).satisfies_of_required ι ((mem_roots d p O x).mp hx))

open scoped ComplexConjugate in
theorem real_roots (a : Input ℝ) (o : Oracle.{0} Complex.ofRealHom) (z : ChartVars → ℂ) :
    (∃ x, (p,x) ∈ roots a o ∧ Complex.ofRealHom ∘ x = z) ↔
      ((system a p).complexify Complex.ofRealHom).Isolated z ∧ ∀ i, conj (z i) = z i := by
  simp only [mem_roots,System.real_iff]

/-- The linear splitting over the input field, including the real case. -/
def sectionAD (x : ChartVars → F) : Eighteen F :=
  fun l => liftFive p.2.1 (flat F (fiberRow p x) l)

theorem section_spec (x : ChartVars → F) :
    Bundle.tensor (leftRow p x) (rightRow p x) (sectionAD p x) = raw p x ∧
      ∀ l, (sectionAD p x l).2 p.2.1 = 0 :=
  ⟨rfl, fun l => by simp [sectionAD,liftFive]⟩

def locus (t : ↥(M F)) : Prop :=
  ∀ i, t.val.1.rep ⬝ᵥ d.a i ≠ 0 ∧ t.val.2.1.rep ⬝ᵥ d.b i ≠ 0 ∧
    ∃ u : Fˣ, evaluate (d.a i) (d.b i) t.val.2.2.rep = u • d.z i

open Projectivization in
theorem chart_iff (x : ChartVars → F) :
    locus d (mParam p x) ↔ (system d p).Satisfies x := by
  have hl : leftRow p x ≠ 0 := fun h => one_ne_zero
    ((homog_same p.1 (x ∘ Sum.inl)).symm.trans (congrFun h p.1))
  have hr : rightRow p x ≠ 0 := fun h => one_ne_zero
    ((homog_same p.2.1 (fun i => x (.inr (.inl i)))).symm.trans (congrFun h p.2.1))
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep _ hl (K := F)
  obtain ⟨b,hb⟩ := exists_smul_eq_mk_rep _ hr (K := F)
  obtain ⟨c,hc⟩ := exists_smul_eq_mk_rep _ (raw_ne p x) (K := F)
  change _ = (mChart p x).1.rep at ha
  change _ = (mChart p x).2.1.rep at hb
  change _ = (mChart p x).2.2.rep at hc
  rw [satisfies_iff]
  unfold locus Ordinary value
  dsimp only [mParam]
  simp only [← ha,← hb,← hc,Units.smul_def,smul_dotProduct,map_smul,smul_eq_mul,
    ne_eq,mul_eq_zero,a.ne_zero,b.ne_zero,false_or]
  refine forall_congr' fun i => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u,h⟩
    refine ⟨c⁻¹ * u,?_⟩
    rw [Units.val_mul,mul_smul,← h]
    rw [← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
  · rintro ⟨u,h⟩
    exact ⟨c*u,by rw [Units.val_mul,mul_smul,h]⟩

def IsolatedPoint (a : Input ℂ) (t : ↥(M ℂ)) : Prop :=
  locus a t ∧ ∃ U, @IsOpen _ (mAtlas ℂ).topology U ∧ t ∈ U ∧
    ∀ s ∈ U, locus a s → s = t

theorem isolated_iff (a : Input ℂ) (x : ChartVars → ℂ) :
    IsolatedPoint a (mParam p x) ↔ (system a p).Isolated x := by
  refine and_congr (chart_iff a p x) ?_
  constructor
  · rintro ⟨U,hU,hx,hu⟩
    obtain ⟨S,hS⟩ := isOpen_zariski_iff.mp ((mAtlas ℂ).isOpen_iff.mp hU p)
    change x ∈ (mAtlas ℂ).chart p ⁻¹' U at hx
    rw [hS] at hx
    obtain ⟨q,hq,hn⟩ := hx
    refine ⟨q,hn,fun y hy hny => (mAtlas ℂ).injective p (hu _ ?_ ((chart_iff a p y).mpr hy))⟩
    change y ∈ (mAtlas ℂ).chart p ⁻¹' U
    rw [hS]
    exact ⟨q,hq,hny⟩
  · rintro ⟨q,hn,hq⟩
    refine ⟨_,(mAtlas ℂ).isOpen_chart_image p (isOpen_ne_zero q),⟨x,hn,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩ hs
    exact congrArg (mParam p) (hq y ((chart_iff a p y).mp hs) hy)

theorem capture (a : Input ℂ) (o : Oracle.{0} (RingHom.id ℂ)) (t : ↥(M ℂ)) :
    IsolatedPoint a t ↔ ∃ w ∈ roots a o, mParam w.1 w.2 = t := by
  constructor
  · intro h
    obtain ⟨b,x,hx⟩ := (mAtlas ℂ).cover t
    refine ⟨(b,x),?_,hx⟩
    rw [mem_roots,System.complex_iff,← isolated_iff]
    rw [← hx] at h; exact h
  · rintro ⟨⟨b,x⟩,hx,rfl⟩
    exact (isolated_iff b a x).mpr ((System.complex_iff _ _).mp ((mem_roots a b o x).mp hx))


abbrev Data (F : Type) [Field F] := OrderedData F 9 (Fin 3)
abbrev Mat (F : Type) := Matrix (Fin 3) (Fin 4) F

/-- The fourth coordinate is written first. -/
def matrices (x : ChartVars → F) : Fin 3 → Mat F :=
  ![Matrix.of fun i => Fin.cons (leftRow p x i) (fun l => (sectionAD p x l).1 i),
    Matrix.of fun i => Fin.cons (rightRow p x i) (fun l => (sectionAD p x l).2 i),
    Matrix.of fun i => Fin.cons 0 (Pi.single i 1)]

variable (h : Data F)

def Separate (c : Fin 3 → Camera F) : Prop :=
  ∀ i, backproj (c 0) (h 0 i) ≠ backproj (c 1) (h 1 i)

def lift (c : Fin 3 → Camera F) (hs : Separate h c) : World F 9 :=
  fun i => backprojLine (hs i)

theorem lift_eq (s : Scene F 9 (Fin 3)) (he : s.ordered = h) (hs : Separate h s.camera) :
    lift h s.camera hs = s.world := by
  funext i
  symm
  apply Line.ext
  refine Submodule.eq_of_le_of_finrank_eq ?_
    ((s.world i).finrank_eq.trans (lift h s.camera hs i).finrank_eq.symm)
  exact le_inf ((imageLine_eq_iff_le_backproj ((s.valid 0).visible i) _).mp
    (congrFun (congrFun he 0) i))
    ((imageLine_eq_iff_le_backproj ((s.valid 1).visible i) _).mp
    (congrFun (congrFun he 1) i))

open Classical in
def checkViews (c : Fin 3 → Camera F) : List (Scene F 9 (Fin 3)) :=
  if hs : Separate h c then
    if hv : ∀ j, Valid (c j) (lift h c hs) then
      let s : Scene F 9 (Fin 3) := ⟨lift h c hs,c,hv⟩
      if s.ordered = h then [s] else []
    else []
  else []

theorem mem_checkViews (c : Fin 3 → Camera F) (s : Scene F 9 (Fin 3)) :
    s ∈ checkViews h c ↔ s.camera = c ∧ Separate h c ∧ s.ordered = h := by
  classical
  constructor
  · unfold checkViews
    split <;> [skip; simp]
    split <;> [skip; simp]
    dsimp only
    split <;> [skip; simp]
    intro hm
    rw [List.mem_singleton] at hm
    subst s
    exact ⟨rfl,by assumption,by assumption⟩
  · rintro ⟨rfl,hs,he⟩
    have hw := lift_eq h s he hs
    have hv : ∀ j, Valid (s.camera j) (lift h s.camera hs) := hw.symm ▸ s.valid
    have eq : (⟨lift h s.camera hs,s.camera,hv⟩ : Scene F 9 (Fin 3)) = s :=
      Scene.ext hw rfl
    simp only [checkViews,dite_eq_left hs,dite_eq_left hv,eq,he,ite_true,List.mem_singleton]

open Classical in
def checkMatrices (m : Fin 3 → Mat F) : List (Scene F 9 (Fin 3)) :=
  if hr : ∀ j, (m j).rank = 3 then checkViews h (fun j => Camera.mk' _ (hr j)) else []

def scenes : List (Scene F 9 (Fin 3)) :=
  (roots d O).flatMap fun w => checkMatrices h (matrices w.1 w.2)

theorem mem_scenes (s : Scene F 9 (Fin 3)) :
    s ∈ scenes d O h ↔ ∃ b x, (system d b).Required ι x ∧
      ∃ hr : ∀ j, (matrices b x j).rank = 3,
        s.camera = (fun j => Camera.mk' _ (hr j)) ∧ Separate h s.camera ∧ s.ordered = h := by
  classical
  have aux (m : Fin 3 → Mat F) : s ∈ checkMatrices h m ↔
      ∃ hr : ∀ j, (m j).rank = 3,
        s.camera = (fun j => Camera.mk' _ (hr j)) ∧ Separate h s.camera ∧ s.ordered = h := by
    unfold checkMatrices
    split
    · rename_i hr
      rw [mem_checkViews]
      exact ⟨fun ⟨e,hc,he⟩ => ⟨hr,e,e.symm ▸ hc,he⟩,
        fun ⟨_,e,hc,he⟩ => ⟨e,e ▸ hc,he⟩⟩
    · rename_i hn
      simp [hn]
  simp only [scenes,List.mem_flatMap,Prod.exists,mem_roots,aux]


open Matrix
open scoped MatrixGroups

private def join : (Row F × F) ≃ₗ[F] Transfer.V4 F where
  toFun v := Fin.cons v.2 v.1
  invFun v := (fun i => v i.succ,v 0)
  left_inv v := by simp
  right_inv v := by ext i; cases i using Fin.cases <;> simp
  map_add' v w := by ext i; cases i using Fin.cases <;> simp
  map_smul' a v := by ext i; cases i using Fin.cases <;> simp

private theorem act (Φ : Transfer.V4 F ≃ₗ[F] Transfer.V4 F) :
    ∃ g : PGL(4,F), ∀ (b : Camera F) (m : Mat F) (a : Fˣ),
      (∀ i, m i = a.val • Φ (Transfer.dualCam b (Pi.single i 1))) →
      ∃ hr : m.rank = 3, g • b = Camera.mk' m hr := by
  let M : Matrix (Fin 4) (Fin 4) F := LinearMap.toMatrix' Φ.toLinearMap
  let M_inv : Matrix (Fin 4) (Fin 4) F := LinearMap.toMatrix' Φ.symm.toLinearMap
  have hMM : M * M_inv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : Φ.toLinearMap.comp Φ.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => Φ.apply_symm_apply v
    rw [hcomp, LinearMap.toMatrix'_id]
  have hM'M : M_inv * M = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : Φ.symm.toLinearMap.comp Φ.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => Φ.symm_apply_apply v
    rw [hcomp, LinearMap.toMatrix'_id]
  let G : GL (Fin 4) F :=
    { val := M_invᵀ
      inv := Mᵀ
      val_inv := by rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, hM'M, Matrix.transpose_one] }
  have hG_inv : (G⁻¹).val = Mᵀ := rfl
  have hMv : ∀ v : Transfer.V4 F, M *ᵥ v = Φ v := fun v => by
    simp [M, LinearMap.toMatrix'_mulVec]
  refine ⟨Matrix.ProjGenLinGroup.mk G,?_⟩
  intro b m a hm
  have eq : m = a.val • (b.matrix * (G⁻¹).val) := by
    ext i j
    have e := congrFun (hm i) j
    rw [← hMv] at e
    simpa [hG_inv,Transfer.dualCam,Matrix.mulVec,dotProduct,Matrix.mul_apply,mul_comm] using e
  have hr : m.rank = 3 := by
    rw [eq,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero a.ne_zero),
      rank_mul_inv,b.rank_matrix]
  refine ⟨hr,?_⟩
  rw [mk_smul_camera,← b.mk'_matrix,Camera.smul_mk',Camera.mk'_eq_iff]
  exact ⟨a⁻¹,by rw [eq]; exact inv_smul_smul a _⟩

variable (s : Nine F) (N : Transfer.Normal (s.camera 0) (s.camera 1) (s.camera 2))

def Represents (x : ChartVars → F) : Prop :=
  ∃ a b c : Fˣ, leftRow p x = a.val • rowOf N.q ∧ rightRow p x = b.val • rowOf N.r ∧
    raw p x = c.val • transferTensor N.A N.D N.q N.r

theorem recover (x : ChartVars → F) (hx : Represents p s N x) :
    ∃ (g : PGL(4,F)) (hr : ∀ j, (matrices p x j).rank = 3),
      (g • s : Nine F).camera = fun j => Camera.mk' _ (hr j) := by
  obtain ⟨a,b,c,hq,hr,ht⟩ := hx
  let k := c / (a*b)
  have hk : a.val * b.val * k.val = c.val := by
    change _ * _ * (↑(c / (a*b)) : F) = _
    rw [← Units.val_mul,← Units.val_mul,mul_div_cancel]
  let f : Eighteen F := fun l =>
    ((a.val*k.val) • (coefficients N.A N.D l).1,(b.val*k.val) • (coefficients N.A N.D l).2)
  have hf : Bundle.tensor (leftRow p x) (rightRow p x) f = raw p x := by
    rw [hq,hr,ht,← hk]
    ext l i j
    simp [Bundle.tensor,present,f,transferTensor]
    ring
  have hi : leftRow p x p.1 = 1 := homog_same _ _
  have hj : rightRow p x p.2.1 = 1 := homog_same _ _
  have hz : sectionAD p x - f ∈ LinearMap.ker (Bundle.tensor (leftRow p x) (rightRow p x)) :=
    LinearMap.mem_ker.mpr (by rw [map_sub,hf,(section_spec p x).1,sub_self])
  rw [tensor_exact hi hj] at hz
  obtain ⟨w,hw⟩ := hz
  let Φ := (N.e.trans (Transfer.block k.val k.ne_zero w)).trans join
  obtain ⟨g,hg⟩ := act Φ
  have allj (j : Fin 3) : ∃ r : (matrices p x j).rank = 3,
      g • s.camera j = Camera.mk' _ r := by
    fin_cases j
    · apply hg _ _ a
      intro i
      change Fin.cons (leftRow p x i) (fun l => (sectionAD p x l).1 i) = (a).val • join
        (Transfer.block k.val k.ne_zero w (N.e (Transfer.dualCam (s.camera 0) (Pi.single i 1))))
      rw [N.first]
      ext j
      cases j using Fin.cases with
      | zero => simp [join,Transfer.block,hq,rowOf]
      | succ l =>
        have e := congrArg (fun t : Eighteen F => (t l).1 i) hw
        simp [columns,column,hq,f,coefficients,rowOf] at e
        simp [join,Transfer.block]
        linear_combination -e
    · apply hg _ _ b
      intro i
      change Fin.cons (rightRow p x i) (fun l => (sectionAD p x l).2 i) = (b).val • join
        (Transfer.block k.val k.ne_zero w (N.e (Transfer.dualCam (s.camera 1) (Pi.single i 1))))
      rw [N.second]
      ext j
      cases j using Fin.cases with
      | zero => simp [join,Transfer.block,hr,rowOf]
      | succ l =>
        have e := congrArg (fun t : Eighteen F => (t l).2 i) hw
        simp [columns,column,hr,f,coefficients,rowOf] at e
        simp [join,Transfer.block]
        linear_combination -e
    · apply hg _ _ k⁻¹
      intro i
      change Fin.cons (0 : F) (Pi.single i 1) = (k⁻¹).val • join
        (Transfer.block k.val k.ne_zero w (N.e (Transfer.dualCam (s.camera 2) (Pi.single i 1))))
      rw [N.third]
      ext j
      cases j using Fin.cases <;> simp [join,Transfer.block]
  choose r e using allj
  exact ⟨g,r,funext e⟩


def Input.extend (e : F →+* ℂ) : Input ℂ where
  a i := e ∘ d.a i
  b i := e ∘ d.b i
  z i := e ∘ d.z i
  k := d.k
  unit i := by simp [d.unit]

theorem system_extend (e : F →+* ℂ) :
    (system d p).complexify e = system (Input.extend d e) p := by
  let f : Poly F →+* Poly ℂ := MvPolynomial.map e
  have he : f ∘ X = X := by ext; simp [f]
  have hl : f ∘ leftRow p X = leftRow p X := by
    have h : f ∘ leftRow p X = leftRow p (f ∘ X) := map_homog f _ _
    rwa [he] at h
  have hr : f ∘ rightRow p X = rightRow p X := by
    have h : f ∘ rightRow p X = rightRow p (f ∘ X) := map_homog f _ _
    rwa [he] at h
  have el (j : Fin 3) : MvPolynomial.map e (leftRow p X j) = leftRow p X j := congrFun hl j
  have er (j : Fin 3) : MvPolynomial.map e (rightRow p X j) = rightRow p X j := congrFun hr j
  have et (l i j : Fin 3) : MvPolynomial.map e (raw p X l i j) = raw p X l i j := by
    simpa only [he] using map_raw f p X l i j
  simp [system,System.complexify,Function.comp_def,Input.extend,
    tensor,evaluate,dotProduct,el,er,et]

theorem capture_scene (x : ChartVars → F) (ho : Bundle.Ordinary s N)
    (hx : Represents p s N x)
    (hi : IsolatedPoint (Input.extend d ι) (mParam p (ι ∘ x))) :
    ∃ g : PGL(4,F), (g • s : Nine F) ∈ scenes d O s.ordered := by
  obtain ⟨g,r,he⟩ := recover p s N x hx
  refine ⟨g,(mem_scenes d O _ _).mpr ⟨p,x,?_,r,he,?_,Scene.ordered_smul g s⟩⟩
  · unfold System.Required
    rw [system_extend]
    exact (isolated_iff _ _ _).mp hi
  · intro i
    have hc : Clear (s.camera 0) (s.camera 1) (s.ordered 0 i) :=
      ho.2.1 (⟨(0,1),by decide⟩,i)
    exact backproj_ne_of_not_center_le (clear_smul g hc).not_le

open Projectivization in
theorem represents_of_chart (x : ChartVars → F)
    (hq : rowOf N.q ≠ 0) (hr : rowOf N.r ≠ 0)
    (ht : transferTensor N.A N.D N.q N.r ≠ 0)
    (he : mChart p x = (mk F _ hq,mk F _ hr,mk F _ ht)) :
    Represents p s N x := by
  have hl : leftRow p x ≠ 0 := fun h => one_ne_zero
    ((homog_same p.1 (x ∘ Sum.inl)).symm.trans (congrFun h p.1))
  have hb : rightRow p x ≠ 0 := fun h => one_ne_zero
    ((homog_same p.2.1 (fun i => x (.inr (.inl i)))).symm.trans (congrFun h p.2.1))
  obtain ⟨a,ha⟩ := (mk_eq_mk_iff F _ _ hl hq).mp (congrArg Prod.fst he)
  obtain ⟨b,hh⟩ := (mk_eq_mk_iff F _ _ hb hr).mp (congrArg (fun t => t.2.1) he)
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff F _ _ (raw_ne p x) ht).mp (congrArg (fun t => t.2.2) he)
  exact ⟨a,b,c,ha.symm,hh.symm,hc.symm⟩

theorem pivot_exists (z : ImageLine F) : ∃ j, z.rep j ≠ 0 := by
  by_contra! h
  exact z.rep_ne_zero (funext h)

def input : Input F where
  a i := (h 0 i).rep
  b i := (h 1 i).rep
  k i := (pivot_exists (h 2 i)).choose
  z i := ((h 2 i).rep (pivot_exists (h 2 i)).choose)⁻¹ • (h 2 i).rep
  unit i := inv_mul_cancel₀ (pivot_exists (h 2 i)).choose_spec

def decode := scenes (input h) O h

theorem decode_sound (t : Nine F) (ht : t ∈ decode O h) : t.ordered = h := by
  obtain ⟨_,_,_,_,_,_,he⟩ := (mem_scenes _ _ _ _).mp ht
  exact he


theorem ordinary_cover (ho : Bundle.Ordinary s N) :
    ∃ b x, Represents b s N x := by
  obtain ⟨hq,hr,ht,hm,_⟩ := ordinary_solution ho
  obtain ⟨b,x,hx⟩ := mChart_cover _ hm
  exact ⟨b,x,represents_of_chart b s N x hq hr ht hx⟩

theorem decode_complete (ho : Bundle.Ordinary s N)
    (hi : ∀ b x, Represents b s N x →
      IsolatedPoint (Input.extend (input s.ordered) ι) (mParam b (ι ∘ x))) :
    ∃ g : PGL(4,F), (g • s : Nine F) ∈ decode O s.ordered := by
  obtain ⟨b,x,hx⟩ := ordinary_cover s N ho
  exact capture_scene _ b O s N x ho hx (hi b x hx)

end Unlabeled.DecoderNine
