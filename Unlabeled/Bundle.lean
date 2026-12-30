module

public import Unlabeled.TransferGraph
public import Unlabeled.TransferScale
public import Unlabeled.Lifts
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace Unlabeled.Bundle
open Module Transfer
open scoped Matrix LinearAlgebra.Projectivization

/-! The splitting is polynomial after normalizing q and r. It works over
commutative rings, including coordinate rings on the restricted base. -/
section Split
variable {R : Type*} [CommRing R]
abbrev Row (R : Type*) := Fin 3 → R
abbrev Presentation (R : Type*) := Row R × Row R
abbrev Coeff (R : Type*) := Fin 3 → Fin 3 → R
abbrev Five (R : Type*) := Row R × (Fin 2 → R)
abbrev Fifteen (R : Type*) := Fin 3 → Five R
abbrev Eighteen (R : Type*) := Fin 3 → Presentation R

def present (q r : Row R) : Presentation R →ₗ[R] Coeff R where
  toFun f i j := f.1 i * r j - q i * f.2 j
  map_add' f g := by ext; simp; ring
  map_smul' c f := by ext; simp; ring

def W (q r : Row R) := LinearMap.range (present q r)
abbrev E (q r : Row R) := Fin 3 → ↥(W q r)

def column (q r : Row R) : R →ₗ[R] Presentation R where
  toFun c := (c • q,c • r)
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [mul_smul]

def columns (q r : Row R) : Row R →ₗ[R] Eighteen R where
  toFun w i := column q r (w i)
  map_add' _ _ := by ext i <;> simp
  map_smul' _ _ := by ext i <;> simp [column,mul_assoc]

def tensor (q r : Row R) : Eighteen R →ₗ[R] (Fin 3 → Coeff R) where
  toFun f i := present q r (f i)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

def liftFive (j : Fin 3) : Five R →ₗ[R] Presentation R where
  toFun f := (f.1,Fin.insertNth (α := fun _ => R) j 0 f.2)
  map_add' f g := by
    refine Prod.ext rfl (funext ?_)
    exact (Fin.forall_iff_succAbove j).2 ⟨by simp,fun k => by simp⟩
  map_smul' c f := by
    refine Prod.ext rfl (funext ?_)
    exact (Fin.forall_iff_succAbove j).2 ⟨by simp,fun k => by simp⟩

def readFive (r : Row R) (i j : Fin 3) : Coeff R →ₗ[R] Five R where
  toFun g := (fun l => g l j,fun k => g i j * r (j.succAbove k) - g i (j.succAbove k))
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp; ring

variable {q r : Row R} {i j : Fin 3}

theorem present_column (q r : Row R) (c : R) : present q r (column q r c) = 0 := by
  ext; simp [present,column]; ring

theorem tensor_columns (q r : Row R) (w : Row R) : tensor q r (columns q r w) = 0 :=
  funext fun i => present_column q r (w i)

theorem read_lift (hi : q i = 1) (hj : r j = 1) (g : Five R) :
    readFive r i j (present q r (liftFive j g)) = g := by
  ext <;> simp [readFive,present,liftFive,hi,hj]

theorem decompose (hi : q i = 1) (hj : r j = 1) (f : Presentation R) :
    liftFive j (readFive r i j (present q r f)) + column q r (f.2 j) = f := by
  apply Prod.ext
  · ext; simp [liftFive,readFive,present,column,hj]; ring
  · apply funext
    refine (Fin.forall_iff_succAbove j).2 ⟨?_,?_⟩
    · simp [liftFive,column,hj]
    · intro k
      simp [liftFive,readFive,present,column,hi,hj]
      ring

theorem split_exact (hi : q i = 1) (hj : r j = 1) :
    LinearMap.ker (present q r) = LinearMap.range (column q r) := by
  ext f
  constructor
  · intro h
    have e := decompose hi hj f
    rw [LinearMap.mem_ker.mp h,map_zero,map_zero,zero_add] at e
    exact ⟨_,e⟩
  · rintro ⟨c,rfl⟩
    exact present_column q r c

theorem tensor_exact (hi : q i = 1) (hj : r j = 1) :
    LinearMap.ker (tensor q r) = LinearMap.range (columns q r) := by
  ext f
  constructor
  · intro h
    refine ⟨fun l => (f l).2 j,funext fun l => ?_⟩
    have e := decompose hi hj (f l)
    have hz : present q r (f l) = 0 := congrFun (LinearMap.mem_ker.mp h) l
    rw [hz,map_zero,map_zero,zero_add] at e
    exact e
  · rintro ⟨w,rfl⟩
    exact tensor_columns q r w

def trivialW (hi : q i = 1) (hj : r j = 1) : Five R ≃ₗ[R] ↥(W q r) where
  toFun g := ⟨present q r (liftFive j g),_,rfl⟩
  invFun g := readFive r i j g.val
  left_inv := read_lift hi hj
  right_inv := by
    rintro ⟨_,f,rfl⟩
    apply Subtype.ext
    have e := congrArg (present q r) (decompose hi hj f)
    rw [map_add,present_column,add_zero] at e
    exact e
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

def trivialE (hi : q i = 1) (hj : r j = 1) : Fifteen R ≃ₗ[R] E q r :=
  LinearEquiv.piCongrRight fun _ => trivialW hi hj

def splitF (hi : q i = 1) (hj : r j = 1) : Eighteen R ≃ₗ[R] Row R × Fifteen R where
  toFun f := (fun l => (f l).2 j, fun l => readFive r i j (present q r (f l)))
  invFun g l := liftFive j (g.2 l) + column q r (g.1 l)
  left_inv f := funext fun l => decompose hi hj (f l)
  right_inv g := by
    apply Prod.ext
    · ext; simp [liftFive,column,hj]
    · funext l
      dsimp only
      rw [map_add,present_column,add_zero,read_lift hi hj]
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

theorem split_columns (hi : q i = 1) (hj : r j = 1) (w : Row R) :
    splitF hi hj (columns q r w) = (w,0) := by
  apply Prod.ext
  · ext; simp [splitF,columns,column,hj]
  · funext l
    change readFive r i j (present q r (column q r (w l))) = 0
    rw [present_column,map_zero]

end Split

section Evaluation
variable {R : Type*} [CommRing R]

def evaluate (x y : Row R) : (Fin 3 → Coeff R) →ₗ[R] Row R where
  toFun g l := ∑ i, x i * (g l i ⬝ᵥ y)
  map_add' g h := by ext; simp [add_dotProduct,mul_add,Finset.sum_add_distrib]
  map_smul' c g := by
    ext; simp only [Pi.smul_apply,smul_dotProduct,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem eval_tensor (q r x y : Row R) (f : Eighteen R) (l : Fin 3) :
    evaluate x y (tensor q r f) l =
      (r ⬝ᵥ y) * ((f l).1 ⬝ᵥ x) - (q ⬝ᵥ x) * ((f l).2 ⬝ᵥ y) := by
  simp [evaluate,tensor,present,dotProduct,Fin.sum_univ_three]
  ring

/-- The two coordinates of the quotient by the normalized target line. -/
def project (z : Row R) (p : Fin 3) : Row R →ₗ[R] (Fin 2 → R) where
  toFun v k := v (p.succAbove k) - z (p.succAbove k) * v p
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

theorem project_zero {z : Row R} {p : Fin 3} (hp : z p = 1) (v : Row R) :
    project z p v = 0 ↔ ∃ c : R, v = c • z := by
  constructor
  · intro h
    refine ⟨v p,funext ((Fin.forall_iff_succAbove p).2 ⟨by simp [hp],fun k => ?_⟩)⟩
    have e := congrFun h k
    simpa [project,sub_eq_zero,mul_comm] using e
  · rintro ⟨c,rfl⟩
    ext; simp [project,hp]

def equations (q r x y z : Row R) (p : Fin 3) : Eighteen R →ₗ[R] (Fin 2 → R) :=
  (project z p).comp ((evaluate x y).comp (tensor q r))

theorem equations_columns (q r x y z : Row R) (p : Fin 3) (w : Row R) :
    equations q r x y z p (columns q r w) = 0 := by
  simp [equations,tensor_columns]

theorem base_zero {q r x y : Row R} (hx : q ⬝ᵥ x = 0) (hy : r ⬝ᵥ y = 0)
    (z : Row R) (p : Fin 3) (f : Eighteen R) : equations q r x y z p f = 0 := by
  have he : evaluate x y (tensor q r f) = 0 := by ext; simp [eval_tensor,hx,hy]
  simp [equations,he]

abbrev Tracks (R : Type*) := Fin 9 → Row R

def restricted (J : Finset (Fin 9)) (q r : Row R) (x y z : Tracks R) (p : Fin 9 → Fin 3) :
    Eighteen R →ₗ[R] ({i // i ∉ J} → Fin 2 → R) :=
  LinearMap.pi fun i => equations q r (x i) (y i) (z i) (p i)

theorem restricted_iff (J : Finset (Fin 9)) {q r : Row R} {x y : Tracks R}
    (hx : ∀ i ∈ J, q ⬝ᵥ x i = 0) (hy : ∀ i ∈ J, r ⬝ᵥ y i = 0)
    (z : Tracks R) (p : Fin 9 → Fin 3) (f : Eighteen R) :
    restricted J q r x y z p f = 0 ↔ ∀ i, equations q r (x i) (y i) (z i) (p i) f = 0 := by
  constructor
  · intro h i
    by_cases hi : i ∈ J
    · exact base_zero (hx i hi) (hy i hi) _ _ _
    exact congrFun h ⟨i,hi⟩
  · exact fun h => funext fun i => h i

theorem restricted_columns (J : Finset (Fin 9)) (q r : Row R) (x y z : Tracks R)
    (p : Fin 9 → Fin 3) (w : Row R) : restricted J q r x y z p (columns q r w) = 0 :=
  funext fun _ => equations_columns _ _ _ _ _ _ _

end Evaluation

variable {F : Type*} [Field F]

theorem rankW {q r : Row F} {i j : Fin 3} (hi : q i = 1) (hj : r j = 1) :
    finrank F (W q r) = 5 := by
  rw [← (trivialW hi hj).finrank_eq]
  simp [Five,Row,finrank_prod]

theorem rankE {q r : Row F} {i j : Fin 3} (hi : q i = 1) (hj : r j = 1) :
    finrank F (E q r) = 15 := by
  rw [← (trivialE hi hj).finrank_eq]
  simp [Fifteen,Five,Row,finrank_pi_fintype,finrank_prod]

def baseRows (J : Finset (Fin 9)) (x : Tracks F) :=
  (Submodule.span F (Set.range (fun i : ↥J => x i))).dualAnnihilator

theorem rankBase (J : Finset (Fin 9)) (x : Tracks F)
    (h : LinearIndependent F (fun i : ↥J => x i)) :
    finrank F (baseRows J x) = 3 - J.card := by
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (Submodule.span F (Set.range (fun i : ↥J => x i)))
  rw [finrank_span_eq_card h,finrank_fin_fun,Fintype.card_coe] at he
  unfold baseRows
  omega

theorem residual_count (J : Finset (Fin 9)) (h : J.card ≤ 2) :
    Fintype.card ({i // i ∉ J} × Fin 2) = 14 + 2 * (2 - J.card) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_subtype_compl]
  simp only [Fintype.card_fin,Fintype.card_coe]
  omega

section Ordinary
open Matrix MvPolynomial
open scoped MatrixGroups

abbrev Nine (F : Type*) [Field F] := Scene F 9 (Fin 3)
abbrev Test := {p : Fin 3 × Fin 3 // p.1 ≠ p.2} × Fin 9

/-- The other center is not on the back-projection plane. -/
def Clear (p c : Camera F) (h : ImageLine F) : Prop :=
  ∀ v ∈ c.center, v ∈ backproj p h → v = 0

def ordinaryTest (t : Test) (s : Nine F) :=
  Clear (s.camera t.1.val.1) (s.camera t.1.val.2) (s.ordered t.1.val.1 t.2)

theorem clear_smul {p c : Camera F} {h : ImageLine F} (g : PGL(4,F)) (hc : Clear p c h) :
    Clear (g • p) (g • c) h := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk G =>
  rw [mk_smul_camera,mk_smul_camera]
  intro v hv hv'
  have eq : (G⁻¹).val *ᵥ v = 0 := by
    apply hc
    · rw [← c.mk'_matrix,Camera.smul_mk',Camera.center_mk',LinearMap.mem_ker,
        Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec] at hv
      exact hv
    · rw [← p.mk'_matrix,Camera.smul_mk',mem_backproj_iff] at hv'
      obtain ⟨a,ha,he⟩ := Camera.exists_smul_eq_matrix ((rank_mul_inv G p.matrix).trans p.rank_matrix)
      rw [← he,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,dotProduct_smul,smul_eq_mul] at hv'
      exact (mem_backproj_iff _ _ _).mpr ((mul_eq_zero.mp hv').resolve_left ha)
  exact Matrix.eq_zero_of_mulVec_eq_zero ((Matrix.isUnit_iff_isUnit_det _).mp (G⁻¹).isUnit).ne_zero eq

theorem ordinary_invariant (t : Test) : IsSceneInvariant (ordinaryTest t : Nine F → Prop) := by
  intro g s h
  unfold ordinaryTest
  rw [Scene.ordered_smul]
  exact clear_smul g h

private abbrev SV := SourceVar 9 (Fin 3)
private def piv : SourcePivot 9 (Fin 3) := (fun _ => 1, fun _ => 0)

private def stack {R : Type*} [CommRing R] (t : Test) (x : SV → R) : Matrix (Fin 4) (Fin 4) R :=
  let B := chartMat piv x t.1.val.2
  let a := (chartMat piv x t.1.val.1)ᵀ *ᵥ chartImage piv x t.1.val.1 t.2
  Matrix.of ![B 0,B 1,B 2,a]

private theorem eval_stack (t : Test) (x : SV → F) :
    eval x (stack t X).det = (stack t x).det := by
  rw [RingHom.map_det]
  congr 1
  have hm (j : Fin 3) : (chartMat piv X j).map (eval x) = chartMat piv x j := by
    rw [map_chartMat,eval_comp_X]
  have ev (j : Fin 3) (i : Fin 9) (k : Fin 4) :
      eval x (((chartMat piv X j)ᵀ *ᵥ chartImage piv X j i) k) =
        ((chartMat piv x j)ᵀ *ᵥ chartImage piv x j i) k := by
    rw [RingHom.map_mulVec,eval_chartImage,← hm j]
    rfl
  ext i k
  fin_cases i
  · exact congrArg (fun m : Matrix (Fin 3) (Fin 4) F => m 0 k) (hm _)
  · exact congrArg (fun m : Matrix (Fin 3) (Fin 4) F => m 1 k) (hm _)
  · exact congrArg (fun m : Matrix (Fin 3) (Fin 4) F => m 2 k) (hm _)
  · exact ev _ _ _

private theorem stack_witness (t : Test) : ∃ x : SV → F, (stack t x).det ≠ 0 := by
  let D (j : Fin 3) := if j = t.1.val.1 then thirdMatrix F else lastMatrix F
  let f (j : Fin 3) := (matEquiv F).symm (D j)
  let x : SV → F := Sum.elim (fun _ => 0) (fun u => f u.1 u.2.succ)
  have hf (j : Fin 3) : f j 0 = 1 := by unfold f D; split <;> rfl
  have hm (j : Fin 3) : chartMat piv x j = D j := by
    have hh : homog (d := 11) 0 (fun k => f j k.succ) = f j := by
      ext l
      cases l using Fin.cases
      · simp [hf]
      · next k => simpa only [Fin.succAbove_zero] using homog_succAbove (d := 11) 0 (fun k => f j k.succ) k
    change matEquiv F (homog (d := 11) 0 (fun k => f j k.succ)) = D j
    rw [hh]
    exact (matEquiv F).apply_symm_apply _
  have h1 : chartMat piv x t.1.val.1 = thirdMatrix F := by simp [hm,D]
  have h2 : chartMat piv x t.1.val.2 = lastMatrix F := by simp [hm,D,Ne.symm t.1.property]
  have he : stack t x = 1 := by
    unfold stack chartImage
    rw [h1,h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [piv,x,lineU,lineV,thirdMatrix,lastMatrix,dotProduct,Fin.sum_univ_four,cross_apply,
        show (1 : Equiv.Perm (Fin 4)).symm = Equiv.refl _ from rfl]
  exact ⟨x,by rw [he,det_one]; exact one_ne_zero⟩

private theorem clear_of_stack (t : Test) {x : SV → F} {s : Nine F}
    (h : s.toSource = (sourceAtlas F 9 (Fin 3)).chart piv x) (hn : (stack t x).det ≠ 0) :
    ordinaryTest t s := by
  have hr := (chart_mem_validSet_iff piv x).mp ⟨s,h⟩
  have hc (j : Fin 3) : s.camera j = Camera.mk' (chartMat piv x j) (hr j).1 := by
    rw [sourceAtlas_chart] at h
    exact Camera.ext (congrFun (congrArg Prod.snd h) j)
  obtain ⟨hu,he⟩ := ordered_chart h t.1.val.1 t.2
  intro v hv ha
  rw [hc,Camera.center_mk',LinearMap.mem_ker,Matrix.mulVecLin_apply] at hv
  rw [hc,he,backproj_mk,LinearMap.mem_ker] at ha
  apply Matrix.eq_zero_of_mulVec_eq_zero hn
  ext i
  fin_cases i
  · exact congrFun hv 0
  · exact congrFun hv 1
  · exact congrFun hv 2
  · exact ha

theorem generic_ordinaryTest [Infinite F] (t : Test) :
    GenericOn (sourceAtlas F 9 (Fin 3)).topology
      (Scene.toSource '' {s : Nine F | ordinaryTest t s}) (validSet F 9 (Fin 3)) := by
  let S := sourceAtlas F 9 (Fin 3)
  let U : Set (Source F 9 (Fin 3)) := {u | ∀ s : Nine F, s.toSource = u → ordinaryTest t s}
  have g : GenericOn S.topology U Set.univ := by
    apply S.genericOn_of_chart_genericIn piv
    obtain ⟨x,hx⟩ := stack_witness (F := F) t
    refine ⟨(stack t X).det,Zariski.notMem_vanishingIdeal.mpr
      ⟨x,Set.mem_univ _,by rwa [eval_stack]⟩,?_⟩
    intro y _ hy s hs
    rw [eval_stack] at hy
    exact clear_of_stack t hs hy
  have v : GenericOn S.topology (validSet F 9 (Fin 3)) Set.univ :=
    GenericOn.of_isOpen isOpen_validSet (by simpa using
      (validSet_nonempty (F := F) (n := 9) (ι := Fin 3)))
  obtain ⟨O,ho,⟨u,_,hu⟩,sub⟩ := g.inter isIrreducible_source v
  refine ⟨O,ho,⟨u,(sub ⟨Set.mem_univ _,hu⟩).2,hu⟩,?_⟩
  rintro _ ⟨⟨s,rfl⟩,hs⟩
  exact ⟨s,(sub ⟨Set.mem_univ _,hs⟩).1 s rfl,rfl⟩

theorem bad_image_le [Infinite F] (t : Test) (a : Fin 3 → Fin 9 → Fin 3) :
    Zariski.zdim ((imageAtlas F 9 (Fin 3)).chart a ⁻¹'
      {h | ∃ s : Nine F, ¬ ordinaryTest t s ∧
        (s.camera 0).center ≠ (s.camera 1).center ∧ s.ordered = h}) ≤ 53 := by
  have inv : IsSceneInvariant (fun s : Nine F => ¬ ordinaryTest t s) := by
    intro g s h he
    exact h (by simpa using ordinary_invariant t g⁻¹ _ he)
  have eq : Scene.toSource '' {s : Nine F | ¬ ordinaryTest t s} =
      validSet F 9 (Fin 3) \ (Scene.toSource '' {s : Nine F | ordinaryTest t s}) := by
    ext u
    constructor
    · rintro ⟨s,h,rfl⟩
      refine ⟨⟨s,rfl⟩,?_⟩
      rintro ⟨s',h',e⟩
      exact h (Scene.toSource_injective e ▸ h')
    · rintro ⟨⟨s,rfl⟩,h⟩
      exact ⟨s,fun he => h ⟨s,he,rfl⟩,rfl⟩
  exact zdim_distinctCenterImage_scene_le (j₀ := 0) (j₁ := 1) (by decide) a inv
    (by rw [eq]; exact closure_validSet_sdiff_ne_univ (generic_ordinaryTest t))

theorem generic_all_lifts [Infinite F] :
    GenericOn (imageAtlas F 9 (Fin 3)).topology
      {h | ∀ s : Nine F, s.ordered = h → (∀ j k, j ≠ k →
        (s.camera j).center ≠ (s.camera k).center) ∧ ∀ t, ordinaryTest t s} Set.univ := by
  by_cases hd : orderedVariety F 9 (Fin 3) = Set.univ
  · have dim := orderedVariety_zdim_eq_of_eq_univ hd
    have g := genericOn_lifts_control_scene (F := F) (n := 9) (ι := Fin 3)
      (j₀ := 0) (j₁ := 1) (by decide) (by decide) (by rw [dim]; decide)
      ordinary_invariant generic_ordinaryTest
    rw [hd] at g
    exact g.mono fun _ h s he => ⟨(h.2.2 s he).1,(h.2.2 s he).2.2⟩
  · have g := GenericOn.of_isClosed_not_subset (V := Set.univ)
      (isClosed_orderedVariety (F := F) (n := 9) (ι := Fin 3))
      (fun sub => hd (Set.eq_univ_of_univ_subset sub))
    exact g.mono fun _ h s he => (h.2 (subset_orderedVariety ⟨s,he⟩)).elim

theorem Clear.not_le {p c : Camera F} {h : ImageLine F} (hc : Clear p c h) :
    ¬ c.center ≤ backproj p h := by
  intro le
  have hz : c.center = ⊥ := eq_bot_iff.mpr fun v hv => hc v hv (le hv)
  have := c.finrank_center
  rw [hz,finrank_bot] at this
  contradiction

theorem Clear.row_ne {p c : Camera F} {h : ImageLine F} (hc : Clear p c h)
    {e : V4 F ≃ₗ[F] V3 F × F} {A : Op F} {q : Form F}
    (hp : ∀ x, e (dualCam p x) = (A x,q x)) (ht : ∀ z, e (dualCam c z) = (z,0)) :
    q h.rep ≠ 0 := by
  intro hz
  have he : dualCam p h.rep = dualCam c (A h.rep) := e.injective (by rw [hp,ht,hz])
  apply hc.not_le
  intro v hv
  change dualCam p h.rep ⬝ᵥ v = 0
  rw [he]
  change (c.matrixᵀ *ᵥ A h.rep) ⬝ᵥ v = 0
  rw [Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec,show c.matrix *ᵥ v = 0 from hv,dotProduct_zero]

theorem Clear.value_ne {p b c : Camera F} {x y : ImageLine F} (hx : Clear p b x)
    (N : Normal p b c) (hy : N.r y.rep ≠ 0) : N.value x.rep y.rep ≠ 0 := by
  intro hz
  have eq := N.eliminate_world x.rep y.rep
  rw [hz,map_zero,eq_comm,sub_eq_zero] at eq
  apply hx.not_le
  intro v hv
  change dualCam p x.rep ⬝ᵥ v = 0
  apply (mul_eq_zero.mp _).resolve_left hy
  rw [← smul_eq_mul,← smul_dotProduct,eq,smul_dotProduct]
  change _ • ((b.matrixᵀ *ᵥ y.rep) ⬝ᵥ v) = 0
  rw [Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec,show b.matrix *ᵥ v = 0 from hv,dotProduct_zero,smul_zero]

def track (s : Nine F) (i : Fin 9) : Data F 3 := fun j _ => s.ordered j i

theorem track_actual (s : Nine F) (i : Fin 9) :
    track s i ∈ actual (s.camera 0) (s.camera 1) (s.camera 2) := by
  refine ⟨s.world i,fun j => ?_⟩
  have eq : cams (s.camera 0) (s.camera 1) (s.camera 2) j = s.camera j := by
    fin_cases j <;> rfl
  rw [eq]
  exact ⟨(s.valid j).visible i,rfl⟩

def Ordinary (s : Nine F) (N : Normal (s.camera 0) (s.camera 1) (s.camera 2)) :=
  (∀ j k, j ≠ k → (s.camera j).center ≠ (s.camera k).center) ∧
  (∀ t, ordinaryTest t s) ∧
  ∀ i, N.q (s.ordered 0 i).rep ≠ 0 ∧ N.r (s.ordered 1 i).rep ≠ 0 ∧
    ∃ hn : N.value (s.ordered 0 i).rep (s.ordered 1 i).rep ≠ 0,
      Projectivization.mk F _ hn = s.ordered 2 i

theorem generic_ordinary [Infinite F] :
    GenericOn (imageAtlas F 9 (Fin 3)).topology
      {h | ∀ s : Nine F, s.ordered = h → ∀ N, Ordinary s N} Set.univ := by
  refine generic_all_lifts.mono ?_
  rintro h ⟨_,hh⟩ s hs N
  obtain ⟨hd,ht⟩ := hh s hs
  refine ⟨hd,ht,fun i => ?_⟩
  have h02 : Clear (s.camera 0) (s.camera 2) (s.ordered 0 i) := ht (⟨(0,2),by decide⟩,i)
  have h12 : Clear (s.camera 1) (s.camera 2) (s.ordered 1 i) := ht (⟨(1,2),by decide⟩,i)
  have h01 : Clear (s.camera 0) (s.camera 1) (s.ordered 0 i) := ht (⟨(0,1),by decide⟩,i)
  have hr := h12.row_ne N.second N.third
  have hn := h01.value_ne N hr
  exact ⟨h02.row_ne N.first N.third,hr,hn,N.value_image (track_actual s i) hn⟩

end Ordinary

def rowOf (q : Form F) : Row F := fun i => q (Pi.single i 1)

theorem row_apply (q : Form F) (x : Row F) : rowOf q ⬝ᵥ x = q x := by
  have h : ∑ i, x i • (Pi.single i 1 : Row F) = x := by ext; simp [Pi.single_apply]
  simpa [rowOf,dotProduct,mul_comm] using congrArg q h

def coefficients (A D : Op F) : Eighteen F :=
  fun l => (rowOf ((LinearMap.proj l).comp A),rowOf ((LinearMap.proj l).comp D))

def transferTensor (A D : Op F) (q r : Form F) :=
  tensor (rowOf q) (rowOf r) (coefficients A D)

theorem eval_transfer (A D : Op F) (q r : Form F) (x y : Row F) :
    evaluate x y (transferTensor A D q r) = T A D q r x y := by
  ext l
  rw [transferTensor,eval_tensor]
  simp [coefficients,row_apply,T]

theorem tensor_scale_iff (A D B G : Op F) (q r : Form F) (k : F) (u v : Row F)
    (hu : q u = 1) (hv : r v = 1) :
    transferTensor B G q r = k • transferTensor A D q r ↔
      ∃ w : Row F, (∀ x, B x = k • A x + q x • w) ∧
        ∀ y, G y = k • D y + r y • w := by
  rw [← Transfer.residual A D q r B G k u v hu hv]
  constructor
  · intro he x y
    rw [← eval_transfer,he,map_smul,eval_transfer]
  · intro he
    ext l i j
    have e := he (Pi.single i 1) (Pi.single j 1)
    rw [← eval_transfer,← eval_transfer,← map_smul] at e
    simpa [evaluate,Pi.single_apply] using congrFun e l

section Projective
open Projectivization

abbrev Ambient (F : Type*) := Fin 3 → Coeff F
abbrev Triple (F : Type*) [Field F] := ImageLine F × ImageLine F × ℙ F (Ambient F)

def M (F : Type*) [Field F] : Set (Triple F) :=
  {p | ∀ l, p.2.2.rep l ∈ W p.1.rep p.2.1.rep}

theorem W_scale (q r : Row F) (a b : Fˣ) : W (a • q) (b • r) = W q r := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    refine ⟨(b • f.1,a • f.2),?_⟩
    ext; simp [present,Units.smul_def]; ring
  · rintro _ ⟨f,rfl⟩
    refine ⟨(b⁻¹ • f.1,a⁻¹ • f.2),?_⟩
    ext; simp [present,Units.smul_def]; field_simp

theorem mem_M {q r : Row F} {g : Ambient F} (hq : q ≠ 0) (hr : r ≠ 0) (hg : g ≠ 0) :
    (mk F q hq,mk F r hr,mk F g hg) ∈ M F ↔ ∀ l, g l ∈ W q r := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep _ hq (K := F)
  obtain ⟨b,hb⟩ := exists_smul_eq_mk_rep _ hr (K := F)
  obtain ⟨c,hc⟩ := exists_smul_eq_mk_rep _ hg (K := F)
  change (∀ l, (mk F g hg).rep l ∈ W (mk F q hq).rep (mk F r hr).rep) ↔ _
  rw [← ha,← hb,← hc,W_scale]
  constructor
  · intro h l
    have he := (W q r).smul_mem (↑c⁻¹ : F) (h l)
    simpa [Units.smul_def,smul_smul] using he
  · exact fun h l => (W q r).smul_mem (c : F) (h l)

def includeE (q r : Row F) : E q r →ₗ[F] Ambient F where
  toFun g l := (g l).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem includeE_injective (q r : Row F) : Function.Injective (includeE q r) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

def fiberMap (q r : Row F) : ℙ F (E q r) → ℙ F (Ambient F) :=
  Projectivization.map (includeE q r) (includeE_injective q r)

theorem fiberMap_injective (q r : Row F) : Function.Injective (fiberMap q r) :=
  Projectivization.map_injective (includeE q r) (includeE_injective q r)

theorem fiberMap_range (q r : Row F) (g : ℙ F (Ambient F)) :
    g ∈ Set.range (fiberMap q r) ↔ ∀ l, g.rep l ∈ W q r := by
  constructor
  · rintro ⟨p,rfl⟩
    induction p using Projectivization.ind with
    | h v hv =>
      rw [fiberMap,map_mk]
      obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep _ (show includeE q r v ≠ 0 from
        fun h => hv (includeE_injective q r (h.trans (map_zero _).symm))) (K := F)
      rw [← ha]
      exact fun l => (W q r).smul_mem (a : F) (v l).property
  · intro h
    let v : E q r := fun i => ⟨g.rep i,h i⟩
    have hv : v ≠ 0 := fun he => g.rep_ne_zero (show includeE q r v = 0 by rw [he,map_zero])
    exact ⟨mk F v hv,g.mk_rep⟩

def pos : Fin 3 × (Fin 3 ⊕ Fin 2) ≃ Fin 15 :=
  Fintype.equivOfCardEq (by simp)

def flat (R : Type*) [CommRing R] : (Fin 15 → R) ≃ₗ[R] Fifteen R where
  toFun z i := (fun j => z (pos (i,.inl j)),fun k => z (pos (i,.inr k)))
  invFun f l := Sum.elim (f (pos.symm l).1).1 (f (pos.symm l).1).2 (pos.symm l).2
  left_inv z := by
    ext l
    obtain ⟨⟨i,j|k⟩,rfl⟩ := pos.surjective l <;> simp
  right_inv f := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev ChartVars := Fin 2 ⊕ Fin 2 ⊕ Fin 14
abbrev Pivot := Fin 3 × Fin 3 × Fin 15

def fiberBasis {q r : Row F} {i j : Fin 3} (hi : q i = 1) (hj : r j = 1) :
    (Fin 15 → F) ≃ₗ[F] E q r :=
  (flat F).trans (trivialE hi hj)

def mChart (p : Pivot) (x : ChartVars → F) : Triple F :=
  let u := x ∘ Sum.inl
  let v := fun k => x (.inr (.inl k))
  let w := fun k => x (.inr (.inr k))
  let q := homog p.1 u
  let r := homog p.2.1 v
  (projChart (d := 2) (LinearEquiv.refl F _) p.1 u,
   projChart (d := 2) (LinearEquiv.refl F _) p.2.1 v,
   fiberMap q r (projChart (d := 14) (fiberBasis (homog_same p.1 u) (homog_same p.2.1 v))
     p.2.2 w))

theorem mChart_mem (p : Pivot) (x : ChartVars → F) : mChart p x ∈ M F := by
  unfold mChart
  dsimp only
  rw [projChart,projChart,← (fiberMap _ _ _).mk_rep,mem_M]
  exact (fiberMap_range _ _ _).mp ⟨_,rfl⟩

theorem mChart_cover (g : Triple F) (hg : g ∈ M F) :
    ∃ p x, mChart p x = g := by
  let A := projAtlas (d := 2) (LinearEquiv.refl F (Row F))
  obtain ⟨q,r,t⟩ := g
  obtain ⟨i,u,rfl⟩ := A.cover q
  obtain ⟨j,v,rfl⟩ := A.cover r
  have h : ∀ l, t.rep l ∈ W (homog i u) (homog j v) := by
    change (projChart (d := 2) (LinearEquiv.refl F _) i u,
      projChart (d := 2) (LinearEquiv.refl F _) j v,t) ∈ M F at hg
    rw [projChart,projChart,← t.mk_rep,mem_M] at hg
    exact hg
  obtain ⟨b,hb⟩ := (fiberMap_range _ _ t).mpr h
  obtain ⟨k,w,hw⟩ := (projAtlas (d := 14) (fiberBasis (homog_same i u) (homog_same j v))).cover b
  exact ⟨(i,j,k),Sum.elim u (Sum.elim v w),Prod.ext rfl (Prod.ext rfl
    ((congrArg (fiberMap _ _) hw).trans hb))⟩

theorem mChart_injective (p : Pivot) : Function.Injective (mChart (F := F) p) := by
  intro x y h
  let A := projAtlas (d := 2) (LinearEquiv.refl F (Row F))
  have hx : x ∘ Sum.inl = y ∘ Sum.inl := A.injective p.1 (congrArg Prod.fst h)
  have hy : (fun k => x (.inr (.inl k))) = (fun k => y (.inr (.inl k))) :=
    A.injective p.2.1 (congrArg (fun t => t.2.1) h)
  have ht := congrArg (fun t => t.2.2) h
  let H (u v : Fin 2 → F) (w : Fin 14 → F) := fiberMap (homog p.1 u) (homog p.2.1 v)
    (projChart (d := 14) (fiberBasis (homog_same p.1 u) (homog_same p.2.1 v)) p.2.2 w)
  change H (x ∘ Sum.inl) (fun k => x (.inr (.inl k))) (fun k => x (.inr (.inr k))) =
    H (y ∘ Sum.inl) (fun k => y (.inr (.inl k))) (fun k => y (.inr (.inr k))) at ht
  rw [hx,hy] at ht
  have hz : (fun k => x (.inr (.inr k))) = (fun k => y (.inr (.inr k))) :=
    (projAtlas (d := 14) (fiberBasis (homog_same p.1 (y ∘ Sum.inl))
      (homog_same p.2.1 (fun k => y (.inr (.inl k)))))).injective p.2.2
        (fiberMap_injective _ _ ht)
  funext k
  rcases k with k | k | k
  · exact congrFun hx k
  · exact congrFun hy k
  · exact congrFun hz k

theorem dim_M_chart [Infinite F] (p : Pivot) :
    Zariski.zdim (mChart p ⁻¹' M F) = 18 := by
  have e : mChart p ⁻¹' M F = Set.univ := Set.eq_univ_of_forall fun x => mChart_mem p x
  rw [e,Zariski.zdim_univ]
  simp [ChartVars,Nat.card_eq_fintype_card]

end Projective

section Lifts
open Projectivization

def Solves (h : OrderedData F 9 (Fin 3)) (p : Triple F) : Prop :=
  p ∈ M F ∧ ∀ i, (p.1.rep ⬝ᵥ (h 0 i).rep) ≠ 0 ∧
    (p.2.1.rep ⬝ᵥ (h 1 i).rep) ≠ 0 ∧
    ∃ a : Fˣ, evaluate (h 0 i).rep (h 1 i).rep p.2.2.rep = a • (h 2 i).rep

theorem ordinary_solution {s : Nine F} {N : Normal (s.camera 0) (s.camera 1) (s.camera 2)}
    (ho : Ordinary s N) :
    ∃ (hq : rowOf N.q ≠ 0) (hr : rowOf N.r ≠ 0)
      (ht : transferTensor N.A N.D N.q N.r ≠ 0),
      Solves s.ordered (mk F _ hq,mk F _ hr,mk F _ ht) := by
  obtain ⟨hx,hy,hn,_⟩ := ho.2.2 0
  have hq : rowOf N.q ≠ 0 := by
    intro h
    rw [← row_apply,h,zero_dotProduct] at hx
    contradiction
  have hr : rowOf N.r ≠ 0 := by
    intro h
    rw [← row_apply,h,zero_dotProduct] at hy
    contradiction
  have ht : transferTensor N.A N.D N.q N.r ≠ 0 := by
    intro h
    apply hn
    rw [Normal.value,← eval_transfer,h,map_zero]
  refine ⟨hq,hr,ht,(mem_M hq hr ht).mpr (fun l => ⟨coefficients N.A N.D l,rfl⟩),?_⟩
  intro i
  obtain ⟨hxi,hyi,hi,he⟩ := ho.2.2 i
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep _ hq (K := F)
  obtain ⟨b,hb⟩ := exists_smul_eq_mk_rep _ hr (K := F)
  obtain ⟨c,hc⟩ := exists_smul_eq_mk_rep _ ht (K := F)
  obtain ⟨d,hd⟩ := (mk_eq_mk_iff F _ _ hi (s.ordered 2 i).rep_ne_zero).mp
    (he.trans (s.ordered 2 i).mk_rep.symm)
  dsimp only
  rw [← ha,← hb,← hc,Units.smul_def,Units.smul_def,smul_dotProduct,smul_dotProduct,
    row_apply,row_apply,Units.smul_def,map_smul,eval_transfer]
  exact ⟨mul_ne_zero a.ne_zero hxi,mul_ne_zero b.ne_zero hyi,c*d,by
    rw [mul_smul,hd]; rfl⟩

theorem generic_bundle [Infinite F] :
    GenericOn (imageAtlas F 9 (Fin 3)).topology
      {h | ∀ s : Nine F, s.ordered = h → ∀ N : Normal (s.camera 0) (s.camera 1) (s.camera 2),
        Ordinary s N ∧ ∃ (hq : rowOf N.q ≠ 0) (hr : rowOf N.r ≠ 0)
          (ht : transferTensor N.A N.D N.q N.r ≠ 0),
          Solves h (mk F _ hq,mk F _ hr,mk F _ ht)} Set.univ := by
  refine generic_ordinary.mono ?_
  rintro _ ⟨_,hh⟩ s rfl N
  exact ⟨hh s rfl N,ordinary_solution (hh s rfl N)⟩

theorem camera_residual {p b c p' b' c' : Camera F}
    (N : Normal p b c) (N' : Normal p' b' c')
    (hp : p.center ≠ c.center) (hb : b.center ≠ c.center)
    (hp' : p'.center ≠ c'.center) (hb' : b'.center ≠ c'.center)
    {k : F} (hk : k ≠ 0)
    (he : transferTensor N'.A N'.D N'.q N'.r = k • transferTensor N.A N.D N.q N.r) :
    ∃ (a d l : F) (hl : l ≠ 0) (w : Row F), a ≠ 0 ∧ d ≠ 0 ∧ k = a*d*l ∧
      (∀ x, (N'.A x,N'.q x) = a • block l hl w (N.A x,N.q x)) ∧
      (∀ y, (N'.D y,N'.r y) = d • block l hl w (N.D y,N.r y)) ∧
      ∀ z, (z,(0 : F)) = l⁻¹ • block l hl w (z,0) := by
  have nz (f : Form F) (h : ∃ v, f v = 1) : f ≠ 0 := by
    obtain ⟨v,hv⟩ := h
    intro hz
    rw [hz,LinearMap.zero_apply] at hv
    exact zero_ne_one hv
  apply aligned_residual (nz _ (row_one_of_distinct N.first N.third hp))
    (nz _ (row_one_of_distinct N.second N.third hb))
    (nz _ (row_one_of_distinct N'.first N'.third hp'))
    (nz _ (row_one_of_distinct N'.second N'.third hb'))
    (wide_of_injective _ _ N'.inj₁) (wide_of_injective _ _ N'.inj₂) k hk
  intro x y
  rw [← eval_transfer,he,map_smul,eval_transfer]

end Lifts

section Changes
open Projectivization MvPolynomial

variable {R : Type*} [CommRing R]

def leftRow (p : Pivot) (x : ChartVars → R) := homog p.1 (x ∘ Sum.inl)
def rightRow (p : Pivot) (x : ChartVars → R) :=
  homog p.2.1 (fun i => x (.inr (.inl i)))
def fiberRow (p : Pivot) (x : ChartVars → R) :=
  homog p.2.2 (fun i => x (.inr (.inr i)))

def raw (p : Pivot) (x : ChartVars → R) : Ambient R := fun l =>
  present (leftRow p x) (rightRow p x) (liftFive p.2.1 (flat R (fiberRow p x) l))

/-- Read quotient coordinates at the target pivots, clearing r's denominator. -/
def readAt (p : Pivot) (r : Row R) (g : Ambient R) : Fin 15 → R :=
  (flat R).symm fun l =>
    (fun i => r p.2.1 * g l i p.2.1,
      fun k => g l p.1 p.2.1 * r (p.2.1.succAbove k) -
        r p.2.1 * g l p.1 (p.2.1.succAbove k))

theorem readAt_raw (p : Pivot) (x : ChartVars → R) :
    readAt p (rightRow p x) (raw p x) = fiberRow p x := by
  apply (flat R).injective
  rw [readAt,LinearEquiv.apply_symm_apply]
  funext l
  have hq : leftRow p x p.1 = 1 := homog_same _ _
  have hr : rightRow p x p.2.1 = 1 := homog_same _ _
  simp only [hr,one_mul]
  exact read_lift hq hr _

theorem readAt_scale (p : Pivot) (r : Row R) (g : Ambient R) (a b : R) :
    readAt p (a • r) (b • g) = (a*b) • readAt p r g := by
  apply (flat R).injective
  simp only [readAt,map_smul,LinearEquiv.apply_symm_apply]
  ext <;> simp <;> ring

theorem raw_ne (p : Pivot) (x : ChartVars → F) : raw p x ≠ 0 := by
  intro h
  have he := congrFun (readAt_raw p x) p.2.2
  rw [h] at he
  have hz : readAt p (rightRow p x) 0 = 0 := by
    apply (flat F).injective
    rw [readAt,LinearEquiv.apply_symm_apply,map_zero]
    ext <;> simp
  simp [hz,fiberRow] at he

theorem mChart_raw (p : Pivot) (x : ChartVars → F) :
    (mChart p x).2.2 = mk F (raw p x) (raw_ne p x) := rfl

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

private theorem map_readAt {S : Type*} [CommRing S] (f : R →+* S)
    (p a : Pivot) (x : ChartVars → R) :
    f ∘ readAt a (rightRow p x) (raw p x) =
      readAt a (rightRow p (f ∘ x)) (raw p (f ∘ x)) := by
  have hr : f ∘ rightRow p x = rightRow p (f ∘ x) := map_homog f _ _
  ext l
  obtain ⟨⟨i,j|k⟩,rfl⟩ := pos.surjective l <;> simp [readAt,flat,map_raw,← hr]

private theorem change_fiber (p : Pivot) (q r : Row F) (g : Ambient F)
    (h : ∀ l, g l ∈ W q r) (hq : q p.1 ≠ 0) (hr : r p.2.1 ≠ 0)
    (x : ChartVars → F) (eq : leftRow p x = (q p.1)⁻¹ • q)
    (er : rightRow p x = (r p.2.1)⁻¹ • r)
    (et : fiberRow p x = (readAt p r g p.2.2)⁻¹ • readAt p r g) :
    raw p x = ((readAt p r g p.2.2)⁻¹ * r p.2.1) • g := by
  have eW : W (leftRow p x) (rightRow p x) = W q r := by
    rw [eq,er]
    exact W_scale q r (Units.mk0 _ (inv_ne_zero hq)) (Units.mk0 _ (inv_ne_zero hr))
  have hq' : leftRow p x p.1 = 1 := homog_same _ _
  have hr' : rightRow p x p.2.1 = 1 := homog_same _ _
  let t := readAt p r g p.2.2
  have he (l : Fin 3) : flat F (readAt p r g) l =
      r p.2.1 • readFive (rightRow p x) p.1 p.2.1 (g l) := by
    rw [readAt,LinearEquiv.apply_symm_apply,er]
    ext <;> simp [readFive]; field_simp
  funext l
  let v : W (leftRow p x) (rightRow p x) := ⟨g l,by rw [eW]; exact h l⟩
  have hv : trivialW hq' hr' (readFive (rightRow p x) p.1 p.2.1 (g l)) = v :=
    (trivialW hq' hr').apply_symm_apply v
  change (trivialW hq' hr' (flat F (fiberRow p x) l)).val = (t⁻¹ * r p.2.1) • g l
  rw [et,map_smul,Pi.smul_apply,he,map_smul,map_smul,hv]
  rw [mul_smul]
  rfl

private theorem left_ne (p : Pivot) (x : ChartVars → F) : leftRow p x ≠ 0 := by
  intro h
  have := congrFun h p.1
  simp [leftRow] at this

private theorem right_ne (p : Pivot) (x : ChartVars → F) : rightRow p x ≠ 0 := by
  intro h
  have := congrFun h p.2.1
  simp [rightRow] at this

private theorem range_pivots {p a : Pivot} {x y : ChartVars → F}
    (he : mChart a y = mChart p x) :
    leftRow p x a.1 ≠ 0 ∧ rightRow p x a.2.1 ≠ 0 ∧
      readAt a (rightRow p x) (raw p x) a.2.2 ≠ 0 := by
  obtain ⟨u,hu⟩ := (mk_eq_mk_iff' F _ _ (left_ne a y) (left_ne p x)).mp
    (congrArg Prod.fst he)
  obtain ⟨v,hv⟩ := (mk_eq_mk_iff' F _ _ (right_ne a y) (right_ne p x)).mp
    (congrArg (fun t => t.2.1) he)
  obtain ⟨w,hw⟩ := (mk_eq_mk_iff' F _ _ (raw_ne a y) (raw_ne p x)).mp
    (congrArg (fun t => t.2.2) he)
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have h1 : leftRow a y a.1 = 1 := homog_same _ _
    rw [← hu,Pi.smul_apply,h,smul_zero] at h1
    exact zero_ne_one h1
  · have h1 : rightRow a y a.2.1 = 1 := homog_same _ _
    rw [← hv,Pi.smul_apply,h,smul_zero] at h1
    exact zero_ne_one h1
  · have h1 : readAt a (rightRow a y) (raw a y) a.2.2 = 1 := by
      rw [readAt_raw]; exact homog_same _ _
    rw [← hv,← hw,readAt_scale,Pi.smul_apply,h,smul_zero] at h1
    exact zero_ne_one h1

private theorem normalize_homog {n : ℕ} {r : Fin (n+1)} {v : Fin (n+1) → F}
    {z : Fin n → F} (h : v r ≠ 0) (e : ∀ k, z k = v (r.succAbove k) / v r) :
    homog r z = (v r)⁻¹ • v := by
  funext l
  revert l
  refine (Fin.forall_iff_succAbove r).2 ⟨by simp [h],fun k => ?_⟩
  simp [e,div_eq_mul_inv,mul_comm]

def mParam (p : Pivot) (x : ChartVars → F) : ↥(M F) := ⟨_,mChart_mem p x⟩

/-- On overlaps the three pivots (two base rows and the quotient line)
are precisely the denominators. -/
def mAtlas (F : Type*) [Field F] : Atlas F ↥(M F) Pivot ChartVars where
  chart := mParam
  injective p := fun _ _ h => mChart_injective p (congrArg Subtype.val h)
  cover t := by
    obtain ⟨p,x,h⟩ := mChart_cover t.val t.property
    exact ⟨p,x,Subtype.ext h⟩
  overlap p a := by
    let Q := leftRow p (MvPolynomial.X : ChartVars → MvPolynomial ChartVars F)
    let B := rightRow p (MvPolynomial.X : ChartVars → MvPolynomial ChartVars F)
    let G := readAt a B (raw p MvPolynomial.X)
    let d := Q a.1 * B a.2.1 * G a.2.2
    let n : ChartVars → MvPolynomial ChartVars F := Sum.elim
      (fun k => Q (a.1.succAbove k) * B a.2.1 * G a.2.2)
      (Sum.elim (fun k => Q a.1 * B (a.2.1.succAbove k) * G a.2.2)
        (fun k => Q a.1 * B a.2.1 * G (a.2.2.succAbove k)))
    have eq (x : ChartVars → F) (i : Fin 3) : eval x (Q i) = leftRow p x i := by
      have h : eval x ∘ Q = leftRow p x := by
        unfold Q leftRow
        rw [map_homog]
        simp [Function.comp_def]
      exact congrFun h i
    have er (x : ChartVars → F) (i : Fin 3) : eval x (B i) = rightRow p x i := by
      have h : eval x ∘ B = rightRow p x := by
        unfold B rightRow
        rw [map_homog]
        simp [Function.comp_def]
      exact congrFun h i
    have eg (x : ChartVars → F) (i : Fin 15) :
        eval x (G i) = readAt a (rightRow p x) (raw p x) i := by
      have h := map_readAt (eval x) p a MvPolynomial.X
      rw [eval_comp_X] at h
      exact congrFun h i
    have den (x : ChartVars → F) : eval x d ≠ 0 ↔ leftRow p x a.1 ≠ 0 ∧
        rightRow p x a.2.1 ≠ 0 ∧ readAt a (rightRow p x) (raw p x) a.2.2 ≠ 0 := by
      simp only [d,map_mul,eq,er,eg,mul_ne_zero_iff,and_assoc]
    have changeChart (x : ChartVars → F) (h : eval x d ≠ 0) :
        mParam a (ratPoint d n x) = mParam p x := by
      obtain ⟨hq,hr,ht⟩ := (den x).mp h
      let y := ratPoint d n x
      have el : leftRow a y = (leftRow p x a.1)⁻¹ • leftRow p x := by
        apply normalize_homog hq
        intro k
        simp only [Function.comp_apply,y,ratPoint,n,d,Sum.elim_inl,map_mul,eq,er,eg]
        field_simp
      have eb : rightRow a y = (rightRow p x a.2.1)⁻¹ • rightRow p x := by
        apply normalize_homog hr
        intro k
        simp only [y,ratPoint,n,d,Sum.elim_inr,Sum.elim_inl,map_mul,eq,er,eg]
        field_simp
      have et : fiberRow a y = (readAt a (rightRow p x) (raw p x) a.2.2)⁻¹ •
          readAt a (rightRow p x) (raw p x) := by
        apply normalize_homog ht
        intro k
        simp only [y,ratPoint,n,d,Sum.elim_inr,map_mul,eq,er,eg]
        field_simp
      have hg := change_fiber a (leftRow p x) (rightRow p x) (raw p x) (fun l => ⟨_,rfl⟩) hq hr y el eb et
      apply Subtype.ext
      exact Prod.ext ((mk_eq_mk_iff' F _ _ (left_ne a y) (left_ne p x)).mpr ⟨_,el.symm⟩)
        (Prod.ext ((mk_eq_mk_iff' F _ _ (right_ne a y) (right_ne p x)).mpr ⟨_,eb.symm⟩)
          ((mk_eq_mk_iff' F _ _ (raw_ne a y) (raw_ne p x)).mpr ⟨_,hg.symm⟩))
    refine ⟨d,n,fun x => ⟨?_,fun h => ⟨_,changeChart x h⟩⟩,changeChart⟩
    rintro ⟨y,hy⟩
    exact (den x).mpr (range_pivots (p := p) (a := a) (x := x) (y := y)
      (congrArg Subtype.val hy))

theorem dim_M [Infinite F] :
    @topologicalKrullDim ↥(M F) (mAtlas F).topology = 18 := by
  rw [Atlas.topologicalKrullDim_eq]
  norm_num [ChartVars]

end Changes

section Restricted
variable {R : Type*} [CommRing R]

abbrev G := Fin 9 ⊕ Fin 9
abbrev H := Fin 3 ⊕ Fin 15
abbrev ix : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv

/-- The first block is D (twist in q), the second is A (twist in r). -/
def packF (R : Type*) [CommRing R] : Eighteen R ≃ₗ[R] (G → R) where
  toFun f := Sum.elim (fun k => (f (ix.symm k).1).2 (ix.symm k).2)
    (fun k => (f (ix.symm k).1).1 (ix.symm k).2)
  invFun v l := (fun i => v (.inr (ix (l,i))),fun i => v (.inl (ix (l,i))))
  left_inv f := by ext <;> simp
  right_inv v := by ext (i|i) <;> simp
  map_add' _ _ := by ext (i|i) <;> rfl
  map_smul' _ _ := by ext (i|i) <;> rfl

def packH (R : Type*) [CommRing R] : (H → R) ≃ₗ[R] Row R × Fifteen R where
  toFun v := (v ∘ Sum.inl,flat R (v ∘ Sum.inr))
  invFun z := Sum.elim z.1 ((flat R).symm z.2)
  left_inv v := by ext (i|i) <;> simp
  right_inv z := by
    refine Prod.ext rfl ?_
    exact (flat R).apply_symm_apply _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def scaleF (a b : Rˣ) : Eighteen R ≃ₗ[R] Eighteen R :=
  LinearEquiv.piCongrRight fun _ =>
    LinearEquiv.prodCongr (LinearEquiv.smulOfUnit a) (LinearEquiv.smulOfUnit b)

variable {q r : Row R} {i j : Fin 3}

/-- Both pivots may be units in an arbitrary localization. -/
def frame (hi : IsUnit (q i)) (hj : IsUnit (r j)) : (H → R) ≃ₗ[R] (G → R) :=
  let a := hi.unit
  let b := hj.unit
  let q' := (↑a⁻¹ : R) • q
  let r' := (↑b⁻¹ : R) • r
  have hq : q' i = 1 := a.inv_mul
  have hr : r' j = 1 := b.inv_mul
  (packH R).trans ((splitF hq hr).symm.trans ((scaleF a b).trans (packF R)))

def direction (q r : Row R) (s : Fin 3) : G → R :=
  packF R (columns q r (Pi.single s 1))

theorem direction_left (q r : Row R) (s l k : Fin 3) :
    direction q r s (.inl (ix (l,k))) = if l = s then r k else 0 := by
  simp [direction,packF,columns,column,Pi.single_apply]; split <;> rfl

theorem direction_right (q r : Row R) (s l k : Fin 3) :
    direction q r s (.inr (ix (l,k))) = if l = s then q k else 0 := by
  simp [direction,packF,columns,column,Pi.single_apply]; split <;> rfl

theorem frame_column (hi : IsUnit (q i)) (hj : IsUnit (r j)) (s : Fin 3) :
    frame hi hj (Pi.single (.inl s) 1) = direction q r s := by
  have hp : packH R (Pi.single (.inl s) 1) = (Pi.single s 1,0) := by
    apply Prod.ext
    · funext k
      change (Pi.single (.inl s) 1 : H → R) (.inl k) = (Pi.single s 1 : Row R) k
      simp [Pi.single_apply]
    · change flat R _ = 0
      rw [map_eq_zero_iff _ (flat R).injective]
      ext; simp
  let a := hi.unit
  let b := hj.unit
  let q' := (↑a⁻¹ : R) • q
  let r' := (↑b⁻¹ : R) • r
  have hq : q' i = 1 := a.inv_mul
  have hr : r' j = 1 := b.inv_mul
  change packF R (scaleF a b ((splitF hq hr).symm (packH R _))) = _
  rw [hp,← split_columns hq hr,LinearEquiv.symm_apply_apply]
  apply (packF R).injective.eq_iff.mpr
  ext l k
  · change (a : R) * ((Pi.single s 1 : Row R) l * ((↑a⁻¹ : R) * q k)) = _
    rw [mul_left_comm,← mul_assoc (a : R),Units.mul_inv,one_mul]
    rfl
  · change (b : R) * ((Pi.single s 1 : Row R) l * ((↑b⁻¹ : R) * r k)) = _
    rw [mul_left_comm,← mul_assoc (b : R),Units.mul_inv,one_mul]
    rfl

theorem frame_matrices (hi : IsUnit (q i)) (hj : IsUnit (r j)) :
    ∃ (mat : Matrix G H R) (inv : Matrix H G R), mat * inv = 1 ∧ inv * mat = 1 ∧
      ∀ s g, mat g (.inl s) = direction q r s g := by
  let e := frame hi hj
  refine ⟨e.toLinearMap.toMatrix',e.symm.toLinearMap.toMatrix',?_,?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,LinearEquiv.comp_coe]; simp
  · rw [← LinearMap.toMatrix'_comp,LinearEquiv.comp_coe]; simp
  · intro s g
    exact congrFun (frame_column hi hj s) g

def linearResidual (J : Finset (Fin 9)) (q r : Row R) (x y z : Tracks R) (p : Fin 9 → Fin 3) :
    (G → R) →ₗ[R] ({i // i ∉ J} → Fin 2 → R) :=
  (restricted J q r x y z p).comp (packF R).symm.toLinearMap

theorem linearResidual_direction (J : Finset (Fin 9)) (q r : Row R)
    (x y z : Tracks R) (p : Fin 9 → Fin 3) (s : Fin 3) :
    linearResidual J q r x y z p (direction q r s) = 0 := by
  simp [linearResidual,direction,restricted_columns]

theorem baseRows_iff (J : Finset (Fin 9)) (x : Tracks F) (f : Form F) :
    f ∈ baseRows J x ↔ ∀ i ∈ J, rowOf f ⬝ᵥ x i = 0 := by
  rw [baseRows,Submodule.mem_dualAnnihilator]
  simp only [row_apply]
  constructor
  · exact fun h i hi => h _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  · intro h
    have le : Submodule.span F (Set.range (fun i : ↥J => x i)) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact h i i.property
    exact fun v hv => le hv

theorem restricted_frame (J : Finset (Fin 9)) (x y : Tracks F)
    (q : baseRows J x) (r : baseRows J y) (hq : q ≠ 0) (hr : r ≠ 0) :
    ∃ i j, IsUnit (rowOf q.val i) ∧ IsUnit (rowOf r.val j) := by
  have key (X : Tracks F) (f : baseRows J X) (hf : f ≠ 0) : ∃ i, IsUnit (rowOf f.val i) := by
    by_contra! h
    apply hf
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    have he : rowOf f.val = 0 := funext fun i => not_not.mp fun hi =>
      h i (isUnit_iff_ne_zero.mpr hi)
    rw [← row_apply,he,zero_dotProduct]
    rfl
  obtain ⟨i,hi⟩ := key x q hq
  obtain ⟨j,hj⟩ := key y r hr
  exact ⟨i,j,hi,hj⟩

end Restricted

theorem fiber_ranks {q r : Row F} (hq : q ≠ 0) (hr : r ≠ 0) :
    finrank F (W q r) = 5 ∧ finrank F (E q r) = 15 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hq
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hr
  let a := (Units.mk0 (q i) hi)⁻¹
  let b := (Units.mk0 (r j) hj)⁻¹
  have ha : (a • q) i = 1 := inv_mul_cancel₀ hi
  have hb : (b • r) j = 1 := inv_mul_cancel₀ hj
  have hw := rankW ha hb
  rw [W_scale] at hw
  exact ⟨hw,by simp [E,finrank_pi_fintype,hw]⟩

theorem Ordinary.avoid {s : Nine F} {N : Normal (s.camera 0) (s.camera 1) (s.camera 2)}
    (h : Ordinary s N) {j k : Fin 3} (hne : j ≠ k) (i : Fin 9) :
    backproj (s.camera j) (s.ordered j i) ≠ backproj (s.camera k) (s.ordered k i) ∧
    Disjoint (s.world i).space ((s.camera j).center ⊔ (s.camera k).center) := by
  have hc : Clear (s.camera j) (s.camera k) (s.ordered j i) := h.2.1 (⟨(j,k),hne⟩,i)
  refine ⟨backproj_ne_of_not_center_le hc.not_le,Submodule.disjoint_def.mpr ?_⟩
  intro v hv he
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp he
  have hL : (s.world i).space ≤ backproj (s.camera j) (s.ordered j i) :=
    (imageLine_eq_iff_le_backproj ((s.valid j).visible i) _).mp rfl
  have h0 := hc b hb (by
    have hsub := (backproj (s.camera j) (s.ordered j i)).sub_mem (hL hv)
      (center_le_backproj _ _ ha)
    simpa using hsub)
  rw [h0,add_zero] at hv ⊢
  exact Submodule.disjoint_def.mp ((visible_iff_disjoint_center _ _).mp
    ((s.valid j).visible i)) a hv ha

def sectionMap (q r x y z : Row F) (p : Fin 3) : E q r →ₗ[F] (Fin 2 → F) :=
  (project z p).comp ((evaluate x y).comp (includeE q r))

theorem sectionMap_zero {q r x y z : Row F} {p : Fin 3} (hp : z p = 1) (g : E q r) :
    sectionMap q r x y z p g = 0 ↔ ∃ c : F, evaluate x y (includeE q r g) = c • z :=
  project_zero hp _

theorem sectionMap_lift (q r x y z : Row F) (p : Fin 3) (f : Eighteen F) :
    sectionMap q r x y z p (fun l => ⟨present q r (f l),f l,rfl⟩) =
      equations q r x y z p f := rfl

theorem sectionMap_base {q r x y : Row F} (hx : q ⬝ᵥ x = 0) (hy : r ⬝ᵥ y = 0)
    (z : Row F) (p : Fin 3) (g : E q r) : sectionMap q r x y z p g = 0 := by
  choose f hf using fun l => (show ∃ v, present q r v = (g l).val from (g l).property)
  have he : includeE q r g = tensor q r f := funext fun l => (hf l).symm
  rw [sectionMap,LinearMap.comp_apply,LinearMap.comp_apply,he]
  exact base_zero hx hy z p f

theorem sectionMap_restrict (J : Finset (Fin 9)) {q r : Form F} {x y : Tracks F}
    (hq : q ∈ baseRows J x) (hr : r ∈ baseRows J y)
    (z : Tracks F) (p : Fin 9 → Fin 3) (g : E (rowOf q) (rowOf r)) :
    (∀ i : {i // i ∉ J}, sectionMap _ _ (x i) (y i) (z i) (p i) g = 0) ↔
    ∀ i, sectionMap _ _ (x i) (y i) (z i) (p i) g = 0 := by
  constructor
  · intro h i
    by_cases hi : i ∈ J
    · exact sectionMap_base ((baseRows_iff _ _ _).mp hq i hi)
        ((baseRows_iff _ _ _).mp hr i hi) _ _ _
    exact h ⟨i,hi⟩
  · exact fun h i => h i


/-- Uniform bound including coincident centers and the union over all baselines. -/
theorem exceptional_image_le [Infinite F] (a : Fin 3 → Fin 9 → Fin 3) :
    Zariski.zdim ((imageAtlas F 9 (Fin 3)).chart a ⁻¹'
      {h | ∃ s : Nine F, s.ordered = h ∧
        ∃ N : Normal (s.camera 0) (s.camera 1) (s.camera 2), ¬ Ordinary s N}) ≤ 53 := by
  let A := imageAtlas F 9 (Fin 3)
  let U : Set (OrderedData F 9 (Fin 3)) :=
    {h | ∀ s : Nine F, s.ordered = h → ∀ N, Ordinary s N}
  have hg : Zariski.GenericIn (A.chart a ⁻¹' U) Set.univ :=
    A.genericIn_preimage_chart a (isIrreducible_orderedData 9 (Fin 3))
      ⟨0,Set.mem_univ _⟩ generic_ordinary
  refine (Zariski.zdim_mono (T := Set.univ \ (A.chart a ⁻¹' U)) ?_).trans ?_
  · rintro v ⟨s,h,N,hn⟩
    exact ⟨Set.mem_univ _,fun hu => hn (hu s h N)⟩
  rcases (Set.univ \ (A.chart a ⁻¹' U)).eq_empty_or_nonempty with h|h
  · simp [h]
  have lt := hg.zdim_diff_lt Zariski.isIrred_univ h
  rw [Zariski.zdim_univ] at lt
  have hc : Nat.card (ImageVar 9 (Fin 3)) = 54 := by
    simp [Nat.card_eq_fintype_card,ImageVar]
  rw [hc] at lt
  exact Nat.le_of_lt_succ lt

end Unlabeled.Bundle
