module

public import Unlabeled.Tests
public import Unlabeled.World
public import Unlabeled.Real
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-! Lemma 13 in the positive-dimensional cases, using redundant frames. -/
@[expose] public noncomputable section
namespace Unlabeled.PrefixPositive
open Filter Module MvPolynomial Jets
open scoped Topology Matrix MatrixGroups Classical

variable {K : Type} [RCLike K] {n m : ℕ}
abbrev D (n m : ℕ) := RawIndex (Fin m) (Fin n)
abbrev R (n m : ℕ) := IncRow (Fin m) (Fin n)
abbrev Raw (K : Type) (n m : ℕ) := D n m → K
abbrev Target (K : Type) (n m : ℕ) := R n m → K
abbrev Pivot (n m : ℕ) := Fin m → Fin n → Fin 3
def jac (z : Raw K n m) := incidence (rawImage z) (camOf z) (linesOf z)
  (fun _ => rawCamera) rawWorld
def photo (r : Pivot n m) : Raw K n m → Target K n m := imaging r (fun _ _ => 1)
def OnPatch (r : Pivot n m) (z : Raw K n m) := ∀ j i, rawImage z j i (r j i) ≠ 0

theorem onto {r : Pivot n m} {z : Raw K n m} (hp : OnPatch r z)
    (hs : Function.Surjective (jac z).mulVec) :
    Function.Surjective (fderiv K (photo r) z) := by
  let U := imageMatrix r (camOf z) (linesOf z)
  have hu : Function.Injective U.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (imaging_det_ne r z hp)))
  intro w
  let k : R n m → K := fun p => 1 / rawImage z p.1 p.2.1 (r p.1 p.2.1)
  obtain ⟨v,hv⟩ := hs (fun p => -(U *ᵥ w) p / k p)
  refine ⟨v, hu ?_⟩
  rw [show U *ᵥ fderiv K (photo r) z v = _ from imaging_equation r (fun _ _ => 1) z hp v]
  funext p
  have he : (incidence (chartRep r (fun _ _ => 1) z) (camOf z) (linesOf z)
      (fun _ => rawCamera) rawWorld *ᵥ v) p = k p * (jac z *ᵥ v) p := by
    rcases p with ⟨j,i,s⟩
    simp only [Matrix.mulVec, dotProduct, incidence_scale, jac, k, Finset.mul_sum, mul_assoc]
  have hk : k p ≠ 0 := div_ne_zero one_ne_zero (hp _ _)
  rw [Pi.neg_apply, he, hv]
  exact (congrArg Neg.neg (mul_div_cancel₀ (-(U *ᵥ w) p) hk)).trans (neg_neg _)

theorem smooth {r : Pivot n m} {z : Raw K n m} (hp : OnPatch r z) :
    ContDiffAt K 1 (photo r) z := by
  apply contDiffAt_pi.mpr
  rintro ⟨j,i,s⟩
  have h (a : Fin 3) : ContDiff K 1 (fun u : Raw K n m => rawImage u j i a) := by
    fin_cases a <;> simp [rawImage,lineVec,cross_apply,Matrix.mulVec,dotProduct,
      camOf,linesOf] <;> fun_prop
  exact ((contDiffAt_const (c := (1 : K))).div (h _).contDiffAt (hp j i)).mul
    (h ((r j i).succAbove s)).contDiffAt

def Admissible (z : Raw K n m) : Prop :=
  ∀ j, (camOf z j).rank = 3 ∧ (∀ i, rawImage z j i ≠ 0) ∧
    ∀ i k, i ≠ k → rawImage z j i ⨯₃ rawImage z j k ≠ 0

variable [NeZero m] {z : Raw K n m}

theorem Admissible.indep (h : Admissible z) (i : Fin n) :
    LinearIndependent K ![linesOf z i 0, linesOf z i 1] := by
  have hn := (h 0).2.1 i
  rw [rawImage,lineVec,crossProduct_ne_zero_iff_linearIndependent] at hn
  apply LinearIndependent.of_comp (camOf z 0).mulVecLin
  rw [show (camOf z 0).mulVecLin ∘ ![linesOf z i 0,linesOf z i 1] =
      ![camOf z 0 *ᵥ linesOf z i 0, camOf z 0 *ᵥ linesOf z i 1] by
        funext s; fin_cases s <;> rfl]
  exact hn

def scene (h : Admissible z) : Scene K n (Fin m) where
  world i := Line.ofBasis _ _ (h.indep i)
  camera j := Camera.mk' _ (h j).1
  valid j := (valid_mk'_iff (h j).1 (fun i => Line.ofBasis_isBasis _ _ (h.indep i))).mpr (h j).2

theorem scene_ordered (h : Admissible z) (j : Fin m) (i : Fin n) :
    (scene h).ordered j i = Projectivization.mk K (rawImage z j i) ((h j).2.1 i) :=
  imageLine_mk (h j).1 (Line.ofBasis_isBasis _ _ (h.indep i)) ((scene h).valid j |>.visible i)

theorem scene_chart (h : Admissible z) (r : Pivot n m) (w : Target K n m) :
    (scene h).ordered = (imageAtlas K n (Fin m)).chart r w ↔ OnPatch r z ∧ photo r z = w := by
  have e (j : Fin m) (i : Fin n) :
      (scene h).ordered j i = (imageAtlas K n (Fin m)).chart r w j i ↔
      rawImage z j i (r j i) ≠ 0 ∧
        ∀ k, w (j,i,k) * rawImage z j i (r j i) = rawImage z j i ((r j i).succAbove k) := by
    rw [scene_ordered]
    exact mk_eq_projChart_iff (d := 2) (LinearEquiv.refl K (Fin 3 → K))
      ((h j).2.1 i) (r j i) (fun k => w (j,i,k))
  constructor
  · intro he
    have hh j i := (e j i).mp (congrFun (congrFun he j) i)
    refine ⟨fun j i => (hh j i).1, ?_⟩
    funext ⟨j,i,k⟩
    simp only [photo,imaging,chartRep,Pi.smul_apply,smul_eq_mul,one_div]
    rw [← (hh j i).2 k, mul_comm (w _), inv_mul_cancel_left₀ (hh j i).1]
  · rintro ⟨hp,rfl⟩
    funext j i
    apply (e j i).mpr
    refine ⟨hp j i, fun k => ?_⟩
    simp only [photo,imaging,chartRep,Pi.smul_apply,smul_eq_mul,one_div]
    rw [mul_comm _ (rawImage z j i (r j i)), mul_inv_cancel_left₀ (hp j i)]

abbrev Prescribed (U : Set (Source K n (Fin m))) :=
  GenericOn (sourceAtlas K n (Fin m)).topology U (validSet K n (Fin m))

def index (n m : ℕ) : FrameVar n (Fin m) ≃ D n m where
  toFun
    | .inl (i,b,s) => .inr (i,s,b)
    | .inr (j,k) => .inl (j,(finProdFinEquiv (m := 3) (n := 4)).symm k)
  invFun
    | .inr (i,s,b) => .inl (i,b,s)
    | .inl (j,q) => .inr (j,finProdFinEquiv q)
  left_inv := by rintro (⟨i,b,s⟩|⟨j,k⟩) <;> simp
  right_inv := by rintro (⟨j,q⟩|⟨i,s,b⟩) <;> simp

theorem frame_eq (u : frameSet K n (Fin m)) (hu : u.val = z ∘ index n m)
    (hv : frameMap u ∈ validSet K n (Fin m)) :
    ∃ hz : Admissible z, frameMap u = (scene hz).toSource := by
  have eq (j : Fin m) : matEquiv K (fun k => u.val (.inr (j,k))) = camOf z j := by
    ext a b
    change u.val (.inr (j,finProdFinEquiv (a,b))) = z (.inl (j,a,b))
    simp [hu,index]
  have hb (i) : ((frameMap u).1 i).IsBasis (linesOf z i 0) (linesOf z i 1) := by
    simp only [frameMap,Line.ofBasis,hu]
    rfl
  have hn (j) : camOf z j ≠ 0 := (eq j) ▸ u.property.2 j
  have ec (j) : (frameMap u).2 j = Projectivization.mk K (camOf z j) (hn j) :=
    (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1,by rw [one_smul,eq j]⟩
  have ha : Admissible z := (mk_mem_validSet_iff hb (camOf z) hn).mp
    (by rw [← funext ec]; exact hv)
  exact ⟨ha,Prod.ext (funext fun i => Line.ext (hb i).symm) (funext ec)⟩

theorem principal {U : Set (Source K n (Fin m))} (h : Prescribed U) :
    Zariski.GenericIn {z : Raw K n m | ∃ hz : Admissible z, (scene hz).toSource ∈ U}
      Set.univ := by
  let := (sourceAtlas K n (Fin m)).topology
  obtain ⟨O,ho,⟨s,hs,hs'⟩,sub⟩ := h
  obtain ⟨u,hu⟩ := frameMap_surjective s
  have H := isRegular_frameMap.isOpen_preimage isOpen_frameSet (isOpen_validSet.inter ho)
  obtain ⟨S,hS⟩ := isOpen_zariski_iff.mp H
  have hm : u.val ∈ Subtype.val '' (frameMap ⁻¹' (validSet K n (Fin m) ∩ O)) :=
    ⟨u,show frameMap u ∈ validSet K n (Fin m) ∩ O by rw [hu]; exact ⟨hs,hs'⟩,rfl⟩
  rw [hS] at hm
  obtain ⟨p,hp,hn⟩ := hm
  refine ⟨rename (index n m) p,?_,fun y _ hy => ?_⟩
  · intro he
    have e := Zariski.mem_vanishingIdeal.mp he (u.val ∘ (index n m).symm) trivial
    simp only [eval_rename,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at e
    exact hn e
  · rw [eval_rename] at hy
    have hm' : y ∘ index n m ∈ Subtype.val '' (frameMap ⁻¹' (validSet K n (Fin m) ∩ O)) := by
      rw [hS]; exact ⟨p,hp,hy⟩
    obtain ⟨w,hw,he⟩ := hm'
    obtain ⟨ha,ea⟩ := frame_eq w he hw.1
    exact ⟨ha,ea ▸ sub hw⟩

section Ranks
variable {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq α]

theorem generic_onto (P : Matrix α β (MvPolynomial γ K)) (A : (γ → K) → Matrix α β K)
    (he : ∀ x, P.map (eval x) = A x) (x : γ → K) (hx : Function.Surjective (A x).mulVec) :
    Zariski.GenericIn {y | Function.Surjective (A y).mulVec} Set.univ := by
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hx
  let p := (P * B.map (C : K →+* MvPolynomial γ K)).det
  have hp (y) : eval y p = (A y * B).det := by
    unfold p
    rw [RingHom.map_det]
    change ((P * B.map C).map (eval y)).det = _
    rw [Matrix.map_mul,he]
    congr 2
    ext; simp
  refine ⟨p,fun h => ?_,fun y _ hy => ?_⟩
  · have h0 := Zariski.mem_vanishingIdeal.mp h x trivial
    rw [hp,hB,Matrix.det_one] at h0
    exact one_ne_zero h0
  · rw [hp] at hy
    have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy))
    intro w
    obtain ⟨v,hv⟩ := hs w
    exact ⟨B *ᵥ v,by rw [Matrix.mulVec_mulVec,hv]⟩
end Ranks

section Polynomial
omit [NeZero m]
def camPoly (K : Type) [RCLike K] (n m : ℕ) (j : Fin m) :
    Matrix (Fin 3) (Fin 4) (MvPolynomial (D n m) K) :=
  Matrix.of fun a b => X (.inl (j,a,b))
def linePoly (K : Type) [RCLike K] (n m : ℕ) (i : Fin n) (s : Fin 2) (b : Fin 4) :
    MvPolynomial (D n m) K := X (.inr (i,s,b))

theorem eval_cam (y : Raw K n m) (j : Fin m) :
    (camPoly K n m j).map (eval y) = camOf y j := by
  ext; simp [camPoly,camOf]

theorem generic_jac (x : Raw K n m) (hx : Function.Surjective (jac x).mulVec) :
    Zariski.GenericIn {y : Raw K n m | Function.Surjective (jac y).mulVec} Set.univ := by
  let c := camPoly K n m
  let w := linePoly K n m
  apply generic_onto (incidence (fun j i => lineVec (c j) (w i)) c w
    (fun _ => rawCamera) rawWorld) jac _ x hx
  intro y
  rw [map_incidence_lineVec]
  simp only [c,w,eval_cam,linePoly,eval_X,map_rawCamera,map_rawWorld]
  rfl

def block (x : Raw K n m) (j : Fin m) :=
  cameraBlock (rawImage x j) (linesOf x) normCameraDir

theorem generic_block (x : Raw K n m) (j : Fin m) (hx : Function.Injective (block x j).mulVec) :
    Zariski.GenericIn {y : Raw K n m | Function.Injective (block y j).mulVec} Set.univ := by
  let c := camPoly K n m
  let w := linePoly K n m
  let B := cameraBlock (fun i => lineVec (c j) (w i)) w normCameraDir
  have he (y : Raw K n m) : Bᵀ.map (eval y) = (block y j)ᵀ := by
    change (B.map (eval y))ᵀ = _
    unfold B
    rw [map_cameraBlock]
    simp only [map_lineVec,c,w,eval_cam,linePoly,eval_X,map_normCameraDir]
    rfl
  have hsur : Function.Surjective (block x j)ᵀ.mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card,Matrix.rank_transpose]
    exact (LinearMap.finrank_range_of_inj (f := (block x j).mulVecLin) hx).trans
      (finrank_fintype_fun_eq_card K)
  apply (generic_onto Bᵀ (fun y => (block y j)ᵀ) he x hsur).mono
  rintro y ⟨hy,_⟩
  apply Tests.inj_of_rank
  rw [← Matrix.rank_transpose]
  exact Matrix.mulVec_surjective_iff_rank_eq_card.mp hy

theorem block_witness (hn : 7 ≤ n) (j : Fin m) :
    ∃ x : Raw K n m, Function.Injective (block x j).mulVec := by
  obtain ⟨u,hu,_⟩ := (Tests.seven_tests (K := K)).nonempty
  let a := Tests.reorder (Equiv.refl _) u
  have hr := ((hu (Equiv.refl _)).2 (fun _ _ => 1) (fun _ _ => one_ne_zero)).1.cameras 0
  have hi : Function.Injective (rawT 0 a).mulVec := Tests.inj_of_rank hr
  let b := normLift a
  let e : Fin 7 ↪ Fin n := Fin.castLEEmb hn
  let w := Function.extend e (linesOf b) (fun _ => 0)
  let y : Raw K n m := Sum.elim (fun q => b (.inl (0,q.2))) (fun q => w q.1 q.2.1 q.2.2)
  refine ⟨y,fun v v' h => hi ?_⟩
  funext ⟨i,s⟩
  have he : linesOf y (e i) = linesOf b i := e.injective.extend_apply (linesOf b) (fun _ => 0) i
  have hc : camOf y j = camOf b 0 := rfl
  have eq := congrFun h (e i,s)
  simp only [block,Matrix.mulVec,dotProduct,cameraBlock,Matrix.of_apply,rawImage,he,hc] at eq
  exact eq

theorem short_witness {t : ℕ} {x : NormIndex (Fin m) t → K}
    (hx : Function.Surjective (rawJ x).mulVec) :
    Function.Surjective (jac (normLift x)).mulVec := by
  unfold rawJ at hx
  rw [incidence_eq_mul_variation] at hx
  intro y
  obtain ⟨v,hv⟩ := hx y
  rw [← Matrix.mulVec_mulVec] at hv
  exact ⟨_,hv⟩
end Polynomial

section Differential
omit [NeZero m]
abbrev Kept (n m : ℕ) := (Fin n × Fin 2 × Fin 4) ⊕ Fin m

def keep (K : Type) [RCLike K] (n m : ℕ) : Raw K n m →ₗ[K] (Kept n m → K) :=
  LinearMap.funLeft K K (Sum.elim Sum.inr (fun j => Sum.inl (j,2,3)))

theorem block_zero (v : Fin 11 → K) (j : Fin m)
    (h : ∀ i s, rawImage z j i ⬝ᵥ
      ((∑ g, v g • normCameraDir g) *ᵥ linesOf z i s) = 0) :
    block z j *ᵥ v = 0 := by
  funext ⟨i,s⟩
  have e := incidence_mulVec (rawImage z) (camOf z) (linesOf z)
    (fun _ => normCameraDir) (fun _ : Empty => 0)
    (Sum.elim (fun q => v q.2) 0) j i s
  simpa [Matrix.mulVec,dotProduct,incidence,Fintype.sum_sum_type,Fintype.sum_prod_type,
    block,ite_mul] using e.trans (by simpa using h i s)

theorem keep_kernel {r : Pivot n m} (hp : OnPatch r z)
    (hc : ∀ j, Function.Injective (block z j).mulVec)
    (v : Raw K n m) (hv : fderiv K (photo r) z v = 0) (hk : keep K n m v = 0) :
    v = 0 := by
  have hw (i s) : linesOf v i s = 0 := funext fun b => congrFun hk (.inl (i,s,b))
  have he := imaging_equation r (fun _ _ => 1) z hp v
  change _ *ᵥ fderiv K (photo r) z v = _ at he
  rw [hv,Matrix.mulVec_zero,eq_neg_iff_add_eq_zero,zero_add] at he
  have hcam (j : Fin m) : camOf v j = 0 := by
    let A := camOf v j
    have h0 : A 2 3 = 0 := congrFun hk (.inr j)
    let a := ![A 0 0,A 0 1,A 0 2,A 0 3,A 1 0,A 1 1,A 1 2,A 1 3,A 2 0,A 2 1,A 2 2]
    have ea : (∑ g, a g • normCameraDir g) = A := by
      have h := normCamera_add (0 : Fin 11 → K) a
      rw [zero_add] at h
      rw [← sub_eq_iff_eq_add'.mpr h]
      ext b c
      fin_cases b <;> fin_cases c <;> simp [normCamera,a,h0]
    have ha : a = 0 := by
      apply hc j
      rw [Matrix.mulVec_zero]
      apply block_zero
      intro i s
      rw [ea]
      have e := congrFun he (j,i,s)
      have ec : (∑ g, v (.inl (j,g)) • rawCamera g) = camOf v j := by
        ext b c; simp [Matrix.sum_apply,rawCamera,camOf,mul_ite]
      rw [incidence_mulVec,ec] at e
      have ew : (∑ k, v (.inr k) • rawWorld k i s) = linesOf v i s := by
        ext b; simp [rawWorld,linesOf,mul_ite]
      rw [ew,hw,Matrix.mulVec_zero,dotProduct_zero,add_zero,chartRep,smul_dotProduct,
        smul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (div_ne_zero one_ne_zero (hp _ _))
    rw [ha] at ea
    simpa [A] using ea.symm
  funext p
  rcases p with ⟨j,a,b⟩ | ⟨i,s,b⟩
  · exact congrFun (congrFun (hcam j) a) b
  · exact congrFun (hw i s) b
end Differential

omit [NeZero m] in
theorem free_coordinates {r : Pivot n m} (hp : OnPatch r z)
    (hc : ∀ j, Function.Injective (block z j).mulVec)
    (hj : Function.Surjective (jac z).mulVec)
    {U : Set (Raw K n m)} (hu : U ∈ 𝓝 z) :
    ∃ (d : ℕ) (L : (Kept n m → K) →ₗ[K] (Fin d → K)),
      d + 2*n*m = 8*n + 12*m ∧
      ∀ᶠ w in 𝓝 (L (keep K n m z)), ∃ y ∈ U, photo r y = photo r z ∧
        L (keep K n m y) = w := by
  let A := (fderiv K (photo r) z).toLinearMap
  let W := LinearMap.ker A
  let B := (keep K n m).domRestrict W
  have hinj : LinearMap.ker B = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    exact Subtype.ext (keep_kernel hp hc v v.property hv)
  obtain ⟨Q,hQ⟩ := B.exists_leftInverse_of_injective hinj
  let d := finrank K W
  let e := (finBasis K W).equivFun
  let L : (Kept n m → K) →ₗ[K] (Fin d → K) := e.toLinearMap ∘ₗ Q
  let T := (L ∘ₗ keep K n m).toContinuousLinearMap
  have hs : Function.Surjective A := onto hp hj
  refine ⟨d,L,?_,?_⟩
  · have h := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_fintype_fun_eq_card,
      finrank_fintype_fun_eq_card] at h
    change finrank K (LinearMap.ker A) + _ = _
    simp only [R,D,IncRow,RawIndex,IncCol,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_fin] at h
    rw [add_comm,show 2*n*m = m*(n*2) by ring,h]
    ring
  · have hsur : Function.Surjective ((fderiv K (photo r) z).prod T) := by
      rintro ⟨b,c⟩
      obtain ⟨u,hu'⟩ := hs b
      let w := e.symm (c - T u)
      refine ⟨u + w.val,Prod.ext ?_ ?_⟩
      · change A (u + w.val) = b
        rw [map_add,hu',show A w.val = 0 from w.property,add_zero]
      · change T (u + w.val) = c
        rw [map_add]
        change T u + e (Q (B w)) = c
        rw [show Q (B w) = w from DFunLike.congr_fun hQ w]
        simp [w]
    have hd := ((smooth hp).hasStrictFDerivAt_fderiv one_ne_zero).prodMk T.hasStrictFDerivAt
    have H := image_mem_map (m := fun y => (photo r y,T y)) hu
    rw [hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsur)] at H
    have ht : Tendsto (fun w => (photo r z,w)) (𝓝 (T z)) (𝓝 (photo r z,T z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually H] with w hw
    obtain ⟨y,hy,he⟩ := hw
    exact ⟨y,hy,congrArg Prod.fst he,congrArg Prod.snd he⟩

section Orbit
open Zariski
variable {d : ℕ}
abbrev Params (n m : ℕ) := Fin 15 ⊕ (Fin n × Fin 2 × Fin 2) ⊕ Fin m
abbrev Choices (n : ℕ) := LinePerm n × Fin 16

/-- Fifteen projective parameters, four basis entries per line and
one unconstrained camera entry per view. -/
def orbitPoly (x : Raw K n m) (q : Choices n) :
    Kept n m → MvPolynomial (Params n m) K :=
  Sum.elim (fun i =>
    ∑ s : Fin 2, X (.inr (.inl (i.1,i.2.1,s))) *
      ∑ b : Fin 4, homog (d := 15) q.2 (fun a => X (.inl a))
        (finProdFinEquiv (i.2.2,b)) * C (linesOf x (q.1 i.1) s b))
    (fun j => X (.inr (.inr j)))

def projected (x : Raw K n m) (L : (Kept n m → K) →ₗ[K] (Fin d → K))
    (q : Choices n) : Fin d → MvPolynomial (Params n m) K :=
  fun i => ∑ a, C (LinearMap.toMatrix' L i a) * orbitPoly x q a

omit [NeZero m] in
theorem eval_projected (x : Raw K n m) (L : (Kept n m → K) →ₗ[K] (Fin d → K))
    (q : Choices n) (u : Params n m → K) :
    polyMap (projected x L q) u = L (polyMap (orbitPoly x q) u) := by
  rw [← LinearMap.toMatrix'_mulVec L]
  funext i
  simp [polyMap,projected,Matrix.mulVec,dotProduct]

theorem orbit_cover {x y : Raw K n m} (hx : Admissible x) (hy : Admissible y)
    (he : World.toClass (scene hx).world = World.toClass (scene hy).world) :
    ∃ (q : Choices n) (u : Params n m → K), polyMap (orbitPoly x q) u = keep K n m y := by
  obtain ⟨g,σ,hg⟩ := World.toClass_eq_iff.mp he
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk G =>
    have coeff (i : Fin n) (s : Fin 2) : ∃ a : Fin 2 → K,
        ∑ r, a r • (G.val *ᵥ linesOf x (σ i) r) = linesOf y i s := by
      have hb : ((scene hx).world (σ i)).IsBasis (linesOf x (σ i) 0) (linesOf x (σ i) 1) :=
        Line.ofBasis_isBasis _ _ (hx.indep (σ i))
      have hm : linesOf y i s ∈ ((scene hy).world i).space := by
        apply Submodule.subset_span
        fin_cases s <;> simp
      rw [hg] at hm
      change linesOf y i s ∈ (G • (scene hx).world (σ i)).space at hm
      rw [← hb.smul G] at hm
      obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hm
      exact ⟨![a,b],by rw [Fin.sum_univ_two]; exact hab⟩
    choose a ha using coeff
    let v : Fin 16 → K := fun i => G.val ((finProdFinEquiv (m := 4) (n := 4)).symm i).1 ((finProdFinEquiv (m := 4) (n := 4)).symm i).2
    have hv : v ≠ 0 := by
      intro hz
      apply G.ne_zero
      ext i j
      simpa [v] using congrFun hz (finProdFinEquiv (i,j))
    obtain ⟨l,hl⟩ := Function.ne_iff.mp hv
    change v l ≠ 0 at hl
    let w := fun i : Fin 15 => v (l.succAbove i) / v l
    have hw (i : Fin 16) : homog (d := 15) l w i = v i / v l := by
      revert i
      exact (Fin.forall_iff_succAbove l).mpr ⟨by rw [homog_same,div_self hl],
        fun i => by rw [homog_succAbove]⟩
    let u : Params n m → K := Sum.elim w (Sum.elim
      (fun i => a i.1 i.2.1 i.2.2 * v l) (fun j => camOf y j 2 3))
    refine ⟨(σ,l),u,?_⟩
    funext i
    rcases i with ⟨i,s,b⟩ | j
    · have eu (c : Fin 4) : eval u (homog (d := 15) l (fun a => X (.inl a))
          (finProdFinEquiv (b,c))) = G.val b c / v l := by
        have e := congrFun (map_homog (eval u) l (fun a => X (.inl a))) (finProdFinEquiv (b,c))
        simp only [Function.comp_apply,Function.comp_def,eval_X] at e
        refine e.trans ((hw _).trans ?_)
        simp [v]
      change eval u _ = linesOf y i s b
      rw [← ha]
      simp only [orbitPoly,Sum.elim_inl,map_sum,map_mul,eval_X,eval_C,eu,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
      refine Finset.sum_congr rfl fun r _ => ?_
      change a i s r * v l * _ = _
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      field_simp
    · exact eval_X _
end Orbit

open Zariski

theorem dense_principal {σ : Type} {p : MvPolynomial σ K} (hp : p ≠ 0) :
    Dense {x : σ → K | eval x p ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro W ho ⟨x,hx⟩
  obtain ⟨s,hs,hm,sub⟩ := OpenBox.exists_open_pi_subset ho hx
  have hi (i : σ) : (s i).Infinite := by
    let f : ℝ → K := fun t => x i + (t : K)
    have hc : Continuous f := continuous_const.add RCLike.continuous_ofReal
    have hinj : Function.Injective f := fun _ _ h => RCLike.ofReal_injective (add_left_cancel h)
    have hn : (f ⁻¹' s i).Nonempty := ⟨0,by simpa [f] using hm i⟩
    exact ((OpenBox.infinite_of_isOpen_real ((hs i).preimage hc) hn).image hinj.injOn).mono
      (Set.image_preimage_subset f _)
  by_contra h
  apply hp
  refine MvPolynomial.funext_set s hi fun y hy => ?_
  rw [map_zero]
  exact not_not.mp fun hn => h ⟨y,sub hy,hn⟩

omit [NeZero m] in
theorem escape {d : ℕ} (hd : 15 + 4*n + m < d)
    (x : Raw K n m) (L : (Kept n m → K) →ₗ[K] (Fin d → K))
    {U : Set (Fin d → K)} (hu : U ∈ 𝓝 (L (keep K n m x))) :
    ∃ w ∈ U, ∀ q u, polyMap (projected x L q) u ≠ w := by
  let T := fun q => polyMap (projected x L q) '' Set.univ
  have hdim : zdim (⋃ q, T q) < zdim (Set.univ : Set (Fin d → K)) := by
    rw [zdim_univ,Nat.card_fin]
    refine lt_of_le_of_lt (zdim_le_of_subset_iUnion (T := T) Set.Subset.rfl ?_) hd
    intro q
    apply le_trans (zdim_image_polyMap_le _ _) ((zdim_le_card _).trans ?_)
    simp only [Params,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod]
    omega
  obtain ⟨p,hp,hne⟩ := exists_relation_of_zdim_lt hdim
  have hn : p ≠ 0 := fun h => hne (h.symm ▸ Ideal.zero_mem _)
  obtain ⟨w,hw,hv⟩ := mem_closure_iff_nhds.mp (dense_principal hn _) U hu
  exact ⟨w,hw,fun q u he => hv (mem_vanishingIdeal.mp hp w
    (Set.mem_iUnion.mpr ⟨q,u,trivial,he⟩))⟩

theorem two_of_rank (hn : 7 ≤ n) (hd : 15 + 2*n*m < 4*n + 11*m)
    (hj : ∃ x : Raw K n m, Function.Surjective (jac x).mulVec)
    {U V : Set (Source K n (Fin m))} (hu : Prescribed U) (hv : Prescribed V) :
    ∃ s t : Scene K n (Fin m), s.toSource ∈ U ∧ t.toSource ∈ V ∧ s.ordered = t.ordered ∧
      World.toClass s.world ≠ World.toClass t.world := by
  obtain ⟨x,hx⟩ := hj
  have hc : GenericIn (⋂ j, {y : Raw K n m | Function.Injective (block y j).mulVec}) Set.univ := by
    apply GenericIn.iInter isIrred_univ
    intro j
    obtain ⟨a,ha⟩ := block_witness (K := K) hn j
    exact generic_block a j ha
  have h := (principal (hu.inter isIrreducible_validSet hv)).inter isIrred_univ
    ((generic_jac x hx).inter isIrred_univ hc)
  obtain ⟨p,hp,hgood⟩ := h
  obtain ⟨a,_,ha⟩ := notMem_vanishingIdeal.mp hp
  obtain ⟨⟨ha',hau,_⟩,hj',hb⟩ := hgood a trivial ha
  obtain ⟨r,w,hw⟩ := (imageAtlas K n (Fin m)).cover (scene ha').ordered
  have hpatch := ((scene_chart ha' r w).mp hw.symm).1
  have near : ∀ᶠ y in 𝓝 a, OnPatch r y ∧ eval y p ≠ 0 := by
    refine Eventually.and ?_ ((OpenBox.continuous_eval p).continuousAt.eventually_ne ha)
    change ∀ᶠ y in 𝓝 a, OnPatch r y
    simp only [OnPatch,eventually_all]
    intro j i
    have hcont : Continuous fun y : Raw K n m => rawImage y j i (r j i) := by
      generalize r j i = b
      fin_cases b <;> simp [rawImage,lineVec,cross_apply,Matrix.mulVec,dotProduct,
        camOf,linesOf] <;> fun_prop
    exact hcont.continuousAt.eventually_ne (hpatch j i)
  obtain ⟨d,L,he,hn'⟩ := free_coordinates hpatch (Set.mem_iInter.mp hb) hj' near
  obtain ⟨b,⟨y,⟨hy,hyp⟩,hey,hL⟩,hout⟩ := escape (by omega) a L hn'
  obtain ⟨⟨hy',_,hyv⟩,_⟩ := hgood y trivial hyp
  refine ⟨scene ha',scene hy',hau,hyv,?_,?_⟩
  · exact ((scene_chart ha' r _).mpr ⟨hpatch,rfl⟩).trans
      ((scene_chart hy' r _).mpr ⟨hy,hey⟩).symm
  · intro hw'
    obtain ⟨q,u,eq⟩ := orbit_cover ha' hy' hw'
    exact hout q u (by rw [eval_projected,eq,hL])

section Witnesses
omit [NeZero m]
open Tests

theorem prefix_rank {t : ℕ} (u : NormIndex (Fin m) t → K)
    (hu : InChart r2 u)
    (hs : Function.Surjective (fderiv K (imaging r2 (fun _ _ => 1) ∘ normLift) u)) :
    Function.Surjective (jac (normLift u)).mulVec := by
  apply short_witness
  rw [Matrix.mulVec_surjective_iff_rank_eq_card,
    ← rank_diffMat (α := fun _ _ => 1) hu (fun _ _ => one_ne_zero),
    rank_diffMat_eq_finrank_range,LinearMap.range_eq_top.mpr hs,
    finrank_top,finrank_fintype_fun_eq_card]

theorem rank_seven : ∃ x : Raw K 7 4, Function.Surjective (jac x).mulVec := by
  obtain ⟨x,hx,_⟩ := (seven_tests (K := K)).nonempty
  have h := hx (Equiv.refl _)
  exact ⟨_,prefix_rank _ (chart_cut h.1) (h.2 (fun _ _ => 1) (fun _ _ => one_ne_zero)).1.surj⟩

theorem rank_eight : ∃ x : Raw K 8 3, Function.Surjective (jac x).mulVec := by
  obtain ⟨x,hx,_⟩ := (eight_tests (K := K)).nonempty
  have h := hx (Equiv.refl _)
  exact ⟨_,prefix_rank _ (chart_cut h.1) (h.2 (fun _ _ => 1) (fun _ _ => one_ne_zero)).1.surj⟩

/-- At the two projections (x,y,z) and (x,y,w) the frame (e₀,e₁)
has independent incidence variations in the last two coordinates.
This is a polynomial rank witness only, so the frames may coincide. -/
theorem rank_two : ∃ x : Raw K n 2, Function.Surjective (jac x).mulVec := by
  let A : Fin 2 → Matrix (Fin 3) (Fin 4) K :=
    ![!![1,0,0,0;0,1,0,0;0,0,1,0],!![1,0,0,0;0,1,0,0;0,0,0,1]]
  let B : Fin 2 → Fin 4 → K := ![![1,0,0,0],![0,1,0,0]]
  let x : Raw K n 2 := Sum.elim (fun q => A q.1 q.2.1 q.2.2) (fun q => B q.2.1 q.2.2)
  refine ⟨x,fun w => ?_⟩
  let V (i : Fin n) (s : Fin 2) : Fin 4 → K := ![0,0,w (0,i,s),w (1,i,s)]
  let v : Raw K n 2 := Sum.elim 0 (fun q => V q.1 q.2.1 q.2.2)
  refine ⟨v,?_⟩
  funext ⟨j,i,s⟩
  have ec : (∑ g, v (.inl (j,g)) • (rawCamera g : Matrix (Fin 3) (Fin 4) K)) = 0 := by simp [v]
  have ew : (∑ k, v (.inr k) • (rawWorld k i s : Fin 4 → K)) = V i s := by
    ext b; simp [rawWorld,v,mul_ite]
  rw [jac,incidence_mulVec,ec,ew,Matrix.zero_mulVec,dotProduct_zero,zero_add]
  change lineVec (A j) B ⬝ᵥ (A j *ᵥ V i s) = _
  fin_cases j <;> simp [lineVec,A,B,V,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    Fin.sum_univ_four,cross_apply]
end Witnesses

section Cases
omit [NeZero m]

/-- The excess over projective transformations is unchanged by adjoining
the four frame parameters per line and one scale per camera. -/
theorem excess (h : (n = 7 ∧ m = 4) ∨ (n = 8 ∧ m = 3) ∨ (10 ≤ n ∧ m = 2)) :
    4*n + 11*m - 2*n*m = 15 + (if m = 4 then 1 else if m = 3 then 2 else 7) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨_,rfl⟩ <;> norm_num; omega

/-- Lemma 13 for the positive-dimensional prefixes. Both prescriptions are on
the original source and need not be stable under a change of coordinates. -/
theorem two_prefixes
    (h : (n = 7 ∧ m = 4) ∨ (n = 8 ∧ m = 3) ∨ (10 ≤ n ∧ m = 2))
    {U V : Set (Source K n (Fin m))} (hU : Prescribed U) (hV : Prescribed V) :
    ∃ s t : Scene K n (Fin m), s.toSource ∈ U ∧ t.toSource ∈ V ∧ s.ordered = t.ordered ∧
      World.toClass s.world ≠ World.toClass t.world := by
  have : NeZero m := ⟨by omega⟩
  have hd := excess h
  apply two_of_rank (by omega) (by split_ifs at hd <;> omega) _ hU hV
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨_,rfl⟩
  · exact rank_seven
  · exact rank_eight
  · exact rank_two

end Cases
end Unlabeled.PrefixPositive
