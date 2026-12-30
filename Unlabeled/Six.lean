module

public import Unlabeled.SixCert
public import Unlabeled.IncidenceDiff
public import Unlabeled.OpenBox
public import Unlabeled.Lifts
public import Unlabeled.DetWorld
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace Unlabeled.Six
open Filter SixInput
open scoped Topology Matrix

abbrev J := Fin 9
abbrev I := Fin 6
abbrev R := IncRow J I
abbrev D := RawIndex J I
abbrev Pivot := J → I → Fin 3
abbrev Raw (K : Type*) := D → K
abbrev Target (K : Type*) := R → K

variable {K : Type*} [RCLike K]

def point (K : Type*) [RCLike K] (L : Lines) (M : J → Cam) : Raw K
  | .inl (j,a,b) => mat K (M j) a b
  | .inr (i,s,b) => x K L i s b

def jac (z : Raw K) := incidence (rawImage z) (camOf z) (linesOf z)
  (fun _ => rawCamera) rawWorld

theorem jac_point (L : Lines) (M : J → Cam) :
    jac (point K L M) = SixCert.fieldJac K L M := by
  unfold SixCert.fieldJac
  have e : (fun j => y K L (M j)) = rawImage (point K L M) := by
    funext j i; exact y_eq K L (M j) i
  rw [e]
  rfl

def photo (r : Pivot) : Raw K → Target K := imaging r (fun _ _ => 1)

def OnPatch (r : Pivot) (z : Raw K) := ∀ j i, rawImage z j i (r j i) ≠ 0

theorem onto {r : Pivot} {z : Raw K} (hp : OnPatch r z)
    (hs : Function.Surjective (jac z).mulVec) :
    Function.Surjective (fderiv K (photo r) z) := by
  let U := imageMatrix r (camOf z) (linesOf z)
  have hu : Function.Injective U.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (imaging_det_ne r z hp)))
  intro w
  let k : R → K := fun p => 1 / rawImage z p.1 p.2.1 (r p.1 p.2.1)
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

theorem smooth {r : Pivot} {z : Raw K} (hp : OnPatch r z) :
    ContDiffAt K 1 (photo r) z := by
  apply contDiffAt_pi.mpr
  rintro ⟨j,i,s⟩
  have h (a : Fin 3) : ContDiff K 1 (fun u : Raw K => rawImage u j i a) := by
    fin_cases a <;> simp [rawImage,lineVec,cross_apply,Matrix.mulVec,dotProduct,
      camOf,linesOf] <;> fun_prop
  exact ((contDiffAt_const (c := (1 : K))).div (h _).contDiffAt (hp j i)).mul
    (h ((r j i).succAbove s)).contDiffAt

theorem photo_open {r : Pivot} {z : Raw K} (hp : OnPatch r z)
    (hs : Function.Surjective (jac z).mulVec) :
    map (photo r) (𝓝 z) = 𝓝 (photo r z) :=
  ((smooth hp).hasStrictFDerivAt_fderiv one_ne_zero).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (onto hp hs))

private theorem cross_cont {T : Type*} [TopologicalSpace T] {u v : T → Fin 3 → K}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun t => u t ⨯₃ v t := by
  apply continuous_pi
  intro a
  fin_cases a <;> simp [cross_apply] <;> fun_prop

private theorem raw_cont (j : J) (i : I) : Continuous fun z : Raw K => rawImage z j i := by
  unfold rawImage lineVec
  apply cross_cont <;> apply continuous_pi <;> intro a <;>
    simp [Matrix.mulVec,dotProduct,camOf,linesOf] <;> fun_prop

private theorem jac_cont : Continuous (jac (K := K)) := by
  apply continuous_matrix
  rintro ⟨j,i,s⟩ (⟨k,q⟩|q)
  · have h := raw_cont (K := K) j i
    simp only [jac,incidence,Matrix.of_apply,Sum.elim_inl,cameraBlock,dotProduct,
      Matrix.mulVec,linesOf]
    split <;> fun_prop
  · have h := raw_cont (K := K) j i
    simp only [jac,incidence,Matrix.of_apply,Sum.elim_inr,worldBlock,dotProduct,
      Matrix.mulVec,camOf]
    fun_prop

theorem jac_near {z : Raw K} (h : Function.Surjective (jac z).mulVec) :
    ∀ᶠ u in 𝓝 z, Function.Surjective (jac u).mulVec := by
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  have hdet : Continuous fun u => (jac u * B).det :=
    (jac_cont.matrix_mul continuous_const).matrix_det
  filter_upwards [hdet.continuousAt.eventually_ne (x := z)
    (show (jac z * B).det ≠ 0 by simp [hB])] with u hu
  have hs : Function.Surjective (jac u * B).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hu))
  intro y
  obtain ⟨v,hv⟩ := hs y
  exact ⟨B *ᵥ v, by rw [Matrix.mulVec_mulVec, hv]⟩

def Admissible (z : Raw K) : Prop :=
  ∀ j, (camOf z j).rank = 3 ∧ (∀ i, rawImage z j i ≠ 0) ∧
    ∀ i k, i ≠ k → rawImage z j i ⨯₃ rawImage z j k ≠ 0

theorem admissible_near {z : Raw K} (h : Admissible z) :
    ∀ᶠ u in 𝓝 z, Admissible u := by
  simp only [Admissible, eventually_all, eventually_and]
  intro j
  obtain ⟨t, ht⟩ := (rank_eq_three_iff _).mp (h j).1
  refine ⟨?_, fun i => (raw_cont j i).continuousAt.eventually_ne ((h j).2.1 i), ?_⟩
  · have hc : Continuous fun u : Raw K => ((camOf u j).submatrix id t).det := by
      apply Continuous.matrix_det
      exact continuous_matrix fun _ _ => continuous_apply _
    filter_upwards [hc.continuousAt.eventually_ne ht] with u hu
    exact (rank_eq_three_iff _).mpr ⟨t,hu⟩
  · exact fun i k e => (cross_cont (raw_cont j i) (raw_cont j k)).continuousAt.eventually_ne
      ((h j).2.2 i k e)

variable {z : Raw K}

theorem Admissible.indep (h : Admissible z) (i : I) :
    LinearIndependent K ![linesOf z i 0, linesOf z i 1] := by
  have hn := (h 0).2.1 i
  rw [rawImage,lineVec,crossProduct_ne_zero_iff_linearIndependent] at hn
  apply LinearIndependent.of_comp (camOf z 0).mulVecLin
  rw [show (camOf z 0).mulVecLin ∘ ![linesOf z i 0,linesOf z i 1] =
      ![camOf z 0 *ᵥ linesOf z i 0, camOf z 0 *ᵥ linesOf z i 1] by
        funext s; fin_cases s <;> rfl]
  exact hn

def scene (h : Admissible z) : Scene K 6 J where
  world i := Line.ofBasis _ _ (h.indep i)
  camera j := Camera.mk' _ (h j).1
  valid j := (valid_mk'_iff (h j).1 (fun i => Line.ofBasis_isBasis _ _ (h.indep i))).mpr (h j).2

theorem scene_ordered (h : Admissible z) (j : J) (i : I) :
    (scene h).ordered j i = Projectivization.mk K (rawImage z j i) ((h j).2.1 i) :=
  imageLine_mk (h j).1 (Line.ofBasis_isBasis _ _ (h.indep i)) ((scene h).valid j |>.visible i)

theorem scene_chart (h : Admissible z) (r : Pivot) (w : Target K) :
    (scene h).ordered = (imageAtlas K 6 J).chart r w ↔ OnPatch r z ∧ photo r z = w := by
  have e (j : J) (i : I) :
      (scene h).ordered j i = (imageAtlas K 6 J).chart r w j i ↔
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

theorem admA (K : Type*) [RCLike K] : Admissible (point K LINES A) := by
  intro j
  exact ⟨rankA K j, (valid_mk'_iff (rankA K j)
    (fun i => Line.ofBasis_isBasis _ _ (independent K goodC i))).mp (validA K j)⟩

theorem admB (K : Type*) [RCLike K] : Admissible (point K DUAL B) := by
  intro j
  exact ⟨rankB K j, (valid_mk'_iff (rankB K j)
    (fun i => Line.ofBasis_isBasis _ _ (independent K (goodB 0) i))).mp (validB K j)⟩

theorem common (K : Type*) [RCLike K] :
    ∃ r : Pivot, OnPatch r (point K LINES A) ∧ OnPatch r (point K DUAL B) ∧
      photo r (point K LINES A) = photo r (point K DUAL B) := by
  have he : (scene (admA K)).ordered = (scene (admB K)).ordered := funext (ordered_eq K)
  obtain ⟨r,w,hw⟩ := (imageAtlas K 6 J).cover (scene (admA K)).ordered
  obtain ⟨ha,ea⟩ := (scene_chart (admA K) r w).mp hw.symm
  obtain ⟨hb,eb⟩ := (scene_chart (admB K) r w).mp (he.symm.trans hw.symm)
  exact ⟨r,ha,hb,ea.trans eb.symm⟩

def extra (u : Raw K) (i : I) := lineVec (mat K C) (linesOf u i)

def ExtraValid (u : Raw K) :=
  (∀ i, extra u i ≠ 0) ∧ ∀ i k, i ≠ k → extra u i ⨯₃ extra u k ≠ 0

private theorem extra_cont (i : I) : Continuous fun u : Raw K => extra u i := by
  unfold extra lineVec
  apply cross_cont <;> apply continuous_pi <;> intro a <;>
    simp only [Matrix.mulVec, dotProduct, linesOf] <;> fun_prop

private theorem extra_near (K : Type*) [RCLike K] :
    ∀ᶠ u in 𝓝 (point K LINES A), ExtraValid u := by
  have he : ExtraValid (point K LINES A) :=
    (valid_mk'_iff (rankC K) (fun i => Line.ofBasis_isBasis _ _ (independent K goodC i))).mp
      (validC K)
  simp only [ExtraValid, eventually_and, eventually_all]
  exact ⟨fun i => (extra_cont i).continuousAt.eventually_ne (he.1 i),
    fun i k e => (cross_cont (extra_cont i) (extra_cont k)).continuousAt.eventually_ne
      (he.2 i k e)⟩

def separated (u v : Raw K) :=
  ∀ π : LinePerm 6, (SixPerm.cameraMatrix (fun i => extra u (π i)) (linesOf v)).det ≠ 0

theorem separated_near (K : Type*) [RCLike K] :
    ∀ᶠ p in 𝓝 (point K LINES A, point K DUAL B), separated p.1 p.2 := by
  simp only [separated, eventually_all]
  intro π
  have hc : Continuous fun p : Raw K × Raw K =>
      (SixPerm.cameraMatrix (fun i => extra p.1 (π i)) (linesOf p.2)).det := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i k
    simp only [SixPerm.cameraMatrix_apply,linesOf]
    exact ((continuous_apply _).comp ((extra_cont _).comp continuous_fst)).mul
      ((continuous_apply _).comp continuous_snd)
  apply hc.continuousAt.eventually_ne
  have ey : (fun i => extra (point K LINES A) (π i)) = fun i => y K LINES C (π i) :=
    funext fun i => (y_eq K LINES C (π i)).symm
  dsimp only
  rw [ey]
  exact SixPerm.det_cameraMatrix_ne_zero K π

theorem worlds_ne {u v : Raw K} (hu : Admissible u) (hv : Admissible v)
    (he : ExtraValid u) (hs : separated u v) :
    World.toClass (scene hu).world ≠ World.toClass (scene hv).world := by
  have h : Valid (Camera.mk' _ (rankC K)) (scene hu).world :=
    (valid_mk'_iff (rankC K) (fun i => Line.ofBasis_isBasis _ _ (hu.indep i))).mpr he
  have hn := SixPerm.not_explains_of_det h he.1
    (fun i => imageLine_mk (rankC K) (Line.ofBasis_isBasis _ _ (hu.indep i)) (h.visible i))
    (w := (scene hv).world) (x := linesOf v)
    (fun i => Line.ofBasis_isBasis _ _ (hv.indep i)) hs
  exact fun e => hn (e ▸ ⟨_,_,h,rfl,rfl⟩)

/-- Regularity in the redundant frame and camera coordinates of equation (5). -/
def Regular (r : Pivot) (s : Scene K 6 J) : Prop :=
  ∃ (u : Raw K) (h : Admissible u), scene h = s ∧ OnPatch r u ∧
    HasStrictFDerivAt (photo r) (fderiv K (photo r) u) u ∧
    Function.Surjective (fderiv K (photo r) u)

def TwoLifts (r : Pivot) (w : Target K) :=
  ∃ s t : Scene K 6 J, s.ordered = (imageAtlas K 6 J).chart r w ∧
    t.ordered = s.ordered ∧ Regular r s ∧ Regular r t ∧
    World.toClass s.world ≠ World.toClass t.world

def Ready (r : Pivot) (z : Raw K) :=
  Admissible z ∧ OnPatch r z ∧ Function.Surjective (jac z).mulVec

theorem Ready.regular {r : Pivot} (h : Ready r z) : Regular r (scene h.1) :=
  ⟨z,h.1,rfl,h.2.1,(smooth h.2.1).hasStrictFDerivAt_fderiv one_ne_zero,onto h.2.1 h.2.2⟩

theorem Ready.near {r : Pivot} (h : Ready r z) : ∀ᶠ u in 𝓝 z, Ready r u := by
  have hp : ∀ᶠ u in 𝓝 z, OnPatch r u := by
    simp only [OnPatch,eventually_all]
    exact fun j i => ((continuous_apply _).comp (raw_cont j i)).continuousAt.eventually_ne
      (h.2.1 j i)
  exact (admissible_near h.1).and (hp.and (jac_near h.2.2))

private theorem overlap_aux {E T : Type*} [TopologicalSpace E] [TopologicalSpace T]
    (f : E → T) {a b : E} (hf : map f (𝓝 a) = 𝓝 (f a))
    (hg : map f (𝓝 b) = 𝓝 (f b)) (he : f a = f b)
    {P : E → E → Prop} (hd : ∀ᶠ p in 𝓝 (a,b), P p.1 p.2) :
    ∃ U : Set T, IsOpen U ∧ U.Nonempty ∧ ∀ w ∈ U, ∃ u v, f u = w ∧ f v = w ∧ P u v := by
  obtain ⟨U,hU,V,hV,hsep⟩ := mem_nhds_prod_iff.mp hd
  have ua := image_mem_map (m := f) hU
  have vb := image_mem_map (m := f) hV
  rw [hf, he] at ua
  rw [hg] at vb
  obtain ⟨O,hO,ho,hx⟩ := mem_nhds_iff.mp (inter_mem ua vb)
  refine ⟨O,ho,⟨_,hx⟩,fun w hw => ?_⟩
  obtain ⟨⟨u,hu,eu⟩,v,hv,ev⟩ := hO hw
  exact ⟨u,v,eu,ev,hsep (show (u,v) ∈ U ×ˢ V from ⟨hu,hv⟩)⟩

private theorem overlap {r : Pivot} {a b : Raw K} (hA : Ready r a) (hB : Ready r b)
    (he : photo r a = photo r b) (hx : ∀ᶠ u in 𝓝 a, ExtraValid u)
    (hd : ∀ᶠ p in 𝓝 (a,b), separated p.1 p.2) :
    ∃ U : Set (Target K), IsOpen U ∧ U.Nonempty ∧ ∀ w ∈ U, TwoLifts r w := by
  have h : ∀ᶠ p in 𝓝 (a,b), Ready r p.1 ∧ Ready r p.2 ∧ ExtraValid p.1 ∧ separated p.1 p.2 :=
    (hA.near.prod_inl_nhds b).and ((hB.near.prod_inr_nhds a).and
      ((hx.prod_inl_nhds b).and hd))
  obtain ⟨O,ho,hn,hO⟩ := overlap_aux (photo r) (photo_open hA.2.1 hA.2.2)
    (photo_open hB.2.1 hB.2.2) he
    (P := fun u v => Ready r u ∧ Ready r v ∧ ExtraValid u ∧ separated u v) h
  refine ⟨O,ho,hn,fun w hw => ?_⟩
  obtain ⟨u,v,eu,ev,hr,ht,hex,hs⟩ := hO w hw
  have ea := (scene_chart hr.1 r w).mpr ⟨hr.2.1,eu⟩
  have eb := (scene_chart ht.1 r w).mpr ⟨ht.2.1,ev⟩
  exact ⟨_,_,ea,eb.trans ea.symm,hr.regular,ht.regular,
    worlds_ne hr.1 ht.1 hex hs⟩

theorem two_lifts_open (K : Type*) [RCLike K] :
    ∃ (r : Pivot) (U : Set (Target K)), IsOpen U ∧ U.Nonempty ∧ ∀ w ∈ U, TwoLifts r w := by
  obtain ⟨r,ha,hb,he⟩ := common K
  have hA : Ready r (point K LINES A) :=
    ⟨admA K,ha,by rw [jac_point]; exact SixCert.surjectiveA K⟩
  have hB : Ready r (point K DUAL B) :=
    ⟨admB K,hb,by rw [jac_point]; exact SixCert.surjectiveB K⟩
  exact ⟨r,overlap hA hB he (extra_near K) (separated_near K)⟩

theorem real_open :
    ∃ (r : Pivot) (U : Set (Target ℝ)), IsOpen U ∧ U.Nonempty ∧ ∀ w ∈ U, TwoLifts r w :=
  two_lifts_open ℝ

theorem dominant : orderedVariety ℂ 6 J = Set.univ := by
  obtain ⟨r,U,ho,hn,hl⟩ := two_lifts_open ℂ
  let A := imageAtlas ℂ 6 J
  let := A.topology
  have hi : PreirreducibleSpace (OrderedData ℂ 6 J) :=
    ⟨(isIrreducible_orderedData 6 J).isPreirreducible⟩
  have hd := (A.isOpen_range_chart r).dense (Set.range_nonempty _)
  have hsub : Set.range (A.chart r) ⊆ orderedVariety ℂ 6 J := by
    rintro _ ⟨w,rfl⟩
    change w ∈ A.chart r ⁻¹' (@closure _ A.topology (orderedImage ℂ 6 J))
    rw [← A.zClosure_preimage_chart, Zariski.mem_zClosure]
    intro p hp
    have e : p = 0 := OpenBox.eq_zero_of_eval_eq_zero_on_open_complex ho hn (by
      intro v hv
      obtain ⟨s,_,hs,_⟩ := hl v hv
      exact Zariski.mem_vanishingIdeal.mp hp v ⟨s,hs⟩)
    rw [e,map_zero]
  exact Set.eq_univ_of_forall fun y => closure_minimal hsub isClosed_orderedVariety (hd y)

theorem finite_generic :
    GenericOn (imageAtlas ℂ 6 J).topology
      {h | (orderedSceneClassLifts h).Finite} Set.univ := by
  have h := genericOn_finite_orderedSceneClassLifts (F := ℂ) (n := 6)
    (show (0 : J) ≠ 1 by decide) (by decide)
    (by rw [orderedVariety_zdim_eq_of_eq_univ dominant]; decide)
  rwa [dominant] at h

/-! Camera ranks at the two special lifts are checked independently of genericity. -/
open Elimination

private def equations (L : Lines) (M : Cam) := SixPerm.cameraMatrix (h L M) L

private def pivots (L : Lines) (M : Cam) (r c : Fin 11 → Fin 12) :=
  SixPerm.witness 11 (List.ofFn (packRow Modular.certPrime radix
    ((equations L M).submatrix r c)))

private theorem rank_special (L : Lines) (M : Cam) (hm : (mat K M).rank = 3)
    (r c : Fin 11 → Fin 12)
    (hc : Passes (equations L M) r c (pivots L M r c)) :
    (SixPerm.cameraMatrix (y K L M) (x K L)).rank = 11 := by
  have hl := le_rank_of_passes K (by decide) hc
  have eq : (equations L M).map (Int.cast : ℤ → K) =
      SixPerm.cameraMatrix (y K L M) (x K L) :=
    SixPerm.map_cameraMatrix (Int.castRingHom K) _ _
  rw [eq] at hl
  let T := SixPerm.cameraMatrix (y K L M) (x K L)
  have hd : T.det = 0 := by
    have e : y K L M = fun i => lineVec (mat K M) (x K L i) := funext (y_eq K L M)
    unfold T
    rw [e]
    exact Det.incidence _ _ (Camera.ne_zero_of_rank hm)
  have hu : T.rank ≤ 12 := T.rank_le_card_width
  have hn : T.rank ≠ 12 := by
    intro he
    have hsur : Function.Surjective T.mulVec :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr he
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_surjective_iff_isUnit.mp hsur)).ne_zero hd
  change 11 ≤ T.rank at hl
  change T.rank = 11
  omega

private def rowsA (j : J) : Fin 11 → Fin 12 :=
  if j = 1 then ![4,5,2,3,6,7,9,8,0,1,10]
  else if j = 3 then ![4,5,2,3,8,9,7,6,0,1,10]
  else ![4,5,2,3,0,1,6,7,8,9,if j = 6 then 11 else 10]

private def rowsB (j : J) : Fin 11 → Fin 12 :=
  if j = 1 then ![2,3,4,5,6,7,8,9,10,0,1]
  else if j = 3 then ![2,3,4,5,7,6,8,9,10,0,1]
  else ![2,3,4,5,6,7,0,1,8,9,10]

private def colsB (j : J) : Fin 11 → Fin 12 :=
  if j = 1 ∨ j = 3 then ![0,1,2,3,4,5,6,7,8,10,11] else Fin.castSucc

private theorem checkA (j : J) : Passes (equations LINES (A j)) (rowsA j) Fin.castSucc
    (pivots LINES (A j) (rowsA j) Fin.castSucc) := by
  fin_cases j <;> decide +kernel

private theorem checkB (j : J) : Passes (equations DUAL (B j)) (rowsB j) (colsB j)
    (pivots DUAL (B j) (rowsB j) (colsB j)) := by
  fin_cases j <;> decide +kernel

theorem camera_ranks (K : Type*) [RCLike K] (j : J) :
    (SixPerm.cameraMatrix (y K LINES (A j)) (x K LINES)).rank = 11 ∧
    (SixPerm.cameraMatrix (y K DUAL (B j)) (x K DUAL)).rank = 11 :=
  ⟨rank_special _ _ (rankA K j) _ _ (checkA j), rank_special _ _ (rankB K j) _ _ (checkB j)⟩

/-- The general one-view statement uses Proposition 5 only on its own locus. -/
theorem generic_camera :
    GenericOn ((lineAtlas ℂ).pi I).topology
      {w | ∀ x : Det.Frame6 ℂ, (∀ i, (w i).IsBasis (x i 0) (x i 1)) →
        GenericOn (viewAtlas ℂ 6).topology
          {p | (∀ (h : Det.Reps6 ℂ) (hn : ∀ i, h i ≠ 0),
            (fun i => Projectivization.mk ℂ (h i) (hn i)) = p →
              (SixPerm.cameraMatrix h x).rank = 11) ∧
            ∃! c, ∃ hv : Valid c w, hv.ordered = p} (worldVariety w)} Set.univ := by
  apply Det.genericSixWorld.mono
  exact fun _ hw _ hb => Det.generic_rank_eleven_unique hw.2 hb

theorem proposition7 :
    orderedVariety ℂ 6 J = Set.univ ∧
    GenericOn (imageAtlas ℂ 6 J).topology
      {h | h ∈ orderedImage ℂ 6 J ∧ (orderedSceneClassLifts h).Finite} Set.univ ∧
    ∃ (r : Pivot) (U : Set (Target ℝ)), IsOpen U ∧ U.Nonempty ∧ ∀ w ∈ U, TwoLifts r w := by
  have hr : GenericOn (imageAtlas ℂ 6 J).topology (orderedImage ℂ 6 J) Set.univ := by
    have h := genericOn_orderedImage (F := ℂ) (n := 6) (ι := J)
    rwa [dominant] at h
  exact ⟨dominant,hr.inter (isIrreducible_orderedData 6 J) finite_generic,real_open⟩

end Unlabeled.Six
