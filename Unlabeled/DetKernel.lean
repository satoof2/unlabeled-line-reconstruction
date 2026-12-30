module

public import Unlabeled.Det
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Projectivization.Independence

@[expose] public noncomputable section
namespace Unlabeled.Det
open Matrix Module SixPerm Topology
open scoped LinearAlgebra.Projectivization

variable {F : Type*} [Field F]
abbrev Vec12 (F : Type*) := Fin 12 → F
abbrev Mat12 (F : Type*) := Matrix (Fin 12) (Fin 12) F
abbrev Frame6 (F : Type*) := Fin 6 → Fin 2 → Fin 4 → F
abbrev Reps6 (F : Type*) := Fin 6 → Fin 3 → F

variable {w : World F 6} {x : Frame6 F} {h : Reps6 F}

theorem kernel_iff (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    (hn : ∀ i, h i ≠ 0) {D : Matrix (Fin 3) (Fin 4) F} {hr : D.rank = 3}
    (hv : Valid (Camera.mk' D hr) w) :
    cameraMatrix h x *ᵥ cameraVec D = 0 ↔
      hv.ordered = fun i => Projectivization.mk F (h i) (hn i) := by
  have e (i : Fin 6) : hv.ordered i = Projectivization.mk F (h i) (hn i) ↔
      ∀ s, h i ⬝ᵥ (D *ᵥ x i s) = 0 := by
    unfold Valid.ordered
    rw [imageLine_mk hr (hb i)]
    constructor
    · intro he s
      obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 he.symm
      rw [← ha, smul_dotProduct, dotProduct_comm]
      fin_cases s
      · exact (congrArg (a • ·) (dot_self_cross (D *ᵥ x i 0) (D *ᵥ x i 1))).trans (smul_zero _)
      · exact (congrArg (a • ·) (dot_cross_self (D *ᵥ x i 0) (D *ᵥ x i 1))).trans (smul_zero _)
    · intro he
      by_contra hh
      have hh := (Projectivization.independent_pair_iff_ne _ _).2 hh
      rw [
        Projectivization.independent_mk_iff_LinearIndependent,
        ← crossProduct_ne_zero_iff_linearIndependent] at hh
      exact hh (by rw [imageVec, cross_cross_eq_smul_sub_smul, dotProduct_comm _ (h i),
        dotProduct_comm _ (h i), he, he, zero_smul, zero_smul, sub_zero])
  constructor
  · intro hk
    exact funext fun i => (e i).2 fun s =>
      (cameraMatrix_mulVec h x D i s).symm.trans (congrFun hk (rows (i,s)))
  · intro he
    funext k
    obtain ⟨⟨i,s⟩,rfl⟩ := rows.surjective k
    exact (cameraMatrix_mulVec h x D i s).trans ((e i).1 (congrFun he i) s)

def validKernel (w : World F 6) (M : Mat12 F) :=
  {p ∈ validCameras w | ∃ (v : Vec12 F) (hv : matEquiv F v ≠ 0),
    Projectivization.mk F _ hv = p ∧ M *ᵥ v = 0}

theorem mem_validKernel_iff {M : Mat12 F} {v : Vec12 F} (hv : matEquiv F v ≠ 0) :
    Projectivization.mk F _ hv ∈ validKernel w M ↔
      Projectivization.mk F _ hv ∈ validCameras w ∧ M *ᵥ v = 0 := by
  constructor
  · rintro ⟨hp,u,hu,he,hk⟩
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 he.symm
    rw [← map_smul] at ha
    have ev := (matEquiv F).injective ha
    exact ⟨hp, by rw [← ev, mulVec_smul, hk, smul_zero]⟩
  · exact fun hp => ⟨hp.1,v,hv,rfl,hp.2⟩

theorem validKernel_eq (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    (hn : ∀ i, h i ≠ 0) :
    validKernel w (cameraMatrix h x) =
    Camera.point '' {c | ∃ hv : Valid c w,
      hv.ordered = fun i => Projectivization.mk F (h i) (hn i)} := by
  have aux (c : Camera F) : c.point ∈ validKernel w (cameraMatrix h x) ↔
      ∃ hv : Valid c w, hv.ordered = fun i => Projectivization.mk F (h i) (hn i) := by
    induction c using Camera.ind with
    | h D hr =>
      have he : matEquiv F (cameraVec D) = D := (matEquiv F).apply_symm_apply D
      have hp : (Camera.mk' D hr).point = Projectivization.mk F _ (show
          matEquiv F (cameraVec D) ≠ 0 by rw [he]; exact Camera.ne_zero_of_rank hr) :=
        (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨1, by rw [one_smul,he]⟩
      rw [hp, mem_validKernel_iff, ← hp]
      constructor
      · rintro ⟨⟨c,hc,hv⟩,hk⟩
        have eq := Camera.ext hc
        subst c
        exact ⟨hv,(kernel_iff hb hn hv).1 hk⟩
      · rintro ⟨hv,hv'⟩
        exact ⟨⟨_,rfl,hv⟩,(kernel_iff hb hn hv).2 hv'⟩
  ext p
  constructor
  · intro hp
    obtain ⟨c,rfl,_⟩ := hp.1
    exact ⟨c,(aux c).1 hp,rfl⟩
  · rintro ⟨c,hc,rfl⟩
    exact (aux c).2 hc

private theorem infinite_open [Infinite F] {U : Set (Unit → F)}
    (ho : IsOpen[zariski F Unit] U) (hz : 0 ∈ U) : U.Infinite := by
  intro hf
  obtain ⟨S,he⟩ := isOpen_zariski_iff.1 ho
  obtain ⟨p,hp,hne⟩ := show ∃ p ∈ S, MvPolynomial.eval (0 : Unit → F) p ≠ 0 by
    rw [he] at hz; exact hz
  have eq : p = 0 := MvPolynomial.funext_set (fun _ : Unit => (Function.eval () '' U)ᶜ)
    (fun _ => (hf.image _).infinite_compl) fun z h => by
      rw [map_zero]
      by_contra hn
      exact h () trivial ⟨z,he.symm ▸ (show z ∈ {x | ∃ f ∈ S, MvPolynomial.eval x f ≠ 0}
        from ⟨p,hp,hn⟩),rfl⟩
  exact hne (by rw [eq,map_zero])

variable {M : Mat12 F} {v : Vec12 F}

theorem kernel_span [Infinite F] (hf : (validKernel w M).Finite)
    (hv : matEquiv F v ≠ 0) (hp : Projectivization.mk F _ hv ∈ validKernel w M)
    {b : Vec12 F} (hk : M *ᵥ b = 0) : ∃ a : F, a • v = b := by
  by_contra! h
  have nv : v ≠ 0 := fun e => hv (by rw [e,map_zero])
  have lin (s t : F) (he : s • b = t • v) : s = 0 ∧ t = 0 := by
    by_cases hs : s = 0
    · exact ⟨hs,(smul_eq_zero.mp (he.symm.trans (by rw [hs,zero_smul]))).resolve_right nv⟩
    exact (h (s⁻¹ * t) (by rw [mul_smul,← he,inv_smul_smul₀ hs])).elim
  let f (z : Unit → F) := v + z () • b
  have fnz (z) : matEquiv F (f z) ≠ 0 := by
    intro he
    have hz : v + z () • b = 0 := (matEquiv F).injective (he.trans (map_zero _).symm)
    exact one_ne_zero (neg_eq_zero.mp (lin (z ()) (-1) (by
      rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left (by rwa [add_comm]))).2)
  let P (z : Unit → F) := Projectivization.mk F _ (fnz z)
  let q (i : Fin 12) := MvPolynomial.C (v i) + MvPolynomial.X () * MvPolynomial.C (b i)
  have eq (z : Unit → F) : MvPolynomial.eval z ∘ q = f z := by
    funext i; simp [q,f]
  have reg : (matAtlas F).IsRegular (fun z : (Set.univ : Set (Unit → F)) => P z.val) := by
    refine (projAtlas_isRegular (matEquiv F) q (D := Set.univ)
      (fun z => by rw [eq]; exact fnz _)).congr fun z => ?_
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨1,by rw [one_smul,eq]⟩
  have ho : IsOpen[zariski F Unit] (P ⁻¹' validCameras w) := by
    have hopen := reg.isOpen_preimage (@isOpen_univ _ (zariski F Unit)) (isOpen_validCameras w)
    convert hopen using 1
    ext z; simp
  have hz : (0 : Unit → F) ∈ P ⁻¹' validCameras w := by
    have ep : P 0 = Projectivization.mk F _ hv :=
      (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨1,by simp [f]⟩
    change P 0 ∈ validCameras w
    rw [ep]; exact hp.1
  apply infinite_open ho hz
  refine Set.Finite.of_injOn (f := P) ?_ ?_ hf
  · intro z hz'
    exact (mem_validKernel_iff (fnz z)).2 ⟨hz',by
      rw [show f z = v + z () • b from rfl, mulVec_add,
        mulVec_smul,hk,(mem_validKernel_iff hv).1 hp |>.2,smul_zero,add_zero]⟩
  intro z _ y _ he
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 he
  rw [← map_smul] at ha
  have e : a • (v + y () • b) = v + z () • b := (matEquiv F).injective ha
  have hh := lin (z () - a * y ()) (a - 1) (by
    rw [sub_smul, mul_smul, sub_smul, one_smul]
    rw [smul_add] at e
    rw [sub_eq_sub_iff_add_eq_add]; simpa [add_comm] using e.symm)
  have ea := sub_eq_zero.mp hh.2
  funext u
  cases u
  simpa [ea] using sub_eq_zero.mp hh.1

theorem rank_eleven_of_finite_valid_kernel [Infinite F]
    (hf : (validKernel w M).Finite) (hn : (validKernel w M).Nonempty) :
    M.rank = 11 ∧ ∃! p, p ∈ validKernel w M := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨v,hv,rfl,hk⟩ := hp.2
  have nv : v ≠ 0 := fun e => hv (by rw [e,map_zero])
  have eq : LinearMap.ker M.mulVecLin = Submodule.span F {v} := by
    ext b
    rw [Submodule.mem_span_singleton]
    constructor
    · exact fun hb => kernel_span hf hv hp hb
    · rintro ⟨a,rfl⟩
      change M *ᵥ (a • v) = 0
      rw [mulVec_smul,hk,smul_zero]
  constructor
  · have e := M.mulVecLin.finrank_range_add_finrank_ker
    rw [eq,finrank_span_singleton nv,finrank_fin_fun] at e
    change finrank F (LinearMap.range M.mulVecLin) = 11
    omega
  refine ⟨_,hp,?_⟩
  intro q hq
  obtain ⟨b,hb,rfl,hk'⟩ := hq.2
  obtain ⟨a,ha⟩ := kernel_span hf hv hp hk'
  exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨a,by rw [← map_smul,ha]⟩

theorem unique_camera [Infinite F] (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    (hn : ∀ i, h i ≠ 0) (hf : (validKernel w (cameraMatrix h x)).Finite)
    (hne : (validKernel w (cameraMatrix h x)).Nonempty) :
    ∃! c, ∃ hv : Valid c w, hv.ordered = fun i => Projectivization.mk F (h i) (hn i) := by
  obtain ⟨p,hp,hu⟩ := (rank_eleven_of_finite_valid_kernel hf hne).2
  rw [validKernel_eq hb hn] at hp hu
  obtain ⟨c,hc,rfl⟩ := hp
  exact ⟨c,hc,fun d hd => Camera.ext (hu _ ⟨d,hd,rfl⟩)⟩

/-- Replacing a row by a coordinate vector computes a signed 11-minor. -/
theorem adjugate_factor [Infinite F] (hf : (validKernel w M).Finite)
    (hv : matEquiv F v ≠ 0) (hp : Projectivization.mk F _ hv ∈ validKernel w M) :
    ∃ u : Vec12 F, u ≠ 0 ∧ u ᵥ* M = 0 ∧ ∀ k j, M.adjugate k j = u j * v k := by
  have nv : v ≠ 0 := fun e => hv (by rw [e,map_zero])
  have hd : M.det = 0 :=
    exists_mulVec_eq_zero_iff.mp ⟨v,nv,((mem_validKernel_iff hv).1 hp).2⟩
  have col (j : Fin 12) : M *ᵥ (fun k => M.adjugate k j) = 0 := by
    funext k
    change (M * M.adjugate) k j = 0
    rw [mul_adjugate, hd, zero_smul]; rfl
  choose u hu using fun j => kernel_span hf hv hp (col j)
  have e (k j) : M.adjugate k j = u j * v k := (congrFun (hu j) k).symm
  obtain ⟨k,hk⟩ := Function.ne_iff.mp nv
  change v k ≠ 0 at hk
  refine ⟨u,?_,?_,e⟩
  · obtain ⟨l,hl,he⟩ := exists_mulVec_eq_zero_iff.mpr (show Mᵀ.det = 0 by rw [det_transpose,hd])
    rw [mulVec_transpose] at he
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hl
    change l j ≠ 0 at hj
    intro hz
    have hm : (M.updateRow j (Pi.single k 1)).det = 0 := by
      rw [← adjugate_apply,e,hz]; simp
    obtain ⟨b,hb,hb'⟩ := exists_mulVec_eq_zero_iff.mpr hm
    rw [updateRow_mulVec] at hb'
    have bk : b k = 0 := by simpa using congrFun hb' j
    have em : M *ᵥ b = Pi.single j ((M *ᵥ b) j) := by
      funext i
      by_cases hi : i = j
      · simp [hi]
      simpa [hi] using congrFun hb' i
    have ej : (M *ᵥ b) j = 0 := by
      have hh : l ⬝ᵥ M *ᵥ b = 0 := by rw [dotProduct_mulVec,he,zero_dotProduct]
      rw [em,dotProduct_single] at hh
      exact (mul_eq_zero.mp hh).resolve_left hj
    obtain ⟨a,rfl⟩ := kernel_span hf hv hp (show M *ᵥ b = 0 by rw [em,ej]; simp)
    have ha := (mul_eq_zero.mp (show a * v k = 0 from bk)).resolve_right hk
    exact hb (by rw [ha,zero_smul])
  · have hr : M.adjugate k = v k • u := by funext j; rw [e, mul_comm]; rfl
    have hh : M.adjugate k ᵥ* M = 0 := by
      funext j
      change (M.adjugate * M) k j = 0
      rw [adjugate_mul,hd,zero_smul]; rfl
    rw [hr,smul_vecMul] at hh
    exact (smul_eq_zero.mp hh).resolve_left hk

open Polynomial

private theorem coeff_two_rows {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) {r s : ι} (hrs : r ≠ s)
    (a b : ι → F) :
    (((M.map C).updateRow r (M.map C r + (X : F[X]) • (C ∘ a))).updateRow s
      (M.map C s + (X : F[X]) • (C ∘ b))).det.coeff 1 =
      (M.updateRow r a).det + (M.updateRow s b).det := by
  have ec (N : Matrix ι ι F) : (N.map C).det = C N.det := (C.map_det N).symm
  have ex (N : Matrix ι ι F) (i : ι) (u : ι → F) :
      ((N.map C).updateRow i (N.map C i + (X : F[X]) • (C ∘ u))).det =
      C N.det + X * C (N.updateRow i u).det := by
    rw [det_updateRow_add,updateRow_eq_self,det_updateRow_smul,← map_updateRow,ec,ec]
  rw [det_updateRow_add,det_updateRow_smul,updateRow_comm _ hrs,
    updateRow_eq_self,ex,updateRow_comm _ hrs,← map_updateRow,
    ← show (M.updateRow s b).map C r = M.map C r by
      rw [map_updateRow,updateRow_ne hrs],ex]
  simp [coeff_X_mul,coeff_C]

/-- The variable X changes only the representative in block i. -/
def blockDet (x : Frame6 F) (h : Reps6 F) (i : Fin 6) (d : Fin 3 → F) : F[X] :=
  (cameraMatrix (fun j k => C (h j k) + if j = i then X * C (d k) else 0)
    (fun j s k => C (x j s k))).det

private theorem block_rows (x : Frame6 F) (h : Reps6 F) (i : Fin 6) (d : Fin 3 → F) :
    (blockDet x h i d).coeff 1 =
      ((cameraMatrix h x).updateRow (rows (i,0))
        (cameraMatrix (fun _ => d) x (rows (i,0)))).det +
      ((cameraMatrix h x).updateRow (rows (i,1))
        (cameraMatrix (fun _ => d) x (rows (i,1)))).det := by
  rw [← coeff_two_rows _ (show rows (i,0) ≠ rows (i,1) from rows.injective.ne (by simp))]
  unfold blockDet
  apply congrArg (fun A : Mat12 F[X] => A.det.coeff 1)
  apply Matrix.ext
  intro j k
  obtain ⟨⟨l,s⟩,rfl⟩ := rows.surjective j
  by_cases hl : l = i
  · subst l
    fin_cases s <;> simp [updateRow_apply, cameraMatrix_apply, rows, add_mul, mul_assoc] <;> ac_rfl
  · simp [updateRow_apply,cameraMatrix_apply,rows,hl]

theorem block_linearCoeff {D : Matrix (Fin 3) (Fin 4) F} {u : Vec12 F}
    (he : ∀ k j, (cameraMatrix h x).adjugate k j = u j * cameraVec D k)
    (i : Fin 6) (d : Fin 3 → F) :
    (blockDet x h i d).coeff 1 = d ⬝ᵥ (D *ᵥ
      (u (rows (i,0)) • x i 0 + u (rows (i,1)) • x i 1)) := by
  have aux (s : Fin 2) :
      ((cameraMatrix h x).updateRow (rows (i,s))
        (cameraMatrix (fun _ => d) x (rows (i,s)))).det =
        u (rows (i,s)) * (d ⬝ᵥ (D *ᵥ x i s)) := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
    have eq : (cameraMatrix h x).adjugateᵀ (rows (i,s)) = u (rows (i,s)) • cameraVec D :=
      funext fun k => he k _
    rw [mulVec,eq,smul_dotProduct,dotProduct_comm]
    exact congrArg (u (rows (i,s)) * ·) (cameraMatrix_mulVec (fun _ => d) x D i s)
  rw [block_rows,aux,aux,mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]

/-- A simple zero in the full space of 18 representative entries. -/
theorem det_block_linearCoeff_ne_zero [Infinite F]
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1))
    (hn : ∀ i, h i ≠ 0) (hf : (validKernel w (cameraMatrix h x)).Finite)
    (hne : (validKernel w (cameraMatrix h x)).Nonempty) :
    (cameraMatrix h x).det = 0 ∧
      ∃ i k, (blockDet x h i (Pi.single k 1)).coeff 1 ≠ 0 := by
  obtain ⟨c,⟨hc,ho⟩,_⟩ := unique_camera hb hn hf hne
  induction c using Camera.ind with
  | h D hr =>
    have hk := (kernel_iff hb hn hc).2 ho
    have eq : matEquiv F (cameraVec D) = D := (matEquiv F).apply_symm_apply D
    have hv : matEquiv F (cameraVec D) ≠ 0 := by rw [eq]; exact Camera.ne_zero_of_rank hr
    have hp : Projectivization.mk F _ hv ∈ validKernel w (cameraMatrix h x) :=
      (mem_validKernel_iff hv).2 ⟨⟨_,(Projectivization.mk_eq_mk_iff' F _ _ _ _).2
        ⟨1,by rw [one_smul,eq]⟩,hc⟩,hk⟩
    refine ⟨exists_mulVec_eq_zero_iff.mp ⟨_,fun e => hv (by rw [e,map_zero]),hk⟩,?_⟩
    obtain ⟨u,hu,_,he⟩ := adjugate_factor hf hv hp
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
    obtain ⟨⟨i,s⟩,rfl⟩ := rows.surjective j
    have li := (visible_mk'_iff hr (hb i)).1 (hc.visible i)
    rw [imageVec,crossProduct_ne_zero_iff_linearIndependent] at li
    have nz : D *ᵥ (u (rows (i,0)) • x i 0 + u (rows (i,1)) • x i 1) ≠ 0 := by
      rw [mulVec_add,mulVec_smul,mulVec_smul]
      intro hz
      apply hj
      exact Fintype.linearIndependent_iff.mp li (fun t => u (rows (i,t)))
        (by rw [Fin.sum_univ_two]; exact hz) s
    obtain ⟨k,hk'⟩ := Function.ne_iff.mp nz
    exact ⟨i,k,by rw [block_linearCoeff he,single_dotProduct,one_mul]; exact hk'⟩

end Unlabeled.Det
