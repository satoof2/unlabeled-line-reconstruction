module

public import Unlabeled.BoundarySimple
public import Unlabeled.DegreeFilter
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Unlabeled.Degree
open Bundle Boundary BoundaryDimension DegreeFilter Projectivization Transfer
open scoped Classical Matrix LinearAlgebra.Projectivization MatrixGroups

section Counting
open BoundarySimple ResidualSystem.Restricted

/-- The Push interface, with the very same frames and local
finiteness instance as the restricted differential theorem. -/
def PushOn (u : InputVec) : Prop :=
  ∀ (J : Finset (Fin 9)) (h : J.card ≤ 2) (e : Param (2-J.card) J (xs u))
    (f : Param (2-J.card) J (ys u)) [Finite (Z u e f)],
    (∀ w, ResidualChart.SimpleAt e f (zs u) piv h w) →
    (Nat.card (Z u e f) : ℤ) = Count.bicoeff (2-J.card) (2-J.card) Count.segre

theorem coefficients_of_push {u : InputVec} (hu : Uniform u) (hp : PushOn u) :
    Coefficients (baseInput u) := by
  intro J h
  let e := param h (independent_x u hu h)
  let f := param h (independent_y u hu h)
  obtain ⟨hf,hs⟩ := restricted_finite_simple u e f h rfl hu
  let : Finite (Z u e f) := hf
  rw [← Nat.card_congr (BoundarySimple.stratumEquiv u e f)]
  exact hp J h e f hs

variable {h : Input ℂ}

theorem nonbase (hh : Result h) : NonbaseRows h := by
  intro p hp i hn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hr⟩ := hh.2.1 p hp
  rcases (hr i).1 with ⟨hx,hy,he,_⟩|hb
  · exact ⟨hx,hy,he⟩
  · exact (hn hb.1).elim

theorem count_all (hh : Result h) (hc : Coefficients h) :
    (Count.exactly hh.2.2.1.toFinset (Boundary.base h) 2).card = 36 ∧
    (Count.exactly hh.2.2.1.toFinset (Boundary.base h) 1).card = 225 ∧
    Nat.card {p // Solves h p} = 36 := by
  obtain ⟨h₂,h₁,_⟩ := counts hh.2.2.1 hc (fun p _ => hh.1.triple p)
  exact ⟨h₂,h₁,ordinary_card hh.2.2.1 hc hh.1 (nonbase hh)⟩

end Counting

variable {F : Type*} [Field F] {P B C : Camera F} {h : Input F} {p : Triple F}

/-- Coordinates of a camera triple before taking the three projective classes. -/
def Presents (N : Normal P B C) (p : Triple F) :=
  ∃ (hq : rowOf N.q ≠ 0) (hr : rowOf N.r ≠ 0)
    (ht : transferTensor N.A N.D N.q N.r ≠ 0),
    (mk F _ hq,mk F _ hr,mk F _ ht) = p

theorem realized {N : Normal P B C} {c : Bundle.Pivot} {y : ChartVars → F}
    (hn : Realizes N (leftRow c y) (rightRow c y) (sectionF c y)) :
    Presents N (mChart c y) := by
  obtain ⟨u,v,ha,hd,hq,hr⟩ := hn
  have eq : rowOf N.q = u.val • leftRow c y := by
    rw [hq]; ext; simp [rowOf]
  have er : rowOf N.r = v.val • rightRow c y := by
    rw [hr]; ext; simp [rowOf]
  have et : transferTensor N.A N.D N.q N.r = (u.val*v.val) • raw c y := by
    ext l i j
    rw [transferTensor,eq,er,ha,hd]
    change _ * _ - _ * _ = _ * ((sectionF c y l).1 i * rightRow c y j -
      leftRow c y i * (sectionF c y l).2 j)
    simp [coefficients,rowOf,BoundaryDimension.left,BoundaryDimension.right]
    ring
  have hl : leftRow c y ≠ 0 := fun e => one_ne_zero
    ((homog_same c.1 _).symm.trans (congrFun e c.1))
  have hb : rightRow c y ≠ 0 := fun e => one_ne_zero
    ((homog_same c.2.1 _).symm.trans (congrFun e c.2.1))
  have h₁ := eq.trans_ne (smul_ne_zero u.ne_zero hl)
  have h₂ := er.trans_ne (smul_ne_zero v.ne_zero hb)
  have h₃ := et.trans_ne (smul_ne_zero (mul_ne_zero u.ne_zero v.ne_zero) (raw_ne c y))
  exact ⟨h₁,h₂,h₃,Prod.ext ((mk_eq_mk_iff F _ _ h₁ hl).mpr ⟨u,eq.symm⟩)
    (Prod.ext ((mk_eq_mk_iff F _ _ h₂ hb).mpr ⟨v,er.symm⟩)
      ((mk_eq_mk_iff F _ _ h₃ (raw_ne c y)).mpr ⟨u*v,et.symm⟩))⟩

theorem graph_of_solves {N : Normal P B C} (hn : Presents N p) (hs : Solves h p)
    (i : Fin 9) : lineData h i ∈ N.graph := by
  obtain ⟨_,_,ht,rfl⟩ := hn
  obtain ⟨_,_,a,ha⟩ := hs.2 i
  obtain ⟨u,hu⟩ := exists_smul_eq_mk_rep _ ht (K := F)
  dsimp only at ha
  rw [← hu,Units.smul_def,map_smul,eval_transfer] at ha
  have he : N.value (h 0 i).rep (h 1 i).rep = (u.val⁻¹*a.val) • (h 2 i).rep := by
    rw [mul_smul,← show u.val • N.value (h 0 i).rep (h 1 i).rep = a.val • (h 2 i).rep from ha,
      inv_smul_smul₀ u.ne_zero]
  exact (N.graph_iff _).mpr ⟨he.trans_ne (smul_ne_zero
    (mul_ne_zero (inv_ne_zero u.ne_zero) a.ne_zero) (h 2 i).rep_ne_zero),_,he.symm⟩

theorem lift_track {N : Normal P B C} (hn : Presents N p) (hs : Solves h p)
    (i : Fin 9) (hc : RowConclusion h p P B C i) : lineData h i ∈ actual P B C := by
  rcases hc with ⟨_,_,_,hx,hy,hz,_⟩|hb
  · obtain ⟨L,⟨hp,hb,ep,eb⟩,_⟩ := existsUnique_line_of_distinct_centers hx.not_le hy.not_le
    have hv : Visible C L := by
      rw [visible_iff_disjoint_center,Submodule.disjoint_def]
      exact fun w hw hc => hz w hc ((imageLine_eq_iff_le_backproj hp _).mp ep hw)
    let z : Transfer.Data F 3 := fun j _ => ![h 0 i,h 1 i,imageLine C L hv] j
    have hl : z ∈ actual P B C := by
      refine ⟨L,fun j => ?_⟩
      fin_cases j
      · exact ⟨hp,ep⟩
      · exact ⟨hb,eb⟩
      · exact ⟨hv,rfl⟩
    obtain ⟨ht,he⟩ := graph_of_solves hn hs i
    have ez : imageLine C L hv = h 2 i := (N.value_image hl ht).symm.trans he
    refine ⟨L,fun j => ?_⟩
    fin_cases j
    · exact ⟨hp,ep⟩
    · exact ⟨hb,eb⟩
    · exact ⟨hv,ez⟩
  · exact ((hs.2 i).1 hb.1.1).elim

theorem reconstruct (hg : General h) (hp : AtZero h p) (hs : Solves h p) :
    ∃ (s : Nine F) (N : Normal (s.camera 0) (s.camera 1) (s.camera 2)),
      s.ordered = h ∧ Presents N p := by
  obtain ⟨c,y,rfl,n,m,a,b,_,P,B,C,N,hr,hc⟩ := hp
  have hn := realized hr
  choose w hw using fun i => lift_track hn hs i (hc i).1
  choose v he using hw
  have hv (j : Fin 3) : Valid (cams P B C j) w := by
    refine ⟨fun i => v i j,fun i l e => (hg j).1 ?_⟩
    exact (he i j).symm.trans (e.trans (he l j))
  exact ⟨⟨w,cams P B C,hv⟩,N,funext fun j => funext fun i => he i j,hn⟩

open BoundarySimple

theorem generic_count (push : ∀ u, Uniform u → PushOn u) :
    GenericOn (imageAtlas ℂ 9 (Fin 3)).topology
      {h | Result h ∧ Coefficients h ∧ Nat.card {p // Solves h p} = 36 ∧
        h ∈ orderedImage ℂ 9 (Fin 3)} Set.univ := by
  apply generic_boundary_simple.mono
  rintro h ⟨_,hh⟩
  change Result h at hh
  obtain ⟨u,rfl,hu,_⟩ := hh.2.2.2.2
  have hc := coefficients_of_push hu (push u hu)
  have hn := (count_all hh hc).2.2
  refine ⟨hh,hc,hn,?_⟩
  obtain ⟨⟨p,hp⟩⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card {p // Solves (baseInput u) p}
    by rw [hn]; decide)).1
  obtain ⟨s,_,he,_⟩ := reconstruct hh.1.1 (hh.2.1 p (ordinary_mem hp).1) hp
  exact ⟨s,he⟩

theorem dominant (push : ∀ u, Uniform u → PushOn u) :
    orderedVariety ℂ 9 (Fin 3) = Set.univ := by
  let := (imageAtlas ℂ 9 (Fin 3)).topology
  have he := (generic_count push).closure_inter_eq (isIrreducible_orderedData 9 (Fin 3))
  rw [closure_univ] at he
  apply Set.eq_univ_of_univ_subset
  rw [← he]
  exact closure_mono fun _ hx => hx.2.2.2.2

-- Convert the residual block to a world action as in TransferWorld.
private theorem smul_camera_of_dual_eq {G : GL (Fin 4) F} {c c' : Camera F}
    {M : Matrix (Fin 4) (Fin 4) F} (hG : (G⁻¹).val = Mᵀ)
    {a : F} (ha : a ≠ 0)
    (hdual : ∀ x : V3 F, a • (M *ᵥ dualCam c x) = dualCam c' x) :
    (Matrix.ProjGenLinGroup.mk G : PGL(4, F)) • c = c' := by
  have hmat : a • (c.matrix * Mᵀ) = c'.matrix := by
    ext j i
    have hx := congrFun (hdual (Pi.single j 1)) i
    have hmul : (M *ᵥ dualCam c (Pi.single j 1)) i = (c.matrix * Mᵀ) j i := by
      simp [dualCam, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
    rw [Pi.smul_apply, smul_eq_mul, hmul] at hx
    simpa [Matrix.smul_apply, smul_eq_mul, dualCam] using hx
  have hc : Camera.mk' c.matrix c.rank_matrix = c := Camera.ext c.point.mk_rep
  have hc' : Camera.mk' c'.matrix c'.rank_matrix = c' := Camera.ext c'.point.mk_rep
  rw [← hc, ← hc', mk_smul_camera, Camera.smul_mk', Camera.mk'_eq_iff]
  refine ⟨(Units.mk0 a ha)⁻¹, ?_⟩
  rw [hG, ← hmat, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, inv_smul_smul₀ ha]

theorem cameras_of_presentations {p b c p' b' c' : Camera F} {t : Triple F}
    {N : Normal p b c} {N' : Normal p' b' c'}
    (hp : p.center ≠ c.center) (hb : b.center ≠ c.center)
    (hp' : p'.center ≠ c'.center) (hb' : b'.center ≠ c'.center)
    (hn : Presents N t) (hn' : Presents N' t) :
    ∃ g : PGL(4,F), g • p = p' ∧ g • b = b' ∧ g • c = c' := by
  obtain ⟨_,_,ht,rfl⟩ := hn
  obtain ⟨_,_,ht',he⟩ := hn'
  obtain ⟨k,hk⟩ := (mk_eq_mk_iff F _ _ ht' ht).mp
    (congrArg (fun x : Triple F => x.2.2) he)
  obtain ⟨a,b₀,l,hl,w,ha,hb₀,_,h1,h2,h3⟩ :=
    camera_residual N N' hp hb hp' hb' k.ne_zero hk.symm
  let Φ : V4 F ≃ₗ[F] V4 F := (N.e.trans (Transfer.block l hl w)).trans N'.e.symm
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
  have hMv : ∀ v : V4 F, M *ᵥ v = Φ v := fun v => by
    simp [M, LinearMap.toMatrix'_mulVec]
  refine ⟨Matrix.ProjGenLinGroup.mk G, ?_, ?_, ?_⟩
  · apply smul_camera_of_dual_eq hG_inv ha
    intro x
    rw [hMv]
    change a • N'.e.symm (Transfer.block l hl w (N.e (dualCam p x))) = dualCam p' x
    rw [N.first, ← map_smul, ← h1 x]
    exact (N'.inverse x).1
  · apply smul_camera_of_dual_eq hG_inv hb₀
    intro y
    rw [hMv]
    change b₀ • N'.e.symm (Transfer.block l hl w (N.e (dualCam b y))) = dualCam b' y
    rw [N.second, ← map_smul, ← h2 y]
    exact (N'.inverse y).2.1
  · apply smul_camera_of_dual_eq hG_inv (inv_ne_zero hl)
    intro z
    rw [hMv]
    change l⁻¹ • N'.e.symm (Transfer.block l hl w (N.e (dualCam c z))) = dualCam c' z
    rw [N.third, ← map_smul, ← h3 z]
    exact (N'.inverse z).2.2

private theorem dual_action (g : PGL(4,F)) :
    ∃ M : V4 F →ₗ[F] V4 F, ∀ c : Camera F, ∃ a : F, a ≠ 0 ∧
      ∀ x, dualCam (g • c) x = a • M (dualCam c x) := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk G =>
  refine ⟨(G⁻¹).valᵀ.mulVecLin,fun c => ?_⟩
  obtain ⟨a,ha,he⟩ := Camera.exists_smul_eq_matrix ((rank_mul_inv G c.matrix).trans c.rank_matrix)
  rw [← Camera.smul_mk' G c.rank_matrix,c.mk'_matrix,← mk_smul_camera] at he
  refine ⟨a,ha,fun x => ?_⟩
  simp [dualCam,← he,Matrix.transpose_mul]

theorem presentations_of_cameras {P' B' C' : Camera F} {p' : Triple F}
    {N : Normal P B C} {N' : Normal P' B' C'} (hn : Presents N p) (hn' : Presents N' p')
    (g : PGL(4,F)) (e₁ : g • P = P') (e₂ : g • B = B') (e₃ : g • C = C') :
    p' = p := by
  subst P' B' C'
  obtain ⟨M,hm⟩ := dual_action g
  obtain ⟨a,_,ea⟩ := hm P
  obtain ⟨b,_,eb⟩ := hm B
  obtain ⟨d,hd,ed⟩ := hm C
  let H := N'.e.toLinearMap.comp (M.comp N.e.symm.toLinearMap)
  have hz (z : V3 F) : H (z,0) = d⁻¹ • (z,(0:F)) := by
    conv_rhs => rw [← N'.third z,ed,map_smul,inv_smul_smul₀ hd]
    change N'.e (M (N.e.symm (z,0))) = _
    rw [(N.inverse z).2.2]
  have form (z : V3 F) (t : F) :
      H (z,t) = d⁻¹ • (z,(0:F)) + t • H (0,1) := by
    rw [← hz,← map_smul,← map_add]
    simp
  have ex (x : V3 F) : (N'.A x,N'.q x) =
      a • (d⁻¹ • (N.A x,(0:F)) + N.q x • H (0,1)) := by
    rw [← form,← N'.first x,ea,map_smul]
    simp [H,(N.inverse x).1]
  have ey (x : V3 F) : (N'.D x,N'.r x) =
      b • (d⁻¹ • (N.D x,(0:F)) + N.r x • H (0,1)) := by
    rw [← form,← N'.second x,eb,map_smul]
    simp [H,(N.inverse x).2.1]
  obtain ⟨hq,hr,ht,rfl⟩ := hn
  obtain ⟨hq',hr',ht',rfl⟩ := hn'
  refine Prod.ext ((mk_eq_mk_iff' F _ _ hq' hq).mpr ⟨a*(H (0,1)).2,?_⟩)
    (Prod.ext ((mk_eq_mk_iff' F _ _ hr' hr).mpr ⟨b*(H (0,1)).2,?_⟩)
      ((mk_eq_mk_iff' F _ _ ht' ht).mpr ⟨a*b*(H (0,1)).2*d⁻¹,?_⟩))
  · ext i
    simpa [rowOf,mul_comm,mul_assoc,mul_left_comm] using
      (congrArg Prod.snd (ex (Pi.single i 1))).symm
  · ext i
    simpa [rowOf,mul_comm,mul_assoc,mul_left_comm] using
      (congrArg Prod.snd (ey (Pi.single i 1))).symm
  · ext l i j
    have hx := Prod.mk.inj (ex (Pi.single i 1))
    have hy := Prod.mk.inj (ey (Pi.single j 1))
    simp [transferTensor,tensor,present,coefficients,rowOf,hx.1,hx.2,hy.1,hy.2]
    ring

def SameCameras (s t : Nine F) : Prop :=
  ∃ g : PGL(4,F), g • s.camera 0 = t.camera 0 ∧
    g • s.camera 1 = t.camera 1 ∧ g • s.camera 2 = t.camera 2

def CameraClasses (h : Input F) : Prop :=
  ∃ s : Fin 36 → Nine F, (∀ i, (s i).ordered = h) ∧
    ∀ t : Nine F, t.ordered = h → ∃! i, SameCameras (s i) t

theorem generic_camera_classes (push : ∀ u, Uniform u → PushOn u) :
    GenericOn (imageAtlas ℂ 9 (Fin 3)).topology
      {h | Result h ∧ Coefficients h ∧ CameraClasses h} Set.univ := by
  apply ((generic_count push).inter (isIrreducible_orderedData 9 (Fin 3)) generic_bundle).mono
  rintro h ⟨_,⟨hh,hc,hn,_⟩,hb⟩
  refine ⟨hh,hc,?_⟩
  let e : Fin 36 ≃ {p // Solves h p} :=
    (finCongr hn.symm).trans (Nat.equivFinOfCardPos (by rw [hn]; decide)).symm
  choose s N hs hp using fun i => reconstruct hh.1.1
    (hh.2.1 _ (ordinary_mem (e i).property).1) (e i).property
  refine ⟨s,hs,fun t ht => ?_⟩
  let T := normalizeTriple (t.camera 0) (t.camera 1) (t.camera 2)
  obtain ⟨ho,hq,hr,hT,hts⟩ := hb t ht T
  obtain ⟨i,hi⟩ := e.surjective ⟨_,hts⟩
  have ht' : Presents T (e i).val := by rw [hi]; exact ⟨hq,hr,hT,rfl⟩
  have hd := (hb (s i) (hs i) (N i)).1.1
  refine ⟨i,cameras_of_presentations (hd 0 2 (by decide)) (hd 1 2 (by decide))
    (ho.1 0 2 (by decide)) (ho.1 1 2 (by decide)) (hp i) ht',?_⟩
  rintro j ⟨g,h₁,h₂,h₃⟩
  exact e.injective (Subtype.ext (presentations_of_cameras (hp j) ht' g h₁ h₂ h₃).symm)

private theorem scene_eq {s t : Nine F} {N : Normal (t.camera 0) (t.camera 1) (t.camera 2)}
    (ho : Ordinary t N) (hc : s.camera = t.camera) (he : s.ordered = t.ordered) : s = t := by
  refine Scene.ext (funext fun i => ?_) hc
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

def Fiber (h : Input F) := {q : OrderedSceneClass F 9 (Fin 3) // q.ordered = h}

theorem generic_degree (push : ∀ u, Uniform u → PushOn u) :
    GenericOn (imageAtlas ℂ 9 (Fin 3)).topology
      {h | Result h ∧ Coefficients h ∧ CameraClasses h ∧ Nat.card (Fiber h) = 36} Set.univ := by
  apply ((generic_camera_classes push).inter (isIrreducible_orderedData 9 (Fin 3))
    generic_ordinary).mono
  rintro h ⟨_,⟨hh,hc,ha⟩,ho⟩
  refine ⟨hh,hc,ha,?_⟩
  obtain ⟨s,hs,hu⟩ := ha
  let f : Fin 36 → Fiber h := fun i => ⟨Quotient.mk _ (s i),hs i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have eq : (Quotient.mk _ (s i) : OrderedSceneClass ℂ 9 (Fin 3)) =
          Quotient.mk _ (s j) := congrArg Subtype.val hij
      obtain ⟨g,hg⟩ := Quotient.exact eq
      apply (hu (s i) (hs i)).unique
      · exact ⟨1,one_smul _ _,one_smul _ _,one_smul _ _⟩
      · exact ⟨g,congrArg (fun t => t.camera 0) hg,congrArg (fun t => t.camera 1) hg,
          congrArg (fun t => t.camera 2) hg⟩
    · rintro ⟨q,hq⟩
      induction q using Quotient.inductionOn with
      | _ t =>
        change t.ordered = h at hq
        obtain ⟨i,⟨g,h₀,h₁,h₂⟩,_⟩ := hu t hq
        refine ⟨i,Subtype.ext (Eq.symm (Quotient.sound ⟨g,?_⟩))⟩
        apply scene_eq (ho t hq (normalizeTriple _ _ _))
        · funext j
          fin_cases j
          · exact h₀
          · exact h₁
          · exact h₂
        · rw [Scene.ordered_smul,hs,hq]
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_fin]

end Unlabeled.Degree
