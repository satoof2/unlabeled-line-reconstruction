module

public import Unlabeled.Transfer
import Mathlib.Tactic.Module

@[expose] public noncomputable section
namespace Unlabeled.Transfer
open Module
open scoped Matrix LinearAlgebra.Projectivization

variable {F : Type*} [Field F]
abbrev V3 (F : Type*) := Fin 3 → F
abbrev V4 (F : Type*) := Fin 4 → F
abbrev dualCam (c : Camera F) := c.matrixᵀ.mulVecLin

theorem dualCam_injective (c : Camera F) : Function.Injective (dualCam c) := by
  intro x y h
  by_contra hn
  exact transpose_mulVec_ne_zero c.rank_matrix (sub_ne_zero.mpr hn)
    (show dualCam c (x-y) = 0 by rw [map_sub,h,sub_self])

/-- Extend the three independent columns with a vector outside their span. -/
theorem extendThird (c : Camera F) :
    ∃ e : V4 F ≃ₗ[F] V3 F × F, ∀ z, e (dualCam c z) = (z,0) := by
  have hn : rowSpace c.matrix ≠ ⊤ := by
    intro h
    have hd := finrank_rowSpace c.rank_matrix
    rw [h,finrank_top,finrank_fin_fun] at hd
    omega
  obtain ⟨w,_,hw⟩ := Set.not_subset.mp (show ¬ (Set.univ : Set (V4 F)) ⊆
      (rowSpace c.matrix : Set (V4 F)) from fun h => hn (top_unique fun x _ => h trivial))
  let f : (V3 F × F) →ₗ[F] V4 F :=
    (dualCam c).coprod (LinearMap.id.smulRight w)
  have inj : Function.Injective f := by
    intro a b h
    change dualCam c a.1 + a.2 • w = dualCam c b.1 + b.2 • w at h
    have e : a.2 = b.2 := by
      by_contra ne
      have eq : dualCam c (b.1-a.1) = (a.2-b.2) • w := by
        rw [map_sub,sub_smul]
        exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h.symm)
      apply hw
      refine ⟨(a.2-b.2)⁻¹ • (b.1-a.1),?_⟩
      change dualCam c _ = w
      rw [map_smul,eq,inv_smul_smul₀ (sub_ne_zero.mpr ne)]
    rw [e] at h
    exact Prod.ext (dualCam_injective c (add_right_cancel h)) e
  have dim : finrank F (V3 F × F) = finrank F (V4 F) := by
    rw [finrank_prod,finrank_fin_fun,finrank_self,finrank_fin_fun]
  let e := LinearEquiv.ofBijective f ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  refine ⟨e.symm,fun z => ?_⟩
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  change dualCam c z = dualCam c z + (0 : F) • w
  rw [zero_smul,add_zero]

structure Normal (p b c : Camera F) where
  e : V4 F ≃ₗ[F] V3 F × F
  A : V3 F →ₗ[F] V3 F
  D : V3 F →ₗ[F] V3 F
  q : V3 F →ₗ[F] F
  r : V3 F →ₗ[F] F
  first : ∀ x, e (dualCam p x) = (A x,q x)
  second : ∀ y, e (dualCam b y) = (D y,r y)
  third : ∀ z, e (dualCam c z) = (z,0)

def normalizeTriple (p b c : Camera F) : Normal p b c :=
  let e := (extendThird c).choose
  let f := e.toLinearMap.comp (dualCam p)
  let g := e.toLinearMap.comp (dualCam b)
  ⟨e,(LinearMap.fst F _ _).comp f,(LinearMap.fst F _ _).comp g,
    (LinearMap.snd F _ _).comp f,(LinearMap.snd F _ _).comp g,
    fun _ => rfl,fun _ => rfl,(extendThird c).choose_spec⟩

theorem wide_of_injective (A : V3 F →ₗ[F] V3 F) (q : V3 F →ₗ[F] F)
    (hi : Function.Injective (A.prod q)) : Wide A q := by
  intro w
  by_contra! hn
  let f := A.comp (LinearMap.ker q).subtype
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply hi
    exact Prod.ext h ((LinearMap.mem_ker.mp x.property).trans
      (LinearMap.mem_ker.mp y.property).symm)
  have le : LinearMap.range f ≤ Submodule.span F {w} := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨a,ha⟩ := hn x.val x.property
    exact Submodule.mem_span_singleton.mpr ⟨a,ha.symm⟩
  have h := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj hf] at h
  have hd := LinearMap.finrank_range_add_finrank_ker q
  have hr := Submodule.finrank_le (LinearMap.range q)
  rw [finrank_self] at hr
  rw [finrank_fin_fun] at hd
  by_cases hw : w = 0
  · rw [hw,Submodule.span_zero_singleton,finrank_bot] at h
    omega
  · rw [finrank_span_singleton hw] at h
    omega

variable {p b c : Camera F}

theorem row_one_of_distinct {e : V4 F ≃ₗ[F] V3 F × F}
    {A : V3 F →ₗ[F] V3 F} {q : V3 F →ₗ[F] F}
    (h : ∀ x, e (dualCam p x) = (A x,q x)) (hc : ∀ z, e (dualCam c z) = (z,0))
    (hne : p.center ≠ c.center) : ∃ x, q x = 1 := by
  by_contra! hn
  apply hne
  apply (center_eq_iff_rowSpace_eq p c).mpr
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((finrank_rowSpace p.rank_matrix).trans
    (finrank_rowSpace c.rank_matrix).symm)
  rintro _ ⟨x,rfl⟩
  have hx : q x = 0 := by
    by_contra hx
    exact hn ((q x)⁻¹ • x) (by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx])
  refine ⟨A x,e.injective ?_⟩
  change e (dualCam c _) = e (dualCam p _)
  rw [hc,h,hx]

namespace Normal
variable (N : Normal p b c)

theorem inj₁ : Function.Injective (N.A.prod N.q) := by
  intro x y h
  exact dualCam_injective p (N.e.injective (by rw [N.first,N.first]; exact h))

theorem inj₂ : Function.Injective (N.D.prod N.r) := by
  intro x y h
  exact dualCam_injective b (N.e.injective (by rw [N.second,N.second]; exact h))

abbrev value := T N.A N.D N.q N.r

theorem left_nonzero (h : b.center ≠ c.center) {x : V3 F} (hx : x ≠ 0) :
    ∃ y, N.value x y ≠ 0 := by
  by_contra! hn
  have hq := (left_slice N.A N.D N.q N.r (wide_of_injective _ _ N.inj₂) x).mp
    ⟨0,fun y => ⟨0,by rw [zero_smul]; exact hn y⟩⟩
  obtain ⟨y,hy⟩ := row_one_of_distinct N.second N.third h
  have ha : N.A x = 0 := by simpa [value,T,hq,hy] using hn y
  apply hx
  apply N.inj₁
  rw [map_zero]
  exact Prod.ext ha hq

theorem right_nonzero (h : p.center ≠ c.center) {y : V3 F} (hy : y ≠ 0) :
    ∃ x, N.value x y ≠ 0 := by
  by_contra! hn
  have hr := (right_slice N.A N.D N.q N.r (wide_of_injective _ _ N.inj₁) y).mp
    ⟨0,fun x => ⟨0,by rw [zero_smul]; exact hn x⟩⟩
  obtain ⟨x,hx⟩ := row_one_of_distinct N.first N.third h
  have hd : N.D y = 0 := by simpa [value,T,hr,hx] using hn x
  apply hy
  apply N.inj₂
  rw [map_zero]
  exact Prod.ext hd hr

theorem eliminate_world (x y : V3 F) :
    dualCam c (N.value x y) = N.r y • dualCam p x - N.q x • dualCam b y := by
  apply N.e.injective
  rw [map_sub,map_smul,map_smul,N.first,N.second,N.third]
  exact (eliminate _ _ _ _ _ _).symm
end Normal

open MvPolynomial Topology
abbrev Data (F : Type*) [Field F] (m : ℕ) := OrderedData F 1 (Fin m)
abbrev atlas (F : Type*) [Field F] (m : ℕ) := imageAtlas F 1 (Fin m)
abbrev cams (p b c : Camera F) : Fin 3 → Camera F := ![p,b,c]

def actual (p b c : Camera F) : Set (Data F 3) :=
  {h | ∃ L : Line F, ∀ j, ∃ hv : Visible (cams p b c j) L,
    imageLine _ L hv = h j 0}

def X (p b c : Camera F) := @closure _ (atlas F 3).topology (actual p b c)

theorem Normal.value_image (N : Normal p b c) {h : Data F 3} (hh : h ∈ actual p b c)
    (ht : N.value (h 0 0).rep (h 1 0).rep ≠ 0) :
    Projectivization.mk F _ ht = h 2 0 := by
  obtain ⟨L,hL⟩ := hh
  obtain ⟨hp,ep⟩ := hL 0
  obtain ⟨hb,eb⟩ := hL 1
  obtain ⟨hc,ec⟩ := hL 2
  refine Eq.trans (Eq.symm ((imageLine_eq_iff_le_backproj hc _).mpr ?_)) ec
  intro v hv
  have hp' : dualCam p (h 0 0).rep ⬝ᵥ v = 0 :=
    (imageLine_eq_iff_le_backproj hp _).mp ep hv
  have hb' : dualCam b (h 1 0).rep ⬝ᵥ v = 0 :=
    (imageLine_eq_iff_le_backproj hb _).mp eb hv
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep _ ht (K := F)
  change dualCam c (Projectivization.mk F _ ht).rep ⬝ᵥ v = 0
  rw [← ha,Units.smul_def,map_smul,N.eliminate_world,smul_dotProduct,sub_dotProduct,
    smul_dotProduct,smul_dotProduct,hp',hb',smul_zero,smul_zero,sub_zero,smul_zero]

abbrev PairGood (p b c : Camera F) : Set (Data F 2) :=
  twoViewLiftable p b ∩ twoViewLiftable p c

theorem good_open : IsOpen[(atlas F 2).topology] (PairGood p b c) := by
  let := (atlas F 2).topology
  exact (isOpen_twoViewLiftable p b).inter (isOpen_twoViewLiftable p c)

theorem good_nonempty [Infinite F] (h₁ : p.center ≠ b.center) (h₂ : p.center ≠ c.center) :
    (PairGood p b c).Nonempty := by
  let := (atlas F 2).topology
  have h := (isIrreducible_orderedData (F := F) 1 (Fin 2)).isPreirreducible
    _ _ (isOpen_twoViewLiftable p b) (isOpen_twoViewLiftable p c)
    (by simpa using twoViewLiftable_nonempty (n := 1) h₁)
    (by simpa using twoViewLiftable_nonempty (n := 1) h₂)
  simpa [PairGood] using h

theorem good_lift {y : Data F 2} (hy : y ∈ PairGood p b c) :
    ∃ z : ImageLine F, (fun j _ => ![y 0 0,y 1 0,z] j) ∈ actual p b c := by
  obtain ⟨L,⟨hp,hb,ep,eb⟩,_⟩ := existsUnique_line_of_distinct_centers
    (hy.1.2.2.1 0) (hy.1.2.2.2 0)
  have hc : Visible c L := by
    rw [visible_iff_disjoint_center,disjoint_iff]
    by_contra hn
    have hlt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hn)
    rw [finrank_bot] at hlt
    have he : L.space ⊓ c.center = c.center :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right
        (le_antisymm (Submodule.finrank_mono inf_le_right) (by rw [c.finrank_center]; omega))
    exact hy.2.2.2.1 0 (he ▸ (inf_le_left.trans ((imageLine_eq_iff_le_backproj hp _).mp ep)))
  refine ⟨imageLine c L hc,L,fun j => ?_⟩
  fin_cases j
  · exact ⟨hp,ep⟩
  · exact ⟨hb,eb⟩
  · exact ⟨hc,rfl⟩

private theorem vec_open {σ : Type*} (P : Fin 3 → MvPolynomial σ F) :
    IsOpen[zariski F σ] {x | eval x ∘ P ≠ 0} := by
  let := zariski F σ
  have : {x : σ → F | eval x ∘ P ≠ 0} = ⋃ k, {x | eval x (P k) ≠ 0} := by
    ext x; simp [funext_iff]
  rw [this]
  exact isOpen_iUnion fun k => isOpen_ne_zero _

private theorem frame_image (d : Camera F) {u v : V4 F} {L : Line F} (hl : L.IsBasis u v) :
    Visible d L ↔ imageVec d.matrix u v ≠ 0 := by
  have h := visible_mk'_iff d.rank_matrix hl
  rw [Camera.mk'_matrix] at h
  exact h

private theorem frame_eq (d : Camera F) {u v : V4 F} {L : Line F} (hl : L.IsBasis u v)
    (hv : Visible d L) :
    imageLine d L hv = Projectivization.mk F _ ((frame_image d hl).mp hv) := by
  have h : ∀ h : Visible (Camera.mk' d.matrix d.rank_matrix) L,
      imageLine _ L h = Projectivization.mk F _ ((frame_image d hl).mp hv) :=
    fun h => imageLine_mk d.rank_matrix hl h
  generalize he : Camera.mk' d.matrix d.rank_matrix = d' at h
  rw [Camera.mk'_matrix] at he
  subst d'
  exact h hv

theorem irreducible_actual [Infinite F] (hne : (actual p b c).Nonempty) :
    @IsIrreducible _ (atlas F 3).topology (actual p b c) := by
  let d := cams p b c
  let σ := Fin 4 ⊕ Fin 4
  let u (x : σ → F) := x ∘ Sum.inl
  let v (x : σ → F) := x ∘ Sum.inr
  let P (j : Fin 3) : Fin 3 → MvPolynomial σ F :=
    (((d j).matrix.map C) *ᵥ (MvPolynomial.X ∘ Sum.inl)) ⨯₃
      (((d j).matrix.map C) *ᵥ (MvPolynomial.X ∘ Sum.inr))
  have ev (x : σ → F) (j) : eval x ∘ P j = imageVec (d j).matrix (u x) (v x) := by
    unfold P imageVec
    rw [map_cross]
    have aux (f : Fin 4 → σ) :
        eval x ∘ ((d j).matrix.map C *ᵥ (MvPolynomial.X ∘ f)) =
          (d j).matrix *ᵥ (x ∘ f) := by
      funext i
      simp [Matrix.mulVec,dotProduct,Function.comp_def]
    rw [aux,aux]
  let D : Set (σ → F) := {x | ∀ j, eval x ∘ P j ≠ 0}
  have ho : IsOpen[zariski F σ] D := by
    let := zariski F σ
    unfold D
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => vec_open _
  let ψ : D → Data F 3 := fun x j _ => Projectivization.mk F _ (x.property j)
  have reg : (atlas F 3).IsRegular ψ := .pi fun j => .pi fun _ =>
    projAtlas_isRegular (D := D) (d := 2) (LinearEquiv.refl F _) (P j) fun x => x.property j
  have eq : actual p b c = Set.range ψ := by
    ext h
    constructor
    · rintro ⟨L,hL⟩
      obtain ⟨a,b',hl⟩ := L.exists_isBasis
      let x : σ → F := Sum.elim a b'
      have hx : x ∈ D := fun j => by
        rw [ev]; exact (frame_image _ hl).mp (hL j).choose
      refine ⟨⟨x,hx⟩,?_⟩
      funext j i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      obtain ⟨hv,e⟩ := hL j
      rw [← e,frame_eq _ hl]
      exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1,by rw [one_smul]; exact (ev x j).symm⟩
    · rintro ⟨x,rfl⟩
      have hn (j) : imageVec (d j).matrix (u x.val) (v x.val) ≠ 0 := ev _ j ▸ x.property j
      have hi : LinearIndependent F ![u x.val,v x.val] := by
        apply LinearIndependent.of_comp (d 0).matrix.mulVecLin
        have e : (d 0).matrix.mulVecLin ∘ ![u x.val,v x.val] =
            ![(d 0).matrix *ᵥ u x.val,(d 0).matrix *ᵥ v x.val] := by
          funext i; fin_cases i <;> rfl
        rw [e]
        exact crossProduct_ne_zero_iff_linearIndependent.mp (hn 0)
      have hl := Line.ofBasis_isBasis _ _ hi
      refine ⟨_,fun j => ⟨(frame_image _ hl).mpr (hn j),?_⟩⟩
      rw [frame_eq _ hl]
      exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1,by rw [one_smul]; exact ev x.val j⟩
  rw [eq] at hne ⊢
  obtain ⟨_,x,_⟩ := hne
  exact reg.isIrreducible_range ho ⟨x.val,x.property⟩

abbrev Idx (m : ℕ) := ImageVar 1 (Fin m)
abbrev Pivot (m : ℕ) := Fin m → Fin 1 → Fin 3
abbrev chart {m : ℕ} (a : Pivot m) := (atlas F m).chart a

def hvect {m : ℕ} (a : Pivot m) (j : Fin m) : Fin 3 → MvPolynomial (Idx m) F :=
  homog (d := 2) (a j 0) fun k => MvPolynomial.X (j,0,k)

theorem hvect_rep {m : ℕ} (a : Pivot m) (x : Idx m → F) (j : Fin m) :
    ∃ u : Fˣ, u.val • (chart a x j 0).rep = eval x ∘ hvect a j := by
  unfold hvect
  rw [map_homog]
  have e : eval x ∘ (fun k => MvPolynomial.X (j,0,k)) = fun k => x (j,0,k) := by
    funext k; simp
  rw [e]
  have hmk : Projectivization.mk F (homog (d := 2) (a j 0) (fun k => x (j,0,k))) (by
      intro h; have := congrFun h (a j 0); simp at this) = chart a x j 0 := rfl
  exact (Projectivization.mk_eq_mk_iff F _ _ _ _).mp (hmk.trans (chart a x j 0).mk_rep.symm)

variable {σ : Type*}
def linPoly (f : V3 F →ₗ[F] F) (x : Fin 3 → MvPolynomial σ F) :=
  ∑ i, x i * C (f (Pi.single i 1))

theorem ev_linPoly (f : V3 F →ₗ[F] F) (x : Fin 3 → MvPolynomial σ F) (y : σ → F) :
    eval y (linPoly f x) = f (eval y ∘ x) := by
  have e : eval y ∘ x = ∑ i, eval y (x i) • (Pi.single i 1 : V3 F) := by
    simpa [Function.comp_def] using ((Pi.basisFun F (Fin 3)).sum_repr (eval y ∘ x)).symm
  rw [e]
  simp [linPoly,smul_eq_mul]

namespace Normal
variable (N : Normal p b c)
def poly (x y : Fin 3 → MvPolynomial σ F) (k : Fin 3) :=
  linPoly N.r y * linPoly ((LinearMap.proj k).comp N.A) x -
    linPoly N.q x * linPoly ((LinearMap.proj k).comp N.D) y

theorem ev_poly (x y : Fin 3 → MvPolynomial σ F) (s : σ → F) :
    eval s ∘ N.poly x y = N.value (eval s ∘ x) (eval s ∘ y) := by
  funext k
  simp only [Function.comp_apply,poly,map_sub,map_mul,ev_linPoly]
  rfl

theorem scale (u v : F) (x y : V3 F) :
    N.value (u • x) (v • y) = (u*v) • N.value x y := by
  simp only [value,T,map_smul,smul_eq_mul,smul_sub,smul_smul]
  simp only [mul_comm,mul_left_comm,mul_assoc]

def valAt {m : ℕ} (i j : Fin m) (h : Data F m) := N.value (h i 0).rep (h j 0).rep

theorem scale_chart {m : ℕ} (i j : Fin m) (a : Pivot m) (s : Idx m → F) :
    ∃ u : Fˣ, u.val • N.valAt i j (chart a s) =
      eval s ∘ N.poly (hvect a i) (hvect a j) := by
  obtain ⟨u,hu⟩ := hvect_rep a s i
  obtain ⟨v,hv⟩ := hvect_rep a s j
  refine ⟨u*v,?_⟩
  rw [ev_poly,← hu,← hv,scale]
  rfl

theorem open_nonzero {m : ℕ} (i j : Fin m) :
    IsOpen[(atlas F m).topology] {h | N.valAt i j h ≠ 0} := by
  refine (atlas F m).isOpen_iff.mpr fun a => ?_
  convert vec_open (N.poly (hvect a i) (hvect a j)) using 1
  ext s
  obtain ⟨u,hu⟩ := N.scale_chart i j a s
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,← hu,smul_ne_zero_iff]
  exact (and_iff_right u.ne_zero).symm

def graph : Set (Data F 3) :=
  {h | ∃ ht : N.valAt 0 1 h ≠ 0, Projectivization.mk F _ ht = h 2 0}

theorem graph_iff (h : Data F 3) :
    h ∈ N.graph ↔ N.valAt 0 1 h ≠ 0 ∧ ∃ t : F, t • (h 2 0).rep = N.valAt 0 1 h := by
  have e (ht : N.valAt 0 1 h ≠ 0) :
      Projectivization.mk F _ ht = h 2 0 ↔ ∃ t : F, t • (h 2 0).rep = N.valAt 0 1 h :=
    (iff_of_eq (congrArg (Projectivization.mk F _ ht = ·) (h 2 0).mk_rep.symm)).trans (Projectivization.mk_eq_mk_iff' F _ _ _ _)
  exact ⟨fun ⟨ht,hz⟩ => ⟨ht,(e ht).mp hz⟩, fun ⟨ht,hz⟩ => ⟨ht,(e ht).mpr hz⟩⟩

def constraint : Set (Data F 3) :=
  {h | ∃ t : F, t • (h 2 0).rep = N.valAt 0 1 h}

theorem actual_constraint : actual p b c ⊆ N.constraint := by
  intro h hh
  by_cases ht : N.valAt 0 1 h = 0
  · exact ⟨0,by rw [zero_smul,ht]⟩
  exact ((N.graph_iff h).mp ⟨ht,N.value_image hh ht⟩).2

theorem closed_constraint : IsClosed[(atlas F 3).topology] N.constraint := by
  let := (atlas F 3).topology
  apply isOpen_compl_iff.mp
  refine (atlas F 3).isOpen_iff.mpr fun a => ?_
  let := zariski F (Idx 3)
  let P := N.poly (hvect a 0) (hvect a 1)
  let r := a 2 0
  let Z : Fin 3 → MvPolynomial (Idx 3) F := hvect a 2
  convert vec_open (fun k => P k - P r * Z k) using 1
  ext s
  obtain ⟨u,hu⟩ := N.scale_chart 0 1 a s
  obtain ⟨v,hv⟩ := hvect_rep a s 2
  let y := N.valAt 0 1 (chart a s)
  let z := (chart a s 2 0).rep
  have hp (k) : eval s (P k) = u.val * y k := (congrFun hu k).symm
  have hz (k) : eval s (Z k) = v.val * z k := (congrFun hv k).symm
  have hr : v.val * z r = 1 := by rw [← hz]; simp [Z,hvect,r]
  change (¬ ∃ t : F, t • z = y) ↔ ¬ _ = _
  apply not_congr
  simp only [funext_iff,Pi.smul_apply,smul_eq_mul,Function.comp_apply,map_sub,map_mul,
    hp,hz,Pi.zero_apply,sub_eq_zero]
  constructor
  · rintro ⟨t,ht⟩ k
    rw [← ht k,← ht r]
    linear_combination -u.val*t*z k*hr
  · intro h
    refine ⟨y r * v.val,fun k => ?_⟩
    apply mul_left_cancel₀ u.ne_zero
    rw [h k]
    ring

theorem X_constraint : X p b c ⊆ N.constraint := by
  let := (atlas F 3).topology
  exact closure_minimal N.actual_constraint N.closed_constraint

theorem graph_of_X {h : Data F 3} (hh : h ∈ X p b c) (ht : N.valAt 0 1 h ≠ 0) :
    h ∈ N.graph := (N.graph_iff _).mpr ⟨ht,N.X_constraint hh⟩

def pair (h : Data F 3) : Data F 2 := fun i => h i.castSucc
def base (a : Pivot 3) : Pivot 2 := fun i => a i.castSucc
def incl (i : Idx 2) : Idx 3 := (i.1.castSucc,i.2)
def proj (s : Idx 3 → F) : Idx 2 → F := s ∘ incl

theorem pair_chart (a : Pivot 3) (s : Idx 3 → F) :
    pair (chart a s) = chart (base a) (proj s) := rfl

def coordsT (a : Pivot 3) := N.poly (hvect (base a) 0) (hvect (base a) 1)
def den (a : Pivot 3) := N.coordsT a (a 2 0)
def num (a : Pivot 3) (k : Idx 3) : MvPolynomial (Idx 2) F :=
  Fin.cases (MvPolynomial.X (0,k.2) * N.den a)
    (Fin.cases (MvPolynomial.X (1,k.2) * N.den a)
      (fun _ => N.coordsT a ((a 2 0).succAbove k.2.2))) k.1

def param (a : Pivot 3) := ratPoint (N.den a) (N.num a)
def dom (a : Pivot 3) : Set (Idx 2 → F) := {s | eval s (N.den a) ≠ 0}

theorem proj_param (a : Pivot 3) {s : Idx 2 → F} (hs : s ∈ N.dom a) :
    proj (N.param a s) = s := by
  change eval s (N.den a) ≠ 0 at hs
  funext k
  obtain ⟨j,k⟩ := k
  fin_cases j
  · change eval s (MvPolynomial.X (0,k) * N.den a) / eval s (N.den a) = s (0,k)
    rw [map_mul,eval_X,mul_div_cancel_right₀ _ hs]
  · change eval s (MvPolynomial.X (1,k) * N.den a) / eval s (N.den a) = s (1,k)
    rw [map_mul,eval_X,mul_div_cancel_right₀ _ hs]

theorem chart_graph_iff (a : Pivot 3) (s : Idx 3 → F) :
    chart a s ∈ N.graph ↔ proj s ∈ N.dom a ∧ N.param a (proj s) = s := by
  let w := N.valAt 0 1 (chart a s)
  let v := eval (proj s) ∘ N.coordsT a
  obtain ⟨u,hu⟩ := N.scale_chart 0 1 (base a) (proj s)
  change u.val • w = v at hu
  have hv : v ≠ 0 ↔ w ≠ 0 := by rw [← hu,smul_ne_zero_iff]; exact and_iff_right u.ne_zero
  have eq (h : w ≠ 0) : Projectivization.mk F v (hv.mpr h) = Projectivization.mk F w h :=
    (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr ⟨u,hu⟩
  let r := a 2 0
  have test (h : w ≠ 0) :
      Projectivization.mk F w h = chart a s 2 0 ↔
        v r ≠ 0 ∧ ∀ k, s (2,0,k) * v r = v (r.succAbove k) := by
    rw [← eq h]
    exact mk_eq_projChart_iff (d := 2) (LinearEquiv.refl F _) (v := v)
      (hv.mpr h) r (fun k => s (2,0,k))
  have last (k : Fin 2) :
      N.param a (proj s) (2,0,k) = v (r.succAbove k) / v r := rfl
  constructor
  · rintro ⟨h,he⟩
    obtain ⟨hr,hk⟩ := (test h).mp he
    refine ⟨hr,?_⟩
    have hp := N.proj_param a (s := proj s) hr
    funext i
    obtain ⟨j,i,k⟩ := i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    fin_cases j
    · exact congrFun hp (0,0,k)
    · exact congrFun hp (1,0,k)
    · exact (last k).trans ((div_eq_iff hr).mpr (hk k).symm)
  · rintro ⟨hr,hp⟩
    change v r ≠ 0 at hr
    have h := hv.mp (show v ≠ 0 from fun he => hr (congrFun he r))
    refine ⟨h,(test h).mpr ⟨hr,fun k => ?_⟩⟩
    exact (eq_div_iff hr).mp ((congrFun hp (2,0,k)).symm.trans (last k))

theorem graph_chart (a : Pivot 3) :
    (chart a) ⁻¹' N.graph = N.param a '' N.dom a := by
  ext s
  rw [Set.mem_preimage,N.chart_graph_iff]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨x,hx,rfl⟩
    rw [N.proj_param a hx]
    exact ⟨hx,rfl⟩

theorem graph_good_actual {h : Data F 3} (hg : h ∈ N.graph)
    (hh : pair h ∈ PairGood p b c) : h ∈ actual p b c := by
  obtain ⟨z,hz⟩ := good_lift hh
  obtain ⟨ht,he⟩ := hg
  have e : z = h 2 0 := (N.value_image hz ht).symm.trans he
  rw [e] at hz
  convert hz using 1
  funext j i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  fin_cases j <;> rfl

variable [Infinite F]

theorem graph_subset_X (hp : p.center ≠ b.center) (hc : p.center ≠ c.center) :
    N.graph ⊆ X p b c := by
  let := (atlas F 3).topology
  let := (atlas F 2).topology
  let := zariski F (Idx 2)
  intro h hh
  obtain ⟨a,s,rfl⟩ := (atlas F 3).cover h
  obtain ⟨hd,he⟩ := (N.chart_graph_iff a s).mp hh
  apply mem_closure_iff.mpr
  intro U hU hs
  let W := {x | eval x (N.den a) ≠ 0 ∧ N.param a x ∈ chart a ⁻¹' U}
  have hw : IsOpen W := isOpen_ratPoint_preimage _ _ ((atlas F 3).isOpen_iff.mp hU a)
  have hw' := (atlas F 2).isOpen_chart_image (base a) hw
  have hn : (chart (base a) '' W).Nonempty := ⟨_,proj s,⟨hd,by rw [he]; exact hs⟩,rfl⟩
  obtain ⟨_,_,⟨x,⟨hx,hxu⟩,rfl⟩,hgood⟩ :=
    (isIrreducible_orderedData (F := F) 1 (Fin 2)).isPreirreducible _ _ hw'
      (good_open (p := p) (b := b) (c := c)) (by simpa using hn)
      (by simpa using good_nonempty hp hc)
  refine ⟨_,hxu,N.graph_good_actual ?_ ?_⟩
  · exact (show N.param a x ∈ (chart a) ⁻¹' N.graph by
      rw [N.graph_chart]; exact ⟨x,hx,rfl⟩)
  · rw [pair_chart,N.proj_param a hx]
    exact hgood

theorem actual_nonzero (hp : p.center ≠ b.center) (hc : p.center ≠ c.center)
    (hb : b.center ≠ c.center) :
    (actual p b c ∩ {h | N.valAt 0 1 h ≠ 0}).Nonempty := by
  let := (atlas F 2).topology
  let x : V3 F := Pi.single 0 1
  have hx : x ≠ 0 := by intro e; simpa [x] using congrFun e 0
  obtain ⟨y,hy⟩ := N.left_nonzero hb hx
  have hy' : y ≠ 0 := by intro e; apply hy; simp [e,value,T]
  let z : Data F 2 := fun j _ =>
    ![Projectivization.mk F x hx,Projectivization.mk F y hy'] j
  have hz : N.valAt 0 1 z ≠ 0 := by
    obtain ⟨u,hu⟩ := Projectivization.exists_smul_eq_mk_rep x hx (K := F)
    obtain ⟨v,hv⟩ := Projectivization.exists_smul_eq_mk_rep y hy' (K := F)
    change N.value (Projectivization.mk F _ hx).rep (Projectivization.mk F _ hy').rep ≠ 0
    rw [← hu,← hv,Units.smul_def,Units.smul_def,scale]
    exact smul_ne_zero (mul_ne_zero u.ne_zero v.ne_zero) hy
  obtain ⟨w,_,hw,ht⟩ := (isIrreducible_orderedData (F := F) 1 (Fin 2)).isPreirreducible
    _ _ (good_open (p := p) (b := b) (c := c)) (N.open_nonzero 0 1)
    (by simpa using good_nonempty hp hc) ⟨z,trivial,hz⟩
  obtain ⟨t,he⟩ := good_lift hw
  exact ⟨_,he,ht⟩

theorem transferGraph_eq_X (hp : p.center ≠ b.center) (hc : p.center ≠ c.center)
    (hb : b.center ≠ c.center) :
    @closure _ (atlas F 3).topology N.graph = X p b c := by
  let := (atlas F 3).topology
  have hn := N.actual_nonzero hp hc hb
  have hd := GenericOn.closure_inter_eq (irreducible_actual (hn.mono Set.inter_subset_left))
    (GenericOn.of_isOpen (N.open_nonzero 0 1) hn)
  refine Set.Subset.antisymm (closure_minimal (N.graph_subset_X hp hc) isClosed_closure) ?_
  unfold X
  rw [← hd]
  exact closure_mono fun _ h => ⟨h.2,N.value_image h.1 h.2⟩

theorem dim_chart (a : Pivot 3) (ha : (chart a ⁻¹' N.graph).Nonempty) :
    Zariski.zdim (chart a ⁻¹' N.graph) = 4 := by
  rw [N.graph_chart] at ha ⊢
  have hn := Set.image_nonempty.mp ha
  have ho : IsOpen[zariski F (Idx 2)] (N.dom a) := isOpen_ne_zero _
  have hg : Zariski.GenericIn (N.dom a) Set.univ :=
    genericOn_zariski_iff.mp (GenericOn.of_isOpen ho (by simpa using hn))
  have hd := Zariski.GenericIn.zdim_inter Zariski.isIrred_univ hg
  rw [Set.inter_univ,Zariski.zdim_univ] at hd
  let num' : Idx 2 → MvPolynomial (Idx 3) F := fun i => MvPolynomial.X (incl i)
  have hi : Zariski.zdim (N.param a '' N.dom a) = Zariski.zdim (N.dom a) := by
    apply Zariski.zdim_image_eq_of_leftInverse (num := N.num a) (den := fun _ => N.den a)
      (num' := num') (den' := fun _ => 1)
    · exact fun _ h _ => h
    · simp
    · intro x hx
      funext i
      simpa only [Zariski.ratMap,num',eval_X,map_one,div_one,proj,param,ratPoint,Function.comp_apply] using
        congrFun (N.proj_param a hx) i
  rw [hi,hd,Nat.card_eq_fintype_card]
  simp [Idx,ImageVar]

include N in
theorem irreducible_X_dim_four (hp : p.center ≠ b.center) (hc : p.center ≠ c.center)
    (hb : b.center ≠ c.center) :
    @IsIrreducible _ (atlas F 3).topology (X p b c) ∧
      ∀ a : Pivot 3, (chart a ⁻¹' X p b c).Nonempty →
        Zariski.zdim (chart a ⁻¹' X p b c) = 4 := by
  let := (atlas F 3).topology
  refine ⟨(irreducible_actual ((N.actual_nonzero hp hc hb).mono Set.inter_subset_left)).closure,
    fun a ha => ?_⟩
  rw [← N.transferGraph_eq_X hp hc hb,← (atlas F 3).zClosure_preimage_chart,
    Zariski.zdim_zClosure]
  apply N.dim_chart
  let := zariski F (Idx 3)
  rw [← N.transferGraph_eq_X hp hc hb,← (atlas F 3).closure_preimage_chart] at ha
  exact closure_nonempty_iff.mp ha

end Normal

theorem lift_cramer {h : Data F 2} (hh : h ∈ PairGood p b c) :
    ∃ (w : Equiv.Perm (Fin 4)) (s : Fin 2 × Fin 2 → F),
    let a := dualCam p (h 0 0).rep
    let d := dualCam b (h 1 0).rep
    let Δ := a (w 2) * d (w 3) - a (w 3) * d (w 2)
    Visible c (lineChart w s) ∧
    (∃ (hp : Visible p (lineChart w s)) (hb : Visible b (lineChart w s)),
      imageLine _ _ hp = h 0 0 ∧ imageLine _ _ hb = h 1 0) ∧
    Δ ≠ 0 ∧
      s (0,0) = (a (w 3) * d (w 0) - a (w 0) * d (w 3)) / Δ ∧
      s (1,0) = (a (w 0) * d (w 2) - a (w 2) * d (w 0)) / Δ ∧
      s (0,1) = (a (w 3) * d (w 1) - a (w 1) * d (w 3)) / Δ ∧
      s (1,1) = (a (w 1) * d (w 2) - a (w 2) * d (w 1)) / Δ := by
  obtain ⟨z,L,hL⟩ := good_lift hh
  obtain ⟨w,s,rfl⟩ := (lineAtlas F).cover L
  obtain ⟨hp,ep⟩ := hL 0
  obtain ⟨hb,eb⟩ := hL 1
  refine ⟨w,s,(hL 2).choose,⟨hp,hb,ep,eb⟩,?_⟩
  exact lineInPlane_cramer (transpose_mulVec_ne_zero p.rank_matrix (h 0 0).rep_ne_zero)
    (transpose_mulVec_ne_zero b.rank_matrix (h 1 0).rep_ne_zero)
    (backproj_ne_of_not_center_le (x₂ := h 1 0) (hh.1.2.2.1 0))
    ((lineChart_le_ker_iff _ w s).mp ((imageLine_eq_iff_le_backproj hp _).mp ep))
    ((lineChart_le_ker_iff _ w s).mp ((imageLine_eq_iff_le_backproj hb _).mp eb))

theorem Normal.inverse (N : Normal p b c) (x : V3 F) :
    N.e.symm (N.A x,N.q x) = dualCam p x ∧ N.e.symm (N.D x,N.r x) = dualCam b x ∧
      N.e.symm (x,0) = dualCam c x := by
  rw [← N.first,← N.second,← N.third]
  simp

abbrev camAtlas (F : Type*) [Field F] := (matAtlas F).pi (Fin 3)

private theorem fix_open {U : Set (Source F 5 (Fin 3))}
    (h : IsOpen[(sourceAtlas F 5 (Fin 3)).topology] U) (w : World F 5) :
    IsOpen[(camAtlas F).topology] {d | (w,d) ∈ U} := by
  obtain ⟨a,x,hx⟩ := ((lineAtlas F).pi (Fin 5)).cover w
  refine (camAtlas F).isOpen_iff.mpr fun r => ?_
  let φ : SourceVar 5 (Fin 3) → MvPolynomial (Fin 3 × Fin 11) F :=
    Sum.elim (fun i => C (x i)) MvPolynomial.X
  convert isOpen_ratPoint_preimage 1 φ ((sourceAtlas F 5 (Fin 3)).isOpen_iff.mp h (a,r)) using 1
  ext y
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,map_one,ne_eq,one_ne_zero,not_false_eq_true,true_and]
  have e : ratPoint 1 φ y = Sum.elim x y := by
    funext i
    cases i <;> simp [ratPoint,φ]
  rw [e,← hx]
  rfl

theorem genericTriple [Infinite F] :
    ∃ U, IsOpen[(camAtlas F).topology] U ∧ U.Nonempty ∧
      ∀ d ∈ U, ∃ k : Fin 3 → Camera F, (∀ j, (k j).point = d j) ∧
        Function.Injective (fun j => (k j).center) := by
  obtain ⟨O,ho,⟨⟨w,d⟩,hd⟩,hv,hall⟩ :=
    (genericOn_distinct_centers_all_pairs (F := F) (ι := Fin 3) (n := 5)
      (by decide)).exists_open_preimage_ordered
  refine ⟨_,fix_open ho w,⟨d,hd⟩,fun d' hd' => ?_⟩
  obtain ⟨s,hs⟩ := hv hd'
  refine ⟨s.camera,fun j => congrFun (congrArg Prod.snd hs) j,?_⟩
  intro i j e
  by_contra ne
  exact hall s (hs.symm ▸ hd') i j ne 1
    (homographyRelated_of_center_eq (s.valid i) (s.valid j) e)

def reorder (τ : Equiv.Perm (Fin 3)) (h : Data F 3) : Data F 3 := h ∘ τ

theorem continuous_reorder (τ : Equiv.Perm (Fin 3)) :
    @Continuous _ _ (atlas F 3).topology (atlas F 3).topology (reorder τ) := by
  let := (atlas F 3).topology
  refine continuous_def.mpr fun U hu => (atlas F 3).isOpen_iff.mpr fun a => ?_
  let f : Idx 3 → Idx 3 := fun k => (τ k.1,k.2)
  let φ : Idx 3 → MvPolynomial (Idx 3) F := fun k => MvPolynomial.X (f k)
  convert isOpen_ratPoint_preimage 1 φ ((atlas F 3).isOpen_iff.mp hu (a ∘ τ)) using 1
  ext s
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,map_one,ne_eq,one_ne_zero,not_false_eq_true,true_and]
  have e : ratPoint 1 φ s = s ∘ f := by funext k; simp [ratPoint,φ]
  rw [e]
  rfl

abbrev variety (d : Fin 3 → Camera F) := X (d 0) (d 1) (d 2)

theorem reorder_mem {d : Fin 3 → Camera F} {h : Data F 3} (τ : Equiv.Perm (Fin 3))
    (hh : h ∈ variety d) : reorder τ h ∈ variety (d ∘ τ) := by
  let := (atlas F 3).topology
  have eq (k : Fin 3 → Camera F) : cams (k 0) (k 1) (k 2) = k := by
    funext i; fin_cases i <;> rfl
  have sub : actual (d 0) (d 1) (d 2) ⊆ reorder τ ⁻¹' variety (d ∘ τ) := by
    rintro x ⟨L,hL⟩
    apply subset_closure
    refine ⟨L,?_⟩
    rw [eq d] at hL
    change ∀ j, ∃ hv : Visible (cams ((d ∘ τ) 0) ((d ∘ τ) 1) ((d ∘ τ) 2) j) L, _
    rw [eq]
    exact fun j => hL (τ j)
  exact closure_minimal sub (IsClosed.preimage (continuous_reorder τ)
    (show IsClosed (variety (d ∘ τ)) from isClosed_closure)) hh

theorem reorder_iff (d : Fin 3 → Camera F) (h : Data F 3) (τ : Equiv.Perm (Fin 3)) :
    reorder τ h ∈ variety (d ∘ τ) ↔ h ∈ variety d := by
  refine ⟨fun hh => ?_,reorder_mem τ⟩
  have e : (d ∘ τ) ∘ τ.symm = d := by funext i; simp
  have e' : reorder τ.symm (reorder τ h) = h := by funext i; simp [reorder]
  have ht := reorder_mem (d := d ∘ τ) τ.symm hh
  rw [e,e'] at ht
  exact ht

namespace Normal
variable (N : Normal p b c)

/-- On each output chart the inverse of projection has one common denominator.
The open locus excludes every base point, including those on the graph closure. -/
theorem chart_birational [Infinite F] (hp : p.center ≠ b.center) (hc : p.center ≠ c.center)
    (a : Pivot 3) :
    Set.BijOn proj
      {s | chart a s ∈ X p b c ∧ N.valAt 0 1 (chart a s) ≠ 0} (N.dom a) ∧
    Set.InvOn (N.param a) proj
      {s | chart a s ∈ X p b c ∧ N.valAt 0 1 (chart a s) ≠ 0} (N.dom a) := by
  have e : {s | chart a s ∈ X p b c ∧ N.valAt 0 1 (chart a s) ≠ 0} =
      chart a ⁻¹' N.graph := by
    ext s
    exact ⟨fun h => N.graph_of_X h.1 h.2,
      fun h => ⟨N.graph_subset_X hp hc h,((N.graph_iff _).mp h).1⟩⟩
  rw [e]
  have hl : Set.LeftInvOn (N.param a) proj (chart a ⁻¹' N.graph) :=
    fun x hx => ((N.chart_graph_iff a x).mp hx).2
  have hr : Set.LeftInvOn proj (N.param a) (N.dom a) := fun _ hx => N.proj_param a hx
  exact ⟨⟨fun x hx => ((N.chart_graph_iff a x).mp hx).1,hl.injOn,
    fun x hx => ⟨_,by rw [N.graph_chart]; exact ⟨x,hx,rfl⟩,hr hx⟩⟩,hl,hr⟩

theorem open_dom (a : Pivot 3) : IsOpen[zariski F (Idx 2)] (N.dom a) := isOpen_ne_zero _

theorem nonempty_dom [Infinite F] (hp : p.center ≠ b.center) (hc : p.center ≠ c.center)
    (hb : b.center ≠ c.center) : ∃ a, (N.dom a).Nonempty := by
  obtain ⟨h,hh,ht⟩ := N.actual_nonzero hp hc hb
  obtain ⟨a,x,rfl⟩ := (atlas F 3).cover h
  exact ⟨a,proj x,((N.chart_graph_iff a x).mp ⟨ht,N.value_image hh ht⟩).1⟩
end Normal

/-- The first two positions of any ordering can serve as the two retained views. -/
theorem anyPair [Infinite F] (d : Fin 3 → Camera F)
    (hd : Function.Injective (fun j => (d j).center)) (τ : Equiv.Perm (Fin 3)) :
    let N := normalizeTriple (d (τ 0)) (d (τ 1)) (d (τ 2))
    (∀ h, h ∈ variety d ↔ reorder τ h ∈ @closure _ (atlas F 3).topology N.graph) ∧
    ∃ a, (N.dom a).Nonempty ∧ IsOpen[zariski F (Idx 2)] (N.dom a) ∧
      Set.BijOn Normal.proj {s | reorder τ.symm (chart a s) ∈ variety d ∧
        N.valAt 0 1 (chart a s) ≠ 0} (N.dom a) ∧
      Set.InvOn (N.param a) Normal.proj {s | reorder τ.symm (chart a s) ∈ variety d ∧
        N.valAt 0 1 (chart a s) ≠ 0} (N.dom a) := by
  intro N
  have hp : (d (τ 0)).center ≠ (d (τ 1)).center := hd.ne (τ.injective.ne (by decide))
  have hc : (d (τ 0)).center ≠ (d (τ 2)).center := hd.ne (τ.injective.ne (by decide))
  have hb : (d (τ 1)).center ≠ (d (τ 2)).center := hd.ne (τ.injective.ne (by decide))
  obtain ⟨a,ha⟩ := N.nonempty_dom hp hc hb
  refine ⟨fun h => ?_,a,ha,N.open_dom a,?_⟩
  · rw [N.transferGraph_eq_X hp hc hb]
    exact (reorder_iff d h τ).symm
  · have e (h : Data F 3) : reorder τ.symm h ∈ variety d ↔ h ∈ variety (d ∘ τ) := by
      rw [← reorder_iff d _ τ,show reorder τ (reorder τ.symm h) = h by funext i; simp [reorder]]
    simp only [e]
    exact N.chart_birational hp hc a

end Unlabeled.Transfer
