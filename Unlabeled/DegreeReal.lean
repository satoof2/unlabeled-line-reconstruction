module

public import Unlabeled.Degree
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Unlabeled.DegreeReal
open Bundle Boundary BoundarySimple DegreeFilter Projectivization
open scoped Classical ComplexConjugate LinearAlgebra.Projectivization

variable {F K : Type*} [Field F] [Field K]

def row (σ : F →+* K) (x : Row F) : Row K := fun i => σ (x i)
def cube (σ : F →+* K) (t : Ambient F) : Ambient K := fun l i j => σ (t l i j)

theorem row_ne (σ : F →+* K) {x : Row F} (hx : x ≠ 0) : row σ x ≠ 0 := by
  intro he
  exact hx (funext fun i => σ.injective (by simpa [row] using congrFun he i))

theorem cube_ne (σ : F →+* K) {x : Ambient F} (hx : x ≠ 0) : cube σ x ≠ 0 := by
  intro he
  apply hx
  ext l i j
  exact σ.injective (by simpa [cube] using congrFun (congrFun (congrFun he l) i) j)

def line (σ : F →+* K) (x : ImageLine F) := mk K _ (row_ne σ x.rep_ne_zero)
def image (σ : F →+* K) (h : Input F) : Input K := fun j i => line σ (h j i)
def triple (σ : F →+* K) (p : Triple F) : Triple K :=
  (line σ p.1,line σ p.2.1,mk K _ (cube_ne σ p.2.2.rep_ne_zero))

theorem line_mk (σ : F →+* K) (x : Row F) (hx : x ≠ 0) :
    line σ (mk F x hx) = mk K _ (row_ne σ hx) := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep x hx (K := F)
  apply (mk_eq_mk_iff' K _ _ _ _).mpr
  exact ⟨σ a.val,by ext; simp [row,← ha,Units.smul_def]⟩

theorem cube_mk (σ : F →+* K) (x : Ambient F) (hx : x ≠ 0) :
    mk K _ (cube_ne σ (mk F x hx).rep_ne_zero) = mk K _ (cube_ne σ hx) := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep x hx (K := F)
  apply (mk_eq_mk_iff' K _ _ _ _).mpr
  exact ⟨σ a.val,by ext; simp [cube,← ha,Units.smul_def]⟩

private theorem dot (σ : F →+* K) (x y : Row F) :
    row σ x ⬝ᵥ row σ y = σ (x ⬝ᵥ y) := by simp [row,dotProduct]

private theorem ev (σ : F →+* K) (x y : Row F) (t : Ambient F) :
    evaluate (row σ x) (row σ y) (cube σ t) = row σ (evaluate x y t) := by
  ext; simp [evaluate,row,cube,dotProduct]

private theorem ev_scale (a b c : Kˣ) (x y : Row K) (t : Ambient K) :
    evaluate (a • x) (b • y) (c • t) = (a*b*c) • evaluate x y t := by
  ext
  simp [evaluate,Units.smul_def,dotProduct_smul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem map_solves (σ : F →+* K) {h : Input F} {p : Triple F} (hp : Solves h p) :
    Solves (image σ h) (triple σ p) := by
  constructor
  · apply (mem_M _ _ _).mpr
    intro l
    obtain ⟨f,hf⟩ := hp.1 l
    refine ⟨(row σ f.1,row σ f.2),?_⟩
    ext i j
    simpa [present,row,cube] using congrArg σ (congrFun (congrFun hf i) j)
  intro i
  obtain ⟨hx,hy,d,hd⟩ := hp.2 i
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep _ (row_ne σ (h 0 i).rep_ne_zero) (K := K)
  obtain ⟨b,hb⟩ := exists_smul_eq_mk_rep _ (row_ne σ (h 1 i).rep_ne_zero) (K := K)
  obtain ⟨c,hc⟩ := exists_smul_eq_mk_rep _ (row_ne σ (h 2 i).rep_ne_zero) (K := K)
  obtain ⟨u,hu⟩ := exists_smul_eq_mk_rep _ (row_ne σ p.1.rep_ne_zero) (K := K)
  obtain ⟨v,hv⟩ := exists_smul_eq_mk_rep _ (row_ne σ p.2.1.rep_ne_zero) (K := K)
  obtain ⟨w,hw⟩ := exists_smul_eq_mk_rep _ (cube_ne σ p.2.2.rep_ne_zero) (K := K)
  dsimp only [image,line,triple]
  rw [← ha,← hb,← hc,← hu,← hv,← hw,ev_scale,ev,hd]
  refine ⟨?_,?_,a*b*w*Units.map σ.toMonoidHom d*c⁻¹,?_⟩
  · simp [Units.smul_def,smul_dotProduct,dotProduct_smul,dot,hx]
  · simp [Units.smul_def,smul_dotProduct,dotProduct_smul,dot,hy]
  · rw [← mul_smul,inv_mul_cancel_right,mul_smul (a*b*w)]
    congr 1
    ext; simp [row,Units.smul_def]

abbrev cc := starRingEnd ℂ
abbrev inc := Complex.ofRealHom
abbrev complexInput := image inc

theorem conj_input (h : Input ℝ) : image cc (complexInput h) = complexInput h := by
  funext j i
  unfold image complexInput image
  unfold line
  rw [show mk ℂ _ (row_ne cc (mk ℂ _ (row_ne inc (h j i).rep_ne_zero)).rep_ne_zero) =
    _ from line_mk cc _ _]
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨1,by ext; simp [row,cc,inc]⟩

theorem conj_twice : Function.Involutive (triple cc) := by
  intro p
  unfold triple
  dsimp only
  unfold line
  rw [cube_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change line cc (mk ℂ _ _) = _
    rw [line_mk]
    exact ((mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by ext; simp [row,cc]⟩).trans p.1.mk_rep
  · change line cc (mk ℂ _ _) = _
    rw [line_mk]
    exact ((mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by ext; simp [row,cc]⟩).trans p.2.1.mk_rep
  · exact ((mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by ext; simp [cube,cc]⟩).trans p.2.2.mk_rep

abbrev OrdinaryPoints (h : Input F) := {p // Solves h p}
variable {h : Input ℝ}

def conjugation (h : Input ℝ) (p : OrdinaryPoints (complexInput h)) :
    OrdinaryPoints (complexInput h) :=
  ⟨triple cc p.val,by simpa only [conj_input] using map_solves cc p.property⟩

theorem involutive (h : Input ℝ) : Function.Involutive (conjugation h) :=
  fun p => Subtype.ext (conj_twice p.val)

abbrev Fixed (h : Input ℝ) := {p // conjugation h p = p}

theorem fixed_even (hr : Result (complexInput h)) (hc : Coefficients (complexInput h)) :
    Even (Nat.card (Fixed h)) :=
  ordinary_fixed_even hr.2.2.1 hc hr.1 (Degree.nonbase hr) _ (involutive h)

theorem fixed_finite (hr : Result (complexInput h)) : Finite (Fixed h) := by
  let : Finite (OrdinaryPoints (complexInput h)) :=
    Finite.of_injective _ (ordinaryEquiv hr.2.2.1 (Degree.nonbase hr)).injective
  infer_instance

open BoundaryDimension Transfer
variable (c : Bundle.Pivot)

private theorem left_map (σ : F →+* K) (y : ChartVars → F) :
    row σ (leftRow c y) = leftRow c (σ ∘ y) := map_homog σ _ _
private theorem right_map (σ : F →+* K) (y : ChartVars → F) :
    row σ (rightRow c y) = rightRow c (σ ∘ y) := map_homog σ _ _

theorem section_map (σ : F →+* K) (y : ChartVars → F) (l : Fin 3) :
    sectionF c (σ ∘ y) l =
      (row σ (sectionF c y l).1,row σ (sectionF c y l).2) := by
  have ht : σ ∘ fiberRow c y = fiberRow c (σ ∘ y) := map_homog σ _ _
  unfold sectionF
  rw [← ht]
  refine Prod.ext rfl (funext ?_)
  refine (Fin.forall_iff_succAbove c.2.1).2 ⟨?_,?_⟩
  · simp [row,liftFive]
  · intro k; simp [row,liftFive,flat]

theorem chart_map (σ : F →+* K) (y : ChartVars → F) :
    triple σ (mChart c y) = mChart c (σ ∘ y) := by
  have hl : leftRow c y ≠ 0 := fun e => one_ne_zero
    ((homog_same c.1 _).symm.trans (congrFun e c.1))
  have hr : rightRow c y ≠ 0 := fun e => one_ne_zero
    ((homog_same c.2.1 _).symm.trans (congrFun e c.2.1))
  have ht : cube σ (raw c y) = raw c (σ ∘ y) := by
    ext l i j
    change σ ((sectionF c y l).1 i * rightRow c y j - leftRow c y i * (sectionF c y l).2 j) =
      (sectionF c (σ ∘ y) l).1 i * rightRow c (σ ∘ y) j -
      leftRow c (σ ∘ y) i * (sectionF c (σ ∘ y) l).2 j
    rw [section_map,← left_map,← right_map]
    simp [row]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change line σ (mk F _ hl) = _
    rw [line_mk]
    exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1,by rw [one_smul,left_map]; rfl⟩
  · change line σ (mk F _ hr) = _
    rw [line_mk]
    exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1,by rw [one_smul,right_map]; rfl⟩
  · change mk K _ (cube_ne σ (mk F _ (raw_ne c y)).rep_ne_zero) = _
    rw [cube_mk,mChart_raw]
    exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1,by rw [one_smul,ht]⟩

theorem real_chart (y : ChartVars → ℂ) (he : triple cc (mChart c y) = mChart c y) :
    ∃ z : ChartVars → ℝ, inc ∘ z = y := by
  rw [chart_map] at he
  have e := mChart_injective c he
  exact ⟨fun i => (y i).re,funext fun i => Complex.conj_eq_iff_re.mp (congrFun e i)⟩

private theorem left_apply (σ : F →+* K) (y : ChartVars → F) (x : Row F) :
    left (sectionF c (σ ∘ y)) (row σ x) = row σ (left (sectionF c y) x) := by
  funext l
  change (sectionF c (σ ∘ y) l).1 ⬝ᵥ row σ x = σ ((sectionF c y l).1 ⬝ᵥ x)
  rw [section_map]; exact dot _ _ _

private theorem right_apply (σ : F →+* K) (y : ChartVars → F) (x : Row F) :
    right (sectionF c (σ ∘ y)) (row σ x) = row σ (right (sectionF c y) x) := by
  funext l
  change (sectionF c (σ ∘ y) l).2 ⬝ᵥ row σ x = σ ((sectionF c y l).2 ⬝ᵥ x)
  rw [section_map]; exact dot _ _ _

private theorem row_proportional {x y : Row ℝ} {a : ℂ}
    (he : row inc x = a • row inc y) : x = a.re • y := by
  ext i
  simpa [row,inc] using congrArg Complex.re (congrFun he i)

theorem triple_injective : Function.Injective (triple inc) := by
  rintro ⟨x,y,t⟩ ⟨x',y',t'⟩ he
  have aux {u v : ImageLine ℝ} (h : line inc u = line inc v) : u = v := by
    obtain ⟨a,ha⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp h
    exact u.mk_rep.symm.trans (((mk_eq_mk_iff' ℝ _ _ _ _).mpr
      ⟨a.re,(row_proportional ha.symm).symm⟩).trans v.mk_rep)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
  refine Prod.ext (aux h₁) (Prod.ext (aux h₂) ?_)
  obtain ⟨a,ha⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp h₃
  refine t.mk_rep.symm.trans (((mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨a.re,?_⟩).trans t'.mk_rep)
  ext l i j
  simpa [cube,inc] using congrArg Complex.re (congrFun (congrFun (congrFun ha l) i) j)

theorem reflect_solves {p : Triple ℝ} (hm : p ∈ M ℝ)
    (hp : Solves (complexInput h) (triple inc p)) : Solves h p := by
  refine ⟨hm,fun i => ?_⟩
  obtain ⟨hx,hy,d,hd⟩ := hp.2 i
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep _ (row_ne inc (h 0 i).rep_ne_zero) (K := ℂ)
  obtain ⟨b,hb⟩ := exists_smul_eq_mk_rep _ (row_ne inc (h 1 i).rep_ne_zero) (K := ℂ)
  obtain ⟨z,hz⟩ := exists_smul_eq_mk_rep _ (row_ne inc (h 2 i).rep_ne_zero) (K := ℂ)
  obtain ⟨u,hu⟩ := exists_smul_eq_mk_rep _ (row_ne inc p.1.rep_ne_zero) (K := ℂ)
  obtain ⟨v,hv⟩ := exists_smul_eq_mk_rep _ (row_ne inc p.2.1.rep_ne_zero) (K := ℂ)
  obtain ⟨w,hw⟩ := exists_smul_eq_mk_rep _ (cube_ne inc p.2.2.rep_ne_zero) (K := ℂ)
  dsimp only [complexInput,image,line,triple] at hx hy hd
  rw [← ha,← hb,← hz,← hw,ev_scale,ev] at hd
  have e := congrArg ((a*b*w)⁻¹ • ·) hd
  rw [inv_smul_smul,← mul_smul,← mul_smul] at e
  let k := (a*b*w)⁻¹*d*z
  have er := row_proportional (a := k.val) e
  have hk : k.val.re ≠ 0 := by
    intro he
    rw [he,zero_smul] at er
    rw [er] at e
    exact (smul_ne_zero k.ne_zero (row_ne inc (h 2 i).rep_ne_zero))
      (e.symm.trans (by ext; simp [row]))
  refine ⟨?_,?_,Units.mk0 _ hk,er⟩
  · rw [← hu,← ha] at hx
    simpa [Units.smul_def,smul_dotProduct,dotProduct_smul,dot] using hx
  · rw [← hv,← hb] at hy
    simpa [Units.smul_def,smul_dotProduct,dotProduct_smul,dot] using hy

theorem fixed_descends (hr : Result (complexInput h)) (p : Fixed h) :
    ∃ q : OrdinaryPoints h, triple inc q.val = p.val.val := by
  obtain ⟨c,y,hy,_⟩ := hr.2.1 _ (ordinary_mem p.val.property).1
  obtain ⟨z,hz⟩ := real_chart c y (by rw [hy]; exact congrArg Subtype.val p.property)
  have he : triple inc (mChart c z) = p.val.val := by rw [chart_map,hz,hy]
  exact ⟨⟨_,reflect_solves (mChart_mem c z) (he.symm ▸ p.val.property)⟩,he⟩

def toFixed (q : OrdinaryPoints h) : Fixed h := by
  refine ⟨⟨_,map_solves inc q.property⟩,Subtype.ext ?_⟩
  change triple cc (triple inc q.val) = triple inc q.val
  obtain ⟨c,y,he⟩ := mChart_cover _ q.property.1
  rw [← he,chart_map,chart_map]
  exact congrArg (mChart c) (funext fun i => by simp [cc,inc])

def ordinaryEquivalence (hr : Result (complexInput h)) : OrdinaryPoints h ≃ Fixed h :=
  Equiv.ofBijective toFixed ⟨fun _ _ e => Subtype.ext (triple_injective
    (congrArg (fun p : Fixed h => p.val.val) e)),fun p => by
      obtain ⟨q,hq⟩ := fixed_descends hr p
      exact ⟨q,Subtype.ext (Subtype.ext hq)⟩⟩

variable {q r : Row F} {f : Eighteen F} {P B C : Camera F}

private theorem realize_injective
    (hA : ∀ x, q ⬝ᵥ x = 0 → left f x = 0 → x = 0)
    (hD : ∀ x, r ⬝ᵥ x = 0 → right f x = 0 → x = 0) :
    ∃ (P B C : Camera F) (N : Normal P B C), Realizes N q r f := by
  let C := stdCam1 F
  obtain ⟨e,he⟩ := extendThird C
  obtain ⟨P,u,hu⟩ := camera_of_injection e ((left f).prod (dotProductBilin F F q))
    (by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro x hx
      exact hA x (congrArg Prod.snd (LinearMap.mem_ker.mp hx))
        (congrArg Prod.fst (LinearMap.mem_ker.mp hx)))
  obtain ⟨B,v,hv⟩ := camera_of_injection e ((right f).prod (dotProductBilin F F r))
    (by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro x hx
      exact hD x (congrArg Prod.snd (LinearMap.mem_ker.mp hx))
        (congrArg Prod.fst (LinearMap.mem_ker.mp hx)))
  exact ⟨P,B,C,⟨e,u.val • left f,v.val • right f,u.val • dotProductBilin F F q,
    v.val • dotProductBilin F F r,hu,hv,he⟩,u,v,rfl,rfl,rfl,rfl⟩

private theorem clear_of_avoid {N : Normal P B C} (hr : Realizes N q r f)
    {x y : ImageLine F} (hx : q ⬝ᵥ x.rep ≠ 0) (hy : r ⬝ᵥ y.rep ≠ 0)
    (hn : ¬ ∃ v, right f v = left f x.rep ∧ r ⬝ᵥ v = q ⬝ᵥ x.rep)
    (hm : ¬ ∃ v, left f v = right f y.rep ∧ q ⬝ᵥ v = r ⬝ᵥ y.rep) :
    Clear P B x ∧ Clear B P y ∧ Clear P C x ∧ Clear B C y := by
  obtain ⟨u,v,hA,hD,hq,hr⟩ := hr
  have e₁ (s) : N.e (dualCam P s) = u.val • (left f s,q ⬝ᵥ s) := by
    rw [N.first,hA,hq]; rfl
  have e₂ (s) : N.e (dualCam B s) = v.val • (right f s,r ⬝ᵥ s) := by
    rw [N.second,hD,hr]; rfl
  refine ⟨clear_of_outside ?_,clear_of_outside ?_,clear_of_outside ?_,clear_of_outside ?_⟩
  · rintro ⟨s,hs⟩
    have e := congrArg N.e hs
    rw [e₂,e₁] at e
    have he := congrArg (u.val⁻¹ • ·) e
    rw [inv_smul_smul₀ u.ne_zero,smul_smul] at he
    apply hn
    refine ⟨(u.val⁻¹*v.val) • s,?_,?_⟩
    · rw [map_smul]; exact congrArg Prod.fst he
    · rw [dotProduct_smul]; exact congrArg Prod.snd he
  · rintro ⟨s,hs⟩
    have e := congrArg N.e hs
    rw [e₁,e₂] at e
    have he := congrArg (v.val⁻¹ • ·) e
    rw [inv_smul_smul₀ v.ne_zero,smul_smul] at he
    apply hm
    refine ⟨(v.val⁻¹*u.val) • s,?_,?_⟩
    · rw [map_smul]; exact congrArg Prod.fst he
    · rw [dotProduct_smul]; exact congrArg Prod.snd he
  · rintro ⟨s,hs⟩
    have e := congrArg N.e hs
    rw [N.third,e₁] at e
    exact mul_ne_zero u.ne_zero hx (congrArg Prod.snd e.symm)
  · rintro ⟨s,hs⟩
    have e := congrArg N.e hs
    rw [N.third,e₂] at e
    exact mul_ne_zero v.ne_zero hy (congrArg Prod.snd e.symm)

variable {n m : Row ℂ} {a b : ℂ} {y : ChartVars → ℝ}

theorem realize_real (hg : AllGood c (inc ∘ y) n m a b) :
    ∃ (P B C : Camera ℝ) (N : Normal P B C),
      Realizes N (leftRow c y) (rightRow c y) (sectionF c y) := by
  apply realize_injective
  · intro x hx he
    by_contra hn
    apply row_ne inc hn
    apply hg.injA
    · rw [← left_map,dot,hx,map_zero]
    · rw [left_apply,he]; ext; simp [row]
  · intro x hx he
    by_contra hn
    apply row_ne inc hn
    apply hg.injD
    · rw [← right_map,dot,hx,map_zero]
    · rw [right_apply,he]; ext; simp [row]

private theorem unscale (x : ImageLine ℝ) :
    ∃ a : ℂˣ, a.val • (line inc x).rep = row inc x.rep := by
  obtain ⟨u,hu⟩ := exists_smul_eq_mk_rep _ (row_ne inc x.rep_ne_zero) (K := ℂ)
  exact ⟨u⁻¹,by unfold line; rw [← hu,Units.smul_def,Units.val_inv_eq_inv_val,
    inv_smul_smul₀ u.ne_zero]⟩

theorem reconstruct_real (hr : Result (complexInput h)) (p : OrdinaryPoints h) :
    ∃ (s : Nine ℝ) (N : Normal (s.camera 0) (s.camera 1) (s.camera 2)),
      s.ordered = h ∧ Degree.Presents N p.val := by
  obtain ⟨d,z,he,n,m,a,b,hg,_,_,_,_,_,hh⟩ :=
    hr.2.1 _ (ordinary_mem (map_solves inc p.property)).1
  obtain ⟨y,rfl⟩ := real_chart d z (by rw [he]; exact congrArg Subtype.val (toFixed p).property)
  have eq := triple_injective ((chart_map d inc y).trans he)
  have hs : Solves h (mChart d y) := eq.symm ▸ p.property
  obtain ⟨P,B,C,N,hn⟩ := realize_real d hg
  have hp := Degree.realized hn
  have lift (i : Fin 9) : lineData h i ∈ actual P B C := by
    apply Degree.lift_track hp hs
    obtain ⟨hx,hy,k,hk⟩ := hs.2 i
    left
    refine ⟨hx,hy,hk.trans_ne (smul_ne_zero k.ne_zero (h 2 i).rep_ne_zero),?_⟩
    obtain ⟨u,v,_,hu,hv,_⟩ := chart_scales d y
    rw [hu,smul_dotProduct] at hx
    rw [hv,smul_dotProduct] at hy
    have hx' := right_ne_zero_of_mul hx
    have hy' := right_ne_zero_of_mul hy
    obtain ⟨s,es⟩ := unscale (h 0 i)
    obtain ⟨t,et⟩ := unscale (h 1 i)
    obtain ⟨w,ew⟩ := unscale (h 2 i)
    have reg := (hh i).2.scale s t w
    dsimp only [complexInput,image] at reg
    rw [es,et,ew] at reg
    obtain ⟨hl,hr'⟩ := reg.avoid hg (by rw [← left_map,dot]; exact (map_ne_zero inc).mpr hx')
    apply clear_of_avoid hn hx' hy'
    · rintro ⟨x,ex,fx⟩
      apply hl
      exact ⟨row inc x,by rw [right_apply,left_apply,ex],
        by rw [← right_map,← left_map,dot,dot,fx]⟩
    · rintro ⟨x,ex,fx⟩
      apply hr'
      exact ⟨row inc x,by rw [left_apply,right_apply,ex],
        by rw [← right_map,← left_map,dot,dot,fx]⟩
  choose w hw using lift
  choose v e using hw
  have hv (j : Fin 3) : Valid (cams P B C j) w := by
    refine ⟨fun i => v i j,fun i l h' => (hr.1.1 j).1 ?_⟩
    exact congrArg (line inc) ((e i j).symm.trans (h'.trans (e l j)))
  exact ⟨⟨w,cams P B C,hv⟩,N,funext fun j => funext fun i => e i j,eq ▸ hp⟩

open scoped Matrix MatrixGroups

theorem rank_inc (p : Camera ℝ) : (p.matrix.map inc).rank = 3 := by
  obtain ⟨t,ht⟩ := (rank_eq_three_iff _).mp p.rank_matrix
  refine (rank_eq_three_iff _).mpr ⟨t,?_⟩
  change ((p.matrix.submatrix id t).map inc).det ≠ 0
  exact (inc.map_det _).symm.trans_ne ((map_ne_zero inc).mpr ht)

def camera (p : Camera ℝ) := Camera.mk' _ (rank_inc p)

private theorem map_vec (p : Camera ℝ) (v : V4 ℝ) :
    p.matrix.map inc *ᵥ (inc ∘ v) = row inc (p.matrix *ᵥ v) :=
  funext fun i => (inc.map_mulVec p.matrix v i).symm

theorem reflect_clear {p b : Camera ℝ} {x : ImageLine ℝ}
    (hc : Clear (camera p) (camera b) (line inc x)) : Clear p b x := by
  intro v hv he
  have hz : inc ∘ v = 0 := by
    apply hc
    · rw [camera,Camera.center_mk']
      change b.matrix.map inc *ᵥ (inc ∘ v) = 0
      rw [map_vec,show b.matrix *ᵥ v = 0 from hv]
      ext; simp [row]
    rw [mem_backproj_iff] at he ⊢
    obtain ⟨a,_,ha⟩ := Camera.exists_smul_eq_matrix (rank_inc p)
    obtain ⟨u,hu⟩ := exists_smul_eq_mk_rep _ (row_ne inc x.rep_ne_zero) (K := ℂ)
    rw [camera,← ha,Matrix.smul_mulVec,map_vec,line,← hu,Units.smul_def,
      smul_dotProduct,dotProduct_smul,dot,he,map_zero,smul_zero,smul_zero]
  exact funext fun j => inc.injective ((congrFun hz j).trans (map_zero inc).symm)

private theorem complex_line (L : Line ℝ) :
    ∃ L' : Line ℂ, ∀ (p : Camera ℝ) (hv : Visible p L),
      ∃ hv' : Visible (camera p) L', imageLine (camera p) L' hv' = line inc (imageLine p L hv) := by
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

theorem complex_scene (s : Nine ℝ) (hi : ∀ j, Function.Injective (complexInput s.ordered j)) :
    ∃ t : Nine ℂ, t.ordered = complexInput s.ordered ∧ ∀ j, t.camera j = camera (s.camera j) := by
  choose w hw using fun i => complex_line (s.world i)
  choose v e using fun j i => hw i (s.camera j) ((s.valid j).visible i)
  have hv (j) : Valid (camera (s.camera j)) w :=
    ⟨v j,fun i l he => hi j ((e j i).symm.trans (he.trans (e j l)))⟩
  exact ⟨⟨w,_,hv⟩,funext fun j => funext (e j),fun _ => rfl⟩

def AllLifts (k : Input F) := ∀ s : Nine F, s.ordered = k → ∀ t, ordinaryTest t s

theorem real_ordinary (hr : Result (complexInput h)) (hl : AllLifts (complexInput h))
    (s : Nine ℝ) (hs : s.ordered = h) (N : Normal (s.camera 0) (s.camera 1) (s.camera 2)) :
    Ordinary s N := by
  subst h
  obtain ⟨t,ht,he⟩ := complex_scene s (fun j => (hr.1.1 j).1)
  have ho (u : Test) : ordinaryTest u s := by
    have hv := hl t ht u
    unfold ordinaryTest at hv
    rw [he,he,ht] at hv
    exact reflect_clear hv
  refine ⟨?_,ho,fun i => ?_⟩
  · intro j k hjk eq
    have hx : Clear (s.camera j) (s.camera k) (s.ordered j 0) := ho (⟨(j,k),hjk⟩,0)
    exact hx.not_le (eq ▸ center_le_backproj _ _)
  have h02 : Clear (s.camera 0) (s.camera 2) (s.ordered 0 i) := ho (⟨(0,2),by decide⟩,i)
  have h12 : Clear (s.camera 1) (s.camera 2) (s.ordered 1 i) := ho (⟨(1,2),by decide⟩,i)
  have h01 : Clear (s.camera 0) (s.camera 1) (s.ordered 0 i) := ho (⟨(0,1),by decide⟩,i)
  have hy := h12.row_ne N.second N.third
  have hn := h01.value_ne N hy
  exact ⟨h02.row_ne N.first N.third,hy,hn,N.value_image (track_actual s i) hn⟩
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


open Degree

def classOf (hr : Result (complexInput h)) (p : OrdinaryPoints h) : Degree.Fiber h :=
  ⟨Quotient.mk _ (reconstruct_real hr p).choose,
    (reconstruct_real hr p).choose_spec.choose_spec.1⟩

theorem classOf_injective (hr : Result (complexInput h)) : Function.Injective (classOf hr) := by
  intro p q he
  have eq : (Quotient.mk _ (reconstruct_real hr p).choose : OrderedSceneClass ℝ 9 (Fin 3)) =
      Quotient.mk _ (reconstruct_real hr q).choose := congrArg Subtype.val he
  obtain ⟨g,hg⟩ := Quotient.exact eq
  exact Subtype.ext (presentations_of_cameras (reconstruct_real hr q).choose_spec.choose_spec.2
    (reconstruct_real hr p).choose_spec.choose_spec.2 g
    (congrArg (fun s => s.camera 0) hg) (congrArg (fun s => s.camera 1) hg)
    (congrArg (fun s => s.camera 2) hg))

theorem classOf_eq (hr : Result (complexInput h)) (hl : AllLifts (complexInput h))
    (p : OrdinaryPoints h) (t : Nine ℝ) (ht : t.ordered = h)
    {T : Normal (t.camera 0) (t.camera 1) (t.camera 2)} (hp : Presents T p.val) :
    classOf hr p = (⟨Quotient.mk _ t,ht⟩ : Degree.Fiber h) := by
  let s := (reconstruct_real hr p).choose
  let N := (reconstruct_real hr p).choose_spec.choose
  have hs : s.ordered = h := (reconstruct_real hr p).choose_spec.choose_spec.1
  have hd := (real_ordinary hr hl s hs N).1
  have ho := real_ordinary hr hl t ht T
  obtain ⟨g,h₀,h₁,h₂⟩ := cameras_of_presentations (hd 0 2 (by decide)) (hd 1 2 (by decide))
    (ho.1 0 2 (by decide)) (ho.1 1 2 (by decide))
    (reconstruct_real hr p).choose_spec.choose_spec.2 hp
  apply Subtype.ext
  change (Quotient.mk _ s : OrderedSceneClass ℝ 9 (Fin 3)) = Quotient.mk _ t
  refine Eq.symm (Quotient.sound ⟨g,?_⟩)
  apply scene_eq ho
  · funext j
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  · rw [Scene.ordered_smul,hs,ht]

theorem classOf_surjective (hr : Result (complexInput h)) (hl : AllLifts (complexInput h)) :
    Function.Surjective (classOf hr) := by
  rintro ⟨q,hq⟩
  induction q using Quotient.inductionOn with
  | _ s =>
    change s.ordered = h at hq
    let N := normalizeTriple (s.camera 0) (s.camera 1) (s.camera 2)
    obtain ⟨hu,hv,ht,hp⟩ := ordinary_solution (real_ordinary hr hl s hq N)
    rw [hq] at hp
    exact ⟨⟨_,hp⟩,classOf_eq hr hl _ s hq (T := N) ⟨hu,hv,ht,rfl⟩⟩

def fiberEquiv (hr : Result (complexInput h)) (hl : AllLifts (complexInput h)) :
    Degree.Fiber h ≃ Fixed h :=
  (Equiv.ofBijective _ ⟨classOf_injective hr,classOf_surjective hr hl⟩).symm.trans
    (ordinaryEquivalence hr)

theorem fiber_finite_even (hr : Result (complexInput h)) (hc : Coefficients (complexInput h))
    (hl : AllLifts (complexInput h)) :
    Finite (Degree.Fiber h) ∧ Even (Nat.card (Degree.Fiber h)) := by
  let : Finite (Fixed h) := fixed_finite hr
  exact ⟨Finite.of_injective _ (fiberEquiv hr hl).injective,
    by rw [Nat.card_congr (fiberEquiv hr hl)]; exact fixed_even hr hc⟩

theorem second_class (hr : Result (complexInput h)) (hc : Coefficients (complexInput h))
    (hl : AllLifts (complexInput h)) (p : Degree.Fiber h) :
    ∃ q : Degree.Fiber h, q ≠ p := by
  obtain ⟨hf,k,hk⟩ := fiber_finite_even hr hc hl
  by_contra! he
  have ho : Nat.card (Degree.Fiber h) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => (he x).trans (he y).symm⟩,⟨p⟩⟩
  omega

theorem allLifts_of_ordinary {k : Input F}
    (ho : ∀ s : Nine F, s.ordered = k → ∀ N, Ordinary s N) : AllLifts k :=
  fun s hs => (ho s hs (normalizeTriple _ _ _)).2.1

/-- The point computed from any normalization agrees with the quotient map. -/
theorem fiberEquiv_apply (hr : Result (complexInput h)) (hl : AllLifts (complexInput h))
    (p : OrdinaryPoints h) (t : Nine ℝ) (ht : t.ordered = h)
    {T : Normal (t.camera 0) (t.camera 1) (t.camera 2)} (hp : Presents T p.val) :
    fiberEquiv hr hl ⟨Quotient.mk _ t,ht⟩ = toFixed p := by
  rw [← classOf_eq hr hl p t ht hp]
  let e := Equiv.ofBijective _ ⟨classOf_injective hr,classOf_surjective hr hl⟩
  change ordinaryEquivalence hr (e.symm (e p)) = _
  rw [e.symm_apply_apply]
  rfl

theorem real_degree (hr : Result (complexInput h)) (hc : Coefficients (complexInput h))
    (ho : ∀ s : Nine ℂ, s.ordered = complexInput h → ∀ N, Ordinary s N) :
    Finite (Degree.Fiber h) ∧ Even (Nat.card (Degree.Fiber h)) ∧
      ∀ p : Degree.Fiber h, ∃ q : Degree.Fiber h, q ≠ p := by
  have hl := allLifts_of_ordinary ho
  exact ⟨(fiber_finite_even hr hc hl).1,(fiber_finite_even hr hc hl).2,second_class hr hc hl⟩

end Unlabeled.DegreeReal
