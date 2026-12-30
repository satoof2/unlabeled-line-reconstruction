module

public import Unlabeled.PrefixSix
public import Unlabeled.PrefixPositive
public import Unlabeled.DegreeCount
public import Unlabeled.DegreeReal
public import Unlabeled.Extra
public import Unlabeled.DecoderRestriction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Unlabeled.Prefix
open Bundle DegreeReal DecoderRestriction Projectivization
open scoped Classical MatrixGroups Matrix LinearAlgebra.Projectivization

variable {F : Type} [Field F] {n m : ℕ}
abbrev Prescribed (U : Set (Src F n m)) :=
  GenericOn (atlas F n m).topology U (validSet F n (Fin m))

def Pair (U V : Set (Src F n m)) :=
  ∃ s t : Scene F n (Fin m), s.toSource ∈ U ∧ t.toSource ∈ V ∧
    s.ordered = t.ordered ∧ s.world.toClass ≠ t.world.toClass

def Rigid (s : Nine F) :=
  ∀ j (d : Camera F) (u : Valid d s.world), u.observation = s.observation j → d = s.camera j

def Another (s : Nine F) :=
  ∃ t : Nine F, t.ordered = s.ordered ∧ ¬ ∃ g : PGL(4,F), g • s = t

theorem different {s t : Nine F} (hs : Rigid s) (ht : t.ordered = s.ordered)
    (hne : ¬ ∃ g : PGL(4,F), g • s = t) : s.world.toClass ≠ t.world.toClass := by
  intro hw
  obtain ⟨g,σ,hg⟩ := World.toClass_eq_iff.mp hw
  let a := (g⁻¹ • t).rename σ⁻¹
  have ha : a.world = s.world := by
    simp only [a,Scene.rename_world,Scene.smul_world,hg,inv_smul_smul]
    funext i
    simp
  have ho : t.observation = s.observation := by
    funext j
    apply Finset.ext
    intro x
    rw [Scene.observation,Scene.observation,Valid.mem_observation,Valid.mem_observation]
    change (∃ i, t.ordered j i = x) ↔ ∃ i, s.ordered j i = x
    rw [ht]
  have he : a.observation = s.observation := by
    rw [Scene.observation_rename,Scene.observation_smul,ho]
  have eq : a = s := by
    refine Scene.ext ha (funext fun j => ?_)
    have aux (w : World F 9) (d : Camera F) (u : Valid d w) (h : w = s.world)
        (e : u.observation = s.observation j) : d = s.camera j := by
      subst w
      exact hs j d u e
    exact aux _ _ (a.valid j) ha (congrFun he j)
  have et : g • s.rename σ = t := by
    rw [← eq]
    simp only [a,Scene.rename_rename,inv_mul_cancel,Scene.rename_one,smul_inv_smul]
  have e := congrArg Scene.ordered et
  rw [Scene.ordered_smul,Scene.ordered_rename,ht] at e
  have hσ : σ = 1 := by
    apply Equiv.ext; intro i
    exact (s.valid 0).ordered_injective (congrFun (congrFun e 0) i)
  rw [hσ,Scene.rename_one] at et
  exact hne ⟨g,et⟩

def Sat (U : Set (Src F 9 3)) := {x | ∃ g : PGL(4,F), g • x ∈ U}

theorem sat_invariant (U : Set (Src F 9 3)) : IsPGLInvariant (Sat U) := by
  rintro g x ⟨k,hk⟩
  exact ⟨k*g⁻¹,by rw [mul_smul,inv_smul_smul]; exact hk⟩

theorem sat_generic {U : Set (Src F 9 3)} (hu : Prescribed U) : Prescribed (Sat U) :=
  hu.mono fun x hx => ⟨1,by rw [one_smul]; exact hx.2⟩

theorem all_sat [Infinite F] (hd : orderedVariety F 9 (Fin 3) = Set.univ)
    {U : Set (Src F 9 3)} (hu : Prescribed U) :
    GenericOn (imageAtlas F 9 (Fin 3)).topology
      {h | ∀ s : Nine F, s.ordered = h → s.toSource ∈ Sat U} (orderedVariety F 9 (Fin 3)) := by
  apply genericOn_forall_lift_mem (show (0 : Fin 3) ≠ 1 by decide) (by decide) _
    (isPGLInvariant_validSet.inter (sat_invariant U)) (sat_generic hu)
  rw [orderedVariety_zdim_eq_of_eq_univ hd,Fintype.card_fin]

theorem nine_of_generic [Infinite F] (hd : orderedVariety F 9 (Fin 3) = Set.univ)
    (hg : Prescribed {x | ∀ s : Nine F, s.toSource = x → Rigid s ∧ Another s})
    {U V : Set (Src F 9 3)} (hu : Prescribed U) (hv : Prescribed V) : Pair U V := by
  have ha := ((all_sat hd hu).inter isIrreducible_orderedVariety
    (all_sat hd hv)).preimage_ordered
  obtain ⟨_,_,hh,s,es,rfl⟩ := (hg.inter isIrreducible_validSet ha).nonempty
  obtain ⟨hr,t,ht,hn⟩ := hh s rfl
  obtain ⟨g,hg⟩ := es.1 s rfl
  obtain ⟨k,hk⟩ := es.2 t ht
  refine ⟨g • s,k • t,by rwa [Scene.toSource_smul],by rwa [Scene.toSource_smul],
    by rw [Scene.ordered_smul,Scene.ordered_smul,ht],?_⟩
  have eq (u : Nine F) (l : PGL(4,F)) : u.world.toClass = (l • u).world.toClass :=
    World.toClass_eq_iff.mpr ⟨l,1,rfl⟩
  rw [← eq,← eq]
  exact different hr ht hn

private theorem another_of_class (s : Nine F) (q : Degree.Fiber s.ordered)
    (hne : q ≠ ⟨Quotient.mk _ s,rfl⟩) : Another s := by
  obtain ⟨q,hq⟩ := q
  induction q using Quotient.inductionOn with
  | _ t =>
    refine ⟨t,hq,?_⟩
    rintro ⟨g,hg⟩
    exact hne (Subtype.ext (Quotient.sound ⟨g,hg⟩))

theorem nine_complex {U V : Set (Src ℂ 9 3)} (hu : Prescribed U) (hv : Prescribed V) :
    Pair U V := by
  refine nine_of_generic DegreeCount.dominant ?_ hu hv
  apply (DegreeCount.generic_source.inter isIrreducible_validSet
    (Extra.generic_rigid (n := 9) (by decide) 3)).mono
  rintro _ ⟨_,hc,hr⟩ s rfl
  refine ⟨hr s rfl,?_⟩
  let p : Degree.Fiber s.ordered := ⟨Quotient.mk _ s,rfl⟩
  by_contra hn
  have eq (q : Degree.Fiber s.ordered) : q = p := by
    by_contra he
    exact hn (another_of_class s q he)
  have ho := Nat.card_eq_one_iff_unique.mpr
    (show Subsingleton (Degree.Fiber s.ordered) ∧ Nonempty _ from
      ⟨⟨fun x y => (eq x).trans (eq y).symm⟩,⟨p⟩⟩)
  have := (hc s rfl).fiber_card
  omega

theorem compatible {s : Nine ℝ} {t : Nine ℂ} (h : Complexifies s.toSource t.toSource) :
    complexInput s.ordered = t.ordered := by
  obtain ⟨a,x,hs,ht⟩ := h
  funext j i
  obtain ⟨hp,ep⟩ := ordered_chart (s := s) hs.symm j i
  obtain ⟨hq,eq⟩ := ordered_chart (s := t) ht.symm j i
  change line inc (s.ordered j i) = _
  rw [ep,eq,line_mk]
  exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by
    rw [one_smul]; exact (map_chartImage inc a x j i).symm⟩

private theorem rank_map {M : Matrix (Fin 3) (Fin 4) ℝ} (hr : M.rank = 3) :
    (M.map inc).rank = 3 := by
  obtain ⟨t,ht⟩ := (rank_eq_three_iff _).mp hr
  refine (rank_eq_three_iff _).mpr ⟨t,?_⟩
  change ((M.submatrix id t).map inc).det ≠ 0
  exact (inc.map_det _).symm.trans_ne ((map_ne_zero inc).mpr ht)

private theorem map_image (M : Matrix (Fin 3) (Fin 4) ℝ) (x y : Fin 4 → ℝ) :
    inc ∘ imageVec M x y = imageVec (M.map inc) (inc ∘ x) (inc ∘ y) := by
  have eq (z : Fin 4 → ℝ) : inc ∘ (M *ᵥ z) = M.map inc *ᵥ (inc ∘ z) :=
    funext fun i => inc.map_mulVec M z i
  rw [imageVec,map_cross,eq,eq]; rfl

theorem rigid_real {s : Nine ℝ} {t : Nine ℂ} (h : Complexifies s.toSource t.toSource)
    (ht : Extra.Rigid t) : Rigid s := by
  have he := compatible h
  obtain ⟨a,z,hs,hq⟩ := h
  let x (i : Fin 9) := lineU (a.1 i) fun k => z (.inl (i,k))
  let y (i : Fin 9) := lineV (a.1 i) fun k => z (.inl (i,k))
  have hw (i) : (s.world i).IsBasis (x i) (y i) := by
    rw [← show _ = s.world from congrArg Prod.fst hs]
    exact lineChart_isBasis _ _
  have hv (i) : (t.world i).IsBasis (inc ∘ x i) (inc ∘ y i) := by
    rw [← show _ = t.world from congrArg Prod.fst hq]
    unfold x y
    rw [map_lineU,map_lineV]
    exact lineChart_isBasis _ _
  intro j d
  induction d using Camera.ind with
  | h M hm =>
    intro u hu
    obtain ⟨hl,hp⟩ := (valid_mk'_iff hm hw).mp u
    have v : Valid (Camera.mk' _ (rank_map hm)) t.world := by
      apply (valid_mk'_iff _ hv).mpr
      constructor
      · intro i; rw [← map_image]; exact row_ne inc (hl i)
      · intro i k hik; rw [← map_image,← map_image,← map_cross]; exact row_ne inc (hp i k hik)
    have ho : v.observation = t.observation j := by
      obtain ⟨σ,hσ,huniq⟩ := ((s.valid j).observation_eq_iff u).mp hu
      have em (i) : v.ordered i = (t.valid j).ordered (σ i) := by
        change _ = t.ordered j (σ i)
        rw [← he]
        change _ = line inc ((s.valid j).ordered (σ i))
        rw [← hσ]
        unfold Valid.ordered
        rw [imageLine_mk _ (hv i),imageLine_mk _ (hw i),line_mk]
        exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by rw [one_smul]; exact map_image _ _ _⟩
      apply ((t.valid j).observation_eq_iff v).mpr
      exact ⟨σ,em,fun τ e => Equiv.ext fun i =>
        (t.valid j).ordered_injective ((e i).symm.trans (em i))⟩
    have eq := congrArg Camera.point (ht j _ v ho)
    have et : (t.camera j).point = mk ℂ _ (chartMat_ne_zero a (OpenBox.ofRealPi z) j) :=
      (congrFun (congrArg Prod.snd hq) j).symm
    rw [et] at eq
    obtain ⟨b,hb⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp eq
    apply Camera.ext
    have es : (s.camera j).point = mk ℝ _ (chartMat_ne_zero a z j) :=
      (congrFun (congrArg Prod.snd hs) j).symm
    rw [es]
    refine (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨b.re,Matrix.ext fun i k => ?_⟩
    have e : b • (chartMat a z j).map inc = M.map inc := by
      rw [map_chartMat]; exact hb
    simpa [inc] using congrArg Complex.re (congrArg (fun A => A i k) e)

open MvPolynomial OpenBox

private theorem reflect_chart {s : Nine ℝ} {t : Nine ℂ}
    (h : Complexifies s.toSource t.toSource) (q : Fin 3 → Fin 9 → Fin 3)
    (y : ImageVar 9 (Fin 3) → ℂ) (hy : t.ordered = (imageAtlas ℂ 9 (Fin 3)).chart q y) :
    ∃ x, ofRealPi x = y ∧ s.ordered = (imageAtlas ℝ 9 (Fin 3)).chart q x := by
  obtain ⟨a,z,hs,ht⟩ := h
  have H := (ordered_eq_chart_iff (s := t) ht.symm q y).mp hy
  let x : ImageVar 9 (Fin 3) → ℝ := fun b =>
    chartImage a z b.1 b.2.1 ((q b.1 b.2.1).succAbove b.2.2) /
      chartImage a z b.1 b.2.1 (q b.1 b.2.1)
  have e (j i k) : inc (chartImage a z j i k) = chartImage a (ofRealPi z) j i k :=
    congrFun (map_chartImage inc a z j i) k
  have hn (j i) : chartImage a z j i (q j i) ≠ 0 :=
    (map_ne_zero inc).mp ((e j i _).trans_ne (H j i).1)
  refine ⟨x,?_,(ordered_eq_chart_iff hs.symm q x).mpr fun j i =>
    ⟨hn j i,fun _ => div_mul_cancel₀ _ (hn j i)⟩⟩
  funext ⟨j,i,k⟩
  change inc (_ / _) = _
  rw [map_div₀,e,e,div_eq_iff (H j i).1]
  exact ((H j i).2 k).symm

/-- Real dominance follows by lifting a principal open in any target chart
to the complex input atlas and pulling it back to real sources. -/
theorem dominant_real : orderedVariety ℝ 9 (Fin 3) = Set.univ := by
  let A := imageAtlas ℝ 9 (Fin 3)
  let B := imageAtlas ℂ 9 (Fin 3)
  let := A.topology
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨q,x,rfl⟩ := A.cover p
  by_contra hx
  let U := (orderedVariety ℝ 9 (Fin 3))ᶜ
  have ho : IsOpen U := isClosed_orderedVariety.isOpen_compl
  obtain ⟨S,hS⟩ := isOpen_zariski_iff.mp (A.isOpen_iff.mp ho q)
  have hmem : x ∈ A.chart q ⁻¹' U := hx
  rw [hS] at hmem
  obtain ⟨P,hP,hn⟩ := hmem
  let W := {y | eval y (MvPolynomial.map Complex.ofRealHom P) ≠ 0}
  have hW : GenericOn B.topology (B.chart q '' W) Set.univ :=
    GenericOn.of_isOpen (B.isOpen_chart_image q (isOpen_ne_zero _))
      ⟨_,trivial,ofRealPi x,mt (eval_map_ofRealPi_eq_zero_iff P x).mp hn,rfl⟩
  rw [← DegreeCount.dominant] at hW
  obtain ⟨_,⟨s,rfl⟩,_,hc,_,t,ht,rfl⟩ := (real_pullback hW.preimage_ordered).nonempty
  obtain ⟨y,hy,ey⟩ := ht
  obtain ⟨w,rfl,hw⟩ := reflect_chart (s := s) (t := t) hc q y ey.symm
  have hmem' : w ∈ A.chart q ⁻¹' U := by
    rw [hS]
    exact ⟨P,hP,mt (eval_map_ofRealPi_eq_zero_iff P w).mpr hy⟩
  exact hmem' (subset_orderedVariety ⟨s,hw⟩)

theorem nine_real {U V : Set (Src ℝ 9 3)} (hu : Prescribed U) (hv : Prescribed V) :
    Pair U V := by
  refine nine_of_generic dominant_real ?_ hu hv
  apply (real_pullback (DegreeCount.generic_source.inter isIrreducible_validSet
    (Extra.generic_rigid (n := 9) (by decide) 3))).mono
  rintro _ ⟨_,_,h,⟨t,rfl⟩,hd,hr⟩ s rfl
  have hc := hd t rfl
  rw [← compatible (s := s) (t := t) h] at hc
  refine ⟨rigid_real h (hr t rfl),?_⟩
  obtain ⟨q,hq⟩ := (real_degree hc.result hc.coefficients hc.ordinary).2.2
    ⟨Quotient.mk _ s,rfl⟩
  exact another_of_class s q hq

theorem sat_open {U : Set (Src F 9 3)} (hu : @IsOpen _ (atlas F 9 3).topology U) :
    @IsOpen _ (atlas F 9 3).topology (Sat U) := by
  let := (atlas F 9 3).topology
  have eq : Sat U = ⋃ g : PGL(4,F), (g • ·) ⁻¹' U := by
    ext x; simp [Sat]
  rw [eq]
  exact isOpen_iUnion fun g => hu.preimage (continuous_smul_source g)

theorem sat_dense [Infinite F] {U : Set (Src F 9 3)} (hu : Prescribed U) :
    @closure _ (atlas F 9 3).topology (validSet F 9 (Fin 3) ∩ Sat U) =
      @closure _ (atlas F 9 3).topology (validSet F 9 (Fin 3)) :=
  (sat_generic hu).closure_inter_eq isIrreducible_validSet

/-- Number of views in the prefix of Lemma 13. -/
def k (n : ℕ) := (4*n - 15) / (2*n - 11)

theorem k_large (hn : 10 ≤ n) : k n = 2 := by
  unfold k
  apply Nat.div_eq_of_lt_le <;> omega

private theorem combine {K : Type} [RCLike K]
    (nine : ∀ {U V : Set (Src K 9 3)}, Prescribed U → Prescribed V → Pair U V)
    (hn : 6 ≤ n) (hm : m = k n)
    {U V : Set (Src K n m)} (hu : Prescribed U) (hv : Prescribed V) : Pair U V := by
  by_cases h : 10 ≤ n
  · rw [k_large h] at hm
    exact PrefixPositive.two_prefixes (Or.inr (Or.inr ⟨h,hm⟩)) hu hv
  interval_cases n
  · have : m = 9 := hm
    subst m
    exact PrefixSix.two_prefixes hu hv
  · have : m = 4 := hm
    subst m
    exact PrefixPositive.two_prefixes (Or.inl ⟨rfl,rfl⟩) hu hv
  · have : m = 3 := hm
    subst m
    exact PrefixPositive.two_prefixes (Or.inr (Or.inl ⟨rfl,rfl⟩)) hu hv
  · have : m = 3 := hm
    subst m
    exact nine hu hv

theorem complex (hn : 6 ≤ n) (hm : m = k n)
    {U V : Set (Src ℂ n m)} (hu : Prescribed U) (hv : Prescribed V) : Pair U V :=
  combine (fun hu hv => nine_complex hu hv) hn hm hu hv

theorem real (hn : 6 ≤ n) (hm : m = k n)
    {U V : Set (Src ℝ n m)} (hu : Prescribed U) (hv : Prescribed V) : Pair U V :=
  combine (fun hu hv => nine_real hu hv) hn hm hu hv

end Unlabeled.Prefix
