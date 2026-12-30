module

public import Unlabeled.Missing
public import Unlabeled.DegreeCount
public import Unlabeled.Ten
import Mathlib.Tactic

/-! Corollary 21. The blank is one of the ten permuted slots. -/
@[expose] public noncomputable section
namespace Unlabeled.Deletion
open PairCompletion Pairs Missing Topology Zariski MvPolynomial
open scoped Classical MatrixGroups

section Sizes
variable {F : Type} [Field F] {n : ℕ}

def Sizes (O : Finset (Occ n)) (m : ℕ) :=
  (∀ j : View, j ≠ 2 → ∀ i, (j,i) ∈ O) ∧ (O.filter (Prod.fst · = 2)).card = m

theorem Sizes.full {O : Finset (Occ n)} {m} (h : Sizes O m) (j : View) (hj : j ≠ 2) :
    (O.filter (Prod.fst · = j)).card = n := by
  let f : Fin n ↪ Occ n := ⟨fun i => (j,i),fun _ _ e => congrArg Prod.snd e⟩
  have E : O.filter (Prod.fst · = j) = Finset.univ.map f := by
    ext ⟨k,i⟩
    rw [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨_,e⟩; exact ⟨i,Finset.mem_univ _,Prod.ext e.symm rfl⟩
    · rintro ⟨l,_,he⟩; rw [← he]; exact ⟨h.1 j hj l,rfl⟩
  simp [E]

theorem Sizes.cover {O : Finset (Occ n)} {m} (h : Sizes O m) : Covered O :=
  fun i => ⟨0,h.1 _ (by decide) i⟩

theorem Sizes.deleted {O : Finset (Occ n)} {m} (h : Sizes O m) :
    deletions O n = (n : ℤ) - m := by
  have e := card_eq_sum_views Prod.fst O
  rw [Fin.sum_univ_three,h.full 0 (by decide),h.full 1 (by decide),h.2] at e
  unfold deletions
  omega

theorem one {s : S F n} (hn : 11 ≤ n) (hs : Limits s) {O : Finset (Occ n)}
    (h : Sizes O (n-1)) : FullUnique s O := by
  apply (hs O h.cover).2.mpr
  rw [h.deleted,le_min_iff]
  omega

theorem two {s : S F 12} (hs : Good s) {O : Finset (Occ 12)} (h : Sizes O 10) :
    CameraUnique s O ∧ Nat.card ↥(Completions s O) = 2 := by
  have hk : 10 ≤ excess O 12 := by rw [excess_eq_sub_deletions,h.deleted]; decide
  refine ⟨fun t Q ht => (camera_and_tracks hs.1 hk h.cover ht.1 ht.2).1,?_⟩
  have hn : tracks (TrueParts O) 1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro B hb
    obtain ⟨hp,hb⟩ := mem_tracks.mp hb
    rw [TrueParts,groupBy_parts] at hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨o,ho⟩ := Finset.card_eq_one.mp hb
    have E (j : View) (hj : j ≠ 2) : (j,i) = o := Finset.mem_singleton.mp
      (ho ▸ (show (j,i) ∈ O.filter (Prod.snd · = i) from
        Finset.mem_filter.mpr ⟨h.1 j hj i,rfl⟩))
    exact absurd (congrArg Prod.fst ((E 0 (by decide)).trans (E 1 (by decide)).symm))
      (show (0 : View) ≠ 1 by decide)
  obtain ⟨hp,hc,_⟩ := true_tracking h.cover
  have hd := hp.deletions_eq hc
  rw [h.deleted,hn,Finset.card_empty] at hd
  have ha := hp.card_parts_eq
  rw [hc,hn,Finset.card_empty] at ha
  have ht : (tracks (TrueParts O) 3).card = 10 := by unfold TrueParts; omega
  obtain ⟨X,_,_,a,b,c,_,eq⟩ := pair_formula hs.2 hs.1 h.cover hk hn
  rw [residual_size,h.full 0 (by decide),ht] at a
  rw [residual_size,h.full 1 (by decide),ht] at b
  rw [residual_size,h.2,ht] at c
  rw [eq,residual_size,residual_size,residual_size,h.full 0 (by decide),
    h.full 1 (by decide),h.2,ht,show size X 2 = 2 by omega,
    show size X 1 = 0 by omega,show size X 0 = 0 by omega]
  decide

def Small (F : Type) [Field F] (n : ℕ) :=
  GenericOn (sourceAtlas F n View).topology
    {x | ∀ s : S F n, s.toSource = x → ∀ O, Sizes O (n-1) → FullUnique s O}
    (validSet F n View)

def Double (F : Type) [Field F] :=
  GenericOn (sourceAtlas F 12 View).topology
    {x | ∀ s : S F 12, s.toSource = x → ∀ O, Sizes O 10 →
      CameraUnique s O ∧ Nat.card ↥(Completions s O) = 2} (validSet F 12 View)

theorem one_complex (hn : 11 ≤ n) : Small ℂ n :=
  (Missing.complex (n := n) (by omega)).mono fun _ h s e _ => one hn (h.2 s e)
theorem one_real (hn : 11 ≤ n) : Small ℝ n :=
  (Missing.real (n := n) (by omega)).mono fun _ h s e _ => one hn (h.2 s e)
theorem two_complex : Double ℂ :=
  (Pairs.complex (n := 12) (by decide)).mono fun _ h s e _ => two (h.2 s e)
theorem two_real : Double ℝ :=
  (Pairs.real (n := 12) (by decide)).mono fun _ h s e _ => two (h.2 s e)
end Sizes

abbrev V := View
abbrev I := Fin 10
abbrev L := ImageLine ℂ
abbrev T := S ℂ 10
abbrev N := S ℂ 9
abbrev B := ImageVar 9 V
abbrev P := ImageVar 1 (Fin 2)
abbrev D := B ⊕ P
abbrev A := ImageVar 10 V
abbrev H := Fin 2
abbrev last : I := Fin.last 9
abbrev im (n : ℕ) := imageAtlas ℂ n V
abbrev src (n : ℕ) := sourceAtlas ℂ n V
abbrev chart (n : ℕ) := (im n).chart (fun _ _ => 2)
abbrev pair := (imageAtlas ℂ 1 H).chart (fun _ _ => 2)
abbrev line := projChart (LinearEquiv.refl ℂ (V → ℂ)) (2 : V)
abbrev pre := TenIncidence.prefix9 (K := ℂ)
abbrev out (t : T) := t.ordered 2 last
abbrev cls {n : ℕ} (s : S ℂ n) := TenIncidence.cls s.camera

def read : D → A := Sum.elim
  (fun v => (v.1,v.2.1.castSucc,v.2.2))
  (fun v => (v.1.castSucc,last,v.2.2))
def blank (k : H) : A := (2,last,k)

def Fits (x : D → ℂ) (t : T) :=
  (pre t).ordered = chart 9 (x ∘ Sum.inl) ∧
  ∀ j : H, t.ordered j.castSucc last = pair (x ∘ Sum.inr) j 0

theorem fits_chart {t : T} {y : A → ℂ} (h : t.ordered = chart 10 y) :
    Fits (y ∘ read) t ∧ out t = line (y ∘ blank) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · funext j i
    change t.ordered j i.castSucc = _
    rw [h]; rfl
  · intro j; rw [h]; rfl
  · unfold out; rw [h]; rfl

theorem same_data {x : D → ℂ} {s t : T} (hs : Fits x s) (ht : Fits x t)
    (e : out s = out t) : s.ordered = t.ordered := by
  funext j i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · refine Fin.lastCases e (fun l => (hs.2 l).trans (ht.2 l).symm) j
  · exact congrFun (congrFun (hs.1.trans ht.1.symm) j) k

theorem same_cls {s t : N} : Degree.SameCameras s t ↔ cls s = cls t := by
  rw [eq_comm,cls,cls,TenIncidence.cls_eq]
  constructor
  · rintro ⟨g,h0,h1,h2⟩
    exact ⟨g,funext fun j => by fin_cases j; exact h0; exact h1; exact h2⟩
  · rintro ⟨g,h⟩
    exact ⟨g,congrFun h 0,congrFun h 1,congrFun h 2⟩

theorem camera_out {x : D → ℂ} {s t : T} (h : Good s) (hs : Fits x s) (ht : Fits x t)
    (e : cls t = cls s) : out t = out s := by
  obtain ⟨g,hg⟩ := TenIncidence.cls_eq.mp e.symm
  let u := g • t
  have ec : u.camera = s.camera := hg
  have eu : u.ordered = t.ordered := Scene.ordered_smul _ _
  have v (j) : Visible (s.camera j) (u.world last) := ec ▸ (u.valid j).visible last
  have E (j : H) : observe (s.camera j.castSucc) (u.world last) =
      obs s.camera s.world (j.castSucc,last) := by
    rw [observed,hs.2,← ht.2,← eu,← ec]
    exact observed u _ _
  have el : u.world last = s.world last :=
    h.2.unique (i := 0) (j := 1) (l := last) (by decide) v
      (fun j => (s.valid j).visible last) (E 0) rfl (E 1)
  unfold out
  rw [← eu,← observed,← observed s,obs,obs,el,ec]

theorem out_cls {x : D → ℂ} {s t : T} (h : Good s) (hs : Fits x s) (ht : Fits x t)
    (e : out s = out t) : cls s = cls t := by
  exact (TenIncidence.cls_eq.mpr (h.1 (fun _ => Function.Embedding.refl _) t
    (same_data hs ht e).symm).2).symm

abbrev C10 := SourceVar 10 V
abbrev C9 := SourceVar 9 V
abbrev pivot := Uniform.basic 10
abbrev sc := (src 10).chart pivot
abbrev sc9 := (src 9).chart (TenIncidence.ninePivot pivot)
abbrev keep := TenIncidence.keep

structure Window (U : Set (C10 → ℂ)) : Prop where
  op : IsOpen[zariski ℂ C10] U
  ne : U.Nonempty
  spec : ∀ z ∈ U, ∃ t : T, t.toSource = sc z ∧ Good t ∧ t.ordered ∈ Set.range (chart 10)

theorem window : ∃ U, Window U := by
  let := (src 10).topology
  have hn : ∃ t : T, t.ordered ∈ Set.range (chart 10) := by
    let M := imageAtlas ℂ 10 H
    let q : H → I → V := fun _ _ => 2
    let := M.topology
    obtain ⟨_,_,⟨x,rfl⟩,hx⟩ := (isIrreducible_orderedData (F := ℂ) 10 H).isPreirreducible
      _ _ (M.isOpen_range_chart q) (isOpen_twoViewLiftable (stdCam1 ℂ) (stdCam2 ℂ))
      ⟨_,trivial,0,rfl⟩ ⟨_,trivial,(twoViewLiftable_nonempty
        (stdCam1_center_ne_stdCam2 (F := ℂ))).some_mem⟩
    obtain ⟨s,hs⟩ := twoViewLiftable_subset_orderedImage _ _ hx
    exact ⟨⟨s.world,fun _ => s.camera 0,fun _ => s.valid 0⟩,
      (fun v => x (0,v.2)),funext fun _ => (congrFun hs 0).symm⟩
  obtain ⟨t,ht⟩ := hn
  have H := GenericOn.of_isOpen (isOpen_ordered_preimage
    ((im 10).isOpen_range_chart (fun _ _ => 2))) (V := validSet ℂ 10 V)
      ⟨_,⟨t,rfl⟩,t,ht,rfl⟩
  have G : Extend.General (fun s : T => Good s ∧ s.ordered ∈ Set.range (chart 10)) := by
    apply ((Pairs.complex (n := 10) le_rfl).inter isIrreducible_validSet H).mono
    rintro _ ⟨_,h,u,hu,rfl⟩ s hs
    rw [Scene.toSource_injective hs]
    exact ⟨h u rfl,hu⟩
  obtain ⟨U,ho,⟨x,_,hx⟩,hu⟩ := genericIn_iff.mp (Uniform.general_source G pivot)
  exact ⟨U,ho,⟨x,hx⟩,fun _ h => hu ⟨trivial,h⟩⟩

def Graph (U : Set (C10 → ℂ)) : Set (C10 ⊕ A → ℂ) :=
  {z | z ∘ Sum.inl ∈ U ∧ ∃ t : T, t.toSource = sc (z ∘ Sum.inl) ∧
    t.ordered = chart 10 (z ∘ Sum.inr)}

variable {U : Set (C10 → ℂ)}
theorem Window.pc (h : Window U) : IsPolyConstructible (Graph U) := by
  let q : V → I → V := fun _ _ => 2
  have e : Graph U = {z : C10 ⊕ A → ℂ | z ∘ Sum.inl ∈ U} ∩
      ⋃ t, ⋃ e, basicSet (Finset.univ.image (graphEq ℂ pivot q)) (graphUnit ℂ pivot q t e) := by
    ext z
    simp only [Graph,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iUnion,basicSet,Finset.mem_image,
      Finset.mem_univ,true_and,forall_exists_index,forall_apply_eq_imp_iff]
    apply and_congr_right
    intro _
    have E := mem_observationGraph_iff pivot q (z ∘ Sum.inl) (z ∘ Sum.inr)
    rw [Sum.elim_comp_inl_inr] at E
    rw [← E]
    exact exists_congr fun _ => ⟨fun h => Prod.ext h.1 h.2,fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩⟩
  rw [e]
  have hu := (src 10).isPolyConstructible_preimage_of_isOpen pivot ((src 10).isOpen_chart_image pivot h.op)
  rw [Set.preimage_image_eq _ ((src 10).injective pivot)] at hu
  exact (hu.preimage_comp Sum.inl).inter (IsPolyConstructible.iUnion fun _ => IsPolyConstructible.iUnion fun _ =>
      IsPolyConstructible.of_basicSet _ _)

def Eligible (U : Set (C10 → ℂ)) (s : N) :=
  ∃ z ∈ U, ∃ g : PGL(4,ℂ), (g • s : N).toSource = sc9 (z ∘ keep)

theorem Window.all (h : Window U) :
    GenericIn {x : B → ℂ | Degree.CameraClasses (chart 9 x) ∧
      ∀ s : N, s.ordered = chart 9 x → Eligible U s ∧ Distinct s.camera} Set.univ := by
  let W := Scene.toSource '' {s : N | Eligible U s}
  have hi : IsPGLInvariant W := by
    apply isPGLInvariant_image_toSource_iff.mpr
    rintro g s ⟨z,hz,k,hk⟩
    exact ⟨z,hz,k*g⁻¹,by rw [mul_smul,inv_smul_smul]; exact hk⟩
  have hu : GenericOn (src 9).topology W (validSet ℂ 9 V) := by
    have H : GenericIn U Set.univ := genericIn_iff.mpr ⟨U,h.op,by simpa using h.ne,
      Set.inter_subset_right⟩
    have inj : Function.Injective keep := by
      rintro (⟨i,k⟩|i) (⟨j,l⟩|j) <;> simp [keep,TenIncidence.keep,TenIncidence.first]
    obtain ⟨O,ho,⟨x,_,hx⟩,hs⟩ := genericIn_iff.mp (Uniform.project H keep inj)
    have sub (y) (hy : y ∈ O) : sc9 y ∈ validSet ℂ 9 V ∩ W := by
      obtain ⟨z,hz,rfl⟩ := hs ⟨trivial,hy⟩
      obtain ⟨t,ht,_⟩ := h.spec z hz
      have e := TenIncidence.prefix_chart ht
      exact ⟨⟨pre t,e⟩,pre t,⟨z,hz,1,by rw [one_smul]; exact e⟩,e⟩
    refine ⟨_,(src 9).isOpen_chart_image (TenIncidence.ninePivot pivot) ho,
      ⟨_,(sub x hx).1,x,hx,rfl⟩,?_⟩
    rintro _ ⟨_,y,hy,rfl⟩
    exact (sub y hy).2
  have ha := Extra.generic_all_lifts (n := 9) (k := 3) (by decide) (by decide)
    (by decide) DegreeCount.dominant (isPGLInvariant_validSet.inter hi) hu
  have ir := isIrreducible_orderedData (F := ℂ) 9 V
  have H := (ha.inter ir DegreeCount.generic_degree).inter ir Extend.nice_target
  apply ((im 9).genericIn_preimage_chart (fun _ _ => 2) ir ⟨0,trivial⟩ H).mono
  intro x hx
  refine ⟨hx.1.1.2.2.2.1,fun s hs => ⟨?_,(hx.1.2 s hs).1⟩⟩
  obtain ⟨u,he,eq⟩ := (hx.1.1.1 1).2 s hs
  exact Scene.toSource_injective eq ▸ he

def row (i : H) : Occ 1 := (i.castSucc,0)
def pairIdx (i : P) : A := read (.inr i)
def reach (U : Set (C10 → ℂ)) (x : C9 → ℂ) :=
  (fun z : C10 ⊕ A → ℂ => z ∘ Sum.inr ∘ pairIdx) ''
    (Graph U ∩ {z | z ∘ Sum.inl ∘ keep = x})

theorem Window.reach_pc (h : Window U) (x : C9 → ℂ) : IsPolyConstructible (reach U x) := by
  apply IsPolyConstructible.image_comp
  apply h.pc.inter
  have E : {z : C10 ⊕ A → ℂ | z ∘ Sum.inl ∘ keep = x} =
      ⋂ i : C9, {z | eval z (X (Sum.inl (keep i)) - C (x i)) = 0} := by
    ext z; simp only [Set.mem_ofPred_eq,Set.mem_iInter,funext_iff,map_sub,eval_X,eval_C,sub_eq_zero,Function.comp_apply]
  rw [E]
  exact IsPolyConstructible.iInter fun _ => IsPolyConstructible.setOf_eq_zero _

theorem open_poly {α β : Type} (φ : β → MvPolynomial α ℂ)
    {W : Set (β → ℂ)} (hW : IsOpen[zariski ℂ β] W) :
    IsOpen[zariski ℂ α] (polyMap φ ⁻¹' W) := by
  obtain ⟨S,rfl⟩ := isOpen_zariski_iff.1 hW
  refine isOpen_zariski_iff.2 ⟨(aeval φ) '' S,?_⟩
  ext x
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.exists_mem_image,← eval_polyMap]

theorem Window.reach (h : Window U) {z : C10 → ℂ} (hz : z ∈ U)
    {s : N} (hs : s.toSource = sc9 (z ∘ keep)) (hd : Distinct s.camera) :
    GenericIn (Deletion.reach U (z ∘ keep)) Set.univ := by
  rcases (h.reach_pc (z ∘ keep)).genericIn_or_compl isIrred_univ with H|H
  · exact H
  obtain ⟨O,ho,⟨y,_,hy⟩,sub⟩ := genericIn_iff.mp H
  let M := imageAtlas ℂ 1 (Fin 2)
  let R := (WA ℂ 1)
  let φ : C10 → MvPolynomial (Fin 1 × TenIncidence.E) ℂ :=
    TenIncidence.join (C ∘ (z ∘ keep)) (fun k => X (0,k))
  have eq (w : Fin 1 × TenIncidence.E → ℂ) :
      polyMap φ w = TenIncidence.join (z ∘ keep) (fun k => w (0,k)) := by
    funext i
    rcases i with ⟨i,k⟩|j
    · refine Fin.lastCases ?_ (fun l => ?_) i <;> simp only [polyMap,φ,TenIncidence.join,Fin.snoc_last,Fin.snoc_castSucc,eval_X,eval_C,Function.comp_apply]
    · simp [polyMap,φ,TenIncidence.join]
  have ne : (polyMap φ ⁻¹' U).Nonempty := by
    refine ⟨fun k => z (.inl (last,k.2)),?_⟩
    rw [Set.mem_preimage,eq]
    convert hz using 1
    funext i
    rcases i with ⟨i,k⟩|j
    · refine Fin.lastCases ?_ (fun l => ?_) i <;>
        simp only [Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply,Function.Embedding.coeFn_mk,TenIncidence.join,keep,TenIncidence.keep,TenIncidence.first,last]
    · rfl
  have hr : ∀ᶠ w in worlds ℂ 1, w ∈ R.chart (fun _ => 1) '' (polyMap φ ⁻¹' U) :=
    GenericOn.of_isOpen (R.isOpen_chart_image _ (open_poly φ h.op))
      ⟨_,trivial,_,ne.some_mem,rfl⟩
  have sp : Sparse row := by
    refine ⟨fun i j e => Fin.castSucc_injective _ (congrArg Prod.fst e),?_⟩
    intro i
    exact ⟨0,1,by decide,by intro j _; fin_cases j <;> decide⟩
  have hf := free_sample hd sp (M.isOpen_chart_image (fun _ _ => 2) ho) ⟨_,y,hy,rfl⟩
  obtain ⟨_,_,⟨w,hw,rfl⟩,_,u,hu,he⟩ := GenericOn.nonempty
    (show GenericOn R.topology _ Set.univ from hr.and hf)
  obtain ⟨t,ht,_,a,ha⟩ := h.spec _ hw
  have kp : polyMap φ w ∘ keep = z ∘ keep := by rw [eq,TenIncidence.join_keep]
  have pt := TenIncidence.prefix_chart ht
  rw [kp] at pt
  have et : pre t = s := Scene.toSource_injective (pt.trans hs.symm)
  have ec : t.camera = s.camera := congrArg Scene.camera et
  have ew : t.world last = R.chart (fun _ => 1) w 0 := by
    have e := congrFun (congrArg Prod.fst ht) last
    rw [eq] at e
    change t.world last = _ at e
    rw [e]; unfold sc src; rw [sourceAtlas_chart]
    simp only [Fin.snoc_last,TenIncidence.join,last,pivot,Uniform.basic]
    rfl
  exfalso; apply sub ⟨trivial,hu⟩
  refine ⟨Sum.elim (polyMap φ w) a,⟨⟨hw,t,ht,ha.symm⟩,kp⟩,?_⟩
  apply M.injective (fun _ _ => 2)
  rw [he]
  funext j i
  change chart 10 a j.castSucc last = observe (s.camera j.castSucc) (R.chart (fun _ => 1) w 0)
  rw [ha,← ec,← ew]
  exact (observed t _ _).symm

abbrev Count := Fin 36
abbrev Tuple := Count × A

def Many (U : Set (C10 → ℂ)) : Set (D → ℂ) :=
  {x | ∃ a : Count → A → ℂ, (∀ i, a i ∈ (fun z : C10 ⊕ A → ℂ => z ∘ Sum.inr) '' Graph U) ∧
    (∀ i, a i ∘ read = x) ∧ Function.Injective (fun i => a i ∘ blank)}

theorem pc_eq {α β : Type} [Finite β] (f g : β → α) :
    IsPolyConstructible {x : α → ℂ | x ∘ f = x ∘ g} := by
  have E : {x : α → ℂ | x ∘ f = x ∘ g} =
      ⋂ i, {x | eval x (X (f i) - X (g i)) = 0} := by
    ext x; simp only [Set.mem_ofPred_eq,Set.mem_iInter,funext_iff,Function.comp_apply,
      map_sub,eval_X,sub_eq_zero]
  rw [E]
  exact IsPolyConstructible.iInter fun _ => IsPolyConstructible.setOf_eq_zero _

theorem Window.many_pc (h : Window U) : IsPolyConstructible (Many U) := by
  let W := (fun z : C10 ⊕ A → ℂ => z ∘ Sum.inr) '' Graph U
  let f (i : Count) (k : A) : Tuple := (i,k)
  let J := {ij : Count × Count // ij.1 ≠ ij.2}
  let Y := (⋂ i, {x : Tuple → ℂ | x ∘ f i ∈ W}) ∩
    (⋂ i, {x : Tuple → ℂ | x ∘ (f i ∘ read) = x ∘ (f 0 ∘ read)}) ∩
    (⋂ j : J, {x : Tuple → ℂ | x ∘ (f j.val.1 ∘ blank) = x ∘ (f j.val.2 ∘ blank)}ᶜ)
  have hc : IsPolyConstructible Y :=
    ((IsPolyConstructible.iInter fun i => (h.pc.image_comp Sum.inr).preimage_comp (f i)).inter
      (IsPolyConstructible.iInter fun _ => pc_eq _ _)).inter
      (IsPolyConstructible.iInter fun _ => (pc_eq _ _).compl)
  have E : Many U = (fun x : Tuple → ℂ => x ∘ (f 0 ∘ read)) '' Y := by
    ext x
    constructor
    · rintro ⟨a,ha,he,hi⟩
      refine ⟨Function.uncurry a,⟨⟨Set.mem_iInter.mpr ha,Set.mem_iInter.mpr fun i =>
        (he i).trans (he 0).symm⟩,Set.mem_iInter.mpr fun j e => j.property (hi e)⟩,he 0⟩
    · rintro ⟨y,⟨⟨hy,he⟩,hi⟩,rfl⟩
      refine ⟨fun i => y ∘ f i,Set.mem_iInter.mp hy,Set.mem_iInter.mp he,?_⟩
      intro i j eq
      by_contra hn
      exact Set.mem_iInter.mp hi ⟨(i,j),hn⟩ eq
  rw [E]
  exact hc.image_comp _

theorem Window.fibers (h : Window U) :
    GenericIn {x : B → ℂ | GenericIn {y : P → ℂ | Sum.elim x y ∈ Many U} Set.univ}
      Set.univ := by
  apply h.all.mono
  intro x hx
  obtain ⟨s,hs,uniq⟩ := hx.1.1
  choose z hz g hg using fun i => (hx.1.2 (s i) (hs i)).1
  have hd (i) : Distinct (g i • s i : N).camera :=
    (hx.1.2 _ ((Scene.ordered_smul _ _).trans (hs i))).2
  apply (GenericIn.iInter isIrred_univ fun i => h.reach (hz i) (hg i) (hd i)).mono
  intro y hy
  choose w hw eq using Set.mem_iInter.mp hy.1
  choose t ht et using fun i => (hw i).1.2
  have ep (i) : pre (t i) = g i • s i := by
    have e := TenIncidence.prefix_chart (ht i)
    rw [show (w i ∘ Sum.inl) ∘ keep = z i ∘ keep from (hw i).2] at e
    exact Scene.toSource_injective (e.trans (hg i).symm)
  have good (i) : Good (t i) := by
    obtain ⟨u,hu,hg,_⟩ := h.spec _ (hw i).1.1
    exact Scene.toSource_injective (hu.trans (ht i).symm) ▸ hg
  let a (i) := w i ∘ Sum.inr
  have E (i) : a i ∘ read = Sum.elim x y := by
    have e := (fits_chart (et i)).1.1
    rw [ep,Scene.ordered_smul,hs] at e
    have ex := (im 9).injective (fun _ _ => 2) e
    funext k
    cases k with
    | inl j => exact congrFun ex.symm j
    | inr j => exact congrFun (eq i) j
  refine ⟨a,fun i => ⟨w i,(hw i).1,rfl⟩,E,?_⟩
  have fit (i) : Fits (Sum.elim x y) (t i) := E i ▸ (show Fits (a i ∘ read) (t i) from
    (fits_chart (et i)).1)
  have ec (i) : cls (s i) = cls (t i) :=
    (TenIncidence.cls_eq.mpr ⟨g i,(congrArg Scene.camera (ep i)).symm⟩).symm
  intro i j e
  have eo := ((fits_chart (et i)).2.trans (congrArg line e)).trans (fits_chart (et j)).2.symm
  have ce := (ec i).trans ((out_cls (good i) (fit i) (fit j) eo).trans (ec j).symm)
  exact (uniq (s j) (hs j)).unique (same_cls.mpr ce) (same_cls.mpr rfl)

theorem Window.many (h : Window U) : GenericIn (Many U) Set.univ := by
  rcases h.many_pc.genericIn_or_compl isIrred_univ with H|H
  · exact H
  obtain ⟨p,hp,hs⟩ := H
  obtain ⟨z,_,hz⟩ := notMem_vanishingIdeal.mp hp
  let f : D → MvPolynomial B ℂ := Sum.elim X (C ∘ z ∘ Sum.inr)
  have e (x) : polyMap f x = Sum.elim x (z ∘ Sum.inr) := by
    ext (i|i) <;> simp [polyMap,f]
  have he : aeval f p ∉ vanishingIdeal ℂ (Set.univ : Set (B → ℂ)) := by
    refine notMem_vanishingIdeal.mpr ⟨z ∘ Sum.inl,trivial,?_⟩
    rwa [← eval_polyMap,e,Sum.elim_comp_inl_inr]
  obtain ⟨x,⟨hx,hx'⟩,_⟩ := (h.fibers.inter isIrred_univ (GenericIn.of_notMem he)).nonempty
  let g : D → MvPolynomial P ℂ := Sum.elim (C ∘ x) X
  have E (y) : polyMap g y = Sum.elim x y := by ext (i|i) <;> simp [polyMap,g]
  have hn : aeval g p ∉ vanishingIdeal ℂ (Set.univ : Set (P → ℂ)) := by
    refine notMem_vanishingIdeal.mpr ⟨z ∘ Sum.inr,trivial,?_⟩
    rw [← eval_polyMap,E,← e,eval_polyMap]; exact hx'
  obtain ⟨y,⟨hy,hy'⟩,_⟩ := (hx.inter isIrred_univ (GenericIn.of_notMem hn)).nonempty
  exact False.elim (hs (Sum.elim x y) trivial (by rw [← E,eval_polyMap]; exact hy') hy)

def Fixed (x : D → ℂ) :=
  ∃ t : Count → T, (∀ i, Good (t i) ∧ Fits x (t i)) ∧
    Function.Injective (fun i => out (t i)) ∧
    ∀ u : T, Fits x u → ∃ i, out u = out (t i)

theorem fixed_generic : GenericIn {x | Fixed x} Set.univ := by
  obtain ⟨U,h⟩ := window
  apply (h.many.inter isIrred_univ (Uniform.pull_inj h.all
    (Sum.inl : B → D) Sum.inl_injective)).mono
  rintro x ⟨⟨⟨a,ha,he,hi⟩,⟨⟨s,hs,hu⟩,_⟩⟩,_⟩
  choose w hw ew using ha
  choose t ht et using fun i => (hw i).2
  have E (i) : (t i).ordered = chart 10 (a i) := (et i).trans (congrArg _ (ew i))
  have H (i) : Good (t i) ∧ Fits x (t i) := by
    obtain ⟨u,eu,hg,_⟩ := h.spec _ (hw i).1
    exact ⟨Scene.toSource_injective (eu.trans (ht i).symm) ▸ hg,
      he i ▸ (fits_chart (E i)).1⟩
  have inj : Function.Injective (fun i => out (t i)) := by
    intro i j e
    apply hi
    apply (projAtlas (LinearEquiv.refl ℂ (V → ℂ))).injective 2
    exact (fits_chart (E i)).2.symm.trans (e.trans (fits_chart (E j)).2)
  refine ⟨t,H,inj,?_⟩
  choose f hf using fun i => (hu (pre (t i)) (H i).2.1).exists
  have hc (i) : cls (s (f i)) = cls (t i) := same_cls.mp (hf i)
  have fi : Function.Injective f := by
    intro i j eq
    apply inj
    exact camera_out (H j).1 (H j).2 (H i).2
      ((hc i).symm.trans ((congrArg (fun k => cls (s k)) eq).trans (hc j)))
  intro u hfit
  obtain ⟨j,hj,_⟩ := hu (pre u) hfit.1
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective fi j
  exact ⟨i,camera_out (H i).1 (H i).2 hfit ((same_cls.mp hj).symm.trans (hc i))⟩

def fixedLines (x : D → ℂ) : Set L := {z | ∃ t, Fits x t ∧ out t = z}

theorem Fixed.card {x : D → ℂ} (h : Fixed x) : Nat.card ↥(fixedLines x) = 36 := by
  obtain ⟨t,ht,hi,he⟩ := h
  let f : Count → ↥(fixedLines x) := fun i => ⟨out (t i),t i,(ht i).2,rfl⟩
  have b : Function.Bijective f := by
    refine ⟨fun _ _ e => hi (congrArg Subtype.val e),?_⟩
    rintro ⟨_,u,hu,rfl⟩
    obtain ⟨i,hi⟩ := he u hu
    exact ⟨i,Subtype.ext hi.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f b).symm).trans (Nat.card_fin _)

/-- Fix the third order, including its blank. The two full views run over all bijections. -/
abbrev Align := H → LinePerm 10
def perm (g : Align) : V → LinePerm 10 := Fin.lastCases 1 g
def parse (a : A) : D :=
  Fin.lastCases (motive := fun _ => D)
    (Sum.inr ((if a.1 = 0 then 0 else 1),0,a.2.2))
    (fun i => Sum.inl (a.1,i,a.2.2)) a.2.1

def pos (g : Align) (a : A) : A := (a.1,perm g a.1 a.2.1,a.2.2)
def move (g : Align) := parse ∘ pos g ∘ read

theorem parse_read (d : D) : parse (read d) = d := by
  rcases d with ⟨j,i,k⟩|⟨j,i,k⟩
  · simp only [parse,read,Sum.elim_inl,Fin.lastCases_castSucc]
  · simp only [parse,read,Sum.elim_inr,last,Fin.lastCases_last]
    fin_cases j <;> fin_cases i <;> rfl

theorem read_move (g : Align) (d : D) : read (move g d) = pos g (read d) := by
  suffices ∀ j i k, (i = last → j ≠ (2 : V)) →
      read (parse (j,i,k)) = (j,i,k) by
    apply this
    rcases d with ⟨j,i,k⟩|⟨j,i,k⟩
    · change perm g j i.castSucc = last → j ≠ 2
      rintro he rfl
      have e : perm g 2 = 1 := Fin.lastCases_last
      rw [e] at he
      exact Fin.castSucc_ne_last i he
    · exact fun _ => Fin.castSucc_ne_last j
  intro j i k
  refine Fin.lastCases ?_ (fun l _ => ?_) i
  · intro hj
    have hn := hj rfl
    fin_cases j <;> first | rfl | exact (hn rfl).elim
  · simp only [parse,Fin.lastCases_castSucc,read,Sum.elim_inl]

theorem move_inj (g : Align) : Function.Injective (move g) := by
  intro i j e
  have h := congrArg read e
  rw [read_move,read_move] at h
  have hi : Function.Injective (pos g) := by
    rintro ⟨k,l,m⟩ ⟨u,v,w⟩ h
    simp [pos] at h
    obtain ⟨rfl,h,rfl⟩ := h
    simp [(perm g k).injective h]
  exact (parse_read i).symm.trans ((congrArg parse (hi h)).trans (parse_read j))

def filled (x : D → ℂ) (z : L) : OrderedData ℂ 10 V :=
  fun j => Fin.lastCases (Fin.lastCases z (fun k => pair (x ∘ Sum.inr) k 0) j)
    (fun i => chart 9 (x ∘ Sum.inl) j i)

theorem filled_read (x : D → ℂ) (z : L) (d : D) :
    filled x z (read d).1 (read d).2.1 =
      line (fun k => x (parse ((read d).1,(read d).2.1,k))) := by
  rcases d with ⟨j,i,k⟩|⟨j,i,k⟩
  · simp only [filled,read,Sum.elim_inl,Fin.lastCases_castSucc,parse]; rfl
  · simp only [filled,read,Sum.elim_inr,last,Fin.lastCases_last,Fin.lastCases_castSucc,parse]
    fin_cases j <;> rfl

theorem perm_filled (x : D → ℂ) (z : L) (g : Align) :
    relabel (perm g) (filled x z) = filled (x ∘ move g) z := by
  have E (d : D) :
      relabel (perm g) (filled x z) (read d).1 (read d).2.1 =
        filled (x ∘ move g) z (read d).1 (read d).2.1 := by
    have h := filled_read x z (move g d)
    rw [read_move] at h
    rw [filled_read]
    refine h.trans (congrArg line ?_)
    funext k
    unfold Function.comp move
    simp only [Function.comp_apply]
    congr 1
    have h' : read (parse ((read d).1,(read d).2.1,k)) = ((read d).1,(read d).2.1,k) := by
      rcases d with ⟨j,i,l⟩|⟨j,i,l⟩
      · exact congrArg read (parse_read (.inl (j,i,k)))
      · exact congrArg read (parse_read (.inr (j,0,k)))
    rw [h']; rfl
  funext j i
  refine Fin.lastCases ?_ (fun l => E (.inl (j,l,0))) i
  refine Fin.lastCases ?_ (fun l => E (.inr (l,0,0))) j
  have e : perm g (Fin.last 2) = 1 := Fin.lastCases_last
  simp only [relabel,e,Equiv.Perm.one_apply,filled,Fin.lastCases_last]

theorem fits_iff (x : D → ℂ) (z : L) (t : T) :
    Fits x t ∧ out t = z ↔ t.ordered = filled x z := by
  constructor
  · rintro ⟨h,rfl⟩
    funext j i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [filled,Fin.lastCases_last]
      refine Fin.lastCases ?_ (fun l => ?_) j
      · rw [Fin.lastCases_last]; rfl
      · rw [Fin.lastCases_castSucc]; exact h.2 l
    · rw [filled,Fin.lastCases_castSucc]; exact congrFun (congrFun h.1 j) k
  · intro he
    refine ⟨⟨?_,?_⟩,?_⟩
    · funext j i
      change t.ordered j i.castSucc = _
      rw [he,filled,Fin.lastCases_castSucc]
    · intro j
      rw [he,filled,last,Fin.lastCases_last,Fin.lastCases_castSucc]
    · unfold out
      rw [he,filled,last,Fin.lastCases_last]
      exact Fin.lastCases_last

abbrev Rows := (V × Fin 9) ⊕ H
abbrev Partial := OrderedData ℂ 1 Rows
abbrev atlas := imageAtlas ℂ 1 Rows
abbrev labels := V → LinePerm 10

def complete (y : Partial) (z : L) : OrderedData ℂ 10 V :=
  fun j => Fin.lastCases (Fin.lastCases z (fun k => y (.inr k) 0) j)
    (fun i => y (.inl (j,i)) 0)

/-- All valid realizations after arbitrary rearrangement, including the blank. -/
def lines (y : Partial) : Set L :=
  {z | ∃ g : labels, relabel g (complete y z) ∈ orderedImage ℂ 10 V}

def specified (y : Partial) (g : labels) : Set L :=
  {z | relabel g (complete y z) ∈ orderedImage ℂ 10 V}

def normalize (g : labels) : Align := fun j => g j.castSucc * (g 2)⁻¹

theorem normalized (y : Partial) (g : labels) :
    specified y g = specified y (perm (normalize g)) := by
  let k : labels := fun _ => (g 2)⁻¹
  have E : perm (normalize g) = g * k := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [perm,Fin.lastCases_last,Pi.mul_apply]
      exact (mul_inv_cancel (g 2)).symm
    · rw [perm,Fin.lastCases_castSucc]; rfl
  rw [E]
  ext z
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t.rename ((g 2)⁻¹),by rw [Scene.ordered_rename,ht,relabel_mul]⟩
  · rintro ⟨t,ht⟩
    refine ⟨t.rename (g 2),?_⟩
    rw [Scene.ordered_rename,ht,← relabel_mul,mul_assoc]
    have ek : k * (fun _ => g 2) = (1 : labels) := funext fun _ => inv_mul_cancel _
    rw [ek,mul_one]

def unpack (d : D) : ImageVar 1 Rows := match d with
  | .inl (j,i,k) => (.inl (j,i),0,k)
  | .inr (j,i,k) => (.inr j,i,k)

theorem unpack_inj : Function.Injective unpack := by
  rintro (⟨j,i,k⟩|⟨j,i,k⟩) (⟨l,m,n⟩|⟨l,m,n⟩) <;> simp [unpack]; grind

abbrev data := atlas.chart (fun _ _ => 2)
variable {x : ImageVar 1 Rows → ℂ}

theorem specified_eq (x : ImageVar 1 Rows → ℂ) (g : Align) :
    specified (data x) (perm g) = fixedLines ((x ∘ unpack) ∘ move g) := by
  ext z
  change (∃ t : T, t.ordered = relabel (perm g) (complete (data x) z)) ↔ _
  rw [show complete (data x) z = filled (x ∘ unpack) z from rfl,perm_filled]
  exact exists_congr fun t => (fits_iff _ _ t).symm

def AllFixed (x : ImageVar 1 Rows → ℂ) := ∀ g : Align, Fixed ((x ∘ unpack) ∘ move g)

theorem all_fixed : GenericIn {x | AllFixed x} Set.univ := by
  have H := GenericIn.iInter isIrred_univ fun g : Align =>
    Uniform.pull_inj fixed_generic (unpack ∘ move g) (unpack_inj.comp (move_inj g))
  exact H.mono fun _ h => Set.mem_iInter.mp h.1

theorem AllFixed.card (h : AllFixed x) (g : labels) :
    Nat.card ↥(specified (data x) g) = 36 := by
  rw [normalized, specified_eq]
  exact (h _).card

theorem AllFixed.separate (h : AllFixed x) {g k : Align} {z : L}
    (hg : z ∈ specified (data x) (perm g)) (hk : z ∈ specified (data x) (perm k)) :
    g = k := by
  rw [specified_eq] at hg
  obtain ⟨s,hs,rfl⟩ := hg
  obtain ⟨t,ht,_,he⟩ := h g
  obtain ⟨i,hi⟩ := he s hs
  have et : (t i).ordered = relabel (perm g) (complete (data x) (out s)) := by
    rw [show complete (data x) (out s) = filled (x ∘ unpack) (out s) from rfl,perm_filled]
    exact (fits_iff _ _ _).mp ⟨(ht i).2,hi.symm⟩
  obtain ⟨u,hu⟩ := hk
  let r := (perm g)⁻¹ * perm k
  have er : u.ordered = relabel r (t i).ordered := by
    rw [et,← relabel_mul,show perm g * r = perm k from mul_inv_cancel_left _ _]
    exact hu
  have E := ((ht i).1.1 (fun j => (r j).toEmbedding) u er).1
  have e : r = 1 := by
    have e2 : r 2 = 1 := by
      have eg (l : Align) : perm l 2 = 1 := Fin.lastCases_last
      simp [r,eg]
    funext j
    exact Equiv.ext fun a => (DFunLike.congr_fun ((E j).trans (E 2).symm) a :
      r j a = r 2 a) |>.trans (congrArg (fun f : LinePerm 10 => f a) e2)
  have eq : perm g = perm k := (inv_mul_eq_one.mp e)
  funext j
  simpa only [perm,Fin.lastCases_castSucc] using congrFun eq j.castSucc

private theorem uniform_card {I : Type} [Fintype I] {B : I → Type} {d k : ℕ}
    (hd : d ≠ 0) (hb : ∀ i, Nat.card (B i) = d) (hk : Fintype.card I = k) :
    Nat.card (Sigma B) = d * k := by
  let h (i : I) : Finite (B i) := Nat.finite_of_card_ne_zero ((hb i).trans_ne hd)
  rw [Nat.card_sigma]
  simp only [hb,Finset.sum_const,Finset.card_univ,smul_eq_mul,hk]
  exact mul_comm _ _

private theorem align_card (n : ℕ) :
    Fintype.card (H → LinePerm n) = (Nat.factorial n)^2 := by
  simp [H,LinePerm,Fintype.card_perm]

theorem AllFixed.total (h : AllFixed x) :
    Nat.card ↥(lines (data x)) = 36 * (Nat.factorial 10)^2 := by
  let W (g : Align) := ↥(specified (data x) (perm g))
  let f : (Σ g, W g) → ↥(lines (data x)) :=
    fun p => ⟨p.2.val,perm p.1,p.2.property⟩
  have b : Function.Bijective f := by
    constructor
    · rintro ⟨i,y⟩ ⟨j,z⟩ e
      have ey : y.val = z.val := congrArg Subtype.val e
      have eq : i = j := h.separate y.property (ey.symm ▸ z.property)
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext ey)
    · rintro ⟨z,g,hg⟩
      have hz : z ∈ specified (data x) (perm (normalize g)) := by
        rw [← normalized]; exact hg
      exact ⟨⟨_,z,hz⟩,rfl⟩
  have hc (g) : Nat.card (W g) = 36 := h.card _
  exact (Nat.card_congr (Equiv.ofBijective f b).symm).trans
    (uniform_card (B := W) (by decide : 36 ≠ 0) hc (align_card 10))

theorem corollary21 :
    GenericOn atlas.topology {y : Partial |
      (∀ g : labels, Nat.card ↥(specified y g) = 36) ∧
      Nat.card ↥(lines y) = 36 * (Nat.factorial 10)^2 ∧
      Nat.card ↥(lines y) = 474054819840000} Set.univ := by
  apply atlas.genericOn_of_chart_genericIn (fun _ _ => 2)
  rw [Set.preimage_univ]
  exact all_fixed.mono fun _ h => ⟨h.1.card,h.1.total,h.1.total.trans (by decide)⟩

def partialOrdered (t : T) : Partial :=
  fun r _ => Sum.elim (fun v : V × Fin 9 => t.ordered v.1 v.2.castSucc)
    (fun i : H => t.ordered i.castSucc last) r

theorem partial_dominant : @closure _ atlas.topology (Set.range partialOrdered) = Set.univ := by
  let := atlas.topology
  have h : GenericOn atlas.topology (Set.range partialOrdered) Set.univ := by
    apply corollary21.mono
    intro y hy
    have hc := hy.2.1 1
    have hn : (specified y 1).Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty.mp he] at hc
      simp at hc
    obtain ⟨z,t,ht⟩ := hn
    change t.ordered = complete y z at ht
    refine ⟨t,?_⟩
    funext r i
    fin_cases i
    rcases r with ⟨j,l⟩|j <;>
      simp only [partialOrdered,ht,Sum.elim_inl,Sum.elim_inr,complete,last,
        Fin.lastCases_castSucc,Fin.lastCases_last] <;> rfl
  simpa only [Set.univ_inter,closure_univ] using
    h.closure_inter_eq (isIrreducible_orderedData 1 Rows)

end Unlabeled.Deletion
