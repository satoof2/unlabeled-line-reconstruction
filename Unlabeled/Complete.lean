module

public import Unlabeled.Prefix
public import Unlabeled.Middle
public import Unlabeled.Ten
public import Unlabeled.RelativeLower
public import Unlabeled.RelativeBound
public import Unlabeled.Six

/-! # Complete views (Theorem 1) -/
@[expose] public noncomputable section
namespace Unlabeled.Complete
open Topology DecoderRestriction Zariski MvPolynomial
open scoped Classical MatrixGroups

variable {F : Type} [Field F] {n m k : ℕ}

def q (n : ℕ) := Prefix.k n + 1
theorem boundaries : q 6 = 10 ∧ q 7 = 5 ∧ q 8 = 4 ∧ q 9 = 4 := by decide
theorem large (hn : 10 ≤ n) : q n = 3 := by rw [q,Prefix.k_large hn]
theorem three_le (hn : 6 ≤ n) : 3 ≤ q n := by
  by_cases h : 10 ≤ n
  · rw [large h]
  interval_cases n <;> decide

abbrev Unique (s : Scene F n (Fin m)) :=
  ∀ t : Scene F n (Fin m), t.observation = s.observation → s.toClass = t.toClass

abbrev Wins (F : Type) [Field F] (n m : ℕ) :=
  {x | ∀ s : Scene F n (Fin m), s.toSource = x → Unique s}

theorem middle (h : Middle.Result n m) : Prefix.Prescribed (Wins ℂ n m) := by
  apply ((h.2.inter isIrreducible_orderedVariety genericOn_relabel_iff).preimage_ordered).mono
  rintro _ ⟨_,u,⟨⟨⟨v,hv,hu⟩,_⟩,_,hg⟩,rfl⟩ s hs t ho
  obtain rfl := Scene.toSource_injective hs
  obtain ⟨g,he,_⟩ := (s.observation_eq_iff t).mp ho
  obtain ⟨σ,rfl⟩ := (h.1 g).mp ((hg g).mp ⟨t,he⟩)
  obtain ⟨a,ha⟩ := hu s rfl
  obtain ⟨b,hb⟩ := hu (t.rename σ⁻¹) (by
    rw [Scene.ordered_rename,he]
    funext j i
    simp [relabel])
  apply Scene.toClass_eq_iff.mpr
  refine ⟨b * a⁻¹,σ,?_⟩
  rw [← ha,← Scene.smul_rename,mul_smul,inv_smul_smul,hb,
    Scene.rename_rename,inv_mul_cancel,Scene.rename_one]

theorem threshold (hn : 6 ≤ n) : Prefix.Prescribed (Wins ℂ n (q n)) := by
  by_cases h : 10 ≤ n
  · rw [large h]
    exact (Ten.proposition_twelve h).mono fun _ hx s hs _ ho => (hx.2 s hs).full.unique ho
  interval_cases n
  · exact Extra.separation_by_view (n := 6) (k := 9) (by decide) (by decide) (by decide) Six.dominant
  · exact middle Middle.seven_five
  · exact middle Middle.eight_four
  · exact Extra.separation_by_view (n := 9) (k := 3) (by decide) (by decide) (by decide)
      DegreeCount.dominant

def cut (d : Fin k ↪ Fin m) (x : Src F n m) : Src F n k := (x.1,x.2 ∘ d)

theorem generic_cut [Infinite F] (d : Fin k ↪ Fin m) (j : Fin k) {U : Set (Src F n k)}
    (h : Prefix.Prescribed U) : Prefix.Prescribed ((cut d : Src F n m → _) ⁻¹' U) := by
  let := (atlas F n m).topology
  let := (atlas F n k).topology
  have cont : Continuous (cut d : Src F n m → Src F n k) := by
    refine continuous_def.mpr fun W ho => (atlas F n m).isOpen_iff.mpr fun a => ?_
    let b : SourcePivot n (Fin k) := (a.1,a.2 ∘ d)
    let f : SourceVar n (Fin k) → SourceVar n (Fin m) :=
      Sum.elim Sum.inl (fun i => .inr (d i.1,i.2))
    let φ : SourceVar n (Fin k) → MvPolynomial (SourceVar n (Fin m)) F := fun i => X (f i)
    obtain ⟨S,hS⟩ := isOpen_zariski_iff.mp ((atlas F n k).isOpen_iff.mp ho b)
    have hh : IsOpen[zariski F (SourceVar n (Fin m))]
        (polyMap φ ⁻¹' ((atlas F n k).chart b ⁻¹' W)) := by
      rw [hS]
      refine isOpen_zariski_iff.mpr ⟨(aeval φ) '' S,?_⟩
      ext x
      simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.exists_mem_image,← Zariski.eval_polyMap]
    have eq : polyMap φ = fun x => x ∘ f := by
      funext x i
      simp [polyMap,φ]
    rw [eq] at hh
    exact hh
  apply h.preimage_of_dominant cont
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨t.restrict d,rfl⟩
  · apply Set.Subset.trans _ subset_closure
    rintro _ ⟨t,rfl⟩
    let f := Function.extend d id (fun _ => j)
    exact ⟨_,⟨t.restrict f,rfl⟩,Prod.ext rfl (funext fun i => congrArg (fun l => (t.camera l).point)
      (d.injective.extend_apply id (fun _ => j) i))⟩

theorem complex (hn : 6 ≤ n) (hm : q n ≤ m) : Prefix.Prescribed (Wins ℂ n m) := by
  let d := Fin.castLEEmb hm
  have hg := generic_cut d ⟨0,by have := three_le hn; omega⟩ (threshold hn)
  apply (hg.inter isIrreducible_validSet (Extra.generic_rigid hn m)).mono
  rintro _ ⟨_,hu,hr⟩ s rfl t ho
  have eq := hu (s.restrict d) rfl (t.restrict d) (by rw [Scene.restrict_observation,
    Scene.restrict_observation,ho])
  exact Extra.same_class (hr s rfl) ho (congrArg SceneClass.world eq)

theorem shorter [Infinite F] (hm : 1 ≤ m) (hq : m < q n)
    (h : ∀ {U V : Set (Src F n (Prefix.k n))}, Prefix.Prescribed U → Prefix.Prescribed V →
      Prefix.Pair U V) {U V : Set (Src F n m)} (hu : Prefix.Prescribed U)
    (hv : Prefix.Prescribed V) : Prefix.Pair U V := by
  let d := Fin.castLEEmb (show m ≤ Prefix.k n from Nat.le_of_lt_succ hq)
  let j : Fin m := ⟨0,hm⟩
  obtain ⟨s,t,hs,ht,he,hw⟩ := h (generic_cut d j hu) (generic_cut d j hv)
  exact ⟨s.restrict d,t.restrict d,hs,ht,congrArg (fun x => x ∘ d) he,hw⟩

theorem lower_complex (hn : 6 ≤ n) (hm : 1 ≤ m) (hq : m < q n)
    {U V : Set (Src ℂ n m)} (hu : Prefix.Prescribed U) (hv : Prefix.Prescribed V) :
    Prefix.Pair U V := shorter hm hq (Prefix.complex hn rfl) hu hv

theorem lower_real (hn : 6 ≤ n) (hm : 1 ≤ m) (hq : m < q n)
    {U V : Set (Src ℝ n m)} (hu : Prefix.Prescribed U) (hv : Prefix.Prescribed V) :
    Prefix.Pair U V := shorter hm hq (Prefix.real hn rfl) hu hv

section Dominance
open PrefixPositive Filter Jets
open scoped Topology Matrix

theorem dominant_of_rank [NeZero m]
    (hj : ∃ x : Raw ℂ n m, Function.Surjective (jac x).mulVec) :
    orderedVariety ℂ n (Fin m) = Set.univ := by
  obtain ⟨x,hx⟩ := hj
  have hu : Prefix.Prescribed (Set.univ : Set (Src ℂ n m)) := by
    let := (atlas ℂ n m).topology
    exact ⟨_,isOpen_univ,⟨_,validSet_nonempty.some_mem,trivial⟩,Set.subset_univ _⟩
  obtain ⟨p,hp,hgood⟩ := (principal hu).inter isIrred_univ (generic_jac x hx)
  obtain ⟨a,_,ha⟩ := notMem_vanishingIdeal.mp hp
  obtain ⟨⟨ha',_⟩,hj'⟩ := hgood a trivial ha
  obtain ⟨r,w,hw⟩ := (imageAtlas ℂ n (Fin m)).cover (scene ha').ordered
  have hpatch := ((scene_chart ha' r w).mp hw.symm).1
  have near : ∀ᶠ y in 𝓝 a, OnPatch r y ∧ eval y p ≠ 0 := by
    refine Eventually.and ?_ ((OpenBox.continuous_eval p).continuousAt.eventually_ne ha)
    change ∀ᶠ y in 𝓝 a, OnPatch r y
    simp only [OnPatch,eventually_all]
    intro j i
    have hcont : Continuous fun y : Raw ℂ n m => rawImage y j i (r j i) := by
      generalize r j i = b
      fin_cases b <;> simp [rawImage,lineVec,cross_apply,Matrix.mulVec,dotProduct,
        camOf,linesOf] <;> fun_prop
    exact hcont.continuousAt.eventually_ne (hpatch j i)
  let A := imageAtlas ℂ n (Fin m)
  have hopen : A.chart r ⁻¹' orderedImage ℂ n (Fin m) ∈ 𝓝 (photo r a) := by
    rw [← ((smooth hpatch).hasStrictFDerivAt_fderiv one_ne_zero).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr (onto hpatch hj')),Filter.mem_map]
    refine Filter.mem_of_superset near ?_
    rintro y ⟨hy,hp⟩
    obtain ⟨hy',_⟩ := (hgood y trivial hp).1
    exact ⟨_,(scene_chart hy' r _).mpr ⟨hy,rfl⟩⟩
  obtain ⟨U,sub,ho,hn⟩ := mem_nhds_iff.mp hopen
  let := A.topology
  have hi : PreirreducibleSpace (OrderedData ℂ n (Fin m)) :=
    ⟨(isIrreducible_orderedData n (Fin m)).isPreirreducible⟩
  have hd := (A.isOpen_range_chart r).dense (Set.range_nonempty _)
  have hsub : Set.range (A.chart r) ⊆ orderedVariety ℂ n (Fin m) := by
    rintro _ ⟨v,rfl⟩
    change v ∈ A.chart r ⁻¹' (@closure _ A.topology (orderedImage ℂ n (Fin m)))
    rw [← A.zClosure_preimage_chart, mem_zClosure]
    intro f hf
    have e : f = 0 := OpenBox.eq_zero_of_eval_eq_zero_on_open_complex ho ⟨_,hn⟩
      (fun y hy => mem_vanishingIdeal.mp hf y (sub hy))
    rw [e,map_zero]
  exact Set.eq_univ_of_forall fun y => closure_minimal hsub isClosed_orderedVariety (hd y)

theorem dominant_prefix (hn : 6 ≤ n) :
    orderedVariety ℂ n (Fin (Prefix.k n)) = Set.univ := by
  by_cases h : 10 ≤ n
  · rw [Prefix.k_large h,orderedVariety_two_eq_univ]
  interval_cases n
  · exact Six.dominant
  · exact dominant_of_rank (m := 4) rank_seven
  · exact dominant_of_rank (m := 3) rank_eight
  · exact DegreeCount.dominant

theorem dominant (hn : 6 ≤ n) (hm : 1 ≤ m) (hq : m < q n) :
    orderedVariety ℂ n (Fin m) = Set.univ := by
  let d := Fin.castLEEmb (show m ≤ Prefix.k n from Nat.le_of_lt_succ hq)
  let f : OrderedData ℂ n (Fin (Prefix.k n)) → OrderedData ℂ n (Fin m) := fun h => h ∘ d
  let A := imageAtlas ℂ n (Fin (Prefix.k n))
  let B := imageAtlas ℂ n (Fin m)
  let := A.topology
  let := B.topology
  have cont : Continuous f := by
    refine continuous_def.mpr fun W ho => A.isOpen_iff.mpr fun a => ?_
    let φ : ImageVar n (Fin m) → MvPolynomial (ImageVar n (Fin (Prefix.k n))) ℂ :=
      fun i => X (d i.1,i.2)
    obtain ⟨S,hS⟩ := isOpen_zariski_iff.mp (B.isOpen_iff.mp ho (a ∘ d))
    have hh : IsOpen[zariski ℂ (ImageVar n (Fin (Prefix.k n)))]
        (polyMap φ ⁻¹' (B.chart (a ∘ d) ⁻¹' W)) := by
      rw [hS]
      refine isOpen_zariski_iff.mpr ⟨(aeval φ) '' S,?_⟩
      ext x
      simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.exists_mem_image,← Zariski.eval_polyMap]
    rw [show polyMap φ = fun x i => x (d i.1,i.2) by funext x i; simp [polyMap,φ]] at hh
    exact hh
  have sub : f '' orderedImage ℂ n (Fin (Prefix.k n)) ⊆ orderedImage ℂ n (Fin m) := by
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨s.restrict d,rfl⟩
  apply Set.eq_univ_of_forall
  intro x
  apply (image_closure_subset_closure_image cont).trans (closure_mono sub)
  exact ⟨Function.extend d x (fun _ => x ⟨0,hm⟩), (dominant_prefix hn).symm.subset trivial,
    funext fun i => d.injective.extend_apply x (fun _ => x ⟨0,hm⟩) i⟩

end Dominance

theorem stable_below (hn : 6 ≤ n) (hm : 1 ≤ m) (hq : m < q n) (g : Fin m → LinePerm n) :
    relabel g '' orderedVariety ℂ n (Fin m) = orderedVariety ℂ n (Fin m) := by
  apply relabel_image_eq_of_subset
  rw [dominant hn hm hq]
  exact Set.subset_univ _

theorem all_matchings (hn : 6 ≤ n) (hm : 1 ≤ m) (hq : m < q n) :
    GenericOn (imageAtlas ℂ n (Fin m)).topology
      {x | ∀ g, relabel g x ∈ orderedImage ℂ n (Fin m)} Set.univ := by
  rw [← dominant hn hm hq]
  exact genericOn_relabel_iff.mono fun _ hx g => (hx.2.2 g).mpr (stable_below hn hm hq g)

theorem stable_above (hn : 6 ≤ n) (hm : q n ≤ m) (g : Fin m → LinePerm n) :
    relabel g '' orderedVariety ℂ n (Fin m) = orderedVariety ℂ n (Fin m) ↔
      Middle.Diagonal g := by
  refine ⟨fun h => ?_,Middle.diagonal_stable⟩
  obtain ⟨_,_,hu,s,hs,rfl⟩ := ((complex hn hm).inter isIrreducible_validSet
    genericOn_relabel_iff.preimage_ordered).nonempty
  obtain ⟨t,ht⟩ := (hs.2 g).mpr h
  have ho : t.observation = s.observation := by
    funext j
    exact ((s.valid j).observation_eq_iff (t.valid j)).mpr
      ⟨_,congrFun (congrFun ht j),fun π hπ => Equiv.ext fun i =>
        (s.valid j).injective ((hπ i).symm.trans (congrFun (congrFun ht j) i))⟩
  obtain ⟨a,σ,he⟩ := Scene.toClass_eq_iff.mp (hu s rfl t ho)
  refine ⟨σ,((s.observation_eq_iff t).mp ho).unique ht ?_⟩
  rw [he,Scene.ordered_smul,Scene.ordered_rename]

section Descent
open DegreeReal RealLocus Matrix Projectivization
open scoped Matrix

theorem rank_map {M : Matrix (Fin 3) (Fin 4) ℝ} (hr : M.rank = 3) :
    (M.map inc).rank = 3 := by
  obtain ⟨t,ht⟩ := (rank_eq_three_iff _).mp hr
  refine (rank_eq_three_iff _).mpr ⟨t,?_⟩
  change ((M.submatrix id t).map inc).det ≠ 0
  exact (inc.map_det _).symm.trans_ne ((map_ne_zero inc).mpr ht)

theorem lift_scene (s : Scene ℝ n (Fin m)) :
    ∃ t : Scene ℂ n (Fin m), Complexifies s.toSource t.toSource := by
  obtain ⟨a,x,hx⟩ := (atlas ℝ n m).cover s.toSource
  have h := (chart_mem_validSet_iff a x).mp ⟨s,hx.symm⟩
  have hv : (atlas ℂ n m).chart a (inc ∘ x) ∈ validSet ℂ n (Fin m) := by
    apply (chart_mem_validSet_iff _ _).mpr
    intro j
    rw [← map_chartMat]
    refine ⟨rank_map (h j).1,fun i => ?_,fun i k hik => ?_⟩
    · rw [← map_chartImage]
      exact row_ne inc ((h j).2.1 i)
    · rw [← map_chartImage,← map_chartImage,← map_cross]
      exact row_ne inc ((h j).2.2 i k hik)
  obtain ⟨t,ht⟩ := hv
  exact ⟨t,a,x,hx,ht.symm⟩

def LineLift (L : Line ℝ) (M : Line ℂ) :=
  ∃ u v, L.IsBasis u v ∧ M.IsBasis (inc ∘ u) (inc ∘ v)

def CamLift (c : Camera ℝ) (d : Camera ℂ) :=
  ∃ (M : Matrix (Fin 3) (Fin 4) ℝ) (h : M.rank = 3),
    c = Camera.mk' M h ∧ d = Camera.mk' _ (rank_map h)

variable {s : Scene ℝ n (Fin m)} {t : Scene ℂ n (Fin m)}
theorem lift_line (h : Complexifies s.toSource t.toSource) (i) :
    LineLift (s.world i) (t.world i) := by
  obtain ⟨a,z,hs,ht⟩ := h
  rw [← show _ = s.world from congrArg Prod.fst hs,← show _ = t.world from congrArg Prod.fst ht]
  refine ⟨lineU (a.1 i) (fun k => z (.inl (i,k))),lineV (a.1 i) (fun k => z (.inl (i,k))),
    lineChart_isBasis _ _,?_⟩
  rw [map_lineU,map_lineV]
  exact lineChart_isBasis _ _

theorem lift_camera (h : Complexifies s.toSource t.toSource) (j) :
    CamLift (s.camera j) (t.camera j) := by
  obtain ⟨a,x,hs,ht⟩ := h
  have hr := ((chart_mem_validSet_iff a x).mp ⟨s,hs.symm⟩ j).1
  refine ⟨_,hr,Camera.ext (congrFun (congrArg Prod.snd hs) j).symm,Camera.ext ?_⟩
  have eq : (t.camera j).point = mk ℂ _ (chartMat_ne_zero a (inc ∘ x) j) :=
    (congrFun (congrArg Prod.snd ht) j).symm
  rw [eq]
  exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by rw [one_smul,map_chartMat]⟩

theorem lift_image (h : Complexifies s.toSource t.toSource) (j i) :
    line inc (s.ordered j i) = t.ordered j i := by
  obtain ⟨a,x,hs,ht⟩ := h
  obtain ⟨hp,ep⟩ := ordered_chart (s := s) hs.symm j i
  obtain ⟨hq,eq⟩ := ordered_chart (s := t) ht.symm j i
  rw [ep,eq,line_mk]
  exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by
    rw [one_smul]; exact (map_chartImage inc a x j i).symm⟩

theorem CamLift.real {c d} (h : CamLift c d) : RealCamera d := by
  obtain ⟨M,hr,_,rfl⟩ := h
  exact realCamera_of_matrix M _

theorem CamLift.reflect {c d c' d'} (hc : CamLift c d) (hc' : CamLift c' d')
    (G : GL (Fin 4) ℝ) (he : GeneralLinearGroup.map inc G • d = d') :
    G • c = c' := by
  obtain ⟨M,hr,rfl,rfl⟩ := hc
  obtain ⟨N,hn,rfl,rfl⟩ := hc'
  rw [Camera.smul_mk'] at he ⊢
  obtain ⟨b,hb⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp (congrArg Camera.point he)
  apply Camera.ext
  refine (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨b.re,Matrix.ext fun i k => ?_⟩
  have eq : b • N.map inc = (M * (G⁻¹).val).map inc := by
    rw [Matrix.map_mul]
    rw [← map_inv] at hb
    exact hb
  simpa [inc] using congrArg Complex.re (congrArg (fun A => A i k) eq)

private theorem span_reflect {u v x y : Fin 4 → ℝ}
    (h : Submodule.span ℂ {inc ∘ u,inc ∘ v} ≤ Submodule.span ℂ {inc ∘ x,inc ∘ y}) :
    Submodule.span ℝ {u,v} ≤ Submodule.span ℝ {x,y} := by
  have key (z : Fin 4 → ℝ) (hz : inc ∘ z ∈ ({inc ∘ u,inc ∘ v} : Set _)) :
      z ∈ Submodule.span ℝ {x,y} := by
    obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp (h (Submodule.subset_span hz))
    exact Submodule.mem_span_pair.mpr ⟨a.re,b.re,funext fun i => by
      simpa [inc] using congrArg Complex.re (congrFun hab i)⟩
  apply Submodule.span_le.mpr
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · exact key _ (by simp)
  · obtain rfl := Set.mem_singleton_iff.mp hz
    exact key _ (by simp)

theorem LineLift.reflect {c d c' d'} (hc : LineLift c d) (hc' : LineLift c' d')
    (G : GL (Fin 4) ℝ) (he : GeneralLinearGroup.map inc G • d = d') :
    G • c = c' := by
  obtain ⟨x,y,h,h'⟩ := hc
  obtain ⟨u,v,k,k'⟩ := hc'
  have hb := h'.smul (GeneralLinearGroup.map inc G)
  have ev (z : Fin 4 → ℝ) : (GeneralLinearGroup.map inc G).val *ᵥ (inc ∘ z) =
      inc ∘ (G.val *ᵥ z) := funext fun i => (inc.map_mulVec G.val z i).symm
  rw [he,ev,ev] at hb
  have hh := hb.trans k'.symm
  apply Line.ext
  rw [← h.smul G,← k]
  exact le_antisymm (span_reflect hh.le) (span_reflect hh.ge)

theorem reflect_unique (h : Complexifies s.toSource t.toSource)
    (hu : Unique t) {i j} (hd : (t.camera i).center ≠ (t.camera j).center) : Unique s := by
  intro u ho
  obtain ⟨v,hv⟩ := lift_scene u
  obtain ⟨τ,hτ,_⟩ := (s.observation_eq_iff u).mp ho
  have he : v.ordered = relabel τ t.ordered := by
    funext l k
    rw [← lift_image hv,hτ]
    exact lift_image h _ _
  have he' : v.observation = t.observation := by
    funext l
    exact ((t.valid l).observation_eq_iff (v.valid l)).mpr
      ⟨_,congrFun (congrFun he l),fun π hπ => Equiv.ext fun k =>
        (t.valid l).injective ((hπ k).symm.trans (congrFun (congrFun he l) k))⟩
  obtain ⟨g,σ,hg⟩ := Scene.toClass_eq_iff.mp (hu v he')
  obtain ⟨r,_,hr⟩ := RealLocus.descend (s := t.rename σ) (t := v) hd
    (lift_camera h i).real (lift_camera h j).real
    (lift_camera hv i).real (lift_camera hv j).real hg.symm
  apply Scene.toClass_eq_iff.mpr
  refine ⟨r,σ,?_⟩
  clear hg
  induction r using ProjGenLinGroup.induction_on with
  | mk G =>
    rw [ProjGenLinGroup.map_mk] at hr
    symm
    exact Scene.ext (funext fun k => (lift_line h (σ k)).reflect (lift_line hv k) G
      (congrFun (congrArg Scene.world hr) k)) (funext fun k =>
      (lift_camera h k).reflect (lift_camera hv k) G (congrFun (congrArg Scene.camera hr) k))

theorem real (hn : 6 ≤ n) (hm : q n ≤ m) : Prefix.Prescribed (Wins ℝ n m) := by
  have h2 := (three_le hn).trans hm
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have h := (complex hn hm).inter isIrreducible_validSet
    (genericOn_distinct_centers_all_pairs (show 5 ≤ n by omega)).preimage_ordered
  apply (real_pullback h).mono
  rintro _ ⟨_,_,hc,_,hu,t,ht,rfl⟩ s rfl
  apply reflect_unique hc (hu t rfl) (i := i) (j := j)
  intro e
  exact ht i j (by simp [i,j]) 1 (homographyRelated_of_center_eq (t.valid i) (t.valid j) e)

end Descent

section Dimension
open scoped LinearAlgebra.Projectivization

theorem ordered_equiv {s t : Scene F n (Fin m)} (hm : 1 ≤ m)
    (hc : s.toClass = t.toClass) (he : s.ordered = t.ordered) :
    ∃ g : PGL(4,F), g • s = t := by
  obtain ⟨g,σ,rfl⟩ := Scene.toClass_eq_iff.mp hc
  rw [Scene.ordered_smul,Scene.ordered_rename] at he
  have eq : σ = 1 := Equiv.ext fun i => (s.valid ⟨0,hm⟩).injective
    (congrFun (congrFun he ⟨0,hm⟩) i).symm
  subst σ
  exact ⟨g,rfl⟩

variable {i j : Fin m} {p : SlicePivot n (Fin m) i j}

theorem slice_cameras (hij : i ≠ j) {s : Scene ℂ n (Fin m)}
    {x : SliceVar n (Fin m) i j → ℂ} (hs : s.toSource = sliceSource p x) :
    s.camera i = sliceCam1 ℂ ∧ ∃ hz, s.camera j = sliceCam2 p.1 (x ∘ Sum.inl) hz := by
  have key (k) : (s.camera k).point = Projectivization.mk ℂ
      (chartMat (sourcePivotOfSlice p) (sliceEmbed p x) k) (chartMat_ne_zero _ _ _) :=
    congrFun (congrArg Prod.snd hs) k
  constructor
  · rw [sliceCam1_eq]
    apply Camera.ext
    rw [key]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      ⟨1,by rw [one_smul,chartMat_sliceEmbed_fst]⟩
  · have hr := ((chart_mem_validSet_iff (sourcePivotOfSlice p) (sliceEmbed p x)).mp ⟨s,hs⟩ j).1
    rw [chartMat_sliceEmbed_snd hij] at hr
    refine ⟨hr,Camera.ext ?_⟩
    rw [key]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      ⟨1,by rw [one_smul,chartMat_sliceEmbed_snd hij]⟩

theorem slice_inj (hij : i ≠ j) {s t : Scene ℂ n (Fin m)}
    {x y : SliceVar n (Fin m) i j → ℂ} (hs : s.toSource = sliceSource p x)
    (ht : t.toSource = sliceSource p y) (hc : s.toClass = t.toClass)
    (he : s.ordered = t.ordered) : x = y := by
  obtain ⟨g,rfl⟩ := ordered_equiv (by have := i.isLt; omega) hc he
  obtain ⟨a,b,c⟩ := slice_cameras hij hs
  obtain ⟨a',b',c'⟩ := slice_cameras hij ht
  change g • s.camera i = _ at a'
  change g • s.camera j = _ at c'
  rw [a] at a'
  rw [c] at c'
  obtain ⟨rfl,_⟩ := twoSlice_rigid p.1 b b' a' c'
  rw [one_smul] at ht
  exact sliceSource_injective hij p (hs.symm.trans ht)

theorem dim_above (hn : 6 ≤ n) (hm : q n ≤ m) :
    (imageAtlas ℂ n (Fin m)).zdim (orderedVariety ℂ n (Fin m)) = 4*n + 11*m - 15 := by
  have h3 := (three_le hn).trans hm
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  apply le_antisymm
  · simpa using zdim_orderedVariety_le (F := ℂ) hij (show 5 ≤ n by omega)
  let A := imageAtlas ℂ n (Fin m)
  let B := atlas ℂ n m
  let := A.topology
  let := B.topology
  obtain ⟨O,ho,⟨_,⟨s,rfl⟩,hs⟩,hO⟩ := (complex hn hm).inter isIrreducible_validSet
    (genericOn_distinct_centers_all_pairs (show 5 ≤ n by omega)).preimage_ordered
  obtain ⟨_,v,hv,he⟩ := hO ⟨⟨s,rfl⟩,hs⟩
  have hd : (s.camera i).center ≠ (s.camera j).center := by
    have eq := Scene.toSource_injective he
    subst v
    exact fun e => hv i j hij 1 (homographyRelated_of_center_eq (s.valid i) (s.valid j) e)
  obtain ⟨p,x,g,hx⟩ := exists_sliceSource_of_distinct_centers hij hd
  obtain ⟨b,y,hy⟩ := A.cover (g • s).ordered
  let U := Scene.toSource '' (Scene.ordered ⁻¹' Set.range (A.chart b)) ∩
    (fun z : Src ℂ n m => g⁻¹ • z) ⁻¹' O
  have hu : IsOpen U := (isOpen_ordered_preimage (A.isOpen_range_chart b)).inter
    (ho.preimage (continuous_smul_source g⁻¹))
  let S := sliceSource p ⁻¹' U
  have ne : x ∈ S := by
    change sliceSource p x ∈ U
    rw [← hx]
    refine ⟨⟨_,⟨y,hy⟩,rfl⟩,?_⟩
    change g⁻¹ • (g • s).toSource ∈ O
    rw [Scene.toSource_smul,inv_smul_smul]
    exact hs
  have hc : IsPolyConstructible S := by
    have eq : sliceSource (F := ℂ) p =
        B.chart (sourcePivotOfSlice p) ∘ polyMap (sliceEmbedPoly p) :=
      funext fun z => by simp [sliceSource,polyMap_sliceEmbedPoly,B,atlas]
    unfold S
    rw [eq]
    exact (B.isPolyConstructible_preimage_of_isOpen _ hu).preimage_polyMap _
  have dim : zdim S = 4*n + 11*m - 15 := by
    let := zariski ℂ (SliceVar n (Fin m) i j)
    have hh := (genericOn_zariski_iff.mp (GenericOn.of_isOpen
      (hu.preimage (continuous_sliceSource p)) ⟨x,trivial,ne⟩)).zdim_inter isIrred_univ
    rw [Set.inter_univ,zdim_univ,Nat.card_eq_fintype_card,card_sliceVar hij,Fintype.card_fin] at hh
    exact hh
  let f := ratMap (sliceNum p b) (sliceDen p b) (K := ℂ)
  have key (z) (hz : z ∈ S) : z ∈ sliceDom p b ∧
      ∃ t : Scene ℂ n (Fin m), t.toSource = sliceSource p z ∧ t.ordered = A.chart b (f z) ∧
        Unique (g⁻¹ • t) := by
    obtain ⟨⟨t,⟨u,hu⟩,ht⟩,ho⟩ := hz
    obtain ⟨hd,he⟩ := (ordered_eq_chart_iff_slice p b ht u).mp hu.symm
    have ho' : (g⁻¹ • t).toSource ∈ O := by rw [Scene.toSource_smul,ht]; exact ho
    exact ⟨hd,t,ht,(ordered_eq_chart_iff_slice p b ht _).mpr ⟨hd,rfl⟩,
      (hO ⟨⟨_,rfl⟩,ho'⟩).1 _ rfl⟩
  have hi : Set.InjOn f S := by
    intro z hz z' hz' he
    obtain ⟨_,t,ht,et,ht'⟩ := key z hz
    obtain ⟨_,u,hu,eu,_⟩ := key z' hz'
    have eq : t.ordered = u.ordered := by rw [et,eu,he]
    apply slice_inj hij ht hu _ eq
    have obs : u.observation = t.observation := by
      funext l
      exact ((t.valid l).observation_eq_iff (u.valid l)).mpr
        ⟨1,fun i => congrFun (congrFun eq l) i |>.symm,fun σ h => Equiv.ext fun i =>
          (t.valid l).injective ((h i).symm.trans (congrFun (congrFun eq l) i).symm)⟩
    exact (Scene.toClass_eq_iff.mpr ⟨g⁻¹,1,rfl⟩).trans
      (ht' u (by rw [Scene.observation_smul,obs]))
  have hl : zdim S ≤ zdim (f '' S) + 0 := by
    apply zdim_le_image_add_of_fiber_le hc (fun z hz => eval_sliceDen_ne_zero p b (key z hz).1)
    intro u _
    apply le_of_eq
    apply zdim_of_finite
    exact Set.Subsingleton.finite fun z hz z' hz' => hi hz.1 hz'.1 (hz.2.trans hz'.2.symm)
  have sub : f '' S ⊆ A.chart b ⁻¹' orderedVariety ℂ n (Fin m) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨_,t,_,he,_⟩ := key z hz
    exact subset_orderedVariety ⟨t,he⟩
  rw [A.zdim_eq_chart_zdim isIrreducible_orderedVariety (Set.Nonempty.mono sub
    ⟨_,⟨x,ne,rfl⟩⟩),← dim]
  exact hl.trans (zdim_mono sub)

end Dimension

theorem below_iff (hn : 6 ≤ n) :
    m < q n ↔ 2*n*m ≤ 4*n + 11*m - 15 := by
  rw [q,Prefix.k,Nat.lt_succ_iff]
  rw [Nat.le_div_iff_mul_le (by omega),mul_comm m,Nat.sub_mul]
  have := Nat.mul_le_mul_right m (show 11 ≤ 2*n by omega)
  omega

theorem dimension (hn : 6 ≤ n) (hm : 1 ≤ m) :
    (imageAtlas ℂ n (Fin m)).zdim (orderedVariety ℂ n (Fin m)) =
      min (2*n*m) (4*n + 11*m - 15) := by
  rcases lt_or_ge m (q n) with h|h
  · rw [orderedVariety_zdim_eq_of_eq_univ (dominant hn hm h),Fintype.card_fin,
      min_eq_left ((below_iff hn).mp h)]
  · rw [dim_above hn h,min_eq_right (le_of_not_ge (mt (below_iff hn).mpr (not_lt.mpr h)))]

theorem count_matchings (hn : 6 ≤ n) (hm : 1 ≤ m) (hq : m < q n) :
    GenericOn (imageAtlas ℂ n (Fin m)).topology
      {x | Nat.card {g : Fin m → LinePerm n // g ⟨0,hm⟩ = 1 ∧
        relabel g x ∈ orderedImage ℂ n (Fin m)} = (Nat.factorial n)^(m-1)} Set.univ := by
  apply (all_matchings hn hm hq).mono
  intro x hx
  have hh : ∀ g, relabel g x ∈ orderedImage ℂ n (Fin m) := hx.2
  simp only [Set.mem_ofPred_eq,hh,and_true]
  rw [Nat.card_eq_fintype_card,card_correspondences n m hm]

section Nine

abbrev Orders := {g : Fin 3 → LinePerm 9 // g 0 = 1}
abbrev Data := OrderedData ℂ 9 (Fin 3)
def worlds (x : Data) :=
  {W | ∃ g : Fin 3 → LinePerm 9, W ∈ worldClassLifts (relabel g x)}

abbrev Lifts (x : Data) := Σ g : Orders, Degree.Fiber (relabel g.val x)

def forget (x : Data) (p : Lifts x) := p.2.val.toClass.world

theorem forget_range (x : Data) : Set.range (forget x) = worlds x := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨g,q,hq⟩,rfl⟩
    induction q using Quotient.inductionOn with
    | _ s => exact ⟨g.val,s,rfl,hq⟩
  · rintro _ ⟨g,t,rfl,ht⟩
    let u := t.rename (g 0)⁻¹
    have hu : u.ordered = relabel (normalizePerm g) x := by
      rw [show u = _ from rfl,Scene.ordered_rename,ht]
      rfl
    refine ⟨⟨⟨_,normalizePerm_zero g⟩,Quotient.mk _ u,hu⟩,?_⟩
    exact (congrArg SceneClass.world
      ((Scene.toClass_eq_iff (s := t) (s' := u)).mpr ⟨1,(g 0)⁻¹,(one_smul _ _).symm⟩)).symm

theorem forget_injective {x : Data}
    (hd : ∀ g, ∀ s : Scene ℂ 9 (Fin 3), s.ordered = relabel g x → Extra.Distinguished s) :
    Function.Injective (forget x) := by
  rintro ⟨g,q,hq⟩ ⟨k,r,hr⟩ h
  induction q using Quotient.inductionOn with
  | _ s =>
    induction r using Quotient.inductionOn with
    | _ t =>
      change s.world.toClass = t.world.toClass at h
      change s.ordered = relabel g.val x at hq
      change t.ordered = relabel k.val x at hr
      have eq : normalizePerm g.val = normalizePerm k.val :=
        by_contra fun hn => Extra.distinct_correspondences (hd _ s hq) hq hr hn h
      have eg : g = k := by
        apply Subtype.ext
        funext i
        simpa only [normalizePerm,g.property,k.property,inv_one,mul_one] using congrFun eq i
      subst k
      have he := hq.trans hr.symm
      have ho : t.observation = s.observation := by
        funext j
        exact ((s.valid j).observation_eq_iff (t.valid j)).mpr
          ⟨1,fun i => (congrFun (congrFun he j) i).symm,fun σ hσ => Equiv.ext fun i =>
            (s.valid j).injective ((hσ i).symm.trans (congrFun (congrFun he j) i).symm)⟩
      obtain ⟨a,ha⟩ := ordered_equiv (by decide) (hd _ s hq t ho h) he
      exact congrArg (Sigma.mk g) (Subtype.ext (Eq.symm (Quotient.sound ⟨a,ha⟩)))

private theorem uniform_card {I : Type} [Fintype I] {B : I → Type} {d k : ℕ}
    (hd : d ≠ 0) (hb : ∀ i, Nat.card (B i) = d) (hk : Fintype.card I = k) :
    Nat.card (Sigma B) = d * k := by
  let h (i : I) : Finite (B i) := Nat.finite_of_card_ne_zero ((hb i).trans_ne hd)
  rw [Nat.card_sigma]
  simp only [hb,Finset.sum_const,Finset.card_univ,smul_eq_mul,hk]
  exact mul_comm _ _

private theorem lifts_card (x : Data)
    (hc : ∀ g : Orders, Nat.card (Degree.Fiber (relabel g.val x)) = 36) :
    Nat.card (Lifts x) = 36 * (Nat.factorial 9)^2 :=
  uniform_card (B := fun g : Orders => Degree.Fiber (relabel g.val x))
    (by decide) hc (card_correspondences 9 3 (by decide))

theorem nine_worlds :
    GenericOn (imageAtlas ℂ 9 (Fin 3)).topology
      {x | Nat.card (worlds x) = 36 * (Nat.factorial 9)^2} Set.univ := by
  let := (imageAtlas ℂ 9 (Fin 3)).topology
  have ir := isIrreducible_orderedData (F := ℂ) 9 (Fin 3)
  have hall := GenericOn.iInter ir fun g : Orders =>
    DegreeCount.generic_degree.preimage_of_dominant (continuous_relabel g.val)
      (Set.subset_univ _) (fun x _ => subset_closure ⟨relabel g.val⁻¹ x,trivial,by
        rw [← relabel_mul,inv_mul_cancel]; rfl⟩)
  apply (hall.inter ir (Extra.generic_distinguished (by decide) (by decide)
    (by decide) DegreeCount.dominant)).mono
  rintro x ⟨_,hc,hd⟩
  have card (g : Orders) : Nat.card (Degree.Fiber (relabel g.val x)) = 36 :=
    (Set.mem_iInter.mp hc g).2.2.2
  have h := (Nat.card_congr (Equiv.ofInjective (forget x) (forget_injective hd)).symm).trans
    (lifts_card x card)
  rwa [forget_range] at h

end Nine

/-- A single common renaming and a single projective transformation suffice. -/
theorem recover {s t : Scene F n (Fin m)} (hm : 1 ≤ m) (hu : Unique s)
    (ho : t.observation = s.observation) :
    s.world.toClass = t.world.toClass ∧ s.toClass.cameras = t.toClass.cameras ∧
    ∃! σ : LinePerm n, t.ordered = relabel (fun _ => σ) s.ordered ∧
      ∃ g : PGL(4,F), t = g • s.rename σ := by
  have h := hu t ho
  obtain ⟨g,σ,he⟩ := Scene.toClass_eq_iff.mp h
  have e : t.ordered = relabel (fun _ => σ) s.ordered := by
    rw [he,Scene.ordered_smul,Scene.ordered_rename]
  refine ⟨congrArg SceneClass.world h,congrArg SceneClass.cameras h,σ,⟨e,g,he⟩,?_⟩
  rintro τ ⟨ht,_⟩
  exact congrFun ((s.observation_eq_iff t).mp ho |>.unique ht e) ⟨0,hm⟩

def AllSubsets (F : Type) [Field F] (n m : ℕ) :=
  {x : Src F n m | ∀ (s : Scene F n (Fin m)), s.toSource = x →
    ∀ d : Fin (q n) ↪ Fin m, Unique (s.restrict d)}

theorem all_subsets [Infinite F] (hn : 6 ≤ n) (h : Prefix.Prescribed (Wins F n (q n))) :
    Prefix.Prescribed (AllSubsets F n m) := by
  have hg := GenericOn.iInter isIrreducible_validSet fun d : Fin (q n) ↪ Fin m =>
    generic_cut d ⟨0,by have := three_le hn; omega⟩ h
  apply hg.mono
  rintro _ ⟨_,hx⟩ s rfl d
  exact Set.mem_iInter.mp hx d (s.restrict d) rfl

theorem all_subsets_complex (hn : 6 ≤ n) : Prefix.Prescribed (AllSubsets ℂ n m) :=
  all_subsets hn (threshold hn)

theorem all_subsets_real (hn : 6 ≤ n) : Prefix.Prescribed (AllSubsets ℝ n m) :=
  all_subsets hn (real hn le_rfl)

end Unlabeled.Complete
