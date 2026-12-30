module

public import Unlabeled.BoundaryDimension
public import Unlabeled.ResidualChart
public import Unlabeled.Separating
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Tactic

@[expose] public noncomputable section
namespace Unlabeled.BoundarySimple
open Bundle Boundary BoundaryDimension Zariski Separating MvPolynomial Filter Module
open scoped Topology Classical Matrix LinearAlgebra.Projectivization

abbrev Point := Joint → ℂ
abbrev InputVec := NineVars → ℂ
abbrev ParamVec := ChartVars → ℂ
abbrev Out := Fin 9 → Fin 2 → ℂ
def π : NineVars ↪ Joint := ⟨Sum.inr,Sum.inr_injective⟩
abbrev Rest := {i : Joint // i ∉ Set.range π}
abbrev System := Rest → MvPolynomial Joint ℂ

theorem proj_poly : data (F := ℂ) = polyMap (fun i => X (π i)) := by
  ext; simp [data,polyMap,π]

theorem proj_dim (S : Set Point) : zdim (data '' S) ≤ zdim S := by
  rw [proj_poly]; exact zdim_image_polyMap_le _ _

theorem avoid_relation {T : Set Point} (hir : IsIrred T) (hd : zdim T ≤ 54)
    (P : MvPolynomial Joint ℂ) (hp : P ∉ vanishingIdeal ℂ T) :
    GenericIn {y | ∀ x ∈ T, data x = y → eval x P ≠ 0} Set.univ := by
  let D := {x ∈ T | eval x P = 0}
  have h : zdim D < 54 := by
    rcases D.eq_empty_or_nonempty with e|hne
    · simp [e,zdim_empty]
    exact lt_of_lt_of_le (zdim_lt_of_relation hir hne
      (fun x hx => subset_zClosure T hx.1) (mem_vanishingIdeal.mpr fun x hx => hx.2) hp) hd
  have h' : zdim (data '' D) < zdim (Set.univ : Set InputVec) := by
    simpa [zdim_univ,NineVars,ImageVar] using lt_of_le_of_lt (proj_dim _) h
  apply (genericIn_compl_of_zdim_lt h').mono
  exact fun y hy x hx he hz => hy.1 ⟨x,⟨hx,hz⟩,he⟩

def Sep (T : Set Point) (x : Point) : Prop :=
  ∃ P : System, (∀ i, P i ∈ vanishingIdeal ℂ T) ∧
    Function.Bijective (fderiv ℂ (separatingMap π P) x)

theorem generic_sep {T : Set Point} (hir : IsIrred T) (hd : zdim T ≤ 54) :
    GenericIn {y | ∀ x ∈ T, data x = y → Sep T x} Set.univ := by
  by_cases h : vanishingIdeal ℂ (data '' T) = ⊥
  · rw [proj_poly] at h
    obtain ⟨P,H,hP,hoff,hH,_,hdiag⟩ := exists_separating_system (π := π) hir
      (by simpa [NineVars,ImageVar] using hd) h
    apply (avoid_relation hir hd H hH).mono
    exact fun y hy x hx he => ⟨P,hP,bijective_fderiv_separatingMap hoff
      (hdiag x (hy.1 x hx he))⟩
  · obtain ⟨P,hP,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    refine ⟨P,by rw [vanishingIdeal_univ]; exact hne,?_⟩
    exact fun y _ hy x hx he => (hy (mem_vanishingIdeal.mp hP _ ⟨x,hx,he⟩)).elim

theorem generic_nesting {T U S : Set Point} (hir : IsIrred T) (hd : zdim T ≤ 54)
    (hs : T ⊆ S) (hu : U = S ∩ zClosure U) :
    GenericIn {y | ∀ x ∈ T, data x = y → x ∈ U → T ⊆ U} Set.univ := by
  by_cases e : T ⊆ U
  · exact (GenericIn.self Set.univ_nonempty).mono fun _ _ _ _ _ _ => e
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp e
  have hz'' : z ∉ zClosure U := fun h => hz' (hu.symm ▸ (show z ∈ S ∩ zClosure U from ⟨hs hz,h⟩))
  rw [mem_zClosure] at hz''
  push Not at hz''
  obtain ⟨P,hP,hne⟩ := hz''
  apply (avoid_relation hir hd P (notMem_vanishingIdeal.mpr ⟨z,hz,hne⟩)).mono
  exact fun y hy x hx he hxu => (hy.1 x hx he (mem_vanishingIdeal.mp hP x hxu)).elim

def LocalSep (S : Set Point) (x : Point) : Prop :=
  ∃ P : System, (∀ᶠ z in 𝓝 x, z ∈ S → ∀ i, eval z (P i) = 0) ∧
    Function.Bijective (fderiv ℂ (separatingMap π P) x)

theorem generic_localSep (S : Set Point) (hd : zdim S ≤ 54) :
    GenericIn {y | {x ∈ S | data x = y}.Finite ∧ ∀ x ∈ S, data x = y → LocalSep S x}
      Set.univ := by
  obtain ⟨C,hC,hr,he⟩ := exists_irred_cover S
  have := hC.to_subtype
  have hs (T : C) : T.val ⊆ S := fun x hx => (show x ∈ S ∩ zClosure T.val from
    (hr T T.property).2 ▸ hx).1
  have hd' (T : C) := (zdim_mono (hs T)).trans hd
  have hf : GenericIn {y | {x ∈ S | data x = y}.Finite} Set.univ := by
    have e : data (F := ℂ) = ratMap (fun i => X (π i)) (fun _ => 1) := by
      ext; simp [ratMap,data,π]
    rw [e]
    exact genericIn_finite_fiber (by simp) isIrred_univ (by simpa [zdim_univ,NineVars,ImageVar] using hd)
  have g := GenericIn.iInter isIrred_univ fun T : C =>
    GenericIn.inter isIrred_univ (generic_sep (hr T T.property).1 (hd' T))
      (GenericIn.iInter isIrred_univ fun U : C =>
        generic_nesting (hr T T.property).1 (hd' T) (hs T) (hr U U.property).2)
  apply (GenericIn.inter isIrred_univ hf g).mono
  rintro y ⟨⟨hy,hg⟩,_⟩
  refine ⟨hy,fun x hx hxy => ?_⟩
  obtain ⟨T,hT,hxT⟩ := Set.mem_sUnion.mp (he ▸ hx : x ∈ ⋃₀ C)
  obtain ⟨P,hP,hbij⟩ := (Set.mem_iInter.mp hg ⟨T,hT⟩).1 x hxT hxy
  refine ⟨P,?_,hbij⟩
  have near (U : C) : ∀ᶠ z in 𝓝 x, z ∈ U.val → z ∈ T := by
    by_cases hu : x ∈ U.val
    · exact Eventually.of_forall fun _ hz => Set.mem_iInter.mp (Set.mem_iInter.mp hg U).2
        ⟨T,hT⟩ x hu hxy hxT hz
    have hn : x ∉ zClosure U.val := fun h => hu (by
      rw [(hr U U.property).2]; exact ⟨hx,h⟩)
    rw [mem_zClosure] at hn
    push Not at hn
    obtain ⟨Q,hQ,hne⟩ := hn
    filter_upwards [(OpenBox.isOpen_setOf_eval_ne_zero Q).mem_nhds hne] with z hz hu'
    exact (hz (mem_vanishingIdeal.mp hQ z hu')).elim
  filter_upwards [eventually_all.mpr near] with z hz hzS i
  obtain ⟨U,hU,hzU⟩ := Set.mem_sUnion.mp (he ▸ hzS : z ∈ ⋃₀ C)
  exact mem_vanishingIdeal.mp (hP i) z (hz ⟨U,hU⟩ hzU)


def linearPart : Point →L[ℂ] (NineVars ⊕ Rest → ℂ) :=
  ContinuousLinearMap.pi (Sum.elim (fun i => ContinuousLinearMap.proj (π i)) (fun _ => 0))

/-- The implicit chart has tangent map the inclusion of the whole kernel.
The separating equations hold on its germ, not merely at its center. -/
theorem local_inj {S : Set Point} {x : Point} (hs : LocalSep S x)
    {R : Point → Out} {D : Point →L[ℂ] Out} (hd : HasStrictFDerivAt R D x)
    (sur : D.range = ⊤) (near : ∀ᶠ z in 𝓝 x, R z = R x → z ∈ S)
    {v : Point} (hv : D v = 0) (hz : data v = 0) : v = 0 := by
  obtain ⟨P,hP,hbij⟩ := hs
  let g := hd.implicitFunction R D sur (R x)
  have hg : HasFDerivAt g D.ker.subtypeL 0 := (hd.to_implicitFunction sur).hasFDerivAt
  have he : g 0 = x := hd.implicitFunction_apply_image sur
  have ht : Tendsto g (𝓝 0) (𝓝 x) := he ▸ hg.continuousAt
  have hu : Tendsto (fun w : D.ker => (R x,w)) (𝓝 0) (𝓝 (R x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have eq : separatingMap π P ∘ g =ᶠ[𝓝 0] linearPart ∘ g := by
    filter_upwards [hu.eventually (hd.map_implicitFunction_eq sur),ht.eventually near,
      ht.eventually hP] with w hw hn hp
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact hp (hn hw) i
  have hl := (hasStrictFDerivAt_separatingMap π P x).hasFDerivAt
  rw [← he] at hl
  have de := ((hl.comp 0 hg).congr_of_eventuallyEq eq.symm).unique
    (linearPart.hasFDerivAt.comp 0 hg)
  rw [he] at de
  apply hbij.1
  rw [map_zero]
  have hh : fderiv ℂ (separatingMap π P) x v = linearPart v :=
    DFunLike.congr_fun de (⟨v,hv⟩ : D.ker)
  rw [hh]
  ext (i|i)
  · exact congrFun hz i
  · rfl

variable (c : Pivot)
def total (w : Point) : Out := fun i => project (tgt i w) 0 (value c i w)
def fixed (u : InputVec) (s : ParamVec) := total c (Sum.elim s u)

theorem total_zero (w : Point) : total c w = 0 ↔ rows c w := by
  rw [funext_iff]
  exact forall_congr' fun i => project_zero (homog_same (0 : Fin 3) _) _

theorem total_strict (w : Point) :
    HasStrictFDerivAt (total c) (fderiv ℂ (total c) w) w := by
  have ex (i : Fin 9) (j : Fin 2) : ∃ L : Point →L[ℂ] ℂ,
      HasStrictFDerivAt (fun x => total c x i j) L w := by
    obtain ⟨P,hP⟩ := (polValue (F := ℂ) c i ((0 : Fin 3).succAbove j)).sub
      ((polTgt i ((0 : Fin 3).succAbove j)).mul (polValue c i 0))
    have e : (fun x => total c x i j) = fun x => eval x P := funext fun x => (hP x).symm
    rw [e]
    exact ⟨_,hasStrictFDerivAt_eval P w⟩
  choose L hL using ex
  have h : HasStrictFDerivAt (total c)
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi (L i)) w :=
    hasStrictFDerivAt_pi.mpr fun i => hasStrictFDerivAt_pi.mpr (hL i)
  rwa [← h.hasFDerivAt.fderiv] at h

def delta (u v t : Tracks ℂ) : Point := Sum.elim 0 fun j =>
  ![u,v,t] j.1 j.2.1 ((0 : Fin 3).succAbove j.2.2)

theorem shifted (w : Point) (u v t : Tracks ℂ)
    (h : ∀ i, u i 0 = 0 ∧ v i 0 = 0 ∧ t i 0 = 0) (s : ℂ) (i : Fin 9) :
    total c (w + s • delta u v t) i =
      equations (leftRow c (par w)) (rightRow c (par w))
        (img i false w + s • u i) (img i true w + s • v i) (tgt i w + s • t i) 0
        (sectionF c (par w)) := by
  let z := w + s • delta u v t
  have he : par z = par w := by ext; simp [par,z,delta]
  have hx : img i false z = img i false w + s • u i := by
    apply funext
    refine (Fin.forall_iff_succAbove (0 : Fin 3)).mpr ⟨?_,?_⟩
    · simp [img,pairRow,(h i).1]
    · intro j; simp [img,pairRow,pair,block,slot,z,delta,-Fin.succAbove_zero,-Fin.zero_succAbove]
  have hy : img i true z = img i true w + s • v i := by
    apply funext
    refine (Fin.forall_iff_succAbove (0 : Fin 3)).mpr ⟨?_,?_⟩
    · simp [img,pairRow,(h i).2.1]
    · intro j; simp [img,pairRow,pair,block,slot,z,delta,-Fin.succAbove_zero,-Fin.zero_succAbove]
  have hz : tgt i z = tgt i w + s • t i := by
    apply funext
    refine (Fin.forall_iff_succAbove (0 : Fin 3)).mpr ⟨?_,?_⟩
    · simp [tgt,third,(h i).2.2]
    · intro j; simp [tgt,third,block,slot,z,delta,-Fin.succAbove_zero,-Fin.zero_succAbove]
  change project (tgt i z) 0 (evaluate (img i false z) (img i true z) (raw c (par z))) = _
  rw [he,hx,hy,hz]; rfl

theorem total_surj (w : Point) (hw : rows c w) (ho : ∀ i, Transverse (leftRow c (par w)) (rightRow c (par w)) (img i false w) (img i true w) (tgt i w) (sectionF c (par w))) :
    (fderiv ℂ (total c) w).range = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro a
  have hn : leftRow c (par w) ≠ 0 := fun e => one_ne_zero
    ((homog_same c.1 _).symm.trans (congrFun e c.1))
  have hm : rightRow c (par w) ≠ 0 := fun e => one_ne_zero
    ((homog_same c.2.1 _).symm.trans (congrFun e c.2.1))
  obtain ⟨u,v,t,b,h⟩ := all_input_directions (x := fun i => img i false w)
    (y := fun i => img i true w) (z := fun i => tgt i w) (f := sectionF c (par w))
    (i := fun _ => 0) (j := fun _ => 0) (p := fun _ => 0) hn hm
    (fun _ => by simp [img,pairRow]) (fun _ => by simp [img,pairRow]) (fun _ => by simp [tgt,third])
    (fun i => congrFun ((total_zero c w).mpr hw) i)
    ho a
  let d := delta u v t
  have e : total c ∘ (fun s : ℂ => w + s • d) = fun s : ℂ => s • a + s^2 • b := by
    ext s i j
    exact congrFun ((shifted c w u v t (fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1⟩) s i).trans
      ((h i).2.2.2 s)) j
  have hl : HasDerivAt (fun s : ℂ => w + s • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const d).const_add w
  have hd := (total_strict c w).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  rw [e] at hd
  refine ⟨d,hd.unique ?_⟩
  simpa [Pi.add_def] using (((hasDerivAt_id' (0 : ℂ)).smul_const a).add
    (((hasDerivAt_id' (0 : ℂ)).pow 2).smul_const b))


def baseInput (u : InputVec) : Input ℂ := (imageAtlas ℂ 9 (Fin 3)).chart (fun _ _ => 0) u
def NiceInput (u : InputVec) :=
  RegularInput (baseInput u) ∧ ∀ p ∈ zeros (baseInput u), AtZero (baseInput u) p

theorem generic_nice : GenericIn {u | NiceInput u} Set.univ :=
  (imageAtlas ℂ 9 (Fin 3)).genericIn_preimage_chart (fun _ _ => 0)
    (isIrreducible_orderedData 9 (Fin 3)) ⟨0,trivial⟩ generic_boundary

theorem in_zeros (w : Point) :
    mChart c (par w) ∈ zeros (chartInput w) ↔ rows c w := by
  rw [rows_iff]
  obtain ⟨_,_,t,_,_,ht⟩ := chart_scales c (par w)
  constructor
  · intro h i
    obtain ⟨a,ha⟩ := h.2 i
    rw [ht,map_smul] at ha
    exact ⟨t.val⁻¹*a,by rw [mul_smul,← ha,inv_smul_smul₀ t.ne_zero]⟩
  · intro h
    refine ⟨mChart_mem _ _,fun i => ?_⟩
    obtain ⟨a,ha⟩ := h i
    exact ⟨t.val*a,by rw [ht,map_smul,ha,mul_smul]⟩

theorem surj_nice (w : Point) (h : NiceInput (data w)) (hw : rows c w) :
    (fderiv ℂ (total c) w).range = ⊤ := by
  apply total_surj c w hw
  have hp := h.2 _ ((in_zeros c w).mpr hw)
  have hn : leftRow c (par w) ≠ 0 := fun e => one_ne_zero
    ((homog_same c.1 _).symm.trans (congrFun e c.1))
  have hm : rightRow c (par w) ≠ 0 := fun e => one_ne_zero
    ((homog_same c.2.1 _).symm.trans (congrFun e c.2.1))
  intro i
  have hz : tgt i w ≠ 0 := fun e => one_ne_zero
    ((homog_same (0 : Fin 3) (w ∘ block i ∘ Sum.inr)).symm.trans (congrFun e 0))
  exact AtZero.transverse_mk (f := sectionF c (par w)) (h := chartInput w)
    hn hm (raw_ne c (par w)) hp i (pairRow_ne _ _ _) (pairRow_ne _ _ _) hz rfl rfl rfl

theorem incidence_dim {S : Set Point} (hc : IsPolyConstructible S)
    (ha : ∀ w ∈ S, Allowed c w) : zdim S ≤ 54 := by
  have hd : zdim (par '' S) ≤ 18 := (zdim_le_card _).trans (by simp [ChartVars])
  refine le_trans (fiber_bound hc Sum.inl hd (b := ∑ _ : Fin 9, (4 : ℕ)) ?_) (by simp)
  intro y
  refine blocks Finset.univ block (fun _ => 4) (hc.inter (fix_constructible Sum.inl y)) ?_ ?_
  · intro i _
    by_cases hy : y ∈ par '' S
    · obtain ⟨x,hx,rfl⟩ := hy
      apply track_bound (fun _ => 0) 0 (ha x hx).1
      rintro _ ⟨z,⟨hz,he⟩,rfl⟩
      change par z = par x at he
      rw [← he]
      exact (ha z hz).2 i
    ·
      apply le_trans (b := 0) _ (by decide)
      apply le_of_eq; apply zdim_of_finite; apply Set.finite_empty.subset
      rintro _ ⟨x,hx,rfl⟩; exact (hy ⟨x,hx⟩).elim
  · intro x hx z hz eq
    funext j
    rcases j with j|⟨j,i,k⟩
    · exact congrFun (hx.2.trans hz.2.symm) j
    · have h := eq i (Finset.mem_univ _)
      fin_cases j
      · exact congrFun h (.inl (false,k))
      · exact congrFun h (.inl (true,k))
      · exact congrFun h (.inr k)

def injectParam : ParamVec →L[ℂ] Point :=
  ContinuousLinearMap.pi (Sum.elim (fun i => ContinuousLinearMap.proj i) (fun _ => 0))

theorem fixed_deriv (u : InputVec) (s : ParamVec) :
    HasFDerivAt (fixed c u) ((fderiv ℂ (total c) (Sum.elim s u)).comp injectParam) s := by
  have hi : HasFDerivAt (fun z : ParamVec => Sum.elim z u) injectParam s := by
    have e : (fun z : ParamVec => Sum.elim z u) = fun z => injectParam z + Sum.elim (0 : ParamVec) u := by
      ext z (i|i) <;> simp [injectParam]
    rw [e]
    exact injectParam.hasFDerivAt.add_const _
  exact (total_strict c _).hasFDerivAt.comp s hi

def Simple (u : InputVec) :=
  {s | fixed c u s = 0}.Finite ∧ ∀ s, fixed c u s = 0 →
    Function.Bijective (fderiv ℂ (fixed c u) s)

theorem generic_simple : GenericIn {u | Simple c u} Set.univ := by
  obtain ⟨P,hP,hg⟩ := generic_nice
  let S := {w : Point | eval (data w) P ≠ 0} ∩ {w | rows c w}
  have hc : IsPolyConstructible S :=
    ((IsPolyConstructible.setOf_ne_zero P).preimage_comp Sum.inr).inter (rows_constructible c)
  have hd := incidence_dim c hc (fun w hw =>
    allowed_of_regular c w (hg _ trivial hw.1).1 hw.2)
  apply (GenericIn.inter isIrred_univ (GenericIn.of_notMem hP) (generic_localSep S hd)).mono
  rintro u ⟨⟨hu,hf,hl⟩,_⟩
  have hw (s) (hs : fixed c u s = 0) : Sum.elim s u ∈ S :=
    ⟨hu,(total_zero c _).mp hs⟩
  constructor
  · apply (hf.image par).subset
    intro s hs
    exact ⟨Sum.elim s u,⟨hw s hs,rfl⟩,rfl⟩
  intro s hs
  let w : Point := Sum.elim s u
  have hD := total_strict c w
  have near : ∀ᶠ z in 𝓝 w, total c z = total c w → z ∈ S := by
    have ht : Continuous (data (F := ℂ)) := continuous_pi fun j => continuous_apply (Sum.inr j : Joint)
    filter_upwards [((OpenBox.isOpen_setOf_eval_ne_zero P).preimage ht).mem_nhds
      (show w ∈ data ⁻¹' {u | eval u P ≠ 0} from hu)] with z hz he
    exact ⟨hz,(total_zero c z).mp (he.trans hs)⟩
  have sur := surj_nice c w (hg _ trivial hu) (hw s hs).2
  have hi : Function.Injective (fderiv ℂ (fixed c u) s).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [(fixed_deriv c u s).fderiv] at hv
    have he := local_inj (hl w (hw s hs) rfl) hD sur near (v := injectParam v) hv rfl
    exact funext fun i => congrFun he (.inl i)
  have he : finrank ℂ ParamVec = finrank ℂ Out := by
    simp [ParamVec,ChartVars,Out,finrank_pi_fintype]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩


open ResidualSystem.Restricted Projectivization

def xs (u : InputVec) : Tracks ℂ := fun i => homog 0 fun j => u (0,i,j)
def ys (u : InputVec) : Tracks ℂ := fun i => homog 0 fun j => u (1,i,j)
def zs (u : InputVec) : Tracks ℂ := fun i => homog 0 fun j => u (2,i,j)
abbrev piv : Fin 9 → Fin 3 := fun _ => 0

variable (u : InputVec)
theorem reps (i : Fin 9) :
    ∃ a b d : ℂˣ, a.val • xs u i = (baseInput u 0 i).rep ∧
      b.val • ys u i = (baseInput u 1 i).rep ∧ d.val • zs u i = (baseInput u 2 i).rep :=
  scales (Sum.elim (0 : ParamVec) u) i

def full : Ambient ℂ →ₗ[ℂ] Out :=
  LinearMap.pi fun i => (project (zs u i) 0).comp (evaluate (xs u i) (ys u i))

theorem full_iff (T : Ambient ℂ) : full u T = 0 ↔ Satisfies (baseInput u) T := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  obtain ⟨a,b,d,ha,hb,hd⟩ := reps u i
  change project (zs u i) 0 (evaluate (xs u i) (ys u i) T) = 0 ↔
    ∃ s : ℂ, evaluate (baseInput u 0 i).rep (baseInput u 1 i).rep T = s • (baseInput u 2 i).rep
  rw [project_zero (by simp [zs]),← ha,← hb,← hd,eval_scale]
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨a.val*b.val*s/d.val,by rw [hs,smul_smul,smul_smul,div_mul_cancel₀ _ d.ne_zero]⟩
  · rintro ⟨s,hs⟩
    exact ⟨(a.val*b.val)⁻¹*(s*d.val),by
      rw [mul_smul,mul_smul,← hs,inv_smul_smul₀ (mul_ne_zero a.ne_zero b.ne_zero)]⟩

theorem stratum_iff {J : Finset (Fin 9)} {q r : Row ℂ} {T : Ambient ℂ}
    (hq : q ≠ 0) (hr : r ≠ 0) (ht : T ≠ 0) :
    (mk ℂ q hq,mk ℂ r hr,mk ℂ T ht) ∈ stratum (baseInput u) J ↔
    (∀ l, T l ∈ W q r) ∧ full u T = 0 ∧
      (∀ i ∈ J, q ⬝ᵥ xs u i = 0) ∧ (∀ i ∈ J, r ⬝ᵥ ys u i = 0) := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep q hq (K := ℂ)
  obtain ⟨b,hb⟩ := exists_smul_eq_mk_rep r hr (K := ℂ)
  obtain ⟨d,hd⟩ := exists_smul_eq_mk_rep T ht (K := ℂ)
  have he (i) : Boundary.base (baseInput u) i (mk ℂ q hq,mk ℂ r hr,mk ℂ T ht) ↔
      q ⬝ᵥ xs u i = 0 ∧ r ⬝ᵥ ys u i = 0 := by
    obtain ⟨l,m,_,hl,hm,_⟩ := reps u i
    unfold Boundary.base
    dsimp only
    rw [← ha,← hb,← hl,← hm]
    simp [Units.smul_def,smul_dotProduct,dotProduct_smul,a.ne_zero,b.ne_zero,l.ne_zero,m.ne_zero]
  change (_ ∧ Satisfies (baseInput u) (mk ℂ T ht).rep) ∧ _ ↔ _
  rw [mem_M hq hr ht,← full_iff,← hd,Units.smul_def,map_smul]
  simp only [he,smul_eq_zero,d.ne_zero,false_or,forall_and,and_assoc]

variable {k : ℕ} {J : Finset (Fin 9)}

theorem row_inj {x : Tracks ℂ} (e : Param k J x) : Function.Injective (ResidualChart.row e) := by
  intro v w h
  apply e.injective
  apply Subtype.ext
  apply LinearMap.ext
  intro t
  rw [← Bundle.row_apply,← Bundle.row_apply (e w).val]
  exact congrArg (fun a => a ⬝ᵥ t) h

theorem row_range {x : Tracks ℂ} (e : Param k J x) (q : Row ℂ) (h : ∀ i ∈ J, q ⬝ᵥ x i = 0) :
    ∃ v, ResidualChart.row e v = q := by
  let L := dotProductBilin ℂ ℂ q
  have he : rowOf L = q := by ext; simp [rowOf,L]
  have hl : L ∈ baseRows J x := (baseRows_iff _ _ _).mpr (he.symm ▸ h)
  obtain ⟨v,hv⟩ := e.surjective ⟨L,hl⟩
  exact ⟨v,by change rowOf (e v).val = q; rw [hv]; exact he⟩

def baseMap {x : Tracks ℂ} (e : Param k J x) := Projectivization.map (ResidualChart.row e) (row_inj e)

theorem baseMap_rep {x : Tracks ℂ} (e : Param k J x) (p : ℙ ℂ (ResidualChart.Vec k)) :
    baseMap e p = mk ℂ (ResidualChart.row e p.rep) (fun h =>
      p.rep_ne_zero (row_inj e (h.trans (map_zero _).symm))) := by
  exact (congrArg (baseMap e) p.mk_rep.symm).trans (map_mk _ _ _ _)

theorem baseMap_surj {x : Tracks ℂ} (e : Param k J x) (p : ImageLine ℂ)
    (h : ∀ i ∈ J, p.rep ⬝ᵥ x i = 0) : ∃ a, baseMap e a = p := by
  obtain ⟨v,hv⟩ := row_range e p.rep h
  have hn : v ≠ 0 := by rintro rfl; rw [map_zero] at hv; exact p.rep_ne_zero hv.symm
  refine ⟨mk ℂ v hn,?_⟩
  rw [baseMap,map_mk]
  exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by rw [one_smul,hv]⟩ |>.trans p.mk_rep

variable (e : Param k J (xs u)) (f : Param k J (ys u))
abbrev Z := ZeroSet e f (zs u) piv

def inc (a : ProductBase k) : Space e f (zs u) piv a →ₗ[ℂ] Ambient ℂ :=
  (includeE _ _).comp (solution e f (zs u) piv (point a)).subtype

theorem inc_inj (a : ProductBase k) : Function.Injective (inc u e f a) :=
  (includeE_injective _ _).comp Subtype.val_injective

def toTriple (w : Z u e f) : Triple ℂ :=
  (baseMap e w.1.1,baseMap f w.1.2,Projectivization.map (inc u e f w.1) (inc_inj u e f w.1) w.2)

theorem triple_inj : Function.Injective (toTriple u e f) := by
  rintro ⟨a,v⟩ ⟨b,w⟩ h
  have he : a = b := Prod.ext
    (Projectivization.map_injective _ (row_inj e) (congrArg Prod.fst h))
    (Projectivization.map_injective _ (row_inj f) (congrArg (fun p => p.2.1) h))
  subst b
  have hv : v = w := Projectivization.map_injective _ (inc_inj u e f a)
    (congrArg (fun p => p.2.2) h)
  rw [hv]

theorem triple_mem (w : Z u e f) : toTriple u e f w ∈ stratum (baseInput u) J := by
  obtain ⟨a,v⟩ := w
  induction v using Projectivization.ind with
  | h g hg =>
    simp only [toTriple,baseMap_rep,map_mk]
    rw [stratum_iff]
    exact ⟨fun l => (g.val l).property,g.property,(baseRows_iff _ _ _).mp (e a.1.rep).property,
      (baseRows_iff _ _ _).mp (f a.2.rep).property⟩

theorem triple_surj (p : Triple ℂ) (hp : p ∈ stratum (baseInput u) J) :
    ∃ w, toTriple u e f w = p := by
  obtain ⟨l,r,t⟩ := p
  have hh := (stratum_iff u (J := J) l.rep_ne_zero r.rep_ne_zero t.rep_ne_zero).mp
    (by simpa only [mk_rep] using hp)
  obtain ⟨a,ha⟩ := baseMap_surj e l hh.2.2.1
  obtain ⟨b,hb⟩ := baseMap_surj f r hh.2.2.2
  subst l; subst r
  rw [baseMap_rep,baseMap_rep] at hp
  have hm := (stratum_iff u (J := J) (q := ResidualChart.row e a.rep) (r := ResidualChart.row f b.rep)
    (fun h => a.rep_ne_zero (row_inj e (h.trans (map_zero _).symm)))
    (fun h => b.rep_ne_zero (row_inj f (h.trans (map_zero _).symm))) t.rep_ne_zero).mp
    (by simpa only [mk_rep] using hp)
  let g : Space e f (zs u) piv (a,b) := ⟨fun i => ⟨t.rep i,hm.1 i⟩,hm.2.1⟩
  have hg : g ≠ 0 := fun h => t.rep_ne_zero (show inc u e f (a,b) g = 0 by rw [h,map_zero])
  refine ⟨⟨(a,b),mk ℂ g hg⟩,?_⟩
  simp only [toTriple,map_mk]
  exact Prod.ext rfl (Prod.ext rfl t.mk_rep)

def stratumEquiv : Z u e f ≃ ↥(stratum (baseInput u) J) :=
  Equiv.ofBijective (fun w => ⟨_,triple_mem u e f w⟩)
    ⟨fun _ _ h => triple_inj u e f (congrArg Subtype.val h),fun p => by
      obtain ⟨w,hw⟩ := triple_surj u e f _ p.property
      exact ⟨w,Subtype.ext hw⟩⟩


section Restrict
open ResidualChart
variable (a : Chart k) (h : J.card ≤ 2)

def push (v : Vars k) : ParamVec :=
  Sum.elim (drop a.2.2.1 (row e (ResidualChart.left a v)))
    (Sum.elim (drop a.2.2.2.1 (row f (ResidualChart.right a v))) v.2.2)

theorem push_rows {v : Vars k} (hv : ResidualChart.Good e f a v) :
    leftRow a.2.2 (push u e f a v) = normAt a.2.2.1 (row e (ResidualChart.left a v)) ∧
    rightRow a.2.2 (push u e f a v) = normAt a.2.2.2.1 (row f (ResidualChart.right a v)) :=
  ⟨restore _ _ hv.1,restore _ _ hv.2⟩

theorem push_raw {v : Vars k} (hv : ResidualChart.Good e f a v) :
    raw a.2.2 (push u e f a v) = (decode e f a v).2.2 := by
  unfold raw
  rw [(push_rows u e f a hv).1,(push_rows u e f a hv).2]
  rfl

theorem diff_push {v : Vars k} (hv : ResidualChart.Good e f a v) :
    DifferentiableAt ℂ (push u e f a) v := by
  have l := diff_drop a.2.2.1 (diff_linear (row e) (diff_left a)) hv.1
  have r := diff_drop a.2.2.2.1 (diff_linear (row f) (diff_right a)) hv.2
  refine differentiableAt_pi.mpr ?_
  rintro (i|i|i)
  · exact differentiableAt_pi.mp l i
  · exact differentiableAt_pi.mp r i
  · exact differentiableAt_pi.mp differentiableAt_id.snd.snd i

theorem push_inj {v : Vars k} (hv : ResidualChart.Good e f a v) :
    Function.Injective (fderiv ℂ (push u e f a) v) := by
  obtain ⟨L,hL⟩ := (row e).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (row_inj e))
  obtain ⟨R,hR⟩ := (row f).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (row_inj f))
  let g (s : ParamVec) : Vars k :=
    (drop a.1 (L (leftRow a.2.2 s)),drop a.2.1 (R (rightRow a.2.2 s)),
      fun i => s (.inr (.inr i)))
  have el (w) (hw : ResidualChart.Good e f a w) :
      L (leftRow a.2.2 (push u e f a w)) =
        (row e (ResidualChart.left a w) a.2.2.1)⁻¹ • ResidualChart.left a w := by
    rw [(push_rows u e f a hw).1,normAt,map_smul]
    exact congrArg (_ • ·) (LinearMap.congr_fun hL _)
  have er (w) (hw : ResidualChart.Good e f a w) :
      R (rightRow a.2.2 (push u e f a w)) =
        (row f (ResidualChart.right a w) a.2.2.2.1)⁻¹ • ResidualChart.right a w := by
    rw [(push_rows u e f a hw).2,normAt,map_smul]
    exact congrArg (_ • ·) (LinearMap.congr_fun hR _)
  have he : g ∘ push u e f a =ᶠ[𝓝 v] id := by
    filter_upwards [(good_open e f a).mem_nhds hv] with w hw
    simp only [Function.comp_apply,g,el w hw,er w hw,drop,normAt_smul _ _ (inv_ne_zero hw.1),
      normAt_smul _ _ (inv_ne_zero hw.2)]
    exact Prod.ext (drop_homog _ _) (Prod.ext (drop_homog _ _) rfl)
  have dl : DifferentiableAt ℂ (leftRow a.2.2) (push u e f a v) :=
    diff_homog a.2.2.1 (g := fun s : ParamVec => s ∘ Sum.inl) (differentiableAt_pi.mpr fun i => differentiableAt_apply _ _)
  have dr : DifferentiableAt ℂ (rightRow a.2.2) (push u e f a v) :=
    diff_homog a.2.2.2.1 (g := fun s : ParamVec => fun i => s (.inr (.inl i))) (differentiableAt_pi.mpr fun i => differentiableAt_apply _ _)
  have dg : DifferentiableAt ℂ g (push u e f a v) := by
    refine (diff_drop a.1 (diff_linear L dl) ?_).prodMk
      ((diff_drop a.2.1 (diff_linear R dr) ?_).prodMk
        (differentiableAt_pi.mpr fun i => differentiableAt_apply _ _))
    · rw [el v hv]; simpa [ResidualChart.left] using hv.1
    · rw [er v hv]; simpa [ResidualChart.right] using hv.2
  have H := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ dg (diff_push u e f a hv),fderiv_id] at H
  exact Function.LeftInverse.injective (g := fderiv ℂ g (push u e f a v))
    fun w => DFunLike.congr_fun H w

def insertRows (h : J.card ≤ 2) : Output J →ₗ[ℂ] Out :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    if hi : i ∈ J then 0 else LinearMap.proj ((ResidualSystem.numbering J h).symm (⟨i,hi⟩,j))

theorem embed_eq {v : Vars k} (hv : ResidualChart.Good e f a v) :
    fixed a.2.2 u (push u e f a v) =
      insertRows h (residual e f a (zs u) piv h v) := by
  change full u (raw a.2.2 (push u e f a v)) = _
  rw [push_raw u e f a hv]
  ext i j
  by_cases hi : i ∈ J
  · have hx := (baseRows_iff _ _ _).mp (e (ResidualChart.left a v)).property i hi
    have hy := (baseRows_iff _ _ _).mp (f (ResidualChart.right a v)).property i hi
    let g := fun l => (⟨_,decode_space e f a hv l⟩ :
      ↥(W (row e (ResidualChart.left a v)) (row f (ResidualChart.right a v))))
    have hz := sectionMap_base hx hy (zs u i) 0 g
    exact (congrFun hz j).trans (by simp [insertRows,hi])
  · simp only [insertRows,LinearMap.pi_apply,dite_eq_right hi,LinearMap.proj_apply,
      ResidualChart.residual,ResidualChart.rows,Equiv.apply_symm_apply]
    rfl

theorem derivative_square {v : Vars k} (hv : ResidualChart.Good e f a v) (d : Vars k) :
    fderiv ℂ (fixed a.2.2 u) (push u e f a v) (fderiv ℂ (push u e f a) v d) =
      insertRows h (fderiv ℂ (ResidualChart.residual e f a (zs u) piv h) v d) := by
  have H : fixed a.2.2 u ∘ push u e f a =ᶠ[𝓝 v]
      (insertRows h).toContinuousLinearMap ∘ ResidualChart.residual e f a (zs u) piv h := by
    filter_upwards [(good_open e f a).mem_nhds hv] with w hw
    exact embed_eq u e f a h hw
  have E := H.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (fixed_deriv _ _ _).differentiableAt (diff_push u e f a hv),
    fderiv_comp _ (insertRows h).toContinuousLinearMap.differentiableAt
      (hasFDerivAt_residual e f a (zs u) piv h hv).differentiableAt,
    ContinuousLinearMap.fderiv] at E
  exact DFunLike.congr_fun E d

theorem restricted_bij {v : Vars k} (hv : ResidualChart.Good e f a v)
    (hz : residual e f a (zs u) piv h v = 0) (hs : Simple a.2.2 u)
    (hk : k = 2-J.card) :
    Function.Bijective (fderiv ℂ (residual e f a (zs u) piv h) v) := by
  have hs' := (hs.2 (push u e f a v) (by rw [embed_eq u e f a h hv,hz,map_zero])).1
  have hi : Function.Injective (fderiv ℂ (residual e f a (zs u) piv h) v).toLinearMap := by
    intro x y he
    apply push_inj u e f a hv
    apply hs'
    rw [derivative_square u e f a h hv,derivative_square u e f a h hv]
    exact congrArg (insertRows h) he
  have dim : finrank ℂ (Vars k) = finrank ℂ (Output J) := by
    simp [Vars,Output,finrank_prod,hk]; omega
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi⟩

end Restrict

def Uniform (u : InputVec) : Prop := NiceInput u ∧ ∀ c, Simple c u

theorem generic_uniform : GenericIn {v | Uniform v} Set.univ := by
  apply (GenericIn.inter isIrred_univ generic_nice
    (GenericIn.iInter isIrred_univ generic_simple)).mono
  exact fun _ h => ⟨h.1.1,Set.mem_iInter.mp h.1.2⟩

theorem fixed_iff (s : ParamVec) : fixed c u s = 0 ↔ mChart c s ∈ zeros (baseInput u) :=
  (total_zero c (Sum.elim s u)).trans (in_zeros c _).symm

theorem finite_zeros (hu : Uniform u) : (zeros (baseInput u)).Finite := by
  apply (Set.finite_iUnion (fun c => (hu.2 c).1.image (mChart c))).subset
  intro p hp
  obtain ⟨b,x,rfl⟩ := mChart_cover p hp.1
  exact Set.mem_iUnion.mpr ⟨b,x,(fixed_iff b u x).mpr hp,rfl⟩

theorem restricted_finite_simple (h : J.card ≤ 2) (hk : k = 2-J.card) (hu : Uniform u) :
    ResidualChart.FiniteSimple e f (zs u) piv h := by
  have hs : (stratum (baseInput u) J).Finite := (finite_zeros u hu).subset fun _ hx => hx.1
  have := hs.to_subtype
  refine ⟨Finite.of_injective _ (stratumEquiv u e f).injective,?_⟩
  intro w a ha
  exact restricted_bij u e f a h (ResidualChart.good_encode e f a ha)
    (ResidualChart.zero_encode e f a (zs u) piv h w ha) (hu.2 _) hk

theorem indep_two (x : Tracks ℂ) (hn : ∀ i, x i ≠ 0)
    (hi : Function.Injective fun i => mk ℂ (x i) (hn i)) (h : J.card ≤ 2) :
    LinearIndependent ℂ (fun i : ↥J => x i) := by
  by_cases hj : J.card ≤ 1
  · have := Finset.card_le_one_iff_subsingleton_coe.mp hj
    exact (linearIndependent_subsingleton_index_iff _).mpr fun i => hn i
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (show J.card = 2 by omega)
  change LinearIndepOn ℂ x (↑({i,j} : Finset (Fin 9)) : Set (Fin 9))
  rw [Finset.coe_insert,Finset.coe_singleton,linearIndepOn_pair_iff _ hij (hn i)]
  intro r he
  exact hij (hi ((mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨r,he⟩).symm)

theorem independent_x (hu : Uniform u) (h : J.card ≤ 2) :
    LinearIndependent ℂ (fun i : ↥J => xs u i) := by
  have hn (i) : xs u i ≠ 0 := fun e => one_ne_zero
    ((show xs u i 0 = 1 by simp [xs]).symm.trans (congrFun e 0))
  exact indep_two _ hn (hu.1.1.1 0).1 h

theorem independent_y (hu : Uniform u) (h : J.card ≤ 2) :
    LinearIndependent ℂ (fun i : ↥J => ys u i) := by
  have hn (i) : ys u i ≠ 0 := fun e => one_ne_zero
    ((show ys u i 0 = 1 by simp [ys]).symm.trans (congrFun e 0))
  exact indep_two _ hn (hu.1.1.1 1).1 h

def AllRestrictions (v : InputVec) :=
  ∀ (J : Finset (Fin 9)) (h : J.card ≤ 2),
    LinearIndependent ℂ (fun i : ↥J => xs v i) ∧
    LinearIndependent ℂ (fun i : ↥J => ys v i) ∧
    ∀ (e : Param (2-J.card) J (xs v)) (f : Param (2-J.card) J (ys v)),
      ResidualChart.FiniteSimple e f (zs v) piv h ∧
      Nonempty (Z v e f ≃ ↥(stratum (baseInput v) J))

theorem all_restrictions (hu : Uniform u) : AllRestrictions u :=
  fun _ h => ⟨independent_x u hu h,independent_y u hu h,fun e f =>
    ⟨restricted_finite_simple u e f h rfl hu,⟨stratumEquiv u e f⟩⟩⟩

def Result (h : Input ℂ) :=
  RegularInput h ∧ (∀ p ∈ zeros h, AtZero h p) ∧ (zeros h).Finite ∧
  (∀ J : Finset (Fin 9), 2 < J.card → stratum h J = ∅) ∧
  ∃ u, baseInput u = h ∧ Uniform u ∧ AllRestrictions u

theorem generic_boundary_simple :
    GenericOn (imageAtlas ℂ 9 (Fin 3)).topology {h | Result h} Set.univ := by
  apply (imageAtlas ℂ 9 (Fin 3)).genericOn_of_chart_genericIn (fun _ _ => 0)
  apply generic_uniform.mono
  rintro v ⟨hv,_⟩
  exact ⟨hv.1.1,hv.1.2,finite_zeros v hv,fun _ => hv.1.1.empty_of_three,
    v,rfl,hv,all_restrictions v hv⟩


/-- Tangent dimension of the implicit chart used in local_inj. -/
theorem tangent_dim (w : Point) (h : NiceInput (data w)) (hw : rows c w) :
    finrank ℂ (fderiv ℂ (total c) w).ker = 54 := by
  have hd := (fderiv ℂ (total c) w).toLinearMap.finrank_range_add_finrank_ker
  have he : (fderiv ℂ (total c) w).toLinearMap.range = ⊤ := surj_nice c w h hw
  rw [he,finrank_top] at hd
  change finrank ℂ (fderiv ℂ (total c) w).toLinearMap.ker = 54
  rw [show finrank ℂ Out = 18 by simp [Out,finrank_pi_fintype],
      show finrank ℂ Point = 72 by simp [Point,Joint,ChartVars,NineVars,ImageVar]] at hd
  omega

def constraints (d : ParamVec) : Out := fun i =>
  ![(leftRow c d - leftRow c 0) ⬝ᵥ xs u i,(rightRow c d - rightRow c 0) ⬝ᵥ ys u i]

theorem affine_rows (s d : ParamVec) (t : ℂ) :
    leftRow c (s+t • d) = leftRow c s + t • (leftRow c d - leftRow c 0) ∧
    rightRow c (s+t • d) = rightRow c s + t • (rightRow c d - rightRow c 0) ∧
    sectionF c (s+t • d) = sectionF c s + t • (sectionF c d - sectionF c 0) := by
  have ef : fiberRow c (s+t • d) = fiberRow c s + t • (fiberRow c d - fiberRow c 0) := by
    apply funext
    refine (Fin.forall_iff_succAbove c.2.2).mpr ⟨by simp [fiberRow],fun j => by simp [fiberRow]⟩
  refine ⟨?_,?_,?_⟩
  · apply funext
    refine (Fin.forall_iff_succAbove c.1).mpr ⟨by simp [leftRow],fun j => by simp [leftRow]⟩
  · apply funext
    refine (Fin.forall_iff_succAbove c.2.1).mpr ⟨by simp [rightRow],fun j => by simp [rightRow]⟩
  · funext l
    simp only [sectionF,ef,map_add,map_smul,map_sub,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]

def ax (s : ParamVec) : Tracks ℂ := fun i => BoundaryDimension.left (sectionF c s) (xs u i)
def dy (s : ParamVec) : Tracks ℂ := fun i => BoundaryDimension.right (sectionF c s) (ys u i)

theorem base_derivative (s d : ParamVec) (i : Fin 9)
    (hx : leftRow c s ⬝ᵥ xs u i = 0) (hy : rightRow c s ⬝ᵥ ys u i = 0) :
    fderiv ℂ (fixed c u) s d i =
      basePart (ax c u s i) (dy c u s i) (zs u i) 0 (constraints c u d i) := by
  let G := equations (leftRow c d - leftRow c 0) (rightRow c d - rightRow c 0)
    (xs u i) (ys u i) (zs u i) 0 (sectionF c d - sectionF c 0)
  let B := basePart (ax c u s i) (dy c u s i) (zs u i) 0 (constraints c u d i)
  let L : Out →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.proj i
  have h : HasFDerivAt (L ∘ fixed c u) (L.comp (fderiv ℂ (fixed c u) s)) s :=
    L.hasFDerivAt.comp s (fixed_deriv c u s).differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun t : ℂ => s + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const d).const_add s
  have hd := h.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  have e : (L ∘ fixed c u) ∘ (fun t : ℂ => s + t • d) = fun t => t • B + t^2 • G := by
    funext t
    change equations (leftRow c (s+t • d)) (rightRow c (s+t • d)) (xs u i) (ys u i)
      (zs u i) 0 (sectionF c (s+t • d)) = _
    obtain ⟨hq,hr,hf⟩ := affine_rows c s d t
    rw [hq,hr,hf,base_expansion hx hy]
    rfl
  rw [e] at hd
  refine hd.unique ?_
  simpa [Pi.add_def] using (((hasDerivAt_id' (0 : ℂ)).smul_const B).add
    (((hasDerivAt_id' (0 : ℂ)).pow 2).smul_const G))

def OnBase (s : ParamVec) (J : Finset (Fin 9)) :=
  ∀ i ∈ J, leftRow c s ⬝ᵥ xs u i = 0 ∧ rightRow c s ⬝ᵥ ys u i = 0

theorem det_base (hu : Uniform u) (s : ParamVec) (hz : fixed c u s = 0) (hb : OnBase c u s J)
    (i : Fin 9) (hi : i ∈ J) : det3 (ax c u s i) (dy c u s i) (zs u i) ≠ 0 := by
  have hp := hu.1.2 _ ((fixed_iff c u s).mp hz)
  have hq : leftRow c s ≠ 0 := fun e => one_ne_zero
    ((homog_same c.1 _).symm.trans (congrFun e c.1))
  have hr : rightRow c s ≠ 0 := fun e => one_ne_zero
    ((homog_same c.2.1 _).symm.trans (congrFun e c.2.1))
  have hx : xs u i ≠ 0 := fun e => one_ne_zero
    ((show xs u i 0 = 1 by simp [xs]).symm.trans (congrFun e 0))
  have hy : ys u i ≠ 0 := fun e => one_ne_zero
    ((show ys u i 0 = 1 by simp [ys]).symm.trans (congrFun e 0))
  have ht : zs u i ≠ 0 := fun e => one_ne_zero
    ((show zs u i 0 = 1 by simp [zs]).symm.trans (congrFun e 0))
  rcases AtZero.transverse_mk (f := sectionF c s) (h := baseInput u) hq hr (raw_ne c s)
      hp i hx hy ht rfl rfl rfl with hn|hn
  · exact (hn (by rw [BoundaryDimension.eval_eq,(hb i hi).1,(hb i hi).2,zero_smul,zero_smul,sub_zero])).elim
  · exact hn.2.2

theorem common_kernel (hu : Uniform u) (s : ParamVec) (hz : fixed c u s = 0)
    (hb : OnBase c u s J) :
    Function.Bijective (fun d : {d // ∀ i ∈ J, constraints c u d i = 0} =>
      fun i : {i // i ∉ J} => fderiv ℂ (fixed c u) s d.val i.val) :=
  restricted_simple J _ (constraints c u) ((hu.2 c).2 s hz) (ax c u s) (dy c u s)
    (zs u) piv (by simp [piv,zs]) (det_base c u hu s hz hb)
    (fun d i hi => base_derivative c u s d i (hb i hi).1 (hb i hi).2)


section Comparison
open ResidualChart
variable (a : Chart k) (h : J.card ≤ 2) {v : Vars k}

theorem push_base (hv : ResidualChart.Good e f a v) :
    OnBase a.2.2 u (push u e f a v) J := by
  intro i hi
  have hx : row e (ResidualChart.left a v) ⬝ᵥ xs u i = 0 :=
    (baseRows_iff _ _ _).mp (e (ResidualChart.left a v)).property i hi
  have hy : row f (ResidualChart.right a v) ⬝ᵥ ys u i = 0 :=
    (baseRows_iff _ _ _).mp (f (ResidualChart.right a v)).property i hi
  rw [(push_rows u e f a hv).1,(push_rows u e f a hv).2]
  simp [normAt,smul_dotProduct,hx,hy]

theorem push_range (hu : Uniform u) (hk : k = 2-J.card)
    (hv : ResidualChart.Good e f a v)
    (hz : ResidualChart.residual e f a (zs u) piv h v = 0) :
    Set.range (fderiv ℂ (push u e f a) v) =
      {d | ∀ i ∈ J, constraints a.2.2 u d i = 0} := by
  let s := push u e f a v
  let D := fderiv ℂ (fixed a.2.2 u) s
  have hs : fixed a.2.2 u s = 0 := by unfold s; rw [embed_eq u e f a h hv,hz,map_zero]
  have hb := push_base u e f a hv
  have sub (d : Vars k) (i) (hi : i ∈ J) :
      constraints a.2.2 u (fderiv ℂ (push u e f a) v d) i = 0 := by
    apply (basePart_zero (show zs u i 0 = 1 by simp [zs])
      (det_base a.2.2 u hu s hs hb i hi) _).mp
    rw [← base_derivative a.2.2 u s _ i (hb i hi).1 (hb i hi).2]
    unfold s
    rw [derivative_square u e f a h hv]
    ext; simp [insertRows,hi]
  apply Set.Subset.antisymm
  · rintro _ ⟨d,rfl⟩; exact sub d
  intro x hx
  let y : Output J := fun j =>
    D x (ResidualSystem.numbering J h j).1.val (ResidualSystem.numbering J h j).2
  obtain ⟨d,hd⟩ := (restricted_bij u e f a h hv hz (hu.2 _) hk).2 y
  refine ⟨d,?_⟩
  have he := (common_kernel a.2.2 u hu s hs hb).1
    (a₁ := ⟨_,sub d⟩) (a₂ := ⟨x,hx⟩)
  apply congrArg Subtype.val (he ?_)
  funext i j
  change D (fderiv ℂ (push u e f a) v d) i.val j = D x i.val j
  unfold D s
  rw [derivative_square u e f a h hv,hd]
  simp [insertRows,i.property,y,D,s]

end Comparison
/-- On each member of the finite pivot cover the incidence is locally a
graph over the 54-dimensional kernel. The inverse reads the second
coordinate of the implicit-function homeomorphism. -/
theorem incidence_chart (w : Point) (h : NiceInput (data w)) (hw : rows c w) :
    ∃ (V : Submodule ℂ Point) (g : V → Point) (read : Point → V),
      finrank ℂ V = 54 ∧ g 0 = w ∧ HasStrictFDerivAt g V.subtypeL 0 ∧
      Set.range V.subtypeL = (fderiv ℂ (total c) w).ker ∧
      (∀ᶠ v in 𝓝 0, rows c (g v)) ∧ (∀ᶠ x in 𝓝 w, rows c x → g (read x) = x) := by
  have hd := total_strict c w
  have hs := surj_nice c w h hw
  let D := fderiv ℂ (total c) w
  refine ⟨D.ker,hd.implicitFunction _ _ hs (total c w),
    fun z => (hd.implicitToOpenPartialHomeomorph _ _ hs z).2,tangent_dim c w h hw,
    hd.implicitFunction_apply_image hs,hd.to_implicitFunction hs,?_,?_,?_⟩
  · ext v
    exact ⟨by rintro ⟨z,rfl⟩; exact z.property,fun hz => ⟨⟨v,hz⟩,rfl⟩⟩
  · have ht : Tendsto (fun v : D.ker => (total c w,v)) (𝓝 0) (𝓝 (total c w,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (hd.map_implicitFunction_eq hs)] with v hv
    exact (total_zero c _).mp (hv.trans ((total_zero c w).mpr hw))
  · filter_upwards [hd.eq_implicitFunction hs] with x hx hx'
    have he := ((total_zero c x).mpr hx').trans ((total_zero c w).mpr hw).symm
    rw [he] at hx
    exact hx

end Unlabeled.BoundarySimple
