module

public import Unlabeled.DegreeCount
public import Unlabeled.TenIncidence
public import Unlabeled.DecoderRestriction
import Mathlib.Tactic

/-! Proposition 12, the ten-line case. -/
@[expose] public noncomputable section
namespace Unlabeled.FixedTrack
open TenIncidence Transfer Topology TopologicalSpace
open scoped Classical MatrixGroups

abbrev G := J → LinePerm 10
abbrev Data10 := OrderedData ℂ 10 J
abbrev V10 := orderedVariety ℂ 10 J
abbrev IA := imageAtlas ℂ 10 J
abbrev SA := sourceAtlas ℂ 10 J

theorem generic_nine :
    GenericOn (sourceAtlas ℂ 9 J).topology
      {u | ∀ s : Nine ℂ, s.toSource = u → Good s} (validSet ℂ 9 J) := by
  let U : Unit → Set (Source ℂ 9 J) := fun _ => validSet ℂ 9 J
  have h := genericOn_lifts_control_dominant (by decide) (by decide) DegreeCount.dominant
    (by decide) (U := U) (fun _ => isPGLInvariant_validSet.inter isPGLInvariant_validSet)
    (fun _ => GenericOn.self validSet_nonempty)
  let := (imageAtlas ℂ 9 J).topology
  have hall := GenericOn.iInter (isIrreducible_orderedData (F := ℂ) 9 J) fun τ : Align =>
    h.preimage_of_dominant (continuous_relabel τ) (Set.subset_univ _)
      (fun y _ => subset_closure ⟨relabel τ⁻¹ y,trivial,by
        rw [← relabel_mul,inv_mul_cancel]; rfl⟩)
  rw [← DegreeCount.dominant] at hall
  refine hall.preimage_ordered.mono ?_
  rintro _ ⟨_,s,hs,rfl⟩ t ht
  have eq : t = s := Scene.toSource_injective ht
  subst t
  have H := Set.mem_iInter.mp hs
  have hc (a : Nine ℂ) (ha : Candidate s a) : Centers a.camera := by
    obtain ⟨τ,hτ⟩ := ha
    intro i j he
    exact by_contra fun hn => ((H τ).2 a hτ).1 i j hn he
  refine ⟨hc s ⟨1,rfl⟩,hc,?_⟩
  have hf := Set.finite_iUnion fun τ : Align =>
    (finite_sceneClassLifts_of_finite (H τ).1).image SceneClass.cameras
  apply hf.subset
  rintro _ ⟨a,⟨τ,hτ⟩,rfl⟩
  exact Set.mem_iUnion.mpr ⟨τ,a.toClass,⟨a,rfl,hτ⟩,rfl⟩

def ClearLines (s : Ten ℂ) := ∀ i,
  Bundle.Clear (s.camera 0) (s.camera 1) (s.ordered 0 i) ∧
  Bundle.Clear (s.camera 1) (s.camera 0) (s.ordered 1 i)

theorem generic_clear :
    GenericOn SA.topology {p | ∀ s : Ten ℂ, s.toSource = p → ClearLines s}
      (validSet ℂ 10 J) := by
  have h := GenericOn.iInter isIrreducible_validSet fun e : Fin 9 ↪ Fin 10 =>
    DecoderRestriction.generic_project e (Function.Embedding.refl J)
      (DecoderRestriction.generic_regular (F := ℂ))
  refine h.mono ?_
  rintro _ ⟨_,hp⟩ s rfl i
  let e := first.trans (Equiv.swap (first 0) i).toEmbedding
  have he : e 0 = i := by simp [e]
  have hr : DecoderRestriction.Regular (s.select e) := Set.mem_iInter.mp hp e _ rfl
  have ht := (hr.2 (normalizeTriple _ _ _)).2.1
  rw [← he]
  exact ⟨ht (⟨(0,1),by decide⟩,0),ht (⟨(1,0),by decide⟩,0)⟩

def Diagonal (g : G) := ∃ σ, g = fun _ => σ

def Prepared (s : Ten ℂ) := Safe s ∧ NoMixed s ∧ ClearLines s ∧ Centers s.camera

theorem generic_prepared :
    GenericOn SA.topology {p | ∀ s : Ten ℂ, s.toSource = p → Prepared s}
      (validSet ℂ 10 J) := by
  have h := (exclude_other_classes generic_nine).inter isIrreducible_validSet
    (generic_clear.inter isIrreducible_validSet
      (generic_no_mixed_distinct_centers (by decide : 5 ≤ 10)))
  refine h.mono ?_
  rintro _ ⟨_,ha,hb,t,⟨hc,hd⟩,rfl⟩ s hs
  obtain rfl : s = t := Scene.toSource_injective hs
  exact ⟨ha _ rfl,hd,hb _ rfl,hc⟩

theorem restrict_perm (σ : LinePerm 10) (h : σ (Fin.last 9) = Fin.last 9) :
    ∃ τ : LinePerm 9, ∀ i, first (τ i) = σ (first i) := by
  have he (i : Fin 9) : ∃ k, first k = σ (first i) := by
    apply Fin.exists_castSucc_eq.mpr
    exact fun he => Fin.castSucc_ne_last i (σ.injective (he.trans h.symm))
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j hij
    exact first.injective (σ.injective ((hf i).symm.trans ((congrArg first hij).trans (hf j))))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf⟩

theorem same_cameras {s t : Ten ℂ} (hs : Prepared s) {g : G}
    (hf : ∀ j, g j (Fin.last 9) = Fin.last 9) (ho : t.ordered = relabel g s.ordered) :
    ∃ a : PGL(4,ℂ), a • s.camera = t.camera := by
  choose τ hτ using fun j => restrict_perm (g j) (hf j)
  apply cls_eq.mp
  apply hs.1 τ t
  constructor
  · funext j i
    exact (congrFun (congrFun ho j) (first i)).trans
      (congrArg (s.ordered j) (hτ j i).symm)
  · funext j _
    exact ((congrFun (congrFun ho j) (Fin.last 9)).trans
      (congrArg (s.ordered j) (hf j))).symm

theorem aligned {s t : Ten ℂ} (hs : NoMixed s) (hc : t.camera = s.camera)
    {g : G} (ho : t.ordered = relabel g s.ordered) : Diagonal g := by
  refine ⟨g 0,funext fun j => Equiv.ext fun i => ?_⟩
  by_contra hn
  let l := fun j => g j i
  apply hs l ((mixed_iff l).mpr ⟨j,0,hn⟩)
  rw [← hc]
  let := (Transfer.atlas ℂ 3).topology
  apply subset_closure (s := actual (t.camera 0) (t.camera 1) (t.camera 2))
  refine ⟨t.world i,?_⟩
  have e : cams (t.camera 0) (t.camera 1) (t.camera 2) = t.camera := by
    funext k; fin_cases k <;> rfl
  rw [e]
  exact fun k => ⟨(t.valid k).visible i,congrFun (congrFun ho k) i⟩

theorem recover_world {s t : Ten ℂ} (hs : ClearLines s) (hc : t.camera = s.camera)
    (ho : t.ordered = s.ordered) : t = s := by
  obtain ⟨w,c,h⟩ := t
  change c = _ at hc
  subst c
  refine Scene.ext (funext fun i => ?_) rfl
  have hu := existsUnique_line_of_distinct_centers (hs i).1.not_le (hs i).2.not_le
  exact hu.unique ⟨(h 0).visible i,(h 1).visible i,congrFun (congrFun ho 0) i,
    congrFun (congrFun ho 1) i⟩ ⟨(s.valid 0).visible i,(s.valid 1).visible i,rfl,rfl⟩

theorem last_correct {s t : Ten ℂ} (hs : Prepared s) {g : G}
    (hf : ∀ j, g j (Fin.last 9) = Fin.last 9) (ho : t.ordered = relabel g s.ordered) :
    Diagonal g ∧ ∃ a : PGL(4,ℂ), a • s.rename (g 0) = t := by
  obtain ⟨a,ha⟩ := same_cameras hs hf ho
  have hc : (a⁻¹ • t).camera = s.camera := by rw [Scene.smul_camera,← ha,inv_smul_smul]
  have he := (Scene.ordered_smul a⁻¹ t).trans ho
  obtain ⟨σ,rfl⟩ := aligned hs.2.1 hc he
  have hr : ClearLines (s.rename σ) := fun i => hs.2.2.1 (σ i)
  have eq := recover_world hr (t := a⁻¹ • t) hc he
  exact ⟨⟨σ,rfl⟩,a,by rw [← eq,smul_inv_smul]⟩

/-- Realizability of a permutation at a single datum is never used as a subgroup. -/
def stabilizer : Subgroup G where
  carrier := {g | relabel g '' V10 = V10}
  one_mem' := by change id '' V10 = V10; exact Set.image_id _
  mul_mem' := by
    intro g f hg hf
    change relabel g '' V10 = V10 at hg
    change relabel f '' V10 = V10 at hf
    change relabel (g*f) '' V10 = V10
    change (relabel f ∘ relabel g) '' V10 = V10
    rw [Set.image_comp,hg,hf]
  inv_mem' := by
    intro g hg
    change relabel g '' V10 = V10 at hg
    change relabel g⁻¹ '' V10 = V10
    calc
      _ = relabel g⁻¹ '' (relabel g '' V10) := congrArg _ hg.symm
      _ = V10 := by
        rw [← Set.image_comp,show relabel g⁻¹ ∘ (relabel g : Data10 → Data10) = id by
          funext x; rw [Function.comp_apply,← relabel_mul,mul_inv_cancel]; rfl,Set.image_id]

theorem diag_mem (σ : LinePerm 10) : (fun _ => σ) ∈ stabilizer :=
  diagonal_orderedVariety σ

/-- A nondiagonal subgroup element produces a nondiagonal element
fixing a common index. Only the two swapped indices and their images matter. -/
theorem subgroup_diagonal (H : Subgroup G) (hd : ∀ σ, (fun _ => σ) ∈ H)
    (fix : ∀ g ∈ H, ∀ i, (∀ j, g j i = i) → Diagonal g) :
    ∀ g ∈ H, Diagonal g := by
  intro g hg
  let a : G := normalizePerm g
  have ha : a ∈ H := H.mul_mem hg (hd (g 0)⁻¹)
  have h0 : a 0 = 1 := normalizePerm_zero g
  refine ⟨g 0,funext fun l => ?_⟩
  suffices h : a l = 1 from mul_inv_eq_one.mp h
  ext i
  by_contra hn
  have hi : a l i ≠ i := fun e => hn (congrArg Fin.val e)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,a l i} : Finset (Fin 10)).card < Finset.univ.card by
      have h := Finset.card_insert_le i ({a l i} : Finset (Fin 10))
      simp at h ⊢; omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
  let s := Equiv.swap i j
  let d : G := fun _ => s
  let c := a * d * a⁻¹ * d⁻¹
  have hc : c ∈ H := H.mul_mem (H.mul_mem (H.mul_mem ha (hd s)) (H.inv_mem ha))
    (H.inv_mem (hd s))
  let S := Finset.univ.image (fun r => a r i) ∪ Finset.univ.image (fun r => a r j)
  have hS : S.card < (Finset.univ : Finset (Fin 10)).card := by
    apply lt_of_le_of_lt (Finset.card_union_le _ _)
    exact lt_of_le_of_lt (Nat.add_le_add Finset.card_image_le Finset.card_image_le) (by decide)
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  have hki (r) : k ≠ a r i := fun h => hk (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,h.symm⟩))
  have hkj (r) : k ≠ a r j := fun h => hk (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,h.symm⟩))
  have hsk : s⁻¹ k = k := by
    rw [show s⁻¹ = Equiv.swap i j by simp [s]]
    exact Equiv.swap_apply_of_ne_of_ne (by simpa [h0] using hki 0) (by simpa [h0] using hkj 0)
  have hck (r) : c r k = k := by
    change a r (s ((a r)⁻¹ (s⁻¹ k))) = k
    rw [hsk,show s ((a r)⁻¹ k) = (a r)⁻¹ k from Equiv.swap_apply_of_ne_of_ne
      (fun e => hki r (by rw [← e]; simp)) (fun e => hkj r (by rw [← e]; simp))]
    simp
  have hcl : c l = c 0 := by obtain ⟨σ,hσ⟩ := fix c hc k hck; rw [hσ]
  have hc0 : c 0 = 1 := by simp [c,h0]
  have he := congrArg (fun p : LinePerm 10 => p (a l i)) (hcl.trans hc0)
  change a l (s ((a l)⁻¹ (s⁻¹ (a l i)))) = a l i at he
  have hs : s⁻¹ (a l i) = a l i := by
    rw [show s⁻¹ = Equiv.swap i j by simp [s]]
    exact Equiv.swap_apply_of_ne_of_ne hi (Ne.symm hj.2)
  rw [hs] at he
  exact hj.1 (by simpa [s] using (a l).injective he)

def HasPrepared (x : Data10) := ∃ s : Ten ℂ, Prepared s ∧ s.ordered = x

theorem generic_prepared_image : GenericOn IA.topology {x | HasPrepared x} V10 := by
  obtain ⟨O,ho,hn,hs⟩ := generic_prepared
  let := SA.topology
  refine (genericOn_orderedImageOn (isOpen_validSet.inter ho) hn).mono ?_
  rintro _ ⟨_,s,hp,rfl⟩
  exact ⟨s,hs hp s rfl,rfl⟩

theorem fixed_stabilizer (g : G) (hg : g ∈ stabilizer) (i : Fin 10)
    (hi : ∀ j, g j i = i) : Diagonal g := by
  let σ := Equiv.swap (Fin.last 9) i
  let d : G := fun _ => σ
  let f := d⁻¹ * g * d
  have hf : f ∈ stabilizer :=
    stabilizer.mul_mem (stabilizer.mul_mem (stabilizer.inv_mem (diag_mem σ)) hg) (diag_mem σ)
  have hl (j) : f j (Fin.last 9) = Fin.last 9 := by
    change σ⁻¹ (g j (σ (Fin.last 9))) = _
    simp [σ,hi]
  obtain ⟨_,_,⟨s,hs,rfl⟩,_,h⟩ := (generic_prepared_image.inter
    isIrreducible_orderedVariety genericOn_relabel_iff).nonempty
  obtain ⟨t,ht⟩ := (h f).mpr hf
  obtain ⟨τ,hτ⟩ := (last_correct hs hl ht).1
  have e : g = d * f * d⁻¹ := by simp [f,mul_assoc]
  exact ⟨σ * τ * σ⁻¹,by rw [e,hτ]; rfl⟩

theorem stabilizer_iff (g : G) : relabel g '' V10 = V10 ↔ Diagonal g := by
  constructor
  · exact subgroup_diagonal stabilizer diag_mem fixed_stabilizer g
  · rintro ⟨σ,rfl⟩
    exact diagonal_orderedVariety σ

def UniqueOrdered (x : Data10) := ∀ s t : Ten ℂ, s.ordered = x → t.ordered = x →
  ∃ a : PGL(4,ℂ), a • s = t

theorem ordered_unique {x : Data10} (h : HasPrepared x) : UniqueOrdered x := by
  obtain ⟨s,hs,rfl⟩ := h
  intro t u ht hu
  obtain ⟨a,ha⟩ := (last_correct hs (g := 1) (fun _ => rfl) (t := t) ht).2
  obtain ⟨b,hb⟩ := (last_correct hs (g := 1) (fun _ => rfl) (t := u) hu).2
  exact ⟨b * a⁻¹,by rw [← ha,mul_smul,inv_smul_smul,hb]⟩

theorem generic_unique :
    GenericOn IA.topology {x | x ∈ orderedImage ℂ 10 J ∧ UniqueOrdered x ∧
      ∀ g : G, relabel g x ∈ orderedImage ℂ 10 J ↔ Diagonal g} V10 := by
  refine (generic_prepared_image.inter isIrreducible_orderedVariety
    genericOn_relabel_iff).mono ?_
  exact fun _ h => ⟨h.2.2.1,ordered_unique h.2.1,fun g => (h.2.2.2 g).trans (stabilizer_iff g)⟩

open Zariski MvPolynomial
abbrev SP := SlicePivot 10 J 0 1
abbrev SV := SliceVar 10 J 0 1

private theorem slice_cams {p : SP} {x : SV → ℂ} {s : Ten ℂ}
    (hs : s.toSource = sliceSource p x) :
    s.camera 0 = sliceCam1 ℂ ∧ ∃ h, s.camera 1 = sliceCam2 p.1 (x ∘ Sum.inl) h := by
  have hc (j : J) : (s.camera j).point =
      Projectivization.mk ℂ (chartMat (sourcePivotOfSlice p) (sliceEmbed p x) j)
        (chartMat_ne_zero _ _ _) := congrFun (congrArg Prod.snd hs) j
  have hr := ((chart_mem_validSet_iff (sourcePivotOfSlice p) (sliceEmbed p x)).mp
    ⟨s,hs⟩ 1).1
  rw [chartMat_sliceEmbed_snd (by decide : (0:J) ≠ 1)] at hr
  constructor
  · apply Camera.ext
    rw [hc,sliceCam1_eq]
    change _ = Projectivization.mk ℂ (sliceMat1 ℂ) _
    congr 1
    exact chartMat_sliceEmbed_fst p x
  · refine ⟨hr,Camera.ext ?_⟩
    rw [hc]
    change _ = Projectivization.mk ℂ (sliceMat2 p.1 (x ∘ Sum.inl)) _
    congr 1
    exact chartMat_sliceEmbed_snd (by decide) p x

theorem slice_unique {p : SP} {x y : SV → ℂ} {s t : Ten ℂ}
    (hs : s.toSource = sliceSource p x) (ht : t.toSource = sliceSource p y)
    (hu : UniqueOrdered s.ordered) (he : t.ordered = s.ordered) : x = y := by
  obtain ⟨a,ha⟩ := hu s t rfl he
  obtain ⟨h0,hx,h1⟩ := slice_cams hs
  obtain ⟨k0,hy,k1⟩ := slice_cams ht
  have hc (i : J) : a • s.camera i = t.camera i := congrFun (congrArg Scene.camera ha) i
  have ea := (twoSlice_rigid p.1 hx hy (g := a)
    (by rw [← h0,hc,k0,h0]) (by rw [← h1,← k1,hc])).1
  rw [ea,one_smul] at ha
  subst t
  exact sliceSource_injective (by decide) p (hs.symm.trans ht)

private theorem open_full {σ : Type} [Finite σ] {D : Set (σ → ℂ)}
    (ho : IsOpen[zariski ℂ σ] D) (hn : D.Nonempty) :
    IsPolyConstructible D ∧ zdim D = Nat.card σ := by
  let := zariski ℂ σ
  have hg : GenericIn D Set.univ := genericIn_iff.mpr ⟨D,ho,by simpa,Set.inter_subset_right⟩
  have hd := hg.zdim_inter isIrred_univ
  rw [Set.inter_univ,zdim_univ] at hd
  have hc := (IsPolyConstructible.of_zClosure Dᶜ).compl
  rw [zClosure_eq_closure,ho.isClosed_compl.closure_eq,compl_compl] at hc
  exact ⟨hc,hd⟩

/-- Removing projective freedom leaves an injective rational map on
a nonempty open in the 58 coordinates of a single two-camera slice. -/
theorem dimension : IA.zdim V10 = 58 := by
  apply le_antisymm
  · exact zdim_orderedVariety_le (by decide : (0:J) ≠ 1) (by decide)
  let := IA.topology
  let := SA.topology
  let := zariski ℂ SV
  let := zariski ℂ (ImageVar 10 J)
  obtain ⟨O,ho,⟨h,hv,hh⟩,hO⟩ := generic_prepared_image
  obtain ⟨s,hs,es⟩ := hO ⟨hv,hh⟩
  obtain ⟨p,x,g,hx⟩ := exists_sliceSource_of_distinct_centers (by decide : (0:J) ≠ 1)
    (s := s) (hs.2.2.2.ne (by decide))
  obtain ⟨q,z,hz⟩ := IA.cover h
  let D : Set (SV → ℂ) := sliceSource p ⁻¹'
    (Scene.toSource '' (Scene.ordered ⁻¹' (O ∩ Set.range (IA.chart q))))
  have hD : IsOpen D := (isOpen_ordered_preimage
    (ho.inter (IA.isOpenEmbedding_chart q).isOpen_range)).preimage (continuous_sliceSource p)
  have hn : D.Nonempty := by
    refine ⟨x,g • s,?_,hx⟩
    rw [Set.mem_preimage,Scene.ordered_smul,es]
    exact ⟨hh,z,hz⟩
  obtain ⟨hc,hd⟩ := open_full hD hn
  rw [Nat.card_eq_fintype_card,card_sliceVar (by decide : (0:J) ≠ 1)] at hd
  let f := ratMap (sliceNum (F := ℂ) p q) (sliceDen p q)
  have key (u) (hu : u ∈ D) : u ∈ sliceDom p q ∧
      ∃ t : Ten ℂ, t.toSource = sliceSource p u ∧ t.ordered ∈ O ∧
        t.ordered = IA.chart q (f u) := by
    obtain ⟨t,⟨ht,y,hy⟩,he⟩ := hu
    obtain ⟨hm,hr⟩ := (ordered_eq_chart_iff_slice p q he y).mp hy.symm
    exact ⟨hm,t,he,ht,by rw [show f u = y from hr,hy]⟩
  have hi : Set.InjOn f D := by
    intro u hu v hv' e
    obtain ⟨a,ha,hao,ea⟩ := (key _ hu).2
    obtain ⟨b,hb,_,eb⟩ := (key _ hv').2
    exact slice_unique ha hb (ordered_unique (hO ⟨subset_orderedVariety ⟨a,rfl⟩,hao⟩))
      (by rw [ea,eb,e])
  have hdim := zdim_le_image_add_of_fiber_le (num := sliceNum p q) (den := sliceDen p q)
    hc (fun u hu => eval_sliceDen_ne_zero p q (key u hu).1) (a := 0) (by
      intro y _
      apply le_of_eq
      apply zdim_of_finite
      apply Set.Subsingleton.finite
      exact fun u hu v hv' => hi hu.1 hv'.1 (hu.2.trans hv'.2.symm))
  rw [hd,Nat.add_zero] at hdim
  rw [IA.zdim_eq_chart_zdim isIrreducible_orderedVariety
    (show (IA.chart q ⁻¹' V10).Nonempty from ⟨z,by rw [Set.mem_preimage,hz]; exact hv⟩)]
  refine hdim.trans (zdim_mono ?_)
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨t,_,_,et⟩ := (key _ hu).2
  exact subset_orderedVariety ⟨t,et⟩

/-- The full ordered fiber, without normalizing the cameras. -/
def fiber (h : Data10) : Set (Source ℂ 10 J) :=
  Scene.toSource '' {s : Ten ℂ | s.ordered = h}

abbrev IV := ImageVar 10 J

theorem generic_fiber_chart (a : Q 10) :
    GenericOn IA.topology {h | zdim (SA.chart a ⁻¹' fiber h) = 15} V10 := by
  let := SA.topology
  let := IA.topology
  let := zariski ℂ (V 10)
  obtain ⟨q,hq⟩ := IA.exists_chart_nonempty
    (isIrreducible_orderedVariety (F := ℂ) (n := 10) (ι := J)).nonempty
  let T := IA.chart q ⁻¹' V10
  have ir : IsIrred T := IA.isIrred_preimage_chart q isIrreducible_orderedVariety hq
  let D := SA.chart a ⁻¹' (Scene.toSource '' (Scene.ordered ⁻¹' Set.range (IA.chart q)))
  have hop : IsOpen D := (SA.isOpen_iff.mp
    (isOpen_ordered_preimage (IA.isOpen_range_chart q))) a
  let num : IV → MvPolynomial (V 10) ℂ := fun i =>
    chartImage a X i.1 i.2.1 ((q i.1 i.2.1).succAbove i.2.2)
  let den : IV → MvPolynomial (V 10) ℂ := fun i =>
    chartImage a X i.1 i.2.1 (q i.1 i.2.1)
  let f := ratMap num den
  have calc_at {s : Ten ℂ} {x : V 10 → ℂ} {y : IV → ℂ}
      (hs : s.toSource = SA.chart a x) (he : s.ordered = IA.chart q y) :
      (∀ i, eval x (den i) ≠ 0) ∧ f x = y := by
    have h := (ordered_eq_chart_iff hs q y).mp he
    have ev (j i k) := congrFun (eval_chartImage a x j i) k
    simp only [Function.comp_apply] at ev
    refine ⟨fun i => by simp only [den,ev]; exact (h _ _).1,?_⟩
    funext i
    simp only [f,ratMap,num,den,ev]
    exact (div_eq_iff (h _ _).1).mpr ((h _ _).2 _).symm
  have hd : ∀ x ∈ D, ∀ i, eval x (den i) ≠ 0 := by
    rintro x ⟨s,⟨y,hy⟩,hs⟩
    exact (calc_at hs hy.symm).1
  have key (y : IV → ℂ) :
      {x ∈ D | f x = y} = SA.chart a ⁻¹' fiber (IA.chart q y) := by
    ext x
    constructor
    · rintro ⟨⟨s,⟨z,hz⟩,hs⟩,rfl⟩
      exact ⟨s,by rw [(calc_at hs hz.symm).2,hz]; rfl,hs⟩
    · rintro ⟨s,he,hs⟩
      exact ⟨⟨s,⟨y,he.symm⟩,hs⟩,(calc_at hs he).2⟩
  have him : f '' D = IA.chart q ⁻¹' orderedImageOn (Set.range (SA.chart a)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨s,he,hs⟩ := (show x ∈ SA.chart a ⁻¹' fiber (IA.chart q (f x)) by
        rw [← key]; exact ⟨hx,rfl⟩)
      exact ⟨s,⟨x,hs.symm⟩,he⟩
    · rintro ⟨s,⟨x,hx⟩,he⟩
      exact ⟨x,⟨s,⟨y,he.symm⟩,hx.symm⟩,(calc_at hx.symm he).2⟩
  have hcl : zClosure (f '' D) = T := by
    rw [him,IA.zClosure_preimage_chart,closure_orderedImageOn
      (SA.isOpen_range_chart a) (Set.range_nonempty _)]
  have hn : D.Nonempty := by
    by_contra! hem
    let := zariskiTopology IV ℂ
    rw [hem,Set.image_empty,zClosure_eq_closure,closure_empty] at hcl
    exact ir.nonempty.ne_empty hcl.symm
  obtain ⟨hc,hcard⟩ := open_full hop hn
  have hg : GenericIn D Set.univ := genericIn_iff.mpr ⟨D,hop,by simpa,Set.inter_subset_right⟩
  have hi : IsIrred D := by simpa using hg.isIrred_inter isIrred_univ
  have he : D ∩ f ⁻¹' T = ⋃₀ ({D} : Set (Set (V 10 → ℂ))) := by
    rw [Set.sUnion_singleton,Set.inter_eq_self_of_subset_left]
    intro x hx
    change f x ∈ T
    rw [← hcl]
    exact subset_zClosure _ ⟨x,hx,rfl⟩
  have hf := genericIn_fiber_dimension_of_cover (num := num) hd ir (Set.finite_singleton D)
    (by rintro _ rfl; exact ⟨hi,hc⟩) he
  apply IA.genericOn_of_chart_genericIn q
  refine hf.mono ?_
  intro y hy
  have eq : zClosure (f '' D) = zClosure T := by rw [← hcl,zClosure_zClosure]
  have hz := (hy.1.1 D (Set.mem_singleton _) eq).2
  have hdim : zdim T = 58 := (IA.zdim_eq_chart_zdim isIrreducible_orderedVariety hq).symm.trans dimension
  have h73 : zdim D = 73 := hcard.trans (by rw [Nat.card_eq_fintype_card,card_sourceVar]; rfl)
  change zdim (SA.chart a ⁻¹' fiber (IA.chart q y)) = 15
  rw [← key]
  change zdim {x ∈ D | f x = y} + zdim T = zdim D at hz
  omega

structure Result (h : Data10) : Prop where
  realized : h ∈ orderedImage ℂ 10 J
  alignments : ∀ g : G, relabel g h ∈ orderedImage ℂ 10 J ↔ Diagonal g
  orbit : ∃ s : Ten ℂ, s.ordered = h ∧ Centers s.camera ∧
    ∀ t : Ten ℂ, t.ordered = h → ∃! a : PGL(4,ℂ), a • s = t
  fiber_dim : ∀ a : Q 10, zdim (SA.chart a ⁻¹' fiber h) = 15

theorem generic_result : GenericOn IA.topology {h | Result h} V10 := by
  have ir := isIrreducible_orderedVariety (F := ℂ) (n := 10) (ι := J)
  refine (generic_unique.inter ir (generic_prepared_image.inter ir
    (GenericOn.iInter ir generic_fiber_chart))).mono ?_
  rintro _ ⟨_,⟨hr,hu,ha⟩,⟨s,hs,rfl⟩,hf⟩
  refine ⟨hr,ha,⟨s,rfl,hs.2.2.2,?_⟩,Set.mem_iInter.mp hf⟩
  intro t ht
  obtain ⟨a,rfl⟩ := hu s t rfl ht
  refine ⟨a,rfl,fun b hb => inv_mul_eq_one.mp ?_ |>.symm⟩
  apply eq_one_of_smul_scene_eq (s := s) (hs.2.2.2.ne (by decide : (0:J) ≠ 1))
  rw [mul_smul,hb,inv_smul_smul]

/-- Simultaneous alignment and recovery for all valid competitors. -/
def Reconstructs (s : Ten ℂ) :=
  ∀ (g : G) (t : Ten ℂ), t.ordered = relabel g s.ordered →
    Diagonal g ∧ ∃ a : PGL(4,ℂ), a • s.rename (g 0) = t

theorem reconstructs {s : Ten ℂ} (hs : Result s.ordered) : Reconstructs s := by
  intro g t ht
  have hd := (hs.alignments g).mp ⟨t,ht⟩
  refine ⟨hd,?_⟩
  obtain ⟨σ,rfl⟩ := hd
  obtain ⟨u,hu,_,h⟩ := hs.orbit
  obtain ⟨a,ha,_⟩ := h s rfl
  have he : (t.rename σ⁻¹).ordered = s.ordered := by
    rw [Scene.ordered_rename,ht,← relabel_mul]
    change relabel ((fun _ : J => σ) * (fun _ => σ)⁻¹) s.ordered = _
    rw [mul_inv_cancel]
    rfl
  obtain ⟨b,hb,_⟩ := h _ he
  refine ⟨b * a⁻¹,?_⟩
  change _ • s.rename σ = t
  rw [← Scene.smul_rename,mul_smul,← ha,inv_smul_smul,hb,Scene.rename_rename,
    inv_mul_cancel,Scene.rename_one]

theorem generic_source :
    GenericOn SA.topology {p | ∀ s : Ten ℂ, s.toSource = p → Reconstructs s}
      (validSet ℂ 10 J) := by
  refine generic_result.preimage_ordered.mono ?_
  rintro _ ⟨_,s,hs,rfl⟩ t ht
  have e : t = s := Scene.toSource_injective ht
  subst t
  exact reconstructs hs

end Unlabeled.FixedTrack
