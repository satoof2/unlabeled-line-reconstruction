module

public import Unlabeled.FiveRigid
public import Unlabeled.Six
public import Unlabeled.RelativeBound
import Mathlib.LinearAlgebra.Projectivization.Independence

@[expose] public noncomputable section
namespace Unlabeled.SixAgreement
open World GramChart Zariski MvPolynomial Topology
open scoped MatrixGroups LinearAlgebra.Projectivization Classical

variable {n : ℕ}

/-- A single nonempty chart detects equality by irreducibility and the dimension bound. -/
theorem variety_eq {w v : World ℂ n} (hn : 6 ≤ n) (hw : General w)
    (hv : (validCameras v).Nonempty) (h : worldVariety w ⊆ worldVariety v) :
    worldVariety w = worldVariety v := by
  let := (VA n).topology
  obtain ⟨q,hq⟩ := (VA n).exists_chart_nonempty
    (isIrreducible_worldVariety (hw.cameras hn)).nonempty
  have hq' := hq.mono (Set.preimage_mono h)
  have ir := isIrreducible_worldVariety hv
  have he := vanishingIdeal_eq_of_zdim_le ((VA n).isIrred_preimage_chart q ir hq') hq
    (vanishingIdeal_anti_mono (Set.preimage_mono h))
    ((world_patch_upper v q).trans (world_patch_dim hn hw q hq).ge)
  have hc : zClosure ((VA n).chart q ⁻¹' worldVariety v) =
      zClosure ((VA n).chart q ⁻¹' worldVariety w) := by unfold zClosure; rw [he]
  rw [(VA n).zClosure_preimage_chart,(VA n).zClosure_preimage_chart,
    (isClosed_worldVariety v).closure_eq,(isClosed_worldVariety w).closure_eq] at hc
  have hg : GenericOn (VA n).topology (worldVariety w) (worldVariety v) := by
    let := zariski ℂ (Fin n × Fin 2)
    obtain ⟨x,hx⟩ := hq'
    refine ⟨Set.range ((VA n).chart q), ((VA n).isOpenEmbedding_chart q).isOpen_range,
      ⟨_,hx,x,rfl⟩,?_⟩
    rintro _ ⟨hy,y,rfl⟩
    exact (Set.ext_iff.mp hc y).mp hy
  rw [← (isClosed_worldVariety v).closure_eq,← hg.closure_inter_eq ir,
    Set.inter_eq_self_of_subset_right h,(isClosed_worldVariety w).closure_eq]

def Strong (w : World ℂ n) :=
  General w ∧ ∀ e : Fin 6 ↪ Fin n, General (w ∘ e)

theorem generic_strong (n : ℕ) :
    GenericOn (WA n).topology {w | Strong w} Set.univ := by
  have h := GenericOn.iInter irreducible_world fun e : Fin 6 ↪ Fin n =>
    generic_select e (generic_world 6)
  exact ((generic_world n).inter irreducible_world h).mono
    fun _ hw => ⟨hw.2.1,fun e => Set.mem_iInter.mp hw.2.2 e⟩

def Identifies (w : World ℂ n) (p : ℙ ℂ (Matrix (Fin 3) (Fin 4) ℂ)) : Prop :=
  ∀ (c : Camera ℂ) (u : Valid c w), c.point = p →
    ∀ (e f : Fin 6 ↪ Fin n) (d : Camera ℂ) (v : Valid d (w ∘ f)),
      v.ordered = u.ordered ∘ e → e = f ∧ d = c

theorem generic_identifies {w : World ℂ n} (hn : 6 ≤ n) (hw : Strong w) :
    GenericOn (matAtlas ℂ).topology {p | Identifies w p} (validCameras w) := by
  let := (VA n).topology
  let := (VA 6).topology
  have ir := isIrreducible_worldVariety (hw.1.cameras hn)
  have key (e f : Fin 6 ↪ Fin n) : GenericOn (VA n).topology
      {p | p ∘ e ∈ worldVariety (w ∘ f) → e = f} (worldVariety w) := by
    by_cases h : e = f
    · exact (GenericOn.self ir.nonempty).mono fun _ _ _ => h
    have he := hw.2 e
    have hf := hw.2 f
    have hg := GenericOn.of_isClosed_not_subset (isClosed_worldVariety (w ∘ f))
      (V := worldVariety (w ∘ e)) (fun hs => distinct_six hw.1 h
        (variety_eq le_rfl he (hf.cameras le_rfl) hs))
    rw [← project_world (hw.1.cameras hn) e] at hg
    exact (hg.preimage_of_closure (continuous_view e)).mono fun _ hp hh => (hp.2 hh).elim
  have one (e : Fin 6 ↪ Fin n) := generic_unique le_rfl (hw.2 e)
  have both (e : Fin 6 ↪ Fin n) := (GenericOn.iInter ir (key e)).inter ir
    ((Eq.mpr (congrArg (GenericOn (VA 6).topology _) (project_world (hw.1.cameras hn) e)) (one e) : GenericOn (VA 6).topology _
      (@closure _ (VA 6).topology (selectView e '' worldVariety w))).preimage_of_closure (continuous_view e))
  refine (GenericOn.iInter ir both).preimage_worldView.mono ?_
  rintro p ⟨_,c,u,rfl,hu⟩ c' u' hc e f d v hv
  obtain rfl : c' = c := Camera.ext hc
  obtain ⟨ha,b,z,hz,hb⟩ := Set.mem_iInter.mp hu e
  obtain rfl := Set.mem_iInter.mp ha f (subset_worldViewImage_worldVariety _ ⟨d,v,hv⟩)
  exact ⟨rfl,(hb d v 1 hv).2.trans (hb c' (u.select e) 1 rfl).2.symm⟩

def Bad (w v : World ℂ 6) :=
  {p | ∃ (c : Camera ℂ) (u : Valid c w), c.point = p ∧ u.ordered ∈ worldVariety v}

theorem bad_dim {w v : World ℂ 6} (hw : General w)
    (hv : (validCameras v).Nonempty) (hne : worldVariety w ≠ worldVariety v) :
    (matAtlas ℂ).zdim (Bad w v) ≤ 10 := by
  let := (VA 6).topology
  have hg := (GenericOn.of_isClosed_not_subset (isClosed_worldVariety v)
    (V := worldVariety w) (fun h => hne (variety_eq le_rfl hw hv h))).preimage_worldView
  have h : GenericOn (matAtlas ℂ).topology (Bad w v)ᶜ (validCameras w) := by
    refine hg.mono ?_
    rintro p ⟨_,c,u,rfl,hu⟩ ⟨d,z,hd,hz⟩
    obtain rfl : d = c := Camera.ext hd
    exact hu hz
  have ir := isIrreducible_validCameras (hw.cameras le_rfl)
  have sub : Bad w v ⊆ validCameras w := by
    rintro _ ⟨c,u,rfl,_⟩
    exact ⟨c,rfl,u⟩
  apply csSup_le'
  rintro _ ⟨a,ha,rfl⟩
  have ne := ha.mono (Set.preimage_mono sub)
  have hi := (matAtlas ℂ).genericIn_preimage_chart a ir ne h
  have he : (matAtlas ℂ).chart a ⁻¹' validCameras w \
      (matAtlas ℂ).chart a ⁻¹' (Bad w v)ᶜ = (matAtlas ℂ).chart a ⁻¹' Bad w v := by
    ext x
    simp only [Set.mem_sdiff,Set.mem_preimage,Set.mem_compl_iff,not_not]
    exact and_iff_right_of_imp fun hx => sub hx
  have hl := hi.zdim_diff_lt ((matAtlas ℂ).isIrred_preimage_chart a ir ne) (he.symm ▸ ha)
  rw [he] at hl
  have hh := hl.trans_le (zdim_le_card _)
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at hh
  omega

abbrev J := Fin 9
abbrev S := sourceAtlas ℂ 6 J
abbrev I := imageAtlas ℂ 6 J
def InOrbit (w : World ℂ 6) := ∃ g : PGL(4,ℂ), General (g • w)

private theorem source_good :
    GenericOn S.topology {p | InOrbit p.1} (validSet ℂ 6 J) := by
  let := (WA 6).topology
  let := (sourceAtlas ℂ 6 (J)).topology
  have hc : Continuous (Prod.fst : Source ℂ 6 (J) → World ℂ 6) := by
    refine continuous_def.mpr fun U hu => (sourceAtlas ℂ 6 (J)).isOpen_iff.mpr fun a => ?_
    let φ : Vars 6 → MvPolynomial (SourceVar 6 (J)) ℂ := fun i => X (.inl i)
    convert isOpen_ratPoint_preimage 1 φ ((WA 6).isOpen_iff.mp hu a.1) using 1
    ext z
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,map_one,ne_eq,one_ne_zero,not_false_eq_true,true_and]
    have e : ratPoint 1 φ z = z ∘ Sum.inl := by funext i; simp [ratPoint,φ]
    rw [e]
    rfl
  obtain ⟨O,hO,⟨w,_,hw⟩,hs⟩ := generic_world 6
  obtain ⟨p,_⟩ := (validSet_nonempty (F := ℂ) (n := 6) (ι := J))
  obtain ⟨y,hy,hv⟩ := dense_validSet.inter_open_nonempty _ (hO.preimage hc) ⟨(w,p.2),hw⟩
  exact ⟨_,hO.preimage hc,⟨y,hv,hy⟩,fun _ hx => ⟨1,by rw [one_smul]; exact hs ⟨trivial,hx.2⟩⟩⟩

private theorem all_lifts :
    GenericOn I.topology {x | ∀ s : Scene ℂ 6 J, s.ordered = x → InOrbit s.world}
      (orderedVariety ℂ 6 J) := by
  let U : Unit → Set (Source ℂ 6 J) := fun _ => {p | InOrbit p.1}
  have hi : ∀ k, IsPGLInvariant (validSet ℂ 6 J ∩ U k) := by
    rintro _ g p ⟨hp,a,ha⟩
    refine ⟨isPGLInvariant_validSet g p hp,a * g⁻¹,?_⟩
    change General ((a * g⁻¹) • (g • p.1))
    rwa [mul_smul,inv_smul_smul]
  rw [Six.dominant]
  exact (genericOn_lifts_control_dominant (by decide) (by decide) Six.dominant
    (by decide) hi (fun _ => source_good)).mono fun _ hx s hs => (hx.2.2 s hs).2.2 ()

private theorem isOpen_polyMap_preimage {A B : Type} (φ : B → MvPolynomial A ℂ)
    {U : Set (B → ℂ)} (hU : IsOpen[zariski ℂ B] U) :
    IsOpen[zariski ℂ A] (polyMap φ ⁻¹' U) := by
  obtain ⟨S, rfl⟩ := isOpen_zariski_iff.mp hU
  refine isOpen_zariski_iff.mpr ⟨(aeval φ) '' S, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.exists_mem_image, ← Zariski.eval_polyMap]

private theorem fix_cameras (p : Source ℂ 6 J) :
    @Continuous _ _ (WA 6).topology S.topology (fun w => (w,p.2)) := by
  let := (WA 6).topology
  let := S.topology
  obtain ⟨a,x,rfl⟩ := S.cover p
  refine continuous_def.mpr fun U hu => (WA 6).isOpen_iff.mpr fun r => ?_
  let φ : SourceVar 6 J → MvPolynomial (Vars 6) ℂ :=
    Sum.elim X (fun i => C (x (.inr i)))
  convert isOpen_polyMap_preimage φ (S.isOpen_iff.mp hu (r,a.2)) using 1
  ext y
  simp only [Set.mem_preimage]
  have h : polyMap φ y = Sum.elim y (x ∘ Sum.inr) := by
    funext i
    cases i <;> simp [polyMap,φ]
  rw [h]
  rfl

private theorem vary_view (p : OrderedData ℂ 6 J) (j : J) :
    @Continuous _ _ (VA 6).topology I.topology
      (fun y l => if l = j then y else p l) := by
  let := (VA 6).topology
  let := I.topology
  obtain ⟨a,x,rfl⟩ := I.cover p
  refine continuous_def.mpr fun U hu => (VA 6).isOpen_iff.mpr fun r => ?_
  let b := fun l => if l = j then r else a l
  let φ : ImageVar 6 J → MvPolynomial (Fin 6 × Fin 2) ℂ :=
    fun i => if i.1 = j then X i.2 else C (x i)
  have he (y : Fin 6 × Fin 2 → ℂ) :
      I.chart b (polyMap φ y) = fun l => if l = j then (VA 6).chart r y else I.chart a x l := by
    funext l
    change (VA 6).chart (b l) (fun k => eval y (φ (l,k))) =
      if l = j then _ else (VA 6).chart (a l) (fun k => x (l,k))
    by_cases hl : l = j <;> simp [b,φ,hl]
  convert isOpen_polyMap_preimage φ (I.isOpen_iff.mp hu b) using 1
  ext y
  simp only [Set.mem_preimage,he]

/-- Replace one coordinate at a time inside the given open set. This uses only separate continuity in the Zariski topology. -/
private theorem realize {v : World ℂ 6} {O : Set (OrderedData ℂ 6 J)}
    (ho : IsOpen[I.topology] O) (A : Finset J)
    (p : OrderedData ℂ 6 J) (hp : p ∈ O) (hd : ∀ j, p j ∈ worldVariety v) :
    ∃ q ∈ O, (∀ j, q j ∈ worldVariety v) ∧ ∀ j ∈ A, q j ∈ worldViewImage v := by
  let := I.topology
  let := (VA 6).topology
  induction A using Finset.induction_on with
  | empty => exact ⟨p,hp,hd,by simp⟩
  | @insert j A hj ih =>
    obtain ⟨q,hq,hv,ha⟩ := ih
    let f := fun (y : View 6) (l : J) => if l = j then y else q l
    have he : f (q j) = q := by funext l; by_cases h : l = j <;> simp [f,h]
    obtain ⟨y,hy,hm⟩ := mem_closure_iff.mp (hv j) (f ⁻¹' O)
      (ho.preimage (vary_view q j)) (show f (q j) ∈ O by rwa [he])
    refine ⟨f y,hy,fun l => ?_,fun l hl => ?_⟩
    · by_cases h : l = j
      · simpa [f,h] using subset_worldViewImage_worldVariety v hm
      · simpa [f,h] using hv l
    · rcases Finset.mem_insert.mp hl with rfl | h
      · simpa [f] using hm
      · have hn : l ≠ j := fun e => hj (e ▸ h)
        simpa [f,hn] using ha l h

def Universal (w : World ℂ 6) :=
  ∀ v : World ℂ 6, worldVariety w ⊆ worldVariety v →
    ∃ g : PGL(4,ℂ), g • w = v

private theorem move_image (v : World ℂ 6) (g : PGL(4,ℂ)) :
    worldVariety v ⊆ worldVariety (g • v) := by
  let := (VA 6).topology
  apply closure_mono
  rintro _ ⟨c,u,rfl⟩
  exact ⟨_,u.smul g,u.ordered_smul g⟩

/-- The open set of true worlds is fixed before the comparison world is chosen. -/
theorem generic_universal :
    GenericOn (WA 6).topology {w | General w ∧ Universal w} Set.univ := by
  let := (WA 6).topology
  let := I.topology
  let := S.topology
  obtain ⟨O,ho,hne,hs⟩ := all_lifts
  have hg : GenericOn I.topology O (orderedVariety ℂ 6 J) :=
    ⟨O,ho,hne,Set.inter_subset_right⟩
  obtain ⟨B,hb,⟨p,hp⟩,hv,hl⟩ := hg.exists_open_preimage_ordered
  have h : GenericOn (WA 6).topology {w | (w,p.2) ∈ B} Set.univ :=
    ⟨_,hb.preimage (fix_cameras p),⟨p.1,trivial,hp⟩,Set.inter_subset_right⟩
  refine ((generic_world 6).inter irreducible_world h).mono ?_
  rintro w ⟨_,hw,hB⟩
  refine ⟨hw,fun v hsub => ?_⟩
  obtain ⟨s,he⟩ := hv hB
  have ew : s.world = w := congrArg Prod.fst he
  have hd (j : J) : s.ordered j ∈ worldVariety v := by
    apply hsub
    rw [← ew]
    exact subset_worldViewImage_worldVariety _ ⟨_,s.valid j,rfl⟩
  obtain ⟨q,hq,_,ha⟩ := realize ho Finset.univ s.ordered (hl s (he.symm ▸ hB)) hd
  choose c u hu using fun j => ha j (Finset.mem_univ j)
  let t : Scene ℂ 6 J := ⟨v,c,u⟩
  obtain ⟨g,hg⟩ := hs ⟨Six.dominant.symm ▸ Set.mem_univ q,hq⟩ t (funext hu)
  have eq := variety_eq le_rfl hw (hg.cameras le_rfl) (hsub.trans (move_image v g))
  obtain ⟨a,ha⟩ := ordered_equiv le_rfl hw hg eq
  have heq : a • w = g • v := funext ha
  exact ⟨g⁻¹ * a,by rw [mul_smul,heq,inv_smul_smul]⟩

theorem Universal.dim {w v : World ℂ 6} (h : Universal w) (hw : General w)
    (hv : (validCameras v).Nonempty) (hne : ∀ g : PGL(4,ℂ), g • w ≠ v) :
    (matAtlas ℂ).zdim (Bad w v) ≤ 10 :=
  bad_dim hw hv fun he => (h v he.subset).elim fun g hg => hne g hg

open Matrix Module Det SixPerm

abbrev Cam := Matrix (Fin 3) (Fin 4) ℂ
abbrev Frame (m : ℕ) := Fin m → Fin 2 → Fin 4 → ℂ
abbrev Normals (m : ℕ) := Fin m → Fin 3 → ℂ

def equations (x : Frame n) (h : Normals n) : Cam →ₗ[ℂ] (Fin n × Fin 2 → ℂ) where
  toFun D k := h k.1 ⬝ᵥ (D *ᵥ x k.1 k.2)
  map_add' A B := by funext k; simp [add_mulVec,dotProduct_add]
  map_smul' a A := by funext k; simp [smul_mulVec,dotProduct_smul]

private theorem nonzero_solution {E B : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    (f : E →ₗ[ℂ] B) (h : finrank ℂ B < finrank ℂ E) :
    ∃ x, x ≠ 0 ∧ f x = 0 := by
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) h)
  exact ⟨x,hne,hx⟩

private theorem annihilator (v : Fin 2 → Fin 3 → ℂ) :
    ∃ a : Fin 3 → ℂ, a ≠ 0 ∧ ∀ s, a ⬝ᵥ v s = 0 := by
  let f : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun a s => a ⬝ᵥ v s
      map_add' := by intros; funext s; simp [add_dotProduct]
      map_smul' := by intros; funext s; simp [smul_dotProduct] }
  obtain ⟨a,ha,he⟩ := nonzero_solution f (by simp)
  exact ⟨a,ha,fun s => congrFun he s⟩

/-- Solve ten equations and annihilate the two remaining projected vectors. The resulting completion lies on the determinant hypersurface. -/
theorem five_dominant {w : World ℂ 6} (hw : SixPosition w) (i : Fin 6) :
    worldVariety (w ∘ i.succAbove) = Set.univ := by
  let := (VA 5).topology
  let e := i.succAboveEmb
  obtain ⟨u,_,_,hb⟩ := id hw
  let x := unpack u
  change worldVariety (w ∘ e) = Set.univ
  rw [← project_world (camera_nonempty hw) e,← det_zero_eq_worldVariety hw hb]
  refine Set.eq_univ_of_forall fun p => subset_closure ?_
  let h := fun j => (p j).rep
  have hn := fun j => (p j).rep_ne_zero
  have he := fun j => (p j).mk_rep
  obtain ⟨D,hd,hk⟩ := nonzero_solution (equations (x ∘ e) h)
    (by simp [Cam,Module.finrank_matrix])
  obtain ⟨a,ha,ha'⟩ := annihilator (fun s => D *ᵥ x i s)
  let H := Function.extend e h (fun _ => a)
  have eh (j) : H (i.succAbove j) = h j := e.injective.extend_apply _ _ j
  have hi : H i = a := Function.extend_apply' _ _ _ (by
    rintro ⟨j,hj⟩
    exact i.succAbove_ne j hj)
  have nz (j) : H j ≠ 0 := by
    by_cases hj : j = i
    · rwa [hj,hi]
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    rw [eh]; exact hn l
  refine ⟨_,⟨H,nz,rfl,(det_eq_zero_iff H x).mpr ⟨D,hd,?_⟩⟩,?_⟩
  · intro j s
    by_cases hj : j = i
    · rw [hj,hi]; exact ha' s
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    rw [eh]; exact congrFun hk (l,s)
  · funext j
    change Projectivization.mk ℂ (H (i.succAbove j)) _ = p j
    simpa only [eh] using he j

/-- The missing two equations inject the kernel into a two-dimensional space. -/
theorem rank_ten {x : Frame 6} {h : Normals 6} (hd : (cameraMatrix h x).det ≠ 0)
    (i : Fin 6) :
    let f := equations (x ∘ i.succAbove) (h ∘ i.succAbove)
    finrank ℂ (LinearMap.range f) = 10 ∧ finrank ℂ (LinearMap.ker f) = 2 := by
  intro f
  have he := f.finrank_range_add_finrank_ker
  have hr := (LinearMap.range f).finrank_le
  rw [show finrank ℂ Cam = 12 by simp [Cam,Module.finrank_matrix]] at he
  rw [show finrank ℂ (Fin 5 × Fin 2 → ℂ) = 10 by simp] at hr
  have hk : finrank ℂ (LinearMap.ker f) ≤ 2 := by
    by_contra! hh
    let g : LinearMap.ker f →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun D s => h i ⬝ᵥ (D.val *ᵥ x i s)
        map_add' := by intros; funext s; simp [add_mulVec,dotProduct_add]
        map_smul' := by intros; funext s; simp [smul_mulVec,dotProduct_smul] }
    obtain ⟨D,hn,hD⟩ := nonzero_solution g (by simpa using hh)
    apply hn
    apply Subtype.ext
    refine eq_zero_of_det hd fun j s => ?_
    by_cases hj : j = i
    · subst j; exact congrFun hD s
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun (LinearMap.mem_ker.mp D.property) (l,s)
  constructor <;> omega

theorem project_generic {X A σ : Type} [Finite σ] (T : Atlas ℂ X A σ)
    {U : Set (Fin 6 → X)} (hu : GenericOn (T.pi (Fin 6)).topology U Set.univ)
    (e : Fin 5 ↪ Fin 6) :
    GenericOn (T.pi (Fin 5)).topology {y | ∃ x ∈ U, x ∘ e = y} Set.univ := by
  obtain ⟨O,ho,⟨p,_,hp⟩,hs⟩ := hu
  obtain ⟨a,x,rfl⟩ := (T.pi (Fin 6)).cover p
  let φ : Fin 6 × σ → MvPolynomial (Fin 5 × σ) ℂ :=
    fun k => Function.extend e (fun j => MvPolynomial.X (j,k.2)) (fun _ => C (x k)) k.1
  let y : Fin 5 × σ → ℂ := fun k => x (e k.1,k.2)
  have he (j : Fin 5) (k : σ) : φ (e j,k) = MvPolynomial.X (j,k) :=
    e.injective.extend_apply _ _ j
  have hy : polyMap φ y = x := by
    funext ⟨j,k⟩
    by_cases h : ∃ l, e l = j
    · obtain ⟨l,rfl⟩ := h
      simp [polyMap,he,y]
    · simp [polyMap,φ,Function.extend_apply' _ _ _ h]
  apply (T.pi (Fin 5)).genericOn_of_chart_genericIn (a ∘ e)
  refine genericIn_iff.mpr ⟨_,isOpen_polyMap_preimage φ
    ((T.pi (Fin 6)).isOpen_iff.mp ho a),⟨y,trivial,?_⟩,?_⟩
  · simpa only [Set.mem_preimage,hy] using hp
  · rintro z ⟨_,hz⟩
    refine ⟨_,hs ⟨trivial,hz⟩,?_⟩
    funext j
    change T.chart (a (e j)) (fun k => eval z (φ (e j,k))) =
      T.chart (a (e j)) (fun k => z (j,k))
    simp [he]

def Full (x : Frame 5) (p : View 5) :=
  ∃ (h : Normals 5) (hn : ∀ j, h j ≠ 0),
    (fun j => Projectivization.mk ℂ (h j) (hn j)) = p ∧
    finrank ℂ (LinearMap.range (equations x h)) = 10 ∧
    finrank ℂ (LinearMap.ker (equations x h)) = 2

theorem generic_completion {w : World ℂ 6} (hw : SixPosition w)
    {x : Frame 6} (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) (i : Fin 6) :
    GenericOn (VA 5).topology {p | ∃ q ∈ (worldVariety w)ᶜ, q ∘ i.succAbove = p} Set.univ := by
  let := (VA 6).topology
  have hg : GenericOn (VA 6).topology (worldVariety w)ᶜ Set.univ := by
    refine (GenericOn.of_isClosed_not_subset (isClosed_worldVariety w) ?_).mono fun _ h => h.2
    intro h
    have eq := Set.eq_univ_of_univ_subset h
    obtain ⟨q,hq⟩ := (VA 6).exists_chart_nonempty (isIrreducible_worldVariety
      (camera_nonempty hw)).nonempty
    have hh := Det.world_patch_dim hw hb q hq
    rw [eq,Set.preimage_univ,zdim_univ,Nat.card_eq_fintype_card] at hh
    simp at hh
  exact project_generic (projAtlas (d := 2) (LinearEquiv.refl ℂ (Fin 3 → ℂ)))
    hg i.succAboveEmb

theorem generic_full {w : World ℂ 6} (hw : SixPosition w)
    {x : Frame 6} (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) (i : Fin 6) :
    GenericOn (VA 5).topology {p | Full (x ∘ i.succAbove) p} Set.univ := by
  let := (VA 6).topology
  refine (generic_completion hw hb i).mono ?_
  rintro _ ⟨_,p,hp,rfl⟩
  let h := fun j => (p j).rep
  have hd : (cameraMatrix h x).det ≠ 0 := by
    intro hz
    apply hp
    rw [← det_zero_eq_worldVariety hw hb]
    exact ⟨h,fun j => (p j).rep_ne_zero,funext fun j => (p j).mk_rep,hz⟩
  exact ⟨h ∘ i.succAbove,fun j => (p _).rep_ne_zero,funext fun j => (p _).mk_rep,
    rank_ten hd i⟩

def includeLine (L : Submodule ℂ Cam) : ℙ ℂ L → ℙ ℂ Cam :=
  Projectivization.map L.subtype L.subtype_injective

theorem includeLine_injective (L : Submodule ℂ Cam) : Function.Injective (includeLine L) :=
  Projectivization.map_injective L.subtype L.subtype_injective

theorem open_line (L : Submodule ℂ Cam) (b : (Fin 2 → ℂ) ≃ₗ[ℂ] L) (w : World ℂ n) :
    IsOpen[(projAtlas (d := 1) b).topology] (includeLine L ⁻¹' validCameras w) := by
  apply (projAtlas (d := 1) b).isOpen_iff.mpr
  intro r
  let A := (matEquiv ℂ).symm.toLinearMap.comp (L.subtype.comp b.toLinearMap)
  let q (i : Fin 12) : MvPolynomial (Fin 1) ℂ :=
    ∑ j : Fin 2, homog r MvPolynomial.X j * C (A (Pi.single j 1) i)
  have he (z : Fin 1 → ℂ) : matEquiv ℂ (eval z ∘ q) = (b (homog r z)).val := by
    have eq : eval z ∘ q = A (homog r z) := by
      have hv : ∑ j : Fin 2, homog r z j • (Pi.single j 1 : Fin 2 → ℂ) = homog r z := by
        ext i
        simp [Finset.sum_apply,Pi.single_apply]
      conv_rhs => rw [← hv,map_sum]
      funext i
      have hm (j : Fin 2) : eval z (homog r MvPolynomial.X j) = homog r z j := by
        simpa [Function.comp_def] using congrFun (map_homog (eval z) r MvPolynomial.X) j
      simp [q,Finset.sum_apply,hm]
    rw [eq]
    exact (matEquiv ℂ).apply_symm_apply _
  let P := fun z => includeLine L (projChart (d := 1) b r z)
  have hn (z : Fin 1 → ℂ) : matEquiv ℂ (eval z ∘ q) ≠ 0 := by
    rw [he]
    intro h
    have hh := congrFun (b.map_eq_zero_iff.mp (Subtype.ext h)) r
    simp at hh
  have reg : (matAtlas ℂ).IsRegular (fun z : (Set.univ : Set (Fin 1 → ℂ)) => P z.val) := by
    refine (projAtlas_isRegular (matEquiv ℂ) q (D := Set.univ) (fun z => hn z)).congr fun z => ?_
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by rw [one_smul,he]; rfl⟩
  have ho := reg.isOpen_preimage (@isOpen_univ _ (zariski ℂ _)) (isOpen_validCameras w)
  convert ho using 1
  ext z
  simp [P]
  rfl

theorem dim_line {L : Submodule ℂ Cam} (b : (Fin 2 → ℂ) ≃ₗ[ℂ] L)
    {O : Set (ℙ ℂ L)} (ho : IsOpen[(projAtlas (d := 1) b).topology] O) (hne : O.Nonempty) :
    (projAtlas (d := 1) b).zdim O = 1 := by
  let T := projAtlas (d := 1) b
  let := T.topology
  have ir : IsIrreducible O := by
    exact ⟨hne,(isIrreducible_projAtlas (d := 1) b).isPreirreducible.open_subset ho
      (Set.subset_univ _)⟩
  obtain ⟨a,ha⟩ := T.exists_chart_nonempty hne
  have hg : GenericIn (T.chart a ⁻¹' O) Set.univ :=
    genericIn_iff.mpr ⟨_,T.isOpen_iff.mp ho a,by simpa,Set.inter_subset_right⟩
  rw [T.zdim_eq_chart_zdim ir ha,← Set.inter_univ (T.chart a ⁻¹' O),
    hg.zdim_inter isIrred_univ,zdim_univ,Nat.card_eq_fintype_card,Fintype.card_fin]

private theorem equations_iff {w : World ℂ 5} {x : Frame 5} {h : Normals 5}
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) (hn : ∀ i, h i ≠ 0)
    {D : Cam} {hr : D.rank = 3} (hv : Valid (Camera.mk' D hr) w) :
    D ∈ LinearMap.ker (equations x h) ↔
      hv.ordered = fun i => Projectivization.mk ℂ (h i) (hn i) := by
  have e (i : Fin 5) : hv.ordered i = Projectivization.mk ℂ (h i) (hn i) ↔
      ∀ s, h i ⬝ᵥ (D *ᵥ x i s) = 0 := by
    unfold Valid.ordered
    rw [imageLine_mk hr (hb i)]
    constructor
    · intro he s
      obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 he.symm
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
  exact ⟨fun hk => funext fun i => (e i).mpr fun s => congrFun (LinearMap.mem_ker.mp hk) (i,s),
    fun he => LinearMap.mem_ker.mpr (funext fun k => (e _).mp (congrFun he k.1) k.2)⟩

def camerasOver (w : World ℂ 5) (p : View 5) :=
  Camera.point '' {c | ∃ v : Valid c w, v.ordered = p}

theorem fiber_eq {w : World ℂ 5} {x : Frame 5} {h : Normals 5}
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) (hn : ∀ i, h i ≠ 0) :
    let L := LinearMap.ker (equations x h)
    camerasOver w (fun i => Projectivization.mk ℂ (h i) (hn i)) =
      includeLine L '' (includeLine L ⁻¹' validCameras w) := by
  intro L
  have aux (c : Camera ℂ) (v : Valid c w) :
      v.ordered = (fun i => Projectivization.mk ℂ (h i) (hn i)) ↔
      c.point ∈ Set.range (includeLine L) := by
    induction c using Camera.ind with
    | h D hr =>
      rw [← equations_iff hb hn v]
      constructor
      · intro hd
        exact ⟨Projectivization.mk ℂ (⟨D,hd⟩ : L)
          (fun e => Camera.ne_zero_of_rank hr (congrArg Subtype.val e)),rfl⟩
      · rintro ⟨q,hq⟩
        induction q using Projectivization.ind with
        | h z hz =>
          obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hq.symm
          rw [← ha]
          exact L.smul_mem a z.property
  ext p
  constructor
  · rintro ⟨c,⟨v,he⟩,rfl⟩
    obtain ⟨q,hq⟩ := (aux c v).mp he
    exact ⟨q,⟨c,hq.symm,v⟩,hq⟩
  · rintro ⟨q,⟨c,hc,v⟩,rfl⟩
    exact ⟨c,⟨v,(aux c v).mpr ⟨q,hc.symm⟩⟩,hc⟩

/-- The fiber is a nonempty open subset of a projective line, with dimension computed in its intrinsic projective atlas. -/
def Pencil (w : World ℂ 5) (p : View 5) :=
  ∃ (L : Submodule ℂ Cam) (b : (Fin 2 → ℂ) ≃ₗ[ℂ] L) (O : Set (ℙ ℂ L)),
    O.Nonempty ∧ IsOpen[(projAtlas (d := 1) b).topology] O ∧
    (projAtlas (d := 1) b).zdim O = 1 ∧ camerasOver w p = includeLine L '' O

theorem pencil_of_full {w : World ℂ 5} {x : Frame 5}
    (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) {p : View 5}
    (hp : p ∈ worldViewImage w) (hf : Full x p) : Pencil w p := by
  obtain ⟨h,hn,rfl,_,hk⟩ := hf
  let L := LinearMap.ker (equations x h)
  let b : (Fin 2 → ℂ) ≃ₗ[ℂ] L := LinearEquiv.ofFinrankEq _ _ (by simp [L,hk])
  have he := fiber_eq hb hn
  obtain ⟨c,v,hv⟩ := hp
  have ne : (includeLine L ⁻¹' validCameras w).Nonempty := by
    have hne : (camerasOver w (fun i => Projectivization.mk ℂ (h i) (hn i))).Nonempty :=
      ⟨_,c,⟨v,hv⟩,rfl⟩
    rw [he] at hne
    exact Set.image_nonempty.mp hne
  have ho := open_line L b w
  exact ⟨L,b,_,ne,ho,dim_line b ho ne,he⟩

def Five (w : World ℂ 5) :=
  worldVariety w = Set.univ ∧ GenericOn (VA 5).topology {p | Pencil w p} Set.univ

theorem five_of_six {w : World ℂ 6} (hw : SixPosition w) (i : Fin 6) :
    Five (w ∘ i.succAbove) := by
  obtain ⟨_,_,_,hb⟩ := id hw
  obtain ⟨_,c,_,v⟩ := camera_nonempty hw
  have ne : (validCameras (w ∘ i.succAbove)).Nonempty := ⟨_,c,rfl,v.select i.succAboveEmb⟩
  have ir := isIrreducible_worldVariety ne
  have hg := genericOn_worldViewImage ne
  have he := five_dominant hw i
  rw [he] at ir hg
  exact ⟨he,(hg.inter ir (generic_full hw hb i)).mono fun _ h =>
    pencil_of_full (fun j => hb (i.succAbove j)) h.2.1 h.2.2⟩

theorem generic_five_world :
    GenericOn (WA 5).topology {w | Five w} Set.univ := by
  refine (project_generic (lineAtlas ℂ) genericSixWorld (0 : Fin 6).succAboveEmb).mono ?_
  rintro _ ⟨_,w,hw,rfl⟩
  exact five_of_six hw 0

theorem generic_all_five (n : ℕ) :
    GenericOn (WA n).topology {w | ∀ e : Fin 5 ↪ Fin n, Five (w ∘ e)} Set.univ :=
  (GenericOn.iInter irreducible_world fun e : Fin 5 ↪ Fin n =>
    generic_select e generic_five_world).mono fun _ h e => Set.mem_iInter.mp h.2 e

theorem Five.other {w v : World ℂ 5} (hw : Five w) (hv : Five v) :
    GenericOn (matAtlas ℂ).topology
      {p | ∃ (c : Camera ℂ) (u : Valid c w), c.point = p ∧ Pencil v u.ordered}
      (validCameras w) := by
  have h := hv.2
  rw [← hw.1] at h
  exact h.preimage_worldView

def Relation (x : Frame 6) (h : Normals 6) :=
  LinearMap.ker (cameraMatrix h x)ᵀ.mulVecLin

theorem block_nonzero {x : Frame 6} {h H : Normals 6} (i : Fin 6)
    (he : ∀ j, j ≠ i → H j = h j) (hd : (cameraMatrix H x).det ≠ 0)
    {a : Vec12 ℂ} (ha : a ∈ Relation x h) (hne : a ≠ 0) :
    ∃ s : Fin 2, a (rows (i,s)) ≠ 0 := by
  by_contra! hz
  apply hne
  apply Matrix.eq_zero_of_mulVec_eq_zero (show (cameraMatrix H x)ᵀ.det ≠ 0 by
    rwa [det_transpose])
  change (cameraMatrix h x)ᵀ *ᵥ a = 0 at ha
  rw [← ha]
  funext k
  simp only [mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro l _
  obtain ⟨⟨j,s⟩,rfl⟩ := rows.surjective l
  by_cases hj : j = i
  · subst j; simp [hz]
  · simp only [transpose_apply,cameraMatrix_apply,← show
      (rows : Fin 6 × Fin 2 ≃ Fin 12) = finProdFinEquiv from rfl,
      Equiv.symm_apply_apply,he j hj]

def Blocks (x : Frame 6) (p : View 6) :=
  ∀ (h : Normals 6) (hn : ∀ j, h j ≠ 0),
    (fun j => Projectivization.mk ℂ (h j) (hn j)) = p →
    (cameraMatrix h x).rank = 11 ∧ finrank ℂ (Relation x h) = 1 ∧
    ∀ i : Fin 6, (∀ a ∈ Relation x h, a ≠ 0 → ∃ s, a (rows (i,s)) ≠ 0) ∧
      finrank ℂ (LinearMap.range (equations (x ∘ i.succAbove) (h ∘ i.succAbove))) = 10

/-- Intersect the six opens of invertible completions. A relation missing an entire block would survive the corresponding completion. -/
theorem generic_blocks {w : World ℂ 6} (hw : SixPosition w)
    {x : Frame 6} (hb : ∀ i, (w i).IsBasis (x i 0) (x i 1)) :
    GenericOn (VA 6).topology {p | Blocks x p} (worldVariety w) := by
  have ir := isIrreducible_worldVariety (camera_nonempty hw)
  have key (i : Fin 6) : GenericOn (VA 6).topology
      {p | ∃ q ∈ (worldVariety w)ᶜ, q ∘ i.succAbove = p ∘ i.succAbove} (worldVariety w) := by
    have hg := generic_completion hw hb i
    rw [← five_dominant hw i] at hg
    have he : @closure _ (VA 5).topology
        (selectView i.succAboveEmb '' worldVariety w) = worldVariety (w ∘ i.succAbove) :=
      project_world (camera_nonempty hw) _
    rw [← he] at hg
    exact hg.preimage_of_closure (continuous_view i.succAboveEmb)
  refine ((generic_rank_eleven_unique hw hb).inter ir (GenericOn.iInter ir key)).mono ?_
  rintro _ ⟨_,hr,hp⟩ h hn rfl
  have rk := hr.1 h hn rfl
  refine ⟨rk,?_,fun i => ?_⟩
  · have e := (cameraMatrix h x)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    change (cameraMatrix h x)ᵀ.rank + finrank ℂ (Relation x h) = _ at e
    rw [rank_transpose,rk,finrank_fin_fun] at e
    omega
  obtain ⟨q,hq,eq⟩ := Set.mem_iInter.mp hp i
  let H := fun j => if j = i then (q i).rep else h j
  have ne (j) : H j ≠ 0 := by
    unfold H
    split
    · exact (q i).rep_ne_zero
    · exact hn _
  have he (j) (hj : j ≠ i) : H j = h j := by simp [H,hj]
  have hd : (cameraMatrix H x).det ≠ 0 := by
    intro hz
    apply hq
    rw [← det_zero_eq_worldVariety hw hb]
    refine ⟨H,ne,funext fun j => ?_,hz⟩
    by_cases hj : j = i
    · subst j; simp [H]
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [Function.comp_apply,he _ (i.succAbove_ne l)] using (congrFun eq l).symm
  have e : H ∘ i.succAbove = h ∘ i.succAbove := funext fun j => he _ (i.succAbove_ne j)
  exact ⟨fun _ ha => block_nonzero i he hd ha,by rw [← e]; exact (rank_ten hd i).1⟩

/-- Simultaneous hypotheses for every ordered choice of five or six labels. -/
def Good (w : World ℂ n) :=
  Strong w ∧ (∀ e : Fin 6 ↪ Fin n, Universal (w ∘ e)) ∧
    ∀ e : Fin 5 ↪ Fin n, Five (w ∘ e)

theorem generic_good (n : ℕ) :
    GenericOn (WA n).topology {w | Good w} Set.univ := by
  have h := GenericOn.iInter irreducible_world fun e : Fin 6 ↪ Fin n =>
    generic_select e generic_universal
  exact ((generic_strong n).inter irreducible_world
    (h.inter irreducible_world (generic_all_five n))).mono fun _ hw =>
      ⟨hw.2.1,fun e => (Set.mem_iInter.mp hw.2.2.1 e).2,hw.2.2.2⟩

end Unlabeled.SixAgreement
