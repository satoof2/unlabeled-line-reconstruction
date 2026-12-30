module

public import Unlabeled.Branches
public import Unlabeled.Extra
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases

/-! The two middle cases of Proposition 9. -/
@[expose] public noncomputable section
namespace Unlabeled.Middle
open Branches World Jets Tests Separating Filter Topology
open scoped Classical MatrixGroups LinearAlgebra.Projectivization

variable {t m n : ℕ}

abbrev worldCoords (x : SourceCoord t m) : NormVar t → ℂ := fun k => x (.inr k)
abbrev cameraCoords (x : SourceCoord t m) (j : Fin m) : Motion := fun k => x (.inl (j,k))
abbrev fixedWorld (x : SourceCoord t m) := normWorld (worldCoords x)
def move (x : SourceCoord t m) (j : Fin m) (a : Motion) := x + camDir j a

@[simp] theorem move_zero (x : SourceCoord t m) (j : Fin m) : move x j 0 = x := by
  simp [move]

@[simp] theorem move_world (x : SourceCoord t m) (j : Fin m) (a : Motion) :
    worldCoords (move x j a) = worldCoords x := by
  funext k; simp [worldCoords,move,camDir]

@[simp] theorem move_camera (x : SourceCoord t m) (j : Fin m) (a : Motion) :
    cameraCoords (move x j a) j = cameraCoords x j + a := by
  funext k; simp [cameraCoords,move,camDir]

theorem move_deriv (x : SourceCoord t m) (j : Fin m) (a : Motion) :
    HasFDerivAt (move x j) (camDir (t := t) j).toContinuousLinearMap a :=
  ((camDir (t := t) (K := ℂ) j).toContinuousLinearMap.hasFDerivAt).const_add x

theorem move_tendsto (x : SourceCoord t m) (j : Fin m) :
    Tendsto (move x j) (𝓝 0) (𝓝 x) := by
  simpa using (move_deriv x j 0).continuousAt.tendsto

theorem local_world [NeZero m] {x : SourceCoord t (m+1)}
    {g : Fin (m+1) → LinePerm (5+t)} {τ : SourceCoord t (m+1) → SourceCoord t (m+1)}
    (h : ∀ᶠ y in 𝓝 x, Conclusion g τ y) (j : Fin (m+1)) :
    ∀ᶠ a in 𝓝 (0 : Motion), worldCoords (τ (move x j a)) = worldCoords (τ x) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((move_tendsto x j).eventually h)
  let B := Metric.ball (0 : Motion) r
  have h0 : (0 : Motion) ∈ B := Metric.mem_ball_self hr
  have aux (k : NormVar t) (a : Motion) (ha : a ∈ B) :
      HasFDerivAt (fun b => τ (move x j b) (.inr k)) (0 : Motion →L[ℂ] ℂ) a := by
    have hc : Conclusion g τ (move x j a) := hb ha
    have hz := (hc.2.2 (Equiv.swap (Fin.last m) j)).2
    rw [Equiv.swap_apply_left] at hz
    let p : SourceCoord t (m+1) →L[ℂ] ℂ := ContinuousLinearMap.proj (.inr k)
    have hd := p.hasFDerivAt.comp a (hc.1.1.hasFDerivAt.comp a (move_deriv x j a))
    have he : p.comp ((fderiv ℂ τ (move x j a)).comp (camDir j).toContinuousLinearMap) = 0 := by
      ext v; exact hz v k
    rw [he] at hd
    exact hd
  filter_upwards [Metric.ball_mem_nhds (0 : Motion) hr] with a ha
  funext k
  let f := fun b => τ (move x j b) (.inr k)
  have eq := (Metric.isOpen_ball (x := (0 : Motion)) (ε := r)).eqOn_of_fderiv_eq
    (convex_ball (0 : Motion) r).isPreconnected
    (show DifferentiableOn ℂ f B from fun b hb' => (aux k b hb').differentiableAt.differentiableWithinAt)
    (differentiableOn_const (c := f 0))
    (fun b hb' => by rw [(show HasFDerivAt f _ b from aux k b hb').fderiv]; exact (hasFDerivAt_const (f 0) b (𝕜 := ℂ)).fderiv.symm) h0 rfl
  simpa [f,worldCoords] using eq ha

abbrev point := (matAtlas ℂ).chart 11

theorem point_eq (z : Motion) (hn : normCamera z ≠ 0) :
    point z = Projectivization.mk ℂ (normCamera z) hn := by
  have he : (matEquiv ℂ) (homog (d := 11) 11 z) = normCamera z := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1,by rw [one_smul,he]⟩

theorem chart_valid {s : SceneT t m} {x : SourceCoord t m} (hx : Represents s x)
    (j : Fin m) : point (cameraCoords x j) ∈ validCameras (fixedWorld x) := by
  obtain ⟨g,hw,hc⟩ := hx
  obtain ⟨u,hu⟩ := hc j
  have hn : normCamera (cameraCoords x j) ≠ 0 := by
    intro h
    exact one_ne_zero (show (1 : ℂ) = 0 from congrFun (congrFun h 2) 3)
  refine ⟨(g • s).camera j,?_,?_⟩
  · rw [point_eq _ hn]
    exact ((g • s).camera j).point.mk_rep.symm.trans
      ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨u,hu⟩).symm
  · change Valid _ (normWorld (worldCoords x))
    rw [← show (g • s).world = normWorld (worldCoords x) from hw]
    exact (g • s).valid j

theorem valid_near (x : SourceCoord t m) (j : Fin m)
    (hv : point (cameraCoords x j) ∈ validCameras (fixedWorld x)) :
    ∀ᶠ y in 𝓝 x, point (cameraCoords y j) ∈ validCameras (fixedWorld x) := by
  obtain ⟨S,hS⟩ := isOpen_zariski_iff.mp ((matAtlas ℂ).isOpen_iff.mp
    (isOpen_validCameras (fixedWorld x)) 11)
  obtain ⟨p,hp,hne⟩ := (Set.ext_iff.mp hS (cameraCoords x j)).mp hv
  have hc : Continuous fun y : SourceCoord t m => cameraCoords y j :=
    continuous_pi fun _ => continuous_apply _
  filter_upwards [hc.continuousAt.eventually ((OpenBox.continuous_eval p).continuousAt.eventually_ne hne)]
    with y hy
  exact (Set.ext_iff.mp hS _).mpr ⟨p,hp,hy⟩

theorem photo_ordered {x : SourceCoord t m} (j : Fin m) (hx : InChart r2 x)
    {c : Camera ℂ} (hc : c.point = point (cameraCoords x j)) (v : Valid c (fixedWorld x)) :
    v.ordered = chart t m (photo t m x) j := by
  let C := normCamera (cameraCoords x j)
  have hn : C ≠ 0 := fun h => one_ne_zero (show (1 : ℂ) = 0 from congrFun (congrFun h 2) 3)
  rw [point_eq _ hn] at hc
  have hr : C.rank = 3 := by
    have h := c.rank_eq
    rw [hc] at h
    exact h
  have he : c = Camera.mk' C hr := Camera.ext hc
  subst c
  funext i
  change imageLine (Camera.mk' C hr) _ (v.visible i) = _
  rw [imageLine_mk hr (normWorld_isBasis (worldCoords x) i) (v.visible i)]
  have h2 : lineVec C (normLines (worldCoords x) i) 2 ≠ 0 := hx j i
  change Projectivization.mk ℂ _ _ = Projectivization.mk ℂ
    (homog (d := 2) 2 (fun k => photo t m x (j,i,k))) _
  apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
  refine ⟨Units.mk0 _ h2,?_⟩
  ext a
  simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  revert a
  refine (Fin.forall_iff_succAbove (2 : Fin 3)).2 ⟨?_,fun k => ?_⟩
  · rw [homog_same,mul_one]; rfl
  · rw [homog_succAbove,show photo t m x = _ from imaging_normLift_eq_ratMap x]
    simp only [Zariski.ratMap,eval_normImgNum,eval_normImgDen]
    exact mul_div_cancel₀ _ h2

/-- A Euclidean neighborhood in one matrix chart meets every nonempty Zariski open. -/
theorem meet_camera_open {O : Set (ℙ ℂ (Matrix (Fin 3) (Fin 4) ℂ))}
    (ho : IsOpen[(matAtlas ℂ).topology] O) (hn : O.Nonempty)
    (z : Motion) {P : Motion → Prop} (hp : ∀ᶠ a in 𝓝 0, P a) :
    ∃ a, P a ∧ point (z + a) ∈ O := by
  obtain ⟨p,hp',h⟩ := (matAtlas ℂ).genericIn_preimage_chart 11 isIrreducible_cameraSpace
    ⟨0,trivial⟩ (GenericOn.of_isOpen ho (by simpa using hn))
  have hn' : p ≠ 0 := fun hz => hp' (hz.symm ▸ Ideal.zero_mem _)
  have ht : Tendsto (fun b : Motion => b - z) (𝓝 z) (𝓝 0) := by
    simpa using (show Continuous (fun b : Motion => b-z) by fun_prop).tendsto z
  obtain ⟨U,hU,hu,hz⟩ := mem_nhds_iff.mp (ht.eventually hp)
  obtain ⟨b,hb,he⟩ := OpenBox.exists_eval_ne_zero_of_open_complex hu ⟨z,hz⟩ hn'
  exact ⟨b-z,hU hb,by rw [add_sub_cancel]; exact h b trivial he⟩

theorem dense_camera {w v : World ℂ n} (z : Motion)
    (h : ∀ᶠ a in 𝓝 (0 : Motion), ∀ (c : Camera ℂ) (u : Valid c w),
      c.point = point (z+a) → u.ordered ∈ worldVariety v) :
    worldVariety w ⊆ worldVariety v := by
  let := (VA n).topology
  apply closure_minimal _ (isClosed_worldVariety v)
  rintro _ ⟨c,u,rfl⟩
  by_contra hn
  obtain ⟨a,ha,d,hd,he,hout⟩ := meet_camera_open
    (isOpen_worldView_preimage w (isClosed_worldVariety v).isOpen_compl)
    ⟨_,c,u,rfl,hn⟩ z h
  exact hout (ha d hd he)

theorem view_mem {x : SourceCoord t m} (j : Fin m) (hx : InChart r2 x)
    (hv : point (cameraCoords x j) ∈ validCameras (fixedWorld x)) (σ : LinePerm (5+t)) :
    chart t m (photo t m x) j ∘ σ ∈ worldViewImage (fixedWorld x ∘ σ) := by
  obtain ⟨c,hc,v⟩ := hv
  refine ⟨c,v.select σ.toEmbedding,?_⟩
  rw [← photo_ordered j hx hc v]
  rfl

theorem branch_subset [NeZero m] {x y : SourceCoord t (m+1)}
    {g : Fin (m+1) → LinePerm (5+t)} (hm : Matched g x y)
    (hx : InChart r2 x) (hy : InChart r2 y) (j : Fin (m+1))
    (hv : point (cameraCoords y j) ∈ validCameras (fixedWorld y)) :
    worldVariety (fixedWorld x) ⊆ worldVariety (fixedWorld y ∘ (g j).symm) := by
  obtain ⟨τ,_,he,_,ht,_⟩ := hm
  have hc := ht.mono fun _ h => h.2
  have htau : Tendsto (fun a => τ (move x j a)) (𝓝 0) (𝓝 y) := by
    rw [← he]
    exact hc.self_of_nhds.1.1.hasFDerivAt.continuousAt.tendsto.comp (move_tendsto x j)
  apply dense_camera (cameraCoords x j)
  filter_upwards [(move_tendsto x j).eventually hx.eventually,
    (move_tendsto x j).eventually hc,local_world hc j,htau.eventually hy.eventually,
    htau.eventually (valid_near y j hv)] with a ha hca hw hb hvalid
  have ew : fixedWorld (τ (move x j a)) = fixedWorld y := congrArg normWorld
    (hw.trans (congrArg worldCoords he))
  intro c u hu
  have ex : fixedWorld (move x j a) = fixedWorld x := congrArg normWorld (move_world _ _ _)
  have ex' : u.ordered = chart t (m+1) (photo t (m+1) (move x j a)) j := by
    rw [← move_camera] at hu
    have eq := photo_ordered j ha hu
    generalize fixedWorld (move x j a) = w at eq ex
    subst w
    exact eq u
  rw [← ew] at hvalid ⊢
  apply subset_worldViewImage_worldVariety
  have hm' := view_mem j hb hvalid (g j).symm
  rw [hca.2.1,chart_action] at hm'
  rw [ex']
  simpa [relabel,Function.comp_def] using hm'

theorem world_smul (w : World ℂ n) (a : PGL(4,ℂ)) :
    worldVariety (a • w) = worldVariety w := by
  have sub (v : World ℂ n) (b : PGL(4,ℂ)) :
      worldViewImage v ⊆ worldViewImage (b • v) := by
    rintro _ ⟨c,h,rfl⟩
    exact ⟨_,h.smul b,h.ordered_smul b⟩
  have h := sub (a • w) a⁻¹
  rw [inv_smul_smul] at h
  unfold worldVariety
  rw [Set.Subset.antisymm h (sub w a)]

theorem represented_world {s : SceneT t m} {x : SourceCoord t m} (hx : Represents s x)
    (σ : LinePerm (5+t)) :
    worldVariety (fixedWorld x ∘ σ) = worldVariety (s.world ∘ σ) := by
  obtain ⟨a,ha,_⟩ := hx
  rw [show fixedWorld x = (a • s).world from ha.symm]
  exact world_smul (s.world ∘ σ) a

theorem branch_worlds [NeZero m] (hn : 6 ≤ 5+t)
    {h : DataT t (m+1)} (hm : Branches.Middle t m h) (hc : h ∈ Set.range (chart t (m+1)))
    {s r : SceneT t (m+1)} (hs : s.ordered = h) (hw : General s.world)
    {g : Fin (m+1) → LinePerm (5+t)} (hg : Stable g) (hr : r.ordered = relabel g h)
    (j : Fin (m+1)) :
    worldVariety s.world = worldVariety (r.world ∘ (g j).symm) := by
  obtain ⟨z,rfl⟩ := hc
  obtain ⟨_,hu,hv,hpair⟩ := hm.2 g hg
  obtain ⟨x,hx⟩ := hu s hs
  obtain ⟨y,hy⟩ := hv r hr
  have ha := (represents_photo hx hs).1
  have hb := (represents_photo hy (hr.trans (chart_action g z).symm)).1
  have sub := branch_subset (hpair s r x y hs hr hx hy) ha hb j (chart_valid hy j)
  have he : worldVariety (fixedWorld x) = worldVariety s.world :=
    represented_world hx (Equiv.refl _)
  rw [he,represented_world hy] at sub
  exact Extra.variety_eq hn hw ⟨_,r.camera j,rfl,(r.valid j).select (g j).symm.toEmbedding⟩ sub

theorem same_permutation (hn : 6 ≤ n) {w v : World ℂ n} (hw : General w)
    {σ τ : LinePerm n} (hs : worldVariety w = worldVariety (v ∘ σ.symm))
    (ht : worldVariety w = worldVariety (v ∘ τ.symm)) :
    σ = τ := by
  let π := τ.symm.trans σ
  have hπ : π = 1 := by
    apply perm_trivial hn hw
    intro p hp
    rw [ht]
    have he : v ∘ τ.symm = (v ∘ σ.symm) ∘ π.toEmbedding := by
      funext i
      change v (τ.symm i) = v (σ.symm (σ (τ.symm i)))
      rw [Equiv.symm_apply_apply]
    have hn' : (validCameras (v ∘ σ.symm)).Nonempty := by
      by_contra hem
      have hem' : worldViewImage (v ∘ σ.symm) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro _ ⟨c,hc,_⟩
        exact hem ⟨_,c,rfl,hc⟩
      rw [hs] at hp
      unfold worldVariety at hp
      let := (VA n).topology
      rw [hem',closure_empty] at hp
      exact hp
    rw [he,← project_world hn']
    exact @subset_closure _ (VA n).topology _ _ ⟨p,hs ▸ hp,rfl⟩
  apply Equiv.ext; intro i
  have e := DFunLike.congr_fun hπ (τ i)
  change σ (τ.symm (τ i)) = τ i at e
  rwa [Equiv.symm_apply_apply] at e

theorem ordered_rigid (hn : 6 ≤ n) {s r : Scene ℂ n (Fin m)}
    (hw : General s.world) (hv : General r.world) (hs : Extra.Rigid s)
    (he : worldVariety s.world = worldVariety r.world) (ho : s.ordered = r.ordered) :
    ∃ a : PGL(4,ℂ), a • s = r := by
  obtain ⟨a,ha⟩ := ordered_equiv hn hw hv he
  have eq : a • s.world = r.world := funext ha
  have h : (a⁻¹ • r).world = s.world := by
    rw [Scene.smul_world,← eq,inv_smul_smul]
  have hid : a⁻¹ • r = s := by
    apply Scene.ext h
    funext j
    have aux (w : World ℂ n) (d : Camera ℂ) (u : Valid d w) (e : w = s.world)
        (e' : u.ordered = (s.valid j).ordered) : d = s.camera j := by
      subst w
      apply hs j d u
      change u.observation = (s.valid j).observation
      ext l
      rw [Valid.mem_observation,Valid.mem_observation,e']
    exact aux _ _ ((a⁻¹ • r).valid j) h (congrFun ((Scene.ordered_smul _ r).trans ho.symm) j)
  exact ⟨a,by rw [← hid,smul_inv_smul]⟩

def GoodOrbit (s : Scene ℂ n (Fin m)) :=
  ∃ a : PGL(4,ℂ), General (a • s).world ∧ Extra.Rigid (a • s)

theorem generic_orbits (hn : 6 ≤ n) (hm : 2 ≤ m)
    (hd : 4*n + 11*m - 15 ≤ (imageAtlas ℂ n (Fin m)).zdim (orderedVariety ℂ n (Fin m))) :
    GenericOn (imageAtlas ℂ n (Fin m)).topology
      {h | ∀ s : Scene ℂ n (Fin m), s.ordered = h → GoodOrbit s}
      (orderedVariety ℂ n (Fin m)) := by
  have hi : IsSceneInvariant (GoodOrbit (n := n) (m := m)) := by
    rintro g s ⟨a,ha⟩
    exact ⟨a*g⁻¹,by rw [mul_smul,inv_smul_smul]; exact ha⟩
  have hu : GenericOn (sourceAtlas ℂ n (Fin m)).topology
      (Scene.toSource '' {s : Scene ℂ n (Fin m) | GoodOrbit s}) (validSet ℂ n (Fin m)) := by
    apply (GenericOn.inter isIrreducible_validSet (Extra.generic_source_orders n m)
      (Extra.generic_rigid hn m)).mono
    rintro _ ⟨⟨s,rfl⟩,hs,hr⟩
    refine ⟨s,⟨1,?_⟩,rfl⟩
    rw [one_smul]
    exact ⟨hs 1,hr s rfl⟩
  have hj : (⟨0,by omega⟩ : Fin m) ≠ ⟨1,by omega⟩ := by simp
  apply (genericOn_lifts_control_scene hj (by omega)
    (by simpa using hd) (P := fun _ : Unit => GoodOrbit (n := n))
    (fun _ => hi) (fun _ => hu)).mono
  exact fun _ h s hs => (h.2.2 s hs).2.2 ()

def OneClass (h : OrderedData ℂ n (Fin m)) :=
  ∃ s : Scene ℂ n (Fin m), s.ordered = h ∧
    ∀ r : Scene ℂ n (Fin m), r.ordered = h → ∃ a : PGL(4,ℂ), a • s = r

theorem OneClass.singleton {h : OrderedData ℂ n (Fin m)} (ho : OneClass h) :
    ∃ C, orderedSceneClassLifts h = {C} := by
  obtain ⟨s,hs,hu⟩ := ho
  refine ⟨Quotient.mk (MulAction.orbitRel PGL(4,ℂ) (Scene ℂ n (Fin m))) s,?_⟩
  ext C
  constructor
  · rintro ⟨r,rfl,hr⟩
    obtain ⟨a,ha⟩ := hu r hr
    exact Quotient.sound ⟨a,ha⟩
  · rintro (rfl : C = _)
    exact ⟨s,rfl,hs⟩

theorem OneClass.card {h : OrderedData ℂ n (Fin m)} (ho : OneClass h) :
    Nat.card (orderedSceneClassLifts h) = 1 := by
  obtain ⟨C,hc⟩ := ho.singleton
  rw [hc]
  simp

def Diagonal (g : Fin m → LinePerm n) := ∃ σ, g = fun _ => σ

theorem diagonal_stable {g : Fin m → LinePerm n} (h : Diagonal g) :
    relabel g '' orderedVariety ℂ n (Fin m) = orderedVariety ℂ n (Fin m) := by
  obtain ⟨σ,rfl⟩ := h
  exact diagonal_orderedVariety σ

variable [NeZero m]

theorem compare_all (hn : 6 ≤ 5+t) {h : DataT t (m+1)}
    (hm : Branches.Middle t m h) (hc : h ∈ Set.range (chart t (m+1)))
    (ho : ∀ s : SceneT t (m+1), s.ordered = h → GoodOrbit s) :
    OneClass h ∧ ∀ g : Fin (m+1) → LinePerm (5+t), Stable g ↔ Diagonal g := by
  obtain ⟨s,hs⟩ := hm.1
  obtain ⟨a,hw,hr⟩ := ho s hs
  have hs' := (Scene.ordered_smul a s).trans hs
  constructor
  · refine ⟨a • s,hs',fun r he => ?_⟩
    obtain ⟨b,hv,_⟩ := ho r he
    have hb := (Scene.ordered_smul b r).trans he
    have h1 : Stable (fun _ : Fin (m+1) => (1 : LinePerm (5+t))) :=
      diagonal_orderedVariety 1
    have eq : worldVariety (a • s).world = worldVariety (b • r).world :=
      branch_worlds hn hm hc hs' hw h1 (r := b • r) hb 0
    obtain ⟨c,hc'⟩ := ordered_rigid hn hw hv hr eq (hs'.trans hb.symm)
    exact ⟨b⁻¹*c,by rw [mul_smul,hc',inv_smul_smul]⟩
  · intro g
    refine ⟨fun hg => ?_,diagonal_stable⟩
    obtain ⟨r,he⟩ := (hm.2 g hg).1
    have eq := branch_worlds hn hm hc hs' hw hg he
    exact ⟨g 0,funext fun j => same_permutation hn hw (eq j) (eq 0)⟩

/-- The stabilizer assertion is global. Only the fiber assertion is generic. -/
def Result (n m : ℕ) :=
  (∀ g : Fin m → LinePerm n,
    relabel g '' orderedVariety ℂ n (Fin m) = orderedVariety ℂ n (Fin m) ↔ Diagonal g) ∧
  GenericOn (imageAtlas ℂ n (Fin m)).topology
    {h | OneClass h ∧ Nat.card (orderedSceneClassLifts h) = 1}
    (orderedVariety ℂ n (Fin m))

theorem result_of_branches (hn : 6 ≤ 5+t)
    (hi : Zariski.IsIrred (chartV t (m+1)))
    (hd : 4*(5+t) + 11*(m+1) - 15 ≤ Zariski.zdim (chartV t (m+1)))
    (hm : GenericOn (atlasT t (m+1)).topology
      {h | Branches.Middle t m h} (variety t (m+1))) :
    Result (5+t) (m+1) := by
  have hc : GenericOn (atlasT t (m+1)).topology
      (Set.range (chart t (m+1))) (variety t (m+1)) := by
    obtain ⟨y,hy⟩ := hi.nonempty
    exact GenericOn.of_isOpen ((atlasT t (m+1)).isOpen_range_chart r2) ⟨_,hy,y,rfl⟩
  have hd' : 4*(5+t) + 11*(m+1) - 15 ≤
      (atlasT t (m+1)).zdim (variety t (m+1)) := by
    rw [Atlas.zdim_eq_chart_zdim _ isIrreducible_orderedVariety hi.nonempty]
    exact hd
  have ho := generic_orbits hn (by have := NeZero.ne m; omega) hd'
  have hg := hm.inter isIrreducible_orderedVariety (hc.inter isIrreducible_orderedVariety ho)
  obtain ⟨_,_,hb,hr,ha⟩ := hg.nonempty
  refine ⟨(compare_all hn hb hr ha).2,hg.mono ?_⟩
  rintro _ ⟨_,hb',hr',ha'⟩
  have hu := (compare_all hn hb' hr' ha').1
  exact ⟨hu,hu.card⟩

theorem seven_five : Result 7 5 :=
  result_of_branches (t := 2) (m := 4) (by decide) exists_separating_seven_five.1
    zdim_orderedVariety_seven_five.ge middle_seven

theorem eight_four : Result 8 4 :=
  result_of_branches (t := 3) (m := 3) (by decide) exists_separating_eight_four.1
    zdim_orderedVariety_eight_four.ge middle_eight

omit [NeZero m] in
theorem proposition_nine (h : (n = 7 ∧ m = 5) ∨ (n = 8 ∧ m = 4)) : Result n m := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact seven_five
  · exact eight_four

end Unlabeled.Middle
