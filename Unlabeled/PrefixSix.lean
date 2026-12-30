module

public import Unlabeled.Six
public import Unlabeled.Real
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace Unlabeled.PrefixSix
open Six SixInput Filter MvPolynomial
open scoped Topology Matrix

variable {K : Type} [RCLike K]

/-- The full frame coordinates, including all camera scales and line bases. -/
def index : FrameVar 6 J ≃ D where
  toFun
    | .inl (i,b,s) => .inr (i,s,b)
    | .inr (j,k) => .inl (j,(finProdFinEquiv (m := 3) (n := 4)).symm k)
  invFun
    | .inr (i,s,b) => .inl (i,b,s)
    | .inl (j,q) => .inr (j,finProdFinEquiv q)
  left_inv := by rintro (⟨i,b,s⟩|⟨j,k⟩) <;> simp
  right_inv := by rintro (⟨j,q⟩|⟨i,s,b⟩) <;> simp

theorem frame_eq {z : Raw K} (hz : Admissible z) (u : frameSet K 6 J)
    (hu : u.val = z ∘ index) : frameMap u = (scene hz).toSource := by
  apply Prod.ext
  · funext i
    apply Line.ext
    simp only [frameMap,Line.ofBasis,hu]
    rfl
  · funext j
    have eq : matEquiv K (fun k => u.val (.inr (j,k))) = camOf z j := by
      ext a b
      change u.val (.inr (j,finProdFinEquiv (a,b))) = z (.inl (j,a,b))
      simp [hu,index]
    simp only [frameMap]
    exact Projectivization.mk_eq_mk_iff' K _ _ _ _ |>.mpr ⟨1,by rw [one_smul]; exact eq.symm⟩

abbrev Prescribed (U : Set (Source K 6 J)) :=
  GenericOn (sourceAtlas K 6 J).topology U (validSet K 6 J)

/-- A principal open in the redundant raw space suffices for each prescription. -/
theorem principal {U : Set (Source K 6 J)} (h : Prescribed U) :
    ∃ p : MvPolynomial D K, p ≠ 0 ∧
      ∀ z : Raw K, eval z p ≠ 0 → ∀ hz : Admissible z, (scene hz).toSource ∈ U := by
  obtain ⟨O,ho,⟨s,_,hs⟩,sub⟩ := h
  obtain ⟨u,hu⟩ := frameMap_surjective s
  have H := isRegular_frameMap.isOpen_preimage isOpen_frameSet ho
  obtain ⟨S,hS⟩ := isOpen_zariski_iff.mp H
  have hm : u.val ∈ Subtype.val '' (frameMap ⁻¹' O) :=
    ⟨u,show frameMap u ∈ O by rwa [hu],rfl⟩
  rw [hS] at hm
  obtain ⟨p,hp,hn⟩ := hm
  refine ⟨rename index p,?_,?_⟩
  · intro he
    have e := congrArg (eval (u.val ∘ index.symm)) he
    simp only [eval_rename,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id,map_zero] at e
    exact hn e
  · intro z hz ha
    rw [eval_rename] at hz
    have hm' : z ∘ index ∈ Subtype.val '' (frameMap ⁻¹' O) := by
      rw [hS]; exact ⟨p,hp,hz⟩
    obtain ⟨w,hw,he⟩ := hm'
    exact sub ⟨⟨scene ha,rfl⟩,frame_eq ha w he ▸ (show frameMap w ∈ O from hw)⟩

/-- First move into U using openness at b. Then move into V while
lifting back into the smaller neighborhood already inside U. -/
theorem follow {E T : Type*} [TopologicalSpace E] [TopologicalSpace T]
    (f : E → T) {a b : E} (ha : map f (𝓝 a) = 𝓝 (f a))
    (hb : map f (𝓝 b) = 𝓝 (f b)) (he : f a = f b)
    {U V : Set E} (hu : IsOpen U) (du : Dense U) (dv : Dense V)
    {P : E → E → Prop}
    (hp : ∀ᶠ z in 𝓝 (a,b), P z.1 z.2 ∧ map f (𝓝 z.1) = 𝓝 (f z.1) ∧
      map f (𝓝 z.2) = 𝓝 (f z.2)) :
    ∃ x ∈ U, ∃ y ∈ V, f x = f y ∧ P x y := by
  obtain ⟨L,hL,R,hR,h⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨L',hl,ol,al⟩ := mem_nhds_iff.mp hL
  obtain ⟨R',hr,orr,br⟩ := mem_nhds_iff.mp hR
  have H := image_mem_map (m := f) (orr.mem_nhds br)
  rw [hb,← he,← ha] at H
  obtain ⟨x,⟨hx,⟨y,hy,ey⟩⟩,xu⟩ := mem_closure_iff_nhds.mp (du a) _
    (inter_mem (ol.mem_nhds al) (show f ⁻¹' (f '' R') ∈ 𝓝 a from H))
  have reg := h (show (x,y) ∈ L ×ˢ R from ⟨hl hx,hr hy⟩)
  have H' := image_mem_map (m := f) (inter_mem (ol.mem_nhds hx) (hu.mem_nhds xu))
  rw [reg.2.1,← ey,← reg.2.2] at H'
  obtain ⟨v,⟨hv,⟨u,⟨hu',uu⟩,eu⟩⟩,vv⟩ := mem_closure_iff_nhds.mp (dv y) _
    (inter_mem (orr.mem_nhds hy) (show f ⁻¹' (f '' (L' ∩ U)) ∈ 𝓝 y from H'))
  exact ⟨u,uu,v,vv,eu,(h (show (u,v) ∈ L ×ˢ R from ⟨hl hu',hr hv⟩)).1⟩


theorem dense_principal {σ : Type} {p : MvPolynomial σ K} (hp : p ≠ 0) :
    Dense {x : σ → K | eval x p ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro W ho ⟨x,hx⟩
  obtain ⟨s,hs,hm,sub⟩ := OpenBox.exists_open_pi_subset ho hx
  have hi (i : σ) : (s i).Infinite := by
    let f : ℝ → K := fun t => x i + (t : K)
    have hc : Continuous f := continuous_const.add RCLike.continuous_ofReal
    have hinj : Function.Injective f := fun _ _ h => RCLike.ofReal_injective (add_left_cancel h)
    have hn : (f ⁻¹' s i).Nonempty := ⟨0,by simpa [f] using hm i⟩
    exact ((OpenBox.infinite_of_isOpen_real ((hs i).preimage hc) hn).image hinj.injOn).mono
      (Set.image_preimage_subset f _)
  by_contra h
  apply hp
  refine MvPolynomial.funext_set s hi fun y hy => ?_
  rw [map_zero]
  exact not_not.mp fun hn => h ⟨y,sub hy,hn⟩

private theorem extra_ready :
    ∀ᶠ u in 𝓝 (point K LINES A), ExtraValid u := by
  have hc (i : I) : Continuous fun u : Raw K => extra u i := by
    apply continuous_pi
    intro a
    fin_cases a <;> simp [extra,lineVec,cross_apply,Matrix.mulVec,dotProduct,linesOf] <;> fun_prop
  have hd (i j : I) : Continuous fun u : Raw K => extra u i ⨯₃ extra u j := by
    have hi := hc i
    have hj := hc j
    apply continuous_pi
    intro a
    fin_cases a <;> simp [cross_apply] <;> fun_prop
  have h : ExtraValid (point K LINES A) :=
    (valid_mk'_iff (rankC K) (fun i => Line.ofBasis_isBasis _ _ (independent K goodC i))).mp
      (validC K)
  simp only [ExtraValid,eventually_and,eventually_all]
  exact ⟨fun i => (hc i).continuousAt.eventually_ne (h.1 i),
    fun i j hij => (hd i j).continuousAt.eventually_ne (h.2 i j hij)⟩

/-- Lemma 13 for six lines. Neither condition needs to be orbit-invariant. -/
theorem two_prefixes {U V : Set (Source K 6 J)} (hU : Prescribed U) (hV : Prescribed V) :
    ∃ s t : Scene K 6 J, s.toSource ∈ U ∧ t.toSource ∈ V ∧ s.ordered = t.ordered ∧
      World.toClass s.world ≠ World.toClass t.world := by
  obtain ⟨p,hp,pu⟩ := principal hU
  obtain ⟨q,hq,qv⟩ := principal hV
  obtain ⟨r,ha,hb,he⟩ := common K
  have hA : Ready r (point K LINES A) :=
    ⟨admA K,ha,by rw [jac_point]; exact SixCert.surjectiveA K⟩
  have hB : Ready r (point K DUAL B) :=
    ⟨admB K,hb,by rw [jac_point]; exact SixCert.surjectiveB K⟩
  have H : ∀ᶠ z in 𝓝 (point K LINES A,point K DUAL B),
      Ready r z.1 ∧ Ready r z.2 ∧ ExtraValid z.1 ∧ separated z.1 z.2 :=
    (hA.near.prod_inl_nhds _).and ((hB.near.prod_inr_nhds _).and
      ((extra_ready.prod_inl_nhds _).and (separated_near K)))
  obtain ⟨x,hx,y,hy,e,rx,ry,hc,hs⟩ := follow (photo r)
    (photo_open ha hA.2.2) (photo_open hb hB.2.2) he
    (OpenBox.isOpen_setOf_eval_ne_zero p) (dense_principal hp) (dense_principal hq)
    (P := fun x y => Ready r x ∧ Ready r y ∧ ExtraValid x ∧ separated x y)
    (H.mono fun _ h => ⟨h,photo_open h.1.2.1 h.1.2.2,photo_open h.2.1.2.1 h.2.1.2.2⟩)
  exact ⟨scene rx.1,scene ry.1,pu x hx rx.1,qv y hy ry.1,
    ((scene_chart rx.1 r _).mpr ⟨rx.2.1,e⟩).trans
      ((scene_chart ry.1 r _).mpr ⟨ry.2.1,rfl⟩).symm,
    worlds_ne rx.1 ry.1 hc hs⟩

end Unlabeled.PrefixSix

