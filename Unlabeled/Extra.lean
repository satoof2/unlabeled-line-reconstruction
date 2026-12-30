module

public import Unlabeled.World
public import Unlabeled.Perm

/-! Separation by one additional view. -/
@[expose] public noncomputable section
namespace Unlabeled.Extra
open Topology TopologicalSpace World GramChart Zariski MvPolynomial
open scoped MatrixGroups LinearAlgebra.Projectivization Classical

variable {n k : ℕ} {ι : Type*}

/-- The true cameras must be identifiable even against special valid cameras. -/
def Rigid (s : Scene ℂ n ι) : Prop :=
  ∀ j (d : Camera ℂ) (u : Valid d s.world),
    u.observation = s.observation j → d = s.camera j

theorem same_class {s t : Scene ℂ n ι} (hs : Rigid s)
    (ho : t.observation = s.observation) (hw : s.world.toClass = t.world.toClass) :
    s.toClass = t.toClass := by
  obtain ⟨g,σ,hg⟩ := World.toClass_eq_iff.mp hw
  let a := (g⁻¹ • t).rename σ⁻¹
  have ha : a.world = s.world := by
    simp only [a,Scene.rename_world,Scene.smul_world,hg,inv_smul_smul]
    funext i
    simp
  have he : a.observation = s.observation := by
    rw [Scene.observation_rename,Scene.observation_smul,ho]
  have eq : a = s := by
    refine Scene.ext ha (funext fun j => ?_)
    have aux (w : World ℂ n) (d : Camera ℂ) (u : Valid d w) (h : w = s.world)
        (e : u.observation = s.observation j) : d = s.camera j := by
      subst w
      exact hs j d u e
    exact aux _ _ (a.valid j) ha (congrFun he j)
  exact eq ▸ (show a.toClass = t.toClass from
    Scene.toClass_eq_iff.mpr ⟨g,σ,by
      simp only [a,Scene.rename_rename,inv_mul_cancel,Scene.rename_one,smul_inv_smul]⟩)

theorem different_worlds {s t : Scene ℂ n ι} (hs : Rigid s)
    (ho : t.observation = s.observation) (hne : s.toClass ≠ t.toClass) :
    s.world.toClass ≠ t.world.toClass := fun h => hne (same_class hs ho h)

/-- One nonempty chart suffices to upgrade containment to equality. -/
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

def AllOrders (v : World ℂ n) := ∀ σ : LinePerm n, General (v ∘ σ)

theorem generic_orders (n : ℕ) :
    GenericOn (WA n).topology {v | AllOrders v} Set.univ := by
  have h := GenericOn.iInter irreducible_world fun σ : LinePerm n =>
    generic_select σ.toEmbedding (generic_world n)
  exact h.mono fun _ hv σ => Set.mem_iInter.mp hv.2 σ

def GoodClass (M : WorldClass ℂ n) :=
  ∃ v : World ℂ n, v.toClass = M ∧ AllOrders v

theorem avoid_one {w : World ℂ n} (hn : 6 ≤ n) (hw : General w)
    {M : WorldClass ℂ n} (hm : GoodClass M) (hne : w.toClass ≠ M) :
    GenericOn (matAtlas ℂ).topology
      {p | ∀ (c : Camera ℂ) (u : Valid c w), c.point = p → ¬ M.Explains u.observation}
      (validCameras w) := by
  obtain ⟨v,rfl,hv⟩ := hm
  let := (VA n).topology
  have key (σ : LinePerm n) : GenericOn (VA n).topology
      (worldVariety (v ∘ σ))ᶜ (worldVariety w) := by
    refine (GenericOn.of_isClosed_not_subset (isClosed_worldVariety (v ∘ σ))
      (V := worldVariety w) ?_).mono fun _ h => h.2
    intro h
    obtain ⟨g,hg⟩ := ordered_equiv hn hw (hv σ)
      (variety_eq hn hw ((hv σ).cameras hn) h)
    apply hne
    exact World.toClass_eq_iff.mpr ⟨g,σ⁻¹,by
      funext i
      change v i = g • w (σ⁻¹ i)
      rw [hg]
      simp⟩
  have hg := GenericOn.iInter (isIrreducible_worldVariety (hw.cameras hn)) key
  refine hg.preimage_worldView.mono ?_
  rintro p ⟨_,c,u,rfl,hu⟩ c' u' hc' he
  obtain rfl : c' = c := Camera.ext hc'
  obtain ⟨d,z,hz⟩ := (explains_toClass_iff v _).mp he
  obtain ⟨σ,hs,_⟩ := (z.observation_eq_iff u).mp hz.symm
  exact Set.mem_iInter.mp hu σ (subset_worldViewImage_worldVariety _
    ⟨d,z.select σ.toEmbedding,(funext hs).symm⟩)

def candidates (x : OrderedData ℂ n ι) :=
  ⋃ τ : ι → LinePerm n, worldClassLifts (relabel τ x)

theorem candidate_of_observation {s t : Scene ℂ n ι} (ho : t.observation = s.observation) :
    t.world.toClass ∈ candidates s.ordered := by
  obtain ⟨τ,hτ,_⟩ := (s.observation_eq_iff t).mp ho
  exact Set.mem_iUnion.mpr ⟨τ,t,rfl,hτ⟩

theorem generic_source_orders (n k : ℕ) :
    GenericOn (sourceAtlas ℂ n (Fin k)).topology
      {p | AllOrders p.1} (validSet ℂ n (Fin k)) := by
  let := (WA n).topology
  let := (sourceAtlas ℂ n (Fin k)).topology
  have hc : Continuous (Prod.fst : Source ℂ n (Fin k) → World ℂ n) := by
    refine continuous_def.mpr fun U hu => (sourceAtlas ℂ n (Fin k)).isOpen_iff.mpr fun a => ?_
    let φ : Vars n → MvPolynomial (SourceVar n (Fin k)) ℂ := fun i => X (.inl i)
    convert isOpen_ratPoint_preimage 1 φ ((WA n).isOpen_iff.mp hu a.1) using 1
    ext z
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,map_one,ne_eq,one_ne_zero,not_false_eq_true,true_and]
    have e : ratPoint 1 φ z = z ∘ Sum.inl := by funext i; simp [ratPoint,φ]
    rw [e]
    rfl
  obtain ⟨O,hO,⟨w,_,hw⟩,hs⟩ := generic_orders n
  obtain ⟨p,_⟩ := (validSet_nonempty (F := ℂ) (n := n) (ι := Fin k))
  obtain ⟨y,hy,hv⟩ := dense_validSet.inter_open_nonempty _ (hO.preimage hc) ⟨(w,p.2),hw⟩
  exact ⟨_,hO.preimage hc,⟨y,hv,hy⟩,fun _ hx => hs ⟨trivial,hx.2⟩⟩

def Controlled (x : OrderedData ℂ n ι) :=
  (candidates x).Finite ∧ ∀ M ∈ candidates x, GoodClass M

theorem generic_all_lifts (hn : 6 ≤ n) (hk : 2 ≤ k)
    (hnum : 4*n - 15 = k*(2*n - 11))
    (hdom : orderedVariety ℂ n (Fin k) = Set.univ)
    {U : Set (Source ℂ n (Fin k))} (hi : IsPGLInvariant (validSet ℂ n (Fin k) ∩ U))
    (hu : GenericOn (sourceAtlas ℂ n (Fin k)).topology U (validSet ℂ n (Fin k))) :
    GenericOn (imageAtlas ℂ n (Fin k)).topology {x | ∀ τ : Fin k → LinePerm n,
      (orderedSceneClassLifts (relabel τ x)).Finite ∧
      ∀ s : Scene ℂ n (Fin k), s.ordered = relabel τ x → s.toSource ∈ U} Set.univ := by
  have hd : 4*n + 11*k - 15 ≤ 2*n*k := by
    rw [Nat.mul_sub, mul_comm k, mul_comm k] at hnum
    have hle := Nat.mul_le_mul_right k (show 11 ≤ 2*n by omega)
    omega
  have h := genericOn_lifts_control_dominant (by omega) hk hdom hd
    (U := fun _ : Unit => U) (fun _ => hi) (fun _ => hu)
  let := (imageAtlas ℂ n (Fin k)).topology
  have ir := isIrreducible_orderedVariety (F := ℂ) (n := n) (ι := Fin k)
  rw [hdom] at ir
  have hall := GenericOn.iInter ir fun τ : Fin k → LinePerm n =>
    h.preimage_of_dominant (continuous_relabel τ) (Set.subset_univ _)
      (fun x _ => subset_closure ⟨relabel τ⁻¹ x,trivial,by
        rw [← relabel_mul,inv_mul_cancel]; rfl⟩)
  refine hall.mono fun x hx => ?_
  have H := Set.mem_iInter.mp hx.2
  exact fun τ => ⟨(H τ).1, fun s hs => ((H τ).2 s hs).2.2 ()⟩

theorem generic_candidates (hn : 6 ≤ n) (hk : 2 ≤ k)
    (hnum : 4*n - 15 = k*(2*n - 11))
    (hdom : orderedVariety ℂ n (Fin k) = Set.univ) :
    GenericOn (imageAtlas ℂ n (Fin k)).topology {x | Controlled x} Set.univ := by
  let U : Set (Source ℂ n (Fin k)) := {p | GoodClass p.1.toClass}
  have hi : IsPGLInvariant (validSet ℂ n (Fin k) ∩ U) := by
    intro g p hp
    refine ⟨isPGLInvariant_validSet g p hp.1,?_⟩
    have he : p.1.toClass = (g • p).1.toClass := World.toClass_eq_iff.mpr ⟨g,1,rfl⟩
    change GoodClass (g • p).1.toClass
    rw [← he]
    exact hp.2
  have h := generic_all_lifts hn hk hnum hdom hi
    ((generic_source_orders n k).mono fun p hp => ⟨p.1,rfl,hp.2⟩)
  refine h.mono fun x hx => ?_
  have H := hx.2
  refine ⟨Set.finite_iUnion fun τ => finite_worldClassLifts_of_finite (H τ).1,?_⟩
  intro M hm
  obtain ⟨τ,s,rfl,hs⟩ := Set.mem_iUnion.mp hm
  exact (H τ).2 s hs

theorem separate_last {w : World ℂ n} (hn : 6 ≤ n) (hw : General w)
    {x : OrderedData ℂ n ι} (hx : Controlled x) :
    GenericOn (matAtlas ℂ).topology
      {p | ∀ (c : Camera ℂ) (u : Valid c w), c.point = p →
        (∀ M ∈ candidates x, M.Explains u.observation → w.toClass = M) ∧
        ∀ (d : Camera ℂ) (z : Valid d w), z.observation = u.observation → d = c}
      (validCameras w) := by
  let I := {M // M ∈ candidates x ∧ w.toClass ≠ M}
  have : Finite I := (hx.1.subset (show {M | M ∈ candidates x ∧ w.toClass ≠ M} ⊆
    candidates x from fun _ h => h.1)).to_subtype
  have ir := isIrreducible_validCameras (hw.cameras hn)
  have ha := GenericOn.iInter ir fun i : I => avoid_one hn hw (hx.2 i.val i.property.1) i.property.2
  refine (ha.inter ir (generic_unordered_camera hn hw)).mono ?_
  rintro p ⟨_,hp,hc⟩ c u he
  refine ⟨?_,fun d z hz => (hc c u he d z hz).1⟩
  intro M hm hM
  by_contra hne
  exact Set.mem_iInter.mp hp (⟨M,hm,hne⟩ : I) c u he hM

/-! Chartwise elimination. Witnesses for inequivalence are observations
possible on one world but impossible on the other. -/
abbrev Point := ℙ ℂ (Matrix (Fin 3) (Fin 4) ℂ)
abbrev SA (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] := sourceAtlas ℂ n ι

def Match (p q : Source ℂ n ι) :=
  ∃ s t : Scene ℂ n ι, s.toSource = p ∧ t.toSource = q ∧ t.observation = s.observation

def one (w : World ℂ n) (c : Point) : Source ℂ n Unit := (w,fun _ => c)

def Split (w v : World ℂ n) :=
  ∃ c, one w c ∈ validSet ℂ n Unit ∧ ¬ ∃ d, Match (one w c) (one v d)

def Bad (p : Source ℂ n ι) :=
  ∃ q, Match p q ∧ Split p.1 q.1

def Ambiguous (p : Source ℂ n ι) (j : ι) :=
  ∃ d, Match (one p.1 (p.2 j)) (one p.1 d) ∧ p.2 j ≠ d

section Elimination
variable {A B : Type} [Finite A] [Finite B]
private abbrev PC (P : (A → ℂ) → Prop) := IsPolyConstructible {x | P x}

omit [Finite A] in
private theorem pc_fin {I : Type} [Finite I] {P : (A → ℂ) → I → Prop}
    (h : ∀ i, PC fun x => P x i) : PC fun x => ∃ i, P x i := by
  unfold PC
  rw [show {x | ∃ i, P x i} = ⋃ i, {x | P x i} by ext; simp]
  exact IsPolyConstructible.iUnion h

omit [Finite A] in
private theorem pc_all {I : Type} [Finite I] {P : (A → ℂ) → I → Prop}
    (h : ∀ i, PC fun x => P x i) : PC fun x => ∀ i, P x i := by
  unfold PC
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact IsPolyConstructible.iInter h

private theorem pc_ex {P : (A → ℂ) → (B → ℂ) → Prop}
    (h : PC fun z : A ⊕ B → ℂ => P (z ∘ Sum.inl) (z ∘ Sum.inr)) :
    PC fun x => ∃ y, P x y := h.setOf_exists

private theorem pc_chart {Y I : Type} [Finite I] (T : Atlas ℂ Y I B)
    {P : (A → ℂ) → Y → Prop}
    (h : ∀ i, PC fun z : A ⊕ B → ℂ => P (z ∘ Sum.inl) (T.chart i (z ∘ Sum.inr))) :
    PC fun x => ∃ y, P x y := by
  have e : (fun x => ∃ y, P x y) = (fun x => ∃ i y, P x (T.chart i y)) := by
    funext x
    apply propext
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨i,z,rfl⟩ := T.cover y
      exact ⟨i,z,hy⟩
    · rintro ⟨i,y,hy⟩
      exact ⟨_,hy⟩
  rw [e]
  exact pc_fin fun i => pc_ex (h i)

variable {J : Type} [Fintype J] [DecidableEq J]

omit [Finite A] in
private theorem pc_graph (a : SourcePivot n J) (b : J → Fin n → Fin 3)
    (f : SourceVar n J → A) (g : ImageVar n J → A) :
    PC fun x => ((SA n J).chart a (x ∘ f),(imageAtlas ℂ n J).chart b (x ∘ g)) ∈
      observationGraph ℂ n J := by
  simp only [mem_observationGraph_iff]
  refine pc_fin fun t => pc_fin fun e => ?_
  have h := (IsPolyConstructible.iInter fun k =>
    IsPolyConstructible.setOf_eq_zero (graphEq ℂ a b k)).inter
    (IsPolyConstructible.setOf_ne_zero (graphUnit ℂ a b t e))
  convert h.preimage_comp (Sum.elim f g) using 1
  ext x
  rw [show x ∘ Sum.elim f g = Sum.elim (x ∘ f) (x ∘ g) by funext i; cases i <;> rfl]
  simp

omit [Fintype J] [DecidableEq J] in
theorem match_iff (p q : Source ℂ n J) :
    Match p q ↔ ∃ τ : J → LinePerm n, ∃ y : OrderedData ℂ n J,
      (p,y) ∈ observationGraph ℂ n J ∧ (q,relabel τ y) ∈ observationGraph ℂ n J := by
  constructor
  · rintro ⟨s,t,rfl,rfl,h⟩
    obtain ⟨τ,hτ,_⟩ := (s.observation_eq_iff t).mp h
    exact ⟨τ,s.ordered,⟨s,rfl⟩,t,Prod.ext rfl hτ⟩
  · rintro ⟨τ,y,⟨s,hs⟩,t,ht⟩
    have he : s.ordered = y := congrArg Prod.snd hs
    have ht' : t.ordered = relabel τ s.ordered := he.symm ▸ (show t.ordered = relabel τ y from
      congrArg Prod.snd ht)
    refine ⟨s,t,congrArg Prod.fst hs,congrArg Prod.fst ht,funext fun j => ?_⟩
    exact ((s.valid j).observation_eq_iff (t.valid j)).mpr
      ⟨τ j,congrFun (congrFun ht' j),fun ρ hρ => Equiv.ext fun i =>
        (s.valid j).injective ((hρ i).symm.trans (congrFun (congrFun ht' j) i))⟩

theorem pc_match (a b : SourcePivot n J) (f g : SourceVar n J → A) :
    IsPolyConstructible {x : A → ℂ | Match ((SA n J).chart a (x ∘ f))
      ((SA n J).chart b (x ∘ g))} := by
  simp only [match_iff]
  refine pc_fin fun τ => pc_chart (imageAtlas ℂ n J) fun r => ?_
  exact (pc_graph a r (Sum.inl ∘ f) Sum.inr).inter
    (pc_graph b (fun j i => r j (τ j i)) (Sum.inl ∘ g)
      (fun i => Sum.inr (i.1,τ i.1 i.2.1,i.2.2)))

private abbrev pv (a : SourcePivot n J) (r : Fin 12) : SourcePivot n Unit :=
  (a.1,fun _ => r)

private abbrev ix (f : SourceVar n J → A) (g : Fin 11 → A) : SourceVar n Unit → A :=
  Sum.elim (fun i => f (.inl i)) (fun i => g i.2)

private theorem pc_split (a b : SourcePivot n J) (f g : SourceVar n J → A) :
    PC fun x => Split ((SA n J).chart a (x ∘ f)).1 ((SA n J).chart b (x ∘ g)).1 := by
  unfold Split
  refine pc_chart (matAtlas ℂ) fun r => ?_
  have hv := ((SA n Unit).isPolyConstructible_preimage_of_isOpen (pv a r)
    isOpen_validSet).preimage_comp (ix (Sum.inl ∘ f) (Sum.inr : Fin 11 → A ⊕ Fin 11))
  have hm : PC fun z : A ⊕ Fin 11 → ℂ => ∃ d,
      Match (one ((SA n J).chart a (z ∘ Sum.inl ∘ f)).1 ((matAtlas ℂ).chart r (z ∘ Sum.inr)))
        (one ((SA n J).chart b (z ∘ Sum.inl ∘ g)).1 d) := by
    refine pc_chart (matAtlas ℂ) fun s => ?_
    exact pc_match (pv a r) (pv b s) (ix (Sum.inl ∘ Sum.inl ∘ f) (Sum.inl ∘ Sum.inr))
      (ix (Sum.inl ∘ Sum.inl ∘ g) Sum.inr)
  exact hv.inter hm.compl

theorem constructible_bad (a : SourcePivot n J) :
    IsPolyConstructible ((SA n J).chart a ⁻¹' {p | Bad p}) := by
  change PC fun x => ∃ q, Match ((SA n J).chart a x) q ∧ Split ((SA n J).chart a x).1 q.1
  refine pc_chart (SA n J) fun b => ?_
  exact (pc_match a b Sum.inl Sum.inr).inter (pc_split a b Sum.inl Sum.inr)

omit [Finite A] in
private theorem pc_eq (r s : Fin 12) (f g : Fin 11 → A) :
    PC fun z => (matAtlas ℂ).chart r (z ∘ f) = (matAtlas ℂ).chart s (z ∘ g) := by
  let H := homog (d := 11) r (X (R := ℂ) ∘ f)
  have he (z : A → ℂ) : eval z ∘ H = homog r (z ∘ f) := by
    rw [show H = _ from rfl, map_homog]
    simp [Function.comp_def]
  have e (z : A → ℂ) : (matAtlas ℂ).chart r (z ∘ f) = (matAtlas ℂ).chart s (z ∘ g) ↔
      eval z (H s) ≠ 0 ∧ ∀ i, eval z (X (g i) * H s - H (s.succAbove i)) = 0 := by
    have h (i) := congrFun (he z) i
    simp only [Function.comp_apply] at h
    simp only [map_sub,map_mul,eval_X,sub_eq_zero,h]
    exact mk_eq_projChart_iff (matEquiv ℂ) (v := homog r (z ∘ f))
      (fun h0 => by have hh := congrFun ((matEquiv ℂ).map_eq_zero_iff.mp h0) r; simp at hh) s _
  simp only [e]
  exact (IsPolyConstructible.setOf_ne_zero _).inter
    (pc_all fun _ => IsPolyConstructible.setOf_eq_zero _)

theorem constructible_ambiguous (a : SourcePivot n J) (j : J) :
    IsPolyConstructible ((SA n J).chart a ⁻¹' {p | Ambiguous p j}) := by
  change PC fun x => Ambiguous ((SA n J).chart a x) j
  unfold Ambiguous
  refine pc_chart (matAtlas ℂ) fun r => ?_
  let f : Fin 11 → SourceVar n J ⊕ Fin 11 := fun i => Sum.inl (.inr (j,i))
  exact (pc_match (pv a (a.2 j)) (pv a r) (ix Sum.inl f) (ix Sum.inl Sum.inr)).inter
    (pc_eq (a.2 j) r f Sum.inr).compl

end Elimination

theorem one_valid {w : World ℂ n} {p : Point} (hp : one w p ∈ validSet ℂ n Unit) :
    p ∈ validCameras w := by
  obtain ⟨s,hs⟩ := hp
  have hw : s.world = w := congrArg Prod.fst hs
  exact ⟨s.camera (),congrFun (congrArg Prod.snd hs) (),hw ▸ s.valid ()⟩

theorem one_match {w v : World ℂ n} {c : Camera ℂ} (u : Valid c w) {p : Point} :
    Match (one w c.point) (one v p) ↔
      ∃ (d : Camera ℂ) (z : Valid d v), d.point = p ∧ z.observation = u.observation := by
  let a : Scene ℂ n Unit := ⟨w,fun _ => c,fun _ => u⟩
  constructor
  · rintro ⟨s,⟨v',d,h⟩,hs,ht,ho⟩
    obtain rfl : s = a := Scene.toSource_injective hs
    obtain rfl : v' = v := congrArg Prod.fst ht
    exact ⟨d (),h (),congrFun (congrArg Prod.snd ht) (),congrFun ho ()⟩
  · rintro ⟨d,z,rfl,h⟩
    exact ⟨a,⟨v,fun _ => d,fun _ => z⟩,rfl,rfl,funext fun _ => h⟩

theorem split_iff {w v : World ℂ n} (hn : 6 ≤ n) (hw : General w)
    (hv : GoodClass v.toClass) : Split w v ↔ w.toClass ≠ v.toClass := by
  constructor
  · rintro ⟨p,hp,h⟩ he
    obtain ⟨c,rfl,u⟩ := one_valid hp
    have he' : v.toClass.Explains u.observation := he ▸
      (show w.toClass.Explains u.observation from ⟨w,c,u,rfl,rfl⟩)
    obtain ⟨d,z,hz⟩ := (explains_toClass_iff v _).mp he'
    exact h ⟨d.point,(one_match u).mpr ⟨d,z,rfl,hz⟩⟩
  · intro h
    obtain ⟨_,⟨c,rfl,u⟩,hc⟩ := (avoid_one hn hw hv h).nonempty
    refine ⟨c.point,⟨⟨w,fun _ => c,fun _ => u⟩,rfl⟩,?_⟩
    rintro ⟨p,hp⟩
    obtain ⟨d,z,_,hz⟩ := (one_match u).mp hp
    exact hc c u rfl ⟨v,d,z,rfl,hz⟩

theorem generic_compl {m : ℕ} (E : Set (Source ℂ n (Fin m)))
    (h : ∀ a, IsPolyConstructible ((SA n (Fin m)).chart a ⁻¹' E))
    (hne : ¬ GenericOn (SA n (Fin m)).topology E (validSet ℂ n (Fin m))) :
    GenericOn (SA n (Fin m)).topology Eᶜ (validSet ℂ n (Fin m)) := by
  let T := SA n (Fin m)
  obtain ⟨a,ha⟩ := T.exists_chart_nonempty validSet_nonempty
  have ir := T.isIrred_preimage_chart a isIrreducible_validSet ha
  exact T.genericOn_of_chart_genericIn a
    (((h a).genericIn_or_compl ir).resolve_left fun he => hne (T.genericOn_of_chart_genericIn a he))

def vary (p : Source ℂ n (Fin k)) (j : Fin k) (d : Point) : Source ℂ n (Fin k) :=
  (p.1,fun l => if l = j then d else p.2 l)

private theorem isOpen_polyMap_preimage {A B : Type} (φ : B → MvPolynomial A ℂ)
    {U : Set (B → ℂ)} (hU : IsOpen[zariski ℂ B] U) :
    IsOpen[zariski ℂ A] (polyMap φ ⁻¹' U) := by
  obtain ⟨S, rfl⟩ := isOpen_zariski_iff.mp hU
  refine isOpen_zariski_iff.mpr ⟨(aeval φ) '' S, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.exists_mem_image, ← Zariski.eval_polyMap]

theorem continuous_vary (p : Source ℂ n (Fin k)) (j : Fin k) :
    @Continuous _ _ (matAtlas ℂ).topology (SA n (Fin k)).topology (vary p j) := by
  let := (matAtlas ℂ).topology
  let := (SA n (Fin k)).topology
  obtain ⟨a,x,rfl⟩ := (SA n (Fin k)).cover p
  refine continuous_def.mpr fun U hu => (matAtlas ℂ).isOpen_iff.mpr fun r => ?_
  let b : SourcePivot n (Fin k) := (a.1,fun l => if l = j then r else a.2 l)
  let φ : SourceVar n (Fin k) → MvPolynomial (Fin 11) ℂ :=
    Sum.elim (fun i => C (x (.inl i))) (fun i => if i.1 = j then X i.2 else C (x (.inr i)))
  have he (y : Fin 11 → ℂ) :
      (SA n (Fin k)).chart b (polyMap φ y) =
        vary ((SA n (Fin k)).chart a x) j ((matAtlas ℂ).chart r y) := by
    refine Prod.ext (funext fun i => ?_) (funext fun l => ?_)
    · change lineChart (a.1 i) (fun k => eval y (C (x (.inl (i,k))))) =
        lineChart (a.1 i) (fun k => x (.inl (i,k)))
      simp
    · change (matAtlas ℂ).chart (b.2 l) (fun k => eval y (φ (.inr (l,k)))) =
        if l = j then _ else (matAtlas ℂ).chart (a.2 l) (fun k => x (.inr (l,k)))
      by_cases hl : l = j <;> simp [b,φ,hl]
  convert isOpen_polyMap_preimage φ ((SA n (Fin k)).isOpen_iff.mp hu b) using 1
  ext y
  simp only [Set.mem_preimage,he]

/-- A constructible exception cannot contain an open set if one camera
can be varied away from it over generic generators. -/
theorem generic_vary (j : Fin k) (E : Set (Source ℂ n (Fin k)))
    (hc : ∀ a, IsPolyConstructible ((SA n (Fin k)).chart a ⁻¹' E))
    {D : Set (Source ℂ n (Fin k))}
    (hd : GenericOn (SA n (Fin k)).topology D (validSet ℂ n (Fin k)))
    (h : ∀ s : Scene ℂ n (Fin k), s.toSource ∈ D →
      GenericOn (matAtlas ℂ).topology {d | vary s.toSource j d ∉ E} (validCameras s.world)) :
    GenericOn (SA n (Fin k)).topology Eᶜ (validSet ℂ n (Fin k)) := by
  let := (SA n (Fin k)).topology
  let := (matAtlas ℂ).topology
  apply generic_compl E hc
  rintro ⟨O,ho,hn,hs⟩
  obtain ⟨_,⟨s,rfl⟩,hD,hO⟩ := (hd.inter isIrreducible_validSet
    (GenericOn.of_isOpen ho hn)).nonempty
  have hv : (validCameras s.world).Nonempty := ⟨_,s.camera j,rfl,s.valid j⟩
  have he : vary s.toSource j (s.camera j).point = s.toSource := by
    refine Prod.ext rfl (funext fun l => ?_)
    change (if l = j then _ else (s.camera l).point) = (s.camera l).point
    by_cases hl : l = j <;> simp [hl]
  have hg : GenericOn (matAtlas ℂ).topology
      (vary s.toSource j ⁻¹' (validSet ℂ n (Fin k) ∩ O)) (validCameras s.world) := by
    apply GenericOn.of_isOpen ((isOpen_validSet.inter ho).preimage (continuous_vary _ _))
    exact ⟨_,⟨s.camera j,rfl,s.valid j⟩,show vary s.toSource j (s.camera j).point ∈ validSet ℂ n (Fin k) ∩ O by
      rw [he]; exact ⟨⟨s,rfl⟩,hO⟩⟩
  obtain ⟨_,_,hbad,hgood⟩ := (hg.inter (isIrreducible_validCameras hv) (h s hD)).nonempty
  exact hgood (hs hbad)

theorem generic_rigid (hn : 6 ≤ n) (k : ℕ) :
    GenericOn (SA n (Fin k)).topology
      {p | ∀ s : Scene ℂ n (Fin k), s.toSource = p → Rigid s} (validSet ℂ n (Fin k)) := by
  have key (j : Fin k) : GenericOn (SA n (Fin k)).topology
      {p | Ambiguous p j}ᶜ (validSet ℂ n (Fin k)) := by
    refine generic_vary j _ (fun a => constructible_ambiguous a j) (generic_source_orders n k) ?_
    intro s hs
    have hw : General s.world := hs (1 : LinePerm n)
    refine (generic_unordered_camera hn hw).mono ?_
    rintro p ⟨⟨c,rfl,u⟩,hc⟩ ⟨d,hm,hd⟩
    have e : (vary s.toSource j c.point).2 j = c.point := by simp [vary]
    rw [e] at hm hd
    obtain ⟨b,z,rfl,hz⟩ := (one_match u).mp hm
    exact hd (congrArg Camera.point (hc c u rfl b z hz).1.symm)
  refine (GenericOn.iInter isIrreducible_validSet key).mono ?_
  rintro _ ⟨_,h⟩ s rfl j d u ho
  by_contra hne
  exact Set.mem_iInter.mp h j ⟨d.point,(one_match (s.valid j)).mpr ⟨d,u,rfl,ho⟩,
    fun he => hne (Camera.ext he.symm)⟩

/-- Use index zero for the extra view and the successor indices for the prefix. -/
def front (p : Source ℂ n (Fin (k+1))) : Source ℂ n (Fin k) := (p.1,p.2 ∘ Fin.succ)

theorem continuous_front (n k : ℕ) :
    @Continuous _ _ (SA n (Fin (k+1))).topology (SA n (Fin k)).topology front := by
  let := (SA n (Fin (k+1))).topology
  let := (SA n (Fin k)).topology
  refine continuous_def.mpr fun U hu => (SA n (Fin (k+1))).isOpen_iff.mpr fun a => ?_
  let f : SourceVar n (Fin k) → SourceVar n (Fin (k+1)) :=
    Sum.map id (fun i => (i.1.succ,i.2))
  let b : SourcePivot n (Fin k) := (a.1,a.2 ∘ Fin.succ)
  convert isOpen_polyMap_preimage (X ∘ f) ((SA n (Fin k)).isOpen_iff.mp hu b) using 1
  ext x
  have he : polyMap (X ∘ f) x = x ∘ f := by funext i; simp [polyMap]
  rw [Set.mem_preimage,Set.mem_preimage,Set.mem_preimage,he]
  rfl

theorem generic_front (hn : 6 ≤ n) (hk : 2 ≤ k)
    (hnum : 4*n - 15 = k*(2*n - 11))
    (hdom : orderedVariety ℂ n (Fin k) = Set.univ) :
    GenericOn (SA n (Fin (k+1))).topology
      {p | ∀ s : Scene ℂ n (Fin k), s.toSource = front p → Controlled s.ordered}
      (validSet ℂ n (Fin (k+1))) := by
  have hg := generic_candidates hn hk hnum hdom
  rw [← hdom] at hg
  have hp := hg.preimage_ordered_source
  have surj : Function.Surjective (front (n := n) (k := k)) := by
    intro p
    exact ⟨(p.1,Fin.cons (p.2 ⟨0,by omega⟩) p.2),Prod.ext rfl
      (funext fun i => by simp [front])⟩
  let := (SA n (Fin (k+1))).topology
  let := (SA n (Fin k)).topology
  have hh := hp.preimage_of_dominant (continuous_front n k) (Set.subset_univ _)
    (S := Set.univ) (fun y _ => subset_closure (by
      obtain ⟨p,rfl⟩ := surj y
      exact ⟨p,trivial,rfl⟩))
  obtain ⟨O,ho,⟨p,_,hp'⟩,hs⟩ := hh
  obtain ⟨x,hx,hv⟩ := dense_validSet.inter_open_nonempty _ ho ⟨p,hp'⟩
  refine ⟨O,ho,⟨x,hv,hx⟩,?_⟩
  intro y hy s he
  obtain ⟨t,ht,ht'⟩ := hs (show y ∈ Set.univ ∩ O from ⟨trivial,hy.2⟩)
  obtain rfl : t = s := Scene.toSource_injective (ht'.trans he.symm)
  exact ht

def PrefixGood (p : Source ℂ n (Fin (k+1))) :=
  AllOrders p.1 ∧ ∀ s : Scene ℂ n (Fin k), s.toSource = front p → Controlled s.ordered

theorem generic_no_bad (hn : 6 ≤ n) (hk : 2 ≤ k)
    (hnum : 4*n - 15 = k*(2*n - 11))
    (hdom : orderedVariety ℂ n (Fin k) = Set.univ) :
    GenericOn (SA n (Fin (k+1))).topology {p | Bad p}ᶜ (validSet ℂ n (Fin (k+1))) := by
  have hp := (generic_source_orders n (k+1)).inter isIrreducible_validSet
    (generic_front hn hk hnum hdom)
  refine generic_vary 0 _ constructible_bad hp ?_
  intro s hs
  have hw : General s.world := hs.1 (1 : LinePerm n)
  have hc := hs.2 (s.restrict Fin.succ) rfl
  refine (separate_last hn hw hc).mono ?_
  rintro p ⟨⟨c,rfl,u⟩,h⟩ ⟨q,⟨a,t,ha,rfl,ho⟩,hsep⟩
  have hw' : a.world = s.world := congrArg Prod.fst ha
  have he : a.restrict Fin.succ = s.restrict Fin.succ := by
    refine Scene.ext hw' (funext fun i => Camera.ext ?_)
    have hh := congrFun (congrArg Prod.snd ha) i.succ
    simpa [vary,Scene.toSource,Scene.restrict] using hh
  have hm : t.world.toClass ∈ candidates (s.restrict Fin.succ).ordered := by
    apply candidate_of_observation (t := t.restrict Fin.succ)
    rw [← he,Scene.restrict_observation,Scene.restrict_observation,ho]
  have ha0 : a.restrict (fun _ : Unit => 0) =
      (⟨s.world,fun _ => c,fun _ => u⟩ : Scene ℂ n Unit) := by
    refine Scene.ext hw' (funext fun _ => Camera.ext ?_)
    have hh := congrFun (congrArg Prod.snd ha) 0
    simpa [vary,Scene.toSource,Scene.restrict] using hh
  have h0 : a.observation 0 = u.observation := congrFun (congrArg Scene.observation ha0) ()
  exact (split_iff hn hw (hc.2 _ hm)).mp hsep
    ((h c u rfl).1 _ hm ⟨t.world,t.camera 0,t.valid 0,rfl,(congrFun ho 0).trans h0⟩)

def Unique (s : Scene ℂ n ι) :=
  ∀ t : Scene ℂ n ι, t.observation = s.observation → s.toClass = t.toClass

theorem unique_of_good (hn : 6 ≤ n) {s : Scene ℂ n (Fin (k+1))}
    (hp : PrefixGood s.toSource) (hr : Rigid s) (hb : ¬ Bad s.toSource) : Unique s := by
  intro t ho
  apply same_class hr ho
  have hc := hp.2 (s.restrict Fin.succ) rfl
  have hm : t.world.toClass ∈ candidates (s.restrict Fin.succ).ordered :=
    candidate_of_observation (t := t.restrict Fin.succ) (by
      rw [Scene.restrict_observation,Scene.restrict_observation,ho])
  by_contra hne
  have hw : General s.world := hp.1 (1 : LinePerm n)
  exact hb ⟨t.toSource,⟨s,t,rfl,rfl,ho⟩,(split_iff hn hw (hc.2 _ hm)).mpr hne⟩

/-- Separation by a view, on a single nonempty Zariski open of generators. -/
theorem separation_by_view (hn : 6 ≤ n) (hk : 2 ≤ k)
    (hnum : 4*n - 15 = k*(2*n - 11))
    (hdom : orderedVariety ℂ n (Fin k) = Set.univ) :
    GenericOn (SA n (Fin (k+1))).topology
      {p | ∀ s : Scene ℂ n (Fin (k+1)), s.toSource = p → Unique s}
      (validSet ℂ n (Fin (k+1))) := by
  have hp := (generic_source_orders n (k+1)).inter isIrreducible_validSet
    (generic_front hn hk hnum hdom)
  have hg := (generic_rigid hn (k+1)).inter isIrreducible_validSet
    (generic_no_bad hn hk hnum hdom)
  refine (hp.inter isIrreducible_validSet hg).mono ?_
  rintro _ ⟨_,hP,hR,hB⟩ s rfl
  exact unique_of_good hn hP (hR s rfl) hB

def Distinguished (s : Scene ℂ n ι) :=
  ∀ t : Scene ℂ n ι, t.observation = s.observation →
    s.world.toClass = t.world.toClass → s.toClass = t.toClass

theorem generic_distinguished (hn : 6 ≤ n) (hk : 2 ≤ k)
    (hnum : 4*n - 15 = k*(2*n - 11))
    (hdom : orderedVariety ℂ n (Fin k) = Set.univ) :
    GenericOn (imageAtlas ℂ n (Fin k)).topology
      {x | ∀ τ : Fin k → LinePerm n, ∀ s : Scene ℂ n (Fin k),
        s.ordered = relabel τ x → Distinguished s} Set.univ := by
  let U := Scene.toSource '' {s : Scene ℂ n (Fin k) | Distinguished s}
  have hi : IsPGLInvariant U := by
    apply isPGLInvariant_image_toSource_iff.mpr
    intro g s hs t ho hw
    have e : s.toClass = (g • s).toClass := Scene.toClass_eq_iff.mpr ⟨g,1,rfl⟩
    rw [Scene.observation_smul] at ho
    exact e.symm.trans (hs t ho ((congrArg SceneClass.world e).trans hw))
  have hu : GenericOn (SA n (Fin k)).topology U (validSet ℂ n (Fin k)) := by
    refine (generic_rigid hn k).mono ?_
    rintro _ ⟨⟨s,rfl⟩,hs⟩
    exact ⟨s,fun _ ho hw => same_class (hs s rfl) ho hw,rfl⟩
  refine (generic_all_lifts hn hk hnum hdom (isPGLInvariant_validSet.inter hi) hu).mono ?_
  intro x hx τ s hs
  obtain ⟨a,ha,he⟩ := (hx.2 τ).2 s hs
  obtain rfl := Scene.toSource_injective he
  exact ha

theorem distinct_correspondences {s t : Scene ℂ n (Fin (k+1))}
    {x : OrderedData ℂ n (Fin (k+1))} {τ ρ : Fin (k+1) → LinePerm n}
    (h : Distinguished s) (hs : s.ordered = relabel τ x) (ht : t.ordered = relabel ρ x)
    (hne : normalizePerm τ ≠ normalizePerm ρ) :
    s.world.toClass ≠ t.world.toClass := by
  have e : t.ordered = relabel (τ⁻¹ * ρ) s.ordered := by
    rw [hs,← relabel_mul,mul_inv_cancel_left,ht]
  have ho : t.observation = s.observation := by
    funext j
    exact ((s.valid j).observation_eq_iff (t.valid j)).mpr
      ⟨_,congrFun (congrFun e j),fun π hπ => Equiv.ext fun i =>
        (s.valid j).injective ((hπ i).symm.trans (congrFun (congrFun e j) i))⟩
  intro hw
  obtain ⟨g,σ,rfl⟩ := Scene.toClass_eq_iff.mp (h t ho hw)
  rw [Scene.ordered_smul,Scene.ordered_rename] at e
  apply hne
  refine (normalizePerm_eq_iff τ ρ).mpr ⟨σ,fun j => ?_⟩
  have he : σ = (τ⁻¹ * ρ) j := Equiv.ext fun i =>
    (s.valid j).injective (congrFun (congrFun e j) i)
  rw [he,Pi.mul_apply,Pi.inv_apply,mul_inv_cancel_left]

end Unlabeled.Extra
