module

public import Unlabeled.PartialCost
public import Unlabeled.DegreeCount
public import Unlabeled.SixAgreement

/-! # Partial observations and extra cameras (Lemma 16)

The rank is computed on the true retained rows. The competitor uses independent
labels. The second projection of the incidence forgets the competitor, including
the witness cameras. Its fibers contain one simultaneous projective orbit.
The fixed-coordinate version uses only the first projection.
-/
@[expose] public noncomputable section
namespace Unlabeled.PartialFiber
open Zariski MvPolynomial Module Topology
open scoped Matrix MatrixGroups LinearAlgebra.Projectivization

variable {n : ℕ}
abbrev V (n : ℕ) := ImageVar n (Fin 3)

abbrev dataSet (n : ℕ) :=
  (imageAtlas ℂ n (Fin 3)).chart (fun _ _ => 2) ⁻¹' orderedImage ℂ n (Fin 3)

def readRows {ι κ : Type} (p : κ → ι) (x : ι → ℂ) : κ → ℂ := fun i => x (p i)

theorem read_le {ι κ : Type} [Finite ι] [Finite κ] (p : κ → ι) (S : Set (ι → ℂ)) :
    zdim (readRows p '' S) ≤ zdim S := by
  have e : readRows p = polyMap (fun i => X (p i)) := by
    funext x i
    simp [polyMap, readRows]
  rw [e]
  exact zdim_image_polyMap_le _ _

private theorem lift_open {n : ℕ} {c d : Camera ℂ} (h : c.center ≠ d.center) :
    GenericIn ((imageAtlas ℂ n (Fin 2)).chart (fun _ _ => 2) ⁻¹' twoViewLiftable c d)
      Set.univ := by
  let A := imageAtlas ℂ n (Fin 2)
  let := A.topology
  let q : Fin 2 → Fin n → Fin 3 := fun _ _ => 2
  have ho := isOpen_twoViewLiftable (n := n) c d
  obtain ⟨_, -, ⟨x,rfl⟩, hx⟩ := (isIrreducible_orderedData (F := ℂ) n (Fin 2)).isPreirreducible
    _ _ (A.isOpen_range_chart q) ho ⟨_,trivial,0,rfl⟩
      ⟨_,trivial,(twoViewLiftable_nonempty h).some_mem⟩
  exact genericOn_zariski_iff.mp (GenericOn.of_isOpen ((A.isOpen_iff.mp ho) q) ⟨x,trivial,hx⟩)

private theorem data_nonempty {s : ℕ} : ((imageAtlas ℂ n (Fin s)).chart (fun _ _ => 2) ⁻¹' orderedImage ℂ n (Fin s)).Nonempty := by
  obtain ⟨x,hx,_⟩ := (lift_open (n := n) (stdCam1_center_ne_stdCam2 (F := ℂ))).nonempty
  obtain ⟨s,hs⟩ := twoViewLiftable_subset_orderedImage _ _ hx
  exact ⟨fun r => x (0,r.2), ⟨s.world,fun _ => s.camera 0,fun _ => s.valid 0⟩,
    funext fun _ => congrFun hs 0⟩

abbrev affineLine (y : Fin 2 → ℂ) := projChart (LinearEquiv.refl ℂ (Fin 3 → ℂ)) 2 y

/-- A partially visible configuration suffices for membership in the projected
closure. Only the retained rows need nonzero denominators at this configuration. -/
theorem partial_realization {κ : Type} [Finite κ] (p : κ → V n)
    (w : World ℂ n) (d : Fin 3 → Camera ℂ) (z : κ → ℂ)
    (h : ∀ k, ∃ (v : Visible (d (p k).1) (w (p k).2.1)) (y : Fin 2 → ℂ),
      imageLine _ _ v = affineLine y ∧ z k = y (p k).2.2) :
    z ∈ zClosure (readRows p '' dataSet n) := by
  let A := sourceAtlas ℂ n (Fin 3)
  let := A.topology
  let B := imageAtlas ℂ n (Fin 3)
  let q : Fin 3 → Fin n → Fin 3 := fun _ _ => 2
  let U := Scene.toSource '' (Scene.ordered ⁻¹' Set.range (B.chart q))
  have ho := isOpen_ordered_preimage (B.isOpen_range_chart q)
  obtain ⟨y,s,hs⟩ := data_nonempty (n := n)
  have hd := dense_of_isOpen_source ho ⟨_,s, ⟨y,hs.symm⟩,rfl⟩
  obtain ⟨c,x,hx⟩ := A.cover (w,fun j => (d j).point)
  let den : κ → MvPolynomial (SourceVar n (Fin 3)) ℂ :=
    fun k => chartImage c X (p k).1 (p k).2.1 2
  let num : κ → MvPolynomial (SourceVar n (Fin 3)) ℂ :=
    fun k => chartImage c X (p k).1 (p k).2.1 ((2 : Fin 3).succAbove (p k).2.2)
  have ev (t : SourceVar n (Fin 3) → ℂ) (j i a) :
      eval t (chartImage c X j i a) = chartImage c t j i a :=
    congrFun (eval_chartImage c t j i) a
  have ex (k) : eval x (den k) ≠ 0 ∧ z k * eval x (den k) = eval x (num k) := by
    obtain ⟨v,b,hb,hz⟩ := h k
    let j := (p k).1
    let i := (p k).2.1
    have ep : (d j).point = Projectivization.mk ℂ (chartMat c x j) (chartMat_ne_zero c x j) :=
      congrFun (congrArg Prod.snd hx.symm) j
    have hr : (chartMat c x j).rank = 3 := by
      have e := (d j).rank_eq
      rwa [ep] at e
    have ec : d j = Camera.mk' (chartMat c x j) hr := Camera.ext ep
    have ew : w i = lineChart (c.1 i) (fun a => x (.inl (i,a))) :=
      congrFun (congrArg Prod.fst hx.symm) i
    change imageLine (d j) (w i) v = _ at hb
    rw [hz]
    change Visible (d j) (w i) at v
    revert v
    rw [ec,ew]
    intro v hb
    rw [imageLine_mk hr (lineChart_isBasis _ _) v] at hb
    have e := (mk_eq_projChart_iff (LinearEquiv.refl ℂ (Fin 3 → ℂ)) _ 2 b).mp hb
    unfold den num
    rw [ev,ev]
    exact ⟨e.1,e.2 _⟩
  let S := {t | ∀ k, eval t (den k) ≠ 0}
  let T := A.chart c ⁻¹' U
  have ht : zClosure T = Set.univ := by
    unfold T
    rw [Atlas.zClosure_preimage_chart, hd.closure_eq, Set.preimage_univ]
  have sub : T ⊆ S ∧ ratMap num den '' T ⊆ readRows p '' dataSet n := by
    have key (t) (ht : t ∈ T) : t ∈ S ∧ ratMap num den t ∈ readRows p '' dataSet n := by
      obtain ⟨s,⟨y,hy⟩,hs⟩ := ht
      have e := (ordered_eq_chart_iff hs q y).mp hy.symm
      refine ⟨fun k => ?_,y,⟨s,hy.symm⟩,?_⟩
      · unfold den
        rw [ev]
        exact (e _ _).1
      · funext k
        unfold readRows ratMap num den
        rw [ev,ev]
        exact (eq_div_iff (e _ _).1).mpr ((e _ _).2 _)
    exact ⟨fun t h => (key t h).1, Set.image_subset_iff.mpr fun t h => (key t h).2⟩
  have eq : zClosure T = zClosure S := subset_antisymm (zClosure_mono sub.1)
    (by rw [ht]; exact Set.subset_univ _)
  apply zClosure_mono sub.2
  rw [(pullsBackZeros_ratMap (num := num) (den := den) (S := S) (fun _ h => h)).zClosure_image_eq
    sub.1 (zClosure_eq_iff.mp eq)]
  exact subset_zClosure _ ⟨x,fun k => (ex k).1,
    funext fun k => ((eq_div_iff (ex k).1).mpr (ex k).2).symm⟩


abbrev Good (x : V n → ℂ) : Prop :=
  ∃ s : Scene ℂ n (Fin 3),
    s.ordered = (imageAtlas ℂ n (Fin 3)).chart (fun _ _ => 2) x ∧
      (s.camera 1).center ≠ (s.camera 2).center

theorem good_base (hn5 : 5 ≤ n) :
    zdim ({x | Good (n := n) x}) = zdim (dataSet n) := by
  let A := imageAtlas ℂ n (Fin 3)
  let q : Fin 3 → Fin n → Fin 3 := fun _ _ => 2
  let B := A.chart q ⁻¹' orderedVariety ℂ n (Fin 3)
  have hB : zClosure (dataSet n) = B := A.zClosure_preimage_chart q _
  have hn : B.Nonempty := (data_nonempty (n := n) (s := 3)).mono (Set.preimage_mono subset_orderedVariety)
  have hir : IsIrred B := A.isIrred_preimage_chart q isIrreducible_orderedVariety hn
  have hgen := A.genericIn_preimage_chart q isIrreducible_orderedVariety hn
    (genericOn_distinct_centers_all_pairs hn5)
  have sub : {x | Good (n := n) x} ⊆ dataSet n := fun _ ⟨s,h,_⟩ => ⟨s,h⟩
  have eq : zClosure {x | Good (n := n) x} = zClosure (dataSet n) := by
    refine Set.Subset.antisymm (zClosure_mono sub) ?_
    change GenericIn _ B at hgen
    rw [← hB] at hgen hir
    have hg := hgen.of_zClosure
    rw [← hg.zClosure_inter (isIrred_zClosure.mp hir)]
    apply zClosure_mono
    rintro x ⟨h, s, hs⟩
    refine ⟨s,hs,fun e => h 1 2 (by decide) 1 ?_⟩
    rw [← hs]
    exact homographyRelated_of_center_eq (s.valid 1) (s.valid 2) e
  rw [← zdim_zClosure, eq, zdim_zClosure]

abbrev PairRows := ImageVar 1 (Fin 2)
abbrev AugRows (n : ℕ) := V n ⊕ PairRows

def aug (l : Fin (n+1)) : AugRows n → V (n+1)
  | .inl k => let r := k
              (r.1,l.succAbove r.2.1,r.2.2)
  | .inr r => (if r.1 = 0 then 1 else 2,l,r.2.2)

private theorem reinsert (l : Fin (n+1)) {x : V n → ℂ} (hx : Good x) :
    ∃ T : Set (PairRows → ℂ), zdim T = 4 ∧
      ∀ y ∈ T, Sum.elim (x) y ∈
        zClosure (readRows (aug l) '' dataSet (n+1)) := by
  obtain ⟨s,hs,hd⟩ := hx
  let T := (imageAtlas ℂ 1 (Fin 2)).chart (fun _ _ => 2) ⁻¹'
    twoViewLiftable (s.camera 1) (s.camera 2)
  have ht : GenericIn T Set.univ := lift_open hd
  refine ⟨T, ?_, fun y hy => ?_⟩
  · have hh := ht.zdim_inter isIrred_univ
    rw [Set.inter_univ,zdim_univ,Nat.card_eq_fintype_card] at hh
    exact hh.trans (by decide)
  · obtain ⟨L, ⟨v₁,v₂,h₁,h₂⟩, -⟩ :=
      existsUnique_line_of_distinct_centers (hy.2.2.1 0) (hy.2.2.2 0)
    let w : World ℂ (n+1) := Fin.insertNth l L s.world
    apply partial_realization _ w s.camera
    rintro (k|⟨j,u,b⟩)
    · let r := k
      change ∃ (v : Visible (s.camera r.1) (w (l.succAbove r.2.1))) (z : Fin 2 → ℂ),
        imageLine _ _ v = affineLine z ∧ x r = z r.2.2
      simp only [w, Fin.insertNth_apply_succAbove]
      exact ⟨(s.valid _).visible _,fun b => x (r.1,r.2.1,b),congrFun (congrFun hs _) _,rfl⟩
    · fin_cases u
      fin_cases j
      · simp only [aug, w, Fin.insertNth_apply_same, Sum.elim_inr]
        exact ⟨v₁,fun a => y (0,0,a),h₁,rfl⟩
      · simp only [aug, w,
          Fin.insertNth_apply_same, Sum.elim_inr]
        exact ⟨v₂,fun a => y (1,0,a),h₂,rfl⟩

private theorem read_rat {ι κ : Type} (p : κ → ι) :
    readRows p = ratMap (fun i => X (p i)) (fun _ => 1) := by
  funext x i
  simp [readRows,ratMap]

theorem augmented_lower (hn5 : 5 ≤ n) (hp : 0 < zdim (dataSet n)) (l : Fin (n+1)) :
    zdim (dataSet n) + 4 ≤ zdim (readRows (aug l) '' dataSet (n+1)) := by
  let B := {x | Good (n := n) x}
  let W := zClosure (readRows (aug l) '' dataSet (n+1))
  let p : V n → AugRows n := Sum.inl
  let q : PairRows → AugRows n := Sum.inr
  let S := W ∩ readRows p ⁻¹' B
  have hb : zdim B = zdim (dataSet n) := good_base hn5
  have hn : B.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,zdim_empty] at hb
    omega
  have lift (b) (h : b ∈ B) :
      ∃ T : Set (PairRows → ℂ), zdim T = 4 ∧ ∀ y ∈ T, Sum.elim b y ∈ S := by
    let x := b
    have hx : Good x := h
    obtain ⟨T,ht,hm⟩ := reinsert l hx
    exact ⟨T,ht,fun y hy => ⟨hm y hy,hx⟩⟩
  have eq : readRows p '' S = B := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ h => h.2) ?_
    intro b h
    obtain ⟨T,ht,hm⟩ := lift b h
    have ne : T.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty.mp he,zdim_empty] at ht
      contradiction
    exact ⟨_,hm _ ne.some_mem,rfl⟩
  have hl : zdim (readRows p '' S) + 4 ≤ zdim S := by
    have ns := Set.image_nonempty.mp (eq.symm ▸ hn : (readRows p '' S).Nonempty)
    rw [read_rat]
    apply zdim_image_add_le_of_fiber_ge ns (by simp)
    rw [← read_rat,eq]
    intro b h
    obtain ⟨T,ht,hm⟩ := lift b h
    refine ht.ge.trans ((zdim_mono ?_).trans (read_le q _))
    exact fun y hy => ⟨Sum.elim b y,⟨hm y hy,rfl⟩,rfl⟩
  rw [eq,hb] at hl
  rw [← zdim_zClosure (readRows _ '' dataSet (n+1))]
  exact hl.trans (zdim_mono Set.inter_subset_left)

theorem full_lower (hn : 9 ≤ n) : 54 + 4 * (n - 9) ≤ zdim (dataSet n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : zClosure (dataSet 9) = Set.univ := by
      rw [dataSet, Atlas.zClosure_preimage_chart]
      change _ ⁻¹' orderedVariety ℂ 9 (Fin 3) = _
      rw [DegreeCount.dominant, Set.preimage_univ]
    rw [← zdim_zClosure,h,zdim_univ,Nat.card_eq_fintype_card]
    decide
  | succ k hk ih =>
    have h := (augmented_lower (n := k) (by omega) (by omega) 0).trans (read_le _ _)
    omega

open scoped Classical
theorem deletion {ι κ : Type} [Finite ι] [Finite κ] (p : κ → ι)
    {S : Set (ι → ℂ)} (hc : IsPolyConstructible S) :
    zdim S ≤ zdim (readRows p '' S) + Nat.card {i // i ∉ Set.range p} := by
  rw [read_rat]
  apply zdim_le_image_add_of_fiber_le hc (by simp)
  rw [← read_rat]
  intro z _
  let f : ι → MvPolynomial {i // i ∉ Set.range p} ℂ :=
    fun i => if h : i ∈ Set.range p then C (z h.choose) else X ⟨i,h⟩
  refine (zdim_mono ?_).trans ((zdim_image_polyMap_le f Set.univ).trans (zdim_le_card _))
  rintro x ⟨_,he⟩
  refine ⟨fun i => x i.val,trivial,?_⟩
  funext i
  by_cases h : i ∈ Set.range p
  · simp only [polyMap,f,dite_eq_left h,eval_C,← he,readRows,h.choose_spec]
  · simp only [polyMap,f,dite_eq_right h,eval_X]

theorem three_view_lower {κ : Type} [Finite κ] (p : κ → V n)
    (hn : 9 ≤ n) {D : ℕ} (hd : Nat.card {i // i ∉ Set.range p} ≤ 2*D) :
    54 + 4*(n-9) ≤ zdim (readRows p '' dataSet n) + 2*D := by
  let := (sourceAtlas ℂ n (Fin 3)).topology
  have hc : IsPolyConstructible (dataSet n) := by
    unfold dataSet
    rw [← orderedImageOn_univ]
    exact isPolyConstructible_chart_orderedImageOn isOpen_univ _
  exact (full_lower hn).trans ((deletion p hc).trans (Nat.add_le_add_left hd _))

theorem three_view_cost {κ : Type} [Finite κ] (p : κ → V n)
    (hn : 9 ≤ n) {D r : ℕ} (hd : Nat.card {i // i ∉ Set.range p} ≤ 2*D)
    (hr : 2*D < r) :
    4*n + 11*3 < zdim (readRows p '' dataSet n) + r + 15 := by
  have := three_view_lower p hn hd
  omega

variable {s : ℕ} {α : Type} [Finite α]
abbrev chartData (n s : ℕ) :=
  (imageAtlas ℂ n (Fin s)).chart (fun _ _ => 2) ⁻¹' orderedImage ℂ n (Fin s)

abbrev rows (a : α → Fin s × Fin n) (i : α × Fin 2) : ImageVar n (Fin s) :=
  ((a i.1).1,(a i.1).2,i.2)

def fiber (b : α → Fin s × Fin n) (p : SourcePivot n (Fin s)) (z : α × Fin 2 → ℂ) :=
  {x | ∃ u : Scene ℂ n (Fin s), u.toSource = (sourceAtlas ℂ n (Fin s)).chart p x ∧
    ∀ i, u.ordered (b i).1 (b i).2 = affineLine (fun k => z (i,k))}

theorem generic_fiber (a b : α → Fin s × Fin n) :
    GenericIn {y | ∀ p, (fiber b p (readRows (rows a) y)).Nonempty →
      zdim (fiber b p (readRows (rows a) y)) +
        zdim (readRows (rows a) '' chartData n s) ≤ 4*n + 11*s} (chartData n s) := by
  let := (sourceAtlas ℂ n (Fin s)).topology
  have hir : IsIrred (chartData n s) := by
    apply (imageAtlas ℂ n (Fin s)).isIrred_preimage_chart _ _ data_nonempty
    rw [← orderedImageOn_univ]
    exact isIrreducible_orderedImageOn isOpen_univ isIrreducible_source.nonempty
  let den (p : SourcePivot n (Fin s)) (i : α × Fin 2) :
      MvPolynomial (SourceVar n (Fin s)) ℂ :=
    chartImage p X (b i.1).1 (b i.1).2 2
  let num (p : SourcePivot n (Fin s)) (i : α × Fin 2) :
      MvPolynomial (SourceVar n (Fin s)) ℂ :=
    chartImage p X (b i.1).1 (b i.1).2 ((2 : Fin 3).succAbove i.2)
  let S (p : SourcePivot n (Fin s)) := {x | ∀ i, eval x (den p i) ≠ 0}
  have sub (p z) : fiber b p z ⊆ {x ∈ S p | ratMap (num p) (den p) x = z} := by
    rintro x ⟨u,hu,h⟩
    have key (i : α × Fin 2) : eval x (den p i) ≠ 0 ∧
        z i * eval x (den p i) = eval x (num p i) := by
      obtain ⟨h0,h1⟩ := ordered_chart hu (b i.1).1 (b i.1).2
      have he := h i.1
      rw [h1] at he
      have e := (mk_eq_projChart_iff (d := 2) (LinearEquiv.refl ℂ (Fin 3 → ℂ)) h0 2 _).mp he
      have ev (k) := congrFun (eval_chartImage p x (b i.1).1 (b i.1).2) k
      simp only [Function.comp_apply] at ev
      unfold den num
      rw [ev,ev]
      exact ⟨e.1,e.2 i.2⟩
    exact ⟨fun i => (key i).1,funext fun i => ((eq_div_iff (key i).1).mpr (key i).2).symm⟩
  have hp : PullsBackZeros (readRows (rows a)) (chartData n s) := pullsBackZeros_comp _ _
  have hg := PartialCost.generic_upper (S := S) (num := num) (den := den)
    (N := 4*n + 11*s) (isIrred_zClosure.mpr (hp.isIrred_image hir))
    (fun p => (zdim_le_card _).trans (by rw [Nat.card_eq_fintype_card,card_sourceVar,Fintype.card_fin]))
    (fun _ _ h => h)
  apply (hp.genericIn_preimage hg).mono
  rintro y hy p ⟨x,hx⟩
  obtain ⟨hs,he⟩ := sub p _ hx
  have bound := hy.1 p ⟨x,hs,he⟩
  rw [zdim_zClosure] at bound
  exact (Nat.add_le_add_right (zdim_mono (sub p _)) _).trans bound

open SixAgreement

def extra (w v : World ℂ n) :=
  {p | ∃ (e f : Fin 6 ↪ Fin n) (c d : Camera ℂ)
      (u : Valid c (w ∘ e)) (t : Valid d (v ∘ f)),
    c.point = p ∧ u.ordered = t.ordered ∧ ∀ g : PGL(4,ℂ), g • (w ∘ e) ≠ v ∘ f}

theorem extra_of_matching {w v : World ℂ n} (hw : FiveRigid.Good w)
    {l : Finset (Fin n)} (hl : 6 ≤ l.card) (p : FiveRigid.Matching l n)
    (hn : ¬ ∃ g, FiveRigid.Realizes w v p g)
    {c d : Camera ℂ} (u : Valid c w) (t : Valid d v)
    (he : ∀ i : ↥l, u.ordered (p i) = t.ordered i) : c.point ∈ extra w v := by
  obtain ⟨a,ha⟩ := FiveRigid.six_obstruction hw hl hn
  let f : Fin 6 ↪ Fin n := ⟨fun i => a i,fun _ _ h => a.injective (Subtype.ext h)⟩
  refine ⟨a.trans p,f,c,d,u.select _,t.select _,rfl,funext fun i => he (a i),?_⟩
  intro g hg
  apply ha
  refine ⟨g⁻¹,fun i => ?_⟩
  change g⁻¹ • (v ∘ f) i = (w ∘ (a.trans p)) i
  rw [← hg]
  exact inv_smul_smul g _

theorem extra_bound {w : World ℂ n} (hw : SixAgreement.Good w) (v : World ℂ n)
    (p : Fin 12) : zdim ((matAtlas ℂ).chart p ⁻¹' extra w v) ≤ 10 := by
  let B (i : (Fin 6 ↪ Fin n) × (Fin 6 ↪ Fin n)) :=
    {x | ∃ (c d : Camera ℂ) (u : Valid c (w ∘ i.1)) (t : Valid d (v ∘ i.2)),
      c.point = (matAtlas ℂ).chart p x ∧ u.ordered = t.ordered ∧
      ∀ g : PGL(4,ℂ), g • (w ∘ i.1) ≠ v ∘ i.2}
  refine zdim_le_of_subset_iUnion (T := B) ?_ ?_
  · rintro x ⟨e,f,h⟩
    exact Set.mem_iUnion.mpr ⟨(e,f),h⟩
  intro i
  rcases (B i).eq_empty_or_nonempty with h|h
  · rw [h,zdim_empty]; decide
  have hneB := h
  obtain ⟨_,_,d,_,t,_,_,hne⟩ := h
  have hb := (hw.2.1 i.1).dim (hw.1.2 i.1) ⟨_,d,rfl,t⟩ hne
  have sub : B i ⊆ (matAtlas ℂ).chart p ⁻¹' Bad (w ∘ i.1) (v ∘ i.2) := by
    rintro x ⟨c,d,u,t,hc,he,_⟩
    let := (World.VA 6).topology
    exact ⟨c,u,hc,subset_closure ⟨d,t,he.symm⟩⟩
  apply (zdim_mono sub).trans
  apply le_trans _ hb
  unfold Atlas.zdim
  refine le_csSup ?_ ⟨p,hneB.mono sub,rfl⟩
  refine ⟨Nat.card (Fin 11),?_⟩
  rintro _ ⟨q,_,rfl⟩
  exact zdim_le_card _

abbrev Block (r : ℕ) := Fin r × Fin 11

theorem block_bound {r : ℕ} {S : Set (Block r → ℂ)} (hc : IsPolyConstructible S)
    (h : ∀ j : Fin r, zdim (readRows (fun k : Fin 11 => (j,k)) '' S) ≤ 10) :
    zdim S ≤ 10*r := by
  induction r with
  | zero => exact (zdim_le_card _).trans (by simp [Block])
  | succ r ih =>
    let a : Fin 11 → Block (r+1) := fun k => (0,k)
    let b : Block r → Block (r+1) := fun i => (i.1.succ,i.2)
    have hh : zdim S ≤ zdim (readRows a '' S) + 10*r := by
      rw [read_rat]
      apply zdim_le_image_add_of_fiber_le hc (by simp)
      rw [← read_rat]
      intro z _
      let f : Block (r+1) → MvPolynomial (Block r) ℂ :=
        fun i => Fin.cases (C (z i.2)) (fun j => X (j,i.2)) i.1
      let T := polyMap f ⁻¹' S
      have ht : zdim T ≤ 10*r := by
        apply ih (hc.preimage_polyMap f)
        intro j
        apply le_trans _ (h j.succ)
        apply zdim_mono
        rintro _ ⟨x,hx,rfl⟩
        refine ⟨_,hx,?_⟩
        funext k
        simp [readRows,polyMap,f]
      refine (zdim_mono ?_).trans ((zdim_image_polyMap_le f T).trans ht)
      rintro x ⟨hx,he⟩
      have eq : polyMap f (readRows b x) = x := by
        funext ⟨j,k⟩
        cases j using Fin.cases with
        | zero => simpa only [polyMap,f,Fin.cases_zero,eval_C,readRows,a] using (congrFun he k).symm
        | succ j => simp [polyMap,f,readRows,b]
      exact ⟨_,show polyMap f (readRows b x) ∈ S from eq.symm ▸ hx,eq⟩
    have hz : zdim (readRows a '' S) ≤ 10 := h 0
    omega

variable {r : ℕ}

def joint (w : World ℂ n) (P : Scene ℂ n (Fin s) → Prop)
    (p : SourcePivot n (Fin s)) (q : Fin r → Fin 12) :=
  {x : SourceVar n (Fin s) ⊕ Block r → ℂ | ∃ u : Scene ℂ n (Fin s),
    u.toSource = (sourceAtlas ℂ n (Fin s)).chart p (readRows Sum.inl x) ∧ P u ∧
    ∀ j, (matAtlas ℂ).chart (q j) (fun k => x (.inr (j,k))) ∈ extra w u.world}

variable {w : World ℂ n} {P : Scene ℂ n (Fin s) → Prop}
    {p : SourcePivot n (Fin s)} {q : Fin r → Fin 12}

theorem joint_upper (hw : SixAgreement.Good w) (hc : IsPolyConstructible (joint w P p q)) :
    zdim (joint w P p q) ≤ zdim (readRows Sum.inl '' joint w P p q) + 10*r := by
  rw [read_rat]
  apply zdim_le_image_add_of_fiber_le hc (by simp)
  rw [← read_rat]
  intro y _
  let T := {z : Block r → ℂ | Sum.elim y z ∈ joint w P p q}
  have ht : IsPolyConstructible T := by
    let f : SourceVar n (Fin s) ⊕ Block r → MvPolynomial (Block r) ℂ :=
      Sum.elim (fun i => C (y i)) X
    have eq : polyMap f = Sum.elim y := by
      funext z k
      cases k <;> simp [polyMap,f]
    have hh := hc.preimage_polyMap f
    rw [eq] at hh
    exact hh
  refine (PartialCost.fixed_lift_fiber (S := joint w P p q) (T := T) y ?_).trans
    (block_bound ht ?_)
  · intro x hx he
    change Sum.elim y (x ∘ Sum.inr) ∈ joint w P p q
    rw [← he]
    convert hx using 1
    ext i
    cases i <;> rfl
  · intro j
    apply le_trans _ (extra_bound hw ((sourceAtlas ℂ n (Fin s)).chart p y).1 (q j))
    apply zdim_mono
    rintro _ ⟨z,⟨u,hu,_,he⟩,rfl⟩
    have eq : u.world = ((sourceAtlas ℂ n (Fin s)).chart p y).1 := congrArg Prod.fst hu
    rw [← eq]
    exact he j

theorem fixed_cost (hw : SixAgreement.Good w) (hc : IsPolyConstructible (joint w P p q))
    {d : ℕ} (hd : zdim (readRows Sum.inl '' joint w P p q) ≤ d) (hr : d < r) :
    zdim (readRows Sum.inr '' joint w P p q) < 11*r := by
  have := joint_upper hw hc
  have := read_le Sum.inr (joint w P p q)
  omega

theorem projective_bound (hw : SixAgreement.Good w) (hc : IsPolyConstructible (joint w P p q))
    (hne : (joint w P p q).Nonempty)
    (hp : ∀ u, P u → ∀ g : PGL(4,ℂ), P (g • u))
    (hd : ∀ u, P u → ∃ j k, (u.camera j).center ≠ (u.camera k).center)
    {R : ℕ} (hf : zdim (readRows Sum.inl '' joint w P p q) + R ≤ 4*n + 11*s) :
    zdim (readRows Sum.inr '' joint w P p q) + 15 + R ≤ 4*n + 11*s + 10*r := by
  have hu := joint_upper hw hc
  have hl : zdim (readRows Sum.inr '' joint w P p q) + 15 ≤ zdim (joint w P p q) := by
    rw [read_rat]
    apply zdim_image_add_le_of_fiber_ge hne (by simp)
    rw [← read_rat]
    rintro _ ⟨x,⟨u,hu,hP,hx⟩,rfl⟩
    obtain ⟨j,k,hjk⟩ := hd u hP
    apply le_trans _ (read_le Sum.inl _)
    apply PartialCost.orbit_lower p _ u hu hjk
    intro g y hy
    refine ⟨Sum.elim y (readRows Sum.inr x),⟨⟨g • u,hy.symm,hp u hP g,?_⟩,rfl⟩,rfl⟩
    intro i
    obtain ⟨e,f,c,d,a,b,ec,he,hg⟩ := hx i
    refine ⟨e,f,c,g • d,a,b.smul g,ec,he.trans (b.ordered_smul g).symm,?_⟩
    intro h eq
    apply hg (g⁻¹ * h)
    rw [mul_smul,eq]
    exact inv_smul_smul g (u.world ∘ f)
  omega

theorem projective_cost (hw : SixAgreement.Good w) (hc : IsPolyConstructible (joint w P p q))
    (hne : (joint w P p q).Nonempty)
    (hp : ∀ u, P u → ∀ g : PGL(4,ℂ), P (g • u))
    (hd : ∀ u, P u → ∃ j k, (u.camera j).center ≠ (u.camera k).center)
    {R : ℕ} (hf : zdim (readRows Sum.inl '' joint w P p q) + R ≤ 4*n + 11*s)
    (hr : 4*n + 11*s < R + r + 15) :
    zdim (readRows Sum.inr '' joint w P p q) < 11*r := by
  have := projective_bound hw hc hne hp hd hf
  omega

private theorem isOpen_polyMap_preimage {A B : Type} (φ : B → MvPolynomial A ℂ)
    {U : Set (B → ℂ)} (hU : IsOpen[zariski ℂ B] U) :
    IsOpen[zariski ℂ A] (polyMap φ ⁻¹' U) := by
  obtain ⟨S, rfl⟩ := isOpen_zariski_iff.mp hU
  refine isOpen_zariski_iff.mpr ⟨(aeval φ) '' S, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.exists_mem_image, ← Zariski.eval_polyMap]

def pick (e : Fin 2 → Fin 5 ↪ Fin n) (x : OrderedData ℂ n (Fin 2)) :
    OrderedData ℂ 5 (Fin 2) := fun j => x j ∘ e j

theorem generic_centers {j k : Fin s} (hjk : j ≠ k) (a b : Fin 5 ↪ Fin n) :
    GenericOn (imageAtlas ℂ n (Fin s)).topology
      {x | ∀ (u : Scene ℂ n (Fin s)) (l : Fin 5 ↪ Fin n),
        u.ordered j ∘ l = x j ∘ a → u.ordered k ∘ l = x k ∘ b →
        (u.camera j).center ≠ (u.camera k).center} (orderedVariety ℂ n (Fin s)) := by
  let A := imageAtlas ℂ n (Fin 2)
  let B := imageAtlas ℂ 5 (Fin 2)
  let := A.topology
  let := B.topology
  let e : Fin 2 → Fin 5 ↪ Fin n := ![a,b]
  have cont : Continuous (pick e) := by
    refine continuous_def.mpr fun U ho => A.isOpen_iff.mpr fun q => ?_
    let f : ImageVar 5 (Fin 2) → MvPolynomial (ImageVar n (Fin 2)) ℂ :=
      fun i => X (i.1,e i.1 i.2.1,i.2.2)
    have eq : A.chart q ⁻¹' (pick e ⁻¹' U) =
        polyMap f ⁻¹' (B.chart (fun j => q j ∘ e j) ⁻¹' U) := by
      have hh (x) : polyMap f x = fun i => x (i.1,e i.1 i.2.1,i.2.2) := by
        ext; simp [polyMap,f]
      ext x
      simp only [Set.mem_preimage,hh]
      rfl
    rw [eq]
    exact isOpen_polyMap_preimage f (B.isOpen_iff.mp ho _)
  have gen : GenericOn A.topology (pick e ⁻¹' homographyFreeSet (n := 5) le_rfl) Set.univ := by
    apply GenericOn.preimage_of_dominant cont (Set.subset_univ _)
    · intro x _
      apply subset_closure
      exact ⟨fun j => Function.extend (e j) (x j) (fun _ => x j 0),trivial,
        funext fun j => funext fun i => (e j).injective.extend_apply (x j) (fun _ => x j 0) i⟩
    · obtain ⟨y,hy⟩ := homographyFreeSet_nonempty (F := ℂ) (n := 5) le_rfl
      exact GenericOn.of_isOpen (isOpen_homographyFreeSet _) ⟨y,trivial,hy⟩
  have dom : Set.univ ⊆ closure (projTwoViews j k 1 '' orderedVariety ℂ n (Fin s)) := by
    exact (closure_projTwoViews_orderedImage (F := ℂ) (n := n) hjk 1).symm.subset.trans
      (closure_mono (Set.image_mono subset_orderedVariety))
  apply (gen.preimage_of_dominant (continuous_projTwoViews j k 1) (Set.subset_univ _) dom).mono
  rintro x hx u l h1 h2 he
  have H := homographyRelated_of_center_eq ((u.valid j).select l) ((u.valid k).select l) he
  change HomographyRelated (u.ordered j ∘ l) (u.ordered k ∘ l) at H
  rw [h1,h2] at H
  exact not_homographyRelated_of_mem_homographyFreeSet (n := 5) le_rfl
    (h := pick e (projTwoViews j k 1 x)) hx.2 H

abbrev Point := ℙ ℂ (Matrix (Fin 3) (Fin 4) ℂ)
abbrev SA (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] := sourceAtlas ℂ n ι
def one (w : World ℂ n) (c : Point) : Source ℂ n Unit := (w,fun _ => c)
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

abbrev Out := OrderedData ℂ 6 Unit
abbrev produces (w : World ℂ 6) (c : Point) (y : Out) :=
  (one w c,y) ∈ observationGraph ℂ 6 Unit
def attainable (w : World ℂ 6) (y : Out) := ∃ c, produces w c y

theorem produces_iff {w : World ℂ 6} {c : Point} {y : Out} :
    produces w c y ↔ ∃ (d : Camera ℂ) (u : Valid d w), d.point = c ∧ u.ordered = y () := by
  constructor
  · rintro ⟨⟨v,d,h⟩,he⟩
    obtain ⟨hs,hy⟩ := Prod.mk.inj he
    obtain rfl : v = w := congrArg Prod.fst hs
    exact ⟨d (),h (),congrFun (congrArg Prod.snd hs) (),congrFun hy ()⟩
  · rintro ⟨d,u,rfl,h⟩
    exact ⟨⟨w,fun _ => d,fun _ => u⟩,Prod.ext rfl (funext fun _ => h)⟩

theorem attainable_iff {w : World ℂ 6} {y : Out} :
    attainable w y ↔ y () ∈ worldViewImage w := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨d,u,_,he⟩ := produces_iff.mp h
    exact ⟨d,u,he⟩
  · rintro ⟨d,u,he⟩
    exact ⟨_,produces_iff.mpr ⟨d,u,rfl,he⟩⟩

def witness (w v : World ℂ n) (c : Point) :=
  ∃ e f : Fin 6 ↪ Fin n,
    (∃ y, produces (w ∘ e) c y ∧ attainable (v ∘ f) y) ∧
    ∃ y, attainable (w ∘ e) y ∧ ¬ attainable (v ∘ f) y

theorem witness_iff (hw : SixAgreement.Good w) (v : World ℂ n) (c : Point) :
    witness w v c ↔ c ∈ extra w v := by
  constructor
  · rintro ⟨e,f,⟨y,hy,ht⟩,z,hz,hn⟩
    obtain ⟨d,u,hd,hu⟩ := produces_iff.mp hy
    obtain ⟨d',t,he⟩ := attainable_iff.mp ht
    refine ⟨e,f,d,d',u,t,hd,hu.trans he.symm,?_⟩
    intro g hg
    obtain ⟨a,b,h⟩ := attainable_iff.mp hz
    apply hn
    rw [← hg,attainable_iff]
    exact ⟨_,b.smul g,(b.ordered_smul g).trans h⟩
  · rintro ⟨e,f,d,d',u,t,hd,he,hn⟩
    refine ⟨e,f,⟨fun _ => t.ordered,produces_iff.mpr ⟨d,u,hd,he⟩,
      attainable_iff.mpr ⟨d',t,rfl⟩⟩,?_⟩
    by_contra! h
    have sub : worldViewImage (w ∘ e) ⊆ worldViewImage (v ∘ f) :=
      fun y hy => attainable_iff.mp (h (fun _ => y) (attainable_iff.mpr hy))
    let := (World.VA 6).topology
    obtain ⟨g,hg⟩ := hw.2.1 e (v ∘ f) (closure_mono sub)
    exact hn g hg

private abbrev wp (a : SourcePivot n J) (e : Fin 6 ↪ Fin n) (r : Fin 12) :
    SourcePivot 6 Unit := (a.1 ∘ e,fun _ => r)

private abbrev wi (e : Fin 6 ↪ Fin n) (f : SourceVar n J → A) (g : Fin 11 → A) :
    SourceVar 6 Unit → A :=
  Sum.elim (fun i => f (.inl (e i.1,i.2))) (fun i => g i.2)

private theorem pc_attainable (a : SourcePivot n J) (e : Fin 6 ↪ Fin n)
    (b : Unit → Fin 6 → Fin 3) (f : SourceVar n J → A) (g : ImageVar 6 Unit → A) :
    PC fun x => attainable (((SA n J).chart a (x ∘ f)).1 ∘ e)
      ((imageAtlas ℂ 6 Unit).chart b (x ∘ g)) := by
  unfold attainable
  refine pc_chart (matAtlas ℂ) fun r => ?_
  exact pc_graph (wp a e r) b (wi e (Sum.inl ∘ f) Sum.inr) (Sum.inl ∘ g)

variable {m : ℕ}
omit [Finite A] in
private theorem pc_and {P Q : (A → ℂ) → Prop} (h : PC P) (g : PC Q) :
    PC fun x => P x ∧ Q x := h.inter g

private theorem pc_witness (a : SourcePivot n (Fin m)) (b : SourcePivot n (Fin s))
    (r : Fin 12) (f : SourceVar n (Fin m) → A) (g : SourceVar n (Fin s) → A) (k : Fin 11 → A) :
    PC fun x => witness ((SA n (Fin m)).chart a (x ∘ f)).1
      ((SA n (Fin s)).chart b (x ∘ g)).1 ((matAtlas ℂ).chart r (x ∘ k)) := by
  unfold witness
  refine pc_fin fun i => pc_fin fun j => pc_and ?_ ?_
  · refine pc_chart (imageAtlas ℂ 6 Unit) fun t => ?_
    exact (pc_graph (wp a i r) t (wi i (Sum.inl ∘ f) (Sum.inl ∘ k)) Sum.inr).inter
      (pc_attainable b j t (Sum.inl ∘ g) Sum.inr)
  · refine pc_chart (imageAtlas ℂ 6 Unit) fun t => ?_
    exact (pc_attainable a i t (Sum.inl ∘ f) Sum.inr).inter
      (pc_attainable b j t (Sum.inl ∘ g) Sum.inr).compl

end Elimination

variable {m : ℕ}
abbrev Src (n m : ℕ) := Source ℂ n (Fin m)
abbrev Coord (n m : ℕ) := SourceVar n (Fin m)
abbrev Pivot (n m : ℕ) := SourcePivot n (Fin m)
abbrev rel (n m s : ℕ) := Src n m → Src n s → Prop

def Constructible (E : rel n m s) :=
  ∀ (a : Pivot n m) (b : Pivot n s),
    IsPolyConstructible {x : Coord n m ⊕ Coord n s → ℂ |
      E ((SA n (Fin m)).chart a (x ∘ Sum.inl)) ((SA n (Fin s)).chart b (x ∘ Sum.inr))}

def exceptional (E : rel n m s) (e : Fin r ↪ Fin m) :=
  {x | ∃ y, E x y ∧ ∀ j, witness x.1 y.1 (x.2 (e j))}

theorem pc_exceptional {E : rel n m s} (hc : Constructible E) (e : Fin r ↪ Fin m)
    (a : Pivot n m) :
    IsPolyConstructible ((SA n (Fin m)).chart a ⁻¹' exceptional E e) := by
  change PC fun x => ∃ y, E ((SA n (Fin m)).chart a x) y ∧
    ∀ j, witness ((SA n (Fin m)).chart a x).1 y.1 (((SA n (Fin m)).chart a x).2 (e j))
  refine pc_chart (SA n (Fin s)) fun b => pc_and (hc a b) (pc_all fun j => ?_)
  exact pc_witness a b (a.2 (e j)) Sum.inl Sum.inr (fun i => .inl (.inr (e j,i)))

def cond (E : rel n m s) (x : Src n m) (u : Scene ℂ n (Fin s)) := E x u.toSource

theorem pc_joint {E : rel n m s} (hc : Constructible E)
    (hv : ∀ x y, E x y → y ∈ validSet ℂ n (Fin s))
    (x : Src n m) (hw : SixAgreement.Good x.1) (p : Pivot n s) (q : Fin r → Fin 12) :
    IsPolyConstructible (joint x.1 (cond E x) p q) := by
  obtain ⟨a,t,rfl⟩ := (SA n (Fin m)).cover x
  let X₀ := (SA n (Fin m)).chart a t
  let φ : Coord n m ⊕ Coord n s ⊕ Block r → MvPolynomial (Coord n s ⊕ Block r) ℂ :=
    Sum.elim (fun i => C (t i)) X
  have h : PC fun z : Coord n m ⊕ Coord n s ⊕ Block r → ℂ =>
      E ((SA n (Fin m)).chart a (z ∘ Sum.inl)) ((SA n (Fin s)).chart p (z ∘ Sum.inr ∘ Sum.inl)) ∧
      ∀ j, witness ((SA n (Fin m)).chart a (z ∘ Sum.inl)).1
        ((SA n (Fin s)).chart p (z ∘ Sum.inr ∘ Sum.inl)).1
        ((matAtlas ℂ).chart (q j) (fun k => z (.inr (.inr (j,k)))) ) := by
    refine pc_and ?_ (pc_all fun j => ?_)
    · exact (hc a p).preimage_comp (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))
    · exact pc_witness a p (q j) Sum.inl (Sum.inr ∘ Sum.inl) (fun k => .inr (.inr (j,k)))
  have eq (z) : polyMap φ z = Sum.elim t z := by
    funext i
    cases i <;> simp [φ,polyMap]
  convert (show IsPolyConstructible _ from h).preimage_polyMap φ using 1
  ext z
  rw [Set.mem_preimage,eq]
  let Y := (SA n (Fin s)).chart p (readRows Sum.inl z)
  change _ ↔ E X₀ Y ∧ ∀ j, witness X₀.1 Y.1 ((matAtlas ℂ).chart (q j) (fun k => z (.inr (j,k))))
  have hw₀ : SixAgreement.Good X₀.1 := hw
  simp only [witness_iff hw₀]
  constructor
  · rintro ⟨u,hu,he,hh⟩
    change u.toSource = Y at hu
    rw [← hu]
    exact ⟨he,hh⟩
  · rintro ⟨he,hh⟩
    obtain ⟨u,hu⟩ := hv _ _ he
    refine ⟨u,hu,?_,?_⟩
    · unfold cond
      rw [hu]
      exact he
    · rw [show u.world = Y.1 from congrArg Prod.fst hu]
      exact hh

theorem generic_compl {m : ℕ} (E : Set (Source ℂ n (Fin m)))
    (h : ∀ a, IsPolyConstructible ((SA n (Fin m)).chart a ⁻¹' E))
    (hne : ¬ GenericOn (SA n (Fin m)).topology E (validSet ℂ n (Fin m))) :
    GenericOn (SA n (Fin m)).topology Eᶜ (validSet ℂ n (Fin m)) := by
  let T := SA n (Fin m)
  obtain ⟨a,ha⟩ := T.exists_chart_nonempty validSet_nonempty
  have ir := T.isIrred_preimage_chart a isIrreducible_validSet ha
  exact T.genericOn_of_chart_genericIn a
    (((h a).genericIn_or_compl ir).resolve_left fun he => hne (T.genericOn_of_chart_genericIn a he))
def Stable (E : rel n m s) (e : Fin r ↪ Fin m) :=
  ∀ x x' y, x.1 = x'.1 → (∀ j, j ∉ Set.range e → x.2 j = x'.2 j) → E x y → E x' y

def replaceCam (e : Fin r ↪ Fin m) (x : Coord n m → ℂ) (z : Block r → ℂ) :
    Coord n m → ℂ :=
  Sum.elim (fun i => x (.inl i)) fun i =>
    if h : i.1 ∈ Set.range e then z (h.choose,i.2) else x (.inr i)

theorem replace_eq (e : Fin r ↪ Fin m) (x : Coord n m → ℂ) :
    replaceCam e x (fun i => x (.inr (e i.1,i.2))) = x := by
  funext i
  rcases i with i|⟨j,k⟩
  · rfl
  · by_cases h : j ∈ Set.range e
    · simp only [replaceCam,Sum.elim_inr,dite_eq_left h,h.choose_spec]
    · simp only [replaceCam,Sum.elim_inr,dite_eq_right h]

theorem replace_open (e : Fin r ↪ Fin m) (x : Coord n m → ℂ)
    {U : Set (Coord n m → ℂ)} (h : IsOpen[zariski ℂ (Coord n m)] U) :
    IsOpen[zariski ℂ (Block r)] (replaceCam e x ⁻¹' U) := by
  let φ : Coord n m → MvPolynomial (Block r) ℂ :=
    Sum.elim (fun i => C (x (.inl i))) fun i =>
      if h : i.1 ∈ Set.range e then X (h.choose,i.2) else C (x (.inr i))
  have eq : replaceCam e x = polyMap φ := by
    funext z i
    rcases i with i|⟨j,k⟩
    · simp [replaceCam,polyMap,φ]
    · by_cases hj : j ∈ Set.range e
      · simp only [replaceCam,polyMap,φ,Sum.elim_inr,dite_eq_left hj,eval_X]
      · simp only [replaceCam,polyMap,φ,Sum.elim_inr,dite_eq_right hj,eval_C]
  rw [eq]
  exact isOpen_polyMap_preimage φ h

def Cheap (E : rel n m s) (r : ℕ) (x : Src n m) :=
  ∀ (p : Pivot n s) (q : Fin r → Fin 12), (joint x.1 (cond E x) p q).Nonempty →
    zdim (readRows Sum.inr '' joint x.1 (cond E x) p q) < 11*r

theorem exclude {E : rel n m s} (hc : Constructible E)
    (hv : ∀ x y, E x y → y ∈ validSet ℂ n (Fin s))
    {e : Fin r ↪ Fin m} (hs : Stable E e)
    (hg : GenericOn (SA n (Fin m)).topology
      {x | SixAgreement.Good x.1 ∧ Cheap E r x} (validSet ℂ n (Fin m))) :
    GenericOn (SA n (Fin m)).topology (exceptional E e)ᶜ (validSet ℂ n (Fin m)) := by
  let := (SA n (Fin m)).topology
  apply generic_compl _ (pc_exceptional hc e)
  rintro ⟨O,ho,hn,hO⟩
  obtain ⟨x,hx,⟨hw,hd⟩,hxO⟩ := (hg.inter isIrreducible_validSet
    (GenericOn.of_isOpen ho hn)).nonempty
  obtain ⟨a,t,rfl⟩ := (SA n (Fin m)).cover x
  let X₀ := (SA n (Fin m)).chart a t
  let U := replaceCam e t ⁻¹' ((SA n (Fin m)).chart a ⁻¹' (validSet ℂ n (Fin m) ∩ O))
  have hu := replace_open e t ((SA n (Fin m)).isOpen_iff.mp (isOpen_validSet.inter ho) a)
  have ne : U.Nonempty := by
    refine ⟨fun i => t (.inr (e i.1,i.2)),?_⟩
    rw [Set.mem_preimage,replace_eq]
    exact ⟨hx,hxO⟩
  let T (p : Pivot n s) := readRows Sum.inr '' joint X₀.1 (cond E X₀) p (a.2 ∘ e)
  have sub : U ⊆ ⋃ p, T p := by
    intro z hz
    let Y := (SA n (Fin m)).chart a (replaceCam e t z)
    obtain ⟨y,he,hh⟩ := hO hz
    have he' : E X₀ y := by
      refine hs Y X₀ y rfl ?_ he
      intro j hj
      have eq : (fun k => replaceCam e t z (.inr (j,k))) = fun k => t (.inr (j,k)) := by
        funext k
        simp only [replaceCam,Sum.elim_inr,dite_eq_right hj]
      exact congrArg ((matAtlas ℂ).chart (a.2 j)) eq
    obtain ⟨p,b,hb⟩ := (SA n (Fin s)).cover y
    obtain ⟨u,rfl⟩ := hv _ _ he'
    refine Set.mem_iUnion.mpr ⟨p,Sum.elim b z,⟨u,hb.symm,he',?_⟩,rfl⟩
    intro j
    have hj : e j ∈ Set.range e := ⟨j,rfl⟩
    have eq : (fun k => replaceCam e t z (.inr (e j,k))) = fun k => z (j,k) := by
      funext k
      simp only [replaceCam,Sum.elim_inr,dite_eq_left hj,e.injective hj.choose_spec]
    have h := (witness_iff hw u.world (Y.2 (e j))).mp (hh j)
    change (matAtlas ℂ).chart (a.2 (e j)) (fun k => replaceCam e t z (.inr (e j,k))) ∈ _ at h
    rw [eq] at h
    exact h
  have hl : zdim U = 11*r := by
    let := zariski ℂ (Block r)
    have h := (genericOn_zariski_iff.mp (GenericOn.of_isOpen hu
      ⟨_,trivial,ne.some_mem⟩)).zdim_inter isIrred_univ
    rw [Set.inter_univ,zdim_univ,Nat.card_eq_fintype_card] at h
    exact h.trans (by simp [Block,mul_comm])
  have h := PartialCost.finite_cost (T := T) (b := 1) (N := 11*r) (ne.mono sub)
    (fun p hp => hd p _ (Set.image_nonempty.mp hp))
  have := zdim_mono sub
  omega

private theorem pc_eq {A : Type} (r s : Fin 3) (f g : Fin 2 → A) :
    PC fun z => ((projAtlas (d := 2) (LinearEquiv.refl ℂ (Fin 3 → ℂ)))).chart r (z ∘ f) = ((projAtlas (d := 2) (LinearEquiv.refl ℂ (Fin 3 → ℂ)))).chart s (z ∘ g) := by
  let H := homog (d := 2) r (X (R := ℂ) ∘ f)
  have he (z : A → ℂ) : eval z ∘ H = homog r (z ∘ f) := by
    rw [show H = _ from rfl, map_homog]
    simp [Function.comp_def]
  have e (z : A → ℂ) : ((projAtlas (d := 2) (LinearEquiv.refl ℂ (Fin 3 → ℂ)))).chart r (z ∘ f) = ((projAtlas (d := 2) (LinearEquiv.refl ℂ (Fin 3 → ℂ)))).chart s (z ∘ g) ↔
      eval z (H s) ≠ 0 ∧ ∀ i, eval z (X (g i) * H s - H (s.succAbove i)) = 0 := by
    have h (i) := congrFun (he z) i
    simp only [Function.comp_apply] at h
    simp only [map_sub,map_mul,eval_X,sub_eq_zero,h]
    exact mk_eq_projChart_iff (LinearEquiv.refl ℂ (Fin 3 → ℂ)) (v := homog r (z ∘ f))
      (fun h0 => by have hh := congrFun ((LinearEquiv.refl ℂ (Fin 3 → ℂ)).map_eq_zero_iff.mp h0) r; simp at hh) s _
  simp only [e]
  exact (IsPolyConstructible.setOf_ne_zero _).inter
    (pc_all fun _ => IsPolyConstructible.setOf_eq_zero _)
def cut (d : Fin s ↪ Fin m) (x : Src n m) : Src n s := (x.1,x.2 ∘ d)
abbrev cutPivot (d : Fin s ↪ Fin m) (a : Pivot n m) : Pivot n s := (a.1,a.2 ∘ d)
abbrev cutIndex (d : Fin s ↪ Fin m) : Coord n s → Coord n m :=
  Sum.elim Sum.inl (fun i => .inr (d i.1,i.2))

def selected (d : Fin s ↪ Fin m) (a b : α → Fin s × Fin n) : rel n m s :=
  fun x y => ∃ h k : OrderedData ℂ n (Fin s),
    (cut d x,h) ∈ observationGraph ℂ n (Fin s) ∧ (y,k) ∈ observationGraph ℂ n (Fin s) ∧
      ∀ i, h (a i).1 (a i).2 = k (b i).1 (b i).2

theorem pc_selected (d : Fin s ↪ Fin m) (a b : α → Fin s × Fin n) :
    Constructible (selected d a b) := by
  intro p q
  unfold selected
  refine pc_chart (imageAtlas ℂ n (Fin s)) fun h =>
    pc_chart (imageAtlas ℂ n (Fin s)) fun k => pc_and ?_ (pc_and ?_ (pc_all fun i => ?_))
  · exact pc_graph (cutPivot d p) h (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ cutIndex d)
      (Sum.inl ∘ Sum.inr)
  · exact pc_graph q k (Sum.inl ∘ Sum.inl ∘ Sum.inr) Sum.inr
  · exact pc_eq (A := ((Coord n m ⊕ Coord n s) ⊕ ImageVar n (Fin s)) ⊕ ImageVar n (Fin s)) (h (a i).1 (a i).2) (k (b i).1 (b i).2)
      (fun l => .inl (.inr ((a i).1,(a i).2,l))) (fun l => .inr ((b i).1,(b i).2,l))

theorem generic_cut (d : Fin s ↪ Fin m) (j : Fin s) {U : Set (Src n s)}
    (h : GenericOn (SA n (Fin s)).topology U (validSet ℂ n (Fin s))) :
    GenericOn (SA n (Fin m)).topology (cut d ⁻¹' U) (validSet ℂ n (Fin m)) := by
  let := (SA n (Fin m)).topology
  let := (SA n (Fin s)).topology
  have cont : Continuous (cut d : Src n m → Src n s) := by
    refine continuous_def.mpr fun W ho => (SA n (Fin m)).isOpen_iff.mpr fun a => ?_
    let φ : Coord n s → MvPolynomial (Coord n m) ℂ := fun i => X (cutIndex d i)
    have eq : polyMap φ = readRows (cutIndex d) := by
      funext x i
      simp [polyMap,φ,readRows]
    have hh := isOpen_polyMap_preimage φ ((SA n (Fin s)).isOpen_iff.mp ho (cutPivot d a))
    rw [eq] at hh
    exact hh
  apply h.preimage_of_dominant cont
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨⟨t.world,t.camera ∘ d,fun i => t.valid (d i)⟩,rfl⟩
  · apply Set.Subset.trans _ subset_closure
    rintro _ ⟨t,rfl⟩
    let f := Function.extend d id (fun _ => j)
    exact ⟨_,⟨⟨t.world,t.camera ∘ f,fun i => t.valid (f i)⟩,rfl⟩,
      Prod.ext rfl (funext fun i => congrArg (fun k => (t.camera k).point)
        (d.injective.extend_apply id (fun _ => j) i))⟩

theorem generic_worlds (n m : ℕ) :
    GenericOn (SA n (Fin m)).topology
      {x | SixAgreement.Good x.1 ∧ FiveRigid.Good x.1} (validSet ℂ n (Fin m)) := by
  let := (World.WA n).topology
  let := (SA n (Fin m)).topology
  have hc : Continuous (Prod.fst : Src n m → World ℂ n) := by
    refine continuous_def.mpr fun U hu => (SA n (Fin m)).isOpen_iff.mpr fun a => ?_
    have h := isOpen_polyMap_preimage (fun i => X (σ := Coord n m) (.inl i))
      ((World.WA n).isOpen_iff.mp hu a.1)
    have eq : polyMap (fun i => X (R := ℂ) (σ := Coord n m) (.inl i)) = readRows Sum.inl := by
      funext x i
      simp [polyMap,readRows]
    rw [eq] at h
    exact h
  obtain ⟨O,hO,⟨w,_,hw⟩,hs⟩ := (SixAgreement.generic_good n).inter GramChart.irreducible_world
    (FiveRigid.generic_good n)
  obtain ⟨p,_⟩ := validSet_nonempty (F := ℂ) (n := n) (ι := Fin m)
  obtain ⟨y,hy,hv⟩ := dense_validSet.inter_open_nonempty _ (hO.preimage hc) ⟨(w,p.2),hw⟩
  exact ⟨_,hO.preimage hc,⟨y,hv,hy⟩,fun _ hx => hs ⟨trivial,hx.2⟩⟩

def Excluded (E : rel n m s) (e : Fin r ↪ Fin m) (x : Src n m) :=
  ∀ (t : Scene ℂ n (Fin m)), t.toSource = x →
    ∀ y, E x y → ¬ ∀ j, ∃ (l : Finset (Fin n)) (p : FiveRigid.Matching l n)
      (d : Camera ℂ) (u : Valid d y.1), 6 ≤ l.card ∧
        (∀ i : ↥l, (t.valid (e j)).ordered (p i) = u.ordered i) ∧
        ¬ ∃ g, FiveRigid.Realizes t.world y.1 p g

theorem generic_excluded {E : rel n m s} (hc : Constructible E)
    (hv : ∀ x y, E x y → y ∈ validSet ℂ n (Fin s))
    {e : Fin r ↪ Fin m} (hs : Stable E e)
    (hg : GenericOn (SA n (Fin m)).topology
      {x | SixAgreement.Good x.1 ∧ Cheap E r x} (validSet ℂ n (Fin m))) :
    GenericOn (SA n (Fin m)).topology {x | Excluded E e x} (validSet ℂ n (Fin m)) := by
  apply ((generic_worlds n m).inter isIrreducible_validSet (exclude hc hv hs hg)).mono
  rintro _ ⟨_,⟨hw,hf⟩,hn⟩ t rfl y hy he
  apply hn
  refine ⟨y,hy,fun j => (witness_iff hw _ _).mpr ?_⟩
  obtain ⟨l,p,d,u,hl,h,hu⟩ := he j
  exact extra_of_matching hf hl p hu (t.valid (e j)) u h

abbrev slice (E : rel n m s) (x : Src n m) (p : Pivot n s) :=
  (SA n (Fin s)).chart p ⁻¹' {y | E x y}

theorem generic_fixed {E : rel n m s} (hc : Constructible E)
    (hv : ∀ x y, E x y → y ∈ validSet ℂ n (Fin s))
    {e : Fin r ↪ Fin m} (hs : Stable E e) {d : ℕ} (hr : d < r)
    (hg : GenericOn (SA n (Fin m)).topology {x | ∀ p, zdim (slice E x p) ≤ d}
      (validSet ℂ n (Fin m))) :
    GenericOn (SA n (Fin m)).topology {x | Excluded E e x} (validSet ℂ n (Fin m)) := by
  apply generic_excluded hc hv hs
  apply ((generic_worlds n m).inter isIrreducible_validSet hg).mono
  rintro x ⟨_,⟨hw,_⟩,hd⟩
  refine ⟨hw,fun p q _ => fixed_cost hw (pc_joint hc hv x hw p q) ?_ hr⟩
  apply le_trans _ (hd p)
  apply zdim_mono
  rintro _ ⟨z,⟨u,hu,he,_⟩,rfl⟩
  change E x ((SA n (Fin s)).chart p _)
  rw [← hu]
  exact he

variable {d : Fin s ↪ Fin m} {a b : α → Fin s × Fin n}

omit [Finite α] in
theorem selected_valid (x y) (h : selected d a b x y) : y ∈ validSet ℂ n (Fin s) := by
  obtain ⟨_,_,_,⟨u,hu⟩,_⟩ := h
  exact ⟨u,congrArg Prod.fst hu⟩

omit [Finite α] in
theorem selected_stable {e : Fin r ↪ Fin m} (he : ∀ j i, d j ≠ e i) :
    Stable (selected d a b) e := by
  intro x x' y hw hc h
  have eq : cut d x = cut d x' := by
    refine Prod.ext hw (funext fun j => hc (d j) ?_)
    rintro ⟨i,hi⟩
    exact he j i hi.symm
  unfold selected at *
  rw [← eq]
  exact h

omit [Finite α] in
theorem cond_iff {x : Src n m} {t : Scene ℂ n (Fin s)} (ht : t.toSource = cut d x)
    (u : Scene ℂ n (Fin s)) :
    cond (selected d a b) x u ↔ ∀ i, t.ordered (a i).1 (a i).2 = u.ordered (b i).1 (b i).2 := by
  constructor
  · rintro ⟨h,k,⟨t',ht'⟩,⟨u',hu'⟩,he⟩
    obtain ⟨h1,h2⟩ := Prod.mk.inj ht'
    obtain ⟨h3,h4⟩ := Prod.mk.inj hu'
    obtain rfl := Scene.toSource_injective (h1.trans ht.symm)
    obtain rfl := Scene.toSource_injective h3
    rwa [h2,h4]
  · intro h
    exact ⟨_,_,⟨t,Prod.ext ht rfl⟩,⟨u,rfl⟩,h⟩

def CommonFive (a b : α → Fin s × Fin n) :=
  ∃ (j k : Fin s) (l f g : Fin 5 ↪ Fin n) (i i' : Fin 5 → α), j ≠ k ∧
    ∀ z, a (i z) = (j,f z) ∧ b (i z) = (j,l z) ∧
      a (i' z) = (k,g z) ∧ b (i' z) = (k,l z)

abbrev rank (a : α → Fin s × Fin n) := zdim (readRows (rows a) '' chartData n s)

def Upper (a b : α → Fin s × Fin n) (h : OrderedData ℂ n (Fin s)) :=
  ∀ p, let F := {x | ∃ u : Scene ℂ n (Fin s), u.toSource = (SA n (Fin s)).chart p x ∧
          ∀ i, h (a i).1 (a i).2 = u.ordered (b i).1 (b i).2}
       F.Nonempty → zdim F + rank a ≤ 4*n + 11*s

theorem generic_upper (a b : α → Fin s × Fin n) :
    GenericOn (imageAtlas ℂ n (Fin s)).topology {h | Upper a b h} (orderedImage ℂ n (Fin s)) := by
  apply (imageAtlas ℂ n (Fin s)).genericOn_of_chart_genericIn (fun _ _ => 2)
  apply (generic_fiber a b).mono
  rintro y ⟨hy,_⟩ p
  have eq : {x | ∃ u : Scene ℂ n (Fin s), u.toSource = (SA n (Fin s)).chart p x ∧
      ∀ i, (imageAtlas ℂ n (Fin s)).chart (fun _ _ => 2) y (a i).1 (a i).2 =
        u.ordered (b i).1 (b i).2} = fiber b p (readRows (rows a) y) := by
    ext x
    constructor <;> rintro ⟨u,hu,h⟩ <;> exact ⟨u,hu,fun i => (h i).symm⟩
  dsimp only
  rw [eq]
  exact hy p

theorem preimage_ordered {U : Set (OrderedData ℂ n (Fin s))}
    (h : GenericOn (imageAtlas ℂ n (Fin s)).topology U (orderedImage ℂ n (Fin s))) :
    GenericOn (SA n (Fin s)).topology (Scene.toSource '' (Scene.ordered ⁻¹' U))
      (validSet ℂ n (Fin s)) := by
  obtain ⟨O,ho,⟨_,⟨u,rfl⟩,hu⟩,hs⟩ := h
  refine ⟨_,isOpen_ordered_preimage ho,⟨_,⟨u,rfl⟩,u,hu,rfl⟩,?_⟩
  rintro _ ⟨_,t,ht,rfl⟩
  exact ⟨t,hs ⟨⟨t,rfl⟩,ht⟩,rfl⟩

/-- Partial observations in s views, with independent true and competitor labels.
The exceptional set is independent of the competitor and all extra matchings. -/
theorem generic_selected (d : Fin s ↪ Fin m) (e : Fin r ↪ Fin m)
    (he : ∀ j i, d j ≠ e i) (hf : CommonFive a b)
    (hr : 4*n + 11*s < rank a + r + 15) :
    GenericOn (SA n (Fin m)).topology {x | Excluded (selected d a b) e x}
      (validSet ℂ n (Fin m)) := by
  obtain ⟨j,k,l,f,g,i,i',hjk,hl⟩ := hf
  have hu := generic_cut d j (preimage_ordered (generic_upper a b))
  have hd := generic_cut d j (generic_centers hjk f g).preimage_ordered
  have hc := pc_selected d a b
  apply generic_excluded hc selected_valid (selected_stable he)
  apply ((generic_worlds n m).inter isIrreducible_validSet
    (hu.inter isIrreducible_validSet hd)).mono
  rintro x ⟨_,⟨hw,_⟩,⟨t,ht,hx⟩,⟨v,hv,hv'⟩⟩
  obtain rfl := Scene.toSource_injective (hv'.trans hx.symm)
  refine ⟨hw,fun p q hn => projective_cost hw (pc_joint hc selected_valid x hw p q)
    hn ?_ ?_ ?_ hr⟩
  · intro u h z
    apply (cond_iff hx _).mpr
    rw [Scene.ordered_smul]
    exact (cond_iff hx _).mp h
  · intro u h
    have hh := (cond_iff hx _).mp h
    refine ⟨j,k,hv u l ?_ ?_⟩
    · funext z
      have hz := hh (i z)
      rw [(hl z).1,(hl z).2.1] at hz
      exact hz.symm
    · funext z
      have hz := hh (i' z)
      rw [(hl z).2.2.1,(hl z).2.2.2] at hz
      exact hz.symm
  · let F := {y | ∃ u : Scene ℂ n (Fin s), u.toSource = (SA n (Fin s)).chart p y ∧
          ∀ i, v.ordered (a i).1 (a i).2 = u.ordered (b i).1 (b i).2}
    have sub : readRows Sum.inl '' joint x.1 (cond (selected d a b) x) p q ⊆ F := by
      rintro _ ⟨z,⟨u,hu,h,_⟩,rfl⟩
      exact ⟨u,hu,(cond_iff hx _).mp h⟩
    exact (Nat.add_le_add_right (zdim_mono sub) _).trans
      (ht p ((hn.image (readRows Sum.inl)).mono sub))

omit [Finite α] in
theorem missing_rows (a : α → Fin s × Fin n) :
    Nat.card {i // i ∉ Set.range (rows a)} ≤
      2 * Nat.card {i // i ∉ Set.range a} := by
  let f : {i // i ∉ Set.range (rows a)} → Fin 2 × {i // i ∉ Set.range a} :=
    fun i => (i.val.2.2,⟨(i.val.1,i.val.2.1),by
      rintro ⟨j,hj⟩
      apply i.property
      exact ⟨(j,i.val.2.2),by unfold rows; simp only [hj]⟩⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨j,i,k⟩,h⟩ ⟨⟨j',i',k'⟩,h'⟩ eq
    obtain ⟨rfl,he⟩ := Prod.mk.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (congrArg Subtype.val he)
    rfl
  simpa only [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective f hf

theorem generic_three {a b : α → Fin 3 × Fin n} (d : Fin 3 ↪ Fin m) (e : Fin r ↪ Fin m)
    (he : ∀ j i, d j ≠ e i) (hf : CommonFive a b) (hn : 9 ≤ n)
    {D : ℕ} (hd : Nat.card {i // i ∉ Set.range a} ≤ D) (hr : 2*D < r) :
    GenericOn (SA n (Fin m)).topology {x | Excluded (selected d a b) e x}
      (validSet ℂ n (Fin m)) :=
  generic_selected d e he hf (three_view_cost (rows a) hn
    ((missing_rows a).trans (Nat.mul_le_mul_left 2 hd)) hr)

/-- Any list of scalar rows included among the retained observations gives a
lower bound, independently of the indexing used for observations. -/
theorem rank_lower {κ : Type} [Finite κ] (p : κ → ImageVar n (Fin s))
    (h : Set.range p ⊆ Set.range (rows a)) :
    zdim (readRows p '' chartData n s) ≤ rank a := by
  have he (i) : ∃ j, rows a j = p i := h ⟨i,rfl⟩
  choose f hf using he
  apply le_trans _ (read_le f (readRows (rows a) '' chartData n s))
  apply zdim_mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,funext fun i => congrArg x (hf i)⟩

/-- Take the exceptional closure in the full source, including the unused cameras. -/
theorem simultaneous {I : Type*} [Finite I] {U : I → Set (Src n m)}
    (h : ∀ i, GenericOn (SA n (Fin m)).topology (U i) (validSet ℂ n (Fin m))) :
    GenericOn (SA n (Fin m)).topology
      (@closure _ (SA n (Fin m)).topology
        (validSet ℂ n (Fin m) \ ⋂ i, U i))ᶜ Set.univ := by
  let := (SA n (Fin m)).topology
  obtain ⟨O,ho,⟨x,_,hx⟩,hs⟩ := GenericOn.iInter isIrreducible_validSet h
  refine ⟨O,ho,⟨x,trivial,hx⟩,?_⟩
  rintro y ⟨_,hy⟩ he
  obtain ⟨z,hz,hv,hn⟩ := mem_closure_iff.mp he O ho hy
  exact hn (hs ⟨hv,hz⟩)

/-- All view selections, all extra cameras and all retained label pairs
for fixed n,m,s,r. The positions are the triples (view,true,competitor). -/
abbrev Pattern (n m s r : ℕ) :=
  (Fin s ↪ Fin m) × (Fin r ↪ Fin m) × Finset (Fin s × Fin n × Fin n)

abbrev leftRows (L : Finset (Fin s × Fin n × Fin n)) (i : ↥L) :=
  (i.val.1,i.val.2.1)
abbrev rightRows (L : Finset (Fin s × Fin n × Fin n)) (i : ↥L) :=
  (i.val.1,i.val.2.2)

def passes (t : Pattern n m s r) (x : Src n m) :=
  let a := leftRows t.2.2
  let b := rightRows t.2.2
  (∀ j i, t.1 j ≠ t.2.1 i) → CommonFive a b → 4*n + 11*s < rank a + r + 15 →
    Excluded (selected t.1 a b) t.2.1 x

theorem generic_all (n m s r : ℕ) :
    GenericOn (SA n (Fin m)).topology {x | ∀ t : Pattern n m s r, passes t x}
      (validSet ℂ n (Fin m)) := by
  simp only [Set.ofPred_forall]
  apply GenericOn.iInter isIrreducible_validSet
  rintro ⟨d,e,L⟩
  let a := leftRows L
  let b := rightRows L
  by_cases h : (∀ j i, d j ≠ e i) ∧ CommonFive a b ∧ 4*n + 11*s < rank a + r + 15
  · exact (generic_selected d e h.1 h.2.1 h.2.2).mono fun _ hx _ _ _ => hx.2
  · let := (SA n (Fin m)).topology
    exact ⟨Set.univ,isOpen_univ,⟨_,validSet_nonempty.some_mem,trivial⟩,
      fun _ _ he hf hr => False.elim (h ⟨he,hf,hr⟩)⟩

abbrev AllPatterns (n m : ℕ) (i : Fin (m+1) × Fin (m+1)) :=
  {x : Src n m | ∀ t : Pattern n m i.1.val i.2.val, passes t x}

theorem generic_all_sizes (n m : ℕ) :
    GenericOn (SA n (Fin m)).topology
      (@closure _ (SA n (Fin m)).topology
        (validSet ℂ n (Fin m) \ ⋂ i, AllPatterns n m i))ᶜ Set.univ :=
  simultaneous (U := AllPatterns n m) fun i => generic_all n m i.1.val i.2.val

end Unlabeled.PartialFiber
