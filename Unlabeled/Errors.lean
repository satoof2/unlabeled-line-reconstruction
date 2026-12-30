module

public import Unlabeled.Complete
public import Unlabeled.Score
public import Mathlib.InformationTheory.Hamming

/-! # Sharp correction of whole-image errors (Theorem 2) -/
@[expose] public noncomputable section
namespace Unlabeled.Errors
open Complete DecoderRestriction Topology Zariski MvPolynomial
open scoped Classical MatrixGroups

variable {F : Type} [Field F] {n m k t : ℕ}

abbrev Word (F : Type) [Field F] (m : ℕ) := Fin m → Finset (ImageLine F)
abbrev Clean (F : Type) [Field F] (n m : ℕ) := Scene F n (Fin m)
abbrev votes (R : Word F m) (W : WorldClass F n) := score WorldClass.Explains R W
abbrev Best (R : Word F m) (W : WorldClass F n) := IsConsensus WorldClass.Explains R W
abbrev Ident (s : Clean F n m) :=
  Identifies WorldClass.Explains s.observation (q n) s.world.toClass

theorem no_vote {W : WorldClass F n} {R : Word F m} {j : Fin m}
    (h : ¬ ∃ (w : World F n) (c : Camera F) (u : Valid c w), u.observation = R j) :
    j ∉ support WorldClass.Explains R W := by
  rw [mem_support]
  rintro ⟨w,c,u,_,he⟩
  exact h ⟨w,c,u,he⟩

theorem wrong_size {W : WorldClass F n} {R : Word F m} {j : Fin m}
    (h : (R j).card ≠ n) : j ∉ support WorldClass.Explains R W :=
  fun hj => h (mem_support.mp hj).card_eq

theorem distance (S R : Word F m) : (changed S R).card = hammingDist S R := by
  unfold hammingDist
  apply congrArg Finset.card
  ext j
  simp [mem_changed]

theorem clean_votes (s : Clean F n m) (j : Fin m) :
    s.world.toClass.Explains (s.observation j) := ⟨_,_,s.valid j,rfl,rfl⟩

theorem identifies {s : Clean F n m} (h : s.toSource ∈ AllSubsets F n m) : Ident s := by
  intro I hi W hw
  let e : Fin (q n) ≃ ↥I := (Fintype.equivFinOfCardEq (by simpa using hi)).symm
  let d : Fin (q n) ↪ Fin m := ⟨fun i => e i,fun _ _ he => e.injective (Subtype.ext he)⟩
  obtain ⟨C,hC,ho⟩ := (forall_explains_iff W (s.restrict d).observation).mp
    (fun j => hw (d j) (e j).property)
  induction C using Quotient.ind with
  | _ u =>
    exact hC.symm.trans (congrArg SceneClass.world (h s rfl d u ho).symm)

theorem minimum_distance {s : Clean F n m} (hi : Ident s) (hm : q n ≤ m)
    {u : Clean F n m} (hne : u.world.toClass ≠ s.world.toClass) :
    m - q n + 1 ≤ hammingDist s.observation u.observation := by
  have hh := hi.card_lt_add_changed hne (clean_votes u)
  rw [Fintype.card_fin,distance] at hh
  omega

theorem bounds {s : Clean F n m} (hi : Ident s) (R : Word F m)
    {W : WorldClass F n} (hw : W ≠ s.world.toClass) :
    let e := hammingDist s.observation R
    m - e ≤ votes R s.world.toClass ∧ votes R W ≤ Prefix.k n + e ∧
      (m : ℤ) - Prefix.k n - 2*e ≤ (votes R s.world.toClass : ℤ) - votes R W := by
  have h₁ := card_le_score_add_changed (clean_votes s) R
  have h₂ := hi.score_le hw R
  have h₃ := hi.le_score_sub_score (clean_votes s) hw R
  simp only [Fintype.card_fin,distance,q,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_right] at h₁ h₂ h₃
  exact ⟨by unfold votes; omega,h₂,h₃⟩

theorem best_iff {s : Clean F n m} (hi : Ident s) (hm : q n + 2*t ≤ m)
    {R : Word F m} (hr : hammingDist s.observation R ≤ t) (W : WorldClass F n) :
    Best R W ↔ W = s.world.toClass :=
  hi.isConsensus_iff (clean_votes s) (by rwa [Fintype.card_fin]) (by rwa [distance])

def Rigid (s : Clean F n m) :=
  ∀ j (c : Camera F) (v : Valid c s.world), v.observation = s.observation j → c = s.camera j

theorem rigid_of_unique (s : Clean F n m) (hm : 3 ≤ m) (hu : Unique s)
    (hd : Function.Injective fun j => (s.camera j).center) : Rigid s := by
  intro j c v hv
  let a : Fin m → {d : Camera F // Valid d s.world} :=
    fun i => if i = j then ⟨c,v⟩ else ⟨s.camera i,s.valid i⟩
  let u : Clean F n m := ⟨s.world,fun i => (a i).val,fun i => (a i).property⟩
  have eq (i) (h : i ≠ j) : u.camera i = s.camera i := by
    change (a i).val = _
    simp [a,h]
  have obs : u.observation = s.observation := by
    funext i
    change (a i).property.observation = _
    by_cases h : i = j
    · subst i
      simpa only [a,ite_eq_left rfl] using hv
    · simp only [a,ite_eq_right h]; rfl
  obtain ⟨g,σ,he⟩ := Scene.toClass_eq_iff.mp (hu u obs)
  have fixed (i) (h : i ≠ j) : g • s.camera i = s.camera i :=
    (congrFun (congrArg Scene.camera he) i).symm.trans (eq i h)
  let T := Finset.univ.erase j
  have ht : 1 < T.card := by simp [T]; omega
  obtain ⟨l,hl,r,hr,hne⟩ := Finset.one_lt_card.mp ht
  have hg := eq_one_of_smul_camera_eq (hd.ne hne)
    (fixed l (Finset.mem_erase.mp hl).1) (fixed r (Finset.mem_erase.mp hr).1)
  have hj : u.camera j = c := by change (a j).val = _; simp [a]
  rw [← hj,he,hg,one_smul,Scene.rename_camera]

def Good (s : Clean F n m) := Ident s ∧ Rigid s

theorem generic_good [Infinite F] (hn : 6 ≤ n) (hm : q n ≤ m)
    (ha : Prefix.Prescribed (AllSubsets F n m)) (hu : Prefix.Prescribed (Wins F n m)) :
    Prefix.Prescribed {x | ∀ s : Clean F n m, s.toSource = x → Good s} := by
  apply ((ha.inter isIrreducible_validSet hu).inter isIrreducible_validSet
    (genericOn_distinct_centers_all_pairs (show 5 ≤ n by omega)).preimage_ordered).mono
  rintro _ ⟨_,⟨ha,hu⟩,s,hs,rfl⟩ u he
  have e : u = s := Scene.toSource_injective he
  subst u
  refine ⟨identifies ha,rigid_of_unique s ((three_le hn).trans hm) (hu s rfl) ?_⟩
  intro i j e
  by_contra ne
  exact hs i j ne 1 (homographyRelated_of_center_eq (s.valid i) (s.valid j) e)

theorem unchanged {s : Clean F n m} (h : Rigid s) {R : Word F m} {j : Fin m}
    (hj : R j = s.observation j) {c : Camera F} (v : Valid c s.world)
    (hv : v.observation = R j) :
    c = s.camera j ∧ ∃! σ : LinePerm n, ∀ i, v.ordered i = (s.valid j).ordered (σ i) :=
  ⟨h j c v (hv.trans hj),((s.valid j).observation_eq_iff v).mp (hv.trans hj)⟩

/-- Keep the omitted cameras at one point of the prescribed open set and
vary the prefix in a source chart. This works over the reconstruction field. -/
theorem project_open (d : Fin k ↪ Fin m) {U : Set (Src F n m)}
    (hu : Prefix.Prescribed U) :
    Prefix.Prescribed (cut d '' (validSet F n (Fin m) ∩ U)) := by
  let A := atlas F n m
  let B := atlas F n k
  let := A.topology
  let := B.topology
  obtain ⟨O,ho,⟨_,⟨s,rfl⟩,hs⟩,hO⟩ := hu
  obtain ⟨p,x,hx⟩ := A.cover s.toSource
  let b : SourcePivot n (Fin k) := (p.1,p.2 ∘ d)
  let φ : SourceVar n (Fin m) → MvPolynomial (SourceVar n (Fin k)) F :=
    Sum.elim (fun i => X (.inl i)) fun i =>
      if h : i.1 ∈ Set.range d then X (.inr (h.choose,i.2)) else C (x (.inr i))
  let y : SourceVar n (Fin k) → F :=
    Sum.elim (fun i => x (.inl i)) (fun i => x (.inr (d i.1,i.2)))
  have ey : polyMap φ y = x := by
    funext i
    rcases i with i|⟨j,l⟩
    · simp [polyMap,φ,y]
    · by_cases hj : j ∈ Set.range d
      · simp only [polyMap,φ,Sum.elim_inr,dite_eq_left hj,eval_X,y,hj.choose_spec]
      · simp only [polyMap,φ,Sum.elim_inr,dite_eq_right hj,eval_C]
  have eq (z) : cut d (A.chart p (polyMap φ z)) = B.chart b z := by
    apply Prod.ext
    · funext i
      have h : (fun l => polyMap φ z (.inl (i,l))) = fun l => z (.inl (i,l)) := by
        funext l; simp [polyMap,φ]
      exact congrArg (lineChart (p.1 i)) h
    · funext j
      have hj : d j ∈ Set.range d := ⟨j,rfl⟩
      have h : (fun l => polyMap φ z (.inr (d j,l))) = fun l => z (.inr (j,l)) := by
        funext l
        simp only [polyMap,φ,Sum.elim_inr,dite_eq_left hj,eval_X,d.injective hj.choose_spec]
      exact congrArg ((matAtlas F).chart (p.2 (d j))) h
  let T := polyMap φ ⁻¹' (A.chart p ⁻¹' (validSet F n (Fin m) ∩ O))
  have ht : IsOpen[zariski F (SourceVar n (Fin k))] T := by
    obtain ⟨S,hS⟩ := isOpen_zariski_iff.mp (A.isOpen_iff.mp (isOpen_validSet.inter ho) p)
    unfold T
    rw [hS]
    refine isOpen_zariski_iff.mpr ⟨(aeval φ) '' S,?_⟩
    ext z
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.exists_mem_image,← Zariski.eval_polyMap]
  have hy : y ∈ T := by
    change A.chart p (polyMap φ y) ∈ validSet F n (Fin m) ∩ O
    rw [ey,hx]
    exact ⟨⟨s,rfl⟩,hs⟩
  refine ⟨_,B.isOpen_chart_image b ht,⟨_,⟨s.restrict d,rfl⟩,y,hy,?_⟩,?_⟩
  · rw [← eq,ey,hx]; rfl
  · rintro _ ⟨_,z,hz,rfl⟩
    exact ⟨_,⟨hz.1,hO hz⟩,eq z⟩

def PrefixPairs (F : Type) [Field F] (n : ℕ) :=
  ∀ {U V : Set (Src F n (Prefix.k n))}, Prefix.Prescribed U → Prefix.Prescribed V →
    Prefix.Pair U V

theorem extend_pair (hp : PrefixPairs F n) (d : Fin (Prefix.k n) ↪ Fin m)
    {U V : Set (Src F n m)} (hu : Prefix.Prescribed U) (hv : Prefix.Prescribed V) :
    ∃ s u : Clean F n m, s.toSource ∈ U ∧ u.toSource ∈ V ∧
      (s.restrict d).ordered = (u.restrict d).ordered ∧ s.world.toClass ≠ u.world.toClass := by
  obtain ⟨a,b,⟨_,⟨⟨s,rfl⟩,hs⟩,ha⟩,⟨_,⟨⟨u,rfl⟩,hu⟩,hb⟩,he,hn⟩ :=
    hp (project_open d hu) (project_open d hv)
  have ea : s.restrict d = a := Scene.toSource_injective ha
  have eb : u.restrict d = b := Scene.toSource_injective hb
  subst a b
  exact ⟨s,u,hs,hu,he,hn⟩

abbrev M (n t : ℕ) := Prefix.k n + 2*t

def mix (k t : ℕ) (S T : Word F m) : Word F m :=
  fun j => if j.val < k+t then S j else T j

theorem interval_bound {I : Finset (Fin m)} (a : ℕ)
    (h : ∀ j ∈ I, a ≤ j.val ∧ j.val < a+t) : I.card ≤ t := by
  let f : ↥I → Fin t := fun j => ⟨j.val.val - a,by have := h _ j.property; omega⟩
  have hf : Function.Injective f := by
    intro i j e
    have he : i.val.val - a = j.val.val - a := congrArg Fin.val e
    have := h _ i.property
    have := h _ j.property
    apply Subtype.ext
    apply Fin.ext
    omega
  simpa using Fintype.card_le_of_injective f hf

theorem mix_radius (S T : Word F (k + 2*t))
    (he : ∀ j : Fin (k + 2*t), j.val < k → S j = T j) :
    hammingDist S (mix k t S T) ≤ t ∧ hammingDist T (mix k t S T) ≤ t := by
  rw [← distance,← distance]
  constructor
  · apply interval_bound (k+t)
    intro j hj
    have hn := mem_changed.mp hj
    have : ¬ j.val < k+t := fun h => hn (by simp [mix,h])
    omega
  · apply interval_bound k
    intro j hj
    have hn := mem_changed.mp hj
    have hl : j.val < k+t := by
      by_contra h
      exact hn (by simp [mix,h])
    exact ⟨le_of_not_gt fun h => hn (by rw [mix,ite_eq_left hl,he j h]),hl⟩

theorem tied {s u : Clean F n (M n t)} (hs : Ident s) (hu : Ident u)
    (hne : s.world.toClass ≠ u.world.toClass) {R : Word F (M n t)}
    (ha : hammingDist s.observation R ≤ t) (hb : hammingDist u.observation R ≤ t) :
    votes R s.world.toClass = Prefix.k n + t ∧ votes R u.world.toClass = Prefix.k n + t ∧
    Best R s.world.toClass ∧ Best R u.world.toClass := by
  obtain ⟨sa,sb,_⟩ := bounds hs R hne.symm
  obtain ⟨ub,ua,_⟩ := bounds hu R hne
  unfold M at sa ub
  have eq : votes R s.world.toClass = Prefix.k n + t := by omega
  have eq' : votes R u.world.toClass = Prefix.k n + t := by omega
  have cap (W : WorldClass F n) : votes R W ≤ Prefix.k n + t := by
    by_cases hw : W = s.world.toClass
    · rw [hw,eq]
    exact (bounds hs R hw).2.1.trans (Nat.add_le_add_left ha _)
  exact ⟨eq,eq',fun W => (cap W).trans eq.ge,fun W => (cap W).trans eq'.ge⟩

def Tie (U V : Set (Src F n (M n t))) :=
  ∃ (s u : Clean F n (M n t)) (R : Word F (M n t)),
    s.toSource ∈ U ∧ u.toSource ∈ V ∧ s.world.toClass ≠ u.world.toClass ∧
    hammingDist s.observation R ≤ t ∧ hammingDist u.observation R ≤ t ∧
    votes R s.world.toClass = Prefix.k n + t ∧ votes R u.world.toClass = Prefix.k n + t ∧
    Best R s.world.toClass ∧ Best R u.world.toClass

theorem sharp_tie [Infinite F] (hp : PrefixPairs F n)
    (ha : Prefix.Prescribed (AllSubsets F n (M n t)))
    {U V : Set (Src F n (M n t))} (hu : Prefix.Prescribed U) (hv : Prefix.Prescribed V) :
    Tie (t := t) U V := by
  let d := Fin.castLEEmb (show Prefix.k n ≤ M n t by unfold M; omega)
  obtain ⟨s,u,⟨hs,hsa⟩,⟨ht,hta⟩,he,hne⟩ := extend_pair hp d
    (hu.inter isIrreducible_validSet ha) (hv.inter isIrreducible_validSet ha)
  have ho (j : Fin (M n t)) (hj : j.val < Prefix.k n) : s.observation j = u.observation j := by
    have h : (s.valid j).ordered = (u.valid j).ordered := congrFun he ⟨j.val,hj⟩
    ext x
    rw [Scene.observation,Scene.observation,Valid.mem_observation,Valid.mem_observation,h]
  obtain ⟨h₁,h₂⟩ := mix_radius (k := Prefix.k n) (t := t) s.observation u.observation ho
  exact ⟨s,u,_,hs,ht,hne,h₁,h₂,tied (identifies hsa) (identifies hta) hne h₁ h₂⟩

theorem tie_complex (hn : 6 ≤ n) {U V : Set (Src ℂ n (M n t))}
    (hu : Prefix.Prescribed U) (hv : Prefix.Prescribed V) : Tie (t := t) U V :=
  sharp_tie (Prefix.complex hn rfl) (all_subsets_complex hn) hu hv

theorem tie_real (hn : 6 ≤ n) {U V : Set (Src ℝ n (M n t))}
    (hu : Prefix.Prescribed U) (hv : Prefix.Prescribed V) : Tie (t := t) U V :=
  sharp_tie (Prefix.real hn rfl) (all_subsets_real hn) hu hv

theorem distance_cut (d : Fin k ↪ Fin m) (S R : Word F m) :
    hammingDist (S ∘ d) (R ∘ d) ≤ hammingDist S R := by
  rw [← distance,← distance]
  have sub : (changed (S ∘ d) (R ∘ d)).map d ⊆ changed S R := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    rw [mem_changed] at hj ⊢
    exact hj
  simpa using Finset.card_le_card sub

def Collision (t : ℕ) (U V : Set (Src F n m)) :=
  ∃ (s u : Clean F n m) (R : Word F m), s.toSource ∈ U ∧ u.toSource ∈ V ∧
    s.world.toClass ≠ u.world.toClass ∧ hammingDist s.observation R ≤ t ∧
    hammingDist u.observation R ≤ t

theorem collision [Infinite F] (hp : PrefixPairs F n)
    (ha : Prefix.Prescribed (AllSubsets F n (M n t))) (hm : 1 ≤ m) (hlt : m < q n + 2*t)
    {U V : Set (Src F n m)} (hu : Prefix.Prescribed U) (hv : Prefix.Prescribed V) :
    Collision t U V := by
  let d := Fin.castLEEmb (show m ≤ M n t by unfold q at hlt; unfold M; omega)
  obtain ⟨s,u,R,hs,ht,he,h₁,h₂,_⟩ := sharp_tie hp ha
    (generic_cut d ⟨0,hm⟩ hu) (generic_cut d ⟨0,hm⟩ hv)
  exact ⟨s.restrict d,u.restrict d,R ∘ d,hs,ht,he,
    (distance_cut d _ _).trans h₁,(distance_cut d _ _).trans h₂⟩

abbrev Rule (F : Type) [Field F] (n m : ℕ) := Word F m → WorldClass F n

def Correct (t : ℕ) (D : Rule F n m) :=
  {x | ∀ s : Clean F n m, s.toSource = x → ∀ R : Word F m,
    hammingDist s.observation R ≤ t → D R = s.world.toClass}

def Recoverable (F : Type) [Field F] (n m t : ℕ) :=
  ∃ D : Rule F n m, Prefix.Prescribed (Correct t D)

theorem fails {U V : Set (Src F n m)} (hc : Collision t U V) (D : Rule F n m) :
    ∃ (s : Clean F n m) (R : Word F m), s.toSource ∈ U ∪ V ∧
      hammingDist s.observation R ≤ t ∧ D R ≠ s.world.toClass := by
  obtain ⟨s,u,R,hs,hu,hne,ha,hb⟩ := hc
  by_cases h : D R = s.world.toClass
  · exact ⟨u,R,Or.inr hu,hb,h.trans_ne hne⟩
  · exact ⟨s,R,Or.inl hs,ha,h⟩

def maximum [Infinite F] : Rule F n m := by
  have h : Nonempty (WorldClass F n) := by
    obtain ⟨_,s,_⟩ := validSet_nonempty (F := F) (n := n) (ι := Fin m)
    exact ⟨s.world.toClass⟩
  exact consensus WorldClass.Explains

theorem maximum_best [Infinite F] (R : Word F m) : Best R (maximum (n := n) R) := by
  obtain ⟨_,s,_⟩ := validSet_nonempty (F := F) (n := n) (ι := Fin m)
  have h : Nonempty (WorldClass F n) := ⟨s.world.toClass⟩
  exact consensus_isConsensus _ _

structure Success [Infinite F] (t : ℕ) (s : Clean F n m) : Prop where
  identifies : Ident s
  rigid : Rigid s
  best : ∀ R : Word F m, hammingDist s.observation R ≤ t →
    ∀ W : WorldClass F n, Best R W ↔ W = s.world.toClass
  decode : ∀ R : Word F m, hammingDist s.observation R ≤ t →
    maximum R = s.world.toClass
  unique : ∀ R : Word F m, hammingDist s.observation R ≤ t →
    ∀ u : Clean F n m, hammingDist u.observation R ≤ t → u.world.toClass = s.world.toClass

theorem success [Infinite F] {s : Clean F n m} (hg : Good s) (hm : q n + 2*t ≤ m) :
    Success t s := by
  refine ⟨hg.1,hg.2,fun _ hr => best_iff hg.1 hm hr,
    fun R hr => (best_iff hg.1 hm hr _).mp (maximum_best R),?_⟩
  intro R hr u hu
  by_contra h
  have hl := minimum_distance hg.1 (by omega) h
  have hh := hammingDist_triangle s.observation R u.observation
  rw [hammingDist_comm R u.observation] at hh
  omega

abbrev Guaranteed (F : Type) [Field F] [Infinite F] (n m t : ℕ) :=
  {x | ∀ s : Clean F n m, s.toSource = x → Success t s}

theorem sufficient [Infinite F] (hn : 6 ≤ n) (hm : q n + 2*t ≤ m)
    (ha : Prefix.Prescribed (AllSubsets F n m)) (hu : Prefix.Prescribed (Wins F n m)) :
    Prefix.Prescribed (Guaranteed F n m t) :=
  (generic_good hn (by omega) ha hu).mono fun _ h s he => success (h.2 s he) hm

theorem sufficient_complex (hn : 6 ≤ n) (hm : q n + 2*t ≤ m) :
    Prefix.Prescribed (Guaranteed ℂ n m t) :=
  sufficient hn hm (all_subsets_complex hn) (Complete.complex hn (by omega))

theorem sufficient_real (hn : 6 ≤ n) (hm : q n + 2*t ≤ m) :
    Prefix.Prescribed (Guaranteed ℝ n m t) :=
  sufficient hn hm (all_subsets_real hn) (Complete.real hn (by omega))

theorem sharp [Infinite F] (hm : 1 ≤ m) (hp : PrefixPairs F n)
    (ha : Prefix.Prescribed (AllSubsets F n (M n t)))
    (hs : q n + 2*t ≤ m → Prefix.Prescribed (Guaranteed F n m t)) :
    Recoverable F n m t ↔ q n + 2*t ≤ m := by
  constructor
  · rintro ⟨D,hD⟩
    by_contra! hlt
    obtain ⟨s,R,h,hr,hne⟩ := fails (collision hp ha hm hlt hD hD) D
    exact hne ((h.elim id id) s rfl R hr)
  · intro h
    exact ⟨maximum,(hs h).mono fun _ hx s he => (hx.2 s he).decode⟩

theorem complex (hn : 6 ≤ n) (hm : 1 ≤ m) :
    Recoverable ℂ n m t ↔ q n + 2*t ≤ m :=
  sharp hm (Prefix.complex hn rfl) (all_subsets_complex hn) (sufficient_complex hn)

theorem real (hn : 6 ≤ n) (hm : 1 ≤ m) :
    Recoverable ℝ n m t ↔ q n + 2*t ≤ m :=
  sharp hm (Prefix.real hn rfl) (all_subsets_real hn) (sufficient_real hn)

theorem zero_errors (hn : 6 ≤ n) (hm : 1 ≤ m) :
    (Recoverable ℂ n m 0 ↔ q n ≤ m) ∧ (Recoverable ℝ n m 0 ↔ q n ≤ m) := by
  simpa using And.intro (complex (t := 0) hn hm) (real (t := 0) hn hm)

end Unlabeled.Errors

