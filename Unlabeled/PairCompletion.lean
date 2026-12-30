module

public import Unlabeled.Tracks
public import Unlabeled.TransferWorld
import Mathlib.LinearAlgebra.Projectivization.Independence
import Mathlib.Tactic.FinCases

/-! Fixed-camera completion in Theorem 20. -/
@[expose] public noncomputable section
namespace Unlabeled.PairCompletion
open Topology Transfer Filter Matrix MvPolynomial
open scoped LinearAlgebra.Projectivization Matrix MatrixGroups Classical
variable {F : Type*} [Field F] {n m : ℕ}
abbrev View := Fin 3
abbrev Cameras (F : Type*) [Field F] := View → Camera F
abbrev Distinct (d : Cameras F) := Function.Injective fun i => (d i).center
abbrev WA (F : Type*) [Field F] (n : ℕ) := (lineAtlas F).pi (Fin n)

def general {A : Type*} (t : TopologicalSpace A)
    (h : @IsIrreducible _ t (Set.univ : Set A)) : Filter A where
  sets := {U | GenericOn t U Set.univ}
  univ_sets := GenericOn.self h.nonempty
  sets_of_superset := fun hu hs => GenericOn.mono hu fun _ hx => hs hx.2
  inter_sets := fun hu hv => GenericOn.inter h hu hv

private theorem pick {A : Type*} {t : TopologicalSpace A}
    {h : @IsIrreducible _ t (Set.univ : Set A)} {P : A → Prop}
    (hp : ∀ᶠ a in general t h, P a) : ∃ a, P a := by
  obtain ⟨a,_,ha⟩ := GenericOn.nonempty (show GenericOn t {a | P a} Set.univ from hp)
  exact ⟨a,ha⟩

private theorem oftenOpen {A : Type*} {t : TopologicalSpace A}
    {h : @IsIrreducible _ t (Set.univ : Set A)} {U : Set A}
    (ho : IsOpen[t] U) (hn : U.Nonempty) : ∀ᶠ a in general t h, a ∈ U :=
  GenericOn.of_isOpen ho (by simpa using hn)

theorem world_irred [Infinite F] :
    @IsIrreducible _ (WA F n).topology (Set.univ : Set (World F n)) := by
  let ψ := fun z : frameSet F n Empty => (frameMap z).1
  have sur : Function.Surjective ψ := fun w => by
    obtain ⟨z,hz⟩ := frameMap_surjective (w,fun j : Empty => j.elim)
    exact ⟨z,congrArg Prod.fst hz⟩
  have reg : (WA F n).IsRegular ψ := by
    refine Atlas.IsRegular.pi fun i => ?_
    have h (z : frameSet F n Empty) : LinearIndependent F
        ![eval z.1 ∘ fun k => MvPolynomial.X (.inl (i,k,0)), eval z.1 ∘ fun k => MvPolynomial.X (.inl (i,k,1))] := by
      simpa only [Function.comp_def, eval_X] using z.2.1 i
    refine (lineAtlas_isRegular _ _ h).congr fun z => Line.ext ?_
    simp only [ψ,frameMap,Line.ofBasis,Function.comp_def,eval_X]
  rw [← sur.range_eq]
  let := (sourceAtlas F n Empty).topology
  obtain ⟨w,_⟩ := (isIrreducible_source (F := F) (n := n) (ι := Empty)).nonempty
  obtain ⟨z,_⟩ := sur w.1
  exact reg.isIrreducible_range isOpen_frameSet ⟨_,z.property⟩

def observe (d : Camera F) (L : Line F) : ImageLine F :=
  if h : Visible d L then imageLine d L h else
    Projectivization.mk F (fun _ : Fin 3 => (1 : F)) (fun e => one_ne_zero (congrFun e 0))

theorem observe_eq {d : Camera F} {L : Line F} (h : Visible d L) :
    observe d L = imageLine d L h := by simp [observe,h]

abbrev Occ (n : ℕ) := View × Fin n
def obs (d : Cameras F) (w : World F n) (o : Occ n) := observe (d o.1) (w o.2)
def sample (d : Cameras F) (s : Fin m → Occ n) (w : World F n) : Data F m :=
  fun i _ => obs d w (s i)
def Seen (d : Cameras F) (s : Fin m → Occ n) (w : World F n) :=
  ∀ i, Visible (d (s i).1) (w (s i).2)

private theorem vec_open {σ : Type*} (P : Fin 3 → MvPolynomial σ F) :
    IsOpen[zariski F σ] {x | eval x ∘ P ≠ 0} := by
  let := zariski F σ
  have : {x : σ → F | eval x ∘ P ≠ 0} = ⋃ k, {x | eval x (P k) ≠ 0} := by
    ext x; simp [funext_iff]
  rw [this]
  exact isOpen_iUnion fun k => isOpen_ne_zero _

private theorem frame_image (d : Camera F) {u v : V4 F} {L : Line F} (hl : L.IsBasis u v) :
    Visible d L ↔ imageVec d.matrix u v ≠ 0 := by
  have h := visible_mk'_iff d.rank_matrix hl
  rw [Camera.mk'_matrix] at h
  exact h

private theorem frame_eq (d : Camera F) {u v : V4 F} {L : Line F} (hl : L.IsBasis u v)
    (hv : Visible d L) :
    imageLine d L hv = Projectivization.mk F _ ((frame_image d hl).mp hv) := by
  have h : ∀ h : Visible (Camera.mk' d.matrix d.rank_matrix) L,
      imageLine _ L h = Projectivization.mk F _ ((frame_image d hl).mp hv) :=
    fun h => imageLine_mk d.rank_matrix hl h
  generalize he : Camera.mk' d.matrix d.rank_matrix = d' at h
  rw [Camera.mk'_matrix] at he
  subst d'
  exact h hv

theorem open_sample (d : Cameras F) (s : Fin m → Occ n) {U : Set (Data F m)}
    (ho : IsOpen[(atlas F m).topology] U) :
    IsOpen[(WA F n).topology] {w | Seen d s w ∧ sample d s w ∈ U} := by
  refine (WA F n).isOpen_iff.2 fun a => ?_
  let σ := Fin n × Fin 2 × Fin 2
  let P (j : Fin m) : Fin 3 → MvPolynomial σ F :=
    let i := (s j).2
    let M := (d (s j).1).matrix.map (C : F →+* MvPolynomial σ F)
    (M *ᵥ lineU (a i) (fun k => MvPolynomial.X (i,k))) ⨯₃
      (M *ᵥ lineV (a i) (fun k => MvPolynomial.X (i,k)))
  let W := (WA F n).chart a
  have ev (x : σ → F) (j) : eval x ∘ P j = imageVec (d (s j).1).matrix
      (lineU (a (s j).2) (fun k => x ((s j).2,k)))
      (lineV (a (s j).2) (fun k => x ((s j).2,k))) := by
    have aux (v : Fin 4 → MvPolynomial σ F) :
        eval x ∘ ((d (s j).1).matrix.map C *ᵥ v) =
          (d (s j).1).matrix *ᵥ (eval x ∘ v) := by
      funext i
      simp [Matrix.mulVec,dotProduct]
    unfold P imageVec
    dsimp only
    rw [map_cross,aux,aux,map_lineU,map_lineV]
    simp [Function.comp_def]
  let D := {x : σ → F | ∀ j, eval x ∘ P j ≠ 0}
  have hD : IsOpen[zariski F σ] D := by
    let := zariski F σ
    unfold D
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => vec_open _
  have iffD (x : σ → F) : x ∈ D ↔ Seen d s (W x) := by
    refine forall_congr' fun j => ?_
    rw [ev]
    exact (frame_image _ (lineChart_isBasis _ _)).symm
  have reg : (atlas F m).IsRegular (fun x : D => sample d s (W x.val)) := by
    refine Atlas.IsRegular.pi fun j => Atlas.IsRegular.pi fun i => ?_
    refine (projAtlas_isRegular (D := D) (d := 2) (LinearEquiv.refl F _) (P j)
      (fun x => x.property j)).congr fun x => ?_
    have hv := (iffD x.val).1 x.property j
    unfold sample obs
    rw [observe_eq hv]
    refine Eq.trans ?_ (frame_eq _ (lineChart_isBasis (a (s j).2) (fun k => x.val ((s j).2,k))) hv).symm
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨1,by rw [one_smul]; exact (ev x.val j).symm⟩
  convert reg.isOpen_preimage hD ho using 1
  ext x
  constructor
  · exact fun hx => ⟨⟨x,(iffD x).2 hx.1⟩,hx.2,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(iffD _).1 x.property,hx⟩

variable [Infinite F]
def worlds (F : Type*) [Field F] [Infinite F] (n : ℕ) :=
  general (WA F n).topology world_irred
private def images (F : Type*) [Field F] [Infinite F] (m : ℕ) :=
  general (atlas F m).topology (isIrreducible_orderedData 1 (Fin m))

private theorem avoidCenter (i : Fin m) {p q : Camera F} (hne : p.center ≠ q.center) :
    ∀ᶠ x in images F m, ¬ q.center ≤ backproj p (x i 0) := by
  obtain ⟨z,hz⟩ := twoViewLiftable_nonempty (n := 1) hne
  have hq : q.center ≠ ⊥ := by
    intro H
    have hh := q.finrank_center
    rw [H,finrank_bot] at hh
    omega
  obtain ⟨o,ho,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq
  have he : q.center = Submodule.span F {o} := (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_singleton_le_iff_mem _ _ |>.2 ho)
    (by rw [q.finrank_center,finrank_span_singleton hn])).symm
  have key (y : ImageLine F) : ¬ q.center ≤ backproj p y ↔ y.rep ⬝ᵥ p.matrix *ᵥ o ≠ 0 := by
    rw [he,Submodule.span_singleton_le_iff_mem,mem_backproj_iff]
  apply oftenOpen (U := {x : Data F m | ¬ q.center ≤ backproj p (x i 0)})
  · refine (atlas F m).isOpen_iff.2 fun a => ?_
    convert isOpen_ne_zero (∑ j, hvect a i j * C ((p.matrix *ᵥ o) j)) using 1
    ext x
    obtain ⟨u,hu⟩ := hvect_rep a x i
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,key,map_sum,map_mul,eval_C]
    change (chart a x i 0).rep ⬝ᵥ (p.matrix *ᵥ o) ≠ 0 ↔
      (eval x ∘ hvect a i) ⬝ᵥ (p.matrix *ᵥ o) ≠ 0
    rw [← hu,smul_dotProduct,smul_eq_mul]
    simp [u.ne_zero]
  · exact ⟨fun _ => z 0,hz.2.2.1 0⟩


def Sparse (s : Fin m → Occ n) := Function.Injective s ∧ ∀ l : Fin n,
  ∃ a b : View, a ≠ b ∧ ∀ i, (s i).2 = l → (s i).1 = a ∨ (s i).1 = b

variable {d c : Cameras F}

omit [Infinite F] in
private theorem fill (s : Fin m → Occ n) (hi : Function.Injective s)
    (h : Data F m) (hg : ∀ i j, (s i).1 ≠ j → ¬ (d j).center ≤ backproj (d (s i).1) (h i 0))
    (l : Fin n) {a b : View} (y : ImageLine F) (hy : ¬ (d b).center ≤ backproj (d a) y) :
    ∃ z : ImageLine F, (¬ (d b).center ≤ backproj (d a) z) ∧
      ∀ i, s i = (a,l) → h i 0 = z := by
  by_cases H : ∃ i, s i = (a,l)
  · obtain ⟨i,he⟩ := H
    have hab : a ≠ b := by
      rintro rfl
      exact hy (center_le_backproj _ _)
    have g := hg i b (by simpa [he])
    rw [he] at g
    exact ⟨_,g,fun j hj => by rw [hi (hj.trans he.symm)]⟩
  · exact ⟨_,hy,fun i he => (H ⟨i,he⟩).elim⟩

theorem free_sample (hd : Distinct d) {s : Fin m → Occ n} (hs : Sparse s)
    {U : Set (Data F m)} (ho : IsOpen[(atlas F m).topology] U) (hn : U.Nonempty) :
    ∀ᶠ w in worlds F n, Seen d s w ∧ sample d s w ∈ U := by
  apply oftenOpen (open_sample d s ho)
  have allgood : ∀ᶠ x in images F m, ∀ i j, (s i).1 ≠ j →
      ¬ (d j).center ≤ backproj (d (s i).1) (x i 0) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h =>
      avoidCenter i (hd.ne h)
  obtain ⟨x,hx,hg⟩ := pick ((oftenOpen (h := isIrreducible_orderedData 1 (Fin m)) ho hn).and allgood)
  have aux (l : Fin n) : ∃ L : Line F, ∀ i, (s i).2 = l →
      Visible (d (s i).1) L ∧ observe (d (s i).1) L = x i 0 := by
    obtain ⟨a,b,hab,hcover⟩ := hs.2 l
    obtain ⟨y,hy⟩ := twoViewLiftable_nonempty (n := 1) (hd.ne hab)
    obtain ⟨u,hu,eu⟩ := fill s hs.1 x hg l _ (hy.2.2.1 0)
    obtain ⟨v,hv,ev⟩ := fill s hs.1 x hg l _ (hy.2.2.2 0)
    obtain ⟨L,⟨ha,hb,H,K⟩,_⟩ := existsUnique_line_of_distinct_centers hu hv
    refine ⟨L,fun i hi => ?_⟩
    rcases hcover i hi with e | e
    · rw [e,observe_eq ha,H,eu i (Prod.ext e hi)]
      exact ⟨ha,rfl⟩
    · rw [e,observe_eq hb,K,ev i (Prod.ext e hi)]
      exact ⟨hb,rfl⟩
  choose w hw using aux
  refine ⟨w,fun i => (hw _ i rfl).1,?_⟩
  have he : sample d s w = x := funext fun i => funext fun j => by
    fin_cases j
    exact (hw _ i rfl).2
  exact he.symm ▸ hx

omit [Infinite F] in
private theorem mk_ne {v w : V3 F} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk F v hv ≠ Projectivization.mk F w hw ↔ v ⨯₃ w ≠ 0 := by
  rw [crossProduct_ne_zero_iff_linearIndependent,← Projectivization.independent_pair_iff_ne,
    Projectivization.independent_mk_iff_LinearIndependent]

omit [Infinite F] in
private theorem rep_ne (x y : ImageLine F) : x.rep ⨯₃ y.rep ≠ 0 ↔ x ≠ y := by
  rw [← mk_ne x.rep_ne_zero y.rep_ne_zero,x.mk_rep,y.mk_rep]

/-- Homogeneous polynomial representatives in each target chart. -/
def PolyVec (g : Data F m → V3 F) := ∀ a : Pivot m,
  ∃ P : Fin 3 → MvPolynomial (Idx m) F, ∀ x : Idx m → F,
    ∃ u : Fˣ, u.val • g (chart a x) = eval x ∘ P

omit [Infinite F] in
theorem PolyVec.coord (i : Fin m) : PolyVec (F := F) (fun x => (x i 0).rep) :=
  fun a => ⟨hvect a i,fun x => hvect_rep a x i⟩

omit [Infinite F] in
theorem PolyVec.const (v : V3 F) : PolyVec (m := m) (fun _ => v) :=
  fun _ => ⟨C ∘ v,fun _ => ⟨1,by ext; simp⟩⟩

omit [Infinite F] in
theorem PolyVec.cross {g k : Data F m → V3 F} (hg : PolyVec g) (hk : PolyVec k) :
    PolyVec (fun x => g x ⨯₃ k x) := by
  intro a
  obtain ⟨P,hp⟩ := hg a
  obtain ⟨Q,hq⟩ := hk a
  refine ⟨P ⨯₃ Q,fun x => ?_⟩
  obtain ⟨u,hu⟩ := hp x
  obtain ⟨v,hv⟩ := hq x
  refine ⟨u*v,?_⟩
  rw [map_cross,← hu,← hv]
  simp [smul_smul,mul_comm]

omit [Infinite F] in
theorem PolyVec.open_ne {g : Data F m → V3 F} (hg : PolyVec g) :
    IsOpen[(atlas F m).topology] {x | g x ≠ 0} := by
  refine (atlas F m).isOpen_iff.2 fun a => ?_
  obtain ⟨P,hp⟩ := hg a
  convert vec_open P using 1
  ext x
  obtain ⟨u,hu⟩ := hp x
  simp [← hu,u.ne_zero]


omit [Infinite F] in
theorem PolyVec.pred {a b r : Camera F} (N : Normal a b r) (i j : Fin m) :
    PolyVec (F := F) (m := m) (N.valAt i j) := by
  intro t
  obtain ⟨P,hp⟩ := PolyVec.coord (F := F) i t
  obtain ⟨Q,hq⟩ := PolyVec.coord (F := F) j t
  refine ⟨N.poly P Q,fun x => ?_⟩
  obtain ⟨u,hu⟩ := hp x
  obtain ⟨v,hv⟩ := hq x
  exact ⟨u*v,by rw [N.ev_poly,← hu,← hv,N.scale]; rfl⟩

omit [Infinite F] in
theorem different (x : ImageLine F) : ∃ y : ImageLine F, y ≠ x := by
  let a : V3 F := Pi.single 0 1
  let b : V3 F := Pi.single 1 1
  have ha : a ≠ 0 := fun h => by simpa [a] using congrFun h 0
  have hb : b ≠ 0 := fun h => by simpa [b] using congrFun h 1
  by_cases H : Projectivization.mk F a ha = x
  · refine ⟨Projectivization.mk F b hb,?_⟩
    rw [← H,ne_eq,Projectivization.mk_eq_mk_iff']
    rintro ⟨t,ht⟩
    simpa [a,b,Pi.single_apply] using congrFun ht 1
  exact ⟨_,H⟩

private theorem third_free (hc : Distinct c) (z : ImageLine F) :
    ∃ h ∈ actual (c 0) (c 1) (c 2), h 2 0 ≠ z := by
  let := (imageAtlas F 2 (Fin 2)).topology
  obtain ⟨h,_,ha,hb⟩ := (isIrreducible_orderedData (F := F) 2 (Fin 2)).isPreirreducible
    _ _ (isOpen_twoViewLiftable (c 2) (c 0)) (isOpen_twoViewLiftable (c 2) (c 1))
    (by simpa using twoViewLiftable_nonempty (n := 2) (hc.ne (show (2 : View) ≠ 0 by decide)))
    (by simpa using twoViewLiftable_nonempty (n := 2) (hc.ne (show (2 : View) ≠ 1 by decide)))
  have hn : ∃ i, h 0 i ≠ z := by
    by_contra! H
    exact (by decide : (0 : Fin 2) ≠ 1) (ha.1 ((H 0).trans (H 1).symm))
  obtain ⟨i,hi⟩ := hn
  have hg : (fun j (_ : Fin 1) => h j i) ∈ PairGood (c 2) (c 0) (c 1) :=
    ⟨⟨Function.injective_of_subsingleton _,Function.injective_of_subsingleton _,
      fun _ => ha.2.2.1 i,fun _ => ha.2.2.2 i⟩,
     ⟨Function.injective_of_subsingleton _,Function.injective_of_subsingleton _,
      fun _ => hb.2.2.1 i,fun _ => hb.2.2.2 i⟩⟩
  obtain ⟨v,L,hL⟩ := good_lift hg
  refine ⟨fun j _ => ![h 1 i,v,h 0 i] j,⟨L,?_⟩,hi⟩
  intro j
  fin_cases j
  · exact hL 1
  · exact hL 2
  · exact hL 0

abbrev normal (c : Cameras F) := normalizeTriple (c 0) (c 1) (c 2)

theorem prediction_avoid (hc : Distinct c) (z : ImageLine F) :
    ∃ x : Data F 2, (normal c).valAt 0 1 x ⨯₃ z.rep ≠ 0 := by
  let := (atlas F 3).topology
  let N := normal c
  have h := N.actual_nonzero (hc.ne (by decide)) (hc.ne (by decide)) (hc.ne (by decide))
  obtain ⟨t,ht,hn⟩ := third_free hc z
  obtain ⟨x,hx,hv,hd⟩ := (irreducible_actual (h.mono Set.inter_subset_left)).isPreirreducible
    _ _ (N.open_nonzero 0 1) ((PolyVec.coord (F := F) (m := 3) 2).cross
      (PolyVec.const z.rep)).open_ne h ⟨t,ht,(rep_ne _ _).2 hn⟩
  refine ⟨Normal.pair x,?_⟩
  change N.valAt 0 1 x ⨯₃ z.rep ≠ 0
  rw [← mk_ne hv z.rep_ne_zero,z.mk_rep]
  exact (N.value_image hx hv).trans_ne ((rep_ne _ _).1 hd)

private theorem proper (hc : Distinct c) : ((variety c)ᶜ).Nonempty := by
  let N := normal c
  obtain ⟨x,hx,hv⟩ := N.actual_nonzero (hc.ne (by decide)) (hc.ne (by decide)) (hc.ne (by decide))
  obtain ⟨y,hy⟩ := different (x 2 0)
  refine ⟨fun j _ => ![x 0 0,x 1 0,y] j,fun he => hy ?_⟩
  exact
    ((N.graph_of_X he hv).choose_spec.symm.trans (N.value_image hx hv))

theorem outside (hd : Distinct d) (hc : Distinct c)
    (hne : ¬ ∃ g : PGL(4,F), g • d = c) (l : View → Fin n) :
    ∀ᶠ w in worlds F n, sample d (fun i => (i,l i)) w ∉ variety c := by
  let := (atlas F 3).topology
  have ho : IsOpen (variety c)ᶜ := isClosed_closure.isOpen_compl
  let s := fun i => (i,l i)
  by_cases H : ∀ j, l j = l 0
  · have hs : ¬ actual (d 0) (d 1) (d 2) ⊆ variety c := fun he =>
      hne ((variety_subset_iff_equiv hd hc).1 (closure_minimal he isClosed_closure))
    obtain ⟨x,⟨L,hL⟩,hx⟩ := Set.not_subset.mp hs
    have he : cams (d 0) (d 1) (d 2) = d := by funext j; fin_cases j <;> rfl
    rw [he] at hL
    have E : sample d s (fun _ => L) = x := by
      funext j i
      fin_cases i
      exact (observe_eq (hL j).choose).trans (hL j).choose_spec
    have hn : {w | Seen d s w ∧ sample d s w ∈ (variety c)ᶜ}.Nonempty :=
      ⟨fun _ => L,fun j => (hL j).choose,by rw [E]; exact hx⟩
    exact (oftenOpen (h := world_irred) (open_sample d s ho) hn).mono fun _ hw => hw.2
  have sp : Sparse s := by
    refine ⟨fun _ _ e => congrArg Prod.fst e,fun k => ?_⟩
    have : ∃ j, l j ≠ k := by
      by_contra! h
      exact H fun j => (h j).trans (h 0).symm
    obtain ⟨j,hj⟩ := this
    exact ⟨j.succAbove 0,j.succAbove 1,j.succAbove_right_injective.ne (by decide),
      fun i hi => by
        obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq (show i ≠ j by rintro rfl; exact hj hi)
        change i = _ ∨ i = _
        fin_cases r
        · exact .inl hr.symm
        · exact .inr hr.symm⟩
  exact (free_sample hd sp ho (proper hc)).mono fun _ hw => hw.2


/-- Order the two given views using the missing view alone. -/
def order (j : View) : Equiv.Perm View := Equiv.swap 2 j

@[simp] theorem order_last (j : View) : order j 2 = j := by simp [order]

abbrev Slot (n : ℕ) := View × Fin n × Fin n
def first (s : Slot n) : Occ n := (order s.1 0,s.2.1)
def second (s : Slot n) : Occ n := (order s.1 1,s.2.2)
def inputs (s : Slot n) := ![first s,second s]
def rot (c : Cameras F) (j : View) : Cameras F := c ∘ order j

omit [Infinite F] in
theorem rotated (hc : Distinct c) (j : View) : Distinct (rot c j) :=
  hc.comp (order j).injective

def value (d c : Cameras F) (s : Slot n) (w : World F n) :=
  (normal (rot c s.1)).valAt 0 1 (sample d (inputs s) w)

def Realizes (d c : Cameras F) (s : Slot n) (w : World F n) (L : Line F) :=
  (∀ j, Visible (c j) L) ∧
  observe (c (first s).1) L = obs d w (first s) ∧
  observe (c (second s).1) L = obs d w (second s)

omit [Infinite F] in
theorem prediction {s : Slot n} {w : World F n} {L : Line F}
    (hL : Realizes d c s w L) (hv : value d c s w ≠ 0) :
    Projectivization.mk F _ hv = observe (c s.1) L := by
  let x : Data F 3 := fun j _ =>
    ![obs d w (first s),obs d w (second s),observe (c s.1) L] j
  have hx : x ∈ actual (rot c s.1 0) (rot c s.1 1) (rot c s.1 2) := by
    refine ⟨L,fun j => ?_⟩
    fin_cases j
    · exact ⟨hL.1 _,(observe_eq (hL.1 _)).symm.trans hL.2.1⟩
    · exact ⟨hL.1 _,(observe_eq (hL.1 _)).symm.trans hL.2.2⟩
    · change ∃ h : Visible (c (order s.1 2)) L, imageLine _ _ h = observe (c s.1) L
      rw [order_last]
      exact ⟨_,(observe_eq (hL.1 _)).symm⟩
  exact (normal (rot c s.1)).value_image hx hv

omit [Infinite F] in
theorem two_sparse (a b : Occ n) (hab : a ≠ b) : Sparse ![a,b] := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hab,Ne.symm hab]
  · intro l
    by_cases H : a.1 = b.1
    · refine ⟨a.1,if a.1 = 0 then 1 else 0,by split <;> rename_i h <;> simp [h],fun i _ => .inl ?_⟩
      fin_cases i
      · rfl
      · exact H.symm
    · refine ⟨_,_,H,fun i _ => ?_⟩
      fin_cases i
      · exact .inl rfl
      · exact .inr rfl

omit [Infinite F] in
theorem sparse_inputs (s : Slot n) : Sparse (inputs s) :=
  two_sparse _ _ fun h => (by decide : (0 : View) ≠ 1)
    ((order s.1).injective (congrArg Prod.fst h))

theorem pair_lift (hd : Distinct d) (hc : Distinct c) (s : Slot n) :
    ∀ᶠ w in worlds F n, value d c s w ≠ 0 ∧ ∃ L, Realizes d c s w L := by
  let k := rot c s.1
  have hk := rotated hc s.1
  let N := normal k
  obtain ⟨t,_,ht⟩ := N.actual_nonzero (hk.ne (by decide)) (hk.ne (by decide)) (hk.ne (by decide))
  have hn : {x : Data F 2 | N.valAt 0 1 x ≠ 0}.Nonempty := ⟨Normal.pair t,ht⟩
  have hg := good_nonempty (p := k 0) (b := k 1) (c := k 2)
    (hk.ne (by decide)) (hk.ne (by decide))
  filter_upwards [free_sample hd (sparse_inputs s) (N.open_nonzero 0 1) hn,
    free_sample hd (sparse_inputs s) good_open hg] with w hw hw'
  obtain ⟨z,L,hL⟩ := good_lift hw'.2
  have he : cams (k 0) (k 1) (k 2) = k := by funext j; fin_cases j <;> rfl
  rw [he] at hL
  refine ⟨hw.2,L,?_,(observe_eq (hL 0).choose).trans (hL 0).choose_spec,
    (observe_eq (hL 1).choose).trans (hL 1).choose_spec⟩
  intro j
  obtain ⟨i,rfl⟩ := (order s.1).surjective j
  exact (hL i).choose

theorem avoid_fixed (hd : Distinct d) (hc : Distinct c) (s : Slot n) (z : ImageLine F) :
    ∀ᶠ w in worlds F n, ∀ L, Realizes d c s w L → observe (c s.1) L ≠ z := by
  have H := prediction_avoid (rotated hc s.1) z
  have ho := ((PolyVec.pred (m := 2) (normal (rot c s.1)) 0 1).cross
    (PolyVec.const z.rep)).open_ne
  filter_upwards [free_sample hd (sparse_inputs s) ho H,pair_lift hd hc s] with w hw hv L hL
  rw [← prediction hL hv.1]
  exact ((mk_ne hv.1 z.rep_ne_zero).2 hw.2).trans_eq z.mk_rep

theorem avoid_observed (hd : Distinct d) (hc : Distinct c)
    (hne : ¬ ∃ g : PGL(4,F), g • d = c) (s : Slot n) (l : Fin n) :
    ∀ᶠ w in worlds F n, ∀ L, Realizes d c s w L → observe (c s.1) L ≠ obs d w (s.1,l) := by
  let t : View → Fin n := ![s.2.1,s.2.2,l]
  let r := t ∘ (order s.1).symm
  filter_upwards [outside hd hc hne r] with w hw L hL he
  apply hw
  apply (reorder_iff c _ (order s.1)).mp
  let := (atlas F 3).topology
  apply subset_closure
  have eq : cams (c (order s.1 0)) (c (order s.1 1)) (c (order s.1 2)) = c ∘ order s.1 := by
    funext j; fin_cases j <;> rfl
  refine ⟨L,?_⟩
  change ∀ j, ∃ h : Visible (cams ((c ∘ order s.1) 0) ((c ∘ order s.1) 1) ((c ∘ order s.1) 2) j) L, _
  change cams ((c ∘ order s.1) 0) ((c ∘ order s.1) 1) ((c ∘ order s.1) 2) = _ at eq
  rw [eq]
  intro j
  refine ⟨hL.1 _,(observe_eq (hL.1 _)).symm.trans ?_⟩
  change observe (c (order s.1 j)) L = obs d w (order s.1 j,r (order s.1 j))
  simp only [r,Function.comp_apply,Equiv.symm_apply_apply]
  fin_cases j
  · exact hL.2.1
  · exact hL.2.2
  · simpa [t] using he


def Separate (s t : Slot n) := ∀ i j, inputs s i ≠ inputs t j

omit [Infinite F] in
private theorem four_sparse {s t : Slot n} (he : s.1 = t.1) (hs : Separate s t) :
    Sparse ![first s,second s,first t,second t] := by
  have h01 : first s ≠ second s := (sparse_inputs s).1.ne (show (0 : Fin 2) ≠ 1 by decide)
  have h23 : first t ≠ second t := (sparse_inputs t).1.ne (show (0 : Fin 2) ≠ 1 by decide)
  have h02 : first s ≠ first t := hs 0 0
  have h03 : first s ≠ second t := hs 0 1
  have h12 : second s ≠ first t := hs 1 0
  have h13 : second s ≠ second t := hs 1 1
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [h01,h23,h02,h03,h12,h13,Ne.symm h01,Ne.symm h23,Ne.symm h02,Ne.symm h03,
        Ne.symm h12,Ne.symm h13]
  · refine fun _ => ⟨order s.1 0,order s.1 1,(order s.1).injective.ne (by decide),fun i _ => ?_⟩
    fin_cases i <;> simp [first,second,he]

theorem avoid_prediction (hd : Distinct d) (hc : Distinct c)
    {s t : Slot n} (he : s.1 = t.1) (hs : Separate s t) :
    ∀ᶠ w in worlds F n, ∀ L M, Realizes d c s w L → Realizes d c t w M →
      observe (c s.1) L ≠ observe (c t.1) M := by
  let N := normal (rot c s.1)
  let K := normal (rot c t.1)
  have ho := ((PolyVec.pred (m := 4) N 0 1).cross (PolyVec.pred K 2 3)).open_ne
  have hk := rotated hc t.1
  obtain ⟨x,_,hx⟩ := K.actual_nonzero (hk.ne (by decide)) (hk.ne (by decide)) (hk.ne (by decide))
  obtain ⟨y,hy⟩ := prediction_avoid (rotated hc s.1) (Projectivization.mk F _ hx)
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep (K := F) _ hx
  have hn : {v : Data F 4 | N.valAt 0 1 v ⨯₃ K.valAt 2 3 v ≠ 0}.Nonempty := by
    refine ⟨fun j _ => ![y 0 0,y 1 0,x 0 0,x 1 0] j,?_⟩
    change N.valAt 0 1 y ⨯₃ K.valAt 0 1 x ≠ 0
    rw [← ha,Units.smul_def,map_smul] at hy
    exact fun e => hy (by rw [e,smul_zero])
  filter_upwards [free_sample hd (four_sparse he hs) ho hn,pair_lift hd hc s,pair_lift hd hc t]
    with w hw h1 h2 L M hl hm
  rw [← prediction hl h1.1,← prediction hm h2.1,mk_ne]
  exact hw.2

theorem obs_avoid (hd : Distinct d) (o : Occ n) (z : ImageLine F) :
    ∀ᶠ w in worlds F n, Visible (d o.1) (w o.2) ∧ obs d w o ≠ z := by
  let s : Fin 1 → Occ n := fun _ => o
  have hs : Sparse s := by
    refine ⟨Function.injective_of_subsingleton _,fun _ =>
      ⟨o.1,order o.1 0,?_,fun _ _ => .inl rfl⟩⟩
    exact (order_last o.1) ▸ (order o.1).injective.ne (show (2 : View) ≠ 0 by decide)
  obtain ⟨y,hy⟩ := different z
  have ho := ((PolyVec.coord (F := F) (m := 1) 0).cross (PolyVec.const z.rep)).open_ne
  filter_upwards [free_sample hd hs ho ⟨fun _ _ => y,(rep_ne y z).2 hy⟩] with w hw
  exact ⟨hw.1 0,(rep_ne _ _).1 hw.2⟩

theorem obs_distinct (hd : Distinct d) {a b : Occ n} (hab : a ≠ b) :
    ∀ᶠ w in worlds F n, obs d w a ≠ obs d w b := by
  let z : ImageLine F := Projectivization.mk F (fun _ => (1 : F))
    (fun h => one_ne_zero (congrFun h 0))
  obtain ⟨y,hy⟩ := different z
  have ho := ((PolyVec.coord (F := F) (m := 2) 0).cross (PolyVec.coord 1)).open_ne
  filter_upwards [free_sample hd (two_sparse a b hab) ho
    ⟨fun i _ => ![y,z] i,(rep_ne y z).2 hy⟩] with w hw
  exact (rep_ne _ _).1 hw.2

def Clear (d : Cameras F) (w : World F n) (B : View → Finset (ImageLine F)) :=
  (∀ j, Valid (d j) w) ∧ ∀ j i, observe (d j) (w i) ∉ B j

theorem clear_true (hd : Distinct d) (B : View → Finset (ImageLine F)) :
    ∀ᶠ w in worlds F n, Clear d w B := by
  let z : ImageLine F := Projectivization.mk F (fun _ => (1 : F))
    (fun h => one_ne_zero (congrFun h 0))
  have hv : ∀ᶠ w in worlds F n, ∀ j i, Visible (d j) (w i) :=
    eventually_all.2 fun j => eventually_all.2 fun i =>
      (obs_avoid hd (j,i) z).mono fun _ hw => hw.1
  have hi : ∀ᶠ w in worlds F n, ∀ j (i l : Fin n), i ≠ l →
      observe (d j) (w i) ≠ observe (d j) (w l) :=
    eventually_all.2 fun j => eventually_all.2 fun i => eventually_all.2 fun l =>
      eventually_all.2 fun h => obs_distinct hd (a := (j,i)) (b := (j,l))
        (fun he => h (congrArg Prod.snd he))
  have hb : ∀ᶠ w in worlds F n, ∀ j i (x : ↥(B j)), observe (d j) (w i) ≠ x.val :=
    eventually_all.2 fun j => eventually_all.2 fun i => eventually_all.2 fun x =>
      (obs_avoid hd (j,i) x.val).mono fun _ hw => hw.2
  filter_upwards [hv,hi,hb] with w v h b
  refine ⟨fun j => ⟨v j,fun i l he => by_contra fun hn => h j i l hn ?_⟩,
    fun j i he => b j i ⟨_,he⟩ rfl⟩
  rw [observe_eq (v j i),observe_eq (v j l)]
  exact he


omit [Infinite F] in
theorem match_input {w : World F n} {L : Line F} {s : Slot n} (h : Realizes d c s w L)
    (i : Fin 2) : observe (c (inputs s i).1) L = obs d w (inputs s i) := by
  fin_cases i
  · exact h.2.1
  · exact h.2.2

omit [Infinite F] in
private theorem classify (s : Slot n) (j : View) :
    j = s.1 ∨ ∃ i, (inputs s i).1 = j := by
  obtain ⟨i,rfl⟩ := (order s.1).surjective j
  fin_cases i
  · exact .inr ⟨0,rfl⟩
  · exact .inr ⟨1,rfl⟩
  · exact .inl (order_last _)

theorem disjoint_images (hd : Distinct d) (hc : Distinct c)
    (hne : ¬ ∃ g : PGL(4,F), g • d = c) {s t : Slot n} (hs : Separate s t) (j : View) :
    ∀ᶠ w in worlds F n, ∀ L M, Realizes d c s w L → Realizes d c t w M →
      observe (c j) L ≠ observe (c j) M := by
  rcases classify s j with H | ⟨i,hi⟩
  · rcases classify t j with K | ⟨l,hl⟩
    · filter_upwards [avoid_prediction hd hc (H.symm.trans K) hs] with w hw L M hL hM
      simpa only [← H,← K] using hw L M hL hM
    · filter_upwards [avoid_observed hd hc hne s (inputs t l).2] with w hw L M hL hM
      have h := hw L hL
      rw [← H,← hl,Prod.mk.eta,← match_input hM] at h
      rwa [hl] at h
  · rcases classify t j with K | ⟨l,hl⟩
    · filter_upwards [avoid_observed hd hc hne t (inputs s i).2] with w hw L M hL hM
      have h := hw M hM
      rw [← K,← hi,Prod.mk.eta,← match_input hL,hi] at h
      exact h.symm
    · filter_upwards [obs_distinct hd (hs i l)] with w hw L M hL hM
      rw [← match_input hL,← match_input hM,hi,hl] at hw
      exact hw

variable {r : ℕ}
theorem pairs (hd : Distinct d) (hc : Distinct c)
    (hne : ¬ ∃ g : PGL(4,F), g • d = c) (B : View → Finset (ImageLine F))
    (s : Fin r → Slot n) (hs : ∀ i j, i ≠ j → Separate (s i) (s j)) :
    ∀ᶠ w in worlds F n, Clear d w B ∧ ∃ v : World F r,
      Clear c v B ∧ ∀ i, Realizes d c (s i) w (v i) := by
  have h1 : ∀ᶠ w in worlds F n, ∀ i, ∃ L, Realizes d c (s i) w L :=
    eventually_all.2 fun i => (pair_lift hd hc (s i)).mono fun _ h => h.2
  have h2 : ∀ᶠ w in worlds F n, ∀ i l, i ≠ l → ∀ j L M,
      Realizes d c (s i) w L → Realizes d c (s l) w M →
      observe (c j) L ≠ observe (c j) M :=
    eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 fun h =>
      eventually_all.2 fun j => disjoint_images hd hc hne (hs i l h) j
  have h3 : ∀ᶠ w in worlds F n, ∀ i (z : ↥(B (s i).1)) L,
      Realizes d c (s i) w L → observe (c (s i).1) L ≠ z.val :=
    eventually_all.2 fun i => eventually_all.2 fun z => avoid_fixed hd hc (s i) z.val
  filter_upwards [clear_true hd B,h1,h2,h3] with w hw hL hi hb
  choose v hv using hL
  refine ⟨hw,v,⟨fun j => ⟨fun i => (hv i).1 j,?_⟩,?_⟩,hv⟩
  · intro i l he
    by_contra hn
    apply hi i l hn j _ _ (hv i) (hv l)
    rw [observe_eq ((hv i).1 j),observe_eq ((hv l).1 j)]
    exact he
  · intro j i he
    rcases classify (s i) j with rfl | ⟨l,rfl⟩
    · exact hb i ⟨_,he⟩ _ (hv i) rfl
    · rw [match_input (hv i) l] at he
      exact hw.2 _ _ he


/-- Fix the added independent lines in a chart through a point of a witnessing open. -/
theorem project_worlds {P : World F n → Prop}
    (hp : ∀ᶠ w in worlds F (n+r), P (w ∘ Fin.castAdd r)) :
    ∀ᶠ w in worlds F n, P w := by
  obtain ⟨U,ho,⟨w,_,hw⟩,hu⟩ := (show GenericOn (WA F (n+r)).topology
    {w | P (w ∘ Fin.castAdd r)} Set.univ from hp)
  obtain ⟨a,x,rfl⟩ := (WA F (n+r)).cover w
  let σ (l : ℕ) := Fin l × Fin 2 × Fin 2
  let φ : σ (n+r) → MvPolynomial (σ n) F :=
    fun k => Fin.addCases (motive := fun _ => MvPolynomial (σ n) F)
      (fun i => MvPolynomial.X (i,k.2)) (fun j => C (x (Fin.natAdd n j,k.2))) k.1
  let V := (WA F (n+r)).chart a ⁻¹' U
  have hV : IsOpen[zariski F (σ (n+r))] V := (WA F (n+r)).isOpen_iff.1 ho a
  have hpre : IsOpen[zariski F (σ n)] (Zariski.polyMap φ ⁻¹' V) := by
    obtain ⟨S,he⟩ := isOpen_zariski_iff.1 hV
    rw [he]
    refine isOpen_zariski_iff.2 ⟨(aeval φ) '' S,?_⟩
    ext y
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.exists_mem_image,← Zariski.eval_polyMap]
    rfl
  let b := a ∘ Fin.castAdd r
  let y : σ n → F := fun k => x (Fin.castAdd r k.1,k.2)
  have hy : Zariski.polyMap φ y = x := by
    funext ⟨i,j⟩
    induction i using Fin.addCases with
    | left i => simp [Zariski.polyMap,φ,y]
    | right i => simp [Zariski.polyMap,φ]
  refine ⟨_,(WA F n).isOpen_chart_image b hpre,⟨_,trivial,y,?_,rfl⟩,?_⟩
  · change Zariski.polyMap φ y ∈ V
    rwa [hy]
  · rintro _ ⟨_,t,ht,rfl⟩
    have he : (WA F n).chart b t =
        (WA F (n+r)).chart a (Zariski.polyMap φ t) ∘ Fin.castAdd r := by
      funext i
      change lineChart (a (Fin.castAdd r i)) (fun l => t (i,l)) =
        lineChart (a (Fin.castAdd r i)) (fun l => Zariski.polyMap φ t (Fin.castAdd r i,l))
      simp [Zariski.polyMap,φ]
    change P _
    rw [he]
    exact hu ⟨trivial,ht⟩

/-- Nonempty disjoint blocks with at most two different views each. -/
structure Blocks (n r : ℕ) where
  part : Fin r → Finset (Occ n)
  nonempty : ∀ i, (part i).Nonempty
  small : ∀ i, (part i).card ≤ 2
  tracking : ∀ i, Set.InjOn Prod.fst (part i : Set (Occ n))
  unique : ∀ i l o, o ∈ part i → o ∈ part l → i = l

namespace Blocks
variable (B : Blocks n r)
theorem missing (i : Fin r) : ∃ j : View, j ∉ (B.part i).image Prod.fst := by
  have h : ((B.part i).image Prod.fst).card < (Finset.univ : Finset View).card :=
    lt_of_le_of_lt (Finset.card_image_le.trans (B.small i)) (by decide)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨j,hj⟩

def label (i : Fin r) (j : View) : Fin (n+r) :=
  if h : ∃ l, (j,l) ∈ B.part i then Fin.castAdd r h.choose else Fin.natAdd n i

theorem label_eq {i : Fin r} {j : View} {l : Fin n} (h : (j,l) ∈ B.part i) :
    B.label i j = Fin.castAdd r l := by
  have H : ∃ l, (j,l) ∈ B.part i := ⟨l,h⟩
  unfold label
  simp only [H,↓reduceDIte]
  exact congrArg (Fin.castAdd r) (congrArg Prod.snd (B.tracking i H.choose_spec h rfl))

theorem label_inj (j : View) : Function.Injective (fun i => B.label i j) := by
  intro i l h
  dsimp only [label] at h
  split at h <;> split at h
  · rename_i a b
    have he : a.choose = b.choose := Fin.ext (congrArg (fun i : Fin (n+r) => i.val) h)
    exact B.unique i l _ a.choose_spec (he.symm ▸ b.choose_spec)
  all_goals
    have hv := congrArg Fin.val h
    simp at hv
    omega

def slot (i : Fin r) : Slot (n+r) :=
  let j := (B.missing i).choose
  (j,B.label i (order j 0),B.label i (order j 1))

theorem input_label (i : Fin r) (k : Fin 2) :
    (inputs (B.slot i) k).2 = B.label i (inputs (B.slot i) k).1 := by
  fin_cases k <;> rfl

theorem separate (i l : Fin r) (h : i ≠ l) : Separate (B.slot i) (B.slot l) := by
  intro a b he
  apply h
  apply B.label_inj (inputs (B.slot i) a).1
  dsimp only
  rw [← B.input_label,he,B.input_label]

theorem covers {i : Fin r} {o : Occ n} (ho : o ∈ B.part i) :
    ∃ k, inputs (B.slot i) k = (o.1,Fin.castAdd r o.2) := by
  rcases classify (B.slot i) o.1 with H | ⟨k,hk⟩
  · exact ((B.missing i).choose_spec (Finset.mem_image.2 ⟨o,ho,H⟩)).elim
  refine ⟨k,Prod.ext hk ?_⟩
  rw [B.input_label,hk,B.label_eq ho]
end Blocks

def Matches (d c : Cameras F) (B : Blocks n r) (w : World F n) (v : World F r) :=
  ∀ i, ∀ o ∈ B.part i, observe (c o.1) (v i) = obs d w o

omit [Infinite F] in
theorem restrict_clear {w : World F (n+r)} {A : View → Finset (ImageLine F)}
    (h : Clear d w A) : Clear d (w ∘ Fin.castAdd r) A := by
  refine ⟨fun j => ⟨fun _ => (h.1 j).visible _,fun i l he => ?_⟩,fun j i => h.2 j _⟩
  exact Fin.ext (congrArg (fun i : Fin (n+r) => i.val) ((h.1 j).ordered_injective
    (a₁ := Fin.castAdd r i) (a₂ := Fin.castAdd r l) he))

theorem complete_blocks (hd : Distinct d) (hc : Distinct c)
    (hne : ¬ ∃ g : PGL(4,F), g • d = c) (A : View → Finset (ImageLine F)) (B : Blocks n r) :
    ∀ᶠ w in worlds F n, Clear d w A ∧ ∃ v, Clear c v A ∧ Matches d c B w v := by
  apply project_worlds (r := r)
  filter_upwards [pairs hd hc hne A B.slot B.separate] with w hw
  obtain ⟨h,v,hv,H⟩ := hw
  refine ⟨restrict_clear h,v,hv,fun i o ho => ?_⟩
  obtain ⟨k,hk⟩ := B.covers ho
  have he := match_input (H i) k
  rw [hk] at he
  exact he


section Assembly
variable {h : ℕ}
def join (a : World F h) (w : World F n) : World F (h+n) :=
  Fin.addCases (motive := fun _ => Line F) a w

def reserved (d : Cameras F) (a : World F h) (j : View) :=
  Finset.univ.image fun i => observe (d j) (a i)

omit [Infinite F] in
theorem valid_join {a : World F h} {w : World F n} (ha : ∀ j, Valid (d j) a)
    (hw : Clear d w (reserved d a)) (j : View) : Valid (d j) (join a w) := by
  have vis (i) : Visible (d j) (join a w i) := by
    induction i using Fin.addCases with
    | left i => simpa [join] using (ha j).visible i
    | right i => simpa [join] using (hw.1 j).visible i
  have sep (i l) : observe (d j) (a i) ≠ observe (d j) (w l) :=
    fun he => hw.2 j l (Finset.mem_image.2 ⟨i,Finset.mem_univ _,he⟩)
  refine ⟨vis,fun i l he => ?_⟩
  have E : observe (d j) (join a w i) = observe (d j) (join a w l) := by
    rw [observe_eq (vis i),observe_eq (vis l)]
    exact he
  clear he
  induction i using Fin.addCases <;> induction l using Fin.addCases <;> simp [join] at E
  · rename_i i l
    rw [observe_eq ((ha j).visible i),observe_eq ((ha j).visible l)] at E
    exact congrArg (Fin.castAdd n) ((ha j).ordered_injective E)
  · exact (sep _ _ E).elim
  · exact (sep _ _ E.symm).elim
  · rename_i i l
    rw [observe_eq ((hw.1 j).visible i),observe_eq ((hw.1 j).visible l)] at E
    exact congrArg (Fin.natAdd h) ((hw.1 j).ordered_injective E)

/-- Both worlds include all projections, even those deleted from the input.
The bijection of retained labels is taken to be the identity after reindexing. -/
theorem completion (hd : Distinct d) (hc : Distinct c)
    (hne : ¬ ∃ g : PGL(4,F), g • d = c)
    {a b : World F h} (ha : ∀ j, Valid (d j) a) (hb : ∀ j, Valid (c j) b)
    (he : ∀ j, (ha j).ordered = (hb j).ordered) (B : Blocks n r) :
    ∃ U : Set (World F n), IsOpen[(WA F n).topology] U ∧ U.Nonempty ∧
      ∀ w ∈ U, (∀ j, Valid (d j) (join a w)) ∧ ∃ v : World F r,
        (∀ j, Valid (c j) (join b v)) ∧ Matches d c B w v ∧
        (∀ j (i : Fin h), observe (d j) (join a w (Fin.castAdd n i)) =
          observe (c j) (join b v (Fin.castAdd r i))) ∧
        ∀ i, ∀ o ∈ B.part i, observe (c o.1) (join b v (Fin.natAdd h i)) =
          observe (d o.1) (join a w (Fin.natAdd h o.2)) := by
  have E (j i) : observe (d j) (a i) = observe (c j) (b i) := by
    rw [observe_eq ((ha j).visible i),observe_eq ((hb j).visible i)]
    exact congrFun (he j) i
  have eq : reserved d a = reserved c b := by
    funext j
    simp only [reserved,E]
  have H := complete_blocks hd hc hne (reserved d a) B
  change GenericOn (WA F n).topology _ Set.univ at H
  obtain ⟨U,ho,⟨w,_,hw⟩,hu⟩ := H
  refine ⟨U,ho,⟨w,hw⟩,fun t ht => ?_⟩
  obtain ⟨h1,v,h2,hm⟩ := hu (show t ∈ Set.univ ∩ U from ⟨trivial,ht⟩)
  rw [eq] at h2
  refine ⟨valid_join ha h1,v,valid_join hb h2,hm,?_,?_⟩
  · intro j i
    simpa [join] using E j i
  · intro i o h
    simpa [join,obs] using hm i o h
end Assembly

section Tracking
variable {O : Finset (Occ n)} {P : Finpartition O}

/-- Use the parts themselves as labels, up to any chosen enumeration. -/
def ofTracking (hP : IsTracking Prod.fst P) (ht : tracks P 3 = ∅)
    (e : Fin r ≃ ↥P.parts) : Blocks n r where
  part i := (e i).val
  nonempty i := P.nonempty_of_mem_parts (e i).property
  small i := by
    have hi := (e i).property
    have hn : (e i).val.card ≠ 3 := fun h => by
      have he := mem_tracks.2 ⟨hi,h⟩
      rw [ht] at he
      exact Finset.notMem_empty _ he
    rcases hP.card_mem hi with h|h|h <;> omega
  tracking i := hP _ (e i).property
  unique i l o hi hl := e.injective (Subtype.ext ((P.existsUnique_mem
    (P.le (e i).property hi)).unique ⟨(e i).property,hi⟩ ⟨(e l).property,hl⟩))

theorem ofTracking_once (hP : IsTracking Prod.fst P) (ht : tracks P 3 = ∅)
    (e : Fin r ≃ ↥P.parts) (o : Occ n) :
    o ∈ O ↔ ∃! i, o ∈ (ofTracking hP ht e).part i := by
  constructor
  · intro ho
    obtain ⟨A,⟨ha,hm⟩,_⟩ := P.existsUnique_mem ho
    obtain ⟨i,hi⟩ := e.surjective ⟨A,ha⟩
    have H : o ∈ (ofTracking hP ht e).part i := by
      change o ∈ (e i).val
      rw [hi]
      exact hm
    exact ⟨i,H,fun l hl => (ofTracking hP ht e).unique l i o hl H⟩
  · rintro ⟨i,hi,_⟩
    exact P.le (e i).property hi

/-- The common observations are indexed by true occurrences. Membership in the
visible pattern is separate from geometric visibility, which holds everywhere. -/
def Covered (O : Finset (Occ n)) := ∀ i, ∃ j, (j,i) ∈ O

def observations (d : Cameras F) (w : World F n) (O : Finset (Occ n)) (j : View) :=
  (O.filter fun o => o.1 = j).image (obs d w)

omit [Infinite F] in
theorem obs_inj {w : World F n} (hw : ∀ j, Valid (d j) w) (j : View) :
    Function.Injective (fun i => obs d w (j,i)) := by
  intro i l he
  change observe _ (w i) = observe _ (w l) at he
  rw [observe_eq ((hw j).visible i),observe_eq ((hw j).visible l)] at he
  exact (hw j).ordered_injective he

omit [Infinite F] in
theorem assignments {w : World F n} {v : World F n} {Q : Finset (Occ n)}
    (hw : ∀ j, Valid (d j) w) (hv : ∀ j, Valid (c j) v)
    (hQ : Covered Q) (he : observations d w O = observations c v Q) :
    ∃ f : Occ n → Fin n,
      (∀ o ∈ O, (o.1,f o) ∈ Q ∧ obs d w o = obs c v (o.1,f o)) ∧
      (∀ j l, (j,l) ∈ Q → ∃! o, o ∈ O ∧ o.1 = j ∧ f o = l) ∧
      (∀ l, ∃ o ∈ O, f o = l) ∧ IsTracking Prod.fst (groupBy O f) ∧
      (groupBy O f).parts.card = n := by
  have aux (o) (ho : o ∈ O) : ∃ l, (o.1,l) ∈ Q ∧ obs d w o = obs c v (o.1,l) := by
    have hm : obs d w o ∈ observations d w O o.1 :=
      Finset.mem_image.2 ⟨o,Finset.mem_filter.2 ⟨ho,rfl⟩,rfl⟩
    rw [he] at hm
    obtain ⟨⟨j,l⟩,h,e⟩ := Finset.mem_image.1 hm
    obtain ⟨hq,rfl⟩ := Finset.mem_filter.1 h
    exact ⟨l,hq,e.symm⟩
  let f := fun o => if h : o ∈ O then (aux o h).choose else o.2
  have hf (o) (ho : o ∈ O) : (o.1,f o) ∈ Q ∧ obs d w o = obs c v (o.1,f o) := by
    simpa [f,ho] using (aux o ho).choose_spec
  have inj : ∀ x ∈ O, ∀ y ∈ O, f x = f y → x.1 = y.1 → x = y := by
    rintro ⟨j,i⟩ hi ⟨k,l⟩ hl e rfl
    have h := (hf _ hi).2
    rw [e,← (hf _ hl).2] at h
    exact Prod.ext rfl (obs_inj hw j h)
  have H (j l) (hl : (j,l) ∈ Q) : ∃! o, o ∈ O ∧ o.1 = j ∧ f o = l := by
    have hm : obs c v (j,l) ∈ observations c v Q j :=
      Finset.mem_image.2 ⟨_,Finset.mem_filter.2 ⟨hl,rfl⟩,rfl⟩
    rw [← he] at hm
    obtain ⟨o,ho,e⟩ := Finset.mem_image.1 hm
    obtain ⟨h,hj⟩ := Finset.mem_filter.1 ho
    have eq := (hf o h).2.symm.trans e
    rw [hj] at eq
    have ef := obs_inj hv j eq
    exact ⟨o,⟨h,hj,ef⟩,fun o' ho' =>
      inj _ ho'.1 _ h (ho'.2.2.trans ef.symm) (ho'.2.1.trans hj.symm)⟩
  have sur (l) : ∃ o ∈ O, f o = l := by
    obtain ⟨j,hj⟩ := hQ l
    obtain ⟨o,⟨ho,_,e⟩,_⟩ := H _ _ hj
    exact ⟨_,ho,e⟩
  refine ⟨f,hf,H,sur,isTracking_groupBy inj,?_⟩
  rw [card_groupBy_parts,Finset.eq_univ_iff_forall.2 (show ∀ i, i ∈ O.image f from
    fun i => Finset.mem_image.2 (sur i)),Finset.card_univ,Fintype.card_fin]


theorem true_tracking (hO : Covered O) :
    IsTracking Prod.fst (groupBy O Prod.snd) ∧ (groupBy O Prod.snd).parts.card = n ∧
    ∀ i, ∃ o ∈ O, o.2 = i := by
  have H (i) : ∃ o ∈ O, o.2 = i := by
    obtain ⟨j,hj⟩ := hO i
    exact ⟨_,hj,rfl⟩
  refine ⟨isTracking_groupBy (fun _ _ _ _ h e => Prod.ext e h),?_,H⟩
  rw [card_groupBy_parts,Finset.eq_univ_iff_forall.2 (show ∀ i, i ∈ O.image Prod.snd from
    fun i => Finset.mem_image.2 (H i)),Finset.card_univ,Fintype.card_fin]

theorem split_true (hO : Covered O) {T : Finset (Finset (Occ n))}
    (ht : T ⊆ tracks (groupBy O Prod.snd) 3) (hk : excess O n ≤ T.card) :
    ∃ Q : Finpartition O, IsTracking Prod.fst Q ∧ tracks Q 3 = T ∧
      (tracks Q 2).card + (tracks Q 1).card + T.card = n := by
  obtain ⟨h,hc,_⟩ := true_tracking hO
  obtain ⟨Z,g,_,_,hq,hn,he,_⟩ := h.exists_resplit hc ht hk
  refine ⟨_,hq,he,?_⟩
  rw [hq.card_parts_eq,he] at hn
  omega

end Tracking

abbrev H (F : Type*) [Field F] := projAtlas (F := F) (V := Fin 3 → F) (d := 2) (LinearEquiv.refl F (V3 F))

omit [Infinite F] in
theorem PolyVec.open_mem {g : Data F m → V3 F} (hg : PolyVec g)
    {U : Set (ImageLine F)} (ho : IsOpen[(H F).topology] U) :
    IsOpen[(atlas F m).topology] {x | ∃ h : g x ≠ 0, Projectivization.mk F _ h ∈ U} := by
  refine (atlas F m).isOpen_iff.2 fun a => ?_
  obtain ⟨P,hp⟩ := hg a
  let D := {x : Idx m → F | eval x ∘ P ≠ 0}
  have reg := projAtlas_isRegular (D := D) (d := 2) (LinearEquiv.refl F _) P
    (fun z => z.property)
  convert reg.isOpen_preimage (vec_open P) ho using 1
  ext x
  constructor
  · rintro ⟨hx,hm⟩
    obtain ⟨u,hu⟩ := hp x
    have he : eval x ∘ P ≠ 0 := hu ▸ smul_ne_zero u.ne_zero hx
    refine ⟨⟨x,he⟩,?_,rfl⟩
    change Projectivization.mk F _ he ∈ U
    rwa [(Projectivization.mk_eq_mk_iff' F _ _ he hx).2 ⟨u,hu⟩]
  · rintro ⟨x,hm,rfl⟩
    obtain ⟨u,hu⟩ := hp x.val
    have hx : g (chart a x.val) ≠ 0 := fun h => x.property (by rw [← hu,h,smul_zero])
    refine ⟨hx,?_⟩
    rw [← (Projectivization.mk_eq_mk_iff' F _ _ x.property hx).2 ⟨u,hu⟩]
    exact hm

omit [Infinite F] in
theorem open_coord (i : Fin m) {U : Set (ImageLine F)} (ho : IsOpen[(H F).topology] U) :
    IsOpen[(atlas F m).topology] {x | x i 0 ∈ U} := by
  convert (PolyVec.coord i).open_mem ho using 1
  ext x
  exact ⟨fun hx => ⟨(x i 0).rep_ne_zero,by rwa [(x i 0).mk_rep]⟩,
    fun ⟨_,hm⟩ => by rw [(x i 0).mk_rep] at hm; exact hm⟩

theorem prediction_dominant (hd : Distinct d) (hc : Distinct c) (s : Slot n)
    {U : Set (ImageLine F)} (ho : IsOpen[(H F).topology] U) (hn : U.Nonempty) :
    ∀ᶠ w in worlds F n, ∃ L, Realizes d c s w L ∧ observe (c s.1) L ∈ U := by
  let k := rot c s.1
  have hk := rotated hc s.1
  let N := normal k
  have hn' : {x : Data F 2 | x 0 0 ∈ U}.Nonempty := by
    obtain ⟨u,hu⟩ := hn
    exact ⟨fun _ _ => u,hu⟩
  let := (atlas F 2).topology
  let := (atlas F 3).topology
  obtain ⟨x,_,hx,hu⟩ := (isIrreducible_orderedData (F := F) 1 (Fin 2)).isPreirreducible
    _ _ (good_open (p := k 2) (b := k 0) (c := k 1)) (open_coord 0 ho)
    (by simpa using (good_nonempty (p := k 2) (b := k 0) (c := k 1)
      (hk.ne (by decide)) (hk.ne (by decide)))) (by simpa using hn')
  obtain ⟨v,L,hL⟩ := good_lift hx
  have hr : (actual (k 0) (k 1) (k 2) ∩ {y | y 2 0 ∈ U}).Nonempty := by
    refine ⟨fun j _ => ![x 1 0,v,x 0 0] j,⟨L,fun j => ?_⟩,hu⟩
    fin_cases j
    · exact hL 1
    · exact hL 2
    · exact hL 0
  obtain ⟨y,hy,ht,hm⟩ := (irreducible_actual (hr.mono Set.inter_subset_left)).isPreirreducible
    _ _ (N.open_nonzero 0 1) (open_coord 2 ho)
    (N.actual_nonzero (hk.ne (by decide)) (hk.ne (by decide)) (hk.ne (by decide))) hr
  have hg := (PolyVec.pred (m := 2) N 0 1).open_mem ho
  have hv : Projectivization.mk F _ ht ∈ U := by
    exact (congrArg (· ∈ U) (N.value_image hy ht)).mpr hm
  filter_upwards [pair_lift hd hc s,free_sample hd (sparse_inputs s) hg
    ⟨Normal.pair y,ht,hv⟩] with w hw hs
  obtain ⟨M,hM⟩ := hw.2
  refine ⟨M,hM,?_⟩
  rw [← prediction hM hw.1]
  exact hs.2.choose_spec

/-- The same pair is in an inverse chart and in the domain of the Cramer lift. -/
theorem inverse_domain (hd : Distinct d) (hc : Distinct c) (s : Slot n) :
    ∃ a : Pivot 3, ∀ᶠ w in worlds F n,
      let k := rot c s.1
      let x := sample d (inputs s) w
      x ∈ chart (Normal.base a) '' (normal k).dom a ∧
      x ∈ PairGood (k 0) (k 1) (k 2) ∧
      ∃ (p : Equiv.Perm (Fin 4)) (y : Fin 2 × Fin 2 → F),
        Realizes d c s w (lineChart p y) ∧
        let u := dualCam (k 0) (x 0 0).rep
        let v := dualCam (k 1) (x 1 0).rep
        u (p 2) * v (p 3) - u (p 3) * v (p 2) ≠ 0 := by
  let k := rot c s.1
  have hk := rotated hc s.1
  obtain ⟨a,ha,ho,_⟩ := (anyPair c hc (order s.1)).2
  have hg := good_nonempty (p := k 0) (b := k 1) (c := k 2)
    (hk.ne (by decide)) (hk.ne (by decide))
  refine ⟨a,?_⟩
  filter_upwards [free_sample hd (sparse_inputs s) good_open hg,
    free_sample hd (sparse_inputs s) ((atlas F 2).isOpen_chart_image (Normal.base a) ho)
      (ha.image _)] with w hw hw'
  obtain ⟨p,y,h2,⟨h0,h1,e0,e1⟩,hn,_⟩ := lift_cramer hw.2
  refine ⟨hw'.2,hw.2,p,y,⟨?_,(observe_eq h0).trans e0,(observe_eq h1).trans e1⟩,hn⟩
  intro j
  obtain ⟨i,rfl⟩ := (order s.1).surjective j
  fin_cases i
  · exact h0
  · exact h1
  · exact h2


section Patterns
variable {h : ℕ} {O : Finset (Occ n)} {P : Finpartition O}

/-- Delete precisely the views which the block did not request. -/
def Blocks.pattern (B : Blocks n r) : Finset (Occ r) :=
  Finset.univ.filter fun o => ∃ l, (o.1,l) ∈ B.part o.2

omit [Infinite F] in
theorem Blocks.covered (B : Blocks n r) : Covered B.pattern := by
  intro i
  obtain ⟨⟨j,l⟩,hl⟩ := B.nonempty i
  exact ⟨j,Finset.mem_filter.2 ⟨Finset.mem_univ _,l,hl⟩⟩

omit [Infinite F] in
theorem observations_iff {w : World F n} {j : View} {z : ImageLine F} :
    z ∈ observations d w O j ↔ ∃ l, (j,l) ∈ O ∧ obs d w (j,l) = z := by
  constructor
  · intro hz
    obtain ⟨⟨k,l⟩,hk,he⟩ := Finset.mem_image.1 hz
    obtain ⟨hl,rfl⟩ := Finset.mem_filter.1 hk
    exact ⟨l,hl,he⟩
  · rintro ⟨l,hl,he⟩
    exact Finset.mem_image.2 ⟨_,Finset.mem_filter.2 ⟨hl,rfl⟩,he⟩

omit [Infinite F] in
theorem observations_eq {w : World F n} {v : World F r} (hP : IsTracking Prod.fst P)
    (ht : tracks P 3 = ∅) (e : Fin r ≃ ↥P.parts) (hm : Matches d c (ofTracking hP ht e) w v) :
    observations d w O = observations c v (ofTracking hP ht e).pattern := by
  funext j
  ext z
  rw [observations_iff,observations_iff]
  constructor
  · rintro ⟨l,hl,he⟩
    obtain ⟨i,hi,_⟩ := (ofTracking_once hP ht e _).1 hl
    exact ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,l,hi⟩,(hm i _ hi).trans he⟩
  · rintro ⟨i,hi,he⟩
    obtain ⟨l,hl⟩ := (Finset.mem_filter.1 hi).2
    exact ⟨l,P.le (e i).property hl,(hm i _ hl).symm.trans he⟩

def withRetained (h : ℕ) (O : Finset (Occ n)) : Finset (Occ (h+n)) :=
  Finset.univ.filter fun o => Fin.addCases (motive := fun _ => Prop)
    (fun _ => True) (fun l => (o.1,l) ∈ O) o.2

omit [Infinite F] in
theorem withRetained_covered (hO : Covered O) : Covered (withRetained h O) := by
  intro i
  induction i using Fin.addCases with
  | left i => exact ⟨0,by simp [withRetained]⟩
  | right i =>
    obtain ⟨j,hj⟩ := hO i
    exact ⟨j,by simpa [withRetained] using hj⟩

omit [Infinite F] in
theorem observations_join (a : World F h) (w : World F n) (j : View) :
    observations d (join a w) (withRetained h O) j =
      reserved d a j ∪ observations d w O j := by
  ext z
  rw [observations_iff,Finset.mem_union,observations_iff]
  constructor
  · rintro ⟨i,hi,he⟩
    induction i using Fin.addCases with
    | left i => exact .inl (Finset.mem_image.2 ⟨i,Finset.mem_univ _,by simpa [obs,join] using he⟩)
    | right i => exact .inr ⟨i,by simpa [withRetained] using hi,by simpa [obs,join] using he⟩
  · rintro (hz | ⟨i,hi,he⟩)
    · obtain ⟨i,_,he⟩ := Finset.mem_image.1 hz
      exact ⟨Fin.castAdd n i,by simp [withRetained],by simpa [obs,join] using he⟩
    · exact ⟨Fin.natAdd h i,by simpa [withRetained] using hi,by simpa [obs,join] using he⟩


theorem completion_tracking (hd : Distinct d) (hc : Distinct c)
    (hne : ¬ ∃ g : PGL(4,F), g • d = c)
    {a b : World F h} (ha : ∀ j, Valid (d j) a) (hb : ∀ j, Valid (c j) b)
    (he : ∀ j, (ha j).ordered = (hb j).ordered)
    (hO : Covered O) (hP : IsTracking Prod.fst P) (ht : tracks P 3 = ∅)
    (e : Fin r ≃ ↥P.parts) :
    let B := ofTracking hP ht e
    Covered (withRetained h O) ∧ Covered (withRetained h B.pattern) ∧
    ∃ U : Set (World F n), IsOpen[(WA F n).topology] U ∧ U.Nonempty ∧
      ∀ w ∈ U, (∀ j, Valid (d j) (join a w)) ∧ ∃ v : World F r,
        (∀ j, Valid (c j) (join b v)) ∧ Matches d c B w v ∧
        observations d (join a w) (withRetained h O) =
          observations c (join b v) (withRetained h B.pattern) := by
  intro B
  obtain ⟨U,ho,hn,H⟩ := completion hd hc hne ha hb he B
  refine ⟨withRetained_covered hO,withRetained_covered B.covered,U,ho,hn,fun w hw => ?_⟩
  obtain ⟨hw',v,hv,hm,hr,_⟩ := H w hw
  refine ⟨hw',v,hv,hm,?_⟩
  funext j
  rw [observations_join,observations_join,observations_eq hP ht e hm]
  have eq (i) : observe (d j) (a i) = observe (c j) (b i) := by
    simpa [join] using hr j i
  simp only [reserved,eq,B]

end Patterns
end Unlabeled.PairCompletion
