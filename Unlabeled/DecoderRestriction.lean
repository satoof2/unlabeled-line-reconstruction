module

public import Unlabeled.Bundle
public import Unlabeled.DecoderLift
public import Unlabeled.Real

/-! Simultaneous genericity of true three-view restrictions in §9.5. -/
@[expose] public noncomputable section
namespace Unlabeled.DecoderRestriction
open Bundle Transfer DecoderLift MvPolynomial Topology TopologicalSpace
open scoped Matrix Classical

variable {F : Type*} [Field F] {n m : ℕ}

abbrev Src (F : Type*) [Field F] (n m : ℕ) := Source F n (Fin m)
abbrev atlas (F : Type*) [Field F] (n m : ℕ) := sourceAtlas F n (Fin m)
abbrev Three (m : ℕ) := Fin 3 ↪ Fin m

def project (e : Fin 9 ↪ Fin n) (j : Three m) (p : Src F n m) : Src F 9 3 :=
  (p.1 ∘ e,p.2 ∘ j)

theorem project_scene (e : Fin 9 ↪ Fin n) (j : Three m) (s : Scene F n (Fin m)) :
    project e j s.toSource = ((s.restrict j).select e).toSource := rfl

theorem project_surjective (e : Fin 9 ↪ Fin n) (j : Three m) :
    Function.Surjective (project (F := F) e j) := by
  intro p
  exact ⟨(Function.extend e p.1 (fun _ => p.1 0),Function.extend j p.2 (fun _ => p.2 0)),
    Prod.ext (funext fun i => e.injective.extend_apply p.1 (fun _ => p.1 0) i)
      (funext fun l => j.injective.extend_apply p.2 (fun _ => p.2 0) l)⟩

def coords (e : Fin 9 ↪ Fin n) (j : Three m) : SourceVar 9 (Fin 3) → SourceVar n (Fin m) :=
  Sum.map (fun i => (e i.1,i.2)) (fun l => (j l.1,l.2))

def pivot (e : Fin 9 ↪ Fin n) (j : Three m) (a : SourcePivot n (Fin m)) :
    SourcePivot 9 (Fin 3) := (a.1 ∘ e,a.2 ∘ j)

theorem project_chart (e : Fin 9 ↪ Fin n) (j : Three m) (a : SourcePivot n (Fin m))
    (x : SourceVar n (Fin m) → F) :
    project e j ((atlas F n m).chart a x) = (atlas F 9 3).chart (pivot e j a)
      (x ∘ coords e j) := rfl

theorem continuous_project (e : Fin 9 ↪ Fin n) (j : Three m) :
    @Continuous _ _ (atlas F n m).topology (atlas F 9 3).topology (project e j) := by
  let := (atlas F n m).topology
  let := (atlas F 9 3).topology
  refine continuous_def.mpr fun U hu => (atlas F n m).isOpen_iff.mpr fun a => ?_
  let φ : SourceVar 9 (Fin 3) → MvPolynomial (SourceVar n (Fin m)) F := X ∘ coords e j
  convert isOpen_ratPoint_preimage 1 φ ((atlas F 9 3).isOpen_iff.mp hu (pivot e j a)) using 1
  ext x
  have h : ratPoint 1 φ x = x ∘ coords e j := by funext i; simp [ratPoint,φ]
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,h,map_one,ne_eq,one_ne_zero,
    not_false_eq_true,true_and,project_chart]

variable [Infinite F]

theorem dense_project (e : Fin 9 ↪ Fin n) (j : Three m) {U : Set (Src F 9 3)}
    (ho : IsOpen[(atlas F 9 3).topology] U) (hu : U.Nonempty) :
    IsOpen[(atlas F n m).topology] (validSet F n (Fin m) ∩ project e j ⁻¹' U) ∧
    @Dense _ (atlas F n m).topology (validSet F n (Fin m) ∩ project e j ⁻¹' U) := by
  let := (atlas F n m).topology
  let := (atlas F 9 3).topology
  have h := ho.preimage (continuous_project e j)
  obtain ⟨y,hy⟩ := hu
  obtain ⟨x,rfl⟩ := project_surjective e j y
  obtain ⟨p,hp,hv⟩ := dense_validSet.inter_open_nonempty _ h ⟨x,hy⟩
  exact ⟨isOpen_validSet.inter h,dense_of_isOpen_source (isOpen_validSet.inter h) ⟨p,hv,hp⟩⟩

theorem generic_project (e : Fin 9 ↪ Fin n) (j : Three m) {U : Set (Src F 9 3)}
    (hu : GenericOn (atlas F 9 3).topology U (validSet F 9 (Fin 3))) :
    GenericOn (atlas F n m).topology (project e j ⁻¹' U) (validSet F n (Fin m)) := by
  let := (atlas F n m).topology
  let := (atlas F 9 3).topology
  obtain ⟨O,ho,hn,hs⟩ := hu
  obtain ⟨hop,hd⟩ := dense_project e j (isOpen_validSet.inter ho) hn
  have : Nonempty (Src F n m) := (validSet_nonempty (F := F) (n := n) (ι := Fin m)).to_type
  obtain ⟨p,hv,hp⟩ := hd.nonempty
  exact ⟨_,hop,⟨p,hv,hv,hp⟩,fun _ hx => hs hx.2.2⟩

def Regular (s : Nine F) :=
  (∀ j k, j ≠ k → (s.camera j).center ≠ (s.camera k).center) ∧
  ∀ N, Ordinary s N

def RegularSource (F : Type*) [Field F] :=
  {p : Src F 9 3 | ∀ s : Nine F, s.toSource = p → Regular s}

omit [Infinite F] in
theorem regular_of_tests {s : Nine F} (h : ∀ t, ordinaryTest t s) : Regular s := by
  have hd : ∀ j k, j ≠ k → (s.camera j).center ≠ (s.camera k).center := by
    intro j k hj he
    have hc : Clear (s.camera j) (s.camera k) (s.ordered j 0) := h (⟨(j,k),hj⟩,0)
    exact hc.not_le (he ▸ center_le_backproj _ _)
  refine ⟨hd,fun N => ⟨hd,h,fun i => ?_⟩⟩
  have h02 : Clear (s.camera 0) (s.camera 2) (s.ordered 0 i) := h (⟨(0,2),by decide⟩,i)
  have h12 : Clear (s.camera 1) (s.camera 2) (s.ordered 1 i) := h (⟨(1,2),by decide⟩,i)
  have h01 : Clear (s.camera 0) (s.camera 1) (s.ordered 0 i) := h (⟨(0,1),by decide⟩,i)
  have hr := h12.row_ne N.second N.third
  have hv := h01.value_ne N hr
  exact ⟨h02.row_ne N.first N.third,hr,hv,N.value_image (track_actual s i) hv⟩

/-- The source tests also cover the case where dominance is not yet available. -/
theorem generic_regular :
    GenericOn (atlas F 9 3).topology (RegularSource F) (validSet F 9 (Fin 3)) := by
  by_cases hd : orderedVariety F 9 (Fin 3) = Set.univ
  · have h := generic_ordinary (F := F)
    rw [← hd] at h
    refine h.preimage_ordered.mono ?_
    rintro _ ⟨_,s,hs,rfl⟩ t ht
    obtain rfl := Scene.toSource_injective ht
    exact ⟨(hs t rfl (normalizeTriple _ _ _)).1,hs t rfl⟩
  · refine (GenericOn.iInter isIrreducible_validSet (generic_ordinaryTest (F := F))).mono ?_
    rintro _ ⟨_,h⟩ s rfl
    apply regular_of_tests
    intro t
    obtain ⟨a,ha,he⟩ := Set.mem_iInter.mp h t
    obtain rfl := Scene.toSource_injective he
    exact ha

omit [Infinite F] in
theorem independent_of_clear {c : DecoderLift.Triple F} {x : DecoderLift.Track F}
    (h : Clear (c 0) (c 1) (x 0)) (g : Clear (c 1) (c 0) (x 1)) :
    Independent c x := by
  change LinearIndependent F ![plane (c 0) (x 0),plane (c 1) (x 1)]
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have he (v : Fin 4 → F) :
      a * (plane (c 0) (x 0) ⬝ᵥ v) + b * (plane (c 1) (x 1) ⬝ᵥ v) = 0 := by
    have hh := congrArg (fun u => u ⬝ᵥ v) hab
    simpa only [add_dotProduct,smul_dotProduct,smul_eq_mul,zero_dotProduct] using hh
  constructor
  · by_contra ha
    apply h.not_le
    intro v hv
    have hz : plane (c 1) (x 1) ⬝ᵥ v = 0 := center_le_backproj _ _ hv
    exact (mul_eq_zero.mp (by simpa [hz] using he v :
      a * (plane (c 0) (x 0) ⬝ᵥ v) = 0)).resolve_left ha
  · by_contra hb
    apply g.not_le
    intro v hv
    have hz : plane (c 0) (x 0) ⬝ᵥ v = 0 := center_le_backproj _ _ hv
    exact (mul_eq_zero.mp (by simpa [hz] using he v :
      b * (plane (c 1) (x 1) ⬝ᵥ v) = 0)).resolve_left hb

def Skew (s : Scene F n (Fin 3)) (i : Fin n) :=
  Disjoint (s.world i).space ((s.camera 0).center ⊔ (s.camera 1).center) ∧
  backproj (s.camera 0) (s.ordered 0 i) ≠ backproj (s.camera 1) (s.ordered 1 i)

omit [Infinite F] in
theorem regular_line {s : Nine F} (h : Regular s) (i : Fin 9) :
    Skew s i ∧ Independent s.camera (fun l => s.ordered l i) := by
  have hr := h.2 (normalizeTriple _ _ _)
  have hv := hr.avoid (j := 0) (k := 1) (by decide) i
  refine ⟨⟨hv.2,hv.1⟩,independent_of_clear ?_ ?_⟩
  · exact hr.2.1 (⟨(0,1),by decide⟩,i)
  · exact hr.2.1 (⟨(1,0),by decide⟩,i)

omit [Infinite F] in
theorem extra_line (hn : 9 ≤ n) {s : Scene F n (Fin 3)}
    (h : ∀ e : Fin 9 ↪ Fin n, Regular (s.select e)) (i : Fin n) :
    Skew s i ∧ Independent s.camera (fun l => s.ordered l i) := by
  let a := Fin.castLEEmb hn
  let e := a.trans (Equiv.swap (a 0) i).toEmbedding
  have he : e 0 = i := by simp [e]
  rw [← he]
  exact regular_line (h e) 0

def Good (hn : 9 ≤ n) (U : Set (Src F 9 3)) (p : Src F n m) :=
  ∀ j : Three m, project (Fin.castLEEmb hn) j p ∈ U ∧
    ∀ s : Scene F n (Fin m), s.toSource = p →
      Regular ((s.restrict j).select (Fin.castLEEmb hn)) ∧
      (∀ i : Fin n, 9 ≤ i.val → Skew (s.restrict j) i) ∧
      IndependentTail (s.restrict j).camera (s.restrict j).ordered

theorem simultaneous (hn : 9 ≤ n) (m : ℕ) {U : Set (Src F 9 3)}
    (hu : GenericOn (atlas F 9 3).topology U (validSet F 9 (Fin 3))) :
    GenericOn (atlas F n m).topology {p | Good hn U p} (validSet F n (Fin m)) := by
  have h := GenericOn.iInter isIrreducible_validSet fun j : Three m =>
    GenericOn.iInter isIrreducible_validSet fun e : Fin 9 ↪ Fin n =>
      generic_project e j (hu.inter isIrreducible_validSet generic_regular)
  refine h.mono ?_
  intro p hp j
  have hj := Set.mem_iInter.mp (Set.mem_iInter.mp hp.2 j)
  refine ⟨(hj (Fin.castLEEmb hn)).1,?_⟩
  rintro s rfl
  have hr (e : Fin 9 ↪ Fin n) : Regular ((s.restrict j).select e) :=
    (hj e).2 _ rfl
  exact ⟨hr _,fun i _ => (extra_line hn hr i).1,fun i _ => (extra_line hn hr i).2⟩

section Real
open OpenBox Zariski

/-- Real and complex generators described by the same normalized coordinates. -/
def Complexifies (p : Src ℝ n m) (q : Src ℂ n m) :=
  ∃ a x, (atlas ℝ n m).chart a x = p ∧ (atlas ℂ n m).chart a (ofRealPi x) = q

theorem Complexifies.projected {p : Src ℝ n m} {q : Src ℂ n m}
    (h : Complexifies p q) (e : Fin 9 ↪ Fin n) (j : Three m) :
    Complexifies (project e j p) (project e j q) := by
  obtain ⟨a,x,rfl,rfl⟩ := h
  exact ⟨pivot e j a,x ∘ coords e j,rfl,rfl⟩

private theorem real_parts {σ : Type} (P : MvPolynomial σ ℂ) :
    ∃ A B : MvPolynomial σ ℝ, ∀ x : σ → ℝ,
      eval x A = (eval (ofRealPi x) P).re ∧ eval x B = (eval (ofRealPi x) P).im := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨C a.re,C a.im,by simp⟩
  | add p q hp hq =>
    obtain ⟨A,B,h⟩ := hp
    obtain ⟨D,E,g⟩ := hq
    exact ⟨A+D,B+E,fun x => by simp [(h x).1,(h x).2,(g x).1,(g x).2]⟩
  | mul_X p i hp =>
    obtain ⟨A,B,h⟩ := hp
    exact ⟨A*X i,B*X i,fun x => by simp [(h x).1,(h x).2,ofRealPi]⟩

private theorem real_open {σ : Type} (P : MvPolynomial σ ℂ) :
    IsOpen[zariski ℝ σ] {x : σ → ℝ | eval (ofRealPi x) P ≠ 0} := by
  obtain ⟨A,B,h⟩ := real_parts P
  let := zariski ℝ σ
  convert (isOpen_ne_zero A).union (isOpen_ne_zero B) using 1
  ext x
  simp only [Set.mem_ofPred_eq,Set.mem_union,(h x).1,(h x).2]
  rw [← not_and_or, ne_eq, Complex.ext_iff]
  simp

/-- Pull back a complex generic condition together with complex validity.
The real open is chosen before any of the triples are inspected. -/
theorem real_pullback {U : Set (Src ℂ n m)}
    (h : GenericOn (atlas ℂ n m).topology U (validSet ℂ n (Fin m))) :
    GenericOn (atlas ℝ n m).topology
      {p | ∃ q, Complexifies p q ∧ q ∈ validSet ℂ n (Fin m) ∧ q ∈ U}
      (validSet ℝ n (Fin m)) := by
  obtain ⟨O,ho,⟨p,hv,hp⟩,hs⟩ := h
  obtain ⟨a,z,rfl⟩ := (atlas ℂ n m).cover p
  let := (atlas ℂ n m).topology
  let := (atlas ℝ n m).topology
  obtain ⟨S,hS⟩ := isOpen_zariski_iff.mp
    ((atlas ℂ n m).isOpen_iff.mp (isOpen_validSet.inter ho) a)
  have hz : z ∈ (atlas ℂ n m).chart a ⁻¹' (validSet ℂ n (Fin m) ∩ O) := ⟨hv,hp⟩
  rw [hS] at hz
  obtain ⟨P,hP,hnz⟩ := hz
  have hne : P ≠ 0 := fun e => hnz (by rw [e,map_zero])
  obtain ⟨x,_,hx⟩ := exists_eval_ofRealPi_ne_zero_of_open isOpen_univ Set.univ_nonempty hne
  have hu := (atlas ℝ n m).isOpen_chart_image a (real_open P)
  obtain ⟨y,hy,hyv⟩ := dense_validSet.inter_open_nonempty _ hu ⟨_,x,hx,rfl⟩
  refine ⟨_,hu,⟨y,hyv,hy⟩,?_⟩
  rintro _ ⟨_,u,he,rfl⟩
  have hc : ofRealPi u ∈ (atlas ℂ n m).chart a ⁻¹' (validSet ℂ n (Fin m) ∩ O) := by
    rw [hS]
    exact ⟨P,hP,he⟩
  exact ⟨_,⟨a,u,rfl,rfl⟩,hc.1,hs hc⟩

/-- The parent may impose different nine-line conditions over the two fields.
One complex generator works for every ordered triple. -/
theorem simultaneous_real (hn : 9 ≤ n) (m : ℕ) {U : Set (Src ℝ 9 3)} {V : Set (Src ℂ 9 3)}
    (hu : GenericOn (atlas ℝ 9 3).topology U (validSet ℝ 9 (Fin 3)))
    (hv : GenericOn (atlas ℂ 9 3).topology V (validSet ℂ 9 (Fin 3))) :
    GenericOn (atlas ℝ n m).topology
      {p | Good hn U p ∧ ∃ t : Scene ℂ n (Fin m),
        Complexifies p t.toSource ∧ Good hn V t.toSource}
      (validSet ℝ n (Fin m)) := by
  refine ((simultaneous hn m hu).inter isIrreducible_validSet
    (real_pullback (simultaneous hn m hv))).mono ?_
  rintro p ⟨_,hp,q,he,⟨t,rfl⟩,ht⟩
  exact ⟨hp,t,he,ht⟩

end Real
end Unlabeled.DecoderRestriction
