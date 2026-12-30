module
public import Unlabeled.LastLine
public import Unlabeled.BoundaryPair
import Mathlib.Tactic

/-! Theorem 14. The generic source is chosen before the received occurrences,
the two assignments and all competing clean scenes. -/
@[expose] public noncomputable section
namespace Unlabeled.LineErrors
open Topology MvPolynomial DecoderRestriction CappedErrors LastLine Zariski
open scoped Classical MatrixGroups

variable {F : Type} [Field F] {n m b c : ℕ}

abbrev Word (F : Type) [Field F] (n m : ℕ) := OrderedData F n (Fin m)
abbrev Rule (F : Type) [Field F] (n m : ℕ) := Word F n m → WorldClass F n

def Unique (s : ViewScene F n m) (b c : ℕ) :=
  ∀ R : Word F n m, SceneCappedExplanation s R b c →
    ∀ t : ViewScene F n m, SceneCappedExplanation t R b c →
      t.world.toClass = s.world.toClass

def Sources (F : Type) [Field F] (n m b c : ℕ) :=
  {x | ∀ s : ViewScene F n m, s.toSource = x → Unique s b c}

def Invariant (D : Rule F n m) :=
  ∀ (q : Fin m → LinePerm n) (R : Word F n m), D (Occurrences.renumber q R) = D R

def Correct (b c : ℕ) (D : Rule F n m) :=
  {x | ∀ s : ViewScene F n m, s.toSource = x → ∀ R : Word F n m,
    SceneCappedExplanation s R b c → D R = s.world.toClass}

def Recoverable (F : Type) [Field F] (n m b c : ℕ) :=
  ∃ D : Rule F n m, Invariant D ∧ Prefix.Prescribed (Correct b c D)

def candidates (b c : ℕ) (R : Word F n m) :=
  {W : WorldClass F n | ∃ s : ViewScene F n m, s.world.toClass = W ∧
    Nonempty (SceneCappedExplanation s R b c)}

theorem renumber (b c : ℕ) (q : Fin m → LinePerm n) (R : Word F n m) :
    candidates b c (Occurrences.renumber q R) = candidates b c R := by
  ext W
  constructor
  · rintro ⟨s,h,⟨A⟩⟩
    have eq : Occurrences.renumber (fun j => (q j).symm) (Occurrences.renumber q R) = R := by
      funext j i
      simp [Occurrences.renumber]
    exact ⟨s,h,⟨by rw [← eq]; exact A.reindex (fun j => (q j).symm)⟩⟩
  · rintro ⟨s,h,⟨A⟩⟩
    exact ⟨s,h,⟨A.reindex q⟩⟩

section Infinite
variable [Infinite F]

def pick (S : Set (WorldClass F n)) : WorldClass F n :=
  if h : S.Nonempty then h.choose else
    (Classical.choose (show ∃ s : ViewScene F n 1, True from by
      obtain ⟨_,s,_⟩ := validSet_nonempty (F := F) (n := n) (ι := Fin 1)
      exact ⟨s,trivial⟩)).world.toClass

def decode (b c : ℕ) : Rule F n m := fun R => pick (candidates b c R)

theorem invariant (b c : ℕ) : Invariant (decode (F := F) (n := n) (m := m) b c) :=
  fun q R => congrArg pick (renumber b c q R)

theorem recover (h : Prefix.Prescribed (Sources F n m b c)) : Recoverable F n m b c := by
  refine ⟨decode b c,invariant b c,h.mono ?_⟩
  rintro _ ⟨_,hs⟩ s rfl R A
  have ne : (candidates b c R).Nonempty := ⟨_,s,rfl,⟨A⟩⟩
  unfold decode pick
  rw [dite_eq_left ne]
  obtain ⟨t,ht,⟨B⟩⟩ := ne.choose_spec
  exact ht.symm.trans (hs s rfl R A t B)

-- At zero views there is no index to duplicate in Complete.generic_cut.
-- The projection of the ambient source is still surjective.
private theorem empty_cut (d : Fin 0 ↪ Fin m) {U : Set (Src F n 0)}
    (h : Prefix.Prescribed U) : Prefix.Prescribed ((Complete.cut d : Src F n m → _) ⁻¹' U) := by
  let := (atlas F n m).topology
  let := (atlas F n 0).topology
  have cont : Continuous (Complete.cut d : Src F n m → Src F n 0) := by
    refine continuous_def.mpr fun W ho => (atlas F n m).isOpen_iff.mpr fun a => ?_
    let b : SourcePivot n (Fin 0) := (a.1,a.2 ∘ d)
    let f : SourceVar n (Fin 0) → SourceVar n (Fin m) :=
      Sum.elim Sum.inl (fun i => .inr (d i.1,i.2))
    let φ : SourceVar n (Fin 0) → MvPolynomial (SourceVar n (Fin m)) F := fun i => X (f i)
    obtain ⟨S,hS⟩ := isOpen_zariski_iff.mp ((atlas F n 0).isOpen_iff.mp ho b)
    have hh : IsOpen[zariski F (SourceVar n (Fin m))]
        (polyMap φ ⁻¹' ((atlas F n 0).chart b ⁻¹' W)) := by
      rw [hS]
      refine isOpen_zariski_iff.mpr ⟨(aeval φ) '' S,?_⟩
      ext x
      simp only [Set.mem_preimage,Set.mem_ofPred_eq,Set.exists_mem_image,← Zariski.eval_polyMap]
    have eq : polyMap φ = fun x => x ∘ f := by
      funext x i
      simp [polyMap,φ]
    rw [eq] at hh
    exact hh
  obtain ⟨O,ho,⟨x,_,hx⟩,sub⟩ := h
  obtain ⟨p,_⟩ := validSet_nonempty (F := F) (n := n) (ι := Fin m)
  have he : Complete.cut d (x.1,p.2) = x := Prod.ext rfl (funext fun i => Fin.elim0 i)
  obtain ⟨u,hu,hv⟩ := dense_validSet.inter_open_nonempty _ (ho.preimage cont)
    ⟨(x.1,p.2),he.symm ▸ hx⟩
  refine ⟨_,ho.preimage cont,⟨u,hv,hu⟩,?_⟩
  rintro _ ⟨⟨s,rfl⟩,hs⟩
  exact sub ⟨⟨s.restrict d,rfl⟩,hs⟩

theorem lower (h : BoundaryPair.Collisions F n (m0 n b) b 1)
    (hm : m ≤ m0 n b) (hc : 1 ≤ c) : BoundaryPair.Collisions F n m b c := by
  have h1 : BoundaryPair.Collisions F n m b 1 := by
    cases m with
    | succ k => exact BoundaryPair.shorten h (Fin.castLEEmb hm) 0
    | zero =>
      intro U V hu hv
      let d := Fin.castLEEmb hm
      obtain ⟨s,t,R,hs,ht,ne,⟨A⟩,⟨B⟩⟩ := h (empty_cut d hu) (empty_cut d hv)
      exact ⟨s.restrict d,t.restrict d,R ∘ d,hs,ht,ne,
        ⟨A.restrict d d.injective⟩,⟨B.restrict d d.injective⟩⟩
  intro U V hu hv
  obtain ⟨s,t,R,hs,ht,ne,⟨A⟩,⟨B⟩⟩ := h1 hu hv
  exact ⟨s,t,R,hs,ht,ne,⟨A.weakenCap hc⟩,⟨B.weakenCap hc⟩⟩
end Infinite

theorem impossible (h : BoundaryPair.Collisions F n m b c) (D : Rule F n m) :
    ¬ Prefix.Prescribed (Correct b c D) := by
  intro hd
  obtain ⟨s,t,R,hs,ht,ne,⟨A⟩,⟨B⟩⟩ := h hd hd
  exact ne ((hs s rfl R A).symm.trans (ht t rfl R B))

def Classified (F : Type) [Field F] (n m b : ℕ) :=
  {z | ∀ s : ViewScene F n m, s.toSource = z → Classification s b}

theorem upper (h : Prefix.Prescribed (Classified F n m b)) (hm : m0 n b < m)
    (hc : c ≤ n) : Prefix.Prescribed (Sources F n m b c) := by
  apply h.mono
  rintro _ ⟨_,hs⟩ s rfl R A t B
  exact LastLine.unique (hs s rfl) hm (A.weakenCap hc) (B.weakenCap hc)

def Boundary (s : ViewScene F n m) (b c : ℕ) :=
  ∀ R : Word F n m, SceneCappedExplanation s R b c →
    (∃ W, ∀ u : ViewScene F n m, SceneCappedExplanation u R b c →
      u.world.toClass = s.world.toClass ∨ u.world.toClass = W) ∧
    ∀ t : ViewScene F n m, SceneCappedExplanation t R b c →
      t.world.toClass ≠ s.world.toClass →
      (∃ (g : PGL(4,F)) (σ : LinePerm n) (i : Fin n), Pair s (g • t.rename σ) i) ∧
      ∀ u : ViewScene F n m, SceneCappedExplanation u R b c →
        u.toClass.cameras = s.toClass.cameras

theorem boundary {s : ViewScene F n m} (h : Classification s b) : Boundary s b c := by
  intro R A
  obtain ⟨W,hw⟩ := at_most_two h A
  refine ⟨⟨W,fun u => hw u c⟩,?_⟩
  intro t B ne
  obtain ⟨_,g,σ,i,p,all⟩ := h R c c A t B ne
  refine ⟨⟨g,σ,i,p⟩,?_⟩
  intro u C
  rcases all u c C with e|e
  · rw [e]
  · have he : t.toClass = (g • t.rename σ).toClass := Scene.toClass_eq_iff.mpr ⟨g,σ,rfl⟩
    rw [e,he,SceneClass.cameras_toClass,SceneClass.cameras_toClass,p.1]

/-- Both fields provide one generic classification above and at the boundary,
and collisions on independently prescribed opens at cap one. -/
structure Inputs (F : Type) [Field F] (n b : ℕ) : Prop where
  classified : ∀ {m : ℕ}, m0 n b ≤ m → Prefix.Prescribed (Classified F n m b)
  collision : BoundaryPair.Collisions F n (m0 n b) b 1

theorem inputs_complex (hn : 9 ≤ n) (hb : 1 ≤ b) : Inputs ℂ n b :=
  ⟨fun h => LastLine.complex hn hb h,BoundaryPair.boundary_complex hn hb le_rfl⟩

theorem inputs_real (hn : 9 ≤ n) (hb : 1 ≤ b) : Inputs ℝ n b :=
  ⟨fun h => LastLine.real hn hb h,BoundaryPair.boundary_real hn hb le_rfl⟩

structure Theorem14 (F : Type) [Field F] (n m b c : ℕ) : Prop where
  sharp : Prefix.Prescribed (Sources F n m b c) ↔ (n+1)*b+2 ≤ m
  decoder : Recoverable F n m b c ↔ (n+1)*b+2 ≤ m
  boundary : Prefix.Prescribed {x | ∀ s : ViewScene F n (m0 n b),
    s.toSource = x → Boundary s b c}
  attainment : BoundaryPair.Collisions F n (m0 n b) b 1
  shorter : m ≤ m0 n b → BoundaryPair.Collisions F n m b c

theorem theorem14 [Infinite F] (h : Inputs F n b) (hc : 1 ≤ c) (hcn : c ≤ n) :
    Theorem14 F n m b c := by
  have suff (hm : (n+1)*b+2 ≤ m) : Prefix.Prescribed (Sources F n m b c) := by
    have ht : m0 n b < m := hm
    exact upper (h.classified ht.le) ht hcn
  have nec : Recoverable F n m b c → (n+1)*b+2 ≤ m := by
    rintro ⟨D,_,hd⟩
    by_contra! hlt
    exact impossible (lower h.collision (by unfold m0; omega : m ≤ m0 n b) hc) D hd
  exact ⟨⟨fun hu => nec (recover hu),suff⟩,⟨nec,fun hm => recover (suff hm)⟩,
    (h.classified le_rfl).mono fun _ hx s hs => boundary (hx.2 s hs),
    h.collision,fun hm => lower h.collision hm hc⟩

theorem complex (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hcn : c ≤ n) :
    Theorem14 ℂ n m b c :=
  theorem14 (inputs_complex hn hb) hc hcn

theorem real (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hcn : c ≤ n) :
    Theorem14 ℝ n m b c :=
  theorem14 (inputs_real hn hb) hc hcn

end Unlabeled.LineErrors
