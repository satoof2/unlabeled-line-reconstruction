module

public import Unlabeled.LineErrors
import Mathlib.Tactic

/-! # Collisions with supplied cameras, including known assignments (§9) -/
@[expose] public noncomputable section
namespace Unlabeled.LabelCost
open Topology MvPolynomial DecoderRestriction CappedErrors Zariski Finset Occurrences
open scoped Classical

variable {F : Type} [Field F] {n m k b c : ℕ} {known : Bool}

/-- The two opens are prescribed independently. The received table and all
cameras coincide. Known labels use the identity assignment on each side. -/
def FixedCollisions (known : Bool) (F : Type) [Field F] (n m b c : ℕ) :=
  ∀ {U V : Set (Src F n m)}, Prefix.Prescribed U → Prefix.Prescribed V →
    ∃ (s t : Scene F n (Fin m)) (R : OrderedData F n (Fin m))
      (A : SceneCappedExplanation s R b c) (B : SceneCappedExplanation t R b c),
      s.toSource ∈ U ∧ t.toSource ∈ V ∧ s.world.toClass ≠ t.world.toClass ∧
      t.camera = s.camera ∧ (known = true → (∀ j, A.assign j = 1) ∧ ∀ j, B.assign j = 1)

theorem FixedCollisions.weaken {b' c' : ℕ} (h : FixedCollisions known F n m b c)
    (hb : b ≤ b') (hc : c ≤ c') : FixedCollisions known F n m b' c' := by
  intro U V hu hv
  obtain ⟨s,t,R,A,B,hs,ht,hw,he,ha⟩ := h hu hv
  exact ⟨s,t,R,A.weaken hb hc,B.weaken hb hc,hs,ht,hw,he,ha⟩

theorem FixedCollisions.weakenCap {c' : ℕ} (h : FixedCollisions known F n m b c)
    (hc : c ≤ c') : FixedCollisions known F n m b c' := h.weaken le_rfl hc

section
variable [Infinite F]

-- At zero views use density in the ambient source as in LineErrors.lower.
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

private theorem pull (d : Fin k ↪ Fin m) {U : Set (Src F n k)} (hu : Prefix.Prescribed U) :
    Prefix.Prescribed ((Complete.cut d : Src F n m → _) ⁻¹' U) := by
  cases k with
  | zero => exact empty_cut d hu
  | succ k => exact Complete.generic_cut d 0 hu

theorem FixedCollisions.restrict (h : FixedCollisions known F n m b c) (d : Fin k ↪ Fin m) :
    FixedCollisions known F n k b c := by
  intro U V hu hv
  obtain ⟨s,t,R,A,B,hs,ht,hw,he,ha⟩ := h (pull d hu) (pull d hv)
  refine ⟨s.restrict d,t.restrict d,R ∘ d,A.restrict d d.injective,B.restrict d d.injective,
    hs,ht,hw,funext fun j => congrFun he (d j),fun hk => ?_⟩
  exact ⟨fun j => (ha hk).1 (d j),fun j => (ha hk).2 (d j)⟩

theorem FixedCollisions.shorten (h : FixedCollisions known F n m b c) (hk : k ≤ m) :
    FixedCollisions known F n k b c := h.restrict (Fin.castLEEmb hk)

theorem FixedCollisions.lower {c' : ℕ} (h : FixedCollisions known F n m b c)
    (hk : k ≤ m) (hc : c ≤ c') : FixedCollisions known F n k b c' :=
  FixedCollisions.weakenCap (h.shorten hk) hc
end

private theorem identity_explanation (s : Scene F n (Fin m)) (R : OrderedData F n (Fin m))
    (i : Fin n) (a : ℕ)
    (h : ∀ j l, R j l ≠ s.ordered j l → l = i ∧ a ≤ j.val ∧ j.val < a+b) :
    ∃ A : SceneCappedExplanation s R b 1, ∀ j, A.assign j = 1 := by
  let p : Fin m → LinePerm n := fun _ => 1
  have he (j l) (hl : l ∈ errors R s.ordered p j) := h j l (mem_filter.mp hl).2
  have hv (j) : (errors R s.ordered p j).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro l hl k hk
    exact (he j l hl).1.trans (he j k hk).1.symm
  have hb (l) : (univ.filter fun j => l ∈ errors R s.ordered p j).card ≤ b := by
    apply Errors.interval_bound a
    intro j hj
    exact (he j l (mem_filter.mp hj).2).2
  exact ⟨CappedErrors.ofScene s R p hv hb,fun _ => rfl⟩

/-- View zero is common. The remaining two blocks of size b each charge one scene. -/
theorem labeled_boundary {K : Type} [RCLike K] (hn : 9 ≤ n) (hb : 1 ≤ b)
    (hf : Prefix.Prescribed {p : Src K n (2*b+1) | BoundaryPair.FixFive p.1}) :
    FixedCollisions true K n (2*b+1) b 1 := by
  intro U V hu hv
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨s,t,hs,ht,h⟩ := BoundaryPair.perturb hn (show 3 ≤ 2*b+1 by omega) hf hu hv i 0
  let R : OrderedData K n (Fin (2*b+1)) :=
    fun j => if j.val ≤ b then s.ordered j else t.ordered j
  obtain ⟨A,hA⟩ := identity_explanation (b := b) s R i (b+1) (by
    intro j l he
    have hj : ¬j.val ≤ b := fun e => he (by simp [R,e])
    rw [show R j = t.ordered j by simp [R,hj]] at he
    exact ⟨Classical.byContradiction fun hl => he (h.fixed_image j l hl).symm,by omega,by omega⟩)
  obtain ⟨B,hB⟩ := identity_explanation (b := b) t R i 1 (by
    intro j l he
    have hj : j.val ≤ b := by
      by_contra e
      exact he (by simp [R,e])
    rw [show R j = s.ordered j by simp [R,hj]] at he
    have hl : l = i := Classical.byContradiction fun e => he (h.fixed_image j l e)
    subst l
    have h0 : j ≠ 0 := by
      rintro rfl
      exact he h.common
    have hnz : j.val ≠ 0 := fun e => h0 (Fin.ext e)
    exact ⟨rfl,by omega,by omega⟩)
  exact ⟨s,t,R,A,B,hs,ht,h.inequivalent,h.cameras,fun _ => ⟨hA,hB⟩⟩

theorem known_lower_real (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hm : m ≤ 2*b+1) :
    FixedCollisions true ℝ n m b c :=
  FixedCollisions.lower (labeled_boundary hn hb (BoundaryPair.five_real n _)) hm hc

theorem known_lower_complex (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hm : m ≤ 2*b+1) :
    FixedCollisions true ℂ n m b c :=
  FixedCollisions.lower (labeled_boundary hn hb (BoundaryPair.five_complex n _)) hm hc

end Unlabeled.LabelCost
