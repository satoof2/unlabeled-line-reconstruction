module
public import Unlabeled.DecoderSearch
public import Unlabeled.MixedErrors

/-! §9.5. Finite search with exact isolated-point solving.
The output list may repeat a world and the witnesses need not recover the
original cameras. The generic open is independent of the word and the oracle. -/
@[expose] public noncomputable section
namespace Unlabeled.DecoderCorrect
open DecoderOracle DecoderGeneric DecoderSearch DecoderExplain MixedBudget
open scoped Classical

variable {F : Type} [Field F] {ι : F →+* ℂ} {n m b c t : ℕ}
  {s : Scene F n (Fin m)} {R : Word F n m} {w : World F n} {E : Finset (Fin m)}

theorem feasible_iff :
    E.card ≤ t ∧ Feasible w R E b c ↔
      ∃ (u : Scene F n (Fin m)) (A : Mixed u R b c t), u.world = w ∧ A.E = E := by
  constructor
  · rintro ⟨he,u,hu,p,hb,hc⟩
    exact ⟨u,⟨E,he,p,hc,hb⟩,hu,rfl⟩
  · rintro ⟨u,A,hu,rfl⟩
    exact ⟨A.size,u,hu,A.assign,A.budget,A.view⟩

/-- Preserve the saved scene and every retained assignment. The identity
permutation at exempt views is immaterial to both budgets. -/
def toMixed (a : Explanation w R E b c) (he : E.card ≤ t) : Mixed a.scene R b c t := by
  let p : Fin m → LinePerm n := fun j => if h : j ∉ E then a.kept.assign ⟨j,h⟩ else 1
  have eq (j : Kept E) : Occurrences.errors R a.scene.ordered p j.val =
      Occurrences.errors (fun k : Kept E => R k.val)
        (fun k => a.scene.ordered k.val) a.kept.assign j := by
    simp [Occurrences.errors,p,j.property]
  refine ⟨E,he,p,fun j hj => (congrArg Finset.card (eq ⟨j,hj⟩)).le.trans
    (a.kept.view ⟨j,hj⟩),fun i => ?_⟩
  unfold MixedBudget.charges
  rw [← charges_card]
  simp only [eq]
  exact a.kept.budget i

variable [CharZero F] (hn : 9 ≤ n) (O : Oracle.{0} ι)

omit [CharZero F] in
theorem attack (A : Mixed s R b c t) : Attack R b c t s A.E A.assign :=
  ⟨A.size,A.budget,A.view⟩

def witness (hm : (n+1)*b + 2 + 2*t ≤ m) {z : Hit F n m}
    (hz : z ∈ search hn O R b c t) :
    Mixed (explanation hn O R b c t hm hz).scene R b c t :=
  toMixed _ (sound hn O R b c t hm hz).1.le

/-- Soundness and finiteness hold even for words without a generic origin. -/
structure Checked (R : Word F n m) (b c t : ℕ) : Prop where
  finite : Finite (Work hn O R b c t)
  hit : ∀ z ∈ search hn O R b c t, z.trial.1.card = t ∧
    ∃ (u : Scene F n (Fin m)) (A : Mixed u R b c t),
      u.world = z.candidate.world ∧ A.E = z.trial.1
  output : ∀ x ∈ outputs hn O R b c t, x ∈ MixedErrors.candidates b c t R

theorem checked (hm : (n+1)*b + 2 + 2*t ≤ m) (R : Word F n m) :
    Checked hn O R b c t := by
  refine ⟨finite_work hn O R b c t,?_,?_⟩
  · intro z hz
    obtain ⟨he,hf⟩ := sound hn O R b c t hm hz
    exact ⟨he,feasible_iff.mp ⟨he.le,hf⟩⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,congrArg World.toClass (explanation hn O R b c t hm hz).world_eq,
      ⟨witness hn O hm hz⟩⟩

def decode (R : Word F n m) (b c t : ℕ) : Option (WorldClass F n) :=
  (outputs hn O R b c t).head?

structure Success (s : Scene F n (Fin m)) (R : Word F n m) (b c t : ℕ)
    (A : Mixed s R b c t) : Prop where
  survives : ∃ z ∈ search hn O R b c t, A.E ⊆ z.trial.1 ∧
    z.trial.2.2 = A.assign ∘ z.trial.2.1 ∧
    (∀ j i, DecoderTrials.aligned R z.trial j i = s.ordered (z.trial.2.1 j) i) ∧
    z.candidate.world.toClass = s.world.toClass
  all_hits : ∀ z ∈ search hn O R b c t, z.candidate.world.toClass = s.world.toClass
  exact_outputs : ∀ x, x ∈ outputs hn O R b c t ↔ x = s.world.toClass
  first : decode hn O R b c t = some s.world.toClass

theorem success (hm : (n+1)*b + 2 + 2*t ≤ m) (hb : 1 ≤ b)
    (hs : Captured hn ι s) (hu : MixedErrors.Unique s b c t) (A : Mixed s R b c t) :
    Success hn O s R b c t A := by
  have trueHit := survive hn O R b c t hm hb hs (attack A)
  have all (x) (hx : x ∈ outputs hn O R b c t) : x = s.world.toClass := by
    obtain ⟨u,he,⟨B⟩⟩ := (checked hn O hm R).output x hx
    exact he.symm.trans (hu R A u B)
  obtain ⟨z,hz,hE,hp,hy,he⟩ := trueHit
  have mem : s.world.toClass ∈ outputs hn O R b c t := List.mem_map.mpr ⟨z,hz,he⟩
  refine ⟨⟨z,hz,hE,hp,hy,he⟩,
    fun u h => all _ (List.mem_map.mpr ⟨u,h,rfl⟩),
    fun x => ⟨all x,fun eq => eq.symm ▸ mem⟩,?_⟩
  unfold decode
  have ne : outputs hn O R b c t ≠ [] := List.ne_nil_of_mem mem
  rw [List.head?_eq_some_head ne,all _ (List.head_mem ne)]

open DecoderRestriction

def Correct (hn : 9 ≤ n) (ι : F →+* ℂ) (m b c t : ℕ) : Set (Src F n m) :=
  {x | ∀ s : Scene F n (Fin m), s.toSource = x → ∀ (O : Oracle.{0} ι) (R : Word F n m)
    (A : Mixed s R b c t), Success hn O s R b c t A}

structure Result (hn : 9 ≤ n) (ι : F →+* ℂ) (m b c t : ℕ) : Prop where
  every_word : ∀ (O : Oracle.{0} ι) (R : Word F n m), Checked hn O R b c t
  generic : Prefix.Prescribed (Correct hn ι m b c t)

theorem result (hb : 1 ≤ b) (hm : (n+1)*b + 2 + 2*t ≤ m)
    (hg : Prefix.Prescribed (CaptureSource hn m ι))
    (hu : Prefix.Prescribed (MixedErrors.Sources F n m b c t)) :
    Result hn ι m b c t := by
  refine ⟨fun O R => checked hn O hm R,?_⟩
  apply (hg.inter isIrreducible_validSet hu).mono
  rintro _ ⟨_,hs,hw⟩ s rfl O R A
  exact success hn O hm hb (hs s rfl) (hw s rfl) A

theorem complex (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hcn : c ≤ n)
    (hm : (n+1)*b + 2 + 2*t ≤ m) : Result hn (RingHom.id ℂ) m b c t :=
  result hn hb hm (DecoderGeneric.generic_complex hn m)
    (MixedErrors.generic_complex hn hb hc hcn hm)

theorem real (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hcn : c ≤ n)
    (hm : (n+1)*b + 2 + 2*t ≤ m) : Result hn Complex.ofRealHom m b c t :=
  result hn hb hm (DecoderGeneric.generic_real hn m)
    (MixedErrors.generic_real hn hb hc hcn hm)

end Unlabeled.DecoderCorrect
