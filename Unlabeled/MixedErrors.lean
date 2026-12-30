module
public import Unlabeled.MixedBudget
public import Unlabeled.LineErrors
import Mathlib.Tactic

/-! Corollary 18. Only the unordered world is recovered. -/
@[expose] public noncomputable section
namespace Unlabeled.MixedErrors
open MixedBudget DecoderRestriction CappedErrors
open scoped Classical

variable {F : Type} [Field F] {n m k b c t : ℕ}

def M (n b t : ℕ) := if b = 0 then Complete.q n + 2*t else (n+1)*b + 2 + 2*t

@[simp] theorem zero (n t : ℕ) : M n 0 t = Complete.q n + 2*t := by simp [M]

theorem positive (hb : 1 ≤ b) : M n b t = (n+1)*b + 2 + 2*t := by
  simp [M,Nat.ne_of_gt hb]

def Unique (s : Errors.Clean F n m) (b c t : ℕ) :=
  ∀ R : Received F n m, Mixed s R b c t →
    ∀ u : Errors.Clean F n m, Mixed u R b c t → u.world.toClass = s.world.toClass

def Sources (F : Type) [Field F] (n m b c t : ℕ) :=
  {x | ∀ s : Errors.Clean F n m, s.toSource = x → Unique s b c t}

def Collisions (F : Type) [Field F] (n m b c t : ℕ) :=
  ∀ {U V : Set (Src F n m)}, Prefix.Prescribed U → Prefix.Prescribed V →
    Collision b c t U V

theorem upper_zero [Infinite F] (h : Prefix.Prescribed (Errors.Guaranteed F n m t)) :
    Prefix.Prescribed (Sources F n m 0 c t) := by
  apply h.mono
  rintro _ ⟨_,hs⟩ s rfl R A u B
  exact (hs s rfl).unique (forget R) A.distance u B.distance

/-- Choose the open before seeing either exemption set. A common subsequence
of exactly k indices suffices even if the union has fewer than 2t elements. -/
theorem upper_cut [Infinite F] (hk : 1 ≤ k) (hm : k + 2*t ≤ m)
    (h : Prefix.Prescribed (LineErrors.Sources F n k b c)) :
    Prefix.Prescribed (Sources F n m b c t) := by
  have hg := GenericOn.iInter isIrreducible_validSet fun d : Fin k ↪ Fin m =>
    Complete.generic_cut d ⟨0,hk⟩ h
  apply hg.mono
  rintro _ ⟨_,hs⟩ s rfl R A u B
  obtain ⟨d,_,⟨a⟩,⟨z⟩⟩ := common A B hm
  exact Set.mem_iInter.mp hs d (s.restrict d) rfl (R ∘ d) a (u.restrict d) z

theorem upper_positive [Infinite F] (h : LineErrors.Theorem14 F n ((n+1)*b+2) b c)
    (hm : (n+1)*b+2+2*t ≤ m) : Prefix.Prescribed (Sources F n m b c t) :=
  upper_cut (by omega : 1 ≤ (n+1)*b+2) hm (h.sharp.mpr le_rfl)

theorem lower_positive [Infinite F] (h : LineErrors.Theorem14 F n (m0 n b) b c)
    (hm : 1 ≤ m) (hlt : m < (n+1)*b+2+2*t) : Collisions F n m b c t := by
  intro U V hu hv
  exact MixedBudget.shorten (k := m0 n b) (h.shorter le_rfl) hm (by unfold m0; omega) hu hv

private def emptyMixed (s : Errors.Clean F n 0) (R : Received F n 0) : Mixed s R b c t :=
  ⟨∅,by simp,fun _ => 1,fun j => Fin.elim0 j,fun i => by simp [charges]⟩

-- No images: only the two inequivalent worlds are needed from Theorem 14.
theorem lower_empty (h : LineErrors.Theorem14 F n 0 1 1) : Collisions F n 0 b c t := by
  intro U V hu hv
  obtain ⟨a,z,X,ha,hz,ne,_⟩ := h.shorter (Nat.zero_le _) hu hv
  exact ⟨a,z,X,ha,hz,ne,⟨emptyMixed a X⟩,⟨emptyMixed z X⟩⟩

section Rule
variable {s : Errors.Clean F n m} {R : Received F n m}

def reindex (A : Mixed s R b c t) (q : Fin m → LinePerm n) :
    Mixed s (Occurrences.renumber q R) b c t := by
  let p := fun j => (A.assign j).trans (q j)
  have eq (j) : Occurrences.errors (Occurrences.renumber q R) s.ordered p j =
      Occurrences.errors R s.ordered A.assign j := by
    apply Finset.ext
    intro i
    unfold Occurrences.errors
    rw [Finset.mem_filter,Finset.mem_filter]
    have hi : Occurrences.renumber q R j (p j i) = R j (A.assign j i) :=
      congrArg (R j) ((q j).symm_apply_apply (A.assign j i))
    rw [hi]
  refine ⟨A.E,A.size,p,fun j hj => by rw [eq]; exact A.view j hj,?_⟩
  intro i
  unfold charges
  simp only [eq]
  exact A.budget i

def candidates (b c t : ℕ) (R : Received F n m) :=
  {W : WorldClass F n | ∃ s : Errors.Clean F n m, s.world.toClass = W ∧ Nonempty (Mixed s R b c t)}

theorem renumber (b c t : ℕ) (q : Fin m → LinePerm n) (R : Received F n m) :
    candidates b c t (Occurrences.renumber q R) = candidates b c t R := by
  ext W
  constructor
  · rintro ⟨s,h,⟨A⟩⟩
    have eq : Occurrences.renumber (fun j => (q j).symm) (Occurrences.renumber q R) = R := by
      funext j i
      simp [Occurrences.renumber]
    exact ⟨s,h,⟨by rw [← eq]; exact reindex A (fun j => (q j).symm)⟩⟩
  · rintro ⟨s,h,⟨A⟩⟩
    exact ⟨s,h,⟨reindex A q⟩⟩

def Correct (b c t : ℕ) (D : LineErrors.Rule F n m) :=
  {x | ∀ s : Errors.Clean F n m, s.toSource = x → ∀ R : Received F n m,
    Mixed s R b c t → D R = s.world.toClass}

def Recoverable (F : Type) [Field F] (n m b c t : ℕ) :=
  ∃ D : LineErrors.Rule F n m, LineErrors.Invariant D ∧ Prefix.Prescribed (Correct b c t D)

def decode [Infinite F] (b c t : ℕ) : LineErrors.Rule F n m :=
  fun R => LineErrors.pick (candidates b c t R)

theorem recover [Infinite F] (h : Prefix.Prescribed (Sources F n m b c t)) :
    Recoverable F n m b c t := by
  refine ⟨decode b c t,fun q R => congrArg LineErrors.pick (renumber b c t q R),h.mono ?_⟩
  rintro _ ⟨_,hs⟩ s rfl R A
  have ne : (candidates b c t R).Nonempty := ⟨_,s,rfl,⟨A⟩⟩
  unfold decode LineErrors.pick
  rw [dite_eq_left ne]
  obtain ⟨u,hu,⟨B⟩⟩ := ne.choose_spec
  exact hu.symm.trans (hs s rfl R A u B)

theorem impossible (h : Collisions F n m b c t) (D : LineErrors.Rule F n m) :
    ¬ Prefix.Prescribed (Correct b c t D) := by
  intro hd
  obtain ⟨s,u,R,hs,hu,ne,⟨A⟩,⟨B⟩⟩ := h hd hd
  exact ne ((hs s rfl R A).symm.trans (hu u rfl R B))
end Rule

structure Corollary18 (F : Type) [Field F] (n m b c t : ℕ) : Prop where
  sharp : Prefix.Prescribed (Sources F n m b c t) ↔ M n b t ≤ m
  decoder : Recoverable F n m b c t ↔ M n b t ≤ m
  shorter : m < M n b t → Collisions F n m b c t

theorem corollary18 [Infinite F] (hn : 9 ≤ n) (hc : 1 ≤ c) (hcn : c ≤ n)
    (hp : Errors.PrefixPairs F n)
    (hz : Complete.q n + 2*t ≤ m → Prefix.Prescribed (Errors.Guaranteed F n m t))
    (hl : ∀ {k a d : ℕ}, 1 ≤ a → 1 ≤ d → d ≤ n → LineErrors.Theorem14 F n k a d) :
    Corollary18 F n m b c t := by
  have suff (hm : M n b t ≤ m) : Prefix.Prescribed (Sources F n m b c t) := by
    cases b with
    | zero => exact upper_zero (hz (by simpa using hm))
    | succ a =>
      rw [positive (Nat.succ_pos a)] at hm
      exact upper_positive (hl (Nat.succ_pos a) hc hcn) hm
  have low (hm : m < M n b t) : Collisions F n m b c t := by
    by_cases hm' : 1 ≤ m
    · cases b with
      | zero =>
        rw [zero] at hm
        exact fun hu hv => zero_collision hp hm' hm hu hv
      | succ a =>
        rw [positive (Nat.succ_pos a)] at hm
        exact lower_positive (hl (Nat.succ_pos a) hc hcn) hm' hm
    · have : m = 0 := by omega
      subst m
      exact lower_empty (hl le_rfl le_rfl (by omega))
  have nec : Recoverable F n m b c t → M n b t ≤ m := by
    rintro ⟨D,_,hd⟩
    exact le_of_not_gt fun h => impossible (low h) D hd
  exact ⟨⟨fun h => nec (recover h),suff⟩,⟨nec,fun h => recover (suff h)⟩,low⟩

theorem complex (hn : 9 ≤ n) (hc : 1 ≤ c) (hcn : c ≤ n) :
    Corollary18 ℂ n m b c t :=
  corollary18 hn hc hcn (Prefix.complex (by omega) rfl)
    (Errors.sufficient_complex (by omega)) (LineErrors.complex hn)

theorem real (hn : 9 ≤ n) (hc : 1 ≤ c) (hcn : c ≤ n) :
    Corollary18 ℝ n m b c t :=
  corollary18 hn hc hcn (Prefix.real (by omega) rfl)
    (Errors.sufficient_real (by omega)) (LineErrors.real hn)

/-- Direct interface to the positive-budget decoder correctness proof. -/
theorem generic_complex (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hcn : c ≤ n)
    (hm : (n+1)*b+2+2*t ≤ m) : Prefix.Prescribed (Sources ℂ n m b c t) :=
  (complex hn hc hcn).sharp.mpr (by rwa [positive hb])

theorem generic_real (hn : 9 ≤ n) (hb : 1 ≤ b) (hc : 1 ≤ c) (hcn : c ≤ n)
    (hm : (n+1)*b+2+2*t ≤ m) : Prefix.Prescribed (Sources ℝ n m b c t) :=
  (real hn hc hcn).sharp.mpr (by rwa [positive hb])

end Unlabeled.MixedErrors
