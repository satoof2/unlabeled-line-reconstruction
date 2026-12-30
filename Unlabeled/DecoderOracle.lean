module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Set.Finite.List

/-!
# Exact primitives for the finite decoder (§9.5)

The field contains both the input data and the returned coordinates. Equality
is total on this whole field. A solver returns a list, possibly with repetitions.
Its specification concerns isolated complex points with coordinates in the
chosen field, even if other components have positive dimension.
-/

@[expose] public section
namespace Unlabeled.DecoderOracle
open MvPolynomial
open scoped ComplexConjugate

variable {F : Type*} [Field F] {σ : Type*}

/-- One equality operation, also available on all values constructed later. -/
structure Equality (F : Type*) where
  test : F → F → Bool
  correct : ∀ x y, test x y = true ↔ x = y

namespace Equality
variable (e : Equality F)

def zero (x : F) := e.test x 0

@[simp] theorem zero_iff (x : F) : e.zero x = true ↔ x = 0 := e.correct _ _

@[simp] theorem nonzero_iff (x : F) : e.zero x = false ↔ x ≠ 0 := by
  simp [← Bool.not_eq_true]

/-- No inversion is requested on the zero branch. -/
def quotient (a b : F) : Option F := if e.zero b then none else some (a / b)

theorem quotient_eq_some {a b y : F} :
    e.quotient a b = some y ↔ b ≠ 0 ∧ a / b = y := by
  by_cases h : b = 0 <;> simp [quotient,h]

def allZero (xs : List F) := xs.all e.zero

theorem allZero_iff (xs : List F) :
    e.allZero xs = true ↔ ∀ x ∈ xs, x = 0 := by simp [allZero]

/-- A finite disjunction, retaining all choices of a nonzero component. -/
def pivots {ι : Type*} (xs : List ι) (a : ι → F) :=
  xs.filter fun i => !(e.zero (a i))

@[simp] theorem mem_pivots {ι : Type*} (xs : List ι) (a : ι → F) (i : ι) :
    i ∈ e.pivots xs a ↔ i ∈ xs ∧ a i ≠ 0 := by simp [pivots]

theorem pivots_nonempty {ι : Type*} (xs : List ι) (a : ι → F) :
    e.pivots xs a ≠ [] ↔ ∃ i ∈ xs, a i ≠ 0 := by
  have h : ∀ l : List ι, l ≠ [] ↔ ∃ i, i ∈ l := by
    intro l; cases l <;> simp
  rw [h]; simp

/-- The list of candidate monomials may come from a redundant expansion. -/
def coeffZero (p : MvPolynomial σ F) (ms : List (σ →₀ ℕ)) :=
  e.allZero (ms.map p.coeff)

theorem coeffZero_iff (p : MvPolynomial σ F) (ms : List (σ →₀ ℕ))
    (cover : ∀ m ∈ p.support, m ∈ ms) :
    e.coeffZero p ms = true ↔ p = 0 := by
  rw [coeffZero,allZero_iff]
  constructor
  · intro h
    by_contra hn
    obtain ⟨m,hm⟩ := exists_coeff_ne_zero hn
    exact hm (h _ (List.mem_map_of_mem (cover m (mem_support_iff.2 hm))))
  rintro rfl x hx
  obtain ⟨m,_,rfl⟩ := List.mem_map.1 hx
  rfl

/-- Compare homogeneous representatives using a nonzero pivot of the second.
The nonzero pivot test on the first rules out the zero scalar. -/
def samePoint (is : List σ) (v w : σ → F) (j : σ) :=
  !(e.zero (v j)) && is.all fun i => e.test (v i * w j) (v j * w i)

theorem samePoint_iff (is : List σ) (cover : ∀ i, i ∈ is)
    (v w : σ → F) (j : σ) (hw : w j ≠ 0) :
    e.samePoint is v w j = true ↔ ∃ a : F, a ≠ 0 ∧ v = a • w := by
  simp [samePoint,e.correct]
  constructor
  · rintro ⟨hv,h⟩
    refine ⟨v j / w j,div_ne_zero hv hw,?_⟩
    funext i
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hw]
    exact h i (cover i)
  rintro ⟨a,ha,rfl⟩
  exact ⟨mul_ne_zero ha hw,fun i _ => by simp [mul_comm,mul_left_comm]⟩

end Equality

/-- Equalities and principal open constraints. Either list may be empty. -/
structure System (F σ : Type*) [Field F] where
  equations : List (MvPolynomial σ F)
  nonzero : List (MvPolynomial σ F)

namespace System
variable (s : System F σ) (ι : F →+* ℂ)

def Satisfies (x : σ → F) : Prop :=
  (∀ p ∈ s.equations, eval x p = 0) ∧ ∀ p ∈ s.nonzero, eval x p ≠ 0

def accepts (e : Equality F) (x : σ → F) :=
  (s.equations.all fun p => e.zero (eval x p)) &&
    (s.nonzero.all fun p => !(e.zero (eval x p)))

@[simp] theorem accepts_iff (e : Equality F) (x : σ → F) :
    s.accepts e x = true ↔ s.Satisfies x := by simp [accepts,Satisfies]

noncomputable def complexify : System ℂ σ :=
  ⟨s.equations.map (MvPolynomial.map ι), s.nonzero.map (MvPolynomial.map ι)⟩

theorem eval_complexify (x : σ → F) (p : MvPolynomial σ F) :
    eval (ι ∘ x) (MvPolynomial.map ι p) = ι (eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ hp hq => simp [hp,hq]
  | mul_X _ _ hp => simp [hp]

@[simp] theorem satisfies_complexify (x : σ → F) :
    (s.complexify ι).Satisfies (ι ∘ x) ↔ s.Satisfies x := by
  simp [complexify,Satisfies,eval_complexify, -eval_map]

/-- Algebraic isolation. A principal neighborhood in the complex locus consists
of this point alone. This tests local dimension zero on the support. -/
def Isolated (s : System ℂ σ) (x : σ → ℂ) : Prop :=
  s.Satisfies x ∧ ∃ q : MvPolynomial σ ℂ, eval x q ≠ 0 ∧
    ∀ y, s.Satisfies y → eval y q ≠ 0 → y = x

def Required (x : σ → F) : Prop := (s.complexify ι).Isolated (ι ∘ x)

theorem satisfies_of_required {x : σ → F} (h : s.Required ι x) : s.Satisfies x :=
  (s.satisfies_complexify ι x).1 h.1

theorem complex_iff (s : System ℂ σ) (x : σ → ℂ) :
    s.Required (RingHom.id ℂ) x ↔ s.Isolated x := by
  have e : s.complexify (RingHom.id ℂ) = s := by
    cases s
    simp [complexify,show ⇑(MvPolynomial.map (σ := σ) (RingHom.id ℂ)) = id from funext MvPolynomial.map_id]
  rw [Required,e]; rfl

theorem real_iff (s : System ℝ σ) (z : σ → ℂ) :
    (∃ x, s.Required Complex.ofRealHom x ∧ Complex.ofRealHom ∘ x = z) ↔
      (s.complexify Complex.ofRealHom).Isolated z ∧ ∀ i, conj (z i) = z i := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨h,fun i => Complex.conj_ofReal _⟩
  rintro ⟨h,hz⟩
  have e : Complex.ofRealHom ∘ (fun i => (z i).re) = z :=
    funext fun i => Complex.conj_eq_iff_re.mp (hz i)
  exact ⟨_,by rwa [Required,e],e⟩

def restrict (p : MvPolynomial σ F) : System F σ := ⟨s.equations,p :: s.nonzero⟩

@[simp] theorem satisfies_restrict (p : MvPolynomial σ F) (x : σ → F) :
    (s.restrict p).Satisfies x ↔ s.Satisfies x ∧ eval x p ≠ 0 := by
  simp [Satisfies,restrict,and_left_comm,and_comm]

theorem isolated_restrict (s : System ℂ σ) (p : MvPolynomial σ ℂ) (x : σ → ℂ) :
    (s.restrict p).Isolated x ↔ s.Isolated x ∧ eval x p ≠ 0 := by
  constructor
  · rintro ⟨hx,q,hq,hu⟩
    obtain ⟨hs,hp⟩ := (s.satisfies_restrict p x).1 hx
    refine ⟨⟨hs,p*q,by rw [map_mul]; exact mul_ne_zero hp hq,?_⟩,hp⟩
    intro y hy hn
    rw [map_mul] at hn
    exact hu y ((s.satisfies_restrict p y).2 ⟨hy,left_ne_zero_of_mul hn⟩)
      (right_ne_zero_of_mul hn)
  rintro ⟨⟨hx,q,hq,hu⟩,hp⟩
  exact ⟨(s.satisfies_restrict p x).2 ⟨hx,hp⟩,q,hq,
    fun y hy => hu y ((s.satisfies_restrict p y).1 hy).1⟩

@[simp] theorem required_restrict (p : MvPolynomial σ F) (x : σ → F) :
    (s.restrict p).Required ι x ↔ s.Required ι x ∧ eval x p ≠ 0 := by
  change ((s.complexify ι).restrict (MvPolynomial.map ι p)).Isolated (ι ∘ x) ↔ _
  rw [isolated_restrict,eval_complexify]
  simp [Required]

/-- The open locus of one separating polynomial contains at most one solution.
Noetherianity reduces all such open loci to a finite subcover. -/
theorem finite_isolated [Finite σ] (s : System ℂ σ) : {x | s.Isolated x}.Finite := by
  let D (p : MvPolynomial σ ℂ) := {x | s.Satisfies x ∧ eval x p ≠ 0}
  let A := {p | (D p).Subsingleton}
  have fg := (isNoetherianRing_iff_ideal_fg (MvPolynomial σ ℂ)).mp inferInstance
    (Ideal.span A)
  obtain ⟨B,hb,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset A).mp fg
  refine (B.finite_toSet.biUnion (fun p hp => (show (D p).Subsingleton from hb hp).finite)).subset ?_
  rintro x ⟨hx,q,hq,hu⟩
  have ha : q ∈ A := by
    intro a h₁ b h₂
    exact (hu a h₁.1 h₁.2).trans (hu b h₂.1 h₂.2).symm
  by_contra hn
  have hker : Ideal.span (B : Set (MvPolynomial σ ℂ)) ≤ RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    intro p hp
    exact RingHom.mem_ker.mpr (by
      by_contra h
      exact hn (Set.mem_iUnion₂.mpr ⟨p,hp,hx,h⟩))
  change Ideal.span A = Ideal.span (B : Set (MvPolynomial σ ℂ)) at he
  rw [← he] at hker
  exact hq (RingHom.mem_ker.mp (hker (Ideal.subset_span ha)))

theorem finite_required [Finite σ] : {x | s.Required ι x}.Finite := by
  have hi : Function.Injective (fun x : σ → F => ι ∘ x) :=
    fun _ _ h => funext fun i => ι.injective (congrFun h i)
  exact (s.complexify ι).finite_isolated.preimage hi.injOn

/-- Expand conjunctions of disjunctions into ordinary systems. An empty
disjunction kills the current branch. An empty conjunction leaves it intact. -/
def branches (s : System F σ) : List (List (MvPolynomial σ F)) → List (System F σ)
  | [] => [s]
  | ps :: rest => ps.flatMap fun p => (s.restrict p).branches rest

theorem mem_branches_iff (cs : List (List (MvPolynomial σ F))) (x : σ → F) :
    (∃ t ∈ s.branches cs, t.Required ι x) ↔
      s.Required ι x ∧ ∀ ps ∈ cs, ∃ p ∈ ps, eval x p ≠ 0 := by
  induction cs generalizing s with
  | nil => simp [branches]
  | cons ps rest ih =>
    constructor
    · rintro ⟨t,ht,hx⟩
      obtain ⟨p,hp,ht'⟩ := List.mem_flatMap.1 ht
      obtain ⟨h,hrest⟩ := (ih (s.restrict p)).1 ⟨t,ht',hx⟩
      obtain ⟨hs,hn⟩ := (s.required_restrict ι p x).1 h
      refine ⟨hs,?_⟩
      rw [List.forall_mem_cons]
      exact ⟨⟨p,hp,hn⟩,hrest⟩
    · rintro ⟨hs,h⟩
      rw [List.forall_mem_cons] at h
      obtain ⟨p,hp,hn⟩ := h.1
      obtain ⟨t,ht,hx⟩ := (ih (s.restrict p)).2 ⟨(s.required_restrict ι p x).2 ⟨hs,hn⟩,h.2⟩
      exact ⟨t,List.mem_flatMap.2 ⟨p,hp,ht⟩,hx⟩

/-- Nonvanishing constraints only remove points. They cannot turn a point
of a positive-dimensional component into an isolated solution. -/
theorem required_iff_equations (x : σ → F) :
    s.Required ι x ↔ (System.mk s.equations []).Required ι x ∧
      ∀ p ∈ s.nonzero, eval x p ≠ 0 := by
  obtain ⟨eqs,ns⟩ := s
  induction ns with
  | nil => simp
  | cons p ps ih =>
    change ((System.mk eqs ps).restrict p).Required ι x ↔ _
    rw [required_restrict,ih]
    simp only [List.forall_mem_cons,and_left_comm,and_comm]

theorem finite_many [Finite σ] (ss : List (System F σ)) :
    {x | ∃ t ∈ ss, t.Required ι x}.Finite :=
  (ss.finite_toSet.biUnion fun t _ => t.finite_required ι).subset fun _ ⟨t,ht,h⟩ =>
    Set.mem_iUnion₂.mpr ⟨t,ht,h⟩

end System

universe u

/-- The only external operations beyond the field operations. The total
function solve is required on every system, with no dimension promise. -/
structure Oracle (ι : F →+* ℂ) extends Equality F where
  solve : ∀ {α : Type u} [Finite α], System F α → List (α → F)
  spec : ∀ {α : Type u} [Finite α] (s : System F α) (x : α → F),
    x ∈ solve s ↔ s.Required ι x

namespace Oracle
variable {ι : F →+* ℂ} (O : Oracle.{u} ι) {α : Type u} [Finite α]

theorem sound {s : System F α} {x : α → F} (hx : x ∈ O.solve s) :
    s.Satisfies x := s.satisfies_of_required ι ((O.spec s x).1 hx)

theorem accepts_returned {s : System F α} {x : α → F} (hx : x ∈ O.solve s) :
    s.accepts O.toEquality x = true := (s.accepts_iff _ x).2 (O.sound hx)

theorem solve_eq_nil (s : System F α) :
    O.solve s = [] ↔ ∀ x, ¬ s.Required ι x := by
  simp only [← O.spec]
  cases O.solve s with
  | nil => simp
  | cons x xs => exact iff_of_false (by simp) (fun h => h x (by simp))

theorem inconsistent {s : System F α} (h : ∀ x, ¬ s.Satisfies x) : O.solve s = [] :=
  (O.solve_eq_nil s).2 fun x hx => h x (s.satisfies_of_required ι hx)

/-- No deduplication or truncation, including for degenerate trials. -/
def solveMany (systems : List (System F α)) : List (α → F) := systems.flatMap O.solve

@[simp] theorem mem_solveMany (systems : List (System F α)) (x : α → F) :
    x ∈ O.solveMany systems ↔ ∃ s ∈ systems, s.Required ι x := by
  simp [solveMany,O.spec]

include O in
theorem finite_solveMany (systems : List (System F α)) :
    {x | ∃ s ∈ systems, s.Required ι x}.Finite := by
  simpa only [mem_solveMany] using (O.solveMany systems).finite_toSet

theorem solveMany_length (systems : List (System F α)) :
    (O.solveMany systems).length = (systems.map fun s => (O.solve s).length).sum := by
  induction systems with
  | nil => rfl
  | cons s rest ih => simp [solveMany] at ih ⊢

theorem mem_solve_branches (s : System F α) (cs : List (List (MvPolynomial α F))) (x : α → F) :
    x ∈ O.solveMany (s.branches cs) ↔
      s.Required ι x ∧ ∀ ps ∈ cs, ∃ p ∈ ps, eval x p ≠ 0 :=
  (O.mem_solveMany _ x).trans (s.mem_branches_iff ι cs x)

/-- Charts may have different finite variable types. Postprocessing can
reject a point or return one or more candidates, retaining the chart tag if needed. -/
def collect {I β : Type*} {vars : I → Type u} [∀ i, Finite (vars i)]
    (trials : List I) (systems : ∀ i, System F (vars i))
    (lift : ∀ i, (vars i → F) → List β) : List β :=
  trials.flatMap fun i => (O.solve (systems i)).flatMap (lift i)

theorem mem_collect {I β : Type*} {vars : I → Type u} [∀ i, Finite (vars i)]
    (trials : List I) (systems : ∀ i, System F (vars i))
    (lift : ∀ i, (vars i → F) → List β) (y : β) :
    y ∈ O.collect trials systems lift ↔
      ∃ i ∈ trials, ∃ x, (systems i).Required ι x ∧ y ∈ lift i x := by
  simp [collect,O.spec]

include O in
theorem finite_collect {I β : Type*} {vars : I → Type u} [∀ i, Finite (vars i)]
    (trials : List I) (systems : ∀ i, System F (vars i))
    (lift : ∀ i, (vars i → F) → List β) :
    {y | ∃ i ∈ trials, ∃ x, (systems i).Required ι x ∧ y ∈ lift i x}.Finite := by
  simpa only [mem_collect] using (O.collect trials systems lift).finite_toSet

end Oracle
end Unlabeled.DecoderOracle
