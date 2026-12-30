module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Constructible
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Constructible images on the points of affine space (§2)

All sets are sets of points `σ → K` with coordinates in a field `K`, not sets of prime ideals.

* `IsPolyConstructible S`: `S` is a finite union of sets `basicSet G f`, each given by finitely
  many equations `g = 0` and one inequation `f ≠ 0`.
* `zClosure S`: the Zariski closure, and `IsIrred S`: the vanishing ideal of `S` is prime.
* `GenericIn U V`: `U` contains the points of `V` where some polynomial `h`, not identically zero
  on `V`, does not vanish.

`isPolyConstructible_iff`, `zClosure_eq_closure`, `isIrred_iff` and `genericIn_iff` identify these
with the notions of mathlib for the topology `zariskiTopology`. That topology is not an instance,
since `Fin n → ℂ` already carries the Euclidean one.

Over an algebraically closed field, images of constructible sets under coordinate projections,
polynomial maps and maps with denominators are constructible (`IsPolyConstructible.image_comp`,
`image_polyMap`, `image_ratMap`). The proof uses Chevalley's theorem on prime spectra and lifts a
prime over a closed point to a closed point (`exists_point_of_comap_eq`). A constructible set with
irreducible closure is generic in it (`IsPolyConstructible.genericIn_zClosure`), hence so is the
image of any generic part of an irreducible constructible source
(`IsPolyConstructible.genericIn_zClosure_image`). No dominance is assumed, the closure is that of
the image.
-/

@[expose] public section

open MvPolynomial Topology

namespace Unlabeled

namespace Zariski

variable {σ τ K : Type*} [Field K]

/-! ### Vanishing ideals and closures -/

theorem mem_vanishingIdeal {V : Set (σ → K)} {p : MvPolynomial σ K} :
    p ∈ vanishingIdeal K V ↔ ∀ x ∈ V, eval x p = 0 := by
  simp [aeval_eq_eval]

theorem notMem_vanishingIdeal {V : Set (σ → K)} {p : MvPolynomial σ K} :
    p ∉ vanishingIdeal K V ↔ ∃ x ∈ V, eval x p ≠ 0 := by
  rw [mem_vanishingIdeal]; push Not; rfl

/-- The Zariski closure of a set of points. -/
def zClosure (S : Set (σ → K)) : Set (σ → K) := zeroLocus K (vanishingIdeal K S)

theorem mem_zClosure {S : Set (σ → K)} {x : σ → K} :
    x ∈ zClosure S ↔ ∀ p ∈ vanishingIdeal K S, eval x p = 0 := by
  simp only [zClosure, mem_zeroLocus_iff, aeval_eq_eval]

theorem subset_zClosure (S : Set (σ → K)) : S ⊆ zClosure S :=
  zeroLocus_vanishingIdeal_le S

@[simp]
theorem vanishingIdeal_zClosure (S : Set (σ → K)) :
    vanishingIdeal K (zClosure S) = vanishingIdeal K S :=
  le_antisymm (vanishingIdeal_anti_mono (subset_zClosure S)) (le_vanishingIdeal_zeroLocus _)

theorem zClosure_mono {S T : Set (σ → K)} (h : S ⊆ T) : zClosure S ⊆ zClosure T :=
  zeroLocus_anti_mono (vanishingIdeal_anti_mono h)

theorem zClosure_eq_iff {S T : Set (σ → K)} :
    zClosure S = zClosure T ↔ vanishingIdeal K S = vanishingIdeal K T :=
  ⟨fun h => by rw [← vanishingIdeal_zClosure S, h, vanishingIdeal_zClosure],
    fun h => by rw [zClosure, h, zClosure]⟩

@[simp]
theorem zClosure_zClosure (S : Set (σ → K)) : zClosure (zClosure S) = zClosure S :=
  zClosure_eq_iff.2 (vanishingIdeal_zClosure S)

/-- Irreducibility of a set of points: its vanishing ideal is prime. -/
def IsIrred (S : Set (σ → K)) : Prop := (vanishingIdeal K S).IsPrime

theorem isIrred_zClosure {S : Set (σ → K)} : IsIrred (zClosure S) ↔ IsIrred S := by
  rw [IsIrred, vanishingIdeal_zClosure, IsIrred]

theorem IsIrred.nonempty {S : Set (σ → K)} (h : IsIrred S) : S.Nonempty := by
  by_contra h0
  rw [Set.not_nonempty_iff_eq_empty] at h0
  exact h.ne_top (h0 ▸ vanishingIdeal_empty)

theorem vanishingIdeal_univ [Infinite K] :
    vanishingIdeal K (Set.univ : Set (σ → K)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun p hp => MvPolynomial.funext fun x => ?_
  rw [mem_vanishingIdeal.1 hp x trivial, map_zero]

/-- Affine space over an infinite field is irreducible. -/
theorem isIrred_univ [Infinite K] : IsIrred (Set.univ : Set (σ → K)) := by
  rw [IsIrred, vanishingIdeal_univ]; exact Ideal.isPrime_bot

/-! ### Generic subsets -/

/-- `U` contains a nonempty principal open subset of `V`, relative to `V`. -/
def GenericIn (U V : Set (σ → K)) : Prop :=
  ∃ h, h ∉ vanishingIdeal K V ∧ ∀ x ∈ V, eval x h ≠ 0 → x ∈ U

namespace GenericIn

variable {U U' V W : Set (σ → K)}

theorem mono (h : GenericIn U V) (hU : U ∩ V ⊆ U') : GenericIn U' V :=
  let ⟨p, hp, hpU⟩ := h
  ⟨p, hp, fun x hx h0 => hU ⟨hpU x hx h0, hx⟩⟩

theorem inter_right (h : GenericIn U V) : GenericIn (U ∩ V) V := h.mono subset_rfl

theorem nonempty (h : GenericIn U V) : (U ∩ V).Nonempty :=
  let ⟨_, hp, hpU⟩ := h
  let ⟨x, hx, h0⟩ := notMem_vanishingIdeal.1 hp
  ⟨x, hpU x hx h0, hx⟩

theorem of_notMem {h : MvPolynomial σ K} (hh : h ∉ vanishingIdeal K V) :
    GenericIn {x | eval x h ≠ 0} V := ⟨h, hh, fun _ _ => id⟩

theorem self (hV : V.Nonempty) : GenericIn V V :=
  ⟨1, notMem_vanishingIdeal.2 ⟨hV.some, hV.some_mem, by simp⟩, fun _ hx _ => hx⟩

theorem inter (hV : IsIrred V) (h : GenericIn U V) (h' : GenericIn U' V) :
    GenericIn (U ∩ U') V := by
  obtain ⟨p, hp, hpU⟩ := h
  obtain ⟨q, hq, hqU⟩ := h'
  refine ⟨p * q, fun hpq => (hV.mem_or_mem hpq).elim hp hq, fun x hx h0 => ?_⟩
  rw [map_mul] at h0
  exact ⟨hpU x hx (left_ne_zero_of_mul h0), hqU x hx (right_ne_zero_of_mul h0)⟩

/-- Finitely many generic conditions hold together generically. -/
theorem iInter {ι : Type*} [Finite ι] (hV : IsIrred V) {U : ι → Set (σ → K)}
    (h : ∀ i, GenericIn (U i) V) : GenericIn (⋂ i, U i) V := by
  have := Fintype.ofFinite ι
  choose p hp hpU using h
  refine ⟨∏ i, p i, fun hprod => ?_, fun x hx h0 => Set.mem_iInter.2 fun i => hpU i x hx ?_⟩
  · obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hV)).1 hprod
    exact hp i hi
  · rw [map_prod] at h0
    exact Finset.prod_ne_zero_iff.1 h0 i (Finset.mem_univ i)

/-- A generic part of an irreducible set is dense in it. -/
theorem vanishingIdeal_inter (hV : IsIrred V) (h : GenericIn U V) :
    vanishingIdeal K (U ∩ V) = vanishingIdeal K V := by
  refine le_antisymm (fun p hp => ?_) (vanishingIdeal_anti_mono Set.inter_subset_right)
  obtain ⟨q, hq, hqU⟩ := h
  refine (hV.mem_or_mem (mem_vanishingIdeal.2 fun x hx => ?_ : p * q ∈ _)).resolve_right hq
  rw [map_mul]
  by_cases h0 : eval x q = 0
  · rw [h0, mul_zero]
  · rw [mem_vanishingIdeal.1 hp x ⟨hqU x hx h0, hx⟩, zero_mul]

theorem zClosure_inter (hV : IsIrred V) (h : GenericIn U V) :
    zClosure (U ∩ V) = zClosure V := zClosure_eq_iff.2 (h.vanishingIdeal_inter hV)

theorem isIrred_inter (hV : IsIrred V) (h : GenericIn U V) : IsIrred (U ∩ V) := by
  rw [IsIrred, h.vanishingIdeal_inter hV]; exact hV

theorem trans (hV : IsIrred V) (hUV : U ⊆ V) (hW : GenericIn W U) (hU : GenericIn U V) :
    GenericIn W V := by
  obtain ⟨p, hp, hpW⟩ := hW
  have hp' : GenericIn {x | eval x p ≠ 0} V :=
    of_notMem fun h => hp (vanishingIdeal_anti_mono hUV h)
  exact (hU.inter hV hp').mono fun x hx => hpW x hx.1.1 hx.1.2

/-- Generic in the closure implies generic in the set itself. -/
theorem of_zClosure (h : GenericIn U (zClosure V)) : GenericIn U V := by
  obtain ⟨p, hp, hpU⟩ := h
  rw [vanishingIdeal_zClosure] at hp
  exact ⟨p, hp, fun x hx => hpU x (subset_zClosure V hx)⟩

end GenericIn

/-! ### Constructible sets -/

/-- The points satisfying the equations `g = 0` for `g ∈ G` and the inequation `f ≠ 0`. -/
def basicSet (G : Finset (MvPolynomial σ K)) (f : MvPolynomial σ K) : Set (σ → K) :=
  {x | (∀ g ∈ G, eval x g = 0) ∧ eval x f ≠ 0}

/-- A finite union of sets given by finitely many polynomial equations and one inequation. -/
def IsPolyConstructible (S : Set (σ → K)) : Prop :=
  ∃ T : Finset (Finset (MvPolynomial σ K) × MvPolynomial σ K), S = ⋃ c ∈ T, basicSet c.1 c.2

namespace IsPolyConstructible

variable {S T : Set (σ → K)}

theorem of_basicSet (G : Finset (MvPolynomial σ K)) (f : MvPolynomial σ K) :
    IsPolyConstructible (basicSet G f) := ⟨{(G, f)}, by simp⟩

theorem empty : IsPolyConstructible (∅ : Set (σ → K)) := ⟨∅, by simp⟩

theorem union (hS : IsPolyConstructible S) (hT : IsPolyConstructible T) :
    IsPolyConstructible (S ∪ T) := by
  classical
  obtain ⟨A, rfl⟩ := hS
  obtain ⟨B, rfl⟩ := hT
  exact ⟨A ∪ B, by rw [Finset.set_biUnion_union]⟩

theorem biUnion {ι : Type*} (s : Finset ι) {S : ι → Set (σ → K)}
    (h : ∀ i ∈ s, IsPolyConstructible (S i)) : IsPolyConstructible (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem iUnion {ι : Type*} [Finite ι] {S : ι → Set (σ → K)}
    (h : ∀ i, IsPolyConstructible (S i)) : IsPolyConstructible (⋃ i, S i) := by
  have := Fintype.ofFinite ι
  simpa using biUnion Finset.univ fun i _ => h i

theorem inter (hS : IsPolyConstructible S) (hT : IsPolyConstructible T) :
    IsPolyConstructible (S ∩ T) := by
  classical
  obtain ⟨A, rfl⟩ := hS
  obtain ⟨B, rfl⟩ := hT
  rw [Set.iUnion₂_inter]
  refine biUnion A fun a _ => ?_
  rw [Set.inter_iUnion₂]
  refine biUnion B fun b _ => ?_
  convert of_basicSet (a.1 ∪ b.1) (a.2 * b.2) using 1
  ext x
  simp only [basicSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, map_mul,
    mul_ne_zero_iff, or_imp, forall_and]
  tauto

theorem setOf_eq_zero (p : MvPolynomial σ K) : IsPolyConstructible {x | eval x p = 0} := by
  convert of_basicSet {p} 1 using 1
  ext x; simp [basicSet]

theorem setOf_ne_zero (p : MvPolynomial σ K) : IsPolyConstructible {x | eval x p ≠ 0} := by
  convert of_basicSet ∅ p using 1
  ext x; simp [basicSet]

theorem univ : IsPolyConstructible (Set.univ : Set (σ → K)) := by
  simpa using setOf_eq_zero (0 : MvPolynomial σ K)

theorem biInter {ι : Type*} (s : Finset ι) {S : ι → Set (σ → K)}
    (h : ∀ i ∈ s, IsPolyConstructible (S i)) : IsPolyConstructible (⋂ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using univ
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self a s)).inter
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem iInter {ι : Type*} [Finite ι] {S : ι → Set (σ → K)}
    (h : ∀ i, IsPolyConstructible (S i)) : IsPolyConstructible (⋂ i, S i) := by
  have := Fintype.ofFinite ι
  simpa using biInter Finset.univ fun i _ => h i

theorem compl (hS : IsPolyConstructible S) : IsPolyConstructible Sᶜ := by
  obtain ⟨A, rfl⟩ := hS
  rw [Set.compl_iUnion₂]
  refine biInter A fun a _ => ?_
  convert (biUnion a.1 fun g _ => setOf_ne_zero g).union (setOf_eq_zero a.2) using 1
  ext x
  simp only [basicSet, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union,
    Set.mem_iUnion, exists_prop, not_and_or, not_forall, not_not]

theorem diff (hS : IsPolyConstructible S) (hT : IsPolyConstructible T) :
    IsPolyConstructible (S \ T) := hS.inter hT.compl

/-- Finitely many equations and finitely many inequations. -/
theorem setOf_system (G H : Finset (MvPolynomial σ K)) :
    IsPolyConstructible {x | (∀ g ∈ G, eval x g = 0) ∧ ∀ h ∈ H, eval x h ≠ 0} := by
  convert of_basicSet G (∏ h ∈ H, h) using 1
  ext x
  simp [basicSet, map_prod, Finset.prod_ne_zero_iff]

theorem of_zeroLocus [Finite σ] (I : Ideal (MvPolynomial σ K)) :
    IsPolyConstructible (zeroLocus K I) := by
  obtain ⟨G, rfl⟩ := IsNoetherian.noetherian I
  convert of_basicSet G 1 using 1
  ext x
  rw [show Submodule.span (MvPolynomial σ K) (G : Set (MvPolynomial σ K)) = Ideal.span G from rfl,
    zeroLocus_span]
  simp [basicSet, aeval_eq_eval]

theorem of_zClosure [Finite σ] (S : Set (σ → K)) : IsPolyConstructible (zClosure S) := of_zeroLocus _

end IsPolyConstructible

/-! ### Polynomial maps and maps with denominators -/

/-- The map with polynomial coordinates `φ`. -/
def polyMap (φ : τ → MvPolynomial σ K) (x : σ → K) : τ → K := fun i => eval x (φ i)

/-- The map with coordinates `num i / den i`. It is used where all `den i` are nonzero. -/
def ratMap (num den : τ → MvPolynomial σ K) (x : σ → K) : τ → K :=
  fun i => eval x (num i) / eval x (den i)

theorem eval_polyMap (φ : τ → MvPolynomial σ K) (x : σ → K) (p : MvPolynomial τ K) :
    eval (polyMap φ x) p = eval x (aeval φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, polyMap]

/-- Zero sets of polynomials pull back along `F`, on `S`, to zero sets of polynomials. -/
def PullsBackZeros (F : (σ → K) → τ → K) (S : Set (σ → K)) : Prop :=
  ∀ p : MvPolynomial τ K, ∃ q : MvPolynomial σ K, ∀ x ∈ S, eval x q = 0 ↔ eval (F x) p = 0

theorem pullsBackZeros_polyMap (φ : τ → MvPolynomial σ K) (S : Set (σ → K)) :
    PullsBackZeros (polyMap φ) S := fun p => ⟨aeval φ p, fun x _ => by rw [eval_polyMap]⟩

theorem pullsBackZeros_comp (e : τ → σ) (S : Set (σ → K)) :
    PullsBackZeros (fun x => x ∘ e) S := by
  convert pullsBackZeros_polyMap (fun i => (X (e i) : MvPolynomial σ K)) S using 1
  ext x i; simp [polyMap]

theorem pullsBackZeros_ratMap [Finite τ] {num den : τ → MvPolynomial σ K} {S : Set (σ → K)}
    (hS : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) : PullsBackZeros (ratMap num den) S := by
  classical
  have := Fintype.ofFinite τ
  have key : ∀ p : MvPolynomial τ K, ∃ (q : MvPolynomial σ K) (N : ℕ), ∀ x ∈ S,
      eval x q = eval x (∏ i, den i) ^ N * eval (ratMap num den x) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨C a, 0, fun x _ => by simp⟩
    | add p p' hp hp' =>
      obtain ⟨q, N, hq⟩ := hp
      obtain ⟨q', N', hq'⟩ := hp'
      refine ⟨q * (∏ i, den i) ^ N' + q' * (∏ i, den i) ^ N, N + N', fun x hx => ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, hq x hx, hq' x hx, map_add]
      ring
    | mul_X p i hp =>
      obtain ⟨q, N, hq⟩ := hp
      refine ⟨q * (num i * ∏ j ∈ Finset.univ.erase i, den j), N + 1, fun x hx => ?_⟩
      have hi := hS x hx i
      have hprod : eval x (∏ i, den i) =
          eval x (den i) * eval x (∏ j ∈ Finset.univ.erase i, den j) := by
        rw [← map_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [map_mul, map_mul, hq x hx, map_mul, eval_X, pow_succ, ratMap]
      nth_rewrite 3 [hprod]
      field_simp
  intro p
  obtain ⟨q, N, hq⟩ := key p
  refine ⟨q, fun x hx => ?_⟩
  have h0 : eval x (∏ i, den i) ^ N ≠ 0 :=
    pow_ne_zero _ (by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hS x hx i)
  rw [hq x hx, mul_eq_zero, or_iff_right h0]

namespace PullsBackZeros

variable {F : (σ → K) → τ → K} {S U : Set (σ → K)}

theorem mono (hF : PullsBackZeros F S) (h : U ⊆ S) : PullsBackZeros F U := fun p =>
  let ⟨q, hq⟩ := hF p
  ⟨q, fun x hx => hq x (h hx)⟩

/-- The image of an irreducible set is irreducible. -/
theorem isIrred_image (hF : PullsBackZeros F S) (hS : IsIrred S) : IsIrred (F '' S) := by
  refine ⟨fun h => ?_, fun {p p'} h => ?_⟩
  · obtain ⟨x, hx⟩ := hS.nonempty
    have h1 : (1 : MvPolynomial τ K) ∈ vanishingIdeal K (F '' S) := h ▸ Submodule.mem_top
    simpa using mem_vanishingIdeal.1 h1 (F x) ⟨x, hx, rfl⟩
  · obtain ⟨q, hq⟩ := hF p
    obtain ⟨q', hq'⟩ := hF p'
    have hqq : q * q' ∈ vanishingIdeal K S := mem_vanishingIdeal.2 fun x hx => by
      have := mem_vanishingIdeal.1 h (F x) ⟨x, hx, rfl⟩
      rw [map_mul, mul_eq_zero] at this ⊢
      rwa [hq x hx, hq' x hx]
    refine (hS.mem_or_mem hqq).imp (fun h => ?_) fun h => ?_ <;>
      refine mem_vanishingIdeal.2 ?_ <;> rintro _ ⟨x, hx, rfl⟩
    · exact (hq x hx).1 (mem_vanishingIdeal.1 h x hx)
    · exact (hq' x hx).1 (mem_vanishingIdeal.1 h x hx)

/-- A generic condition on the closure of the image is a generic condition on the source. -/
theorem genericIn_preimage (hF : PullsBackZeros F S) {W : Set (τ → K)}
    (hW : GenericIn W (zClosure (F '' S))) : GenericIn (F ⁻¹' W) S := by
  obtain ⟨p, hp, hpW⟩ := hW.of_zClosure
  obtain ⟨q, hq⟩ := hF p
  refine ⟨q, ?_, fun x hx h0 => hpW _ ⟨x, hx, rfl⟩ fun h => h0 ((hq x hx).2 h)⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, h0⟩ := notMem_vanishingIdeal.1 hp
  exact notMem_vanishingIdeal.2 ⟨x, hx, fun h => h0 ((hq x hx).1 h)⟩

/-- Restriction to a dense part of the source does not change the closure of the image. -/
theorem zClosure_image_eq (hF : PullsBackZeros F S) (hUS : U ⊆ S)
    (hU : vanishingIdeal K U = vanishingIdeal K S) : zClosure (F '' U) = zClosure (F '' S) := by
  refine zClosure_eq_iff.2 (le_antisymm (fun p hp => ?_)
    (vanishingIdeal_anti_mono (Set.image_mono hUS)))
  obtain ⟨q, hq⟩ := hF p
  have hqU : q ∈ vanishingIdeal K U := mem_vanishingIdeal.2 fun x hx =>
    (hq x (hUS hx)).2 (mem_vanishingIdeal.1 hp _ ⟨x, hx, rfl⟩)
  rw [hU] at hqU
  refine mem_vanishingIdeal.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hq x hx).1 (mem_vanishingIdeal.1 hqU x hx)

end PullsBackZeros

theorem IsPolyConstructible.preimage_polyMap {T : Set (τ → K)} (hT : IsPolyConstructible T)
    (φ : τ → MvPolynomial σ K) : IsPolyConstructible (polyMap φ ⁻¹' T) := by
  classical
  obtain ⟨A, rfl⟩ := hT
  rw [Set.preimage_iUnion₂]
  refine biUnion A fun a _ => ?_
  convert of_basicSet (a.1.image (aeval φ)) (aeval φ a.2) using 1
  ext x
  simp [basicSet, eval_polyMap]

/-- Preimages under coordinate projections. -/
theorem IsPolyConstructible.preimage_comp {T : Set (τ → K)} (hT : IsPolyConstructible T)
    (e : τ → σ) : IsPolyConstructible {x : σ → K | x ∘ e ∈ T} := by
  convert hT.preimage_polyMap (fun i => (X (e i) : MvPolynomial σ K)) using 1
  ext x
  have : polyMap (fun i => (X (e i) : MvPolynomial σ K)) x = x ∘ e := by ext i; simp [polyMap]
  simp [this]

/-! ### Constructible images -/

section Image

variable [IsAlgClosed K] [Finite σ]

/-- A prime ideal lying over the closed point `y` and not containing `f` can be replaced by a
closed point `x` over `y` with `f x ≠ 0`. -/
theorem exists_point_of_comap_eq (φ : τ → MvPolynomial σ K) (P : Ideal (MvPolynomial σ K))
    [P.IsPrime] {y : τ → K}
    (hy : P.comap (aeval φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) = vanishingIdeal K {y})
    {f : MvPolynomial σ K} (hf : f ∉ P) :
    ∃ x, (∀ g ∈ P, eval x g = 0) ∧ eval x f ≠ 0 ∧ polyMap φ x = y := by
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) P] at hf
  obtain ⟨x, hx, hfx⟩ := notMem_vanishingIdeal.1 hf
  have hx' : ∀ g ∈ P, eval x g = 0 := fun g hg => by
    simpa [aeval_eq_eval] using mem_zeroLocus_iff.1 hx g hg
  refine ⟨x, hx', hfx, funext fun i => ?_⟩
  have hi : (X i - C (y i) : MvPolynomial τ K) ∈ vanishingIdeal K {y} :=
    mem_vanishingIdeal.2 fun z hz => by rw [Set.mem_singleton_iff.1 hz]; simp
  rw [← hy, Ideal.mem_comap] at hi
  have := hx' _ hi
  simpa [polyMap, sub_eq_zero] using this

variable [Finite τ]

/-- **Chevalley's theorem on points**, for polynomial maps. -/
theorem IsPolyConstructible.image_polyMap {S : Set (σ → K)} (hS : IsPolyConstructible S)
    (φ : τ → MvPolynomial σ K) : IsPolyConstructible (polyMap φ '' S) := by
  classical
  obtain ⟨A, rfl⟩ := hS
  rw [Set.image_iUnion₂]
  refine biUnion A fun a _ => ?_
  obtain ⟨G, f⟩ := a
  let ψ : MvPolynomial τ K →+* MvPolynomial σ K := (aeval φ).toRingHom
  have hψ : ψ.FinitePresentation := by
    refine RingHom.FinitePresentation.of_finiteType.1
      (RingHom.FiniteType.of_comp_finiteType (f := (C : K →+* MvPolynomial τ K)) ?_)
    have : ψ.comp C = algebraMap K (MvPolynomial σ K) := (aeval φ).comp_algebraMap
    rw [this]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  let D : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ K) :=
    {⟨f, G.card, fun i => (G.equivFin.symm i).1⟩}
  obtain ⟨E, hE⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2
    (PrimeSpectrum.isConstructible_comap_image hψ D.isConstructible_toSet)
  have hD : ∀ P : PrimeSpectrum (MvPolynomial σ K),
      P ∈ D.toSet ↔ (∀ g ∈ G, g ∈ P.asIdeal) ∧ f ∉ P.asIdeal := by
    intro P
    have : Set.range (fun i => (G.equivFin.symm i).1) = (G : Set (MvPolynomial σ K)) := by
      ext g
      exact ⟨by rintro ⟨i, rfl⟩; exact (G.equivFin.symm i).2,
        fun hg => ⟨G.equivFin ⟨g, hg⟩, by simp⟩⟩
    simp [D, PrimeSpectrum.ConstructibleSetData.toSet,
      PrimeSpectrum.BasicConstructibleSetData.toSet, this, PrimeSpectrum.mem_zeroLocus,
      Set.subset_def]
  have himage : polyMap φ '' basicSet G f = pointToPoint (k := K) ⁻¹' E.toSet := by
    rw [hE]
    ext y
    constructor
    · rintro ⟨x, ⟨hG, hf⟩, rfl⟩
      refine ⟨pointToPoint x, (hD _).2 ⟨fun g hg => ?_, fun h => hf ?_⟩, ?_⟩
      · exact mem_vanishingIdeal.2 fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hG g hg
      · exact mem_vanishingIdeal.1 h x rfl
      · refine PrimeSpectrum.ext (Ideal.ext fun p => ?_)
        change aeval φ p ∈ vanishingIdeal K {x} ↔ p ∈ vanishingIdeal K {polyMap φ x}
        simp [aeval_eq_eval, eval_polyMap]
    · rintro ⟨P, hP, hPy⟩
      obtain ⟨hG, hf⟩ := (hD P).1 hP
      obtain ⟨x, hx, hfx, rfl⟩ := exists_point_of_comap_eq φ P.asIdeal (y := y)
        (congrArg PrimeSpectrum.asIdeal hPy) hf
      exact ⟨x, ⟨fun g hg => hx g (hG g hg), hfx⟩, rfl⟩
  rw [himage, PrimeSpectrum.ConstructibleSetData.toSet, Set.preimage_iUnion₂]
  refine biUnion E fun c _ => ?_
  convert of_basicSet (Finset.univ.image c.g) c.f using 1
  ext y
  have hmem : ∀ p, p ∈ (pointToPoint (k := K) y).asIdeal ↔ eval y p = 0 := fun p => by
    change p ∈ vanishingIdeal K {y} ↔ _
    simp [aeval_eq_eval]
  simp [PrimeSpectrum.BasicConstructibleSetData.toSet, PrimeSpectrum.mem_zeroLocus,
    Set.range_subset_iff, basicSet, hmem]

/-- The image of a constructible set under a coordinate projection is constructible. The
coordinates `e i` are kept, for instance `e = Sum.inl`. -/
theorem IsPolyConstructible.image_comp {S : Set (σ → K)} (hS : IsPolyConstructible S)
    (e : τ → σ) : IsPolyConstructible ((fun x : σ → K => x ∘ e) '' S) := by
  convert hS.image_polyMap (fun i => (X (e i) : MvPolynomial σ K)) using 2
  ext; simp [polyMap]

/-- Elimination of the variables `σ` from a constructible condition. -/
theorem IsPolyConstructible.setOf_exists {S : Set (τ ⊕ σ → K)} (hS : IsPolyConstructible S) :
    IsPolyConstructible {y : τ → K | ∃ x : σ → K, Sum.elim y x ∈ S} := by
  convert hS.image_comp (Sum.inl : τ → τ ⊕ σ) using 1
  ext y
  constructor
  · rintro ⟨x, hx⟩; exact ⟨_, hx, by ext i; simp⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨z ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩

/-- Chevalley's theorem on points, for maps with denominators which do not vanish on the source.
The image is the projection of the graph. -/
theorem IsPolyConstructible.image_ratMap {S : Set (σ → K)} (hS : IsPolyConstructible S)
    {num den : τ → MvPolynomial σ K} (hden : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) :
    IsPolyConstructible (ratMap num den '' S) := by
  have hgraph : IsPolyConstructible ({z : τ ⊕ σ → K | z ∘ Sum.inr ∈ S} ∩
      ⋂ i, {z | eval z (rename Sum.inr (den i) * X (Sum.inl i) - rename Sum.inr (num i)) = 0}) :=
    (hS.preimage_comp Sum.inr).inter (iInter fun i => setOf_eq_zero _)
  convert hgraph.setOf_exists using 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, map_sub, map_mul,
    eval_rename, eval_X, Sum.elim_comp_inr, Sum.elim_inl, sub_eq_zero]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [ratMap, div_eq_iff (hden x hx i), mul_comm (y i), eq_comm]

end Image

/-! ### Open subsets of closures -/

/-- A constructible set which is dense in an irreducible set `V` is generic in `V`. -/
theorem IsPolyConstructible.genericIn_of_dense {E V : Set (σ → K)} (hE : IsPolyConstructible E)
    (hV : IsIrred V) (hEV : vanishingIdeal K (E ∩ V) = vanishingIdeal K V) : GenericIn E V := by
  classical
  obtain ⟨A, rfl⟩ := hE
  by_contra hgen
  -- every branch satisfies on `V` an equation which is not an identity on `V`
  have hbranch : ∀ a ∈ A, ∃ p, p ∉ vanishingIdeal K V ∧
      ∀ x ∈ V, x ∈ basicSet a.1 a.2 → eval x p = 0 := by
    intro a ha
    by_cases hG : ∀ g ∈ a.1, g ∈ vanishingIdeal K V
    · by_cases hf : a.2 ∈ vanishingIdeal K V
      · exact ⟨1, (Ideal.ne_top_iff_one _).1 hV.ne_top,
          fun x hx hxa => absurd (mem_vanishingIdeal.1 hf x hx) hxa.2⟩
      · refine absurd ⟨a.2, hf, fun x hx h0 => Set.mem_iUnion₂.2 ⟨a, ha, ?_, h0⟩⟩ hgen
        exact fun g hg => mem_vanishingIdeal.1 (hG g hg) x hx
    · push Not at hG
      obtain ⟨g, hg, hgV⟩ := hG
      exact ⟨g, hgV, fun x _ hxa => hxa.1 g hg⟩
  choose! p hp hpA using hbranch
  have hprod : ∏ a ∈ A, p a ∈ vanishingIdeal K V := by
    rw [← hEV]
    refine mem_vanishingIdeal.2 fun x hx => ?_
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 hx.1
    rw [map_prod]
    exact Finset.prod_eq_zero ha (hpA a ha x hx.2 hxa)
  obtain ⟨a, ha, h⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hV)).1 hprod
  exact hp a ha h

/-- A constructible set with irreducible closure contains a nonempty relatively open subset of
its closure. -/
theorem IsPolyConstructible.genericIn_zClosure {S : Set (σ → K)} (hS : IsPolyConstructible S)
    (hirr : IsIrred S) : GenericIn S (zClosure S) :=
  hS.genericIn_of_dense (isIrred_zClosure.2 hirr) (by
    rw [Set.inter_eq_left.2 (subset_zClosure S), vanishingIdeal_zClosure])

/-- On an irreducible set a constructible condition holds generically or fails generically. -/
theorem IsPolyConstructible.genericIn_or_compl {E V : Set (σ → K)} (hE : IsPolyConstructible E)
    (hV : IsIrred V) : GenericIn E V ∨ GenericIn Eᶜ V := by
  by_cases h : vanishingIdeal K (E ∩ V) = vanishingIdeal K V
  · exact .inl (hE.genericIn_of_dense hV h)
  · obtain ⟨p, hp, hpV⟩ := IsConcreteLE.not_le_iff_exists.1 fun hle =>
      h (le_antisymm hle (vanishingIdeal_anti_mono Set.inter_subset_right))
    exact .inr ⟨p, hpV, fun x hx h0 hxE => h0 (mem_vanishingIdeal.1 hp x ⟨hxE, hx⟩)⟩

section GenericImage

variable [IsAlgClosed K] [Finite σ] [Finite τ] {S U : Set (σ → K)}
  {num den : τ → MvPolynomial σ K}

/-- Let `S` be constructible and irreducible, and let `U` be generic in `S`. Then the image of
the part `U ∩ S` contains a nonempty relatively open subset of the closure of the image of `S`. -/
theorem IsPolyConstructible.genericIn_zClosure_image (hS : IsPolyConstructible S)
    (hirr : IsIrred S) (hden : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) (hU : GenericIn U S) :
    GenericIn (ratMap num den '' (U ∩ S)) (zClosure (ratMap num den '' S)) := by
  obtain ⟨h, hh, hhU⟩ := hU
  have hF := pullsBackZeros_ratMap (num := num) hden
  have hgen : GenericIn {x | eval x h ≠ 0} S := .of_notMem hh
  have hsub : {x | eval x h ≠ 0} ∩ S ⊆ S := Set.inter_subset_right
  have hcon := ((setOf_ne_zero h).inter hS).image_ratMap (num := num) (den := den)
    fun x hx => hden x hx.2
  have := hcon.genericIn_zClosure ((hF.mono hsub).isIrred_image (hgen.isIrred_inter hirr))
  rw [hF.zClosure_image_eq hsub (hgen.vanishingIdeal_inter hirr)] at this
  refine this.mono ?_
  rintro _ ⟨⟨x, hx, rfl⟩, -⟩
  exact ⟨x, ⟨hhU x hx.2 hx.1, hx.2⟩, rfl⟩

/-- The same statement for polynomial maps. -/
theorem IsPolyConstructible.genericIn_zClosure_image_polyMap (hS : IsPolyConstructible S)
    (hirr : IsIrred S) (φ : τ → MvPolynomial σ K) (hU : GenericIn U S) :
    GenericIn (polyMap φ '' (U ∩ S)) (zClosure (polyMap φ '' S)) := by
  have : polyMap φ = ratMap φ fun _ => 1 := by ext x; simp [polyMap, ratMap]
  rw [this]
  exact hS.genericIn_zClosure_image hirr (by simp) hU

/-- The same statement for coordinate projections. -/
theorem IsPolyConstructible.genericIn_zClosure_image_comp (hS : IsPolyConstructible S)
    (hirr : IsIrred S) (e : τ → σ) (hU : GenericIn U S) :
    GenericIn ((fun x : σ → K => x ∘ e) '' (U ∩ S))
      (zClosure ((fun x : σ → K => x ∘ e) '' S)) := by
  have : (fun x : σ → K => x ∘ e) = polyMap fun i => (X (e i) : MvPolynomial σ K) := by
    ext x i; simp [polyMap]
  rw [this]
  exact hS.genericIn_zClosure_image_polyMap hirr _ hU

end GenericImage

/-! ### Comparison with the Zariski topology -/

variable (σ K) in
/-- The Zariski topology on points, induced from the prime spectrum. It is not an instance. -/
@[instance_reducible]
noncomputable def zariskiTopology : TopologicalSpace (σ → K) :=
  .induced (pointToPoint (k := K)) inferInstance

/-- `zClosure` is the closure in the Zariski topology. -/
theorem zClosure_eq_closure (S : Set (σ → K)) :
    zClosure S = @closure _ (zariskiTopology σ K) S := by
  let := zariskiTopology σ K
  have hi : Topology.IsInducing (pointToPoint (k := K) (K := K) (σ := σ)) := ⟨rfl⟩
  rw [hi.closure_eq_preimage_closure_image, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    vanishingIdeal_pointToPoint]
  ext x
  rw [mem_zClosure, Set.mem_preimage, PrimeSpectrum.mem_zeroLocus]
  refine forall₂_congr fun p _ => ?_
  change _ ↔ p ∈ vanishingIdeal K {x}
  simp [aeval_eq_eval]

theorem isClosed_iff {S : Set (σ → K)} :
    @IsClosed _ (zariskiTopology σ K) S ↔ zClosure S = S := by
  let := zariskiTopology σ K
  rw [zClosure_eq_closure, closure_eq_iff_isClosed]

theorem isOpen_setOf_ne_zero (h : MvPolynomial σ K) :
    @IsOpen _ (zariskiTopology σ K) {x | eval x h ≠ 0} := by
  let := zariskiTopology σ K
  rw [← isClosed_compl_iff, isClosed_iff]
  refine (subset_zClosure _).antisymm' fun x hx => ?_
  have := mem_zClosure.1 hx h (mem_vanishingIdeal.2 fun y hy => by simpa using hy)
  simpa using this

/-- Principal open sets form a basis of the Zariski topology. -/
theorem exists_ne_zero_of_isOpen {O : Set (σ → K)} (hO : @IsOpen _ (zariskiTopology σ K) O)
    {x : σ → K} (hx : x ∈ O) : ∃ h, eval x h ≠ 0 ∧ ∀ y, eval y h ≠ 0 → y ∈ O := by
  let := zariskiTopology σ K
  have hc : zClosure Oᶜ = Oᶜ := isClosed_iff.1 hO.isClosed_compl
  have hx' : x ∉ zClosure Oᶜ := by rw [hc]; exact fun h => h hx
  rw [mem_zClosure] at hx'
  push Not at hx'
  obtain ⟨h, hh, h0⟩ := hx'
  exact ⟨h, h0, fun y hy => by_contra fun hyO => hy (mem_vanishingIdeal.1 hh y hyO)⟩

/-- `GenericIn U V` says that `U` contains a nonempty relatively open subset of `V`. -/
theorem genericIn_iff {U V : Set (σ → K)} : GenericIn U V ↔
    ∃ O, @IsOpen _ (zariskiTopology σ K) O ∧ (V ∩ O).Nonempty ∧ V ∩ O ⊆ U := by
  constructor
  · rintro ⟨h, hh, hhU⟩
    exact ⟨_, isOpen_setOf_ne_zero h, notMem_vanishingIdeal.1 hh, fun x hx => hhU x hx.1 hx.2⟩
  · rintro ⟨O, hO, ⟨x, hxV, hxO⟩, hU⟩
    obtain ⟨h, h0, hh⟩ := exists_ne_zero_of_isOpen hO hxO
    exact ⟨h, notMem_vanishingIdeal.2 ⟨x, hxV, h0⟩, fun y hy hy0 => hU ⟨hy, hh y hy0⟩⟩

/-- `IsIrred` is irreducibility in the Zariski topology. -/
theorem isIrred_iff {S : Set (σ → K)} :
    IsIrred S ↔ @IsIrreducible _ (zariskiTopology σ K) S := by
  let := zariskiTopology σ K
  constructor
  · intro h
    refine ⟨h.nonempty, fun u v hu hv hSu hSv => ?_⟩
    have hu' : GenericIn u S := genericIn_iff.2 ⟨u, hu, hSu, Set.inter_subset_right⟩
    have hv' : GenericIn v S := genericIn_iff.2 ⟨v, hv, hSv, Set.inter_subset_right⟩
    rw [Set.inter_comm]
    exact (hu'.inter h hv').nonempty
  · intro h
    refine ⟨fun htop => ?_, fun {p q} hpq => ?_⟩
    · obtain ⟨x, hx⟩ := h.1
      have h1 : (1 : MvPolynomial σ K) ∈ vanishingIdeal K S := htop ▸ Submodule.mem_top
      simpa using mem_vanishingIdeal.1 h1 x hx
    · by_contra hne
      rw [not_or] at hne
      obtain ⟨x, hx, hpx, hqx⟩ := h.2 _ _ (isOpen_setOf_ne_zero p) (isOpen_setOf_ne_zero q)
        (notMem_vanishingIdeal.1 hne.1) (notMem_vanishingIdeal.1 hne.2)
      have := mem_vanishingIdeal.1 hpq x hx
      rw [map_mul] at this
      exact mul_ne_zero hpx hqx this

/-- `IsPolyConstructible` is constructibility in the Zariski topology. -/
theorem isPolyConstructible_iff [Finite σ] {S : Set (σ → K)} :
    IsPolyConstructible S ↔ @IsConstructible _ (zariskiTopology σ K) S := by
  let := zariskiTopology σ K
  have hi : Topology.IsInducing (pointToPoint (k := K) (K := K) (σ := σ)) := ⟨rfl⟩
  have hN : TopologicalSpace.NoetherianSpace (σ → K) := hi.noetherianSpace
  have hopen : ∀ {O : Set (σ → K)}, IsOpen O → IsConstructible O := fun hO =>
    IsRetrocompact.isConstructible hO fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _
  constructor
  · rintro ⟨A, rfl⟩
    refine IsConstructible.biUnion A.finite_toSet fun a _ => ?_
    have : basicSet a.1 a.2 = (⋂ g ∈ a.1, {x | eval x g ≠ 0}ᶜ) ∩ {x | eval x a.2 ≠ 0} := by
      ext x; simp [basicSet]
    rw [this]
    exact (IsConstructible.biInter a.1.finite_toSet fun g _ =>
      (hopen (isOpen_setOf_ne_zero g)).compl).inter (hopen (isOpen_setOf_ne_zero a.2))
  · intro h
    induction h using IsConstructible.empty_union_induction with
    | open_retrocompact O hO _ =>
      have := (IsPolyConstructible.of_zClosure Oᶜ).compl
      rwa [isClosed_iff.1 hO.isClosed_compl, compl_compl] at this
    | union s _ t _ hs ht => exact hs.union ht
    | compl s _ hs => exact hs.compl

end Zariski

end Unlabeled
