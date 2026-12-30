module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Interval.Set.Infinite

/-!
# Open boxes and complex Zariski density (§4)

Extracts products of infinite sets from nonempty Euclidean-open subsets of `σ → ℝ` and `σ → ℂ`,
and applies `MvPolynomial.funext_set` to characterize vanishing of complex and real polynomials.

* `ofRealPi`: coordinatewise complexification `(σ → ℝ) → (σ → ℂ)`.
* `exists_open_pi_subset`, `exists_Ioo_pi_subset_real`, `exists_infinite_pi_subset_real`,
  `exists_infinite_pi_subset_complex`: open-box extraction from Euclidean-open sets.
* `eq_zero_of_eval_eq_zero_on_open_complex`, `eq_zero_of_eval_ofRealPi_eq_zero_on_open`,
  `eq_zero_of_eval_eq_zero_on_open_real`: polynomial vanishing from nonempty Euclidean-open sets.
* `exists_forall_eval_ofRealPi_ne_zero`, `exists_forall_eval_ne_zero_complex`,
  `exists_forall_eval_ne_zero_real`, and Euclidean openness/density corollaries: simultaneous
  avoidance of finitely many nonzero polynomial conditions.

Quotient-level applications belong to `Unlabeled.Real` (Real).
-/

@[expose] public section

open MvPolynomial Set

namespace Unlabeled

namespace OpenBox

variable {σ : Type*}

/-! ### Complexification of real coordinates -/

/-- Coordinatewise complexification of a real point `σ → ℝ` into `σ → ℂ`. -/
def ofRealPi (x : σ → ℝ) : σ → ℂ := fun i => (x i : ℂ)

@[simp]
theorem ofRealPi_apply (x : σ → ℝ) (i : σ) : ofRealPi x i = (x i : ℂ) := rfl

theorem ofRealPi_injective : Function.Injective (ofRealPi (σ := σ)) := by
  intro x y h
  funext i
  exact Complex.ofReal_injective (congrFun h i)

theorem continuous_ofRealPi : Continuous (ofRealPi (σ := σ)) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

theorem isOpen_preimage_ofRealPi {U : Set (σ → ℂ)} (hU : IsOpen U) :
    IsOpen (ofRealPi ⁻¹' U) :=
  hU.preimage continuous_ofRealPi

theorem image_ofRealPi_pi (s : σ → Set ℝ) :
    ofRealPi '' Set.pi Set.univ s = Set.pi Set.univ (fun i => Complex.ofReal '' s i) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩ i _
    exact ⟨x i, hx i (mem_univ i), rfl⟩
  · intro hz
    choose x hx hxz using fun i => hz i (mem_univ i)
    refine ⟨x, fun i _ => hx i, ?_⟩
    funext i
    exact hxz i

theorem eval_map_ofRealPi (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    MvPolynomial.eval (ofRealPi x) (MvPolynomial.map Complex.ofRealHom p) =
      (MvPolynomial.eval x p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem eval_map_ofRealPi_eq_zero_iff (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    MvPolynomial.eval (ofRealPi x) (MvPolynomial.map Complex.ofRealHom p) = 0 ↔
      MvPolynomial.eval x p = 0 := by
  rw [eval_map_ofRealPi, Complex.ofReal_eq_zero]

/-! ### Continuity of polynomial evaluation -/

theorem continuous_eval {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (p : MvPolynomial σ R) : Continuous (fun x : σ → R => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

theorem continuous_eval_ofRealPi (p : MvPolynomial σ ℂ) :
    Continuous (fun x : σ → ℝ => MvPolynomial.eval (ofRealPi x) p) :=
  (continuous_eval p).comp continuous_ofRealPi

theorem isOpen_setOf_eval_ne_zero {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] (p : MvPolynomial σ R) :
    IsOpen {x : σ → R | MvPolynomial.eval x p ≠ 0} :=
  isOpen_ne.preimage (continuous_eval p)

theorem isOpen_setOf_eval_ofRealPi_ne_zero (p : MvPolynomial σ ℂ) :
    IsOpen {x : σ → ℝ | MvPolynomial.eval (ofRealPi x) p ≠ 0} :=
  isOpen_ne.preimage (continuous_eval_ofRealPi p)

theorem isClosed_setOf_eval_eq_zero {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] (p : MvPolynomial σ R) :
    IsClosed {x : σ → R | MvPolynomial.eval x p = 0} :=
  isClosed_singleton.preimage (continuous_eval p)

theorem isClosed_setOf_eval_ofRealPi_eq_zero (p : MvPolynomial σ ℂ) :
    IsClosed {x : σ → ℝ | MvPolynomial.eval (ofRealPi x) p = 0} :=
  isClosed_singleton.preimage (continuous_eval_ofRealPi p)

/-! ### Open boxes with infinite sides -/

theorem infinite_of_isOpen_real {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) : s.Infinite := by
  rcases hne with ⟨x, hx⟩
  rcases Metric.isOpen_iff.mp hs x hx with ⟨r, hr, hball⟩
  rw [Real.ball_eq_Ioo] at hball
  exact (Set.Ioo_infinite (by linarith)).mono hball

theorem infinite_of_isOpen_complex {s : Set ℂ} (hs : IsOpen s) (hne : s.Nonempty) : s.Infinite := by
  rcases hne with ⟨z, hz⟩
  let f : ℝ → ℂ := fun t => z + (t : ℂ)
  have hf_cont : Continuous f := continuous_const.add Complex.continuous_ofReal
  have hf_inj : Function.Injective f := fun t₁ t₂ h =>
    Complex.ofReal_injective (add_left_cancel h)
  have hpre_open : IsOpen (f ⁻¹' s) := hs.preimage hf_cont
  have hpre_ne : (f ⁻¹' s).Nonempty := ⟨0, by simpa [f] using hz⟩
  have hinf : (f '' (f ⁻¹' s)).Infinite :=
    (infinite_of_isOpen_real hpre_open hpre_ne).image hf_inj.injOn
  exact hinf.mono (image_preimage_subset f s)

/-- Every point of a Euclidean-open set in `σ → K` lies in a product of open sets contained in it. -/
theorem exists_open_pi_subset {K : Type*} [TopologicalSpace K] {U : Set (σ → K)} {x : σ → K}
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ s : σ → Set K, (∀ i, IsOpen (s i)) ∧ (∀ i, x i ∈ s i) ∧ Set.pi Set.univ s ⊆ U := by
  classical
  rcases isOpen_pi_iff.mp hU x hx with ⟨I, u, hu, hIU⟩
  refine ⟨fun i => if i ∈ I then u i else Set.univ, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ I
    · simpa [hi] using (hu i hi).1
    · simp [hi]
  · intro i
    by_cases hi : i ∈ I
    · simpa [hi] using (hu i hi).2
    · simp [hi]
  · intro y hy
    refine hIU fun i hi => ?_
    have hyi := hy i (mem_univ i)
    have hi' : i ∈ I := Finset.mem_coe.mp hi
    simpa [hi'] using hyi

/-- Every point of a Euclidean-open set in `σ → ℝ` lies in a product of open intervals `Ioo (a i) (b i)`
contained in it. -/
theorem exists_Ioo_pi_subset_real {U : Set (σ → ℝ)} {x : σ → ℝ}
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ a b : σ → ℝ, (∀ i, x i ∈ Set.Ioo (a i) (b i)) ∧
      Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)) ⊆ U := by
  rcases exists_open_pi_subset hU hx with ⟨s, hs_open, hs_mem, hs_sub⟩
  choose r hr_pos hr_ball using fun i => Metric.isOpen_iff.mp (hs_open i) (x i) (hs_mem i)
  refine ⟨fun i => x i - r i, fun i => x i + r i, fun i => ⟨by linarith [hr_pos i], by linarith [hr_pos i]⟩, ?_⟩
  intro y hy
  refine hs_sub fun i _ => hr_ball i ?_
  rw [Real.ball_eq_Ioo]
  exact hy i (mem_univ i)

theorem exists_infinite_pi_subset_real {U : Set (σ → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ s : σ → Set ℝ, (∀ i, (s i).Infinite) ∧ Set.pi Set.univ s ⊆ U := by
  rcases hne with ⟨x, hx⟩
  rcases exists_open_pi_subset hU hx with ⟨s, hs_open, hs_mem, hs_sub⟩
  exact ⟨s, fun i => infinite_of_isOpen_real (hs_open i) ⟨x i, hs_mem i⟩, hs_sub⟩

theorem exists_infinite_pi_subset_complex {U : Set (σ → ℂ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ s : σ → Set ℂ, (∀ i, (s i).Infinite) ∧ Set.pi Set.univ s ⊆ U := by
  rcases hne with ⟨x, hx⟩
  rcases exists_open_pi_subset hU hx with ⟨s, hs_open, hs_mem, hs_sub⟩
  exact ⟨s, fun i => infinite_of_isOpen_complex (hs_open i) ⟨x i, hs_mem i⟩, hs_sub⟩

theorem exists_infinite_real_box_subset_complex {U : Set (σ → ℂ)} {x : σ → ℝ}
    (hU : IsOpen U) (hx : ofRealPi x ∈ U) :
    ∃ s : σ → Set ℝ, (∀ i, IsOpen (s i)) ∧ (∀ i, x i ∈ s i) ∧ (∀ i, (s i).Infinite) ∧
      ofRealPi '' Set.pi Set.univ s ⊆ U := by
  rcases exists_open_pi_subset (isOpen_preimage_ofRealPi hU) hx with ⟨s, hs_open, hs_mem, hs_sub⟩
  refine ⟨s, hs_open, hs_mem, fun i => infinite_of_isOpen_real (hs_open i) ⟨x i, hs_mem i⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hs_sub hy

/-! ### Vanishing of polynomials via `MvPolynomial.funext_set` -/

theorem eq_zero_of_eval_eq_zero_on_open_complex {U : Set (σ → ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty) {p : MvPolynomial σ ℂ}
    (hp : ∀ x ∈ U, MvPolynomial.eval x p = 0) : p = 0 := by
  rcases exists_infinite_pi_subset_complex hU hne with ⟨s, hs_inf, hs_sub⟩
  refine MvPolynomial.funext_set s hs_inf fun x hx => ?_
  rw [map_zero]
  exact hp x (hs_sub hx)

theorem eq_of_eval_eq_on_open_complex {U : Set (σ → ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty) {p q : MvPolynomial σ ℂ}
    (hpq : ∀ x ∈ U, MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_eq_zero_on_open_complex hU hne fun x hx => ?_
  rw [map_sub, hpq x hx, sub_self]

theorem eq_zero_of_eval_eq_zero_of_open_subset_complex {S U : Set (σ → ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty) (hUS : U ⊆ S) {p : MvPolynomial σ ℂ}
    (hp : ∀ x ∈ S, MvPolynomial.eval x p = 0) : p = 0 :=
  eq_zero_of_eval_eq_zero_on_open_complex hU hne fun x hx => hp x (hUS hx)

/-- A complex polynomial vanishing on the complexification of a nonempty Euclidean-open real set
is identically zero. -/
theorem eq_zero_of_eval_ofRealPi_eq_zero_on_open {U : Set (σ → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) {p : MvPolynomial σ ℂ}
    (hp : ∀ x ∈ U, MvPolynomial.eval (ofRealPi x) p = 0) : p = 0 := by
  rcases exists_infinite_pi_subset_real hU hne with ⟨s, hs_inf, hs_sub⟩
  have hs_inf_C : ∀ i, (Complex.ofReal '' s i).Infinite :=
    fun i => (hs_inf i).image Complex.ofReal_injective.injOn
  refine MvPolynomial.funext_set (fun i => Complex.ofReal '' s i) hs_inf_C fun z hz => ?_
  rw [← image_ofRealPi_pi] at hz
  rcases hz with ⟨x, hx, rfl⟩
  rw [map_zero]
  exact hp x (hs_sub hx)

theorem eq_of_eval_ofRealPi_eq_on_open {U : Set (σ → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) {p q : MvPolynomial σ ℂ}
    (hpq : ∀ x ∈ U, MvPolynomial.eval (ofRealPi x) p = MvPolynomial.eval (ofRealPi x) q) :
    p = q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_ofRealPi_eq_zero_on_open hU hne fun x hx => ?_
  rw [map_sub, hpq x hx, sub_self]

theorem eq_zero_of_eval_eq_zero_of_image_ofRealPi_subset {S : Set (σ → ℂ)} {U : Set (σ → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (hUS : ofRealPi '' U ⊆ S) {p : MvPolynomial σ ℂ}
    (hp : ∀ z ∈ S, MvPolynomial.eval z p = 0) : p = 0 :=
  eq_zero_of_eval_ofRealPi_eq_zero_on_open hU hne fun x hx => hp _ (hUS ⟨x, hx, rfl⟩)

theorem eq_zero_of_eval_eq_zero_on_open_real {U : Set (σ → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) {p : MvPolynomial σ ℝ}
    (hp : ∀ x ∈ U, MvPolynomial.eval x p = 0) : p = 0 := by
  rcases exists_infinite_pi_subset_real hU hne with ⟨s, hs_inf, hs_sub⟩
  refine MvPolynomial.funext_set s hs_inf fun x hx => ?_
  rw [map_zero]
  exact hp x (hs_sub hx)

theorem eq_of_eval_eq_on_open_real {U : Set (σ → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) {p q : MvPolynomial σ ℝ}
    (hpq : ∀ x ∈ U, MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_eq_zero_on_open_real hU hne fun x hx => ?_
  rw [map_sub, hpq x hx, sub_self]

/-- If the image of a map `g : X → (σ → ℂ)` on `S` contains a nonempty Euclidean-open set,
no nonzero complex polynomial vanishes on `g '' S`. -/
theorem eq_zero_of_eval_comp_eq_zero_of_open_subset_image {X : Type*} {g : X → σ → ℂ}
    {S : Set X} {U : Set (σ → ℂ)} (hU : IsOpen U) (hne : U.Nonempty) (hUsub : U ⊆ g '' S)
    {p : MvPolynomial σ ℂ} (hp : ∀ x ∈ S, MvPolynomial.eval (g x) p = 0) : p = 0 := by
  refine eq_zero_of_eval_eq_zero_of_open_subset_complex hU hne hUsub ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hp x hx

/-- Real-open variant of `eq_zero_of_eval_comp_eq_zero_of_open_subset_image`. -/
theorem eq_zero_of_eval_comp_eq_zero_of_ofRealPi_subset_image {X : Type*} {g : X → σ → ℂ}
    {S : Set X} {U : Set (σ → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hUsub : ofRealPi '' U ⊆ g '' S) {p : MvPolynomial σ ℂ}
    (hp : ∀ x ∈ S, MvPolynomial.eval (g x) p = 0) : p = 0 := by
  refine eq_zero_of_eval_eq_zero_of_image_ofRealPi_subset hU hne hUsub ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hp x hx

/-! ### Simultaneous avoidance of finitely many nonzero conditions -/

theorem exists_eval_ne_zero_of_open_complex {U : Set (σ → ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty) {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    ∃ x ∈ U, MvPolynomial.eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (eq_zero_of_eval_eq_zero_on_open_complex hU hne h)

theorem exists_eval_ofRealPi_ne_zero_of_open {U : Set (σ → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    ∃ x ∈ U, MvPolynomial.eval (ofRealPi x) p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (eq_zero_of_eval_ofRealPi_eq_zero_on_open hU hne h)

theorem exists_eval_ne_zero_of_open_real {U : Set (σ → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) {p : MvPolynomial σ ℝ} (hp : p ≠ 0) :
    ∃ x ∈ U, MvPolynomial.eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (eq_zero_of_eval_eq_zero_on_open_real hU hne h)

theorem exists_forall_eval_ofRealPi_ne_zero_finset {U : Set (σ → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (F : Finset (MvPolynomial σ ℂ))
    (hF : ∀ p ∈ F, p ≠ 0) :
    ∃ x ∈ U, ∀ p ∈ F, MvPolynomial.eval (ofRealPi x) p ≠ 0 := by
  have hprod : (∏ p ∈ F, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hF
  rcases exists_eval_ofRealPi_ne_zero_of_open hU hne hprod with ⟨x, hx, hne_prod⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hne_prod
  exact ⟨x, hx, hne_prod⟩

theorem exists_forall_eval_ofRealPi_ne_zero {ι : Type*} [Finite ι] {U : Set (σ → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (P : ι → MvPolynomial σ ℂ)
    (hP : ∀ i, P i ≠ 0) :
    ∃ x ∈ U, ∀ i, MvPolynomial.eval (ofRealPi x) (P i) ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rcases exists_forall_eval_ofRealPi_ne_zero_finset hU hne (Finset.univ.image P)
    (by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact hP i) with ⟨x, hx, hne_all⟩
  exact ⟨x, hx, fun i => hne_all (P i) (Finset.mem_image_of_mem P (Finset.mem_univ i))⟩

theorem isOpen_inter_setOf_forall_eval_ofRealPi_ne_zero {ι : Type*} [Finite ι]
    {U : Set (σ → ℝ)} (hU : IsOpen U) (P : ι → MvPolynomial σ ℂ) :
    IsOpen {x ∈ U | ∀ i, MvPolynomial.eval (ofRealPi x) (P i) ≠ 0} := by
  have hEq : {x ∈ U | ∀ i, MvPolynomial.eval (ofRealPi x) (P i) ≠ 0} =
      U ∩ ⋂ i, {x : σ → ℝ | MvPolynomial.eval (ofRealPi x) (P i) ≠ 0} := by
    ext x
    simp
  rw [hEq]
  exact hU.inter (isOpen_iInter_of_finite fun i => isOpen_setOf_eval_ofRealPi_ne_zero (P i))

theorem nonempty_inter_setOf_forall_eval_ofRealPi_ne_zero {ι : Type*} [Finite ι]
    {U : Set (σ → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (P : ι → MvPolynomial σ ℂ)
    (hP : ∀ i, P i ≠ 0) :
    {x ∈ U | ∀ i, MvPolynomial.eval (ofRealPi x) (P i) ≠ 0}.Nonempty :=
  exists_forall_eval_ofRealPi_ne_zero hU hne P hP

theorem dense_setOf_forall_eval_ofRealPi_ne_zero {ι : Type*} [Finite ι]
    (P : ι → MvPolynomial σ ℂ) (hP : ∀ i, P i ≠ 0) :
    Dense {x : σ → ℝ | ∀ i, MvPolynomial.eval (ofRealPi x) (P i) ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  rcases exists_forall_eval_ofRealPi_ne_zero hU hne P hP with ⟨x, hxU, hxP⟩
  exact ⟨x, hxU, hxP⟩

theorem exists_forall_eval_ne_zero_finset_complex {U : Set (σ → ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty) (F : Finset (MvPolynomial σ ℂ))
    (hF : ∀ p ∈ F, p ≠ 0) :
    ∃ x ∈ U, ∀ p ∈ F, MvPolynomial.eval x p ≠ 0 := by
  have hprod : (∏ p ∈ F, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hF
  rcases exists_eval_ne_zero_of_open_complex hU hne hprod with ⟨x, hx, hne_prod⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hne_prod
  exact ⟨x, hx, hne_prod⟩

theorem exists_forall_eval_ne_zero_complex {ι : Type*} [Finite ι] {U : Set (σ → ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty) (P : ι → MvPolynomial σ ℂ)
    (hP : ∀ i, P i ≠ 0) :
    ∃ x ∈ U, ∀ i, MvPolynomial.eval x (P i) ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rcases exists_forall_eval_ne_zero_finset_complex hU hne (Finset.univ.image P)
    (by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact hP i) with ⟨x, hx, hne_all⟩
  exact ⟨x, hx, fun i => hne_all (P i) (Finset.mem_image_of_mem P (Finset.mem_univ i))⟩

theorem isOpen_inter_setOf_forall_eval_ne_zero_complex {ι : Type*} [Finite ι]
    {U : Set (σ → ℂ)} (hU : IsOpen U) (P : ι → MvPolynomial σ ℂ) :
    IsOpen {x ∈ U | ∀ i, MvPolynomial.eval x (P i) ≠ 0} := by
  have hEq : {x ∈ U | ∀ i, MvPolynomial.eval x (P i) ≠ 0} =
      U ∩ ⋂ i, {x : σ → ℂ | MvPolynomial.eval x (P i) ≠ 0} := by
    ext x
    simp
  rw [hEq]
  exact hU.inter (isOpen_iInter_of_finite fun i => isOpen_setOf_eval_ne_zero (P i))

theorem dense_setOf_forall_eval_ne_zero_complex {ι : Type*} [Finite ι]
    (P : ι → MvPolynomial σ ℂ) (hP : ∀ i, P i ≠ 0) :
    Dense {x : σ → ℂ | ∀ i, MvPolynomial.eval x (P i) ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  rcases exists_forall_eval_ne_zero_complex hU hne P hP with ⟨x, hxU, hxP⟩
  exact ⟨x, hxU, hxP⟩

theorem exists_forall_eval_ne_zero_finset_real {U : Set (σ → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (F : Finset (MvPolynomial σ ℝ))
    (hF : ∀ p ∈ F, p ≠ 0) :
    ∃ x ∈ U, ∀ p ∈ F, MvPolynomial.eval x p ≠ 0 := by
  have hprod : (∏ p ∈ F, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hF
  rcases exists_eval_ne_zero_of_open_real hU hne hprod with ⟨x, hx, hne_prod⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hne_prod
  exact ⟨x, hx, hne_prod⟩

theorem exists_forall_eval_ne_zero_real {ι : Type*} [Finite ι] {U : Set (σ → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (P : ι → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ≠ 0) :
    ∃ x ∈ U, ∀ i, MvPolynomial.eval x (P i) ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rcases exists_forall_eval_ne_zero_finset_real hU hne (Finset.univ.image P)
    (by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact hP i) with ⟨x, hx, hne_all⟩
  exact ⟨x, hx, fun i => hne_all (P i) (Finset.mem_image_of_mem P (Finset.mem_univ i))⟩

theorem isOpen_inter_setOf_forall_eval_ne_zero_real {ι : Type*} [Finite ι]
    {U : Set (σ → ℝ)} (hU : IsOpen U) (P : ι → MvPolynomial σ ℝ) :
    IsOpen {x ∈ U | ∀ i, MvPolynomial.eval x (P i) ≠ 0} := by
  have hEq : {x ∈ U | ∀ i, MvPolynomial.eval x (P i) ≠ 0} =
      U ∩ ⋂ i, {x : σ → ℝ | MvPolynomial.eval x (P i) ≠ 0} := by
    ext x
    simp
  rw [hEq]
  exact hU.inter (isOpen_iInter_of_finite fun i => isOpen_setOf_eval_ne_zero (P i))

theorem dense_setOf_forall_eval_ne_zero_real {ι : Type*} [Finite ι]
    (P : ι → MvPolynomial σ ℝ) (hP : ∀ i, P i ≠ 0) :
    Dense {x : σ → ℝ | ∀ i, MvPolynomial.eval x (P i) ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  rcases exists_forall_eval_ne_zero_real hU hne P hP with ⟨x, hxU, hxP⟩
  exact ⟨x, hxU, hxP⟩

/-- Inside any complex Euclidean-open set containing a real point, there exists a real point
simultaneously avoiding finitely many nonzero complex polynomials. -/
theorem exists_real_mem_and_forall_eval_ne_zero {ι : Type*} [Finite ι]
    {W : Set (σ → ℂ)} {x₀ : σ → ℝ} (hW : IsOpen W) (hx₀ : ofRealPi x₀ ∈ W)
    (P : ι → MvPolynomial σ ℂ) (hP : ∀ i, P i ≠ 0) :
    ∃ x : σ → ℝ, ofRealPi x ∈ W ∧ ∀ i, MvPolynomial.eval (ofRealPi x) (P i) ≠ 0 :=
  exists_forall_eval_ofRealPi_ne_zero (isOpen_preimage_ofRealPi hW) ⟨x₀, hx₀⟩ P hP

end OpenBox

end Unlabeled
