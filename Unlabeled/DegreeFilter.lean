module

public import Unlabeled.Boundary
public import Unlabeled.Count
public import Unlabeled.Real

/-! Counting the base strata and real descent in Proposition 11. -/
@[expose] public noncomputable section
namespace Unlabeled.DegreeFilter
open Boundary Bundle Transfer Unlabeled.Count
open scoped Classical ComplexConjugate LinearAlgebra.Projectivization

section Strata
variable {F : Type*} [Field F] {h : Input F} (H : (zeros h).Finite)

/-- Only the prescribed tracks are tested. -/
def selected (J : Finset (Fin 9)) :=
  H.toFinset.filter fun p => ∀ i ∈ J, base h i p

theorem mem_selected {J : Finset (Fin 9)} {p : Triple F} :
    p ∈ selected H J ↔ p ∈ stratum h J := by
  simp [selected,stratum]

def stratumEquiv (J : Finset (Fin 9)) : stratum h J ≃ ↥(selected H J) where
  toFun p := ⟨p.val,(mem_selected H).mpr p.property⟩
  invFun p := ⟨p.val,(mem_selected H).mp p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem selected_empty : selected H ∅ = H.toFinset := by
  ext; simp [selected]

@[simp] theorem selected_single (i : Fin 9) :
    selected H {i} = H.toFinset.filter (base h i) := by
  ext; simp [selected]

@[simp] theorem selected_pair (i j : Fin 9) :
    selected H {i,j} = H.toFinset.filter (fun p => base h i p ∧ base h j p) := by
  ext; simp [selected]

theorem card_selected (J : Finset (Fin 9)) :
    Nat.card (stratum h J) = (selected H J).card := by
  rw [Nat.card_congr (stratumEquiv H J), Nat.card_eq_fintype_card, Fintype.card_coe]

def Coefficients (h : Input F) :=
  ∀ J : Finset (Fin 9), J.card ≤ 2 →
    (Nat.card (stratum h J) : ℤ) = bicoeff (2-J.card) (2-J.card) segre

theorem counts (hc : Coefficients h)
    (ht : ∀ p ∈ zeros h, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ¬ (base h i p ∧ base h j p ∧ base h k p)) :
    (exactly H.toFinset (base h) 2).card = 36 ∧
    (exactly H.toFinset (base h) 1).card = 225 ∧
    (exactly H.toFinset (base h) 0).card = 36 := by
  apply nine_counts_of_segre (Fintype.card_fin 9)
  · simpa [card_selected H] using hc ∅ (by simp)
  · intro i
    simpa [card_selected H] using hc {i} (by simp)
  · intro i j hij
    simpa [card_selected H,hij] using hc {i,j} (by simp [hij])
  · exact fun p hp => ht p (H.mem_toFinset.mp hp)

/-- The non-base alternative of the geometric row classification. -/
def NonbaseRows (h : Input F) :=
  ∀ p ∈ zeros h, ∀ i, ¬base h i p →
    p.1.rep ⬝ᵥ (h 0 i).rep ≠ 0 ∧ p.2.1.rep ⬝ᵥ (h 1 i).rep ≠ 0 ∧
    evaluate (h 0 i).rep (h 1 i).rep p.2.2.rep ≠ 0

theorem ordinary_iff (hr : NonbaseRows h) (p : Triple F) :
    Solves h p ↔ p ∈ exactly H.toFinset (base h) 0 := by
  rw [mem_exactly_zero,H.mem_toFinset]
  refine ⟨ordinary_mem,fun hp => ⟨hp.1.1,fun i => ?_⟩⟩
  obtain ⟨ha,hb,hv⟩ := hr p hp.1 i (hp.2 i)
  obtain ⟨a,he⟩ := hp.1.2 i
  have hn : a ≠ 0 := by
    intro hz
    exact hv (by rw [he,hz,zero_smul])
  exact ⟨ha,hb,Units.mk0 a hn,he⟩

def ordinaryEquiv (hr : NonbaseRows h) :
    {p // Solves h p} ≃ ↥(exactly H.toFinset (base h) 0) where
  toFun p := ⟨p.val,(ordinary_iff H hr _).mp p.property⟩
  invFun p := ⟨p.val,(ordinary_iff H hr _).mpr p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

include H in
theorem ordinary_card (hc : Coefficients h) (hg : RegularInput h) (hr : NonbaseRows h) :
    Nat.card {p // Solves h p} = 36 := by
  rw [Nat.card_congr (ordinaryEquiv H hr),Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (counts H hc (fun p _ => hg.triple p)).2.2
end Strata

section Parity
variable {α : Type*} [Finite α]

theorem fixed_mod_two (f : α → α) (hf : Function.Involutive f) :
    Nat.card {x // f x = x} % 2 = Nat.card α % 2 := by
  let := Fintype.ofFinite α
  let e := Fintype.equivFin α
  let a (x : α) : ℕ := if e x < e (f x) then 1 else 0
  have hs : (∑ x, a (f x)) = ∑ x, a x :=
    Fintype.sum_equiv (hf.toPerm) _ _ (fun _ => rfl)
  have h : (∑ x, if f x = x then 1 else 0) + (∑ x, a x) + (∑ x, a (f x)) =
      Fintype.card α := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : α, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _
        rcases lt_trichotomy (e x) (e (f x)) with h | h | h
        · simp [a,hf x,h,not_lt.mpr h.le,show f x ≠ x from fun he => h.ne (congrArg e he.symm)]
        · simp [a,e.injective h.symm]
        · simp [a,hf x,h,not_lt.mpr h.le,show f x ≠ x from fun he => h.ne (congrArg e he)]
      _ = _ := by simp
  rw [hs,← Finset.card_filter] at h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  omega

theorem fixed_even_of_card_36 (f : α → α) (hf : Function.Involutive f)
    (hc : Nat.card α = 36) : Even (Nat.card {x // f x = x}) := by
  rw [Nat.even_iff,fixed_mod_two f hf,hc]
end Parity

/-- The parent supplies conjugation as an involution of the ordinary solutions. -/
theorem ordinary_fixed_even {F : Type*} [Field F] {h : Input F}
    (H : (zeros h).Finite) (hc : Coefficients h) (hg : RegularInput h) (hr : NonbaseRows h)
    (f : {p // Solves h p} → {p // Solves h p}) (hf : Function.Involutive f) :
    Even (Nat.card {x // f x = x}) := by
  let : Finite {p // Solves h p} := Finite.of_injective _ (ordinaryEquiv H hr).injective
  exact fixed_even_of_card_36 f hf (ordinary_card H hc hg hr)

section Real
open OpenBox RealLocus
variable {ι κ V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Coordinates can also be indexed by triples for the tensor in the bundle. -/
theorem normalize_fixed (p : ℙ ℂ V) (c : ι → V →ₗ[ℂ] ℂ)
    (j : ι) (hj : c j p.rep ≠ 0)
    (hf : ∃ a : ℂˣ, ∀ i, conj (c i p.rep) = a.val * c i p.rep) :
    ∃ (v : V) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p ∧ c j v = 1 ∧
      ∀ i, ((c i v).re : ℂ) = c i v := by
  obtain ⟨a,ha⟩ := hf
  let u : ℂˣ := (Units.mk0 _ hj)⁻¹
  let v := u.val • p.rep
  have he (i) : c i v = c i p.rep / c j p.rep := by
    simp [v,u,div_eq_inv_mul]
  have ho : c j v = 1 := (he j).trans (div_self hj)
  have hn : v ≠ 0 := by
    intro hz
    simp [hz] at ho
  refine ⟨v,hn,?_,ho,fun i => Complex.conj_eq_iff_re.mp ?_⟩
  · exact ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨u,rfl⟩).trans p.mk_rep
  · rw [he,map_div₀,ha,ha,mul_div_mul_left _ _ a.ne_zero]

theorem real_representative (p : ℙ ℂ (ι → ℂ))
    (hn : conjugate p.rep ≠ 0)
    (hf : Projectivization.mk ℂ (conjugate p.rep) hn = p) :
    ∃ (v : ι → ℝ) (hv : ofRealPi v ≠ 0), Projectivization.mk ℂ (ofRealPi v) hv = p ∧
      ∃ j, v j = 1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp p.rep_ne_zero
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp (hf.trans p.mk_rep.symm)
  obtain ⟨v,hv,he,ho,hr⟩ := normalize_fixed p (fun i => LinearMap.proj i) j hj
    ⟨a,fun i => (congrFun ha i).symm⟩
  have eq : ofRealPi (fun i => (v i).re) = v := funext hr
  refine ⟨fun i => (v i).re,eq.symm ▸ hv,?_,j,?_⟩
  · exact ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1,by rw [one_smul,eq]⟩).trans he
  · change v j = 1 at ho
    simp [ho]

/-- Taking real parts does not require the right hand side or the solution to be nonzero. -/
theorem real_lift [Fintype ι] (A : Matrix κ ι ℝ) (b : κ → ℝ) (z : ι → ℂ)
    (hz : (A.map Complex.ofReal).mulVec z = ofRealPi b) :
    A.mulVec (fun i => (z i).re) = b := by
  funext j
  have h := congrArg Complex.re (congrFun hz j)
  simpa [Matrix.mulVec,dotProduct,Complex.re_sum,ofRealPi] using h

end Real
end Unlabeled.DegreeFilter
