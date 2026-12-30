module

public import Unlabeled.ImageDimension

@[expose] public section
open MvPolynomial
namespace Unlabeled.Zariski

variable {σ τ K : Type*} [Field K] [Finite σ] [Finite τ]
  {S : Set (σ → K)} {V : Set (τ → K)} {num den : τ → MvPolynomial σ K}

theorem zdim_of_finite (h : S.Finite) : zdim S = 0 := by
  have := h.to_subtype
  apply Nat.eq_zero_of_le_zero
  refine zdim_le_of_subset_iUnion (T := fun x : S => ({x.val} : Set (σ → K))) ?_ ?_
  · exact fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, rfl⟩
  intro x
  let p : σ → MvPolynomial Empty K := fun i => C (x.val i)
  refine (zdim_mono (T := polyMap p '' Set.univ) ?_).trans
    ((zdim_image_polyMap_le p _).trans ((zdim_le_card _).trans (by simp)))
  rintro y rfl
  exact ⟨fun _ => 0, Set.mem_univ _, by ext i; simp [polyMap, p]⟩

theorem zdim_le_of_fibers {F : (σ → K) → τ → K} {a : ℕ}
    (h : ∀ y ∈ F '' S, zdim {x ∈ S | F x = y} ≤ a)
    (hf : (F '' S).Finite) : zdim S ≤ a := by
  have := hf.to_subtype
  refine zdim_le_of_subset_iUnion (T := fun y : F '' S => {x ∈ S | F x = y.val})
    ?_ (fun y => h _ y.property)
  exact fun x hx => Set.mem_iUnion.2 ⟨⟨F x, x, hx, rfl⟩, hx, rfl⟩

/-- A positive dimensional target excludes constant branches. On every other
branch each nonempty level set satisfies a new polynomial relation. -/
theorem genericIn_zdim_fiber_drop (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0)
    (hv : IsIrred V) (hp : 0 < zdim V) :
    GenericIn {y | y ∈ ratMap num den '' S →
      zdim {x ∈ S | ratMap num den x = y} < zdim S} V := by
  by_cases small : zdim S < zdim V
  · exact (genericIn_compl_image (num := num) hd small).mono fun _ h e => (h.1 e).elim
  have pos := hp.trans_le (le_of_not_gt small)
  let F := ratMap num den
  obtain ⟨B, hb, hi, he⟩ := exists_irred_cover S
  have := hb.to_subtype
  have key (T : B) : GenericIn {y | ∃ x ∈ T.val, F x ≠ y} V := by
    by_cases ht : (F '' T.val).Finite
    · refine (genericIn_compl_of_zdim_lt ((zdim_of_finite ht).trans_lt hp)).mono ?_
      obtain ⟨x, hx⟩ := (hi T T.property).1.nonempty
      exact fun y hy => ⟨x, hx, fun e => hy.1 ⟨x, hx, e⟩⟩
    refine (GenericIn.self hv.nonempty).mono ?_
    intro y _
    change ∃ x ∈ T.val, F x ≠ y
    by_contra! hn
    apply ht
    refine (Set.finite_singleton y).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hn x hx
  refine (GenericIn.iInter hv key).mono ?_
  rintro y ⟨hy, -⟩ _
  have aux : zdim {x ∈ S | F x = y} ≤ zdim S - 1 := by
    refine zdim_le_of_subset_iUnion (T := fun T : B => {x ∈ T.val | F x = y}) ?_ ?_
    · rintro x ⟨hx, ex⟩
      rw [he] at hx
      obtain ⟨T, ht, h⟩ := hx
      exact Set.mem_iUnion.2 ⟨⟨T, ht⟩, h, ex⟩
    intro T
    rcases ({x ∈ T.val | F x = y} : Set _).eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    have ts : T.val ⊆ S := by rw [(hi T T.property).2]; exact Set.inter_subset_left
    obtain ⟨x, hx, hxy⟩ := Set.mem_iInter.1 hy T
    obtain ⟨i, hi'⟩ := Function.ne_iff.mp hxy
    obtain ⟨q, hq⟩ := pullsBackZeros_ratMap (num := num) hd (X i - C (y i))
    have lt := zdim_lt_of_relation (hi T T.property).1 h0
      (Set.sep_subset _ _ |>.trans (subset_zClosure T.val)) (g := q)
      (mem_vanishingIdeal.2 fun w hw => (hq w (ts hw.1)).2 (by
        simp [← show F = ratMap num den from rfl, hw.2]))
      (notMem_vanishingIdeal.2 ⟨x, hx, fun e => hi' (by
        simpa [F, sub_eq_zero] using (hq x (ts hx)).1 e)⟩)
    have := zdim_mono ts
    omega
  change zdim {x ∈ S | F x = y} < zdim S
  omega

theorem zdim_image_lt_of_positive_fibers (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0)
    (hs : S.Nonempty)
    (h : ∀ y ∈ ratMap num den '' S, 0 < zdim {x ∈ S | ratMap num den x = y}) :
    zdim (ratMap num den '' S) < zdim S := by
  let F := ratMap num den
  by_contra! hn
  obtain ⟨B, hb, hi, he⟩ := exists_irred_cover (F '' S)
  have := hb.to_subtype
  have pos : 0 < zdim S := by
    obtain ⟨x, hx⟩ := hs
    exact (h _ ⟨x, hx, rfl⟩).trans_le (zdim_mono (Set.sep_subset _ _))
  have aux : zdim (F '' S) ≤ zdim S - 1 := by
    refine zdim_le_of_subset_iUnion (T := fun T : B => T.val) ?_ ?_
    · intro y hy
      rw [he] at hy
      obtain ⟨T, ht, hT⟩ := hy
      exact Set.mem_iUnion.2 ⟨⟨T, ht⟩, hT⟩
    intro T
    by_contra! ht
    have ts : T.val ⊆ F '' S := by rw [(hi T T.property).2]; exact Set.inter_subset_left
    obtain ⟨y, hf, hy⟩ := (genericIn_finite_fiber (num := num) hd
      (hi T T.property).1 (by omega)).nonempty
    exact (h y (ts hy)).ne' (zdim_of_finite hf)
  change zdim S ≤ zdim (F '' S) at hn
  omega

end Unlabeled.Zariski
