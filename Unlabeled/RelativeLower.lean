module

public import Unlabeled.RelativeBasis

/-!
Relative lower bounds for Lemma 16. A principal open in the augmented
image specializes to a nonempty principal open over a generic base point.
The argument retains a point of the fiber even for an empty coordinate basis.
-/

@[expose] public section
open MvPolynomial
namespace Unlabeled.Zariski

variable {σ τ K : Type*} [Field K] {J : Finset σ} {Z : Set (τ → K)}
  {S : Set (σ → K)} {num den : τ → MvPolynomial σ K}

/-- A single nonvanishing coefficient suffices for the whole generic family of slices. -/
theorem genericIn_dense_slice [Infinite K] {E : Set (τ ⊕ J → K)}
    (hE : GenericIn E (prodAffine Z J)) :
    GenericIn {z | GenericIn {u : J → K | Sum.elim z u ∈ E} Set.univ} Z := by
  obtain ⟨g,hg,he⟩ := hE
  obtain ⟨m,hm⟩ := exists_coeff_notMem_vanishingIdeal_of_notMem_prodAffine hg
  refine ⟨_,hm,fun z hz hn => ⟨specializeAug J z g,?_,?_⟩⟩
  · rw [vanishingIdeal_univ,Ideal.mem_bot]
    intro h
    apply hn
    rw [specializeAug_eq_map_splitAug] at h
    have e := congrArg (fun p : MvPolynomial J K => p.coeff m) h
    simpa [MvPolynomial.coeff_map] using e
  · intro u _ hu
    rw [eval_specializeAug] at hu
    exact he _ (sumElim_mem_prodAffine_iff.mpr hz) hu

/-- Projection of an actual fiber contains the indicated slice of the augmented image. -/
theorem genericIn_augmented_fiber [Finite σ] [Infinite K]
    (h : GenericIn (ratMap (augNum num J) (augDen den J) '' S) (prodAffine Z J)) :
    GenericIn {z | z ∈ ratMap num den '' S ∧
      J.card ≤ zdim {x ∈ S | ratMap num den x = z}} Z := by
  refine (genericIn_dense_slice h).mono ?_
  rintro z ⟨hz,_⟩
  let B := {x ∈ S | ratMap num den x = z}
  let P : J → MvPolynomial σ K := fun j => X j.val
  have hu : GenericIn (ratMap P (fun _ => 1) '' B) Set.univ := by
    refine hz.mono ?_
    rintro u ⟨⟨x,hx,e⟩,_⟩
    refine ⟨x,⟨hx,funext fun i => congrFun e (Sum.inl i)⟩,?_⟩
    funext j
    have ej := congrFun e (Sum.inr j)
    rw [ratMap_aug_inr] at ej
    simpa [ratMap,P] using ej
  obtain ⟨_,⟨x,hx,_⟩,_⟩ := hu.nonempty
  refine ⟨⟨x,hx.1,hx.2⟩,?_⟩
  have hd := hu.vanishingIdeal_inter isIrred_univ
  rw [Set.inter_univ,vanishingIdeal_univ] at hd
  have he := card_le_zdim_of_dense_image (by simp) hd
  simpa [Nat.card_eq_fintype_card] using he

variable [Finite σ] [Finite τ] [IsAlgClosed K]

/-- On an irreducible constructible branch, the generic fiber is inhabited
and has dimension at least the relative transcendence degree. -/
theorem genericIn_relative_lower (hS : IsIrred S) (hc : IsPolyConstructible S)
    (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) :
    GenericIn {z | z ∈ ratMap num den '' S ∧
      zdim S - zdim (zClosure (ratMap num den '' S)) ≤
        zdim {x ∈ S | ratMap num den x = z}} (zClosure (ratMap num den '' S)) := by
  obtain ⟨J,_,_,hcard,_,_,heq,_⟩ := exists_relative_basis (num := num) hS hd
  have hg := (hc.image_ratMap (num := augNum num J) (augDen_ne_zero hd J)).genericIn_zClosure
    (isIrred_augImage hS hd J)
  rw [heq] at hg
  have e : zdim S - zdim (zClosure (ratMap num den '' S)) = J.card := by omega
  rw [e]
  exact genericIn_augmented_fiber hg

/-- A dominant branch can be used with an externally specified image closure. -/
theorem genericIn_relative_lower_of_dominant (hS : IsIrred S) (hc : IsPolyConstructible S)
    (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) (hz : zClosure (ratMap num den '' S) = Z) :
    GenericIn {z | z ∈ ratMap num den '' S ∧
      zdim S - zdim Z ≤ zdim {x ∈ S | ratMap num den x = z}} Z := by
  subst Z
  exact genericIn_relative_lower hS hc hd

/-- Apply the lower bound separately over the image closure of each branch.
The finite union estimate also covers the empty source. -/
theorem zdim_le_image_add_of_fiber_le (hc : IsPolyConstructible S)
    (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) {a : ℕ}
    (hf : ∀ z ∈ ratMap num den '' S, zdim {x ∈ S | ratMap num den x = z} ≤ a) :
    zdim S ≤ zdim (ratMap num den '' S) + a := by
  obtain ⟨C,hfin,hbranch,hcov⟩ := exists_irred_cover S
  have := hfin.to_subtype
  refine zdim_le_of_subset_iUnion (T := fun t : C => t.val) ?_ ?_
  · intro x hx
    rw [hcov] at hx
    obtain ⟨t,ht,hx⟩ := hx
    exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,hx⟩
  intro t
  obtain ⟨hi,he⟩ := hbranch t.val t.property
  have hsub : t.val ⊆ S := he.subset.trans Set.inter_subset_left
  have ht : IsPolyConstructible t.val :=
    he.symm ▸ hc.inter (IsPolyConstructible.of_zClosure t.val)
  obtain ⟨z,⟨hz,hlo⟩,_⟩ := (genericIn_relative_lower (num := num) (den := den)
    hi ht (fun x hx => hd x (hsub hx))).nonempty
  have him := Set.image_mono (f := ratMap num den) hsub
  have hle := zdim_mono him
  have hfi : zdim {x ∈ t.val | ratMap num den x = z} ≤ a :=
    by
      refine le_trans (zdim_mono ?_) (hf z (him hz))
      exact fun _ h => ⟨hsub h.1,h.2⟩
  rw [zdim_zClosure] at hlo
  omega

end Unlabeled.Zariski
