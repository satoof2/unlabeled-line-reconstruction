module

public import Unlabeled.RelativeBasis

@[expose] public section
open MvPolynomial
namespace Unlabeled.Zariski

variable {σ τ K : Type*} [Field K] [Infinite K] [Finite σ] [Finite τ]
  {S : Set (σ → K)} {V : Set (τ → K)} {num den : τ → MvPolynomial σ K}

/-- An extra independent source coordinate would be free over every image point.
The specialized nonzero equation rules this out, even on a nonconstructible branch. -/
theorem zdim_le_of_coordinate_relations (hs : IsIrred S)
    (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0)
    (p : σ → Polynomial (MvPolynomial τ K))
    (hr : ∀ x ∈ S, ∀ i, (p i).map (eval (ratMap num den x)) ≠ 0 ∧
      ((p i).map (eval (ratMap num den x))).eval (x i) = 0) :
    zdim S ≤ Nat.card τ := by
  obtain ⟨J,_,_,hc,_,hi,_⟩ := exists_relative_basis (num := num) hs hd
  have empty : J = ∅ := by
    by_contra hn
    obtain ⟨i,hi'⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    let j : J := ⟨i,hi'⟩
    let P := (p i).eval₂
      (rename Sum.inl : MvPolynomial τ K →ₐ[K] MvPolynomial (τ ⊕ J) K).toRingHom (X (Sum.inr j))
    have eq (y : τ → K) (u : J → K) :
        eval (Sum.elim y u) P = ((p i).map (eval y)).eval (u j) := by
      have e : (eval (Sum.elim y u)).comp
          (rename Sum.inl : MvPolynomial τ K →ₐ[K] MvPolynomial (τ ⊕ J) K).toRingHom =
          eval y := by
        refine MvPolynomial.ringHom_ext (fun a => by simp) (fun k => by simp)
      unfold P
      rw [Polynomial.hom_eval₂,e,Polynomial.eval_map,eval_X]
      rfl
    have hz : P ∈ vanishingIdeal K (prodAffine (zClosure (ratMap num den '' S)) J) := by
      rw [← hi]
      apply mem_vanishingIdeal.2
      rintro _ ⟨x,hx,rfl⟩
      rw [ratMap_aug_eq_sumElim,eq]
      exact (hr x hx i).2
    obtain ⟨x,hx⟩ := hs.nonempty
    apply (hr x hx i).1
    apply Polynomial.funext
    intro a
    rw [Polynomial.eval_zero]
    exact (eq _ (fun _ => a)).symm.trans (mem_vanishingIdeal.1 hz _
      (sumElim_mem_prodAffine_iff.2 (subset_zClosure _ ⟨x,hx,rfl⟩)))
  rw [empty,Finset.card_empty,zero_add] at hc
  exact hc.ge.trans (zdim_le_card _)

omit [Finite τ] in
/-- Bound the entire good part, including every irreducible piece of this fiber. -/
theorem zdim_good_fiber_le (J : Finset σ) (p : σ → Polynomial (MvPolynomial (τ ⊕ J) K))
    (z : τ → K) (hf : ∀ x ∈ S, ratMap num den x = z)
    (hr : ∀ x ∈ S, ∀ i,
      (p i).map (eval (ratMap (augNum num J) (augDen den J) x)) ≠ 0 ∧
      ((p i).map (eval (ratMap (augNum num J) (augDen den J) x))).eval (x i) = 0) :
    zdim S ≤ J.card := by
  obtain ⟨B,hb,hi,he⟩ := exists_irred_cover S
  have := hb.to_subtype
  refine zdim_le_of_subset_iUnion (T := fun T : B => T.val) ?_ ?_
  · intro x hx
    rw [he] at hx
    obtain ⟨T,ht,h⟩ := hx
    exact Set.mem_iUnion.2 ⟨⟨T,ht⟩,h⟩
  intro T
  have ts : T.val ⊆ S := by rw [(hi T T.property).2]; exact Set.inter_subset_left
  rw [← Fintype.card_coe J, ← Nat.card_eq_fintype_card]
  refine zdim_le_of_coordinate_relations (num := fun j : J => X j.val) (den := fun _ => 1)
    (hi T T.property).1 (by simp) (fun i => (p i).map (specializeAug J z).toRingHom) ?_
  intro x hx i
  have e : ratMap (fun j : J => (X j.val : MvPolynomial σ K)) (fun _ => 1) x =
      fun j : J => x j.val := by ext; simp [ratMap]
  rw [e]
  have ep : (eval fun j : J => x j.val).comp (specializeAug J z).toRingHom =
      eval (ratMap (augNum num J) (augDen den J) x) := by
    refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      eval_specializeAug, ratMap_aug_eq_sumElim,hf x (ts hx)]
  rw [Polynomial.map_map,ep]
  exact hr x (ts hx) i

omit [Infinite K] [Finite τ] in
private theorem cover_bound {ι : Type*} [Finite ι] {T : ι → Set (σ → K)}
    {a b : ℕ} (hs : S.Nonempty) (hc : S ⊆ ⋃ i, T i)
    (hu : ∀ i, (T i).Nonempty → zdim (T i) + a ≤ b) : zdim S + a ≤ b := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨i,hi⟩ := Set.mem_iUnion.1 (hc hx)
  have hab := hu i ⟨x,hi⟩
  have h : zdim S ≤ b - a := by
    apply zdim_le_of_subset_iUnion hc
    intro j
    rcases (T j).eq_empty_or_nonempty with e | e
    · rw [e,zdim_empty]; exact Nat.zero_le _
    have := hu j e
    omega
  omega

/-- The bound uses the original target. The exceptional locus is handled by
strict induction on the source dimension before taking another irreducible cover. -/
theorem genericIn_relative_upper (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0)
    (hv : IsIrred V) :
    GenericIn {z | z ∈ ratMap num den '' S →
      zdim {x ∈ S | ratMap num den x = z} + zdim V ≤ zdim S} V := by
  let f := ratMap num den
  induction hdim : zdim S using Nat.strong_induction_on generalizing S with
  | ind d ih =>
    obtain ⟨B,hb,hi,he⟩ := exists_irred_cover S
    have := hb.to_subtype
    have sub (T : B) : T.val ⊆ S := by rw [(hi T T.property).2]; exact Set.inter_subset_left
    have step (T : B) : GenericIn {z | z ∈ f '' T.val →
        zdim {x ∈ T.val | f x = z} + zdim V ≤ d} V := by
      by_cases dom : vanishingIdeal K (f '' T.val) ≤ vanishingIdeal K V
      · have ht := (hi T T.property).1
        have td : ∀ x ∈ T.val, ∀ i, eval x (den i) ≠ 0 := fun x hx => hd x (sub T hx)
        obtain ⟨J,p,g,hc,_,_,_,hr,_,hg,_,hgood⟩ :=
          exists_relative_basis (num := num) ht td
        rw [zdim_zClosure] at hc
        have bound : J.card + zdim V ≤ zdim T.val :=
          (Nat.add_le_add_left (zdim_le_of_vanishingIdeal_le dom) _).trans hc.le
        have le : zdim T.val ≤ d := (zdim_mono (sub T)).trans hdim.le
        let F := ratMap (augNum num J) (augDen den J)
        obtain ⟨q,hq⟩ := pullsBackZeros_ratMap (num := augNum num J) (augDen_ne_zero td J) g
        let E := {x ∈ T.val | eval x q = 0}
        have bad : GenericIn {z | z ∈ f '' E →
            zdim {x ∈ E | f x = z} + zdim V ≤ d} V := by
          rcases E.eq_empty_or_nonempty with h0 | h0
          · exact (GenericIn.self hv.nonempty).mono fun z _ hz => by simp [h0] at hz
          have lt : zdim E < zdim T.val := by
            refine zdim_lt_of_relation ht h0
              ((Set.sep_subset _ _).trans (subset_zClosure _)) (g := q)
              (mem_vanishingIdeal.2 fun x hx => hx.2) ?_
            intro hmem
            apply hg
            apply mem_vanishingIdeal.2
            rintro _ ⟨x,hx,rfl⟩
            exact (hq x hx).1 (mem_vanishingIdeal.1 hmem x hx)
          exact (ih (zdim E) (lt.trans_le le) (S := E) (fun x hx => td x hx.1) rfl).mono
            fun _ hz hze => (hz.1 hze).trans (lt.trans_le le).le
        refine bad.mono ?_
        intro z hz _
        let G := {x ∈ T.val | f x = z ∧ eval x q ≠ 0}
        have good : zdim G ≤ J.card := by
          refine zdim_good_fiber_le (num := num) (den := den) J p z (fun x hx => hx.2.1) ?_
          intro x hx i
          exact ⟨(hgood (F x) (mt (hq x hx.1).2 hx.2.2)).1 i,hr i x hx.1⟩
        have exc : zdim {x ∈ E | f x = z} + zdim V ≤ d := by
          by_cases hm : z ∈ f '' E
          · exact hz.1 hm
          have empty : {x ∈ E | f x = z} = ∅ :=
            Set.eq_empty_of_forall_notMem fun x hx => hm ⟨x,hx.1,hx.2⟩
          rw [empty,zdim_empty]; omega
        have hs : {x ∈ T.val | f x = z} ⊆ G ∪ {x ∈ E | f x = z} := by
          rintro x ⟨hx,hxz⟩
          by_cases eq : eval x q = 0
          · exact Or.inr ⟨⟨hx,eq⟩,hxz⟩
          exact Or.inl ⟨hx,hxz,eq⟩
        have hle := zdim_mono hs
        rw [zdim_union] at hle
        change zdim {x ∈ T.val | f x = z} + zdim V ≤ d
        omega
      exact (genericIn_compl_image_of_not_dominant dom).mono fun _ hz h => (hz.1 h).elim
    refine (GenericIn.iInter hv step).mono ?_
    rintro z hz ⟨x,hx,hxz⟩
    refine cover_bound (T := fun T : B => {x ∈ T.val | f x = z}) ⟨x,hx,hxz⟩ ?_ ?_
    · rintro y ⟨hy,hyz⟩
      rw [he] at hy
      obtain ⟨T,ht,h⟩ := hy
      exact Set.mem_iUnion.2 ⟨⟨T,ht⟩,h,hyz⟩
    rintro T ⟨y,hy,hyz⟩
    exact Set.mem_iInter.1 hz.1 T ⟨y,hy,hyz⟩

/-- Simultaneous conclusions for a finite cover of the inverse image of V.
For a closed target the closure equality here says precisely dominance onto V. -/
def UpperOverTarget (S : Set (σ → K)) (V : Set (τ → K)) (f : (σ → K) → τ → K)
    (B : Set (Set (σ → K))) (z : τ → K) : Prop :=
  (∀ T ∈ B, z ∈ f '' T → zClosure (f '' T) = zClosure V ∧
    zdim {x ∈ T | f x = z} + zdim V ≤ zdim T) ∧
  ((¬ ∃ T ∈ B, zClosure (f '' T) = zClosure V) → {x ∈ S | f x = z} = ∅) ∧
  (z ∈ f '' S → ∃ T ∈ B, zClosure (f '' T) = zClosure V ∧
    (∀ U ∈ B, zClosure (f '' U) = zClosure V → zdim U ≤ zdim T) ∧
    zdim {x ∈ S | f x = z} + zdim V ≤ zdim T)

/-- Any supplied finite cover can be used, so different fiber estimates can
share the same branches. The final estimate concerns the unrestricted fiber. -/
theorem genericIn_upper_of_cover (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0)
    (hv : IsIrred V) {B : Set (Set (σ → K))} (hb : B.Finite)
    (he : S ∩ ratMap num den ⁻¹' V = ⋃₀ B) :
    GenericIn {z | UpperOverTarget S V (ratMap num den) B z} V := by
  let f := ratMap num den
  have := hb.to_subtype
  have sub (T : B) : T.val ⊆ S ∩ f ⁻¹' V := by
    rw [show S ∩ f ⁻¹' V = ⋃₀ B from he]
    exact Set.subset_sUnion_of_mem T.property
  have step (T : B) : GenericIn {z | z ∈ f '' T.val →
      zClosure (f '' T.val) = zClosure V ∧
      zdim {x ∈ T.val | f x = z} + zdim V ≤ zdim T.val} V := by
    by_cases dom : vanishingIdeal K (f '' T.val) ≤ vanishingIdeal K V
    · have rev : vanishingIdeal K V ≤ vanishingIdeal K (f '' T.val) := by
        apply vanishingIdeal_anti_mono
        rintro _ ⟨x,hx,rfl⟩
        exact (sub T hx).2
      exact (genericIn_relative_upper (num := num) (den := den) (S := T.val)
        (fun x hx => hd x (sub T hx).1) hv).mono
        fun _ hz hm => ⟨zClosure_eq_iff.2 (le_antisymm dom rev),hz.1 hm⟩
    exact (genericIn_compl_image_of_not_dominant dom).mono fun _ hz h => (hz.1 h).elim
  refine (GenericIn.iInter hv step).mono ?_
  rintro z ⟨hz,hzv⟩
  have cover : {x ∈ S | f x = z} ⊆ ⋃ T : B, {x ∈ T.val | f x = z} := by
    rintro x ⟨hx,hxz⟩
    have h : x ∈ S ∩ f ⁻¹' V := ⟨hx,show f x ∈ V by rwa [hxz]⟩
    rw [show S ∩ f ⁻¹' V = ⋃₀ B from he] at h
    obtain ⟨T,ht,h⟩ := h
    exact Set.mem_iUnion.2 ⟨⟨T,ht⟩,h,hxz⟩
  let D := {T ∈ B | zClosure (f '' T) = zClosure V}
  have active (x) (hx : x ∈ S) (hxz : f x = z) : D.Nonempty := by
    obtain ⟨T,ht,_⟩ := Set.mem_iUnion.1 (cover ⟨hx,hxz⟩)
    exact ⟨_,T.property,(Set.mem_iInter.1 hz T ⟨x,ht,hxz⟩).1⟩
  refine ⟨fun T ht => Set.mem_iInter.1 hz ⟨T,ht⟩,?_,?_⟩
  · intro hn
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨hx,hxz⟩
    obtain ⟨T,ht,heq⟩ := active x hx hxz
    exact hn ⟨T,ht,heq⟩
  rintro ⟨x,hx,hxz⟩
  obtain ⟨T,ht,hmax⟩ := D.exists_max_image zdim (hb.subset (Set.sep_subset _ _))
    (active x hx hxz)
  refine ⟨T,ht.1,ht.2,fun U hu h => hmax U ⟨hu,h⟩,cover_bound ⟨x,hx,hxz⟩ cover ?_⟩
  rintro U ⟨y,hy,hyz⟩
  obtain ⟨dom,hu⟩ := Set.mem_iInter.1 hz U ⟨y,hy,hyz⟩
  exact hu.trans (hmax U.val ⟨U.property,dom⟩)

/-- First restrict to f⁻¹(V), then choose the branches, then the common open in V. -/
theorem genericIn_upper_over_target (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0)
    (hv : IsIrred V) :
    ∃ B : Set (Set (σ → K)), B.Finite ∧
      (∀ T ∈ B, IsIrred T ∧ T = (S ∩ ratMap num den ⁻¹' V) ∩ zClosure T) ∧
      S ∩ ratMap num den ⁻¹' V = ⋃₀ B ∧
      GenericIn {z | UpperOverTarget S V (ratMap num den) B z} V := by
  obtain ⟨B,hb,hi,he⟩ := exists_irred_cover (S ∩ ratMap num den ⁻¹' V)
  exact ⟨B,hb,hi,he,genericIn_upper_of_cover hd hv hb he⟩

end Unlabeled.Zariski
