module

public import Unlabeled.RelativeUpper
public import Unlabeled.RelativeLower
import Mathlib.Tactic

/-!
# Integrated relative fiber dimension bounds (Lemma 16 / RelativeFiber)

This module combines the upper bounds of `Unlabeled.RelativeUpper` (RelativeUpper) and the lower bounds
of `Unlabeled.RelativeLower` (RelativeLower) over an irreducible target, supplies global lower, upper,
and two-sided fiber dimension bounds, and packages the finite-chart union and birational
chart-change dimension preservation used by downstream modules (AlignLines).
-/

@[expose] public section

open MvPolynomial

namespace Unlabeled.Zariski

variable {σ τ K : Type*} [Field K]

/-! ### Constructible preimages under rational maps -/

theorem IsPolyConstructible.inter_preimage_ratMap [Finite τ]
    {S : Set (σ → K)} {V : Set (τ → K)} {num den : τ → MvPolynomial σ K}
    (hS : IsPolyConstructible S) (hV : IsPolyConstructible V)
    (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) :
    IsPolyConstructible (S ∩ ratMap num den ⁻¹' V) := by
  classical
  have hpb := pullsBackZeros_ratMap (num := num) hd
  choose q hq using hpb
  obtain ⟨A, rfl⟩ := hV
  rw [Set.preimage_iUnion₂, Set.inter_iUnion₂]
  refine IsPolyConstructible.biUnion A fun a _ => ?_
  have heq : S ∩ ratMap num den ⁻¹' basicSet a.1 a.2 = S ∩ basicSet (a.1.image q) (q a.2) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, basicSet, Set.mem_ofPred_eq,
      Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine and_congr_right fun hx => ?_
    refine and_congr (forall₂_congr fun g _ => (hq g x hx).symm) ?_
    exact not_congr (hq a.2 x hx).symm
  rw [heq]
  exact hS.inter (IsPolyConstructible.of_basicSet _ _)

/-! ### Exact generic fiber dimension over an irreducible target -/

/-- Simultaneous exact fiber-dimension conclusions over a point `z` of an irreducible target `V`
for a finite cover `B` of `S ∩ f ⁻¹' V`:
* every dominant branch in `B` is realized over `z` with `zdim fiber + zdim V = zdim T`;
* every branch realized over `z` is dominant;
* if no branch is dominant, the entire fiber `{x ∈ S | f x = z}` is empty;
* if some branch is dominant, `z ∈ f '' S` and the total fiber dimension is achieved by a
  maximum-dimension dominant branch in `B`. -/
def FiberDimensionOverTarget (S : Set (σ → K)) (V : Set (τ → K)) (f : (σ → K) → τ → K)
    (B : Set (Set (σ → K))) (z : τ → K) : Prop :=
  (∀ T ∈ B, zClosure (f '' T) = zClosure V →
    z ∈ f '' T ∧ zdim {x ∈ T | f x = z} + zdim V = zdim T) ∧
  (∀ T ∈ B, z ∈ f '' T → zClosure (f '' T) = zClosure V) ∧
  ((¬ ∃ T ∈ B, zClosure (f '' T) = zClosure V) → {x ∈ S | f x = z} = ∅) ∧
  ((∃ T ∈ B, zClosure (f '' T) = zClosure V) →
    z ∈ f '' S ∧
    ∃ T ∈ B, zClosure (f '' T) = zClosure V ∧
      (∀ U ∈ B, zClosure (f '' U) = zClosure V → zdim U ≤ zdim T) ∧
      zdim {x ∈ S | f x = z} + zdim V = zdim T)

/-- Intersect the upper-bound open (RelativeUpper) and the lower-bound opens (RelativeLower) for a supplied
finite cover `B` of `S ∩ f ⁻¹' V` by irreducible constructible branches. -/
theorem genericIn_fiber_dimension_of_cover [IsAlgClosed K] [Finite σ] [Finite τ]
    {S : Set (σ → K)} {V : Set (τ → K)} {num den : τ → MvPolynomial σ K}
    (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) (hv : IsIrred V)
    {B : Set (Set (σ → K))} (hb : B.Finite)
    (hB : ∀ T ∈ B, IsIrred T ∧ IsPolyConstructible T)
    (he : S ∩ ratMap num den ⁻¹' V = ⋃₀ B) :
    GenericIn {z | FiberDimensionOverTarget S V (ratMap num den) B z} V := by
  set f := ratMap num den
  have := hb.to_subtype
  have sub (T : B) : T.val ⊆ S ∩ f ⁻¹' V := by
    rw [show S ∩ f ⁻¹' V = ⋃₀ B from he]
    exact Set.subset_sUnion_of_mem T.property
  have hup := genericIn_upper_of_cover (num := num) (den := den) hd hv hb he
  have hlow (T : B) : GenericIn {z | zClosure (f '' T.val) = zClosure V →
      z ∈ f '' T.val ∧ zdim T.val - zdim V ≤ zdim {x ∈ T.val | f x = z}} V := by
    by_cases dom : zClosure (f '' T.val) = zClosure V
    · have hg := (genericIn_relative_lower_of_dominant (num := num) (den := den)
        (hB T.val T.property).1 (hB T.val T.property).2
        (fun x hx => hd x (sub T hx).1) dom).of_zClosure
      rw [zdim_zClosure] at hg
      exact hg.mono fun z hz _ => hz.1
    · exact (GenericIn.self hv.nonempty).mono fun _ _ h => (dom h).elim
  refine (hup.inter hv (GenericIn.iInter hv hlow)).mono ?_
  rintro z ⟨⟨⟨hup_branch, hup_empty, hup_max⟩, hlow_all⟩, _⟩
  have hdom_exact : ∀ T ∈ B, zClosure (f '' T) = zClosure V →
      z ∈ f '' T ∧ zdim {x ∈ T | f x = z} + zdim V = zdim T := by
    intro T hT hdom
    obtain ⟨hzT, hlo⟩ := Set.mem_iInter.1 hlow_all ⟨T, hT⟩ hdom
    dsimp only at hzT hlo
    obtain ⟨_, hhi⟩ := hup_branch T hT hzT
    have hle : zdim V ≤ zdim T := by
      rw [← zdim_zClosure V, ← hdom, zdim_zClosure]
      exact zdim_image_le fun x hx => hd x (sub ⟨T, hT⟩ hx).1
    dsimp only [f] at hlo ⊢
    exact ⟨hzT, by omega⟩
  refine ⟨hdom_exact, fun T hT hzT => (hup_branch T hT hzT).1, hup_empty, ?_⟩
  rintro ⟨T₀, hT₀, hdom₀⟩
  obtain ⟨⟨x₀, hx₀, rfl⟩, _⟩ := hdom_exact T₀ hT₀ hdom₀
  have hzin : f x₀ ∈ f '' S := ⟨x₀, (sub ⟨T₀, hT₀⟩ hx₀).1, rfl⟩
  obtain ⟨T, hT, hdomT, hmaxT, hhiS⟩ := hup_max hzin
  have hsubT : {x ∈ T | f x = f x₀} ⊆ {x ∈ S | f x = f x₀} :=
    fun x hx => ⟨(sub ⟨T, hT⟩ hx.1).1, hx.2⟩
  have hloS := (hdom_exact T hT hdomT).2
  have hmono := zdim_mono hsubT
  dsimp only [f] at hloS hmono hhiS ⊢
  exact ⟨hzin, T, hT, hdomT, hmaxT, by omega⟩

/-- Exact generic fiber dimension over an irreducible constructible target `V`. -/
theorem genericIn_fiber_dimension [IsAlgClosed K] [Finite σ] [Finite τ]
    {S : Set (σ → K)} {V : Set (τ → K)} {num den : τ → MvPolynomial σ K}
    (hcS : IsPolyConstructible S) (hcV : IsPolyConstructible V)
    (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) (hv : IsIrred V) :
    ∃ B : Set (Set (σ → K)), B.Finite ∧
      (∀ T ∈ B, IsIrred T ∧ IsPolyConstructible T ∧
        T = (S ∩ ratMap num den ⁻¹' V) ∩ zClosure T) ∧
      S ∩ ratMap num den ⁻¹' V = ⋃₀ B ∧
      GenericIn {z | FiberDimensionOverTarget S V (ratMap num den) B z} V := by
  have hcSV : IsPolyConstructible (S ∩ ratMap num den ⁻¹' V) :=
    hcS.inter_preimage_ratMap hcV hd
  obtain ⟨B, hb, hi, he⟩ := exists_irred_cover (S ∩ ratMap num den ⁻¹' V)
  have hB : ∀ T ∈ B, IsIrred T ∧ IsPolyConstructible T ∧
      T = (S ∩ ratMap num den ⁻¹' V) ∩ zClosure T := by
    intro T hT
    obtain ⟨hirr, hTeq⟩ := hi T hT
    exact ⟨hirr, hTeq.symm ▸ hcSV.inter (IsPolyConstructible.of_zClosure T), hTeq⟩
  exact ⟨B, hb, hB, he,
    genericIn_fiber_dimension_of_cover hd hv hb (fun T hT => ⟨(hB T hT).1, (hB T hT).2.1⟩) he⟩

/-- Convenience specialization when `V` is Zariski-closed (`zClosure V = V`). -/
theorem genericIn_fiber_dimension_of_closed [IsAlgClosed K] [Finite σ] [Finite τ]
    {S : Set (σ → K)} {V : Set (τ → K)} {num den : τ → MvPolynomial σ K}
    (hcS : IsPolyConstructible S) (hclosed : zClosure V = V)
    (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0) (hv : IsIrred V) :
    ∃ B : Set (Set (σ → K)), B.Finite ∧
      (∀ T ∈ B, IsIrred T ∧ IsPolyConstructible T ∧
        T = (S ∩ ratMap num den ⁻¹' V) ∩ zClosure T) ∧
      S ∩ ratMap num den ⁻¹' V = ⋃₀ B ∧
      GenericIn {z | FiberDimensionOverTarget S V (ratMap num den) B z} V :=
  genericIn_fiber_dimension hcS (hclosed ▸ IsPolyConstructible.of_zClosure V) hd hv

/-! ### Global fiber-dimension bounds -/

/-- If `S` is nonempty and every nonempty fiber of `ratMap num den` has dimension at least `b`,
then `zdim (ratMap num den '' S) + b ≤ zdim S`.
Nonemptiness of `S` is essential so that a positive `b` is never subtracted from an empty source. -/
theorem zdim_image_add_le_of_fiber_ge [Infinite K] [Finite σ] [Finite τ]
    {S : Set (σ → K)} {num den : τ → MvPolynomial σ K} {b : ℕ}
    (hs : S.Nonempty) (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0)
    (hb : ∀ z ∈ ratMap num den '' S, b ≤ zdim {x ∈ S | ratMap num den x = z}) :
    zdim (ratMap num den '' S) + b ≤ zdim S := by
  set f := ratMap num den
  obtain ⟨C, hCfin, hCirr, hCcov⟩ := exists_irred_cover (f '' S)
  have hCne : C.Nonempty := by
    obtain ⟨x, hx⟩ := hs
    have hfx : f x ∈ ⋃₀ C := hCcov ▸ ⟨x, hx, rfl⟩
    obtain ⟨T, hT, _⟩ := hfx
    exact ⟨T, hT⟩
  obtain ⟨T, hT, hmax⟩ := C.exists_max_image zdim hCfin hCne
  have hTS : T ⊆ f '' S := by rw [(hCirr T hT).2]; exact Set.inter_subset_left
  have hdim : zdim (f '' S) ≤ zdim T := by
    have := hCfin.to_subtype
    refine zdim_le_of_subset_iUnion (T := fun U : C => U.val) ?_ fun U => hmax U.val U.property
    intro z hz
    rw [hCcov] at hz
    obtain ⟨U, hU, hzU⟩ := hz
    exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hzU⟩
  obtain ⟨z, hup, hzT⟩ := (genericIn_relative_upper (num := num) (den := den) hd
    (hCirr T hT).1).nonempty
  have hzf : z ∈ f '' S := hTS hzT
  have h1 := hup hzf
  have h2 := hb z hzf
  dsimp only [f] at h1 h2 hdim ⊢
  omega

/-- Variant where each nonempty fiber contains a subset of dimension at least `b`. -/
theorem zdim_image_add_le_of_fiber_subset_ge [Infinite K] [Finite σ] [Finite τ]
    {S : Set (σ → K)} {num den : τ → MvPolynomial σ K} {b : ℕ}
    (hs : S.Nonempty) (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0)
    (hb : ∀ z ∈ ratMap num den '' S, ∃ F ⊆ {x ∈ S | ratMap num den x = z}, b ≤ zdim F) :
    zdim (ratMap num den '' S) + b ≤ zdim S :=
  zdim_image_add_le_of_fiber_ge hs hd fun z hz => by
    obtain ⟨F, hFsub, hFb⟩ := hb z hz
    exact hFb.trans (zdim_mono hFsub)

/-- Two-sided fiber dimension bound for a nonempty constructible source `S`. -/
theorem zdim_two_sided [IsAlgClosed K] [Finite σ] [Finite τ]
    {S : Set (σ → K)} {num den : τ → MvPolynomial σ K} {a b : ℕ}
    (hc : IsPolyConstructible S) (hs : S.Nonempty)
    (hd : ∀ x ∈ S, ∀ i, eval x (den i) ≠ 0)
    (hlo : ∀ z ∈ ratMap num den '' S, b ≤ zdim {x ∈ S | ratMap num den x = z})
    (hhi : ∀ z ∈ ratMap num den '' S, zdim {x ∈ S | ratMap num den x = z} ≤ a) :
    zdim (ratMap num den '' S) + b ≤ zdim S ∧ zdim S ≤ zdim (ratMap num den '' S) + a :=
  ⟨zdim_image_add_le_of_fiber_ge hs hd hlo, zdim_le_image_add_of_fiber_le hc hd hhi⟩

/-- Two-map comparison on a nonempty constructible source `S`:
if `f`-fibers have dimension `≤ a` and `g`-fibers have dimension `≥ b`, then
`zdim (g '' S) + b ≤ zdim (f '' S) + a`. -/
theorem zdim_image_add_le_image_add [IsAlgClosed K] [Finite σ] [Finite τ]
    {τ' : Type*} [Finite τ']
    {S : Set (σ → K)}
    {num₁ den₁ : τ → MvPolynomial σ K} {num₂ den₂ : τ' → MvPolynomial σ K} {a b : ℕ}
    (hc : IsPolyConstructible S) (hs : S.Nonempty)
    (hd₁ : ∀ x ∈ S, ∀ i, eval x (den₁ i) ≠ 0)
    (hd₂ : ∀ x ∈ S, ∀ j, eval x (den₂ j) ≠ 0)
    (hhi : ∀ y ∈ ratMap num₁ den₁ '' S, zdim {x ∈ S | ratMap num₁ den₁ x = y} ≤ a)
    (hlo : ∀ z ∈ ratMap num₂ den₂ '' S, b ≤ zdim {x ∈ S | ratMap num₂ den₂ x = z}) :
    zdim (ratMap num₂ den₂ '' S) + b ≤ zdim (ratMap num₁ den₁ '' S) + a :=
  (zdim_image_add_le_of_fiber_ge hs hd₂ hlo).trans (zdim_le_image_add_of_fiber_le hc hd₁ hhi)

/-! ### Chart-change dimension preservation and finite charts -/

/-- Two-sided rational equivalence between subsets of affine spaces preserves Zariski dimension. -/
theorem zdim_eq_of_ratMap_equiv [Finite σ] [Finite τ]
    {U : Set (σ → K)} {U' : Set (τ → K)}
    {num den : τ → MvPolynomial σ K} {num' den' : σ → MvPolynomial τ K}
    (hd : ∀ x ∈ U, ∀ i, eval x (den i) ≠ 0)
    (hd' : ∀ y ∈ U', ∀ j, eval y (den' j) ≠ 0)
    (hmaps : ∀ x ∈ U, ratMap num den x ∈ U')
    (hmaps' : ∀ y ∈ U', ratMap num' den' y ∈ U)
    (hl : ∀ x ∈ U, ratMap num' den' (ratMap num den x) = x)
    (hr : ∀ y ∈ U', ratMap num den (ratMap num' den' y) = y) :
    zdim U = zdim U' := by
  have him : ratMap num den '' U = U' := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hmaps x hx
    · intro y hy; exact ⟨ratMap num' den' y, hmaps' y hy, hr y hy⟩
  rw [← him]
  exact (zdim_image_eq_of_leftInverse hd (fun y hy => hd' y (him ▸ hy)) hl).symm

/-- Mutually inverse rational chart transitions commuting with a target map preserve fiber
dimensions over every point `z`. -/
theorem zdim_fiber_eq_of_ratMap_equiv [Finite σ] [Finite τ] {α : Type*}
    {U : Set (σ → K)} {U' : Set (τ → K)}
    {f : (σ → K) → α} {f' : (τ → K) → α}
    {num den : τ → MvPolynomial σ K} {num' den' : σ → MvPolynomial τ K}
    (hd : ∀ x ∈ U, ∀ i, eval x (den i) ≠ 0)
    (hd' : ∀ y ∈ U', ∀ j, eval y (den' j) ≠ 0)
    (hmaps : ∀ x ∈ U, ratMap num den x ∈ U')
    (hmaps' : ∀ y ∈ U', ratMap num' den' y ∈ U)
    (hl : ∀ x ∈ U, ratMap num' den' (ratMap num den x) = x)
    (hr : ∀ y ∈ U', ratMap num den (ratMap num' den' y) = y)
    (hcomm : ∀ x ∈ U, f' (ratMap num den x) = f x) (z : α) :
    zdim {x ∈ U | f x = z} = zdim {y ∈ U' | f' y = z} := by
  refine zdim_eq_of_ratMap_equiv
    (fun x hx => hd x hx.1) (fun y hy => hd' y hy.1)
    (fun x hx => ⟨hmaps x hx.1, (hcomm x hx.1).trans hx.2⟩)
    (fun y hy => ⟨hmaps' y hy.1, ?_⟩)
    (fun x hx => hl x hx.1) (fun y hy => hr y hy.1)
  have h1 := hcomm (ratMap num' den' y) (hmaps' y hy.1)
  rw [hr y hy.1] at h1
  exact h1.symm.trans hy.2

/-- Exact generic fiber dimension simultaneously across a finite family of affine charts
mapping to a common irreducible constructible target `V`. -/
theorem genericIn_charts_fiber_dimension [IsAlgClosed K] [Finite τ]
    {ι : Type*} [Finite ι] {σ : ι → Type*} [∀ i, Finite (σ i)]
    {S : ∀ i, Set (σ i → K)} {V : Set (τ → K)}
    {num den : ∀ i, τ → MvPolynomial (σ i) K}
    (hcS : ∀ i, IsPolyConstructible (S i)) (hcV : IsPolyConstructible V)
    (hd : ∀ i, ∀ x ∈ S i, ∀ j, eval x (den i j) ≠ 0) (hv : IsIrred V) :
    ∃ B : ∀ i, Set (Set (σ i → K)),
      (∀ i, (B i).Finite ∧
        (∀ T ∈ B i, IsIrred T ∧ IsPolyConstructible T ∧
          T = (S i ∩ ratMap (num i) (den i) ⁻¹' V) ∩ zClosure T) ∧
        S i ∩ ratMap (num i) (den i) ⁻¹' V = ⋃₀ B i) ∧
      GenericIn {z |
        (∀ i, FiberDimensionOverTarget (S i) V (ratMap (num i) (den i)) (B i) z) ∧
        ((¬ ∃ i, ∃ T ∈ B i, zClosure (ratMap (num i) (den i) '' T) = zClosure V) →
          ∀ i, {x ∈ S i | ratMap (num i) (den i) x = z} = ∅) ∧
        ((∃ i, ∃ T ∈ B i, zClosure (ratMap (num i) (den i) '' T) = zClosure V) →
          ∃ i, ∃ T ∈ B i, zClosure (ratMap (num i) (den i) '' T) = zClosure V ∧
            (∀ j, ∀ U ∈ B j, zClosure (ratMap (num j) (den j) '' U) = zClosure V →
              zdim U ≤ zdim T) ∧
            zdim {x ∈ S i | ratMap (num i) (den i) x = z} + zdim V = zdim T ∧
            ∀ j, zdim {x ∈ S j | ratMap (num j) (den j) x = z} + zdim V ≤ zdim T)} V := by
  classical
  have hchart := fun i => genericIn_fiber_dimension (num := num i) (hcS i) hcV (hd i) hv
  choose B hBfin hBprop hBcov hBgen using hchart
  refine ⟨B, fun i => ⟨hBfin i, hBprop i, hBcov i⟩, ?_⟩
  refine (GenericIn.iInter hv hBgen).mono ?_
  rintro z ⟨hz, _⟩
  have hfz : ∀ i, FiberDimensionOverTarget (S i) V (ratMap (num i) (den i)) (B i) z :=
    Set.mem_iInter.1 hz
  refine ⟨hfz, ?_, ?_⟩
  · intro hnodom i
    exact (hfz i).2.2.1 fun ⟨T, hT, hdom⟩ => hnodom ⟨i, T, hT, hdom⟩
  · rintro ⟨i₀, T₀, hT₀, hdom₀⟩
    let D : Set (Σ i, Set (σ i → K)) :=
      {p | p.2 ∈ B p.1 ∧ zClosure (ratMap (num p.1) (den p.1) '' p.2) = zClosure V}
    have hDfin : D.Finite := by
      refine (Set.finite_iUnion fun i : ι =>
        ((hBfin i).image (Sigma.mk i))).subset ?_
      rintro ⟨i, T⟩ ⟨hT, _⟩
      exact Set.mem_iUnion.2 ⟨i, T, hT, rfl⟩
    have hDne : D.Nonempty := ⟨⟨i₀, T₀⟩, hT₀, hdom₀⟩
    obtain ⟨⟨i, T⟩, ⟨hT, hdom⟩, hmax⟩ :=
      D.exists_max_image (fun p => zdim p.2) hDfin hDne
    have hmax' : ∀ j, ∀ U ∈ B j,
        zClosure (ratMap (num j) (den j) '' U) = zClosure V → zdim U ≤ zdim T :=
      fun j U hU hdomU => hmax ⟨j, U⟩ ⟨hU, hdomU⟩
    obtain ⟨_, T', hT', hdom', hmax_i, heq_i⟩ := (hfz i).2.2.2 ⟨T, hT, hdom⟩
    have hdim_eq : zdim T' = zdim T := le_antisymm (hmax' i T' hT' hdom') (hmax_i T hT hdom)
    refine ⟨i, T, hT, hdom, hmax', by omega, fun j => ?_⟩
    by_cases hdomj : ∃ U ∈ B j, zClosure (ratMap (num j) (den j) '' U) = zClosure V
    · obtain ⟨_, U, hU, hdomU, _, heq_j⟩ := (hfz j).2.2.2 hdomj
      have := hmax' j U hU hdomU
      omega
    · have hempty := (hfz j).2.2.1 hdomj
      rw [hempty, zdim_empty, zero_add]
      have hsub : T ⊆ S i ∩ ratMap (num i) (den i) ⁻¹' V := by
        rw [hBcov i]; exact Set.subset_sUnion_of_mem hT
      rw [← zdim_zClosure V, ← hdom, zdim_zClosure]
      exact zdim_image_le fun x hx => hd i x (hsub hx).1

/-- Finite-chart lower bound: if the union of images is nonempty and over every point `z` of the
union some chart fiber has dimension at least `b`, then `zdim (⋃ j, f j '' S j) + b ≤ zdim (S i)`
for some chart `i`. -/
theorem zdim_charts_image_add_le_of_fiber_ge [Infinite K] [Finite τ]
    {ι : Type*} [Finite ι] {σ : ι → Type*} [∀ i, Finite (σ i)]
    {S : ∀ i, Set (σ i → K)} {num den : ∀ i, τ → MvPolynomial (σ i) K} {b : ℕ}
    (hne : (⋃ i, ratMap (num i) (den i) '' S i).Nonempty)
    (hd : ∀ i, ∀ x ∈ S i, ∀ j, eval x (den i j) ≠ 0)
    (hb : ∀ z ∈ ⋃ i, ratMap (num i) (den i) '' S i,
      ∃ i, z ∈ ratMap (num i) (den i) '' S i ∧
        b ≤ zdim {x ∈ S i | ratMap (num i) (den i) x = z}) :
    ∃ i, zdim (⋃ j, ratMap (num j) (den j) '' S j) + b ≤ zdim (S i) := by
  set U := ⋃ i, ratMap (num i) (den i) '' S i
  obtain ⟨C, hCfin, hCirr, hCcov⟩ := exists_irred_cover U
  have hCne : C.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    rw [hCcov] at hz
    obtain ⟨T, hT, _⟩ := hz
    exact ⟨T, hT⟩
  obtain ⟨T, hT, hmax⟩ := C.exists_max_image zdim hCfin hCne
  have hTU : T ⊆ U := by rw [(hCirr T hT).2]; exact Set.inter_subset_left
  have hdimU : zdim U ≤ zdim T := by
    have := hCfin.to_subtype
    refine zdim_le_of_subset_iUnion (T := fun W : C => W.val) ?_ fun W => hmax W.val W.property
    intro z hz
    rw [hCcov] at hz
    obtain ⟨W, hW, hzW⟩ := hz
    exact Set.mem_iUnion.2 ⟨⟨W, hW⟩, hzW⟩
  have hup := GenericIn.iInter (hCirr T hT).1 fun i =>
    genericIn_relative_upper (num := num i) (den := den i) (hd i) (hCirr T hT).1
  obtain ⟨z, hzu, hzT⟩ := hup.nonempty
  obtain ⟨i, hzi, hbi⟩ := hb z (hTU hzT)
  have h1 := Set.mem_iInter.1 hzu i hzi
  exact ⟨i, by omega⟩

/-- Finite-chart upper bound: if every chart `S i` is constructible and every nonempty chart fiber
has dimension at most `a`, then every `S i` satisfies `zdim (S i) ≤ zdim (⋃ j, f j '' S j) + a`. -/
theorem zdim_charts_le_image_add_of_fiber_le [IsAlgClosed K] [Finite τ]
    {ι : Type*} [Finite ι] {σ : ι → Type*} [∀ i, Finite (σ i)]
    {S : ∀ i, Set (σ i → K)} {num den : ∀ i, τ → MvPolynomial (σ i) K} {a : ℕ}
    (hc : ∀ i, IsPolyConstructible (S i))
    (hd : ∀ i, ∀ x ∈ S i, ∀ j, eval x (den i j) ≠ 0)
    (hhi : ∀ i, ∀ z ∈ ratMap (num i) (den i) '' S i,
      zdim {x ∈ S i | ratMap (num i) (den i) x = z} ≤ a) :
    ∀ i, zdim (S i) ≤ zdim (⋃ j, ratMap (num j) (den j) '' S j) + a := by
  intro i
  have h1 := zdim_le_image_add_of_fiber_le (hc i) (hd i) (hhi i)
  have h2 := zdim_mono (Set.subset_iUnion (fun j => ratMap (num j) (den j) '' S j) i)
  omega

end Unlabeled.Zariski
