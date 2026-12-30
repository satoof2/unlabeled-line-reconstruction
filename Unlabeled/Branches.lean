module

public import Unlabeled.Separating
public import Unlabeled.Lifts
public import Unlabeled.Perm
import Mathlib.Tactic.FinCases

/-! Local branches and conormal intersections, Proposition 9. -/
@[expose] public noncomputable section
namespace Unlabeled.Branches
open Module Filter Jets
open scoped Topology Classical

variable {β : Type*} [Fintype β]
abbrev Vec (β : Type*) := β → ℂ
abbrev Space (β : Type*) := Submodule ℂ (Vec β)

theorem quotient_rank (N M : Space β) :
    finrank ℂ (N.map M.mkQ) + finrank ℂ (N ⊓ M : Space β) = finrank ℂ N := by
  have h := (M.mkQ.domRestrict N).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_eq, Submodule.range_subtype
    ] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {P M : E → Space β} {N : Space β}

private theorem line_tendsto (x v : E) :
    Tendsto (fun c : ℂ => x + c • v) (𝓝 0) (𝓝 x) := by
  have h : Continuous fun c : ℂ => x + c • v := by fun_prop
  simpa using h.tendsto 0

private theorem deriv_in {s : E → Vec β} (hs : DifferentiableAt ℂ s x) {v : E}
    (h : ∀ᶠ c in 𝓝 (0 : ℂ), s (x + c • v) ∈ N) : fderiv ℂ s x v ∈ N := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff N _).mp ?_
  intro f hf
  let φ : Vec β →L[ℂ] ℂ := LinearMap.toContinuousLinearMap f
  have e : (fun c : ℂ => φ (s (x + c • v))) =ᶠ[𝓝 0] fun _ => 0 :=
    h.mono fun _ hc => (Submodule.mem_dualAnnihilator (W := N) f).mp hf _ hc
  have he : HasDerivAt (fun c : ℂ => φ (s (x + c • v))) (φ (fderiv ℂ s x v)) 0 :=
    (φ.hasFDerivAt.comp x hs.hasFDerivAt).hasLineDerivAt v
  exact he.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq e)

variable {δ : E →ₗ[ℂ] P x →ₗ[ℂ] Vec β ⧸ P x}
  {ε : E →ₗ[ℂ] M x →ₗ[ℂ] Vec β ⧸ M x}

theorem stationary_range (hp : HasSpaceDeriv P x δ) (hm : HasSpaceDeriv M x ε)
    (hpm : ∀ᶠ y in 𝓝 x, P y ≤ M y) {v : E}
    (hpn : ∀ᶠ c in 𝓝 (0 : ℂ), P (x + c • v) ≤ N) (hz : ε v = 0) :
    LinearMap.range (δ v) ≤ (N ⊓ M x : Space β).map (P x).mkQ := by
  rintro _ ⟨⟨w,hw⟩,rfl⟩
  obtain ⟨s,hs,hS,rfl⟩ := hp.extend w hw
  rw [hp.section_eq s hs hS]
  have hsm : ∀ᶠ y in 𝓝 x, s y ∈ M y := (hpm.and hS).mono fun _ h => h.1 h.2
  have he := hm.section_eq s hs hsm hsm.self_of_nhds v
  rw [hz,LinearMap.zero_apply] at he
  exact Submodule.mem_map_of_mem
    ⟨deriv_in hs ((hpn.and ((line_tendsto x v).eventually hS)).mono fun _ h => h.1 h.2),
      (Submodule.Quotient.mk_eq_zero _).mp he.symm⟩

private theorem hyperplane {W : Space β} {f : Vec β →L[ℂ] ℂ} {w : Vec β}
    (hw : w ∈ W) (hf : f w ≠ 0) (hn : ∀ z ∈ N, f z = 0)
    (hd : finrank ℂ (N ⊔ W : Space β) ≤ finrank ℂ N + 1) :
    ∀ z ∈ W, f z = 0 → z ∈ N := by
  let U := (N ⊔ W : Space β) ⊓ LinearMap.ker f.toLinearMap
  have hle : N ≤ U := le_inf le_sup_left (fun z hz => hn z hz)
  have hlt : U < N ⊔ W := lt_of_le_not_ge inf_le_left
    (fun h => hf (h (show w ∈ N ⊔ W from (le_sup_right : W ≤ N ⊔ W) hw)).2)
  have hu := Submodule.finrank_lt_finrank_of_lt hlt
  have eq : N = U := Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) (by omega))
  intro z hz he
  rw [eq]
  exact ⟨(le_sup_right : W ≤ N ⊔ W) hz,he⟩

/-- In codimension one a single moving section transverse to N corrects
every section through the intersection. -/
theorem crossing_rank (hm : HasSpaceDeriv M x ε) (v : E)
    (hne : ¬ M x ≤ N)
    (hd : ∀ᶠ c in 𝓝 (0 : ℂ), finrank ℂ (N ⊔ M (x+c • v) : Space β) ≤ finrank ℂ N + 1)
    (hi : finrank ℂ N ≤ finrank ℂ (N ⊓ M x : Space β) + 1) :
    finrank ℂ (LinearMap.range (ε v)) ≤ 2 := by
  obtain ⟨w,hw,hn⟩ : ∃ w ∈ M x, w ∉ N := by
    by_contra! h; exact hne (fun {z} hz => h z hz)
  obtain ⟨f,hf,hfw⟩ : ∃ f ∈ N.dualAnnihilator, f w ≠ 0 := by
    by_contra! h
    exact hn ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff N _).mp h)
  let φ : Vec β →L[ℂ] ℂ := LinearMap.toContinuousLinearMap f
  have hφ : ∀ z ∈ N, φ z = 0 := (Submodule.mem_dualAnnihilator (W := N) f).mp hf
  obtain ⟨t,ht,hT,et⟩ := hm.extend w hw
  have hnz : φ (t x) ≠ 0 := by rw [et]; exact hfw
  let a : M x := ⟨w,hw⟩
  let Q := N.map (M x).mkQ
  have hle : LinearMap.range (ε v) ≤ Q ⊔ Submodule.span ℂ {ε v a} := by
    rintro _ ⟨b,rfl⟩
    obtain ⟨s,hs,hS,es⟩ := hm.extend b.val b.property
    let r := fun y => φ (s y) / φ (t y)
    let u := fun y => s y - r y • t y
    have dr : DifferentiableAt ℂ r x := by
      simp only [r, div_eq_mul_inv]
      exact (φ.differentiableAt.comp x hs).mul ((φ.differentiableAt.comp x ht).inv hnz)
    have du : DifferentiableAt ℂ u x := hs.sub (dr.smul ht)
    have hu : ∀ᶠ y in 𝓝 x, u y ∈ M y :=
      (hS.and hT).mono fun y hy => (M y).sub_mem hy.1 ((M y).smul_mem _ hy.2)
    have hun : ∀ᶠ c in 𝓝 (0 : ℂ), u (x+c • v) ∈ N := by
      have nz := (φ.continuous.continuousAt.comp ht.continuousAt).eventually_ne hnz
      filter_upwards [hd,(line_tendsto x v).eventually (hT.and (hu.and nz))] with c hdim hy
      apply hyperplane hy.1 hy.2.2 hφ hdim _ hy.2.1
      simp only [u,r,map_sub,map_smul,smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hy.2.2).symm
    have e : (⟨u x,hu.self_of_nhds⟩ : M x) = b - r x • a := by
      apply Subtype.ext
      change s x - r x • t x = b.val - r x • w
      rw [es,et]
    have he := hm.section_eq u du hu hu.self_of_nhds v
    rw [e,map_sub,map_smul] at he
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_map_of_mem (deriv_in du hun),
      _,Submodule.smul_mem _ (r x) (Submodule.subset_span (Set.mem_singleton _)),
      (eq_add_of_sub_eq he).symm⟩
  have hq := quotient_rank N (M x)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq Q (Submodule.span ℂ {ε v a})
  have ht' : finrank ℂ (Submodule.span ℂ {ε v a}) ≤ 1 :=
    (finrank_span_le_card _).trans (by simp)
  have hq' : finrank ℂ Q ≤ 1 := by unfold Q; omega
  exact (Submodule.finrank_mono hle).trans (by omega)

abbrev Motion := Vec (Fin 11)
variable {G : Type*} [AddCommGroup G] [Module ℂ G]
  {A : Motion →ₗ[ℂ] E} {L : E → Motion →ₗ[ℂ] G}
  {W : E → Space β} {d b c l : ℕ} {span : Prop}

/-- Pointwise consequences of A and B in common image coordinates.
L differentiates the partner's shortened variables. -/
structure Comparison (P W M : E → Space β) (A : Motion →ₗ[ℂ] E)
    (L : E → Motion →ₗ[ℂ] G) (d b c l : ℕ) (span : Prop) (x : E) : Prop where
  dims : (d = 1 ∧ b = 3 ∧ c = 2 ∧ l = 1) ∨
    (d = 2 ∧ b = 5 ∧ c = 3 ∧ l = 3 ∧ span)
  dimW : finrank ℂ (W x) = b
  dimM : finrank ℂ (M x) = b
  dimP : finrank ℂ (P x) = c
  left : P x ≤ W x
  right : P x ≤ M x
  fixed : ∀ a, ∀ᶠ t in 𝓝 (0 : ℂ), W (x + t • A a) = W x
  short : finrank ℂ (LinearMap.range (L x)) ≤ d
  testA : ∃ δ, HasSpaceDeriv P x δ ∧
    d + 1 ≤ finrank ℂ (LinearMap.range (δ ∘ₗ A)) ∧
    (span → (⨆ a, LinearMap.range (δ (A a))) = (W x).map (P x).mkQ)
  testB : ∃ ε, HasSpaceDeriv M x ε ∧
    (∀ a, L x a = 0 → ε (A a) = 0) ∧
    ∀ a, L x a ≠ 0 → l ≤ finrank ℂ (LinearMap.range (ε (A a)))

private theorem Comparison.stationary (h : Comparison P W M A L d b c l span x)
    (hu : ∀ᶠ y in 𝓝 x, Comparison P W M A L d b c l span y)
    (hp : HasSpaceDeriv P x δ) (a : Motion) (ha : L x a = 0) :
    LinearMap.range (δ (A a)) ≤ (W x ⊓ M x : Space β).map (P x).mkQ := by
  obtain ⟨_,hm,hz,_⟩ := h.testB
  refine stationary_range hp hm (hu.mono fun _ hy => hy.right) ?_ (hz a ha)
  filter_upwards [h.fixed a,(line_tendsto x (A a)).eventually hu] with t he ht
  exact ht.left.trans he.le

private theorem Comparison.strict (h : Comparison P W M A L d b c l span x)
    (hu : ∀ᶠ y in 𝓝 x, Comparison P W M A L d b c l span y) :
    c < finrank ℂ (W x ⊓ M x : Space β) := by
  obtain ⟨δ,hp,hr,_⟩ := h.testA
  have he : P x < W x ⊓ M x := by
    refine lt_of_le_of_ne (le_inf h.left h.right) ?_
    intro e
    have hk : LinearMap.ker (L x) ≤ LinearMap.ker (δ ∘ₗ A) := by
      intro a ha
      have hle := h.stationary hu hp a ha
      rw [← e,Submodule.mkQ_map_self] at hle
      exact LinearMap.range_eq_bot.mp (le_bot_iff.mp hle)
    have hk' := Submodule.finrank_mono hk
    have h1 := (L x).finrank_range_add_finrank_ker
    have h2 := (δ ∘ₗ A).finrank_range_add_finrank_ker
    have := h.short
    omega
  rw [← h.dimP]
  exact Submodule.finrank_lt_finrank_of_lt he

private theorem Comparison.equal (h : Comparison P W M A L d b c l span x)
    (hu : ∀ᶠ y in 𝓝 x, Comparison P W M A L d b c l span y) : W x = M x := by
  by_contra hn
  have hne : ¬ M x ≤ W x :=
    fun he => hn (Submodule.eq_of_le_of_finrank_eq he (h.dimM.trans h.dimW.symm)).symm
  have hi := h.strict hu
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (show W x ⊓ M x < W x from lt_of_le_of_ne inf_le_left (fun e =>
      hn (Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp e) (h.dimW.trans h.dimM.symm))))
  have hw := h.dimW
  rcases h.dims with ⟨_,_,_,_⟩ | ⟨_,hb,hc,hl,hspan⟩
  · omega
  obtain ⟨ε,hm,_,ht⟩ := h.testB
  have hz (a : Motion) : L x a = 0 := by
    by_contra he
    have hlow := ht a he
    have hh : ∀ᶠ t in 𝓝 (0 : ℂ),
        finrank ℂ (W x ⊔ M (x + t • A a) : Space β) ≤ finrank ℂ (W x) + 1 := by
      filter_upwards [h.fixed a,(line_tendsto x (A a)).eventually (eventually_eventually_nhds.mpr hu)]
        with t e hy
      have hy' := hy.self_of_nhds
      have hs := hy'.strict hy
      have hd := hy'.dimM
      rw [e] at hs
      have := Submodule.finrank_sup_add_finrank_inf_eq (W x) (M (x+t • A a))
      omega
    have := crossing_rank hm (A a) hne hh (by omega)
    exact (by omega : ¬ l ≤ 2) (hlow.trans this)
  obtain ⟨δ,hp,_,hs⟩ := h.testA
  have he : W x ≤ W x ⊓ M x := by
    have hmap : (W x).map (P x).mkQ ≤ (W x ⊓ M x : Space β).map (P x).mkQ := by
      rw [← hs hspan]
      exact iSup_le fun a => h.stationary hu hp a (hz a)
    have hh := Submodule.comap_mono (f := (P x).mkQ) hmap
    rw [Submodule.comap_map_mkQ,Submodule.comap_map_mkQ,sup_eq_right.mpr h.left,
      sup_eq_right.mpr (le_inf h.left h.right)] at hh
    exact hh
  exact (not_le.mpr hlt) (Submodule.finrank_mono he)

theorem comparison (hu : ∀ᶠ y in 𝓝 x, Comparison P W M A L d b c l span y) :
    ∀ᶠ y in 𝓝 x, W y = M y ∧ L y = 0 := by
  have eq : ∀ᶠ y in 𝓝 x, W y = M y :=
    (eventually_eventually_nhds.mpr hu).mono fun _ h => h.self_of_nhds.equal h
  filter_upwards [hu,eventually_eventually_nhds.mpr eq] with y h he
  refine ⟨he.self_of_nhds,LinearMap.ext fun a => ?_⟩
  change L y a = 0
  by_contra ha
  obtain ⟨ε,hm,_,ht⟩ := h.testB
  have hh : ∀ᶠ t in 𝓝 (0 : ℂ), M (y+t • A a) ≤ M y := by
    filter_upwards [h.fixed a,(line_tendsto y (A a)).eventually he] with t h1 h2
    exact (h2.symm.trans (h1.trans he.self_of_nhds)).le
  have hle := hm.range_le hh
  rw [Submodule.mkQ_map_self] at hle
  have hl := ht a ha
  rw [le_bot_iff.mp hle,finrank_bot] at hl
  rcases h.dims with ⟨_,_,_,h1⟩ | ⟨_,_,_,h1,_⟩ <;> omega

section Inverse
variable {U V Z : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

def Regular (f : U → V) (a : U) :=
  HasStrictFDerivAt f (fderiv ℂ f a) a ∧ Function.Injective (fderiv ℂ f a)

theorem regular_comp {f : U → V} {g : V → Z} {a : U}
    (hf : Regular f a) (hg : Regular g (f a)) : Regular (g ∘ f) a := by
  have h := hg.1.comp a hf.1
  unfold Regular
  unfold Function.comp
  rw [h.hasFDerivAt.fderiv]
  exact ⟨h,hg.2.comp hf.2⟩

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]

private theorem equiv_deriv {f : U → V} {a : U} (h : Regular f a)
    (hd : finrank ℂ U = finrank ℂ V) :
    ∃ e : U ≃L[ℂ] V, HasStrictFDerivAt f (e : U →L[ℂ] V) a := by
  have hb : Function.Bijective (fderiv ℂ f a).toLinearMap :=
    ⟨h.2,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp h.2⟩
  exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,h.1⟩

theorem inverse_regular {f : U → V} {a : U}
    (hu : ∀ᶠ x in 𝓝 a, Regular f x) (hd : finrank ℂ U = finrank ℂ V) :
    ∃ g : V → U, Tendsto g (𝓝 (f a)) (𝓝 a) ∧
      (∀ᶠ x in 𝓝 a, g (f x) = x) ∧ (∀ᶠ y in 𝓝 (f a), f (g y) = y ∧ Regular g y) := by
  have := FiniteDimensional.completeSpace ℂ U
  obtain ⟨e,he⟩ := equiv_deriv hu.self_of_nhds hd
  let g := he.localInverse f e a
  have hl : ∀ᶠ x in 𝓝 a, g (f x) = x := he.eventually_left_inverse
  have ht : Tendsto g (𝓝 (f a)) (𝓝 a) := he.localInverse_tendsto
  refine ⟨g,ht,hl,?_⟩
  filter_upwards [he.eventually_right_inverse,ht.eventually hu,
    ht.eventually (eventually_eventually_nhds.mpr hl)] with y hy h1 h2
  refine ⟨hy,?_⟩
  obtain ⟨e',he'⟩ := equiv_deriv h1 hd
  have h := he'.to_local_left_inverse (g := g) h2
  change f (g y) = y at hy
  rw [hy] at h
  unfold Regular
  rw [h.hasFDerivAt.fderiv]
  exact ⟨h,e'.symm.injective⟩

theorem branch_of_projection {f g : U → Z} {a b : U} (p : Z →L[ℂ] V)
    (hd : finrank ℂ U = finrank ℂ V) (he : f a = g b)
    (hf : ∀ᶠ x in 𝓝 a, Regular (p ∘ f) x)
    (hg : ∀ᶠ y in 𝓝 b, Regular (p ∘ g) y)
    (hunif : ∃ S ∈ 𝓝 a, ∃ T ∈ 𝓝 b, ∀ x ∈ S, ∀ y ∈ T, p (f x) = p (g y) → f x = g y) :
    ∃ τ : U → U, τ a = b ∧ ∀ᶠ x in 𝓝 a, Regular τ x ∧ f x = g (τ x) := by
  obtain ⟨S,hS,T,hT,hs⟩ := hunif
  obtain ⟨k,ht,hl,hr⟩ := inverse_regular hg hd
  have h0 : (p ∘ f) a = (p ∘ g) b := congrArg p he
  have hpf : Tendsto (p ∘ f) (𝓝 a) (𝓝 ((p ∘ g) b)) :=
    h0 ▸ hf.self_of_nhds.1.continuousAt
  refine ⟨k ∘ p ∘ f,show k ((p ∘ f) a) = b by rw [h0]; exact hl.self_of_nhds,?_⟩
  filter_upwards [hf,hS,hpf.eventually hr,(ht.comp hpf).eventually hT] with x hx hxS hy hyT
  exact ⟨regular_comp hx hy.2, hs x hxS _ hyT hy.1.symm⟩
end Inverse

section Separation
open Separating MvPolynomial
variable {α κ γ : Type*} [Fintype α] [Fintype κ] [Fintype γ]

def SmoothImage (V : Set (Vec β)) (κ : Type*) [Fintype κ] (y : Vec β) : Prop :=
  ∃ p : Vec β →L[ℂ] Vec κ, ∃ g : Vec κ → Vec β, 
    ∀ᶠ z in 𝓝 y, z ∈ V → g (p z) = z ∧ DifferentiableAt ℂ g (p z)

theorem smooth_of_separating [DecidableEq β] {V : Set (Vec β)} (π : κ → β)
    (F : {i : β // i ∉ Set.range π} → MvPolynomial β ℂ)
    (hF : ∀ i, F i ∈ vanishingIdeal ℂ V) {y : Vec β}
    (hb : ∀ᶠ z in 𝓝 y, Function.Bijective (fderiv ℂ (separatingMap π F) z)) :
    SmoothImage V κ y := by
  let p : Vec β →L[ℂ] Vec κ := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (π k)
  let ρ := {i : β // i ∉ Set.range π}
  let e : Vec κ →L[ℂ] Vec (κ ⊕ ρ) :=
    ContinuousLinearMap.pi (Sum.elim (fun k => ContinuousLinearMap.proj k) fun _ => 0)
  have eq (z : Vec β) (hz : z ∈ V) : e (p z) = separatingMap π F z := by
    funext q
    cases q with
    | inl => rfl
    | inr i => exact (Zariski.mem_vanishingIdeal.mp (hF i) z hz).symm
  let f := separatingMap π F
  let D := (LinearEquiv.ofBijective (fderiv ℂ f y).toLinearMap hb.self_of_nhds).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt f (D : Vec β →L[ℂ] Vec (κ ⊕ ρ)) y :=
    hasStrictFDerivAt_separatingMap π F y
  let k := hd.localInverse f D y
  refine ⟨p,k ∘ e,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hd.eventually_left_inverse,hb] with z hz hbij hv
  refine ⟨by rw [Function.comp_apply,eq z hv]; exact hz.self_of_nhds,?_⟩
  have hk : DifferentiableAt ℂ k (e (p z)) := by
    rw [eq z hv]
    let L := (LinearEquiv.ofBijective (fderiv ℂ f z).toLinearMap hbij).toContinuousLinearEquiv
    have hL : HasStrictFDerivAt f (L : Vec β →L[ℂ] Vec (κ ⊕ ρ)) z :=
      hasStrictFDerivAt_separatingMap π F z
    exact (hL.to_local_left_inverse (g := k) hz).hasFDerivAt.differentiableAt
  exact hk.comp _ e.differentiableAt

theorem smooth_generic [DecidableEq β] {V : Set (Vec β)} (π : κ → β)
    (F : {i : β // i ∉ Set.range π} → MvPolynomial β ℂ) (H : MvPolynomial β ℂ)
    (hF : ∀ i, F i ∈ vanishingIdeal ℂ V) (hn : H ∉ vanishingIdeal ℂ V)
    (hb : ∀ y, eval y H ≠ 0 → Function.Bijective (fderiv ℂ (separatingMap π F) y)) :
    Zariski.GenericIn {y | SmoothImage V κ y} V :=
  ⟨H,hn,fun _ _ h => smooth_of_separating π F hF
    (((OpenBox.continuous_eval H).continuousAt.eventually_ne h).mono hb)⟩

private theorem projected {f : Vec α → Vec β} {a : Vec α} {V : Set (Vec β)}
    (hu : ∀ᶠ x in 𝓝 a, Regular f x ∧ f x ∈ V)
    (p : Vec β →L[ℂ] Vec κ) (k : Vec κ → Vec β)
    (hk : DifferentiableAt ℂ k (p (f a))) (h : ∀ᶠ y in 𝓝 (f a), y ∈ V → k (p y) = y)
    : Regular (p ∘ f) a := by
  have hp : HasStrictFDerivAt (p ∘ f) (p.comp (fderiv ℂ f a)) a :=
    p.hasStrictFDerivAt.comp a hu.self_of_nhds.1.1
  have he : k ∘ p ∘ f =ᶠ[𝓝 a] f := by
    filter_upwards [hu,hu.self_of_nhds.1.1.continuousAt.eventually h] with x hx hy
    exact hy hx.2
  have hi : Function.Injective (fderiv ℂ (p ∘ f) a) := by
    have e := (hk.hasFDerivAt.comp a hp.hasFDerivAt).fderiv
    rw [he.fderiv_eq] at e
    have hj := hu.self_of_nhds.1.2
    rw [e] at hj
    rw [hp.hasFDerivAt.fderiv]
    exact fun _ _ h' => hj (congrArg (fderiv ℂ k (p (f a))) h')
  have hr : Regular (p ∘ f) a := ⟨by rw [hp.hasFDerivAt.fderiv]; exact hp,hi⟩
  exact hr

theorem branch {f g : Vec α → Vec β} {a b : Vec α} {V : Set (Vec β)}
    (hu : ∀ᶠ x in 𝓝 a, Regular f x ∧ f x ∈ V)
    (hv : ∀ᶠ y in 𝓝 b, Regular g y ∧ g y ∈ V)
    (he : f a = g b) (hs : SmoothImage V κ (f a)) (hd : Fintype.card α = Fintype.card κ) :
    ∃ τ : Vec α → Vec α, τ a = b ∧ ∀ᶠ x in 𝓝 a, Regular τ x ∧ f x = g (τ x) := by
  obtain ⟨p,k,hk⟩ := hs
  have aux {q : Vec α → Vec β} {c : Vec α} (hq : ∀ᶠ x in 𝓝 c, Regular q x ∧ q x ∈ V)
      (hc : f a = q c) : ∀ᶠ x in 𝓝 c, Regular (p ∘ q) x ∧ k (p (q x)) = q x := by
    have hk' := hk
    rw [hc] at hk'
    filter_upwards [eventually_eventually_nhds.mpr hq,
      hq.self_of_nhds.1.1.continuousAt.eventually (eventually_eventually_nhds.mpr hk')]
      with x hx hy
    have hz := hy.self_of_nhds hx.self_of_nhds.2
    exact ⟨projected hx p k hz.2 (hy.mono fun _ h h' => (h h').1),hz.1⟩
  have ha := aux hu rfl
  have hb := aux hv he
  apply branch_of_projection p (by simp [finrank_fintype_fun_eq_card,hd]) he
    (ha.mono fun _ h => h.1) (hb.mono fun _ h => h.1)
  exact ⟨_,ha,_,hb,fun _ hx _ hy h => hx.2.symm.trans ((congrArg k h).trans hy.2)⟩

end Separation

open Tests Separating
abbrev SourceCoord (t m : ℕ) := Vec (Idx t m)
abbrev ImageCoord (t m : ℕ) := Vec (ImageVar (5+t) (Fin m))
abbrev chartV (t m : ℕ) :=
  (imageAtlas ℂ (5+t) (Fin m)).chart (r2 (t := t)) ⁻¹' orderedVariety ℂ (5+t) (Fin m)

theorem smooth_seven : Zariski.GenericIn {y | SmoothImage (chartV 2 5) (Fin 68) y}
    (chartV 2 5) := by
  obtain ⟨_,_,π,F,H,_,hF,_,hn,_,h⟩ := exists_separating_seven_five
  exact smooth_generic π F H hF hn (fun y hy => (h y hy).2)

theorem smooth_eight : Zariski.GenericIn {y | SmoothImage (chartV 3 4) (Fin 61) y}
    (chartV 3 4) := by
  obtain ⟨_,_,π,F,H,_,hF,_,hn,_,h⟩ := exists_separating_eight_four
  exact smooth_generic π F H hF hn (fun y hy => (h y hy).2)

open scoped Matrix
theorem deriv_of_sections
    (hd : ∀ᶠ y in 𝓝 x, finrank ℂ (W y) = finrank ℂ (W x))
    (h : ∀ w ∈ W x, ∃ s : E → Vec β, DifferentiableAt ℂ s x ∧
      (∀ᶠ y in 𝓝 x, s y ∈ W y) ∧ s x = w) :
    ∃ δ, HasSpaceDeriv W x δ := by
  let B := finBasis ℂ (W x)
  choose s hs hw he using fun i => h (B i) (B i).property
  let F : E → Matrix (Fin (finrank ℂ (W x))) β ℂ := fun y => Matrix.of fun i => s i y
  have hi : Function.Injective fun a => a ᵥ* F x := by
    apply Matrix.vecMul_injective_iff.mpr
    have e : (F x).row = (W x).subtype ∘ B := funext he
    rw [e]
    exact B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (W x).subtype_injective)
  obtain ⟨R,hr⟩ := exists_right_inverse hi
  have hf : EntryDiff F x := fun i j => differentiableAt_pi.mp (hs i) j
  have hu := (hf.mul (.const R x)).eventually_det (by
    change (F x * R).det ≠ 0
    rw [hr, Matrix.det_one]; exact one_ne_zero)
  have frame : IsRowFrame W F x := by
    refine ⟨hf,hi,?_⟩
    filter_upwards [hd,hu,eventually_all.mpr hw] with y hy hR hmem
    have iy : Function.Injective fun a => a ᵥ* F y := by
      intro a b hab
      have := congrArg (fun w => w ᵥ* (R * (F y * R)⁻¹)) hab
      simpa only [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR,
        Matrix.vecMul_one] using this
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨a,rfl⟩
      change a ᵥ* F y ∈ W y
      rw [Matrix.vecMul_eq_sum]
      exact (W y).sum_mem fun i _ => (W y).smul_mem _ (hmem i)
    · rw [Jets.finrank_rowSpace iy, Fintype.card_fin, hy]
  obtain ⟨δ,hδ,_⟩ := frame.exists_deriv
  exact ⟨δ,hδ⟩

section Pull
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {f : E → D} {B : D → Space β} (e : Vec β ≃ₗ[ℂ] Vec β)

omit [Fintype β] in
theorem dim_pull (S : Space β) :
    finrank ℂ (S.comap e.toLinearMap) = finrank ℂ S := by
  have he : S.comap e.toLinearMap = S.map e.symm.toLinearMap := by
    ext w
    exact ⟨fun h => ⟨e w,h,e.symm_apply_apply w⟩,by
      rintro ⟨v,hv,rfl⟩
      exact show e (e.symm v) ∈ S by simpa⟩
  rw [he, LinearEquiv.finrank_map_eq]

theorem pull_deriv {δ : D →ₗ[ℂ] B (f x) →ₗ[ℂ] Vec β ⧸ B (f x)}
    (h : HasSpaceDeriv B (f x) δ) (hf : DifferentiableAt ℂ f x)
    (hd : ∀ᶠ y in 𝓝 x, finrank ℂ (B (f y)) = finrank ℂ (B (f x))) :
    let T := fun y => (B (f y)).comap e.toLinearMap
    ∃ ε, HasSpaceDeriv T x ε ∧ ∀ v,
      (fderiv ℂ f x v = 0 → ε v = 0) ∧
      finrank ℂ (LinearMap.range (δ (fderiv ℂ f x v))) ≤ finrank ℂ (LinearMap.range (ε v)) := by
  intro T
  let C := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have aux (w : B (f x)) : ∃ s : E → Vec β, DifferentiableAt ℂ s x ∧
      (∀ᶠ y in 𝓝 x, s y ∈ T y) ∧ s x = e.symm w ∧
      ∀ v, (fderiv ℂ f x v = 0 → fderiv ℂ s x v = 0) ∧
        δ (fderiv ℂ f x v) w = (B (f x)).mkQ (e (fderiv ℂ s x v)) := by
    obtain ⟨s,hs,hm,he⟩ := h.extend w w.property
    refine ⟨C ∘ s ∘ f,C.differentiableAt.comp x (hs.comp x hf),?_,congrArg C he,?_⟩
    · filter_upwards [hf.continuousAt.eventually hm] with y hy
      change e (e.symm (s (f y))) ∈ B (f y)
      simpa
    intro v
    rw [fderiv_comp x C.differentiableAt (hs.comp x hf), C.fderiv,
      fderiv_comp x hs hf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    refine ⟨fun hv => by rw [hv,map_zero,map_zero],?_⟩
    have eq := h.section_eq s hs hm hm.self_of_nhds (fderiv ℂ f x v)
    rw [show (⟨s (f x),hm.self_of_nhds⟩ : B (f x)) = w from Subtype.ext he] at eq
    simpa only [show ∀ a, e (C a) = a from e.apply_symm_apply] using eq
  obtain ⟨ε,hε⟩ := deriv_of_sections (W := T)
    (hd.mono fun y hy => by simp only [T,dim_pull,hy]) (by
      intro w hw
      obtain ⟨s,hs,hm,he,_⟩ := aux ⟨e w,hw⟩
      exact ⟨s,hs,hm,he.trans (e.symm_apply_apply w)⟩)
  refine ⟨ε,hε,fun v => ⟨?_,?_⟩⟩
  · intro hv
    apply LinearMap.ext
    intro w
    obtain ⟨s,hs,hm,he,hv'⟩ := aux ⟨e w,w.property⟩
    have eq : (⟨s x,hm.self_of_nhds⟩ : T x) = w :=
      Subtype.ext (he.trans (e.symm_apply_apply w))
    rw [← eq,hε.section_eq s hs hm _ v,(hv' v).1 hv,map_zero]
    rfl
  · let Q := (T x).mapQ (B (f x)) e.toLinearMap le_rfl
    apply le_trans _ (Submodule.finrank_map_le Q (LinearMap.range (ε v)))
    apply Submodule.finrank_mono
    rintro _ ⟨w,rfl⟩
    obtain ⟨s,hs,hm,_,hv⟩ := aux w
    refine ⟨_,⟨⟨s x,hm.self_of_nhds⟩,rfl⟩,?_⟩
    rw [hε.section_eq s hs hm _ v,(hv v).2]
    rfl
end Pull

section Cameras
variable {t m world short full : ℕ} [NeZero m]
abbrev unitScale (t m : ℕ) : Fin m → Fin (5+t) → ℂ := fun _ _ => 1
abbrev photo (t m : ℕ) : SourceCoord t m → ImageCoord t m :=
  imaging r2 (unitScale t m) ∘ normLift
abbrev firstN (t m : ℕ) [NeZero m] := conormalN r2 (unitScale t m) 0
abbrev firstP (t m : ℕ) [NeZero m] := conormalP r2 (unitScale t m) 0

theorem first_cut {u : SourceCoord t (m+1)} (hu : InChart r2 u) :
    firstN t m (cut u) = firstN t (m+1) u := by
  ext w
  have hg := isUnit_scaledU (α := unitScale t (m+1)) hu (fun _ _ => one_ne_zero) 0
  let z := w ᵥ* (scaledU r2 (unitScale t (m+1)) 0 u)⁻¹
  have hz : z ᵥ* scaledU r2 (unitScale t (m+1)) 0 u = w := by
    unfold z
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hg, Matrix.vecMul_one]
  have h1 := mem_conormalN (α := unitScale t m) (chart_cut hu) (fun _ _ => one_ne_zero) 0 z
  have h2 := mem_conormalN (α := unitScale t (m+1)) hu (fun _ _ => one_ne_zero) 0 z
  rw [← hz]
  exact h1.trans h2.symm

abbrev shortened (τ : SourceCoord t (m+1) → SourceCoord t (m+1)) :=
  fun y => cut (τ y)
abbrev motionMap (τ : SourceCoord t (m+1) → SourceCoord t (m+1)) :=
  fun y => (fderiv ℂ (shortened τ) y).toLinearMap ∘ₗ camDir (Fin.last m)

theorem camera_comparison
    {u : SourceCoord t (m+1)} {τ : SourceCoord t (m+1) → SourceCoord t (m+1)}
    (e : Vec (View t) ≃ₗ[ℂ] Vec (View t))
    (dims : (d = 1 ∧ b = 3 ∧ c = 2 ∧ l = 1) ∨
      (d = 2 ∧ b = 5 ∧ c = 3 ∧ l = 3 ∧ span))
    (good : ∀ᶠ y in 𝓝 u, Holds y world short full d b c l span ∧
      Holds (τ y) world short full d b c l span ∧ DifferentiableAt ℂ (shortened τ) y ∧
      firstP t (m+1) y ≤ (firstN t (m+1) (τ y)).comap e.toLinearMap ∧
      ∀ a, fderiv ℂ (photo t m) (cut (τ y)) (motionMap τ y a) = 0) :
    ∀ᶠ y in 𝓝 u, firstN t (m+1) y = (firstN t (m+1) (τ y)).comap e.toLinearMap ∧
      motionMap τ y = 0 := by
  let B := firstN t m
  let T := fun y => (B (shortened τ y)).comap e.toLinearMap
  have dim : ∀ᶠ y in 𝓝 u, finrank ℂ (B (shortened τ y)) = b := by
    filter_upwards [good] with y hy
    unfold B shortened
    rw [first_cut hy.2.1.1]
    exact (hy.2.1.2 (unitScale _ _) (fun _ _ => one_ne_zero)).1.dimN 0
  suffices ∀ᶠ y in 𝓝 u, Comparison (firstP t (m+1)) (firstN t (m+1)) T
      (camDir (Fin.last m)) (motionMap τ) d b c l span y by
    filter_upwards [comparison this,good] with y hy h
    unfold T B shortened at hy
    rwa [first_cut h.2.1.1] at hy
  filter_upwards [good,eventually_eventually_nhds.mpr dim] with y hy hd
  obtain ⟨ha,hb,hf,hp,hk⟩ := hy
  obtain ⟨ra,hA,_⟩ := ha.2 (unitScale _ _) (fun _ _ => one_ne_zero)
  obtain ⟨rb,_,δ,hδ,hB⟩ := hb.2 (unitScale _ _) (fun _ _ => one_ne_zero)
  obtain ⟨ε,hε,he⟩ := pull_deriv (f := shortened τ) (B := B) e hδ hf
    (hd.mono fun _ h => h.trans hd.self_of_nhds.symm)
  refine ⟨dims,ra.dimN 0,(dim_pull e _).trans hd.self_of_nhds,ra.dimP,
    conormalP_le ha.1 (fun _ _ => one_ne_zero) 0,?_,?_,?_,hA,ε,hε,?_,?_⟩
  · unfold T B shortened
    rwa [first_cut hb.1]
  · intro a
    filter_upwards [(line_tendsto y (camDir (Fin.last m) a)).eventually ha.1.eventually] with z hz
    apply conormalN_congr ha.1 hz (fun _ _ => one_ne_zero)
    · intro i
      have hn : (0 : Fin (m+1)) ≠ Fin.last m := by
        intro h
        exact NeZero.ne m (congrArg Fin.val h.symm)
      simp [camDir,hn]
    · intro i
      simp [camDir]
  · rw [← rb.kernelDim]
    apply Submodule.finrank_mono
    rintro _ ⟨a,rfl⟩
    exact hk a
  · exact fun a => (he (camDir (Fin.last m) a)).1
  · exact fun a h => (hB _ h (hk a)).trans (he (camDir (Fin.last m) a)).2
end Cameras

section Transport
variable {t m world short full : ℕ}

def reindex (p : Equiv.Perm β) : Vec β ≃ₗ[ℂ] Vec β where
  toFun v i := v (p i)
  invFun v i := v (p.symm i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev viewPerm (p : LinePerm (5+t)) : Equiv.Perm (View t) :=
  Equiv.prodCongr p (Equiv.refl _)

def imagePerm (g : Fin m → LinePerm (5+t)) : Equiv.Perm (ImageVar (5+t) (Fin m)) where
  toFun p := (p.1, viewPerm (g p.1) p.2)
  invFun p := (p.1, (viewPerm (g p.1)).symm p.2)
  left_inv p := by rcases p with ⟨j,i,k⟩; simp
  right_inv p := by rcases p with ⟨j,i,k⟩; simp

abbrev action (g : Fin m → LinePerm (5+t)) :=
  (reindex (imagePerm g)).toContinuousLinearEquiv.toContinuousLinearMap

theorem photo_diff {u : SourceCoord t m} (h : InChart r2 u) :
    DifferentiableAt ℂ (photo t m) u :=
  (imaging_diff r2 (unitScale t m) _ h).comp u (normLift_deriv u).differentiableAt

theorem normal_iff (u : SourceCoord t m) (ξ : ImageCoord t m) :
    ξ ∈ conormal r2 (unitScale t m) u ↔ ∀ v, ξ ⬝ᵥ fderiv ℂ (photo t m) u v = 0 := by
  simp only [conormal, diffMat, mem_annih_iff_dual, Submodule.mem_dualAnnihilator,
    LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff, Matrix.mulVecLin_apply,
    derivMatrix_mulVec]
  rfl

variable {u : SourceCoord t (m+1)} {τ : SourceCoord t (m+1) → SourceCoord t (m+1)}
    {g : Fin (m+1) → LinePerm (5+t)}

theorem transport (ha : InChart r2 u) (hb : InChart r2 (τ u)) (hr : Regular τ u)
    (he : ∀ᶠ y in 𝓝 u, photo t (m+1) (τ y) = action g (photo t (m+1) y)) :
    firstP t (m+1) u ≤ (firstN t (m+1) (τ u)).comap
      (reindex (viewPerm (g 0))).toLinearMap := by
  have eq : photo t (m+1) ∘ τ =ᶠ[𝓝 u] action g ∘ photo t (m+1) := he
  have h := eq.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp u (photo_diff hb) hr.1.hasFDerivAt.differentiableAt,
    fderiv_comp u (action g).differentiableAt (photo_diff ha), (action g).fderiv] at h
  rintro _ ⟨ξ,hξ,rfl⟩
  apply conormalP_le hb (fun _ _ => one_ne_zero) 0
  refine ⟨action g ξ, (normal_iff _ _).mpr ?_,rfl⟩
  intro v
  have surj : Function.Surjective (fderiv ℂ τ u).toLinearMap := LinearMap.injective_iff_surjective.mp hr.2
  obtain ⟨w,rfl⟩ := surj v
  have hw := DFunLike.congr_fun h w
  simp only [ContinuousLinearMap.comp_apply] at hw
  change action g ξ ⬝ᵥ fderiv ℂ (photo t (m+1)) (τ u) (fderiv ℂ τ u w) = 0
  rw [hw, ← (normal_iff _ _).mp hξ w]
  exact Equiv.sum_comp (imagePerm g) (fun i => ξ i * fderiv ℂ (photo t (m+1)) u w i)

def cutL (t m : ℕ) : SourceCoord t (m+1) →L[ℂ] SourceCoord t m :=
  LinearMap.toContinuousLinearMap {
    toFun := cut
    map_add' := by intros; funext p; cases p <;> rfl
    map_smul' := by intros; funext p; cases p <;> rfl }

theorem kernel_motion (ha : InChart r2 u) (hb : InChart r2 (τ u)) (hr : Regular τ u)
    (he : ∀ᶠ y in 𝓝 u, photo t (m+1) (τ y) = action g (photo t (m+1) y)) :
    DifferentiableAt ℂ (shortened τ) u ∧
    ∀ a, fderiv ℂ (photo t m) (cut (τ u)) (motionMap τ u a) = 0 := by
  have hf : DifferentiableAt ℂ (shortened τ) u :=
    (cutL t m).differentiableAt.comp u hr.1.hasFDerivAt.differentiableAt
  refine ⟨hf,fun a => ?_⟩
  let p := action (fun i : Fin m => g i.castSucc)
  have eq : photo t m ∘ shortened τ =ᶠ[𝓝 u] p ∘ photo t m ∘ cutL t m := by
    filter_upwards [he] with y hy
    funext i
    exact congrFun hy (i.1.castSucc,i.2)
  have h := eq.fderiv_eq (𝕜 := ℂ)
  have h1 : DifferentiableAt ℂ (photo t m) (cutL t m u) := photo_diff (chart_cut ha)
  rw [fderiv_comp (f := shortened τ) u (photo_diff (chart_cut hb)) hf,
    fderiv_comp u p.differentiableAt (h1.comp u (cutL t m).differentiableAt),
    fderiv_comp u h1 (cutL t m).differentiableAt, (cutL t m).fderiv] at h
  have hz : cutL t m (camDir (Fin.last m) a) = 0 := by
    change cut (camDir (Fin.last m) a) = (0 : SourceCoord t m)
    funext i
    rcases i with ⟨j,k⟩ | i
    · simp [cut,selectVar,camDir,Fin.castSucc_ne_last]
    · rfl
  have hw := DFunLike.congr_fun h (camDir (Fin.last m) a)
  simp only [ContinuousLinearMap.comp_apply,hz,map_zero] at hw
  exact hw

variable [NeZero m]

theorem pair_motion
    (dims : (d = 1 ∧ b = 3 ∧ c = 2 ∧ l = 1) ∨
      (d = 2 ∧ b = 5 ∧ c = 3 ∧ l = 3 ∧ span))
    (good : ∀ᶠ y in 𝓝 u, Holds y world short full d b c l span ∧
      Holds (τ y) world short full d b c l span ∧ Regular τ y ∧
      photo t (m+1) (τ y) = action g (photo t (m+1) y)) :
    ∀ᶠ y in 𝓝 u, firstN t (m+1) y = (firstN t (m+1) (τ y)).comap
      (reindex (viewPerm (g 0))).toLinearMap ∧ motionMap τ y = 0 := by
  apply camera_comparison _ dims (world := world) (short := short) (full := full)
  filter_upwards [eventually_eventually_nhds.mpr good] with y hy
  obtain ⟨ha,hb,hr,_⟩ := hy.self_of_nhds
  have he := hy.mono fun _ h => h.2.2.2
  obtain ⟨hf,hk⟩ := kernel_motion ha.1 hb.1 hr he
  exact ⟨ha,hb,hf,transport ha.1 hb.1 hr he,hk⟩

end Transport

section Orders
variable {t m world short full : ℕ}

def orderL (t : ℕ) (π : Equiv.Perm (Fin m)) : SourceCoord t m →L[ℂ] SourceCoord t m :=
  LinearMap.toContinuousLinearMap {
    toFun := reorder π
    map_add' := by intros; funext p; cases p <;> rfl
    map_smul' := by intros; funext p; cases p <;> rfl }

theorem undo (π : Equiv.Perm (Fin m)) (u : SourceCoord t m) :
    orderL t π.symm (orderL t π u) = u := by
  change reorder π.symm (reorder π u) = u
  funext i
  rcases i with ⟨j,k⟩ | i <;> simp [reorder]

theorem regular_order (π : Equiv.Perm (Fin m)) (u : SourceCoord t m) :
    Regular (orderL t π) u := by
  unfold Regular
  rw [ContinuousLinearMap.fderiv]
  exact ⟨(orderL t π).hasStrictFDerivAt,Function.LeftInverse.injective (undo π)⟩

variable [NeZero m]
def AllTests (t m world short full d b c l : ℕ) [NeZero m] (span : Prop)
    (u : SourceCoord t (m+1)) :=
  ∀ π, Holds (orderL t π u) world short full d b c l span

def Conclusion (g : Fin (m+1) → LinePerm (5+t))
    (τ : SourceCoord t (m+1) → SourceCoord t (m+1)) (y : SourceCoord t (m+1)) :=
  Regular τ y ∧ photo t (m+1) (τ y) = action g (photo t (m+1) y) ∧
    ∀ π : Equiv.Perm (Fin (m+1)),
      firstN t (m+1) (orderL t π y) = (firstN t (m+1) (orderL t π (τ y))).comap
        (reindex (viewPerm (g (π 0)))).toLinearMap ∧
      ∀ a k, fderiv ℂ τ y (camDir (π (Fin.last m)) a) (.inr k) = 0

omit [NeZero m] in
private theorem reordered_zero (π : Equiv.Perm (Fin (m+1)))
    {y : SourceCoord t (m+1)} {τ : SourceCoord t (m+1) → SourceCoord t (m+1)}
    (hr : Regular τ y)
    (hz : motionMap (orderL t π ∘ τ ∘ orderL t π.symm) (orderL t π y) = 0)
    (a : Motion) (k : NormVar t) :
    fderiv ℂ τ y (camDir (π (Fin.last m)) a) (.inr k) = 0 := by
    let R := orderL t π
    let S := orderL t π.symm
    have inv (v) : S (R v) = v := undo π v
    have hdir : S (camDir (Fin.last m) a) = camDir (π (Fin.last m)) a := by
      change reorder π.symm _ = _
      funext i
      rcases i with ⟨j,q⟩ | i <;> simp [reorder,camDir,Equiv.symm_apply_eq]
    have ht : DifferentiableAt ℂ τ (S (R y)) := by
      rw [inv]; exact hr.1.hasFDerivAt.differentiableAt
    have eq := DFunLike.congr_fun hz a
    change fderiv ℂ ((cutL t m) ∘ R ∘ τ ∘ S) (R y) (camDir (Fin.last m) a) = 0 at eq
    have hs := ht.comp (R y) S.differentiableAt
    rw [fderiv_comp _ (cutL t m).differentiableAt (R.differentiableAt.comp _ hs),
      fderiv_comp _ R.differentiableAt hs,fderiv_comp _ ht S.differentiableAt,
      R.fderiv,S.fderiv,(cutL t m).fderiv] at eq
    simp only [ContinuousLinearMap.comp_apply,hdir,inv] at eq
    exact congrFun eq (.inr k)

omit [NeZero m] in
private theorem photo_order (π : Equiv.Perm (Fin (m+1))) (z : SourceCoord t (m+1))
    (i : ImageVar (5+t) (Fin (m+1))) :
    photo t (m+1) (orderL t π z) i = photo t (m+1) z (π i.1,i.2) := by
  have h : orderL t π z = selectVar π z := rfl
  rw [h]
  exact imaging_select (r := r2) (α := unitScale t (m+1)) π z i

theorem orders_motion
    {u : SourceCoord t (m+1)} {τ : SourceCoord t (m+1) → SourceCoord t (m+1)}
    {g : Fin (m+1) → LinePerm (5+t)}
    (dims : (d = 1 ∧ b = 3 ∧ c = 2 ∧ l = 1) ∨
      (d = 2 ∧ b = 5 ∧ c = 3 ∧ l = 3 ∧ span))
    (good : ∀ᶠ y in 𝓝 u, AllTests t m world short full d b c l span y ∧
      AllTests t m world short full d b c l span (τ y) ∧ Regular τ y ∧
      photo t (m+1) (τ y) = action g (photo t (m+1) y)) :
    ∀ᶠ y in 𝓝 u, Conclusion g τ y := by
  simp only [Conclusion,eventually_and,eventually_all]
  refine ⟨good.mono fun _ h => h.2.2.1,good.mono fun _ h => h.2.2.2,fun π => ?_⟩
  let R := orderL t π
  let S := orderL t π.symm
  let σ := R ∘ τ ∘ S
  have inv (y) : S (R y) = y := undo π y
  have inv' (y) : R (S y) = y := undo π.symm y
  have ho := S.continuous.continuousAt (x := R u)
  unfold ContinuousAt at ho
  rw [inv] at ho
  have hc := pair_motion (u := R u) (τ := σ) (g := g ∘ π)
    (world := world) (short := short) (full := full) dims (by
      filter_upwards [ho.eventually good] with z hz
      obtain ⟨ha,hb,hr,he⟩ := hz
      refine ⟨?_,hb π,regular_comp (regular_comp (regular_order π.symm z) hr)
        (regular_order π _),?_⟩
      · have h := ha π
        change Holds (R (S z)) _ _ _ _ _ _ _ _ at h
        rwa [inv'] at h
      · have eq : photo t (m+1) (σ z) = action (g ∘ π) (photo t (m+1) (R (S z))) := by
          funext i
          change photo t (m+1) (orderL t π (τ (S z))) i =
            photo t (m+1) (orderL t π (S z)) (imagePerm (g ∘ π) i)
          rw [photo_order,photo_order]
          exact congrFun he (π i.1,i.2)
        rwa [inv'] at eq)
  have aux : ∀ᶠ y in 𝓝 u, firstN t (m+1) (R y) = (firstN t (m+1) (R (τ y))).comap
      (reindex (viewPerm (g (π 0)))).toLinearMap ∧
      ∀ a k, fderiv ℂ τ y (camDir (π (Fin.last m)) a) (.inr k) = 0 := by
    filter_upwards [R.continuous.continuousAt.eventually hc,good] with y hy hg
    obtain ⟨hn,hz⟩ := hy
    refine ⟨by simpa only [σ,Function.comp_apply,inv] using hn,fun a k => ?_⟩
    exact reordered_zero π hg.2.2.1 hz a k
  simpa only [eventually_and,eventually_all] using aux
end Orders

open MvPolynomial Topology
open scoped MatrixGroups
-- The witness in Separating is private. Reuse its construction here to
-- obtain an open domain for both branches.

private def stdCamVec (K : Type*) [Field K] : Fin 11 → K :=
  ![1, 0, 1, 0, 0, 1, 0, 2, 0, 0, 1]

private def stdWorldVec (K : Type*) [Field K] (t : ℕ) : NormVar t → K :=
  Sum.elim ![2, 2]
    (Sum.elim ![3, 0, 3] fun p =>
      if p.2.1 = p.2.2 then ((p.1 : ℕ) + 4 : K) else 0)

private def stdNormPoint (K : Type*) [Field K] (m t : ℕ) : NormIndex (Fin m) t → K :=
  Sum.elim (fun p => stdCamVec K p.2) (stdWorldVec K t)

private theorem normCamera_stdCamVec (K : Type*) [Field K] :
    normCamera (stdCamVec K) = !![1, 0, 1, 0; 0, 1, 0, 2; 0, 0, 1, 1] := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [normCamera, stdCamVec]

private theorem det_stdCamVec_left (K : Type*) [Field K] :
    ((normCamera (stdCamVec K)).submatrix id Fin.castSucc).det = 1 := by
  rw [normCamera_stdCamVec, Matrix.det_fin_three]
  simp

private theorem lineVec_stdNormPoint {K : Type*} [Field K] [CharZero K] (t : ℕ) (i : Fin (5 + t)) :
    let v := lineVec (normCamera (stdCamVec K)) (normLines (stdWorldVec K t) i)
    (v 2 ≠ 0) ∧
    (i = Fin.castAdd t 1 → v 0 / v 2 = -1) ∧
    (i ≠ Fin.castAdd t 1 →
      let k : ℕ := if i = Fin.castAdd t 0 then 0
        else if i = Fin.castAdd t 2 then 1
        else if i = Fin.castAdd t 3 then 2
        else if i = Fin.castAdd t 4 then 3
        else i.1 - 1
      v 0 / v 2 = -((k : K) / ((k : K) + 1))) := by
  intro v
  induction i using Fin.addCases with
  | left i =>
    fin_cases i
    · have hv : v = ![0, 0, 1] := by
        ext a; fin_cases a <;>
          simp [v, lineVec, cross_apply, normCamera_stdCamVec, normLines]
      rw [hv]
      refine ⟨by norm_num, fun h => absurd (congrArg Fin.val h) (by simp), fun _ => ?_⟩
      simp
    · have hv : v = ![-2, -1, 2] := by
        ext a; fin_cases a <;>
          simp [v, lineVec, cross_apply, normCamera_stdCamVec, normLines]
      rw [hv]
      refine ⟨by norm_num, fun _ => ?_, fun h => absurd rfl h⟩
      norm_num
    · have hv : v = ![-3, -2, 6] := by
        ext a; fin_cases a <;>
          simp [v, lineVec, cross_apply, normCamera_stdCamVec, normLines] <;> ring
      rw [hv]
      refine ⟨by norm_num, fun h => absurd (congrArg Fin.val h) (by simp), fun _ => ?_⟩
      norm_num
    · have hv : v = ![-10, -6, 15] := by
        ext a; fin_cases a <;>
          simp [v, lineVec, cross_apply, normCamera_stdCamVec, normLines, stdWorldVec] <;> ring
      rw [hv]
      refine ⟨by norm_num, fun h => absurd (congrArg Fin.val h) (by simp), fun _ => ?_⟩
      norm_num
    · have hv : v = ![-21, -13, 28] := by
        ext a; fin_cases a <;>
          simp [v, lineVec, cross_apply, normCamera_stdCamVec, normLines, stdWorldVec] <;> ring
      rw [hv]
      refine ⟨by norm_num, fun h => absurd (congrArg Fin.val h) (by simp), fun _ => ?_⟩
      norm_num
  | right q =>
    let α : K := (q : ℕ) + 4
    have hv0 : v 0 = -(α * (2 * α + 1)) := by
      simp [v, α, lineVec, cross_apply, normCamera_stdCamVec, normLines, stdWorldVec]; ring
    have hv2 : v 2 = (α + 1) * (2 * α + 1) := by
      simp [v, α, lineVec, cross_apply, normCamera_stdCamVec, normLines, stdWorldVec]; ring
    have hα1 : α + 1 ≠ 0 := by
      have : α + 1 = ((q.1 + 5 : ℕ) : K) := by simp [α]; ring
      rw [this]; exact Nat.cast_ne_zero.2 (by omega)
    have hα2 : 2 * α + 1 ≠ 0 := by
      have : 2 * α + 1 = ((2 * q.1 + 9 : ℕ) : K) := by simp [α]; ring
      rw [this]; exact Nat.cast_ne_zero.2 (by omega)
    have hne_left (a : Fin 5) : Fin.natAdd 5 q ≠ Fin.castAdd t a := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    refine ⟨by rw [hv2]; exact mul_ne_zero hα1 hα2,
      fun h => absurd h (hne_left 1), fun _ => ?_⟩
    simp only [hne_left 0, hne_left 2, hne_left 3, hne_left 4, ↓reduceIte]
    have hk : ((Fin.natAdd 5 q).1 - 1 : ℕ) = q.1 + 4 := by simp; omega
    rw [hk, hv0, hv2]
    have hcast : ((q.1 + 4 : ℕ) : K) = α := by simp [α]
    rw [hcast, neg_div]
    congr 1
    field_simp [hα1, hα2]
    rw [mul_comm α 2, mul_div_cancel_right₀ _ hα2]

private theorem stdNormPoint_mem_validNormSet (m t : ℕ) :
    stdNormPoint ℂ m t ∈ validNormSet m t := by
  refine ⟨fun j => by simp [stdNormPoint, det_stdCamVec_left],
    fun j i => (lineVec_stdNormPoint (K := ℂ) t i).1,
    fun j i₁ i₂ hne => ?_⟩
  change lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₁) 0 *
      lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₂) 2 ≠
    lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₂) 0 *
      lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₁) 2
  have h1 := lineVec_stdNormPoint (K := ℂ) t i₁
  have h2 := lineVec_stdNormPoint (K := ℂ) t i₂
  intro heq
  have hdiv : lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₁) 0 /
        lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₁) 2 =
      lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₂) 0 /
        lineVec (normCamera (stdCamVec ℂ)) (normLines (stdWorldVec ℂ t) i₂) 2 := by
    rw [div_eq_div_iff h1.1 h2.1]
    exact heq
  let idxNat : Fin (5 + t) → ℕ := fun i =>
    if i = Fin.castAdd t 0 then 0
    else if i = Fin.castAdd t 2 then 1
    else if i = Fin.castAdd t 3 then 2
    else if i = Fin.castAdd t 4 then 3
    else i.1 - 1
  have hidx_inj : ∀ a b : Fin (5 + t), a ≠ Fin.castAdd t 1 → b ≠ Fin.castAdd t 1 →
      idxNat a = idxNat b → a = b := by
    intro a b ha hb he
    have hval : ∀ c : Fin (5 + t), c ≠ Fin.castAdd t 1 →
        (c = Fin.castAdd t 0 ∧ idxNat c = 0) ∨
        (c ≠ Fin.castAdd t 0 ∧ idxNat c = c.1 - 1 ∧ 2 ≤ c.1) := by
      intro c hc
      by_cases h0 : c = Fin.castAdd t 0
      · exact Or.inl ⟨h0, by simp [idxNat, h0]⟩
      · refine Or.inr ⟨h0, ?_, ?_⟩
        · have hc0 : c.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have hc1 : c.1 ≠ 1 := fun h => hc (Fin.ext h)
          by_cases h2 : c = Fin.castAdd t 2
          · simp [idxNat, h2]
          · by_cases h3 : c = Fin.castAdd t 3
            · simp [idxNat, h3]
            · by_cases h4 : c = Fin.castAdd t 4
              · simp [idxNat, h4]
              · simp [idxNat, h0, h2, h3, h4]
        · have hc0 : c.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have hc1 : c.1 ≠ 1 := fun h => hc (Fin.ext h)
          omega
    rcases hval a ha with ⟨rfl, ha0⟩ | ⟨ha0, ha1, ha2⟩ <;>
      rcases hval b hb with ⟨rfl, hb0⟩ | ⟨hb0, hb1, hb2⟩
    · rfl
    · omega
    · omega
    · exact Fin.ext (by omega)
  have hrat_ne_neg_one : ∀ k : ℕ, -((k : ℂ) / ((k : ℂ) + 1)) ≠ -1 := by
    intro k hk
    have hden : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h1 : (k : ℂ) / ((k : ℂ) + 1) = 1 := neg_inj.1 hk
    rw [div_eq_iff hden, one_mul] at h1
    have : (k : ℂ) + 0 = (k : ℂ) + 1 := (add_zero _).trans h1
    exact zero_ne_one (add_left_cancel this)
  by_cases h11 : i₁ = Fin.castAdd t 1
  · have h21 : i₂ ≠ Fin.castAdd t 1 := fun h => hne (h11.trans h.symm)
    rw [h1.2.1 h11, h2.2.2 h21] at hdiv
    exact hrat_ne_neg_one (idxNat i₂) hdiv.symm
  · by_cases h21 : i₂ = Fin.castAdd t 1
    · rw [h1.2.2 h11, h2.2.1 h21] at hdiv
      exact hrat_ne_neg_one (idxNat i₁) hdiv
    · rw [h1.2.2 h11, h2.2.2 h21] at hdiv
      have heq_rat : (idxNat i₁ : ℂ) / ((idxNat i₁ : ℂ) + 1) =
          (idxNat i₂ : ℂ) / ((idxNat i₂ : ℂ) + 1) := neg_inj.1 hdiv
      have hd1 : (idxNat i₁ : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (idxNat i₁)
      have hd2 : (idxNat i₂ : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (idxNat i₂)
      rw [div_eq_div_iff hd1 hd2] at heq_rat
      have hnat_eq : (idxNat i₁ : ℂ) = (idxNat i₂ : ℂ) := by linear_combination heq_rat
      exact hne (hidx_inj i₁ i₂ h11 h21 (Nat.cast_injective hnat_eq))


open Zariski
section Good
variable {t m world short full : ℕ} [NeZero m]

def Ready (t m world short full d b c l : ℕ) [NeZero m] (span : Prop)
    (u : SourceCoord t (m+1)) :=
  ∀ᶠ x in 𝓝 u, AllTests t m world short full d b c l span x ∧
    Regular (photo t (m+1)) x ∧ photo t (m+1) x ∈ chartV t (m+1)

theorem ready_generic
    (ht : GenericIn {u | AllTests t m world short full d b c l span u} Set.univ) :
    GenericIn {u | Ready t m world short full d b c l span u} Set.univ := by
  have hv : GenericIn (validNormSet (m+1) t) Set.univ :=
    genericOn_zariski_iff.1 (GenericOn.of_isOpen (isOpen_zariski_validNormSet _ _)
      ⟨_,trivial,stdNormPoint_mem_validNormSet _ _⟩)
  obtain ⟨p,hp,h⟩ := ht.inter isIrred_univ hv
  refine ⟨p,hp,fun u _ hu => ?_⟩
  unfold Ready
  filter_upwards [(OpenBox.continuous_eval p).continuousAt.eventually_ne hu] with x hx
  obtain ⟨ha,hv⟩ := h x trivial hx
  have ho : orderL t (Equiv.refl _) x = x := by
    change reorder (Equiv.refl _) x = x
    funext i; cases i <;> rfl
  have hr := ha (Equiv.refl _)
  rw [ho] at hr
  have he : photo t (m+1) = ratMap (normImgNum ℂ (m+1) t) (normImgDen ℂ (m+1) t) :=
    funext imaging_normLift_eq_ratMap
  refine ⟨ha,⟨?_,(hr.2 (unitScale _ _) (fun _ _ => one_ne_zero)).1.inj⟩,?_⟩
  · rw [he]
    exact hasStrictFDerivAt_ratMap _ _ ((inChart_r2_iff_normImgDen x).mp hr.1)
  · rw [he]
    exact subset_orderedVariety (validNormSet_maps_to_orderedImage _ _ ⟨x,hv,rfl⟩)
end Good

theorem avoid_bad {ι σ β : Type} [Finite ι] [Finite σ] [Finite β]
    {V : Set (Vec β)} (hi : IsIrred V) (hd : zdim V = Nat.card σ) (hp : 0 < zdim V)
    (num den : ι → β → MvPolynomial σ ℂ) (U : ι → Set (Vec σ))
    (hu : ∀ i, GenericIn (U i) Set.univ) :
    GenericIn {y | ∀ i x, (∀ j, eval x (den i j) ≠ 0) →
      ratMap (num i) (den i) x = y → x ∈ U i} V := by
  let S := fun i => {x | (∀ j, eval x (den i j) ≠ 0) ∧ x ∉ U i}
  have hs (i) : zdim (S i) < zdim V := by
    by_cases h : (Set.univ \ U i).Nonempty
    · have hlt := (hu i).zdim_diff_lt isIrred_univ h
      rw [zdim_univ, ← hd] at hlt
      exact lt_of_le_of_lt (zdim_mono (show S i ⊆ Set.univ \ U i from
        fun _ hx => ⟨trivial,hx.2⟩)) hlt
    · rw [show S i = ∅ from Set.eq_empty_of_forall_notMem fun x hx =>
        h ⟨x,trivial,hx.2⟩,zdim_empty]
      exact hp
  apply (genericIn_compl_iUnion_image (σ := fun _ => σ) (num := num) (den := den)
    (S := S) (fun _ _ hx => hx.1) hi hs).mono
  rintro y ⟨hy,_⟩ i x hx he
  exact by_contra fun hn => hy (Set.mem_iUnion.mpr ⟨i,x,⟨hx,hn⟩,he⟩)

section Lift
variable {t m : ℕ}
abbrev chart (t m : ℕ) := (imageAtlas ℂ (5+t) (Fin m)).chart (r2 (t := t))
abbrev SceneT (t m : ℕ) := Scene ℂ (5+t) (Fin m)

private theorem image_ratio {s : SceneT t m} {w : NormVar t → ℂ}
    (hs_world : s.world = normWorld w)
    {q : Fin m → Fin (5+t) → Fin 3} {y : ImageCoord t m}
    (hs_ord : s.ordered = (imageAtlas ℂ (5+t) (Fin m)).chart q y)
    (j : Fin m) (i : Fin (5+t)) {C : Matrix (Fin 3) (Fin 4) ℂ}
    {u : ℂˣ} (hu : u.val • (s.camera j).matrix = C) :
    lineVec C (normLines w i) (q j i) ≠ 0 ∧
    ∀ k, lineVec C (normLines w i) ((q j i).succAbove k) /
      lineVec C (normLines w i) (q j i) = y (j,i,k) := by
      have hord_ji := congrFun (congrFun hs_ord j) i
      have hcam_mk : s.camera j = Camera.mk' (s.camera j).matrix (s.camera j).rank_matrix :=
        (Camera.ext (s.camera j).point.mk_rep).symm
      have hvis := (s.valid j).visible i
      have hbasis : (s.world i).IsBasis (normLines w i 0) (normLines w i 1) := by
        rw [hs_world]; exact normWorld_isBasis w i
      have hmk_img : s.ordered j i =
          Projectivization.mk ℂ (imageVec (s.camera j).matrix (normLines w i 0) (normLines w i 1))
            ((visible_mk'_iff (s.camera j).rank_matrix hbasis).1 (hcam_mk ▸ hvis)) := by
        change imageLine (s.camera j) (s.world i) hvis = _
        have h : ∀ hv' : Visible (Camera.mk' (s.camera j).matrix (s.camera j).rank_matrix) (s.world i),
            imageLine _ (s.world i) hv' =
              Projectivization.mk ℂ (imageVec (s.camera j).matrix (normLines w i 0) (normLines w i 1)) _ :=
          fun hv' => imageLine_mk (s.camera j).rank_matrix hbasis hv'
        have transport {c d : Camera ℂ} (e : c = d) (hv : Visible c (s.world i)) :
            imageLine c _ hv = imageLine d _ (e ▸ hv) := by subst d; rfl
        exact (transport hcam_mk hvis).trans (h _)
      rw [hmk_img] at hord_ji
      change Projectivization.mk ℂ (imageVec (s.camera j).matrix (normLines w i 0) (normLines w i 1)) _ =
        Projectivization.mk ℂ (homog (d := 2) (q j i) fun k => y (j, i, k)) _ at hord_ji
      obtain ⟨v, hv⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 hord_ji
      have hscale : lineVec C (normLines w i) =
          (u.val * u.val * v.val) • homog (d := 2) (q j i) (fun k => y (j, i, k)) := by
        funext a
        rw [← hu]
        have hl : lineVec (u.val • (s.camera j).matrix) (normLines w i) a =
            (u.val * u.val) * imageVec (s.camera j).matrix (normLines w i 0) (normLines w i 1) a := by
          fin_cases a <;> simp [lineVec, imageVec, cross_apply, Matrix.smul_mulVec] <;> ring
        have hva := congrFun hv a
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at hva ⊢
        change lineVec (u.val • (s.camera j).matrix) (normLines w i) a = _
        rw [hl, ← hva, mul_assoc]; ring
      have huv : u.val * u.val * v.val ≠ 0 :=
        mul_ne_zero (mul_ne_zero u.ne_zero u.ne_zero) v.ne_zero
      have hq_val : lineVec C (normLines w i) (q j i) = u.val * u.val * v.val := by
        have := congrFun hscale (q j i)
        simpa [homog_same] using this
      refine ⟨hq_val ▸ huv, fun k => ?_⟩
      have hk_val : lineVec C (normLines w i) ((q j i).succAbove k) =
          (u.val * u.val * v.val) * y (j, i, k) := by
        have := congrFun hscale ((q j i).succAbove k)
        simpa [homog_succAbove] using this
      rw [hk_val, hq_val, mul_div_cancel_left₀ _ huv]

theorem generic_pivot (hi : IsIrred (chartV t m))
    (hd : zdim (chartV t m) = Nat.card (Idx t m)) (hp : 0 < zdim (chartV t m)) :
    GenericIn {y | ∀ (s : SceneT t m) (w : NormVar t → ℂ),
      s.world = normWorld w → s.ordered = chart t m y →
      ∀ j, (s.camera j).matrix 2 3 ≠ 0} (chartV t m) := by
  let q := r2 (t := t) (m := m)
  let camP (p_c : Fin m → Fin 12) (j : Fin m) :
      Matrix (Fin 3) (Fin 4) (MvPolynomial (NormIndex (Fin m) t) ℂ) :=
    matOf (homog (d := 11) (p_c j) fun k => X (.inl (j, k)))
  let vecP (p_c : Fin m → Fin 12) (j : Fin m) (i : Fin (5 + t)) (a : Fin 3) :
      MvPolynomial (NormIndex (Fin m) t) ℂ :=
    lineVec (camP p_c j) (normLines (fun k => X (.inr k)) i) a
  let numP (p_c : Fin m → Fin 12) : ImageVar (5 + t) (Fin m) → MvPolynomial (NormIndex (Fin m) t) ℂ :=
    fun v => vecP p_c v.1 v.2.1 ((q v.1 v.2.1).succAbove v.2.2)
  let denP (p_c : Fin m → Fin 12) : ImageVar (5 + t) (Fin m) → MvPolynomial (NormIndex (Fin m) t) ℂ :=
    fun v => vecP p_c v.1 v.2.1 (q v.1 v.2.1)
  have hvec_eval (p_c : Fin m → Fin 12) (x : NormIndex (Fin m) t → ℂ) (j : Fin m)
      (i : Fin (5 + t)) (a : Fin 3) :
      eval x (vecP p_c j i a) =
        lineVec (matOf (homog (d := 11) (p_c j) fun k => x (.inl (j, k))))
          (normLines (fun k => x (.inr k)) i) a := by
    simp only [vecP, map_lineVec]
    congr 1
    · ext r col
      simp only [camP, Matrix.map_apply, matOf, Matrix.of_apply]
      have hh := congrFun (map_homog (eval x) (p_c j) (fun k => X (.inl (j, k))))
        (finProdFinEquiv (m := 3) (n := 4) (r, col))
      simpa [Function.comp_def] using hh
    · funext s b
      simpa [Function.comp_def] using map_normLines (eval x) (fun k => X (.inr k)) i s b

  let U := fun p : Fin m → Fin 12 => {x : SourceCoord t m |
    ∀ j, eval x (camP p j 2 3) ≠ 0}
  have hg (p) : GenericIn (U p) Set.univ := by
    change GenericIn {x | ∀ j, eval x (camP p j 2 3) ≠ 0} _
    rw [show {x | ∀ j, eval x (camP p j 2 3) ≠ 0} =
      ⋂ j, {x | eval x (camP p j 2 3) ≠ 0} by ext; simp]
    apply GenericIn.iInter isIrred_univ
    intro j
    refine ⟨camP p j 2 3,fun hn => ?_,fun _ _ h => h⟩
    have he := mem_vanishingIdeal.mp hn (fun _ => 1) trivial
    have hh := congrFun (map_homog (eval (fun _ => (1 : ℂ))) (p j)
      (fun k => (X (.inl (j,k)) : MvPolynomial (Idx t m) ℂ)))
      (finProdFinEquiv (m := 3) (n := 4) (2,3))
    have ho : homog (d := 11) (p j) (fun _ => (1 : ℂ)) = fun _ => 1 := by
      funext i
      cases Fin.eq_self_or_eq_succAbove (p j) i with
      | inl h => rw [h,homog_same]
      | inr h => obtain ⟨k,rfl⟩ := h; rw [homog_succAbove]
    simp only [Function.comp_def, eval_X, ho] at hh
    exact one_ne_zero (hh.symm.trans he)
  apply (avoid_bad hi hd hp numP denP U hg).mono
  rintro y ⟨hy,_⟩ s w hw he
  have aux : ∀ j, (s.camera j).matrix 2 3 ≠ 0 := by
    obtain ⟨p_c, c_coord, hc_eq⟩ := ((matAtlas ℂ).pi (Fin m)).cover fun j => (s.camera j).point
    let x : NormIndex (Fin m) t → ℂ := Sum.elim c_coord w
    have hcam_eq (j : Fin m) :
        ∃ u : ℂˣ, u.val • (s.camera j).matrix =
          matOf (homog (d := 11) (p_c j) fun k => x (.inl (j, k))) := by
      have h1 : (s.camera j).point =
          Projectivization.mk ℂ (matOf (homog (d := 11) (p_c j) fun k => c_coord (j, k))) _ :=
        congrFun hc_eq.symm j
      exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1
        (h1.symm.trans (s.camera j).point.mk_rep.symm)

    have hrel (j : Fin m) (i : Fin (5+t)) :
        eval x (vecP p_c j i (q j i)) ≠ 0 ∧
        ∀ k : Fin 2, eval x (vecP p_c j i ((q j i).succAbove k)) /
          eval x (vecP p_c j i (q j i)) = y (j,i,k) := by
      simp only [hvec_eval]
      obtain ⟨u,hu⟩ := hcam_eq j
      exact image_ratio hw he j i hu
    have hU := hy p_c x (fun v => (hrel v.1 v.2.1).1)
      (funext fun v => (hrel v.1 v.2.1).2 v.2.2)
    intro j hj
    obtain ⟨u,hu⟩ := hcam_eq j
    apply hU j
    have hh := congrFun (map_homog (eval x) (p_c j) (fun k => X (.inl (j,k))))
      (finProdFinEquiv (m := 3) (n := 4) (2,3))
    have hz := congrFun (congrFun hu.symm 2) 3
    simp only [Matrix.smul_apply,smul_eq_mul,hj,mul_zero] at hz
    simpa [Function.comp_def,camP,matOf] using
      (show eval x (camP p_c j 2 3) = _ from hh).trans (by simpa [Function.comp_def,matOf] using hz)
  exact aux

abbrev DataT (t m : ℕ) := OrderedData ℂ (5+t) (Fin m)
abbrev atlasT (t m : ℕ) := imageAtlas ℂ (5+t) (Fin m)
abbrev variety (t m : ℕ) := orderedVariety ℂ (5+t) (Fin m)

def HasWorld (s : SceneT t m) :=
  ∃ (g : PGL(4, ℂ)) (w : NormVar t → ℂ), (g • s).world = normWorld w

theorem generic_world (hm : 2 ≤ m) (hi : IsIrred (chartV t m))
    (hd : 4 * (5+t) + 11*m - 15 ≤ zdim (chartV t m)) :
    GenericOn (atlasT t m).topology
      {h | ∀ s : SceneT t m, s.ordered = h → HasWorld s} (variety t m) := by
  have hinv : IsSceneInvariant (HasWorld (m := m) (t := t)) := by
    rintro g s ⟨k,w,hw⟩
    exact ⟨k * g⁻¹,w,by rw [mul_smul,inv_smul_smul]; exact hw⟩
  have hgen : GenericOn (sourceAtlas ℂ (5+t) (Fin m)).topology
      (Scene.toSource '' {s : SceneT t m | HasWorld s}) (validSet ℂ (5+t) (Fin m)) := by
    obtain ⟨O,ho,hn,h⟩ := exists_open_normalizable (F := ℂ) m t
    let := (sourceAtlas ℂ (5+t) (Fin m)).topology
    obtain ⟨p,hp,hv⟩ := dense_validSet.inter_open_nonempty _ ho hn
    refine ⟨O,ho,⟨p,hv,hp⟩,?_⟩
    rintro _ ⟨⟨s,rfl⟩,hs⟩
    obtain ⟨g,w,_,_,hw⟩ := (h s hs).exists_normWorld (by norm_num)
    exact ⟨s,⟨Matrix.ProjGenLinGroup.mk g,w,hw⟩,rfl⟩
  have hd' : 4*(5+t) + 11 * Fintype.card (Fin m) - 15 ≤
      (atlasT t m).zdim (variety t m) := by
    rw [Fintype.card_fin,Atlas.zdim_eq_chart_zdim _ isIrreducible_orderedVariety hi.nonempty]
    exact hd
  have hj : (⟨0,by omega⟩ : Fin m) ≠ ⟨1,by omega⟩ := by simp
  apply (genericOn_lifts_control_scene hj (by omega) hd'
    (P := fun _ : Unit => HasWorld) (fun _ => hinv) (fun _ => hgen)).mono
  exact fun _ h s hs => (h.2.2 s hs).2.2 ()

def Represents (s : SceneT t m) (x : SourceCoord t m) :=
  ∃ g : PGL(4, ℂ), (g • s).world = normWorld (fun k => x (.inr k)) ∧
    ∀ j, ∃ u : ℂˣ, u.val • ((g • s).camera j).matrix =
      normCamera (fun k => x (.inl (j,k)))

theorem represents_photo {s : SceneT t m} {x : SourceCoord t m} {y : ImageCoord t m}
    (h : Represents s x) (he : s.ordered = chart t m y) :
    InChart r2 x ∧ photo t m x = y := by
  obtain ⟨g,hw,hc⟩ := h
  have ho : (g • s).ordered = chart t m y := (Scene.ordered_smul g s).trans he
  have hr (j i) := image_ratio hw ho j i (hc j).choose_spec
  refine ⟨fun j i => (hr j i).1,?_⟩
  change imaging r2 (fun _ _ => (1 : ℂ)) (normLift x) = y
  rw [imaging_normLift_eq_ratMap]
  funext v
  simp only [ratMap,eval_normImgNum,eval_normImgDen]
  exact (hr v.1 v.2.1).2 v.2.2

def Covered (t m : ℕ) (U : Set (SourceCoord t m)) (y : ImageCoord t m) :=
  (∀ s : SceneT t m, s.ordered = chart t m y → ∃ x, Represents s x) ∧
  ∀ x, InChart r2 x → photo t m x = y → x ∈ U

theorem generic_covered (hm : 2 ≤ m) (hi : IsIrred (chartV t m))
    (hd : zdim (chartV t m) = Nat.card (Idx t m))
    (hl : 4 * (5+t) + 11*m - 15 ≤ zdim (chartV t m))
    {U : Set (SourceCoord t m)} (hu : GenericIn U Set.univ)
    {V : Set (ImageCoord t m)} (hv : GenericIn V (chartV t m)) :
    GenericOn (atlasT t m).topology
      {h | ∃ y, chart t m y = h ∧ y ∈ V ∧ Covered t m U y} (variety t m) := by
  have hp : 0 < zdim (chartV t m) := by omega
  have ha := avoid_bad hi hd hp (fun _ : Unit => normImgNum ℂ m t)
    (fun _ => normImgDen ℂ m t) (fun _ => U) (fun _ => hu)
  have hg := (generic_pivot hi hd hp).inter hi (ha.inter hi hv)
  have hc : GenericOn (atlasT t m).topology
      {h | ∃ y, chart t m y = h ∧ y ∈ V ∧
        (∀ (s : SceneT t m) w, s.world = normWorld w → s.ordered = h →
          ∀ j, (s.camera j).matrix 2 3 ≠ 0) ∧
        ∀ x, InChart r2 x → photo t m x = y → x ∈ U} (variety t m) := by
    apply (atlasT t m).genericOn_of_chart_genericIn r2
    apply hg.mono
    rintro y ⟨⟨h1,h2,h3⟩,_⟩
    refine ⟨y,rfl,h3,h1,fun x hx he => h2 () x ((inChart_r2_iff_normImgDen x).mp hx) ?_⟩
    exact (imaging_normLift_eq_ratMap x).symm.trans he
  apply (GenericOn.inter isIrreducible_orderedVariety (generic_world hm hi hl) hc).mono
  rintro _ ⟨_,hw,y,rfl,hy,hpiv,hgood⟩
  refine ⟨y,rfl,hy,?_,hgood⟩
  intro s hs
  obtain ⟨g,w,hgw⟩ := hw s hs
  have hne := hpiv (g • s) w hgw ((Scene.ordered_smul g s).trans hs)
  choose z hz using fun j => (exists_normCamera (hne j)).exists
  refine ⟨Sum.elim (fun p => z p.1 p.2) w,g,hgw,fun j => ?_⟩
  let u : ℂˣ := Units.mk0 _ (hne j)
  refine ⟨u⁻¹,?_⟩
  change u⁻¹ • ((g • s).camera j).matrix = normCamera (z j)
  have he : ((g • s).camera j).matrix = u • normCamera (z j) := hz j
  rw [he,inv_smul_smul]
end Lift

section Main
variable {t m world short full : ℕ}

theorem chart_action (g : Fin m → LinePerm (5+t)) (y : ImageCoord t m) :
    chart t m (action g y) = relabel g (chart t m y) := rfl

theorem regular_action (g : Fin m → LinePerm (5+t)) (y : ImageCoord t m) :
    Regular (action g) y := by
  unfold Regular
  rw [ContinuousLinearMap.fderiv]
  exact ⟨(action g).hasStrictFDerivAt,(reindex (imagePerm g)).injective⟩

def Stable (g : Fin m → LinePerm (5+t)) :=
  relabel g '' variety t m = variety t m

theorem all_stable {U : Set (DataT t m)}
    (hu : GenericOn (atlasT t m).topology U (variety t m)) :
    GenericOn (atlasT t m).topology
      {h | h ∈ U ∧ ∀ g : Fin m → LinePerm (5+t), Stable g → relabel g h ∈ U}
      (variety t m) := by
  let S := {g : Fin m → LinePerm (5+t) // Stable g}
  have hg : GenericOn (atlasT t m).topology
      (⋂ g : S, relabel g.val ⁻¹' U) (variety t m) := by
    apply GenericOn.iInter isIrreducible_orderedVariety
    intro g
    have he : relabel g.val '' variety t m = variety t m := g.property
    apply hu.preimage_of_dominant (continuous_relabel g.val) he.subset
    rw [he]
    exact @subset_closure _ (atlasT t m).topology _
  apply (GenericOn.inter isIrreducible_orderedVariety hu hg).mono
  exact fun _ h => ⟨h.2.1,fun g h' => Set.mem_iInter.mp h.2.2 ⟨g,h'⟩⟩

variable [NeZero m]
def Matched (g : Fin (m+1) → LinePerm (5+t)) (u v : SourceCoord t (m+1)) :=
  ∃ τ ρ : SourceCoord t (m+1) → SourceCoord t (m+1),
    τ u = v ∧ ρ v = u ∧
    (∀ᶠ x in 𝓝 u, ρ (τ x) = x ∧ Conclusion g τ x) ∧
    ∀ᶠ y in 𝓝 v, τ (ρ y) = y ∧ Regular ρ y

theorem match_ready {u v : SourceCoord t (m+1)} {g : Fin (m+1) → LinePerm (5+t)}
    (dims : (d = 1 ∧ b = 3 ∧ c = 2 ∧ l = 1) ∨
      (d = 2 ∧ b = 5 ∧ c = 3 ∧ l = 3 ∧ span))
    (hc : Fintype.card (Idx t (m+1)) = full)
    (hu : Ready t m world short full d b c l span u)
    (hv : Ready t m world short full d b c l span v)
    (hg : Stable g) (he : action g (photo t (m+1) u) = photo t (m+1) v)
    (hs : SmoothImage (chartV t (m+1)) (Fin full) (photo t (m+1) v)) :
    Matched g u v := by
  have h1 : ∀ᶠ x in 𝓝 u, Regular (action g ∘ photo t (m+1)) x ∧
      action g (photo t (m+1) x) ∈ chartV t (m+1) := by
    filter_upwards [hu] with x hx
    refine ⟨regular_comp hx.2.1 (regular_action _ _),?_⟩
    change chart t (m+1) _ ∈ variety t (m+1)
    rw [chart_action]
    exact hg.subset ⟨_,hx.2.2,rfl⟩
  have h2 := hv.mono fun _ h => h.2
  rw [← he] at hs
  obtain ⟨τ,hτ,ht⟩ := branch (f := action g ∘ photo t (m+1)) (g := photo t (m+1))
    h1 h2 he hs (hc.trans (Fintype.card_fin full).symm)
  have ht' := ht.mono fun _ h => h.1
  obtain ⟨ρ,_,hi,hj⟩ := inverse_regular ht' rfl
  rw [hτ] at hj
  refine ⟨τ,ρ,hτ,by rw [← hτ]; exact hi.self_of_nhds,hi.and ?_,hj⟩
  apply orders_motion (world := world) (short := short) (full := full) dims
  rw [← hτ] at hv
  filter_upwards [hu,ht,ht'.self_of_nhds.1.hasFDerivAt.continuousAt.eventually hv]
    with x hx h hy
  exact ⟨hx.1,hy.1,h.1,h.2.symm⟩

/-- Every lift on either side has a representative, and every pair of representatives
admits a local branch with the conormal and differential identities on a neighborhood. -/
def Middle (t m : ℕ) [NeZero m] (h : DataT t (m+1)) :=
  h ∈ orderedImage ℂ (5+t) (Fin (m+1)) ∧
  ∀ g : Fin (m+1) → LinePerm (5+t), Stable g →
    relabel g h ∈ orderedImage ℂ (5+t) (Fin (m+1)) ∧
    (∀ s : SceneT t (m+1), s.ordered = h → ∃ x, Represents s x) ∧
    (∀ s : SceneT t (m+1), s.ordered = relabel g h → ∃ x, Represents s x) ∧
    ∀ (s s' : SceneT t (m+1)) (u v : SourceCoord t (m+1)),
      s.ordered = h → s'.ordered = relabel g h → Represents s u → Represents s' v →
      Matched g u v

theorem middle_generic
    (dims : (d = 1 ∧ b = 3 ∧ c = 2 ∧ l = 1) ∨
      (d = 2 ∧ b = 5 ∧ c = 3 ∧ l = 3 ∧ span))
    (hi : IsIrred (chartV t (m+1))) (hd : zdim (chartV t (m+1)) = full)
    (hc : Fintype.card (Idx t (m+1)) = full)
    (ht : GenericIn {u | AllTests t m world short full d b c l span u} Set.univ)
    (hs : GenericIn {y | SmoothImage (chartV t (m+1)) (Fin full) y} (chartV t (m+1))) :
    GenericOn (atlasT t (m+1)).topology {h | Middle t m h} (variety t (m+1)) := by
  have hd' : zdim (chartV t (m+1)) = Nat.card (Idx t (m+1)) := by
    rw [Nat.card_eq_fintype_card,hc,hd]
  have hl : 4 * (5+t) + 11*(m+1) - 15 ≤ zdim (chartV t (m+1)) := by
    rw [hd',Nat.card_eq_fintype_card,card_normIndex]
    omega
  have hgen := all_stable (generic_covered (by have := NeZero.ne m; omega)
    hi hd' hl (ready_generic ht) hs)
  apply (GenericOn.inter isIrreducible_orderedVariety genericOn_relabel_iff hgen).mono
  rintro h ⟨_,⟨him,hperm⟩,⟨y,hy,_,hr,ha⟩,hall⟩
  refine ⟨him,fun g hg => ?_⟩
  obtain ⟨z,hz,hs',hr',hb⟩ := hall g hg
  refine ⟨(hperm g).mpr hg,fun s h => hr s (h.trans hy.symm),
    fun s h => hr' s (h.trans hz.symm),?_⟩
  intro s s' u v h1 h2 h3 h4
  obtain ⟨hu,eu⟩ := represents_photo h3 (h1.trans hy.symm)
  obtain ⟨hv,ev⟩ := represents_photo h4 (h2.trans hz.symm)
  apply match_ready dims hc (ha u hu eu) (hb v hv ev) hg
  · rw [eu,ev]
    apply (atlasT t (m+1)).injective r2
    exact (chart_action g y).trans ((congrArg (relabel g) hy).trans hz.symm)
  · rwa [ev]
end Main

theorem middle_seven :
    GenericOn (atlasT 2 5).topology {h | Middle 2 4 h} (variety 2 5) := by
  exact middle_generic (world := 13) (short := 56) (full := 68)
    (d := 1) (b := 3) (c := 2) (l := 1) (span := False)
    (.inl ⟨rfl,rfl,rfl,rfl⟩) exists_separating_seven_five.1
    zdim_orderedVariety_seven_five (by rw [card_normIndex]) seven_tests smooth_seven

theorem middle_eight :
    GenericOn (atlasT 3 4).topology {h | Middle 3 3 h} (variety 3 4) := by
  exact middle_generic (world := 17) (short := 48) (full := 61)
    (d := 2) (b := 5) (c := 3) (l := 3) (span := True)
    (.inr ⟨rfl,rfl,rfl,rfl,trivial⟩) exists_separating_eight_four.1
    zdim_orderedVariety_eight_four (by rw [card_normIndex]) eight_tests smooth_eight

end Unlabeled.Branches
