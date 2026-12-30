module

public import Unlabeled.Bigraded
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Exact.Sequence

/-!
# From the standard opens to large bidegrees

A finite sequence of finitely generated bigraded modules over `R k` whose localizations at every
`Q_i R_j` are exact is exact, ends included, in all sufficiently large bidegrees.
-/

@[expose] public section
noncomputable section
namespace Unlabeled.EventualExact
open MvPolynomial Module Bigraded Function
open scoped Pointwise

variable {k : ℕ}

/-! ### Large bidegrees -/

/-- `P` holds in every bidegree with both entries beyond a common threshold. -/
def Large (P : D → Prop) : Prop :=
  ∃ B : ℕ, ∀ u : D, (B : ℤ) ≤ u.1 → (B : ℤ) ≤ u.2 → P u

theorem Large.mono {P Q : D → Prop} (h : Large P) (hq : ∀ u, P u → Q u) : Large Q :=
  h.imp fun _ hB u h₁ h₂ => hq u (hB u h₁ h₂)

/-- Finitely many statements have a common threshold. -/
theorem Large.all {ι : Type*} [Finite ι] {P : ι → D → Prop} (h : ∀ i, Large (P i)) :
    Large fun u => ∀ i, P i u := by
  choose B hB using h
  obtain ⟨C, hC⟩ := Finite.exists_le B
  exact ⟨C, fun u h₁ h₂ i => hB i u ((Int.ofNat_le.2 (hC i)).trans h₁)
    ((Int.ofNat_le.2 (hC i)).trans h₂)⟩

theorem Large.and {P Q : D → Prop} (hP : Large P) (hQ : Large Q) :
    Large fun u => P u ∧ Q u := by
  obtain ⟨B, hB⟩ := hP
  obtain ⟨C, hC⟩ := hQ
  exact ⟨max B C, fun u h₁ h₂ => ⟨hB u (by omega) (by omega), hC u (by omega) (by omega)⟩⟩

/-! ### Monomials -/

theorem deg_eq (e : Exp k) :
    deg e = (((∑ i, e (.inl i) : ℕ) : ℤ), ((∑ i, e (.inr i) : ℕ) : ℤ)) := by
  simp [deg, Finsupp.sum_fintype]

theorem deg_add (a b : Exp k) : deg (a + b) = deg a + deg b := by
  simp [deg_eq, Finset.sum_add_distrib]

/-- The denominator of the standard open `Q_i R_j ≠ 0`. -/
def den (i j : I k) : R k := X (.inl i) * X (.inr j)

theorem monomial_mem (e : Exp k) (c : ℂ) : monomial e c ∈ piece k (deg e) := by
  have h : monomial e c = c • basisMonomials (V k) ℂ e := by simp [smul_monomial]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e, rfl⟩, rfl⟩)

/-- A monomial of large bidegree is divisible by a power of some `Q_i R_j`. -/
theorem monomial_dvd (e : Exp k) (c : ℕ) (h₁ : (((k + 1) * c : ℕ) : ℤ) ≤ (deg e).1)
    (h₂ : (((k + 1) * c : ℕ) : ℤ) ≤ (deg e).2) :
    ∃ i j, (den i j) ^ c ∣ (monomial e (1 : ℂ) : R k) := by
  rw [deg_eq] at h₁ h₂
  have key (f : I k → ℕ) (h : (k + 1) * c ≤ ∑ i, f i) : ∃ i, c ≤ f i := by
    by_contra! hc
    have := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
      (fun i _ => hc i)
    simp at this
    omega
  obtain ⟨i, hi⟩ := key _ (Int.ofNat_le.1 h₁)
  obtain ⟨j, hj⟩ := key _ (Int.ofNat_le.1 h₂)
  refine ⟨i, j, ?_⟩
  have hd : (den i j) ^ c
      = (monomial (Finsupp.single (.inl i) c + Finsupp.single (.inr j) c) (1 : ℂ) : R k) := by
    rw [den, mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  have hle : Finsupp.single (.inl i) c + Finsupp.single (.inr j) c ≤ e := by
    intro x
    rcases x with x | x
    · by_cases hx : i = x
      · subst hx; simpa using hi
      · simp [hx]
    · by_cases hx : j = x
      · subst hx; simpa using hj
      · simp [hx]
  exact ⟨monomial (e - (Finsupp.single (.inl i) c + Finsupp.single (.inr j) c)) 1, by
    rw [hd, monomial_mul_monomial, add_tsub_cancel_of_le hle, one_mul]⟩

theorem finite_deg (v : D) : Finite {e : Exp k // deg e = v} := by
  by_cases hv : 0 ≤ v.1 ∧ 0 ≤ v.2
  · obtain ⟨n, m⟩ := v
    obtain ⟨hn, hm⟩ := hv
    lift n to ℕ using hn
    lift m to ℕ using hm
    exact Finite.of_equiv _ (indices k n m)
  · refine Finite.of_injective (β := Empty) (fun e => (hv ?_).elim) fun e => (hv ?_).elim
    all_goals
      rw [← e.2, deg_eq]
      exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩

theorem span_monomials :
    Submodule.span ℂ (Set.range fun e : Exp k => (monomial e (1 : ℂ) : R k)) = ⊤ := by
  rw [← (basisMonomials (V k) ℂ).span_eq, coe_basisMonomials]

theorem piece_mul {u v : D} {p q : R k} (hp : p ∈ piece k u) (hq : q ∈ piece k v) :
    p * q ∈ piece k (u + v) := by
  unfold piece at hp hq
  induction hp using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h g => rw [add_mul]; exact Submodule.add_mem _ h g
  | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | mem _ h =>
    obtain ⟨⟨a, rfl⟩, rfl⟩ := h
    induction hq using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h g => rw [mul_add]; exact Submodule.add_mem _ h g
    | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | mem _ h =>
      obtain ⟨⟨b, rfl⟩, rfl⟩ := h
      rw [← deg_add]
      simpa using monomial_mem (a + b) 1

/-! ### Graded modules -/

section Graded
variable {M : Type} [AddCommGroup M] [Module ℂ M] [Module (R k) M] [IsScalarTower ℂ (R k) M]

variable (k) in
/-- `Bigraded.Grading` records components and projections only. This adds the direct sum
decomposition and compatibility with the bigrading of `R k`. -/
structure Graded (G : Grading M) : Prop where
  smul : ∀ {u v : D} {p : R k} {x : M}, p ∈ piece k v → x ∈ G.part u → p • x ∈ G.part (u + v)
  ortho : ∀ {u v : D} {x : M}, x ∈ G.part v → v ≠ u → G.proj u x = 0
  total : ⨆ u, G.part u = ⊤

/-- A submodule containing the homogeneous components of its elements. -/
def Stable (G : Grading M) (K : Submodule (R k) M) : Prop :=
  ∀ u, ∀ x ∈ K, G.proj u x ∈ K

variable {G : Grading M}

omit [IsScalarTower ℂ (R k) M] in
theorem Graded.sum_proj (hG : Graded k G) (x : M) :
    ∃ F : Finset D, (∀ u ∉ F, G.proj u x = 0) ∧ x = ∑ u ∈ F, G.proj u x := by
  classical
  have hx : x ∈ ⨆ u, G.part u := hG.total ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x =>
    ∃ F : Finset D, (∀ u ∉ F, G.proj u x = 0) ∧ x = ∑ u ∈ F, G.proj u x) hx ?_ ?_ ?_
  · intro v x hx
    refine ⟨{v}, fun u hu => hG.ortho hx fun h => hu (by simp [h]), ?_⟩
    simp [G.fix v x hx]
  · exact ⟨∅, by simp, by simp⟩
  · rintro x y ⟨F, hF, hx⟩ ⟨E, hE, hy⟩
    refine ⟨F ∪ E, fun u hu => ?_, ?_⟩
    · rw [Finset.mem_union, not_or] at hu
      rw [map_add, hF u hu.1, hE u hu.2, add_zero]
    · simp only [map_add, Finset.sum_add_distrib]
      rw [← Finset.sum_subset Finset.subset_union_left fun u _ hu => hF u hu,
        ← Finset.sum_subset Finset.subset_union_right fun u _ hu => hE u hu, ← hx, ← hy]

omit [IsScalarTower ℂ (R k) M] in
/-- A finitely generated graded submodule has finitely many homogeneous generators. -/
theorem Graded.generators (hG : Graded k G) {K : Submodule (R k) M} (hK : K.FG)
    (st : Stable G K) :
    ∃ S : Set M, S.Finite ∧ Submodule.span (R k) S = K ∧ ∀ x ∈ S, ∃ d, x ∈ G.part d := by
  classical
  obtain ⟨S, hS⟩ := hK
  choose F _ hF using hG.sum_proj
  refine ⟨⋃ x ∈ S, (fun u => G.proj u x) '' (F x : Set D),
    S.finite_toSet.biUnion fun x _ => (F x).finite_toSet.image _, le_antisymm ?_ ?_, ?_⟩
  · refine Submodule.span_le.2 fun y hy => ?_
    simp only [Set.mem_iUnion] at hy
    obtain ⟨x, hx, u, _, rfl⟩ := hy
    exact st u x (hS ▸ Submodule.subset_span hx)
  · rw [← hS]
    refine Submodule.span_le.2 fun x hx => ?_
    rw [SetLike.mem_coe, hF x]
    exact Submodule.sum_mem _ fun u hu => Submodule.subset_span
      (Set.mem_biUnion hx ⟨u, hu, rfl⟩)
  · intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨x, _, u, _, rfl⟩ := hy
    exact ⟨u, G.mem u x⟩

/-- Elements of an `R k`-span are complex combinations of monomial multiples. -/
theorem span_monomial_smul (S : Set M) {y : M} (hy : y ∈ Submodule.span (R k) S) :
    y ∈ Submodule.span ℂ ((Set.range fun e : Exp k => (monomial e (1 : ℂ) : R k)) • S) := by
  rw [Submodule.span_smul_of_span_eq_top span_monomials]
  exact hy

/-- Homogeneous generators, a common annihilating power and divisibility of monomials:
a finitely generated graded submodule which is `Q_i R_j`-power torsion modulo `A` for all `i, j`
lies in `A` in large bidegrees. -/
theorem Graded.large (hG : Graded k G) {K A : Submodule (R k) M} (hK : K.FG) (st : Stable G K)
    (h : ∀ i j : I k, ∀ y ∈ K, ∃ e : ℕ, den i j ^ e • y ∈ A) :
    Large fun u => ∀ y ∈ K, y ∈ G.part u → y ∈ A := by
  obtain ⟨S, hS, rfl, hd⟩ := hG.generators hK st
  have : Finite S := hS
  choose e he using fun a : I k × I k × S => h a.1 a.2.1 a.2.2 (Submodule.subset_span a.2.2.2)
  obtain ⟨c, hc⟩ := Finite.exists_le e
  choose d hd using fun x : S => hd x x.2
  obtain ⟨C, hC⟩ := Finite.exists_le fun x : S => max (d x).1.toNat (d x).2.toNat
  refine ⟨C + (k + 1) * c, fun u h₁ h₂ y hy hu => ?_⟩
  rw [← G.fix u y hu]
  have hz := span_monomial_smul S hy
  clear hu hy
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact A.add_mem h g
  | smul c _ _ h =>
    rw [map_smul, ← algebraMap_smul (R k) c]
    exact A.smul_mem _ h
  | mem y hy =>
    obtain ⟨_, ⟨a, rfl⟩, x, hx, rfl⟩ := hy
    have hm := hG.smul (monomial_mem a 1) (hd ⟨x, hx⟩)
    dsimp only at hm ⊢
    by_cases hu : d ⟨x, hx⟩ + deg a = u
    · rw [G.fix u _ (hu ▸ hm)]
      have hCx := hC ⟨x, hx⟩
      have e₁ := congrArg Prod.fst hu
      have e₂ := congrArg Prod.snd hu
      simp only [Prod.fst_add, Prod.snd_add] at e₁ e₂
      push_cast at h₁ h₂
      obtain ⟨i, j, q, hq⟩ := monomial_dvd a c (by push_cast; omega) (by push_cast; omega)
      rw [hq, ← Nat.sub_add_cancel (hc (i, j, ⟨x, hx⟩)), pow_add, mul_comm, ← mul_assoc, mul_smul]
      exact A.smul_mem _ (he (i, j, ⟨x, hx⟩))
    · rw [hG.ortho hm hu]
      exact A.zero_mem

/-- Every component of a finitely generated graded module is finite dimensional. -/
theorem Graded.finite [Module.Finite (R k) M] (hG : Graded k G) (u : D) :
    Module.Finite ℂ (G.part u) := by
  obtain ⟨S, hS, hs, hd⟩ := hG.generators (K := ⊤) Module.Finite.fg_top fun _ _ _ => trivial
  have : Finite S := hS
  choose d hd using fun x : S => hd x x.2
  have := fun x : S => finite_deg (k := k) (u - d x)
  let g : (Σ x : S, {e : Exp k // deg e = u - d x}) → M :=
    fun a => (monomial a.2.1 (1 : ℂ) : R k) • (a.1 : M)
  have hle : G.part u ≤ Submodule.span ℂ (Set.range g) := by
    intro y hu
    rw [← G.fix u y hu]
    have hy := span_monomial_smul S (y := y) (by rw [hs]; trivial)
    clear hu
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
    | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
    | mem y hy =>
      obtain ⟨_, ⟨a, rfl⟩, x, hx, rfl⟩ := hy
      have hm := hG.smul (monomial_mem a 1) (hd ⟨x, hx⟩)
      dsimp only at hm ⊢
      by_cases hu : d ⟨x, hx⟩ + deg a = u
      · rw [G.fix u _ (hu ▸ hm)]
        exact Submodule.subset_span ⟨⟨⟨x, hx⟩, a, eq_sub_of_add_eq' hu⟩, rfl⟩
      · rw [hG.ortho hm hu]
        exact Submodule.zero_mem _
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  exact Submodule.finiteDimensional_of_le hle

end Graded

/-! ### Exactness after localization -/

section Localization
variable {A : Type*} [CommRing A] (S : Submonoid A)
variable {M N L : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup L] [Module A L]
variable {M' N' L' : Type*} [AddCommGroup M'] [Module A M'] [AddCommGroup N'] [Module A N']
  [AddCommGroup L'] [Module A L']
variable (a : M →ₗ[A] M') [IsLocalizedModule S a] (b : N →ₗ[A] N') [IsLocalizedModule S b]
  (c : L →ₗ[A] L') [IsLocalizedModule S c]

/-- Exactness after localization, in any model of the localizations, in terms of the original
modules. The composite need not vanish before localization. -/
theorem exact_iff (f : M →ₗ[A] N) (g : N →ₗ[A] L) :
    Exact (IsLocalizedModule.map S a b f) (IsLocalizedModule.map S b c g) ↔
      (∀ x, ∃ s ∈ S, s • g (f x) = 0) ∧
        ∀ y, g y = 0 → ∃ s ∈ S, s • y ∈ LinearMap.range f := by
  constructor
  · refine fun h => ⟨fun x => ?_, fun y hy => ?_⟩
    · have hx := (h _).2 ⟨a x, rfl⟩
      rw [IsLocalizedModule.map_apply, IsLocalizedModule.map_apply,
        IsLocalizedModule.eq_zero_iff S c] at hx
      obtain ⟨s, hs⟩ := hx
      exact ⟨s, s.2, hs⟩
    · obtain ⟨z, hz⟩ := (h (b y)).1 (by rw [IsLocalizedModule.map_apply, hy, map_zero])
      obtain ⟨⟨x, s⟩, hx⟩ := IsLocalizedModule.surj S a z
      have he : b ((s : A) • y) = b (f x) := by
        rw [map_smul, ← hz, ← map_smul, ← IsLocalizedModule.map_apply S a b f x]
        exact congrArg _ hx
      obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists S b).1 he
      refine ⟨t * s, S.mul_mem t.2 s.2, (t : A) • x, ?_⟩
      rw [map_smul, mul_smul]
      exact ht.symm
  · rintro ⟨h₁, h₂⟩ y
    constructor
    · intro hy
      obtain ⟨⟨n, s⟩, hn⟩ := IsLocalizedModule.surj S b y
      have hc : c (g n) = 0 := by
        rw [← IsLocalizedModule.map_apply S b c g n, ← show s • y = b n from hn,
          Submonoid.smul_def, map_smul, hy, smul_zero]
      obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff S c).1 hc
      obtain ⟨r, hr, x, hx⟩ := h₂ ((t : A) • n) (by rw [map_smul]; exact ht)
      refine ⟨IsLocalizedModule.mk' a x (⟨r, hr⟩ * t * s), ?_⟩
      rw [IsLocalizedModule.map_mk', IsLocalizedModule.mk'_eq_iff, hx, map_smul, map_smul,
        ← show s • y = b n from hn]
      simp only [Submonoid.smul_def, mul_smul]
    · rintro ⟨z, rfl⟩
      obtain ⟨⟨x, s⟩, hx⟩ := IsLocalizedModule.surj S a z
      obtain ⟨t, ht, h⟩ := h₁ x
      apply IsLocalizedModule.smul_injective c s
      dsimp only
      rw [smul_zero, Submonoid.smul_def, ← map_smul, ← map_smul,
        show (s : A) • z = a x from hx, IsLocalizedModule.map_apply, IsLocalizedModule.map_apply]
      exact (IsLocalizedModule.eq_zero_iff S c).2 ⟨⟨t, ht⟩, h⟩

theorem injective_iff (f : M →ₗ[A] N) :
    Injective (IsLocalizedModule.map S a b f) ↔ ∀ x, f x = 0 → ∃ s ∈ S, s • x = 0 := by
  rw [← LinearMap.exact_zero_iff_injective M', ← map_zero (IsLocalizedModule.map S a a),
    exact_iff]
  constructor
  · intro h x hx
    obtain ⟨s, hs, y, hy⟩ := h.2 x hx
    exact ⟨s, hs, hy.symm⟩
  · intro h
    refine ⟨fun x => ⟨1, S.one_mem, by simp⟩, fun x hx => ?_⟩
    obtain ⟨s, hs, hy⟩ := h x hx
    exact ⟨s, hs, 0, hy.symm⟩

theorem surjective_iff (f : M →ₗ[A] N) :
    Surjective (IsLocalizedModule.map S a b f) ↔ ∀ y, ∃ s ∈ S, s • y ∈ LinearMap.range f := by
  rw [← LinearMap.exact_zero_iff_surjective N', ← map_zero (IsLocalizedModule.map S b b),
    exact_iff]
  exact ⟨fun h y => h.2 y rfl, fun h => ⟨fun x => ⟨1, S.one_mem, by simp⟩, fun y _ => h y⟩⟩

/-- The localized map in the standard model. -/
abbrev loc (f : M →ₗ[A] N) : LocalizedModule S M →ₗ[A] LocalizedModule S N :=
  IsLocalizedModule.map S (LocalizedModule.mkLinearMap S M) (LocalizedModule.mkLinearMap S N) f

/-- Exactness over `S⁻¹A` can be checked at the maximal ideals of `S⁻¹A`. The maximal ideals of
`A` itself would be too many. -/
theorem exact_of_maximal (f : M →ₗ[A] N) (g : N →ₗ[A] L)
    (h : ∀ (J : Ideal (Localization S)) [J.IsMaximal],
      Exact (loc J.primeCompl (LocalizedModule.map S f))
        (loc J.primeCompl (LocalizedModule.map S g))) :
    Exact (loc S f) (loc S g) :=
  exact_of_localized_maximal (LocalizedModule.map S f) (LocalizedModule.map S g) h

end Localization

/-! ### Complex points of the standard opens -/

section Points

/-- Polynomials not vanishing at `z`; localizing here gives the local ring at `z`. -/
abbrev atPoint (z : V k → ℂ) : Submonoid (R k) := (vanishingIdeal ℂ {z}).primeCompl

theorem mem_atPoint (z : V k → ℂ) (p : R k) : p ∈ atPoint z ↔ aeval z p ≠ 0 := by
  rw [Ideal.mem_primeCompl_iff, mem_vanishingIdeal_singleton_iff]

variable {M : Type*} [AddCommGroup M] [Module (R k) M]

/-- Nullstellensatz on the open set `x ≠ 0`. -/
theorem power_of_points (x : R k) (A : Submodule (R k) M) (y : M)
    (h : ∀ z : V k → ℂ, aeval z x ≠ 0 → ∃ s ∈ atPoint z, s • y ∈ A) :
    ∃ e : ℕ, x ^ e • y ∈ A := by
  let I : Ideal (R k) := A.comap (LinearMap.toSpanSingleton (R k) M y)
  have hx : x ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro z hz
    by_contra hx
    obtain ⟨s, hs, hy⟩ := h z hx
    exact (mem_atPoint z s).1 hs (hz s hy)
  exact hx

theorem den_ne_zero (z : V k → ℂ) (i j : I k) :
    aeval z (den i j) ≠ 0 ↔ z (.inl i) ≠ 0 ∧ z (.inr j) ≠ 0 := by
  simp [den]

end Points

/-! ### Bundled modules and finite sequences -/

variable (k) in
/-- A finitely generated bigraded `R k`-module. -/
structure GMod where
  carrier : Type
  [group : AddCommGroup carrier]
  [complex : Module ℂ carrier]
  [module : Module (R k) carrier]
  [tower : IsScalarTower ℂ (R k) carrier]
  [finite : Module.Finite (R k) carrier]
  grading : Grading carrier
  graded : Graded k grading

namespace GMod
instance : CoeSort (GMod k) Type := ⟨carrier⟩
attribute [instance] group complex module tower finite

/-- The homogeneous component in bidegree `u`. -/
abbrev part (M : GMod k) (u : D) : Submodule ℂ M := M.grading.part u

instance finite_part (M : GMod k) (u : D) : Module.Finite ℂ (M.part u) := M.graded.finite u

end GMod

/-- `R k`-linear maps of bidegree zero. -/
def Homogeneous {M N : GMod k} (f : M →ₗ[R k] N) : Prop :=
  ZeroMap M.grading N.grading (f.restrictScalars ℂ)

/-- The component of a map of bidegree zero. -/
def component {M N : GMod k} (f : M →ₗ[R k] N) (hf : Homogeneous f) (u : D) :
    M.part u →ₗ[ℂ] N.part u :=
  (f.restrictScalars ℂ).restrict fun x hx => by
    have h := hf u x
    rw [M.grading.fix u x hx] at h
    rw [h]
    exact N.grading.mem u _

@[simp] theorem component_apply {M N : GMod k} (f : M →ₗ[R k] N) (hf : Homogeneous f) (u : D)
    (x : M.part u) : (component f hf u x : N) = f x := rfl

section Pair
variable {M N L : GMod k} {f : M →ₗ[R k] N} {g : N →ₗ[R k] L}

theorem Homogeneous.ker (hf : Homogeneous f) : Stable M.grading (LinearMap.ker f) := by
  intro u x hx
  rw [LinearMap.mem_ker] at hx ⊢
  exact (hf u x).trans (by simp [hx])

theorem Homogeneous.range (hf : Homogeneous f) : Stable N.grading (LinearMap.range f) := by
  rintro u _ ⟨x, rfl⟩
  exact ⟨_, hf u x⟩

/-- A homogeneous element of the range lifts within its component. -/
theorem lift_component (hf : Homogeneous f) {u : D} (y : N.part u)
    (hy : (y : N) ∈ LinearMap.range f) : ∃ x, component f hf u x = y := by
  obtain ⟨x, hx⟩ := hy
  obtain ⟨z, hz, h⟩ := preimage hf (u := u) (y := (y : N)) ⟨y.2, x, hx⟩
  exact ⟨⟨z, hz⟩, Subtype.ext h⟩

theorem mem_powers {x : R k} {P : R k → Prop} :
    (∃ s ∈ Submonoid.powers x, P s) ↔ ∃ e : ℕ, P (x ^ e) := by
  simp [Submonoid.mem_powers_iff]

theorem large_injective (hf : Homogeneous f)
    (h : ∀ i j : I k, Injective (loc (.powers (den i j)) f)) :
    Large fun u => Injective (component f hf u) := by
  refine (M.graded.large (A := ⊥) (IsNoetherian.noetherian _) hf.ker fun i j y hy =>
    mem_powers.1 ((injective_iff _ _ _ f).1 (h i j) y hy)).mono fun u hu => ?_
  refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
  exact hu x (congrArg Subtype.val hx) x.2

theorem large_surjective (hf : Homogeneous f)
    (h : ∀ i j : I k, Surjective (loc (.powers (den i j)) f)) :
    Large fun u => Surjective (component f hf u) := by
  refine (N.graded.large (K := ⊤) (A := LinearMap.range f) (IsNoetherian.noetherian _)
    (fun _ _ _ => trivial) fun i j y _ =>
      mem_powers.1 ((surjective_iff _ _ _ f).1 (h i j) y)).mono fun u hu y => ?_
  exact lift_component hf y (hu y trivial y.2)

theorem large_exact (hf : Homogeneous f) (hg : Homogeneous g)
    (h : ∀ i j : I k, Exact (loc (.powers (den i j)) f) (loc (.powers (den i j)) g)) :
    Large fun u => Exact (component f hf u) (component g hg u) := by
  have h₁ := N.graded.large (K := LinearMap.range f) (A := LinearMap.ker g)
    (IsNoetherian.noetherian _) hf.range (by
      rintro i j _ ⟨x, rfl⟩
      obtain ⟨e, he⟩ := mem_powers.1 (((exact_iff _ _ _ _ f g).1 (h i j)).1 x)
      exact ⟨e, by rw [LinearMap.mem_ker, map_smul, he]⟩)
  have h₂ := N.graded.large (K := LinearMap.ker g) (A := LinearMap.range f)
    (IsNoetherian.noetherian _) hg.ker fun i j y hy =>
      mem_powers.1 (((exact_iff _ _ _ _ f g).1 (h i j)).2 y hy)
  refine (h₁.and h₂).mono fun u hu y => ⟨fun hy => ?_, ?_⟩
  · exact lift_component hf y (hu.2 y (congrArg Subtype.val hy) y.2)
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (hu.1 _ ⟨x, rfl⟩ (component f hf u x).2)

end Pair

variable (k) in
/-- A finite sequence of bigraded modules and maps of bidegree zero. Vanishing of composites is
not assumed; it follows in large bidegrees from exactness on the standard opens. -/
structure Seq (n : ℕ) where
  obj : Fin (n + 2) → GMod k
  map : (i : Fin (n + 1)) → obj i.castSucc →ₗ[R k] obj i.succ
  homogeneous : ∀ i, Homogeneous (map i)

namespace Seq
variable {n : ℕ} (s : Seq k n)

/-- Exactness of `0 → M₀ → ⋯ → Mₙ₊₁ → 0`, ends included, after inverting `S`. -/
structure ExactOn (S : Submonoid (R k)) : Prop where
  first : Injective (loc S (s.map 0))
  inner : ∀ i : Fin n, Exact (loc S (s.map i.castSucc)) (loc S (s.map i.succ))
  last : Surjective (loc S (s.map (Fin.last n)))

/-- Exactness of the bidegree `u` part, ends included. -/
structure ExactIn (u : D) : Prop where
  first : Injective (component (s.map 0) (s.homogeneous 0) u)
  inner : ∀ i : Fin n, Exact (component (s.map i.castSucc) (s.homogeneous _) u)
    (component (s.map i.succ) (s.homogeneous _) u)
  last : Surjective (component (s.map (Fin.last n)) (s.homogeneous _) u)

/-- Exactness on `x ≠ 0` can be checked in the local rings at its complex points. -/
theorem exactOn_of_points (x : R k) (h : ∀ z : V k → ℂ, aeval z x ≠ 0 → s.ExactOn (atPoint z)) :
    s.ExactOn (.powers x) where
  first := (injective_iff _ _ _ _).2 fun y hy => mem_powers.2 <|
    power_of_points x ⊥ y fun z hz => (injective_iff _ _ _ _).1 (h z hz).first y hy
  inner i := (exact_iff _ _ _ _ _ _).2 ⟨fun y => mem_powers.2 <|
      power_of_points x ⊥ _ fun z hz => ((exact_iff _ _ _ _ _ _).1 ((h z hz).inner i)).1 y,
    fun y hy => mem_powers.2 <| power_of_points x _ y fun z hz =>
      ((exact_iff _ _ _ _ _ _).1 ((h z hz).inner i)).2 y hy⟩
  last := (surjective_iff _ _ _ _).2 fun y => mem_powers.2 <|
    power_of_points x _ y fun z hz => (surjective_iff _ _ _ _).1 (h z hz).last y

/-- Exactness on every standard open gives exactness in all large bidegrees. -/
theorem large (h : ∀ i j : I k, s.ExactOn (.powers (den i j))) : Large s.ExactIn :=
  ((large_injective (s.homogeneous 0) fun i j => (h i j).first).and
    ((Large.all fun a : Fin n => large_exact (s.homogeneous a.castSucc) (s.homogeneous a.succ)
      fun i j => (h i j).inner a).and
      (large_surjective (s.homogeneous (Fin.last n)) fun i j => (h i j).last))).mono
    fun _ hu => ⟨hu.1, hu.2.1, hu.2.2⟩

/-- The pointwise form: only points with a nonzero coordinate in both groups occur. -/
theorem large_of_points (h : ∀ z : V k → ℂ, (∃ i, z (.inl i) ≠ 0) → (∃ j, z (.inr j) ≠ 0) →
    s.ExactOn (atPoint z)) : Large s.ExactIn :=
  s.large fun i j => s.exactOn_of_points _ fun z hz =>
    h z ⟨i, ((den_ne_zero z i j).1 hz).1⟩ ⟨j, ((den_ne_zero z i j).1 hz).2⟩

variable {s} in
theorem ExactIn.sum {u : D} (h : s.ExactIn u) :
    ∑ i, (-1) ^ i.val * (finrank ℂ ((s.obj i).part u) : ℤ) = 0 :=
  Module.sum_neg_one_pow_finrank_eq_zero_of_exact (fun i => (s.obj i).part u)
    (fun i => component (s.map i) (s.homogeneous i) u) h.first h.inner h.last

/-- Finitely many sequences, of possibly different lengths, have a common threshold beyond which
all are exact and all alternating sums of dimensions vanish. -/
theorem large_family {ι : Type*} [Finite ι] {n : ι → ℕ} (s : ∀ a, Seq k (n a))
    (h : ∀ a, ∀ i j : I k, (s a).ExactOn (.powers (den i j))) :
    ∃ B : ℕ, ∀ N M : ℕ, B ≤ N → B ≤ M → ∀ a, (s a).ExactIn (N, M) ∧
      ∑ i, (-1) ^ i.val * (finrank ℂ (((s a).obj i).part (N, M)) : ℤ) = 0 := by
  obtain ⟨B, hB⟩ := Large.all fun a => (s a).large (h a)
  exact ⟨B, fun N M hN hM a =>
    have hu := hB (N, M) (Int.ofNat_le.2 hN) (Int.ofNat_le.2 hM) a
    ⟨hu, hu.sum⟩⟩

end Seq

/-! ### Modules used by the two sequences -/

theorem gradedShift_graded (a : D) : Graded k (gradedShift k a) where
  smul {u v p x} hp hx := by
    have h := piece_mul hp hx
    rwa [show v + (u + a) = u + v + a by abel] at h
  ortho {u v x} hx huv := by
    change x ∈ piece k (v + a) at hx
    unfold piece at hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h g => rw [map_add, h, g, add_zero]
    | smul c _ _ h => rw [map_smul, h, smul_zero]
    | mem _ h =>
      obtain ⟨⟨e, he⟩, rfl⟩ := h
      simp only [gradedShift, Function.comp_apply, Basis.constr_basis]
      exact ite_eq_right fun h => huv (add_right_cancel (he.symm.trans h))
  total := by
    refine top_le_iff.1 (span_monomials.symm.le.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨e, rfl⟩
    refine Submodule.mem_iSup_of_mem (deg e - a) ?_
    change monomial e 1 ∈ piece k (deg e - a + a)
    rw [sub_add_cancel]
    exact monomial_mem e 1

section Pi
variable {J : Type} {E : J → Type} [∀ j, AddCommGroup (E j)] [∀ j, Module ℂ (E j)]

/-- Componentwise grading of a product. -/
def piGrading (G : ∀ j, Grading (E j)) : Grading (∀ j, E j) where
  part u := Submodule.pi Set.univ fun j => (G j).part u
  proj u := LinearMap.pi fun j => ((G j).proj u).comp (LinearMap.proj j)
  mem u x j _ := (G j).mem u (x j)
  fix u _ h := funext fun j => (G j).fix u _ (h j trivial)

theorem piGrading_graded [Finite J] [∀ j, Module (R k) (E j)] {G : ∀ j, Grading (E j)}
    (h : ∀ j, Graded k (G j)) : Graded k (piGrading G) where
  smul hp hx j _ := (h j).smul hp (hx j trivial)
  ortho hx huv := funext fun j => (h j).ortho (hx j trivial) huv
  total := by
    classical
    have := Fintype.ofFinite J
    refine Submodule.eq_top_iff'.2 fun x => ?_
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hx : x j ∈ ⨆ u, (G j).part u := (h j).total ▸ Submodule.mem_top
    have hm := Submodule.mem_map_of_mem (f := LinearMap.single ℂ E j) hx
    rw [Submodule.map_iSup] at hm
    have hle : ⨆ u, ((G j).part u).map (LinearMap.single ℂ E j) ≤
        ⨆ u, (piGrading G).part u := by
      refine iSup_mono fun u => ?_
      rintro _ ⟨y, hy, rfl⟩ i _
      by_cases hi : i = j
      · subst hi; simpa using hy
      · simp [hi]
    exact hle hm

end Pi

namespace GMod

/-- A finite product, for instance the `choose d t` copies in a Koszul term. -/
def pi {J : Type} [Finite J] (M : J → GMod k) : GMod k where
  carrier := ∀ j, M j
  grading := piGrading fun j => (M j).grading
  graded := piGrading_graded fun j => (M j).graded

theorem finrank_pi {J : Type} [Fintype J] (M : J → GMod k) (u : D) :
    finrank ℂ ((pi M).part u) = ∑ j, finrank ℂ ((M j).part u) := by
  let e : (pi M).part u ≃ₗ[ℂ] ∀ j, (M j).part u :=
    { toFun := fun x j => ⟨x.val j, x.property j trivial⟩
      invFun := fun y => ⟨fun j => y j, fun j _ => (y j).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

/-- The shifted free module of `Bigraded.free`; its components are counted by `dim_free`. -/
def free {J : Type} [Finite J] (a : J → D) : GMod k where
  carrier := J → R k
  grading := Bigraded.free k a
  graded := piGrading_graded fun j => gradedShift_graded (a j)

/-- A graded submodule. Finite generation comes from the Noetherian property of `R k`. -/
def sub (M : GMod k) (K : Submodule (R k) M) (st : Stable M.grading K) : GMod k where
  carrier := K
  grading :=
    { part := fun u => (M.part u).comap (K.subtype.restrictScalars ℂ)
      proj := fun u => (M.grading.proj u).restrict (p := K.restrictScalars ℂ)
        (q := K.restrictScalars ℂ) (st u)
      mem := fun u x => M.grading.mem u x
      fix := fun u x hx => Subtype.ext (M.grading.fix u x hx) }
  graded :=
    { smul := fun hp hx => M.graded.smul hp hx
      ortho := fun hx huv => Subtype.ext (M.graded.ortho hx huv)
      total := by
        refine Submodule.eq_top_iff'.2 fun x => ?_
        obtain ⟨F, _, hF⟩ := M.graded.sum_proj (x : M)
        have hx : x = ∑ u ∈ F, (⟨M.grading.proj u x, st u x x.2⟩ : K) :=
          Subtype.ext (by rw [Submodule.coe_sum]; exact hF)
        rw [hx]
        exact Submodule.sum_mem _ fun u _ =>
          Submodule.mem_iSup_of_mem u (M.grading.mem u x) }

/-- The kernel of a map of bidegree zero, as a graded module. -/
def ker {M N : GMod k} (f : M →ₗ[R k] N) (hf : Homogeneous f) : GMod k :=
  M.sub (LinearMap.ker f) hf.ker

theorem sub_subtype (M : GMod k) (K : Submodule (R k) M) (st : Stable M.grading K) :
    Homogeneous (M := M.sub K st) (N := M) K.subtype := fun _ _ => rfl

end GMod

theorem eval_piece (z : Point k) {v : D} {p : R k} (hp : p ∈ piece k v) :
    eval z p ∈ piece 0 v := by
  have hX (x : V k) : eval z (X x) ∈ piece 0 (deg (Finsupp.single x 1)) := by
    rcases x with i | i
    · rw [eval_Q]
      refine Submodule.smul_mem _ _ ?_
      have h := monomial_mem (k := 0) (Finsupp.single (.inl 0) 1) 1
      have hd : deg (k := 0) (Finsupp.single (.inl 0) 1) = deg (Finsupp.single (.inl i : V k) 1) := by
        simp [deg_eq, Finsupp.single_apply]
      exact hd ▸ h
    · rw [eval_R]
      refine Submodule.smul_mem _ _ ?_
      have h := monomial_mem (k := 0) (Finsupp.single (.inr 0) 1) 1
      have hd : deg (k := 0) (Finsupp.single (.inr 0) 1) = deg (Finsupp.single (.inr i : V k) 1) := by
        simp [deg_eq, Finsupp.single_apply]
      exact hd ▸ h
  have hz : eval z (monomial 0 (1 : ℂ)) ∈ piece 0 (deg (0 : Exp k)) := by
    have h := monomial_mem (k := 0) 0 1
    rw [show deg (0 : Exp 0) = deg (0 : Exp k) by simp [deg_eq]] at h
    simpa using h
  have hm (a b : Exp k) (ha : eval z (monomial a (1 : ℂ)) ∈ piece 0 (deg a))
      (hb : eval z (monomial b (1 : ℂ)) ∈ piece 0 (deg b)) :
      eval z (monomial (a + b) (1 : ℂ)) ∈ piece 0 (deg (a + b)) := by
    rw [deg_add, ← one_mul (1 : ℂ), ← monomial_mul_monomial, map_mul]
    exact piece_mul ha hb
  have he (e : Exp k) : eval z (monomial e (1 : ℂ)) ∈ piece 0 (deg e) := by
    induction e using Finsupp.induction_linear with
    | zero => exact hz
    | add a b ha hb => exact hm a b ha hb
    | single x n =>
      induction n with
      | zero => simpa using hz
      | succ n h => rw [Finsupp.single_add]; exact hm _ _ h (hX x)
  unfold piece at hp
  induction hp using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
  | mem _ h =>
    obtain ⟨⟨e, rfl⟩, rfl⟩ := h
    simpa using he e

/-- The shifted evaluation modules at a finite, possibly empty, family of points. -/
def GMod.points {J : Type} [Finite J] (z : J → Point k) (d : ℕ) : GMod k :=
  letI := pointsModule z
  { carrier := J → T
    tower := ⟨fun c p x => funext fun j => by
      rw [points_smul, map_smul, smul_mul_assoc, Pi.smul_apply, points_smul]⟩
    finite := Module.Finite.of_surjective
      ({ toFun := fun x j => eval (z j) (x j)
         map_add' := fun x y => funext fun j => map_add _ _ _
         map_smul' := fun p x => funext fun j => map_mul _ _ _ } : (J → R k) →ₗ[R k] (J → T))
      fun y => ⟨fun j => (cyclic (z j) (y j)).choose,
        funext fun j => (cyclic (z j) (y j)).choose_spec⟩
    grading := Bigraded.free 0 fun _ => (d, d)
    graded :=
      { smul := fun {u v p x} hp hx j _ => by
          have h := piece_mul (eval_piece (z j) hp) (hx j trivial)
          rwa [show v + (u + ((d : ℤ), (d : ℤ))) = u + v + ((d : ℤ), (d : ℤ)) by abel] at h
        ortho := (GMod.free (k := 0) fun _ : J => ((d : ℤ), (d : ℤ))).graded.ortho
        total := (GMod.free (k := 0) fun _ : J => ((d : ℤ), (d : ℤ))).graded.total } }

theorem GMod.finrank_points {J : Type} [Fintype J] (z : J → Point k) (d n m : ℕ) :
    finrank ℂ ((GMod.points z d).part (n, m)) = Fintype.card J :=
  dim_points J d n m

end Unlabeled.EventualExact
