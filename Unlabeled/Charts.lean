module

public import Unlabeled.Model
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Projectivization.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Irreducible

/-!
# Finite affine charts (§2)

The source of the observation map is `Source F n ι`, the product `Gr(2,4)ⁿ × (ℙ¹¹)ᵐ`, and its valid
points `validSet` are exactly the scenes of `Unlabeled.Model`. This file covers the source and the
ordered image data by finitely many affine spaces and describes the observation map there.

* `zariski F σ` is the Zariski topology on the points of affine space, `Atlas` a cover by affine
  spaces with regular changes of coordinates, and `Atlas.topology` the glued Zariski topology. The
  charts are injective, continuous and open (`Atlas.isOpen_iff`, `Atlas.isOpen_chart_image`).
* `lineAtlas` normalizes two rows of a frame to the identity, which leaves four coordinates. The
  pivots are given by a permutation of the rows, so each pair of rows occurs four times.
  `matAtlas` normalizes one entry of a camera and leaves eleven coordinates. `imageAtlas` leaves two
  coordinates for each image line. `sourceAtlas` has `4n + 11m` coordinates (`card_sourceVar`).
* `isOpen_validSet` and `validSet_nonempty`, and irreducibility of the source and of `validSet`,
  deduced from the surjection `frameMap` defined on an open set of affine space.
* `mem_observationGraph_iff` describes the graph of the observation map in each pair of charts by
  finitely many systems of equations with one inequation, and `chart_preimage_range_ordered`
  describes its image as a finite union of coordinate projections.

Openness and the description of the graph hold over every field. Nonemptiness and irreducibility
need an infinite field. Dimensions of closures are not treated here, only numbers of coordinates.
-/

@[expose] public noncomputable section

open Module MvPolynomial Topology
open scoped LinearAlgebra.Projectivization Matrix

namespace Unlabeled

variable {F : Type*} [Field F]

/-! ### The Zariski topology on points of affine space -/

section Zariski

variable {σ τ : Type*}

/-- The Zariski topology on the points of affine space, induced from the prime spectrum. It is not
an instance, since `σ → F` can carry the product topology. -/
@[instance_reducible]
def zariski (F σ : Type*) [Field F] : TopologicalSpace (σ → F) :=
  TopologicalSpace.induced (pointToPoint (k := F)) PrimeSpectrum.zariskiTopology

theorem isOpen_zariski_iff {U : Set (σ → F)} :
    IsOpen[zariski F σ] U ↔
      ∃ S : Set (MvPolynomial σ F), U = {x | ∃ f ∈ S, eval x f ≠ 0} := by
  have key (S : Set (MvPolynomial σ F)) (x : σ → F) :
      pointToPoint (k := F) x ∈ (PrimeSpectrum.zeroLocus S)ᶜ ↔ ∃ f ∈ S, eval x f ≠ 0 := by
    have h (f : MvPolynomial σ F) : f ∈ vanishingIdeal F {x} ↔ eval x f = 0 := by
      rw [mem_vanishingIdeal_singleton_iff, ← coe_aeval_eq_eval]; rfl
    rw [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, Set.not_subset]
    exact exists_congr fun f => and_congr_right fun _ => not_congr (h f)
  change (∃ V, IsOpen V ∧ _ ⁻¹' V = U) ↔ _
  constructor
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨S, hS⟩ := (PrimeSpectrum.isOpen_iff _).1 hV
    refine ⟨S, Set.ext fun x => ?_⟩
    rw [Set.mem_preimage, ← compl_compl V, hS]
    exact key S x
  · rintro ⟨S, rfl⟩
    exact ⟨_, (PrimeSpectrum.isClosed_zeroLocus S).isOpen_compl, Set.ext (key S)⟩

theorem isOpen_ne_zero (f : MvPolynomial σ F) : IsOpen[zariski F σ] {x | eval x f ≠ 0} :=
  isOpen_zariski_iff.2 ⟨{f}, by simp⟩

/-- Over an infinite field affine space is irreducible. -/
theorem preirreducibleSpace_zariski [Infinite F] :
    @PreirreducibleSpace (σ → F) (zariski F σ) := by
  let := zariski F σ
  refine ⟨fun U V hU hV hx hy => ?_⟩
  obtain ⟨S, rfl⟩ := isOpen_zariski_iff.1 hU
  obtain ⟨T, rfl⟩ := isOpen_zariski_iff.1 hV
  obtain ⟨x, -, f, hf, hx⟩ := hx
  obtain ⟨y, -, g, hg, hy⟩ := hy
  have hfg : f * g ≠ 0 := mul_ne_zero (by rintro rfl; simp at hx) (by rintro rfl; simp at hy)
  obtain ⟨z, hz⟩ : ∃ z, eval z (f * g) ≠ 0 := by
    by_contra! h
    exact hfg (MvPolynomial.funext fun z => by rw [h z, map_zero])
  rw [map_mul] at hz
  exact ⟨z, trivial, ⟨f, hf, left_ne_zero_of_mul hz⟩, ⟨g, hg, right_ne_zero_of_mul hz⟩⟩

/-- The point with coordinates `num k / den`. -/
def ratPoint (den : MvPolynomial σ F) (num : τ → MvPolynomial σ F) (x : σ → F) :
    τ → F := fun k => eval x (num k) / eval x den

/-- Clearing denominators in a polynomial evaluated at a rational point. -/
theorem exists_clear_den (den : MvPolynomial σ F) (num : τ → MvPolynomial σ F)
    (f : MvPolynomial τ F) : ∃ (h : MvPolynomial σ F) (d : ℕ), ∀ x, eval x den ≠ 0 →
      eval x h = eval x den ^ d * eval (ratPoint den num x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, fun x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨h, d, hh⟩ := hp
    obtain ⟨h', d', hh'⟩ := hq
    refine ⟨h * den ^ d' + h' * den ^ d, d + d', fun x hx => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hh x hx, hh' x hx, map_add]
    ring
  | mul_X p k hp =>
    obtain ⟨h, d, hh⟩ := hp
    refine ⟨h * num k, d + 1, fun x hx => ?_⟩
    have hk : eval x den * ratPoint den num x k = eval x (num k) := by
      rw [ratPoint]; field_simp
    rw [map_mul, hh x hx, map_mul, eval_X, ← hk]
    ring

/-- Rational maps are continuous where the denominator does not vanish. -/
theorem isOpen_ratPoint_preimage (den : MvPolynomial σ F) (num : τ → MvPolynomial σ F)
    {V : Set (τ → F)} (hV : IsOpen[zariski F τ] V) :
    IsOpen[zariski F σ] {x | eval x den ≠ 0 ∧ ratPoint den num x ∈ V} := by
  obtain ⟨S, rfl⟩ := isOpen_zariski_iff.1 hV
  choose h d hh using exists_clear_den den num
  refine isOpen_zariski_iff.2 ⟨(fun f => den * h f) '' S, Set.ext fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.exists_mem_image, map_mul]
  constructor
  · rintro ⟨hx, f, hf, hf'⟩
    exact ⟨f, hf, mul_ne_zero hx (by rw [hh f x hx]; exact mul_ne_zero (pow_ne_zero _ hx) hf')⟩
  · rintro ⟨f, hf, hf'⟩
    have hx := left_ne_zero_of_mul hf'
    have h2 := right_ne_zero_of_mul hf'
    rw [hh f x hx] at h2
    exact ⟨hx, f, hf, right_ne_zero_of_mul h2⟩

end Zariski

/-! ### Finite atlases -/

/-- Charts by full affine spaces with coordinates `σ`, indexed by `A`. Each chart meets another one
in a principal open set, on which the change of coordinates is regular. -/
structure Atlas (F X A σ : Type*) [Field F] where
  /-- The parametrization of a chart. -/
  chart : A → (σ → F) → X
  injective : ∀ a, Function.Injective (chart a)
  cover : ∀ p, ∃ a x, chart a x = p
  overlap : ∀ a b, ∃ (den : MvPolynomial σ F) (num : σ → MvPolynomial σ F),
    (∀ x, chart a x ∈ Set.range (chart b) ↔ eval x den ≠ 0) ∧
      ∀ x, eval x den ≠ 0 → chart b (ratPoint den num x) = chart a x

namespace Atlas

variable {X Y A B σ τ υ : Type*}

/-- The Zariski topology glued from the charts. A set is open when it is open in every chart. -/
@[instance_reducible]
def topology (𝒜 : Atlas F X A σ) : TopologicalSpace X :=
  ⨆ a, TopologicalSpace.coinduced (𝒜.chart a) (zariski F σ)

theorem isOpen_iff (𝒜 : Atlas F X A σ) {U : Set X} :
    IsOpen[𝒜.topology] U ↔ ∀ a, IsOpen[zariski F σ] (𝒜.chart a ⁻¹' U) := by
  rw [topology, isOpen_iSup_iff]
  exact forall_congr' fun a => isOpen_coinduced

/-- The charts are open maps. By `isOpen_iff` and injectivity they are open embeddings. -/
theorem isOpen_chart_image (𝒜 : Atlas F X A σ) (a : A) {V : Set (σ → F)}
    (hV : IsOpen[zariski F σ] V) : IsOpen[𝒜.topology] (𝒜.chart a '' V) := by
  refine 𝒜.isOpen_iff.2 fun b => ?_
  obtain ⟨den, num, h1, h2⟩ := 𝒜.overlap b a
  convert isOpen_ratPoint_preimage den num hV using 1
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hx := (h1 x).1 ⟨y, hxy⟩
    refine ⟨hx, ?_⟩
    rwa [𝒜.injective a ((h2 x hx).trans hxy.symm)]
  · rintro ⟨hx, hy⟩
    exact ⟨_, hy, h2 x hx⟩

theorem isOpen_range_chart (𝒜 : Atlas F X A σ) (a : A) :
    IsOpen[𝒜.topology] (Set.range (𝒜.chart a)) := by
  rw [← Set.image_univ]
  exact 𝒜.isOpen_chart_image a (@isOpen_univ _ (zariski F σ))

/-- A map from a subset of affine space is regular when, near each point, it is given in some chart
by polynomials over a nonvanishing denominator. -/
def IsRegular (𝒜 : Atlas F X A σ) {D : Set (τ → F)} (ψ : D → X) : Prop :=
  ∀ z : D, ∃ (a : A) (den : MvPolynomial τ F) (num : σ → MvPolynomial τ F),
    eval z.1 den ≠ 0 ∧ ∀ y : D, eval y.1 den ≠ 0 → 𝒜.chart a (ratPoint den num y.1) = ψ y

theorem IsRegular.congr {𝒜 : Atlas F X A σ} {D : Set (τ → F)} {ψ φ : D → X}
    (h : 𝒜.IsRegular ψ) (hφ : ∀ z, ψ z = φ z) : 𝒜.IsRegular φ := by
  rwa [← funext hφ]

/-- Regular maps are continuous. -/
theorem IsRegular.isOpen_preimage {𝒜 : Atlas F X A σ} {D : Set (τ → F)} {ψ : D → X}
    (h : 𝒜.IsRegular ψ) (hD : IsOpen[zariski F τ] D) {U : Set X} (hU : IsOpen[𝒜.topology] U) :
    IsOpen[zariski F τ] (Subtype.val '' (ψ ⁻¹' U)) := by
  let := zariski F τ
  choose a den num h1 h2 using h
  have : Subtype.val '' (ψ ⁻¹' U) = ⋃ z : D, D ∩
      {y | eval y (den z) ≠ 0 ∧ ratPoint (den z) (num z) y ∈ 𝒜.chart (a z) ⁻¹' U} := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, y.2, h1 y, ?_⟩
      rwa [Set.mem_preimage, h2 y y (h1 y)]
    · rintro ⟨z, hy, hz, hU⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rwa [Set.mem_preimage, h2 z ⟨y, hy⟩ hz] at hU
  rw [this]
  exact isOpen_iUnion fun z => hD.inter (isOpen_ratPoint_preimage _ _ (𝒜.isOpen_iff.1 hU _))

/-- The image of a regular map from a nonempty open subset of affine space is irreducible. -/
theorem IsRegular.isIrreducible_range [Infinite F] {𝒜 : Atlas F X A σ} {D : Set (τ → F)}
    {ψ : D → X} (h : 𝒜.IsRegular ψ) (hD : IsOpen[zariski F τ] D) (hne : D.Nonempty) :
    @IsIrreducible X 𝒜.topology (Set.range ψ) := by
  let := zariski F τ
  let := 𝒜.topology
  have := preirreducibleSpace_zariski (F := F) (σ := τ)
  obtain ⟨z, hz⟩ := hne
  refine ⟨⟨_, ⟨z, hz⟩, rfl⟩, ?_⟩
  rintro U V hU hV ⟨_, ⟨x, rfl⟩, hx⟩ ⟨_, ⟨y, rfl⟩, hy⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩ := nonempty_preirreducible_inter
    (h.isOpen_preimage hD hU) (h.isOpen_preimage hD hV) ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
  obtain rfl := Subtype.ext hpq
  exact ⟨_, ⟨q, rfl⟩, hp, hq⟩

theorem ratPoint_rename (e : τ → υ) (den : MvPolynomial τ F) (num : σ → MvPolynomial τ F)
    (x : υ → F) :
    ratPoint (rename e den) (fun k => rename e (num k)) x = ratPoint den num (x ∘ e) := by
  funext k; simp only [ratPoint, eval_rename]

/-! #### Products -/

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Numerators over the common denominator `∏ i, den i`. -/
def commonNum (den : ι → MvPolynomial τ F) (num : ι → σ → MvPolynomial τ F)
    (k : ι × σ) : MvPolynomial τ F := num k.1 k.2 * ∏ i ∈ Finset.univ.erase k.1, den i

theorem ratPoint_commonNum (den : ι → MvPolynomial τ F) (num : ι → σ → MvPolynomial τ F)
    (x : τ → F) (h : eval x (∏ i, den i) ≠ 0) (i : ι) :
    (fun k => ratPoint (∏ i, den i) (commonNum den num) x (i, k)) =
      ratPoint (den i) (num i) x := by
  funext k
  have hi := Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)
  rw [← hi, map_mul] at h
  simp only [ratPoint, commonNum]
  rw [← hi, map_mul, map_mul, mul_div_mul_right _ _ (right_ne_zero_of_mul h)]

omit [DecidableEq ι] in
theorem eval_prod_ne_zero {den : ι → MvPolynomial τ F} {x : τ → F} :
    eval x (∏ i, den i) ≠ 0 ↔ ∀ i, eval x (den i) ≠ 0 := by
  rw [map_prod, Finset.prod_ne_zero_iff]; simp

/-- The atlas of a finite power, with a chart chosen for each factor. -/
def pi (𝒜 : Atlas F X A σ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Atlas F (ι → X) (ι → A) (ι × σ) where
  chart a x i := 𝒜.chart (a i) fun k => x (i, k)
  injective a x y h := funext fun k => congrFun (𝒜.injective _ (congrFun h k.1)) k.2
  cover p := by
    choose a x h using fun i => 𝒜.cover (p i)
    exact ⟨a, fun k => x k.1 k.2, funext h⟩
  overlap a b := by
    choose den num h1 h2 using fun i => 𝒜.overlap (a i) (b i)
    let e (i : ι) : σ → ι × σ := Prod.mk i
    have hd (x : ι × σ → F) (i) :
        eval x (MvPolynomial.rename (e i) (den i)) = eval (x ∘ e i) (den i) := eval_rename ..
    refine ⟨∏ i, MvPolynomial.rename (e i) (den i),
      commonNum (fun i => MvPolynomial.rename (e i) (den i))
        (fun i k => MvPolynomial.rename (e i) (num i k)), fun x => ?_, fun x hx => ?_⟩
    · rw [eval_prod_ne_zero]
      simp only [hd, ← h1]
      constructor
      · rintro ⟨y, hy⟩ i
        exact ⟨_, congrFun hy i⟩
      · intro h
        choose y hy using h
        exact ⟨fun k => y k.1 k.2, funext hy⟩
    · funext i
      rw [ratPoint_commonNum _ _ x hx i, ratPoint_rename]
      exact h2 i _ (by rw [← hd]; exact eval_prod_ne_zero.1 hx i)

theorem IsRegular.pi {𝒜 : Atlas F X A σ} {D : Set (τ → F)} {ψ : D → ι → X}
    (h : ∀ i, 𝒜.IsRegular fun z => ψ z i) : (𝒜.pi ι).IsRegular ψ := fun z => by
  choose a den num h1 h2 using fun i => h i z
  refine ⟨a, ∏ i, den i, commonNum den num, eval_prod_ne_zero.2 h1, fun y hy => funext fun i => ?_⟩
  change 𝒜.chart (a i) _ = _
  rw [ratPoint_commonNum _ _ _ hy i]
  exact h2 i y (eval_prod_ne_zero.1 hy i)

end Pi

section Prod

theorem ratPoint_mul_left (d d' : MvPolynomial υ F) (num : σ → MvPolynomial υ F) (x : υ → F)
    (h : eval x d' ≠ 0) :
    ratPoint (d * d') (fun k => num k * d') x = ratPoint d num x := by
  funext k
  simp only [ratPoint, map_mul]
  exact mul_div_mul_right _ _ h

theorem ratPoint_mul_right (d d' : MvPolynomial υ F) (num : σ → MvPolynomial υ F) (x : υ → F)
    (h : eval x d ≠ 0) :
    ratPoint (d * d') (fun k => num k * d) x = ratPoint d' num x := by
  rw [mul_comm d d']; exact ratPoint_mul_left d' d num x h

/-- The atlas of a product. -/
def prod (𝒜 : Atlas F X A σ) (ℬ : Atlas F Y B τ) : Atlas F (X × Y) (A × B) (σ ⊕ τ) where
  chart a x := (𝒜.chart a.1 (x ∘ Sum.inl), ℬ.chart a.2 (x ∘ Sum.inr))
  injective a x y h := by
    have h1 := 𝒜.injective _ (congrArg Prod.fst h)
    have h2 := ℬ.injective _ (congrArg Prod.snd h)
    funext k
    cases k with
    | inl k => exact congrFun h1 k
    | inr k => exact congrFun h2 k
  cover p := by
    obtain ⟨a, x, hx⟩ := 𝒜.cover p.1
    obtain ⟨b, y, hy⟩ := ℬ.cover p.2
    exact ⟨(a, b), Sum.elim x y, Prod.ext hx hy⟩
  overlap a b := by
    obtain ⟨d, num, h1, h2⟩ := 𝒜.overlap a.1 b.1
    obtain ⟨d', num', h1', h2'⟩ := ℬ.overlap a.2 b.2
    refine ⟨MvPolynomial.rename Sum.inl d * MvPolynomial.rename Sum.inr d',
      Sum.elim (fun k => MvPolynomial.rename Sum.inl (num k) * MvPolynomial.rename Sum.inr d')
        (fun k => MvPolynomial.rename Sum.inr (num' k) * MvPolynomial.rename Sum.inl d),
      fun x => ?_, fun x hx => ?_⟩
    · rw [map_mul, mul_ne_zero_iff, eval_rename, eval_rename, ← h1, ← h1']
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨⟨_, congrArg Prod.fst hy⟩, ⟨_, congrArg Prod.snd hy⟩⟩
      · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
        exact ⟨Sum.elim y z, Prod.ext hy hz⟩
    · rw [map_mul] at hx
      have hl := left_ne_zero_of_mul hx
      have hr := right_ne_zero_of_mul hx
      refine Prod.ext ?_ ?_
      · change 𝒜.chart b.1 (ratPoint _ (fun k => _ * _) x) = _
        rw [ratPoint_mul_left _ _ _ _ hr, ratPoint_rename]
        exact h2 _ (by rwa [eval_rename] at hl)
      · change ℬ.chart b.2 (ratPoint _ (fun k => _ * _) x) = _
        rw [ratPoint_mul_right _ _ _ _ hl, ratPoint_rename]
        exact h2' _ (by rwa [eval_rename] at hr)

theorem IsRegular.prod {𝒜 : Atlas F X A σ} {ℬ : Atlas F Y B τ} {D : Set (υ → F)} {ψ : D → X}
    {φ : D → Y} (h : 𝒜.IsRegular ψ) (h' : ℬ.IsRegular φ) :
    (𝒜.prod ℬ).IsRegular fun z => (ψ z, φ z) := fun z => by
  obtain ⟨a, d, num, h1, h2⟩ := h z
  obtain ⟨b, d', num', h1', h2'⟩ := h' z
  refine ⟨(a, b), d * d', Sum.elim (fun k => num k * d') (fun k => num' k * d),
    by rw [map_mul]; exact mul_ne_zero h1 h1', fun y hy => ?_⟩
  rw [map_mul] at hy
  have hl := left_ne_zero_of_mul hy
  have hr := right_ne_zero_of_mul hy
  refine Prod.ext ?_ ?_
  · change 𝒜.chart a (ratPoint _ (fun k => _ * _) y.1) = _
    rw [ratPoint_mul_left _ _ _ _ hr]; exact h2 y hl
  · change ℬ.chart b (ratPoint _ (fun k => _ * _) y.1) = _
    rw [ratPoint_mul_right _ _ _ _ hl]; exact h2' y hr

end Prod

end Atlas

/-! ### Charts of the Grassmannian of lines -/

section LineChart

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The minor of the rows `i, j` of the frame with columns `u, v`. -/
def minor (u v : Fin 4 → R) (i j : Fin 4) : R := u i * v j - v i * u j

/-- First column of the frame whose rows `p 0, p 1` form the identity matrix. The four free entries
are `a (k, l)`, in the row `p (k + 2)` and the column `l`. -/
def lineU (p : Equiv.Perm (Fin 4)) (a : Fin 2 × Fin 2 → R) (i : Fin 4) : R :=
  ![1, 0, a (0, 0), a (1, 0)] (p.symm i)

/-- Second column of the frame whose rows `p 0, p 1` form the identity matrix. -/
def lineV (p : Equiv.Perm (Fin 4)) (a : Fin 2 × Fin 2 → R) (i : Fin 4) : R :=
  ![0, 1, a (0, 1), a (1, 1)] (p.symm i)

/-- Numerators of the coordinates in the chart `p` of the line with frame `u, v`. The denominator
is `minor u v (p 0) (p 1)`. -/
def lineNum (u v : Fin 4 → R) (p : Equiv.Perm (Fin 4)) (k : Fin 2 × Fin 2) : R :=
  ![minor u v (p (![2, 3] k.1)) (p 1), minor u v (p 0) (p (![2, 3] k.1))] k.2

theorem map_minor (f : R →+* S) (u v : Fin 4 → R) (i j : Fin 4) :
    f (minor u v i j) = minor (f ∘ u) (f ∘ v) i j := by simp [minor]

theorem map_lineU (f : R →+* S) (p : Equiv.Perm (Fin 4)) (a : Fin 2 × Fin 2 → R) :
    f ∘ lineU p a = lineU p (f ∘ a) := by
  funext i
  simp only [Function.comp_apply, lineU]
  generalize p.symm i = j
  fin_cases j <;> simp

theorem map_lineV (f : R →+* S) (p : Equiv.Perm (Fin 4)) (a : Fin 2 × Fin 2 → R) :
    f ∘ lineV p a = lineV p (f ∘ a) := by
  funext i
  simp only [Function.comp_apply, lineV]
  generalize p.symm i = j
  fin_cases j <;> simp

theorem map_lineNum (f : R →+* S) (u v : Fin 4 → R) (p : Equiv.Perm (Fin 4)) (k : Fin 2 × Fin 2) :
    f (lineNum u v p k) = lineNum (f ∘ u) (f ∘ v) p k := by
  obtain ⟨k, l⟩ := k
  fin_cases l <;> simp [lineNum, map_minor]

theorem lineU_div (u v : Fin 4 → F) (p : Equiv.Perm (Fin 4)) {D : F}
    (hD : D = minor u v (p 0) (p 1)) (h : D ≠ 0) :
    lineU p (fun k => lineNum u v p k / D) = (v (p 1) / D) • u + (-u (p 1) / D) • v := by
  rw [minor] at hD
  funext i
  obtain ⟨j, rfl⟩ := p.surjective i
  simp only [lineU, Equiv.symm_apply_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases j <;> simp [lineNum, minor] <;> field_simp <;>
    first | ring1 | linear_combination hD

theorem lineV_div (u v : Fin 4 → F) (p : Equiv.Perm (Fin 4)) {D : F}
    (hD : D = minor u v (p 0) (p 1)) (h : D ≠ 0) :
    lineV p (fun k => lineNum u v p k / D) = (-v (p 0) / D) • u + (u (p 0) / D) • v := by
  rw [minor] at hD
  funext i
  obtain ⟨j, rfl⟩ := p.surjective i
  simp only [lineV, Equiv.symm_apply_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases j <;> simp [lineNum, minor] <;> field_simp <;>
    first | ring1 | linear_combination hD

theorem lineU_zero (p : Equiv.Perm (Fin 4)) (a : Fin 2 × Fin 2 → R) : lineU p a (p 0) = 1 := by
  simp [lineU]
theorem lineU_one (p : Equiv.Perm (Fin 4)) (a : Fin 2 × Fin 2 → R) : lineU p a (p 1) = 0 := by
  simp [lineU]
theorem lineV_zero (p : Equiv.Perm (Fin 4)) (a : Fin 2 × Fin 2 → R) : lineV p a (p 0) = 0 := by
  simp [lineV]
theorem lineV_one (p : Equiv.Perm (Fin 4)) (a : Fin 2 × Fin 2 → R) : lineV p a (p 1) = 1 := by
  simp [lineV]

/-- The chart of the Grassmannian on which the rows `p 0, p 1` of a frame are invertible. -/
def lineChart (p : Equiv.Perm (Fin 4)) (a : Fin 2 × Fin 2 → F) : Line F :=
  Line.ofBasis (lineU p a) (lineV p a) (by
    rw [LinearIndependent.pair_iff]
    intro s t h
    exact ⟨by simpa [lineU_zero, lineV_zero] using congrFun h (p 0),
      by simpa [lineU_one, lineV_one] using congrFun h (p 1)⟩)

theorem lineChart_isBasis (p : Equiv.Perm (Fin 4)) (a : Fin 2 × Fin 2 → F) :
    (lineChart p a).IsBasis (lineU p a) (lineV p a) := rfl

/-- The coordinates of a line in the chart `p` are quotients of minors of any frame. -/
theorem lineChart_lineNum {L : Line F} {u v : Fin 4 → F} (hb : L.IsBasis u v)
    (p : Equiv.Perm (Fin 4)) (h : minor u v (p 0) (p 1) ≠ 0) :
    lineChart p (fun k => lineNum u v p k / minor u v (p 0) (p 1)) = L := by
  refine Line.ext (Submodule.eq_of_le_of_finrank_eq ?_
    ((lineChart p _).finrank_eq.trans L.finrank_eq.symm))
  rw [← lineChart_isBasis, ← hb, Submodule.span_le, lineU_div u v p rfl h, lineV_div u v p rfl h]
  have hu : u ∈ Submodule.span F {u, v} := Submodule.subset_span (by simp)
  have hv : v ∈ Submodule.span F {u, v} := Submodule.subset_span (by simp)
  rintro _ (rfl | rfl) <;>
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hv)

/-- A line lies in the chart `p` exactly when the minor of its rows `p 0, p 1` is nonzero. -/
theorem mem_range_lineChart_iff {L : Line F} {u v : Fin 4 → F} (hb : L.IsBasis u v)
    (p : Equiv.Perm (Fin 4)) :
    L ∈ Set.range (lineChart p) ↔ minor u v (p 0) (p 1) ≠ 0 := by
  refine ⟨?_, fun h => ⟨_, lineChart_lineNum hb p h⟩⟩
  rintro ⟨a, rfl⟩ h0
  -- a vector of the line vanishing in the two pivot rows is zero
  have key (s t : F) (h : s * u (p 0) + t * v (p 0) = 0) (h' : s * u (p 1) + t * v (p 1) = 0) :
      s = 0 ∧ t = 0 := by
    refine LinearIndependent.pair_iff.1 hb.linearIndependent s t ?_
    have hm : s • u + t • v ∈ (lineChart p a).space := by
      rw [← hb]; exact Submodule.mem_span_pair.2 ⟨s, t, rfl⟩
    rw [← lineChart_isBasis] at hm
    obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hm
    have h1 := congrFun hxy (p 0)
    have h2 := congrFun hxy (p 1)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lineU_zero, lineU_one, lineV_zero,
      lineV_one, h, h', mul_one, mul_zero, add_zero, zero_add] at h1 h2
    rw [← hxy, h1, h2, zero_smul, zero_smul, add_zero]
  rw [minor] at h0
  have h1 := key (v (p 1)) (-u (p 1)) (by linear_combination h0) (by ring)
  have h2 := key (v (p 0)) (-u (p 0)) (by ring) (by linear_combination -h0)
  exact one_ne_zero (key 1 0 (by simp [neg_eq_zero.1 h2.2]) (by simp [neg_eq_zero.1 h1.2])).1

theorem exists_perm_pivots {i j : Fin 4} (h : i ≠ j) :
    ∃ p : Equiv.Perm (Fin 4), p 0 = i ∧ p 1 = j := by
  refine ⟨Equiv.swap (Equiv.swap 0 i 1) j * Equiv.swap 0 i, ?_⟩
  revert i j; decide

theorem linearIndependent_iff_exists_minor {u v : Fin 4 → F} :
    LinearIndependent F ![u, v] ↔ ∃ p : Equiv.Perm (Fin 4), minor u v (p 0) (p 1) ≠ 0 := by
  constructor
  · intro h
    by_contra! h0
    have hm (i j) : minor u v i j = 0 := by
      by_cases hij : i = j
      · subst hij; simp [minor, mul_comm]
      · obtain ⟨p, rfl, rfl⟩ := exists_perm_pivots hij
        exact h0 p
    have hz (i) : v i = 0 ∧ -u i = 0 := by
      refine LinearIndependent.pair_iff.1 h _ _ (funext fun j => ?_)
      have := hm j i
      rw [minor] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination this
    refine h.ne_zero 0 (funext fun i => ?_)
    simpa using (hz i).2
  · rintro ⟨p, hp⟩
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h (p 0)
    have h1 := congrFun h (p 1)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    rw [minor] at hp
    constructor
    · exact (mul_eq_zero.1 (by linear_combination v (p 1) * h0 - v (p 0) * h1 :
        s * (u (p 0) * v (p 1) - v (p 0) * u (p 1)) = 0)).resolve_right hp
    · exact (mul_eq_zero.1 (by linear_combination u (p 0) * h1 - u (p 1) * h0 :
        t * (u (p 0) * v (p 1) - v (p 0) * u (p 1)) = 0)).resolve_right hp

theorem lineChart_injective (p : Equiv.Perm (Fin 4)) :
    Function.Injective (lineChart (F := F) p) := by
  intro a b h
  have hs : Submodule.span F {lineU p b, lineV p b} = Submodule.span F {lineU p a, lineV p a} :=
    (congrArg Line.space h).symm
  have hU : lineU p a = lineU p b := by
    have hm : lineU p a ∈ Submodule.span F {lineU p b, lineV p b} := by
      rw [hs]; exact Submodule.subset_span (by simp)
    obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hm
    have h1 : x = 1 := by simpa [lineU_zero, lineV_zero] using congrFun hxy (p 0)
    have h2 : y = 0 := by simpa [lineU_one, lineV_one] using congrFun hxy (p 1)
    rw [← hxy, h1, h2, one_smul, zero_smul, add_zero]
  have hV : lineV p a = lineV p b := by
    have hm : lineV p a ∈ Submodule.span F {lineU p b, lineV p b} := by
      rw [hs]; exact Submodule.subset_span (by simp)
    obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hm
    have h1 : x = 0 := by simpa [lineU_zero, lineV_zero] using congrFun hxy (p 0)
    have h2 : y = 1 := by simpa [lineU_one, lineV_one] using congrFun hxy (p 1)
    rw [← hxy, h1, h2, one_smul, zero_smul, zero_add]
  funext ⟨k, l⟩
  have u2 := congrFun hU (p 2)
  have u3 := congrFun hU (p 3)
  have v2 := congrFun hV (p 2)
  have v3 := congrFun hV (p 3)
  simp only [lineU, lineV, Equiv.symm_apply_apply] at u2 u3 v2 v3
  fin_cases k <;> fin_cases l
  exacts [u2, v2, u3, v3]

theorem eval_comp_X {σ : Type*} (x : σ → F) : (eval x : MvPolynomial σ F → F) ∘ X = x :=
  funext fun _ => eval_X _

/-- The finite atlas of the Grassmannian of lines, with four coordinates in each chart. The change
from the chart `p` to the chart `q` is given by the minors `lineNum`, and is defined where the minor
of the rows `q 0, q 1` is nonzero. -/
def lineAtlas (F : Type*) [Field F] :
    Atlas F (Line F) (Equiv.Perm (Fin 4)) (Fin 2 × Fin 2) where
  chart := lineChart
  injective := lineChart_injective
  cover L := by
    obtain ⟨u, v, hb⟩ := L.exists_isBasis
    obtain ⟨p, hp⟩ := linearIndependent_iff_exists_minor.1 hb.linearIndependent
    exact ⟨p, _, lineChart_lineNum hb p hp⟩
  overlap p q := by
    have hd (x : Fin 2 × Fin 2 → F) : eval x (minor (lineU p X) (lineV p X) (q 0) (q 1)) =
        minor (lineU p x) (lineV p x) (q 0) (q 1) := by
      rw [map_minor, map_lineU, map_lineV, eval_comp_X]
    refine ⟨minor (lineU p X) (lineV p X) (q 0) (q 1), lineNum (lineU p X) (lineV p X) q,
      fun x => ?_, fun x hx => ?_⟩
    · rw [hd]; exact mem_range_lineChart_iff (lineChart_isBasis p x) q
    · rw [hd] at hx
      rw [← lineChart_lineNum (lineChart_isBasis p x) q hx]
      congr 1
      funext k
      rw [ratPoint, hd, map_lineNum, map_lineU, map_lineV, eval_comp_X]

/-- The line spanned by two vectors with polynomial coordinates is a regular function. -/
theorem lineAtlas_isRegular {τ : Type*} {D : Set (τ → F)} (U V : Fin 4 → MvPolynomial τ F)
    (h : ∀ z : D, LinearIndependent F ![eval z.1 ∘ U, eval z.1 ∘ V]) :
    (lineAtlas F).IsRegular fun z : D => Line.ofBasis _ _ (h z) := fun z => by
  obtain ⟨p, hp⟩ := linearIndependent_iff_exists_minor.1 (h z)
  refine ⟨p, minor U V (p 0) (p 1), lineNum U V p, by rwa [map_minor], fun y hy => ?_⟩
  rw [map_minor] at hy
  change lineChart p _ = Line.ofBasis _ _ (h y)
  rw [← lineChart_lineNum (Line.ofBasis_isBasis _ _ (h y)) p hy]
  congr 1
  funext k
  rw [ratPoint, map_minor, map_lineNum]

end LineChart

/-! ### Charts of projective space -/

section ProjChart

variable {R S V : Type*} [CommRing R] [CommRing S] [AddCommGroup V] [Module F V] {d : ℕ}

/-- The vector with coordinate `r` equal to one and the other coordinates `y`. -/
def homog (r : Fin (d + 1)) (y : Fin d → R) : Fin (d + 1) → R :=
  Fin.insertNth (α := fun _ => R) r 1 y

@[simp] theorem homog_same (r : Fin (d + 1)) (y : Fin d → R) : homog r y r = 1 :=
  Fin.insertNth_apply_same (α := fun _ => R) r 1 y

@[simp] theorem homog_succAbove (r : Fin (d + 1)) (y : Fin d → R) (k : Fin d) :
    homog r y (r.succAbove k) = y k := Fin.insertNth_apply_succAbove (α := fun _ => R) r 1 y k

theorem map_homog (f : R →+* S) (r : Fin (d + 1)) (y : Fin d → R) :
    f ∘ homog r y = homog r (f ∘ y) :=
  funext ((Fin.forall_iff_succAbove r).2 ⟨by simp, fun k => by simp⟩)

/-- The affine chart of `ℙ V` on which the coordinate `r` is nonzero. The coordinates of `V` are
given by `e`. -/
def projChart (e : (Fin (d + 1) → F) ≃ₗ[F] V) (r : Fin (d + 1)) (y : Fin d → F) : ℙ F V :=
  Projectivization.mk F (e (homog r y)) (fun h => by
    have := congrFun (e.map_eq_zero_iff.1 h) r
    simp at this)

theorem mk_eq_projChart_iff (e : (Fin (d + 1) → F) ≃ₗ[F] V) {v : Fin (d + 1) → F} (hv : e v ≠ 0)
    (r : Fin (d + 1)) (y : Fin d → F) :
    Projectivization.mk F (e v) hv = projChart e r y ↔
      v r ≠ 0 ∧ ∀ k, y k * v r = v (r.succAbove k) := by
  rw [projChart, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    rw [← map_smul] at ha
    obtain rfl := e.injective ha
    refine ⟨fun h => hv ?_, fun k => by simp [mul_comm]⟩
    have : a = 0 := by simpa using h
    rw [this, zero_smul, map_zero]
  · rintro ⟨-, h⟩
    refine ⟨v r, ?_⟩
    rw [← map_smul]
    congr 1
    exact funext ((Fin.forall_iff_succAbove r).2 ⟨by simp, fun k => by simp [← h k, mul_comm]⟩)

theorem projChart_div (e : (Fin (d + 1) → F) ≃ₗ[F] V) {v : Fin (d + 1) → F} (hv : e v ≠ 0)
    {r : Fin (d + 1)} (h : v r ≠ 0) :
    projChart e r (fun k => v (r.succAbove k) / v r) = Projectivization.mk F (e v) hv :=
  ((mk_eq_projChart_iff e hv r _).2 ⟨h, fun _ => div_mul_cancel₀ _ h⟩).symm

theorem exists_coord_ne_zero (e : (Fin (d + 1) → F) ≃ₗ[F] V) {v : Fin (d + 1) → F}
    (hv : e v ≠ 0) : ∃ r, v r ≠ 0 := by
  by_contra! h
  exact hv (by rw [show v = 0 from funext h, map_zero])

/-- The finite atlas of projective space of dimension `d`. The change from the chart `r` to the
chart `q` divides by the coordinate `q`. -/
def projAtlas (e : (Fin (d + 1) → F) ≃ₗ[F] V) : Atlas F (ℙ F V) (Fin (d + 1)) (Fin d) where
  chart := projChart e
  injective r y y' h := by
    have := ((mk_eq_projChart_iff e _ r y').1 h).2
    exact funext fun k => by simpa using (this k).symm
  cover p := by
    induction p using Projectivization.ind with
    | h v hv =>
    obtain ⟨w, rfl⟩ := e.surjective v
    obtain ⟨r, hr⟩ := exists_coord_ne_zero e hv
    exact ⟨r, _, projChart_div e hv hr⟩
  overlap r q := by
    have hd (x : Fin d → F) (k) : eval x (homog r X k) = homog r x k := by
      rw [← eval_comp_X x, ← map_homog, eval_comp_X]; rfl
    refine ⟨homog r X q, fun k => homog r X (q.succAbove k), fun x => ?_, fun x hx => ?_⟩
    · rw [hd]
      constructor
      · rintro ⟨y, hy⟩
        exact ((mk_eq_projChart_iff e _ q y).1 hy.symm).1
      · exact fun h => ⟨_, projChart_div e _ h⟩
    · rw [hd] at hx
      rw [show ratPoint (homog r X q) (fun k => homog r X (q.succAbove k)) x =
        fun k => homog r x (q.succAbove k) / homog r x q from
          funext fun k => by rw [ratPoint, hd, hd]]
      exact projChart_div e _ hx

/-- A projective point with polynomial homogeneous coordinates is a regular function. -/
theorem projAtlas_isRegular (e : (Fin (d + 1) → F) ≃ₗ[F] V) {τ : Type*} {D : Set (τ → F)}
    (P : Fin (d + 1) → MvPolynomial τ F) (h : ∀ z : D, e (eval z.1 ∘ P) ≠ 0) :
    (projAtlas e).IsRegular fun z : D => Projectivization.mk F _ (h z) := fun z => by
  obtain ⟨r, hr⟩ := exists_coord_ne_zero e (h z)
  exact ⟨r, P r, fun k => P (r.succAbove k), hr, fun y hy => projChart_div e (h y) hy⟩

end ProjChart

/-! ### Charts of the camera space -/

section CameraChart

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The matrix with the given twelve entries, row by row. -/
def matOf (y : Fin 12 → R) : Matrix (Fin 3) (Fin 4) R :=
  Matrix.of fun i j => y (finProdFinEquiv (i, j))

theorem map_matOf (f : R →+* S) (y : Fin 12 → R) : (matOf y).map f = matOf (f ∘ y) := rfl

/-- The entries of a matrix as linear coordinates. -/
def matEquiv (F : Type*) [Field F] : (Fin (11 + 1) → F) ≃ₗ[F] Matrix (Fin 3) (Fin 4) F where
  toFun := matOf
  invFun C k := C ((finProdFinEquiv (m := 3) (n := 4)).symm k).1
    ((finProdFinEquiv (m := 3) (n := 4)).symm k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := funext fun k => congrArg y ((finProdFinEquiv (m := 3) (n := 4)).apply_symm_apply k)
  right_inv C := by
    ext i j
    change C (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = C i j
    rw [finProdFinEquiv.symm_apply_apply]

/-- The finite atlas of the space `ℙ¹¹` of nonzero `3 × 4` matrices up to scale, with one entry
normalized to one and eleven coordinates in each chart. -/
def matAtlas (F : Type*) [Field F] :
    Atlas F (ℙ F (Matrix (Fin 3) (Fin 4) F)) (Fin 12) (Fin 11) := projAtlas (matEquiv F)

/-- Rank three is the nonvanishing of one of finitely many minors. -/
theorem rank_eq_three_iff (C : Matrix (Fin 3) (Fin 4) F) :
    C.rank = 3 ↔ ∃ t : Fin 3 → Fin 4, (C.submatrix id t).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨κ, a, ha, hs, hli⟩ := exists_linearIndependent' F C.col
    have : Fintype κ := Fintype.ofInjective a ha
    have hc : Fintype.card κ = 3 := by
      rw [← finrank_span_eq_card hli, hs, ← Matrix.rank_eq_finrank_span_cols, h]
    let e := (Fintype.equivFinOfCardEq hc).symm
    refine ⟨a ∘ e, ?_⟩
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_col_iff_isUnit]
    exact hli.comp e e.injective
  · rintro ⟨t, ht⟩
    have h1 : C.submatrix id t = C * (1 : Matrix (Fin 4) (Fin 4) F).submatrix id t := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    have h2 := Matrix.rank_of_det_ne_zero ht
    rw [h1, Fintype.card_fin] at h2
    exact le_antisymm (Matrix.rank_le_height C) (h2.ge.trans (Matrix.rank_mul_le_left _ _))

end CameraChart

/-! ### The source of the observation map -/

section Source

variable {n : ℕ} {ι : Type*}

/-- The variety `Gr(2,4)ⁿ × (ℙ¹¹)ᵐ` containing the valid generators. -/
abbrev Source (F : Type*) [Field F] (n : ℕ) (ι : Type*) :=
  World F n × (ι → ℙ F (Matrix (Fin 3) (Fin 4) F))

/-- The pivots of a chart of the source, two rows for each line and one entry for each camera. -/
abbrev SourcePivot (n : ℕ) (ι : Type*) := (Fin n → Equiv.Perm (Fin 4)) × (ι → Fin 12)

/-- The coordinates of a chart of the source, four for each line and eleven for each camera. -/
abbrev SourceVar (n : ℕ) (ι : Type*) := (Fin n × (Fin 2 × Fin 2)) ⊕ (ι × Fin 11)

theorem card_sourceVar [Fintype ι] :
    Fintype.card (SourceVar n ι) = 4 * n + 11 * Fintype.card ι := by
  simp [mul_comm]

/-- The point of the source given by a valid scene. -/
def Scene.toSource (s : Scene F n ι) : Source F n ι := (s.world, fun j => (s.camera j).point)

theorem Scene.toSource_injective : Function.Injective (Scene.toSource (F := F) (n := n) (ι := ι)) :=
  fun _ _ h => Scene.ext (congrArg Prod.fst h)
    (funext fun j => Camera.ext (congrFun (congrArg Prod.snd h) j))

variable (F n ι) in
/-- The valid points of the source. -/
def validSet : Set (Source F n ι) := Set.range Scene.toSource

/-- Validity of a view in coordinates. -/
theorem valid_mk'_iff {C : Matrix (Fin 3) (Fin 4) F} (hC : C.rank = 3) {w : World F n}
    {u v : Fin n → Fin 4 → F} (hb : ∀ i, (w i).IsBasis (u i) (v i)) :
    Valid (Camera.mk' C hC) w ↔ (∀ i, imageVec C (u i) (v i) ≠ 0) ∧
      ∀ i j, i ≠ j → imageVec C (u i) (v i) ⨯₃ imageVec C (u j) (v j) ≠ 0 := by
  have key (hv : ∀ i, Visible (Camera.mk' C hC) (w i)) (i j) :
      imageVec C (u i) (v i) ⨯₃ imageVec C (u j) (v j) ≠ 0 ↔
        imageLine _ (w i) (hv i) ≠ imageLine _ (w j) (hv j) := by
    rw [imageLine_mk hC (hb i), imageLine_mk hC (hb j), crossProduct_ne_zero_iff_linearIndependent,
      ← Projectivization.independent_pair_iff_ne,
      Projectivization.independent_mk_iff_LinearIndependent]
  constructor
  · intro h
    exact ⟨fun i => (visible_mk'_iff hC (hb i)).1 (h.visible i),
      fun i j hij => (key h.visible i j).2 (h.injective.ne hij)⟩
  · rintro ⟨h, h'⟩
    have hv i := (visible_mk'_iff hC (hb i)).2 (h i)
    exact ⟨hv, fun i j hij => by_contra fun hne => (key hv i j).1 (h' i j hne) hij⟩

theorem mk_mem_validSet_iff {w : World F n} {u v : Fin n → Fin 4 → F}
    (hb : ∀ i, (w i).IsBasis (u i) (v i)) (C : ι → Matrix (Fin 3) (Fin 4) F) (hC : ∀ j, C j ≠ 0) :
    ((w, fun j => Projectivization.mk F (C j) (hC j)) : Source F n ι) ∈ validSet F n ι ↔
      ∀ j, (C j).rank = 3 ∧ (∀ i, imageVec (C j) (u i) (v i) ≠ 0) ∧
        ∀ i i', i ≠ i' → imageVec (C j) (u i) (v i) ⨯₃ imageVec (C j) (u i') (v i') ≠ 0 := by
  constructor
  · rintro ⟨⟨w', c, h⟩, hs⟩ j
    obtain rfl : w' = w := congrArg Prod.fst hs
    have hj : (c j).point = Projectivization.mk F (C j) (hC j) :=
      congrFun (congrArg Prod.snd hs) j
    have hr : (C j).rank = 3 := by have := (c j).rank_eq; rwa [hj] at this
    have hc : c j = Camera.mk' (C j) hr := Camera.ext hj
    exact ⟨hr, (valid_mk'_iff hr hb).1 (hc ▸ h j)⟩
  · intro h
    exact ⟨⟨w, fun j => Camera.mk' (C j) (h j).1, fun j => (valid_mk'_iff (h j).1 hb).2 (h j).2⟩,
      rfl⟩

/-! #### Coordinates of a chart -/

section Coord

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The camera matrix of the view `j` in a chart. -/
def chartMat (c : SourcePivot n ι) (x : SourceVar n ι → R) (j : ι) : Matrix (Fin 3) (Fin 4) R :=
  matOf (homog (d := 11) (c.2 j) fun k => x (.inr (j, k)))

/-- The homogeneous coordinates `Cu × Cv` of the image of the line `i` in the view `j`, as a
function of the coordinates of a chart of the source. -/
def chartImage (c : SourcePivot n ι) (x : SourceVar n ι → R) (j : ι) (i : Fin n) : Fin 3 → R :=
  (chartMat c x j *ᵥ lineU (c.1 i) fun k => x (.inl (i, k))) ⨯₃
    (chartMat c x j *ᵥ lineV (c.1 i) fun k => x (.inl (i, k)))

theorem map_cross (f : R →+* S) (a b : Fin 3 → R) : f ∘ (a ⨯₃ b) = (f ∘ a) ⨯₃ (f ∘ b) := by
  funext k
  fin_cases k <;> simp [cross_apply]

theorem map_chartMat (f : R →+* S) (c : SourcePivot n ι) (x : SourceVar n ι → R) (j : ι) :
    (chartMat c x j).map f = chartMat c (f ∘ x) j := by
  rw [chartMat, map_matOf, map_homog]; rfl

theorem map_chartImage (f : R →+* S) (c : SourcePivot n ι) (x : SourceVar n ι → R) (j : ι)
    (i : Fin n) : f ∘ chartImage c x j i = chartImage c (f ∘ x) j i := by
  have h (M : Matrix (Fin 3) (Fin 4) R) (v : Fin 4 → R) :
      f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) := funext fun i => f.map_mulVec M v i
  rw [chartImage, map_cross, h, h, map_chartMat, map_lineU, map_lineV]; rfl

theorem map_chartDet (f : R →+* S) (c : SourcePivot n ι) (x : SourceVar n ι → R) (j : ι)
    (t : Fin 3 → Fin 4) : f ((chartMat c x j).submatrix id t).det =
      ((chartMat c (f ∘ x) j).submatrix id t).det := by
  rw [RingHom.map_det, ← map_chartMat]; rfl

end Coord

section Atlas

variable [Fintype ι] [DecidableEq ι]

/-- The finite atlas of the source, with `4n + 11m` coordinates in each chart. -/
def sourceAtlas (F : Type*) [Field F] (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Atlas F (Source F n ι) (SourcePivot n ι) (SourceVar n ι) :=
  ((lineAtlas F).pi (Fin n)).prod ((matAtlas F).pi ι)

omit [Fintype ι] [DecidableEq ι] in
theorem chartMat_ne_zero (c : SourcePivot n ι) (x : SourceVar n ι → F) (j : ι) :
    chartMat c x j ≠ 0 := fun h => by
  change matEquiv F (homog (d := 11) (c.2 j) fun k => x (.inr (j, k))) = 0 at h
  have := congrFun ((matEquiv F).map_eq_zero_iff.1 h) (c.2 j)
  simp at this

theorem sourceAtlas_chart (c : SourcePivot n ι) (x : SourceVar n ι → F) :
    (sourceAtlas F n ι).chart c x = (fun i => lineChart (c.1 i) fun k => x (.inl (i, k)),
      fun j => Projectivization.mk F (chartMat c x j) (chartMat_ne_zero c x j)) := rfl

/-- Validity in the coordinates of a chart. -/
theorem chart_mem_validSet_iff (c : SourcePivot n ι) (x : SourceVar n ι → F) :
    (sourceAtlas F n ι).chart c x ∈ validSet F n ι ↔
      ∀ j, (chartMat c x j).rank = 3 ∧ (∀ i, chartImage c x j i ≠ 0) ∧
        ∀ i i', i ≠ i' → chartImage c x j i ⨯₃ chartImage c x j i' ≠ 0 := by
  rw [sourceAtlas_chart]
  exact mk_mem_validSet_iff (fun i => lineChart_isBasis _ _) _ _

omit [Fintype ι] [DecidableEq ι] in
theorem eval_chartImage (c : SourcePivot n ι) (x : SourceVar n ι → F) (j : ι) (i : Fin n) :
    eval x ∘ chartImage c X j i = chartImage c x j i := by rw [map_chartImage, eval_comp_X]

/-- Validity is a Zariski open condition. -/
theorem isOpen_validSet : IsOpen[(sourceAtlas F n ι).topology] (validSet F n ι) := by
  refine (sourceAtlas F n ι).isOpen_iff.2 fun c => ?_
  let := zariski F (SourceVar n ι)
  have hne (P : Fin 3 → MvPolynomial (SourceVar n ι) F) : IsOpen {x | eval x ∘ P ≠ 0} := by
    have : {x : SourceVar n ι → F | eval x ∘ P ≠ 0} = ⋃ k, {x | eval x (P k) ≠ 0} := by
      ext x; simp [funext_iff]
    rw [this]
    exact isOpen_iUnion fun k => isOpen_ne_zero _
  have : (sourceAtlas F n ι).chart c ⁻¹' validSet F n ι =
      ⋂ j, (⋃ t : Fin 3 → Fin 4, {x | eval x ((chartMat c X j).submatrix id t).det ≠ 0}) ∩
        ((⋂ i, {x | eval x ∘ chartImage c X j i ≠ 0}) ∩
          ⋂ i, ⋂ i', ⋂ _ : i ≠ i',
            {x | eval x ∘ (chartImage c X j i ⨯₃ chartImage c X j i') ≠ 0}) := by
    ext x
    simp only [Set.mem_preimage, chart_mem_validSet_iff, rank_eq_three_iff, Set.mem_iInter,
      Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, map_cross, eval_chartImage,
      map_chartDet, eval_comp_X]
  rw [this]
  exact isOpen_iInter_of_finite fun j => (isOpen_iUnion fun t => isOpen_ne_zero _).inter
    ((isOpen_iInter_of_finite fun i => hne _).inter (isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun i' => isOpen_iInter_of_finite fun _ => hne _))

omit [Fintype ι] [DecidableEq ι] in
/-- Over an infinite field there are valid generators for all numbers of lines and views. -/
theorem validSet_nonempty [Infinite F] : (validSet F n ι).Nonempty := by
  let a : Fin n ↪ F := Fin.valEmbedding.trans (Infinite.natEmbedding F)
  refine ⟨_, (mk_mem_validSet_iff (w := fun i => exampleLine (a i)) (fun i => rfl)
    (fun _ : ι => lastMatrix F) (fun _ => Camera.ne_zero_of_rank rank_lastMatrix)).2 fun j =>
      ⟨rank_lastMatrix, fun i h => ?_, fun i i' hi h => hi (a.injective ?_)⟩⟩
  · rw [imageVec_lastMatrix] at h
    simpa using congrFun h 2
  · rw [imageVec_lastMatrix, imageVec_lastMatrix] at h
    have := congrFun h 1
    simp [cross_apply] at this
    linear_combination this

/-! #### Irreducibility from frames -/

/-- Entries of `n` frames, each a `4 × 2` matrix, and of `m` matrices with twelve entries. -/
abbrev FrameVar (n : ℕ) (ι : Type*) := (Fin n × (Fin 4 × Fin 2)) ⊕ (ι × Fin 12)

variable (F n ι) in
/-- The frames of rank two, together with nonzero matrices. -/
def frameSet : Set (FrameVar n ι → F) :=
  {z | (∀ i, LinearIndependent F ![fun k => z (.inl (i, k, 0)), fun k => z (.inl (i, k, 1))]) ∧
    ∀ j, matEquiv F (fun k => z (.inr (j, k))) ≠ 0}

/-- The point of the source spanned by frames and matrices. -/
def frameMap (z : frameSet F n ι) : Source F n ι :=
  (fun i => Line.ofBasis _ _ (z.2.1 i), fun j => Projectivization.mk F _ (z.2.2 j))

omit [Fintype ι] [DecidableEq ι] in
theorem frameMap_surjective : Function.Surjective (frameMap (F := F) (n := n) (ι := ι)) := by
  rintro ⟨w, P⟩
  choose u v hb using fun i => (w i).exists_isBasis
  refine ⟨⟨Sum.elim (fun k => ![u k.1 k.2.1, v k.1 k.2.1] k.2.2)
    (fun k => (matEquiv F).symm (P k.1).rep k.2), fun i => (hb i).linearIndependent, fun j => ?_⟩,
    Prod.ext (funext fun i => Line.ext (hb i)) (funext fun j => ?_)⟩
  · exact ((matEquiv F).apply_symm_apply (P j).rep).trans_ne (P j).rep_ne_zero
  · refine Eq.trans ?_ (P j).mk_rep
    simp only [frameMap]
    congr 1
    exact (matEquiv F).apply_symm_apply (P j).rep

theorem isRegular_frameMap :
    (sourceAtlas F n ι).IsRegular (frameMap (F := F) (n := n) (ι := ι)) := by
  have h1 (i : Fin n) : (lineAtlas F).IsRegular fun z : frameSet F n ι => (frameMap z).1 i := by
    have h (z : frameSet F n ι) : LinearIndependent F
        ![eval z.1 ∘ fun k => X (.inl (i, k, 0)), eval z.1 ∘ fun k => X (.inl (i, k, 1))] := by
      simpa only [Function.comp_def, eval_X] using z.2.1 i
    refine (lineAtlas_isRegular _ _ h).congr fun z => Line.ext ?_
    simp only [frameMap, Line.ofBasis, Function.comp_def, eval_X]
  have h2 (j : ι) : (matAtlas F).IsRegular fun z : frameSet F n ι => (frameMap z).2 j := by
    have h (z : frameSet F n ι) : matEquiv F (eval z.1 ∘ fun k => X (.inr (j, k))) ≠ 0 := by
      simpa only [Function.comp_def, eval_X] using z.2.2 j
    refine (projAtlas_isRegular (matEquiv F) _ h).congr fun z => ?_
    simp only [frameMap, Function.comp_def, eval_X]
  exact (Atlas.IsRegular.pi h1).prod (Atlas.IsRegular.pi h2)

omit [DecidableEq ι] in
theorem isOpen_frameSet : IsOpen[zariski F _] (frameSet F n ι) := by
  let := zariski F (FrameVar n ι)
  have : frameSet F n ι =
      (⋂ i, ⋃ p : Equiv.Perm (Fin 4), {z | eval z (minor (fun k => X (.inl (i, k, 0)))
        (fun k => X (.inl (i, k, 1))) (p 0) (p 1)) ≠ 0}) ∩
      ⋂ j, ⋃ k, {z | eval z (X (.inr (j, k))) ≠ 0} := by
    ext z
    simp only [frameSet, linearIndependent_iff_exists_minor, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_iUnion, map_minor, Function.comp_def, eval_X, ne_eq,
      LinearEquiv.map_eq_zero_iff, funext_iff, not_forall, Pi.zero_apply]
  rw [this]
  exact (isOpen_iInter_of_finite fun i => isOpen_iUnion fun p => isOpen_ne_zero _).inter
    (isOpen_iInter_of_finite fun j => isOpen_iUnion fun k => isOpen_ne_zero _)

/-- The source is irreducible, as the image of the frames. -/
theorem isIrreducible_source [Infinite F] :
    @IsIrreducible _ (sourceAtlas F n ι).topology (Set.univ : Set (Source F n ι)) := by
  rw [← (frameMap_surjective (F := F) (n := n) (ι := ι)).range_eq]
  refine isRegular_frameMap.isIrreducible_range isOpen_frameSet ?_
  obtain ⟨p, -⟩ := validSet_nonempty (F := F) (n := n) (ι := ι)
  exact ⟨_, (frameMap_surjective p).choose.2⟩

/-- The valid generators form an irreducible set. -/
theorem isIrreducible_validSet [Infinite F] :
    @IsIrreducible _ (sourceAtlas F n ι).topology (validSet F n ι) := by
  let := (sourceAtlas F n ι).topology
  exact ⟨validSet_nonempty,
    isIrreducible_source.isPreirreducible.open_subset isOpen_validSet (Set.subset_univ _)⟩

/-- A nonempty open set of the source is dense, in particular the valid generators are. -/
theorem dense_of_isOpen_source [Infinite F] {U : Set (Source F n ι)}
    (hU : IsOpen[(sourceAtlas F n ι).topology] U) (hne : U.Nonempty) :
    @Dense _ (sourceAtlas F n ι).topology U := by
  let := (sourceAtlas F n ι).topology
  have : PreirreducibleSpace (Source F n ι) := ⟨isIrreducible_source.isPreirreducible⟩
  exact hU.dense hne

theorem dense_validSet [Infinite F] :
    @Dense _ (sourceAtlas F n ι).topology (validSet F n ι) :=
  dense_of_isOpen_source isOpen_validSet validSet_nonempty

/-! ### The observation map -/

/-- The coordinates of a chart of the image data, two for each line in each view. -/
abbrev ImageVar (n : ℕ) (ι : Type*) := ι × (Fin n × Fin 2)

/-- The finite atlas of ordered image data, with one coordinate of each image line normalized. -/
def imageAtlas (F : Type*) [Field F] (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Atlas F (OrderedData F n ι) (ι → Fin n → Fin 3) (ImageVar n ι) :=
  ((projAtlas (d := 2) (LinearEquiv.refl F (Fin 3 → F))).pi (Fin n)).pi ι

/-- The ordered images of a scene in the coordinates of a chart of the source. -/
theorem ordered_chart {s : Scene F n ι} {c : SourcePivot n ι} {x : SourceVar n ι → F}
    (h : s.toSource = (sourceAtlas F n ι).chart c x) (j : ι) (i : Fin n) :
    ∃ h0 : chartImage c x j i ≠ 0,
      s.ordered j i = Projectivization.mk F (chartImage c x j i) h0 := by
  have hx := (chart_mem_validSet_iff c x).1 ⟨s, h⟩ j
  obtain ⟨w, C, hv⟩ := s
  rw [sourceAtlas_chart] at h
  obtain rfl : w = _ := congrArg Prod.fst h
  have hc : C j = Camera.mk' (chartMat c x j) hx.1 := Camera.ext (congrFun (congrArg Prod.snd h) j)
  refine ⟨hx.2.1 i, ?_⟩
  have hvis := (hv j).visible i
  change imageLine (C j) _ hvis = _
  revert hvis
  rw [hc]
  exact fun hvis => imageLine_mk hx.1 (lineChart_isBasis _ _) hvis

/-- The observation map in coordinates. It is given by polynomials divided by one of them. -/
theorem ordered_eq_chart_iff {s : Scene F n ι} {c : SourcePivot n ι} {x : SourceVar n ι → F}
    (h : s.toSource = (sourceAtlas F n ι).chart c x) (q : ι → Fin n → Fin 3)
    (y : ImageVar n ι → F) :
    s.ordered = (imageAtlas F n ι).chart q y ↔ ∀ j i, chartImage c x j i (q j i) ≠ 0 ∧
      ∀ k : Fin 2, y (j, i, k) * chartImage c x j i (q j i) =
        chartImage c x j i ((q j i).succAbove k) := by
  rw [funext_iff]
  refine forall_congr' fun j => funext_iff.trans (forall_congr' fun i => ?_)
  obtain ⟨h0, h1⟩ := ordered_chart h j i
  rw [h1]
  exact mk_eq_projChart_iff (d := 2) (LinearEquiv.refl F (Fin 3 → F)) h0 (q j i) _

/-- The observation map is continuous on the valid generators. -/
theorem isOpen_ordered_preimage {U : Set (OrderedData F n ι)}
    (hU : IsOpen[(imageAtlas F n ι).topology] U) :
    IsOpen[(sourceAtlas F n ι).topology] (Scene.toSource '' (Scene.ordered ⁻¹' U)) := by
  refine (sourceAtlas F n ι).isOpen_iff.2 fun c => ?_
  let D := (sourceAtlas F n ι).chart c ⁻¹' validSet F n ι
  have h0 (z : D) (j) (i) : LinearEquiv.refl F (Fin 3 → F) (eval z.1 ∘ chartImage c X j i) ≠ 0 := by
    rw [eval_chartImage]
    exact (((chart_mem_validSet_iff c z.1).1 z.2 j).2.1 i)
  have hr : (imageAtlas F n ι).IsRegular
      fun z : D => fun j i => Projectivization.mk F _ (h0 z j i) :=
    .pi fun j => .pi fun i => projAtlas_isRegular (d := 2) (LinearEquiv.refl F (Fin 3 → F))
      (chartImage c X j i) fun z => h0 z j i
  convert hr.isOpen_preimage ((sourceAtlas F n ι).isOpen_iff.1 isOpen_validSet c) hU using 1
  have key (s : Scene F n ι) (z : D) (h : s.toSource = (sourceAtlas F n ι).chart c z.1) :
      s.ordered = fun j i => Projectivization.mk F _ (h0 z j i) := by
    funext j i
    obtain ⟨h1, h2⟩ := ordered_chart h j i
    rw [h2]
    congr 1
    exact (eval_chartImage c z.1 j i).symm
  ext x
  constructor
  · rintro ⟨s, hs, hx⟩
    refine ⟨⟨x, ⟨s, hx⟩⟩, ?_, rfl⟩
    rwa [Set.mem_preimage, ← key s ⟨x, ⟨s, hx⟩⟩ hx]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, hs⟩ := z.2
    exact ⟨s, by rwa [Set.mem_preimage, key s z hs], hs⟩

/-- The set of all ordered images is irreducible. -/
theorem isIrreducible_range_ordered [Infinite F] :
    @IsIrreducible _ (imageAtlas F n ι).topology
      (Set.range (Scene.ordered (F := F) (n := n) (ι := ι))) := by
  let := (imageAtlas F n ι).topology
  let := (sourceAtlas F n ι).topology
  obtain ⟨_, s, -⟩ := validSet_nonempty (F := F) (n := n) (ι := ι)
  refine ⟨⟨_, s, rfl⟩, ?_⟩
  rintro U V hU hV ⟨_, ⟨s, rfl⟩, hs⟩ ⟨_, ⟨t, rfl⟩, ht⟩
  obtain ⟨_, -, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩ := isIrreducible_source.isPreirreducible _ _
    (isOpen_ordered_preimage hU) (isOpen_ordered_preimage hV)
    ⟨_, trivial, s, hs, rfl⟩ ⟨_, trivial, t, ht, rfl⟩
  obtain rfl := Scene.toSource_injective hab
  exact ⟨_, ⟨b, rfl⟩, ha, hb⟩

/-! ### The graph of the observation map -/

variable (F n ι) in
/-- The graph of the observation map. -/
def observationGraph : Set (Source F n ι × OrderedData F n ι) :=
  Set.range fun s : Scene F n ι => (s.toSource, s.ordered)

/-- The equations of the graph in a chart, one for each image coordinate. -/
def graphEq (F : Type*) [Field F] (c : SourcePivot n ι) (q : ι → Fin n → Fin 3)
    (k : ImageVar n ι) : MvPolynomial (SourceVar n ι ⊕ ImageVar n ι) F :=
  X (.inr k) * chartImage c (X ∘ Sum.inl) k.1 k.2.1 (q k.1 k.2.1) -
    chartImage c (X ∘ Sum.inl) k.1 k.2.1 ((q k.1 k.2.1).succAbove k.2.2)

/-- The polynomial that is nonzero on a piece of the graph. A piece is given by a maximal minor
`t j` of each camera and a coordinate `e j i i'` separating the images of two lines. -/
def graphUnit (F : Type*) [Field F] (c : SourcePivot n ι) (q : ι → Fin n → Fin 3)
    (t : ι → Fin 3 → Fin 4) (e : ι → Fin n → Fin n → Fin 3) :
    MvPolynomial (SourceVar n ι ⊕ ImageVar n ι) F :=
  ∏ j, (((chartMat c (X ∘ Sum.inl) j).submatrix id (t j)).det *
    ((∏ i, chartImage c (X ∘ Sum.inl) j i (q j i)) * ∏ i, ∏ i', if i = i' then 1 else
      (chartImage c (X ∘ Sum.inl) j i ⨯₃ chartImage c (X ∘ Sum.inl) j i') (e j i i')))

/-- In each pair of charts the graph is the union of finitely many sets, each defined by finitely
many polynomial equations and one polynomial inequation. -/
theorem mem_observationGraph_iff (c : SourcePivot n ι) (q : ι → Fin n → Fin 3)
    (x : SourceVar n ι → F) (y : ImageVar n ι → F) :
    ((sourceAtlas F n ι).chart c x, (imageAtlas F n ι).chart q y) ∈ observationGraph F n ι ↔
      ∃ t e, (∀ k, eval (Sum.elim x y) (graphEq F c q k) = 0) ∧
        eval (Sum.elim x y) (graphUnit F c q t e) ≠ 0 := by
  have hX : (eval (Sum.elim x y) : MvPolynomial (SourceVar n ι ⊕ ImageVar n ι) F → F) ∘
      (X ∘ Sum.inl) = x := funext fun k => by simp
  have hI (j i k) : eval (Sum.elim x y) (chartImage c (X ∘ Sum.inl) j i k) =
      chartImage c x j i k := by
    have := congrFun (map_chartImage (eval (Sum.elim x y)) c (X ∘ Sum.inl) j i) k
    rwa [hX] at this
  have hE (k) : eval (Sum.elim x y) (graphEq F c q k) = 0 ↔
      y k * chartImage c x k.1 k.2.1 (q k.1 k.2.1) =
        chartImage c x k.1 k.2.1 ((q k.1 k.2.1).succAbove k.2.2) := by
    rw [graphEq, map_sub, map_mul, hI, hI, eval_X, sub_eq_zero]; rfl
  have hC (j i i' k) : eval (Sum.elim x y)
      ((chartImage c (X ∘ Sum.inl) j i ⨯₃ chartImage c (X ∘ Sum.inl) j i') k) =
        (chartImage c x j i ⨯₃ chartImage c x j i') k := by
    have := congrFun (map_cross (eval (Sum.elim x y)) (chartImage c (X ∘ Sum.inl) j i)
      (chartImage c (X ∘ Sum.inl) j i')) k
    rwa [map_chartImage, map_chartImage, hX] at this
  have hU (t e) : eval (Sum.elim x y) (graphUnit F c q t e) ≠ 0 ↔
      ∀ j, ((chartMat c x j).submatrix id (t j)).det ≠ 0 ∧ (∀ i, chartImage c x j i (q j i) ≠ 0) ∧
        ∀ i i', i ≠ i' → (chartImage c x j i ⨯₃ chartImage c x j i') (e j i i') ≠ 0 := by
    simp only [graphUnit, map_prod, map_mul, map_chartDet, hX, hI, Finset.prod_ne_zero_iff,
      mul_ne_zero_iff, Finset.mem_univ, true_implies]
    refine forall_congr' fun j => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun i => forall_congr' fun i' => ?_
    split_ifs with h
    · simp [h]
    · simp only [hC, h, ne_eq, not_false_eq_true, true_implies]
  constructor
  · rintro ⟨s, hs⟩
    have hs1 : s.toSource = _ := congrArg Prod.fst hs
    have hv := (chart_mem_validSet_iff c x).1 ⟨s, hs1⟩
    have ho := (ordered_eq_chart_iff hs1 q y).1 (congrArg Prod.snd hs)
    choose t ht using fun j => (rank_eq_three_iff _).1 (hv j).1
    have he (j i i') : ∃ k, i ≠ i' → (chartImage c x j i ⨯₃ chartImage c x j i') k ≠ 0 := by
      by_cases h : i = i'
      · exact ⟨0, fun h' => absurd h h'⟩
      · obtain ⟨k, hk⟩ := Function.ne_iff.1 ((hv j).2.2 i i' h)
        exact ⟨k, fun _ => hk⟩
    choose e he using he
    exact ⟨t, e, fun k => (hE k).2 ((ho k.1 k.2.1).2 k.2.2),
      (hU t e).2 fun j => ⟨ht j, fun i => (ho j i).1, he j⟩⟩
  · rintro ⟨t, e, h, hu⟩
    rw [hU] at hu
    obtain ⟨s, hs⟩ := (chart_mem_validSet_iff c x).2 fun j =>
      ⟨(rank_eq_three_iff _).2 ⟨t j, (hu j).1⟩, fun i h0 => (hu j).2.1 i (by rw [h0]; rfl),
        fun i i' hi h0 => (hu j).2.2 i i' hi (by rw [h0]; rfl)⟩
    exact ⟨s, Prod.ext hs ((ordered_eq_chart_iff hs q y).2 fun j i =>
      ⟨(hu j).2.1 i, fun k => (hE (j, i, k)).1 (h _)⟩)⟩

/-- The finitely many pairs of charts cover the graph. -/
theorem exists_chart_observationGraph (s : Scene F n ι) :
    ∃ c q x y, (sourceAtlas F n ι).chart c x = s.toSource ∧
      (imageAtlas F n ι).chart q y = s.ordered := by
  obtain ⟨c, x, hx⟩ := (sourceAtlas F n ι).cover s.toSource
  obtain ⟨q, y, hy⟩ := (imageAtlas F n ι).cover s.ordered
  exact ⟨c, q, x, y, hx, hy⟩

/-- In a chart, the ordered images are the union of finitely many coordinate projections of sets
defined by polynomial equations and one inequation. -/
theorem chart_preimage_range_ordered (q : ι → Fin n → Fin 3) :
    (imageAtlas F n ι).chart q ⁻¹' Set.range (Scene.ordered (F := F)) =
      ⋃ (c : SourcePivot n ι) (t : ι → Fin 3 → Fin 4) (e : ι → Fin n → Fin n → Fin 3),
        {y | ∃ x, (∀ k, eval (Sum.elim x y) (graphEq F c q k) = 0) ∧
          eval (Sum.elim x y) (graphUnit F c q t e) ≠ 0} := by
  ext y
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨c, x, hx⟩ := (sourceAtlas F n ι).cover s.toSource
    obtain ⟨t, e, h⟩ := (mem_observationGraph_iff c q x y).1 ⟨s, Prod.ext hx.symm hs⟩
    exact ⟨c, t, e, x, h⟩
  · rintro ⟨c, t, e, x, h⟩
    obtain ⟨s, hs⟩ := (mem_observationGraph_iff c q x y).2 ⟨t, e, h⟩
    exact ⟨s, congrArg Prod.snd hs⟩

end Atlas

end Source

end Unlabeled
