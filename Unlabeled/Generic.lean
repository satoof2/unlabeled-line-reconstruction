module

public import Unlabeled.Charts
public import Unlabeled.Constructible
public import Mathlib.Topology.KrullDimension
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Generic subsets, closures and source dimension (§2)

Applies the affine charts of `Unlabeled.Charts` and the constructibility theorems of
`Unlabeled.Constructible` to the ordered observation map `f_{n,m}` and the fixed-world one-view
map, and computes the topological Krull dimension of the source.

* `GenericOn t U V` says that `U` contains a nonempty relatively open subset of `V` for the
  topology `t`. On an irreducible set `V` such a subset is dense in `V`
  (`GenericOn.exists_dense_open`), finite intersections remain generic (`GenericOn.iInter`), and
  generic conditions pull back along dominant continuous maps (`GenericOn.preimage_of_dominant`).
* `Atlas.isOpenEmbedding_chart`, `Atlas.zClosure_preimage_chart`, `Atlas.isIrred_preimage_chart`,
  `Atlas.genericOn_of_chart_genericIn` and `Atlas.genericOn_closure_of_isPolyConstructible_chart`
  connect the glued Zariski topology of an atlas with `Unlabeled.Zariski` on each affine chart.
* `Atlas.IsRegularMap` proves that over an algebraically closed field the image of a nonempty open
  subset of an irreducible open source under a regular map between finite atlases is constructible
  in every target chart and contains a dense open subset of its closure.
* `orderedImage`, `orderedImageOn`, `orderedVariety` (`V_{n,m}`): over an infinite field
  `V_{n,m}` is closed and irreducible and unchanged by restricting to a nonempty open subset of the
  source. Over an algebraically closed field the image of any nonempty open subset of the source
  contains a dense open subset of `V_{n,m}` (`genericOn_orderedImageOn`). No dominance onto the
  ambient target is assumed.
* `viewAtlas`, `validCameras`, `worldViewImage`, `worldViewImageOn`, `worldVariety` (`D_L`): the
  corresponding results for a fixed world `w` admitting a valid camera (over an infinite field this
  holds iff `w` is injective, `validCameras_nonempty_iff`).
* `topologicalKrullDim_zariski`, `Atlas.topologicalKrullDim_eq`, `Atlas.topologicalKrullDim_open_eq`,
  `topologicalKrullDim_source` and `topologicalKrullDim_validSet` show that the source and its
  valid open subset have Krull dimension `4n + 11m` over any infinite field.
-/

@[expose] public noncomputable section

open Module MvPolynomial Topology TopologicalSpace
open scoped LinearAlgebra.Projectivization Matrix

namespace Unlabeled

variable {F : Type*} [Field F]

/-! ### Generic subsets in topological spaces -/

section GenericOn

variable {X Y : Type*} {t : TopologicalSpace X} {tY : TopologicalSpace Y}
variable {U U' V W S : Set X}

/-- `U` holds generically on `V` for the topology `t`: `U` contains a nonempty relatively open
subset of `V`. When `V` is irreducible, any nonempty relatively open subset is dense in `V`. -/
def GenericOn (t : TopologicalSpace X) (U V : Set X) : Prop :=
  ∃ O, IsOpen[t] O ∧ (V ∩ O).Nonempty ∧ V ∩ O ⊆ U

namespace GenericOn

theorem mono (h : GenericOn t U V) (hU : V ∩ U ⊆ U') : GenericOn t U' V :=
  let ⟨O, hO, hne, hOU⟩ := h
  ⟨O, hO, hne, fun _ hx => hU ⟨hx.1, hOU hx⟩⟩

theorem inter_left (h : GenericOn t U V) : GenericOn t (V ∩ U) V := h.mono subset_rfl

theorem nonempty (h : GenericOn t U V) : (V ∩ U).Nonempty :=
  let ⟨_, _, ⟨x, hxV, hxO⟩, hOU⟩ := h
  ⟨x, hxV, hOU ⟨hxV, hxO⟩⟩

theorem self (hV : V.Nonempty) : GenericOn t V V :=
  ⟨Set.univ, @isOpen_univ X t, by simpa using hV, Set.inter_subset_left⟩

theorem of_isOpen {O : Set X} (hO : IsOpen[t] O) (hne : (V ∩ O).Nonempty) : GenericOn t O V :=
  ⟨O, hO, hne, Set.inter_subset_right⟩

theorem of_isClosed_not_subset {Z : Set X} (hZ : IsClosed[t] Z) (hnot : ¬ V ⊆ Z) :
    GenericOn t Zᶜ V := by
  let := t
  obtain ⟨x, hxV, hxZ⟩ := Set.not_subset.1 hnot
  exact ⟨Zᶜ, hZ.isOpen_compl, ⟨x, hxV, hxZ⟩, Set.inter_subset_right⟩

theorem inter (hV : @IsIrreducible X t V) (h : GenericOn t U V) (h' : GenericOn t U' V) :
    GenericOn t (U ∩ U') V := by
  let := t
  obtain ⟨O, hO, hne, hOU⟩ := h
  obtain ⟨O', hO', hne', hOU'⟩ := h'
  refine ⟨O ∩ O', hO.inter hO', ?_, fun x hx => ⟨hOU ⟨hx.1, hx.2.1⟩, hOU' ⟨hx.1, hx.2.2⟩⟩⟩
  simpa [Set.inter_assoc] using hV.isPreirreducible O O' hO hO' hne hne'

/-- Finitely many generic conditions on an irreducible set hold simultaneously generically. -/
theorem biInter {κ : Type*} (s : Finset κ) (hV : @IsIrreducible X t V) {U : κ → Set X}
    (h : ∀ i ∈ s, GenericOn t (U i) V) : GenericOn t (⋂ i ∈ s, U i) V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (self hV.nonempty).mono (Set.subset_univ _)
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self a s)).inter hV
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Finitely many generic conditions on an irreducible set hold simultaneously generically. -/
theorem iInter {κ : Type*} [Finite κ] (hV : @IsIrreducible X t V) {U : κ → Set X}
    (h : ∀ i, GenericOn t (U i) V) : GenericOn t (⋂ i, U i) V := by
  have := Fintype.ofFinite κ
  simpa using biInter Finset.univ hV fun i _ => h i

theorem trans (hV : @IsIrreducible X t V) (hUV : U ⊆ V) (hW : GenericOn t W U)
    (hU : GenericOn t U V) : GenericOn t W V := by
  obtain ⟨O, hO, ⟨x, hxU, hxO⟩, hOW⟩ := hW
  have hO' : GenericOn t O V := of_isOpen hO ⟨x, hUV hxU, hxO⟩
  exact (hU.inter hV hO').mono fun y hy => hOW ⟨hy.2.1, hy.2.2⟩

/-- Generic in the closure implies generic in the set itself. -/
theorem of_closure (h : GenericOn t U (@closure X t S)) : GenericOn t U S := by
  let := t
  obtain ⟨O, hO, ⟨x, hx, hxO⟩, hOU⟩ := h
  obtain ⟨y, hyO, hyS⟩ := mem_closure_iff.1 hx O hO hxO
  exact ⟨O, hO, ⟨y, hyS, hyO⟩, fun z hz => hOU ⟨subset_closure hz.1, hz.2⟩⟩

/-- On an irreducible set, a nonempty relatively open subset is dense in it. -/
theorem closure_inter_eq (hV : @IsIrreducible X t V) (h : GenericOn t U V) :
    @closure X t (V ∩ U) = @closure X t V := by
  let := t
  obtain ⟨O, hO, hne, hOU⟩ := h
  refine subset_antisymm (closure_mono Set.inter_subset_left)
    (closure_minimal (fun x hx => ?_) isClosed_closure)
  refine mem_closure_iff.2 fun W hW hxW => ?_
  obtain ⟨y, hyV, hyW, hyO⟩ := hV.isPreirreducible W O hW hO ⟨x, hx, hxW⟩ hne
  exact ⟨y, hyW, hyV, hOU ⟨hyV, hyO⟩⟩

/-- Unpacks `GenericOn` into a nonempty relatively open subset that is dense in the irreducible
set `V`. -/
theorem exists_dense_open (hV : @IsIrreducible X t V) (h : GenericOn t U V) :
    ∃ O, IsOpen[t] O ∧ (V ∩ O).Nonempty ∧ V ⊆ @closure X t (V ∩ O) ∧ V ∩ O ⊆ U := by
  let := t
  obtain ⟨O, hO, hne, hOU⟩ := h
  have hcl : closure (V ∩ O) = closure V := (of_isOpen hO hne).closure_inter_eq hV
  exact ⟨O, hO, hne, hcl ▸ subset_closure, hOU⟩

/-- Unpacks `GenericOn` on a closed irreducible set `V` into a nonempty open subset whose
intersection with `V` has closure `V`. -/
theorem exists_dense_open_of_isClosed (hV : @IsIrreducible X t V) (hVc : IsClosed[t] V)
    (h : GenericOn t U V) :
    ∃ O, IsOpen[t] O ∧ (V ∩ O).Nonempty ∧ @closure X t (V ∩ O) = V ∧ V ∩ O ⊆ U := by
  let := t
  obtain ⟨O, hO, hne, hOU⟩ := h
  exact ⟨O, hO, hne, ((of_isOpen hO hne).closure_inter_eq hV).trans hVc.closure_eq, hOU⟩

/-- Pullback of a generic condition along a dominant continuous map `f : S → V`. -/
theorem preimage_of_dominant {f : X → Y} (hf : @Continuous X Y t tY f) {V W : Set Y}
    (hsub : f '' S ⊆ V) (hdom : V ⊆ @closure Y tY (f '' S)) (hW : GenericOn tY W V) :
    GenericOn t (f ⁻¹' W) S := by
  let := t
  let := tY
  obtain ⟨O, hO, ⟨y, hyV, hyO⟩, hOW⟩ := hW
  obtain ⟨_, hy'O, x, hxS, rfl⟩ := mem_closure_iff.1 (hdom hyV) O hO hyO
  exact ⟨f ⁻¹' O, hO.preimage hf, ⟨x, hxS, hy'O⟩,
    fun z hz => hOW ⟨hsub ⟨z, hz.1, rfl⟩, hz.2⟩⟩

/-- Pullback of a generic condition on the closure of the image of a continuous map. -/
theorem preimage_of_closure {f : X → Y} (hf : @Continuous X Y t tY f) {W : Set Y}
    (hW : GenericOn tY W (@closure Y tY (f '' S))) : GenericOn t (f ⁻¹' W) S :=
  hW.preimage_of_dominant hf (@subset_closure Y tY _) subset_rfl

end GenericOn

/-- Restricting a continuous map to a dense subset of its domain does not change the closure of
the image. -/
theorem closure_image_of_dense {f : X → Y} (hf : @Continuous X Y t tY f)
    (hUS : U ⊆ S) (hdense : S ⊆ @closure X t U) :
    @closure Y tY (f '' U) = @closure Y tY (f '' S) := by
  let := t
  let := tY
  refine subset_antisymm (closure_mono (Set.image_mono hUS))
    (closure_minimal ((Set.image_mono hdense).trans (image_closure_subset_closure_image hf))
      isClosed_closure)

end GenericOn

/-! ### Comparison of `zariski` with `Unlabeled.Zariski` and atlas bridges -/

section AtlasBridge

variable {X Y A B σ τ : Type*}

/-- The Zariski topology of `Unlabeled.Charts` coincides with that of `Unlabeled.Constructible`. -/
theorem zariski_eq_zariskiTopology : zariski F σ = Zariski.zariskiTopology σ F := rfl

theorem genericOn_zariski_iff {U V : Set (σ → F)} :
    GenericOn (zariski F σ) U V ↔ Zariski.GenericIn U V :=
  Zariski.genericIn_iff.symm

namespace Atlas

theorem continuous_chart (𝒜 : Atlas F X A σ) (a : A) :
    @Continuous (σ → F) X (zariski F σ) 𝒜.topology (𝒜.chart a) := by
  let := zariski F σ
  let := 𝒜.topology
  exact continuous_def.2 fun _ hU => 𝒜.isOpen_iff.1 hU a

theorem isOpenEmbedding_chart (𝒜 : Atlas F X A σ) (a : A) :
    @IsOpenEmbedding (σ → F) X (zariski F σ) 𝒜.topology (𝒜.chart a) := by
  let := zariski F σ
  let := 𝒜.topology
  exact .of_continuous_injective_isOpenMap (𝒜.continuous_chart a) (𝒜.injective a)
    fun _ hV => 𝒜.isOpen_chart_image a hV

theorem isClosed_iff (𝒜 : Atlas F X A σ) {Z : Set X} :
    IsClosed[𝒜.topology] Z ↔ ∀ a, IsClosed[zariski F σ] (𝒜.chart a ⁻¹' Z) := by
  let := 𝒜.topology
  let := zariski F σ
  simpa [isOpen_compl_iff] using 𝒜.isOpen_iff (U := Zᶜ)

/-- Closure in the glued Zariski topology commutes with restriction to an affine chart. -/
theorem closure_preimage_chart (𝒜 : Atlas F X A σ) (a : A) (S : Set X) :
    @closure _ (zariski F σ) (𝒜.chart a ⁻¹' S) = 𝒜.chart a ⁻¹' (@closure _ 𝒜.topology S) := by
  let := zariski F σ
  let := 𝒜.topology
  exact ((𝒜.isOpenEmbedding_chart a).isOpenMap.preimage_closure_eq_closure_preimage
    (𝒜.continuous_chart a) S).symm

theorem zClosure_preimage_chart (𝒜 : Atlas F X A σ) (a : A) (S : Set X) :
    Zariski.zClosure (𝒜.chart a ⁻¹' S) = 𝒜.chart a ⁻¹' (@closure _ 𝒜.topology S) := by
  rw [Zariski.zClosure_eq_closure, ← zariski_eq_zariskiTopology, 𝒜.closure_preimage_chart]

theorem isIrred_preimage_chart (𝒜 : Atlas F X A σ) (a : A) {S : Set X}
    (hS : @IsIrreducible X 𝒜.topology S) (hne : (𝒜.chart a ⁻¹' S).Nonempty) :
    Zariski.IsIrred (𝒜.chart a ⁻¹' S) := by
  let := zariski F σ
  let := 𝒜.topology
  rw [Zariski.isIrred_iff]
  exact ⟨hne, hS.isPreirreducible.preimage (𝒜.isOpenEmbedding_chart a)⟩

theorem isPolyConstructible_preimage_of_isClosed [Finite σ] (𝒜 : Atlas F X A σ) (a : A)
    {Z : Set X} (hZ : IsClosed[𝒜.topology] Z) :
    Zariski.IsPolyConstructible (𝒜.chart a ⁻¹' Z) := by
  have hc : IsClosed[Zariski.zariskiTopology σ F] (𝒜.chart a ⁻¹' Z) := 𝒜.isClosed_iff.1 hZ a
  rw [← Zariski.isClosed_iff.1 hc]
  exact Zariski.IsPolyConstructible.of_zClosure _

theorem isPolyConstructible_preimage_of_isOpen [Finite σ] (𝒜 : Atlas F X A σ) (a : A)
    {U : Set X} (hU : IsOpen[𝒜.topology] U) :
    Zariski.IsPolyConstructible (𝒜.chart a ⁻¹' U) := by
  have hc : IsClosed[𝒜.topology] Uᶜ := (@isClosed_compl_iff X 𝒜.topology U).2 hU
  simpa [Set.preimage_compl] using (𝒜.isPolyConstructible_preimage_of_isClosed a hc).compl

/-- A generic property in a single chart meeting `S` upgrades to a generic property on `S`. -/
theorem genericOn_of_chart_genericIn (𝒜 : Atlas F X A σ) (a : A) {U S : Set X}
    (h : Zariski.GenericIn (𝒜.chart a ⁻¹' U) (𝒜.chart a ⁻¹' S)) :
    GenericOn 𝒜.topology U S := by
  obtain ⟨O, hO, ⟨x, hxS, hxO⟩, hOU⟩ := Zariski.genericIn_iff.1 h
  refine ⟨𝒜.chart a '' O, 𝒜.isOpen_chart_image a hO, ⟨𝒜.chart a x, hxS, x, hxO, rfl⟩, ?_⟩
  rintro _ ⟨hyS, y, hyO, rfl⟩
  exact hOU ⟨hyS, hyO⟩

/-- Restricting a generic property on an irreducible set `S` to any chart meeting `S` yields a
generic property in that chart. -/
theorem genericIn_preimage_chart (𝒜 : Atlas F X A σ) (a : A) {U S : Set X}
    (hS : @IsIrreducible X 𝒜.topology S) (hne : (𝒜.chart a ⁻¹' S).Nonempty)
    (h : GenericOn 𝒜.topology U S) :
    Zariski.GenericIn (𝒜.chart a ⁻¹' U) (𝒜.chart a ⁻¹' S) := by
  let := 𝒜.topology
  obtain ⟨O, hO, hSO, hOU⟩ := h
  obtain ⟨x, hxS⟩ := hne
  have hmeet : (S ∩ (O ∩ Set.range (𝒜.chart a))).Nonempty := by
    simpa [Set.inter_assoc] using hS.isPreirreducible O (Set.range (𝒜.chart a)) hO
      (𝒜.isOpen_range_chart a) hSO ⟨𝒜.chart a x, hxS, x, rfl⟩
  obtain ⟨_, hyS, hyO, y, rfl⟩ := hmeet
  refine Zariski.genericIn_iff.2 ⟨𝒜.chart a ⁻¹' O, 𝒜.isOpen_iff.1 hO a, ⟨y, hyS, hyO⟩, ?_⟩
  rintro z ⟨hzS, hzO⟩
  exact hOU ⟨hzS, hzO⟩

/-- An irreducible set that is constructible in some chart it meets contains a dense open subset
of its closure. -/
theorem genericOn_closure_of_isPolyConstructible_chart (𝒜 : Atlas F X A σ) (a : A) {S : Set X}
    (hS : @IsIrreducible X 𝒜.topology S) (hne : (𝒜.chart a ⁻¹' S).Nonempty)
    (hcon : Zariski.IsPolyConstructible (𝒜.chart a ⁻¹' S)) :
    GenericOn 𝒜.topology S (@closure X 𝒜.topology S) := by
  have hirr := 𝒜.isIrred_preimage_chart a hS hne
  have hgen := hcon.genericIn_zClosure hirr
  rw [𝒜.zClosure_preimage_chart a S] at hgen
  exact 𝒜.genericOn_of_chart_genericIn a hgen

/-- An irreducible set that is constructible in every chart contains a dense open subset of its
closure. -/
theorem genericOn_closure_of_isPolyConstructible (𝒜 : Atlas F X A σ) {S : Set X}
    (hS : @IsIrreducible X 𝒜.topology S)
    (hcon : ∀ a, Zariski.IsPolyConstructible (𝒜.chart a ⁻¹' S)) :
    GenericOn 𝒜.topology S (@closure X 𝒜.topology S) := by
  let := 𝒜.topology
  obtain ⟨p, hp⟩ := hS.nonempty
  obtain ⟨a, x, rfl⟩ := 𝒜.cover p
  exact 𝒜.genericOn_closure_of_isPolyConstructible_chart a hS ⟨x, hp⟩ (hcon a)

/-! #### Regular maps between atlases -/

/-- A map from `D ⊆ X` to `Y` is regular between atlases if its restriction to each chart of the
source atlas is regular in the sense of `Atlas.IsRegular`. -/
def IsRegularMap (𝒜 : Atlas F X A σ) (ℬ : Atlas F Y B τ) {D : Set X} (f : D → Y) : Prop :=
  ∀ a, ℬ.IsRegular (fun z : {x | 𝒜.chart a x ∈ D} => f ⟨𝒜.chart a z.1, z.2⟩)

namespace IsRegularMap

theorem isOpen_preimage {𝒜 : Atlas F X A σ} {ℬ : Atlas F Y B τ} {D : Set X} {f : D → Y}
    (hf : 𝒜.IsRegularMap ℬ f) (hD : IsOpen[𝒜.topology] D) {U : Set Y}
    (hU : IsOpen[ℬ.topology] U) : IsOpen[𝒜.topology] (Subtype.val '' (f ⁻¹' U)) := by
  refine 𝒜.isOpen_iff.2 fun a => ?_
  have hDa : IsOpen[zariski F σ] (𝒜.chart a ⁻¹' D) := 𝒜.isOpen_iff.1 hD a
  convert (hf a).isOpen_preimage hDa hU using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨w, hD', hU', hx⟩
    subst hx
    exact ⟨x, hD', hU', rfl⟩
  · rintro ⟨y, hD', hU', rfl⟩
    exact ⟨_, hD', hU', rfl⟩

theorem continuous {𝒜 : Atlas F X A σ} {ℬ : Atlas F Y B τ} {D : Set X} {f : D → Y}
    (hf : 𝒜.IsRegularMap ℬ f) (hD : IsOpen[𝒜.topology] D) :
    @Continuous D Y (@instTopologicalSpaceSubtype X (· ∈ D) 𝒜.topology) ℬ.topology f := by
  let := 𝒜.topology
  let := ℬ.topology
  refine continuous_def.2 fun U hU => ?_
  rw [isOpen_induced_iff]
  refine ⟨Subtype.val '' (f ⁻¹' U), hf.isOpen_preimage hD hU, ?_⟩
  ext z
  simp

/-- Over an algebraically closed field, the image of an open subset of the domain under a regular
map between finite atlases is constructible in every chart of the target. -/
theorem isPolyConstructible_chart_image [IsAlgClosed F] [Finite A] [Finite σ] [Finite τ]
    {𝒜 : Atlas F X A σ} {ℬ : Atlas F Y B τ} {D U : Set X} {f : D → Y}
    (hf : 𝒜.IsRegularMap ℬ f) (hD : IsOpen[𝒜.topology] D) (hU : IsOpen[𝒜.topology] U) (b : B) :
    Zariski.IsPolyConstructible (ℬ.chart b ⁻¹' (f '' {z : D | z.1 ∈ U})) := by
  classical
  have hcover : ℬ.chart b ⁻¹' (f '' {z : D | z.1 ∈ U}) =
      ⋃ a : A, ℬ.chart b ⁻¹' (f '' {z : D | z.1 ∈ U ∩ Set.range (𝒜.chart a)}) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨z, hzU, hfz⟩
      obtain ⟨a, x, hx⟩ := 𝒜.cover z.1
      exact ⟨a, z, ⟨hzU, x, hx⟩, hfz⟩
    · rintro ⟨a, z, ⟨hzU, -⟩, hfz⟩
      exact ⟨z, hzU, hfz⟩
  rw [hcover]
  refine Zariski.IsPolyConstructible.iUnion fun a => ?_
  let S : Set (σ → F) := 𝒜.chart a ⁻¹' (D ∩ U)
  have hS_con : Zariski.IsPolyConstructible S :=
    𝒜.isPolyConstructible_preimage_of_isOpen a (@IsOpen.inter X 𝒜.topology _ _ hD hU)
  let T : Set {x : σ → F | 𝒜.chart a x ∈ D} := {z | z.1 ∈ S}
  choose ba den num hden hmap using hf a
  have hNoeth : @TopologicalSpace.NoetherianSpace (σ → F) (zariski F σ) := by
    let := zariski F σ
    exact (Topology.IsInducing.mk (f := pointToPoint (k := F) (σ := σ)) rfl).noetherianSpace
  have hcomp : @IsCompact (σ → F) (zariski F σ) S :=
    @TopologicalSpace.NoetherianSpace.isCompact (σ → F) (zariski F σ) hNoeth S
  have hsub : S ⊆ ⋃ z : T, {x : σ → F | eval x (den z.1) ≠ 0} := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨⟨x, hx.1⟩, hx⟩, hden ⟨x, hx.1⟩⟩
  let := zariski F σ
  obtain ⟨fin, hfin⟩ := hcomp.elim_finite_subcover
    (fun z : T => {x : σ → F | eval x (den z.1) ≠ 0})
    (fun z => isOpen_ne_zero (den z.1)) hsub
  have heq : ℬ.chart b ⁻¹' (f '' {z : D | z.1 ∈ U ∩ Set.range (𝒜.chart a)}) =
      ⋃ z ∈ fin, ℬ.chart b ⁻¹' (ℬ.chart (ba z.1) ''
        (Zariski.ratMap (num z.1) (fun _ => den z.1) ''
          (S ∩ {x | eval x (den z.1) ≠ 0}))) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨w, ⟨hwU, x, hx⟩, hfw⟩
      have hxS : x ∈ S := ⟨hx.symm ▸ w.2, hx.symm ▸ hwU⟩
      obtain ⟨z, hzfin, hxz⟩ := Set.mem_iUnion₂.1 (hfin hxS)
      refine ⟨z, hzfin, Zariski.ratMap (num z.1) (fun _ => den z.1) x, ⟨x, ⟨hxS, hxz⟩, rfl⟩, ?_⟩
      have hm := hmap z.1 ⟨x, hxS.1⟩ hxz
      dsimp only at hm
      have hw' : (⟨𝒜.chart a x, hxS.1⟩ : D) = w := Subtype.ext hx
      rw [hw', hfw] at hm
      exact hm
    · rintro ⟨z, -, w, ⟨x, ⟨hxS, hxz⟩, rfl⟩, hbw⟩
      have hm := hmap z.1 ⟨x, hxS.1⟩ hxz
      exact ⟨⟨𝒜.chart a x, hxS.1⟩, ⟨hxS.2, x, rfl⟩, hm.symm.trans hbw⟩
  rw [heq]
  refine Zariski.IsPolyConstructible.biUnion fin fun z _ => ?_
  have hP : Zariski.IsPolyConstructible (S ∩ {x | eval x (den z.1) ≠ 0}) :=
    hS_con.inter (Zariski.IsPolyConstructible.setOf_ne_zero _)
  have hW : Zariski.IsPolyConstructible
      (Zariski.ratMap (num z.1) (fun _ => den z.1) '' (S ∩ {x | eval x (den z.1) ≠ 0})) :=
    hP.image_ratMap fun x hx _ => hx.2
  obtain ⟨den', num', hov1, hov2⟩ := ℬ.overlap (ba z.1) b
  have htrans : ℬ.chart b ⁻¹' (ℬ.chart (ba z.1) ''
      (Zariski.ratMap (num z.1) (fun _ => den z.1) '' (S ∩ {x | eval x (den z.1) ≠ 0}))) =
      Zariski.ratMap num' (fun _ => den') ''
        ((Zariski.ratMap (num z.1) (fun _ => den z.1) '' (S ∩ {x | eval x (den z.1) ≠ 0})) ∩
          {w | eval w den' ≠ 0}) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, hwy⟩
      have hwd : eval w den' ≠ 0 := (hov1 w).1 ⟨y, hwy.symm⟩
      exact ⟨w, ⟨hw, hwd⟩, ℬ.injective b ((hov2 w hwd).trans hwy)⟩
    · rintro ⟨w, ⟨hw, hwd⟩, rfl⟩
      exact ⟨w, hw, (hov2 w hwd).symm⟩
  rw [htrans]
  exact (hW.inter (Zariski.IsPolyConstructible.setOf_ne_zero den')).image_ratMap fun _ hw _ => hw.2

/-- Over an algebraically closed field, the image of a nonempty open subset of an irreducible open
source under a regular map between finite atlases contains a dense open subset of the closure of
the full image. No dominance onto the ambient target is assumed. -/
theorem genericOn_closure_image [IsAlgClosed F] [Finite A] [Finite σ] [Finite τ]
    {𝒜 : Atlas F X A σ} {ℬ : Atlas F Y B τ} {D U : Set X} {f : D → Y}
    (hf : 𝒜.IsRegularMap ℬ f) (hD : IsOpen[𝒜.topology] D) (hDirr : @IsIrreducible X 𝒜.topology D)
    (hU : IsOpen[𝒜.topology] U) (hne : (D ∩ U).Nonempty) :
    GenericOn ℬ.topology (f '' {z : D | z.1 ∈ U}) (@closure Y ℬ.topology (Set.range f)) := by
  let := 𝒜.topology
  let := ℬ.topology
  have hcont := hf.continuous hD
  have hDU_irr : IsIrreducible {z : D | z.1 ∈ U} := by
    refine ⟨let ⟨x, hxD, hxU⟩ := hne; ⟨⟨x, hxD⟩, hxU⟩, ?_⟩
    have hDpre : IsPreirreducible (Set.univ : Set D) := by
      have : (Subtype.val ⁻¹' D : Set D) = Set.univ := Set.ext fun z => by simp
      rw [← this]
      exact hDirr.isPreirreducible.preimage (IsOpen.isOpenEmbedding_subtypeVal hD)
    exact hDpre.open_subset (hU.preimage continuous_subtype_val) (Set.subset_univ _)
  have himg_irr : IsIrreducible (f '' {z : D | z.1 ∈ U}) := hDU_irr.image f hcont.continuousOn
  have hDU_dense : (Set.univ : Set D) ⊆ closure {z : D | z.1 ∈ U} := by
    intro z _
    refine mem_closure_iff.2 fun W hW hzW => ?_
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hW
    obtain ⟨x, hxD, hxV, hxU⟩ := hDirr.isPreirreducible V U hV hU ⟨z.1, z.2, hzW⟩ hne
    exact ⟨⟨x, hxD⟩, hxV, hxU⟩
  have hcl : closure (f '' {z : D | z.1 ∈ U}) = closure (Set.range f) := by
    rw [← Set.image_univ]
    exact closure_image_of_dense hcont (Set.subset_univ _) hDU_dense
  rw [← hcl]
  exact ℬ.genericOn_closure_of_isPolyConstructible himg_irr
    (hf.isPolyConstructible_chart_image hD hU)

end IsRegularMap

end Atlas

end AtlasBridge

/-! ### The ordered image variety `V_{n,m}` -/

section OrderedVariety

variable {n : ℕ} {ι : Type*}

variable (F n ι) in
/-- The set of realizable ordered images `im f_{n,m} ⊆ (Hⁿ)ᵐ`. -/
def orderedImage : Set (OrderedData F n ι) :=
  Set.range (Scene.ordered (F := F) (n := n) (ι := ι))

/-- The ordered images of valid scenes whose underlying source point lies in `U`. -/
def orderedImageOn (U : Set (Source F n ι)) : Set (OrderedData F n ι) :=
  {h | ∃ s : Scene F n ι, s.toSource ∈ U ∧ s.ordered = h}

theorem orderedImageOn_subset (U : Set (Source F n ι)) :
    orderedImageOn U ⊆ orderedImage F n ι := by
  rintro h ⟨s, -, rfl⟩; exact ⟨s, rfl⟩

@[simp]
theorem orderedImageOn_univ :
    orderedImageOn (Set.univ : Set (Source F n ι)) = orderedImage F n ι := by
  ext h; simp [orderedImageOn, orderedImage]

@[simp]
theorem orderedImageOn_validSet :
    orderedImageOn (validSet F n ι) = orderedImage F n ι := by
  ext h
  simp only [orderedImageOn, orderedImage, Set.mem_ofPred_eq, Set.mem_range]
  exact exists_congr fun s => ⟨fun h => h.2, fun h => ⟨⟨s, rfl⟩, h⟩⟩

variable [Fintype ι] [DecidableEq ι]

variable (F n ι) in
/-- The ordered image variety `V_{n,m} = closure (im f_{n,m}) ⊆ (Hⁿ)ᵐ`. -/
def orderedVariety : Set (OrderedData F n ι) :=
  @closure _ (imageAtlas F n ι).topology (orderedImage F n ι)

theorem isClosed_orderedVariety :
    IsClosed[(imageAtlas F n ι).topology] (orderedVariety F n ι) :=
  @isClosed_closure _ (imageAtlas F n ι).topology _

theorem subset_orderedVariety : orderedImage F n ι ⊆ orderedVariety F n ι :=
  @subset_closure _ (imageAtlas F n ι).topology _

theorem orderedImageOn_subset_orderedVariety (U : Set (Source F n ι)) :
    orderedImageOn U ⊆ orderedVariety F n ι :=
  (orderedImageOn_subset U).trans subset_orderedVariety

/-- The ordered image variety `V_{n,m}` is irreducible over any infinite field. -/
theorem isIrreducible_orderedVariety [Infinite F] :
    @IsIrreducible _ (imageAtlas F n ι).topology (orderedVariety F n ι) :=
  @IsIrreducible.closure _ (imageAtlas F n ι).topology _ isIrreducible_range_ordered

/-- Restricting the source to any nonempty open subset still produces an irreducible image. -/
theorem isIrreducible_orderedImageOn [Infinite F] {U : Set (Source F n ι)}
    (hU : IsOpen[(sourceAtlas F n ι).topology] U) (hne : U.Nonempty) :
    @IsIrreducible _ (imageAtlas F n ι).topology (orderedImageOn U) := by
  let := (sourceAtlas F n ι).topology
  let := (imageAtlas F n ι).topology
  obtain ⟨_, -, hxU, s, rfl⟩ := isIrreducible_source.isPreirreducible U (validSet F n ι) hU
    isOpen_validSet ⟨hne.some, trivial, hne.some_mem⟩
    ⟨validSet_nonempty.some, trivial, validSet_nonempty.some_mem⟩
  refine ⟨⟨s.ordered, s, hxU, rfl⟩, ?_⟩
  rintro O₁ O₂ hO₁ hO₂ ⟨_, ⟨s₁, hs₁U, rfl⟩, hs₁O⟩ ⟨_, ⟨s₂, hs₂U, rfl⟩, hs₂O⟩
  have h1 : IsOpen (U ∩ (Scene.toSource '' (Scene.ordered ⁻¹' O₁))) :=
    hU.inter (isOpen_ordered_preimage hO₁)
  have h2 : IsOpen (U ∩ (Scene.toSource '' (Scene.ordered ⁻¹' O₂))) :=
    hU.inter (isOpen_ordered_preimage hO₂)
  obtain ⟨_, -, ⟨htU, t₁, ht₁O, rfl⟩, ⟨-, t₂, ht₂O, ht12⟩⟩ :=
    isIrreducible_source.isPreirreducible _ _ h1 h2
      ⟨s₁.toSource, trivial, hs₁U, s₁, hs₁O, rfl⟩
      ⟨s₂.toSource, trivial, hs₂U, s₂, hs₂O, rfl⟩
  obtain rfl := Scene.toSource_injective ht12
  exact ⟨t₂.ordered, ⟨t₂, htU, rfl⟩, ht₁O, ht₂O⟩

/-- Restricting the source to any nonempty open subset does not change the closure `V_{n,m}`. -/
theorem closure_orderedImageOn [Infinite F] {U : Set (Source F n ι)}
    (hU : IsOpen[(sourceAtlas F n ι).topology] U) (hne : U.Nonempty) :
    @closure _ (imageAtlas F n ι).topology (orderedImageOn U) = orderedVariety F n ι := by
  let := (sourceAtlas F n ι).topology
  let := (imageAtlas F n ι).topology
  refine subset_antisymm (closure_mono (orderedImageOn_subset U))
    (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨s, rfl⟩
  refine mem_closure_iff.2 fun O hO hsO => ?_
  obtain ⟨_, -, hxU, t, htO, rfl⟩ := isIrreducible_source.isPreirreducible U
    (Scene.toSource '' (Scene.ordered ⁻¹' O)) hU (isOpen_ordered_preimage hO)
    ⟨hne.some, trivial, hne.some_mem⟩ ⟨s.toSource, trivial, s, hsO, rfl⟩
  exact ⟨t.ordered, htO, t, hxU, rfl⟩

/-- In every chart of `(Hⁿ)ᵐ`, the ordered image of an open subset of the source is constructible
over an algebraically closed field. -/
theorem isPolyConstructible_chart_orderedImageOn [IsAlgClosed F] {U : Set (Source F n ι)}
    (hU : IsOpen[(sourceAtlas F n ι).topology] U) (q : ι → Fin n → Fin 3) :
    Zariski.IsPolyConstructible ((imageAtlas F n ι).chart q ⁻¹' orderedImageOn U) := by
  classical
  have hpre : (imageAtlas F n ι).chart q ⁻¹' orderedImageOn U =
      ⋃ (c : SourcePivot n ι) (t : ι → Fin 3 → Fin 4) (e : ι → Fin n → Fin n → Fin 3),
        (fun z : SourceVar n ι ⊕ ImageVar n ι → F => z ∘ Sum.inr) ''
          ({z | z ∘ Sum.inl ∈ (sourceAtlas F n ι).chart c ⁻¹' U} ∩
            Zariski.basicSet (Finset.univ.image (graphEq F c q)) (graphUnit F c q t e)) := by
    ext y
    simp only [Set.mem_preimage, orderedImageOn, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image,
      Set.mem_inter_iff, Zariski.basicSet, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · rintro ⟨s, hsU, hso⟩
      obtain ⟨c, x, hx⟩ := (sourceAtlas F n ι).cover s.toSource
      obtain ⟨t, e, hge, hgu⟩ := (mem_observationGraph_iff c q x y).1 ⟨s, Prod.ext hx.symm hso⟩
      refine ⟨c, t, e, Sum.elim x y, ⟨?_, hge, hgu⟩, by ext k; simp⟩
      simpa [hx] using hsU
    · rintro ⟨c, t, e, z, ⟨hzU, hge, hgu⟩, rfl⟩
      have hsum : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := Sum.elim_comp_inl_inr z
      obtain ⟨s, hs⟩ := (mem_observationGraph_iff c q (z ∘ Sum.inl) (z ∘ Sum.inr)).2
        ⟨t, e, by simpa [hsum] using hge, by simpa [hsum] using hgu⟩
      have hs1 : s.toSource = (sourceAtlas F n ι).chart c (z ∘ Sum.inl) :=
        congrArg Prod.fst hs
      exact ⟨s, hs1.symm ▸ hzU, congrArg Prod.snd hs⟩
  rw [hpre]
  refine Zariski.IsPolyConstructible.iUnion fun c =>
    Zariski.IsPolyConstructible.iUnion fun t =>
      Zariski.IsPolyConstructible.iUnion fun e => ?_
  have hUc : Zariski.IsPolyConstructible ((sourceAtlas F n ι).chart c ⁻¹' U) :=
    (sourceAtlas F n ι).isPolyConstructible_preimage_of_isOpen c hU
  exact ((hUc.preimage_comp Sum.inl).inter (Zariski.IsPolyConstructible.of_basicSet _ _)).image_comp
    Sum.inr

/-- Over an algebraically closed field, the ordered image of any nonempty open subset of the source
contains a dense open subset of `V_{n,m}`. No dominance onto `(Hⁿ)ᵐ` is assumed. -/
theorem genericOn_orderedImageOn [IsAlgClosed F] {U : Set (Source F n ι)}
    (hU : IsOpen[(sourceAtlas F n ι).topology] U) (hne : U.Nonempty) :
    GenericOn (imageAtlas F n ι).topology (orderedImageOn U) (orderedVariety F n ι) := by
  rw [← closure_orderedImageOn hU hne]
  exact (imageAtlas F n ι).genericOn_closure_of_isPolyConstructible
    (isIrreducible_orderedImageOn hU hne) (isPolyConstructible_chart_orderedImageOn hU)

/-- Over an algebraically closed field, the realizable ordered images contain a dense open subset
of `V_{n,m}`. -/
theorem genericOn_orderedImage [IsAlgClosed F] :
    GenericOn (imageAtlas F n ι).topology (orderedImage F n ι) (orderedVariety F n ι) := by
  rw [← orderedImageOn_univ]
  exact genericOn_orderedImageOn (@isOpen_univ _ (sourceAtlas F n ι).topology)
    (validSet_nonempty.mono (Set.subset_univ _))

/-- Explicit form of `genericOn_orderedImageOn`: there is an open set `O` whose intersection with
`V_{n,m}` is nonempty, dense in `V_{n,m}`, and contained in the image of `U`. -/
theorem exists_dense_open_orderedImageOn [IsAlgClosed F] {U : Set (Source F n ι)}
    (hU : IsOpen[(sourceAtlas F n ι).topology] U) (hne : U.Nonempty) :
    ∃ O, IsOpen[(imageAtlas F n ι).topology] O ∧
      (orderedVariety F n ι ∩ O).Nonempty ∧
      @closure _ (imageAtlas F n ι).topology (orderedVariety F n ι ∩ O) = orderedVariety F n ι ∧
      orderedVariety F n ι ∩ O ⊆ orderedImageOn U :=
  (genericOn_orderedImageOn hU hne).exists_dense_open_of_isClosed
    isIrreducible_orderedVariety isClosed_orderedVariety

/-- Pullback of a generic condition on `V_{n,m}` to a nonempty open subset of `validSet` in the
source. -/
theorem GenericOn.exists_open_preimage_ordered [Infinite F] {W : Set (OrderedData F n ι)}
    (hW : GenericOn (imageAtlas F n ι).topology W (orderedVariety F n ι)) :
    ∃ O, IsOpen[(sourceAtlas F n ι).topology] O ∧ O.Nonempty ∧ O ⊆ validSet F n ι ∧
      ∀ s : Scene F n ι, s.toSource ∈ O → s.ordered ∈ W := by
  let := (imageAtlas F n ι).topology
  obtain ⟨O, hO, hne, hOW⟩ := hW.of_closure
  obtain ⟨_, ⟨s, rfl⟩, hsO⟩ := hne
  refine ⟨Scene.toSource '' (Scene.ordered ⁻¹' O), isOpen_ordered_preimage hO,
    ⟨s.toSource, s, hsO, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨t, -, rfl⟩; exact ⟨t, rfl⟩
  · rintro t ⟨t', ht'O, htt'⟩
    obtain rfl := Scene.toSource_injective htt'
    exact hOW ⟨⟨t', rfl⟩, ht'O⟩

/-- Pullback of a generic condition on `V_{n,m}` to `GenericOn` on `validSet`. -/
theorem GenericOn.preimage_ordered [Infinite F] {W : Set (OrderedData F n ι)}
    (hW : GenericOn (imageAtlas F n ι).topology W (orderedVariety F n ι)) :
    GenericOn (sourceAtlas F n ι).topology
      (Scene.toSource '' (Scene.ordered ⁻¹' W)) (validSet F n ι) := by
  obtain ⟨O, hO, ⟨p, hpO⟩, hOv, hOW⟩ := hW.exists_open_preimage_ordered
  refine ⟨O, hO, ⟨p, hOv hpO, hpO⟩, ?_⟩
  rintro _ ⟨⟨s, rfl⟩, hsO⟩
  exact ⟨s, hOW s hsO, rfl⟩

/-- Pullback of a generic condition on `V_{n,m}` to `GenericOn` on the full source. -/
theorem GenericOn.preimage_ordered_source [Infinite F] {W : Set (OrderedData F n ι)}
    (hW : GenericOn (imageAtlas F n ι).topology W (orderedVariety F n ι)) :
    GenericOn (sourceAtlas F n ι).topology
      (Scene.toSource '' (Scene.ordered ⁻¹' W)) Set.univ := by
  obtain ⟨O, hO, ⟨p, hpO⟩, hOv, hOW⟩ := hW.exists_open_preimage_ordered
  refine ⟨O, hO, ⟨p, trivial, hpO⟩, ?_⟩
  rintro q ⟨-, hqO⟩
  obtain ⟨s, rfl⟩ := hOv hqO
  exact ⟨s, hOW s hqO, rfl⟩

end OrderedVariety

/-! ### The fixed-world one-view variety `D_L` -/

section WorldVariety

variable {n : ℕ}

/-- The finite atlas of one-view ordered image data `Y_n = Hⁿ`, with `2n` coordinates. -/
def viewAtlas (F : Type*) [Field F] (n : ℕ) :
    Atlas F (Fin n → ImageLine F) (Fin n → Fin 3) (Fin n × Fin 2) :=
  (projAtlas (d := 2) (LinearEquiv.refl F (Fin 3 → F))).pi (Fin n)

/-- Projective space is irreducible over an infinite field. -/
theorem isIrreducible_projAtlas [Infinite F] {V : Type*} [AddCommGroup V] [Module F V] {d : ℕ}
    (e : (Fin (d + 1) → F) ≃ₗ[F] V) :
    @IsIrreducible _ (projAtlas e).topology (Set.univ : Set (ℙ F V)) := by
  let D : Set (Fin (d + 1) → F) := {v | e v ≠ 0}
  have hD : IsOpen[zariski F (Fin (d + 1))] D := by
    let := zariski F (Fin (d + 1))
    have : D = ⋃ k : Fin (d + 1), {v : Fin (d + 1) → F | eval v (X k) ≠ 0} := by
      ext v
      simp only [D, Set.mem_ofPred_eq, Set.mem_iUnion, eval_X, ne_eq,
        LinearEquiv.map_eq_zero_iff, funext_iff, not_forall, Pi.zero_apply]
    rw [this]
    exact isOpen_iUnion fun k => isOpen_ne_zero _
  have hne : D.Nonempty := ⟨fun _ => 1, fun h => by
    have := congrFun (e.map_eq_zero_iff.1 h) 0
    simp at this⟩
  let ψ : D → ℙ F V := fun z => Projectivization.mk F (e z.1) z.2
  have hreg : (projAtlas e).IsRegular ψ :=
    (projAtlas_isRegular e X fun z => by
      rw [eval_comp_X]; exact z.2).congr fun z => by
        simp only [ψ, eval_comp_X]
  have hsurj : Function.Surjective ψ := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      obtain ⟨w, rfl⟩ := e.surjective v
      exact ⟨⟨w, hv⟩, rfl⟩
  rw [← hsurj.range_eq]
  exact hreg.isIrreducible_range hD hne

/-- The camera space `ℙ¹¹` is irreducible over an infinite field. -/
theorem isIrreducible_cameraSpace [Infinite F] :
    @IsIrreducible _ (matAtlas F).topology (Set.univ : Set (ℙ F (Matrix (Fin 3) (Fin 4) F))) :=
  isIrreducible_projAtlas (matEquiv F)

/-- The points of `ℙ¹¹` corresponding to cameras valid for a fixed world `w`. -/
def validCameras (w : World F n) : Set (ℙ F (Matrix (Fin 3) (Fin 4) F)) :=
  {p | ∃ c : Camera F, c.point = p ∧ Valid c w}

/-- The set of realizable one-view images of a fixed world `w`. -/
def worldViewImage (w : World F n) : Set (Fin n → ImageLine F) :=
  {h | ∃ (c : Camera F) (hv : Valid c w), hv.ordered = h}

/-- The one-view images of a fixed world `w` from valid cameras in `U ⊆ ℙ¹¹`. -/
def worldViewImageOn (w : World F n) (U : Set (ℙ F (Matrix (Fin 3) (Fin 4) F))) :
    Set (Fin n → ImageLine F) :=
  {h | ∃ (c : Camera F) (hv : Valid c w), c.point ∈ U ∧ hv.ordered = h}

/-- The fixed-world one-view variety `D_L = closure {f_{n,1}(L, C) : C valid} ⊆ Hⁿ`. -/
def worldVariety (w : World F n) : Set (Fin n → ImageLine F) :=
  @closure _ (viewAtlas F n).topology (worldViewImage w)

theorem isClosed_worldVariety (w : World F n) :
    IsClosed[(viewAtlas F n).topology] (worldVariety w) :=
  @isClosed_closure _ (viewAtlas F n).topology _

theorem subset_worldViewImage_worldVariety (w : World F n) :
    worldViewImage w ⊆ worldVariety w :=
  @subset_closure _ (viewAtlas F n).topology _

theorem worldViewImageOn_subset (w : World F n) (U : Set (ℙ F (Matrix (Fin 3) (Fin 4) F))) :
    worldViewImageOn w U ⊆ worldViewImage w := by
  rintro h ⟨c, hv, -, rfl⟩; exact ⟨c, hv, rfl⟩

@[simp]
theorem worldViewImageOn_univ (w : World F n) :
    worldViewImageOn w Set.univ = worldViewImage w := by
  ext h; simp [worldViewImageOn, worldViewImage]

private theorem isOpen_polyMap_preimage {σ τ : Type*} (φ : τ → MvPolynomial σ F)
    {U : Set (τ → F)} (hU : IsOpen[zariski F τ] U) :
    IsOpen[zariski F σ] (Zariski.polyMap φ ⁻¹' U) := by
  obtain ⟨S, rfl⟩ := isOpen_zariski_iff.1 hU
  refine isOpen_zariski_iff.2 ⟨(aeval φ) '' S, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.exists_mem_image, ← Zariski.eval_polyMap]

/-- Embedding a camera into the one-view source with fixed world `w`. -/
private def fixWorld (w : World F n) (p : ℙ F (Matrix (Fin 3) (Fin 4) F)) :
    Source F n Unit := (w, fun _ => p)

private theorem fixWorld_mem_validSet_iff (w : World F n)
    (p : ℙ F (Matrix (Fin 3) (Fin 4) F)) :
    fixWorld w p ∈ validSet F n Unit ↔ p ∈ validCameras w := by
  constructor
  · rintro ⟨s, hs⟩
    have hw : s.world = w := congrArg Prod.fst hs
    have hp : (s.camera ()).point = p := congrFun (congrArg Prod.snd hs) ()
    exact ⟨s.camera (), hp, hw ▸ s.valid ()⟩
  · rintro ⟨c, rfl, hv⟩
    exact ⟨⟨w, fun _ => c, fun _ => hv⟩, rfl⟩

private theorem continuous_fixWorld (w : World F n) :
    @Continuous _ _ (matAtlas F).topology (sourceAtlas F n Unit).topology (fixWorld w) := by
  let := (matAtlas F).topology
  let := (sourceAtlas F n Unit).topology
  obtain ⟨c₁, a, ha⟩ := ((lineAtlas F).pi (Fin n)).cover w
  refine continuous_def.2 fun U hU => (matAtlas F).isOpen_iff.2 fun r => ?_
  have h1 : IsOpen[zariski F (SourceVar n Unit)]
      ((sourceAtlas F n Unit).chart (c₁, fun _ => r) ⁻¹' U) :=
    (sourceAtlas F n Unit).isOpen_iff.1 hU (c₁, fun _ => r)
  let φ : SourceVar n Unit → MvPolynomial (Fin 11) F :=
    Sum.elim (fun k => C (a k)) (fun k => X k.2)
  have hpre : (matAtlas F).chart r ⁻¹' (fixWorld w ⁻¹' U) =
      Zariski.polyMap φ ⁻¹' ((sourceAtlas F n Unit).chart (c₁, fun _ => r) ⁻¹' U) := by
    ext x
    simp only [Set.mem_preimage, fixWorld]
    have hchart : (sourceAtlas F n Unit).chart (c₁, fun _ => r) (Zariski.polyMap φ x) =
        (w, fun _ => (matAtlas F).chart r x) := by
      refine Prod.ext ?_ (funext fun _ => ?_)
      · rw [← ha]
        funext i
        change lineChart (c₁ i) (fun k => eval x (C (a (i, k)))) =
          lineChart (c₁ i) (fun k => a (i, k))
        simp
      · change (matAtlas F).chart r (fun k => eval x (X k)) = (matAtlas F).chart r x
        simp
    rw [hchart]
  rw [hpre]
  exact isOpen_polyMap_preimage φ h1

/-- For any fixed world `w`, the valid cameras form an open subset of `ℙ¹¹`. -/
theorem isOpen_validCameras (w : World F n) :
    IsOpen[(matAtlas F).topology] (validCameras w) := by
  let := (matAtlas F).topology
  let := (sourceAtlas F n Unit).topology
  have hpre : validCameras w = fixWorld w ⁻¹' validSet F n Unit :=
    Set.ext fun p => (fixWorld_mem_validSet_iff w p).symm
  rw [hpre]
  exact isOpen_validSet.preimage (continuous_fixWorld w)

/-- When a fixed world admits at least one valid camera, its valid cameras form a nonempty
irreducible open (hence dense) subset of `ℙ¹¹`. -/
theorem isIrreducible_validCameras [Infinite F] {w : World F n}
    (hne : (validCameras w).Nonempty) :
    @IsIrreducible _ (matAtlas F).topology (validCameras w) := by
  let := (matAtlas F).topology
  exact ⟨hne,
    isIrreducible_cameraSpace.isPreirreducible.open_subset (isOpen_validCameras w)
      (Set.subset_univ _)⟩

theorem dense_validCameras [Infinite F] {w : World F n} (hne : (validCameras w).Nonempty) :
    @Dense _ (matAtlas F).topology (validCameras w) := by
  let := (matAtlas F).topology
  have : PreirreducibleSpace (ℙ F (Matrix (Fin 3) (Fin 4) F)) :=
    ⟨isIrreducible_cameraSpace.isPreirreducible⟩
  exact (isOpen_validCameras w).dense hne

/-- Over an infinite field, a world admits a valid camera if and only if its lines are pairwise
distinct. -/
theorem validCameras_nonempty_iff [Infinite F] (w : World F n) :
    (validCameras w).Nonempty ↔ Function.Injective w := by
  constructor
  · rintro ⟨_, c, rfl, hv⟩
    exact hv.world_injective
  · intro hinj
    have hex_poly : ∀ S : Submodule F (Fin 4 → F), S ≠ ⊤ →
        ∃ p : MvPolynomial (Fin 4) F, p ≠ 0 ∧ ∀ v ∈ S, eval v p = 0 := by
      intro S hS
      obtain ⟨φ, hφ0, hφS⟩ : ∃ φ : (Fin 4 → F) →ₗ[F] F, φ ≠ 0 ∧ S ≤ LinearMap.ker φ :=
        Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.2 hS)
      let p : MvPolynomial (Fin 4) F := ∑ k : Fin 4, C (φ (Pi.single k 1)) * X k
      have heval (v : Fin 4 → F) : eval v p = φ v := by
        have hv : v = ∑ k : Fin 4, v k • Pi.single k (1 : F) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        nth_rw 2 [hv]
        simp [p, map_sum, map_smul, mul_comm]
      refine ⟨p, fun hp => hφ0 (LinearMap.ext fun v => by rw [← heval, hp, map_zero]; rfl),
        fun v hv => by rw [heval]; exact hφS hv⟩
    have hlt_line (i : Fin n) : (w i).space ≠ ⊤ := fun h => by
      have := (w i).finrank_eq
      rw [h, finrank_top, finrank_fin_fun] at this
      omega
    choose pL hpL0 hpL using fun i => hex_poly (w i).space (hlt_line i)
    have hpP : ∀ i j : Fin n, ∃ p : MvPolynomial (Fin 4) F, p ≠ 0 ∧
        ((w i).space ⊔ (w j).space ≠ ⊤ → ∀ v ∈ (w i).space ⊔ (w j).space, eval v p = 0) := by
      intro i j
      by_cases h : (w i).space ⊔ (w j).space = ⊤
      · exact ⟨1, one_ne_zero, fun h' => absurd h h'⟩
      · obtain ⟨p, hp0, hp⟩ := hex_poly _ h
        exact ⟨p, hp0, fun _ => hp⟩
    choose pP hpP0 hpP using hpP
    let P : MvPolynomial (Fin 4) F :=
      X 0 * (∏ i : Fin n, pL i) * ∏ i : Fin n, ∏ j : Fin n, pP i j
    have hP0 : P ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (X_ne_zero 0) (Finset.prod_ne_zero_iff.2 fun i _ => hpL0 i))
        (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => hpP0 i j)
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin 4 → F, eval v₀ P ≠ 0 := by
      by_contra! h
      exact hP0 (MvPolynomial.funext fun v => by rw [h v, map_zero])
    have hv₀0 : v₀ 0 ≠ 0 := by
      intro h0; apply hv₀; simp [P, h0]
    have hvL : ∀ i, v₀ ∉ (w i).space := fun i hi => by
      apply hv₀
      simp only [P, map_mul, map_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hpL i v₀ hi), mul_zero, zero_mul]
    have hvP : ∀ i j, (w i).space ⊔ (w j).space ≠ ⊤ → v₀ ∉ (w i).space ⊔ (w j).space :=
      fun i j hne hij => by
        apply hv₀
        have hzero : (∏ i' : Fin n, ∏ j' : Fin n, eval v₀ (pP i' j')) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i)
            (Finset.prod_eq_zero (Finset.mem_univ j) (hpP i j hne v₀ hij))
        simp only [P, map_mul, map_prod]
        rw [hzero, mul_zero]
    -- Build an explicit rank-3 matrix with kernel spanned by `v₀`.
    let C : Matrix (Fin 3) (Fin 4) F := Matrix.of fun i j =>
      if j = 0 then v₀ i.succ
      else if j = i.succ then -v₀ 0
      else 0
    have hC_rank : C.rank = 3 := by
      rw [rank_eq_three_iff]
      refine ⟨Fin.succ, ?_⟩
      have hsub : C.submatrix id Fin.succ = Matrix.diagonal (fun _ : Fin 3 => -v₀ 0) := by
        ext i j
        simp only [Matrix.submatrix_apply, id_eq, C, Matrix.of_apply, Matrix.diagonal_apply]
        have hne0 : j.succ ≠ 0 := Fin.succ_ne_zero j
        simp only [hne0, ↓reduceIte, Fin.succ_inj]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      rw [hsub, Matrix.det_diagonal]
      simp [hv₀0]
    let c : Camera F := Camera.mk' C hC_rank
    have hv₀_ker : v₀ ∈ c.center := by
      rw [Camera.center_mk', LinearMap.mem_ker]
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        C, Matrix.of_apply, Pi.zero_apply]
      fin_cases i <;> simp <;> ring
    have hcenter : c.center = Submodule.span F {v₀} := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rwa [Submodule.span_singleton_le_iff_mem]
      · rw [c.finrank_center, finrank_span_singleton (fun h => hv₀0 (by rw [h]; rfl))]
    have hvis : ∀ i, Visible c (w i) := fun i => by
      rw [visible_iff_disjoint_center, hcenter, Submodule.disjoint_def]
      intro x hxL hxS
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hxS
      by_cases ha : a = 0
      · simp [ha]
      · exact absurd ((w i).space.smul_mem a⁻¹ hxL) (by simpa [inv_smul_smul₀ ha] using hvL i)
    refine ⟨c.point, c, rfl, hvis, fun i j hij => ?_⟩
    by_contra hne
    have hsup : (w i).space ⊔ c.center = (w j).space ⊔ c.center :=
      (imageLine_eq_iff_sup_center (hvis i) (hvis j)).1 hij
    have hle : (w i).space ⊔ (w j).space ≤ (w i).space ⊔ c.center :=
      sup_le le_sup_left (hsup ▸ le_sup_left)
    have hdim_ic : finrank F ((w i).space ⊔ c.center : Submodule F (Fin 4 → F)) = 3 := by
      have hd := Submodule.finrank_sup_add_finrank_inf_eq (w i).space c.center
      have hinf : (w i).space ⊓ c.center = ⊥ :=
        (visible_iff_disjoint_center c (w i)).1 (hvis i) |>.eq_bot
      rw [hinf, finrank_bot, add_zero, (w i).finrank_eq, c.finrank_center] at hd
      exact hd
    have hnot_top : (w i).space ⊔ (w j).space ≠ ⊤ := fun htop => by
      have h1 : finrank F ((w i).space ⊔ (w j).space : Submodule F (Fin 4 → F)) ≤ 3 :=
        hdim_ic ▸ Submodule.finrank_mono hle
      rw [htop, finrank_top, finrank_fin_fun] at h1
      omega
    have hlt_ij : (w i).space < (w i).space ⊔ (w j).space := by
      refine lt_of_le_of_ne le_sup_left fun heq => hne (hinj (Line.ext ?_))
      have hle' : (w j).space ≤ (w i).space := heq ▸ le_sup_right
      exact (Submodule.eq_of_le_of_finrank_eq hle' ((w j).finrank_eq.trans (w i).finrank_eq.symm)).symm
    have hdim_ij : finrank F ((w i).space ⊔ (w j).space : Submodule F (Fin 4 → F)) = 3 := by
      have h1 : 2 < finrank F ((w i).space ⊔ (w j).space : Submodule F (Fin 4 → F)) :=
        (w i).finrank_eq ▸ Submodule.finrank_lt_finrank_of_lt hlt_ij
      have h2 : finrank F ((w i).space ⊔ (w j).space : Submodule F (Fin 4 → F)) ≤ 3 :=
        hdim_ic ▸ Submodule.finrank_mono hle
      omega
    have heq_sup : (w i).space ⊔ (w j).space = (w i).space ⊔ c.center :=
      Submodule.eq_of_le_of_finrank_eq hle (hdim_ij.trans hdim_ic.symm)
    exact hvP i j hnot_top (heq_sup ▸ Submodule.mem_sup_right hv₀_ker)

/-- Homeomorphism between one-view `OrderedData F n Unit` and `Fin n → ImageLine F`. -/
private def unitViewEquiv (F : Type*) [Field F] (n : ℕ) :
    OrderedData F n Unit ≃ (Fin n → ImageLine F) where
  toFun h := h ()
  invFun h _ := h
  left_inv _ := funext fun () => rfl
  right_inv _ := rfl

private theorem continuous_unitViewEquiv :
    @Continuous _ _ (imageAtlas F n Unit).topology (viewAtlas F n).topology
      (unitViewEquiv F n) := by
  let := (imageAtlas F n Unit).topology
  let := (viewAtlas F n).topology
  refine continuous_def.2 fun U hU => (imageAtlas F n Unit).isOpen_iff.2 fun q => ?_
  have hq : IsOpen[zariski F (Fin n × Fin 2)] ((viewAtlas F n).chart (q ()) ⁻¹' U) :=
    (viewAtlas F n).isOpen_iff.1 hU (q ())
  let φ : Fin n × Fin 2 → MvPolynomial (ImageVar n Unit) F := fun k => X ((), k)
  have hpre : (imageAtlas F n Unit).chart q ⁻¹' (unitViewEquiv F n ⁻¹' U) =
      Zariski.polyMap φ ⁻¹' ((viewAtlas F n).chart (q ()) ⁻¹' U) := by
    ext y
    simp only [Set.mem_preimage, unitViewEquiv, Equiv.coe_fn_mk]
    have hchart : (viewAtlas F n).chart (q ()) (Zariski.polyMap φ y) =
        (imageAtlas F n Unit).chart q y () := by
      funext i
      change projChart (LinearEquiv.refl F (Fin 3 → F)) (q () i) (fun k => eval y (X ((), i, k))) =
        projChart (LinearEquiv.refl F (Fin 3 → F)) (q () i) (fun k => y ((), i, k))
      simp
    rw [hchart]
  rw [hpre]
  exact isOpen_polyMap_preimage φ hq

/-- The one-view observation map on valid cameras for a fixed world `w` is continuous. -/
theorem isOpen_worldView_preimage (w : World F n) {O : Set (Fin n → ImageLine F)}
    (hO : IsOpen[(viewAtlas F n).topology] O) :
    IsOpen[(matAtlas F).topology]
      {p | ∃ (c : Camera F) (hv : Valid c w), c.point = p ∧ hv.ordered ∈ O} := by
  let := (matAtlas F).topology
  let := (sourceAtlas F n Unit).topology
  let := (imageAtlas F n Unit).topology
  let := (viewAtlas F n).topology
  let O' : Set (OrderedData F n Unit) := unitViewEquiv F n ⁻¹' O
  have hO' : IsOpen O' := hO.preimage continuous_unitViewEquiv
  have hsrc : IsOpen (Scene.toSource '' (Scene.ordered ⁻¹' O')) :=
    isOpen_ordered_preimage hO'
  have hpre : {p | ∃ (c : Camera F) (hv : Valid c w), c.point = p ∧ hv.ordered ∈ O} =
      fixWorld w ⁻¹' (Scene.toSource '' (Scene.ordered ⁻¹' O')) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, fixWorld, O', unitViewEquiv,
      Equiv.coe_fn_mk]
    constructor
    · rintro ⟨c, hv, rfl, hmem⟩
      exact ⟨⟨w, fun _ => c, fun _ => hv⟩, hmem, rfl⟩
    · rintro ⟨s, hmem, hs⟩
      have hw : s.world = w := congrArg Prod.fst hs
      have hp : (s.camera ()).point = p := congrFun (congrArg Prod.snd hs) ()
      refine ⟨s.camera (), hw ▸ s.valid (), hp, ?_⟩
      convert hmem using 1
      subst hw; rfl
  rw [hpre]
  exact hsrc.preimage (continuous_fixWorld w)

/-- Restricting valid cameras for `w` to any nonempty open subset of `ℙ¹¹` gives an irreducible
set of one-view images. -/
theorem isIrreducible_worldViewImageOn [Infinite F] {w : World F n}
    (hne : (validCameras w).Nonempty) {U : Set (ℙ F (Matrix (Fin 3) (Fin 4) F))}
    (hU : IsOpen[(matAtlas F).topology] U) (hUne : U.Nonempty) :
    @IsIrreducible _ (viewAtlas F n).topology (worldViewImageOn w U) := by
  let := (matAtlas F).topology
  let := (viewAtlas F n).topology
  obtain ⟨_, -, hpU, c₀, rfl, hv₀⟩ := isIrreducible_cameraSpace.isPreirreducible U
    (validCameras w) hU (isOpen_validCameras w) ⟨hUne.some, trivial, hUne.some_mem⟩
    ⟨hne.some, trivial, hne.some_mem⟩
  refine ⟨⟨hv₀.ordered, c₀, hv₀, hpU, rfl⟩, ?_⟩
  rintro O₁ O₂ hO₁ hO₂ ⟨_, ⟨c₁, hv₁, hc₁U, rfl⟩, h1⟩ ⟨_, ⟨c₂, hv₂, hc₂U, rfl⟩, h2⟩
  have hU₁ : IsOpen (U ∩ {p | ∃ (c : Camera F) (hv : Valid c w), c.point = p ∧ hv.ordered ∈ O₁}) :=
    hU.inter (isOpen_worldView_preimage w hO₁)
  have hU₂ : IsOpen (U ∩ {p | ∃ (c : Camera F) (hv : Valid c w), c.point = p ∧ hv.ordered ∈ O₂}) :=
    hU.inter (isOpen_worldView_preimage w hO₂)
  obtain ⟨_, -, ⟨hpU', d₁, hd₁, rfl, hd₁O⟩, ⟨-, d₂, hd₂, hd12, hd₂O⟩⟩ :=
    isIrreducible_cameraSpace.isPreirreducible _ _ hU₁ hU₂
      ⟨c₁.point, trivial, hc₁U, c₁, hv₁, rfl, h1⟩
      ⟨c₂.point, trivial, hc₂U, c₂, hv₂, rfl, h2⟩
  obtain rfl : d₂ = d₁ := Camera.ext hd12
  exact ⟨hd₂.ordered, ⟨d₂, hd₂, hpU', rfl⟩, hd₁O, hd₂O⟩

/-- For a fixed world `w` admitting a valid camera, `D_L` is irreducible over any infinite
field. -/
theorem isIrreducible_worldVariety [Infinite F] {w : World F n}
    (hne : (validCameras w).Nonempty) :
    @IsIrreducible _ (viewAtlas F n).topology (worldVariety w) := by
  have h := isIrreducible_worldViewImageOn hne (@isOpen_univ _ (matAtlas F).topology)
    Set.univ_nonempty
  rw [worldViewImageOn_univ] at h
  exact @IsIrreducible.closure _ (viewAtlas F n).topology _ h

/-- Restricting valid cameras for `w` to any nonempty open subset of `ℙ¹¹` does not change `D_L`. -/
theorem closure_worldViewImageOn [Infinite F] (w : World F n)
    {U : Set (ℙ F (Matrix (Fin 3) (Fin 4) F))}
    (hU : IsOpen[(matAtlas F).topology] U) (hUne : U.Nonempty) :
    @closure _ (viewAtlas F n).topology (worldViewImageOn w U) = worldVariety w := by
  let := (matAtlas F).topology
  let := (viewAtlas F n).topology
  refine subset_antisymm (closure_mono (worldViewImageOn_subset w U))
    (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨c, hv, rfl⟩
  refine mem_closure_iff.2 fun O hO hcO => ?_
  obtain ⟨_, -, hdU, d, hdv, rfl, hdO⟩ := isIrreducible_cameraSpace.isPreirreducible U
    {p | ∃ (c : Camera F) (hv : Valid c w), c.point = p ∧ hv.ordered ∈ O} hU
    (isOpen_worldView_preimage w hO)
    ⟨hUne.some, trivial, hUne.some_mem⟩ ⟨c.point, trivial, c, hv, rfl, hcO⟩
  exact ⟨hdv.ordered, hdO, d, hdv, hdU, rfl⟩

/-- In every chart of `Hⁿ`, the fixed-world one-view image of an open set of cameras is
constructible over an algebraically closed field. -/
theorem isPolyConstructible_chart_worldViewImageOn [IsAlgClosed F] (w : World F n)
    {U : Set (ℙ F (Matrix (Fin 3) (Fin 4) F))} (hU : IsOpen[(matAtlas F).topology] U)
    (q : Fin n → Fin 3) :
    Zariski.IsPolyConstructible ((viewAtlas F n).chart q ⁻¹' worldViewImageOn w U) := by
  classical
  obtain ⟨c₁, a, ha⟩ := ((lineAtlas F).pi (Fin n)).cover w
  -- For each camera chart `r : Fin 12`, substitute the fixed world coordinates `a` into the
  -- one-view graph equations and unit polynomial.
  let sub (r : Fin 12) :
      SourceVar n Unit ⊕ ImageVar n Unit → MvPolynomial (Fin 11 ⊕ (Fin n × Fin 2)) F :=
    Sum.elim
      (Sum.elim (fun k => C (a k)) (fun k => X (.inl k.2)))
      (fun k => X (.inr k.2))
  have heval_sub (r : Fin 12) (x : Fin 11 → F) (y : Fin n × Fin 2 → F)
      (p : MvPolynomial (SourceVar n Unit ⊕ ImageVar n Unit) F) :
      eval (Sum.elim x y) (aeval (sub r) p) =
        eval (Sum.elim (Sum.elim a (fun k : Unit × Fin 11 => x k.2))
          (fun k : ImageVar n Unit => y k.2)) p := by
    rw [← Zariski.eval_polyMap]
    congr 2
    funext k
    rcases k with (k | k) | k <;> simp [Zariski.polyMap, sub]
  have hchart_src (r : Fin 12) (x : Fin 11 → F) :
      (sourceAtlas F n Unit).chart (c₁, fun _ => r) (Sum.elim a fun k => x k.2) =
        (w, fun _ => (matAtlas F).chart r x) := by
    refine Prod.ext ?_ (funext fun _ => rfl)
    rw [← ha]; rfl
  have hchart_img (y : Fin n × Fin 2 → F) :
      (imageAtlas F n Unit).chart (fun _ => q) (fun k => y k.2) =
        fun _ => (viewAtlas F n).chart q y := rfl
  have hpre : (viewAtlas F n).chart q ⁻¹' worldViewImageOn w U =
      ⋃ (r : Fin 12) (t : Unit → Fin 3 → Fin 4) (e : Unit → Fin n → Fin n → Fin 3),
        (fun z : Fin 11 ⊕ (Fin n × Fin 2) → F => z ∘ Sum.inr) ''
          ({z | z ∘ Sum.inl ∈ (matAtlas F).chart r ⁻¹' U} ∩
            Zariski.basicSet
              (Finset.univ.image fun k : ImageVar n Unit =>
                aeval (sub r) (graphEq F (c₁, fun _ => r) (fun _ => q) k))
              (aeval (sub r) (graphUnit F (c₁, fun _ => r) (fun _ => q) t e))) := by
    ext y
    simp only [Set.mem_preimage, worldViewImageOn, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_image, Set.mem_inter_iff, Zariski.basicSet, Finset.mem_image, Finset.mem_univ,
      true_and, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · rintro ⟨c, hv, hcU, hord⟩
      obtain ⟨r, x, hx⟩ := (matAtlas F).cover c.point
      let s : Scene F n Unit := ⟨w, fun _ => c, fun _ => hv⟩
      have hs_graph : ((sourceAtlas F n Unit).chart (c₁, fun _ => r) (Sum.elim a fun k => x k.2),
          (imageAtlas F n Unit).chart (fun _ => q) (fun k => y k.2)) ∈
          observationGraph F n Unit := by
        refine ⟨s, Prod.ext ?_ ?_⟩
        · rw [hchart_src]; exact Prod.ext rfl (funext fun _ => hx.symm)
        · rw [hchart_img]; exact funext fun _ => hord
      obtain ⟨t, e, hge, hgu⟩ := (mem_observationGraph_iff _ _ _ _).1 hs_graph
      refine ⟨r, t, e, Sum.elim x y, ⟨?_, fun k => ?_, ?_⟩, by ext k; simp⟩
      · simpa [hx] using hcU
      · rw [heval_sub r]; exact hge k
      · rw [heval_sub r]; exact hgu
    · rintro ⟨r, t, e, z, ⟨hzU, hge, hgu⟩, rfl⟩
      have hsum : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := Sum.elim_comp_inl_inr z
      have hge' : ∀ k : ImageVar n Unit,
          eval (Sum.elim (Sum.elim a fun k : Unit × Fin 11 => (z ∘ Sum.inl) k.2)
            (fun k : ImageVar n Unit => (z ∘ Sum.inr) k.2))
            (graphEq F (c₁, fun _ => r) (fun _ => q) k) = 0 := by
        intro k; rw [← heval_sub r, hsum]; exact hge k
      have hgu' :
          eval (Sum.elim (Sum.elim a fun k : Unit × Fin 11 => (z ∘ Sum.inl) k.2)
            (fun k : ImageVar n Unit => (z ∘ Sum.inr) k.2))
            (graphUnit F (c₁, fun _ => r) (fun _ => q) t e) ≠ 0 := by
        rw [← heval_sub r, hsum]; exact hgu
      obtain ⟨s, hs⟩ := (mem_observationGraph_iff _ _ _ _).2 ⟨t, e, hge', hgu'⟩
      have hs1 : s.toSource = (w, fun _ => (matAtlas F).chart r (z ∘ Sum.inl)) := by
        rw [← hchart_src]; exact congrArg Prod.fst hs
      have hw : s.world = w := congrArg Prod.fst hs1
      have hp : (s.camera ()).point = (matAtlas F).chart r (z ∘ Sum.inl) :=
        congrFun (congrArg Prod.snd hs1) ()
      have ho : s.ordered () = (viewAtlas F n).chart q (z ∘ Sum.inr) :=
        congrFun (congrArg Prod.snd hs) ()
      refine ⟨s.camera (), hw ▸ s.valid (), hp.symm ▸ hzU, ?_⟩
      convert ho using 1
      subst hw; rfl
  rw [hpre]
  refine Zariski.IsPolyConstructible.iUnion fun r =>
    Zariski.IsPolyConstructible.iUnion fun t =>
      Zariski.IsPolyConstructible.iUnion fun e => ?_
  have hUr : Zariski.IsPolyConstructible ((matAtlas F).chart r ⁻¹' U) :=
    (matAtlas F).isPolyConstructible_preimage_of_isOpen r hU
  exact ((hUr.preimage_comp Sum.inl).inter (Zariski.IsPolyConstructible.of_basicSet _ _)).image_comp
    Sum.inr

/-- Over an algebraically closed field, for a fixed world `w` admitting a valid camera, the images
from any nonempty open set of cameras contain a dense open subset of `D_L`. -/
theorem genericOn_worldViewImageOn [IsAlgClosed F] {w : World F n}
    (hne : (validCameras w).Nonempty) {U : Set (ℙ F (Matrix (Fin 3) (Fin 4) F))}
    (hU : IsOpen[(matAtlas F).topology] U) (hUne : U.Nonempty) :
    GenericOn (viewAtlas F n).topology (worldViewImageOn w U) (worldVariety w) := by
  rw [← closure_worldViewImageOn w hU hUne]
  exact (viewAtlas F n).genericOn_closure_of_isPolyConstructible
    (isIrreducible_worldViewImageOn hne hU hUne)
    (isPolyConstructible_chart_worldViewImageOn w hU)

/-- Over an algebraically closed field, for a fixed world `w` admitting a valid camera, the
realizable one-view images contain a dense open subset of `D_L`. -/
theorem genericOn_worldViewImage [IsAlgClosed F] {w : World F n}
    (hne : (validCameras w).Nonempty) :
    GenericOn (viewAtlas F n).topology (worldViewImage w) (worldVariety w) := by
  rw [← worldViewImageOn_univ]
  exact genericOn_worldViewImageOn hne (@isOpen_univ _ (matAtlas F).topology) Set.univ_nonempty

/-- Pullback of a generic condition on `D_L` to a nonempty open subset of `validCameras w`. -/
theorem GenericOn.exists_open_preimage_worldView [Infinite F] {w : World F n}
    {W : Set (Fin n → ImageLine F)}
    (hW : GenericOn (viewAtlas F n).topology W (worldVariety w)) :
    ∃ O, IsOpen[(matAtlas F).topology] O ∧ O.Nonempty ∧ O ⊆ validCameras w ∧
      ∀ (c : Camera F) (hv : Valid c w), c.point ∈ O → hv.ordered ∈ W := by
  let := (viewAtlas F n).topology
  obtain ⟨O, hO, hne, hOW⟩ := hW.of_closure
  obtain ⟨_, ⟨c₀, hv₀, rfl⟩, hc₀O⟩ := hne
  refine ⟨{p | ∃ (c : Camera F) (hv : Valid c w), c.point = p ∧ hv.ordered ∈ O},
    isOpen_worldView_preimage w hO, ⟨c₀.point, c₀, hv₀, rfl, hc₀O⟩, ?_, ?_⟩
  · rintro _ ⟨c, hv, rfl, -⟩; exact ⟨c, rfl, hv⟩
  · rintro c hv ⟨c', hv', hcc', hc'O⟩
    obtain rfl : c' = c := Camera.ext hcc'
    exact hOW ⟨⟨c', hv', rfl⟩, hc'O⟩

theorem GenericOn.preimage_worldView [Infinite F] {w : World F n}
    {W : Set (Fin n → ImageLine F)}
    (hW : GenericOn (viewAtlas F n).topology W (worldVariety w)) :
    GenericOn (matAtlas F).topology
      {p | ∃ (c : Camera F) (hv : Valid c w), c.point = p ∧ hv.ordered ∈ W}
      (validCameras w) := by
  obtain ⟨O, hO, ⟨p, hpO⟩, hOv, hOW⟩ := hW.exists_open_preimage_worldView
  refine ⟨O, hO, ⟨p, hOv hpO, hpO⟩, ?_⟩
  rintro _ ⟨⟨c, rfl, hv⟩, hcO⟩
  exact ⟨c, hv, rfl, hOW c hv hcO⟩

end WorldVariety

/-! ### Topological Krull dimension of affine space, atlases and the source -/

section Dimension

variable {X A σ : Type*}

/-- Affine space with finitely many coordinates over an infinite field has topological Krull
dimension equal to the number of coordinates. -/
theorem topologicalKrullDim_zariski_le [Fintype σ] :
    @topologicalKrullDim (σ → F) (zariski F σ) ≤ (Fintype.card σ : WithBot ℕ∞) := by
  let := zariski F σ
  have hind : @IsInducing (σ → F) (PrimeSpectrum (MvPolynomial σ F)) (zariski F σ) inferInstance
      (pointToPoint (k := F)) := ⟨rfl⟩
  calc
    topologicalKrullDim (σ → F) ≤ topologicalKrullDim (PrimeSpectrum (MvPolynomial σ F)) :=
      hind.topologicalKrullDim_le
    _ = ringKrullDim (MvPolynomial σ F) :=
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (MvPolynomial σ F)
    _ = ringKrullDim F + Nat.card σ := MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite
    _ = (Fintype.card σ : WithBot ℕ∞) := by
      rw [ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card]

/-- Any nonempty open subset of affine space over an infinite field has topological Krull dimension
equal to the number of coordinates. -/
theorem topologicalKrullDim_zariski_open [Infinite F] [Fintype σ] {U : Set (σ → F)}
    (hU : IsOpen[zariski F σ] U) (hne : U.Nonempty) :
    @topologicalKrullDim U (@instTopologicalSpaceSubtype _ (· ∈ U) (zariski F σ)) =
      (Fintype.card σ : WithBot ℕ∞) := by
  classical
  let := zariski F σ
  refine le_antisymm
    ((topologicalKrullDim_subspace_le (σ → F) U).trans topologicalKrullDim_zariski_le) ?_
  -- Build a chain of `d + 1` coordinate subspaces passing through a point `x₀ ∈ U`.
  obtain ⟨x₀, hx₀⟩ := hne
  let d := Fintype.card σ
  let e : Fin d ≃ σ := (Fintype.equivFin σ).symm
  let Z (k : Fin (d + 1)) : Set (σ → F) := {x | ∀ i : Fin d, k.1 ≤ i.1 → x (e i) = x₀ (e i)}
  have hZ_closed (k : Fin (d + 1)) : IsClosed (Z k) := by
    have : Z k = ⋂ (i : Fin d) (_ : k.1 ≤ i.1), {x : σ → F | eval x (X (e i) - C (x₀ (e i))) = 0} := by
      ext x
      simp [Z, sub_eq_zero]
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
    rw [← isOpen_compl_iff]
    exact isOpen_ne_zero (X (e i) - C (x₀ (e i)))
  have hZ_irred (k : Fin (d + 1)) : IsIrreducible (Z k) := by
    let φ : σ → MvPolynomial (Fin k.1) F := fun s =>
      if h : (e.symm s).1 < k.1 then X ⟨(e.symm s).1, h⟩ else C (x₀ s)
    have hrange : Set.range (Zariski.polyMap φ) = Z k := by
      ext x
      simp only [Set.mem_range, Z, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, rfl⟩ i hi
        have hnot : ¬ i.1 < k.1 := not_lt.2 hi
        simp [Zariski.polyMap, φ, hnot]
      · intro hx
        refine ⟨fun j => x (e ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ k.2)⟩), funext fun s => ?_⟩
        simp only [Zariski.polyMap, φ]
        split_ifs with h
        · simp [eval_X]
        · rw [eval_C]
          have := hx (e.symm s) (le_of_not_gt h)
          simpa using this.symm
    rw [← Zariski.isIrred_iff, ← hrange, ← Set.image_univ]
    exact (Zariski.pullsBackZeros_polyMap φ Set.univ).isIrred_image Zariski.isIrred_univ
  have hx₀Z (k : Fin (d + 1)) : x₀ ∈ Z k := fun _ _ => rfl
  have hsub_open : IsOpenEmbedding (Subtype.val : U → σ → F) := hU.isOpenEmbedding_subtypeVal
  let step (k : Fin (d + 1)) : IrreducibleCloseds U :=
    { carrier := Subtype.val ⁻¹' Z k
      isIrreducible' := ⟨⟨⟨x₀, hx₀⟩, hx₀Z k⟩, (hZ_irred k).isPreirreducible.preimage hsub_open⟩
      isClosed' := (hZ_closed k).preimage continuous_subtype_val }
  have hstrict : StrictMono step := by
    intro k₁ k₂ hlt
    refine lt_of_le_of_ne (fun z hz i hi => hz i (le_trans (le_of_lt hlt) hi)) fun heq => ?_
    have hcl_eq : closure (Subtype.val '' (step k₁ : Set U)) =
        closure (Subtype.val '' (step k₂ : Set U)) := by rw [heq]
    have hcl (k : Fin (d + 1)) : closure (Subtype.val '' (step k : Set U)) = Z k :=
      closure_image_preimage_of_isPreirreducible Subtype.val hsub_open.isOpenMap (Z k)
        ⟨⟨x₀, hx₀⟩, hx₀Z k⟩ (hZ_irred k).isPreirreducible (hZ_closed k)
    rw [hcl, hcl] at hcl_eq
    -- Construct a point in `Z k₂ \ Z k₁` by shifting coordinate `e ⟨k₁.1, _⟩` by `1`.
    let idx : Fin d := ⟨k₁.1, lt_of_lt_of_le hlt (Nat.le_of_lt_succ k₂.2)⟩
    let y : σ → F := Function.update x₀ (e idx) (x₀ (e idx) + 1)
    have hy2 : y ∈ Z k₂ := fun i hi => by
      have hne : e i ≠ e idx := e.injective.ne fun h => by
        have : i.1 = k₁.1 := congrArg Fin.val h
        omega
      simp [y, hne]
    have hy1 : y ∉ Z k₁ := fun h => by
      have := h idx le_rfl
      simp [y] at this
    exact hy1 (hcl_eq ▸ hy2)
  let series : LTSeries (IrreducibleCloseds U) :=
    { length := d
      toFun := step
      step := fun i => hstrict (by simp [Fin.lt_def]) }
  exact Order.LTSeries.length_le_krullDim series

/-- Affine space with finitely many coordinates over an infinite field has topological Krull
dimension equal to the number of coordinates. -/
theorem topologicalKrullDim_zariski [Infinite F] [Fintype σ] :
    @topologicalKrullDim (σ → F) (zariski F σ) = (Fintype.card σ : WithBot ℕ∞) := by
  let := zariski F σ
  have h := topologicalKrullDim_zariski_open (F := F) (σ := σ) isOpen_univ Set.univ_nonempty
  have heq : topologicalKrullDim (Set.univ : Set (σ → F)) = topologicalKrullDim (σ → F) :=
    IsHomeomorph.topologicalKrullDim_eq Subtype.val
      (Homeomorph.Set.univ (σ → F)).isHomeomorph
  exact heq.symm.trans h

/-- A nonempty open subset of a space covered by an atlas with `σ`-coordinates over an infinite
field has topological Krull dimension `|σ|`. -/
theorem Atlas.topologicalKrullDim_open_eq [Infinite F] [Fintype σ] (𝒜 : Atlas F X A σ)
    {U : Set X} (hU : IsOpen[𝒜.topology] U) (hne : U.Nonempty) :
    @topologicalKrullDim U (@instTopologicalSpaceSubtype X (· ∈ U) 𝒜.topology) =
      (Fintype.card σ : WithBot ℕ∞) := by
  let := 𝒜.topology
  -- Upper bound: any chain of irreducible closed sets in `X` starts at a point in some chart `a`,
  -- hence transfers strictly monotonically to `IrreducibleCloseds (σ → F)`.
  have hle_X : topologicalKrullDim X ≤ (Fintype.card σ : WithBot ℕ∞) := by
    refine iSup_le fun p : LTSeries (IrreducibleCloseds X) => ?_
    obtain ⟨y, hy0⟩ := (p 0).isIrreducible.nonempty
    obtain ⟨a, x, rfl⟩ := 𝒜.cover y
    let iso := @IrreducibleCloseds.orderIsoOfIsOpenEmbedding X (σ → F) 𝒜.topology (zariski F σ)
      (𝒜.chart a) (𝒜.isOpenEmbedding_chart a)
    have hmem (i : Fin (p.length + 1)) : (𝒜.chart a ⁻¹' (p i : Set X)).Nonempty :=
      ⟨x, p.monotone (Fin.zero_le i) hy0⟩
    let q : @LTSeries (@IrreducibleCloseds (σ → F) (zariski F σ)) _ :=
      { length := p.length
        toFun := fun i => iso.symm ⟨p i, hmem i⟩
        step := fun i => by
          refine iso.symm.strictMono ?_
          exact p.step i }
    exact (Order.LTSeries.length_le_krullDim q).trans (topologicalKrullDim_zariski_le (F := F) (σ := σ))
  have hle : topologicalKrullDim U ≤ (Fintype.card σ : WithBot ℕ∞) :=
    (topologicalKrullDim_subspace_le X U).trans hle_X
  -- Lower bound: pull `U` back to a chart meeting `U` and use `topologicalKrullDim_zariski_open`.
  obtain ⟨y, hyU⟩ := hne
  obtain ⟨a, x, rfl⟩ := 𝒜.cover y
  let V : Set (σ → F) := 𝒜.chart a ⁻¹' U
  have hV_open : IsOpen[zariski F σ] V := 𝒜.isOpen_iff.1 hU a
  have hV_ne : V.Nonempty := ⟨x, hyU⟩
  let g : V → U := fun z => ⟨𝒜.chart a z.1, z.2⟩
  have hg_ind : @IsInducing V U (@instTopologicalSpaceSubtype _ (· ∈ V) (zariski F σ))
      (@instTopologicalSpaceSubtype _ (· ∈ U) 𝒜.topology) g := by
    let := zariski F σ
    exact (Topology.IsInducing.subtypeVal.of_comp_iff).1
      ((𝒜.isOpenEmbedding_chart a).isInducing.comp Topology.IsInducing.subtypeVal)
  have hge : (Fintype.card σ : WithBot ℕ∞) ≤ topologicalKrullDim U := by
    rw [← topologicalKrullDim_zariski_open (F := F) hV_open hV_ne]
    exact @IsInducing.topologicalKrullDim_le U V
      (@instTopologicalSpaceSubtype _ (· ∈ U) 𝒜.topology)
      (@instTopologicalSpaceSubtype _ (· ∈ V) (zariski F σ)) g hg_ind
  exact le_antisymm hle hge

/-- A space covered by a nonempty atlas with `σ`-coordinates over an infinite field has topological
Krull dimension `|σ|`. -/
theorem Atlas.topologicalKrullDim_eq [Infinite F] [Nonempty A] [Fintype σ] (𝒜 : Atlas F X A σ) :
    @topologicalKrullDim X 𝒜.topology = (Fintype.card σ : WithBot ℕ∞) := by
  let := 𝒜.topology
  obtain ⟨a⟩ := ‹Nonempty A›
  have hne : (Set.univ : Set X).Nonempty := ⟨𝒜.chart a 0, trivial⟩
  have h := 𝒜.topologicalKrullDim_open_eq isOpen_univ hne
  have heq : topologicalKrullDim (Set.univ : Set X) = topologicalKrullDim X :=
    IsHomeomorph.topologicalKrullDim_eq Subtype.val (Homeomorph.Set.univ X).isHomeomorph
  exact heq.symm.trans h

/-- The source `Gr(2,4)ⁿ × (ℙ¹¹)ᵐ` has topological Krull dimension `4n + 11m`. -/
theorem topologicalKrullDim_source [Infinite F] (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    @topologicalKrullDim (Source F n ι) (sourceAtlas F n ι).topology =
      ((4 * n + 11 * Fintype.card ι : ℕ) : WithBot ℕ∞) := by
  have : Nonempty (SourcePivot n ι) := ⟨(fun _ => 1, fun _ => 0)⟩
  rw [(sourceAtlas F n ι).topologicalKrullDim_eq, card_sourceVar]

/-- The valid open subset of the source has topological Krull dimension `4n + 11m`. -/
theorem topologicalKrullDim_validSet [Infinite F] (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    @topologicalKrullDim (validSet F n ι)
      (@instTopologicalSpaceSubtype _ (· ∈ validSet F n ι) (sourceAtlas F n ι).topology) =
      ((4 * n + 11 * Fintype.card ι : ℕ) : WithBot ℕ∞) := by
  rw [(sourceAtlas F n ι).topologicalKrullDim_open_eq isOpen_validSet validSet_nonempty,
    card_sourceVar]

/-- The source for `m` views (`ι = Fin m`) has topological Krull dimension `4n + 11m`. -/
theorem topologicalKrullDim_source_fin [Infinite F] (n m : ℕ) :
    @topologicalKrullDim (Source F n (Fin m)) (sourceAtlas F n (Fin m)).topology =
      ((4 * n + 11 * m : ℕ) : WithBot ℕ∞) := by
  simpa using topologicalKrullDim_source (F := F) n (Fin m)

/-- The valid source for `m` views (`ι = Fin m`) has topological Krull dimension `4n + 11m`. -/
theorem topologicalKrullDim_validSet_fin [Infinite F] (n m : ℕ) :
    @topologicalKrullDim (validSet F n (Fin m))
      (@instTopologicalSpaceSubtype _ (· ∈ validSet F n (Fin m))
        (sourceAtlas F n (Fin m)).topology) =
      ((4 * n + 11 * m : ℕ) : WithBot ℕ∞) := by
  simpa using topologicalKrullDim_validSet (F := F) n (Fin m)

/-- The Grassmannian `Gr(2,4)` has topological Krull dimension `4`. -/
theorem topologicalKrullDim_line [Infinite F] :
    @topologicalKrullDim (Line F) (lineAtlas F).topology = (4 : WithBot ℕ∞) := by
  have : Nonempty (Equiv.Perm (Fin 4)) := ⟨1⟩
  rw [(lineAtlas F).topologicalKrullDim_eq]
  norm_num

/-- The camera space `ℙ¹¹` has topological Krull dimension `11`. -/
theorem topologicalKrullDim_cameraSpace [Infinite F] :
    @topologicalKrullDim (ℙ F (Matrix (Fin 3) (Fin 4) F)) (matAtlas F).topology =
      (11 : WithBot ℕ∞) := by
  rw [(matAtlas F).topologicalKrullDim_eq]
  norm_num

/-- The valid cameras for a fixed world (when nonempty) have topological Krull dimension `11`. -/
theorem topologicalKrullDim_validCameras [Infinite F] {n : ℕ} {w : World F n}
    (hne : (validCameras w).Nonempty) :
    @topologicalKrullDim (validCameras w)
      (@instTopologicalSpaceSubtype _ (· ∈ validCameras w) (matAtlas F).topology) =
      (11 : WithBot ℕ∞) := by
  rw [(matAtlas F).topologicalKrullDim_open_eq (isOpen_validCameras w) hne]
  norm_num

/-- The ordered image space `(Hⁿ)ᵐ` has topological Krull dimension `2 n m`. -/
theorem topologicalKrullDim_orderedData [Infinite F] (n : ℕ) (ι : Type*) [Fintype ι]
    [DecidableEq ι] :
    @topologicalKrullDim (OrderedData F n ι) (imageAtlas F n ι).topology =
      ((2 * n * Fintype.card ι : ℕ) : WithBot ℕ∞) := by
  have : Nonempty (ι → Fin n → Fin 3) := ⟨fun _ _ => 0⟩
  rw [(imageAtlas F n ι).topologicalKrullDim_eq]
  have hcard : Fintype.card (ImageVar n ι) = 2 * n * Fintype.card ι := by
    simp [ImageVar]; ring
  rw [hcard]

/-- The one-view image space `Hⁿ` has topological Krull dimension `2n`. -/
theorem topologicalKrullDim_viewData [Infinite F] (n : ℕ) :
    @topologicalKrullDim (Fin n → ImageLine F) (viewAtlas F n).topology =
      ((2 * n : ℕ) : WithBot ℕ∞) := by
  have : Nonempty (Fin n → Fin 3) := ⟨fun _ => 0⟩
  rw [(viewAtlas F n).topologicalKrullDim_eq]
  have hcard : Fintype.card (Fin n × Fin 2) = 2 * n := by simp [mul_comm]
  rw [hcard]

end Dimension

end Unlabeled
