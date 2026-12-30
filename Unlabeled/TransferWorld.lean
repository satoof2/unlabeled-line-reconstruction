module

public import Unlabeled.TransferGraph
public import Unlabeled.TransferScale
public import Unlabeled.TransferMixed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lemma 10 (`lem:transfer`): Transfer variety, camera recovery, intersection bound, and mixed triples

Combines the three sub-modules of Lemma 10 (`Unlabeled.TransferGraph`, `Unlabeled.TransferScale`,
`Unlabeled.TransferMixed`) into the unified world-level results for general (pairwise
distinct-center) camera triples:

* `actual_smul`, `X_smul`, `variety_smul`: projective invariance of the transfer variety under
  `PGL(4, F)`.
* `triple_equiv_of_X_subset`, `triple_equiv_of_X_eq`, `X_eq_iff_triple_equiv`,
  `variety_eq_iff_equiv`, `variety_subset_iff_equiv`: if `X(p, b, c) ⊆ X(p', b', c')` (in
  particular `=`) for two pairwise distinct-center triples over an infinite field `F`, then the
  two triples are `PGL(4, F)`-equivalent.
* `zdim_X_inter_le_three`, `zdim_variety_inter_le_three`: if two pairwise distinct-center triples
  are not `PGL(4, F)`-equivalent, then `X(p, b, c) ∩ X(p', b', c')` has Zariski dimension at most
  `3` in every target chart.
* `NoMixed.smul`, `generic_no_mixed`, `generic_no_mixed_distinct_centers`: `PGL(4, F)`-invariance
  and generic exclusion of all mixed triples (both `2 + 1` and `1 + 1 + 1` configurations) outside
  `variety s.camera`, optionally intersected with pairwise distinct camera centers.
-/

@[expose] public noncomputable section

namespace Unlabeled.Transfer

open MvPolynomial Topology
open scoped Matrix MatrixGroups LinearAlgebra.Projectivization

variable {F : Type*} [Field F]

/-! ### Projective invariance of `actual`, `X`, and `variety` -/

section Invariance

private theorem cams_smul (g : PGL(4, F)) (p b c : Camera F) (j : Fin 3) :
    cams (g • p) (g • b) (g • c) j = g • cams p b c j := by
  fin_cases j <;> rfl

theorem actual_smul (g : PGL(4, F)) (p b c : Camera F) :
    actual (g • p) (g • b) (g • c) = actual p b c := by
  ext h
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨g⁻¹ • L, fun j => ?_⟩
    obtain ⟨hv, he⟩ := hL j
    have hv' : Visible (cams p b c j) (g⁻¹ • L) := by
      have h1 := hv.smul g⁻¹
      rwa [cams_smul, inv_smul_smul] at h1
    refine ⟨hv', ?_⟩
    have h2 := imageLine_smul hv g⁻¹
    have h3 : imageLine (cams p b c j) (g⁻¹ • L) hv' =
        imageLine (g⁻¹ • cams (g • p) (g • b) (g • c) j) (g⁻¹ • L) (hv.smul g⁻¹) := by
      have hcam : cams p b c j = g⁻¹ • cams (g • p) (g • b) (g • c) j := by
        rw [cams_smul, inv_smul_smul]
      revert hv'
      rw [hcam]
      intro _; rfl
    exact h3.trans (h2.trans he)
  · rintro ⟨L, hL⟩
    refine ⟨g • L, fun j => ?_⟩
    obtain ⟨hv, he⟩ := hL j
    have hv' : Visible (cams (g • p) (g • b) (g • c) j) (g • L) := by
      rw [cams_smul]; exact hv.smul g
    refine ⟨hv', ?_⟩
    have h2 := imageLine_smul hv g
    have h3 : imageLine (cams (g • p) (g • b) (g • c) j) (g • L) hv' =
        imageLine (g • cams p b c j) (g • L) (hv.smul g) := by
      have hcam : cams (g • p) (g • b) (g • c) j = g • cams p b c j := cams_smul g p b c j
      revert hv'
      rw [hcam]
      intro _; rfl
    exact h3.trans (h2.trans he)

theorem X_smul (g : PGL(4, F)) (p b c : Camera F) :
    X (g • p) (g • b) (g • c) = X p b c := by
  simp only [X, actual_smul]

theorem variety_smul (g : PGL(4, F)) (d : Fin 3 → Camera F) :
    variety (g • d) = variety d :=
  X_smul g (d 0) (d 1) (d 2)

theorem mixedData_smul {n : ℕ} (g : PGL(4, F)) (s : Scene F n (Fin 3)) (l : Fin 3 → Fin n) :
    mixedData (g • s) l = mixedData s l := by
  funext j i
  simp [mixedData, Scene.ordered_smul]

theorem NoMixed.smul {n : ℕ} {s : Scene F n (Fin 3)} (h : NoMixed s) (g : PGL(4, F)) :
    NoMixed (g • s) := by
  intro l hl
  rw [mixedData_smul, Scene.smul_camera, variety_smul]
  exact h l hl

theorem noMixed_smul_iff {n : ℕ} (g : PGL(4, F)) (s : Scene F n (Fin 3)) :
    NoMixed (g • s) ↔ NoMixed s :=
  ⟨fun h => by simpa using h.smul g⁻¹, fun h => h.smul g⟩

end Invariance

/-! ### Camera recovery from `X(p, b, c) ⊆ X(p', b', c')` -/

section Recovery

private theorem smul_camera_of_dual_eq {G : GL (Fin 4) F} {c c' : Camera F}
    {M : Matrix (Fin 4) (Fin 4) F} (hG : (G⁻¹).val = Mᵀ)
    {a : F} (ha : a ≠ 0)
    (hdual : ∀ x : V3 F, a • (M *ᵥ dualCam c x) = dualCam c' x) :
    (Matrix.ProjGenLinGroup.mk G : PGL(4, F)) • c = c' := by
  have hmat : a • (c.matrix * Mᵀ) = c'.matrix := by
    ext j i
    have hx := congrFun (hdual (Pi.single j 1)) i
    have hmul : (M *ᵥ dualCam c (Pi.single j 1)) i = (c.matrix * Mᵀ) j i := by
      simp [dualCam, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
    rw [Pi.smul_apply, smul_eq_mul, hmul] at hx
    simpa [Matrix.smul_apply, smul_eq_mul, dualCam] using hx
  have hc : Camera.mk' c.matrix c.rank_matrix = c := Camera.ext c.point.mk_rep
  have hc' : Camera.mk' c'.matrix c'.rank_matrix = c' := Camera.ext c'.point.mk_rep
  rw [← hc, ← hc', mk_smul_camera, Camera.smul_mk', Camera.mk'_eq_iff]
  refine ⟨(Units.mk0 a ha)⁻¹, ?_⟩
  rw [hG, ← hmat, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, inv_smul_smul₀ ha]

private theorem pointwise_minors_of_X_subset [Infinite F] {p b c p' b' c' : Camera F}
    (hp : p.center ≠ b.center) (hc : p.center ≠ c.center)
    (N : Normal p b c) (N' : Normal p' b' c')
    (hsub : X p b c ⊆ X p' b' c') :
    ∀ x y : V3 F, ∀ i j : Fin 3,
      N'.value x y i * N.value x y j = N.value x y i * N'.value x y j := by
  intro x y i j
  by_cases ht : N.value x y = 0
  · simp [ht]
  have hx : x ≠ 0 := by
    intro h0; apply ht; simp [h0, Normal.value, T]
  have hy : y ≠ 0 := by
    intro h0; apply ht; simp [h0, Normal.value, T]
  let h : Data F 3 := fun k _ =>
    ![Projectivization.mk F x hx, Projectivization.mk F y hy,
      Projectivization.mk F (N.value x y) ht] k
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep x hx (K := F)
  obtain ⟨v, hv⟩ := Projectivization.exists_smul_eq_mk_rep y hy (K := F)
  obtain ⟨w, hw⟩ := Projectivization.exists_smul_eq_mk_rep (N.value x y) ht (K := F)
  have hval : N.valAt 0 1 h = (u.val * v.val) • N.value x y := by
    change N.value (Projectivization.mk F x hx).rep (Projectivization.mk F y hy).rep = _
    rw [← hu, ← hv, Units.smul_def, Units.smul_def, N.scale]
  have hval' : N'.valAt 0 1 h = (u.val * v.val) • N'.value x y := by
    change N'.value (Projectivization.mk F x hx).rep (Projectivization.mk F y hy).rep = _
    rw [← hu, ← hv, Units.smul_def, Units.smul_def, N'.scale]
  have hrep2 : (h 2 0).rep = w.val • N.value x y := by
    change (Projectivization.mk F (N.value x y) ht).rep = _
    rw [← hw, Units.smul_def]
  have hgraph : h ∈ N.graph := by
    rw [N.graph_iff]
    refine ⟨?_, (u.val * v.val) * w.val⁻¹, ?_⟩
    · rw [hval]; exact smul_ne_zero (mul_ne_zero u.ne_zero v.ne_zero) ht
    · rw [hrep2, hval, smul_smul, mul_assoc, inv_mul_cancel₀ w.ne_zero, mul_one]
  have hcon : h ∈ N'.constraint := N'.X_constraint (hsub (N.graph_subset_X hp hc hgraph))
  obtain ⟨t, ht'⟩ := hcon
  rw [hrep2, hval', smul_smul] at ht'
  have hprop : N'.value x y = ((u.val * v.val)⁻¹ * (t * w.val)) • N.value x y := by
    have huv : u.val * v.val ≠ 0 := mul_ne_zero u.ne_zero v.ne_zero
    have h1 := congrArg ((u.val * v.val)⁻¹ • ·) ht'.symm
    rw [inv_smul_smul₀ huv, smul_smul] at h1
    exact h1
  rw [hprop]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Camera recovery from transfer-variety inclusion (Lemma 10)**:
if two pairwise distinct-center triples `(p, b, c)` and `(p', b', c')` satisfy
`X p b c ⊆ X p' b' c'`, then there exists `g : PGL(4, F)` mapping `(p, b, c)` to `(p', b', c')`. -/
theorem triple_equiv_of_X_subset [Infinite F] {p b c p' b' c' : Camera F}
    (hp : p.center ≠ b.center) (hc : p.center ≠ c.center) (hb : b.center ≠ c.center)
    (hc' : p'.center ≠ c'.center) (hb' : b'.center ≠ c'.center)
    (hsub : X p b c ⊆ X p' b' c') :
    ∃ g : PGL(4, F), g • p = p' ∧ g • b = b' ∧ g • c = c' := by
  let N := normalizeTriple p b c
  let N' := normalizeTriple p' b' c'
  have hq : N.q ≠ 0 := by
    obtain ⟨x, hx⟩ := row_one_of_distinct N.first N.third hc
    intro h0; rw [h0, LinearMap.zero_apply] at hx; exact zero_ne_one hx
  have hr : N.r ≠ 0 := by
    obtain ⟨y, hy⟩ := row_one_of_distinct N.second N.third hb
    intro h0; rw [h0, LinearMap.zero_apply] at hy; exact zero_ne_one hy
  have hs : N'.q ≠ 0 := by
    obtain ⟨x, hx⟩ := row_one_of_distinct N'.first N'.third hc'
    intro h0; rw [h0, LinearMap.zero_apply] at hx; exact zero_ne_one hx
  have ht : N'.r ≠ 0 := by
    obtain ⟨y, hy⟩ := row_one_of_distinct N'.second N'.third hb'
    intro h0; rw [h0, LinearMap.zero_apply] at hy; exact zero_ne_one hy
  have hmin := pointwise_minors_of_X_subset hp hc N N' hsub
  obtain ⟨a, b₀, l, hl, w, ha, hb₀, h1, h2, h3⟩ :=
    block_of_pointwise_minors hq hr (wide_of_injective _ _ N.inj₁) (wide_of_injective _ _ N.inj₂)
      hs ht (wide_of_injective _ _ N'.inj₁) (wide_of_injective _ _ N'.inj₂) hmin
  let Φ : V4 F ≃ₗ[F] V4 F := (N.e.trans (block l hl w)).trans N'.e.symm
  let M : Matrix (Fin 4) (Fin 4) F := LinearMap.toMatrix' Φ.toLinearMap
  let M_inv : Matrix (Fin 4) (Fin 4) F := LinearMap.toMatrix' Φ.symm.toLinearMap
  have hMM : M * M_inv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : Φ.toLinearMap.comp Φ.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => Φ.apply_symm_apply v
    rw [hcomp, LinearMap.toMatrix'_id]
  have hM'M : M_inv * M = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : Φ.symm.toLinearMap.comp Φ.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => Φ.symm_apply_apply v
    rw [hcomp, LinearMap.toMatrix'_id]
  let G : GL (Fin 4) F :=
    { val := M_invᵀ
      inv := Mᵀ
      val_inv := by rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, hM'M, Matrix.transpose_one] }
  have hG_inv : (G⁻¹).val = Mᵀ := rfl
  have hMv : ∀ v : V4 F, M *ᵥ v = Φ v := fun v => by
    simp [M, LinearMap.toMatrix'_mulVec]
  refine ⟨Matrix.ProjGenLinGroup.mk G, ?_, ?_, ?_⟩
  · apply smul_camera_of_dual_eq hG_inv ha
    intro x
    rw [hMv]
    change a • N'.e.symm (block l hl w (N.e (dualCam p x))) = dualCam p' x
    rw [N.first, ← map_smul, ← h1 x]
    exact (N'.inverse x).1
  · apply smul_camera_of_dual_eq hG_inv hb₀
    intro y
    rw [hMv]
    change b₀ • N'.e.symm (block l hl w (N.e (dualCam b y))) = dualCam b' y
    rw [N.second, ← map_smul, ← h2 y]
    exact (N'.inverse y).2.1
  · apply smul_camera_of_dual_eq hG_inv (inv_ne_zero hl)
    intro z
    rw [hMv]
    change l⁻¹ • N'.e.symm (block l hl w (N.e (dualCam c z))) = dualCam c' z
    rw [N.third, ← map_smul, ← h3 z]
    exact (N'.inverse z).2.2

/-- **Camera recovery from `X p b c = X p' b' c'` (Lemma 10)**. -/
theorem triple_equiv_of_X_eq [Infinite F] {p b c p' b' c' : Camera F}
    (hp : p.center ≠ b.center) (hc : p.center ≠ c.center) (hb : b.center ≠ c.center)
    (hc' : p'.center ≠ c'.center) (hb' : b'.center ≠ c'.center)
    (heq : X p b c = X p' b' c') :
    ∃ g : PGL(4, F), g • p = p' ∧ g • b = b' ∧ g • c = c' :=
  triple_equiv_of_X_subset hp hc hb hc' hb' heq.subset

/-- Equivalence of transfer varieties characterizes `PGL(4, F)`-equivalence of general camera
triples. -/
theorem X_eq_iff_triple_equiv [Infinite F] {p b c p' b' c' : Camera F}
    (hp : p.center ≠ b.center) (hc : p.center ≠ c.center) (hb : b.center ≠ c.center)
    (hc' : p'.center ≠ c'.center) (hb' : b'.center ≠ c'.center) :
    X p b c = X p' b' c' ↔ ∃ g : PGL(4, F), g • p = p' ∧ g • b = b' ∧ g • c = c' :=
  ⟨triple_equiv_of_X_eq hp hc hb hc' hb', fun ⟨g, h1, h2, h3⟩ => by
    rw [← h1, ← h2, ← h3, X_smul]⟩

/-- Function-indexed version for `d₁, d₂ : Fin 3 → Camera F` with pairwise distinct centers. -/
theorem variety_subset_iff_equiv [Infinite F] {d₁ d₂ : Fin 3 → Camera F}
    (h₁ : Function.Injective fun j => (d₁ j).center)
    (h₂ : Function.Injective fun j => (d₂ j).center) :
    variety d₁ ⊆ variety d₂ ↔ ∃ g : PGL(4, F), g • d₁ = d₂ := by
  constructor
  · intro hsub
    obtain ⟨g, h0, h1, h2⟩ := triple_equiv_of_X_subset
      (h₁.ne (by decide)) (h₁.ne (by decide)) (h₁.ne (by decide))
      (h₂.ne (by decide)) (h₂.ne (by decide)) hsub
    refine ⟨g, funext fun j => ?_⟩
    fin_cases j <;> assumption
  · rintro ⟨g, rfl⟩
    rw [variety_smul]

theorem variety_eq_iff_equiv [Infinite F] {d₁ d₂ : Fin 3 → Camera F}
    (h₁ : Function.Injective fun j => (d₁ j).center)
    (h₂ : Function.Injective fun j => (d₂ j).center) :
    variety d₁ = variety d₂ ↔ ∃ g : PGL(4, F), g • d₁ = d₂ :=
  ⟨fun heq => (variety_subset_iff_equiv h₁ h₂).1 heq.subset,
   fun ⟨g, hg⟩ => by rw [← hg, variety_smul]⟩

end Recovery

/-! ### Intersection dimension bound `≤ 3` for inequivalent general triples -/

section Intersection

/-- **Intersection dimension bound (Lemma 10)**: if two pairwise distinct-center camera triples
`(p, b, c)` and `(p', b', c')` are not `PGL(4, F)`-equivalent, then the intersection
`X p b c ∩ X p' b' c'` has Zariski dimension at most `3` in every target chart `a : Pivot 3`. -/
theorem zdim_X_inter_le_three [Infinite F] {p b c p' b' c' : Camera F}
    (hp : p.center ≠ b.center) (hc : p.center ≠ c.center) (hb : b.center ≠ c.center)
    (hc' : p'.center ≠ c'.center) (hb' : b'.center ≠ c'.center)
    (hne : ¬ ∃ g : PGL(4, F), g • p = p' ∧ g • b = b' ∧ g • c = c')
    (a : Pivot 3) :
    Zariski.zdim (chart a ⁻¹' (X p b c ∩ X p' b' c')) ≤ 3 := by
  let := (atlas F 3).topology
  rcases (chart a ⁻¹' (X p b c ∩ X p' b' c')).eq_empty_or_nonempty with hemp | hne_inter
  · rw [hemp, Zariski.zdim_empty]; exact Nat.zero_le 3
  have hne_X : (chart a ⁻¹' X p b c).Nonempty :=
    hne_inter.mono (Set.preimage_mono Set.inter_subset_left)
  let N := normalizeTriple p b c
  obtain ⟨hX_irred, hX_dim⟩ := N.irreducible_X_dim_four hp hc hb
  have hXa_irred : Zariski.IsIrred (chart a ⁻¹' X p b c) :=
    (atlas F 3).isIrred_preimage_chart a hX_irred hne_X
  have hnot_sub : ¬ (chart a ⁻¹' X p b c ⊆ chart a ⁻¹' X p' b' c') := by
    intro hsub_a
    apply hne
    refine triple_equiv_of_X_subset hp hc hb hc' hb' ?_
    have hopen_rng : IsOpen (Set.range (chart (F := F) a)) := by
      simpa using (atlas F 3).isOpen_chart_image a (@isOpen_univ _ (zariski F (Idx 3)))
    have hne_rng : (X p b c ∩ Set.range (chart (F := F) a)).Nonempty := by
      obtain ⟨s, hs⟩ := hne_X
      exact ⟨chart a s, hs, s, rfl⟩
    have hcl_eq : closure (X p b c ∩ Set.range (chart (F := F) a)) = X p b c := by
      have hgen := GenericOn.of_isOpen hopen_rng hne_rng
      rw [hgen.closure_inter_eq hX_irred]
      exact (isClosed_closure : IsClosed (X p b c)).closure_eq
    rw [← hcl_eq]
    refine closure_minimal ?_ (isClosed_closure : IsClosed (X p' b' c'))
    rintro _ ⟨hX, s, rfl⟩
    exact hsub_a hX
  obtain ⟨s, hs_X, hs_not_X'⟩ : ∃ s ∈ chart a ⁻¹' X p b c, s ∉ chart a ⁻¹' X p' b' c' :=
    Set.not_subset.1 hnot_sub
  have hclosed_a' : IsClosed[Zariski.zariskiTopology (Idx 3) F] (chart a ⁻¹' X p' b' c') := by
    let := zariski F (Idx 3)
    exact (isClosed_closure : IsClosed (X p' b' c')).preimage ((atlas F 3).continuous_chart a)
  have hs_not_cl' : s ∉ Zariski.zClosure (chart a ⁻¹' X p' b' c') := by
    rwa [Zariski.isClosed_iff.1 hclosed_a']
  obtain ⟨f, hf_mem, hf_s⟩ : ∃ f ∈ vanishingIdeal F (chart a ⁻¹' X p' b' c'), eval s f ≠ 0 := by
    by_contra! h0
    apply hs_not_cl'
    rw [Zariski.mem_zClosure]
    exact h0
  have hf_inter : f ∈ vanishingIdeal F (chart a ⁻¹' (X p b c ∩ X p' b' c')) :=
    vanishingIdeal_anti_mono (Set.preimage_mono Set.inter_subset_right) hf_mem
  have hf_not_X : f ∉ vanishingIdeal F (chart a ⁻¹' X p b c) :=
    Zariski.notMem_vanishingIdeal.2 ⟨s, hs_X, hf_s⟩
  have hlt := Zariski.zdim_lt_of_relation hXa_irred hne_inter
    ((Set.preimage_mono Set.inter_subset_left).trans (Zariski.subset_zClosure _))
    hf_inter hf_not_X
  have hdim4 : Zariski.zdim (chart a ⁻¹' X p b c) = 4 := hX_dim a hne_X
  omega

/-- Function-indexed version of `zdim_X_inter_le_three` for `d₁, d₂ : Fin 3 → Camera F`. -/
theorem zdim_variety_inter_le_three [Infinite F] {d₁ d₂ : Fin 3 → Camera F}
    (h₁ : Function.Injective fun j => (d₁ j).center)
    (h₂ : Function.Injective fun j => (d₂ j).center)
    (hne : ¬ ∃ g : PGL(4, F), g • d₁ = d₂)
    (a : Pivot 3) :
    Zariski.zdim (chart a ⁻¹' (variety d₁ ∩ variety d₂)) ≤ 3 := by
  refine zdim_X_inter_le_three
    (h₁.ne (by decide)) (h₁.ne (by decide)) (h₁.ne (by decide))
    (h₂.ne (by decide)) (h₂.ne (by decide)) ?_ a
  rintro ⟨g, h0, h1, h2⟩
  apply hne
  refine ⟨g, funext fun j => ?_⟩
  fin_cases j <;> assumption

end Intersection

/-! ### Generic exclusion of all mixed triples (connecting TransferMixed) -/

section Mixed

/-- **Generic exclusion of all mixed triples (Lemma 10, from TransferMixed)**:
over any infinite field `F` and any `n : ℕ`, for a general valid `3`-view scene `s`, every mixed
triple (`2 + 1` or `1 + 1 + 1` configuration, i.e. `l : Fin 3 → Fin n` not constant) lies outside
`variety s.camera`. -/
theorem generic_no_mixed [Infinite F] {n : ℕ} :
    GenericOn (sourceAtlas F n (Fin 3)).topology
      (Scene.toSource '' {s : Scene F n (Fin 3) | NoMixed s})
      (validSet F n (Fin 3)) :=
  generic_mixed_outside_X

/-- Combined generic condition on `validSet F n (Fin 3)` (for `5 ≤ n`): pairwise distinct camera
centers and no mixed triples in `variety s.camera` simultaneously. -/
theorem generic_no_mixed_distinct_centers [Infinite F] {n : ℕ} (hn : 5 ≤ n) :
    GenericOn (sourceAtlas F n (Fin 3)).topology
      (Scene.toSource '' {s : Scene F n (Fin 3) |
        (Function.Injective fun j => (s.camera j).center) ∧ NoMixed s})
      (validSet F n (Fin 3)) := by
  have hdc : GenericOn (sourceAtlas F n (Fin 3)).topology
      (Scene.toSource '' {s : Scene F n (Fin 3) |
        Function.Injective fun j => (s.camera j).center})
      (validSet F n (Fin 3)) := by
    obtain ⟨O, hO_open, hO_ne, hO_val, hO_nh⟩ :=
      (genericOn_distinct_centers_all_pairs (F := F) (ι := Fin 3) hn).exists_open_preimage_ordered
    refine ⟨O, hO_open, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := hO_ne
      exact ⟨z, hO_val hz, hz⟩
    · rintro z ⟨-, hzO⟩
      obtain ⟨s, rfl⟩ := hO_val hzO
      refine ⟨s, fun i j hij => ?_, rfl⟩
      by_contra hne
      exact hO_nh s hzO i j hne 1
        (homographyRelated_of_center_eq (s.valid i) (s.valid j) hij)
  refine (hdc.inter isIrreducible_validSet generic_no_mixed).mono ?_
  rintro z ⟨-, ⟨s₁, h1, rfl⟩, ⟨s₂, h2, h12⟩⟩
  have heq : s₁ = s₂ := Scene.toSource_injective h12.symm
  subst heq
  exact ⟨s₁, ⟨h1, h2⟩, rfl⟩

end Mixed

end Unlabeled.Transfer
