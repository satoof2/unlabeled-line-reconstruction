module

public import Unlabeled.DegreeCount
public import Unlabeled.DecoderNine
public import Unlabeled.DecoderRestriction

/-! Capture on the true alignment in §9.5. The source open is independent of the
received word, the selected intact views and the choice of primitive solver. -/
@[expose] public noncomputable section
namespace Unlabeled.DecoderGeneric
open Bundle DecoderNine DecoderRestriction DecoderOracle Matrix Topology
open scoped Matrix MatrixGroups Classical

variable {F : Type} [Field F] {n m : ℕ} {ι : F →+* ℂ}

/-- Comparison of image representatives, allowing independent rescaling at
every occurrence. -/
def Compatible (ι : F →+* ℂ) (h : Data F) (k : Data ℂ) :=
  ∀ j i, ∃ a : ℂˣ, ι ∘ (h j i).rep = a • (k j i).rep

theorem compatible_id (h : Data ℂ) : Compatible (RingHom.id ℂ) h h :=
  fun _ _ => ⟨1,by rw [one_smul]; rfl⟩

theorem compatible_real {s : Nine ℝ} {t : Nine ℂ}
    (h : Complexifies s.toSource t.toSource) :
    Compatible Complex.ofRealHom s.ordered t.ordered := by
  obtain ⟨a,x,hs,ht⟩ := h
  intro j i
  obtain ⟨hp,ep⟩ := ordered_chart (s := s) hs.symm j i
  obtain ⟨hq,eq⟩ := ordered_chart (s := t) ht.symm j i
  obtain ⟨u,hu⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℝ) _ hp
  obtain ⟨v,hv⟩ := Projectivization.exists_smul_eq_mk_rep (K := ℂ) _ hq
  let b := Units.map Complex.ofRealHom.toMonoidHom u
  refine ⟨b / v,?_⟩
  rw [ep,eq,← hu,← hv,smul_smul,div_mul_cancel]
  have H := map_chartImage Complex.ofRealHom a x j i
  funext l
  rw [Function.comp_apply,Units.smul_def,Units.smul_def,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,map_mul]
  exact congrArg (Complex.ofRealHom u.val * ·) (congrFun H l)

theorem scaled_input {h : Data F} {k : Data ℂ} (hc : Compatible ι h k) (i : Fin 9) :
    ∃ a : ℂˣ, ((input h).extend ι).z i = a • (k 2 i).rep := by
  obtain ⟨a,ha⟩ := hc 2 i
  let b := Units.mk0 _ (inv_ne_zero (pivot_exists (h 2 i)).choose_spec)
  refine ⟨Units.map ι.toMonoidHom b * a,?_⟩
  rw [mul_smul,← ha]
  funext j
  change ι (b.val * (h 2 i).rep j) = ι b.val * ι ((h 2 i).rep j)
  exact map_mul _ _ _

theorem evaluate_units (u v : ℂˣ) (a b : Row ℂ) (T : Ambient ℂ) :
    evaluate (u • a) (v • b) T = (u * v) • evaluate a b T := by
  funext i
  simp only [Units.smul_def,Units.val_mul,evaluate,LinearMap.coe_mk,AddHom.coe_mk,
    Pi.smul_apply,dotProduct_smul,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem solves_of_locus {h : Data F} {k : Data ℂ} (hc : Compatible ι h k)
    {t : ↥(M ℂ)} (ht : locus ((input h).extend ι) t) : Solves k t.val := by
  refine ⟨t.property,fun i => ?_⟩
  obtain ⟨a,ha⟩ := hc 0 i
  obtain ⟨b,hb⟩ := hc 1 i
  obtain ⟨c,hz⟩ := scaled_input hc i
  obtain ⟨hq,hr,u,hu⟩ := ht i
  change ((input h).extend ι).a i = _ at ha
  change ((input h).extend ι).b i = _ at hb
  rw [ha,Units.smul_def,dotProduct_smul] at hq
  rw [hb,Units.smul_def,dotProduct_smul] at hr
  rw [ha,hb,evaluate_units,hz,smul_smul] at hu
  refine ⟨fun e => hq (by rw [e,smul_zero]),fun e => hr (by rw [e,smul_zero]),
    (a*b)⁻¹ * (u*c),?_⟩
  rw [mul_smul,← hu,inv_smul_smul]

theorem finite_locus {h : Data F} {k : Data ℂ} (hc : Compatible ι h k)
    (hf : Finite {p // Solves k p}) : {t | locus ((input h).extend ι) t}.Finite := by
  let f : {t // locus ((input h).extend ι) t} → {p // Solves k p} :=
    fun t => ⟨t.val.val,solves_of_locus hc t.property⟩
  exact Finite.of_injective f fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : {p // Solves k p} => z.val) he))

theorem closed_finite {S : Set ↥(M ℂ)} (hs : S.Finite) :
    IsClosed[(mAtlas ℂ).topology] S := by
  refine (mAtlas ℂ).isClosed_iff.2 fun a => ?_
  let := zariski ℂ ChartVars
  have : T1Space (ChartVars → ℂ) := by
    constructor
    intro x
    apply isOpen_compl_iff.mp
    have he : ({x} : Set (ChartVars → ℂ))ᶜ =
        ⋃ i, {y | MvPolynomial.eval y (MvPolynomial.X i - MvPolynomial.C (x i)) ≠ 0} := by
      ext y
      simp [Function.ne_iff,sub_ne_zero]
    rw [he]
    exact isOpen_iUnion fun _ => isOpen_ne_zero _
  exact (hs.preimage ((mAtlas ℂ).injective a).injOn).isClosed

theorem isolated_of_finite {d : Input ℂ} (hf : {t | locus d t}.Finite)
    {t : ↥(M ℂ)} (ht : locus d t) : IsolatedPoint d t := by
  let := (mAtlas ℂ).topology
  refine ⟨ht,({s | locus d s} \ {t})ᶜ,(closed_finite hf.sdiff).isOpen_compl,
    by simp,fun s hs h => ?_⟩
  exact by_contra fun hn => hs ⟨h,hn⟩

variable {s : Nine F} {N : Transfer.Normal (s.camera 0) (s.camera 1) (s.camera 2)}

theorem satisfies_rep (ho : Bundle.Ordinary s N) {p : Pivot} {x : ChartVars → F}
    (hx : Represents p s N x) : (system (input s.ordered) p).Satisfies x := by
  rw [satisfies_iff]
  obtain ⟨a,b,c,ha,hb,hc⟩ := hx
  intro i
  obtain ⟨hq,hr,hn,he⟩ := ho.2.2 i
  obtain ⟨u,hu⟩ := (Projectivization.mk_eq_mk_iff F _ _ hn (s.ordered 2 i).rep_ne_zero).1
    (he.trans (s.ordered 2 i).mk_rep.symm)
  let v := Units.mk0 _ (pivot_exists (s.ordered 2 i)).choose_spec
  refine ⟨?_,?_,c * (u * v),?_⟩
  · rw [ha,smul_dotProduct,Bundle.row_apply]
    exact smul_ne_zero a.ne_zero hq
  · rw [hb,smul_dotProduct,Bundle.row_apply]
    exact smul_ne_zero b.ne_zero hr
  · rw [value,hc,map_smul,eval_transfer]
    change c • N.value (s.ordered 0 i).rep (s.ordered 1 i).rep =
      (c * (u*v)) • (v⁻¹ • (s.ordered 2 i).rep)
    rw [← hu,mul_smul,mul_smul,smul_inv_smul]

theorem isolated_rep (ho : Bundle.Ordinary s N) {k : Data ℂ}
    (hc : Compatible ι s.ordered k) (hf : Finite {t // Solves k t})
    (p : Pivot) (x : ChartVars → F) (hx : Represents p s N x) :
    IsolatedPoint ((input s.ordered).extend ι) (mParam p (ι ∘ x)) := by
  apply isolated_of_finite (finite_locus hc hf)
  rw [chart_iff,← system_extend,System.satisfies_complexify]
  exact satisfies_rep ho hx


theorem plane_change (G : GL (Fin 4) F) (c : Camera F) (y : ImageLine F) :
    ∃ a : F, a ≠ 0 ∧ DecoderLift.plane (G • c) y =
      a • ((G⁻¹).valᵀ *ᵥ DecoderLift.plane c y) := by
  obtain ⟨a,ha,e⟩ := Camera.exists_smul_eq_matrix ((rank_mul_inv G c.matrix).trans c.rank_matrix)
  rw [← Camera.smul_mk' G c.rank_matrix,Camera.mk'_matrix] at e
  refine ⟨a,ha,?_⟩
  rw [DecoderLift.plane,← e,transpose_smul,smul_mulVec,transpose_mul,← mulVec_mulVec]
  rfl

theorem independent_smul (g : PGL(4,F)) {c : DecoderLift.Triple F} {y : DecoderLift.Track F}
    (h : DecoderLift.Independent c y) : DecoderLift.Independent (g • c) y := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk G =>
  change LinearIndependent F ![DecoderLift.plane (c 0) (y 0),DecoderLift.plane (c 1) (y 1)] at h
  change LinearIndependent F ![DecoderLift.plane (G • c 0) (y 0),DecoderLift.plane (G • c 1) (y 1)]
  obtain ⟨a,ha,ea⟩ := plane_change G (c 0) (y 0)
  obtain ⟨b,hb,eb⟩ := plane_change G (c 1) (y 1)
  rw [LinearIndependent.pair_iff] at h
  rw [ea,eb,LinearIndependent.pair_iff]
  intro u v huv
  rw [smul_smul,smul_smul,← mulVec_smul,← mulVec_smul,← mulVec_add] at huv
  have hn : (G⁻¹).valᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (G⁻¹).isUnit |>.ne_zero
  obtain ⟨hu,hv⟩ := h _ _ (Matrix.eq_zero_of_mulVec_eq_zero hn huv)
  exact ⟨(mul_eq_zero.mp hu).resolve_right ha,(mul_eq_zero.mp hv).resolve_right hb⟩

theorem independentTail_iff (g : PGL(4,F)) (c : DecoderLift.Triple F) (y : DecoderLift.Data F n) :
    DecoderLift.IndependentTail (g • c) y ↔ DecoderLift.IndependentTail c y := by
  constructor
  · intro h i hi
    simpa using independent_smul g⁻¹ (h i hi)
  · exact fun h i hi => independent_smul g (h i hi)

theorem select_smul (g : PGL(4,F)) (t : Scene F n (Fin m)) (j : Three m)
    (e : Fin 9 ↪ Fin n) :
    (((g • t : Scene F n (Fin m)).restrict j).select e) =
      g • ((t.restrict j).select e) := rfl

/-- Trial candidates use only the data on the selected three views. -/
def candidates (hn : 9 ≤ n) (O : Oracle.{0} ι) (y : DecoderLift.Data F n) :=
  DecoderLift.extendAll hn y (decode O (fun j => y j ∘ Fin.castLEEmb hn))

theorem extend_capture (hn : 9 ≤ n) (O : Oracle.{0} ι) (t : Scene F n (Fin m)) (j : Three m)
    (g : PGL(4,F)) (hg : (g • (t.restrict j).select (Fin.castLEEmb hn) : Nine F) ∈
      decode O ((t.restrict j).select (Fin.castLEEmb hn)).ordered)
    (hi : DecoderLift.IndependentTail (t.restrict j).camera (t.restrict j).ordered) :
    (g • t : Scene F n (Fin m)).restrict j ∈ candidates hn O (t.restrict j).ordered := by
  apply (DecoderLift.mem_extendAll hn _).2
  exact ⟨hg,Scene.ordered_smul g (t.restrict j),
    (independentTail_iff g _ _).2 hi⟩

/-- All aligned triples and all solvers on the same source. The global
ordered equality preserves the original occurrence assignment in every view. -/
def Captured (hn : 9 ≤ n) (ι : F →+* ℂ) (t : Scene F n (Fin m)) : Prop :=
  ∀ (O : Oracle.{0} ι) (j : Three m) (y : DecoderLift.Data F n),
    (∀ l i, y l i = t.ordered (j l) i) →
    ∃ g : PGL(4,F), (g • t : Scene F n (Fin m)).restrict j ∈ candidates hn O y ∧
      (g • t : Scene F n (Fin m)).ordered = t.ordered

theorem capture_of_regular (hn : 9 ≤ n) (t : Scene F n (Fin m))
    (hr : ∀ j : Three m, Regular ((t.restrict j).select (Fin.castLEEmb hn)) ∧
      DecoderLift.IndependentTail (t.restrict j).camera (t.restrict j).ordered ∧
      ∃ k : Data ℂ, Compatible ι ((t.restrict j).select (Fin.castLEEmb hn)).ordered k ∧
        Finite {p // Solves k p}) : Captured hn ι t := by
  intro O j y hy
  have he : y = (t.restrict j).ordered := funext fun l => funext (hy l)
  subst y
  obtain ⟨h,hi,k,hc,hf⟩ := hr j
  have ho := h.2 (Transfer.normalizeTriple _ _ _)
  obtain ⟨g,hg⟩ := decode_complete O _ _ ho (isolated_rep ho hc hf)
  exact ⟨g,extend_capture hn O t j g hg hi,Scene.ordered_smul g t⟩

def CaptureSource (hn : 9 ≤ n) (m : ℕ) (ι : F →+* ℂ) : Set (Src F n m) :=
  {p | ∀ t : Scene F n (Fin m), t.toSource = p → Captured hn ι t}

theorem generic_complex (hn : 9 ≤ n) (m : ℕ) :
    GenericOn (atlas ℂ n m).topology (CaptureSource hn m (RingHom.id ℂ))
      (validSet ℂ n (Fin m)) := by
  refine (simultaneous hn m DegreeCount.generic_source).mono ?_
  rintro _ ⟨_,h⟩ t rfl
  apply capture_of_regular
  intro j
  obtain ⟨hu,hj⟩ := h j
  obtain ⟨hr,_,hi⟩ := hj t rfl
  have hc := hu ((t.restrict j).select (Fin.castLEEmb hn)) rfl
  exact ⟨hr,hi,_,compatible_id _,hc.finite⟩

theorem generic_real (hn : 9 ≤ n) (m : ℕ) :
    GenericOn (atlas ℝ n m).topology (CaptureSource hn m Complex.ofRealHom)
      (validSet ℝ n (Fin m)) := by
  refine (simultaneous_real hn m generic_regular DegreeCount.generic_source).mono ?_
  rintro _ ⟨_,h,t',ht',h'⟩ t rfl
  apply capture_of_regular
  intro j
  obtain ⟨hr,_,hi⟩ := (h j).2 t rfl
  let e := Fin.castLEEmb hn
  have hc := (h' j).1 ((t'.restrict j).select e) rfl
  have hcmp : Complexifies ((t.restrict j).select e).toSource ((t'.restrict j).select e).toSource :=
    ht'.projected e j
  exact ⟨hr,hi,_,compatible_real hcmp,hc.finite⟩

end Unlabeled.DecoderGeneric
