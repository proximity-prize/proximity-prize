import ProximityPrize.SubmissionLower.Solve14Bank
import ProximityPrize.SubmissionLower.LowGlue
import ProximityPrize.SubmissionLower.Link09Geometry
import ProximityPrize.SubmissionLower.Proof04
import ProximityPrize.SubmissionLower.Proof05Routes
import ProximityPrize.SubmissionLower.Proof06
import ProximityPrize.SubmissionLower.Proof07Companion
import ProximityPrize.SubmissionLower.Proof05Linear
import ProximityPrize.SubmissionLower.Proof05Accounting
import ProximityPrize.SubmissionLower.Proof08Core
import ProximityPrize.SubmissionLower.LocalRingGlue
/-!
Allocation 01, sections 8 and 9.  Each regular, predecessor or lower
chart is chosen before billing the labels.  All contacts are on the
original word bank.  We index the retained surfaces by their native
ideals and use the extension of each ideal as its single geometric lift.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Crit01
noncomputable section

open Finset
open P1 (I K)
open K1_13 (Row Geom Shape InBox extend atJet embed shape TrueWeightLE)
open K1_13_6 (GenericField GeoJets toGeneric partialFlow separant markIdeal
  membershipTest Invariant)
open K1_13_6_3 (SimpleCut)
open MvPolynomial (pderiv weightedTotalDegree)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (toGen)
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000)
open Join03
open Proof06 (components mult flow)
open scoped Classical BigOperators

local instance : Fact (Nat.Prime K1.p) := ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
local instance : CharP (Polynomial Geom) K1.p :=
  charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
local instance : CharP GenericField K1.p :=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance : Infinite GenericField :=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

variable {w : Word} {Γ : Finset K} {s : Messages} {H : Head w}
  {R : Row 4} {f g q : Jets} {P : Surface} {a : K}

/-- The order predicate in the native pair argument and the one in the
word filtration use precisely the same translation of all four variables. -/
theorem source (h : Part21.Good w Γ s) :
    Proof06.Source jetColumns24000 (Part21.U w) Γ s := by
  refine ⟨columns_down, columns_box, columns_card, ?_, ?_, Part21.layers, source_mass w⟩
  · intro i x hx
    exact Part21.support_spanAt hx
  · intro i x hx γ hγ
    exact Part21.simultaneous h hx γ hγ

theorem mark_eq (s : Messages) (a : K) :
    mark s a = Proof06.point s a := Part26.mark_comap _

theorem point_factor_box (hp : Point Γ s R) (hd : f ∣ Part21.generic R) :
    InBox (shape4 f) ⟨386,167,51⟩ :=
  Proof05.box_trans (Proof05.box_dvd (Proof05.row_nonzero hp.1) hd) hp.2.1

/-- The physical representative of an early factor is light even if
this factor is absent from the point equation. -/
theorem early_row (hf : f ∈ H.factors) :
    ∃ F : Row 4, Proof05.Represents f F ∧ (shape F).b ≤ 126 ∧
      TrueWeightLE F 33759987 ∧ TrueWeightLE F (K1.p-1) ∧
      ∀ s : Messages, ∀ a : K, f ∈ mark s a → atJet F (extend (s a)) = 0 := by
  obtain ⟨F,hF⟩ := Proof05.representative (H.irr f hf)
  obtain ⟨W,hn,hW,_⟩ := Part21.deep_generator w
  have hd : f ^ 255 ∣ Part21.generic W :=
    (pow_dvd_pow_of_dvd (dvd_prod_of_mem (fun g : Jets => g) hf) 255).trans
      (H.early 269 W hW)
  have hw : TrueWeightLE W 4313947679 := Part21.generator_weight (r := 269) hW
  obtain ⟨_,hb,hl,hp⟩ := hF.early_weight (H.top f hf).1 hn hd hw
    (Part21.generator_shape hW).1
  exact ⟨F,hF,hb,hl,hp,fun _ _ hm => Proof05.row_mem.mp (hF.mem hm)⟩

/-- Positive-top factors that meet a mark off the entire head get
a proper companion of the actual (unrounded) delay. -/
theorem companion (h : Part21.Good w Γ s) (full : H.Full)
    (hi : Irreducible f) (hb : InBox (shape4 f) ⟨386,167,51⟩)
    (ht : 0 < (shape4 f).t) (avoid : H.product ∉ mark s a) (hm : f ∈ mark s a) :
    5 ≤ delay w f ∧ ∃ q, Proof06.RegularPair f q Γ s (delay w f) := by
  have he : 5 ≤ delay w f := full.delay_of_incidence avoid hi ht hm
  obtain ⟨W,i,d,hW,hw,hdi,_,hnext⟩ := attaining
    (show 0 < delay w f by omega) (le_refl _)
  have miss : ¬ f^(i-(delay w f-1)) ∣ toGen W := fun hd =>
    hnext ((pow_dvd_pow f (show d+1 ≤ i-(delay w f-1) by omega)).trans hd)
  obtain ⟨k,_,_,hq⟩ := (source h).from_generator hi hb.1 ht
    (i := i) (W := W) (Part21.generator_mem hW)
    (fun m h => (hw m h).trans (by decide : 4313947679 ≤ 4314125759)) (by omega : 1 ≤ delay w f) miss
  exact ⟨he,_,hq⟩

theorem slope (hi : Irreducible f) (hb : InBox (shape4 f) ⟨386,167,51⟩)
    (ht : 0 < (shape4 f).t) : Proof06.Slope f (shape4 f).b (shape4 f).j := by
  have h : 3*(shape4 f).t ≤ (shape4 f).j := Part42.top_le_index f
  exact ⟨one_le_totalDegree_of_irreducible hi,hb.1,by omega,(shape4_b_eq f).ge,
    Nat.le_succ _⟩

/-- A retained incidence includes the precise witness for the mixed
comparison. Conjugate geometric components cannot contribute twice. -/
def openAt (s : Messages) (a : K) (P : Surface) : Prop :=
  Proof06.Lift P (P.map Part25.base) ∧
    Proof07.Incident (P.map Part25.base) (extend (s a))

def kept (w : Word) (s : Messages) (a : K) (P : Surface) : Prop :=
  Branch w P ∧ Witness s a P ∧ openAt s a P

/-- The exceptional incidence on an invariant chart. This only concerns
a component of the membership test or a simple curve on that component. -/
def continued (F : Row 4) (P : Surface) (S : Polynomial Geom) : Prop :=
  toGeneric (membershipTest F) ∈ P.map Part25.base ∨
    ∃ C : Ideal GeoJets, SimpleCut F (P.map Part25.base) C ∧ C ≤ markIdeal S

theorem branch_of_survivor (h : Proof06.Survivor (Part21.U w) P) : Branch w P := by
  obtain ⟨«Z»,hz,he,hh,hl,ho⟩ := h.generator_test
  exact ⟨«Z»,hz,he,hh,hl,fun i W hW => ho i W (Part21.generator_mem hW)⟩

theorem survive_or_continue (hi : Irreducible g) (hg : g ∈ P)
    (hb : InBox (shape4 g) ⟨386,168,51⟩)
    (hm : P ≤ mark s a) (hr : pderiv 3 g ∉ mark s a)
    (hs : Proof06.Stable (flow g) P) (h : Proof06.Survivor (Part21.U w) P) :
    kept w s a P ∨
      ∃ F : Row 4, Proof05.Represents g F ∧
        Invariant F (P.map Part25.base) ∧ atJet (separant F) (extend (s a)) ≠ 0 ∧
        continued F P (extend (s a)) := by
  have branch := branch_of_survivor h
  obtain ⟨«Z»,lift,eq,_⟩ := h
  subst «Z»
  obtain ⟨F,hF⟩ := Proof05.representative hi
  obtain ⟨u,hu,hfu⟩ := hF.eq
  have inv : Invariant F (P.map Part25.base) :=
    Proof06.stable_chart lift hg hs (u := MvPolynomial.C u) hfu
  have unit : IsUnit (MvPolynomial.C u : Jets) := (isUnit_iff_ne_zero.mpr hu).map _
  have reg : atJet (separant F) (extend (s a)) ≠ 0 := by
    intro hzero
    have hmem : Part25.nativeRow (separant F) ∈ mark s a := Proof05.row_mem.mpr hzero
    rw [Proof05.row_sep,hfu,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,
      zero_mul,zero_add] at hmem
    exact hr ((Ideal.unit_mul_mem_iff_mem _ unit).mp hmem)
  have hon : P.map Part25.base ≤ markIdeal (extend (s a)) :=
    Ideal.map_le_iff_le_comap.mpr hm
  by_cases hc : continued F P (extend (s a))
  · exact Or.inr ⟨F,hF,inv,reg,hc⟩
  have hin : toGeneric F ∈ P.map Part25.base := by
    rw [← Part25.base_row]
    exact Ideal.mem_map_of_mem _ (hF.mem hg)
  have hbox : InBox (shape F) ⟨600,400,100⟩ := by
    rw [hF.shape_eq]
    exact ⟨hb.1.trans (by decide),hb.2.1.trans (by decide),hb.2.2.trans (by decide)⟩
  exact Or.inl ⟨branch,⟨⟨_,lift.prime,lift.over,hon⟩,
    g,⟨hg,mem_box4Submodule_iff.mpr hb⟩,hr⟩,lift,
    F,hbox,hin,inv,hon,reg,fun hm' => hc (Or.inl hm'),
    fun C hs' hm' => hc (Or.inr ⟨C,hs',hm'⟩)⟩

/-- Local factoriality in a regular chart is proved at this mark. -/
theorem factorial (hg : g ∈ mark s a) (hs : pderiv 3 g ∉ mark s a) :
    Proof06.FactorialAt g (extend (s a)) := by
  rw [mark_eq] at hg hs
  exact Proof06.factorialAt_of_regular hg hs (fun h h' => Join14.mark_factorial h h')

section LowerGraph

/-- A lower factor cuts with the primitive last-linear divisor of its
physical derivative. This statement keeps the sharp index increment. -/
structure Graph (f g : Jets) : Prop where
  left : Irreducible f
  lower : (shape4 f).t = 0
  small : InBox (shape4 f) ⟨386,167,51⟩
  chart : Irreducible g
  linear : (shape4 g).t = 1
  b : (shape4 g).b ≤ (shape4 f).b
  j : (shape4 g).j ≤ (shape4 f).j+1
  tangent : flow g f ∈ Ideal.span {g,f}

theorem Graph.index (h : Graph f g) : 2 ≤ (shape4 f).j := by
  have h₁ : 3*(shape4 g).t ≤ (shape4 g).j := Part42.top_le_index g
  have h₂ := h.linear
  have h₃ := h.j
  omega

theorem Graph.pair (h : Graph f g) : Proof06.Pair g f := by
  refine ⟨h.chart,h.chart.isRelPrime_iff_not_dvd.mpr ?_,Nat.mul_le_mul
    (h.b.trans h.small.1) (h.small.1.trans (by decide))⟩
  intro hd
  have ht := (Proof05.box_dvd h.left.ne_zero hd).2.2
  rw [h.linear,h.lower] at ht
  exact (by decide : ¬ (1 : ℕ) ≤ 0) ht

theorem Graph.box (h : Graph f g) : InBox (shape4 g) ⟨386,168,51⟩ :=
  ⟨h.b.trans h.small.1,h.j.trans (Nat.succ_le_succ h.small.2.1),
    h.linear.le.trans (by decide)⟩

/-- It suffices for the defining *ideal* to be stable. The actual
length bound on the prime rules out all unstable components. -/
theorem Graph.stable (h : Graph f g) (hm : (Ideal.span {g,f}).IsMinimalPrime P) :
    Proof06.Stable (flow g) P := by
  let L := Ideal.span {g,f}
  have hg : g ∈ L := Ideal.subset_span (by simp)
  have hf : f ∈ L := Ideal.subset_span (by simp)
  have stable : Proof06.Stable (flow g) L := by
    intro z hz
    obtain ⟨x,y,he⟩ := Ideal.mem_span_pair.mp hz
    rw [← he,map_add,Proof06.flow_mul g x g,Proof06.flow_mul g y f,
      Proof06.flow_self,mul_zero,add_zero]
    exact L.add_mem (L.mul_mem_left _ hg)
      (L.add_mem (L.mul_mem_left _ hf) (L.mul_mem_left _ h.tangent))
  by_contra hu
  obtain ⟨k,_,_,hn⟩ := h.pair.nonstable hm (Proof06.flow_mul g) (Proof06.flow_self g) hu
  have iter (m : ℕ) : (flow g)^[m] f ∈ L := by
    induction m with
    | zero => exact hf
    | succ m ih => rw [Function.iterate_succ_apply']; exact stable _ ih
  exact hn (hm.le (iter k))

private theorem graph_tangent (hR : Proof05.Represents f R)
    (ht : (shape R).t = 0) (hd : g ∣ toGen (partialFlow R)) :
    flow g f ∈ Ideal.span {g,f} := by
  let L := Ideal.span {g,f}
  have hg : g ∈ L := Ideal.subset_span (by simp)
  have hf : f ∈ L := Ideal.subset_span (by simp)
  have hr : separant R = 0 :=
    MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero (show R.degreeOf 3 = 0 from ht)
  have hnr : pderiv 3 (toGen R) = 0 := by
    change pderiv 3 (Part25.nativeRow R) = 0
    rw [← Proof05.row_sep,hr,map_zero]
  have h₁ := Proof06.flow_toGen (MvPolynomial.X 3) R
  have hx : toGen (MvPolynomial.X 3) = MvPolynomial.X 3 := MvPolynomial.map_X _ _
  have hs : separant (MvPolynomial.X 3) = 1 := MvPolynomial.pderiv_X_self _
  rw [Proof06.flow_apply,hx,MvPolynomial.pderiv_X_self,hnr,mul_zero,sub_zero,one_mul,
    K1_13_6.flowNumerator,hs,hr,mul_zero,sub_zero,one_mul] at h₁
  have hm : flow g (toGen R) ∈ L := by
    rw [Proof06.flow_apply,hnr,mul_zero,sub_zero,h₁]
    exact L.mul_mem_left _ (L.mem_of_dvd hd hg)
  obtain ⟨u,hu,he⟩ := hR.eq
  change toGen R = MvPolynomial.C u * f at he
  rw [he,Proof06.flow_mul g] at hm
  exact (Ideal.unit_mul_mem_iff_mem L ((isUnit_iff_ne_zero.mpr hu).map MvPolynomial.C)).mp
    ((L.add_mem_iff_right (L.mul_mem_left _ hf)).mp hm)

theorem graph_of_regular (hi : Irreducible f) (hb : InBox (shape4 f) ⟨386,167,51⟩)
    (ht : (shape4 f).t = 0) (hR : Proof05.Represents f R)
    (hr : atJet (separant (partialFlow R)) (extend (s a)) ≠ 0) :
    ∃ g, Graph f g ∧ ∀ S : Polynomial Geom, f ∈ Part25.nativeMark S →
      atJet (separant (partialFlow R)) S ≠ 0 →
      g ∈ Part25.nativeMark S ∧ pderiv 3 g ∉ Part25.nativeMark S := by
  have ht' : (shape R).t = 0 := by rw [hR.shape_eq,ht]
  have hb' : Proof05.FitsPoint R := by rw [Proof05.FitsPoint,hR.shape_eq]; exact hb
  let D := Part25.nativeRow (partialFlow R)
  have htop : (shape4 D).t = 1 := by
    change (shape4 (Part25.nativeRow (partialFlow R))).t = 1
    rw [Proof05.row_shape]
    have hle : (shape (partialFlow R)).t ≤ 1 := (Proof05.lower_flow_box ht' hb').2.2
    refine le_antisymm hle (Nat.one_le_iff_ne_zero.mpr ?_)
    intro hz
    have hzero : separant (partialFlow R) = 0 :=
      MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero
        (show (partialFlow R).degreeOf 3 = 0 from hz)
    exact hr (by rw [hzero,atJet,map_zero])
  have hD : D ≠ 0 := fun hz => by simp [hz,shape4] at htop
  obtain ⟨g,v,he,hg,hl,hd⟩ := Proof05.linear_divisor htop
  have hdg : g ∣ D := ⟨v,he⟩
  have hdeg := Proof05.box_dvd hD hdg
  have hw : ∀ m ∈ R.support, (R.coeff m).natDegree ≤
      R.support.sup (fun m => (R.coeff m).natDegree) := fun _ hm => Finset.le_sup (f := fun m => (R.coeff m).natDegree) hm
  have bnd := Koala6978.Jet4.Subcase2bAncAux.partialFlow_xdeg_props
    (P := R) (B := (shape R).b) (J := (shape R).j) le_rfl le_rfl hw
  have hshape : shape4 D = shape (partialFlow R) := Proof05.row_shape _
  rw [hshape] at hdeg
  refine ⟨g,⟨hi,ht,hb,hg,hl,?_,?_,graph_tangent hR ht' hdg⟩,?_⟩
  · rw [← hR.shape_eq]
    exact hdeg.1.trans bnd.1
  · rw [← hR.shape_eq]
    exact hdeg.2.1.trans bnd.2.1
  intro S hm hsep
  let M := Part25.nativeMark S
  have hp : M.IsPrime := by
    letI : (markIdeal S).IsPrime := RingHom.ker_isPrime _
    exact Ideal.comap_isPrime Part25.base _
  have hin : D ∈ M :=
    Proof05.row_mem.mpr (Proof05.lower_flow_at ht' (Proof05.row_mem.mp (hR.mem hm)))
  have out : pderiv 3 D ∉ M := by
    intro h
    apply hsep
    apply Proof05.row_mem.mp
    rw [Proof05.row_sep]
    exact h
  rw [he] at hin
  have mem := (hp.mem_or_mem hin).resolve_right (fun hv => out (M.mem_of_dvd hd hv))
  refine ⟨mem,fun h => out ?_⟩
  rw [he,MvPolynomial.pderiv_mul]
  exact M.add_mem (M.mul_mem_right _ h) (M.mul_mem_right _ mem)

theorem select_pair (hp : P.IsPrime) (hg : g ∈ P) (hf : f ∈ P) :
    ∃ Q ∈ components g f, Q ≤ P := by
  letI := hp
  have le : Ideal.span {g,f} ≤ P := by
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · rwa [h]
    · rwa [Set.mem_singleton_iff.mp h]
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_minimalPrimes_le le
  exact ⟨Q,Ideal.mem_minimalPrimesFinset.mpr hQ,hQP⟩

private theorem split_slope {n : ℕ} {«Z» : Ideal GeoJets} {x : Jets}
    (h : Graph f g) (cut : Part26.SplitCut P «Z» g f n x) :
    Part25.FitsSlope x (shape4 f).b (shape4 f).j (1+2*(n : ℚ)) := by
  have bound {A B C : ℕ} (ha : A ≤ B+n*C) (hc : C ≤ 2*B) :
      (A : ℚ) ≤ (1+2*(n : ℚ))*B := by
    have h' : A ≤ B + n*(2*B) := ha.trans (Nat.add_le_add_left (Nat.mul_le_mul_left n hc) B)
    have h'' : (A : ℚ) ≤ B + (n : ℚ)*(2*B) := by exact_mod_cast h'
    exact h''.trans_eq (by ring)
  constructor
  · rw [shape4_b_eq]
    apply bound (cut.weight 1)
    rw [← shape4_b_eq,← shape4_b_eq]
    have := h.b
    omega
  · apply bound (cut.weight Fin.val)
    change (shape4 g).j ≤ 2*(shape4 f).j
    have := h.j
    have := h.index
    omega

/-- On a lower graph use its true slope (b,j). For split components the
order of the implicit cut absorbs the cost of differentiating the graph. -/
theorem lower_case (good : Part21.Good w Γ s) (h : Graph f g)
    (hm : (Ideal.span {g,f}).IsMinimalPrime P) (hs : pderiv 3 g ∉ P) :
    Proof06.Cut g P Γ s (shape4 f).b (shape4 f).j
        (Part26.q0 (shape4 f).b (shape4 f).j) 4 ∨
      (Proof06.Stable (flow g) P ∧ Proof06.Survivor (Part21.U w) P) := by
  letI := hm.isPrime
  have hb : 0 < (shape4 f).b := one_le_totalDegree_of_irreducible h.left
  have hj := h.index
  have hg : g ∈ P := hm.le (Ideal.subset_span (by simp))
  have hc := Part26.q0_lower hb h.small.1 (shape4 f).j
  obtain ⟨«Z»,i,lift,_,hn,_,hout,hsplit⟩ := h.pair.actual_dichotomy hm hs
  rcases hsplit with he | cut
  · by_cases keep : Proof06.Retains (Part21.U w) P
    · exact Or.inr ⟨h.stable hm,«Z»,lift,he,keep⟩
    obtain ⟨x,hx,_,hxbox,hxM,_⟩ := (source good).failed lift keep
    have fit : Part25.FitsSlope x (shape4 f).b (shape4 f).j
        (Part26.q0 (shape4 f).b (shape4 f).j) := by
      refine ⟨?_,?_⟩
      · exact (Part25.fits_regular (j := (shape4 f).j) (Q := x) hb
          (by rw [MvPolynomial.weightedTotalDegree_one]; exact hxbox.1) hxbox.2.1).1
      · have hu : ((weightedTotalDegree Fin.val x : ℕ) : ℚ) ≤ 13920 :=
          by exact_mod_cast (show weightedTotalDegree Fin.val x ≤ 13920 from hxbox.2.1)
        refine hu.trans ((div_le_iff₀ (show (0 : ℚ) < (shape4 f).j from
          Nat.cast_pos.mpr (by omega))).mp ?_)
        unfold Part26.q0
        rw [max_eq_right (by omega : 1 ≤ (shape4 f).j)]
        exact le_max_right _ _
    exact Or.inl ⟨x,4,_,hx,by decide,by linarith only [hc],fit,by exact le_of_eq (mul_comm _ _),
      fun γ hγ _ _ => Ideal.mem_sup_left (hxM γ hγ)⟩
  left
  refine ⟨_,mult g f P,_,hout,hn,by positivity,split_slope h cut,?_,
    fun _ _ hP hf => Proof06.split_contact lift hg cut hP hf⟩
  have hn' : (1 : ℚ) ≤ mult g f P := by exact_mod_cast hn
  linarith only [hn',mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (mult g f P))]

end LowerGraph
section Lists

def offHead (H : Head w) (s : Messages) (f : Jets) (a : K) : Prop :=
  H.product ∉ mark s a ∧ f ∈ mark s a

def removed (H : Head w) (Γ : Finset K) (s : Messages) (f : Jets)
    (T : Finset Surface) : Finset K :=
  Γ.filter fun a => offHead H s f a ∧ ¬ ∃ P ∈ T, kept w s a P

def lowerBoundary (Γ : Finset K) (s : Messages) (F : Row 4) : Finset K :=
  Γ.filter fun a => atJet F (extend (s a)) = 0 ∧
    atJet (separant (partialFlow F)) (extend (s a)) = 0

/-- A single lower graph covers the regular part at all marks. -/
def OnGraph (Γ : Finset K) (s : Messages) (F : Row 4) (g : Jets) : Prop :=
  ∀ a ∈ Γ, atJet F (extend (s a)) = 0 →
    atJet (separant (partialFlow F)) (extend (s a)) ≠ 0 →
    g ∈ mark s a ∧ pderiv 3 g ∉ mark s a

/-- The only possible prime lists. Every nonempty list is made of
minimal primes of one or two explicitly specified coprime pairs. -/
inductive ListFor (H : Head w) (Γ : Finset K) (s : Messages) (f : Jets) :
    Finset Surface → Prop
  | absent (h : ∀ a ∈ Γ, ¬ offHead H s f a) : ListFor H Γ s f ∅
  | vertical (F : Row 4) (hF : Proof05.Represents f F) (hl : (shape4 f).t = 0)
      (h : ∀ a ∈ Γ, offHead H s f a → a ∈ lowerBoundary Γ s F) : ListFor H Γ s f ∅
  | graph (F : Row 4) (g : Jets) (hF : Proof05.Represents f F)
      (h : Graph f g) (cover : OnGraph Γ s F g) : ListFor H Γ s f (components g f)
  | top (q : Jets) (ht : 0 < (shape4 f).t) (he : 5 ≤ delay w f)
      (hq : Proof06.RegularPair f q Γ s (delay w f)) :
      ListFor H Γ s f (components f q ∪ components f (pderiv 3 f))

theorem list_for (good : Part21.Good w Γ s) (full : H.Full)
    (hi : Irreducible f) (hb : InBox (shape4 f) ⟨386,167,51⟩) :
    ∃ T, ListFor H Γ s f T := by
  by_cases h : ∀ a ∈ Γ, ¬ offHead H s f a
  · exact ⟨_,.absent h⟩
  push Not at h
  obtain ⟨a,_,havoid,hm⟩ := h
  by_cases ht : 0 < (shape4 f).t
  · obtain ⟨he,q,hq⟩ := companion good full hi hb ht havoid hm
    exact ⟨_,.top q ht he hq⟩
  have hl := Nat.eq_zero_of_not_pos ht
  obtain ⟨F,hF⟩ := Proof05.representative hi
  by_cases hv : ∀ b ∈ Γ, offHead H s f b → b ∈ lowerBoundary Γ s F
  · exact ⟨_,.vertical F hF hl hv⟩
  push Not at hv
  obtain ⟨b,hb',hinc,hout⟩ := hv
  have hhit : atJet F (extend (s b)) = 0 := Proof05.row_mem.mp (hF.mem hinc.2)
  have hr : atJet (separant (partialFlow F)) (extend (s b)) ≠ 0 :=
    fun hz => hout (mem_filter.mpr ⟨hb',hhit,hz⟩)
  obtain ⟨g,hg,hall⟩ := graph_of_regular (s := s) (a := b) hi hb hl hF hr
  refine ⟨_,.graph F g hF hg ?_⟩
  intro γ _ hγ hsep
  exact hall _ ((mark s γ).mem_of_dvd hF.dvd (Proof05.row_mem.mpr hγ)) hsep

variable {T : Finset Surface}

/-- Bound the number of candidate primes without counting the same
contraction on two geometric branches. -/
theorem ListFor.spec (h : ListFor H Γ s f T) (hi : Irreducible f)
    (hb : InBox (shape4 f) ⟨386,167,51⟩) :
    T.card ≤ (shape4 f).b * (32160 + (shape4 f).b + 1) ∧
    ∀ P ∈ T, P.IsPrime ∧ P.height = 2 ∧ f ∈ P ∧
      ∃ «Z», Proof06.Lift P «Z» := by
  have from_pair {P : Surface} {x y : Jets} (hp : Proof06.Pair x y) (hP : P ∈ components x y)
      (hf : f = x ∨ f = y) :
      P.IsPrime ∧ P.height = 2 ∧ f ∈ P ∧ ∃ «Z», Proof06.Lift P «Z» := by
    have hm := Ideal.mem_minimalPrimesFinset.mp hP
    obtain ⟨«Z»,hz,he⟩ := Proof06.exists_lift hm.isPrime
    have lift := hp.lift hm hz he
    exact ⟨hm.isPrime,lift.native_height,hm.le (Ideal.subset_span (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hf)),«Z»,lift⟩
  cases h with
  | absent _ => simp
  | vertical _ _ _ _ => simp
  | graph F g hF hg cov =>
    refine ⟨hg.pair.count.trans (Nat.mul_le_mul hg.b ?_),?_⟩
    · change (shape4 f).b ≤ 32160 + (shape4 f).b + 1
      omega
    · intro Q hQ
      have hmin := Ideal.mem_minimalPrimesFinset.mp hQ
      obtain ⟨«Z»,hz,he⟩ := Proof06.exists_lift hmin.isPrime
      have lift := hg.pair.lift hmin hz he
      exact ⟨hmin.isPrime,lift.native_height,hmin.le (Ideal.subset_span (by simp)),«Z»,lift⟩
  | top q ht he hq =>
    obtain ⟨hs,hdeg,_⟩ := (slope hi hb ht).pair_derivative hi ht
    refine ⟨(card_union_le _ _).trans ((Nat.add_le_add hq.toPair.count hs.count).trans ?_),?_⟩
    · rw [← Nat.mul_add]
      apply Nat.mul_le_mul_left
      have hqb : q.totalDegree ≤ 32160 := hq.box.1
      omega
    · intro Q hQ
      rcases mem_union.mp hQ with hreg | hsing
      · exact from_pair hq.toPair hreg (Or.inl rfl)
      · exact from_pair hs hsing (Or.inl rfl)

theorem ListFor.cover (T : Finset Surface) (ha : a ∈ Γ) (hm : offHead H s f a)
    (hn : a ∉ removed H Γ s f T) : ∃ P ∈ T, kept w s a P := by
  by_contra h
  exact hn (mem_filter.mpr ⟨ha,hm,h⟩)

/-- The public point-factor list supplies the actual prime family,
its global bound and a canonical subset of marks to be charged. -/
theorem native_lists (good : Part21.Good w Γ s) (hp : Point Γ s R) (full : H.Full)
    {S : Finset Jets} (hs : RadicalFactors (Part21.generic R) S)
    (hc : ∀ a ∈ Γ, ∃ f ∈ S, f ∈ mark s a) :
    ∃ L : Jets → Finset Surface,
      (∀ f ∈ S, ListFor H Γ s f (L f)) ∧
      (S.biUnion L).card ≤ 12563142 ∧
      (∀ P ∈ S.biUnion L, P.IsPrime ∧ P.height = 2 ∧ Part21.generic R ∈ P ∧
        ∃ «Z», Proof06.Lift P «Z») ∧
      ∀ a ∈ Γ, H.product ∉ mark s a →
        a ∉ S.biUnion (fun f => removed H Γ s f (L f)) →
        ∃ P ∈ S.biUnion L, kept w s a P := by
  have dvd (f : Jets) (hf : f ∈ S) : f ∣ Part21.generic R :=
    (dvd_prod_of_mem (fun g : Jets => g) hf).trans hs.2.2.1
  have lists (f : Jets) (hf : f ∈ S) : ∃ T, ListFor H Γ s f T :=
    list_for good full (hs.1 f hf) (point_factor_box hp (dvd f hf))
  choose! L hL using lists
  have spec (f : Jets) (hf : f ∈ S) :=
    (hL f hf).spec (hs.1 f hf) (point_factor_box hp (dvd f hf))
  refine ⟨L,hL,?_,?_,?_⟩
  · have hn : Part21.generic R ≠ 0 := Proof05.row_nonzero hp.1
    have hprod := (Proof05.box_dvd hn hs.2.2.1).1.trans hp.2.1.1
    have hsums : (∑ f ∈ S, (shape4 f).b) ≤ 386 := by
      rw [← (shape_product S (fun f => f) (fun f hf => (hs.1 f hf).ne_zero)).1]
      exact hprod
    calc
      _ ≤ ∑ f ∈ S, (L f).card := card_biUnion_le
      _ ≤ ∑ f ∈ S, (shape4 f).b * (32160+386+1) := by
        refine sum_le_sum fun f hf => (spec f hf).1.trans (Nat.mul_le_mul_left _ ?_)
        have := (point_factor_box hp (dvd f hf)).1
        change (shape4 f).b ≤ 386 at this
        omega
      _ ≤ 386 * (32160+386+1) := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ hsums
      _ = 12563142 := by decide
  · intro P hP
    obtain ⟨f,hf,hPf⟩ := mem_biUnion.mp hP
    obtain ⟨hpp,hht,hm,hl⟩ := (spec f hf).2 P hPf
    exact ⟨hpp,hht,P.mem_of_dvd (dvd f hf) hm,hl⟩
  · intro a ha avoid hout
    obtain ⟨f,hf,hm⟩ := hc a ha
    obtain ⟨P,hP,hk⟩ := ListFor.cover (L f) ha ⟨avoid,hm⟩
      (fun h => hout (mem_biUnion.mpr ⟨f,hf,h⟩))
    exact ⟨P,mem_biUnion.mpr ⟨f,hf,hP⟩,hk⟩

end Lists
section Retained

variable {T : Finset Surface} {A : Surface → Finset K}
  {hm : Part19.Messages6979 w Γ s}

/-- Merge the witnesses over the *extension of the native prime*.
Every bin is retained intact. In particular the weight used in the
mixed comparison is the cardinal of this exact bin. -/
def retained (hm : Part19.Messages6979 w Γ s)
    (many : ∀ P ∈ T, 2 ≤ (A P).card)
    (sub : ∀ P ∈ T, A P ⊆ Γ)
    (inc : ∀ P ∈ T, ∀ a ∈ A P, openAt s a P)
    (dis : ∀ P Q, P ≠ Q → Disjoint (A P) (A Q)) :
    Proof07.Retained hm where
  T := T
  bin := A
  «over» P := P.map Part25.base
  back := by
    intro P hP
    obtain ⟨a,ha⟩ := card_pos.mp ((by decide : 0 < 2).trans_le (many P hP))
    exact (inc P hP a ha).1.over
  good := by
    intro P hP
    refine Classical.choice ?_
    have hn := card_pos.mp ((by decide : 0 < 2).trans_le (many P hP))
    obtain ⟨a,ha⟩ := hn
    have hl := (inc P hP a ha).1
    exact Proof07.common_surface hm hl.prime hl.height
      (sub P hP) ⟨a,ha⟩ (fun b hb => (inc P hP b hb).2)
  many := many
  disj := dis

theorem mixed_and_free (hm : Part19.Messages6979 w Γ s)
    (many : ∀ P ∈ T, 2 ≤ (A P).card)
    (sub : ∀ P ∈ T, A P ⊆ Γ)
    (inc : ∀ P ∈ T, ∀ a ∈ A P, openAt s a P)
    (dis : ∀ P Q, P ≠ Q → Disjoint (A P) (A Q))
    (hb : ∀ P ∈ T, Branch w P) :
    Part41.MixedPairs (data (fun P => (A P).card) hb) ∧
      ∀ P ∈ T, Part27.FreePair P Part27.primeSize := by
  let D := retained hm many sub inc dis
  exact ⟨D.mixed,D.free⟩

theorem row_source (w : Word) : Proof08.Source (Part21.U w) :=
  ⟨⟨Part21.layers,le_trans (by decide : Part28.mass ≤ Part41.sourceMass) (source_mass w)⟩,Part21.dim_le w,fun i _ h => bank_box i h⟩

def live91 (x:Shape) : Prop := x.b=32 ∧ x.j=9 ∨ x.b=33 ∧ x.j=9 ∨ x.b=28 ∧ x.j=10 ∨ x.b=29 ∧ x.j=10 ∨ x.b=30 ∧ x.j=10 ∨ x.b=23 ∧ x.j=11 ∨ x.b=24 ∧ x.j=11 ∨ x.b=25 ∧ x.j=11 ∨ x.b=17 ∧ x.j=12 ∨ x.b=18 ∧ x.j=12 ∨ x.b=19 ∧ x.j=12 ∨ x.b=20 ∧ x.j=12 ∨ x.b=11 ∧ x.j=13 ∨ x.b=12 ∧ x.j=13 ∨ x.b=13 ∧ x.j=13

theorem standard_delay (full : H.Full) (hi : Irreducible f)
    (ht : 0 < (shape4 f).t) (hnot : ¬ f ∣ H.product)
    (safe : live91 (shape4 f) → 8 ≤ ν H.product)
    {v : ℕ} (hv : v ≤ ν H.product) :
    Proof08.certifiedDelay (shape4 f).b (shape4 f).j v ≤ delay w f := by
  have he : Proof08.ByDelay (Part21.U w) H.product 14 :=
    fun i _ hx => H.early.span i hx
  have hd:Proof08.ByDelay (Part21.U w) f (delay w f):=
    fun i _ hx => (delay_spec w f).span i hx
  have hl:Proof08.floor85 (shape4 f).j ≤ delay w f:=by
    by_cases h:live91 (shape4 f)
    · apply le_trans (b:=15) (by unfold Proof08.floor85; split <;> decide)
      apply H.delay_test hi hnot (safe h)
      unfold ν
      rcases h with ⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩ <;> rw [hb,hj] <;> decide
    have low:gate91 (shape4 f) < delay w f:=lt_of_not_ge (fun hh=>hnot (full f hi ht hh))
    unfold live91 at h
    unfold Proof08.floor85
    unfold gate91 at low
    simp only [not_or] at h
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩:=h
    rw [ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,ite_eq_right h6,ite_eq_right h7,ite_eq_right h8,ite_eq_right h9,ite_eq_right h10,ite_eq_right h11,ite_eq_right h12,ite_eq_right h13,ite_eq_right h14] at low
    split_ifs at low ⊢ <;> omega
  exact max_le (Proof08.base_of_rows (row_source w) hi.ne_zero (Proof08.positive_weight ht) H.ne he
    (hi.isRelPrime_iff_not_dvd.mpr hnot) hd (le_trans (by unfold Proof08.floor85; split <;> decide) hl) hv)
    (max_le (Proof08.corner_of_rows (row_source w) hi.ne_zero ht hd) hl)

def safe91 (x:Shape) (v:ℕ):ℕ:=
  if v<8 ∧ (x.b=32 ∧ x.j=9 ∨ x.b=33 ∧ x.j=9 ∨ x.b=28 ∧ x.j=10 ∨ x.b=29 ∧ x.j=10 ∨ x.b=30 ∧ x.j=10 ∨ x.b=23 ∧ x.j=11 ∨ x.b=24 ∧ x.j=11 ∨ x.b=25 ∧ x.j=11 ∨ x.b=17 ∧ x.j=12 ∨ x.b=18 ∧ x.j=12 ∨ x.b=19 ∧ x.j=12 ∨ x.b=20 ∧ x.j=12 ∨ x.b=11 ∧ x.j=13 ∨ x.b=12 ∧ x.j=13 ∨ x.b=13 ∧ x.j=13) then gate91 x+1
  else Proof08.certifiedDelay x.b x.j v

theorem certified_delay (full : H.Full) (hi : Irreducible f)
    (ht : 0 < (shape4 f).t) (hnot : ¬ f ∣ H.product)
    {v : ℕ} (hv : v ≤ ν H.product) :
    safe91 (shape4 f) v ≤ delay w f := by
  unfold safe91
  split
  · exact Nat.succ_le_of_lt (lt_of_not_ge (fun hh=>hnot (full f hi ht hh)))
  rename_i h
  exact standard_delay full hi ht hnot (fun hp=>le_trans (le_of_not_gt fun h' => h ⟨h',hp⟩) hv) hv

/-- The arithmetic test uses the exact shape of each equation. It
contains no incidence, field, row filtration or derivatives. -/
def Direct (z x : Shape) (u fee : ℕ) : Prop :=
  (x.t = 0 → u * B_A (Part41.chart (Part41.lowerBox x)) (Part41.ch x)
    (Part41.clip (Part41.lowerBox x)) ≤ fee) ∧
  (0 < x.t → ∃ e, 10 < e ∧ e ≤ safe91 x (z.b+5*z.j) ∧
    u * B_A (Part41.chart x) x
      (Part41.clip (Part41.residual z (e-14))) ≤ (e-3)*fee)

theorem small_of_direct (D : Proof07.Retained hm) (full : H.Full)
    (avoid : ∀ P ∈ D.T, H.product ∉ P) (hi : Irreducible f)
    (hp : (shape4 f).b < K1.p) {u fee : ℕ}
    (test : D.meets f → Direct (shape4 H.product) (shape4 f) u fee) :
    Small H D.T u f fee := by
  by_cases meet : D.meets f
  · have h := test meet
    by_cases ht : (shape4 f).t = 0
    · obtain ⟨L,_,hL,hb,hr⟩ := D.lower_lift hi ht hp meet
      exact Or.inr (Or.inl ⟨ht,⟨L,hL,hb,hr⟩,h.1 ht⟩)
    have hpos := Nat.pos_of_ne_zero ht
    obtain ⟨e,he,hup,hfee⟩ := h.2 hpos
    obtain ⟨P,hP,hf⟩ := meet
    have hd := certified_delay full hi hpos (fun h => avoid P hP (P.mem_of_dvd h hf)) le_rfl
    exact Or.inr (Or.inr ⟨hi,hpos,(f.degreeOf_le_totalDegree 3).trans_lt hp,
      Or.inl ⟨e,he,hup.trans hd,hfee⟩⟩)
  exact Or.inl fun P hP h => meet ⟨P,hP,h⟩

def PrefixTest (z box : Shape) (cap : ℕ) : Prop :=
  box.b < K1.p ∧ ∀ x, Proof07.Eligible box x →
    ∃ n, Direct z x 1 (1920*n+1919) ∧ box.j*n/x.j ≤ cap

theorem prefix_of_test (D : Proof07.Retained hm) (full : H.Full)
    (avoid : ∀ P ∈ D.T, H.product ∉ P) {box : Shape} {cap : ℕ}
    (price : PrefixTest (shape4 H.product) box cap) :
    PrefixPrices H D.T box cap := by
  have item (g : Jets) (hi : Irreducible g) (fit : Part27.Fits box.b box.j box.t g)
      (idx : 2 ≤ Part27.wd Part27.idx g) :
      ∃ n, Small H D.T 1 g (1920*n+1919) ∧ box.j*n/Part27.wd Part27.idx g ≤ cap := by
    have hbox := Proof07.fits_shape (s := box) fit
    by_cases meet : D.meets g
    · obtain ⟨P,hP,hg⟩ := meet
      have hidx := D.indices hP hi.ne_zero hg
      obtain ⟨n,hfee,hprice⟩ := price.2 (shape4 g)
        ⟨hbox,hidx.2,hidx.1,(Proof07.index_range g).2,(Proof07.index_range g).1⟩
      rw [← (shape_eq g).2.1]
      exact ⟨n,small_of_direct D full avoid hi (hbox.1.trans_lt price.1) (fun _ => hfee),hprice⟩
    exact ⟨0,Or.inl (fun P hP h => meet ⟨P,hP,h⟩),by simp⟩
  choose! n hn using item
  exact ⟨n,hn⟩

/-- Reindex an arbitrary finite family of chart groups by naturals.
The inverse on the finite set is also used for the cost sum. -/
private theorem number_charts (S : Finset Jets) :
    ∃ (B : Finset ℕ) (f : ℕ → Jets), Set.InjOn f (B : Set ℕ) ∧ B.image f = S := by
  let n := Fintype.card ↥S
  let e : Fin n ≃ ↥S := (Fintype.equivFin ↥S).symm
  let f : ℕ → Jets := fun i => if h : i < n then (e ⟨i,h⟩).val else 0
  have eq (i : ℕ) (hi : i < n) : f i = (e ⟨i,hi⟩).val := dif_pos hi
  refine ⟨range n,f,?_,?_⟩
  · intro i hi j hj heq
    rw [eq i (mem_range.mp hi),eq j (mem_range.mp hj)] at heq
    exact congrArg Fin.val (e.injective (Subtype.ext heq))
  · ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      rw [eq i (mem_range.mp hi)]
      exact (e _).property
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      refine mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,?_⟩
      rw [eq _ i.isLt]
      exact congrArg Subtype.val hi

variable {m u p d cap : ℕ} {root «X» v : Shape}

/-- These are the numerical checks needed by the simultaneous modes. -/
structure Dual (z «X» root v : Shape) (m u p d cap : ℕ) : Prop where
  pack : Proof07.Packing root v
  item : ∀ x, Proof07.Eligible Part41.bank x → x.b+5*x.j < m →
    Direct z x u (Proof07.smallCost p v x)
  total : Proof07.dot v (Part41.clip «X») < 1920*u*d*(cap+1)

/-- Allocate the vector once, counting each small occurrence separately. -/
theorem vector_sum {W big : Jets} {n : ℕ} {b : ℕ → Jets}
    (sp : Proof05.SplitAt m W big n b) (hn : W ≠ 0)
    (hw : InBox (shape4 W) «X») (gap : p = 13920 ∨ (p = 32160 ∧ «X» = Part41.bank)) :
    Proof07.dot v (Part41.ch (shape4 big)) +
      (∑ i ∈ range n, Proof07.smallCost p v (shape4 (b i))) ≤
        Proof07.dot v (Part41.clip «X») := by
  let u := fun i => Proof07.debit p (shape4 (b i))
  have h₁ : (∑ i ∈ range n, u i) ≤ ∑ i ∈ range n, (shape4 (b i)).b :=
    sum_le_sum fun i _ => (Proof07.debit_bound p (shape4 (b i))).1
  have h₂ : 13920*(∑ i ∈ range n, u i) ≤ p*(∑ i ∈ range n, (shape4 (b i)).j) := by
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun i _ => (Proof07.debit_bound p (shape4 (b i))).2
  obtain ⟨hb,hj,ht⟩ := sp.debit hn
  have hbc : max (shape4 big).b (shape4 big).j + (∑ i ∈ range n, u i) ≤ max «X».b «X».j := by
    unfold InBox at hw
    rcases gap with rfl | ⟨rfl,rfl⟩
    · omega
    · change (shape4 W).b ≤ 32160 ∧ (shape4 W).j ≤ 13920 ∧ (shape4 W).t ≤ 4320 at hw
      change _ ≤ 32160
      omega
  have hjc : (shape4 big).j + (∑ i ∈ range n, (shape4 (b i)).j) ≤ «X».j := hj.ge.trans hw.2.1
  have htc : (shape4 big).t ≤ min «X».t («X».j/3) := by
    have := (Proof07.index_range big).2
    have := hw.2.2
    omega
  have hb' := Nat.mul_le_mul_left v.b hbc
  have hj' := Nat.mul_le_mul_left v.j hjc
  have ht' := Nat.mul_le_mul_left v.t htc
  rw [mul_add] at hb' hj'
  simp only [Proof07.dot,Part41.ch,Part41.clip,Proof07.smallCost,sum_add_distrib,← mul_sum]
  unfold u at hb'
  omega

theorem prices_of_dual (D : Proof07.Retained hm) (full : H.Full)
    (branches : ∀ P ∈ D.T, Branch w P) (avoid : ∀ P ∈ D.T, H.product ∉ P)
    (test : Dual (shape4 H.product) «X» root v m u p d cap)
    (hp : root.b < K1.p) (ht : root.t < K1.p) (hX : InBox «X» Part41.bank)
    (gap : p = 13920 ∨ (p = 32160 ∧ «X» = Part41.bank))
    {W G : Jets} (hn : W ≠ 0) (hw : InBox (shape4 W) «X»)
    (hg : G ≠ 0) (hbox : InBox (shape4 G) root) (hon : ∀ P ∈ D.T, G ∈ P) :
    Prices H branches (fun P => (D.bin P).card) m u d cap W := by
  obtain ⟨A,part,fit,eq,dis,charts⟩ := D.charts hg hbox hp ht hon
  obtain ⟨B,F,inj,im⟩ := number_charts A
  have mem (i) (hi : i ∈ B) : F i ∈ A := by rw [← im]; exact mem_image_of_mem F hi
  obtain ⟨big,n,b,sp⟩ := Proof05.split_at m hn
  refine ⟨B,part ∘ F,fun i => Proof07.coverChart root (shape4 (F i)),big,range n,b,
    fun i => Proof07.smallCost p v (shape4 (b i)),?_,?_,
    fun i hi => charts _ (mem i hi),sp.eq,sp.large,?_,?_⟩
  · rw [eq,← im]
    ext P
    simp only [mem_biUnion,mem_image,Function.comp_apply]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,hm'⟩
      exact ⟨i,hi,hm'⟩
    · rintro ⟨i,hi,hm'⟩
      exact ⟨_,⟨i,hi,rfl⟩,hm'⟩
  · intro i hi j hj hne
    exact dis (mem i hi) (mem j hj) (fun he => hne (inj hi hj he))
  · intro i hi
    have hd : b i ∣ W := by rw [sp.eq]; exact
      (dvd_prod_of_mem b hi).trans (dvd_mul_left _ _)
    have hfit := Proof05.box_trans (Proof05.box_trans (Proof05.box_dvd hn hd) hw) hX
    have hir := (sp.small i hi).1
    refine small_of_direct D full avoid hir (hfit.1.trans_lt (by decide : Part41.bank.b < K1.p)) ?_
    rintro ⟨P,hP,hP'⟩
    obtain ⟨hji,hbi⟩ := D.indices hP hir.ne_zero hP'
    exact test.item _ ⟨hfit,hbi,hji,(Proof07.index_range _).2,(Proof07.index_range _).1⟩
      (lt_of_not_ge (fun hh => (sp.small i hi).2 (Or.inl hh)))
  · have hs := Proof07.packing_sum A shape4 fit test.pack (Part41.ch (shape4 big))
      ⟨le_max_right _ _,(Proof07.index_range big).2⟩
    rw [← im,sum_image inj] at hs
    exact lt_of_le_of_lt ((Nat.add_le_add_right hs _).trans
      (vector_sum (v := v) sp hn hw gap)) test.total

def Tariff (z : Shape) (cap : ℕ) : Prop :=
  (∃ v, Dual z Part41.bank ⟨161,69,21⟩ v 355 256 32160 399 cap) ∨
  (InBox ⟨1,3,1⟩ z ∧ ∃ v, Dual z (Part41.residual z 382) ⟨166,66,20⟩ v
    320 244 13920 382 cap) ∨
  (1 ≤ z.t ∧ ∃ n, Part27.prefixBound z.b z.j n < Part27.mass ∧
    (PrefixTest z (Part27.rootBox z.b z.j n) cap ∨
    (z.b = 23 ∧ z.j = 8 ∧ n = 1339) ∨ (z.b = 18 ∧ z.j = 9 ∧ n = 1264) ∨
    (z.b = 11 ∧ z.j = 10 ∧ n = 1158) ∨ (z.b = 12 ∧ z.j = 10 ∧ n = 1158)))

theorem strategy (D : Proof07.Retained hm) (full : H.Full)
    (branches : ∀ P ∈ D.T, Branch w P) (avoid : ∀ P ∈ D.T, H.product ∉ P)
    (test : Tariff (shape4 H.product) cap) :
    Strategy H branches (fun P => (D.bin P).card) cap := by
  rcases test with ⟨v,price⟩ | ⟨hb,v,price⟩ | ⟨ht,n,short,route⟩
  · refine Or.inl ?_
    intro W G hn hw _ hg hbox hon
    left
    exact prices_of_dual D full branches avoid price (by decide) (by decide)
      ⟨le_refl _,le_refl _,le_refl _⟩ (Or.inr ⟨rfl,rfl⟩) hn hw hg hbox hon
  · refine Or.inr (Or.inl ⟨hb,?_⟩)
    intro W G hn hw _ hg hbox hon
    exact prices_of_dual D full branches avoid price (by decide) (by decide)
      ⟨Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _⟩ (Or.inl rfl) hn hw hg hbox hon
  · refine Or.inr (Or.inr ⟨ht,D.free,n,short,?_⟩)
    exact route.imp (prefix_of_test D full avoid) (fun h => h)

end Retained

section Assembly

open Proof05 (baseCap extraCap deletionCap)

theorem payable (hm : Part19.Messages6979 w Γ s) (D : Removal w Γ s R)
    (full : D.head.Full) (allow : ∀ a P, D.allowed a P → openAt s a P)
    (fee : D.headFee ≤ Part27.combinedBudget)
    (test : Tariff (shape4 D.head.product) (Part27.combinedBudget-D.headFee)) :
    D.Payable := by
  refine ⟨fee,?_⟩
  intro T A _ _ groups dis _ branches avoid
  have many (P) (hP : P ∈ T) : 2 ≤ (A P).card := (groups P hP).1
  have sub (P) (hP : P ∈ T) : A P ⊆ Γ :=
    fun _ ha => (mem_sdiff.mp ((groups P hP).2.1 ha)).1
  have inc (P) (hP : P ∈ T) (a) (ha : a ∈ A P) : openAt s a P :=
    allow a P ((groups P hP).2.2 a ha).2
  let E := retained hm many sub inc dis
  exact ⟨E.mixed,strategy E full branches avoid test⟩

variable {seed : Finset K} {price : ℕ → ℕ → ℕ} {S : Finset Jets}

theorem early_linear (hm : Part19.Messages6979 w Γ s)
    (hf : f ∈ H.factors) (hb : (shape4 f).b ≤ 1) :
    (incident Γ seed s f).card ≤ 8 :=
  Proof05.linear_fibre hm (fun _ ha => (mem_sdiff.mp (mem_filter.mp ha).1).1)
    (H.irr f hf) hb (H.top f hf).1 (fun _ ha => (mem_filter.mp ha).2)

theorem deleted_linear (hm : Part19.Messages6979 w Γ s) (hi : Irreducible f)
    (hb : (shape4 f).b ≤ 1) (ht : 0 < (shape4 f).t) (T : Finset Surface) :
    (removed H Γ s f T).card ≤ deletionCap w f := by
  have h : (removed H Γ s f T).card ≤ 8 :=
    Proof05.linear_fibre hm (fun _ ha => (mem_filter.mp ha).1) hi hb ht
      (fun _ ha => (mem_filter.mp ha).2.1.2)
  have hpos : 1 ≤ (shape4 f).b := one_le_totalDegree_of_irreducible hi
  apply h.trans
  unfold deletionCap baseCap
  omega

def payments (hp : Point Γ s R) (hs : RadicalFactors (Part21.generic R) S)
    (hseed : seed.card ≤ 59600)
    (early : ∀ f ∈ H.factors, (incident Γ seed s f).card ≤ price (shape4 f).b (shape4 f).j)
    (merge : ∀ x y u v, H.state x y → H.state u v → H.state (x+u) (y+v) →
      price x y + price u v ≤ price (x+u) (y+v))
    (L : Jets → Finset Surface) (lists : ∀ f ∈ S, ListFor H Γ s f (L f))
    (cost : ∀ f ∈ S, (removed H Γ s f (L f)).card ≤ deletionCap w f) :
    LocalPayments Γ s H S where
  seed := seed
  seed_bound := hseed
  price := price
  early_cost := early
  merge := merge
  base := baseCap
  extra := Proof05.plus95 w
  base_rate f _ := Proof05.base_rate f
  extra_rate f _ _ := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  deleted f := removed H Γ s f (L f)
  del_cost := cost
  primes := L
  count f hf := ((lists f hf).spec (hs.1 f hf)
    (point_factor_box hp ((dvd_prod_of_mem (fun g : Jets => g) hf).trans hs.2.2.1))).1
  allowed _ := openAt s
  assign f _ a ha _ avoid hit out := ListFor.cover _ ha ⟨avoid,hit⟩ out

/-- There is no assumption about any retained bins, lifts or charts
in the data to be supplied to this construction. -/
theorem assemble (hm : Part19.Messages6979 w Γ s) (good : Part21.Good w Γ s)
    (hp : Point Γ s R) (full : H.Full) (hs : RadicalFactors (Part21.generic R) S)
    (hc : ∀ a ∈ Γ, ∃ f ∈ S, f ∈ mark s a)
    (hseed : seed.card ≤ 59600)
    (early : ∀ f ∈ H.factors, (incident Γ seed s f).card ≤ price (shape4 f).b (shape4 f).j)
    (merge : ∀ x y u v, H.state x y → H.state u v → H.state (x+u) (y+v) →
      price x y + price u v ≤ price (x+u) (y+v))
    (fee : price (shape4 H.product).b (shape4 H.product).j ≤ Part27.combinedBudget)
    (test : Tariff (shape4 H.product)
      (Part27.combinedBudget-price (shape4 H.product).b (shape4 H.product).j))
    (cost : ∀ f ∈ S, ∀ T, ListFor H Γ s f T → (removed H Γ s f T).card ≤ deletionCap w f) :
    ∃ D : Removal w Γ s R, D.Payable ∧ D.head = H ∧ D.candidates.card ≤ 12563142 ∧
      ∀ P ∈ D.candidates, P.IsPrime ∧ P.height = 2 ∧ Part21.generic R ∈ P ∧
        ∃ «Z», Proof06.Lift P «Z» := by
  obtain ⟨L,lists,count,spec,_⟩ := native_lists good hp full hs hc
  let D := payments hp hs hseed early merge L lists (fun f hf => cost _ hf _ (lists f hf))
  refine ⟨D.assemble hs hc,payable hm _ full ?_ fee test,rfl,count,spec⟩
  rintro a P ⟨_,_,_,_,hop⟩
  exact hop

end Assembly

section Sections

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Part23 (four delta)
open Proof04 (pol4)
open Part26 (q0)
open Part25 (lowLambda)

variable {b j «X» «Y» : ℕ} {Δ : Finset K} {t u : ℚ}

abbrev ray (b j : ℕ) : Part23.Caps 2 := ![b,j]
abbrev Positive (b j : ℕ) := ∀ i, 0 < ray b j i

theorem positive (hb : 0 < b) (hj : 0 < j) : Positive b j := by
  intro i
  fin_cases i
  · exact hb
  · exact hj

abbrev slices (hv : Positive b j) := four.along GenericField (ray b j) hv

def size (hv : Positive b j) (P : Surface) := delta (slices hv) P 2

def polar (b j : ℕ) (f : Jets) («X» «Y» : ℕ) :=
  pol4 (ray b j) (ray (shape4 f).b (shape4 f).j) (ray «X» «Y»)

def FiniteSize (hv : Positive b j) (P : Surface) :=
  ∃ z, Part23.Upper (slices hv) P 2 z

theorem FiniteSize.nonneg {hv : Positive b j} (h : FiniteSize hv P) :
    0 ≤ size hv P := by
  obtain ⟨_,h⟩ := h
  exact h.delta_nonneg

/-- The surface mass used for a cut is the same real Hilbert coefficient
as in the mixed upper estimate. No rational approximation is assumed. -/
theorem pair_size (hv : Positive b j) (pair : Proof06.Pair f q)
    (hb : (shape4 q).b ≤ «X») (hj : (shape4 q).j ≤ «Y») :
    (∀ P ∈ components f q, FiniteSize hv P) ∧
    ∑ P ∈ components f q, (mult f q P : ℝ) * size hv P ≤ polar b j f «X» «Y» := by
  have outside : q ∉ Ideal.span {f} :=
    fun hm => pair.irred.not_isUnit (pair.proper (dvd_refl _) (Ideal.mem_span_singleton.mp hm))
  have ha : q ∈ four.box GenericField (ray «X» «Y») := by
    apply four.mem_box.mpr
    intro i
    fin_cases i
    · exact (shape4_b_eq q).ge.trans hb
    · exact hj
  have up := Proof04.four_upper hv pair.irred.prime outside ha
  rw [Part23.pairIdeal_eq] at up
  have he : Proof04.deg f = (shape4 f).b := (shape4_b_eq f).symm
  rw [he] at up
  exact ⟨fun P hP => ⟨_,up.of_le (Ideal.mem_minimalPrimesFinset.mp hP).le⟩,
    Part23.prime_budget _ _ _ (fun _ hP => Ideal.mem_minimalPrimesFinset.mp hP) up⟩

theorem pair_bill (hv : Positive b j) (pair : Proof06.Pair f q)
    (hb : (shape4 q).b ≤ «X») (hj : (shape4 q).j ≤ «Y»)
    (A : Surface → Finset K) {rate : ℝ} (hr : 0 ≤ rate)
    (price : ∀ P, (Ideal.span {f,q}).IsMinimalPrime P → FiniteSize hv P →
      (A P).Nonempty → ((A P).card : ℝ) ≤ rate * ((mult f q P : ℝ) * size hv P)) :
    (((components f q).biUnion A).card : ℝ) ≤ rate * polar b j f «X» «Y» := by
  obtain ⟨finite,upper⟩ := pair_size hv pair hb hj
  calc
    _ ≤ ∑ P ∈ components f q, ((A P).card : ℝ) := by
      exact_mod_cast (show ((components f q).biUnion A).card ≤ ∑ P ∈ components f q, (A P).card from card_biUnion_le)
    _ ≤ rate * (∑ P ∈ components f q, (mult f q P : ℝ) * size hv P) := by
      rw [mul_sum]
      refine sum_le_sum fun P hP => ?_
      rcases (A P).eq_empty_or_nonempty with he | hn
      · rw [he,card_empty,Nat.cast_zero]
        exact mul_nonneg hr (mul_nonneg (Nat.cast_nonneg _) (finite P hP).nonneg)
      exact price _ (Ideal.mem_minimalPrimesFinset.mp hP) (finite P hP) hn
    _ ≤ _ := mul_le_mul_of_nonneg_left upper hr

def curveMass (hv : Positive b j) (P : Surface) (x : Jets) :=
  let I := P ⊔ Ideal.span {x}
  ∑ C ∈ I.minimalPrimesFinset, (cycleWeight I C : ℝ) * delta (slices hv) C 1

/-- Clear the two slope denominators with their product. The numerator is
the *larger* of two integer products, with no ceiling loss. -/
theorem curve_mass {x : Jets} {c : ℚ} (hv : Positive b j)
    (hp : P.IsPrime) (fin : FiniteSize hv P) (hx : x ∉ P)
    (pos : 0 < x.totalDegree) (fit : Part25.FitsSlope x b j c) :
    curveMass hv P x ≤ (c : ℝ) * size hv P := by
  let d := weightedTotalDegree (1 : Fin 4 → ℕ) x
  let i := weightedTotalDegree Fin.val x
  let p := max (d*j) (i*b)
  have hb : 0 < b := hv 0
  have hj : 0 < j := hv 1
  have hq : 0 < b*j := Nat.mul_pos hb hj
  have hd : d*j ≤ p := le_max_left _ _
  have hi : i*b ≤ p := le_max_right _ _
  have hp' : 0 < p := lt_of_lt_of_le
    (Nat.mul_pos (by simpa only [d,MvPolynomial.weightedTotalDegree_one] using pos) hj) hd
  have scale : (b*j) • four.degrees x ≤ p • ray b j := by
    intro l
    simp only [Pi.smul_apply,nsmul_eq_mul]
    fin_cases l
    · change b*j*d ≤ p*b
      exact le_trans (le_of_eq (by ring : b*j*d = d*j*b)) (Nat.mul_le_mul_right b hd)
    · change b*j*i ≤ p*j
      exact le_trans (le_of_eq (by ring : b*j*i = i*b*j)) (Nat.mul_le_mul_right j hi)
  have ratio : (p : ℚ) / ↑(b*j) ≤ c := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hq : (0 : ℚ) < ↑(b*j))).mpr
    rw [Nat.cast_mul]
    unfold p
    rw [Nat.cast_max,Nat.cast_mul,Nat.cast_mul]
    apply max_le
    · exact (mul_le_mul_of_nonneg_right fit.1 (Nat.cast_nonneg j)).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_right fit.2 (Nat.cast_nonneg b)).trans_eq (by ring)
  have ratio' : (p : ℝ) / ↑(b*j) ≤ (c : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr ratio
  obtain ⟨z,upper⟩ := fin
  exact (four.proper_cut_caps hv hp hx (four.mem_box.mpr le_rfl) hp' hq scale
    (P ⊔ Ideal.span {x}).minimalPrimesFinset
    (fun _ h => Ideal.mem_minimalPrimesFinset.mp h) (d := 1) upper).trans
      (mul_le_mul_of_nonneg_right ratio' upper.delta_nonneg)

def Regular (Γ : Finset K) (s : Messages) (g : Jets) (P : Surface) (Δ : Finset K) :=
  Δ ⊆ Γ ∧ g ∈ P ∧ ∀ a ∈ Δ, P ≤ mark s a ∧ pderiv 3 g ∉ mark s a

/-- Remaining one-dimensional estimate at a proper cut. It asks only
for the last site section on curves with their actual local lengths. -/
def LastSite (hv : Positive b j) (s : Messages) (P : Surface) (Δ : Finset K) (l : ℝ) :=
  ∀ x : Jets, x ∉ P → ∀ r : ℕ, 0 < r →
    (∀ a ∈ Δ, x ∈ (mark s a)^r ⊔ P) →
    (r : ℝ)*Δ.card ≤ l * curveMass hv P x

theorem cut_payment {l : ℝ} (hv : Positive b j) (hp : P.IsPrime) (fin : FiniteSize hv P)
    (hn : Δ.Nonempty) (on : Regular Γ s g P Δ)
    (h : Proof06.Cut g P Γ s b j t u) (hu : 0 < u) (hl : 0 ≤ l)
    (site : LastSite hv s P Δ l) :
    (Δ.card : ℝ) ≤ l * (t : ℝ) / (u : ℝ) * size hv P := by
  obtain ⟨x,r,c,hx,hr,_,fit,rate,contact⟩ := h
  have meet (a) (ha : a ∈ Δ) : x ∈ (mark s a)^r ⊔ P := by
    obtain ⟨hm,hsep⟩ := on.2.2 a ha
    have hf := factorial (hm on.2.1) hsep
    rw [mark_eq] at hm ⊢
    exact contact a (on.1 ha) hm hf
  have pos : 0 < x.totalDegree := by
    obtain ⟨a,ha⟩ := hn
    have hm : x ∈ mark s a := (sup_le
      (Ideal.pow_le_self (show r ≠ 0 from hr.ne')) (on.2.2 a ha).1) (meet a ha)
    by_contra! hzero
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hzero)
    have hne : x.coeff 0 ≠ 0 := fun hz => hx (by rw [hc,hz,map_zero]; exact P.zero_mem)
    have unit : IsUnit x := by rw [hc]; exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
    exact (mark_prime s a).ne_top ((mark s a).eq_top_of_isUnit_mem hm unit)
  have mass := curve_mass hv hp fin hx pos fit
  have marks := (site x hx r hr meet).trans (mul_le_mul_of_nonneg_left mass hl)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have rate' : (u : ℝ)*c ≤ (t : ℝ)*r := by exact_mod_cast rate
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hu').mpr
  apply le_of_mul_le_mul_left _ hr'
  calc
    _ = (u : ℝ) * (r * (Δ.card : ℝ)) := by ring
    _ ≤ (u : ℝ) * (l * ((c : ℝ) * size hv P)) := mul_le_mul_of_nonneg_left marks hu'.le
    _ = (l * size hv P) * ((u : ℝ)*c) := by ring
    _ ≤ (l * size hv P) * ((t : ℝ)*r) := mul_le_mul_of_nonneg_left rate'
      (mul_nonneg hl fin.nonneg)
    _ = _ := by ring

end Sections

section Cases

open Part26 (q0)
open Part25 (lowLambda)
variable {b j : ℕ} {Δ : Finset K} {l : ℝ} {t u : ℚ}

/-- The same native equation of the secondary cut works for all marks of
a rejected stable component, independently of the representative. -/
theorem secondary_of_rejection (hi : Irreducible g) (hg : g ∈ P)
    (box : InBox (shape4 g) ⟨386,168,51⟩) (hP : P ≤ mark s a)
    (hs : pderiv 3 g ∉ mark s a) (st : Proof06.Stable (flow g) P)
    (surv : Proof06.Survivor (Part21.U w) P) (reject : ¬ kept w s a P)
    {F : Row 4} (hF : Proof05.Represents g F) : Proof06.secondary P F s a := by
  obtain ⟨G,hG,_,reg,hc⟩ :=
    (survive_or_continue hi hg box hP hs st surv).resolve_left reject
  have mF : toGen F ∈ P := hF.mem hg
  have mG : toGen G ∈ P := hG.mem hg
  have sF : toGen (separant F) ∉ Proof06.point s a := by
    obtain ⟨v,hv,eq⟩ := hF.eq
    change toGen F = MvPolynomial.C v * g at eq
    rw [Proof06.sep_native,eq,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,
      zero_mul,zero_add,← mark_eq]
    exact fun h => hs ((Ideal.unit_mul_mem_iff_mem _
      ((isUnit_iff_ne_zero.mpr hv).map MvPolynomial.C)).mp h)
  have sG : toGen (separant G) ∉ Proof06.point s a :=
    fun h => reg ((Proof06.native_mark_row _ _).mp h)
  have pm : P ≤ Proof06.point s a := by rwa [← mark_eq]
  have stableG := Proof06.transfer_stable surv.prime st (fun h => hs (hP h)) mG
  obtain ⟨«Z»,lift,eq,_⟩ := surv
  subst «Z»
  rcases hc with h | ⟨C,cut,hit⟩
  · exact Or.inl ((Proof06.test_transfer lift.native_prime mG mF
      (fun h => sG (pm h)) (fun h => sF (pm h)) stableG).mpr ((lift.row_mem _).mp h))
  exact Proof06.secondary_transfer lift rfl mF mG pm sF sG stableG cut hit

/-- The two remaining local counts on one open. The second one applies
only to the stable component or its stable membership curves. -/
structure LocalCounts (hv : Positive b j) (w : Word) (s : Messages) (P : Surface)
    (g : Jets) (Δ : Finset K) (l : ℝ) (long : Prop) : Prop where
  site : LastSite hv s P Δ l
  continued : long → Proof06.Stable (flow g) P → Proof06.Survivor (Part21.U w) P →
    ∀ F, Proof05.Represents g F → (∀ a ∈ Δ, Proof06.secondary P F s a) →
    (Δ.card : ℝ) ≤ l * 8 * size hv P

theorem price_piece (hv : Positive b j) {long : Prop}
    (hp : P.IsPrime) (fin : FiniteSize hv P) (hi : Irreducible g)
    (box : InBox (shape4 g) ⟨386,168,51⟩) (hn : Δ.Nonempty)
    (on : Regular Γ s g P Δ) (reject : ∀ a ∈ Δ, ¬ kept w s a P)
    (cost : LocalCounts hv w s P g Δ l long)
    (hl : 0 ≤ l) (hu : 0 < u) (bound : long → u * 8 ≤ t)
    (alt : Proof06.Cut g P Γ s b j t u ∨
      (long ∧ Proof06.Stable (flow g) P ∧ Proof06.Survivor (Part21.U w) P)) :
    (Δ.card : ℝ) ≤ l * (t : ℝ) / (u : ℝ) * size hv P := by
  rcases alt with cut | ⟨large,st,surv⟩
  · exact cut_payment hv hp fin hn on cut hu hl cost.site
  obtain ⟨F,hF⟩ := Proof05.representative hi
  have secondary (a) (ha : a ∈ Δ) : Proof06.secondary P F s a :=
    secondary_of_rejection hi on.2.1 box (on.2.2 a ha).1 (on.2.2 a ha).2 st surv
      (reject a ha) hF
  apply (cost.continued large st surv F hF secondary).trans
  have bo : (u : ℝ)*8 ≤ (t : ℝ) := by exact_mod_cast bound large
  apply mul_le_mul_of_nonneg_right _ fin.nonneg
  apply (le_div_iff₀ (by exact_mod_cast hu : (0 : ℝ) < u)).mpr
  exact (le_of_eq (by ring : l*8*(u : ℝ) = l*((u : ℝ)*8))).trans (mul_le_mul_of_nonneg_left bo hl)

def piece (w : Word) (Γ : Finset K) (s : Messages) (g : Jets) (P : Surface) :=
  Γ.filter fun a => P ≤ mark s a ∧ pderiv 3 g ∉ mark s a ∧ ¬ kept w s a P

theorem piece_regular (hg : g ∈ P) :
    Regular Γ s g P (piece w Γ s g P) ∧
    ∀ a ∈ piece w Γ s g P, ¬ kept w s a P := by
  refine ⟨⟨filter_subset _ _,hg,?_⟩,fun _ ha => (mem_filter.mp ha).2.2.2⟩
  intro a ha
  exact ⟨(mem_filter.mp ha).2.1,(mem_filter.mp ha).2.2.1⟩

def predecessor (f : Jets) (P M : Surface) : Prop :=
  ∃ r : ℕ, (∀ i ≤ r, (pderiv 3)^[i] f ∈ P) ∧ (pderiv 3)^[r+1] f ∉ M

def singularPiece (w : Word) (Γ : Finset K) (s : Messages) (f : Jets) (P : Surface) :=
  Γ.filter fun a => P ≤ mark s a ∧ predecessor f P (mark s a) ∧ ¬ kept w s a P

def boundary (Γ : Finset K) (s : Messages) (f : Jets) :=
  Γ.filter fun a => f ∈ mark s a ∧ pderiv 3 f ∈ mark s a ∧
    ¬ ∃ P ∈ components f (pderiv 3 f), P ≤ mark s a ∧ predecessor f P (mark s a)

theorem top_cover (he : 5 ≤ delay w f) (hq : Proof06.RegularPair f q Γ s (delay w f)) :
    removed H Γ s f (components f q ∪ components f (pderiv 3 f)) ⊆
      (components f q).biUnion (piece w Γ s f) ∪
        (components f (pderiv 3 f)).biUnion (singularPiece w Γ s f) ∪ boundary Γ s f := by
  intro a ha
  obtain ⟨hγ,⟨_,hm⟩,out⟩ := mem_filter.mp ha
  by_cases hsep : pderiv 3 f ∈ mark s a
  · by_cases h : ∃ P ∈ components f (pderiv 3 f), P ≤ mark s a ∧ predecessor f P (mark s a)
    · obtain ⟨P,hP,pm,hpre⟩ := h
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨P,hP,
        mem_filter.mpr ⟨hγ,pm,hpre,fun hk => out ⟨P,mem_union_right _ hP,hk⟩⟩⟩))
    refine mem_union_right _ ?_
    simp only [boundary,mem_filter]
    exact ⟨hγ,hm,hsep,h⟩
  have hit : ∃ P ∈ components f q, P ≤ mark s a ∧ pderiv 3 f ∉ P := by
    rw [mark_eq] at hm hsep ⊢
    exact hq.select (by omega) hγ hm hsep
  obtain ⟨P,hP,pm,_⟩ := hit
  exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨P,hP,
    mem_filter.mpr ⟨hγ,pm,hsep,fun hk => out ⟨P,mem_union_left _ hP,hk⟩⟩⟩))

theorem graph_cover {F : Row 4} (hF : Proof05.Represents f F) (cov : OnGraph Γ s F g) :
    removed H Γ s f (components g f) ⊆
      (components f g).biUnion (piece w Γ s g) ∪ lowerBoundary Γ s F := by
  intro a ha
  obtain ⟨hγ,⟨_,hm⟩,out⟩ := mem_filter.mp ha
  have hit := Proof05.row_mem.mp (hF.mem hm)
  by_cases h : atJet (separant (partialFlow F)) (extend (s a)) = 0
  · exact mem_union_right _ (mem_filter.mpr ⟨hγ,hit,h⟩)
  obtain ⟨hg,hs⟩ := cov a hγ hit h
  obtain ⟨P,hP,pm⟩ := select_pair (mark_prime s a) hm hg
  have rev : P ∈ components g f := by rw [components,Set.pair_comm]; exact hP
  exact mem_union_left _ (mem_biUnion.mpr ⟨P,hP,
    mem_filter.mpr ⟨hγ,pm,hs,fun hk => out ⟨P,rev,hk⟩⟩⟩)

structure Pre (f g : Jets) (P : Surface) : Prop where
  pair : Proof06.Pair g f
  other : (Ideal.span {g,f}).IsMinimalPrime P
  openChart : pderiv 3 g ∉ P
  box : InBox (shape4 g) ⟨386,168,51⟩
  fit : Proof06.Slope g (shape4 f).b (shape4 f).j
  eq : ∃ r : ℕ, 1 ≤ r ∧ (∀ k ≤ r, (pderiv 3)^[k] f ∈ P) ∧
    g ∣ (pderiv 3)^[r] f ∧ (pderiv 3)^[r+1] f ∉ P

theorem singular_open (hi : Irreducible f) (box : InBox (shape4 f) ⟨386,167,51⟩)
    (ht : 0 < (shape4 f).t) (hP : (Ideal.span {f,pderiv 3 f}).IsMinimalPrime P)
    (hn : (singularPiece w Γ s f P).Nonempty) :
    ∃ g, Pre f g P ∧ Regular Γ s g P (singularPiece w Γ s f P) := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨_,pm,⟨k,_,out⟩,_⟩ := mem_filter.mp ha
  rcases Proof06.singular_charts (slope hi box ht) hi ht hP with all |
    ⟨r,g,v,hr,prev,eq,hg,_,hout,hsep,reg,wg,alt,other⟩
  · exact (out (pm (all (k+1)))).elim
  have hd : g ∣ (pderiv 3)^[r] f := ⟨v,eq⟩
  have hne : (pderiv 3)^[r] f ≠ 0 := by
    intro hz
    apply hout
    rw [Function.iterate_succ_apply',hz,map_zero]
    exact P.zero_mem
  have low (i : ℕ) : ((pderiv 3)^[i] f).degreeOf 3 ≤ f.degreeOf 3 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (MvPolynomial.degreeOf_pderiv_le_sub_one 3 _).trans ((Nat.sub_le _ _).trans ih)
  have small : InBox (shape4 g) ⟨386,168,51⟩ :=
    ⟨(shape4_b_eq g).le.trans (wg.total.trans box.1),
      wg.index.trans (Nat.succ_le_succ box.2.1),
      (Proof05.box_dvd hne hd).2.2.trans ((low r).trans box.2.2)⟩
  refine ⟨g,⟨alt,other,hsep,small,wg,r,hr,prev,hd,hout⟩,filter_subset _ _,hg,?_⟩
  intro a ha
  obtain ⟨_,hpm,⟨i,pre,hout'⟩,_⟩ := mem_filter.mp ha
  have he : i = r := by
    apply le_antisymm
    · exact le_of_not_gt fun lt => hout (pre (r+1) lt)
    · exact le_of_not_gt fun lt => hout' (hpm (prev (i+1) lt))
  subst i
  exact ⟨hpm,(reg _ hpm hout').1⟩

end Cases

section Bounds

open Part26 (q0)
open Part25 (lowLambda)
open Proof05 (deletionCap)
open Proof04 (pol4)

def lam : ℝ := lowLambda
theorem lam_pos : 0 < lam := by unfold lam lowLambda; positivity

def L (b j : ℕ) : ℝ := q0 b j

theorem L_lower (hi : Irreducible f) (box : InBox (shape4 f) ⟨386,167,51⟩) :
    83 ≤ L (shape4 f).b (shape4 f).j := by
  unfold L
  exact_mod_cast Part26.q0_lower
    (show 0 < (shape4 f).b from one_le_totalDegree_of_irreducible hi) box.1 (shape4 f).j

def ordinary (b : ℕ) := (b : ℝ)^2 * (2*lam+1)
def topBoundary (b : ℕ) := ((b : ℝ)^2-1)*ordinary b
def lowBoundary (b : ℕ) := (max 1 (b-1) : ℕ) * ordinary b

def regularCost (b j e : ℕ) :=
  2*lam*(L b j+2)/((e : ℝ)-1) * pol4 (ray b (j+1)) (ray b j) (ray 32160 13920)

def singularCost (b j : ℕ) :=
  2*lam*L b j/4 * pol4 (ray b (j+1)) (ray b j) (ray (b-1) (j-3))

def graphCost (b j : ℕ) :=
  lam*L b j/4 * pol4 (ray b j) (ray b j) (ray b (j+1))

def regularLabels (w : Word) (Γ : Finset K) (s : Messages) (f q : Jets) :=
  (components f q).biUnion (piece w Γ s f)
def singularLabels (w : Word) (Γ : Finset K) (s : Messages) (f : Jets) :=
  (components f (pderiv 3 f)).biUnion (singularPiece w Γ s f)

/-- Delay and length here refer to the generator chosen by attainment.
In the long case the continued estimate is only needed from length three. -/
theorem regular_bill (good : Part21.Good w Γ s) (hi : Irreducible f)
    (box : InBox (shape4 f) ⟨386,167,51⟩) (ht : 0 < (shape4 f).t)
    (he : 5 ≤ delay w f) (hq : Proof06.RegularPair f q Γ s (delay w f))
    (counts : ∀ (hv : Positive (shape4 f).b ((shape4 f).j+1)) (P : Surface),
      (Ideal.span {f,q}).IsMinimalPrime P → FiniteSize hv P →
      (piece w Γ s f P).Nonempty → pderiv 3 f ∉ P →
      LocalCounts hv w s P f (piece w Γ s f P) (2*lam)
        (delay w f < 2*mult f q P ∧ 3 ≤ mult f q P)) :
    ((regularLabels w Γ s f q).card : ℝ) ≤
      regularCost (shape4 f).b (shape4 f).j (delay w f) := by
  have sl := slope hi box ht
  have hv := positive sl.pos (Nat.succ_pos (shape4 f).j)
  have hq' : 83 ≤ L (shape4 f).b (shape4 f).j := L_lower hi box
  have ho : 0 < (delay w f : ℚ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < delay w f by omega))
  have ho' : 0 < (delay w f : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < delay w f by omega))
  have hl : 0 ≤ 2*lam := mul_nonneg (by norm_num) lam_pos.le
  have ha : 0 ≤ L (shape4 f).b (shape4 f).j + 2 := by linarith only [hq']
  refine pair_bill («X» := 32160) («Y» := 13920) hv hq.toPair hq.box.1 hq.box.2.1
    (piece w Γ s f) (div_nonneg (mul_nonneg hl ha) ho'.le) ?_
  intro P hm fin hn
  have hf : f ∈ P := hm.le (Ideal.subset_span (by simp))
  obtain ⟨on,reject⟩ := piece_regular (w := w) (Γ := Γ) (s := s) hf
  obtain ⟨a,ha'⟩ := hn
  have hs : pderiv 3 f ∉ P := fun h => (on.2.2 a ha').2 ((on.2.2 a ha').1 h)
  have hcut := (source good).regular hq.toPair sl hq.box he hq.contact hm hs
  have bound (large : delay w f < 2*mult f q P ∧ 3 ≤ mult f q P) :
      ((delay w f : ℚ)-1)*8 ≤
        (q0 (shape4 f).b (shape4 f).j+2)*mult f q P := by
    have e : (delay w f : ℚ) < 2*mult f q P := by exact_mod_cast large.1
    have z := Part26.q0_lower sl.pos sl.cap (shape4 f).j
    linarith only [e, mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (mult f q P)),
      (Nat.cast_nonneg (α := ℚ) (mult f q P))]
  have pay := price_piece hv hm.isPrime fin hi
    ⟨box.1,box.2.1.trans (by decide : 167 ≤ 168),box.2.2⟩ ⟨a,ha'⟩ on reject
      (counts hv P hm fin ⟨a,ha'⟩ hs) hl ho bound
      (hcut.imp id (fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩))
  apply pay.trans_eq
  unfold L
  push_cast
  ring

theorem singular_bill (good : Part21.Good w Γ s) (hi : Irreducible f)
    (box : InBox (shape4 f) ⟨386,167,51⟩) (ht : 0 < (shape4 f).t)
    (counts : ∀ (hv : Positive (shape4 f).b ((shape4 f).j+1)) (P : Surface),
      (Ideal.span {f,pderiv 3 f}).IsMinimalPrime P → FiniteSize hv P →
      (singularPiece w Γ s f P).Nonempty → ∀ g, Pre f g P →
      Regular Γ s g P (singularPiece w Γ s f P) →
      LocalCounts hv w s P g (singularPiece w Γ s f P) (2*lam) True) :
    ((singularLabels w Γ s f).card : ℝ) ≤ singularCost (shape4 f).b (shape4 f).j := by
  have sl := slope hi box ht
  have hv := positive sl.pos (Nat.succ_pos (shape4 f).j)
  obtain ⟨pair,bd,jd⟩ := sl.pair_derivative hi ht
  have hl : 0 ≤ 2*lam := mul_nonneg (by norm_num) lam_pos.le
  have hx : 0 ≤ L (shape4 f).b (shape4 f).j :=
    (by norm_num : (0 : ℝ) ≤ 83).trans (L_lower hi box)
  refine pair_bill («X» := (shape4 f).b-1) («Y» := (shape4 f).j-3) hv pair bd jd
    (singularPiece w Γ s f) (div_nonneg (mul_nonneg hl hx) (by norm_num : (0 : ℝ) ≤ 4)) ?_
  intro P hm fin hn
  obtain ⟨g,hg,on⟩ := singular_open hi box ht hm hn
  have reject (a) (ha : a ∈ singularPiece w Γ s f P) : ¬ kept w s a P :=
    (mem_filter.mp ha).2.2.2
  have hcut := (source good).singular sl hg.fit hi ht hm hg.pair hg.other hg.openChart
  have bound (_ : True) :
      (4 : ℚ)*8 ≤ q0 (shape4 f).b (shape4 f).j * mult f (pderiv 3 f) P := by
    have hmul : (1 : ℚ) ≤ mult f (pderiv 3 f) P := by exact_mod_cast pair.positive hm
    have hx' := Part26.q0_lower sl.pos sl.cap (shape4 f).j
    exact (by norm_num : (4 : ℚ)*8 ≤ 83*1).trans
      (mul_le_mul hx' hmul (by norm_num) (by linarith only [hx']))
  have pay := price_piece hv hm.isPrime fin hg.pair.irred hg.box hn on reject
    (counts hv P hm fin hn g hg on) hl (by norm_num : (0 : ℚ) < 4) bound
    (hcut.imp id (fun h => ⟨trivial,h⟩))
  apply pay.trans_eq
  unfold L
  push_cast
  ring

theorem graph_bill (good : Part21.Good w Γ s) (h : Graph f g)
    (counts : ∀ (hv : Positive (shape4 f).b (shape4 f).j) (P : Surface),
      (Ideal.span {g,f}).IsMinimalPrime P → FiniteSize hv P →
      (piece w Γ s g P).Nonempty → pderiv 3 g ∉ P →
      LocalCounts hv w s P g (piece w Γ s g P) lam True) :
    ((regularLabels w Γ s g f).card : ℝ) ≤ graphCost (shape4 f).b (shape4 f).j := by
  have hb : 0 < (shape4 f).b := one_le_totalDegree_of_irreducible h.left
  have hj := h.index
  have hv := positive hb (show 0 < (shape4 f).j by omega)
  have rev : Proof06.Pair f g :=
    ⟨h.left,h.pair.proper.symm,by rw [Nat.mul_comm]; exact h.pair.small⟩
  have hx : 0 ≤ L (shape4 f).b (shape4 f).j :=
    (by norm_num : (0 : ℝ) ≤ 83).trans (L_lower h.left h.small)
  have hr := div_nonneg (mul_nonneg lam_pos.le hx) (by norm_num : (0 : ℝ) ≤ 4)
  unfold regularLabels
  rw [components,Set.pair_comm g f]
  refine pair_bill hv rev h.b h.j (piece w Γ s g) hr ?_
  intro P hm fin hn
  have hmin : (Ideal.span {g,f}).IsMinimalPrime P := by rw [Set.pair_comm]; exact hm
  have hg : g ∈ P := hmin.le (Ideal.subset_span (by simp))
  obtain ⟨on,reject⟩ := piece_regular (w := w) (Γ := Γ) (s := s) hg
  obtain ⟨a,ha⟩ := hn
  have hs : pderiv 3 g ∉ P := fun h' => (on.2.2 a ha).2 ((on.2.2 a ha).1 h')
  have hcut := lower_case good h hmin hs
  have bo (_ : True) : (4 : ℚ)*8 ≤ q0 (shape4 f).b (shape4 f).j :=
    (by norm_num : (4 : ℚ)*8 ≤ 83).trans (Part26.q0_lower hb h.small.1 _)
  have pay := price_piece hv hm.isPrime fin h.chart h.box ⟨a,ha⟩ on reject
    (counts hv P hmin fin ⟨a,ha⟩ hs) lam_pos.le (by norm_num : (0 : ℚ) < 4) bo
    (hcut.imp id (fun h' => ⟨trivial,h'⟩))
  have hmul : (1 : ℝ) ≤ mult f g P := by exact_mod_cast rev.positive hm
  have le' := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left fin.nonneg hmul) hr
  apply le_trans pay
  simpa only [L,show ((4 : ℚ) : ℝ) = 4 by norm_num] using le'

end Bounds

section Deletion

open Proof05 (deletionCap)

def basePrice (x : Shape) := 286230000000000 * (x.b + 36*x.j) / 121
def pointPrice (x : Shape) (e : ℕ) :=
  basePrice x + if e ≤ 89 then 1500000000000000 * (x.b + 5*x.j) / 63 else 0

def pointRange (x : Shape) :=
  1 ≤ x.b ∧ InBox x ⟨386,167,51⟩ ∧ x.j ≤ 2*x.b+x.t ∧ 3*x.t ≤ x.j

/-- Only two numerical evaluations are needed at each positive-top
shape. The actual delay does not occur in this test. -/
def cheapDelay (x : Shape) := max 5 (safe91 x 0)

structure DeleteTable : Prop where
  vertical : ∀ x, pointRange x → x.t = 0 → lowBoundary x.b ≤ (basePrice x : ℝ)
  graph : ∀ x, pointRange x → x.t = 0 → 2 ≤ x.j →
    graphCost x.b x.j + lowBoundary x.b ≤ (basePrice x : ℝ)
  top : ∀ x, pointRange x → 2 ≤ x.b → 0 < x.t →
    ∀ e, e = cheapDelay x ∨ e = max 90 (cheapDelay x) →
    regularCost x.b x.j e + singularCost x.b x.j + topBoundary x.b ≤ (pointPrice x e : ℝ)

theorem regular_antitone (hi : Irreducible f) (box : InBox (shape4 f) ⟨386,167,51⟩)
    (ht : 0 < (shape4 f).t) (hq : Proof06.RegularPair f q Γ s (delay w f))
    {e : ℕ} (he : 5 ≤ e) (hle : e ≤ delay w f) :
    regularCost (shape4 f).b (shape4 f).j (delay w f) ≤ regularCost (shape4 f).b (shape4 f).j e := by
  have sl := slope hi box ht
  have hv := positive sl.pos (Nat.succ_pos (shape4 f).j)
  obtain ⟨fin,bound⟩ := pair_size («X» := 32160) («Y» := 13920) hv hq.toPair hq.box.1 hq.box.2.1
  have pn : 0 ≤ polar (shape4 f).b ((shape4 f).j+1) f 32160 13920 :=
    (sum_nonneg (fun P hP => mul_nonneg (Nat.cast_nonneg _) (fin P hP).nonneg)).trans bound
  have hq' := L_lower hi box
  have hz : 0 ≤ L (shape4 f).b (shape4 f).j + 2 := by linarith only [hq']
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg (by norm_num) lam_pos.le) hz)
    (sub_pos.mpr (by exact_mod_cast (show 1 < e by omega)))
    (sub_le_sub (Nat.cast_le.mpr hle) le_rfl)) pn

/-- Precisely the local inputs at a point factor. The first two fields
concern the missed boundary, the other three the last site and stable
curves. There is no required payment for a factor with no incidence. -/
structure PointCounts (w : Word) (Γ : Finset K) (s : Messages) (f : Jets) : Prop where
  lower : (shape4 f).t = 0 → ∀ F, Proof05.Represents f F →
    ((lowerBoundary Γ s F).card : ℝ) ≤ lowBoundary (shape4 f).b
  missed : 0 < (shape4 f).t → 2 ≤ (shape4 f).b →
    ((boundary Γ s f).card : ℝ) ≤ topBoundary (shape4 f).b
  graph : ∀ F g, Proof05.Represents f F → Graph f g → OnGraph Γ s F g →
    ∀ (hv : Positive (shape4 f).b (shape4 f).j) (P : Surface),
      (Ideal.span {g,f}).IsMinimalPrime P → FiniteSize hv P →
      (piece w Γ s g P).Nonempty → pderiv 3 g ∉ P →
      LocalCounts hv w s P g (piece w Γ s g P) lam True
  regular : 0 < (shape4 f).t → 2 ≤ (shape4 f).b → 5 ≤ delay w f →
    ∀ q, Proof06.RegularPair f q Γ s (delay w f) →
    ∀ (hv : Positive (shape4 f).b ((shape4 f).j+1)) (P : Surface),
      (Ideal.span {f,q}).IsMinimalPrime P → FiniteSize hv P →
      (piece w Γ s f P).Nonempty → pderiv 3 f ∉ P →
      LocalCounts hv w s P f (piece w Γ s f P) (2*lam)
        (delay w f < 2*mult f q P ∧ 3 ≤ mult f q P)
  singular : 0 < (shape4 f).t → 2 ≤ (shape4 f).b →
    ∀ (hv : Positive (shape4 f).b ((shape4 f).j+1)) (P : Surface),
      (Ideal.span {f,pderiv 3 f}).IsMinimalPrime P → FiniteSize hv P →
      (singularPiece w Γ s f P).Nonempty → ∀ g, Pre f g P →
      Regular Γ s g P (singularPiece w Γ s f P) →
      LocalCounts hv w s P g (singularPiece w Γ s f P) (2*lam) True

private theorem union_price {A B : Finset K} {x y : ℝ}
    (ha : (A.card : ℝ) ≤ x) (hb : (B.card : ℝ) ≤ y) : ((A ∪ B).card : ℝ) ≤ x+y :=
  le_trans (by exact_mod_cast card_union_le A B :
    ((A ∪ B).card : ℝ) ≤ A.card + (B.card : ℝ)) (add_le_add ha hb)

theorem deletion (hm : Part19.Messages6979 w Γ s) (good : Part21.Good w Γ s)
    (full : H.Full) (hi : Irreducible f) (box : InBox (shape4 f) ⟨386,167,51⟩)
    (table : DeleteTable) (pay : PointCounts w Γ s f)
    {T : Finset Surface} (lists : ListFor H Γ s f T) :
    (removed H Γ s f T).card ≤ deletionCap w f := by
  have range : pointRange (shape4 f) :=
    ⟨one_le_totalDegree_of_irreducible hi,box,Proof07.index_range f⟩
  have base : basePrice (shape4 f) ≤ deletionCap w f := Nat.le_add_right _ _
  by_cases empty : removed H Γ s f T = ∅
  · rw [empty,card_empty]; exact Nat.zero_le _
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨hγ,hit,_⟩ := mem_filter.mp ha
  cases lists with
  | absent out => exact (out a hγ hit).elim
  | vertical F hF hl cov =>
    have sub : removed H Γ s f ∅ ⊆ lowerBoundary Γ s F :=
      fun b hb => cov b (mem_filter.mp hb).1 (mem_filter.mp hb).2.1
    apply (card_le_card sub).trans
    apply le_trans _ base
    exact_mod_cast (pay.lower hl F hF).trans (table.vertical _ range hl)
  | graph F g hF h cov =>
    apply (card_le_card (graph_cover (H := H) hF cov)).trans
    apply le_trans _ base
    have cost := graph_bill good h (pay.graph F g hF h cov)
    have all := union_price cost (pay.lower h.lower F hF)
    have total := all.trans (table.graph _ range h.lower h.index)
    unfold regularLabels at total
    rw [components,Set.pair_comm g f] at total
    exact_mod_cast total
  | top q ht he hq =>
    by_cases hb : (shape4 f).b ≤ 1
    · exact deleted_linear hm hi hb ht _
    have hb' : 2 ≤ (shape4 f).b := by omega
    have dl : cheapDelay (shape4 f) ≤ delay w f :=
      max_le he (certified_delay full hi ht (fun h => hit.1 ((mark s a).mem_of_dvd h hit.2))
        (Nat.zero_le _))
    let e := if delay w f ≤ 89 then cheapDelay (shape4 f) else max 90 (cheapDelay (shape4 f))
    have he' : 5 ≤ e ∧ e ≤ delay w f ∧
        (e = cheapDelay (shape4 f) ∨ e = max 90 (cheapDelay (shape4 f))) ∧
        pointPrice (shape4 f) e ≤ deletionCap w f := by
      have hmin : 5 ≤ cheapDelay (shape4 f) := le_max_left _ _
      by_cases short : delay w f ≤ 89
      · have hs := dl.trans short
        refine ⟨by simpa [e,short] using hmin,by simpa [e,short] using dl,
          Or.inl (if_pos short),?_⟩
        simp only [pointPrice,e,if_pos short,if_pos hs,deletionCap,Proof05.plus95,Part27.adjust95]
        unfold basePrice Proof05.baseCap Join03.ν
        split_ifs <;> omega
      · have high : 90 ≤ delay w f := by omega
        refine ⟨?_,?_,Or.inr (if_neg short),?_⟩
        · simp only [e,if_neg short]
          omega
        · simpa [e,short] using max_le high dl
        · have big : ¬ max 90 (cheapDelay (shape4 f)) ≤ 89 := by omega
          simp only [pointPrice,e,if_neg short,if_neg big,deletionCap]
          <;> rfl
    have reg := (regular_bill good hi box ht he hq (pay.regular ht hb' he q hq)).trans
      (regular_antitone hi box ht hq he'.1 he'.2.1)
    have sing := singular_bill good hi box ht (pay.singular ht hb')
    have cost := (union_price (union_price reg sing) (pay.missed ht hb')).trans
      (table.top _ range hb' ht e he'.2.2.1)
    have cost := cost.trans (Nat.cast_le.mpr he'.2.2.2)
    apply (card_le_card (top_cover (H := H) he hq)).trans
    exact_mod_cast cost

end Deletion

section Early
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv)
open Proof04 (up rowMap mark3 mark5)
abbrev Three := Part23.Jets GenericField 3

/-- The pointwise conclusion of the two lower banks before multiplying
by the fixed and moving common factors. -/
def OrderAt (n : ℕ) (Γ seed : Finset K) (s : Messages) (r h : Three) : Prop :=
  ∀ a ∈ Γ \ seed, h ∉ mark3 (extend (s a)) → r ∈ mark3 (extend (s a)) ^ n

structure LowerBanks (Γ seed : Finset K) (s : Messages) (r h : Three) : Prop where
  small : seed.card ≤ 59600
  res : r ≠ 0
  common : h ≠ 0
  resTotal : r.totalDegree ≤ largeMax99 regime87.tier
  resIndex : Proof04.idx r ≤ largeIdx99 regime87.tier
  commonTotal : h.totalDegree ≤ smallMax97 regime87.tier
  commonIndex : Proof04.idx h ≤ smallIdx97 regime87.tier
  order : OrderAt contactOrder87 Γ seed s r h

def earlyOpen (Γ seed : Finset K) (s : Messages) (f : Jets) :=
  (incident Γ seed s f).filter fun a => pderiv 3 f ∉ mark s a

def earlyPiece (Γ seed : Finset K) (s : Messages) (f : Jets) (P : Surface) :=
  (Γ \ seed).filter fun a => P ≤ mark s a ∧ predecessor f P (mark s a)

theorem early_cover (Γ seed : Finset K) (s : Messages) (f : Jets) :
    incident Γ seed s f ⊆ earlyOpen Γ seed s f ∪
      (components f (pderiv 3 f)).biUnion (earlyPiece Γ seed s f) ∪ boundary (Γ \ seed) s f := by
  intro a ha
  obtain ⟨hγ,hm⟩ := mem_filter.mp ha
  by_cases hs : pderiv 3 f ∈ mark s a
  · by_cases h : ∃ P ∈ components f (pderiv 3 f), P ≤ mark s a ∧ predecessor f P (mark s a)
    · obtain ⟨P,hP,pm,pre⟩ := h
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨P,hP,
        mem_filter.mpr ⟨hγ,pm,pre⟩⟩))
    refine mem_union_right _ ?_
    simp only [boundary,mem_filter]
    exact ⟨hγ,hm,hs,h⟩
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,hs⟩))

/-- Exact threefold, proper third equation and the incidence through
one of its measured minimal primes at every regular early label. -/
private def EarlyGraphAt (n : ℕ) (A : Finset K) (s : Messages) (F : Row 4) (u : Three) : Prop :=
  let f := rowMap (liftRow F)
  let D := rowMap (totalDeriv F)
  let c := rowMap (liftRow (Proof04.slope F))
  let U := up (up u)
  (∃ (hb : 2 ≤ Proof04.deg (rowMap F)) (hj : 3 ≤ Proof04.idx (rowMap F)),
    Proof04.MixedSizes f D c U hb hj) ∧
  ∀ a ∈ A, atJet F (extend (s a)) = 0 ∧ atJet (Proof04.slope F) (extend (s a)) ≠ 0 ∧
    U ∈ mark5 (extend (s a)) ^ n ∧
    ∃ P ∈ (Proof04.sectionIdeal f D c U).minimalPrimesFinset, P ≤ mark5 (extend (s a))

variable {seed : Finset K} {r h : Three}

def EarlyGraph := EarlyGraphAt contactOrder87

private theorem earlyGraphAux (n : ℕ) (hnn : n = contactOrder87)
    (orders : OrderAt n Γ seed s r h)
    (banks : LowerBanks Γ seed s r h) (hf : f ∈ H.factors)
    (hb : 2 ≤ (shape4 f).b) {F : Row 4} (rep : Proof05.Represents f F) :
    EarlyGraphAt n (earlyOpen Γ seed s f) s F (r * h ^ n) := by
  obtain ⟨W,hn,hW,_⟩ := Part21.deep_generator w
  have hd : f ∣ Part21.generic W := by
    have div : f ∣ H.product := dvd_prod_of_mem (fun g : Jets => g) hf
    exact div.trans ((dvd_pow_self _ (by decide : (269 : ℕ)-14 ≠ 0)).trans (H.early 269 W hW))
  have ht : 0 < F.degreeOf 3 := by
    change 0 < (shape F).t
    rw [rep.shape_eq]
    exact (H.top f hf).1
  have hb' : 2 ≤ Proof04.deg (rowMap F) := by
    change 2 ≤ weightedTotalDegree 1 (Part25.nativeRow F)
    rw [← shape4_b_eq,Proof05.row_shape,rep.shape_eq]
    exact hb
  obtain ⟨sizes,inc⟩ := Proof04.low_intersection rep.irr ht hb'
    (q := Part21.generic W) (Proof05.row_nonzero hn) (rep.dvd.trans hd)
    (columns_fits (Part21.support_spanAt (Part21.generator_mem hW)))
    banks.res banks.common banks.resTotal banks.resIndex banks.commonTotal banks.commonIndex n hnn
  refine ⟨⟨_,_,sizes⟩,?_⟩
  intro a ha
  obtain ⟨hm,sep⟩ := mem_filter.mp ha
  obtain ⟨hγ,mem⟩ := mem_filter.mp hm
  have hit := Proof05.row_mem.mp (rep.mem mem)
  have reg : atJet (separant F) (extend (s a)) ≠ 0 := by
    intro hzero
    obtain ⟨v,hv,eq⟩ := rep.eq
    have m : Part25.nativeRow (separant F) ∈ mark s a := Proof05.row_mem.mpr hzero
    rw [Proof05.row_sep,eq,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,zero_mul,zero_add] at m
    exact sep ((Ideal.unit_mul_mem_iff_mem _
      ((isUnit_iff_ne_zero.mpr hv).map MvPolynomial.C)).mp m)
  have reg' : atJet (Proof04.slope F) (extend (s a)) ≠ 0 := by
    have cast : ((3+1 : ℕ) : Polynomial Geom) ≠ 0 :=
      fun he => (by decide : ¬ K1.p ∣ (3+1)) ((CharP.cast_eq_zero_iff _ K1.p _).mp he)
    unfold Proof04.slope atJet
    rw [map_mul,MvPolynomial.eval_C]
    exact mul_ne_zero cast reg
  refine ⟨hit,reg',?_⟩
  exact inc _ hit reg' (orders a hγ)

theorem early_graph (banks : LowerBanks Γ seed s r h) (hf : f ∈ H.factors)
    (hb : 2 ≤ (shape4 f).b) {F : Row 4} (rep : Proof05.Represents f F) :
    EarlyGraph (earlyOpen Γ seed s f) s F (Proof04.lowerProduct r h) := by
  exact earlyGraphAux (Γ := Γ) (s := s) (seed := seed) (r := r) (h := h) contactOrder87 rfl banks.order banks hf hb rep

/-- The first branch uses the fixed coefficient from the head price table.
The contact order enters the second branch through Proof04.Rmax91. -/
def rho : ℝ := (262144-133499 : ℝ) / (179516-133499)
def earlyRegularCost (b j : ℕ) :=
  let d : ℝ := 133500
  let z := Proof04.Zmax91 b j
  max (z*73*d^2)
    (Proof04.Rmax91 b j * (d+4875)*(d+8336) +
      z*d*(lam^2/4876))

def earlyCost (b j : ℕ) :=
  earlyRegularCost b j + 3*lam^2*Proof04.Y b j + topBoundary b

structure EarlyCounts (Γ seed : Finset K) (s : Messages) (f : Jets) (u : Three) : Prop where
  openPart : ∀ F, Proof05.Represents f F → TrueWeightLE F 33759987 →
    TrueWeightLE F (K1.p-1) → EarlyGraph (earlyOpen Γ seed s f) s F u →
    ((earlyOpen Γ seed s f).card : ℝ) ≤ earlyRegularCost (shape4 f).b (shape4 f).j
  singular : ∀ (hv : Positive (shape4 f).b ((shape4 f).j+1)) P,
    (Ideal.span {f,pderiv 3 f}).IsMinimalPrime P → FiniteSize hv P →
    (earlyPiece Γ seed s f P).Nonempty →
    ((earlyPiece Γ seed s f P).card : ℝ) ≤
      3*lam^2*((mult f (pderiv 3 f) P : ℝ)*size hv P)
  missed : ((boundary (Γ \ seed) s f).card : ℝ) ≤ topBoundary (shape4 f).b

theorem head_box (hf : f ∈ H.factors) : InBox (shape4 f) ⟨386,167,51⟩ := by
  have wt := (single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) hf).trans H.weight_le
  have ht := (Proof07.index_range f).2
  unfold ν at wt
  change (shape4 f).b ≤ 386 ∧ (shape4 f).j ≤ 167 ∧ (shape4 f).t ≤ 51
  omega

theorem early_bill (banks : LowerBanks Γ seed s r h) (hf : f ∈ H.factors)
    (hb : 2 ≤ (shape4 f).b) (pay : EarlyCounts Γ seed s f (Proof04.lowerProduct r h)) :
    ((incident Γ seed s f).card : ℝ) ≤ earlyCost (shape4 f).b (shape4 f).j := by
  obtain ⟨F,rep,_,light,light',_⟩ := early_row hf
  have reg := pay.openPart F rep light light' (early_graph banks hf hb rep)
  have sl := slope (H.irr f hf) (head_box hf) (H.top f hf).1
  have hv := positive sl.pos (Nat.succ_pos (shape4 f).j)
  obtain ⟨pair,bd,jd⟩ := sl.pair_derivative (H.irr f hf) (H.top f hf).1
  have sing := pair_bill («X» := (shape4 f).b-1) («Y» := (shape4 f).j-3) hv pair bd jd
    (earlyPiece Γ seed s f) (by positivity : 0 ≤ 3*lam^2) (pay.singular hv)
  have sub : ((incident Γ seed s f).card : ℝ) ≤
      ((earlyOpen Γ seed s f ∪ (components f (pderiv 3 f)).biUnion (earlyPiece Γ seed s f) ∪
        boundary (Γ \ seed) s f).card : ℝ) := by
    exact_mod_cast card_le_card (early_cover Γ seed s f)
  exact sub.trans (union_price (union_price reg sing) pay.missed)

end Early

section Conclusion

/-- The shape table does not quantify over ideals, labels or message maps. -/
def shortShape (x : Shape) : Prop :=
  Feasible x.b x.j ∧ x.b+5*x.j ≤ 80 ∧ x.j ≤ 2*x.b+x.t ∧ 3*x.t ≤ x.j ∧
    (x.b = 0 ∧ x.j = 0 ∧ x.t = 0 ∨ 1 ≤ x.b ∧ 1 ≤ x.t)

structure HeadTable (price : ℕ → ℕ → ℕ) : Prop where
  linear : ∀ x, shortShape x → x.b = 1 → 8 ≤ price x.b x.j
  single : ∀ x, shortShape x → 2 ≤ x.b → earlyCost x.b x.j < (price x.b x.j : ℝ) + 1
  merge : ∀ a b c, shortShape a → shortShape b → shortShape c →
    a.b+b.b = c.b → a.j+b.j = c.j →
      price a.b a.j + price b.b b.j ≤ price c.b c.j
  cap : ∀ x, shortShape x → price x.b x.j ≤ Part27.combinedBudget
  tariff : ∀ x, shortShape x → Tariff x (Part27.combinedBudget-price x.b x.j)

theorem short_product (H : Head w) (D : Finset Jets) (sub : D ⊆ H.factors) :
    shortShape (shape4 (∏ f ∈ D, f)) := by
  have hs := shape_product D (fun f => f) (fun f hf => (H.irr f (sub hf)).ne_zero)
  have idx := Proof07.index_range (∏ f ∈ D, f)
  refine ⟨?_,?_,idx.1,idx.2,?_⟩
  · rw [hs.1,hs.2.1]
    exact H.feasible D sub
  · have h := (sum_le_sum_of_subset_of_nonneg sub (f := ν)
      (fun _ _ _ => Nat.zero_le _)).trans H.weight_le
    rw [hs.1,hs.2.1,mul_sum,← sum_add_distrib]
    exact h
  rw [hs.1,hs.2.1,hs.2.2]
  rcases D.eq_empty_or_nonempty with rfl | ⟨f,hf⟩
  · simp
  exact Or.inr ⟨(one_le_totalDegree_of_irreducible (H.irr f (sub hf))).trans
    (single_le_sum (f := fun g => (shape4 g).b) (fun _ _ => Nat.zero_le _) hf),
    (H.top f (sub hf)).1.trans_le
      (single_le_sum (f := fun g => (shape4 g).t) (fun _ _ => Nat.zero_le _) hf)⟩

theorem short_of_state {x y : ℕ} (st : H.state x y) :
    ∃ t, shortShape ⟨x,y,t⟩ := by
  obtain ⟨_,D,sub,rfl,rfl⟩ := st
  have he := shape_product D (fun f => f) (fun f hf => (H.irr f (sub hf)).ne_zero)
  rw [← he.1,← he.2.1]
  exact ⟨_,short_product H D sub⟩

theorem head_merge {price : ℕ → ℕ → ℕ} (ht : HeadTable price) (H : Head w)
    (x y u v : ℕ) (h₁ : H.state x y) (h₂ : H.state u v) (h₃ : H.state (x+u) (y+v)) :
    price x y + price u v ≤ price (x+u) (y+v) := by
  obtain ⟨a,ha⟩ := short_of_state h₁
  obtain ⟨b,hb⟩ := short_of_state h₂
  obtain ⟨c,hc⟩ := short_of_state h₃
  exact ht.merge _ _ _ ha hb hc rfl rfl

theorem paid_early {seed : Finset K} {r h : Three} {price : ℕ → ℕ → ℕ}
    (hm : Part19.Messages6979 w Γ s) (banks : LowerBanks Γ seed s r h)
    (tab : HeadTable price)
    (pay : ∀ f ∈ H.factors, 2 ≤ (shape4 f).b →
      EarlyCounts Γ seed s f (Proof04.lowerProduct r h)) (f : Jets) (hf : f ∈ H.factors) :
    (incident Γ seed s f).card ≤ price (shape4 f).b (shape4 f).j := by
  have sh : shortShape (shape4 f) := by
    simpa using short_product H {f} (singleton_subset_iff.mpr hf)
  by_cases hb : 2 ≤ (shape4 f).b
  · have paid := (early_bill banks hf hb (pay f hf hb)).trans_lt (tab.single _ sh hb)
    exact Nat.le_of_lt_succ (by exact_mod_cast paid)
  have hpos : 1 ≤ (shape4 f).b := one_le_totalDegree_of_irreducible (H.irr f hf)
  exact (early_linear hm hf (by omega)).trans (tab.linear _ sh (by omega))

/-- Construction of the requested removal with the prescribed full head.
The witnesses include the actual native prime bound and the incidence
of every candidate on the original point equation. -/
theorem construction {seed : Finset K} {r h : Three} {S : Finset Jets}
    {price : ℕ → ℕ → ℕ} (hm : Part19.Messages6979 w Γ s) (good : Part21.Good w Γ s)
    (hp : Point Γ s R) (full : H.Full) (hs : RadicalFactors (Part21.generic R) S)
    (hc : ∀ a ∈ Γ, ∃ f ∈ S, f ∈ mark s a)
    (tab : HeadTable price) (dt : DeleteTable)
    (banks : LowerBanks Γ seed s r h)
    (early : ∀ f ∈ H.factors, 2 ≤ (shape4 f).b →
      EarlyCounts Γ seed s f (Proof04.lowerProduct r h))
    (localPay : ∀ f ∈ S, PointCounts w Γ s f) :
    ∃ D : Removal w Γ s R, D.Payable ∧ D.head = H ∧ D.candidates.card ≤ 12563142 ∧
      ∀ P ∈ D.candidates, P.IsPrime ∧ P.height = 2 ∧ Part21.generic R ∈ P ∧
        ∃ «Z», Proof06.Lift P «Z» := by
  have sh : shortShape (shape4 H.product) := short_product H _ (Subset.refl _)
  refine assemble hm good hp full hs hc banks.small (paid_early hm banks tab early)
    (head_merge tab H) (tab.cap _ sh) (tab.tariff _ sh) ?_
  intro f hf T lists
  have hd := (dvd_prod_of_mem (fun g : Jets => g) hf).trans hs.2.2.1
  exact deletion hm good full (hs.1 _ hf) (point_factor_box hp hd) dt (localPay _ hf) lists

/-- The external type is precisely the low input. The two tables are
purely numerical. The other arguments are local to the lower banks,
early factors and point factors respectively. -/
theorem geometric {price : ℕ → ℕ → ℕ} (tab : HeadTable price) (dt : DeleteTable)
    (banks : ∀ (u : P1.Words) (del : Finset I) (M : P1.ModelAt 34183 u del) (Γ : Finset K)
      (F : P1.FamilyAt 179516 M Γ), 1 ≤ M.overhead → M.overhead ≤ 2427 →
      ∀ P : K1_13.PoleData Γ F.scalar, Part20.Aligned M P → Restored M.word P →
      ∃ seed r h, LowerBanks Γ seed F.scalar r h)
    (early : ∀ {w Γ s}, Part19.Messages6979 w Γ s → Part21.Good w Γ s →
      ∀ {seed r h}, LowerBanks Γ seed s r h → ∀ H : Head w, H.Full →
      ∀ f ∈ H.factors, 2 ≤ (shape4 f).b → EarlyCounts Γ seed s f (Proof04.lowerProduct r h))
    (localPay : ∀ {w Γ s}, Part19.Messages6979 w Γ s → Part21.Good w Γ s →
      ∀ R, Point Γ s R → ∀ f, Irreducible f → f ∣ Part21.generic R → PointCounts w Γ s f) :
    GeometricInput := by
  intro u del M Γ F lo hi hm _ P al res R hp H full S hs hc
  have good := Part21.good_of_family F hi
  obtain ⟨seed,r,h,hb⟩ := banks u del M Γ F lo hi P al res
  have costs (f) (hf : f ∈ S) : PointCounts M.word Γ F.scalar f :=
    localPay hm good R hp f (hs.1 f hf) ((dvd_prod_of_mem (fun g : Jets => g) hf).trans hs.2.2.1)
  obtain ⟨D,hD,_⟩ := construction hm good hp full hs hc tab dt hb (early hm good hb H full) costs
  exact ⟨D,hD⟩

end Conclusion

section LastSection

open Part23 (four delta)
open Part19 (commonHits)
open P1 (node)
open Koala6978.Jet4.AlgGeo (cycleWeight)

variable {b j : ℕ} {C : Surface} {A Δ : Finset K} {x : Jets}

theorem mark_inj (hm : Part19.Messages6979 w Γ s) : Set.InjOn (mark s) (Γ : Set K) := by
  intro a ha b hb eq
  let y : Row 4 := MvPolynomial.X 0 - MvPolynomial.C (extend (s a))
  have h : Part25.nativeRow y ∈ mark s a := by
    rw [mark,Proof05.row_mem]
    simp [y,atJet,K1_13.jet]
  rw [eq,mark,Proof05.row_mem] at h
  apply hm.extend_injective ha hb
  symm
  simpa [y,atJet,K1_13.jet,sub_eq_zero] using h

/-- The leading coefficient of a point is at least one, using the
constant polynomial in every filtered slice. -/
theorem at_point (hv : Positive b j) (hp : P.IsPrime) :
    Part23.Lower (slices hv) P 0 1 := by
  letI := hp
  refine ⟨by norm_num,0,?_⟩
  intro n
  have one : (1 : Jets) ∈ (slices hv).space n := by
    apply four.mem_box.mpr
    intro i
    simp [Part23.Weights.degrees,weightedTotalDegree,MvPolynomial.support_one]
  have mem : (1 : Jets ⧸ P) ∈ Part23.imageSlice P ((slices hv).space n) :=
    ⟨1,one,map_one (Ideal.Quotient.mkₐ GenericField P)⟩
  have rank_pos (k V : Type) [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
      (v : V) (hv : v ≠ 0) : 1 ≤ Module.finrank k V :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v,hv⟩
  have pos : 1 ≤ Part23.H (slices hv) P n :=
    rank_pos GenericField (Part23.imageSlice P ((slices hv).space n)) ⟨1,mem⟩
      (fun he => (one_ne_zero : (1 : Jets ⧸ P) ≠ 0) (congrArg Subtype.val he))
  simpa using (show (1 : ℝ) ≤ Part23.H (slices hv) P n by exact_mod_cast pos)

/-- Every curve in the divisor has a finite one-dimensional coefficient.
The particular degree of x is irrelevant in this finiteness argument. -/
theorem finite_curve (hv : Positive b j) (hp : P.IsPrime) (fin : FiniteSize hv P)
    (hx : x ∉ P) (hm : (P ⊔ Ideal.span {x}).IsMinimalPrime C) :
    ∃ z, Part23.Upper (slices hv) C 1 z := by
  obtain ⟨z,upper⟩ := fin
  obtain ⟨k,hk⟩ := (slices hv).shift x
  have scale (n : ℕ) : ∀ y ∈ (slices hv).space n, x^1*y ∈ (slices hv).space (n+(k+1)) := by
    intro y hy
    rw [pow_one]
    exact (slices hv).mono (by omega) (hk n y hy)
  exact ⟨_,(Part23.cut_upper (Part23.RegularMod.of_prime hp hx)
    (Nat.succ_pos k) (by decide : 0 < 1) scale (d := 1) upper).of_le hm.le⟩

/-- A lower bound for the multiplicity at a given point on a curve.
The local algebra obligation concerns only a single proper equation. -/
def AtLeast (C M : Surface) (n : ℕ) :=
  C ≤ M ∧ ∀ y : Jets, y ∉ C → y ∈ M →
    (C ⊔ Ideal.span {y}).IsMinimalPrime M ∧ n ≤ cycleWeight (C ⊔ Ideal.span {y}) M

theorem point_mass (hv : Positive b j) (hm : Part19.Messages6979 w Γ s)
    (sub : A ⊆ Γ) (hp : C.IsPrime) {z : ℝ} (fin : Part23.Upper (slices hv) C 1 z)
    (n : K → ℕ) (ord : ∀ a ∈ A, AtLeast C (mark s a) (n a))
    {k : ℕ} (hk : 0 < k) {y : Jets} (proper : y ∉ C)
    (box : y ∈ four.box GenericField (k • ray b j)) (hit : ∀ a ∈ A, y ∈ mark s a) :
    ((∑ a ∈ A, n a : ℕ) : ℝ) ≤ (k : ℝ)*delta (slices hv) C 1 := by
  let J := C ⊔ Ideal.span {y}
  have minimal (a) (ha : a ∈ A) := (ord a ha).2 y proper (hit a ha)
  have step (m : ℕ) : ∀ x ∈ (slices hv).space m, y^1*x ∈ (slices hv).space (m+k) := by
    rw [pow_one]
    exact four.shift_box box k le_rfl m
  have upper := Part23.cut_upper (Part23.RegularMod.of_prime hp proper)
    hk (by decide : 0 < 1) step (d := 0) fin.at_delta
  have mins (M) (hM : M ∈ A.image (mark s)) : J.IsMinimalPrime M := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hM
    exact (minimal a ha).1
  have hsum := Part23.prime_budget (slices hv) J (A.image (mark s)) mins upper
  rw [sum_image ((mark_inj hm).mono (show (A : Set K) ⊆ Γ from sub))] at hsum
  simp only [Nat.cast_one,div_one] at hsum
  apply le_trans _ hsum
  rw [Nat.cast_sum]
  refine sum_le_sum fun a ha => ?_
  have lh : 1 ≤ delta (slices hv) (mark s a) 0 :=
    (upper.of_le (minimal a ha).1.le).at_delta _ (at_point hv (mark_prime s a))
  have hh : (n a : ℝ) ≤ cycleWeight J (mark s a) := by exact_mod_cast (minimal a ha).2
  exact hh.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) lh)

def hitSet (w : Word) (s : Messages) (A : Finset K) (i : I) :=
  A.filter fun a => (s a).eval (node i) = w i

/-- A chart is only used to produce one proper value section. The
shortened Taylor length depends on this curve's own set of labels. -/
def Values (b j d : ℕ) (w : Word) (s : Messages) (C : Surface) (A : Finset K) :=
  (A.card = 1 → ∃ y ∉ C, y ∈ four.box GenericField (3 • ray b j) ∧
    ∀ a ∈ A, y ∈ mark s a) ∧
  (1 < A.card → ∀ i, (∃ a ∈ A, (s a).eval (node i) ≠ w i) →
    ∃ y ∉ C, y ∈ four.box GenericField
      ((d * (133499 - (commonHits w A s).card)) • ray b j) ∧
      ∀ a ∈ hitSet w s A i, y ∈ mark s a)

theorem curve_price (hv : Positive b j) (hm : Part19.Messages6979 w Γ s)
    (sub : A ⊆ Γ) (hp : C.IsPrime) {z : ℝ} (fin : Part23.Upper (slices hv) C 1 z)
    (n : K → ℕ) (ord : ∀ a ∈ A, AtLeast C (mark s a) (n a))
    {d : ℕ} (hd : 0 < d) (values : Values b j d w s C A) :
    ((∑ a ∈ A, n a : ℕ) : ℝ) ≤ (d : ℝ)*lam*delta (slices hv) C 1 := by
  have hδ := fin.delta_nonneg
  rcases A.eq_empty_or_nonempty with h | nonempty
  · rw [h,sum_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) lam_pos.le) hδ
  by_cases many : 1 < A.card
  · let k := 133499-(commonHits w A s).card
    have hk : 0 < k := Nat.sub_pos_of_lt (Nat.lt_succ_of_le ((hm.mono sub).common_le many))
    obtain ⟨i,miss,_,hi⟩ := Part19.weighted_site (hm.mono sub) many n
    obtain ⟨y,hp',box,hit⟩ := values.2 many i miss
    have charge := point_mass hv hm (A := hitSet w s A i) ((filter_subset _ _).trans sub)
      hp fin n (fun _ ha => ord _ (mem_filter.mp ha).1) (Nat.mul_pos hd hk) hp' box hit
    -- The scaled vote keeps the coefficients of lowLambda at the shorter length k.
    have raw : (179516 : ℝ) * k * (∑ a ∈ A, n a : ℕ) ≤
        (133500 : ℝ)*262144 * (∑ a ∈ hitSet w s A i, n a : ℕ) := by exact_mod_cast hi
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 179516*k by positivity)
    refine raw.trans ((mul_le_mul_of_nonneg_left charge (by norm_num)).trans_eq ?_)
    change 133500 * (262144 : ℝ) * (↑(d*k) * delta (slices hv) C 1) = _
    unfold lam Part25.lowLambda
    push_cast
    ring
  have hc := card_pos.mpr nonempty
  obtain ⟨y,hp',box,hit⟩ := values.1 (by omega)
  have charge := point_mass hv hm sub hp fin n ord (by decide : 0 < 3) hp' box hit
  have one : (3 : ℝ) ≤ lam := by norm_num [lam,Part25.lowLambda]
  have le : ((3 : ℕ) : ℝ) ≤ (d : ℝ)*lam := by
    rw [Nat.cast_ofNat]
    exact one.trans (le_mul_of_one_le_left lam_pos.le (by exact_mod_cast (show 1 ≤ d from hd)))
  exact charge.trans (mul_le_mul_of_nonneg_right
    le hδ)

def supportLabels (A : Finset K) (n : K → ℕ) := A.filter fun a => 0 < n a

/-- Distribution of a point order among the actual components of a
proper cut. No hypothesis about the cardinality of any set is needed. -/
def Orders (b j d : ℕ) (w : Word) (s : Messages) (Δ : Finset K)
    (P : Surface) (x : Jets) (r : ℕ) : Prop :=
  let J := P ⊔ Ideal.span {x}
  ∃ n : Surface → K → ℕ,
    (∀ a ∈ Δ, r ≤ ∑ C ∈ J.minimalPrimesFinset, cycleWeight J C * n C a) ∧
    ∀ C ∈ J.minimalPrimesFinset,
      (∀ a ∈ supportLabels Δ (n C), AtLeast C (mark s a) (n C a)) ∧
      Values b j d w s C (supportLabels Δ (n C))

theorem site_of_orders (hv : Positive b j) (hm : Part19.Messages6979 w Γ s)
    (sub : Δ ⊆ Γ) (hp : P.IsPrime) (fin : FiniteSize hv P)
    {d : ℕ} (hd : 0 < d)
    (orders : ∀ x : Jets, x ∉ P → ∀ r : ℕ, 0 < r →
      (∀ a ∈ Δ, x ∈ (mark s a)^r ⊔ P) → Orders b j d w s Δ P x r) :
    LastSite hv s P Δ (d*lam) := by
  intro x hx r hr contacts
  let J := P ⊔ Ideal.span {x}
  obtain ⟨n,cover,tests⟩ := orders x hx r hr contacts
  have bound (C) (hC : C ∈ J.minimalPrimesFinset) :
      ((∑ a ∈ Δ, n C a : ℕ) : ℝ) ≤ d*lam*delta (slices hv) C 1 := by
    have hmin := Ideal.mem_minimalPrimesFinset.mp hC
    obtain ⟨z,hz⟩ := finite_curve hv hp fin hx hmin
    obtain ⟨ord,vals⟩ := tests C hC
    have cost := curve_price hv hm (A := supportLabels Δ (n C)) ((filter_subset _ _).trans sub)
      hmin.isPrime hz (n C) ord hd vals
    have he : ∑ a ∈ supportLabels Δ (n C), n C a = ∑ a ∈ Δ, n C a := by
      apply sum_subset (filter_subset _ _)
      intro a ha hout
      exact Nat.eq_zero_of_not_pos fun h => hout (mem_filter.mpr ⟨ha,h⟩)
    rwa [he] at cost
  have total : r*Δ.card ≤ ∑ C ∈ J.minimalPrimesFinset, cycleWeight J C * ∑ a ∈ Δ, n C a := by
    simp only [mul_sum]
    rw [sum_comm,Nat.mul_comm r]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum cover
  have cast : (r : ℝ)*Δ.card ≤ ∑ C ∈ J.minimalPrimesFinset, (cycleWeight J C : ℝ) *
      ((∑ a ∈ Δ, n C a : ℕ) : ℝ) := by exact_mod_cast total
  apply cast.trans
  change _ ≤ (d : ℝ)*lam * (∑ C ∈ J.minimalPrimesFinset,
    (cycleWeight J C : ℝ) * delta (slices hv) C 1)
  rw [mul_sum]
  refine sum_le_sum fun C hC => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bound C hC) (Nat.cast_nonneg _)

end LastSection

section Interpolation

open P1 (node)
open Part19 (commonHits)
open Part23 (four)
open K1_13_6 (jetNumerator eval_jetNumerator)
open K1_13_7_1 (jet_bound topPartial_bound ordinary_eq_hasse factorial_cast_ne_zero)

variable {b j d : ℕ} {A : Finset K} {C : Surface}

abbrev physical : Polynomial Geom →+* GenericField :=
  algebraMap (Polynomial Geom) GenericField
abbrev constant : Geom →+* GenericField := physical.comp Polynomial.C
abbrev centre := physical Polynomial.X
abbrev nodeValue (i : I) := constant (embed (node i))

theorem injective_physical : Function.Injective physical :=
  IsFractionRing.injective _ _

theorem away (i : I) : nodeValue i ≠ centre :=
  fun h => Polynomial.X_sub_C_ne_zero _ (sub_eq_zero.mpr (injective_physical h.symm))

def observations (U : Finset I) :
    Polynomial.degreeLT GenericField 133499 →ₗ[GenericField]
      ((Fin (133499-U.card) → GenericField) × (U → GenericField)) :=
  LinearMap.prod
    (LinearMap.pi fun j : Fin (133499-U.card) =>
      (Polynomial.lcoeff GenericField j.val).comp
        ((Polynomial.taylor centre).comp (Polynomial.degreeLT GenericField 133499).subtype))
    (FrobeniusLocator.Strata.boundedEvaluation (fun i : U => nodeValue i.val) 133499)

theorem observations_ker (U : Finset I) : (observations U).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  apply Subtype.ext
  change p.val = 0
  by_contra ne
  have deg := (Polynomial.natDegree_lt_iff_degree_lt ne).mpr
    (Polynomial.mem_degreeLT.mp p.property)
  have div : Polynomial.X^(133499-U.card) ∣ Polynomial.taylor centre p.val := by
    apply Polynomial.X_pow_dvd_iff.mpr
    exact fun i hi => congrFun (congrArg Prod.fst hp) ⟨i,hi⟩
  obtain ⟨q,eq⟩ := div
  have hn : q ≠ 0 := by
    intro h
    apply ne
    apply Polynomial.taylor_injective centre
    rw [eq,h,mul_zero,map_zero]
  have count : U.card ≤ q.natDegree := by
    refine FrobeniusLocator.Strata.root_nodes_card_le (fun i => nodeValue i - centre)
      (fun _ _ h => ProximityPrize.Benchmark.IRSProfile.domain.injective
        (embed.injective (constant.injective (sub_left_inj.mp h)))) q hn U ?_
    intro i hi
    have hval : p.val.eval (nodeValue i) = 0 := congrFun (congrArg Prod.snd hp) ⟨i,hi⟩
    rw [← Polynomial.taylor_eval_sub centre,eq,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X] at hval
    exact (mul_eq_zero.mp hval).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (away i)))
  have td := Polynomial.natDegree_taylor p.val centre
  rw [eq,Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hn,
    Polynomial.natDegree_X_pow] at td
  omega

private theorem splitMap {E V W : Type} [Field E] [AddCommGroup V] [AddCommGroup W]
    [Module E V] [Module E W] (f : V →ₗ[E] W) (h : f.ker = ⊥) :
    ∃ g : W →ₗ[E] V, g.comp f = LinearMap.id :=
  LinearMap.exists_leftInverse_of_injective f h

/-- The common values and the shortened prefix determine every evaluation.
All coefficients live in the native field, before geometric extension. -/
theorem functional (hm : Part19.Messages6979 w A s) (i : I) :
    ∃ c : GenericField, ∃ v : Fin (133499-(commonHits w A s).card) → GenericField,
      ∀ a ∈ A, c + ∑ t, v t * physical (Polynomial.hasseDeriv t.val (extend (s a))) =
        constant (embed ((s a).eval (node i))) - constant (embed (w i)) := by
  let U := commonHits w A s
  let m := 133499-U.card
  have split : ∃ back : ((Fin m → GenericField) × (U → GenericField)) →ₗ[GenericField]
      Polynomial.degreeLT GenericField 133499, back.comp (observations U) = LinearMap.id := by
    exact splitMap (E := GenericField) (V := Polynomial.degreeLT GenericField 133499)
      (W := ((Fin m → GenericField) × (U → GenericField))) (observations U) (observations_ker U)
  obtain ⟨back,left⟩ := split
  let ev : ((Fin m → GenericField) × (U → GenericField)) →ₗ[GenericField] GenericField :=
    (Polynomial.leval (nodeValue i)).comp
      ((Polynomial.degreeLT GenericField 133499).subtype.comp back)
  let given (u : U) := constant (embed (w u.val))
  let e (j : Fin m) : ((Fin m → GenericField) × (U → GenericField)) := (Pi.single j 1,0)
  refine ⟨ev (0,given) - constant (embed (w i)),fun j => ev (e j),?_⟩
  intro a ha
  have hd : (extend (s a)).degree < 133499 := by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    exact_mod_cast (show (extend (s a)).natDegree < 133499 by
      simpa only [extend,Polynomial.natDegree_map] using Nat.lt_succ_of_le (hm.degree a ha))
  let p : Polynomial.degreeLT GenericField 133499 :=
    ⟨(extend (s a)).map constant,Polynomial.mem_degreeLT.mpr (Polynomial.degree_map_le.trans_lt hd)⟩
  let entry (j : Fin m) := physical (Polynomial.hasseDeriv j.val (extend (s a)))
  have coeff (j : Fin m) : (Polynomial.taylor centre p.val).coeff j.val = entry j := by
    change (Polynomial.taylor centre ((extend (s a)).map constant)).coeff j.val = _
    rw [Polynomial.taylor_coeff,Polynomial.hasseDeriv_map,Polynomial.eval_map]
    simpa only [entry,constant,centre,Polynomial.eval₂_C_X] using
      (Polynomial.hom_eval₂ (Polynomial.hasseDeriv j.val (extend (s a)))
        Polynomial.C physical Polynomial.X).symm
  have eval (l : I) : p.val.eval (nodeValue l) = constant (embed ((s a).eval (node l))) := by
    change ((extend (s a)).map constant).eval (constant _) = _
    rw [Polynomial.eval_map_apply,extend,Polynomial.eval_map_apply]
  have obs : observations U p = (0,given) + ∑ j : Fin m, entry j • e j := by
    apply Prod.ext
    · funext j
      change (Polynomial.taylor centre p.val).coeff j.val =
        ((0,given) + ∑ j : Fin m, entry j • e j).1 j
      rw [coeff j]
      simp [e,Prod.fst_sum,Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
    · funext u
      change p.val.eval (nodeValue u.val) = ((0,given) + ∑ j : Fin m, entry j • e j).2 u
      have fixed := (mem_filter.mp (show u.val ∈ commonHits w A s from u.property)).2 a ha
      simp [eval,fixed,e,Prod.snd_sum,given]
  have value : ev (observations U p) = constant (embed ((s a).eval (node i))) := by
    have inv : back (observations U p) = p := LinearMap.congr_fun left p
    change (back (observations U p)).val.eval (nodeValue i) = _
    rw [inv,eval]
  rw [obs,map_add,map_sum] at value
  have sum : (∑ j : Fin m, ev (e j) * entry j) = ∑ j : Fin m, ev (entry j • e j) :=
    sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]
  change ev (0,given) - constant (embed (w i)) + (∑ j : Fin m, ev (e j) * entry j) = _
  rw [sum,← value]
  ring

abbrev atLabel (s : Messages) (a : K) := MvPolynomial.eval (Part26.nativePoint (extend (s a)))

theorem mem_at {x : Jets} : x ∈ mark s a ↔ atLabel s a x = 0 := by
  rw [mark_eq]
  exact RingHom.mem_ker

theorem row_at (F : Row 4) :
    atLabel s a (Part25.nativeRow F) = physical (atJet F (extend (s a))) :=
  (MvPolynomial.map_eval physical (K1_13.jet (extend (s a))) F).symm

def Reads (b j d : ℕ) (s : Messages) (A : Finset K) :=
  ∀ m : ℕ, 0 < m → m ≤ 133500 →
    ∃ D ∈ four.box GenericField ((d*m) • ray b j),
    ∃ N : Fin m → Jets, (∀ i, N i ∈ four.box GenericField ((d*m) • ray b j)) ∧
    ∀ a ∈ A, atLabel s a D ≠ 0 ∧
      ∀ i, atLabel s a (N i) = atLabel s a D *
        physical (Polynomial.hasseDeriv i.val (extend (s a)))

private theorem sum_inside (B : Submodule GenericField Jets) {t : ℕ} (v : Fin t → GenericField)
    (N : Fin t → Jets) (hn : ∀ i, N i ∈ B) : (∑ i, v i • N i) ∈ B := by
  exact B.sum_mem fun i _ => B.smul_mem (v i) (hn i)

private theorem value_section_at (read : Reads b j d s A) (sub : ∀ a ∈ A, C ≤ mark s a)
    (i : I) (miss : ∃ a ∈ A, (s a).eval (node i) ≠ w i)
    (m : ℕ) (hm : 0 < m) (hm' : m ≤ 133500) (c : GenericField) (v : Fin m → GenericField)
    (hv : ∀ a ∈ A, c + ∑ t, v t * physical (Polynomial.hasseDeriv t.val (extend (s a))) =
        constant (embed ((s a).eval (node i))) - constant (embed (w i))) :
    ∃ y ∉ C, y ∈ four.box GenericField ((d*m) • ray b j) ∧
      ∀ a ∈ hitSet w s A i, y ∈ mark s a := by
  obtain ⟨D,hD,N,hN,recov⟩ := read m hm hm'
  let y := c • D + ∑ t, v t • N t
  have eval (a) (ha : a ∈ A) :
      atLabel s a y = atLabel s a D *
        (constant (embed ((s a).eval (node i))) - constant (embed (w i))) := by
    rw [← hv a ha]
    have co (z : GenericField) : atLabel s a (MvPolynomial.C z) = z := by simp [atLabel]
    simp only [y,MvPolynomial.smul_eq_C_mul,map_add,map_mul,map_sum,co]
    rw [mul_add,mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact mul_comm _ _
    · refine sum_congr rfl fun t _ => ?_
      rw [(recov a ha).2 t]
      ring
  obtain ⟨a,ha,out⟩ := miss
  refine ⟨y,?_,?_,?_⟩
  · intro h
    have eq := mem_at.mp (sub a ha h)
    rw [eval a ha] at eq
    exact out (embed.injective (constant.injective
      (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (recov a ha).1))))
  · let B := four.box GenericField ((d*m) • ray b j)
    have hs := sum_inside B (t := m) v N hN
    have hy := B.add_mem (B.smul_mem c hD) hs
    exact hy
  · intro a ha
    obtain ⟨hin,hit⟩ := mem_filter.mp ha
    exact mem_at.mpr (by rw [eval _ hin,hit,sub_self,mul_zero])

theorem value_section (hm : Part19.Messages6979 w A s) (many : 1 < A.card)
    (read : Reads b j d s A) (sub : ∀ a ∈ A, C ≤ mark s a)
    (i : I) (miss : ∃ a ∈ A, (s a).eval (node i) ≠ w i) :
    ∃ y ∉ C, y ∈ four.box GenericField
      ((d*(133499-(commonHits w A s).card)) • ray b j) ∧
      ∀ a ∈ hitSet w s A i, y ∈ mark s a := by
  let m := 133499-(commonHits w A s).card
  obtain ⟨c,v,hv⟩ := functional hm i
  have len : m ≤ 133500 :=
    (Nat.sub_le 133499 (commonHits w A s).card).trans (by decide)
  exact value_section_at (w := w) read sub i miss m
    (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (hm.common_le many))) len c v hv

theorem coordinate (hv : Positive b j) (h : C < mark s a) :
    ∃ y ∉ C, y ∈ four.box GenericField (3 • ray b j) ∧ y ∈ mark s a := by
  let z := Part26.nativePoint (extend (s a))
  have free : ∃ i, MvPolynomial.X i - MvPolynomial.C (z i) ∉ C := by
    by_contra! all
    let π := Ideal.Quotient.mk C
    have eq : π = π.comp (MvPolynomial.C.comp (MvPolynomial.eval z)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i
        simp only [RingHom.comp_apply,MvPolynomial.eval_X]
        apply sub_eq_zero.mp
        rw [← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (all i)
    apply h.not_ge
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π x = 0
    rw [eq,RingHom.comp_apply,RingHom.comp_apply,show MvPolynomial.eval z x = 0 from
      mem_at.mp hx,map_zero,map_zero]
  obtain ⟨i,hi⟩ := free
  refine ⟨_,hi,?_,mem_at.mpr (by simp [atLabel,z])⟩
  apply Submodule.sub_mem
  · apply four.mem_box.mpr
    intro k
    have hb : 0 < b := hv 0
    have hj : 0 < j := hv 1
    simp only [Pi.smul_apply,nsmul_eq_mul]
    fin_cases k
    · exact (K1_13_7_1.weight_X_le _ _).trans (show 1 ≤ 3*b by omega)
    · exact (K1_13_7_1.weight_X_le _ _).trans (show i.val ≤ 3*j by omega)
  · apply four.mem_box.mpr
    intro k
    simp [Part23.Weights.degrees]

theorem values_of_reads (hv : Positive b j) (hm : Part19.Messages6979 w A s)
    (read : Reads b j d s A) (sub : ∀ a ∈ A, C < mark s a) :
    Values b j d w s C A := by
  refine ⟨?_,fun many => value_section hm many read (fun a ha => (sub a ha).le)⟩
  intro one
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  subst A
  obtain ⟨y,hy,box,hit⟩ := coordinate hv (sub a (mem_singleton_self _))
  exact ⟨y,hy,box,by simpa using hit⟩

end Interpolation

section ReadRows

open Part23 (four)
open K1_13_6 (jetNumerator eval_jetNumerator flowNumerator eval_flowNumerator)
open K1_13_7_1 (jet_bound topPartial_bound ordinary_eq_hasse factorial_cast_ne_zero)
open MvPolynomial (weightedTotalDegree_mul_le weightedTotalDegree_pow_le
  mem_restrictWeightedDegree_iff_weightedTotalDegree_le)
open K1_13_1 (indexDegree_eq)

variable {b j d : ℕ} {A : Finset K} {F : Row 4}

/-- N i represents the ordinary ith derivative after multiplication by
the ith power of a fixed denominator. -/
structure Recurrence (F : Row 4) (b j d : ℕ) (N : ℕ → Row 4) : Prop where
  denB : weightedTotalDegree 1 (separant F) ≤ b-1
  denJ : weightedTotalDegree Fin.val (separant F) ≤ j
  numB : ∀ i, weightedTotalDegree 1 (N i) ≤ 1+d*i*(b-1)
  numJ : ∀ i, weightedTotalDegree Fin.val (N i) ≤ d*i*j
  eval : ∀ S : Polynomial Geom, atJet F S = 0 → atJet (separant F) S ≠ 0 → ∀ i,
    atJet (N i) S = atJet (separant F) S ^ (d*i) * (Polynomial.derivative^[i] S)

private theorem row_box {k : ℕ} {G : Row 4}
    (hb : weightedTotalDegree 1 G ≤ k*b) (hj : weightedTotalDegree Fin.val G ≤ k*j) :
    Part25.nativeRow G ∈ four.box GenericField (k • ray b j) := by
  apply four.mem_box.mpr
  intro a
  simp only [Pi.smul_apply,nsmul_eq_mul]
  fin_cases a
  · exact (Proof04.rowMap_wt G 1).le.trans hb
  · exact (Proof04.rowMap_wt G Fin.val).le.trans hj

theorem Recurrence.read {N : ℕ → Row 4} (hrc : Recurrence F b j d N) (hd : 0 < d)
    (hb : 0 < b)
    (on : ∀ a ∈ A, atJet F (extend (s a)) = 0 ∧ atJet (separant F) (extend (s a)) ≠ 0) :
    Reads b j d s A := by
  intro m pos small
  let D := separant F ^ (d*m)
  let num (i : Fin m) := separant F ^ (d*(m-i.val)) * N i.val
  let z (i : Fin m) := constant (i.val.factorial : Geom)
  have den : Part25.nativeRow D ∈ four.box GenericField ((d*m) • ray b j) :=
    row_box ((weightedTotalDegree_pow_le _ _ _).trans
      (Nat.mul_le_mul_left _ (hrc.denB.trans (Nat.sub_le _ _))))
      ((weightedTotalDegree_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hrc.denJ))
  have fits (i : Fin m) : Part25.nativeRow (num i) ∈ four.box GenericField ((d*m) • ray b j) := by
    have sum : d*(m-i.val)+d*i.val = d*m := by rw [← mul_add,Nat.sub_add_cancel i.isLt.le]
    apply row_box
    · refine (weightedTotalDegree_mul_le _ _ _).trans ((Nat.add_le_add
        ((weightedTotalDegree_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hrc.denB))
        (hrc.numB _)).trans ?_)
      rw [← add_assoc,add_right_comm,← Nat.add_mul,sum,Nat.mul_sub_left_distrib,mul_one]
      have := Nat.mul_pos hd pos
      have := Nat.mul_le_mul_left (d*m) hb
      omega
    · refine (weightedTotalDegree_mul_le _ _ _).trans ((Nat.add_le_add
        ((weightedTotalDegree_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hrc.denJ))
        (hrc.numJ _)).trans ?_)
      rw [← Nat.add_mul,sum]
  refine ⟨_,den,fun i => (z i)⁻¹ • Part25.nativeRow (num i),
    fun i => Submodule.smul_mem _ (z i)⁻¹ (fits i),?_⟩
  intro a ha
  let S := extend (s a)
  obtain ⟨hf,hs⟩ := on a ha
  have he : atLabel s a (Part25.nativeRow D) = physical (atJet (separant F) S ^ (d*m)) := by
    rw [row_at]
    simp only [D,atJet,map_pow,S]
  refine ⟨by rw [he]; exact (map_ne_zero_iff physical injective_physical).mpr (pow_ne_zero _ hs),?_⟩
  intro i
  have nz : z i ≠ 0 := (map_ne_zero_iff constant constant.injective).mpr
    (factorial_cast_ne_zero (i.isLt.trans_le (small.trans (by decide))))
  have hh : atJet (num i) S = (atJet (separant F) S ^ (d*m)) *
      (Polynomial.C (i.val.factorial : Geom) * Polynomial.hasseDeriv i.val S) := by
    change MvPolynomial.eval (K1_13.jet S : Fin 4 → Polynomial Geom) (_ * _) = _
    rw [map_mul,map_pow]
    change atJet (separant F) S ^ _ * atJet (N i.val) S = _
    rw [hrc.eval S hf hs,ordinary_eq_hasse,← mul_assoc,← pow_add,← mul_add,
      Nat.sub_add_cancel i.isLt.le]
  simp only [MvPolynomial.smul_eq_C_mul]
  rw [map_mul,show atLabel s a (MvPolynomial.C (z i)⁻¹) = (z i)⁻¹ by simp [atLabel],
    row_at,he]
  change (z i)⁻¹ * physical (atJet (num i) S) = _ * physical (Polynomial.hasseDeriv i.val S)
  rw [hh,map_mul,map_mul]
  change (z i)⁻¹ * (_ * (z i * _)) = _
  rw [mul_left_comm, ← mul_assoc (z i)⁻¹, inv_mul_cancel₀ nz,one_mul]

theorem direct_recurrence (hb : 0 < b) (hj : 3 ≤ j) (h₁ : weightedTotalDegree 1 F ≤ b)
    (h₂ : weightedTotalDegree Fin.val F ≤ j) : Recurrence F b j 2 (jetNumerator F) := by
  refine ⟨(topPartial_bound 1 F).trans (Nat.sub_le_sub_right h₁ 1),
    (topPartial_bound Fin.val F).trans ((Nat.sub_le _ _).trans h₂),?_,?_,?_⟩
  · intro i
    have hi := jet_bound 1 0 (fun _ => le_rfl) (show (1 : Fin 4 → ℕ) 3 ≤ b from hb) h₁ i
    simpa only [Pi.one_apply,add_zero,mul_left_comm,mul_assoc] using hi
  · intro i
    have hi := jet_bound Fin.val 1 (fun _ => le_rfl) (show (3 : Fin 4).val ≤ j from hj) h₂ i
    change weightedTotalDegree Fin.val (jetNumerator F i) ≤ 0+i*(2*(j-3)+1) at hi
    rw [zero_add] at hi
    exact hi.trans ((Nat.mul_le_mul_left i (show 2*(j-3)+1 ≤ 2*j by omega)).trans_eq (by ring))
  · exact fun S hf _ => eval_jetNumerator F S hf

/-- In a last-linear graph the separant is independent of the last
variable. This recurrence uses just one denominator per derivative. -/
def linearJet (F : Row 4) : ℕ → Row 4
  | 0 => MvPolynomial.X 0
  | i+1 => flowNumerator F (linearJet F i) -
      (i : Row 4) * partialFlow (separant F) * linearJet F i

theorem linear_eval (hlin : (shape F).t = 1) {S : Polynomial Geom}
    (hf : atJet F S = 0) (hs : atJet (separant F) S ≠ 0) (i : ℕ) :
    atJet (linearJet F i) S = atJet (separant F) S ^ i * Polynomial.derivative^[i] S := by
  have zero : separant (separant F) = 0 := by
    apply MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero
    have h := MvPolynomial.degreeOf_pderiv_le_sub_one 3 F
    rw [show F.degreeOf 3 = 1 from hlin] at h
    exact Nat.eq_zero_of_le_zero h
  have der : atJet (partialFlow (separant F)) S = Polynomial.derivative (atJet (separant F) S) := by
    have h := eval_flowNumerator F (separant F) S hf
    rw [flowNumerator,zero,mul_zero,sub_zero] at h
    change MvPolynomial.eval (K1_13.jet S : Fin 4 → Polynomial Geom) (_ * _) = _ at h
    rw [map_mul] at h
    exact mul_left_cancel₀ hs h
  induction i with
  | zero => simp [linearJet,atJet,K1_13.jet]
  | succ i ih =>
    rw [linearJet,Function.iterate_succ_apply']
    change MvPolynomial.eval (K1_13.jet S : Fin 4 → Polynomial Geom) (_ - _) = _
    rw [map_sub,map_mul,map_mul,map_natCast]
    change atJet (flowNumerator F (linearJet F i)) S -
      (i : Polynomial Geom) * atJet (partialFlow (separant F)) S * atJet (linearJet F i) S = _
    rw [eval_flowNumerator F _ S hf,der,ih,Polynomial.derivative_mul]
    cases i with
    | zero => simp
    | succ i =>
      rw [Polynomial.derivative_pow,Nat.succ_sub_one,Polynomial.C_eq_natCast]
      simp only [pow_succ]
      push_cast
      ring

private theorem partial_bounds (P : Row 4) :
    weightedTotalDegree (1 : Fin 4 → ℕ) (partialFlow P) ≤ weightedTotalDegree (1 : Fin 4 → ℕ) P ∧
    weightedTotalDegree Fin.val (partialFlow P) ≤ weightedTotalDegree Fin.val P + 1 := by
  have hx : ∀ m ∈ P.support, (P.coeff m).natDegree ≤
      P.support.sup (fun m => (P.coeff m).natDegree) := fun _ hm => Finset.le_sup (f := fun m => (P.coeff m).natDegree) hm
  rw [MvPolynomial.weightedTotalDegree_one,MvPolynomial.weightedTotalDegree_one,
    ← indexDegree_eq,← indexDegree_eq]
  have h := Koala6978.Jet4.Subcase2bAncAux.partialFlow_xdeg_props
    (P := P) (B := P.totalDegree) (J := K1_13.indexDegree P) le_rfl le_rfl hx
  exact ⟨h.1,h.2.1⟩

private theorem linear_weight (wgt : Fin 4 → ℕ) (v B : ℕ)
    (hF : weightedTotalDegree wgt F ≤ B) (hs : wgt 3 ≤ B)
    (hD : ∀ G : Row 4, weightedTotalDegree wgt (partialFlow G) ≤ weightedTotalDegree wgt G + v)
    (hstep : wgt 3 ≤ B - wgt 3 + v + wgt 0 ∨ wgt = Fin.val)
    (i : ℕ) :
    weightedTotalDegree wgt (linearJet F i) ≤ wgt 0 + i*(B-wgt 3+v) := by
  have sep := (topPartial_bound wgt F).trans (Nat.sub_le_sub_right hF (wgt 3))
  induction i with
  | zero =>
    simpa only [linearJet,zero_mul,add_zero] using
      K1_13_7_1.weight_X_le (R := Polynomial Geom) wgt 0
  | succ i ih =>
    rw [linearJet,flowNumerator,Nat.succ_mul]
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply Submodule.sub_mem
    · apply Submodule.sub_mem
      · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
        exact (weightedTotalDegree_mul_le _ _ _).trans
          ((Nat.add_le_add sep ((hD _).trans (Nat.add_le_add_right ih _))).trans (by omega))
      · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
        by_cases fit : wgt 3 ≤ wgt 0 + i*(B-wgt 3+v)
        · exact (weightedTotalDegree_mul_le _ _ _).trans
            ((Nat.add_le_add ((hD F).trans (Nat.add_le_add_right hF _))
              ((topPartial_bound _ _).trans (Nat.sub_le_sub_right ih _))).trans (by omega))
        have hz : separant (linearJet F i) = 0 := by
          rcases hstep with h | rfl
          · have : i = 0 := by
              by_contra hn
              have := Nat.le_mul_of_pos_left (B-wgt 3+v) (Nat.pos_of_ne_zero hn)
              omega
            subst i
            simp [linearJet,separant]
          · have small := ih.trans_lt (lt_of_not_ge fit)
            have low := K1_13_7_1.top_le_index (linearJet F i)
            apply MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero
            change weightedTotalDegree Fin.val (linearJet F i) < 3 at small
            omega
        rw [hz,mul_zero,MvPolynomial.weightedTotalDegree_zero]
        exact Nat.zero_le _
    · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
      apply (weightedTotalDegree_mul_le _ _ _).trans
      rw [← map_natCast (MvPolynomial.C : Polynomial Geom →+* Row 4)]
      exact (Nat.add_le_add
        ((K1_13_7_1.weight_const_mul_le _ _ _).trans ((hD _).trans (Nat.add_le_add_right sep _)))
        ih).trans (by omega)

theorem graph_recurrence (hb : 0 < b) (hj : 2 ≤ j)
    (h₁ : weightedTotalDegree 1 F ≤ b) (h₂ : weightedTotalDegree Fin.val F ≤ j+1)
    (hlin : (shape F).t = 1) : Recurrence F b j 1 (linearJet F) := by
  refine ⟨(topPartial_bound 1 F).trans (Nat.sub_le_sub_right h₁ 1),?_,?_,?_,?_⟩
  · exact (topPartial_bound Fin.val F).trans
      ((Nat.sub_le_sub_right h₂ 3).trans (by omega))
  · intro i
    have h := linear_weight 1 0 b h₁ hb (fun G => (partial_bounds G).1)
      (Or.inl (show 1 ≤ b-1+0+1 by omega)) i
    simpa only [one_mul,Pi.one_apply,add_zero] using h
  · intro i
    have h := linear_weight Fin.val 1 (j+1) h₂ (show 3 ≤ j+1 by omega)
      (fun G => (partial_bounds G).2) (Or.inr rfl) i
    change weightedTotalDegree Fin.val (linearJet F i) ≤ 0+i*(j+1-3+1) at h
    rw [zero_add] at h
    rw [one_mul]
    exact h.trans (Nat.mul_le_mul_left i (by omega))
  · intro S hf hs i
    rw [one_mul]
    exact linear_eval hlin hf hs i

theorem physical_regular (hF : Proof05.Represents g F) (hg : g ∈ mark s a)
    (hs : pderiv 3 g ∉ mark s a) :
    atJet F (extend (s a)) = 0 ∧ atJet (separant F) (extend (s a)) ≠ 0 := by
  refine ⟨Proof05.row_mem.mp (hF.mem hg),?_⟩
  intro h
  obtain ⟨v,hv,eq⟩ := hF.eq
  have mem : Part25.nativeRow (separant F) ∈ mark s a := Proof05.row_mem.mpr h
  rw [Proof05.row_sep,eq,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,zero_mul,zero_add] at mem
  exact hs ((Ideal.unit_mul_mem_iff_mem _
    ((isUnit_iff_ne_zero.mpr hv).map MvPolynomial.C)).mp mem)

theorem direct_reads (hi : Irreducible g) (sl : Proof06.Slope g b j)
    (on : Regular Γ s g P A) : Reads b (j+1) 2 s A := by
  obtain ⟨F,hF⟩ := Proof05.representative hi
  have hb : weightedTotalDegree 1 F ≤ b := by
    rw [MvPolynomial.weightedTotalDegree_one]
    change (shape F).b ≤ b
    rw [hF.shape_eq,shape4_b_eq]
    exact sl.total
  have hj : weightedTotalDegree Fin.val F ≤ j+1 := by
    rw [← indexDegree_eq]
    change (shape F).j ≤ j+1
    rw [hF.shape_eq]
    exact sl.index
  exact (direct_recurrence sl.pos sl.top hb hj).read (by decide) sl.pos fun _ ha =>
    physical_regular hF ((on.2.2 _ ha).1 on.2.1) (on.2.2 _ ha).2

theorem graph_reads (h : Graph f g) (on : Regular Γ s g P A) :
    Reads (shape4 f).b (shape4 f).j 1 s A := by
  obtain ⟨F,hF⟩ := Proof05.representative h.chart
  have hb : weightedTotalDegree 1 F ≤ (shape4 f).b := by
    rw [MvPolynomial.weightedTotalDegree_one]
    change (shape F).b ≤ _
    rw [hF.shape_eq]
    exact h.b
  have hj : weightedTotalDegree Fin.val F ≤ (shape4 f).j+1 := by
    rw [← indexDegree_eq]
    change (shape F).j ≤ _
    rw [hF.shape_eq]
    exact h.j
  have pos : 0 < (shape4 f).b := one_le_totalDegree_of_irreducible h.left
  have lin : (shape F).t = 1 := by rw [hF.shape_eq,h.linear]
  exact (graph_recurrence pos h.index hb hj lin).read (by decide) pos fun _ ha =>
    physical_regular hF ((on.2.2 _ ha).1 on.2.1) (on.2.2 _ ha).2

end ReadRows

section LocalOrder

open Koala6978.Jet4.AlgGeo (cycleWeight)
variable {b j d : ℕ} {A Δ : Finset K}

theorem Reads.restrict (h : Reads b j d s Δ) (sub : A ⊆ Δ) : Reads b j d s A := by
  intro m hm hm'
  obtain ⟨D,hd,N,hn,e⟩ := h m hm hm'
  exact ⟨D,hd,N,hn,fun a ha => e a (sub ha)⟩

/-- Pure local intersection assertion, for arbitrary native maximal
ideals. It involves neither the message word nor any counting constant. -/
def LocalOrder (P : Surface) : Prop :=
  ∀ x : Jets, x ∉ P → ∀ r : ℕ, 0 < r →
    let J := P ⊔ Ideal.span {x}
    ∀ M : Surface, M.IsMaximal → P ≤ M → x ∈ M ^ r ⊔ P →
      ∃ n : Surface → ℕ,
        r ≤ ∑ C ∈ J.minimalPrimesFinset, cycleWeight J C * n C ∧
        ∀ C ∈ J.minimalPrimesFinset, 0 < n C → C < M ∧ AtLeast C M (n C)

/-- Combine the Taylor readings with the pointwise local intersection inequality. -/
theorem site_of_local_order (hv : Positive b j) (hm : Part19.Messages6979 w Γ s)
    (hp : P.IsPrime) (fin : FiniteSize hv P) (sub : Δ ⊆ Γ)
    (on : ∀ a ∈ Δ, P ≤ mark s a) (hd : 0 < d)
    (read : Reads b j d s Δ) (localOrder : LocalOrder P) :
    LastSite hv s P Δ (d*lam) := by
  refine site_of_orders hv hm sub hp fin hd ?_
  intro x hx r hr contacts
  have per (a) (ha : a ∈ Δ) := localOrder x hx r hr (mark s a)
    (by rw [mark_eq]; exact Part26.nativeMark_maximal _) (on a ha) (contacts a ha)
  choose! n hn using per
  refine ⟨fun C a => n a C,fun a ha => (hn a ha).1,?_⟩
  intro C hC
  let B := supportLabels Δ (fun a => n a C)
  have subB : B ⊆ Δ := filter_subset _ _
  have ht (a) (ha : a ∈ B) := (hn a (subB ha)).2 C hC (mem_filter.mp ha).2
  exact ⟨fun a ha => (ht a ha).2,
    values_of_reads hv (hm.mono (subB.trans sub)) (read.restrict subB)
      (fun a ha => (ht a ha).1)⟩

theorem direct_site (hm : Part19.Messages6979 w Γ s) (hi : Irreducible g)
    (sl : Proof06.Slope g b j) (hv : Positive b (j+1)) (hp : P.IsPrime)
    (fin : FiniteSize hv P) (on : Regular Γ s g P Δ) (lo : LocalOrder P) :
    LastSite hv s P Δ (2*lam) := by
  simpa only [Nat.cast_ofNat] using site_of_local_order hv hm hp fin on.1
    (fun a ha => (on.2.2 a ha).1) (by decide : 0 < 2) (direct_reads hi sl on) lo

theorem graph_site (hm : Part19.Messages6979 w Γ s) (h : Graph f g)
    (hv : Positive (shape4 f).b (shape4 f).j) (hp : P.IsPrime) (fin : FiniteSize hv P)
    (on : Regular Γ s g P Δ) (lo : LocalOrder P) : LastSite hv s P Δ lam := by
  simpa only [Nat.cast_one,one_mul] using site_of_local_order hv hm hp fin on.1
    (fun a ha => (on.2.2 a ha).1) (by decide : 0 < 1) (graph_reads h on) lo

end LocalOrder

section StableCurves

open Part23 (delta)

variable {b j d : ℕ} {Δ : Finset K}

/-- A sufficient geometric input for secondary incidences. The curves
may overlap and the budget uses their actual filtered coefficients. -/
def CurveCover (hv : Positive b j) (P : Surface) (s : Messages) (Δ : Finset K) :=
  ∃ (T : Finset Surface) (A : Surface → Finset K),
    Δ ⊆ T.biUnion A ∧
    (∀ C ∈ T, A C ⊆ Δ ∧ C.IsPrime ∧ (∃ z, Part23.Upper (slices hv) C 1 z) ∧
      ∀ a ∈ A C, C < mark s a ∧ AtLeast C (mark s a) 1) ∧
    ∑ C ∈ T, delta (slices hv) C 1 ≤ 8 * size hv P

theorem covered_count (hv : Positive b j) (hm : Part19.Messages6979 w Γ s)
    (sub : Δ ⊆ Γ) (hd : 0 < d) (read : Reads b j d s Δ)
    (cover : CurveCover hv P s Δ) :
    (Δ.card : ℝ) ≤ (d : ℝ)*lam*8*size hv P := by
  obtain ⟨T,A,cov,curves,budget⟩ := cover
  have total : Δ.card ≤ ∑ C ∈ T, (A C).card :=
    (card_le_card cov).trans card_biUnion_le
  calc
    _ ≤ ∑ C ∈ T, ((A C).card : ℝ) := by exact_mod_cast total
    _ ≤ ∑ C ∈ T, (d : ℝ)*lam*delta (slices hv) C 1 := by
      refine sum_le_sum fun C hC => ?_
      obtain ⟨sub',hp,⟨z,fin⟩,marks⟩ := curves C hC
      have values := values_of_reads hv (hm.mono (sub'.trans sub)) (read.restrict sub')
        (fun a ha => (marks a ha).1)
      simpa using curve_price hv hm (sub'.trans sub) hp fin (fun _ => 1)
        (fun a ha => (marks a ha).2) hd values
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc ((d : ℝ)*lam)]
      exact mul_le_mul_of_nonneg_left budget (mul_nonneg (Nat.cast_nonneg _) lam_pos.le)

/-- This hypothesis has no estimate on the number of labels. It asks for
the intersection cycles of a stable component at its secondary marks. -/
def StableCurves (w : Word) (Γ : Finset K) (s : Messages) :=
  ∀ {b j : ℕ} (hv : Positive b j) (P : Surface), FiniteSize hv P →
    ∀ g, Irreducible g → InBox (shape4 g) ⟨386,168,51⟩ →
    ∀ Δ : Finset K, Δ.Nonempty → Regular Γ s g P Δ →
    ∀ d, 0 < d → Reads b j d s Δ →
    Proof06.Stable (flow g) P → Proof06.Survivor (Part21.U w) P →
    ∀ F, Proof05.Represents g F → (∀ a ∈ Δ, Proof06.secondary P F s a) →
    CurveCover hv P s Δ

theorem local_counts (hv : Positive b j) (hm : Part19.Messages6979 w Γ s)
    (hp : P.IsPrime) (fin : FiniteSize hv P) (hi : Irreducible g)
    (box : InBox (shape4 g) ⟨386,168,51⟩) (hn : Δ.Nonempty)
    (on : Regular Γ s g P Δ) (hd : 0 < d) (read : Reads b j d s Δ)
    (lo : LocalOrder P) (cov : StableCurves w Γ s) (long : Prop) :
    LocalCounts hv w s P g Δ (d*lam) long := by
  refine ⟨site_of_local_order hv hm hp fin on.1 (fun a ha => (on.2.2 a ha).1)
    hd read lo,?_⟩
  intro _ st surv F rep sec
  exact covered_count hv hm on.1 hd read (cov hv P fin g hi box Δ hn on d hd read st surv F rep sec)

theorem pair_height (h : Proof06.Pair g q) (hP : (Ideal.span {g,q}).IsMinimalPrime P) :
    P.height = 2 := by
  obtain ⟨«Z»,hz,he⟩ := Proof06.exists_lift hP.isPrime
  exact (h.lift hP hz he).native_height

theorem PointCounts.of_order (hm : Part19.Messages6979 w Γ s)
    (hi : Irreducible f) (box : InBox (shape4 f) ⟨386,167,51⟩)
    (lower : (shape4 f).t = 0 → ∀ F, Proof05.Represents f F →
      ((lowerBoundary Γ s F).card : ℝ) ≤ lowBoundary (shape4 f).b)
    (missed : 0 < (shape4 f).t → 2 ≤ (shape4 f).b →
      ((boundary Γ s f).card : ℝ) ≤ topBoundary (shape4 f).b)
    (lo : ∀ P : Surface, P.IsPrime → P.height = 2 → f ∈ P → LocalOrder P)
    (cov : StableCurves w Γ s) : PointCounts w Γ s f := by
  refine ⟨lower,missed,?_,?_,?_⟩
  · intro F g _ h _ hv P hP fin hn _
    have hg : g ∈ P := hP.le (Ideal.subset_span (by simp))
    have hf : f ∈ P := hP.le (Ideal.subset_span (by simp))
    have on := (piece_regular (Γ := Γ) (s := s) (w := w) hg).1
    simpa only [Nat.cast_one,one_mul] using local_counts hv hm hP.isPrime fin h.chart h.box
      hn on (by decide : 0 < 1) (graph_reads h on) (lo P hP.isPrime (pair_height h.pair hP) hf) cov True
  · intro ht _ _ q hq hv P hP fin hn _
    have hf : f ∈ P := hP.le (Ideal.subset_span (by simp))
    have on := (piece_regular (Γ := Γ) (s := s) (w := w) hf).1
    have wide : InBox (shape4 f) ⟨386,168,51⟩ :=
      ⟨box.1,box.2.1.trans (by decide : 167 ≤ 168),box.2.2⟩
    simpa only [Nat.cast_ofNat] using local_counts hv hm hP.isPrime fin hi wide hn on
      (by decide : 0 < 2) (direct_reads hi (slope hi box ht) on)
      (lo P hP.isPrime (pair_height hq.toPair hP) hf) cov
      (delay w f < 2*mult f q P ∧ 3 ≤ mult f q P)
  · intro ht _ hv P hP fin hn g pre on
    have hf : f ∈ P := hP.le (Ideal.subset_span (by simp))
    simpa only [Nat.cast_ofNat] using local_counts hv hm hP.isPrime fin pre.pair.irred
      pre.box hn on (by decide : 0 < 2) (direct_reads pre.pair.irred pre.fit on)
      (lo P hP.isPrime (pair_height pre.pair pre.other) hf) cov True

end StableCurves

end
end Koala6979.Crit01
