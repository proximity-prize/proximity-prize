-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart132

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
abbrev J := Fin 3
abbrev Space (E : Type) [CommRing E] := MvPolynomial J E
abbrev Series := Space (Polynomial K)
abbrev Forms := Space Generic
abbrev gen := MvPolynomial.map (σ := J) toGeneric
def jet (g : Decoders) (z : K) (j : J) := Polynomial.hasseDeriv j.val (g z)
def atJet (g : Decoders) (z : K) := toGeneric ∘ jet g z
theorem jet0 (g : Decoders) (z : K) : jet g z 0 = g z := by
  change Polynomial.hasseDeriv 0 _ = _
  simp
theorem to_curve (g : Decoders) (z : K) (p : Series) :
    eval (atJet g z) (gen p) = toGeneric (eval (jet g z) p) := by
  rw [atJet,gen,eval_map,eval₂_comp]
def wt : J → ℕ := ![55,178,356]
def group (j : J) : Fin 2 := if j = 0 then 0 else 1
def cost (k : Fin 2) : J → ℕ := fun j => wt j * colour group k j
def Bound {E : Type} [CommRing E] (n : ℕ) (p : Space E) : Prop :=
  ∀ k : Fin 2, WeightCap (cost k) n p
def send : DifferentialPolynomial K 2 →+* Series :=
  eval₂Hom (C.comp Polynomial.C) (fun j => j.elim (C Polynomial.X) (fun i => MvPolynomial.X i))
def back : Series →+* DifferentialPolynomial K 2 :=
  eval₂Hom (Polynomial.eval₂RingHom C (MvPolynomial.X none))
    (fun i => MvPolynomial.X (some i))
theorem rewind (p : DifferentialPolynomial K 2) : back (send p) = p := by
  suffices back.comp send = RingHom.id _ from DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [back,send,Polynomial.eval₂RingHom]
  rintro (_|j) <;> simp [back,send,Polynomial.eval₂RingHom]
theorem sent (p : DifferentialPolynomial K 2) (g : Decoders) (z : K) :
    eval (jet g z) (send p) = differentialSpecialization p (g z) := by
  suffices (eval (jet g z)).comp send =
    (differentialSpecializationHom (d:=2) (g z)).toRingHom from DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [send,differentialSpecializationHom]
  rintro (_|j) <;> simp [send,jet,differentialSpecializationHom]
theorem sent_cap {u : InExp 2} (hu : totalJetDegree u ≤ 178)
    (hv : fullDerivativeJetWeight u ≤ 55) (c : K) :
    Bound 9790 (send (monomial u c)) := by
  intro k
  fin_cases k
  · apply WeightCap.mono (m := 0 + Finsupp.weight (Geometry.fee 2 0 55 0) u)
    · apply WeightCap.term
      · rw [send,eval₂Hom_C,RingHom.comp_apply]
        exact WeightCap.const _
      rintro (_|j) <;> rw [send,eval₂Hom_X']
      · exact WeightCap.const _
      apply (WeightCap.var _).mono
      fin_cases j <;> simp [cost,group,colour,wt,Geometry.fee, Fin.ext_iff]
    rw [Geometry.fee_eval]
    omega
  · apply WeightCap.mono (m := 0 + Finsupp.weight (Geometry.fee 2 0 0 178) u)
    · apply WeightCap.term
      · rw [send,eval₂Hom_C,RingHom.comp_apply]
        exact WeightCap.const _
      rintro (_|j) <;> rw [send,eval₂Hom_X']
      · exact WeightCap.const _
      apply (WeightCap.var _).mono
      fin_cases j <;> simp [cost,group,colour,wt,Geometry.fee, Fin.ext_iff]
    rw [Geometry.fee_eval]
    omega
end Koala73.Slices.Orbit.Rect
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
attribute [local irreducible] source
theorem support_fee {L D : ℕ} {p : DifferentialPolynomial K 2}
    (h : ∀ e ∈ p.support, e ∈ source 2 55 178 L D) : Bound 9790 (send p) := by
  intro k
  rw [as_sum p,map_sum]
  refine WeightCap.sum fun u hu => ?_
  have hv := Koala73.source_bounds (d := 2) (W := 55) (B := 178) (L := L) (K := D) (h u hu)
  exact sent_cap hv.1 hv.2.1 _ k
theorem generic_eq {H : ℕ} (h : Packet r g t a) (hd : a ≤ d)
    (hm : 0 < m) (cut : ℕ → ℕ) (hs : 262144 * billShift 2 55 178 m H cut <
    srcShift 2 55 178 (m*176547) d H) :
    ∃ p : Series, p ≠ 0 ∧ Bound 9790 p ∧ ∀ z ∈ t, eval (jet g z) p = 0 := by
  have hu : ∑ _ : I, billShift 2 55 178 m H cut <
      srcShift 2 55 178 (m*176547) d H := by
    rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
    exact hs
  let w : I → Polynomial K := fun i => Polynomial.C (r i)
  have hw : ∀ i, (w i).natDegree ≤ 1 := by intro i;simp [w]
  obtain ⟨L,_,hc⟩ := nonuniform P1.node w hw (fun _ => m) (fun _ => cut) hu
  let q := MvPolynomial.map (Polynomial.evalRingHom (0:K)) L.Q
  refine ⟨send q,fun he => L.unit 0 ((rewind q).symm.trans (by rw [he,map_zero])),?_,?_⟩
  · refine support_fee (p:=q) (L:=m*176547) (D:=d) (fun u hu => L.support u ?_)
    exact support_map_subset (Polynomial.evalRingHom (0:K)) L.Q hu
  intro z hz
  rw [sent]
  apply apply_orders P1.node w L (fun _ => m) hc (Nat.mul_pos hm (by decide)) 0 (g z)
    ((h.degree z hz).trans hd) (marks r (g z))
  · rw [sum_const,smul_eq_mul,mul_comm m]
    exact Nat.mul_le_mul_right m (h.mass z hz)
  intro i hi
  rw [show w i = Polynomial.C (r i) from rfl,Polynomial.eval_C]
  exact (mem_filter.mp hi).2
theorem equation (h : Packet r g t a) (hd : a ≤ 127606) :
    ∃ p : Series, p ≠ 0 ∧ Bound 9790 p ∧ ∀ z ∈ t, eval (jet g z) p = 0 :=
  generic_eq h hd (m:=129) (by decide) _ RectNum73.shifted
theorem injective (h : Packet r g t a) : Set.InjOn (atJet g) (t : Set K) := by
  intro x hx y hy he
  have hv : toGeneric (jet g x 0) = toGeneric (jet g y 0) := congrFun he 0
  rw [jet0,jet0] at hv
  exact h.inj hx hy (injGeneric hv)
theorem wpos (i : J) : 0 < wt i := by fin_cases i <;> decide
theorem wsz (i : J) : wt i ≤ 356 := by fin_cases i <;> decide
theorem wchar (i : J) : (wt i : Generic) ≠ 0 := by
  have hk : (wt i : K) ≠ 0 := fun hz => Nat.not_dvd_of_pos_of_lt (wpos i)
    ((wsz i).trans_lt (by decide : 356 < 2130706433))
    ((CharP.cast_eq_zero_iff K 2130706433 _).mp hz)
  simpa using (map_ne_zero_iff (toGeneric.comp Polynomial.C)
    (toGeneric.comp Polynomial.C).injective).mpr hk
end Koala73.Slices.Orbit.Rect
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
abbrev At := J → Generic
abbrev Seg := Blocks group
abbrev ProductRing := MvPolynomial Seg Generic
abbrev budget : ℕ := 380000 * 9790
def rateD (j : ℕ) := if j = 3 then 9792 else budget
theorem min_rate (j : ℕ) : 9792 ≤ rateD j := by
  rw [rateD];split <;> decide
theorem axis_size : Nat.card J = 3 := by simp [J]
theorem bill : GraphBill group 3 := by
  intro n
  let b : Fin 2 → ℕ := fun i => if i=0 then 1 else 2
  have he : (∏ i, (n + Fintype.card (Block group i)).choose (Fintype.card (Block group i))) =
      ∏ i, (n + b i).choose (b i) := by
    apply prod_congr rfl
    intro i _
    have h : Fintype.card (Block group i) = b i := by fin_cases i <;> decide +kernel
    rw [h]
  rw [axis_size]
  refine le_trans (le_of_eq ?_) (show (∏ i, (n + b i).choose (b i)) ≤ _ from ?_)
  · convert he using 1
    simp only [←Nat.card_eq_fintype_card]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  norm_num [b]
  have ht := Nat.add_one_mul_choose_eq (n+2) 2
  rw [show n+3=n+2+1 by omega,mul_comm 3]
  exact (Nat.mul_le_mul_right _ (show n+1 ≤ n+2+1 by omega)).trans_eq ht
theorem lift_cost {p : Forms} (h : Bound n p) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ n ∧ seg group Q = pull wt c p := by
  exact seg_lift (b := group) (fun i => WeightCap.power (h i) c)
structure Grid (g : Decoders) (t : Finset K) (L : ℕ) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated L (T.image (segPoint group)) P
  projected : ∀ x ∈ T, ∃ z ∈ t, project wt c x = atJet g z
theorem price (h : Packet r g t a) :
    allowance rateD (Nat.card J) * 3 < t.card * ∏ i, wt i := by
  rw [axis_size]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ h.large)
  rw [show (∏ i : J, wt i) = 55*178*356 by norm_num [wt,Fin.prod_univ_succ,J]]
  decide +kernel
end Koala73.Slices.Orbit.Rect
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
theorem Grid.lower_dimension (V : Grid g t (9792)) {p : Forms}
    (hne : p ≠ 0) (hp : Bound 9790 p) (hz : ∀ z ∈ t, eval (atJet g z) p = 0) :
    dim V.P ≤ 2 := by
  obtain ⟨Q,hQ,heq⟩ := lift_cost hp V.c
  have hc : 1 < ((9792 : ℕ) : ℚ) := by exact_mod_cast (show 1 < 9792 by omega)
  have hd : (Fintype.card (Fin 2) : ℚ) < ((9792 : ℕ) : ℚ) := by
    rw [Fintype.card_fin]; exact_mod_cast (show 2 < 9792 by omega)
  have hm : Q ∈ V.P := by
    refine V.dense.impose (by linarith) (by decide : 0 < 1) ?_ ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      obtain ⟨z,hz',hproj⟩ := V.projected y hy
      rw [thick_one,aeval_eq_eval,seg_eval,heq,eval_pull,hproj,hz z hz']
    · rw [Nat.cast_one,mul_one]
      exact_mod_cast (hQ.trans_lt (show 9790 < 9792 by omega))
  have hP : (graph group Generic).IsPrime := RingHom.ker_isPrime _
  have hn : Q ∉ graph group Generic := by
    rw [graph,RingHom.mem_ker,heq]
    exact (map_ne_zero_iff _ (pull_injective _ wpos _)).mpr hne
  have hu := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hP (f := Q) hn le_rfl).1
  have hr : dim V.P ≤ dim (graph group Generic ⊔ Ideal.span {Q}) :=
    natDegree_affineHilbertPolynomial_le_of_le
      (sup_le (V.dense.graph_le hc hd) ((Ideal.span_singleton_le_iff_mem _).mpr hm))
  exact (hr.trans hu).trans_eq (congrArg (· - 1) ((graph_dim _).trans axis_size))
abbrev Cloud (g : Decoders) (t : Finset K) := Grid g t budget
theorem choose (h : Packet r g t a) {p : Forms}
    (hne : p ≠ 0) (hp : Bound 9790 p) (hz : ∀ z ∈ t, eval (atJet g z) p = 0) :
    Nonempty (Cloud g t) := by
  have hcard := price h
  rw [← Finset.card_image_of_injOn (injective h)] at hcard
  obtain ⟨c,T,hT,hproj⟩ := full_fibres wpos wchar (t.image (atJet g))
  rw [← hT] at hcard
  let R' := rateD
  let y : ℕ → ℚ := fun i => (allowance R' i : ℚ)
  have hpos (i : ℕ) : 0 < y i := by
    unfold y
    exact_mod_cast (allowance_pos R' (fun j => lt_of_lt_of_le (by decide) (min_rate j)) i)
  obtain ⟨P,hcl,hu⟩ := bill.choose (T := T) (p := y) (by simp [y,allowance]) hpos
    (by unfold y; exact_mod_cast hcard)
  have hv : Concentrated (R' (dim P)) (T.image (segPoint group)) P := by
    refine ⟨y,hpos,?_,hcl⟩
    change (allowance R' (dim P - 1) : ℚ) * R' (dim P) ≤ allowance R' (dim P)
    suffices hh : allowance R' (dim P - 1) * R' (dim P) = allowance R' (dim P) by
      exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  have hm : ∀ x ∈ T, ∃ z ∈ t, project wt c x = atJet g z := by
    intro x hx
    obtain ⟨z,hz,hv⟩ := mem_image.mp (hproj x hx)
    exact ⟨z,hz,hv.symm⟩
  by_cases hd : dim P = 3
  · have hr : R' (dim P) = 9792 := by simp [R',rateD,hd]
    rw [hr] at hv
    let V : Grid g t (9792) := ⟨c,T,P,hv,hm⟩
    have hh : dim P ≤ 2 := V.lower_dimension hne hp hz
    omega
  · have hr : R' (dim P) = budget := by simp [R',rateD,hd]
    rw [hr] at hv
    exact ⟨⟨c,T,P,hv,hm⟩⟩
theorem Bound.mapped {p : Series} (hp : Bound n p) (φ : Polynomial K →+* Generic) :
    Bound n (MvPolynomial.map φ p) := fun k => (hp k).mapped _
theorem sample (h : Packet r g t a) {p : Series} (hn : p ≠ 0) (hc : Bound 9790 p)
    (hv : ∀ z ∈ t, eval (jet g z) p = 0) : Nonempty (Cloud g t) := by
  refine choose h ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
    (hc.mapped toGeneric) (fun z hz => ?_)
  rw [to_curve,hv z hz,map_zero]
end Koala73.Slices.Orbit.Rect
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
namespace Grid
variable (V : Cloud g t)
abbrev population := V.T.image (segPoint group)
abbrev sample := sites V.population V.P
def labels : Finset K := t.filter fun z =>
  ∃ x, segPoint group x ∈ V.sample ∧ project wt V.c x = atJet g z
theorem sub : V.labels ⊆ t := filter_subset _ _
theorem labelled (y : Seg → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = segPoint group x ∧ project wt V.c x = atJet g z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
set_option linter.unusedSectionVars false in
include V in
theorem large : (Fintype.card (Fin 2) : ℚ) < budget := by
  rw [Fintype.card_fin]
  exact_mod_cast (show 2 < budget by decide)
set_option linter.unusedSectionVars false in
include V in
theorem one_lt : 1 < (budget : ℚ) := by
  exact_mod_cast (show 1 < budget by decide)
set_option linter.unusedSectionVars false in
include V in
theorem pay_pos : 0 < (budget : ℚ) := by linarith [V.one_lt]
def floor : Ideal (Forms) := V.P.comap (lineLift group)
def locus : Ideal (Forms) := downstairs wt V.c V.floor
theorem prime : V.locus.IsPrime := prime_down (V.dense.prime.comap _)
variable {p : Forms}
theorem on {z : K} (hp : p ∈ V.locus) (hz : z ∈ V.labels) :
    eval (atJet g z) p = 0 := by
  obtain ⟨x,hx,he⟩ := (mem_filter.mp hz).2
  have hv := (mem_filter.mp hx).2 _ (show lineLift group (pull wt V.c p) ∈ V.P from hp)
  rwa [aeval_eq_eval,seg_back,eval_pull,he] at hv
theorem identity (h : Bound n p) (he : n < budget) (hv : ∀ z ∈ V.labels, eval (atJet g z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := lift_cost h V.c
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,seg_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt he
  have hm' := V.dense.graph_mod V.one_lt V.large Q
  rw [hq] at hm'
  change lineLift group (pull wt V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
end Grid
end Koala73.Slices.Orbit.Rect
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
structure Regular (V : Cloud g t) (i : J) (p : Series) : Prop where
  zero : gen p ∈ V.locus
  cap : Bound 9790 p
  last : ∀ j ∈ p.vars, j.val ≤ i.val
  diff : gen (pderiv i p) ∉ V.locus
theorem low_total {q : Forms} (hp : Bound 9790 q) : q.totalDegree ≤ 19580 := by
  apply Finset.sup_le
  intro e he
  have h₀ := hp 0 e he
  have h₁ := hp 1 e he
  change Finsupp.degree e ≤ 19580
  rw [Finsupp.degree_eq_weight_one]
  refine le_trans ?_ (Nat.add_le_add h₀ h₁)
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [smul_eq_mul,← mul_add]
  apply Nat.mul_le_mul_left
  have hh := wpos j
  unfold cost colour
  rcases show group j = 0 ∨ group j = 1 from by omega with h | h <;> simp [h] <;> omega
theorem reduce (V : Cloud g t) (hn : gen p ≠ 0) (hv : gen p ∈ V.locus)
    (hp : Bound 9790 p) (m : ℕ) (hm : (gen p).totalDegree ≤ m) :
    ∃ i q, Regular V i q := by
  induction m using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    have hu : (gen p).vars.Nonempty := by
      by_contra hx
      have he := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hx)
      have hc : (gen p).coeff 0 ≠ 0 := fun hz => hn (by rw [he,hz,map_zero])
      have hunit : IsUnit (gen p) := he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
      exact V.prime.ne_top (Ideal.eq_top_of_isUnit_mem V.locus hv hunit)
    let i := (gen p).vars.max' hu
    have hi : i ∈ (gen p).vars := max'_mem _ _
    let q := pderiv i p
    by_cases hq : gen q ∈ V.locus
    · have hd : (gen p).totalDegree < 2130706433 := (low_total (hp.mapped toGeneric)).trans_lt (by decide : 19580 < 2130706433)
      have he : gen q = pderiv i (gen p) := by rw [gen,←pderiv_map]
      have ha := active_partial hd hi
      have hb := partial_degree _ ha
      exact ih (gen q).totalDegree (by rw [he]; omega) (by rwa [he]) hq
        (fun k => ((hp k).pd _).mono (Nat.sub_le ..)) le_rfl
    refine ⟨i,p,hv,hp,fun j hj => ?_,hq⟩
    have hh : j ∈ (gen p).vars := by rwa [gen,vars_map_of_injective _ injGeneric]
    exact show j ≤ i from le_max' _ _ hh
theorem regular (h : Packet r g t a) (hd : a ≤ 127606) :
    ∃ (V : Cloud g t), ∃ i p, Regular V i p := by
  obtain ⟨p,hn,hc,hv⟩ := equation h hd
  obtain ⟨V⟩ := sample h hn hc hv
  have he : gen p ∈ V.locus := by
    apply V.identity (hc.mapped toGeneric) (by decide)
    intro z hz
    rw [to_curve,hv z (V.sub hz),map_zero]
  exact ⟨V,reduce V ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
    he hc _ le_rfl⟩
end Koala73.Slices.Orbit.Rect
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
def curve (i : J) (g : Decoders) (z : K) (j : J) := if j.val ≤ i.val then jet g z j else 0
def stride (i j : J) : Series :=
  if h : j.val < i.val then
    C ((j.val + 1 : ℕ) : Polynomial K) * MvPolynomial.X (⟨j.val+1,by unfold J at *;omega⟩ : J)
  else 0
theorem stride_zero (i : J) : stride i i = 0 := by simp [stride]
theorem stride_eval (i : J) (g : Decoders) (z : K) (j : J) (ht : j ≠ i) :
    eval (curve i g z) (stride i j) = Polynomial.derivative (curve i g z j) := by
  by_cases he : j.val < i.val
  · simp only [stride,he,dite_true,map_mul,eval_C,eval_X,curve,jet,
      show j.val+1 ≤ i.val by omega,he.le,ite_true]
    have hg := DFunLike.congr_fun (Polynomial.hasseDeriv_comp 1 j.val) (g z)
    rw [Polynomial.hasseDeriv_one,add_comm 1,Nat.choose_one_right] at hg
    rw [LinearMap.comp_apply,LinearMap.smul_apply,nsmul_eq_mul] at hg
    exact hg.symm
  have hh : ¬ j.val ≤ i.val := fun hu => ht (Fin.ext (Nat.le_antisymm hu (by omega)))
  simp [stride,he,curve,hh]
theorem curve_eq {q : Series} (h : ∀ j ∈ q.vars, j.val ≤ i.val)
    (g : Decoders) (z : K) : eval (curve i g z) q = eval (jet g z) q := by
  refine hom_congr_vars ?_ ?_ rfl
  · apply RingHom.ext; intro r; simp
  intro j hj _
  simp [curve,h j hj]
theorem curve_zero (h : Regular V i p) (hz : z ∈ V.labels) : eval (curve i g z) p = 0 := by
  rw [curve_eq h.last]
  have hv := V.on h.zero hz
  rw [to_curve] at hv
  exact (map_eq_zero_iff _ injGeneric).mp hv
theorem stride_cost (k : Fin 2) (i j : J) : WeightCap (cost k) (cost k j + cost k i) (stride i j) := by
  rw [stride]
  split
  · refine ((WeightCap.var _).scal _).mono ?_
    rename_i he
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd he (by decide) | norm_num [cost,wt,group,colour,Fin.ext_iff]
  exact WeightCap.zero
def drive (h : Regular V i p) (k : Fin 2) : Motion (cost k) 9790 K where
  base := pderiv i p
  drift := 0
  vector := Motion.topStep i (stride i) p
  low := ((h.cap k).pd i).mono (Nat.sub_le ..)
  low' := WeightCap.zero
  steps := by
    intro j
    rw [Motion.topStep]
    split
    next he =>
      subst j
      have ha : WeightCap (cost k) (9790 + cost k i) (along (stride i) p) := by
        apply (((h.cap k).via (dotC_support p)).mono (Nat.le_add_right ..)).add
        exact WeightCap.sum fun q _ => (h.cap k).pd_mul q (stride_cost k i q)
      exact ha.neg.mono (add_comm ..).le
    · have hw : cost k i ≤ 356 := by
        unfold cost colour
        split <;> simp [wsz]
      exact ((stride_cost k i j).mul ((h.cap k).pd i)).mono (by omega)
end Koala73.Slices.Orbit.Rect
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
open Motion
theorem square_path (h : Regular V i p) (ht : z ∈ V.labels) :
    (drive h 0).square.Path (curve i g z) := by
  let x := curve i g z
  let v := stride i
  have hi : v i = 0 := stride_zero i
  have hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j) := stride_eval i g z
  have hz : eval x p = 0 := curve_zero h ht
  apply on_square
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
def clamp (i : J) : Forms →ₐ[Generic] Forms :=
  aeval fun j => if j.val ≤ i.val then MvPolynomial.X j else 0
theorem clamp_price (i : J) {w : J → ℕ} {m : ℕ} {q : Forms}
    (h : WeightCap w m q) : WeightCap w m (clamp i q) := by
  refine h.substitute (clamp i).toRingHom ?_ ?_
  · intro c; change WeightCap w 0 (clamp i (C c))
    rw [clamp,aeval_C]; exact WeightCap.const _
  · intro j; change WeightCap w (w j) (clamp i (MvPolynomial.X j))
    rw [clamp,aeval_X]; split
    · exact WeightCap.var _
    · exact WeightCap.zero
theorem clamp_apply (i : J) (z : K) (f : Decoders) (q : Series) :
    eval (atJet f z) (clamp i (gen q)) = toGeneric (eval (curve i f z) q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [clamp,gen]
  | add q r hq hr => rw [map_add,map_add,map_add,hq,hr,map_add,map_add]
  | mul_X q j hq =>
    rw [map_mul,map_mul,map_mul,hq,map_mul,map_mul,eval_X,gen,map_X,clamp,aeval_X]
    have h : atJet f z j = toGeneric (jet f z j) := by rfl
    unfold curve
    split <;> simp [h]
def gate (i : J) (p : Series) := gen ((pderiv i p)^2)
def factor (i : J) (p : Series) (g : Decoders) (z : K) := eval (atJet g z) (gate i p)
theorem gate_cost (h : Regular V i p) : Bound 19580 (gate i p) :=
  fun k => ((((h.cap k).pd i).mono (Nat.sub_le ..)).pow 2).mapped toGeneric
theorem gate_active (h : Regular V i p) : gate i p ∉ V.locus := by
  intro hm
  rw [gate,map_pow,pow_two] at hm
  exact h.diff ((V.prime.mem_or_mem hm).elim id id)
theorem factor_eq (h : Regular V i p) (z : K) :
    toGeneric (eval (curve i g z) (drive h 0).square.base) = factor i p g z := by
  change toGeneric (eval (curve i g z) ((pderiv i p)^2)) = _
  rw [factor,gate,to_curve,map_pow,map_pow,map_pow,map_pow]
  have hv : ∀ j ∈ (pderiv i p).vars, j.val ≤ i.val := by
    intro j hj
    apply h.last
    rw [←vars_map_of_injective _ injGeneric] at hj ⊢
    rw [←pderiv_map] at hj
    exact partial_vars hj
  rw [curve_eq hv]
end Koala73.Slices.Orbit.Rect
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
def traceJet (h : Regular V i p) (j : ℕ) : Series :=
  (drive h 0).square.follow (MvPolynomial.X 0) j
theorem trace_cost (h : Regular V i p) (j : ℕ) :
    Bound (9790+j*19580) (traceJet h j) :=
  by
    intro k
    have he : traceJet h j = (drive h k).square.follow (MvPolynomial.X 0) j := by
      unfold traceJet
      induction j with
      | zero => rfl
      | succ j ih => rw [Motion.follow,Motion.follow,ih];rfl
    rw [he]
    exact (drive h k).square.follow_bound (m := 9790) ((WeightCap.var 0).mono (by
      unfold cost colour;split <;> simp [wt])) j
theorem trace_value (h : Regular V i p) (j : ℕ) (hz : z ∈ V.labels) :
    toGeneric (eval (curve i g z) (traceJet h j)) =
      factor i p g z ^ j * toGeneric (Polynomial.derivative^[j] (g z)) := by
  have he : curve i g z 0 = g z := by simp [curve,jet0]
  rw [traceJet,Motion.follow_apply _ (square_path h hz),eval_X,he,map_mul,map_pow,factor_eq]
def reader (h : Regular V i p) (m j : ℕ) : Forms :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    (gate i p ^ (m-j) * clamp i (gen (traceJet h j)))
theorem reader_cost (h : Regular V i p) {j : ℕ} (hj : j ≤ m) :
    Bound (9790+m*19580) (reader h m j) := by
  intro k
  have hc := (trace_cost h j k).mapped toGeneric
  refine ((((gate_cost h k).pow (m-j)).mul (clamp_price i hc)).mono ?_).scal _
  omega
theorem reader_apply (h : Regular V i p) {j : ℕ} (hj : j ≤ m)
    (hm : m < 2130706433) (hz : z ∈ V.labels) :
    eval (atJet g z) (reader h m j) =
      factor i p g z ^ m * toGeneric (Polynomial.hasseDeriv j (g z)) := by
  rw [reader,map_mul,eval_C,map_mul,map_pow,clamp_apply,trace_value h j hz,
    ←hasse_from_iterate (Early.fac7 (hj.trans_lt hm)),map_mul]
  have he := Nat.sub_add_cancel hj
  conv_rhs => lhs; rw [←he,pow_add]
  unfold factor
  ring
end Koala73.Slices.Orbit.Rect
end
end
