import ProximityPrize.SubmissionLower.LegacyPart132
import ProximityPrize.SubmissionLower.LegacyPart104

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart135
section GroupLegacyPart133
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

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
end GroupLegacyPart133

section GroupLegacyPart134
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
namespace Grid
variable (V : Cloud g t)
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ wpos]
  let g : Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (lineLift group) le_rfl
  have hg (p : Forms) : g (Ideal.Quotient.mk V.floor p) =
      Ideal.Quotient.mk V.P (lineLift group p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk V.floor (seg group P),?_⟩
    exact (Ideal.Quotient.eq.mpr (V.dense.graph_mod V.one_lt V.large P)).symm
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change lineLift group (u-v) ∈ V.P
    rwa [map_sub]
end Grid
def live (V : Cloud g t) (i : J) (p : Series) :=
  V.labels.filter (fun z => factor i p g z ≠ 0)
def shared (V : Cloud g t) (i : J) (p : Series) (r : I → K) := univ.filter fun k : I =>
  ∀ z ∈ live V i p, Polynomial.eval (P1.node k) (g z) = r k
theorem has_live (h : Regular V i p) : (live V i p).Nonempty := by
  by_contra hn
  refine gate_active h (V.identity (gate_cost h) (by decide) (fun z hz => ?_))
  by_contra he
  exact hn ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
theorem varied (h : Regular V i p) (a₀ : K) :
    ∃ y ∈ live V i p, g y ≠ g a₀ := by
  by_contra! hn
  have hp (j : J) : MvPolynomial.X j - C (atJet g a₀ j) ∈ V.locus := by
    let q : Forms := MvPolynomial.X j - C (atJet g a₀ j)
    have hc : Bound 356 q := fun k =>
      ((WeightCap.var _).mono (by unfold cost colour;split <;> simp [wsz])).sub ((WeightCap.const _).mono (by decide))
    have he : gate i p * q ∈ V.locus := by
      apply V.identity (n := 19580+356) (fun k => (gate_cost h k).mul (hc k)) (by decide)
      intro y hy
      rw [map_mul]
      by_cases hf : factor i p g y = 0
      · exact mul_eq_zero_of_left hf _
      have hh := hn y (mem_filter.mpr ⟨hy,hf⟩)
      have hx : atJet g y = atJet g a₀ := by funext l;simp [atJet,jet,hh]
      unfold q
      rw [map_sub,eval_X,eval_C,hx,sub_self,mul_zero]
    exact (V.prime.mem_or_mem he).resolve_left (gate_active h)
  have hs : zeroLocus Generic V.locus ⊆ {atJet g a₀} := by
    intro x hx
    apply Set.mem_singleton_iff.mpr
    funext j
    simpa [sub_eq_zero] using hx _ (hp j)
  have he := (finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero V.locus).mp
    ((Set.finite_singleton _).subset hs)
  exact V.dense.positive.ne' (V.dim_locus.symm.trans he)
theorem shared_lt (h : Regular V i p) (hg : Packet r g t a) (hd : a ≤ 127606) :
    (shared V i p r).card < 127607 := by
  obtain ⟨x,hx⟩ := has_live h
  obtain ⟨y,hy,hn⟩ := varied h x
  have hq : (shared V i p r).card ≤ (g y - g x).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hn)
      P1.node.injective.injOn
    intro k hk
    rw [Polynomial.eval_sub,(mem_filter.mp hk).2 y hy,(mem_filter.mp hk).2 x hx,sub_self]
  exact Nat.lt_succ_of_le (hq.trans ((Polynomial.natDegree_sub_le ..).trans
    ((max_le (hg.degree y (V.sub (mem_filter.mp hy).1))
      (hg.degree x (V.sub (mem_filter.mp hx).1))).trans hd)))
end Koala73.Slices.Orbit.Rect
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
abbrev baseK : K →+* Generic := toGeneric.comp Polynomial.C
abbrev window (J : Finset I) := 127607 - J.card
theorem side_data (J : Finset I) (t : I) :
    ∃ (α : Fin (window J) → Generic) (β : ↥J → Generic),
      ∀ q : Polynomial K, q.natDegree ≤ 127606 →
        baseK (q.eval (P1.node t)) =
          (∑ j, α j * toGeneric (Polynomial.hasseDeriv j.val q)) +
            ∑ j, β j * baseK (q.eval (P1.node j.val)) := by
  let x : ↥J → Generic := fun j => baseK (P1.node j.val)
  have hi : Function.Injective x := fun i j he =>
    Subtype.ext (P1.node.injective (baseK.injective he))
  have hd (j : ↥J) : x j ≠ toGeneric Polynomial.X := fun he =>
    Polynomial.X_ne_C (P1.node j.val) (injGeneric he.symm)
  have hm : 127606 < window J + Fintype.card ↥J := by
    rw [Fintype.card_coe]; unfold window; omega
  obtain ⟨α,β,he⟩ := mixed_read hi hd hm (baseK (P1.node t))
  refine ⟨α,β,fun q hq => ?_⟩
  have h := he (q.map baseK) (Polynomial.natDegree_map_le.trans hq)
  simp only [x,Polynomial.eval_map_apply,Polynomial.hasseDeriv_map] at h
  simp only [baseK,centre_eval] at h
  exact h
theorem tests (h : Regular V i p) (hg : Packet r g t a) (hd : a ≤ 127606)
    (k : I) (hk : k ∉ shared V i p r) :
    ∃ q : Forms, Bound (9790+window (shared V i p r)*19580) q ∧ q ∉ V.locus ∧
      ∀ z ∈ V.labels, k ∈ marks r (g z) → eval (atJet g z) q = 0 := by
  let S := shared V i p r
  let m := window S
  have hm : m < 2130706433 := by unfold m window; omega
  have hn : m ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (shared_lt h hg hd))
  obtain ⟨α,β,he⟩ := side_data S k
  let c := (∑ j : ↥S, β j * baseK (r j.val)) - baseK (r k)
  let q₁ := ∑ j : Fin m, C (α j) * reader h m j.val
  let q := q₁ + C c * gate i p ^ m
  have hc : Bound (9790 + m*19580) q₁ := fun l => WeightCap.sum fun j _ =>
    (reader_cost h j.isLt.le l).scal _
  have hx (z : K) (hz : z ∈ V.labels) : eval (atJet g z) q =
      factor i p g z ^ m * baseK (Polynomial.eval (P1.node k) (g z) - r k) := by
    have hf : eval (atJet g z) q₁ =
        factor i p g z ^ m * (∑ j : Fin m, α j *
          toGeneric (Polynomial.hasseDeriv j.val (g z))) := by
      unfold q₁
      rw [map_sum,Finset.mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      rw [map_mul,eval_C,reader_apply h j.isLt.le hm hz,mul_left_comm]
    unfold q
    rw [map_add,hf,map_mul,eval_C,map_pow]
    change _ + c * factor i p g z ^ m = _
    by_cases hn' : factor i p g z = 0
    · rw [hn',zero_pow hn,zero_mul,mul_zero,zero_mul,add_zero]
    have hs : z ∈ live V i p := mem_filter.mpr ⟨hz,hn'⟩
    have hβ (j : ↥S) : Polynomial.eval (P1.node j.val) (g z) = r j.val :=
      (mem_filter.mp j.property).2 z hs
    rw [map_sub,he (g z) ((hg.degree z (V.sub hz)).trans hd)]
    simp_rw [hβ]
    unfold c
    rw [mul_comm _ (factor i p g z ^ m),←mul_add,add_sub_assoc]
  refine ⟨q,(fun l => (hc l).add ((((gate_cost h l).pow m).scal _).mono (Nat.le_add_left ..))),?_,?_⟩
  · intro hq
    apply hk
    refine mem_filter.mpr ⟨mem_univ _,fun z hz => ?_⟩
    obtain ⟨hz',hne⟩ := mem_filter.mp hz
    have hz₁ := V.on hq hz'
    rw [hx z hz'] at hz₁
    exact sub_eq_zero.mp ((map_eq_zero_iff baseK baseK.injective).mp
      ((mul_eq_zero.mp hz₁).resolve_left (pow_ne_zero _ hne)))
  intro z hz hz'
  rw [hx z hz,(mem_filter.mp hz').2,sub_self,map_zero,mul_zero]
end Koala73.Slices.Orbit.Rect
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Koala73.Slices.Orbit.Rect
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
theorem contact {J₀ H : Finset I} {Q : I → ProductRing} {x : Seg → Generic} (hh : 176547 ≤ H.card)
    (hv : ∀ k ∉ J₀, k ∈ H → eval x (Q k) = 0) :
    ∏ k ∈ univ \ J₀, Q k ∈ thick x (176547-J₀.card) := by
  let hitSet := H \ J₀
  have hs : hitSet ⊆ univ \ J₀ := sdiff_subset_sdiff (subset_univ _) le_rfl
  have ha : 176547-J₀.card ≤ hitSet.card :=
    (Nat.sub_le_sub_right hh _).trans (le_card_sdiff ..)
  have hi : ∏ k ∈ hitSet, Q k ∈ ∏ _k ∈ hitSet, thick x 1 := by
    apply Ideal.prod_mem_prod
    intro k hk
    rw [thick_one,aeval_eq_eval]
    exact hv k (mem_sdiff.mp hk).2 (mem_sdiff.mp hk).1
  rw [prod_const] at hi
  rw [thick_eq_pow,←prod_sdiff hs]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right ha hi)
theorem across (S : Finset I) (Q : I → ProductRing)
    (hg : Packet r g t a) (V : Cloud g t)
    (hv : ∀ k ∉ S, ∀ z ∈ V.labels, ∀ y : At, project wt V.c y = atJet g z → k ∈ marks r (g z) → eval (segPoint group y) (Q k) = 0) :
    ∀ x ∈ V.sample, ∏ k ∈ univ \ S, Q k ∈ thick x (176547-S.card) := by
  intro x hx
  obtain ⟨z,hz,y,rfl,he⟩ := V.labelled x hx
  exact contact (Q:=Q) (J₀:=S) (hg.mass z (V.sub hz)) (fun k hk => hv k hk z hz y he)
theorem test_price (c : ℕ) (hc : c < 127607) :
    (262144-c) * (9790+(127607-c)*19580) < budget * (176547-c) := by
  have h₁ : c ≤ 262144 := by omega
  have h₂ : c ≤ 176547 := by omega
  unfold budget
  zify [h₁,h₂,hc.le]
  nlinarith [mul_nonneg (Int.natCast_nonneg c)
    (show 0 ≤ 127607 - (c : ℤ) by omega)]
theorem finish (S : Finset I) (q : I → ProductRing) (hg : Packet r g t a) (V : Cloud g t)
    (hc : S.card < 127607)
    (hx : (∏ k ∈ univ \ S, q k).totalDegree < budget * (176547-S.card))
    (hn : ∀ k ∉ S, q k ∉ V.P)
    (hv : ∀ k ∉ S, ∀ z ∈ V.labels, ∀ y : At, project wt V.c y = atJet g z → k ∈ marks r (g z) → eval (segPoint group y) (q k) = 0) :
    False := by
  have hs := across S q hg V hv
  have he := V.dense.impose V.pay_pos (by omega : 0 < 176547-S.card) hs
    (by exact_mod_cast hx)
  have := V.dense.prime
  obtain ⟨k,hk,hk'⟩ := Ideal.IsPrime.prod_mem_iff.mp he
  exact hn k (mem_sdiff.mp hk).2 hk'
theorem proper (h : Regular V i p) (hg : Packet r g t a) (hd : a ≤ 127606)
    (k : I) (hk : k ∉ shared V i p r) :
    ∃ Q : ProductRing, Q.totalDegree ≤ 9790 + window (shared V i p r) * 19580 ∧
      Q ∉ V.P ∧ ∀ z ∈ V.labels, ∀ y : At, project wt V.c y = atJet g z →
        k ∈ marks r (g z) → eval (segPoint group y) Q = 0 := by
  obtain ⟨q,hq,hn,hv⟩ := tests h hg hd k hk
  obtain ⟨Q,hQ,he⟩ := lift_cost hq V.c
  refine ⟨Q,hQ,fun hm => hn ?_, fun z hz y hy hk => ?_⟩
  · have hh := V.dense.graph_mod V.one_lt V.large Q
    rw [he] at hh
    change lineLift group (pull wt V.c q) ∈ V.P
    simpa only [sub_sub_cancel] using V.P.sub_mem hm hh
  rw [seg_eval,he,eval_pull,hy,hv z hz hk]
theorem exclude (h : Regular V i p) (hg : Packet r g t a) (hd : a ≤ 127606) : False := by
  let S := shared V i p r
  have hc : S.card < 127607 := shared_lt h hg hd
  choose! Q hq hn hv using proper h hg hd
  have hx : (∏ k ∈ univ \ S, Q k).totalDegree < budget * (176547-S.card) := by
    refine (totalDegree_finsetProd _ _).trans_lt ?_
    refine (sum_le_sum fun k hk => (hq k (mem_sdiff.mp hk).2)).trans_lt ?_
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
    exact test_price S.card hc
  exact finish S Q hg V hc hx hn hv
theorem cutoff2 (hg : Packet r g t a) : 127607 ≤ a := by
  by_contra! hn
  obtain ⟨V,i,p,h⟩ := regular hg (Nat.le_of_lt_succ hn)
  exact exclude h hg (by omega)
end Koala73.Slices.Orbit.Rect
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
def factor := C.H * G.M
theorem factor_ne : G.factor ≠ 0 := mul_ne_zero C.h_ne G.m_ne
theorem factor_times : value w P = G.factor * G.B := by
  rw [C.nr,G.prod,factor,mul_assoc]
def ratio := C.U * turn G.M
theorem ratio_ne : G.ratio ≠ 0 := mul_ne_zero C.u_ne (Polynomial.map_ne_zero G.m_ne)
theorem ratio_degree : G.ratio.natDegree = G.fee := by
  rw [ratio,Polynomial.natDegree_mul C.u_ne (show turn G.M ≠ 0 from Polynomial.map_ne_zero G.m_ne),
    turn_degree,fee]
theorem ratio_prime : IsCoprime G.B G.ratio := by
  have hd : G.B ∣ C.L := ⟨G.M,G.prod.trans (mul_comm ..)⟩
  have hm : G.M ∣ C.L := ⟨G.B,G.prod⟩
  exact (C.rel.of_isCoprime_of_dvd_left hd).mul_right
    ((C.adj.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (map_dvd turn hm))
theorem ratio_eq : turn G.B * (C.H * G.ratio) = -value w Q * turn C.U := by
  rw [←C.eqn,G.prod,map_mul,ratio]
  ring
theorem adjust (c : K) : value w Q ∣ value c Q * G.ratio := by
  obtain ⟨d,hd⟩ := G.fixed c
  obtain ⟨v,hv⟩ := C.h_dvd
  have ha := G.ratio_eq
  rw [hv] at ha
  refine ⟨-(d*v),mul_left_cancel₀ C.h_ne ?_⟩
  rw [hd]
  linear_combination d * ha
def scale (c : K) := (G.adjust c).choose
theorem scale_eq (c : K) : value c Q * G.ratio = value w Q * G.scale c := (G.adjust c).choose_spec
theorem scale_degree (hz : z ∈ t) : (G.scale z).natDegree = G.fee := by
  have hx := congrArg Polynomial.natDegree (G.scale_eq z)
  have hn : G.scale z ≠ 0 := right_ne_zero_of_mul
    ((G.scale_eq z) ▸ mul_ne_zero (T.good z hz).right.1 G.ratio_ne : value w Q * G.scale z ≠ 0)
  rw [Polynomial.natDegree_mul (T.good z hz).right.1 G.ratio_ne,
    Polynomial.natDegree_mul (T.good w T.center).right.1 hn,
    (T.good z hz).right.2,(T.good w T.center).right.2,G.ratio_degree] at hx
  omega
end Kernel
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem clean_gap (hz : z ∈ t) (hy : y ∈ t) {L : Polynomial K}
    (hl : T.g z - T.g y = G.loss * L) (c : K) :
    (T.W z hz).read c - (T.W y hy).read c = G.factor * (G.scale c * L) := by
  apply mul_left_cancel₀ (T.good w T.center).right.1
  rw [T.gap hz hy c,hl,C.dr,loss,factor]
  have hs := G.scale_eq c
  rw [ratio] at hs
  linear_combination (C.H*G.M*L) * hs
theorem divides_read (hy : y ∈ t) (hz : z ∈ t) :
    G.factor ∣ (T.W y hy).read z := by
  obtain ⟨a,ha⟩ := G.loss_gap hy
  obtain ⟨b,hb⟩ := G.loss_gap hz
  have hc : T.g y - T.g z = G.loss * (a-b) := by
    rw [mul_sub,←ha,←hb,sub_sub_sub_cancel_right]
  have hd := G.clean_gap hy hz hc z
  rw [(T.W z hz).self T.h.family (T.sub hz) (smallP T.h w)] at hd
  exact ⟨G.scale z * (a-b) + G.B * f z,by linear_combination hd + f z * G.factor_times⟩
theorem divides_pair (hy : y ∈ t) :
    G.factor ∣ (T.W y hy).U ∧ G.factor ∣ (T.W y hy).V := by
  obtain ⟨c,hc,d,hd,hne⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide) T.mass)
  have ha := G.divides_read hy hc
  have hb := G.divides_read hy hd
  rw [Lift.read] at ha hb
  have hV : G.factor ∣ (T.W y hy).V := by
    have hx := dvd_sub ha hb
    rw [add_sub_add_left_eq_sub,←sub_mul,←map_sub] at hx
    have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map Polynomial.C
    obtain ⟨j,hj⟩ := (hu.dvd : Polynomial.C (c-d) ∣ 1)
    have hv := dvd_mul_of_dvd_left hx j
    rwa [mul_right_comm,←hj,one_mul] at hv
  refine ⟨?_,hV⟩
  have hv := dvd_sub ha (dvd_mul_of_dvd_right hV (Polynomial.C c))
  rwa [add_sub_cancel_right] at hv
end Kernel
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem factor_sites : NoSites G.factor := by
  intro i
  have hi := ((T.good w T.center).nonvanishing i).1
  rw [G.factor_times,Polynomial.eval_mul] at hi
  exact left_ne_zero_of_mul hi
theorem left_cancel {L D : Polynomial K} (v : I → K)
    (hd : D.natDegree ≤ 131071 + (value w P).natDegree)
    (he : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) D =
      Polynomial.eval (P1.node i) (value w P) * v i)
    (heq : D = G.factor * L) : L.natDegree ≤ 131071 + G.B.natDegree ∧
      ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) L =
        Polynomial.eval (P1.node i) G.B * v i := by
  constructor
  · by_cases hL : L = 0
    · simp [hL]
    rw [heq,G.factor_times,Polynomial.natDegree_mul G.factor_ne G.b_ne,
      Polynomial.natDegree_mul G.factor_ne hL] at hd
    omega
  intro i hi
  apply mul_left_cancel₀ (G.factor_sites i)
  rw [←Polynomial.eval_mul,←heq,he i hi,G.factor_times,Polynomial.eval_mul,mul_assoc]
theorem reduced_lift (hz : z ∈ t) :
    ∃ V : Lift u f z G.B, ∀ c, (T.W z hz).read c = G.factor * V.read c := by
  obtain ⟨⟨U,hu⟩,⟨V,hv⟩⟩ := G.divides_pair hz
  obtain ⟨hU,hx⟩ := G.left_cancel (u 0) (T.W z hz).left (T.W z hz).x hu
  obtain ⟨hV,hy⟩ := G.left_cancel (u 1) (T.W z hz).right (T.W z hz).y hv
  refine ⟨⟨U,V,hU,hV,hx,hy⟩,fun c => ?_⟩
  change (T.W z hz).U + Polynomial.C c * (T.W z hz).V = G.factor * (U + Polynomial.C c * V)
  rw [hu,hv,mul_add,mul_left_comm (Polynomial.C c)]
def reduced (z : K) (hz : z ∈ t) := (G.reduced_lift hz).choose
theorem restore (hz : z ∈ t) (c : K) :
    (T.W z hz).read c = G.factor * (G.reduced z hz).read c :=
  (G.reduced_lift hz).choose_spec c
theorem compare_read (hz : z ∈ t) (hy : y ∈ t) {L : Polynomial K}
    (hl : T.g z - T.g y = G.loss * L) (c : K) :
    (G.reduced z hz).read c - (G.reduced y hy).read c = G.scale c * L := by
  apply mul_left_cancel₀ G.factor_ne
  rw [mul_sub,←G.restore hz,←G.restore hy,G.clean_gap hz hy hl c]
end Kernel
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem read_residue (hz : z ∈ t) (hy : y ∈ t) {L : Polynomial K}
    (hl : T.g z - T.g y = G.loss * L) :
    G.B ∣ Polynomial.C (z-y) * (G.reduced y hy).V + G.scale z * L := by
  have ha := G.compare_read hz hy hl z
  have hv := (G.reduced y hy).self T.h.family (T.sub hy) G.bdegree
  rw [(G.reduced z hz).self T.h.family (T.sub hz) G.bdegree,Lift.read] at ha
  rw [Lift.read] at hv
  refine ⟨f z - f y,?_⟩
  rw [map_sub]
  linear_combination -ha - hv
theorem scale_prime (hz : z ∈ t) (hb : G.B ∣ value z P) :
    IsCoprime G.B (G.scale z) := by
  have ha := (T.good z hz).rel.of_isCoprime_of_dvd_left hb
  have hh := ha.mul_right G.ratio_prime
  rw [G.scale_eq] at hh
  exact hh.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
theorem ratio_sites : NoSites G.ratio := by
  intro i
  have h := T.initial.sites i
  rw [C.dr,Polynomial.eval_mul] at h
  rw [ratio,Polynomial.eval_mul,eval_turn]
  exact mul_ne_zero (right_ne_zero_of_mul h) ((map_ne_zero σ).mpr (G.sites i))
theorem scale_sites (hz : z ∈ t) : NoSites (G.scale z) := by
  intro i
  have hc := (T.good z hz).nonvanishing i
  have hh := mul_ne_zero hc.2 (G.ratio_sites i)
  rw [←Polynomial.eval_mul,G.scale_eq,Polynomial.eval_mul] at hh
  exact right_ne_zero_of_mul hh
end Kernel
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
structure Minimal : Prop where
  common : ∀ c : K, G.B ∣ value c P
  minimal : ∀ J : Kernel C, (∀ c : K, J.B ∣ value c P) → G.B.natDegree ≤ J.B.natDegree
theorem minimum (C : Conductor T) : ∃ G : Kernel C, Minimal G := by
  have hx : ∃ n : ℕ, ∃ J : Kernel C,
      (∀ c : K, J.B ∣ value c P) ∧ J.B.natDegree = n := by
    obtain ⟨J,h⟩ := C.both
    exact ⟨_,J,h,rfl⟩
  obtain ⟨J,h,hj⟩ := Nat.find_spec hx
  exact ⟨J,h,fun V hv => hj.le.trans (Nat.find_min' hx ⟨V,hv,rfl⟩)⟩
variable {G : Kernel C}
theorem Minimal.unit (H : Minimal G) {N : Polynomial K} (hd : N ∣ G.B)
    (hg : ∀ z ∈ t, G.M * N ∣ T.g z - T.g w) : IsUnit N := by
  obtain ⟨V,hv⟩ := hd
  have hm : V ∣ G.B := ⟨N,hv.trans (mul_comm ..)⟩
  have hx : N * V ≠ 0 := hv ▸ G.b_ne
  let J : Kernel C := ⟨G.M * N,V,by rw [G.prod,hv,mul_assoc],hg,
    fun c => (map_dvd turn hm).trans (G.fixed c)⟩
  have hh : G.B.natDegree ≤ V.natDegree :=
    H.minimal J (fun c => hm.trans (H.common c))
  rw [hv,Polynomial.natDegree_mul (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)] at hh
  rw [Polynomial.isUnit_iff_degree_eq_zero,Polynomial.degree_eq_natDegree (left_ne_zero_of_mul hx),
    show N.natDegree = 0 by omega]
  rfl
theorem Minimal.coprime (H : Minimal G) (hz : z ∈ t) :
    IsCoprime G.B (G.scale z) :=
  G.scale_prime hz (H.common z)
theorem Minimal.remove (H : Minimal G) {N : Polynomial K} (hd : N ∣ G.B)
    (hz : z ∈ t) {L : Polynomial K} (hl : T.g z - T.g w = G.loss * L)
    (hv : N ∣ (G.reduced w T.center).V) : N ∣ L := by
  have hx := hd.trans (G.read_residue hz T.center hl)
  have ha := dvd_sub hx (dvd_mul_of_dvd_right hv (Polynomial.C (z-w)))
  rw [add_sub_cancel_left] at ha
  exact ((H.coprime hz).of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left ha
theorem Minimal.slope (H : Minimal G) :
    IsCoprime G.B (G.reduced w T.center).V := by
  apply EuclideanDomain.gcd_isUnit_iff.mp
  refine H.unit (EuclideanDomain.gcd_dvd_left _ _) (fun z hz => ?_)
  obtain ⟨q,hq⟩ := G.loss_gap hz
  have hh := H.remove (EuclideanDomain.gcd_dvd_left _ _) hz hq
    (EuclideanDomain.gcd_dvd_right _ _)
  rw [hq,loss,mul_assoc]
  exact mul_dvd_mul (dvd_refl G.M) (dvd_mul_of_dvd_right hh _)
end Kernel
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem delta (hz : z ∈ t) (hy : y ∈ t) : G.loss ∣ T.g z - T.g y := by
  rw [←sub_sub_sub_cancel_right (T.g z) (T.g y) (T.g w)]
  exact dvd_sub (G.loss_gap hz) (G.loss_gap hy)
variable {G : Kernel C} {N L : Polynomial K}
namespace Minimal
theorem vary (H : Minimal G) (hd : N ∣ G.B)
    (hy : y ∈ t) (hv : N ∣ (G.reduced y hy).V)
    (hz : z ∈ t) : G.M * N ∣ T.g z - T.g y := by
  obtain ⟨q,hq⟩ := G.delta hz hy
  have hx := hd.trans (G.read_residue hz hy hq)
  have ha := dvd_sub hx (dvd_mul_of_dvd_right hv (Polynomial.C (z-y)))
  rw [add_sub_cancel_left] at ha
  have hh := ((H.coprime hz).of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left ha
  rw [hq,loss,mul_assoc]
  exact mul_dvd_mul (dvd_refl G.M) (dvd_mul_of_dvd_right hh _)
theorem vary_unit (H : Minimal G) (hd : N ∣ G.B)
    (hy : y ∈ t) (hv : N ∣ (G.reduced y hy).V) : IsUnit N := by
  refine H.unit hd (fun z hz => ?_)
  rw [←sub_sub_sub_cancel_right (T.g z) (T.g w) (T.g y)]
  exact dvd_sub (H.vary hd hy hv hz) (H.vary hd hy hv T.center)
theorem residue_unit (H : Minimal G) (hz : z ∈ t) (hy : y ∈ t) (hne : z ≠ y)
    (hl : T.g z - T.g y = G.loss * L) (hd : N ∣ G.B) (hn : N ∣ L) : IsUnit N := by
  have hx := hd.trans (G.read_residue hz hy hl)
  have ha := dvd_sub hx (dvd_mul_of_dvd_right hn (G.scale z))
  rw [add_sub_cancel_right] at ha
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map Polynomial.C
  obtain ⟨j,hj⟩ := (hu.dvd : Polynomial.C (z-y) ∣ 1)
  have hv := dvd_mul_of_dvd_left ha j
  rw [mul_right_comm,←hj,one_mul] at hv
  exact H.vary_unit hd hy hv
theorem residue_prime (H : Minimal G) (hz : z ∈ t) (hy : y ∈ t) (hne : z ≠ y)
    (hl : T.g z - T.g y = G.loss * L) : IsCoprime G.B L := by
  apply EuclideanDomain.gcd_isUnit_iff.mp
  exact H.residue_unit hz hy hne hl (EuclideanDomain.gcd_dvd_left _ _)
    (EuclideanDomain.gcd_dvd_right _ _)
end Minimal
end Kernel
end Koala73.Slices.Orbit
end
end
end GroupLegacyPart134

section GroupLegacyPart135
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem loss_fixed {L : Polynomial K} (hz : z ∈ t)
    (hl : T.g z - T.g w = G.loss * L) :
    G.loss * L = turn G.loss * turn L := by
  rw [←map_mul,←hl,map_sub,T.fixed z hz,T.fixed w T.center]
theorem basis : ∃ D, Generator G.loss (turn G.loss) D := by
  obtain ⟨z,hz,hne⟩ := exists_mem_ne (lt_of_lt_of_le (by decide) T.mass) w
  obtain ⟨q,hq⟩ := G.loss_gap hz
  have hn : q ≠ 0 := by
    intro h
    rw [h,mul_zero] at hq
    exact hne (T.inj hz T.center (sub_eq_zero.mp hq))
  exact generator G.loss_ne hn (G.loss_fixed hz hq)
theorem length {D : Polynomial K} (hD : Generator G.loss (turn G.loss) D) :
    ∀ z ∈ t, G.loss * D ∣ T.g z - T.g w := by
  intro z hz
  obtain ⟨q,hq⟩ := G.loss_gap hz
  obtain ⟨v,_,hv⟩ := hD.span (G.loss_fixed hz hq)
  exact ⟨v,by rw [hq,hv,mul_assoc]⟩
def toll (D : Polynomial K) := G.fee + D.natDegree
theorem fixed_list {D : Polynomial K} (hD : Generator G.loss (turn G.loss) D) :
    ∃ r' g', Scalar r' g' t (131071 + G.B.natDegree - G.toll D) ∧
      ∀ z ∈ t, T.g z - T.g w = (G.loss * D) * g' z := by
  have hn := mul_ne_zero G.loss_ne hD.nonzero
  have hi : NoSites (G.loss*D) := by
    intro i
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (G.loss_sites i) (hD.sites i)
  have hf : turn (G.loss*D) = G.loss*D := (map_mul turn _ _).trans hD.acts.symm
  choose! g' hg using G.length hD
  let r' := fun i => (T.word i - Polynomial.eval (P1.node i) (T.g w)) /
    Polynomial.eval (P1.node i) (G.loss*D)
  refine ⟨r',g',⟨⟨?_,?_,?_,T.mass⟩,?_,?_⟩,hg⟩
  · intro z hz y hy he
    apply T.inj hz hy
    suffices T.g z - T.g w = T.g y - T.g w from sub_left_inj.mp this
    rw [hg z hz,hg y hy,he]
  · intro z hz
    by_cases ha : g' z = 0
    · simp [ha]
    have hx := (Polynomial.natDegree_sub_le (T.g z) (T.g w)).trans
      (max_le (T.degree hz) (T.degree T.center))
    rw [hg z hz,Polynomial.natDegree_mul hn ha,
      Polynomial.natDegree_mul G.loss_ne hD.nonzero,G.loss_degree] at hx
    obtain ⟨ha',hb'⟩ := C.size
    have hc := G.splitL
    unfold toll fee
    omega
  · intro z hz
    apply (T.scalar.mass z hz).trans
    apply card_le_card
    intro i hi'
    refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
    rw [mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,(mem_filter.mp hi').2]
  · intro i
    dsimp only [r']
    rw [map_div₀,map_sub,T.prime,←eval_turn,←eval_turn,hf,T.fixed w T.center]
  · intro z hz
    apply mul_left_cancel₀ hn
    have hx := congrArg turn (hg z hz)
    rw [map_sub,T.fixed z hz,T.fixed w T.center,map_mul,hf] at hx
    exact hx.symm.trans (hg z hz)
end Kernel
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem scale_linear (c : K) :
    G.scale c = G.scale 0 + Polynomial.C c * (G.scale 1 - G.scale 0) := by
  obtain ⟨z,hz,hn⟩ := exists_mem_ne (lt_of_lt_of_le (by decide) T.mass) w
  obtain ⟨q,hq⟩ := G.loss_gap hz
  have hne : q ≠ 0 := by
    intro h
    rw [h,mul_zero] at hq
    exact hn (T.inj hz T.center (sub_eq_zero.mp hq))
  apply mul_right_cancel₀ hne
  rw [add_mul,mul_assoc,sub_mul,←G.compare_read hz T.center hq,
    ←G.compare_read hz T.center hq,←G.compare_read hz T.center hq]
  simp only [Lift.read,map_zero,map_one,zero_mul,one_mul,add_zero]
  ring
theorem one_gap {D : Polynomial K}
    (he : ∀ z ∈ t, T.g z - T.g w = (G.loss * D) * g z)
    (hz : z ∈ t) (hy : y ∈ t) :
    T.g z - T.g y = G.loss * (D * (g z - g y)) := by
  rw [←sub_sub_sub_cancel_right (T.g z) (T.g y) (T.g w),he z hz,he y hy,←mul_sub,mul_assoc]
theorem remap (H : Minimal G) {D : Polynomial K}
    (he : ∀ z ∈ t, T.g z - T.g w = (G.loss * D) * g z)
    (hz : z ∈ t) (hy : y ∈ t) (hn : z ≠ y) :
    IsCoprime G.B D ∧ IsCoprime G.B (g z - g y) := by
  have hh : T.g z - T.g y = G.loss * (D * (g z - g y)) := G.one_gap he hz hy
  have ha := H.residue_prime hz hy hn hh
  exact ⟨ha.of_isCoprime_of_dvd_right (dvd_mul_right _ _),
    ha.of_isCoprime_of_dvd_right (dvd_mul_left _ _)⟩
theorem toll_limit {D : Polynomial K} (hD : Generator G.loss (turn G.loss) D) :
    G.toll D ≤ G.B.natDegree + 3464 := by
  obtain ⟨_,_,hs,_⟩ := G.fixed_list hD
  have hh := Rect.cutoff2 hs.toPacket
  omega
theorem toll_floor (D : Polynomial K) : degreeOf 0 P ≤ G.B.natDegree + G.toll D := by
  have hh := C.heightH
  have hs := C.size.1
  have hx := G.splitL
  unfold toll fee
  omega
end Kernel
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {B V : Polynomial K} {r : I → K} {F : Decoders}
structure Chord (r : I → K) (g : Decoders) (t : Finset K)
    (B V : Polynomial K) (F : Decoders) (a : ℕ) (w : K) : Prop
    extends Scalar r g t (131071 + B.natDegree - a) where
  anchor : w ∈ t
  zero : g w = 0
  nonzero : B ≠ 0
  sites : NoSites B
  sep : IsCoprime B (turn B)
  width : 1 ≤ B.natDegree
  cap : B.natDegree ≤ 21100
  price : a ≤ B.natDegree + 3464
  slope : IsCoprime B V
  affine : ∀ c, F c = F 0 + Polynomial.C c * (F 1 - F 0)
  safe : ∀ z ∈ t, NoSites (F z)
  height : ∀ z ∈ t, (F z).natDegree = a
  clean : ∀ z ∈ t, IsCoprime B (F z)
  apart : ∀ z ∈ t, ∀ y ∈ t, z ≠ y → IsCoprime B (g z - g y)
  residue : ∀ z ∈ t, B ∣ Polynomial.C (z-w)*V + F z * g z
variable {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem fine_bdegree : G.B.natDegree ≤ 21100 := by
  have he := G.splitL
  have hs := C.size.1
  have hh := (le_max_left ..).trans (Cut.Further.fine_width T.h)
  omega
theorem chord (H : Minimal G) {D : Polynomial K} (hD : Generator G.loss (turn G.loss) D)
    (hp : Scalar r g t (131071 + G.B.natDegree - G.toll D))
    (he : ∀ z ∈ t, T.g z - T.g w = (G.loss * D) * g z) :
    Chord r g t G.B (G.reduced w T.center).V (fun c => G.scale c * D) (G.toll D) w := by
  have hw : g w = 0 := by
    have ha := he w T.center
    rw [sub_self] at ha
    exact (mul_eq_zero.mp ha.symm).resolve_left (mul_ne_zero G.loss_ne hD.nonzero)
  obtain ⟨z,hz,hn⟩ := exists_mem_ne (lt_of_lt_of_le (by decide) T.mass) w
  have hc := (G.remap H he hz T.center hn).1
  refine ⟨hp,T.center,hw,G.b_ne,G.b_sites,G.b_sep,G.degreeB,G.fine_bdegree,
    G.toll_limit hD,H.slope,?_,?_,?_,?_,?_,?_⟩
  · intro c
    rw [G.scale_linear c,add_mul,mul_assoc,sub_mul]
  · intro x hx i
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (G.scale_sites hx i) (hD.sites i)
  · intro x hx
    have hne : G.scale x ≠ 0 := fun h => G.scale_sites hx (Classical.arbitrary I)
      (by rw [h,Polynomial.eval_zero])
    rw [Polynomial.natDegree_mul hne hD.nonzero,G.scale_degree hx,toll]
  · exact fun x hx => (H.coprime hx).mul_right hc
  · exact fun x hx y hy hne => (G.remap H he hx hy hne).2
  intro x hx
  have hh := G.one_gap he hx T.center
  rw [hw,sub_zero] at hh
  rw [mul_assoc (G.scale x)]
  exact G.read_residue hx T.center hh
end Kernel
end Koala73.Slices.Orbit
end
end
end GroupLegacyPart135
end UnitLegacyPart135

section UnitLegacyPart184
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
open Koala73.Square
theorem precise_site (h : Marked u f s P Q R) (i : I) (j : Fin 2) :
    degreeOf j (defect u P Q R i) ≤ 1 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := affine h
  have hp : ∀ j, degreeOf j P ≤ bd3 40121 0 (0+1) j := by
    intro j
    fin_cases j
    · exact h.red.ca 0
    · exact h₁.le
    · exact h₂
  have hq : ∀ j, degreeOf j Q ≤ bd3 40121 (0+1) 0 j := by
    intro j
    fin_cases j
    · exact h.red.cb 0
    · exact h₃
    · exact h₄.le
  have hr : ∀ j, degreeOf j R ≤ bd3 176546 (0+1) (0+1) j := by
    intro j
    fin_cases j
    · exact h.red.cr 0
    · exact h₅
    · exact h₆
  let r : Data 40121 40121 0 0 :=
    (⟨P,(in_space _).mpr hp⟩,⟨Q,(in_space _).mpr hq⟩,⟨R,(in_space _).mpr hr⟩)
  have ht := (in_space _).mp (fits u i r) j
  have hx : bd2 (0+1) (0+1) j = 1 := by fin_cases j <;> rfl
  exact ht.trans_eq hx
theorem precise_cost (h : Marked u f t P Q R) (i : I) (s : Finset K) :
    (s.filter fun z => point z (defect u P Q R i) = 0 ∧ defect u P Q R i ≠ 0).card ≤ 1+p*1 := by
  let V := defect u P Q R i
  by_cases hv : V = 0
  · simp [show defect u P Q R i = 0 from hv]
  have hx : encode V ≠ 0 := fun he => hv (encode_zero V ((precise_site h i 0).trans_lt (by decide)) he)
  apply le_trans _ ((encode_degree V).trans
    (Nat.add_le_add (precise_site h i 0) (Nat.mul_le_mul_left p (precise_site h i 1))))
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hx Function.injective_id.injOn
  intro z hz
  change ((Polynomial.evalRingHom z).comp encode) V = 0
  rw [point_eq]
  exact (mem_filter.mp hz).2.1
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Screen
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
abbrev Forms (J : Type) := MvPolynomial J Generic
variable {B : Forms J} {G : ℕ → Forms J}
abbrev baseF : K →+* Generic := toGeneric.comp Polynomial.C
def shift (i : I) : Generic := baseF (P1.node i) - toGeneric Polynomial.X
theorem shift_inj : Function.Injective shift :=
  fun _ _ he ↦ P1.node.injective (baseF.injective (sub_left_inj.mp he))
theorem shift_ne (i : I) : shift i ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ Polynomial.X_ne_C _ (injGeneric h.symm))
def OnCurve (x : K → J → Generic) (g : Decoders) (u : Finset K)
    (B : Forms J) (G : ℕ → Forms J) (d : ℕ) :=
  ∀ z ∈ u, ∀ l ≤ d, eval (x z) (G l) =
    eval (x z) B ^ l * toGeneric (Polynomial.hasseDeriv l (g z))
def sees (x : K → J → Generic) (B : Forms J) (u : Finset K) :=
  u.filter fun z ↦ eval (x z) B ≠ 0
def readErrors (d : ℕ) (r : I → K) (B : Forms J) (G : ℕ → Forms J) :=
  tests d shift (baseF ∘ r) B G
theorem value (h : OnCurve x g u B G d) (hz : z ∈ u) (hd : (g z).natDegree ≤ d) (i : I) :
    eval (x z) (readErrors d r B G i) =
      eval (x z) B ^ d * baseF (Polynomial.eval (P1.node i) (g z) - r i) := by
  have hh := congrArg toGeneric (read_taylor (g z) (P1.node i) d hd)
  simp only [map_sum,map_mul,map_pow,map_sub] at hh
  rw [readErrors,tests,map_sub,map_sum,map_mul,eval_C,map_pow,Function.comp_apply,map_sub,mul_sub]
  congr 1
  · change _ = _ * toGeneric _
    rw [hh,Finset.mul_sum]
    refine sum_congr rfl fun l hl ↦ ?_
    have hj := Nat.le_of_lt_succ (mem_range.mp hl)
    rw [map_mul,eval_C,map_mul,map_pow,h z hz l hj,←mul_assoc _ _ (toGeneric _)]
    let b := eval (x z) B
    have ht : b^(d-l)*b^l = b^d := by rw [←pow_add,Nat.sub_add_cancel hj]
    rw [ht]
    unfold shift baseF
    simp only [RingHom.comp_apply]
    ring
  · rw [mul_comm]
end Koala73.Slices.Orbit.Screen
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B : Type*} [CommRing A] [CommRing B] {c : A}
    {E d m : ℕ} {f g : A[X]} {q r : Polynomial (Polynomial A)}
theorem transposed (q : Polynomial (Polynomial A)) (i j : ℕ) :
    ((Bivariate.swap q).coeff j).coeff i = (q.coeff i).coeff j := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
  | monomial n f =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow]
    by_cases h : i = n
    · simp [h]
    · simp [h]
theorem axis_bound :
    (Bivariate.swap q).natDegree ≤ E ↔ ∀ i, (q.coeff i).natDegree ≤ E := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h i j hj
    rw [← transposed,h j hj,coeff_zero]
  intro h j hj
  ext i : 2
  rw [transposed,h i j hj,coeff_zero]
section
variable [IsDomain A]
def scaled (d : ℕ) (q : Polynomial (Polynomial A)) :=
  q.comp (C ((Polynomial.X : A[X])^d) * Polynomial.X)
theorem scaled_ne (hq : q ≠ 0) : scaled d q ≠ 0 :=
  fun h => hq ((comp_C_mul_X_eq_zero_iff
    (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ X_ne_zero))).mp h)
theorem weight_iff :
    Fit q E d ↔ (Bivariate.swap (scaled d q)).natDegree ≤ E := by
  rw [axis_bound]
  simp only [scaled,comp_C_mul_X_coeff]
  have ht (i : ℕ) (hi : q.coeff i ≠ 0) :
      (q.coeff i * ((Polynomial.X : A[X])^d)^i).natDegree = (q.coeff i).natDegree + i*d := by
    rw [natDegree_mul hi (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)),
      natDegree_pow,natDegree_X_pow]
  constructor
  · intro h i
    by_cases hi : q.coeff i = 0
    · simp [hi]
    rw [ht i hi]
    exact h i hi
  intro h i hi
  rw [← ht i hi]
  exact h i
theorem Fit.factor (h : Fit q E d) (hn : q ≠ 0) (hr : r ∣ q) : Fit r E d := by
  rw [weight_iff] at h ⊢
  apply le_trans _ h
  have hd : scaled d r ∣ scaled d q := by
    obtain ⟨b,rfl⟩ := hr
    exact ⟨scaled d b,by rw [scaled,scaled,scaled,mul_comp]⟩
  exact natDegree_le_of_dvd (_root_.map_dvd Bivariate.swap hd)
    ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr (scaled_ne hn))
end
variable {F : Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable {r H e g : ℕ} {P : Polynomial (Polynomial (Polynomial F))} {R S : Polynomial (Polynomial F)}
def zroll (P : Aj) :=
  Bivariate.swap (P.map (Bivariate.swap (R:=F)).toRingEquiv.toRingHom)
def highZ (P : Aj) := (zroll P).natDegree
theorem zroll_ne (hp : P ≠ 0) : zroll P ≠ 0 :=
  (map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr
    ((Polynomial.map_ne_zero_iff (Bivariate.swap (R:=F)).injective).mpr hp)
theorem highZ_mul {T : Aj} (hp : P ≠ 0) (ht : T ≠ 0) :
    highZ (P*T) = highZ P + highZ T := by
  rw [highZ,highZ,highZ,show zroll (P*T) = zroll P * zroll T by
    rw [zroll,zroll,zroll,Polynomial.map_mul,map_mul]]
  exact natDegree_mul (zroll_ne hp) (zroll_ne ht)
theorem highZ_le : highZ P ≤ H ↔ ∀ i, narrow (P.coeff i) H := by
  rw [highZ,zroll,axis_bound]
  simp only [coeff_map,narrow_iff]
  rfl
end Koala73.Polar
end
end
end UnitLegacyPart184

section UnitClearingCore
/- Moved unchanged from the Estuary series at 39db4b51 to shorten the import path. -/
set_option linter.unusedSectionVars false
/- Carry71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem fixed_list_full {D : Polynomial K} (hD : Generator G.loss (turn G.loss) D) :
    ∃ r' g', Scalar r' g' t (131071 + G.B.natDegree - G.toll D) ∧
      (∀ z ∈ t, T.g z - T.g w = (G.loss * D) * g' z) ∧
      ∀ z ∈ t, zeros u f z ⊆ marks r' (g' z) := by
  have hn := mul_ne_zero G.loss_ne hD.nonzero
  have hi : NoSites (G.loss*D) := by
    intro i
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (G.loss_sites i) (hD.sites i)
  have hf : turn (G.loss*D) = G.loss*D := (map_mul turn _ _).trans hD.acts.symm
  choose! g' hg using G.length hD
  let r' := fun i => (T.word i - Polynomial.eval (P1.node i) (T.g w)) /
    Polynomial.eval (P1.node i) (G.loss*D)
  refine ⟨r',g',⟨⟨?_,?_,?_,T.mass⟩,?_,?_⟩,hg,?_⟩
  · intro z hz y hy he
    apply T.inj hz hy
    suffices T.g z - T.g w = T.g y - T.g w from sub_left_inj.mp this
    rw [hg z hz,hg y hy,he]
  · intro z hz
    by_cases ha : g' z = 0
    · simp [ha]
    have hx := (Polynomial.natDegree_sub_le (T.g z) (T.g w)).trans
      (max_le (T.degree hz) (T.degree T.center))
    rw [hg z hz,Polynomial.natDegree_mul hn ha,
      Polynomial.natDegree_mul G.loss_ne hD.nonzero,G.loss_degree] at hx
    obtain ⟨ha',hb'⟩ := C.size
    have hc := G.splitL
    unfold toll fee
    omega
  · intro z hz
    apply (T.scalar.mass z hz).trans
    apply card_le_card
    intro i hi'
    refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
    rw [mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,(mem_filter.mp hi').2]
  · intro i
    dsimp only [r']
    rw [map_div₀,map_sub,T.prime,←eval_turn,←eval_turn,hf,T.fixed w T.center]
  · intro z hz
    apply mul_left_cancel₀ hn
    have hx := congrArg turn (hg z hz)
    rw [map_sub,T.fixed z hz,T.fixed w T.center,map_mul,hf] at hx
    exact hx.symm.trans (hg z hz)
  · intro z hz i hi₀
    refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
    rw [mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,T.hit hz hi₀]
end Kernel
end Koala73.Slices.Orbit
end
end
/- SlopeIdentity71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
theorem reduce71 {t : Finset K} (h : Critical u f t) (hs : Family u f s) :
    ∃ G P Q R : Form3, G ≠ 0 ∧ thin 8 G ∧ Reduced P Q R ∧
      ∀ z ∈ s, value z G ≠ 0 → value z P*f z + value z Q*primeMap f z = value z R := by
  obtain ⟨T,ht⟩ := join h
  have hl : short T := ht
  obtain ⟨ha,hb⟩ := hl.live h
  obtain ⟨G,P,Q,R,hg,hp,hq,hr,hpr⟩ := extract ha T.B T.R
  have hpn : P ≠ 0 := right_ne_zero_of_mul (hp ▸ ha : G*P ≠ 0)
  have hqn : Q ≠ 0 := right_ne_zero_of_mul (hq ▸ hb : G*Q ≠ 0)
  have hthin : thin 8 G := ⟨(deg_le hpn hp 1).trans hl.thinA.1,(deg_le hpn hp 2).trans hl.thinA.2⟩
  refine ⟨G,P,Q,R,hg,hthin,⟨hpr,hpn,hqn,fun i => (small_factor hg hp i).trans (ht.1 i),
    fun i => (small_factor hg hq i).trans (ht.2.1 i),
    fun i => (small_factor hg hr i).trans (ht.2.2 i)⟩,?_⟩
  intro z hz hn
  have hL := hl.allowed.compare hs z hz
  rw [hp,hq,hr,map_mul,map_mul,map_mul,mul_assoc,mul_assoc,←mul_add] at hL
  exact mul_left_cancel₀ hn hL
end Koala73.Slices.Twin
end
end

/- SlopeMark71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
open Koala73.Square
private theorem take_union71 (U : Finset I) (B : I → Finset K) (i : I) (z : K)
    (hi : i ∈ U) (hz : z ∈ B i) : z ∈ U.biUnion B :=
  mem_biUnion.mpr ⟨i,hi,hz⟩
theorem remark71 (h : Family u f s) {G : Form3} (hg : G ≠ 0) (hg' : thin 8 G)
    (hr : Reduced P Q R)
    (he : ∀ z ∈ s, value z G ≠ 0 → value z P*f z + value z Q*primeMap f z = value z R)
    (J : Finset I) (hJ : ∀ i, defect u P Q R i ≠ 0 → i ∈ J)
    (hcost : 8+p*8+J.card*n ≤ s.card-b) (hb : 133021931750570104 ≤ b)
    (hcst : ∀ i, (s.filter (fun z => Twin.point z (defect u P Q R i) = 0 ∧ defect u P Q R i ≠ 0)).card ≤ n) :
    ∃ t ⊆ s, b ≤ t.card ∧ Marked u f t P Q R := by
  let B (i : I) := s.filter fun z => Twin.point z (defect u P Q R i) = 0 ∧ defect u P Q R i ≠ 0
  let E := s.filter fun z => value z G = 0
  let L := E ∪ J.biUnion B
  have hc : L.card ≤ 8+p*8+J.card*n := by
    refine (card_union_le ..).trans (Nat.add_le_add (hg'.few (by decide) hg s) ?_)
    exact card_biUnion_le_card_mul _ _ _ (fun i _ => hcst i)
  have hn (z : K) (hz : z ∈ s \ L) : value z G ≠ 0 := by
    intro hv
    exact (mem_sdiff.mp hz).2 (mem_union.mpr (.inl (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hv⟩)))
  have hd : describes f (s \ L) P Q R :=
    fun z hz => he z (mem_sdiff.mp hz).1 (hn z hz)
  have hmass : b ≤ (s \ L).card := by
    clear hd hn hcst hJ he hr hg' hg h
    have hl := le_card_sdiff L s
    have hp : 0 < 8+p*8+J.card*n := by omega
    omega
  refine ⟨s \ L,sdiff_subset,hmass,Family.sub h (show s \ L ⊆ s from sdiff_subset),hb.trans hmass,hr,?_,hd⟩
  intro z hz i hi
  by_contra hbad
  have hi' : z ∈ B i := mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hit_zero hi (hd z hz),hbad⟩
  have hiu : i ∈ J := hJ i hbad
  have hbi : z ∈ J.biUnion B := take_union71 J B i z hiu hi'
  exact (mem_sdiff.mp hz).2 (mem_union.mpr (.inr hbi))
end Koala73.Slices.Orbit
end
end

/- SlopeCost71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
open Koala73.Square
theorem transfer_cost71 {m : ℕ} (hs : 142007246494427711 ≤ m) :
    8+p*8+(univ : Finset I).card*(8+p*8) ≤ m-133021931750570104 := by
  have hc : (univ : Finset I).card = 262144 := card_univ.trans IRSProfile.card_index
  rw [hc]
  exact (show 8+p*8+262144*(8+p*8) ≤ 142007246494427711-133021931750570104 by decide +kernel).trans
    (Nat.sub_le_sub_right hs 133021931750570104)
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem glen_coherent_many71 (h : Marked u f s P Q R) (hs : 173316889118321015 ≤ s.card) :
    ∃ t ⊆ s, 173316884856908147 ≤ t.card ∧ ∀ z ∈ t, Clean P Q z := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := affine h
  let D := drops s P ∪ drops s Q
  have hb := drops_bound ⟨h₁.le.trans (by decide),h₂⟩ h.red.lp s
  have hc := drops_bound ⟨h₃,h₄.le.trans (by decide)⟩ h.red.lq s
  have hd : D.card ≤ (1+p*1)+(1+p*1) :=
    (card_union_le ..).trans (Nat.add_le_add hb hc)
  refine ⟨s \ D,sdiff_subset,?_,?_⟩
  · refine le_trans ?_ (le_card_sdiff _ _)
    exact (show 173316884856908147 ≤ 173316889118321015 - ((1+p*1)+(1+p*1))
      by decide +kernel).trans ((Nat.sub_le_sub_right hs _).trans (Nat.sub_le_sub_left hd _))
  intro z hz
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hz
  unfold D at hn
  simp only [mem_union,drops,mem_filter,hs,true_and,not_or,not_not] at hn
  exact ⟨hn.1,hn.2,norm_identity h z⟩
theorem glen_clear_many71 (h : Marked u f s P Q R) (hs : 173316889118321015 ≤ s.card) :
    ∃ t ⊆ s, 173268438984718289 ≤ t.card ∧ ∀ z ∈ t, Clear P Q z := by
  obtain ⟨t,hs,ht,hc⟩ := glen_coherent_many71 h hs
  let D := t.filter (fun z => Twin.point z (deltaSeed P Q) = 0)
  obtain ⟨ha,hb⟩ := delta_cap h
  have he : encode (deltaSeed P Q) ≠ 0 :=
    fun hn => deltaSeed_ne h (encode_zero _ (ha.trans_lt (by decide)) hn)
  have hd : D.card ≤ 22737+p*22737 := by
    refine le_trans ?_ ((encode_degree _).trans (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)))
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
    intro z hz
    change ((Polynomial.evalRingHom z).comp encode) (deltaSeed P Q) = 0
    rw [point_eq]
    exact (mem_filter.mp hz).2
  refine ⟨t \ D,Subset.trans sdiff_subset hs,le_trans ?_ (le_card_sdiff _ _),?_⟩
  · exact (show 173268438984718289 ≤ 173316884856908147 - (22737+p*22737)
      by decide +kernel).trans ((Nat.sub_le_sub_right ht _).trans (Nat.sub_le_sub_left hd _))
  intro z hz
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
  exact ⟨hc z hm,at_delta (hc z hm) (fun he => hn (mem_filter.mpr ⟨hm,he⟩))⟩
end Koala73.Slices.Orbit
end
end
/- ChallisCount71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable {u : Words} {f g : Decoders} {s t : Finset K}
variable {P Q R : Form3} {z w : K} {J : Finset I}
namespace Challis71
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
theorem restore (h : Marked u f t P Q R) (hf : Family u f s)
    (hJ : ∀ i, defect u P Q R i ≠ 0 → i ∈ J)
    (hj : J.card + widthPair P Q ≤ 33699) : describes f s P Q R := by
  intro z hz
  by_contra hn
  let L := value z P * f z + value z Q * primeMap f z - value z R
  have hd : L.natDegree ≤ 131071 + widthPair P Q := by
    have h₁ := (value_degree z P).trans (le_max_left (degreeOf 0 P) (degreeOf 0 Q))
    have h₂ := (value_degree z Q).trans (le_max_right (degreeOf 0 P) (degreeOf 0 Q))
    have hu := Soft.poly_bound hf z hz
    have hv : (primeMap f z).natDegree ≤ 131071 := Polynomial.natDegree_map_le.trans hu
    refine (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ((value_degree z R).trans h.height))
    rw [add_comm 131071]
    exact (Polynomial.natDegree_add_le ..).trans (max_le
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h₁ hu))
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h₂ hv)))
  have hr : (zeros u f z \ J).card ≤ L.natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (show L ≠ 0 from sub_ne_zero.mpr hn) P1.node.injective.injOn
    intro i hi
    obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
    have ht : defect u P Q R i = 0 := by
      by_contra h'
      exact hout (hJ i h')
    have ha := sub_eq_zero.mp (show Polynomial.eval (P1.node i) (f z) -
      (u 0 i + z * u 1 i) = 0 from (mem_filter.mp hi).2)
    have he := mix_site h ht z z
    rw [mix_self] at he
    unfold L primeMap
    rw [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
      Soft.Twist.conjugate,ha,← he,sub_self]
  have hm : 176547 ≤ (zeros u f z).card := hf.mass z hz
  have hs := card_le_card_sdiff_add_card (s := zeros u f z) (t := J)
  omega
theorem restore_marked (h : Marked u f t P Q R) (hf : Family u f s)
    (hsize : 173495193024837437 ≤ s.card)
    (hJ : ∀ i, defect u P Q R i ≠ 0 → i ∈ J) (hj : J.card + widthPair P Q ≤ 33699) :
    ∃ S ⊆ s, s.card ≤ S.card + J.card*(1+p*1) ∧ Marked u f S P Q R := by
  have hd := restore h hf hJ hj
  let E (i : I) := s.filter fun z => Twin.point z (defect u P Q R i) = 0 ∧ defect u P Q R i ≠ 0
  have hc : (J.biUnion E).card ≤ J.card*(1+p*1) :=
    card_biUnion_le_card_mul J E _ (fun i _ => precise_cost h i s)
  have hs : s.card ≤ (s \ J.biUnion E).card + J.card*(1+p*1) :=
    (card_le_card_sdiff_add_card (s := s) (t := J.biUnion E)).trans (Nat.add_le_add_left hc _)
  refine ⟨s \ J.biUnion E,sdiff_subset,hs,hf.sub sdiff_subset,?_,h.red,?_,
    fun z hz => hd z (mem_sdiff.mp hz).1⟩
  · rw [show 1+p*1 = 2130706434 by decide +kernel] at hs
    omega
  intro z hz i hi
  by_contra hbad
  have he : z ∈ E i := mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hit_zero hi
    (hd z (mem_sdiff.mp hz).1),hbad⟩
  exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨i,hJ i hbad,he⟩)
variable {T : Descent u f s t P Q R w} {C₀ : Conductor T}
theorem q_line (G : Kernel C₀) (z : K) :
    value z Q = value 0 Q + Polynomial.C z * (value 1 Q - value 0 Q) := by
  apply mul_right_cancel₀ G.ratio_ne
  rw [add_mul,mul_assoc (Polynomial.C z),sub_mul,G.scale_eq z,G.scale_eq 0,G.scale_eq 1,
    G.scale_linear z]
  ring
theorem p_line (G : Kernel C₀) (z : K) :
    value z P = value 0 P + Polynomial.C (σ z) * (value 1 P - value 0 P) := by
  have hC : turn (Polynomial.C z) = Polynomial.C (σ z) := Polynomial.map_C ..
  apply mul_right_cancel₀ (show turn (value w Q) ≠ 0 from
    Polynomial.map_ne_zero (T.good w T.center).right.1)
  rw [add_mul,mul_assoc (Polynomial.C (σ z)),sub_mul,aligned T.h z w,aligned T.h 0 w,
    aligned T.h 1 w,q_line G z,map_add turn,map_mul turn,map_sub turn,hC]
  ring
def linePoly (A B : Polynomial K) : Polynomial Form2 :=
  A.map MvPolynomial.C + Polynomial.C (MvPolynomial.X 0) * B.map MvPolynomial.C
theorem line_degree (A B : Polynomial K) (j : Fin 2) (l : ℕ) :
    degreeOf j ((linePoly A B).coeff l) ≤ if j = 0 then 1 else 0 := by
  rw [linePoly,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_map,
    Polynomial.coeff_map]
  exact (degreeOf_add_le ..).trans (max_le (by simp)
    ((degreeOf_mul_C_le ..).trans_eq (degreeOf_X ..)))
theorem constant_map (A : Polynomial K) (z : K) :
    (A.map (MvPolynomial.C : K →+* Form2)).map (Twin.point z) = A := by
  rw [Polynomial.map_map,show (Twin.point z).comp MvPolynomial.C = RingHom.id K by
    ext c
    simp [Twin.point],Polynomial.map_id]
theorem read_line (A B : Polynomial K) (z : K) :
    (linePoly A B).map (Twin.point z) = A + Polynomial.C z * B := by
  rw [linePoly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    constant_map,constant_map]
  simp [Twin.point]
theorem clear_of_tests (h : Marked u f s P Q R)
    {D Y₁ : Polynomial K} (hD : D ≠ 0) (hq : value z Q = D * Y₁)
    (h₀ : Polynomial.resultant (value z P) D (degreeOf 0 P) D.natDegree ≠ 0)
    (h₁ : Polynomial.resultant (value z P) Y₁ (degreeOf 0 P)
      (degreeOf 0 P-D.natDegree) ≠ 0) : Clear P Q z := by
  have hh := norm_identity h z
  have hpos := positive h
  have hy : Y₁ ≠ 0 := by
    intro hz
    apply h₁
    rw [hz,Polynomial.resultant_zero_right,zero_pow (by omega : degreeOf 0 P ≠ 0),zero_mul]
  have hn : value z Q ≠ 0 := hq.trans_ne (mul_ne_zero hD hy)
  have hp : value z P ≠ 0 := by
    intro hz
    apply (cycle_height (neg_ne_zero.mpr hn) 6).1
    rw [← hh,hz,cycleProd,zero_mul]
  have he := (cycle_height hp 6).2
  rw [hh,(cycle_height (neg_ne_zero.mpr hn) 6).2,Polynomial.natDegree_neg] at he
  have hm : (value z Q).natDegree = D.natDegree + Y₁.natDegree := by
    rw [hq,Polynomial.natDegree_mul hD hy]
  have htop : (value z P).natDegree = degreeOf 0 P := by
    apply le_antisymm (value_degree z P)
    by_contra! hlt
    exact h₁ (Polynomial.resultant_eq_zero_of_lt_lt _ _ _ _ hlt (by omega))
  have hy' : Y₁.natDegree = degreeOf 0 P - D.natDegree := by omega
  have hq' : (value z Q).natDegree = degreeOf 0 Q := by
    rw [← equal_degree h]
    omega
  refine ⟨⟨⟨hp,htop⟩,⟨hn,hq'⟩,hh⟩,?_⟩
  rw [hq]
  apply IsCoprime.mul_right
  · by_contra hbad
    apply h₀
    rw [← htop]
    exact Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hp,hbad⟩
  by_contra hbad
  apply h₁
  rw [← hy',← htop]
  exact Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hp,hbad⟩
theorem roots_bound (H : Form2) (φ : K → K) (hi : Function.Injective φ)
    (hn : Twin.point (φ w) H ≠ 0) (S : Finset K) :
    (S.filter fun z => Twin.point (φ z) H = 0).card ≤ degreeOf 0 H + p * degreeOf 1 H := by
  have he : encode H ≠ 0 := by
    intro hz
    apply hn
    rw [← Twin.point_eq,RingHom.comp_apply,hz,map_zero]
  refine le_trans ?_ (encode_degree H)
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he hi.injOn
  intro z hz
  change ((Polynomial.evalRingHom (φ z)).comp encode) H = 0
  rw [Twin.point_eq]
  exact (mem_filter.mp hz).2
theorem clear_cost (G : Kernel C₀) (S : Finset K) :
    ∃ U ⊆ S, S.card ≤ U.card +
      ((degreeOf 0 P - G.B.natDegree)*(1+p*1) + 2*G.B.natDegree) ∧
      ∀ z ∈ U, Clear P Q z := by
  let D := turn G.B
  have hD : D ≠ 0 := Polynomial.map_ne_zero G.b_ne
  have hb : D.natDegree = G.B.natDegree := turn_degree _
  let e := degreeOf 0 P
  let m := e-D.natDegree
  let A := value 0 P
  let B := value 1 P - A
  obtain ⟨U,hU⟩ := G.fixed 0
  obtain ⟨V,hV⟩ := G.fixed 1
  let Y₁ := fun z : K => U + Polynomial.C z * (V-U)
  have hq (z : K) : value z Q = D*Y₁ z := by
    rw [q_line G z,hU,hV]
    unfold D Y₁
    ring
  let H₀ := (linePoly A B).resultant (D.map MvPolynomial.C) e D.natDegree
  let H₁ := (layers P).resultant (linePoly U (V-U)) e m
  have he₀ (z : K) :
      Twin.point (σ z) H₀ = Polynomial.resultant (value z P) D e D.natDegree := by
    unfold H₀
    rw [← Polynomial.resultant_map_map,constant_map,read_line]
    exact congrArg (fun X₁ => Polynomial.resultant X₁ D e D.natDegree) (p_line G z).symm
  have he₁ (z : K) : Twin.point z H₁ = Polynomial.resultant (value z P) (Y₁ z) e m := by
    unfold H₁
    rw [← Polynomial.resultant_map_map,read_line,value_apply]
  have hw := T.good w T.center
  have htop : (value w P).natDegree = e := hw.left.2
  have hy : Y₁ w ≠ 0 := right_ne_zero_of_mul ((hq w).symm.trans_ne hw.right.1)
  have hy' : (Y₁ w).natDegree = m := by
    have hh := hw.right.2
    rw [hq,Polynomial.natDegree_mul hD hy,← equal_degree T.h] at hh
    unfold m e
    omega
  have hr : IsCoprime (value w P) (D * Y₁ w) := by rw [← hq]; exact hw.rel
  have hn₀ : Twin.point (σ w) H₀ ≠ 0 := by
    rw [he₀,← htop]
    exact fun hn => (Polynomial.resultant_eq_zero_iff.mp hn).2 hr.of_mul_right_left
  have hn₁ : Twin.point (id w) H₁ ≠ 0 := by
    rw [id_eq,he₁,← htop,← hy']
    exact fun hn => (Polynomial.resultant_eq_zero_iff.mp hn).2 hr.of_mul_right_right
  obtain ⟨ha,hb',_⟩ := affine T.h
  have h₀ (j : Fin 2) : degreeOf j H₀ ≤ D.natDegree * (if j=0 then 1 else 0) := by
    refine (bound_result j (linePoly A B) (D.map MvPolynomial.C) e D.natDegree
      (if j=0 then 1 else 0) 0 (line_degree A B j)
      (fun l => by rw [Polynomial.coeff_map]; simp)).trans ?_
    rw [mul_zero,zero_add]
  have h₁ : degreeOf 0 H₁ ≤ e := by
    refine (bound_result 0 (layers P) (linePoly U (V-U)) e m 0 1
      (fun l => (degreeOf_coeff_finSuccEquiv P 0 l).trans ha.le)
      (line_degree U (V-U) 0)).trans ?_
    simp
  have h₂ : degreeOf 1 H₁ ≤ m := by
    refine (bound_result 1 (layers P) (linePoly U (V-U)) e m 1 0
      (fun l => (degreeOf_coeff_finSuccEquiv P 1 l).trans hb')
      (line_degree U (V-U) 1)).trans ?_
    simp
  let bad₀ := S.filter fun z => Twin.point (σ z) H₀ = 0
  let bad₁ := S.filter fun z => Twin.point z H₁ = 0
  have hd₀ : bad₀.card ≤ D.natDegree := by
    refine (roots_bound H₀ σ σ.injective hn₀ S).trans ?_
    have h₃ : degreeOf 0 H₀ ≤ D.natDegree := by simpa using h₀ 0
    have h₄ : degreeOf 1 H₀ = 0 := by simpa using h₀ 1
    rw [h₄,mul_zero,add_zero]
    exact h₃
  have hd₁ : bad₁.card ≤ e+p*m :=
    (roots_bound H₁ id Function.injective_id hn₁ S).trans
      (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂))
  refine ⟨S \ (bad₀ ∪ bad₁),sdiff_subset,?_,?_⟩
  · have hsize := card_le_card_sdiff_add_card (s := S) (t := bad₀ ∪ bad₁)
    have hbound := (card_union_le bad₀ bad₁).trans (Nat.add_le_add hd₀ hd₁)
    have hdeg : D.natDegree ≤ e := by
      have hval := hw.right.2
      rw [hq,Polynomial.natDegree_mul hD hy,← equal_degree T.h] at hval
      unfold e
      omega
    have hz : e = m + G.B.natDegree := by unfold m; omega
    have htotal : D.natDegree + (e + p*m) =
        (e - G.B.natDegree) * (1+p*1) + 2*G.B.natDegree := by
      rw [hb,hz,Nat.add_sub_cancel]
      ring
    exact hsize.trans (Nat.add_le_add_left (hbound.trans_eq htotal) _)
  intro z hz
  have hn := (mem_sdiff.mp hz).2
  have hs := (mem_sdiff.mp hz).1
  refine clear_of_tests T.h hD (hq z) ?_ ?_
  · have hz' : Twin.point (σ z) H₀ ≠ 0 :=
      fun he => hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hs,he⟩)))
    rw [he₀] at hz'
    exact hz'
  · have hz' : Twin.point z H₁ ≠ 0 :=
      fun he => hn (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hs,he⟩)))
    rw [he₁] at hz'
    exact hz'
end Challis71
end Koala73.Slices.Orbit
end
end
end UnitClearingCore
