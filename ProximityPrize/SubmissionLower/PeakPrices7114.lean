import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.RibbonTiny
import ProximityPrize.SubmissionLower.QuinticContact
import ProximityPrize.SubmissionLower.PeakShift0
import ProximityPrize.SubmissionLower.PeakShift1
import ProximityPrize.SubmissionLower.PeakShift2
import ProximityPrize.SubmissionLower.PeakShift3
import ProximityPrize.SubmissionLower.PeakCoupons7114
import ProximityPrize.SubmissionLower.PeakSorted7114
import ProximityPrize.SubmissionLower.RibbonParents
set_option Elab.async false
set_option linter.all false

section
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
set_option autoImplicit false
noncomputable section
namespace Koala29.Contact.MissCount
open Finset Module
open scoped Classical

def support (B W S v : ℕ) : Set (Fin 4 →₀ ℕ) :=
  { e | e 0 + e 1 ≤ B ∧ e 3 < S ∧ e 2 < v ∧ W + e 1 ≤ e 0 + 2 * e 2 }

def space (K : Type*) [Field K] (B W S v : ℕ) : Submodule K (MvPolynomial (Fin 4) K) :=
  MvPolynomial.restrictSupport K (support B W S v)

def fac (x : ℕ) := (1+x/2)*(1+x-x/2)

def total (B W S v : ℕ) := S * ∑ j ∈ range v, fac (B-W+2*j)

variable {B W S v : ℕ}

instance finite_space (K : Type*) [Field K] (B W S v : ℕ) :
    Module.Finite K (space K B W S v) := by
  let idx : support B W S v → Fin (B+1) × Fin (B+1) × Fin v × Fin S := fun e =>
    ⟨⟨e.val 0,by have := e.property.1; omega⟩,
      ⟨e.val 1,by have := e.property.1; omega⟩,
      ⟨_,e.property.2.2.1⟩,⟨_,e.property.2.1⟩⟩
  have hi : Function.Injective idx := by
    intro a b h
    simp only [idx,Prod.mk.injEq,Fin.mk.injEq] at h
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  letI := Fintype.ofInjective idx hi
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport K (support B W S v))

private abbrev Slice (x : ℕ) := Σ u : Fin (x/2+1), Fin (x+1-2*u.val)

private abbrev Layout (B W S v : ℕ) :=
  Fin S × Σ j : Fin v, Slice (B-W+2*j.val)

private def encode (hle : W ≤ B) (hv : 2*(v-1) ≤ W) :
    support B W S v ≃ Layout B W S v where
  toFun e := by
    have h₀ := e.property.1
    have h₃ := e.property.2.1
    have h₂ := e.property.2.2.1
    have h₁ := e.property.2.2.2
    exact ⟨⟨_,h₃⟩,⟨_,h₂⟩,⟨e.val 1,by dsimp; omega⟩,
      ⟨e.val 0-(W+e.val 1-2*e.val 2),by dsimp; omega⟩⟩
  invFun p := by
    let s := p.1.val
    let j := p.2.1.val
    let u := p.2.2.1.val
    let r := p.2.2.2.val
    refine ⟨Finsupp.equivFunOnFinite.symm ![r+(W+u-2*j),u,j,s],?_⟩
    change r+(W+u-2*j)+u ≤ B ∧ s < S ∧ j < v ∧ W+u ≤ r+(W+u-2*j)+2*j
    have hr : r < B-W+2*j+1-2*u := p.2.2.2.isLt
    have hj : j < v := p.2.1.isLt
    exact ⟨by omega,p.1.isLt,hj,by omega⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    fin_cases i
    · change e.val 0-(W+e.val 1-2*e.val 2)+(W+e.val 1-2*e.val 2)=e.val 0
      have := e.property.2.2.2
      omega
    all_goals rfl
  right_inv p := by
    rcases p with ⟨⟨s,hs⟩,⟨j,hj⟩,⟨u,hu⟩,⟨r,hr⟩⟩
    apply Prod.ext
    · rfl
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    apply Fin.ext
    exact Nat.add_sub_cancel _ _

private theorem card_slice (x : ℕ) : Fintype.card (Slice x) = fac x := by
  simp only [Slice,Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => x+1-2*i)]
  let m := x/2+1
  have haux : (∑ i ∈ range m, (x+1-2*i)) + (∑ i ∈ range m, i)*2 = m * (x+1) := by
    rw [Finset.sum_mul,← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range m, (x+1) := by
        apply sum_congr rfl
        intro i hi
        have : i < x/2+1 := mem_range.mp hi
        omega
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  rw [sum_range_id_mul_two,show m-1=x/2 by unfold m; omega] at haux
  rw [fac,add_comm 1 (x/2),add_comm 1 x,Nat.mul_sub]
  exact Nat.eq_sub_of_add_eq haux

theorem dim_space (K : Type*) [Field K] {B W S v : ℕ} (hle : W ≤ B) (hv : 2*(v-1) ≤ W) :
    finrank K (space K B W S v) = total B W S v := by
  letI := Fintype.ofEquiv _ (encode (S:=S) hle hv).symm
  rw [space,finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K _),
    Fintype.card_congr (encode hle hv)]
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma,total]
  simp only [card_slice]
  rw [Fin.sum_univ_eq_sum_range (fun j => fac (B-W+2*j))]

end Koala29.Contact.MissCount
end


set_option autoImplicit false
namespace Quartz72.Pressure.Tiny
open MvPolynomial

theorem entire_cost {P : Panel} {R : Frame} {y m : ℕ}
    (hv : degreeOf 1 P ≤ y) (hh : xVar^m ∣ R.shift P)
    {e : Exp} (he : e ∈ (R.move P).support) :
    m + e 1 ≤ e 0 + 2 * e 2 + y := by
  rw [R.shift_scale] at hh
  exact (shift_lower (R.move_jdeg P) ((R.move_slope P).trans hv) hh he).2

theorem entire_support {P : Panel} {R : Frame} {B w S W m v : ℕ}
    (hp : P ∈ strip B w S) (hh : xVar^m ∣ R.shift P) (hm : W + w ≤ m)
    {e : Exp} (he : e ∈ (R.move P).support) (hv : e 2 < v) :
    e 0 + e 1 ≤ B ∧ e 3 < S + B ∧ e 2 < v ∧ W + e 1 ≤ e 0 + 2 * e 2 := by
  obtain ⟨hb,_,hs⟩ := mem_strip.mp (R.move_strip hp) e he
  have hw : degreeOf 1 P ≤ w := degreeOf_le_iff.mpr fun d hd => (mem_strip.mp hp d hd).2.1
  have hc := entire_cost hw hh he
  exact ⟨hb,hs,hv,by omega⟩

end Quartz72.Pressure.Tiny

namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open K1_14 (L)
open MvPolynomial

namespace Pressure.Tiny.Miss

theorem move_contact {R : Frame} {P Q : Panel} {v : ℕ} {F : Polynomial L} {z : L}
    (hz : sample F z P = 0) (hd : ∃ T : Panel, xVar^v ∣ R.move Q - R.move P * T) :
    (Polynomial.X - Polynomial.C R.α)^v ∣ sample F z Q := by
  obtain ⟨T,hT⟩ := hd
  have h := map_dvd (sample (Germ.delta R F z) z) hT
  have hx : sample (Germ.delta R F z) z xVar = Polynomial.X := insert_X ..
  rw [map_sub,map_mul,Germ.moved,Germ.moved,hz,map_zero,zero_mul,sub_zero,
    map_pow,hx] at h
  exact Sheet.remove_taylor h

theorem move_prime {R : Frame} {P : Panel} (hi : Irreducible P)
    (hs : 0 < degreeOf 1 P) : ¬ xVar ∣ R.move P := by
  intro hx
  obtain ⟨e,he,hz⟩ := base_nonempty R hi hs
  have h := divide_iff.mp (show xVar^1 ∣ R.move P by rwa [pow_one]) e he
  omega

open Finset
open scoped Classical

private theorem credit52_count {ι : Type} [Fintype ι] (Q : ι → Prop) [DecidablePred Q]
    (hn : Fintype.card ι = 262144) (hc : 178305 ≤ (univ.filter Q).card) :
    10571953 ≤ ∑ i, if Q i then 56 else 7 := by
  have h : (∑ i, if Q i then 56 else 7) =
      (∑ i, if Q i then 49 else 0) + ∑ _ : ι, 7 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases hh : Q i <;> simp [hh]
  rw [h, ← sum_filter, sum_const, sum_const, card_univ, hn, smul_eq_mul, smul_eq_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right 49 hc) (262144 * 7)

theorem credit52 {A : I → Frame} {f : Polynomial L} {z : L}
    (hs : target ≤ score A f z) :
    10571953 ≤ ∑ i, if (A i).hit f z then 56 else 7 :=
  credit52_count (fun i => (A i).hit f z) IRSProfile.card_index
    ((show 178305 ≤ target by decide).trans hs)

end Pressure.Tiny.Miss
end Quartz72


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open K1_14 (L)
open MvPolynomial Finset
open Module (finrank)
open scoped Pointwise Classical
open Koala29.Contact.MissCount (space total dim_space)
namespace Pressure.Tiny.Miss
variable {P Q : Panel} {D q B W S E v : ℕ}

def modMap (P : Panel) (v : ℕ) :
    Panel →ₗ[L] (Panel ⧸ Ideal.span {P,xVar^v}) :=
  (Ideal.Quotient.mkₐ L (Ideal.span {P,xVar^v})).toLinearMap

theorem mod_zero (h : modMap P v Q = 0) :
    ∃ T : Panel, xVar^v ∣ Q-P*T := by
  change Ideal.Quotient.mk (Ideal.span {P,xVar^v}) Q = 0 at h
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨a,b,?_⟩
  rw [← hab]
  ring

theorem mod_zero_of (T : Panel) (h : xVar^v ∣ Q-P*T) :
    modMap P v Q = 0 := by
  change Ideal.Quotient.mk (Ideal.span {P,xVar^v}) Q = 0
  obtain ⟨b,hb⟩ := h
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_pair.mpr
  exact ⟨T,b,by rw [mul_comm b,← hb];ring⟩

def keep (v : ℕ) (Q : Panel) : Panel :=
  ∑ e ∈ Q.support with e 2 < v, monomial e (Q.coeff e)

theorem coeff_keep (v : ℕ) (Q : Panel) (e : Exp) :
    (keep v Q).coeff e = if e 2 < v then Q.coeff e else 0 := by
  rw [keep,MvPolynomial.coeff_sum]
  simp only [coeff_monomial,Finset.sum_ite_eq',Finset.mem_filter]
  by_cases he : e ∈ Q.support
  · simp only [he,true_and]
  · rw [MvPolynomial.mem_support_iff,not_not] at he
    simp [he]

theorem keep_index {e : Exp} (h : e ∈ (keep v Q).support) :
    e ∈ Q.support ∧ e 2 < v := by
  rw [MvPolynomial.mem_support_iff,coeff_keep] at h
  split at h
  · exact ⟨MvPolynomial.mem_support_iff.mpr h,by assumption⟩
  · contradiction

def keepMap (v : ℕ) : Panel →ₗ[L] Panel where
  toFun := keep v
  map_add' a b := by
    ext e
    simp only [coeff_keep,MvPolynomial.coeff_add]
    split <;> simp
  map_smul' a b := by
    ext e
    simp only [coeff_keep,coeff_smul,RingHom.id_apply]
    split <;> simp

theorem keep_congr (v : ℕ) (Q : Panel) : xVar^v ∣ Q - keep v Q := by
  apply divide_iff.mpr
  intro e he
  by_contra! h
  apply MvPolynomial.mem_support_iff.mp he
  rw [MvPolynomial.coeff_sub,coeff_keep,if_pos h,sub_self]

theorem trunc_mem_of_forall (h : ∀ e ∈ Q.support, e 2 < v →
    e 0 + e 1 ≤ B ∧ e 3 < S ∧ e 2 < v ∧ W + e 1 ≤ e 0 + 2*e 2) :
    modMap P v Q ∈ (space L B W S v).map (modMap P v) := by
  refine ⟨keep v Q,?_,?_⟩
  · apply (mem_restrictSupport_iff L).mpr
    exact fun {e} he => h e (keep_index he).1 (keep_index he).2
  · apply Eq.symm
    rw [← sub_eq_zero,← map_sub]
    exact mod_zero_of 0 (by simpa using keep_congr v Q)

theorem trunc_mem (hu : jdeg Q ≤ B) (hz : degreeOf 3 Q < S)
    (hc : ∀ e ∈ Q.support, W + e 1 ≤ e 0 + 2*e 2) :
    modMap P v Q ∈ (space L B W S v).map (modMap P v) := by
  apply trunc_mem_of_forall
  exact fun e he hv => ⟨(jdeg_index he).trans hu,
    lt_of_le_of_lt (degreeOf_le_iff.mp le_rfl e he) hz,hv,hc e he⟩

theorem product_keep_mem (hu : jdeg P ≤ D) (hz : degreeOf 3 P ≤ E)
    (hc : ∀ e ∈ P.support, q + e 1 ≤ e 0 + 2*e 2 + 2)
    (hB : D+2+W ≤ B)
    (hy : Q ∈ space L (B-D) (W+2-q) (S-E) v) :
    keep v (P*Q) ∈ space L B W S v := by
  apply (mem_restrictSupport_iff L).mpr
  intro e he
  obtain ⟨he',ht⟩ := keep_index he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he')
  have ha₁ := (jdeg_index ha).trans hu
  have ha₂ := degreeOf_le_iff.mp hz a ha
  have ha₃ := hc a ha
  obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := (mem_restrictSupport_iff L).mp hy hb
  refine ⟨?_,?_,ht,?_⟩ <;> simp only [Finsupp.add_apply] <;> omega

theorem keep_mul_inj (hp : ¬xVar ∣ P)
    {Q R : Panel} (hQ : Q ∈ space L B W S v) (hR : R ∈ space L B W S v)
    (h : keep v (P*Q) = keep v (P*R)) : Q = R := by
  have hd : xVar^v ∣ P * (Q-R) := by
    have ha := keep_congr v (P*Q)
    rw [h] at ha
    have hb := dvd_sub ha (keep_congr v (P*R))
    rwa [sub_sub_sub_cancel_right,← mul_sub] at hb
  have hqr : xVar^v ∣ Q-R := (prime_X (i := (2 : Fin 4))).pow_dvd_of_dvd_mul_left v hp hd
  have hmem := (space L B W S v).sub_mem hQ hR
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨e,he⟩ := MvPolynomial.support_nonempty.mpr hn
  have hl := ((mem_restrictSupport_iff L).mp hmem he).2.2.1
  exact hl.not_ge (divide_iff.mp hqr e he)

theorem mod_rank (hu : jdeg P ≤ D) (hz : degreeOf 3 P ≤ E) (hp : ¬xVar ∣ P)
    (hc : ∀ e ∈ P.support, q + e 1 ≤ e 0 + 2*e 2 + 2)
    (hq : q ≤ 7) (hB : D+2+W ≤ B) (hw : 2*(v-1)+5 ≤ W) :
    finrank L ((space L B W S v).map (modMap P v)) +
      total (B-D) (W+2-q) (S-E) v ≤ total B W S v := by
  let A := space L B W S v
  let shortSpace := space L (B-D) (W+2-q) (S-E) v
  let f := (modMap P v).domRestrict A
  let g : shortSpace →ₗ[L] A :=
    ((keepMap v).comp ((LinearMap.mulLeft L P).comp shortSpace.subtype)).codRestrict A
      (fun z => product_keep_mem hu hz hc hB z.property)
  have hker (z : shortSpace) : g z ∈ LinearMap.ker f := by
    change modMap P v (keep v (P*z.val)) = 0
    apply mod_zero_of z.val
    simpa using (dvd_neg.mpr (keep_congr v (P*z.val)))
  let u := g.codRestrict (LinearMap.ker f) hker
  have hinj : Function.Injective u := by
    intro z t h
    exact Subtype.ext (keep_mul_inj hp z.property t.property (congrArg (fun x => x.val.val) h))
  have hs : finrank L shortSpace ≤ finrank L (LinearMap.ker f) := LinearMap.finrank_le_finrank_of_injective hinj
  have hh := f.finrank_range_add_finrank_ker
  dsimp only [f,A] at hh
  rw [LinearMap.range_domRestrict,dim_space L (by omega) (by omega)] at hh
  dsimp only [shortSpace] at hs
  rw [dim_space L (by omega) (by omega)] at hs
  exact (Nat.add_le_add_left hs _).trans_eq hh

end Pressure.Tiny.Miss
end Quartz72
end


section
set_option maxRecDepth 36000
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
open Koala29.Contact.MissCount (space total)
namespace Pressure.Tiny.Miss
theorem escape_extra {B w S h : ℕ} {P : Panel} {M N ExtraCodomain : Type}
    [AddCommGroup M] [Module L M] [Module.Finite L M]
    [AddCommGroup N] [Module L N] [Module.Finite L N]
    [AddCommGroup ExtraCodomain] [Module L ExtraCodomain] [Module.Finite L ExtraCodomain]
    (T : (box B w S h) × M →ₗ[L] N) (U : T.ker →ₗ[L] ExtraCodomain) (hn : P ≠ 0)
    (htest : ∀ f : M, T (0,f) = 0 → f = 0)
    (hc : (S-degreeOf 3 P)*layers (B-jdeg P) (w-degreeOf 1 P) (h-ht P) +
      finrank L N + finrank L ExtraCodomain < S*layers B w h + finrank L M) :
    ∃ x : T.ker, U x = 0 ∧ ¬P ∣ x.val.1.val := by
  obtain ⟨V,hV⟩ := LinearMap.exists_extend U
  have htest' (f : M) (hf : (T.prod V) (0,f) = 0) : f = 0 :=
    htest f (congrArg Prod.fst hf)
  obtain ⟨Q,f,he,hh⟩ := escape (B := B) (w := w) (S := S) (h := h) (M := M)
    (N := N × ExtraCodomain) (T.prod V) hn htest' (by rw [finrank_prod, ← add_assoc]; exact hc)
  have hz : T (Q,f) = 0 := congrArg Prod.fst he
  refine ⟨⟨(Q,f),hz⟩,?_,hh⟩
  rw [← hV]
  exact congrArg Prod.snd he
def board : Board := ⟨5,2,80,16,fun _ => 56⟩
theorem board_regular : board.regular := ⟨by decide,by decide⟩
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {S h E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
abbrev fiber (P : Panel) (S : ℕ) :=
  (space L 80 40 (S+80) 7).map (modMap P 7)
abbrev Second (A : I → Frame) (P : Panel) (S : ℕ) :=
  (i : I) → fiber ((A i).move P) S

instance fiberFinite (P : Panel) (S : ℕ) : Module.Finite L (fiber P S) :=
  Module.Finite.map _ _

instance secondFinite (A : I → Frame) (P : Panel) (S : ℕ) : Module.Finite L (Second A P S) := by
  unfold Second
  infer_instance

abbrev firstGate (hu : jdeg P = 5) (hv : degreeOf 1 P = 2) (A : I → Frame)
    (q : I → ℕ) (S h : ℕ) :=
  Board.gridMap (P := P) board_regular hu.le hv.le A q S h

theorem enter (hu : jdeg P = 5) (hv : degreeOf 1 P = 2)
    (x : (firstGate hu hv A q S h).ker) (i : I) :
    modMap ((A i).move P) 7 ((A i).move (board.adjust P A q S h i x.val)) ∈
      fiber ((A i).move P) S := by
  have hz := Board.gate_zero (hp := board_regular) (hu := hu.le) (hv := hv.le)
    (x := x.val) (A := A) (q := q) (S := S) (h := h) (P := P) x.property i
  rw [Board.gate_value,trim_zero] at hz
  have hr : board.adjust P A q S h i x.val ∈ strip board.B board.w S :=
    Submodule.sub_mem _ (box_strip x.val.1.property)
      ((A i).multiplier_flex_room hu.le hv.le board_regular.1 board_regular.2 (x.val.2 i))
  exact trunc_mem_of_forall fun _ he hv' => entire_support hr hz (by change 40+16 ≤ 56; decide) he hv'

def second (hu : jdeg P = 5) (hv : degreeOf 1 P = 2) (A : I → Frame)
    (q : I → ℕ) (S h : ℕ) :
    (firstGate hu hv A q S h).ker →ₗ[L] Second A P S :=
  LinearMap.pi fun i =>
    (((modMap ((A i).move P) 7).comp
       ((A i).move.toLinearMap.comp (board.adjust P A q S h i))).domRestrict
        (firstGate hu hv A q S h).ker).codRestrict (fiber ((A i).move P) S) (fun x => enter hu hv x i)

theorem trained_rank {p : Board} (hu : jdeg P = p.d) (hv : degreeOf 1 P = p.y)
    (Zdim : ℕ)
    (hc : (S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P) + (S+p.B)*p.fullFee +
      Zdim < S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
      finrank L (p.Report S) + Zdim < S*layers p.B p.w h + finrank L (p.Extra P q S) := by
  rw [hu,hv,p.extra_rank]
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (p.report_rank S) _) _) hc

theorem trained_find (hn : P ≠ 0) (hu : jdeg P = 5) (hv : degreeOf 1 P = 2)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers 75 14 (h-ht P) + (S+80)*board.fullFee +
      finrank L (Second A P S) <
        S*layers 80 16 h + (S-degreeOf 3 P-80)*board.subFee q) :
    ∃ x : (firstGate hu hv A q S h).ker, second hu hv A q S h x = 0 ∧ ¬P ∣ x.val.1.val := by
  apply escape_extra (P:=P) (B:=board.B) (w:=board.w) (S:=S) (h:=h)
    (M:=board.Extra P q S) (N:=board.Report S) (ExtraCodomain:=Second A P S)
    (firstGate hu hv A q S h) (second hu hv A q S h) hn
  · exact Board.gate_test hh (hp := board_regular) (P := P) (hu := hu.le) (hv := hv.le)
  · exact trained_rank (p := board) (P := P) (q:=q) (S:=S) (h:=h) hu hv
      (finrank L (Second A P S)) hc

theorem second_val (hu : jdeg P = 5) (hv : degreeOf 1 P = 2)
    (x : (firstGate hu hv A q S h).ker) (i : I) :
    (second hu hv A q S h x i).val =
      modMap ((A i).move P) 7 ((A i).move (board.adjust P A q S h i x.val)) := rfl

theorem trained (hn : P ≠ 0) (hu : jdeg P = 5) (hv : degreeOf 1 P = 2)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers 75 14 (h-ht P) + (S+80)*board.fullFee +
      finrank L (Second A P S) <
        S*layers 80 16 h + (S-degreeOf 3 P-80)*board.subFee q) :
    ∃ Q ∈ box 80 16 S h, ¬P ∣ Q ∧
      ∀ i, ∃ M : Panel, xVar^56 ∣ (A i).shift (Q-P*M) ∧
        ∃ T : Panel, xVar^7 ∣ (A i).move (Q-P*M) - (A i).move P * T := by
  obtain ⟨x,hx,hnd⟩ := trained_find (S:=S) (h:=h) hn hu hv hh hc
  refine ⟨x.val.1.val,x.val.1.property,hnd,fun i => ?_⟩
  have hz := Board.gate_zero (hp := board_regular) (hu := hu.le) (hv := hv.le)
    (x := x.val) (A := A) (q := q) (S := S) (h := h) (P := P) x.property i
  rw [Board.gate_value,trim_zero] at hz
  refine ⟨(A i).multiplier_flex P 5 2 80 16 S 56 (q i) (x.val.2 i),hz,?_⟩
  have hy := second_val (q:=q) (h:=h) (S:=S) hu hv x i
  rw [hx] at hy
  exact mod_zero hy.symm

end Pressure.Tiny.Miss
end Quartz72
end
end

section
set_option maxRecDepth 36000
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
open Koala29.Contact.MissCount (space total)
namespace Pressure.Tiny.Miss
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {S h E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}

/-- Per-frame price, including both the exact hit constraints and seven
additional coefficients at a nonhit after reducing modulo the moved equation. -/
theorem arithmetic52 {j e R : ℕ} (hj : j ≤ 7) (he : e ≤ E) (hE : 2000000 ≤ E)
    (hr : R + total 75 (42-j) (480*E+80-E) 7 ≤ total 80 40 (480*E+80) 7) :
    (480*E+80)*area 80 16 56 + R ≤
      (1590616+241769*j)*E + (480*E-e-80)*area 75 14 (56-j) := by
  have h1 : area 80 16 56 = 21012 := by decide +kernel
  have h2 : total 80 40 (480*E+80) 7 = (480*E+80)*4060 := by
    unfold total
    rfl
  rw [h1]
  rw [h2] at hr
  interval_cases j
  · have ha : area 75 14 (56-0) = 19075 := by decide +kernel
    have hb : total 75 (42-0) (480*E+80-E) 7 = (480*E+80-E)*2968 := by
      unfold total
      rfl
    rw [ha]
    rw [hb] at hr
    omega
  · have ha : area 75 14 (56-1) = 18340 := by decide +kernel
    have hb : total 75 (42-1) (480*E+80-E) 7 = (480*E+80-E)*3115 := by
      unfold total
      rfl
    rw [ha]
    rw [hb] at hr
    omega
  · have ha : area 75 14 (56-2) = 17620 := by decide +kernel
    have hb : total 75 (42-2) (480*E+80-E) 7 = (480*E+80-E)*3262 := by
      unfold total
      rfl
    rw [ha]
    rw [hb] at hr
    omega
  · have ha : area 75 14 (56-3) = 16915 := by decide +kernel
    have hb : total 75 (42-3) (480*E+80-E) 7 = (480*E+80-E)*3416 := by
      unfold total
      rfl
    rw [ha]
    rw [hb] at hr
    omega
  · have ha : area 75 14 (56-4) = 16225 := by decide +kernel
    have hb : total 75 (42-4) (480*E+80-E) 7 = (480*E+80-E)*3570 := by
      unfold total
      rfl
    rw [ha]
    rw [hb] at hr
    omega
  · have ha : area 75 14 (56-5) = 15550 := by decide +kernel
    have hb : total 75 (42-5) (480*E+80-E) 7 = (480*E+80-E)*3731 := by
      unfold total
      rfl
    rw [ha]
    rw [hb] at hr
    omega
  · have ha : area 75 14 (56-6) = 14890 := by decide +kernel
    have hb : total 75 (42-6) (480*E+80-E) 7 = (480*E+80-E)*3892 := by
      unfold total
      rfl
    rw [ha]
    rw [hb] at hr
    omega
  · have ha : area 75 14 (56-7) = 14245 := by decide +kernel
    have hb : total 75 (42-7) (480*E+80-E) 7 = (480*E+80-E)*4060 := by
      unfold total
      rfl
    rw [ha]
    rw [hb] at hr
    omega

theorem trade52 {x : ℕ} (hx : x ≤ 524288) :
    480*layers 75 14 (10571953-(5*d₀+x)) +
      (262144*1590616+241769*(3*262144 + 2*x)) < 480*layers 80 16 10571953 := by
  have h : 483538*x + 480*layers 75 14 (10571953-(5*d₀+x)) +
      (262144*1590616 + 241769*(3*262144)) ≤ 480*layers 80 16 10571953 - 1 := by
    apply line_lift 75 14 10571953 (5*d₀) (Nat.zero_le _) hx
    · decide +kernel
    · decide +kernel
  omega

theorem contact_sum {a : ℕ} (hu : jdeg P = 5) (ha : a+2 ≤ 5) (hq : ∀ i, q i ≤ 7)
    (hk : ∑ i, cost a 2 (q i) ≤ ht P-d₀*(a+2)) :
    ∃ x ≤ 524288, 5*d₀+x ≤ ht P ∧ ∑ i, q i ≤ 3*262144+2*x := by
  have hx := height_ge P
  rw [hu] at hx
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  have hq' : ∑ i, q i ≤ ∑ i, (a+2*cost a 2 (q i)) :=
    sum_le_sum fun i _ => by unfold cost; omega
  rw [sum_add_distrib,sum_const_push hi,← mul_sum] at hq'
  have hq7 : ∑ i, q i ≤ ∑ _ : I, 7 := sum_le_sum fun i _ => hq i
  rw [sum_const_push hi] at hq7
  unfold sites d₀ at *
  exact ⟨min (ht P-5*131071) 524288, by omega, by omega, by omega⟩

theorem second_sum (hi : Irreducible P) (hu : jdeg P = 5) (hv : degreeOf 1 P = 2)
    (he : degreeOf 3 P+5 ≤ E) (hE : 2000000 ≤ E)
    (hh : Exact A P q) (hq : ∀ i, q i ≤ 7) :
    (480*E+80)*board.fullFee + finrank L (Second A P (480*E)) ≤
      (262144*1590616+241769*(∑ i, q i))*E + (480*E-degreeOf 3 P-80)*board.subFee q := by
  have hlocal (i : I) :
      (480*E+80)*area 80 16 56 + finrank L (fiber ((A i).move P) (480*E)) ≤
        (1590616+241769*q i)*E + (480*E-degreeOf 3 P-80)*area 75 14 (56-q i) := by
    apply arithmetic52 (hq i) (by omega) hE
    have hu' := ((A i).move_jdeg P).trans hu.le
    have hz : degreeOf 3 ((A i).move P) ≤ E :=
      ((A i).move_seed P).trans (by omega)
    exact mod_rank (S := 480*E+80) (B := 80) (W := 40) (v := 7)
      hu' hz (move_prime hi (by omega)) (fun _ hi' => entire_cost hv.le (hh.vanish i) hi')
      (hq i) (by decide) (by decide)
  let _ : ∀ i : I, Module.Free L (fiber ((A i).move P) (480*E)) :=
    fun _ => by infer_instance
  have hr := sum_le_sum (s := univ) (fun i _ => hlocal i)
  have hcard : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← sum_mul,sum_add_distrib,
    sum_const_push hcard 1590616,← mul_sum,← mul_sum] at hr
  unfold Second
  rw [finrank_pi_fintype]
  exact hr


theorem ready (hg : GridData A f Γ) (hi : Irreducible P) (hu : jdeg P = 5)
    (hv : degreeOf 1 P = 2) (he : degreeOf 3 P+5 ≤ E) (hE : 2000000 ≤ E)
    (hz : Solves f Γ P) (hs : 10*E+30 < Γ.card) :
    ∃ Q ∈ box 80 16 (480*E) 10571953, ¬P ∣ Q ∧
      ∀ i, ∃ M : Panel, xVar^56 ∣ (A i).shift (Q-P*M) ∧
        ∃ T : Panel, xVar^7 ∣ (A i).move (Q-P*M) - (A i).move P * T := by
  obtain ⟨q,hq,hh⟩ := exact_profile A hi hu.le (by omega)
  rw [hv] at hq
  obtain ⟨a,ha,hk⟩ := total_cost hg hh hi.ne_zero hv (Nat.le_of_add_right_le he) hs
  rw [hu] at ha
  obtain ⟨x,hx,hd,hc⟩ := contact_sum hu ha hq hk
  have hcost := second_sum hi hu hv he hE hh hq
  have htrade : 480*layers 75 14 (10571953-ht P) + (262144*1590616+241769*∑ i, q i) <
      480*layers 80 16 10571953 :=
    lt_of_le_of_lt (Nat.add_le_add
      (Nat.mul_le_mul_left 480 (layers_mono (Nat.sub_le_sub_left hd 10571953)))
      (Nat.add_le_add_left (Nat.mul_le_mul_left 241769 hc) _)) (trade52 hx)
  have hs' := Nat.mul_lt_mul_of_pos_right htrade (show 0 < E by omega)
  rw [add_mul,mul_right_comm 480,mul_right_comm 480 (layers 80 16 10571953)] at hs'
  have hmain := Nat.mul_le_mul_right (layers 75 14 (10571953-ht P))
    (Nat.sub_le (480*E) (degreeOf 3 P))
  exact trained hi.ne_zero hu hv hh (by omega)
end Pressure.Tiny.Miss
end Quartz72
end
end

section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure.Tiny
variable {P : Panel} {A : I → Frame} {E : ℕ} {f : K → Polynomial L} {Γ : Finset K}

theorem pair52 (hg : GridData A f Γ) (hi : Irreducible P) (hu : jdeg P = 5)
    (hv : degreeOf 1 P = 2) (he : degreeOf 3 P + 5 ≤ E) (hE : 2000000 ≤ E)
    (hz : Solves f Γ P) : Γ.card ≤ 1800000*E := by
  by_cases hs : Γ.card ≤ 10*E+30
  · omega
  obtain ⟨Q,hQ,hnd,ht⟩ := Miss.ready hg hi hu hv he hE hz (not_le.mp hs)
  have hne : Q ≠ 0 := fun hzero => hnd (hzero ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz',hH⟩ := box_caps hQ hne
  have hv' : degreeOf 1 Q ≤ 16 := h₁
  have hu' : jdeg Q ≤ 80 := h₀
  have heQ : degreeOf 3 Q ≤ 480*E := hz'.le
  have heP : degreeOf 3 P ≤ E := by omega
  have hsol : Solves f Γ (Syl.mat P Q 16 2).det := by
    intro z hz₀
    refine Syl.det_zero _ (by decide) hv.le hv' (hz z hz₀) ?_
    by_contra hn
    have hf := degree_floor hg.injective (hg.degree z hz₀) hn
      (fun i => if (A i).hit (f z) (label z) then 56 else 7) (by
        intro i
        obtain ⟨M,hM,hT⟩ := ht i
        split
        · rename_i hit
          have hd := (A i).contact_at hit hM
          rw [map_sub,map_mul,hz z hz₀,zero_mul,sub_zero] at hd
          exact hd
        · have hd := Miss.move_contact (hz z hz₀) hT
          rw [map_sub,map_mul,hz z hz₀,zero_mul,sub_zero] at hd
          exact hd)
    exact hH.not_ge ((Miss.credit52 (hg.hits z hz₀)).trans hf)
  have hb := hg.values (Subset.refl _) (Syl.det_ne hi hv (by decide) hv' hnd)
    (Syl.degree_V ..) (Syl.degree_U hu hu' (by decide)) (Syl.degree_Z heP heQ)
    (by decide) (by decide) hsol
  omega

end Pressure.Tiny
end Quartz72
end
end


/- IrisLineReady -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz72 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
theorem exceeds52 (hx : jetDegree H = 5) (hy : degreeOf 1 H = 2)
    (ht : jetDegree F ≤ 9) (hu : degreeOf 1 F = 9) : ¬ H ∣ F := by
  have hn : F ≠ 0 := by rintro rfl; simp at hu
  rintro ⟨Q,rfl⟩
  have hh := left_ne_zero_of_mul hn
  have hq := right_ne_zero_of_mul hn
  have he : jetDegree (H*Q) = jetDegree H + jetDegree Q :=
    weightedTotalDegree_mul _ H Q hh hq
  rw [degreeOf_mul_eq hh hq] at hu
  have hs := slope_le_jet Q
  omega

/-- Multiplying the quadratic by the slope variable gives the cubic used by
the existing line test. Divisibility is excluded using the original law. -/
theorem certificate52 (hi : H ≠ 0) (hx : jetDegree H = 5) (hy : degreeOf 1 H = 2)
    (hh : degreeOf 2 H ≤ 11000) :
    ∃ R : Law, ¬H ∣ R ∧ degreeOf 1 R ≤ 20 ∧ degreeOf 2 R ≤ 1000000 ∧
      ∀ {T : Type} [Field T] (ρ : Law →+* T), OnLine H ρ → ρ R = 0 := by
  let G : Law := H * MvPolynomial.X 1
  have hg : G ≠ 0 := mul_ne_zero hi (X_ne_zero _)
  have h₁ : degreeOf 1 G = 3 := by
    rw [show G = H * MvPolynomial.X 1 by rfl,degreeOf_mul_eq hi (X_ne_zero _),
      degreeOf_X_self,hy]
  have h₂ : degreeOf 2 G ≤ 11000 := by
    rw [show G = H * MvPolynomial.X 1 by rfl,degreeOf_mul_eq hi (X_ne_zero _),
      degreeOf_X_of_ne (by decide),add_zero]
    exact hh
  obtain ⟨a,b,hab,ha,hb⟩ := two_sites hg h₁
  have hc := det_cap (block_cap h₂ a b)
  rw [show Fintype.card Pair = 9 by simp [Pair]] at hc
  have hd := block_degree h₂ ha hb hab
  refine ⟨_,exceeds52 hx hy hc.jet hd,hd.trans_le (by decide),hc.tag.trans (by decide),?_⟩
  intro T _ ρ h
  apply vanish h₁ a b
  obtain ⟨c,d,he,hc'⟩ := h
  refine ⟨c,d,he,?_⟩
  intro u
  rw [show G = H * MvPolynomial.X 1 by rfl,map_mul,hc' u,zero_mul]
end Iris71.Line
end
end

/- QuartzTinyObstruct -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
variable {u v c b : FieldL}
theorem obstruction52 (hi : Irreducible H)
    (hx : jetDegree H = 5) (hv : degreeOf 1 H = 2) (ha : degreeOf 2 H ≤ 11000)
    (hh : ∀ u, seedAt u (c*u+b) H = 0) : False := by
  obtain ⟨R,hR,hvR,haR,hG⟩ := Iris71.Line.certificate52 hi.ne_zero hx hv ha
  obtain ⟨D,hn,hd,he,hf⟩ := eliminated hi hv (by decide) ha hR hvR haR
  let ρ := seedAt (symbol 0) (c*symbol 0+b)
  exact seed_ne _ hn hd (he.trans_lt (by decide)) (hf ρ
    (hh (symbol 0)) (hG ρ (along hh)))
theorem no_line52 (hi : Irreducible H)
    (hx : jetDegree H = 5) (hv : degreeOf 1 H = 2) (ha : degreeOf 2 H ≤ 11000)
    {b : XField} (hb : b ≠ 0) (he : embed P = MvPolynomial.C b * pack H)
    (hj : J.Base) (hn : P ≠ 0) (hk : jdeg P + degreeOf 1 P ≤ n) :
    legal (J.map2.lift n P) := by
  intro Q hq hu hv'
  let U := J.rev.map2.lift (jdeg Q+degreeOf 1 Q) Q
  have hd := hj.lift_ne hn hk
  obtain ⟨W,hW⟩ := hq
  have hq' : Q*W ≠ 0 := hW ▸ hd
  have hm := hj.base_linear
  have hc : jdeg (Q*W)+degreeOf 1 (Q*W) ≤ n := by
    rw [← hW]
    exact (Nat.add_le_add (hm.jet _ _) (hm.slope _ _)).trans hk
  have h₁ : U ∣ J.F^n * (J.B^n*P) := by
    rw [← recover hj hk,hW]
    exact product hj.revBase (left_ne_zero_of_mul hq') (right_ne_zero_of_mul hq') hc
  have h₂ : degreeOf 1 U = 1 :=
    (exact_slope hj.revBase (left_ne_zero_of_mul hq') le_rfl).trans hv'
  obtain ⟨c,t,hct⟩ := line_root ((hj.revBase.base_linear.jet _ _).trans hu) h₂
  apply obstruction52 (c := c) (b := t) hi hx hv ha
  intro u
  apply raw_vanish hb he hj (n := n)
  have hm := map_dvd (panelAt u (c*u+t)) h₁
  rwa [hct u,zero_dvd_iff] at hm
end Line
theorem pair52_count (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P = 2) (hu : jdeg P ≤ 5) (hl : Line.legal P) :
    Γ.card ≤ 1800000*weight P+826400000000000 := by
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show 0 < degreeOf 1 P by omega)
  have hR := right_ne_zero_of_mul hn
  have hm := degree1 Q
  have hk := degree1 R
  rw [degreeOf_mul_eq hi.ne_zero hR] at hv
  rw [show jdeg (Q*R) = jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
  obtain ⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩ := split_solves hf
  rw [weight_mul hi.ne_zero hR,mul_add]
  by_cases hz : degreeOf 1 Q = 2
  · have hc : Δ.card ≤ 1800000 * weight Q := by
      by_cases h5 : jdeg Q = 5
      · exact pair52 (hg.mono hΔ).grid hi h5 hz (by unfold weight; omega) (by unfold weight; omega) h₁
      by_cases h : jdeg Q = 4
      · have h4 := pair42 (E:=weight Q) (hg.mono hΔ).grid hi h hz
          (by unfold weight; omega) (by unfold weight; omega) h₁
        omega
      exact strong (hg.mono hΔ) hi h₁ (by unfold Small;omega) (by decide) (by omega) (by omega)
    have hd := scalar (hg.mono hΩ) hR h₂ (by omega) (by omega) (show 14356 ≤ 1800000 by decide)
    omega
  have hl₁ : ¬(jdeg Q ≤ 1 ∧ degreeOf 1 Q = 1) := fun he => hl Q (dvd_mul_right ..) he.1 he.2
  have hl₂ : ¬(jdeg R ≤ 1 ∧ degreeOf 1 R = 1) := fun he => hl R (dvd_mul_left ..) he.1 he.2
  have hc := near_pair (hg.mono hΔ) hi.ne_zero h₁ (by omega) (by omega)
  have hd := near_pair (hg.mono hΩ) hR h₂ (by omega) (by omega)
  split at hc <;> split at hd <;> omega
end Tiny
end Pressure
end Quartz72
end

noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Sheet
variable {P Q : Panel} {H : Law} {J : Switch}
variable {r : I → K} {g F f : Decoders} {t Γ Δ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E z d y n b e : ℕ}
theorem convert52 (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hx : jetDegree H = 5) (hy : degreeOf 1 H = 2)
    (ha : degreeOf 2 H ≤ 11000) (hc : Counts g Γ H) :
    ∃ Q : Panel, Q ≠ 0 ∧ Solves (raw f) Γ Q ∧ degreeOf 1 Q = degreeOf 1 H ∧
      jdeg Q ≤ jetDegree H ∧ degreeOf 3 Q ≤ seedDegree H+10 ∧ Line.legal Q := by
  have hm : degreeOf 2 H < p := ha.trans_lt (by decide)
  obtain ⟨P,b,hb,h₀,h₁,h₂,h₃⟩ := clear_exists (pack H) (pack_degree2 H)
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hi.ne_zero) h₀.symm
  have hv := Line.lifted_slope hb h₀ hm hi.ne_zero h₂
  have hu := h₁.trans (pack_jdeg H)
  have hjet : jdeg P+degreeOf 1 P ≤ 10 := by omega
  have hr := ht.toBase.revBase
  let Q := J.rev.map2.lift 10 P
  have he : degreeOf 3 Q ≤ degreeOf 3 P+10 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hjet
  refine ⟨Q,hr.lift_ne hp hjet,?_,(exact_slope hr hp hjet).trans hv,
    (hr.base_linear.jet _ _).trans hu,
    he.trans (Nat.add_le_add_right (h₃.trans (pack_degree3 H)) _),
    Line.no_line52 hi hx hy ha hb h₀ hr hp hjet⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  apply (hr.fit_spec hh).zero hjet
  apply RatFunc.algebraMap_injective L
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem price52_all (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hx : jetDegree H = 5) (hy : degreeOf 1 H = 2)
    (ha : degreeOf 2 H ≤ 11000) (he : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 1800000*(2130706433*b+4011010)+826400000000000 := by
  obtain ⟨f,ho⟩ := output_exists h
  obtain ⟨Q,hq,hf,hv,hu,hd,hl⟩ := convert52 (bank_transfer h ho) hΓ hi hx hy ha hc
  have hg := (field_data ho h).mono hΓ
  have hw := pair52_count hg hq hf (hv.trans hy) (hu.trans hx.le) hl
  unfold seedDegree Soft.Twist.p at hd
  unfold weight at hw
  omega
end Tiny
end Pressure
end Quartz72
end
end
end

section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 44000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Uniform.Catalog.Unit
open Atlas71.Physical.Mixed.Numeric
open Iris71.Geo.Radial.Quintic (drift depthTail DriftSums)
namespace Grid
def plan0 : Page := ⟨88021,28892,430000,1,2,28153874,1165,48279,2712,36,3,2350,1850,17605⟩
private theorem pq0_0 : plan0.Stamped 0 17605 248172143624954395085759100 :=
  Page.Stamped.gather [
    [0x76db6d9028124924924924925041128228944a4522e93bb1,0xedb6d8921108121121124a08228228948328b2e6bba8,0x3b6d8841028205044224a08944a28a2c96e43b9f,0x76c4924924224940a24945128a4532e0bb93,0x104a04925025044a08a28a2ca4dcbb85,0x940924924a05125144a48b2d7bb74,0x841040a21125128a4532d13b5d,0x4140925028928a4532c87b3e],
    [0x76db6d8924921108208221124944308948948a4e63ba6,0x1db6d8124904924924a08228228945148b2e33b9c,0x3b6d884104104104492512894514922dfbb90,0xec4908221044925048244a48b2db7b81,0x108828141044928944b28b4d63b6e,0x12422110892512912ca6cf3b55,0x82812494112522924c5bb34,0x908205124a4524b87b05],
    [0xedb6d9040924924924924a08928a0c32594e27b99,0x1db6d8040924924925044944a28a2ca4debb8c,0x76d8a04924925028928945161a4da3b7c,0x1c4844844224a0894894924d47b68,0x24921121141128a2ca6ccfb4d,0x104924925045148b2c27b29,0x10492424114526b3faf4],
    [0xedb6d8208124924924928225128a2924ddbb88,0x3b6db108208208224944a2522ca4d8bb77,0xed8924924928208a2522924d2bb62,0x492492492512896524ca7b45,0x484484494186524befb1c,0x414092894524aebae2],
    [0x1db6d8124841041044228228964b4d77b72,0x76db02812502820c22522924d0bb5b,0x1db124924924a2894924c7bb3b,0x90814112514532bb3b0f,0x904a0512916a8facd,0x104a052288fa5a],
    [0x3b6db021105028141128a28b4cebb53,0xedb624908924a09148b2c4bb31,0xe0492494122596b73b00,0x128124948a4a1fab4,0x20928247bfa2a],
    [0x76db62102492492830924c1fb26,0x3b6c104104494916b27aef,0x24208225249a3a98,0x824a26b79ee],
    [0x1db6db6db6218b9040476ba11,0x76db6db034e00ede4b796f,0x76db017,0x1]] (by decide +kernel)
theorem audit0 : plan0.Stamped 0 plan0.stop 248172143624954395085759100 :=
  pq0_0

end Grid
theorem tail88021 : depthTail 88021 28892 = 443663901883923216 := by decide +kernel
private theorem prefix5_88021_17605 : DriftSums 88021 28892 2091702233 5 1 17605 1065539502522892753471140024 4558655868583201072703698690584 :=
  DriftSums.extend (DriftSums.zero 88021 28892 2091702233 5 1) 17605 1065539502522892753471140024 4558655868583201072703698690584 (by decide +kernel) (by decide +kernel)
theorem drift0 : drift 88021 28892 2091702233 430000 5 1 1 17605 = 453623330216260682919886511629416 := DriftSums.close prefix5_88021_17605 (by decide +kernel)
def b0 : Book := ⟨Grid.plan0,x88021_64474,4825,2091702233,1,900,1004,0,100,600,453623330216260682919886511629416,443663901883923216,248172143624954395085759100⟩
theorem c0 : b0.Checked := ⟨valid88021_64474,Grid.audit0.audit,drift0,tail88021,by decide +kernel⟩

theorem schedule : Row 1004 1165 0 100 600 1 900 1 2 := Row.single c0
end Iris71.Geo.Radial.Quintic.Uniform.Catalog.Unit

namespace Iris71.Geo.Radial.Quintic.Wide.Catalog.Unit
open Atlas71.Physical.Mixed.Numeric
open Iris71.Geo.Radial.Quintic (drift depthTail DriftSums)
namespace Grid
def plan0 : Page := ⟨88021,28892,550000,1,2,28153874,1165,46878,1,43,3,700,580,17605⟩
private theorem pq0_0 : plan0.Stamped 0 2100 114573197653755911061591600 :=
  Page.Stamped.gather [
    [0x24924924908924924240925041124944925128928a2522ecfbbc,0x4844208208208208208844924a08848208a24a25144a4ec3bb9,0x128124940924924940940a08924941128925144a2522eb3bb6,0x5121108844208844224924a05124a08a2494830914ea3bb2,0x105024a04925024a0504110902822822514122894e93baf,0x4921108844221108924928208a08928a0c244a4e7fbaa,0x828124a04924940940a21125044a24a2522514e6bba6,0x2890820820822104490c128860a25141228a2e53ba1,0x824924224924924928144928925144a44a4e3bb9b,0x28140940928128208224941144944a4514e1fb95,0xa2104414104110892494494122512c32dffb8e,0x2112422110884492504120894514516ddfb86,0x921124844844925041208944a4514db7b7e,0x2092502492494104494494512c96d97b76,0x422104104420892510c22522586d7fb71,0x94092422492502892514186194d63b6b,0x108140a0504104494114512916d47b64,0x24921108844924a08a24b0c34d27b5d,0x4928121124a0504504830ca2d03b56,0x108140928141124a2520ca4cdfb4d,0x21041028208924a2520ca4cb7b44,0x490884104422822514524c8bb3a,0x12422104422504514516c5bb2f,0x21108841109044a28b2c23b23,0x4841028208928948a2be7b16],
    [0x5121108221041108224224928144240a24a24a28944a4ec7bba,0x140940940924a04940a0820892504120514120906122eb7bb7,0x4924224844224224844940a08924a24a0912514514ea7bb3,0x941028128128128205044848141128241144a2584e97bb0,0x24908921121121124924a0512494494494824514e83bab,0x840a04a04940940a08224928224a2512522522e6fba7,0x24908844221108908928144925128308a2912e57ba2,0x925024924924940941108a08928a0c244b2e3fb9c,0x28208140a08141044924a08a08a2514516e27b96,0x921108844221124925044a0904894522e07b90,0x28044924844924941044a24a2514896de7b88,0x924924924928128224944a2514522dbfb80,0x28124924925025044941224a4522d93b76,0x5108205040a08924a0904830ca2d77b70,0x924924844924928225128948b0d5bb6a,0x108128125025044925144a2914d3fb63,0x4221041044224944944a2c32d1fb5c,0x924908921128144a0914516cffb54,0x125024924940a24a0c24522cd7b4c,0x21040928141044a2512c34cafb42,0x4841028141045044a4516c83b38,0x141040a08224944a2914c4fb2d,0x28208140a0894122594c17b20,0x5028124a0512514514bdbb13,0x124924924944948a4b97b03],
    [0xa05028140940940a05041108940a24928941844a28a2ebbbb8,0x2492492422490892492492820892822504512894514eabbb4,0x841040a05040a08144221128208928928944a28a4e9bbb0,0x24924924908924924925041125044a0904894514e87bac,0x905040a05040a08208844a08228228241848a2e73ba8,0x124924224844844924940a21828928944a44a4e5fba3,0x4a05024a04940940a08924a08a08a2514514e47b9e,0x108841044208208844940a24a24a2522522e2bb98,0x492112484492112502884820c228a2524e0fb91,0x140924924a0492504112504512896186defb8a,0x4a05024a04940a08924a25061228a2dc7b82,0x108140a04a0502890c144a2832524d9fb78,0x5040a05025041044a08a24b0c34d73b6e,0x924908844224925045125148a4d57b68,0x28124924a04944228241228a4d3bb62,0x4841028205108941129064b2d17b5a,0x908908844224a08944a2916cf7b52,0x124924924924944944a44b2ccfb4a,0x20928124925044944a2916ca7b40,0x825024940a08944a2914c77b36,0x105024a04a08928a2592c43b2b,0x28124a0492886114522c0bb1e,0x924924924a09128a6bcfb0f,0x10890884492520922b87b00]] (by decide +kernel)
private theorem pq0_1 : plan0.Stamped 2100 4200 84876143584118628004611600 :=
  Page.Stamped.gather [
    [0x28124921124924924925028224928228225128a2514eafbb5,0x841044141041041044844940a24941144945128a4e9fbb1,0x104924924924924940928221128224a24a2894832e8bbad,0x4221041041028221044924a08928228929128a2e77ba9,0x124924924921124928141109041208a0c24514e63ba4,0x4205040940a05041044925045044a2894522e4bb9f,0x121121108844224924928924a25128a2586e33b99,0x4a04924924924925044241061128a2912e13b93,0x105025025025028208941125144a28b0df3b8c,0x4208205028208224925128244a28b0dcfb84,0x10884104104104492512512894914da7b7a,0x504420504104422814504894524d7bb70,0x124221041108924a0904830ca2d4fb67,0x20924924225025124a28948a4d33b60,0x4205024a05041128241228a4d13b59,0x84420820822492824496194cefb51,0x124921121124928928a2914cc7b48,0x4924924924928928a28b2c9bb3e,0xa04924924941128948a4c6fb34,0x124924924a0512514896c3bb28,0x4924924924a24a44b2bffb1b,0x924221121828948a4bbfb0c,0x14420502822512914b77afc,0x4924924928944b2b27aea],
    [0x484422104110822110892494110c144944948244a4ea3bb2,0x140928124924a04928141108a05124a28228a2522e8fbae,0x484422110820884422492820894114120912912e7bbaa,0x124a04924924928125044225044944a2830c32e67ba5,0x21044208141041044224941048225061848a2e4fba0,0x92492112484492492504112824112906192e37b9b,0x20a04940924a04a08208a0824120912914e1bb94,0xa08208205040a21124941141209144b2dfbb8d,0x2112104420822422502892894512916ddbb85,0x924224221108924941141144a2914db3b7d,0x24844844221124928228228a28b0d83b73,0x121108221044860a0904514896d53b67,0x2492422422492504504830ca2d2bb5f,0x5024a04924a08225061148a4d0bb57,0x841028141041125128948a4ce7b4f,0x28908208844925128948a4cbfb46,0x4908908844928228948a4c93b3c,0x80892112492504894524c63b31,0x24224224924a24a4516c2fb25,0x4921108224944a28a4bf3b18,0x90820504112514522bafb09,0x24a04924a09048a4b67af8,0x4908221124a28a4b17ae6],
    [0x128140928125025028208845028925125141848a2e93baf,0x21124224221121121125028224941208a0c244a4e83bab,0x828128124a0494094104492510c14512522522e6bba6,0x24844221044208844924a08861061128a28a4e57ba1,0x928124924224940928224928928944a44a4e3fb9c,0x21028140a04a0814422502894494514514e23b96,0x844841044208844924a2184184514522e03b8f,0x2112490890892492504494494832516de3b87,0x924924924844a04a24928a24b0c32dbbb7f,0x24924924924924a08941144a4514d8fb75,0x924844921124941125125848a4d5fb6a,0x2892110884484814494514516d27b5d,0x940908924940a24a2514522d03b56,0x12814092814104512514524cdfb4d,0x2104102820822822514524cb7b44,0x422104104422504830c96c8bb3a,0x10884104422504512922c57b2f,0x24841041108a0906194c23b23,0x5108140a0892894524be7b15,0x128124940a24a4194ba3b06,0x2492112492830922b57af5,0x82812814494834b03ae1]] (by decide +kernel)
private theorem pq0_2 : plan0.Stamped 4200 7000 76613181180120095756364000 :=
  Page.Stamped.gather [
    [0x24924224908924224928141124a08a0904830914e87bac,0x84102812814094104112492822504824184896e73ba7,0x24908908908908924925044305141144a4194e5bba2,0x825024925024940a08224a0894494514514e43b9d,0x121041041041041044925044a0904894522e27b97,0x4924844844844924928224a0c22522524e0bb90,0x140924924908940941124a0c22522586debb89,0x5025024924940941124a09125148a2dc3b81,0x25024940925028224944a0c30c96d9bb77,0x824a04924940a08928944a2922d67b6c,0x24924924844a0510c22522524d33b60,0x92490890892504494512922cfbb54,0x12812492492822184512c96cd7b4b,0x28140940940a24a0c24516cafb42,0x905028141044a0c22c32c7fb38,0x10820502822120906194c4fb2d,0x21040940a08928948a4c17b20,0x94092502512512922bd7b12,0x104844924944948a4b93b02,0x28841041124a4194b47af1,0x82484494112914aefadd,0x140a04928928a4a8bac6],
    [0x5108208141028208221124a0892512514186124e77ba8,0x124924908924224924a05109028941224a44b0e5fba4,0x4205028125028141041128144a0904894522e47b9e,0x124221108221044844a05124a24a28a2524e2fb98,0x4924924908924925041125124a41848a4e13b92,0x140a04925024940a21128225128a28b0defb8b,0x4208140940a05044925124a4184912dcbb83,0x141041028141041128224a28948a4da3b79,0x5041028140a08224a08a2514522d73b6f,0x108128124a05041128928a2914d3fb63,0x924921124925044a0c24522cffb55,0x12492492422814492912914ccfb4a,0x4940924925041209064b2ca3b40,0x828124940a08941864a4c77b36,0x128125024a08928948a4c43b2a,0x2094092492884892c96c0bb1d,0xa01124924a0906194bcbb0f,0x12484104492514522b83aff,0x502812504184586b37aed,0x908841109048a2adbad9,0x2490890904522a73ac1],
    [0x124924924924924a04a0822504494184830914e67ba5,0x5041040a0814104112120504504512894894e4fba0,0x124921121121124924a0822822824496192e33b9a,0x4125024924925025044928241144a2912e17b94,0x108140a05028141121828241144a44b2df7b8c,0x4208840a08221121828925144a44b0dd3b85,0x144841108208908a05128244a28b0dabb7c,0x4221108208844925045125228a4d7fb71,0x14110504104112494494512c32d4bb66,0x4204a04928141125128948a4d0fb58,0x124921121124928928a2914cc7b48,0x4121124924928928a2594c9bb3e,0x924924924928928948a4c6bb33,0x140924844a0512514522c37b28,0x4924224924a24a2916bffb1a,0x921108224928948a2bbbb0c,0x21028141045128a6b77afb,0x4924908941144b2b23ae9,0xa0812502894514ac7ad4,0x2820814112914a5babb,0xa04940a25169dfa9e],
    [0x28844208208208844845028860a25128a28a2e53ba1,0x824924224924924925044928925144a44a4e3bb9b,0x28140940928128208224941144944a4514e1fb95,0x84110814104110892494494122512c32dffb8e,0x2422422110884492504120894514516ddfb86,0x924224844908925044308944a4514db7b7e,0x24924844908924a08228928a4194d8bb74,0x924224221124925045048948a4d57b68,0x4208208208224941144a2c32d1bb5b,0x104a0492492822494514522cd7b4c,0x492110884492512832524c93b3c,0x924224224924a2830c96c63b31,0x24908844924a0c22c32c2bb25,0x484420884494496130befb18,0x84102814112514516bafb08,0x2092492504184586b67af8,0x4841044224a28a4b13ae5,0x124924924a28a4ab3acf,0x2500892504522a43ab6,0x924221144a29bfa98]] (by decide +kernel)
private theorem pq0_3 : plan0.Stamped 7000 11200 59631567354921810201962400 :=
  Page.Stamped.gather [
    [0x925024924924928141108a08928a09144b2e3fb9c,0x28208140a08141044924a08a08a2514516e27b96,0x921108844221124925044a0904894522e07b90,0x24908924908924941044a24a2514896de7b88,0x925024908940928224944a2514522dbfb80,0x20924924a04928208944944a4522d93b76,0x924924924924a08861128a2914d63b6b,0x24844908908928144a2514524d2bb5e,0x908205040a21128228a2594ce7b4f,0x4924924224941141228a4c9bb3e,0x121041108224a24a4514c57b2f,0x21044141108a08a28b2c1fb22,0x4840a0504112894522be3b15,0x104925025044a2914b9fb05,0x2484484492830922b53af4,0xa04a04a0894522affae1,0x12420820894522a9baca,0x4908144308a4a2bab0,0x840925045149a3a91],
    [0x108841041108208844928224a24a2522522e2bb98,0x492112484492112502884820c228a2524e0fb91,0x14092494092492504112504512896186defb8a,0x5028125024a05028924a25061228a2dc7b82,0x140a05024a05041124a0904894524d9fb78,0x5040940928128224928a0914514d6fb6e,0x2092502492494112512896194d37b61,0x921121121124944944a44b2cf7b53,0x21025024a05044a24a4522cabb42,0x144205041044a0c22914c53b2e,0x28204a04a08928948a2c13b20,0x824a0492822512916bd7b11,0x12492112494494896b93b02,0x24208208224a2914b43af0,0x92492492512914aebadc,0x140925025128a4a87ac5,0x502492504522a0faaa,0x12110892522983a8a,0x20908925148dba63],
    [0x4a04924924924925044241061128a2912e13b93,0x105028125025028221141125144a28b0df3b8c,0x4208205040a08224928228244a28b0dcfb84,0x12104104104104492822512896194da7b7a,0x4208208205108860a0904894524d7bb70,0x108204a05028224928944a2922d43b64,0x4940924924940a2504832524d07b56,0x24221041108925128948a4cbfb46,0x924921124928861148a4c67b32,0x25024924940a2824522c07b1d,0x924908924a0904914bc7b0e,0x12110820892514516b83afe,0x502492814494524b33aec,0x844208224a0ca2ad7ad8,0x24844224a0c32a6fac0,0x4908221141929f3aa4,0x104940944a4963a82,0x5025028948b3a5a],
    [0xa21028205040a21124941141209144b2dfbb8d,0x2422110820884422502894114512916ddbb85,0x924844221108924944241144a2914db3b7d,0x2490890884422492884824122914d83b72,0x124221041108924a0904520ca2d4fb67,0x5041028140a21128928a28a4d17b5a,0x124924924924a08944a44b2ccfb4a,0x840a04a05044944a44b2c7bb37,0x21040941041141228a4c17b20,0xa2420884492894524bbbb0b,0x28204a05045128a4b73afb,0x4921124925144a6b23ae8,0xa05024941144b2ac3ad3,0x20a05028244a4a57aba,0x824928148329d7a9d,0x12420822514943a7b,0x4841044a2887a50,0x124224947a3a1b],
    [0x24224908908924925044944a0c94516de3b87,0xa0484492492182504494122512c94dbbb7f,0x28124844924925041141144a4514d8fb75,0x924921124845025125128948b0d5bb6a,0x2892104420892494494512922d23b5d,0x108140928141124a25148a4cdfb4d,0x5124221044925125148a4c8fb3b,0x24924224924a2512922c2fb26,0x84422104492894524bbbb0b,0x2812492494122524b63af7,0x4221028844a28a4b0fae4,0x124921125048a4aaface,0x28044924a0c32a3fab5,0x844221128a29bba97,0x209249289691fa72,0x9242250685fa46,0x24908a276ba0e],
    [0x4128124924a04a05124a24a25148a2dc3b81,0x28125024928128224944a0c30c96d9bb77,0x928124924a04a21141144a2c32d67b6c,0x25008924924928224a2894592d2fb60,0x921044208224928928a2914cefb51,0x4940924924a08944a2914ca3b40,0x140940940a08928a28a4c47b2b,0x824940925124a4514bd7b12,0x2492110892824516b53af3,0xa0492504114522afbae0,0x14104104120916a9bac9,0x5105041128a4a27aaf,0xa04925044a499fa90,0x21028209068fba6a,0xa049251282fa3c,0x2492494733a01]] (by decide +kernel)
private theorem pq0_4 : plan0.Stamped 11200 17605 23397691723054599582265200 :=
  Page.Stamped.gather [
    [0x108205028141044228224a28948a4da3b79,0x4205040940a08844a08a2514522d73b6f,0x140a0492812504424112906194d3fb63,0x924924908928144a24b0922cffb55,0x21040a05041124a25148a2cb3b44,0x90884422112504514522c5bb30,0x5121108224941848a4bf3b18,0x28128125044a28a4b6fafa,0x924908925128b0ae7adc,0x104924928228a4a83ac4,0x4124924a2514a0baa9,0x1242082289497fa89,0x4921125148d3a61,0xa08128927ffa31,0x24924946f79f3,0x140945979a1],
    [0x484420822104492510c228948a4d7fb71,0x10820820814422494494512c96d4bb65,0x5028125024a08228228948a4d0fb58,0x12484484422494114186194cc7b48,0xa04924925028928a28a4c73b35,0x2502492502822514524c0bb1d,0x12484484494120ca2b8bb01,0x924924928244b2aefadd,0x24841108a24b2a6babf,0x5108208928a29efaa3,0x1281249290695fa81,0x5024928948aba58,0x121028947cfa25,0x4921206b39e4,0x1048453f98d],
    [0x924908844224925045125148a4d57b68,0x4841041041044941208a44b2d1bb5b,0x140924924a05044a24a4522cd7b4c,0x422102820822504514516c87b39,0x28844208224944a2914c23b23,0x90502814104824514babb08,0x4908844225128a4b17ae6,0x28204a05128a4a57aba,0x924925045149d3a9c,0x121040a251493ba79,0x420814496883a4e,0x1242089479ba19,0x41089266f9d4,0x21024df977,0x822a38f1],
    [0x24921121124240a0904514896d2bb5e,0x84102820504424106122594ce7b4f,0x4924908924928928948b0c97b3e,0x12502492492822894524c3bb28,0x821124845044a2594bc7b0e,0x4204a05044a2524b3baee,0x14092492824186a87ac5,0x908841125229b7a96,0x2492492522917a71,0x92110906857a44,0x2490894763a0c,0x844226279c3,0x202247b95f,0x1220b8cd],
    [0x924844844224a08944a4514cf7b53,0x20a0494092822494512922cabb42,0x121041028224944a4196c53b2d,0x504102814112894524be3b14,0x2804492492894522b5baf6,0x12492112512586ab3acf,0x824909044a49cfa9b,0x28204a08a28f3a69,0xa0112512827a3a,0x20224307279ff,0x908145db9b1,0x49240f946,0x101638a6],
    [0x2110820822112824122524cbfb46,0x92490892492512832524c67b32,0x4924844924a24a2916bffb1a,0x108840a08848244b2b7bafd,0x921108224a2524adbad8,0x492492494514a07aa8,0x20924925228dfa64,0x825025127f7a2f,0x24908946eb9f0,0x1049258799e,0x50239792a,0x20ab87a,0x1],
    [0x82814092822120912914c7bb37,0x21028140a08928948a4c17b20,0x124924928144a28a4b9bb04,0x840940a08a0c96b03ae1,0x2490892184514a3bab4,0x25024a08a492ba75,0x141028247c7a23,0x4844246ab9e1,0x1248452f989,0x8231790c,0x849,0x1],
    [0x2492112112504824516c2fb25,0x90884104492522522bb7b0b,0x502112494114514b27aea,0x24844208a24b2a6babf,0x1410250451496fa85,0x84094114803a31,0x4841126639d1,0x20924cf973,0x9228b8eb,0x811,0x1,0x1],
    [0x4908844944b2a33ab2,0x108140a091496ba84,0x808924a4863a47,0x20908946f39f2,0x20924cb972,0x2123897,0x1],
    [0x1]] (by decide +kernel)
theorem audit0 : plan0.Stamped 0 plan0.stop 359091781495971044606794800 :=
  (Page.Stamped.append (Page.Stamped.append pq0_0 pq0_1) (Page.Stamped.append pq0_2 (Page.Stamped.append pq0_3 pq0_4)))

end Grid
theorem tail88021 : depthTail 88021 28892 = 443663901883923216 := by decide +kernel
private theorem prefix5_88021_17605 : DriftSums 88021 28892 2091702233 5 1 17605 1065539502522892753471140024 4558655868583201072703698690584 :=
  DriftSums.extend (DriftSums.zero 88021 28892 2091702233 5 1) 17605 1065539502522892753471140024 4558655868583201072703698690584 (by decide +kernel) (by decide +kernel)
theorem drift0 : drift 88021 28892 2091702233 550000 5 1 1 17605 = 581488070519007813336423314509416 := DriftSums.close prefix5_88021_17605 (by decide +kernel)
def b0 : Book := ⟨Grid.plan0,x88021_64474,4825,2091702233,1,900,1031,714,0,600,581488070519007813336423314509416,443663901883923216,359091781495971044606794800,3093,11722848606248720100931916618862⟩
theorem c0 : b0.Checked := ⟨valid88021_64474,Grid.audit0.audit,drift0,tail88021,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem schedule : Row 1031 1165 714 0 600 1 900 1 2 := Row.single c0
end Iris71.Geo.Radial.Quintic.Wide.Catalog.Unit

noncomputable section
namespace Iris71.Geo.Radial.Quintic.Uniform.Catalog.Unit
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m l t j k : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}


theorem price
    (hl : 1031 ≤ h) (hu : h ≤ 1165) (hm' : m ≤ h) (hm : m ≤ 713)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 900) (hb : 0 < planeB F) (hb' : planeB F ≤ 2) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178315 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < 600*100000000000000 := by
  obtain ⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩ := schedule _ _ ha ha' hb hb'
  have win : b.Window (planeA F) (planeB F) h m := ⟨by omega,by omega,by omega,by omega,hm',ht⟩
  have hi : h ≤ b.p.top := win.high
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩ := hc.ready
  have hh : HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h) := by
    unfold Book.tangent Book.breadth
    apply lif <;> omega
  rw [← h₄]
  apply Book.label_bound hc win hx hy ha (by omega) (by omega) on₀ hp hμ hr hs ch agree he hh law graph light
  apply hw.trans
  have hprice := quoteMono71 hi
  unfold rate
  gcongr

end Iris71.Geo.Radial.Quintic.Uniform.Catalog.Unit
end

noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog.Unit
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m l t j k : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}


theorem price (hor : Orthogonal F H)
    (hl : 1031 ≤ h) (hu : h ≤ 1165) (hm' : m ≤ h) (hm : 714 ≤ m)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 900) (hb : 0 < planeB F) (hb' : planeB F ≤ 2) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178315 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < 600*100000000000000 := by
  obtain ⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩ := schedule _ _ ha ha' hb hb'
  have win : b.Window (planeA F) (planeB F) h m := ⟨by omega,by omega,by omega,by omega,hm',ht⟩
  have hi : h ≤ b.p.top := win.high
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩ := hc.ready
  have hh : HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h) := by
    unfold Book.tangent Book.breadth
    apply lif <;> omega
  rw [← h₄]
  apply Book.label_bound hor hc win hx hy ha (by omega) (by omega) on₀ hp hμ hr hs ch agree he hh law graph light
  apply hw.trans
  have hprice := quoteMono71 hi
  unfold rate
  gcongr

end Iris71.Geo.Radial.Quintic.Wide.Catalog.Unit
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable {K I J R E τ : Type} [Field K] [Infinite K] [Field E] [Fintype I] [Fintype J] [Fintype R]
variable {F : Global K} {h x : ℕ}

namespace Q5

theorem graph_renew_unit1004 (z : Sites K I J R h)
    (hl : 1004 ≤ h) (hu : h ≤ 1165) (hF : Prime F)
    (hz : degreeOf 2 F=1) (hq : F.support.sup jet=5)
    (ha : degreeOf 3 F ≤ 11000) (hb : degreeOf 4 F ≤ 2)
    (hx : 5*(131071+h)-1+x ≤ altitude (131071+h) F)
    (hs : ∀ r : I → ℕ, z.atOrder F 6 r → 50*(∑ i, r i)+71*z.faults F ≤ 50*(2*262144+3*(131071+h)+1018)+71*x)
    (φ : Polynomial K →+* E) (hφ : Function.Injective φ)
    (Δ : Finset τ) (g : τ → Polynomial K) (s : τ → K)
    (hg : ∀ t ∈ Δ, (g t).natDegree ≤ (131071+h))
    (hon : ∀ t ∈ Δ, sample (g t) (s t) (s t ^ 2130706433) F = 0)
    (hits : ∀ t ∈ Δ, z.marked 178315 (s t) (s t ^ 2130706433) (g t))
    {w : ℚ} (hquote : Quote Δ (fun t => ![φ (Polynomial.C (s t)),φ (g t)]) w)
    (hw : 0 ≤ w) (hmax : w * 256 ≤ 1/50) :
    Δ.card + 2130706433*2900*degreeOf 4 F < 600*100000000000000 := by
  have hh := floorrenew (by omega) hu
  have u := Window.of_prime (q:=4) (A:=1065353216) (B:=12123)
    (k:=(131071+h)) (U:=(16226664+244*h)) (m:=33) hF hz hq (by omega) (by omega) (by omega)
  have hcost := costrenew_80 z u (by omega) hu ha (hb.trans (by decide)) hx (hs _ (z.hasOrder u))
  obtain ⟨hwide,hfee⟩ := bill1 ha hb
  have hh' : (16226664+244*h)/(131071+h)+33*4=256 := by omega
  have hc := z.price_graph (q:=4) u hF hz hq hcost (by omega) (by decide)
    (by decide) (by decide) hwide φ hφ Δ g s hg hon hits (by omega)
    hquote hw (by rw [hh'];norm_num;exact hmax)
  rw [hh'] at hc
  omega

end Q5
end Koala29.Contact
end

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open Iris71.Geo.Radial.Interp Koala29.Contact
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h : ℕ} {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem unit_price1004 (hor : ¬ Orthogonal F H) (cutoff : 1024 ≤ h) (hu : h ≤ 1165)
    (hx : planeX F = 5) (hy : planeY F = 1)
    (ha' : planeA F ≤ 11000) (hb' : planeB F ≤ 2) (on₀ : On g s P Γ)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s)
    (agree : ∀ z ∈ U₀, 178315 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P) :
    Γ.card < 600*100000000000000 := by
  obtain ⟨c,hc,hprop⟩ := graph.lift.proportional graph.proportional
  obtain ⟨f₀,hprime,⟨w,hw,htr⟩,hz,h₃,h₄,hq,hon⟩ :=
    Interp.descend (H:=H) law hy on₀ hc hprop
  have hsmall := factors_of_narrow hor law graph hx hy includePoly_injective hprime hz hw htr
  rw [hx] at hq
  let m := B₀.natDegree - a
  have hl : 1004 ≤ m := by unfold m; omega
  have hu' : m ≤ 1165 := by unfold m; omega
  have heq : a + m = B₀.natDegree := by unfold m; omega
  have hm : m < K1.p := hu'.trans_lt (show 1165 < K1.p by decide)
  obtain ⟨D,hn,hg,hh⟩ := sites_available (h:=m) ch agree hm (by omega) heq.ge
  let z := poleSites D hm hn r
  let k := 131071 + m
  have hf := altitude_floor hz hq k (by unfold k; omega)
  let x := altitude k f₀ - (5*k-1)
  have hX : altitude (131071+m) f₀ = 5*(131071+m)-1+x := (Nat.add_sub_of_le hf).symm
  letI : NeZero (2:K1_14.L) := ⟨by
    intro h2
    have h2' := (CharP.cast_eq_zero_iff K1_14.L K1.p 2).mp (by simpa using h2)
    exact (show ¬ K1.p ∣ 2 by decide) h2'⟩
  have order := z.quintic hl hu' hprime hz hq hX hsmall
  have bound := Q5.graph_renew_unit1004 z (by omega) hu' hprime hz hq (h₃.trans_le ha') (h₄.trans_le hb')
    hX.ge order includePoly includePoly_injective Γ (fun t => K1_14.liftPoly (g t))
    (centered s) (fun t ht => hg t (hs ht)) hon (fun t ht => hh t (hs ht))
    (quote_from_chord ch agree heq hl hu' hs) (weight_nn72 m) (cap_weight hu')
  exact lt_of_le_of_lt (Nat.le_add_right _ _) bound

end Iris71.Geo.Radial.Quintic.Wide.Catalog
end
end

noncomputable section
namespace Iris71.Geo.Radial.Quintic.Unit
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m l t j k : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}


theorem price
    (hl : 1031 ≤ h) (hu : h ≤ 1165) (hm' : m ≤ h)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 900) (hb : 0 < planeB F) (hb' : planeB F ≤ 2) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178315 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < 600*100000000000000 := by
  by_cases small : m ≤ 713
  · exact Uniform.Catalog.Unit.price hl hu hm' small hx hy ha ha' hb hb' on₀ hp hμ hr hs ch agree he lif law graph light hw
  by_cases hor : Wide.Orthogonal F H
  · exact Wide.Catalog.Unit.price hor hl hu hm' (by omega) hx hy ha ha' hb hb' on₀ hp hμ hr hs ch agree he lif law graph light hw
  exact Wide.Catalog.unit_price1004 hor (by omega) hu hx hy (by omega) hb' on₀ hs ch agree he law graph light
end Iris71.Geo.Radial.Quintic.Unit
end
end

section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (Family)
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}

theorem PlaneLaw.peak_z (p : PlaneLaw P F d)
    (ok : 2 ≤ planeY F ∨ 1 ≤ planeY F ∧ 4 ≤ planeX F ∨ 11 ≤ planeX F) :
    34265/10000 ≤ intrinsic F := by
  rw [p.intrinsic_eq,Dual.V]
  have ax : (0:ℚ) ≤ planeX F := by positivity
  have ay : (0:ℚ) ≤ planeY F := by positivity
  rcases ok with hy | ⟨hy,hx⟩ | hx
  · have y : (2:ℚ) ≤ planeY F := by exact_mod_cast hy
    linarith only [ax,y]
  · have y : (1:ℚ) ≤ planeY F := by exact_mod_cast hy
    have x : (4:ℚ) ≤ planeX F := by exact_mod_cast hx
    linarith only [x,y]
  have x : (11:ℚ) ≤ planeX F := by exact_mod_cast hx
  linarith only [x,ay]

theorem PlaneLaw.peak_pair (p : PlaneLaw P F d) (x : planeX F = 4) (y : planeY F = 2) :
    52579/10000 ≤ intrinsic F := by
  rw [p.intrinsic_eq,Dual.V,x,y]
  norm_num

theorem PlaneLaw.peak_back (p : PlaneLaw P F d) (ha : 500 ≤ planeA F) :
    halfTop ≤ secondProjection.rate F := by
  rw [Projection.rate,seed_wt]
  change halfTop ≤ 3/4 * intrinsic F + (planeA F:ℚ)*88024 / (4*((3119999:ℕ)+1:ℚ))
  have a : (500:ℚ) ≤ planeA F := by exact_mod_cast ha
  unfold halfTop
  linarith only [a,intrinsic_nn F]

theorem PlaneLaw.peak_front (p : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (ok : 1 ≤ planeX F ∧ 18 ≤ planeB F ∨ 2 ≤ planeX F ∧ 14 ≤ planeB F ∨
      3 ≤ planeX F ∧ 10 ≤ planeB F ∨ 4 ≤ planeX F ∧ 6 ≤ planeB F) :
    halfTop ≤ firstProjection.rate F := by
  rw [first_new,p.intrinsic_eq,Dual.V,halfTop]
  have y : (1:ℚ) ≤ planeY F := by exact_mod_cast hy
  rcases ok with ⟨hx,hb⟩ | ⟨hx,hb⟩ | ⟨hx,hb⟩ | ⟨hx,hb⟩
  · have x : (1:ℚ) ≤ planeX F := by exact_mod_cast hx
    have b : (18:ℚ) ≤ planeB F := by exact_mod_cast hb
    linarith only [x,y,b]
  · have x : (2:ℚ) ≤ planeX F := by exact_mod_cast hx
    have b : (14:ℚ) ≤ planeB F := by exact_mod_cast hb
    linarith only [x,y,b]
  · have x : (3:ℚ) ≤ planeX F := by exact_mod_cast hx
    have b : (10:ℚ) ≤ planeB F := by exact_mod_cast hb
    linarith only [x,y,b]
  · have x : (4:ℚ) ≤ planeX F := by exact_mod_cast hx
    have b : (6:ℚ) ≤ planeB F := by exact_mod_cast hb
    linarith only [x,y,b]

end Iris71.Geo

namespace Iris71.Certificate.Corridor.Auction.Port.Peak
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {N : ℚ}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h m : ℕ} {H : Raw}

theorem coverage {x y a b : ℕ} (ok : Radial.Site x y a b) :
    ∃ i < desk0.book.size, (offer i).covers x y a b := by
  have h := voted0
  simp only [Panel.ok,Bool.and_eq_true] at h
  obtain ⟨i,hi,hc⟩ := Book.cover h.1.1 ok
  exact ⟨i,hi,hc⟩

def Located (g : Decoders) (w : K) (t : Finset K) (h : ℕ) : Prop :=
  @Sea.Site Range0.mode g w t (h-68) ∨
  @Sea.Site Range1.mode g w t (h-32) ∨
  @Sea.Site Range2.mode g w t (h-7) ∨
  @Sea.Site Range3.mode g w t (h-0)

theorem site (pk : Packet72 g w t h) (lo : 1031 ≤ h) (hi : h ≤ 1165)
    (hs : 719 ≤ m) (hm : m ≤ h)
    (lf : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) :
    Located g w t h := by
  by_cases u0 : m ≤ 820
  · refine Or.inl ?_
    change Packet72 g w t (h-68+68) ∧ 1004 ≤ h-68+68 ∧ h-68+68 ≤ 5505 ∧
      956 ≤ h-68 ∧ 2*(h-68+68) ≤ 3*(h-68) ∧
      Atlas71.Lift.HasMixedLift g w t (h-68+68) (45977+(h-68)) (3*(h-68))
    rw [show h-68+68=h by omega]
    exact ⟨pk,by omega,by omega,by omega,by omega,lf _ _ (by omega) (by omega) (by omega)⟩
  by_cases u1 : m ≤ 928
  · refine Or.inr (Or.inl ?_)
    change Packet72 g w t (h-32+32) ∧ 1004 ≤ h-32+32 ∧ h-32+32 ≤ 5505 ∧
      992 ≤ h-32 ∧ 2*(h-32+32) ≤ 3*(h-32) ∧
      Atlas71.Lift.HasMixedLift g w t (h-32+32) (45665+(h-32)) (3*(h-32))
    rw [show h-32+32=h by omega]
    exact ⟨pk,by omega,by omega,by omega,by omega,lf _ _ (by omega) (by omega) (by omega)⟩
  by_cases u2 : m ≤ 1003
  · refine Or.inr (Or.inr (Or.inl ?_))
    change Packet72 g w t (h-7+7) ∧ 1004 ≤ h-7+7 ∧ h-7+7 ≤ 5505 ∧
      1017 ≤ h-7 ∧ 2*(h-7+7) ≤ 3*(h-7) ∧
      Atlas71.Lift.HasMixedLift g w t (h-7+7) (45424+(h-7)) (3*(h-7))
    rw [show h-7+7=h by omega]
    exact ⟨pk,by omega,by omega,by omega,by omega,lf _ _ (by omega) (by omega) (by omega)⟩
  refine Or.inr (Or.inr (Or.inr (?_ )))
  change Packet72 g w t (h-0+0) ∧ 1004 ≤ h-0+0 ∧ h-0+0 ≤ 5505 ∧
    1031 ≤ h-0 ∧ 2*(h-0+0) ≤ 3*(h-0) ∧
    Atlas71.Lift.HasMixedLift g w t (h-0+0) (45267+(h-0)) (3*(h-0))
  rw [show h-0+0=h by omega]
  exact ⟨pk,by omega,by omega,by omega,by omega,lf _ _ (by omega) (by omega) (by omega)⟩


theorem cornerPrice (st : Located g w t h) (hi : h ≤ 1165)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (hx : planeX F = 6) (hy : planeY F = 6) (hb : planeB F ≤ 60) :
    N ≤ val (cornerRate (planeB F)) := by
  obtain ⟨j,hj,ha,ha'⟩ := corner_slot ha0 ha1 (planeB F)
  have nx : ¬ 0 < tinyFee (planeX F) (planeY F) := by rw [hx,hy]; decide
  rcases st with st|st|st|st
  · letI : Sea.Mode := Range0.mode
    have pay := Range0.cornerPaid hb0 hb hj
    have use (c : (cornerOffer (planeB F) j).validSea Range0.mode.start 1097) :
        N ≤ val (cornerRate (planeB F)) :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (le_refl _) (le_refl _) hn hu hc
        (fun a _ _ => False.elim (by omega)) (fun _ b => False.elim (nx b))
    simp only [Range0.cornerTest] at pay
    split at pay
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
  · letI : Sea.Mode := Range1.mode
    have pay := Range1.cornerPaid hb0 hb hj
    have use (c : (cornerOffer (planeB F) j).validSea Range1.mode.start 1133) :
        N ≤ val (cornerRate (planeB F)) :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (le_refl _) (le_refl _) hn hu hc
        (fun a _ _ => False.elim (by omega)) (fun _ b => False.elim (nx b))
    simp only [Range1.cornerTest] at pay
    split at pay
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
  · letI : Sea.Mode := Range2.mode
    have pay := Range2.cornerPaid hb0 hb hj
    have use (c : (cornerOffer (planeB F) j).validSea Range2.mode.start 1158) :
        N ≤ val (cornerRate (planeB F)) :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (le_refl _) (le_refl _) hn hu hc
        (fun a _ _ => False.elim (by omega)) (fun _ b => False.elim (nx b))
    simp only [Range2.cornerTest] at pay
    split at pay
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
  · letI : Sea.Mode := Range3.mode
    have pay := Range3.cornerPaid hb0 hb hj
    have use (c : (cornerOffer (planeB F) j).validSea Range3.mode.start 1165) :
        N ≤ val (cornerRate (planeB F)) :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (le_refl _) (le_refl _) hn hu hc
        (fun a _ _ => False.elim (by omega)) (fun _ b => False.elim (nx b))
    simp only [Range3.cornerTest] at pay
    split at pay
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price pay)

namespace Range0
theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : @Sea.Site mode g w t (h-68)) (hi : h ≤ 1165)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (offer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (offer j).rate := by
  letI : Sea.Mode := mode
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have byRow : N ≤ val (offer j).rate := by
    have ok := allN_eq.mp paid j hj
    rw [inspect,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw [splitCheck] at ok
      have complete := (Bool.and_eq_true_iff.mp ok).2
      let k := planeB F - (offer j).bl
      have hk : k < (offer j).bh+1-(offer j).bl := by unfold k; omega
      have eq : (offer j).bl + k = planeB F := Nat.add_sub_of_le hb
      have payment := allN_eq.mp complete k hk
      have use (c : (sliceOffer j k).validSea mode.start 1097) : N ≤ val (offer j).rate :=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _ => q₄ x y) q₃
      simp only [segmentCheck] at payment
      split at payment
      · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
          (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
      exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    simp only [Sea.verify,Bool.or_eq_true] at ok
    have use (c : (offer j).validSea mode.start 1097) : N ≤ val (offer j).rate :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _ => q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain ⟨px,py,pr⟩ := of_decide_eq_true hq
      exact Sea.easy_scale hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.easy_valid ok)
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
      have c := p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw [show Quintic.Catalog.tightBand h m = true by
        unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤
          Quintic.Catalog.charge true (offer j).ah (offer j).bh := by
        unfold Quintic.Catalog.charge
        split_ifs <;> omega
      have hr := (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.easy_scale hc
      exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact byRow
end Range0

namespace Range1
theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : @Sea.Site mode g w t (h-32)) (hi : h ≤ 1165)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (offer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (offer j).rate := by
  letI : Sea.Mode := mode
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have byRow : N ≤ val (offer j).rate := by
    have ok := allN_eq.mp paid j hj
    rw [inspect,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw [splitCheck] at ok
      have complete := (Bool.and_eq_true_iff.mp ok).2
      let k := planeB F - (offer j).bl
      have hk : k < (offer j).bh+1-(offer j).bl := by unfold k; omega
      have eq : (offer j).bl + k = planeB F := Nat.add_sub_of_le hb
      have payment := allN_eq.mp complete k hk
      have use (c : (sliceOffer j k).validSea mode.start 1133) : N ≤ val (offer j).rate :=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _ => q₄ x y) q₃
      simp only [segmentCheck] at payment
      split at payment
      · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
          (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
      exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    simp only [Sea.verify,Bool.or_eq_true] at ok
    have use (c : (offer j).validSea mode.start 1133) : N ≤ val (offer j).rate :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _ => q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain ⟨px,py,pr⟩ := of_decide_eq_true hq
      exact Sea.easy_scale hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.easy_valid ok)
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
      have c := p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw [show Quintic.Catalog.tightBand h m = true by
        unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤
          Quintic.Catalog.charge true (offer j).ah (offer j).bh := by
        unfold Quintic.Catalog.charge
        split_ifs <;> omega
      have hr := (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.easy_scale hc
      exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact byRow
end Range1

namespace Range2
theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : @Sea.Site mode g w t (h-7)) (hi : h ≤ 1165)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (offer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (offer j).rate := by
  letI : Sea.Mode := mode
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have byRow : N ≤ val (offer j).rate := by
    have ok := allN_eq.mp paid j hj
    rw [inspect,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw [splitCheck] at ok
      have complete := (Bool.and_eq_true_iff.mp ok).2
      let k := planeB F - (offer j).bl
      have hk : k < (offer j).bh+1-(offer j).bl := by unfold k; omega
      have eq : (offer j).bl + k = planeB F := Nat.add_sub_of_le hb
      have payment := allN_eq.mp complete k hk
      have use (c : (sliceOffer j k).validSea mode.start 1158) : N ≤ val (offer j).rate :=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _ => q₄ x y) q₃
      simp only [segmentCheck] at payment
      split at payment
      · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
          (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
      exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    simp only [Sea.verify,Bool.or_eq_true] at ok
    have use (c : (offer j).validSea mode.start 1158) : N ≤ val (offer j).rate :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _ => q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain ⟨px,py,pr⟩ := of_decide_eq_true hq
      exact Sea.easy_scale hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.easy_valid ok)
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
      have c := p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw [show Quintic.Catalog.tightBand h m = true by
        unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤
          Quintic.Catalog.charge true (offer j).ah (offer j).bh := by
        unfold Quintic.Catalog.charge
        split_ifs <;> omega
      have hr := (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.easy_scale hc
      exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact byRow
end Range2

namespace Range3
theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : @Sea.Site mode g w t (h-0)) (hi : h ≤ 1165)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (offer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (offer j).rate := by
  letI : Sea.Mode := mode
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have byRow : N ≤ val (offer j).rate := by
    have ok := allN_eq.mp paid j hj
    rw [inspect,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw [splitCheck] at ok
      have complete := (Bool.and_eq_true_iff.mp ok).2
      let k := planeB F - (offer j).bl
      have hk : k < (offer j).bh+1-(offer j).bl := by unfold k; omega
      have eq : (offer j).bl + k = planeB F := Nat.add_sub_of_le hb
      have payment := allN_eq.mp complete k hk
      have use (c : (sliceOffer j k).validSea mode.start 1165) : N ≤ val (offer j).rate :=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _ => q₄ x y) q₃
      simp only [segmentCheck] at payment
      split at payment
      · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
          (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
      exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    simp only [Sea.verify,Bool.or_eq_true] at ok
    have use (c : (offer j).validSea mode.start 1165) : N ≤ val (offer j).rate :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _ => q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain ⟨px,py,pr⟩ := of_decide_eq_true hq
      exact Sea.easy_scale hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.easy_valid ok)
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
      have c := p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw [show Quintic.Catalog.tightBand h m = true by
        unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤
          Quintic.Catalog.charge true (offer j).ah (offer j).bh := by
        unfold Quintic.Catalog.charge
        split_ifs <;> omega
      have hr := (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.easy_scale hc
      exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact byRow
end Range3

theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : Located g w t h) (hi : h ≤ 1165)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (offer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (offer j).rate := by
  rcases st with s0 | s1 | s2 | s3
  · exact Range0.price hj s0 hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
  · exact Range1.price hj s1 hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
  · exact Range2.price hj s2 hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
  · exact Range3.price hj s3 hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃

end Iris71.Certificate.Corridor.Auction.Port.Peak
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Peak
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {N : ℚ}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h m : ℕ} {H : Raw}


theorem round_bound (m : ℕ) : m ≤ (m+9999999)/10000000 * 10000000 := by
  have a := Nat.div_add_mod (m+9999999) 10000000
  have b := Nat.mod_lt (m+9999999) (by decide : 0 < 10000000)
  rw [Nat.mul_comm]
  omega

theorem cash {n k : ℕ} (h : N*Census.scale ≤ k) (hu : k ≤ n*10000000) :
    N ≤ Dual.val n := by
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hu
  norm_num [Census.scale,Dual.val,Dual.unit,rat] at h ht ⊢
  linarith only [h,ht]

theorem cap_price {r : Ticket} (hi : h ≤ 1165) (hs : 0 ≤ m)
    (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : r.covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hc : N*Census.scale ≤ Γ.card)
    (q₅₁ : planeX F = 5 → planeY F = 1 → planeA F ≤ 900 → planeB F ≤ 2 →
       Γ.card ≤ 60000000000000000)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₄₂ : planeX F = 4 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 100000*(2130706433*b+4011010)+826400000000000)
    (q₅₂ : planeX F = 5 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 1800000*(2130706433*b+4011010)+826400000000000)
    (base : N ≤ Dual.val r.rate) : N ≤ Dual.val (discount r) := by
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have cheap (n : ℕ) (q : Γ.card ≤ n*10000000) : N ≤ Dual.val (min r.rate n) := by
    rcases le_total r.rate n with l|l
    · rwa [min_eq_left l]
    rw [min_eq_right l]
    exact cash hc q
  unfold discount
  split
  · rename_i u
    obtain ⟨px,py,pa,pb⟩ := u
    exact cheap 6000000000 (q₅₁ (hx.trans px) (hy.trans py) (ha'.trans pa) (hb'.trans pb))
  split
  · rename_i h
    refine cheap _ ?_
    have cost := q₄ (hx.trans h.1) (hy.trans h.2)
    exact cost.trans ((Nat.mul_le_mul_left 392000
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2130706433 hb') 30100)).trans (round_bound _))
  split
  · rename_i u
    obtain ⟨px,py,pb⟩ := u
    have cap := p5 sub (hx.trans px) (hy.trans py) ha0 ha1 hb0 (by omega) hon p v lt
    rw [show Quintic.Catalog.tightBand h m = true by
        unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at cap
    have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤ Quintic.Catalog.charge true r.ah r.bh := by
      unfold Quintic.Catalog.charge
      split_ifs <;> omega
    apply cheap
    rw [mul_assoc]
    exact cap.le.trans (Nat.mul_le_mul_right _ mono)
  split
  · rename_i u
    obtain ⟨px,py,pb⟩ := u
    have cap := p6 sub (hx.trans px) (hy.trans py) ha0 ha1 hb0 (hb'.trans pb) hon p v lt
    have mono : Sextic.Catalog.charge (planeA F) ≤ Sextic.Catalog.charge r.ah := by
      unfold Sextic.Catalog.charge
      split_ifs <;> omega
    apply cheap
    rw [mul_assoc]
    exact cap.le.trans (Nat.mul_le_mul_right _ mono)
  split
  · rename_i u
    exact cheap _ ((q₄₂ (hx.trans u.1) (hy.trans u.2) r.bh hb').trans (round_bound _))
  split
  · rename_i u
    exact cheap _ ((q₅₂ (hx.trans u.1) (hy.trans u.2) r.bh hb').trans (round_bound _))
  exact base

theorem to_forest {j : ℕ} (hj : j < desk0.book.size)
    (st : Located g w t h) (hi : h ≤ 1165)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (offer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₅₁ : planeX F = 5 → planeY F = 1 → planeA F ≤ 900 → planeB F ≤ 2 →
       Γ.card ≤ 60000000000000000)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₄₂ : planeX F = 4 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 100000*(2130706433*b+4011010)+826400000000000)
    (q₅₂ : planeX F = 5 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 1800000*(2130706433*b+4011010)+826400000000000)
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) N := by
  have paid := price hj st hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
  apply transport hj cov
  intro r hr he
  exact cap_price hi hs p5 p6 sub hon p v lt hr ha0 ha1 hb0 hc q₅₁ q₄ q₄₂ q₅₂ (he.symm ▸ paid)
end Iris71.Certificate.Corridor.Auction.Port.Peak
end

noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}

theorem Live72.unit51Bound (q : Live72 g w t Γ h P r) {m : ℕ}
    (hl : 1031 ≤ h) (hu : h ≤ 1165) (hm : m ≤ h)
    (lf : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m →
      Atlas71.Lift.HasMixedLift g w t h τ C)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (ha : 0 < planeA F) (hb : 0 < planeB F)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha' : planeA F ≤ 900) (hb' : planeB F ≤ 2) :
    Γ.card ≤ 60000000000000000 := by
  obtain ⟨r₀,B,V,f,a,ch,hits,he⟩ := q.data
  exact (Quintic.Unit.price hl hu hm hx hy ha ha' hb hb' q.cover
    (samples72 ch hits he (by omega) (by omega) q.subset)
    (weight_nn72 h) (Quintic.Catalog.weight_ceiling (by omega))
    q.subset ch hits he (fun C τ lc uc late => lf C τ lc uc (by omega))
    p v lt (Quintic.Catalog.weight_rate h).le).le


theorem Live72.pair42Bound (q : Live72 g w t Γ h P r) (p : PlaneLaw P F d) (v : InGraph P F H)
    (ha : planeA F ≤ 11000) (hx : planeX F = 4) (hy : planeY F = 2)
    (b : ℕ) (hb : planeB F ≤ b) : Γ.card ≤ 100000*(2130706433*b+4011010)+826400000000000 := by
  obtain ⟨G,l⟩ := Slope.represent v.lift v.proportional p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.input72
  exact Quartz72.Pressure.Tiny.price42_all u q.subset l.irred (l.width.trans hx) (l.slope.trans hy)
    (l.first.trans_le ha) (l.second.trans_le hb) l.samples

theorem Live72.pair52Bound (q : Live72 g w t Γ h P r) (p : PlaneLaw P F d) (v : InGraph P F H)
    (ha : planeA F ≤ 11000) (hx : planeX F = 5) (hy : planeY F = 2)
    (b : ℕ) (hb : planeB F ≤ b) : Γ.card ≤ 1800000*(2130706433*b+4011010)+826400000000000 := by
  obtain ⟨G,l⟩ := Slope.represent v.lift v.proportional p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.input72
  exact Quartz72.Pressure.Tiny.price52_all u q.subset l.irred (l.width.trans hx) (l.slope.trans hy)
    (l.first.trans_le ha) (l.second.trans_le hb) l.samples
end Iris71.Certificate.Corridor.Section
end
end
