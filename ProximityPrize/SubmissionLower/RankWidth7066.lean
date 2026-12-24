import ProximityPrize.SubmissionLower.RankSum7066

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Two
noncomputable section

open Finset Module MvPolynomial
open scoped Classical BigOperators
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 BaseField p7000)
open Koala7000.TriNodeRank (triCount)
open Koala7014.Bezout4Cap
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Koala7000.StaticDiff (zCoeff)
open Koala7000.StaticSurface (exactCap4 leCap4_exactCap4_of_hasCap4)
open Rect Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D w A B ss tt T i n m e threshold z : ℕ} {x : Jets5} {f : Poly5} {p : Poly4}

def widthBill (D w threshold z : ℕ) := total (fun j => points D (w-(j+1)*threshold)) z

def widthOK (D w m T e W count : ℕ) : Bool :=
  decide (w ≤ D ∧ D < p7000 ∧ 0 < e ∧ T ≤ m ∧ points D w = 2*count ∧
    e*widthBill D w (W+1) (w/(W+1)) ≤ (m-T)*points D w)

structure Common (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (D w A B ss tt T e threshold : ℕ) (x : Jets5) : Prop where
  prime : Prime x
  width : threshold ≤ peak5 wt x
  wide : 0 < threshold
  motion : ∃ j : Fin 5, pderiv j x ≠ 0
  slope : tt ≤ ss
  step : ss ≤ tt*e
  multiple : ∀ f ∈ denseRows M F D w A B ss tt T, x ∣ pack BaseField f

namespace Common
variable (h : Common M F D w A B ss tt T e threshold x)
include h

lemma power (hf : f ∈ denseRows M F D w A B ss tt n)
    (hi : i+1 ≤ p7000) (hn : T+i*e ≤ n) : x^(i+1) ∣ pack BaseField f := by
  obtain ⟨j,hj⟩ := h.motion
  have hp : (Ideal.span {x}).IsPrime := (Ideal.span_singleton_prime h.prime.ne_zero).mpr h.prime
  have hm : movingAt (Ideal.span {x}) j :=
    ⟨x,Ideal.mem_span_singleton_self _,derivative_nonmember hj⟩
  apply hyper_pow hp rfl hm hi
  intro k hk
  rw [Ideal.mem_span_singleton,←iterateD_copies,←packed_partials]
  apply h.multiple
  refine denseFrac.shift hf ?_
  rw [wordWtFrac_copies]
  calc
    _ ≤ tt*T+(tt*e)*i :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul ((stepWtFrac_le h.slope j).trans h.step) (by omega))
    _ = tt*(T+i*e) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hn

lemma block_bound (hd : w ≤ D) (hi : i+1 ≤ p7000) (hn : T+i*e ≤ n) :
    used M F D w A B ss tt n ≤ units A B*points D (w-(i+1)*threshold) := by
  haveI : Module.Finite BaseField (denseRows M F D w A B ss tt n) := finite_dense
  haveI : Module.Finite BaseField (box D (w-(i+1)*threshold) A B) := finite_box
  have hall : ∀ f ∈ denseRows M F D w A B ss tt n, ∃ g ∈ box D (w-(i+1)*threshold) A B,
      pack BaseField f = x^(i+1)*pack BaseField g := by
    intro f hf
    obtain ⟨y,hy⟩ := h.power hf hi hn
    refine ⟨(pack BaseField).symm y,?_,by rwa [AlgEquiv.apply_symm_apply]⟩
    by_cases hy0 : y=0
    · rw [hy0,map_zero]
      exact Submodule.zero_mem _
    have hz := fits_of (dense_sub hf)
    rw [hy] at hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := fits.pow_mul h.prime.ne_zero hy0 hz
    have hw := Nat.mul_le_mul_left (i+1) h.width
    exact fits.member ⟨by omega,by omega,by omega,by omega⟩
  have hz := mul_bound (inner:=⊥) h.prime.ne_zero bot_le hall (by
    intro f hf g hg he
    rw [Submodule.mem_bot] at hg
    rw [hg,map_zero,mul_zero] at he
    exact (pack BaseField).injective (by simpa using he))
  unfold used units
  rw [←box_rank (by omega : w-(i+1)*threshold ≤ D)]
  exact Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans hz)

lemma empty (hp : w < p7000) :
    denseRows M F D w A B ss tt (T+w/threshold*e) = ⊥ := by
  apply le_bot_iff.mp
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hn
  have hi : w/threshold+1 ≤ p7000 := Nat.succ_le_of_lt ((Nat.div_le_self _ _).trans_lt hp)
  obtain ⟨y,hy⟩ := h.power hf hi le_rfl
  have hne : pack BaseField f ≠ 0 := (pack BaseField).injective.ne (by simpa using hn)
  have hfit := fits_of (dense_sub hf)
  rw [hy] at hfit
  have h₂ := (fits.pow_mul h.prime.ne_zero (right_ne_zero_of_mul (hy ▸ hne)) hfit).2.1
  have hq : (w/threshold+1)*threshold ≤ w := (Nat.mul_le_mul_left _ h.width).trans ((Nat.le_add_right _ _).trans h₂)
  exact Nat.not_succ_le_self _ ((Nat.le_div_iff_mul_le h.wide).mpr hq)

lemma blocks (hd : w ≤ D) (hp : w < p7000) (hz : z ≤ w/threshold) :
    (∑ j ∈ range (z*e), used M F D w A B ss tt (T+j)) ≤
      units A B*(e*widthBill D w threshold z) := by
  induction z with
  | zero => simp [widthBill,total]
  | succ z ih =>
    have hi := hz.trans (Nat.div_le_self _ _)
    have hu : (∑ j ∈ range e, used M F D w A B ss tt (T+(z*e+j))) ≤
        units A B*(e*points D (w-(z+1)*threshold)) := by
      have hm := sum_le_sum (s:=range e)
        (f:=fun j => used M F D w A B ss tt (T+(z*e+j)))
        (g:=fun _ => units A B*points D (w-(z+1)*threshold))
        (fun _ _ => h.block_bound hd (by omega : z+1 ≤ p7000) (by omega))
      rw [sum_const,card_range,smul_eq_mul,mul_left_comm] at hm
      exact hm
    rw [Nat.succ_mul,sum_range_add]
    have eq : widthBill D w threshold (z+1) = widthBill D w threshold z + points D (w-(z+1)*threshold) := by
      unfold widthBill
      rw [total]
    rw [eq,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (ih (by omega)) hu

lemma impossible (hs : Supply M F D w A B m ss tt)
    (hd : w ≤ D) (hp : w < p7000) (ht : T ≤ m) (he : points D w = 2*triCount D w w (w/2))
    (hc : e*widthBill D w threshold (w/threshold) ≤ (m-T)*points D w) : False := by
  have hu := exceeds hs he (h.empty hp)
  rw [sum_range_add] at hu
  have hv := h.blocks hd hp le_rfl
  have hq := Nat.add_le_add
    (full_prefix (M:=M) (F:=F) (A:=A) (B:=B) (ss:=ss) (tt:=tt) (T:=T) hd)
    (hv.trans (Nat.mul_le_mul_left _ hc))
  rw [←Nat.mul_add,←Nat.add_mul,Nat.add_sub_of_le ht] at hq
  exact hu.not_ge hq

end Common

theorem crossWide {W : ℕ} (hs : Supply M F D w A B m ss tt)
    (hc : widthOK D w m T e W (triCount D w w (w/2)) = true)
    (hr : tt ≤ ss) (he : ss ≤ tt*e)
    (hp : Irreducible p) (hx : HasCap4 p (Slim.box D w,0))
    (hw : W < (exactCap4 p).2.2.2) :
    ∃ f ∈ denseRows M F D w A B ss tt T, ∃ j i, ¬ p ∣ zCoeff i (f.coeff j) := by
  simp only [widthOK,decide_eq_true_eq] at hc
  obtain ⟨hd,hd',_,ht,hcnt,hbill⟩ := hc
  have hb : Size (Polynomial.C p) (cutBox D w 0) 0 := by
    refine ⟨by simp,fun j => ?_⟩
    rw [Polynomial.coeff_C]
    split
    · exact hx
    exact hasCap4_zero _
  have hbound : W+1 ≤ peak5 wt (base p) := by
    have hh : Size ((pack BaseField).symm (base p)) (cutBox D (peak5 wt (base p)) 0) 0 := by
      apply unbox
      intro a ha
      obtain ⟨h1,_,_,h3,h4⟩ := box5 hb ha
      exact ⟨h1,peak5.self (φ:=wt) ha,h3,h4⟩
    rw [base,AlgEquiv.symm_apply_apply] at hh
    have ha := hh.cap 0
    rw [Polynomial.coeff_C_zero] at ha
    exact (Nat.succ_le_of_lt hw).trans (leCap4_exactCap4_of_hasCap4 ha).2.2.2
  have hmove : ∃ j : Fin 5, pderiv j (base p) ≠ 0 := by
    by_contra! hz
    have hdeg : (base p).totalDegree < p7000 := (base_bound hx).trans_lt (by omega)
    have h1 := flat ((degreeOf_le_totalDegree (base p) 1).trans_lt hdeg) (hz 1)
    have h2 := flat ((degreeOf_le_totalDegree (base p) 2).trans_lt hdeg) (hz 2)
    have hzero : peak5 wt (base p) ≤ 0 := by
      apply Finset.sup_le
      intro j hj
      have hu : j 1 ≤ (base p).degreeOf 1 := by rw [degreeOf_eq_sup];exact Finset.le_sup (f:=fun m : Index5 => m 1) hj
      have hv : j 2 ≤ (base p).degreeOf 2 := by rw [degreeOf_eq_sup];exact Finset.le_sup (f:=fun m : Index5 => m 2) hj
      unfold wt
      omega
    omega
  by_contra! h
  have hk : Common M F D w A B ss tt T e (W+1) (base p) := by
    refine ⟨(base_prime hp).prime,hbound,Nat.succ_pos _,hmove,hr,he,?_⟩
    intro f hf
    apply map_dvd (pack BaseField)
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    exact of_cols (h f hf j)
  exact hk.impossible hs hd (hd.trans_lt hd') ht hcnt hbill

end
end Koala7054.Layer.Two
