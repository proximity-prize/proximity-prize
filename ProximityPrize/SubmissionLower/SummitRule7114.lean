-- 71.16 Peak rule: price42_all (100k) + price52_all (1800k) (adapted from esp7116 Axis52)
import ProximityPrize.SubmissionLower.RibbonTiny
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
section PackPeakRule7114
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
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
namespace Rule
def p4200 : Rule := ⟨4,2,0,158792,69,15,51,26,0,268000,⟨57586000,29400000,0⟩,⟨42900000,30576000,0⟩⟩
theorem p4200_ok : p4200.Checked 100000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4201 : Rule := ⟨4,2,0,158792,69,15,51,26,268001,786434,⟨88036000,14175000,0⟩,⟨74568000,14742000,0⟩⟩
theorem p4201_ok : p4201.Checked 100000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4210 : Rule := ⟨4,2,1,158792,69,15,51,26,0,289865,⟨73161000,28700000,0⟩,⟨59098000,29848000,0⟩⟩
theorem p4210_ok : p4210.Checked 100000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4211 : Rule := ⟨4,2,1,158792,69,15,51,26,289866,655361,⟨87336000,14525000,14175000⟩,⟨73840000,15106000,14742000⟩⟩
theorem p4211_ok : p4211.Checked 100000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4220 : Rule := ⟨4,2,2,158792,69,15,51,26,0,280000,⟨88386000,28000000,0⟩,⟨74932000,29120000,0⟩⟩
theorem p4220_ok : p4220.Checked 100000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4221 : Rule := ⟨4,2,2,158792,67,16,50,26,385000,524288,⟨115271000,375000,14250000⟩,⟨102856000,390000,14820000⟩⟩
theorem p4221_ok : p4221.Checked 100000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
theorem choose42 (hgap : ¬(a = 2 ∧ 280000 < x ∧ x < 385000)) (ha : a+2 ≤ 4) (hx : x ≤ limit 4 2 a) :
    ∃ R : Rule, R.Checked 100000 ∧ R.d = 4 ∧ R.y = 2 ∧ R.a = a ∧ R.cap = 158792 ∧ R.lo ≤ x ∧ x ≤ R.hi := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl
  · by_cases h : x ≤ 268000
    · exact ⟨_,Rule.p4200_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,h⟩
    exact ⟨_,Rule.p4201_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge h,hx⟩
  · by_cases h : x ≤ 289865
    · exact ⟨_,Rule.p4210_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,h⟩
    exact ⟨_,Rule.p4211_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge h,hx⟩
  · by_cases h : x ≤ 280000
    · exact ⟨_,Rule.p4220_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,h⟩
    exact ⟨_,Rule.p4221_ok,rfl,rfl,rfl,rfl,(by change 385000 ≤ x; omega),hx⟩
end Tiny
end Pressure
end Quartz72
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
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

open Germ
theorem pure_67 {D : I → ℕ} (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 2000000 ≤ E) (hc : 158792 ≤ ∑ i, D i) :
    Γ.card ≤ 100000*E := by
  have hs : ∀ r ≤ 2, pureSite r 339 67 37 15 ≤ 238317+271985*r := by
    intro r hr
    interval_cases r <;> decide +kernel
  have ht := residual_price (n := 80020) T hg hD hf (by decide) (by decide) hs
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) hc
  omega
namespace Sixth
def need (j : ℕ) := 52 + (if 6 ≤ j then 8 else 0)
def base (q : I → ℕ) : Board := ⟨4,2,72,15,fun i => need (q i)⟩
def liftHeight (q : I → ℕ) := 9261880 + 8*cnt q 6

theorem slots {j : ℕ} (hj : j ≤ 6) :
    23*area 72 15 (need j) ≤ 22*area 68 13 (need j-j) +
      90707 + 17267*cost 2 2 j + (if 6 ≤ j then 43760 else 0) ∧
    23*area 72 15 (need j) ≤ 23*area 68 13 (need j-j) +
      74796 + 20263*cost 2 2 j + (if 6 ≤ j then 36984 else 0) ∧
    area 72 15 (need j)+area 68 13 (need j-j) ≤ 44283 ∧
    (if 6 ≤ j then 2 else 0) ≤ rho 4 2 j := by
  interval_cases j <;> decide +kernel

theorem fees (hq : ∀ i, q i ≤ 6) (hc : ∑ i, cost 2 2 (q i) ≤ x)
    (hr : ∑ i, rho 4 2 (q i) ≤ 158792) :
    23*(base q).fullFee ≤ 22*(base q).subFee q +
      (262144*90707+17267*x) + 43760*cnt q 6 ∧
    23*(base q).fullFee ≤ 23*(base q).subFee q +
      (262144*74796+20263*x) + 36984*cnt q 6 ∧
    (base q).fullFee+(base q).subFee q ≤ 262144*44283 ∧
    cnt q 6 ≤ 79396 := by
  have h₁ := sum_le_sum (s := univ) fun i _ => (slots (hq i)).1
  have h₂ := sum_le_sum (s := univ) fun i _ => (slots (hq i)).2.1
  have h₃ := sum_le_sum (s := univ) fun i _ => (slots (hq i)).2.2.1
  have h₄ := sum_le_sum (s := univ) fun i _ => (slots (hq i)).2.2.2
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul,card_univ,
    IRSProfile.card_index] at h₁ h₂ h₃ h₄
  simp only [Board.fullFee,Board.subFee,base,cnt,Nat.reduceSub]
  omega

theorem bottom (q : I → ℕ) :
    4268576592 + 1048*8*cnt q 6 ≤ layers 72 15 (liftHeight q) := by
  have h := Miss.layer_floor 72 15 (liftHeight q)
  rw [show cols 72 15 = 1048 by decide +kernel,
    show weights 72 15 = 41488 by decide +kernel] at h
  unfold d₀ at h
  unfold liftHeight at *
  omega

theorem top (hlo : 280000 ≤ x) (hhi : x ≤ 385000) (h : 4*d₀+x ≤ ht P) (hn₀ : cnt q 6 ≤ 79396) :
    layers 68 13 (liftHeight q-ht P) ≤ 3072201720 + 847*(8*cnt q 6+(385000-x)) := by
  let n := 8*cnt q 6+(385000-x)
  have hn : n ≤ 740168 := by unfold n;omega
  have hstep : (740168-n+n)*(740168-n) = (740168-n)*740168+n*0 := by
    rw [Nat.sub_add_cancel hn,mul_zero,add_zero,mul_comm]
  have hs := layers_line 68 13 9092764 0 hstep
  rw [Nat.sub_add_cancel hn,show layers 68 13 (9092764-(0+740168)) = 3072201720
      by decide +kernel,
    show layers 68 13 (9092764-(0+0)) = 3698982420 by decide +kernel] at hs
  refine (layers_mono (show liftHeight q-ht P ≤ 9092764-(0+(740168-n)) from ?_)).trans ?_
  · unfold liftHeight
    unfold d₀ at h
    dsimp [n]
    omega
  · dsimp [n] at *
    omega

theorem room_price (hq : ∀ i, q i ≤ 6) (hc : ∑ i, cost 2 2 (q i) ≤ x)
    (hr : ∑ i, rho 4 2 (q i) ≤ 158792) (hx : 4*d₀+x ≤ ht P) (hlo : 280000 ≤ x) (hhi : x ≤ 385000)
    (he : degreeOf 3 P ≤ E) (hE : 2000000 ≤ E) :
    (23*E-degreeOf 3 P)*layers 68 13 (liftHeight q-ht P) + (23*E+72)*(base q).fullFee <
      23*E*layers 72 15 (liftHeight q) + (23*E-degreeOf 3 P-72)*(base q).subFee q := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fees hq hc hr
  have h₅ := bottom q
  have h₆ := top hlo hhi hx h₄
  exact mix_width (c := 4000000) he (by decide) hE (by omega) (by omega) (by omega)

def loss (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) :=
  (univ.filter fun i => 6 ≤ q i ∧ ¬(A i).hit f z).card

theorem filter_price (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 2)
    (he : degreeOf 3 P+4 ≤ E) (hE : 2000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) :
    ∃ Δ ⊆ Γ, Γ.card ≤ Δ.card + 6013*E ∧
      ∀ z ∈ Δ, loss A (f z) (label z) q ≤ 435 := by
  let R (z : K) (i : I) := 6 ≤ q i ∧ ¬(A i).hit (f z) (label z)
  let Δ := Γ.filter fun z => ¬435 < (univ.filter (R z)).card
  have bound (i : I) : (Γ.filter fun z => R z i).card ≤ 10*E := by
    by_cases hq : 6 ≤ q i
    · obtain ⟨C⟩ := make_chip hi hu.le hv (by decide) he hz
        ((pow_dvd_pow _ hq).trans (hh.vanish i))
      have h₀ : degreeOf 0 C.W = 0 := Nat.eq_zero_of_le_zero C.valCap
      have hJ : jdeg C.W = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine jdeg_le.mpr fun e he' => ?_
        have h₁ := (le_degreeOf_of_mem_support 0 he').trans h₀.le
        have h₂ := (le_degreeOf_of_mem_support 1 he').trans C.freeV.le
        omega
      have hH : ht C.W ≤ 0 := by
        refine ht_le.mpr fun e he' => ?_
        have h₁ := (jdeg_index he').trans hJ.le
        have h₂ := (le_degreeOf_of_mem_support 2 he').trans C.freeX.le
        unfold grade
        rw [Nat.eq_zero_of_le_zero h₁, mul_zero, zero_add]
        exact h₂
      have sol : Solves f (Γ.filter fun z => R z i) C.W := by
        intro z hz'
        obtain ⟨hz',_,hm⟩ := mem_filter.mp hz'
        have hd := C.miss z hz' (by decide) hm
        rw [sample_fixed hJ _ (f z)] at hd
        by_contra hn
        have hl := (Polynomial.natDegree_le_of_dvd hd hn).trans
          ((sample_degree (hg.degree z hz') (label z) C.W).trans hH)
        rw [Polynomial.natDegree_X] at hl
        omega
      have hs := hg.values (filter_subset ..) C.nonzero C.freeV
        (show degreeOf 0 C.W ≤ 2 by omega) C.seed (by decide) (by decide) sol
      omega
    · simp [R,hq]
  refine ⟨Δ,filter_subset ..,?_,fun z hz' => le_of_not_gt (mem_filter.mp hz').2⟩
  have ht := charge_generic Γ R (m := 435) bound
  rw [IRSProfile.card_index] at ht
  have hsize : (Γ.filter fun z => 435 < (univ.filter (R z)).card).card + Δ.card =
      Γ.card := card_filter_add_card_filter_not _
  omega

theorem credit {F : Polynomial L} {z : L} (hs : target ≤ score A F z)
    (hl : loss A F z q ≤ 435) :
    liftHeight q ≤ ∑ i, if (A i).hit F z then (base q).need i else 0 := by
  have h (i : I) :
      (if (A i).hit F z then 52 else 0)+(if 6 ≤ q i then 8 else 0) =
      (if (A i).hit F z then (base q).need i else 0) +
        (if 6 ≤ q i ∧ ¬(A i).hit F z then 8 else 0) := by
    by_cases h₁ : (A i).hit F z <;> by_cases h₂ : 6 ≤ q i <;> simp [base,need,h₁,h₂]
  have ht := sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ => h i
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at ht ⊢
  unfold liftHeight cnt
  unfold target score at hs
  unfold loss at hl
  omega

theorem price (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 2)
    (he : degreeOf 3 P+4 ≤ E) (hE : 2000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) (hq : ∀ i, q i ≤ 6)
    (hr : ∑ i, rho 4 2 (q i) ≤ 158792) (hx : 4*d₀+x ≤ ht P) (hlo : 280000 ≤ x) (hhi : x ≤ 385000)
    (hc : ∑ i, cost 2 2 (q i) ≤ x) :
    Γ.card ≤ 100000*E := by
  obtain ⟨Δ,hΔ,hpay,hgood⟩ := filter_price hg hi hu hv he hE hh hz
  have hp : (base q).regular := ⟨by change 4 ≤ 72; decide,by change 2 ≤ 15; decide⟩
  have he' : degreeOf 3 P ≤ E := by omega
  obtain ⟨Q,hQ,hnd,ht⟩ := train_flex (p := base q) (S := 23*E) (h := liftHeight q)
    hp hi.ne_zero hu hv hh (room_price hq hc hr hx hlo hhi he' hE)
  have hne : Q ≠ 0 := fun hzero => hnd (hzero ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz',hH⟩ := box_caps hQ hne
  have hxy : 2 ≤ 4 := by decide
  have hv' : degreeOf 1 Q ≤ 15 := h₁
  have hu' : jdeg Q ≤ 72 := h₀
  have heQ : degreeOf 3 Q ≤ 23*E := hz'.le
  have hsol : Solves f Δ (Syl.mat P Q 15 2).det := by
    intro z h
    refine Syl.det_zero _ (by decide) hv.le hv' (hz z (hΔ h)) ?_
    by_contra hn
    have hf := degree_floor hg.injective (hg.degree z (hΔ h)) hn
      (fun i => if (A i).hit (f z) (label z) then (base q).need i else 0) (by
        intro i
        split
        · rename_i hit
          obtain ⟨M,hM⟩ := ht i
          have hd := (A i).contact_at hit hM
          rw [map_sub,map_mul,hz z (hΔ h),zero_mul,sub_zero] at hd
          exact hd
        · rw [pow_zero]; exact one_dvd _)
    exact hH.not_ge ((credit (hg.hits z (hΔ h)) (hgood z h)).trans hf)
  have hb := hg.values hΔ (Syl.det_ne hi hv (by decide) hv' hnd) (Syl.degree_V ..)
    (Syl.degree_U hu hu' hxy) (Syl.degree_Z he' heQ) (by decide) (by decide) hsol
  omega
end Sixth

theorem pair42 (hg : GridData A f Γ) (hi : Irreducible P) (hu : jdeg P = 4)
    (hv : degreeOf 1 P = 2) (he : degreeOf 3 P + 4 ≤ E) (hE : 2000000 ≤ E)
    (hz : Solves f Γ P) : Γ.card ≤ 100000*E := by
  by_cases hs : Γ.card ≤ 10*E+30
  · omega
  obtain ⟨q,hq,hh⟩ := exact_profile A hi hu.le (by omega)
  rw [hv] at hq
  rcases le_total 158792 (∑ i, rho 4 2 (q i)) with hr|hr
  · let D i := rho 4 2 (q i)
    let T : ∀ i, Chip f Γ (A i) E (D i) := fun i =>
      Classical.choice (make_chip hi hu.le hv (by decide) he hz (hh.vanish i))
    have hD (i : I) : D i ≤ 2 := by unfold D rho; have := hq i; omega
    exact pure_67 T hg hD hE hr
  obtain ⟨a,ha,hk⟩ := total_cost hg hh hi.ne_zero hv (Nat.le_of_add_right_le he) (not_le.mp hs)
  rw [hu] at ha
  obtain ⟨x,hx,hd,hc⟩ := cost_level ha hq hk hu
  by_cases hgap : a = 2 ∧ 280000 < x ∧ x < 385000
  · obtain ⟨rfl,hlo,hhi⟩ := hgap
    change ∑ i, cost 2 2 (q i) ≤ x+0 at hc
    exact Sixth.price hg hi hu hv he hE hh hz hq hr hd hlo.le hhi.le (by omega)
  obtain ⟨R,hR,hd',hy',ha',hc',hlo,hhi⟩ := choose42 hgap ha hx
  refine hR.apply hg hi (hu.trans hd'.symm) (hv.trans hy'.symm)
    (by omega) hh hz ?_ ?_ ?_ hlo hhi ?_ (Nat.le_of_add_right_le he) hE
  · rw [hd',hy']; exact hq
  · rw [hd',hy',hc']; exact hr
  · rw [ha',hy',hd']; exact hc
  · rw [hd']; exact hd

theorem pair_count (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P = 2) (hu : jdeg P ≤ 4) :
    Γ.card ≤ 100000*weight P+826400000000000 := by
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show 0 < degreeOf 1 P by omega)
  have hR := right_ne_zero_of_mul hn
  have hm := degree1 Q
  have hk := degree1 R
  rw [degreeOf_mul_eq hi.ne_zero hR] at hv
  rw [show jdeg (Q*R) = jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
  obtain ⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩ := split_solves hf
  rw [weight_mul hi.ne_zero hR,mul_add]
  by_cases hz : degreeOf 1 Q = 2
  · have hc : Δ.card ≤ 100000 * weight Q := by
      by_cases h : jdeg Q = 4
      · exact pair42 (hg.mono hΔ).grid hi h hz (by unfold weight;omega) (by unfold weight;omega) h₁
      exact strong (hg.mono hΔ) hi h₁ (by unfold Small;omega) (by decide) (by omega) (by omega)
    have hd := scalar (hg.mono hΩ) hR h₂ (by omega) (by omega) (show 14356 ≤ 100000 by decide)
    omega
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
theorem convert42 (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hx : jetDegree H = 4) (hy : degreeOf 1 H = 2)
    (ha : degreeOf 2 H ≤ 11000) (hc : Counts g Γ H) :
    ∃ Q : Panel, Q ≠ 0 ∧ Solves (raw f) Γ Q ∧ degreeOf 1 Q = degreeOf 1 H ∧
      jdeg Q ≤ jetDegree H ∧ degreeOf 3 Q ≤ seedDegree H+10 := by
  have hm : degreeOf 2 H < p := ha.trans_lt (by decide)
  obtain ⟨P,b,hb,h₀,h₁,h₂,h₃⟩ := clear_exists (pack H) (pack_degree2 H)
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hi.ne_zero) h₀.symm
  have hv := Line.lifted_slope hb h₀ hm hi.ne_zero h₂
  have hu := h₁.trans (pack_jdeg H)
  have hx : jdeg P+degreeOf 1 P ≤ 10 := by omega
  have hr := ht.toBase.revBase
  let Q := J.rev.map2.lift 10 P
  have he : degreeOf 3 Q ≤ degreeOf 3 P+10 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
  refine ⟨Q,hr.lift_ne hp hx,?_,(exact_slope hr hp hx).trans hv,
    (hr.base_linear.jet _ _).trans hu,
    he.trans (Nat.add_le_add_right (h₃.trans (pack_degree3 H)) _)⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  apply (hr.fit_spec hh).zero hx
  apply RatFunc.algebraMap_injective L
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem price42_all (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hx : jetDegree H = 4) (hy : degreeOf 1 H = 2)
    (ha : degreeOf 2 H ≤ 11000) (he : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 100000*(2130706433*b+4011010)+826400000000000 := by
  obtain ⟨f,ho⟩ := output_exists h
  obtain ⟨Q,hq,hf,hv,hu,hd⟩ := convert42 (bank_transfer h ho) hΓ hi hx hy ha hc
  have hg := (field_data ho h).mono hΓ
  have hw := pair_count hg hq hf (hv.trans hy) (hu.trans hx.le)
  unfold seedDegree Soft.Twist.p at hd
  unfold weight at hw
  omega
theorem price42 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hx : jetDegree H = 4) (hy : degreeOf 1 H = 2)
    (ha : degreeOf 2 H ≤ 11000) (he : degreeOf 3 H ≤ 9)
    (hc : Counts g Γ H) : Γ.card ≤ 68000000000000000 := by
  have hz := price42_all h hΓ hi hx hy ha he hc
  omega
end Tiny
end Pressure
end Quartz72
end
end
end PackPeakRule7114

section PackAxis52
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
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
end PackAxis52
