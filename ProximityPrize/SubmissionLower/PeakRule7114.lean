import ProximityPrize.SubmissionLower.RibbonTiny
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
