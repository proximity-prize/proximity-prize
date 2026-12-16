import ProximityPrize.SubmissionLower.Solve13Rates
import ProximityPrize.SubmissionLower.Contact93
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactPool93 : ContactRegime87 := {tier := 0}

namespace Koala6979.Solve13
noncomputable section

open Finset
open P1 (K)
open K1_13 (Row shape Shape InBox TrueWeightLE)
open K1_13_6 (GenericField separant)
open MvPolynomial (pderiv weightedTotalDegree)
open Koala6978.Jet4.Subcase2b (toGen shape4_toGen)
open Koala6978.Jet4.Subcase2b5D (trueWeight_iter_separant trueWeight_separant)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq)
open Join03
open Part19 (Messages6979)
open Part23 (four Upper delta)
open Part26 (q0)
open Proof06 (components mult point flow Stable Survivor)
open Crit02 (plane directRate regSize singRate singSize core Sections)
open scoped Classical BigOperators
open Koala6978.Jet4.AlgGeo (cycleWeight)

variable {w:Word} {Γ Δ L:Finset K} {s:Messages} {P:Surface}
  {g q:Jets} {F Q:Row 4} {b j e:ℕ}

theorem pay_bins93 {J:Surface} {B:ℝ} (extra:Surface→ℝ) {V:Part23.Slices K1_13_6.GenericField Jets} {c:ℝ}
    (hu:Upper V J 2 B) (hc:0 ≤ c) (inc: ∀ γ ∈ Δ,J ≤ point s γ)
    (pay: ∀ P:Surface,J.IsMinimalPrime P →
      ∀ L ⊆ Δ, (∀ γ ∈ L,P ≤ point s γ) →
      (∀ γ ∈ L,priority s J.minimalPrimesFinset P γ) →
      (∀ γ ∈ L,¬ success w s γ P) →
      (L.card:ℝ) ≤ c * ((cycleWeight J P:ℝ) * delta V P 2)+extra P) :
    ((unpaid w s Δ J.minimalPrimesFinset).card:ℝ) ≤ c * B + ∑P∈J.minimalPrimesFinset,extra P:=by
  let T:=J.minimalPrimesFinset
  let A:=unpaid w s Δ T
  have chooseP (γ:K) (ha:γ ∈ A) :
      ∃ P ∈ T,P ≤ point s γ ∧ priority s T P γ:=by
    by_cases h: ∃ P ∈ T,P ≤ point s γ ∧ onSurface s P γ
    · obtain ⟨P,hP,i,t⟩:=h
      exact ⟨P,hP,i,Or.inl t⟩
    letI: (point s γ).IsMaximal:=Part26.nativeMark_maximal _
    obtain ⟨P,hP,i⟩:=Ideal.exists_minimalPrimes_le (inc γ (mem_filter.mp ha).1)
    exact ⟨P,Ideal.mem_minimalPrimesFinset.mpr hP,i,Or.inr h⟩
  obtain ⟨L,hL⟩:=Proof05.choose_fibres A T
    (fun γ P => P ≤ point s γ ∧ priority s T P γ) chooseP
  have ht (P:Surface) (hP:P ∈ T):J.IsMinimalPrime P:=
    Ideal.mem_minimalPrimesFinset.mp hP
  have budget:=mul_le_mul_of_nonneg_left (Part23.prime_budget V J T ht hu) hc
  change (A.card:ℝ) ≤ _
  rw [hL.count,Nat.cast_sum]
  rw [mul_sum] at budget
  refine le_trans ?_ (add_le_add_left budget _)
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro P hP
  refine pay P (ht P hP) (L P) (fun _ h => (mem_filter.mp (hL.inside P hP h)).1)
    (fun γ h => (hL.on P hP γ h).1) (fun γ h => (hL.on P hP γ h).2) ?_
  exact fun _ h bad => (mem_filter.mp (hL.inside P hP h)).2 ⟨P,hP,bad⟩

def bank93 (hb:0 < b) (j e:ℕ) (g q:Jets) (P:Surface):ℝ:=
  directRate b j e * ((mult g q P:ℝ) * delta (plane hb (Nat.succ_pos j)) P 2)

def credit93 (hb:0 < b) (j e:ℕ) (g q:Jets):ℝ:=
  ∑P∈components g (pderiv 3 g) ∩ components g q,bank93 hb j e g q P

theorem regular_payment93 (hm:Messages6979 w Γ s)
    (r:Ready F Q) (hpair:Proof06.RegularPair (toGen F) (toGen Q) Γ s e)
    (hb:0 < b) (hc:b ≤ 358) (hj:3 ≤ j)
    (hdeg: (shape4 (toGen F)).b = b) (hidx: (shape4 (toGen F)).j = j)
    (box:InBox (shape4 (toGen F)) ⟨358,155,48⟩) (he:11 ≤ e)
    (sub:Δ ⊆ Γ) (reg: ∀ a ∈ Δ,toGen F ∈ point s a ∧ pderiv 3 (toGen F) ∉ point s a) :
    ((unpaid w s Δ (components (toGen F) (toGen Q))).card:ℝ) ≤
      directRate b j e * regSize b j - credit93 hb j e (toGen F) (toGen Q):=by
  have hq:toGen Q ∈ four.box GenericField ![32160,13920]:=by
    apply four.mem_box.mpr
    intro i
    fin_cases i
    · exact (shape4_b_eq _).symm.le.trans hpair.box.1
    · exact hpair.box.2.1
  have hu:=Crit02.pair_upper hb (Nat.succ_pos j) r.pair hq
  rw [hdeg,hidx] at hu
  have sl:Proof06.Slope (toGen F) b j:=
    ⟨hb,hc,by omega,(shape4_b_eq _).symm.le.trans hdeg.le,hidx.le.trans (Nat.le_succ _)⟩
  have inc (a:K) (h:a ∈ Δ):Ideal.span {toGen F,toGen Q} ≤ point s a:=by
    obtain ⟨P,hP,l,_⟩:=hpair.select (by omega) (sub h) (reg a h).1 (reg a h).2
    exact (Ideal.mem_minimalPrimesFinset.mp hP).le.trans l
  let extra:Surface → ℝ:=fun P=>if P∈components (toGen F) (pderiv 3 (toGen F)) then
      -bank93 hb j e (toGen F) (toGen Q) P else 0
  have heq : ∑ P∈components (toGen F) (toGen Q),extra P =
      -credit93 hb j e (toGen F) (toGen Q):=by
    simp only [extra,← sum_filter,sum_neg_distrib,credit93]
    rw [inter_comm,filter_mem_eq_inter]
  rw [sub_eq_add_neg,←heq]
  refine pay_bins93 extra hu (Crit02.reg_rate_pos hb hc j he) inc ?_
  intro P hp L hl onP fst bad
  have hx:=hu.of_le hp.le
  rcases L.eq_empty_or_nonempty with h|ne
  · rw [h,card_empty,Nat.cast_zero]
    unfold extra
    split
    · exact le_of_eq (add_neg_cancel _).symm
    rw [add_zero]
    exact mul_nonneg (Crit02.reg_rate_pos hb hc j he)
      (mul_nonneg (Nat.cast_nonneg _) hx.delta_nonneg)
  obtain ⟨a,ha⟩:=ne
  have hs:pderiv 3 (toGen F) ∉ P:=fun h => (reg a (hl ha)).2 (onP a ha h)
  have no:P ∉ components (toGen F) (pderiv 3 (toGen F)):=
    fun h=>hs ((Ideal.mem_minimalPrimesFinset.mp h).le (Ideal.subset_span (by simp)))
  simp only [extra,if_neg no,add_zero]
  rcases (source hm).regular r.pair sl hpair.box he hpair.contact hp hs with
    cut | ⟨long,hn,st,sur⟩
  · have ht:=direct_sections (hm.mono (hl.trans sub)) sl r.pair.irred hp.isPrime
      (r.pair.dim hp) (hp.le (Ideal.subset_span (by simp))) onP (fun a h => (reg a (hl h)).2)
    have h:=Crit02.charge hm hb (Nat.succ_pos j) hp.isPrime hx (by decide:0 < 2)
      (sub_pos.mpr (by exact_mod_cast (show 1 < e by omega)): (0:ℚ) < (e:ℚ)-1)
      cut (hl.trans sub) ⟨a,ha⟩ onP (fun a h => reg a (hl h)) ht
    refine h.trans_eq ?_
    unfold directRate Proof06.mult
    push_cast
    ring
  · have box' :InBox (shape F) ⟨358,156,48⟩:=by
      rw [← shape4_toGen]
      exact ⟨box.1,box.2.1.trans (by decide),box.2.2⟩
    have h:=stable_bin (hm.mono (hl.trans sub)) hb (show 3 ≤ j+1 by omega)
      hx r hp r.light (hp.le (Ideal.subset_span (by simp))) (Or.inr ⟨rfl,hn⟩) box'
      (by rw [← shape4_toGen]; exact hdeg.le) (by rw [← shape4_toGen,hidx]; omega)
      sur st onP (fun a h => (reg a (hl h)).2) fst bad
    rw [← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right
      ((by norm_num: (802030:ℝ) ≤ 1069376).trans (Crit02.rate_regular hb hc j he long))
      hx.delta_nonneg)

theorem singular_payment93 (r:Ready F Q) (hpair:Proof06.RegularPair (toGen F) (toGen Q) Γ s e) (he:90 ≤ e) (hm:Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (ir:Irreducible F) (light:TrueWeightLE F 2130706432)
    (hb:0 < b) (hc:b ≤ 358) (hj:3 ≤ j)
    (hg:Irreducible (toGen F)) (ht:0 < (shape4 (toGen F)).t)
    (deg: (shape4 (toGen F)).b = b) (idx: (shape4 (toGen F)).j = j)
    (box:InBox (shape4 (toGen F)) ⟨358,155,48⟩)
    (here: ∀ a ∈ Δ,toGen F ∈ point s a) :
    ((unpaid w s (core s Δ (toGen F)) (components (toGen F) (pderiv 3 (toGen F)))).card:ℝ)
      ≤ Crit02.lowerRate b j * singSize b j + credit93 hb j e (toGen F) (toGen Q):=by
  let g:=toGen F
  obtain ⟨sl,pair,_,hu⟩:=Crit02.sing_upper hb hc hj hg ht deg idx
  have rate:= (Crit02.rate_lower hb hc j).1
  have hpos:0 ≤ Crit02.lowerRate b j:= (by norm_num: (0:ℝ) ≤ 1069376).trans rate
  let extra:Surface → ℝ:=fun P=>if P∈components (toGen F) (toGen Q) then
      bank93 hb j e (toGen F) (toGen Q) P else 0
  have heq : ∑ P∈components g (pderiv 3 g),extra P =
      credit93 hb j e (toGen F) (toGen Q):=by
    simp only [extra,← sum_filter,credit93,g,filter_mem_eq_inter]
  rw [←heq]
  refine pay_bins93 extra hu hpos (fun _ h => Crit02.on_pair h here) ?_
  intro P hp L hl inc fst bad
  have up:=hu.of_le hp.le
  have extraPos:0 ≤ extra P:=by
    unfold extra bank93
    split
    · exact mul_nonneg (Crit02.reg_rate_pos hb hc j (by omega))
        (mul_nonneg (Nat.cast_nonneg _) up.delta_nonneg)
    exact le_rfl
  have pos:=mul_nonneg hpos (mul_nonneg
    (Nat.cast_nonneg (mult g (pderiv 3 g) P)) up.delta_nonneg)
  rcases L.eq_empty_or_nonempty with h|ne
  · rw [h,card_empty,Nat.cast_zero];exact add_nonneg pos extraPos
  have hsub:L ⊆ Γ:=hl.trans (Crit02.core_sub.trans sub)
  have no (a:K) (ha:a ∈ L): ¬ Crit02.fails s g a:=
    fun h => (mem_sdiff.mp (hl ha)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hl ha)).1,h⟩)
  have hP:P ∈ components g (pderiv 3 g):=Ideal.mem_minimalPrimesFinset.mpr hp
  rcases Proof06.singular_charts sl hg ht hp with all |
      ⟨n,f,v,_,prev,_,hf,_,out,hs,regular,wf,alt,ha⟩
  · obtain ⟨a,h⟩:=ne
    exact (no a h ⟨P,hP,inc a h,Or.inl all⟩).elim
  have nz (a:K) (h:a ∈ L): (pderiv 3)^[n+1] g ∉ point s a:=
    fun e => no a h ⟨P,hP,inc a h,Or.inr ⟨n,prev,out,e⟩⟩
  have rf (a:K) (h:a ∈ L):= (regular _ (inc a h) (nz a h)).1
  have test : Proof06.Cut f P Γ s b (j+1) (q0 b j * mult g (pderiv 3 g) P) 8 ∨
      (Stable (flow f) P ∧ Survivor (Part21.U w) P) ∨ (L.card:ℝ) ≤ extra P:=by
    have hn:1 ≤ mult g (pderiv 3 g) P:=pair.positive hp
    by_cases one:mult g (pderiv 3 g) P = 1
    · rcases Proof06.move93 pair hp one hf hs sl hpair he with cut|⟨hp',large⟩
      · exact Or.inl (by simpa only [one,Nat.cast_one,mul_one] using cut)
      have htest:=direct_sections (hm.mono hsub) wf alt.irred hp.isPrime
        (alt.dim ha) hf inc rf
      rcases (source hm).singular sl wf hg ht hp alt ha hs with ordinary | ⟨st,sur⟩
      · right;right
        have h:=Crit02.charge hm hb (Nat.succ_pos j) hp.isPrime up (by decide:0 < 2)
          (by norm_num: (0:ℚ) < 4) ordinary hsub ne inc (fun a h => ⟨inc a h hf,rf a h⟩) htest
        unfold extra
        rw [if_pos (Ideal.mem_minimalPrimesFinset.mpr hp')]
        refine h.trans ?_
        unfold bank93 directRate
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ up.delta_nonneg
        rw [one,Nat.cast_one,mul_one]
        push_cast
        let n:=mult g (toGen Q) P
        have hn:(e:ℝ) < 4*n:=by exact_mod_cast large
        have he':0 < (e:ℝ)-1:=by exact sub_pos.mpr (by exact_mod_cast (show 1<e by omega))
        have hq:0 ≤ (q0 b j:ℝ):=le_trans (by norm_num) (Crit02.qge hb hc j)
        rw [div_mul_eq_mul_div,le_div_iff₀ he']
        unfold Crit02.lambda
        linarith only [mul_le_mul_of_nonneg_right hn.le hq,hq,Nat.cast_nonneg (α:=ℝ) n]
      exact Or.inr (Or.inl ⟨st,sur⟩)
    rcases (source hm).strong93 sl wf hg ht hp alt ha hs (show 2 ≤ mult g (pderiv 3 g) P by omega) with cut|later
    · exact Or.inl cut
    exact Or.inr (Or.inl later)
  rcases test with cut|⟨st,sur⟩|enough
  · apply le_trans _ (le_add_of_nonneg_right extraPos)
    have htest:=direct_sections (hm.mono hsub) wf alt.irred hp.isPrime
      (alt.dim ha) hf inc rf
    have h:=Crit02.charge hm hb (Nat.succ_pos j) hp.isPrime up (by decide:0 < 2)
      (by norm_num: (0:ℚ) < 8) cut hsub ne inc (fun a h => ⟨inc a h hf,rf a h⟩) htest
    refine h.trans_eq ?_
    unfold Crit02.lowerRate Proof06.mult
    push_cast
    ring
  case inr.inr => exact enough.trans (le_add_of_nonneg_left pos)
  apply le_trans _ (le_add_of_nonneg_right extraPos)
  let H:=separant^[n] F
  have eq:toGen H = (pderiv 3)^[n] g:=Proof05.row_iterate F n
  have hh:toGen H ∈ P:=by rw [eq]; exact prev n le_rfl
  have st' :=Proof06.transfer_stable hp.isPrime st hs hh
  have rh (a:K) (h:a ∈ L):pderiv 3 (toGen H) ∉ point s a:=by
    rw [eq]
    have nh:=nz a h
    rw [Function.iterate_succ_apply'] at nh
    exact nh
  have hq:=trueWeight_separant light
  have r:Ready F (separant F):=by
    refine ⟨?_,ir,light,fun m h => (hq m h).trans (by decide)⟩
    rw [Proof06.sep_native]
    exact pair
  have hp' : (Ideal.span {toGen F,toGen (separant F)}).IsMinimalPrime P:=by
    rwa [Proof06.sep_native]
  have fst' : ∀ a ∈ L,priority s (components (toGen F) (toGen (separant F))) P a:=by
    rwa [Proof06.sep_native]
  have bounds:InBox (shape H) (shape4 (toGen F)):=by
    rw [shape4_toGen]
    exact derivative_box F n
  have box' :InBox (shape H) ⟨358,156,48⟩:=
    Proof05.box_trans bounds ⟨box.1,box.2.1.trans (by decide),box.2.2⟩
  have h:=stable_bin (hm.mono hsub) hb (show 3 ≤ j+1 by omega)
    up r hp' (trueWeight_iter_separant light n) hh (Or.inl hq) box'
    (bounds.1.trans deg.le) (bounds.2.1.trans (idx.le.trans (Nat.le_succ _)))
    sur st' inc rh fst' bad
  have hw: (1:ℝ) ≤ (mult (toGen F) (pderiv 3 (toGen F)) P:ℝ):=by
    exact_mod_cast pair.positive hp
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right
    ((by norm_num: (802030:ℝ) ≤ 1069376).trans
      (rate.trans (le_mul_of_one_le_right hpos hw))) up.delta_nonneg)


end
end Koala6979.Solve13
