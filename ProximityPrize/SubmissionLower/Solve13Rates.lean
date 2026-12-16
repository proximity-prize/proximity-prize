import ProximityPrize.SubmissionLower.Solve13Bins
import ProximityPrize.SubmissionLower.Solve13Sites

/-! Proper order cuts are paid by the local length and Taylor site
lemmas. Stable components are paid on the original scalar messages. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactSolve13Rates87 : ContactRegime87 := {tier := 0}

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

variable {w:Word} {Γ Δ L:Finset K} {s:Messages} {P:Surface}
  {g q:Jets} {F Q:Row 4} {b j e:ℕ}

theorem regular_payment (hm:Messages6979 w Γ s)
    (r:Ready F Q) (hpair:Proof06.RegularPair (toGen F) (toGen Q) Γ s e)
    (hb:0 < b) (hc:b ≤ 358) (hj:3 ≤ j)
    (hdeg: (shape4 (toGen F)).b = b) (hidx: (shape4 (toGen F)).j = j)
    (box:InBox (shape4 (toGen F)) ⟨358,155,48⟩) (he:11 ≤ e)
    (sub:Δ ⊆ Γ) (reg: ∀ a ∈ Δ,toGen F ∈ point s a ∧ pderiv 3 (toGen F) ∉ point s a) :
    ((unpaid w s Δ (components (toGen F) (toGen Q))).card:ℝ) ≤
      directRate b j e * regSize b j:=by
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
  refine pay_bins hu (Crit02.reg_rate_pos hb hc j he) inc ?_
  intro P hp L hl ne onP fst bad
  have hx:=hu.of_le hp.le
  obtain ⟨a,ha⟩:=ne
  have hs:pderiv 3 (toGen F) ∉ P:=fun h => (reg a (hl ha)).2 (onP a ha h)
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

theorem derivative_box (F:Row 4) (n:ℕ) :
    InBox (shape (separant^[n] F)) (shape F):=by
  have comp (u:Fin 4 → ℕ) :
      weightedTotalDegree u (separant^[n] F) ≤ weightedTotalDegree u F:=by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (MvPolynomial.weightedTotalDegree_pderiv_le u _ _).trans ih
  have b:=comp 1
  have t:=comp (Pi.single (3:Fin 4) 1)
  rw [MvPolynomial.weightedTotalDegree_one,MvPolynomial.weightedTotalDegree_one] at b
  rw [MvPolynomial.weightedTotalDegree_piSingle,MvPolynomial.weightedTotalDegree_piSingle] at t
  refine ⟨b,?_,t⟩
  rw [← shape4_toGen,← shape4_toGen F]
  change weightedTotalDegree Fin.val (toGen (separant^[n] F)) ≤
    weightedTotalDegree Fin.val (toGen F)
  unfold weightedTotalDegree
  rw [Koala6978.Jet4.Subcase2b.support_toGen,Koala6978.Jet4.Subcase2b.support_toGen]
  exact comp Fin.val

/-- The derivative preceding the first nonvanishing one is a physical
chart on the whole bin. We keep the pair (F, separant F) for the
coefficient image, even when the chart itself has higher derivative index. -/
theorem singular_payment (hm:Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (ir:Irreducible F) (light:TrueWeightLE F 2130706432)
    (hb:0 < b) (hc:b ≤ 358) (hj:3 ≤ j)
    (hg:Irreducible (toGen F)) (ht:0 < (shape4 (toGen F)).t)
    (deg: (shape4 (toGen F)).b = b) (idx: (shape4 (toGen F)).j = j)
    (box:InBox (shape4 (toGen F)) ⟨358,155,48⟩)
    (here: ∀ a ∈ Δ,toGen F ∈ point s a) :
    ((unpaid w s (core s Δ (toGen F)) (components (toGen F) (pderiv 3 (toGen F)))).card:ℝ)
      ≤ singRate b j * singSize b j:=by
  let g:=toGen F
  obtain ⟨sl,pair,_,hu⟩:=Crit02.sing_upper hb hc hj hg ht deg idx
  have rate:= (Crit02.rate_lower hb hc j).2
  have hpos:0 ≤ singRate b j:= (by norm_num: (0:ℝ) ≤ 1069376).trans rate
  refine pay_bins hu hpos (fun _ h => Crit02.on_pair h here) ?_
  intro P hp L hl ne inc fst bad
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
  have up:=hu.of_le hp.le
  rcases (source hm).singular sl wf hg ht hp alt ha hs with cut | ⟨st,sur⟩
  · have htest:=direct_sections (hm.mono hsub) wf alt.irred hp.isPrime
      (alt.dim ha) hf inc rf
    have h:=Crit02.charge hm hb (Nat.succ_pos j) hp.isPrime up (by decide:0 < 2)
      (by norm_num: (0:ℚ) < 4) cut hsub ne inc (fun a h => ⟨inc a h hf,rf a h⟩) htest
    refine h.trans_eq ?_
    unfold singRate Proof06.mult
    push_cast
    ring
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
