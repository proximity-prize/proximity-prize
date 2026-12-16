import ProximityPrize.SubmissionLower.Solve15Local

/-! Ordinary curve estimates on the missed boundary of a positive-top
point factor. Solve15AllBoundary handles the remaining locus. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactSolve15Boundary87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Solve15
noncomputable section
open Finset
open P1 (K)
open K1_13 (Row shape extend atJet InBox)
open K1_13_6 (GenericField separant)
open MvPolynomial (weightedTotalDegree pderiv)
open Part23 (Upper delta four)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq)
open Koala6978.Jet4.AlgGeo (cycleLength cycleLength_pos cycleWeight)
open Join03 (Jets Surface Word Messages mark mark_prime)
open Crit01 (ray slices AtLeast Reads boundary)
open Proof06 (components mult)
open scoped Classical

variable {w:Word} {Γ Δ:Finset K} {s:Messages} {C P:Surface}
    {f x:Jets} {b:ℕ} {z:ℝ}

abbrev dir13:Crit01.Positive 1 3:=Crit01.positive (by decide) (by decide)
abbrev ordinarySlices:=slices dir13

theorem polar_ordinary (f:Jets) (c t:ℕ) :
    Crit01.polar 1 3 f c t = ((shape4 f).b:ℝ)*c:=by
  have ax (v w:ℕ):Proof04.axis (0:Fin 2) ![v,w] = (v:ℝ):=rfl
  have ay (v w:ℕ):Proof04.axis (1:Fin 2) ![v,w] = (w:ℝ):=rfl
  unfold Crit01.polar Proof04.pol4 Proof04.combine₄ Crit01.ray
  simp only [Proof04.p₄,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,nsmul_eq_mul,
    ax,ay,Nat.cast_one,Nat.cast_ofNat]
  norm_num
  <;> ring

theorem index_three (f:Jets): (shape4 f).j ≤ 3*(shape4 f).b:=by
  obtain ⟨h,h'⟩:=Proof07.index_range f
  omega

theorem ordinary_box (hb: (shape4 f).b ≤ b) :
    f ∈ four.box GenericField (b • ray 1 3):=by
  apply four.mem_box.mpr
  intro i
  simp only [Pi.smul_apply,nsmul_eq_mul]
  fin_cases i
  · change weightedTotalDegree 1 f ≤ b*1
    rw [mul_one,← shape4_b_eq]
    exact hb
  · change (shape4 f).j ≤ b*3
    have:=index_three f
    omega

theorem mult_one (V:Part23.Slices GenericField Jets) {J:Surface}
    (h:J.IsMinimalPrime C):1 ≤ cycleWeight J C:=by
  letI:=h.isPrime
  apply ENat.natCast_le_natCast.mp
  rw [wt_eq V h,Nat.cast_one]
  exact cycleLength_pos h.le

theorem order_at_curve (hp:C.IsPrime) (hd:dim C = 1) {a:K} (ha:C ≤ mark s a) :
    C < mark s a ∧ AtLeast C (mark s a) 1:=by
  have hm: (mark s a).IsMaximal:=by rw [Crit01.mark_eq]; exact Part26.nativeMark_maximal _
  refine ⟨lt_of_le_of_ne ha ?_,ha,?_⟩
  · intro eq
    rw [eq,dim_closed _ hm] at hd
    omega
  · intro y hy h
    have h' :=closed_cut hp hd hm.isPrime ha hy h
    exact ⟨h',mult_one ordinarySlices h'⟩

theorem ordinary_reads (hb:0 < b) (hi:Irreducible f) (hc: (shape4 f).b ≤ b)
    (reg: ∀ a ∈ Δ,f ∈ mark s a ∧ pderiv 3 f ∉ mark s a) :
    Reads 1 3 (2*b) s Δ:=by
  obtain ⟨F,hF⟩:=Proof05.representative hi
  have h₁:weightedTotalDegree 1 F ≤ b:=by
    rw [MvPolynomial.weightedTotalDegree_one]
    change (shape F).b ≤ b
    rwa [hF.shape_eq]
  have h₂:weightedTotalDegree Fin.val F ≤ 3*b:=by
    rw [← Proof04.rowMap_wt]
    change (shape4 (Part25.nativeRow F)).j ≤ 3*b
    rw [Proof05.row_shape,hF.shape_eq]
    exact (index_three f).trans (Nat.mul_le_mul_left _ hc)
  have h:= (Crit01.direct_recurrence hb (by omega:3 ≤ 3*b) h₁ h₂).read
    (by decide) hb (s:=s) (A:=Δ)
    (fun a ha => Crit01.physical_regular hF (reg a ha).1 (reg a ha).2)
  intro m hm hm'
  have e: (2*b*m) • ray 1 3 = (2*m) • ray b (3*b):=by
    funext i
    simp only [Pi.smul_apply,nsmul_eq_mul]
    fin_cases i <;> simp [ray] <;> ring
  rw [e]
  exact h m hm hm'

def hasExit (f:Jets) (P:Surface):= ∃ k:ℕ,(pderiv 3)^[k] f ∉ P

theorem first_out (hf:f ∈ P) (h:hasExit f P) :
    ∃ n:ℕ,(∀ m ≤ n,(pderiv 3)^[m] f ∈ P) ∧ (pderiv 3)^[n+1] f ∉ P:=by
  unfold hasExit at h
  have hp:0 < Nat.find h:=by
    by_contra! hz
    have he:=Nat.find_spec h
    rw [Nat.eq_zero_of_le_zero hz,Function.iterate_zero_apply] at he
    exact he hf
  refine ⟨Nat.find h - 1,fun m hm => Classical.byContradiction fun hn => Nat.find_min h
    (show m < Nat.find h by omega) hn,?_⟩
  rw [Nat.sub_add_cancel hp]
  exact Nat.find_spec h

theorem drop_total (f:Jets) (i:ℕ) :
    (shape4 ((pderiv 3)^[i] f)).b ≤ (shape4 f).b - i:=by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',shape4_b_eq]
    have hl:=MvPolynomial.weightedTotalDegree_pderiv_le_sub (1:Fin 4 → ℕ) 3
      ((pderiv 3)^[i] f)
    rw [← shape4_b_eq ((pderiv 3)^[i] f),Pi.one_apply] at hl
    exact hl.trans (by omega)

/-- Use the curve's own first nonvanishing partial. The exceptional
separant points cost one ordinary cut on this same curve. -/
theorem ordinary_curve (hm:Part19.Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (hp:C.IsPrime) (hd:dim C = 1) (fin:Upper ordinarySlices C 1 z)
    (hc: (shape4 f).b ≤ b) (hb:0 < b) (hf:f ∈ C) (exitC:hasExit f C)
    (on: ∀ a ∈ Δ,C ≤ mark s a) :
    (Δ.card:ℝ) ≤ (b:ℝ)*(2*Crit01.lam+1)*delta ordinarySlices C 1:=by
  obtain ⟨n,hpre,hout⟩:=first_out hf exitC
  rw [Function.iterate_succ_apply'] at hout
  obtain ⟨g,v,hg,e,hin,_,reg⟩:=Proof06.predecessor hp (hpre n le_rfl) hout
  have ne: (pderiv 3)^[n] f ≠ 0:=by
    intro eq
    exact hout (by rw [eq,map_zero]; exact C.zero_mem)
  have hg' : (shape4 g).b ≤ b:= (Proof05.box_dvd ne (show g ∣ _ from ⟨v,e⟩)).1.trans
    ((drop_total f n).trans ((Nat.sub_le _ _).trans hc))
  let p:=pderiv 3 ((pderiv 3)^[n] f)
  let T:=Δ.filter fun a => p ∈ mark s a
  have st:T ⊆ Δ:=filter_subset _ _
  have sr:Δ \ T ⊆ Δ:=sdiff_subset
  have deg: (shape4 p).b ≤ b:=by
    unfold p
    have hh:=drop_total f (n+1)
    rw [Function.iterate_succ_apply'] at hh
    exact hh.trans ((Nat.sub_le _ _).trans hc)
  have ex: (T.card:ℝ) ≤ (b:ℝ)*delta ordinarySlices C 1:=by
    simpa using Crit01.point_mass dir13 hm (st.trans sub) hp fin (fun _ => 1)
      (fun a ha => (order_at_curve hp hd (on a (st ha))).2) hb hout (ordinary_box deg)
      (fun _ ha => (mem_filter.mp ha).2)
  have read:Reads 1 3 (2*b) s (Δ \ T):=by
    apply ordinary_reads hb hg hg'
    intro a ha
    have ha' :=on a (sr ha)
    exact ⟨ha' hin,(reg _ ha' (fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨sr ha,h⟩))).1⟩
  have pay: ((Δ \ T).card:ℝ) ≤ (↑(2*b:ℕ):ℝ)*Crit01.lam*delta ordinarySlices C 1:=by
    have v:=Crit01.values_of_reads dir13 (hm.mono (sr.trans sub)) read
      (C:=C) (fun a ha => (order_at_curve hp hd (on a (sr ha))).1)
    simpa using Crit01.curve_price dir13 hm (sr.trans sub) hp fin (fun _ => 1)
      (fun a ha => (order_at_curve hp hd (on a (sr ha))).2)
      (Nat.mul_pos (by decide:0 < 2) hb) v
  rw [← Finset.card_sdiff_add_card_eq_card st,Nat.cast_add]
  exact (add_le_add pay ex).trans_eq (by push_cast; ring)

def visible (Γ:Finset K) (s:Messages) (f:Jets):=
  (boundary Γ s f).filter fun a => hasExit f (mark s a)

def vertical (Γ:Finset K) (s:Messages) (f:Jets):=
  Γ.filter fun a => ∀ k:ℕ,(pderiv 3)^[k] f ∈ mark s a

def overMarks (A:Finset K) (s:Messages) (P:Surface):=
  A.filter fun a => P ≤ mark s a

theorem visible_info {a:K} (h:a ∈ visible Γ s f) :
    a ∈ Γ ∧ f ∈ mark s a ∧ pderiv 3 f ∈ mark s a ∧
      (¬ ∃ P ∈ components f (pderiv 3 f),P ≤ mark s a ∧ Crit01.predecessor f P (mark s a)) ∧
      hasExit f (mark s a):=by
  obtain ⟨h,hx⟩:=mem_filter.mp h
  simp only [boundary,mem_filter] at h
  obtain ⟨ha,hf,hs,hp⟩:=h
  exact ⟨ha,hf,hs,hp,hx⟩

theorem ordinary_family (hm:Part19.Messages6979 w Γ s) (hp:P.IsPrime) (hd:dim P = 2)
    (fin:Crit01.FiniteSize dir13 P) (hx:x ∉ P) (hc: (shape4 x).b ≤ b)
    (hi:0 < b) (hf:f ∈ P) (hdeg:0 < (shape4 f).b)
    (sub:Δ ⊆ visible Γ s f) (on: ∀ a ∈ Δ,cut P x ≤ mark s a) :
    (Δ.card:ℝ) ≤ ((shape4 f).b:ℝ)*(2*Crit01.lam+1) * ((b:ℝ)*Crit01.size dir13 P):=by
  let J:=cut P x
  let T:=J.minimalPrimesFinset
  have cover:Δ ⊆ T.biUnion (overMarks Δ s):=by
    intro a ha
    letI:=mark_prime s a
    obtain ⟨C,hc,l⟩:=Ideal.exists_minimalPrimes_le (on a ha)
    exact mem_biUnion.mpr ⟨C,Ideal.mem_minimalPrimesFinset.mpr hc,mem_filter.mpr ⟨ha,l⟩⟩
  obtain ⟨z,hu⟩:=fin
  have up:Upper ordinarySlices J 1 ((b:ℝ)*Crit01.size dir13 P):=by
    have scale (n:ℕ): ∀ u ∈ ordinarySlices.space n,x^1*u ∈ ordinarySlices.space (n+b):=by
      rw [pow_one]
      exact four.shift_box (ordinary_box hc) b le_rfl n
    have h:=Part23.cut_upper (Part23.RegularMod.of_prime hp hx) hi
      (by decide:0 < 1) scale (d:=1) hu.at_delta
    rw [Nat.cast_one,div_one] at h
    exact h
  have hT (C) (hC:C ∈ T):J.IsMinimalPrime C:=Ideal.mem_minimalPrimesFinset.mp hC
  let rate:= ((shape4 f).b:ℝ)*(2*Crit01.lam+1)
  have pos:0 ≤ rate:=by have:=Crit01.lam_pos; unfold rate; positivity
  have bud:=Part23.prime_budget _ _ T hT up
  calc
    _ ≤ ∑ C ∈ T,((overMarks Δ s C).card:ℝ):=by
      exact_mod_cast (show Δ.card ≤ ∑ C ∈ T,(overMarks Δ s C).card from
        (card_le_card cover).trans card_biUnion_le)
    _ ≤ rate * (∑ C ∈ T,(cycleWeight J C:ℝ)*delta ordinarySlices C 1):=by
      rw [mul_sum]
      refine sum_le_sum fun C hC => ?_
      have minC:=hT C hC
      have hfin:=up.of_le minC.le
      have h1: (1:ℝ) ≤ cycleWeight J C:=by exact_mod_cast mult_one ordinarySlices minC
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hfin.delta_nonneg h1) pos)
      rcases (overMarks Δ s C).eq_empty_or_nonempty with e | ⟨a,ha⟩
      · rw [e,card_empty,Nat.cast_zero]
        exact mul_nonneg pos hfin.delta_nonneg
      obtain ⟨ha,hac⟩:=mem_filter.mp ha
      obtain ⟨k,hk⟩:= (visible_info (sub ha)).2.2.2.2
      have hsub:overMarks Δ s C ⊆ Γ:=
        fun _ h => (visible_info (sub (mem_filter.mp h).1)).1
      exact ordinary_curve hm hsub minC.isPrime (curve_dim hp hd hx minC) hfin le_rfl hdeg
        (minC.le (Ideal.mem_sup_left hf)) ⟨k,fun h => hk (hac h)⟩
        (fun _ h => (mem_filter.mp h).2)
    _ ≤ _:=mul_le_mul_of_nonneg_left bud pos

theorem visible_price (hm:Part19.Messages6979 w Γ s) (hi:Irreducible f)
    (box:InBox (shape4 f) ⟨358,155,48⟩) (ht:0 < (shape4 f).t) :
    ((visible Γ s f).card:ℝ) ≤
      (↑((shape4 f).b-1:ℕ):ℝ)*↑((shape4 f).b-2:ℕ)*Crit01.ordinary (shape4 f).b:=by
  let b:= (shape4 f).b
  let A:=visible Γ s f
  let T:=components f (pderiv 3 f)
  have cover:A ⊆ T.biUnion (overMarks A s):=by
    intro a ha
    obtain ⟨_,hf,hs,_⟩:=visible_info ha
    obtain ⟨P,hP,inc⟩:=Crit01.select_pair (mark_prime s a) hf hs
    exact mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨ha,inc⟩⟩
  obtain ⟨pair,bd,jd⟩:= (Crit01.slope hi box ht).pair_derivative hi ht
  have hdeg:0 < b:= (Crit01.slope hi box ht).pos
  let rate:= (b:ℝ)*(2*Crit01.lam+1)*(↑(b-2:ℕ):ℝ)
  have pos:0 ≤ rate:=by have:=Crit01.lam_pos; unfold rate; positivity
  refine (Nat.cast_le.mpr (card_le_card cover)).trans ?_
  refine le_trans (Crit01.pair_bill («X» := (shape4 f).b-1) («Y» := (shape4 f).j-3)
    dir13 pair bd jd (overMarks A s) pos ?_) ?_
  · intro P hp fin hn
    obtain ⟨a,ha⟩:=hn
    obtain ⟨ha,hpa⟩:=mem_filter.mp ha
    have hf:f ∈ P:=hp.le (Ideal.subset_span (by simp))
    have hsep:pderiv 3 f ∈ P:=hp.le (Ideal.subset_span (by simp))
    obtain ⟨k,hk⟩:= (visible_info ha).2.2.2.2
    obtain ⟨n,pre,hx⟩:=first_out hf ⟨k,fun h => hk (hpa h)⟩
    have hn:1 ≤ n:=by
      by_contra! h
      rw [show n = 0 by omega,Function.iterate_succ_apply',Function.iterate_zero_apply] at hx
      exact hx hsep
    let x:= (pderiv 3)^[n+1] f
    have hd: (shape4 x).b ≤ b-2:=
      (drop_total f (n+1)).trans (Nat.sub_le_sub_left (by omega) _)
    have inc (a) (ha:a ∈ overMarks A s P):cut P x ≤ mark s a:=by
      obtain ⟨ha,l⟩:=mem_filter.mp ha
      refine cut_le.mpr ⟨l,?_⟩
      by_contra h
      exact (visible_info ha).2.2.2.1 ⟨P,Ideal.mem_minimalPrimesFinset.mpr hp,l,n,pre,h⟩
    have hb:0 < b-2:=by
      have hh:= (cut_le.mp (inc a (mem_filter.mpr ⟨ha,hpa⟩))).2
      by_contra! hz
      have eq:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        (show x.totalDegree = 0 from Nat.eq_zero_of_le_zero (hd.trans hz))
      have ne:x.coeff 0 ≠ 0:=fun e => hx (show x ∈ P by rw [eq,e,map_zero]; exact P.zero_mem)
      have un:IsUnit x:=by rw [eq]; exact (isUnit_iff_ne_zero.mpr ne).map MvPolynomial.C
      exact (mark_prime s a).ne_top ((mark s a).eq_top_of_isUnit_mem hh un)
    have h1: (1:ℝ) ≤ mult f (pderiv 3 f) P:=by exact_mod_cast pair.positive hp
    have bound:=ordinary_family hm hp.isPrime (pair.dim hp) fin hx hd hb hf hdeg
      (show overMarks A s P ⊆ A from filter_subset _ _) inc
    refine bound.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left fin.nonneg h1) pos)
    exact le_of_eq (by unfold rate b; ring)
  · rw [polar_ordinary]
    exact le_of_eq (by unfold rate b Crit01.ordinary; ring)

theorem missed_of_vertical (hm:Part19.Messages6979 w Γ s) (hi:Irreducible f)
    (box:InBox (shape4 f) ⟨358,155,48⟩) (ht:0 < (shape4 f).t) (hb:2 ≤ (shape4 f).b)
    (proj: ((vertical Γ s f).card:ℝ) ≤
      (3:ℝ)*↑((shape4 f).b-1:ℕ)*Crit01.ordinary (shape4 f).b) :
    ((boundary Γ s f).card:ℝ) ≤ Crit01.topBoundary (shape4 f).b:=by
  have sub:boundary Γ s f ⊆ visible Γ s f ∪ vertical Γ s f:=by
    intro a ha
    by_cases h:hasExit f (mark s a)
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    · simp only [boundary,mem_filter] at ha
      exact mem_union_right _ (mem_filter.mpr ⟨ha.1,
        fun k => Classical.byContradiction fun hn => h ⟨k,hn⟩⟩)
  have h: (boundary Γ s f).card ≤ (visible Γ s f).card + (vertical Γ s f).card:=
    (card_le_card sub).trans (card_union_le _ _)
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add (visible_price hm hi box ht) proj).trans_eq ?_
  rw [Crit01.topBoundary,Nat.cast_sub hb,Nat.cast_sub (show 1 ≤ (shape4 f).b by omega)]
  push_cast
  ring

end
end Koala6979.Solve15
