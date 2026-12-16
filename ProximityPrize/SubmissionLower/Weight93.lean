import ProximityPrize.SubmissionLower.Solve15AllBoundary
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactWeight93 : ContactRegime87 := {tier := 0}

namespace Koala6979.Solve15
noncomputable section
open Finset
open P1 (K)
open K1_13 (Row shape extend atJet InBox)
open K1_13_6 (GenericField separant partialFlow)
open Part25 (nativeRow)
open MvPolynomial (weightedTotalDegree pderiv)
open Part23 (Upper delta four)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq one_le_totalDegree_of_irreducible)
open Koala6978.Jet4.AlgGeo (cycleWeight)
open Join03 (Jets Surface Word Messages mark mark_prime)
open Crit01 (ray slices AtLeast Reads boundary)
open Proof06 (components mult)
open scoped Classical

variable {w:Word} {Γ Δ:Finset K} {s:Messages} {C P:Surface}
    {f g x:Jets} {b:ℕ} {z:ℝ} {F:Row 4}


open Part25 (NativeJets)
open MvPolynomial
open K1_13 (Geom embed)
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p

theorem stepIndex93 (F:Row 4) : (shape (partialFlow F)).j ≤ (shape F).j+1:=by
  have hw: ∀ m ∈ F.support,(F.coeff m).natDegree ≤
      F.support.sup (fun x => (F.coeff x).natDegree):=
    fun _ hm => Finset.le_sup (f:=fun x => (F.coeff x).natDegree) hm
  exact (Koala6978.Jet4.Subcase2bAncAux.partialFlow_xdeg_props
    (P:=F) (B:=F.totalDegree) (J:=(shape F).j) le_rfl le_rfl hw).2.1

theorem sepIndex93 (F:Row 4) (i:Fin 4) : (shape (pderiv i F)).j ≤ (shape F).j:=by
  change K1_13.indexDegree _ ≤ K1_13.indexDegree _
  rw [K1_13_1.indexDegree_eq,K1_13_1.indexDegree_eq]
  exact weightedTotalDegree_pderiv_le Fin.val i F

theorem iterIndex93 (f:Jets) (n:ℕ) :
    (shape4 ((pderiv 3)^[n] f)).j ≤ (shape4 f).j:=by
  induction n with
  | zero=>exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (weightedTotalDegree_pderiv_le Fin.val 3 _).trans ih

theorem chart_or_section93 (hp:P.IsPrime) (hf:nativeRow F ∈ P) (hn:F ≠ 0)
    (hd:F.totalDegree ≤ b) (cap:b ≤ 358) (lim:(shape F).j≤155) :
    (∃ x:NativeJets,(shape4 x).b ≤ b ∧ (shape4 x).j ≤ 158 ∧ x ∉ P ∧ allMarks P x) ∨
    ∃ x:NativeJets,(shape4 x).b ≤ b ∧ (shape4 x).j ≤ 158 ∧ x ∈ P ∧ pderiv 3 x ∉ P:=by
  let E (n:ℕ):= ∃ L:Row 4,nativeRow L ∈ P ∧ L ≠ 0 ∧ (shape L).j ≤ 155 ∧ L.totalDegree = n
  have ex: ∃ n,E n:= ⟨_,F,hf,hn,lim,rfl⟩
  obtain ⟨L,hl,hne,sm,eq⟩:=Nat.find_spec ex
  have dl:=eq.le.trans ((Nat.find_min' ex (show E F.totalDegree from
    ⟨F,hf,hn,lim,rfl⟩)).trans hd)
  have nonzero:L.totalDegree ≠ 0:=by
    intro hz
    have e: (nativeRow L).totalDegree = 0:=by
      change (shape4 (nativeRow L)).b = 0
      rw [Proof05.row_shape]
      exact hz
    have ec:=totalDegree_eq_zero_iff_eq_C.mp e
    have hc: (nativeRow L).coeff 0 ≠ 0:=
      fun h => Proof05.row_nonzero hne (ec.trans (by rw [h,map_zero]))
    have unit:IsUnit (nativeRow L):=by
      rw [ec]
      exact (isUnit_iff_ne_zero.mpr hc).map C
    exact hp.ne_top (P.eq_top_of_isUnit_mem hl unit)
  have least (i:Fin 4) (hm:nativeRow (pderiv i L) ∈ P):L.degreeOf i = 0:=by
    apply missing_var (dl.trans cap)
    by_contra bad
    have l:=Nat.find_min' ex (show E (pderiv i L).totalDegree from ⟨_,hm,bad,(sepIndex93 _ _).trans sm,rfl⟩)
    have u:=weightedTotalDegree_pderiv_le_sub (1:Fin 4 → ℕ) i L
    rw [weightedTotalDegree_one,weightedTotalDegree_one,Pi.one_apply] at u
    omega
  by_contra bad
  have close (U:Row 4) (hu:nativeRow U ∈ P) (du:U.totalDegree ≤ b) (iu:(shape U).j≤158) :
      nativeRow (pderiv 3 U) ∈ P:=by
    rw [show nativeRow (pderiv 3 U) = pderiv 3 (nativeRow U) from Proof05.row_sep U]
    exact Classical.byContradiction fun h => bad (Or.inr
      ⟨nativeRow U,by rw [Proof05.row_shape]; exact du,by rw [Proof05.row_shape];exact iu,hu,h⟩)
  have step (U:Row 4) (hu:nativeRow U ∈ P) (du:U.totalDegree ≤ b)
      (iu:(shape U).j≤157) (absent:U.degreeOf 3 = 0):nativeRow (partialFlow U) ∈ P:=by
    by_contra out
    apply bad
    left
    refine ⟨nativeRow (partialFlow U),by rw [Proof05.row_shape]; exact flow_degree du,
        by rw [Proof05.row_shape]; exact (stepIndex93 U).trans (by omega),out,?_⟩
    exact fun S h => Proof05.row_mem.mpr (Proof05.lower_flow_at absent (Proof05.row_mem.mp (h hu)))
  have i₁:=stepIndex93 L
  have i₂:=stepIndex93 (partialFlow L)
  have i₃:=stepIndex93 (partialFlow (partialFlow L))
  have e₃:=least 3 (close L hl dl (by omega))
  have h₁:=step L hl dl (by omega) e₃
  have d₁:=flow_degree dl
  have e₂:=least 2 (flow_pull (F:=L) 2 e₃ (close _ h₁ d₁ (by omega)))
  have z₃:=flow_zero (F:=L) 2 (dl.trans cap) e₃ e₂
  have h₂:=step _ h₁ d₁ (by omega) z₃
  have d₂:=flow_degree d₁
  have e₁:=least 1 (flow_pull (F:=L) 1 e₂
    (flow_pull (F:=partialFlow L) 2 z₃ (close _ h₂ d₂ (by omega))))
  have z₂:=flow_zero (F:=L) 1 (dl.trans cap) e₂ e₁
  have zz:=flow_zero (F:=partialFlow L) 2 (d₁.trans cap) z₃ z₂
  have h₃:=step _ h₂ d₂ (by omega) zz
  have e₀:=least 0 (flow_pull (F:=L) 0 e₁ (flow_pull (F:=partialFlow L) 1 z₂
    (flow_pull (F:=partialFlow (partialFlow L)) 2 zz (close _ h₃ (flow_degree d₂) (by omega)))))
  have zero (i:Fin 4):L.degreeOf i = 0:=by
    fin_cases i
    · exact e₀
    · exact e₁
    · exact e₂
    · exact e₃
  apply nonzero
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro m hm
  have e:m = 0:=by
    ext i
    exact Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp (zero i).le m hm)
  simp [e]

abbrev dir93:Crit01.Positive 358 158:=Crit01.positive (by decide) (by decide)
abbrev kind93:=slices dir93

theorem box93 (hb: (shape4 f).b ≤ 358) (hj:(shape4 f).j ≤ 158) :
    f ∈ four.box GenericField (1 • ray 358 158):=by
  rw [one_smul]
  apply four.mem_box.mpr
  intro i
  fin_cases i
  · exact (shape4_b_eq f).ge.trans hb
  · exact hj

theorem read93 (hi:Irreducible f) (hc: (shape4 f).b ≤ 358) (hj:(shape4 f).j≤158)
    (reg: ∀ a ∈ Δ,f ∈ mark s a ∧ pderiv 3 f ∉ mark s a) :
    Reads 358 158 2 s Δ:=by
  obtain ⟨F,hF⟩:=Proof05.representative hi
  have h₁:weightedTotalDegree 1 F ≤ 358:=by
    rw [MvPolynomial.weightedTotalDegree_one]
    change (shape F).b ≤ 358
    rwa [hF.shape_eq]
  have h₂:weightedTotalDegree Fin.val F ≤ 158:=by
    rw [← Proof04.rowMap_wt]
    change (shape4 (Part25.nativeRow F)).j ≤ 158
    rwa [Proof05.row_shape,hF.shape_eq]
  exact (Crit01.direct_recurrence (by decide:0<358) (by decide:3≤158) h₁ h₂).read
    (by decide) (by decide) (s:=s) (A:=Δ)
    (fun a ha => Crit01.physical_regular hF (reg a ha).1 (reg a ha).2)

theorem curve93 (hm:Part19.Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (hp:C.IsPrime) (hd:dim C = 1) (fin:Upper kind93 C 1 z)
    (hc: (shape4 f).b ≤ 358) (hj:(shape4 f).j≤158) (hf:f ∈ C) (exitC:hasExit f C)
    (on: ∀ a ∈ Δ,C ≤ mark s a) :
    (Δ.card:ℝ) ≤ (2*Crit01.lam+1)*delta kind93 C 1:=by
  obtain ⟨n,hpre,hout⟩:=first_out hf exitC
  rw [Function.iterate_succ_apply'] at hout
  obtain ⟨g,v,hg,e,hin,_,reg⟩:=Proof06.predecessor hp (hpre n le_rfl) hout
  have ne: (pderiv 3)^[n] f ≠ 0:=by
    intro eq
    exact hout (by rw [eq,map_zero]; exact C.zero_mem)
  have hg' : (shape4 g).b ≤ 358:= (Proof05.box_dvd ne (show g ∣ _ from ⟨v,e⟩)).1.trans
    ((drop_total f n).trans ((Nat.sub_le _ _).trans hc))
  have hgJ:(shape4 g).j ≤ 158:= (Proof05.box_dvd ne (show g ∣ _ from ⟨v,e⟩)).2.1.trans
    ((iterIndex93 f n).trans hj)
  let p:=pderiv 3 ((pderiv 3)^[n] f)
  let T:=Δ.filter fun a => p ∈ mark s a
  have st:T ⊆ Δ:=filter_subset _ _
  have sr:Δ \ T ⊆ Δ:=sdiff_subset
  have deg: (shape4 p).b ≤ 358:=by
    unfold p
    have hh:=drop_total f (n+1)
    rw [Function.iterate_succ_apply'] at hh
    exact hh.trans ((Nat.sub_le _ _).trans hc)
  have dj:(shape4 p).j ≤ 158:=
    (weightedTotalDegree_pderiv_le Fin.val 3 _).trans ((iterIndex93 f n).trans hj)
  have ex: (T.card:ℝ) ≤ delta kind93 C 1:=by
    simpa using Crit01.point_mass dir93 hm (st.trans sub) hp fin (fun _ => 1)
      (fun a ha => (order_at_curve hp hd (on a (st ha))).2) (by decide:0<1) hout (box93 deg dj)
      (fun _ ha => (mem_filter.mp ha).2)
  have read:Reads 358 158 2 s (Δ \ T):=by
    apply read93 hg hg' hgJ
    intro a ha
    have ha' :=on a (sr ha)
    exact ⟨ha' hin,(reg _ ha' (fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨sr ha,h⟩))).1⟩
  have pay: ((Δ \ T).card:ℝ) ≤ (2:ℝ)*Crit01.lam*delta kind93 C 1:=by
    have v:=Crit01.values_of_reads dir93 (hm.mono (sr.trans sub)) read
      (C:=C) (fun a ha => (order_at_curve hp hd (on a (sr ha))).1)
    simpa using Crit01.curve_price dir93 hm (sr.trans sub) hp fin (fun _ => 1)
      (fun a ha => (order_at_curve hp hd (on a (sr ha))).2)
      (by decide:0 < 2) v
  rw [← Finset.card_sdiff_add_card_eq_card st,Nat.cast_add]
  exact (add_le_add pay ex).trans_eq (by push_cast; ring)

theorem alternative93 (hp:P.IsPrime) (hf:f ∈ P) (hi:Irreducible f)
    (cap: (shape4 f).b ≤ 358) (lim:(shape4 f).j≤155) :
    (∃ x:Jets,(shape4 x).b ≤ (shape4 f).b ∧ (shape4 x).j ≤ 158 ∧ x ∉ P ∧ allMarks P x) ∨
    ∃ x:Jets,(shape4 x).b ≤ (shape4 f).b ∧ (shape4 x).j ≤ 158 ∧ x ∈ P ∧ pderiv 3 x ∉ P:=by
  obtain ⟨F,hF⟩:=Proof05.representative hi
  exact chart_or_section93 hp (hF.mem hf) hF.irr.ne_zero
    (show (shape F).b ≤ (shape4 f).b by rw [hF.shape_eq]) cap (by rwa [hF.shape_eq])

theorem all_curve93 (hm:Part19.Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (hp:C.IsPrime) (hd:dim C = 1) (fin:Upper kind93 C 1 z)
    (hi:Irreducible f) (cap: (shape4 f).b ≤ 358) (lim:(shape4 f).j≤155) (hf:f ∈ C)
    (on: ∀ a ∈ Δ,C ≤ mark s a) :
    (Δ.card:ℝ) ≤ (2*Crit01.lam+1)*delta kind93 C 1:=by
  have hb:0 < (shape4 f).b:=one_le_totalDegree_of_irreducible hi
  rcases alternative93 hp hf hi cap lim with ⟨x,hx,hj,out,h⟩ | ⟨x,hx,hj,mem,reg⟩
  · have hit (a) (ha:a ∈ Δ):x ∈ mark s a:=h _ (on a ha)
    have hcard: (Δ.card:ℝ) ≤ delta kind93 C 1:=by
      simpa using Crit01.point_mass dir93 hm sub hp fin (fun _ => 1)
        (fun a ha => (order_at_curve hp hd (on a ha)).2) (by decide:0<1) out (box93 (hx.trans (cap.trans (by decide))) hj) hit
    rw [←one_mul (delta _ C 1)] at hcard
    exact hcard.trans (mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*Crit01.lam+1 by linarith only [Crit01.lam_pos]) fin.delta_nonneg)
  · exact curve93 hm sub hp hd fin (hx.trans (cap.trans (by decide))) hj mem ⟨1,reg⟩ on

theorem all_family93 (hm:Part19.Messages6979 w Γ s) (hp:P.IsPrime) (hd:dim P = 2)
    (fin:Crit01.FiniteSize dir93 P) (hx:x ∉ P) (hc: (shape4 x).b ≤ 358)
    (hj:(shape4 x).j≤158) (hf:f ∈ P) (irr:Irreducible f) (cap: (shape4 f).b ≤ 358) (lim:(shape4 f).j≤155)
    (sub:Δ ⊆ Γ) (on: ∀ a ∈ Δ,cut P x ≤ mark s a) :
    (Δ.card:ℝ) ≤ (2*Crit01.lam+1) * (Crit01.size dir93 P):=by
  let J:=cut P x
  let T:=J.minimalPrimesFinset
  have cover:Δ ⊆ T.biUnion (overMarks Δ s):=by
    intro a ha
    letI:=mark_prime s a
    obtain ⟨C,hc,l⟩:=Ideal.exists_minimalPrimes_le (on a ha)
    exact mem_biUnion.mpr ⟨C,Ideal.mem_minimalPrimesFinset.mpr hc,mem_filter.mpr ⟨ha,l⟩⟩
  obtain ⟨z,hu⟩:=fin
  have up:Upper kind93 J 1 (Crit01.size dir93 P):=by
    have scale (n:ℕ): ∀ u ∈ kind93.space n,x^1*u ∈ kind93.space (n+1):=by
      rw [pow_one]
      exact four.shift_box (box93 hc hj) 1 le_rfl n
    have h:=Part23.cut_upper (Part23.RegularMod.of_prime hp hx) (by decide:0<1)
      (by decide:0 < 1) scale (d:=1) hu.at_delta
    simp only [Nat.cast_one,div_one,one_mul] at h
    exact h
  have hT (C) (hC:C ∈ T):J.IsMinimalPrime C:=Ideal.mem_minimalPrimesFinset.mp hC
  let rate:= (2*Crit01.lam+1)
  have pos:0 ≤ rate:=by have:=Crit01.lam_pos; unfold rate; positivity
  have bud:=Part23.prime_budget _ _ T hT up
  calc
    _ ≤ ∑ C ∈ T,((overMarks Δ s C).card:ℝ):=by
      exact_mod_cast (show Δ.card ≤ ∑ C ∈ T,(overMarks Δ s C).card from
        (card_le_card cover).trans card_biUnion_le)
    _ ≤ rate * (∑ C ∈ T,(cycleWeight J C:ℝ)*delta kind93 C 1):=by
      rw [mul_sum]
      refine sum_le_sum fun C hC => ?_
      have minC:=hT C hC
      have hfin:=up.of_le minC.le
      have h1: (1:ℝ) ≤ cycleWeight J C:=by exact_mod_cast mult_one kind93 minC
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hfin.delta_nonneg h1) pos)
      exact all_curve93 hm ((filter_subset _ _).trans sub) minC.isPrime
        (curve_dim hp hd hx minC) hfin irr cap lim (minC.le (Ideal.mem_sup_left hf))
        (fun _ h => (mem_filter.mp h).2)
    _ ≤ _:=mul_le_mul_of_nonneg_left bud pos


end
end Koala6979.Solve15
