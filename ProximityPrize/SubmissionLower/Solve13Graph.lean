import ProximityPrize.SubmissionLower.Solve13Rates

/-! The lower-row graph uses the unpadded index for direct cuts. Only
the integrated locus needs a change of measuring direction. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactSolve13Graph87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Solve13
noncomputable section

open Finset
open P1 (K)
open K1_13 (Row shape Shape InBox TrueWeightLE extend atJet)
open K1_13_6 (GenericField)
open K1_13_7_2 (liftLower lowerFlow eval_liftLower)
open MvPolynomial (pderiv)
open Koala6978.Jet4.Subcase2b (toGen shape4_toGen)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq)
open Koala6978.Jet4.Subcase2bSing (shape_lowerFlow_le trueWeight_lowerFlow)
open Join03
open Part19 (Messages6979)
open Part23 (four Upper delta)
open Proof06 (components mult point)
open Crit02 (plane lowerRate lowerSize Sections lowEdge)
open scoped Classical BigOperators

variable {w:Word} {Γ Δ:Finset K} {s:Messages} {P:Surface}
  {g:Jets} {F:Row 3} {R:Row 4} {b j:ℕ} {B:ℝ}

theorem padded_upper (hb:0 < b) (hj:0 < j) (hu:Upper (plane hb hj) P 2 B) :
    Upper (plane hb (Nat.succ_pos j)) P 2 (4 * delta (plane hb hj) P 2):=by
  rintro a ⟨ha,c,hc⟩
  have grow (m:ℕ) :
      Part23.H (plane hb (Nat.succ_pos j)) P m ≤ Part23.H (plane hb hj) P (2*m):=by
    apply Part23.sliceRank_mono P
    apply four.box_mono GenericField
    change m • (![b,j+1]:Part23.Caps 2) ≤ (2*m) • (![b,j]:Part23.Caps 2)
    intro i
    simp only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_id]
    rw [mul_comm 2 m,mul_assoc]
    apply Nat.mul_le_mul_left
    fin_cases i
    · exact Nat.le_mul_of_pos_left _ (by decide:0 < 2)
    · change j+1 ≤ 2*j
      omega
  have h:a/4 ≤ delta (plane hb hj) P 2:=by
    refine hu.at_delta _ ⟨by positivity,2*c+2,fun n => ?_⟩
    let m:=n/2+1
    have low:n ≤ 2*m:=by unfold m; omega
    have high:2*(m+c) ≤ n+(2*c+2):=by unfold m; omega
    have low' : (n:ℝ) ≤ 2*(m:ℝ):=by exact_mod_cast low
    have low2: (n:ℝ)^2 ≤ (2*(m:ℝ))^2:=pow_le_pow_left₀ (Nat.cast_nonneg _) low' 2
    have hs:= (grow (m+c)).trans (Part23.H_mono (plane hb hj) P high)
    refine le_trans ?_ ((hc m).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hs) (Nat.cast_nonneg _)))
    linarith only [mul_le_mul_of_nonneg_left low2 ha]
  linarith only [h]

/-- Irreducibility over the polynomial coefficient ring is used at
variable two, so no top-degree hypothesis on a lower row is needed. -/
theorem lower_weight (hp:Point Γ s R) (rep:Proof05.Represents g (liftLower F))
    (hd:g ∣ Part21.generic R) {a:K} (hf:atJet F (extend (s a)) = 0)
    (hr:atJet (pderiv 2 F) (extend (s a)) ≠ 0) :
    TrueWeightLE (liftLower F) 2130706432:=by
  have hn:= (Proof06.lower_row hf hr).2.2.2.1
  have hpos:0 < (liftLower F).degreeOf 2:=by
    by_contra! h
    have he: (toGen (liftLower F)).degreeOf 2 = 0:=
      (Proof04.rowMap_deg (liftLower F) 2).trans (Nat.eq_zero_of_le_zero h)
    exact hn (by rw [MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero he]; exact Ideal.zero_mem _)
  have dvd:liftLower F ∣ R:= (Proof04.rowMap_mem rep.irr hpos R).mp
    (Ideal.mem_span_singleton.mpr (rep.dvd.trans hd))
  exact Koala6978.Jet4.Subcase2bAncAux.trueWeight_of_dvd_row4 hp.1 dvd hp.2.2.1

theorem graph_payment (hm:Messages6979 w Γ s) (sub:Δ ⊆ Γ)
    (hp:Point Γ s R) (rep:Proof05.Represents g (liftLower F))
    (hi:Irreducible g) (dvd:g ∣ Part21.generic R)
    (hb:0 < b) (hc:b ≤ 358) (hj:2 ≤ j) (hcj:j ≤ 155)
    (deg: (shape4 g).b = b) (idx: (shape4 g).j = j)
    (here: ∀ a ∈ Δ,atJet F (extend (s a)) = 0)
    (reg: ∀ a ∈ Δ,atJet (pderiv 2 F) (extend (s a)) ≠ 0) :
    ∃ T:Finset Surface,T.card ≤ b*(b+1) ∧
      ((unpaid w s Δ T).card:ℝ) ≤ max 0 (lowerRate b j * lowerSize b j):=by
  rcases Δ.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · exact ⟨∅,by simp,by simp [he,unpaid]⟩
  let f:=toGen (liftLower F)
  let q:=toGen (lowerFlow F)
  have eq:shape4 f = shape4 g:= (shape4_toGen _).trans rep.shape_eq
  have bd: (shape4 f).b = b:= (congrArg Shape.b eq).trans deg
  have jd: (shape4 f).j = j:= (congrArg Shape.j eq).trans idx
  have db:F.totalDegree ≤ b:= (Crit02.lower_shape F).1.ge.trans bd.le
  have dj:K1_13.indexDegree F ≤ j:= (Crit02.lower_shape F).2.ge.trans jd.le
  have qb:InBox (shape4 q) ⟨b,j+1,1⟩:=by
    unfold q
    rw [shape4_toGen]
    exact shape_lowerFlow_le hb hj db dj
  have qbox:q ∈ four.box GenericField ![b,j+1]:=by
    apply four.mem_box.mpr
    intro i
    fin_cases i
    · exact (shape4_b_eq q).symm.le.trans qb.1
    · exact qb.2.1
  have light:=lower_weight hp rep dvd (here a ha) (reg a ha)
  have lightq:=trueWeight_lowerFlow light
  obtain ⟨_,hqa,_,_,hsa,_⟩:=Proof06.lower_row (here a ha) (reg a ha)
  obtain ⟨pair,count,_⟩:= (source hm).lower_row_selection hb hc hj hcj db dj
    (Crit02.represents_prime hi rep) (γ:=a) (here a ha) (reg a ha)
    (Crit02.factorial (g:=q) (s:=s) (a:=a) hqa hsa)
  have r:Ready (liftLower F) (lowerFlow F):=
    ⟨pair,rep.irr,light,fun m h => (lightq m h).trans (by decide)⟩
  have posj:0 < j:=by omega
  have up:=Crit02.pair_upper hb posj pair qbox
  rw [bd,jd] at up
  have hr:3208120 ≤ lowerRate b j:=by
    unfold lowerRate Crit02.lambda
    linarith only [Crit02.qge hb hc j]
  have inc (a:K) (h:a ∈ Δ):Ideal.span {f,q} ≤ point s a:=by
    obtain ⟨hf,hq,_⟩:=Proof06.lower_row (here a h) (reg a h)
    rw [Ideal.span_insert]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hf)
      ((Ideal.span_singleton_le_iff_mem _).mpr hq)
  refine ⟨components f q,count,le_max_of_le_right
    (pay_bins up ((by norm_num: (0:ℝ) ≤ 3208120).trans hr) inc ?_)⟩
  intro P hP L hl ne onP fst bad
  have hx:=up.of_le hP.le
  have bq:InBox (shape4 q) ⟨358,156,48⟩:=
    ⟨qb.1.trans hc,qb.2.1.trans (by change j+1 ≤ 156; omega),qb.2.2.trans (by decide:1 ≤ 48)⟩
  have regq (a:K) (h:a ∈ L):q ∈ point s a ∧ pderiv 3 q ∉ point s a:=by
    obtain ⟨_,h1,_,_,h2,_⟩:=Proof06.lower_row (here a (hl h)) (reg a (hl h))
    exact ⟨h1,h2⟩
  obtain ⟨x,hx'⟩:=ne
  obtain ⟨_,_,h₃,h₂,hs,hq⟩:=Proof06.lower_row (here x (hl hx')) (reg x (hl hx'))
  obtain ⟨one,route⟩:= (source hm).graph pair hP (onP x hx') h₃ hq bq h₂ hs
    (Crit02.factorial (s:=s) (a:=x) (regq x hx').1 (regq x hx').2) hb hc posj
  change (L.card:ℝ) ≤ lowerRate b j * ((mult f q P:ℝ)*delta (plane hb posj) P 2)
  change mult f q P = 1 at one
  rw [one,Nat.cast_one,one_mul]
  rcases route with cut | ⟨sur,_,u,_,_,hsu,st⟩
  · have ht:=graph_sections (hm.mono (hl.trans sub)) hb hj hP.isPrime (pair.dim hP)
      onP ⟨x,hx'⟩ qb regq
    have h:=Crit02.charge hm hb posj hP.isPrime hx (by decide:0 < 1)
      (by norm_num: (0:ℚ) < 4) cut (hl.trans sub) ⟨x,hx'⟩ onP regq ht
    push_cast at h
    simpa only [lowerRate,one_mul] using h
  have inq:q ∈ P:=hP.le (Ideal.subset_span (by simp))
  have stq:=Proof06.transfer_stable hP.isPrime st (fun e => hsu (onP x hx' e)) inq
  have padded:=padded_upper hb posj hx
  have box:InBox (shape (lowerFlow F)) ⟨358,156,48⟩:=by rwa [← shape4_toGen]
  have cost:=stable_bin (hm.mono (hl.trans sub)) hb (by omega:3 ≤ j+1)
    padded r hP lightq inq (Or.inl lightq) box
    (by rw [← shape4_toGen]; exact qb.1) (by rw [← shape4_toGen]; exact qb.2.1)
    sur stq onP (fun a h => (regq a h).2) fst bad
  have bound:=cost.trans (mul_le_mul_of_nonneg_left padded.delta_le (by norm_num))
  exact bound.trans ((show (802030:ℝ)*(4 * delta (plane hb posj) P 2) =
      3208120 * delta (plane hb posj) P 2 by ring).le.trans
    (mul_le_mul_of_nonneg_right hr hx.delta_nonneg))


end
end Koala6979.Solve13
