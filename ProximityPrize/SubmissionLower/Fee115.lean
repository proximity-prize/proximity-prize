import ProximityPrize.SubmissionLower.LiftSmall134
import ProximityPrize.SubmissionLower.Offer134
import ProximityPrize.SubmissionLower.LiftBig92
import ProximityPrize.SubmissionLower.Offer133_9
import ProximityPrize.SubmissionLower.Offer133_10
import ProximityPrize.SubmissionLower.Offer133_11
import ProximityPrize.SubmissionLower.Offer133_12
import ProximityPrize.SubmissionLower.Offer133_13
import ProximityPrize.SubmissionLower.Offer133_14
import ProximityPrize.SubmissionLower.Offer133_15
import ProximityPrize.SubmissionLower.Prep115
import ProximityPrize.SubmissionLower.Price80
namespace Band78A1.Early80
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false


noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A1.Helper5
  (helperBank helperReserve helperCutoff helper_rect_nonzero helper_rect_not_two helper_cutoff_fit
   helper_rect_common_caps)
open Koala6978.Band78A1.WideData
  (count bank freeShape reserve copies helperIdx free_checked cutoff cutoff_fit copies_fit
   terminalShape reserve_small introIndices free_ode_guard free_seed_small reserve_pos contentLimit)
open Koala6978.Band78A1.Wide (TerminalPass SurfacePass terminal_failure)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6978.Band2429.ExactRank
open K1 (I K p)
open K1_14 (L Shape Jet Seeds FX jetAt seedHasse atX graphEval)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL poleProduct)
open K1_14_2 (Ambient toJet jetMarkHom OnJet ODE fixedAt)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn Fits mass mass_mono sectionDegree
  sum_union_le ordinateIncl ODECaps CutCover weight dot emptyCut joinCuts joinCuts_cost sum_dot)
open K1_14_2_2_2 (ordinaryBudget ordinate_eq length_le_mass)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points
  Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P0_10R_1 (seed_projection)
open HelperPrefix (timesShape)
open MainPrefixSource (hasse_at_mark)
open Far6969RescueGeometry (Model Family word OnMark OnSurface contact_at_mark zero_of_contact
  label_injective proper_cut)
open HighCore82258_3 (envelope_caps)
open DifferentialContact (Native)
open PrefixRows (Common Prepared)
open P1_7_4 (ODEGuard Mass massQ massQ_mono dotQ dotQ_mono_mass dotQ_mono_weight dotQ_scale_add
  pairedCap running weightedBill bill_bound bill_bound_with_final final_credit_nonneg
  degreeVector introJump introWeight)
open P1_7_4_1 (SectionGeometry IntroFactors factorDegree factorMass factorMass_mono factorTariff
  weightedDegree tariff_step ordinary_charge residual_tariff collect proper_cover own_J_le_B
  own_caps retained_mass Stripped initial_factors strip irreducible_cut terminal_piece)
open P1_7_4_3 (mix)
open Research6970.Height2313.Lower6960.Prefix6969Rates (curveMarks mem_curveMarks)
open scoped Classical BigOperators
open Koala6978.Band78A1.WideShrink


open Band78A1.C10
open K1_14_3_2 (ProperPair)
open K1_14_2_2_2 (residualBudget)
open P0_10R_1 (section_bound component_height)

open K1_14_2_2_4 (pairCap)
open P1_7_4_1 (caps_iff)
open K1_14_2_2_2_1 (divisor_caps)

variable {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt}

open Gate88
def dotAt106 (s:Shape) (v:Vec) : ℕ :=
  s.U*v 0+(s.B-s.J)*v 1+s.J*v 2
theorem dotAt106_eq (s:Shape) (v:Vec) :
    dotAt106 s v = dot (weight s 0) v := by
  simp [dotAt106,dot,Fin.sum_univ_four,weight,add_assoc]
private theorem fit106 (s t:Shape) (x:t.B-t.J ≤ s.B-s.J) (y:t.J≤s.J) (z:t.U≤s.U) (b:t.B≤s.B) (a h:ℕ) :
    dom (normalFee t a h) (normalFee s a h) := by
  intro k
  fin_cases k
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (a+1) z) (le_refl (h*0))) (le_refl 0)
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (a+1) x) (Nat.mul_le_mul_left h z)) (le_refl 0)
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (a+1) y) (le_refl (h*0))) z
  · exact Nat.add_le_add (Nat.add_le_add (le_refl ((a+1)*0)) (Nat.mul_le_mul_left h y)) b

open Aux114
namespace Quotes115
structure Scheme where
  r : Rule
  j : Fin 25
  z : ℕ
  alpha : ℕ
  cost : ℕ

structure Scheme.Proved (q:Scheme) : Prop where
  reg : Registered q.r
  valid : Valid q.r q.j q.z
  route : (q.j=19 ∧ q.r.n=1) ∨ (Layer89.boost q.j ∧ 0 < q.j.val ∧ 2≤(helperIdx q.j).val ∧
    reserve q.j+1=copies q.j*q.r.n)
  tariff : q.r.w=⟨20*q.alpha,73,20⟩ ∧ q.r.N=20*q.cost
  tiny : q.r.w.x*tiny88 0 + q.r.w.y*tiny88 1 + q.r.w.z*tiny88 2 ≤ q.r.N

def q0 : Scheme := ⟨v0_rule,19,155933,90,162620⟩
theorem ok0 : q0.Proved := by
  refine ⟨v0_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · left;decide +kernel

def q1 : Scheme := ⟨v1_rule,19,213080,145,224008⟩
theorem ok1 : q1.Proved := by
  refine ⟨v1_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · left;decide +kernel

def q2 : Scheme := ⟨v2_rule,19,366861,120,375380⟩
theorem ok2 : q2.Proved := by
  refine ⟨v2_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · left;decide +kernel

def q3 : Scheme := ⟨v3_rule,19,458631,90,466200⟩
theorem ok3 : q3.Proved := by
  refine ⟨v3_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · left;decide +kernel

def q4 : Scheme := ⟨v4_rule,19,514952,120,524669⟩
theorem ok4 : q4.Proved := by
  refine ⟨v4_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · left;decide +kernel

def q5 : Scheme := ⟨v5_rule,20,82679,165,90422⟩
theorem ok5 : q5.Proved := by
  refine ⟨v5_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · right;decide +kernel

def q6 : Scheme := ⟨v6_rule,21,66480,90,72186⟩
theorem ok6 : q6.Proved := by
  refine ⟨v6_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · right;decide +kernel

def q7 : Scheme := ⟨v7_rule,21,73191,120,79299⟩
theorem ok7 : q7.Proved := by
  refine ⟨v7_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · right;decide +kernel

def q8 : Scheme := ⟨v8_rule,23,55643,65,60023⟩
theorem ok8 : q8.Proved := by
  refine ⟨v8_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · right;decide +kernel



def q9 : Scheme := ⟨v9_rule,19,581169,136,590812⟩
theorem ok9 : q9.Proved := by
  refine ⟨v9_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · left;decide +kernel

def q10 : Scheme := ⟨v10_rule,19,543022,136,552665⟩
theorem ok10 : q10.Proved := by
  refine ⟨v10_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · left;decide +kernel

def q11 : Scheme := ⟨v11_rule,19,443167,66,449174⟩
theorem ok11 : q11.Proved := by
  refine ⟨v11_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · left;decide +kernel

def q12 : Scheme := ⟨v12_rule,19,421076,66,426798⟩
theorem ok12 : q12.Proved := by
  refine ⟨v12_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · left;decide +kernel

def q13 : Scheme := ⟨v13_rule,19,470182,103,478617⟩
theorem ok13 : q13.Proved := by
  refine ⟨v13_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · left;decide +kernel

def q14 : Scheme := ⟨v14_rule,19,481582,66,487834⟩
theorem ok14 : q14.Proved := by
  refine ⟨v14_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · left;decide +kernel

def q15 : Scheme := ⟨v15_rule,19,503004,103,511320⟩
theorem ok15 : q15.Proved := by
  refine ⟨v15_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · left;decide +kernel


def q16 : Scheme := ⟨v16_rule,19,311452,66,317375⟩
theorem ok16 : q16.Proved := by
  refine ⟨v16_registered,?_,?_,⟨rfl,rfl⟩,by decide +kernel⟩
  · constructor <;> decide +kernel
  · left;decide +kernel

def cheap : List Scheme := [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16]
theorem cheap_ok (q:Scheme) (h:q ∈ cheap) : q.Proved:=by
  simp only [cheap,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16

def insideShape (s t:Shape):Bool:=
  Nat.ble s.B t.B && Nat.ble s.J t.J && Nat.ble s.U t.U

theorem included {s t:Shape} (h:insideShape s t=true) : Included s t:=by
  simp only [insideShape,Bool.and_eq_true,Nat.ble_eq] at h
  intro i
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2

def bill (t s:Shape) (cap:Vec) (a:ℕ):Bool:=
  Nat.ble t.J s.J && Nat.ble (t.B-t.J) (s.B-s.J) && Nat.ble t.U s.U && Nat.ble (dotAt106 t cap) a

def early (prof:Profile) (idx:Fin 25) (s:Shape) (cap:Vec) (a:ℕ) (q:Scheme):Bool:=
  bill (freeShape 19) s cap a &&
  (if idx=0 then (insideShape (prof.movingShape 0) base88 && insideShape base88 q.r.t) ||
    (insideShape (prof.movingShape 0) baseBig92 && insideShape baseBig92 q.r.t) ||
    (insideShape (prof.movingShape 0) baseSmall134 && insideShape baseSmall134 q.r.t)
    else bill (freeShape idx) s cap a && insideShape (freeShape 0) (freeShape idx) &&
      insideShape (freeShape idx) q.r.t)

def amountCap (s:Shape) (cap:Vec) (q:Scheme):ℕ:=
  q.cost*s.J+(s.U-s.J*q.alpha)*cap 0+((20*(s.B-s.J)-73*s.J)*cap 1)/20

def applies (prof:Profile) (idx:Fin 25) (i:ℕ) (s:Shape) (cap:Vec) (a:ℕ) (q:Scheme):Bool:=
  Nat.ble (cap 2) q.z && Nat.ble (amountCap s cap q) a &&
  bill q.r.b s cap a &&
  (if q.j=19 then early prof idx s cap a q else
    Nat.ble q.j.val i && decide (prof.usesTier (helperIdx q.j)) && insideShape (prof.helperShape (helperIdx q.j)) q.r.t)

def handles (prof:Profile) (idx:Fin 25) (i:ℕ) (s:Shape) (cap:Vec) (a:ℕ):Bool:=
  (Nat.ble (dotAt106 s cap) a || cheap.any (applies prof idx i s cap a)) ||
    (Nat.ble 132303136 a && Nat.ble s.U 24228 && Nat.ble (s.B-s.J) 632 && Nat.ble s.J 178 &&
      decide (idx ∉ ([1,3,4]:List (Fin 25))))

private theorem num (x y z u b j a n xTop yTop:ℕ)
    (hx:x≤xTop) (hy:y≤yTop) (hw:20*a*x+73*y+20*z≤20*n) :
    u*x+b*y+j*z≤n*j+(u-j*a)*xTop+((20*b-73*j)*yTop)/20:=by
  have E:=Nat.mul_le_mul_right (u-j*a) hx
  have F:=Nat.mul_le_mul_right (20*b-73*j) hy
  have C:=Nat.mul_le_mul_right x (by omega : u ≤ (u-j*a)+j*a)
  have D:=Nat.mul_le_mul_right y (by omega : 20*b ≤ (20*b-73*j)+73*j)
  have H:=Nat.mul_le_mul_right j hw
  have gt:20*(u*x+b*y+j*z)≤20*(n*j+(u-j*a)*xTop)+(20*b-73*j)*yTop := by
    linarith only [E,F,C,D,H]
  omega

structure Scene (Xr:Root R) (I:Ideal Ambient) (idx:Fin 25) (i:ℕ) : Prop where
  ctx : Context M F D
  root : I∈rootSet Xr.ini
  du : dual I
  trace : idx≠0 → Through (free R) Xr.factors idx I
  live : I∈Xr.ini.live i
  hi : i<25
  grouped : idx ∉ ([1,3,4]:List (Fin 25)) →
    24228*sectionDegree I 0 +632*sectionDegree I 1 +178*sectionDegree I 2 ≤ 132303136

theorem earlier {I:Ideal Ambient} (ini:Initial R) {j i:ℕ} (ji : j ≤ i) (hi:i<25)
    (live:I∈ini.live i):I∈ini.live j:=by
  induction i,ji using Nat.le_induction with
  | base => exact live
  | succ k _ ih => exact ih (by omega) (ini.next_sub (by omega : k<25) live)

structure Certified (prof:Profile) (idx:Fin 25) (i:ℕ) (s:Shape) (cap W:Vec) (a h:ℕ):Prop where
  rate : Band.near.RateOK a h
  small : a<K1.p
  pay : dom (normalFee s a h) W
  valid : handles prof idx i s cap a=true

theorem receive {Xr:Root R} {I:Ideal Ambient} {idx:Fin 25} {i:ℕ} (sc:Scene Xr I idx i)
    {s:Shape} {cap W:Vec} {a h:ℕ} (ok:Certified prof idx i s cap W a h)
    (fit:dom (sectionDegree I) cap) (jb:s.J≤s.B) (cut:Cut88 R I s) :
    (atParent R I).card ≤ dot W (sectionDegree I):=by
  have act:=(Xr.live sc.root).1
  have paid {t:Shape} (billok:bill t s cap a=true) (bl:t.J≤t.B) (ct:Cut88 R I t) :
      (atParent R I).card ≤ dot W (sectionDegree I):=by
    simp only [bill,Bool.and_eq_true,Nat.ble_eq] at billok
    have hu:=billok.1.2
    have hj:=billok.1.1.1
    have hb:=billok.1.1.2
    have pd:dom (normalFee t a h) W:=fun k=>
      (fit106 s t hb hj hu (by omega) a h k).trans (ok.pay k)
    rw [dotAt106_eq] at billok
    exact rate_pay (R:=R) (I:=I) (W:=W) (a:=a) (h:=h) (s:=t) (cap:=cap)
      ⟨ok.rate,ok.small,billok.2,pd⟩ sc.ctx.hi act fit bl ct
  have choice:=ok.valid
  simp only [handles,Bool.or_eq_true,Nat.ble_eq,List.any_eq_true] at choice
  rcases choice with basic|extra
  case inr =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq] at extra
    obtain ⟨⟨⟨⟨lower,x⟩,y⟩,z⟩,ix⟩:=extra
    have bill : dotAt106 s (sectionDegree I) ≤ a :=
      le_trans (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_right _ x) (Nat.mul_le_mul_right _ y)) (Nat.mul_le_mul_right _ z))
        ((sc.grouped ix).trans lower)
    rw [dotAt106_eq] at bill
    exact rate_pay (R:=R) (I:=I) (W:=W) (a:=a) (h:=h) (s:=s) (cap:=sectionDegree I)
      ⟨ok.rate,ok.small,bill,ok.pay⟩ sc.ctx.hi act (fun _=>le_rfl) jb cut
  rcases basic with plain|⟨q,hq,on⟩
  · rw [dotAt106_eq] at plain
    exact rate_pay (R:=R) (I:=I) (W:=W) (a:=a) (h:=h) (s:=s) (cap:=cap)
      ⟨ok.rate,ok.small,plain,ok.pay⟩ sc.ctx.hi act fit jb cut
  have pr:=cheap_ok q hq
  simp only [applies,Bool.and_eq_true,Nat.ble_eq] at on
  obtain ⟨⟨⟨hz,fee⟩,small⟩,ready⟩:=on
  have hz':sectionDegree I 2 ≤q.z:=(fit 2).trans hz
  have result (amt:amount q.r.w I≤q.r.N):
      (atParent R I).card ≤ dot W (sectionDegree I):=by
    rw [pr.tariff.1,pr.tariff.2] at amt
    have price : dot (weight s 0) (sectionDegree I)≤a:=by
      rw [←dotAt106_eq]
      exact (num _ _ _ _ _ _ _ _ _ _ (fit 0) (fit 1) amt).trans fee
    exact rate_pay (R:=R) (I:=I) (W:=W) (a:=a) (h:=h) (s:=s) (cap:=sectionDegree I)
      ⟨ok.rate,ok.small,price,ok.pay⟩ sc.ctx.hi act (fun _=>le_rfl) jb cut
  by_cases nc:Cut88 R I q.r.b
  · exact paid small pr.valid.jb nc
  rcases pr.route with ⟨e,eq⟩|⟨sel,pos,v,scale⟩
  · rw [ite_eq_left e] at ready
    obtain ⟨c19,other⟩:=Bool.and_eq_true_iff.mp ready
    by_cases nf:Cut88 R I (freeShape 19)
    · exact paid c19 (free_ode_guard 19).jb nf
    have pv:=pr.valid
    rw [e] at pv
    by_cases zero:idx=0
    · rw [ite_eq_left zero] at other
      simp only [Bool.and_eq_true,Bool.or_eq_true] at other
      have low (tiny:∀ k,sectionDegree I k ≤ tiny88 k) := result
        ((Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (tiny 0))
          (Nat.mul_le_mul_left _ (tiny 1))) (Nat.mul_le_mul_left _ (tiny 2))).trans pr.tiny)
      rcases other with (⟨h0,h1⟩|⟨h0,h1⟩)|⟨h0,h1⟩
      · rcases (Xr.lift I sc.root).system (included h0) with f|tiny
        · exact result (early115 pv pr.reg sc.ctx Xr sc.root sc.du nc nf eq hz' f (included h1))
        · exact low tiny
      · rcases (Xr.lift I sc.root).systemBig92 (included h0) with f|tiny
        · exact result (early115 pv pr.reg sc.ctx Xr sc.root sc.du nc nf eq hz' f (included h1))
        · exact low tiny
      · rcases (Xr.lift I sc.root).systemSmall134 (included h0) with f|tiny
        · exact result (early115 pv pr.reg sc.ctx Xr sc.root sc.du nc nf eq hz' f (included h1))
        · exact low tiny
    rw [ite_eq_right zero] at other
    simp only [Bool.and_eq_true] at other
    by_cases nf0:Cut88 R I (freeShape idx)
    · exact paid other.1.1 (free_ode_guard _).jb nf0
    have sys:=focused Xr sc.root (sc.trace zero) (included other.1.2) (native _ nf0)
    exact result (early115 pv pr.reg sc.ctx Xr sc.root sc.du nc nf eq hz' sys (included other.2))
  · have ne:q.j ≠ 19:=by intro he;rw [he] at sel;exact (by decide : ¬Layer89.boost 19) sel
    rw [ite_eq_right ne] at ready
    simp only [Bool.and_eq_true,Nat.ble_eq] at ready
    have mem:=earlier Xr.ini ready.1.1 sc.hi sc.live
    exact result (late115 sc.ctx Xr.ini _ pr.valid pr.reg sel pos (of_decide_eq_true ready.1.2) scale mem nc hz' (included ready.2))

end Quotes115
end
end Band78A1.Early80
