import ProximityPrize.SubmissionLower.SevenApex
import ProximityPrize.SubmissionLower.SevenBudget
import ProximityPrize.SubmissionLower.UpperSevenRates
import ProximityPrize.SubmissionLower.SevenPermit
import ProximityPrize.SubmissionLower.SevenVault
import ProximityPrize.SubmissionLower.JetFund1091
import ProximityPrize.SubmissionLower.EntrySelect
import ProximityPrize.SubmissionLower.TailGuard
import ProximityPrize.SubmissionLower.TwinJetGuard
import ProximityPrize.SubmissionLower.UpperSingleSheet
import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.JetGrant1091
import ProximityPrize.SubmissionLower.Plain107
import ProximityPrize.SubmissionLower.JetVanish
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Contact
section
open MvPolynomial Finset Raw
open Aster71.Bevel
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
namespace Triple
namespace UpperSeven
open LineEight

variable{k:Type} [Field k]{b d h v l t M G n a:ℕ}{H:Form k}{x:Shape}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}

namespace Summit

/-- A maximal slope term leaves only coefficients in the X variable after cutting. -/
theorem flat[CharP k 2130706433](hx:Finsupp.weight slope x=topSlope H):topSlope (cut x H)≤0:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hs:Finsupp.weight slope (y+x)≤topSlope H:=
  Finset.le_sup (f:=Finsupp.weight slope) h
 rw[map_add,hx] at hs
 omega

def check(b v M G d:ℕ):Bool:=
 decide (14≤b∧b≤17∧5≤v∧M≤b) &&
 ((List.range 8).all fun l=>decide (l<v) ||
  ((List.range (d+1)).any fun c=>
   ((List.range (b+1)).all fun m=>
    decide (G+c*132162*b ≤
     262144*(M-m+c*Seven.apexDue (b+v-2*l) m)+c*132162*(b+v-l)))))

structure Paid(b v M G d:ℕ):Prop where
 first:14≤b
 last:b≤17
 gap:5≤v
 cap:M≤b
 cost:∀l,v≤l→l≤7→ ∃c,c≤d∧ ∀m,m≤b →
  G+c*132162*b≤262144*(M-m+c*Seven.apexDue (b+v-2*l) m)+c*132162*(b+v-l)

theorem tested(hc:check b v M G d=true):Paid b v M G d:=by
 simp only[check,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
  List.any_eq_true,decide_eq_true_eq] at hc
 obtain⟨⟨hb,ht,hv,hm⟩,hc⟩:=hc
 refine⟨hb,ht,hv,hm,?_⟩
 intro l hl hr
 obtain⟨c,hd,hc⟩:=(hc l (by omega)).resolve_left (by omega)
 exact⟨c,by omega,fun m hm=>hc m (by omega)⟩

theorem account(rate:Paid b v M G d)(size:Fintype.card ι=262144)
  (hh:h≤1091)(hl:v≤l)(hl':l≤7)
  (ht:t+l=b+v)(ha:a+l=t)(ht':t≤b)(floor:(131071+h)*b≤n)
  (budget:(∑i,Seven.apexDue a (min b (μ i)))+t*(131071+h)≤n):
  G+d*132162*b≤(∑i,(M-μ i))+d*n+d*b*(1091-h):=by
 obtain⟨c,hc,hz⟩:=rate.cost l hl hl'
 let z:=fun i=>Seven.apexDue a (min b (μ i))
 have each (i:ι):G+c*132162*b ≤
   262144*(M-μ i+c*z i)+c*132162*t:=by
  have hx:=hz (min b (μ i)) (min_le_left ..)
  have hu:=rate.cap
  rwa[show b+v-l=t by omega,show b+v-2*l=a by omega,
   show M-min b (μ i)=M-μ i by omega] at hx
 have hs:=Finset.sum_le_sum (s:=(Finset.univ:Finset ι)) fun i _=>each i
 rw[sum_const,sum_add_distrib, ←mul_sum,sum_const,card_univ,size,
   smul_eq_mul,smul_eq_mul, ←Nat.mul_add] at hs
 have hi:=Nat.le_of_mul_le_mul_left hs (by decide:0<262144)
 rw[sum_add_distrib, ←mul_sum] at hi
 let total:=n+(1091-h)*b
 have hx:131071+h+(1091-h)=132162:=by omega
 have hd: ∑i,z i+132162*t≤total:=by
  rw[←hx,add_mul,mul_comm (131071+h) t,←add_assoc]
  exact Nat.add_le_add budget (Nat.mul_le_mul_left _ ht')
 have hb:132162*b≤total:=by
  rw[←hx,add_mul]
  exact Nat.add_le_add_right floor _
 have cost:G+c*(132162*b)≤(∑i,(M-μ i))+c*total:=by
  apply le_trans (b:=(∑i,(M-μ i))+c*((∑i,z i)+132162*t))
  · simpa only[mul_assoc,mul_add,add_assoc] using hi
  exact Nat.add_le_add_left (Nat.mul_le_mul_left c hd) _
 have step:=Nat.add_le_add cost (Nat.mul_le_mul_left (d-c) hb)
 calc
  G+d*132162*b=G+c*(132162*b)+(d-c)*(132162*b):=by
   rw[add_assoc G,←add_mul,Nat.add_sub_of_le hc,mul_assoc]
  _≤(∑i,(M-μ i))+c*total+(d-c)*total:=step
  _=(∑i,(M-μ i))+d*n+d*b*(1091-h):=by
   rw[add_assoc (∑i,(M-μ i)),←add_mul,Nat.add_sub_of_le hc]
   unfold total
   ring

theorem paid14_5_11_4:Paid 14 5 11 519928 4:=tested Kq
theorem paid14_5_12_2:Paid 14 5 12 522108 2:=tested Kq
theorem paid14_5_12_4:Paid 14 5 12 782072 4:=tested Kq
theorem paid14_6_11_2:Paid 14 6 11 522108 2:=tested Kq
theorem paid14_6_11_4:Paid 14 6 11 782072 4:=tested Kq
theorem paid14_6_14_2:Paid 14 6 14 1048576 2:=tested Kq
theorem paid14_6_14_3:Paid 14 6 14 1310720 3:=tested Kq
theorem paid14_6_14_4:Paid 14 6 14 1568504 4:=tested Kq
theorem paid14_7_11_4:Paid 14 7 11 1048576 4:=tested Kq
theorem paid14_7_12_2:Paid 14 7 12 786432 2:=tested Kq
theorem paid14_7_12_4:Paid 14 7 12 1310720 4:=tested Kq
theorem paid15_5_12_4:Paid 15 5 12 519928 4:=tested Kq
theorem paid15_5_14_4:Paid 15 5 14 1044216 4:=tested Kq
theorem paid15_5_15_4:Paid 15 5 15 1304180 4:=tested Kq
theorem paid15_6_12_2:Paid 15 6 12 522108 2:=tested Kq
theorem paid15_6_12_4:Paid 15 6 12 782072 4:=tested Kq
theorem paid15_7_12_4:Paid 15 7 12 1048576 4:=tested Kq
theorem paid16_5_13_4:Paid 16 5 13 519928 4:=tested Kq
theorem paid16_5_15_4:Paid 16 5 15 1044216 4:=tested Kq
theorem paid16_5_16_4:Paid 16 5 16 1304180 4:=tested Kq
theorem paid16_6_13_4:Paid 16 6 13 782072 4:=tested Kq
theorem paid16_6_15_4:Paid 16 6 15 1306360 4:=tested Kq
theorem paid16_6_16_4:Paid 16 6 16 1568504 4:=tested Kq
theorem paid16_7_13_4:Paid 16 7 13 1048576 4:=tested Kq
theorem paid16_7_15_4:Paid 16 7 15 1572864 4:=tested Kq
theorem paid17_5_14_4:Paid 17 5 14 519928 4:=tested Kq
theorem paid17_5_17_4:Paid 17 5 17 1304180 4:=tested Kq
theorem paid17_6_14_4:Paid 17 6 14 782072 4:=tested Kq
theorem paid17_7_14_4:Paid 17 7 14 1048576 4:=tested Kq

end Summit

variable[CharP k 2130706433]

theorem summit(g:Odd.Samples pin msg (131071+h) 178305)
  (hh:h≤1091)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)
  (hm:pderiv 2 (pderiv 3 H)=0)(hb:H.totalDegree=b)(hs:topSlope H=b+v)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (rate:Summit.Paid b v M G d):
  G+d*132162*b≤(∑i,(M-μ i))+d*altitude (131071+h) H+d*b*(1091-h):=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (Finsupp.weight slope)
 have hw:Finsupp.weight slope x=topSlope H:=he.symm
 have hsl:=hw.trans hs
 rw[slope_eq] at hsl
 have hd:x.degree≤b:=(le_totalDegree hx).trans_eq hb
 have ho:ord x≤7:=(Finset.le_sup (f:=fun y:Shape=>ord y) hx).trans hu.le
 rw[ord_eq] at ho
 have hn':=cut_ne7 hx (hd.trans rate.last)
 have hc:=cut_cost hn' (131071+h)
 have hflat:=Summit.flat hw
 obtain⟨y,hy⟩:=support_nonempty.mpr hn'
 let val:=fun i=>Seven.apexDue (x 0) (min b (μ i))
 have hr:=g.roots _ val (mem_support_iff.mp hy) (fun i=>
  line_coeff.mp (to_flat_dvd hflat (Seven.apex (pin i) (msg i) hu ht hm hb
   rate.first rate.last rate.gap hs hx hw (hp i).divides)) y)
 have ceil:=Raw.ceiling (131071+h) _ y hy
 have floor:=Raw.altitude_degree (131071+h) hn
 rw[hb] at floor
 exact Summit.account (a:=x 0) (l:=x 1+x 2+x 3) rate g.size hh (by omega) (by omega) hsl
  (by rw[deg_eq];omega) hd floor
  (Nat.add_le_add_right (hr.trans ((Nat.le_add_right _ _).trans ceil)) _ |>.trans hc)

end UpperSeven
end Triple
end
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
namespace UpperSeven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
open LineEight

variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}

def SignRate(b v M G p q depth:ℕ):Prop:=
 ∀{k ι:Type} [Field k] [Fintype ι] [CharP k 2130706433]
  {pin msg:ι→k}{h l n:ℕ}{μ:ι→ℕ}{P:Polynomial (Polynomial k)},
 4≤l→l≤7→Odd.Samples pin msg (131071+h) 178305→h≤1091→ P≠0 →
  P.natDegree≤ min (b-l) (b+v-2*l) →
  (∀i j,j≤min (b-l) (b+v-2*l)→(Polynomial.X-Polynomial.C (pin i))^(Odd.dues7 l (min b (μ i)) j) ∣
   (Polynomial.taylor (Polynomial.C (msg i)) P).coeff j) →
  Odd.height (131071+h) P+(131071+h)*l≤n→(131071+h)*b≤n →
   q*G+p*132162*b≤q*(∑i,(M-μ i))+p*n+q*depth*(1091-h)

theorem charge{M G p q depth:ℕ}(g:Odd.Samples pin msg (131071+h) 178305)
  (hh:h≤1091)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)
  (hm:pd 2 (pd 3 H)=0)(hb:H.totalDegree=b)(hs:topSlope H=b+v)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))(hb':b≤17)
  (hg:SignRate b v M G p q depth):
  q*G+p*132162*b≤q*(∑i,(M-μ i))+p*altitude (131071+h) H+q*depth*(1091-h):=by
 obtain⟨x,hx,ho,hl,hr,hx',he⟩:=Seven.chooseSeven hu ht hm hb hb' hp
 obtain⟨P,hP,hn,hdeg,hc⟩:=Seven.singleLayer (r:=min (b-x.degree) (b+v-2*x.degree)) hu ho (by omega) hx hx' (131071+h)
 have hnH:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 have h₀:=Raw.altitude_degree (131071+h) hnH
 rw[hb] at h₀
 exact hg hl hr g hh hn hdeg (fun i j hj=>mapCut7 hP (by omega) (he i j (by omega))) hc h₀
theorem n4Uc:SignRate 14 0 14 1083616 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_14_0_14_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_0_14_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_0_14_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_0_14_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Ud:SignRate 14 1 14 1083616 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_14_1_14_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_1_14_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_1_14_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_1_14_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Ue:SignRate 14 2 14 1080536 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_14_2_14_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_2_14_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_2_14_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_2_14_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Uf:SignRate 14 3 14 1080536 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_14_3_14_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_3_14_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_3_14_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_3_14_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Ug:SignRate 14 4 14 1079632 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_14_4_14_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_4_14_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_4_14_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_14_4_14_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Uh:SignRate 15 0 15 1125635 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_0_15_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_0_15_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_0_15_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_0_15_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Ui:SignRate 15 1 15 1117158 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_1_15_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_1_15_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_1_15_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_1_15_200_7 g hh hn ht hv hm h₀
   omega
theorem small_15_2_12_160:SignRate 15 2 12 318213 160 100 24:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_12_160_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_160_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_160_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_160_7 g hh hn ht hv hm h₀
   omega
theorem n4Uj:SignRate 15 2 12 320533 162 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_12_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_162_7 g hh hn ht hv hm h₀
   omega
theorem small_15_2_12_170:SignRate 15 2 12 326657 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_12_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_12_170_7 g hh hn ht hv hm h₀
   omega
theorem n4Uk:SignRate 15 2 14 844821 162 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_14_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_162_7 g hh hn ht hv hm h₀
   omega
theorem n4Ul:SignRate 15 2 14 846519 164 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_14_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_164_7 g hh hn ht hv hm h₀
   omega
theorem n4Um:SignRate 15 2 14 849612 168 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_14_168_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_168_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_168_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_168_7 g hh hn ht hv hm h₀
   omega
theorem n4Un:SignRate 15 2 14 850945 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_14_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_14_170_7 g hh hn ht hv hm h₀
   omega
theorem n4Uo:SignRate 15 2 15 1106965 162 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_2_15_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_15_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_15_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_2_15_162_7 g hh hn ht hv hm h₀
   omega
theorem small_15_3_12_162:SignRate 15 3 12 310058 162 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_3_12_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_162_7 g hh hn ht hv hm h₀
   omega
theorem small_15_3_12_164:SignRate 15 3 12 311353 164 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_3_12_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_164_7 g hh hn ht hv hm h₀
   omega
theorem small_15_3_12_170:SignRate 15 3 12 313991 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_3_12_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_12_170_7 g hh hn ht hv hm h₀
   omega
theorem n4Up:SignRate 15 3 14 838279 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_3_14_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_170_7 g hh hn ht hv hm h₀
   omega
theorem n4Uq:SignRate 15 3 14 839405 180 100 27:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_3_14_180_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_180_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_180_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_180_7 g hh hn ht hv hm h₀
   omega
theorem n4Ur:SignRate 15 3 14 839799 185 100 28:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_3_14_185_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_185_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_185_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_3_14_185_7 g hh hn ht hv hm h₀
   omega
theorem n4Us:SignRate 15 4 12 310496 166 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_4_12_166_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_166_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_166_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_166_7 g hh hn ht hv hm h₀
   omega
theorem small_15_4_12_168:SignRate 15 4 12 313112 168 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_4_12_168_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_168_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_168_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_168_7 g hh hn ht hv hm h₀
   omega
theorem small_15_4_12_170:SignRate 15 4 12 313991 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_4_12_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_12_170_7 g hh hn ht hv hm h₀
   omega
theorem n4Ut:SignRate 15 4 14 837399 168 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_4_14_168_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_168_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_168_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_168_7 g hh hn ht hv hm h₀
   omega
theorem n4Uu:SignRate 15 4 14 838279 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_4_14_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_170_7 g hh hn ht hv hm h₀
   omega
theorem n4Uv:SignRate 15 4 14 839162 178 100 27:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_4_14_178_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_178_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_178_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_4_14_178_7 g hh hn ht hv hm h₀
   omega
theorem n4Uw:SignRate 15 5 12 297109 162 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_5_12_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_12_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_12_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_12_162_7 g hh hn ht hv hm h₀
   omega
theorem small_15_5_12_164:SignRate 15 5 12 300274 164 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_5_12_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_12_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_12_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_12_164_7 g hh hn ht hv hm h₀
   omega
theorem n4Ux:SignRate 15 5 13 562418 164 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_15_5_13_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_13_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_13_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_15_5_13_164_7 g hh hn ht hv hm h₀
   omega
theorem n4Uy:SignRate 16 0 16 1161528 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_0_16_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_0_16_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_0_16_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_0_16_200_7 g hh hn ht hv hm h₀
   omega
theorem n4Uz:SignRate 16 1 16 1155452 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_1_16_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_1_16_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_1_16_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_1_16_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UA:SignRate 16 2 16 1147274 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_2_16_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_2_16_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_2_16_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_2_16_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UB:SignRate 16 3 16 1140349 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_3_16_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_3_16_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_3_16_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_3_16_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UC:SignRate 16 4 12 83843 174 100 28:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_12_174_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_12_174_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_12_174_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_12_174_7 g hh hn ht hv hm h₀
   omega
theorem n4UD:SignRate 16 4 13 341522 162 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_13_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_13_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_13_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_13_162_7 g hh hn ht hv hm h₀
   omega
theorem n4UE:SignRate 16 4 13 345579 172 100 28:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_13_172_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_13_172_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_13_172_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_13_172_7 g hh hn ht hv hm h₀
   omega
theorem n4UF:SignRate 16 4 15 865231 162 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_15_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_162_7 g hh hn ht hv hm h₀
   omega
theorem n4UG:SignRate 16 4 15 867338 164 100 27:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_15_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_164_7 g hh hn ht hv hm h₀
   omega
theorem n4UH:SignRate 16 4 15 869867 172 100 28:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_15_172_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_172_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_172_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_15_172_7 g hh hn ht hv hm h₀
   omega
theorem n4UI:SignRate 16 4 16 1127375 162 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_16_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_16_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_16_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_16_162_7 g hh hn ht hv hm h₀
   omega
theorem n4UJ:SignRate 16 4 16 1129482 164 100 27:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_4_16_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_16_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_16_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_4_16_164_7 g hh hn ht hv hm h₀
   omega
theorem n4UK:SignRate 16 5 13 333092 160 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_5_13_160_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_5_13_160_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_5_13_160_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_5_13_160_7 g hh hn ht hv hm h₀
   omega
theorem n4UL:SignRate 16 6 16 1119524 160 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_16_6_16_160_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_6_16_160_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_6_16_160_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_16_6_16_160_7 g hh hn ht hv hm h₀
   omega
theorem n4UM:SignRate 17 0 17 1205896 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_17_0_17_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_0_17_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_0_17_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_0_17_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UN:SignRate 17 1 17 1195731 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_17_1_17_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_1_17_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_1_17_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_1_17_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UO:SignRate 17 2 17 1188825 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_17_2_17_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_2_17_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_2_17_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_2_17_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UP:SignRate 17 3 17 1176389 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_17_3_17_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_3_17_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_3_17_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_3_17_200_7 g hh hn ht hv hm h₀
   omega
theorem n4UQ:SignRate 17 4 17 1170294 200 100 34:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.Upper.billSlope7_17_4_17_200_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_4_17_200_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_4_17_200_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.Upper.billSlope7_17_4_17_200_7 g hh hn ht hv hm h₀
   omega

structure Allow where
 b:ℕ
 v:ℕ
 M:ℕ
 G:ℕ
 p:ℕ
 q:ℕ
 depth:ℕ
deriving DecidableEq

def book:List Allow:=[
 ⟨14,0,14,1083616,200,100,34⟩,
 ⟨14,1,14,1083616,200,100,34⟩,
 ⟨14,2,14,1080536,200,100,34⟩,
 ⟨14,3,14,1080536,200,100,34⟩,
 ⟨14,4,14,1079632,200,100,34⟩,
 ⟨14,5,11,519928,400,100,56⟩,
 ⟨14,5,12,522108,200,100,28⟩,
 ⟨14,5,12,782072,400,100,56⟩,
 ⟨14,6,11,522108,200,100,28⟩,
 ⟨14,6,11,782072,400,100,56⟩,
 ⟨14,6,14,1048576,200,100,28⟩,
 ⟨14,6,14,1310720,300,100,42⟩,
 ⟨14,6,14,1568504,400,100,56⟩,
 ⟨14,7,11,1048576,400,100,56⟩,
 ⟨14,7,12,786432,200,100,28⟩,
 ⟨14,7,12,1310720,400,100,56⟩,
 ⟨15,0,15,1125635,200,100,34⟩,
 ⟨15,1,15,1117158,200,100,34⟩,
 ⟨15,2,12,318213,160,100,24⟩,
 ⟨15,2,12,320533,162,100,25⟩,
 ⟨15,2,12,326657,170,100,26⟩,
 ⟨15,2,14,844821,162,100,25⟩,
 ⟨15,2,14,846519,164,100,25⟩,
 ⟨15,2,14,849612,168,100,26⟩,
 ⟨15,2,14,850945,170,100,26⟩,
 ⟨15,2,15,1106965,162,100,25⟩,
 ⟨15,3,12,310058,162,100,25⟩,
 ⟨15,3,12,311353,164,100,25⟩,
 ⟨15,3,12,313991,170,100,26⟩,
 ⟨15,3,14,838279,170,100,26⟩,
 ⟨15,3,14,839405,180,100,27⟩,
 ⟨15,3,14,839799,185,100,28⟩,
 ⟨15,4,12,310496,166,100,25⟩,
 ⟨15,4,12,313112,168,100,26⟩,
 ⟨15,4,12,313991,170,100,26⟩,
 ⟨15,4,14,837399,168,100,26⟩,
 ⟨15,4,14,838279,170,100,26⟩,
 ⟨15,4,14,839162,178,100,27⟩,
 ⟨15,5,12,297109,162,100,25⟩,
 ⟨15,5,12,300274,164,100,25⟩,
 ⟨15,5,12,519928,400,100,60⟩,
 ⟨15,5,13,562418,164,100,25⟩,
 ⟨15,5,14,1044216,400,100,60⟩,
 ⟨15,5,15,1304180,400,100,60⟩,
 ⟨15,6,12,522108,200,100,30⟩,
 ⟨15,6,12,782072,400,100,60⟩,
 ⟨15,7,12,1048576,400,100,60⟩,
 ⟨16,0,16,1161528,200,100,34⟩,
 ⟨16,1,16,1155452,200,100,34⟩,
 ⟨16,2,16,1147274,200,100,34⟩,
 ⟨16,3,16,1140349,200,100,34⟩,
 ⟨16,4,12,83843,174,100,28⟩,
 ⟨16,4,13,341522,162,100,26⟩,
 ⟨16,4,13,345579,172,100,28⟩,
 ⟨16,4,15,865231,162,100,26⟩,
 ⟨16,4,15,867338,164,100,27⟩,
 ⟨16,4,15,869867,172,100,28⟩,
 ⟨16,4,16,1127375,162,100,26⟩,
 ⟨16,4,16,1129482,164,100,27⟩,
 ⟨16,5,13,333092,160,100,26⟩,
 ⟨16,5,13,519928,400,100,64⟩,
 ⟨16,5,15,1044216,400,100,64⟩,
 ⟨16,5,16,1304180,400,100,64⟩,
 ⟨16,6,13,782072,400,100,64⟩,
 ⟨16,6,15,1306360,400,100,64⟩,
 ⟨16,6,16,1119524,160,100,26⟩,
 ⟨16,6,16,1568504,400,100,64⟩,
 ⟨16,7,13,1048576,400,100,64⟩,
 ⟨16,7,15,1572864,400,100,64⟩,
 ⟨17,0,17,1205896,200,100,34⟩,
 ⟨17,1,17,1195731,200,100,34⟩,
 ⟨17,2,17,1188825,200,100,34⟩,
 ⟨17,3,17,1176389,200,100,34⟩,
 ⟨17,4,17,1170294,200,100,34⟩,
 ⟨17,5,14,519928,400,100,68⟩,
 ⟨17,5,17,1304180,400,100,68⟩,
 ⟨17,6,14,782072,400,100,68⟩,
 ⟨17,7,14,1048576,400,100,68⟩]

theorem direct(u:Allow)(g:Odd.Samples pin msg (131071+h) 178305)
  (hh:h≤1091)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)(hm:pd 2 (pd 3 H)=0)
  (hb:H.totalDegree=u.b)(hs:topSlope H=u.b+u.v)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))(hb':u.b≤17)
  (hu':u∈book):
  u.q*u.G+u.p*132162*u.b≤u.q*(∑i,(u.M-μ i))+u.p*altitude (131071+h) H+u.q*u.depth*(1091-h):=by
 simp only[book,List.mem_cons,List.not_mem_nil,or_false] at hu'
 rcases hu' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uc
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ud
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ue
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uf
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ug
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_5_11_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_5_12_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_5_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_6_11_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_6_11_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_6_14_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_6_14_3
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_6_14_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_7_11_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_7_12_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_7_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uh
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ui
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_2_12_160
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uj
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_2_12_170
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uk
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ul
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Um
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Un
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uo
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_3_12_162
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_3_12_164
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_3_12_170
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Up
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uq
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ur
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Us
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_4_12_168
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_4_12_170
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ut
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uu
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uv
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uw
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_5_12_164
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_5_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Ux
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_5_14_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_5_15_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_6_12_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_6_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_7_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uy
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4Uz
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UA
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UB
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UC
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UD
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UE
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UF
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UG
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UH
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UI
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UJ
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UK
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_5_13_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_5_15_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_5_16_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_6_13_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_6_15_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UL
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_6_16_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_7_13_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_7_15_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UM
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UN
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UO
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UP
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' n4UQ
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid17_5_14_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid17_5_17_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid17_6_14_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid17_7_14_4
   omega

def allowed(b v M G p q depth:ℕ):Bool:=decide (Allow.mk b v M G p q depth∈book)

theorem allow_sound{M G p q depth:ℕ}
  (g:Odd.Samples pin msg (131071+h) 178305)
  (hh:h≤1091)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)(hm:pd 2 (pd 3 H)=0)
  (hb:H.totalDegree=b)(hs:topSlope H=b+v)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))(hb':b≤17)
  (hallow:allowed b v M G p q depth=true):
  q*G+p*132162*b≤q*(∑i,(M-μ i))+p*altitude (131071+h) H+q*depth*(1091-h):=
 direct ⟨b,v,M,G,p,q,depth⟩ g hh hu ht hm hb hs hp hb' (of_decide_eq_true hallow)

end UpperSeven
end Triple
end
end Aster71.Contact
end
noncomputable section
namespace Aster71.Bevel
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}
set_option maxHeartbeats 4400000
set_option maxRecDepth 26000
def grantScalarUpper(M B C Z₀ h:ℕ):Vault:=⟨M,B,C-(1091-h)*Z₀⟩


end Aster71.Bevel
end
noncomputable section
namespace Aster71.Bevel.Tilt
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
set_option maxHeartbeats 4400000
set_option maxRecDepth 26000
/-- The left endpoint moves with the minimum available height N. -/
theorem upperSevenTiltLine(hn:N≤h)(hh:h≤1091)(hline:OnLine p q N h 1091)
  (hi:i≤(131071+N)*b∨132162*b≤ i):
  OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132162*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132162 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132162 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..


end Aster71.Bevel.Tilt
end
noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset
variable{a b c d e f g h i j l m n p q r s t u v w y z L:ℕ}{T:Stipend}
set_option maxHeartbeats 4400000
set_option maxRecDepth 26000
def Window.upperQuote7(x:Window)(b:ℕ):=
 (100*x.ceiling7+x.rate7*132162*b-x.rate7*x.upper)/100

def Window.upperSevenGuard(x:Window)(pass:SevenRule)(T:Stipend)(b u g a d:ℕ):=
 let j:=x.upper
 let i:=x.lower
 let m:=x.level
 let e:=x.stride
 decide (d≤e∧(i=131071*b∨132162*b≤ i)∧max i (132162*b)≤j ∧
  e*(j+178305-(131071+1060))+j+131071*(a-b)≤m*178305 ∧
  (if 100≤x.order then
   u=7∧b≤17∧pass b g (x.order%100) x.ceiling7 x.rate7 100 x.depth7=true ∧
   262144*x.rebate≤x.wage*x.upperQuote7 b∧x.wage*x.depth7≤262144*x.decay
  else
   262144*x.rebate≤x.wage*(T.floorAt x.order-Vault.level x.order j) ∧
   x.wage*T.depthAt x.order≤262144*x.decay))

def Window.upperSevenFund(x:Window)(h:ℕ):=
 grantScalarUpper x.order x.wage x.rebate x.decay h
def Window.upperSevenBound(x:Window)(h:ℕ):=x.charge+(1091-h)*x.decay
variable{pass:SevenRule}


def Window.upperSevenBasic(x:Window)(pass:SevenRule)(T:Stipend)(b u g a w z p t r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=cornerB b u a w z p L₀ t r L₁ l x.level x.stride
 x.upperSevenGuard pass T b u g a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
 edge (x.upperSevenBound 1060) c (max x.lower ((131071+1060)*b)) 1060 && edge x.charge c (max x.lower (132162*b)) 1091 &&
 edge (x.upperSevenBound 1060) c x.upper 1060 && edge x.charge c x.upper 1091 &&
 sevenVaultCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate



end Aster71.Bevel
end
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
open Aster71.Step14
variable{tailZ tailP tailL:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
end Aster71.Swell
end
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
def Sheet.upperSingleCheck(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.upperSingleTest k g && decide (s.cut≤x.trim∧(s.z=s.w→s.p=s.w)) &&
  (x.upperSevenBasic Aster71.Contact.Triple.UpperSeven.allowed (k.tallFund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)

def UpperSingleCovered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.upperSingleCheck k g x=true

def upperSingleScan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.upperSingleCheck k g x && upperSingleScan k g (x.upper+1) j rest


theorem UpperSingleCovered.join(ha:UpperSingleCovered k g i j)(hb:UpperSingleCovered k g j l):UpperSingleCovered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr

end Aster71.Step14
set_option maxHeartbeats 5200000
set_option maxRecDepth 22000

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
section
theorem JetTrace.upperSevenFurther(τ:JetTrace ρ fam D S)
  (hh:MidPrimeCase fam jets R H)(hu:Raw.index H≤12)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hy:y∈towerSpace φ (grid ρ) (word ρ fam) (fun i=>m-e*μ i) H D
   (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
  (hz:z∈clearSet (toE H) jets (hits fam jets H))
  (h₁:47234*j+D.natDegree*i≤r)(h₂:hazard (Raw.index H)*j≤e):
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hz',hr⟩:=mem_filter.mp hz
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 have hε:hazard (Raw.index H)=1∧Raw.index H≤5∨hazard (Raw.index H)=2:=by
  unfold hazard
  split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 by_cases hh8:Raw.index H≤8
 · exact ctx.triangle hne hzero hh8 hε τ.nonzero
    (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
    (τ.cost_eq ha hc a) h₁ h₂ hy
 rw[hazard,if_neg (by omega:Raw.index H≠5)] at h₂
 exact ctx.triangle_four hne hzero hu τ.nonzero
  (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
  (τ.cost_eq ha hc a) h₁ h₂ hy

end
section
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
end
end Aster71.Swell
end
