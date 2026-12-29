import ProximityPrize.SubmissionBinaryLower.MuTail72
import ProximityPrize.SubmissionBinaryLower.NewTail711
import ProximityPrize.SubmissionBinaryLower.NewTail713
import ProximityPrize.SubmissionBinaryLower.TwinPayment64
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
section UnitTailBridge47
namespace ProximityPrize.SubmissionBinaryLower.uAYY
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem uAmD:affineMoments 1048575 1400 14651 1401 = ![982101,916627600,0,961152327356200,1009450231805849050,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAl9:affineMoments 1048575 1400 14651 14651 = ![19538726,149842824850,0,157121426623774950,1538948542663395074050,0,0,0]:=by
 apply udB 1048575 1400 14651 1401 6625 0 1400 0 1401 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAmA:affineMoments 1048575 1400 14651 14652 = ![19540126,149863336250,0,157142934364050650,1539263652566174354750,0,0,0]:=by
 rw[show (14652:ℕ)=14651+1 by decide,momentsNext,uAl9]
 decide +kernel
theorem ufc:affineMoments 1048575 1400 14651 16052 = ![20520126,164679139350,457823100,172678414184966250,1774243516396655511900,7369548974246701550,7028156741200,320590503100]:=by
 apply udB 1048575 1400 14651 14652 700 1 1400 2 1398 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAay:affineMoments 1048575 1399 14647 1400 = ![980700,914666200,0,959095653331900,1006570888171829050,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAav:affineMoments 1048575 1399 14647 14648 = ![19521276,149674981048,0,156945429830574076,1536905669830234503898,0,0,0]:=by
 apply udB 1048575 1399 14647 1400 6624 0 1399 0 1400 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAaw:affineMoments 1048575 1399 14647 16046 = ![20499876,164465378348,456843100,172454269766713976,1771415266698490335748,7351618323614716550,7011056722600,319675836900]:=by
 apply udB 1048575 1399 14647 14648 699 1 1398 2 1398 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1399 14647 16047 = ![20499876,164465378348,456843100,172454269766713976,1771415266698490335748,7351618323614716550,7011056722600,319675836900]:=by
 rw[show (16047:ℕ)=16046+1 by decide,momentsNext,uAaw]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1614,10682924802,129,84,428161,16633454662,(if q=1 then 27314282312 else 46312926939),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4996 20251 21532972133 424008294 q (356827465*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uAGG:rankKerD 4996 1400=30521255206∧localMoment 4996 1400=116593190184630:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGF:rankKerD 4996 1399=30502305294∧localMoment 4996 1399=116509593346470:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGH:rankKerD 4997 1400=30534271103∧localMoment 4997 1400=116663118163942:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGE:rankKerD 4995 1399=30489300790∧localMoment 4995 1399=116439743266190:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGL:rankKerD 5610 1400=39040138955∧localMoment 5610 1400=165012102834580:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGK:rankKerD 5608 1399=38986092564∧localMoment 5608 1399=164717813006082:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGN:rankKerD 6643 1400=55755139846∧localMoment 6643 1400=273872531542638:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGM:rankKerD 6640 1399=55666489680∧localMoment 6640 1399=273306240673530:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGJ:rankKerD 5545 1400=38088325885∧localMoment 5545 1400=159348204857310:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGI:rankKerD 5543 1399=38035277504∧localMoment 5543 1399=159062017513462:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4996, 1400, 614, 1647, 549, 14651, 20251, 21532972133, 424008294, 356768665, 356827465, 5936200000000000000, false, 0, 2,
   ⟨true,1614,10682924802,129,84,428161,16633454662,27314282312,0,0⟩, ⟨true,1614,10682924802,129,84,428161,16633454662,46312926939,0,0⟩,
   20520126, 164679139350, 457823100, 172678414184966250, 1774243516396655511900, 7369548974246701550, 7028156741200, 320590503100,
   20499876, 164465378348, 456843100, 172454269766713976, 1771415266698490335748, 7351618323614716550, 7011056722600, 319675836900,
   30521255206, 116593190184630, 30502305294, 116509593346470, 30489300790, 116439743266190, 38088325885, 159348204857310, 38035277504, 159062017513462, 39040138955, 165012102834580, 38986092564, 164717813006082, 55755139846, 273872531542638, 55666489680, 273306240673530⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uAGG, uAGF, uAGE, uAGJ, uAGI, uAGL, uAGK, uAGN, uAGM⟩
private theorem _aw : _cfg.checkAW 16830677325 1400 16825434450 1399 17331688095 (-1228) 2066 (-130) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-2287038704474115344332) 7313548845807688 18556247871678228 9277188613740500 (-7379419444237932) 631332339137476 (-349618476876900) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-2287054072324461952440) 7313548087312276 18556290598198272 9277232302593840 (-7378740383475324) 630213302290776 (-349635380071600) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-2287107706564545840540) 7313531184117576 18556335125478272 9277276829873840 (-7378815296635324) 630218016090776 (-349601537422200) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-4574077402539225845354) 14627097671115500 37112495691344038 18554377201477590 (-14758838867791274) 1262664676504976 (-699236952773800) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-4574108138239919061570) 14627096154124676 37112581144384126 18554464579184270 (-14757480746266058) 1260426602811576 (-699270759163200) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-4574215406720086837770) 14627062347735276 37112670198944126 18554553633744270 (-14757630572586058) 1260436030411576 (-699203073864400) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hv:0≤ n₃) (he:0≤ E) (hz:0≤ tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤ t)
  (row:312724*1000000≤1000000*t+2537241*n₀+1268492*n₁-1009007*n₃-47807*tau+86174*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAYY
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
private theorem uB70 (t a b v e τ:ℤ)
  (an:0≤a) (bn:0≤b) (vn:0≤v) (d:τ≤t)
  (cash:1000000*t+1241726*(a+b)+71386*(e+v)≤307394101404+1098115*v+54409*τ)
  (up:2097163+11*v≤7*t+8*(a+b))
  (tg:¬ (952193*t+1268492*(a+b)+86174*(e+v)≤312724000000+1095181*v ∧
    925483*t+1209020*(a+b)+33050*(e+v)≤294634000000+1142317*v ∧
    945591*t+1241726*(a+b)+71386*(e+v)≤307394101404+1098115*v)):
  312724*1000000≤1000000*t+2537241*a+1268492*b-1009007*v-47807*τ+86174*e ∨
  294634*1000000≤1000000*t+2418280*a+1209020*b-1109267*v-74517*τ+33050*e:=by
 by_contra! bad
 apply tg
 refine ⟨?_,?_,?_⟩ <;> linarith only[an,bn,vn,d,cash,bad.1,bad.2]
theorem uB72 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤527181)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤321267000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (cap: ∀ i,f.k i≤3)
  (up:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
  (many: ¬ ((952193*(f.WF-5242874)+1268492*(count f.k 0+count f.k 1)+86174*(exceptionalCount f+count f.k 3)≤312724000000+1095181*count f.k 3 ∧
    925483*(f.WF-5242874)+1209020*(count f.k 0+count f.k 1)+33050*(exceptionalCount f+count f.k 3)≤294634000000+1142317*count f.k 3 ∧
    945591*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)≤307394101404+1098115*count f.k 3))):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have h:=window.height
 obtain ⟨den,_,red,_⟩:=uAmW f window.weightCap (by omega)
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 by_cases cash:1000000*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)≤307394101404+1098115*count f.k 3+54409*den.natDegree
 case neg=>exact uBPl hq window plane tight42 native gap cap up den red cash
 have row:=uB70 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) den.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by exact_mod_cast cash) (by omega) (by omega)
 rcases row with row|row
 ·have pass:=uAYY.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   uAYY.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·rcases uAFH hq window plane tight42 native gap cap den red with paid|saved
  ·exact paid
  have pass:=u51.uBjV q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   u51.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailBridge47

section UnitTailFinish65
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
open ubQ.ub2 ucP ubY.ubh ucn
theorem uDhk {u₀ u₁:I→ K} {q:ℕ} {f:ucZ.Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i≤3):
  (tags47 d.D).card≤ exceptionalCount f+count f.k 3:=by
 have sub:tags47 d.D ⊆ uc1.exceptions f ∪ uc1.forced f:=by
  intro i hi
  obtain ⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact (d.slopeFibre i).mp ((uAB6 (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,upT (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.exceptional f)
 have e:B.filter (ueK.exceptional f)=uc1.exceptions f:=by
  unfold B uc1.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ ueK.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:exceptionalCount f=B.card-(regular f).card:=rfl
 change (tags47 d.D).card≤(uc1.exceptions f).card+count f.k 3 at this
 omega
def uAYD {D:ubN} (s:ubh D):Prop:=
 ∃f:Twin s,¬ ujH D ∧
 2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1) ∧
 1000*cost D+1300*(2*D.n0+D.n1)≤317720000+1197*D.n3∧D.gj 1≠0 ∧
 1000*cost D+1278*(2*D.n0+D.n1)≤316745000+1210*D.n3
theorem uCiC (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤527181)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤321267000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (s:ubh d.D) (ab:uAYD s):
  FamilyPayment u₀ u₁ q S P Az (uhT q)∨ui1 s:=by
 have ev:=uqZ window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 obtain ⟨t,ng,up,sh,mid,short41b⟩:=ab
 have tight:=uDhk d low.orderCap
 have wu:=up
 rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at wu
 norm_num[wY] at wu
 have wl:=window.lower
 by_cases sm:uAZU d.D
 ·by_cases ip:952193*(f.WF-5242874)+1268492*(count f.k 0+count f.k 1)+86174*(exceptionalCount f+count f.k 3)≤312724000000+1095181*count f.k 3
  case neg=>exact Or.inl (uB72 hq window plane tight42 native gap cap (by omega) (fun h=>ip h.1))
  have hs:952193*cost d.D+1268492*(d.D.n0+d.D.n1)+86174*(tags47 d.D).card≤312724000000+1095181*d.D.n3:=by
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2]
   norm_num[wY]
   omega
  have strong:986882*cost d.D+1351504*(d.D.n0+d.D.n1)+514859*(tags47 d.D).card≤438950385813+324780*d.D.n3:=by
   have r:=sm.2.2.2.2.2.2.2
   rw[d.weight,stable] at r
   rw[cost,d.weight]
   norm_num[wY]
   clear * - r w wl
   omega
  exact Or.inr ⟨t,t.deriv_zero (by rw[counts.2.2.2];omega) hs strong,ng,up,sh,mid,sm⟩
 left
 have sm:=(not_and.mp sm) short41b
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at sm
 rcases uAFH hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid

 have ca:(f.WF:ℤ)-5242874+2*((count f.k 0:ℤ)+count f.k 1)≤527181:=by clear * - plane wl;omega
 have cb:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤282503:=by clear * - ev threeCount;omega
 have cc:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+count f.k 1)≤321267000+1145*(count f.k 3:ℤ):=by clear * - tight42 wl;omega
 have cd:(f.WF:ℤ)-5242874≤424556:=by clear * - upper;omega
 have ce:(den.natDegree:ℤ)≤(f.WF:ℤ)-5242874:=by clear * - w;omega
 have cf:(three f).card≤94168:=by clear * - cb threeCount;omega
 have cg:5939999900000000000*q+2097152*(42*q)≤uhT q:=by
  unfold uhT escapeReserve denominatorReserve
  clear * - hq;omega
 by_cases small0:1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ)<294803000000
 case neg=>
  have row:294803000000≤1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ):=le_of_not_gt small0
  have pass:=u51.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   u51.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases small1:1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ)<300676355165
 case neg=>
  have row:300676355165≤1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ):=le_of_not_gt small1
  have pass:=uAY0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   uAY0.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases hotRow75:1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(exceptionalCount f:ℤ)<300543345376
 case neg=>
  have row:300543345376≤1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(exceptionalCount f:ℤ):=le_of_not_gt hotRow75
  have pass:=HotPrice75.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   HotPrice75.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases direct76:1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(exceptionalCount f:ℤ)<293991006716
 case neg=>
  have row:293991006716≤1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(exceptionalCount f:ℤ):=le_of_not_gt direct76
  have pass:=Direct76.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Direct76.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases tagRow76:1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ)<438950385813
 case neg=>
  have row:438950385813≤1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ):=le_of_not_gt tagRow76
  have pass:=Tag76.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Tag76.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 -- Price the residual low-site case before keeping a flat pencil.
 by_cases uzP:1000000*((f.WF:ℤ)-5242874)+2297518*(count f.k 0:ℤ)+1148640*(count f.k 1:ℤ)-
   1098530*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<286468*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))≤316745000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at sh
   norm_num[wY] at sh
   clear * - sh wl;omega
  have pass:=uAQ0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uzP)
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   uAQ0.ugZ hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)≤uhT q:=by clear * - cg;omega
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg72⟩
 by_cases uz75:1000000*((f.WF:ℤ)-5242874)+2254000*(count f.k 0:ℤ)+1127000*(count f.k 1:ℤ)-
   1068800*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<286956*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))≤316745000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at sh
   norm_num[wY] at sh
   clear * - sh wl;omega
  have pass:=MuAb75.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uz75)
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   MuAb75.ugZ hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)≤uhT q:=by clear * - cg;omega
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg72⟩
 have small2:¬(1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ)<297676541879):=by
  intro fin
  apply sm
  have hit:(↑(tags47 d.D).card:ℤ)≤(↑(exceptionalCount f):ℤ)+count f.k 3:=by exact_mod_cast tight
  exact ⟨by linarith only [hit,small0],by linarith only [hit,small1],by linarith only [hit,fin],uzP,uz75,by linarith only [hit,hotRow75],by linarith only [hit,tagRow76],by linarith only [hit,direct76]⟩
 have row:297676541879≤1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ):=le_of_not_gt small2
 have pass:=uAY1.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce saved row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAY1.ugZ hq f window cap upper cf den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailFinish65
