import ProximityPrize.SubmissionBinaryLower.WindowCharge48
import ProximityPrize.SubmissionBinaryLower.FreshPayer49
set_option Elab.async false
set_option linter.all false
section UnitFreshSplit64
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
variable {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
variable {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}
theorem uAFH(hq:q=1\/q=2)(window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=535572)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324074000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (cap: ∀ i,f.k i<=3)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den):
  FamilyPayment u₀ u₁ q S P Az (uhT q) \/
  1000000*((f.WF:ℤ)-5242874)+2434298*(count f.k 0:ℤ)+1217079*(count f.k 1:ℤ)-
   1122903*(count f.k 3:ℤ)-74742*(den.natDegree:ℤ)+31034*(exceptionalCount f:ℤ)<296892*1000000:=by
 apply or_iff_not_imp_left.mpr
 intro unpaid
 by_contra! row
 apply unpaid
 have ev:=uqZ window
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have pass:=uAC0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
  uAC0.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitFreshSplit64
section UnitTwinPayment64
namespace ProximityPrize.SubmissionBinaryLower.uAYa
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
set_option maxRecDepth 10484
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem uAmD:affineMoments 1048575 1670 15347 1671 = ![1396956,1555277680,0,1630824515667160,2043015412002034690,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAl9:affineMoments 1048575 1670 15347 15347 = ![24242714,195938413042,0,205456101607378110,2109662640404005524460,0,0,0]:=by
 apply udB 1048575 1670 15347 1671 6838 0 1670 0 1671 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAmA:affineMoments 1048575 1670 15347 15348 = ![24244384,195964042532,0,205482976048461245,2110075082451308397305,0,0,0]:=by
 rw[show (15348:ℕ)=15347+1 by decide,momentsNext,uAl9]
 decide+kernel
theorem ufc:affineMoments 1048575 1670 15347 17018 = ![25638834,218141607462,776940780,228737814642448050,2480150455605062835030,13183365251838941390,12572649762640,648939611980]:=by
 apply udB 1048575 1670 15347 15348 835 1 1670 2 1668 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAay:affineMoments 1048575 1669 15343 1670 = ![1395285,1552487110,0,1627898395124695,2038128790696118140,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAav:affineMoments 1048575 1669 15343 15344 = ![24224028,195745192858,0,205253495779953238,2107164332880939567493,0,0,0]:=by
 apply udB 1048575 1669 15343 1670 6837 0 1669 0 1670 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAaw:affineMoments 1048575 1669 15343 17012 = ![25616808,217890162728,775546330,228474156011688608,2476594967138010951568,13156044321555602165,12546594466060,647387124870]:=by
 apply udB 1048575 1669 15343 15344 834 1 1668 2 1668 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 1669 15343 17013 = ![25616808,217890162728,775546330,228474156011688608,2476594967138010951568,13156044321555602165,12546594466060,647387124870]:=by
 rw[show (17013:ℕ)=17012+1 by decide,momentsNext,uAaw]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,1445,10831881261,138,93,427833,14865942499,(if q=1 then 25695726608 else 43959575091),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 5182 22027 23356387563 469510400 q (399252329*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨5182,1670,766,1655,550,15347,22027,23356387563,469510400,399182189,399252329,5936200000000000000,true,85983282073,2,
  ⟨true,1445,10831881261,138,93,427833,14865942499,25695726608,0,0⟩,⟨true,1445,10831881261,138,93,427833,14865942499,43959575091,0,0⟩,
  25638834,218141607462,776940780,228737814642448050,2480150455605062835030,13183365251838941390,12572649762640,648939611980,
  25616808,217890162728,775546330,228474156011688608,2476594967138010951568,13156044321555602165,12546594466060,647387124870,
  38412676858,155300851726847,38393078877,155207299634043,38377169794,155117652962090,47673699233,210068064073947,47613528775,209722389169955,51587149541,234683681887083,51523374259,234306426415955,69334903733,356252871372932,69233881135,355570984267715⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 17843600775 1670 17838357900 1669 18515293227 (-1532) 1778 (-432)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-3170615274822433288590) 10225555500002752 25399480858559894 12698415125331090 (-10503772376206060) 729923358094380 (-556617427280570)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-3170689155522519919958) 10225554552180856 25399557714115850 12698493158159188 (-10502840449541436) 728634881199634 (-556646122494780)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-3170784016539593224163) 10225525856966646 25399636757119650 12698572201162988 (-10502932184829136) 728657170088434 (-556588680471710)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-6341230541702864454954) 20451110974388696 50798961653490134 25396830218850692 (-21007544726098600) 1459846714359460 (-1113234853166690)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-6341378303103037717690) 20451109078744904 50799115364602046 25396986284506888 (-21005680872769352) 1457269760569968 (-1113292243595110)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-6341568025137184326100) 20451051688316484 50799273450609646 25397144370514488 (-21005864343344752) 1457314338347568 (-1113177359548970)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:310134277103<=1000000*t+1241726*n₀+1241726*n₁-1026729*n₃-54409*tau+71386*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAYa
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
variable {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
variable {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}
private theorem uDy5(t a b v e τ:ℤ)
  (an:0<=a)(bn:0<=b)(vn:0<=v)(d:τ<=t)
  (pe:0<=e)(tg:310134277103+1098115*v+54409*τ<1000000*t+1241726*(a+b)+71386*(e+v))(tn:0<=t):
  310134277103<=1000000*t+1241726*a+1241726*b-1026729*v-54409*τ+71386*e:=by
 linarith
theorem uBPl(hq:q=1\/q=2)(window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=535572)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324074000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (cap: ∀ i,f.k i<=3)
  (up:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (many: ¬ (1000000*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)<=310134277103+1098115*count f.k 3+54409*den.natDegree)):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have h:=window.height
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 have row:=uDy5 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) den.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega) (by omega)
 have pass:=uAYa.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAYa.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTwinPayment64
