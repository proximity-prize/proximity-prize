import ProximityPrize.SubmissionBinaryLower.ThinTotal69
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
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
lemma uAFH (d:q=1\/q=2)(b:ResidualWindow f)(m:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)(l:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)(e: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(h: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(cap: ∀ i,f.k i<=3)(a:K[X][X])(c:IsReduced ((f.F.coeff 1).coeff 4) a):
  FamilyPayment u₀ u₁ q S P Az (uhT q) \/
  1000000*((f.WF:ℤ)-5242874)+2434298*(count f.k 0:ℤ)+1217079*(count f.k 1:ℤ)-
    1122903*(count f.k 3:ℤ)-74742*(a.natDegree:ℤ)+31034*(exceptionalCount f:ℤ)<295823*1000000:=by
 apply or_iff_not_imp_left.mpr;intro unpaid
 by_contra! row
 apply unpaid;have o:=uqZ b;have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic a c).2.1;rw[f.fw] at w;change a.natDegree+4*1048575+(1048575-1)<= f.WF at w;have upper:=b.weightCap;have j:(three f).card=count f.k 3:=rfl
 have g:=uAC0.cross_pass q d _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
  uAC0.ugZ d f b cap upper (by omega) a c S P Az e h g
 refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩;unfold uhT escapeReserve denominatorReserve;omega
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
private lemma uAmD:affineMoments 1048575 1670 15347 1671 = ![1396956,1555277680,0,0x5cb39ebf284d8,0x1c5a3fb15f079402,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAl9:affineMoments 1048575 1670 15347 15347 = ![24242714,195938413042,0,0x2d9ed3c613e8cbe,0x725d7351f9c96613ec,0,0,0]:=udB_m uAmD (by decide +kernel)
private lemma uAmA:affineMoments 1048575 1670 15347 15348 = ![24244384,195964042532,0,0x2da05ad92c235bd,0x72632c9bd5215242f9,0,0,0]:=udB_s uAl9 (by decide +kernel)
lemma ufc:affineMoments 1048575 1670 15347 17018 = ![25638834,218141607462,776940780,0x32ca3d49c7656b2,0x86730072f8f6fc9b56,0xb6f4b8d91c1698ce,0xb6f4c52af50,648939611980]:=udB_t uAmA (by decide +kernel)
private lemma uAay:affineMoments 1048575 1669 15343 1670 = ![1395285,1552487110,0,0x5c890a19263d7,0x1c48e3562ff0477c,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAav:affineMoments 1048575 1669 15343 15344 = ![24224028,195745192858,0,0x2d934f788df0a56,0x723ac78c85255dc985,0,0,0]:=udB_m uAay (by decide +kernel)
private lemma uAaw:affineMoments 1048575 1669 15343 17012 = ![25616808,217890162728,775546330,0x32bb408cd6f12a0,0x8641a8d10cad5c6f90,0xb693a89b539ddaf5,0xb693b4e690c,647387124870]:=udB_t uAav (by decide +kernel)
lemma ufa:affineMoments 1048575 1669 15343 17013 = ![25616808,217890162728,775546330,0x32bb408cd6f12a0,0x8641a8d10cad5c6f90,0xb693a89b539ddaf5,0xb693b4e690c,647387124870]:=udB_s uAaw (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1752,10674144169,140,80,428005,17996321528,(if q=1 then 28668368545 else 48339669438),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5184 22027 23349824847 458621848 q (329797145*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uAGG:rankKerD 5184 1670=38444522435/\localMoment 5184 1670=0x8d689768ebc3:=
 ubt.ubs' (by decide +kernel)
lemma uAGF:rankKerD 5184 1669=38424907060/\localMoment 5184 1669=0x8d52c8dd9a2f:=
 ubt.ubs' (by decide +kernel)
lemma uAGE:rankKerD 5183 1669=38408991299/\localMoment 5183 1669=0x8d3de561c520:=
 ubt.ubs' (by decide +kernel)
lemma uAGN:rankKerD 6813 1670=68821094681/\localMoment 6813 1670=352517813228988:=
 ubt.ubs' (by decide +kernel)
lemma uAGM:rankKerD 6810 1669=68720600035/\localMoment 6810 1669=351841442884115:=
 ubt.ubs' (by decide +kernel)
lemma uAGJ:rankKerD 5736 1670=47744753951/\localMoment 5736 1670=0xbf74967507b3:=
 ubt.ubs' (by decide +kernel)
lemma uAGI:rankKerD 5734 1669=47684517585/\localMoment 5734 1669=0xbf23f8b1814b:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨5184,1670,762,1629,552,15347,22027,23349824847,458621848,329727005,329797145,0x52619e72dbac8000,true,85535059435,2,
   ⟨true,1752,10674144169,140,80,428005,17996321528,28668368545,0,0⟩,⟨true,1752,10674144169,140,80,428005,17996321528,48339669438,0,0⟩,
   25638834,218141607462,776940780,0x32ca3d49c7656b2,0x86730072f8f6fc9b56,0xb6f4b8d91c1698ce,0xb6f4c52af50,648939611980,
   25616808,217890162728,775546330,0x32bb408cd6f12a0,0x8641a8d10cad5c6f90,0xb693a89b539ddaf5,0xb693b4e690c,647387124870,
   38444522435,0x8d689768ebc3,38424907060,0x8d52c8dd9a2f,38408991299,0x8d3de561c520,47744753951,0xbf74967507b3,47684517585,0xbf23f8b1814b,51550198916,0xd53a877f2f37,51486457440,0xd4e2c337be7f,68821094681,352517813228988,68720600035,351841442884115⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 17843600775 1670 17838357900 1669 18506070527 (-1524) 1734 (-420) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x8d4eba08ae27365036) 8446335386870080 0x4a91462bbf66de 0x2547a4803955ea (-8685376951495478) 601420673827192 (-459765645951770) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x8d4fb58807b14b645e) 8446334439048184 0x4a9157f7fb915e 0x2547b692a8ca14 (-8684454388099324) 600124113058190 (-459794341165980) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x8d5104dad8c2e14c73) 8446305743833974 0x4a916a46b5ea26 0x2547c8e16322dc (-8684543853222424) 600145782811190 (-459736899142910) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x11a9d740a2be0ab74c2) 0x3c03cb673fe0d8 0x95228c53b37c0e 0x4a8f48fe8d1008 (-0x3db69bce4c6610) 0x445fa5323aa60 (-919531290509090) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x11a9f6b08def4d59d12) 0x3c03caf642a648 0x9522afec2bd10e 0x4a8f6d236bf85c (-0x3db4ee342be19c) 0x4439e910d1a8c (-919588680937510) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x11aa209ae8118016d3c) 0x3c03bd99863544 0x9522d489a0829e 0x4a8f91c0e0a9ec (-0x3db517dd3ec3d4) 0x443a8a8497bdc (-919473796891370) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<= n₀)(c:0<= n₁)(g:0<= n₃)(e:0<= E)(h:0<= tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<= t)(i:308826541114<=1000000*t+1241726*n₀+1241726*n₁-1026729*n₃-54409*tau+71386*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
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
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
private lemma uDy5 (t a b v e τ:ℤ)(c:0<=a)(f:0<=b)(j:0<=v)(d:τ<=t)(g:0<=e)(h:308826541114+1098115*v+54409*τ<1000000*t+1241726*(a+b)+71386*(e+v))(i:0<=t):
  308826541114<=1000000*t+1241726*a+1241726*b-1026729*v-54409*τ+71386*e:=by
 linarith
lemma uBPl (d:q=1\/q=2)(b:ResidualWindow f)(p:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)(o:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)(e: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(j: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(cap: ∀ i,f.k i<=3)(up:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))(a:K[X][X])(c:IsReduced ((f.F.coeff 1).coeff 4) a)(r: ¬ (1000000*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)<=308826541114+1098115*count f.k 3+54409*a.natDegree)):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have s:=uqZ b;have h:=b.height;have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic a c).2.1;rw[f.fw] at w;change a.natDegree+4*1048575+(1048575-1)<= f.WF at w;have upper:=b.weightCap;have m:(three f).card=count f.k 3:=rfl;have wl:=b.lower
 have l:=uDy5 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) a.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega) (by omega)
 have g:=uAYa.cross_pass q d _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) l
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAYa.ugZ d f b cap upper (by omega) a c S P Az e j g
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩;unfold uhT escapeReserve denominatorReserve;omega
end
