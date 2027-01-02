import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2.LiftM80
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private lemma cp5:oN 1048575 5538 27543 5539 = ![15343030,56646466760,0,59398040559633620,246724610974578149075,0,0,0]:=awh (by decide+kernel)
private lemma cp6:oN 1048575 5538 27543 27543 = ![137212184,2072423213998,0,2173090805869496582,40364288530907747887973,0,0,0]:=avX cp5 (by decide+kernel)
private lemma cp7:oN 1048575 5538 27543 27544 = ![137217722,2072575747132,0,2173250748285148679,40368693824862053595644,0,0,0]:=avY cp6 (by decide+kernel)
private lemma Vi:oN 1048575 5538 27543 33082 = ![152552444,2523255558428,28315563250,2645822274799057332,54284732024234084778988,900000644599445153765,858308430207280,78412871612530]:=avZ cp7 (by decide+kernel)
private lemma ufa0:oN 1048575 5537 27539 5538 = ![15337491,56615791778,0,59365875555720461,246546481182907074533,0,0,0]:=awh (by decide+kernel)
private lemma cp3:oN 1048575 5537 27539 27540 = ![137173566,2071601723666,0,2172229411812462692,40343832315322352776508,0,0,0]:=avX ufa0 (by decide+kernel)
private lemma cp4:oN 1048575 5537 27539 33076 = ![152502750,2522052350370,28300228528,2644560621123481620,54250741187079090770340,899379698540587735640,857716249253344,78356255820752]:=avZ cp3 (by decide+kernel)
private lemma VA:oN 1048575 5537 27539 33077 = ![152502750,2522052350370,28300228528,2644560621123481620,54250741187079090770340,899379698540587735640,857716249253344,78356255820752]:=avY cp4 (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨9264,5538,0,1750,0,27543,49695,53340195395,476268000,393428457,393661053,5939900000000000000,false,0,2,⟨true,1464,10871849691,314,114,427732,15050363413,25920115952,0,0⟩,⟨true,1464,10871849691,314,114,427732,15050363413,44316200512,0,0⟩,152552444,2523255558428,28315563250,2645822274799057332,54284732024234084778988,900000644599445153765,858308430207280,78412871612530,152502750,2522052350370,28300228528,2644560621123481620,54250741187079090770340,899379698540587735640,857716249253344,78356255820752,361596151225,2974917889537320,361546292344,2974359510881032,361459025497,2973409122864679,361596151225,2974917889537320,361371769725,2972458940023776,361596151225,2974917889537320,361371769725,2972458940023776,531307214600,4972631011179320,530911647903,4967682518903923⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.bGu
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel))⟩
private lemma acz:tT.DN 1 5 0 (-17249526357144197546760) 59996398958395380 137320526871642302 68655906420879626 (-66267896648126526) 0 (-6032665350507380)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-17249131602012839807250) 59996393315793630 137320513956968496 68655899963952498 (-66260693492986698) 0 (-6033712458962916)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-17247167336124836921185) 59995346207338094 137320513956968496 68655899963952498 (-66262679339485698) 0 (-6031617674667130)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-34499052670448792086430) 119992797764288010 274641053394239366 137311812667247708 (-132535793127811658) 0 (-12065330685680038)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-34498263160186076607410) 119992786479084510 274641027564891754 137311799753393452 (-132521386817532002) 0 (-12067424902591110)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-34494334628410070835280) 119990692262173438 274641027564891754 137311799753393452 (-132525358510530002) 0 (-12063235333999538)=true:=by decide+kernel
lemma abt(q:ℕ)(g:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (b:0<=n₀)(c:0<=n₁)(e:0<=n₃)(d:0<=E)(f:0<=tau)
  (a:bPW t n₀ n₁ n₃ E tau):
  MC q t n₀ n₁ n₃ E tau:=by
 unfold bPW at a
 refine⟨?_,?_,?_⟩
 . rcases g with rfl | rfl
   . rw[sN.CI acz];linarith only[a,b,c,e,d,f]
   . rw[sN.CI acC];linarith only[a,b,c,e,d,f]
 . rcases g with rfl | rfl
   . rw[sN.CI acA];linarith only[a,b,c,e,d,f]
   . rw[sN.CI acD];linarith only[a,b,c,e,d,f]
 . rcases g with rfl | rfl
   . rw[sN.CI acB];linarith only[a,b,c,e,d,f]
   . rw[sN.CI acE];linarith only[a,b,c,e,d,f]
lemma pay{c e:I->K}{q:ℕ}(l:q=1\/q=2)
  (f:Model c e q)(b:Xo f)
  (g: ∀ i,f.k i<=3)(o:f.WF<=5677590)(n3:(three f).card<=99879)
  (d:K[X][X])(m:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (n:bPW ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC c e q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 have h:=abt q l _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) n
 refine ass.cdU adI rfl rfl rfl l f b g o n3 d m S P Az a j 53340195395 476268000 5939900000000000000 (tT.pw q) ?_ ?_ ?_ h
 . rcases l with rfl|rfl<;>decide+kernel
 . change 2*((9264:ℤ)*1476421+1750*(count f.k 3:ℤ)+0*(tM f:ℤ))-1+5538*((f.WF:ℤ)-1048574)<=(53340195395:ℤ)
   change count f.k 3<=99879 at n3
   omega
 . right;change 2*(0:ℤ)*(tM f:ℤ)+5538*86000<=(476268000:ℤ)+1
   omega
