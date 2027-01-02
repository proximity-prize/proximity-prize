import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2.LiftC80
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
private lemma cp5:oN 1048575 5810 28025 5811 = ![16886766,65408073640,0,68585238113026180,298877321387039835895,0,0,0]:=awh (by decide+kernel)
private lemma cp6:oN 1048575 5810 28025 28025 = ![145961213,2249025036316,0,2358271019822010180,44600237528312100017560,0,0,0]:=avX cp5 (by decide+kernel)
private lemma cp7:oN 1048575 5810 28025 28026 = ![145967023,2249187861566,0,2358441754291653785,44605022361823862047685,0,0,0]:=avY cp6 (by decide+kernel)
private lemma Vi:oN 1048575 5810 28025 33836 = ![162845073,2754890807706,32695594890,2888709155666089650,60526172132534721610755,1060405847192294446445,1011282921735940,94988874943690]:=avZ cp7 (by decide+kernel)
private lemma ufa0:oN 1048575 5809 28021 5810 = ![16880955,65374311730,0,68549836235128885,298671636476456551945,0,0,0]:=awh (by decide+kernel)
private lemma cp3:oN 1048575 5809 28021 28022 = ![145921569,2248160823400,0,2357364827943293149,44578261896819631671385,0,0,0]:=avX ufa0 (by decide+kernel)
private lemma cp4:oN 1048575 5809 28021 33830 = ![162793809,2753616577280,32678716840,2887373029727452709,60489325968409612914565,1059704249396046212420,1010613825205600,94923500631960]:=avZ cp3 (by decide+kernel)
private lemma VA:oN 1048575 5809 28021 33831 = ![162793809,2753616577280,32678716840,2887373029727452709,60489325968409612914565,1059704249396046212420,1010613825205600,94923500631960]:=avY cp4 (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨9408,5810,0,1790,0,28025,51265,55032487315,499660000,374998624,375242644,5939900000000000000,false,0,2,⟨true,1536,10803909538,326,112,427734,15788721379,26590533765,0,0⟩,⟨true,1536,10803909538,326,112,427734,15788721379,45287860382,0,0⟩,162845073,2754890807706,32695594890,2888709155666089650,60526172132534721610755,1060405847192294446445,1011282921735940,94988874943690,162793809,2753616577280,32678716840,2887373029727452709,60489325968409612914565,1059704249396046212420,1010613825205600,94923500631960,388215847481,3273247730220748,388165112944,3272659867655612,388072676537,3271631557010803,388215847481,3273247730220748,387980251749,3270603464965860,388215847481,3273247730220748,387980251749,3270603464965860,572328120596,5486958546649228,571911231035,5481619913961175⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.bGu
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel))⟩
private lemma acz:tT.DN 1 5 0 (-17494638538213741113324) 61044700102966300 138641273227722296 69316279723495234 (-67146303849680760) 0 (-6328739839735110)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-17494382005966997227730) 61044694079595367 138641259547993866 69316272884060922 (-67138351074207784) 0 (-6329948952258190)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-17492110594167161515245) 61043484967072287 138641259547993866 69316272884060922 (-67140586740710784) 0 (-6327530102724180)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-34989277029779911697940) 122089400043138791 277282546085722202 138632559262140892 (-134292607520298982) 0 (-12657479662592170)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-34988763965286423926752) 122089387996396925 277282518726265342 138632545583272268 (-134276701969353030) 0 (-12659897887638330)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-34984221141686752501782) 122086969771350765 277282518726265342 138632545583272268 (-134281173302359030) 0 (-12655060188570310)=true:=by decide+kernel
lemma abt(q:ℕ)(g:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (b:0<=n₀)(c:0<=n₁)(e:0<=n₃)(d:0<=E)(f:0<=tau)
  (a:bAa t n₀ n₁ n₃ E tau):
  MC q t n₀ n₁ n₃ E tau:=by
 unfold bAa at a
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
  (n:bAa ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC c e q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 have h:=abt q l _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) n
 refine ass.cdU adI rfl rfl rfl l f b g o n3 d m S P Az a j 55032487315 499660000 5939900000000000000 (tT.pw q) ?_ ?_ ?_ h
 . rcases l with rfl|rfl<;>decide+kernel
 . change 2*((9408:ℤ)*1476421+1790*(count f.k 3:ℤ)+0*(tM f:ℤ))-1+5810*((f.WF:ℤ)-1048574)<=(55032487315:ℤ)
   change count f.k 3<=99879 at n3
   omega
 . right;change 2*(0:ℤ)*(tM f:ℤ)+5810*86000<=(499660000:ℤ)+1
   omega
