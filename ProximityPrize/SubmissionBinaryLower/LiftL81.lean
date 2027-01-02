import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2.LiftL81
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
private theorem cp5:oN 1048575 4576 29207 4577 = ![10476753, 31961081152, 0, 33513574688417824, 115026966724322076424, 0, 0, 0]:=awh (by decide+kernel)
private theorem cp6:oN 1048575 4576 29207 29207 = ![123195948, 1935957369652, 0, 2029996225028963884, 39813710688642854324944, 0, 0, 0]:=avX cp5 (by decide+kernel)
private theorem cp7:oN 1048575 4576 29207 29208 = ![123200524, 1936091020884, 0, 2030136368359090684, 39817803854885867772544, 0, 0, 0]:=avY cp6 (by decide+kernel)
private theorem Vi:oN 1048575 4576 29207 33784 = ![133670412, 2257860343044, 15975303344, 2367535603402873596, 50199809754592835338584, 527586441783200055256, 503146171335808, 36555486567600]:=avZ cp7 (by decide+kernel)
private theorem ufa0:oN 1048575 4575 29203 4576 = ![10472176, 31940136800, 0, 33491612974991600, 114926469923683675400, 0, 0, 0]:=awh (by decide+kernel)
private theorem cp3:oN 1048575 4575 29203 29204 = ![123157590, 1935140442710, 0, 2029139616004853600, 39792759717300961267250, 0, 0, 0]:=avX ufa0 (by decide+kernel)
private theorem cp4:oN 1048575 4575 29203 33778 = ![133622902, 2256723782502, 15964833456, 2366343834608048400, 50167299854107974491450, 527165340937915479800, 502744577846368, 36523546430800]:=avZ cp3 (by decide+kernel)
private theorem VA:oN 1048575 4575 29203 33779 = ![133622902, 2256723782502, 15964833456, 2366343834608048400, 50167299854107974491450, 527165340937915479800, 502744577846368, 36523546430800]:=avY cp4 (by decide+kernel)
end
section
private def tT:sN.qZ :=
 ⟨9996,4576,0,2316,0,29207,47511,51161625375,393536000,477178538,477370730,5939900000000000000,false,0,2,⟨true,1210,10232319181,320,131,427715,12439212778,22669434807,0,0⟩,⟨true,1210,10232319181,320,131,427715,12439212778,39120409383,0,0⟩,133670412,2257860343044,15975303344,2367535603402873596,50199809754592835338584,527586441783200055256,503146171335808,36555486567600,133622902,2256723782502,15964833456,2366343834608048400,50167299854107974491450,527165340937915479800,502744577846368,36523546430800,368619897022,3065706686873636,368555241106,3065024814551180,368474235310,3064110527490560,368619897022,3065706686873636,368393238665,3063196423358430,368619897022,3065706686873636,368393238665,3063196423358430,580823310172,5712529191588128,580411013545,5707108473231440⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.bGu
private theorem adI:sN.Cert tT :=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel))⟩
private theorem acz:tT.DN 1 5 0 (-18870234098697258034104) 63759723761403166 154604517819217488 77297892431772600 (-72152740971554640) 0 (-4995684090011472)=true:=by decide+kernel
private theorem acA:tT.DN 1 42 0 (-18869053899870524231958) 63759718817355792 154604505831036854 77297886438020870 (-72145529459459392) 0 (-4996274788849344)=true:=by decide+kernel
private theorem acB:tT.DN 1 42 37 (-18868004444284329735334) 63759128118517920 154604505831036854 77297886438020870 (-72147323830744384) 0 (-4995093003787744)=true:=by decide+kernel
private theorem acC:tT.DN 2 10 0 (-37740468157853649028250) 127519447389183430 309209035314430094 154595784701551910 (-144305481791899060) 0 (-9991368169553056)=true:=by decide+kernel
private theorem acD:tT.DN 2 84 0 (-37738107760200181423958) 127519437501088682 309209011338068826 154595772714048450 (-144291058767708564) 0 (-9992549567228800)=true:=by decide+kernel
private theorem acE:tT.DN 2 84 74 (-37736008849027792430710) 127518256103412938 309209011338068826 154595772714048450 (-144294647510278548) 0 (-9990185997105600)=true:=by decide+kernel
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (row:eDm t n₀ n₁ n₃ E tau):
  MC q t n₀ n₁ n₃ E tau:=by
 obtain⟨n0,n1,n2,n3,n4,n5⟩:=row
 refine⟨?_,?_,?_⟩
 . rcases hq with rfl | rfl
   . rw [sN.CI acz];linarith only[n0]
   . rw [sN.CI acC];linarith only[n3]
 . rcases hq with rfl | rfl
   . rw [sN.CI acA];linarith only[n1]
   . rw [sN.CI acD];linarith only[n4]
 . rcases hq with rfl | rfl
   . rw [sN.CI acB];linarith only[n2]
   . rw [sN.CI acE];linarith only[n5]
theorem pay{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99879)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (row:eDm ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 have pass:=abt q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) row
 refine ass.cdU adI rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 51161625375 393536000 5939900000000000000 ⟨true,1210,10232319181,320,131,427715,12439212778,(if q=1 then 22669434807 else 39120409383),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl<;>decide+kernel
 . change 2*((9996:ℤ)*1476421+2316*(count f.k 3:ℤ)+0*(tM f:ℤ))-1+4576*((f.WF:ℤ)-1048574)<=(51161625375:ℤ)
   change count f.k 3<=99879 at n3
   omega
 . right;change 2*(0:ℤ)*(tM f:ℤ)+4576*86000<=(393536000:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.ut2.LiftL81
