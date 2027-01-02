import ProximityPrize.SubmissionBinaryLower.TailPayer47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.hCL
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private lemma mGz:oN 1048575 2708 17065 2709 = ![3670695,6626828040,0,6948722898628980,14114593387840115625,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma mGq:oN 1048575 2708 17065 17065 = ![42553921,391045845478,0,410040841470510838,4699525706372468867305,0,0,0]:=by
 apply Iq 1048575 2708 17065 2709 7178 0 2708 0 2709 0 0 (by decide) _ _ mGz
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma mGr:oN 1048575 2708 17065 17066 = ![42556629,391092057498,0,410089298235717060,4700352621070713045735,0,0,0]:=by
 rw[show (17066:ℕ)=17065+1 by decide,Xp,mGq]
 decide+kernel
lemma Vi:oN 1048575 2708 17065 19774 = ![46223261,456974711928,3311579350,479172195985160888,5943211991846914585290,63959720681942614735,60996807483820,4484705876070]:=by
 apply Iq 1048575 2708 17065 17066 1354 1 2708 2 2706 2 (-2) (by decide) _ _ mGr
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma lp2:oN 1048575 2707 17061 2708 = ![3667986,6619492068,0,6941030585457066,14093762603770572513,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma lqd:oN 1048575 2707 17061 17062 = ![42531441,390765316604,0,409746685956320993,4695316098817136422275,0,0,0]:=by
 apply Iq 1048575 2707 17061 2708 7177 0 2707 0 2708 0 0 (by decide) _ _ lp2
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma lqk:oN 1048575 2707 17061 19768 = ![46195365,456583436686,3307912718,478761914609142631,5936658209677536087568,63873294814609699375,60914385265800,4478086384002]:=by
 apply Iq 1048575 2707 17061 17062 1353 1 2706 2 2706 2 (-2) (by decide) _ _ lqd
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2707 17061 19769 = ![46195365,456583436686,3307912718,478761914609142631,5936658209677536087568,63873294814609699375,60914385265800,4478086384002]:=by
 rw[show (19769:ℕ)=19768+1 by decide,Xp,lqk]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,726,11170388148,171,172,427674,7460916109,(if q=1 then 18629207105 else 33529061658),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5768 27897 29846051771 232888000 q (795526890*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end
section
private def tT:sN.qZ:=
 ⟨5768,2708,1176,1411,0,17065,27897,29849226521,232888000,795413154,795526890,5936200000000000000,true,202066072012,3,
  ⟨true,724,10916215428,175,173,427673,7442166735,18356285011,0,0⟩,⟨true,724,10916215428,175,173,427673,7442166735,32992592162,0,0⟩,
  46223261,456974711928,3311579350,479172195985160888,5943211991846914585290,63959720681942614735,60996807483820,4484705876070,
  46195365,456583436686,3307912718,478761914609142631,5936658209677536087568,63873294814609699375,60914385265800,4478086384002,
  72279743718,348768245705145,72258422592,348636990445269,72230854150,348456861916751,72279743718,348768245705145,72203291123,348276795844843,108459588930,606862516694945,108358634375,606113899183651,116587502910,670346855156735,116446122368,669259971929173⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 20733473475 2708 20728230600 2707 21964494159 (-2352) 470 (-2352)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-10838734203570945335972) 36743944206613064 87703915426668024 43847673100100460 (-40671823653116738) 44973034176 (-2916421444689530)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-10839220776823274347208) 36743942497384559 87704230739160718 43847990452657862 (-40669954787566358) 364365255576 (-2916543837460096)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-10839644531018734312446) 36743820104613993 87704549824143886 43848309537641030 (-40670018550296838) 683450238744 (-2916298916253580)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-21677468393515988650228) 73487888367030763 175407830743073110 87695346145074866 (-81343647255100094) 89946068352 (-5832842885712428)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-21678441540020646672700) 73487884948573753 175408461368058498 87695980850189670 (-81339909523999334) 728730511152 (-5833087671253560)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-21679289048411566603176) 73487640163032621 175409099538024834 87696619020156006 (-81340037049460294) 1366900477488 (-5832597828840528)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:295074*1000000<=1000000*t+2387812*n₀+1193814*n₁-1107063*n₃-79247*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 ·apply sN.agm Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acz];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acC];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acA];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acD];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acB];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acE];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
