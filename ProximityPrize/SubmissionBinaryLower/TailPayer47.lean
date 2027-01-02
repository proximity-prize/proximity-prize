import ProximityPrize.SubmissionBinaryLower.ThinTotal69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u51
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
private lemma cpy:oN 1048575 2276 15267 2277 = ![2593503,3935208552,0,4126359339809124,7044726982889126949,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cpw:oN 1048575 2276 15267 15267 = ![32165238,263323685352,0,276114597755126004,2828816565541249153059,0,0,0]:=by
 apply Iq 1048575 2276 15267 2277 6495 0 2276 0 2277 0 0 (by decide) _ _ cpy
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma cpx:oN 1048575 2276 15267 15268 = ![32167514,263358433044,0,276151033313675954,2829372827213631239709,0,0,0]:=by
 rw[show (15268:ℕ)=15267+1 by decide,Xp,cpw]
 decide+kernel
lemma Vi:oN 1048575 2276 15267 17544 = ![34757602,304867614634,1966308094,319676519469382966,3527701117978230858544,33824693625420666631,32257775535048,2238149863950]:=by
 apply Iq 1048575 2276 15267 15268 1138 1 2276 2 2274 2 (-2) (by decide) _ _ cpx
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma cpl:oN 1048575 2275 15263 2276 = ![2591226,3930026100,0,4120925152794450,7032358773243728925,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cpj:oN 1048575 2275 15263 15264 = ![32145420,263105533630,0,275885849350555450,2825909054209055467375,0,0,0]:=by
 apply Iq 1048575 2275 15263 2276 6494 0 2275 0 2276 0 0 (by decide) _ _ cpl
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma cpk:oN 1048575 2275 15263 17538 = ![34733232,304567026192,1963718006,319361329988906400,3523246187805393987600,33770872613187970375,32206447763428,2234219837850]:=by
 apply Iq 1048575 2275 15263 15264 1137 1 2274 2 2274 2 (-2) (by decide) _ _ cpj
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2275 15263 17539 = ![34733232,304567026192,1963718006,319361329988906400,3523246187805393987600,33770872613187970375,32206447763428,2234219837850]:=by
 rw[show (17539:ℕ)=17538+1 by decide,Xp,cpk]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,1397,11212359832,149,97,427749,14361921321,(if q=1 then 25572184001 else 43964505706),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5183 24371 26103895421 453485680 q (413522346*q)
   (5939999900000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma u0W:rankKerD 5187 2276=49785293922/\tH 5187 2276=212930144684803:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0V:rankKerD 5187 2275=49767600428/\tH 5187 2275=212835133075747:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0U:rankKerD 5186 2275=49746583341/\tH 5186 2275=212712709578915:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0Y:rankKerD 5626 2276=59455078877/\tH 5626 2276=271387825542651:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0X:rankKerD 5624 2275=59387611800/\tH 5624 2275=270979136534625:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0a:rankKerD 6160 2276=72400242530/\tH 6160 2276=355879899684925:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0Z:rankKerD 6158 2275=72322836111/\tH 6158 2275=355376819412543:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0c:rankKerD 6530 2276=82131181665/\tH 6530 2276=423720832574675:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0b:rankKerD 6527 2275=82019433978/\tH 6527 2275=422951308692627:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨5183,2276,985,1335,435,15267,24371,26106899171,456421929,411670123,411765715,5939999900000000000,true,129602549120,2,
  ⟨true,1403,10992387773,152,97,427749,14423196913,25413487534,0,0⟩,⟨true,1403,10992387773,152,97,427749,14423196913,43616474982,0,0⟩,
  34757602,304867614634,1966308094,319676519469382966,3527701117978230858544,33824693625420666631,32257775535048,2238149863950,
  34733232,304567026192,1963718006,319361329988906400,3523246187805393987600,33770872613187970375,32206447763428,2234219837850,
  49701220500,212440518795987,49683559386,212345722269843,49662560503,212223487530287,59271014745,270236555487907,59203692236,269829190805785,72604048470,357263846688757,72526488811,356759260949735,81805803795,421395351940207,81694349220,420628986828195⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 18395151225 2276 18389908350 2275 19435969525 (-1970) 700 (-1100)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-4250165232460600744660) 14298329183668416 34574242551054314 17285261693579272 (-15862494281263958) 472494214225360 (-1066220338949322)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-4250420205886553948996) 14298327898538832 34574428460738164 17285449157180464 (-15861245874038544) 471423017972400 (-1066292996515544)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-4250672375069328579986) 14298255240972610 34574617252252484 17285637948694784 (-15861312957317744) 471528434554000 (-1066147585549844)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-8500330454597871222094) 28596658332603600 69148485018122198 34570523345169880 (-31724988523995324) 944988427302320 (-2132440675308556)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-8500840401449777630766) 28596655762344432 69148856837489898 34570898272372264 (-31722491709544496) 942846034796400 (-2132585990441000)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-8501344739815326892746) 28596510447211988 69149234420518538 34571275855400904 (-31722625876102896) 943056867959600 (-2132295168509600)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:297493*1000000<=1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E):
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
 PC c e q S P Az (5939999900000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
