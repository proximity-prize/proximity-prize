import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecU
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma uwF:oN 1048575 2770 14285 2771 = ![3840606,7092319080,0,7436824933151460,15451863004855446015,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2770 14285 14285 = ![35740143,279115623726,0,292673617429445610,2817343212461247075570,0,0,0]:=by
 apply Iq 1048575 2770 14285 2771 5757 0 2770 0 2771 0 0 (by decide) _ _ uwF
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2770 14285 14286 = ![35742913,279155193176,0,292715108961644295,2817935918998705290795,0,0,0]:=by
 rw[show (14286:ℕ)=14285+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2770 14285 17056 = ![39579363,337503121356,3544239930,353897280668343000,3750160172759991095685,58236930931094803965,55539125283180,4909657883130]:=by
 apply Iq 1048575 2770 14285 14286 1385 1 2770 2 2768 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uvX:oN 1048575 2769 14281 2770 = ![3837835,7084643410,0,7428776421319045,15429568627079656465,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2769 14281 14282 = ![35720319,278898763630,0,292446223397675629,2814554569070163608425,0,0,0]:=by
 apply Iq 1048575 2769 14281 2770 5756 0 2769 0 2770 0 0 (by decide) _ _ uvX
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2769 14281 17050 = ![39553999,337187951190,3540403480,353566801166429349,3745574727055768787485,58157186870033303740,55463075337600,4902573239720]:=by
 apply Iq 1048575 2769 14281 14282 1384 1 2768 2 2768 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2769 14281 17051 = ![39553999,337187951190,3540403480,353566801166429349,3745574727055768787485,58157186870033303740,55463075337600,4902573239720]:=by
 rw[show (17051:ℕ)=17050+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,742,11122003653,156,167,427679,7631271321,(if q=1 then 18751177822 else 33687820268),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 4788 25365 27110095371 238220000 q (777777436*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma uqL:rankKerD 4802 2770=49011866658/\tH 4802 2770=206988566716212:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqK:rankKerD 4802 2769=48998269127/\tH 4802 2769=206911194732828:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqM:rankKerD 4803 2770=49034642246/\tH 4803 2770=207116368211293:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqJ:rankKerD 4801 2769=48975505914/\tH 4801 2769=206783492565085:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqQ:rankKerD 6067 2770=82252904158/\tH 6067 2770=414941248362317:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqP:rankKerD 6065 2769=82169525570/\tH 6065 2769=414381177303725:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqO:rankKerD 5519 2770=66764260380/\tH 5519 2770=312962786511705:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqN:rankKerD 5516 2769=66665060654/\tH 5516 2769=312341282975300:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.ecU
namespace ProximityPrize.SubmissionBinaryLower.ecU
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def tT:sN.qZ:=
 ⟨4788,2770,1293,757,0,14285,25365,27111798621,238220000,777661096,777777436,5936200000000000000,true,177786263461,3,
  ⟨true,741,10645092089,163,168,427678,7612093683,18255088620,0,0⟩,⟨true,741,10645092089,163,168,427678,7612093683,32705230686,0,0⟩,
  39579363,337503121356,3544239930,353897280668343000,3750160172759991095685,58236930931094803965,55539125283180,4909657883130,
  39553999,337187951190,3540403480,353566801166429349,3745574727055768787485,58157186870033303740,55463075337600,4902573239720,
  48693590231,205204928397988,48680088194,205128200230532,48657402527,205001241651383,48693590231,205204928397988,48634722399,204874336102620,82670397731,417803277840415,82586732745,417240289977835,67461521815,317371749618695,67361674377,316743875833548⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 17883446625 2770 17878203750 2769 19561442567 (-2586) (-1072) (-2586)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-8874225655505045647390) 30759268867355718 70557963941719376 35274696714940946 (-33873178410533448) 44311678920 (-2983399567657470)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-8874942089744629463858) 30759267403857755 70558327959803872 35275062411764800 (-33871981093910512) 411686832246 (-2983530562586230)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-8875455069625066816213) 30759136408928995 70558695039012772 35275429490973700 (-33871828924957712) 778766041146 (-2983268430780060)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-17748451299599094479872) 61518537695157437 141115927792707162 70549393384521636 (-67746356777508780) 88623357840 (-5966799131478490)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-17749884168078262112808) 61518534768161511 141116655828876154 70550124778169344 (-67743962144262908) 823373664492 (-5967061121336010)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-17750910127839136817518) 61518272778303991 141117389987293954 70550858936587144 (-67743657806357308) 1557532082292 (-5966536857723670)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:288648*1000000<=1000000*t+2294668*n₀+1147192*n₁-1103801*n₃-96674*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b]
 ·apply sN.agm Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acz];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acC];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acA];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acD];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acB];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acE];linarith only[f,d,e,k,h,l,g,j,c,a,b]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
