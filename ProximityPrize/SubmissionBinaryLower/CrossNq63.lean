import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecH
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
private lemma nV5:oN 1048575 2840 17911 2841 = ![4037061,7643502160,0,8014781455670920,17073488195942977330,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2840 17911 17911 = ![46843396,451780634720,0,473725814455476920,5698537654417299812630,0,0,0]:=by
 apply Iq 1048575 2840 17911 2841 7535 0 2840 0 2841 0 0 (by decide) _ _ nV5
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2840 17911 17912 = ![46846236,451831501960,0,473779152567628540,5699492993344047478450,0,0,0]:=by
 rw[show (17912:ℕ)=17911+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2840 17911 20752 = ![50879036,527882716020,3819733260,553524546715157900,7205239746455946180040,77426998535500334630,73840218077920,5424975658060]:=by
 apply Iq 1048575 2840 17911 17912 1420 1 2840 2 2838 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nS3:oN 1048575 2839 17907 2840 = ![4034220,7635433720,0,8006321095232140,17049460772296842130,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2839 17907 17908 = ![46819806,451471713858,0,473401887817490676,5693672606248499947888,0,0,0]:=by
 apply Iq 1048575 2839 17907 2840 7534 0 2839 0 2840 0 0 (by decide) _ _ nS3
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2839 17907 20746 = ![50849766,527451908038,3815700460,553072812302413216,7197667098904627154898,77327247904619283230,73745088361560,5417340224340]:=by
 apply Iq 1048575 2839 17907 17908 1419 1 2838 2 2838 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2839 17907 20747 = ![50849766,527451908038,3815700460,553072812302413216,7197667098904627154898,77327247904619283230,73745088361560,5417340224340]:=by
 rw[show (20747:ℕ)=20746+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,761,10820763120,186,167,427679,7823734634,(if q=1 then 18642400602 else 33374042445),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 6102 29271 31447873795 244240000 q (758629013*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.ecH
namespace ProximityPrize.SubmissionBinaryLower.ecH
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
 ⟨6102,2840,1178,1434,0,17911,29271,31451100295,244240000,758509733,758629013,5936200000000000000,true,221840161905,3,
  ⟨true,759,10999252825,183,167,427679,7804054994,18801210667,0,0⟩,⟨true,759,10999252825,183,167,427679,7804054994,33701502401,0,0⟩,
  50879036,527882716020,3819733260,553524546715157900,7205239746455946180040,77426998535500334630,73840218077920,5424975658060,
  50849766,527451908038,3815700460,553072812302413216,7197667098904627154898,77327247904619283230,73745088361560,5417340224340,
  84982563713,432982547685672,84958621507,432827247119108,84927999629,432615823560670,84982563713,432982547685672,84897383430,432404469297390,125011229300,733368314685210,124900249639,732505462899212,134752917236,813189015394330,134597209609,811932680563502⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 21758979825 2840 21753736950 2839 22959131995 (-2356) 512 (-2356)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-11388568680987468419874) 38569514776465376 92898558130132590 46444996210747342 (-43316820231215626) 49306273760 (-3058842004061140)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-11389055056676698333512) 38569512895024034 92898905466941726 46445345813575450 (-43314750176157182) 401174700594 (-3058983184978160)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-11389530291690057175772) 38569371714107014 92899257014183326 46445697360817050 (-43314826573520382) 752721942194 (-3058700673930520)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-22777137346961327549430) 77139029502080986 185797116137789026 92889992360262286 (-86633640405322924) 98612547520 (-6117684004089480)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-22778110098339787376706) 77139025739198302 185797810811407298 92890691565918502 (-86629500295206036) 802349401188 (-6117966365923520)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-22779060568366505061226) 77138743377364262 185798513905890498 92891394660401702 (-86629653089932436) 1505443884388 (-6117401343828240)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:295460*1000000<=1000000*t+2409906*n₀+1204858*n₁-1123419*n₃-78860*tau+147*E):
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
