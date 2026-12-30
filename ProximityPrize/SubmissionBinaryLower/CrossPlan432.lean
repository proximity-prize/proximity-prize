import ProximityPrize.SubmissionBinaryLower.GroupOfCrossPlan430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb AEF AOD)
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def SI:UgZCore.SG:=
  ⟨5200,3400,1560,1300,1,15505,29105,31326204403,282758423,534359732,534502532,5936200000000000000,true,277080312860,3,
   ⟨true,1010,11076670233,181,131,427954,11104066882,22178639963,0,0⟩,⟨true,1010,11076670233,181,131,427954,11104066882,38806354810,0,0⟩,
   52728153,498399682256,6553556100,522609357196905200,6100909496638342925700,118232655486408373050,112755570366600,11142683036100,
   52699049,497992836350,6547776100,522182748826840299,6094328290623164297750,118097482301282138050,112626659030000,11129581703900,
   68453028700,324353179903550,68437885200,324252878672550,68408308700,324069063289050,68482619001,324537120090450,68408308700,324069063289050,122884050280,705915924011030,122775192539,705082188603032,112662844350,628177232166450,112521684347,627126188951858⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RUM,RUL,Mqe,RUN,Mqe,RUd,RUc,RVA,RU9⟩
private theorem _aw:SI.checkAW 19823310375 3400 19818067500 3399 21900378239 (-3120) (-520) (-3118)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-7989002051417551330192) 28159751496662322 63210034309604660 31601420949987660 (-31029952809482424) 1891798698544 (-3088503084283900)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-7990400243491659340556) 28159749546797509 63210697576851186 31602086405895186 (-31027482094858976) 2556396187052 (-3088745351999600)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-7991352629397810251656) 28159507279081809 63211364820051186 31602753649095186 (-31027370887658976) 3223211667052 (-3088260602708200)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-15978004087885375116156) 56319502940625595 126420068500916918 63202841840835918 (-62059905560894644) 3783597393684 (-6177006162787800)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-15980800472033591136884) 56319499040895969 126421395035409970 63204172752650970 (-62054964131647748) 5112792370700 (-6177490698219200)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-15982705243845892959084) 56319014505464569 126422729521809970 63205507239050970 (-62054741717247748) 6446423330700 (-6176521199636400)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (row:283796*1000000<=1000000*t+2244772*n₀+1122289*LG-1101832*Lc-109671*MW+128*E):
  udx q t n₀ LG Lc E MW:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.AVy _aw;linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk]
 . apply UgZCore.AVz _aw;linarith only[Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKD];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKG];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKE];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKH];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKF];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
   . rw [UgZCore.UH AKI];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl]
theorem ugZ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ ASK rfl rfl hq f Wv US hi n3 d red S P Az native O1 pass
