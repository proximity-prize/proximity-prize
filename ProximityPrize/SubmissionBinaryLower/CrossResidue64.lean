import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQe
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem K3:PU 1048575 2758 15305 2759=![3807420,7000576240,0,7340625730569880,15185919480116439250,0,0,0]:=
 AGC (by decide+kernel)
private theorem ulX:PU 1048575 2758 15305 15305=![38415561,319564004818,0,335086775135770258,3451225446020549987515,0,0,0]:=AGB K3 (by decide+kernel)
private theorem ulY:PU 1048575 2758 15305 15306=![38418319,319606216008,0,335131036730522605,3451902869728234658350,0,0,0]:=AG9 ulX (by decide+kernel)
theorem ufc:PU 1048575 2758 15305 18064=![42221601,381313832118,3498385100,399836093300097558,4503416906673114083925,61203146147534769910,58367931128920,4825147173420]:=AI6 ulY (by decide+kernel)
private theorem K2:PU 1048575 2757 15301 2758=![3804661,6992966918,0,7332646789558391,15163913560806752588,0,0,0]:=
 AGC (by decide+kernel)
private theorem ulS:PU 1048575 2757 15301 15302=![38394741,319324097414,0,334835214275622263,3447948443698766589260,0,0,0]:=AGB K2 (by decide+kernel)
private theorem ulT:PU 1048575 2757 15301 18058=![42195265,380970496956,3494581818,399476080690011801,4498138460144151640223,61120119438810730025,58288750603720,4818154206502]:=AI6 ulS (by decide+kernel)
theorem ufa:PU 1048575 2757 15301 18059=![42195265,380970496956,3494581818,399476080690011801,4498138460144151640223,61120119438810730025,58288750603720,4818154206502]:=AG9 ulT (by decide+kernel)
theorem RUG:Qc 5147 2758=57005194718/\Sv 5147 2758=253180551118882:=
 ubt.O3 (by decide+kernel)
theorem RUF:Qc 5147 2757=56989091485/\Sv 5147 2757=253086142704316:=
 ubt.O3 (by decide+kernel)
theorem RUH:Qc 5148 2758=57029791573/\Sv 5148 2758=253326737526395:=
 ubt.O3 (by decide+kernel)
theorem Mqc:Qc 5146 2757=56964507683/\Sv 5146 2757=252940066064483:=
 ubt.O3 (by decide+kernel)
theorem RU1:Qc 6406 2758=92341608150/\Sv 6406 2758=485873383415007:=
 ubt.O3 (by decide+kernel)
theorem RUz:Qc 6404 2757=92251381894/\Sv 6404 2757=485242115822807:=
 ubt.O3 (by decide+kernel)
theorem RUu:Qc 6295 2758=88874655684/\Sv 6295 2758=461175468915366:=
 ubt.O3 (by decide+kernel)
theorem RUt:Qc 6292 2757=88755853550/\Sv 6292 2757=460350329335351:=
 ubt.O3 (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uAQe
namespace ProximityPrize.SubmissionBinaryLower.uAQe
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def SI:UgZCore.SG:=
  ⟨5147,2758,1259,1148,1,15305,26337,28172400971,229476275,658217276,658333112,5936200000000000000,true,188853644805,3,⟨true,820,10927458342,165,155,427930,9015723438,19941084628,0,0⟩,⟨true,820,10927458342,165,155,427930,9015723438,35375409847,0,0⟩,42221601,381313832118,3498385100,399836093300097558,4503416906673114083925,61203146147534769910,58367931128920,4825147173420,42195265,380970496956,3494581818,399476080690011801,4498138460144151640223,61120119438810730025,58288750603720,4818154206502,57005194718,253180551118882,56989091485,253086142704316,56964507683,252940066064483,57029791573,253326737526395,56964507683,252940066064483,92341608150,485873383415007,92251381894,485242115822807,88874655684,461175468915366,88755853550,460350329335351⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RUG,RUF,Mqc,RUH,Mqc,RU1,RUz,RUu,RUt⟩
private theorem _aw:SI.checkAW 18940410225 2758 18935167350 2757 20481366775 (-2518) (-222) (-2516)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-8033385218813189404108) 27773271249120124 64718133231396284 32355459209019662 (-30676684568571062) 3006511548756 (-2503324214087004)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-8034022448264553505102) 27773269687895319 64718484233227840 32355812030052566 (-30675099734980036) 3358766976646 (-2503453513614270)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-8034510528345178381359) 27773140388368053 64718838569798652 32356166366623378 (-30675068494821688) 3712822104590 (-2503194773838304)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-16066770425422220214356) 55546542456044983 129436266364468390 64710918368882750 (-61353369090535956) 6013023093012 (-5006648424370726)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-16068044884324948416344) 55546539333595373 129436968368131502 64711624010948558 (-61350199423353904) 6717533948792 (-5006907023425258)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-16069021044486198168858) 55546280734540841 129437677041273126 64712332684090182 (-61350136943037208) 7425644204680 (-5006389543873326)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (saved:1000000*t+2434298*n₀+1217079*LG-1122903*Lc-74742*MW+31034*E<295767*1000000)
  (row:289742*1000000<=1000000*t+2325379*n₀+1162566*LG-1100485*Lc-89951*MW+135*E):
  udx q t n₀ LG Lc E MW:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.AVy _aw;linarith only[row,Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk,saved]
 . apply UgZCore.AVz _aw;linarith only[row,Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKD];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk,saved]
   . rw [UgZCore.UH AKG];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKE];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk,saved]
   . rw [UgZCore.UH AKH];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKF];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk,saved]
   . rw [UgZCore.UH AKI];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk,saved]
theorem ugZ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ ASK rfl rfl hq f Wv US hi n3 d red S P Az native O1 pass
