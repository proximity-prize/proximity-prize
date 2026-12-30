import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQM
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
private theorem K3:PU 1048575 2632 15373 2633=![3467661,6084589168,0,6380145044541016,12596001354185100838,0,0,0]:=
 AGC (by decide+kernel)
private theorem ulX:PU 1048575 2632 15373 15373=![37005711,308010887478,0,322972469167258386,3338376548471848388218,0,0,0]:=AGB K3 (by decide+kernel)
private theorem ulY:PU 1048575 2632 15373 15374=![37008343,308051349214,0,323014896328622190,3339028781223494147110,0,0,0]:=AG9 ulX (by decide+kernel)
theorem ufc:PU 1048575 2632 15373 18006=![40472055,364339555202,3040561412,382037295844828862,4299589735369990844608,53209606383851528842,50744689111928,4002138525252]:=AI6 ulY (by decide+kernel)
private theorem K2:PU 1048575 2631 15369 2632=![3465028,6077659112,0,6372878364535844,12576875452411488134,0,0,0]:=
 AGC (by decide+kernel)
private theorem ulS:PU 1048575 2631 15369 15370=![36985075,307774845320,0,322724961305346035,3335157365741906563610,0,0,0]:=AGB K2 (by decide+kernel)
private theorem ulT:PU 1048575 2631 15369 18000=![40446155,364005281540,3037097700,381686784893998215,4294476293339670450400,53134660863768532370,50673215417440,3996060866140]:=AI6 ulS (by decide+kernel)
theorem ufa:PU 1048575 2631 15369 18001=![40446155,364005281540,3037097700,381686784893998215,4294476293339670450400,53134660863768532370,50673215417440,3996060866140]:=AG9 ulT (by decide+kernel)
theorem RUJ:Qc 5180 2632=55739913866/\Sv 5180 2632=245946635347210:=
 ubt.O3 (by decide+kernel)
theorem RUI:Qc 5180 2631=55723247650/\Sv 5180 2631=245850925128410:=
 ubt.O3 (by decide+kernel)
theorem RUK:Qc 5181 2632=55763726803/\Sv 5181 2632=246087938670938:=
 ubt.O3 (by decide+kernel)
theorem Mqd:Qc 5179 2631=55699447706/\Sv 5179 2631=245709730007154:=
 ubt.O3 (by decide+kernel)
theorem RUy:Qc 6385 2632=88253786601/\Sv 6385 2632=458855623108050:=
 ubt.O3 (by decide+kernel)
theorem RUx:Qc 6383 2631=88166076460/\Sv 6383 2631=458250035340762:=
 ubt.O3 (by decide+kernel)
theorem RUw:Qc 6375 2632=87952503556/\Sv 6375 2632=456712501376570:=
 ubt.O3 (by decide+kernel)
theorem RUv:Qc 6372 2631=87834921262/\Sv 6372 2631=455895343285618:=
 ubt.O3 (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uAQM
namespace ProximityPrize.SubmissionBinaryLower.uAQM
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
  ⟨5180,2632,1205,1195,1,15373,25901,27696433735,219019031,689580531,689691075,5936200000000000000,true,175721361480,3,⟨true,783,10742807286,165,161,427924,8605860618,19346570752,0,0⟩,⟨true,783,10742807286,165,161,427924,8605860618,34391312597,0,0⟩,40472055,364339555202,3040561412,382037295844828862,4299589735369990844608,53209606383851528842,50744689111928,4002138525252,40446155,364005281540,3037097700,381686784893998215,4294476293339670450400,53134660863768532370,50673215417440,3996060866140,55739913866,245946635347210,55723247650,245850925128410,55699447706,245709730007154,55763726803,246087938670938,55699447706,245709730007154,88253786601,458855623108050,88166076460,458250035340762,87952503556,456712501376570,87834921262,455895343285618⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RUJ,RUI,Mqd,RUK,Mqd,RUy,RUx,RUw,RUv⟩
private theorem _aw:SI.checkAW 18879592875 2632 18874350000 2631 20352333919 (-2410) (-20) (-2408)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-8111984090544422876502) 27890516874742145 65640129357970834 32816455896032370 (-30852865443375904) 3319844005680 (-2388452075448796)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-8112509066107185471192) 27890515378234410 65640434982295024 32816763281552416 (-30851359429412352) 3626714216144 (-2388564448063696)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-8112933538272101517908) 27890403005619510 65640743841494064 32817072140751456 (-30851356866265472) 3935317100496 (-2388339574676552)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-16223968169325764316008) 55781033709038135 131280258620752418 65632911744475378 (-61705730842009902) 6639688006604 (-4776904147433880)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-16225018120451289505388) 55781030716022665 131280869869400798 65633526515515470 (-61702718814082798) 7253428427532 (-4777128892663680)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-16225867064781121598820) 55780805970792865 131281487587798878 65634144233913550 (-61702713687789038) 7870634196236 (-4776679145889392)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (saved:1000000*t+2434298*n₀+1217079*LG-1122903*Lc-74742*MW+31034*E<295767*1000000)
  (row:291180*1000000<=1000000*t+2350477*n₀+1175133*LG-1103560*Lc-85519*MW+146*E):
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
