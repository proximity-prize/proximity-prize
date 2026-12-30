import ProximityPrize.SubmissionBinaryLower.CrossPlan434
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQa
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
  ⟨4800,3000,1380,1200,1,14235,26235,28276392003,249560823,605339938,605465938,5936200000000000000,true,199027933430,3,
   ⟨true,891,10836373676,167,144,427941,9802896952,20637173476,0,0⟩,⟨true,891,10836373676,167,144,427941,9802896952,36374000984,0,0⟩,
   42715118,368086848806,4502249500,385966603424751450,4116016681594485869500,74285259066844274750,70844020882000,6754499249500,
   42688884,367754061660,4497749500,385617651203823384,4111113265293180432660,74189787902600249750,70752972385000,6745499250500,
   52038721900,224615211223650,52025578600,224536973325850,52001281900,224398780662550,52063031201,224753507569950,52001281900,224398780662550,91295568790,475537296877190,91206267069,474917337023392,85527002500,435471746623250,85410029497,434675651528758⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RTg,RTf,Mqa,RTi,Mqa,RUm,RUl,RUB,RT9⟩
private theorem _aw:SI.checkAW 18072190125 3000 18066947250 2999 19964075519 (-2760) (-360) (-2758)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-7364707793640541607290) 25840918469031996 58823287365046672 29408038201537672 (-28767258245085148) 2026944638878 (-2723961165750500)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-7365623862153043696534) 25840916889543288 58823743628959298 29408496263406098 (-28765481657639700) 2484337817256 (-2724127582482000)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-7366287949438424371034) 25840750472811788 58824203168959298 29408955803406098 (-28765421717639700) 2943544817256 (-2723794582519000)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-14729415575115438507142) 51681836895375108 117646574632918542 58816076354493942 (-57534516442647292) 4053889274492 (-5447922327001000)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-14731247712140442685630) 51681833736397692 117647487160743794 58816992478230794 (-57530963267756396) 4968675631248 (-5448255160464000)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-14732575886711204034630) 51681500902934692 117648406240743794 58817911558230794 (-57530843387756396) 5887089631248 (-5447589160538000)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (row:285071*1000000<=1000000*t+2276421*n₀+1138094*LG-1113172*Lc-105408*MW+125*E):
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
