import ProximityPrize.SubmissionBinaryLower.CrossPlan432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQY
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
  ⟨5600,3600,1620,1400,1,16487,30887,33451421603,299357223,504758028,504909228,5936200000000000000,true,320140217430,3,
   ⟨true,1068,11035516506,194,127,427958,11754693146,22788112500,0,0⟩,⟨true,1068,11035516506,194,127,427958,11754693146,39699990807,0,0⟩,
   59365044,596217976092,7779239400,625179157438428900,7756291686018979542600,149171196874342859700,142260894907200,14004574919400,
   59334158,595759444878,7772759400,624698353155963008,7748411291605411139778,149010262868732489700,142107416110800,13989022920600,
   84409762200,428567734765100,84392078400,428442867754300,84358242200,428217140950500,84443613201,428793604932500,84358242200,428217140950500,148691703210,910447663608560,148568091429,909438606967962,138853102900,830354200591300,138691094897,829059920252908⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RUU,RUT,Mqg,RUV,Mqg,RVg,RVf,RVS,RVR⟩
private theorem _aw:SI.checkAW 21062726025 3600 21057483150 3599 23333364479 (-3240) (-440) (-3238)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-8526710372001939051068) 29948796588338914 68308288316947252 34150552867217252 (-33736091387958308) 1783849905938 (-3270717412920600)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-8528243764550011929234) 29948794392975068 68309060567706358 34151327621855158 (-33733190245651180) 2557642341824 (-3271005005018400)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-8529391422654722018634) 29948506800877268 68309837390106358 34152104444255158 (-33733084751251180) 3333985221824 (-3270429581062800)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-17053420727112346813874) 59897593117343670 136616576498564102 68301105666776502 (-67472182709079412) 3567699808508 (-6541434819361200)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-17056487512208492570206) 59897588726615978 136618121000082314 68302655176052314 (-67466380424465156) 5115284680280 (-6542010003556800)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-17058782828417912749006) 59897013542420378 136619674644882314 68304208820852314 (-67466169435665156) 6667970440280 (-6540859155645600)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (row:284810*1000000<=1000000*t+2280921*n₀+1140374*LG-1126357*Lc-109203*MW+126*E):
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
