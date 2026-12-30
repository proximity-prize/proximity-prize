import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQN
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
private theorem K3:PU 1048575 2840 17911 2841=![4037061,7643502160,0,8014781455670920,17073488195942977330,0,0,0]:=
 AGC (by decide+kernel)
private theorem ulX:PU 1048575 2840 17911 17911=![46843396,451780634720,0,473725814455476920,5698537654417299812630,0,0,0]:=AGB K3 (by decide+kernel)
private theorem ulY:PU 1048575 2840 17911 17912=![46846236,451831501960,0,473779152567628540,5699492993344047478450,0,0,0]:=AG9 ulX (by decide+kernel)
theorem ufc:PU 1048575 2840 17911 20752=![50879036,527882716020,3819733260,553524546715157900,7205239746455946180040,77426998535500334630,73840218077920,5424975658060]:=AI6 ulY (by decide+kernel)
private theorem K2:PU 1048575 2839 17907 2840=![4034220,7635433720,0,8006321095232140,17049460772296842130,0,0,0]:=
 AGC (by decide+kernel)
private theorem ulS:PU 1048575 2839 17907 17908=![46819806,451471713858,0,473401887817490676,5693672606248499947888,0,0,0]:=AGB K2 (by decide+kernel)
private theorem ulT:PU 1048575 2839 17907 20746=![50849766,527451908038,3815700460,553072812302413216,7197667098904627154898,77327247904619283230,73745088361560,5417340224340]:=AI6 ulS (by decide+kernel)
theorem ufa:PU 1048575 2839 17907 20747=![50849766,527451908038,3815700460,553072812302413216,7197667098904627154898,77327247904619283230,73745088361560,5417340224340]:=AG9 ulT (by decide+kernel)
theorem RUj:Qc 6112 2840=85289188588/\Sv 6112 2840=435101342940042:=
 ubt.O3 (by decide+kernel)
theorem RUi:Qc 6112 2839=85265152632/\Sv 6112 2839=434945296435938:=
 ubt.O3 (by decide+kernel)
theorem RUk:Qc 6113 2840=85319882321/\Sv 6113 2840=435313604222998:=
 ubt.O3 (by decide+kernel)
theorem Mqp:Qc 6111 2839=85234473964/\Sv 6111 2839=434733179301230:=
 ubt.O3 (by decide+kernel)
theorem RVk:Qc 7369 2840=128355769645/\Sv 7369 2840=760494070747430:=
 ubt.O3 (by decide+kernel)
theorem RVj:Qc 7367 2839=128242728032/\Sv 7367 2839=759606863098078:=
 ubt.O3 (by decide+kernel)
theorem RVm:Qc 7589 2840=136816269935/\Sv 7589 2840=830409231670510:=
 ubt.O3 (by decide+kernel)
theorem RVl:Qc 7586 2839=136659008189/\Sv 7586 2839=829133179799080:=
 ubt.O3 (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uAQN
namespace ProximityPrize.SubmissionBinaryLower.uAQN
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
  ⟨6112,2840,1257,1477,1,17911,29271,31464916063,236281783,639281785,639401065,5936200000000000000,true,233945315179,3,⟨true,844,10826626126,186,153,427932,9282506070,20107035044,0,0⟩,⟨true,844,10826626126,186,153,427932,9282506070,35573925644,0,0⟩,50879036,527882716020,3819733260,553524546715157900,7205239746455946180040,77426998535500334630,73840218077920,5424975658060,50849766,527451908038,3815700460,553072812302413216,7197667098904627154898,77327247904619283230,73745088361560,5417340224340,85289188588,435101342940042,85265152632,434945296435938,85234473964,434733179301230,85319882321,435313604222998,85234473964,434733179301230,128355769645,760494070747430,128242728032,759606863098078,136816269935,830409231670510,136659008189,829133179799080⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RUj,RUi,Mqp,RUk,Mqp,RVk,RVj,RVm,RVl⟩
private theorem _aw:SI.checkAW 21758979825 2840 21753736950 2839 23322931967 (-2514) 440 (-2512)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-9547261814031998184202) 32506801520005208 78441196684856078 39216993883630078 (-36620648897267848) 3687318555426 (-2578019535366740)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-9547784167185273752440) 32506799638563866 78441567605944290 39217367074939722 (-36618523343766586) 4059909971786 (-2578160716283760)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-9548313686102134613900) 32506658457646846 78441942728934690 39217742197930122 (-36618588997750586) 4434734534986 (-2577878205236120)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-19094523613130592241886) 65013602989160650 156882393247008842 78433987705914178 (-73241297737251010) 7374637105164 (-5156039066700680)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-19095568319437143378362) 65013599226277966 156883135089185266 78434734088533466 (-73237046630248486) 8119819937884 (-5156321428534720)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-19096627357270865101282) 65013316864443926 156883885335166066 78435484334514266 (-73237177938216486) 8869469064284 (-5155756406439440)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (saved:1000000*t+2434298*n₀+1217079*LG-1122903*Lc-74742*MW+31034*E<295767*1000000)
  (row:294189*1000000<=1000000*t+2409906*n₀+1204858*LG-1123419*Lc-78860*MW+147*E):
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
