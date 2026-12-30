import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQP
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
private theorem K3:PU 1048575 2640 19155 2641=![3488761,6140219360,0,6438477445302320,12749794961059919180,0,0,0]:=
 AGC (by decide+kernel)
private theorem ulX:PU 1048575 2640 19155 19155=![47093978,481328075746,0,504708526407265070,6481757077992956463440,0,0,0]:=AGB K3 (by decide+kernel)
private theorem ulY:PU 1048575 2640 19155 19156=![47096618,481378644946,0,504761552002671590,6482772783272968354040,0,0,0]:=AG9 ulX (by decide+kernel)
theorem ufc:PU 1048575 2640 19155 21796=![50581418,551198354906,3068365960,577972748240730150,7951010552386333449820,65877305173353378980,62825559686560,4051009722760]:=AI6 ulY (by decide+kernel)
private theorem K2:PU 1048575 2639 19151 2640=![3486120,6133247120,0,6431166532230440,12730494150550155980,0,0,0]:=
 AGC (by decide+kernel)
private theorem ulS:PU 1048575 2639 19151 19152=![47069544,480996447440,0,504360789310340264,6476261247141276541580,0,0,0]:=AGB K2 (by decide+kernel)
private theorem ulT:PU 1048575 2639 19151 21790=![50551704,550748174760,3064881160,577500700658629104,7942751714563724583000,65788025191368466580,62740415570800,4044876475640]:=AI6 ulS (by decide+kernel)
theorem ufa:PU 1048575 2639 19151 21791=![50551704,550748174760,3064881160,577500700658629104,7942751714563724583000,65788025191368466580,62740415570800,4044876475640]:=AG9 ulT (by decide+kernel)
theorem RVJ:Qc 6697 2640=98163682013/\Sv 6697 2640=530778033454612:=
 ubt.O3 (by decide+kernel)
theorem RVI:Qc 6697 2639=98133022107/\Sv 6697 2639=530574713191668:=
 ubt.O3 (by decide+kernel)
theorem RVK:Qc 6698 2640=98195568031/\Sv 6698 2640=531014924148918:=
 ubt.O3 (by decide+kernel)
theorem Mqt:Qc 6696 2639=98101152124/\Sv 6696 2639=530337982919940:=
 ubt.O3 (by decide+kernel)
theorem RVw:Qc 7763 2640=135151910446/\Sv 7763 2640=825587540249948:=
 ubt.O3 (by decide+kernel)
theorem RVv:Qc 7761 2639=135033659839/\Sv 7761 2639=824636457307780:=
 ubt.O3 (by decide+kernel)
theorem RV2:Qc 8239 2640=153606335960/\Sv 8239 2640=986557268479860:=
 ubt.O3 (by decide+kernel)
theorem RV1:Qc 8236 2639=153436699314/\Sv 8236 2639=985106682860880:=
 ubt.O3 (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uAQP
namespace ProximityPrize.SubmissionBinaryLower.uAQP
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
  ⟨6697,2640,1066,1542,1,19155,29715,32280554163,219682983,687479843,687590723,5936200000000000000,true,203470284875,3,⟨true,785,11227969447,184,163,427922,8631949383,19857821678,0,0⟩,⟨true,785,11227969447,184,163,427922,8631949383,35400778810,0,0⟩,50581418,551198354906,3068365960,577972748240730150,7951010552386333449820,65877305173353378980,62825559686560,4051009722760,50551704,550748174760,3064881160,577500700658629104,7942751714563724583000,65788025191368466580,62740415570800,4044876475640,98163682013,530778033454612,98133022107,530574713191668,98101152124,530337982919940,98195568031,531014924148918,98101152124,530337982919940,135151910446,825587540249948,135033659839,824636457307780,153606335960,986557268479860,153436699314,985106682860880⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RVJ,RVI,Mqt,RVK,Mqt,RVw,RVv,RV2,RV1⟩
private theorem _aw:SI.checkAW 22853692125 2640 22848449250 2639 24249512103 (-2132) 952 (-2130)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-10475261928437211113556) 34752726578920896 87631719220157410 43812251117155392 (-40455101758898548) 4327582323224 (-2395659940661240)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-10475441915332248574588) 34752724708507848 87631989688060842 43812523943437566 (-40453155409268402) 4599889752030 (-2395773341264160)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-10475859774849900515348) 34752611307904928 87632264583024042 43812798838400766 (-40453278157863602) 4874526840030 (-2395546411120720)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-20950523841638288497946) 69505453107290088 175263438312845446 87624502170581376 (-80910203458950966) 8655164640212 (-4791319877837680)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-20950883815428363420010) 69505449366463992 175263979248652310 87625047823145724 (-80906310759690674) 9199779497824 (-4791546679043520)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-20951719534463667301530) 69505222565258152 175264529038578710 87625597613072124 (-80906556256881074) 9749053673824 (-4791092818756640)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (saved:1000000*t+2434298*n₀+1217079*LG-1122903*Lc-74742*MW+31034*E<295767*1000000)
  (row:301918*1000000<=1000000*t+2521551*n₀+1260696*LG-1162101*Lc-67279*MW+146*E):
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
