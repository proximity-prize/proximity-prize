import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQX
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
  ⟨3397,2664,1144,459,1,10097,20753,22436595567,221674839,681362573,681474461,5936200000000000000,true,100952672964,3,
   ⟨true,791,11131227621,129,155,427930,8709842241,19838972710,0,0⟩,⟨true,791,11131227621,129,155,427930,8709842241,35324115670,0,0⟩,
   26906121,171667777248,3152795604,180006503695593696,1404917936955789150708,37784438273476453314,36034088713128,4200311499540,
   26885369,171468160878,3149247156,179797191001500107,1402732934324204575638,37727052173533691562,35979361002288,4194009456780,
   21848758207,71741415929618,21842717693,71712126040162,21828168990,71650669091722,21863316369,71802932158372,21828168990,71650669091722,41987374419,168446327110210,41934019050,168161138786170,29091091084,103954707636950,29031978353,103675884243090⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RTm,RTl,MqE,RTn,MqE,RT5,RT4,RTs,RTr⟩
private theorem _aw:SI.checkAW 13380865575 2664 13375622700 2663 14830711815 (-2288) (-1370) (-2286)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-5123959368607897308844) 18318512622192083 39644291011854046 19818530622354912 (-19698000451215948) 895665500550 (-2417740681510092)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-5124652882786635613488) 18318511627433430 39644589460602032 19818830147706920 (-19697320819313348) 1194663575844 (-2417857203654864)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-5125087670253716916636) 18318395105288658 39644889858015920 19819130545120808 (-19697140948484228) 1494798404580 (-2417624028072744)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-10247918729695847085044) 36637025217498797 79288581965523934 39637061215623072 (-39396000873521956) 1791330999828 (-4835481359471736)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-10249305758053323694332) 36637023227981491 79289178863019906 39637660266327088 (-39394641609716756) 2389327150416 (-4835714403761280)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-10250175332987486300628) 36636790183691947 79289779657847682 39638261061154864 (-39394281868058516) 2989596807888 (-4835248052597040)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (saved:1000000*t+2434298*n₀+1217079*LG-1122903*Lc-74742*MW+31034*E<295767*1000000)
  (row:280138*1000000<=1000000*t+2157363*n₀+1078506*LG-1072975*Lc-131578*MW+63*E):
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
