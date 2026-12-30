import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQL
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
private theorem K3:PU 1048575 2856 18769 2857=![4082653,7773371312,0,8150958936794744,17461391782348540334,0,0,0]:=
 AGC (by decide+kernel)
private theorem ulX:PU 1048575 2856 18769 18769=![49535281,499229915540,0,523479939905678228,6595059575669020662566,0,0,0]:=AGB K3 (by decide+kernel)
private theorem ulY:PU 1048575 2856 18769 18770=![49538137,499283519804,0,523536147992725088,6596114545254803177906,0,0,0]:=AG9 ulX (by decide+kernel)
theorem ufc:PU 1048575 2856 18769 21626=![53616505,579715053840,3884645044,607874636029310640,8261333918544156038900,82270291330678635506,78459146604776,5548243773940]:=AI6 ulY (by decide+kernel)
private theorem K2:PU 1048575 2855 18765 2856=![4079796,7765211720,0,8142402996693140,17436956017418359310,0,0,0]:=
 AGC (by decide+kernel)
private theorem ulS:PU 1048575 2855 18765 18766=![49510801,498897095250,0,523130952927759015,6589593205282361154360,0,0,0]:=AGB K2 (by decide+kernel)
private theorem ulT:PU 1048575 2855 18765 21620=![53586313,579254644606,3880566676,607391862486668875,8252914780675815860390,82165607520511183130,78359312237360,5540478562220]:=AI6 ulS (by decide+kernel)
theorem ufa:PU 1048575 2855 18765 21621=![53586313,579254644606,3880566676,607391862486668875,8252914780675815860390,82165607520511183130,78359312237360,5540478562220]:=AG9 ulT (by decide+kernel)
theorem RU7:Qc 6451 2856=96456662102/\Sv 6451 2856=514035685068506:=
 ubt.O3 (by decide+kernel)
theorem RU6:Qc 6451 2855=96429387366/\Sv 6451 2855=513852814151930:=
 ubt.O3 (by decide+kernel)
theorem RU8:Qc 6452 2856=96489442582/\Sv 6452 2856=514273474788778:=
 ubt.O3 (by decide+kernel)
theorem Mqr:Qc 6450 2855=96396622645/\Sv 6450 2855=513615181361540:=
 ubt.O3 (by decide+kernel)
theorem RVq:Qc 7686 2856=141293832337/\Sv 7686 2856=867459075677236:=
 ubt.O3 (by decide+kernel)
theorem RVp:Qc 7684 2855=141172994430/\Sv 7684 2855=866477894350490:=
 ubt.O3 (by decide+kernel)
theorem RV0:Qc 8179 2856=161625858806/\Sv 8179 2856=1044745710884954:=
 ubt.O3 (by decide+kernel)
theorem RVz:Qc 8176 2855=161450354016/\Sv 8176 2855=1043231325434830:=
 ubt.O3 (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uAQL
namespace ProximityPrize.SubmissionBinaryLower.uAQL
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
  ⟨6451,2856,1235,1728,1,18769,30193,32588487099,237609687,635711087,635831039,5936200000000000000,true,244282570220,3,
   ⟨true,849,10862810454,192,153,427932,9334571273,20195284575,0,0⟩,⟨true,849,10862810454,192,153,427932,9334571273,35724394247,0,0⟩,
   53616505,579715053840,3884645044,607874636029310640,8261333918544156038900,82270291330678635506,78459146604776,5548243773940,
   53586313,579254644606,3880566676,607391862486668875,8252914780675815860390,82165607520511183130,78359312237360,5540478562220,
   96456662102,514035685068506,96429387366,513852814151930,96396622645,513615181361540,96489442582,514273474788778,96396622645,513615181361540,141293832337,867459075677236,141172994430,866477894350490,161625858806,1044745710884954,161450354016,1043231325434830⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RU7,RU6,Mqr,RU8,Mqr,RVq,RVp,RV0,RVz⟩
private theorem _aw:SI.checkAW 22675434375 2856 22670191500 2855 24231832759 (-2470) 986 (-2468)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-10069285515402738310996) 34064833816562373 83307426431351746 41650109154726840 (-38821850789644650) 3876391456874 (-2592583327010348)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-10069732402181892424504) 34064831833868792 83307794646811332 41650479794775780 (-38819441936701228) 4246424767308 (-2592726907977360)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-10070268452239418012228) 34064688252901780 83308167368862852 41650852516827300 (-38819590723722604) 4618845019596 (-2592439595143720)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-20138571014967164370948) 68129667579538433 166614852731656030 83300218243935660 (-77643701518220206) 7752782907732 (-5185166649942328)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-20139464788525472597964) 68129663614151271 166615589162575202 83300959524033540 (-77638883812333362) 8492849528600 (-5185453811876352)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-20140536888640523773412) 68129376452217247 166616334606678242 83301704968136580 (-77639181386376114) 9237690033176 (-5184879186209072)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (saved:1000000*t+2434298*n₀+1217079*LG-1122903*Lc-74742*MW+31034*E<295767*1000000)
  (row:296003*1000000<=1000000*t+2446384*n₀+1223102*LG-1143624*Lc-74742*MW+147*E):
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
