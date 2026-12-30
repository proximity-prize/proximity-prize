import ProximityPrize.SubmissionBinaryLower.CrossPlan433
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQZ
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
  ⟨4400,2800,1260,1100,1,12959,24159,26151174803,232962023,648398102,648515702,5936200000000000000,true,152688173610,3,
   ⟨true,832,11308523742,148,151,427934,9152290743,20458717333,0,0⟩,⟨true,832,11308523742,148,151,427934,9152290743,36342387749,0,0⟩,
   36294480,285973279920,3660626200,299864381188914000,2920262478443076708000,55117127417804713100,52563846272000,5125791346200,
   36270322,285692257194,3656706200,299569707835948872,2916474338380870217094,55040850479116763100,52491102834800,5118474013800,
   40634508400,161615010952100,40623545400,161554554554100,40602828400,161446178631100,40655237001,161723474877900,40602828400,161446178631100,71195090830,341108654595680,71119441089,340625487270682,66821493950,313202919438400,66722108947,312580488727708⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RT0,RTz,MqQ,RT1,MqQ,RUa,RUZ,RUS,RUR⟩
private theorem _aw:SI.checkAW 16524493425 2800 16519250550 2799 18279431039 (-2520) (-320) (-2518)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-6701071434705023282812) 23517322106390362 53723799630134600 26858289589448600 (-26480071681648504) 1798094431098 (-2541666103853800)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-6701788737172739306510) 23517320764388448 53724162330920306 26858653823292306 (-26478687870354476) 2161745640392 (-2541801401983200)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-6702327090028908522710) 23517185466259048 53724527831720306 26859019324092306 (-26478641457554476) 2526956360392 (-2541530660684400)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-13402142859075662799698) 47034644176510402 107447599177412398 53716579137474398 (-52960143322457404) 3596188859484 (-5083332203787600)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-13403577464011094847094) 47034641492506574 107448324578983810 53717307605161810 (-52957375699869348) 4323491278072 (-5083602800046400)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-13404654169723433279494) 47034370896247774 107449055580583810 53718038606761810 (-52957282874269348) 5053912718072 (-5083061317448800)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (row:285002*1000000<=1000000*t+2284487*n₀+1142110*LG-1125920*Lc-108072*MW+117*E):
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
