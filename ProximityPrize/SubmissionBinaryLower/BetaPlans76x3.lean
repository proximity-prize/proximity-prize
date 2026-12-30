import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x2
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ucZ ucV ucK ubY ubQ
open ucg ucb udR uby ucu
open udD (VJ)
open udj (three)
open scoped Classical
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private noncomputable def K4 (D:Mt):Finset I:=
 Finset.univ.filter fun i=>D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
theorem LEj {Kc Kl:I->Fld} {q:ℕ} {f:Model Kc Kl q}
  {z:Fld} {P:Fld[X]} {Az:Finset I} (d:yK f z P Az)
  (Kw:∀ i,f.k i<=3) (many:ueX.ACO<=Az.card):
  VJ f.WF f.k Az+2*((uhD f).card:ℤ)-2*((Az∩uhD f).card:ℤ)<=(f.WF:ℤ)-5242874+4*count f.k 0+2*count f.k 1-
    2*count f.k 3-235680+2*VF f:=by
 let K2:=Finset.univ.filter (fun i:I=>f.k i=1)
 have AUr:(uhD f \ Az)⊆K4 d.D ∪ (K2 \ Az):=by
  intro i hi
  obtain ⟨hm,ho⟩:=Finset.mem_sdiff.mp hi
  rcases Finset.mem_union.mp (u2y hm) with h|h
  .have row:=ukj.mp h
   exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
     d.orders.symm ▸ row.1,(d.CiL i).mpr row.2.1⟩)
  .exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
     ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp h).1⟩,ho⟩)
 have cnt:((uhD f \ Az).card:ℤ)<=VF f+(K2 \ Az).card:=by
  have a:(uhD f \ Az).card<=(K4 d.D).card+(K2 \ Az).card:=
    (Finset.card_le_card AUr).trans (Finset.card_union_le _ _)
  change (uhD f \ Az).card<=sK d.D+(K2 \ Az).card at a
  rw[<-ucu.uss d] at a
  exact_mod_cast a
 have K8:K2∩Az=Az.filter (fun i=>f.k i=1):=by
  ext i
  simp only[K2,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_comm
 have first:=Finset.card_sdiff_add_card_inter (uhD f) Az
 rw[Finset.inter_comm (uhD f) Az] at first
 have next:=Finset.card_sdiff_add_card_inter K2 Az
 rw[K8] at next
 change (K2 \ Az).card+(Az.filter (fun i=>f.k i=1)).card=count f.k 1 at next
 have K6:((uhD f \ Az).card:ℤ)+(Az∩uhD f).card=(uhD f).card:=by exact_mod_cast first
 have K9:((K2 \ Az).card:ℤ)+(Az.filter (fun i=>f.k i=1)).card=count f.k 1:=by exact_mod_cast next
 have split (i:I):
    2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
      (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
  have hi:=Kw i
  interval_cases f.k i<;>decide
 have ACC:=uADf.upI d
 have one (k:ℕ):(Az.filter (fun i=>f.k i=k)).card<=count f.k k:=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have AYb:Az.filter (fun i=>f.k i=3)=three f:=by
  ext i
  simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
  exact ⟨And.right,fun hi=>⟨ACC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩⟩
 have charge:=uld.uz9 d Kw
 rw[charge]
 simp_rw[split]
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
 simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
  AYb,show (three f).card=count f.k 3 from rfl]
 have FKi:(1476660:ℤ)<=Az.card:=by exact_mod_cast many
 have h0:((Az.filter (fun i=>f.k i=0)).card:ℤ)<=count f.k 0:=by exact_mod_cast one 0
 have h1:((Az.filter (fun i=>f.k i=1)).card:ℤ)<=count f.k 1:=by exact_mod_cast one 1
 linarith only[FKi,h0,cnt,K6,K9]
theorem LD8 {G AUr Kw joint width depth:ℤ}
  (hG:G<=Kw) (joined:G+2*AUr<=joint) (hd:0<=depth) (hw:depth<=width):
  width*G+2*depth*AUr<=(width-depth)*Kw+depth*joint:=by
  calc
    width*G+2*depth*AUr=(width-depth)*G+depth*(G+2*AUr):=by ring
    _≤(width-depth)*Kw+depth*joint:=
      add_le_add (mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr hw))
        (mul_le_mul_of_nonneg_left joined hd)
theorem ONW {Kc Kl:I->Fld} {q:ℕ} (hq:q=1\/q=2)
 (f:Model Kc Kl q) (ACs:5242874<=f.WF) (ALl:f.WF<=5671550)
 (height:UT q f.F<=42*q) (Kw:∀ i,f.k i<=3)
 (BSf:VF f+3*(three f).card<=289413)
 (ones:count f.k 1<=262535)
 (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset I)
 (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
 (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
:
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:ℤ:=count f.k 0
 let LG:ℤ:=count f.k 1
 let Lc:ℤ:=count f.k 3
 let E:ℤ:=VF f
 let F:ℤ:=(uhD f).card
 let Ts:ℤ:=(uh6 f).card
 let MW:ℤ:=den.natDegree
 let Aty:=t+4*n₀+2*LG-2*Lc-235680
 (BMN:1000000*t+2284487*n₀+1142110*LG<=1125920*Lc+108072*MW+285001999999) ->
 (RU:16*Lc+E+2097176<=8*t+12*n₀+7*LG) ->
 (ON:2*E<=t+MW) ->
 (DZi:F<=LG+E) ->
 (DDz:Ts<=LG) ->
 (bound:3936928*Lc+383376*E+1003588*MW+1048566601344<=
    4000146*t+6231389*n₀+3014636*LG+56791*F+224671*Ts) ->
 (Dmp:3936928*Lc+283376*E+1003588*MW+1048566601344<=
    4002646*t+6253889*n₀+2947136*LG+136791*F+304671*Ts) ->
 (EWe:3936928*Lc+383376*E+1013588*MW+1048566601344<=
    4000146*t+6241389*n₀+3024636*LG+56791*F+224671*Ts) ->
 (CLz:6278625*Lc+38338*E+1665095*MW+1048583902848<=4000000*t+6775088*n₀+3406567*LG+107903*F+426875*Ts) ->
 (CL0:7480163*Lc+728414*E+100359*MW+1048584689280<=4000000*t+5302395*n₀+1968391*LG+107903*F+426875*Ts) ->
 (CL1:6071933*Lc+728414*E+1906817*MW+1048584164992<=4000000*t+7072859*n₀+3725355*LG+107903*F+426875*Ts) ->
 (CL2:393693*Lc+728414*E+1274872*MW+1048583378560<=4000000*t+6717445*n₀+3439292*LG+5679*F+22467*Ts) ->
 (BpD:30000<Aty) ->
 AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=by
 intro t n₀ LG Lc E F Ts MW Aty BMN RU ON DZi DDz bound Dmp EWe CLz CL0 CL1 CL2 BpD
 have Sf:0<=n₀:=Int.natCast_nonneg _
 have TI:0<=LG:=Int.natCast_nonneg _
 have hn3:0<=Lc:=Int.natCast_nonneg _
 have hE:0<=E:=Int.natCast_nonneg _
 have hf:0<=F:=Int.natCast_nonneg _
 have hr:0<=Ts:=Int.natCast_nonneg _
 have Bmi:0<=MW:=Int.natCast_nonneg _
 have BDv:Ts<=F:=Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)
 have BzL:F<=45000:=Int.ofNat_le.mpr (by rw[u2x];exact min_le_left _ _)
 have realGap (z:Fld) (hz:z∈S):VJ f.WF f.k (Az z)<=Aty:=by
  obtain ⟨d⟩:=native z hz
  have many:ueX.ACO<=(Az z).card:=(by decide:ueX.ACO<=ubx.A).trans (d.ARs ▸ d.D.A5a)
  have split (i:I):
     2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
       (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
   have hi:=Kw i
   interval_cases f.k i<;>decide
  have ACC:=uADf.upI d
  have one (k:ℕ):((Az z).filter (fun i=>f.k i=k)).card<=count f.k k:=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have AYb:(Az z).filter (fun i=>f.k i=3)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   exact ⟨And.right,fun hi=>⟨ACC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩⟩
  have charge:=uld.uz9 d Kw
  rw[charge]
  simp_rw[split]
  rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
   AYb,show (three f).card=count f.k 3 from rfl]
  have FKi:(1476660:ℤ)<=(Az z).card:=by exact_mod_cast many
  have h0:(((Az z).filter (fun i=>f.k i=0)).card:ℤ)<=count f.k 0:=by exact_mod_cast one 0
  have h1:(((Az z).filter (fun i=>f.k i=1)).card:ℤ)<=count f.k 1:=by exact_mod_cast one 1
  dsimp [Aty,t,n₀,LG,Lc]
  linarith only[FKi,h0,h1]
 have markedGap (z:Fld) (hz:z∈S):
   VJ f.WF f.k (Az z)+2*((uhD f).card:ℤ)-2*((Az z ∩ uhD f).card:ℤ)<=Aty+2*E:=by
  obtain ⟨d⟩:=native z hz
  have many:ueX.ACO<=(Az z).card:=(by decide:ueX.ACO<=ubx.A).trans (d.ARs ▸ d.D.A5a)
  exact LEj d Kw many
 have creditAt {width depth limit C09:ℤ} (hd:0<=depth) (hw:depth<=width)
     (hg:Aty<=limit) (he:E<=C09) (z:Fld) (hz:z∈S):
     width*VJ f.WF f.k (Az z)+2*depth*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=
       (width-depth)*limit+depth*(limit+2*C09):=by
  have ag:=(realGap z hz).trans hg
  have jg:=markedGap z hz
  have joined:VJ f.WF f.k (Az z)+2*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=limit+2*C09:=by
   linarith only[jg,hg,he]
  exact LD8 ag joined hd hw
 have K3:3936928*Lc+383376*E+1003588*MW+1048566601344<=
    4000146*t+6251389*n₀+3014636*LG+56791*F+224671*Ts:=by linarith only[bound,Sf]
 by_cases mid:Aty<=50000
 .have Kj:1000000*t+2284487*n₀+1142110*LG-1125920*Lc-108072*MW<=285001999999:=by
   linarith only[BMN]
  have K7:2097176+E+16*Lc<=8*t+12*n₀+7*LG:=by linarith only[RU]
  have K5:3999926*262144+10000000+1003588*MW<=4000146*t+
    6251389*n₀+3014636*LG-3936928*Lc+56791*F+224671*Ts-383376*E:=by linarith only[K3]
  have pass:uADfMid76.Aek f den.natDegree false:=
    uADfMid76.Oja q hq Sf TI hn3 hE hf hr BDv BzL DZi
      Kj (by clear * - mid;dsimp [Aty] at mid; omega) K7 bound Dmp EWe CLz CL0 CL1 CL2 K5
  exact uADfMid76.uzB hq f ACs ALl height den red Kw BSf ones
    S P Az native (fun z hz=>(realGap z hz).trans_lt (OC mid))
    (uADfMid76.uzX hq f ACs height Kw den red pass)
 by_cases sel1:45000<=E
 .have pass:uADfFourstronghigh076.Aek f den.natDegree false:=
   uADfFourstronghigh076.OJ2 (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
    BDv BzL BMN RU Sf TI hn3 hf hr (OC sel1) bound CLz CL0 CL1 CL2
  exact uADfFourstronghigh076.uzB hq f ACs ALl height den red Kw BSf ones
    S P Az native O1 (uADfFourstronghigh076.uzX hq f ACs height Kw den red pass)
 by_cases sel2:82994<=Aty
 .have pass:uADfFourstronghigh076.Aek f den.natDegree false:=
   uADfFourstronghigh076.Cww (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
    BDv BzL BMN DZi (by clear * - sel2 mid; dsimp only [Aty] at *; omega) Sf hn3 hE hf hr Bmi bound Dmp CLz CL0 CL1 CL2
  exact uADfFourstronghigh076.uzB hq f ACs ALl height den red Kw BSf ones
    S P Az native O1 (uADfFourstronghigh076.uzX hq f ACs height Kw den red pass)
 by_cases sel3:Aty<=58000/\ MW<=75000
 .have pass:uADfFour1076.Aek f den.natDegree false:=
   uADfFour1076.Cww (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
    BDv BzL BMN (by clear * - sel3 mid; dsimp only [Aty] at *; omega) ON (by clear * - sel3 mid; dsimp only [Aty] at *; omega) (OC sel3) Sf TI hn3 hE hf hr K3 Dmp CLz CL0 CL1 CL2
  exact uADfFour1076.uzB hq f ACs ALl height den red Kw BSf ones
    S P Az native (fun z hz=>(realGap z hz).trans_lt (OD sel1 sel3)) (uADfFour1076.uzX hq f ACs height Kw den red pass)
 by_cases sel4:Aty<=58000/\ 75000<=MW
 .have pass:uADfFour1176.Aek f den.natDegree false:=
   uADfFour1176.Cww (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
    BDv BzL BMN (by clear * - sel4 mid; dsimp only [Aty] at *; omega) DZi (by clear * - sel4 mid; dsimp only [Aty] at *; omega) (OC sel4) Sf TI hn3 hE K3 Dmp CLz CL0 CL1 CL2
  exact uADfFour1176.uzB hq f ACs ALl height den red Kw BSf ones
    S P Az native (fun z hz=>(realGap z hz).trans_lt (OD sel1 sel4)) (uADfFour1176.uzX hq f ACs height Kw den red pass)
 by_cases sel5:58000<=Aty/\ Aty<=65000/\ E<=8000
 .have pass:uADfFourstrongdenrefund076.Aek f den.natDegree false:=
   uADfFourstrongdenrefund076.Cww (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
    BDv BMN DZi (by clear * - sel5 mid; dsimp only [Aty] at *; omega) (by clear * - sel5 mid; dsimp only [Aty] at *; omega) Sf TI hn3 hE hr (OD sel1 sel5) bound Dmp EWe CLz CL0 CL1 CL2
  exact uADfFourstrongdenrefund076.uzB hq f ACs ALl height den red Kw BSf ones
    S P Az native (fun z hz=>creditAt (width:=2834) (depth:=133) (limit:=65000) (C09:=8000) (by decide) (by decide) (OD sel1 sel5) (OD sel1 sel5) z hz) (uADfFourstrongdenrefund076.uzX hq f ACs height Kw den red pass)
 by_cases sel6:58000<=Aty/\ Aty<=65000/\ 8000<=E
 .have pass:uADfFourstrongdenrefund176.Aek f den.natDegree false:=
   uADfFourstrongdenrefund176.Cww (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
    BDv BzL BMN (by clear * - sel6 mid; dsimp only [Aty] at *; omega) (by clear * - sel6 mid; dsimp only [Aty] at *; omega) Sf TI hn3 hr (OC sel6) (OD sel1 sel6) bound Dmp EWe CLz CL0 CL1 CL2
  exact uADfFourstrongdenrefund176.uzB hq f ACs ALl height den red Kw BSf ones
    S P Az native (fun z hz=>creditAt (width:=2718) (depth:=79) (limit:=65000) (C09:=45000) (by decide) (by decide) (OD sel1 sel6) (OD sel1 sel6) z hz) (uADfFourstrongdenrefund176.uzX hq f ACs height Kw den red pass)
 by_cases sel7:65000<=Aty/\ Aty<=73000/\ E<=8000
 .have pass:uADfFourstrongdenrefund376.Aek f den.natDegree false:=
   uADfFourstrongdenrefund376.Cww (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
    BDv BMN DZi (by clear * - sel7 mid; dsimp only [Aty] at *; omega) (by clear * - sel7 mid; dsimp only [Aty] at *; omega) Sf hn3 hE hf hr (OD sel1 sel7) bound Dmp EWe CLz CL0 CL1 CL2
  exact uADfFourstrongdenrefund376.uzB hq f ACs ALl height den red Kw BSf ones
    S P Az native (fun z hz=>creditAt (width:=2740) (depth:=133) (limit:=73000) (C09:=8000) (by decide) (by decide) (OD sel1 sel7) (OD sel1 sel7) z hz) (uADfFourstrongdenrefund376.uzX hq f ACs height Kw den red pass)
 by_cases sel8:65000<=Aty/\ Aty<=73000/\ 8000<=E
 .have pass:uADfFourstrongdenrefund476.Aek f den.natDegree false:=
   uADfFourstrongdenrefund476.Cww (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
    BDv BzL BMN DZi (by clear * - sel8 mid; dsimp only [Aty] at *; omega) Sf hn3 hf hr (OC sel8) bound Dmp EWe CLz CL0 CL1 CL2
  exact uADfFourstrongdenrefund476.uzB hq f ACs ALl height den red Kw BSf ones
    S P Az native (fun z hz=>creditAt (width:=2690) (depth:=111) (limit:=73000) (C09:=45000) (by decide) (by decide) (OD sel1 sel8) (OD sel1 sel8) z hz) (uADfFourstrongdenrefund476.uzX hq f ACs height Kw den red pass)
 by_cases sel9:73000<=Aty/\ Aty<=82994/\ E<=8000
 .have pass:uADfFourstrongdenrefund676.Aek f den.natDegree false:=
   uADfFourstrongdenrefund676.Cww (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
    BDv BMN DZi (by clear * - sel9 mid; dsimp only [Aty] at *; omega) Sf hn3 hE hf hr (OD sel1 sel9) bound Dmp EWe CLz CL0 CL1 CL2
  exact uADfFourstrongdenrefund676.uzB hq f ACs ALl height den red Kw BSf ones
    S P Az native (fun z hz=>creditAt (width:=2636) (depth:=116) (limit:=82994) (C09:=8000) (by decide) (by decide) (OD sel1 sel9) (OD sel1 sel9) z hz) (uADfFourstrongdenrefund676.uzX hq f ACs height Kw den red pass)
 by_cases sel10:73000<=Aty/\ Aty<=82994/\ 8000<=E
 .have pass:uADfFourstrongdenrefund776.Aek f den.natDegree false:=
   uADfFourstrongdenrefund776.Cww (t:=t) (n₀:=n₀) (LG:=LG) (Lc:=Lc) (E:=E) (f:=F) (Ts:=Ts) (MW:=MW) q hq
    BDv BzL BMN DZi (by clear * - sel10 mid; dsimp only [Aty] at *; omega) Sf hn3 hf hr (OC sel10) bound Dmp EWe CLz CL0 CL1 CL2
  exact uADfFourstrongdenrefund776.uzB hq f ACs ALl height den red Kw BSf ones
    S P Az native (fun z hz=>creditAt (width:=2740) (depth:=107) (limit:=82994) (C09:=45000) (by decide) (by decide) (OD sel1 sel10) (OD sel1 sel10) z hz) (uADfFourstrongdenrefund776.uzX hq f ACs height Kw den red pass)
 exfalso
 clear * - mid sel1 sel2 sel3 sel4 sel5 sel6 sel7 sel8 sel9 sel10
 omega
end ProximityPrize.SubmissionBinaryLower.ufn
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def Cis:SK:=⟨7271588,4827139,393693,1782685,5679,728414,22467⟩
theorem Oli (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:HZd H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ+7271588:=by
 obtain ⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,⟨Pt,f11_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,RF,Uw,⟨_,f26_1⟩,Vu,Z9,tH,⟨AT7,f113_1⟩,_,ADO⟩:=hh
 by_contra! lY
 have KG:0<=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-7271589:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x2 0<;>[linarith;(rcases RF with RF|RF<;>linarith)]);(rcases Uw with Uw|Uw|Uw<;>[linarith;linarith;(rcases tH with tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO φ 2<;>[(cases KO τ 2<;>[(cases KO x1 1<;>linarith);linarith]);(cases KO ρ 0<;>[linarith;(cases KO x3 (-1)<;>[(rcases ADO with ADO|ADO|ADO<;>[(cases KO x1 2<;>linarith);linarith;linarith]);(cases KO t 1<;>linarith)])])]);(cases KO φ 4<;>[(cases KO ρ 0<;>linarith);(cases KO ρ 0<;>[linarith;(cases KO x3 (-1)<;>[linarith;(cases KO t 1<;>linarith)])])]);linarith;(cases KO ρ 0<;>linarith);(cases KO φ 3<;>[(cases KO ρ 0<;>[linarith;(cases KO t 1<;>linarith)]);(cases KO ρ 0<;>[linarith;(cases KO x3 (-1)<;>[(rcases ADO with ADO|ADO|ADO<;>linarith);(cases KO t 1<;>linarith)])])])])])]
theorem Oln {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(SB 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))+7271588:=by
 have hL:=Oli _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV2 s dv info OA)
 linarith only[hL]
theorem Olj (H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ) (hh:HZe H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ):
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ+4827139:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,_,_,VQ,PA,_,⟨Rm,f31_1⟩,⟨yQ,f32_1⟩,XJ,Zc,Sc,⟨ALO,_⟩,_,_,⟨gC,gC_1⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨_,g4_1⟩,_,⟨_,g6_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-4827140:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases PA with PA|⟨PA,f26_1⟩<;>[(cases KO x5 0<;>[linarith;(cases KO ρ (-1)<;>[(rcases VQ with VQ|VQ<;>[(cases KO x1 2<;>[linarith;(cases KO x5 1<;>[linarith;(cases KO x4 2<;>linarith)])]);linarith]);(cases KO x3 0<;>[(cases KO a 2<;>linarith);linarith])])]);linarith]);(rcases PA with PA|⟨PA,f26_1⟩<;>[(cases KO t 1<;>[(cases KO x5 0<;>[linarith;(cases KO ρ 1<;>[linarith;(cases KO x3 1<;>[(cases KO x4 (-2)<;>linarith);linarith])])]);(cases KO x1 1<;>[(cases KO ρ 1<;>[(cases KO x4 0<;>linarith);(cases KO x3 1<;>[(cases KO x6 1<;>linarith);(cases KO x2 4<;>[linarith;(cases KO x6 2<;>linarith)])])]);(cases KO t 2<;>[(cases KO ρ 0<;>[linarith;(cases KO x2 2<;>[linarith;(cases KO x6 1<;>linarith)])]);(cases KO x1 2<;>[(cases KO x5 1<;>[linarith;(cases KO x3 0<;>[(cases KO τ 2<;>[(cases KO x2 1<;>linarith);linarith]);(cases KO x6 1<;>[linarith;(cases KO x4 (-3)<;>[(cases KO xC 5<;>[linarith;(cases KO x2 4<;>linarith)]);linarith])])])]);(rcases VQ with VQ|VQ<;>[(cases KO t 3<;>[(cases KO x5 1<;>[linarith;(cases KO x3 0<;>[(cases KO ρ (-1)<;>[linarith;(cases KO x4 0<;>linarith)]);(cases KO x2 3<;>linarith)])]);(cases KO x1 3<;>[(cases KO ρ (-1)<;>[linarith;(cases KO x3 0<;>[(cases KO x2 2<;>linarith);(cases KO x4 (-2)<;>[(cases KO ρ 1<;>linarith);linarith])])]);(cases KO t 4<;>[(cases KO x4 1<;>[(cases KO ρ (-1)<;>linarith);linarith]);(cases KO x1 4<;>[(cases KO x5 2<;>[linarith;(cases KO ρ (-2)<;>[linarith;(cases KO x4 1<;>[(cases KO x2 2<;>[linarith;(cases KO x6 1<;>linarith)]);linarith])])]);(cases KO t 5<;>[linarith;(cases KO x1 5<;>[(cases KO x3 (-1)<;>linarith);(cases KO t 6<;>[linarith;(cases KO x1 6<;>linarith)])])])])])])]);linarith])])])])]);(cases KO x5 1<;>[linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO φ 1<;>linarith);linarith;linarith;linarith;linarith])])])]
theorem Olo {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(SB 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))+4827139:=by
 have hL:=Olj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV3 s dv info OA)
 linarith only[hL]
theorem Olk (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ) (hh:HZf H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ):
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0-728414*xA+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,Om,RF,PA,Vu,Z9,⟨Xc,f35_1⟩,⟨WH,f36_1⟩,ZC,kG,⟨tH,f39_1⟩,⟨_,f42_1⟩,ZE,Sp,⟨ALO,_⟩,ADO,⟨g1,g1_1⟩,⟨g2,g2_1⟩,⟨_,g5_1⟩,_⟩:=hh
 by_contra! lY
 have KG:0<=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0+728414*xA-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-1:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(cases KO t 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO x4 0<;>linarith);linarith]);(cases KO x1 1<;>[(cases KO ρ 0<;>linarith);(cases KO t 2<;>[(cases KO x3 1<;>linarith);(cases KO x1 2<;>[(cases KO x4 1<;>[linarith;(cases KO ρ (-1)<;>[linarith;(cases KO x0 1<;>linarith)])]);(cases KO t 3<;>[linarith;(cases KO x1 3<;>[linarith;(cases KO t 4<;>linarith)])])])])])])]);(rcases Z9 with Z9|Z9|Z9<;>[(rcases Om with Om|Om|Om|Om<;>[linarith;(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO t 5<;>[(cases KO x4 2<;>linarith);linarith])]);(cases KO ρ 1<;>[(cases KO x5 1<;>[linarith;(cases KO a 2<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x4 2<;>[linarith;(cases KO ρ 0<;>linarith)])])])]);(rcases ADO with ADO|ADO|ADO<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO x3 (-1)<;>[linarith;(cases KO t 1<;>linarith)]);(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>linarith);(cases KO x2 2<;>[(cases KO x3 0<;>linarith);linarith])])]);(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 3<;>linarith)]);linarith])]);(cases KO ρ 1<;>[(cases KO x2 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x4 2<;>[linarith;(cases KO ρ 0<;>linarith)])])]);(rcases ADO with ADO|ADO|ADO<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO x3 (-1)<;>[linarith;(cases KO t 1<;>linarith)]);(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 2<;>linarith)])]);linarith;linarith])]);(cases KO ρ 1<;>[(cases KO x2 1<;>[linarith;(cases KO x1 1<;>linarith)]);linarith]);(cases KO ρ 1<;>[(cases KO x2 1<;>[linarith;(cases KO x1 1<;>linarith)]);(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[linarith;(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x5 0<;>linarith)])])]);(cases KO ρ 1<;>[(cases KO x2 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x4 2<;>[linarith;(cases KO ρ 0<;>linarith)])])]);(rcases ADO with ADO|ADO|ADO<;>[(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>linarith);(cases KO x2 2<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO t 1<;>linarith);(cases KO x3 0<;>linarith)]);linarith])]);(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 3<;>linarith)]);linarith])])]);linarith;linarith]);linarith;(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x1 2<;>linarith)]);(cases KO x4 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>linarith);(cases KO x5 0<;>[(cases KO x3 (-1)<;>[(rcases ADO with ADO|ADO|ADO<;>linarith);linarith]);(cases KO x3 0<;>linarith)])]);linarith]);(cases KO ρ 1<;>[(cases KO x5 1<;>[linarith;(cases KO H 3<;>[(cases KO x2 1<;>linarith);(cases KO x1 1<;>[(cases KO x2 1<;>linarith);(cases KO x4 2<;>[linarith;(cases KO ρ 0<;>[linarith;(cases KO x2 2<;>linarith)])])])])]);(rcases ADO with ADO|ADO|ADO<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[linarith;(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 2<;>linarith)])]);(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 3<;>[linarith;(cases KO φ 7<;>linarith)])]);linarith])])]);(cases KO x4 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>linarith);(cases KO x5 0<;>[(cases KO x3 (-1)<;>linarith);(cases KO x3 0<;>linarith)])]);linarith]);(cases KO ρ 1<;>[(cases KO x2 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x4 2<;>[linarith;(cases KO ρ 0<;>linarith)])])]);(rcases ADO with ADO|ADO|ADO<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith);linarith;linarith])])]);(cases KO x4 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith);(cases KO φ 8<;>[(cases KO x6 1<;>[linarith;(cases KO ρ 1<;>[(cases KO x2 1<;>[linarith;(cases KO x1 1<;>linarith)]);linarith])]);(cases KO ρ 1<;>[(cases KO x1 1<;>linarith);linarith])])]);(cases KO x4 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO x5 0<;>[(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>linarith);linarith]);linarith]);(cases KO ρ 1<;>[(cases KO x2 1<;>[linarith;(cases KO x1 1<;>linarith)]);linarith])]);(cases KO x4 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>linarith);(cases KO x5 0<;>[(cases KO x3 (-1)<;>[(rcases ADO with ADO|ADO|ADO<;>linarith);linarith]);(cases KO x3 0<;>linarith)])]);linarith]);(cases KO ρ 1<;>[(cases KO x2 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x4 2<;>[linarith;(cases KO ρ 0<;>linarith)])])]);(rcases ADO with ADO|ADO|ADO<;>[(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 2<;>linarith)]);(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 3<;>linarith)]);linarith])])])])])]
theorem Olp {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(SB 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=Olk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV4 s dv info OA)
 linarith only[hL]
theorem Oll (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:HZg H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ):
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ-393693:=by
 obtain ⟨_,f9,MX,Mv,Qf,Rc,TZ,⟨MQ,_⟩,_,Vu,_,_,⟨g1,_⟩,⟨_,g5_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ+393692:=OC lY
 linarith
theorem Olq {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(SB 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))-393693:=by
 have hL:=Oll _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV5 s dv info OA)
 linarith only[hL]
theorem Olm (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:HZh H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ):
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,RF,_,_,_,⟨XJ,f33_1⟩,⟨Zc,f34_1⟩,Xc,WH,⟨ZC,f37_1⟩,Oy,⟨ALO,f111_1⟩,_,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,g4_1⟩,⟨g5,_⟩,_,⟨g8,_⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-1:=OC lY
 rcases RF with RF|RF<;>[(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>[(cases KO x5 0<;>linarith);(cases KO x1 1<;>[linarith;(cases KO x5 1<;>[linarith;(cases KO x3 0<;>[(cases KO x4 2<;>[linarith;(cases KO x3 (-1)<;>[linarith;(cases KO x6 4<;>[(cases KO a 5<;>[linarith;(cases KO ρ (-1)<;>[(cases KO a 6<;>linarith);linarith])]);linarith])])]);linarith])])])]);(cases KO t 1<;>[(cases KO x5 0<;>[linarith;(cases KO x3 1<;>[(cases KO x4 (-1)<;>[(cases KO xC 1<;>[linarith;(cases KO τ 3<;>linarith)]);(cases KO ρ 1<;>linarith)]);(cases KO x2 3<;>[linarith;(cases KO ρ 3<;>[linarith;(cases KO x3 2<;>[(cases KO xC 6<;>linarith);linarith])])])])]);(cases KO x1 1<;>[(cases KO ρ 1<;>[(cases KO x2 1<;>[(cases KO ρ 0<;>linarith);linarith]);(cases KO x3 1<;>[(cases KO x4 (-2)<;>[linarith;(cases KO x2 2<;>linarith)]);(cases KO x4 (-4)<;>[(cases KO xC 5<;>[linarith;(cases KO x2 4<;>[linarith;(cases KO x7 2<;>[linarith;(cases KO ρ 4<;>linarith)])])]);(cases KO xC 4<;>linarith)])])]);(cases KO t 2<;>[(cases KO ρ 1<;>[(cases KO x4 0<;>[linarith;(cases KO x2 1<;>linarith)]);(cases KO x3 1<;>[(cases KO x7 1<;>linarith);(cases KO x2 4<;>linarith)])]);(cases KO x1 2<;>[(cases KO x5 1<;>[linarith;(cases KO x4 0<;>[(cases KO x6 0<;>[(cases KO x4 (-1)<;>[(cases KO x6 (-1)<;>[(cases KO x4 (-2)<;>[(cases KO x6 (-2)<;>[(cases KO x4 (-3)<;>[(cases KO x6 (-3)<;>[(cases KO x4 (-4)<;>[(cases KO x6 (-4)<;>[linarith;(cases KO xC 6<;>linarith)]);linarith]);(cases KO ρ 2<;>linarith)]);linarith]);(cases KO x2 3<;>linarith)]);linarith]);(cases KO x7 1<;>linarith)]);linarith]);(cases KO xC 1<;>[linarith;(cases KO τ 3<;>[linarith;(cases KO x2 2<;>linarith)])])]);(cases KO x6 1<;>[linarith;(cases KO ρ 0<;>linarith)])])]);(cases KO t 3<;>[(cases KO x5 1<;>[linarith;(cases KO ρ 0<;>[linarith;(cases KO x4 (-1)<;>[(cases KO x7 1<;>linarith);linarith])])]);(cases KO x1 3<;>[(cases KO x3 0<;>[(cases KO x6 2<;>[linarith;(cases KO x4 1<;>[linarith;(cases KO ρ (-1)<;>linarith)])]);(cases KO x7 1<;>[linarith;(cases KO ρ 1<;>linarith)])]);(cases KO t 4<;>[(cases KO x3 0<;>[(cases KO x4 1<;>[(cases KO x6 2<;>[(cases KO xC 1<;>linarith);linarith]);linarith]);linarith]);(cases KO x1 4<;>[(cases KO x5 2<;>[linarith;(cases KO ρ (-1)<;>[linarith;(cases KO x3 0<;>[(cases KO x7 1<;>linarith);linarith])])]);(cases KO t 5<;>[linarith;(cases KO x1 5<;>[(cases KO ρ (-2)<;>linarith);(cases KO t 6<;>linarith)])])])])])])])])])])]);(cases KO ρ 1<;>[(cases KO x1 1<;>[(cases KO x2 1<;>[(cases KO ρ 0<;>[linarith;(cases KO x5 0<;>linarith)]);linarith]);(cases KO ρ 0<;>[linarith;(cases KO x2 2<;>[(cases KO x5 1<;>[linarith;(cases KO x6 0<;>[linarith;(rcases Oy with Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Ko with Ko|Ko<;>linarith);(rcases Ko with Ko|Ko<;>linarith);linarith;linarith;linarith;(rcases Ko with Ko|Ko<;>[linarith;(cases KO x4 0<;>linarith)])])])]);linarith])])]);(cases KO x3 1<;>[(cases KO x4 (-2)<;>[(cases KO x1 1<;>[linarith;(cases KO x4 (-3)<;>[linarith;(rcases Ko with Ko|Ko<;>linarith)])]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO x2 2<;>[(cases KO x4 (-1)<;>linarith);linarith])])]);(cases KO x4 (-4)<;>[(cases KO xC 5<;>[linarith;(cases KO x2 4<;>[linarith;(cases KO x7 2<;>[linarith;(cases KO ρ 4<;>[linarith;(cases KO x2 6<;>linarith)])])])]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO xC 4<;>[(cases KO x2 3<;>linarith);(cases KO t 1<;>[(cases KO x2 3<;>linarith);(cases KO x1 1<;>linarith)])])])])])])]
theorem Olr {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(SB 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))+0:=by
 have hL:=Olm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV6 s dv info OA)
 linarith only[hL]
theorem OyK {j:ℕ} (OA:j=1):
 Brp ⟨372223,1022216,0,133334,-1222216,1566656,200003⟩ Cis 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=Oln s div info OA
  norm_num [Cis,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Olo s div info OA
  norm_num [Cis,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Olp s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [Cis,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=Olq s div info OA
  norm_num [Cis,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Olr s div info OA
  norm_num [Cis,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem OyL {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:Cis.total
  ((⟨372223,1022216,0,133334,-1222216,1566656,200003⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs Cis
   4200003 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[Cis,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
def CiS:SK:=⟨6939399,4130273,393693,1906817,107903,728414,22467⟩
theorem OZ9 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:Flp H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633231*xC-158311*y+5162840*ρ-3999980*τ+6939399:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,⟨Pt,f11_1⟩,_,Mv,Qf,Rc,TZ,OO,⟨MQ,f19_1⟩,Ko,_,_,Uw,⟨Vu,f27_1⟩,⟨f29,f29_1⟩,WH,ZC,Pl,_,ANa,⟨AT7,f113_1⟩,⟨A2t,f114_1⟩,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,g1_1⟩,_,_,⟨g8,_⟩,_⟩:=hh
 by_contra! lY
 have KG:0<=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633231*xC+158311*y-5162840*ρ+3999980*τ-6939400:=OC lY
 rcases Uw with Uw|Uw|Uw<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);(rcases WH with WH|WH|WH|WH|WH|WH|WH|WH<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x4 0<;>[linarith;(cases KO x6 1<;>linarith)]);(cases KO x3 0<;>[linarith;(cases KO x6 1<;>linarith)])]);(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x4 0<;>[linarith;(cases KO x6 1<;>linarith)]);(cases KO t 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);(cases KO x6 1<;>linarith)])])]);(rcases WH with WH|WH|WH|WH|WH|WH|WH|WH<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x1 1<;>linarith);linarith;(cases KO x4 0<;>[linarith;(cases KO x5 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x1 1<;>linarith)])])]);linarith;(cases KO x4 0<;>[linarith;(cases KO x5 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x1 1<;>linarith)])])]);linarith;linarith;linarith;linarith;linarith]);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x1 1<;>linarith);linarith;(cases KO x3 0<;>[linarith;(cases KO x5 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x1 1<;>linarith)])])]);linarith;(cases KO x3 0<;>[linarith;(cases KO x5 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x1 1<;>linarith)])])]);linarith;linarith;linarith;linarith;linarith])]);(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x1 1<;>linarith);linarith;(cases KO x4 0<;>[linarith;(cases KO x5 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x1 1<;>linarith)])])]);linarith;(cases KO x4 0<;>[linarith;(cases KO x5 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x1 1<;>linarith)])])]);linarith;linarith;linarith;linarith;linarith]);(cases KO t 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x3 (-1)<;>[(cases KO ρ 1<;>[linarith;(rcases OO with OO|OO|OO<;>[linarith;(cases KO x1 3<;>linarith);linarith])]);(cases KO x4 0<;>linarith)])]);(cases KO x6 1<;>[linarith;(cases KO x8 1<;>[linarith;(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>linarith)])])])])])]
theorem Oas {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158311*(y)-1934844*(τ)+2633231*(SB 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))+6939399:=by
 have hL:=OZ9 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HUB s dv info OA)
 linarith only[hL]
theorem OaA (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:Flq H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ):
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633231*xC-158311*y+5162840*ρ-3999980*τ+4130273:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,Mv,Qf,Rc,TZ,OO,_,⟨MQ,f19_1⟩,Ko,Om,RF,PA,⟨Rm,f31_1⟩,⟨yQ,f32_1⟩,⟨XJ,f33_1⟩,⟨_,f35_1⟩,qG,XW,Pl,⟨ALO,_⟩,⟨_,f114_1⟩,⟨gdv,_⟩,_,⟨g1,_⟩,⟨g2,g2_1⟩,_,⟨g4,_⟩,⟨g7,g7_1⟩,_⟩:=hh
 by_contra! lY
 have KG:0<=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633231*xC+158311*y-5162840*ρ+3999980*τ-4130274:=OC lY
 rcases PA with PA|⟨PA,f26_1⟩<;>[(rcases Om with Om|Om|Om|Om<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x5 0<;>[linarith;(cases KO x6 0<;>[linarith;(cases KO x1 1<;>[(cases KO ρ 0<;>linarith);(cases KO x4 1<;>[linarith;(rcases RF with RF|RF<;>[linarith;(cases KO x6 1<;>[linarith;(cases KO x3 2<;>[linarith;(cases KO x4 2<;>[linarith;(cases KO x6 2<;>[linarith;(cases KO x3 3<;>linarith)])])])])])])])])]);linarith]);(rcases qG with qG|qG|qG|qG|qG|qG|qG|qG<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);linarith;linarith;linarith;(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);linarith;linarith;linarith;(cases KO x1 1<;>[(cases KO x6 0<;>[linarith;(cases KO t 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);(cases KO x3 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith)])])]);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x2 1<;>linarith);(cases KO x2 2<;>linarith);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x3 0<;>[linarith;(cases KO x4 1<;>linarith)])]);linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x3 0<;>[linarith;(cases KO x4 1<;>linarith)])]);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith])]);linarith;linarith;linarith;linarith])]);(cases KO x1 1<;>[(cases KO x5 0<;>[linarith;(cases KO t 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);(cases KO x3 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith)])])]);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x2 1<;>linarith);(cases KO x2 2<;>linarith);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x3 0<;>[linarith;(cases KO x4 1<;>linarith)])]);linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x3 0<;>[linarith;(cases KO x4 1<;>linarith)])]);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith])]);linarith;linarith;linarith;linarith])])]);(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x6 0<;>[linarith;(cases KO ρ 0<;>linarith)]);linarith]);linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);linarith;linarith;linarith;(cases KO x1 1<;>[(cases KO x6 0<;>[linarith;(cases KO t 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);(cases KO x3 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith)])])]);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x2 1<;>linarith);(cases KO x2 2<;>linarith);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x3 0<;>[linarith;(cases KO x4 1<;>linarith)])]);linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x3 0<;>[linarith;(cases KO x4 1<;>linarith)])]);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith])]);linarith;linarith;linarith;linarith])]);(cases KO t 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);(cases KO ρ 1<;>[linarith;(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>[(cases KO x6 0<;>linarith);linarith]);(cases KO x2 3<;>[linarith;(cases KO x3 (-4)<;>[(cases KO x6 (-2)<;>linarith);linarith])]);linarith])])]);(cases KO x4 1<;>[linarith;(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[linarith;(cases KO x2 2<;>[linarith;(rcases OO with OO|OO|OO<;>linarith)]);linarith;linarith;(cases KO x1 1<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith)]);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith])]);linarith;linarith;linarith;linarith])])])])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x5 0<;>[linarith;(cases KO x6 0<;>[linarith;(cases KO ρ 0<;>[(cases KO a 2<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x4 1<;>[linarith;(rcases RF with RF|RF<;>[linarith;(cases KO x6 1<;>[linarith;(cases KO x3 2<;>[linarith;(cases KO x4 2<;>[linarith;(cases KO x6 2<;>[linarith;(cases KO x3 3<;>linarith)])])])])])])])]);linarith])])]);(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith)])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x5 0<;>[linarith;(cases KO x6 0<;>[linarith;(cases KO ρ 0<;>[(cases KO a 2<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x4 1<;>linarith)])]);linarith])])]);linarith])]);(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases qG with qG|qG|qG|qG|qG|qG|qG|qG<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x4 1<;>linarith)])])]
theorem Oat {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158311*(y)-1934844*(τ)+2633231*(SB 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))+4130273:=by
 have hL:=OaA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HUC s dv info OA)
 linarith only[hL]
theorem OaB (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) (hh:Flr H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ):
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0-728414*xA+2633231*xC-158311*y+5162840*ρ-3999980*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,Mv,Qf,Rc,TZ,OO,⟨MQ,f19_1⟩,Ko,Om,RF,PA,Vu,⟨WH,f36_1⟩,_,⟨AZZ,f110_1⟩,⟨ALO,_⟩,ANa,_,⟨_,f114_1⟩,⟨gdv,_⟩,⟨g1,_⟩,⟨_,g2_1⟩,_⟩:=hh
 by_contra! lY
 have KG:0<=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0+728414*xA-2633231*xC+158311*y-5162840*ρ+3999980*τ-1:=OC lY
 rcases Om with Om|Om|Om|Om<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(cases KO t 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith);(cases KO x1 1<;>[(cases KO x2 1<;>linarith);(cases KO t 2<;>[(cases KO x2 1<;>linarith);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[linarith;(cases KO x1 3<;>[linarith;(cases KO t 4<;>[linarith;(cases KO x1 4<;>[linarith;(cases KO t 5<;>[linarith;(cases KO x1 5<;>linarith)])])])])])])])])])]);linarith]);(cases KO x2 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);(cases KO ρ 1<;>[(cases KO x3 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x2 2<;>linarith)])]);(rcases OO with OO|OO|OO<;>[(cases KO x3 2<;>linarith);(cases KO x3 3<;>linarith);linarith])])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(cases KO t 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith);(cases KO x1 1<;>[(cases KO x2 1<;>linarith);(cases KO t 2<;>[(cases KO x2 1<;>linarith);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[linarith;(cases KO x1 3<;>[linarith;(cases KO t 4<;>[linarith;(cases KO x1 4<;>[linarith;(cases KO t 5<;>[linarith;(cases KO x1 5<;>linarith)])])])])])])])])])]);(cases KO x2 1<;>[linarith;(cases KO x3 1<;>linarith)])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(cases KO t 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith);(cases KO x1 1<;>[(cases KO x2 1<;>linarith);(cases KO t 2<;>[(cases KO x2 1<;>linarith);(cases KO x1 2<;>[linarith;(cases KO t 3<;>linarith)])])])])]);linarith])]
theorem Oau {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158311*(y)-1934844*(τ)+2633231*(SB 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=OaB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HUD s dv info OA)
 linarith only[hL]
theorem OaC (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:Fls H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633231*xC-158311*y+5162840*ρ-3999980*τ-393693:=by
 obtain ⟨⟨f6,f6_1⟩,f9,MX,_,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,⟨RF,f22_1⟩,⟨Xt,f25_1⟩,_,_,_,⟨g1,_⟩,⟨_,g6_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633231*xC+158311*y-5162840*ρ+3999980*τ+393692:=OC lY
 cases KO x2 1<;>linarith
theorem Oav {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158311*(y)-1934844*(τ)+2633231*(SB 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))-393693:=by
 have hL:=OaC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HUE s dv info OA)
 linarith only[hL]
theorem OaD (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:Flt H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633231*xC-158311*y+5162840*ρ-3999980*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,OO,W8,⟨MQ,f19_1⟩,Ko,VQ,Rm,⟨XJ,f33_1⟩,⟨Zc,f34_1⟩,⟨Xc,f35_1⟩,⟨ZC,f37_1⟩,f44,Sc,Pl,⟨ALO,_⟩,_,⟨_,f114_1⟩,_,⟨gC,_⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,_,⟨g8,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633231*xC+158311*y-5162840*ρ+3999980*τ-1:=OC lY
 rcases Rm with Rm|Rm|Rm<;>[(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[(cases KO t 1<;>linarith);linarith;(cases KO t 1<;>[(cases KO x6 0<;>linarith);(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[linarith;(rcases Ko with Ko|Ko<;>[linarith;(cases KO x5 1<;>linarith)]);linarith;linarith])]);linarith;linarith;linarith;(rcases Ko with Ko|Ko<;>[(cases KO t 1<;>linarith);(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[(cases KO t 1<;>linarith);linarith;(cases KO t 1<;>[linarith;(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[linarith;(cases KO x5 1<;>linarith);linarith;linarith])]);linarith;linarith;linarith;(cases KO x7 0<;>[linarith;(cases KO a 3<;>[(cases KO x1 1<;>[(cases KO t 1<;>[linarith;(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[linarith;(cases KO x4 0<;>[linarith;(cases KO x5 1<;>linarith)]);linarith;linarith])]);(cases KO x4 0<;>linarith)]);(cases KO t 2<;>[linarith;(cases KO x4 0<;>[(cases KO xC 1<;>[linarith;(cases KO x2 2<;>linarith)]);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[linarith;linarith;linarith;linarith;(cases KO x6 1<;>[linarith;(cases KO τ 2<;>linarith)]);(cases KO t 3<;>linarith);linarith;linarith;linarith;linarith])])])])]);(cases KO x6 0<;>[linarith;(cases KO a 3<;>[(cases KO x1 1<;>[(cases KO t 1<;>[linarith;(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[linarith;(cases KO x4 0<;>[linarith;(cases KO x5 1<;>linarith)]);linarith;linarith])]);(cases KO x4 0<;>linarith)]);(cases KO t 2<;>[linarith;(cases KO x4 0<;>[(cases KO xC 1<;>[linarith;(cases KO x2 2<;>linarith)]);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[linarith;linarith;linarith;linarith;(cases KO x6 1<;>[linarith;(cases KO x7 1<;>linarith)]);(cases KO t 3<;>linarith);linarith;linarith;linarith;linarith])])])])])])]);(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[(cases KO t 1<;>linarith);linarith;(cases KO t 1<;>[(cases KO τ 1<;>linarith);(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[linarith;(rcases Ko with Ko|Ko<;>[linarith;(cases KO x5 1<;>linarith)]);linarith;linarith])]);linarith;linarith;linarith;(rcases Ko with Ko|Ko<;>[(cases KO t 1<;>linarith);(cases KO x7 0<;>[linarith;(cases KO a 3<;>[(cases KO x1 1<;>[(cases KO t 1<;>[linarith;(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[linarith;(cases KO x4 0<;>[linarith;(cases KO x5 1<;>linarith)]);linarith;linarith])]);(cases KO x4 0<;>linarith)]);(cases KO t 2<;>[linarith;(cases KO x4 0<;>[(cases KO xC 1<;>[linarith;(cases KO x2 2<;>linarith)]);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[linarith;linarith;linarith;linarith;(cases KO x7 1<;>[(cases KO τ 2<;>linarith);linarith]);(cases KO t 3<;>linarith);linarith;linarith;linarith;linarith])])])])])]);(cases KO t 1<;>[(cases KO x3 1<;>[(cases KO x4 (-1)<;>[(cases KO xC 1<;>[linarith;(cases KO τ 3<;>linarith)]);(cases KO x7 0<;>linarith)]);(cases KO x2 3<;>[(rcases OO with OO|OO|OO<;>linarith);(cases KO x7 (-2)<;>[(rcases W8 with W8|W8|W8<;>linarith);linarith])])]);(rcases Ko with Ko|Ko<;>[linarith;(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[linarith;(cases KO x5 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x4 0<;>[(cases KO xC 1<;>[linarith;(cases KO x2 2<;>[linarith;(rcases OO with OO|OO|OO<;>linarith)])]);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[linarith;linarith;linarith;linarith;(cases KO x7 1<;>linarith);(cases KO t 3<;>linarith);linarith;linarith;linarith;linarith])])])]);(cases KO x5 1<;>linarith);linarith])])])])]);(rcases Ko with Ko|Ko<;>[(cases KO x5 1<;>[linarith;(cases KO x7 1<;>[linarith;(cases KO x3 0<;>[(cases KO x4 2<;>[linarith;(cases KO x5 2<;>[linarith;(cases KO x7 2<;>[linarith;(cases KO ρ (-2)<;>[(cases KO x3 (-1)<;>[(cases KO x1 4<;>[linarith;(cases KO x5 3<;>linarith)]);linarith]);linarith])])])]);linarith])])]);(cases KO t 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x1 2<;>[linarith;(cases KO t 3<;>[linarith;(cases KO x1 3<;>[linarith;(cases KO t 4<;>linarith)])])])])])])]);(rcases Ko with Ko|Ko<;>[(cases KO x5 1<;>[linarith;(cases KO x3 0<;>[(cases KO x4 2<;>linarith);linarith])]);(cases KO t 1<;>[linarith;(cases KO x1 1<;>linarith)])])]
theorem Oaw {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158311*(y)-1934844*(τ)+2633231*(SB 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))+0:=by
 have hL:=OaD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HUF s dv info OA)
 linarith only[hL]
theorem OlQ {j:ℕ} (OA:2<=j):
 Brp ⟨258142,1934864,0,-158311,-1934844,2633231,0⟩ CiS 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=Oas s div info OA
  norm_num [CiS,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Oat s div info OA
  norm_num [CiS,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Oau s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [CiS,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=Oav s div info OA
  norm_num [CiS,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Oaw s div info OA
  norm_num [CiS,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem OlZ {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:CiS.total
  ((⟨258142,1934864,0,-158311,-1934844,2633231,0⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs CiS
   3999980 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[CiS,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
