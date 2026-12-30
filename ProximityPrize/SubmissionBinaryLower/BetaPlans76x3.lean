import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x2
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ucZ ucV ucK ubY ubQ
open ucg ucb udR uby ucu
open udD (G_val)
open udj (three)
open scoped Classical
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private noncomputable def nativeExceptionalSites (D:ubN):Finset I:=
 Finset.univ.filter fun i=>D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
theorem gapMarkedCap76 {u₀ u₁:I->Fld} {q:ℕ} {f:Model u₀ u₁ q}
  {z:Fld} {P:Fld[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap:∀ i,f.k i<=3) (many:ueX.A6430<=Az.card):
  G_val f.WF f.k Az+2*((uhD f).card:ℤ)-2*((Az∩uhD f).card:ℤ)<=(f.WF:ℤ)-5242874+4*count f.k 0+2*count f.k 1-
    2*count f.k 3-235680+2*exceptionalCount f:=by
 let oneSites:=Finset.univ.filter (fun i:I=> f.k i=1)
 have miss:(uhD f \ Az)⊆nativeExceptionalSites d.D ∪ (oneSites \ Az):=by
  intro i hi
  obtain ⟨hm,ho⟩:=Finset.mem_sdiff.mp hi
  rcases Finset.mem_union.mp (u2y hm) with h|h
  .have row:=ukj.mp h
   exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
     d.orders.symm ▸ row.1,(d.slopeFibre i).mpr row.2.1⟩)
  .exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
     ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp h).1⟩,ho⟩)
 have cnt:((uhD f \ Az).card:ℤ)<=exceptionalCount f+(oneSites \ Az).card:=by
  have a: (uhD f \ Az).card<=(nativeExceptionalSites d.D).card+(oneSites \ Az).card:=
    (Finset.card_le_card miss).trans (Finset.card_union_le _ _)
  change (uhD f \ Az).card<=nativeExceptional d.D+(oneSites \ Az).card at a
  rw[<-ucu.uss d] at a
  exact_mod_cast a
 have oneFit:oneSites∩Az=Az.filter (fun i=> f.k i=1):=by
  ext i
  simp only[oneSites,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_comm
 have first := Finset.card_sdiff_add_card_inter (uhD f) Az
 rw[Finset.inter_comm (uhD f) Az] at first
 have next := Finset.card_sdiff_add_card_inter oneSites Az
 rw[oneFit] at next
 change (oneSites \ Az).card+(Az.filter (fun i=> f.k i=1)).card=count f.k 1 at next
 have firstZ:((uhD f \ Az).card:ℤ)+(Az∩uhD f).card=(uhD f).card:=by exact_mod_cast first
 have nextZ:((oneSites \ Az).card:ℤ)+(Az.filter (fun i=> f.k i=1)).card=count f.k 1:=by exact_mod_cast next
 have split (i:I):
    2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
      (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
  have hi:=cap i
  interval_cases f.k i <;> decide
 have forced:=uADf.upI d
 have one (k:ℕ):(Az.filter (fun i=> f.k i=k)).card<=count f.k k:=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have third:Az.filter (fun i=>f.k i=3)=three f:=by
  ext i
  simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
  exact ⟨And.right,fun hi=>⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩⟩
 have charge:=uld.uz9 d cap
 rw[charge]
 simp_rw[split]
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
 simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
  third,show (three f).card=count f.k 3 from rfl]
 have manyZ:(1476660:ℤ)<=Az.card:=by exact_mod_cast many
 have h0:((Az.filter (fun i=>f.k i=0)).card:ℤ)<=count f.k 0:=by exact_mod_cast one 0
 have h1:((Az.filter (fun i=>f.k i=1)).card:ℤ)<=count f.k 1:=by exact_mod_cast one 1
 linarith only[manyZ,h0,cnt,firstZ,nextZ]
theorem weightedGapCredit76 {G miss cap joint width depth:ℤ}
  (hG:G<=cap) (joined:G+2*miss<=joint) (hd:0<=depth) (hw:depth<=width):
  width*G+2*depth*miss<=(width-depth)*cap+depth*joint:=by
  calc
    width*G+2*depth*miss = (width-depth)*G+depth*(G+2*miss) := by ring
    _≤(width-depth)*cap+depth*joint :=
      add_le_add (mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr hw))
        (mul_le_mul_of_nonneg_left joined hd)
theorem payOrderFour76 {u₀ u₁:I->Fld} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5671510)
 (height:mixed q f.F<=42*q) (cap:∀ i,f.k i<=3)
 (ev38:exceptionalCount f+3*(three f).card<=289413)
 (ones:count f.k 1<=262535)
 (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset I)
 (native:∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
 (gap:∀ z∈S,G_val f.WF f.k (Az z)<83301)
:
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:ℤ:=count f.k 0
 let n₁:ℤ:=count f.k 1
 let n₃:ℤ:=count f.k 3
 let E:ℤ:=exceptionalCount f
 let F:ℤ:=(uhD f).card
 let r₄:ℤ:=(uh6 f).card
 let tau:ℤ:=den.natDegree
 let gapMax:=t+4*n₀+2*n₁-2*n₃-235680
 (noPay:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999) ->
 (geo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁) ->
 (sites:2*E<=t+tau) ->
 (markCount:F<=n₁+E) ->
 (fourthCount:r₄<=n₁) ->
 (bound:3936928*n₃+383376*E+1003588*tau+1048566601344<=
    4000146*t+6231389*n₀+3014636*n₁+56791*F+224671*r₄) ->
 (tiltBound:3936928*n₃+283376*E+1003588*tau+1048566601344<=
    4002646*t+6253889*n₀+2947136*n₁+136791*F+304671*r₄) ->
 (denBound:3936928*n₃+383376*E+1013588*tau+1048566601344<=
    4000146*t+6241389*n₀+3024636*n₁+56791*F+224671*r₄) ->
 (hBPfour0:6278625*n₃+38338*E+1665095*tau+1048583902848<=4000000*t+6775088*n₀+3406567*n₁+107903*F+426875*r₄) ->
 (hBPfour1:7480163*n₃+728414*E+100359*tau+1048584689280<=4000000*t+5302395*n₀+1968391*n₁+107903*F+426875*r₄) ->
 (hBPfour2:6071933*n₃+728414*E+1906817*tau+1048584164992<=4000000*t+7072859*n₀+3725355*n₁+107903*F+426875*r₄) ->
 (hBPfour3:393693*n₃+728414*E+1274872*tau+1048583378560<=4000000*t+6717445*n₀+3439292*n₁+5679*F+22467*r₄) ->
 (hiGap:30000<gapMax) ->
 FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 intro t n₀ n₁ n₃ E F r₄ tau gapMax noPay geo sites markCount fourthCount bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3 hiGap
 have hn0:0<=n₀:=Int.natCast_nonneg _
 have hn1:0<=n₁:=Int.natCast_nonneg _
 have hn3:0<=n₃:=Int.natCast_nonneg _
 have hE:0<=E:=Int.natCast_nonneg _
 have hf:0<=F:=Int.natCast_nonneg _
 have hr:0<=r₄:=Int.natCast_nonneg _
 have htau0:0<=tau:=Int.natCast_nonneg _
 have hr_le:r₄<=F:=Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)
 have hfhi:F<=45000:=Int.ofNat_le.mpr (by rw[u2x];exact min_le_left _ _)
 have realGap (z:Fld) (hz:z∈S):G_val f.WF f.k (Az z)<=gapMax:=by
  obtain ⟨d⟩:=native z hz
  have many:ueX.A6430<=(Az z).card:=(by decide:ueX.A6430<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
  have split (i:I):
     2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
       (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
   have hi:=cap i
   interval_cases f.k i <;> decide
  have forced:=uADf.upI d
  have one (k:ℕ):((Az z).filter (fun i=> f.k i=k)).card<=count f.k k:=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have third:(Az z).filter (fun i=> f.k i=3)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   exact ⟨And.right,fun hi=>⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩⟩
  have charge:=uld.uz9 d cap
  rw[charge]
  simp_rw[split]
  rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,
   third,show (three f).card=count f.k 3 from rfl]
  have manyZ:(1476660:ℤ)<=(Az z).card:=by exact_mod_cast many
  have h0:(((Az z).filter (fun i=> f.k i=0)).card:ℤ)<=count f.k 0:=by exact_mod_cast one 0
  have h1:(((Az z).filter (fun i=> f.k i=1)).card:ℤ)<=count f.k 1:=by exact_mod_cast one 1
  dsimp [gapMax,t,n₀,n₁,n₃]
  linarith only[manyZ,h0,h1]
 have markedGap (z:Fld) (hz:z∈S):
   G_val f.WF f.k (Az z)+2*((uhD f).card:ℤ)-2*((Az z ∩ uhD f).card:ℤ)<=gapMax+2*E:=by
  obtain ⟨d⟩:=native z hz
  have many:ueX.A6430<=(Az z).card:=(by decide:ueX.A6430<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
  exact gapMarkedCap76 d cap many
 have creditAt {width depth limit eMax:ℤ} (hd:0<=depth) (hw:depth<=width)
     (hg:gapMax<=limit) (he:E<=eMax) (z:Fld) (hz:z∈S):
     width*G_val f.WF f.k (Az z)+2*depth*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=
       (width-depth)*limit+depth*(limit+2*eMax):=by
  have ag:= (realGap z hz).trans hg
  have jg:=markedGap z hz
  have joined:G_val f.WF f.k (Az z)+2*(((uhD f).card:ℤ)-(Az z∩uhD f).card)<=limit+2*eMax:=by
   linarith only[jg,hg,he]
  exact weightedGapCredit76 ag joined hd hw
 have oldBound:3936928*n₃+383376*E+1003588*tau+1048566601344<=
    4000146*t+6251389*n₀+3014636*n₁+56791*F+224671*r₄:=by linarith only[bound,hn0]
 by_cases mid:gapMax<=50000
 .have oldNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau<=285024999999:=by
   linarith only[noPay]
  have oldGeo:2097176+E+16*n₃<=8*t+12*n₀+7*n₁:=by linarith only[geo]
  have oldInvoice:3999926*262144+10000000+1003588*tau<=4000146*t+
    6251389*n₀+3014636*n₁-3936928*n₃+56791*F+224671*r₄-383376*E:=by linarith only[oldBound]
  have pass:uADfMid76.AffinePassFor f den.natDegree false:=
    uADfMid76.paidMid76 q hq hn0 hn1 hn3 hE hf hr hr_le hfhi markCount
      oldNo (by clear * - mid;dsimp [gapMax] at mid; omega) oldGeo oldInvoice hBPfour0 hBPfour1 hBPfour2 hBPfour3
  exact uADfMid76.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>(realGap z hz).trans_lt (by clear * - mid;omega))
    (uADfMid76.uzX hq f wfLo height cap den red pass)
 by_cases sel1:45000<=E
 .have pass:uADfFourstronghigh076.AffinePassFor f den.natDegree false:=
   uADfFourstronghigh076.paidExceptional76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay geo hn0 hn1 hn3 hf hr (by clear * - sel1; omega) bound hBPfour0 hBPfour1 hBPfour2 hBPfour3
  exact uADfFourstronghigh076.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native gap (uADfFourstronghigh076.uzX hq f wfLo height cap den red pass)
 by_cases sel2:83300<=gapMax
 .have pass:uADfFourstronghigh076.AffinePassFor f den.natDegree false:=
   uADfFourstronghigh076.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay markCount (by clear * - sel2 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hE hf hr htau0 bound tiltBound hBPfour0 hBPfour1 hBPfour2 hBPfour3
  exact uADfFourstronghigh076.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native gap (uADfFourstronghigh076.uzX hq f wfLo height cap den red pass)
 by_cases sel3:gapMax<=58000 /\ tau<=75000
 .have pass:uADfFour1076.AffinePassFor f den.natDegree false:=
   uADfFour1076.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay (by clear * - sel3 mid; dsimp only [gapMax] at *; omega) sites (by clear * - sel3 mid; dsimp only [gapMax] at *; omega) (by clear * - sel3; omega) hn0 hn1 hn3 hE hf hr oldBound tiltBound hBPfour0 hBPfour1 hBPfour2 hBPfour3
  exact uADfFour1076.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>(realGap z hz).trans_lt (by clear * - sel1 sel3;omega)) (uADfFour1076.uzX hq f wfLo height cap den red pass)
 by_cases sel4:gapMax<=58000 /\ 75000<=tau
 .have pass:uADfFour1176.AffinePassFor f den.natDegree false:=
   uADfFour1176.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay (by clear * - sel4 mid; dsimp only [gapMax] at *; omega) markCount (by clear * - sel4 mid; dsimp only [gapMax] at *; omega) (by clear * - sel4; omega) hn0 hn1 hn3 hE oldBound tiltBound hBPfour0 hBPfour1 hBPfour2 hBPfour3
  exact uADfFour1176.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>(realGap z hz).trans_lt (by clear * - sel1 sel4;omega)) (uADfFour1176.uzX hq f wfLo height cap den red pass)
 by_cases sel5:58000<=gapMax /\ gapMax<=65000 /\ E<=8000
 .have pass:uADfFourstrongdenrefund076.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund076.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le noPay markCount (by clear * - sel5 mid; dsimp only [gapMax] at *; omega) (by clear * - sel5 mid; dsimp only [gapMax] at *; omega) hn0 hn1 hn3 hE hr (by clear * - sel1 sel5;omega) bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3
  exact uADfFourstrongdenrefund076.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>creditAt (width:=3077) (depth:=166) (limit:=65000) (eMax:=8000) (by decide) (by decide) (by clear * - sel1 sel5;omega) (by clear * - sel1 sel5;omega) z hz) (uADfFourstrongdenrefund076.uzX hq f wfLo height cap den red pass)
 by_cases sel6:58000<=gapMax /\ gapMax<=65000 /\ 8000<=E
 .have pass:uADfFourstrongdenrefund176.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund176.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay (by clear * - sel6 mid; dsimp only [gapMax] at *; omega) (by clear * - sel6 mid; dsimp only [gapMax] at *; omega) hn0 hn1 hn3 hr (by clear * - sel6; omega) (by clear * - sel1 sel6;omega) bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3
  exact uADfFourstrongdenrefund176.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>creditAt (width:=2718) (depth:=79) (limit:=65000) (eMax:=45000) (by decide) (by decide) (by clear * - sel1 sel6;omega) (by clear * - sel1 sel6;omega) z hz) (uADfFourstrongdenrefund176.uzX hq f wfLo height cap den red pass)
 by_cases sel7:65000<=gapMax /\ gapMax<=73000 /\ E<=8000
 .have pass:uADfFourstrongdenrefund376.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund376.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le noPay markCount (by clear * - sel7 mid; dsimp only [gapMax] at *; omega) (by clear * - sel7 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hE hf hr (by clear * - sel1 sel7;omega) bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3
  exact uADfFourstrongdenrefund376.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>creditAt (width:=3004) (depth:=163) (limit:=73000) (eMax:=8000) (by decide) (by decide) (by clear * - sel1 sel7;omega) (by clear * - sel1 sel7;omega) z hz) (uADfFourstrongdenrefund376.uzX hq f wfLo height cap den red pass)
 by_cases sel8:65000<=gapMax /\ gapMax<=73000 /\ 8000<=E
 .have pass:uADfFourstrongdenrefund476.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund476.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay markCount (by clear * - sel8 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hf hr (by clear * - sel8; omega) bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3
  exact uADfFourstrongdenrefund476.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>creditAt (width:=2690) (depth:=111) (limit:=73000) (eMax:=45000) (by decide) (by decide) (by clear * - sel1 sel8;omega) (by clear * - sel1 sel8;omega) z hz) (uADfFourstrongdenrefund476.uzX hq f wfLo height cap den red pass)
 by_cases sel9:73000<=gapMax /\ gapMax<=83300 /\ E<=8000
 .have pass:uADfFourstrongdenrefund676.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund676.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le noPay markCount (by clear * - sel9 mid; dsimp only [gapMax] at *; omega) hn0 hn1 hn3 hE hf hr (by clear * - sel1 sel9;omega) bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3
  exact uADfFourstrongdenrefund676.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>creditAt (width:=2709) (depth:=156) (limit:=83300) (eMax:=8000) (by decide) (by decide) (by clear * - sel1 sel9;omega) (by clear * - sel1 sel9;omega) z hz) (uADfFourstrongdenrefund676.uzX hq f wfLo height cap den red pass)
 by_cases sel10:73000<=gapMax /\ gapMax<=83300 /\ 8000<=E
 .have pass:uADfFourstrongdenrefund776.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund776.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay markCount (by clear * - sel10 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hf hr (by clear * - sel10; omega) bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3
  exact uADfFourstrongdenrefund776.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>creditAt (width:=2740) (depth:=107) (limit:=83300) (eMax:=45000) (by decide) (by decide) (by clear * - sel1 sel10;omega) (by clear * - sel1 sel10;omega) z hz) (uADfFourstrongdenrefund776.uzX hq f wfLo height cap den red pass)
 exfalso
 clear * - mid sel1 sel2 sel3 sel4 sel5 sel6 sel7 sel8 sel9 sel10
 omega
end ProximityPrize.SubmissionBinaryLower.ufn
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bpRj10 : Rate:=⟨7271588,4827139,393693,1782685,5679,728414,22467⟩
theorem bpLj10k0 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHj10 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ+7271588:=by
 obtain ⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f22,f23,⟨_,f26_1⟩,f27,f28,f39,⟨f113,f113_1⟩,_,f104⟩:=hh
 by_contra! bad0
 have bad : 0<=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-7271589:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x2 0<;>[linarith;(rcases f22 with f22|f22<;>linarith)]);(rcases f23 with f23|f23|f23<;>[linarith;linarith;(rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT φ 2<;>[(cases bpT τ 2<;>[(cases bpT x1 1<;>linarith);linarith]);(cases bpT ρ 0<;>[linarith;(cases bpT x3 (-1)<;>[(rcases f104 with f104|f104|f104<;>[(cases bpT x1 2<;>linarith);linarith;linarith]);(cases bpT t 1<;>linarith)])])]);(cases bpT φ 4<;>[(cases bpT ρ 0<;>linarith);(cases bpT ρ 0<;>[linarith;(cases bpT x3 (-1)<;>[linarith;(cases bpT t 1<;>linarith)])])]);linarith;(cases bpT ρ 0<;>linarith);(cases bpT φ 3<;>[(cases bpT ρ 0<;>[linarith;(cases bpT t 1<;>linarith)]);(cases bpT ρ 0<;>[linarith;(cases bpT x3 (-1)<;>[(rcases f104 with f104|f104|f104<;>linarith);(cases bpT t 1<;>linarith)])])])])])]
theorem bpSj10k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(ucQ76 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))+7271588:=by
 have hL:=bpLj10k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj10 s dv info lev)
 linarith only[hL]
theorem bpLj10k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ) (hh:bpHj11 H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ) :
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ+4827139:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,_,_,f24,f26,_,⟨f31,f31_1⟩,⟨f32,f32_1⟩,f33,f34,f45,⟨f111,_⟩,_,_,⟨gC,gC_1⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨_,g4_1⟩,_,⟨_,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-4827140:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f26 with f26|⟨f26,f26_1⟩<;>[(cases bpT x5 0<;>[linarith;(cases bpT ρ (-1)<;>[(rcases f24 with f24|f24<;>[(cases bpT x1 2<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT x4 2<;>linarith)])]);linarith]);(cases bpT x3 0<;>[(cases bpT a 2<;>linarith);linarith])])]);linarith]);(rcases f26 with f26|⟨f26,f26_1⟩<;>[(cases bpT t 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT ρ 1<;>[linarith;(cases bpT x3 1<;>[(cases bpT x4 (-2)<;>linarith);linarith])])]);(cases bpT x1 1<;>[(cases bpT ρ 1<;>[(cases bpT x4 0<;>linarith);(cases bpT x3 1<;>[(cases bpT x6 1<;>linarith);(cases bpT x2 4<;>[linarith;(cases bpT x6 2<;>linarith)])])]);(cases bpT t 2<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x2 2<;>[linarith;(cases bpT x6 1<;>linarith)])]);(cases bpT x1 2<;>[(cases bpT x5 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT τ 2<;>[(cases bpT x2 1<;>linarith);linarith]);(cases bpT x6 1<;>[linarith;(cases bpT x4 (-3)<;>[(cases bpT xC 5<;>[linarith;(cases bpT x2 4<;>linarith)]);linarith])])])]);(rcases f24 with f24|f24<;>[(cases bpT t 3<;>[(cases bpT x5 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT x4 0<;>linarith)]);(cases bpT x2 3<;>linarith)])]);(cases bpT x1 3<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT x3 0<;>[(cases bpT x2 2<;>linarith);(cases bpT x4 (-2)<;>[(cases bpT ρ 1<;>linarith);linarith])])]);(cases bpT t 4<;>[(cases bpT x4 1<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT x1 4<;>[(cases bpT x5 2<;>[linarith;(cases bpT ρ (-2)<;>[linarith;(cases bpT x4 1<;>[(cases bpT x2 2<;>[linarith;(cases bpT x6 1<;>linarith)]);linarith])])]);(cases bpT t 5<;>[linarith;(cases bpT x1 5<;>[(cases bpT x3 (-1)<;>linarith);(cases bpT t 6<;>[linarith;(cases bpT x1 6<;>linarith)])])])])])])]);linarith])])])])]);(cases bpT x5 1<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT φ 1<;>linarith);linarith;linarith;linarith;linarith])])])]
theorem bpSj10k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(ucQ76 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))+4827139:=by
 have hL:=bpLj10k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj11 s dv info lev)
 linarith only[hL]
theorem bpLj10k2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ) (hh:bpHj12 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ) :
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0-728414*xA+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,f28,⟨f35,f35_1⟩,⟨f36,f36_1⟩,f37,f38,⟨f39,f39_1⟩,⟨_,f42_1⟩,f48,f49,⟨f111,_⟩,f104,⟨g1,g1_1⟩,⟨g2,g2_1⟩,⟨_,g5_1⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0+728414*xA-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-1:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x4 0<;>linarith);linarith]);(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT t 2<;>[(cases bpT x3 1<;>linarith);(cases bpT x1 2<;>[(cases bpT x4 1<;>[linarith;(cases bpT ρ (-1)<;>[linarith;(cases bpT x0 1<;>linarith)])]);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>linarith)])])])])])])]);(rcases f28 with f28|f28|f28<;>[(rcases f21 with f21|f21|f21|f21<;>[linarith;(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT t 5<;>[(cases bpT x4 2<;>linarith);linarith])]);(cases bpT ρ 1<;>[(cases bpT x5 1<;>[linarith;(cases bpT a 2<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT ρ 0<;>linarith)])])])]);(rcases f104 with f104|f104|f104<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x3 (-1)<;>[linarith;(cases bpT t 1<;>linarith)]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>linarith);(cases bpT x2 2<;>[(cases bpT x3 0<;>linarith);linarith])])]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 3<;>linarith)]);linarith])]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT ρ 0<;>linarith)])])]);(rcases f104 with f104|f104|f104<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x3 (-1)<;>[linarith;(cases bpT t 1<;>linarith)]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 2<;>linarith)])]);linarith;linarith])]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x1 1<;>linarith)]);linarith]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x1 1<;>linarith)]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[linarith;(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x5 0<;>linarith)])])]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT ρ 0<;>linarith)])])]);(rcases f104 with f104|f104|f104<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>linarith);(cases bpT x2 2<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT t 1<;>linarith);(cases bpT x3 0<;>linarith)]);linarith])]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 3<;>linarith)]);linarith])])]);linarith;linarith]);linarith;(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x1 2<;>linarith)]);(cases bpT x4 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>linarith);(cases bpT x5 0<;>[(cases bpT x3 (-1)<;>[(rcases f104 with f104|f104|f104<;>linarith);linarith]);(cases bpT x3 0<;>linarith)])]);linarith]);(cases bpT ρ 1<;>[(cases bpT x5 1<;>[linarith;(cases bpT H 3<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 1<;>[(cases bpT x2 1<;>linarith);(cases bpT x4 2<;>[linarith;(cases bpT ρ 0<;>[linarith;(cases bpT x2 2<;>linarith)])])])])]);(rcases f104 with f104|f104|f104<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[linarith;(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 2<;>linarith)])]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 3<;>[linarith;(cases bpT φ 7<;>linarith)])]);linarith])])]);(cases bpT x4 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>linarith);(cases bpT x5 0<;>[(cases bpT x3 (-1)<;>linarith);(cases bpT x3 0<;>linarith)])]);linarith]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT ρ 0<;>linarith)])])]);(rcases f104 with f104|f104|f104<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);linarith;linarith])])]);(cases bpT x4 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bpT φ 8<;>[(cases bpT x6 1<;>[linarith;(cases bpT ρ 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x1 1<;>linarith)]);linarith])]);(cases bpT ρ 1<;>[(cases bpT x1 1<;>linarith);linarith])])]);(cases bpT x4 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x5 0<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>linarith);linarith]);linarith]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x1 1<;>linarith)]);linarith])]);(cases bpT x4 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>linarith);(cases bpT x5 0<;>[(cases bpT x3 (-1)<;>[(rcases f104 with f104|f104|f104<;>linarith);linarith]);(cases bpT x3 0<;>linarith)])]);linarith]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT ρ 0<;>linarith)])])]);(rcases f104 with f104|f104|f104<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 2<;>linarith)]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 3<;>linarith)]);linarith])])])])])]
theorem bpSj10k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(ucQ76 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))-728414*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=bpLj10k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj12 s dv info lev)
 linarith only[hL]
theorem bpLj10k3 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:bpHj13 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ-393693:=by
 obtain ⟨_,f9,f10,f13,f14,f15,f16,⟨f19,_⟩,_,f27,_,_,⟨g1,_⟩,⟨_,g5_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ+393692:=by clear * - bad0;omega
 linarith
theorem bpSj10k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(ucQ76 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))-393693:=by
 have hL:=bpLj10k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj13 s dv info lev)
 linarith only[hL]
theorem bpLj10k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bpHj14 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f22,_,_,_,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,⟨f37,f37_1⟩,f47,⟨f111,f111_1⟩,_,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,g4_1⟩,⟨g5,_⟩,_,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-1:=by clear * - bad0;omega
 rcases f22 with f22|f22<;>[(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>[(cases bpT x5 0<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT x4 2<;>[linarith;(cases bpT x3 (-1)<;>[linarith;(cases bpT x6 4<;>[(cases bpT a 5<;>[linarith;(cases bpT ρ (-1)<;>[(cases bpT a 6<;>linarith);linarith])]);linarith])])]);linarith])])])]);(cases bpT t 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT x3 1<;>[(cases bpT x4 (-1)<;>[(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>linarith)]);(cases bpT ρ 1<;>linarith)]);(cases bpT x2 3<;>[linarith;(cases bpT ρ 3<;>[linarith;(cases bpT x3 2<;>[(cases bpT xC 6<;>linarith);linarith])])])])]);(cases bpT x1 1<;>[(cases bpT ρ 1<;>[(cases bpT x2 1<;>[(cases bpT ρ 0<;>linarith);linarith]);(cases bpT x3 1<;>[(cases bpT x4 (-2)<;>[linarith;(cases bpT x2 2<;>linarith)]);(cases bpT x4 (-4)<;>[(cases bpT xC 5<;>[linarith;(cases bpT x2 4<;>[linarith;(cases bpT x7 2<;>[linarith;(cases bpT ρ 4<;>linarith)])])]);(cases bpT xC 4<;>linarith)])])]);(cases bpT t 2<;>[(cases bpT ρ 1<;>[(cases bpT x4 0<;>[linarith;(cases bpT x2 1<;>linarith)]);(cases bpT x3 1<;>[(cases bpT x7 1<;>linarith);(cases bpT x2 4<;>linarith)])]);(cases bpT x1 2<;>[(cases bpT x5 1<;>[linarith;(cases bpT x4 0<;>[(cases bpT x6 0<;>[(cases bpT x4 (-1)<;>[(cases bpT x6 (-1)<;>[(cases bpT x4 (-2)<;>[(cases bpT x6 (-2)<;>[(cases bpT x4 (-3)<;>[(cases bpT x6 (-3)<;>[(cases bpT x4 (-4)<;>[(cases bpT x6 (-4)<;>[linarith;(cases bpT xC 6<;>linarith)]);linarith]);(cases bpT ρ 2<;>linarith)]);linarith]);(cases bpT x2 3<;>linarith)]);linarith]);(cases bpT x7 1<;>linarith)]);linarith]);(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>[linarith;(cases bpT x2 2<;>linarith)])])]);(cases bpT x6 1<;>[linarith;(cases bpT ρ 0<;>linarith)])])]);(cases bpT t 3<;>[(cases bpT x5 1<;>[linarith;(cases bpT ρ 0<;>[linarith;(cases bpT x4 (-1)<;>[(cases bpT x7 1<;>linarith);linarith])])]);(cases bpT x1 3<;>[(cases bpT x3 0<;>[(cases bpT x6 2<;>[linarith;(cases bpT x4 1<;>[linarith;(cases bpT ρ (-1)<;>linarith)])]);(cases bpT x7 1<;>[linarith;(cases bpT ρ 1<;>linarith)])]);(cases bpT t 4<;>[(cases bpT x3 0<;>[(cases bpT x4 1<;>[(cases bpT x6 2<;>[(cases bpT xC 1<;>linarith);linarith]);linarith]);linarith]);(cases bpT x1 4<;>[(cases bpT x5 2<;>[linarith;(cases bpT ρ (-1)<;>[linarith;(cases bpT x3 0<;>[(cases bpT x7 1<;>linarith);linarith])])]);(cases bpT t 5<;>[linarith;(cases bpT x1 5<;>[(cases bpT ρ (-2)<;>linarith);(cases bpT t 6<;>linarith)])])])])])])])])])])]);(cases bpT ρ 1<;>[(cases bpT x1 1<;>[(cases bpT x2 1<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x5 0<;>linarith)]);linarith]);(cases bpT ρ 0<;>[linarith;(cases bpT x2 2<;>[(cases bpT x5 1<;>[linarith;(cases bpT x6 0<;>[linarith;(rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f20 with f20|f20<;>linarith);(rcases f20 with f20|f20<;>linarith);linarith;linarith;linarith;(rcases f20 with f20|f20<;>[linarith;(cases bpT x4 0<;>linarith)])])])]);linarith])])]);(cases bpT x3 1<;>[(cases bpT x4 (-2)<;>[(cases bpT x1 1<;>[linarith;(cases bpT x4 (-3)<;>[linarith;(rcases f20 with f20|f20<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x2 2<;>[(cases bpT x4 (-1)<;>linarith);linarith])])]);(cases bpT x4 (-4)<;>[(cases bpT xC 5<;>[linarith;(cases bpT x2 4<;>[linarith;(cases bpT x7 2<;>[linarith;(cases bpT ρ 4<;>[linarith;(cases bpT x2 6<;>linarith)])])])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT xC 4<;>[(cases bpT x2 3<;>linarith);(cases bpT t 1<;>[(cases bpT x2 3<;>linarith);(cases bpT x1 1<;>linarith)])])])])])])]
theorem bpSj10k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(ucQ76 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))+0:=by
 have hL:=bpLj10k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj14 s dv info lev)
 linarith only[hL]
theorem bpCj10 {j:ℕ} (lev:j=1) :
 uAC676 ⟨372223,1022216,0,133334,-1222216,1566656,200003⟩ bpRj10 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=bpSj10k0 s div info lev
  norm_num [bpRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSj10k1 s div info lev
  norm_num [bpRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSj10k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [bpRj10,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bpSj10k3 s div info lev
  norm_num [bpRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSj10k4 s div info lev
  norm_num [bpRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEj10 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:bpRj10.total
  ((⟨372223,1022216,0,133334,-1222216,1566656,200003⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRj10
   4200003 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRj10,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def bpRdeep1 : Rate:=⟨6939399,4130273,393693,1906817,107903,728414,22467⟩
theorem bpLdeep1k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633231*xC-158311*y+5162840*ρ-3999980*τ+6939399:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,_,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,_,_,f23,⟨f27,f27_1⟩,⟨f29,f29_1⟩,f36,f37,f97,_,f112,⟨f113,f113_1⟩,⟨f114,f114_1⟩,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,g1_1⟩,_,_,⟨g8,_⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633231*xC+158311*y-5162840*ρ+3999980*τ-6939400:=by clear * - bad0;omega
 rcases f23 with f23|f23|f23<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 0<;>[linarith;(cases bpT x6 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(cases bpT x6 1<;>linarith)])]);(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 0<;>[linarith;(cases bpT x6 1<;>linarith)]);(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT x6 1<;>linarith)])])]);(rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 1<;>linarith);linarith;(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 1<;>linarith)])])]);linarith;(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 1<;>linarith)])])]);linarith;linarith;linarith;linarith;linarith]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 1<;>linarith);linarith;(cases bpT x3 0<;>[linarith;(cases bpT x5 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 1<;>linarith)])])]);linarith;(cases bpT x3 0<;>[linarith;(cases bpT x5 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 1<;>linarith)])])]);linarith;linarith;linarith;linarith;linarith])]);(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x1 1<;>linarith);linarith;(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 1<;>linarith)])])]);linarith;(cases bpT x4 0<;>[linarith;(cases bpT x5 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 1<;>linarith)])])]);linarith;linarith;linarith;linarith;linarith]);(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x3 (-1)<;>[(cases bpT ρ 1<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x1 3<;>linarith);linarith])]);(cases bpT x4 0<;>linarith)])]);(cases bpT x6 1<;>[linarith;(cases bpT x8 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>linarith)])])])])])]
theorem bpSdeep1k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158311*(y)-1934844*(τ)+2633231*(ucQ76 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))+6939399:=by
 have hL:=bpLdeep1k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep0 s dv info lev)
 linarith only[hL]
theorem bpLdeep1k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bpHdeep1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633231*xC-158311*y+5162840*ρ-3999980*τ+4130273:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,_,⟨f19,f19_1⟩,f20,f21,f22,f26,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨_,f35_1⟩,f42,f43,f97,⟨f111,_⟩,⟨_,f114_1⟩,⟨gdv,_⟩,_,⟨g1,_⟩,⟨g2,g2_1⟩,_,⟨g4,_⟩,⟨g7,g7_1⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633231*xC+158311*y-5162840*ρ+3999980*τ-4130274:=by clear * - bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f21 with f21|f21|f21|f21<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x4 1<;>[linarith;(rcases f22 with f22|f22<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT x3 2<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x3 3<;>linarith)])])])])])])])])]);linarith]);(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;linarith;linarith;(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;linarith;linarith;(cases bpT x1 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)])])]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>linarith);(cases bpT x2 2<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x3 0<;>[linarith;(cases bpT x4 1<;>linarith)])]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x3 0<;>[linarith;(cases bpT x4 1<;>linarith)])]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])]);linarith;linarith;linarith;linarith])]);(cases bpT x1 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)])])]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>linarith);(cases bpT x2 2<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x3 0<;>[linarith;(cases bpT x4 1<;>linarith)])]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x3 0<;>[linarith;(cases bpT x4 1<;>linarith)])]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])]);linarith;linarith;linarith;linarith])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;linarith;linarith;(cases bpT x1 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)])])]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>linarith);(cases bpT x2 2<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x3 0<;>[linarith;(cases bpT x4 1<;>linarith)])]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x3 0<;>[linarith;(cases bpT x4 1<;>linarith)])]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])]);linarith;linarith;linarith;linarith])]);(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT ρ 1<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(cases bpT x6 0<;>linarith);linarith]);(cases bpT x2 3<;>[linarith;(cases bpT x3 (-4)<;>[(cases bpT x6 (-2)<;>linarith);linarith])]);linarith])])]);(cases bpT x4 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)]);linarith;linarith;(cases bpT x1 1<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])]);linarith;linarith;linarith;linarith])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>[(cases bpT a 2<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 1<;>[linarith;(rcases f22 with f22|f22<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT x3 2<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x3 3<;>linarith)])])])])])])])]);linarith])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith)])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>[(cases bpT a 2<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 1<;>linarith)])]);linarith])])]);linarith])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 1<;>linarith)])])]
theorem bpSdeep1k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158311*(y)-1934844*(τ)+2633231*(ucQ76 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))+4130273:=by
 have hL:=bpLdeep1k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep1 s dv info lev)
 linarith only[hL]
theorem bpLdeep1k2 (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) (hh:bpHdeep2 H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ) :
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0-728414*xA+2633231*xC-158311*y+5162840*ρ-3999980*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f36,f36_1⟩,_,⟨f110,f110_1⟩,⟨f111,_⟩,f112,_,⟨_,f114_1⟩,⟨gdv,_⟩,⟨g1,_⟩,⟨_,g2_1⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0+728414*xA-2633231*xC+158311*y-5162840*ρ+3999980*τ-1:=by clear * - bad0;omega
 rcases f21 with f21|f21|f21|f21<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bpT x1 1<;>[(cases bpT x2 1<;>linarith);(cases bpT t 2<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[linarith;(cases bpT x1 5<;>linarith)])])])])])])])])])]);linarith]);(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT ρ 1<;>[(cases bpT x3 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x2 2<;>linarith)])]);(rcases f17 with f17|f17|f17<;>[(cases bpT x3 2<;>linarith);(cases bpT x3 3<;>linarith);linarith])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bpT x1 1<;>[(cases bpT x2 1<;>linarith);(cases bpT t 2<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[linarith;(cases bpT x1 5<;>linarith)])])])])])])])])])]);(cases bpT x2 1<;>[linarith;(cases bpT x3 1<;>linarith)])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bpT x1 1<;>[(cases bpT x2 1<;>linarith);(cases bpT t 2<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>linarith)])])])])]);linarith])]
theorem bpSdeep1k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158311*(y)-1934844*(τ)+2633231*(ucQ76 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))-728414*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=bpLdeep1k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep2 s dv info lev)
 linarith only[hL]
theorem bpLdeep1k3 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHdeep3 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633231*xC-158311*y+5162840*ρ-3999980*τ-393693:=by
 obtain ⟨⟨f6,f6_1⟩,f9,f10,_,f13,f14,f15,f16,⟨f19,f19_1⟩,⟨f22,f22_1⟩,⟨f25,f25_1⟩,_,_,_,⟨g1,_⟩,⟨_,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633231*xC+158311*y-5162840*ρ+3999980*τ+393692:=by clear * - bad0;omega
 cases bpT x2 1<;>linarith
theorem bpSdeep1k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158311*(y)-1934844*(τ)+2633231*(ucQ76 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))-393693:=by
 have hL:=bpLdeep1k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep3 s dv info lev)
 linarith only[hL]
theorem bpLdeep1k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=1934864*H+2065136*a+107903*i+22467*m-1906817*x0+2633231*xC-158311*y+5162840*ρ-3999980*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,f24,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f37,f37_1⟩,f44,f45,f97,⟨f111,_⟩,_,⟨_,f114_1⟩,_,⟨gC,_⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,_,⟨g8,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1934864*H-2065136*a-107903*i-22467*m+1906817*x0-2633231*xC+158311*y-5162840*ρ+3999980*τ-1:=by clear * - bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[(cases bpT t 1<;>linarith);linarith;(cases bpT t 1<;>[(cases bpT x6 0<;>linarith);(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(rcases f20 with f20|f20<;>[linarith;(cases bpT x5 1<;>linarith)]);linarith;linarith])]);linarith;linarith;linarith;(rcases f20 with f20|f20<;>[(cases bpT t 1<;>linarith);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[(cases bpT t 1<;>linarith);linarith;(cases bpT t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x5 1<;>linarith);linarith;linarith])]);linarith;linarith;linarith;(cases bpT x7 0<;>[linarith;(cases bpT a 3<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x4 0<;>[linarith;(cases bpT x5 1<;>linarith)]);linarith;linarith])]);(cases bpT x4 0<;>linarith)]);(cases bpT t 2<;>[linarith;(cases bpT x4 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT x2 2<;>linarith)]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;linarith;linarith;(cases bpT x6 1<;>[linarith;(cases bpT τ 2<;>linarith)]);(cases bpT t 3<;>linarith);linarith;linarith;linarith;linarith])])])])]);(cases bpT x6 0<;>[linarith;(cases bpT a 3<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x4 0<;>[linarith;(cases bpT x5 1<;>linarith)]);linarith;linarith])]);(cases bpT x4 0<;>linarith)]);(cases bpT t 2<;>[linarith;(cases bpT x4 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT x2 2<;>linarith)]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;linarith;linarith;(cases bpT x6 1<;>[linarith;(cases bpT x7 1<;>linarith)]);(cases bpT t 3<;>linarith);linarith;linarith;linarith;linarith])])])])])])]);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[(cases bpT t 1<;>linarith);linarith;(cases bpT t 1<;>[(cases bpT τ 1<;>linarith);(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(rcases f20 with f20|f20<;>[linarith;(cases bpT x5 1<;>linarith)]);linarith;linarith])]);linarith;linarith;linarith;(rcases f20 with f20|f20<;>[(cases bpT t 1<;>linarith);(cases bpT x7 0<;>[linarith;(cases bpT a 3<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x4 0<;>[linarith;(cases bpT x5 1<;>linarith)]);linarith;linarith])]);(cases bpT x4 0<;>linarith)]);(cases bpT t 2<;>[linarith;(cases bpT x4 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT x2 2<;>linarith)]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;linarith;linarith;(cases bpT x7 1<;>[(cases bpT τ 2<;>linarith);linarith]);(cases bpT t 3<;>linarith);linarith;linarith;linarith;linarith])])])])])]);(cases bpT t 1<;>[(cases bpT x3 1<;>[(cases bpT x4 (-1)<;>[(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>linarith)]);(cases bpT x7 0<;>linarith)]);(cases bpT x2 3<;>[(rcases f17 with f17|f17|f17<;>linarith);(cases bpT x7 (-2)<;>[(rcases f18 with f18|f18|f18<;>linarith);linarith])])]);(rcases f20 with f20|f20<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;linarith;linarith;(cases bpT x7 1<;>linarith);(cases bpT t 3<;>linarith);linarith;linarith;linarith;linarith])])])]);(cases bpT x5 1<;>linarith);linarith])])])])]);(rcases f20 with f20|f20<;>[(cases bpT x5 1<;>[linarith;(cases bpT x7 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT x4 2<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT x7 2<;>[linarith;(cases bpT ρ (-2)<;>[(cases bpT x3 (-1)<;>[(cases bpT x1 4<;>[linarith;(cases bpT x5 3<;>linarith)]);linarith]);linarith])])])]);linarith])])]);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>linarith)])])])])])])]);(rcases f20 with f20|f20<;>[(cases bpT x5 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT x4 2<;>linarith);linarith])]);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>linarith)])])]
theorem bpSdeep1k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=258142*((8*a+20*ρ-8*τ))+1934864*(H)-158311*(y)-1934844*(τ)+2633231*(ucQ76 2 τ)+107903*(i)+22467*(m)-1906817*((a%2))+0:=by
 have hL:=bpLdeep1k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep4 s dv info lev)
 linarith only[hL]
theorem bpCdeep1 {j:ℕ} (lev:2<=j) :
 uAC676 ⟨258142,1934864,0,-158311,-1934844,2633231,0⟩ bpRdeep1 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=bpSdeep1k0 s div info lev
  norm_num [bpRdeep1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSdeep1k1 s div info lev
  norm_num [bpRdeep1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSdeep1k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [bpRdeep1,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bpSdeep1k3 s div info lev
  norm_num [bpRdeep1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bpSdeep1k4 s div info lev
  norm_num [bpRdeep1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEdeep1 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:bpRdeep1.total
  ((⟨258142,1934864,0,-158311,-1934844,2633231,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRdeep1
   3999980 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRdeep1,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
