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
 Finset.univ.filter fun i=>D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
theorem gapMarkedCap76 {u₀ u₁:I→Fld} {q:ℕ} {f:Model u₀ u₁ q}
  {z:Fld} {P:Fld[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap:∀ i,f.k i≤3) (many:ueX.A6430≤Az.card):
  G_val f.WF f.k Az+2*((uhD f).card:ℤ)-2*((Az∩uhD f).card:ℤ)≤(f.WF:ℤ)-5242874+4*count f.k 0+2*count f.k 1-
    2*count f.k 3-235680+2*exceptionalCount f:=by
 let oneSites:=Finset.univ.filter (fun i:I=> f.k i=1)
 have miss:(uhD f \ Az)⊆nativeExceptionalSites d.D ∪ (oneSites \ Az):=by
  intro i hi
  obtain ⟨hm,ho⟩:=Finset.mem_sdiff.mp hi
  rcases Finset.mem_union.mp (u2y hm) with h|h
  ·have row:=ukj.mp h
   exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
     d.orders.symm ▸ row.1,(d.slopeFibre i).mpr row.2.1⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
     ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp h).1⟩,ho⟩)
 have cnt:((uhD f \ Az).card:ℤ)≤exceptionalCount f+(oneSites \ Az).card:=by
  have a: (uhD f \ Az).card≤(nativeExceptionalSites d.D).card+(oneSites \ Az).card:=
    (Finset.card_le_card miss).trans (Finset.card_union_le _ _)
  change (uhD f \ Az).card≤nativeExceptional d.D+(oneSites \ Az).card at a
  rw[←ucu.uss d] at a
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
 have one (k:ℕ):(Az.filter (fun i=> f.k i=k)).card≤count f.k k:=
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
 have manyZ:(1476660:ℤ)≤Az.card:=by exact_mod_cast many
 have h0:((Az.filter (fun i=>f.k i=0)).card:ℤ)≤count f.k 0:=by exact_mod_cast one 0
 have h1:((Az.filter (fun i=>f.k i=1)).card:ℤ)≤count f.k 1:=by exact_mod_cast one 1
 linarith only[manyZ,h0,cnt,firstZ,nextZ]
theorem weightedGapCredit76 {G miss cap joint width depth:ℤ}
  (hG:G≤cap) (joined:G+2*miss≤joint) (hd:0≤depth) (hw:depth≤width):
  width*G+2*depth*miss≤(width-depth)*cap+depth*joint:=by
  calc
    width*G+2*depth*miss = (width-depth)*G+depth*(G+2*miss) := by ring
    _≤(width-depth)*cap+depth*joint :=
      add_le_add (mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr hw))
        (mul_le_mul_of_nonneg_left joined hd)

theorem payOrderFour76 {u₀ u₁:I→Fld} {q:ℕ} (hq:q=1∨q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5671495)
 (height:mixed q f.F≤42*q) (cap:∀ i,f.k i≤3)
 (ev38:exceptionalCount f+3*(three f).card≤289395)
 (ones:count f.k 1≤262535)
 (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (S:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset I)
 (native:∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
 (gap:∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
 (noPay:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999) →
 (geo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁) →
 (sites:2*E≤t+tau) →
 (markCount:F≤n₁+E) →
 (fourthCount:r₄≤n₁) →
 (bound:3936928*n₃+383376*E+1003588*tau+1048566601344≤
    4000146*t+6231389*n₀+3014636*n₁+56791*F+224671*r₄) →
 (tiltBound:3936928*n₃+283376*E+1003588*tau+1048566601344≤
    4002646*t+6253889*n₀+2947136*n₁+136791*F+304671*r₄) →
 (denBound:3936928*n₃+383376*E+1013588*tau+1048566601344≤
    4000146*t+6241389*n₀+3024636*n₁+56791*F+224671*r₄) →
 (hBPfour0:6519689*n₃+38338*E+1414614*tau+1048584951424≤4000000*t+6509541*n₀+3641981*n₁+5679*F+22467*r₄) →
 (hBPfour1:6278625*n₃+38338*E+1665095*tau+1048583902848≤4000000*t+6775088*n₀+3406567*n₁+107903*F+426875*r₄) →
 (hBPfour2:7480163*n₃+728414*E+100359*tau+1048584689280≤4000000*t+5302395*n₀+1968391*n₁+107903*F+426875*r₄) →
 (hBPfour3:6071933*n₃+728414*E+1906817*tau+1048584164992≤4000000*t+7072859*n₀+3725355*n₁+107903*F+426875*r₄) →
 (hBPfour4:393693*n₃+728414*E+1274872*tau+1048583378560≤4000000*t+6717445*n₀+3439292*n₁+5679*F+22467*r₄) →
 (hiGap:30000<gapMax) →
 FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 intro t n₀ n₁ n₃ E F r₄ tau gapMax noPay geo sites markCount fourthCount bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3 hBPfour4 hiGap
 have hn0:0≤n₀:=Int.natCast_nonneg _
 have hn1:0≤n₁:=Int.natCast_nonneg _
 have hn3:0≤n₃:=Int.natCast_nonneg _
 have hE:0≤E:=Int.natCast_nonneg _
 have hf:0≤F:=Int.natCast_nonneg _
 have hr:0≤r₄:=Int.natCast_nonneg _
 have htau0:0≤tau:=Int.natCast_nonneg _
 have hr_le:r₄≤F:=Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left)
 have hfhi:F≤45000:=Int.ofNat_le.mpr (by rw[u2x];exact min_le_left _ _)
 have realGap (z:Fld) (hz:z∈S):G_val f.WF f.k (Az z)≤gapMax:=by
  obtain ⟨d⟩:=native z hz
  have many:ueX.A6430≤(Az z).card:=(by decide:ueX.A6430≤ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
  -- The simpler gap bound follows by counting the fitted order-class sites.
  have split (i:I):
     2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
       (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
   have hi:=cap i
   interval_cases f.k i <;> decide
  have forced:=uADf.upI d
  have one (k:ℕ):((Az z).filter (fun i=> f.k i=k)).card≤count f.k k:=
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
  have manyZ:(1476660:ℤ)≤(Az z).card:=by exact_mod_cast many
  have h0:(((Az z).filter (fun i=> f.k i=0)).card:ℤ)≤count f.k 0:=by exact_mod_cast one 0
  have h1:(((Az z).filter (fun i=> f.k i=1)).card:ℤ)≤count f.k 1:=by exact_mod_cast one 1
  dsimp [gapMax,t,n₀,n₁,n₃]
  linarith only[manyZ,h0,h1]
 have markedGap (z:Fld) (hz:z∈S):
   G_val f.WF f.k (Az z)+2*((uhD f).card:ℤ)-2*((Az z ∩ uhD f).card:ℤ)≤gapMax+2*E:=by
  obtain ⟨d⟩:=native z hz
  have many:ueX.A6430≤(Az z).card:=(by decide:ueX.A6430≤ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
  exact gapMarkedCap76 d cap many
 have creditAt {width depth limit eMax:ℤ} (hd:0≤depth) (hw:depth≤width)
     (hg:gapMax≤limit) (he:E≤eMax) (z:Fld) (hz:z∈S):
     width*G_val f.WF f.k (Az z)+2*depth*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤
       (width-depth)*limit+depth*(limit+2*eMax):=by
  have ag:= (realGap z hz).trans hg
  have jg:=markedGap z hz
  have joined:G_val f.WF f.k (Az z)+2*(((uhD f).card:ℤ)-(Az z∩uhD f).card)≤limit+2*eMax:=by
   linarith only[jg,hg,he]
  exact weightedGapCredit76 ag joined hd hw
 have oldBound:3936928*n₃+383376*E+1003588*tau+1048566601344≤
    4000146*t+6251389*n₀+3014636*n₁+56791*F+224671*r₄:=by linarith only[bound,hn0]
 by_cases mid:gapMax≤50000
 ·have oldNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau≤284992999999:=by
   linarith only[noPay]
  have oldGeo:2097176+E+16*n₃≤8*t+12*n₀+7*n₁:=by linarith only[geo]
  have oldInvoice:3999926*262144+10000000+1003588*tau≤4000146*t+
    6251389*n₀+3014636*n₁-3936928*n₃+56791*F+224671*r₄-383376*E:=by linarith only[oldBound]
  have pass:uADfMid76.AffinePassFor f den.natDegree false:=
    uADfMid76.paidMid76 q hq hn0 hn1 hn3 hE hf hr hr_le hfhi markCount
      oldNo (by clear * - mid;dsimp [gapMax] at mid; omega) oldGeo oldInvoice hBPfour3
  exact uADfMid76.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>(realGap z hz).trans_lt (by clear * - mid;omega))
    (uADfMid76.uzX hq f wfLo height cap den red pass)
 by_cases sel1:45000≤E
 ·have pass:uADfFourstronghigh076.AffinePassFor f den.natDegree false:=
   uADfFourstronghigh076.paidExceptional76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay geo hn0 hn1 hn3 hf hr (by clear * - sel1; omega) bound hBPfour0 hBPfour1 hBPfour2 hBPfour3 hBPfour4
  exact uADfFourstronghigh076.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native gap (uADfFourstronghigh076.uzX hq f wfLo height cap den red pass)
 by_cases sel2:82130≤gapMax
 ·have pass:uADfFourstronghigh076.AffinePassFor f den.natDegree false:=
   uADfFourstronghigh076.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay markCount (by clear * - sel2 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hE hf hr htau0 bound tiltBound hBPfour0 hBPfour1 hBPfour2 hBPfour3 hBPfour4
  exact uADfFourstronghigh076.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native gap (uADfFourstronghigh076.uzX hq f wfLo height cap den red pass)
 by_cases sel3:gapMax≤58000 ∧ tau≤75000
 ·have pass:uADfFour1076.AffinePassFor f den.natDegree false:=
   uADfFour1076.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay (by clear * - sel3 mid; dsimp only [gapMax] at *; omega) sites (by clear * - sel3 mid; dsimp only [gapMax] at *; omega) (by clear * - sel3; omega) hn0 hn1 hn3 hE hf hr oldBound tiltBound hBPfour0 hBPfour1 hBPfour2 hBPfour3 hBPfour4
  exact uADfFour1076.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>(realGap z hz).trans_lt (by clear * - sel1 sel3;omega)) (uADfFour1076.uzX hq f wfLo height cap den red pass)
 by_cases sel4:gapMax≤58000 ∧ 75000≤tau
 ·have pass:uADfFour1176.AffinePassFor f den.natDegree false:=
   uADfFour1176.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay (by clear * - sel4 mid; dsimp only [gapMax] at *; omega) markCount (by clear * - sel4 mid; dsimp only [gapMax] at *; omega) (by clear * - sel4; omega) hn0 hn1 hn3 hE oldBound tiltBound hBPfour0 hBPfour1 hBPfour2 hBPfour3 hBPfour4
  exact uADfFour1176.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>(realGap z hz).trans_lt (by clear * - sel1 sel4;omega)) (uADfFour1176.uzX hq f wfLo height cap den red pass)
 by_cases sel5:58000≤gapMax ∧ gapMax≤65000 ∧ E≤8000
 ·have pass:uADfFourstrongdenrefund076.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund076.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le noPay markCount (by clear * - sel5 mid; dsimp only [gapMax] at *; omega) (by clear * - sel5 mid; dsimp only [gapMax] at *; omega) hn0 hn1 hn3 hE hr (by clear * - sel1 sel5;omega) bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3 hBPfour4
  exact uADfFourstrongdenrefund076.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=> (creditAt (width:=2834) (depth:=133) (limit:=65000) (eMax:=8000) (by decide) (by decide) (by clear * - sel1 sel5;omega) (by clear * - sel1 sel5;omega) z hz).trans (by decide)) (uADfFourstrongdenrefund076.uzX hq f wfLo height cap den red pass)
 by_cases sel6:58000≤gapMax ∧ gapMax≤65000 ∧ 8000≤E
 ·have pass:uADfFourstrongdenrefund176.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund176.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay (by clear * - sel6 mid; dsimp only [gapMax] at *; omega) (by clear * - sel6 mid; dsimp only [gapMax] at *; omega) hn0 hn1 hn3 hr (by clear * - sel6; omega) (by clear * - sel1 sel6;omega) bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3 hBPfour4
  exact uADfFourstrongdenrefund176.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=> (creditAt (width:=2718) (depth:=79) (limit:=65000) (eMax:=45000) (by decide) (by decide) (by clear * - sel1 sel6;omega) (by clear * - sel1 sel6;omega) z hz).trans (by decide)) (uADfFourstrongdenrefund176.uzX hq f wfLo height cap den red pass)
 by_cases sel7:65000≤gapMax ∧ gapMax≤73000 ∧ E≤8000
 ·have pass:uADfFourstrongdenrefund376.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund376.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le noPay markCount (by clear * - sel7 mid; dsimp only [gapMax] at *; omega) (by clear * - sel7 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hE hf hr (by clear * - sel1 sel7;omega) bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3 hBPfour4
  exact uADfFourstrongdenrefund376.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=> (creditAt (width:=2740) (depth:=133) (limit:=73000) (eMax:=8000) (by decide) (by decide) (by clear * - sel1 sel7;omega) (by clear * - sel1 sel7;omega) z hz).trans (by decide)) (uADfFourstrongdenrefund376.uzX hq f wfLo height cap den red pass)
 by_cases sel8:65000≤gapMax ∧ gapMax≤73000 ∧ 8000≤E
 ·have pass:uADfFourstrongdenrefund476.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund476.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay markCount (by clear * - sel8 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hf hr (by clear * - sel8; omega) bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3 hBPfour4
  exact uADfFourstrongdenrefund476.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=> (creditAt (width:=2690) (depth:=111) (limit:=73000) (eMax:=45000) (by decide) (by decide) (by clear * - sel1 sel8;omega) (by clear * - sel1 sel8;omega) z hz).trans (by decide)) (uADfFourstrongdenrefund476.uzX hq f wfLo height cap den red pass)
 by_cases sel9:73000≤gapMax ∧ gapMax≤82130 ∧ E≤8000
 ·have pass:uADfFourstrongdenrefund676.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund676.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le noPay markCount (by clear * - sel9 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hE hf hr (by clear * - sel1 sel9;omega) bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3 hBPfour4
  exact uADfFourstrongdenrefund676.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=> (creditAt (width:=2636) (depth:=116) (limit:=82130) (eMax:=8000) (by decide) (by decide) (by clear * - sel1 sel9;omega) (by clear * - sel1 sel9;omega) z hz).trans (by decide)) (uADfFourstrongdenrefund676.uzX hq f wfLo height cap den red pass)
 by_cases sel10:73000≤gapMax ∧ gapMax≤82130 ∧ 8000≤E
 ·have pass:uADfFourstrongdenrefund776.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund776.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay markCount (by clear * - sel10 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hf hr (by clear * - sel10; omega) bound tiltBound denBound hBPfour0 hBPfour1 hBPfour2 hBPfour3 hBPfour4
  exact uADfFourstrongdenrefund776.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=> (creditAt (width:=2740) (depth:=107) (limit:=82130) (eMax:=45000) (by decide) (by decide) (by clear * - sel1 sel10;omega) (by clear * - sel1 sel10;omega) z hz).trans (by decide)) (uADfFourstrongdenrefund776.uzX hq f wfLo height cap den red pass)
 exfalso
 clear * - mid sel1 sel2 sel3 sel4 sel5 sel6 sel7 sel8 sel9 sel10
 omega

end ProximityPrize.SubmissionBinaryLower.ufn

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxRecDepth 7000
-- AG_BIN2_BP3_LIGHT77_V2
namespace _LTb
abbrev R:=Int×List (Nat×Int)
inductive F where | le (r:R) | and (a b:F) | or (a b:F)
abbrev L:=F.le
abbrev A:=F.and
abbrev O:=F.or
def eL (e:Nat→Int):List (Nat×Int)→Int | []=>0 | (v,c)::xs=>c*e v+eL e xs
def eR (e:Nat→Int) (r:R):Prop:=r.1+eL e r.2≤0
def eF (e:Nat→Int):F→Prop | .le r=>eR e r | .and a b=>eF e a∧eF e b | .or a b=>eF e a∨eF e b
def B40:Nat:=1099511627776
def H40:Nat:=549755813888
def M40:Nat:=1099511627775
structure N3 where
 p:Nat
 n:Nat
 r:Nat
structure NC where
 neg:Bool
 mag:Nat
 rad:Nat
inductive EF where | le (v:NC) | an (a b:EF) | or (a b:EF)
def eTm (c:Int) (v:Nat):N3:=match c with
 | .ofNat m=>⟨Nat.mul m (Nat.shiftLeft 1 (Nat.mul 40 (Nat.add v 1))),0,m⟩
 | .negSucc m=>let m':=Nat.succ m;⟨0,Nat.mul m' (Nat.shiftLeft 1 (Nat.mul 40 (Nat.add v 1))),m'⟩
def eTs:List (Nat×Int)→N3
 | []=>⟨0,0,0⟩
 | (v,c)::xs=>let a:=eTm c v;let b:=eTs xs;⟨Nat.add a.p b.p,Nat.add a.n b.n,Nat.add a.r b.r⟩
def nN3 (p n r:Nat):NC:=@Bool.casesOn (fun _=>NC) (Nat.ble n p) ⟨true,Nat.sub n p,r⟩ ⟨false,Nat.sub p n,r⟩
def eRn (r:R):NC:=let b:=eTs r.2;match r.1 with
 | .ofNat m=>nN3 (Nat.add m b.p) b.n (Nat.add m b.r)
 | .negSucc m=>let m':=Nat.succ m;nN3 b.p (Nat.add m' b.n) (Nat.add m' b.r)
def eFn:F→EF | .le r=>.le (eRn r) | .and a b=>.an (eFn a) (eFn b) | .or a b=>.or (eFn a) (eFn b)
def ov40 (p n r:Nat):Bool:=Nat.ble (Nat.add n 1) p&&Nat.ble (Nat.add r p) (Nat.add n M40)
def ex40 (neg:Bool) (u v:Nat):Nat:=
 let sh:=Nat.mul 40 (Nat.add v 1)
 let br:=Nat.land (Nat.shiftRight u (Nat.sub sh 1)) 1
 let d:=Nat.add (Nat.land (Nat.shiftRight u sh) M40) br
 @Bool.casesOn (fun _=>Nat) (Nat.beq d B40)
  (@Bool.casesOn (fun _=>Nat) (Nat.blt d H40)
   (Nat.add (Nat.shiftLeft (Nat.sub B40 d) 1) (@Bool.casesOn (fun _=>Nat) neg 1 0))
   (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _=>Nat) neg 0 1))) 0
def pl40 (p neg v:Nat) (rn:Bool) (rm:Nat):Nat:=
 let an:=Nat.blt p neg
 let au:=@Bool.casesOn (fun _=>Nat) an (Nat.sub p neg) (Nat.sub neg p)
 let ta:=ex40 an au v
 let tr:=ex40 rn rm v
 let rm2:=Nat.shiftRight tr 1
 @Bool.casesOn (fun _=>Nat) (Nat.beq rm2 0)
  (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land ta 1) (Nat.land tr 1))
   (Nat.div (Nat.shiftRight ta 1) rm2) 0) 0
def gAt {α:Type}:List α→Nat→Option α | [],_=>none | x::_,0=>some x | _::xs,n+1=>gAt xs n
def tAt {α:Type}:List α→Nat→Option (α×List α)
 | [],_=>none | x::xs,0=>some (x,xs)
 | x::xs,n+1=>match tAt xs n with | some (y,ys)=>some (y,x::ys) | none=>none
def adE:EF→List NC→List EF→List NC×List EF
 | .le c,rs,fs=>(c::rs,fs) | .an a b,rs,fs=>let p:=adE a rs fs;adE b p.1 p.2 | f@(.or _ _),rs,fs=>(rs,f::fs)
def adEL:List F→List NC→List EF→List NC×List EF | [],rs,fs=>(rs,fs) | f::xs,rs,fs=>let p:=adE (eFn f) rs fs;adEL xs p.1 p.2
def rV:Nat→Nat→Nat×Nat | 0,b=>(0,b) | k+1,b=>let d:=Nat.land b 31;let b':=Nat.shiftRight b 5;if d<16 then (d,b') else let p:=rV k b';((d-16)+16*p.1,p.2)
def rW (b:Nat):Nat×Nat:=if Nat.beq (Nat.land b 1) 0 then (1,Nat.shiftRight b 1) else let p:=rV 8 (Nat.shiftRight b 1);(Nat.add p.1 2,p.2)
def rZ (b:Nat):Int×Nat:=let p:=rV 8 b;(if Nat.beq (Nat.land p.1 1) 0 then Int.ofNat (Nat.shiftRight p.1 1) else Int.negSucc (Nat.shiftRight p.1 1),p.2)
def rS (rs:List NC):Nat→Nat→Nat→Nat→Nat→Option (Nat×Nat×Nat×Nat)
 | 0,p,n,r,b=>some (p,n,r,b)
 | k+1,p,n,r,b=>match gAt rs (Nat.land b 127) with
  | none=>none
  | some c=>let pw:=rW (Nat.shiftRight b 7);let w:=pw.1
   @Bool.casesOn (fun _=>Option (Nat×Nat×Nat×Nat)) c.neg
    (rS rs k (Nat.add p (Nat.mul w c.mag)) n (Nat.add r (Nat.mul w c.rad)) pw.2)
    (rS rs k p (Nat.add n (Nat.mul w c.mag)) (Nat.add r (Nat.mul w c.rad)) pw.2)
def rP (rs:List NC):Nat→Nat→Nat→Nat→Nat→Option (Nat×Nat×Nat×Nat)
 | 0,p,n,r,b=>some (p,n,r,b)
 | k+1,p,n,r,b=>match gAt rs (Nat.land b 127) with
  | none=>none
  | some c=>let v:=Nat.land (Nat.shiftRight b 7) 31;let q:=pl40 p n v c.neg c.mag;let b':=Nat.shiftRight b 12
   @Bool.casesOn (fun _=>Option (Nat×Nat×Nat×Nat)) c.neg
    (rP rs k (Nat.add p (Nat.mul q c.mag)) n (Nat.add r (Nat.mul q c.rad)) b')
    (rP rs k p (Nat.add n (Nat.mul q c.mag)) (Nat.add r (Nat.mul q c.rad)) b')
def cL (rs:List NC) (b:Nat):Option Nat:=
 let nS:=Nat.add (Nat.land b 15) 1;let nP:=Nat.land (Nat.shiftRight b 4) 31
 match rS rs nS 0 0 0 (Nat.shiftRight b 9) with
 | none=>none
 | some (p1,n1,r1,b1)=>match rP rs nP p1 n1 r1 b1 with
  | none=>none | some (p2,n2,r2,b2)=>if ov40 p2 n2 r2 then some b2 else none
def rT (rs:List NC) (fs:List EF):Nat→Nat→Option Nat
 | 0,_=>none
 | f+1,b=>let b1:=Nat.shiftRight b 2;match Nat.land b 3 with
  | 0=>cL rs b1
  | 1=>match tAt fs (Nat.land b1 63) with
   | some (.or x y,fs')=>let pA:=adE x rs fs';match rT pA.1 pA.2 f (Nat.shiftRight b1 6) with | some b3=>let pB:=adE y rs fs';rT pB.1 pB.2 f b3 | none=>none
   | _=>none
  | 2=>let v:=Nat.land b1 31;let pK:=rZ (Nat.shiftRight b1 5);let k:=pK.1
   match rT (eRn (1-k,[(v,1)])::rs) fs f pK.2 with | some b4=>rT (eRn (k,[(v,-1)])::rs) fs f b4 | none=>none
  | _=>none
inductive CT where | o (i:Nat) (l r:CT) | k (v:Nat) (z:Int) (l r:CT) | s (b:Nat)
def rC:CT→List NC→List EF→Bool
 | .s b,rs,fs=>(rT rs fs 40 b).isSome
 | .o i l r,rs,fs=>match tAt fs i with
  | some (.or x y,fs')=>let pA:=adE x rs fs';let pB:=adE y rs fs';rC l pA.1 pA.2&&rC r pB.1 pB.2
  | _=>false
 | .k v z l r,rs,fs=>rC l (eRn (1-z,[(v,1)])::rs) fs&&rC r (eRn (z,[(v,-1)])::rs) fs
def AllF (e:Nat→Int):List F→Prop | []=>True | f::xs=>eF e f∧AllF e xs
theorem cF1 {e:Nat→Int} {f:F} {xs:List F} (h1:eF e f) (h2:AllF e xs):AllF e (f::xs):=⟨h1,h2⟩
def okC (xs:List F) (t:CT):Bool:=let p:=adEL xs [] [];rC t p.1 p.2
section S
private theorem nae (a b:Nat):Nat.add a b=a+b:=rfl
private theorem nme (a b:Nat):Nat.mul a b=a*b:=rfl
private def addL:List Int→List Int→List Int | [],ys=>ys | x::xs,[]=>x::xs | x::xs,y::ys=>(x+y)::addL xs ys
private def scL (c:Int):List Int→List Int | []=>[] | x::xs=>c*x::scL c xs
private def uL:Nat→List Int | 0=>[1] | n+1=>0::uL n
private def dV (e:Nat→Int) (i:Nat):List Int→Int | []=>0 | c::cs=>c*e i+dV e (i+1) cs
private def dI (e:Nat→Int):List Int→Int | []=>0 | c::cs=>c+dV e 0 cs
private def evB (B:Int):List Int→Int | []=>0 | c::cs=>c+B*evB B cs
private def sA:List Int→Nat | []=>0 | c::cs=>c.natAbs+sA cs
private theorem dV_add (e:Nat→Int):∀ i f g,dV e i (addL f g)=dV e i f+dV e i g
 | _,[],_=>by simp[addL,dV] | _,_::_,[]=>by simp[addL,dV] | i,x::f,y::g=>by simp only[addL,dV,dV_add e (i+1) f g];ring
private theorem dI_add (e:Nat→Int):∀ f g,dI e (addL f g)=dI e f+dI e g
 | [],_=>by simp[addL,dI] | _::_,[]=>by simp[addL,dI] | x::f,y::g=>by simp only[addL,dI,dV_add];ring
private theorem dV_sc (e:Nat→Int) (c:Int):∀ i f,dV e i (scL c f)=c*dV e i f
 | _,[]=>by simp[scL,dV] | i,x::f=>by simp only[scL,dV,dV_sc e c (i+1) f];ring
private theorem dI_sc (e:Nat→Int) (c:Int):∀ f,dI e (scL c f)=c*dI e f
 | []=>by simp[scL,dI] | x::f=>by simp only[scL,dI,dV_sc];ring
private theorem evB_add (B:Int):∀ f g,evB B (addL f g)=evB B f+evB B g
 | [],_=>by simp[addL,evB] | _::_,[]=>by simp[addL,evB] | x::f,y::g=>by simp only[evB,addL,evB_add B f g];ring
private theorem evB_sc (B c:Int):∀ f,evB B (scL c f)=c*evB B f
 | []=>by simp[scL,evB] | x::f=>by simp only[scL,evB,evB_sc B c f];ring
private theorem sA_add:∀ f g,sA (addL f g)≤sA f+sA g
 | [],_=>by simp[addL,sA] | _::_,[]=>by simp[addL,sA] | x::f,y::g=>by have:=sA_add f g;have:=Int.natAbs_add_le x y;simp only[addL,sA];omega
private theorem sA_sc (c:Int):∀ f,sA (scL c f)≤c.natAbs*sA f
 | []=>by simp[scL,sA] | x::f=>by have:=sA_sc c f;simp only[scL,sA,Int.natAbs_mul,Nat.mul_add];omega
private theorem dV_u (e:Nat→Int):∀ i j,dV e i (uL j)=e (i+j)
 | i,0=>by simp[uL,dV] | i,j+1=>by simp only[uL,dV,zero_mul,zero_add,dV_u e (i+1) j];congr 1;omega
private theorem evB_u (B:Int):∀ j,evB B (uL j)=B^j
 | 0=>by simp[uL,evB] | j+1=>by simp only[uL,evB,zero_add,evB_u B j,pow_succ']
private theorem sA_u:∀ j,sA (uL j)=1 | 0=>by decide | j+1=>by simp[uL,sA,sA_u j]
private theorem evB0 (B:Int) (hB:0<B):∀ cs:List Int,(sA cs:Int)<B→evB B cs=0→∀ e i,dV e i cs=0
 | [],_,_,_,_=>rfl
 | c::cs,hr,he,e,i=>by
  simp only[sA,Nat.cast_add] at hr;simp only[evB] at he
  have ht:evB B cs=0:=by
   by_contra hn;have h1:1≤|evB B cs|:=Int.one_le_abs hn;have hc:|c|=(c.natAbs:Int):=Int.abs_eq_natAbs c
   have hm:B≤|B*evB B cs|:=by rw[abs_mul,abs_of_pos hB];exact le_mul_of_one_le_right (le_of_lt hB) h1
   have hb:B*evB B cs=-c:=by omega
   rw[hb,abs_neg,hc] at hm;omega
  have hc0:c=0:=by rw[ht,mul_zero,add_zero] at he;exact he
  simp only[dV,hc0,zero_mul,zero_add,evB0 B hB cs (by omega) ht e (i+1)]
private def lL:List (Nat×Int)→List Int | []=>[] | (v,c)::xs=>addL (0::scL c (uL v)) (lL xs)
private theorem dI_lL (e:Nat→Int):∀ xs,dI e (lL xs)=eL e xs
 | []=>rfl | (v,c)::xs=>by simp only[lL,dI_add,dI_lL e xs,eL];simp only[dI,dV_sc,dV_u,zero_add]
private theorem eTs_ok:∀ xs,evB (B40:Int) (lL xs)=((eTs xs).p:Int)-(eTs xs).n∧sA (lL xs)≤(eTs xs).r
 | []=>⟨by simp[lL,evB,eTs],by simp[lL,sA,eTs]⟩
 | (v,c)::xs=>by
  obtain ⟨h1,h2⟩:=eTs_ok xs
  have hsh:(Nat.shiftLeft 1 (40*Nat.add v 1):Int)=(B40:Int)^(v+1):=by
   change ((1<<<(40*(v+1)):Nat):Int)=((1099511627776:Nat):Int)^(v+1)
   rw[Nat.shiftLeft_eq,one_mul];push_cast;have:((1099511627776:Int))=2^40:=by norm_num
   rw[this,←pow_mul]
  have htm:evB (B40:Int) (0::scL c (uL v))=((eTm c v).p:Int)-(eTm c v).n∧sA (0::scL c (uL v))≤(eTm c v).r:=by
   simp only[evB,zero_add,evB_sc,evB_u,sA,Int.natAbs_zero,zero_add]
   cases c with
   | ofNat m=>
    refine ⟨?_,?_⟩
    ·simp only[eTm,Int.ofNat_eq_natCast,Nat.cast_zero,sub_zero,nme,Nat.cast_mul];rw[hsh,pow_succ'];ring
    ·have:=sA_sc (Int.ofNat m) (uL v);rw[sA_u] at this;simp only[eTm,Int.ofNat_eq_natCast,Int.natAbs_natCast,mul_one] at this ⊢;exact this
   | negSucc m=>
    refine ⟨?_,?_⟩
    ·simp only[eTm,Int.negSucc_eq,Nat.succ_eq_add_one,Nat.cast_zero,zero_sub,nme,Nat.cast_mul];rw[hsh,pow_succ'];push_cast;ring
    ·have:=sA_sc (Int.negSucc m) (uL v);rw[sA_u] at this;simp only[eTm,Nat.succ_eq_add_one,mul_one] at this ⊢;exact this
  refine ⟨?_,?_⟩
  ·simp only[lL,evB_add,eTs,nae,Nat.cast_add,htm.1,h1];ring
  ·have:=sA_add (0::scL c (uL v)) (lL xs);simp only[lL,eTs,nae];omega
private def Gd (e:Nat→Int) (p n r:Nat):Prop:=∃ cs:List Int,dI e cs≤0∧evB (B40:Int) cs=(p:Int)-n∧sA cs≤r
private def GdC (e:Nat→Int) (c:NC):Prop:=if c.neg then Gd e 0 c.mag c.rad else Gd e c.mag 0 c.rad
private def eEF (e:Nat→Int):EF→Prop | .le c=>GdC e c | .an a b=>eEF e a∧eEF e b | .or a b=>eEF e a∨eEF e b
private theorem gd0 (e:Nat→Int):Gd e 0 0 0:=⟨[],by simp[dI,dV],by simp[evB],by simp[sA]⟩
private theorem gdN3 {e:Nat→Int} {p n r:Nat} (h:Gd e p n r):GdC e (nN3 p n r):=by
 obtain ⟨cs,hd,he,hr⟩:=h;unfold nN3 GdC;cases hb:Nat.ble n p with
 | false=>
  dsimp only;rw[if_pos rfl]
  have:¬(n≤p):=fun hle=>by rw[Nat.ble_eq.mpr hle] at hb;cases hb
  exact ⟨cs,hd,by rw[he];change _=0-((n-p:Nat):Int);omega,hr⟩
 | true=>
  dsimp only;rw[if_neg Bool.false_ne_true]
  have:=Nat.ble_eq.mp hb
  exact ⟨cs,hd,by rw[he];change _=((p-n:Nat):Int)-0;omega,hr⟩
private theorem gdAdd {e:Nat→Int} {p n r:Nat} {c:NC} (w:Nat) (h1:Gd e p n r) (h2:GdC e c):
  (c.neg=false→Gd e (Nat.add p (Nat.mul w c.mag)) n (Nat.add r (Nat.mul w c.rad)))∧
  (c.neg=true→Gd e p (Nat.add n (Nat.mul w c.mag)) (Nat.add r (Nat.mul w c.rad))):=by
 obtain ⟨c1,hd1,he1,hr1⟩:=h1
 have st:∀ {p2 n2 r2:Nat},Gd e p2 n2 r2→Gd e (Nat.add p (Nat.mul w p2)) (Nat.add n (Nat.mul w n2)) (Nat.add r (Nat.mul w r2)):=by
  rintro p2 n2 r2 ⟨c2,hd2,he2,hr2⟩;refine ⟨addL c1 (scL w c2),?_,?_,?_⟩
  ·rw[dI_add,dI_sc];have hw:(0:Int)≤w:=Int.natCast_nonneg w;nlinarith
  ·simp only[nae,nme];rw[evB_add,evB_sc,he1,he2];push_cast;ring
  ·have:=sA_add c1 (scL w c2);have hs:=sA_sc (w:Int) c2;simp only[Int.natAbs_natCast] at hs
   have:=Nat.mul_le_mul_left w hr2;simp only[nae,nme];omega
 constructor
 ·intro hf;unfold GdC at h2;rw[hf,if_neg Bool.false_ne_true] at h2;simpa[nae,nme] using st h2
 ·intro ht;unfold GdC at h2;rw[ht,if_pos rfl] at h2;simpa[nae,nme] using st h2
private theorem eRn_ok {e:Nat→Int} {r:R} (hr:eR e r):GdC e (eRn r):=by
 rcases r with ⟨c,xs⟩;obtain ⟨h1,h2⟩:=eTs_ok xs;unfold eRn;dsimp only
 cases c with
 | ofNat m=>
  apply gdN3;refine ⟨addL [Int.ofNat m] (lL xs),?_,?_,?_⟩
  ·rw[dI_add,dI_lL];simpa[dI,dV,eR] using hr
  ·rw[evB_add,h1];simp only[evB,mul_zero,add_zero,nae,Int.ofNat_eq_natCast];push_cast;ring
  ·have:=sA_add [Int.ofNat m] (lL xs);simp only[sA,Int.ofNat_eq_natCast,Int.natAbs_natCast,add_zero,nae] at this ⊢;omega
 | negSucc m=>
  apply gdN3;refine ⟨addL [Int.negSucc m] (lL xs),?_,?_,?_⟩
  ·rw[dI_add,dI_lL];simpa[dI,dV,eR] using hr
  ·rw[evB_add,h1];simp only[evB,mul_zero,add_zero,nae,Nat.succ_eq_add_one,Int.negSucc_eq];push_cast;ring
  ·have:=sA_add [Int.negSucc m] (lL xs);simp only[sA,add_zero,nae,Nat.succ_eq_add_one] at this ⊢
   have hna:(Int.negSucc m).natAbs=m+1:=rfl;rw[hna] at this;omega
private theorem eFn_ok {e:Nat→Int}:∀ {f:F},eF e f→eEF e (eFn f)
 | .le _,h=>eRn_ok h | .and _ _,h=>⟨eFn_ok h.1,eFn_ok h.2⟩ | .or _ _,h=>h.imp eFn_ok eFn_ok
private theorem ov40_f {e:Nat→Int} {p n r:Nat} (hg:Gd e p n r) (ho:ov40 p n r=true):False:=by
 obtain ⟨cs,hd,hev,hr⟩:=hg;simp only[ov40,Bool.and_eq_true,Nat.ble_eq,nae,M40] at ho
 cases cs with
 | nil=>simp only[evB] at hev;omega
 | cons c0 tl=>
  simp only[dI] at hd;simp only[evB] at hev;simp only[sA] at hr
  have hBp:(0:Int)<(B40:Int):=by decide
  have ht:evB (B40:Int) tl=0:=by
   by_contra hn;have h1:1≤|evB (B40:Int) tl|:=Int.one_le_abs hn
   have hm:(B40:Int)≤|(B40:Int)*evB (B40:Int) tl|:=by rw[abs_mul,abs_of_pos hBp];exact le_mul_of_one_le_right (le_of_lt hBp) h1
   have hc0:|c0|=(c0.natAbs:Int):=Int.abs_eq_natAbs c0
   have hd2:(B40:Int)*evB (B40:Int) tl=(p:Int)-n-c0:=by omega
   rw[hd2] at hm;have htr:|(p:Int)-n-c0|≤|(p:Int)-n|+|c0|:=abs_sub _ _
   have hpn:|(p:Int)-n|=(p:Int)-n:=abs_of_nonneg (by omega)
   rw[hpn,hc0] at htr;have hB:(B40:Int)=1099511627776:=rfl;omega
  have hd0:=evB0 (B40:Int) hBp tl (by have hB:(B40:Int)=1099511627776:=rfl;omega) ht e 0
  rw[ht,mul_zero,add_zero] at hev;rw[hd0,add_zero] at hd;omega
private theorem gAtm {α:Type} {xs:List α} {n:Nat} {x:α} (h:gAt xs n=some x):x∈xs:=by
 induction xs generalizing n with
 | nil=>simp[gAt] at h
 | cons y ys ih=>cases n with | zero=>simp[gAt] at h;subst h;exact List.mem_cons_self | succ k=>exact List.mem_cons_of_mem _ (ih h)
private theorem tAtm {α:Type} {xs:List α} {n:Nat} {y:α} {ys:List α} (h:tAt xs n=some (y,ys)):y∈xs∧∀ z∈ys,z∈xs:=by
 induction xs generalizing n ys with
 | nil=>simp[tAt] at h
 | cons x xs ih=>
  cases n with
  | zero=>simp[tAt] at h;rcases h with ⟨rfl,rfl⟩;exact ⟨List.mem_cons_self,fun _ hz=>List.mem_cons_of_mem _ hz⟩
  | succ k=>
   simp only[tAt] at h;cases ht:tAt xs k with
   | none=>rw[ht] at h;cases h
   | some p=>
    rw[ht] at h;rcases p with ⟨y',ys'⟩;simp only[Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩
    obtain ⟨hy,hys⟩:=ih ht
    exact ⟨List.mem_cons_of_mem _ hy,fun z hz=>by rcases List.mem_cons.mp hz with rfl|hz';exact List.mem_cons_self;exact List.mem_cons_of_mem _ (hys z hz')⟩
private theorem adEs {e:Nat→Int} {f:EF} {rs:List NC} {fs:List EF}
  (hf:eEF e f) (hR:∀ c∈rs,GdC e c) (hF:∀ g∈fs,eEF e g):
  (∀ c∈(adE f rs fs).1,GdC e c)∧(∀ g∈(adE f rs fs).2,eEF e g):=by
 induction f generalizing rs fs with
 | le c=>exact ⟨fun _ hx=>by rcases List.mem_cons.mp hx with rfl|hx';exact hf;exact hR _ hx',hF⟩
 | an a b iha ihb=>obtain ⟨hR1,hF1⟩:=iha hf.1 hR hF;exact ihb hf.2 hR1 hF1
 | or a b _ _=>exact ⟨hR,fun _ hg=>by rcases List.mem_cons.mp hg with rfl|hg';exact hf;exact hF _ hg'⟩
private theorem adELs {e:Nat→Int} {xs:List F} {rs:List NC} {fs:List EF}
  (hX:AllF e xs) (hR:∀ c∈rs,GdC e c) (hF:∀ g∈fs,eEF e g):
  (∀ c∈(adEL xs rs fs).1,GdC e c)∧(∀ g∈(adEL xs rs fs).2,eEF e g):=by
 induction xs generalizing rs fs with
 | nil=>exact ⟨hR,hF⟩
 | cons f xs ih=>obtain ⟨hR1,hF1⟩:=adEs (eFn_ok hX.1) hR hF;exact ih hX.2 hR1 hF1
private theorem rSs {e:Nat→Int} {rs:List NC} {k p n r b p' n' r' b':Nat}
  (hR:∀ c∈rs,GdC e c) (hg:Gd e p n r) (h:rS rs k p n r b=some (p',n',r',b')):Gd e p' n' r':=by
 induction k generalizing p n r b with
 | zero=>simp[rS] at h;rcases h with ⟨rfl,rfl,rfl,_⟩;exact hg
 | succ k ih=>
  simp only[rS] at h;cases hm:gAt rs (Nat.land b 127) with
  | none=>rw[hm] at h;cases h
  | some c=>
   rw[hm] at h;dsimp only at h;have hc:=gdAdd (rW (Nat.shiftRight b 7)).1 hg (hR c (gAtm hm))
   cases hn:c.neg <;> rw[hn] at h <;> dsimp only at h
   ·exact ih (hc.1 hn) h
   ·exact ih (hc.2 hn) h
private theorem rPs {e:Nat→Int} {rs:List NC} {k p n r b p' n' r' b':Nat}
  (hR:∀ c∈rs,GdC e c) (hg:Gd e p n r) (h:rP rs k p n r b=some (p',n',r',b')):Gd e p' n' r':=by
 induction k generalizing p n r b with
 | zero=>simp[rP] at h;rcases h with ⟨rfl,rfl,rfl,_⟩;exact hg
 | succ k ih=>
  simp only[rP] at h;cases hm:gAt rs (Nat.land b 127) with
  | none=>rw[hm] at h;cases h
  | some c=>
   rw[hm] at h;dsimp only at h;have hc:=gdAdd (pl40 p n (Nat.land (Nat.shiftRight b 7) 31) c.neg c.mag) hg (hR c (gAtm hm))
   cases hn:c.neg <;> rw[hn] at h <;> dsimp only at h
   ·have hc':=hc.1 hn;rw[hn] at hc';exact ih hc' h
   ·have hc':=hc.2 hn;rw[hn] at hc';exact ih hc' h
private theorem cLs {e:Nat→Int} {rs:List NC} {b b':Nat} (hR:∀ c∈rs,GdC e c) (h:cL rs b=some b'):False:=by
 dsimp only[cL] at h
 cases h1:rS rs (Nat.add (Nat.land b 15) 1) 0 0 0 (Nat.shiftRight b 9) with
 | none=>rw[h1] at h;cases h
 | some p1=>
  rw[h1] at h;rcases p1 with ⟨p1,n1,r1,b1⟩;dsimp only at h
  have hg1:=rSs hR (gd0 e) h1
  cases h2:rP rs (Nat.land (Nat.shiftRight b 4) 31) p1 n1 r1 b1 with
  | none=>rw[h2] at h;cases h
  | some p2=>
   rw[h2] at h;rcases p2 with ⟨p2,n2,r2,b2⟩;dsimp only at h
   have hg2:=rPs hR hg1 h2
   split at h
   ·rename_i ho;exact ov40_f hg2 ho
   ·cases h
private theorem rTs {e:Nat→Int} {f b b':Nat} {rs:List NC} {fs:List EF}
  (hR:∀ c∈rs,GdC e c) (hF:∀ g∈fs,eEF e g) (h:rT rs fs f b=some b'):False:=by
 induction f generalizing rs fs b b' with
 | zero=>simp[rT] at h
 | succ f ih=>
  simp only[rT] at h;split at h
  ·exact cLs hR h
  ·cases ht:tAt fs (Nat.land (Nat.shiftRight b 2) 63) with
   | none=>rw[ht] at h;cases h
   | some pf=>
    rw[ht] at h;rcases pf with ⟨g,fs'⟩;obtain ⟨hm,hsm⟩:=tAtm ht
    have hfs':∀ z∈fs',eEF e z:=fun z hz=>hF z (hsm z hz)
    cases g with
    | le _=>cases h | an _ _=>cases h
    | or x y=>
     dsimp only at h
     cases hA:rT (adE x rs fs').1 (adE x rs fs').2 f (Nat.shiftRight (Nat.shiftRight b 2) 6) with
     | none=>rw[hA] at h;cases h
     | some b3=>
      rw[hA] at h;rcases hF (.or x y) hm with hx|hy
      ·obtain ⟨rA,fA⟩:=adEs hx hR hfs';exact ih rA fA hA
      ·obtain ⟨rB,fB⟩:=adEs hy hR hfs';exact ih rB fB h
  ·cases hA:rT (eRn (1-(rZ (Nat.shiftRight (Nat.shiftRight b 2) 5)).1,[(Nat.land (Nat.shiftRight b 2) 31,1)])::rs) fs f (rZ (Nat.shiftRight (Nat.shiftRight b 2) 5)).2 with
   | none=>rw[hA] at h;cases h
   | some b4=>
    rw[hA] at h;set v:=Nat.land (Nat.shiftRight b 2) 31;set k:=(rZ (Nat.shiftRight (Nat.shiftRight b 2) 5)).1
    rcases lt_or_ge (e v) k with hlt|hge
    ·have hr:GdC e (eRn (1-k,[(v,1)])):=eRn_ok (by simp[eR,eL];omega)
     exact ih (fun _ h'=>by rcases List.mem_cons.mp h' with rfl|h';exact hr;exact hR _ h') hF hA
    ·have hr:GdC e (eRn (k,[(v,-1)])):=eRn_ok (by simp[eR,eL];omega)
     exact ih (fun _ h'=>by rcases List.mem_cons.mp h' with rfl|h';exact hr;exact hR _ h') hF h
  ·cases h
private theorem rCs {e:Nat→Int} {t:CT} {rs:List NC} {fs:List EF}
  (hR:∀ c∈rs,GdC e c) (hF:∀ g∈fs,eEF e g) (h:rC t rs fs=true):False:=by
 induction t generalizing rs fs with
 | s b=>
  dsimp only[rC] at h;cases hr:rT rs fs 40 b with
  | none=>rw[hr] at h;cases h
  | some _=>exact rTs hR hF hr
 | o i l r ihl ihr=>
  dsimp only[rC] at h;cases ht:tAt fs i with
  | none=>rw[ht] at h;cases h
  | some pf=>
   rw[ht] at h;rcases pf with ⟨g,fs'⟩;obtain ⟨hm,hsm⟩:=tAtm ht
   have hfs':∀ z∈fs',eEF e z:=fun z hz=>hF z (hsm z hz)
   cases g with
   | le _=>cases h | an _ _=>cases h
   | or x y=>
    simp only[Bool.and_eq_true] at h
    rcases hF (.or x y) hm with hx|hy
    ·obtain ⟨rA,fA⟩:=adEs hx hR hfs';exact ihl rA fA h.1
    ·obtain ⟨rB,fB⟩:=adEs hy hR hfs';exact ihr rB fB h.2
 | k v z l r ihl ihr=>
  simp only[rC,Bool.and_eq_true] at h
  rcases lt_or_ge (e v) z with hlt|hge
  ·have hr:GdC e (eRn (1-z,[(v,1)])):=eRn_ok (by simp[eR,eL];omega)
   exact ihl (fun _ h'=>by rcases List.mem_cons.mp h' with rfl|h';exact hr;exact hR _ h') hF h.1
  ·have hr:GdC e (eRn (z,[(v,-1)])):=eRn_ok (by simp[eR,eL];omega)
   exact ihr (fun _ h'=>by rcases List.mem_cons.mp h' with rfl|h';exact hr;exact hR _ h') hF h.2
end S
theorem goC {e:Nat→Int} {xs:List F} {t:CT} (hX:AllF e xs) (h:okC xs t=true:=by decide +kernel):False:=by
 dsimp only[okC] at h
 obtain ⟨hR,hF⟩:=adELs hX (fun _ hx=>False.elim (List.not_mem_nil hx)) (fun _ hx=>False.elim (List.not_mem_nil hx))
 exact rCs hR hF h
def E (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xA xC y ρ τ φ:Int):Nat→Int
 | 0=>H | 1=>a | 2=>i | 3=>m | 4=>t | 5=>x0 | 6=>x1 | 7=>x2 | 8=>x3 | 9=>x4 | 10=>x5 | 11=>x6 | 12=>x7 | 13=>x8 | 14=>xA | 15=>xC | 16=>y | 17=>ρ | 18=>τ | _=>φ
theorem goB (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xA xC y ρ τ φ:Int) {xs:List F} (br:R)
  (hb:eR (E H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xA xC y ρ τ φ) br)
  (hX:AllF (E H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xA xC y ρ τ φ) xs) (t:CT)
  (ok:okC (L br::xs) t=true:=by decide +kernel):False:=goC (cF1 (f:=L br) hb hX) ok
end _LTb
namespace _LTb
section P
variable {H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xA xC y ρ τ φ:ℤ}
local notation "E0" => E H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xA xC y ρ τ φ
def F0:F:=A (L (0,[(5,-1)])) (L (-1,[(5,1)]))
theorem p0 (c:0 ≤ x0 ∧ 0 ≤ -x0+1):eF E0 F0:=by simp only[F0,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F1:F:=L (0,[(1,-1),(5,1)])
theorem p1 (c:0 ≤ a-x0):eF E0 F1:=by simp only[F1,eF,eR,eL,E];omega
def F2:F:=A (L (0,[(0,1),(1,1),(4,-2),(16,1)])) (L (0,[(0,-1),(1,-1),(4,2),(16,-1)]))
theorem p2 (c:0 ≤ -H-a+2*t-y ∧ 0 ≤ H+a-2*t+y):eF E0 F2:=by simp only[F2,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F3:F:=L (0,[(1,-1)])
theorem p3 (c:0 ≤ a):eF E0 F3:=by simp only[F3,eF,eR,eL,E];omega
def F4:F:=L (0,[(2,-1)])
theorem p4 (c:0 ≤ i):eF E0 F4:=by simp only[F4,eF,eR,eL,E];omega
def F5:F:=L (0,[(3,-1)])
theorem p5 (c:0 ≤ m):eF E0 F5:=by simp only[F5,eF,eR,eL,E];omega
def F6:F:=A (L (0,[(6,2),(18,-1)])) (L (0,[(6,-2),(18,1)]))
theorem p6 (c:0 ≤ -2*x1+τ ∧ 0 ≤ 2*x1-τ):eF E0 F6:=by simp only[F6,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F7:F:=A (L (0,[(7,2),(17,-1)])) (L (-1,[(7,-2),(17,1)]))
theorem p7 (c:0 ≤ -2*x2+ρ ∧ 0 ≤ 2*x2-ρ+1):eF E0 F7:=by simp only[F7,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F8:F:=L (-1,[(0,-1)])
theorem p8 (c:0 ≤ H+1):eF E0 F8:=by simp only[F8,eF,eR,eL,E];omega
def F9:F:=L (-12,[(1,-8),(17,-20),(18,8)])
theorem p9 (c:0 ≤ 8*a+20*ρ-8*τ+12):eF E0 F9:=by simp only[F9,eF,eR,eL,E];omega
def F10:F:=L (0,[(15,-1)])
theorem p10 (c:0 ≤ xC):eF E0 F10:=by simp only[F10,eF,eR,eL,E];omega
def F11:F:=L (-2,[(15,-1),(18,1)])
theorem p11 (c:0 ≤ xC-τ+2):eF E0 F11:=by simp only[F11,eF,eR,eL,E];omega
def F12:F:=A (L (0,[(16,-1)])) (L (-1,[(16,1)]))
theorem p12 (c:0 ≤ y ∧ 0 ≤ -y+1):eF E0 F12:=by simp only[F12,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F13:F:=O (A (L (0,[(18,1)])) (L (0,[(16,1)]))) (A (L (1,[(18,-1)])) (L (1,[(16,-1)])))
theorem p13 (c:(0 ≤ -τ ∧ 0 ≤ -y) ∨ (0 ≤ τ-1 ∧ 0 ≤ y-1)):eF E0 F13:=by simp only[F13,eF,eR,eL,E];exact (c.imp (fun z=>⟨(by omega),(by omega)⟩) (fun z=>⟨(by omega),(by omega)⟩))
def F14:F:=O (L (1,[(18,-1)])) (L (-13,[(1,-7),(17,-20),(18,8)]))
theorem p14 (c:(0 ≤ τ-1) ∨ (0 ≤ 7*a+20*ρ-8*τ+13)):eF E0 F14:=by simp only[F14,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(by omega)))
def F15:F:=O (L (0,[(18,1)])) (O (L (0,[(1,-7),(17,-20),(18,8)])) (L (-16,[(0,-4),(1,-4),(17,-20),(18,8)])))
theorem p15 (c:(0 ≤ -τ) ∨ (0 ≤ 7*a+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+16)):eF E0 F15:=by simp only[F15,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))
def F16:F:=A (L (0,[(1,-1),(8,2),(16,-1),(17,-1),(18,2)])) (L (-1,[(1,1),(8,-2),(16,1),(17,1),(18,-2)]))
theorem p16 (c:0 ≤ a-2*x3+y+ρ-2*τ ∧ 0 ≤ -a+2*x3-y-ρ+2*τ+1):eF E0 F16:=by simp only[F16,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F17:F:=L (0,[(1,-1),(8,2),(16,-1),(17,-1),(18,2),(19,-1)])
theorem p17 (c:0 ≤ a-2*x3+y+ρ-2*τ+φ):eF E0 F17:=by simp only[F17,eF,eR,eL,E];omega
def F18:F:=L (-1,[(19,-1)])
theorem p18 (c:0 ≤ φ+1):eF E0 F18:=by simp only[F18,eF,eR,eL,E];omega
def F19:F:=O (L (0,[(18,1)])) (O (L (1,[(4,1)])) (O (L (-1,[(1,1),(17,1),(18,6)])) (O (L (2,[(1,4),(16,3),(17,4)])) (O (L (1,[(4,1),(16,-1),(18,4)])) (O (L (1,[(1,1),(4,1),(17,1),(18,2)])) (O (L (0,[(1,-1),(16,-1),(17,-1),(18,2)])) (L (0,[(1,1),(8,-2),(16,1),(17,1),(18,-2)]))))))))
theorem p19 (c:(0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ -a+2*x3-y-ρ+2*τ)):eF E0 F19:=by simp only[F19,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))))))))))))
def F20:F:=O (L (0,[(18,1)])) (O (L (1,[(4,1)])) (O (L (-1,[(1,1),(17,1),(18,6)])) (O (L (2,[(1,4),(16,3),(17,4)])) (O (L (1,[(4,1),(16,-1),(18,4)])) (O (L (1,[(1,1),(4,1),(17,1),(18,2)])) (O (L (0,[(1,-1),(16,-1),(17,-1),(18,2)])) (O (L (-1,[(1,-1),(16,-1),(17,-1),(18,2),(19,-1)])) (L (-2,[(1,-1),(4,1),(16,-1),(17,-1),(18,2),(19,-2)])))))))))
theorem p20 (c:(0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ a+y+ρ-2*τ+φ+1) ∨ (0 ≤ a-t+y+ρ-2*τ+2*φ+2)):eF E0 F20:=by simp only[F20,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))))))))))))))
def F21:F:=L (0,[(18,-1)])
theorem p21 (c:0 ≤ τ):eF E0 F21:=by simp only[F21,eF,eR,eL,E];omega
def F22:F:=O (L (-3,[(18,1)])) (O (L (5,[(18,-1)])) (L (0,[(15,-1),(18,1)])))
theorem p22 (c:(0 ≤ -τ+3) ∨ (0 ≤ τ-5) ∨ (0 ≤ xC-τ)):eF E0 F22:=by simp only[F22,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))
def F23:F:=A (L (0,[(1,-1),(5,1),(10,2)])) (L (0,[(1,1),(5,-1),(10,-2)]))
theorem p23 (c:0 ≤ a-x0-2*x5 ∧ 0 ≤ -a+x0+2*x5):eF E0 F23:=by simp only[F23,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F24:F:=A (L (0,[(1,-1),(10,2)])) (L (-1,[(1,1),(10,-2)]))
theorem p24 (c:0 ≤ a-2*x5 ∧ 0 ≤ -a+2*x5+1):eF E0 F24:=by simp only[F24,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F25:F:=A (L (0,[(1,1),(5,-1),(6,-2)])) (L (0,[(1,-1),(5,1),(6,2)]))
theorem p25 (c:0 ≤ -a+x0+2*x1 ∧ 0 ≤ a-x0-2*x1):eF E0 F25:=by simp only[F25,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F26:F:=A (L (0,[(7,2),(18,-1)])) (L (0,[(7,-2),(18,1)]))
theorem p26 (c:0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ):eF E0 F26:=by simp only[F26,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F27:F:=A (L (0,[(8,2),(17,-1)])) (L (-1,[(8,-2),(17,1)]))
theorem p27 (c:0 ≤ -2*x3+ρ ∧ 0 ≤ 2*x3-ρ+1):eF E0 F27:=by simp only[F27,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F28:F:=L (-8,[(1,-8),(17,-20),(18,8)])
theorem p28 (c:0 ≤ 8*a+20*ρ-8*τ+8):eF E0 F28:=by simp only[F28,eF,eR,eL,E];omega
def F29:F:=O (L (0,[(18,1)])) (O (L (-12,[(0,-4),(1,-4),(17,-20),(18,8)])) (O (L (-11,[(0,3),(1,-7),(17,-20),(18,24)])) (L (-15,[(1,-5),(17,-20),(18,40)]))))
theorem p29 (c:(0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+12) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+11) ∨ (0 ≤ 5*a+20*ρ-40*τ+15)):eF E0 F29:=by simp only[F29,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))))
def F30:F:=O (L (0,[(18,1)])) (O (L (0,[(1,-7),(17,-20),(18,8)])) (L (-12,[(0,-4),(1,-4),(17,-20),(18,8)])))
theorem p30 (c:(0 ≤ -τ) ∨ (0 ≤ 7*a+20*ρ-8*τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+12)):eF E0 F30:=by simp only[F30,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))
def F31:F:=O (L (-11,[(1,-7),(17,-20),(18,8)])) (L (-12,[(0,-4),(1,-4),(17,-20),(18,8)]))
theorem p31 (c:(0 ≤ 7*a+20*ρ-8*τ+11) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ+12)):eF E0 F31:=by simp only[F31,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(by omega)))
def F32:F:=O (L (-7,[(1,-8),(17,-20),(18,8)])) (A (L (1,[(0,-1),(1,1)])) (L (1,[(18,-1)])))
theorem p32 (c:(0 ≤ 8*a+20*ρ-8*τ+7) ∨ (0 ≤ H-a-1 ∧ 0 ≤ τ-1)):eF E0 F32:=by simp only[F32,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>⟨(by omega),(by omega)⟩))
def F33:F:=O (L (-3,[(1,-8),(17,-20),(18,8)])) (O (L (5,[(1,8),(17,20),(18,-8)])) (O (L (1,[(18,-1)])) (O (L (1,[(18,1)])) (O (L (8,[(1,-1)])) (O (L (-6,[(1,1)])) (L (5,[(0,-1)])))))))
theorem p33 (c:(0 ≤ 8*a+20*ρ-8*τ+3) ∨ (0 ≤ -8*a-20*ρ+8*τ-5) ∨ (0 ≤ τ-1) ∨ (0 ≤ -τ-1) ∨ (0 ≤ a-8) ∨ (0 ≤ -a+6) ∨ (0 ≤ H-5)):eF E0 F33:=by simp only[F33,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))))))))))
def F34:F:=A (L (0,[(1,-1),(9,2),(16,-1),(17,-1),(18,2)])) (L (-1,[(1,1),(9,-2),(16,1),(17,1),(18,-2)]))
theorem p34 (c:0 ≤ a-2*x4+y+ρ-2*τ ∧ 0 ≤ -a+2*x4-y-ρ+2*τ+1):eF E0 F34:=by simp only[F34,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F35:F:=A (L (0,[(4,-1),(10,2)])) (L (-1,[(4,1),(10,-2)]))
theorem p35 (c:0 ≤ t-2*x5 ∧ 0 ≤ -t+2*x5+1):eF E0 F35:=by simp only[F35,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F36:F:=L (0,[(1,-1),(9,2),(16,-1),(17,-1),(18,2),(19,-1)])
theorem p36 (c:0 ≤ a-2*x4+y+ρ-2*τ+φ):eF E0 F36:=by simp only[F36,eF,eR,eL,E];omega
def F37:F:=A (L (0,[(1,-1),(4,-1),(11,2),(16,-1),(17,-1),(18,2)])) (L (-1,[(1,1),(4,1),(11,-2),(16,1),(17,1),(18,-2)]))
theorem p37 (c:0 ≤ a+t-2*x6+y+ρ-2*τ ∧ 0 ≤ -a-t+2*x6-y-ρ+2*τ+1):eF E0 F37:=by simp only[F37,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F38:F:=A (L (0,[(4,-1),(11,-1),(12,2)])) (L (-1,[(4,1),(11,1),(12,-2)]))
theorem p38 (c:0 ≤ t+x6-2*x7 ∧ 0 ≤ -t-x6+2*x7+1):eF E0 F38:=by simp only[F38,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F39:F:=O (L (0,[(18,1)])) (O (L (1,[(4,1)])) (O (L (-1,[(1,1),(17,1),(18,6)])) (O (L (2,[(1,4),(16,3),(17,4)])) (O (L (1,[(4,1),(16,-1),(18,4)])) (O (L (1,[(1,1),(4,1),(17,1),(18,2)])) (O (L (0,[(1,-1),(16,-1),(17,-1),(18,2)])) (L (0,[(1,1),(9,-2),(16,1),(17,1),(18,-2)]))))))))
theorem p39 (c:(0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ) ∨ (0 ≤ -a+2*x4-y-ρ+2*τ)):eF E0 F39:=by simp only[F39,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))))))))))))
def F40:F:=O (L (0,[(18,1)])) (O (L (1,[(4,1)])) (O (L (-1,[(1,1),(17,1),(18,6)])) (O (L (2,[(1,4),(16,3),(17,4)])) (O (L (1,[(4,1),(16,-1),(18,4)])) (O (L (1,[(1,1),(4,1),(17,1),(18,2)])) (O (L (0,[(1,-1),(4,-1),(16,-1),(17,-1),(18,2)])) (L (0,[(1,1),(4,1),(11,-2),(16,1),(17,1),(18,-2)]))))))))
theorem p40 (c:(0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+t+y+ρ-2*τ) ∨ (0 ≤ -a-t+2*x6-y-ρ+2*τ)):eF E0 F40:=by simp only[F40,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))))))))))))
def F41:F:=O (L (0,[(18,1)])) (O (L (1,[(4,1)])) (O (L (-1,[(1,1),(17,1),(18,6)])) (O (L (2,[(1,4),(16,3),(17,4)])) (O (L (1,[(4,1),(16,-1),(18,4)])) (O (L (1,[(1,1),(4,1),(17,1),(18,2)])) (O (L (0,[(1,-1),(16,-1),(17,-1),(18,2),(19,-1)])) (O (L (-4,[(1,-1),(16,-4),(17,-4),(18,8),(19,-4)])) (O (L (-4,[(16,-1),(18,8),(19,-4)])) (O (L (-2,[(1,-2),(4,1),(16,-3),(17,-2),(18,8),(19,-2)])) (O (L (-2,[(1,-1),(4,1),(16,-2),(17,-1),(18,6),(19,-2)])) (O (L (-2,[(1,-2),(4,1),(16,-2),(17,-2),(18,4),(19,-2)])) (L (-2,[(1,-1),(4,1),(16,-1),(17,-1),(18,2),(19,-2)])))))))))))))
theorem p41 (c:(0 ≤ -τ) ∨ (0 ≤ -t-1) ∨ (0 ≤ -a-ρ-6*τ+1) ∨ (0 ≤ -4*a-3*y-4*ρ-2) ∨ (0 ≤ -t+y-4*τ-1) ∨ (0 ≤ -a-t-ρ-2*τ-1) ∨ (0 ≤ a+y+ρ-2*τ+φ) ∨ (0 ≤ a+4*y+4*ρ-8*τ+4*φ+4) ∨ (0 ≤ y-8*τ+4*φ+4) ∨ (0 ≤ 2*a-t+3*y+2*ρ-8*τ+2*φ+2) ∨ (0 ≤ a-t+2*y+ρ-6*τ+2*φ+2) ∨ (0 ≤ 2*a-t+2*y+2*ρ-4*τ+2*φ+2) ∨ (0 ≤ a-t+y+ρ-2*τ+2*φ+2)):eF E0 F41:=by simp only[F41,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))))))))))))))))))))))
def F42:F:=O (L (-7,[(18,1)])) (O (L (9,[(18,-1)])) (L (0,[(15,-1),(18,1)])))
theorem p42 (c:(0 ≤ -τ+7) ∨ (0 ≤ τ-9) ∨ (0 ≤ xC-τ)):eF E0 F42:=by simp only[F42,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))
def F43:F:=A (L (0,[(7,-2),(18,1)])) (L (0,[(7,2),(18,-1)]))
theorem p43 (c:0 ≤ 2*x2-τ ∧ 0 ≤ -2*x2+τ):eF E0 F43:=by simp only[F43,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F44:F:=A (L (0,[(13,-4),(15,1)])) (L (0,[(13,4),(15,-1)]))
theorem p44 (c:0 ≤ 4*x8-xC ∧ 0 ≤ -4*x8+xC):eF E0 F44:=by simp only[F44,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F45:F:=A (L (0,[(1,-1),(6,2)])) (L (-1,[(1,1),(6,-2)]))
theorem p45 (c:0 ≤ a-2*x1 ∧ 0 ≤ -a+2*x1+1):eF E0 F45:=by simp only[F45,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F46:F:=A (L (0,[(7,2),(18,-1)])) (L (-1,[(7,-2),(18,1)]))
theorem p46 (c:0 ≤ -2*x2+τ ∧ 0 ≤ 2*x2-τ+1):eF E0 F46:=by simp only[F46,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F47:F:=A (L (0,[(13,4),(18,-1)])) (L (-3,[(13,-4),(18,1)]))
theorem p47 (c:0 ≤ -4*x8+τ ∧ 0 ≤ 4*x8-τ+3):eF E0 F47:=by simp only[F47,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F48:F:=L (0,[(0,-1)])
theorem p48 (c:0 ≤ H):eF E0 F48:=by simp only[F48,eF,eR,eL,E];omega
def F49:F:=L (0,[(1,-8),(17,-20),(18,8)])
theorem p49 (c:0 ≤ 8*a+20*ρ-8*τ):eF E0 F49:=by simp only[F49,eF,eR,eL,E];omega
def F50:F:=O (L (0,[(18,1)])) (O (L (4,[(0,-4),(1,-4),(17,-20),(18,8)])) (O (L (-3,[(0,3),(1,-7),(17,-20),(18,24)])) (L (-5,[(1,-5),(17,-20),(18,40)]))))
theorem p50 (c:(0 ≤ -τ) ∨ (0 ≤ 4*H+4*a+20*ρ-8*τ-4) ∨ (0 ≤ -3*H+7*a+20*ρ-24*τ+3) ∨ (0 ≤ 5*a+20*ρ-40*τ+5)):eF E0 F50:=by simp only[F50,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))))
def F51:F:=O (L (1,[(18,-1)])) (L (0,[(1,-7),(17,-20),(18,8)]))
theorem p51 (c:(0 ≤ τ-1) ∨ (0 ≤ 7*a+20*ρ-8*τ)):eF E0 F51:=by simp only[F51,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(by omega)))
def F52:F:=O (A (L (0,[(1,1)])) (L (0,[(14,1)]))) (A (L (1,[(1,-1)])) (A (L (1,[(14,-1)])) (L (-1,[(14,1)]))))
theorem p52 (c:(0 ≤ -a ∧ 0 ≤ -xA) ∨ (0 ≤ a-1 ∧ 0 ≤ xA-1 ∧ 0 ≤ -xA+1)):eF E0 F52:=by simp only[F52,eF,eR,eL,E];exact (c.imp (fun z=>⟨(by omega),(by omega)⟩) (fun z=>⟨(by omega),⟨(by omega),(by omega)⟩⟩))
def F53:F:=L (-1,[(14,1)])
theorem p53 (c:0 ≤ -xA+1):eF E0 F53:=by simp only[F53,eF,eR,eL,E];omega
def F54:F:=L (16,[(1,-8),(17,-20),(18,8)])
theorem p54 (c:0 ≤ 8*a+20*ρ-8*τ-16):eF E0 F54:=by simp only[F54,eF,eR,eL,E];omega
def F55:F:=A (L (1,[(1,-1)])) (L (-1,[(1,1)]))
theorem p55 (c:0 ≤ a-1 ∧ 0 ≤ -a+1):eF E0 F55:=by simp only[F55,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F56:F:=A (L (0,[(1,-1),(5,1),(9,2)])) (L (0,[(1,1),(5,-1),(9,-2)]))
theorem p56 (c:0 ≤ a-x0-2*x4 ∧ 0 ≤ -a+x0+2*x4):eF E0 F56:=by simp only[F56,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F57:F:=A (L (0,[(1,-1),(9,2)])) (L (-1,[(1,1),(9,-2)]))
theorem p57 (c:0 ≤ a-2*x4 ∧ 0 ≤ -a+2*x4+1):eF E0 F57:=by simp only[F57,eF,eR,eL,E];exact ⟨(by omega),(by omega)⟩
def F58:F:=O (L (0,[(18,1)])) (L (0,[(16,1)]))
theorem p58 (c:(0 ≤ -τ) ∨ (0 ≤ -y)):eF E0 F58:=by simp only[F58,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(by omega)))
def F59:F:=O (L (1,[(1,-8),(17,-20),(18,8)])) (O (L (1,[(18,-1)])) (L (0,[(1,1)])))
theorem p59 (c:(0 ≤ 8*a+20*ρ-8*τ-1) ∨ (0 ≤ τ-1) ∨ (0 ≤ -a)):eF E0 F59:=by simp only[F59,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))
def F60:F:=O (L (0,[(0,-4),(1,-4),(16,4),(17,-20),(18,8)])) (O (L (0,[(0,3),(1,-7),(16,-3),(17,-20),(18,24)])) (L (0,[(1,-5),(16,-5),(17,-20),(18,40)])))
theorem p60 (c:(0 ≤ 4*H+4*a-4*y+20*ρ-8*τ) ∨ (0 ≤ -3*H+7*a+3*y+20*ρ-24*τ) ∨ (0 ≤ 5*a+5*y+20*ρ-40*τ)):eF E0 F60:=by simp only[F60,eF,eR,eL,E];exact (c.imp (fun z=>(by omega)) (fun z=>(z.imp (fun z=>(by omega)) (fun z=>(by omega)))))
end P
def f_bpLzero0k0:List F:=[F0,F1,F2,F3,F4,F5,F6,F7,F8,F9,F10,F11,F12,F13,F14,F15,F16,F17,F18,F19,F20,F21,F22,F23,F7,F24]
theorem h_bpLzero0k0 {H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ} (hh:bpHzero0 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):AllF (E H a i m t x0 x1 x2 x3 x4 x5 0 0 0 0 xC y ρ τ φ) f_bpLzero0k0:=by obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,_,_,c21,c22,_,_,_,_,c23,_,c24,_,_,c25⟩:=hh;exact ⟨p0 c0,⟨p1 c1,⟨p2 c2,⟨p3 c3,⟨p4 c4,⟨p5 c5,⟨p6 c6,⟨p7 c7,⟨p8 c8,⟨p9 c9,⟨p10 c10,⟨p11 c11,⟨p12 c12,⟨p13 c13,⟨p14 c14,⟨p15 c15,⟨p16 c16,⟨p17 c17,⟨p18 c18,⟨p19 c19,⟨p20 c20,⟨p21 c21,⟨p22 c22,⟨p23 c23,⟨p7 c24,⟨p24 c25,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
def f_bpLzero0k1:List F:=[F25,F0,F1,F2,F3,F21,F4,F5,F26,F27,F8,F28,F10,F11,F22,F12,F13,F29,F30,F31,F32,F33,F34,F35,F36,F18,F37,F38,F39,F40,F41,F20,F2,F42,F43,F44,F45,F46,F27,F47]
theorem h_bpLzero0k1 {H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ} (hh:bpHzero1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):AllF (E H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 0 xC y ρ τ φ) f_bpLzero0k1:=by obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,_,c32,_,_,c33,_,c34,c35,_,c36,c37,c38,_,_,_,_,c39⟩:=hh;exact ⟨p25 c0,⟨p0 c1,⟨p1 c2,⟨p2 c3,⟨p3 c4,⟨p21 c5,⟨p4 c6,⟨p5 c7,⟨p26 c8,⟨p27 c9,⟨p8 c10,⟨p28 c11,⟨p10 c12,⟨p11 c13,⟨p22 c14,⟨p12 c15,⟨p13 c16,⟨p29 c17,⟨p30 c18,⟨p31 c19,⟨p32 c20,⟨p33 c21,⟨p34 c22,⟨p35 c23,⟨p36 c24,⟨p18 c25,⟨p37 c26,⟨p38 c27,⟨p39 c28,⟨p40 c29,⟨p41 c30,⟨p20 c31,⟨p2 c32,⟨p42 c33,⟨p43 c34,⟨p44 c35,⟨p45 c36,⟨p46 c37,⟨p27 c38,⟨p47 c39,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
def f_bpLzero0k2:List F:=[F25,F0,F1,F2,F3,F21,F4,F5,F26,F48,F49,F10,F11,F12,F13,F50,F51,F52,F53,F16,F17,F18,F19,F41,F20,F2,F45]
theorem h_bpLzero0k2 {H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ} (hh:bpHzero2 H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ):AllF (E H a i m t x0 x1 x2 x3 x4 0 0 0 0 xA xC y ρ τ φ) f_bpLzero0k2:=by obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,_,c25,_,_,_,_,_,_,_,_,c26,_,_,_⟩:=hh;exact ⟨p25 c0,⟨p0 c1,⟨p1 c2,⟨p2 c3,⟨p3 c4,⟨p21 c5,⟨p4 c6,⟨p5 c7,⟨p26 c8,⟨p48 c9,⟨p49 c10,⟨p10 c11,⟨p11 c12,⟨p12 c13,⟨p13 c14,⟨p50 c15,⟨p51 c16,⟨p52 c17,⟨p53 c18,⟨p16 c19,⟨p17 c20,⟨p18 c21,⟨p19 c22,⟨p41 c23,⟨p20 c24,⟨p2 c25,⟨p45 c26,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
def f_bpLzero0k3:List F:=[F0,F2,F4,F5,F48,F54,F10,F11,F12,F55,F18,F41,F21,F56,F57]
theorem h_bpLzero0k3 {H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ} (hh:bpHzero3 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ):AllF (E H a i m t x0 x1 x2 x3 x4 0 0 0 0 0 xC y ρ τ φ) f_bpLzero0k3:=by obtain ⟨c0,c1,c2,c3,_,c4,c5,c6,c7,c8,_,c9,_,c10,_,c11,_,_,c12,_,_,_,_,_,_,_,c13,_,_,_,c14⟩:=hh;exact ⟨p0 c0,⟨p2 c1,⟨p4 c2,⟨p5 c3,⟨p48 c4,⟨p54 c5,⟨p10 c6,⟨p11 c7,⟨p12 c8,⟨p55 c9,⟨p18 c10,⟨p41 c11,⟨p21 c12,⟨p56 c13,⟨p57 c14,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
def f_bpLzero0k4:List F:=[F25,F0,F1,F2,F3,F21,F4,F5,F26,F27,F48,F49,F10,F11,F12,F58,F59,F60,F34,F36,F18,F39,F20,F22,F42,F43,F45]
theorem h_bpLzero0k4 {H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ} (hh:bpHzero4 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):AllF (E H a i m t x0 x1 x2 x3 x4 x5 0 0 0 0 xC y ρ τ φ) f_bpLzero0k4:=by obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,_,c16,c17,c18,c19,c20,c21,c22,_,_,_,c23,c24,_,c25,_,_,c26,_,_,_,_⟩:=hh;exact ⟨p25 c0,⟨p0 c1,⟨p1 c2,⟨p2 c3,⟨p3 c4,⟨p21 c5,⟨p4 c6,⟨p5 c7,⟨p26 c8,⟨p27 c9,⟨p48 c10,⟨p49 c11,⟨p10 c12,⟨p11 c13,⟨p12 c14,⟨p58 c15,⟨p59 c16,⟨p60 c17,⟨p34 c18,⟨p36 c19,⟨p18 c20,⟨p39 c21,⟨p20 c22,⟨p22 c23,⟨p42 c24,⟨p43 c25,⟨p45 c26,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end _LTb
-- BPROWS77 {
def bpRzero0 : Rate:=⟨6350769,2779489,393693,763068,5679,38338,22467⟩
theorem bpLzero0k0 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHzero0 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0 ≤ 824624*H+3175376*a+5679*i+22467*m-763068*x0+237957*xC+367175*y+7938440*ρ-4199994*τ+1191790*φ+6350769:=by
 exact Int.not_lt.mp fun hn=>_LTb.goB H a i m t x0 x1 x2 x3 x4 x5 0 0 0 0 xC y ρ τ φ (6350770,[(0,824624),(1,3175376),(2,5679),(3,22467),(5,-763068),(15,237957),(16,367175),(17,7938440),(18,-4199994),(19,1191790)]) (by clear * - hn;simp only[_LTb.eR,_LTb.eL,_LTb.E];omega) (_LTb.h_bpLzero0k0 hh) (.o 5 (.s 0xa0853a232330f2301e02731520470110c2a73f1943902c411e19d79681408250828d01898f9078802558120932080102223e33cf2ea1251c03238537edc3a6f09422174ca2242205620500024810a009106308e8ce3cac09c831c044484128394600bcc716918004f08e8ce3cac86840c4128014640280ba01cc782918008e8ce3caa80486843c4114640280ba01cc7829180095183482000401150529e81090340088d5440998402201e) (.o 3 (.s 0x48100040) (.o 0 (.s 0x28294508d8cd401bc9c8900a90f4414c0065cad2b3e2a2589203300f26236334a0a51402a79d2f0e46931aeeed0438537edc826f0942497448400640a001e4c46c669414a2805500663470a6fdb904de128492e894400c8110040180aa8314f88d8cd3c9a00cc693d2e4613c2eeeb98c486d44b2005414a7c46c66a00c054879e4e402209006635d8bf63142a260802a0c53e236334f2700710120402a80331a4fd2dabc48a896200a8294fc8108d8cd3c9c0180aa00cc6bfff873b149e57129400fd44a2005418a7e00c0548002478a200a8294f88d8cd3c9c01c8044100aa00cc69736a4228896202c80c003c908d0cca8214480a4c58e14dfb71e9bc250915d0a480190120080201450529e11a19979298b27a5c8c2745ddd731880da854400a8214f08d0ccc0100a10ebc9480440cc5bb17ec624542b1005414a78468665e4a00a20240405262c9fa5b5788150a840150429e90111a19979280201498b7fff0e76253cae252801fa852400a8294f40100a100040e9440150429e11a19979280290088101498b2e6d484490a8409) (.s 0x50728c11d19c7958129004018910042209821c658d509a918248044b00208e8ce3cac02950a01cc7be1794b9228424a01890580640211e19d7802219832a22e614d5a5c72f53fa840fa954448000c44288f0cec033ca910cc1951067baeeb2e6a550802a1254423c33b00d200f2a0304431033064862d6fc602956200c02a00c4048188e8ce3ca0021104c12839460bb8d6a12c6a460828c144a0c541022801204238336006f2931c4f72f3d458adc8eb32aea3510a0c541022801204238336006f293024f72f3d458adc8eb32aea351004402a0a53f021200236334004f2680331a4f72f3d450adc8eb328ea251002a0c53f204401006236334f2680331a2946d2ffa253cae2529e3d294ffe505ea251802a0c53f228005006400236334f2680331a4ee61eb4487f4a7653cea259002a0c53f007101208a891428803228a0c53e236334004f2700680331a9e5712940273eddf5123f512880150629f803015200091e28802a0c53e236335201128004f2700680331af85e51244b1016040c0246620446c668009e4d414a2a630b9b4f9281a25892086003020046805414a7805200887640e2003888013880301e02920640013aa0a53c1070005414a7a00a20240d5102651005414a7a40e2015102641005414a7a0080508002074a200c818004009))))

theorem bpSzero0k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0  ≤  396922*((8*a+20*ρ-8*τ))+824624*(H)+367175*(y)-1024618*(τ)+237957*(ucQ76 2 τ)+1191790*(φ)+5679*(i)+22467*(m)-763068*((a%2))+6350769:=by
 have hL:=bpLzero0k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero0 s dv info lev)
 linarith only[hL]
theorem bpLzero0k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHzero1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 824624*H+3175376*a+5679*i+22467*m-763068*x0+237957*xC+367175*y+7938440*ρ-4199994*τ+1191790*φ+2779489:=by
 exact Int.not_lt.mp fun hn=>_LTb.goB H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 0 xC y ρ τ φ (2779490,[(0,824624),(1,3175376),(2,5679),(3,22467),(5,-763068),(15,237957),(16,367175),(17,7938440),(18,-4199994),(19,1191790)]) (by clear * - hn;simp only[_LTb.eR,_LTb.eL,_LTb.E];omega) (_LTb.h_bpLzero0k1 hh) (.o 6 (.o 9 (.k 8 0 (.k 1 2 (.s 0x403d0347483200c4382180) (.k 6 1 (.s 0x4098006080) (.k 10 1 (.s 0x258356f4900c60610856840002b33720f1026cc0021208809880058800893d1b48c84c10812a8090e04ac4003a400c6) (.o 6 (.k 12 2 (.s 0x208a41d40887980165e2644b06ade90c0cad005666c389e7d7880db384) (.k 8 (-1) (.s 0x970d6bd3412484c4518895b0004ce9c2800807a669490c40188d0330002266364f5705260810a57605b34521d1007ab004d06cdeb100a25243c2260a8c00af00ba68cb7cc00c0025deb1a6a44a20424c028d1630990d8bd5414486a0044884398a95d0164d096f1800d1041c13c86280911b002ce44f0320043208282602a5002211a2804541026002420106806401e99a50306000c8480040017a669490c40188d0832c0180011341b37ac82a0843172bc02e9a390f8803e58026a368f5a80512b22011505660057a05f3485bf600600130f5ad3722710214601468b184cc6c9eae0a6439002248220c58aec0b6688b7ac006880b020a0a087243580167627c1d00219040c13815a801110d94022a9a180c4830829221321b17aa3012ba20001b2e636b6611d78c10c0425a0a00b080070a02093d4b4bc8798004a202448019c041a0c83485412a014472400510098022615) (.s 0x4c06bdea20280a8a0242cc082e120500e242680e9a00990d8bd5414141000cd0840486a02c491e2c060759f80d8809214841331b27ab28301c9a30cf78c7a9d77d62f1eabd610102f56d332231001e5003194184c46c1ea4a0668000202d41c88c26a431012244eda000108b180849c12c852404510598012680960359b90a88009d12f1ae7a73062b701899e5fa1d8c592e5a23d3b4ac86980849440059800c621a))) (.s 0x960d5842483c40000bd228110f40a98195a4cd8ad9a00960d5c83c40044000bd241118795a4cd9b2c00c6))))) (.s 0x938d33cfc0e854956010ccb48120044398ac0)) (.o 7 (.s 0x48100040) (.o 0 (.o 4 (.s 0x48180040) (.o 0 (.s 0x40101105510009100) (.o 0 (.s 0x61655b20225034ef4100404532efffe1ced82795c4a5003f59248) (.o 0 (.s 0x5540144048180900) (.o 0 (.s 0x61655a25034f004044424f4120110332eec5fb1b01592c4) (.o 0 (.s 0x120240100404425034ef4055b32e4f4b918490bbbae63541b59248) (.o 0 (.s 0xc30aba4084a46a1e8600c08e66099e4774b13f6339c03acd241861570948d43d0c01811c824404cc1736a42c4cd4200986959481c010950d4bd101210a4c01290aeab5e686a128475a28882038090d88300212b1aa7a321598130e2b31c658d5287d6ac12418e004c4008f009869590950d4bd140f81210a482c41cc0065cad2b5e2b45880320b106048254352f4503e42930061a564cff35020b45880261a55e254353008f4520b301106048b97312b205a2840130d2af12a1a97a290588381f9800243e336e5902d14200c82c418120950d4bd118695940fcc02f178e604968a100640c8020100904a86a5e88abe6657f84f9f942eedb9520892b449003008048429201106254352f4455f3324edfdf8115a2840190380412a1a97a22af0249990cfb1d6a504bfc27cfc00e5688200640c0904a86a5e8a010abe6653cae252802d6b0a4e047eb441003008400048129204254352f4455f3325cc6d6cc1bad142009869578950d4bd14024804418124cc9736a42c8d1420480c820004019) (.s 0x25704040004a128354f4724510930261c5662b5600256354f4724500a40004a12b1093025602b5580225205300f4425435261a56404879d2f0e4d131aeeed0638537edcfa6f0942857688400640e001e884a86a4c34ac809120a66870a6fdb9f4de12850aed14400c819004020120950d4bd1157a414cd13d2e461282eeeb98d606d68a2004c34abc4a86a6010090851e8a40220d20a669d8bf63642b460802254352f4415900910120655e0489053342b45800261a55f206254352f45008048905334fffe1ced92795c4a5003f5a288018040240ac200142000261a55e254352f450092011060489053345cda90b2345880a61a565207002048254352f4490533478e270a57973aa5bd26ebf3958017ad146481c008121869590950d4bd12414cd0b9d94ed262d529bd57bafce560036b45180320604903e402254352f4261a5649053347c431f8498776e5bf001f5a2c80190088380102430d2b212a1a97a248299a5ce98e49ab31976bc968b20540640880200c08c4a46a1e84ab92066649e972309317775cc6ac36b35100261855c252351006046426f43201104903332ec5fb1b1159b04011291a87a10ab8038809022ae023481999159ac00130c2ae9021291a87a18030234819997fff0e76c53cae252801facd4400c01811855900099000130c2ae1291a87a18039008820234819992e6d485899ac40d)))))))) (.o 4 (.s 0x48180040) (.o 0 (.s 0x40101105510009100) (.o 0 (.s 0x55481c40020c0) (.o 0 (.s 0x5540144048182100) (.o 0 (.s 0x40e81105548190009140) (.o 0 (.s 0x401011055109481c4002180) (.o 0 (.s 0x40f9c04864410018950d4bd110a4c09869590e32c6a903eb460920a7002420047a07ce0243220800c4a86a5e88852604c34ac8719635481f5a3049053801210023c0303d209102004252350f4242730061856238cb1aa30facd6200c0f4824408010948d43d0909cc01861588e32c6a8c3eb35880270121910c006254353004f4530255e2bc73aa435a2849053801210023c0303e701219104254352006f4530261a56418db5ccc306d68b12414e00484008f00c0f9c04864410950d4801bd11869594c097369f218368b12414e00484008f00855c82440811900065260a510044a46a1e8607a41080008c24e214aba660cd6000c8244086500aab05110021572091000a3000600c08c2ac8004c8000c820004009) (.o 3 (.s 0x48200040) (.o 0 (.s 0x40181185590009900) (.o 0 (.s 0x55c82440028c0) (.o 0 (.s 0x55c01c4048202900) (.o 0 (.s 0x40f011855c8210009940) (.o 0 (.s 0x401811855909c8244002980) (.o 0 (.s 0x4109c0487240c500028960d5bd210b4c118795a0e32c6a983eb668920e70028200478e0244622c0220908184bc6b9e0a614c48adc30dde9a980fae5824809c00b88021e80890048388612e1ad7812059843112b60170d6b0de228370c10d2a01de0249120a2144b46b081260cc40ad405835ac378890dbb0413e9035801910005c04d04270121c90314025835600af4861e5693385cda7c880db3049073801410023c70122311704840c01025e35cf0462456f30a186ef4d4c07d72c12404e005c4010f404480241c430970d6bc098895b10280bcc206b586f1141b860869500ef0124890510a25a35862056a40802d3061ad61bc4486dd8209f481ac00c88002e0260182038090d88112b1aa0047a330e2b348399b2e6d3e4386d5824831c00988011e0190588081f0118002254352f4404903f20a40012855f10290533468c00060122024144a86a5e88abc80404d20a668389e7d7860da2c4010ac905880061800204840102920b102254352f4455e9053341fce9cdc31ad16200c828004005) (.o 1 (.s 0x48280040) (.o 0 (.s 0x4020120561000a100) (.o 0 (.s 0x56482c40030c0) (.o 0 (.s 0x5640244048283100) (.o 0 (.s 0x40f8120564829000a140) (.o 0 (.s 0x40201205610a482c4003180) (.o 0 (.s 0x82038090d88112b1aa0047a330e2b348399b2e6d3e4386d5824831c00988011e) (.o 0 (.s 0x2084e024392062804b06ac015e90c3cad2670b9b4f9101b660920e70028200478e0244622d60e0908740204bc6b9e08c48ade61430dde9a980fae5a24809c00b88021e80890048388612e1ad7813112b658221c0179840d6b0de228370d10d2a01de0249120a2144b46b0c40ad560486c05a60c35ac378890dbb4413e02788090612d1ac7a52b28229832727fac48add22440484c03ac090200b8318014602e026) (.k 17 1 (.s 0x208ce0244120628801c4b86b5e98862610c44ad8719635501f5c3449093801610023c70122511801304ab0843c26035ef0530c626570186ef4d4c87d74d12404e00604010f404c802414438978d73c0ac190ecc298915b80c06b586f1161b9688695010f0124a90310c25c35ab0443930862256c02e1ad61bc4506e1a209f013440c844032c010180b0298002e) (.o 5 (.s 0x4809c00788012d1ac8073809157a40270af2178829832b205bb0021e) (.o 0 (.k 7 3 (.s 0x4809c00a880) (.k 19 4 (.s 0x104605043070322130110825c35af4a62256c687af8870dc304) (.k 7 4 (.s 0x243a61002c8060204c86c5ea4c00ae8f1ff27a9c3e6bcd538fd78a20c0025643a09c8066204c86c5ea4ae806cd5e67f6840faf16208d100a801208082820209d3869155808a11331b27aa3162bb9850d6b0de23077ad100b4e1a45520e29d6008284cc6c9ea8ae2614b4acaf29d0fe74e6ea0f5841570951090594051c0c8c240444061803a6) (.o 0 (.s 0x4801c089080) (.o 0 (.s 0x105070522a90114e018266364f5443b31262c57638cb1aad0faf5a2414240485ac091080e0998d93d54c498b15dba5f862b1e8c6b92ec60fd7ac21a99a05e724ba24c0004dc6da044886634c68afc3d8e33206c1608705232001120c08b4705826e36cd02f3931a5784a63d3a50fa37d5020b4800268079c92d3811820066c05e16f01e43e70123ab07118228018780b82da038879e024ad60a22c4100064f84d86d42e20ad20100625a4a9eb40c0882630aec180d000c243e0412004d86d5eb4882630aecb985356921cbd4fea383ec05101ba682c3809194818ab1371b67ae01022198d2bc0db14ece4c36c160827036f024703240f5e06417444510131c57a0c2600d0922cc0ab4702510011e04419114408a8ce3d02090080312b21c26c36af5a01e44131863257c2ee35a8491b01a206698c880b82da038879a01e6a4ad80567e22c414019b1d93574809c00c88051e) (.s 0xc02b3d04e801125240016264362f0531056e1bcab5dc7337694a6dd78c222064460a940089c0784d46d1e1662cc60af5f7f5791c6bf60826c36a50606017705643eb01105248f0d3182c060080912b225020b0041a0401e7016b84a84d06ce038e1645a200241e1003487a628c5caf0d7cd00d19811684e0245e0aa28c0384d46d1e1662ca08d49e37f9127f519ea7852bf61026a36901e70123af0a05e16e43f1033165040bf600a3c26836701c70b22d100120f0801a43d3145026be60068c22c44510122005c26836701cf0843d3145721a4291dc69af94209a0d9c07340c894400483c200690f4c518b95e1af9a02a33c0b400c88033602c0b480c21c78090260159d8890e4801a3e2b2)))))) (.s 0x980d78153c034b487412a41201c4805210d4c315a82e9c00980d7c0501505910d3c0482201c484c315a82e98031f404858a40c9181490cb002cd0219000d9301acfc14200449c9095c0998d90063c3cc48a328d2b1e1cdb94b4106d7ac2220a4420a54008980744d06cde22628c5caf1f7f5791a6be60826a36850805e17505443cb01107246f133162bf60080512922301eb0041803e1c7016b84a88884c86c6030e0e452200239e1802c872620c54ae8d78d00d1980d67e0a100224e4840304cc6c9e1e624ae037956bb8f66ed294e3af5843022d01c048b414c5100689a0d9bc44c51419a93c6ff204fea33d4e8a57cc204d06ce038e02471e200b82d887a20a628ae417cc014788884c86c6030e0e452200239e1802c872620a04d78c00d1845a20243c0b44cc6ca035e1c876624ae0348523b8c35ea841331b280d68191188008f78700c21d9893162bb35eb405467816801810066c056167016436f0120ac02b391101a900347c56416301270122e90310e16601078e9a090e0244520628c0204bc6b9e0c866614c48adc719635521f5cb4412f1ae8093809177830290b12198849852b405cb0021e88490b82450022101812f1ae7839853122b77dfd5e441ae582404a40a01447483a8011000c858420412a1a6122))))))))))))))))))))))))))))) (.o 9 (.s 0x48100840) (.o 4 (.s 0x48100040) (.o 0 (.s 0x40085500210009100) (.o 0 (.s 0x55481440108c0) (.o 0 (.s 0x55400c4048110900) (.o 0 (.s 0x5500240ec8110009140) (.o 0 (.s 0x40085500210948144010980) (.o 0 (.s 0x103d207102252350f4200a42730055c3f6ab8dd12acd421861570948d43d0c0f002909c81c514c00792972c4166b100607a40e2044a46a1e8401484e600ab87ed571ba2559a840130c2ae1291a87a181e0052139038a29800f252e5882cd62008948558d4481c51400bd0cc01570029acd4000c0f481c408948d43d0cc0186158802979ecfb3441b59a840130c2b11291a87a19038a281e0059801d6fdd5702cd4200855c81c408029000652644510042ac01607a40c8004ca000c81c4086500aab221100215720710044300060082ac0148004c8000c818004009) (.o 3 (.s 0x948d4055bd0c01480451157002a40ccc99ac0) (.o 0 (.s 0x40105580290009900) (.o 0 (.s 0x55c81c40110c0) (.o 0 (.s 0x55c0144048191100) (.o 0 (.s 0x1291a88020ab0052137a19008a22ae481999159b00) (.o 0 (.s 0x55c911004010028948d43d0957240ccc93d2e461261b59ac4) (.o 0 (.s 0x104010e42a70121b148256354f473025602ef2769413ad5624829c00988011e82108821638090e8a512c1ab7a49812b117793b4a0dd6cb12418e00504008f1871580958d53d1c1000390ac82c524c00792972cc16ab100608021c8564162904ac6a9e8e600ac05de4ed28275aa840130e2b012b1aa7a38200072159058a49800f252e5982d56200c82c524010038958d53d1cc01580ab99425036bfe9086b54900270121d14b042406010258356f493025624cd6f5c4a8fd6cb12418e00504008f009871598958d53d1c82c52410003cc00eb7eeac016aa1006416202080086000843c104829000958d53d1958441241ccd8a7df6a12a6ab10060122024144ac6a9e8cac080805260470bcfb0a425aa840190588012b1aa7a32b08202020149810e279f5e9036aa100649080200801c4ac6a9e8cac120e66c57b4f3c950eeb08d281d6aa200641400200280986957c91c000950d4bd10032414cd13dcbcf564496e7b94fbad14400c8244040f808c00108681f90420012a1a97a22af88148299a14fbed4250d16200c01c404820950d4bd1157900809a414cd0713cfaf461b458803209100254352f4455f03e4020269053341c4f3ebd186d16200c919004008030950d4bd1157a414cd0af69e79281dd611a4fbad14400c820004005) (.o 1 (.s 0x950d48563d1401c804519578032414cd1a2c0) (.o 0 (.s 0x4018560031000a100) (.o 0 (.s 0x56482440118c0) (.o 0 (.s 0x56401c4048211900) (.o 0 (.s 0x12a1a98030ac0062147a29008a32af48299a15a300) (.o 0 (.s 0x564919004018030950d4bd1157a414cd13d2e461281b5a2c4) (.o 0 (.s 0x30d2af92380012a1a97a200648299a27b979eac892dcf729f75a288) (.o 0 (.s 0x2084e0243a2966088040204b06ade90ac471ef2149675b2c49063801410023c61c560256354f4704000e42b20b1493001e4a5cb305aac40112b1aa7a30ad8200072159058a49802b015aac00130e2b012b1aa7a38200072159058a49800f252e5982d562008958d5056c023d1c82cc045215800382d540008960d5bd20571c0487452c10cc095880402d9604831c00a08011e0130e2b312b1aa7a39058a48200079801d6fdd5802d54200856c921004020038958d53d1958241ccd93d2e4612a1b5aac40112b1aa8040ad0072157a39008a42b048399b15ab00010ad804880905242000215b20b10048300060102b401c8005480008958d5056bd1c02480452158003a41ccd9aac005) (.s 0x50021d08781512b1aa7a39228a49812b027bb6a500ad5620968d6403440857c933c000490bcc19591add600968d64034803d205780490bc534c19590add60008968d64034803d205780490bc40cc195902dd600cc03044a8110f1c0487c408a5c98e24839c00a88011e14612a)))))))))))))))))))))))))

theorem bpSzero0k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0  ≤  396922*((8*a+20*ρ-8*τ))+824624*(H)+367175*(y)-1024618*(τ)+237957*(ucQ76 2 τ)+1191790*(φ)+5679*(i)+22467*(m)-763068*((a%2))+2779489:=by
 have hL:=bpLzero0k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero1 s dv info lev)
 linarith only[hL]
theorem bpLzero0k2 (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ) (hh:bpHzero2 H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ) :
 0 ≤ 824624*H+3175376*a+5679*i+22467*m-763068*x0-38338*xA+237957*xC+367175*y+7938440*ρ-4199994*τ+1191790*φ:=by
 exact Int.not_lt.mp fun hn=>_LTb.goB H a i m t x0 x1 x2 x3 x4 0 0 0 0 xA xC y ρ τ φ (1,[(0,824624),(1,3175376),(2,5679),(3,22467),(5,-763068),(14,-38338),(15,237957),(16,367175),(17,7938440),(18,-4199994),(19,1191790)]) (by clear * - hn;simp only[_LTb.eR,_LTb.eL,_LTb.E];omega) (_LTb.h_bpLzero0k2 hh) (.o 6 (.s 0x8d0ccc033883ca00b100045483c429841514c61234011a19971079420081201608b9078853012a298c24680624232330e1ef2660120c10f10900a54240201331646d00868464661c3de4e044c08220a8405662e41a2008d8040880a90084548d4400218004621211819770e90588009379280429d20200898a0513003010869198800320008c23410502202a40614400464661c05e4e46820a250a7a014055002630146c0026e04641900223450a0011068894810004011) (.o 5 (.s 0x48100040) (.o 0 (.o 3 (.s 0x409042a0048808d8cd3820033ca9504c08adc8eb32cea558900e80013b206236334e08f2800c4193045402e72bfecb07d4ac1028a04821500240c46c669c10019e54a8263856e475996752ac409d40090398120200c11b19a7047952a02e636b6618b8acbf687752ac802214e81108440090211a19970300579429f98d15b91d6655d48b12044211002408468665c0c015e50a7e60456e4759957522c40220181008390011919870200479329e40198c15b91d6651d46b100426e410802014464661c09e4ca790066313cae2528a3d294ffe505ea35900213722800900a400232330e04f2653c8033181fd29d9453a8d820084dc02c404830a1000191411919870200479380529e40198c4f2b894a0139f6efa9b1fa8d4400c0280a84d900051000111919870209b90089400479380529e40198c236000223032ee02f2410453a02931501f20b10044b000426a40c80201046065dc05e48a766293cae252893d294ffe4c5ea25100320b00013401310623032ee02f2453b314686adf931512c40109a804880905132000213520b1002630006010050268800248000c828004009) (.o 2 (.s 0x48300040) (.o 0 (.s 0x41c0280a90005100) (.o 0 (.s 0x41c834400a0c0) (.o 0 (.s 0x41c02c404830a100) (.o 0 (.s 0x41c0800ac8310005140) (.o 0 (.s 0x10720840100a232330e02f2660e5433169e57129451e94a7ff282f51ac8) (.o 0 (.s 0x8491580111a19970279400520b9803082a2343509433a918208d0ccb81042483c4abca002c08905cc01841511a91a00088d0ccb81042483c4abca002c08905cc01841511a91a00088d0ccb81042483c4abca002c08905cc01841511a91a00088d0ccb81403042483c4a802bca4c01841510291800088d8cd3819c048c842c4b0033cac094c09849518295a04841c00c08011e0111a1997020849078950057943082a28119800523000108490520080611a19970279429f98c4f2b894a2cf4a53ff9517a91440084240880b4839000594001084806880907152000210920f1002a300042120180588002c8000c838004005) (.s 0x468665c0a019e5244c21225401482e600c20a88d48d0046c669c0e01de56450216258018832600c24a8cd4ad0021641a00a63880046c669c0de54c24a8d3cae2528c3cff0d4658debdb5a921fa956600c03842c8b2014c710000308d8cd381bca98495186d5aef518ea56880210b22d00531c40000c236334e06f2a6125469e57129460730fcf50e8f52b080108591680740298e11b19a7030067953092a33f6339c00a958200c09042c814c708d8cd3818033ca9849518af1b42f002b723accb3a956400c814c008d8cd3818033ca984951a2d9f6f51c6de298942925b9ee5242b723accb3a952800842c8310040388d8cd381bca984951a014c72795c4a5187a529ffcb0bd4ac200421645801a01c80046c669c0de54c24a8d00a6383fa53b28c752b4401085807880908162000322c236334e0600cf2b00e54080531c9e5712940273eddf50a3f52a880108590298120000c11b19a7037953092a345b3edea38b98dad9862e2b2fda1dd4ab300446c669c0c216402258019e5601cc24a8d00a63895a00080c0884248008d0ccb81002bca184151200cc68adc8eb32aea46080210920a40100c234332e04f2861054480331a9e57129459e94a7ff2a2f523080108491500580620011a1997027943082a240198d0fe94eca2dd48d100421201a20241c548000c8a88d0ccb81002bca40314fa00cc6a795c4a5009cfb77d420fd48a20042120180588002c800088d0ccb8104248044a802bca403184151200cc69234001))))))))) (.o 0 (.s 0x30329a11519470b78f8010119028809872e6d484e8fac4) (.s 0x90288011519470b78f80129a01198714b9ea480fa84)))))

theorem bpSzero0k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0  ≤  396922*((8*a+20*ρ-8*τ))+824624*(H)+367175*(y)-1024618*(τ)+237957*(ucQ76 2 τ)+1191790*(φ)+5679*(i)+22467*(m)-763068*((a%2))-38338*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bpLzero0k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero2 s dv info lev)
 linarith only[hL]
theorem bpLzero0k3 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:bpHzero3 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0 ≤ 824624*H+3175376*a+5679*i+22467*m-763068*x0+237957*xC+367175*y+7938440*ρ-4199994*τ+1191790*φ-393693:=by
 exact Int.not_lt.mp fun hn=>_LTb.goB H a i m t x0 x1 x2 x3 x4 0 0 0 0 0 xC y ρ τ φ (-393692,[(0,824624),(1,3175376),(2,5679),(3,22467),(5,-763068),(15,237957),(16,367175),(17,7938440),(18,-4199994),(19,1191790)]) (by clear * - hn;simp only[_LTb.eR,_LTb.eL,_LTb.E];omega) (_LTb.h_bpLzero0k3 hh) (.s 0x44063c21e029e3242c03884a236601204a1052ac0021e43661a00003844063de31204a10578da17920ef3dd6625d2aa200602a43661880003844063de31204a1172d7792429ef948734aa880108790d98680000e11018f78c48128415e3685e48d49f3b14294aa880111018f80a98690078c88d48128400e14aa800180990d98611018f78c48128400e15e3685e0037bcf3d8874aa480108790d98680011018f78c48128400e24b73dca25d2aa100422243480202803844063de31204a126189e97230920da5562008880c78444050071093c6480446a409424c30a5580008880c7bc6044405440486a409420074c30a556000c868880c7bc64052409420074c32795c4a5005ef3d7d440fd2a920042220280388004880008880c7bc6405480446a409420074c30aa8001)

theorem bpSzero0k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0  ≤  396922*((8*a+20*ρ-8*τ))+824624*(H)+367175*(y)-1024618*(τ)+237957*(ucQ76 2 τ)+1191790*(φ)+5679*(i)+22467*(m)-763068*((a%2))-393693:=by
 have hL:=bpLzero0k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero3 s dv info lev)
 linarith only[hL]
theorem bpLzero0k4 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHzero4 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0 ≤ 824624*H+3175376*a+5679*i+22467*m-763068*x0+237957*xC+367175*y+7938440*ρ-4199994*τ+1191790*φ:=by
 exact Int.not_lt.mp fun hn=>_LTb.goB H a i m t x0 x1 x2 x3 x4 x5 0 0 0 0 xC y ρ τ φ (1,[(0,824624),(1,3175376),(2,5679),(3,22467),(5,-763068),(15,237957),(16,367175),(17,7938440),(18,-4199994),(19,1191790)]) (by clear * - hn;simp only[_LTb.eR,_LTb.eL,_LTb.E];omega) (_LTb.h_bpLzero0k4 hh) (.o 4 (.o 3 (.s 0x101a22e32c101231120006f1e5389033120a1581204001000404846065e466200206011e40a7520a628d44b0046065e40e200206038011e40c14a8262489600230684c406480a4044487940026) (.o 0 (.s 0x40580784b9000c900) (.o 0 (.s 0x101a22e32c101231120006f1e5389033120a1580133201104203000404846065e466200206011e40a7520a628d44b0220240446065e038011e40c14a8262593a7ad061d512840460d09880c48090914087904026) (.o 0 (.s 0x4bc05c4048b07100) (.o 0 (.s 0x12f22d00003222a328f1b10253530c194bf7ac78fa84) (.o 0 (.s 0x7c0584b90cc8b44000980) (.o 0 (.s 0x4445c65820646224200de3ca71202624542b0240920028400134009c0483c4188c0cb8023c81829504c497369f244344b12408e00204008f480800400d0101211819791988008280479029d48198a3512c088090248198980e1181970047903052a064e9eb450a8962023481240050800260d) (.o 2 (.s 0x480447c0600108b0cabc714da40cc43e1794810284) (.o 0 (.s 0x40600804c1000d100) (.o 0 (.s 0x48044088b8cb3c7c0694e008a414c49e16ef640854248044840680188b8cb3c794e2414c4be1794890a8414a) (.o 0 (.s 0x4c40644048b87900) (.o 0 (.s 0x90f01080c20011619578e29b48198815b91de6083fa53b29a750288) (.o 0 (.s 0x13101920440022c32af1c5369033109e571294d1e94a7ff1e2f50288) (.o 0 (.s 0x40488008c0088b8cb3c794e2414c4861ae7b706ea150860853e22e32d201121002006f1e90531228dbd2d4e06542b1004c14a8046065e402206008011e4120e62851b7a5a9d0ca8962480440c0700208c0cbbc814ea41cc53e179491128414a09) (.o 0 (.s 0x2510120890730423032ef2053adfd77a8a4e2fee489a892440708c0cbc401c0c838488023c81829504c10a89800a31c0483c4840680188b8cb3c794e2414c4be1794890ac411e) (.s 0x1103226029020234332f0043d30853e1a4291dc31a91421c048500ac08c4388d8cd3c910fcc2950067baeeb286a55892027001620147804468666042401e4405027087a206610a7c148b0004c1ca88468664e0a42624de4520203801887a611b4adf969f15a91a2408240440c8288d0ccbc880310f4c21839510bb8d6a1266a460874c68c23032f01c701210f1e02413443880312930453a0a268063c02613690310121a232330f2243b30653c2df33f9c2ba8d6208d0cc9c0484c40849bc940800310f4c21839511a91a01c0485449c0800308d0ccbc914fa42cc63e1794a122c411e14611c19b38190b4058970957808120082209863092a435338011c19b9004058970957938120082209863092a4353340019003810b1000b2027001620087827204240120a2144ca01a504dc07bc0488240c420918013e0a6122)))))))))))))))) (.o 0 (.s 0x20a44203080006845c659e3ca72620fd8ce7066a150923112040002303622e32cf1e5389033129fe3b583150ac411201009880c48090911619578e29b9872e636b6608d40a10098c08a68454651e3602803e402206618b9b5213a3ea100446065e034c04218049002252411e40a82624544c02004002008e0cdbca40180b4c6940182852481440932c011d19c81201708088290979528198e153a8008091e4058980820060c22c23a338f2a10102402f23d11261454b31c4eb00478675e5820604c06247e228c00a9a63ca16040980c180045c41c8f8518031a70601680391d88148008f0830044c18c22236334f2660011100402b23910e5473184ab0046c669e4cc0022200880407a47221ca8e630958010d40800a10004f20144ac8d831c021214202211819779030108580020201b9198842a098922600232331203100108f2301c53c4060393140a358060410d235100084001184446845c659e3e03646004480426e208a71202624142c0004426603520242845c659e3ca72620b98dad983350a8402611211) (.s 0x131101890210521222e32cf1e5384000345cc6d6cc83a856208b8cb3c784148c44814e100008c0da40cc482858008940604c2404848110002680a90088111519478d29a00f98614b9ea470fa440180100080232330f2260210d01d23510a54240003931446c0200cc0421c04c80074a010908d0ccc81c40842bc940794f90000ecc582916040200a04e1000f10011230108680e88091a0528008c2342331290300523311423032ef2060a5404000365ad25eb4236898208c0cbbc840748c80910004e44194ea40cc502898008940684ca404850190002614211)))

theorem bpSzero0k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0  ≤  396922*((8*a+20*ρ-8*τ))+824624*(H)+367175*(y)-1024618*(τ)+237957*(ucQ76 2 τ)+1191790*(φ)+5679*(i)+22467*(m)-763068*((a%2))+0:=by
 have hL:=bpLzero0k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero4 s dv info lev)
 linarith only[hL]
theorem bpCzero0 {j:ℕ} (lev:j=0) :
 uAC676 ⟨396922,824624,0,367175,-1024618,237957,1191790⟩ bpRzero0 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=bpSzero0k0 s div info lev
  norm_num [bpRzero0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSzero0k1 s div info lev
  norm_num [bpRzero0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSzero0k2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bpRzero0,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bpSzero0k3 s div info lev
  norm_num [bpRzero0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSzero0k4 s div info lev
  norm_num [bpRzero0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEzero0 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:bpRzero0.total
  ((⟨396922,824624,0,367175,-1024618,237957,1191790⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRzero0
   4199997 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRzero0,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
-- BPROWS77 }
end ProximityPrize.SubmissionBinaryLower.ufn.J60
