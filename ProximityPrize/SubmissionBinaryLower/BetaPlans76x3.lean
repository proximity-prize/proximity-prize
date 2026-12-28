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
    2*count f.k 3-236160+2*exceptionalCount f:=by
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
 have manyZ:(1476820:ℤ)≤Az.card:=by exact_mod_cast many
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
 (f:Model u₀ u₁ q) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5667430)
 (height:mixed q f.F≤42*q) (cap:∀ i,f.k i≤3)
 (ev38:exceptionalCount f+3*(three f).card≤282504)
 (ones:count f.k 1≤262535)
 (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (S:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset I)
 (native:∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
 (gap:∀ z∈S,G_val f.WF f.k (Az z)<81301)
:
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:ℤ:=count f.k 0
 let n₁:ℤ:=count f.k 1
 let n₃:ℤ:=count f.k 3
 let E:ℤ:=exceptionalCount f
 let F:ℤ:=(uhD f).card
 let r₄:ℤ:=(uh6 f).card
 let tau:ℤ:=den.natDegree
 let gapMax:=t+4*n₀+2*n₁-2*n₃-236160
 (noPay:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999) →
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
 (hiGap:30000<gapMax) →
 FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 intro t n₀ n₁ n₃ E F r₄ tau gapMax noPay geo sites markCount fourthCount bound tiltBound denBound hiGap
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
  have manyZ:(1476820:ℤ)≤(Az z).card:=by exact_mod_cast many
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
 ·have oldNo:1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau≤284084999999:=by
   linarith only[noPay]
  have oldGeo:2097176+E+16*n₃≤8*t+12*n₀+7*n₁:=by linarith only[geo]
  have oldInvoice:3999926*262144+10000000+1003588*tau≤4000146*t+
    6251389*n₀+3014636*n₁-3936928*n₃+56791*F+224671*r₄-383376*E:=by linarith only[oldBound]
  have pass:uADfMid76.AffinePassFor f den.natDegree false:=
    uADfMid76.paidMid76 q hq hn0 hn1 hn3 hE hf hr hr_le hfhi markCount
      oldNo (by clear * - mid;dsimp [gapMax] at mid; omega) oldGeo oldInvoice
  exact uADfMid76.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>(realGap z hz).trans_lt (by clear * - mid;omega))
    (uADfMid76.uzX hq f wfLo height cap den red pass)
 by_cases sel1:45000≤E
 ·have pass:uADfFourstronghigh076.AffinePassFor f den.natDegree false:=
   uADfFourstronghigh076.paidExceptional76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay geo hn0 hn1 hn3 hf hr (by clear * - sel1; omega) bound
  exact uADfFourstronghigh076.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native gap (uADfFourstronghigh076.uzX hq f wfLo height cap den red pass)
 by_cases sel2:81300≤gapMax
 ·have pass:uADfFourstronghigh076.AffinePassFor f den.natDegree false:=
   uADfFourstronghigh076.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay markCount (by clear * - sel2 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hE hf hr htau0 bound tiltBound
  exact uADfFourstronghigh076.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native gap (uADfFourstronghigh076.uzX hq f wfLo height cap den red pass)
 by_cases sel3:gapMax≤58000 ∧ tau≤75000
 ·have pass:uADfFour1076.AffinePassFor f den.natDegree false:=
   uADfFour1076.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay (by clear * - sel3 mid; dsimp only [gapMax] at *; omega) sites (by clear * - sel3 mid; dsimp only [gapMax] at *; omega) (by clear * - sel3; omega) hn0 hn1 hn3 hE hf hr oldBound tiltBound
  exact uADfFour1076.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>(realGap z hz).trans_lt (by clear * - sel1 sel3;omega)) (uADfFour1076.uzX hq f wfLo height cap den red pass)
 by_cases sel4:gapMax≤58000 ∧ 75000≤tau
 ·have pass:uADfFour1176.AffinePassFor f den.natDegree false:=
   uADfFour1176.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay (by clear * - sel4 mid; dsimp only [gapMax] at *; omega) markCount (by clear * - sel4 mid; dsimp only [gapMax] at *; omega) (by clear * - sel4; omega) hn0 hn1 hn3 hE oldBound tiltBound
  exact uADfFour1176.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>(realGap z hz).trans_lt (by clear * - sel1 sel4;omega)) (uADfFour1176.uzX hq f wfLo height cap den red pass)
 by_cases sel5:58000≤gapMax ∧ gapMax≤65000 ∧ E≤8000
 ·have pass:uADfFourstrongdenrefund076.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund076.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le noPay markCount (by clear * - sel5 mid; dsimp only [gapMax] at *; omega) (by clear * - sel5 mid; dsimp only [gapMax] at *; omega) hn0 hn1 hn3 hE hr (by clear * - sel1 sel5;omega) bound tiltBound denBound
  exact uADfFourstrongdenrefund076.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>creditAt (width:=2834) (depth:=133) (limit:=65000) (eMax:=8000) (by decide) (by decide) (by clear * - sel1 sel5;omega) (by clear * - sel1 sel5;omega) z hz) (uADfFourstrongdenrefund076.uzX hq f wfLo height cap den red pass)
 by_cases sel6:58000≤gapMax ∧ gapMax≤65000 ∧ 8000≤E
 ·have pass:uADfFourstrongdenrefund176.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund176.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay (by clear * - sel6 mid; dsimp only [gapMax] at *; omega) (by clear * - sel6 mid; dsimp only [gapMax] at *; omega) hn0 hn1 hn3 hr (by clear * - sel6; omega) (by clear * - sel1 sel6;omega) bound tiltBound denBound
  exact uADfFourstrongdenrefund176.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>creditAt (width:=2718) (depth:=79) (limit:=65000) (eMax:=45000) (by decide) (by decide) (by clear * - sel1 sel6;omega) (by clear * - sel1 sel6;omega) z hz) (uADfFourstrongdenrefund176.uzX hq f wfLo height cap den red pass)
 by_cases sel7:65000≤gapMax ∧ gapMax≤73000 ∧ E≤8000
 ·have pass:uADfFourstrongdenrefund376.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund376.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le noPay markCount (by clear * - sel7 mid; dsimp only [gapMax] at *; omega) (by clear * - sel7 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hE hf hr (by clear * - sel1 sel7;omega) bound tiltBound denBound
  exact uADfFourstrongdenrefund376.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>creditAt (width:=2740) (depth:=133) (limit:=73000) (eMax:=8000) (by decide) (by decide) (by clear * - sel1 sel7;omega) (by clear * - sel1 sel7;omega) z hz) (uADfFourstrongdenrefund376.uzX hq f wfLo height cap den red pass)
 by_cases sel8:65000≤gapMax ∧ gapMax≤73000 ∧ 8000≤E
 ·have pass:uADfFourstrongdenrefund476.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund476.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay markCount (by clear * - sel8 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hf hr (by clear * - sel8; omega) bound tiltBound denBound
  exact uADfFourstrongdenrefund476.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>creditAt (width:=2690) (depth:=111) (limit:=73000) (eMax:=45000) (by decide) (by decide) (by clear * - sel1 sel8;omega) (by clear * - sel1 sel8;omega) z hz) (uADfFourstrongdenrefund476.uzX hq f wfLo height cap den red pass)
 by_cases sel9:73000≤gapMax ∧ gapMax≤81300 ∧ E≤8000
 ·have pass:uADfFourstrongdenrefund676.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund676.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le noPay markCount (by clear * - sel9 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hE hf hr (by clear * - sel1 sel9;omega) bound tiltBound denBound
  exact uADfFourstrongdenrefund676.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>creditAt (width:=2636) (depth:=116) (limit:=81300) (eMax:=8000) (by decide) (by decide) (by clear * - sel1 sel9;omega) (by clear * - sel1 sel9;omega) z hz) (uADfFourstrongdenrefund676.uzX hq f wfLo height cap den red pass)
 by_cases sel10:73000≤gapMax ∧ gapMax≤81300 ∧ 8000≤E
 ·have pass:uADfFourstrongdenrefund776.AffinePassFor f den.natDegree false:=
   uADfFourstrongdenrefund776.paidCell76 (t:=t) (n₀:=n₀) (n₁:=n₁) (n₃:=n₃) (E:=E) (f:=F) (r₄:=r₄) (tau:=tau) q hq
    hr_le hfhi noPay markCount (by clear * - sel10 mid; dsimp only [gapMax] at *; omega) hn0 hn3 hf hr (by clear * - sel10; omega) bound tiltBound denBound
  exact uADfFourstrongdenrefund776.uzB hq f wfLo wfHi height den red cap ev38 ones
    S P Az native (fun z hz=>creditAt (width:=2740) (depth:=107) (limit:=81300) (eMax:=45000) (by decide) (by decide) (by clear * - sel1 sel10;omega) (by clear * - sel1 sel10;omega) z hz) (uADfFourstrongdenrefund776.uzX hq f wfLo height cap den red pass)
 exfalso
 clear * - mid sel1 sel2 sel3 sel4 sel5 sel6 sel7 sel8 sel9 sel10
 omega

end ProximityPrize.SubmissionBinaryLower.ufn
