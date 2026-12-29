import ProximityPrize.SubmissionBinaryLower.BetaPlans76x2
set_option Elab.async false
set_option linter.all false
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ucZ ucV ucK ubY ubQ
open ucg ucb udR uby ucu
open udD (G_val)
open udj (three)
open scoped Classical
local notation "Fld" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
private noncomputable def wv3 (D:ubN):Finset I:=
 Finset.univ.filter fun i=>D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0
theorem zrX {u₀ u₁:I->Fld} {q:ℕ} {f:Model u₀ u₁ q}
 {z:Fld} {P:Fld[X]} {Az:Finset I} (d:NativeAt f z P Az)
 (cap:∀ i,f.k i<=3) (many:ubx.A<=Az.card):
 G_val f.WF f.k Az+2*((uhD f).card:ℤ)-2*((Az∩uhD f).card:ℤ)<=(f.WF:ℤ)-5242874+4*count f.k 0+2*count f.k 1-
  2*count f.k 3-235920+2*exceptionalCount f:=by
 let oneSites:=Finset.univ.filter (fun i:I=>f.k i=1)
 have miss:(uhD f \ Az)⊆wv3 d.D ∪ (oneSites \ Az):=by
  intro i hi
  obtain ⟨hm,ho⟩:=Finset.mem_sdiff.mp hi
  rcases Finset.mem_union.mp (u2y hm) with h|h
  ·have row:=ukj.mp h
   exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    d.orders.symm ▸ row.1,(d.slopeFibre i).mpr row.2.1⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp h).1⟩,ho⟩)
 have cnt:((uhD f \ Az).card:ℤ)<=exceptionalCount f+(oneSites \ Az).card:=by
  have a:(uhD f \ Az).card<=(wv3 d.D).card+(oneSites \ Az).card:=
   (Finset.card_le_card miss).trans (Finset.card_union_le _ _)
  change (uhD f \ Az).card<=nativeExceptional d.D+(oneSites \ Az).card at a
  rw[<-ucu.uss d] at a
  exact_mod_cast a
 have oneFit:oneSites∩Az=Az.filter (fun i=>f.k i=1):=by
  ext i
  simp only[oneSites,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_comm
 have first:=Finset.card_sdiff_add_card_inter (uhD f) Az
 rw[Finset.inter_comm (uhD f) Az] at first
 have next:=Finset.card_sdiff_add_card_inter oneSites Az
 rw[oneFit] at next
 change (oneSites \ Az).card+(Az.filter (fun i=>f.k i=1)).card=count f.k 1 at next
 have firstZ:((uhD f \ Az).card:ℤ)+(Az∩uhD f).card=(uhD f).card:=by exact_mod_cast first
 have nextZ:((oneSites \ Az).card:ℤ)+(Az.filter (fun i=>f.k i=1)).card=count f.k 1:=by exact_mod_cast next
 have split (i:I):
  2*(f.k i:ℤ)-1=3-(if f.k i=0 then 4 else 0)-
   (if f.k i=1 then 2 else 0)+(if f.k i=3 then 2 else 0):=by
  have hi:=cap i
  interval_cases f.k i<;>decide
 have forced:=uADf.upI d
 have one (k:ℕ):(Az.filter (fun i=>f.k i=k)).card<=count f.k k:=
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
 have manyZ:(1476740:ℤ)<=Az.card:=by exact_mod_cast many
 have h0:((Az.filter (fun i=>f.k i=0)).card:ℤ)<=count f.k 0:=by exact_mod_cast one 0
 have h1:((Az.filter (fun i=>f.k i=1)).card:ℤ)<=count f.k 1:=by exact_mod_cast one 1
 linarith only[manyZ,h0,cnt,firstZ,nextZ]
theorem zbT {G miss cap joint width depth:ℤ}
 (hG:G<=cap) (joined:G+2*miss<=joint) (hd:0<=depth) (hw:depth<=width):
 width*G+2*depth*miss<=(width-depth)*cap+depth*joint:=by
 calc
  width*G+2*depth*miss=(width-depth)*G+depth*(G+2*miss):=by ring
  _<=(width-depth)*cap+depth*joint:=
   add_le_add (mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr hw))
    (mul_le_mul_of_nonneg_left joined hd)
end ProximityPrize.SubmissionBinaryLower.ufn
