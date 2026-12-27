import ProximityPrize.SubmissionBinaryLower.BandInterp70
import ProximityPrize.SubmissionBinaryLower.BandPrice70
import ProximityPrize.SubmissionBinaryLower.GridCore72
import ProximityPrize.SubmissionBinaryLower.GridInterp72
import ProximityPrize.SubmissionBinaryLower.GridReduce72
import ProximityPrize.SubmissionBinaryLower.GridFee72
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64Grid72
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open Band70 (Pick pad all_pick thin_chargeGrid72)
open B64TopBand70 (ones extra extra_card ones_count sum_int_sub enum_finset)

noncomputable def top {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
  if i∈thinTwos46 f then 14 else 912
theorem picked_total {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (hH:H≤42*q) :
   ((∑i,Fintype.card (Pick (pad 5179) (primaryDepth f i) 912 (top f i) (Band70.length71 5179 912 (top f i)) q T):ℕ):ℤ)-
     ((∑i,Fintype.card (Pick (pad 5179-f.k i) (primaryDepth f i-f.k i) 911 (top f i) (Band70.length71 5179 912 (top f i)-5) q (T-H)):ℕ):ℤ) ≤
   ((∑i,Fintype.card (Seeds (primaryDepth f i) 912 q T):ℕ):ℤ)-
     ((∑i,Fintype.card (Seeds (primaryDepth f i-f.k i) 911 q (T-H)):ℕ):ℤ) +
     ((thinTwos46 f).card:ℤ)*(204071*((T:ℤ)+1)+200000000000*q) := by
  have pt (i:I):
     (Fintype.card (Pick (pad 5179) (primaryDepth f i) 912 (top f i) (Band70.length71 5179 912 (top f i)) q T):ℤ)-
     Fintype.card (Pick (pad 5179-f.k i) (primaryDepth f i-f.k i) 911 (top f i) (Band70.length71 5179 912 (top f i)-5) q (T-H)) ≤
     (Fintype.card (Seeds (primaryDepth f i) 912 q T):ℤ)-
     Fintype.card (Seeds (primaryDepth f i-f.k i) 911 q (T-H)) +
     (if i∈thinTwos46 f then 204071*((T:ℤ)+1)+200000000000*q else 0) := by
    by_cases h:i∈thinTwos46 f
    · have hk:=(exc_site f i h).1
      have nr:i∉regular f:=fun a=>(Finset.mem_filter.mp a).2.2 (exc_site f i h).2.1
      have nt:i∉three f:=fun a=>(by decide:(2:ℕ)≠3) (hk.symm.trans (Finset.mem_filter.mp a).2)
      have em:primaryDepth f i=2582:=by simp[primaryDepth,nr,nt,h,extra]
      have et:top f i=14:=if_pos h
      rw[et,em,hk,if_pos h,Band70.length71,if_pos (by decide)]
      exact thin_chargeGrid72 q T H hH
    have lim:primaryDepth f i≤2582:=by
      by_cases h1:i∈ones f
      · rw[(marked_site f i h1).2.2.2.2.1]
      · simp only[primaryDepth,extra,Finset.mem_union,h,h1,or_self,ite_false]
        split_ifs <;> omega
    have et:top f i=912:=if_neg h
    rw[et,if_neg h,add_zero,Band70.length71,if_neg (by decide),all_pick _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
    have extra:Fintype.card (Pick (pad 5179-f.k i) (primaryDepth f i-f.k i) 911 912 6086 q (T-H))=
        Fintype.card (Seeds (primaryDepth f i-f.k i) 911 q (T-H)):=by
      refine Band70.same (Band70.picked _ _ _ _ _ _ _) (Band70.seeds _ _ _ _) ?_
      rintro ⟨⟨k,j,a,b⟩,i'⟩
      simp only[Band70.Cell,Band70.depth,Band70.chosen,Band70.within,B6402FilteredJets.localWeight,pad]
      omega
    rw[extra]
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
  rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul] at h
  simp only[sum_int_sub] at h
  exact h

end ProximityPrize.SubmissionBinaryLower.B64Grid72


set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64Grid72
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open Band70 (Pick pad all_pick thin_chargeGrid72)
open B64TopBand70 (ones extra extra_card ones_count sum_int_sub enum_finset)
theorem payment_of_affine_H41 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5660000) (n3:(three f).card≤89600)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79201)
  (H₀:K[X][X]) (hn:H₀≠0) (hgrid:∀i,H₀.eval (C (BinaryIRSProfile.domain i))≠0)
  (hsize:H₀.natDegree≤417126) (hcoeff:∀i,(H₀.coeff i).natDegree≤42*q) (hdiv:C H₀∣f.F.coeff 1)
  (small:(thinTwos46 f).card+count f.k 1≤33000) (room:count f.k 0+count f.k 1≤60000)
  (ev:exceptionalCount f+3*(three f).card≤268799)
  (hit:315300000000≤1000000*((f.WF:ℤ)-5242874)+2557000*(count f.k 0:ℤ)+1278000*(count f.k 1:ℤ)
     -1208000*(count f.k 3:ℤ)+262000*((thinTwos46 f).card:ℤ)+190000*((ones f).card:ℤ)
     +97000*(H₀.natDegree:ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+(2097152*(42*q)+300000000*q)):=by
 classical
 have hexc:(extra f).card≤33000:=by rw[extra_card];exact (Nat.add_le_add_left (ones_count f) _).trans small
 have ec':exceptionalCount f+3*count f.k 3≤268799:=ev
 have upper':f.WF≤5660000:=hi
 have lower':=window.lower
 have pass:=cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
   (exceptionalCount f) d.natDegree (thinTwos46 f).card (ones f).card H₀.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by clear * - lower';omega) (by clear * - ec';omega)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by exact_mod_cast room) (by clear * - upper';omega) hit
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=513344263*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) ((thinTwos46 f).card+(ones f).card):=by
  unfold weight;have hA:A=1477140:=rfl
  rw[hA,h3,extra_card,←Nat.cast_add];exact weight_affine (regular f).card _ _ _ _ _ part
 have roomS:1048575*5179≤weight f:=by
  have t:=pass.1;rw[← hW_eq,zero_mul,add_zero] at t; exact_mod_cast t
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477140:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*5174≤weight f-f.WF:=by
  have t:=pass.2.1;rw[← hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 let U:=T-16800*q
 have ht:21979*q≤T:=by unfold T;omega
 have hu:U=513327463*q:=by unfold U T;omega
 have hU:H≤U:=by omega
 have hE:(Fintype.card (Grid72.Slots H₀.natDegree q T):ℤ)=1054*200*(H₀.natDegree:ℤ)*(513322284*q+1):=by
  simp only [Grid72.Slots,Grid72.Extra,Fintype.card_prod,Fintype.card_fin]
  rw[show T-21979*q=513322284*q by unfold T;omega]
  push_cast
  ring
 have sr:q*5179≤U+1:=by rw[hu]; clear * - hq;omega
 have cr:q*5174≤U-H+1:=by rw[hu]; clear * - hq height;omega
 have lowG:(linearDimension 1048575 (weight f) 912 q U 5179 1:ℤ)≤
   2*(Fintype.card (TotalSlots wY (weight f) 912 q U 5179):ℤ):=by
  exact_mod_cast (linearDimension_bounds wY (weight f) 912 q U 5179 (by decide) roomS).1
 have highG:2*(Fintype.card (TotalSlots wY (weight f-f.WF) 911 q (U-H) 5174):ℤ)≤
   (linearDimension 1048575 (weight f-f.WF) 911 q (U-H) 5174 2:ℤ):=by
  exact_mod_cast (linearDimension_bounds wY (weight f-f.WF) 911 q (U-H) 5174 (by decide) roomC).2
 have se:(linearDimension 1048575 (weight f) 912 q U 5179 1:ℤ)=sourcePart q h (weight f) d.natDegree:=by
  rw[gate2_src_linear_eq _ _ _ roomS sr]
  unfold sourcePart; rw[hu]; push_cast; ring
 have ce:(linearDimension 1048575 (weight f-f.WF) 911 q (U-H) 5174 2:ℤ)=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[gate2_cof_linear_eq _ _ _ _ _ hWF_le hU roomC cr]
  unfold cofactorPart; rw[hu]; push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 912 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 911 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(912+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(911+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 912 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 911 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:(linearDimension 1048575 (weight f-f.WF) 911 q (U-H) 5174 2:ℤ) +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((ones f).card:ℤ)*(2620198*((T:ℤ)+912*H+1)) +
    ((regular f).card:ℤ)*((feeRows 1822 912 84 5179)*((T:ℤ)+912*H+1)-1607612678*q)+
    ((thinTwos46 f).card:ℤ)*(204071*((T:ℤ)+1)+200000000000*q+724152*((T:ℤ)+1)+6183698508*H)) <
   (linearDimension 1048575 (weight f) 912 q U 5179 1:ℤ)+2*(Fintype.card (Grid72.Slots H₀.natDegree q T):ℤ):=by
  rw[se,ce,hE,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.TightTests 1822 912 84 5179 q (T+912*H)):ℤ) =
   (feeRows 1822 912 84 5179:ℤ)*((T:ℤ)+912*H+1)-1607612678*q:=by
  have hc:q*(5179+4*912)≤T+912*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=B6402RegularSystem.card_tight_tests 1822 912 84 5179 q (T+912*H) (by decide) (by decide) hc
  have tm:B6402RegularSystem.tightRegJSum6 1822 912 84 5179=9645676068:=by decide
  rw[tm] at ct
  generalize Fintype.card (B6402RegularSystem.TightTests 1822 912 84 5179 q (T+912*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have rone:(Fintype.card (ShiftBound71.OneTests 2582 912 844 5179 (T+912*H)):ℤ) =
    2620198*((T:ℤ)+912*H+1):=by
  rw [ShiftBound71.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=tail_debt f T H hT
 have totalRows:=picked_total f T H height
 have num_surp:
   (∑ i,Fintype.card (Pick (pad 5179) (primaryDepth f i) 912 (top f i) (Band70.length71 5179 912 (top f i)) q T)) +
    ((regular f).card*Fintype.card (B6402RegularSystem.TightTests 1822 912 84 5179 q (T+912*H)) +
      (ones f).card*Fintype.card (ShiftBound71.OneTests 2582 912 844 5179 (T+912*H))) +
    Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 14 5179 T H (fun _=> 844)) +
    Fintype.card (TotalSlots wY (weight f-f.WF) 911 q (U-H) 5174) <
   Fintype.card (TotalSlots wY (weight f) 912 q U 5179) + Fintype.card (Grid72.Slots H₀.natDegree q T) +
    (∑ i,Fintype.card (Pick (pad 5179-f.k i) (primaryDepth f i-f.k i) 911 (top f i) (Band70.length71 5179 912 (top f i)-5) q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 14 5179 T H (fun _=> 844) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,rone];push_cast at budget td totalRows ⊢;linarith only[lowG,highG,budget,td,totalRows]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 let e:↥(thinTwos46 f)→I:=Subtype.val
 have emem (i:↥(thinTwos46 f)):e i∈thinTwos46 f:=i.property
 have eonto (i:I) (hi:i∈thinTwos46 f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(thinTwos46 f)):∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 1 H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  exact thin_fibre46 f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 obtain ⟨o,omem,oonto⟩:=enum_finset (ones f)
 have onefacts (j:Fin (ones f).card):=marked_site f (o j) (omem j)
 let hybrid:Fin (regular f).card ⊕ Fin (ones f).card → I:=Sum.elim r o
 let layer:Fin (regular f).card ⊕ Fin (ones f).card → ℕ:=Sum.elim (fun _=>84) (fun _=>844)
 have num_full:
   (∑ i,Fintype.card (Pick (pad 5179) (primaryDepth f i) 912 (top f i) (Band70.length71 5179 912 (top f i)) q T)) +
    (∑ j,Fintype.card (ShiftBound71.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 912 (layer j) 5179 q (T+912*H))) +
    Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 14 5179 T H (fun _=> 844)) +
    Fintype.card (TotalSlots wY (weight f-wdeg wY f.F) 911 q (U-mixed q f.F) 5174) <
   Fintype.card (TotalSlots wY (weight f) 912 q U 5179) + Fintype.card (Grid72.Slots H₀.natDegree q T) +
    (∑ i,Fintype.card (Pick (pad 5179-f.k i) (primaryDepth f i-f.k i) 911 (top f i) (Band70.length71 5179 912 (top f i)-5) q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 14 5179 T H (fun _=> 844) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (ShiftBound71.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 912 (layer j) 5179 q (T+912*H))) =
     (regular f).card*Fintype.card (B6402RegularSystem.TightTests 1822 912 84 5179 q (T+912*H))+(ones f).card*Fintype.card (ShiftBound71.OneTests 2582 912 844 5179 (T+912*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (· + ·)
   · have hh (j:Fin (regular f).card):f.k (hybrid (.inl j))=2:=(facts j).1
     have pp (j:Fin (regular f).card):primaryDepth f (hybrid (.inl j))=1822:=(facts j).2.2.1
     simp only [hh,pp,ShiftBound71.sites_two,layer,Sum.elim_inl,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   · have hh (j:Fin (ones f).card):f.k (hybrid (.inr j))=1:=(onefacts j).1
     have pp (j:Fin (ones f).card):primaryDepth f (hybrid (.inr j))=2582:=(onefacts j).2.2.2.2.1
     simp only [hh,pp,ShiftBound71.sites_one,layer,Sum.elim_inr,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (TotalSlots wY (weight f-wdeg wY f.F) 911 q (U-mixed q f.F) 5174) =
    Fintype.card (TotalSlots wY (weight f-f.WF) 911 q (U-H) 5174):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,hybrid j=i∧layer j=84:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨.inl j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,hybrid j=i∧layer j=missDepth f i)∨(∃ j,e j=i∧844=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈thinTwos46 f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  ·obtain ⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(marked_site f i ho).2.2.2.2.2.symm⟩
  ·simp[missDepth,hr,he,ho,extra] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have grid:=Grid72.gridSpace BinaryIRSProfile.domain BinaryIRSProfile.card_index f.F H₀ hn hgrid hcoeff hdiv
   f.slope f.irreducible f.invariant f.lifted roomS ht (f.fw.le.trans hi) height
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic).le
 obtain ⟨Q,E,proper,qcap,ec,sc,wt0,ordQ,capQ⟩:=B6407MixedTotal.clearedGridBand72
  (J:=5179) (JB:=5179) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) hybrid e (regular f) 84 f.k (primaryDepth f) (missDepth f)
  layer (fun _=> 844) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) (by
   rintro (j|j)
   ·exact Or.inl (facts j).1
   ·exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro (j|j);exact (facts j).2.1;exact (onefacts j).2.1)
  L (fun _=>1) (fun _=> by decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1)
  14 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=912:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(depth_le f i).trans (by decide)) (fun i=>by decide) grid num_full
 have rcard:(regular f).card+(ones f).card≤2097152:=by
  have:=ones_count f;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q)+300000000*q:=ec.trans (Nat.add_le_add_right (Nat.mul_le_mul rcard height) _)
 have wt:=wt0.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 400 hsize) _) _)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤513382567*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge: (extra f).card≤33000 ∧ (three f).card≤89600:=⟨hexc,n3⟩
 have qw:weightedSupportDegree Q wY≤9623641552:=cleaned_weight hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (evalZContact f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold B6407Table4Common.KerD45Data.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[B6407HybridP64.eval_linePow,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (uniform_load f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(1738:ℤ)*((Az z).card-(A:ℤ))≤294784800:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 1738 8831 (513382567*q) 9623641552 294784800
   (priceWitness q) (priced q hq) proper (qcap.trans (by decide)) upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost

end ProximityPrize.SubmissionBinaryLower.B64Grid72
