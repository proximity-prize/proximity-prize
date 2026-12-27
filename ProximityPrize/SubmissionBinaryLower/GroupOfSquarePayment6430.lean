import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.BandPrice70
import ProximityPrize.SubmissionBinaryLower.TopBand70Core
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
import ProximityPrize.SubmissionBinaryLower.SharpThin69Core
import ProximityPrize.SubmissionBinaryLower.ThinGraded69
import ProximityPrize.SubmissionBinaryLower.FlatSquare69Core
import ProximityPrize.SubmissionBinaryLower.SquareLarge67
import ProximityPrize.SubmissionBinaryLower.PureBudget65
import ProximityPrize.SubmissionBinaryLower.CrossExtra65
import ProximityPrize.SubmissionBinaryLower.CrossEighth64
import ProximityPrize.SubmissionBinaryLower.CrossResidue64
import ProximityPrize.SubmissionBinaryLower.CrossLo63
import ProximityPrize.SubmissionBinaryLower.CrossMu63
import ProximityPrize.SubmissionBinaryLower.CrossPb63
import ProximityPrize.SubmissionBinaryLower.CrossNq63
import ProximityPrize.SubmissionBinaryLower.CrossNr63
import ProximityPrize.SubmissionBinaryLower.BetaClose62
import ProximityPrize.SubmissionBinaryLower.TightPolar51
import ProximityPrize.SubmissionBinaryLower.SquarePlaces6430
import ProximityPrize.SubmissionBinaryLower.SquarePure64
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
import ProximityPrize.SubmissionBinaryLower.PlainPayer49
import ProximityPrize.SubmissionBinaryLower.EvenPayer61
set_option Elab.async false
set_option linter.all false

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64TopBand70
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
open Band70 (Pick pad all_pick thin_charge)

noncomputable def top {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
  if i∈thinTwos46 f then 952 else 4352
theorem picked_total {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (hH:H≤42*q) :
   ((∑i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (Band70.length71 25371 4352 (top f i)) q T):ℕ):ℤ)-
     ((∑i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (Band70.length71 25371 4352 (top f i)-5) q (T-H)):ℕ):ℤ) ≤
   ((∑i,Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℕ):ℤ)-
     ((∑i,Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):ℕ):ℤ) +
     ((thinTwos46 f).card:ℤ)*(3052350*((T:ℤ)+1)+5000000000000*q) := by
  have pt (i:I):
     (Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (Band70.length71 25371 4352 (top f i)) q T):ℤ)-
     Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (Band70.length71 25371 4352 (top f i)-5) q (T-H)) ≤
     (Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℤ)-
     Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)) +
     (if i∈thinTwos46 f then 3052350*((T:ℤ)+1)+5000000000000*q else 0) := by
    by_cases h:i∈thinTwos46 f
    · have hk:=(exc_site f i h).1
      have nr:i∉regular f:=fun a=>(Finset.mem_filter.mp a).2.2 (exc_site f i h).2.1
      have nt:i∉three f:=fun a=>(by decide:(2:ℕ)≠3) (hk.symm.trans (Finset.mem_filter.mp a).2)
      have em:primaryDepth f i=12162:=by simp[primaryDepth,nr,nt,h,extra]
      have et:top f i=952:=if_pos h
      rw[et,em,hk,if_pos h,Band70.length71,if_pos (by decide)]
      exact thin_charge q T H hH
    have lim:primaryDepth f i≤12200:=by
      by_cases h1:i∈ones f
      · rw[(marked_site f i h1).2.2.2.2.1];decide
      · simp only[primaryDepth,extra,Finset.mem_union,h,h1,or_self,ite_false]
        split_ifs <;> omega
    have et:top f i=4352:=if_neg h
    rw[et,if_neg h,add_zero,Band70.length71,if_neg (by decide),all_pick _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
    have extra:Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 4352 29718 q (T-H))=
        Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):=by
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

end ProximityPrize.SubmissionBinaryLower.B64TopBand70


set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64TopBand70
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
open Band70 (Pick pad all_pick thin_charge)
theorem payment_of_affine_H41 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5661500) (n3:(three f).card≤89563)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79501)
  (hexc:(extra f).card≤35000)
  (hE:K[X][X]) (gate:Outer72.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree≤418626) (safe:∀z∈S,Outer72.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:AffinePassH41 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (thinTwos46 f).card (ones f).card (pureFive72 f).card hE.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=205765654*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have oldW:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) ((thinTwos46 f).card+(ones f).card):=by
  unfold weight;have hA:A=1477140:=rfl
  rw[hA,h3,extra_card,←Nat.cast_add];exact weight_affine (regular f).card _ _ _ _ _ part
 let W:=weight f+320*hE.natDegree
 have hW_eq:(W:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)
    ((thinTwos46 f).card+(ones f).card)+320*hE.natDegree:=by
  unfold W;push_cast;rw[oldW]
 have roomS:1048575*25371≤W:=by
  have t:=pass.1;rw[← hW_eq,zero_mul,add_zero] at t; exact_mod_cast t
 have hWF_le:f.WF≤W:=by
  clear * - roomS hi;omega
 have roomC:1048575*25366≤W-f.WF:=by
  have t:=pass.2.1;rw[← hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 have sr:q*25371≤T+1:=by dsimp only [T]; clear * - hq;omega
 have cr:q*25366≤T-H+1:=by dsimp only [T]; clear * - hq height;omega
 have lowG:(linearDimension 1048575 (W) 4352 q T 25371 1:ℤ)≤
   2*(Fintype.card (TotalSlots wY (W) 4352 q T 25371):ℤ):=by
  exact_mod_cast (linearDimension_bounds wY (W) 4352 q T 25371 (by decide) roomS).1
 have highG:2*(Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366):ℤ)≤
   (linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ):=by
  exact_mod_cast (linearDimension_bounds wY (W-f.WF) 4351 q (T-H) 25366 (by decide) roomC).2
 have se:(linearDimension 1048575 (W) 4352 q T 25371 1:ℤ)=sourcePart q h (W) d.natDegree:=by
  rw[gate2_src_linear_eq _ _ _ roomS sr]
  unfold sourcePart T; push_cast; ring
 have ce:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ)=cofactorPart q H h (W) f.WF d.natDegree:=by
  rw[gate2_cof_linear_eq _ _ _ _ _ hWF_le hT roomC cr]
  unfold cofactorPart T; push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(4352+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(4351+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 4352 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 4351 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ) +
   2*outerCost q hE.natDegree +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((ones f).card:ℤ)*(55531680*((T:ℤ)+4352*H+1)) +
    ((regular f).card:ℤ)*((feeRows 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q)+
    ((thinTwos46 f).card:ℤ)*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H) - ((pureFive72 f).card:ℤ)*16780800*((T:ℤ)+1)) <
   (linearDimension 1048575 (W) 4352 q T 25371 1:ℤ):=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.TightTests 8892 4352 378 25371 q (T+4352*H)):ℤ) =
   (feeRows 8892 4352 378 25371:ℤ)*((T:ℤ)+4352*H+1)-170492002317*q:=by
  have hc:q*(25371+4*4352)≤T+4352*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=B6402RegularSystem.card_tight_tests 8892 4352 378 25371 q (T+4352*H) (by decide) (by decide) hc
  have tm:B6402RegularSystem.tightRegJSum6 8892 4352 378 25371=1022952013902:=by decide
  rw[tm] at ct
  generalize Fintype.card (B6402RegularSystem.TightTests 8892 4352 378 25371 q (T+4352*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have rone:(Fintype.card (ShiftBound71.OneTests 12162 4352 3648 25371 (T+4352*H)):ℤ) =
    55531680*((T:ℤ)+4352*H+1):=by
  rw [ShiftBound71.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=tail_debt f (pureFive72 f) (pure_sub72 f) T H hT
 have totalRows:=picked_total f T H height
 have nr:Module.finrank K (Outer72.Batch hE 4352 160 19500000000 (206831068*q+1) H)≤
   4672*5*(160*hE.natDegree*(206831068*q+1)+19500000000*(320*(42*q))):=by
  exact (Outer72.batch_rank gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 320 height)) _))
 have nrI:(Module.finrank K (Outer72.Batch hE 4352 160 19500000000 (206831068*q+1) H):ℤ)≤outerCost q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold outerCost;push_cast at p;linarith only[p]
 have num_surp:
   (∑ i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (Band70.length71 25371 4352 (top f i)) q T)) +
    ((regular f).card*Fintype.card (B6402RegularSystem.TightTests 8892 4352 378 25371 q (T+4352*H)) +
      (ones f).card*Fintype.card (ShiftBound71.OneTests 12162 4352 3648 25371 (T+4352*H))) +
    Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 952 25371 T H (fun _=> 3648)) +
    Module.finrank K (Outer72.Batch hE 4352 160 19500000000 (206831068*q+1) H)+
    Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366) <
   Fintype.card (TotalSlots wY (W) 4352 q T 25371) +
    (∑ i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (Band70.length71 25371 4352 (top f i)-5) q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 952 25371 T H (fun _=> 3648) (width72 (pureFive72 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,rone];push_cast at budget td totalRows ⊢;linarith only[lowG,highG,budget,td,totalRows,nrI]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 let e:↥(thinTwos46 f)→I:=Subtype.val
 have emem (i:↥(thinTwos46 f)):e i∈thinTwos46 f:=i.property
 have eonto (i:I) (hi:i∈thinTwos46 f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(thinTwos46 f)):∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (width72 (pureFive72 f) i) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  by_cases p:i.val∈pureFive72 f
  ·rw[width72,if_pos p]
   exact pure_fibre72 f le_rfl _ p
  ·rw[width72,if_neg p]
   exact thin_fibre46 f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 obtain ⟨o,omem,oonto⟩:=enum_finset (ones f)
 have onefacts (j:Fin (ones f).card):=marked_site f (o j) (omem j)
 let hybrid:Fin (regular f).card ⊕ Fin (ones f).card → I:=Sum.elim r o
 let layer:Fin (regular f).card ⊕ Fin (ones f).card → ℕ:=Sum.elim (fun _=>378) (fun _=>3648)
 have num_full:
   (∑ i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (Band70.length71 25371 4352 (top f i)) q T)) +
    (∑ j,Fintype.card (ShiftBound71.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25371 q (T+4352*H))) +
    Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 952 25371 T H (fun _=> 3648)) +
    Module.finrank K (Outer72.Batch hE 4352 160 19500000000 (206831068*q+1) H)+
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25366) <
   Fintype.card (TotalSlots wY (W) 4352 q T 25371) +
    (∑ i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (Band70.length71 25371 4352 (top f i)-5) q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 952 25371 T H (fun _=> 3648) (width72 (pureFive72 f))):=by
  have tc:(∑ j,Fintype.card (ShiftBound71.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25371 q (T+4352*H))) =
     (regular f).card*Fintype.card (B6402RegularSystem.TightTests 8892 4352 378 25371 q (T+4352*H))+(ones f).card*Fintype.card (ShiftBound71.OneTests 12162 4352 3648 25371 (T+4352*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (· + ·)
   · have hh (j:Fin (regular f).card):f.k (hybrid (.inl j))=2:=(facts j).1
     have pp (j:Fin (regular f).card):primaryDepth f (hybrid (.inl j))=8892:=(facts j).2.2.1
     simp only [hh,pp,ShiftBound71.sites_two,layer,Sum.elim_inl,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   · have hh (j:Fin (ones f).card):f.k (hybrid (.inr j))=1:=(onefacts j).1
     have pp (j:Fin (ones f).card):primaryDepth f (hybrid (.inr j))=12162:=(onefacts j).2.2.2.2.1
     simp only [hh,pp,ShiftBound71.sites_one,layer,Sum.elim_inr,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25366) =
    Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366):=
   card_graded_congr (congrArg (W - ·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,hybrid j=i∧layer j=378:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨.inl j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,hybrid j=i∧layer j=missDepth f i)∨(∃ j,e j=i∧3648=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈thinTwos46 f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  ·obtain ⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(marked_site f i ho).2.2.2.2.2.symm⟩
  ·simp[missDepth,hr,he,ho,extra] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card+(ones f).card≤2097152:=by
  have hs:=ones_count f;clear * - hs part;omega
 have lm:W+(25371-4)*418626<2*19500000000:=by
  unfold W weight
  have hA:A=1477140:=rfl
  rw[hA];clear * - hexc n3 rcap deg;omega
 have ln:T+(25371-4)*H<206831068*q+1:=by
  unfold T;clear * - height;omega
 have hwcap:wdeg wY f.F≤418626+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,qcap,ec,sc,wt₀,ordQ,capQ⟩:=B6407MixedTotal.clearedBand72
  (J:=25371) (JB:=25371) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) hybrid e (regular f) 378 f.k (primaryDepth f) (missDepth f)
  layer (fun _=> 3648) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) (by
   rintro (j|j)
   ·exact Or.inl (facts j).1
   ·exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro (j|j);exact (facts j).2.1;exact (onefacts j).2.1)
  L (width72 (pureFive72 f)) (fun j=>by unfold width72;split<;>decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1)
  952 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=4352:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(depth_le f i).trans (by decide)) (fun i=>by decide) gate hwcap lm ln num_full
 have wt:weightedSupportDegree Q wY+2*378*(regular f).card≤weight f+133960320+4352*(f.WF-(wY-1)):=by
  refine wt₀.trans ?_
  unfold W;clear * - deg;omega
 have rcard:(regular f).card+(ones f).card≤2097152:=by
  have hs:=ones_count f;clear * - hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤205948438*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge: (extra f).card≤35000 ∧ (three f).card≤89563:=⟨hexc,n3⟩
 have qw:weightedSupportDegree Q wY≤45975049688:=cleaned_weight hi hcharge wt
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
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (by unfold W;have hh:=uniform_load f (Az z) many (forced z hzS);clear * - hh;omega)
 have deficit (z:K) (hz:z∈S \ E):
   (weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(8514:ℤ)*((Az z).card-(A:ℤ))≤735304320:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 8514 42779 (205948438*q) 45975049688 735304320
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost

end ProximityPrize.SubmissionBinaryLower.B64TopBand70
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64SharpThin69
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
theorem payment_of_affine_H41 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5661500) (n3:(three f).card≤89563)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79501)
  (hexc:(thinTwos46 f).card≤35000)
  (pass:AffinePassH41 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (thinTwos46 f).card):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=474657098*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (thinTwos46 f).card:=by
  unfold weight;have hA:A=1477140:=rfl
  rw[hA,h3];exact weight_affine (regular f).card _ _ _ _ _ part
 have roomS:1048575*(16503+2820)+2820*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477140:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(16503+2820-5)+2819*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(16503+2820)+h*2820≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(16503+2820-5)+h*2819≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2820 q T 16503 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2820 q T 16503 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 2820 q T 16503 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2820 q T 16503 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2820 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2819 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2820+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(2819+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 2820 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 2819 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*((feeRows 6840 2820 1288 16503)*((T:ℤ)+2820*H+1)-216733778940*q)+
    ((thinTwos46 f).card:ℤ)*(5635021*((T:ℤ)+1)+134178826054*H)) <
   rectangleDimension 1048575 (weight f) 2820 q T 16503 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.TightTests 6840 2820 1288 16503 q (T+2820*H)):ℤ) =
   (feeRows 6840 2820 1288 16503:ℤ)*((T:ℤ)+2820*H+1)-216733778940*q:=by
  have hc:q*(16503+4*2820)≤T+2820*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=B6402RegularSystem.card_tight_tests 6840 2820 1288 16503 q (T+2820*H) (by decide) (by decide) hc
  have tm:B6402RegularSystem.tightRegJSum6 6840 2820 1288 16503=1300402673640:=by decide
  rw[tm] at ct
  generalize Fintype.card (B6402RegularSystem.TightTests 6840 2820 1288 16503 q (T+2820*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2820 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.TightTests 6840 2820 1288 16503 q (T+2820*H)) +
    Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 2820 19323 T H (fun _=> 1351)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2820 q T 16503 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2819 q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 2820 19323 T H (fun _=> 1351) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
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
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2820 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.TightTests (primaryDepth f (r j)) 2820 1288 16503 q (T+2820*H))) +
    Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 2820 19323 T H (fun _=> 1351)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2819 q (T-mixed q f.F) 16499 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2820 q T 16503 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2819 q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 2820 19323 T H (fun _=> 1351) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.TightTests (primaryDepth f (r j)) 2820 1288 16503 q (T+2820*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.TightTests 6840 2820 1288 16503 q (T+2820*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2819 q (T-mixed q f.F) 16499 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2819 q (T-H) 16499 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1288:ℕ)=1288:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1288=missDepth f i)∨(∃ j,e j=i∧1351=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈thinTwos46 f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_clearedThin69
  (J:=16503) (JB:=19323) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1288 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1288) (fun _=> 1351) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=>1) (fun _=> by decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤474775538*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge: (thinTwos46 f).card≤35000 ∧ (three f).card≤89563:=⟨hexc,n3⟩
 have qw:weightedSupportDegree Q wY≤29987749324:=cleaned_weight hi hcharge wt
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
    2*(5552:ℤ)*((Az z).card-(A:ℤ))≤318760000:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 5552 27783 (474775538*q) 29987749324 318760000
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost

end ProximityPrize.SubmissionBinaryLower.B64SharpThin69
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64FlatSquare69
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
theorem payment_of_affine_H41 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5661500) (n3:(three f).card≤89563)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79501)
  (hexc:(thinTwos46 f).card≤268688)
  (pass:AffinePassH41 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (thinTwos46 f).card):
  FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=578955693*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (thinTwos46 f).card:=by
  unfold weight;have hA:A=1477140:=rfl
  rw[hA,h3];exact weight_affine (regular f).card _ _ _ _ _ part
 have roomS:1048575*(20241+3288)+3288*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477140:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(20241+3288-5)+3287*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(20241+3288)+h*3288≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(20241+3288-5)+h*3287≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 3288 q T 20241 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 3288 q T 20241 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 3288 q T 20241 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 3287 q (T-H) 20237 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 3287 q (T-H) 20237 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 3287 q (T-H) 20237 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 3288 q T 20241 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 3287 q (T-H) 20237 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 3288 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 3287 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(3288+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(3287+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 3288 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 3287 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 3287 q (T-H) 20237 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*((feeRows 8376 3288 1385 20241)*((T:ℤ)+3288*H+1)-330916555585*q)+
    ((thinTwos46 f).card:ℤ)*(0*((T:ℤ)+1)+0*H)) <
   rectangleDimension 1048575 (weight f) 3288 q T 20241 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.TightTests 8376 3288 1385 20241 q (T+3288*H)):ℤ) =
   (feeRows 8376 3288 1385 20241:ℤ)*((T:ℤ)+3288*H+1)-330916555585*q:=by
  have hc:q*(20241+4*3288)≤T+3288*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=B6402RegularSystem.card_tight_tests 8376 3288 1385 20241 q (T+3288*H) (by decide) (by decide) hc
  have tm:B6402RegularSystem.tightRegJSum6 8376 3288 1385 20241=1985499333510:=by decide
  rw[tm] at ct
  generalize Fintype.card (B6402RegularSystem.TightTests 8376 3288 1385 20241 q (T+3288*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3288 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.TightTests 8376 3288 1385 20241 q (T+3288*H)) +
    Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 3288 23529 T H (fun _=> 0)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 3287 q (T-H) 20237 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3288 q T 20241 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3287 q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 3288 23529 T H (fun _=> 0) (fun _=>1)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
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
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3288 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.TightTests (primaryDepth f (r j)) 3288 1385 20241 q (T+3288*H))) +
    Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 3288 23529 T H (fun _=> 0)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3287 q (T-mixed q f.F) 20237 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3288 q T 20241 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3287 q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 3288 23529 T H (fun _=> 0) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.TightTests (primaryDepth f (r j)) 3288 1385 20241 q (T+3288*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.TightTests 8376 3288 1385 20241 q (T+3288*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3287 q (T-mixed q f.F) 20237 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 3287 q (T-H) 20237 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1385:ℕ)=1385:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1385=missDepth f i)∨(∃ j,e j=i∧0=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈thinTwos46 f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_clearedThin69
  (J:=20241) (JB:=23529) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1385 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1385) (fun _=> 0) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=>1) (fun _=> by decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤579093789*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge: (thinTwos46 f).card≤268688 ∧ (three f).card≤89563:=⟨hexc,n3⟩
 have qw:weightedSupportDegree Q wY≤36062850520:=cleaned_weight hi hcharge wt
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
    2*(6991:ℤ)*((Az z).card-(A:ℤ))≤261396000:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5939900000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 6991 33393 (579093789*q) 36062850520 261396000
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost

end ProximityPrize.SubmissionBinaryLower.B64FlatSquare69
end

set_option linter.all false

section
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407Table4NonK B6407NativePlace
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors
set_option maxHeartbeats 1950000
set_option maxRecDepth 6400
local notation "Fld" => BinaryIRSProfile.Field
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
private theorem poly_nonzero (p:Fld[X]) (h:p≠0):planeMap p≠0:=
 fun e=> h ((IsFractionRing.injective Fld[X] E) (by simpa using e))
private theorem locator_nonzero:Ndom≠0:=fun z=> by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega
noncomputable def kval (p q r:Fld[X]):E:=
 ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2
noncomputable def polarValue {D:KerD45Data} (R:E) (scale:Fld):E:=
 planeMap (C scale)*(planeMap (D.gj 2))^2*R^4
theorem nonzero_k {D:KerD45Data} (S:KerD45Syzygy D) (p q r:Fld[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):kval p q r≠0:=by
 have Mn:=poly_nonzero _ locator_nonzero
 have sat:(planeMap Ndom)^2*kval p q r=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold kval
  field_simp
 have vol:=mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r)
  (planeMap Ndom) (kval p q r)
  (by rw[← map_pow,p2]) (by rw[← map_pow,q2]) (by rw[← map_pow,r2]) sat
 have pn:=poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)
 have qn:=poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero)
 intro e
 exact (mul_ne_zero (pow_ne_zero 2 pn) qn) (by simpa [e] using vol.symm)
theorem determinant_degree {D:KerD45Data} (S:KerD45Syzygy D) (p q r:Fld[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  (S.Q2.natDegree:ℤ)=spatialDegree (kval p q r)+4194304-2*S.p.natDegree:=by
 have mn:=poly_nonzero _ locator_nonzero
 have dn:=poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)
 have qn:=poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero)
 have kn:=nonzero_k S p q r p2 q2 r2
 have sat:(planeMap Ndom)^2*kval p q r=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold kval
  field_simp
 have h:=mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r)
  (planeMap Ndom) (kval p q r)
  (by rw[← map_pow,p2]) (by rw[← map_pow,q2]) (by rw[← map_pow,r2]) sat
 have degrees:=congrArg spatialDegree h
 rw[spatialDegree_mul (pow_ne_zero 4 mn) (pow_ne_zero 2 kn),
  spatialDegree_mul (pow_ne_zero 2 dn) qn,spatialDegree_pow mn,spatialDegree_pow kn,
  spatialDegree_pow dn,spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  natDegree_comp_X_sq S.p,natDegree_comp_X_sq S.Q2,locator_degree] at degrees
 push_cast at degrees
 omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
end
section
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407Table4NonK B6407NativePlace
open B6407ExteriorNative B6407TerminalResultant
set_option maxHeartbeats 1950000
set_option maxRecDepth 8500
local notation "Fld" => BinaryIRSProfile.Field
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
structure Geometry {D:KerD45Data} (S:KerD45Syzygy D) where
 p:Fld[X]
 q:Fld[X]
 r:Fld[X]
 R:E
 scale:Fld
 pSquare:p^2=(D.gj 2*D.gj 0).derivative
 qSquare:q^2=(D.gj 2*D.gj 1).derivative
 rSquare:r^2=(D.gj 1*D.gj 0).derivative
 qNonzero:q≠0
 RNonzero:R≠0
 scaleNonzero:scale≠0
 fourth:(planeMap q*planeValue S+planeMap p)^2 =
  (planeMap Ndom)^2*polarValue (D:=D) R scale
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 7300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private noncomputable def polarSupport41 (u:FractionRing L[X]):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem polarSupport41_sum (u:FractionRing L[X]) (A:Finset L) (h:polarSupport41 u⊆A):
  (∑ x∈A,ord x u)=spatialDegree u:=
 sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private theorem nz (a:K[X]) (an:a≠0):planeMap a≠0:=
 fun z=> an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem mn₀:Ndom≠0:=fun z=> by
 have d:=locator_degree
 rw[z,natDegree_zero] at d
 omega
private theorem mn:planeMap Ndom≠0:=nz _ mn₀
private theorem pure_polar_arithmetic (t l a φ ρ k v:ℤ)
  (strict:1000*t+1360*l<329650001+1053*v) (v0:0≤ v) (l0:0≤ l) (aCap:a≤ t)
  (φMin:v-l≤φ) (kMin:4*v-2*l≤ k)
  (mass:4*v≤k+2*(a+2*ρ)+4*l) (res:a+4*ρ+4*k+2097152≤9*t-24)
  (degree:1048576+2*φ+2*ρ≤ k∨1048576+2*φ+2*ρ≤2*a+4*ρ):False:=by
 rcases degree with h|h<;>linarith
theorem native_odd_degree_lower41 {D:KerD45Data}
  (bn:D.gj 1≠0) (cap: ∀ i,D.k i≤3) (O₀:rationalOdd (nativeBetaCoefficient D)≠0):
  (D.n3:ℤ)-((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (rationalOdd (nativeBetaCoefficient D)):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let f:=ext (nativeBetaCoefficient D)
 let O:=ext (rationalOdd (nativeBetaCoefficient D))
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
 have bn':b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have Mn':M≠0:=(_root_.map_ne_zero ext).mpr mn
 have On:O≠0:=(_root_.map_ne_zero ext).mpr O₀
 have fEq:f=a*b/M:=by
  dsimp only[f,a,b,M,nativeBetaCoefficient]
  rw[map_div₀,map_mul,map_mul]
 have fd:rationalDerivative f=O^2:=by
  dsimp only[f,O]
  rw[rationalDerivative_extend]
  exact map_pow ext _ _
 have fn:f≠0:=fEq.symm ▸ div_ne_zero (mul_ne_zero an bn') Mn'
 have fdn:rationalDerivative f≠0:=fd.symm ▸ pow_ne_zero _ On
 let A:=polarSupport41 O ∪ threePolarNodes D
 have row (x:L) (_:x∈A):
   threeSiteIndicator D x≤ord x O+squarePolarAllowance D x:=by
  have a0:0≤ ord x a:=by dsimp only[a];rw[extended_polynomial_order];positivity
  have b0:0≤ ord x b:=by dsimp only[b];rw[extended_polynomial_order];positivity
  have fdeg:ord x f=ord x a+ord x b-ord x M:=by
   rw[fEq,ord_div x (mul_ne_zero an bn') Mn',ord_mul x an bn']
  have contact (i:I) (ix:x=jK (BinaryIRSProfile.domain i)):
    ((2*D.k i-3:ℕ):ℤ)≤ ord x b:=by
   dsimp only[b]
   rw[ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
   have h:=(le_rootMultiplicity_iff bn).mpr (B6407HighThreeProfile.native_middle_contact i)
   change 2*D.k i-3≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at h
   omega
  have nn:0≤ squarePolarAllowance D x:=by
   unfold squarePolarAllowance
   split<;>omega
  let m:=2*(threeSiteIndicator D x-squarePolarAllowance D x)
  have h:m≤ord x f:=by
   unfold m threeSiteIndicator
   by_cases hx:x∈threePolarNodes D
   ·rw[if_pos hx]
    obtain ⟨i,hi,ix'⟩:=Finset.mem_map.mp hx
    have hk:D.k i=3:=(Finset.mem_filter.mp hi).2
    have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
    have mo:ord x M=1:=square_polar_order_locator x ⟨i,ix⟩
    have u:=contact i ix
    omega
   rw[if_neg hx]
   by_cases site: ∃ i:I,x=jK (BinaryIRSProfile.domain i)
   ·obtain ⟨i,ix⟩:=site
    have mo:ord x M=1:=square_polar_order_locator x ⟨i,ix⟩
    by_cases hi:2≤ D.k i
    ·have u:=contact i ix
     omega
    ·have allow:squarePolarAllowance D x=1:=by
      unfold squarePolarAllowance
      apply if_pos
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
     omega
   ·have mo:ord x M=0:=square_polar_order_locator_exterior x site
    omega
  have hd:=rational_derivative_lower_of_bound x fn fdn m h
  rw[fd,ord_pow x On] at hd
  unfold m at hd
  change 2*(threeSiteIndicator D x-squarePolarAllowance D x)-
    2*(threeSiteIndicator D x-squarePolarAllowance D x)%2≤2*ord x O at hd
  omega
 have res:=Finset.sum_le_sum row
 rw[sum_threeSiteIndicator_eq D cap A Finset.subset_union_right,
  Finset.sum_add_distrib,polarSupport41_sum O A Finset.subset_union_left] at res
 have lo:=sum_allowance_le D A
 rw[spatialDegree_extend jK _ O₀] at res
 omega
theorem native_determinant_degree_lower51 {D:KerD45Data} (S:KerD45Syzygy D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  4*(D.n3:ℤ)-2*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (nativeDeterminantValue p q r):=by
 have h:=BetaKernel.Table.NonzeroFields.determinant_degree S p q r p2 q2 r2
 change (S.Q2.natDegree:ℤ)=spatialDegree (nativeDeterminantValue p q r)+4194304-2*S.p.natDegree at h
 have p:=D.n_sum_eq_N
 change D.n0+D.n1+D.n2+D.n3=2097152 at p
 have g:=S.Q2_U_bound
 have s₂:=S.U_counts_ineqs.2.1
 have s₃:=S.U_counts_ineqs.2.2.1
 omega
theorem native_determinant_degree_lower {D:KerD45Data} (S:KerD45Syzygy D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  -2*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (nativeDeterminantValue p q r):=by
 have h:=BetaKernel.Table.NonzeroFields.determinant_degree S p q r p2 q2 r2
 change (S.Q2.natDegree:ℤ)=spatialDegree (nativeDeterminantValue p q r)+4194304-2*S.p.natDegree at h
 have p:=D.n_sum_eq_N
 change D.n0+D.n1+D.n2+D.n3=2097152 at p
 have g:=S.Q2_U_bound
 have s₂:=S.U_counts_ineqs.2.1
 have s₃:=S.U_counts_ineqs.2.2.1
 omega
theorem native_nonsquare_Tzero_excluded {D:KerD45Data} (S:KerD45Syzygy D)
  (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4)
  (O_ne:rationalOdd (nativeBetaCoefficient D)≠0)
  (cap: ∀ i,D.k i≤3) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<329650001+1053*(D.n3:ℤ)):False:=by
 let a:=planeMap (D.gj 2)
 let M:=planeMap Ndom
 let Q:=planeMap q
 let k:=nativeDeterminantValue p q r
 let O:=rationalOdd (nativeBetaCoefficient D)
 let H:=(D.f1.map planeMap).eval (planeValue S)
 let u:=nativeShiftedQuotient S q r
 let J:=nativePolarQuotient S p q
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 have aN:a≠0:=nz _ D.g2_ne_zero
 have Qn:Q≠0:=nz _ qn
 have kN:k≠0:=native_determinant_nonzero S p q r p2 q2 r2
 have Hform:H=a*(M^3*R^4):=((div_eq_iff aN).mp norm).trans (mul_comm _ _)
 have det:(planeMap p)^2+Q*planeMap r=M^2*k:=by
  unfold M k nativeDeterminantValue
  rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ mn)]
 have res:=mapped_native_resultant S (planeMap p) Q (planeMap r) M k
  (by rw[←map_pow,p2]) (by unfold Q;rw[←map_pow,q2]) (by rw[←map_pow,r2]) det
 change planeMap D.ResY=H*M^8*k^4 at res
 have Rn:R≠0:=fun z=> nz _ D.ResY_ne_zero (by
  simp only[res,Hform,z,zero_pow (by decide:(4:ℕ)≠0),mul_zero,zero_mul])
 have result:planeMap D.ResY=a*M^11*R^4*k^4:=by rw[res,Hform];ring
 have dRes:=congrArg spatialDegree result
 rw[spatialDegree_algebraMap,
  spatialDegree_mul (mul_ne_zero (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn)) (pow_ne_zero _ kN),
  spatialDegree_mul (mul_ne_zero aN (pow_ne_zero _ mn)) (pow_ne_zero _ Rn),
  spatialDegree_mul aN (pow_ne_zero _ mn),spatialDegree_pow mn,spatialDegree_pow Rn,spatialDegree_pow kN] at dRes
 change (D.ResY.natDegree:ℤ)=spatialDegree (planeMap (D.gj 2))+11*spatialDegree (planeMap Ndom)+
  4*spatialDegree R+4*spatialDegree k at dRes
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree] at dRes
 have rp:=D.natDegree_ResY_le
 have wf:=D.hWF_lo
 change 5242875≤ D.W_F+1 at wf
 change D.ResY.natDegree≤9*D.W_F-26214375+5 at rp
 have resCap:((D.gj 2).natDegree:ℤ)+4*spatialDegree R+4*spatialDegree k+2097152≤9*t-24:=by
  unfold t
  omega
 have aB:=D.natDegree_gj_le 2
 change (D.gj 2).natDegree≤ D.W_F+1-5242875 at aB
 have aCap:((D.gj 2).natDegree:ℤ)≤ t:=by unfold t;omega
 have norm0:H/a=M^3*R^4+M^4*(0:E)^4:=by
  change (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=_
  rw[norm,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero]
 obtain ⟨γ,g4,gl⟩:=native_normalized_plane_fourth S p q p2 q2 R 0 norm0
 let g:=planeMap (C γ)
 have gn:g≠0:=nz _ (C_ne_zero.mpr (fun z=> locator_structure.2.1
  (by rw[←g4,z,zero_pow (by decide:(4:ℕ)≠0)])))
 have gl':J=a*(g*R)^2:=by
  unfold J nativePolarQuotient
  change (Q*planeValue S+planeMap p)/M=_
  rw[show Q*planeValue S+planeMap p=M*a*(g*R)^2 from gl]
  rw[mul_assoc M a,mul_comm M,mul_div_cancel_right₀ _ mn]
 have Jn:J≠0:=gl'.symm ▸ mul_ne_zero aN (pow_ne_zero _ (mul_ne_zero gn Rn))
 have degJ:spatialDegree J=((D.gj 2).natDegree:ℤ)+2*spatialDegree R:=by
  rw[gl',spatialDegree_mul aN (pow_ne_zero _ (mul_ne_zero gn Rn)),spatialDegree_pow (mul_ne_zero gn Rn),
   spatialDegree_mul gn Rn]
  dsimp only[a,g]
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  norm_num
 have mass:4*(D.n3:ℤ)≤spatialDegree k+2*(((D.gj 2).natDegree:ℤ)+2*spatialDegree R)+4*l:=by
  rw[←degJ]
  exact native_polar_signed_degree66 S p q r bn qn p2 q2 r2 cap Jn
 have kMin:4*(D.n3:ℤ)-2*l≤ spatialDegree k:=native_determinant_degree_lower51 S p q r p2 q2 r2
 have φMin:(D.n3:ℤ)-l≤ spatialDegree O:=native_odd_degree_lower41 bn cap O_ne
 have uq:=(native_general_companion S p q r p2 q2 r2 R 0 norm0).1
 have uEq:u=O*R^2:=by
  unfold u nativeShiftedQuotient
  rw[add_comm (planeMap r),uq]
  change (M^2*(O*R^2+Q*(0:E)^2))/M^2=_
  rw[zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,mul_comm (M^2),
   mul_div_cancel_right₀ _ (pow_ne_zero _ mn)]
 have eqE:spatialDegree (Q*u)=1048576+2*spatialDegree O+2*spatialDegree R:=by
  rw[uEq,spatialDegree_mul Qn (mul_ne_zero O_ne (pow_ne_zero _ Rn)),
   spatialDegree_mul O_ne (pow_ne_zero _ Rn),spatialDegree_pow Rn]
  dsimp only[Q]
  rw[spatialDegree_algebraMap,native_nonsquare_q_degree bn q qn q2 width O_ne]
  ring
 have Eu:Q*u ≠0:=by rw[uEq];exact mul_ne_zero Qn (mul_ne_zero O_ne (pow_ne_zero _ Rn))
 have rel:Q*u=k+planeMap (C (Ndom.coeff 1))*a^2*R^4:=
  native_shifted_main_polar_relation S p q r p2 q2 r2 R 0 norm0
 have Ln:planeMap (C (Ndom.coeff 1))≠0:=nz _ (C_ne_zero.mpr locator_structure.2.1)
 have b:=spatialDegree_add_le (rel ▸ Eu)
 rw[←rel,eqE,spatialDegree_mul (mul_ne_zero Ln (pow_ne_zero _ aN)) (pow_ne_zero _ Rn),
  spatialDegree_mul Ln (pow_ne_zero _ aN),spatialDegree_pow aN,spatialDegree_pow Rn] at b
 dsimp only[a] at b
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C] at b
 have castb:1048576+2*spatialDegree O+2*spatialDegree R≤
   max (spatialDegree k) (2*((D.gj 2).natDegree:ℤ)+4*spatialDegree R):=by
  simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_add] using b
 exact pure_polar_arithmetic t l _ _ _ _ (D.n3:ℤ) gate (by positivity) (by unfold l;positivity) aCap
  φMin kMin mass resCap (le_max_iff.mp castb)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
namespace ProximityPrize.SubmissionBinaryLower.Square6430
open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z=> by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega)
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem sum_extension (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact spatialDegree_extend jK u un
/-- In the square branch the determinant and the product of the
shifted quotient with q have even order at every geometric point.
This lets a point of odd leading order count twice in the sum. -/
private theorem pair_order66 {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r)
  (kn:nativeDeterminantValue p q r≠0) (un:nativeShiftedQuotient s q r≠0)
  (qn:planeMap q≠0) (x:L):
  (ord x (ext (nativeDeterminantValue p q r))+
    ord x (ext (nativeShiftedQuotient s q r))+ord x (ext (planeMap q)))%2=0:=by
 have det:nativeDeterminantValue p q r=d.determinant^2:=by
  unfold nativeDeterminantValue
  rw[d.determinant_sq,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have shift:nativeShiftedQuotient s q r*planeMap q=(planeMap q*d.T)^2:=by
  unfold nativeShiftedQuotient
  rw[add_comm,d.centre]
  rw[show planeMap q*(planeMap Ndom)^2*d.T^2=planeMap q*d.T^2*(planeMap Ndom)^2 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 Mn)]
  ring
 have h:=mul_ne_zero kn (mul_ne_zero un qn)
 have prod:nativeDeterminantValue p q r*(nativeShiftedQuotient s q r*planeMap q)=
    (d.determinant*(planeMap q*d.T))^2:=by rw[det,shift,←mul_pow]
 have ne:ext (d.determinant*(planeMap q*d.T))≠0:=by
  apply (_root_.map_ne_zero ext).mpr
  intro eq
  rw[eq,zero_pow (by decide:(2:ℕ)≠0)] at prod
  exact h prod
 have eq:=congrArg (fun u:E=>ord x (ext u)) prod
 simp only[map_mul,map_pow] at eq
 rw[ord_mul x ((_root_.map_ne_zero ext).mpr kn)
      (mul_ne_zero ((_root_.map_ne_zero ext).mpr un) ((_root_.map_ne_zero ext).mpr qn)),
    ord_mul x ((_root_.map_ne_zero ext).mpr un) ((_root_.map_ne_zero ext).mpr qn)] at eq
 simp only[map_mul] at ne
 rw[ord_pow x ne] at eq
 omega
private theorem pair_round66 (u c i a:ℤ)
  (hi:0≤ i) (hc:0≤ c) (par:u%2=0) (raw:5*c+a%2≤u+5*i):
  4*c+2*(a%2)≤u+6*i:=by omega

/-- At an exceptional double site each nonzero loss pays for a short leading
root. For zero loss the pole is maximal. If the leading order were two, the
derivative of the shifted product would have a pole, except for the boundary
case of a simple middle Wronskian. There the polar has impossible parity. -/
private theorem even_deep68 (x:L) {a M Q V P R:G}
  (an:a≠0) (mn:M≠0) (qn:Q≠0) (mo:ord x M=1)
  (ao:ord x a=2) (qo:1≤ord x Q)
  (pn:P=0∨1≤ord x P)
  (vn:V≠0) (vo:ord x V=1-2*ord x Q)
  (ad:rationalDerivative (a*V)=0∨0≤ord x (rationalDerivative (a*V)))
  (line:Q*V+P=M*(a*R^2)):False:=by
 have av:ord x (a*V)=3-2*ord x Q:=by rw[ord_mul x an vn];omega
 obtain ⟨nz',de⟩:=rational_derivative_odd_order x (mul_ne_zero an vn) (by omega)
 have pos:=ad.resolve_left nz'
 have q1:ord x Q=1:=by omega
 have qv:ord x (Q*V)=0:=by rw[ord_mul x qn vn];omega
 have val:Q*V+P≠0 ∧ ord x (Q*V+P)=0:=by
  rcases pn with pz|p1
  ·rw[pz,add_zero];exact ⟨mul_ne_zero qn vn,qv⟩
  ·by_cases hp:P=0
   ·rw[hp,add_zero];exact ⟨mul_ne_zero qn vn,qv⟩
   obtain ⟨n,h⟩:=ord_add_of_lt x (mul_ne_zero qn vn) hp (by omega)
   exact ⟨n,h.trans qv⟩
 rw[line] at val
 have rn:R≠0:=by
  intro eq
  apply val.1
  rw[eq,zero_pow (by decide:(2:ℕ)≠0),mul_zero,mul_zero]
 have zz:=val.2
 rw[ord_mul x mn (mul_ne_zero an (pow_ne_zero _ rn)),
    ord_mul x an (pow_ne_zero _ rn),ord_pow x rn] at zz
 omega

private theorem even_cost68 (x:L) {a M Q V P R:G} {m K₀ U₀:ℤ}
  (an:a≠0) (mn:M≠0) (qn:Q≠0) (mo:ord x M=1)
  (ap:1≤ord x a) (aq:ord x a≤2*ord x Q)
  (pn:P=0∨1≤ord x P) (m0:0≤m) (mq:m≤2*ord x Q)
  (kc:2*((m+1)/2)≤K₀) (uc: -U₀≤max 0 (2*m-ord x Q))
  (deep:0<m→V≠0∧ord x V=1-m)
  (ad:rationalDerivative (a*V)=0∨0≤ord x (rationalDerivative (a*V)))
  (line:Q*V+P=M*(a*R^2))
  (odd:ord x a%2≤K₀+U₀+ord x Q)
  (par:(K₀+U₀+ord x Q)%2=0):
  4≤ord x a+2*(K₀+U₀+ord x Q):=by
 by_contra! bad
 have ao:ord x a=2:=by omega
 have me:m=2*ord x Q:=by omega
 obtain ⟨vn,vo⟩:=deep (by omega)
 exact even_deep68 x an mn qn mo ao (by omega) pn vn (by omega) ad line
private theorem even_site68 {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  (j:I) (ix:x=jK (BinaryIRSProfile.domain j)) (hj:j∈nativeExceptionalTwoSites D):
  let k:=ext (nativeDeterminantValue p q r)
  let u:=ext (nativeShiftedQuotient s q r)
  let Q:=ext (planeMap q)
  let a:=ext (planeMap (D.gj 2))
  4≤ord x a+2*(ord x k+ord x u+ord x Q+4*squarePolarAllowance D x-6*alphaThreeCredit D x) ∧
   (2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) ∨
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j)):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let v:=ext (planeValue s)
 let P₀:=ext (planeMap p)
 let Q₀:=ext (planeMap q)
 let B₀:=ext (planeMap r)
 let k:=ext (nativeDeterminantValue p q r)
 let u:=ext (nativeShiftedQuotient s q r)
 let i₀:=squarePolarAllowance D x
 let c₀:=alphaThreeCredit D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
 let l:=ext (planeMap (C (Ndom.coeff 1)))
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
 have lc:ord x l=0:=extended_constant_order x _
 have ab:l*(a*b)=M*Q₀^2:=by
  simpa only [l,a,b,M,Q₀,map_mul,map_pow] using congrArg (fun z => ext (planeMap z)) d.q_square
 have abOrd:=congrArg (ord x) ab
 rw[ord_mul x ln (mul_ne_zero aN bN),lc,zero_add,ord_mul x aN bN,
  ord_mul x mN (pow_ne_zero 2 qN),ord_pow x qN] at abOrd
 change ord x a+ord x b=ord x M+2*ord x Q₀ at abOrd
 have cs:c₀=0∨c₀=1:=by unfold c₀ alphaThreeCredit; split<;>simp
 have det:M ^ 2*k=P₀ ^ 2+Q₀*B₀:=by
  have h:(planeMap Ndom) ^ 2*nativeDeterminantValue p q r=(planeMap p) ^ 2+planeMap q*planeMap r:=by
   unfold nativeDeterminantValue
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P₀,Q₀,B₀,map_mul,map_pow,map_add] using congrArg ext h
 have quo:M ^ 2*u=B₀+Q₀*v ^ 2:=by
  have h:(planeMap Ndom) ^ 2*nativeShiftedQuotient s q r=planeMap r+planeMap q*(planeValue s) ^ 2:=by
   unfold nativeShiftedQuotient
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,B₀,Q₀,v,map_mul,map_pow,map_add] using congrArg ext h
 have poll (p:K[X]):0≤ord x (ext (planeMap p)):=by rw[extended_polynomial_order]; positivity
 have a0:0≤ord x a:=poll _
 have b0:0≤ord x b:=poll _
 let shiftedV (y:K):=ext (planeValue s+planeMap (C y))
 let shiftedP (y:K):=ext (planeMap (p+q*C y))
 let shiftedR (y:K):=ext (planeMap (r+q*(C y) ^ 2))
 obtain ⟨two,root⟩:=(Finset.mem_filter.mp hj).2
 have hi:2≤D.k j:=two.ge
 have me:ord x M=1:=square_polar_order_locator x ⟨j,ix⟩
 have cr:=alphaThreeCredit_at D j x ix
 have low:i₀=0:=by
  unfold i₀ squarePolarAllowance
  apply if_neg
  intro hx
  obtain ⟨i,mi,h⟩:=Finset.mem_map.mp hx
  change jK (BinaryIRSProfile.domain i)=x at h
  have ij:=BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
  have bad:=(Finset.mem_filter.mp mi).2
  rw[ij] at bad; omega
 let y:=D.y j
 let yy:=ext (planeMap (C y))
 have vY:shiftedV y=v+yy:=by simp only[shiftedV,v,yy,map_add]
 have pY:shiftedP y=P₀+Q₀*yy:=by simp only[shiftedP,P₀,Q₀,yy,map_add,map_mul]
 have rY:shiftedR y=B₀+Q₀*yy ^ 2:=by simp only[shiftedR,B₀,Q₀,yy,map_add,map_mul,map_pow]
 obtain ⟨e₁,e₂,e₃⟩:=translated_sums Q₀ P₀ B₀ v yy
 have dY:M ^ 2*k=(shiftedP y) ^ 2+Q₀*shiftedR y:=by rw[pY,rY,e₂]; exact det
 have uY:M ^ 2*u=shiftedR y+Q₀*(shiftedV y) ^ 2:=by rw[vY,rY,e₃]; exact quo
 have credit:c₀=(if D.k j=3 then 1 else 0):=cr
 have c0:0 ≤ c₀:=by rw[credit]; split<;>omega
 have co:=alpha_high_contact_extension s j hi (cap j) (primitive j) bn p q r qn p2 q2 r2 x ix
 have co':(shiftedP y=0∨1+2*c₀≤ord x (shiftedP y))∧2*c₀≤ord x Q₀ ∧
   (shiftedR y=0∨2+2*c₀≤ord x (shiftedR y)) ∧
   (shiftedV y≠0 → ord x (shiftedV y)≤0 →
    (shiftedP y=0∨3+4*c₀≤2*ord x (shiftedP y)+ord x (shiftedV y)) ∧
    1+4*c₀≤2*ord x Q₀+ord x (shiftedV y) ∧
     (shiftedR y=0∨5+4*c₀≤2*ord x (shiftedR y)+ord x (shiftedV y))):=by
  rw[credit]; exact co
 obtain ⟨pC,qC,rC,mix⟩:=co'
 obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=alpha_plane_high_full (p:=shiftedP y) (q:=Q₀)
  (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
  x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
 have b1:1≤ord x b:=by
  dsimp only[b]
  rw[ix,extended_polynomial_order,← eq_rootMultiplicity_map (jK).injective]
  have d:=(rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site j hi)
  omega
 obtain ⟨ad,bd⟩:=native_high_shifted_contacts s j (cap j)
 have ad':rationalDerivative (a*shiftedV y)=0∨0≤ord x (rationalDerivative (a*shiftedV y)):=by
  dsimp only[a,shiftedV]
  rw[← map_mul,rationalDerivative_extend,ix]
  exact extended_order_at_least _ _ 0 (ad.imp_right ((Int.natCast_nonneg _).trans ·))
 let R:=ext (planeMap (C d.gamma)*d.R)
 have line:Q₀*shiftedV y+shiftedP y=M*(a*R^2):=by
  rw[vY,pY,e₁]
  have hl:=d.line
  rw[d.polar_eq] at hl
  simpa only [Q₀,v,P₀,M,a,R,map_mul,map_add,map_pow] using congrArg ext hl
 have ap:1≤ord x a:=by
  dsimp only[a]
  rw[ix,extended_polynomial_order,← eq_rootMultiplicity_map (jK).injective]
  have hh:=(rootMultiplicity_pos D.g2_ne_zero).mpr (show (D.gj 2).IsRoot (BinaryIRSProfile.domain j) from root)
  omega
 have ze:c₀=0:=by rw[credit,two];decide
 have odd:= (square_places d p0 bn qn p2 q2 r2 cap primitive x).2.1
 change 5*c₀+ord x a%2≤ord x k+ord x u+ord x Q₀+5*i₀ at odd
 have par:=pair_order66 d (native_determinant_nonzero s p q r p2 q2 r2)
    (native_shifted_quotient_nonzero s p0 q r q2 r2) (nz _ qn) x
 constructor
 case right =>
  have g:2≤ord x a∨2≤ord x b:=by omega
  dsimp only[a,b] at g
  rw[ix,extended_polynomial_order,extended_polynomial_order,← eq_rootMultiplicity_map (jK).injective,
    ← eq_rootMultiplicity_map (jK).injective] at g
  omega
 change 4≤ord x a+2*(ord x k+ord x u+ord x Q₀+4*i₀-6*c₀)
 simp only [low,ze,mul_zero,add_zero,zero_add,sub_zero] at odd pC mC kC ⊢
 exact even_cost68 x aN mN qN me ap (by linarith only[b1,me,abOrd]) pC m0 mC kC uC deep ad' line odd par
def squareBounds53 (t n m v z exc:ℤ):Prop:=
 (∀ e₂ f₁:ℤ,0≤z→0≤e₂→e₂=exc→e₂+3*v≤268689→e₂≤78000→0≤f₁→e₂≤f₁→
 (2504*z+1768*(n+m+e₂)+586*v≤390366350+494*f₁ ∧
 1047612252212+957971*z≤4000000*t+6336016*n+2948055*m-3496825*v+250283*f₁-237384*e₂)) ∧
 (∀ e₂ f₁:ℤ,0≤z→0≤e₂→e₂=exc→e₂+3*v≤268689→78000≤e₂→0≤f₁→e₂≤f₁→
 (2214*z+1588*(n+m+e₂)+408*v≤395347460+494*f₁ ∧
 1063095009691+819469*z≤4000000*t+6940772*n+3296889*m-3746931*v+294075*f₁-84369*e₂))
def BetaObjective (D:KerD45Data):Prop:=
  squareBounds53 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
   (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card ∧ D.gj 1≠0 ∧
   ∀ j∈nativeExceptionalTwoSites D, 2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) ∨
      2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j)
set_option maxHeartbeats 4000000 in
private theorem project (t k e l n m v z exc:ℤ) (hn:0≤ n) (hm:0≤ m) (hv:0≤ v)
  (hw:t+2*(n+m)<518751) (hz:z≤ t) (hl:l=n+m) (first:6*v≤ k+e+4*l)
  (pair:4*v+2*z≤k+e+6*l) (second:5*v+z≤ k+e+5*l) (upper:k+e≤4*t-1048576)
  (third:6*v≤ e+2*t+2*l) (odd:5*v+z≤ e+2*t+3*l) (noCross:1000000*t+2436490*n+1218181*m-1087331*v-67688*z<295421*1000000)
  (noLead:1000000*t+2490636*n+1245221*m-1108016*v-63613*z<297708*1000000)
  (noLow:1000000*t+2157363*n+1078506*m-1072975*v-131578*z<277187*1000000)
  (strong:4*exc≤t+2*(4*t-1048576+4*l-6*v))
  (cap:k+e≤6*t+2*l-2097152∨e≤2*t-1048576):
  squareBounds53 t n m v z exc:=by
 subst l
 constructor <;> intro e₂ f₁ sz nn _ high bracket nf cash <;>
   rcases cap with c|c <;> constructor <;> linarith
private theorem upper {D:KerD45Data} (S:KerD45Syzygy D)
  (q r:K[X]) (qn:q≠0) (un:nativeShiftedQuotient S q r≠0)
  (capr:(r.natDegree:ℤ)≤(D.W_F:ℤ)-5242874+3*wY-1)
  (capq:(q.natDegree:ℤ)≤(D.W_F:ℤ)-5242874)
  (epcap:max 0 (spatialDegree (planeValue S)-wY)≤1048576)
  (k l:ℤ) (kl: -2*l≤ k)
  (kcap:k+max 0 (spatialDegree (planeValue S)-wY)+5≤2*((D.W_F:ℤ)-5242874)):
  k+spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤4*((D.W_F:ℤ)-5242874)-1048576 ∧
  (k+spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤6*((D.W_F:ℤ)-5242874)+2*l-2097152 ∨
   spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤2*((D.W_F:ℤ)-5242874)-1048576):=by
 let v:=planeValue S
 let p:=planeMap r+planeMap q*v^2
 have pn:p≠0:=fun z=> un (by change p/(planeMap Ndom)^2=0;rw[z,zero_div])
 have de:spatialDegree (planeMap q*nativeShiftedQuotient S q r)=
   (q.natDegree:ℤ)+spatialDegree p-4194304:=by
  rw[spatialDegree_mul (nz _ qn) un,spatialDegree_algebraMap]
  change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
  rw[spatialDegree_div pn (pow_ne_zero _ Mn),spatialDegree_pow Mn,spatialDegree_algebraMap,locator_degree]
  norm_num
  ring
 rw[de]
 have nn:(wY:ℤ)=1048575:=by decide
 have hp:spatialDegree p≤ r.natDegree ∨
   spatialDegree p≤ q.natDegree+2*spatialDegree v:=by
  by_cases vn:v=0
  ·left
   unfold p
   rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
  ·have h:=spatialDegree_add_le pn
   change spatialDegree p≤ max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
   rw[spatialDegree_algebraMap,spatialDegree_mul (nz _ qn) (pow_ne_zero _ vn),
    spatialDegree_algebraMap,spatialDegree_pow vn] at h
   exact le_max_iff.mp h
 rcases hp with first|second
 ·have ep:=le_max_left (0:ℤ) (spatialDegree (planeValue S)-wY)
  refine ⟨?_,Or.inr ?_⟩<;>linarith only[kcap,first,capr,capq,nn,ep]
 ·have ep:=le_max_right (0:ℤ) (spatialDegree v-wY)
  change k+max 0 (spatialDegree v-wY)+5≤2*((D.W_F:ℤ)-5242874) at kcap
  change max 0 (spatialDegree v-wY)≤1048576 at epcap
  refine ⟨?_,Or.inl ?_⟩<;>linarith only[second,capq,kcap,ep,epcap,nn,kl]
theorem nonzero_square_objective {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cap: ∀ i,D.k i≤3)
  (zcap:(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree≤D.W_F+1-5242875)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751):
  CrossObjective6430 D∨BetaObjective D:=by
 let a:=planeMap (D.gj 2)
 let k:=nativeDeterminantValue p q r
 let u:=nativeShiftedQuotient s q r
 let Q:=planeMap q
 let lead:=((D.gj 2).map jK).roots.toFinset
 let set:=(support (ext Q) ∪ (support (ext k) ∪ support (ext u))) ∪
   (support (ext a) ∪ (lead ∪ alphaThreeSites D))
 have kn:=native_determinant_nonzero s p q r p2 q2 r2
 have un:=native_shifted_quotient_nonzero s p0 q r q2 r2
 have cs:support (ext k) ∪ support (ext u) ⊆ set:=
  Finset.subset_union_right.trans Finset.subset_union_left
 have ks:=sum_extension k kn set (Finset.subset_union_left.trans cs)
 have us:=sum_extension u un set (Finset.subset_union_right.trans cs)
 have qs:=sum_extension Q (nz _ qn) set (Finset.subset_union_left.trans Finset.subset_union_left)
 have co:lead ∪ alphaThreeSites D ⊆ set:=
  Finset.subset_union_right.trans Finset.subset_union_right
 have three:=sum_three_credit D cap set (Finset.subset_union_right.trans co)
 have slots:=sum_allowance_le D set
 let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
   (Finset.subset_union_left.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[extended_polynomial_order];omega
 have row (x:L):=square_places d p0 bn qn p2 q2 r2 cap primitive x
 have pair (x:L):4*alphaThreeCredit D x+2*odd x≤
    ord x (ext k)+ord x (ext u)+ord x (ext Q)+6*squarePolarAllowance D x:=by
  exact pair_round66 _ _ _ (ord x (ext a)) (by unfold squarePolarAllowance;split<;>decide)
    (by unfold alphaThreeCredit;split<;>decide) (pair_order66 d kn un (nz _ qn) x) (row x).2.1
 let exset:=(nativeExceptionalTwoSites D).map nativeDomainEmbedding
 have aroot (j:I) (hj:j∈nativeExceptionalTwoSites D):
    jK (BinaryIRSProfile.domain j)∈lead:=by
  apply Multiset.mem_toFinset.mpr
  exact (mem_roots ((Polynomial.map_ne_zero_iff (jK).injective).mpr D.g2_ne_zero)).mpr (by
    change eval (jK (BinaryIRSProfile.domain j)) ((D.gj 2).map jK)=0
    rw[eval_map_apply,(Finset.mem_filter.mp hj).2.2,map_zero])
 have es:exset⊆set:=by
  intro x hx
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hx
  exact co (Finset.mem_union_left _ (aroot j hj))
 have extra (x:L): (if x∈exset then (4:ℤ) else 0) ≤
    ord x (ext a)+2*(ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*squarePolarAllowance D x-
      6*alphaThreeCredit D x):=by
  split
  next hx=>
   obtain ⟨j,hj,ix⟩:=Finset.mem_map.mp hx
   exact (even_site68 d p0 bn qn p2 q2 r2 cap primitive x j ix.symm hj).1
  next =>
   have aa:0≤ord x (ext a):=by dsimp only[a];rw[extended_polynomial_order];positivity
   exact add_nonneg aa (mul_nonneg (by decide) (sub_nonneg.mpr (row x).1))
 have ax:=sum_extension a (nz _ D.g2_ne_zero) set
  (Finset.subset_union_left.trans Finset.subset_union_right)
 have mass:=Finset.sum_le_sum (s:=set) (fun x _=>extra x)
 rw[← Finset.sum_filter,show set.filter (fun x=> x∈exset)=exset from
   Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr es),Finset.sum_const,
   nsmul_eq_mul,show exset.card=(nativeExceptionalTwoSites D).card from Finset.card_map _] at mass
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ax,ks,us,qs,three] at mass
 have enough (j:I) (hj:j∈nativeExceptionalTwoSites D):
    2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) ∨
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j):=
  (even_site68 d p0 bn qn p2 q2 r2 cap primitive _ j rfl hj).2
 have joint:=Finset.sum_le_sum (s:=set) (fun x _=>pair x)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,qs,three,osum] at joint
 have h:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).1)
 have h₂:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.1)
 have h₃:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.2.1)
 have h₄:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.2.2)
 change (∑ x∈set,6*alphaThreeCredit D x) ≤
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*squarePolarAllowance D x) at h
 change (∑ x∈set,(5*alphaThreeCredit D x+odd x)) ≤
  ∑ x∈set,(ord x (ext k)+ord x (ext u)+ord x (ext Q)+5*squarePolarAllowance D x) at h₂
 change (∑ x∈set,6*alphaThreeCredit D x) ≤
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+2*squarePolarAllowance D x) at h₃
 change (∑ x∈set,(5*alphaThreeCredit D x+odd x)) ≤
  ∑ x∈set,(ord x (ext u)+3*ord x (ext Q)+3*squarePolarAllowance D x) at h₄
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,ks,us,qs,three,osum] at h h₂ h₃ h₄
 let t:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 have w:(wY:ℤ)=1048575:=by decide
 have kc:spatialDegree k+ε+5≤2*t:=by
  have hk:=native_wronskian_quotient_cap s kn p2 q2 r2
  change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at hk
  unfold t;linarith only[hk]
 have ep:ε≤1048576:=by
  have hk: -2*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree k:=native_determinant_degree_lower s p q r p2 q2 r2
  change D.W_F+1-5242875+2*(D.n0+D.n1)<518751 at width
  unfold t at kc
  clear * - kc hk width;omega
 have qc:(q.natDegree:ℤ)≤ t:=by
  have hq:=native_square_middle_q_degree bn qn d.q_square
  have ha:=D.natDegree_gj_le 2
  have hb:=D.natDegree_gj_le 1
  have lo:=D.hWF_lo
  change 5242875≤ D.W_F+1 at lo
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at ha
  change (D.gj 1).natDegree≤ D.W_F+1-3145725 at hb
  unfold t;clear * - hq ha hb lo;omega
 have hi:=upper s q r qn un (native_r_wronskian_degree_cap s r r2) qc ep
  (spatialDegree k) l (native_determinant_degree_lower s p q r p2 q2 r2) kc
 have hu:spatialDegree k+(spatialDegree Q+spatialDegree u)≤4*t-1048576:=by
  rw[spatialDegree_mul (nz _ qn) un] at hi;exact hi.1
 change (∑ x∈set,squarePolarAllowance D x)≤ l at slots
 rw[spatialDegree_mul (nz _ qn) un] at hi
 have ql:spatialDegree Q≤t:=by unfold Q;rw[spatialDegree_algebraMap];exact qc
 have hz:z≤t:=by
  have lo:=D.hWF_lo
  change 5242875≤D.W_F+1 at lo
  unfold z t;clear * - zcap lo;omega
 by_cases matchCross:295421*1000000≤1000000*t+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*z
 ·exact Or.inl (Or.inl matchCross)
 by_cases matchLead:297708*1000000≤1000000*t+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-1108016*(D.n3:ℤ)-63613*z
 ·exact Or.inl (Or.inr (Or.inl matchLead))
 by_cases matchLow:277187*1000000≤1000000*t+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-1072975*(D.n3:ℤ)-131578*z
 · left
   right;right;left
   exact le_trans matchLow (le_add_of_nonneg_right (by positivity))
 right
 have leadcap:spatialDegree a≤t:=by
  have ha:=D.natDegree_gj_le 2
  have lo:=D.hWF_lo
  change 5242875≤ D.W_F+1 at lo
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at ha
  unfold a t;rw[spatialDegree_algebraMap];omega
 have strong:4*((nativeExceptionalTwoSites D).card:ℤ)≤t+2*(4*t-1048576+4*l-6*D.n3):=by
  linarith only [mass,leadcap,slots,hu]
 refine ⟨?_,bn,enough⟩
 exact project t (spatialDegree k) (spatialDegree Q+spatialDegree u) l D.n0 D.n1 D.n3 z (nativeExceptionalTwoSites D).card
  (by positivity) (by positivity) (by positivity)
  (by unfold t;norm_num[wY] at width;omega) hz (by simp[l])
  (by linarith only[h,slots]) (by linarith only[joint,slots]) (by linarith only[h₂,slots]) hu (by linarith only[h₃,slots,ql]) (by linarith only[h₄,slots,ql]) (lt_of_not_ge matchCross) (lt_of_not_ge matchLead) (lt_of_not_ge matchLow) strong hi.2
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.Square6430
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407TerminalResultant (planeMap planeValue)
section
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
theorem payment_of_flat_beta6430 (hq:q=1∨q=2) (window:ResidualWindow f)
  (derivativeGate:B6407SmallGateOrdinary.DerivativeGate f)
  (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)≤314489000+1210*count f.k 3)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤518750)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤318450000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (p0:s.P0=0)
  {p Q r:K[X]} (data:NativeFlatBetaData s p Q r) (G:PlaceInputs d.D p Q r)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (no:¬BetaDirect6430.J60.other d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have width:d.D.W_F+1-5*wY+2*(d.D.n0+d.D.n1)<518751:=by
  rw[d.weight,counts.1,counts.2.1]
  norm_num[wY]
  omega
 have threeCount:(three f).card=count f.k 3:=rfl
 have triples:count f.k 3≤89563:=by clear * - threeCount ev;omega
 exact BetaDirect6430.beta_direct_close_6430 hq f window.lower (le_trans window.weightCap (by decide))
  (window.height.trans (Nat.mul_le_mul_right _ (by decide))) cap sh69 plane tight42 (by omega) derivativeGate (by omega)
  (by omega) (by omega) den red S P Az native gap d s p0
  (native_M21_nonzero_of_middle s G.middle width) data G stable no
end
section
open BetaKernel.NativeTypes
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
theorem pure_eq72 {p:K[X]} {a:Finset I}
    (d:NativeAt f z p a):AlphaTerminalLog6430.pureFive72 d.D=B64TopBand70.pureFive72 f:=by
 ext i
 simp only [AlphaTerminalLog6430.pureFive72,B64TopBand70.pureFive72,Finset.mem_filter,d.orders,
    d.slopeFibre i,d.oddStable i 3 (Or.inl rfl),d.oddStable i 5 (Or.inr rfl),d.shift4Stable72 i]

theorem one_eq71 {p:K[X]} {a:Finset I}
    (d:NativeAt f z p a):AlphaTerminalLog6430.narrowOne71 d.D=B64TopBand70.ones f:=by
 ext i
 rw[AlphaTerminalLog6430.narrowOne71,B64TopBand70.ones,Finset.mem_filter,Finset.mem_filter]
 simp only [Finset.mem_univ,true_and,d.orders,ne_eq,d.slopeFibre i,d.oddStable i 5 (.inr rfl)]
 by_cases na:B6407LabelFibre.exceptional f i
 ·simp [na]
 ·rw [d.slopeDegree71 i na]

theorem payment_of_cross6430 (hq:q=1∨q=2) (window:ResidualWindow f)
  (gate:DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤518750)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤318450000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (clean:B6407LowTangent.CubicJetsStable f z)
  (ready:Outer72.Ready f S) (hzS:z∈S)
  (row:CrossObjective6430 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 unfold DerivativeGate at gate
 unfold CrossObjective6430 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,← B6407H16Total.exceptional_eq_native d] at row
 rcases freshSplit64 hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 rcases row with row | row | row | row | row | row | row | row | row | (row | row | row | row | row | row | row | row | row | row | row) | (row | row | row | row | row | row | row)
 ·have pass:=B6430CrossDirectShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6430CrossDirectShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6432CrossCompanionShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6432CrossCompanionShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6438LowerCrossShear.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6438LowerCrossShear.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6440Quotient.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6440Quotient.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6439Fourth3.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6439Fourth3.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6439Fourth4.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6439Fourth4.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6450Supplement0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6450Supplement0.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6450Supplement1.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6450Supplement1.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6440Product.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6440Product.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6443XX.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6443XX.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6449Fresh.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6449Fresh.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6449Plain.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6449Plain.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossPb.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossPb.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossNq.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossNq.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossNr.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossNr.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossMu.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossMu.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B63CrossLo.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B63CrossLo.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B64CrossResidue.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B64CrossResidue.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B65CrossExtra.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B65CrossExtra.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B66CrossExtra.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B66CrossExtra.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6447Even.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6447Even.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·have pass:=B6461Even.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B6461Even.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·rw[B64CrossE8.narrow_eq65 d] at row
  have pass:=B64CrossE8.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (thinTwos46 f).card (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg _) (B64CrossE8.thin_count65 f) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B64CrossE8.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·rw[B69CrossRight.narrow_eq65 d] at row
  have pass:=B69CrossRight.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (thinTwos46 f).card (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (Int.natCast_nonneg _) (B69CrossRight.thin_count65 f) row
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B69CrossRight.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·rw[B64CrossE8.narrow_eq65 d,one_eq71 d,pure_eq72 d] at row
  obtain ⟨small,room,cut⟩:=row
  have size:(B64TopBand70.extra f).card≤35000:=by
   rw[B64TopBand70.extra_card]
   have:=B64TopBand70.ones_count f
   omega
  obtain ⟨hE,gateE,hd,safe⟩:=ready
  have oc:((Outer72.spots d.D).card:ℤ)≤hE.natDegree:=
    Int.ofNat_le.mpr (Outer72.spot_max d (safe z hzS).1 (safe z hzS).2)
  have mm:(B64TopBand70.ones f).card≤35000:=by
    rw[B64TopBand70.extra_card] at size;clear * - size;omega
  have pass:=B64TopBand70.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (thinTwos46 f).card (B64TopBand70.ones f).card (B64TopBand70.pureFive72 f).card hE.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast mm) (by exact_mod_cast hd)
   (by linarith only[room]) (by linarith only[cut,oc])
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B64TopBand70.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap size hE gateE hd (fun z hz=>(safe z hz).1) pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·rw[B64CrossE8.narrow_eq65 d] at row
  obtain ⟨small,room,cut⟩:=row
  have pass:=B64SharpThin69.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (thinTwos46 f).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by omega) (by linarith only[room]) (by linarith only[cut])
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B64SharpThin69.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap (by omega) pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
 ·obtain ⟨room,cut⟩:=row
  have thin:=Finset.card_le_card (B64FlatSquare69.thin_le65 f)
  rw[B64FlatSquare69.excTwo_card_eq] at thin
  have small:(thinTwos46 f).card≤268688:=by omega
  have pass:=B64FlatSquare69.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (thinTwos46 f).card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by omega) (Int.natCast_nonneg _) (by omega) (by omega) (by omega)
   (by linarith only[room]) (by linarith only[cut])
  obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
   B64FlatSquare69.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap small pass
  refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
end
section
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open BetaDirect6430
open BetaKernel.NativeTypes in
private theorem square_odd54 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
 (nativeExceptionalTwoSites d.D).card≤(eligible46 f).card+(denominator (d.D.gj 2)).natDegree:=by
 let D:=d.D
 let L:=AlgebraicClosure K
 let g:=algebraMap K L
 let p:=(D.gj 2).map g
 let U:=nativeExceptionalTwoSites D
 let V:=U \ eligible46 f
 let S:=V.map nativeDomainEmbedding
 have sub:S⊆p.roots.toFinset:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  apply Multiset.mem_toFinset.mpr
  have nz:p≠0:=(Polynomial.map_ne_zero_iff g.injective).mpr D.g2_ne_zero
  apply (mem_roots nz).mpr
  change eval (g (BinaryIRSProfile.domain i)) ((D.gj 2).map g)=0
  rw[eval_map_apply,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.2,map_zero]
 have bound:S.card≤∑x∈S,p.rootMultiplicity x%2:=by
  rw[show S.card=(∑ _x∈S,(1:ℕ)) by simp]
  apply Finset.sum_le_sum
  intro x hx
  have pos:p.rootMultiplicity x>0:=by
   rw[←count_roots];exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (sub hx))
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have ht:=(Finset.mem_sdiff.mp hi).1
  have miss:=(Finset.mem_sdiff.mp hi).2
  have hole:¬2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
   intro n
   apply miss
   change i∈nativeExceptionalTwoSites d.D at ht
   rw[nativeExceptionalTwoSites_fibre] at ht
   obtain ⟨two,ex⟩:=(Finset.mem_filter.mp ht).2
   exact Finset.mem_union_left _ (hit_even54 d i (by rw[←d.orders];exact two) ((d.slopeFibre i).mp ex) n)
  unfold p at pos ⊢
  rw[show nativeDomainEmbedding i=g (BinaryIRSProfile.domain i) from rfl,
    ←eq_rootMultiplicity_map g.injective] at pos ⊢
  clear * - pos hole
  omega
 have eq:=reduced_leading_degree_eq_odd_sum g (D.gj 2) D.g2_ne_zero p.roots.toFinset
  (Finset.Subset.refl _)
 have low:V.card≤(denominator (D.gj 2)).natDegree:=by
  rw[eq,←show S.card=V.card from Finset.card_map _]
  exact bound.trans (Finset.sum_le_sum_of_subset sub)
 have partition:U.card=V.card+(U ∩ eligible46 f).card:=(Finset.card_sdiff_add_card_inter U (eligible46 f)).symm
 have lr:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=U) (s₂:=eligible46 f)))
 change U.card≤(eligible46 f).card+(denominator (D.gj 2)).natDegree
 omega
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
set_option maxHeartbeats 900000 in
theorem payment_of_square_beta6430 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤518750)
  (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)≤315250000+1197*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:Square6430.BetaObjective d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 unfold Square6430.BetaObjective at row
 obtain ⟨row,bn,enough⟩:=row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have height:=window.height
 have ht:=window.lower
 have eq:(three f).card=count f.k 3:=rfl
 have ex:(nativeExceptionalTwoSites d.D).card=exceptionalCount f:=by
  rw[nativeExceptionalTwoSites_fibre,B6407H16Total.exceptional_eq_native d]
  rfl
 have cov:(nativeExceptionalTwoSites d.D).card≤(eligible46 f).card:=by
  apply Finset.card_le_card
  intro i hi
  apply Finset.mem_union_left
  obtain ⟨two,root⟩:=(Finset.mem_filter.mp hi).2
  rcases enough i hi with aa|bb
  ·rw[nativeExceptionalTwoSites_fibre] at hi
   exact hit_even54 d i (by rw[←d.orders];exact two)
     ((d.slopeFibre i).mp (Finset.mem_filter.mp hi).2.2) aa
  ·have pos:=(rootMultiplicity_pos d.D.g2_ne_zero).mpr (show (d.D.gj 2).IsRoot (BinaryIRSProfile.domain i) from root)
   exact hit_thinTwos46 d i two bn (by omega) bb
 rw[ex] at cov
 have en:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤268689:=by clear * - ev eq;omega
 rcases (show (exceptionalCount f:ℤ)≤78000∨78000≤(exceptionalCount f:ℤ) by omega) with side|side
 ·have cash:(exceptionalCount f:ℤ)≤(selectedSmall67 f).card:=by
   rw[selectedSmall67_card]
   clear * - en side cov;omega
  have bill:=row.1 (exceptionalCount f) (selectedSmall67 f).card (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by rw[ex]) en side (Int.natCast_nonneg _) cash
  have oneBound:(markedOnesSmall67 f).card≤count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_shallowOnes.mp (Finset.mem_inter.mp hi).2).1⟩
  have twoBound:((selectedSmall67 f).card:ℤ)≤(markedTwosSmall67 f).card+(count f.k 1:ℤ):=by
   rw[credit_cardSmall67,Nat.cast_add]
   clear * - oneBound;omega
  have paid:SquarePayer60.AffinePassFor f den.natDegree false:=
   SquarePayer60.affinePass_of_common q hq (by clear * - ht;omega) (by clear * - upper;omega)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by clear * - plane ht;omega) (by clear * - en;omega)
    (by clear * - w;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by clear * - short ht;omega) en bill.1 (by linarith only[bill.2,twoBound])
  exact SquarePayer60.payment_6430_of_surplus hq f window.lower (le_trans window.weightCap (by decide)) height
   den red cap (by omega) (by omega) S P Az native gap
   (SquarePayer60.surplus_of_affine hq f window.lower height cap den red paid)
 ·have cash:(exceptionalCount f:ℤ)≤(selectedLarge67 f).card:=by
   rw[selectedLarge67_card]
   clear * - en side cov;omega
  have bill:=row.2 (exceptionalCount f) (selectedLarge67 f).card (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by rw[ex]) en side (Int.natCast_nonneg _) cash
  have oneBound:(markedOnesLarge67 f).card≤count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_shallowOnes.mp (Finset.mem_inter.mp hi).2).1⟩
  have twoBound:((selectedLarge67 f).card:ℤ)≤(markedTwosLarge67 f).card+(count f.k 1:ℤ):=by
   rw[credit_cardLarge67,Nat.cast_add]
   clear * - oneBound;omega
  have paid:SquareLarge67.AffinePassFor f den.natDegree false:=
   SquareLarge67.affinePass_of_common q hq (by clear * - ht;omega) (by clear * - upper;omega)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (by clear * - plane ht;omega) (by clear * - en;omega)
    (by clear * - w;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by clear * - short ht;omega) en bill.1 (by linarith only[bill.2,twoBound])
  exact SquareLarge67.payment_6430_of_surplus hq f window.lower (le_trans window.weightCap (by decide)) height
   den red cap (by omega) (by omega) S P Az native gap
   (SquareLarge67.surplus_of_affine hq f window.lower height cap den red paid)


theorem payment_of_pure_beta64 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤518750)
  (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)≤315250000+1197*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:Square6430.PureBetaObjective64 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 unfold Square6430.PureBetaObjective64 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have height:=window.height
 have ht:=window.lower
 have eq:(three f).card=count f.k 3:=rfl
 have ex:(nativeExceptionalTwoSites d.D).card=exceptionalCount f:=by
  rw[nativeExceptionalTwoSites_fibre,B6407H16Total.exceptional_eq_native d]
  rfl
 have cov:=square_odd54 d
 rw[ex,stable] at cov
 have en:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤268689:=by clear * - ev eq;omega
 have cash:(241132:ℤ)≤(selected60 f).card ∨
   (exceptionalCount f:ℤ)-den.natDegree≤(selected60 f).card:=by
  rw[selected60_card]
  clear * - cov;omega
 have bill:=row (exceptionalCount f) (selected60 f).card (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by rw[ex]) (by clear * - en;omega) (Int.natCast_nonneg _) cash
 have paid:SquarePure64.AffinePassFor f den.natDegree false:=
  SquarePure64.affinePass_of_common q hq (by clear * - ht;omega) (by clear * - upper;omega)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by clear * - plane ht;omega) (by clear * - en;omega)
   (by clear * - w;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by clear * - short ht;omega) en bill.1 (by linarith only[bill.2,Int.natCast_nonneg (tightMarked60 f).card])
 exact SquarePure64.payment_6430_of_surplus hq f window.lower (le_trans window.weightCap (by decide)) height
  den red cap (by omega) (by omega) S P Az native gap
  (SquarePure64.surplus_of_affine hq f window.lower height cap den red paid)
