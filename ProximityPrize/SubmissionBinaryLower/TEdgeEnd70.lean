import ProximityPrize.SubmissionBinaryLower.BandPrice70
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option linter.all false
set_option Elab.async false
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
     ((thinTwos46 f).card:ℤ)*(3052350*((T:ℤ)+1)+5000000000000*q):=by
  have pt (i:I):
     (Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (Band70.length71 25371 4352 (top f i)) q T):ℤ)-
     Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (Band70.length71 25371 4352 (top f i)-5) q (T-H)) ≤
     (Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℤ)-
     Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)) +
     (if i∈thinTwos46 f then 3052350*((T:ℤ)+1)+5000000000000*q else 0):=by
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5664000) (n3:(three f).card≤90698)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (hexc:(extra f).card≤43000)
  (hE:K[X][X]) (gate:Outer72.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree≤421126) (mix73:7296*(extra f).card+320*hE.natDegree≤390120320) (safe:∀z∈S,Outer72.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:AffinePassH41 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (thinTwos46 f).card (ones f).card (pureFive72 f).card hE.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=204295345*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have oldW:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) ((thinTwos46 f).card+(ones f).card):=by
  unfold weight;have hA:A=1477060:=rfl
  rw[hA,h3,extra_card,←Nat.cast_add];exact weight_affine (regular f).card _ _ _ _ _ part
 let W:=weight f+320*hE.natDegree
 have hW_eq:(W:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)
    ((thinTwos46 f).card+(ones f).card)+320*hE.natDegree:=by
  unfold W;push_cast;rw[oldW]
 have roomS:1048575*25371≤W:=by
  have t:=pass.1;rw[← hW_eq,zero_mul,add_zero] at t;exact_mod_cast t
 have hWF_le:f.WF≤W:=by
  clear * - roomS hi;omega
 have roomC:1048575*25366≤W-f.WF:=by
  have t:=pass.2.1;rw[← hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 have sr:q*25371≤T+1:=by dsimp only [T];clear * - hq;omega
 have cr:q*25366≤T-H+1:=by dsimp only [T];clear * - hq height;omega
 have lowG:(linearDimension 1048575 (W) 4352 q T 25371 1:ℤ)≤
   2*(Fintype.card (TotalSlots wY (W) 4352 q T 25371):ℤ):=by
  exact_mod_cast (linearDimension_bounds wY (W) 4352 q T 25371 (by decide) roomS).1
 have highG:2*(Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366):ℤ)≤
   (linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ):=by
  exact_mod_cast (linearDimension_bounds wY (W-f.WF) 4351 q (T-H) 25366 (by decide) roomC).2
 have se:(linearDimension 1048575 (W) 4352 q T 25371 1:ℤ)=sourcePart q h (W) d.natDegree:=by
  rw[gate2_src_linear_eq _ _ _ roomS sr]
  unfold sourcePart T;push_cast;ring
 have ce:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25366 2:ℤ)=cofactorPart q H h (W) f.WF d.natDegree:=by
  rw[gate2_cof_linear_eq _ _ _ _ _ hWF_le hT roomC cr]
  unfold cofactorPart T;push_cast;ring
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
 have nr:Module.finrank K (Outer72.Batch hE 4352 160 19500000000 (205360759*q+1) H)≤
   4672*5*(160*hE.natDegree*(205360759*q+1)+19500000000*(320*(42*q))):=by
  exact (Outer72.batch_rank gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 320 height)) _))
 have nrI:(Module.finrank K (Outer72.Batch hE 4352 160 19500000000 (205360759*q+1) H):ℤ)≤outerCost q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold outerCost;push_cast at p;linarith only[p]
 have num_surp:
   (∑ i,Fintype.card (Pick (pad 25371) (primaryDepth f i) 4352 (top f i) (Band70.length71 25371 4352 (top f i)) q T)) +
    ((regular f).card*Fintype.card (B6402RegularSystem.TightTests 8892 4352 378 25371 q (T+4352*H)) +
      (ones f).card*Fintype.card (ShiftBound71.OneTests 12162 4352 3648 25371 (T+4352*H))) +
    Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 952 25371 T H (fun _=> 3648)) +
    Module.finrank K (Outer72.Batch hE 4352 160 19500000000 (205360759*q+1) H)+
    Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25366) <
   Fintype.card (TotalSlots wY (W) 4352 q T 25371) +
    (∑ i,Fintype.card (Pick (pad 25371-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (Band70.length71 25371 4352 (top f i)-5) q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 952 25371 T H (fun _=> 3648) (width72 (pureFive72 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,rone];push_cast at budget td totalRows ⊢;linarith only[lowG,highG,budget,td,totalRows,nrI]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 let e:↥(thinTwos46 f)→I:=Subtype.val
 have emem (i:↥(thinTwos46 f)):e i∈thinTwos46 f:=i.property
 have eonto (i:I) (hi:i∈thinTwos46 f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(thinTwos46 f)):∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (width72 (pureFive72 f) i) H∧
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
    Module.finrank K (Outer72.Batch hE 4352 160 19500000000 (205360759*q+1) H)+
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
 have lm:W+(25371-4)*421126<2*19500000000:=by
  unfold W weight
  have hA:A=1477060:=rfl
  rw[hA];clear * - hexc n3 rcap deg mix73;exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (Nat.sub_le _ 1) _) _) (by change _+25367*421126 < _;linarith)
 have ln:T+(25371-4)*H<205360759*q+1:=by
  unfold T;clear * - height;omega
 have hwcap:wdeg wY f.F≤421126+5*wY:=by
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
 have wt:weightedSupportDegree Q wY+2*378*(regular f).card≤weight f+320*hE.natDegree+4352*(f.WF-(wY-1)):=by
  exact wt₀
 have rcard:(regular f).card+(ones f).card≤2097152:=by
  have hs:=ones_count f;clear * - hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤204478129*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge: 7296*(extra f).card+320*hE.natDegree≤390120320∧(three f).card≤90698:=⟨mix73,n3⟩
 have qw:weightedSupportDegree Q wY≤45989898368:=cleaned_weight hi hcharge wt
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
    2*(8514:ℤ)*((Az z).card-(A:ℤ))≤740456320:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) mix73 wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 8514 42779 (204478129*q) 45989898368 740456320
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.B64TopBand70
