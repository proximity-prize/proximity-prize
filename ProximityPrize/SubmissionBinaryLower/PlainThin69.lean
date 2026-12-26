import ProximityPrize.SubmissionBinaryLower.PlainThin69Core
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64PlainThin69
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5654000) (n3:(three f).card≤86240)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<76501)
  (hexc:(thinTwos46 f).card≤21500)
  (pass:AffinePassH41 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (thinTwos46 f).card):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=358490005*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (thinTwos46 f).card:=by
  unfold weight;have hA:A=1477380:=rfl
  rw[hA,h3];exact weight_affine (regular f).card _ _ _ _ _ part
 have roomS:1048575*25358≤weight f:=by
  have t:=pass.1;rw[← hW_eq,zero_mul,add_zero] at t; exact_mod_cast t
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477380:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*25353≤weight f-f.WF:=by
  have t:=pass.2.1;rw[← hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 have sr:q*25358≤T+1:=by dsimp only [T]; clear * - hq;omega
 have cr:q*25353≤T-H+1:=by dsimp only [T]; clear * - hq height;omega
 have lowG:(linearDimension 1048575 (weight f) 4352 q T 25358 1:ℤ)≤
   2*(Fintype.card (TotalSlots wY (weight f) 4352 q T 25358):ℤ):=by
  exact_mod_cast (linearDimension_bounds wY (weight f) 4352 q T 25358 (by decide) roomS).1
 have highG:2*(Fintype.card (TotalSlots wY (weight f-f.WF) 4351 q (T-H) 25353):ℤ)≤
   (linearDimension 1048575 (weight f-f.WF) 4351 q (T-H) 25353 2:ℤ):=by
  exact_mod_cast (linearDimension_bounds wY (weight f-f.WF) 4351 q (T-H) 25353 (by decide) roomC).2
 have se:(linearDimension 1048575 (weight f) 4352 q T 25358 1:ℤ)=sourcePart q h (weight f) d.natDegree:=by
  rw[gate2_src_linear_eq _ _ _ roomS sr]
  unfold sourcePart T; push_cast; ring
 have ce:(linearDimension 1048575 (weight f-f.WF) 4351 q (T-H) 25353 2:ℤ)=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[gate2_cof_linear_eq _ _ _ _ _ hWF_le hT roomC cr]
  unfold cofactorPart T; push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ _ pass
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
 have budget:(linearDimension 1048575 (weight f-f.WF) 4351 q (T-H) 25353 2:ℤ) +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*((feeRows 8888 4352 374 25358)*((T:ℤ)+4352*H+1)-168525648225*q)+
    ((thinTwos46 f).card:ℤ)*(13361540*((T:ℤ)+1)+489213447154*H)) <
   (linearDimension 1048575 (weight f) 4352 q T 25358 1:ℤ):=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.TightTests 8888 4352 374 25358 q (T+4352*H)):ℤ) =
   (feeRows 8888 4352 374 25358:ℤ)*((T:ℤ)+4352*H+1)-168525648225*q:=by
  have hc:q*(25358+4*4352)≤T+4352*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=B6402RegularSystem.card_tight_tests 8888 4352 374 25358 q (T+4352*H) (by decide) (by decide) hc
  have tm:B6402RegularSystem.tightRegJSum6 8888 4352 374 25358=1011153889350:=by decide
  rw[tm] at ct
  generalize Fintype.card (B6402RegularSystem.TightTests 8888 4352 374 25358 q (T+4352*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have td:=tail_debt f T H hT
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 4352 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.TightTests 8888 4352 374 25358 q (T+4352*H)) +
    Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 4352 29710 T H (fun _=> 2078)) +
    Fintype.card (TotalSlots wY (weight f-f.WF) 4351 q (T-H) 25353) <
   Fintype.card (TotalSlots wY (weight f) 4352 q T 25358) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 4352 29710 T H (fun _=> 2078) (fun _=>1)):=by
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
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 4352 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.TightTests (primaryDepth f (r j)) 4352 374 25358 q (T+4352*H))) +
    Fintype.card (ExceptionalRows49 ↥(thinTwos46 f) 4352 29710 T H (fun _=> 2078)) +
    Fintype.card (TotalSlots wY (weight f-wdeg wY f.F) 4351 q (T-mixed q f.F) 25353) <
   Fintype.card (TotalSlots wY (weight f) 4352 q T 25358) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H))) +
    Fintype.card (ExceptionalColumns49 ↥(thinTwos46 f) 4352 29710 T H (fun _=> 2078) (fun _=>1)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.TightTests (primaryDepth f (r j)) 4352 374 25358 q (T+4352*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.TightTests 8888 4352 374 25358 q (T+4352*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (TotalSlots wY (weight f-wdeg wY f.F) 4351 q (T-mixed q f.F) 25353) =
    Fintype.card (TotalSlots wY (weight f-f.WF) 4351 q (T-H) 25353):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(374:ℕ)=374:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧374=missDepth f i)∨(∃ j,e j=i∧2078=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈thinTwos46 f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=B6407MixedTotal.interpolate_clearedOrd69
  (J:=25358) (JB:=29710) (by decide:1<wY) (by decide) hT (by unfold weight;have hA:A=1477380:=rfl;rw[hA];have hn:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at hn;change _≤2097152 at hn;clear * - hexc n3 hn;change _/1048574≤29710;omega)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 374 f.k (primaryDepth f) (missDepth f)
  (fun _=> 374) (fun _=> 2078) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=>1) (fun _=> by decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤358672789*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge: (thinTwos46 f).card≤21500 ∧ (three f).card≤86240:=⟨hexc,n3⟩
 have qw:weightedSupportDegree Q wY≤45633264672:=cleaned_weight hi hcharge wt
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
    2*(8514:ℤ)*((Az z).card-(A:ℤ))≤422282000:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 8514 42766 (358672789*q) 45633264672 422282000
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost

end ProximityPrize.SubmissionBinaryLower.B64PlainThin69
