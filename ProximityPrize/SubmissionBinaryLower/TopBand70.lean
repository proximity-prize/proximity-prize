import ProximityPrize.SubmissionBinaryLower.BandPrice70
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open uia (Pick pad all_pick uAmo)

noncomputable def top {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
  if i∈udc f then 952 else 4352
theorem uCn4 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (hH:H≤42*q) :
   ((∑i,Fintype.card (Pick (pad 25275) (primaryDepth f i) 4352 (top f i) (uia.uo0 25275 4352 (top f i)) q T):ℕ):ℤ)-
     ((∑i,Fintype.card (Pick (pad 25275-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25275 4352 (top f i)-5) q (T-H)):ℕ):ℤ) ≤
   ((∑i,Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℕ):ℤ)-
     ((∑i,Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):ℕ):ℤ) +
     ((udc f).card:ℤ)*(2889150*((T:ℤ)+1)+5000000000000*q) := by
  have pt (i:I):
     (Fintype.card (Pick (pad 25275) (primaryDepth f i) 4352 (top f i) (uia.uo0 25275 4352 (top f i)) q T):ℤ)-
     Fintype.card (Pick (pad 25275-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25275 4352 (top f i)-5) q (T-H)) ≤
     (Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℤ)-
     Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)) +
     (if i∈udc f then 2889150*((T:ℤ)+1)+5000000000000*q else 0) := by
    by_cases h:i∈udc f
    · have hk:=(exc_site f i h).1
      have nr:i∉regular f:=fun a=>(Finset.mem_filter.mp a).2.2 (exc_site f i h).2.1
      have nt:i∉three f:=fun a=>(by decide:(2:ℕ)≠3) (hk.symm.trans (Finset.mem_filter.mp a).2)
      have em:primaryDepth f i=12162:=by simp[primaryDepth,nr,nt,h,extra]
      have et:top f i=952:=if_pos h
      rw[et,em,hk,if_pos h,uia.uo0,if_pos (by decide)]
      exact uAmo q T H hH
    have lim:primaryDepth f i≤12200:=by
      by_cases h1:i∈ones f
      · rw[(u7m f i h1).2.2.2.2.1];decide
      · simp only[primaryDepth,extra,Finset.mem_union,h,h1,or_self,ite_false]
        split_ifs <;> omega
    have et:top f i=4352:=if_neg h
    rw[et,if_neg h,add_zero,uia.uo0,if_neg (by decide),all_pick _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
    have extra:Fintype.card (Pick (pad 25275-f.k i) (primaryDepth f i-f.k i) 4351 4352 29622 q (T-H))=
        Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):=by
      refine uia.same (uia.picked _ _ _ _ _ _ _) (uia.seeds _ _ _ _) ?_
      rintro ⟨⟨k,j,a,b⟩,i'⟩
      simp only[uia.Cell,uia.depth,uia.chosen,uia.within,ukq.localWeight,pad]
      omega
    rw[extra]
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
  rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul] at h
  simp only[ugg] at h
  exact h

end ProximityPrize.SubmissionBinaryLower.une



namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open uia (Pick pad all_pick uAmo)
private theorem cap320 {r n e d : ℕ} (hr:r+n≤2097152) (hn:n≤96465) (hc:7296*e+320*d≤550000000) :
  2*(8514*1476660+378*r+1996*n+3648*e)-1+320*d+(25275-4)*428621<2*19211927712 := by
 have hs:=Nat.sub_le (2*(8514*1476660+378*r+1996*n+3648*e)) 1
 linarith only[hr,hn,hc,hs]
private theorem cap950 {r n e d : ℕ} (hr:r+n≤2097152) (hn:n≤96465) (hc:7296*e+950*d≤550000000) :
  2*(8514*1476660+378*r+1996*n+3648*e)-1+950*d+(25275-4)*428621<2*19211927712 := by
 have hs:=Nat.sub_le (2*(8514*1476660+378*r+1996*n+3648*e)) 1
 linarith only[hr,hn,hc,hs]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (hexc:(extra f).card≤51000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree≤428621) (mix73:7296*(extra f).card+320*hE.natDegree≤550000000) (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card (ones f).card (uo7 f).card hE.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=174339224*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=ugn f kcap
 have oldW:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) ((udc f).card+(ones f).card):=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3,extra_card,←Nat.cast_add];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+320*hE.natDegree
 have hW_eq:(W:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)
    ((udc f).card+(ones f).card)+320*hE.natDegree:=by
  unfold W;push_cast;rw[oldW]
 have roomS:1048575*25275≤W:=by
  have t:=pass.1;rw[← hW_eq,zero_mul,add_zero] at t; exact_mod_cast t
 have hWF_le:f.WF≤W:=by
  clear * - roomS hi;omega
 have roomC:1048575*25270≤W-f.WF:=by
  have t:=pass.2.1;rw[← hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 have sr:q*25275≤T+1:=by dsimp only [T]; clear * - hq;omega
 have cr:q*25270≤T-H+1:=by dsimp only [T]; clear * - hq height;omega
 have lowG:(linearDimension 1048575 (W) 4352 q T 25275 1:ℤ)≤
   2*(Fintype.card (TotalSlots wY (W) 4352 q T 25275):ℤ):=by
  exact_mod_cast (uki wY (W) 4352 q T 25275 (by decide) roomS).1
 have highG:2*(Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25270):ℤ)≤
   (linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25270 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 4351 q (T-H) 25270 (by decide) roomC).2
 have se:(linearDimension 1048575 (W) 4352 q T 25275 1:ℤ)=sourcePart q h (W) d.natDegree:=by
  rw[un8 _ _ _ roomS sr]
  unfold sourcePart T; push_cast; ring
 have ce:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25270 2:ℤ)=cofactorPart q H h (W) f.WF d.natDegree:=by
  rw[un5 _ _ _ _ _ hWF_le hT roomC cr]
  unfold cofactorPart T; push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(4352+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(4351+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 4352 q T r1
  have b:=udb (primaryDepth f i-f.k i) 4351 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25270 2:ℤ) +
   2*outerCost q hE.natDegree +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((ones f).card:ℤ)*(55181472*((T:ℤ)+4352*H+1)) +
    ((regular f).card:ℤ)*((feeRows 8892 4352 378 25275)*((T:ℤ)+4352*H+1)-168941361645*q)+
    ((udc f).card:ℤ)*(2889150*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+656297463744*H) - ((uo7 f).card:ℤ)*16780800*((T:ℤ)+1)) <
   (linearDimension 1048575 (W) 4352 q T 25275 1:ℤ):=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 8892 4352 378 25275 q (T+4352*H)):ℤ) =
   (feeRows 8892 4352 378 25275:ℤ)*((T:ℤ)+4352*H+1)-168941361645*q:=by
  have hc:q*(25275+4*4352)≤T+4352*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 8892 4352 378 25275 q (T+4352*H) (by decide) (by decide) hc
  have tm:ubo.usd 8892 4352 378 25275=1013648169870:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 8892 4352 378 25275 q (T+4352*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have rone:(Fintype.card (uom.OneTests 12162 4352 3648 25275 (T+4352*H)):ℤ) =
    55181472*((T:ℤ)+4352*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=tail_debt f (uo7 f) (uDAx f) T H hT
 have totalRows:=uCn4 f T H height
 have nr:Module.finrank K (uiU.Batch hE 4352 160 19211927712 (175400606*q+1) H)≤
   4513*5*(160*hE.natDegree*(175400606*q+1)+19211927712*(320*(42*q))):=by
  exact (uiU.batch_rank78 gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 320 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 4352 160 19211927712 (175400606*q+1) H):ℤ)≤outerCost q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold outerCost;push_cast at p;linarith only[p]
 have num_surp:
   (∑ i,Fintype.card (Pick (pad 25275) (primaryDepth f i) 4352 (top f i) (uia.uo0 25275 4352 (top f i)) q T)) +
    ((regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25275 q (T+4352*H)) +
      (ones f).card*Fintype.card (uom.OneTests 12162 4352 3648 25275 (T+4352*H))) +
    Fintype.card (ud2 ↥(udc f) 952 25275 T H (fun _=> 3648)) +
    Module.finrank K (uiU.Batch hE 4352 160 19211927712 (175400606*q+1) H)+
    Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25270) <
   Fintype.card (TotalSlots wY (W) 4352 q T 25275) +
    (∑ i,Fintype.card (Pick (pad 25275-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25275 4352 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 952 25275 T H (fun _=> 3648) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,rone];push_cast at budget td totalRows ⊢;linarith only[lowG,highG,budget,td,totalRows,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)→I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (uty (uo7 f) i) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  by_cases p:i.val∈uo7 f
  ·rw[uty,if_pos p]
   exact uDAl f le_rfl _ p
  ·rw[uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 obtain ⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7m f (o j) (omem j)
 let hybrid:Fin (regular f).card ⊕ Fin (ones f).card → I:=Sum.elim r o
 let layer:Fin (regular f).card ⊕ Fin (ones f).card → ℕ:=Sum.elim (fun _=>378) (fun _=>3648)
 have num_full:
   (∑ i,Fintype.card (Pick (pad 25275) (primaryDepth f i) 4352 (top f i) (uia.uo0 25275 4352 (top f i)) q T)) +
    (∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25275 q (T+4352*H))) +
    Fintype.card (ud2 ↥(udc f) 952 25275 T H (fun _=> 3648)) +
    Module.finrank K (uiU.Batch hE 4352 160 19211927712 (175400606*q+1) H)+
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25270) <
   Fintype.card (TotalSlots wY (W) 4352 q T 25275) +
    (∑ i,Fintype.card (Pick (pad 25275-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25275 4352 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 952 25275 T H (fun _=> 3648) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25275 q (T+4352*H))) =
     (regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25275 q (T+4352*H))+(ones f).card*Fintype.card (uom.OneTests 12162 4352 3648 25275 (T+4352*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (· + ·)
   · have hh (j:Fin (regular f).card):f.k (hybrid (.inl j))=2:=(facts j).1
     have pp (j:Fin (regular f).card):primaryDepth f (hybrid (.inl j))=8892:=(facts j).2.2.1
     simp only [hh,pp,uom.sites_two,layer,Sum.elim_inl,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   · have hh (j:Fin (ones f).card):f.k (hybrid (.inr j))=1:=(onefacts j).1
     have pp (j:Fin (ones f).card):primaryDepth f (hybrid (.inr j))=12162:=(onefacts j).2.2.2.2.1
     simp only [hh,pp,uom.sites_one,layer,Sum.elim_inr,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25270) =
    Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25270):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,hybrid j=i∧layer j=378:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨.inl j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,hybrid j=i∧layer j=missDepth f i)∨(∃ j,e j=i∧3648=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  ·obtain ⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7m f i ho).2.2.2.2.2.symm⟩
  ·simp[missDepth,hr,he,ho,extra] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card+(ones f).card≤2097152:=by
  have hs:=ones_count f;clear * - hs part;omega
 have lm:W+(25275-4)*428621<2*19211927712:=by
  unfold W weight
  have hA:A=1476660:=rfl
  rw[hA];exact cap320 (by rw[h3];clear * - part;omega) n3 mix73
 have ln:T+(25275-4)*H<175400606*q+1:=by
  unfold T;clear * - height;omega
 have hwcap:wdeg wY f.F≤428621+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,qcap,ec,sc,wt₀,ordQ,capQ⟩:=udj.uBdm
  (J:=25275) (JB:=25275) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) hybrid e (regular f) 378 f.k (primaryDepth f) (missDepth f)
  layer (fun _=> 3648) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic) (by
   rintro (j|j)
   ·exact Or.inl (facts j).1
   ·exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro (j|j);exact (facts j).2.1;exact (onefacts j).2.1)
  L (uty (uo7 f)) (fun j=>by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1)
  952 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=4352:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(depth_le f i).trans (by decide)) (fun i=>by decide) gate hwcap lm ln num_full
 have wt:ubm Q wY+2*378*(regular f).card≤weight f+320*hE.natDegree+4352*(f.WF-(wY-1)):=by
  exact wt₀
 have rcard:(regular f).card+(ones f).card≤2097152:=by
  have hs:=ones_count f;clear * - hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤174522008*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge: 7296*(extra f).card+320*hE.natDegree≤550000000 ∧ (three f).card≤96465:=⟨mix73,n3⟩
 have qw:ubm Q wY≤46198606952:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (by unfold W;have hh:=ugs f (Az z) many (forced z hzS);clear * - hh;omega)
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(8514:ℤ)*((Az z).card-(A:ℤ))≤919226347:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) mix73 wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 8514 42683 (174522008*q) 46198606952 919226347
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost


theorem ugZ75 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (hexc:(extra f).card≤51000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree≤428621) (mix73:7296*(extra f).card+950*hE.natDegree≤550000000) (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:udx75 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card (ones f).card (uo7 f).card hE.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=174339224*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=ugn f kcap
 have oldW:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) ((udc f).card+(ones f).card):=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3,extra_card,←Nat.cast_add];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+950*hE.natDegree
 have hW_eq:(W:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)
    ((udc f).card+(ones f).card)+950*hE.natDegree:=by
  unfold W;push_cast;rw[oldW]
 have roomS:1048575*25275≤W:=by
  have t:=pass.1;rw[← hW_eq,zero_mul,add_zero] at t; exact_mod_cast t
 have hWF_le:f.WF≤W:=by
  clear * - roomS hi;omega
 have roomC:1048575*25270≤W-f.WF:=by
  have t:=pass.2.1;rw[← hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 have sr:q*25275≤T+1:=by dsimp only [T]; clear * - hq;omega
 have cr:q*25270≤T-H+1:=by dsimp only [T]; clear * - hq height;omega
 have lowG:(linearDimension 1048575 (W) 4352 q T 25275 1:ℤ)≤
   2*(Fintype.card (TotalSlots wY (W) 4352 q T 25275):ℤ):=by
  exact_mod_cast (uki wY (W) 4352 q T 25275 (by decide) roomS).1
 have highG:2*(Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25270):ℤ)≤
   (linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25270 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 4351 q (T-H) 25270 (by decide) roomC).2
 have se:(linearDimension 1048575 (W) 4352 q T 25275 1:ℤ)=sourcePart q h (W) d.natDegree:=by
  rw[un8 _ _ _ roomS sr]
  unfold sourcePart T; push_cast; ring
 have ce:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25270 2:ℤ)=cofactorPart q H h (W) f.WF d.natDegree:=by
  rw[un5 _ _ _ _ _ hWF_le hT roomC cr]
  unfold cofactorPart T; push_cast;ring
 have pos:=ugr75 q H h hq hlo height hseed _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(4352+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(4351+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 4352 q T r1
  have b:=udb (primaryDepth f i-f.k i) 4351 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25270 2:ℤ) +
   2*outerCost75 q hE.natDegree +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((ones f).card:ℤ)*(55181472*((T:ℤ)+4352*H+1)) +
    ((regular f).card:ℤ)*((feeRows 8892 4352 378 25275)*((T:ℤ)+4352*H+1)-168941361645*q)+
    ((udc f).card:ℤ)*(2889150*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+656297463744*H) - ((uo7 f).card:ℤ)*16780800*((T:ℤ)+1)) <
   (linearDimension 1048575 (W) 4352 q T 25275 1:ℤ):=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin75 groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 8892 4352 378 25275 q (T+4352*H)):ℤ) =
   (feeRows 8892 4352 378 25275:ℤ)*((T:ℤ)+4352*H+1)-168941361645*q:=by
  have hc:q*(25275+4*4352)≤T+4352*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 8892 4352 378 25275 q (T+4352*H) (by decide) (by decide) hc
  have tm:ubo.usd 8892 4352 378 25275=1013648169870:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 8892 4352 378 25275 q (T+4352*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have rone:(Fintype.card (uom.OneTests 12162 4352 3648 25275 (T+4352*H)):ℤ) =
    55181472*((T:ℤ)+4352*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=tail_debt f (uo7 f) (uDAx f) T H hT
 have totalRows:=uCn4 f T H height
 have nr:Module.finrank K (uiU.Batch hE 4352 475 19211927712 (175400606*q+1) H)≤
   4828*5*(475*hE.natDegree*(175400606*q+1)+19211927712*(950*(42*q))):=by
  exact (uiU.batch_rank78 gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 950 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 4352 475 19211927712 (175400606*q+1) H):ℤ)≤outerCost75 q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold outerCost75;push_cast at p;linarith only[p]
 have num_surp:
   (∑ i,Fintype.card (Pick (pad 25275) (primaryDepth f i) 4352 (top f i) (uia.uo0 25275 4352 (top f i)) q T)) +
    ((regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25275 q (T+4352*H)) +
      (ones f).card*Fintype.card (uom.OneTests 12162 4352 3648 25275 (T+4352*H))) +
    Fintype.card (ud2 ↥(udc f) 952 25275 T H (fun _=> 3648)) +
    Module.finrank K (uiU.Batch hE 4352 475 19211927712 (175400606*q+1) H)+
    Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25270) <
   Fintype.card (TotalSlots wY (W) 4352 q T 25275) +
    (∑ i,Fintype.card (Pick (pad 25275-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25275 4352 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 952 25275 T H (fun _=> 3648) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,rone];push_cast at budget td totalRows ⊢;linarith only[lowG,highG,budget,td,totalRows,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)→I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (uty (uo7 f) i) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  by_cases p:i.val∈uo7 f
  ·rw[uty,if_pos p]
   exact uDAl f le_rfl _ p
  ·rw[uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 obtain ⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7m f (o j) (omem j)
 let hybrid:Fin (regular f).card ⊕ Fin (ones f).card → I:=Sum.elim r o
 let layer:Fin (regular f).card ⊕ Fin (ones f).card → ℕ:=Sum.elim (fun _=>378) (fun _=>3648)
 have num_full:
   (∑ i,Fintype.card (Pick (pad 25275) (primaryDepth f i) 4352 (top f i) (uia.uo0 25275 4352 (top f i)) q T)) +
    (∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25275 q (T+4352*H))) +
    Fintype.card (ud2 ↥(udc f) 952 25275 T H (fun _=> 3648)) +
    Module.finrank K (uiU.Batch hE 4352 475 19211927712 (175400606*q+1) H)+
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25270) <
   Fintype.card (TotalSlots wY (W) 4352 q T 25275) +
    (∑ i,Fintype.card (Pick (pad 25275-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25275 4352 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 952 25275 T H (fun _=> 3648) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25275 q (T+4352*H))) =
     (regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25275 q (T+4352*H))+(ones f).card*Fintype.card (uom.OneTests 12162 4352 3648 25275 (T+4352*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (· + ·)
   · have hh (j:Fin (regular f).card):f.k (hybrid (.inl j))=2:=(facts j).1
     have pp (j:Fin (regular f).card):primaryDepth f (hybrid (.inl j))=8892:=(facts j).2.2.1
     simp only [hh,pp,uom.sites_two,layer,Sum.elim_inl,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   · have hh (j:Fin (ones f).card):f.k (hybrid (.inr j))=1:=(onefacts j).1
     have pp (j:Fin (ones f).card):primaryDepth f (hybrid (.inr j))=12162:=(onefacts j).2.2.2.2.1
     simp only [hh,pp,uom.sites_one,layer,Sum.elim_inr,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25270) =
    Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25270):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,hybrid j=i∧layer j=378:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨.inl j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,hybrid j=i∧layer j=missDepth f i)∨(∃ j,e j=i∧3648=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  ·obtain ⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7m f i ho).2.2.2.2.2.symm⟩
  ·simp[missDepth,hr,he,ho,extra] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card+(ones f).card≤2097152:=by
  have hs:=ones_count f;clear * - hs part;omega
 have lm:W+(25275-4)*428621<2*19211927712:=by
  unfold W weight
  have hA:A=1476660:=rfl
  rw[hA];exact cap950 (by rw[h3];clear * - part;omega) n3 mix73
 have ln:T+(25275-4)*H<175400606*q+1:=by
  unfold T;clear * - height;omega
 have hwcap:wdeg wY f.F≤428621+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,qcap,ec,sc,wt₀,ordQ,capQ⟩:=udj.uBdm
  (J:=25275) (JB:=25275) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) hybrid e (regular f) 378 f.k (primaryDepth f) (missDepth f)
  layer (fun _=> 3648) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic) (by
   rintro (j|j)
   ·exact Or.inl (facts j).1
   ·exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro (j|j);exact (facts j).2.1;exact (onefacts j).2.1)
  L (uty (uo7 f)) (fun j=>by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1)
  952 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=4352:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(depth_le f i).trans (by decide)) (fun i=>by decide) gate hwcap lm ln num_full
 have wt:ubm Q wY+2*378*(regular f).card≤weight f+950*hE.natDegree+4352*(f.WF-(wY-1)):=by
  exact wt₀
 have rcard:(regular f).card+(ones f).card≤2097152:=by
  have hs:=ones_count f;clear * - hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤174522008*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge: 7296*(extra f).card+950*hE.natDegree≤550000000 ∧ (three f).card≤96465:=⟨mix73,n3⟩
 have qw:ubm Q wY≤46198606952:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (by unfold W;have hh:=ugs f (Az z) many (forced z hzS);clear * - hh;omega)
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(8514:ℤ)*((Az z).card-(A:ℤ))≤919226347:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) mix73 wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 8514 42683 (174522008*q) 46198606952 919226347
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost


namespace LowCost77
private theorem cap1140 {r n e d : ℕ} (hr:r+n≤2097152) (hn:n≤96465) (hc:7296*e+1140*d≤230000000) :
  2*(8514*1476660+378*r+1996*n+3648*e)-1+1140*d+(25275-4)*428621<2*19051927712 := by
 have hs:=Nat.sub_le (2*(8514*1476660+378*r+1996*n+3648*e)) 1
 linarith only[hr,hn,hc,hs]
theorem ugZ75 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (hexc:(extra f).card≤51000)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree≤428621) (mix73:7296*(extra f).card+1140*hE.natDegree≤230000000) (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (pass:udx75 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (udc f).card (ones f).card (uo7 f).card hE.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=304256789*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=ugn f kcap
 have oldW:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) ((udc f).card+(ones f).card):=by
  unfold weight;have hA:A=1476660:=rfl
  rw[hA,h3,extra_card,←Nat.cast_add];exact uf1 (regular f).card _ _ _ _ _ part
 let W:=weight f+1140*hE.natDegree
 have hW_eq:(W:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)
    ((udc f).card+(ones f).card)+1140*hE.natDegree:=by
  unfold W;push_cast;rw[oldW]
 have roomS:1048575*25275≤W:=by
  have t:=pass.1;rw[← hW_eq,zero_mul,add_zero] at t; exact_mod_cast t
 have hWF_le:f.WF≤W:=by
  clear * - roomS hi;omega
 have roomC:1048575*25270≤W-f.WF:=by
  have t:=pass.2.1;rw[← hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 have sr:q*25275≤T+1:=by dsimp only [T]; clear * - hq;omega
 have cr:q*25270≤T-H+1:=by dsimp only [T]; clear * - hq height;omega
 have lowG:(linearDimension 1048575 (W) 4352 q T 25275 1:ℤ)≤
   2*(Fintype.card (TotalSlots wY (W) 4352 q T 25275):ℤ):=by
  exact_mod_cast (uki wY (W) 4352 q T 25275 (by decide) roomS).1
 have highG:2*(Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25270):ℤ)≤
   (linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25270 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 4351 q (T-H) 25270 (by decide) roomC).2
 have se:(linearDimension 1048575 (W) 4352 q T 25275 1:ℤ)=sourcePart q h (W) d.natDegree:=by
  rw[un8 _ _ _ roomS sr]
  unfold sourcePart T; push_cast; ring
 have ce:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25270 2:ℤ)=cofactorPart q H h (W) f.WF d.natDegree:=by
  rw[un5 _ _ _ _ _ hWF_le hT roomC cr]
  unfold cofactorPart T; push_cast;ring
 have pos:=ugr75 q H h hq hlo height hseed _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 4352 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 4351 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(4352+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(4351+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 4352 q T r1
  have b:=udb (primaryDepth f i-f.k i) 4351 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:(linearDimension 1048575 (W-f.WF) 4351 q (T-H) 25270 2:ℤ) +
   2*outerCost75 q hE.natDegree +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((ones f).card:ℤ)*(55181472*((T:ℤ)+4352*H+1)) +
    ((regular f).card:ℤ)*((feeRows 8892 4352 378 25275)*((T:ℤ)+4352*H+1)-168941361645*q)+
    ((udc f).card:ℤ)*(2889150*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+656297463744*H) - ((uo7 f).card:ℤ)*16780800*((T:ℤ)+1)) <
   (linearDimension 1048575 (W) 4352 q T 25275 1:ℤ):=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin75 groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 8892 4352 378 25275 q (T+4352*H)):ℤ) =
   (feeRows 8892 4352 378 25275:ℤ)*((T:ℤ)+4352*H+1)-168941361645*q:=by
  have hc:q*(25275+4*4352)≤T+4352*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 8892 4352 378 25275 q (T+4352*H) (by decide) (by decide) hc
  have tm:ubo.usd 8892 4352 378 25275=1013648169870:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 8892 4352 378 25275 q (T+4352*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have rone:(Fintype.card (uom.OneTests 12162 4352 3648 25275 (T+4352*H)):ℤ) =
    55181472*((T:ℤ)+4352*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=tail_debt f (uo7 f) (uDAx f) T H hT
 have totalRows:=uCn4 f T H height
 have nr:Module.finrank K (uiU.Batch hE 4352 570 19051927712 (305318171*q+1) H)≤
   4923*5*(570*hE.natDegree*(305318171*q+1)+19051927712*(1140*(42*q))):=by
  exact (uiU.batch_rank78 gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 1140 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 4352 570 19051927712 (305318171*q+1) H):ℤ)≤outerCost75 q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold outerCost75;push_cast at p;linarith only[p]
 have num_surp:
   (∑ i,Fintype.card (Pick (pad 25275) (primaryDepth f i) 4352 (top f i) (uia.uo0 25275 4352 (top f i)) q T)) +
    ((regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25275 q (T+4352*H)) +
      (ones f).card*Fintype.card (uom.OneTests 12162 4352 3648 25275 (T+4352*H))) +
    Fintype.card (ud2 ↥(udc f) 952 25275 T H (fun _=> 3648)) +
    Module.finrank K (uiU.Batch hE 4352 570 19051927712 (305318171*q+1) H)+
    Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25270) <
   Fintype.card (TotalSlots wY (W) 4352 q T 25275) +
    (∑ i,Fintype.card (Pick (pad 25275-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25275 4352 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 952 25275 T H (fun _=> 3648) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,rone];push_cast at budget td totalRows ⊢;linarith only[lowG,highG,budget,td,totalRows,nrI]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(udc f)→I:=Subtype.val
 have emem (i:↥(udc f)):e i∈udc f:=i.property
 have eonto (i:I) (hi:i∈udc f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(udc f)):∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (uty (uo7 f) i) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Fibre K)^r*L:=by
  by_cases p:i.val∈uo7 f
  ·rw[uty,if_pos p]
   exact uDAl f le_rfl _ p
  ·rw[uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 obtain ⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7m f (o j) (omem j)
 let hybrid:Fin (regular f).card ⊕ Fin (ones f).card → I:=Sum.elim r o
 let layer:Fin (regular f).card ⊕ Fin (ones f).card → ℕ:=Sum.elim (fun _=>378) (fun _=>3648)
 have num_full:
   (∑ i,Fintype.card (Pick (pad 25275) (primaryDepth f i) 4352 (top f i) (uia.uo0 25275 4352 (top f i)) q T)) +
    (∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25275 q (T+4352*H))) +
    Fintype.card (ud2 ↥(udc f) 952 25275 T H (fun _=> 3648)) +
    Module.finrank K (uiU.Batch hE 4352 570 19051927712 (305318171*q+1) H)+
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25270) <
   Fintype.card (TotalSlots wY (W) 4352 q T 25275) +
    (∑ i,Fintype.card (Pick (pad 25275-f.k i) (primaryDepth f i-f.k i) 4351 (top f i) (uia.uo0 25275 4352 (top f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(udc f) 952 25275 T H (fun _=> 3648) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.Sites (f.k (hybrid j)) (primaryDepth f (hybrid j)) 4352 (layer j) 25275 q (T+4352*H))) =
     (regular f).card*Fintype.card (ubo.TightTests 8892 4352 378 25275 q (T+4352*H))+(ones f).card*Fintype.card (uom.OneTests 12162 4352 3648 25275 (T+4352*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (· + ·)
   · have hh (j:Fin (regular f).card):f.k (hybrid (.inl j))=2:=(facts j).1
     have pp (j:Fin (regular f).card):primaryDepth f (hybrid (.inl j))=8892:=(facts j).2.2.1
     simp only [hh,pp,uom.sites_two,layer,Sum.elim_inl,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   · have hh (j:Fin (ones f).card):f.k (hybrid (.inr j))=1:=(onefacts j).1
     have pp (j:Fin (ones f).card):primaryDepth f (hybrid (.inr j))=12162:=(onefacts j).2.2.2.2.1
     simp only [hh,pp,uom.sites_one,layer,Sum.elim_inr,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4351 q (T-mixed q f.F) 25270) =
    Fintype.card (TotalSlots wY (W-f.WF) 4351 q (T-H) 25270):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,hybrid j=i∧layer j=378:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨.inl j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,hybrid j=i∧layer j=missDepth f i)∨(∃ j,e j=i∧3648=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈udc f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  ·obtain ⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7m f i ho).2.2.2.2.2.symm⟩
  ·simp[missDepth,hr,he,ho,extra] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card+(ones f).card≤2097152:=by
  have hs:=ones_count f;clear * - hs part;omega
 have lm:W+(25275-4)*428621<2*19051927712:=by
  unfold W weight
  have hA:A=1476660:=rfl
  rw[hA];exact cap1140 (by rw[h3];clear * - part;omega) n3 mix73
 have ln:T+(25275-4)*H<305318171*q+1:=by
  unfold T;clear * - height;omega
 have hwcap:wdeg wY f.F≤428621+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,proper,qcap,ec,sc,wt₀,ordQ,capQ⟩:=udj.uBdm
  (J:=25275) (JB:=25275) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) hybrid e (regular f) 378 f.k (primaryDepth f) (missDepth f)
  layer (fun _=> 3648) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic) (by
   rintro (j|j)
   ·exact Or.inl (facts j).1
   ·exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro (j|j);exact (facts j).2.1;exact (onefacts j).2.1)
  L (uty (uo7 f)) (fun j=>by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1)
  952 (by decide) (top f) (fun i=>by unfold top;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:top f i=4352:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(depth_le f i).trans (by decide)) (fun i=>by decide) gate hwcap lm ln num_full
 have wt:ubm Q wY+2*378*(regular f).card≤weight f+1140*hE.natDegree+4352*(f.WF-(wY-1)):=by
  exact wt₀
 have rcard:(regular f).card+(ones f).card≤2097152:=by
  have hs:=ones_count f;clear * - hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤304439573*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge: 7296*(extra f).card+1140*hE.natDegree≤230000000 ∧ (three f).card≤96465:=⟨mix73,n3⟩
 have qw:ubm Q wY≤45878606952:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (by unfold W;have hh:=ugs f (Az z) many (forced z hzS);clear * - hh;omega)
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(8514:ℤ)*((Az z).card-(A:ℤ))≤594676347:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) mix73 wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 8514 42683 (304439573*q) 45878606952 594676347
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost


end LowCost77
end ProximityPrize.SubmissionBinaryLower.une

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ueX.Short9
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
private theorem uow:
  affineMoments 1048575 823 4561 824 =
   ![339900,186491800,0,195550545939100,120752462117394250,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2C:
  affineMoments 1048575 823 4561 4560 =
   ![3416496,8467150868,0,8878441362916628,27243097850130701630,0,0,0]:=by
 apply udB 1048575 823 4561 824 1868 0 823 0 824 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:
  affineMoments 1048575 823 4561 4561 =
   ![3417319,8470903748,0,8882376538724375,27261042251814027950,0,0,0]:=by
 rw[show (4561:ℕ)=4560+1 by decide,momentsNext,u2C]
 decide +kernel
private theorem uoy:
  moments 1048575 823 4561 =
   (3417319,8470903748,8882376538724375,27261042251814027950):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 822 4556 823 =
   ![339076,185813648,0,194839453044776,120167232665365598,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2B:
  affineMoments 1048575 822 4556 4555 =
   ![3408646,8438353526,0,8848245194792282,27120611767819015028,0,0,0]:=by
 apply udB 1048575 822 4556 823 1866 0 822 0 823 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:
  affineMoments 1048575 822 4556 4556 =
   ![3409468,8442097736,0,8852171279455601,27138495083460433073,0,0,0]:=by
 rw[show (4556:ℕ)=4555+1 by decide,momentsNext,u2B]
 decide +kernel
private theorem uov:
  moments 1048575 822 4556 =
   (3409468,8442097736,8852171279455601,27138495083460433073):=by
 rw[uj1,uou];rfl
private theorem uym:
  rankKerD 1519 823=1479213060∧localMoment 1519 823=1943763214230:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyn:
  rankKerD 1519 822=1477816064∧localMoment 1519 822=1941332808962:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyo:
  rankKerD 1518 822=1475655562∧localMoment 1518 822=1937539360619:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyp:
  rankKerD 1517 822=1473496705∧localMoment 1517 822=1933750906496:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyq:
  rankKerD 1601 823=1662160595∧localMoment 1601 823=2272534063102:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyr:
  rankKerD 1599 822=1655986024∧localMoment 1599 822=2261281311602:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyk:
  rankKerD 1882 823=2373090033∧localMoment 1882 823=3679285864872:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyl:
  rankKerD 1879 822=2362488884∧localMoment 1879 822=3657295254842:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,808,3528952086,155,155,427930,8346243301,(if q=1 then 11873098235 else 19574139697),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 1519 7852 8546812166 254330513 q (711219666*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (de:ℕ):ℕ:=
 3038*A6430+164*(regular f).card+434*de+726*(three f).card -
  1
noncomputable def ucC {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 1519
 else if f.k i=1 then 1519
 else if f.k i=2 then (if i∈regular f then 1601 else 1519)
 else 1882
noncomputable def ufg {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 82 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 823:ℤ)*(T+1)-q*localMoment m 823 -
  ((rankKerD (m-k) 822:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 822)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 1519 0 +
 (n₁:ℤ)*uc6 q T H 1519 1 +
 (nₑ:ℤ)*uc6 q T H 1519 2 +
 (nᵣ:ℤ)*uc6 q T H 1601 2 +
 (n₃:ℤ)*uc6 q T H 1882 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ de:ℕ):ℤ:=
 let T:=711185100*q
 ((W+1)*(((T:ℤ)+1)*3417319-q*8470903748) -
  (((T:ℤ)+1)*8882376538724375-q*27261042251814027950)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*3409468-q*8442097736) -
  (((T:ℤ)-H+1)*8852171279455601-q*27138495083460433073)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*((feeRows 1601 823 82 4560:ℤ)*((T:ℤ)+823*H+1)-1247097205*q) +
  1041*5*(217*(de:ℤ)*(711376452*q+1)+3519439194*(434*(42*(q:ℤ)))))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ de:ℤ):ℤ:=
 if q=1 then
  if upper then
   -772784831866930570935+2424754258640876*t+6143716429049380*n₀+3070690531266830*n₁-2894317347080912*n₃+4422339950*nₑ+816316754870820*de
  else
   -772785315122460192597+2424754401838532*t+6143712118639612*n₀+3070686039374894*n₁-2894351306472056*n₃-250895974*nₑ+816254607088116*de
 else
  if upper then
   -1545569662648195723820+4849508513872284*t+12287432849460042*n₀+6141381058215946*n₁-5788634690092062*n₃+8844679900*nₑ+1632633508593276*de
  else
   -1545570629159254967144+4849508800267596*t+12287424228640506*n₀+6141372074432074*n₁-5788702608874350*n₃-501791948*nₑ+1632509213027868*de
theorem unk (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ de:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (3038*A6430-1+164*(nᵣ:ℤ)+434*(de:ℤ)+726*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ de =
  ug6 q upper t n₀ n₁ n₃ nₑ de:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,part] <;>
  ring
private theorem usC (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ de:ℕ)
  (hp:0<q) (hi:H≤42*q)
  (p0:0<ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ de)
  (p1:0<ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ de):
  0<ueB q W WF H n₀ n₁ n₃ nᵣ nₑ de:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ de =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ de +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ de:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ de≤0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0≤(H:ℤ):=Int.natCast_nonneg H
 have h2:0≤42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)∨0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
theorem ok9 (q:ℕ) (hq:q=1∨q=2) (t:ℤ) (n₀ n₁ n₃ nₑ de:ℕ)
  (hv:nₑ+3*n₃≤289394)
  (row:3187096645368≤10000000*t+25337461*n₀+12663905*n₁-11936676*n₃+3366339*de):
  0<ug6 q false t n₀ n₁ n₃ nₑ de ∧ 0<ug6 q true t n₀ n₁ n₃ nₑ de:=by
 rcases hq with rfl | rfl <;> norm_num[ug6] <;> constructor <;>
  linarith only [row,show (nₑ:ℤ)+3*n₃≤289394 by omega,Int.natCast_nonneg n₀,
   Int.natCast_nonneg n₁,Int.natCast_nonneg n₃,Int.natCast_nonneg nₑ,Int.natCast_nonneg de]
open ueF ucb udR ucF uby ubY udo
open uia (Pick pad all_pick)
open ucu (exceptionalCount)
open ubx (A)
private theorem un8 (W q T:ℕ) (h:1048575*4560≤W) (r:q*4560≤T+1):
  (linearDimension 1048575 W 823 q T 4560 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*3417319-q*8470903748) -
    (((T:ℤ)+1)*8882376538724375-q*27261042251814027950):=by
 have ss:=ulF 1048575 W 823 q T 4560 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*4555≤W-WF) (r:q*4555≤T-H+1):
  (linearDimension 1048575 (W-WF) 822 q (T-H) 4555 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*3409468-q*8442097736) -
    (((T:ℤ)-H+1)*8852171279455601-q*27138495083460433073):=by
 have cs:=ulF 1048575 (W-WF) 822 q (T-H) 4555 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
private theorem un7 {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
    (if i∈s0 then uc6 q T H 1519 0 else 0) +
    (if i∈s1 then uc6 q T H 1519 1 else 0) +
    (if i∈s2e then uc6 q T H 1519 2 else 0) +
    (if i∈s2r then uc6 q T H 1601 2 else 0) +
    (if i∈s3 then uc6 q T H 1882 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem urQ {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have hsum:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=> f.k i=1).card+3*(Az.filter fun i=> f.k i=2).card +
    5*(Az.filter fun i=> 3≤f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> f.k i=0).card:ℤ):=by
  have term (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3≤f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have hk:=kcap i;interval_cases f.k i<;>norm_num
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private theorem un6 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5671495)
  (Az:Finset I) (many:A6430≤Az.card) (forced:three f ⊆ Az)
  (de:ℕ):
  ufJ f de < 2*217*de + ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsite (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 3038 else 0)+(if i∈regular f then 164 else 0) +
    (if i∈three f then 726 else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   ·by_cases hr:i∈regular f<;>simp[hA,hki,hr,three,ucC]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hr:i∈regular f<;>simp[hA,hr,nt,ufg]
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   3038*(Az.card:ℤ)+164*((regular f).card:ℤ)+726*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f de:ℤ) =
   3038*A6430-1+164*((regular f).card:ℤ)+726*((three f).card:ℤ)+434*de:=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[Nat.cast_add,hsum,hW]
 have hA:(1476660:ℤ)≤(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(A6430:ℤ)=1476660:=rfl
 rw[hA6430];omega
theorem shortPaid9 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (hE:K[X][X]) (gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree≤428621) (safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (wfLo:5242874≤f.WF) (evCap:exceptionalCount f+3*(three f).card≤289394)
  (aw:0≤1063391-((f.WF:ℤ)-5242874)-164*count f.k 0-164*count f.k 1+1054*count f.k 3+434*hE.natDegree)
  (row:3187096645368≤10000000*((f.WF:ℤ)-5242874)+25337461*count f.k 0+12663905*count f.k 1-11936676*count f.k 3+3366339*hE.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let T:=711185100*q
 let W:=ufJ f hE.natDegree
 have height:H≤42*q:=window.height
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2∧i ∉ regular f
 obtain ⟨part,h3eq⟩:=une.ugn f kcap
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2∧i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs;exact hs
 have ee:exc2.card=exceptionalCount f:=by clear * - hpart part;omega
 have hEvCap:exc2.card+3*count f.k 3≤289394:=by rw[ee,← h3eq];exact evCap
 have hpass:=ok9 q hq ((f.WF:ℤ)-5242874) _ _ _ _ hE.natDegree hEvCap row
 have hWint:(W:ℤ)=3038*A6430-1+164*((regular f).card:ℤ)+434*(hE.natDegree:ℤ)+726*(count f.k 3:ℤ):=by
  dsimp only[W,ufJ,A6430];rw[h3eq];omega
 have hs9:1048575*4560≤W ∧ 1048575*4555≤W-f.WF ∧ f.WF≤W:=by
  clear * - hWint hpart hEvCap aw wfLo
  unfold A6430 at hWint
  omega
 obtain ⟨hsr,hcr,hWle⟩:=hs9
 have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=by
  have he:=unk q hq false ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree hpart
  rw[ite_eq_right Bool.false_ne_true,← hWint,zero_mul,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ hpass.1
 have hp1:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=by
  have he:=unk q hq true ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree hpart
  rw[ite_eq_left rfl,← hWint,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ hpass.2
 have hpos:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=
  usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree
   (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hrt:q*4560≤T+1:=by rcases hq with rfl | rfl<;>decide
 have hrc:q*4555≤T-H+1:=by rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   uc6 q T H (ucC f i) (f.k i) =
    (Fintype.card (Seeds (ucC f i) 823 q T):ℤ) -
     Fintype.card (Seeds (ucC f i-f.k i) 822 q (T-H)):=by
  have hd:ucC f i≤1882:=by unfold ucC;split_ifs<;>omega
  have hr1:q*(823+2*ucC f i)≤T+1:=by rcases hq with rfl | rfl<;>omega
  have hr2:q*(822+2*(ucC f i-f.k i))≤T-H+1:=by
   have:=Nat.sub_le (ucC f i) (f.k i)
   rcases hq with rfl | rfl<;>omega
  have a:=udb (ucC f i) 823 q T hr1
  have b:=udb (ucC f i-f.k i) 822 q (T-H) hr2
  unfold uc6;zify [hT] at a b;linarith only[a,b]
 have hlow:=(uki wY W 823 q T 4560 (by decide) hsr).1
 have hhigh:=(uki wY (W-f.WF) 822 q (T-H) 4555 (by decide) hcr).2
 have hse:=un8 W q T hsr hrt
 have hce:=un5 W f.WF q T H hWle hT hcr hrc
 let R:= ↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hRdepth (r:R):ucC f r.val=1601:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[ucC,hr,r.property]
 have rr:(Fintype.card (ubo.TightTests 1601 823 82 4560 q (T+823*H)):ℤ) =
   (feeRows 1601 823 82 4560:ℤ)*((T:ℤ)+823*H+1)-1247097205*q:=by
  have hc:q*(4560+4*823)≤T+823*H+1:=by
   dsimp only[T]
   clear * - hq
   omega
  have ct:=ubo.uvV 1601 823 82 4560 q (T+823*H) (by decide) (by decide) hc
  have tm:ubo.usd 1601 823 82 4560=7482583230:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 1601 823 82 4560 q (T+823*H))=nn at ct ⊢
  clear * - ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have nr:Module.finrank K (uiU.Batch hE 823 217 3519439194 (711376452*q+1) H)≤
   1041*5*(217*hE.natDegree*(711376452*q+1)+3519439194*(434*(42*q))):=by
  exact (uiU.batch_rank78 gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 434 height)) _))
 have hsurp:
   (∑ i:I,Fintype.card (Seeds (ucC f i) 823 q T))+
   (regular f).card*Fintype.card (ubo.TightTests 1601 823 82 4560 q (T+823*H))+
   Module.finrank K (uiU.Batch hE 823 217 3519439194 (711376452*q+1) H)+
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) 822 q (T-mixed q f.F) (4560-5)) <
   Fintype.card (TotalSlots wY W 823 q T 4560)+
   (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 822 q (T-H))):=by
  rw[f.fw]
  have hlin:
    (linearDimension wY (W-f.WF) 822 q (T-H) 4555 2:ℤ) +
    2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
    ((regular f).card:ℤ)*Fintype.card (ubo.TightTests 1601 823 82 4560 q (T+823*H)) +
    1041*5*(217*(hE.natDegree:ℤ)*(711376452*q+1)+3519439194*(434*(42*(q:ℤ))))) <
    (linearDimension wY W 823 q T 4560 1:ℤ):=by
   rw[un7 f T H kcap,rr]
   change (linearDimension 1048575 (W-f.WF) 822 q (T-H) 4555 2:ℤ)+_ <
    (linearDimension 1048575 W 823 q T 4560 1:ℤ)
   rw[hse,hce]
   unfold ueB at hpos
   dsimp only[T,H,W,exc2] at hpos ⊢
   linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
  have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 822 q (T-H) 4555):ℤ)≤
    (linearDimension wY (W-f.WF) 822 q (T-H) 4555 2:ℤ):=by exact_mod_cast hhigh
  have h2:(linearDimension wY W 823 q T 4560 1:ℤ)≤
    2*(Fintype.card (TotalSlots wY W 823 q T 4560):ℤ):=by exact_mod_cast hlow
  change _ + Fintype.card (TotalSlots wY (W-f.WF) 822 q (T-H) 4555) < _
  zify at nr ⊢
  simp only [Nat.cast_sum] at hlin
  linarith only[hlin,nr,h1,h2]
 have hdepth (i:I):ucC f i≤1882:=by unfold ucC;split_ifs<;>omega
 have full (i:I):Fintype.card (Pick (pad 4560) (ucC f i) 823 823 (uia.uo0 4560 823 823) q T)=
   Fintype.card (Seeds (ucC f i) 823 q T):=by
  have u:=hdepth i
  rw[uia.uo0,if_neg (by decide),all_pick _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
 have full' (i:I):Fintype.card (Pick (pad 4560-f.k i) (ucC f i-f.k i) 822 823 (uia.uo0 4560 823 823-5) q (T-H))=
   Fintype.card (Seeds (ucC f i-f.k i) 822 q (T-H)):=by
  have lim:=hdepth i
  rw[uia.uo0,if_neg (by decide)]
  refine uia.same (uia.picked _ _ _ _ _ _ _) (uia.seeds _ _ _ _) ?_
  rintro ⟨⟨k,j,a,b⟩,i'⟩
  simp only[uia.Cell,uia.depth,uia.chosen,uia.within,ukq.localWeight,pad]
  omega
 have reg2 (r:R):f.k r.val=2:=(Finset.mem_filter.mp r.property).2.1
 have tt:(∑ r:R,Fintype.card (uom.Sites (f.k r.val) (ucC f r.val) 823 82 4560 q (T+823*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 1601 823 82 4560 q (T+823*H)):=by
  simp only[reg2,hRdepth,uom.sites_two,Finset.sum_const,Finset.card_univ,hRcard,smul_eq_mul]
 have lm:W+(4560-4)*428621<2*3519439194:=by
  clear * - deg n3 hpart h3eq
  unfold W ufJ A6430
  omega
 have ln:T+(4560-4)*H<711376452*q+1:=by unfold T;clear * - height;omega
 have hwcap:wdeg wY f.F≤428621+5*wY:=by rw[f.fw];exact hi.trans (by decide)
 obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,capQ⟩:=udj.uBdm
  (W:=W) (J:=4560) (JB:=4560) (bd:=217) (s:=823) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) (Subtype.val:R→I) (Empty.elim:Empty→I)
  (regular f) 82 f.k (ucC f) (ufg f) (fun _=>82) (fun _=>0) (fun _=>0)
  (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
  (fun i hi=> by
   left
   by_cases hr:i∈regular f
   ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
   ·exact (hi (by simp[ufg,hr])).elim)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic)
  (fun r=>Or.inl (reg2 r)) (fun r=>(Finset.mem_filter.mp r.property).2.2)
  (fun _=>0) (fun _=>0) (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  0 (by decide) (fun _=>823) (fun _=>by decide) (fun r=>nomatch r)
  (fun _ h=>(lt_irrefl _ h).elim) (fun i=>(hdepth i).trans (by decide)) (fun _=>by decide)
  gate hwcap lm ln (by
   have v2:Fintype.card (ud2 Empty 0 4560 T H (fun _=>0))=0:=by simp [ud2]
   have v7:Fintype.card (ud7 Empty 0 4560 T H (fun _=>0) (fun _=>0))=0:=by simp [ud7]
   simp only[full,full',tt,v2,v7,add_zero]
   rw[← tt] at hsurp
   exact hsurp)
 have hEcard:E.card≤2097152*(42*q):=by
  have hRle:Fintype.card R≤2097152:=by
   rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact exc.trans (Nat.mul_le_mul hRle height)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤711219666*q:=by
  intro j a
  have:T+823*H≤711219666*q:=by dsimp only[T,H];omega
  exact (zcap j a).trans this
 have hWmax:ubm Q wY≤8546812166:=by
  have h1:ubm Q wY+164*(regular f).card ≤
    W+823*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
  clear * - h1 deg n3 hi
  unfold W ufJ A6430 at h1
  omega
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact (Finset.mem_filter.mp hi').2
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (un6 f kcap wfLo hi (Az z) many (forced z hzS) hE.natDegree)
 have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(1519:ℤ)*((Az z).card-(A6430:ℤ))≤254330513:=by
  intro z hz
  have hsite (i:I):
    (3038:ℤ)+823*ucU.charge (f.k i) +
     (if i∈three f then (726:ℤ) else 0) ≤
     lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
   have o:=ord i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   unfold resultantOrder ucC at o;unfold ucU.charge
   rw[min_eq_left hk]
   interval_cases h:f.k i
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
  have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
   Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at hsumL
  simp only[nsmul_eq_mul] at hsumL
  have hcg:=urQ f kcap (Az z)
  have hgg:=gap z hz
  rw[← hcg] at hgg
  have hfl:wY-1≤f.WF:=f.lower
  have hintW:(ubm Q wY:ℤ)+164*((regular f).card:ℤ) ≤
    (3038*A6430-1+164*((regular f).card:ℤ) +
     434*hE.natDegree+726*((three f).card:ℤ)) +
    823*((f.WF:ℤ)-1048574):=by
   have:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub hfl] at this
   rw[hWint,← h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
   linarith only[this]
  have hce:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
  rw[hce] at hsumL
  push_cast at hsumL hgg ⊢
  change _≤(254330513:ℤ)
  dsimp only[A6430] at hintW ⊢
  have di:(hE.natDegree:ℤ)≤428621:=by omega
  have gi:G_val f.WF f.k (Az z)≤83000:=by have:=gap z hz;omega
  rw[← hcg] at gi
  linarith only[hintW,hsumL,gi,di]
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 1519 7852 (711219666*q) 8546812166 254330513
   (priceWitness q) (priced q hq) qn (qd.trans (by decide)) hSeed hWmax roots
   (fun z hz=>hDef z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left hEcard cost



end ProximityPrize.SubmissionBinaryLower.ueX.Short9
