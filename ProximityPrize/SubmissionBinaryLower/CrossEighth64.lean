import ProximityPrize.SubmissionBinaryLower.Narrow65
import ProximityPrize.SubmissionBinaryLower.TailCapture49

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport B6407LabelFibre B6402RegularWitness
open P64LineOrder P64Found
open B6401Params (wY)
open B6407HybridP64 (linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem taylor_coeff_sum {R:Type*} [CommRing R] (p:R[X]) (x:R) (n k:ℕ)
  (d:p.natDegree< n):
  (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)):=by
 nth_rw 1 [p.as_sum_range' n d]
 simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
private theorem cubic46 (p:K[X][X]) (x:K[X]) (de:p.natDegree≤5):
  (taylor x p).coeff 3=p.coeff 3:=by
 rw[taylor_coeff_sum _ _ 6 _ (de.trans_lt (by decide))]
 have four:(4:K[X])=0:=by
  rw[show (4:K[X])=2*2 by ring,CharTwo.two_eq_zero,zero_mul]
 have ten:(10:K[X])=0:=by
  rw[show (10:K[X])=2*5 by ring,CharTwo.two_eq_zero,zero_mul]
 simp only[Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
  show Nat.choose 0 3=0 by decide,show Nat.choose 1 3=0 by decide,
  show Nat.choose 2 3=0 by decide,show Nat.choose 3 3=1 by decide,
  show Nat.choose 4 3=4 by decide,show Nat.choose 5 3=10 by decide,
  Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,four,ten,mul_zero,
  Nat.sub_self,pow_zero,mul_one,zero_add,add_zero]
theorem narrow_fibre65 {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I)
  (two:f.k i=2) (exception:exceptional f i)
  (mid:(evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0) :
  ∃ L:Fibre K,L≠0∧Bounds L 0 1 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(X:Fibre K)^4*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 obtain ⟨A,ad,al,ae⟩:=tail_data f i exception
 have z:g.coeff 3=0:=(cubic46 _ y (natDegree_map_le.trans (f.degree 0))).trans mid
 have expr:g=X^3*A:=by simpa only [two] using ae
 rw[expr,coeff_X_pow_mul',ite_eq_left le_rfl,show 3-3=0 by decide] at z
 obtain ⟨L,Lf⟩:=X_dvd_iff.mpr z
 have Ln:L≠0:=by
  intro h
  have a:A=0:=by rw[Lf,h,mul_zero]
  exact leading_ne f i exception (by rw[←al,a,leadingCoeff_zero])
 have hd:L.natDegree≤1:=by
  rw[Lf,natDegree_mul X_ne_zero Ln,natDegree_X,two] at ad
  omega
 have hz (j:ℕ):(L.coeff j).natDegree≤ H:=by
  have h:=tail_seed_cap f i height exception A ae (j+1)
  rw[Lf,coeff_X_mul] at h
  exact h
 let Q:Fibre K:=L.map C
 have hp:(localized x y f.fc).coeff 0=g.map C:=by
  have ex:ordinateHom x y (f.F.coeff 1)=0:=by
   change taylor y (evalXAt (f.F.coeff 1) x)=0
   rw[show evalXAt (f.F.coeff 1) x=0 from exception,map_zero]
  change (localized x y f.fc).coeff 0=_
  rw[localized_slice,←f.eq,linear_slice _ _ f.F f.slope.le,ex,Polynomial.map_zero,zero_mul,add_zero]
 have eq:g=X^4*L:=by
  rw[expr,Lf,←mul_assoc,←pow_succ]
 refine ⟨Q,(Polynomial.map_ne_zero_iff C_injective).mpr Ln,?_,?_⟩
 ·have support (a j l:ℕ) (nz:c3 Q a j l≠0):a=0∧j≤1∧l≤ H:=by
   have a0:a=0:=by
    by_contra n
    apply nz
    simp[Q,c3,coeff_map,coeff_C,n]
   have ne:(L.coeff j).coeff l≠0:=by
    simpa only [Q,c3,coeff_map,coeff_C_zero,a0] using nz
   exact ⟨a0,(le_natDegree_of_ne_zero (fun h => ne (by rw[h,coeff_zero]))).trans hd,
    (le_natDegree_of_ne_zero ne).trans (hz j)⟩
  exact ⟨fun a j l e => by simp[(support a j l e).1],
   fun a j l e => by simpa using (support a j l e).2.1,
   fun a j l e => by simpa using (support a j l e).2.2⟩
 ·change (localized x y f.fc).coeff 0=_
  rw[hp,eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
namespace ProximityPrize.SubmissionBinaryLower.B64CrossE8
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows diagonalTop)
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
set_option maxRecDepth 14000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem sourcePrefix2801:affineMoments 1048575 2800 16923 2801 = ![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix16923:affineMoments 1048575 2800 16923 16923 = ![43472862,397334299182,0,416634753743938050,4738225087757949996000,0,0,0]:=by
 apply extendPairReceipt 1048575 2800 16923 2801 7061 0 2800 0 2801 0 0 (by decide) _ _ sourcePrefix2801
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix16924:affineMoments 1048575 2800 16923 16924 = ![43475662,397381683582,0,416684439837249450,4739065925515058818200,0,0,0]:=by
 rw[show (16924:ℕ)=16923+1 by decide,momentsNext,sourcePrefix16923]
 decide +kernel
theorem source_moments:affineMoments 1048575 2800 16923 19724 = ![47395662,467380469782,3660626200,490083409759580650,6051529401518898488900,70332708008228773100,67074568528800,5125791346200]:=by
 apply extendPairReceipt 1048575 2800 16923 16924 1400 1 2800 2 2798 2 (-2) (by decide) _ _ sourcePrefix16924
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2800:affineMoments 1048575 2799 16919 2800 = ![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix16920:affineMoments 1048575 2799 16919 16920 = ![43450340,397052919860,0,416339706472662240,4734017448169837798560,0,0,0]:=by
 apply extendPairReceipt 1048575 2799 16919 2800 7060 0 2799 0 2800 0 0 (by decide) _ _ cofactorPrefix2800
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix19718:affineMoments 1048575 2799 16919 19718 = ![47367540,466984732860,3656706200,489668449979642040,6044906596952873857860,70240137388444823100,66986286211600,5118474013800]:=by
 apply extendPairReceipt 1048575 2799 16919 16920 1399 1 2798 2 2798 2 (-2) (by decide) _ _ cofactorPrefix16920
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2799 16919 19719 = ![47367540,466984732860,3656706200,489668449979642040,6044906596952873857860,70240137388444823100,66986286211600,5118474013800]:=by
 rw[show (19719:ℕ)=19718+1 by decide,momentsNext,cofactorPrefix19718]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,450,1919128962,1000,369,460000,17242917281,(if q=1 then 27780301961 else 46940251052),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 5700 28123 29986451700 472278900 q (344172613*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_5700_2800:rankKerD 5700 2800=72310894050∧localMoment 5700 2800=348336909345000:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5699_2799:rankKerD 5699 2799=72262444050∧localMoment 5699 2799=348027893126900:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5700_2799:rankKerD 5700 2799=72290439750∧localMoment 5700 2799=348209776641200:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6250_2800:rankKerD 6250 2800=88561950575∧localMoment 6250 2800=458394280963150:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6248_2799:rankKerD 6248 2799=88474318524∧localMoment 6248 2799=457790558554652:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6900_2800:rankKerD 6900 2800=109952134650∧localMoment 6900 2800=615912584784600:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6898_2799:rankKerD 6898 2799=109850495749∧localMoment 6898 2799=615156914625602:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7300_2800:rankKerD 7300 2800=124291534850∧localMoment 7300 2800=728882588597800:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7297_2799:rankKerD 7297 2799=124143913447∧localMoment 7297 2799=727724812672108:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,B6402ResidualGap.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):B6402ResidualGap.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold B6402ResidualGap.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2∧exceptional f i
private theorem excTwo_eq_exceptions {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(B6407LabelAlphabet.exceptions f).card:=rfl
private theorem excTwo_card_eq {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem tail_col_sum:(∑ i∈Finset.range 550,((2800:ℤ)+2*i+1))=1842500:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 550,((2800:ℤ)+2*i+1)*(2*(i:ℤ)+19723+5*i+1))=40075937275:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows49 (Fin n) 2800 19723 T H (fun _=> 550)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Fin n) 2800 19723 T H (fun _=> 550) (fun _=> 2)) ≤
   n*(3685000*((T:ℤ)+1)+40075937275*H):=by
 have single:
   (∑ i:Fin 550,(((testBox49 2800 19723 T H i.val).card:ℤ)-(auxBox49 2800 19723 T H 2 i.val).card)) ≤
    3685000*((T:ℤ)+1)+40075937275*H:=by
  have hsum:(∑ i∈Finset.range 550,((2800:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(19723+5*(i:ℤ)+1)*H)) =
    3685000*((T:ℤ)+1)+40075937275*H:=by
   have hsplit:(∑ i∈Finset.range 550,((2800:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+(19723+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 550,((2800:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 550,((2800:ℤ)+2*i+1)*(2*(i:ℤ)+19723+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤19723+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2800:ℤ)+2*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows49 (Fin n) 2800 19723 T H (fun _=> 550)):ℤ) =
   (n:ℤ)*(∑ i:Fin 550,((testBox49 2800 19723 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns49 (Fin n) 2800 19723 T H (fun _=> 550) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 550,((auxBox49 2800 19723 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(5700*A+1200*(regular f).card+1600*(three f).card+550*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 5700+(if i∈regular f then 1200 else 0)+(if i∈three f then 1600 else 0)+(if i∈excTwo f then 550 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1200 else 0)+(if i∈excTwo f then 550 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (21878944799:ℤ)-2400*(n₀+n₁)+800*n₃-1300*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2800:ℤ)*(T+1)-q*(localMoment m 2800) -
  ((rankKerD (m-k) 2799:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2799))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=344055013*q
 (W+1)*((T+1)*47395662-q*467380469782-h*3660626200) -
  (T+1)*490083409759580650+q*6051529401518898488900+h*70332708008228773100 -
  tau*((T+1)*3660626200-q*67074568528800-h*5125791346200)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=344055013*q
 (W-WF+2)*((T-H+1)*47367540-q*466984732860-h*3656706200) -
  (T-H+1)*489668449979642040+q*6044906596952873857860+h*70240137388444823100 -
  tau*((T-H+1)*3656706200-q*66986286211600-h*5118474013800)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=344055013*q
 n₀*localCost q T H 5700 0 +
 n₁*localCost q T H 5700 1 +
 nₑ*localCost q T H 6250 2 +
 nᵣ*localCost q T H 6900 2 +
 n₃*localCost q T H 7300 3 +
 nᵣ*(feeRows 6900 2800 1200 16923)*((T:ℤ)+2800*H+1) +
 nₑ*(3685000*((T:ℤ)+1)+40075937275*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau U:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E+2*U*1842500*(344055013*q+1-(H:ℤ))
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau U:ℤ):Prop:=
 1048575*(16923+2800)+2800*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(16923+2800-5)+2799*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau U ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau U ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau U
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau U:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤504800) (ec:E+3*n₃≤244799)
  (tight42:1000*t+1317*(n₀+n₁)≤313582256+1145*n₃) (upper:t≤402626) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<288181*1000000)
  (hu:0≤U)
  (row:285182*1000000≤1000000*t+2362333*n₀+1181086*n₁-1103926*n₃-82689*tau+25066*E+75000*U):
  AffinePassH41 q t n₀ n₁ n₃ E tau U:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,B6402InterpolationPrice.regularCost,
    local_5700_2800.1,local_5700_2800.2,
    local_5699_2799.1,local_5699_2799.2,
    local_5700_2799.1,local_5700_2799.2,
    local_6250_2800.1,local_6250_2800.2,
    local_6248_2799.1,local_6248_2799.2,
    local_6900_2800.1,local_6900_2800.2,
    local_6898_2799.1,local_6898_2799.2,
    local_7300_2800.1,local_7300_2800.2,
    local_7297_2799.1,local_7297_2799.2] <;>
   linarith only[hu,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem raw_margin_positive_H41 (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau U:ℤ) (pass:AffinePassH41 q t n₀ n₁ n₃ E tau U):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau U:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau U:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau U:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau U:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau U =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau U +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau U +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau U:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem weight_affine (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(5700*1477700+1200*nr+1600*n₃+550*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(5700*1477700+1200*nr+1600*n₃+550*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*5700 else 0) +
    (if i∈regular f then 2*1200 else 0) +
    (if i∈three f then 2*1600 else 0) +
    (if i∈excTwo f then 2*550 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1477700:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1477700≤a)=>
  (by omega:2*(5700*1477700+1200*r+1600*t+550*e)-1 <
   a*(2*5700)+r*(2*1200)+t*(2*1600)+e*(2*550)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (5700+r+t+e) k 2800≤l+2*r):
  (2*5700:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2800*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5645500) (h2:ne+3*nt≤244799)
  (h3:w+2*1200*nr≤2*(5700*1477700+1200*nr+1600*nt+550*ne)-1+2800*(wf-1048574)):
  w≤29986451700:=by
 omega
private theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5645500) (charge:(excTwo f).card+3*(three f).card≤244799)
  (wt:weightedSupportDegree Q wY+2*1200*(regular f).card≤weight f+2800*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤29986451700:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477700:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
private theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤244799)
  (wt:weightedSupportDegree Q wY+2*1200*(regular f).card≤weight f+2800*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2800≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2400 else 0))
  (gapHi:G_val f.WF f.k Az<72501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(5700:ℤ)*((Az.card:ℤ)-(A:ℤ))≤472278900:=by
 classical
 have site (i:I):
   (11400:ℤ)+(if i∈three f then (3200:ℤ) else 0)+(if i∈excTwo f then (1100:ℤ) else 0)+2800*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1200 else 0) (if i∈three f then 1600 else 0)
   (if i∈excTwo f then 550 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,B6402ResidualGap.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold B6402ResidualGap.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(weightedSupportDegree Q wY:ℤ)+2400*((regular f).card:ℤ) ≤
   2*(5700*1477700+1200*((regular f).card:ℤ)+1600*((three f).card:ℤ)+550*((excTwo f).card:ℤ))-1+2800*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(5700*1477700+1200*(regular f).card+1600*(three f).card+550*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(5700*1477700+1200*r+1600*t+550*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5700*1477700+1200*((regular f).card:ℤ)+1600*((three f).card:ℤ)+550*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477700:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤72500:=by omega
 have hEC:((excTwo f).card:ℤ)≤244799:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(5700:ℤ)*((Az.card:ℤ)-(1477700:ℕ))≤(472278900:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 5700 0 +
   (count f.k 1:ℤ)*localCost q T H 5700 1 +
   (exceptionalCount f:ℤ)*localCost q T H 6250 2 +
   ((regular f).card:ℤ)*localCost q T H 6900 2 +
   (count f.k 3:ℤ)*localCost q T H 7300 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 5700 0 else 0) +
   (if i∈s1 then localCost q T H 5700 1 else 0) +
   (if i∈s2e then localCost q T H 6250 2 else 0) +
   (if i∈s2r then localCost q T H 6900 2 else 0) +
   (if i∈s3 then localCost q T H 7300 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[excTwo_card_eq];rfl
private theorem sum_int_sub {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem enum_finset (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem regular_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=6900∧missDepth f i=1200:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=550:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 2 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=exceptional_fibre f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
noncomputable def thin (u₀ u₁:I→K) (q:ℕ) (f:Model u₀ u₁ q) (i:I):Prop:=
 (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0
noncomputable def slim {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (excTwo f).filter (thin u₀ u₁ q f)
theorem slim_eq {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):slim f=narrow65 d.D:=by
 ext i
 simp only[slim,excTwo,thin,narrow65,Finset.mem_filter,d.orders,d.slopeFibre,d.oddStable i 3 (Or.inl rfl)]
private theorem thin_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 (if thin u₀ u₁ q f i then 1 else 2) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (Polynomial.X:Fibre K)^(if thin u₀ u₁ q f i then 4 else 3)*L:=by
 by_cases he:thin u₀ u₁ q f i
 ·simp only[if_pos he]
  exact B6407ZeroMiddleHybrid.narrow_fibre65 f height i (exc_site f i hi).1 (exc_site f i hi).2.1 he
 simp only[if_neg he]
 exact exc_tail f height i hi
private theorem column_gain {n H T:ℕ} (ht:H≤T) (mark:Fin n→Prop) :
 (Fintype.card (ExceptionalColumns49 (Fin n) 2800 19723 T H (fun _=> 550) (fun _=> 2)):ℤ)+
   (∑j,if mark j then (1:ℤ) else 0)*1842500*((T:ℤ)+1-H) ≤
 Fintype.card (ExceptionalColumns49 (Fin n) 2800 19723 T H (fun _=> 550) (fun j=>if mark j then 1 else 2)):=by
 simp only[ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro j _
 by_cases hj:mark j
 ·simp only[if_pos hj,one_mul]
  rw[←tail_col_sum,←Fin.sum_univ_eq_sum_range,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold auxBox49
  rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤19723+5*i.val:=by omega
  have h3:1≤19723+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2,Nat.cast_sub h3]
  have nn:0≤((2800:ℤ)+2*(i:ℕ)+1)*((i:ℕ)*(H:ℤ)):=by positivity
  linarith only[nn]
 simp only[if_neg hj,zero_mul,add_zero,le_refl]
private theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤9050:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem partition_counts {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card≤count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r≤c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤344055013*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5645500):
  wf≤2*(5700*1477700+1200*r+1600*t+550*e)-1:=by omega
private theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(16923+2800)+h*2800≤344055013*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(16923+2800-5)+h*2799≤344055013*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤9050):
  q*(2800+2*pd)≤344055013*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤9050):
  q*(2799+2*(pd-k))≤344055013*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤344055013*q+2800*H):d≤344172613*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem card_graded_congr {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem sum_test_card48 {n b:ℕ} (a:Fin n→ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (B6402RegularSystem.Tests (a j) s v J T)) =
  n*Fintype.card (B6402RegularSystem.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem payment_of_affine_H41 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5645500) (n3:(three f).card≤81600)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72501)
  (pass:AffinePassH41 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree (slim f).card):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=344055013*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤244799:=by
  have hc:=window.charge
  unfold B6407LabelAlphabet.charge at hc
  rw[excTwo_eq_exceptions]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1477700:=rfl
  rw[hA,h3,excTwo_card_eq];exact weight_affine (regular f).card _ _ _ _ part
 have roomS:1048575*(16923+2800)+2800*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477700:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(16923+2800-5)+2799*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(16923+2800)+h*2800≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(16923+2800-5)+h*2799≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2800 q T 16923 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2800 q T 16923 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 2800 q T 16923 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2799 q (T-H) 16919 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2799 q (T-H) 16919 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 2799 q (T-H) 16919 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2800 q T 16923 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2799 q (T-H) 16919 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2800 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2799 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2800+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(2799+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 2800 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 2799 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2799 q (T-H) 16919 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 6900 2800 1200 16923)*((T:ℤ)+2800*H+1) +
    (exceptionalCount f:ℤ)*(3685000*((T:ℤ)+1)+40075937275*H) - (slim f).card*1842500*((T:ℤ)+1-H)) <
   rectangleDimension 1048575 (weight f) 2800 q T 16923 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.Tests 6900 2800 1200 16923 (T+2800*H)):ℤ) =
   (feeRows 6900 2800 1200 16923:ℤ)*((T:ℤ)+2800*H+1):=by
  rw[B6402RegularSystem.card_tests 6900 2800 1200 16923 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[excTwo_card_eq])
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 let ei:Fin (excTwo f).card ≃ ↥(excTwo f):=(Fintype.equivFinOfCardEq (Fintype.card_coe (excTwo f))).symm
 let e (i:Fin (excTwo f).card):I:=(ei i).val
 have emem (j):e j∈excTwo f:=(ei j).property
 have eonto (i:I) (hi:i∈excTwo f):∃j,e j=i:=⟨ei.symm ⟨i,hi⟩,congrArg Subtype.val (ei.apply_symm_apply ⟨i,hi⟩)⟩
 let th (i):Prop:=thin u₀ u₁ q f (e i)
 have eth:(∑ j,if th j then (1:ℤ) else 0)=((slim f).card:ℤ):=by
  change (∑j,(fun i:↥(excTwo f) => if thin u₀ u₁ q f i.val then (1:ℤ) else 0) (ei j))=_
  rw[Equiv.sum_comp ei (fun i:↥(excTwo f) => if thin u₀ u₁ q f i.val then (1:ℤ) else 0),Finset.sum_coe_sort (excTwo f) (fun i:I => if thin u₀ u₁ q f i then (1:ℤ) else 0),
    ←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl
 have gain:=column_gain hT th
 rw[eth] at gain
 let db (j):ℕ:=if th j then 1 else 2
 let er (j):ℕ:=if th j then 4 else 3
 choose L Ln Lb Lf using fun i=> thin_tail f le_rfl (e i) (emem i)
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2800 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 6900 2800 1200 16923 (T+2800*H)) +
    Fintype.card (ExceptionalRows49 (Fin (excTwo f).card) 2800 19723 T H (fun _=> 550)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2799 q (T-H) 16919 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2800 q T 16923 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2799 q (T-H))) +
    Fintype.card (ExceptionalColumns49 (Fin (excTwo f).card) 2800 19723 T H (fun _=> 550) db):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td gain ⊢;unfold db;linarith only[lowG,highG,budget,td,gain]
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2800 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2800 1200 16923 (T+2800*H))) +
    Fintype.card (ExceptionalRows49 (Fin (excTwo f).card) 2800 19723 T H (fun _=> 550)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2799 q (T-mixed q f.F) 16919 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2800 q T 16923 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2799 q (T-H))) +
    Fintype.card (ExceptionalColumns49 (Fin (excTwo f).card) 2800 19723 T H (fun _=> 550) db):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2800 1200 16923 (T+2800*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 6900 2800 1200 16923 (T+2800*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2799 q (T-mixed q f.F) 16919 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2799 q (T-H) 16919 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1200:ℕ)=1200:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1200=missDepth f i)∨(∃ j,e j=i∧550=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_cleared49
  (J:=16923) (JB:=19723) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1200 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1200) (fun _=> 550) er cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L db (fun _=> by unfold db;split <;> decide) Ln (fun _=> by unfold er;split <;> decide) Lb Lf (fun j=> (exc_site f (e j) (emem j)).2.1) num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤344172613*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤244799:=by
  rw[excTwo_eq_exceptions,h3]
  have he:count f.k 3=(B6407LabelAlphabet.forced f).card:=by unfold count B6407LabelAlphabet.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega
 have qw:weightedSupportDegree Q wY≤29986451700:=cleaned_weight hi hcharge wt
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
    2*(5700:ℤ)*((Az z).card-(A:ℤ))≤472278900:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 5700 28123 (344172613*q) 29986451700 472278900
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.B64CrossE8
