import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false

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
open B6430StrongFourthGates (moments_eq_affineMoments)
private theorem g2_src_early:
  affineMoments 1048575 4352 25372 4352 =
   ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_full:
  affineMoments 1048575 4352 25372 25372 =
   ![100961678,1387147428022,0,1454527901542034634,24814607220199201409524,0,0,0]:=by
 apply extendPairReceipt 1048575 4352 25372 4352 10510 0 4353 0 4352 0 0 (by decide) _ _ g2_src_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_moments:
  moments 1048575 4352 25372 =
   (100961678,1387147428022,1454527901542034634,24814607220199201409524):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_early:
  affineMoments 1048575 4351 25367 4351 =
   ![9467776,27456550400,0,28790238607404800,93935351016310011200,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_full:
  affineMoments 1048575 4351 25367 25367 =
   ![100918900,1386283071100,0,1453621558621347192,24794244569910333500836,0,0,0]:=by
 apply extendPairReceipt 1048575 4351 25367 4351 10508 0 4352 0 4351 0 0 (by decide) _ _ g2_cof_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_moments:
  moments 1048575 4351 25367 =
   (100918900,1386283071100,1453621558621347192,24794244569910333500836):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*25371≤W) (r:q*25371≤T+1):
  (linearDimension 1048575 W 4352 q T 25371 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*100961678-q*1387147428022) -
    (((T:ℤ)+1)*1454527901542034634-q*24814607220199201409524):=by
 have ss:=dimension_eq_moments 1048575 W 4352 q T 25371 1 (by decide) (by decide) h r
 dsimp only at ss;rw[g2_src_moments] at ss;dsimp only at ss;zify at ss;linear_combination ss
theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*25366≤W-WF) (r:q*25366≤T-H+1):
  (linearDimension 1048575 (W-WF) 4351 q (T-H) 25366 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*100918900-q*1386283071100) -
    (((T:ℤ)-H+1)*1453621558621347192-q*24794244569910333500836):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 4351 q (T-H) 25366 2 (by decide) (by decide) h r
 dsimp only at cs;rw[g2_cof_moments] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,2827,11106960164,265,72,428413,29016295051,(if q=1 then 40121158063 else 65735304894),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 8514 42779 45989898368 740456320 q (204478129*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_8514_4352:rankKerD 8514 4352=248633975459∧localMoment 8514 4352=1805826076138242:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8513_4351:rankKerD 8513 4351=248524434335∧localMoment 8513 4351=1804770067675072:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8514_4351:rankKerD 8514 4351=248589063901∧localMoment 8514 4351=1805400867815294:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8512_4351:rankKerD 8512 4351=248459813472∧localMoment 8512 4351=1804139415712128:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_12162_4352:rankKerD 12162 4352=542387404355∧localMoment 12162 4352=5234958984974146:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_12160_4351:rankKerD 12160 4351=542090191680∧localMoment 12160 4351=5231171724187200:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_12161_4351:rankKerD 12161 4351=542186561087∧localMoment 12161 4351=5232458713800256:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8892_4352:rankKerD 8892 4352=273692290790∧localMoment 8892 4352=2055097816662636:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8890_4351:rankKerD 8890 4351=273506614545∧localMoment 8890 4351=2053239375418950:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_10510_4352:rankKerD 10510 4352=395009007721∧localMoment 10510 4352=3383687597706830:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_10507_4351:rankKerD 10507 4351=394688832702∧localMoment 10507 4351=3380016658591368:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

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

def affineWeight (n₀ n₁ n₃ E N:ℤ):ℤ:=
 26736824591-756*(n₀+n₁)+3236*n₃-756*E+7296*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 4352:ℤ)*(T+1)-q*(localMoment m 4352) -
  ((rankKerD (m-k) 4351:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 4351))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=204295345*q
 (W+1)*((T+1)*100961678-q*1387147428022-h*0) -
  (T+1)*1454527901542034634+q*24814607220199201409524+h*0 -
  tau*((T+1)*0-q*0-h*0)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=204295345*q
 (W-WF+2)*((T-H+1)*100918900-q*1386283071100-h*0) -
  (T-H+1)*1453621558621347192+q*24794244569910333500836+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ E N M zc:ℤ):ℤ:=
 let T:ℕ:=204295345*q
 n₀*localCost q T H 8514 0 +
 (n₁-M)*localCost q T H 8514 1 +
 M*localCost q T H 12162 1 +
 M*(55531680*((T:ℤ)+4352*H+1)) +
 (E-N)*localCost q T H 8514 2 +
 N*localCost q T H 12162 2 +
 nᵣ*localCost q T H 8892 2 +
 n₃*localCost q T H 10510 3 +
 nᵣ*((feeRows 8892 4352 378 25371)*((T:ℤ)+4352*H+1)-170492002317*q) +
 N*(3052350*((T:ℤ)+1)+5000000000000*q+16780800*((T:ℤ)+1)+657908420544*H)-zc*16780800*((T:ℤ)+1)
def outerCost (q:ℕ) (de:ℤ):ℤ:=4672*5*(160*de*(205360759*q+1)+19500000000*(320*42*q))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E (N+M)+320*de
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc - 2*outerCost q de
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*25371+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+320*de ∧
 1048575*25366+0*tau≤affineWeight n₀ n₁ n₃ E (N+M)+320*de-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau) (ht:0≤t)
  (ec:E+3*n₃≤272093) (mn:0≤M) (small:0≤N) (nt:N≤43000) (zn:0≤zc) (dn:0≤de) (mm:M≤43000) (dd:de≤421126) (mix73:7296*(N+M)+320*de≤390120320)
  (room:0≤(-72274042:ℤ)-t-0*tau+7296*(N+M)+320*de-756*n₀-756*n₁+5504*n₃)
  (row:315797*1000000≤1000000*t+2561511*n₀+1280670*n₁-1201544*n₃+0*tau+258500*N+182000*M+330000*zc+60000*de):
  AffinePassH41 q t n₀ n₁ n₃ E tau N M zc de:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight;linarith only[mn,dn,room,ec,ht]
 ·unfold affineWeight;linarith only[mn,dn,room,ec,hz]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,outerCost,affineWeight,sourcePart,cofactorPart,groupedDebt,localCost,feeRows,
    local_12161_4351.1,local_12161_4351.2,local_8514_4352.1,local_8514_4352.2,local_8513_4351.1,local_8513_4351.2,local_8514_4351.1,local_8514_4351.2,local_8512_4351.1,local_8512_4351.2,local_12162_4352.1,local_12162_4352.2,local_12160_4351.1,local_12160_4351.2,local_8892_4352.1,local_8892_4352.2,local_8890_4351.1,local_8890_4351.2,local_10510_4352.1,local_10510_4352.2,local_10507_4351.1,local_10507_4351.2] <;>
   linarith only[zn,dn,dd,mm,mix73,ec,mn,small,nt,row,hn0,hn1,hv,he,hz]
theorem raw_margin_positive_H41 (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau N M zc de:ℤ) (pass:AffinePassH41 q t n₀ n₁ n₃ E tau N M zc de):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau N M zc de:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau N M zc de =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=by
  unfold rawMargin outerCost sourcePart cofactorPart groupedDebt localCost;push_cast;ring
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

end ProximityPrize.SubmissionBinaryLower.B64TopBand70
