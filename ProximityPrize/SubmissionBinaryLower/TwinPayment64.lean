import ProximityPrize.SubmissionBinaryLower.WindowCharge48
import ProximityPrize.SubmissionBinaryLower.FreshPayer49
set_option Elab.async false
set_option linter.all false
section UnitFreshSplit64
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
/-- Test the fresh cross payment before selecting a row. When this
    payment fails, its strict inequality supplies the two support
    bounds needed by the remaining interpolation problems. -/
theorem uAFH (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤527181)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤321267000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (cap: ∀ i,f.k i≤3)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den):
  FamilyPayment u₀ u₁ q S P Az (uhT q) ∨
  1000000*((f.WF:ℤ)-5242874)+2434298*(count f.k 0:ℤ)+1217079*(count f.k 1:ℤ)-
    1122903*(count f.k 3:ℤ)-74742*(den.natDegree:ℤ)+31034*(exceptionalCount f:ℤ)<294648*1000000:=by
 apply or_iff_not_imp_left.mpr
 intro unpaid
 by_contra! row
 apply unpaid
 have ev:=uqZ window
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have pass:=uAC0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain ⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
  uAC0.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitFreshSplit64

section UnitTwinPayment64
/- The twin branch has its own moment plan because the local valuation
     estimate also covers triple sites and changes the slope in the tag count. -/
namespace ProximityPrize.SubmissionBinaryLower.uAYa
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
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
set_option maxRecDepth 10484
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem uAmD:affineMoments 1048575 1670 15347 1671 = ![1396956,1555277680,0,1630824515667160,2043015412002034690,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAl9:affineMoments 1048575 1670 15347 15347 = ![24242714,195938413042,0,205456101607378110,2109662640404005524460,0,0,0]:=by
 apply udB 1048575 1670 15347 1671 6838 0 1670 0 1671 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAmA:affineMoments 1048575 1670 15347 15348 = ![24244384,195964042532,0,205482976048461245,2110075082451308397305,0,0,0]:=by
 rw[show (15348:ℕ)=15347+1 by decide,momentsNext,uAl9]
 decide +kernel
theorem ufc:affineMoments 1048575 1670 15347 17018 = ![25638834,218141607462,776940780,228737814642448050,2480150455605062835030,13183365251838941390,12572649762640,648939611980]:=by
 apply udB 1048575 1670 15347 15348 835 1 1670 2 1668 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAay:affineMoments 1048575 1669 15343 1670 = ![1395285,1552487110,0,1627898395124695,2038128790696118140,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAav:affineMoments 1048575 1669 15343 15344 = ![24224028,195745192858,0,205253495779953238,2107164332880939567493,0,0,0]:=by
 apply udB 1048575 1669 15343 1670 6837 0 1669 0 1670 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAaw:affineMoments 1048575 1669 15343 17012 = ![25616808,217890162728,775546330,228474156011688608,2476594967138010951568,13156044321555602165,12546594466060,647387124870]:=by
 apply udB 1048575 1669 15343 15344 834 1 1668 2 1668 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1669 15343 17013 = ![25616808,217890162728,775546330,228474156011688608,2476594967138010951568,13156044321555602165,12546594466060,647387124870]:=by
 rw[show (17013:ℕ)=17012+1 by decide,momentsNext,uAaw]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1702,10592610639,141,82,428163,17559933680,(if q=1 then 28150447167 else 47522020581),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5184 22027 23337042591 447654312 q (337994192*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uAGG:rankKerD 5184 1670=38444522435∧localMoment 5184 1670=155480356350915:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGF:rankKerD 5184 1669=38424907060∧localMoment 5184 1669=155386696800815:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGH:rankKerD 5185 1670=38460450235∧localMoment 5185 1670=155570160618840:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGE:rankKerD 5183 1669=38408991299∧localMoment 5183 1669=155296980911392:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGL:rankKerD 5944 1670=51513261655∧localMoment 5944 1670=234211193195155:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGK:rankKerD 5942 1669=51449553977∧localMoment 5942 1669=233834538175723:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGN:rankKerD 6813 1670=68821094681∧localMoment 6813 1670=352517813228988:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGM:rankKerD 6810 1669=68720600035∧localMoment 6810 1669=351841442884115:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGJ:rankKerD 5736 1670=47744753951∧localMoment 5736 1670=210507461363635:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAGI:rankKerD 5734 1669=47684517585∧localMoment 5734 1669=210161217143115:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5184, 1670, 760, 1629, 552, 15347, 22027, 23337042591, 447654312, 337924052, 337994192, 5936200000000000000, false, 0, 2,
   ⟨true,1702,10592610639,141,82,428163,17559933680,28150447167,0,0⟩, ⟨true,1702,10592610639,141,82,428163,17559933680,47522020581,0,0⟩,
   25638834, 218141607462, 776940780, 228737814642448050, 2480150455605062835030, 13183365251838941390, 12572649762640, 648939611980,
   25616808, 217890162728, 775546330, 228474156011688608, 2476594967138010951568, 13156044321555602165, 12546594466060, 647387124870,
   38444522435, 155480356350915, 38424907060, 155386696800815, 38408991299, 155296980911392, 47744753951, 210507461363635, 47684517585, 210161217143115, 51513261655, 234211193195155, 51449553977, 233834538175723, 68821094681, 352517813228988, 68720600035, 351841442884115⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uAGG, uAGF, uAGE, uAGJ, uAGI, uAGL, uAGK, uAGN, uAGM⟩
private theorem _aw : _cfg.checkAW 17843600775 1670 17838357900 1669 18499340799 (-1520) 1738 (-416) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-2659468815050569901244) 8656317566036056 21510843704944784 10754386368482574 (-8901128566037674) 616550199964856 (-471196018140920) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-2659537599366533871844) 8656316618214160 21510919939125922 10754463780430026 (-8900206209399518) 615253432437856 (-471224713355130) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-2659631637323667865849) 8656287922999950 21510998362993922 10754542204298026 (-8900295880901218) 615274895812256 (-471167271332060) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-5318937622233097092558) 17312635106455304 43021687346233202 21508772705140304 (-17802257105733880) 1233100398104800 (-942392034887390) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-5319075190865025033758) 17312633210811512 43021839814595478 21508927529035208 (-17800412392457568) 1230506863050800 (-942449425315810) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-5319263266779293021768) 17312575820383092 43021996662331478 21509084376771208 (-17800591735460968) 1230549789799600 (-942334541269670) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hv:0≤ n₃) (he:0≤ E) (hz:0≤ tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤ t)
  (row:307394101404≤1000000*t+1241726*n₀+1241726*n₁-1026729*n₃-54409*tau+71386*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAYa
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
private theorem uDy5 (t a b v e τ:ℤ)
  (an:0≤a) (bn:0≤b) (vn:0≤v) (d:τ≤t)
  (pe:0≤e) (tg:307394101404+1098115*v+54409*τ<1000000*t+1241726*(a+b)+71386*(e+v)) (tn:0≤t):
  307394101404≤1000000*t+1241726*a+1241726*b-1026729*v-54409*τ+71386*e:=by
 linarith
theorem uBPl (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤527181)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤321267000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (cap: ∀ i,f.k i≤3)
  (up:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (many: ¬ (1000000*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)≤307394101404+1098115*count f.k 3+54409*den.natDegree)):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have h:=window.height
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 have row:=uDy5 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) den.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega) (by omega)
 have pass:=uAYa.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAYa.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTwinPayment64
