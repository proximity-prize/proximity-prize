import ProximityPrize.SubmissionBinaryLower.GroupOfStrongFourthGates6430




set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6445Outer
section
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option maxHeartbeats 1500000
def sourceMoments6430:Fin 8→ℕ:= ![15848138,82453901512,1059555128,86459085106530114,555930394859285483986,10532775172883681845,10044848145792,981413580880]
private theorem srcPrefix1759:
  affineMoments 1048575 1852 8554 1853 = ![1717731,2120825208,0,2223843232065996,3089474210147684943,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 1852 8554 8555 = ![14133186,66724646976,0,69965784148838292,404313923294305956753,0,0,0]:=by
 apply extendPairReceipt 1048575 1852 8554 1853 3351 0 1852 0 1853 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source6430_receipt:
  affineMoments 1048575 1852 8554 10407=sourceMoments6430:=by
 apply extendPairReceipt 1048575 1852 8554 8555 926 1 1851 2 1851 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def cofactorMoments6430:Fin 8→ℕ:= ![15832177,82331279976,1057840176,86330507252110899,554838964719087313724,10510735749171084199,10023829690376,979296185576]
private theorem cofPrefix1758:
  affineMoments 1048575 1851 8550 1852 = ![1715878,2117393452,0,2220244780234174,3082809877355150599,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 1851 8550 8550 = ![14117225,66610600200,0,69846197571671125,403387381202156161825,0,0,0]:=by
 apply extendPairReceipt 1048575 1851 8550 1852 3349 0 1851 0 1852 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 1851 8550 8551 = ![14119076,66626426250,0,69862792370337700,403529266730755378075,0,0,0]:=by
 rw[show (8551:ℕ)=8550+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 1851 8550 10401 = ![15832176,82331269575,1057838325,86330496345884175,554838851283423157400,10510715561745418075,10023810438125,979292759375]:=by
 apply extendPairReceipt 1048575 1851 8550 8551 925 1 1851 2 1849 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor6430_receipt:
  affineMoments 1048575 1851 8550 10402=cofactorMoments6430:=by
 rw[show (10402:ℕ)=10401+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
theorem exterior_corners6430 (t n₀ n₁ v E z r B F:ℤ) (hf:0≤F) (hle:F≤n₁)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤398826) (hzt:z≤t) (supply:z≤r+n₀+v+E+F+B)
  (band:21555000+1040*v≤133*(8*t+12*n₀+7*n₁-2097176)+214*n₁+68*n₀)
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -1984121966271617917612+7153141332679312*t+16172732531009932*n₀+8084740874347072*n₁-7964654011832726*v+640328300415574*E-774826250134112*z+773666867683528*r+39606948572760*F ∧
  0 < -1984319026209381324728+7153140746888763*t+16172829924104310*n₀+8084838929786886*n₁-7964241141641016*v+639964835655052*E-774865390220624*z+772843586428148*r+39517785659000*F ∧
  0 < -1984455710349371973794+7153101606802251*t+16172928530414406*n₀+8084937536096982*n₁-7964241141641016*v+640021182117964*E-774787046594376*z+772726071057300*r+39506998610920*F ∧
  0 < -3968243928152355274546+14306282649526447*t+32345465026224814*n₀+16169481730800322*n₁-15929308006037000*v+1280656599413900*E-1549652498553272*z+1547333733653956*r+79213897057800*F ∧
  0 < -3968638048027882088778+14306281477945349*t+32345659812413570*n₀+16169677841679950*n₁-15928482265653580*v+1279929669892856*E-1549730778726296*z+1545687171143196*r+79035571230280*F ∧
  0 < -3968911416307863386910+14306203197772325*t+32345857025033762*n₀+16169875054300142*n₁-15928482265653580*v+1280042362818680*E-1549574091473800*z+1545452140401500*r+79013997134120*F :=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
section
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
/-! ### Part 1: Plan Constants, `64.51` P64 Allowance Receipt, and Moment Receipts -/
abbrev plan6430:Plan:=⟨3657,1852,777,8554,0,451815548,0,85,333⟩
def jetcap1Witness (q:ℕ):CapWitness:=
 ⟨true,1279,9249418991,120,101,429184,13119017370,(if q=1 then 22366339209 else 38174251387),0,0⟩
theorem jetcap1_allowance_receipt (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 2880 15962 17342867431 335117679 q (451893332*q)
   (5929000000000000000*q) (jetcap1Witness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem loc_2879_1851:
  rankKerD 2879 1851=11474051126∧localMoment 2879 1851=29948414552489:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2880_1851:
  rankKerD 2880 1851=11483001740∧localMoment 2880 1851=29979119765075:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2880_1852:
  rankKerD 2880 1852=11487679286∧localMoment 2880 1852=29996107327615:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2964_1851:
  rankKerD 2964 1851=12248073026∧localMoment 2964 1851=32635234642519:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2965_1852:
  rankKerD 2965 1852=12262355431∧localMoment 2965 1852=32686219076645:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3211_1851:
  rankKerD 3211 1851=14649120012∧localMoment 3211 1851=41359266058281:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3213_1852:
  rankKerD 3213 1852=14675573867∧localMoment 3213 1852=41458852361029:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3654_1851:
  rankKerD 3654 1851=19521399251∧localMoment 3654 1851=60714479289689:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3655_1851:
  rankKerD 3655 1851=19533219690∧localMoment 3655 1851=60763935938825:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3657_1852:
  rankKerD 3657 1852=19565190245∧localMoment 3657 1852=60896599160581:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(4677546,11483001740,-16987562540),
  (13628160,11474051126,-47692775126),
  (14282405,12248073026,-50984434126),
  (31970555,19533219690,-132663221756),
  (26453855,14649120012,-99586302748),
  (43790994,19521399251,-182119870892)] c
def regularUnits6430:Fin 6→ℤ:= ![0,0,0,3006213,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,658580,0,727605,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,1776617385,0,8333805519,0]
def exteriorUnits6430:ℕ:=13923336
theorem exteriorUnits_eq6430:
  (∑ i:Fin 926,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
 have total (a:ℕ):(∑ i:Fin 926,(a+2*i.val+1))=926*(a+1)+2*(926*925/2):=by
  have eq (i:Fin 926):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 926,if h:i<926 then (⟨i,h⟩:Fin 926).val else 0) =
    ∑ i∈Finset.range 926,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem sum_range_quad6430 (n:ℕ) (a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem tailBill_linear6430 (s J T H depth d:ℕ):
  tailBillZ50 s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold tailBillZ50
 rw[Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem tail_col_257:
  (∑ i∈Finset.range 333,(((((1852:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=727605:=by
 have h:=sum_range_quad6430 333 1853 2 0
 have eq:(∑ i∈Finset.range 333,(((((1852:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 333,((1853:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 333,((1853:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_257:
  (∑ i∈Finset.range 333,
   (((((1852:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8554+1852:ℕ):ℤ)+5*i+1)))) =
   8333805519:=by
 have h:=sum_range_quad6430 333 19284171 31932 12
 have eq:(∑ i∈Finset.range 333,
   (((((1852:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8554+1852:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 333,((19284171:ℤ)+(31932:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 333,((19284171:ℤ)+(31932:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_col_finite63:
  (∑ i∈Finset.range 85,(((((1852:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=658580:=by
 have h:=sum_range_quad6430 85 7412 8 0
 have eq:(∑ i∈Finset.range 85,(((((1852:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ)))) =
   ∑ i∈Finset.range 85,((7412:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 85,((7412:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_finite63:
  (∑ i∈Finset.range 85,
   (((((1852:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((8554+1852:ℕ):ℤ)+5*i+1)))) =
   1776617385:=by
 have h:=sum_range_quad6430 85 19284171 37491 18
 have eq:(∑ i∈Finset.range 85,
   (((((1852:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((8554+1852:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 85,((19284171:ℤ)+(37491:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 85,((19284171:ℤ)+(37491:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def debtFormula6430 (q H:ℕ) (n:Fin 6→ℤ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 ∑ c,n c*((primaryCoeff6430 c).1*(T+1)+(primaryCoeff6430 c).2.1*H+(primaryCoeff6430 c).2.2*q +
  regularUnits6430 c*(T+(plan6430.s:ℤ)*H+1) +
  tailColumns6430 c*(T+1)+tailSpectral6430 c*H)
theorem debt_formula_eq6430 (q H:ℕ) (n:Fin 6→ℕ):
  classDebtZ50 plan6430 q H n=debtFormula6430 q H (fun c=> n c):=by
 unfold classDebtZ50 debtFormula6430
 apply Finset.sum_congr rfl
 intro c _
 have hp:primaryDebt plan6430 q H c =
   (primaryCoeff6430 c).1*(q*plan6430.seed+1) +
   (primaryCoeff6430 c).2.1*H+(primaryCoeff6430 c).2.2*q:=by
  fin_cases c <;>
   norm_num[primaryDebt,primaryCoeff6430,plan6430,Plan.base,classOrder,classPrimary,classMiss,
    loc_2879_1851.1,loc_2879_1851.2,
    loc_2880_1851.1,loc_2880_1851.2,
    loc_2880_1852.1,loc_2880_1852.2,
    loc_2964_1851.1,loc_2964_1851.2,
    loc_2965_1852.1,loc_2965_1852.2,
    loc_3211_1851.1,loc_3211_1851.2,
    loc_3213_1852.1,loc_3213_1852.2,
    loc_3654_1851.1,loc_3654_1851.2,
    loc_3655_1851.1,loc_3655_1851.2,
    loc_3657_1852.1,loc_3657_1852.2] <;>
   ring
 have hr:regularDebt plan6430 q H c =
   regularUnits6430 c*(q*plan6430.seed+(plan6430.s:ℤ)*H+1):=by
  fin_cases c
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430,Plan.base,classPrimary,classMiss]
  ·simp[regularDebt,regularUnits6430]
  ·change (Fintype.card (B6402RegularSystem.Tests 3657 1852 777 8554
    (q*451815548+1852*H)):ℤ)=3006213*((q:ℤ)*451815548+1852*H+1)
   rw[B6402RegularSystem.card_tests 3657 1852 777 8554 _ (by decide) (by decide)]
   push_cast;ring
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430]
 have ht:tailDebtZ50 plan6430 q H c =
   tailColumns6430 c*(q*plan6430.seed+1)+tailSpectral6430 c*H:=by
  fin_cases c
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·change tailBillZ50 1852 (8554+1852) (q*451815548) H 85 4 =
    658580*((q:ℤ)*451815548+1)+1776617385*H
   rw[tailBill_linear6430,tail_col_finite63,tail_spec_finite63]
   push_cast;ring
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·change tailBillZ50 1852 (8554+1852) (q*451815548) H 333 1 =
    727605*((q:ℤ)*451815548+1)+8333805519*H
   rw[tailBill_linear6430,tail_col_257,tail_spec_257]
   push_cast;ring
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
 rw[hp,hr,ht]
 ring
def planWidth6430 (n:Fin 6→ℤ):ℤ:=
 2*((plan6430.base:ℤ)*A6430+(∑ c,n c*classMiss plan6430 c) +
  ((plan6430.b:ℤ)+plan6430.boost)*n 5)-1
def rawMargin6430 (q H h:ℕ) (a:Profile):ℤ:=
 let W:=planWidth6430 a.counts
 let T:ℤ:=q*plan6430.seed
 momentFormula sourceMoments6430 W T q h a.tau 1 -
  momentFormula cofactorMoments6430 (W-a.wf) (T-H) q h a.tau 2 -
  2*debtFormula6430 q H a.counts
def exteriorDelta6430 (q H h:ℕ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 1852*(exteriorSlope6412 sourceMoments6430 T q h -
     exteriorSlope6412 cofactorMoments6430 (T-H) q h) -
 2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)
def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 rawMargin6430 q H h a+exteriorDelta6430 q H h*r
def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
 let W:=planWidth6430 a.counts+1852*r
 1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
 1048575*((plan6430.J:ℤ)+plan6430.s-5)+a.tau*(plan6430.s-1)≤ W-a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5641700)
  (ht:0≤ a.wf-5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf-5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)≤501248)
  (hderiv:3*(a.wf-5242874)+4*(a.n0+a.n1)<1048576+2*a.n3)
  (band:21555000+1040*a.n3≤133*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)+214*a.n1+68*a.n0)
  (hEv:a.e2+3*a.n3≤237600):
  ExteriorLowerPass6430 a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];omega
 have hWexp:planWidth6430 a.counts =
   11771447807-1554*(a.n0+a.n1)-888*a.e2+170*a.e1:=by
  unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((8554:ℤ)+1852)+a.tau*1852≤_
  omega
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((8554:ℤ)+1852-5)+a.tau*(1852-1)≤_
  omega
 ·have all:=exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
   (by omega) hzt (by omega) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
     -1984121966271617917612+7153141332679312*t+16172732531009932*a.n0+8084740874347072*a.n1-7964654011832726*a.n3+640328300415574*a.e2-774826250134112*a.tau+773666867683528*r+39606948572760*a.e1 :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r
   rw[hval];exact c0
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r =
     -1984319026209381324728+7153140746888763*t+16172829924104310*a.n0+8084838929786886*a.n1-7964241141641016*a.n3+639964835655052*a.e2-774865390220624*a.tau+772843586428148*r+39517785659000*a.e1 :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r
   rw[hval];exact c1
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r =
     -1984455710349371973794+7153101606802251*t+16172928530414406*a.n0+8084937536096982*a.n1-7964241141641016*a.n3+640021182117964*a.e2-774787046594376*a.tau+772726071057300*r+39506998610920*a.e1 :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r
   rw[hval];exact c2
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r =
     -3968243928152355274546+14306282649526447*t+32345465026224814*a.n0+16169481730800322*a.n1-15929308006037000*a.n3+1280656599413900*a.e2-1549652498553272*a.tau+1547333733653956*r+79213897057800*a.e1 :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r
   rw[hval];exact c3
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r =
     -3968638048027882088778+14306281477945349*t+32345659812413570*a.n0+16169677841679950*a.n1-15928482265653580*a.n3+1279929669892856*a.e2-1549730778726296*a.tau+1545687171143196*r+79035571230280*a.e1 :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r
   rw[hval];exact c4
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r =
     -3968911416307863386910+14306203197772325*t+32345857025033762*a.n0+16169875054300142*a.n1-15928482265653580*a.n3+1280042362818680*a.e2-1549574091473800*a.tau+1545452140401500*r+79013997134120*a.e1 :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
   rw[hval];exact c5
end
section
open B6445Fast49
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def spatialCap6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(plan6430.base*A6430+(∑ i,missed plan6430 f i) +
  (plan6430.b+plan6430.boost)*(three f).card)-1
def NativeExteriorSurplus6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=plan6430.s
 let J:=plan6430.J
 let T:=q*plan6430.seed
 let H:=mixed q f.F
 let W:=spatialCap6430 f+1852*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary plan6430 f i) S q T)) +
  (∑ i:R,Fintype.card (B6402RegularSystem.Tests (primaryTest plan6430 f i.val) S (missed plan6430 f i.val) J (T+S*H))) +
  Fintype.card (ExceptionalRows49 E S (J+S) T H (fun e=> missed plan6430 f e.val)) +
  Fintype.card (ExteriorTests2 926 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary plan6430 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 E S (J+S) T H (fun e=> missed plan6430 f e.val) (fun e=> tailDegree f e.val))
def NativeExteriorFactor6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (spatialCap6430 f+2*926*rho.natDegree) plan6430.s q (q*plan6430.seed),
  (changedOrdinate (shearRatio d) (source q (q*plan6430.seed) u)).natDegree≤ plan6430.J →
  exteriorTests2 f.F rho 926 plan6430.J (q*plan6430.seed+plan6430.s*mixed q f.F) u=0 →
  spatialEmbed6411 (rho^(2*926))∣resultant f.F (source q (q*plan6430.seed) u) 1 plan6430.s
private theorem exterior_positive6430 (q H h:ℕ) (hq:q=1∨q=2) (hi:H≤42*q)
  (room:h+5*q≤ H) (a:Profile) (r:ℤ)
  (positive: ∀ c:Fin 3,0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r):
  0<exteriorRaw6430 q H h a r:=by
 have p₀:0<exteriorRaw6430 q (5*q) 0 a r:=positive 0
 have p₁:0<exteriorRaw6430 q (42*q) 0 a r:=positive 1
 have p₂:0<exteriorRaw6430 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*debtFormula6430 q H a.counts =
   (42*(q:ℤ)-H)*debtFormula6430 q (5*q) a.counts +
   ((H:ℤ)-5*q-h)*debtFormula6430 q (42*q) a.counts +
   h*debtFormula6430 q (42*q) a.counts:=by
  unfold debtFormula6430
  push_cast
  simp only[Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*rawMargin6430 q H h a =
   (42*(q:ℤ)-H)*rawMargin6430 q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*rawMargin6430 q (42*q) 0 a +
   h*rawMargin6430 q (42*q) (37*q) a:=by
  unfold rawMargin6430
  push_cast
  have lhs:=moments_line6430 sourceMoments6430 q H h (planWidth6430 a.counts)
   (q*plan6430.seed) a.tau 1 0
  have rhs:=moments_line6430 cofactorMoments6430 q H h (planWidth6430 a.counts-a.wf)
   (q*plan6430.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*exteriorDelta6430 q H h =
   (42*(q:ℤ)-H)*exteriorDelta6430 q (5*q) 0 +
   ((H:ℤ)-5*q-h)*exteriorDelta6430 q (42*q) 0 +
   h*exteriorDelta6430 q (42*q) (37*q):=by
  unfold exteriorDelta6430 exteriorSlope6412
  push_cast;ring
 have eq':37*(q:ℤ)*exteriorRaw6430 q H h a r =
   (42*(q:ℤ)-H)*exteriorRaw6430 q (5*q) 0 a r +
   ((H:ℤ)-5*q-h)*exteriorRaw6430 q (42*q) 0 a r +
   h*exteriorRaw6430 q (42*q) (37*q) a r:=by
  unfold exteriorRaw6430
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have z₀:0≤42*(q:ℤ)-H:=by omega
 have z₁:0≤(H:ℤ)-5*q-h:=by omega
 have z₂:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem width_native6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i≤3):
  (spatialCap6430 f:ℤ)=planWidth6430 (fun c=> classCount f c):=by
 exact width_gen49 plan6430 (by decide) (missed plan6430 f) (pointClass f) (classCount f) (three f)
  (fun i=> (classify_site plan6430 f i (cap i)).2.1) (sum_class f (classMiss plan6430))
  (class_counts f cap).2.2.2.2.2.symm
theorem surplus_of_exterior_pass6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F≤42*q)
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (cap: ∀ i,f.k i≤3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (rho:K[X]) (pass:ExteriorLowerPass6430 (nativeProfile native d.natDegree) rho.natDegree):
  NativeExteriorSurplus6430 f d rho:=by
 let p:=plan6430
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=spatialCap6430 f+1852*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=planWidth6430 a.counts+1852*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[← counts_native6430 native cap tau,width_native6430 f cap]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,nativeProfile,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF≤ W∧1048575*(p.J+p.s)+tau*p.s≤ W ∧
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)≤ W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[← wEq,aT] at sr
  rw[← wEq,aW,aT] at cr
  dsimp only[p,plan6430] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=hrooms
 have hshape:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H≤ T∧q*(p.J+p.s)+h*p.s≤ T+1 ∧
   q*(p.J-4+(p.s-1))+h*(p.s-1)≤ T-H+1:=by
  dsimp only[T,p,plan6430,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=hseedRooms
 have pos:=exterior_positive6430 q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(rectangle_bounds 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(rectangle_bounds 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1 =
   momentFormula sourceMoments6430 W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 1852 q (q*451815548) 8554 tau h 1 =
   momentFormula sourceMoments6430 W ((q:ℤ)*451815548) q h tau 1
  have ht:((q*451815548:ℕ):ℤ)=(q:ℤ)*451815548:=by push_cast;rfl
  rw[← ht]
  exact (rectangle_moment_formula 1048575 W 1852 q (q*451815548) 8554 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m W (q*451815548:ℕ) q h tau 1) source6430_receipt)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula cofactorMoments6430 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 1851 q (q*451815548-H) 8550 tau h 2 =
   momentFormula cofactorMoments6430 ((W:ℤ)-f.WF) ((q:ℤ)*451815548-H) q h tau 2
  have ht:((q*451815548-H:ℕ):ℤ)=(q:ℤ)*451815548-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[← Nat.cast_sub wle,← ht]
  exact (rectangle_moment_formula 1048575 (W-f.WF) 1851 q (q*451815548-H) 8550 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m (W-f.WF:ℕ) (q*451815548-H:ℕ) q h tau 2) cofactor6430_receipt)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i≤5500:=by
  intro i;unfold B6407ZeroMiddleHybrid.primary missed;dsimp only[p,plan6430,Plan.base];split_ifs<;>decide
 have debt:=native_debt_leZ50 p f cap H hT (by decide)
  (fun i=> by have:=hprim i;dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=> by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
 have de:classDebtZ50 p q H (classCount f)≤ debtFormula6430 q H a.counts:=
  le_of_eq ((debt_formula_eq6430 q H (classCount f)).trans
   (congrArg (debtFormula6430 q H) (counts_native6430 native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (ExteriorTests2 926 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(exteriorUnits6430:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[exteriorTests2_card,exteriorUnits_eq6430]
  push_cast;rfl
 have hwfEq:momentFormula sourceMoments6430 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*debtFormula6430 q H a.counts-2*(extRows:ℤ)=exteriorRaw6430 q H h a r:=by
  unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412 momentFormula
  rw[wEq,← aW,← aT,eRows]
  ring
 have hpos':0 < momentFormula sourceMoments6430 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*debtFormula6430 q H a.counts-2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only[NativeExteriorSurplus6430]
 rw[gradedCount_card wY (spatialCap6430 f+1852*rho.natDegree-f.WF) (plan6430.s-1) q
   (q*plan6430.seed-mixed q f.F) (plan6430.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  gradedCount_card wY (spatialCap6430 f+1852*rho.natDegree) plan6430.s q
   (q*plan6430.seed) plan6430.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,plan6430] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def JetCap1Certificate6430 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤15962 ∧
  E.card≤2097152*(42*q)+10000000000000000*q ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤451893332*q) ∧
  weightedSupportDegree Q wY≤17342867431 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2880:ℤ)*((Az z).card-(A6430:ℤ))≤335117679)
private theorem native_load6430 {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (agreement:A6430≤ Az.card):
  spatialCap6430 f < ∑ i,if i∈Az then 2*primary plan6430 f i else 2*missed plan6430 f i:=by
 exact load_gen49 f.k (missed plan6430 f) Az plan6430.base (plan6430.b+plan6430.boost) A6430
  (B6407BetaMarked.all_three_fits d) (by decide) agreement
private theorem final_price49 (w reg ex3 ex2 ex1 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1554*reg ≤
    2*(2880*(A6430:ℤ)+777*reg+85*ex1+333*ex2 +
     777*ex3)-1+1852*(wf-1048574))
  (hord:(2*2880)*c+2*777*ex3+1852*ordSum≤ lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap≤72500) (he:ex2≤237600) (hu:ex1≤250624):
  w-lineSum+2*2880*(c-(A6430:ℤ))≤335117679:=by
 linarith only[hwt,hord,charge,hg,he,hu]
private theorem missed_trim49 (a r u e:ℕ)
  (z:a=plan6430.b*r+plan6430.u*u+plan6430.v*e):a=777*r+85*u+333*e:=by
 dsimp only[plan6430] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem jetcap1_wmax_aux (w reg ex3 ex2 ex1 wf:ℕ) (hwf:wf≤5641700)
  (hev:ex2+3*ex3≤237600) (hv:ex3≤79200) (hu:ex1≤250624)
  (h:w+2*777*reg ≤
   2*(2880*1477860+(777*reg+85*ex1+333*ex2)+(777+0)*ex3)-1 +
   1852*(wf-1048574)):w≤17342867431:=by
 have h1:wf-1048574≤4593126:=by omega
 have hx:1≤2*(2880*1477860+(777*reg+85*ex1+333*ex2)+(777+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have h2:=Nat.sub_add_cancel hx
 have he:ex2≤237600:=by omega
 linarith only [h,h2,h1,he,hv,hu]
private theorem jetcap1_wtZ_aux (w reg ex3 ex2 ex1 wf:ℕ) (hwf:1048574≤ wf)
  (h:w+2*777*reg ≤
   2*(2880*1477860+(777*reg+85*ex1+333*ex2)+(777+0)*ex3)-1 +
   1852*(wf-1048574)):
  (w:ℤ)+1554*(reg:ℤ) ≤
   2*(2880*(1477860:ℤ)+777*(reg:ℤ)+85*(ex1:ℤ)+333*(ex2:ℤ)+777*(ex3:ℤ))-1 +
   1852*((wf:ℤ)-1048574):=by
 have hx:1≤2*(2880*1477860+(777*reg+85*ex1+333*ex2)+(777+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only[h]
/-- Use depth 85 on the finite first-order sites. The exterior supply
    involves the count of exactly these sites, so we retain that count in
    every corner. In the final degree bound we charge their full cost. -/
theorem exterior_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5641700)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤501248)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤237600)
  (vCap:(three f).card≤79200)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<72501)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:21555000+1040*(d.D.n3:ℤ)≤133*(8*(((d.D.W_F:ℤ)-5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+214*(d.D.n1:ℤ)+68*(d.D.n0:ℤ))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (supply:ExteriorLoss6430 d.D rho.natDegree)
  (bad:Finset K) (badCard:bad.card≤10000000000000000*q)
  (units: ∀ t∈S,t ∉ bad→IsCoprime rho (((evalZContact f.F t).coeff 1).eval (P t)))
  (jetFactor:NativeExteriorFactor6430 f den rho):
  JetCap1Certificate6430 u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i≤3:=fun i=> d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=same_counts d kcap
 have hExEq:B6407H16Total.exceptionalCount f=exceptional d.D:=B6407H16Total.exceptional_eq_native d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)≤501248:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3≤237600:=by
  rw[← hExEq,c3,← h3eq];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=B6430ZeroMiddleDirect.zero_middle_exterior_row s mid dcap R T normal B common
 have hwD:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
 have taxB:tax d.D≤ rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have hDegG2:(d.D.gj 2).natDegree≤ d.D.W_F-5242874:=by
  have h:=d.D.natDegree_gj_le 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[hw5] at h
  have hsub:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have hzt:tax d.D≤ d.D.W_F-5242874:=by
  have hden:(denominator (d.D.gj 2)).natDegree≤(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=B6407ExteriorHasse.denominator_factor (d.D.gj 2) d.D.g2_ne_zero
   have hdn:denominator (d.D.gj 2)≠0:=fun h=> d.D.g2_ne_zero (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:ExteriorLowerPass6430 (nativeProfile d den.natDegree) rho.natDegree:=by
  apply exterior_pass_of_direct_row (nativeProfile d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile,d.weight];omega
  ·simp only[nativeProfile];rw[d.weight];omega
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact_mod_cast finiteOnes_le d.D
  ·simp only[nativeProfile];omega
  ·simp only[nativeProfile,← stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[nativeProfile,← stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[nativeProfile]
   have hw:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)≤501248:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold B6407SmallGateOrdinary.DerivativeGate at deriv
   simp only[nativeProfile,d.weight,c0,c1]
   omega
  ·exact band
  ·simp only[nativeProfile];unfold exceptional at hEvD;exact_mod_cast hEvD
 have hsurp:=surplus_of_exterior_pass6430 hq f height d kcap den red rho hpass
 have hH:mixed q f.F≤ q*plan6430.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42≤ plan6430.seed))
 have hwf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  model_exterior_capture_gen plan6430 rfl (by decide) (by decide) (spatialCap6430 f) 926
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*926=1852 by decide];exact hsurp)
 have qd':Q.natDegree≤15962:=qd.trans (by decide:plan6430.J+4*plan6430.s≤15962)
 let E:=Eold ∪ bad
 have hLoss:E.card≤2097152*(42*q)+10000000000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤451893332*q:=by
  intro j a
  have h2:q*plan6430.seed+plan6430.s*mixed q f.F≤451893332*q:=by
   change q*451815548+1852*mixed q f.F≤451893332*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=B6407H16Total.exceptionalCount f:=by
  have same:nativeExceptionalTwoSites d.D=ex2 f:=(native_representative_marker_sites d).2
  rw[← same,nativeExceptionalTwoSites_fibre]
  exact (B6407H16Total.exceptional_eq_native d).symm
 have hU:(ex1 f).card≤250624:=by
  have cnt:(ex1 f).card≤count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  clear * - cnt plane
  omega
 have hms:(∑ i,missed plan6430 f i)=777*(regular f).card+85*(ex1 f).card+333*(ex2 f).card:=by
  exact missed_trim49 _ _ _ _ (missed_sum_r0 plan6430 rfl f kcap)
 have hbase3000:plan6430.base=2880:=by decide
 have hw1:wY-1=1048574:=by decide
 have hWmax:weightedSupportDegree Q wY≤17342867431:=by
  unfold spatialCap6430 at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[plan6430,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card≤237600:=by rw[hEx2Eq];exact evCap
  exact jetcap1_wmax_aux _ _ _ _ _ _ wfHi hev' vCap hU wt
 have hRoot: ∀ t∈S,t ∉ E→BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree≤ wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (evalZContact f.F t) (P t)=0:=by
   rw[← b.message,← b.contact]
   unfold B6407Table4Common.KerD45Data.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[eval_linePow,← b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=> he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=> he (Finset.mem_union_right _ h))) (native_load6430 b (agreement t ht))
 have hDef: ∀ t∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2880:ℤ)*((Az t).card-(A6430:ℤ))≤335117679:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)≤72500:=by have:=gap t ht;omega
  have hcharge:=B6407BetaMarked.charge_identity b kcap
  have hord:=order_sum_zm plan6430 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold spatialCap6430 at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[plan6430,A6430] at wt
  have hfl:1048574≤ f.WF:=by omega
  have hwtZ:(weightedSupportDegree Q wY:ℤ)+1554*((regular f).card:ℤ) ≤
    2*(2880*(A6430:ℤ)+777*((regular f).card:ℤ)+85*((ex1 f).card:ℤ)+333*((ex2 f).card:ℤ) +
     777*((three f).card:ℤ))-1+1852*((f.WF:ℤ)-1048574):=
   jetcap1_wtZ_aux _ _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)≤237600:=by rw[hEx2Eq];omega
  change (2*(2880:ℤ))*((Az t).card:ℤ)+2*(777:ℤ)*((three f).card:ℤ) +
   (1852:ℤ)*_≤_ at hord
  exact final_price49 _ _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le (by exact_mod_cast hU)
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem native_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5641700)
  (height:mixed q f.F≤42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤501248)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤237600)
  (vCap:(three f).card≤79200)
  (geom:B6407SmallGateOrdinary.Geometry f)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<72501)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:21555000+1040*(d.D.n3:ℤ)≤133*(8*(((d.D.W_F:ℤ)-5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+214*(d.D.n1:ℤ)+68*(d.D.n0:ℤ))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (large:1000000<S.card):
  JetCap1Certificate6430 u₀ u₁ q S P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  native_exterior_family6430 hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain ⟨bad,price,units⟩:=native_exterior_units6411 S P Az use z d mzero rho mon
  (fun x hx=> ⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.natDegree_gj_le 2
 change (d.D.gj 2).natDegree≤ d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree≤398826:=by omega
 have cm:rho.natDegree*mixed q f.F≤398826*(42*q):=Nat.mul_le_mul dr height
 have reserve:398826*(42*q)≤10000000000000000*q:=by
  rw[← Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:NativeExteriorFactor6430 f den rho:=by
  intro u capU tests
  exact native_exterior_factor_jetcap1 f den red mzero
   (spatialCap6430 f+2*926*rho.natDegree) plan6430.s (q*plan6430.seed) plan6430.J 926
   rho mon simple (fun x hx=> (points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i≤3:=fun i=> d.orders ▸ low.orderCap i
 exact exterior_jetcap1_certificate_6430 hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
  native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) units jfac
