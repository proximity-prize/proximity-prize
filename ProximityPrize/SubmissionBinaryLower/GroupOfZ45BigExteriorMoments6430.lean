import ProximityPrize.SubmissionBinaryLower.Z43Native
import ProximityPrize.SubmissionBinaryLower.Z45ExteriorCommon49
set_option autoImplicit false
section
/-! A separate multiplicity schedule for the small residual. -/
namespace ProximityPrize.SubmissionBinaryLower.B6445Small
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
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
/-! ### Part 1: Plan Constants, `64.50` P64 Allowance Receipt, and Moment Receipts -/
def sourceMoments6430R53:Fin 8→ℕ:= ![12459804,47830073856,2104154264,50153405193457044,229604001194976081436,14372801196173929438,13706987931016,2449762618616]
private theorem srcPrefix1759:
  affineMoments 1048575 2328 5350 2329 = ![2713285,4211018320,0,4415566429384840,7710682877313276850,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 2328 5350 5351 = ![9750012,31228532392,0,32745448058440816,122098629326465332198,0,0,0]:=by
 apply extendPairReceipt 1048575 2328 5350 2329 1511 0 2328 0 2329 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source6430_receiptR53:
  affineMoments 1048575 2328 5350 7679=sourceMoments6430R53:=by
 apply extendPairReceipt 1048575 2328 5350 5351 1164 1 2327 2 2327 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def cofactorMoments6430R53:Fin 8→ℕ:= ![12445143,47742681084,2101444472,50061767340841455,229031845706285295572,14344375630454220682,13679879167192,2445557019880]
private theorem cofPrefix1758:
  affineMoments 1048575 2327 5346 2328 = ![2710956,4205596408,0,4409881150720396,7697447548582451218,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 2327 5346 5346 = ![9735351,31154688580,0,32668017303847435,121700482378061043970,0,0,0]:=by
 apply extendPairReceipt 1048575 2327 5346 2328 1509 0 2327 0 2328 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 2327 5346 5347 = ![9737678,31167128722,0,32681061723038784,121770217843057995724,0,0,0]:=by
 rw [show (5347:ℕ)=5346+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 2327 5346 7673 = ![12445142,47742673411,2101442145,50061759295127807,229031783971524474468,14344356908078561786,13679861312121,2445551604951]:=by
 apply extendPairReceipt 1048575 2327 5346 5347 1163 1 2327 2 2325 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor6430_receiptR53:
  affineMoments 1048575 2327 5346 7674=cofactorMoments6430R53:=by
 rw [show (7674:ℕ)=7673+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430R53 (t n₀ n₁ v E z r B:ℤ)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤282000) (hzt:z≤t) (supply:z≤r+n₀+v+E+n₁+B)
  (band:214*(8*(t)+12*n₀+7*n₁-2097176)+150*n₁+1150*n₀≤16777120+(48*E+1668*v)∧4*n₁+5*E+32*v+4*B≤37200+3*(8*(t)+12*n₀+7*n₁-2097176)∧127*n₁+64*(E+16*v+4*B)≤2097152+65*(8*(t)+12*n₀+7*n₁-2097176)∧127*n₁+128*(2*E+16*v+4*B)≤2097152+129*(8*(t)+12*n₀+7*n₁-2097176)∧2*n₁+2*E+8*v≤18600+(8*(t)+12*n₀+7*n₁-2097176)∧381*n₁+128*(E+16*v+4*B)≤6291456+131*(8*(t)+12*n₀+7*n₁-2097176))
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -1911762590635521235480+7387152634621344*t+12679094328927672*n₀+6223290138704288*n₁ - 7257409968075990*v+288027974343308*E - 1608464446320328*z+1606674834658608*r ∧
  0 < -1912271040440686498584+7387152174151053*t+12679248760235704*n₀+6223444972427132*n₁ - 7256951547728994*v+287948991701900*E - 1608542199765792*z+1605040128337272*r ∧
  0 < -1912452833276314125260+7387074420705589*t+12679400958413176*n₀+6223597170604604*n₁ - 7256951547728994*v+288057876564044*E - 1608386592612560*z+1604806717693560*r ∧
  0 < -3823525178050615280468+14774305256797545*t+25358188636495044*n₀+12446580266924352*n₁ - 14514819923925294*v+576055948201428*E - 3216928889930864*z+3213349666609752*r ∧
  0 < -3824542077660945806676+14774304335856963*t+25358497499111108*n₀+12446889934370040*n₁ - 14513903083231302*v+575897982918612*E - 3217084396821792*z+3210080253967080*r ∧
  0 < -3824905663332201060028+14774148828966035*t+25358801895466052*n₀+12447194330724984*n₁ - 14513903083231302*v+576115752642900*E - 3216773182515328*z+3209613432679656*r:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
abbrev plan6430:Plan:=⟨2468,2328,759,5350,0,593581000,0,0,216⟩
def jetcap1Witness (q:ℕ):CapWitness:=
 ⟨true,926,(if q=1 then 7762870272 else 5810803479),(if q=1 then 128 else 171),(if q=1 then 135 else 141),(if q=1 then 429871 else 429865),9465893272,(if q=1 then 7774209998 else 11661477765),0,0⟩
def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem loc_1479_1872:
  rankKerD 1709 2328=4235030175∧localMoment 1709 2328=8902139120955:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1479_1871:
  rankKerD 1709 2327=4233568980∧localMoment 1709 2327=8897073644955:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1478_1871:
  rankKerD 1708 2327=4228130942∧localMoment 1708 2327=8883156430799:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2110_1872:
  rankKerD 2468 2328=9600854918∧localMoment 2468 2328=24565143350350:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2108_1871:
  rankKerD 2466 2327=9580243133∧localMoment 2466 2327=24496348846248:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2107_1871:
  rankKerD 2465 2327=9571472531∧localMoment 2465 2327=24468049835670:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1874_1872:
  rankKerD 1925 2328=5506329675∧localMoment 1925 2328=12279203538525:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1872_1871:
  rankKerD 1923 2327=5491813652∧localMoment 1923 2327=12237728829599:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment
/-! ### Part 2: Exact Debt & Exterior Margin Formulas at `A = 1478581` -/
def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(1461195,4233568980,-5065476000),
  (6899233,4228130942,-18982690156),
  (6899233,4228130942,-18982690156),
  (20611785,9580243133,-68794504102),
  (14516023,5491813652,-41474708926),
  (29382387,9571472531,-97093514680)] c
def regularUnits6430:Fin 6→ℤ:= ![0,0,0,2657259,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,0,0,549504,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,0,0,4584148776,0]
def exteriorUnits6430:ℕ:=15711672
theorem exteriorUnits_eq6430:
  (∑ i:Fin 1164,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
 have total (a:ℕ):(∑ i:Fin 1164,(a+2*i.val+1))=1164*(a+1)+2*(1164*1163/2):=by
  have eq (i:Fin 1164):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only [eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 1164,if h:i<1164 then (⟨i,h⟩:Fin 1164).val else 0) =
    ∑ i∈Finset.range 1164,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp [Finset.mem_range.mp hi]
  rw [cutEq,Finset.sum_range_id]
  omega
 rw [total]
 decide
private theorem sum_range_quad6430 (n:ℕ) (a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ) - 1)*b +
    (n:ℤ)*((n:ℤ) - 1)*(2*(n:ℤ) - 1)*c:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw [Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem tailBill_linear6430 (s J T H depth d:ℕ):
  tailBillZ50 s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold tailBillZ50
 rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem tail_col_395:
  (∑ i∈Finset.range 216,(((((2328:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=549504:=by
 have h:=sum_range_quad6430 216 2329 2 0
 have eq:(∑ i∈Finset.range 216,(((((2328:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 216,((2329:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw [eq]
 generalize (∑ i∈Finset.range 216,((2329:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_395:
  (∑ i∈Finset.range 216,
   (((((2328:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((5350+2328:ℕ):ℤ)+5*i+1)))) =
   4584148776:=by
 have h:=sum_range_quad6430 216 17884391 29332 12
 have eq:(∑ i∈Finset.range 216,
   (((((2328:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((5350+2328:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 216,((17884391:ℤ)+(29332:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw [eq]
 generalize (∑ i∈Finset.range 216,((17884391:ℤ)+(29332:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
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
   norm_num [primaryDebt,primaryCoeff6430,plan6430,Plan.base,classOrder,classPrimary,classMiss,
    loc_1479_1872.1,loc_1479_1872.2,loc_1479_1871.1,loc_1479_1871.2,
    loc_1478_1871.1,loc_1478_1871.2,loc_2110_1872.1,loc_2110_1872.2,
    loc_2108_1871.1,loc_2108_1871.2,loc_2107_1871.1,loc_2107_1871.2,
    loc_1874_1872.1,loc_1874_1872.2,loc_1872_1871.1,loc_1872_1871.2] <;>
   ring
 have hr:regularDebt plan6430 q H c =
   regularUnits6430 c*(q*plan6430.seed+(plan6430.s:ℤ)*H+1):=by
  fin_cases c
  ·simp [regularDebt,regularUnits6430]
  ·simp [regularDebt,regularUnits6430,Plan.base,classPrimary,classMiss]
  ·simp [regularDebt,regularUnits6430]
  ·change (Fintype.card (B6402RegularSystem.Tests 2468 2328 759 5350
    (q*593581000+2328*H)):ℤ)=2657259*((q:ℤ)*593581000+2328*H+1)
   rw [B6402RegularSystem.card_tests 2468 2328 759 5350 _ (by decide) (by decide)]
   push_cast;ring
  ·simp [regularDebt,regularUnits6430]
  ·simp [regularDebt,regularUnits6430]
 have ht:tailDebtZ50 plan6430 q H c =
   tailColumns6430 c*(q*plan6430.seed+1)+tailSpectral6430 c*H:=by
  fin_cases c
  ·simp [tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp [tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp [tailDebtZ50,tailColumns6430,tailSpectral6430,tailBillZ50]
  ·simp [tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·change tailBillZ50 2328 (5350+2328) (q*593581000) H 216 1 =
    549504*((q:ℤ)*593581000+1)+4584148776*H
   rw [tailBill_linear6430,tail_col_395,tail_spec_395]
   push_cast;ring
  ·simp [tailDebtZ50,tailColumns6430,tailSpectral6430]
 rw [hp,hr,ht]
 ring
def planWidth6430 (n:Fin 6→ℤ):ℤ:=
 2*((plan6430.base:ℤ)*A6430+(∑ c,n c*classMiss plan6430 c) +
  ((plan6430.b:ℤ)+plan6430.boost)*n 5) - 1
def rawMargin6430 (q H h:ℕ) (a:Profile):ℤ:=
 let W:=planWidth6430 a.counts
 let T:ℤ:=q*plan6430.seed
 momentFormula sourceMoments6430R53 W T q h a.tau 1 -
  momentFormula cofactorMoments6430R53 (W - a.wf) (T - H) q h a.tau 2 -
  2*debtFormula6430 q H a.counts
def exteriorDelta6430 (q H h:ℕ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 2328*(exteriorSlope6412 sourceMoments6430R53 T q h -
     exteriorSlope6412 cofactorMoments6430R53 (T - H) q h) -
 2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)
def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 rawMargin6430 q H h a+exteriorDelta6430 q H h*r
def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
 let W:=planWidth6430 a.counts+2328*r
 1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
 1048575*((plan6430.J:ℤ)+plan6430.s - 5)+a.tau*(plan6430.s - 1)≤ W - a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r
/-! ### Part 3: Direct Closure of `ExteriorLowerPass6430` from `(Z)` Alone -/
/-- The same common-root count B appears in both the resultant and locator bounds. -/
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5524874)
  (ht:0≤ a.wf - 5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf - 5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf - 5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf - 5242874)+2*(a.n0+a.n1)≤482480)
  (hderiv:3*(a.wf - 5242874)+4*(a.n0+a.n1)<1048576+2*a.n3)
  (band:214*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)+150*a.n1+1150*a.n0≤16777120+(48*a.e2+1668*a.n3)∧4*a.n1+5*a.e2+32*a.n3+4*B≤37200+3*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)∧127*a.n1+64*(a.e2+16*a.n3+4*B)≤2097152+65*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)∧127*a.n1+128*(2*a.e2+16*a.n3+4*B)≤2097152+129*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)∧2*a.n1+2*a.e2+8*a.n3≤18600+(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)∧381*a.n1+128*(a.e2+16*a.n3+4*B)≤6291456+131*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176))
  (hEv:a.e2+3*a.n3≤101200):
  ExteriorLowerPass6430 a r:=by
 set t:ℤ:=a.wf - 5242874
 have hwf:a.wf=t+5242874:=by dsimp [t];ring
 have hWexp:planWidth6430 a.counts =
   8237266593 - 1518*(a.n0+a.n1) - 1086*a.e2:=by
  unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
  rw [Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·-- Source room: 1048575 * (5350 + 2328) + 2328 * tau ≤ planWidth6430 + 2328 * r
  dsimp only
  rw [hWexp]
  change 1048575*((5350:ℤ)+2328)+a.tau*2328≤_
  linarith
 ·-- Cofactor room: 1048575 * (5350 + 2328 - 5) + 2327 * tau ≤ planWidth6430 + 2328 * r - wf
  dsimp only
  rw [hWexp,hwf]
  change 1048575*((5350:ℤ)+2328 - 5)+a.tau*(2328 - 1)≤_
  linarith
 ·have all:=exterior_corners6430R53 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
   (by linarith only [hwf,upper]) hzt (by linarith only [hzsup,hfle]) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
     -1911762590635521235480+7387152634621344*t+12679094328927672*a.n0+6223290138704288*a.n1 - 7257409968075990*a.n3+288027974343308*a.e2 - 1608464446320328*a.tau+1606674834658608*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r
   rw [hval];exact c0
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r =
     -1912271040440686498584+7387152174151053*t+12679248760235704*a.n0+6223444972427132*a.n1 - 7256951547728994*a.n3+287948991701900*a.e2 - 1608542199765792*a.tau+1605040128337272*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r
   rw [hval];exact c1
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r =
     -1912452833276314125260+7387074420705589*t+12679400958413176*a.n0+6223597170604604*a.n1 - 7256951547728994*a.n3+288057876564044*a.e2 - 1608386592612560*a.tau+1604806717693560*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r
   rw [hval];exact c2
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r =
     -3823525178050615280468+14774305256797545*t+25358188636495044*a.n0+12446580266924352*a.n1 - 14514819923925294*a.n3+576055948201428*a.e2 - 3216928889930864*a.tau+3213349666609752*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r
   rw [hval];exact c3
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r =
     -3824542077660945806676+14774304335856963*t+25358497499111108*a.n0+12446889934370040*a.n1 - 14513903083231302*a.n3+575897982918612*a.e2 - 3217084396821792*a.tau+3210080253967080*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r
   rw [hval];exact c4
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r =
     -3824905663332201060028+14774148828966035*t+25358801895466052*a.n0+12447194330724984*a.n1 - 14513903083231302*a.n3+576115752642900*a.e2 - 3216773182515328*a.tau+3209613432679656*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
   rw [hval];exact c5
end ProximityPrize.SubmissionBinaryLower.B6445Small
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6445Small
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
open B6445Fast49
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
/-! ### Part 4: Surplus, Capture, and Priced Certificate at `A = 1478581` -/
noncomputable def spatialCap6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(plan6430.base*A6430+(∑ i,missed plan6430 f i) +
  (plan6430.b+plan6430.boost)*(three f).card) - 1
def NativeExteriorSurplus6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=plan6430.s
 let J:=plan6430.J
 let T:=q*plan6430.seed
 let H:=mixed q f.F
 let W:=spatialCap6430 f+2328*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary plan6430 f i) S q T)) +
  (∑ i:R,Fintype.card (B6402RegularSystem.Tests (primaryTest plan6430 f i.val) S (missed plan6430 f i.val) J (T+S*H))) +
  Fintype.card (ExceptionalRows49 E S (J+S) T H (fun e=> missed plan6430 f e.val)) +
  Fintype.card (ExteriorTests2 1164 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W - f.WF) (S - 1) q (T - H) (J - 4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary plan6430 f i - f.k i) (S - 1) q (T - H))) +
  Fintype.card (ExceptionalColumns49 E S (J+S) T H (fun e=> missed plan6430 f e.val) (fun e=> tailDegree f e.val))
def NativeExteriorFactor6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (spatialCap6430 f+2*1164*rho.natDegree) plan6430.s q (q*plan6430.seed),
  (changedOrdinate (shearRatio d) (source q (q*plan6430.seed) u)).natDegree≤ plan6430.J →
  exteriorTests2 f.F rho 1164 plan6430.J (q*plan6430.seed+plan6430.s*mixed q f.F) u=0 →
  spatialEmbed6411 (rho^(2*1164))∣resultant f.F (source q (q*plan6430.seed) u) 1 plan6430.s
private theorem exterior_positive6430 (q H h:ℕ) (hq:q=1∨q=2) (hi:H≤42*q)
  (room:h+5*q≤ H) (a:Profile) (r:ℤ)
  (positive: ∀ c:Fin 3,0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r):
  0<exteriorRaw6430 q H h a r:=by
 have p₀:0<exteriorRaw6430 q (5*q) 0 a r:=positive 0
 have p₁:0<exteriorRaw6430 q (42*q) 0 a r:=positive 1
 have p₂:0<exteriorRaw6430 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*debtFormula6430 q H a.counts =
   (42*(q:ℤ) - H)*debtFormula6430 q (5*q) a.counts +
   ((H:ℤ) - 5*q - h)*debtFormula6430 q (42*q) a.counts +
   h*debtFormula6430 q (42*q) a.counts:=by
  unfold debtFormula6430
  push_cast
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*rawMargin6430 q H h a =
   (42*(q:ℤ) - H)*rawMargin6430 q (5*q) 0 a +
   ((H:ℤ) - 5*q - h)*rawMargin6430 q (42*q) 0 a +
   h*rawMargin6430 q (42*q) (37*q) a:=by
  unfold rawMargin6430
  push_cast
  have lhs:=moments_line6430 sourceMoments6430R53 q H h (planWidth6430 a.counts)
   (q*plan6430.seed) a.tau 1 0
  have rhs:=moments_line6430 cofactorMoments6430R53 q H h (planWidth6430 a.counts - a.wf)
   (q*plan6430.seed) a.tau 2 1
  simp only [zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs - rhs - 2*debtLine
 have delta:37*(q:ℤ)*exteriorDelta6430 q H h =
   (42*(q:ℤ) - H)*exteriorDelta6430 q (5*q) 0 +
   ((H:ℤ) - 5*q - h)*exteriorDelta6430 q (42*q) 0 +
   h*exteriorDelta6430 q (42*q) (37*q):=by
  unfold exteriorDelta6430 exteriorSlope6412
  push_cast;ring
 have eq':37*(q:ℤ)*exteriorRaw6430 q H h a r =
   (42*(q:ℤ) - H)*exteriorRaw6430 q (5*q) 0 a r +
   ((H:ℤ) - 5*q - h)*exteriorRaw6430 q (42*q) 0 a r +
   h*exteriorRaw6430 q (42*q) (37*q) a r:=by
  unfold exteriorRaw6430
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have z₀:0≤42*(q:ℤ) - H:=by omega
 have z₁:0≤(H:ℤ) - 5*q - h:=by omega
 have z₂:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ) - H∨0<(H:ℤ) - 5*q - h∨0<(h:ℤ) by omega) with e | e | e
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
 let W:=spatialCap6430 f+2328*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=planWidth6430 a.counts+2328*(r:ℤ):=by
  dsimp only [W]
  push_cast
  rw [← counts_native6430 native cap tau,width_native6430 f cap]
 have aW:a.wf=(f.WF:ℤ):=by simp only [a,nativeProfile,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF≤ W∧1048575*(p.J+p.s)+tau*p.s≤ W ∧
   1048575*(p.J - 4+(p.s - 1))+tau*(p.s - 1)≤ W - f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw [← wEq,aT] at sr
  rw [← wEq,aW,aT] at cr
  dsimp only [p,plan6430] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=hrooms
 have hshape:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H≤ T∧q*(p.J+p.s)+h*p.s≤ T+1 ∧
   q*(p.J - 4+(p.s - 1))+h*(p.s - 1)≤ T - H+1:=by
  dsimp only [T,p,plan6430,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=hseedRooms
 have pos:=exterior_positive6430 q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(rectangle_bounds 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(rectangle_bounds 1048575 (W - f.WF) (p.s - 1) q (T - H) (p.J - 4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1 =
   momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 2328 q (q*593581000) 5350 tau h 1 =
   momentFormula sourceMoments6430R53 W ((q:ℤ)*593581000) q h tau 1
  have ht:((q*593581000:ℕ):ℤ)=(q:ℤ)*593581000:=by push_cast;rfl
  rw [← ht]
  exact (rectangle_moment_formula 1048575 W 2328 q (q*593581000) 5350 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m W (q*593581000:ℕ) q h tau 1) source6430_receiptR53)
 have hcofEq:rectangleDimension 1048575 (W - f.WF) (p.s - 1) q (T - H) (p.J - 4) tau h 2 =
   momentFormula cofactorMoments6430R53 ((W:ℤ) - f.WF) ((q:ℤ)*p.seed - H) q h tau 2:=by
  change rectangleDimension 1048575 (W - f.WF) 2327 q (q*593581000 - H) 5346 tau h 2 =
   momentFormula cofactorMoments6430R53 ((W:ℤ) - f.WF) ((q:ℤ)*593581000 - H) q h tau 2
  have ht:((q*593581000 - H:ℕ):ℤ)=(q:ℤ)*593581000 - H:=by
   rw [Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw [← Nat.cast_sub wle,← ht]
  exact (rectangle_moment_formula 1048575 (W - f.WF) 2327 q (q*593581000 - H) 5346 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m (W - f.WF:ℕ) (q*593581000 - H:ℕ) q h tau 2) cofactor6430_receiptR53)
 rw [hsrcEq] at src
 rw [hcofEq] at cof
 have hprim: ∀ i:I,primary p f i≤5500:=by
  intro i;unfold B6407ZeroMiddleHybrid.primary missed;dsimp only [p,plan6430,Plan.base];split_ifs<;>decide
 have debt:=native_debt_leZ50 p f cap H hT (by decide)
  (fun i=> by have:=hprim i;dsimp only [p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=> by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only [p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
 have de:classDebtZ50 p q H (classCount f)≤ debtFormula6430 q H a.counts:=
  le_of_eq ((debt_formula_eq6430 q H (classCount f)).trans
   (congrArg (debtFormula6430 q H) (counts_native6430 native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (ExteriorTests2 1164 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(exteriorUnits6430:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only [extRows,T,p]
  rw [exteriorTests2_card,exteriorUnits_eq6430]
  push_cast;rfl
 have hwfEq:momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430R53 ((W:ℤ) - f.WF) ((q:ℤ)*p.seed - H) q h tau 2 -
   2*debtFormula6430 q H a.counts - 2*(extRows:ℤ)=exteriorRaw6430 q H h a r:=by
  unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412 momentFormula
  rw [wEq,← aW,← aT,eRows]
  ring
 have hpos':0 < momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430R53 ((W:ℤ) - f.WF) ((q:ℤ)*p.seed - H) q h tau 2 -
   2*debtFormula6430 q H a.counts - 2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only [NativeExteriorSurplus6430]
 rw [gradedCount_card wY (spatialCap6430 f+2328*rho.natDegree - f.WF) (plan6430.s - 1) q
   (q*plan6430.seed - mixed q f.F) (plan6430.J - 4) d.natDegree (seedDegree d) (by decide:1<wY),
  gradedCount_card wY (spatialCap6430 f+2328*rho.natDegree) plan6430.s q
   (q*plan6430.seed) plan6430.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only [p,T,H,h,tau,r,W,extRows,plan6430] at src cof debt' hpos' ⊢
 dsimp only [wY]
 apply Int.ofNat_lt.mp
 simp only [Nat.cast_add]
 linarith only [src,cof,debt',hpos']
end
section
/-- Priced `JetCap1` certificate at `A = 1,478,901` (`4,600,0,0,0,0,0 * q` via
`jetcap1_allowance_receipt`). -/
def JetCap1Certificate6430 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤14662 ∧
  E.card≤2097152*(42*q)+10000000000000000*q ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤593678776*q) ∧
  weightedSupportDegree Q wY≤15525823457 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(1709:ℤ)*((Az z).card - (A6430:ℤ))≤198763199)
private theorem native_load6430 {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (agreement:A6430≤ Az.card):
  spatialCap6430 f < ∑ i,if i∈Az then 2*primary plan6430 f i else 2*missed plan6430 f i:=by
 exact load_gen49 f.k (missed plan6430 f) Az plan6430.base (plan6430.b+plan6430.boost) A6430
  (B6407BetaMarked.all_three_fits d) (by decide) agreement
private theorem final_price49 (w reg ex3 ex2 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1518*reg ≤
    2*(1709*(A6430:ℤ)+759*reg+216*ex2 +
     759*ex3) - 1+2328*(wf - 1048574))
  (hord:(2*1709)*c+2*759*ex3+2328*ordSum≤ lineSum)
  (charge:gap=wf - 1048574 - ordSum)
  (hg:gap≤66600) (he:ex2≤101200):
  w - lineSum+2*1709*(c - (A6430:ℤ))≤198763199:=by
 linarith only [hwt,hord,charge,hg,he]
private theorem missed_trim49 (a r u e:ℕ)
  (z:a=plan6430.b*r+plan6430.u*u+plan6430.v*e):a=759*r+216*e:=by
 dsimp only [plan6430] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem jetcap1_wmax_aux (w reg ex3 ex2 wf:ℕ) (hwf:wf≤5524874)
  (hev:ex2+3*ex3≤101200) (hv:ex3≤33734)
  (h:w+2*759*reg ≤
   2*(1709*1478581+(759*reg+216*ex2)+(759+0)*ex3) - 1 +
   2328*(wf - 1048574)):w≤15525823457:=by omega
private theorem jetcap1_wtZ_aux (w reg ex3 ex2 wf:ℕ) (hwf:1048574≤ wf)
  (h:w+2*759*reg ≤
   2*(1709*1478581+(759*reg+216*ex2)+(759+0)*ex3) - 1 +
   2328*(wf - 1048574)):
  (w:ℤ)+1518*(reg:ℤ) ≤
   2*(1709*(1478581:ℤ)+759*(reg:ℤ)+216*(ex2:ℤ)+759*(ex3:ℤ)) - 1 +
   2328*((wf:ℤ) - 1048574):=by
 have hx:1≤2*(1709*1478581+(759*reg+216*ex2)+(759+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only [h]
/-- Core `64.50` single `JetCap1` payer: given ANY exterior locator package `(rho, bad, units, jetFactor)`
and the fourth normal form at anchor `d`, produces the full `JetCap1Certificate6430` at `A = 1,478,901`
with ZERO `ZeroMiddleCases`, ZERO `Witness`/`Remaining`, ZERO tangent/PM bounds. -/
theorem exterior_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5524874)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (plane:(f.WF - 5242874)+2*(count f.k 0+count f.k 1)≤482480)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤101200)
  (vCap:(three f).card≤33734)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<66601)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
   214*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+150*(d.D.n1:ℤ)+1150*(d.D.n0:ℤ)≤16777120+(48*((B6407H16Total.nativeExceptional d.D):ℤ)+1668*(d.D.n3:ℤ))∧4*(d.D.n1:ℤ)+5*((B6407H16Total.nativeExceptional d.D):ℤ)+32*(d.D.n3:ℤ)+4*(outside.card:ℤ)≤37200+3*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧127*(d.D.n1:ℤ)+64*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤2097152+65*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧127*(d.D.n1:ℤ)+128*(2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤2097152+129*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+8*(d.D.n3:ℤ)≤18600+(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧381*(d.D.n1:ℤ)+128*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤6291456+131*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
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
 have hPlaneD:(d.D.W_F - 5242874)+2*(d.D.n0+d.D.n1)≤482480:=by
  rw [d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3≤101200:=by
  rw [← hExEq,c3,← h3eq];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=B6430ZeroMiddleDirect.zero_middle_exterior_row s mid dcap R T normal B common
 have hwD:5242874≤ d.D.W_F:=by rw [d.weight];exact wfLo
 have taxB:tax d.D≤ rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have hDegG2:(d.D.gj 2).natDegree≤ d.D.W_F - 5242874:=by
  have h:=d.D.natDegree_gj_le 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw [hw5] at h
  have hsub:d.D.W_F+1 - 5242875=d.D.W_F - 5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have hzt:tax d.D≤ d.D.W_F - 5242874:=by
  have hden:(denominator (d.D.gj 2)).natDegree≤(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=B6407ExteriorHasse.denominator_factor (d.D.gj 2) d.D.g2_ne_zero
   have hdn:denominator (d.D.gj 2)≠0:=fun h=> d.D.g2_ne_zero (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw [Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:ExteriorLowerPass6430 (nativeProfile d den.natDegree) rho.natDegree:=by
  apply exterior_pass_of_direct_row (nativeProfile d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only [nativeProfile,d.weight];omega
  ·simp only [nativeProfile];rw [d.weight];omega
  ·simp only [nativeProfile];exact Int.natCast_nonneg _
  ·simp only [nativeProfile];exact Int.natCast_nonneg _
  ·simp only [nativeProfile];exact Int.natCast_nonneg _
  ·simp only [nativeProfile];exact Int.natCast_nonneg _
  ·simp only [nativeProfile];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only [nativeProfile];exact_mod_cast finiteOnes_le d.D
  ·simp only [nativeProfile];omega
  ·simp only [nativeProfile,← stable];rw [d.weight] at hzt ⊢;omega
  ·simp only [nativeProfile,← stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only [nativeProfile]
   have hw:5242874≤ d.D.W_F:=by rw [d.weight];exact wfLo
   have h1:((d.D.W_F - 5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)≤482480:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold B6407SmallGateOrdinary.DerivativeGate at deriv
   simp only [nativeProfile,d.weight,c0,c1]
   omega
  ·exact band B common
  ·simp only [nativeProfile];unfold exceptional at hEvD;exact_mod_cast hEvD
 have hsurp:=surplus_of_exterior_pass6430 hq f height d kcap den red rho hpass
 have hH:mixed q f.F≤ q*plan6430.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42≤ plan6430.seed))
 have hwf:wY - 1≤ f.WF:=(by decide:wY - 1≤5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  model_exterior_capture_gen plan6430 rfl (by decide) (by decide) (spatialCap6430 f) 1164
   f mzero den red hH hwf rho pn away jetFactor
   (by rw [show 2*1164=2328 by decide];exact hsurp)
 have qd':Q.natDegree≤14662:=qd.trans (by decide:plan6430.J+4*plan6430.s≤14662)
 let E:=Eold ∪ bad
 have hLoss:E.card≤2097152*(42*q)+10000000000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤593678776*q:=by
  intro j a
  have h2:q*plan6430.seed+plan6430.s*mixed q f.F≤593678776*q:=by
   change q*593581000+2328*mixed q f.F≤593678776*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=B6407H16Total.exceptionalCount f:=by
  have same:nativeExceptionalTwoSites d.D=ex2 f:=(native_representative_marker_sites d).2
  rw [← same,nativeExceptionalTwoSites_fibre]
  exact (B6407H16Total.exceptional_eq_native d).symm
 have hms:(∑ i,missed plan6430 f i)=759*(regular f).card+216*(ex2 f).card:=by
  exact missed_trim49 _ _ _ _ (missed_sum_r0 plan6430 rfl f kcap)
 have hbase3000:plan6430.base=1709:=by decide
 have hw1:wY - 1=1048574:=by decide
 have hWmax:weightedSupportDegree Q wY≤15525823457:=by
  unfold spatialCap6430 at wt
  rw [hms,hbase3000,hw1] at wt
  dsimp only [plan6430,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card≤101200:=by rw [hEx2Eq];exact evCap
  exact jetcap1_wmax_aux _ _ _ _ _ wfHi hev' vCap wt
 have hRoot: ∀ t∈S,t ∉ E→BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree≤ wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (evalZContact f.F t) (P t)=0:=by
   rw [← b.message,← b.contact]
   unfold B6407Table4Common.KerD45Data.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw [eval_linePow,← b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=> he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=> he (Finset.mem_union_right _ h))) (native_load6430 b (agreement t ht))
 have hDef: ∀ t∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(1709:ℤ)*((Az t).card - (A6430:ℤ))≤198763199:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)≤66600:=by have:=gap t ht;omega
  have hcharge:=B6407BetaMarked.charge_identity b kcap
  have hord:=order_sum_zm plan6430 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold spatialCap6430 at wt
  rw [hms,hbase3000,hw1] at wt
  dsimp only [plan6430,A6430] at wt
  have hfl:1048574≤ f.WF:=by omega
  have hwtZ:(weightedSupportDegree Q wY:ℤ)+1518*((regular f).card:ℤ) ≤
    2*(1709*(A6430:ℤ)+759*((regular f).card:ℤ)+216*((ex2 f).card:ℤ) +
     759*((three f).card:ℤ)) - 1+2328*((f.WF:ℤ) - 1048574):=
   jetcap1_wtZ_aux _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)≤101200:=by rw [hEx2Eq];omega
  change (2*(1709:ℤ))*((Az t).card:ℤ)+2*(759:ℤ)*((three f).card:ℤ) +
   (2328:ℤ)*_≤_ at hord
  exact final_price49 _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
/-- End-to-end native `JetCap1` certificate using `native_exterior_family6430` +
`native_exterior_units6411` + `native_exterior_factor_jetcap1` + `ZeroMiddleDirect6430`. -/
theorem native_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5524874)
  (height:mixed q f.F≤42*q)
  (plane:(f.WF - 5242874)+2*(count f.k 0+count f.k 1)≤482480)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤101200)
  (vCap:(three f).card≤33734)
  (geom:B6407SmallGateOrdinary.Geometry f)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<66601)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
   214*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+150*(d.D.n1:ℤ)+1150*(d.D.n0:ℤ)≤16777120+(48*((B6407H16Total.nativeExceptional d.D):ℤ)+1668*(d.D.n3:ℤ))∧4*(d.D.n1:ℤ)+5*((B6407H16Total.nativeExceptional d.D):ℤ)+32*(d.D.n3:ℤ)+4*(outside.card:ℤ)≤37200+3*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧127*(d.D.n1:ℤ)+64*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤2097152+65*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧127*(d.D.n1:ℤ)+128*(2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤2097152+129*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+8*(d.D.n3:ℤ)≤18600+(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧381*(d.D.n1:ℤ)+128*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤6291456+131*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (large:1000000<S.card):
  JetCap1Certificate6430 u₀ u₁ q S P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp [use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF - 5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF - 5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  native_exterior_family6430 hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw [anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain ⟨bad,price,units⟩:=native_exterior_units6411 S P Az use z d mzero rho mon
  (fun x hx=> ⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.natDegree_gj_le 2
 change (d.D.gj 2).natDegree≤ d.D.W_F+1 - 5242875 at dmax
 rw [d.weight] at dmax
 have dr:rho.natDegree≤282000:=by omega
 have cm:rho.natDegree*mixed q f.F≤282000*(42*q):=Nat.mul_le_mul dr height
 have reserve:282000*(42*q)≤10000000000000000*q:=by
  rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw [eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:NativeExteriorFactor6430 f den rho:=by
  intro u capU tests
  exact native_exterior_factor_jetcap1 f den red mzero
   (spatialCap6430 f+2*1164*rho.natDegree) plan6430.s (q*plan6430.seed) plan6430.J 1164
   rho mon simple (fun x hx=> (points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i≤3:=fun i=> d.orders ▸ low.orderCap i
 exact exterior_jetcap1_certificate_6430 hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
  native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) units jfac
end
end ProximityPrize.SubmissionBinaryLower.B6445Small
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6445Big
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option maxHeartbeats 1500000
def sourceMoments6430:Fin 8→ℕ:= ![10547528,37251233165,1639122303,39060700522223118,164520509249772736497,10300852769779082175,9823670603271,1755910627905]
private theorem srcPrefix1759:
  affineMoments 1048575 2142 4922 2143 = ![2297296,3280538688,0,3439889214500256,5527041995398286328,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 2142 4922 4923 = ![8253446,24320639258,0,25502006292140046,87483763479524773938,0,0,0]:=by
 apply extendPairReceipt 1048575 2142 4922 2143 1390 0 2142 0 2143 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source6430_receipt:
  affineMoments 1048575 2142 4922 7065=sourceMoments6430:=by
 apply extendPairReceipt 1048575 2142 4922 4923 1071 1 2141 2 2141 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def cofactorMoments6430:Fin 8→ℕ:= ![10534039,37177258291,1636828221,38983132338428935,164074942231352933095,10278712391426651949,9802555868259,1752634677381]
private theorem cofPrefix1758:
  affineMoments 1048575 2141 4918 2142 = ![2295153,3275948382,0,3435075936681459,5516731954310423154,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 2141 4918 4918 = ![8239957,24258134794,0,25436465691217531,87173723268940596274,0,0,0]:=by
 apply extendPairReceipt 1048575 2141 4918 2142 1388 0 2141 0 2142 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 2141 4918 4919 = ![8242098,24268664232,0,25447506594377511,87228022430681377914,0,0,0]:=by
 rw [show (4919:ℕ)=4918+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 2141 4918 7059 = ![10534038,37177251232,1636826080,38983124936540151,164074889981420006839,10278696543982765405,9802540754940,1752630093500]:=by
 apply extendPairReceipt 1048575 2141 4918 4919 1070 1 2141 2 2139 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor6430_receipt:
  affineMoments 1048575 2141 4918 7060=cofactorMoments6430:=by
 rw [show (7060:ℕ)=7059+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430 (t n₀ n₁ v E z r B:ℤ)
  (h₀:0≤ n₀) (h₁:0≤ n₁) (hv:0≤ v) (hE:0≤ E) (hr:0≤ r) (hb:0≤ B)
  (upper:t≤282000) (hzt:z≤ t) (supply:z≤ r+n₀+v+E+n₁+B)
  (band:214*(8*(t)+12*n₀+7*n₁-2097176)+150*n₁+1150*n₀≤16777120+(48*E+1668*v)∧(15*n₁+8*(E+16*v+4*B)≤9*(8*(t)+12*n₀+7*n₁-2097176)∨(280*n₁+48*E+136*(E+16*v+4*B)≤4194352+144*(8*(t)+12*n₀+7*n₁-2097176)∧759*n₁+256*(E+16*v+4*B)+48*z≤48*t+265*(8*(t)+12*n₀+7*n₁-2097176)∧63*n₁+64*(2*E+16*v+4*B)≤2097152+65*(8*(t)+12*n₀+7*n₁-2097176)∧807*n₁+144*E+272*(E+16*v+4*B)≤48*t+281*(8*(t)+12*n₀+7*n₁-2097176)∧150*n₁+48*E+48*(E+16*v+4*B)≤48+186*(8*(t)+12*n₀+7*n₁-2097176))))
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -1354832590573218082967+5239309360152553*t+8894770085959760*n₀+4361196802184120*n₁ - 5138443097047716*v+396542793980556*E - 1141001518286175*z+1139618539245942*r ∧
  0 < -1355246772580055901189+5239308970393110*t+8894896378279984*n₀+4361323431762304*n₁ - 5138069466201604*v+396074799543752*E - 1141062080930352*z+1138345128850356*r ∧
  0 < -1355397632062169812116+5239248407748933*t+8895020813875828*n₀+4361447867358148*n₁ - 5138069466201604*v+396119956253840*E - 1140940870760964*z+1138163313675528*r ∧
  0 < -2709665178422750052854+10478618709771067*t+17789540154036068*n₀+8722393595599868*n₁ - 10276886183764074*v+793085587163740*E - 2282003034278268*z+2279237076199944*r ∧
  0 < -2710493542436425689298+10478617930252181*t+17789792738676516*n₀+8722646854756236*n₁ - 10276138922071850*v+792149598290132*E - 2282124159566622*z+2276690255408772*r ∧
  0 < -2710795261400653511152+10478496804963827*t+17790041609868204*n₀+8722895725947924*n₁ - 10276138922071850*v+792239911710308*E - 2281881739227846*z+2276326625059116*r:=by
 rcases band with ⟨left,h|h⟩<;>refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
