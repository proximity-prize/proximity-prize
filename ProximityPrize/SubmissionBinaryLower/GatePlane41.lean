import ProximityPrize.SubmissionBinaryLower.GateFourth41
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate regular_capture_cleared)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
private theorem fixed_tests_sum48 {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m≤ J+s) (hi:b≤ m) (n:ℕ) (g:R→ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (B6402RegularSystem.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  B6402RegularSystem.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
private theorem g2_src_early:
  affineMoments 1048575 4592 24590 4593 =
   ![10550121,32297437088,0,33866268945831056,116643896816678614628,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_8607:
  affineMoments 1048575 4592 24590 24589 =
   ![102381751,1372166839602,0,1438819616864481534,23824077066026003196504,0,0,0]:=by
 apply extendPairReceipt 1048575 4592 24590 4593 9998 0 4592 0 4593 0 0 (by decide) _ _ g2_src_early
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_full:
  affineMoments 1048575 4592 24590 24590 =
   ![102386343,1372279752290,0,1438938014275760198,23826988339971934265600,0,0,0]:=by
 rw [show (24590:ℕ)=24589+1 by decide,momentsNext,g2_src_8607]
 decide +kernel
private theorem g2_src_moments:
  moments 1048575 4592 24590 =
   (102386343,1372279752290,1438938014275760198,23826988339971934265600):=by
 rw [moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_early:
  affineMoments 1048575 4591 24585 4592 =
   ![10545528,32276346032,0,33844153402331384,116542342240928120804,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_8602:
  affineMoments 1048575 4591 24585 24584 =
   ![102338796,1371310647980,0,1437921835878954608,23804363593552338805736,0,0,0]:=by
 apply extendPairReceipt 1048575 4591 24585 4592 9996 0 4591 0 4592 0 0 (by decide) _ _ g2_cof_early
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only [diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_full:
  affineMoments 1048575 4591 24585 24585 =
   ![102343387,1371423513124,0,1438040183436788063,23807273049914116463456,0,0,0]:=by
 rw [show (24585:ℕ)=24584+1 by decide,momentsNext,g2_cof_8602]
 decide +kernel
private theorem g2_cof_moments:
  moments 1048575 4591 24585 =
   (102343387,1371423513124,1438040183436788063,23807273049914116463456):=by
 rw [moments_eq_affineMoments,g2_cof_full];rfl
private theorem g2_loc_4192_1550:
  rankKerD 11570 4592=508954102531∧localMoment 11570 4592=4760601583939670:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_4192_1549:
  rankKerD 11570 4591=508862814565∧localMoment 11570 4591=4759552858590530:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3596_1550:
  rankKerD 10052 4592=374219307490∧localMoment 10052 4592=3128301985968936:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3595_1549:
  rankKerD 10051 4591=374072106002∧localMoment 10051 4591=3126680897960116:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3060_1550:
  rankKerD 8762 4592=276356863735∧localMoment 8762 4592=2078138697724766:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3058_1549:
  rankKerD 8760 4591=276169944660∧localMoment 8760 4591=2076264369624780:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3000_1550:
  rankKerD 8534 4592=260649728389∧localMoment 8534 4592=1921507889255962:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_2998_1549:
  rankKerD 8532 4591=260469893502∧localMoment 8532 4591=1919740085188128:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3850_1550:
  rankKerD 9991 4592=369247408428∧localMoment 9991 4592=3072031487601708:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3847_1549:
  rankKerD 9988 4591=368939324390∧localMoment 9988 4591=3068601296429872:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def gate2Weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 17068*A6430+456*(regular f).card+1518*241443+5950*(three f).card -
  1518*(f.WF - 5242874) - 1
noncomputable def gate2Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 11570
 else if f.k i=1 then 10052
 else if f.k i=2 then (if i∈regular f then 8762 else 8534)
 else 9991
noncomputable def gate2Miss {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 228 else 0
def gate2LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 4592:ℤ)*(T+1) - q*localMoment m 4592 -
  ((rankKerD (m - k) 4591:ℤ)*((T:ℤ) - H+1) - q*localMoment (m - k) 4591)
def gate2GroupedCost (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*gate2LocalCost q T H 11570 0 +
 (n₁:ℤ)*gate2LocalCost q T H 10052 1 +
 (nₑ:ℤ)*gate2LocalCost q T H 8534 2 +
 (nᵣ:ℤ)*gate2LocalCost q T H 8762 2 +
 (n₃:ℤ)*gate2LocalCost q T H 9991 3
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=537411651*q
 ((W+1)*(((T:ℤ)+1)*102386343 - q*1372279752290) -
  (((T:ℤ)+1)*1438938014275760198 - q*23826988339971934265600)) -
 ((W - WF+2)*(((T:ℤ) - H+1)*102343387 - q*1371423513124) -
  (((T:ℤ) - H+1)*1438040183436788063 - q*23807273049914116463456)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8762 4592 228 24589:ℤ)*((T:ℤ)+4592*H+1))
def gate2EncodedMargin (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -8461289726971493565448+19957343652898572*t+95171033427804988*n₀+35075021698807660*n₁ -490691871142808*n₃+177396995392*nₑ
  else
   -8458389488169738283720+19950814349494746*t+95150572384204984*n₀+35065883074726948*n₁ -473823729156812*n₃+581358764680*nₑ
 else
  if upper=false then
   -16922579438202845968756+39914687268660965*t+190342066678516134*n₀+70150043332348522*n₁ -981383741375514*n₃+354793990784*nₑ
  else
   -16916778960599335405300+39901628661853313*t+190301144591316126*n₀+70131766084187098*n₁ -947647457403522*n₃+1162717529360*nₑ

theorem gate2_exact_endpoint (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  gate2ExactMargin q (17068*A6430 - 1+456*(nᵣ:ℤ)+1518*(241443 - t)+5950*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  gate2EncodedMargin q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152 - (n₀:ℤ) - n₁ - n₃ - nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num [gate2ExactMargin,gate2EncodedMargin,gate2GroupedCost,gate2LocalCost,feeRows,A6430,
   g2_loc_4192_1550.1,g2_loc_4192_1550.2,g2_loc_4192_1549.1,g2_loc_4192_1549.2,
   g2_loc_3596_1550.1,g2_loc_3596_1550.2,g2_loc_3595_1549.1,g2_loc_3595_1549.2,
   g2_loc_3060_1550.1,g2_loc_3060_1550.2,g2_loc_3058_1549.1,g2_loc_3058_1549.2,
   g2_loc_3000_1550.1,g2_loc_3000_1550.2,g2_loc_2998_1549.1,g2_loc_2998_1549.2,
   g2_loc_3850_1550.1,g2_loc_3850_1550.2,g2_loc_3847_1549.1,g2_loc_3847_1549.2,part] <;>
  ring
private theorem gate2_endpoint_positive (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ)
  (hp:0<q) (hi:H≤42*q)
  (p0:0<gate2ExactMargin q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
  (p1:0<gate2ExactMargin q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ):
  0<gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ:=by
 have eq:(42*(q:ℤ))*gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ =
   ((42*(q:ℤ)) - H)*gate2ExactMargin q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
   (H:ℤ)*gate2ExactMargin q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ:=by
  unfold gate2ExactMargin gate2GroupedCost gate2LocalCost
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ≤0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0≤(H:ℤ):=Int.natCast_nonneg H
 have h2:0≤42*(q:ℤ) - H:=by omega
 rcases (show 0<(H:ℤ)∨0<42*(q:ℤ) - H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def Gate2Pass (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ∧
 0<gate2EncodedMargin q true t n₀ n₁ n₃ nₑ
theorem gate2_failure_bounds (q:ℕ) (hq:q=1∨q=2)
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃≤ t) (hv:n₃≤68460) (hfail: ¬Gate2Pass q t n₀ n₁ n₃ nₑ):
  100*t+540*n₀+200*n₁+11*n₃≤48248000:=by
 have result:100*t+540*n₀+200*n₁+11*n₃≤48248000:=by
  unfold Gate2Pass at hfail
  push Not at hfail
  by_cases h0:0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
  ·have h1:=hfail h0
   rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
  ·have h1:gate2EncodedMargin q false t n₀ n₁ n₃ nₑ≤0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
 exact result
def Gate2Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤42957 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤537604515*q) ∧
  weightedSupportDegree Q wY≤46437463905 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(10811:ℤ)*((Az z).card - (A6430:ℤ))≤220405800)
private theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*24589≤ W) (r:q*24589≤ T+1):
  (linearDimension 1048575 W 4592 q T 24589 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*102386343 - q*1372279752290) -
    (((T:ℤ)+1)*1438938014275760198 - q*23826988339971934265600):=by
 have ss:=dimension_eq_moments 1048575 W 4592 q T 24589 1 (by decide) (by decide) h r
 dsimp only at ss
 rw [g2_src_moments] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤ W) (hT:H≤ T)
  (h:1048575*24584≤ W - WF) (r:q*24584≤ T - H+1):
  (linearDimension 1048575 (W - WF) 4591 q (T - H) 24584 2:ℤ) =
   ((W:ℤ) - WF+2)*(((T:ℤ) - H+1)*102343387 - q*1371423513124) -
    (((T:ℤ) - H+1)*1438040183436788063 - q*23807273049914116463456):=by
 have cs:=dimension_eq_moments 1048575 (W - WF) 4591 q (T - H) 24584 2 (by decide) (by decide) h r
 dsimp only at cs
 rw [g2_cof_moments] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem generic_regular_capture_cleared_6430
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1≤ s) (hH:H≤ T)
  (x:I' ↪ K') (y:I'→K'[X]) (hy: ∀ i,(y i).natDegree≤ q)
  (k m b:I'→ℕ) (reg:R'→I') (br:R'→ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i∧br r=extra)
  (marks: ∀ i,b i≠0 → ∃ r,reg r=i∧br r=b i)
  (fc:KerDIdx w WF 1→K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w - 1≤ WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W - wdeg w F) (s - 1) q (T - mixed q F) (J - 5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i - k i) (s - 1) q (T - H)))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤ Fintype.card R'*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q w+2*extra*R₀.card≤ W+s*(WF - (w - 1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤ lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈Az then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w - 1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only [ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only [ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W - wdeg w F) (s - 1) q (T - mixed q F) (J - 5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i - k i) (s - 1) q (T - H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw [exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty→I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) hae
 have deg:=B6407MixedTotal.resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le td
 exact cleared_from_solution hw hs x y reg (Empty.elim:Empty→I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem gate2_local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
  (∑ i:I,gate2LocalCost q T H (gate2Depth f i) (f.k i)) =
   gate2GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   gate2LocalCost q T H (gate2Depth f i) (f.k i) =
   (if i∈s0 then gate2LocalCost q T H 11570 0 else 0) +
   (if i∈s1 then gate2LocalCost q T H 10052 1 else 0) +
   (if i∈s2e then gate2LocalCost q T H 8534 2 else 0) +
   (if i∈s2r then gate2LocalCost q T H 8762 2 else 0) +
   (if i∈s3 then gate2LocalCost q T H 9991 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp [s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
  ·have nr:=notreg (by decide);simp [s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
  ·by_cases hr:i∈regular f<;>simp [s0,s1,s2e,s2r,s3,hki,hr,gate2Depth]
  ·have nr:=notreg (by decide);simp [s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
 simp only [hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem gate2_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5622500)
  (Az:Finset I) (many:A6430≤ Az.card) (forced:three f ⊆ Az)
  (gapLo:0≤ G_val f.WF f.k Az):
  gate2Weight f < ∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:ℕ):ℤ) =
    (if i∈regular f then (456:ℤ) else 0) +
    (if i∈three f then (2914:ℤ) else 0) +
    (if i∈Az then (17068:ℤ)+(if f.k i=0 then 6072 else 0)+(if f.k i=1 then 3036 else 0) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp [hA,nr,three,hki,gate2Depth]
   ·have nr:=notreg (by decide);simp [hA,nr,three,hki,gate2Depth]
   ·by_cases hr:i∈regular f<;>simp [hA,hr,three,hki,gate2Depth]
   ·have nr:=notreg (by decide);simp [hA,nr,three,hki,gate2Depth]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp [hA,hr,n3,gate2Miss]
 have hsum:((∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:ℕ):ℤ) =
   456*((regular f).card:ℤ)+2914*((three f).card:ℤ)+17068*(Az.card:ℤ) +
   6072*((Az.filter fun i=> f.k i=0).card:ℤ) +
   3036*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw [Nat.cast_sum]
  simp only [hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=> 3≤ f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=> 3≤ f.k i)=three f:=by
   ext i
   simp only [Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw [heq]
 have hapart:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3≤ f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3≤ f.k i then 1 else 0)=1:=by
   intro i _;have:=kcap i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only [Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:G_val f.WF f.k Az =
   (f.WF:ℤ) - 1048574+((Az.filter fun i=> f.k i=0).card:ℤ) -
    ((Az.filter fun i=> f.k i=1).card:ℤ) - 3*((Az.filter fun i=> f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val
  rw [ha3,show ((wY - 1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(gate2Weight f:ℤ) =
   17068*A6430 - 1+456*((regular f).card:ℤ) +
    1518*(241443 - ((f.WF - 5242874:ℕ):ℤ))+5950*((three f).card:ℤ):=by
  unfold gate2Weight A6430
  omega
 apply Int.ofNat_lt.mp
 rw [hsum,hW]
 rw [hG] at gapLo
 change (A6430:ℕ)≤ Az.card at many
 have hA:(1478581:ℤ)≤(Az.card:ℤ):=by exact_mod_cast many
 have hpartZ:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw [← ha3];exact_mod_cast hapart
 have hA6430:(A6430:ℤ)=1478581:=rfl
 rw [hA6430]
 have hwfZ:((f.WF - 5242874:ℕ):ℤ)=(f.WF:ℤ) - 5242874:=by omega
 rw [hwfZ]
 linarith only [gapLo,hA,hpartZ]
private theorem gate2_rooms_aux (wf nr n₃:ℕ) (hwfLo:5242874≤ wf) (hwfHi:wf≤5622500)
  (hnr:2097152 - 230200 - 205379≤ nr):
  let W:=17068*1478581+456*nr+1518*241443+5950*n₃ - 1518*(wf - 5242874) - 1
  1048575*24589≤ W∧1048575*24584≤ W - wf∧wf≤ W:=by
 dsimp only;omega
private theorem gate2_wmax_aux (wf nr n₃ Wq:ℕ) (hwfLo:5242874≤ wf) (hwfHi:wf≤5622500)
  (hn₃:n₃≤68460)
  (hwt:Wq+456*nr ≤
   (17068*1478581+456*nr+1518*241443+5950*n₃ - 1518*(wf - 5242874) - 1) +
    4592*(wf - 1048574)):
  Wq≤46437463905:=by
 omega
theorem gate2_either_cert_or_plane {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5622500)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (h3:count f.k 3≤ f.WF - 5242874)
  (pCap:count f.k 0+count f.k 1≤230200+2*count f.k 3)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤205379)
  (vCap:(three f).card≤68460)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A6430≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0≤ G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)≤71700):
  Gate2Certificate u₀ u₁ q S P Az ∨
   (100*(f.WF - 5242874)+540*count f.k 0+200*count f.k 1+11*count f.k 3≤48248000):=by
 let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2∧i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp [notreg (by decide)]
   ·simp [notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp [hr]
   ·simp [notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only [Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw [hreg] at hs
  exact hs
 by_cases hpass:Gate2Pass q (f.WF - 5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 ·left
  let H:=mixed q f.F
  let T:=537411651*q
  let W:=gate2Weight f
  have hWint:(W:ℤ) =
    17068*A6430 - 1+456*((regular f).card:ℤ) +
    1518*(241443 - ((f.WF - 5242874:ℕ):ℤ))+5950*(count f.k 3:ℤ):=by
   dsimp only [W,gate2Weight,A6430]
   rw [h3eq]
   omega
  have hWFint:((f.WF - 5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<gate2ExactMargin q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq false (f.WF - 5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw [ite_eq_right Bool.false_ne_true,zero_mul,← hWint,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<gate2ExactMargin q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq true (f.WF - 5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw [ite_eq_left rfl,← hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<gate2ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=
   gate2_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3≤205379:=by rw [← h3eq];exact evCap
  have hRegLo:2097152 - 230200 - 205379≤(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=gate2_rooms_aux f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*24589≤ T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*24584≤ T - H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    gate2LocalCost q T H (gate2Depth f i) (f.k i) =
     (Fintype.card (Seeds (gate2Depth f i) 4592 q T):ℤ) -
      Fintype.card (Seeds (gate2Depth f i - f.k i) 4591 q (T - H)):=by
   have hd:gate2Depth f i≤11570:=by unfold gate2Depth;split_ifs<;>omega
   have hr1:q*(4592+2*gate2Depth f i)≤ T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(4591+2*(gate2Depth f i - f.k i))≤ T - H+1:=by
    have:=Nat.sub_le (gate2Depth f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=seeds_exact (gate2Depth f i) 4592 q T hr1
   have b:=seeds_exact (gate2Depth f i - f.k i) 4591 q (T - H) hr2
   unfold gate2LocalCost
   zify [hT] at a b
   linarith only [a,b]
  have hlow:=(linearDimension_bounds wY W 4592 q T 24589 (by decide) hsr).1
  have hhigh:=(linearDimension_bounds wY (W - f.WF) 4591 q (T - H) 24584 (by decide) hcr).2
  have hse:=gate2_src_linear_eq W q T hsr hrt
  have hce:=gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):gate2Depth f r.val=8762:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp [gate2Depth,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 4592 228 24589 (T+4592*H))) =
     (regular f).card*(feeRows 8762 4592 228 24589*(T+4592*H+1)):=by
   exact fixed_tests_sum48 8762 4592 228 24589 (T+4592*H) (by decide)
    (by decide) _ (fun r:R=> gate2Depth f r.val) hRcard hRdepth
  have hsurp:
    (∑ i,Fintype.card (Seeds (gate2Depth f i) 4592 q T)) +
     (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 4592 228 24589 (T+4592*H))) +
     Fintype.card (TotalSlots wY (W - wdeg wY f.F) 4591 q (T - H) 24584) <
    Fintype.card (TotalSlots wY W 4592 q T 24589) +
     ∑ i,Fintype.card (Seeds (gate2Depth f i - f.k i) 4591 q (T - H)):=by
   rw [f.fw,hTestsSum]
   have hlin:(linearDimension wY (W - f.WF) 4591 q (T - H) 24584 2:ℤ) +
     2*((∑ i,gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8762 4592 228 24589:ℤ)*((T:ℤ)+4592*H+1)) <
     (linearDimension wY W 4592 q T 24589 1:ℤ):=by
    rw [gate2_local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W - f.WF) 4591 q (T - H) 24584 2:ℤ)+_ <
     (linearDimension 1048575 W 4592 q T 24589 1:ℤ)
    rw [hse,hce]
    unfold gate2ExactMargin at hpos
    dsimp only [T,H,W,exc2] at hpos ⊢
    linarith only [hpos]
   simp only [hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 8762 4592 228 24589*(T+4592*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8762 4592 228 24589:ℤ)*((T:ℤ)+4592*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=generic_regular_capture_cleared_6430
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4592) (q:=q) (T:=T) (H:=H) (J:=24589)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
   (Subtype.val:R→I) (fun _=> 228) (regular f) 228
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp [gate2Miss,hr]⟩
    ·exact (hi (by simp [gate2Miss,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) hsurp
  have hEcard:E.card≤2097152*(42*q):=by
   have hRle:Fintype.card R≤2097152:=by
    rw [hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤537604515*q:=by
   intro j a
   have:T+4592*H≤537604515*q:=by dsimp only [T,H];omega
   exact (zcap j a).trans this
  have hWmax:weightedSupportDegree Q wY≤46437463905:=by
   have h1:weightedSupportDegree Q wY+456*(regular f).card ≤
     W+4592*(f.WF - 1048574):=by simpa only [show wY - 1=1048574 by decide] using wt
   exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw [eval_linePow];exact agree z hz i)
    (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(10811:ℤ)*((Az z).card - (A6430:ℤ))≤220405800:=by
   intro z hz
   have hsite (i:I):
     (21622:ℤ)+3074*B6402ResidualGap.charge (f.k i) +
      (if i∈three f then (5950:ℤ) else 0) ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder gate2Depth at o
    unfold B6402ResidualGap.charge
    rw [min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=notreg (by decide);simp [h,nr,three] at o ⊢;omega
    ·have nr:=notreg (by decide);simp [h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp [h,hr,three] at o ⊢<;>omega
    ·have nr:=notreg (by decide);simp [h,nr,three] at o ⊢;omega
   have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at hsumL
   simp only [nsmul_eq_mul] at hsumL
   have hcg:=charge_gap_identity f kcap (Az z)
   have hgg:=gapHi z hz
   rw [← hcg] at hgg
   have hfl:wY - 1≤ f.WF:=f.lower
   have hintW:(weightedSupportDegree Q wY:ℤ)+456*((regular f).card:ℤ) ≤
     (17068*A6430 - 1+456*((regular f).card:ℤ) +
      1518*(241443 - ((f.WF - 5242874:ℕ):ℤ))+5950*((three f).card:ℤ)) +
     4592*((f.WF:ℤ) - 1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw [hWint,← h3eq,show ((wY - 1:ℕ):ℤ)=1048574 by decide] at this
    linarith only [this]
   push_cast at hsumL ⊢
   change _≤(220405800:ℤ)
   dsimp only [A6430] at hintW ⊢
   omega
  exact ⟨Q,E,qn,qd,hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact gate2_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
