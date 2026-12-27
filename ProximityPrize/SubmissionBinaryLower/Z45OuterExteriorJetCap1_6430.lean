import ProximityPrize.SubmissionBinaryLower.GatePlane41

set_option linter.all false

section UnitGroupOfStrongFourthGates6430
set_option autoImplicit false
section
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private theorem fixed_tests_sum48 {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m≤ J+s) (hi:b≤ m) (n:ℕ) (g:R→ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (B6402RegularSystem.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  B6402RegularSystem.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace Peak42
private theorem g2_src_prefix0:affineMoments 1048575 1380 45567 1381 = ![954271,877929320,0,920574297754340,953024541750180485,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_full:affineMoments 1048575 1380 45567 45567 = ![61953044,1432732638382,0,1502327583778531790,45650827537652904191315,0,0,0]:=by
 apply extendPairReceipt 1048575 1380 45567 1381 22093 0 1380 0 1381 0 0 (by decide) _ _ g2_src_prefix0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_moments:
  moments 1048575 1380 45567 = (61953044,1432732638382,1502327583778531790,45650827537652904191315):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_prefix0:affineMoments 1048575 1379 45562 1380 = ![952890,876023540,0,918575945443730,950266815561538685,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_full:affineMoments 1048575 1379 45562 45562 = ![61901959,1431381158550,0,1500910455879403149,45602744567207557161705,0,0,0]:=by
 apply extendPairReceipt 1048575 1379 45562 1380 22091 0 1379 0 1380 0 0 (by decide) _ _ g2_cof_prefix0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_moments:
  moments 1048575 1379 45562 = (61901959,1431381158550,1500910455879403149,45602744567207557161705):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
private theorem g2_loc_4192_1550:
  rankKerD 15627 1380=322691192398∧localMoment 15627 1380=3512307138716067:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_4192_1549:
  rankKerD 15627 1379=322467587392∧localMoment 15627 1379=3509762571903043:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3596_1550:
  rankKerD 15625 1380=322606808645∧localMoment 15625 1380=3510958819711015:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3595_1549:
  rankKerD 15624 1379=322341105520∧localMoment 15624 1379=3507741687761745:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3060_1550:
  rankKerD 16143 1380=344831191756∧localMoment 16143 1380=3871832330303603:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3058_1549:
  rankKerD 16141 1379=344504733699∧localMoment 16141 1379=3867589537032655:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3000_1550:
  rankKerD 15623 1380=322522435936∧localMoment 15623 1380=3509610845830963:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_2998_1549:
  rankKerD 15621 1379=322214648479∧localMoment 15621 1379=3505721579539535:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3850_1550:
  rankKerD 22110 1380=654260460775∧localMoment 22110 1380=9947613119601095:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3847_1549:
  rankKerD 22107 1379=653621005192∧localMoment 22107 1379=9936361289394883:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def gate2Weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 31246*A6430+1040*(regular f).card+2*237120+12978*(three f).card -
  2*(f.WF-5242874)-1
noncomputable def gate2Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 15627
 else if f.k i=1 then 15625
 else if f.k i=2 then (if i∈regular f then 16143 else 15623)
 else 22110
noncomputable def gate2Miss {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 520 else 0
def gate2LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 1380:ℤ)*(T+1)-q*localMoment m 1380 -
  ((rankKerD (m-k) 1379:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 1379)
def gate2GroupedCost (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*gate2LocalCost q T H 15627 0 +
 (n₁:ℤ)*gate2LocalCost q T H 15625 1 +
 (nₑ:ℤ)*gate2LocalCost q T H 15623 2 +
 (nᵣ:ℤ)*gate2LocalCost q T H 16143 2 +
 (n₃:ℤ)*gate2LocalCost q T H 22110 3
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=1249968294*q
 ((W+1)*(((T:ℤ)+1)*61953044-q*1432732638382) -
  (((T:ℤ)+1)*1502327583778531790-q*45650827537652904191315)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*61901959-q*1431381158550) -
  (((T:ℤ)-H+1)*1500910455879403149-q*45602744567207557161705)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 16143 1380 520 45566:ℤ)*((T:ℤ)+1380*H+1))
def gate2EncodedMargin (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -32131181380037629869458+77246348209490869*t+210448798576891522*n₀+105207515648889804*n₁-446007133220878*n₃+698485066240*nₑ
  else
   -32131171912807569735962+77246340409844035*t+210448860845724190*n₀+105207588542199720*n₁-440020479279526*n₃+782000767600*nₑ
 else
  if upper=false then
   -64262362734375223941354+154492696357181949*t+420897596985418142*n₀+210415031213610944*n₁-892014266086634*n₃+1396970132480*nₑ
  else
   -64262343799915103674362+154492680757888281*t+420897721523083478*n₀+210415177000230776*n₁-880040958203930*n₃+1564001535200*nₑ
theorem gate2_exact_endpoint (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  gate2ExactMargin q (31246*A6430-1+1040*(nᵣ:ℤ)+2*(237120-t)+12978*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  gate2EncodedMargin q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[gate2ExactMargin,gate2EncodedMargin,gate2GroupedCost,gate2LocalCost,feeRows,A6430,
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
   ((42*(q:ℤ))-H)*gate2ExactMargin q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
   (H:ℤ)*gate2ExactMargin q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ:=by
  unfold gate2ExactMargin gate2GroupedCost gate2LocalCost
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ≤0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0≤(H:ℤ):=Int.natCast_nonneg H
 have h2:0≤42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)∨0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def Gate2Pass (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ∧
 0<gate2EncodedMargin q true t n₀ n₁ n₃ nₑ
theorem gate2_failure_bounds (q:ℕ) (hq:q=1∨q=2)
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃≤ t) (hv:n₃≤89600) (hfail: ¬Gate2Pass q t n₀ n₁ n₃ nₑ):
  1000*t+1334*(n₀+n₁)≤416475000:=by
 have result:1000*t+1334*(n₀+n₁)≤416475000:=by
  unfold Gate2Pass at hfail
  push Not at hfail
  by_cases h0:0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
  ·have h1:=hfail h0
   rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
  ·have h1:gate2EncodedMargin q false t n₀ n₁ n₃ nₑ≤0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
 exact result
def Gate2Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤51091 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤1250026254*q) ∧
  weightedSupportDegree Q wY≤53709891107 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(15626:ℤ)*((Az z).card-(A6430:ℤ))≤120712800)
private theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*45566≤ W) (r:q*45566≤ T+1):
  (linearDimension 1048575 W 1380 q T 45566 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*61953044-q*1432732638382) -
    (((T:ℤ)+1)*1502327583778531790-q*45650827537652904191315):=by
 have ss:=dimension_eq_moments 1048575 W 1380 q T 45566 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[g2_src_moments] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤ W) (hT:H≤ T)
  (h:1048575*45561≤ W-WF) (r:q*45561≤ T-H+1):
  (linearDimension 1048575 (W-WF) 1379 q (T-H) 45561 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*61901959-q*1431381158550) -
    (((T:ℤ)-H+1)*1500910455879403149-q*45602744567207557161705):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 1379 q (T-H) 45561 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[g2_cof_moments] at cs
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
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤ Fintype.card R'*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q w+2*extra*R₀.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤ lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈Az then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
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
   (if i∈s0 then gate2LocalCost q T H 15627 0 else 0) +
   (if i∈s1 then gate2LocalCost q T H 15625 1 else 0) +
   (if i∈s2e then gate2LocalCost q T H 15623 2 else 0) +
   (if i∈s2r then gate2LocalCost q T H 16143 2 else 0) +
   (if i∈s3 then gate2LocalCost q T H 22110 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,gate2Depth]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem gate2_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5681000)
  (Az:Finset I) (many:A6430≤ Az.card) (forced:three f ⊆ Az)
  (gapLo:0≤ G_val f.WF f.k Az):
  gate2Weight f < ∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:ℕ):ℤ) =
    (if i∈regular f then (1040:ℤ) else 0) +
    (if i∈three f then (12974:ℤ) else 0) +
    (if i∈Az then (31246:ℤ)+(if f.k i=0 then 8 else 0)+(if f.k i=1 then 4 else 0) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,gate2Depth]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,gate2Miss]
 have hsum:((∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:ℕ):ℤ) =
   1040*((regular f).card:ℤ)+12974*((three f).card:ℤ)+31246*(Az.card:ℤ) +
   8*((Az.filter fun i=> f.k i=0).card:ℤ) +
   4*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=> 3≤ f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=> 3≤ f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[heq]
 have hapart:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3≤ f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3≤ f.k i then 1 else 0)=1:=by
   intro i _;have:=kcap i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=> f.k i=0).card:ℤ) -
    ((Az.filter fun i=> f.k i=1).card:ℤ)-3*((Az.filter fun i=> f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val
  rw[ha3,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(gate2Weight f:ℤ) =
   31246*A6430-1+1040*((regular f).card:ℤ) +
    2*(237120-((f.WF-5242874:ℕ):ℤ))+12978*((three f).card:ℤ):=by
  unfold gate2Weight A6430
  omega
 apply Int.ofNat_lt.mp
 rw[hsum,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)≤ Az.card at many
 have hA:(1477140:ℤ)≤(Az.card:ℤ):=by exact_mod_cast many
 have hpartZ:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[← ha3];exact_mod_cast hapart
 have hA6430:(A6430:ℤ)=1477140:=rfl
 rw[hA6430]
 have hwfZ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[hwfZ]
 linarith only[gapLo,hA,hpartZ]
private theorem gate2_rooms_aux (wf nr n₃:ℕ) (hwfLo:5242874≤ wf) (hwfHi:wf≤5681000)
  (hnr:2097152-265000-268799≤ nr):
  let W:=31246*1477140+1040*nr+2*237120+12978*n₃-2*(wf-5242874)-1
  1048575*45566≤ W∧1048575*45561≤ W-wf∧wf≤ W:=by
 dsimp only;omega
private theorem gate2_wmax_aux (wf nr n₃ Wq:ℕ) (hwfLo:5242874≤ wf) (hwfHi:wf≤5681000)
  (hn₃:n₃≤89600)
  (hwt:Wq+1040*nr ≤
   (31246*1477140+1040*nr+2*237120+12978*n₃-2*(wf-5242874)-1) +
    1380*(wf-1048574)):
  Wq≤53709891107:=by
 omega
theorem gate2_either_cert_or_plane {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5681000)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (h3:count f.k 3≤ f.WF-5242874)
  (pCap:count f.k 0+count f.k 1≤265000)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤268799)
  (vCap:(three f).card≤89600)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A6430≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0≤ G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)≤87600):
  Gate2Certificate u₀ u₁ q S P Az ∨
   (1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)≤416475000):=by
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
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs
  exact hs
 by_cases hpass:Gate2Pass q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 ·left
  let H:=mixed q f.F
  let T:=1249968294*q
  let W:=gate2Weight f
  have hWint:(W:ℤ) =
    31246*A6430-1+1040*((regular f).card:ℤ) +
    2*(237120-((f.WF-5242874:ℕ):ℤ))+12978*(count f.k 3:ℤ):=by
   dsimp only[W,gate2Weight,A6430]
   rw[h3eq]
   omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<gate2ExactMargin q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_right Bool.false_ne_true,zero_mul,← hWint,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<gate2ExactMargin q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_left rfl,← hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<gate2ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=
   gate2_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3≤268799:=by rw[← h3eq];exact evCap
  have hRegLo:2097152-265000-268799≤(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=gate2_rooms_aux f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*45566≤ T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*45561≤ T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    gate2LocalCost q T H (gate2Depth f i) (f.k i) =
     (Fintype.card (Seeds (gate2Depth f i) 1380 q T):ℤ) -
      Fintype.card (Seeds (gate2Depth f i-f.k i) 1379 q (T-H)):=by
   have hd:gate2Depth f i≤22110:=by unfold gate2Depth;split_ifs<;>omega
   have hr1:q*(1380+2*gate2Depth f i)≤ T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(1379+2*(gate2Depth f i-f.k i))≤ T-H+1:=by
    have:=Nat.sub_le (gate2Depth f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=seeds_exact (gate2Depth f i) 1380 q T hr1
   have b:=seeds_exact (gate2Depth f i-f.k i) 1379 q (T-H) hr2
   unfold gate2LocalCost
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(linearDimension_bounds wY W 1380 q T 45566 (by decide) hsr).1
  have hhigh:=(linearDimension_bounds wY (W-f.WF) 1379 q (T-H) 45561 (by decide) hcr).2
  have hse:=gate2_src_linear_eq W q T hsr hrt
  have hce:=gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):gate2Depth f r.val=16143:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[gate2Depth,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 1380 520 45566 (T+1380*H))) =
     (regular f).card*(feeRows 16143 1380 520 45566*(T+1380*H+1)):=by
   exact fixed_tests_sum48 16143 1380 520 45566 (T+1380*H) (by decide)
    (by decide) _ (fun r:R=> gate2Depth f r.val) hRcard hRdepth
  have hsurp:
    (∑ i,Fintype.card (Seeds (gate2Depth f i) 1380 q T)) +
     (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 1380 520 45566 (T+1380*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1379 q (T-H) 45561) <
    Fintype.card (TotalSlots wY W 1380 q T 45566) +
     ∑ i,Fintype.card (Seeds (gate2Depth f i-f.k i) 1379 q (T-H)):=by
   rw[f.fw,hTestsSum]
   have hlin:(linearDimension wY (W-f.WF) 1379 q (T-H) 45561 2:ℤ) +
     2*((∑ i,gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 16143 1380 520 45566:ℤ)*((T:ℤ)+1380*H+1)) <
     (linearDimension wY W 1380 q T 45566 1:ℤ):=by
    rw[gate2_local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 1379 q (T-H) 45561 2:ℤ)+_ <
     (linearDimension 1048575 W 1380 q T 45566 1:ℤ)
    rw[hse,hce]
    unfold gate2ExactMargin at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 16143 1380 520 45566*(T+1380*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 16143 1380 520 45566:ℤ)*((T:ℤ)+1380*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=generic_regular_capture_cleared_6430
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1380) (q:=q) (T:=T) (H:=H) (J:=45566)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
   (Subtype.val:R→I) (fun _=> 520) (regular f) 520
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[gate2Miss,hr]⟩
    ·exact (hi (by simp[gate2Miss,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) hsurp
  have hEcard:E.card≤2097152*(42*q):=by
   have hRle:Fintype.card R≤2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤1250026254*q:=by
   intro j a
   have:T+1380*H≤1250026254*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:weightedSupportDegree Q wY≤53709891107:=by
   have h1:weightedSupportDegree Q wY+1040*(regular f).card ≤
     W+1380*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i)
    (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(15626:ℤ)*((Az z).card-(A6430:ℤ))≤120712800:=by
   intro z hz
   have hsite (i:I):
     (31252:ℤ)+1378*B6402ResidualGap.charge (f.k i) +
      (if i∈three f then (12978:ℤ) else 0) ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder gate2Depth at o
    unfold B6402ResidualGap.charge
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
   have hcg:=charge_gap_identity f kcap (Az z)
   have hgg:=gapHi z hz
   rw[← hcg] at hgg
   have hfl:wY-1≤ f.WF:=f.lower
   have hintW:(weightedSupportDegree Q wY:ℤ)+1040*((regular f).card:ℤ) ≤
     (31246*A6430-1+1040*((regular f).card:ℤ) +
      2*(237120-((f.WF-5242874:ℕ):ℤ))+12978*((three f).card:ℤ)) +
     1380*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,← h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at hsumL ⊢
   change _≤(120712800:ℤ)
   dsimp only[A6430] at hintW ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact gate2_failure_bounds q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
end Peak42
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end
section
end
end UnitGroupOfStrongFourthGates6430

section UnitZ45Outer72G1
namespace ProximityPrize.SubmissionBinaryLower.B6445Outer72G1
section
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option maxHeartbeats 1500000
def sourceMoments6430:Fin 8→ℕ:= ![15839390,83976487483,969572399,88055631126833412,578678487386810613355,9867029812283968273,9409943131995,871888586401]
private theorem srcPrefix1759:
  affineMoments 1048575 1798 8806 1799 = ![1619100,1940761200,0,2035032704909400,2744750360746553250,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 1798 8806 8807 = ![14222988,68772879072,0,72113509374796584,428425133426090337714,0,0,0]:=by
 apply extendPairReceipt 1048575 1798 8806 1799 3504 0 1798 0 1799 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source6430_receipt:
  affineMoments 1048575 1798 8806 10605=sourceMoments6430:=by
 apply extendPairReceipt 1048575 1798 8806 8807 899 1 1797 2 1797 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def cofactorMoments6430:Fin 8→ℕ:= ![15823393,83852116905,967955997,87925219270296063,577551953780456385587,9846012819202116067,9389899743599,869951058005]
private theorem cofPrefix1758:
  affineMoments 1048575 1797 8802 1798 = ![1617301,1937526598,0,2031640983734551,2738652046074174748,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 1797 8802 8802 = ![14206991,68656590504,0,71991572110278583,427457978658780410560,0,0,0]:=by
 apply extendPairReceipt 1048575 1797 8802 1798 3502 0 1797 0 1798 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 1797 8802 8803 = ![14208788,68672407698,0,72008157622863427,427603964340552207448,0,0,0]:=by
 rw[show (8803:ℕ)=8802+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 1797 8802 10599 = ![15823392,83852106306,967954200,87925208156451435,577551835984817173415,9845992847623319551,9389880697196,869947828796]:=by
 apply extendPairReceipt 1048575 1797 8802 8803 898 1 1797 2 1795 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor6430_receipt:
  affineMoments 1048575 1797 8802 10600=cofactorMoments6430:=by
 rw[show (10600:ℕ)=10599+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
theorem exterior_corners6430 (t n₀ n₁ v E z r B F:ℤ) (hf:0≤F) (hle:F≤n₁)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤417126) (hzt:z≤t) (supply:z≤r+n₀+v+E+F+B)
  (band:20971520+810*v≤103*n₀+175*n₁+95*(8*t+12*n₀+7*n₁-2097176))
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -1971813337418904548493+6962209004589523*t+15995918764619718*n₀+7996424423562120*n₁-7797530728638944*v+517020837669752*E-711201678007991*z+710100335080450*r+48407766342474*F ∧
  0 < -1971985307009068780661+6962208419123982*t+15996008554985842*n₀+7996514886618362*n₁-7797136285284692*v+516797058907332*E-711237492379880*z+709346954142116*r+48302183070768*F ∧
  0 < -1972112515614506924952+6962172604752093*t+15996099581048070*n₀+7996605912680590*n₁-7797136285284692*v+516858181532560*E-711165803829228*z+709239421382664*r+48290341309716*F ∧
  0 < -3943626670356996669246+13924417993355653*t+31991837492884998*n₀+15992848828950616*n₁-15595061439555878*v+1034041674164504*E-1422403354399580*z+1420200668546296*r+96815532574860*F ∧
  0 < -3943970609537325133582+13924416822424571*t+31992017073617246*n₀+15993029755063100*n₁-15594272552847374*v+1033594116639664*E-1422474983143358*z+1418693906669628*r+96604366031448*F ∧
  0 < -3944225026748201422164+13924345193680793*t+31992199125741702*n₀+15993211807187556*n₁-15594272552847374*v+1033716361890120*E-1422331606042054*z+1418478841150724*r+96580682509344*F :=by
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
abbrev plan6430:Plan:=⟨3739,1798,761,8806,0,440000000,0,99,250,0⟩
def jetcap1Witness (q:ℕ):CapWitness:=
 ⟨true,1253,4613314970,240,118,428447,12869304595,(if q=1 then 17480522413 else 28527474101),0,0⟩
theorem jetcap1_allowance_receipt (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 2978 15998 17300000000 328165175 q (440075516*q)
   (5929000000000000000*q) (jetcap1Witness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem loc_2977_1797:
  rankKerD 2977 1797=12093542400∧localMoment 2977 1797=32055339043326:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2978_1797:
  rankKerD 2978 1797=12102632807∧localMoment 2978 1797=32087212152899:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2978_1798:
  rankKerD 2978 1798=12107765328∧localMoment 2978 1798=32105791550055:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3076_1797:
  rankKerD 3076 1797=13010932038∧localMoment 3076 1797=35315773374183:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3077_1798:
  rankKerD 3077 1798=13025932413∧localMoment 3077 1798=35370195689172:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3226_1797:
  rankKerD 3226 1797=14468052963∧localMoment 3226 1797=40671132552883:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3228_1798:
  rankKerD 3228 1798=14494262453∧localMoment 3228 1798=40769405812555:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3736_1797:
  rankKerD 3736 1797=20027302608∧localMoment 3736 1797=62928271402463:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3737_1797:
  rankKerD 3737 1797=20039121620∧localMoment 3737 1797=62978464366006:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3739_1798:
  rankKerD 3739 1798=20071647070∧localMoment 3739 1798=63114752557010:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(5132521,12102632807,-18579397156),
  (14222928,12093542400,-50452506729),
  (15000375,13010932038,-54422314989),
  (32525450,20039121620,-136288191004),
  (26209490,14468052963,-98273259672),
  (44344462,20027302608,-186481154547)] c
def regularUnits6430:Fin 6→ℤ:= ![0,0,0,2958007,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,751212,0,512000,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,2075927238,0,5827848750,0]
def exteriorUnits6430:ℕ:=13574001
theorem exteriorUnits_eq6430:
  (∑ i:Fin 899,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
 have total (a:ℕ):(∑ i:Fin 899,(a+2*i.val+1))=899*(a+1)+2*(899*898/2):=by
  have eq (i:Fin 899):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 899,if h:i<899 then (⟨i,h⟩:Fin 899).val else 0) =
    ∑ i∈Finset.range 899,i:=by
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
  (∑ i∈Finset.range 250,(((((1798:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=512000:=by
 have h:=sum_range_quad6430 250 1799 2 0
 have eq:(∑ i∈Finset.range 250,(((((1798:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 250,((1799:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 250,((1799:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_257:
  (∑ i∈Finset.range 250,
   (((((1798:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8806+1798:ℕ):ℤ)+5*i+1)))) =
   5827848750:=by
 have h:=sum_range_quad6430 250 19078395 32004 12
 have eq:(∑ i∈Finset.range 250,
   (((((1798:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8806+1798:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 250,((19078395:ℤ)+(32004:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 250,((19078395:ℤ)+(32004:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_col_finite63:
  (∑ i∈Finset.range 99,(((((1798:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=751212:=by
 have h:=sum_range_quad6430 99 7196 8 0
 have eq:(∑ i∈Finset.range 99,(((((1798:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ)))) =
   ∑ i∈Finset.range 99,((7196:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 99,((7196:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_finite63:
  (∑ i∈Finset.range 99,
   (((((1798:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((8806+1798:ℕ):ℤ)+5*i+1)))) =
   2075927238:=by
 have h:=sum_range_quad6430 99 19078395 37401 18
 have eq:(∑ i∈Finset.range 99,
   (((((1798:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((8806+1798:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 99,((19078395:ℤ)+(37401:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 99,((19078395:ℤ)+(37401:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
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
    loc_2977_1797.1,loc_2977_1797.2,
    loc_2978_1797.1,loc_2978_1797.2,
    loc_2978_1798.1,loc_2978_1798.2,
    loc_3076_1797.1,loc_3076_1797.2,
    loc_3077_1798.1,loc_3077_1798.2,
    loc_3226_1797.1,loc_3226_1797.2,
    loc_3228_1798.1,loc_3228_1798.2,
    loc_3736_1797.1,loc_3736_1797.2,
    loc_3737_1797.1,loc_3737_1797.2,
    loc_3739_1798.1,loc_3739_1798.2] <;>
   ring
 have hr:regularDebt plan6430 q H c =
   regularUnits6430 c*(q*plan6430.seed+(plan6430.s:ℤ)*H+1):=by
  fin_cases c
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430,Plan.base,classPrimary,classMiss]
  ·simp[regularDebt,regularUnits6430]
  ·change (Fintype.card (B6402RegularSystem.Tests 3739 1798 761 8806
    (q*440000000+1798*H)):ℤ)=2958007*((q:ℤ)*440000000+1798*H+1)
   rw[B6402RegularSystem.card_tests 3739 1798 761 8806 _ (by decide) (by decide)]
   push_cast;ring
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430]
 have ht:tailDebtZ50 plan6430 q H c =
   tailColumns6430 c*(q*plan6430.seed+1)+tailSpectral6430 c*H:=by
  fin_cases c
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·change tailBillZ50 1798 (8806+1798) (q*440000000) H 99 4 =
    751212*((q:ℤ)*440000000+1)+2075927238*H
   rw[tailBill_linear6430,tail_col_finite63,tail_spec_finite63]
   push_cast;ring
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·change tailBillZ50 1798 (8806+1798) (q*440000000) H 250 1 =
    512000*((q:ℤ)*440000000+1)+5827848750*H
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
 1798*(exteriorSlope6412 sourceMoments6430 T q h -
     exteriorSlope6412 cofactorMoments6430 (T-H) q h) -
 2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)
def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 rawMargin6430 q H h a+exteriorDelta6430 q H h*r
def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
 let W:=planWidth6430 a.counts+1798*r
 1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
 1048575*((plan6430.J:ℤ)+plan6430.s-5)+a.tau*(plan6430.s-1)≤ W-a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5660000)
  (ht:0≤ a.wf-5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf-5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)≤518825)
  (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<329792001+1053*a.n3)
  (band:20971520+810*a.n3≤103*a.n0+175*a.n1+95*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))
  (hEv:a.e2+3*a.n3≤268800):
  ExteriorLowerPass6430 a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];omega
 have hWexp:planWidth6430 a.counts =
   11989711183-1522*(a.n0+a.n1)-1022*a.e2+198*a.e1:=by
  unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((8806:ℤ)+1798)+a.tau*1798≤_
  omega
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((8806:ℤ)+1798-5)+a.tau*(1798-1)≤_
  omega
 ·have all:=exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
   (by omega) hzt (by omega) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
     -1971813337418904548493+6962209004589523*t+15995918764619718*a.n0+7996424423562120*a.n1-7797530728638944*a.n3+517020837669752*a.e2-711201678007991*a.tau+710100335080450*r+48407766342474*a.e1 :=by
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
     -1971985307009068780661+6962208419123982*t+15996008554985842*a.n0+7996514886618362*a.n1-7797136285284692*a.n3+516797058907332*a.e2-711237492379880*a.tau+709346954142116*r+48302183070768*a.e1 :=by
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
     -1972112515614506924952+6962172604752093*t+15996099581048070*a.n0+7996605912680590*a.n1-7797136285284692*a.n3+516858181532560*a.e2-711165803829228*a.tau+709239421382664*r+48290341309716*a.e1 :=by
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
     -3943626670356996669246+13924417993355653*t+31991837492884998*a.n0+15992848828950616*a.n1-15595061439555878*a.n3+1034041674164504*a.e2-1422403354399580*a.tau+1420200668546296*r+96815532574860*a.e1 :=by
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
     -3943970609537325133582+13924416822424571*t+31992017073617246*a.n0+15993029755063100*a.n1-15594272552847374*a.n3+1033594116639664*a.e2-1422474983143358*a.tau+1418693906669628*r+96604366031448*a.e1 :=by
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
     -3944225026748201422164+13924345193680793*t+31992199125741702*a.n0+15993211807187556*a.n1-15594272552847374*a.n3+1033716361890120*a.e2-1422331606042054*a.tau+1418478841150724*r+96580682509344*a.e1 :=by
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
 let W:=spatialCap6430 f+1798*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary plan6430 f i) S q T)) +
  (∑ i:R,Fintype.card (B6402RegularSystem.Tests (primaryTest plan6430 f i.val) S (missed plan6430 f i.val) J (T+S*H))) +
  Fintype.card (ExceptionalRows49 E S (J+S) T H (fun e=> missed plan6430 f e.val)) +
  Fintype.card (ExteriorTests2 899 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary plan6430 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 E S (J+S) T H (fun e=> missed plan6430 f e.val) (fun e=> tailDegree f e.val))
def NativeExteriorFactor6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (spatialCap6430 f+2*899*rho.natDegree) plan6430.s q (q*plan6430.seed),
  (changedOrdinate (shearRatio d) (source q (q*plan6430.seed) u)).natDegree≤ plan6430.J →
  exteriorTests2 f.F rho 899 plan6430.J (q*plan6430.seed+plan6430.s*mixed q f.F) u=0 →
  spatialEmbed6411 (rho^(2*899))∣resultant f.F (source q (q*plan6430.seed) u) 1 plan6430.s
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
 let W:=spatialCap6430 f+1798*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=planWidth6430 a.counts+1798*(r:ℤ):=by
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
  change rectangleDimension 1048575 W 1798 q (q*440000000) 8806 tau h 1 =
   momentFormula sourceMoments6430 W ((q:ℤ)*440000000) q h tau 1
  have ht:((q*440000000:ℕ):ℤ)=(q:ℤ)*440000000:=by push_cast;rfl
  rw[← ht]
  exact (rectangle_moment_formula 1048575 W 1798 q (q*440000000) 8806 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m W (q*440000000:ℕ) q h tau 1) source6430_receipt)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula cofactorMoments6430 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 1797 q (q*440000000-H) 8802 tau h 2 =
   momentFormula cofactorMoments6430 ((W:ℤ)-f.WF) ((q:ℤ)*440000000-H) q h tau 2
  have ht:((q*440000000-H:ℕ):ℤ)=(q:ℤ)*440000000-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[← Nat.cast_sub wle,← ht]
  exact (rectangle_moment_formula 1048575 (W-f.WF) 1797 q (q*440000000-H) 8802 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m (W-f.WF:ℕ) (q*440000000-H:ℕ) q h tau 2) cofactor6430_receipt)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i≤5500:=by
  intro i;have hi0:=cap i;unfold B6407ZeroMiddleHybrid.primary missed;dsimp only[p,plan6430,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=native_debt_leZ50 p f cap H hT (by decide)
  (fun i=> by have:=hprim i;dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=> by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
 have de:classDebtZ50 p q H (classCount f)≤ debtFormula6430 q H a.counts:=
  le_of_eq ((debt_formula_eq6430 q H (classCount f)).trans
   (congrArg (debtFormula6430 q H) (counts_native6430 native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (ExteriorTests2 899 p.J p.s (T+p.s*H) r)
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
 rw[gradedCount_card wY (spatialCap6430 f+1798*rho.natDegree-f.WF) (plan6430.s-1) q
   (q*plan6430.seed-mixed q f.F) (plan6430.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  gradedCount_card wY (spatialCap6430 f+1798*rho.natDegree) plan6430.s q
   (q*plan6430.seed) plan6430.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,plan6430] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def JetCap1Certificate6430 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤15998 ∧
  E.card≤2097152*(42*q)+10000000000000000*q ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤440075516*q) ∧
  weightedSupportDegree Q wY≤17300000000 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2978:ℤ)*((Az z).card-(A6430:ℤ))≤328165175)
private theorem native_load6430 {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (agreement:A6430≤ Az.card):
  spatialCap6430 f < ∑ i,if i∈Az then 2*primary plan6430 f i else 2*missed plan6430 f i:=by
 exact load_gen49 f.k (missed plan6430 f) Az plan6430.base (plan6430.b+plan6430.boost) A6430
  (B6407BetaMarked.all_three_fits d) (by decide) agreement
private theorem final_price49 (w reg ex3 ex2 ex1 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1522*reg ≤
    2*(2978*(A6430:ℤ)+761*reg+99*ex1+250*ex2 +
     761*ex3)-1+1798*(wf-1048574))
  (hord:(2*2978)*c+2*761*ex3+1798*ordSum≤ lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap≤79200) (he:ex2≤268800) (hu:ex1≤259412):
  w-lineSum+2*2978*(c-(A6430:ℤ))≤328165175:=by
 linarith only[hwt,hord,charge,hg,he,hu]
private theorem missed_trim49 (a r u e:ℕ)
  (z:a=plan6430.b*r+plan6430.u*u+plan6430.v*e):a=761*r+99*u+250*e:=by
 dsimp only[plan6430] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem jetcap1_wmax_aux (w reg ex3 ex2 ex1 wf:ℕ) (hwf:wf≤5660000)
  (hev:ex2+3*ex3≤268800) (hv:ex3≤89600) (hu:ex1≤259412)
  (h:w+2*761*reg ≤
   2*(2978*1477140+(761*reg+99*ex1+250*ex2)+(761+0)*ex3)-1 +
   1798*(wf-1048574)):w≤17300000000:=by
 have h1:wf-1048574≤4611426:=by omega
 have hx:1≤2*(2978*1477140+(761*reg+99*ex1+250*ex2)+(761+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have hw:=h.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ h1))
 have h6:=Nat.add_le_add_right hw 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel hx] at h6
 norm_num at h6
 linarith only[h6,hev,hv,hu,Nat.zero_le ex3]
private theorem jetcap1_wtZ_aux (w reg ex3 ex2 ex1 wf:ℕ) (hwf:1048574≤ wf)
  (h:w+2*761*reg ≤
   2*(2978*1477140+(761*reg+99*ex1+250*ex2)+(761+0)*ex3)-1 +
   1798*(wf-1048574)):
  (w:ℤ)+1522*(reg:ℤ) ≤
   2*(2978*(1477140:ℤ)+761*(reg:ℤ)+99*(ex1:ℤ)+250*(ex2:ℤ)+761*(ex3:ℤ))-1 +
   1798*((wf:ℤ)-1048574):=by
 have hx:1≤2*(2978*1477140+(761*reg+99*ex1+250*ex2)+(761+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only[h]
/-- Use depth 99 on the finite first-order sites. The exterior supply
    involves the count of exactly these sites, so we retain that count in
    every corner. In the final degree bound we charge their full cost. -/
theorem exterior_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5660000)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤518825)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤268800)
  (vCap:(three f).card≤89600)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<79201)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:20971520+810*(d.D.n3:ℤ)≤103*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+95*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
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
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)≤518825:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3≤268800:=by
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
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)≤518825:=by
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
  model_exterior_capture_gen plan6430 rfl (by decide) (by decide) (spatialCap6430 f) 899
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*899=1798 by decide];exact hsurp)
 have qd':Q.natDegree≤15998:=qd.trans (by decide:plan6430.J+4*plan6430.s≤15998)
 let E:=Eold ∪ bad
 have hLoss:E.card≤2097152*(42*q)+10000000000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤440075516*q:=by
  intro j a
  have h2:q*plan6430.seed+plan6430.s*mixed q f.F≤440075516*q:=by
   change q*440000000+1798*mixed q f.F≤440075516*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=B6407H16Total.exceptionalCount f:=by
  have same:nativeExceptionalTwoSites d.D=ex2 f:=(native_representative_marker_sites d).2
  rw[← same,nativeExceptionalTwoSites_fibre]
  exact (B6407H16Total.exceptional_eq_native d).symm
 have hU:(ex1 f).card≤259412:=by
  have cnt:(ex1 f).card≤count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  clear * - cnt plane
  omega
 have hms:(∑ i,missed plan6430 f i)=761*(regular f).card+99*(ex1 f).card+250*(ex2 f).card:=by
  exact missed_trim49 _ _ _ _ (missed_sum_r0 plan6430 rfl f kcap)
 have hbase3000:plan6430.base=2978:=by decide
 have hw1:wY-1=1048574:=by decide
 have hWmax:weightedSupportDegree Q wY≤17300000000:=by
  unfold spatialCap6430 at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[plan6430,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card≤268800:=by rw[hEx2Eq];exact evCap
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
   2*(2978:ℤ)*((Az t).card-(A6430:ℤ))≤328165175:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)≤79200:=by have:=gap t ht;omega
  have hcharge:=B6407BetaMarked.charge_identity b kcap
  have hord:=order_sum_zm plan6430 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold spatialCap6430 at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[plan6430,A6430] at wt
  have hfl:1048574≤ f.WF:=by omega
  have hwtZ:(weightedSupportDegree Q wY:ℤ)+1522*((regular f).card:ℤ) ≤
    2*(2978*(A6430:ℤ)+761*((regular f).card:ℤ)+99*((ex1 f).card:ℤ)+250*((ex2 f).card:ℤ) +
     761*((three f).card:ℤ))-1+1798*((f.WF:ℤ)-1048574):=
   jetcap1_wtZ_aux _ _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)≤268800:=by rw[hEx2Eq];omega
  change (2*(2978:ℤ))*((Az t).card:ℤ)+2*(761:ℤ)*((three f).card:ℤ) +
   (1798:ℤ)*_≤_ at hord
  exact final_price49 _ _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le (by exact_mod_cast hU)
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem native_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5660000)
  (height:mixed q f.F≤42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤518825)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤268800)
  (vCap:(three f).card≤89600)
  (geom:B6407SmallGateOrdinary.Geometry f)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<79201)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:20971520+810*(d.D.n3:ℤ)≤103*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+95*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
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
 have dr:rho.natDegree≤417126:=by omega
 have cm:rho.natDegree*mixed q f.F≤417126*(42*q):=Nat.mul_le_mul dr height
 have reserve:417126*(42*q)≤10000000000000000*q:=by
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
   (spatialCap6430 f+2*899*rho.natDegree) plan6430.s (q*plan6430.seed) plan6430.J 899
   rho mon simple (fun x hx=> (points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i≤3:=fun i=> d.orders ▸ low.orderCap i
 exact exterior_jetcap1_certificate_6430 hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
  native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) units jfac
end
end
end
end ProximityPrize.SubmissionBinaryLower.B6445Outer72G1
end UnitZ45Outer72G1

section UnitZ45Outer72G2
namespace ProximityPrize.SubmissionBinaryLower.B6445Outer72G2
section
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option maxHeartbeats 1500000
def sourceMoments6430:Fin 8→ℕ:= ![15839390,83976487483,969572399,88055631126833412,578678487386810613355,9867029812283968273,9409943131995,871888586401]
private theorem srcPrefix1759:
  affineMoments 1048575 1798 8806 1799 = ![1619100,1940761200,0,2035032704909400,2744750360746553250,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 1798 8806 8807 = ![14222988,68772879072,0,72113509374796584,428425133426090337714,0,0,0]:=by
 apply extendPairReceipt 1048575 1798 8806 1799 3504 0 1798 0 1799 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source6430_receipt:
  affineMoments 1048575 1798 8806 10605=sourceMoments6430:=by
 apply extendPairReceipt 1048575 1798 8806 8807 899 1 1797 2 1797 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def cofactorMoments6430:Fin 8→ℕ:= ![15823393,83852116905,967955997,87925219270296063,577551953780456385587,9846012819202116067,9389899743599,869951058005]
private theorem cofPrefix1758:
  affineMoments 1048575 1797 8802 1798 = ![1617301,1937526598,0,2031640983734551,2738652046074174748,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 1797 8802 8802 = ![14206991,68656590504,0,71991572110278583,427457978658780410560,0,0,0]:=by
 apply extendPairReceipt 1048575 1797 8802 1798 3502 0 1797 0 1798 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 1797 8802 8803 = ![14208788,68672407698,0,72008157622863427,427603964340552207448,0,0,0]:=by
 rw[show (8803:ℕ)=8802+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 1797 8802 10599 = ![15823392,83852106306,967954200,87925208156451435,577551835984817173415,9845992847623319551,9389880697196,869947828796]:=by
 apply extendPairReceipt 1048575 1797 8802 8803 898 1 1797 2 1795 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor6430_receipt:
  affineMoments 1048575 1797 8802 10600=cofactorMoments6430:=by
 rw[show (10600:ℕ)=10599+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
theorem exterior_corners6430 (t n₀ n₁ v E z r B F:ℤ) (hf:0≤F) (hle:F≤n₁)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤417126) (hzt:z≤t) (supply:z≤r+n₀+v+E+F+B)
  (band:8388608+160*v≤12*t+20*n₀+21*(n₁+(8*t+12*n₀+7*n₁-2097176)))
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -1968764144649468131469+6962209004589523*t+15742839862416416*n₀+7869887819054418*n₁-7632098026636458*v+534626356732850*E-711201678007991*z+710100335080450*r+55377356497914*F ∧
  0 < -1968959147251817562037+6962208419123982*t+15742934345822210*n₀+7869982964509130*n₁-7631679049690800*v+534409910027700*E-711237492379880*z+709346954142116*r+55272826705008*F ∧
  0 < -1969089071487409859672+6962172604752093*t+15743030036820610*n₀+7870078655507530*n₁-7631679049690800*v+534475697589100*E-711165803829228*z+709239421382664*r+55260984943956*F ∧
  0 < -3937528284825074506238+13924417993355653*t+31485679689053594*n₀+15739775620222812*n₁-15264196035926882*v+1069252712250700*E-1422403354399580*z+1420200668546296*r+110754712869900*F ∧
  0 < -3937918290029773367374+13924416822424571*t+31485868655865182*n₀+15739965911132236*n₁-15263358082035566*v+1068819818840400*E-1422474983143358*z+1418693906669628*r+110545653284088*F ∧
  0 < -3938178138500957962644+13924345193680793*t+31486060037861982*n₀+15740157293129036*n₁-15263358082035566*v+1068951393963200*E-1422331606042054*z+1418478841150724*r+110521969761984*F :=by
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
abbrev plan6430:Plan:=⟨3738,1798,800,8806,0,440000000,0,99,250,0⟩
def jetcap1Witness (q:ℕ):CapWitness:=
 ⟨true,1253,4613314970,240,118,428447,12869304595,(if q=1 then 17480522413 else 28527474101),0,0⟩
theorem jetcap1_allowance_receipt (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 2938 15998 17300000000 328165175 q (440075516*q)
   (5929000000000000000*q) (jetcap1Witness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem loc_2937_1797:
  rankKerD 2937 1797=11732874020∧localMoment 2937 1797=30797889811606:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2938_1797:
  rankKerD 2938 1797=11741820627∧localMoment 2938 1797=30828912344179:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2938_1798:
  rankKerD 2938 1798=11746788388∧localMoment 2938 1798=30846791677655:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3036_1797:
  rankKerD 3036 1797=12636027458∧localMoment 3036 1797=33972721871863:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3037_1798:
  rankKerD 3037 1798=12650711353∧localMoment 3037 1798=34025517434972:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3186_1797:
  rankKerD 3186 1797=14071578383∧localMoment 3186 1797=39193009710563:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3188_1798:
  rankKerD 3188 1798=14097315513∧localMoment 3188 1798=39288614920155:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3735_1797:
  rankKerD 3735 1797=20015487191∧localMoment 3735 1797=62878105300760:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3736_1797:
  rankKerD 3736 1797=20027302608∧localMoment 3736 1797=62928271402463:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3738_1798:
  rankKerD 3738 1798=20059815188∧localMoment 3738 1798=63064477893655:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(4967761,11741820627,-17879333476),
  (13914368,11732874020,-48901866049),
  (14683895,12636027458,-52795563109),
  (32512580,20027302608,-136206491192),
  (25737130,14071578383,-95605209592),
  (44327997,20015487191,-186372592895)] c
def regularUnits6430:Fin 6→ℤ:= ![0,0,0,3142400,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,751212,0,512000,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,2075927238,0,5827848750,0]
def exteriorUnits6430:ℕ:=13574001
theorem exteriorUnits_eq6430:
  (∑ i:Fin 899,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
 have total (a:ℕ):(∑ i:Fin 899,(a+2*i.val+1))=899*(a+1)+2*(899*898/2):=by
  have eq (i:Fin 899):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 899,if h:i<899 then (⟨i,h⟩:Fin 899).val else 0) =
    ∑ i∈Finset.range 899,i:=by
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
  (∑ i∈Finset.range 250,(((((1798:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=512000:=by
 have h:=sum_range_quad6430 250 1799 2 0
 have eq:(∑ i∈Finset.range 250,(((((1798:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 250,((1799:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 250,((1799:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_257:
  (∑ i∈Finset.range 250,
   (((((1798:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8806+1798:ℕ):ℤ)+5*i+1)))) =
   5827848750:=by
 have h:=sum_range_quad6430 250 19078395 32004 12
 have eq:(∑ i∈Finset.range 250,
   (((((1798:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8806+1798:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 250,((19078395:ℤ)+(32004:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 250,((19078395:ℤ)+(32004:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_col_finite63:
  (∑ i∈Finset.range 99,(((((1798:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=751212:=by
 have h:=sum_range_quad6430 99 7196 8 0
 have eq:(∑ i∈Finset.range 99,(((((1798:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ)))) =
   ∑ i∈Finset.range 99,((7196:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 99,((7196:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_finite63:
  (∑ i∈Finset.range 99,
   (((((1798:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((8806+1798:ℕ):ℤ)+5*i+1)))) =
   2075927238:=by
 have h:=sum_range_quad6430 99 19078395 37401 18
 have eq:(∑ i∈Finset.range 99,
   (((((1798:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((8806+1798:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 99,((19078395:ℤ)+(37401:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 99,((19078395:ℤ)+(37401:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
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
    loc_2937_1797.1,loc_2937_1797.2,
    loc_2938_1797.1,loc_2938_1797.2,
    loc_2938_1798.1,loc_2938_1798.2,
    loc_3036_1797.1,loc_3036_1797.2,
    loc_3037_1798.1,loc_3037_1798.2,
    loc_3186_1797.1,loc_3186_1797.2,
    loc_3188_1798.1,loc_3188_1798.2,
    loc_3735_1797.1,loc_3735_1797.2,
    loc_3736_1797.1,loc_3736_1797.2,
    loc_3738_1798.1,loc_3738_1798.2] <;>
   ring
 have hr:regularDebt plan6430 q H c =
   regularUnits6430 c*(q*plan6430.seed+(plan6430.s:ℤ)*H+1):=by
  fin_cases c
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430,Plan.base,classPrimary,classMiss]
  ·simp[regularDebt,regularUnits6430]
  ·change (Fintype.card (B6402RegularSystem.Tests 3738 1798 800 8806
    (q*440000000+1798*H)):ℤ)=3142400*((q:ℤ)*440000000+1798*H+1)
   rw[B6402RegularSystem.card_tests 3738 1798 800 8806 _ (by decide) (by decide)]
   push_cast;ring
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430]
 have ht:tailDebtZ50 plan6430 q H c =
   tailColumns6430 c*(q*plan6430.seed+1)+tailSpectral6430 c*H:=by
  fin_cases c
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·change tailBillZ50 1798 (8806+1798) (q*440000000) H 99 4 =
    751212*((q:ℤ)*440000000+1)+2075927238*H
   rw[tailBill_linear6430,tail_col_finite63,tail_spec_finite63]
   push_cast;ring
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·change tailBillZ50 1798 (8806+1798) (q*440000000) H 250 1 =
    512000*((q:ℤ)*440000000+1)+5827848750*H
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
 1798*(exteriorSlope6412 sourceMoments6430 T q h -
     exteriorSlope6412 cofactorMoments6430 (T-H) q h) -
 2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)
def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 rawMargin6430 q H h a+exteriorDelta6430 q H h*r
def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
 let W:=planWidth6430 a.counts+1798*r
 1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
 1048575*((plan6430.J:ℤ)+plan6430.s-5)+a.tau*(plan6430.s-1)≤ W-a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5660000)
  (ht:0≤ a.wf-5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf-5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)≤518825)
  (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<329792001+1053*a.n3)
  (band:8388608+160*a.n3≤12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))
  (hEv:a.e2+3*a.n3≤268800):
  ExteriorLowerPass6430 a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];omega
 have hWexp:planWidth6430 a.counts =
   12035117839-1600*(a.n0+a.n1)-1100*a.e2+198*a.e1:=by
  unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((8806:ℤ)+1798)+a.tau*1798≤_
  omega
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((8806:ℤ)+1798-5)+a.tau*(1798-1)≤_
  omega
 ·have all:=exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
   (by omega) hzt (by omega) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
     -1968764144649468131469+6962209004589523*t+15742839862416416*a.n0+7869887819054418*a.n1-7632098026636458*a.n3+534626356732850*a.e2-711201678007991*a.tau+710100335080450*r+55377356497914*a.e1 :=by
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
     -1968959147251817562037+6962208419123982*t+15742934345822210*a.n0+7869982964509130*a.n1-7631679049690800*a.n3+534409910027700*a.e2-711237492379880*a.tau+709346954142116*r+55272826705008*a.e1 :=by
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
     -1969089071487409859672+6962172604752093*t+15743030036820610*a.n0+7870078655507530*a.n1-7631679049690800*a.n3+534475697589100*a.e2-711165803829228*a.tau+709239421382664*r+55260984943956*a.e1 :=by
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
     -3937528284825074506238+13924417993355653*t+31485679689053594*a.n0+15739775620222812*a.n1-15264196035926882*a.n3+1069252712250700*a.e2-1422403354399580*a.tau+1420200668546296*r+110754712869900*a.e1 :=by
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
     -3937918290029773367374+13924416822424571*t+31485868655865182*a.n0+15739965911132236*a.n1-15263358082035566*a.n3+1068819818840400*a.e2-1422474983143358*a.tau+1418693906669628*r+110545653284088*a.e1 :=by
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
     -3938178138500957962644+13924345193680793*t+31486060037861982*a.n0+15740157293129036*a.n1-15263358082035566*a.n3+1068951393963200*a.e2-1422331606042054*a.tau+1418478841150724*r+110521969761984*a.e1 :=by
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
 let W:=spatialCap6430 f+1798*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary plan6430 f i) S q T)) +
  (∑ i:R,Fintype.card (B6402RegularSystem.Tests (primaryTest plan6430 f i.val) S (missed plan6430 f i.val) J (T+S*H))) +
  Fintype.card (ExceptionalRows49 E S (J+S) T H (fun e=> missed plan6430 f e.val)) +
  Fintype.card (ExteriorTests2 899 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary plan6430 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 E S (J+S) T H (fun e=> missed plan6430 f e.val) (fun e=> tailDegree f e.val))
def NativeExteriorFactor6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (spatialCap6430 f+2*899*rho.natDegree) plan6430.s q (q*plan6430.seed),
  (changedOrdinate (shearRatio d) (source q (q*plan6430.seed) u)).natDegree≤ plan6430.J →
  exteriorTests2 f.F rho 899 plan6430.J (q*plan6430.seed+plan6430.s*mixed q f.F) u=0 →
  spatialEmbed6411 (rho^(2*899))∣resultant f.F (source q (q*plan6430.seed) u) 1 plan6430.s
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
 let W:=spatialCap6430 f+1798*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=planWidth6430 a.counts+1798*(r:ℤ):=by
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
  change rectangleDimension 1048575 W 1798 q (q*440000000) 8806 tau h 1 =
   momentFormula sourceMoments6430 W ((q:ℤ)*440000000) q h tau 1
  have ht:((q*440000000:ℕ):ℤ)=(q:ℤ)*440000000:=by push_cast;rfl
  rw[← ht]
  exact (rectangle_moment_formula 1048575 W 1798 q (q*440000000) 8806 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m W (q*440000000:ℕ) q h tau 1) source6430_receipt)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula cofactorMoments6430 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 1797 q (q*440000000-H) 8802 tau h 2 =
   momentFormula cofactorMoments6430 ((W:ℤ)-f.WF) ((q:ℤ)*440000000-H) q h tau 2
  have ht:((q*440000000-H:ℕ):ℤ)=(q:ℤ)*440000000-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[← Nat.cast_sub wle,← ht]
  exact (rectangle_moment_formula 1048575 (W-f.WF) 1797 q (q*440000000-H) 8802 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m (W-f.WF:ℕ) (q*440000000-H:ℕ) q h tau 2) cofactor6430_receipt)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i≤5500:=by
  intro i;have hi0:=cap i;unfold B6407ZeroMiddleHybrid.primary missed;dsimp only[p,plan6430,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=native_debt_leZ50 p f cap H hT (by decide)
  (fun i=> by have:=hprim i;dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=> by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
 have de:classDebtZ50 p q H (classCount f)≤ debtFormula6430 q H a.counts:=
  le_of_eq ((debt_formula_eq6430 q H (classCount f)).trans
   (congrArg (debtFormula6430 q H) (counts_native6430 native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (ExteriorTests2 899 p.J p.s (T+p.s*H) r)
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
 rw[gradedCount_card wY (spatialCap6430 f+1798*rho.natDegree-f.WF) (plan6430.s-1) q
   (q*plan6430.seed-mixed q f.F) (plan6430.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  gradedCount_card wY (spatialCap6430 f+1798*rho.natDegree) plan6430.s q
   (q*plan6430.seed) plan6430.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,plan6430] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def JetCap1Certificate6430 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤15998 ∧
  E.card≤2097152*(42*q)+10000000000000000*q ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤440075516*q) ∧
  weightedSupportDegree Q wY≤17300000000 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2938:ℤ)*((Az z).card-(A6430:ℤ))≤328165175)
private theorem native_load6430 {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (agreement:A6430≤ Az.card):
  spatialCap6430 f < ∑ i,if i∈Az then 2*primary plan6430 f i else 2*missed plan6430 f i:=by
 exact load_gen49 f.k (missed plan6430 f) Az plan6430.base (plan6430.b+plan6430.boost) A6430
  (B6407BetaMarked.all_three_fits d) (by decide) agreement
private theorem final_price49 (w reg ex3 ex2 ex1 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1600*reg ≤
    2*(2938*(A6430:ℤ)+800*reg+99*ex1+250*ex2 +
     800*ex3)-1+1798*(wf-1048574))
  (hord:(2*2938)*c+2*800*ex3+1798*ordSum≤ lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap≤79200) (he:ex2≤268800) (hu:ex1≤259412):
  w-lineSum+2*2938*(c-(A6430:ℤ))≤328165175:=by
 linarith only[hwt,hord,charge,hg,he,hu]
private theorem missed_trim49 (a r u e:ℕ)
  (z:a=plan6430.b*r+plan6430.u*u+plan6430.v*e):a=800*r+99*u+250*e:=by
 dsimp only[plan6430] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem jetcap1_wmax_aux (w reg ex3 ex2 ex1 wf:ℕ) (hwf:wf≤5660000)
  (hev:ex2+3*ex3≤268800) (hv:ex3≤89600) (hu:ex1≤259412)
  (h:w+2*800*reg ≤
   2*(2938*1477140+(800*reg+99*ex1+250*ex2)+(800+0)*ex3)-1 +
   1798*(wf-1048574)):w≤17300000000:=by
 have h1:wf-1048574≤4611426:=by omega
 have hx:1≤2*(2938*1477140+(800*reg+99*ex1+250*ex2)+(800+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have hw:=h.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ h1))
 have h6:=Nat.add_le_add_right hw 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel hx] at h6
 norm_num at h6
 linarith only[h6,hev,hv,hu,Nat.zero_le ex3]
private theorem jetcap1_wtZ_aux (w reg ex3 ex2 ex1 wf:ℕ) (hwf:1048574≤ wf)
  (h:w+2*800*reg ≤
   2*(2938*1477140+(800*reg+99*ex1+250*ex2)+(800+0)*ex3)-1 +
   1798*(wf-1048574)):
  (w:ℤ)+1600*(reg:ℤ) ≤
   2*(2938*(1477140:ℤ)+800*(reg:ℤ)+99*(ex1:ℤ)+250*(ex2:ℤ)+800*(ex3:ℤ))-1 +
   1798*((wf:ℤ)-1048574):=by
 have hx:1≤2*(2938*1477140+(800*reg+99*ex1+250*ex2)+(800+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only[h]
/-- Use depth 99 on the finite first-order sites. The exterior supply
    involves the count of exactly these sites, so we retain that count in
    every corner. In the final degree bound we charge their full cost. -/
theorem exterior_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5660000)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤518825)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤268800)
  (vCap:(three f).card≤89600)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<79201)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:8388608+160*(d.D.n3:ℤ)≤12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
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
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)≤518825:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3≤268800:=by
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
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)≤518825:=by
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
  model_exterior_capture_gen plan6430 rfl (by decide) (by decide) (spatialCap6430 f) 899
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*899=1798 by decide];exact hsurp)
 have qd':Q.natDegree≤15998:=qd.trans (by decide:plan6430.J+4*plan6430.s≤15998)
 let E:=Eold ∪ bad
 have hLoss:E.card≤2097152*(42*q)+10000000000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤440075516*q:=by
  intro j a
  have h2:q*plan6430.seed+plan6430.s*mixed q f.F≤440075516*q:=by
   change q*440000000+1798*mixed q f.F≤440075516*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=B6407H16Total.exceptionalCount f:=by
  have same:nativeExceptionalTwoSites d.D=ex2 f:=(native_representative_marker_sites d).2
  rw[← same,nativeExceptionalTwoSites_fibre]
  exact (B6407H16Total.exceptional_eq_native d).symm
 have hU:(ex1 f).card≤259412:=by
  have cnt:(ex1 f).card≤count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  clear * - cnt plane
  omega
 have hms:(∑ i,missed plan6430 f i)=800*(regular f).card+99*(ex1 f).card+250*(ex2 f).card:=by
  exact missed_trim49 _ _ _ _ (missed_sum_r0 plan6430 rfl f kcap)
 have hbase3000:plan6430.base=2938:=by decide
 have hw1:wY-1=1048574:=by decide
 have hWmax:weightedSupportDegree Q wY≤17300000000:=by
  unfold spatialCap6430 at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[plan6430,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card≤268800:=by rw[hEx2Eq];exact evCap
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
   2*(2938:ℤ)*((Az t).card-(A6430:ℤ))≤328165175:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)≤79200:=by have:=gap t ht;omega
  have hcharge:=B6407BetaMarked.charge_identity b kcap
  have hord:=order_sum_zm plan6430 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold spatialCap6430 at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[plan6430,A6430] at wt
  have hfl:1048574≤ f.WF:=by omega
  have hwtZ:(weightedSupportDegree Q wY:ℤ)+1600*((regular f).card:ℤ) ≤
    2*(2938*(A6430:ℤ)+800*((regular f).card:ℤ)+99*((ex1 f).card:ℤ)+250*((ex2 f).card:ℤ) +
     800*((three f).card:ℤ))-1+1798*((f.WF:ℤ)-1048574):=
   jetcap1_wtZ_aux _ _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)≤268800:=by rw[hEx2Eq];omega
  change (2*(2938:ℤ))*((Az t).card:ℤ)+2*(800:ℤ)*((three f).card:ℤ) +
   (1798:ℤ)*_≤_ at hord
  exact final_price49 _ _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le (by exact_mod_cast hU)
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem native_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5660000)
  (height:mixed q f.F≤42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤518825)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤268800)
  (vCap:(three f).card≤89600)
  (geom:B6407SmallGateOrdinary.Geometry f)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<79201)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:8388608+160*(d.D.n3:ℤ)≤12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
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
 have dr:rho.natDegree≤417126:=by omega
 have cm:rho.natDegree*mixed q f.F≤417126*(42*q):=Nat.mul_le_mul dr height
 have reserve:417126*(42*q)≤10000000000000000*q:=by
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
   (spatialCap6430 f+2*899*rho.natDegree) plan6430.s (q*plan6430.seed) plan6430.J 899
   rho mon simple (fun x hx=> (points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i≤3:=fun i=> d.orders ▸ low.orderCap i
 exact exterior_jetcap1_certificate_6430 hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
  native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) units jfac
end
end
end
end ProximityPrize.SubmissionBinaryLower.B6445Outer72G2
end UnitZ45Outer72G2
