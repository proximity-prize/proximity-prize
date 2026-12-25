import ProximityPrize.SubmissionBinaryLower.TailFinish65
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430

section Batch68GateShort63
set_option linter.all false

set_option autoImplicit false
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
private theorem fixed_tests_sum63 {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m≤J+s) (hi:b≤m) (n:ℕ) (g:R→ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (B6402RegularSystem.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  B6402RegularSystem.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace Short63
private theorem g2_src_early:
  affineMoments 1048575 4020 23917 4021 =
   ![8086231,21671099080,0,22723761882261460,68517823015488867265,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_full:
  affineMoments 1048575 4020 23917 23917 =
   ![88078099,1139037512212,0,1194366087768489160,19201517561884839944785,0,0,0]:=by
 apply extendPairReceipt 1048575 4020 23917 4021 9948 0 4020 0 4021 0 0 (by decide) _ _ g2_src_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_moments:
  moments 1048575 4020 23917 =
   (88078099,1139037512212,1194366087768489160,19201517561884839944785):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_early:
  affineMoments 1048575 4019 23912 4020 =
   ![8082210,21654934660,0,22706812283642170,68449685629039321465,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_full:
  affineMoments 1048575 4019 23912 23912 =
   ![88038104,1138278977290,0,1193570707133011914,19184707041700362362935,0,0,0]:=by
 apply extendPairReceipt 1048575 4019 23912 4020 9946 0 4019 0 4020 0 0 (by decide) _ _ g2_cof_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_moments:
  moments 1048575 4019 23912 =
   (88038104,1138278977290,1193570707133011914,19184707041700362362935):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
private theorem g2_loc_m_s:
  rankKerD 7982 4020=202502757383∧localMoment 7982 4020=1374028943045747:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_m_sm1:
  rankKerD 7982 4019=202463046527∧localMoment 7982 4019=1373679057060843:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_mm1_sm1:
  rankKerD 7981 4019=202406957419∧localMoment 7981 4019=1373166929777315:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_mm2_sm1:
  rankKerD 7980 4019=202350876350∧localMoment 7980 4019=1372654930812305:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_reg_s:
  rankKerD 8452 4020=229760269908∧localMoment 8452 4020=1629275177971637:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_reg_sm1:
  rankKerD 8450 4019=229594997165∧localMoment 8450 4019=1627713507564495:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3_s:
  rankKerD 9950 4020=328489033055∧localMoment 9950 4020=2651285605544835:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3_sm1:
  rankKerD 9947 4019=328206235952∧localMoment 9947 4019=2648231081881063:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1159,10860831441,250,126,428759,11895299894,(if q=1 then 22754034183 else 39561547915),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 7982 39999 42425281159 303510000 q (498912461*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
noncomputable def gate2Weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 15964*A6430+940*(regular f).card+0*238080+3936*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def gate2Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 7982
 else if f.k i=1 then 7982
 else if f.k i=2 then (if i∈regular f then 8452 else 7982)
 else 9950
noncomputable def gate2Miss {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 470 else 0
def gate2LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 4020:ℤ)*(T+1)-q*localMoment m 4020 -
  ((rankKerD (m-k) 4019:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 4019)
def gate2GroupedCost (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*gate2LocalCost q T H 7982 0 +
 (n₁:ℤ)*gate2LocalCost q T H 7982 1 +
 (nₑ:ℤ)*gate2LocalCost q T H 7982 2 +
 (nᵣ:ℤ)*gate2LocalCost q T H 8452 2 +
 (n₃:ℤ)*gate2LocalCost q T H 9950 3
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=498743621*q
 ((W+1)*(((T:ℤ)+1)*88078099-q*1139037512212) -
  (((T:ℤ)+1)*1194366087768489160-q*19201517561884839944785)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*88038104-q*1138278977290) -
  (((T:ℤ)-H+1)*1193570707133011914-q*19184707041700362362935)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8452 4020 470 23916:ℤ)*((T:ℤ)+4020*H+1))
def gate2EncodedMargin (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -13724592327702414234884+43907304583995398*t+111886610168704392*n₀+55939464665933096*n₁ -52074016150525092*n₃+337706479280*nₑ
  else
   -13724514218537380143896+43907300886395030*t+111887238986031264*n₀+55940098194745040*n₁ -52069396006061472*n₃+975946101020*nₑ
 else
  if upper=false then
   -27449184627890493932082+87814609079952692*t+223773220113068430*n₀+111878929219704054*n₁ -104148032196638364*n₃+675412958560*nₑ
  else
   -27449028409560425750106+87814601684751956*t+223774477747722174*n₀+111880196277327942*n₁ -104138791907711124*n₃+1951892202040*nₑ
theorem gate2_exact_endpoint (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  gate2ExactMargin q (15964*A6430-1+940*(nᵣ:ℤ)+0*(238080-t)+3936*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  gate2EncodedMargin q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[gate2ExactMargin,gate2EncodedMargin,gate2GroupedCost,gate2LocalCost,feeRows,A6430,
   g2_loc_m_s.1,g2_loc_m_s.2,g2_loc_m_sm1.1,g2_loc_m_sm1.2,
   g2_loc_mm1_sm1.1,g2_loc_mm1_sm1.2,g2_loc_mm2_sm1.1,g2_loc_mm2_sm1.2,
   g2_loc_reg_s.1,g2_loc_reg_s.2,g2_loc_reg_sm1.1,g2_loc_reg_sm1.2,
   g2_loc_3_s.1,g2_loc_3_s.2,g2_loc_3_sm1.1,g2_loc_3_sm1.2,part] <;>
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
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃≤t) (hv:n₃≤85200) (hfail: ¬Gate2Pass q t n₀ n₁ n₃ nₑ):
  1000*t+1274*(2*n₀+n₁)≤312583000+1186*n₃:=by
 unfold Gate2Pass at hfail
 push Not at hfail
 by_cases h0:0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
 ·have h1:=hfail h0
  rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
 ·have h1:gate2EncodedMargin q false t n₀ n₁ n₃ nₑ≤0:=le_of_not_gt h0
  rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
def Gate2Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤39996 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤498912461*q) ∧
  weightedSupportDegree Q wY≤42425281159 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7982:ℤ)*((Az z).card-(A6430:ℤ))≤303510000)
private theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*23916≤W) (r:q*23916≤T+1):
  (linearDimension 1048575 W 4020 q T 23916 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*88078099-q*1139037512212) -
    (((T:ℤ)+1)*1194366087768489160-q*19201517561884839944785):=by
 have ss:=dimension_eq_moments 1048575 W 4020 q T 23916 1 (by decide) (by decide) h r
 dsimp only at ss;rw[g2_src_moments] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*23911≤W-WF) (r:q*23911≤T-H+1):
  (linearDimension 1048575 (W-WF) 4019 q (T-H) 23911 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*88038104-q*1138278977290) -
    (((T:ℤ)-H+1)*1193570707133011914-q*19184707041700362362935):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 4019 q (T-H) 23911 2 (by decide) (by decide) h r
 dsimp only at cs;rw[g2_cof_moments] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
private theorem generic_regular_capture_cleared_6430
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1≤s) (hH:H≤T)
  (x:I' ↪ K') (y:I'→K'[X]) (hy: ∀ i,(y i).natDegree≤q)
  (k m b:I'→ℕ) (reg:R'→I') (br:R'→ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i∧br r=extra)
  (marks: ∀ i,b i≠0 → ∃ r,reg r=i∧br r=b i)
  (fc:KerDIdx w WF 1→K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤WF) (hwf:w-1≤WF)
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
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0∧Q.natDegree≤J+4*s ∧
   E.card≤Fintype.card R'*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧
   weightedSupportDegree Q w+2*extra*R₀.card≤W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree≤w→evalContact (evalZContact F z) P=0 →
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
  rw[exRows,exCols,add_zero,add_zero];exact surplus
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
  (∑ i:I,gate2LocalCost q T H (gate2Depth f i) (f.k i)) =
   gate2GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   gate2LocalCost q T H (gate2Depth f i) (f.k i) =
    (if i∈s0 then gate2LocalCost q T H 7982 0 else 0) +
    (if i∈s1 then gate2LocalCost q T H 7982 1 else 0) +
    (if i∈s2e then gate2LocalCost q T H 7982 2 else 0) +
    (if i∈s2r then gate2LocalCost q T H 8452 2 else 0) +
    (if i∈s3 then gate2LocalCost q T H 9950 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,gate2Depth]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem charge_gap_identity {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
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
private theorem gate2_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5651500)
  (Az:Finset I) (many:A6430≤Az.card) (forced:three f ⊆ Az)
  (gapLo:0≤G_val f.WF f.k Az):
  gate2Weight f < ∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:=by
 have hsite (i:I):
   (if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i) =
    (if i∈Az then 15964 else 0)+(if i∈regular f then 940 else 0) +
    (if i∈three f then 3936 else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,gate2Depth]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,gate2Depth]
   ·by_cases hr:i∈regular f<;>simp[hA,hki,hr,three,gate2Depth]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,gate2Depth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hr:i∈regular f<;>simp[hA,hr,nt,gate2Miss]
 have hsum:((∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:ℕ):ℤ) =
   15964*(Az.card:ℤ)+940*((regular f).card:ℤ)+3936*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(gate2Weight f:ℤ) =
   15964*A6430-1+940*((regular f).card:ℤ)+3936*((three f).card:ℤ):=by
  unfold gate2Weight A6430;omega
 apply Int.ofNat_lt.mp;rw[hsum,hW]
 have hA:(1477460:ℤ)≤(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(A6430:ℤ)=1477460:=rfl
 rw[hA6430];omega
private theorem gate2_rooms_aux (wf nr n₃:ℕ) (hwfLo:5242874≤wf) (hwfHi:wf≤5651500)
  (hnr:2097152-239900-255599≤nr):
  let W:=15964*1477460+940*nr+0*238080+3936*n₃-0*(wf-5242874)-1
  1048575*23916≤W∧1048575*23911≤W-wf∧wf≤W:=by
 dsimp only;omega
private theorem gate2_wmax_aux (wf nr n₃ Wq:ℕ) (hwfLo:5242874≤wf) (hwfHi:wf≤5651500)
  (hn₃:n₃≤85200)
  (hwt:Wq+940*nr ≤
   (15964*1477460+940*nr+0*238080+3936*n₃-0*(wf-5242874)-1) +
    4020*(wf-1048574)):
  Wq≤42425281159:=by
 omega
theorem gate2_either_cert_or_plane {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5651500)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (h3:count f.k 3≤f.WF-5242874)
  (pCap:count f.k 0+count f.k 1≤239900+2*count f.k 3)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤255599)
  (vCap:(three f).card≤85200)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A6430≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0≤G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)≤75500):
  Gate2Certificate u₀ u₁ q S P Az ∨
   (1000*(f.WF-5242874)+1274*(2*count f.k 0+count f.k 1)≤312583000+1186*count f.k 3):=by
 let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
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
 by_cases hpass:Gate2Pass q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 ·left
  let H:=mixed q f.F
  let T:=498743621*q
  let W:=gate2Weight f
  have hWint:(W:ℤ) =
    15964*A6430-1+940*((regular f).card:ℤ) +
    0*(238080-((f.WF-5242874:ℕ):ℤ))+3936*(count f.k 3:ℤ):=by
   dsimp only[W,gate2Weight,A6430];rw[h3eq];omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<gate2ExactMargin q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_right Bool.false_ne_true,← hWint,zero_mul,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<gate2ExactMargin q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=gate2_exact_endpoint q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_left rfl,← hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<gate2ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=
   gate2_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3≤255599:=by rw[← h3eq];exact evCap
  have hRegLo:2097152-239900-255599≤(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=gate2_rooms_aux f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*23916≤T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*23911≤T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    gate2LocalCost q T H (gate2Depth f i) (f.k i) =
     (Fintype.card (Seeds (gate2Depth f i) 4020 q T):ℤ) -
      Fintype.card (Seeds (gate2Depth f i-f.k i) 4019 q (T-H)):=by
   have hd:gate2Depth f i≤9950:=by unfold gate2Depth;split_ifs<;>omega
   have hr1:q*(4020+2*gate2Depth f i)≤T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(4019+2*(gate2Depth f i-f.k i))≤T-H+1:=by
    have:=Nat.sub_le (gate2Depth f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=seeds_exact (gate2Depth f i) 4020 q T hr1
   have b:=seeds_exact (gate2Depth f i-f.k i) 4019 q (T-H) hr2
   unfold gate2LocalCost;zify [hT] at a b;linarith only[a,b]
  have hlow:=(linearDimension_bounds wY W 4020 q T 23916 (by decide) hsr).1
  have hhigh:=(linearDimension_bounds wY (W-f.WF) 4019 q (T-H) 23911 (by decide) hcr).2
  have hse:=gate2_src_linear_eq W q T hsr hrt
  have hce:=gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):gate2Depth f r.val=8452:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[gate2Depth,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 4020 470 23916 (T+4020*H))) =
     (regular f).card*(feeRows 8452 4020 470 23916*(T+4020*H+1)):=by
   exact fixed_tests_sum63 8452 4020 470 23916 (T+4020*H) (by decide)
    (by decide) _ (fun r:R=> gate2Depth f r.val) hRcard hRdepth
  have hsurp:
    (∑ i:I,Fintype.card (Seeds (gate2Depth f i) 4020 q T)) +
     (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 4020 470 23916 (T+4020*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4019 q (T-mixed q f.F) (23916-5)) <
    Fintype.card (TotalSlots wY W 4020 q T 23916) +
     (∑ i:I,Fintype.card (Seeds (gate2Depth f i-f.k i) 4019 q (T-H))):=by
   rw[hTestsSum,f.fw]
   have hlin:
     (linearDimension wY (W-f.WF) 4019 q (T-H) 23911 2:ℤ) +
      2*((∑ i:I,gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8452 4020 470 23916:ℤ)*((T:ℤ)+4020*H+1)) <
     (linearDimension wY W 4020 q T 23916 1:ℤ):=by
    rw[gate2_local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 4019 q (T-H) 23911 2:ℤ)+_ <
     (linearDimension 1048575 W 4020 q T 23916 1:ℤ)
    rw[hse,hce]
    unfold gate2ExactMargin at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 8452 4020 470 23916*(T+4020*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8452 4020 470 23916:ℤ)*((T:ℤ)+4020*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 4019 q (T-H) 23911):ℤ)≤
     (linearDimension wY (W-f.WF) 4019 q (T-H) 23911 2:ℤ):=by exact_mod_cast hhigh
   have h2:(linearDimension wY W 4020 q T 23916 1:ℤ)≤
     2*(Fintype.card (TotalSlots wY W 4020 q T 23916):ℤ):=by exact_mod_cast hlow
   zify at *; linarith only[hlin,hcast,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=generic_regular_capture_cleared_6430
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4020) (q:=q) (T:=T) (H:=H) (J:=23916)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
   (Subtype.val:R→I) (fun _=> 470) (regular f) 470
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
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤498912461*q:=by
   intro j a
   have:T+4020*H≤498912461*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:weightedSupportDegree Q wY≤42425281159:=by
   have h1:weightedSupportDegree Q wY+940*(regular f).card ≤
     W+4020*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i)
    (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7982:ℤ)*((Az z).card-(A6430:ℤ))≤303510000:=by
   intro z hz
   have hsite (i:I):
     (15964:ℤ)+4020*B6402ResidualGap.charge (f.k i) +
      (if i∈three f then (3936:ℤ) else 0) ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i;have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder gate2Depth at o;unfold B6402ResidualGap.charge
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
   have hfl:wY-1≤f.WF:=f.lower
   have hintW:(weightedSupportDegree Q wY:ℤ)+940*((regular f).card:ℤ) ≤
     (15964*A6430-1+940*((regular f).card:ℤ) +
      0*(238080-((f.WF-5242874:ℕ):ℤ))+3936*((three f).card:ℤ)) +
     4020*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,← h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have hce:(∑ i∈Az z,B6402ResidualGap.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold B6402ResidualGap.charge;rw[min_eq_left (kcap i)]
   rw[hce] at hsumL
   push_cast at hsumL hgg ⊢
   change _≤(303510000:ℤ)
   dsimp only[A6430] at hintW ⊢
   linarith only[hintW,hsumL,hgg]
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact gate2_failure_bounds q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
end Short63
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end Batch68GateShort63

section Batch68NativeJetProtocol6407
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6401Params (wY)
open B6407H16Total (exceptionalCount)
open B6401FactorBound (G_val)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count DeterminantGate)
open B6407SmallGateOrdinary (Geometry DerivativeGate)
open B6430StrongFourthGates
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 16000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem charge_regular_6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card+3*(three f).card =
  B6407LabelAlphabet.charge f:=by
 unfold B6407LabelAlphabet.charge
 have eq:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f) =
   B6407LabelAlphabet.exceptions f:=by
  ext i
  simp only[B6407LabelAlphabet.exceptions,regular,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto
 rw[eq]
 rfl
def coarse43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,241,10094850868,80,464,428421,2471372166,(if q=1 then 12564125882 else 23893638325),0,0⟩
def regular43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,733,10058544972,250,181,428704,7554463051,(if q=1 then 17610910871 else 31445713734),0,0⟩
def fourth43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1048,10960622322,250,136,428749,10814556146,(if q=1 then 21773081316 else 38140014798),0,0⟩
def short43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1223,11427364471,250,121,428764,12663472573,(if q=1 then 24088739892 else 41846877214),0,0⟩
def short41bWitness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1209,11301870896,250,122,428763,12480140115,(if q=1 then 23779913859 else 41320890442),0,0⟩
def peak43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,440,11445248984,300,287,428598,4523163551,(if q=1 then 15966315383 else 29672199895),0,0⟩
def plane43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1129,10887742096,300,135,428750,11657551361,(if q=1 then 22543196305 else 39258762850),0,0⟩
private theorem pay_coarse_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate1Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q S P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 3000 11452 (2401857870*q) 12618664499 62625000
   (coarse43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt van deficit
 refine ⟨∅,1,fun _=> S,fun _=> 5936200000000000000*q,fun _=> Finset.Subset.refl _,?_,fun _=> ticket,?_⟩
 ·exact fun z hz=> Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 ·rw[Fin.sum_univ_one,Finset.card_empty,zero_add];omega
private theorem pay_regular_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Regular41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 9513 36646 (785645676*q) 39291193315 192551000
   (regular43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_fourth_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Fourth41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 9187 40263 (548776677*q) 42814997543 275884000
   (fourth43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_short_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Short41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 8947 41818 (468636359*q) 44638312059 323145000
   (short43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_short41b_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Short41B.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 8262 41400 (475523422*q) 44148020507 318459000
   (short41bWitness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private def short63Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1159,10860831441,250,126,428759,11895299894,(if q=1 then 22754034183 else 39561547915),0,0⟩
private theorem pay_short63 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Short63.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 7982 39996 (498912461*q) 42425281159 303510000
   (short63Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_peak_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Peak42.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 15626 51109 (1312094319*q) 53649697547 115063000
   (peak43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_plane_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 11545 47077 (509066326*q) 51036369011 297427000
   (plane43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem plane_projection66 (t x y:ℕ)
  (plane:1000*t+5000*x+2000*y≤510260000):
  t+2*(x+y)≤510260:=by omega
private theorem gate41_caps (wf x y v:ℕ)
  (lo:5242874≤ wf) (hv:v≤85200) (ht:v≤ wf-5242874)
  (refined:1000*(wf-5242874)+1360*(x+y)≤325960000+1053*v)
  (peak:1000*(wf-5242874)+1334*(x+y)≤408626000):
  wf≤5651500∧x+y≤239900+2*v:=by omega
private theorem gate41_numeric (wf x y z v:ℕ)
  (lo:5242874≤ wf) (hv:v≤85200) (ht:v≤ wf-5242874)
  (part:2097152=x+y+z+v)
  (refined:1000*(wf-5242874)+1360*(x+y)≤325960000+1053*v)
  (peak:1000*(wf-5242874)+1334*(x+y)≤408626000)
  (fourth:1000*(wf-5242874)+1317*(x+y)≤315700000+1145*v)
  (low46:1000*(wf-5242874)+1308*(2*x+y)≤313142000+1197*v)
  (pl:wf-5242874+2*(x+y)≤510260)
  (strict:1000*(wf-5242874)+1360*(x+y)<325960001+1053*v):
  (3*wf-8*1048575+1<2*(z*2+v*5)) ∧
  (wf-5242874+2*(x+y)<510261) ∧
  (wf-5242874+2*(x+y)<510261) ∧
  (wf-5242874+(x+y)<524288) ∧
  (5*(wf-5242874)+6*(x+y)<2*1048576) ∧
  (1000*(wf-5242874)+1360*(x+y)<325960001+1053*v):=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>omega
private theorem gate41_geometry {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (lo:5242874≤ f.WF)
  (hv:count f.k 3≤85200) (ht:count f.k 3≤ f.WF-5242874)
  (refined:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤
   325960000+1053*count f.k 3)
  (peak:1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)≤408626000)
  (fourth:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤315700000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1308*(2*count f.k 0+count f.k 1)≤313142000+1197*count f.k 3)
  (short41b:1000*(f.WF-5242874)+1286*(2*count f.k 0+count f.k 1)≤312258000+1210*count f.k 3)
  (short63:1000*(f.WF-5242874)+1274*(2*count f.k 0+count f.k 1)≤312583000+1186*count f.k 3)
  (pl:f.WF-5242874+2*(count f.k 0+count f.k 1)≤510260)
  (strict:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<325960001+1053*count f.k 3)
  (save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   952*(f.WF-5242874)+1268*(count f.k 0+count f.k 1)+86*(exceptionalCount f+count f.k 3)≤306399000+1095*count f.k 3):
  B6407LabelAlphabet.charge f<255600→Geometry f∧DerivativeGate f:=by
 intro charge
 have part:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 obtain ⟨det,p₀,p₁,h,r,derivative⟩:=gate41_numeric _ _ _ _ _ lo hv ht part refined peak fourth short pl strict
 refine ⟨⟨?_,B6407NativePlace.Fourth47.native47 charge short41b short63 pl save,p₀,p₁,refined,short,short41b,short63,fourth,h,r⟩,derivative⟩
 unfold DeterminantGate
 rw[B6407GateOrdinary.determinant_sum f.k kcap]
 exact det
private theorem gate41_n3 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  count f.k 3≤ f.WF-5242874:=by
 rw[← (B6407GateOrdinary.same_counts d kcap).2.2.2,← d.weight]
 have bound:=d.D.n3_2nt_le
 change d.D.n3+2*d.D.nt≤ d.D.W_F+1-5242875 at bound
 omega
theorem gates_or_payment_6430 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lower:5242874≤ f.WF) (upper:f.WF<5872020)
  (seed:wYZ q f.F≤1902) (height:mixed q f.F≤42*q)
  (charge:B6407LabelAlphabet.charge f<255600)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap44: ∀ z∈S,G_val f.WF f.k (Az z)<(if BLarge0X42.shortBand f.WF f.k then 75501 else 83501)):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q) ∨
   ((∀ z∈S,G_val f.WF f.k (Az z)<75501)∧ResidualWindow f∧Geometry f∧DerivativeGate f ∧
    f.WF-5242874+2*(count f.k 0+count f.k 1)≤510260):=by
 have kcap (i:I):f.k i≤3:=
  BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have height':mixed q f.F≤42*q:=by omega
 have ev:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤255599:=by rw[charge_regular_6430];omega
 have vCap:(three f).card≤85200:=by omega
 have hdegS (z:K) (hz:z∈S):(P z).natDegree≤ wY:=by
  obtain ⟨d⟩:=native z hz;exact d.message ▸ d.D.hPdeg
 have hvanS (z:K) (hz:z∈S):evalContact (evalZContact f.F z) (P z)=0:=by
  obtain ⟨d⟩:=native z hz;rw[← d.message,← d.contact];unfold B6407Table4Common.KerD45Data.F;exact d.D.hFvan
 have hmanyS (z:K) (hz:z∈S):1477460≤(Az z).card:=by
  obtain ⟨d⟩:=native z hz;rw[← d.fitSet];exact d.D.hAz_card
 have hagreeS (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
  obtain ⟨d⟩:=native z hz;rw[← d.fitSet,d.fullFits,d.message,d.received]
 have hforcedS (z:K) (hz:z∈S):three f ⊆ Az z:=by
  intro i hi;obtain ⟨d⟩:=native z hz;rw[← d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
 have hgapS (z:K) (hz:z∈S):G_val f.WF f.k (Az z)≤83500:=by
  have h:=gap44 z hz;split at h<;>omega
 have hgap0 (z:K) (hz:z∈S):0≤ G_val f.WF f.k (Az z):=by
  obtain ⟨d⟩:=native z hz
  rw[← d.fitSet,← d.weight,← d.orders,gap_native]
  have h1:=d.D.a1_3a2_5a3_le
  have h2:=d.D.hWF_lo
  norm_num[wY] at h1 h2
  omega
 by_cases hasSeed:S.Nonempty
 case neg=>
  left
  have emp:=Finset.not_nonempty_iff_eq_empty.mp hasSeed
  refine ⟨∅,0,Fin.elim0,Fin.elim0,fun i=> i.elim0,?_,fun i=> i.elim0,?_⟩<;>simp[emp]
 obtain ⟨z,hz⟩:=hasSeed
 obtain ⟨d⟩:=native z hz
 have vn:=gate41_n3 f kcap d
 rcases gate1_either_cert_or_bounds hq f lower upper.le height' kcap vCap vn S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgapS with paid | ⟨coarseW,coarseP⟩
 ·exact Or.inl (pay_coarse_6441 hq paid)
 rcases Regular41.gate2_either_cert_or_plane hq f lower coarseW height' kcap vn coarseP ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | refined
 ·exact Or.inl (pay_regular_6441 hq paid)
 rcases Peak42.gate2_either_cert_or_plane hq f lower coarseW height' kcap vn coarseP ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | peak
 ·exact Or.inl (pay_peak_6441 hq paid)
 have v3:count f.k 3≤85200:=vCap
 obtain ⟨hw,hpp⟩:=gate41_caps _ _ _ _ lower v3 vn refined peak
 rcases Fourth41.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | fourth
 ·exact Or.inl (pay_fourth_6441 hq paid)
 rcases Short41.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | short
 ·exact Or.inl (pay_short_6441 hq paid)
 have closed (z:K) (hz:z∈S):G_val f.WF f.k (Az z)<75501:=by
  have hg:=gap44 z hz
  by_cases hw44:BLarge0X42.shortBand f.WF f.k
  ·simpa only [if_pos hw44] using hg
  by_contra! h
  have fit: ∀ i,f.k i=3→i∈Az z:=fun i hi=>
   hforcedS z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have room:=BLarge0X42.profile_room f.WF lower f.k kcap (Az z) (hmanyS z hz) fit h
  change 313581+2*count f.k 3≤ f.WF-5242874 +
   4*count f.k 0+2*count f.k 1 at room
  apply hw44
  constructor
  ·clear * - room short
   omega
  ·change 1000*(f.WF-5242874)+1308*(2*count f.k 0+count f.k 1)≤313142000+1197*count f.k 3
   clear * - short
   omega
 have hgapS_closed (z:K) (hz:z∈S):G_val f.WF f.k (Az z)≤75500:=by
  have:=closed z hz;omega
 have strict:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<325960001+1053*count f.k 3:=by
  clear * - refined
  omega
 rcases Short41B.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid | short41b
 ·exact Or.inl (pay_short41b_6441 hq paid)
 rcases Short63.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid | short63
 ·exact Or.inl (pay_short63 hq paid)
 rcases gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | plane52
 ·exact Or.inl (pay_plane_6441 hq paid)
 have pl:f.WF-5242874+2*(count f.k 0+count f.k 1)≤510260:=
  plane_projection66 _ _ _ plane52
 have window:ResidualWindow f:=⟨lower,upper,hw.trans (by decide),seed,height,charge⟩
 by_cases save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   952*(f.WF-5242874)+1268*(count f.k 0+count f.k 1)+86*(exceptionalCount f+count f.k 3)≤306399000+1095*count f.k 3
 ·have geom:=gate41_geometry f kcap lower v3 vn refined peak fourth short short41b short63 pl strict save charge
  exact Or.inr ⟨closed,window,geom.1,geom.2,pl⟩
 obtain ⟨up,more⟩:=not_imp.mp save
 obtain ⟨A0,n,parts,bill,sub,cov,tickets,tot⟩:=early_tail48 hq window pl fourth native closed kcap up more
 refine Or.inl ⟨A0,n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold coreBudget6430 escapeReserve denominatorReserve
 omega
end
section
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6407Table4Common
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407LowTangent
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
def Tame47 (D:KerD45Data):Prop:=
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
  1107703*(D.n3:ℤ)-74453*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+
   33295*(B6407H16Total.nativeExceptional D:ℤ)<289811000000
def GTame47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=B6407NativePlace.GInput47 s∧Tame47 D
open B6407NativePlace in
def Labels47 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (P:K→ K[X]) (Az:K→ Finset I)
  (test: ∀ {D:KerD45Data},KerD45Syzygy D→Prop) (z:K):Prop:=
 ∃ d:NativeAt f z (P z) (Az z),∃ s:KerD45Syzygy d.D,test s
open B6407NativePlace in
def Separate49:Prop:=
 ∀ {u₀ u₁:I→ K} {q:ℕ},q=1∨q=2 → ∀ f:Model u₀ u₁ q,ResidualWindow f →
  ∀ (P:K→ K[X]) (Az:K→ Finset I) (V:Finset K),1000≤ V.card →
   (∀ z∈V,Labels47 f P Az (@GTame47) z) → ∀ z,¬ Labels47 f P Az (@AbInput47) z
open B6407NativePlace in
def ScalarLaw51:Prop:=
 ∀ {u:I→ K} (f:Model u (fun _=>0) 1) (U:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
  5242874≤f.WF → (∀z y,evalZContact f.F z=evalZContact f.F y) → 21000000000<U.card →
  (∀z∈U,G_val f.WF f.k (Az z)<75501) →
  (∀z∈U,∃d:NativeAt f z (P z) (Az z),∃s:KerD45Syzygy d.D,
   (∀i,d.D.k i≤3)∧(GTame47 s∨AbInput47 s)) →
  (U.image P).card<8000000000000001
def highFitWitness (q:ℕ):B6407IntFarkas.CapWitness:=
 if q=1 then ⟨true,74,1619169117,200,1491,427394,761632706,2416568473,0,0⟩
 else ⟨true,74,647667647,500,1529,427356,761700241,2434749578,0,0⟩
private theorem highFit_sum6_int (n:ℕ) (A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem highFit_sum6 (n A B C D:ℕ) (hB: ∀ j< n,B*j≤ A) (hD: ∀ j< n,D*j≤ C):
  6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 have eq:((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j):=by
  rw[Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jn:=Finset.mem_range.mp hj
  rw[Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
 rw[eq,highFit_sum6_int]
private theorem highFit_budget (q:ℕ) (hq:q=1∨q=2):
  Fintype.card (B6407GradedTailInterpolation.OrdRows (fun _:I=> 3412) q (11033417*q))<
   Fintype.card (B6407GradedTailSource.Columns 1048575 q 5060013059 (11033417*q) 4825):=by
 rw[B6407GradedTailInterpolation.ord_row_count,B6407GradedTailSource.column_count]
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index]
 have qe (j:ℕ) (h:j≤ 4825):q*j≤ 11033417*q:=by rw[mul_comm 11033417];exact Nat.mul_le_mul_left q (h.trans (by omega))
 have early (j:ℕ) (h:j< 3412):q*j≤ 11033417*q:=qe j (h.le.trans (by omega))
 have w (j:ℕ) (h:j< 4826):1048575*j≤ 5060013059:=by omega
 have hc:=highFit_sum6 4826 5060013060 1048575 (11033417*q+1) q
  (fun j hj=> (w j hj).trans (Nat.le_succ _)) (fun j hj=> (qe j (by omega)).trans (Nat.le_succ _))
 have ho:=highFit_sum6 3412 3412 1 (11033417*q+1) q
  (by intro j hj;simpa using hj.le) (fun j hj=> (early j hj).trans (Nat.le_succ _))
 have cols (j:ℕ) (hj:j∈Finset.range 4826):
   (5060013060-1048575*j)*(11033417*q+1-q*j)=(5060013059-1048575*j+1)*(11033417*q-q*j+1):=by
  have h:=Finset.mem_range.mp hj
  have hh:=w j h
  have qq:=qe j (by omega)
  rw[show 5060013060-1048575*j=5060013059-1048575*j+1 by omega,
    show 11033417*q+1-q*j=11033417*q-q*j+1 by omega]
 have orders (j:ℕ) (hj:j∈Finset.range 3412):
   (3412-1*j)*(11033417*q+1-q*j)=(3412-j)*(11033417*q-q*j+1):=by
  have e:=early j (Finset.mem_range.mp hj)
  rw[one_mul,show 11033417*q+1-q*j=11033417*q-q*j+1 by omega]
 rw[Finset.sum_congr rfl cols] at hc
 rw[Finset.sum_congr rfl orders] at ho
 apply (Int.ofNat_lt).mp
 rw[Nat.cast_mul]
 generalize (↑(∑ j∈Finset.range 4826,(5060013059-1048575*j+1)*(11033417*q-q*j+1)):ℤ)=v at hc ⊢
 generalize (↑(∑ j∈Finset.range 3412,(3412-j)*(11033417*q-q*j+1)):ℤ)=u at ho ⊢
 rcases hq with rfl|rfl<;>norm_num at hc ho ⊢<;>omega
theorem highFit_payment {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (pd: ∀ z∈S,(P z).natDegree≤ wY) (pa: ∀ z∈S,1483005≤(Az z).card)
  (fits: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i):
  FamilyPayment u₀ u₁ q S P Az (10000000000000000*q):=by
 classical
 have qw:q*4825≤ 11033417*q:=by omega
 have fee:Fintype.card (B6407GradedTailInterpolation.OrdRows (fun _:I=> 3412) q (11033417*q))+
   (∅ :Finset I).card*(∑ l:Fin 0,(0-l.val))*(2*(11033417*q+1)+0*(4825+1)) <
   Fintype.card (B6407GradedTailSource.Columns wY q 5060013059 (11033417*q) 4825):=by
  rw[show wY=1048575 from rfl]
  simpa only [Finset.card_empty,zero_mul,add_zero] using highFit_budget q hq
 let y:=B6407HybridP64.linePow u₀ u₁ q
 obtain ⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,_⟩:=
  B6407GradedTailInterpolation.interpolate (w:=wY) (q:=q) (W:=5060013059) (T:=11033417*q) (d:=4825) (s:=0) (H:=0)
   BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le _ _ _)
   (fun _=> 3412) (∅ :Finset I) (fun _=> 1)
   (by simp) (by simp) (by norm_num [wY]) qw (by norm_num) (by simp) fee
 have roots (z:K) (hz:z∈S):BCHKSSubstitutionVanish.triEval G z (P z)=0:=by
  refine B6407GradedTailRoot.capture BinaryIRSProfile.domain y G z (P z) 3412 0 5060013059
   (Az z) ∅ ∅ (by simp) (fun _=> 1) ?_ ?_ (by simp) (by simp) (Gspace z (P z) (pd z hz)) ?_
  ·intro i hi
   rw[show (y i).eval z=u₀ i+z^q*u₁ i from B6407HybridP64.eval_linePow ..]
   exact fits z hz i hi
  ·simpa only [ite_self,Nat.mul_zero,Nat.add_zero] using Gord
  ·simp only[zero_mul,add_zero]
   exact (by norm_num:5060013059< 3412*1483005).trans_le (Nat.mul_le_mul_left _ (pa z hz))
 have deficit (z:K) (hz:z∈S):
   (P64Caps.Weighted.weightedSupportDegree G wY:ℤ) -
    (∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (y i):ℤ)) +
    2*(1706:ℤ)*((Az z).card-(A:ℤ))≤18919539:=by
  have lo (i:I):3412≤ P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (y i):=
   (P64LineOrder.ordGE_iff Gn _ _ _).mp (Gord i)
  have hsum:((Az z).card:ℤ)*3412≤ ∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (y i):ℤ):=by
   calc
    ((Az z).card:ℤ)*3412 = ∑ _i∈Az z,(3412:ℤ):=by simp
    _≤ _:=Finset.sum_le_sum fun i _=>by exact_mod_cast lo i
  have hA:(A:ℤ)=1477460:=by decide
  omega
 have ticket:SliceTicket u₀ u₁ q S P Az (10000000000000000*q):=
  SliceTicket.lineOrder G 1706 4825 (11033417*q) 5060013059 18919539
   (highFitWitness q) (by rcases hq with rfl|rfl<;>decide +kernel) Gn Gd Gz Gwt roots deficit
 refine ⟨∅,1,fun _=> S,fun _=> 10000000000000000*q,fun _=> Finset.Subset.refl _,?_,fun _=> ticket,?_⟩
 ·exact fun z hz=> Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 ·rw[Fin.sum_univ_one,Finset.card_empty,zero_add]
open B6407NativePlace in
def Close47:Prop:=Separate49∧ScalarLaw51 ∧
 ∀ {u₀ u₁:I→ K} {q:ℕ},q=1∨q=2 → ∀ f:Model u₀ u₁ q,ResidualWindow f →
  ∀ (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
   (∀ z∈S,G_val f.WF f.k (Az z)<75501) →
  (∃nn:ℕ,∀ z∈S,∀ d:NativeAt f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn) →
  (∀z∈S,BadOn6407 u₀ u₁ (Az z)) →
  ∀ W:Finset K,W ⊆ S→10000000000000000≤ W.card →
  ∀ cap:ℕ,(((∀ z∈W,Labels47 f P Az (@GTame47) z)∧cap=5929000000000000000) ∨
   ((∀ z∈W,Labels47 f P Az (@AbInput47) z)∧cap=5929000000000000000)) →
  FamilyPayment u₀ u₁ q W P Az (cap*q)
end
section
def JetLabel47:Prop:=
 ∀ {u₀ u₁:I→ K} {q:ℕ},q=1∨q=2 → ∀ f:Model u₀ u₁ q,
  ResidualWindow f→B6407SmallGateOrdinary.Geometry f→B6407SmallGateOrdinary.DerivativeGate f →
  (f.WF-5242874+2*(B6407GateOrdinary.count f.k 0+B6407GateOrdinary.count f.k 1)≤510260) →
  ∀ (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
   (∀ z∈S,G_val f.WF f.k (Az z)<75501) →
  (429000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 →
    ∀ z∈S,G_val f.WF f.k (Az z)+(((Az z).card-1477460:ℕ):ℤ)<((if 540000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 then (36000-((min 8300 (3*((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-540000)/10):ℕ):ℤ)-(B6407GateOrdinary.count f.k 3:ℤ)/204) else (54600-(B6407GateOrdinary.count f.k 3:ℤ)/40-((min 17300 (((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-429000)/5):ℕ):ℤ)))-(B6407GateOrdinary.count f.k 3:ℤ)/3)) →
   (∀ z∈S,2*(f.WF:ℤ)-6*wY+2< B6407Density.density f.k (Az z)) →
   ∀ z∈S,∀ d:NativeAt f z (P z) (Az z),LowRepresentative d →
    ∀ s:KerD45Syzygy d.D,
     (d.D.gj 1≠0 → ∃ p qWr r:K[X],qWr≠0 ∧
      p^2=(d.D.gj 2*d.D.gj 0).derivative∧qWr^2=(d.D.gj 2*d.D.gj 1).derivative ∧
      r^2=(d.D.gj 1*d.D.gj 0).derivative) →
     ∀ den:K[X][X],IsReduced ((f.F.coeff 1).coeff 4) den →
     (∀ z∈S,∀ d:NativeAt f z (P z) (Az z),
      (denominator (d.D.gj 2)).natDegree=den.natDegree) →
     CubicJetsStable f z→MiddleStable f z →
     FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
      GTame47 s∨B6407NativePlace.AbInput47 s
def JetStabilizedPricing:Prop:=JetLabel47∧Close47
private theorem widen {u₀ u₁:I→ K} {q:ℕ} {S E:Finset K}
  {P:K→ K[X]} {Az:K→ Finset I} {cap total:ℕ}
  (p:FamilyPayment u₀ u₁ q (S\E) P Az cap)
  (r:E.card+cap≤ total):FamilyPayment u₀ u₁ q S P Az total:=by
 classical
 obtain ⟨E',n,parts,cost,sub,cov,price,num⟩:=p
 refine ⟨E∪E',n,parts,cost,fun i=> (sub i).trans Finset.sdiff_subset,?_,price,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
  ·rcases Finset.mem_union.mp (cov (Finset.mem_sdiff.mpr ⟨hz,he⟩)) with h|h
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
   ·exact Finset.mem_union_right _ h
 ·have h:=Finset.card_union_le E E'
  omega
open B6407NativePlace in
theorem mergeJet47 (core:JetStabilizedPricing)
  {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2) (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<75501)
  (stable49:(∃nn:ℕ,∀ z∈S,∀ d:NativeAt f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn))
  (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z))
  (W:Finset K) (sub:W ⊆ S)
  (highPay:FamilyPayment u₀ u₁ q (S \ W) P Az (10000000000000000*q))
  (each: ∀ z∈W,
   FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
   Labels47 f P Az (@GTame47) z∨Labels47 f P Az (@AbInput47) z):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 classical
 by_contra notpaid
 let V:=W.filter (Labels47 f P Az (@GTame47))
 have sw:V ⊆ W:=Finset.filter_subset _ _
 have val (J:Finset K) (inc:J ⊆ W) (cap:ℕ)
   (cases:((∀z∈J,Labels47 f P Az (@GTame47) z)∧cap=5929000000000000000) ∨
    ((∀z∈J,Labels47 f P Az (@AbInput47) z)∧cap=5929000000000000000)):
   FamilyPayment u₀ u₁ q J P Az (cap*q):=by
  by_cases large:10000000000000000≤ J.card
  ·exact core.2.2.2 hq f window S P Az native gap stable49 bad J (inc.trans sub) large cap cases
  apply small_payment47
  rcases cases with ⟨_,rfl⟩|⟨_,rfl⟩<;>omega
 have b:=val V sw 5929000000000000000 (.inl ⟨fun _ hz=> (Finset.mem_filter.mp hz).2,rfl⟩)
 have size:=Finset.card_sdiff_add_card_eq_card sw
 have av: ∀ z∈W \ V,Labels47 f P Az (@AbInput47) z:=by
  intro z hz
  obtain ⟨inc,exc⟩:=Finset.mem_sdiff.mp hz
  exact ((each z inc).resolve_left notpaid).resolve_left
   (fun p=> exc (Finset.mem_filter.mpr ⟨inc,p⟩))
 have c:=val (W \ V) Finset.sdiff_subset 5929000000000000000 (.inr ⟨av,rfl⟩)
 apply notpaid
 have payW:FamilyPayment u₀ u₁ q W P Az (5929000000000000000*q+1000*q):=by
  by_cases large:1000≤ V.card
  ·have gs: ∀z∈V,Labels47 f P Az (@GTame47) z:=fun _ hz=> (Finset.mem_filter.mp hz).2
   have empty:W \ V = ∅ :=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun z hz=> core.2.1 hq f window P Az V large gs z (av z hz)
   exact combine47 sw b (small_payment47 (by rw[empty,Finset.card_empty];omega))
  ·rw[Nat.add_comm]
   exact combine47 sw (small_payment47 (by omega)) c
 apply widen (E:=∅) (cap:=5929000000000000000*q+1000*q+10000000000000000*q)
 ·rw[Finset.sdiff_empty]
  exact combine47 sub payW highPay
 ·rw[Finset.card_empty]
  unfold escapeReserve denominatorReserve
  omega
open B6407NativePlace in
theorem labelOr47 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {P:K→ K[X]} {Az:K→ Finset I} {z:K} (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) {p:Prop} (hyp:p∨GTame47 s∨AbInput47 s):
  p∨Labels47 f P Az (@GTame47) z∨Labels47 f P Az (@AbInput47) z:=by
 rcases hyp with h|h|h
 ·exact .inl h
 ·exact .inr (.inl ⟨d,s,h⟩)
 ·exact .inr (.inr ⟨d,s,h⟩)
theorem dense_after_gates_6430 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (gap:G_val f.WF f.k Az<75501):
  2*(f.WF:ℤ)-6*wY+2< B6407Density.density f.k Az:=by
 have cap (i:I):f.k i≤3:=
  BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have counts:=B6407GateOrdinary.same_counts d cap
 have a3:=B6407GateOrdinary.forced_a3 d cap
 unfold B6407SmallGateOrdinary.DerivativeGate at deriv
 rw[←d.weight,←counts.1,←counts.2.1] at deriv
 rw[←d.fitSet,←d.weight,←d.orders,gap_native] at gap
 rw[←d.fitSet,←d.weight,←d.orders]
 have de:B6407Density.density d.D.k d.D.Az =
   (d.D.a1:ℤ)+2*d.D.a2+4*d.D.a3+d.D.n2+2*d.D.n3:=by
  have one (i:I):min (d.D.k i) 3=1↔d.D.k i=1:=by omega
  have two (i:I):min (d.D.k i) 3=2↔d.D.k i=2:=by omega
  have three (i:I):min (d.D.k i) 3=3↔3≤ d.D.k i:=by omega
  unfold B6407Density.density BinaryLargeGap.fittedCount B6402OrderProfile.count
   KerD45Data.a1 KerD45Data.a2 KerD45Data.a3 KerD45Data.n2 KerD45Data.n3
  simp only[one,two,three]
 rw[de]
 have ns:=d.D.n_sum_eq_N
 have az:=d.D.a_sum_eq_card
 have many:=d.D.hAz_card
 change 1477460≤ d.D.Az.card at many
 change d.D.n0+d.D.n1+d.D.n2+d.D.n3=2097152 at ns
 push_cast at gap
 norm_num[wY]
 omega
theorem native_small_payment_6430 (core:JetStabilizedPricing)
  {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (lower:5242874≤ f.WF) (upper:f.WF<5872020)
  (seed:wYZ q f.F≤1902) (height:B6402MixedDegree.mixed q f.F≤42*q)
  (charge:B6407LabelAlphabet.charge f<255600)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (gap44: ∀ z∈S,G_val f.WF f.k (Az z)<(if BLarge0X42.shortBand f.WF f.k then 75501 else 83501))
  (gap49:429000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 →
   ∀ z∈S,G_val f.WF f.k (Az z)+(((Az z).card-1477460:ℕ):ℤ)<((if 540000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 then (36000-((min 8300 (3*((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-540000)/10):ℕ):ℤ)-(B6407GateOrdinary.count f.k 3:ℤ)/204) else (54600-(B6407GateOrdinary.count f.k 3:ℤ)/40-((min 17300 (((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-429000)/5):ℕ):ℤ)))-(B6407GateOrdinary.count f.k 3:ℤ)/3)):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 classical
 rcases gates_or_payment_6430 hq f lower upper seed height charge S P Az native gap44 with paid|⟨gap,window,geometry,derivativeGate,plane⟩
 ·exact paid
 have dense (z:K) (hz:z∈S):=dense_after_gates_6430 (Classical.choice (native z hz)) derivativeGate (gap z hz)
 let D (z:K) (hz:z∈S):=Classical.choice (native z hz)
 have pd (z:K) (hz:z∈S):(P z).natDegree≤ wY:=by
  rw[←(D z hz).message]
  exact (D z hz).D.hPdeg
 have agree (z:K) (hz:z∈S) (i:I) (hi:i∈Az z):
   (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
  rw[←(D z hz).message,←(D z hz).received i]
  apply ((D z hz).fullFits i).mp
  rwa [(D z hz).fitSet]
 obtain ⟨EE,escapeLoss,avoids⟩:=remove_escapes_of_low_gap hq f window.seed window.upper S P Az D geometry.determinant gap pd agree bad
 have WFhi:f.WF≤5651500:=window.weightCap
 have hht106:B6402MixedDegree.mixed q f.F<106*q:=window.height.trans_lt (by omega)
 obtain ⟨den,ED,red,denLoss,stays⟩:=stable_denominator_small f WFhi hht106
 obtain ⟨EJ,jetLoss,cleanJet⟩:=stable_cubic_jets f hht106.le
 obtain ⟨EM,midLoss,cleanMid⟩:=stable_middle f hht106.le
 let E:=EE∪(ED∪(EJ∪EM))
 have loss:E.card≤ escapeReserve q+denominatorReserve q:=by
  have card:=(Finset.card_union_le EE (ED∪(EJ∪EM))).trans
   (Nat.add_le_add_left ((Finset.card_union_le ED (EJ∪EM)).trans
    (Nat.add_le_add_left (Finset.card_union_le EJ EM) ED.card)) EE.card)
  change E.card≤_ at card
  unfold escapeReserve denominatorReserve at *
  omega
 let U:=S\E
 have back (z:K) (h:z∈U):z∈S:=(Finset.mem_sdiff.mp h).1
 have room:escapeReserve q+denominatorReserve q≤5940000000000000000*q-500000000*q:=by
  unfold escapeReserve denominatorReserve
  omega
 apply widen (E:=E) (cap:=5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q)
 ·let W:=U.filter fun z=> (Az z).card<1483005
  have sw:W ⊆ U:=Finset.filter_subset _ _
  apply mergeJet47 core hq f window U P Az (fun z hz=> native z (back z hz))
   (fun z hz=> gap z (back z hz))
   ⟨den.natDegree,fun z hz d=> stays z
     (fun he=> (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d⟩
   (fun z hz=>bad z (back z hz)) W sw
  ·have all (z:K) (hz:z∈ U \ W):1483005≤(Az z).card:=by
    obtain ⟨inc,exc⟩:=Finset.mem_sdiff.mp hz
    exact Nat.le_of_not_gt (fun lt=> exc (Finset.mem_filter.mpr ⟨inc,lt⟩))
   exact highFit_payment hq (U \ W) P Az
    (fun z hz=> pd z (back z (Finset.mem_sdiff.mp hz).1)) all
    (fun z hz=> agree z (back z (Finset.mem_sdiff.mp hz).1))
  ·intro z hzW
   obtain ⟨h,sz⟩:=Finset.mem_filter.mp hzW
   have zS:=back z h
   let r:=D z zS
   have rLow:=make_low_representative window r sz (gap z zS) (dense z zS)
   have dt:3*r.D.W_F-8*wY+1<2*(∑ i:I,KerD45Data.detOrd (r.D.k i)):=by
    rw[r.weight,r.orders]
    exact geometry.determinant
   have ft:2*r.D.W_F-6*wY+2<∑ i∈r.D.Az,2*r.D.k i:=
    fit_load_of_low_gap r.D (r.weight.symm ▸ window.upper)
     (by rw[r.weight,r.orders,r.fitSet];exact gap z zS)
   obtain ⟨s⟩:=(native_plane_or_escape r.D dt ft).resolve_left
    (avoids z zS (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ he)))
   have cap (i:I):f.k i≤3:=r.orders ▸ rLow.orderCap i
   have cs:=B6407GateOrdinary.same_counts r cap
   have affineLoad:r.D.W_F+1-5*wY+2*(r.D.n0+r.D.n1)<510261:=by
    rw[r.weight,cs.1,cs.2.1]
    have pl:=geometry.plane
    norm_num[wY]
    omega
   apply labelOr47 r s
   exact core.1 hq f window geometry derivativeGate plane U P Az (fun z hz=> native z (back z hz))
    (fun z hz=> gap z (back z hz))
    (fun wide z hz=> gap49 wide z (back z hz))
    (fun z hz=> dense z (back z hz)) z h r rLow s
    (fun bn=> B6407NativePlace.native_wronskian_square_roots bn affineLoad)
    den red (fun z hz d=> stays z
     (fun he=> (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d)
    (cleanJet z (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ he)))))
    (cleanMid z (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ he)))))
 ·unfold escapeReserve denominatorReserve at *
  omega
end
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end Batch68NativeJetProtocol6407
