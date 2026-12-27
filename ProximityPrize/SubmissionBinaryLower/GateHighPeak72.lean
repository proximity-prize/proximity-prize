import ProximityPrize.SubmissionBinaryLower.GateShort41
set_option Elab.async false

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
private theorem fixed_tests_sum48b {R:Type} [Fintype R] (m s b J T:ℕ)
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
namespace HighPeak72
private theorem g2_src_early:
  affineMoments 1048575 3844 22569 3845 =
   ![7393935,18948190760,0,19868589652071620,57286111114335498365,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_full:
  affineMoments 1048575 3844 22569 22569 =
   ![79378353,969610411758,0,1016709089698991838,15427290861442946809293,0,0,0]:=by
 apply extendPairReceipt 1048575 3844 22569 3845 9362 0 3844 0 3845 0 0 (by decide) _ _ g2_src_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_moments:
  moments 1048575 3844 22569 =
   (79378353,969610411758,1016709089698991838,15427290861442946809293):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_early:
  affineMoments 1048575 3843 22564 3844 =
   ![7390090,18933410580,0,19853091532218210,57226536341618990325,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_full:
  affineMoments 1048575 3843 22564 22564 =
   ![79340410,968929465380,0,1015995066459573570,15413031544168314259845,0,0,0]:=by
 apply extendPairReceipt 1048575 3843 22564 3844 9360 0 3843 0 3844 0 0 (by decide) _ _ g2_cof_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_moments:
  moments 1048575 3843 22564 =
   (79340410,968929465380,1015995066459573570,15413031544168314259845):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
private theorem g2_loc_m_s:
  rankKerD 7468 3844=168717925664∧localMoment 7468 3844=1076632333018297:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_m_sm1:
  rankKerD 7468 3843=168683467918∧localMoment 7468 3843=1076345179659085:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_mm1_sm1:
  rankKerD 7467 3843=168633447648∧localMoment 7467 3843=1075916517817867:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_mm2_sm1:
  rankKerD 7466 3843=168583435065∧localMoment 7466 3843=1075487970774307:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_reg_s:
  rankKerD 7975 3844=195074000240∧localMoment 7975 3844=1309143690911995:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_reg_sm1:
  rankKerD 7973 3843=194925833823∧localMoment 7973 3843=1307818492038135:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3_s:
  rankKerD 9358 3844=277017404399∧localMoment 9358 3844=2109541199263567:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3_sm1:
  rankKerD 9355 3843=276764785744∧localMoment 9355 3843=2106966493958411:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1170,10277319869,250,125,428360,12138687076,(if q=1 then 22413909793 else 38759601196),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 7468 37947 40145904143 309442000 q (488915758*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
noncomputable def gate2Weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 14936*A6430+1014*(regular f).card+0*236880+3780*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def gate2Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 7468
 else if f.k i=1 then 7468
 else if f.k i=2 then (if i∈regular f then 7975 else 7468)
 else 9358
noncomputable def gate2Miss {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 507 else 0
def gate2LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3844:ℤ)*(T+1)-q*localMoment m 3844 -
  ((rankKerD (m-k) 3843:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3843)
def gate2GroupedCost (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*gate2LocalCost q T H 7468 0 +
 (n₁:ℤ)*gate2LocalCost q T H 7468 1 +
 (nₑ:ℤ)*gate2LocalCost q T H 7468 2 +
 (nᵣ:ℤ)*gate2LocalCost q T H 7975 2 +
 (n₃:ℤ)*gate2LocalCost q T H 9358 3
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=488754310*q
 ((W+1)*(((T:ℤ)+1)*79378353-q*969610411758) -
  (((T:ℤ)+1)*1016709089698991838-q*15427290861442946809293)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*79340410-q*968929465380) -
  (((T:ℤ)-H+1)*1015995066459573570-q*15413031544168314259845)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 7975 3844 507 22568:ℤ)*((T:ℤ)+3844*H+1))
def gate2EncodedMargin (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -12255542237629115182010+38776998494542130*t+97781590679356562*n₀+48887202803271058*n₁ -45371215496725848*n₃+328806367552*nₑ
  else
   -12255734469054868344050+38776995162244910*t+97782211804747070*n₀+48887828130364246*n₁ -45367077118541124*n₃+958334517712*nₑ
 else
  if upper=false then
   -24511084450186719090466+77553996909743850*t+195563181158647418*n₀+97774405506516950*n₁ -90742430900620124*n₃+657612735104*nₑ
  else
   -24511468913038225414546+77553990245149410*t+195564423409428434*n₀+97775656160703326*n₁ -90734154144250676*n₃+1916669035424*nₑ
theorem gate2_exact_endpoint (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  gate2ExactMargin q (14936*A6430-1+1014*(nᵣ:ℤ)+0*(236880-t)+3780*(n₃:ℤ))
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
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃≤t) (hv:n₃≤90698) (hfail: ¬Gate2Pass q t n₀ n₁ n₃ nₑ):
  1000*t+1240*(2*n₀+n₁)≤316060000+1170*n₃:=by
 unfold Gate2Pass at hfail
 push Not at hfail
 by_cases h0:0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
 ·have h1:=hfail h0
  rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
 ·have h1:gate2EncodedMargin q false t n₀ n₁ n₃ nₑ≤0:=le_of_not_gt h0
  rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
def Gate2Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤37944 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤488915758*q) ∧
  weightedSupportDegree Q wY≤40145904143 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7468:ℤ)*((Az z).card-(A6430:ℤ))≤309442000)
private theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*22568≤W) (r:q*22568≤T+1):
  (linearDimension 1048575 W 3844 q T 22568 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*79378353-q*969610411758) -
    (((T:ℤ)+1)*1016709089698991838-q*15427290861442946809293):=by
 have ss:=dimension_eq_moments 1048575 W 3844 q T 22568 1 (by decide) (by decide) h r
 dsimp only at ss;rw[g2_src_moments] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*22563≤W-WF) (r:q*22563≤T-H+1):
  (linearDimension 1048575 (W-WF) 3843 q (T-H) 22563 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*79340410-q*968929465380) -
    (((T:ℤ)-H+1)*1015995066459573570-q*15413031544168314259845):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 3843 q (T-H) 22563 2 (by decide) (by decide) h r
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
    (if i∈s0 then gate2LocalCost q T H 7468 0 else 0) +
    (if i∈s1 then gate2LocalCost q T H 7468 1 else 0) +
    (if i∈s2e then gate2LocalCost q T H 7468 2 else 0) +
    (if i∈s2r then gate2LocalCost q T H 7975 2 else 0) +
    (if i∈s3 then gate2LocalCost q T H 9358 3 else 0):=by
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
  (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5664000)
  (Az:Finset I) (many:A6430≤Az.card) (forced:three f ⊆ Az)
  (gapLo:0≤G_val f.WF f.k Az):
  gate2Weight f < ∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:=by
 have hsite (i:I):
   (if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i) =
    (if i∈Az then 14936 else 0)+(if i∈regular f then 1014 else 0) +
    (if i∈three f then 3780 else 0):=by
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
   14936*(Az.card:ℤ)+1014*((regular f).card:ℤ)+3780*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(gate2Weight f:ℤ) =
   14936*A6430-1+1014*((regular f).card:ℤ)+3780*((three f).card:ℤ):=by
  unfold gate2Weight A6430;omega
 apply Int.ofNat_lt.mp;rw[hsum,hW]
 have hA:(1477060:ℤ)≤(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(A6430:ℤ)=1477060:=rfl
 rw[hA6430];omega
private theorem gate2_rooms_aux (wf nr n₃:ℕ) (hwfLo:5242874≤wf) (hwfHi:wf≤5664000)
  (hnr:2097152-243900-272093≤nr):
  let W:=14936*1477060+1014*nr+0*236880+3780*n₃-0*(wf-5242874)-1
  1048575*22568≤W∧1048575*22563≤W-wf∧wf≤W:=by
 dsimp only;omega
private theorem gate2_wmax_aux (wf nr n₃ Wq:ℕ) (hwfLo:5242874≤wf) (hwfHi:wf≤5664000)
  (hn₃:n₃≤90698)
  (hwt:Wq+1014*nr ≤
   (14936*1477060+1014*nr+0*236880+3780*n₃-0*(wf-5242874)-1) +
    3844*(wf-1048574)):
  Wq≤40145904143:=by
 omega
theorem gate2_either_cert_or_plane {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5664000)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (h3:count f.k 3≤f.WF-5242874)
  (pCap:count f.k 0+count f.k 1≤243900+2*count f.k 3)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤272093)
  (vCap:(three f).card≤90698)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A6430≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0≤G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)≤80500):
  Gate2Certificate u₀ u₁ q S P Az ∨
   (1000*(f.WF-5242874)+1240*(2*count f.k 0+count f.k 1)≤316060000+1170*count f.k 3):=by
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
  let T:=488754310*q
  let W:=gate2Weight f
  have hWint:(W:ℤ) =
    14936*A6430-1+1014*((regular f).card:ℤ) +
    0*(236880-((f.WF-5242874:ℕ):ℤ))+3780*(count f.k 3:ℤ):=by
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
  have hEvCap':exc2.card+3*count f.k 3≤272093:=by rw[← h3eq];exact evCap
  have hRegLo:2097152-243900-272093≤(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=gate2_rooms_aux f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*22568≤T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*22563≤T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    gate2LocalCost q T H (gate2Depth f i) (f.k i) =
     (Fintype.card (Seeds (gate2Depth f i) 3844 q T):ℤ) -
      Fintype.card (Seeds (gate2Depth f i-f.k i) 3843 q (T-H)):=by
   have hd:gate2Depth f i≤9358:=by unfold gate2Depth;split_ifs<;>omega
   have hr1:q*(3844+2*gate2Depth f i)≤T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(3843+2*(gate2Depth f i-f.k i))≤T-H+1:=by
    have:=Nat.sub_le (gate2Depth f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=seeds_exact (gate2Depth f i) 3844 q T hr1
   have b:=seeds_exact (gate2Depth f i-f.k i) 3843 q (T-H) hr2
   unfold gate2LocalCost;zify [hT] at a b;linarith only[a,b]
  have hlow:=(linearDimension_bounds wY W 3844 q T 22568 (by decide) hsr).1
  have hhigh:=(linearDimension_bounds wY (W-f.WF) 3843 q (T-H) 22563 (by decide) hcr).2
  have hse:=gate2_src_linear_eq W q T hsr hrt
  have hce:=gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):gate2Depth f r.val=7975:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[gate2Depth,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 3844 507 22568 (T+3844*H))) =
     (regular f).card*(feeRows 7975 3844 507 22568*(T+3844*H+1)):=by
   exact fixed_tests_sum48b 7975 3844 507 22568 (T+3844*H) (by decide)
    (by decide) _ (fun r:R=> gate2Depth f r.val) hRcard hRdepth
  have hsurp:
    (∑ i:I,Fintype.card (Seeds (gate2Depth f i) 3844 q T)) +
     (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 3844 507 22568 (T+3844*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 3843 q (T-mixed q f.F) (22568-5)) <
    Fintype.card (TotalSlots wY W 3844 q T 22568) +
     (∑ i:I,Fintype.card (Seeds (gate2Depth f i-f.k i) 3843 q (T-H))):=by
   rw[hTestsSum,f.fw]
   have hlin:
     (linearDimension wY (W-f.WF) 3843 q (T-H) 22563 2:ℤ) +
      2*((∑ i:I,gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 7975 3844 507 22568:ℤ)*((T:ℤ)+3844*H+1)) <
     (linearDimension wY W 3844 q T 22568 1:ℤ):=by
    rw[gate2_local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 3843 q (T-H) 22563 2:ℤ)+_ <
     (linearDimension 1048575 W 3844 q T 22568 1:ℤ)
    rw[hse,hce]
    unfold gate2ExactMargin at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 7975 3844 507 22568*(T+3844*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 7975 3844 507 22568:ℤ)*((T:ℤ)+3844*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 3843 q (T-H) 22563):ℤ)≤
     (linearDimension wY (W-f.WF) 3843 q (T-H) 22563 2:ℤ):=by exact_mod_cast hhigh
   have h2:(linearDimension wY W 3844 q T 22568 1:ℤ)≤
     2*(Fintype.card (TotalSlots wY W 3844 q T 22568):ℤ):=by exact_mod_cast hlow
   zify at *; linarith only[hlin,hcast,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=generic_regular_capture_cleared_6430
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3844) (q:=q) (T:=T) (H:=H) (J:=22568)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
   (Subtype.val:R→I) (fun _=> 507) (regular f) 507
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
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤488915758*q:=by
   intro j a
   have:T+3844*H≤488915758*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:weightedSupportDegree Q wY≤40145904143:=by
   have h1:weightedSupportDegree Q wY+1014*(regular f).card ≤
     W+3844*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i)
    (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7468:ℤ)*((Az z).card-(A6430:ℤ))≤309442000:=by
   intro z hz
   have hsite (i:I):
     (14936:ℤ)+3844*B6402ResidualGap.charge (f.k i) +
      (if i∈three f then (3780:ℤ) else 0) ≤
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
   have hintW:(weightedSupportDegree Q wY:ℤ)+1014*((regular f).card:ℤ) ≤
     (14936*A6430-1+1014*((regular f).card:ℤ) +
      0*(236880-((f.WF-5242874:ℕ):ℤ))+3780*((three f).card:ℤ)) +
     3844*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,← h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have hce:(∑ i∈Az z,B6402ResidualGap.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold B6402ResidualGap.charge;rw[min_eq_left (kcap i)]
   rw[hce] at hsumL
   push_cast at hsumL hgg ⊢
   change _≤(309442000:ℤ)
   dsimp only[A6430] at hintW ⊢
   linarith only[hintW,hsumL,hgg]
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact gate2_failure_bounds q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
end HighPeak72
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
