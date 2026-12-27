import ProximityPrize.SubmissionBinaryLower.GateShort41B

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
private theorem g2_src_prefix0:affineMoments 1048575 3920 22621 3921 = ![7689081,20094131680,0,21070194079290160,61951638141632892940,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_full:affineMoments 1048575 3920 22621 22621 = ![81002431,992998947530,0,1041233717683363910,15840220068645995439440,0,0,0]:=by
 apply extendPairReceipt 1048575 3920 22621 3921 9350 0 3920 0 3921 0 0 (by decide) _ _ g2_src_prefix0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_moments:
  moments 1048575 3920 22621 = (81002431,992998947530,1041233717683363910,15840220068645995439440):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_prefix0:affineMoments 1048575 3919 22616 3920 = ![7685160,20078761360,0,21054077153681320,61888459793246240140,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_full:affineMoments 1048575 3919 22616 22616 = ![80964132,992307527044,0,1040508711558953392,15825682928588204278744,0,0,0]:=by
 apply extendPairReceipt 1048575 3919 22616 3920 9348 0 3919 0 3920 0 0 (by decide) _ _ g2_cof_prefix0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_moments:
  moments 1048575 3919 22616 = (80964132,992307527044,1040508711558953392,15825682928588204278744):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
private theorem g2_loc_m_s:
  rankKerD 7531 3920=174546891106∧localMoment 7531 3920=1126261391253740:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_m_sm1:
  rankKerD 7531 3919=174512007894∧localMoment 7531 3919=1125966578102940:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_mm1_sm1:
  rankKerD 7530 3919=174460653625∧localMoment 7530 3919=1125522033038930:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_mm2_sm1:
  rankKerD 7529 3919=174409307195∧localMoment 7529 3919=1125077606030260:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_reg_s:
  rankKerD 7995 3920=199226328890∧localMoment 7995 3920=1345584776540620:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_reg_sm1:
  rankKerD 7993 3919=199076084739∧localMoment 7993 3919=1344232116933972:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3_s:
  rankKerD 9366 3920=282010820021∧localMoment 9366 3920=2157304097646530:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem g2_loc_3_sm1:
  rankKerD 9363 3919=281754929194∧localMoment 9363 3919=2154683973780332:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1186,10841157359,240,123,428442,12176389496,(if q=1 then 23015449703 else 39943830776),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 7531 38304 40654304599 310464000 q (487398809*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
noncomputable def gate2Weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 15062*A6430+928*(regular f).card+0*237120+3670*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def gate2Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 7531
 else if f.k i=1 then 7531
 else if f.k i=2 then (if i∈regular f then 7995 else 7531)
 else 9366
noncomputable def gate2Miss {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 464 else 0
def gate2LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3920:ℤ)*(T+1)-q*localMoment m 3920 -
  ((rankKerD (m-k) 3919:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3919)
def gate2GroupedCost (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*gate2LocalCost q T H 7531 0 +
 (n₁:ℤ)*gate2LocalCost q T H 7531 1 +
 (nₑ:ℤ)*gate2LocalCost q T H 7531 2 +
 (nᵣ:ℤ)*gate2LocalCost q T H 7995 2 +
 (n₃:ℤ)*gate2LocalCost q T H 9366 3
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=487234169*q
 ((W+1)*(((T:ℤ)+1)*81002431-q*992998947530) -
  (((T:ℤ)+1)*1041233717683363910-q*15840220068645995439440)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*80964132-q*992307527044) -
  (((T:ℤ)-H+1)*1040508711558953392-q*15825682928588204278744)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 7995 3920 464 22620:ℤ)*((T:ℤ)+3920*H+1))
def gate2EncodedMargin (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -12420302909796294053440+39447499347263396*t+100077105616668972*n₀+50034885442453532*n₁-46801370971526852*n₃+303889444672*nₑ
  else
   -12420346157784097300744+39447495946769852*t+100077696125238000*n₀+50035480264781156*n₁-46797309057040544*n₃+903024872416*nₑ
 else
  if upper=false then
   -24840605794104675045974+78894998613562660*t+200154211027936546*n₀+100069770782214204*n₁-93602741846997202*n₃+607778889344*nₑ
  else
   -24840692290080281540582+78894991812575572*t+200155392045074602*n₀+100070960426869452*n₁-93594618018024586*n₃+1806049744832*nₑ
theorem gate2_exact_endpoint (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  gate2ExactMargin q (15062*A6430-1+928*(nᵣ:ℤ)+0*(237120-t)+3670*(n₃:ℤ))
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
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃≤t) (hv:n₃≤89600) (hfail: ¬Gate2Pass q t n₀ n₁ n₃ nₑ):
  1000*t+1268*(2*n₀+n₁)≤314895000+1186*n₃:=by
 unfold Gate2Pass at hfail
 push Not at hfail
 by_cases h0:0<gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
 ·have h1:=hfail h0
  rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
 ·have h1:gate2EncodedMargin q false t n₀ n₁ n₃ nₑ≤0:=le_of_not_gt h0
  rcases hq with rfl | rfl<;>unfold gate2EncodedMargin at h1<;>omega
def Gate2Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤38304 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤487398809*q) ∧
  weightedSupportDegree Q wY≤40654304599 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7531:ℤ)*((Az z).card-(A6430:ℤ))≤310464000)
private theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*22620≤W) (r:q*22620≤T+1):
  (linearDimension 1048575 W 3920 q T 22620 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*81002431-q*992998947530) -
    (((T:ℤ)+1)*1041233717683363910-q*15840220068645995439440):=by
 have ss:=dimension_eq_moments 1048575 W 3920 q T 22620 1 (by decide) (by decide) h r
 dsimp only at ss;rw[g2_src_moments] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*22615≤W-WF) (r:q*22615≤T-H+1):
  (linearDimension 1048575 (W-WF) 3919 q (T-H) 22615 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*80964132-q*992307527044) -
    (((T:ℤ)-H+1)*1040508711558953392-q*15825682928588204278744):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 3919 q (T-H) 22615 2 (by decide) (by decide) h r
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
    (if i∈s0 then gate2LocalCost q T H 7531 0 else 0) +
    (if i∈s1 then gate2LocalCost q T H 7531 1 else 0) +
    (if i∈s2e then gate2LocalCost q T H 7531 2 else 0) +
    (if i∈s2r then gate2LocalCost q T H 7995 2 else 0) +
    (if i∈s3 then gate2LocalCost q T H 9366 3 else 0):=by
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
  (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5660000)
  (Az:Finset I) (many:A6430≤Az.card) (forced:three f ⊆ Az)
  (gapLo:0≤G_val f.WF f.k Az):
  gate2Weight f < ∑ i:I,if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i:=by
 have hsite (i:I):
   (if i∈Az then 2*gate2Depth f i else 2*gate2Miss f i) =
    (if i∈Az then 15062 else 0)+(if i∈regular f then 928 else 0) +
    (if i∈three f then 3670 else 0):=by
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
   15062*(Az.card:ℤ)+928*((regular f).card:ℤ)+3670*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(gate2Weight f:ℤ) =
   15062*A6430-1+928*((regular f).card:ℤ)+3670*((three f).card:ℤ):=by
  unfold gate2Weight A6430;omega
 apply Int.ofNat_lt.mp;rw[hsum,hW]
 have hA:(1477140:ℤ)≤(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(A6430:ℤ)=1477140:=rfl
 rw[hA6430];omega
private theorem gate2_rooms_aux (wf nr n₃:ℕ) (hwfLo:5242874≤wf) (hwfHi:wf≤5660000)
  (hnr:2097152-243000-268799≤nr):
  let W:=15062*1477140+928*nr+0*237120+3670*n₃-0*(wf-5242874)-1
  1048575*22620≤W∧1048575*22615≤W-wf∧wf≤W:=by
 dsimp only;omega
private theorem gate2_wmax_aux (wf nr n₃ Wq:ℕ) (hwfLo:5242874≤wf) (hwfHi:wf≤5660000)
  (hn₃:n₃≤89600)
  (hwt:Wq+928*nr ≤
   (15062*1477140+928*nr+0*237120+3670*n₃-0*(wf-5242874)-1) +
    3920*(wf-1048574)):
  Wq≤40654304599:=by
 omega
theorem gate2_either_cert_or_plane {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤f.WF) (wfHi:f.WF≤5660000)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (h3:count f.k 3≤f.WF-5242874)
  (pCap:count f.k 0+count f.k 1≤243000+2*count f.k 3)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤268799)
  (vCap:(three f).card≤89600)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A6430≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0≤G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)≤79200):
  Gate2Certificate u₀ u₁ q S P Az ∨
   (1000*(f.WF-5242874)+1268*(2*count f.k 0+count f.k 1)≤314895000+1186*count f.k 3):=by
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
  let T:=487234169*q
  let W:=gate2Weight f
  have hWint:(W:ℤ) =
    15062*A6430-1+928*((regular f).card:ℤ) +
    0*(237120-((f.WF-5242874:ℕ):ℤ))+3670*(count f.k 3:ℤ):=by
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
  have hEvCap':exc2.card+3*count f.k 3≤268799:=by rw[← h3eq];exact evCap
  have hRegLo:2097152-243000-268799≤(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=gate2_rooms_aux f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*22620≤T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*22615≤T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    gate2LocalCost q T H (gate2Depth f i) (f.k i) =
     (Fintype.card (Seeds (gate2Depth f i) 3920 q T):ℤ) -
      Fintype.card (Seeds (gate2Depth f i-f.k i) 3919 q (T-H)):=by
   have hd:gate2Depth f i≤9366:=by unfold gate2Depth;split_ifs<;>omega
   have hr1:q*(3920+2*gate2Depth f i)≤T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(3919+2*(gate2Depth f i-f.k i))≤T-H+1:=by
    have:=Nat.sub_le (gate2Depth f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=seeds_exact (gate2Depth f i) 3920 q T hr1
   have b:=seeds_exact (gate2Depth f i-f.k i) 3919 q (T-H) hr2
   unfold gate2LocalCost;zify [hT] at a b;linarith only[a,b]
  have hlow:=(linearDimension_bounds wY W 3920 q T 22620 (by decide) hsr).1
  have hhigh:=(linearDimension_bounds wY (W-f.WF) 3919 q (T-H) 22615 (by decide) hcr).2
  have hse:=gate2_src_linear_eq W q T hsr hrt
  have hce:=gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):gate2Depth f r.val=7995:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[gate2Depth,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 3920 464 22620 (T+3920*H))) =
     (regular f).card*(feeRows 7995 3920 464 22620*(T+3920*H+1)):=by
   exact fixed_tests_sum63 7995 3920 464 22620 (T+3920*H) (by decide)
    (by decide) _ (fun r:R=> gate2Depth f r.val) hRcard hRdepth
  have hsurp:
    (∑ i:I,Fintype.card (Seeds (gate2Depth f i) 3920 q T)) +
     (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 3920 464 22620 (T+3920*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 3919 q (T-mixed q f.F) (22620-5)) <
    Fintype.card (TotalSlots wY W 3920 q T 22620) +
     (∑ i:I,Fintype.card (Seeds (gate2Depth f i-f.k i) 3919 q (T-H))):=by
   rw[hTestsSum,f.fw]
   have hlin:
     (linearDimension wY (W-f.WF) 3919 q (T-H) 22615 2:ℤ) +
      2*((∑ i:I,gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 7995 3920 464 22620:ℤ)*((T:ℤ)+3920*H+1)) <
     (linearDimension wY W 3920 q T 22620 1:ℤ):=by
    rw[gate2_local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 3919 q (T-H) 22615 2:ℤ)+_ <
     (linearDimension 1048575 W 3920 q T 22620 1:ℤ)
    rw[hse,hce]
    unfold gate2ExactMargin at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 7995 3920 464 22620*(T+3920*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 7995 3920 464 22620:ℤ)*((T:ℤ)+3920*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 3919 q (T-H) 22615):ℤ)≤
     (linearDimension wY (W-f.WF) 3919 q (T-H) 22615 2:ℤ):=by exact_mod_cast hhigh
   have h2:(linearDimension wY W 3920 q T 22620 1:ℤ)≤
     2*(Fintype.card (TotalSlots wY W 3920 q T 22620):ℤ):=by exact_mod_cast hlow
   zify at *; linarith only[hlin,hcast,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=generic_regular_capture_cleared_6430
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3920) (q:=q) (T:=T) (H:=H) (J:=22620)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
   (Subtype.val:R→I) (fun _=> 464) (regular f) 464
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
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤487398809*q:=by
   intro j a
   have:T+3920*H≤487398809*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:weightedSupportDegree Q wY≤40654304599:=by
   have h1:weightedSupportDegree Q wY+928*(regular f).card ≤
     W+3920*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i)
    (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7531:ℤ)*((Az z).card-(A6430:ℤ))≤310464000:=by
   intro z hz
   have hsite (i:I):
     (15062:ℤ)+3920*B6402ResidualGap.charge (f.k i) +
      (if i∈three f then (3670:ℤ) else 0) ≤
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
   have hintW:(weightedSupportDegree Q wY:ℤ)+928*((regular f).card:ℤ) ≤
     (15062*A6430-1+928*((regular f).card:ℤ) +
      0*(237120-((f.WF-5242874:ℕ):ℤ))+3670*((three f).card:ℤ)) +
     3920*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,← h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have hce:(∑ i∈Az z,B6402ResidualGap.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold B6402ResidualGap.charge;rw[min_eq_left (kcap i)]
   rw[hce] at hsumL
   push_cast at hsumL hgg ⊢
   change _≤(310464000:ℤ)
   dsimp only[A6430] at hintW ⊢
   linarith only[hintW,hsumL,hgg]
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact gate2_failure_bounds q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
end Short63
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
