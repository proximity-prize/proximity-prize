import ProximityPrize.SubmissionBinaryLower.Ultra1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.BLarge0X42
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402PrimarySystem B6402SeedCoordinates B6402ExceptionalSystem
open B6401FactorBound (G_val)
open B6407HybridP64 (linePow)
open B6407TotalDegree B6407MixedGradedShear
open P64LineOrder BCHKSSubstitutionVanish
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem model_order_cap {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  f.k i≤3:=
 BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure Capture {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)) (E:Finset K):Prop where
 exceptions:E.card≤63000000*q
 nonzero:Q≠0
 degree:Q.natDegree≤16900
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree≤39072828*q
 spatial:weightedSupportDegree Q wY ≤
  sourceWeight (f.WF-5242874) (orderCount f.k 3)+1734*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 1734 ≤
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K),z∉E→∀ (P:K[X]) (Az:Finset I),P.natDegree≤ wY →
  evalContact (evalZContact f.F z) P=0 →
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
  1477620≤ Az.card→(∀ i,f.k i=3→i∈Az) →
  73501≤ G_val f.WF f.k Az→triEval Q z P=0
theorem capture {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤ f.WF) (hi:f.WF<5872020) (hl:5242874≤ f.WF) (band:shortBand f.WF f.k)
  (height:mixed q f.F≤42*q) (charge:B6407LabelAlphabet.charge f<248400)
  (profile:312061+2*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q E,Capture f Q E:=by
 let H:=mixed q f.F
 let T:=39000000*q
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have low:orderCount f.k 0+orderCount f.k 1≤350000:=by
  have short:=band.2
  change (B6407LabelAlphabet.exceptions f).card+3*orderCount f.k 3<248400 at charge
  omega
 obtain ⟨R,sub,size⟩:=BUltra1X42.choose_regular f charge low
 have reg (i:I) (hi:i∈R):f.k i=2:=(Finset.mem_filter.mp (sub hi)).2.1
 have excess:=Low35.slot_surplus q H f.WF hq height lo f.k (model_order_cap f) band.2 profile R size reg
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  BUltra1X42.regular_capture f R sub size depth 1734 181 9964 T
   (sourceWeight (f.WF-5242874) (orderCount f.k 3)) (by decide) hT (by decide) excess
 have hseed:T+1734*H≤39072828*q:=by
  calc
   T+1734*H≤T+1734*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1734 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,E,?_⟩
 constructor
 ·omega
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=>(seed j a).trans hseed
 ·exact spatial
 ·exact order
 ·intro z hz P Az pd van agree many forced gap
  exact root z hz P Az pd van agree (fit_load f.WF lo hi f.k (model_order_cap f) Az many forced gap)
end ProximityPrize.SubmissionBinaryLower.BLarge0X42
end
section
namespace ProximityPrize.SubmissionBinaryLower.BLarge0X42
open B6407IntFarkas (CapWitness)
def priceWitness (q:ℕ):CapWitness:=if q=1 then ⟨true,486,2272004146,500,288,428757,5006087033,7275994027,0,0⟩ else ⟨true,486,2272004146,500,288,428757,5006087033,12050026968,0,0⟩
theorem allowance_receipt (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 5957 16900 17750235415 127450733 q
   (39072828*q) (199900000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end ProximityPrize.SubmissionBinaryLower.BLarge0X42
end
section
namespace ProximityPrize.SubmissionBinaryLower.BLarge0X42
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407NativeLabelAssembly
open P64LineOrder BCHKSSubstitutionVanish
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem labels {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F≤42*q) (charge:B6407LabelAlphabet.charge f<248400)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (hl:5242874≤ f.WF) (hu:shortBand f.WF f.k)
  (narrow43:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<429000)
  (gap: ∀ z∈S,73501≤ G_val f.WF f.k (Az z)):
  S.card≤200000000000000000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree≤ wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have onF (z:K) (hz:z∈S):evalContact (evalZContact f.F z) (P z)=0:=by
   rw[← (d z hz).message,← (d z hz).contact]
   unfold B6407Table4Common.KerD45Data.F
   exact (d z hz).D.hFvan
  have many (z:K) (hz:z∈S):A≤(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[← (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[← (d z hz).fitSet]
   exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have hv:orderCount f.k 3≤82800:=by
   change (B6407LabelAlphabet.exceptions f).card+3*orderCount f.k 3<248400 at charge
   omega
  have cap:=model_order_cap f
  have profile:=profile_room f.WF lo f.k cap (Az z₀) (many z₀ hz₀) (forced z₀ hz₀) (gap z₀ hz₀)
  obtain ⟨Q,E,cert⟩:=capture hq f lo hi hl hu height charge profile
  have back (z:K) (hz:z∈S\E):z∈S:=(Finset.mem_sdiff.mp hz).1
  have van (z:K) (hm:z∈S\E):triEval Q z (P z)=0:=by
   have hz:=back z hm
   exact cert.roots z (Finset.mem_sdiff.mp hm).2 (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
    (weightedSupportDegree Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(5957:ℤ)*((Az z).card-(A:ℤ))≤127450733:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial
    (gap z hz) (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q (S\E) P Az (199900000000000000*q):=
   .lineOrder Q 5957 16900 (39072828*q) 17750235415 127450733 (priceWitness q)
    (allowance_receipt q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van (fun z hz=>defBound z (back z hz))
  have good:=ticket.card_le hq (fun z hz=>deg z (back z hz)) (fun z hz=>many z (back z hz))
   (fun z hz=>agree z (back z hz)) (fun z hz=>bad z (back z hz))
  have total:S.card≤(S\E).card+E.card:=Finset.card_le_card_sdiff_add_card
  have exc:=cert.exceptions
  omega
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.BLarge0X42
end
section
/-!
The large-gap interpolation certificate from the Astra 4 round-three analysis.
The moment calculations adapt the proof in `StrongFourthGates6430`.
-/
namespace ProximityPrize.SubmissionBinaryLower.BLarge1X42
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402PrimarySystem B6402LocalMoments B6402DimensionBudget
open B6407TotalDegree B6407GradedShear
open B6407HomogeneousShear (cut)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 5029 else if k=1 then 4269 else if k=2 then 3509 else 3778
def sourceWeight (t v:ℕ):ℕ:=10613183519+2058*v-760*t
noncomputable def orderCount (k:I→ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
theorem sourceWeight_cast (t v:ℕ) (ht:t≤629145):
  (sourceWeight t v:ℤ)=10613183519-760*(t:ℤ)+2058*(v:ℤ):=by
 unfold sourceWeight
 rw[Nat.cast_sub (by omega)]
 push_cast
 ring
private theorem moments_eq_affineMoments (w s n:ℕ):
  moments w s n =
   (affineMoments w s n n 0,affineMoments w s n n 1,
    affineMoments w s n n 3,affineMoments w s n n 4):=by
 have hterm: ∀ d∈Finset.range n,
   momentsAt w s d =
    (affineMomentAt w s n d 0,affineMomentAt w s n d 1,
     affineMomentAt w s n d 3,affineMomentAt w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have hcut:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,hcut]
  have hch:diagonalChargeSum w s n d=gradeCharge w s d:=by
   simp[diagonalChargeSum,diagonalIndexSum,gradeCharge,hcut,hdw,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,affineMomentAt,hdw,hch]
 have h1:(moments w s n).1=affineMoments w s n n 0:=by
  unfold moments affineMoments
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
  unfold moments affineMoments
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 ext<;>assumption
private theorem source_rank0:
  rankKerD 5029 1524=33309538415∧localMoment 5029 1524=129495346243355:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank1:
  rankKerD 4269 1524=23418689035∧localMoment 4269 1524=79299953487195:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank2:
  rankKerD 3509 1524=15288942055∧localMoment 3509 1524=44140853022235:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank3:
  rankKerD 3778 1524=17965090169∧localMoment 3778 1524=55034089536767:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank0:
  rankKerD 5029 1523=33290746215∧localMoment 5029 1523=129409958049395:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank1:
  rankKerD 4268 1523=23393958718∧localMoment 4268 1523=79191973898305:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank2:
  rankKerD 3507 1523=15261752908∧localMoment 3507 1523=44036459027447:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank3:
  rankKerD 3775 1523=17924366274∧localMoment 3775 1523=54867173372551:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 1524:ℤ)*((T:ℤ)+1)-q*localMoment (depth k) 1524 -
  ((rankKerD (depth k-k) 1523:ℤ)*((T:ℤ)-H+1) -
   q*localMoment (depth k-k) 1523)
private def groupedCost (q T H:ℕ) (n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private theorem grouped_cost (q T H:ℕ) (k:I→ℕ) (cap: ∀ i,k i≤3):
  (∑ i,localCost q T H (k i)) =
   groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=localCost q T H 2
 have term (i:I):
   localCost q T H (k i) =
   c+(if k i=0 then localCost q T H 0-c else 0) +
    (if k i=1 then localCost q T H 1-c else 0) +
    (if k i=3 then localCost q T H 3-c else 0):=by
  have hk:=cap i
  interval_cases k i<;>simp[c]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,groupedCost,c]
 rfl
namespace Low35
private theorem source_early:
  affineMoments 1048575 1524 9890 1525 =
   ![1163575,1182192200,0,1239616595018900,1417191672255357425,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_mid:
  affineMoments 1048575 1524 9890 9889 =
   ![13914493,73945307858,0,77537190883093418,514754219717044493633,0,0,0]:=by
 apply extendPairReceipt 1048575 1524 9890 1525 4182 0 1524 0 1525 0 0 (by decide) _ _ source_early
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem source_full:
  affineMoments 1048575 1524 9890 9890 =
   ![13916017,73960378694,0,77552993783791592,514910494602048736319,0,0,0]:=by
 rw[show (9890:ℕ)=9889+1 by decide,momentsNext,source_mid]
 decide +kernel
private theorem source_moments:
  moments 1048575 1524 9890 =
   (13916017,73960378694,77552993783791592,514910494602048736319):=by
 rw[moments_eq_affineMoments,source_full];rfl
private theorem cofactor_early:
  affineMoments 1048575 1523 9885 1524 =
   ![1162050,1179868100,0,1237179603023450,1413477696454291625,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactor_mid:
  affineMoments 1048575 1523 9885 9884 =
   ![13898510,73822269800,0,77408176269969730,513636847020436322285,0,0,0]:=by
 apply extendPairReceipt 1048575 1523 9885 1524 4180 0 1523 0 1524 0 0 (by decide) _ _ cofactor_early
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_full:
  affineMoments 1048575 1523 9885 9885 =
   ![13900033,73837323132,0,77423960816412627,513792861477477916233,0,0,0]:=by
 rw[show (9885:ℕ)=9884+1 by decide,momentsNext,cofactor_mid]
 decide +kernel
private theorem cofactor_moments:
  moments 1048575 1523 9885 =
   (13900033,73837323132,77423960816412627,513792861477477916233):=by
 rw[moments_eq_affineMoments,cofactor_full];rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*13916017-q*73960378694) -
  (((T:ℤ)+1)*77552993783791592-q*514910494602048736319)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*13900033-q*73837323132) -
  (((T:ℤ)-H+1)*77423960816412627-q*513792861477477916233)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=24000000*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private theorem endpoint_positive (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (tHigh:t≤320399) (lower:0≤ t) (gap:320061+2*v≤ t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   (10613183519-760*(t:ℤ)+2058*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hhigh:(t:ℤ)≤320399:=by exact_mod_cast tHigh
 have hl:(0:ℤ)≤(t:ℤ):=by exact_mod_cast lower
 have hg:320061+2*(v:ℤ)≤(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0≤(n₀:ℤ):=by positivity
 have hn₁:0≤(n₁:ℤ):=by positivity
 have hv:0≤(v:ℤ):=by positivity
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   source_rank0.1,source_rank0.2,source_rank1.1,source_rank1.2,source_rank2.1,
   source_rank2.2,source_rank3.1,source_rank3.2,cofactor_rank0.1,cofactor_rank0.2,
   cofactor_rank1.1,cofactor_rank1.2,cofactor_rank2.1,cofactor_rank2.2,
   cofactor_rank3.1,cofactor_rank3.2] <;>
  linarith only[hl,hhigh,hg,hn₀,hn₁,hv]
private theorem margin_positive (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (t n₀ n₁ v:ℕ) (ht:t≤629145) (tHigh:t≤320399) (lower:0≤ t) (gap:320061+2*v≤ t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,sourceWeight_cast t v ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using endpoint_positive q hq false t n₀ n₁ v tHigh lower gap
 have p1:0<M (42*q):=by
  simpa only [M,sourceWeight_cast t v ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   endpoint_positive q hq true t n₀ n₁ v tHigh lower gap
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin sourceDimension cofactorDimension groupedCost localCost
  push_cast
  ring
 have h₀:0≤42*(q:ℤ)-H:=by omega
 have h₁:0≤(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by omega
 have hR:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)∨0<42*(q:ℤ)-H by omega) with h | h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
 have hpM:0<(42*(q:ℤ))*M H:=by rw[eq];exact hR
 exact pos_of_mul_pos_right hpM hp.le
private theorem source_linear (W q T:ℕ) (hW:1048575*9889≤ W) (r:q*9889≤ T+1):
  (linearDimension 1048575 W 1524 q T 9889 1:ℤ)=sourceDimension q T W:=by
 have h:=dimension_eq_moments 1048575 W 1524 q T 9889 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[source_moments] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem cofactor_linear (W WF q T H:ℕ) (hWF:WF≤ W) (hT:H≤ T)
  (hW:1048575*9884≤ W-WF) (r:q*9884≤ T-H+1):
  (linearDimension 1048575 (W-WF) 1523 q (T-H) 9884 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=dimension_eq_moments 1048575 (W-WF) 1523 q (T-H) 9884 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[cofactor_moments] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
theorem slot_surplus (q H WF:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (lo:5242874≤ WF) (hl:5242874≤ WF) (hi:WF<5563274) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (gap:320061+2*orderCount k 3≤ WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3)
  let T:=24000000*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 1524 q T)) +
    Fintype.card (TotalSlots wY (W-WF) 1523 q (T-H) 9884) <
   Fintype.card (TotalSlots wY W 1524 q T 9889) +
    ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1523 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3)
 let T:=24000000*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 1524 q T)) +
   Fintype.card (TotalSlots wY (W-WF) 1523 q (T-H) 9884) <
  Fintype.card (TotalSlots wY W 1524 q T 9889) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1523 q (T-H))
 have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*9889≤ W:=by dsimp[W,sourceWeight];omega
 have hcW:1048575*9884≤ W-WF:=by dsimp[W,sourceWeight];omega
 have hWF:WF≤ W:=by omega
 have hsT:q*9889≤ T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*9884≤ T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   localCost q T H (k i) =
    (Fintype.card (Seeds (depth (k i)) 1524 q T):ℤ) -
     Fintype.card (Seeds (depth (k i)-k i) 1523 q (T-H)):=by
  have hd:depth (k i)≤5029:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have hrs:q*(1524+2*depth (k i))≤ T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(1523+2*(depth (k i)-k i))≤ T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=seeds_exact _ _ _ _ hrs
  have b:=seeds_exact _ _ _ _ hrc
  unfold localCost
  zify [hT] at a b
  linarith only[a,b]
 have low:=(linearDimension_bounds 1048575 W 1524 q T 9889 (by decide) hsW).1
 have high:=(linearDimension_bounds 1048575 (W-WF) 1523 q (T-H) 9884 (by decide) hcW).2
 have hp:=margin_positive q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
 have hlin:(linearDimension 1048575 (W-WF) 1523 q (T-H) 9884 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 1524 q T 9889 1:ℤ):=by
  rw[source_linear W q T hsW hsT,cofactor_linear W WF q T H hWF hT hcW hcT,
   grouped_cost q T H k cap]
  unfold margin at hp
  dsimp only[T]
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (depth (k i)) 1524 q T)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 1523 q (T-H) 9884) <
  Fintype.card (TotalSlots 1048575 W 1524 q T 9889) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1523 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.BLarge1X42
end
section
namespace ProximityPrize.SubmissionBinaryLower.BLarge1X42
open B6401Params (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401FactorBound (G_val)
open B6402ResidualGap (charge)
open B6407MixedGradedShear (resultantOrder)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private theorem sum_indicator (k:I→ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem third_filter (k:I→ℕ) (Az:Finset I) (forced: ∀ i,k i=3→i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=> ⟨forced i h,h⟩⟩
theorem gap_eq_charge (WF:ℕ) (k:I→ℕ) (Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have hsum:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤ k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤ k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem profile_room (WF:ℕ) (lo:5242874≤ WF) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1477620≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:81501≤ G_val WF k Az):
  320061+2*orderCount k 3≤ WF-5242874+4*orderCount k 0+2*orderCount k 1:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have hsum:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   sum_indicator,third_filter k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card≤ orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[gap_eq_charge,hsum] at gap
 omega
theorem profileUpper43 (WF:ℕ) (lo:5242874≤ WF) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1477620≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
  (narrow43:WF-5242874+4*orderCount k 0+2*orderCount k 1<429000):
  G_val WF k Az≤190439:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have hsum:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   sum_indicator,third_filter k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card≤ orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[gap_eq_charge,hsum]
 omega
theorem fit_load (WF:ℕ) (lo:5242874≤ WF) (hi:WF<5872020)
  (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1477620≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:81501≤ G_val WF k Az):
  sourceWeight (WF-5242874) (orderCount k 3) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   9298-760*charge (k i)+(if k i=3 then 2058 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   9298*(Az.card:ℤ)-760*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,sum_indicator,third_filter k Az forced,orderCount]
  ring
 have hW:=sourceWeight_cast (WF-5242874) (orderCount k 3) (by omega)
 rw[gap_eq_charge] at gap
 omega
theorem fit_order (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (forced: ∀ i,k i=3→i∈Az) (ord:I→ℕ)
  (hord: ∀ i,resultantOrder (depth (k i)) (k i) 1524≤ ord i):
  9298*(Az.card:ℤ)+764*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):9298+764*charge (k i)+(if k i=3 then 2058 else 0) ≤
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 1524:ℤ)≤(ord i:ℤ):=by
   exact_mod_cast hord i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
  sum_indicator,third_filter k Az forced] at h
 rw[orderCount,mul_comm 9298 (Az.card:ℤ),mul_comm 2058]
 exact h
theorem weight_cap (WF v W:ℕ) (hi:WF<5872020) (hv:v≤82800)
  (hW:W≤ sourceWeight (WF-5242874) v+1524*(WF-(wY-1))):
  W≤17656365899:=by
 change W≤ sourceWeight (WF-5242874) v+1524*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874≤ WF) (hi:WF<5872020)
  (k:I→ℕ) (Az:Finset I) (ord:I→ℕ)
  (hW:W≤ sourceWeight (WF-5242874) (orderCount k 3)+1524*(WF-(wY-1)))
  (bounded:G_val WF k Az≤190439)
  (hord:9298*(Az.card:ℤ)+764*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(4649:ℤ)*((Az.card:ℤ)-1477620) ≤
   207436155:=by
 have hg:=bounded
 rw[gap_eq_charge] at hg
 have hWs:=sourceWeight_cast (WF-5242874) (orderCount k 3) (by omega)
 change W≤_+1524*(WF-1048574) at hW
 omega
end ProximityPrize.SubmissionBinaryLower.BLarge1X42
end
section
namespace ProximityPrize.SubmissionBinaryLower.BLarge1X42
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402PrimarySystem B6402SeedCoordinates B6402ExceptionalSystem
open B6401FactorBound (G_val)
open B6407HybridP64 (linePow)
open B6407TotalDegree B6407MixedGradedShear
open P64LineOrder BCHKSSubstitutionVanish
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem model_order_cap {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  f.k i≤3:=
 BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure Capture {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree≤15985
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree≤24064008*q
 spatial:weightedSupportDegree Q wY ≤
  sourceWeight (f.WF-5242874) (orderCount f.k 3)+1524*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 1524 ≤
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree≤ wY →
  evalContact (evalZContact f.F z) P=0 →
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
  1477620≤ Az.card→(∀ i,f.k i=3→i∈Az) →
  81501≤ G_val f.WF f.k Az→triEval Q z P=0
theorem capture {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤ f.WF) (hi:f.WF<5872020) (hl:5242874≤ f.WF) (band:f.WF<5563274)
  (height:mixed q f.F≤42*q)
  (profile:320061+2*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=24000000*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3)
 let m:=fun i=> depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have excess:=Low35.slot_surplus q H f.WF hq height lo hl band f.k (model_order_cap f) profile
 change (∑ i,Fintype.card (Seeds (m i) 1524 q T)) +
   Fintype.card (TotalSlots wY (W-f.WF) 1523 q (T-H) 9884) <
  Fintype.card (TotalSlots wY W 1524 q T 9889) +
   ∑ i,Fintype.card (Seeds (m i-f.k i) 1523 q (T-H)) at excess
 have exRows:Fintype.card (ExceptionalRows Empty 1524 JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:
   Fintype.card (ExceptionalColumns Empty 1524 JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
   (∑ i,Fintype.card (Seeds (m i) 1524 q T)) +
    (∑ r:Empty,Fintype.card (B6402RegularSystem.Tests (m (r.elim:I))
     1524 (r.elim:ℕ) 9889 (T+1524*H))) +
    Fintype.card (ExceptionalRows Empty 1524 JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1523 q (T-mixed q f.F) 9884) <
   Fintype.card (TotalSlots wY W 1524 q T 9889) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) 1523 q (T-H))) +
    Fintype.card (ExceptionalColumns Empty 1524 JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  B6407MixedTotal.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=1524) (q:=q) (T:=T) (H:=H) (J:=9889) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
   f.k m (Empty.elim:Empty→I) (Empty.elim:Empty→I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
   (fun r=> r.elim) (fun r=> r.elim) surplus
 have resultDegree:=B6407MixedTotal.resultant_ordinate_cap f.F (source q T u) 1524 9889
  (f.degree 0) f.quartic.le total
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  cleared_from_solution
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1524) (q:=q) (T:=T) (H:=H)
   (J:=9889) (by decide) (by decide)
   BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (Empty.elim:Empty→I) (Empty.elim:Empty→I)
   ∅ 0 f.k m (fun _=> 0) Empty.elim Empty.elim Empty.elim
   (fun _ h=> (Finset.notMem_empty _ h).elim) (fun _ h=> (h rfl).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   (fun r=> r.elim) (fun r=> r.elim) u v proper resultDegree primary regular
   Empty.elim (fun r=> r.elim) (fun r=> r.elim)
 have he:E = ∅ :=by
  apply Finset.card_eq_zero.mp
  simpa only [Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using ecard
 have hseed:T+1524*H≤24064008*q:=by
  calc
   T+1524*H≤ T+1524*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1524 height) _
   _=_:=by unfold T;ring
 refine ⟨Q, ?_⟩
 constructor
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=> (seed j a).trans hseed
 ·simpa only [Nat.mul_zero,zero_mul,Nat.add_zero] using spatial
 ·intro i
  simpa only [Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 ·intro z P Az pd van agree many forced gap
  have load:=fit_load f.WF lo hi f.k (model_order_cap f) Az many forced gap
  apply root z (by simp[he]) P Az pd van agree
  simp only[Nat.mul_zero]
  rw[← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact load
end ProximityPrize.SubmissionBinaryLower.BLarge1X42
end
section
namespace ProximityPrize.SubmissionBinaryLower.BLarge1X42
open B6407IntFarkas (CapWitness)
def priceWitness (q:ℕ):CapWitness:=if q=1 then ⟨true,793,2259991659,500,201,428844,8134257666,10392152173,0,0⟩ else ⟨true,793,2259991659,500,201,428844,8134257666,16718257765,0,0⟩
theorem allowance_receipt (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 4649 15985 17656365899 207436155 q
   (24064008*q) (200000000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end ProximityPrize.SubmissionBinaryLower.BLarge1X42
end
section
namespace ProximityPrize.SubmissionBinaryLower.BLarge1X42
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407NativeLabelAssembly
open P64LineOrder BCHKSSubstitutionVanish
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem labels {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F≤42*q) (charge:B6407LabelAlphabet.charge f<248400)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (hl:5242874≤ f.WF) (hu:f.WF<5563274)
  (narrow43:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<429000)
  (gap: ∀ z∈S,81501≤ G_val f.WF f.k (Az z)):
  S.card≤200000000000000000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree≤ wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have onF (z:K) (hz:z∈S):evalContact (evalZContact f.F z) (P z)=0:=by
   rw[← (d z hz).message,← (d z hz).contact]
   unfold B6407Table4Common.KerD45Data.F
   exact (d z hz).D.hFvan
  have many (z:K) (hz:z∈S):A≤(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[← (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[← (d z hz).fitSet]
   exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have hv:orderCount f.k 3≤82800:=by
   change (B6407LabelAlphabet.exceptions f).card+3*orderCount f.k 3<248400 at charge
   omega
  have cap:=model_order_cap f
  have profile:=profile_room f.WF lo f.k cap (Az z₀) (many z₀ hz₀) (forced z₀ hz₀) (gap z₀ hz₀)
  obtain ⟨Q,cert⟩:=capture hq f lo hi hl hu height profile
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
    (weightedSupportDegree Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(4649:ℤ)*((Az z).card-(A:ℤ))≤207436155:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial
    (profileUpper43 f.WF lo f.k cap (Az z) (many z hz) (forced z hz) narrow43) (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q S P Az (200000000000000000*q):=
   .lineOrder Q 4649 15985 (24064008*q) 17656365899 207436155 (priceWitness q)
    (allowance_receipt q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van defBound
  exact ticket.card_le hq deg many agree bad
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
