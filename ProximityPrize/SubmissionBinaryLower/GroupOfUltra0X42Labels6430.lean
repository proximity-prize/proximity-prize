import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ubY
open ucZ ucK ucz umH ucV
open ubx (A linePow ufs)
open ukA (uep)
open ukB (usp u06)
open udD (G_val u8Y uxs
 uqg uvk)
open ueK (exceptional leading leading_ne usK ura uqz)
open uwP (pivot uAWC uAWB)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem uDcw {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (lo:5242874≤ f.WF) (hi:f.WF≤5872020) (seed:wYZ q f.F≤1902)
  (height:mixed q f.F≤124*q)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (pd: ∀ z∈S,(P z).natDegree≤ wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (pa: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i):
  S.card≤19020+2097152*(124*q)∨
   235680+2*(Finset.univ.filter fun i=>f.k i=3).card≤f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1:=by
 classical
 let f₀:=f.F.coeff 0
 let f₁:=f.F.coeff 1
 have ne:f₁≠0:=by
  change f.F.coeff 1≠0
  rw[←f.slope,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 obtain ⟨_,_,rel⟩:=u06 f.F f.lifted f.slope (by rw[f.quartic];decide)
 rw[f.quartic] at rel
 let R:=resultant f₀ f₁ 5 4
 have Rn:R≠0:=u8Y (f.degree 0) f.quartic ne rel
 have h0: ∀ j a,((f₀.coeff j).coeff a).natDegree≤1902:=fun j a=> unG seed 0 j a
 have h1: ∀ j a,((f₁.coeff j).coeff a).natDegree≤1902:=fun j a=> unG seed 1 j a
 let B₂:=S.filter fun z=> (uep f₁ z).natDegree≠4
 let B₃:=S.filter fun z=> R.map (evalRingHom z)=0
 have c₂:B₂.card≤1902:=by
  simpa only [B₂,show f₁.natDegree=4 from f.quartic] using uxs f₁ ne h1 S
 have c₃:B₃.card≤9*1902:=uqg R Rn
  (uvk f₀ f₁ 5 4 1902 h0 h1) S
 let sites:=Finset.univ.filter fun i=>f.k i=3
 let B₄:=sites.biUnion fun i=>S.filter fun z=>(leading f i).eval z=0
 have c₄:B₄.card≤2097152*(124*q):=by
  have h:sites.card≤2097152:=by
   have h0:=Finset.card_le_univ sites
   rw[BinaryIRSProfile.card_index] at h0
   exact h0
  exact (ueK.uBFo f height sites
   (fun i hi=>uqz f i (Finset.mem_filter.mp hi).2) S).trans
    (Nat.mul_le_mul_right _ h)
 by_cases inside:S ⊆ B₂ ∪ B₃ ∪ B₄
 ·have card:=(Finset.card_le_card inside).trans (Finset.card_union_le _ _)
  have sum:=Finset.card_union_le B₂ B₃
  left
  omega
 right
 obtain ⟨z,mem,absent⟩:=Finset.not_subset.mp inside
 simp only [Finset.mem_union, not_or] at absent
 have out₂:z∉B₂:=absent.1.1
 have out₃:z∉B₃:=absent.1.2
 have out₄:z∉B₄:=absent.2
 simp only [B₄,Finset.mem_biUnion,Finset.mem_filter] at out₄
 have forced (i:I) (hi:i∈sites):i∈Az z:=by
  have good:(leading f i).eval z≠0:=fun h=>out₄ ⟨i,hi,mem,h⟩
  exact (agree z mem i).mpr (ura f i (Finset.mem_filter.mp hi).2 z good (P z) (van z mem))
 have quart:(uep f₁ z).natDegree=4:=by
  by_contra h
  exact out₂ (Finset.mem_filter.mpr ⟨mem,h⟩)
 have hzR:R.map (evalRingHom z)≠0:=fun e=> out₃ (Finset.mem_filter.mpr ⟨mem,e⟩)
 have r:resultant (uep f₀ z) (uep f₁ z) 5 4≠0:=by
  have e:=resultant_map_map f₀ f₁ 5 4 (Polynomial.mapRingHom (evalRingHom z))
  change (resultant f₀ f₁ 5 4).map (evalRingHom z)≠0 at hzR
  rw[←Polynomial.coe_mapRingHom,←e] at hzR
  simpa only [uep] using hzR
 let fit: ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=
  fun i hi=> (agree z mem i).mp hi
 let d:=ujV.uAHl f lo hi z (P z) (Az z)
  (pd z mem) (pa z mem) fit (van z mem) quart r
 let D:=d.val
 have wt:D.W_F=f.WF:=d.property.1
 have counts:D.n0=ucg.count f.k 0∧D.n1=ucg.count f.k 1:=by
  unfold ubN.n0 ubN.n1 ucg.count
  rw[show D.k=f.k from d.property.2.1]
  exact ⟨rfl,rfl⟩
 have a3:sites.card≤D.a3:=by
  unfold ubN.a3
  rw[show D.k=f.k from d.property.2.1,show D.Az=Az z from d.property.2.2.2.2]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr
   ⟨forced i hi,le_of_eq (Finset.mem_filter.mp hi).2.symm⟩)
 change 235680+2*sites.card≤_
 have z0:=D.u9z
 have z1:=D.a_le_n
 have z2:=D.uAZT
 have z3:1476660≤D.Az.card:=by rw[show D.Az=Az z from d.property.2.2.2.2];exact pa z mem
 change D.a1+3*D.a2+5*D.a3≤D.W_F-1048575+1 at z2
 omega
end ProximityPrize.SubmissionBinaryLower.ucb
section
/-!
The large-gap interpolation certificate from the Astra 4 round-three analysis.
The moment calculations adapt the proof in `StrongFourthGates6430`.
-/
namespace ProximityPrize.SubmissionBinaryLower.usg
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucz ueS ubt
open udH udR
open ucF (cut)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 1678 else if k=1 then 1464 else if k=2 then 1250 else 1468
def sourceWeight (t v profile:ℕ):ℕ:=3751501519+791*v-214*t-214*min 8300 (3*(profile-541200)/10)
noncomputable def orderCount (k:I→ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
theorem uoZ (t v profile:ℕ) (ht:t≤629145):
  (sourceWeight t v profile:ℤ)=3751501519-214*((min 8300 (3*(profile-541200)/10):ℕ):ℤ)-214*(t:ℤ)+791*(v:ℤ):=by
 unfold sourceWeight
 omega
private theorem uj1 (w s n:ℕ):
  moments w s n =
   (affineMoments w s n n 0,affineMoments w s n n 1,
    affineMoments w s n n 3,affineMoments w s n n 4):=by
 have hterm: ∀ d∈Finset.range n,
   momentsAt w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have hcut:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,hcut]
  have hch:uqr w s n d=gradeCharge w s d:=by
   simp[uqr,usn,gradeCharge,hcut,hdw,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,ukP,hdw,hch]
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
private theorem uut:
  rankKerD 1678 518=1258408978∧localMoment 1678 518=1636390727935:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuu:
  rankKerD 1464 518=938430935∧localMoment 1464 518=1087812400115:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuv:
  rankKerD 1250 518=665943344∧localMoment 1250 518=678286115751:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuw:
  rankKerD 1468 518=943976293∧localMoment 1468 518=1096727641035:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuH:
  rankKerD 1678 517=1256326917∧localMoment 1678 517=1633217016699:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuI:
  rankKerD 1463 517=935529287∧localMoment 1463 517=1083479824504:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuJ:
  rankKerD 1248 517=662574532∧localMoment 1248 517=673730884559:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuK:
  rankKerD 1465 517=938292996∧localMoment 1465 517=1087916715030:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 518:ℤ)*((T:ℤ)+1)-q*localMoment (depth k) 518 -
  ((rankKerD (depth k-k) 517:ℤ)*((T:ℤ)-H+1) -
   q*localMoment (depth k-k) 517)
private def groupedCost (q T H:ℕ) (n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private theorem u2F (q T H:ℕ) (k:I→ℕ) (cap: ∀ i,k i≤3):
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
private theorem u3A:
  affineMoments 1048575 518 3448 519 =
   ![134940,46599280,0,48862816726360,18995420002372450,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_mid:
  affineMoments 1048575 518 3448 3447 =
   ![1653108,3056368072,0,3204830734971424,7413016802933948554,0,0,0]:=by
 apply udB 1048575 518 3448 519 1464 0 518 0 519 0 0 (by decide) _ _ u3A
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u3B:
  affineMoments 1048575 518 3448 3448 =
   ![1653626,3058153618,0,3206703013734471,7419470547830171563,0,0,0]:=by
 rw[show (3448:ℕ)=3447+1 by decide,momentsNext,source_mid]
 decide +kernel
private theorem ufc:
  moments 1048575 518 3448 =
   (1653626,3058153618,3206703013734471,7419470547830171563):=by
 rw[uj1,u3B];rfl
private theorem u1n:
  affineMoments 1048575 517 3443 518 =
   ![134421,46330438,0,48580915860631,18849395353924828,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEH:
  affineMoments 1048575 517 3443 3442 =
   ![1647591,3041651184,0,3189398976321063,7366574479068212320,0,0,0]:=by
 apply udB 1048575 517 3443 518 1462 0 517 0 518 0 0 (by decide) _ _ u1n
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u1o:
  affineMoments 1048575 517 3443 3443 =
   ![1648108,3043430698,0,3191264930080227,7372997091907254808,0,0,0]:=by
 rw[show (3443:ℕ)=3442+1 by decide,momentsNext,uAEH]
 decide +kernel
private theorem ufa:
  moments 1048575 517 3443 =
   (1648108,3043430698,3191264930080227,7372997091907254808):=by
 rw[uj1,u1o];rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*1653626-q*3058153618) -
  (((T:ℤ)+1)*3206703013734471-q*7419470547830171563)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*1648108-q*3043430698) -
  (((T:ℤ)-H+1)*3191264930080227-q*7372997091907254808)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=2382019*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private theorem uuN (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (hvCap:v≤60000) (lower:0≤t) (gap:541200+0*v≤t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   ((3751501519-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))-214*(t:ℤ)+791*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hl:(0:ℤ)≤(t:ℤ):=by exact_mod_cast lower
 have hg:541200+0*(v:ℤ)≤(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0≤(n₀:ℤ):=by positivity
 have hn₁:0≤(n₁:ℤ):=by positivity
 have hv:0≤(v:ℤ):=by positivity
 have vhigh:(v:ℤ)≤60000:=by exact_mod_cast hvCap
 have band: 5*(3751501519-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))≥
   5*3751501519-321*((t:ℤ)+4*n₀+2*n₁-541200):=by omega
 have minBand: (3749725319:ℤ)≤3751501519-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ):=by omega
 generalize (3751501519-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))=W at band minBand ⊢
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2] <;>
  linarith only[hl,hg,hn₀,hn₁,hv,vhigh,band,minBand]
private theorem u2O (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (t n₀ n₁ v:ℕ) (ht:t≤629145) (hvCap:v≤60000) (lower:0≤t) (gap:541200+0*v≤t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q hq false t n₀ n₁ v hvCap lower gap
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q hq true t n₀ n₁ v hvCap lower gap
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
private theorem upv (W q T:ℕ) (hW:1048575*3447≤W) (r:q*3447≤T+1):
  (linearDimension 1048575 W 518 q T 3447 1:ℤ)=sourceDimension q T W:=by
 have h:=ulF 1048575 W 518 q T 3447 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem upn (W WF q T H:ℕ) (hWF:WF≤W) (hT:H≤T)
  (hW:1048575*3442≤W-WF) (r:q*3442≤T-H+1):
  (linearDimension 1048575 (W-WF) 517 q (T-H) 3442 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 517 q (T-H) 3442 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
theorem u24 (q H WF:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (lo:5242874≤WF) (hl:5242874≤WF) (hi:WF<5872020) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (hvCap:orderCount k 3≤60000)
  (gap:541200+0*orderCount k 3≤WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
  let T:=2382019*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
    Fintype.card (TotalSlots wY (W-WF) 517 q (T-H) 3442) <
   Fintype.card (TotalSlots wY W 518 q T 3447) +
    ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
 let T:=2382019*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
   Fintype.card (TotalSlots wY (W-WF) 517 q (T-H) 3442) <
  Fintype.card (TotalSlots wY W 518 q T 3447) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H))
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*3447≤W:=by dsimp[W,sourceWeight];omega
 have hcW:1048575*3442≤W-WF:=by dsimp[W,sourceWeight];omega
 have hWF:WF≤W:=by omega
 have hsT:q*3447≤T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*3442≤T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   localCost q T H (k i) =
    (Fintype.card (Seeds (depth (k i)) 518 q T):ℤ) -
     Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H)):=by
  have hd:depth (k i)≤1678:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have hrs:q*(518+2*depth (k i))≤T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(517+2*(depth (k i)-k i))≤T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=udb _ _ _ _ hrs
  have b:=udb _ _ _ _ hrc
  unfold localCost
  zify [hT] at a b
  linarith only[a,b]
 have low:=(uki 1048575 W 518 q T 3447 (by decide) hsW).1
 have high:=(uki 1048575 (W-WF) 517 q (T-H) 3442 (by decide) hcW).2
 have hp:=u2O q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) hvCap (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
 have hlin:(linearDimension 1048575 (W-WF) 517 q (T-H) 3442 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 518 q T 3447 1:ℤ):=by
  rw[upv W q T hsW hsT,upn W WF q T H hWF hT hcW hcT,
   u2F q T H k cap]
  unfold margin at hp
  dsimp only[T]
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 517 q (T-H) 3442) <
  Fintype.card (TotalSlots 1048575 W 518 q T 3447) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H))
 omega
end Low35
namespace Wide78
private theorem u3A:
  affineMoments 1048575 518 3460 519 =
   ![134940,46599280,0,48862816726360,18995420002372450,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_mid:
  affineMoments 1048575 518 3460 3459 =
   ![1659330,3077849530,0,3227355653183830,7490784171670011940,0,0,0]:=by
 apply udB 1048575 518 3460 519 1470 0 518 0 519 0 0 (by decide) _ _ u3A
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u3B:
  affineMoments 1048575 518 3460 3460 =
   ![1659848,3079641292,0,3229234449889077,7497282929473461313,0,0,0]:=by
 rw[show (3460:ℕ)=3459+1 by decide,momentsNext,source_mid]
 decide +kernel
private theorem ufc:
  moments 1048575 518 3460 =
   (1659848,3079641292,3229234449889077,7497282929473461313):=by
 rw[uj1,u3B];rfl
private theorem u1n:
  affineMoments 1048575 517 3455 518 =
   ![134421,46330438,0,48580915860631,18849395353924828,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEH:
  affineMoments 1048575 517 3455 3454 =
   ![1653801,3063060162,0,3211847893823679,7443967210600537804,0,0,0]:=by
 apply udB 1048575 517 3455 518 1468 0 517 0 518 0 0 (by decide) _ _ u1n
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u1o:
  affineMoments 1048575 517 3455 3455 =
   ![1654318,3064845880,0,3213720352942143,7450434684395712460,0,0,0]:=by
 rw[show (3455:ℕ)=3454+1 by decide,momentsNext,uAEH]
 decide +kernel
private theorem ufa:
  moments 1048575 517 3455 =
   (1654318,3064845880,3213720352942143,7450434684395712460):=by
 rw[uj1,u1o];rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*1659848-q*3079641292) -
  (((T:ℤ)+1)*3229234449889077-q*7497282929473461313)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*1654318-q*3064845880) -
  (((T:ℤ)-H+1)*3213720352942143-q*7450434684395712460)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=2382019*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private theorem uuN (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (hvCap:v≤96465) (lower:0≤t) (gap:541200+0*v≤t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   ((3751501519-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))-214*(t:ℤ)+791*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hl:(0:ℤ)≤(t:ℤ):=by exact_mod_cast lower
 have hg:541200+0*(v:ℤ)≤(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0≤(n₀:ℤ):=by positivity
 have hn₁:0≤(n₁:ℤ):=by positivity
 have hv:0≤(v:ℤ):=by positivity
 have vhigh:(v:ℤ)≤96465:=by exact_mod_cast hvCap
 have band: 5*(3751501519-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))≥
   5*3751501519-321*((t:ℤ)+4*n₀+2*n₁-541200):=by omega
 have minBand: (3749725319:ℤ)≤3751501519-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ):=by omega
 generalize (3751501519-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))=W at band minBand ⊢
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2] <;>
  linarith only[hl,hg,hn₀,hn₁,hv,vhigh,band,minBand]
private theorem u2O (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (t n₀ n₁ v:ℕ) (ht:t≤629145) (hvCap:v≤96465) (lower:0≤t) (gap:541200+0*v≤t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q hq false t n₀ n₁ v hvCap lower gap
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q hq true t n₀ n₁ v hvCap lower gap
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
private theorem upv (W q T:ℕ) (hW:1048575*3459≤W) (r:q*3459≤T+1):
  (linearDimension 1048575 W 518 q T 3459 1:ℤ)=sourceDimension q T W:=by
 have h:=ulF 1048575 W 518 q T 3459 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem upn (W WF q T H:ℕ) (hWF:WF≤W) (hT:H≤T)
  (hW:1048575*3454≤W-WF) (r:q*3454≤T-H+1):
  (linearDimension 1048575 (W-WF) 517 q (T-H) 3454 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 517 q (T-H) 3454 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
theorem u24 (q H WF:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (lo:5242874≤WF) (hl:5242874≤WF) (hi:WF<5872020) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (hvCap:orderCount k 3≤96465) (large:60000<orderCount k 3)
  (gap:541200+0*orderCount k 3≤WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
  let T:=2382019*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
    Fintype.card (TotalSlots wY (W-WF) 517 q (T-H) 3454) <
   Fintype.card (TotalSlots wY W 518 q T 3459) +
    ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
 let T:=2382019*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
   Fintype.card (TotalSlots wY (W-WF) 517 q (T-H) 3454) <
  Fintype.card (TotalSlots wY W 518 q T 3459) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H))
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*3459≤W:=by dsimp[W,sourceWeight];omega
 have hcW:1048575*3454≤W-WF:=by dsimp[W,sourceWeight];omega
 have hWF:WF≤W:=by omega
 have hsT:q*3459≤T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*3454≤T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   localCost q T H (k i) =
    (Fintype.card (Seeds (depth (k i)) 518 q T):ℤ) -
     Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H)):=by
  have hd:depth (k i)≤1678:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have hrs:q*(518+2*depth (k i))≤T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(517+2*(depth (k i)-k i))≤T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=udb _ _ _ _ hrs
  have b:=udb _ _ _ _ hrc
  unfold localCost
  zify [hT] at a b
  linarith only[a,b]
 have low:=(uki 1048575 W 518 q T 3459 (by decide) hsW).1
 have high:=(uki 1048575 (W-WF) 517 q (T-H) 3454 (by decide) hcW).2
 have hp:=u2O q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) hvCap (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
 have hlin:(linearDimension 1048575 (W-WF) 517 q (T-H) 3454 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 518 q T 3459 1:ℤ):=by
  rw[upv W q T hsW hsT,upn W WF q T H hWF hT hcW hcT,
   u2F q T H k cap]
  unfold margin at hp
  dsimp only[T]
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 517 q (T-H) 3454) <
  Fintype.card (TotalSlots 1048575 W 518 q T 3459) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H))
 omega
end Wide78
end ProximityPrize.SubmissionBinaryLower.usg
end
namespace ProximityPrize.SubmissionBinaryLower.usg
section
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (G_val)
open ucU (charge)
open uda (resultantOrder)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private theorem uqT (k:I→ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem urF (k:I→ℕ) (Az:Finset I) (forced: ∀ i,k i=3→i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=> ⟨forced i h,h⟩⟩
theorem upq (WF:ℕ) (k:I→ℕ) (Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have hsum:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem fit_load (WF:ℕ) (lo:5242874≤WF) (hi:WF<5872020)
  (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1476660≤Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:((44000-((min 8300 (3*(((WF-5242874+4*orderCount k 0+2*orderCount k 1))-541200)/10):ℕ):ℤ)-(orderCount k 3:ℤ)/204)-(orderCount k 3:ℤ)/3)≤G_val WF k Az+((Az.card-1476660:ℕ):ℤ)):
  sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   3142-214*charge (k i)+(if k i=3 then 864 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   3142*(Az.card:ℤ)-214*(∑ i∈Az,charge (k i))+864*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,uqT,urF k Az forced,orderCount]
  ring
 have hW:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 rw[upq] at gap
 omega
private theorem gap_le (WF:ℕ) (hi:WF<5872020) (k:I→ℕ) (Az:Finset I):
  G_val WF k Az≤5872020-1048574+2097152:=by
 have h:=Finset.sum_le_sum (s:=Az) (fun i (_:i∈Az)=> show -1≤charge (k i) by
  unfold charge;omega)
 simp only[Finset.sum_const,nsmul_eq_mul] at h
 have hc:=Finset.card_le_card (Finset.subset_univ Az)
 rw[Finset.card_univ,BinaryIRSProfile.card_index] at hc
 rw[upq]
 omega
theorem fit_order (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (forced: ∀ i,k i=3→i∈Az) (ord:I→ℕ)
  (hord: ∀ i,resultantOrder (depth (k i)) (k i) 518≤ord i):
  3142*(Az.card:ℤ)+304*(∑ i∈Az,charge (k i))+864*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):3142+304*charge (k i)+(if k i=3 then 864 else 0) ≤
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 518:ℤ)≤(ord i:ℤ):=by
   exact_mod_cast hord i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
  uqT,urF k Az forced] at h
 rw[orderCount,mul_comm 3142 (Az.card:ℤ),mul_comm 864]
 exact h
theorem weight_cap (WF v W:ℕ) {profile:ℕ} (hi:WF<5872020) (hv:v≤96465)
  (hW:W≤sourceWeight (WF-5242874) v profile+518*(WF-(wY-1))):
  W≤6191712814:=by
 change W≤sourceWeight (WF-5242874) v profile+518*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874≤WF) (hi:WF<5872020)
  (k:I→ℕ) (Az:Finset I) (ord:I→ℕ)
  (hW:W≤sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+518*(WF-(wY-1)))
  (hord:3142*(Az.card:ℤ)+304*(∑ i∈Az,charge (k i))+864*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(1571:ℤ)*((Az.card:ℤ)-1476660) ≤
   2113277791:=by
 have hg:=gap_le WF hi k Az
 rw[upq] at hg
 have hWs:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 change W≤_+518*(WF-1048574) at hW
 omega
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucK ucz uck udC
open udD (G_val)
open ubx (linePow)
open udH uda
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem uo3 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  f.k i≤3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure Capture {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree≤5531
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree≤2403775*q
 spatial:ubm Q wY ≤
  sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+518*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 518 ≤
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree≤wY →
  evalContact (ubu f.F z) P=0 →
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
  1476660≤Az.card→(∀ i,f.k i=3→i∈Az) →
  ((44000-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-541200)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)≤G_val f.WF f.k Az+((Az.card-1476660:ℕ):ℤ)→triEval Q z P=0
theorem capture {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤f.WF) (hi:f.WF<5872020) (hl:5242874≤f.WF) (band:f.WF<5872020)
  (height:mixed q f.F≤42*q) (hvCap:orderCount f.k 3≤96465)
  (profile:541200+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=2382019*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
 let m:=fun i=> depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have choose : ∃ L:ℕ, L≤3459 ∧
    (∑ i,Fintype.card (Seeds (m i) 518 q T)) +
     Fintype.card (TotalSlots wY (W-f.WF) 517 q (T-H) (L-5)) <
    Fintype.card (TotalSlots wY W 518 q T L) +
     ∑ i,Fintype.card (Seeds (m i-f.k i) 517 q (T-H)) := by
  by_cases small : orderCount f.k 3 ≤ 60000
  ·exact ⟨3447,by decide,Low35.u24 q H f.WF hq height lo hl band f.k (uo3 f) small profile⟩
  ·exact ⟨3459,by decide,Wide78.u24 q H f.WF hq height lo hl band f.k (uo3 f) hvCap (lt_of_not_ge small) profile⟩
 obtain ⟨L,hL,excess⟩ := choose
 have exRows:Fintype.card (ExceptionalRows Empty 518 JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:
   Fintype.card (ExceptionalColumns Empty 518 JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
   (∑ i,Fintype.card (Seeds (m i) 518 q T)) +
    (∑ r:Empty,Fintype.card (ubo.Tests (m (r.elim:I))
     518 (r.elim:ℕ) L (T+518*H))) +
    Fintype.card (ExceptionalRows Empty 518 JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 517 q (T-mixed q f.F) (L-5)) <
   Fintype.card (TotalSlots wY W 518 q T L) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) 517 q (T-H))) +
    Fintype.card (ExceptionalColumns Empty 518 JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=518) (q:=q) (T:=T) (H:=H) (J:=L) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
   f.k m (Empty.elim:Empty→I) (Empty.elim:Empty→I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
   (fun r=> r.elim) (fun r=> r.elim) surplus
 have resultDegree:=udj.uq4 f.F (source q T u) 518 L
  (f.degree 0) f.quartic.le total
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=518) (q:=q) (T:=T) (H:=H)
   (J:=L) (by decide) (by decide)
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
 have hseed:T+518*H≤2403775*q:=by
  calc
   T+518*H≤T+518*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 518 height) _
   _=_:=by unfold T;ring
 refine ⟨Q, ?_⟩
 constructor
 ·exact nonzero
 ·exact degree.trans (by omega)
 ·exact fun j a=> (seed j a).trans hseed
 ·simpa only [Nat.mul_zero,zero_mul,Nat.add_zero] using spatial
 ·intro i
  simpa only [Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 ·intro z P Az pd van agree many forced gap
  have load:=fit_load f.WF lo hi f.k (uo3 f) Az many forced gap
  apply root z (by simp[he]) P Az pd van agree
  simp only[Nat.mul_zero]
  rw[← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact load
end
section
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,6875,2032108025,195,41,428044,70636094966,(if q=1 then 72666105839 else 110015224581),0,0⟩
theorem u1f (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 1571 5531 6191712814 2113277791 q
   (2403775*q) (200000000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (G_val)
open ubx (A ufs linePow udz)
open ucb
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem labels {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F≤42*q) (charge:uc1.charge f<289395)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z))
  (hl:5242874≤f.WF) (hu:f.WF<5872020)
  (profile:541200+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (gap: ∀ z∈S,((44000-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-541200)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)≤G_val f.WF f.k (Az z)+(((Az z).card-1476660:ℕ):ℤ)):
  S.card≤200000000000000000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree≤wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have onF (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[← (d z hz).message,← (d z hz).contact]
   unfold ubY.ubN.F
   exact (d z hz).D.hFvan
  have many (z:K) (hz:z∈S):A≤(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[← (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[← (d z hz).fitSet]
   exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have hv:orderCount f.k 3≤96465:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<289395 at charge
   omega
  have cap:=uo3 f
  obtain ⟨Q,cert⟩:=capture hq f lo hi hl hu height hv profile
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[udz];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
    (ubm Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(1571:ℤ)*((Az z).card-(A:ℤ))≤2113277791:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q S P Az (200000000000000000*q):=
   .lineOrder Q 1571 5531 (2403775*q) 6191712814 2113277791 (priceWitness q)
    (u1f q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van defBound
  exact ticket.card_le hq deg many agree bad
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
