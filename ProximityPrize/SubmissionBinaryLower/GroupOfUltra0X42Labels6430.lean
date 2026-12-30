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
lemma uDcw {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q)(lo:5242874<= f.WF)(c:f.WF<=5872020)(w:wYZ q f.F<=1902)(height:mixed q f.F<=124*q)(S:Finset K)(P:K-> K[X])(Az:K-> Finset I)(pd: ∀ z∈S,(P z).natDegree<= wY)(x: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(pa: ∀ z∈S,A<=(Az z).card)(v: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i):
  S.card<=19020+2097152*(124*q)\/
   235680+2*(Finset.univ.filter fun i=>f.k i=3).card<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1:=by
 classical
 let l:=f.F.coeff 0;let b:=f.F.coeff 1
 have y:b≠0:=by
  change f.F.coeff 1≠0;rw[<-f.slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 obtain ⟨_,_,rel⟩:=u06 f.F f.lifted f.slope (by rw[f.quartic];decide)
 rw[f.quartic] at rel;let R:=resultant l b 5 4;have Rn:R≠0:=u8Y (f.degree 0) f.quartic y rel;have h0: ∀ j a,((l.coeff j).coeff a).natDegree<=1902:=fun j a=> unG w 0 j a
 have h1: ∀ j a,((b.coeff j).coeff a).natDegree<=1902:=fun j a=> unG w 1 j a
 let m:=S.filter fun z=> (uep b z).natDegree≠4
 let n:=S.filter fun z=> R.map (evalRingHom z)=0
 have ag:m.card<=1902:=by
  simpa only[m,show b.natDegree=4 from f.quartic] using uxs b y h1 S
 have ah:n.card<=9*1902:=uqg R Rn
  (uvk l b 5 4 1902 h0 h1) S
 let g:=Finset.univ.filter fun i=>f.k i=3
 let o:=g.biUnion fun i=>S.filter fun z=>(leading f i).eval z=0
 have ai:o.card<=2097152*(124*q):=by
  have h:g.card<=2097152:=by
   have h0:=Finset.card_le_univ g;rw[BinaryIRSProfile.card_index] at h0;exact h0
  exact (ueK.uBFo f height g
   (fun i c=>uqz f i (Finset.mem_filter.mp c).2) S).trans
    (Nat.mul_le_mul_right _ h)
 by_cases s:S ⊆ m ∪ n ∪ o
 .have card:=(Finset.card_le_card s).trans (Finset.card_union_le _ _)
  have aj:=Finset.card_union_le m n
  left
  omega
 right
 obtain ⟨z,mem,absent⟩:=Finset.not_subset.mp s;simp only[Finset.mem_union,not_or] at absent;have ab:z∉m:=absent.1.1;have ac:z∉n:=absent.1.2;have t:z∉o:=absent.2;simp only[o,Finset.mem_biUnion,Finset.mem_filter] at t
 have aa (i:I) (c:i∈g):i∈Az z:=by
  have ad:(leading f i).eval z≠0:=fun h=>t ⟨i,c,mem,h⟩
  exact (v z mem i).mpr (ura f i (Finset.mem_filter.mp c).2 z ad (P z) (x z mem))
 have quart:(uep b z).natDegree=4:=by
  by_contra h
  exact ab (Finset.mem_filter.mpr ⟨mem,h⟩)
 have p:R.map (evalRingHom z)≠0:=fun e=> ac (Finset.mem_filter.mpr ⟨mem,e⟩)
 have r:resultant (uep l z) (uep b z) 5 4≠0:=by
  have e:=resultant_map_map l b 5 4 (Polynomial.mapRingHom (evalRingHom z));change (resultant l b 5 4).map (evalRingHom z)≠0 at p;rw[<-Polynomial.coe_mapRingHom,<-e] at p;simpa only[uep] using p
 let ae: ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=
  fun i c=> (v z mem i).mp c
 let d:=ujV.uAHl f lo c z (P z) (Az z)
  (pd z mem) (pa z mem) ae (x z mem) quart r
 let D:=d.val;have wt:D.W_F=f.WF:=d.property.1
 have af:D.n0=ucg.count f.k 0/\D.n1=ucg.count f.k 1:=by
  unfold ubN.n0 ubN.n1 ucg.count;rw[show D.k=f.k from d.property.2.1];exact ⟨rfl,rfl⟩
 have a3:g.card<=D.a3:=by
  unfold ubN.a3;rw[show D.k=f.k from d.property.2.1,show D.Az=Az z from d.property.2.2.2.2]
  exact Finset.card_le_card (fun i c=>Finset.mem_filter.mpr
   ⟨aa i c,le_of_eq (Finset.mem_filter.mp c).2.symm⟩)
 change 235680+2*g.card<=_;have z0:=D.u9z;have z1:=D.a_le_n;have z2:=D.uAZT;have z3:1476660<=D.Az.card:=by rw[show D.Az=Az z from d.property.2.2.2.2];exact pa z mem
 change D.a1+3*D.a2+5*D.a3<=D.W_F-1048575+1 at z2;omega
end ProximityPrize.SubmissionBinaryLower.ucb
section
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
def sourceWeight (t v a:ℕ):ℕ:=3751501519+791*v-214*t-214*min 8300 (3*(a-541200)/10)
noncomputable def orderCount (k:I->ℕ)(j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
lemma uoZ (t v a:ℕ)(b:t<=629145):
  (sourceWeight t v a:ℤ)=3751501519-214*((min 8300 (3*(a-541200)/10):ℕ):ℤ)-214*(t:ℤ)+791*(v:ℤ):=by unfold sourceWeight;omega
private lemma uj1 (w s n:ℕ):
  moments w s n =
   (affineMoments w s n n 0,affineMoments w s n n 1,
    affineMoments w s n n 3,affineMoments w s n n 4):=by
 have a: ∀ d∈Finset.range n,
   momentsAt w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd;have f:d<n:=Finset.mem_range.mp hd;have b:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt f)
  have c:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,b]
  have e:uqr w s n d=gradeCharge w s d:=by
   simp[uqr,usn,gradeCharge,b,c,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,ukP,c,e]
 have h1:(moments w s n).1=affineMoments w s n n 0:=by
  unfold moments affineMoments;change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_;rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
  unfold moments affineMoments
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 ext<;>assumption
private lemma uut:
  rankKerD 1678 518=1258408978/\localMoment 1678 518=1636390727935:=
 ubs' (by decide +kernel)
private lemma uuu:
  rankKerD 1464 518=938430935/\localMoment 1464 518=1087812400115:=
 ubs' (by decide +kernel)
private lemma uuv:
  rankKerD 1250 518=665943344/\localMoment 1250 518=678286115751:=
 ubs' (by decide +kernel)
private lemma uuw:
  rankKerD 1468 518=943976293/\localMoment 1468 518=1096727641035:=
 ubs' (by decide +kernel)
private lemma uuH:
  rankKerD 1678 517=1256326917/\localMoment 1678 517=1633217016699:=
 ubs' (by decide +kernel)
private lemma uuI:
  rankKerD 1463 517=935529287/\localMoment 1463 517=1083479824504:=
 ubs' (by decide +kernel)
private lemma uuJ:
  rankKerD 1248 517=662574532/\localMoment 1248 517=673730884559:=
 ubs' (by decide +kernel)
private lemma uuK:
  rankKerD 1465 517=938292996/\localMoment 1465 517=1087916715030:=
 ubs' (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 518:ℤ)*((T:ℤ)+1)-q*localMoment (depth k) 518 -
  ((rankKerD (depth k-k) 517:ℤ)*((T:ℤ)-H+1) -
   q*localMoment (depth k-k) 517)
private def groupedCost (q T H:ℕ)(n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private lemma u2F (q T H:ℕ)(k:I->ℕ)(cap: ∀ i,k i<=3):
  (∑ i,localCost q T H (k i)) =
   groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=localCost q T H 2
 have a (i:I):
   localCost q T H (k i) =
   c+(if k i=0 then localCost q T H 0-c else 0) +
    (if k i=1 then localCost q T H 1-c else 0) +
    (if k i=3 then localCost q T H 3-c else 0):=by
  have b:=cap i
  interval_cases k i<;>simp[c]
 simp only[a,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,groupedCost,c]
 rfl
namespace Low35
private lemma u3A:
  affineMoments 1048575 518 3448 519 =
   ![134940,46599280,0,48862816726360,0x437c3bdd99cb62,0,0,0]:=
 uel' (by decide +kernel)
private lemma source_mid:
  affineMoments 1048575 518 3448 3447 =
   ![1653108,3056368072,0,0xb62c6cd85f220,0x66e05381a4e1408a,0,0,0]:=udB_m u3A (by decide +kernel)
private lemma u3B:
  affineMoments 1048575 518 3448 3448 =
   ![1653626,3058153618,0,0xb647aba08a847,0x66f7412738e3e7ab,0,0,0]:=udB_s source_mid (by decide +kernel)
private lemma ufc:
  moments 1048575 518 3448 =
   (1653626,3058153618,0xb647aba08a847,0x66f7412738e3e7ab):=by
 rw[uj1,u3B];rfl
private lemma u1n:
  affineMoments 1048575 517 3443 518 =
   ![134421,46330438,0,48580915860631,0x42f76cda4d34dc,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAEH:
  affineMoments 1048575 517 3443 3442 =
   ![1647591,3041651184,0,0xb54bdd107d627,0x663b54757c51ac60,0,0,0]:=udB_m u1n (by decide +kernel)
private lemma u1o:
  affineMoments 1048575 517 3443 3443 =
   ![1648108,3043430698,0,0xb5670448aa5e3,0x665225ca911eba18,0,0,0]:=udB_s uAEH (by decide +kernel)
private lemma ufa:
  moments 1048575 517 3443 =
   (1648108,3043430698,0xb5670448aa5e3,0x665225ca911eba18):=by
 rw[uj1,u1o];rfl
private def sourceDimension (q T:ℕ)(W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*1653626-q*3058153618) -
  (((T:ℤ)+1)*0xb647aba08a847-q*0x66f7412738e3e7ab)
private def cofactorDimension (q T H:ℕ)(W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*1648108-q*3043430698) -
  (((T:ℤ)-H+1)*0xb5670448aa5e3-q*0x665225ca911eba18)
private def margin (q H:ℕ)(W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=2381117*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private lemma uuN (q:ℕ)(k:q=1\/q=2)(upper:Bool)(t n₀ n₁ v:ℕ)(e:v<=80000)(f:0<=t)(h:541200+0*v<=t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   ((3751501519-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))-214*(t:ℤ)+791*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have j:(0:ℤ)<=(t:ℤ):=by exact_mod_cast f
 have i:541200+0*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast h
 have c:0<=(n₀:ℤ):=by positivity
 have d:0<=(n₁:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 have g:(v:ℤ)<=80000:=by exact_mod_cast e
 have b: 5*(3751501519-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))>=
   5*3751501519-321*((t:ℤ)+4*n₀+2*n₁-541200):=by omega
 have a: (3749725319:ℤ)<=3751501519-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ):=by omega
 generalize (3751501519-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))=W at b a ⊢
 rcases k with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2] <;>
  linarith only[j,i,c,d,hv,g,b,a]
private lemma u2O (q H:ℕ)(d:q=1\/q=2)(height:H<=42*q)(t n₀ n₁ v:ℕ)(e:t<=629145)(a:v<=80000)(b:0<=t)(c:541200+0*v<=t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only[M,uoZ t v (t+4*n₀+2*n₁) e,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q d false t n₀ n₁ v a b c
 have p1:0<M (42*q):=by
  simpa only[M,uoZ t v (t+4*n₀+2*n₁) e,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q d true t n₀ n₁ v a b c
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin sourceDimension cofactorDimension groupedCost localCost
  push_cast
  ring
 have f:0<=42*(q:ℤ)-H:=by omega
 have g:0<=(H:ℤ):=by positivity
 have k:0<42*(q:ℤ):=by omega
 have j:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  .exact add_pos_of_nonneg_of_pos (mul_nonneg f p0.le) (mul_pos h p1)
  .exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg g p1.le)
 have i:0<(42*(q:ℤ))*M H:=by rw[eq];exact j
 exact pos_of_mul_pos_right i k.le
private lemma upv (W q T:ℕ)(a:1048575*3447<=W)(r:q*3447<=T+1):
  (linearDimension 1048575 W 518 q T 3447 1:ℤ)=sourceDimension q T W:=by
 have h:=ulF 1048575 W 518 q T 3447 1 (by decide) (by decide) a r
 dsimp only at h;rw[ufc] at h;dsimp only at h
 zify at h
 unfold sourceDimension;linear_combination h
private lemma upn (W WF q T H:ℕ)(a:WF<=W)(b:H<=T)(c:1048575*3442<=W-WF)(r:q*3442<=T-H+1):
  (linearDimension 1048575 (W-WF) 517 q (T-H) 3442 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 517 q (T-H) 3442 2
  (by decide) (by decide) c r
 dsimp only at h;rw[ufa] at h;dsimp only at h
 zify [a,b] at h
 unfold cofactorDimension;linear_combination h
lemma u24 (q H WF:ℕ)(c:q=1\/q=2)(height:H<=42*q)(t:5242874<=WF)(z:5242874<=WF)(y:WF<5872020)(k:I->ℕ)(cap: ∀ i,k i<=3)(h:orderCount k 3<=80000)(m:541200+0*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1);let T:=2381117*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
    Fintype.card (TotalSlots wY (W-WF) 517 q (T-H) 3442) <
   Fintype.card (TotalSlots wY W 518 q T 3447) +
    ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H)):=by
 dsimp only;let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1);let T:=2381117*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
   Fintype.card (TotalSlots wY (W-WF) 517 q (T-H) 3442) <
  Fintype.card (TotalSlots wY W 518 q T 3447) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H))
 have g:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have f:1048575*3447<=W:=by dsimp[W,sourceWeight];omega
 have e:1048575*3442<=W-WF:=by dsimp[W,sourceWeight];omega
 have n:WF<=W:=by omega
 have s:q*3447<=T+1:=by unfold T;rcases c with rfl | rfl<;>decide
 have o:q*3442<=T-H+1:=by unfold T;rcases c with rfl | rfl<;>omega
 have l (i:I):
   localCost q T H (k i) =
    (Fintype.card (Seeds (depth (k i)) 518 q T):ℤ) -
     Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H)):=by
  have x:depth (k i)<=1678:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have r:q*(518+2*depth (k i))<=T+1:=by
   unfold T;rcases c with rfl | rfl<;>omega
  have p:q*(517+2*(depth (k i)-k i))<=T-H+1:=by
   unfold T;rcases c with rfl | rfl<;>omega
  have a:=udb _ _ _ _ r;have b:=udb _ _ _ _ p;unfold localCost
  zify [g] at a b
  linarith only[a,b]
 have w:=(uki 1048575 W 518 q T 3447 (by decide) f).1
 have v:=(uki 1048575 (W-WF) 517 q (T-H) 3442 (by decide) e).2
 have d:=u2O q H c height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) h (by omega) m
 rw[Nat.sub_add_cancel t] at d;change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at d
 have j:(linearDimension 1048575 (W-WF) 517 q (T-H) 3442 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 518 q T 3447 1:ℤ):=by
  rw[upv W q T f s,upn W WF q T H n g e o,
   u2F q T H k cap]
  unfold margin at d;dsimp only[T];linarith only[d]
 simp only[l,Finset.sum_sub_distrib,<- Nat.cast_sum] at j
 change (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 517 q (T-H) 3442) <
  Fintype.card (TotalSlots 1048575 W 518 q T 3447) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H))
 omega
end Low35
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
private lemma uqT (k:I->ℕ)(Az:Finset I)(j:ℕ)(c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private lemma urF (k:I->ℕ)(Az:Finset I)(a: ∀ i,k i=3→i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];exact ⟨And.right,fun h=> ⟨a i h,h⟩⟩
lemma upq (WF:ℕ)(k:I->ℕ)(Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have a:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have b (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge;split_ifs<;>omega
  simp only[b,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val;rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
lemma fit_load (WF:ℕ)(j:5242874<=WF)(g:WF<5872020)(k:I->ℕ)(cap: ∀ i,k i<=3)(Az:Finset I)(e:1476660<=Az.card)(a: ∀ i,k i=3→i∈Az)(c:((44000-((min 8300 (3*(((WF-5242874+4*orderCount k 0+2*orderCount k 1))-541200)/10):ℕ):ℤ)-(orderCount k 3:ℤ)/204)-(orderCount k 3:ℤ)/3)<=G_val WF k Az+((Az.card-1476660:ℕ):ℤ)):
  sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) < ∑ i∈Az,2*depth (k i):=by
 have b (i:I):((2*depth (k i):ℕ):ℤ) =
   3142-214*charge (k i)+(if k i=3 then 864 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have d:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   3142*(Az.card:ℤ)-214*(∑ i∈Az,charge (k i))+864*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[b,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,uqT,urF k Az a,orderCount]
  ring
 have f:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 rw[upq] at c;omega
private lemma gap_le (WF:ℕ)(b:WF<5872020)(k:I->ℕ)(Az:Finset I):
  G_val WF k Az<=5872020-1048574+2097152:=by
 have h:=Finset.sum_le_sum (s:=Az) (fun i (_:i∈Az)=> show -1<=charge (k i) by
  unfold charge;omega)
 simp only[Finset.sum_const,nsmul_eq_mul] at h;have a:=Finset.card_le_card (Finset.subset_univ Az);rw[Finset.card_univ,BinaryIRSProfile.card_index] at a;rw[upq];omega
lemma fit_order (k:I->ℕ)(cap: ∀ i,k i<=3)(Az:Finset I)(b: ∀ i,k i=3→i∈Az)(a:I->ℕ)(c: ∀ i,resultantOrder (depth (k i)) (k i) 518<=a i):
  3142*(Az.card:ℤ)+304*(∑ i∈Az,charge (k i))+864*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(a i:ℤ):=by
 have d (i:I):3142+304*charge (k i)+(if k i=3 then 864 else 0) <=
   (a i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 518:ℤ)<=(a i:ℤ):=by
   exact_mod_cast c i
  have e:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> d i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,
  uqT,urF k Az b] at h
 rw[orderCount,mul_comm 3142 (Az.card:ℤ),mul_comm 864];exact h
lemma weight_cap (WF v W:ℕ) {a:ℕ}(c:WF<5872020)(d:v<=80000)(b:W<=sourceWeight (WF-5242874) v a+518*(WF-(wY-1))):
  W<=6191717560:=by change W<=sourceWeight (WF-5242874) v a+518*(WF-1048574) at b;unfold sourceWeight at b;omega
lemma deficit (WF W:ℕ)(g:5242874<=WF)(d:WF<5872020)(k:I->ℕ)(Az:Finset I)(a:I->ℕ)(b:W<=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+518*(WF-(wY-1)))(e:3142*(Az.card:ℤ)+304*(∑ i∈Az,charge (k i))+864*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(a i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(a i:ℤ))+2*(1571:ℤ)*((Az.card:ℤ)-1476660) <=
   2113277791:=by have c:=gap_le WF d k Az;rw[upq] at c;have f:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega);change W<=_+518*(WF-1048574) at b;omega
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
lemma uo3 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):
  f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure Capture {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree<=5519
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=2402873*q
 spatial:ubm Q wY <=
  sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+518*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 518 <=
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree<=wY ->
  evalContact (ubu f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
  1476660<=Az.card->(∀ i,f.k i=3→i∈Az) ->
  ((44000-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-541200)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k Az+((Az.card-1476660:ℕ):ℤ)->triEval Q z P=0
lemma capture {u₀ u₁:I->K} {q:ℕ}(hq:q=1\/q=2)(f:Model u₀ u₁ q)(c:5242874<=f.WF)(hi:f.WF<5872020)(hl:5242874<=f.WF)(t:f.WF<5872020)(height:mixed q f.F<=42*q)(p:orderCount f.k 3<=80000)(e:541200+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=2381117*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
 let m:=fun i=> depth (f.k i)
 let JB:=W/(wY-1)
 have y:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have b:=Low35.u24 q H f.WF hq height c hl t f.k (uo3 f) p e
 change (∑ i,Fintype.card (Seeds (m i) 518 q T)) +
   Fintype.card (TotalSlots wY (W-f.WF) 517 q (T-H) 3442) <
  Fintype.card (TotalSlots wY W 518 q T 3447) +
   ∑ i,Fintype.card (Seeds (m i-f.k i) 517 q (T-H)) at b
 have n:Fintype.card (ExceptionalRows Empty 518 JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have l:
   Fintype.card (ExceptionalColumns Empty 518 JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have g:
   (∑ i,Fintype.card (Seeds (m i) 518 q T)) +
    (∑ r:Empty,Fintype.card (ubo.Tests (m (r.elim:I))
     518 (r.elim:ℕ) 3447 (T+518*H))) +
    Fintype.card (ExceptionalRows Empty 518 JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 517 q (T-mixed q f.F) 3442) <
   Fintype.card (TotalSlots wY W 518 q T 3447) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) 517 q (T-H))) +
    Fintype.card (ExceptionalColumns Empty 518 JB T H Empty.elim Empty.elim):=by
  rw[n,l,f.fw]
  simpa only[Finset.sum_empty,Finset.univ_eq_empty,add_zero] using b
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=518) (q:=q) (T:=T) (H:=H) (J:=3447) (JB:=JB)
   (by decide) (by decide) y (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
   f.k m (Empty.elim:Empty->I) (Empty.elim:Empty->I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
   (fun r=> r.elim) (fun r=> r.elim) g
 have d:=udj.uq4 f.F (source q T u) 518 3447
  (f.degree 0) f.quartic.le total
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=518) (q:=q) (T:=T) (H:=H)
   (J:=3447) (by decide) (by decide)
   BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (Empty.elim:Empty->I) (Empty.elim:Empty->I)
   ∅ 0 f.k m (fun _=> 0) Empty.elim Empty.elim Empty.elim
   (fun _ h=> (Finset.notMem_empty _ h).elim) (fun _ h=> (h rfl).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   (fun r=> r.elim) (fun r=> r.elim) u v proper d primary regular
   Empty.elim (fun r=> r.elim) (fun r=> r.elim)
 have he:E = ∅ :=by
  apply Finset.card_eq_zero.mp
  simpa only[Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using ecard
 have o:T+518*H<=2402873*q:=by
  calc
   T+518*H<=T+518*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 518 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,?_⟩
 constructor
 .exact nonzero
 .exact degree.trans (by decide)
 .exact fun j a=> (seed j a).trans o
 .simpa only[Nat.mul_zero,zero_mul,Nat.add_zero] using spatial
 .intro i
  simpa only[Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 .intro z P Az pd van agree many forced gap
  have x:=fit_load f.WF c hi f.k (uo3 f) Az many forced gap
  apply root z (by simp[he]) P Az pd van agree
  simp only[Nat.mul_zero]
  rw[<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact x
end
section
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,8049,2032108025,195,38,428047,82848397097,(if q=1 then 84878407970 else 128333677776),0,0⟩
lemma u1f (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 1571 5519 6191717560 2113277791 q
   (2402873*q) (0x2c68af0bb140000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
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
lemma labelsLow78 {u₀ u₁:I->K} {q:ℕ}(b:q=1\/q=2)(f:Model u₀ u₁ q)(m:5242874<=f.WF)(a:f.WF<5872020)(height:mixed q f.F<=42*q)(charge:uc1.charge f<289413)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(p: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(s: ∀ z∈S,ufs u₀ u₁ (Az z))(w:5242874<=f.WF)(x:f.WF<5872020)(o:541200+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)(t: ∀ z∈S,((44000-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-541200)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k (Az z)+(((Az z).card-1476660:ℕ):ℤ))(h78:orderCount f.k 3<=80000) :
  S.card<=0x2c68af0bb140000*q:=by
 by_cases c:S.Nonempty
 .obtain ⟨z₀,hz₀⟩:=c
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (p z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have v (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).contact];unfold ubY.ubN.F;exact (d z hz).D.hFvan
  have j (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have g (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have e (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet];exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have l:orderCount f.k 3<=80000:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<289413 at charge;omega
  have cap:=uo3 f;obtain ⟨Q,cert⟩:=capture b f m a w x height l o
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (v z hz)
    (fun i=> by rw[udz];exact g z hz i) (j z hz) (e z hz) (t z hz)
  have n (z:K) (hz:z∈S):
    (ubm Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(1571:ℤ)*((Az z).card-(A:ℤ))<=2113277791:=
   deficit f.WF _ m a f.k (Az z) _ cert.spatial (fit_order f.k cap (Az z) (e z hz) _ cert.order)
  have r:SliceTicket u₀ u₁ q S P Az (0x2c68af0bb140000*q):=
   .lineOrder Q 1571 5519 (2402873*q) 6191717560 2113277791 (priceWitness q)
    (u1f q b) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ a l cert.spatial) van n
  exact r.card_le b deg j g s
 .rw[Finset.not_nonempty_iff_eq_empty.mp c,Finset.card_empty]
  exact Nat.zero_le _

end
end ProximityPrize.SubmissionBinaryLower.usg
section
namespace ProximityPrize.SubmissionBinaryLower.usgHigh78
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
 if k=0 then 1669 else if k=1 then 1455 else if k=2 then 1241 else 1468
def sourceWeight (t v a:ℕ):ℕ:=3724921639+809*v-214*t-214*min 8300 (3*(a-541200)/10)
noncomputable def orderCount (k:I->ℕ)(j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
lemma uoZ (t v a:ℕ)(b:t<=629145):
  (sourceWeight t v a:ℤ)=3724921639-214*((min 8300 (3*(a-541200)/10):ℕ):ℤ)-214*(t:ℤ)+809*(v:ℤ):=by unfold sourceWeight;omega
private lemma uj1 (w s n:ℕ):
  moments w s n =
   (affineMoments w s n n 0,affineMoments w s n n 1,
    affineMoments w s n n 3,affineMoments w s n n 4):=by
 have a: ∀ d∈Finset.range n,
   momentsAt w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd;have f:d<n:=Finset.mem_range.mp hd;have b:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt f)
  have c:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,b]
  have e:uqr w s n d=gradeCharge w s d:=by
   simp[uqr,usn,gradeCharge,b,c,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,ukP,c,e]
 have h1:(moments w s n).1=affineMoments w s n n 0:=by
  unfold moments affineMoments;change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_;rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
  unfold moments affineMoments
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 ext<;>assumption
private lemma uut:
  rankKerD 1669 518=1243995325/\localMoment 1669 518=1610251437460:=
 ubs' (by decide +kernel)
private lemma uuu:
  rankKerD 1455 518=926014544/\localMoment 1455 518=1067930531486:=
 ubs' (by decide +kernel)
private lemma uuv:
  rankKerD 1241 518=655524215/\localMoment 1241 518=663806840832:=
 ubs' (by decide +kernel)
private lemma uuw:
  rankKerD 1468 518=943976293/\localMoment 1468 518=1096727641035:=
 ubs' (by decide +kernel)
private lemma uuH:
  rankKerD 1669 517=1241938734/\localMoment 1669 517=1607128141842:=
 ubs' (by decide +kernel)
private lemma uuI:
  rankKerD 1454 517=923143829/\localMoment 1454 517=1063663484347:=
 ubs' (by decide +kernel)
private lemma uuJ:
  rankKerD 1239 517=652191799/\localMoment 1239 517=659325907352:=
 ubs' (by decide +kernel)
private lemma uuK:
  rankKerD 1465 517=938292996/\localMoment 1465 517=1087916715030:=
 ubs' (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 518:ℤ)*((T:ℤ)+1)-q*localMoment (depth k) 518 -
  ((rankKerD (depth k-k) 517:ℤ)*((T:ℤ)-H+1) -
   q*localMoment (depth k-k) 517)
private def groupedCost (q T H:ℕ)(n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private lemma u2F (q T H:ℕ)(k:I->ℕ)(cap: ∀ i,k i<=3):
  (∑ i,localCost q T H (k i)) =
   groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=localCost q T H 2
 have a (i:I):
   localCost q T H (k i) =
   c+(if k i=0 then localCost q T H 0-c else 0) +
    (if k i=1 then localCost q T H 1-c else 0) +
    (if k i=3 then localCost q T H 3-c else 0):=by
  have b:=cap i
  interval_cases k i<;>simp[c]
 simp only[a,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,groupedCost,c]
 rfl
namespace Low35
private lemma u3A:
  affineMoments 1048575 518 3448 519 =
   ![134940,46599280,0,48862816726360,0x437c3bdd99cb62,0,0,0]:=
 uel' (by decide +kernel)
private lemma source_mid:
  affineMoments 1048575 518 3448 3447 =
   ![1653108,3056368072,0,0xb62c6cd85f220,0x66e05381a4e1408a,0,0,0]:=udB_m u3A (by decide +kernel)
private lemma u3B:
  affineMoments 1048575 518 3448 3448 =
   ![1653626,3058153618,0,0xb647aba08a847,0x66f7412738e3e7ab,0,0,0]:=udB_s source_mid (by decide +kernel)
private lemma ufc:
  moments 1048575 518 3448 =
   (1653626,3058153618,0xb647aba08a847,0x66f7412738e3e7ab):=by
 rw[uj1,u3B];rfl
private lemma u1n:
  affineMoments 1048575 517 3443 518 =
   ![134421,46330438,0,48580915860631,0x42f76cda4d34dc,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAEH:
  affineMoments 1048575 517 3443 3442 =
   ![1647591,3041651184,0,0xb54bdd107d627,0x663b54757c51ac60,0,0,0]:=udB_m u1n (by decide +kernel)
private lemma u1o:
  affineMoments 1048575 517 3443 3443 =
   ![1648108,3043430698,0,0xb5670448aa5e3,0x665225ca911eba18,0,0,0]:=udB_s uAEH (by decide +kernel)
private lemma ufa:
  moments 1048575 517 3443 =
   (1648108,3043430698,0xb5670448aa5e3,0x665225ca911eba18):=by
 rw[uj1,u1o];rfl
private def sourceDimension (q T:ℕ)(W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*1653626-q*3058153618) -
  (((T:ℤ)+1)*0xb647aba08a847-q*0x66f7412738e3e7ab)
private def cofactorDimension (q T H:ℕ)(W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*1648108-q*3043430698) -
  (((T:ℤ)-H+1)*0xb5670448aa5e3-q*0x665225ca911eba18)
private def margin (q H:ℕ)(W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=2381118*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private lemma uuN (q:ℕ)(k:q=1\/q=2)(upper:Bool)(t n₀ n₁ v:ℕ)(e:v<=96471)(f:0<=t)(h:541200+0*v<=t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   ((3724921639-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))-214*(t:ℤ)+809*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have j:(0:ℤ)<=(t:ℤ):=by exact_mod_cast f
 have i:541200+0*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast h
 have c:0<=(n₀:ℤ):=by positivity
 have d:0<=(n₁:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 have g:(v:ℤ)<=96471:=by exact_mod_cast e
 have b: 5*(3724921639-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))>=
   5*3724921639-321*((t:ℤ)+4*n₀+2*n₁-541200):=by omega
 have a: (3723145439:ℤ)<=3724921639-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ):=by omega
 generalize (3724921639-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))=W at b a ⊢
 rcases k with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2] <;>
  linarith only[j,i,c,d,hv,g,b,a]
private lemma u2O (q H:ℕ)(d:q=1\/q=2)(height:H<=42*q)(t n₀ n₁ v:ℕ)(e:t<=629145)(a:v<=96471)(b:0<=t)(c:541200+0*v<=t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only[M,uoZ t v (t+4*n₀+2*n₁) e,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q d false t n₀ n₁ v a b c
 have p1:0<M (42*q):=by
  simpa only[M,uoZ t v (t+4*n₀+2*n₁) e,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q d true t n₀ n₁ v a b c
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin sourceDimension cofactorDimension groupedCost localCost
  push_cast
  ring
 have f:0<=42*(q:ℤ)-H:=by omega
 have g:0<=(H:ℤ):=by positivity
 have k:0<42*(q:ℤ):=by omega
 have j:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  .exact add_pos_of_nonneg_of_pos (mul_nonneg f p0.le) (mul_pos h p1)
  .exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg g p1.le)
 have i:0<(42*(q:ℤ))*M H:=by rw[eq];exact j
 exact pos_of_mul_pos_right i k.le
private lemma upv (W q T:ℕ)(a:1048575*3447<=W)(r:q*3447<=T+1):
  (linearDimension 1048575 W 518 q T 3447 1:ℤ)=sourceDimension q T W:=by
 have h:=ulF 1048575 W 518 q T 3447 1 (by decide) (by decide) a r
 dsimp only at h;rw[ufc] at h;dsimp only at h
 zify at h
 unfold sourceDimension;linear_combination h
private lemma upn (W WF q T H:ℕ)(a:WF<=W)(b:H<=T)(c:1048575*3442<=W-WF)(r:q*3442<=T-H+1):
  (linearDimension 1048575 (W-WF) 517 q (T-H) 3442 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 517 q (T-H) 3442 2
  (by decide) (by decide) c r
 dsimp only at h;rw[ufa] at h;dsimp only at h
 zify [a,b] at h
 unfold cofactorDimension;linear_combination h
lemma u24 (q H WF:ℕ)(c:q=1\/q=2)(height:H<=42*q)(t:5242874<=WF)(z:5242874<=WF)(y:WF<5872020)(k:I->ℕ)(cap: ∀ i,k i<=3)(h:orderCount k 3<=96471)(h78:80000<=orderCount k 3)(m:541200+0*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1);let T:=2381118*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
    Fintype.card (TotalSlots wY (W-WF) 517 q (T-H) 3442) <
   Fintype.card (TotalSlots wY W 518 q T 3447) +
    ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H)):=by
 dsimp only;let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1);let T:=2381118*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
   Fintype.card (TotalSlots wY (W-WF) 517 q (T-H) 3442) <
  Fintype.card (TotalSlots wY W 518 q T 3447) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H))
 have g:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have f:1048575*3447<=W:=by dsimp[W,sourceWeight];omega
 have e:1048575*3442<=W-WF:=by dsimp[W,sourceWeight];omega
 have n:WF<=W:=by omega
 have s:q*3447<=T+1:=by unfold T;rcases c with rfl | rfl<;>decide
 have o:q*3442<=T-H+1:=by unfold T;rcases c with rfl | rfl<;>omega
 have l (i:I):
   localCost q T H (k i) =
    (Fintype.card (Seeds (depth (k i)) 518 q T):ℤ) -
     Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H)):=by
  have x:depth (k i)<=1669:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have r:q*(518+2*depth (k i))<=T+1:=by
   unfold T;rcases c with rfl | rfl<;>omega
  have p:q*(517+2*(depth (k i)-k i))<=T-H+1:=by
   unfold T;rcases c with rfl | rfl<;>omega
  have a:=udb _ _ _ _ r;have b:=udb _ _ _ _ p;unfold localCost
  zify [g] at a b
  linarith only[a,b]
 have w:=(uki 1048575 W 518 q T 3447 (by decide) f).1
 have v:=(uki 1048575 (W-WF) 517 q (T-H) 3442 (by decide) e).2
 have d:=u2O q H c height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) h (by omega) m
 rw[Nat.sub_add_cancel t] at d;change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at d
 have j:(linearDimension 1048575 (W-WF) 517 q (T-H) 3442 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 518 q T 3447 1:ℤ):=by
  rw[upv W q T f s,upn W WF q T H n g e o,
   u2F q T H k cap]
  unfold margin at d;dsimp only[T];linarith only[d]
 simp only[l,Finset.sum_sub_distrib,<- Nat.cast_sum] at j
 change (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 517 q (T-H) 3442) <
  Fintype.card (TotalSlots 1048575 W 518 q T 3447) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.usgHigh78
end
namespace ProximityPrize.SubmissionBinaryLower.usgHigh78
section
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (G_val)
open ucU (charge)
open uda (resultantOrder)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private lemma uqT (k:I->ℕ)(Az:Finset I)(j:ℕ)(c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private lemma urF (k:I->ℕ)(Az:Finset I)(a: ∀ i,k i=3→i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];exact ⟨And.right,fun h=> ⟨a i h,h⟩⟩
lemma upq (WF:ℕ)(k:I->ℕ)(Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have a:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have b (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge;split_ifs<;>omega
  simp only[b,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val;rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
lemma fit_load (WF:ℕ)(j:5242874<=WF)(g:WF<5872020)(k:I->ℕ)(cap: ∀ i,k i<=3)(Az:Finset I)(e:1476660<=Az.card)(a: ∀ i,k i=3→i∈Az)(c:((44000-((min 8300 (3*(((WF-5242874+4*orderCount k 0+2*orderCount k 1))-541200)/10):ℕ):ℤ)-(orderCount k 3:ℤ)/204)-(orderCount k 3:ℤ)/3)<=G_val WF k Az+((Az.card-1476660:ℕ):ℤ)):
  sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) < ∑ i∈Az,2*depth (k i):=by
 have b (i:I):((2*depth (k i):ℕ):ℤ) =
   3124-214*charge (k i)+(if k i=3 then 882 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have d:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   3124*(Az.card:ℤ)-214*(∑ i∈Az,charge (k i))+882*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[b,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,uqT,urF k Az a,orderCount]
  ring
 have f:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 rw[upq] at c;omega
private lemma gap_le (WF:ℕ)(b:WF<5872020)(k:I->ℕ)(Az:Finset I):
  G_val WF k Az<=5872020-1048574+2097152:=by
 have h:=Finset.sum_le_sum (s:=Az) (fun i (_:i∈Az)=> show -1<=charge (k i) by
  unfold charge;omega)
 simp only[Finset.sum_const,nsmul_eq_mul] at h;have a:=Finset.card_le_card (Finset.subset_univ Az);rw[Finset.card_univ,BinaryIRSProfile.card_index] at a;rw[upq];omega
lemma fit_order (k:I->ℕ)(cap: ∀ i,k i<=3)(Az:Finset I)(b: ∀ i,k i=3→i∈Az)(a:I->ℕ)(c: ∀ i,resultantOrder (depth (k i)) (k i) 518<=a i):
  3124*(Az.card:ℤ)+304*(∑ i∈Az,charge (k i))+882*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(a i:ℤ):=by
 have d (i:I):3124+304*charge (k i)+(if k i=3 then 882 else 0) <=
   (a i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 518:ℤ)<=(a i:ℤ):=by
   exact_mod_cast c i
  have e:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> d i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,
  uqT,urF k Az b] at h
 rw[orderCount,mul_comm 3124 (Az.card:ℤ),mul_comm 882];exact h
lemma weight_cap (WF v W:ℕ) {a:ℕ}(c:WF<5872020)(d:v<=96471)(b:W<=sourceWeight (WF-5242874) v a+518*(WF-(wY-1))):
  W<=6166874158:=by change W<=sourceWeight (WF-5242874) v a+518*(WF-1048574) at b;unfold sourceWeight at b;omega
lemma deficit (WF W:ℕ)(g:5242874<=WF)(d:WF<5872020)(k:I->ℕ)(Az:Finset I)(a:I->ℕ)(b:W<=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+518*(WF-(wY-1)))(e:3124*(Az.card:ℤ)+304*(∑ i∈Az,charge (k i))+882*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(a i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(a i:ℤ))+2*(1562:ℤ)*((Az.card:ℤ)-1476660) <=
   2113277791:=by have c:=gap_le WF d k Az;rw[upq] at c;have f:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega);change W<=_+518*(WF-1048574) at b;omega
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
lemma uo3 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):
  f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure Capture {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree<=5519
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=2402874*q
 spatial:ubm Q wY <=
  sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+518*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 518 <=
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree<=wY ->
  evalContact (ubu f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
  1476660<=Az.card->(∀ i,f.k i=3→i∈Az) ->
  ((44000-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-541200)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k Az+((Az.card-1476660:ℕ):ℤ)->triEval Q z P=0
lemma capture {u₀ u₁:I->K} {q:ℕ}(hq:q=1\/q=2)(f:Model u₀ u₁ q)(c:5242874<=f.WF)(hi:f.WF<5872020)(hl:5242874<=f.WF)(t:f.WF<5872020)(height:mixed q f.F<=42*q)(p:orderCount f.k 3<=96471)(h78:80000<=orderCount f.k 3)(e:541200+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=2381118*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
 let m:=fun i=> depth (f.k i)
 let JB:=W/(wY-1)
 have y:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have b:=Low35.u24 q H f.WF hq height c hl t f.k (uo3 f) p h78 e
 change (∑ i,Fintype.card (Seeds (m i) 518 q T)) +
   Fintype.card (TotalSlots wY (W-f.WF) 517 q (T-H) 3442) <
  Fintype.card (TotalSlots wY W 518 q T 3447) +
   ∑ i,Fintype.card (Seeds (m i-f.k i) 517 q (T-H)) at b
 have n:Fintype.card (ExceptionalRows Empty 518 JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have l:
   Fintype.card (ExceptionalColumns Empty 518 JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have g:
   (∑ i,Fintype.card (Seeds (m i) 518 q T)) +
    (∑ r:Empty,Fintype.card (ubo.Tests (m (r.elim:I))
     518 (r.elim:ℕ) 3447 (T+518*H))) +
    Fintype.card (ExceptionalRows Empty 518 JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 517 q (T-mixed q f.F) 3442) <
   Fintype.card (TotalSlots wY W 518 q T 3447) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) 517 q (T-H))) +
    Fintype.card (ExceptionalColumns Empty 518 JB T H Empty.elim Empty.elim):=by
  rw[n,l,f.fw]
  simpa only[Finset.sum_empty,Finset.univ_eq_empty,add_zero] using b
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=518) (q:=q) (T:=T) (H:=H) (J:=3447) (JB:=JB)
   (by decide) (by decide) y (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
   f.k m (Empty.elim:Empty->I) (Empty.elim:Empty->I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
   (fun r=> r.elim) (fun r=> r.elim) g
 have d:=udj.uq4 f.F (source q T u) 518 3447
  (f.degree 0) f.quartic.le total
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=518) (q:=q) (T:=T) (H:=H)
   (J:=3447) (by decide) (by decide)
   BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (Empty.elim:Empty->I) (Empty.elim:Empty->I)
   ∅ 0 f.k m (fun _=> 0) Empty.elim Empty.elim Empty.elim
   (fun _ h=> (Finset.notMem_empty _ h).elim) (fun _ h=> (h rfl).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   (fun r=> r.elim) (fun r=> r.elim) u v proper d primary regular
   Empty.elim (fun r=> r.elim) (fun r=> r.elim)
 have he:E = ∅ :=by
  apply Finset.card_eq_zero.mp
  simpa only[Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using ecard
 have o:T+518*H<=2402874*q:=by
  calc
   T+518*H<=T+518*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 518 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,?_⟩
 constructor
 .exact nonzero
 .exact degree.trans (by decide)
 .exact fun j a=> (seed j a).trans o
 .simpa only[Nat.mul_zero,zero_mul,Nat.add_zero] using spatial
 .intro i
  simpa only[Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 .intro z P Az pd van agree many forced gap
  have x:=fit_load f.WF c hi f.k (uo3 f) Az many forced gap
  apply root z (by simp[he]) P Az pd van agree
  simp only[Nat.mul_zero]
  rw[<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact x
end
section
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,8049,2023934509,195,38,428047,82848397002,(if q=1 then 84870234359 else 128317330554),0,0⟩
lemma u1f (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 1562 5519 6166874158 2113277791 q
   (2402874*q) (0x2c68af0bb140000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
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
lemma labels {u₀ u₁:I->K} {q:ℕ}(b:q=1\/q=2)(f:Model u₀ u₁ q)(m:5242874<=f.WF)(a:f.WF<5872020)(height:mixed q f.F<=42*q)(charge:uc1.charge f<289413)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(p: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(s: ∀ z∈S,ufs u₀ u₁ (Az z))(w:5242874<=f.WF)(x:f.WF<5872020)(o:541200+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)(t: ∀ z∈S,((44000-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-541200)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k (Az z)+(((Az z).card-1476660:ℕ):ℤ))(h78:80000<=orderCount f.k 3) :
  S.card<=0x2c68af0bb140000*q:=by
 by_cases c:S.Nonempty
 .obtain ⟨z₀,hz₀⟩:=c
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (p z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have v (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).contact];unfold ubY.ubN.F;exact (d z hz).D.hFvan
  have j (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have g (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have e (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet];exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have l:orderCount f.k 3<=96471:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<289413 at charge;omega
  have cap:=uo3 f;obtain ⟨Q,cert⟩:=capture b f m a w x height l h78 o
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (v z hz)
    (fun i=> by rw[udz];exact g z hz i) (j z hz) (e z hz) (t z hz)
  have n (z:K) (hz:z∈S):
    (ubm Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(1562:ℤ)*((Az z).card-(A:ℤ))<=2113277791:=
   deficit f.WF _ m a f.k (Az z) _ cert.spatial (fit_order f.k cap (Az z) (e z hz) _ cert.order)
  have r:SliceTicket u₀ u₁ q S P Az (0x2c68af0bb140000*q):=
   .lineOrder Q 1562 5519 (2402874*q) 6166874158 2113277791 (priceWitness q)
    (u1f q b) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ a l cert.spatial) van n
  exact r.card_le b deg j g s
 .rw[Finset.not_nonempty_iff_eq_empty.mp c,Finset.card_empty]
  exact Nat.zero_le _

end
end ProximityPrize.SubmissionBinaryLower.usgHigh78
namespace ProximityPrize.SubmissionBinaryLower.usg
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
lemma labels {u₀ u₁:I->K} {q:ℕ}(h:q=1\/q=2)(f:Model u₀ u₁ q)(j:5242874<=f.WF)(e:f.WF<5872020)(height:mixed q f.F<=42*q)(charge:uc1.charge f<289413)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(b: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(c: ∀ z∈S,ufs u₀ u₁ (Az z))(g:5242874<=f.WF)(i:f.WF<5872020)(a:541200+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)(d: ∀ z∈S,((44000-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-541200)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k (Az z)+(((Az z).card-1476660:ℕ):ℤ)):
  S.card<=0x2c68af0bb140000*q:=by rcases le_total (orderCount f.k 3) 80000 with hv|hv;{exact labelsLow78 h f j e height charge S P Az b c g i a d hv};{exact usgHigh78.labels h f j e height charge S P Az b c g i a d hv}
