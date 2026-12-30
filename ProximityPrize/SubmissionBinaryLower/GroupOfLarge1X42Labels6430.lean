import ProximityPrize.SubmissionBinaryLower.Ultra1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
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
structure Capture {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)) (E:Finset K):Prop where
 exceptions:E.card<=63210000*q
 nonzero:Q≠0
 degree:Q.natDegree<=16899
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=35131956*q
 spatial:ubm Q wY <=
  sourceWeight (f.WF-5242874) (orderCount f.k 3)+1734*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 1734 <=
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K),z∉E->∀ (P:K[X]) (Az:Finset I),P.natDegree<= wY ->
  evalContact (ubu f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
  1476660<= Az.card->(∀ i,f.k i=3→i∈Az) ->
  83301<= G_val f.WF f.k Az->triEval Q z P=0
lemma capture {u₀ u₁:I->K} {q:ℕ}(o:q=1\/q=2)(f:Model u₀ u₁ q)(d:5242874<= f.WF)(b:f.WF<5872020)(p:5242874<= f.WF)(c:shortBand f.WF f.k)(height:mixed q f.F<=42*q)(charge:uc1.charge f<289413)(e:318981+2*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q E,Capture f Q E:=by
 let H:=mixed q f.F
 let T:=35059128*q
 have n:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have l:orderCount f.k 0+orderCount f.k 1<=302500+2*orderCount f.k 3:=by
  have short:=c.2
  change (uc1.exceptions f).card+3*orderCount f.k 3<289413 at charge
  omega
 obtain ⟨R,sub,size⟩:=upB.uArm f charge l
 have m (i:I) (b:i∈R):f.k i=2:=(Finset.mem_filter.mp (sub b)).2.1
 have g:=Low35.u24 q H f.WF o height d f.k (uo3 f) c.2 e R size m
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  upB.uBEg f R sub size depth 1734 182 9963 T
   (sourceWeight (f.WF-5242874) (orderCount f.k 3)) (by decide) n (by decide) g
 have h:T+1734*H<=35131956*q:=by
  calc
   T+1734*H<=T+1734*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1734 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,E,?_⟩
 constructor
 .omega
 .exact nonzero
 .exact degree.trans (by decide)
 .exact fun j a=>(seed j a).trans h
 .exact spatial
 .exact order
 .intro z hz P Az pd van agree many forced gap
  exact root z hz P Az pd van agree (fit_load f.WF d b f.k (uo3 f) Az many forced gap)
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,553,1839222665,618,275,427810,5683540134,(if q=1 then 7520665647 else 12200643678),0,0⟩
lemma u1f (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5957 16899 17760212837 144443933 q
   (35131956*q) (0x2c62ffdaa99c000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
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
lemma labels {u₀ u₁:I->K} {q:ℕ}(g:q=1\/q=2)(f:Model u₀ u₁ q)(j:5242874<= f.WF)(e:f.WF<5872020)(height:mixed q f.F<=42*q)(charge:uc1.charge f<289413)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(p: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(s: ∀ z∈S,ufs u₀ u₁ (Az z))(v:5242874<= f.WF)(w:shortBand f.WF f.k)(y:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<430000)(c: ∀ z∈S,83301<= G_val f.WF f.k (Az z)):
  S.card<=0x2c68af0bb140000*q:=by
 by_cases l:S.Nonempty
 .obtain ⟨z₀,hz₀⟩:=l
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (p z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<= wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have t (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).contact];unfold ubY.ubN.F;exact (d z hz).D.hFvan
  have b (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have m (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have a (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet];exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have x:orderCount f.k 3<=96471:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<289413 at charge;omega
  have cap:=uo3 f;have o:=u2k f.WF j f.k cap (Az z₀) (b z₀ hz₀) (a z₀ hz₀) (c z₀ hz₀);obtain ⟨Q,E,cert⟩:=capture g f j e v w height charge o;have back (z:K) (hz:z∈S\E):z∈S:=(Finset.mem_sdiff.mp hz).1
  have van (z:K) (hm:z∈S\E):triEval Q z (P z)=0:=by
   have hz:=back z hm
   exact cert.roots z (Finset.mem_sdiff.mp hm).2 (P z) (Az z) (deg z hz) (t z hz)
    (fun i=> by rw[udz];exact m z hz i) (b z hz) (a z hz) (c z hz)
  have n (z:K) (hz:z∈S):
    (ubm Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(5957:ℤ)*((Az z).card-(A:ℤ))<=144443933:=
   deficit f.WF _ j e f.k (Az z) _ cert.spatial
    (c z hz) (fit_order f.k cap (Az z) (a z hz) _ cert.order)
  have r:SliceTicket u₀ u₁ q (S\E) P Az (0x2c62ffdaa99c000*q):=
   .lineOrder Q 5957 16899 (35131956*q) 17760212837 144443933 (priceWitness q)
    (u1f q g) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ e x cert.spatial) van (fun z hz=>n z (back z hz))
  have ab:=r.card_le g (fun z hz=>deg z (back z hz)) (fun z hz=>b z (back z hz))
   (fun z hz=>m z (back z hz)) (fun z hz=>s z (back z hz))
  have aa:S.card<=(S\E).card+E.card:=Finset.card_le_card_sdiff_add_card;have exc:=cert.exceptions;omega
 .rw[Finset.not_nonempty_iff_eq_empty.mp l,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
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
 if k=0 then 5030 else if k=1 then 4270 else if k=2 then 3510 else 3779
def sourceWeight (t v:ℕ):ℕ:=10615570759+2058*v-760*t
noncomputable def orderCount (k:I->ℕ)(j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
lemma uoZ (t v:ℕ)(a:t<=629145):
  (sourceWeight t v:ℤ)=10615570759-760*(t:ℤ)+2058*(v:ℤ):=by
 unfold sourceWeight;rw[Nat.cast_sub (by omega)]
 push_cast
 ring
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
  rankKerD 5030 1524=33323712835/\localMoment 5030 1524=0x75d87150e68b:=
 ubs' (by decide +kernel)
private lemma uuu:
  rankKerD 4270 1524=23430546215/\localMoment 4270 1524=79355533742115:=
 ubs' (by decide +kernel)
private lemma uuv:
  rankKerD 3510 1524=15298481995/\localMoment 3510 1524=44178407467195:=
 ubs' (by decide +kernel)
private lemma uuw:
  rankKerD 3779 1524=17975450290/\localMoment 3779 1524=55077621460855:=
 ubs' (by decide +kernel)
private lemma uuH:
  rankKerD 5030 1523=33304912099/\localMoment 5030 1523=0x75c48cc477f3:=
 ubs' (by decide +kernel)
private lemma uuI:
  rankKerD 4269 1523=23405805835/\localMoment 4269 1523=79247491679155:=
 ubs' (by decide +kernel)
private lemma uuJ:
  rankKerD 3508 1523=15271281258/\localMoment 3508 1523=44073946076105:=
 ubs' (by decide +kernel)
private lemma uuK:
  rankKerD 3776 1523=17934711220/\localMoment 3776 1523=54910607689877:=
 ubs' (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 1524:ℤ)*((T:ℤ)+1)-q*localMoment (depth k) 1524 -
  ((rankKerD (depth k-k) 1523:ℤ)*((T:ℤ)-H+1) -
   q*localMoment (depth k-k) 1523)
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
  affineMoments 1048575 1524 9884 1524 =
   ![1162050,1179868100,0,0x4653552c2f65a,0x139dae79db1870a9,0,0,0]:=
 uel' (by decide +kernel)
private lemma u3B:
  affineMoments 1048575 1524 9884 9884 =
   ![13906870,73869946880,0,77458169251394270,0x1bdccef321c589c2e9,0,0,0]:=udB_m u3A (by decide +kernel)
private lemma ufc:
  moments 1048575 1524 9884 =
   (13906870,73869946880,77458169251394270,0x1bdccef321c589c2e9):=by
 rw[uj1,u3B];rfl
private lemma u1n:
  affineMoments 1048575 1523 9879 1523 =
   ![1160526,1177547048,0,0x462fea9381644,0x1390834735e54dc7,0,0,0]:=
 uel' (by decide +kernel)
private lemma u1o:
  affineMoments 1048575 1523 9879 9879 =
   ![13890892,73746996342,0,77329246409546964,0x1bcd51dea7de8411b5,0,0,0]:=udB_m u1n (by decide +kernel)
private lemma ufa:
  moments 1048575 1523 9879 =
   (13890892,73746996342,77329246409546964,0x1bcd51dea7de8411b5):=by
 rw[uj1,u1o];rfl
private def sourceDimension (q T:ℕ)(W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*13906870-q*73869946880) -
  (((T:ℤ)+1)*77458169251394270-q*0x1bdccef321c589c2e9)
private def cofactorDimension (q T H:ℕ)(W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*13890892-q*73746996342) -
  (((T:ℤ)-H+1)*77329246409546964-q*0x1bcd51dea7de8411b5)
private def margin (q H:ℕ)(W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=23165317*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private lemma uuN (q:ℕ)(i:q=1\/q=2)(upper:Bool)(t n₀ n₁ v:ℕ)(e:t<=328099)(d:0<= t)(f:328181+2*v<= t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   (10615570759-760*(t:ℤ)+2058*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have a:(t:ℤ)<=328099:=by exact_mod_cast e
 have h:(0:ℤ)<=(t:ℤ):=by exact_mod_cast d
 have g:328181+2*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast f
 have b:0<=(n₀:ℤ):=by positivity
 have c:0<=(n₁:ℤ):=by positivity
 have j:0<=(v:ℤ):=by positivity
 rcases i with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2] <;>
  linarith only[h,a,g,b,c,j]
private lemma u2O (q H:ℕ)(d:q=1\/q=2)(height:H<=42*q)(t n₀ n₁ v:ℕ)(e:t<=629145)(b:t<=328099)(a:0<= t)(c:328181+2*v<= t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only[M,uoZ t v e,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q d false t n₀ n₁ v b a c
 have p1:0<M (42*q):=by
  simpa only[M,uoZ t v e,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q d true t n₀ n₁ v b a c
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
private lemma upv (W q T:ℕ)(a:1048575*9883<= W)(r:q*9883<= T+1):
  (linearDimension 1048575 W 1524 q T 9883 1:ℤ)=sourceDimension q T W:=by
 have h:=ulF 1048575 W 1524 q T 9883 1 (by decide) (by decide) a r
 dsimp only at h;rw[ufc] at h;dsimp only at h
 zify at h
 unfold sourceDimension;linear_combination h
private lemma upn (W WF q T H:ℕ)(a:WF<= W)(b:H<= T)(c:1048575*9878<= W-WF)(r:q*9878<= T-H+1):
  (linearDimension 1048575 (W-WF) 1523 q (T-H) 9878 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 1523 q (T-H) 9878 2
  (by decide) (by decide) c r
 dsimp only at h;rw[ufa] at h;dsimp only at h
 zify [a,b] at h
 unfold cofactorDimension;linear_combination h
lemma u24 (q H WF:ℕ)(c:q=1\/q=2)(height:H<=42*q)(s:5242874<= WF)(y:5242874<= WF)(x:WF<5570974)(k:I->ℕ)(cap: ∀ i,k i<=3)(l:328181+2*orderCount k 3<= WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3);let T:=23165317*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 1524 q T)) +
    Fintype.card (TotalSlots wY (W-WF) 1523 q (T-H) 9878) <
   Fintype.card (TotalSlots wY W 1524 q T 9883) +
    ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1523 q (T-H)):=by
 dsimp only;let W:=sourceWeight (WF-5242874) (orderCount k 3);let T:=23165317*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 1524 q T)) +
   Fintype.card (TotalSlots wY (W-WF) 1523 q (T-H) 9878) <
  Fintype.card (TotalSlots wY W 1524 q T 9883) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1523 q (T-H))
 have g:H<= T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have f:1048575*9883<= W:=by dsimp[W,sourceWeight];omega
 have e:1048575*9878<= W-WF:=by dsimp[W,sourceWeight];omega
 have m:WF<= W:=by omega
 have r:q*9883<= T+1:=by unfold T;rcases c with rfl | rfl<;>decide
 have n:q*9878<= T-H+1:=by unfold T;rcases c with rfl | rfl<;>omega
 have j (i:I):
   localCost q T H (k i) =
    (Fintype.card (Seeds (depth (k i)) 1524 q T):ℤ) -
     Fintype.card (Seeds (depth (k i)-k i) 1523 q (T-H)):=by
  have w:depth (k i)<=5030:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have p:q*(1524+2*depth (k i))<= T+1:=by
   unfold T;rcases c with rfl | rfl<;>omega
  have o:q*(1523+2*(depth (k i)-k i))<= T-H+1:=by
   unfold T;rcases c with rfl | rfl<;>omega
  have a:=udb _ _ _ _ p;have b:=udb _ _ _ _ o;unfold localCost
  zify [g] at a b
  linarith only[a,b]
 have v:=(uki 1048575 W 1524 q T 9883 (by decide) f).1
 have t:=(uki 1048575 (W-WF) 1523 q (T-H) 9878 (by decide) e).2
 have d:=u2O q H c height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) (by omega) l
 rw[Nat.sub_add_cancel s] at d;change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at d
 have h:(linearDimension 1048575 (W-WF) 1523 q (T-H) 9878 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 1524 q T 9883 1:ℤ):=by
  rw[upv W q T f r,upn W WF q T H m g e n,
   u2F q T H k cap]
  unfold margin at d;dsimp only[T];linarith only[d]
 simp only[j,Finset.sum_sub_distrib,<- Nat.cast_sum] at h
 change (∑ i,Fintype.card (Seeds (depth (k i)) 1524 q T)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 1523 q (T-H) 9878) <
  Fintype.card (TotalSlots 1048575 W 1524 q T 9883) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1523 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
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
    5*(Az.filter fun i=> 3<= k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have b (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<= k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge;split_ifs<;>omega
  simp only[b,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val;rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
lemma u2k (WF:ℕ)(m:5242874<= WF)(k:I->ℕ)(cap: ∀ i,k i<=3)(Az:Finset I)(l:1476660<= Az.card)(b: ∀ i,k i=3→i∈Az)(e:92501<= G_val WF k Az):
  328181+2*orderCount k 3<= WF-5242874+4*orderCount k 0+2*orderCount k 1:=by
 have d (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have c:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[d,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az b,orderCount]
  ring
 have a (j:ℕ):(Az.filter fun i=> k i=j).card<= orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have f:=a 0;have g:=a 1;rw[upq,c] at e;omega
lemma uAkj (WF:ℕ)(m:5242874<= WF)(k:I->ℕ)(cap: ∀ i,k i<=3)(Az:Finset I)(l:1476660<= Az.card)(b: ∀ i,k i=3→i∈Az)(e:WF-5242874+4*orderCount k 0+2*orderCount k 1<430000):
  G_val WF k Az<=194319:=by
 have d (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have c:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[d,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az b,orderCount]
  ring
 have a (j:ℕ):(Az.filter fun i=> k i=j).card<= orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have f:=a 0;have g:=a 1;rw[upq,c];omega
lemma fit_load (WF:ℕ)(j:5242874<= WF)(g:WF<5872020)(k:I->ℕ)(cap: ∀ i,k i<=3)(Az:Finset I)(e:1476660<= Az.card)(a: ∀ i,k i=3→i∈Az)(c:92501<= G_val WF k Az):
  sourceWeight (WF-5242874) (orderCount k 3) < ∑ i∈Az,2*depth (k i):=by
 have b (i:I):((2*depth (k i):ℕ):ℤ) =
   9300-760*charge (k i)+(if k i=3 then 2058 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have d:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   9300*(Az.card:ℤ)-760*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[b,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,uqT,urF k Az a,orderCount]
  ring
 have f:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 rw[upq] at c;omega
lemma fit_order (k:I->ℕ)(cap: ∀ i,k i<=3)(Az:Finset I)(b: ∀ i,k i=3→i∈Az)(a:I->ℕ)(c: ∀ i,resultantOrder (depth (k i)) (k i) 1524<= a i):
  9300*(Az.card:ℤ)+764*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(a i:ℤ):=by
 have d (i:I):9300+764*charge (k i)+(if k i=3 then 2058 else 0) <=
   (a i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 1524:ℤ)<=(a i:ℤ):=by
   exact_mod_cast c i
  have e:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> d i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,
  uqT,urF k Az b] at h
 rw[orderCount,mul_comm 9300 (Az.card:ℤ),mul_comm 2058];exact h
lemma weight_cap (WF v W:ℕ)(b:WF<5872020)(c:v<=96471)(a:W<= sourceWeight (WF-5242874) v+1524*(WF-(wY-1))):
  W<=17686888057:=by change W<= sourceWeight (WF-5242874) v+1524*(WF-1048574) at a;unfold sourceWeight at a;omega
lemma deficit (WF W:ℕ)(h:5242874<= WF)(g:WF<5872020)(k:I->ℕ)(Az:Finset I)(a:I->ℕ)(c:W<= sourceWeight (WF-5242874) (orderCount k 3)+1524*(WF-(wY-1)))(b:G_val WF k Az<=194319)(e:9300*(Az.card:ℤ)+764*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(a i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(a i:ℤ))+2*(4650:ℤ)*((Az.card:ℤ)-1476660) <=
   218760475:=by have d:=b;rw[upq] at d;have f:=uoZ (WF-5242874) (orderCount k 3) (by omega);change W<=_+1524*(WF-1048574) at c;omega
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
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
 degree:Q.natDegree<=15980
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=23229325*q
 spatial:ubm Q wY <=
  sourceWeight (f.WF-5242874) (orderCount f.k 3)+1524*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 1524 <=
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree<= wY ->
  evalContact (ubu f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
  1476660<= Az.card->(∀ i,f.k i=3→i∈Az) ->
  92501<= G_val f.WF f.k Az->triEval Q z P=0
lemma capture {u₀ u₁:I->K} {q:ℕ}(hq:q=1\/q=2)(f:Model u₀ u₁ q)(c:5242874<= f.WF)(y:f.WF<5872020)(hl:5242874<= f.WF)(p:f.WF<5570974)(height:mixed q f.F<=42*q)(e:328181+2*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=23165317*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3)
 let m:=fun i=> depth (f.k i)
 let JB:=W/(wY-1)
 have x:H<= T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have b:=Low35.u24 q H f.WF hq height c hl p f.k (uo3 f) e
 change (∑ i,Fintype.card (Seeds (m i) 1524 q T)) +
   Fintype.card (TotalSlots wY (W-f.WF) 1523 q (T-H) 9878) <
  Fintype.card (TotalSlots wY W 1524 q T 9883) +
   ∑ i,Fintype.card (Seeds (m i-f.k i) 1523 q (T-H)) at b
 have n:Fintype.card (ExceptionalRows Empty 1524 JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have l:
   Fintype.card (ExceptionalColumns Empty 1524 JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have g:
   (∑ i,Fintype.card (Seeds (m i) 1524 q T)) +
    (∑ r:Empty,Fintype.card (ubo.Tests (m (r.elim:I))
     1524 (r.elim:ℕ) 9883 (T+1524*H))) +
    Fintype.card (ExceptionalRows Empty 1524 JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1523 q (T-mixed q f.F) 9878) <
   Fintype.card (TotalSlots wY W 1524 q T 9883) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) 1523 q (T-H))) +
    Fintype.card (ExceptionalColumns Empty 1524 JB T H Empty.elim Empty.elim):=by
  rw[n,l,f.fw]
  simpa only[Finset.sum_empty,Finset.univ_eq_empty,add_zero] using b
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=1524) (q:=q) (T:=T) (H:=H) (J:=9883) (JB:=JB)
   (by decide) (by decide) x (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
   f.k m (Empty.elim:Empty->I) (Empty.elim:Empty->I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
   (fun r=> r.elim) (fun r=> r.elim) g
 have d:=udj.uq4 f.F (source q T u) 1524 9883
  (f.degree 0) f.quartic.le total
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1524) (q:=q) (T:=T) (H:=H)
   (J:=9883) (by decide) (by decide)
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
 have o:T+1524*H<=23229325*q:=by
  calc
   T+1524*H<= T+1524*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1524 height) _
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
  have t:=fit_load f.WF c y f.k (uo3 f) Az many forced gap
  apply root z (by simp[he]) P Az pd van agree
  simp only[Nat.mul_zero]
  rw[<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact t
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,837,2310119926,490,192,427893,8596308055,(if q=1 then 10904330829 else 17511589942),0,0⟩
lemma u1f (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 4650 15980 17686888057 218760475 q
   (23229325*q) (0x2c68af0bb140000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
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
lemma labels {u₀ u₁:I->K} {q:ℕ}(g:q=1\/q=2)(f:Model u₀ u₁ q)(c:5242874<= f.WF)(e:f.WF<5872020)(height:mixed q f.F<=42*q)(charge:uc1.charge f<289413)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(r: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(t: ∀ z∈S,ufs u₀ u₁ (Az z))(w:5242874<= f.WF)(x:f.WF<5570974)(o:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<430000)(m: ∀ z∈S,92501<= G_val f.WF f.k (Az z)):
  S.card<=0x2c68af0bb140000*q:=by
 by_cases j:S.Nonempty
 .obtain ⟨z₀,hz₀⟩:=j
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (r z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<= wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have v (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).contact];unfold ubY.ubN.F;exact (d z hz).D.hFvan
  have b (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have l (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have a (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet];exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have y:orderCount f.k 3<=96471:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<289413 at charge;omega
  have cap:=uo3 f;have p:=u2k f.WF c f.k cap (Az z₀) (b z₀ hz₀) (a z₀ hz₀) (m z₀ hz₀);obtain ⟨Q,cert⟩:=capture g f c e w x height p
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (v z hz)
    (fun i=> by rw[udz];exact l z hz i) (b z hz) (a z hz) (m z hz)
  have n (z:K) (hz:z∈S):
    (ubm Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(4650:ℤ)*((Az z).card-(A:ℤ))<=218760475:=
   deficit f.WF _ c e f.k (Az z) _ cert.spatial
    (uAkj f.WF c f.k cap (Az z) (b z hz) (a z hz) o) (fit_order f.k cap (Az z) (a z hz) _ cert.order)
  have s:SliceTicket u₀ u₁ q S P Az (0x2c68af0bb140000*q):=
   .lineOrder Q 4650 15980 (23229325*q) 17686888057 218760475 (priceWitness q)
    (u1f q g) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ e y cert.spatial) van n
  exact s.card_le g deg b l t
 .rw[Finset.not_nonempty_iff_eq_empty.mp j,Finset.card_empty]
  exact Nat.zero_le _
