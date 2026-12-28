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
theorem uo3 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure Capture {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (Q:Jas (Polynomial K)) (E:Finset K):Prop where
 exceptions:E.card<=63000000*q
 nonzero:Q≠0
 degree:Q.natDegree<=16893
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=36370671*q
 spatial:ubm Q wY<=
  sourceWeight (f.WF-5242874) (orderCount f.k 3)+1734*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 1734<=
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K),z∉E->∀ (P:K[X]) (Az:Finset I),P.natDegree<=wY →
  Jsy (ubu f.F z) P=0 →
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
  1476900<=Az.card->(∀ i,f.k i=3->i∈Az) →
  80501<=G_val f.WF f.k Az->triEval Q z P=0
theorem capture {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020) (hl:5242874<=f.WF) (band:kOZ f.WF f.k)
  (height:mixed q f.F<=42*q) (charge:uc1.charge f<279039)
  (profile:316901+2*orderCount f.k 3<=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q E,Capture f Q E:=by
 let H:=mixed q f.F
 let T:=36297843*q
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have low:orderCount f.k 0+orderCount f.k 1<=330000:=by
  have short:=band.2
  change (uc1.exceptions f).card+3*orderCount f.k 3<279039 at charge
  omega
 obtain ⟨R,sub,size⟩:=upB.K9Z f charge low
 have reg (i:I) (hi:i∈R):f.k i=2:=(Finset.mem_filter.mp (sub hi)).2.1
 have excess:=Low35.u24 q H f.WF hq height lo f.k (uo3 f) band.2 profile R size reg
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  upB.Ka0 f R sub size depth 1734 181 9957 T
   (sourceWeight (f.WF-5242874) (orderCount f.k 3)) (by decide) hT (by decide) excess
 have a7:T+1734*H<=36370671*q:=by
  calc
   T+1734*H<=T+1734*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1734 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,E,?_⟩
 constructor
 ·omega
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=>(seed j a).trans a7
 ·exact spatial
 ·exact order
 ·intro z hz P Az pd van agree many forced gap
  exact root z hz P Az pd van agree (fit_load f.WF lo hi f.k (uo3 f) Az many forced gap)
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,535,1932746697,588,278,428047,5490105294,(if q=1 then 7420754839 else 12097539475),0,0⟩
theorem u1f (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5957 16893 17757097921 139588733 q
   (36370671*q) (0x2c62ffdaa99c000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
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
theorem labels {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F<=42*q) (charge:uc1.charge f<279039)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z))
  (hl:5242874<=f.WF) (hu:kOZ f.WF f.k)
  (narrow43:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<428600)
  (gap: ∀ z∈S,80501<=G_val f.WF f.k (Az z)):
  S.card<=0x2c68af0bb140000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have onF (z:K) (hz:z∈S):Jsy (ubu f.F z) (P z)=0:=by
   rw[← (d z hz).message,← (d z hz).contact]
   unfold ubY.ubN.F
   exact (d z hz).D.hFvan
  have many (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[← (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[← (d z hz).fitSet]
   exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have hv:orderCount f.k 3<=93013:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<279039 at charge
   omega
  have cap:=uo3 f
  have profile:=u2k f.WF lo f.k cap (Az z₀) (many z₀ hz₀) (forced z₀ hz₀) (gap z₀ hz₀)
  obtain ⟨Q,E,cert⟩:=capture hq f lo hi hl hu height charge profile
  have back (z:K) (hz:z∈S\E):z∈S:=(Finset.mem_sdiff.mp hz).1
  have van (z:K) (hm:z∈S\E):triEval Q z (P z)=0:=by
   have hz:=back z hm
   exact cert.roots z (Finset.mem_sdiff.mp hm).2 (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[udz];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
    (ubm Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(5957:ℤ)*((Az z).card-(A:ℤ))<=139588733:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial
    (gap z hz) (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q (S\E) P Az (0x2c62ffdaa99c000*q):=
   .lineOrder Q 5957 16893 (36370671*q) 17757097921 139588733 (priceWitness q)
    (u1f q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van (fun z hz=>defBound z (back z hz))
  have good:=ticket.card_le hq (fun z hz=>deg z (back z hz)) (fun z hz=>many z (back z hz))
   (fun z hz=>agree z (back z hz)) (fun z hz=>bad z (back z hz))
  have total:S.card<=(S\E).card+E.card:=Finset.card_le_card_sdiff_add_card
  have exc:=cert.exceptions
  omega
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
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
 if k=0 then 5029 else if k=1 then 4269 else if k=2 then 3509 else 3778
def sourceWeight (t v:ℕ):ℕ:=10612948959+2058*v-760*t
noncomputable def orderCount (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
theorem uoZ (t v:ℕ) (ht:t<=629145):
  (sourceWeight t v:ℤ)=10612948959-760*(t:ℤ)+2058*(v:ℤ):=by
 unfold sourceWeight
 rw[Nat.cast_sub (by omega)]
 push_cast
 ring
private theorem uj1 (w s n:ℕ):
  moments w s n =
   (JrG w s n n 0,JrG w s n n 1,
    JrG w s n n 3,JrG w s n n 4):=by
 have a7: ∀ d∈Finset.range n,
   YQj w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd
  have ai:d<n:=Finset.mem_range.mp hd
  have a8:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt ai)
  have a9:JrH s n d=YQn s d:=by
   simp[JrH,YQn,a8]
  have ab:uqr w s n d=YQy w s d:=by
   simp[uqr,usn,YQy,a8,a9,YQn,
    Nat.mul_comm]
  simp[YQj,ukP,a9,ab]
 have h1:(moments w s n).1=JrG w s n n 0:=by
  unfold moments JrG
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,YQj w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[a7 d hd];rfl)
 have h2:(moments w s n).2.1=JrG w s n n 1:=by
  unfold moments JrG
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,YQj w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[a7 d hd];rfl)
 have h3:(moments w s n).2.2.1=JrG w s n n 3:=by
  unfold moments JrG
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,YQj w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[a7 d hd];rfl)
 have h4:(moments w s n).2.2.2=JrG w s n n 4:=by
  unfold moments JrG
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,YQj w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[a7 d hd];rfl)
 ext<;>assumption
private theorem uut:
  Jcl 5029 1524=33309538415/\JQS 5029 1524=0x75c67c1ce71b:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuu:
  Jcl 4269 1524=23418689035/\JQS 4269 1524=79299953487195:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuv:
  Jcl 3509 1524=15288942055/\JQS 3509 1524=44140853022235:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuw:
  Jcl 3778 1524=17965090169/\JQS 3778 1524=55034089536767:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuH:
  Jcl 5029 1523=33290746215/\JQS 5029 1523=0x75b29a947673:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuI:
  Jcl 4268 1523=23393958718/\JQS 4268 1523=79191973898305:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuJ:
  Jcl 3507 1523=15261752908/\JQS 3507 1523=44036459027447:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuK:
  Jcl 3775 1523=17924366274/\JQS 3775 1523=54867173372551:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
 (Jcl (depth k) 1524:ℤ)*((T:ℤ)+1)-q*JQS (depth k) 1524 -
  ((Jcl (depth k-k) 1523:ℤ)*((T:ℤ)-H+1) -
   q*JQS (depth k-k) 1523)
private def groupedCost (q T H:ℕ) (n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private theorem u2F (q T H:ℕ) (k:I->ℕ) (cap: ∀ i,k i<=3):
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
  JrG 1048575 1524 9884 1525 =
   ![1163575,1182192200,0,0x4676cbacdc494,0x13aae0513b6c21f1,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_mid:
  JrG 1048575 1524 9884 9883 =
   ![13905346,73854885188,0,77442375938865896,0x1bdaa46c5f1c5a9cf7,0,0,0]:=by
 apply udB 1048575 1524 9884 1525 4179 0 1524 0 1525 0 0 (by decide) _ _ u3A
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u3B:
  JrG 1048575 1524 9884 9884 =
   ![13906870,73869946880,0,77458169251394270,0x1bdccef321c589c2e9,0,0,0]:=by
 rw[show (9884:ℕ)=9883+1 by decide,JrM,source_mid]
 decide +kernel
private theorem ufc:
  moments 1048575 1524 9884 =
   (13906870,73869946880,77458169251394270,0x1bdccef321c589c2e9):=by
 rw[uj1,u3B];rfl
private theorem u1n:
  JrG 1048575 1523 9879 1524 =
   ![1162050,1179868100,0,0x4653552c2f65a,0x139dae79db1870a9,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEH:
  JrG 1048575 1523 9879 9878 =
   ![13889369,73731952148,0,77313471444982417,0x1bcb28448d8bcc4c73,0,0,0]:=by
 apply udB 1048575 1523 9879 1524 4177 0 1523 0 1524 0 0 (by decide) _ _ u1n
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u1o:
  JrG 1048575 1523 9879 9879 =
   ![13890892,73746996342,0,77329246409546964,0x1bcd51dea7de8411b5,0,0,0]:=by
 rw[show (9879:ℕ)=9878+1 by decide,JrM,uAEH]
 decide +kernel
private theorem ufa:
  moments 1048575 1523 9879 =
   (13890892,73746996342,77329246409546964,0x1bcd51dea7de8411b5):=by
 rw[uj1,u1o];rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*13906870-q*73869946880) -
  (((T:ℤ)+1)*77458169251394270-q*0x1bdccef321c589c2e9)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*13890892-q*73746996342) -
  (((T:ℤ)-H+1)*77329246409546964-q*0x1bcd51dea7de8411b5)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=23557989*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private theorem uuN (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (tHigh:t<=327599) (lower:0<=t) (gap:326401+2*v<=t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   (10612948959-760*(t:ℤ)+2058*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have a7:(t:ℤ)<=327599:=by exact_mod_cast tHigh
 have hl:(0:ℤ)<=(t:ℤ):=by exact_mod_cast lower
 have hg:326401+2*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0<=(n₀:ℤ):=by positivity
 have hn₁:0<=(n₁:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 rcases hq with rfl|rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2] <;>
  linarith only[hl,a7,hg,hn₀,hn₁,hv]
private theorem u2O (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (t n₀ n₁ v:ℕ) (ht:t<=629145) (tHigh:t<=327599) (lower:0<=t) (gap:326401+2*v<=t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q hq false t n₀ n₁ v tHigh lower gap
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q hq true t n₀ n₁ v tHigh lower gap
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin sourceDimension cofactorDimension groupedCost localCost
  push_cast
  ring
 have h₀:0<=42*(q:ℤ)-H:=by omega
 have h₁:0<=(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by omega
 have hR:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h|h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
 have a7:0<(42*(q:ℤ))*M H:=by rw[eq];exact hR
 exact pos_of_mul_pos_right a7 hp.le
private theorem upv (W q T:ℕ) (hW:1048575*9883<=W) (r:q*9883<=T+1):
  (YQd 1048575 W 1524 q T 9883 1:ℤ)=sourceDimension q T W:=by
 have h:=ulF 1048575 W 1524 q T 9883 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem upn (W WF q T H:ℕ) (a7:WF<=W) (hT:H<=T)
  (hW:1048575*9878<=W-WF) (r:q*9878<=T-H+1):
  (YQd 1048575 (W-WF) 1523 q (T-H) 9878 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 1523 q (T-H) 9878 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [a7,hT] at h
 unfold cofactorDimension
 linear_combination h
theorem u24 (q H WF:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (lo:5242874<=WF) (hl:5242874<=WF) (hi:WF<5570474) (k:I->ℕ) (cap: ∀ i,k i<=3)
  (gap:326401+2*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3)
  let T:=23557989*q
  (∑ i,Fintype.card (YMB (depth (k i)) 1524 q T)) +
    Fintype.card (JR4 wY (W-WF) 1523 q (T-H) 9878) <
   Fintype.card (JR4 wY W 1524 q T 9883) +
    ∑ i,Fintype.card (YMB (depth (k i)-k i) 1523 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3)
 let T:=23557989*q
 change (∑ i,Fintype.card (YMB (depth (k i)) 1524 q T)) +
   Fintype.card (JR4 wY (W-WF) 1523 q (T-H) 9878) <
  Fintype.card (JR4 wY W 1524 q T 9883) +
   ∑ i,Fintype.card (YMB (depth (k i)-k i) 1523 q (T-H))
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have a7:1048575*9883<=W:=by dsimp[W,sourceWeight];omega
 have a8:1048575*9878<=W-WF:=by dsimp[W,sourceWeight];omega
 have a9:WF<=W:=by omega
 have ab:q*9883<=T+1:=by unfold T;rcases hq with rfl|rfl<;>decide
 have ai:q*9878<=T-H+1:=by unfold T;rcases hq with rfl|rfl<;>omega
 have hloc (i:I):
   localCost q T H (k i) =
    (Fintype.card (YMB (depth (k i)) 1524 q T):ℤ) -
     Fintype.card (YMB (depth (k i)-k i) 1523 q (T-H)):=by
  have hd:depth (k i)<=5029:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have aj:q*(1524+2*depth (k i))<=T+1:=by
   unfold T;rcases hq with rfl|rfl<;>omega
  have hrc:q*(1523+2*(depth (k i)-k i))<=T-H+1:=by
   unfold T;rcases hq with rfl|rfl<;>omega
  have a:=udb _ _ _ _ aj
  have b:=udb _ _ _ _ hrc
  unfold localCost
  zify [hT] at a b
  linarith only[a,b]
 have low:=(uki 1048575 W 1524 q T 9883 (by decide) a7).1
 have high:=(uki 1048575 (W-WF) 1523 q (T-H) 9878 (by decide) a8).2
 have hp:=u2O q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
 have hlin:(YQd 1048575 (W-WF) 1523 q (T-H) 9878 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(YQd 1048575 W 1524 q T 9883 1:ℤ):=by
  rw[upv W q T a7 ab,upn W WF q T H a9 hT a8 ai,
   u2F q T H k cap]
  unfold margin at hp
  dsimp only[T]
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (YMB (depth (k i)) 1524 q T)) +
   Fintype.card (JR4 1048575 (W-WF) 1523 q (T-H) 9878) <
  Fintype.card (JR4 1048575 W 1524 q T 9883) +
   ∑ i,Fintype.card (YMB (depth (k i)-k i) 1523 q (T-H))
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
private theorem uqT (k:I->ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem urF (k:I->ℕ) (Az:Finset I) (forced: ∀ i,k i=3->i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=> ⟨forced i h,h⟩⟩
theorem upq (WF:ℕ) (k:I->ℕ) (Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have a7:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[a7,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem u2k (WF:ℕ) (lo:5242874<=WF) (k:I->ℕ) (cap: ∀ i,k i<=3)
  (Az:Finset I) (many:1476900<=Az.card) (forced: ∀ i,k i=3->i∈Az)
  (gap:90001<=G_val WF k Az):
  326401+2*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have a7:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card<=orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[upq,a7] at gap
 omega
theorem uAkj (WF:ℕ) (lo:5242874<=WF) (k:I->ℕ) (cap: ∀ i,k i<=3)
  (Az:Finset I) (many:1476900<=Az.card) (forced: ∀ i,k i=3->i∈Az)
  (narrow43:WF-5242874+4*orderCount k 0+2*orderCount k 1<428600):
  G_val WF k Az<=192199:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have a8:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card<=orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[upq,a8]
 omega
theorem fit_load (WF:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (cap: ∀ i,k i<=3)
  (Az:Finset I) (many:1476900<=Az.card) (forced: ∀ i,k i=3->i∈Az)
  (gap:90001<=G_val WF k Az):
  sourceWeight (WF-5242874) (orderCount k 3) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   9298-760*charge (k i)+(if k i=3 then 2058 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   9298*(Az.card:ℤ)-760*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,uqT,urF k Az forced,orderCount]
  ring
 have hW:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 rw[upq] at gap
 omega
theorem fit_order (k:I->ℕ) (cap: ∀ i,k i<=3)
  (Az:Finset I) (forced: ∀ i,k i=3->i∈Az) (ord:I->ℕ)
  (a7: ∀ i,resultantOrder (depth (k i)) (k i) 1524<=ord i):
  9298*(Az.card:ℤ)+764*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):9298+764*charge (k i)+(if k i=3 then 2058 else 0)<=
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 1524:ℤ)<=(ord i:ℤ):=by
   exact_mod_cast a7 i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
  uqT,urF k Az forced] at h
 rw[orderCount,mul_comm 9298 (Az.card:ℤ),mul_comm 2058]
 exact h
theorem weight_cap (WF v W:ℕ) (hi:WF<5872020) (hv:v<=93013)
  (hW:W<=sourceWeight (WF-5242874) v+1524*(WF-(wY-1))):
  W<=17677149693:=by
 change W<=sourceWeight (WF-5242874) v+1524*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Az:Finset I) (ord:I->ℕ)
  (hW:W<=sourceWeight (WF-5242874) (orderCount k 3)+1524*(WF-(wY-1)))
  (bounded:G_val WF k Az<=192199)
  (hord:9298*(Az.card:ℤ)+764*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ)<=
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(4649:ℤ)*((Az.card:ℤ)-1476900)<=
   215240795:=by
 have hg:=bounded
 rw[upq] at hg
 have hWs:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 change W<=_+1524*(WF-1048574) at hW
 omega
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
theorem uo3 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure Capture {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (Q:Jas (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree<=15979
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=23621997*q
 spatial:ubm Q wY<=
  sourceWeight (f.WF-5242874) (orderCount f.k 3)+1524*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 1524<=
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree<=wY →
  Jsy (ubu f.F z) P=0 →
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
  1476900<=Az.card->(∀ i,f.k i=3->i∈Az) →
  90001<=G_val f.WF f.k Az->triEval Q z P=0
theorem capture {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020) (hl:5242874<=f.WF) (band:f.WF<5570474)
  (height:mixed q f.F<=42*q)
  (profile:326401+2*orderCount f.k 3<=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=23557989*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3)
 let m:=fun i=> depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have excess:=Low35.u24 q H f.WF hq height lo hl band f.k (uo3 f) profile
 change (∑ i,Fintype.card (YMB (m i) 1524 q T)) +
   Fintype.card (JR4 wY (W-f.WF) 1523 q (T-H) 9878) <
  Fintype.card (JR4 wY W 1524 q T 9883) +
   ∑ i,Fintype.card (YMB (m i-f.k i) 1523 q (T-H)) at excess
 have exRows:Fintype.card (yRD Empty 1524 JB T H Empty.elim)=0:=by
  simp only[yRD,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:
   Fintype.card (yR7 Empty 1524 JB T H Empty.elim Empty.elim)=0:=by
  simp only[yR7,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
   (∑ i,Fintype.card (YMB (m i) 1524 q T)) +
    (∑ r:Empty,Fintype.card (ubo.Tests (m (r.elim:I))
     1524 (r.elim:ℕ) 9883 (T+1524*H))) +
    Fintype.card (yRD Empty 1524 JB T H Empty.elim) +
    Fintype.card (JR4 wY (W-wdeg wY f.F) 1523 q (T-mixed q f.F) 9878) <
   Fintype.card (JR4 wY W 1524 q T 9883) +
    (∑ i,Fintype.card (YMB (m i-f.k i) 1523 q (T-H))) +
    Fintype.card (yR7 Empty 1524 JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=1524) (q:=q) (T:=T) (H:=H) (J:=9883) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
   f.k m (Empty.elim:Empty->I) (Empty.elim:Empty->I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
   (fun r=> r.elim) (fun r=> r.elim) surplus
 have resultDegree:=udj.uq4 f.F (source q T u) 1524 9883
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
   (fun r=> r.elim) (fun r=> r.elim) u v proper resultDegree primary regular
   Empty.elim (fun r=> r.elim) (fun r=> r.elim)
 have he:E = ∅ :=by
  apply Finset.card_eq_zero.mp
  simpa only [Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using ecard
 have a7:T+1524*H<=23621997*q:=by
  calc
   T+1524*H<=T+1524*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1524 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,?_⟩
 constructor
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=> (seed j a).trans a7
 ·simpa only [Nat.mul_zero,zero_mul,Nat.add_zero] using spatial
 ·intro i
  simpa only [Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 ·intro z P Az pd van agree many forced gap
  have load:=fit_load f.WF lo hi f.k (uo3 f) Az many forced gap
  apply root z (by simp[he]) P Az pd van agree
  simp only[Nat.mul_zero]
  rw[← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact load
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,823,1914277507,591,207,428118,8453870449,(if q=1 then 10366050804 else 16506248675),0,0⟩
theorem u1f (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4649 15979 17677149693 215240795 q
   (23621997*q) (0x2c68af0bb140000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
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
theorem labels {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F<=42*q) (charge:uc1.charge f<279039)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z))
  (hl:5242874<=f.WF) (hu:f.WF<5570474)
  (a7:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<428600)
  (gap: ∀ z∈S,90001<=G_val f.WF f.k (Az z)):
  S.card<=0x2c68af0bb140000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have onF (z:K) (hz:z∈S):Jsy (ubu f.F z) (P z)=0:=by
   rw[← (d z hz).message,← (d z hz).contact]
   unfold ubY.ubN.F
   exact (d z hz).D.hFvan
  have many (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[← (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[← (d z hz).fitSet]
   exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have hv:orderCount f.k 3<=93013:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<279039 at charge
   omega
  have cap:=uo3 f
  have profile:=u2k f.WF lo f.k cap (Az z₀) (many z₀ hz₀) (forced z₀ hz₀) (gap z₀ hz₀)
  obtain ⟨Q,cert⟩:=capture hq f lo hi hl hu height profile
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[udz];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
    (ubm Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(4649:ℤ)*((Az z).card-(A:ℤ))<=215240795:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial
    (uAkj f.WF lo f.k cap (Az z) (many z hz) (forced z hz) a7) (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q S P Az (0x2c68af0bb140000*q):=
   .lineOrder Q 4649 15979 (23621997*q) 17677149693 215240795 (priceWitness q)
    (u1f q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van defBound
  exact ticket.card_le hq deg many agree bad
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
