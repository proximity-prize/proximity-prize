import ProximityPrize.SubmissionBinaryLower.ZSmallPrice63
import ProximityPrize.SubmissionBinaryLower.WindowCharge48
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430
set_option Elab.async false
set_option linter.all false
section UnitGroupOfShallow45
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open ucB (planeMap planeValue)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
private theorem vcap49 {e v:ℕ} (h:e+3*v<=275570):e+3*v<=275571/\v<=91857:=by omega
theorem uCiE (price:ujy.uAQv (AlgebraicClosure K)) (hq:q=1\/q=2) (window:ResidualWindow f)
  (geom:Geometry f) (derivativeGate:ujF.DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=522962)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:ubh d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:E) (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
    (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 by_cases large:1000000<S.card
 ·have ev:=uqZ window
  have agreement (t:K) (ht:t∈S):ueX.A6430<=(Az t).card:=by
   obtain ⟨u⟩:=native t ht
   rw[←u.fitSet]
   exact u.D.hAz_card
  have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
  have counts:=ueQ d cap
  have nn0:=counts.1
  have nn1:=counts.2.1
  have nn3:d.D.n3=(three f).card:=counts.2.2.2
  have nw:=d.weight
  have wl:=window.lower
  have ne:=ucu.uss d
  have basic:=uqc.uD2K s mid low.orderCap R T normal
  let h:=8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176
  have co:(h:ℤ)=8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176:=by
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact wl
   unfold h
   clear * - hw basic
   omega
  by_cases outer:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)\/8388608+160*(d.D.n3:ℤ)<=12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  ·rcases outer with band | band
   ·obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
     uAQc.uAGi hq f window.lower
      (le_trans window.weightCap (by decide)) window.height
      plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement gap hz d low s mid clean
      R T normal band den red stable large
    have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5929000000000000000*q):=
     SliceTicket.lineOrder Q 3028 15778 (476985971*q) 17046940729 316810419
      (uAQc.u7Y q)
      (uAQc.uAhd q hq) qn qd seed wt
      (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
    refine ⟨F,1,fun _=> S \ F,fun _=> 5929000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
    ·intro v hv
     by_cases he:v∈F
     ·exact Finset.mem_union_left _ he
     ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
    ·rw[Fin.sum_univ_one]
     unfold uhT escapeReserve denominatorReserve
     omega
   ·obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
     uAQd.uAGi hq f window.lower
      (le_trans window.weightCap (by decide)) window.height
      plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement gap hz d low s mid clean
      R T normal band den red stable large
    have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5929000000000000000*q):=
     SliceTicket.lineOrder Q 2456 15498 (413609423*q) 16741442413 365436545
      (uAQd.u7Y q)
      (uAQd.uAhd q hq) qn qd seed wt
      (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
    refine ⟨F,1,fun _=> S \ F,fun _=> 5929000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
    ·intro v hv
     by_cases he:v∈F
     ·exact Finset.mem_union_left _ he
     ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
    ·rw[Fin.sum_univ_one]
     unfold uhT escapeReserve denominatorReserve
     omega
  push Not at outer
  obtain ⟨small1,small2⟩:=outer
  have wld:5242874<=d.D.W_F:=by rw[d.weight];exact wl
  have room:110*d.D.n0+175*d.D.n1+85*h<20971520+690*d.D.n3:=by
   clear * - small1 co wld;omega
  have space:12*(d.D.W_F-5242874)+20*d.D.n0+21*(d.D.n1+h)<4*2097152+160*d.D.n3:=by
   clear * - small2 co wld;omega
  have upper:8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1<=h+2097176:=by
   clear * - co wld
   omega
  have lowerN:d.D.n1+h<=424000:=by
   have vcut:16*d.D.n3<=h:=by unfold h;omega
   clear * - room space vcut co wld
   omega
  let AtSite:=fun outside:Finset (AlgebraicClosure K)=>
   ∀ x∈outside,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x) /\
    ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0
  have bound:d.D.W_F-5242874<=421126:=by
   have hi:f.WF<=5664000:=le_trans window.weightCap (by decide)
   rw[d.weight]
   exact Nat.sub_le_sub_right hi 5242874
  have loc:=umy.uCPH s mid low.orderCap R T normal bound h upper lowerN space
  have bounds (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):=
   ujy.uD19 (ujy.uCWz price) s mid low.orderCap R T normal outside common h upper lowerN loc.1 room space
  have band (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):
     110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)<=20971520+690*(d.D.n3:ℤ) /\ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ) /\ 3*((d.D.W_F:ℤ)-5242874)<=3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4 /\ 70*(d.D.n1:ℤ)+32*(2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ))+70*(outside.card:ℤ)<=35*((8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+1024):=by
   have pay:=bounds outside common
   clear * - pay co small1 small2 wld loc
   omega
  obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
   uACz.uAGi hq f window.lower
    (le_trans window.weightCap (by decide)) window.height
    plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement S (Finset.Subset.refl _)
    (by intro t ht;norm_num) gap
    hz d low s mid clean R T normal band den red stable large
  have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5926000000000000000*q):=
   SliceTicket.lineOrder Q 2174 15820 (685063456*q) 16793281311 220308999
    (uACz.u7Y q)
    (by rcases hq with rfl | rfl<;>decide +kernel) qn qd seed wt
    (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
    (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨F,1,fun _=> S \ F,fun _=> 5926000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
  ·intro v hv
   by_cases he:v∈F
   ·exact Finset.mem_union_left _ he
   ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
  ·rw[Fin.sum_univ_one]
   unfold uhT escapeReserve denominatorReserve
   omega
 ·refine ⟨S,0,Fin.elim0,Fin.elim0,fun i=> Fin.elim0 i,Finset.subset_union_left,fun i=> Fin.elim0 i,?_⟩
  simp only[Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  unfold uhT escapeReserve denominatorReserve
  omega
end
section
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
set_option maxHeartbeats 260000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
open ucD ucP udk ucn
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {P:K[X]} {Az:Finset I}
private theorem odd44 (D:ubN) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x /\
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have b:D.f0.coeff 3=(D.Bj 1).comp (X^2):=D.uqE 1
 have a:D.f0.coeff 5=(D.Bj 2).comp (X^2):=D.uqE 2
 rw[coeff_map,coeff_map,ulj,ulj,b,a]
 exact ⟨rfl,rfl⟩
private theorem uATA (v:K[X]) (x:K) (n:v≠0) (h:2<= v.rootMultiplicity x):
  v.eval x=0/\v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
private theorem uBNu (D:ubN) (x y:K)
  (a:(D.gj 2).eval x=0) (b:(D.gj 1).eval x=0)
  (low:((shiftBi x y D.f1).coeff 0).coeff 0=0):
  D.f1.map (evalRingHom x)=0:=by
 have c:D.f1.map (evalRingHom x)=C ((D.gj 0).eval x):=by
  rw[D.umE,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,Polynomial.coe_evalRingHom,a,b]
  simp
 have z:(residue (shiftBi x y D.f1)).coeff 0=0:=by
  rw[residue,coeff_map,Polynomial.coe_evalRingHom,←coeff_zero_eq_eval_zero,low]
 rw[urd,c,taylor_C,coeff_C_zero] at z
 rw[c,z,Polynomial.C_0]
noncomputable def shallowOnes {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=1/\exceptional f i /\
  (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0
theorem uir {i:I}:
  i∈shallowOnes f↔f.k i= 1/\exceptional f i /\
  (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0:=by
 simp only[shallowOnes,Finset.mem_filter,Finset.mem_univ,true_and]
theorem uAzw (d:NativeAt f z P Az) (i:I) (two:d.D.k i=1)
  (bn:d.D.gj 1≠0)
  (a:2<=(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:1<=(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)):i∈shallowOnes f:=by
 let x:=BinaryIRSProfile.domain i
 obtain ⟨v₂,w₂⟩:=uATA _ _ d.D.ucc a
 have v₁:=(rootMultiplicity_pos bn).mp b
 have l:=(d.D.unm i).2 0 0 (by rw[two];decide)
 exact uir.mpr ⟨by rw[←d.orders,two],
  (d.slopeFibre i).mp (uBNu d.D x (d.D.y i) v₂ v₁ l),
  (d.oddStable i 5 (Or.inr rfl)).mp ((odd44 d.D x).2.trans w₂)⟩
noncomputable def udc {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2/\exceptional f i /\
  ((evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 \/
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0)
theorem ukj {i:I}:
  i∈udc f↔f.k i=2/\exceptional f i /\
  ((evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 \/
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0):=by
 simp only[udc,Finset.mem_filter,Finset.mem_univ,true_and]
theorem uAzx (d:NativeAt f z P Az) (i:I) (two:d.D.k i=2)
  (bn:d.D.gj 1≠0)
  (a:1<=(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:2<=(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)):i∈udc f:=by
 let x:=BinaryIRSProfile.domain i
 have v₂:=(rootMultiplicity_pos d.D.ucc).mp a
 obtain ⟨v₁,w₁⟩:=uATA _ _ bn b
 have l:=(d.D.unm i).2 0 0 (by rw[two];decide)
 exact ukj.mpr ⟨by rw[←d.orders,two],
  (d.slopeFibre i).mp (uBNu d.D x (d.D.y i) v₂ v₁ l),
  Or.inl ((d.oddStable i 3 (Or.inl rfl)).mp ((odd44 d.D x).1.trans w₁))⟩
theorem uAzv (d:NativeAt f z P Az) (i:I) (two:f.k i=2) (ex:exceptional f i)
 (a:2<=(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)):i∈udc f:=by
 obtain ⟨_,w₂⟩:=uATA _ _ d.D.ucc a
 exact ukj.mpr ⟨two,ex,
  Or.inr ((d.oddStable i 5 (Or.inr rfl)).mp ((odd44 d.D _).2.trans w₂))⟩
noncomputable def umK {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 udc f ∪ shallowOnes f
noncomputable def utI {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (shallowOnes f).filter fun i=> (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 4=0 /\
    (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0
theorem hit54 (d:NativeAt f z P Az) (i:I) (two:d.D.k i=1)
  (bn:d.D.gj 1≠0)
  (a:2<=(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:2<=(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i))
  (c:(d.D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0):i∈utI f:=by
 let x:=BinaryIRSProfile.domain i
 obtain ⟨_,w₁⟩:=uATA _ _ bn b
 exact Finset.mem_filter.mpr ⟨uAzw d i two bn a (by omega),(d.oddStable4 i).mp c,
   (d.oddStable i 3 (Or.inl rfl)).mp ((odd44 d.D x).1.trans w₁)⟩
theorem uASc (f:Model u₀ u₁ q):
  ∃ S ⊆ umK f,S.card=min 45000 (umK f).card /\
   min 45000 (utI f).card<=(S ∩ utI f).card:=by
 have h:utI f⊆umK f:=by
  intro i hi
  exact Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 obtain ⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 45000 (utI f).card)
 obtain ⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card<=min 45000 (umK f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact ⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def uhD {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (uASc f).choose
theorem u2y:uhD f ⊆ umK f:=(uASc f).choose_spec.1
theorem u2x:(uhD f).card=min 45000 (umK f).card:=
 (uASc f).choose_spec.2.1
noncomputable def uh6 {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uhD f ∩ utI f
theorem uDit:min 45000 (utI f).card<=(uh6 f).card:=
 (uASc f).choose_spec.2.2
noncomputable def uno {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uhD f ∩ shallowOnes f
noncomputable def uiB {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uhD f ∩ udc f
noncomputable def ukc {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uno f \ uh6 f
theorem uDiv:uh6 f ⊆ uno f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem uAX7:(uno f).card=(ukc f).card+(uh6 f).card:=
 (Finset.card_sdiff_add_card_eq_card uDiv).symm
theorem ur5:
  uhD f=uiB f ∪ uno f:=by
 rw[uiB,uno,←Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr u2y).symm
theorem uASu:
  (uhD f).card=(uiB f).card+(uno f).card:=by
 rw[ur5]
 apply Finset.card_union_of_disjoint
 refine Finset.disjoint_left.mpr ?_
 intro i hi hj
 have two:=(ukj.mp (Finset.mem_inter.mp hi).2).1
 have one:=(uir.mp (Finset.mem_inter.mp hj).2).1
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucZ
open ucK ucz ujb
open udC ueF ufW ucV
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubx (linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ucb
theorem uABz {u₀ u₁:I-> K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I) (hsh:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 (3) H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 obtain ⟨one,bad,top⟩:=uir.mp hsh
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,←f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=ueK.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have max_deg:L.natDegree<=3:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[←form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree<=5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  omega
 have hs (b:ℕ):(L.coeff b).natDegree<= H:=
  ueK.u1F f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0/\b<=3/\j<= H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
theorem uACU {u₀ u₁:I-> K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I) (hsh:i∈utI f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 (1) H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 obtain ⟨sh,top4,top3⟩:=Finset.mem_filter.mp hsh
 obtain ⟨one,bad,top⟩:=uir.mp sh
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,←f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=ueK.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have max_deg:L.natDegree<=1:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[←form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree<=5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  have no (r:ℕ) (hr:0<r) (z:(evalXAt (f.F.coeff 0) x).coeff r=0):
    (evalXAt (f.F.coeff 0) x).natDegree≠r:=by
   intro eq
   rw[←eq,coeff_natDegree] at z
   rw[leadingCoeff_eq_zero.mp z,natDegree_zero] at eq
   omega
  have h4:=no 4 (by decide) top4
  have h3:=no 3 (by decide) top3
  rw[one] at d
  omega
 have hs (b:ℕ):(L.coeff b).natDegree<= H:=
  ueK.u1F f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0/\b<=1/\j<= H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
private theorem uDh3 {R:Type*} [CommRing R] (p:R[X]) (x:R) (n k:ℕ)
  (d:p.natDegree< n):
  (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)):=by
 nth_rw 1 [p.as_sum_range' n d]
 simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
private theorem uBjv (p:K[X][X]) (x:K[X]) (de:p.natDegree<=5):
  (taylor x p).coeff 3=p.coeff 3:=by
 rw[uDh3 _ _ 6 _ (de.trans_lt (by decide))]
 have four:(4:K[X])=0:=by
  rw[show (4:K[X])=2*2 by ring,CharTwo.two_eq_zero,zero_mul]
 have ten:(10:K[X])=0:=by
  rw[show (10:K[X])=2*5 by ring,CharTwo.two_eq_zero,zero_mul]
 simp only[Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
  show Nat.choose 0 3=0 by decide,show Nat.choose 1 3=0 by decide,
  show Nat.choose 2 3=0 by decide,show Nat.choose 3 3=1 by decide,
  show Nat.choose 4 3=4 by decide,show Nat.choose 5 3=10 by decide,
  Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,four,ten,mul_zero,
  Nat.sub_self,pow_zero,mul_one,zero_add,add_zero]
theorem uCBC {u₀ u₁:I-> K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I) (one:f.k i=2) (bad:ueK.exceptional f i)
  (top:(evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0):
  ∃ L:Fibre K,L≠0/\Bounds L 0 (1) H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,←f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=ueK.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have max_deg:L.natDegree<=1:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[←form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree<=5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  rw[one] at d
  omega
 have hs (b:ℕ):(L.coeff b).natDegree<= H:=
  ueK.u1F f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0/\b<=1/\j<= H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
theorem uxN {u₀ u₁:I-> K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I) (hi:i∈udc f):
  ∃ r:ℕ,r≤5/\∃ L:Fibre K,L≠0/\Bounds L 0 1 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^r*L:=by
 obtain ⟨two,bad,alt⟩:=ukj.mp hi
 rcases alt.symm with top|hc
 ·obtain ⟨L,n,b,h⟩:=uCBC f height i two bad top
  rw[two] at h
  exact ⟨3,by decide,L,n,b,h⟩
 refine ⟨4,by decide,?_⟩
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,←f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L₀,deg₀,lc,form₀⟩:=ueK.tail_data f i bad
 rw[two] at deg₀ form₀
 change g=X^3*L₀ at form₀
 have h0c:L₀.coeff 0=0:=by
  have h:g.coeff 3=0:=(uBjv _ y (natDegree_map_le.trans (f.degree 0))).trans hc
  rw[form₀,show (3:ℕ)=0+3 by decide] at h
  simpa only [coeff_X_pow_mul] using h
 let L:=L₀.divX
 have hdiv:L₀=X*L:=by
  simpa only [L,h0c,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add L₀).symm
 have deg:L.natDegree<=1:=by
  rw[show L=L₀.divX from rfl,natDegree_divX_eq_natDegree_tsub_one]
  omega
 have form:g=X^4*L:=by
  rw[form₀,hdiv,←mul_assoc,←pow_succ]
 have hn₀:L₀≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have hn:L≠0:=fun h=> hn₀ (by rw[hdiv,h,mul_zero])
 have hs (b:ℕ):(L.coeff b).natDegree<= H:=
  by
   rw[show L=L₀.divX from rfl,coeff_divX]
   apply ueK.u1F f i height bad L₀
   rw[two]
   exact form₀
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0/\b<=1/\j<= H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
end ProximityPrize.SubmissionBinaryLower.uda
end
end UnitGroupOfShallow45
section UnitBetaDirectBase6436
namespace ProximityPrize.SubmissionBinaryLower.ufn
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
abbrev A6430:ℕ:=1476980
end ProximityPrize.SubmissionBinaryLower.ufn
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADf
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
open ucZ
open udR
open ucF (cut)
open udH (diagonalTop)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
private theorem uDcB:
  affineMoments 1048575 2258 4504 2259 =
   ![2552670,3842619240,0,4029272548273380,6824580378638037375,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDce:
  affineMoments 1048575 2258 4504 4505 =
   ![7625261,20995586268,0,22015439223971108,69880782939517903440,0,0,0]:=by
 apply udB 1048575 2258 4504 2259 1123 0 2258 0 2259 0 0 (by decide) _ _ uDcB
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDci:
  affineMoments 1048575 2258 4504 6763 =
   ![10174543,34397587375,1920034979,36068438697224086,144516916363653291130,11341423796603974778,10816038001997,2168200456581]:=by
 apply udB 1048575 2258 4504 4505 1129 1 2257 2 2257 2 (-2) (by decide) _ _ uDce
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2258 4504 6763 =
   ![10174543,34397587375,1920034979,36068438697224086,144516916363653291130,11341423796603974778,10816038001997,2168200456581]:=
 uDci
private theorem uBew:
  affineMoments 1048575 2257 4500 2258 =
   ![2550411,3837518418,0,4023923956395141,6812503258176973713,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBfQ:
  affineMoments 1048575 2257 4500 4500 =
   ![7611726,20937171706,0,21954187192430812,69612967602938819488,0,0,0]:=by
 apply udB 1048575 2257 4500 2258 1121 0 2257 0 2258 0 0 (by decide) _ _ uBew
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfR:
  affineMoments 1048575 2257 4500 4501 =
   ![7613983,20947328206,0,21964837041872416,69660891925426037488,0,0,0]:=by
 rw[show (4501:ℕ)=4500+1 by decide,momentsNext,uBfQ]
 decide +kernel
private theorem uBfY:
  affineMoments 1048575 2257 4500 6757 =
   ![10161007,34326419646,1917483440,35993814016148304,144108589979552758484,11317301669885224996,10793033321856,2164357841856]:=by
 apply udB 1048575 2257 4500 4501 1128 1 2257 2 2255 2 (-2) (by decide) _ _ uBfR
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfZ:
  affineMoments 1048575 2257 4500 6758 =
   ![10161008,34326426403,1917485697,35993821101367322,144108637854377663110,11317317661224548622,10793048572405,2164362935905]:=by
 rw[show (6758:ℕ)=6757+1 by decide,momentsNext,uBfY]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2257 4500 6758 =
   ![10161008,34326426403,1917485697,35993821101367322,144108637854377663110,11317317661224548622,10793048572405,2164362935905]:=
 uBfZ
open ucT.Weighted udo
abbrev base:ℕ:=1410
abbrev slopeCap:ℕ:=2258
abbrev regularDepth:ℕ:=1002
abbrev threeDepth:ℕ:=842
abbrev finiteDepth:ℕ:=120
abbrev ordinateCap:ℕ:=4504
abbrev priceDegree:ℕ:=13536
abbrev priceWeight:ℕ:=14752202695
abbrev priceGap:ℕ:=192568999
abbrev auxSeed (q:ℕ):=785226102*q
abbrev priceSeed (q:ℕ):=785320938*q
abbrev priceBudget (q:ℕ):=5939900000000000000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,737,11375154584,83,159,428246,7563132711,(if q=1 then 18936190143 else 34091890644),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance base priceDegree priceWeight priceGap q (priceSeed q)
   (priceBudget q) (usQ q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
  auxSeed q+slopeCap*H<= priceSeed q:=by
 simp only[auxSeed,slopeCap,priceSeed]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5664000) (three:nFinite<=45000) (hv:nThree<=91857)
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)):
  W<= priceWeight:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1<=2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three hv ⊢
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
 omega
theorem ufv (W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*regularDepth*nReg<= sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
  (full:nFinite<= fitFinite+45000) (wf:1048574<= WF)
  (gap:G<80501) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*threeDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge<= lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<= priceGap:=by
 have sp:1<=2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=by
  simp only[base,A6430,regularDepth,threeDepth,finiteDepth]
  omega
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only[base,A6430,threeDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
 omega
open uld (finiteOnes uAAl)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open udC ueF
open ucb ucF uby
open uda
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
open udH (udb)
open ueS ucV
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then threeDepth else 0) +
  (if i∈uhD f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uhD f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uhD f).card
private theorem uxb {J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A->(i∈F↔i∈M)) (many:A6430≤ A.card):
  sourceWeight R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0))) =
   ((if i∈A then 2*base else 0)+(if i∈R then 2*regularDepth else 0) +
    (if i∈B then 2*threeDepth else 0)+(if i∈F then 2*finiteDepth else 0)):=by
  by_cases hi:i∈A
  ·simp only[ite_eq_left hi];split_ifs<;>rfl
  ·have nb:i ∉ B:=fun h=> hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,sourceWeight,base,A6430,regularDepth,threeDepth,finiteDepth]
 dsimp only[A6430] at many
 omega
theorem upI {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[← d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<= Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
  (eq:resultantOrder (1410+r+t+b) k slopeCap<= l+2*r):
  (2*1410:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)<= l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i≤3)
  (L:I->ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap ≤
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ uhD f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈uhD f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)<= L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then threeDepth else 0) (if i∈uhD f then finiteDepth else 0)
   (L i) (cap i) (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,slopeCap,regularDepth,threeDepth,finiteDepth,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[← Finset.sum_filter,← Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  ← Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev Site46 (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def ui7 {n₁ n₂ n₄:ℕ}:Site46 n₁ n₂ n₄->ℕ:=Sum.elim (fun _=> 3) (fun _=> 1)
def SurplusAt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 2412 s 1002 J (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 120)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 120) ui7)
def NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2 /\
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=2412/\missed f i marks=1002:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht | h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uhD f):missed f i marks=120:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht | h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J T:ℕ)
  (h: ∀ i,m i=2412):
  (∑ i,Fintype.card (ubo.Tests (m i) s 1002 J T)) =
   Fintype.card R*Fintype.card (ubo.Tests 2412 s 1002 J T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<= H) (i:I) (hi:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 3 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=uABz f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1<= s) (hH:H<= T) (room:4<= J+s)
  (height:mixed q f.F<= H) (wf:wY-1<= f.WF) (surplus:SurplusAt f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree≤ J+4*s /\
   E.card≤(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) /\
   ubm Q wY+2*regularDepth*(regular f).card<= W f marks+s*(f.WF-(wY-1)) /\
   (∀ i,resultantOrder (primary f i marks) (f.k i) s≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0)) /\
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ wY->evalContact (ubu f.F z) P=0 ->
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:Site46 (ukc f).card (uiB f).card (uh6 f).card->I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (ukc f).card (uiB f).card (uh6 f).card):
   ∃ r:ℕ,r≤5/\∃ L:Fibre K,L≠0/\Bounds L 0 (ui7 i) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Fibre K)^r*L:=by
  cases i with
  | inl a=> exact ⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=> cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=uACU f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=> exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
    (∑ j,Fintype.card (ubo.Tests (primary f (r j) marks) s 1002 J (T+s*H))) +
    Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 120)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 120) ui7):=by
  rw[uzc _ s J _ (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(1002:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i/\1002=missed f i marks)\/(∃ j,e j=i/\120=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD f
  ·have hmiss:=(uyf (marks:=marks) f i hf).symm
   rw[ur5] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈uh6 f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[missed,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=uti
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 1002) (fun _=> 120) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=> (ueH (marks:=marks) f _ (rmem i)).1)
  (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.1)
  L ui7 (fun i=> by cases i<;>simp[ui7]<;>omega) Ln erle Lb Lf (by
   intro i
   cases i with
   | inl a=> exact (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=> cases t with
    | inr c=> exact (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=> exact (ukj.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) budget
 rw[Fintype.card_fin] at loss
 exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩
noncomputable def uo2 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=slopeCap
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 2412 s 1002 J (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 120)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 120) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < uo2 f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2258:ℤ)*(T+1)-q*localMoment m 2258 -
  ((rankKerD (m-k) 2257:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2257)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 1410 2
 let a:=primaryCost q T H 1410 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 1410 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2252 3-c)+nReg*(primaryCost q T H 2412 2-c) +
  nFin*(primaryCost q T H 1530 2-c)+nSh*(primaryCost q T H 1530 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i≤3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=primaryCost q T H 1410 2
 let a:=primaryCost q T H 1410 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 1410 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2252 3-c else 0) +
    (if i∈regular f then primaryCost q T H 2412 2-c else 0) +
    (if i∈uiB f then primaryCost q T H 1530 2-c else 0) +
    (if i∈uno f then primaryCost q T H 1530 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈uiB f
  ·obtain ⟨kd,ex,_⟩:=ukj.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=> (Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ uno f:=fun h=> (by decide:(2:ℕ)≠1)
    (kd.symm.trans (uir.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,ur5,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈uno f
  ·obtain ⟨kd,ex,_⟩:=uir.mp (Finset.mem_inter.mp sh).2
   simp[primary,ur5,three,regular,kd,deep,sh,c,a,base,finiteDepth]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,ur5,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H<= T)
  (p:q*(2258+2*m)<= T+1) (c:q*(2257+2*(m-k))<= T-H+1):
  (Fintype.card (Seeds m 2258 q T):ℤ)-Fintype.card (Seeds (m-k) 2257 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=udb m 2258 q T p
 have b:=udb (m-k) 2257 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H≤42*q) (cap: ∀ i,f.k i≤3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2258 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2257 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<= T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
   H<= T/\q*(2258+2*m)<= T+1/\q*(2257+2*(m-k))<= T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2258 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 2257 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[← uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,← Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1))=285360:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*(i:ℤ)+6762+5*i+1))=2068024880:=by
 decide +kernel
private theorem uzZ (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=> 120)):ℤ) -
   Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=> 120) (fun _=> 3)) <=
   n*(856080*((T:ℤ)+1)+2068024880*H):=by
 have single:
   (∑ i:Fin 120,(((ugH 2258 6762 T H i.val).card:ℤ)-(ugN 2258 6762 T H 3 i.val).card)) <=
    856080*((T:ℤ)+1)+2068024880*H:=by
  have hsum:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
    856080*((T:ℤ)+1)+2068024880*H:=by
   have hsplit:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(3*(i:ℤ)+6762+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=6762+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2258:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=> 120)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugH 2258 6762 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=> 120) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugN 2258 6762 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*(i:ℤ)+6762+5*i+1))=2033491080:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=> 120)):ℤ) -
   Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=> 120) (fun _=> 1)) <=
   n*(285360*((T:ℤ)+1)+2033491080*H):=by
 have single:
   (∑ i:Fin 120,(((ugH 2258 6762 T H i.val).card:ℤ)-(ugN 2258 6762 T H 1 i.val).card)) <=
    285360*((T:ℤ)+1)+2033491080*H:=by
  have hsum:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
    285360*((T:ℤ)+1)+2033491080*H:=by
   have hsplit:(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6762+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 120,((2258:ℤ)+2*i+1)*(1*(i:ℤ)+6762+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uza];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<= T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=6762+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2258:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2258 6762 T H (fun _=> 120)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugH 2258 6762 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2258 6762 T H (fun _=> 120) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 120,((ugN 2258 6762 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<= T):
  (Fintype.card (ud2 (Site46 n₁ n₂ n₄) 2258 6762 T H (fun _=> 120)):ℤ) -
   Fintype.card (ud7 (Site46 n₁ n₂ n₄) 2258 6762 T H (fun _=> 120) ui7) <=
   n₁*(856080*((T:ℤ)+1)+2068024880*H) +
   n₂*(285360*((T:ℤ)+1)+2033491080*H) +
   n₄*(285360*((T:ℤ)+1)+2033491080*H):=by
 have a:=uzZ n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=> rhs;rw[Fintype.card_sigma]
 conv_lhs=> lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[Site46,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[←add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 8367776207-2004*(n₀+n₁+E)-320*n₃+240*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=785226102*q
 (W+1)*((T+1)*10174543-q*34397587375-h*1920034979) -
  (T+1)*36068438697224086+q*144516916363653291130+h*11341423796603974778 -
  tau*((T+1)*1920034979-q*10816038001997-h*2168200456581)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=785226102*q
 (W-WF+2)*((T-H+1)*10161008-q*34326426403-h*1917485697) -
  (T-H+1)*35993821101367322+q*144108637854377663110+h*11317317661224548622 -
  tau*((T-H+1)*1917485697-q*10793048572405-h*2164362935905)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=785226102*q
 let c:=primaryCost q T H 1410 2
 let a:=primaryCost q T H 1410 1
 2097152*c+n₀*(primaryCost q T H 1410 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2252 3-c)+nReg*(primaryCost q T H 2412 2-c) +
  f*(primaryCost q T H 1530 1-a) +
  nReg*2945880*((T:ℤ)+2258*H+1)+f*(856080*((T:ℤ)+1)+2068024880*H)-r₄*(570720*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(4504+2258)+2258*tau<= affineWeight n₀ n₁ n₃ E f) /\
 (1048575*(4504+2258-5)+2257*tau<= affineWeight n₀ n₁ n₃ E f-(t+5242874)) /\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau /\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
  (_lo:5*q<= H) (hi:H<=42*q) (seed:h+5*q<= H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:AffinePass q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   h*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (uhD f).card (uh6 f).card tau
private theorem uf1 (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
  (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1<=2*(base*A6430+(regularDepth*r+threeDepth*n₃)+finiteDepth*f):=
  (by decide:1<=2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth]
 omega
private theorem uzg (q W WF tau:ℕ) (n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
  (pass:AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(4504+2258)+2258*tau<= W/\1048575*(4500+2257)+2257*tau<= W-WF/\WF<= W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<= H):
  q*(4504+2258)+h*2258<= auxSeed q+1/\q*(4504+2258-5)+h*2257<= auxSeed q-H+1/\H<= auxSeed q:=by
 rcases hq with rfl | rfl<;>simp only[auxSeed]<;>omega
private theorem upv (q h W tau:ℕ):
  rectangleDimension 1048575 W 2258 q (auxSeed q) 4504 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,auxSeed]
private theorem upn (q H h W WF tau:ℕ) (hWF:WF<= W) (hH:H<= auxSeed q):
  rectangleDimension 1048575 (W-WF) 2257 q (auxSeed q-H) 4500 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem uzH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<= count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=ucg.sum_by_k (Finset.univ:Finset I) f.k cap (fun _=> 1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold exceptionalCount
 omega
private theorem uzd (W WF:ℤ) (q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ) (part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=affineWeight n₀ n₁ n₃ E f) (tw:WF=t+5242874):
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*affineDebt q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem umo:
  rankKerD 1408 2257=2705009472/\localMoment 1408 2257=5119566692064:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  rankKerD 1409 2257=2709182930/\localMoment 1409 2257=5129033268505:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  rankKerD 1410 2257=2713360055/\localMoment 1410 2257=5138511733360:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  rankKerD 1410 2258=2714354810/\localMoment 1410 2258=5141692296680:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usM:
  rankKerD 2410 2257=8892388651/\localMoment 2410 2257=22152670509500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  rankKerD 2412 2258=8911990203/\localMoment 2412 2258=22216442870532:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usO:
  rankKerD 2252 2258=7634311528/\localMoment 2252 2258=18284179914877:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usN:
  rankKerD 2249 2257=7608929250/\localMoment 2249 2257=18206034799875:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  rankKerD 1530 2258=3242703930/\localMoment 1530 2258=6368683792290:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem usL:
  rankKerD 1528 2257=3232287652/\localMoment 1528 2257=6342919449614:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  rankKerD 1529 2257=3236908290/\localMoment 1529 2257=6353875910415:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=auxSeed q
  primaryCost q T H 1530 2-primaryCost q T H 1410 2 +
   (285360*((T:ℤ)+1)+2033491080*H) <=
  primaryCost q T H 1530 1-primaryCost q T H 1410 1 +
   (856080*((T:ℤ)+1)+2068024880*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[auxSeed,primaryCost,umq.1,umq.2,usL.1,usL.2,
   umo.1,umo.2,umn.1,umn.2,localBaseS.1,localBaseS.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q)
  (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=by
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=auxSeed q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let n₄:=(uh6 f).card
 let nF:=(uhD f).card
 let nE:=exceptionalCount f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=uzH cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF:=
  uf1 nR n₀ n₁ n₃ nE nF part
 obtain ⟨sr,cr,hW⟩:=uzg q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H<=42*q:=height
 obtain ⟨sT,cT,hT⟩:=seed_room q H h hq Hhi seed
 have src:=(ufl 1048575 wt 2258 q T 4504 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2257 q (T-H) 4500 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.Tests 2412 2258 1002 4504 (T+2258*H)):ℤ)
   = 2945880*((T:ℤ)+2258*H+1):=by
  rw[ubo.card_tests 2412 2258 1002 4504 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,Nat.cast_mul,Nat.cast_add]
 have zt:0<= t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[← uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 2258-1=2257 by decide,show 4504-4=4500 by decide,
  show 4504+2258=6762 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[uASu,Nat.cast_add] at positive
 rw[rr]
 rw[uAX7,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
def uos (q:ℕ) (corner:Fin 3) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 rawMargin q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] rankKerD localMoment in
theorem ux3 (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E) (htau:0<= tau)
  (hf:0<= f) (hr:0<= r₄) (hfail:uos q corner t n₀ n₁ n₃ E f r₄ tau<=0):
  -1046757279222+4000000*t+6291243*n₀+3002490*n₁-3936928*n₃-1003588*tau+113583*f+449343*r₄-283376*E<=0:=by
 rcases hq with rfl | rfl<;>fin_cases corner <;>
  norm_num[rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,localBaseC.1,localBaseC.2,
   localBaseS.1,localBaseS.2,usM.1,usM.2,localRegS.1,localRegS.2,
   usO.1,usO.2,usN.1,usN.2] at hfail <;>
  linarith only[hfail,hn0,hn1,hn3,hE,htau,hf,hr]
private theorem paid42 (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ} (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E)
  (htau:0<= tau) (hf:0<= f) (hr:0<= r₄)
  (tauCap:tau<=421126)
  (hh:3993024*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E):0<uos q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! bad
 have hc:=ux3 q hq corner hn0 hn1 hn3 hE htau hf hr bad
 linarith only[hc,hh,htau,hf,hr,hE,hn0,hn1,hn3,tauCap]
theorem uxc (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<= t) (hthi:t<=421126)
  (hn0:0<= n₀) (hn1:0<= n₁) (hn3:0<= n₃) (hE:0<= E) (htau0:0<= tau)
  (h01:t+2*(n₀+n₁)<=522962) (hEn3:E+n₃<=275571) (htau_le:tau<= t)
  (hf:0<= f) (hr:0<= r₄)
  (mid47:1000*t+1317*(n₀+n₁)<=319855000+1145*n₃) (ev47:E+3*n₃ <=275571)
  (hineq:3993024*262144+10000000+1003588*tau<=4000000*t+6291243*n₀+3002490*n₁-3936928*n₃+113582*f+449342*r₄-283376*E):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight; omega
 ·unfold affineWeight; omega
 ·exact ⟨paid42 q hq 0 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) hineq,
   paid42 q hq 1 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) hineq,
   paid42 q hq 2 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) hineq⟩
private theorem uzL {u₀ u₁:I->K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+priceBudget q <=
   5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q:=by
 unfold escapeReserve denominatorReserve
 simp only[priceBudget]
 omega
private theorem uxt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5664000)
  (height:mixed q f.F<=42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤275571)
  (smallOnes:count f.k 1<=261481)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have many: ∀ z∈S,A6430≤(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430<= ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<= auxSeed q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<= f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY<= priceWeight:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<= priceSeed q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<= wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (ubu f.F z) (P z)=0:=by
   rw[← d.message,← d.contact]
   unfold ubY.ubN.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (ubm Q' wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<= priceGap:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f ⊆ Az z:=upI d
  have eq:(uhD f).card<=(Az z ∩ uhD f).card+45000:=by omega
  have hdef:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (order_sum (marks:=marks) forced cap
    (fun i=> lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)<=(ubx.A:ℤ):=by decide
  have hbase:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (priceBudget q):=
  SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=> van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=> S \ E',fun _=> priceBudget q,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (uzL f)
end ProximityPrize.SubmissionBinaryLower.ufn.uADf
end UnitBetaDirectBase6436
