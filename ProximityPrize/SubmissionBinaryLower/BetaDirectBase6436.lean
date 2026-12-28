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
variable {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K}
private theorem a8 {e v:ℕ} (h:e+3*v<=279038):e+3*v<=279039/\v<=93013:=by omega
theorem kob (price:ujy.kPI (AlgebraicClosure K)) (hq:q=1\/q=2) (window:ResidualWindow f)
  (geom:Geometry f) (derivativeGate:ujF.DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:ubh d.D) (mid:d.D.gj 1=0) (clean:YQT f z)
  (R T:E) (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
    (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree):
  YNB u₀ u₁ q S P Az (uhT q):=by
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
  have basic:=uqc.kzD s mid low.orderCap R T normal
  let h:=8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176
  have co:(h:ℤ)=8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176:=by
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact wl
   unfold h
   clear * - hw basic
   omega
  by_cases outer:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)\/8388608+160*(d.D.n3:ℤ)<=12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  ·by_cases band2:8388608+160*(d.D.n3:ℤ)<=12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
   swap
   ·have band:=outer.resolve_right band2
    have aM:12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ):=by omega
    obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
     uAQc.uAGi hq f window.lower
      (le_trans window.weightCap (by decide)) window.height
      plane derivativeGate (a8 ev).1 (a8 ev).2 geom S P Az native agreement gap hz d low s mid clean
      R T normal aM band den red stable large
    have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (0x526b9108a90b8000*q):=
     SliceTicket.lineOrder Q 3414 17774 (412213713*q) 19198685273 367218745
      (uAQc.u7Y q)
      (uAQc.uAhd q hq) qn qd seed wt
      (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
    refine ⟨F,1,fun _=> S \ F,fun _=> 0x526b9108a90b8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
    ·intro v hv
     by_cases he:v∈F
     ·exact Finset.mem_union_left _ he
     ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
    ·rw[Fin.sum_univ_one]
     unfold uhT VSY YQG
     omega
   ·obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
     uAQd.uAGi hq f window.lower
      (le_trans window.weightCap (by decide)) window.height
      plane derivativeGate (a8 ev).1 (a8 ev).2 geom S P Az native agreement gap hz d low s mid clean
      R T normal band2 den red stable large
    have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (0x526b9108a90b8000*q):=
     SliceTicket.lineOrder Q 2456 15498 (411694467*q) 16747397157 367690265
      (uAQd.u7Y q)
      (uAQd.uAhd q hq) qn qd seed wt
      (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
    refine ⟨F,1,fun _=> S \ F,fun _=> 0x526b9108a90b8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
    ·intro v hv
     by_cases he:v∈F
     ·exact Finset.mem_union_left _ he
     ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
    ·rw[Fin.sum_univ_one]
     unfold uhT VSY YQG
     omega
  push Not at outer
  obtain ⟨aL,small2⟩:=outer
  have wld:5242874<=d.D.W_F:=by rw[d.weight];exact wl
  have room:110*d.D.n0+175*d.D.n1+85*h<20971520+690*d.D.n3:=by
   clear * - aL co wld;omega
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
   ∀ x∈outside,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x)/\
    ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0
  have bound:d.D.W_F-5242874<=423126:=by
   have hi:f.WF<=5666000:=le_trans window.weightCap (by decide)
   rw[d.weight]
   exact Nat.sub_le_sub_right hi 5242874
  have loc:=umy.Kch s mid low.orderCap R T normal bound h upper lowerN space
  have bounds (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):=
   ujy.kPU (ujy.Kcg price) s mid low.orderCap R T normal outside common h upper lowerN loc.1 room space
  have band (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):
     110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)<=20971520+690*(d.D.n3:ℤ)/\12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ)/\3*((d.D.W_F:ℤ)-5242874)<=3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4/\(2*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)<=(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)\/((d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)<=512+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)/\2*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)<=1024+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)/\3*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)<=1536+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))\/93*(d.D.n1:ℤ)+32*(2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))<=35*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)):=by
   have pay:=bounds outside common
   clear * - pay co aL small2 wld loc
   refine ⟨by omega,by omega,by omega,?_⟩
   rcases pay with h1|⟨h2a,h2b,h2c⟩|h3
   ·exact Or.inl (by omega)
   ·exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
   ·exact Or.inr (Or.inr (by omega))
  obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
   uACz.uAGi hq f window.lower
    (le_trans window.weightCap (by decide)) window.height
    plane derivativeGate (a8 ev).1 (a8 ev).2 geom S P Az native agreement S (Finset.Subset.refl _)
    (by intro t ht;norm_num) gap
    hz d low s mid clean R T normal band den red stable large
  have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (0x526b9108a90b8000*q):=
   SliceTicket.lineOrder Q 2174 15820 (686438645*q) 16792933471 220308999
    (uACz.u7Y q)
    (by rcases hq with rfl|rfl<;>decide +kernel) qn qd seed wt
    (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
    (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨F,1,fun _=> S \ F,fun _=> 0x526b9108a90b8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
  ·intro v hv
   by_cases he:v∈F
   ·exact Finset.mem_union_left _ he
   ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
  ·rw[Fin.sum_univ_one]
   unfold uhT VSY YQG
   omega
 ·refine ⟨S,0,Fin.elim0,Fin.elim0,fun i=> Fin.elim0 i,Finset.subset_union_left,fun i=> Fin.elim0 i,?_⟩
  simp only[Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  unfold uhT VSY YQG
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
local notation (priority:=high) "X" => Polynomial.X
open ucD ucP udk ucn
variable {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {P:K[X]} {Az:Finset I}
private theorem ai (D:ubN) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x/\
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have b:D.f0.coeff 3=(D.Bj 1).comp (X^2):=D.uqE 1
 have a:D.f0.coeff 5=(D.Bj 2).comp (X^2):=D.uqE 2
 rw[coeff_map,coeff_map,ulj,ulj,b,a]
 exact ⟨rfl,rfl⟩
private theorem ak (v:K[X]) (x:K) (n:v≠0) (h:2<=v.rootMultiplicity x):
  v.eval x=0/\v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
private theorem al (D:ubN) (x y:K)
  (a:(D.gj 2).eval x=0) (b:(D.gj 1).eval x=0)
  (low:((YKV x y D.f1).coeff 0).coeff 0=0):
  D.f1.map (evalRingHom x)=0:=by
 have c:D.f1.map (evalRingHom x)=C ((D.gj 0).eval x):=by
  rw[D.umE,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,Polynomial.coe_evalRingHom,a,b]
  simp
 have z:(residue (YKV x y D.f1)).coeff 0=0:=by
  rw[residue,coeff_map,Polynomial.coe_evalRingHom,←coeff_zero_eq_eval_zero,low]
 rw[urd,c,taylor_C,coeff_C_zero] at z
 rw[c,z,Polynomial.C_0]
noncomputable def knT {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=1/\exceptional f i/\
  (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0
theorem uir {i:I}:
  i∈knT f↔f.k i= 1/\exceptional f i/\
  (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0:=by
 simp only[knT,Finset.mem_filter,Finset.mem_univ,true_and]
theorem ko7 (d:NativeAt f z P Az) (i:I) (two:d.D.k i=1)
  (bn:d.D.gj 1≠0)
  (a:2<=(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:1<=(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)):i∈knT f:=by
 let x:=BinaryIRSProfile.domain i
 obtain ⟨v₂,w₂⟩:=ak _ _ d.D.ucc a
 have v₁:=(rootMultiplicity_pos bn).mp b
 have l:=(d.D.unm i).2 0 0 (by rw[two];decide)
 exact uir.mpr ⟨by rw[←d.orders,two],
  (d.slopeFibre i).mp (al d.D x (d.D.y i) v₂ v₁ l),
  (d.oddStable i 5 (Or.inr rfl)).mp ((ai d.D x).2.trans w₂)⟩
noncomputable def udc {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2/\exceptional f i/\
  ((evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0\/
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0)
theorem ukj {i:I}:
  i∈udc f↔f.k i=2/\exceptional f i/\
  ((evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0\/
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0):=by
 simp only[udc,Finset.mem_filter,Finset.mem_univ,true_and]
theorem ko8 (d:NativeAt f z P Az) (i:I) (two:d.D.k i=2)
  (bn:d.D.gj 1≠0)
  (a:1<=(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:2<=(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)):i∈udc f:=by
 let x:=BinaryIRSProfile.domain i
 have v₂:=(rootMultiplicity_pos d.D.ucc).mp a
 obtain ⟨v₁,w₁⟩:=ak _ _ bn b
 have l:=(d.D.unm i).2 0 0 (by rw[two];decide)
 exact ukj.mpr ⟨by rw[←d.orders,two],
  (d.slopeFibre i).mp (al d.D x (d.D.y i) v₂ v₁ l),
  Or.inl ((d.oddStable i 3 (Or.inl rfl)).mp ((ai d.D x).1.trans w₁))⟩
theorem ko9 (d:NativeAt f z P Az) (i:I) (two:f.k i=2) (ex:exceptional f i)
 (a:2<=(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)):i∈udc f:=by
 obtain ⟨_,w₂⟩:=ak _ _ d.D.ucc a
 exact ukj.mpr ⟨two,ex,
  Or.inr ((d.oddStable i 5 (Or.inr rfl)).mp ((ai d.D _).2.trans w₂))⟩
noncomputable def umK {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 udc f ∪ knT f
noncomputable def utI {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (knT f).filter fun i=> (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 4=0/\
  (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0
theorem koa (d:NativeAt f z P Az) (i:I) (two:d.D.k i=1)
  (bn:d.D.gj 1≠0)
  (a:2<=(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:2<=(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i))
  (c:(d.D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0):i∈utI f:=by
 let x:=BinaryIRSProfile.domain i
 obtain ⟨_,w₁⟩:=ak _ _ bn b
 exact Finset.mem_filter.mpr ⟨ko7 d i two bn a (by omega),(d.oddStable4 i).mp c,
   (d.oddStable i 3 (Or.inl rfl)).mp ((ai d.D x).1.trans w₁)⟩
theorem ei (f:Model u₀ u₁ q):
  ∃ S ⊆ umK f,S.card=min 45000 (umK f).card/\
   min 45000 (utI f).card<=(S ∩ utI f).card:=by
 have h:utI f⊆umK f:=by
  intro i hi
  exact Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 obtain ⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 45000 (utI f).card)
 obtain ⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card<=min 45000 (umK f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact ⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def uhD {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (ei f).choose
theorem u2y:uhD f ⊆ umK f:=(ei f).choose_spec.1
theorem u2x:(uhD f).card=min 45000 (umK f).card:=
 (ei f).choose_spec.2.1
noncomputable def uh6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uhD f ∩ utI f
theorem koc:min 45000 (utI f).card<=(uh6 f).card:=
 (ei f).choose_spec.2.2
noncomputable def uno {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uhD f ∩ knT f
noncomputable def uiB {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uhD f ∩ udc f
noncomputable def ukc {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uno f \ uh6 f
theorem el:uh6 f ⊆ uno f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem ko5:(uno f).card=(ukc f).card+(uh6 f).card:=
 (Finset.card_sdiff_add_card_eq_card el).symm
theorem ur5:
  uhD f=uiB f ∪ uno f:=by
 rw[uiB,uno,←Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr u2y).symm
theorem ko6:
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
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ucb
theorem ko0 {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (aL:i∈knT f):
  ∃ L:YN4 K,L≠0/\Bounds L 0 (3) H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:YN4 K)^(2*f.k i-1)*L:=by
 obtain ⟨one,bad,top⟩:=uir.mp aL
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=kdp x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:kdp x y (f.F.coeff 1)=0:=by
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
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  ueK.u1F f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:YN4 K) a b j≠0):
    a=0/\b<=3/\j<=H:=by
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
theorem ko1 {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (aN:i∈utI f):
  ∃ L:YN4 K,L≠0/\Bounds L 0 (1) H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:YN4 K)^(2*f.k i-1)*L:=by
 obtain ⟨sh,aL,aM⟩:=Finset.mem_filter.mp aN
 obtain ⟨one,bad,top⟩:=uir.mp sh
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=kdp x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:kdp x y (f.F.coeff 1)=0:=by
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
  have h4:=no 4 (by decide) aL
  have h3:=no 3 (by decide) aM
  rw[one] at d
  omega
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  ueK.u1F f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:YN4 K) a b j≠0):
    a=0/\b<=1/\j<=H:=by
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
private theorem am {R:Type*} [CommRing R] (p:R[X]) (x:R) (n k:ℕ)
  (d:p.natDegree< n):
  (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)):=by
 nth_rw 1 [p.as_sum_range' n d]
 simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
private theorem ao (p:K[X][X]) (x:K[X]) (de:p.natDegree<=5):
  (taylor x p).coeff 3=p.coeff 3:=by
 rw[am _ _ 6 _ (de.trans_lt (by decide))]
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
theorem ew {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (one:f.k i=2) (bad:ueK.exceptional f i)
  (top:(evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0):
  ∃ L:YN4 K,L≠0/\Bounds L 0 (1) H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:YN4 K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=kdp x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:kdp x y (f.F.coeff 1)=0:=by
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
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  ueK.u1F f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:YN4 K) a b j≠0):
    a=0/\b<=1/\j<=H:=by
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
theorem uxN {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (hi:i∈udc f):
  ∃ r:ℕ,r<=5/\∃ L:YN4 K,L≠0/\Bounds L 0 1 H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:YN4 K)^r*L:=by
 obtain ⟨two,bad,alt⟩:=ukj.mp hi
 rcases alt.symm with top|hc
 ·obtain ⟨L,n,b,h⟩:=ew f height i two bad top
  rw[two] at h
  exact ⟨3,by decide,L,n,b,h⟩
 refine ⟨4,by decide,?_⟩
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=kdp x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:kdp x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,←f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L₀,deg₀,lc,form₀⟩:=ueK.tail_data f i bad
 rw[two] at deg₀ form₀
 change g=X^3*L₀ at form₀
 have aL:L₀.coeff 0=0:=by
  have h:g.coeff 3=0:=(ao _ y (natDegree_map_le.trans (f.degree 0))).trans hc
  rw[form₀,show (3:ℕ)=0+3 by decide] at h
  simpa only [coeff_X_pow_mul] using h
 let L:=L₀.divX
 have hdiv:L₀=X*L:=by
  simpa only [L,aL,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add L₀).symm
 have deg:L.natDegree<=1:=by
  rw[show L=L₀.divX from rfl,natDegree_divX_eq_natDegree_tsub_one]
  omega
 have form:g=X^4*L:=by
  rw[form₀,hdiv,←mul_assoc,←pow_succ]
 have hn₀:L₀≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have hn:L≠0:=fun h=> hn₀ (by rw[hdiv,h,mul_zero])
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  by
   rw[show L=L₀.divX from rfl,coeff_divX]
   apply ueK.u1F f i height bad L₀
   rw[two]
   exact form₀
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:YN4 K) a b j≠0):
    a=0/\b<=1/\j<=H:=by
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
abbrev A6430:ℕ:=1476900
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
private theorem aB:
  JrG 1048575 2248 4494 2249 =
   ![2530125,3791814000,0,0xe202683fc43d8,0x5d0b45b2e065e186,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aC:
  JrG 1048575 2248 4494 4495 =
   ![7580256,20818331228,0,0x4d8de1c99d4e2c,0x3bf498d36fffcb5aa,0,0,0]:=by
 apply udB 1048575 2248 4494 2249 1123 0 2248 0 2249 0 0 (by decide) _ _ aB
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  JrG 1048575 2248 4494 6743 =
   ![10107008,34068198340,1894643624,0x7ee9eca8a703f8,0x7bcad7065ec37e39c,0x9ae61c578fc5caca,0x9ae628eda38,2130054042376]:=by
 apply udB 1048575 2248 4494 4495 1124 1 2247 2 2247 2 (-2) (by decide) _ _ aC
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aD:
  JrG 1048575 2247 4490 2248 =
   ![2527876,3786758248,0,0xe1b5433effb64,0x5ce0eee3f489a6e6,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aF:
  JrG 1048575 2247 4490 4490 =
   ![7566771,20760276616,0,0x4d568450e0d433,0x3bb9a2fa04fd20f3a,0,0,0]:=by
 apply udB 1048575 2247 4490 2248 1121 0 2247 0 2248 0 0 (by decide) _ _ aD
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aG:
  JrG 1048575 2247 4490 4491 =
   ![7569018,20770365646,0,0x4d6023748060f8,0x3bc42f0c71c2d066c,0,0,0]:=by
 rw[show (4491:ℕ)=4490+1 by decide,JrM,aF]
 decide +kernel
private theorem aH:
  JrG 1048575 2247 4490 6737 =
   ![10093522,33997503231,1892114625,0x7ea68121c201d7,0x7b7108b5669e92378,0x9a91738e8cac95d6,0x9a91801e031,2126262232871]:=by
 apply udB 1048575 2247 4490 4491 1123 1 2247 2 2245 2 (-2) (by decide) _ _ aG
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:
  JrG 1048575 2247 4490 6738 =
   ![10093523,33997509968,1892116872,0x7ea682c6d1debf,0x7b710b69f405d98e0,0x9a9181fe5ae88e2e,0x9a918e8dd28,2126267281880]:=by
 rw[show (6738:ℕ)=6737+1 by decide,JrM,aH]
 decide +kernel
open ucT.Weighted udo
abbrev base:ℕ:=1405
abbrev slopeCap:ℕ:=2248
abbrev regularDepth:ℕ:=1002
abbrev threeDepth:ℕ:=863
abbrev finiteDepth:ℕ:=118
abbrev ordinateCap:ℕ:=4494
abbrev priceDegree:ℕ:=13486
abbrev priceWeight:ℕ:=14701223085
abbrev priceGap:ℕ:=191583999
abbrev auxSeed (q:ℕ):=789105908*q
abbrev priceSeed (q:ℕ):=789200324*q
abbrev priceBudget (q:ℕ):=0x526ec3943d57c000*q
def usQ (q:ℕ):CapWitness:=
 ⟨true,733,11069014980,85,160,428165,7525963526,(if q=1 then 18592881354 else 33423857561),0,0⟩
theorem uzE (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance base priceDegree priceWeight priceGap q (priceSeed q)
   (priceBudget q) (usQ q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem uyx (q H:ℕ) (height:H<=42*q):
  auxSeed q+slopeCap*H<=priceSeed q:=by
 simp only[auxSeed,slopeCap,priceSeed]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite)-1
theorem ufw {W WF nReg nThree nFinite:ℕ}
  (wf:WF<=5666000) (three:nFinite<=45000) (hv:nThree<=93013)
  (raw:W+2*regularDepth*nReg<=sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)):
  W<=priceWeight:=by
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
  (raw:W+2*regularDepth*nReg<=sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
  (full:nFinite<=fitFinite+45000) (wf:1048574<=WF)
  (gap:G<80501) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*threeDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge<=lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))<=priceGap:=by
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
local notation (priority:=high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then threeDepth else 0) +
  (if i∈uhD f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈uhD f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (uhD f).card
private theorem uxb {J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A->(i∈F↔i∈M)) (many:A6430<=A.card):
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
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430<=Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 uxb (regular f) (uhD f) (three f) Az (uhD f) (upI d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k<=3)
  (eq:resultantOrder (1405+r+t+b) k slopeCap<=l+2*r):
  (2*1405:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)<=l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I->K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i<=3)
  (L:I->ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap<=
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ uhD f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1))<=
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈uhD f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)<=L i:=by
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
 (∑ i,Fintype.card (YMB (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 2407 s 1002 J (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 118)) +
  Fintype.card (yR4 wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (YPr d)) <
 Fintype.card (yR4 wY (W f marks) s q T J d.natDegree (YPr d)) +
  (∑ i,Fintype.card (YMB (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 118) ui7)
def NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card->J,(∀ r,reg r∈S)/\∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property,?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2/\
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primary f i marks=2407/\missed f i marks=1002:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ uhD f:=by
  intro hi
  rcases Finset.mem_union.mp (u2y hi) with ht|h₁
  ·exact h.2 (ukj.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (uir.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem uyf {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈uhD f):missed f i marks=118:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (u2y hit) with ht|h₁
  ·exact (ukj.mp ht).2.1
  ·exact (uir.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem uzc {R:Type} [Fintype R] (m:R->ℕ) (s J T:ℕ)
  (h: ∀ i,m i=2407):
  (∑ i,Fintype.card (ubo.Tests (m i) s 1002 J T)) =
   Fintype.card R*Fintype.card (ubo.Tests 2407 s 1002 J T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem uyg {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (hi:i∈knT f):
  ∃ L:YN4 K,L≠0/\Bounds L 0 3 H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:YN4 K)^1*L:=by
 have k:=(uir.mp hi).1
 obtain ⟨L,n,b,e⟩:=ko0 f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem uy5 {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1<=s) (hH:H<=T) (room:4<=J+s)
  (height:mixed q f.F<=H) (wf:wY-1<=f.WF) (surplus:SurplusAt f d s J T H marks):
  ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=(regular f).card*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   ubm Q wY+2*regularDepth*(regular f).card<=W f marks+s*(f.WF-(wY-1))/\
   (∀ i,resultantOrder (primary f i marks) (f.k i) s<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0))/\
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree<=wY->Jsy (ubu f.F z) P=0 →
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (ukc f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (uh6 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (uiB f)
 let e:Site46 (ukc f).card (uiB f).card (uh6 f).card->I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (ukc f).card (uiB f).card (uh6 f).card):
   ∃ r:ℕ,r<=5/\∃ L:YN4 K,L≠0/\Bounds L 0 (ui7 i) H/\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:YN4 K)^r*L:=by
  cases i with
  | inl a=> exact ⟨1,by decide,uyg f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=> cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=ko1 f height (e₄ c) hi
    rw[(uir.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=> exact uxN f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (YMB (primary f i marks) s q T)) +
    (∑ j,Fintype.card (ubo.Tests (primary f (r j) marks) s 1002 J (T+s*H))) +
    Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 118)) +
    Fintype.card (yR4 wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (YPr d)) <
   Fintype.card (yR4 wY (W f marks) s q T J d.natDegree (YPr d)) +
    (∑ i,Fintype.card (YMB (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 118) ui7):=by
  rw[uzc _ s J _ (fun i=> (ueH (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i/\(1002:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i/\1002=missed f i marks)\/(∃ j,e j=i/\118=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(ueH (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈uhD f
  ·have aL:=(uyf (marks:=marks) f i hf).symm
   rw[ur5] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,aL⟩
   ·by_cases t:i∈uh6 f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,aL⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,aL⟩
  ·simp[missed,hr,hf] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=uti
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 1002) (fun _=> 118) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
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
  (∑ i,Fintype.card (YMB (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (ubo.Tests 2407 s 1002 J (T+s*H)) +
  Fintype.card (ud2 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 118)) +
  Jsu wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=Jsu wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (YMB (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ud7 (Site46 (ukc f).card (uiB f).card (uh6 f).card) s (J+s) T H (fun _=> 118) ui7)
 (rhs:ℤ)-lhs
theorem uzW {u₀ u₁:I->K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < uo2 f d.natDegree (YPr d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt uo2
 simp only[sub_pos,Int.ofNat_lt,uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (Jcl m 2248:ℤ)*(T+1)-q*JQS m 2248 -
  ((Jcl (m-k) 2247:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 2247)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 1405 2
 let a:=primaryCost q T H 1405 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 1405 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2268 3-c)+nReg*(primaryCost q T H 2407 2-c) +
  nFin*(primaryCost q T H 1523 2-c)+nSh*(primaryCost q T H 1523 1-a)
theorem uzF {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i<=3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 let c:=primaryCost q T H 1405 2
 let a:=primaryCost q T H 1405 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 1405 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2268 3-c else 0) +
    (if i∈regular f then primaryCost q T H 2407 2-c else 0) +
    (if i∈uiB f then primaryCost q T H 1523 2-c else 0) +
    (if i∈uno f then primaryCost q T H 1523 1-a else 0):=by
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
private theorem seed_delta (q T H m k:ℕ) (height:H<=T)
  (p:q*(2248+2*m)<=T+1) (c:q*(2247+2*(m-k))<=T-H+1):
  (Fintype.card (YMB m 2248 q T):ℤ)-Fintype.card (YMB (m-k) 2247 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=udb m 2248 q T p
 have b:=udb (m-k) 2247 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem uzG {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H<=42*q) (cap: ∀ i,f.k i<=3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (YMB (primary f i marks) 2248 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (YMB (primary f i marks-f.k i) 2247 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (uiB f).card (uno f).card:=by
 intro T
 have wide:30000*q<=T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m<=12000):
   H<=T/\q*(2248+2*m)<=T+1/\q*(2247+2*(m-k))<=T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl|rfl<;>omega
 have eq (i:I):(Fintype.card (YMB (primary f i marks) 2248 q T):ℤ) -
   Fintype.card (YMB (primary f i marks-f.k i) 2247 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks<=12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[← uzF (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,← Finset.sum_sub_distrib,eq]
private theorem ufr:(∑ i∈Finset.range 118,((2248:ℤ)+2*i+1))=279188:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 118,((2248:ℤ)+2*i+1)*(3*(i:ℤ)+6742+5*i+1))=2015415220:=by
 decide +kernel
private theorem aI (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2248 6742 T H (fun _=> 118)):ℤ) -
   Fintype.card (ud7 (Fin n) 2248 6742 T H (fun _=> 118) (fun _=> 3))<=
   n*(837564*((T:ℤ)+1)+2015415220*H):=by
 have single:
   (∑ i:Fin 118,(((ugH 2248 6742 T H i.val).card:ℤ)-(ugN 2248 6742 T H 3 i.val).card))<=
    837564*((T:ℤ)+1)+2015415220*H:=by
  have aM:(∑ i∈Finset.range 118,((2248:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6742+5*(i:ℤ)+1)*H)) =
    837564*((T:ℤ)+1)+2015415220*H:=by
   have aL:(∑ i∈Finset.range 118,((2248:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6742+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 118,((2248:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 118,((2248:ℤ)+2*i+1)*(3*(i:ℤ)+6742+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[aL,ufr,uf7];ring
  rw[← aM,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3<=6742+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2248:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2248 6742 T H (fun _=> 118)):ℤ) =
   (n:ℤ)*(∑ i:Fin 118,((ugH 2248 6742 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2248 6742 T H (fun _=> 118) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 118,((ugN 2248 6742 T H 3 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem uza:
  (∑ i∈Finset.range 118,((2248:ℤ)+2*i+1)*(1*(i:ℤ)+6742+5*i+1))=1982202586:=by
 decide +kernel
private theorem usb (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Fin n) 2248 6742 T H (fun _=> 118)):ℤ) -
   Fintype.card (ud7 (Fin n) 2248 6742 T H (fun _=> 118) (fun _=> 1))<=
   n*(279188*((T:ℤ)+1)+1982202586*H):=by
 have single:
   (∑ i:Fin 118,(((ugH 2248 6742 T H i.val).card:ℤ)-(ugN 2248 6742 T H 1 i.val).card))<=
    279188*((T:ℤ)+1)+1982202586*H:=by
  have aM:(∑ i∈Finset.range 118,((2248:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6742+5*(i:ℤ)+1)*H)) =
    279188*((T:ℤ)+1)+1982202586*H:=by
   have aL:(∑ i∈Finset.range 118,((2248:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6742+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 118,((2248:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 118,((2248:ℤ)+2*i+1)*(1*(i:ℤ)+6742+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[aL,ufr,uza];ring
  rw[← aM,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1<=6742+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2248:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) 2248 6742 T H (fun _=> 118)):ℤ) =
   (n:ℤ)*(∑ i:Fin 118,((ugH 2248 6742 T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) 2248 6742 T H (fun _=> 118) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 118,((ugN 2248 6742 T H 1 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 (Site46 n₁ n₂ n₄) 2248 6742 T H (fun _=> 118)):ℤ) -
   Fintype.card (ud7 (Site46 n₁ n₂ n₄) 2248 6742 T H (fun _=> 118) ui7)<=
   n₁*(837564*((T:ℤ)+1)+2015415220*H) +
   n₂*(279188*((T:ℤ)+1)+1982202586*H) +
   n₄*(279188*((T:ℤ)+1)+1982202586*H):=by
 have a:=aI n₁ T H ht
 have b:=usb n₂ T H ht
 have c:=usb n₄ T H ht
 conv_lhs=> rhs;rw[Fintype.card_sigma]
 conv_lhs=> lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[Site46,Fintype.sum_sum_type,ui7,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[←add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 8352781607-2004*(n₀+n₁+E)-278*n₃+236*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=789105908*q
 (W+1)*((T+1)*10107008-q*34068198340-h*1894643624) -
  (T+1)*0x7ee9eca8a703f8+q*0x7bcad7065ec37e39c+h*0x9ae61c578fc5caca -
  tau*((T+1)*1894643624-q*0x9ae628eda38-h*2130054042376)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=789105908*q
 (W-WF+2)*((T-H+1)*10093523-q*33997509968-h*1892116872) -
  (T-H+1)*0x7ea682c6d1debf+q*0x7b710b69f405d98e0+h*0x9a9181fe5ae88e2e -
  tau*((T-H+1)*1892116872-q*0x9a918e8dd28-h*2126267281880)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=789105908*q
 let c:=primaryCost q T H 1405 2
 let a:=primaryCost q T H 1405 1
 2097152*c+n₀*(primaryCost q T H 1405 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2268 3-c)+nReg*(primaryCost q T H 2407 2-c) +
  f*(primaryCost q T H 1523 1-a) +
  nReg*2935860*((T:ℤ)+2248*H+1)+f*(837564*((T:ℤ)+1)+2015415220*H)-r₄*(558376*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(4494+2248)+2248*tau<=affineWeight n₀ n₁ n₃ E f)/\
 (1048575*(4494+2248-5)+2247*tau<=affineWeight n₀ n₁ n₃ E f-(t+5242874))/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem uzJ (q H h:ℕ) (hq:q=1\/q=2)
  (_lo:5*q<=H) (hi:H<=42*q) (seed:h+5*q<=H)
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
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e|e | e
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
  1048575*(4494+2248)+2248*tau<=W/\1048575*(4490+2247)+2247*tau<=W-WF/\WF<=W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1\/q=2) (height:H<=42*q) (bound:h+5*q<=H):
  q*(4494+2248)+h*2248<=auxSeed q+1/\q*(4494+2248-5)+h*2247<=auxSeed q-H+1/\H<=auxSeed q:=by
 rcases hq with rfl|rfl<;>simp only[auxSeed]<;>omega
private theorem upv (q h W tau:ℕ):
  JrJ 1048575 W 2248 q (auxSeed q) 4494 tau h 1=sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufc]
 norm_num[sourcePart,auxSeed]
private theorem upn (q H h W WF tau:ℕ) (aL:WF<=W) (hH:H<=auxSeed q):
  JrJ 1048575 (W-WF) 2247 q (auxSeed q-H) 4490 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[ufa]
 norm_num[cofactorPart,auxSeed,Nat.cast_sub aL,Nat.cast_sub hH]
private theorem aJ {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,aL⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,aL.1⟩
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
  Jcl 1403 2247=2674348092/\JQS 1403 2247=5041021234509:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umn:
  Jcl 1404 2247=2678489190/\JQS 1404 2247=5050377176715:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem a9:
  Jcl 1405 2247=2682633940/\JQS 1405 2247=5059744913055:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem a7:
  Jcl 1405 2248=2683621655/\JQS 1405 2248=5062889797615:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aq:
  Jcl 2405 2247=8821719581/\JQS 2405 2247=21909997943770:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ab:
  Jcl 2407 2248=8841213508/\JQS 2407 2248=21973237768922:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem av:
  Jcl 2268 2248=7731144218/\JQS 2268 2248=18556485256330:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aw:
  Jcl 2265 2247=7705577351/\JQS 2265 2247=18477531516450:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umq:
  Jcl 1523 2248=3198796498/\JQS 1523 2248=6254201304755:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aA:
  Jcl 1521 2247=3188474328/\JQS 1521 2247=6228784914768:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umr:
  Jcl 1522 2247=3193053265/\JQS 1522 2247=6239593483761:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] Jcl JQS in
private theorem uzh (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q):
  let T:=auxSeed q
  primaryCost q T H 1523 2-primaryCost q T H 1405 2 +
   (279188*((T:ℤ)+1)+1982202586*H)<=
  primaryCost q T H 1523 1-primaryCost q T H 1405 1 +
   (837564*((T:ℤ)+1)+2015415220*H):=by
 rcases hq with rfl|rfl <;>
  norm_num[auxSeed,primaryCost,umq.1,umq.2,aA.1,aA.2,
   umo.1,umo.2,umn.1,umn.2,a7.1,a7.2,
   umr.1,umr.2]<;>omega
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<=f.WF) (height:mixed q f.F<=42*q)
  (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=by
 let H:=mixed q f.F
 let h:=YPr d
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
 have part:n₀+n₁+n₃+nR+nE=2097152:=aJ cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF:=
  uf1 nR n₀ n₁ n₃ nE nF part
 obtain ⟨sr,cr,hW⟩:=uzg q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H<=42*q:=height
 obtain ⟨sT,cT,hT⟩:=seed_room q H h hq Hhi seed
 have src:=(ufl 1048575 wt 2248 q T 4494 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(ufl 1048575 (wt-f.WF) 2247 q (T-H) 4490 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[upv] at src
 rw[upn _ _ _ _ _ _ hW hT] at cof
 have p:=uzG (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (ukc f).card (uiB f).card (uh6 f).card T H hT
 have rr:(Fintype.card (ubo.Tests 2407 2248 1002 4494 (T+2248*H)):ℤ)
   = 2935860*((T:ℤ)+2248*H+1):=by
  rw[ubo.card_tests 2407 2248 1002 4494 _ (by decide) (by decide)]
  norm_num[uf4.JR5,Nat.cast_mul,Nat.cast_add]
 have zt:0<=t:=by dsimp[t];omega
 have positive:=uzJ q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[← uzd (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (uzW f d).mpr
 unfold uo2
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 2248-1=2247 by decide,show 4494-4=4490 by decide,
  show 4494+2248=6742 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (uzh q H hq Hhi)
  (Int.natCast_nonneg (uiB f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[ko6,Nat.cast_add] at positive
 rw[rr]
 rw[ko5,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (uh6 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
def uos (q:ℕ) (corner:Fin 3) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 rawMargin q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] Jcl JQS in
theorem ux3 (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (aP:0<=n₀) (aO:0<=n₁) (aN:0<=n₃) (hE:0<=E) (aM:0<=tau)
  (hf:0<=f) (hr:0<=r₄) (aL:uos q corner t n₀ n₁ n₃ E f r₄ tau<=0):
  -0xf3ffb2342a+4000000*t+6285350*n₀+3000268*n₁-3972008*n₃-1001369*tau+113186*f+442563*r₄-281919*E<=0:=by
 rcases hq with rfl|rfl<;>fin_cases corner <;>
  norm_num[rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,uos,
   umq.1,umq.2,umr.1,umr.2,
   umo.1,umo.2,umn.1,umn.2,a9.1,a9.2,
   a7.1,a7.2,aq.1,aq.2,ab.1,ab.2,
   av.1,av.2,aw.1,aw.2] at aL <;>
  linarith only[aL,aP,aO,aN,hE,aM,hf,hr]
private theorem aj (q:ℕ) (hq:q=1\/q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ} (aN:0<=n₀) (aO:0<=n₁) (aM:0<=n₃) (hE:0<=E)
  (aL:0<=tau) (hf:0<=f) (hr:0<=r₄)
  (tauCap:tau<=423126)
  (hh:3997639*262144+10000000+1001369*tau<=4000000*t+6285350*n₀+3000268*n₁-3972008*n₃+113186*f+442563*r₄-281919*E):0<uos q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! bad
 have hc:=ux3 q hq corner aN aO aM hE aL hf hr bad
 linarith only[hc,hh,aL,hf,hr,hE,aN,aO,aM,tauCap]
theorem uxc (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0<=t) (aO:t<=423126)
  (aQ:0<=n₀) (aR:0<=n₁) (aP:0<=n₃) (hE:0<=E) (aN:0<=tau)
  (h01:t+2*(n₀+n₁)<=525066) (hEn3:E+n₃<=279039) (aL:tau<=t)
  (hf:0<=f) (hr:0<=r₄)
  (mid47:1000*t+1317*(n₀+n₁)<=320563000+1145*n₃) (ev47:E+3*n₃ <=279039)
  (aM:3997639*262144+10000000+1001369*tau<=4000000*t+6285350*n₀+3000268*n₁-3972008*n₃+113186*f+442563*r₄-281919*E):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight;omega
 ·unfold affineWeight;omega
 ·exact ⟨aj q hq 0 aQ aR aP hE aN hf hr (aL.trans aO) aM,
   aj q hq 1 aQ aR aP hE aN hf hr (aL.trans aO) aM,
   aj q hq 2 aQ aR aP hE aN hf hr (aL.trans aO) aM⟩
private theorem aK {u₀ u₁:I->K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+priceBudget q<=
   0x526f1e874dd20000*q-500000000*q-VSY q-YQG q:=by
 unfold VSY YQG
 simp only[priceBudget]
 omega
private theorem uxt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card<=2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (height:mixed q f.F<=42*q)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=279039)
  (smallOnes:count f.k 1<=262533)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (surplus:NativeSurplus f den marks):
  YNB u₀ u₁ q S P Az
   (0x526f1e874dd20000*q-500000000*q-VSY q-YQG q):=by
 have many: ∀ z∈S,A6430<=(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430<=ubx.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H<=auxSeed q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=uy5 f den red
  slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(uhD f).card<=45000:=by
  rw[u2x]
  exact min_le_left _ _
 have qw':ubm Q' wY<=priceWeight:=ufw wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree<=priceSeed q:=
  (zcap' j a).trans (uyx q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree<=wY:=d.message ▸ d.D.hPdeg
  have onF:Jsy (ubu f.F z) (P z)=0:=by
   rw[← d.message,← d.contact]
   unfold ubY.ubN.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (ubm Q' wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(ubx.A:ℤ))<=priceGap:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   uld.uz9 d cap
  have forced:three f ⊆ Az z:=upI d
  have eq:(uhD f).card<=(Az z ∩ uhD f).card+45000:=by omega
  have aL:=ufv _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (order_sum (marks:=marks) forced cap
    (fun i=> lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)<=(ubx.A:ℤ):=by decide
  have hbase:(0:ℤ)<=2*(base:ℤ):=by decide
  nlinarith only[aL,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (priceBudget q):=
  SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (usQ q)
   (uzE q hq) qn' qd' zc' qw'
   (fun z hz=> van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=> S \ E',fun _=> priceBudget q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (uxt f) height)) _).trans (aK f)
end ProximityPrize.SubmissionBinaryLower.ufn.uADf
end UnitBetaDirectBase6436
