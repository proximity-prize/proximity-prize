import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaSecondInfinity6407
import ProximityPrize.SubmissionBinaryLower.FourthResidual64
import ProximityPrize.SubmissionBinaryLower.QuotRows67
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOriginalResultantSum6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw ucF ucK
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
section General
variable {R F:Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
lemma uDLZ {P:PP R}(r:F)(e T:ℕ)(b:e<= T)(a:∀ k j,k+j> T -> (P.coeff k).coeff j=0) :
  shift r (baseChange (F:=F) (piece e P))=piece e (shift r (baseChange (F:=F) P)):=by
 conv_rhs=>rw[<-piece_sum P T a]
 rw[map_sum,map_sum,uAjp];rw[Finset.sum_eq_single e]
 .exact (uAV9 (uAUP
   (uAUN (u2e e P)) r)).symm
 .intro d _ ne
  rw[uAV8 (uAUP (uAUN (u2e d P)) r),
   if_neg (Ne.symm ne)]
 .exact fun hn=>False.elim (hn (Finset.mem_range.mpr (by omega)))
lemma uDLB {P:PP R}(r:F)(J e T:ℕ)(b:e<= T)(a:∀ k j,k+j> T -> (P.coeff k).coeff j=0)(cap:∀ k,((shift r (baseChange (F:=F) P)).coeff k).natDegree<= J) :
  ∀ k,((shift r (baseChange (F:=F) (piece e P))).coeff k).natDegree<= J:=by rw[uDLZ r e T b a];intro k;apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;rw[uto,coeff_eq_zero_of_natDegree_lt ((cap k).trans_lt hj)];simp
end General
section Native
variable {K:Type*} [Field K] [CharP K 2]
local notation "CP" => ContactPoly (Polynomial K)
local notation "R" => Polynomial (Polynomial K)
lemma uCn6 (q:ℕ)(P:CP)(d:ℕ):mixed q (piece d P)<= mixed q P:=by apply (ujW _ _ _).mpr;intro k j i ne;rw[uto];rw[uto] at ne;split_ifs at ne ⊢ with h;{exact (ujW _ _ _).mp le_rfl k j i ne};{simp at ne}
lemma uCMs {a:R}(f:a≠0)(t:(line a a.derivative).IsPrimitive)
  {P:CP}(d J w W s q T:ℕ)(x:1<= w)(H:Homogeneous d P)(ne:P≠0)(m:contactDeriv P=0)(wt:wdeg w P<= W)(sl:P.natDegree<= s)(md:mixed q P<= T)(cap:∀ k,((shift (algebraMap R (FractionRing R) a.derivative /
   algebraMap R (FractionRing R) a) (baseChange (F:=FractionRing R) P)).coeff k).natDegree<= J) :
  ∃ Q:CP,Homogeneous (d-(d-J)) Q/\contactDeriv Q=0 /\
   Q.natDegree<= s-(d-J)/\wdeg w Q<= W-(d-J)*(w-1+a.natDegree) /\
   (d-J)*(w-1+a.natDegree)<= W/\d-J<= s /\
   mixed q Q<= T-(d-J)*(q+seedDegree a)/\(d-J)*(q+seedDegree a)<= T /\
   P=nativeLinear a a.derivative^(d-J)*Q:=by
 obtain ⟨Q,hQ,e⟩:=uC99 f t d J H cap
 have c:nativeLinear a a.derivative≠0:=by
  intro z;have h:=uAGA (b:=a.derivative) f;rw[z,natDegree_zero] at h;contradiction
 have l:Q≠0:=fun z=>ne (by rw[e,z,mul_zero])
 have g:=pow_ne_zero (d-J) c
 have wi:wdeg w (nativeLinear a a.derivative^(d-J))=(d-J)*(w-1+a.natDegree):=by
  have v (n:ℕ):wdeg w (nativeLinear a a.derivative^n)=n*(w-1+a.natDegree):=by
   induction n with
   | zero =>
    simp only[pow_zero,zero_mul];apply Nat.eq_zero_of_le_zero;apply (ug4 _ _ _).mpr;intro k j i h;have kz:k=0:=by by_contra nk;simp[coeff_one,nk] at h
    subst k;have y:j=0:=by by_contra nj;simp[coeff_one,nj] at h
    subst j;have o:i=0:=by by_contra ni;simp[coeff_one,ni] at h
    simp[o]
   | succ n ih =>
    rw[pow_succ,wdeg_mul w (pow_ne_zero _ c) c,ih,uA3L w x f,Nat.succ_mul]
  exact v _
 have p (n:ℕ):mixed q (nativeLinear a a.derivative^n)=n*(q+seedDegree a):=by
  induction n with
  | zero =>
   simp only[pow_zero,zero_mul];apply Nat.eq_zero_of_le_zero;apply (ujW _ _ _).mpr;intro k j i hz;have kz:k=0:=by by_contra nk;simp[coeff_one,nk] at hz
   subst k;have y:j=0:=by by_contra nj;simp[coeff_one,nj] at hz
   subst j;have o:i=0:=by by_contra ni;simp[coeff_one,ni] at hz
   subst i;simp
  | succ n ih=>rw[pow_succ,mixed_mul q (pow_ne_zero _ c) c,ih,uA3K q f,Nat.succ_mul]
 rw[e,mixed_mul q g l,p] at md;rw[e,wdeg_mul w g l,wi] at wt;rw[e,natDegree_mul g l,natDegree_pow,uAGA f,mul_one] at sl
 have r:contactDeriv (nativeLinear a a.derivative^(d-J))=0:=by
  exact uAAN _ _ (uA3I a)
 have qi:contactDeriv Q=0:=by
  rw[e,urS,r,zero_mul,zero_add] at m;exact (mul_eq_zero.mp m).resolve_left g
 exact ⟨Q,hQ,qi,by omega,by omega,by omega,by omega,by omega,by omega,e⟩
end Native
end
section
set_option maxHeartbeats 2000000
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
lemma uD1f (w W:ℕ)(b:1< w) {P:CP K}(a:wdeg w P<= W) :
  ∀ k j,k+j> W -> (P.coeff k).coeff j=0:=by
 intro k j gt;apply Polynomial.ext;intro i;rw[coeff_zero]
 by_contra nz
 have deg:=(ug4 _ _ _).mp a k j i nz;have h1:=Nat.mul_le_mul_left k (show 1<= w-1 by omega)
 have h2:=Nat.mul_le_mul_left j (show 1<= w by omega)
 omega
lemma uCMr {a:R K}(t:a≠0)(r:(line a a.derivative).IsPrimitive)(w W s q T J:ℕ)(f:1< w) {P:CP K}(o:contactDeriv P=0)(l:wdeg w P<= W)(x:P.natDegree<= s)(v:mixed q P<= T)(cap:(changedOrdinate (shearRatio a) P).natDegree<= J) :
  ∃ Q:ℕ-> CP K,
   (∀ d≤ W,Homogeneous (d-cut J d) (Q d)/\contactDeriv (Q d)=0 /\
    (Q d).natDegree<= s-cut J d/\wdeg w (Q d)<= W-tax w a.natDegree J d /\
    mixed q (Q d)<= T-cut J d*(q+seedDegree a) /\
    (Q d≠0 -> tax w a.natDegree J d<= W/\cut J d<= s/\cut J d*(q+seedDegree a)<= T) /\
    piece d P=nativeLinear a a.derivative^(cut J d)*Q d) /\
   (∑ d∈Finset.range (W+1),nativeLinear a a.derivative^(cut J d)*Q d)=P:=by
 have b:=uD1f w W f l
 have m (d:ℕ):∃ Q:CP K,d<= W ->
   Homogeneous (d-cut J d) Q/\contactDeriv Q=0 /\
    Q.natDegree<= s-cut J d/\wdeg w Q<= W-tax w a.natDegree J d /\
    mixed q Q<= T-cut J d*(q+seedDegree a) /\
    (Q≠0 -> tax w a.natDegree J d<= W/\cut J d<= s/\cut J d*(q+seedDegree a)<= T) /\
    piece d P=nativeLinear a a.derivative^(cut J d)*Q:=by
  by_cases c:d<= W
  .by_cases g:piece d P=0
   .refine ⟨0,fun _=>⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
    .intro k j _
     simp
    .simp[contactDeriv]
    .simp
    .simp[wdeg]
    .apply (ujW _ _ _).mpr
     intro k j i n;simp at n
    .simp
    .simp[g]
   have pi:contactDeriv (piece d P)=0:=by
    rw[uCn5,o];ext k j;simp[uto]
   have p:=(u97 _ _ _).mp cap
   obtain ⟨Q,hQ,qi,qs,qw,sw,ss,qt,st,e⟩ :=
    uCMs t r d J w W s q T f.le
     (u2e d P) g pi ((uCn8 w P d).trans l)
     ((uCn7 P d).trans x) ((uCn6 q P d).trans v)
     (uDLB (shearRatio a) J d W c b p)
   exact ⟨Q,fun _=>⟨hQ,qi,qs,qw,qt,fun _=>⟨sw,ss,st⟩,e⟩⟩
  .exact ⟨0,fun h=>(c h).elim⟩
 choose Q props using m
 refine ⟨Q,props,?_⟩;rw[<-piece_sum P W b];apply Finset.sum_congr rfl;intro d hd;exact (props d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))).2.2.2.2.2.2.symm
end
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucg
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucZ
open ubY ucb
open utQ uwO
open BCHKSSubstitutionVanish ucV
open udD (G_val)
open ubx (A linePow udz uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def count (k:I->ℕ)(j:ℕ):ℕ :=
 (Finset.univ.filter fun i=>k i=j).card
def DeterminantGate {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q):Prop :=
 3*f.WF-8*wY+1<2*(∑ i:I,ubN.detOrd (f.k i))
def FourthGate {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q):Prop :=
 7*f.WF+2097152+8<8*(count f.k 2+2*count f.k 3)+23*wY
lemma sum_by_k {a:Type*} [DecidableEq a](s:Finset a)(k:a->ℕ)(cap:∀ i,k i<=3)(p:ℕ->ℕ) :
  (∑ i∈s,p (k i))=
   (s.filter fun i=>k i=0).card*p 0+(s.filter fun i=>k i=1).card*p 1+
   (s.filter fun i=>k i=2).card*p 2+(s.filter fun i=>k i=3).card*p 3:=by
 have b (i:a):p (k i)=(if k i=0 then p 0 else 0)+(if k i=1 then p 1 else 0)+
   (if k i=2 then p 2 else 0)+(if k i=3 then p 3 else 0):=by
  have v:=cap i;have c:k i=0\/k i=1\/k i=2\/k i=3:=by omega
  rcases c with h|h|h|h<;>simp[h]
 simp only[b,Finset.sum_add_distrib];simp[Finset.sum_ite,nsmul_eq_mul]
private lemma u4N {a:Type*}(s:Finset a)(p q:a-> Prop)
  [DecidablePred p] [DecidablePred q](h:∀ i,p i↔q i) :
  (s.filter p).card=(s.filter q).card:=by apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,h i]
lemma ueQ {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I}(d:NativeAt f z P Az)(b:∀ i,f.k i<=3) :
  d.D.n0=count f.k 0/\d.D.n1=count f.k 1/\d.D.n2=count f.k 2/\d.D.n3=count f.k 3:=by
 have a (i:I):d.D.k i=f.k i:=congrFun d.orders i;unfold ubN.n0 ubN.n1 ubN.n2 ubN.n3 count
 refine ⟨u4N _ _ _ (fun i=>by rw[a i]),
  u4N _ _ _ (fun i=>by rw[a i]),u4N _ _ _ (fun i=>by rw[a i]),
  u4N _ _ _ (fun i=>by rw[a i];have h:=b i;omega)⟩
lemma u7M {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I}(d:NativeAt f z P Az)(a:∀ i,f.k i<=3) :
  d.D.a3=d.D.n3:=by
 have cap (i:I):d.D.k i<=3:=by rw[d.orders];exact a i
 unfold ubN.a3 ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];exact ⟨And.right,fun h=>⟨d.forcedFits i (by have e:=cap i;omega),h⟩⟩
lemma uAed {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I}(d:NativeAt f z P Az)(a:∀ i,f.k i<=3)(m:ℕ->ℕ) :
  (∑ i∈Az,m (f.k i))=d.D.a0*m 0+d.D.a1*m 1+d.D.a2*m 2+d.D.n3*m 3:=by
 have cap (i:I):d.D.k i<=3:=by rw[d.orders];exact a i
 have l:=u7M d a
 have j:(d.D.Az.filter (fun i=>d.D.k i=3)).card=d.D.a3:=by
  unfold ubN.a3;exact u4N _ _ _ (fun i=>by have h:=cap i;omega)
 have e:(∑ i∈Az,m (f.k i))=∑ i∈d.D.Az,m (d.D.k i) :=
  congrArg₂ (fun (S:Finset I) (k:I->ℕ)=>∑ i∈S,m (k i)) d.fitSet.symm d.orders.symm
 have b:(d.D.Az.filter (fun i=>d.D.k i=0)).card=d.D.a0:=by
  unfold ubN.a0;exact u4N _ _ _ (fun _=>Iff.rfl)
 have c:(d.D.Az.filter (fun i=>d.D.k i=1)).card=d.D.a1:=by
  unfold ubN.a1;exact u4N _ _ _ (fun _=>Iff.rfl)
 have g:(d.D.Az.filter (fun i=>d.D.k i=2)).card=d.D.a2:=by
  unfold ubN.a2;exact u4N _ _ _ (fun _=>Iff.rfl)
 rw[e,sum_by_k d.D.Az d.D.k cap m,b,c,g,j,l]
lemma uAtR (k:I->ℕ)(cap:∀ i,k i<=3) :
  (∑ i:I,ubN.detOrd (k i))=count k 2*2+count k 3*5:=by
 have h:=sum_by_k (Finset.univ:Finset I) k cap ubN.detOrd;have a:ubN.detOrd 0=0:=by decide
 have b:ubN.detOrd 1=0:=by decide
 have c:ubN.detOrd 2=2:=by decide
 have d:ubN.detOrd 3=5:=by decide
 simpa only[count,a,b,c,d,Nat.mul_zero,Nat.zero_add] using h
end ProximityPrize.SubmissionBinaryLower.ucg
namespace ProximityPrize.SubmissionBinaryLower.ujF
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucZ
open ubY ucb
open utQ uwO
open udD (G_val)
open ubx (A uhQ)
open ucg (count sum_by_k ueQ u7M uAed uAtR DeterminantGate FourthGate)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure Geometry {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Prop where
 determinant:DeterminantGate f
 fourth:∀ {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az),
  (∀ i,d.D.k i<=3) -> ubQ.upf d.D -> ubQ.utS d.D
 plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<531402
 plane6408:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<531402
 middle38:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<=334947000+1053*count f.k 3
 short39:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318958000+1197*count f.k 3
 short41b:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317877000+1210*count f.k 3
 wr72:1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=317987000+1200*count f.k 3
 highPeak72:1000*(f.WF-5242874)+1240*(2*count f.k 0+count f.k 1)<=318920000+1170*count f.k 3
 short63:1000*(f.WF-5242874)+1266*(2*count f.k 0+count f.k 1)<=318269000+1186*count f.k 3
 tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3
 height:(f.WF-5242874)+(count f.k 0+count f.k 1)<524288
 shortK9:10000*(f.WF-5242874)+12712*(2*count f.k 0+count f.k 1)<=3178094000+12117*count f.k 3
def DerivativeGate {u₀ u₁:I-> K} {q:ℕ}(f:Model u₀ u₁ q):Prop :=
 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<334947001+1053*count f.k 3
end ProximityPrize.SubmissionBinaryLower.ujF
namespace ProximityPrize.SubmissionBinaryLower.uqb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw ucn ucZ ucK
open ukA (uep)
open uzp ucD ucb
open ucV
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def seedJet (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(k j a:ℕ) :
  K[X]:=((lineShift (F.coeff k) x y).coeff j).coeff a
lemma uDKk (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(q H k j a:ℕ)(g:mixed q F<= H)(h:y.natDegree<= q) :
  (seedJet F x y k j a).natDegree<= H:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr;intro n nn
 by_contra nz
 have f:ufW.WtLE 0 q 1 H (F.coeff k):=by
  intro a b l hc;let p:=((F.coeff k).coeff b).coeff a;have d:p.coeff l≠0:=hc;have i:=le_natDegree_of_ne_zero d;have c:=(ujW q H F).mp g k b a (fun e:p=0=>d (by rw[e,coeff_zero]))
  change p.natDegree+q*(b+k)<= H at c;simp only[zero_mul,zero_add,one_mul];rw[Nat.mul_add] at c;omega
 have cap:=ut7.uw4 (F.coeff k) x y q H f h a j n nz;simp only[zero_mul,zero_add,one_mul] at cap;omega
end ProximityPrize.SubmissionBinaryLower.uqb
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.ubN ucB
open ucP udk ujA ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5200
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
def ufX (k:ℕ):ℤ:=if 2<= k then 3 else if 1<= k then 1 else 0
def uz6 (k:ℕ):ℕ:=if 2<= k then 4 else if 1<= k then 2 else 0
def uhx (k:ℕ):ℤ:=if 2<= k then 5 else if 1<= k then 1 else 0
def uqe (k:ℕ):ℤ:=if 2<= k then 0 else if 1<= k then 11 else 13
def u91 (u a b c:ℤ):Prop :=
 (u=a/\a< b/\a< c)\/(u=b/\b< a/\b< c)\/(u=c/\c< a/\c< b)
structure BetaNodeOrders (k:ℕ) (a H ρ τ yₙ θ γ m:ℤ):Prop where
 leading_nonnegative:0<= a
 middle_lower : -1<= H
 middle_high:2<= k -> 0<= H
 numerator_order:0<=τ
 source_order:yₙ=(if 0<τ then 1 else 0)
 wronskian_nonnegative:0<=θ
 wronskian_order:2*θ=a+H-yₙ+8*τ
 determinant_order:γ=a+2*ρ
 determinant_regular_high:1<= k -> 0<=γ
 determinant_low : -1<=γ
 plane_pole:0<= m -> m<=2*γ+2-ufX k
 signed_plane_contact:min ((m+ufX k+1)/2) (θ-m)<=1+γ
 middle_wronskian_contact:5*m+uhx k<=2*θ
 leading_parity:a-m<0 -> (a-m)%2=0
 middle_parity:1+H-m<0 -> (1+H-m)%2=0
 middle_high_odd_contact:2<= k -> (1+H-m)%2=1 -> 2<= H-m
 unique_minimum_contact:∀ u,
  u91 u (a-4*m) (1+H-2*m) (a+3+yₙ+4*ρ-8*τ) ->
   ufX k<= u/\((u-m)%2=1 -> (uz6 k:ℤ)<= u-m-1)
 off_numerator_pole:τ=0 -> ρ<0 -> 20*(-ρ)<=7*a+uqe k
lemma BetaNodeOrders.zero_contact_truncate {a H ρ τ yₙ θ γ m:ℤ}(B:BetaNodeOrders 0 a H ρ τ yₙ θ γ m):BetaNodeOrders 0 a H ρ τ yₙ θ γ (max 0 m):=by
 by_cases c:0<= m
 .simpa only[max_eq_right c] using B
 rw[max_eq_left (by omega:m<=0)]
 have b:=B.leading_nonnegative;have h:=B.middle_lower;have g:=B.determinant_low;have d:=B.wronskian_nonnegative
 have e:0<=a+3+yₙ+4*ρ-8*τ:=by
  by_contra! neg
  have n:=(B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num[ufX] at n;omega
 refine ⟨b,h,B.middle_high,B.numerator_order,B.source_order,d,B.wronskian_order,B.determinant_order,
  B.determinant_regular_high,g,?_,?_,?_,?_,?_,?_,?_,B.off_numerator_pole⟩
 .norm_num[ufX]<;>omega
 .norm_num[ufX]<;>omega
 .norm_num[uhx]<;>omega
 .omega
 .omega
 .omega
 .intro u hu
  unfold u91 at hu;simp[ufX,uz6] at hu ⊢;omega
lemma BetaNodeOrders.zero_contact_root_shape_truncate {a H ρ τ yₙ θ γ m:ℤ}(B:BetaNodeOrders 0 a H ρ τ yₙ θ γ m)(b:0<τ)(d:BetaNodeRootOrder a H ρ τ m 0):BetaNodeRootOrder a H ρ τ (max 0 m) 0:=by
 by_cases f:0<= m
 .simpa only[max_eq_right f] using d
 rw[max_eq_left (by omega:m<=0)]
 have e:=B.leading_nonnegative;have g:=B.middle_lower;have y:=B.source_order;rw[if_pos b] at y
 have c:0<= a+4+4*ρ-8*τ:=by
  by_contra! neg
  have t:=(B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num[ufX] at t;omega
 rcases lt_trichotomy (-ρ) (1-2*τ) with lt | eq | gt
 .refine ⟨a,Or.inl ⟨by omega,by omega⟩,Or.inl ⟨e,by omega⟩⟩
 .refine ⟨a+4+4*ρ-8*τ,Or.inr (Or.inr ⟨by omega,le_rfl,by omega⟩),Or.inl ⟨c,by omega⟩⟩
 .refine ⟨a+4+4*ρ-8*τ,Or.inr (Or.inl ⟨by omega,rfl⟩),Or.inl ⟨c,by omega⟩⟩
lemma BetaNodeOrders.third_term_alternative {k:ℕ} {a H ρ τ yₙ θ γ m:ℤ}(B:BetaNodeOrders k a H ρ τ yₙ θ γ m) :
  a-4*m<= a+3+yₙ+4*ρ-8*τ\/1+H-2*m<= a+3+yₙ+4*ρ-8*τ \/
   ufX k<= a+3+yₙ+4*ρ-8*τ:=by
 by_contra! bad
 have h:=(B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,bad.1,bad.2.1⟩))).1;omega
private lemma uBlb (k:ℕ)(a H ρ τ yₙ θ γ m p:ℤ)(l:0<= a)(j : -1<= H)(c:2<= k -> 0<= H)(τn:0<=τ)(yn:yₙ=(if 0<τ then 1 else 0))(g:γ=a+2*ρ)(d:m+ufX k<=2*p)(f:5*m+uhx k<=2*θ)(i:min (θ-m) p<=1+γ)(unique:a+3+yₙ+4*ρ-8*τ< a-4*m -> a+3+yₙ+4*ρ-8*τ<1+H-2*m ->
   ufX k<= a+3+yₙ+4*ρ-8*τ) :
  (1<= k -> 0<=γ) /\ -1<=γ/\(0<= m -> m<=2*γ+2-ufX k):=by
 have e:ufX k<= uhx k:=by
  simp only[ufX,uhx];split_ifs<;>omega
 have b (hm:0<= m):m<=2*γ+2-ufX k:=by omega
 have neg_m (hm:m<0):ufX k<= a+3+yₙ+4*ρ-8*τ:=by
  have n:ufX k<= a-4*m:=by
   unfold ufX;split_ifs<;>omega
  have o:ufX k<=1+H-2*m:=by
   unfold ufX;split_ifs with hi pos
   .have:=c hi
    omega
   .omega
   .omega
  by_contra! low
  have:=unique (by omega) (by omega)
  omega
 refine ⟨?_,?_,b⟩
 .intro q
  by_cases hm:0<= m
  .have h:=b hm
   unfold ufX at h;split_ifs at h<;>omega
  .have h:=neg_m (by omega)
   unfold ufX at h;split_ifs at h<;>split_ifs at yn<;>omega
 .by_cases hm:0<= m
  .have h:=b hm
   unfold ufX at h;split_ifs at h<;>omega
  .have h:=neg_m (by omega)
   unfold ufX at h;split_ifs at h<;>split_ifs at yn<;>omega
lemma uCZm {D:ubN} {S:ubh D}
  {p q r:K[X]}(B:NativeFlatBetaData S p q r)(i:I)(ax:D.k i<=4)(s:D.gj 1≠0)(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative) :
  let x:=BinaryIRSProfile.domain i
  ∃ liftY:K[X],liftY.derivative=0/\(X-C x)^8∣liftY-C (D.y i) /\
   planeValue S+planeMap liftY≠0 /\
   BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity x) (ord x (planeMap (D.gj 1)/planeMap Ndom))
    (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x) (q.rootMultiplicity x)
    (ord x B.rootK) (-ord x (planeValue S+planeMap liftY)) /\
   (0< B.d.rootMultiplicity x ->
    BetaNodeRootOrder ((D.gj 2).rootMultiplicity x) (ord x (planeMap (D.gj 1)/planeMap Ndom))
     (ord x B.R) (B.d.rootMultiplicity x) (-ord x (planeValue S+planeMap liftY)) (ufX (D.k i))):=by
 dsimp only;let x:=BinaryIRSProfile.domain i;let a:=D.gj 2;let b:=D.gj 1;let c:=D.gj 0;let M:=Ndom;let k:=D.k i;let δ:=S.p.comp (X^2)
 have g (P:K[X]) (hn:P≠0):planeMap P≠0 :=
  fun y=>hn ((IsFractionRing.injective K[X] E) (by simpa using y))
 have an:=D.ucc;have md:=ue4.1;have lc:=ue4.2.1;have aJ:M.derivative≠0:=by rw[md];exact C_ne_zero.mpr lc
 have l:M≠0:=fun y=>aJ (by rw[y,derivative_zero])
 have aF:M.rootMultiplicity x=1:=by
  have h:=(rootMultiplicity_pos l).mpr (ujw i);have u:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero M x aJ;rw[md,rootMultiplicity_C] at u;change 0< M.rootMultiplicity x at h;omega
 have aj:ord x (planeMap M)=1:=by rw[ord_algebraMap,aF,Nat.cast_one]
 let v:=planeValue S
 obtain ⟨liftY,flat,jets,Ve,he,pne,rne⟩:=uATL x (D.y i)
  (planeMap a) (planeMap b) (planeMap c) (planeMap p) (planeMap q) (planeMap r) v (g _ an) (g _ qn)
 let V:=v+planeMap liftY;change V≠0 at Ve;let U:=S.R+δ*liftY;let h:=D.f1.eval liftY;let P:=p+q*liftY;let rr:=r+q*liftY^2
 have hf:h=a*liftY^4+b*liftY^2+c:=by
  unfold h;rw[D.umE,Fin.sum_univ_three];simp[eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c];ring
 have hn:h≠0:=fun y=>he (by simpa only[hf,map_add,map_mul,map_pow,map_zero] using congrArg planeMap y)
 have pn:P≠0:=fun y=>pne (by simpa only[P,map_add,map_mul,map_zero] using congrArg planeMap y)
 have rn:rr≠0:=fun y=>rne (by simpa only[rr,map_add,map_mul,map_pow,map_zero] using congrArg planeMap y)
 have dn:δ≠0:=fun y=>S.hp ((uhb _).mp y)
 have Vq:V=planeMap U/planeMap δ:=by
  have:=g _ dn;unfold V U v planeValue;simp only[map_add,map_mul];change planeMap S.R/planeMap δ+planeMap liftY=_;field_simp
 have un:U≠0:=fun y=>Ve (by change V=0;rw[Vq,y,map_zero,zero_div])
 obtain ⟨cp,cr⟩:=uAiw S i ax p q r liftY flat jets un p2 q2 r2 pn rn;let m:=-ord x V;let j:=(a.rootMultiplicity x:ℤ);let H:=ord x (planeMap b/planeMap M);let ρ:=ord x B.R;let τ:=(B.d.rootMultiplicity x:ℤ);let o:=(B.source.rootMultiplicity x:ℤ);let θ:=(q.rootMultiplicity x:ℤ);let γ:=ord x B.rootK
 have ad:H=(b.rootMultiplicity x:ℤ)-1:=by
  unfold H;rw[uo4 x s l,aF,Nat.cast_one]
 have hC:=(le_rootMultiplicity_iff hn).mpr (uAGh i ax liftY jets);have hB:=(le_rootMultiplicity_iff s).mpr (ul2 (D:=D) i);change 2*k-1<= h.rootMultiplicity x at hC;change 2*k-3<= b.rootMultiplicity x at hB;have av:2<= k -> 0<= H:=by rw[ad];clear*-hB;omega
 have c0:ufX k<=(h.rootMultiplicity x:ℤ):=by
  unfold ufX;clear*-hC;split_ifs<;>omega
 have aH:planeMap rr=planeMap q*V^2:=by
  simp only[rr,V,map_add,map_mul,map_pow,add_pow_char _ _ 2];rw[B.centre];dsimp only[v];ring
 have aK:=congrArg (ord x) aH;rw[ord_algebraMap,ord_mul _ (g _ qn) (pow_ne_zero 2 Ve),ord_pow _ Ve,ord_algebraMap] at aK
 have aU:(rr.rootMultiplicity x:ℤ)=θ-2*m:=by
  rw[aK];dsimp only[θ,m];ring
 have aB:m+ufX k<=2*(P.rootMultiplicity x:ℤ):=by
  change min (j+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-4))<=
   2*(P.rootMultiplicity x:ℤ)+ord x V at cp
  dsimp only[m];unfold ufX;clear*-cp hC;split_ifs<;>omega
 have am:5*m+uhx k<=2*θ:=by
  change min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-2))<=
   2*(rr.rootMultiplicity x:ℤ)+ord x V at cr
  rw[aU] at cr;dsimp only[m] at cr ⊢;unfold uhx;clear*-cr hC hB;split_ifs<;>omega
 have aC:(planeMap P)^2+planeMap q*planeMap rr=(planeMap M)^2*B.rootK^2:=by
  simp only[P,rr,map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow];linear_combination B.determinant+CharTwo.two_eq_zero (R:=E)*(planeMap q)^2*(planeMap liftY)^2
 have aR:planeMap q*V+planeMap P=planeMap M*B.rootK:=by
  rw[aH] at aC
  have eq:(planeMap q*V+planeMap P)^2=(planeMap M*B.rootK)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow];linear_combination aC
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun z=>z.trans (CharTwo.neg_eq _))
 have aN:=(u44 x (mul_ne_zero (g _ qn) Ve) (g _ pn)
  (mul_ne_zero (g _ l) B.rootK_ne) aR).1
 rw[ord_mul _ (g _ qn) Ve,ord_mul _ (g _ l) B.rootK_ne,aj,ord_algebraMap,ord_algebraMap] at aN
 have aM:min (θ-m) (P.rootMultiplicity x:ℤ)<=1+γ:=by
  dsimp only[θ,m,γ];clear*-aN;omega
 obtain ⟨gc,gc4,rootForm⟩:=B.rootK_form;have az:gc≠0:=fun z=>lc (by rw[<- gc4,z,zero_pow (by decide)])
 have aE:γ=j+2*ρ:=by
  unfold γ
  rw[rootForm,ord_mul _ (g _ an) (pow_ne_zero 2 (mul_ne_zero (g _ (C_ne_zero.mpr az)) B.R_ne)),
   ord_pow _ (mul_ne_zero (g _ (C_ne_zero.mpr az)) B.R_ne),
   ord_mul _ (g _ (C_ne_zero.mpr az)) B.R_ne,ord_algebraMap,ord_algebraMap,rootMultiplicity_C]
  simp only[j,a,ρ,Nat.cast_zero,Nat.cast_ofNat,zero_add]
 have ay:o=(if 0<τ then 1 else 0):=by
  have cl:=uADt M B.d B.e B.source (Ndom.coeff 1) lc B.coprime
   B.source_form B.source_derivative x
  by_cases hd:B.d.eval x=0
  .have pos:=(rootMultiplicity_pos B.d_ne).mpr hd
   have v:=((cl.1 hd).2.2 (ujw i))
   have aY:0<τ:=by
    change (0:ℤ)<(B.d.rootMultiplicity x:ℤ);exact_mod_cast pos
   have a0:o=1:=by change ((B.source.rootMultiplicity x):ℤ)=1;rw[v,Nat.cast_one]
   rw[a0,if_pos aY]
  .have ev:B.source.eval x≠0:=by
    rw[B.source_form,eval_add,eval_mul,eval_pow,eval_pow,ujw i,zero_mul,zero_add];exact pow_ne_zero 8 hd
   have t0:τ=0:=by change ((B.d.rootMultiplicity x):ℤ)=0;rw[rootMultiplicity_eq_zero hd,Nat.cast_zero]
   have aZ:o=0:=by change ((B.source.rootMultiplicity x):ℤ)=0;rw[rootMultiplicity_eq_zero ev,Nat.cast_zero]
   rw[aZ,if_neg (by clear*-t0;omega)]
 have ag:B.source≠0:=by
  intro z;have d:=B.source_derivative;rw[z,derivative_zero] at d;exact mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero 8 B.e_ne) d.symm
 let ah:=rationalOdd (udN D)/(planeMap B.e)^4;have aw:ah≠0:=div_ne_zero B.odd_ne (pow_ne_zero 4 (g _ B.e_ne));have ae:=congrArg (ord x) B.wronskian_form;change ord x (planeMap q)=ord x (ah*(planeMap B.d)^4) at ae;rw[ord_mul _ aw (pow_ne_zero 4 (g _ B.d_ne)),ord_pow _ (g _ B.d_ne),ord_algebraMap,ord_algebraMap] at ae
 have fb:udN D=planeMap a*(planeMap b/planeMap M):=by
  unfold udN a b M;rw[map_mul,mul_div_assoc]
 have ff:=congrArg (ord x) B.coefficient_form;change ord x (planeMap (C (Ndom.coeff 1))*udN D)=ord x (ah^2*planeMap B.source) at ff
 rw[fb,ord_mul _ (g _ (C_ne_zero.mpr lc)) (mul_ne_zero (g _ an) (div_ne_zero (g _ s) (g _ l))),
  ord_mul _ (g _ an) (div_ne_zero (g _ s) (g _ l)),ord_mul _ (pow_ne_zero 2 aw) (g _ ag),
  ord_pow _ aw,ord_algebraMap,rootMultiplicity_C,ord_algebraMap,ord_algebraMap] at ff
 have aA:2*θ=j+H-o+8*τ:=by
  norm_num only[Nat.cast_ofNat] at ae ff;change θ=ord x ah+4*τ at ae;change 0+(j+H)=2*ord x ah+o at ff;clear*-ff ae;omega
 let t:=planeMap a*V^4;let w:=planeMap b*V^2;let ab:=planeMap a*(planeMap M)^3*planeMap B.source*B.R^4/(planeMap B.d)^8;have aq:t≠0:=mul_ne_zero (g _ an) (pow_ne_zero 4 Ve);have ar:w≠0:=mul_ne_zero (g _ s) (pow_ne_zero 2 Ve)
 have au:ab≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (g _ an)
  (pow_ne_zero 3 (g _ l))) (g _ ag)) (pow_ne_zero 4 B.R_ne)) (pow_ne_zero 8 (g _ B.d_ne))
 have sum:planeMap h=t+w+ab:=by
  simp only[hf,map_add,map_mul,map_pow];rw[B.quartic_value];unfold t w ab
  rw[show V^4=v^4+(planeMap liftY)^4 from add_pow_char_pow v (planeMap liftY) 2 2,
   show V^2=v^2+(planeMap liftY)^2 from add_pow_char v (planeMap liftY) 2]
  dsimp only[a,b,M,v];ring
 have aV:ord x t=j-4*m:=by
  unfold t;rw[ord_mul _ (g _ an) (pow_ne_zero 4 Ve),ord_pow _ Ve,ord_algebraMap];dsimp only[j,m];ring
 have aW:ord x w=1+H-2*m:=by
  unfold w;rw[ord_mul _ (g _ s) (pow_ne_zero 2 Ve),ord_pow _ Ve,ord_algebraMap,ad];dsimp only[m];ring
 have aQ:ord x ab=j+3+o+4*ρ-8*τ:=by
  unfold ab
  rw[ord_div _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (g _ an) (pow_ne_zero 3 (g _ l)))
   (g _ ag)) (pow_ne_zero 4 B.R_ne)) (pow_ne_zero 8 (g _ B.d_ne)),
   ord_mul _ (mul_ne_zero (mul_ne_zero (g _ an) (pow_ne_zero 3 (g _ l))) (g _ ag))
    (pow_ne_zero 4 B.R_ne),ord_mul _ (mul_ne_zero (g _ an) (pow_ne_zero 3 (g _ l))) (g _ ag),
   ord_mul _ (g _ an) (pow_ne_zero 3 (g _ l)),ord_pow _ (g _ l),ord_pow _ B.R_ne,ord_pow _ (g _ B.d_ne),
   aj,ord_algebraMap,ord_algebraMap,ord_algebraMap]
  dsimp only[j,o,ρ,τ];ring
 have al (u:ℤ) (al:u91 u (j-4*m) (1+H-2*m) (j+3+o+4*ρ-8*τ)) :
   ord x (planeMap h)=u:=by
  rw[<- aV,<- aW,<- aQ] at al;rcases al with ⟨rfl,e₁,e₂⟩|⟨rfl,e₁,e₂⟩|⟨rfl,e₁,e₂⟩
  .rw[sum,u2Z x aq ar au e₁ e₂]
  .rw[sum,add_comm t w,u2Z x ar aq au e₁ e₂]
  .rw[sum,show t+w+ab=ab+t+w by ring,u2Z x au aq ar e₁ e₂]
 have deriv (P:K[X]) (Pn:P≠0) (n:ℕ) (divides:(X-C x)^n*δ∣(P*U).derivative)
   (odd:(ord x (planeMap P*V))%2=1):(n:ℤ)<= ord x (planeMap P*V)-1:=by
  have der:=uq2 x (mul_ne_zero (g _ Pn) Ve) odd;have f:planeMap P*V=planeMap (P*U)/planeMap δ:=by rw[Vq,map_mul,mul_div_assoc]
  rw[f] at der ⊢;have cb:=u8Q x (P*U) δ dn (uif _) n divides;exact cb.elim (fun z=>(der.1 z).elim) (fun le=>by rw[der.2] at le;exact le)
 obtain ⟨dc,db,da⟩:=u0q S i ax liftY flat jets
 have unique (u:ℤ) (least:u91 u (j-4*m) (1+H-2*m) (j+3+o+4*ρ-8*τ)) :
   ufX k<= u/\((u-m)%2=1 -> (uz6 k:ℤ)<= u-m-1):=by
  have mu:=al u least;refine ⟨by rw[ord_algebraMap] at mu;clear*-mu c0;omega,?_⟩
  intro odd;have aL:=ord_mul x (g _ hn) Ve;rw[mu] at aL
  have aG:ord x (planeMap h*V)=u-m:=by
   rw[aL];dsimp only[m];ring
  have a1:uz6 k<=2*k:=by unfold uz6;split_ifs<;>omega
  have cb:=deriv h hn (uz6 k) ((mul_dvd_mul_right (pow_dvd_pow _ a1) δ).trans dc)
   (by rw[aG];exact odd)
  rw[aG] at cb;exact cb
 have aD:ord x (planeMap a*V)=j-m:=by
  rw[ord_mul x (g _ an) Ve,ord_algebraMap];dsimp only[j,m];ring
 have ai:ord x (planeMap b*V)=1+H-m:=by
  rw[ord_mul x (g _ s) Ve,ord_algebraMap,ad];dsimp only[m];ring
 have ap:j-m<0 -> (j-m)%2=0:=by
  intro lt
  by_contra! contra
  have odd:(j-m)%2=1:=by clear*-contra;omega
  have h:=deriv a an (2*k-4) da (by rw[aD];exact odd)
  rw[aD] at h;clear*-h lt;omega
 have bp:1+H-m<0 -> (1+H-m)%2=0:=by
  intro lt
  by_contra! contra
  have odd:(1+H-m)%2=1:=by clear*-contra;omega
  have h:=deriv b s (2*k-2) db (by rw[ai];exact odd)
  rw[ai] at h;clear*-h lt;omega
 have bh:2<= k -> (1+H-m)%2=1 -> 2<= H-m:=by
  intro hi odd;have h:=deriv b s (2*k-2) db (by rw[ai];exact odd)
  rw[ai] at h;clear*-h hi;omega
 have af:0<= j:=Int.natCast_nonneg _;have τNon:0<=τ:=Int.natCast_nonneg _;have θNon:0<=θ:=Int.natCast_nonneg _;have ak : -1<= H:=by rw[ad];omega
 have ao:=uBlb k j H ρ τ o θ γ m (P.rootMultiplicity x)
  af ak av τNon ay aE aB am aM
  (fun h₁ h₂=>(unique _ (Or.inr (Or.inr ⟨rfl,h₁,h₂⟩))).1)
 have aS:min ((m+ufX k+1)/2) (θ-m)<=1+γ:=by clear*-aM aB;omega
 have source:planeMap B.source=planeMap M*(planeMap B.e)^8+(planeMap B.d)^8:=by
  simpa only[M,map_add,map_mul,map_pow] using congrArg planeMap B.source_form
 have aI:planeMap h=planeMap a*V^4+planeMap b*V^2+
   planeMap a*(planeMap M)^3*(planeMap M*(planeMap B.e)^8+(planeMap B.d)^8)*B.R^4/(planeMap B.d)^8:=by
  simpa only[t,w,ab,source] using sum
 have co:ufX k<= ord x (planeMap h):=by rw[ord_algebraMap];exact c0
 have aP (order0:τ=0) (pole:ρ<0):20*(-ρ)<=7*j+uqe k:=by
  have yo:o=0:=by simp[ay,order0]
  have wr:5*(-ord x V)+uhx k<= ord x (planeMap a)+ord x (planeMap b)-1:=by
   rw[ord_algebraMap,ord_algebraMap];change 5*m+uhx k<= j+(b.rootMultiplicity x:ℤ)-1;clear*-ad yo am aA order0;omega
  have ac:=uAZ1 x (planeMap a) (planeMap b) (planeMap h) V
   (planeMap M) (planeMap B.d) (planeMap B.e) B.R (ufX k) (uhx k)
   (g _ an) (g _ s) Ve (g _ l) (g _ B.d_ne) B.R_ne aj co aI wr
  rw[ord_algebraMap,ord_algebraMap] at ac
  change 4*(-ρ)+ufX k-3<= j \/
   20*(-ρ)<=7*j-3*((b.rootMultiplicity x:ℤ)-1)+10-2*uhx k at ac
  rw[<- ad] at ac;unfold ufX uhx at ac;unfold uqe;split_ifs at ac ⊢ with high one
  .have:=av high
   clear*-this af pole ac;omega
  .clear*-ak af pole ac;omega
  .clear*-ak af pole ac;omega
 have aO (positive:0< B.d.rootMultiplicity x):BetaNodeRootOrder j H ρ τ m (ufX k):=by
  have root:=(rootMultiplicity_pos B.d_ne).mp positive
  have cl:=uADt M B.d B.e B.source (Ndom.coeff 1) lc B.coprime
   B.source_form B.source_derivative x
  have aT:ord x (planeMap B.e)=0:=by
   rw[ord_algebraMap,rootMultiplicity_eq_zero (cl.1 root).1,Nat.cast_zero]
  have aX:0< ord x (planeMap B.d):=by rw[ord_algebraMap];exact_mod_cast positive
  have e:=uBVE x (planeMap a) (planeMap b) (planeMap h) V (planeMap M)
   (planeMap B.d) (planeMap B.e) B.R (ufX k) (g _ an) (g _ s) Ve (g _ l)
   (g _ B.d_ne) (g _ B.e_ne) B.R_ne aj aT aX co aI
  rw[ord_algebraMap,ord_algebraMap,ord_algebraMap,<-ad] at e;exact e
 exact ⟨liftY,flat,jets,Ve,⟨af,ak,av,τNon,
  ay,θNon,aA,aE,ao.1,ao.2.1,ao.2.2,aS,am,ap,bp,bh,unique,aP⟩,aO⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma uBPG (x:F)(A B C u:E)(b:A≠0)(c:B≠0)(d:C≠0)(a:u=A+B+C)(f:ord x C< ord x u) :
  ord x B<= ord x C\/ord x A=ord x C:=by
 by_cases h:ord x B<= ord x C
 .exact Or.inl h
 right
 by_contra! ne
 rcases lt_or_gt_of_ne ne with h₁|h₁
 .have e:=u2Z x b c d (by omega) h₁
  rw[<-a] at e;omega
 .have e:=u2Z x d b c h₁ (by omega)
  rw[show C+A+B=A+B+C by ring,<-a] at e
  omega
lemma uDAu (x:F)(a b c v M R lam:E)(γ θ:ℤ)(d:a≠0)(l:b≠0)(j:M≠0)(i:R≠0)(w:lam≠0)(p:ord x M=0)(lu:ord x lam=0)(md:rationalDerivative M=lam)(ab:0<= ord x a)(ac:0<= ord x b)(ad:0<= ord x c)(gn:0<=γ)(ah:γ=ord x a+2*ord x R)(ag:2*θ=ord x a+ord x b)(q:v≠0 -> 5*(-ord x v)<=2*θ)(k:c=a*v^4+b*v^2+a*M^3*R^4):3*ord x a<=10*γ:=by
 let P:=a*M^3*R^4;have pn:P≠0:=mul_ne_zero (mul_ne_zero d (pow_ne_zero 3 j)) (pow_ne_zero 4 i)
 have po:ord x P=2*γ-ord x a:=by
  unfold P
  rw[ord_mul _ (mul_ne_zero d (pow_ne_zero 3 j)) (pow_ne_zero 4 i),
   ord_mul _ d (pow_ne_zero 3 j),ord_pow _ j,ord_pow _ i,p]
  omega
 by_cases ae:ord x a<=2*γ
 .omega
 have n:ord x P< ord x c:=by rw[po];omega
 have f:v≠0:=by
  intro z;have e:c=P:=by rw[k,z];simp[P]
  rw[e] at n;omega
 let A:=a*v^4;let B:=b*v^2
 have r:ord x A=ord x a+4*ord x v:=by
  unfold A;rw[ord_mul _ d (pow_ne_zero 4 f),ord_pow _ f];ring
 have m:ord x B=ord x b+2*ord x v:=by
  unfold B;rw[ord_mul _ l (pow_ne_zero 2 f),ord_pow _ f];ring
 have ai:=q f
 rcases uBPG x A B P c (mul_ne_zero d (pow_ne_zero 4 f))
  (mul_ne_zero l (pow_ne_zero 2 f)) pn k n with h|h
 .rw[m,po] at h
  omega
 rw[r,po] at h
 by_cases af : -ord x v<=γ
 .omega
 have vr:ord x R=ord x v:=by omega
 let g:=(v/R)^4+M^3;obtain ⟨zn,zo⟩:=uAul x (v/R) M lam j w p lu md;change g≠0 at zn;change ord x g<=1 at zo
 have s:c=a*R^4*g+B:=by
  rw[k];unfold g B;field_simp;ring
 have o:ord x (a*R^4*g)=ord x a+4*ord x R+ord x g:=by
  rw[ord_mul _ (mul_ne_zero d (pow_ne_zero 4 i)) zn,ord_mul _ d (pow_ne_zero 4 i),ord_pow _ i];ring
 have y:ord x (a*R^4*g)< ord x B:=by rw[o,m];omega
 have t:=(uiJ x (mul_ne_zero (mul_ne_zero d (pow_ne_zero 4 i)) zn)
  (mul_ne_zero l (pow_ne_zero 2 f)) y).2
 rw[<-s,o] at t;omega
def usR (k:ℕ):ℤ:=if 2<= k then 0 else if 1<= k then 9 else 13
private lemma uDAv (k:ℕ)(a H ρ γ θ m:ℤ)(l:0<= a)(j : -1<= H)(e:2<= k->0<= H)(γlow : -1<=γ)(γhi:1<= k->0<=γ)(i:γ=a+2*ρ)(h:2*θ=a+H)(wr:5*m+uhx k<=2*θ)(unit:H = -1 -> 0<= m -> m%2=0)(b:3+2*γ-a< ufX k -> 1+H-2*m<=3+2*γ-a) :
  3*a<=10*γ+usR k:=by
 by_cases hi:2<= k
 .have h0:=e hi
  have f:=γhi (by omega)
  simp only[ufX,uhx,usR,if_pos hi] at wr b ⊢
  by_cases d:a<=2*γ
  .omega
  have c:=b (by omega)
  by_cases n:0<= m<;>omega
 by_cases lo:1<= k
 .have f:=γhi lo
  simp only[ufX,uhx,usR,if_neg hi,if_pos lo] at wr b ⊢
  by_cases d:a<=2*γ+2
  .omega
  have c:=b (by omega)
  have m0:0<= m:=by omega
  by_cases g:H = -1
  .have o:=unit g m0
   omega
  .omega
 simp only[ufX,uhx,usR,if_neg hi,if_neg lo] at wr b ⊢
 by_cases d:a<=2*γ+3
 .omega
 have c:=b (by omega)
 omega
lemma uDAw (x:F)(k:ℕ)(a b c V M R:E)(γ θ:ℤ)(f:a≠0)(l:b≠0)(d:V≠0)(g:M≠0)(j:R≠0)(t:ord x M=1)(m:0<= ord x a)(w:0<= ord x b)(o:2<= k->1<= ord x b)(γlow : -1<=γ)(γhi:1<= k->0<=γ)(n:γ=ord x a+2*ord x R)(y:2*θ=ord x a+ord x b-1)(v:ufX k<= ord x c)(wr:5*(-ord x V)+uhx k<=2*θ)(unit:ord x b=0 -> 0<=-ord x V -> (-ord x V)%2=0)(s:c=a*V^4+b*V^2+a*M^3*R^4):3*ord x a<=10*γ+usR k:=by
 let A:=a*V^4;let B:=b*V^2;let C:=a*M^3*R^4
 have q:ord x A=ord x a+4*ord x V:=by
  unfold A;rw[ord_mul _ f (pow_ne_zero 4 d),ord_pow _ d];ring
 have r:ord x B=ord x b+2*ord x V:=by
  unfold B;rw[ord_mul _ l (pow_ne_zero 2 d),ord_pow _ d];ring
 have i:ord x C=3+2*γ-ord x a:=by
  unfold C
  rw[ord_mul _ (mul_ne_zero f (pow_ne_zero 3 g)) (pow_ne_zero 4 j),
   ord_mul _ f (pow_ne_zero 3 g),ord_pow _ g,ord_pow _ j,t]
  omega
 have p (h:3+2*γ-ord x a< ufX k) :
   1+(ord x b-1)-2*(-ord x V)<=3+2*γ-ord x a:=by
  have low:ord x C< ord x c:=by rw[i];omega
  rcases uBPG x A B C c (mul_ne_zero f (pow_ne_zero 4 d))
   (mul_ne_zero l (pow_ne_zero 2 d))
   (mul_ne_zero (mul_ne_zero f (pow_ne_zero 3 g)) (pow_ne_zero 4 j)) s low with e|e
  .rw[r,i] at e
   omega
  .rw[q,i] at e
   omega
 exact uDAv k (ord x a) (ord x b-1) (ord x R) γ θ (-ord x V)
  m (by omega) (fun h=>by have:=o h;omega) γlow γhi n (by omega)
  wr (fun h=>unit (by omega)) p
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY ubY.ubN
open ucB ucP udk ujA ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5500
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "Lx" => FractionRing L[X]
local notation "J" => (algebraMap L[X] Lx)
local notation "jK" => (algebraMap K L)
local notation (priority := high) "X" => Polynomial.X
private lemma uAh5:Ndom≠0:=fun z=>by
 have h:=udu;rw[z,natDegree_zero] at h;omega
private lemma uCTq (i:I):Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=ue4;have a:Ndom.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom (BinaryIRSProfile.domain i) a;rw[line,rootMultiplicity_C] at d;have p:=(rootMultiplicity_pos uAh5).mpr (ujw i);omega
private lemma umk (f:K[X])(a:f≠0):planeMap f≠0:=fun z =>
 a ((IsFractionRing.injective K[X] E) (by simpa using z))
private lemma uAGl {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativePureSquareData S p q r)(d:D.gj 1≠0)(w:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(i:I)(ak:D.k i<=3)(ad:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  let x:=BinaryIRSProfile.domain i
  3*((D.gj 2).rootMultiplicity x:ℤ) <=
   10*ord x data.rootK+usR (D.k i)-(if D.k i=3 then 27 else 0):=by
 dsimp only;let x:=BinaryIRSProfile.domain i;let a:=D.gj 2;let b:=D.gj 1;let c:=D.gj 0;let v:=planeValue S;let γ:=ord x data.rootK;let ρ:=ord x data.R;let α:=(a.rootMultiplicity x:ℤ);have an:a≠0:=D.ucc;have l:=umk _ uAh5;have aa:=umk _ (C_ne_zero.mpr ue4.2.1);have o:ord x (planeMap Ndom)=1:=by rw[ord_algebraMap,uCTq i,Nat.cast_one]
 obtain ⟨g,g4,kForm⟩:=data.root_form;have gn:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
 have n:=umk _ (C_ne_zero.mpr gn)
 have gamma:γ=α+2*ρ:=by
  unfold γ
  rw[kForm,ord_mul _ (umk _ an) (pow_ne_zero 2 (mul_ne_zero n data.R_ne)),
   ord_pow _ (mul_ne_zero n data.R_ne),ord_mul _ n data.R_ne,ord_algebraMap,ord_algebraMap,
   rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
 have j:=congrArg (ord x) data.resultant_eq
 rw[ord_mul _ (mul_ne_zero (umk _ D.ResY_ne_zero) (umk _ an)) aa,
  ord_mul _ (umk _ D.ResY_ne_zero) (umk _ an),ord_mul _
  (pow_ne_zero 11 l) (pow_ne_zero 10 data.rootK_ne),ord_pow _ l,ord_pow _ data.rootK_ne,o,
  ord_algebraMap,ord_algebraMap,ord_algebraMap,rootMultiplicity_C] at j
 norm_num only[Nat.cast_ofNat,Nat.cast_zero,add_zero,mul_one] at j;change (D.ResY.rootMultiplicity x:ℤ)+α=11+10*γ at j;have f:=(le_rootMultiplicity_iff D.ResY_ne_zero).mpr (D.uAkS i);change u05 (D.k i)<= D.ResY.rootMultiplicity x at f;have ae : -1<=γ:=by unfold α at j;omega
 have ac (hi:1<= D.k i):0<=γ:=by
  unfold u05 at f;split_ifs at f<;>(dsimp only[α] at j gamma;omega)
 by_cases m:D.k i=3
 .have a1:=(u2c i m ad).2.2.2
  change a.rootMultiplicity x=1 at a1;have a':α=1:=by unfold α;rw[a1,Nat.cast_one]
  rw[m] at f;change 29<= D.ResY.rootMultiplicity x at f;change 3*α<=10*γ+usR (D.k i)-(if D.k i=3 then 27 else 0);rw[m];norm_num[usR];omega
 suffices h:3*α<=10*γ+usR (D.k i) by
  simpa only[if_neg m,sub_zero] using h
 obtain ⟨liftY,flat,jets,Vn,Cn,Pn,Rn⟩:=uATL x (D.y i)
  (planeMap a) (planeMap b) (planeMap c) (planeMap p) (planeMap q) (planeMap r) v
  (umk _ an) (umk _ w)
 let V:=v+planeMap liftY;change V≠0 at Vn;let δ:=S.p.comp (X^2);let U:=S.R+δ*liftY;let h:=D.f1.eval liftY;let P:=p+q*liftY;let R:=r+q*liftY^2
 have dh:h=a*liftY^4+b*liftY^2+c:=by
  unfold h;rw[D.umE,Fin.sum_univ_three];simp[eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c];ring
 have hn:h≠0:=fun z=>Cn (by simpa only[dh,map_add,map_mul,map_pow,map_zero] using congrArg planeMap z)
 have pn:P≠0:=fun z=>Pn (by simpa only[P,map_add,map_mul,map_zero] using congrArg planeMap z)
 have rn:R≠0:=fun z=>Rn (by simpa only[R,map_add,map_mul,map_pow,map_zero] using congrArg planeMap z)
 have δn:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have Vq:V=planeMap U/planeMap δ:=by
  have:=umk _ δn;unfold V U v planeValue;simp only[map_add,map_mul];change planeMap S.R/planeMap δ+planeMap liftY=_;field_simp
 have un:U≠0:=fun z=>Vn (by rw[Vq,z,map_zero,zero_div])
 have sm:D.k i<=4:=by omega
 obtain ⟨_,cr⟩:=uAiw S i sm p q r liftY flat jets un p2 q2 r2 pn rn
 have af:planeMap R=planeMap q*V^2:=by
  simp only[R,V,map_add,map_mul,map_pow,add_pow_char _ _ 2];rw[data.centre];dsimp only[v];ring
 have ab:=congrArg (ord x) af;rw[ord_algebraMap,ord_mul _ (umk _ w) (pow_ne_zero 2 Vn),ord_pow _ Vn,ord_algebraMap] at ab;have hC:=(le_rootMultiplicity_iff hn).mpr (uAGh i sm liftY jets);have hB:=(le_rootMultiplicity_iff d).mpr (ul2 (D:=D) i);change 2*D.k i-1<= h.rootMultiplicity x at hC;change 2*D.k i-3<= b.rootMultiplicity x at hB
 have wr:5*(-ord x V)+uhx (D.k i)<=2*(q.rootMultiplicity x:ℤ):=by
  change min ((b.rootMultiplicity x:ℤ)+2*(D.k i:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(D.k i:ℤ)-2))<=2*(R.rootMultiplicity x:ℤ)+ord x V at cr
  rw[ab] at cr;unfold uhx;split_ifs<;>omega
 have c0:ufX (D.k i)<= ord x (planeMap h):=by
  rw[ord_algebraMap];unfold ufX;split_ifs<;>omega
 have s:=data.q_form;unfold udN at s;rw[map_mul] at s;have t:=congrArg (ord x) s
 have ag:ord x (planeMap (C (Ndom.coeff 1)))=0:=by
  rw[ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 rw[ord_pow _ (umk _ w),ord_mul _ aa
  (div_ne_zero (mul_ne_zero (umk _ an) (umk _ d)) l),
  ord_div _ (mul_ne_zero (umk _ an) (umk _ d)) l,
  ord_mul _ (umk _ an) (umk _ d),o,ord_algebraMap,ag] at t
 norm_num only[Nat.cast_zero,Nat.cast_ofNat,zero_add] at t
 have qo:2*(q.rootMultiplicity x:ℤ)=ord x (planeMap a)+ord x (planeMap b)-1:=by
  exact t
 have unit (b0:ord x (planeMap b)=0) (m0:0<=-ord x V):(-ord x V)%2=0:=by
  by_contra! neq
  have ai:(ord x V)%2=1:=by omega
  have vo:ord x (planeMap b*V)=ord x V:=by
   rw[ord_mul _ (umk _ d) Vn,b0,zero_add]
  have e:=uq2 x (mul_ne_zero (umk _ d) Vn) (by rw[vo];exact ai)
  have vF:planeMap b*V=planeMap (b*U)/planeMap δ:=by rw[Vq,map_mul,mul_div_assoc]
  rw[vo,vF] at e;have ah:=(u0q S i sm liftY flat jets).2.1
  have d0:(X-C x)^0*δ∣(b*U).derivative :=
   (mul_dvd_mul_right (pow_dvd_pow _ (Nat.zero_le _)) δ).trans ah
  have aj:=u8Q x (b*U) δ δn (uif _) 0 d0;have al:1<= ord x V:=aj.elim (fun z=>(e.1 z).elim) (fun h=>by rw[e.2] at h;omega)
  omega
 have form:planeMap h=planeMap a*V^4+planeMap b*V^2+planeMap a*(planeMap Ndom)^3*data.R^4:=by
  rw[dh,map_add,map_add,map_mul,map_mul,map_pow,map_pow,data.quartic]
  rw[show V^4=v^4+(planeMap liftY)^4 from add_pow_char_pow v (planeMap liftY) 2 2,
   show V^2=v^2+(planeMap liftY)^2 from add_pow_char v (planeMap liftY) 2]
  dsimp only[a,b,v];ring
 have e:=uDAw x (D.k i) (planeMap a) (planeMap b) (planeMap h) V (planeMap Ndom)
  data.R γ (q.rootMultiplicity x) (umk _ an) (umk _ d) Vn l data.R_ne o
  (by rw[ord_algebraMap];omega) (by rw[ord_algebraMap];omega)
  (fun hi=>by rw[ord_algebraMap];omega) ae ac (by rw[ord_algebraMap];exact gamma)
  qo c0 wr unit form
 rw[ord_algebraMap] at e;exact e
private lemma uDAt (D:ubN)(a:∀ i,D.k i<=3) :
  (∑ i:I,(usR (D.k i)-(if D.k i=3 then 27 else 0)))=
   9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
 have b (i:I):usR (D.k i)-(if D.k i=3 then 27 else 0)=
   (if D.k i=0 then (13:ℤ) else 0)+(if D.k i=1 then 9 else 0)-(if 3<= D.k i then 27 else 0):=by
  unfold usR;have s:=a i;split_ifs<;>omega
 simp only[b,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
  add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
 unfold n0 n1 n3;ring
private lemma uAGk {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativePureSquareData S p q r)(bn:D.gj 1≠0)(qn:q≠0)(r2:r^2=(D.gj 1*D.gj 0).derivative)(x:L)(w:∀ i:I,jK (BinaryIRSProfile.domain i)≠x) :
  3*(((D.gj 2).map jK).rootMultiplicity x:ℤ)<=10*ord x (extend jK data.rootK):=by
 let A:=(D.gj 2).map jK;let B:=(D.gj 1).map jK;let C₀:=(D.gj 0).map jK;let Q:=q.map jK;let R₀:=r.map jK;let M:=Ndom.map jK;let v:=extend jK (planeValue S);let R:=extend jK data.R;let γ:=ord x (extend jK data.rootK);let lam:=J (C (jK (Ndom.coeff 1)))
 have un (f:L[X]) (hn:f≠0):J f≠0:=fun z=>hn
  ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have c (f:K[X]) (hn:f≠0):f.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr hn;have an:J A≠0:=un _ (c _ D.ucc);have a:J B≠0:=un _ (c _ bn);have h:J Q≠0:=un _ (c _ qn);have j:J M≠0:=un _ (c _ uAh5);have b:R≠0:=(_root_.map_ne_zero (extend jK)).mpr data.R_ne;have unit:=u0m x w;have n:M.rootMultiplicity x=0:=rootMultiplicity_eq_zero unit;have o:ord x (J M)=0:=by rw[ord_algebraMap,n,Nat.cast_zero]
 have m:lam≠0:=un _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr ue4.2.1));have lu:ord x lam=0:=by unfold lam;rw[ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have md:rationalDerivative (J M)=lam:=by
  unfold M lam;rw[ufU,derivative_map,ue4.1,Polynomial.map_C]
 have re:=data.resultant_orders x;change (((D.ResY.map jK).rootMultiplicity x):ℤ)+A.rootMultiplicity x=11*(M.rootMultiplicity x:ℤ)+10*γ at re;rw[n] at re;have g0:0<=γ:=by omega
 obtain ⟨g,g4,kform⟩:=data.root_form;have gn:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
 have d:J (C (jK g))≠0:=un _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr gn))
 have ad:extend jK data.rootK=J A*(J (C (jK g))*R)^2:=by
  simpa only[A,R,map_mul,map_pow,extend_algebraMap,Polynomial.map_C] using congrArg (extend jK) kform
 have ab:γ=ord x (J A)+2*ord x R:=by
  unfold γ;have v0:ord x (J (C (jK g)))=0:=by rw[ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
  rw[ad,ord_mul _ an (pow_ne_zero 2 (mul_ne_zero d b)),ord_pow _ (mul_ne_zero d b),
   ord_mul _ d b,v0,zero_add,Nat.cast_ofNat]
 have ac:(J Q)^2=lam*(J A*J B/J M):=by
  simpa only[udN,A,B,M,Q,lam,map_mul,map_pow,map_div₀,extend_algebraMap,
   Polynomial.map_C,Polynomial.map_mul] using congrArg (extend jK) data.q_form
 have l:=congrArg (ord x) ac
 rw[ord_pow _ h,ord_mul _ m (div_ne_zero (mul_ne_zero an a) j),
  ord_div _ (mul_ne_zero an a) j,ord_mul _ an a,o,lu,zero_add,sub_zero] at l
 have y:2*(Q.rootMultiplicity x:ℤ)=ord x (J A)+ord x (J B):=by
  simpa only[ord_algebraMap,Nat.cast_ofNat] using l
 have centre:J R₀=J Q*v^2:=by
  simpa only[R₀,Q,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.centre
 have s:=uy7 S 1 0;rw[<-r2,map_pow] at s
 have ae:(J R₀)^2*v=J (((D.gj 1)*((D.Pj 0).comp (X^2))+(D.gj 0)*((D.Pj 1).comp (X^2))).map jK):=by
  simpa only[R₀,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) s
 have aa:J C₀=J A*v^4+J B*v^2+J A*(J M)^3*R^4:=by
  simpa only[A,B,C₀,v,M,R,map_add,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.quartic
 have t (vn:v≠0):5*(-ord x v)<=2*(Q.rootMultiplicity x:ℤ):=by
  have k:J R₀≠0:=centre ▸ mul_ne_zero h (pow_ne_zero 2 vn);have er:=congrArg (ord x) ae
  rw[ord_mul _ (pow_ne_zero 2 k) vn,ord_pow _ k,centre,
   ord_mul _ h (pow_ne_zero 2 vn),ord_pow _ vn,ord_algebraMap,ord_algebraMap] at er
  omega
 have e:=uDAu x (J A) (J B) (J C₀) v (J M) R lam γ
  (Q.rootMultiplicity x) an a j b m o lu md
  (by rw[ord_algebraMap];omega) (by rw[ord_algebraMap];omega) (by rw[ord_algebraMap];omega)
  g0 ab y t aa
 rw[ord_algebraMap] at e;exact e
lemma NativePureSquareData.finite_degree_bound {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativePureSquareData S p q r)(g:D.gj 1≠0)(j:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(l:r^2=(D.gj 1*D.gj 0).derivative)(d:∀ i,D.k i<=3)(m:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  3*((D.gj 2).natDegree:ℤ)<=10*spatialDegree data.rootK+
   9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
 let A:=(D.gj 2).map jK;let a:=extend jK data.rootK;let dom:=(Finset.univ:Finset I).map uh4;let c:=A.roots.toFinset∪((ratModel a).num.roots.toFinset∪(ratModel a).denom.roots.toFinset);let all:=dom∪c;let extra:=all\dom;let b (x:L):=3*(A.rootMultiplicity x:ℤ)-10*ord x a
 have n (i:I):b (uh4 i)<=
   usR (D.k i)-(if D.k i=3 then 27 else 0):=by
  have e:=uAGl data g j p2 q2 l i (d i) (m i)
  change 3*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)-10*
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)<=_
  unfold A;rw[<-eq_rootMultiplicity_map (jK).injective,ord_extend jK _ _ data.rootK_ne];dsimp only at e;omega
 have ab:(∑ x∈dom,b x)<=9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
  unfold dom;rw[Finset.sum_map,<-uDAt D d];exact Finset.sum_le_sum (fun i _=>n i)
 have aa:(∑ x∈extra,b x)<=0:=by
  apply Finset.sum_nonpos;intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he =>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=uAGk data g j l x h;change 3*(A.rootMultiplicity x:ℤ)<=10*ord x a at ec;dsimp only[b];omega
 have o:dom⊆all:=Finset.subset_union_left;have v:all=dom∪extra:=(Finset.union_sdiff_of_subset o).symm;have w:Disjoint dom extra:=Finset.disjoint_sdiff
 have s:(∑ x∈all,b x)<=9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
  rw[v,Finset.sum_union w];omega
 have t:=ujo A all
  (Finset.subset_union_left.trans (Finset.subset_union_right:c⊆all))
 have f:=ujp a all
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right:c⊆all)))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right:c⊆all)))
 change (∑ x∈all,ord x a)=spatialDegree a at f;have z:spatialDegree a=spatialDegree data.rootK:=uec jK _ data.rootK_ne;have y:A.natDegree=(D.gj 2).natDegree:=natDegree_map_eq_of_injective (jK).injective _;simp only[b,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Nat.cast_sum,t,y,f,z] at s;omega
lemma NativePureSquareData.uCDU {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativePureSquareData S p q r)(l:D.gj 1≠0)(m:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(n:r^2=(D.gj 1*D.gj 0).derivative)(f:∀ i,D.k i<=3)(o:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  3*((D.gj 2).natDegree:ℤ)<=11*spatialDegree data.rootK+
   6*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
 let A:=(D.gj 2).map jK;let a:=extend jK data.rootK;let dom:=(Finset.univ:Finset I).map uh4;let c:=A.roots.toFinset∪((ratModel a).num.roots.toFinset∪(ratModel a).denom.roots.toFinset);let all:=dom∪c;let extra:=all\dom;let b (x:L):=3*(A.rootMultiplicity x:ℤ)-11*ord x a
 have t (i:I):b (uh4 i)<=
   (if D.k i=0 then (14:ℤ) else 0)+(if D.k i=1 then 6 else 0)-(if 3<=D.k i then 27 else 0):=by
  have e:=uAGl data l m p2 q2 n i (f i) (o i)
  change 3*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)-11*
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)<=_
  unfold A;rw[<-eq_rootMultiplicity_map (jK).injective,ord_extend jK _ _ data.rootK_ne];let x:=BinaryIRSProfile.domain i;obtain ⟨g,g4,kForm⟩:=data.root_form;have gn:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
  have d:=umk _ (C_ne_zero.mpr gn)
  have gamma:ord x data.rootK=((D.gj 2).rootMultiplicity x:ℤ)+2*ord x data.R:=by
   rw[kForm,ord_mul _ (umk _ D.ucc) (pow_ne_zero 2 (mul_ne_zero d data.R_ne)),
    ord_pow _ (mul_ne_zero d data.R_ne),ord_mul _ d data.R_ne,ord_algebraMap,ord_algebraMap,
    rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  unfold x at gamma;dsimp only at e;unfold usR at e;have si:=f i
  by_cases ad:3<=ord (BinaryIRSProfile.domain i) data.rootK
  .split_ifs at e ⊢ <;> omega
  have lo: -1<=ord (BinaryIRSProfile.domain i) data.rootK:=by split_ifs at e <;> omega
  have hi:ord (BinaryIRSProfile.domain i) data.rootK<=2:=by omega
  interval_cases hh:ord (BinaryIRSProfile.domain i) data.rootK <;> split_ifs at e ⊢ <;> omega
 have ac:(∑ x∈dom,b x)<=6*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  unfold dom;rw[Finset.sum_map];apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>t i)).trans
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
  unfold n0 n1 n3;exact le_of_eq (by ring)
 have ab:(∑ x∈extra,b x)<=0:=by
  apply Finset.sum_nonpos;intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he =>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=uAGk data l m n x h;change 3*(A.rootMultiplicity x:ℤ)<=10*ord x a at ec;dsimp only[b];omega
 have v:dom⊆all:=Finset.subset_union_left;have aa:all=dom∪extra:=(Finset.union_sdiff_of_subset v).symm;have dis:Disjoint dom extra:=Finset.disjoint_sdiff
 have w:(∑ x∈all,b x)<=6*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  rw[aa,Finset.sum_union dis];omega
 have y:=ujo A all
  (Finset.subset_union_left.trans (Finset.subset_union_right:c⊆all))
 have j:=ujp a all
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right:c⊆all)))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right:c⊆all)))
 change (∑ x∈all,ord x a)=spatialDegree a at j;have km:spatialDegree a=spatialDegree data.rootK:=uec jK _ data.rootK_ne;have am:A.natDegree=(D.gj 2).natDegree:=natDegree_map_eq_of_injective (jK).injective _;simp only[b,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Nat.cast_sum,y,am,j,km] at w;omega
lemma NativePureSquareData.uCDT {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativePureSquareData S p q r)(m:D.gj 1≠0)(n:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(o:r^2=(D.gj 1*D.gj 0).derivative)(j:∀ i,D.k i<=3)(t:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  3*((D.gj 2).natDegree:ℤ)+2*((uby.denominator (D.gj 2)).natDegree:ℤ)<=11*spatialDegree data.rootK+
   8*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
 let A:=(D.gj 2).map jK;let a:=extend jK data.rootK;let dom:=(Finset.univ:Finset I).map uh4;let c:=A.roots.toFinset∪((ratModel a).num.roots.toFinset∪(ratModel a).denom.roots.toFinset);let all:=dom∪c;let extra:=all\dom;let d (x:L):=(A.rootMultiplicity x:ℤ)%2;let b (x:L):=3*(A.rootMultiplicity x:ℤ)+2*d x-11*ord x a
 have v (i:I):b (uh4 i)<=
   (if D.k i=0 then (16:ℤ) else 0)+(if D.k i=1 then 8 else 0)-(if 3<=D.k i then 27 else 0):=by
  have e:=uAGl data m n p2 q2 o i (j i) (t i)
  change 3*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)+
   2*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)%2)-11*
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)<=_
  unfold A;rw[<-eq_rootMultiplicity_map (jK).injective,ord_extend jK _ _ data.rootK_ne];let x:=BinaryIRSProfile.domain i;obtain ⟨g,g4,kForm⟩:=data.root_form;have gn:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
  have f:=umk _ (C_ne_zero.mpr gn)
  have gamma:ord x data.rootK=((D.gj 2).rootMultiplicity x:ℤ)+2*ord x data.R:=by
   rw[kForm,ord_mul _ (umk _ D.ucc) (pow_ne_zero 2 (mul_ne_zero f data.R_ne)),
    ord_pow _ (mul_ne_zero f data.R_ne),ord_mul _ f data.R_ne,ord_algebraMap,ord_algebraMap,
    rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  unfold x at gamma;dsimp only at e;unfold usR at e;have si:=j i
  by_cases af:3<=ord (BinaryIRSProfile.domain i) data.rootK
  .split_ifs at e ⊢ <;> omega
  have lo: -1<=ord (BinaryIRSProfile.domain i) data.rootK:=by split_ifs at e <;> omega
  have hi:ord (BinaryIRSProfile.domain i) data.rootK<=2:=by omega
  interval_cases hh:ord (BinaryIRSProfile.domain i) data.rootK <;> split_ifs at e ⊢ <;> omega
 have ae:(∑ x∈dom,b x)<=8*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  unfold dom;rw[Finset.sum_map];apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>v i)).trans
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
  unfold n0 n1 n3;exact le_of_eq (by ring)
 have ad:(∑ x∈extra,b x)<=0:=by
  apply Finset.sum_nonpos;intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he =>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=uAGk data m n o x h;change 3*(A.rootMultiplicity x:ℤ)<=10*ord x a at ec;dsimp only[b,d]
  by_cases norm:2<=ord x a
  .omega
  by_cases ag:ord x a=1
  .omega
  omega
 have w:dom⊆all:=Finset.subset_union_left;have ac:all=dom∪extra:=(Finset.union_sdiff_of_subset w).symm;have dis:Disjoint dom extra:=Finset.disjoint_sdiff
 have y:(∑ x∈all,b x)<=8*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  rw[ac,Finset.sum_union dis];omega
 have aa:=ujo A all
  (Finset.subset_union_left.trans (Finset.subset_union_right:c⊆all))
 have l:=ujp a all
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right:c⊆all)))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right:c⊆all)))
 change (∑ x∈all,ord x a)=spatialDegree a at l;have km:spatialDegree a=spatialDegree data.rootK:=uec jK _ data.rootK_ne;have am:A.natDegree=(D.gj 2).natDegree:=natDegree_map_eq_of_injective (jK).injective _
 have ab:(∑ x∈all,d x) =
   ((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc all
   (Finset.subset_union_left.trans Finset.subset_union_right)
  rw[h,Nat.cast_sum];apply Finset.sum_congr rfl;intro x _;dsimp only[d,A];omega
 simp only[b,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Nat.cast_sum,aa,am,l,km,ab] at y;omega
lemma NativePureSquareData.uDIL {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativePureSquareData S p q r)(c:D.gj 1≠0)(d:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(t:q^2=(D.gj 2*D.gj 1).derivative)(f:r^2=(D.gj 1*D.gj 0).derivative)(o:∀ i,D.k i<=3)(g:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  ((ujU D).card:ℤ)-(D.n0:ℤ)<= spatialDegree data.rootK:=by
 let a:=extend jK data.rootK;let dom:=(Finset.univ:Finset I).map uh4;let n:=(ratModel a).num.roots.toFinset∪(ratModel a).denom.roots.toFinset;let all:=dom∪n
 have j (i:I) : (if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then (1:ℤ) else 0)-(if D.k i=0 then (1:ℤ) else 0)<=ord (uh4 i) a:=by
  have e:=uAGl data c d p2 t f i (o i) (g i);change _<=ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK);rw[ord_extend jK _ _ data.rootK_ne];dsimp only at e;unfold usR at e
  by_cases b:D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0
  . have w:=b.1
    have v:=(rootMultiplicity_pos D.ucc).mpr (show IsRoot (D.gj 2) (BinaryIRSProfile.domain i) from b.2);rw[if_pos b];split_ifs at e ⊢<;>omega
  rw[if_neg b];split_ifs at e ⊢<;>omega
 have m : ((ujU D).card:ℤ)-(D.n0:ℤ)<=∑ x∈dom,ord x a:=by
  have s:(∑ i:I,((if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then (1:ℤ) else 0)-(if D.k i=0 then (1:ℤ) else 0)))=((ujU D).card:ℤ)-(D.n0:ℤ):=by
   unfold n0 ujU;rw[Finset.sum_sub_distrib];rw[<-Finset.sum_filter,<-Finset.sum_filter];simp only[Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold dom;rw[Finset.sum_map,<-s];exact Finset.sum_le_sum (fun i _=>j i)
 have l:0<=∑ x∈all\dom,ord x a:=by
  apply Finset.sum_nonneg;intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he =>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have y:=uAGk data c d f x h;unfold a;omega
 have deg:=ujp a all (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
 change (∑ x∈all,ord x a)=spatialDegree a at deg
 rw[<-uec jK _ data.rootK_ne,<-deg,
  <-Finset.sum_sdiff (show dom⊆all from Finset.subset_union_left)]
 exact le_add_of_nonneg_of_le l m
lemma NativePureSquareData.uCcB {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativePureSquareData S p q r)(l:D.gj 1≠0)(m:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(n:r^2=(D.gj 1*D.gj 0).derivative)(v:∀ i,D.k i<=3)(o:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  ((uby.denominator (D.gj 2)).natDegree:ℤ) <=
   spatialDegree data.rootK+2*(D.n0:ℤ):=by
 let A:=(D.gj 2).map jK;let a:=extend jK data.rootK;let dom:=(Finset.univ:Finset I).map uh4;let t:=A.roots.toFinset ∪ ((ratModel a).num.roots.toFinset ∪ (ratModel a).denom.roots.toFinset);let all:=dom ∪ t;let d (x:L):=(A.rootMultiplicity x:ℤ) % 2;let b (x:L):=d x-ord x a;let c (i:I):=(if D.k i=0 then (2:ℤ) else 0)
 have s (i:I):b (uh4 i)<=c i:=by
  have e:=uAGl data l m p2 q2 n i (v i) (o i)
  change (A.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ) % 2 -
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)<=_
  unfold A c;rw[<-eq_rootMultiplicity_map (jK).injective,ord_extend jK _ _ data.rootK_ne];let x:=BinaryIRSProfile.domain i;obtain ⟨g,g4,kForm⟩:=data.root_form;have gn:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
  have f:=umk _ (C_ne_zero.mpr gn)
  have gamma:ord x data.rootK=((D.gj 2).rootMultiplicity x:ℤ)+2*ord x data.R:=by
   rw[kForm,ord_mul _ (umk _ D.ucc) (pow_ne_zero 2 (mul_ne_zero f data.R_ne)),
    ord_pow _ (mul_ne_zero f data.R_ne),ord_mul _ f data.R_ne,ord_algebraMap,ord_algebraMap,
    rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  unfold x at gamma;dsimp only at e;unfold usR at e;split_ifs at e ⊢<;>omega
 have ab:(∑ x∈dom,b x)<=2*(D.n0:ℤ):=by
  have w:(∑ i:I,c i)=2*(D.n0:ℤ):=by
   simp only[c,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
    Finset.sum_const,nsmul_eq_mul]
   unfold n0;ring
  unfold dom;rw[Finset.sum_map,<-w];exact Finset.sum_le_sum (fun i _=>s i)
 have aa:(∑ x∈all\dom,b x)<=0:=by
  apply Finset.sum_nonpos;intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he =>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=uAGk data l m n x h;change 3*(A.rootMultiplicity x:ℤ)<=10*ord x a at ec;dsimp only[b,d];omega
 have j:(∑ x∈all,b x)<=2*(D.n0:ℤ):=by
  rw[<-Finset.sum_sdiff (show dom⊆all from Finset.subset_union_left)];omega
 have deg:=ujp a all
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 change (∑ x∈all,ord x a)=spatialDegree a at deg
 have y:(∑ x∈all,d x) =
   ((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc all
   (Finset.subset_union_left.trans Finset.subset_union_right)
  rw[h,Nat.cast_sum];apply Finset.sum_congr rfl;intro x _;dsimp only[d,A];omega
 unfold b at j;rw[Finset.sum_sub_distrib,y,deg] at j;rw[<-uec jK _ data.rootK_ne];change _ <= spatialDegree a+_;omega
end
section
open Polynomial ubY ubY.ubN
open ucb uea uby ucB
open ubl udD ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
lemma uAGn {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I}(a:NativeAt f z P Az)(c:GeometricRepresentative a)(b:ujF.Geometry f) :
  (ubQ.upf a.D -> utS a.D) /\
   a.D.W_F+1-5*wY+2*(a.D.n0+a.D.n1)<531402:=by have cap (i:I):f.k i<=3:=a.orders ▸ c.orderCap i;have d:=ucg.ueQ a cap;constructor;{exact b.fourth a c.orderCap};{rw[a.weight,d.1,d.2.1];have e:=b.plane;norm_num[wY];omega}
lemma uAVg {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I}(a:NativeAt f z P Az) :
  uui a.D =
    Finset.univ.filter (fun i=>f.k i=1/\ueK.exceptional f i) /\
   ujU a.D =
    Finset.univ.filter (fun i=>f.k i=2/\ueK.exceptional f i):=by constructor;{ext i;simp only[uui,Finset.mem_filter,Finset.mem_univ,true_and,a.orders,a.slopeFibre]};{rw[urY];ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and,a.orders,a.slopeFibre]}
end
section
open Polynomial ubY ubY.ubN ubY.ubh
open uea uby ucP ucb
open ubl udD ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5400
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
lemma uCWM {u₀ u₁:I-> K} {d:ℕ} {f:Model u₀ u₁ d}
  {z:K} {P:K[X]} {Az:Finset I}(a:NativeAt f z P Az)(b:LowRepresentative a)(e:ujF.Geometry f)(S:ubh a.D)(p0:S.P0=0)(c:a.D.gj 1≠0)(h:rationalDerivative (udN a.D)=0)(g:ubQ.upf a.D) :
  let D:=a.D
  ∃ p q r:K[X],∃ data:NativePureSquareData S p q r,
   q≠0/\S.M21≠0/\p^2=(D.gj 2*D.gj 0).derivative /\
   q^2=(D.gj 2*D.gj 1).derivative/\r^2=(D.gj 1*D.gj 0).derivative /\
   2*(q.natDegree:ℤ)=((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152 /\
   3*((D.gj 2).natDegree:ℤ)<=10*spatialDegree data.rootK+
    9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
 obtain ⟨hi,width⟩:=uAGn a ⟨b.gapLo,b.degreeHi,b.orderCap⟩ e;obtain ⟨p,q,r,qn,p2,q2,r2⟩:=uABN c width;obtain ⟨data⟩:=uCaY S p0 (hi g) p q r qn p2 q2 r2 h
 exact ⟨p,q,r,data,qn,uA9X S c width,p2,q2,r2,data.q_degree c qn,
  data.finite_degree_bound c qn p2 q2 r2 b.orderCap a.primitiveFibre⟩
lemma uCaZ {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I}(a:NativeAt f z P Az)(c:GeometricRepresentative a)(b:ujF.DerivativeGate f) :
  1000*(a.D.W_F-5242874)+1360*(a.D.n0+a.D.n1)<334947001+1053*a.D.n3:=by obtain ⟨e0,e1,_,e3⟩:=ucg.ueQ a (a.orders ▸ c.orderCap);rw[a.weight,e0,e1,e3];exact b
end
section
open Polynomial ubl ubY ubY.ubN
open ucB ucP ucb ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6900
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0 :=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma Mn:planeMap Ndom≠0:=nz _ (fun z=>by
 have h:=udu;rw[z,natDegree_zero] at h;omega)
private lemma uBli (t l a φ d k ε r b v:ℤ)(i:1000*t+1360*l<334947001+1053*v)(g:1048576+4*v+φ<= b+d+4*l)(m:a<= t)(φcap:φ<= t)(n:d<= t+φ)(o:k+ε+5<=2*t)(ε0:0<=ε)(c:b<=φ+t-4\/b<=2*φ+2*ε-2)(f:b<=k\/b<=2*a+4*r)(s:2*r+d<=k-1)(h:524288+4*v<=r+k+3*l)(q:0<=l)(w:0<=v)(j:t+2*l<=531401):False:=by rcases f with p|p <;> rcases c with e|e <;> linarith
lemma uAGp {D:ubN}(S:ubh D)(q r:K[X])(c:q≠0)(un:ud5 S q r≠0)(d:(q.natDegree:ℤ)=1048576+spatialDegree (rationalOdd (udN D)))(g:(r.natDegree:ℤ)<=(D.W_F:ℤ)-5242874+3*wY-1) :
  let φ:=spatialDegree (rationalOdd (udN D));let t:=(D.W_F:ℤ)-5242874;let ε:=max 0 (spatialDegree (planeValue S)-wY);let E₀:=spatialDegree (planeMap q*ud5 S q r)
  E₀<=φ+t-4\/E₀<=2*φ+2*ε-2:=by
 let v:=planeValue S;let p:=planeMap r+planeMap q*v^2;have b:p≠0:=fun z=>un (by change p/(planeMap Ndom)^2=0;rw[z,zero_div])
 have de:spatialDegree (planeMap q*ud5 S q r)=
   (q.natDegree:ℤ)+spatialDegree p-4194304:=by
  rw[uc8 (nz _ c) un,spatialDegree_algebraMap];change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_;rw[ufz b (pow_ne_zero _ Mn),udA Mn,spatialDegree_algebraMap,udu];norm_num;ring
 dsimp only;rw[de];have f:(wY:ℤ)=1048575:=by decide
 have e:spatialDegree p<= r.natDegree \/
   spatialDegree p<= q.natDegree+2*spatialDegree v:=by
  by_cases a:v=0
  .left
   unfold p;rw[a,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
  .have h:=ukm b
   change spatialDegree p<= max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
   rw[spatialDegree_algebraMap,uc8 (nz _ c) (pow_ne_zero _ a),
    spatialDegree_algebraMap,udA a] at h
   exact le_max_iff.mp h
 rcases e with first|second
 .left;omega
 .right
  have h:=le_max_right (0:ℤ) (spatialDegree v-wY)
  change (q.natDegree:ℤ)+spatialDegree p-4194304<=
   2*spatialDegree (rationalOdd (udN D))+
    2*max 0 (spatialDegree v-wY)-2
  linarith only[second,h,d,f]
lemma uAGm {D:ubN}(S:ubh D)(r:K[X])(c:r^2=(D.gj 1*D.gj 0).derivative) :
  (r.natDegree:ℤ)<=(D.W_F:ℤ)-5242874+3*wY-1:=by
 have w:(wY:ℤ)=1048575:=by decide
 have b:=D.hWF_lo;change 5242875<= D.W_F+1 at b
 by_cases a:r=0
 .rw[a,natDegree_zero,Nat.cast_zero]
  omega
 have h:=u2V S 1 0 r a c
 change 2*(r.natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-wY)<=
  2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
 have e:=le_max_left (0:ℤ) (spatialDegree (planeValue S)-wY);omega
lemma uCZ1 {D:ubN}(S:ubh D)(p0:S.P0≠0)(g:D.gj 1≠0)(p q r:K[X])(j:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(c:q^2=(D.gj 2*D.gj 1).derivative)(f:r^2=(D.gj 1*D.gj 0).derivative)(R T:E)(norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(cap:∀ i,D.k i<=3)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(o:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ))(Tn:T≠0)(ds:umN D q≠0):False:=by
 let t:ℤ:=(D.W_F:ℤ)-5242874;let l:ℤ:=(D.n0+D.n1:ℕ);let a:ℤ:=(D.gj 2).natDegree;let ε:=max 0 (spatialDegree (planeValue S)-wY);let φ:=spatialDegree (rationalOdd (udN D));let d:=spatialDegree (umN D q);let k:=udG p q r;let U:=ud5 S q r;let E₀:=planeMap q*U
 have m:rationalOdd (udN D)≠0 :=
  fun z=>ds (by unfold umN;rw[z,mul_zero,umm])
 have ag:=utm g q j c width m;have kN:k≠0:=ukF S p q r p2 c f;have uN:U≠0:=ukT S p0 q r c f;have EN:E₀≠0:=mul_ne_zero (nz _ j) uN
 have y:1048576+4*(D.n3:ℤ)+φ<= spatialDegree E₀+d+4*l :=
  uCZ4 S p0 g p q r j p2 c f R T norm ds cap width
 have ad:d<= t+φ:=uCZ2 g q c ds;have A:=D.uh3 2;change (D.gj 2).natDegree<= D.W_F+1-5242875 at A;have wf:=D.hWF_lo;change 5242875<= D.W_F+1 at wf;have ac:a<= t:=by unfold a t;omega
 have t0:0<= t:=by unfold t;omega
 have ae:=uAGe g;have v:rationalDerivative (udN D)=(rationalOdd (udN D))^2:=rfl;have s:=ujh _ (v.symm ▸ pow_ne_zero 2 m);rw[v,udA m] at s;change 2*φ<= spatialDegree (udN D)-1 at s;change spatialDegree (udN D)<=2*t-2 at ae;have aa:φ<= t:=by omega
 have af:spatialDegree k+ε+5<=2*t:=by
  have h:=u4z S kN p2 c f;change spatialDegree k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at h;unfold t;omega
 have ah:(r.natDegree:ℤ)<= t+3*wY-1:=by
  have wg:(wY:ℤ)=1048575:=by decide
  by_cases x:r=0
  .rw[x,natDegree_zero,Nat.cast_zero]
   omega
  have h:=u2V S 1 0 r x f;change 2*(r.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h;have e:0<=ε:=le_max_left _ _;unfold t;omega
 have Emax:spatialDegree E₀<=φ+t-4\/spatialDegree E₀<=2*φ+2*ε-2 :=
  uAGp S q r j uN ag ah
 have n:E₀=k+planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4 :=
  utn S p q r p2 c f R T norm
 obtain ⟨Rn,growth⟩:=uAii S p0 g p q r j p2 c f R T Tn norm cap o;have rd:=uCZ3 S p q r p2 c f R T norm ds Rn
 have ab:spatialDegree E₀<=spatialDegree k \/ spatialDegree E₀<=2*a+4*spatialDegree R:=by
  let lam:=planeMap (C (Ndom.coeff 1));have w:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1);have an:planeMap (D.gj 2)≠0:=nz _ D.ucc;have b:=ukm (n ▸ EN);rw[<-n,uc8 (mul_ne_zero w (pow_ne_zero _ an)) (pow_ne_zero _ Rn)] at b
  rw[uc8 w (pow_ne_zero _ an),udA an,udA Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add] at b
  exact le_max_iff.mp b
 exact uBli t l a φ d (spatialDegree k) ε (spatialDegree R)
  (spatialDegree E₀) (D.n3:ℤ) o y ac aa ad af (le_max_left _ _) Emax ab rd growth
  (by unfold l;positivity) (by positivity) (by unfold t l;clear*-width;unfold wY at width;omega)
end
section
open Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma uCER (x:F) {q p M j v:E}(n:q≠0)(k:M≠0)(m:j≠0)(i:q*v+p=M*j)(e a:ℤ)(b:ord x M=e)(l:(e=0/\a=0)\/e=1/\(a=0\/a=1))(r:0<= ord x q)(o:ord x j<0)(p1:p=0\/e-a<= ord x p)(rows:v≠0 -> ord x v<=0 ->
   (e-a<=2*ord x q+ord x v)/\(p=0\/3*(e-a)<=2*ord x p+ord x v)) :
  -ord x j<= ord x q+a /\
   (-ord x j> a -> p=0 \/ -ord x j+e-2*a<= ord x p):=by
 by_cases h : -ord x j<= a
 .exact ⟨by omega,fun z=>(not_lt_of_ge h z).elim⟩
 have d:p=0\/ord x M+ord x j< ord x p:=p1.imp_right (by rw[b];omega)
 obtain ⟨vn,vo⟩:=uC8H x n k m i d;rw[b] at vo
 have f:ord x v<=0:=by
  rcases l with z|⟨z,c⟩
  .omega
  .rcases c with z|z<;>omega
 obtain ⟨qv,pv⟩:=rows vn f;have g : -ord x j<= ord x q+a:=by omega
 exact ⟨g,fun _=>pv.imp_right (by omega)⟩
end
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
