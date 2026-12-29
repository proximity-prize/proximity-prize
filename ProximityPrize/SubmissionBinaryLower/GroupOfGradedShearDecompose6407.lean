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
theorem uDLZ {P:PP R} (r:F) (e T:ℕ) (le:e<= T)
  (support:∀ k j,k+j> T -> (P.coeff k).coeff j=0) :
  shift r (baseChange (F:=F) (piece e P))=piece e (shift r (baseChange (F:=F) P)):=by
 conv_rhs => rw[<-piece_sum P T support]
 rw[map_sum,map_sum,uAjp]
 rw[Finset.sum_eq_single e]
 .exact (uAV9 (uAUP
   (uAUN (u2e e P)) r)).symm
 .intro d _ ne
  rw[uAV8 (uAUP (uAUN (u2e d P)) r),
   if_neg (Ne.symm ne)]
 .exact fun hn => False.elim (hn (Finset.mem_range.mpr (by omega)))
theorem uDLB {P:PP R} (r:F) (J e T:ℕ) (le:e<= T)
  (support:∀ k j,k+j> T -> (P.coeff k).coeff j=0)
  (cap:∀ k,((shift r (baseChange (F:=F) P)).coeff k).natDegree<= J) :
  ∀ k,((shift r (baseChange (F:=F) (piece e P))).coeff k).natDegree<= J:=by
 rw[uDLZ r e T le support]
 intro k
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rw[uto,coeff_eq_zero_of_natDegree_lt ((cap k).trans_lt hj)]
 simp
end General
section Native
variable {K:Type*} [Field K] [CharP K 2]
local notation "CP" => ContactPoly (Polynomial K)
local notation "R" => Polynomial (Polynomial K)
theorem uCn6 (q:ℕ) (P:CP) (d:ℕ):mixed q (piece d P)<= mixed q P:=by
 apply (ujW _ _ _).mpr
 intro k j i ne
 rw[uto]
 rw[uto] at ne
 split_ifs at ne ⊢ with h
 .exact (ujW _ _ _).mp le_rfl k j i ne
 .simp at ne
theorem uCMs {a:R} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  {P:CP} (d J w W s q T:ℕ) (hw:1<= w) (H:Homogeneous d P)
  (ne:P≠0) (inv:contactDeriv P=0) (wt:wdeg w P<= W) (sl:P.natDegree<= s) (md:mixed q P<= T)
  (cap:∀ k,((shift (algebraMap R (FractionRing R) a.derivative /
   algebraMap R (FractionRing R) a) (baseChange (F:=FractionRing R) P)).coeff k).natDegree<= J) :
  ∃ Q:CP,Homogeneous (d-(d-J)) Q/\contactDeriv Q=0 /\
   Q.natDegree<= s-(d-J)/\wdeg w Q<= W-(d-J)*(w-1+a.natDegree) /\
   (d-J)*(w-1+a.natDegree)<= W/\d-J<= s /\
   mixed q Q<= T-(d-J)*(q+seedDegree a)/\(d-J)*(q+seedDegree a)<= T /\
   P=nativeLinear a a.derivative^(d-J)*Q:=by
 obtain ⟨Q,hQ,e⟩:=uC99 an ab d J H cap
 have Ln:nativeLinear a a.derivative≠0:=by
  intro z
  have h:=uAGA (b:=a.derivative) an
  rw[z,natDegree_zero] at h
  contradiction
 have qn:Q≠0:=fun z => ne (by rw[e,z,mul_zero])
 have Ln':=pow_ne_zero (d-J) Ln
 have wi:wdeg w (nativeLinear a a.derivative^(d-J))=(d-J)*(w-1+a.natDegree):=by
  have eq (n:ℕ):wdeg w (nativeLinear a a.derivative^n)=n*(w-1+a.natDegree):=by
   induction n with
   | zero =>
    simp only[pow_zero,zero_mul]
    apply Nat.eq_zero_of_le_zero
    apply (ug4 _ _ _).mpr
    intro k j i h
    have kz:k=0:=by by_contra nk; simp[coeff_one,nk] at h
    subst k
    have jz:j=0:=by by_contra nj; simp[coeff_one,nj] at h
    subst j
    have iz:i=0:=by by_contra ni; simp[coeff_one,ni] at h
    simp[iz]
   | succ n ih =>
    rw[pow_succ,wdeg_mul w (pow_ne_zero _ Ln) Ln,ih,uA3L w hw an,Nat.succ_mul]
  exact eq _
 have seedPow (n:ℕ):mixed q (nativeLinear a a.derivative^n)=n*(q+seedDegree a):=by
  induction n with
  | zero =>
   simp only[pow_zero,zero_mul]
   apply Nat.eq_zero_of_le_zero
   apply (ujW _ _ _).mpr
   intro k j i hz
   have kz:k=0:=by by_contra nk; simp[coeff_one,nk] at hz
   subst k
   have jz:j=0:=by by_contra nj; simp[coeff_one,nj] at hz
   subst j
   have iz:i=0:=by by_contra ni; simp[coeff_one,ni] at hz
   subst i
   simp
  | succ n ih => rw[pow_succ,mixed_mul q (pow_ne_zero _ Ln) Ln,ih,uA3K q an,Nat.succ_mul]
 rw[e,mixed_mul q Ln' qn,seedPow] at md
 rw[e,wdeg_mul w Ln' qn,wi] at wt
 rw[e,natDegree_mul Ln' qn,natDegree_pow,uAGA an,mul_one] at sl
 have LI:contactDeriv (nativeLinear a a.derivative^(d-J))=0:=by
  exact uAAN _ _ (uA3I a)
 have qi:contactDeriv Q=0:=by
  rw[e,urS,LI,zero_mul,zero_add] at inv
  exact (mul_eq_zero.mp inv).resolve_left Ln'
 exact ⟨Q,hQ,qi,by omega,by omega,by omega,by omega,by omega,by omega,e⟩
end Native
end
section
set_option maxHeartbeats 2000000
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
theorem uD1f (w W:ℕ) (hw:1< w) {P:CP K} (wt:wdeg w P<= W) :
  ∀ k j,k+j> W -> (P.coeff k).coeff j=0:=by
 intro k j gt
 apply Polynomial.ext
 intro i
 rw[coeff_zero]
 by_contra nz
 have deg:=(ug4 _ _ _).mp wt k j i nz
 have h1:=Nat.mul_le_mul_left k (show 1<= w-1 by omega)
 have h2:=Nat.mul_le_mul_left j (show 1<= w by omega)
 omega
theorem uCMr {a:R K} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ) (hw:1< w) {P:CP K} (inv:contactDeriv P=0)
  (wt:wdeg w P<= W) (sl:P.natDegree<= s) (md:mixed q P<= T)
  (cap:(changedOrdinate (shearRatio a) P).natDegree<= J) :
  ∃ Q:ℕ-> CP K,
   (∀ d≤ W,Homogeneous (d-cut J d) (Q d)/\contactDeriv (Q d)=0 /\
    (Q d).natDegree<= s-cut J d/\wdeg w (Q d)<= W-tax w a.natDegree J d /\
    mixed q (Q d)<= T-cut J d*(q+seedDegree a) /\
    (Q d≠0 -> tax w a.natDegree J d<= W/\cut J d<= s/\cut J d*(q+seedDegree a)<= T) /\
    piece d P=nativeLinear a a.derivative^(cut J d)*Q d) /\
   (∑ d∈Finset.range (W+1),nativeLinear a a.derivative^(cut J d)*Q d)=P:=by
 have support:=uD1f w W hw wt
 have each (d:ℕ):∃ Q:CP K,d<= W ->
   Homogeneous (d-cut J d) Q/\contactDeriv Q=0 /\
    Q.natDegree<= s-cut J d/\wdeg w Q<= W-tax w a.natDegree J d /\
    mixed q Q<= T-cut J d*(q+seedDegree a) /\
    (Q≠0 -> tax w a.natDegree J d<= W/\cut J d<= s/\cut J d*(q+seedDegree a)<= T) /\
    piece d P=nativeLinear a a.derivative^(cut J d)*Q:=by
  by_cases dh:d<= W
  .by_cases hz:piece d P=0
   .refine ⟨0,fun _ => ⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
    .intro k j _
     simp
    .simp[contactDeriv]
    .simp
    .simp[wdeg]
    .apply (ujW _ _ _).mpr
     intro k j i n
     simp at n
    .simp
    .simp[hz]
   have pi:contactDeriv (piece d P)=0:=by
    rw[uCn5,inv]
    ext k j
    simp[uto]
   have jet:=(u97 _ _ _).mp cap
   obtain ⟨Q,hQ,qi,qs,qw,sw,ss,qt,st,e⟩ :=
    uCMs an ab d J w W s q T hw.le
     (u2e d P) hz pi ((uCn8 w P d).trans wt)
     ((uCn7 P d).trans sl) ((uCn6 q P d).trans md)
     (uDLB (shearRatio a) J d W dh support jet)
   exact ⟨Q,fun _ => ⟨hQ,qi,qs,qw,qt,fun _ => ⟨sw,ss,st⟩,e⟩⟩
  .exact ⟨0,fun h => (dh h).elim⟩
 choose Q props using each
 refine ⟨Q,props,?_⟩
 rw[<-piece_sum P W support]
 apply Finset.sum_congr rfl
 intro d hd
 exact (props d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))).2.2.2.2.2.2.symm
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
noncomputable def count (k:I->ℕ) (j:ℕ):ℕ :=
 (Finset.univ.filter fun i => k i=j).card
def DeterminantGate {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Prop :=
 3*f.WF-8*wY+1<2*(∑ i:I,ubN.detOrd (f.k i))
def FourthGate {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Prop :=
 7*f.WF+2097152+8<8*(count f.k 2+2*count f.k 3)+23*wY
theorem sum_by_k {I₀:Type*} [DecidableEq I₀] (s:Finset I₀) (k:I₀->ℕ)
  (cap:∀ i,k i<=3) (p:ℕ->ℕ) :
  (∑ i∈s,p (k i))=
   (s.filter fun i => k i=0).card*p 0+(s.filter fun i => k i=1).card*p 1+
   (s.filter fun i => k i=2).card*p 2+(s.filter fun i => k i=3).card*p 3:=by
 have split (i:I₀):p (k i)=(if k i=0 then p 0 else 0)+(if k i=1 then p 1 else 0)+
   (if k i=2 then p 2 else 0)+(if k i=3 then p 3 else 0):=by
  have v:=cap i
  have vv:k i=0\/k i=1\/k i=2\/k i=3:=by omega
  rcases vv with h|h|h|h<;>simp[h]
 simp only[split,Finset.sum_add_distrib]
 simp[Finset.sum_ite,nsmul_eq_mul]
private theorem u4N {J₀:Type*} (s:Finset J₀) (p q:J₀-> Prop)
  [DecidablePred p] [DecidablePred q] (h:∀ i,p i↔q i) :
  (s.filter p).card=(s.filter q).card:=by
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter,h i]
theorem ueQ {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (kcap:∀ i,f.k i<=3) :
  d.D.n0=count f.k 0/\d.D.n1=count f.k 1/\d.D.n2=count f.k 2/\d.D.n3=count f.k 3:=by
 have fx (i:I):d.D.k i=f.k i:=congrFun d.orders i
 unfold ubN.n0 ubN.n1 ubN.n2 ubN.n3 count
 refine ⟨u4N _ _ _ (fun i => by rw[fx i]),
  u4N _ _ _ (fun i => by rw[fx i]),u4N _ _ _ (fun i => by rw[fx i]),
  u4N _ _ _ (fun i => by rw[fx i]; have h:=kcap i; omega)⟩
theorem u7M {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (kcap:∀ i,f.k i<=3) :
  d.D.a3=d.D.n3:=by
 have cap (i:I):d.D.k i<=3:=by rw[d.orders]; exact kcap i
 unfold ubN.a3 ubN.n3
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h => ⟨d.forcedFits i (by have e:=cap i; omega),h⟩⟩
theorem uAed {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (kcap:∀ i,f.k i<=3)
  (m:ℕ->ℕ) :
  (∑ i∈Az,m (f.k i))=d.D.a0*m 0+d.D.a1*m 1+d.D.a2*m 2+d.D.n3*m 3:=by
 have cap (i:I):d.D.k i<=3:=by rw[d.orders]; exact kcap i
 have z3:=u7M d kcap
 have eq3:(d.D.Az.filter (fun i => d.D.k i=3)).card=d.D.a3:=by
  unfold ubN.a3
  exact u4N _ _ _ (fun i => by have h:=cap i; omega)
 have e:(∑ i∈Az,m (f.k i))=∑ i∈d.D.Az,m (d.D.k i) :=
  congrArg₂ (fun (S:Finset I) (k:I->ℕ) => ∑ i∈S,m (k i)) d.fitSet.symm d.orders.symm
 have eq0:(d.D.Az.filter (fun i => d.D.k i=0)).card=d.D.a0:=by
  unfold ubN.a0
  exact u4N _ _ _ (fun _ => Iff.rfl)
 have eq1:(d.D.Az.filter (fun i => d.D.k i=1)).card=d.D.a1:=by
  unfold ubN.a1
  exact u4N _ _ _ (fun _ => Iff.rfl)
 have eq2:(d.D.Az.filter (fun i => d.D.k i=2)).card=d.D.a2:=by
  unfold ubN.a2
  exact u4N _ _ _ (fun _ => Iff.rfl)
 rw[e,sum_by_k d.D.Az d.D.k cap m,eq0,eq1,eq2,eq3,z3]
theorem uAtR (k:I->ℕ) (cap:∀ i,k i<=3) :
  (∑ i:I,ubN.detOrd (k i))=count k 2*2+count k 3*5:=by
 have h:=sum_by_k (Finset.univ:Finset I) k cap ubN.detOrd
 have e0:ubN.detOrd 0=0:=by decide
 have e1:ubN.detOrd 1=0:=by decide
 have e2:ubN.detOrd 2=2:=by decide
 have e3:ubN.detOrd 3=5:=by decide
 simpa only [count,e0,e1,e2,e3,Nat.mul_zero,Nat.zero_add] using h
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
 plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<529290
 plane6408:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<529290
 middle38:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<=334026000+1053*count f.k 3
 short39:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318338000+1197*count f.k 3
 short41b:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317310000+1210*count f.k 3
 wr72:1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=317416000+1200*count f.k 3
 highPeak72:1000*(f.WF-5242874)+1240*(2*count f.k 0+count f.k 1)<=318346000+1170*count f.k 3
 short63:1000*(f.WF-5242874)+1266*(2*count f.k 0+count f.k 1)<=317701000+1186*count f.k 3
 tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=321973000+1145*count f.k 3
 height:(f.WF-5242874)+(count f.k 0+count f.k 1)<524288
 shortK9:10000*(f.WF-5242874)+12712*(2*count f.k 0+count f.k 1)<=3172541000+12117*count f.k 3
def DerivativeGate {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Prop :=
 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<334026001+1053*count f.k 3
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
noncomputable def seedJet (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (k j a:ℕ) :
  K[X]:=((lineShift (F.coeff k) x y).coeff j).coeff a
theorem uDKk (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (q H k j a:ℕ)
  (hf:mixed q F<= H) (hy:y.natDegree<= q) :
  (seedJet F x y k j a).natDegree<= H:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n nn
 by_contra nz
 have slice:ufW.WtLE 0 q 1 H (F.coeff k):=by
  intro a b l hc
  let p:=((F.coeff k).coeff b).coeff a
  have ne:p.coeff l≠0:=hc
  have low:=le_natDegree_of_ne_zero ne
  have hi:=(ujW q H F).mp hf k b a (fun e:p=0 => ne (by rw[e,coeff_zero]))
  change p.natDegree+q*(b+k)<= H at hi
  simp only[zero_mul,zero_add,one_mul]
  rw[Nat.mul_add] at hi
  omega
 have cap:=ut7.uw4 (F.coeff k) x y q H slice hy a j n nz
 simp only[zero_mul,zero_add,one_mul] at cap
 omega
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
theorem BetaNodeOrders.zero_contact_truncate {a H ρ τ yₙ θ γ m:ℤ}
  (B:BetaNodeOrders 0 a H ρ τ yₙ θ γ m):BetaNodeOrders 0 a H ρ τ yₙ θ γ (max 0 m):=by
 by_cases hm:0<= m
 .simpa only [max_eq_right hm] using B
 rw[max_eq_left (by omega:m<=0)]
 have a0:=B.leading_nonnegative
 have h:=B.middle_lower
 have g:=B.determinant_low
 have th:=B.wronskian_nonnegative
 have third:0<=a+3+yₙ+4*ρ-8*τ:=by
  by_contra! neg
  have n:=(B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num[ufX] at n
  omega
 refine ⟨a0,h,B.middle_high,B.numerator_order,B.source_order,th,B.wronskian_order,B.determinant_order,
  B.determinant_regular_high,g,?_,?_,?_,?_,?_,?_,?_,B.off_numerator_pole⟩
 .norm_num[ufX]<;>omega
 .norm_num[ufX]<;>omega
 .norm_num[uhx]<;>omega
 .omega
 .omega
 .omega
 .intro u hu
  unfold u91 at hu
  simp[ufX,uz6] at hu ⊢
  omega
theorem BetaNodeOrders.zero_contact_root_shape_truncate {a H ρ τ yₙ θ γ m:ℤ}
  (B:BetaNodeOrders 0 a H ρ τ yₙ θ γ m) (positive:0<τ)
  (shape:BetaNodeRootOrder a H ρ τ m 0):BetaNodeRootOrder a H ρ τ (max 0 m) 0:=by
 by_cases hm:0<= m
 .simpa only [max_eq_right hm] using shape
 rw[max_eq_left (by omega:m<=0)]
 have a0:=B.leading_nonnegative
 have H0:=B.middle_lower
 have y:=B.source_order
 rw[if_pos positive] at y
 have c:0<= a+4+4*ρ-8*τ:=by
  by_contra! neg
  have t:=(B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num[ufX] at t
  omega
 rcases lt_trichotomy (-ρ) (1-2*τ) with lt | eq | gt
 .refine ⟨a,Or.inl ⟨by omega,by omega⟩,Or.inl ⟨a0,by omega⟩⟩
 .refine ⟨a+4+4*ρ-8*τ,Or.inr (Or.inr ⟨by omega,le_rfl,by omega⟩),Or.inl ⟨c,by omega⟩⟩
 .refine ⟨a+4+4*ρ-8*τ,Or.inr (Or.inl ⟨by omega,rfl⟩),Or.inl ⟨c,by omega⟩⟩
theorem BetaNodeOrders.third_term_alternative {k:ℕ} {a H ρ τ yₙ θ γ m:ℤ}
  (B:BetaNodeOrders k a H ρ τ yₙ θ γ m) :
  a-4*m<= a+3+yₙ+4*ρ-8*τ\/1+H-2*m<= a+3+yₙ+4*ρ-8*τ \/
   ufX k<= a+3+yₙ+4*ρ-8*τ:=by
 by_contra! bad
 have h:=(B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,bad.1,bad.2.1⟩))).1
 omega
private theorem uBlb (k:ℕ) (a H ρ τ yₙ θ γ m p:ℤ)
  (an:0<= a) (Hn : -1<= H) (Hhigh:2<= k -> 0<= H) (τn:0<=τ)
  (yn:yₙ=(if 0<τ then 1 else 0)) (det:γ=a+2*ρ)
  (p_lower:m+ufX k<=2*p)
  (w_lower:5*m+uhx k<=2*θ)
  (tri:min (θ-m) p<=1+γ)
  (unique:a+3+yₙ+4*ρ-8*τ< a-4*m -> a+3+yₙ+4*ρ-8*τ<1+H-2*m ->
   ufX k<= a+3+yₙ+4*ρ-8*τ) :
  (1<= k -> 0<=γ) /\ -1<=γ/\(0<= m -> m<=2*γ+2-ufX k):=by
 have e:ufX k<= uhx k:=by
  simp only[ufX,uhx]
  split_ifs<;>omega
 have nonneg_m (hm:0<= m):m<=2*γ+2-ufX k:=by omega
 have neg_m (hm:m<0):ufX k<= a+3+yₙ+4*ρ-8*τ:=by
  have cA:ufX k<= a-4*m:=by
   unfold ufX
   split_ifs<;>omega
  have cB:ufX k<=1+H-2*m:=by
   unfold ufX
   split_ifs with hi pos
   .have:=Hhigh hi
    omega
   .omega
   .omega
  by_contra! low
  have:=unique (by omega) (by omega)
  omega
 refine ⟨?_,?_,nonneg_m⟩
 .intro hk
  by_cases hm:0<= m
  .have h:=nonneg_m hm
   unfold ufX at h
   split_ifs at h<;>omega
  .have h:=neg_m (by omega)
   unfold ufX at h
   split_ifs at h<;>split_ifs at yn<;>omega
 .by_cases hm:0<= m
  .have h:=nonneg_m hm
   unfold ufX at h
   split_ifs at h<;>omega
  .have h:=neg_m (by omega)
   unfold ufX at h
   split_ifs at h<;>split_ifs at yn<;>omega
theorem uCZm {D:ubN} {S:ubh D}
  {p q r:K[X]} (B:NativeFlatBetaData S p q r) (i:I) (small:D.k i<=4)
  (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) :
  let x:=BinaryIRSProfile.domain i
  ∃ liftY:K[X],liftY.derivative=0/\(X-C x)^8∣liftY-C (D.y i) /\
   planeValue S+planeMap liftY≠0 /\
   BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity x) (ord x (planeMap (D.gj 1)/planeMap Ndom))
    (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x) (q.rootMultiplicity x)
    (ord x B.rootK) (-ord x (planeValue S+planeMap liftY)) /\
   (0< B.d.rootMultiplicity x ->
    BetaNodeRootOrder ((D.gj 2).rootMultiplicity x) (ord x (planeMap (D.gj 1)/planeMap Ndom))
     (ord x B.R) (B.d.rootMultiplicity x) (-ord x (planeValue S+planeMap liftY)) (ufX (D.k i))):=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let M:=Ndom
 let k:=D.k i
 let δ:=S.p.comp (X^2)
 have nz (P:K[X]) (hn:P≠0):planeMap P≠0 :=
  fun y => hn ((IsFractionRing.injective K[X] E) (by simpa using y))
 have an:=D.ucc
 have md:=ue4.1
 have lc:=ue4.2.1
 have mder:M.derivative≠0:=by rw[md]; exact C_ne_zero.mpr lc
 have mn:M≠0:=fun y => mder (by rw[y,derivative_zero])
 have mOrder:M.rootMultiplicity x=1:=by
  have h:=(rootMultiplicity_pos mn).mpr (ujw i)
  have u:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero M x mder
  rw[md,rootMultiplicity_C] at u
  change 0< M.rootMultiplicity x at h
  omega
 have ordM:ord x (planeMap M)=1:=by rw[ord_algebraMap,mOrder,Nat.cast_one]
 let v:=planeValue S
 obtain ⟨liftY,flat,jets,Ve,he,pne,rne⟩:=uATL x (D.y i)
  (planeMap a) (planeMap b) (planeMap c) (planeMap p) (planeMap q) (planeMap r) v (nz _ an) (nz _ qn)
 let V:=v+planeMap liftY
 change V≠0 at Ve
 let U:=S.R+δ*liftY
 let h:=D.f1.eval liftY
 let P:=p+q*liftY
 let rr:=r+q*liftY^2
 have hf:h=a*liftY^4+b*liftY^2+c:=by
  unfold h
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c]
  ring
 have hn:h≠0:=fun y => he (by simpa only [hf,map_add,map_mul,map_pow,map_zero] using congrArg planeMap y)
 have pn:P≠0:=fun y => pne (by simpa only [P,map_add,map_mul,map_zero] using congrArg planeMap y)
 have rn:rr≠0:=fun y => rne (by simpa only [rr,map_add,map_mul,map_pow,map_zero] using congrArg planeMap y)
 have dn:δ≠0:=fun y => S.hp ((uhb _).mp y)
 have Vq:V=planeMap U/planeMap δ:=by
  have:=nz _ dn
  unfold V U v planeValue
  simp only[map_add,map_mul]
  change planeMap S.R/planeMap δ+planeMap liftY=_
  field_simp
 have un:U≠0:=fun y => Ve (by change V=0; rw[Vq,y,map_zero,zero_div])
 obtain ⟨cp,cr⟩:=uAiw S i small p q r liftY flat jets un p2 q2 r2 pn rn
 let m := -ord x V
 let aa:=(a.rootMultiplicity x:ℤ)
 let H:=ord x (planeMap b/planeMap M)
 let ρ:=ord x B.R
 let τ:=(B.d.rootMultiplicity x:ℤ)
 let yₙ:=(B.source.rootMultiplicity x:ℤ)
 let θ:=(q.rootMultiplicity x:ℤ)
 let γ:=ord x B.rootK
 have Hform:H=(b.rootMultiplicity x:ℤ)-1:=by
  unfold H
  rw[uo4 x bn mn,mOrder,Nat.cast_one]
 have hC:=(le_rootMultiplicity_iff hn).mpr (uAGh i small liftY jets)
 have hB:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
 change 2*k-1<= h.rootMultiplicity x at hC
 change 2*k-3<= b.rootMultiplicity x at hB
 have Hhigh:2<= k -> 0<= H:=by rw[Hform]; clear * - hB; omega
 have c0:ufX k<=(h.rootMultiplicity x:ℤ):=by
  unfold ufX
  clear * - hC; split_ifs<;>omega
 have rform:planeMap rr=planeMap q*V^2:=by
  simp only[rr,V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[B.centre]
  dsimp only[v]
  ring
 have ordR:=congrArg (ord x) rform
 rw[ord_algebraMap,ord_mul _ (nz _ qn) (pow_ne_zero 2 Ve),ord_pow _ Ve,ord_algebraMap] at ordR
 have ordR':(rr.rootMultiplicity x:ℤ)=θ-2*m:=by
  rw[ordR]
  dsimp only[θ,m]
  ring
 have pContact:m+ufX k<=2*(P.rootMultiplicity x:ℤ):=by
  change min (aa+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-4))<=
   2*(P.rootMultiplicity x:ℤ)+ord x V at cp
  dsimp only[m]
  unfold ufX
  clear * - cp hC; split_ifs<;>omega
 have rContact:5*m+uhx k<=2*θ:=by
  change min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-2))<=
   2*(rr.rootMultiplicity x:ℤ)+ord x V at cr
  rw[ordR'] at cr
  dsimp only[m] at cr ⊢
  unfold uhx
  clear * - cr hC hB; split_ifs<;>omega
 have shiftDet:(planeMap P)^2+planeMap q*planeMap rr=(planeMap M)^2*B.rootK^2:=by
  simp only[P,rr,map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
  linear_combination B.determinant+CharTwo.two_eq_zero (R:=E)*(planeMap q)^2*(planeMap liftY)^2
 have knLine:planeMap q*V+planeMap P=planeMap M*B.rootK:=by
  rw[rform] at shiftDet
  have eq:(planeMap q*V+planeMap P)^2=(planeMap M*B.rootK)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   linear_combination shiftDet
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun z => z.trans (CharTwo.neg_eq _))
 have tri:=(u44 x (mul_ne_zero (nz _ qn) Ve) (nz _ pn)
  (mul_ne_zero (nz _ mn) B.rootK_ne) knLine).1
 rw[ord_mul _ (nz _ qn) Ve,ord_mul _ (nz _ mn) B.rootK_ne,ordM,ord_algebraMap,ord_algebraMap] at tri
 have tri':min (θ-m) (P.rootMultiplicity x:ℤ)<=1+γ:=by
  dsimp only[θ,m,γ]
  clear * - tri; omega
 obtain ⟨gc,gc4,rootForm⟩:=B.rootK_form
 have gcne:gc≠0:=fun z => lc (by rw[<- gc4,z,zero_pow (by decide)])
 have gammaEq:γ=aa+2*ρ:=by
  unfold γ
  rw[rootForm,ord_mul _ (nz _ an) (pow_ne_zero 2 (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne)),
   ord_pow _ (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne),
   ord_mul _ (nz _ (C_ne_zero.mpr gcne)) B.R_ne,ord_algebraMap,ord_algebraMap,rootMultiplicity_C]
  simp only[aa,a,ρ,Nat.cast_zero,Nat.cast_ofNat,zero_add]
 have srcEq:yₙ=(if 0<τ then 1 else 0):=by
  have cl:=uADt M B.d B.e B.source (Ndom.coeff 1) lc B.coprime
   B.source_form B.source_derivative x
  by_cases hd:B.d.eval x=0
  .have pos:=(rootMultiplicity_pos B.d_ne).mpr hd
   have v:=((cl.1 hd).2.2 (ujw i))
   have tpos:0<τ:=by
    change (0:ℤ)<(B.d.rootMultiplicity x:ℤ)
    exact_mod_cast pos
   have y₁:yₙ=1:=by change ((B.source.rootMultiplicity x):ℤ)=1; rw[v,Nat.cast_one]
   rw[y₁,if_pos tpos]
  .have ev:B.source.eval x≠0:=by
    rw[B.source_form,eval_add,eval_mul,eval_pow,eval_pow,ujw i,zero_mul,zero_add]
    exact pow_ne_zero 8 hd
   have t0:τ=0:=by change ((B.d.rootMultiplicity x):ℤ)=0; rw[rootMultiplicity_eq_zero hd,Nat.cast_zero]
   have y₀:yₙ=0:=by change ((B.source.rootMultiplicity x):ℤ)=0; rw[rootMultiplicity_eq_zero ev,Nat.cast_zero]
   rw[y₀,if_neg (by clear * - t0; omega)]
 have srcNe:B.source≠0:=by
  intro z
  have d:=B.source_derivative
  rw[z,derivative_zero] at d
  exact mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero 8 B.e_ne) d.symm
 let f₁:=rationalOdd (udN D)/(planeMap B.e)^4
 have f₁n:f₁≠0:=div_ne_zero B.odd_ne (pow_ne_zero 4 (nz _ B.e_ne))
 have f₁ord:=congrArg (ord x) B.wronskian_form
 change ord x (planeMap q)=ord x (f₁*(planeMap B.d)^4) at f₁ord
 rw[ord_mul _ f₁n (pow_ne_zero 4 (nz _ B.d_ne)),ord_pow _ (nz _ B.d_ne),ord_algebraMap,ord_algebraMap] at f₁ord
 have fb:udN D=planeMap a*(planeMap b/planeMap M):=by
  unfold udN a b M
  rw[map_mul,mul_div_assoc]
 have ff:=congrArg (ord x) B.coefficient_form
 change ord x (planeMap (C (Ndom.coeff 1))*udN D)=ord x (f₁^2*planeMap B.source) at ff
 rw[fb,ord_mul _ (nz _ (C_ne_zero.mpr lc)) (mul_ne_zero (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn))),
  ord_mul _ (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn)),ord_mul _ (pow_ne_zero 2 f₁n) (nz _ srcNe),
  ord_pow _ f₁n,ord_algebraMap,rootMultiplicity_C,ord_algebraMap,ord_algebraMap] at ff
 have orderSum:2*θ=aa+H-yₙ+8*τ:=by
  norm_num only [Nat.cast_ofNat] at f₁ord ff
  change θ=ord x f₁+4*τ at f₁ord
  change 0+(aa+H)=2*ord x f₁+yₙ at ff
  clear * - ff f₁ord; omega
 let A₁:=planeMap a*V^4
 let A₂:=planeMap b*V^2
 let A₃:=planeMap a*(planeMap M)^3*planeMap B.source*B.R^4/(planeMap B.d)^8
 have A₁n:A₁≠0:=mul_ne_zero (nz _ an) (pow_ne_zero 4 Ve)
 have A₂n:A₂≠0:=mul_ne_zero (nz _ bn) (pow_ne_zero 2 Ve)
 have A₃n:A₃≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an)
  (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe)) (pow_ne_zero 4 B.R_ne)) (pow_ne_zero 8 (nz _ B.d_ne))
 have sum:planeMap h=A₁+A₂+A₃:=by
  simp only[hf,map_add,map_mul,map_pow]
  rw[B.quartic_value]
  unfold A₁ A₂ A₃
  rw[show V^4=v^4+(planeMap liftY)^4 from add_pow_char_pow v (planeMap liftY) 2 2,
   show V^2=v^2+(planeMap liftY)^2 from add_pow_char v (planeMap liftY) 2]
  dsimp only[a,b,M,v]
  ring
 have aone:ord x A₁=aa-4*m:=by
  unfold A₁
  rw[ord_mul _ (nz _ an) (pow_ne_zero 4 Ve),ord_pow _ Ve,ord_algebraMap]
  dsimp only[aa,m]
  ring
 have atwo:ord x A₂=1+H-2*m:=by
  unfold A₂
  rw[ord_mul _ (nz _ bn) (pow_ne_zero 2 Ve),ord_pow _ Ve,ord_algebraMap,Hform]
  dsimp only[m]
  ring
 have athree:ord x A₃=aa+3+yₙ+4*ρ-8*τ:=by
  unfold A₃
  rw[ord_div _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn)))
   (nz _ srcNe)) (pow_ne_zero 4 B.R_ne)) (pow_ne_zero 8 (nz _ B.d_ne)),
   ord_mul _ (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe))
    (pow_ne_zero 4 B.R_ne),ord_mul _ (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe),
   ord_mul _ (nz _ an) (pow_ne_zero 3 (nz _ mn)),ord_pow _ (nz _ mn),ord_pow _ B.R_ne,ord_pow _ (nz _ B.d_ne),
   ordM,ord_algebraMap,ord_algebraMap,ord_algebraMap]
  dsimp only[aa,yₙ,ρ,τ]
  ring
 have low (u:ℤ) (low:u91 u (aa-4*m) (1+H-2*m) (aa+3+yₙ+4*ρ-8*τ)) :
   ord x (planeMap h)=u:=by
  rw[<- aone,<- atwo,<- athree] at low
  rcases low with ⟨rfl,e₁,e₂⟩|⟨rfl,e₁,e₂⟩|⟨rfl,e₁,e₂⟩
  .rw[sum,u2Z x A₁n A₂n A₃n e₁ e₂]
  .rw[sum,add_comm A₁ A₂,u2Z x A₂n A₁n A₃n e₁ e₂]
  .rw[sum,show A₁+A₂+A₃=A₃+A₁+A₂ by ring,u2Z x A₃n A₁n A₂n e₁ e₂]
 have deriv (P:K[X]) (Pn:P≠0) (n:ℕ) (divides:(X-C x)^n*δ∣(P*U).derivative)
   (odd:(ord x (planeMap P*V))%2=1):(n:ℤ)<= ord x (planeMap P*V)-1:=by
  have der:=uq2 x (mul_ne_zero (nz _ Pn) Ve) odd
  have f:planeMap P*V=planeMap (P*U)/planeMap δ:=by rw[Vq,map_mul,mul_div_assoc]
  rw[f] at der ⊢
  have cb:=u8Q x (P*U) δ dn (uif _) n divides
  exact cb.elim (fun z => (der.1 z).elim) (fun le => by rw[der.2] at le; exact le)
 obtain ⟨dc,db,da⟩:=u0q S i small liftY flat jets
 have unique (u:ℤ) (least:u91 u (aa-4*m) (1+H-2*m) (aa+3+yₙ+4*ρ-8*τ)) :
   ufX k<= u/\((u-m)%2=1 -> (uz6 k:ℤ)<= u-m-1):=by
  have mu:=low u least
  refine ⟨by rw[ord_algebraMap] at mu; clear * - mu c0; omega,?_⟩
  intro odd
  have prod:=ord_mul x (nz _ hn) Ve
  rw[mu] at prod
  have prod':ord x (planeMap h*V)=u-m:=by
   rw[prod]
   dsimp only[m]
   ring
  have nle:uz6 k<=2*k:=by unfold uz6; split_ifs<;>omega
  have cb:=deriv h hn (uz6 k) ((mul_dvd_mul_right (pow_dvd_pow _ nle) δ).trans dc)
   (by rw[prod']; exact odd)
  rw[prod'] at cb
  exact cb
 have aVOrder:ord x (planeMap a*V)=aa-m:=by
  rw[ord_mul x (nz _ an) Ve,ord_algebraMap]
  dsimp only[aa,m]
  ring
 have bVOrder:ord x (planeMap b*V)=1+H-m:=by
  rw[ord_mul x (nz _ bn) Ve,ord_algebraMap,Hform]
  dsimp only[m]
  ring
 have ap:aa-m<0 -> (aa-m)%2=0:=by
  intro lt
  by_contra! contra
  have odd:(aa-m)%2=1:=by clear * - contra; omega
  have h:=deriv a an (2*k-4) da (by rw[aVOrder]; exact odd)
  rw[aVOrder] at h
  clear * - h lt; omega
 have bp:1+H-m<0 -> (1+H-m)%2=0:=by
  intro lt
  by_contra! contra
  have odd:(1+H-m)%2=1:=by clear * - contra; omega
  have h:=deriv b bn (2*k-2) db (by rw[bVOrder]; exact odd)
  rw[bVOrder] at h
  clear * - h lt; omega
 have bh:2<= k -> (1+H-m)%2=1 -> 2<= H-m:=by
  intro hi odd
  have h:=deriv b bn (2*k-2) db (by rw[bVOrder]; exact odd)
  rw[bVOrder] at h
  clear * - h hi; omega
 have aaNon:0<= aa:=Int.natCast_nonneg _
 have τNon:0<=τ:=Int.natCast_nonneg _
 have θNon:0<=θ:=Int.natCast_nonneg _
 have hlo : -1<= H:=by rw[Hform]; omega
 have bounds:=uBlb k aa H ρ τ yₙ θ γ m (P.rootMultiplicity x)
  aaNon hlo Hhigh τNon srcEq gammaEq pContact rContact tri'
  (fun h₁ h₂ => (unique _ (Or.inr (Or.inr ⟨rfl,h₁,h₂⟩))).1)
 have signed:min ((m+ufX k+1)/2) (θ-m)<=1+γ:=by clear * - tri' pContact; omega
 have source:planeMap B.source=planeMap M*(planeMap B.e)^8+(planeMap B.d)^8:=by
  simpa only [M,map_add,map_mul,map_pow] using congrArg planeMap B.source_form
 have full:planeMap h=planeMap a*V^4+planeMap b*V^2+
   planeMap a*(planeMap M)^3*(planeMap M*(planeMap B.e)^8+(planeMap B.d)^8)*B.R^4/(planeMap B.d)^8:=by
  simpa only [A₁,A₂,A₃,source] using sum
 have co:ufX k<= ord x (planeMap h):=by rw[ord_algebraMap]; exact c0
 have offRoot (order0:τ=0) (pole:ρ<0):20*(-ρ)<=7*aa+uqe k:=by
  have yo:yₙ=0:=by simp[srcEq,order0]
  have wr:5*(-ord x V)+uhx k<= ord x (planeMap a)+ord x (planeMap b)-1:=by
   rw[ord_algebraMap,ord_algebraMap]
   change 5*m+uhx k<= aa+(b.rootMultiplicity x:ℤ)-1
   clear * - Hform yo rContact orderSum order0; omega
  have both:=uAZ1 x (planeMap a) (planeMap b) (planeMap h) V
   (planeMap M) (planeMap B.d) (planeMap B.e) B.R (ufX k) (uhx k)
   (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.d_ne) B.R_ne ordM co full wr
  rw[ord_algebraMap,ord_algebraMap] at both
  change 4*(-ρ)+ufX k-3<= aa \/
   20*(-ρ)<=7*aa-3*((b.rootMultiplicity x:ℤ)-1)+10-2*uhx k at both
  rw[<- Hform] at both
  unfold ufX uhx at both
  unfold uqe
  split_ifs at both ⊢ with high one
  .have:=Hhigh high
   clear * - this aaNon pole both; omega
  .clear * - hlo aaNon pole both; omega
  .clear * - hlo aaNon pole both; omega
 have rootShape (positive:0< B.d.rootMultiplicity x):BetaNodeRootOrder aa H ρ τ m (ufX k):=by
  have root:=(rootMultiplicity_pos B.d_ne).mp positive
  have cl:=uADt M B.d B.e B.source (Ndom.coeff 1) lc B.coprime
   B.source_form B.source_derivative x
  have eUnit:ord x (planeMap B.e)=0:=by
   rw[ord_algebraMap,rootMultiplicity_eq_zero (cl.1 root).1,Nat.cast_zero]
  have dPos:0< ord x (planeMap B.d):=by rw[ord_algebraMap]; exact_mod_cast positive
  have e:=uBVE x (planeMap a) (planeMap b) (planeMap h) V (planeMap M)
   (planeMap B.d) (planeMap B.e) B.R (ufX k) (nz _ an) (nz _ bn) Ve (nz _ mn)
   (nz _ B.d_ne) (nz _ B.e_ne) B.R_ne ordM eUnit dPos co full
  rw[ord_algebraMap,ord_algebraMap,ord_algebraMap,<-Hform] at e
  exact e
 exact ⟨liftY,flat,jets,Ve,⟨aaNon,hlo,Hhigh,τNon,
  srcEq,θNon,orderSum,gammaEq,bounds.1,bounds.2.1,bounds.2.2,signed,rContact,ap,bp,bh,unique,offRoot⟩,rootShape⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private theorem uBPG (x:F) (A B C u:E)
  (an:A≠0) (bn:B≠0) (cn:C≠0) (form:u=A+B+C) (low:ord x C< ord x u) :
  ord x B<= ord x C\/ord x A=ord x C:=by
 by_cases h:ord x B<= ord x C
 .exact Or.inl h
 right
 by_contra! ne
 rcases lt_or_gt_of_ne ne with h₁|h₁
 .have e:=u2Z x an bn cn (by omega) h₁
  rw[<-form] at e
  omega
 .have e:=u2Z x cn an bn h₁ (by omega)
  rw[show C+A+B=A+B+C by ring,<-form] at e
  omega
theorem uDAu (x:F) (a b c v M R lam:E) (γ θ:ℤ)
  (an:a≠0) (bn:b≠0) (mn:M≠0) (rn:R≠0) (ln:lam≠0)
  (mu:ord x M=0) (lu:ord x lam=0) (md:rationalDerivative M=lam)
  (nonnegA:0<= ord x a) (nonnegB:0<= ord x b) (nonnegC:0<= ord x c) (gn:0<=γ)
  (gForm:γ=ord x a+2*ord x R) (qOrder:2*θ=ord x a+ord x b)
  (poleContact:v≠0 -> 5*(-ord x v)<=2*θ)
  (form:c=a*v^4+b*v^2+a*M^3*R^4):3*ord x a<=10*γ:=by
 let P:=a*M^3*R^4
 have pn:P≠0:=mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn)
 have po:ord x P=2*γ-ord x a:=by
  unfold P
  rw[ord_mul _ (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn),
   ord_mul _ an (pow_ne_zero 3 mn),ord_pow _ mn,ord_pow _ rn,mu]
  omega
 by_cases aSmall:ord x a<=2*γ
 .omega
 have low:ord x P< ord x c:=by rw[po]; omega
 have vn:v≠0:=by
  intro z
  have e:c=P:=by rw[form,z]; simp[P]
  rw[e] at low
  omega
 let A:=a*v^4
 let B:=b*v^2
 have Aord:ord x A=ord x a+4*ord x v:=by
  unfold A
  rw[ord_mul _ an (pow_ne_zero 4 vn),ord_pow _ vn]
  ring
 have Bord:ord x B=ord x b+2*ord x v:=by
  unfold B
  rw[ord_mul _ bn (pow_ne_zero 2 vn),ord_pow _ vn]
  ring
 have pcon:=poleContact vn
 rcases uBPG x A B P c (mul_ne_zero an (pow_ne_zero 4 vn))
  (mul_ne_zero bn (pow_ne_zero 2 vn)) pn form low with h|h
 .rw[Bord,po] at h
  omega
 rw[Aord,po] at h
 by_cases mSmall : -ord x v<=γ
 .omega
 have vr:ord x R=ord x v:=by omega
 let Xi:=(v/R)^4+M^3
 obtain ⟨zn,zo⟩:=uAul x (v/R) M lam mn ln mu lu md
 change Xi≠0 at zn
 change ord x Xi<=1 at zo
 have expr:c=a*R^4*Xi+B:=by
  rw[form]
  unfold Xi B
  field_simp
  ring
 have aa:ord x (a*R^4*Xi)=ord x a+4*ord x R+ord x Xi:=by
  rw[ord_mul _ (mul_ne_zero an (pow_ne_zero 4 rn)) zn,ord_mul _ an (pow_ne_zero 4 rn),ord_pow _ rn]
  ring
 have lt:ord x (a*R^4*Xi)< ord x B:=by rw[aa,Bord]; omega
 have ee:=(uiJ x (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn)
  (mul_ne_zero bn (pow_ne_zero 2 vn)) lt).2
 rw[<-expr,aa] at ee
 omega
def usR (k:ℕ):ℤ:=if 2<= k then 0 else if 1<= k then 9 else 13
private theorem uDAv (k:ℕ) (a H ρ γ θ m:ℤ)
  (an:0<= a) (Hn : -1<= H) (Hhi:2<= k->0<= H) (γlow : -1<=γ) (γhi:1<= k->0<=γ)
  (gForm:γ=a+2*ρ) (qOrder:2*θ=a+H)
  (wr:5*m+uhx k<=2*θ) (unit:H = -1 -> 0<= m -> m%2=0)
  (third:3+2*γ-a< ufX k -> 1+H-2*m<=3+2*γ-a) :
  3*a<=10*γ+usR k:=by
 by_cases hi:2<= k
 .have h0:=Hhi hi
  have g0:=γhi (by omega)
  simp only[ufX,uhx,usR,if_pos hi] at wr third ⊢
  by_cases hc:a<=2*γ
  .omega
  have mid:=third (by omega)
  by_cases hm:0<= m<;>omega
 by_cases lo:1<= k
 .have g0:=γhi lo
  simp only[ufX,uhx,usR,if_neg hi,if_pos lo] at wr third ⊢
  by_cases hc:a<=2*γ+2
  .omega
  have mid:=third (by omega)
  have m0:0<= m:=by omega
  by_cases hu:H = -1
  .have hp:=unit hu m0
   omega
  .omega
 simp only[ufX,uhx,usR,if_neg hi,if_neg lo] at wr third ⊢
 by_cases hc:a<=2*γ+3
 .omega
 have mid:=third (by omega)
 omega
theorem uDAw (x:F) (k:ℕ) (a b c V M R:E) (γ θ:ℤ)
  (an:a≠0) (bn:b≠0) (vn:V≠0) (mn:M≠0) (rn:R≠0)
  (mu:ord x M=1) (nonnegA:0<= ord x a) (nonnegB:0<= ord x b)
  (highB:2<= k->1<= ord x b) (γlow : -1<=γ) (γhi:1<= k->0<=γ)
  (gForm:γ=ord x a+2*ord x R) (qOrder:2*θ=ord x a+ord x b-1)
  (contact:ufX k<= ord x c)
  (wr:5*(-ord x V)+uhx k<=2*θ)
  (unit:ord x b=0 -> 0<=-ord x V -> (-ord x V)%2=0)
  (form:c=a*V^4+b*V^2+a*M^3*R^4):3*ord x a<=10*γ+usR k:=by
 let A:=a*V^4
 let B:=b*V^2
 let C:=a*M^3*R^4
 have Aord:ord x A=ord x a+4*ord x V:=by
  unfold A
  rw[ord_mul _ an (pow_ne_zero 4 vn),ord_pow _ vn]
  ring
 have Bord:ord x B=ord x b+2*ord x V:=by
  unfold B
  rw[ord_mul _ bn (pow_ne_zero 2 vn),ord_pow _ vn]
  ring
 have Cord:ord x C=3+2*γ-ord x a:=by
  unfold C
  rw[ord_mul _ (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn),
   ord_mul _ an (pow_ne_zero 3 mn),ord_pow _ mn,ord_pow _ rn,mu]
  omega
 have third (h:3+2*γ-ord x a< ufX k) :
   1+(ord x b-1)-2*(-ord x V)<=3+2*γ-ord x a:=by
  have low:ord x C< ord x c:=by rw[Cord]; omega
  rcases uBPG x A B C c (mul_ne_zero an (pow_ne_zero 4 vn))
   (mul_ne_zero bn (pow_ne_zero 2 vn))
   (mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn)) form low with e|e
  .rw[Bord,Cord] at e
   omega
  .rw[Aord,Cord] at e
   omega
 exact uDAv k (ord x a) (ord x b-1) (ord x R) γ θ (-ord x V)
  nonnegA (by omega) (fun h => by have:=highB h; omega) γlow γhi gForm (by omega)
  wr (fun h => unit (by omega)) third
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
private theorem uAh5:Ndom≠0:=fun z => by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
private theorem uCTq (i:I):Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=ue4
 have dn:Ndom.derivative≠0:=by rw[line]; exact C_ne_zero.mpr mu
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos uAh5).mpr (ujw i)
 omega
private theorem umk (f:K[X]) (hn:f≠0):planeMap f≠0:=fun z =>
 hn ((IsFractionRing.injective K[X] E) (by simpa using z))
private theorem uAGl {D:ubN} {S:ubh D} {p q r:K[X]}
  (data:NativePureSquareData S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (i:I) (small:D.k i<=3)
  (primitive:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  let x:=BinaryIRSProfile.domain i
  3*((D.gj 2).rootMultiplicity x:ℤ) <=
   10*ord x data.rootK+usR (D.k i)-(if D.k i=3 then 27 else 0):=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let v:=planeValue S
 let γ:=ord x data.rootK
 let ρ:=ord x data.R
 let α:=(a.rootMultiplicity x:ℤ)
 have an:a≠0:=D.ucc
 have mn:=umk _ uAh5
 have lamn:=umk _ (C_ne_zero.mpr ue4.2.1)
 have M1:ord x (planeMap Ndom)=1:=by rw[ord_algebraMap,uCTq i,Nat.cast_one]
 obtain ⟨g,g4,kForm⟩:=data.root_form
 have gn:g≠0:=fun z => ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
 have gain:=umk _ (C_ne_zero.mpr gn)
 have gamma:γ=α+2*ρ:=by
  unfold γ
  rw[kForm,ord_mul _ (umk _ an) (pow_ne_zero 2 (mul_ne_zero gain data.R_ne)),
   ord_pow _ (mul_ne_zero gain data.R_ne),ord_mul _ gain data.R_ne,ord_algebraMap,ord_algebraMap,
   rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
 have res:=congrArg (ord x) data.resultant_eq
 rw[ord_mul _ (mul_ne_zero (umk _ D.ResY_ne_zero) (umk _ an)) lamn,
  ord_mul _ (umk _ D.ResY_ne_zero) (umk _ an),ord_mul _
  (pow_ne_zero 11 mn) (pow_ne_zero 10 data.rootK_ne),ord_pow _ mn,ord_pow _ data.rootK_ne,M1,
  ord_algebraMap,ord_algebraMap,ord_algebraMap,rootMultiplicity_C] at res
 norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,mul_one] at res
 change (D.ResY.rootMultiplicity x:ℤ)+α=11+10*γ at res
 have resLow:=(le_rootMultiplicity_iff D.ResY_ne_zero).mpr (D.uAkS i)
 change u05 (D.k i)<= D.ResY.rootMultiplicity x at resLow
 have gammaLow : -1<=γ:=by unfold α at res; omega
 have gammaHigh (hi:1<= D.k i):0<=γ:=by
  unfold u05 at resLow
  split_ifs at resLow<;>(dsimp only[α] at res gamma; omega)
 by_cases three:D.k i=3
 .have a1:=(u2c i three primitive).2.2.2
  change a.rootMultiplicity x=1 at a1
  have a':α=1:=by unfold α; rw[a1,Nat.cast_one]
  rw[three] at resLow
  change 29<= D.ResY.rootMultiplicity x at resLow
  change 3*α<=10*γ+usR (D.k i)-(if D.k i=3 then 27 else 0)
  rw[three]
  norm_num[usR]
  omega
 suffices h:3*α<=10*γ+usR (D.k i) by
  simpa only [if_neg three,sub_zero] using h
 obtain ⟨liftY,flat,jets,Vn,Cn,Pn,Rn⟩:=uATL x (D.y i)
  (planeMap a) (planeMap b) (planeMap c) (planeMap p) (planeMap q) (planeMap r) v
  (umk _ an) (umk _ qn)
 let V:=v+planeMap liftY
 change V≠0 at Vn
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*liftY
 let h:=D.f1.eval liftY
 let P:=p+q*liftY
 let R:=r+q*liftY^2
 have dh:h=a*liftY^4+b*liftY^2+c:=by
  unfold h
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c]
  ring
 have hn:h≠0:=fun z => Cn (by simpa only [dh,map_add,map_mul,map_pow,map_zero] using congrArg planeMap z)
 have pn:P≠0:=fun z => Pn (by simpa only [P,map_add,map_mul,map_zero] using congrArg planeMap z)
 have rn:R≠0:=fun z => Rn (by simpa only [R,map_add,map_mul,map_pow,map_zero] using congrArg planeMap z)
 have δn:δ≠0:=fun z => S.hp ((uhb _).mp z)
 have Vq:V=planeMap U/planeMap δ:=by
  have:=umk _ δn
  unfold V U v planeValue
  simp only[map_add,map_mul]
  change planeMap S.R/planeMap δ+planeMap liftY=_
  field_simp
 have un:U≠0:=fun z => Vn (by rw[Vq,z,map_zero,zero_div])
 have sm:D.k i<=4:=by omega
 obtain ⟨_,cr⟩:=uAiw S i sm p q r liftY flat jets un p2 q2 r2 pn rn
 have rForm:planeMap R=planeMap q*V^2:=by
  simp only[R,V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[data.centre]
  dsimp only[v]
  ring
 have rOrd:=congrArg (ord x) rForm
 rw[ord_algebraMap,ord_mul _ (umk _ qn) (pow_ne_zero 2 Vn),ord_pow _ Vn,ord_algebraMap] at rOrd
 have hC:=(le_rootMultiplicity_iff hn).mpr (uAGh i sm liftY jets)
 have hB:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
 change 2*D.k i-1<= h.rootMultiplicity x at hC
 change 2*D.k i-3<= b.rootMultiplicity x at hB
 have wr:5*(-ord x V)+uhx (D.k i)<=2*(q.rootMultiplicity x:ℤ):=by
  change min ((b.rootMultiplicity x:ℤ)+2*(D.k i:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(D.k i:ℤ)-2))<=2*(R.rootMultiplicity x:ℤ)+ord x V at cr
  rw[rOrd] at cr
  unfold uhx
  split_ifs<;>omega
 have c0:ufX (D.k i)<= ord x (planeMap h):=by
  rw[ord_algebraMap]
  unfold ufX
  split_ifs<;>omega
 have qF:=data.q_form
 unfold udN at qF
 rw[map_mul] at qF
 have qO:=congrArg (ord x) qF
 have lam0:ord x (planeMap (C (Ndom.coeff 1)))=0:=by
  rw[ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 rw[ord_pow _ (umk _ qn),ord_mul _ lamn
  (div_ne_zero (mul_ne_zero (umk _ an) (umk _ bn)) mn),
  ord_div _ (mul_ne_zero (umk _ an) (umk _ bn)) mn,
  ord_mul _ (umk _ an) (umk _ bn),M1,ord_algebraMap,lam0] at qO
 norm_num only [Nat.cast_zero,Nat.cast_ofNat,zero_add] at qO
 have qo:2*(q.rootMultiplicity x:ℤ)=ord x (planeMap a)+ord x (planeMap b)-1:=by
  exact qO
 have unit (b0:ord x (planeMap b)=0) (m0:0<=-ord x V):(-ord x V)%2=0:=by
  by_contra! neq
  have odd:(ord x V)%2=1:=by omega
  have vo:ord x (planeMap b*V)=ord x V:=by
   rw[ord_mul _ (umk _ bn) Vn,b0,zero_add]
  have e:=uq2 x (mul_ne_zero (umk _ bn) Vn) (by rw[vo]; exact odd)
  have vF:planeMap b*V=planeMap (b*U)/planeMap δ:=by rw[Vq,map_mul,mul_div_assoc]
  rw[vo,vF] at e
  have dvd:=(u0q S i sm liftY flat jets).2.1
  have d0:(X-C x)^0*δ∣(b*U).derivative :=
   (mul_dvd_mul_right (pow_dvd_pow _ (Nat.zero_le _)) δ).trans dvd
  have reg:=u8Q x (b*U) δ δn (uif _) 0 d0
  have low:1<= ord x V:=reg.elim (fun z => (e.1 z).elim) (fun h => by rw[e.2] at h; omega)
  omega
 have form:planeMap h=planeMap a*V^4+planeMap b*V^2+planeMap a*(planeMap Ndom)^3*data.R^4:=by
  rw[dh,map_add,map_add,map_mul,map_mul,map_pow,map_pow,data.quartic]
  rw[show V^4=v^4+(planeMap liftY)^4 from add_pow_char_pow v (planeMap liftY) 2 2,
   show V^2=v^2+(planeMap liftY)^2 from add_pow_char v (planeMap liftY) 2]
  dsimp only[a,b,v]
  ring
 have e:=uDAw x (D.k i) (planeMap a) (planeMap b) (planeMap h) V (planeMap Ndom)
  data.R γ (q.rootMultiplicity x) (umk _ an) (umk _ bn) Vn mn data.R_ne M1
  (by rw[ord_algebraMap]; omega) (by rw[ord_algebraMap]; omega)
  (fun hi => by rw[ord_algebraMap]; omega) gammaLow gammaHigh (by rw[ord_algebraMap]; exact gamma)
  qo c0 wr unit form
 rw[ord_algebraMap] at e
 exact e
private theorem uDAt (D:ubN) (small:∀ i,D.k i<=3) :
  (∑ i:I,(usR (D.k i)-(if D.k i=3 then 27 else 0)))=
   9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
 have spec (i:I):usR (D.k i)-(if D.k i=3 then 27 else 0)=
   (if D.k i=0 then (13:ℤ) else 0)+(if D.k i=1 then 9 else 0)-(if 3<= D.k i then 27 else 0):=by
  unfold usR
  have s:=small i
  split_ifs<;>omega
 simp only[spec,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
  add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
 unfold n0 n1 n3
 ring
private theorem uAGk {D:ubN} {S:ubh D} {p q r:K[X]}
  (data:NativePureSquareData S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L)
  (outside:∀ i:I,jK (BinaryIRSProfile.domain i)≠x) :
  3*(((D.gj 2).map jK).rootMultiplicity x:ℤ)<=10*ord x (extend jK data.rootK):=by
 let A:=(D.gj 2).map jK
 let B:=(D.gj 1).map jK
 let C₀:=(D.gj 0).map jK
 let Q:=q.map jK
 let R₀:=r.map jK
 let M:=Ndom.map jK
 let v:=extend jK (planeValue S)
 let R:=extend jK data.R
 let γ:=ord x (extend jK data.rootK)
 let lam:=J (C (jK (Ndom.coeff 1)))
 have un (f:L[X]) (hn:f≠0):J f≠0:=fun z => hn
  ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have mn (f:K[X]) (hn:f≠0):f.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr hn
 have an:J A≠0:=un _ (mn _ D.ucc)
 have bn':J B≠0:=un _ (mn _ bn)
 have qn':J Q≠0:=un _ (mn _ qn)
 have Mn:J M≠0:=un _ (mn _ uAh5)
 have Rn:R≠0:=(_root_.map_ne_zero (extend jK)).mpr data.R_ne
 have unit:=u0m x outside
 have mo:M.rootMultiplicity x=0:=rootMultiplicity_eq_zero unit
 have mu:ord x (J M)=0:=by rw[ord_algebraMap,mo,Nat.cast_zero]
 have ln:lam≠0:=un _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr ue4.2.1))
 have lu:ord x lam=0:=by unfold lam; rw[ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have md:rationalDerivative (J M)=lam:=by
  unfold M lam
  rw[ufU,derivative_map,ue4.1,Polynomial.map_C]
 have re:=data.resultant_orders x
 change (((D.ResY.map jK).rootMultiplicity x):ℤ)+A.rootMultiplicity x=11*(M.rootMultiplicity x:ℤ)+10*γ at re
 rw[mo] at re
 have g0:0<=γ:=by omega
 obtain ⟨g,g4,kform⟩:=data.root_form
 have gn:g≠0:=fun z => ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
 have gne:J (C (jK g))≠0:=un _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr gn))
 have kMap:extend jK data.rootK=J A*(J (C (jK g))*R)^2:=by
  simpa only [A,R,map_mul,map_pow,extend_algebraMap,Polynomial.map_C] using congrArg (extend jK) kform
 have gForm:γ=ord x (J A)+2*ord x R:=by
  unfold γ
  have v0:ord x (J (C (jK g)))=0:=by rw[ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
  rw[kMap,ord_mul _ an (pow_ne_zero 2 (mul_ne_zero gne Rn)),ord_pow _ (mul_ne_zero gne Rn),
   ord_mul _ gne Rn,v0,zero_add,Nat.cast_ofNat]
 have qForm:(J Q)^2=lam*(J A*J B/J M):=by
  simpa only [udN,A,B,M,Q,lam,map_mul,map_pow,map_div₀,extend_algebraMap,
   Polynomial.map_C,Polynomial.map_mul] using congrArg (extend jK) data.q_form
 have ee:=congrArg (ord x) qForm
 rw[ord_pow _ qn',ord_mul _ ln (div_ne_zero (mul_ne_zero an bn') Mn),
  ord_div _ (mul_ne_zero an bn') Mn,ord_mul _ an bn',mu,lu,zero_add,sub_zero] at ee
 have qOrder:2*(Q.rootMultiplicity x:ℤ)=ord x (J A)+ord x (J B):=by
  simpa only [ord_algebraMap,Nat.cast_ofNat] using ee
 have centre:J R₀=J Q*v^2:=by
  simpa only [R₀,Q,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.centre
 have rr:=uy7 S 1 0
 rw[<-r2,map_pow] at rr
 have rr':(J R₀)^2*v=J (((D.gj 1)*((D.Pj 0).comp (X^2))+(D.gj 0)*((D.Pj 1).comp (X^2))).map jK):=by
  simpa only [R₀,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) rr
 have cForm:J C₀=J A*v^4+J B*v^2+J A*(J M)^3*R^4:=by
  simpa only [A,B,C₀,v,M,R,map_add,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.quartic
 have poleContact (vn:v≠0):5*(-ord x v)<=2*(Q.rootMultiplicity x:ℤ):=by
  have R₀n:J R₀≠0:=centre ▸ mul_ne_zero qn' (pow_ne_zero 2 vn)
  have er:=congrArg (ord x) rr'
  rw[ord_mul _ (pow_ne_zero 2 R₀n) vn,ord_pow _ R₀n,centre,
   ord_mul _ qn' (pow_ne_zero 2 vn),ord_pow _ vn,ord_algebraMap,ord_algebraMap] at er
  omega
 have e:=uDAu x (J A) (J B) (J C₀) v (J M) R lam γ
  (Q.rootMultiplicity x) an bn' Mn Rn ln mu lu md
  (by rw[ord_algebraMap]; omega) (by rw[ord_algebraMap]; omega) (by rw[ord_algebraMap]; omega)
  g0 gForm qOrder poleContact cForm
 rw[ord_algebraMap] at e
 exact e
theorem NativePureSquareData.finite_degree_bound {D:ubN} {S:ubh D} {p q r:K[X]}
  (data:NativePureSquareData S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (small:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  3*((D.gj 2).natDegree:ℤ)<=10*spatialDegree data.rootK+
   9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
 let A:=(D.gj 2).map jK
 let K₀:=extend jK data.rootK
 let dom:=(Finset.univ:Finset I).map uh4
 let support:=A.roots.toFinset∪((ratModel K₀).num.roots.toFinset∪(ratModel K₀).denom.roots.toFinset)
 let all:=dom∪support
 let extra:=all\dom
 let cost (x:L):=3*(A.rootMultiplicity x:ℤ)-10*ord x K₀
 have original (i:I):cost (uh4 i)<=
   usR (D.k i)-(if D.k i=3 then 27 else 0):=by
  have e:=uAGl data bn qn p2 q2 r2 i (small i) (primitive i)
  change 3*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)-10*
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)<=_
  unfold A
  rw[<-eq_rootMultiplicity_map (jK).injective,ord_extend jK _ _ data.rootK_ne]
  dsimp only at e
  omega
 have sumOrig:(∑ x∈dom,cost x)<=9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
  unfold dom
  rw[Finset.sum_map,<-uDAt D small]
  exact Finset.sum_le_sum (fun i _ => original i)
 have sumExtra:(∑ x∈extra,cost x)<=0:=by
  apply Finset.sum_nonpos
  intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he =>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=uAGk data bn qn r2 x h
  change 3*(A.rootMultiplicity x:ℤ)<=10*ord x K₀ at ec
  dsimp only[cost]
  omega
 have cover:dom⊆all:=Finset.subset_union_left
 have part:all=dom∪extra:=(Finset.union_sdiff_of_subset cover).symm
 have dis:Disjoint dom extra:=Finset.disjoint_sdiff
 have spent:(∑ x∈all,cost x)<=9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
  rw[part,Finset.sum_union dis]
  omega
 have aDeg:=ujo A all
  (Finset.subset_union_left.trans (Finset.subset_union_right:support⊆all))
 have Kdeg:=ujp K₀ all
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right:support⊆all)))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right:support⊆all)))
 change (∑ x∈all,ord x K₀)=spatialDegree K₀ at Kdeg
 have km:spatialDegree K₀=spatialDegree data.rootK:=uec jK _ data.rootK_ne
 have am:A.natDegree=(D.gj 2).natDegree:=natDegree_map_eq_of_injective (jK).injective _
 simp only[cost,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Nat.cast_sum,aDeg,am,Kdeg,km] at spent
 omega
theorem NativePureSquareData.uCDU {D:ubN} {S:ubh D} {p q r:K[X]}
  (data:NativePureSquareData S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (small:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  3*((D.gj 2).natDegree:ℤ)<=11*spatialDegree data.rootK+
   6*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
 let A:=(D.gj 2).map jK
 let K₀:=extend jK data.rootK
 let dom:=(Finset.univ:Finset I).map uh4
 let support:=A.roots.toFinset∪((ratModel K₀).num.roots.toFinset∪(ratModel K₀).denom.roots.toFinset)
 let all:=dom∪support
 let extra:=all\dom
 let cost (x:L):=3*(A.rootMultiplicity x:ℤ)-11*ord x K₀
 have original (i:I):cost (uh4 i)<=
   (if D.k i=0 then (14:ℤ) else 0)+(if D.k i=1 then 6 else 0)-(if 3<=D.k i then 27 else 0):=by
  have e:=uAGl data bn qn p2 q2 r2 i (small i) (primitive i)
  change 3*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)-11*
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)<=_
  unfold A
  rw[<-eq_rootMultiplicity_map (jK).injective,ord_extend jK _ _ data.rootK_ne]
  let x:=BinaryIRSProfile.domain i
  obtain ⟨g,g4,kForm⟩:=data.root_form
  have gn:g≠0:=fun z => ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
  have gain:=umk _ (C_ne_zero.mpr gn)
  have gamma:ord x data.rootK=((D.gj 2).rootMultiplicity x:ℤ)+2*ord x data.R:=by
   rw[kForm,ord_mul _ (umk _ D.ucc) (pow_ne_zero 2 (mul_ne_zero gain data.R_ne)),
    ord_pow _ (mul_ne_zero gain data.R_ne),ord_mul _ gain data.R_ne,ord_algebraMap,ord_algebraMap,
    rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  unfold x at gamma
  dsimp only at e
  unfold usR at e
  have si:=small i
  by_cases many:3<=ord (BinaryIRSProfile.domain i) data.rootK
  .split_ifs at e ⊢ <;> omega
  have lo: -1<=ord (BinaryIRSProfile.domain i) data.rootK:=by split_ifs at e <;> omega
  have hi:ord (BinaryIRSProfile.domain i) data.rootK<=2:=by omega
  interval_cases hh:ord (BinaryIRSProfile.domain i) data.rootK <;> split_ifs at e ⊢ <;> omega
 have sumOrig:(∑ x∈dom,cost x)<=6*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  unfold dom
  rw[Finset.sum_map]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => original i)).trans
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
  unfold n0 n1 n3
  exact le_of_eq (by ring)
 have sumExtra:(∑ x∈extra,cost x)<=0:=by
  apply Finset.sum_nonpos
  intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he =>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=uAGk data bn qn r2 x h
  change 3*(A.rootMultiplicity x:ℤ)<=10*ord x K₀ at ec
  dsimp only[cost]
  omega
 have cover:dom⊆all:=Finset.subset_union_left
 have part:all=dom∪extra:=(Finset.union_sdiff_of_subset cover).symm
 have dis:Disjoint dom extra:=Finset.disjoint_sdiff
 have spent:(∑ x∈all,cost x)<=6*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  rw[part,Finset.sum_union dis]
  omega
 have aDeg:=ujo A all
  (Finset.subset_union_left.trans (Finset.subset_union_right:support⊆all))
 have Kdeg:=ujp K₀ all
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right:support⊆all)))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right:support⊆all)))
 change (∑ x∈all,ord x K₀)=spatialDegree K₀ at Kdeg
 have km:spatialDegree K₀=spatialDegree data.rootK:=uec jK _ data.rootK_ne
 have am:A.natDegree=(D.gj 2).natDegree:=natDegree_map_eq_of_injective (jK).injective _
 simp only[cost,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Nat.cast_sum,aDeg,am,Kdeg,km] at spent
 omega
theorem NativePureSquareData.uCDT {D:ubN} {S:ubh D} {p q r:K[X]}
  (data:NativePureSquareData S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (small:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  3*((D.gj 2).natDegree:ℤ)+2*((uby.denominator (D.gj 2)).natDegree:ℤ)<=11*spatialDegree data.rootK+
   8*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
 let A:=(D.gj 2).map jK
 let K₀:=extend jK data.rootK
 let dom:=(Finset.univ:Finset I).map uh4
 let support:=A.roots.toFinset∪((ratModel K₀).num.roots.toFinset∪(ratModel K₀).denom.roots.toFinset)
 let all:=dom∪support
 let extra:=all\dom
 let odd (x:L):=(A.rootMultiplicity x:ℤ)%2
 let cost (x:L):=3*(A.rootMultiplicity x:ℤ)+2*odd x-11*ord x K₀
 have original (i:I):cost (uh4 i)<=
   (if D.k i=0 then (16:ℤ) else 0)+(if D.k i=1 then 8 else 0)-(if 3<=D.k i then 27 else 0):=by
  have e:=uAGl data bn qn p2 q2 r2 i (small i) (primitive i)
  change 3*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)+
   2*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)%2)-11*
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)<=_
  unfold A
  rw[<-eq_rootMultiplicity_map (jK).injective,ord_extend jK _ _ data.rootK_ne]
  let x:=BinaryIRSProfile.domain i
  obtain ⟨g,g4,kForm⟩:=data.root_form
  have gn:g≠0:=fun z => ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
  have gain:=umk _ (C_ne_zero.mpr gn)
  have gamma:ord x data.rootK=((D.gj 2).rootMultiplicity x:ℤ)+2*ord x data.R:=by
   rw[kForm,ord_mul _ (umk _ D.ucc) (pow_ne_zero 2 (mul_ne_zero gain data.R_ne)),
    ord_pow _ (mul_ne_zero gain data.R_ne),ord_mul _ gain data.R_ne,ord_algebraMap,ord_algebraMap,
    rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  unfold x at gamma
  dsimp only at e
  unfold usR at e
  have si:=small i
  by_cases many:3<=ord (BinaryIRSProfile.domain i) data.rootK
  .split_ifs at e ⊢ <;> omega
  have lo: -1<=ord (BinaryIRSProfile.domain i) data.rootK:=by split_ifs at e <;> omega
  have hi:ord (BinaryIRSProfile.domain i) data.rootK<=2:=by omega
  interval_cases hh:ord (BinaryIRSProfile.domain i) data.rootK <;> split_ifs at e ⊢ <;> omega
 have sumOrig:(∑ x∈dom,cost x)<=8*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  unfold dom
  rw[Finset.sum_map]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => original i)).trans
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
  unfold n0 n1 n3
  exact le_of_eq (by ring)
 have sumExtra:(∑ x∈extra,cost x)<=0:=by
  apply Finset.sum_nonpos
  intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he =>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=uAGk data bn qn r2 x h
  change 3*(A.rootMultiplicity x:ℤ)<=10*ord x K₀ at ec
  dsimp only[cost,odd]
  by_cases norm:2<=ord x K₀
  .omega
  by_cases one:ord x K₀=1
  .omega
  omega
 have cover:dom⊆all:=Finset.subset_union_left
 have part:all=dom∪extra:=(Finset.union_sdiff_of_subset cover).symm
 have dis:Disjoint dom extra:=Finset.disjoint_sdiff
 have spent:(∑ x∈all,cost x)<=8*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  rw[part,Finset.sum_union dis]
  omega
 have aDeg:=ujo A all
  (Finset.subset_union_left.trans (Finset.subset_union_right:support⊆all))
 have Kdeg:=ujp K₀ all
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right:support⊆all)))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right:support⊆all)))
 change (∑ x∈all,ord x K₀)=spatialDegree K₀ at Kdeg
 have km:spatialDegree K₀=spatialDegree data.rootK:=uec jK _ data.rootK_ne
 have am:A.natDegree=(D.gj 2).natDegree:=natDegree_map_eq_of_injective (jK).injective _
 have osum:(∑ x∈all,odd x) =
   ((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc all
   (Finset.subset_union_left.trans Finset.subset_union_right)
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,A]
  omega
 simp only[cost,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Nat.cast_sum,aDeg,am,Kdeg,km,osum] at spent
 omega
theorem NativePureSquareData.uDIL {D:ubN} {S:ubh D} {p q r:K[X]}
  (data:NativePureSquareData S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (small:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  ((ujU D).card:ℤ)-(D.n0:ℤ)<= spatialDegree data.rootK:=by
 let K₀:=extend jK data.rootK
 let dom:=(Finset.univ:Finset I).map uh4
 let support:=(ratModel K₀).num.roots.toFinset∪(ratModel K₀).denom.roots.toFinset
 let all:=dom∪support
 have original (i:I) : (if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then (1:ℤ) else 0)-(if D.k i=0 then (1:ℤ) else 0)<=ord (uh4 i) K₀:=by
  have e:=uAGl data bn qn p2 q2 r2 i (small i) (primitive i)
  change _<=ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)
  rw[ord_extend jK _ _ data.rootK_ne]
  dsimp only at e
  unfold usR at e
  by_cases ht:D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0
  . have two:=ht.1
    have pos:= (rootMultiplicity_pos D.ucc).mpr (show IsRoot (D.gj 2) (BinaryIRSProfile.domain i) from ht.2)
    rw[if_pos ht]
    split_ifs at e ⊢<;>omega
  rw[if_neg ht]
  split_ifs at e ⊢<;>omega
 have sumOrig : ((ujU D).card:ℤ)-(D.n0:ℤ)<=∑ x∈dom,ord x K₀:=by
  have iden:(∑ i:I,((if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then (1:ℤ) else 0)-(if D.k i=0 then (1:ℤ) else 0)))=((ujU D).card:ℤ)-(D.n0:ℤ):=by
   unfold n0 ujU
   rw[Finset.sum_sub_distrib]
   rw[<-Finset.sum_filter,<-Finset.sum_filter]
   simp only[Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold dom
  rw[Finset.sum_map,<-iden]
  exact Finset.sum_le_sum (fun i _ => original i)
 have sumExtra:0<=∑ x∈all\dom,ord x K₀:=by
  apply Finset.sum_nonneg
  intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he =>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=uAGk data bn qn r2 x h
  unfold K₀
  omega
 have deg:=ujp K₀ all (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
 change (∑ x∈all,ord x K₀)=spatialDegree K₀ at deg
 rw[<-uec jK _ data.rootK_ne,<-deg,
  <-Finset.sum_sdiff (show dom⊆all from Finset.subset_union_left)]
 exact le_add_of_nonneg_of_le sumExtra sumOrig
theorem NativePureSquareData.uCcB {D:ubN} {S:ubh D} {p q r:K[X]}
  (data:NativePureSquareData S p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (small:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  ((uby.denominator (D.gj 2)).natDegree:ℤ) <=
   spatialDegree data.rootK+2*(D.n0:ℤ):=by
 let A:=(D.gj 2).map jK
 let K₀:=extend jK data.rootK
 let dom:=(Finset.univ:Finset I).map uh4
 let support:=A.roots.toFinset ∪ ((ratModel K₀).num.roots.toFinset ∪ (ratModel K₀).denom.roots.toFinset)
 let all:=dom ∪ support
 let odd (x:L):=(A.rootMultiplicity x:ℤ) % 2
 let cost (x:L):=odd x-ord x K₀
 let price (i:I):=(if D.k i=0 then (2:ℤ) else 0)
 have original (i:I):cost (uh4 i)<=price i:=by
  have e:=uAGl data bn qn p2 q2 r2 i (small i) (primitive i)
  change (A.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ) % 2 -
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)<=_
  unfold A price
  rw[<-eq_rootMultiplicity_map (jK).injective,ord_extend jK _ _ data.rootK_ne]
  let x:=BinaryIRSProfile.domain i
  obtain ⟨g,g4,kForm⟩:=data.root_form
  have gn:g≠0:=fun z => ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
  have gain:=umk _ (C_ne_zero.mpr gn)
  have gamma:ord x data.rootK=((D.gj 2).rootMultiplicity x:ℤ)+2*ord x data.R:=by
   rw[kForm,ord_mul _ (umk _ D.ucc) (pow_ne_zero 2 (mul_ne_zero gain data.R_ne)),
    ord_pow _ (mul_ne_zero gain data.R_ne),ord_mul _ gain data.R_ne,ord_algebraMap,ord_algebraMap,
    rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  unfold x at gamma
  dsimp only at e
  unfold usR at e
  split_ifs at e ⊢<;>omega
 have sumOrig:(∑ x∈dom,cost x)<=2*(D.n0:ℤ):=by
  have iden:(∑ i:I,price i)=2*(D.n0:ℤ):=by
   simp only[price,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
    Finset.sum_const,nsmul_eq_mul]
   unfold n0
   ring
  unfold dom
  rw[Finset.sum_map,<-iden]
  exact Finset.sum_le_sum (fun i _ => original i)
 have sumExtra:(∑ x∈all\dom,cost x)<=0:=by
  apply Finset.sum_nonpos
  intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he =>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have ec:=uAGk data bn qn r2 x h
  change 3*(A.rootMultiplicity x:ℤ)<=10*ord x K₀ at ec
  dsimp only[cost,odd]
  omega
 have spent:(∑ x∈all,cost x)<=2*(D.n0:ℤ):=by
  rw[<-Finset.sum_sdiff (show dom⊆all from Finset.subset_union_left)]
  omega
 have deg:=ujp K₀ all
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 change (∑ x∈all,ord x K₀)=spatialDegree K₀ at deg
 have osum:(∑ x∈all,odd x) =
   ((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc all
   (Finset.subset_union_left.trans Finset.subset_union_right)
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,A]
  omega
 unfold cost at spent
 rw[Finset.sum_sub_distrib,osum,deg] at spent
 rw[<-uec jK _ data.rootK_ne]
 change _ <= spatialDegree K₀+_
 omega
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
theorem uAGn {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (low:GeometricRepresentative native) (geometry:ujF.Geometry f) :
  (ubQ.upf native.D -> utS native.D) /\
   native.D.W_F+1-5*wY+2*(native.D.n0+native.D.n1)<529290:=by
 have cap (i:I):f.k i<=3:=native.orders ▸ low.orderCap i
 have hs:=ucg.ueQ native cap
 constructor
 .exact geometry.fourth native low.orderCap
 .rw[native.weight,hs.1,hs.2.1]
  have pl:=geometry.plane
  norm_num[wY]
  omega
theorem uAVg {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az) :
  uui native.D =
    Finset.univ.filter (fun i => f.k i=1/\ueK.exceptional f i) /\
   ujU native.D =
    Finset.univ.filter (fun i => f.k i=2/\ueK.exceptional f i):=by
 constructor
 .ext i
  simp only[uui,Finset.mem_filter,Finset.mem_univ,true_and,native.orders,native.slopeFibre]
 .rw[urY]
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and,native.orders,native.slopeFibre]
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
theorem uCWM {u₀ u₁:I-> K} {seedPower:ℕ} {f:Model u₀ u₁ seedPower}
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (low:LowRepresentative native) (geometry:ujF.Geometry f)
  (S:ubh native.D) (p0:S.P0=0) (bn:native.D.gj 1≠0)
  (flat:rationalDerivative (udN native.D)=0) (cross:ubQ.upf native.D) :
  let D:=native.D
  ∃ p q r:K[X],∃ data:NativePureSquareData S p q r,
   q≠0/\S.M21≠0/\p^2=(D.gj 2*D.gj 0).derivative /\
   q^2=(D.gj 2*D.gj 1).derivative/\r^2=(D.gj 1*D.gj 0).derivative /\
   2*(q.natDegree:ℤ)=((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152 /\
   3*((D.gj 2).natDegree:ℤ)<=10*spatialDegree data.rootK+
    9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
 obtain ⟨hi,width⟩:=uAGn native ⟨low.gapLo,low.degreeHi,low.orderCap⟩ geometry
 obtain ⟨p,q,r,qn,p2,q2,r2⟩:=uABN bn width
 obtain ⟨data⟩:=uCaY S p0 (hi cross) p q r qn p2 q2 r2 flat
 exact ⟨p,q,r,data,qn,uA9X S bn width,p2,q2,r2,data.q_degree bn qn,
  data.finite_degree_bound bn qn p2 q2 r2 low.orderCap native.primitiveFibre⟩
theorem uCaZ {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (low:GeometricRepresentative native) (gate:ujF.DerivativeGate f) :
  1000*(native.D.W_F-5242874)+1360*(native.D.n0+native.D.n1)<334026001+1053*native.D.n3:=by
 obtain ⟨e0,e1,_,e3⟩:=ucg.ueQ native (native.orders ▸ low.orderCap)
 rw[native.weight,e0,e1,e3]
 exact gate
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
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0 :=
 fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z => by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
private theorem uBli (t l a φ d k ε r b v:ℤ)
  (strict:1000*t+1360*l<334026001+1053*v) (finite:1048576+4*v+φ<= b+d+4*l)
  (acap:a<= t) (φcap:φ<= t) (dcap:d<= t+φ) (kcap:k+ε+5<=2*t) (ε0:0<=ε)
  (degree:b<=φ+t-4\/b<=2*φ+2*ε-2)
  (polar:b<=k\/b<=2*a+4*r) (rd:2*r+d<=k-1)
  (growth:524288+4*v<=r+k+3*l) (l0:0<=l) (v0:0<=v)
  (plane:t+2*l<=529289):False:=by
 rcases polar with p|p <;> rcases degree with e|e <;> linarith
theorem uAGp {D:ubN} (S:ubh D)
  (q r:K[X]) (qn:q≠0) (un:ud5 S q r≠0)
  (degq:(q.natDegree:ℤ)=1048576+spatialDegree (rationalOdd (udN D)))
  (capr:(r.natDegree:ℤ)<=(D.W_F:ℤ)-5242874+3*wY-1) :
  let φ:=spatialDegree (rationalOdd (udN D))
  let t:=(D.W_F:ℤ)-5242874
  let ε:=max 0 (spatialDegree (planeValue S)-wY)
  let E₀:=spatialDegree (planeMap q*ud5 S q r)
  E₀<=φ+t-4\/E₀<=2*φ+2*ε-2:=by
 let v:=planeValue S
 let p:=planeMap r+planeMap q*v^2
 have pn:p≠0:=fun z => un (by change p/(planeMap Ndom)^2=0; rw[z,zero_div])
 have de:spatialDegree (planeMap q*ud5 S q r)=
   (q.natDegree:ℤ)+spatialDegree p-4194304:=by
  rw[uc8 (nz _ qn) un,spatialDegree_algebraMap]
  change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
  rw[ufz pn (pow_ne_zero _ Mn),udA Mn,spatialDegree_algebraMap,udu]
  norm_num
  ring
 dsimp only
 rw[de]
 have nn:(wY:ℤ)=1048575:=by decide
 have hp:spatialDegree p<= r.natDegree \/
   spatialDegree p<= q.natDegree+2*spatialDegree v:=by
  by_cases vn:v=0
  .left
   unfold p
   rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
  .have h:=ukm pn
   change spatialDegree p<= max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
   rw[spatialDegree_algebraMap,uc8 (nz _ qn) (pow_ne_zero _ vn),
    spatialDegree_algebraMap,udA vn] at h
   exact le_max_iff.mp h
 rcases hp with first|second
 .left; omega
 .right
  have h:=le_max_right (0:ℤ) (spatialDegree v-wY)
  change (q.natDegree:ℤ)+spatialDegree p-4194304<=
   2*spatialDegree (rationalOdd (udN D))+
    2*max 0 (spatialDegree v-wY)-2
  linarith only[second,h,degq,nn]
theorem uAGm {D:ubN} (S:ubh D)
  (r:K[X]) (r2:r^2=(D.gj 1*D.gj 0).derivative) :
  (r.natDegree:ℤ)<=(D.W_F:ℤ)-5242874+3*wY-1:=by
 have w:(wY:ℤ)=1048575:=by decide
 have ht:=D.hWF_lo
 change 5242875<= D.W_F+1 at ht
 by_cases rz:r=0
 .rw[rz,natDegree_zero,Nat.cast_zero]
  omega
 have h:=u2V S 1 0 r rz r2
 change 2*(r.natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-wY)<=
  2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
 have e:=le_max_left (0:ℤ) (spatialDegree (planeValue S)-wY)
 omega
theorem uCZ1 {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap:∀ i,D.k i<=3) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529290)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334026001+1053*(D.n3:ℤ))
  (Tn:T≠0) (ds:umN D q≠0):False:=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let ε:=max 0 (spatialDegree (planeValue S)-wY)
 let φ:=spatialDegree (rationalOdd (udN D))
 let d:=spatialDegree (umN D q)
 let k:=udG p q r
 let U:=ud5 S q r
 let E₀:=planeMap q*U
 have On:rationalOdd (udN D)≠0 :=
  fun z => ds (by unfold umN; rw[z,mul_zero,umm])
 have qdeg:=utm bn q qn q2 width On
 have kN:k≠0:=ukF S p q r p2 q2 r2
 have uN:U≠0:=ukT S p0 q r q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have Efinite:1048576+4*(D.n3:ℤ)+φ<= spatialDegree E₀+d+4*l :=
  uCZ4 S p0 bn p q r qn p2 q2 r2 R T norm ds cap width
 have dcap:d<= t+φ:=uCZ2 bn q q2 ds
 have A:=D.uh3 2
 change (D.gj 2).natDegree<= D.W_F+1-5242875 at A
 have wf:=D.hWF_lo
 change 5242875<= D.W_F+1 at wf
 have acap:a<= t:=by unfold a t; omega
 have t0:0<= t:=by unfold t; omega
 have fdeg:=uAGe bn
 have df:rationalDerivative (udN D)=(rationalOdd (udN D))^2:=rfl
 have hΦ:=ujh _ (df.symm ▸ pow_ne_zero 2 On)
 rw[df,udA On] at hΦ
 change 2*φ<= spatialDegree (udN D)-1 at hΦ
 change spatialDegree (udN D)<=2*t-2 at fdeg
 have phicap:φ<= t:=by omega
 have kcap:spatialDegree k+ε+5<=2*t:=by
  have h:=u4z S kN p2 q2 r2
  change spatialDegree k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have rcap:(r.natDegree:ℤ)<= t+3*wY-1:=by
  have wg:(wY:ℤ)=1048575:=by decide
  by_cases rz:r=0
  .rw[rz,natDegree_zero,Nat.cast_zero]
   omega
  have h:=u2V S 1 0 r rz r2
  change 2*(r.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
  have e:0<=ε:=le_max_left _ _
  unfold t
  omega
 have Emax:spatialDegree E₀<=φ+t-4\/spatialDegree E₀<=2*φ+2*ε-2 :=
  uAGp S q r qn uN qdeg rcap
 have relation:E₀=k+planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4 :=
  utn S p q r p2 q2 r2 R T norm
 obtain ⟨Rn,growth⟩:=uAii S p0 bn p q r qn p2 q2 r2 R T Tn norm cap gate
 have rd:=uCZ3 S p q r p2 q2 r2 R T norm ds Rn
 have polar:spatialDegree E₀<=spatialDegree k \/ spatialDegree E₀<=2*a+4*spatialDegree R:=by
  let lam:=planeMap (C (Ndom.coeff 1))
  have ln:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
  have an:planeMap (D.gj 2)≠0:=nz _ D.ucc
  have b:=ukm (relation ▸ EN)
  rw[<-relation,uc8 (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ Rn)] at b
  rw[uc8 ln (pow_ne_zero _ an),udA an,udA Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add] at b
  exact le_max_iff.mp b
 exact uBli t l a φ d (spatialDegree k) ε (spatialDegree R)
  (spatialDegree E₀) (D.n3:ℤ) gate Efinite acap phicap dcap kcap (le_max_left _ _) Emax polar rd growth
  (by unfold l;positivity) (by positivity) (by unfold t l;clear * - width;unfold wY at width;omega)
end
section
open Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
theorem uCER (x:F) {q p M j v:E}
  (qn:q≠0) (Mn:M≠0) (jn:j≠0) (line:q*v+p=M*j)
  (e low:ℤ) (me:ord x M=e) (ec:(e=0/\low=0)\/e=1/\(low=0\/low=1))
  (q0:0<= ord x q) (pole:ord x j<0)
  (p1:p=0\/e-low<= ord x p)
  (rows:v≠0 -> ord x v<=0 ->
   (e-low<=2*ord x q+ord x v)/\(p=0\/3*(e-low)<=2*ord x p+ord x v)) :
  -ord x j<= ord x q+low /\
   (-ord x j> low -> p=0 \/ -ord x j+e-2*low<= ord x p):=by
 by_cases simple : -ord x j<= low
 .exact ⟨by omega,fun z => (not_lt_of_ge simple z).elim⟩
 have d:p=0\/ord x M+ord x j< ord x p:=p1.imp_right (by rw[me]; omega)
 obtain ⟨vn,vo⟩:=uC8H x qn Mn jn line d
 rw[me] at vo
 have nonpos:ord x v<=0:=by
  rcases ec with z|⟨z,c⟩
  .omega
  .rcases c with z|z<;>omega
 obtain ⟨qv,pv⟩:=rows vn nonpos
 have qbound : -ord x j<= ord x q+low:=by omega
 exact ⟨qbound,fun _ => pv.imp_right (by omega)⟩
end
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
