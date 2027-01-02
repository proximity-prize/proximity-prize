import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaSecondInfinity6407
import ProximityPrize.SubmissionBinaryLower.FourthResidual64
import ProximityPrize.SubmissionBinaryLower.QuotRows67
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOriginalResultantSum6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open Polynomial ubi ubw BE ucK
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
local notation (priority:=high) "X" => Polynomial.X
local notation "PP" R=>Polynomial (Polynomial R)
section General
variable {R F:Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
lemma mmV{P:PP R}(r:F)(e T:ℕ)(f:e<=T)
  (a:∀ k j,k+j> T->(P.coeff k).coeff j=0):
  shift r (baseChange (F:=F) (aGD e P))=aGD e (shift r (baseChange (F:=F) P)):=by
 conv_rhs=>rw[<-cQM P T a]
 rw[map_sum,map_sum,fuB]
 rw[Finset.sum_eq_single e]
 ·exact(egD (efC
   (efA (u2e e P)) r)).symm
 ·intro d _ c
  rw[egC (efC (efA (u2e d P)) r),
   if_neg (Ne.symm c)]
 ·exact fun b=>False.elim (b (Finset.mem_range.mpr (by omega)))
lemma mmG{P:PP R}(r:F)(J e T:ℕ)(c:e<=T)
  (a:∀ k j,k+j> T->(P.coeff k).coeff j=0)
  (cap:∀ k,((shift r (baseChange (F:=F) P)).coeff k).natDegree<=J):
  ∀ k,((shift r (baseChange (F:=F) (aGD e P))).coeff k).natDegree<=J:=by
 rw[mmV r e T c a]
 intro k
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j b
 rw[uto,coeff_eq_zero_of_natDegree_lt ((cap k).trans_lt b)]
 simp
end General
section Ra
variable {K:Type*} [Field K] [CharP K 2]
local notation "CP" => ContactPoly (Polynomial K)
local notation "R" => Polynomial (Polynomial K)
lemma mbb(q:ℕ)(P:CP)(d:ℕ):mixed q (aGD d P)<=mixed q P:=by
 apply(ujW _ _ _).mpr
 intro k j i a
 rw[uto]
 rw[uto] at a
 split_ifs at a ⊢ with h
 ·exact(ujW _ _ _).mp le_rfl k j i a
 ·simp at a
lemma lWz{a:R}(l:a≠0)(y:(line a a.derivative).IsPrimitive)
  {P:CP}(d J w W s q T:ℕ)(B:1<=w)(H:avb d P)
  (M:P≠0)(m:contactDeriv P=0)(U:wdeg w P<=W)(O:P.natDegree<=s)(G:mixed q P<=T)
  (cap:∀ k,((shift (algebraMap R (FractionRing R) a.derivative /
   algebraMap R (FractionRing R) a) (baseChange (F:=FractionRing R) P)).coeff k).natDegree<=J):
  ∃ Q:CP,avb (d-(d-J)) Q/\contactDeriv Q=0 /\
   Q.natDegree<=s-(d-J)/\wdeg w Q<=W-(d-J)*(w-1+a.natDegree) /\
   (d-J)*(w-1+a.natDegree)<=W/\d-J<=s /\
   mixed q Q<=T-(d-J)*(q+TS a)/\(d-J)*(q+TS a)<=T /\
   P=apj a a.derivative^(d-J)*Q:=by
 obtain⟨Q,hQ,e⟩:=lK3 l y d J H cap
 have g:apj a a.derivative≠0:=by
  intro z
  have h:=diU (b:=a.derivative) l
  rw[z,natDegree_zero] at h
  contradiction
 have u:Q≠0:=fun z=>M (by rw[e,z,mul_zero])
 have f:=pow_ne_zero (d-J) g
 have S:wdeg w (apj a a.derivative^(d-J))=(d-J)*(w-1+a.natDegree):=by
  have A (n:ℕ):wdeg w (apj a a.derivative^n)=n*(w-1+a.natDegree):=by
   induction n with
   | zero =>
    simp only[pow_zero,zero_mul]
    apply Nat.eq_zero_of_le_zero
    apply(ug4 _ _ _).mpr
    intro k j i h
    have D:k=0:=by by_contra t;simp[coeff_one,t] at h
    subst k
    have C:j=0:=by by_contra r;simp[coeff_one,r] at h
    subst j
    have v:i=0:=by by_contra p;simp[coeff_one,p] at h
    simp[v]
   | succ n ih =>
    rw[pow_succ,wdeg_mul w (pow_ne_zero _ g) g,ih,hzP w B l,Nat.succ_mul]
  exact A _
 have c (n:ℕ):mixed q (apj a a.derivative^n)=n*(q+TS a):=by
  induction n with
  | zero =>
   simp only[pow_zero,zero_mul]
   apply Nat.eq_zero_of_le_zero
   apply(ujW _ _ _).mpr
   intro k j i o
   have D:k=0:=by by_contra t;simp[coeff_one,t] at o
   subst k
   have C:j=0:=by by_contra r;simp[coeff_one,r] at o
   subst j
   have v:i=0:=by by_contra p;simp[coeff_one,p] at o
   subst i
   simp
  | succ n ih=>rw[pow_succ,bOI q (pow_ne_zero _ g) g,ih,hzO q l,Nat.succ_mul]
 rw[e,bOI q f u,c] at G
 rw[e,wdeg_mul w f u,S] at U
 rw[e,natDegree_mul f u,natDegree_pow,diU l,mul_one] at O
 have x:contactDeriv (apj a a.derivative^(d-J))=0:=by
  exact co4 _ _ (hzM a)
 have N:contactDeriv Q=0:=by
  rw[e,urS,x,zero_mul,zero_add] at m
  exact(mul_eq_zero.mp m).resolve_left f
 exact⟨Q,hQ,N,by omega,by omega,by omega,by omega,by omega,by omega,e⟩
end Ra
end
section
set_option maxHeartbeats 2000000
local notation "CP" K=>ContactPoly (Polynomial K)
local notation "R" K=>Polynomial (Polynomial K)
variable {K:Type*} [Field K] [CharP K 2]
lemma mfO(w W:ℕ)(g:1< w){P:CP K}(c:wdeg w P<=W):
  ∀ k j,k+j> W->(P.coeff k).coeff j=0:=by
 intro k j d
 apply Polynomial.ext
 intro i
 rw[coeff_zero]
 by_contra b
 have a:=(ug4 _ _ _).mp c k j i b
 have e:=Nat.mul_le_mul_left k (show 1<=w-1 by omega)
 have f:=Nat.mul_le_mul_left j (show 1<=w by omega)
 omega
lemma lWy{a:R K}(t:a≠0)(r:(line a a.derivative).IsPrimitive)
  (w W s q T J:ℕ)(m:1< w){P:CP K}(f:contactDeriv P=0)
  (p:wdeg w P<=W)(y:P.natDegree<=s)(v:mixed q P<=T)
  (cap:(alI (ajt a) P).natDegree<=J):
  ∃ Q:ℕ->CP K,
   (∀ d ≤ W,avb (d-jS J d) (Q d)/\contactDeriv (Q d)=0 /\
    (Q d).natDegree<=s-jS J d/\wdeg w (Q d)<=W-tax w a.natDegree J d /\
    mixed q (Q d)<=T-jS J d*(q+TS a) /\
    (Q d≠0->tax w a.natDegree J d<=W/\jS J d<=s/\jS J d*(q+TS a)<=T) /\
    aGD d P=apj a a.derivative^(jS J d)*Q d) /\
   (∑ d∈Finset.range (W+1),apj a a.derivative^(jS J d)*Q d)=P:=by
 have b:=mfO w W m p
 have c (d:ℕ):∃ Q:CP K,d<=W ->
   avb (d-jS J d) Q/\contactDeriv Q=0 /\
    Q.natDegree<=s-jS J d/\wdeg w Q<=W-tax w a.natDegree J d /\
    mixed q Q<=T-jS J d*(q+TS a) /\
    (Q≠0->tax w a.natDegree J d<=W/\jS J d<=s/\jS J d*(q+TS a)<=T) /\
    aGD d P=apj a a.derivative^(jS J d)*Q:=by
  by_cases l:d<=W
  ·by_cases o:aGD d P=0
   ·refine⟨0,fun _=>⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
    ·intro k j _
     simp
    ·simp[contactDeriv]
    ·simp
    ·simp[wdeg]
    ·apply(ujW _ _ _).mpr
     intro k j i n
     simp at n
    ·simp
    ·simp[o]
   have x:contactDeriv (aGD d P)=0:=by
    rw[mba,f]
    ext k j
    simp[uto]
   have g:=(u97 _ _ _).mp cap
   obtain⟨Q,hQ,qi,qs,qw,sw,ss,qt,st,e⟩ :=
    lWz t r d J w W s q T m.le
     (u2e d P) o x ((mbd w P d).trans p)
     ((mbc P d).trans y) ((mbb q P d).trans v)
     (mmG (ajt a) J d W l b g)
   exact⟨Q,fun _=>⟨hQ,qi,qs,qw,qt,fun _=>⟨sw,ss,st⟩,e⟩⟩
  ·exact⟨0,fun h=>(l h).elim⟩
 choose Q props using c
 refine⟨Q,props,?_⟩
 rw[<-cQM P W b]
 apply Finset.sum_congr rfl
 intro d u
 exact(props d (Nat.lt_succ_iff.mp (Finset.mem_range.mp u))).2.2.2.2.2.2.symm
end
end ProximityPrize.SubmissionBinaryLower.LG
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucg
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucZ
open lY ucb
open utQ uwO
open BCHKSSubstitutionVanish Fa
open udD (G_val)
open ubx (A linePow udz uhQ)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def count (k:I->ℕ)(j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>k i=j).card
def duf{a b:I->K}{q:ℕ}(f:Model a b q):Prop:=
 3*f.WF-8*wY+1<2*(∑ i:I,kA.a2u (f.k i))
def iuI{a b:I->K}{q:ℕ}(f:Model a b q):Prop:=
 7*f.WF+2097152+8<8*(count f.k 2+2*count f.k 3)+23*wY
lemma aUN{a:Type*} [DecidableEq a](s:Finset a)(k:a->ℕ)
  (cap:∀ i,k i<=3)(p:ℕ->ℕ):
  (∑ i∈s,p (k i))=
   (s.filter fun i=>k i=0).card*p 0+(s.filter fun i=>k i=1).card*p 1+
   (s.filter fun i=>k i=2).card*p 2+(s.filter fun i=>k i=3).card*p 3:=by
 have split (i:a):p (k i)=(if k i=0 then p 0 else 0)+(if k i=1 then p 1 else 0)+
   (if k i=2 then p 2 else 0)+(if k i=3 then p 3 else 0):=by
  have v:=cap i
  have b:k i=0\/k i=1\/k i=2\/k i=3:=by omega
  rcases b with h|h|h|h<;>simp[h]
 simp only[split,Finset.sum_add_distrib]
 simp[Finset.sum_ite,nsmul_eq_mul]
private lemma u4N{a:Type*}(s:Finset a)(p q:a->Prop)
  [DecidablePred p] [DecidablePred q](h:∀ i,p i↔q i):
  (s.filter p).card=(s.filter q).card:=by
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter,h i]
lemma ueQ{b c:I->K}{q:ℕ}{f:Model b c q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)(a:∀ i,f.k i<=3):
  d.D.n0=count f.k 0/\d.D.n1=count f.k 1/\d.D.n2=count f.k 2/\d.D.n3=count f.k 3:=by
 have e (i:I):d.D.k i=f.k i:=congrFun d.orders i
 unfold kA.n0 kA.n1 kA.n2 kA.n3 count
 refine⟨u4N _ _ _ (fun i=>by rw[e i]),
  u4N _ _ _ (fun i=>by rw[e i]),u4N _ _ _ (fun i=>by rw[e i]),
  u4N _ _ _ (fun i=>by rw[e i];have h:=a i;omega)⟩
lemma u7M{b c:I->K}{q:ℕ}{f:Model b c q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)(a:∀ i,f.k i<=3):
  d.D.a3=d.D.n3:=by
 have g (i:I):d.D.k i<=3:=by rw[d.orders];exact a i
 unfold kA.a3 kA.n3
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact⟨And.right,fun h=>⟨d.forcedFits i (by have e:=g i;omega),h⟩⟩
lemma frg{c g:I->K}{q:ℕ}{f:Model c g q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)(a:∀ i,f.k i<=3)
  (m:ℕ->ℕ):
  (∑ i∈Az,m (f.k i))=d.D.a0*m 0+d.D.a1*m 1+d.D.a2*m 2+d.D.n3*m 3:=by
 have b (i:I):d.D.k i<=3:=by rw[d.orders];exact a i
 have p:=u7M d a
 have o:(d.D.Az.filter (fun i=>d.D.k i=3)).card=d.D.a3:=by
  unfold kA.a3
  exact u4N _ _ _ (fun i=>by have h:=b i;omega)
 have e:(∑ i∈Az,m (f.k i))=∑ i∈d.D.Az,m (d.D.k i):=
  congrArg₂ (fun(S:Finset I)(k:I->ℕ) => ∑ i∈S,m (k i)) d.fitSet.symm d.orders.symm
 have j:(d.D.Az.filter (fun i=>d.D.k i=0)).card=d.D.a0:=by
  unfold kA.a0
  exact u4N _ _ _ (fun _=>Iff.rfl)
 have l:(d.D.Az.filter (fun i=>d.D.k i=1)).card=d.D.a1:=by
  unfold kA.a1
  exact u4N _ _ _ (fun _=>Iff.rfl)
 have n:(d.D.Az.filter (fun i=>d.D.k i=2)).card=d.D.a2:=by
  unfold kA.a2
  exact u4N _ _ _ (fun _=>Iff.rfl)
 rw[e,aUN d.D.Az d.D.k b m,j,l,n,o,p]
lemma uAtR(k:I->ℕ)(cap:∀ i,k i<=3):
  (∑ i:I,kA.a2u (k i))=count k 2*2+count k 3*5:=by
 have h:=aUN (Finset.univ:Finset I) k cap kA.a2u
 have a:kA.a2u 0=0:=by decide
 have b:kA.a2u 1=0:=by decide
 have c:kA.a2u 2=2:=by decide
 have d:kA.a2u 3=5:=by decide
 simpa only[count,a,b,c,d,Nat.mul_zero,Nat.zero_add] using h
end ProximityPrize.SubmissionBinaryLower.ucg
namespace ProximityPrize.SubmissionBinaryLower.ujF
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucZ
open lY ucb
open utQ uwO
open udD (G_val)
open ubx (A uhQ)
open ucg (count aUN ueQ u7M frg uAtR duf iuI)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure aUK {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Prop where
 determinant:duf f
 GW:∀ {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az),
  (∀ i,d.D.k i<=3)->ubQ.upf d.D->ubQ.utS d.D
 plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<537681
 plane6408:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<537681
 middle38:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<=337685000+1053*count f.k 3
 short39:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=320796000+1197*count f.k 3
 short41b:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3
 wr72:1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=319678000+1200*count f.k 3
 highPeak72:1000*(f.WF-5242874)+1240*(2*count f.k 0+count f.k 1)<=320619000+1170*count f.k 3
 short63:1000*(f.WF-5242874)+1266*(2*count f.k 0+count f.k 1)<=319953000+1186*count f.k 3
 tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3
 height:(f.WF-5242874)+(count f.k 0+count f.k 1)<524288
def aJI{a b:I->K}{q:ℕ}(f:Model a b q):Prop:=
 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<337685001+1053*count f.k 3
end ProximityPrize.SubmissionBinaryLower.ujF
namespace ProximityPrize.SubmissionBinaryLower.uqb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubi ubw NQ ucZ ucK
open ukA (uep)
open uzp Ew ucb
open Fa
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
noncomputable def dDH (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(k j a:ℕ):
 K[X]:=((ad8 (F.coeff k) x y).coeff j).coeff a
lemma mml(F:ContactPoly (Polynomial K))(x:K)(y:K[X])(q H k j a:ℕ)
  (m:mixed q F<=H)(o:y.natDegree<=q):
  (dDH F x y k j a).natDegree<=H:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n t
 by_contra s
 have c:ufW.ah1 0 q 1 H (F.coeff k):=by
  intro a b l h
  let p:=((F.coeff k).coeff b).coeff a
  have g:p.coeff l≠0:=h
  have r:=le_natDegree_of_ne_zero g
  have f:=(ujW q H F).mp m k b a (fun e:p=0=>g (by rw[e,coeff_zero]))
  change p.natDegree+q*(b+k)<=H at f
  simp only[zero_mul,zero_add,one_mul]
  rw[Nat.mul_add] at f
  omega
 have d:=ut7.uw4 (F.coeff k) x y q H c o a j n s
 simp only[zero_mul,zero_add,one_mul] at d
 omega
end ProximityPrize.SubmissionBinaryLower.uqb
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial lY lY.kA Fl
open Hv VE ujA ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5200
set_option maxHeartbeats 2000000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
def ufX(k:ℕ):ℤ:=if 2<=k then 3 else if 1<=k then 1 else 0
def uz6(k:ℕ):ℕ:=if 2<=k then 4 else if 1<=k then 2 else 0
def uhx(k:ℕ):ℤ:=if 2<=k then 5 else if 1<=k then 1 else 0
def uqe(k:ℕ):ℤ:=if 2<=k then 0 else if 1<=k then 11 else 13
def u91(u a b c:ℤ):Prop:=
 (u=a/\a< b/\a< c)\/(u=b/\b< a/\b< c)\/(u=c/\c< a/\c< b)
structure aOI (k:ℕ)(a H ρ τ yₙ θ γ m:ℤ):Prop where
 leading_nonnegative:0<=a
 middle_lower:-1<=H
 middle_high:2<=k->0<=H
 numerator_order:0<=τ
 source_order:yₙ=(if 0<τ then 1 else 0)
 wronskian_nonnegative:0<=θ
 wronskian_order:2*θ=a+H-yₙ+8*τ
 determinant_order:γ=a+2*ρ
 determinant_regular_high:1<=k->0<=γ
 determinant_low:-1<=γ
 plane_pole:0<=m->m<=2*γ+2-ufX k
 signed_plane_contact:min ((m+ufX k+1)/2) (θ-m)<=1+γ
 middle_wronskian_contact:5*m+uhx k<=2*θ
 leading_parity:a-m<0->(a-m)%2=0
 middle_parity:1+H-m<0->(1+H-m)%2=0
 middle_high_odd_contact:2<=k->(1+H-m)%2=1->2<=H-m
 unique_minimum_contact:∀ u,
  u91 u (a-4*m) (1+H-2*m) (a+3+yₙ+4*ρ-8*τ) ->
   ufX k<=u/\((u-m)%2=1->(uz6 k:ℤ)<=u-m-1)
 off_numerator_pole:τ=0->ρ<0->20*(-ρ)<=7*a+uqe k
lemma aOI.ibb{a H ρ τ b θ γ m:ℤ}
  (B:aOI 0 a H ρ τ b θ γ m):aOI 0 a H ρ τ b θ γ (max 0 m):=by
 by_cases f:0<=m
 ·simpa only[max_eq_right f] using B
 rw[max_eq_left (by omega:m<=0)]
 have e:=B.leading_nonnegative
 have h:=B.middle_lower
 have g:=B.determinant_low
 have k:=B.wronskian_nonnegative
 have c:0<=a+3+b+4*ρ-8*τ:=by
  by_contra! j
  have n:=(B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num[ufX] at n
  omega
 refine⟨e,h,B.middle_high,B.numerator_order,B.source_order,k,B.wronskian_order,B.determinant_order,
  B.determinant_regular_high,g,?_,?_,?_,?_,?_,?_,?_,B.off_numerator_pole⟩
 ·norm_num[ufX]<;>omega
 ·norm_num[ufX]<;>omega
 ·norm_num[uhx]<;>omega
 ·omega
 ·omega
 ·omega
 ·intro u d
  unfold u91 at d
  simp[ufX,uz6] at d ⊢
  omega
lemma aOI.iaR{a H ρ τ e θ γ m:ℤ}
  (B:aOI 0 a H ρ τ e θ γ m)(b:0<τ)
  (d:cqV a H ρ τ m 0):cqV a H ρ τ (max 0 m) 0:=by
 by_cases g:0<=m
 ·simpa only[max_eq_right g] using d
 rw[max_eq_left (by omega:m<=0)]
 have f:=B.leading_nonnegative
 have j:=B.middle_lower
 have y:=B.source_order
 rw[if_pos b] at y
 have c:0<=a+4+4*ρ-8*τ:=by
  by_contra! h
  have t:=(B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num[ufX] at t
  omega
 rcases lt_trichotomy (-ρ) (1-2*τ) with n | k | l
 ·refine⟨a,Or.inl ⟨by omega,by omega⟩,Or.inl ⟨f,by omega⟩⟩
 ·refine⟨a+4+4*ρ-8*τ,Or.inr (Or.inr ⟨by omega,le_rfl,by omega⟩),Or.inl ⟨c,by omega⟩⟩
 ·refine⟨a+4+4*ρ-8*τ,Or.inr (Or.inl ⟨by omega,rfl⟩),Or.inl ⟨c,by omega⟩⟩
lemma aOI.caK{k:ℕ}{a H ρ τ b θ γ m:ℤ}
  (B:aOI k a H ρ τ b θ γ m):
  a-4*m<=a+3+b+4*ρ-8*τ\/1+H-2*m<=a+3+b+4*ρ-8*τ \/
   ufX k<=a+3+b+4*ρ-8*τ:=by
 by_contra! c
 have h:=(B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,c.1,c.2.1⟩))).1
 omega
private lemma lvA(k:ℕ)(a H ρ τ c θ γ m p:ℤ)
  (u:0<=a)(t:-1<=H)(g:2<=k->0<=H)(τn:0<=τ)
  (yn:c=(if 0<τ then 1 else 0))(n:γ=a+2*ρ)
  (j:m+ufX k<=2*p)
  (l:5*m+uhx k<=2*θ)
  (s:min (θ-m) p<=1+γ)
  (f:a+3+c+4*ρ-8*τ< a-4*m->a+3+c+4*ρ-8*τ<1+H-2*m ->
   ufX k<=a+3+c+4*ρ-8*τ):
  (1<=k->0<=γ)/\-1<=γ/\(0<=m->m<=2*γ+2-ufX k):=by
 have e:ufX k<=uhx k:=by
  simp only[ufX,uhx]
  split_ifs<;>omega
 have b (hm:0<=m):m<=2*γ+2-ufX k:=by omega
 have d (hm:m<0):ufX k<=a+3+c+4*ρ-8*τ:=by
  have v:ufX k<=a-4*m:=by
   unfold ufX
   split_ifs<;>omega
  have w:ufX k<=1+H-2*m:=by
   unfold ufX
   split_ifs with o r
   ·have:=g o
    omega
   ·omega
   ·omega
  by_contra! q
  have:=f (by omega) (by omega)
  omega
 refine⟨?_,?_,b⟩
 ·intro x
  by_cases hm:0<=m
  ·have h:=b hm
   unfold ufX at h
   split_ifs at h<;>omega
  ·have h:=d (by omega)
   unfold ufX at h
   split_ifs at h<;>split_ifs at yn<;>omega
 ·by_cases hm:0<=m
  ·have h:=b hm
   unfold ufX at h
   split_ifs at h<;>omega
  ·have h:=d (by omega)
   unfold ufX at h
   split_ifs at h<;>split_ifs at yn<;>omega
lemma l5g{D:kA}{S:pX D}
  {p q r:K[X]}(B:alJ S p q r)(i:I)(wp:D.k i<=4)
  (bn:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i
  ∃ liftY:K[X],liftY.derivative=0/\(X-C x)^8∣liftY-C (D.y i) /\
   Ec S+ji liftY≠0 /\
   aOI (D.k i) ((D.gj 2).rootMultiplicity x) (ord x (ji (D.gj 1)/ji jF))
    (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x) (q.rootMultiplicity x)
    (ord x B.rootK) (-ord x (Ec S+ji liftY)) /\
   (0< B.d.rootMultiplicity x ->
    cqV ((D.gj 2).rootMultiplicity x) (ord x (ji (D.gj 1)/ji jF))
     (ord x B.R) (B.d.rootMultiplicity x) (-ord x (Ec S+ji liftY)) (ufX (D.k i))):=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let M:=jF
 let k:=D.k i
 let δ:=S.p.comp (X^2)
 have g (P:K[X])(hn:P≠0):ji P≠0:=
  fun y=>hn ((IsFractionRing.injective K[X] E) (by simpa using y))
 have an:=D.GV
 have md:=ue4.1
 have lc:=ue4.2.1
 have wG:M.derivative≠0:=by rw[md];exact C_ne_zero.mpr lc
 have mn:M≠0:=fun y=>wG (by rw[y,derivative_zero])
 have ws:M.rootMultiplicity x=1:=by
  have h:=(rootMultiplicity_pos mn).mpr (ujw i)
  have u:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero M x wG
  rw[md,rootMultiplicity_C] at u
  change 0< M.rootMultiplicity x at h
  omega
 have wt:ord x (ji M)=1:=by rw[ord_algebraMap,ws,Nat.cast_one]
 let v:=Ec S
 obtain⟨liftY,flat,jets,Ve,he,pne,rne⟩:=eeH x (D.y i)
  (ji a) (ji b) (ji c) (ji p) (ji q) (ji r) v (g _ an) (g _ qn)
 let V:=v+ji liftY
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
 have hn:h≠0:=fun y=>he (by simpa only[hf,map_add,map_mul,map_pow,map_zero] using congrArg ji y)
 have pn:P≠0:=fun y=>pne (by simpa only[P,map_add,map_mul,map_zero] using congrArg ji y)
 have rn:rr≠0:=fun y=>rne (by simpa only[rr,map_add,map_mul,map_pow,map_zero] using congrArg ji y)
 have dn:δ≠0:=fun y=>S.hp ((uhb _).mp y)
 have Vq:V=ji U/ji δ:=by
  have:=g _ dn
  unfold V U v Ec
  simp only[map_add,map_mul]
  change ji S.R/ji δ+ji liftY=_
  field_simp
 have un:U≠0:=fun y=>Ve (by change V=0;rw[Vq,y,map_zero,zero_div])
 obtain⟨cp,cr⟩:=fuc S i wp p q r liftY flat jets un p2 q2 r2 pn rn
 let m:= -ord x V
 let O:=(a.rootMultiplicity x:ℤ)
 let H:=ord x (ji b/ji M)
 let ρ:=ord x B.R
 let τ:=(B.d.rootMultiplicity x:ℤ)
 let l:=(B.source.rootMultiplicity x:ℤ)
 let θ:=(q.rootMultiplicity x:ℤ)
 let γ:=ord x B.rootK
 have o:H=(b.rootMultiplicity x:ℤ)-1:=by
  unfold H
  rw[uo4 x bn mn,ws,Nat.cast_one]
 have hC:=(le_rootMultiplicity_iff hn).mpr (djb i wp liftY jets)
 have hB:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
 change 2*k-1<=h.rootMultiplicity x at hC
 change 2*k-3<=b.rootMultiplicity x at hB
 have wm:2<=k->0<=H:=by rw[o];clear*-hB;omega
 have c0:ufX k<=(h.rootMultiplicity x:ℤ):=by
  unfold ufX
  clear*-hC;split_ifs<;>omega
 have wy:ji rr=ji q*V^2:=by
  simp only[rr,V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[B.centre]
  dsimp only[v]
  ring
 have wH:=congrArg (ord x) wy
 rw[ord_algebraMap,sC _ (g _ qn) (pow_ne_zero 2 Ve),tI _ Ve,ord_algebraMap] at wH
 have wM:(rr.rootMultiplicity x:ℤ)=θ-2*m:=by
  rw[wH]
  dsimp only[θ,m]
  ring
 have F:m+ufX k<=2*(P.rootMultiplicity x:ℤ):=by
  change min (O+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-4))<=
   2*(P.rootMultiplicity x:ℤ)+ord x V at cp
  dsimp only[m]
  unfold ufX
  clear*-cp hC;split_ifs<;>omega
 have A:5*m+uhx k<=2*θ:=by
  change min ((b.rootMultiplicity x:ℤ)+2*(k:ℤ)) ((h.rootMultiplicity x:ℤ)+max 0 (2*(k:ℤ)-2))<=
   2*(rr.rootMultiplicity x:ℤ)+ord x V at cr
  rw[wM] at cr
  dsimp only[m] at cr ⊢
  unfold uhx
  clear*-cr hC hB;split_ifs<;>omega
 have wa:(ji P)^2+ji q*ji rr=(ji M)^2*B.rootK^2:=by
  simp only[P,rr,map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
  linear_combination B.determinant+CharTwo.two_eq_zero (R:=E)*(ji q)^2*(ji liftY)^2
 have wB:ji q*V+ji P=ji M*B.rootK:=by
  rw[wy] at wa
  have eq:(ji q*V+ji P)^2=(ji M*B.rootK)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   linear_combination wa
  exact(sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun z=>z.trans (CharTwo.neg_eq _))
 have wV:=(u44 x (mul_ne_zero (g _ qn) Ve) (g _ pn)
  (mul_ne_zero (g _ mn) B.rootK_ne) wB).1
 rw[sC _ (g _ qn) Ve,sC _ (g _ mn) B.rootK_ne,wt,ord_algebraMap,ord_algebraMap] at wV
 have wJ:min (θ-m) (P.rootMultiplicity x:ℤ)<=1+γ:=by
  dsimp only[θ,m,γ]
  clear*-wV;omega
 obtain⟨gc,gc4,rootForm⟩:=B.rootK_form
 have wv:gc≠0:=fun z=>lc (by rw[<- gc4,z,zero_pow (by decide)])
 have wi:γ=O+2*ρ:=by
  unfold γ
  rw[rootForm,sC _ (g _ an) (pow_ne_zero 2 (mul_ne_zero (g _ (C_ne_zero.mpr wv)) B.am0)),
   tI _ (mul_ne_zero (g _ (C_ne_zero.mpr wv)) B.am0),
   sC _ (g _ (C_ne_zero.mpr wv)) B.am0,ord_algebraMap,ord_algebraMap,rootMultiplicity_C]
  simp only[O,a,ρ,Nat.cast_zero,Nat.cast_ofNat,zero_add]
 have wq:l=(if 0<τ then 1 else 0):=by
  have cl:=dhA M B.d B.e B.source (jF.coeff 1) lc B.coprime
   B.source_form B.source_derivative x
  by_cases hd:B.d.eval x=0
  ·have wZ:=(rootMultiplicity_pos B.d_ne).mpr hd
   have v:=((cl.1 hd).2.2 (ujw i))
   have wU:0<τ:=by
    change (0:ℤ)<(B.d.rootMultiplicity x:ℤ)
    exact_mod_cast wZ
   have wX:l=1:=by change ((B.source.rootMultiplicity x):ℤ)=1;rw[v,Nat.cast_one]
   rw[wX,if_pos wU]
  ·have ev:B.source.eval x≠0:=by
    rw[B.source_form,eval_add,eval_mul,eval_pow,eval_pow,ujw i,zero_mul,zero_add]
    exact pow_ne_zero 8 hd
   have t0:τ=0:=by change ((B.d.rootMultiplicity x):ℤ)=0;rw[rootMultiplicity_eq_zero hd,Nat.cast_zero]
   have wW:l=0:=by change ((B.source.rootMultiplicity x):ℤ)=0;rw[rootMultiplicity_eq_zero ev,Nat.cast_zero]
   rw[wW,if_neg (by clear*-t0;omega)]
 have T:B.source≠0:=by
  intro z
  have d:=B.source_derivative
  rw[z,derivative_zero] at d
  exact mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero 8 B.e_ne) d.symm
 let wh:=Hj (St D)/(ji B.e)^4
 have wn:wh≠0:=div_ne_zero B.odd_ne (pow_ne_zero 4 (g _ B.e_ne))
 have j:=congrArg (ord x) B.wronskian_form
 change ord x (ji q)=ord x (wh*(ji B.d)^4) at j
 rw[sC _ wn (pow_ne_zero 4 (g _ B.d_ne)),tI _ (g _ B.d_ne),ord_algebraMap,ord_algebraMap] at j
 have fb:St D=ji a*(ji b/ji M):=by
  unfold St a b M
  rw[map_mul,mul_div_assoc]
 have ff:=congrArg (ord x) B.coefficient_form
 change ord x (ji (C (jF.coeff 1))*St D)=ord x (wh^2*ji B.source) at ff
 rw[fb,sC _ (g _ (C_ne_zero.mpr lc)) (mul_ne_zero (g _ an) (div_ne_zero (g _ bn) (g _ mn))),
  sC _ (g _ an) (div_ne_zero (g _ bn) (g _ mn)),sC _ (pow_ne_zero 2 wn) (g _ T),
  tI _ wn,ord_algebraMap,rootMultiplicity_C,ord_algebraMap,ord_algebraMap] at ff
 have W:2*θ=O+H-l+8*τ:=by
  norm_num only[Nat.cast_ofNat] at j ff
  change θ=ord x wh+4*τ at j
  change 0+(O+H)=2*ord x wh+l at ff
  clear*-ff j;omega
 let s:=ji a*V^4
 let t:=ji b*V^2
 let G:=ji a*(ji M)^3*ji B.source*B.R^4/(ji B.d)^8
 have wj:s≠0:=mul_ne_zero (g _ an) (pow_ne_zero 4 Ve)
 have wk:t≠0:=mul_ne_zero (g _ bn) (pow_ne_zero 2 Ve)
 have wl:G≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (g _ an)
  (pow_ne_zero 3 (g _ mn))) (g _ T)) (pow_ne_zero 4 B.am0)) (pow_ne_zero 8 (g _ B.d_ne))
 have wE:ji h=s+t+G:=by
  simp only[hf,map_add,map_mul,map_pow]
  rw[B.quartic_value]
  unfold s t G
  rw[show V^4=v^4+(ji liftY)^4 from add_pow_char_pow v (ji liftY) 2 2,
   show V^2=v^2+(ji liftY)^2 from add_pow_char v (ji liftY) 2]
  dsimp only[a,b,M,v]
  ring
 have wN:ord x s=O-4*m:=by
  unfold s
  rw[sC _ (g _ an) (pow_ne_zero 4 Ve),tI _ Ve,ord_algebraMap]
  dsimp only[O,m]
  ring
 have wO:ord x t=1+H-2*m:=by
  unfold t
  rw[sC _ (g _ bn) (pow_ne_zero 2 Ve),tI _ Ve,ord_algebraMap,o]
  dsimp only[m]
  ring
 have wz:ord x G=O+3+l+4*ρ-8*τ:=by
  unfold G
  rw[Xq _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (g _ an) (pow_ne_zero 3 (g _ mn)))
   (g _ T)) (pow_ne_zero 4 B.am0)) (pow_ne_zero 8 (g _ B.d_ne)),
   sC _ (mul_ne_zero (mul_ne_zero (g _ an) (pow_ne_zero 3 (g _ mn))) (g _ T))
    (pow_ne_zero 4 B.am0),sC _ (mul_ne_zero (g _ an) (pow_ne_zero 3 (g _ mn))) (g _ T),
   sC _ (g _ an) (pow_ne_zero 3 (g _ mn)),tI _ (g _ mn),tI _ B.am0,tI _ (g _ B.d_ne),
   wt,ord_algebraMap,ord_algebraMap,ord_algebraMap]
  dsimp only[O,l,ρ,τ]
  ring
 have wC (u:ℤ)(wC:u91 u (O-4*m) (1+H-2*m) (O+3+l+4*ρ-8*τ)):
   ord x (ji h)=u:=by
  rw[<- wN,<- wO,<- wz] at wC
  rcases wC with ⟨rfl,wf,wg⟩|⟨rfl,wf,wg⟩|⟨rfl,wf,wg⟩
  ·rw[wE,u2Z x wj wk wl wf wg]
  ·rw[wE,add_comm s t,u2Z x wk wj wl wf wg]
  ·rw[wE,show s+t+G=G+s+t by ring,u2Z x wl wj wk wf wg]
 have wd (P:K[X])(Pn:P≠0)(n:ℕ)(divides:(X-C x)^n*δ∣(P*U).derivative)
   (odd:(ord x (ji P*V))%2=1):(n:ℤ)<=ord x (ji P*V)-1:=by
  have wK:=uq2 x (mul_ne_zero (g _ Pn) Ve) odd
  have f:ji P*V=ji (P*U)/ji δ:=by rw[Vq,map_mul,mul_div_assoc]
  rw[f] at wK ⊢
  have cb:=u8Q x (P*U) δ dn (uif _) n divides
  exact cb.elim (fun z=>(wK.1 z).elim) (fun le=>by rw[wK.2] at le;exact le)
 obtain⟨dc,db,da⟩:=u0q S i wp liftY flat jets
 have wu (u:ℤ)(least:u91 u (O-4*m) (1+H-2*m) (O+3+l+4*ρ-8*τ)):
   ufX k<=u/\((u-m)%2=1->(uz6 k:ℤ)<=u-m-1):=by
  have mu:=wC u least
  refine⟨by rw[ord_algebraMap] at mu;clear*-mu c0;omega,?_⟩
  intro odd
  have wI:=sC x (g _ hn) Ve
  rw[mu] at wI
  have wx:ord x (ji h*V)=u-m:=by
   rw[wI]
   dsimp only[m]
   ring
  have wY:uz6 k<=2*k:=by unfold uz6;split_ifs<;>omega
  have cb:=wd h hn (uz6 k) ((mul_dvd_mul_right (pow_dvd_pow _ wY) δ).trans dc)
   (by rw[wx];exact odd)
  rw[wx] at cb
  exact cb
 have we:ord x (ji a*V)=O-m:=by
  rw[sC x (g _ an) Ve,ord_algebraMap]
  dsimp only[O,m]
  ring
 have w:ord x (ji b*V)=1+H-m:=by
  rw[sC x (g _ bn) Ve,ord_algebraMap,o]
  dsimp only[m]
  ring
 have ap:O-m<0->(O-m)%2=0:=by
  intro lt
  by_contra! wc
  have odd:(O-m)%2=1:=by clear*-wc;omega
  have h:=wd a an (2*k-4) da (by rw[we];exact odd)
  rw[we] at h
  clear*-h lt;omega
 have bp:1+H-m<0->(1+H-m)%2=0:=by
  intro lt
  by_contra! wc
  have odd:(1+H-m)%2=1:=by clear*-wc;omega
  have h:=wd b bn (2*k-2) db (by rw[w];exact odd)
  rw[w] at h
  clear*-h lt;omega
 have bh:2<=k->(1+H-m)%2=1->2<=H-m:=by
  intro hi odd
  have h:=wd b bn (2*k-2) db (by rw[w];exact odd)
  rw[w] at h
  clear*-h hi;omega
 have Q:0<=O:=Int.natCast_nonneg _
 have τNon:0<=τ:=Int.natCast_nonneg _
 have θNon:0<=θ:=Int.natCast_nonneg _
 have wA:-1<=H:=by rw[o];omega
 have wb:=lvA k O H ρ τ l θ γ m (P.rootMultiplicity x)
  Q wA wm τNon wq wi F A wJ
  (fun wR wS=>(wu _ (Or.inr (Or.inr ⟨rfl,wR,wS⟩))).1)
 have wD:min ((m+ufX k+1)/2) (θ-m)<=1+γ:=by clear*-wJ F;omega
 have source:ji B.source=ji M*(ji B.e)^8+(ji B.d)^8:=by
  simpa only[M,map_add,map_mul,map_pow] using congrArg ji B.source_form
 have wF:ji h=ji a*V^4+ji b*V^2+
   ji a*(ji M)^3*(ji M*(ji B.e)^8+(ji B.d)^8)*B.R^4/(ji B.d)^8:=by
  simpa only[s,t,G,source] using wE
 have co:ufX k<=ord x (ji h):=by rw[ord_algebraMap];exact c0
 have ww (order0:τ=0)(OY:ρ<0):20*(-ρ)<=7*O+uqe k:=by
  have yo:l=0:=by simp[wq,order0]
  have wr:5*(-ord x V)+uhx k<=ord x (ji a)+ord x (ji b)-1:=by
   rw[ord_algebraMap,ord_algebraMap]
   change 5*m+uhx k<=O+(b.rootMultiplicity x:ℤ)-1
   clear*-o yo A W order0;omega
  have N:=fmu x (ji a) (ji b) (ji h) V
   (ji M) (ji B.d) (ji B.e) B.R (ufX k) (uhx k)
   (g _ an) (g _ bn) Ve (g _ mn) (g _ B.d_ne) B.am0 wt co wF wr
  rw[ord_algebraMap,ord_algebraMap] at N
  change 4*(-ρ)+ufX k-3<=O \/
   20*(-ρ)<=7*O-3*((b.rootMultiplicity x:ℤ)-1)+10-2*uhx k at N
  rw[<- o] at N
  unfold ufX uhx at N
  unfold uqe
  split_ifs at N ⊢ with wQ w0
  ·have:=wm wQ
   clear*-this Q OY N;omega
  ·clear*-wA Q OY N;omega
  ·clear*-wA Q OY N;omega
 have wo (positive:0< B.d.rootMultiplicity x):cqV O H ρ τ m (ufX k):=by
  have wT:=(rootMultiplicity_pos B.d_ne).mp positive
  have cl:=dhA M B.d B.e B.source (jF.coeff 1) lc B.coprime
   B.source_form B.source_derivative x
  have wL:ord x (ji B.e)=0:=by
   rw[ord_algebraMap,rootMultiplicity_eq_zero (cl.1 wT).1,Nat.cast_zero]
  have wP:0< ord x (ji B.d):=by rw[ord_algebraMap];exact_mod_cast positive
  have e:=liW x (ji a) (ji b) (ji h) V (ji M)
   (ji B.d) (ji B.e) B.R (ufX k) (g _ an) (g _ bn) Ve (g _ mn)
   (g _ B.d_ne) (g _ B.e_ne) B.am0 wt wL wP co wF
  rw[ord_algebraMap,ord_algebraMap,ord_algebraMap,<-o] at e
  exact e
 exact⟨liftY,flat,jets,Ve,⟨Q,wA,wm,τNon,
  wq,θNon,W,wi,wb.1,wb.2.1,wb.2.2,wD,A,ap,bp,bh,wu,ww⟩,wo⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma hTM(x:F)(A B C u:E)
  (c:A≠0)(d:B≠0)(f:C≠0)(b:u=A+B+C)(g:ord x C< ord x u):
  ord x B<=ord x C\/ord x A=ord x C:=by
 by_cases h:ord x B<=ord x C
 ·exact Or.inl h
 right
 by_contra! j
 rcases lt_or_gt_of_ne j with a|a
 ·have e:=u2Z x c d f (by omega) a
  rw[<-b] at e
  omega
 ·have e:=u2Z x f c d a (by omega)
  rw[show C+A+B=A+B+C by ring,<-b] at e
  omega
lemma mg9(x:F)(a b c v M R lam:E)(γ θ:ℤ)
  (j:a≠0)(C:b≠0)(q:M≠0)(m:R≠0)(S:lam≠0)
  (N:ord x M=0)(U:ord x lam=0)(V:rationalDerivative M=lam)
  (r:0<=ord x a)(s:0<=ord x b)(t:0<=ord x c)(i:0<=γ)
  (D:γ=ord x a+2*ord x R)(y:2*θ=ord x a+ord x b)
  (d:v≠0->5*(-ord x v)<=2*θ)
  (f:c=a*v^4+b*v^2+a*M^3*R^4):3*ord x a<=10*γ:=by
 let P:=a*M^3*R^4
 have W:P≠0:=mul_ne_zero (mul_ne_zero j (pow_ne_zero 3 q)) (pow_ne_zero 4 m)
 have G:ord x P=2*γ-ord x a:=by
  unfold P
  rw[sC _ (mul_ne_zero j (pow_ne_zero 3 q)) (pow_ne_zero 4 m),
   sC _ j (pow_ne_zero 3 q),tI _ q,tI _ m,N]
  omega
 by_cases u:ord x a<=2*γ
 ·omega
 have p:ord x P< ord x c:=by rw[G];omega
 have k:v≠0:=by
  intro z
  have e:c=P:=by rw[f,z];simp[P]
  rw[e] at p
  omega
 let A:=a*v^4
 let B:=b*v^2
 have n:ord x A=ord x a+4*ord x v:=by
  unfold A
  rw[sC _ j (pow_ne_zero 4 k),tI _ k]
  ring
 have g:ord x B=ord x b+2*ord x v:=by
  unfold B
  rw[sC _ C (pow_ne_zero 2 k),tI _ k]
  ring
 have O:=d k
 rcases hTM x A B P c (mul_ne_zero j (pow_ne_zero 4 k))
  (mul_ne_zero C (pow_ne_zero 2 k)) W f p with h|h
 ·rw[g,G] at h
  omega
 rw[n,G] at h
 by_cases w:-ord x v<=γ
 ·omega
 have vr:ord x R=ord x v:=by omega
 let l:=(v/R)^4+M^3
 obtain⟨zn,zo⟩:=hJW x (v/R) M lam q S N U V
 change l≠0 at zn
 change ord x l<=1 at zo
 have o:c=a*R^4*l+B:=by
  rw[f]
  unfold l B
  field_simp
  ring
 have H:ord x (a*R^4*l)=ord x a+4*ord x R+ord x l:=by
  rw[sC _ (mul_ne_zero j (pow_ne_zero 4 m)) zn,sC _ j (pow_ne_zero 4 m),tI _ m]
  ring
 have T:ord x (a*R^4*l)< ord x B:=by rw[H,g];omega
 have Q:=(uiJ x (mul_ne_zero (mul_ne_zero j (pow_ne_zero 4 m)) zn)
  (mul_ne_zero C (pow_ne_zero 2 k)) T).2
 rw[<-o,H] at Q
 omega
def usR(k:ℕ):ℤ:=if 2<=k then 0 else if 1<=k then 9 else 13
private lemma mha(k:ℕ)(a H ρ γ θ m:ℤ)
  (s:0<=a)(r:-1<=H)(g:2<=k->0<=H)(γlow:-1<=γ)(γhi:1<=k->0<=γ)
  (h:γ=a+2*ρ)(f:2*θ=a+H)
  (l:5*m+uhx k<=2*θ)(d:H=-1->0<=m->m%2=0)
  (b:3+2*γ-a< ufX k->1+H-2*m<=3+2*γ-a):
  3*a<=10*γ+usR k:=by
 by_cases e:2<=k
 ·have t:=g e
  have o:=γhi (by omega)
  simp only[ufX,uhx,usR,if_pos e] at l b ⊢
  by_cases n:a<=2*γ
  ·omega
  have c:=b (by omega)
  by_cases u:0<=m<;>omega
 by_cases j:1<=k
 ·have o:=γhi j
  simp only[ufX,uhx,usR,if_neg e,if_pos j] at l b ⊢
  by_cases n:a<=2*γ+2
  ·omega
  have c:=b (by omega)
  have q:0<=m:=by omega
  by_cases p:H=-1
  ·have v:=d p q
   omega
  ·omega
 simp only[ufX,uhx,usR,if_neg e,if_neg j] at l b ⊢
 by_cases n:a<=2*γ+3
 ·omega
 have c:=b (by omega)
 omega
lemma mhb(x:F)(k:ℕ)(a b c V M R:E)(γ θ:ℤ)
  (p:a≠0)(z:b≠0)(m:V≠0)(u:M≠0)(y:R≠0)
  (D:ord x M=1)(f:0<=ord x a)(s:0<=ord x b)
  (j:2<=k->1<=ord x b)(γlow:-1<=γ)(γhi:1<=k->0<=γ)
  (g:γ=ord x a+2*ord x R)(v:2*θ=ord x a+ord x b-1)
  (q:ufX k<=ord x c)
  (G:5*(-ord x V)+uhx k<=2*θ)
  (t:ord x b=0->0<=-ord x V->(-ord x V)%2=0)
  (r:c=a*V^4+b*V^2+a*M^3*R^4):3*ord x a<=10*γ+usR k:=by
 let A:=a*V^4
 let B:=b*V^2
 let C:=a*M^3*R^4
 have n:ord x A=ord x a+4*ord x V:=by
  unfold A
  rw[sC _ p (pow_ne_zero 4 m),tI _ m]
  ring
 have o:ord x B=ord x b+2*ord x V:=by
  unfold B
  rw[sC _ z (pow_ne_zero 2 m),tI _ m]
  ring
 have d:ord x C=3+2*γ-ord x a:=by
  unfold C
  rw[sC _ (mul_ne_zero p (pow_ne_zero 3 u)) (pow_ne_zero 4 y),
   sC _ p (pow_ne_zero 3 u),tI _ u,tI _ y,D]
  omega
 have l (h:3+2*γ-ord x a< ufX k):
   1+(ord x b-1)-2*(-ord x V)<=3+2*γ-ord x a:=by
  have w:ord x C< ord x c:=by rw[d];omega
  rcases hTM x A B C c (mul_ne_zero p (pow_ne_zero 4 m))
   (mul_ne_zero z (pow_ne_zero 2 m))
   (mul_ne_zero (mul_ne_zero p (pow_ne_zero 3 u)) (pow_ne_zero 4 y)) r w with e|e
  ·rw[o,d] at e
   omega
  ·rw[n,d] at e
   omega
 exact mha k (ord x a) (ord x b-1) (ord x R) γ θ (-ord x V)
  f (by omega) (fun h=>by have:=j h;omega) γlow γhi g (by omega)
  G (fun h=>t (by omega)) l
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial lY lY.kA
open Fl Hv VE ujA ubl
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
local notation (priority:=high) "X" => Polynomial.X
private lemma fs5:jF≠0:=fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega
private lemma l1l(i:I):jF.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain⟨line,mu,_⟩:=ue4
 have a:jF.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero jF (BinaryIRSProfile.domain i) a
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos fs5).mpr (ujw i)
 omega
private lemma umk(f:K[X])(a:f≠0):ji f≠0:=fun z =>
 a ((IsFractionRing.injective K[X] E) (by simpa using z))
private lemma dje{D:kA}{S:pX D}{p q r:K[X]}
  (data:aWz S p q r)(A:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)(i:I)(wb:D.k i<=3)
  (l:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  let x:=BinaryIRSProfile.domain i
  3*((D.gj 2).rootMultiplicity x:ℤ) <=
   10*ord x data.rootK+usR (D.k i)-(if D.k i=3 then 27 else 0):=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let v:=Ec S
 let γ:=ord x data.rootK
 let ρ:=ord x data.R
 let α:=(a.rootMultiplicity x:ℤ)
 have t:a≠0:=D.GV
 have M:=umk _ fs5
 have u:=umk _ (C_ne_zero.mpr ue4.2.1)
 have O:ord x (ji jF)=1:=by rw[ord_algebraMap,l1l i,Nat.cast_one]
 obtain⟨g,g4,kForm⟩:=data.root_form
 have gn:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
 have n:=umk _ (C_ne_zero.mpr gn)
 have o:γ=α+2*ρ:=by
  unfold γ
  rw[kForm,sC _ (umk _ t) (pow_ne_zero 2 (mul_ne_zero n data.am0)),
   tI _ (mul_ne_zero n data.am0),sC _ n data.am0,ord_algebraMap,ord_algebraMap,
   rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
 have s:=congrArg (ord x) data.resultant_eq
 rw[sC _ (mul_ne_zero (umk _ D.aQX) (umk _ t)) u,
  sC _ (umk _ D.aQX) (umk _ t),sC _
  (pow_ne_zero 11 M) (pow_ne_zero 10 data.rootK_ne),tI _ M,tI _ data.rootK_ne,O,
  ord_algebraMap,ord_algebraMap,ord_algebraMap,rootMultiplicity_C] at s
 norm_num only[Nat.cast_ofNat,Nat.cast_zero,add_zero,mul_one] at s
 change (D.ResY.rootMultiplicity x:ℤ)+α=11+10*γ at s
 have d:=(le_rootMultiplicity_iff D.aQX).mpr (D.fuQ i)
 change u05 (D.k i)<=D.ResY.rootMultiplicity x at d
 have m:-1<=γ:=by unfold α at s;omega
 have j (hi:1<=D.k i):0<=γ:=by
  unfold u05 at d
  split_ifs at d<;>(dsimp only[α] at s o;omega)
 by_cases f:D.k i=3
 ·have a1:=(u2c i f l).2.2.2
  change a.rootMultiplicity x=1 at a1
  have a':α=1:=by unfold α;rw[a1,Nat.cast_one]
  rw[f] at d
  change 29<=D.ResY.rootMultiplicity x at d
  change 3*α<=10*γ+usR (D.k i)-(if D.k i=3 then 27 else 0)
  rw[f]
  norm_num[usR]
  omega
 suffices h:3*α<=10*γ+usR (D.k i) by
  simpa only[if_neg f,sub_zero] using h
 obtain⟨liftY,flat,jets,Vn,Cn,Pn,Rn⟩:=eeH x (D.y i)
  (ji a) (ji b) (ji c) (ji p) (ji q) (ji r) v
  (umk _ t) (umk _ qn)
 let V:=v+ji liftY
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
 have hn:h≠0:=fun z=>Cn (by simpa only[dh,map_add,map_mul,map_pow,map_zero] using congrArg ji z)
 have pn:P≠0:=fun z=>Pn (by simpa only[P,map_add,map_mul,map_zero] using congrArg ji z)
 have rn:R≠0:=fun z=>Rn (by simpa only[R,map_add,map_mul,map_pow,map_zero] using congrArg ji z)
 have δn:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have Vq:V=ji U/ji δ:=by
  have:=umk _ δn
  unfold V U v Ec
  simp only[map_add,map_mul]
  change ji S.R/ji δ+ji liftY=_
  field_simp
 have un:U≠0:=fun z=>Vn (by rw[Vq,z,map_zero,zero_div])
 have sm:D.k i<=4:=by omega
 obtain⟨_,cr⟩:=fuc S i sm p q r liftY flat jets un p2 q2 r2 pn rn
 have B:ji R=ji q*V^2:=by
  simp only[R,V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  rw[data.centre]
  dsimp only[v]
  ring
 have w:=congrArg (ord x) B
 rw[ord_algebraMap,sC _ (umk _ qn) (pow_ne_zero 2 Vn),tI _ Vn,ord_algebraMap] at w
 have hC:=(le_rootMultiplicity_iff hn).mpr (djb i sm liftY jets)
 have hB:=(le_rootMultiplicity_iff A).mpr (ul2 (D:=D) i)
 change 2*D.k i-1<=h.rootMultiplicity x at hC
 change 2*D.k i-3<=b.rootMultiplicity x at hB
 have wr:5*(-ord x V)+uhx (D.k i)<=2*(q.rootMultiplicity x:ℤ):=by
  change min ((b.rootMultiplicity x:ℤ)+2*(D.k i:ℤ))
   ((h.rootMultiplicity x:ℤ)+max 0 (2*(D.k i:ℤ)-2))<=2*(R.rootMultiplicity x:ℤ)+ord x V at cr
  rw[w] at cr
  unfold uhx
  split_ifs<;>omega
 have c0:ufX (D.k i)<=ord x (ji h):=by
  rw[ord_algebraMap]
  unfold ufX
  split_ifs<;>omega
 have W:=data.q_form
 unfold St at W
 rw[map_mul] at W
 have F:=congrArg (ord x) W
 have H:ord x (ji (C (jF.coeff 1)))=0:=by
  rw[ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 rw[tI _ (umk _ qn),sC _ u
  (div_ne_zero (mul_ne_zero (umk _ t) (umk _ A)) M),
  Xq _ (mul_ne_zero (umk _ t) (umk _ A)) M,
  sC _ (umk _ t) (umk _ A),O,ord_algebraMap,H] at F
 norm_num only[Nat.cast_zero,Nat.cast_ofNat,zero_add] at F
 have qo:2*(q.rootMultiplicity x:ℤ)=ord x (ji a)+ord x (ji b)-1:=by
  exact F
 have N (b0:ord x (ji b)=0)(m0:0<=-ord x V):(-ord x V)%2=0:=by
  by_contra! wd
  have T:(ord x V)%2=1:=by omega
  have vo:ord x (ji b*V)=ord x V:=by
   rw[sC _ (umk _ A) Vn,b0,zero_add]
  have e:=uq2 x (mul_ne_zero (umk _ A) Vn) (by rw[vo];exact T)
  have vF:ji b*V=ji (b*U)/ji δ:=by rw[Vq,map_mul,mul_div_assoc]
  rw[vo,vF] at e
  have Q:=(u0q S i sm liftY flat jets).2.1
  have d0:(X-C x)^0*δ∣(b*U).derivative:=
   (mul_dvd_mul_right (pow_dvd_pow _ (Nat.zero_le _)) δ).trans Q
  have wa:=u8Q x (b*U) δ δn (uif _) 0 d0
  have wc:1<=ord x V:=wa.elim (fun z=>(e.1 z).elim) (fun h=>by rw[e.2] at h;omega)
  omega
 have G:ji h=ji a*V^4+ji b*V^2+ji a*(ji jF)^3*data.R^4:=by
  rw[dh,map_add,map_add,map_mul,map_mul,map_pow,map_pow,data.quartic]
  rw[show V^4=v^4+(ji liftY)^4 from add_pow_char_pow v (ji liftY) 2 2,
   show V^2=v^2+(ji liftY)^2 from add_pow_char v (ji liftY) 2]
  dsimp only[a,b,v]
  ring
 have e:=mhb x (D.k i) (ji a) (ji b) (ji h) V (ji jF)
  data.R γ (q.rootMultiplicity x) (umk _ t) (umk _ A) Vn M data.am0 O
  (by rw[ord_algebraMap];omega) (by rw[ord_algebraMap];omega)
  (fun hi=>by rw[ord_algebraMap];omega) m j (by rw[ord_algebraMap];exact o)
  qo c0 wr N G
 rw[ord_algebraMap] at e
 exact e
private lemma mg8(D:kA)(a:∀ i,D.k i<=3):
  (∑ i:I,(usR (D.k i)-(if D.k i=3 then 27 else 0)))=
   9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
 have b (i:I):usR (D.k i)-(if D.k i=3 then 27 else 0)=
   (if D.k i=0 then (13:ℤ) else 0)+(if D.k i=1 then 9 else 0)-(if 3<=D.k i then 27 else 0):=by
  unfold usR
  have s:=a i
  split_ifs<;>omega
 simp only[b,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
  add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
 unfold n0 n1 n3
 ring
private lemma djd{D:kA}{S:pX D}{p q r:K[X]}
  (data:aWz S p q r)(bn:D.gj 1≠0)(qn:q≠0)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)(x:L)
  (j:∀ i:I,jK (BinaryIRSProfile.domain i)≠x):
  3*(((D.gj 2).map jK).rootMultiplicity x:ℤ)<=10*ord x (extend jK data.rootK):=by
 let A:=(D.gj 2).map jK
 let B:=(D.gj 1).map jK
 let d:=(D.gj 0).map jK
 let Q:=q.map jK
 let b:=r.map jK
 let M:=jF.map jK
 let v:=extend jK (Ec S)
 let R:=extend jK data.R
 let γ:=ord x (extend jK data.rootK)
 let c:=J (C (jK (jF.coeff 1)))
 have u (f:L[X])(hn:f≠0):J f≠0:=fun z=>hn
  ((IsFractionRing.injective L[X] Lx) (by simpa using z))
 have N (f:K[X])(hn:f≠0):f.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr hn
 have w:J A≠0:=u _ (N _ D.GV)
 have k:J B≠0:=u _ (N _ bn)
 have t:J Q≠0:=u _ (N _ qn)
 have O:J M≠0:=u _ (N _ fs5)
 have H:R≠0:=(_root_.map_ne_zero (extend jK)).mpr data.am0
 have G:=u0m x j
 have W:M.rootMultiplicity x=0:=rootMultiplicity_eq_zero G
 have F:ord x (J M)=0:=by rw[ord_algebraMap,W,Nat.cast_zero]
 have U:c≠0:=u _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr ue4.2.1))
 have V:ord x c=0:=by unfold c;rw[ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have md:rationalDerivative (J M)=c:=by
  unfold M c
  rw[ufU,derivative_map,ue4.1,Polynomial.map_C]
 have re:=data.icI x
 change (((D.ResY.map jK).rootMultiplicity x):ℤ)+A.rootMultiplicity x=11*(M.rootMultiplicity x:ℤ)+10*γ at re
 rw[W] at re
 have g0:0<=γ:=by omega
 obtain⟨g,g4,kform⟩:=data.root_form
 have gn:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
 have o:J (C (jK g))≠0:=u _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr gn))
 have y:extend jK data.rootK=J A*(J (C (jK g))*R)^2:=by
  simpa only[A,R,map_mul,map_pow,extend_algebraMap,Polynomial.map_C] using congrArg (extend jK) kform
 have n:γ=ord x (J A)+2*ord x R:=by
  unfold γ
  have v0:ord x (J (C (jK g)))=0:=by rw[ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
  rw[y,sC _ w (pow_ne_zero 2 (mul_ne_zero o H)),tI _ (mul_ne_zero o H),
   sC _ o H,v0,zero_add,Nat.cast_ofNat]
 have s:(J Q)^2=c*(J A*J B/J M):=by
  simpa only[St,A,B,M,Q,c,map_mul,map_pow,map_div₀,extend_algebraMap,
   Polynomial.map_C,Polynomial.map_mul] using congrArg (extend jK) data.q_form
 have T:=congrArg (ord x) s
 rw[tI _ t,sC _ U (div_ne_zero (mul_ne_zero w k) O),
  Xq _ (mul_ne_zero w k) O,sC _ w k,F,V,zero_add,sub_zero] at T
 have l:2*(Q.rootMultiplicity x:ℤ)=ord x (J A)+ord x (J B):=by
  simpa only[ord_algebraMap,Nat.cast_ofNat] using T
 have centre:J b=J Q*v^2:=by
  simpa only[b,Q,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.centre
 have rr:=uy7 S 1 0
 rw[<-r2,map_pow] at rr
 have P:(J b)^2*v=J (((D.gj 1)*((D.Pj 0).comp (X^2))+(D.gj 0)*((D.Pj 1).comp (X^2))).map jK):=by
  simpa only[b,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) rr
 have m:J d=J A*v^4+J B*v^2+J A*(J M)^3*R^4:=by
  simpa only[A,B,d,v,M,R,map_add,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.quartic
 have a (vn:v≠0):5*(-ord x v)<=2*(Q.rootMultiplicity x:ℤ):=by
  have h:J b≠0:=centre ▸ mul_ne_zero t (pow_ne_zero 2 vn)
  have er:=congrArg (ord x) P
  rw[sC _ (pow_ne_zero 2 h) vn,tI _ h,centre,
   sC _ t (pow_ne_zero 2 vn),tI _ vn,ord_algebraMap,ord_algebraMap] at er
  omega
 have e:=mg9 x (J A) (J B) (J d) v (J M) R c γ
  (Q.rootMultiplicity x) w k O H U F V md
  (by rw[ord_algebraMap];omega) (by rw[ord_algebraMap];omega) (by rw[ord_algebraMap];omega)
  g0 n l a m
 rw[ord_algebraMap] at e
 exact e
lemma aWz.ibt{D:kA}{S:pX D}{p q r:K[X]}
  (data:aWz S p q r)(z:D.gj 1≠0)(B:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(P:q^2=(D.gj 2*D.gj 1).derivative)
  (C:r^2=(D.gj 1*D.gj 0).derivative)(m:∀ i,D.k i<=3)
  (j:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  3*((D.gj 2).natDegree:ℤ)<=10*jO data.rootK+
   9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
 let A:=(D.gj 2).map jK
 let b:=extend jK data.rootK
 let f:=(Finset.univ:Finset I).map uh4
 let a:=A.roots.toFinset∪((ratModel b).num.roots.toFinset∪(ratModel b).denom.roots.toFinset)
 let c:=f∪a
 let g:=c\f
 let d (x:L):=3*(A.rootMultiplicity x:ℤ)-10*ord x b
 have l (i:I):d (uh4 i)<=
   usR (D.k i)-(if D.k i=3 then 27 else 0):=by
  have e:=dje data z B p2 P C i (m i) (j i)
  change 3*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)-10*
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)<=_
  unfold A
  rw[<-eq_rootMultiplicity_map (jK).injective,aWQ jK _ _ data.rootK_ne]
  dsimp only at e
  omega
 have w:(∑ x∈f,d x)<=9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
  unfold f
  rw[Finset.sum_map,<-mg8 D m]
  exact Finset.sum_le_sum (fun i _=>l i)
 have t:(∑ x∈g,d x)<=0:=by
  apply Finset.sum_nonpos
  intro x N
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun M =>
   (Finset.mem_sdiff.mp N).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,M⟩)
  have H:=djd data z B C x h
  change 3*(A.rootMultiplicity x:ℤ)<=10*ord x b at H
  dsimp only[d]
  omega
 have o:f⊆c:=Finset.subset_union_left
 have v:c=f∪g:=(Finset.union_sdiff_of_subset o).symm
 have y:Disjoint f g:=Finset.disjoint_sdiff
 have s:(∑ x∈c,d x)<=9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
  rw[v,Finset.sum_union y]
  omega
 have u:=ujo A c
  (Finset.subset_union_left.trans (Finset.subset_union_right:a⊆c))
 have n:=ujp b c
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right:a⊆c)))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right:a⊆c)))
 change (∑ x∈c,ord x b)=jO b at n
 have O:jO b=jO data.rootK:=uec jK _ data.rootK_ne
 have G:A.natDegree=(D.gj 2).natDegree:=natDegree_map_eq_of_injective (jK).injective _
 simp only[d,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Nat.cast_sum,u,G,n,O] at s
 omega
lemma aWz.lO2{D:kA}{S:pX D}{p q r:K[X]}
  (data:aWz S p q r)(N:D.gj 1≠0)(P:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)
  (Q:r^2=(D.gj 1*D.gj 0).derivative)(o:∀ i,D.k i<=3)
  (l:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  3*((D.gj 2).natDegree:ℤ)<=11*jO data.rootK+
   6*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3-2*((ujU D).card:ℤ):=by
 let A:=(D.gj 2).map jK
 let b:=extend jK data.rootK
 let f:=(Finset.univ:Finset I).map uh4
 let a:=A.roots.toFinset∪((ratModel b).num.roots.toFinset∪(ratModel b).denom.roots.toFinset)
 let c:=f∪a
 let j:=c\f
 let d (x:L):=3*(A.rootMultiplicity x:ℤ)-11*ord x b
 have m (i:I):d (uh4 i)<=
   (if D.k i=0 then (14:ℤ) else 0)+(if D.k i=1 then 6 else 0)-(if 3<=D.k i then 27 else 0)-
   (if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then 2 else 0):=by
  have e:=dje data N P p2 q2 Q i (o i) (l i)
  change 3*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)-11*
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)<=_
  unfold A
  rw[<-eq_rootMultiplicity_map (jK).injective,aWQ jK _ _ data.rootK_ne]
  let x:=BinaryIRSProfile.domain i
  obtain⟨g,g4,kForm⟩:=data.root_form
  have V:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
  have n:=umk _ (C_ne_zero.mpr V)
  have v:ord x data.rootK=((D.gj 2).rootMultiplicity x:ℤ)+2*ord x data.R:=by
   rw[kForm,sC _ (umk _ D.GV) (pow_ne_zero 2 (mul_ne_zero n data.am0)),
    tI _ (mul_ne_zero n data.am0),sC _ n data.am0,ord_algebraMap,ord_algebraMap,
    rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  unfold x at v
  dsimp only at e
  unfold usR at e
  have si:=o i
  by_cases H:D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0
  · have wb:=H.1
    have wa:=(rootMultiplicity_pos D.GV).mpr (show IsRoot (D.gj 2) (BinaryIRSProfile.domain i) from H.2)
    rw[if_pos H]
    split_ifs at e ⊢<;>omega
  rw[if_neg H,sub_zero]
  by_cases O:3<=ord (BinaryIRSProfile.domain i) data.rootK
  ·split_ifs at e ⊢<;>omega
  have lo: -1<=ord (BinaryIRSProfile.domain i) data.rootK:=by split_ifs at e<;>omega
  have hi:ord (BinaryIRSProfile.domain i) data.rootK<=2:=by omega
  interval_cases hh:ord (BinaryIRSProfile.domain i) data.rootK<;>split_ifs at e ⊢<;>omega
 have G:(∑ x∈f,d x)<=6*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3-2*((ujU D).card:ℤ):=by
  unfold f
  rw[Finset.sum_map]
  apply(Finset.sum_le_sum (s:=Finset.univ) (fun i _=>m i)).trans
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
  unfold n0 n1 n3 ujU
  exact le_of_eq (by ring)
 have y:(∑ x∈j,d x)<=0:=by
  apply Finset.sum_nonpos
  intro x F
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun W =>
   (Finset.mem_sdiff.mp F).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,W⟩)
  have U:=djd data N P Q x h
  change 3*(A.rootMultiplicity x:ℤ)<=10*ord x b at U
  dsimp only[d]
  omega
 have u:f⊆c:=Finset.subset_union_left
 have C:c=f∪j:=(Finset.union_sdiff_of_subset u).symm
 have M:Disjoint f j:=Finset.disjoint_sdiff
 have w:(∑ x∈c,d x)<=6*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3-2*((ujU D).card:ℤ):=by
  rw[C,Finset.sum_union M]
  omega
 have B:=ujo A c
  (Finset.subset_union_left.trans (Finset.subset_union_right:a⊆c))
 have t:=ujp b c
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right:a⊆c)))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right:a⊆c)))
 change (∑ x∈c,ord x b)=jO b at t
 have km:jO b=jO data.rootK:=uec jK _ data.rootK_ne
 have T:A.natDegree=(D.gj 2).natDegree:=natDegree_map_eq_of_injective (jK).injective _
 simp only[d,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Nat.cast_sum,B,T,t,km] at w
 omega
lemma aWz.lO1{D:kA}{S:pX D}{p q r:K[X]}
  (data:aWz S p q r)(O:D.gj 1≠0)(T:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)
  (U:r^2=(D.gj 1*D.gj 0).derivative)(o:∀ i,D.k i<=3)
  (l:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  3*((D.gj 2).natDegree:ℤ)+2*((sY.denominator (D.gj 2)).natDegree:ℤ)<=11*jO data.rootK+
   8*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
 let A:=(D.gj 2).map jK
 let a:=extend jK data.rootK
 let f:=(Finset.univ:Finset I).map uh4
 let b:=A.roots.toFinset∪((ratModel a).num.roots.toFinset∪(ratModel a).denom.roots.toFinset)
 let c:=f∪b
 let j:=c\f
 let t (x:L):=(A.rootMultiplicity x:ℤ)%2
 let d (x:L):=3*(A.rootMultiplicity x:ℤ)+2*t x-11*ord x a
 have m (i:I):d (uh4 i)<=
   (if D.k i=0 then (16:ℤ) else 0)+(if D.k i=1 then 8 else 0)-(if 3<=D.k i then 27 else 0):=by
  have e:=dje data O T p2 q2 U i (o i) (l i)
  change 3*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)+
   2*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)%2)-11*
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)<=_
  unfold A
  rw[<-eq_rootMultiplicity_map (jK).injective,aWQ jK _ _ data.rootK_ne]
  let x:=BinaryIRSProfile.domain i
  obtain⟨g,g4,kForm⟩:=data.root_form
  have F:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
  have n:=umk _ (C_ne_zero.mpr F)
  have w:ord x data.rootK=((D.gj 2).rootMultiplicity x:ℤ)+2*ord x data.R:=by
   rw[kForm,sC _ (umk _ D.GV) (pow_ne_zero 2 (mul_ne_zero n data.am0)),
    tI _ (mul_ne_zero n data.am0),sC _ n data.am0,ord_algebraMap,ord_algebraMap,
    rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  unfold x at w
  dsimp only at e
  unfold usR at e
  have si:=o i
  by_cases P:3<=ord (BinaryIRSProfile.domain i) data.rootK
  ·split_ifs at e ⊢<;>omega
  have lo: -1<=ord (BinaryIRSProfile.domain i) data.rootK:=by split_ifs at e<;>omega
  have hi:ord (BinaryIRSProfile.domain i) data.rootK<=2:=by omega
  interval_cases hh:ord (BinaryIRSProfile.domain i) data.rootK<;>split_ifs at e ⊢<;>omega
 have M:(∑ x∈f,d x)<=8*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  unfold f
  rw[Finset.sum_map]
  apply(Finset.sum_le_sum (s:=Finset.univ) (fun i _=>m i)).trans
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
  unfold n0 n1 n3
  exact le_of_eq (by ring)
 have B:(∑ x∈j,d x)<=0:=by
  apply Finset.sum_nonpos
  intro x hx
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun he =>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
  have W:=djd data O T U x h
  change 3*(A.rootMultiplicity x:ℤ)<=10*ord x a at W
  dsimp only[d,t]
  by_cases Q:2<=ord x a
  ·omega
  by_cases wa:ord x a=1
  ·omega
  omega
 have v:f⊆c:=Finset.subset_union_left
 have H:c=f∪j:=(Finset.union_sdiff_of_subset v).symm
 have N:Disjoint f j:=Finset.disjoint_sdiff
 have y:(∑ x∈c,d x)<=8*((D.n0+D.n1:ℕ):ℤ)+8*D.n0-27*D.n3:=by
  rw[H,Finset.sum_union N]
  omega
 have C:=ujo A c
  (Finset.subset_union_left.trans (Finset.subset_union_right:b⊆c))
 have u:=ujp a c
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right:b⊆c)))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right:b⊆c)))
 change (∑ x∈c,ord x a)=jO a at u
 have km:jO a=jO data.rootK:=uec jK _ data.rootK_ne
 have V:A.natDegree=(D.gj 2).natDegree:=natDegree_map_eq_of_injective (jK).injective _
 have G:(∑ x∈c,t x) =
   ((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.GV c
   (Finset.subset_union_left.trans Finset.subset_union_right)
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[t,A]
  omega
 simp only[d,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Nat.cast_sum,C,V,u,km,G] at y
 omega
lemma aWz.mlc{D:kA}{S:pX D}{p q r:K[X]}
  (data:aWz S p q r)(t:D.gj 1≠0)(u:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(A:q^2=(D.gj 2*D.gj 1).derivative)
  (v:r^2=(D.gj 1*D.gj 0).derivative)(m:∀ i,D.k i<=3)
  (b:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  ((ujU D).card:ℤ)-(D.n0:ℤ)<=jO data.rootK:=by
 let a:=extend jK data.rootK
 let f:=(Finset.univ:Finset I).map uh4
 let j:=(ratModel a).num.roots.toFinset∪(ratModel a).denom.roots.toFinset
 let l:=f∪j
 have c (i:I):(if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then (1:ℤ) else 0)-(if D.k i=0 then (1:ℤ) else 0)<=ord (uh4 i) a:=by
  have e:=dje data t u p2 A v i (m i) (b i)
  change _<=ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)
  rw[aWQ jK _ _ data.rootK_ne]
  dsimp only at e
  unfold usR at e
  by_cases s:D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0
  · have B:=s.1
    have z:=(rootMultiplicity_pos D.GV).mpr (show IsRoot (D.gj 2) (BinaryIRSProfile.domain i) from s.2)
    rw[if_pos s]
    split_ifs at e ⊢<;>omega
  rw[if_neg s]
  split_ifs at e ⊢<;>omega
 have g:((ujU D).card:ℤ)-(D.n0:ℤ)<=∑ x∈f,ord x a:=by
  have o:(∑ i:I,((if D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then (1:ℤ) else 0)-(if D.k i=0 then (1:ℤ) else 0)))=((ujU D).card:ℤ)-(D.n0:ℤ):=by
   unfold n0 ujU
   rw[Finset.sum_sub_distrib]
   rw[<-Finset.sum_filter,<-Finset.sum_filter]
   simp only[Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold f
  rw[Finset.sum_map,<-o]
  exact Finset.sum_le_sum (fun i _=>c i)
 have d:0<=∑ x∈l\f,ord x a:=by
  apply Finset.sum_nonneg
  intro x y
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun w =>
   (Finset.mem_sdiff.mp y).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,w⟩)
  have C:=djd data t u v x h
  unfold a
  omega
 have n:=ujp a l (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
 change (∑ x∈l,ord x a)=jO a at n
 rw[<-uec jK _ data.rootK_ne,<-n,
  <-Finset.sum_sdiff (show f⊆l from Finset.subset_union_left)]
 exact le_add_of_nonneg_of_le d g
lemma aWz.l7f{D:kA}{S:pX D}{p q r:K[X]}
  (data:aWz S p q r)(G:D.gj 1≠0)(H:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(T:q^2=(D.gj 2*D.gj 1).derivative)
  (M:r^2=(D.gj 1*D.gj 0).derivative)(u:∀ i,D.k i<=3)
  (f:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  ((sY.denominator (D.gj 2)).natDegree:ℤ) <=
   jO data.rootK+2*(D.n0:ℤ):=by
 let A:=(D.gj 2).map jK
 let a:=extend jK data.rootK
 let l:=(Finset.univ:Finset I).map uh4
 let o:=A.roots.toFinset∪((ratModel a).num.roots.toFinset∪(ratModel a).denom.roots.toFinset)
 let d:=l∪o
 let s (x:L):=(A.rootMultiplicity x:ℤ) % 2
 let b (x:L):=s x-ord x a
 let c (i:I):=(if D.k i=0 then (2:ℤ) else 0)
 have j (i:I):b (uh4 i)<=c i:=by
  have e:=dje data G H p2 T M i (u i) (f i)
  change (A.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ) % 2 -
   ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)<=_
  unfold A c
  rw[<-eq_rootMultiplicity_map (jK).injective,aWQ jK _ _ data.rootK_ne]
  let x:=BinaryIRSProfile.domain i
  obtain⟨g,g4,kForm⟩:=data.root_form
  have O:g≠0:=fun z=>ue4.2.1 (by rw[<-g4,z,zero_pow (by decide)])
  have m:=umk _ (C_ne_zero.mpr O)
  have t:ord x data.rootK=((D.gj 2).rootMultiplicity x:ℤ)+2*ord x data.R:=by
   rw[kForm,sC _ (umk _ D.GV) (pow_ne_zero 2 (mul_ne_zero m data.am0)),
    tI _ (mul_ne_zero m data.am0),sC _ m data.am0,ord_algebraMap,ord_algebraMap,
    rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  unfold x at t
  dsimp only at e
  unfold usR at e
  split_ifs at e ⊢<;>omega
 have C:(∑ x∈l,b x)<=2*(D.n0:ℤ):=by
  have y:(∑ i:I,c i)=2*(D.n0:ℤ):=by
   simp only[c,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
    Finset.sum_const,nsmul_eq_mul]
   unfold n0
   ring
  unfold l
  rw[Finset.sum_map,<-y]
  exact Finset.sum_le_sum (fun i _=>j i)
 have v:(∑ x∈d\l,b x)<=0:=by
  apply Finset.sum_nonpos
  intro x Q
  have h (i:I):jK (BinaryIRSProfile.domain i)≠x:=fun P =>
   (Finset.mem_sdiff.mp Q).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,P⟩)
  have N:=djd data G H M x h
  change 3*(A.rootMultiplicity x:ℤ)<=10*ord x a at N
  dsimp only[b,s]
  omega
 have n:(∑ x∈d,b x)<=2*(D.n0:ℤ):=by
  rw[<-Finset.sum_sdiff (show l⊆d from Finset.subset_union_left)]
  omega
 have w:=ujp a d
  (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 change (∑ x∈d,ord x a)=jO a at w
 have B:(∑ x∈d,s x) =
   ((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.GV d
   (Finset.subset_union_left.trans Finset.subset_union_right)
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[s,A]
  omega
 unfold b at n
 rw[Finset.sum_sub_distrib,B,w] at n
 rw[<-uec jK _ data.rootK_ne]
 change _<=jO a+_
 omega
end
section
open Polynomial lY lY.kA
open ucb uea sY Fl
open ubl udD ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
lemma djg{d e:I->K}{q:ℕ}{f:Model d e q}
  {z:K}{P:K[X]}{Az:Finset I}(a:Hz f z P Az)
  (c:fz5 a)(b:ujF.aUK f):
  (ubQ.upf a.D->utS a.D) /\
   a.D.W_F+1-5*wY+2*(a.D.n0+a.D.n1)<537681:=by
 have g (i:I):f.k i<=3:=a.orders ▸ c.orderCap i
 have h:=ucg.ueQ a g
 constructor
 ·exact b.GW a c.orderCap
 ·rw[a.weight,h.1,h.2.1]
  have j:=b.plane
  norm_num[wY]
  omega
lemma cM9{b c:I->K}{q:ℕ}{f:Model b c q}
  {z:K}{P:K[X]}{Az:Finset I}(a:Hz f z P Az):
  uui a.D =
    Finset.univ.filter (fun i=>f.k i=1/\ueK.exceptional f i) /\
   ujU a.D =
    Finset.univ.filter (fun i=>f.k i=2/\ueK.exceptional f i):=by
 constructor
 ·ext i
  simp only[uui,Finset.mem_filter,Finset.mem_univ,true_and,a.orders,a.slopeFibre]
 ·rw[urY]
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and,a.orders,a.slopeFibre]
end
section
open Polynomial lY lY.kA lY.pX
open uea sY Hv ucb
open ubl udD ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5400
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
lemma l2a{h j:I->K}{b:ℕ}{f:Model h j b}
  {z:K}{P:K[X]}{Az:Finset I}(a:Hz f z P Az)
  (d:ami a)(c:ujF.aUK f)
  (S:pX a.D)(p0:S.P0=0)(k:a.D.gj 1≠0)
  (g:rationalDerivative (St a.D)=0)(e:ubQ.upf a.D):
  let D:=a.D
  ∃ p q r:K[X],∃ data:aWz S p q r,
   q≠0/\S.M21≠0/\p^2=(D.gj 2*D.gj 0).derivative /\
   q^2=(D.gj 2*D.gj 1).derivative/\r^2=(D.gj 1*D.gj 0).derivative /\
   2*(q.natDegree:ℤ)=((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152 /\
   3*((D.gj 2).natDegree:ℤ)<=10*jO data.rootK+
    9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3:=by
 obtain⟨hi,width⟩:=djg a ⟨d.gapLo,d.degreeHi,d.orderCap⟩ c
 obtain⟨p,q,r,qn,p2,q2,r2⟩:=cLN k width
 obtain⟨data⟩:=l50 S p0 (hi e) p q r qn p2 q2 r2 g
 exact⟨p,q,r,data,qn,hBQ S k width,p2,q2,r2,data.fTJ k qn,
  data.ibt k qn p2 q2 r2 d.orderCap a.primitiveFibre⟩
lemma l51{c d:I->K}{q:ℕ}{f:Model c d q}
  {z:K}{P:K[X]}{Az:Finset I}(a:Hz f z P Az)
  (e:fz5 a)(b:ujF.aJI f):
  1000*(a.D.W_F-5242874)+1360*(a.D.n0+a.D.n1)<337685001+1053*a.D.n3:=by
 obtain⟨e0,e1,_,e3⟩:=ucg.ueQ a (a.orders ▸ e.orderCap)
 rw[a.weight,e0,e1,e3]
 exact b
end
section
open Polynomial ubl lY lY.kA
open Fl Hv ucb ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6900
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
private lemma lvF(t l a φ d k ε r b v:ℤ)
  (j:1000*t+1360*l<337685001+1053*v)(g:1048576+4*v+φ<=b+d+4*l)
  (n:a<=t)(φcap:φ<=t)(o:d<=t+φ)(q:k+ε+5<=2*t)(ε0:0<=ε)
  (c:b<=φ+t-4\/b<=2*φ+2*ε-2)
  (f:b<=k\/b<=2*a+4*r)(u:2*r+d<=k-1)
  (h:524288+4*v<=r+k+3*l)(s:0<=l)(w:0<=v)
  (m:t+2*l<=537680):False:=by
 rcases f with p|p<;>rcases c with e|e<;>linarith
lemma djh{D:kA}(S:pX D)
  (q r:K[X])(g:q≠0)(j:Uy S q r≠0)
  (c:(q.natDegree:ℤ)=1048576+jO (Hj (St D)))
  (e:(r.natDegree:ℤ)<=(D.W_F:ℤ)-5242874+3*wY-1):
  let φ:=jO (Hj (St D))
  let t:=(D.W_F:ℤ)-5242874
  let ε:=max 0 (jO (Ec S)-wY)
  let b:=jO (ji q*Uy S q r)
  b<=φ+t-4\/b<=2*φ+2*ε-2:=by
 let v:=Ec S
 let p:=ji r+ji q*v^2
 have f:p≠0:=fun z=>j (by change p/(ji jF)^2=0;rw[z,zero_div])
 have k:jO (ji q*Uy S q r)=
   (q.natDegree:ℤ)+jO p-4194304:=by
  rw[EU (nz _ g) j,spatialDegree_algebraMap]
  change (q.natDegree:ℤ)+jO (p/(ji jF)^2)=_
  rw[ufz f (pow_ne_zero _ Mn),El Mn,spatialDegree_algebraMap,UZ]
  norm_num
  ring
 dsimp only
 rw[k]
 have m:(wY:ℤ)=1048575:=by decide
 have l:jO p<=r.natDegree \/
   jO p<=q.natDegree+2*jO v:=by
  by_cases d:v=0
  ·left
   unfold p
   rw[d,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
  ·have h:=ukm f
   change jO p<=max (jO (ji r)) (jO (ji q*v^2)) at h
   rw[spatialDegree_algebraMap,EU (nz _ g) (pow_ne_zero _ d),
    spatialDegree_algebraMap,El d] at h
   exact le_max_iff.mp h
 rcases l with first|a
 ·left;omega
 ·right
  have h:=le_max_right (0:ℤ) (jO v-wY)
  change (q.natDegree:ℤ)+jO p-4194304<=
   2*jO (Hj (St D))+
    2*max 0 (jO v-wY)-2
  linarith only[a,h,c,m]
lemma djf{D:kA}(S:pX D)
  (r:K[X])(c:r^2=(D.gj 1*D.gj 0).derivative):
  (r.natDegree:ℤ)<=(D.W_F:ℤ)-5242874+3*wY-1:=by
 have w:(wY:ℤ)=1048575:=by decide
 have b:=D.hWF_lo
 change 5242875<=D.W_F+1 at b
 by_cases a:r=0
 ·rw[a,natDegree_zero,Nat.cast_zero]
  omega
 have h:=u2V S 1 0 r a c
 change 2*(r.natDegree:ℤ)+max 0 (jO (Ec S)-wY)<=
  2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
 have e:=le_max_left (0:ℤ) (jO (Ec S)-wY)
 omega
lemma l4x{D:kA}(S:pX D)
  (p0:S.P0≠0)(w:D.gj 1≠0)(p q r:K[X])(M:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(m:q^2=(D.gj 2*D.gj 1).derivative)
  (o:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap:∀ i,D.k i<=3)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (n:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<337685001+1053*(D.n3:ℤ))
  (Tn:T≠0)(ds:umN D q≠0):False:=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let ε:=max 0 (jO (Ec S)-wY)
 let φ:=jO (Hj (St D))
 let d:=jO (umN D q)
 let k:=PE p q r
 let U:=Uy S q r
 let c:=ji q*U
 have O:Hj (St D)≠0:=
  fun z=>ds (by unfold umN;rw[z,mul_zero,umm])
 have H:=utm w q M m width O
 have kN:k≠0:=ukF S p q r p2 m o
 have uN:U≠0:=ukT S p0 q r m o
 have EN:c≠0:=mul_ne_zero (nz _ M) uN
 have g:1048576+4*(D.n3:ℤ)+φ<=jO c+d+4*l:=
  l4A S p0 w p q r M p2 m o R T norm ds cap width
 have x:d<=t+φ:=l4y w q m ds
 have A:=D.uh3 2
 change (D.gj 2).natDegree<=D.W_F+1-5242875 at A
 have wf:=D.hWF_lo
 change 5242875<=D.W_F+1 at wf
 have v:a<=t:=by unfold a t;omega
 have t0:0<=t:=by unfold t;omega
 have y:=di8 w
 have V:rationalDerivative (St D)=(Hj (St D))^2:=rfl
 have B:=ujh _ (V.symm ▸ pow_ne_zero 2 O)
 rw[V,El O] at B
 change 2*φ<=jO (St D)-1 at B
 change jO (St D)<=2*t-2 at y
 have j:φ<=t:=by omega
 have G:jO k+ε+5<=2*t:=by
  have h:=u4z S kN p2 m o
  change jO k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have N:(r.natDegree:ℤ)<=t+3*wY-1:=by
  have wg:(wY:ℤ)=1048575:=by decide
  by_cases F:r=0
  ·rw[F,natDegree_zero,Nat.cast_zero]
   omega
  have h:=u2V S 1 0 r F o
  change 2*(r.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
  have e:0<=ε:=le_max_left _ _
  unfold t
  omega
 have u:jO c<=φ+t-4\/jO c<=2*φ+2*ε-2:=
  djh S q r M uN H N
 have f:c=k+ji (C (jF.coeff 1))*(ji (D.gj 2))^2*R^4:=
  utn S p q r p2 m o R T norm
 obtain⟨Rn,eBZ⟩:=ft4 S p0 w p q r M p2 m o R T Tn norm cap n
 have rd:=l4z S p q r p2 m o R T norm ds Rn
 have s:jO c<=jO k\/jO c<=2*a+4*jO R:=by
  let Q:=ji (C (jF.coeff 1))
  have W:Q≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
  have P:ji (D.gj 2)≠0:=nz _ D.GV
  have b:=ukm (f ▸ EN)
  rw[<-f,EU (mul_ne_zero W (pow_ne_zero _ P)) (pow_ne_zero _ Rn)] at b
  rw[EU W (pow_ne_zero _ P),El P,El Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add] at b
  exact le_max_iff.mp b
 exact lvF t l a φ d (jO k) ε (jO R)
  (jO c) (D.n3:ℤ) n g v j x G (le_max_left _ _) u s rd eBZ
  (by unfold l;positivity) (by positivity) (by unfold t l;clear*-width;unfold wY at width;omega)
end
section
open Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma lPR(x:F){q p M j v:E}
  (r:q≠0)(m:M≠0)(o:j≠0)(h:q*v+p=M*j)
  (e a:ℤ)(k:ord x M=e)(n:(e=0/\a=0)\/e=1/\(a=0\/a=1))
  (s:0<=ord x q)(l:ord x j<0)
  (p1:p=0\/e-a<=ord x p)
  (rows:v≠0->ord x v<=0 ->
   (e-a<=2*ord x q+ord x v)/\(p=0\/3*(e-a)<=2*ord x p+ord x v)):
  -ord x j<=ord x q+a /\
   (-ord x j> a->p=0 \/ -ord x j+e-2*a<=ord x p):=by
 by_cases g:-ord x j<=a
 ·exact⟨by omega,fun z=>(not_lt_of_ge g z).elim⟩
 have d:p=0\/ord x M+ord x j< ord x p:=p1.imp_right (by rw[k];omega)
 obtain⟨vn,vo⟩:=hVa x r m o h d
 rw[k] at vo
 have b:ord x v<=0:=by
  rcases n with z|⟨z,c⟩
  ·omega
  ·rcases c with z|z<;>omega
 obtain⟨qv,pv⟩:=rows vn b
 have f:-ord x j<=ord x q+a:=by omega
 exact⟨f,fun _=>pv.imp_right (by omega)⟩
end
section
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
