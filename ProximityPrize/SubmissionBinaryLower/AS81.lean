import Mathlib.RingTheory.Polynomial.Radical
import ProximityPrize.SubmissionBinaryLower.ShortU73
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial
open scoped Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma dsq81(p:F[X]):(p^2).derivative=0:=by
 simp [pow_two,derivative_mul,mul_comm, CharTwo.add_self_eq_zero]
private lemma degD81(p:F[X]):p.derivative.natDegree<=p.natDegree:=
 (natDegree_derivative_le _).trans (Nat.sub_le _ _)
open EuclideanDomain UniqueFactorizationMonoid Fq
private def wr81 (u r:F[X]):=u.derivative*r+u*r.derivative
private def rel81 (b l u r v s y:F[X]):Prop:=
 y^2+b^2*(u*r*s)*y=b^2*(l*(u*r*s)^2+b^2*r^4*(v*s))
private lemma pole81 {b l u r v s y:F[X]} (bn:b≠0)(un:u≠0)(ur:IsCoprime u r)
 (h:rel81 b l u r v s y):
 (wr81 u r=0→u∣b^2*wr81 v s)∧
 u∣(b*(r^4*(wr81 v s)^2-(wr81 u r)^2*v*s^3))*wr81 u r:=by
 unfold rel81 at h
 have q:u∣b^2*r^4*wr81 v s-wr81 u r*s*y:=by
  have d:=congrArg derivative h
  rw[derivative_add,dsq81,zero_add,derivative_mul,derivative_mul,dsq81,zero_mul,zero_add,
    derivative_mul,derivative_mul, derivative_mul,dsq81,zero_mul,zero_add,
    derivative_add,derivative_mul,dsq81,mul_zero,add_zero,
    derivative_mul,derivative_mul,dsq81,
    show (r^4).derivative=0 by rw[show r^4=(r^2)^2 by ring,dsq81],
    mul_zero,zero_mul,add_zero,zero_mul,zero_add,derivative_mul] at d
  refine ⟨r*s.derivative*y+r*s*y.derivative-l.derivative*u*r^2*s^2,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 bn)
  unfold wr81
  linear_combination -d
 constructor
 ·intro z
  rw[z,zero_mul,zero_mul,sub_zero,mul_right_comm] at q
  exact ur.pow_right.dvd_of_dvd_mul_right q
 have m:u∣y^2-b^4*r^4*v*s:=by
  use b^2*(l*u*r^2*s^2-r*s*y)
  linear_combination h
 let D:=wr81 u r
 let E:=wr81 v s
 let L:=r^4*E^2-D^2*v*s^3
 have j:u∣b^4*L*r^4:=by
  obtain ⟨k,hk⟩:=q
  obtain ⟨i,hi⟩:=m
  use (b^2*r^4*E+D*s*y)*k+(D*s)^2*i
  change b^2*r^4*E-D*s*y=_ at hk
  unfold L
  linear_combination (b^2*r^4*E+D*s*y)*hk+(D*s)^2*hi
 have w:u∣b^4*L:=ur.pow_right.dvd_of_dvd_mul_right j
 have rad:radical u∣b*L:=(exists_dvd_pow_iff_radical_dvd un).mp
   ⟨4,by rw[mul_pow];exact w.trans (mul_dvd_mul_left _ (dvd_pow_self _ (by decide)))⟩
 have d:divRadical u∣D:=dvd_add (dvd_mul_of_dvd_left (divRadical_dvd_derivative u) _)
  (dvd_mul_of_dvd_left (divRadical_dvd_self u) _)
 have j2:=mul_dvd_mul rad d
 rw[radical_mul_divRadical] at j2
 exact j2
private lemma dwr81 (u r:F[X]):(wr81 u r).natDegree≤u.natDegree+r.natDegree:=
 (natDegree_add_le _ _).trans (max_le
  (natDegree_mul_le.trans (Nat.add_le_add_right (degD81 u) _))
  (natDegree_mul_le.trans (Nat.add_le_add_left (degD81 r) _)))
private lemma kill81 {b l u r v s y:F[X]} (bn:b≠0)(un:u≠0)(ur:IsCoprime u r)
 (vn:v≠0)(sn:s≠0)(h:rel81 b l u r v s y)
 (h₁:b.natDegree+max (4*r.natDegree+2*(v.natDegree+s.natDegree))
   (2*(wr81 u r).natDegree+v.natDegree+3*s.natDegree)+(wr81 u r).natDegree<u.natDegree)
 (h₂:wr81 u r=0→2*b.natDegree+(v.natDegree+s.natDegree)<u.natDegree):
 wr81 u r=0∧wr81 v s=0:=by
 obtain ⟨e,d⟩:=pole81 bn un ur h
 let D:=wr81 u r
 let E:=wr81 v s
 change D=0∧E=0
 by_cases dz:D=0
 ·refine ⟨dz,?_⟩
  by_contra ez
  apply (not_le_of_gt (h₂ dz))
  apply (natDegree_le_of_dvd (e dz) (mul_ne_zero (pow_ne_zero _ bn) ez)).trans
  apply natDegree_mul_le.trans
  rw[natDegree_pow]
  exact Nat.add_le_add_left (dwr81 v s) _
 have j:r^4*E^2=D^2*(s^2*(v*s)):=by
  rw[show D^2*(s^2*(v*s))=D^2*v*s^3 by ring]
  by_contra nz
  apply (not_le_of_gt h₁)
  apply (natDegree_le_of_dvd d (mul_ne_zero (mul_ne_zero bn (sub_ne_zero.mpr nz)) dz)).trans
  apply natDegree_mul_le.trans
  apply Nat.add_le_add_right
  apply natDegree_mul_le.trans
  apply Nat.add_le_add_left
  apply (natDegree_sub_le _ _).trans
  apply max_le_max
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow,natDegree_pow]
   exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (dwr81 v s)) _
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   apply Nat.add_le_add_right
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
 have dj:=congrArg derivative j
 rw[derivative_mul,show (r^4).derivative=0 by rw[show r^4=(r^2)^2 by ring,dsq81],
   dsq81,zero_mul,mul_zero,add_zero,derivative_mul,dsq81,zero_mul,zero_add,
   derivative_mul,dsq81,zero_mul,zero_add,derivative_mul] at dj
 have ez:E=0:=(mul_eq_zero.mp ((mul_eq_zero.mp dj.symm).resolve_left
   (pow_ne_zero 2 dz))).resolve_left (pow_ne_zero 2 sn)
 rw[ez,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at j
 exact False.elim ((mul_ne_zero (pow_ne_zero _ dz)
   (mul_ne_zero (pow_ne_zero _ sn) (mul_ne_zero vn sn))) j.symm)
private lemma descend81 {b l u r v s y:F[X]} (un:u≠0)(rn:r≠0)(sn:s≠0)
 (h:rel81 b l (u^2) (r^2) (v^2) (s^2) y):
 ∃z,rel81 b l u r v s z:=by
 let w:=u*r*s
 let x:=y+b^2*v*s*r^4
 let P:=b^2*(l*w^2+b^2*r^4*(v*s))
 have j:x^2+b^2*w^2*x=P*w^2:=by
  unfold x P w
  unfold rel81 at h
  rw[CharTwo.add_sq]
  linear_combination (norm:=(ring_nf;try simp [CharTwo.two_eq_zero])) h
 have ww:w^2∣x^2:=by
  use P-b^2*x
  linear_combination j
 obtain ⟨z,hz⟩:=(pow_dvd_pow_iff_dvd (by decide:(2:ℕ)≠0)).mp ww
 refine ⟨z,?_⟩
 change z^2+b^2*w*z=P
 apply mul_left_cancel₀ (pow_ne_zero 2 (show w≠0 from mul_ne_zero (mul_ne_zero un rn) sn))
 rw[hz] at j
 linear_combination j
private lemma wrZero81 {u r:F[X]}(cr:IsCoprime u r)(z:wr81 u r=0):
 u.derivative=0∧r.derivative=0:=by
 unfold wr81 at z
 constructor
 ·apply dvd_derivative_iff.mp
  apply cr.dvd_of_dvd_mul_right
  use -r.derivative
  linear_combination z
 ·apply dvd_derivative_iff.mp
  apply cr.symm.dvd_of_dvd_mul_left
  use -u.derivative
  linear_combination z
variable [IsAlgClosed F]
private lemma rt81 (P:F[X]) (h:P.derivative=0): ∃Q,P=Q^2:=by
  have c: ∀n,∃Q:F[X],monomial n (P.coeff n)=Q^2:=by
   intro n
   by_cases f:n%2=0
   ·obtain⟨x,e⟩:=IsAlgClosed.exists_pow_nat_eq (P.coeff n) (show 0<2 by decide)
    exact⟨monomial (n/2) x,by rw[pow_two,monomial_mul_monomial,show n/2+n/2=n by omega,←pow_two,e]⟩
   ·have e:=congrArg (fun z:F[X]=>z.coeff (n-1)) h
    rw[coeff_derivative,←Nat.cast_succ,show Nat.succ (n-1)=n by omega,CharTwo.natCast_eq_mod,
      show n%2=1 by omega,Nat.cast_one,mul_one,coeff_zero,show n-1+1=n by omega] at e
    exact⟨0,by rw[e,map_zero,zero_pow (by decide:(2:ℕ)≠0)]⟩
  have d:∀s:Finset ℕ,∃Q:F[X],(∑n∈s,monomial n (P.coeff n))=Q^2:=by
   intro s
   induction s using Finset.induction_on with
   | empty=> exact⟨0,by simp⟩
   | @insert n s f ih=>
    obtain⟨a,g⟩:=c n
    obtain⟨b,j⟩:=ih
    exact⟨a+b,by rw[Finset.sum_insert f,g,j,CharTwo.add_sq]⟩
  simpa only[←as_sum_support] using d P.support
private lemma hsplit81 {b u r k h f L H:F[X]}{j:ℕ}
 (bn:b≠0)(rn:r≠0)(kn:k≠0)(db:b.natDegree≤53)(df:f.natDegree≤53)
 (eb:b=k*r^(2^j))(eu:b*h+f=k*u^(2^j))
 (hl:h=L+H^(2^j))(dl:L.natDegree=2^j/2):
 b.natDegree+2^j/2≤53 ∧ 2^j*(u-H*r).natDegree+k.natDegree≤53:=by
 let n:=2^j
 have hn:0<n:=by unfold n;positivity
 let t:=u-H*r
 have et:k*t^n=b*L+f:=by
  unfold t n
  rw[CharTwo.sub_eq_add,add_pow_char_pow,mul_pow]
  rw[hl] at eu
  linear_combination (norm:=(ring_nf;try simp [CharTwo.two_eq_zero])) -eu+H^(2^j)*eb
 have kb:b.natDegree=k.natDegree+n*r.natDegree:=by
  rw[eb,natDegree_mul kn (pow_ne_zero _ rn),natDegree_pow]
 have d:b.natDegree+n/2≤53:=by
  by_contra! jR
  have Ln:L≠0:=by intro z;rw[z,natDegree_zero] at dl;change 0=n/2 at dl;omega
  have g:=natDegree_mul bn Ln
  change L.natDegree=n/2 at dl
  have gt:f.natDegree<(b*L).natDegree:=by omega
  have gt':(k*t^n).natDegree=b.natDegree+n/2:=by
   rw[et,natDegree_add_eq_left_of_natDegree_lt gt,g,dl]
  have tn:t≠0:=by
   intro z
   rw[z,zero_pow hn.ne',mul_zero,natDegree_zero] at gt'
   omega
  rw[natDegree_mul kn (pow_ne_zero _ tn),natDegree_pow] at gt'
  rcases le_or_gt t.natDegree r.natDegree with w|w
  ·have:=Nat.mul_le_mul_left n w
   omega
  ·have:=Nat.mul_le_mul_left n (show r.natDegree+1≤t.natDegree from w)
   rw[Nat.mul_add,mul_one] at this
   omega
 refine ⟨d,?_⟩
 change n*t.natDegree+k.natDegree≤53
 by_cases tn:t=0
 ·rw[tn,natDegree_zero,mul_zero];omega
 have q:=(natDegree_add_le (b*L) f).trans
   (max_le (natDegree_mul_le.trans (show b.natDegree+L.natDegree≤53 by rw[dl];exact d)) df)
 rw[←et,natDegree_mul kn (pow_ne_zero _ tn),natDegree_pow] at q
 omega
private lemma wbound81 {u r H:F[X]} (rn:r≠0)(ur:IsCoprime u r)
 (dh:H.derivative.natDegree=0)(nh:H.derivative≠0):
 (wr81 u r).natDegree≤max (2*r.natDegree) ((u-H*r).natDegree+r.natDegree) ∧
 (wr81 u r=0→ r.natDegree+1≤(u-H*r).natDegree):=by
 constructor
 ·have h:wr81 u r=H.derivative*r^2+wr81 (u-H*r) r:=by
   unfold wr81
   rw[derivative_sub,derivative_mul]
   ring_nf
   simp [CharTwo.two_eq_zero]
  rw[h]
  apply (natDegree_add_le _ _).trans
  apply max_le_max _ (dwr81 _ _)
  apply natDegree_mul_le.trans
  rw[dh,natDegree_pow,zero_add]
 ·intro z
  obtain ⟨uz,rz⟩:=wrZero81 ur z
  have q:=natDegree_derivative_le (u-H*r)
  rw[derivative_sub,derivative_mul,uz,rz,mul_zero,add_zero,zero_sub,natDegree_neg,
   natDegree_mul nh rn,dh] at q
  have e:(u-H*r).natDegree≠0:=by
   intro eq
   have t:=derivative_of_natDegree_zero eq
   rw[derivative_sub,derivative_mul,uz,rz,mul_zero,add_zero,zero_sub,neg_eq_zero] at t
   exact mul_ne_zero nh rn t
  omega
private lemma heights81 {B U R V S D T K j:ℕ}
 (hj:j≤6) (b:B+2^j/2≤53)(r:B=K+2^j*R)(t:2^j*T+K≤53)
 (v:2^j*V≤212)(s:2^j*S≤4*B)(d:D≤max (2*R) (T+R)) (u:2048≤2^j*U):
 B+max (4*R+2*(V+S)) (2*D+V+3*S)+D<U ∧
 (R+1≤T→2*B+(V+S)<U) ∧ (R+1≤T→j<6):=by
 interval_cases j <;> norm_num at * <;> omega
private lemma nyZ (η:BF64 →+* F)(xs:List BF64)(j:ℕ)(x:F[X]):
 Fq.leval (C.comp η) xs x=Fq.leval (C.comp η) (xs.take j) x+
 Fq.leval (C.comp η) (xs.drop j) (x^(2^j)):=by
 induction xs generalizing j x with
 | nil=>simp[Fq.leval]
 | cons z xs ih=>
  cases j with
  | zero=>simp[Fq.leval]
  | succ j=>
   rw[List.take_succ_cons,List.drop_succ_cons,Fq.leval,Fq.leval,ih j,
    pow_succ' (2:ℕ) j,pow_mul,add_assoc]
private lemma dtw (η:BF64 →+* F)(xs:List BF64)(j:ℕ)(x:F[X]):
 ∃t:F[X],Fq.leval (C.comp η) xs (x^(2^j))=t^(2^j):=by
 induction xs generalizing x with
 | nil=>exact ⟨0,by simp[Fq.leval]⟩
 | cons z xs ih=>
  obtain ⟨w,hw⟩:=IsAlgClosed.exists_pow_nat_eq (η z) (show 0<2^j by positivity)
  obtain ⟨t,ht⟩:=ih (x^2)
  use C w*x+t
  rw[Fq.leval,add_pow_char_pow,mul_pow,←map_pow,hw,
   show (x^(2^j))^2=(x^2)^(2^j) by rw[←pow_mul,←pow_mul,Nat.mul_comm],ht]
  rfl
private lemma tail81 (η:BF64 →+* F)(j:ℕ)(h:j≤6):
 ∃L H:F[X],linear η aph=L+H^(2^j)∧L.natDegree=2^j/2∧
  H.derivative.natDegree=0∧H.derivative≠0:=by
 have lo:(linear η (aph.take j)).natDegree=2^j/2:=by
  interval_cases j
  ·simp[linear,Fq.leval]
  ·exact Kt η (aph.take 1) 0 (by decide) (by decide+kernel)
  ·exact Kt η (aph.take 2) 1 (by decide) (by decide+kernel)
  ·exact Kt η (aph.take 3) 2 (by decide) (by decide+kernel)
  ·exact Kt η (aph.take 4) 3 (by decide) (by decide+kernel)
  ·exact Kt η (aph.take 5) 4 (by decide) (by decide+kernel)
  ·exact Kt η (aph.take 6) 5 (by decide) (by decide+kernel)
 obtain ⟨z,xs,zs,nz⟩:∃z xs,aph.drop j=z::xs∧z≠0:=by
  interval_cases j <;> exact ⟨_,_,rfl,by decide+kernel⟩
 obtain ⟨w,hw⟩:=IsAlgClosed.exists_pow_nat_eq (η z) (show 0<2^j by positivity)
 have wn:w≠0:=by
  intro zz
  rw[zz,zero_pow (by positivity : (2:ℕ)^j≠0)] at hw
  exact ((map_ne_zero η).mpr nz) hw.symm
 obtain ⟨t,ht⟩:=dtw η xs (j+1) Polynomial.X
 rw[pow_succ (2:ℕ) j,pow_mul,pow_mul] at ht
 refine ⟨linear η (aph.take j),C w*Polynomial.X+t^2,?_,lo,?_⟩
 ·unfold linear
  rw[nyZ η aph j,zs,Fq.leval,add_pow_char_pow,mul_pow,←map_pow,hw,
   show (t^2)^(2^j)=(t^(2^j))^2 by rw[←pow_mul,←pow_mul,Nat.mul_comm],←ht]
  rfl
 ·simp [derivative_mul,dsq81,wn]
private def path81 (b l B Δ:F[X])(j:ℕ):Prop:=
 ∃u r v s k i y:F[X], IsCoprime u r∧IsCoprime v s∧
  b=k*r^(2^j) ∧ B=k*u^(2^j) ∧ b^4=i*s^(2^j) ∧ Δ=i*v^(2^j) ∧ rel81 b l u r v s y
private lemma step81 (η:BF64 →+* F){b l f Δ:F[X]}(bn:b≠0)(dn:Δ≠0)
 (db:b.natDegree≤53)(df:f.natDegree≤53)(dd:Δ.natDegree≤212)
 {j:ℕ}(hj:j≤6)(P:path81 b l (b*linear η aph+f) Δ j):
 j<6∧path81 b l (b*linear η aph+f) Δ (j+1):=by
 obtain ⟨u,r,v,s,k,i,y,ur,vs,eb,eu,es,ev,h⟩:=P
 have dh:=bHJ η
 have hn:linear η aph≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have du:(b*linear η aph+f).natDegree=b.natDegree+2048:=by
  have q:=natDegree_mul bn hn
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega:f.natDegree<(b*linear η aph).natDegree),q,dh]
 have nn:2^j≠(0:ℕ):=by positivity
 have kn:k≠0:=by intro z;rw[z,zero_mul] at eb;exact bn eb
 have rn:r≠0:=by intro z;rw[z,zero_pow nn,mul_zero] at eb;exact bn eb
 have un:u≠0:=by intro z;rw[eu,z,zero_pow nn,mul_zero,natDegree_zero] at du;omega
 have fresh81_in0:i≠0:=by intro z;rw[z,zero_mul] at ev;exact dn ev
 have vn:v≠0:=by intro z;rw[z,zero_pow nn,mul_zero] at ev;exact dn ev
 have sn:s≠0:=by intro z;rw[z,zero_pow nn,mul_zero] at es;exact pow_ne_zero 4 bn es
 have er:b.natDegree=k.natDegree+2^j*r.natDegree:=by
  rw[eb,natDegree_mul kn (pow_ne_zero _ rn),natDegree_pow]
 have ud:2048≤2^j*u.natDegree:=by
  rw[eu,natDegree_mul kn (pow_ne_zero _ un),natDegree_pow] at du
  omega
 have vd:2^j*v.natDegree≤212:=by
  rw[ev,natDegree_mul fresh81_in0 (pow_ne_zero _ vn),natDegree_pow] at dd
  omega
 have sd:2^j*s.natDegree≤4*b.natDegree:=by
  have q:=congrArg natDegree es
  rw[natDegree_mul fresh81_in0 (pow_ne_zero _ sn),natDegree_pow,natDegree_pow] at q
  omega
 obtain ⟨L,H,hl,dl,fresh81_dhh,nh⟩:=tail81 η j hj
 obtain ⟨b₁,b₂⟩:=hsplit81 bn rn kn db df eb eu hl dl
 obtain ⟨w,wn⟩:=wbound81 rn ur fresh81_dhh nh
 obtain ⟨h₁,h₂,h₃⟩:=heights81 hj b₁ er b₂ vd sd w ud
 obtain ⟨z,z'⟩:=kill81 bn un ur vn sn h h₁ (fun e=>h₂ (wn e))
 refine ⟨h₃ (wn z),?_⟩
 obtain ⟨u₀,r₀⟩:=wrZero81 ur z
 obtain ⟨v₀,s₀⟩:=wrZero81 vs z'
 obtain ⟨U,rfl⟩:=rt81 u u₀
 obtain ⟨R,rfl⟩:=rt81 r r₀
 obtain ⟨V,rfl⟩:=rt81 v v₀
 obtain ⟨S,rfl⟩:=rt81 s s₀
 obtain ⟨a,ha⟩:=descend81 (by exact fun e=>un (by rw[e];simp) : U≠0)
   (by exact fun e=>rn (by rw[e];simp) : R≠0) (by exact fun e=>sn (by rw[e];simp) : S≠0) h
 rw[pow_two,pow_two] at ur vs
 refine ⟨U,R,V,S,k,i,a,ur.of_mul_left_left.of_mul_right_left,vs.of_mul_left_left.of_mul_right_left,
  ?_,?_,?_,?_,ha⟩
 all_goals rw[pow_succ' (2:ℕ) j,pow_mul] <;> assumption
private lemma frac81 (a b:F[X])(bn:b≠0):
 ∃u r k:F[X],IsCoprime u r∧a=k*u∧b=k*r:=by
 let k:=EuclideanDomain.gcd a b
 obtain ⟨u,hu⟩:=EuclideanDomain.gcd_dvd_left a b
 obtain ⟨r,hr⟩:=EuclideanDomain.gcd_dvd_right a b
 refine ⟨u,r,k,?_,hu,hr⟩
 have kn:k≠0:=by intro z;change b=k*r at hr;rw[z,zero_mul] at hr;exact bn hr
 refine ⟨gcdA a b,gcdB a b,?_⟩
 apply mul_left_cancel₀ kn
 have eq:k=a*gcdA a b+b*gcdB a b:=EuclideanDomain.gcd_eq_gcd_ab a b
 change a=k*u at hu
 change b=k*r at hr
 linear_combination -eq-gcdA a b*hu-gcdB a b*hr
private lemma b1X {b l B Δ y:F[X]} (bn:b≠0)(h:y^2+b*B*y=l*B^2+Δ):
 path81 b l B Δ 0:=by
 obtain ⟨u,r,k,ur,eu,er⟩:=frac81 B b bn
 obtain ⟨v,s,i,vs,ev,es⟩:=frac81 Δ (b^4) (pow_ne_zero _ bn)
 refine ⟨u,r,v,s,k,i,y*s*r^2,ur,vs,by simpa using er,by simpa using eu,
   by simpa using es,by simpa using ev,?_⟩
 unfold rel81
 rw[er,eu,ev] at h
 rw[er] at es ⊢
 linear_combination s^2*r^4*h-v*s*r^4*es
theorem asStop81 (η:BF64 →+* F) {a b c d f g e p:F[X]}
 (da:a.natDegree≤53)(db:b.natDegree≤53)(dc:c.natDegree≤53)
 (dd:d.natDegree≤53)(df:f.natDegree≤53)(dg:g.natDegree≤53)
 (bn:b≠0)(en:e≠0)(XA:IsCoprime e p)(dn:A67.baf a b c d f g≠0)
 (low:(a*p^2+b*p*e+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0):False:=by
 let h:=linear η aph
 let aa:=a*h+d
 let bb:=b*h+f
 let qq:=c*h+g
 have eq:aa*p^2+bb*p*e+qq*e^2=0:=by unfold aa bb qq;linear_combination low
 have dv:e∣aa*p^2:=by use -(bb*p+qq*e);linear_combination eq
 obtain⟨w,hw⟩:=(XA.pow_right).dvd_of_dvd_mul_right dv
 let zz:=w*p
 have z:zz^2+bb*zz=aa*qq:=by
  apply mul_left_cancel₀ en
  unfold zz
  rw[hw] at eq ⊢
  linear_combination (norm:=(ring_nf;try simp [CharTwo.two_eq_zero])) w*eq
 let yy:=b*zz+(a*g-c*d)
 have rel:yy^2+b*bb*yy=a*c*bb^2+A67.baf a b c d f g:=by
  unfold yy A67.baf
  unfold aa bb qq at z
  unfold bb
  linear_combination (norm:=(ring_nf;try simp [CharTwo.two_eq_zero])) b^2*z
 have ddlt:=A67.hU7 da db dc dd df dg
 let W:=path81 b (a*c) bb (A67.baf a b c d f g)
 have allj:∀j:ℕ,j≤6→W j:=by
  intro j hj
  induction j with
  | zero=>exact b1X bn rel
  | succ j ih=>exact (step81 η bn dn db df ddlt (by omega:j≤6) (ih (by omega))).2
 exact (lt_irrefl 6) (step81 η bn dn db df ddlt (by decide:6≤6) (allj 6 le_rfl)).1
