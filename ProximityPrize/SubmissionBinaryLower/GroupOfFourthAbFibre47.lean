import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGClose47
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthAbFibre47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}(s:f.TD)
lemma iKK(b:f.atD)(e:f.axo)(a:f.urN)
  (p:q=1\/q=2)(v:10000000000<=S.card)(h: ∀i,s.T i=0):
  ∃U:Finset K,∃d:U⊆S,500000000<=U.card/\(f.restrict d).aAR:=by
 rcases s.idH b a p (by omega) h with ⟨U,d,u,o⟩|⟨t,P,m,n,k,c⟩
 ·exact⟨U,d,by omega,o⟩
 obtain⟨g⟩:=t.uux m P n k
 obtain⟨r,⟨l⟩⟩:=g.iOj b.1 a p (by omega)
 obtain⟨j⟩:=adR.frame l (Finset.card_pos.mp (by omega))
 obtain⟨U,us,cap,A,an,ad,jS⟩:=j.pick a p v e
 refine⟨U,us,cap,?_⟩
 by_contra w
 obtain⟨D,dn,dd,dv,du⟩:=t.m0Z us w A jS
 have x:=c l.cap l.dtx
 rw[g.dn,natDegree_pow] at x
 exact j.close (by omega) D A dn an dd ad dv du
end TD
end
end ubr
section
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace ubr
variable {S:Finset K}{q:ℕ}(f:ubr S q)
lemma lSh(b:f.atD)(c:f.axo)(a:f.urN)
  (e:q=1\/q=2)(g:10000000000<=S.card):
  ∃U:Finset K,∃sub:U⊆S,100000000<=U.card/\(f.restrict sub).aAR:=by
 apply f.hSB b a.1 a.2.1 e g
 intro s d
 obtain⟨U,sub,sz,dep⟩:=s.iKK b c a e g d
 exact⟨U,sub,by omega,dep⟩
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}{f:ubr S q}
noncomputable section
namespace TD
variable {s:f.TD}
namespace adR
variable (g:s.adR){r:f.abH}(p:age (s:=s) r)
section
lemma cVx(a κ J:K[X]):
  op a κ J=a*L κ (a*J)+a.derivative^2*J:=by
 rw[u4F]
 unfold L op
 ring
lemma eha(a κ J E:K[X]):
  op (a*E) κ (E*J)=E^3*op a κ J:=by
 have b:L κ (E^2)=E.derivative^2:=by rw[L,ulk,RA,mul_zero,add_zero]
 rw[cVx,cVx,show a*E*(E*J)=E^2*(a*J) by ring,u4F,
  b,RA,zero_mul,add_zero,derivative_mul,add_pow_char _ _ 2]
 linear_combination a^2*E*J*E.derivative^2*CharTwo.two_eq_zero (R:=K[X])
lemma l7L(a κ J:K[X])(b:L κ a=0):
  op a κ (J^2)=(a*J).derivative^2:=by
 have c:L κ (J^2)=J.derivative^2:=by rw[L,ulk,RA,mul_zero,add_zero]
 rw[cVx,u4F,b,c,RA,zero_mul,mul_zero,derivative_mul,add_pow_char _ _ 2]
 ring
lemma jab(a κ b E l m:K[X])(h:E≠0)(k:l≠0)
  (c:L κ (a*E)=0)(e:m^2=b*l*E):
  E*l^2*op a κ (l*b^3)=b^2*(a*l*m).derivative^2:=by
 have g:E*(l*b^3)=(m*b)^2:=by rw[mul_pow,e];ring
 have j:l^2*((a*E)*(m*b))=m^2*(a*l*m):=by
  linear_combination-(a*l*m)*e
 have d:=congrArg derivative j
 rw[derivative_mul,RA,zero_mul,zero_add,derivative_mul (f:=m^2),
  RA,zero_mul,zero_add] at d
 have o:=eha a κ (l*b^3) E
 rw[g,l7L _ _ _ c] at o
 have op:=congrArg (fun x:K[X]=>x^2) d
 rw[mul_pow,mul_pow,e,o] at op
 apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero h k))
 linear_combination op
lemma l7G(a κ b E l m H G t δ n R:K[X])
  (g:E≠0)(h:l≠0)(f:b≠0)(k:t≠0)
  (c:L κ (a*E)=0)(j:m^2=b*l*E)
  (e:(b*t)^4*(G^4*E)=(H*b*t*(R*t+δ*n))^2*op a κ (l*b^3)):
  H*(R*t+δ*n)*(a*l*m).derivative=t*E*l*G^2:=by
 have d:=jab _ _ _ _ _ _ g h c j
 apply DF.eh8
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 f) (pow_ne_zero 2 k))
 linear_combination -E*l^2*e-(H*b*t*(R*t+δ*n))^2*d
end
section
lemma eiC(A β a d M γ m h t:K[X]):
  (A^2*a^2+M*β^2*d^2+γ*m*h*t)^2+M*(A*d+β*a)^4=
  (A^4+M*β^4)*(a^4+M*d^4)+γ^2*m^2*h^2*t^2:=by
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
 ring
lemma lcc(x y M t J:K[X])(e:IsUnit M.derivative)
  (d:x^2+M*y^4=t^4*J):t∣y/\t^2∣x:=by
 have b:=congrArg derivative d
 rw[derivative_add,RA,zero_add,derivative_mul,ufG,
  mul_zero,add_zero,derivative_mul (f:=t^4),ufG,zero_mul,zero_add] at b
 have a:t^4∣y^4:=e.dvd_mul_left.mp ⟨_,b⟩
 have c:t^4∣x^2:=by
  refine⟨J-M*(Classical.choose a),?_⟩
  linear_combination d-M*Classical.choose_spec a
 rw[show t^4=(t^2)^2 by ring] at c
 exact⟨(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp a,
  (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp c⟩
lemma l07(a b E l m A β γ M t v h c d:K[X])
  (k:IsUnit M.derivative)
  (n:γ^2*a*E=A^4+M*β^4)(o:m^2=b*l*E)
  (e:t^2*(l*v)=c^4+M*d^4)
  (g:t^2∣a*v+b*h^2):
  t^2∣d^4/\t∣A*d+β*c/\t^2∣A^2*c^2+M*β^2*d^2+γ*m*h*t:=by
 obtain⟨P,ep⟩:=g
 have j:=congrArg derivative e
 rw[derivative_mul,RA,zero_mul,zero_add,derivative_add,
  ufG,zero_add,derivative_mul (f:=M),ufG,mul_zero,add_zero] at j
 have p:t^2∣d^4:=k.dvd_mul_left.mp ⟨_,j.symm⟩
 refine⟨p,lcc (A^2*c^2+M*β^2*d^2+γ*m*h*t) (A*d+β*c) M t (γ^2*E*l*P) k ?_⟩
 rw[eiC,<-n,<-e,o]
 linear_combination γ^2*E*l*t^2*ep
namespace age
variable (p:age (s:=s) r)
def FF(z:K):=part p.A (C (z^q))
def BB(z:K):=part p.B (C (z^q))
def dd(z:K):=g.hz z+p.BB z
lemma zw(z:K):
  r.l*s.wz z=p.FF z^4+jF*p.BB z^4:=by
 unfold FF BB wz part Mt
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2]
 linear_combination p.eq 0+C (z^q)^4*p.eq 1
lemma LS(z:K):
  g.t^2*(r.l*s.vz z)=p.FF z^4+jF*(p.dd g z)^4:=by
 have e:=p.zw z
 rw[g.fPo] at e
 unfold dd
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,<-r.hl] at *
 linear_combination e-r.l*f.H*(g.hz z)^4*CharTwo.two_eq_zero (R:=K[X])
end age
end
section
open ucb
section
lemma mHf(σ:pX D):
  loc (ugY D)=loc (off σ)*loc (ueL σ):=by
 have a:Disjoint (off σ) (ueL σ):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h g
  exact(Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp g).1
 have e:ugY D=off σ∪ueL σ:=by
  ext x;by_cases g:x∈brW σ<;>simp[ugY,off,ueL,g]
 rw[e,loc,Finset.prod_union a]
 rfl
structure ah5 (g:s.adR)(p:age (s:=s) r)(z:K) where
 hz:z∈S
 aIp:f.bju
 D:kA
 σ:pX D
 w:DF σ
 c:DF.acG w
 unpaid: ¬ uwT D
 nop63: ¬ ujH D
 tail63:fmU D
 a:f.a z=D.gj 2
 b:f.H*f.b z=D.gj 1
 q0:f.c z=D.gj 0
 lh:r.l=loc (low D)
 hh:f.H=loc (off σ)*loc (ueL σ)
 mh1:r.M1 z=Mi D 1
lemma lgV(d:f.bju)(h:f.utM):
  ∃ r:f.abH,∃ wt:ℕ,∃ orders:I->ℕ,∀ t:age (s:=s) r,∀z∈S,∃ y:ah5 g t z,cost y.D+r.l.natDegree=wt/\y.D.k=orders:=by
 obtain⟨_,_,u,wt,orders,h⟩:=h
 refine⟨u,wt+1-5242875+u.l.natDegree,orders,?_⟩
 intro t z m
 obtain⟨D,σ,⟨w,flat,nop,_,_,_,tail⟩,eqwt,ok,a,b,c,h1,_,_,_,_,hh⟩:=h z m
 obtain⟨e⟩:=w.cEA flat
 have n: ¬uwT D:=by
  intro o;apply nop;unfold ujH
  iterate 10 right
  right;left
  unfold uwT at o;omega
 have j:=hh.trans (mHf σ)
 have p:u.l=loc (low D):=by
  apply mul_left_cancel₀ f.hn
  rw[u.hl,aWS σ,j]
  ring
 refine⟨⟨m,d,D,σ,w,e,n,nop,tail,a,b,c,p,j,h1⟩,?_,ok⟩
 change D.W_F+1-5242875+u.l.natDegree=_
 rw[eqwt]
namespace ah5
variable {g:s.adR}{p:age (s:=s) r}{z:K}
variable (y:ah5 g p z)
def A:=y.c.α
def β:=y.c.β
def m:=C y.w.γ*y.c.n
def E:=y.w.E
def Q:=y.w.q
def Δ:=y.w.Δ
def J:=loc (off y.σ)^2*(f.a z*r.l*y.c.n).derivative
lemma an:y.A≠0:=y.c.an
lemma bn:y.β≠0:=y.c.bn
lemma mn:y.m≠0:=mul_ne_zero y.w.γn y.c.nn
lemma en:y.E≠0:=y.w.en
lemma qn:y.Q≠0:=y.w.qn
lemma dn:y.Δ≠0:=y.w.dn
lemma dn':delta y.σ≠0:=uiH _
lemma low:r.l≠0:=by intro n;exact aat (by rw[<-r.hl,n,mul_zero])
include y in
lemma aDh:f.b z≠0:=by
 intro h;apply y.w.m0
 apply mul_left_cancel₀ aat
 rw[<-y.w.mm,<-y.b,h,mul_zero,zero_mul,mul_zero]
lemma mm:y.c.n^2=f.b z*r.l*y.E:=by
 rw[y.c.m2,E]
 congr 1
 apply mul_left_cancel₀ aat
 rw[<-y.w.mm,<-y.b,<-y.lh,<-r.hl]
 ring
lemma aeq:jF.derivative*f.a z*y.E=y.A^4+jF*y.β^4:=by
 rw[A,β,y.c.a4,E,y.a,y.w.md,add_assoc,CharTwo.add_self_eq_zero,add_zero]
lemma beq:y.m^2=jF.derivative*(f.b z*r.l*y.E):=by
 rw[m,mul_pow,<-map_pow,y.w.mg,<-y.w.md,y.mm]
lemma qeq:y.Q^2=(f.a z*(f.H*f.b z)).derivative:=by rw[y.a,y.b];exact y.w.q2
lemma qmu:y.Q*r.l*y.E=y.c.n*y.A^2:=by rw[y.lh];exact y.c.qh
lemma qd:y.Δ∣y.Q:=⟨_,y.w.qd⟩
lemma dd2:y.Δ^2=delta y.σ:=y.w.dd
lemma first:g.t∣y.A*(p.dd g z)+y.β*p.FF z /\
  g.t^2∣y.A^2*p.FF z^2+jF*y.β^2*(p.dd g z)^2+y.m*g.hz z*g.t:=by
 have md:IsUnit jF.derivative:=by
  rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have b:(C y.w.γ)^2*f.a z*y.E=y.A^4+jF*y.β^4:=by
  rw[<-map_pow,y.w.mg,<-y.w.md,y.aeq]
 have e:=s.aXf z y.hz
 rw[g.dn,g.boy] at e
 exact(l07 _ _ _ _ _ _ _ _ _ _ _ _ _ _ md b y.mm (p.LS g z) e).2
end ah5
end
section
lemma lPN(M a β α κ:K[X])(μ:K)(c:μ≠0)
  (b:hasseDeriv 2 M=κ*M.derivative)(e:C μ*a=α^4+M*β^4):
  L κ a=0:=by
 apply mul_left_cancel₀ (C_ne_zero.mpr c)
 rw[mul_zero]
 have z:=congrArg (L κ) e
 unfold L at *
 simp only[map_add,unR,uku,derivative_mul,ufG,
  derivative_C,show hasseDeriv 2 (C μ)=0 by simp[hasseDeriv_C],b,zero_mul,mul_zero,zero_add,add_zero] at z
 linear_combination z+κ*M.derivative*β^4*CharTwo.two_eq_zero (R:=K[X])
namespace ah5
variable {g:s.adR}{p:age (s:=s) r}{z:K}
variable (y:ah5 g p z)
lemma phase:
  y.J*(y.σ.R*g.t+delta y.σ*g.nz z)=g.t*y.E*jF:=by
 have d:jF.derivative≠0:=by rw[y.w.md];exact C_ne_zero.mpr y.w.mn
 have k:g.κ=y.w.κ:=mul_right_cancel₀ d (g.mh.symm.trans y.w.mh)
 have e:L g.κ (f.a z*y.E)=0:=by
  apply lPN jF _ y.β y.A _ y.w.μ y.w.mn g.mh
  rw[<-mul_assoc,<-y.w.md,y.aeq]
 have c:=g.gyV r y.aIp z y.hz y.aDh y.σ y.a y.b y.q0 y.mh1
 rw[k,y.w.oe,<-k,ad4] at c
 have d:=l7G (f.a z) g.κ _ y.E _ _ _ _ _ _ _ _ y.en
  (low (r:=r)) y.aDh g.tn e y.mm c
 apply mul_left_cancel₀ f.hn
 rw[J,<-r.hl]
 rw[y.hh] at d ⊢
 linear_combination loc (off y.σ)^2*d
lemma jn:y.J≠0:=by
 intro e
 have n:=y.phase
 rw[e,zero_mul] at n
 exact(mul_ne_zero (mul_ne_zero g.tn y.en) aat) n.symm
lemma jd:y.J.derivative=0:=by rw[J,derivative_mul,RA,
  ukK,mul_zero,zero_mul,zero_add]
lemma hV2:
  delta y.σ*y.J*f.H*g.hz z=g.t*(y.E*jF+y.J*(y.σ.R+delta y.σ*f.msg z)):=by
 have e:=y.phase
 rw[nz] at e
 linear_combination e-(g.t*y.J*(y.σ.R+delta y.σ*f.msg z))*CharTwo.two_eq_zero (R:=K[X])
lemma hWN:
  g.t^2*r.l^4*(part s.V (C (z^q)^4)).derivative=
   jF^2*jF.derivative*p.FF z^4:=by
 have a:jF^3*(p.FF z^4+jF*p.BB z^4)=
   (r.l*g.nz z)^4+g.t^2*r.l^4*part s.V (C (z^q)^4):=by
  rw[<-p.zw,<-r.hl]
  linear_combination r.l^4*g.dD0 z
 rw[show jF^3*(p.FF z^4+jF*p.BB z^4)=
   (jF^2*jF)*p.FF z^4+(jF*p.BB z)^4 by ring] at a
 have e:=congrArg derivative a
 rw[derivative_add,ufG,add_zero,derivative_mul,ufG,mul_zero,
  add_zero,derivative_mul,RA,zero_mul,zero_add,derivative_add,
  ufG,zero_add,derivative_mul (f:=g.t^2*r.l^4),
  derivative_mul (f:=g.t^2),RA,ufG,mul_zero,zero_mul,
  zero_add,zero_mul,zero_add] at e
 exact e.symm
lemma residue:
  delta y.σ*(Mi y.D 2*part s.V (C (z^q)^4)+Mi y.D 1*(g.nz z)^2+g.t^2*Mi y.D 0)=
  f.a z*y.σ.R*(part s.V (C (z^q)^4)).derivative:=by
 have e:y.D.gj 2*y.σ.R*part s.V (C (z^q)^4)+y.D.gj 1*y.σ.R*(g.nz z)^2 =
   g.t^2*(y.D.gj 0*y.σ.R):=by
  rw[<-y.a,<-y.b,<-y.q0]
  linear_combination y.σ.R*g.hRK z y.hz
 have c:=congrArg derivative e
 rw[derivative_add,derivative_mul,uk2,derivative_mul (f:=y.D.gj 1*y.σ.R),
  uk2,RA,mul_zero,add_zero,derivative_mul (f:=g.t^2),
  RA,zero_mul,zero_add,uk2] at c
 rw[y.a]
 unfold Mi delta
 linear_combination -c+(y.σ.p.comp (X^2)*((y.D.Pj 2).comp (X^2)*part s.V (C (z^q)^4)+(y.D.Pj 1).comp (X^2)*(g.nz z)^2))*CharTwo.two_eq_zero (R:=K[X])
end ah5
end
section
structure bnT where
 l:K[X]
 m:K[X]
 ln:l.natDegree<4
 eq:jF=l+m^4
lemma jUc:Nonempty bnT:=by
 obtain⟨l,m,_,ln,_,eq⟩:=usP 2 (by decide)
 exact⟨⟨l,m,ln,eq⟩⟩
namespace ah5
variable {g:s.adR}{p:age (s:=s) r}{z:K}
variable (y:ah5 g p z)
def u(k:bnT):=y.A+k.m*y.β
lemma lo(k:bnT):
  jF.derivative*f.a z*y.E=y.u k^4+k.l*y.β^4:=by
 rw[y.aeq,u,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,k.eq];ring
lemma bIW:
  (f.a z).natDegree<=382597/\r.l.natDegree<=122083/\y.E.natDegree<=158457 /\
  (DF.akY (f.a z)).natDegree<=96157 /\
  (DF.akY (f.a z)).natDegree+2*y.E.natDegree<=325536/\cost y.D<=382597:=by
 obtain⟨_,c,e,_,_,t,_,g,_⟩:=y.w.u4d y.unpaid
 rw[y.a]
 exact⟨(afM _).1.trans t,r.ld,e,c,g,t⟩
lemma meT(k:bnT):
  4*(y.u k).natDegree+2097163+8*y.D.n3<=8*(cost y.D+r.l.natDegree):=by
 have b:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,E,β,<-y.w.js,y.c.jj,<-pow_mul]
 have e:=congrArg natDegree b
 rw[natDegree_pow] at e
 have d:=natDegree_derivative_le (f.a z*y.E)
 have o:=natDegree_mul_le (p:=f.a z) (q:=y.E)
 have m:=natDegree_mul_le (p:=jF.derivative*f.a z) (q:=y.E)
 have g:=natDegree_mul_le (p:=jF.derivative) (q:=f.a z)
 have j:jF.derivative.natDegree=0:=by rw[y.w.md,natDegree_C]
 rw[j] at g
 have lo:y.u k^4=jF.derivative*f.a z*y.E+k.l*y.β^4:=by
  rw[y.lo k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have u:=natDegree_add_le (jF.derivative*f.a z*y.E) (k.l*y.β^4)
 rw[<-lo,natDegree_pow] at u
 have h:=natDegree_mul_le (p:=k.l) (q:=y.β^4)
 rw[natDegree_pow] at h
 have l:=k.ln
 have a:=(afM y.D).1
 rw[<-y.a] at a
 have n:=y.w.cap.syz
 have raw:=y.w.cap.raw
 rw[<-y.lh] at n raw
 unfold E at *
 omega
lemma dLG(k:bnT):
  (y.u k).natDegree<=135264/\y.β.natDegree<=135264 /\
  4*y.A.natDegree=2097152+4*y.β.natDegree:=by
 obtain⟨a,_,e,_⟩:=y.bIW
 have b:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,E,β,<-y.w.js,y.c.jj,<-pow_mul]
 have g:4*y.β.natDegree<=541054:=by
  rw[<-natDegree_pow,b]
  exact((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans (Nat.add_le_add a e))
 have d:jF.derivative.natDegree=0:=by rw[y.w.md,natDegree_C]
 have s:(jF.derivative*f.a z*y.E).natDegree<=541054:=by
  refine natDegree_mul_le.trans (Nat.add_le_add (show (jF.derivative*f.a z).natDegree<=382597 from ?_) e)
  exact natDegree_mul_le.trans (by rw[d,zero_add];exact a)
 have v:=cRf _ _ _ y.aeq (s.trans (by decide)) y.bn
 have lo:y.u k^4=jF.derivative*f.a z*y.E+k.l*y.β^4:=by
  rw[y.lo k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have u:=natDegree_add_le (jF.derivative*f.a z*y.E) (k.l*y.β^4)
 rw[<-lo,natDegree_pow] at u
 have h:=natDegree_mul_le (p:=k.l) (q:=y.β^4)
 rw[natDegree_pow] at h
 have l:=k.ln
 exact⟨by omega,by omega,v.2⟩
lemma glg{F:Type*} [Field F]{a b e:F[X]}(d0:e∣a*b)(d1:e∣a.derivative*b):
  e∣DF.akY a*b:=by
 rw[DF.akY,EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm a,
   mul_right_comm a.derivative]
 exact dvd_add (dvd_mul_of_dvd_left d0 _) (dvd_mul_of_dvd_left d1 _)
lemma eKl{F:Type*} [Field F](a:F[X]):DF.akY a∣a:=EuclideanDomain.gcd_dvd_left _ _
lemma hGN{F:Type*} [Field F](a:F[X]):∃ u v:F[X],DF.akY a=a*u+a.derivative*v:=by
 exact⟨_,_,EuclideanDomain.gcd_eq_gcd_ab _ _⟩
lemma cEn{F:Type*} [Field F]{a:F[X]}(b:a≠0):DF.akY a≠0:=by
 intro n
 exact b (zero_dvd_iff.mp (n ▸ eKl a))
lemma k2m(k:bnT)(e:K[X])(m:e∣y.u k)(db:e∣y.β):
  e.natDegree<=64105/\3*e.natDegree<=(DF.akY (y.D.gj 2)).natDegree+y.E.natDegree:=by
 obtain⟨_,_,_,_,cap,_⟩:=y.bIW
 have u:IsUnit jF.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have d:e^4∣f.a z*y.E:=u.dvd_mul_left.mp (by
  rw[<-mul_assoc,y.lo k];exact dvd_add (pow_dvd_pow_of_dvd m _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db _) _))
 have n:e^4∣(f.a z*y.E).derivative:=by
  obtain⟨a,ea⟩:=d
  rw[ea,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have s:e^4∣(f.a z).derivative*y.E^2:=by
  have:=dvd_sub (dvd_mul_of_dvd_right n y.E) (dvd_mul_of_dvd_left d y.E.derivative)
  rw[derivative_mul,show y.E*((f.a z).derivative*y.E+f.a z*y.E.derivative)-
   f.a z*y.E*y.E.derivative=(f.a z).derivative*y.E^2 by ring] at this
  exact this
 have A:e^4∣f.a z*y.E^2:=by rw[pow_two,<-mul_assoc];exact dvd_mul_of_dvd_left d _
 have t:=glg A s
 have c:=cEn (f.an z y.hz)
 have h:=natDegree_le_of_dvd t (mul_ne_zero c (pow_ne_zero _ y.en))
 rw[natDegree_mul c (pow_ne_zero _ y.en),natDegree_pow,natDegree_pow] at h
 have j:e^3∣f.a z*y.E:=dvd_trans (pow_dvd_pow _ (show 3<=4 from by decide)) d
 have p:e^3∣(f.a z).derivative*y.E:=by
  let i:=algebraMap K (AlgebraicClosure K)
  have an:=f.an z y.hz
  have en:e≠0:=by
   intro o
   rw[o,zero_pow (by decide:4≠0)] at d
   exact mul_ne_zero an y.en (zero_dvd_iff.mp d)
  apply utX i (pow_ne_zero _ en)
  intro x r
  have v:=agM i x (mul_ne_zero an y.en) d
  rw[Qg i x en,Kh i x an y.en] at v
  have g:=left_ne_zero_of_mul r
  have b:=(a4 i x (f.a z)).deriv g
  have a:=FM i x (f.a z).derivative
  have l:=FM i x y.E
  rw[Qg i x en,Kh i x g y.en]
  omega
 have q:=natDegree_le_of_dvd (glg j p) (mul_ne_zero c y.en)
 rw[natDegree_mul c y.en,natDegree_pow] at q
 rw[y.a] at q h
 exact⟨(y.w.lWR y.unpaid _ q h).1,q⟩
end ah5
end
namespace ah5
variable {g:s.adR}{p:age (s:=s) r}{z:K}
variable (y:ah5 g p z)
lemma rd:
  y.σ.R.natDegree<=2*y.Δ.natDegree+1048575+aoO y.σ:=by
 have e:=congrArg natDegree y.dd2
 rw[natDegree_pow] at e
 unfold aoO
 norm_num[wY] at *
 omega
lemma gaR(k:bnT):
  2*y.m.natDegree+4*y.β.natDegree+aoO y.σ<=2*(cost y.D+r.l.natDegree+y.E.natDegree):=by
 obtain⟨a,l,e,_,_,t⟩:=y.bIW
 obtain⟨_,_,u⟩:=y.dLG k
 have q:=congrArg natDegree y.qmu
 rw[natDegree_mul (mul_ne_zero y.qn (low (r:=r))) y.en,natDegree_mul y.qn (low (r:=r)),
  natDegree_mul y.c.nn (pow_ne_zero _ y.an),natDegree_pow] at q
 have H:y.m.natDegree=y.c.n.natDegree:=by rw[m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
 have G:2*y.Q.natDegree+aoO y.σ<=2097152+2*cost y.D:=by
  obtain⟨a,b,c⟩:=afM y.D
  by_cases h:aoO y.σ=0
  ·have A:=natDegree_derivative_le (y.D.gj 2*y.D.gj 1)
   rw[<-y.w.q2,natDegree_pow] at A
   have g:=natDegree_mul_le (p:=y.D.gj 2) (q:=y.D.gj 1)
   unfold Q
   norm_num[wY] at b
   omega
  have C:y.σ.R≠0:=by intro n;apply h;rw[aoO,n,natDegree_zero];omega
  have J:y.σ.R.natDegree=(delta y.σ).natDegree+1048575+aoO y.σ:=by
   unfold aoO at *
   norm_num[wY] at *
   omega
  have B:y.Q^2*y.σ.R=delta y.σ*(y.D.gj 2*Mi y.D 1+y.D.gj 1*Mi y.D 2):=by
   rw[Q,y.w.q2,derivative_mul]
   have j:=uk2 y.σ 1
   have o:=uk2 y.σ 2
   rw[derivative_mul] at j o
   unfold delta Mi
   linear_combination y.D.gj 2*j+y.D.gj 1*o-y.D.gj 2*y.D.gj 1*y.σ.R.derivative*CharTwo.two_eq_zero (R:=K[X])
  have f:=natDegree_mul_le (p:=delta y.σ) (q:=y.D.gj 2*Mi y.D 1+y.D.gj 1*Mi y.D 2)
  rw[<-B,natDegree_mul (pow_ne_zero _ y.qn) C,natDegree_pow] at f
  have d:=natDegree_add_le (y.D.gj 2*Mi y.D 1) (y.D.gj 1*Mi y.D 2)
  have x:=natDegree_mul_le (p:=y.D.gj 2) (q:=Mi y.D 1)
  have z:=natDegree_mul_le (p:=y.D.gj 1) (q:=Mi y.D 2)
  have s:=y.D.ulA 1
  have v:=y.D.ulA 2
  norm_num[Mi,ujX,wY,cost] at f x z d a b t s v ⊢
  omega
 omega
lemma u7Z(k:bnT):
  2*y.Δ.natDegree+aoO y.σ<=765193 /\
  2*y.J.natDegree+4*y.Δ.natDegree+3*aoO y.σ+4*y.β.natDegree+8*y.D.n3+10<=
  8*(cost y.D+r.l.natDegree)+2*y.E.natDegree:=by
 have short:=y.w.cap.short
 have b:=y.w.width63
 rw[<-y.lh] at b
 have v:=(y.w.u4d y.unpaid).2.2.2.2.1
 have l:=y.w.cap.syz
 rw[<-y.lh,<-y.dd2,natDegree_pow] at l
 rw[<-y.lh] at short
 have a:=(afM y.D).1
 rw[<-y.a] at a
 have m:=y.gaR k
 have d:y.m.natDegree=y.c.n.natDegree:=by rw[ah5.m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
 have j:=natDegree_mul_le (p:=loc (off y.σ)^2) (q:=(f.a z*r.l*y.c.n).derivative)
 change y.J.natDegree<=_ at j
 rw[natDegree_pow] at j
 have s:=natDegree_derivative_le (f.a z*r.l*y.c.n)
 have x:=natDegree_mul_le (p:=f.a z*r.l) (q:=y.c.n)
 have e:=natDegree_mul_le (p:=f.a z) (q:=r.l)
 constructor<;>omega
lemma EV{B κ:ℕ}(k:bnT)(e:2*(g.nz z).natDegree+B+2*r.l.natDegree<=2097148+4*κ):
  (1048577+y.E.natDegree<=y.J.natDegree+2*y.Δ.natDegree+aoO y.σ /\
    4*y.β.natDegree+aoO y.σ+2097164+8*y.D.n3<=8*(cost y.D+r.l.natDegree)) \/
  (2097156+2*(g.t.natDegree+r.l.natDegree)+B+2*y.E.natDegree<=2*y.J.natDegree+4*y.Δ.natDegree+4*κ):=by
 have d:=natDegree_mul_le (p:=y.J) (q:=y.σ.R*g.t+delta y.σ*g.nz z)
 rw[y.phase,natDegree_mul (mul_ne_zero g.tn y.en) aat,
  natDegree_mul g.tn y.en,UZ] at d
 have a:=natDegree_add_le (y.σ.R*g.t) (delta y.σ*g.nz z)
 have b:=natDegree_mul_le (p:=y.σ.R) (q:=g.t)
 have c:=natDegree_mul_le (p:=delta y.σ) (q:=g.nz z)
 rw[<-y.dd2,natDegree_pow] at c
 rw[<-y.dd2] at a d
 have r:=y.rd
 have w:=y.u7Z k
 omega
end ah5
section
structure Measure (t B j d o β m w k l v:ℤ):Prop where
 nn:0<=o/\0<=B/\0<=w/\0<=m/\0<=v/\0<=l
 tcap:2*t+B<=4*k
 bcap:2*B+l+2097156<=8*k
 dcap:2*d+o+4*v+5<=2*k
 bdcap:β<=135264
 wcap:4*w+2097156+B<=2*t+4*k
 lower:(1048577+m<=j+2*d+o/\4*β+o+2097164+8*v<=8*k)\/2097156+2*t+B+2*m<=2*j+4*d+4*k
 aKA:k<=382597/\l<=122083/\m<=158457/\3*v<=m
 wid:1000*k+266*l<=319953000+1186*v
 joint:m+2097166+8*v<=7*k+l
 u7Z:2*j+4*d+3*o+4*β+8*v+10<=8*k+2*m
end
section
lemma l1e(a b l t d g M h v c:K[X])(n:t≠0)
  (j:t^2*(l*v)=g^4+M*d^4)(k:t^2∣a*v+b*h^2)
  (f:t∣c*g)(e:t∣c*d):t^2∣l*b*c^4*h^2:=by
 have m:t^2∣l*v*c^4:=by
  apply(mul_dvd_mul_iff_left (pow_ne_zero 2 n)).mp
  rw[<-mul_assoc,j,show t^2*t^2=t^4 by ring,
   show (g^4+M*d^4)*c^4=(c*g)^4+M*(c*d)^4 by ring]
  exact dvd_add (pow_dvd_pow_of_dvd f _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd e _) _)
 have:=dvd_sub (dvd_mul_of_dvd_left k (l*c^4)) (dvd_mul_of_dvd_left m a)
 rw[show (a*v+b*h^2)*(l*c^4)-l*v*c^4*a=l*b*c^4*h^2 by ring] at this
 exact this
variable {F:Type*} [Field F](i:K →+* F)(x:F)
lemma hVX(x1 x2 k a w:K[X])(j:x1≠0)(c:k≠0)
  (l:x1*x2=k*(a+w))(f:a≠0)
  (h:GF i x w (v4 i x a+1)):
  x2≠0/\v4 i x x1+v4 i x x2=v4 i x k+v4 i x a:=by
 have u:a+w≠0:=by
  intro e
  have d:=(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
  rw[d] at h
  exact(by have:=h f;omega)
 have n:x2≠0:=right_ne_zero_of_mul (l.symm ▸ mul_ne_zero c u)
 have v:v4 i x (a+w)=v4 i x a:=by
  by_cases g:w=0
  ·rw[g,add_zero]
  have b:=h g
  rw[(a1B i x u f g rfl).2 (by omega)]
  omega
 rw[<-Kh i x j n,l,Kh i x c u,v]
 exact⟨n,rfl⟩
namespace ah5
variable {g:s.adR}{p:age (s:=s) r}{z:K}
variable (y:ah5 g p z)
lemma cxC:v4 i x y.J%2=0:=by
 obtain⟨a,b⟩:=(uiP _).mp y.jd
 have n:a≠0:=fun h=>y.jn (by rw[b,h,zero_pow (by decide:2≠0)])
 rw[b,Qg i x n]
 omega
lemma dDc(c:v4 i x jF+v4 i x y.E< v4 i x y.J):
  g.hz z≠0/\v4 i x g.t+v4 i x y.E+v4 i x r.l=
   2*v4 i x y.Δ+v4 i x y.J+v4 i x (g.hz z):=by
 have e:=y.hV2
 have a:GF i x (y.J*(y.σ.R+delta y.σ*f.msg z)) (v4 i x (y.E*jF)+1):=by
  rw[Kh i x y.en aat]
  exact((a4 i x y.J).mul (PY i x _)).weaken (by omega)
 obtain⟨n,b⟩:=hVX i x _ _ _ _ _ (mul_ne_zero (mul_ne_zero y.dn' y.jn) f.hn)
  g.tn e (mul_ne_zero y.en aat) a
 rw[Kh i x (mul_ne_zero y.dn' y.jn) f.hn,Kh i x y.dn' y.jn,
  <-y.dd2,Qg i x y.dn,Kh i x y.en aat,<-r.hl,Kh i x f.hn (low (r:=r))] at b
 exact⟨n,by omega⟩
lemma high(high:v4 i x jF+v4 i x y.E< v4 i x y.J)
  {a:K[X]}(c:a≠0)
  (j:g.t∣a*p.FF z)(dd:g.t∣a*p.dd g z):
  2*v4 i x y.J+4*v4 i x y.Δ <=
   4*v4 i x a+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 obtain⟨hn,hc⟩:=y.dDc i x high
 have e:=s.aXf z y.hz
 rw[g.dn,g.boy] at e
 have h:=l1e _ _ _ _ _ _ _ _ _ _ g.tn (p.LS g z) e j dd
 have l:=low (r:=r)
 have d:=agM i x (mul_ne_zero (mul_ne_zero (mul_ne_zero l y.aDh) (pow_ne_zero _ c))
  (pow_ne_zero _ hn)) h
 rw[Qg i x g.tn,Kh i x (mul_ne_zero (mul_ne_zero l y.aDh) (pow_ne_zero _ c)) (pow_ne_zero _ hn),
  Kh i x (mul_ne_zero l y.aDh) (pow_ne_zero _ c),Kh i x l y.aDh,Qg i x c,Qg i x hn] at d
 omega
end ah5
end
section
variable {F:Type*} [Field F](i:K →+* F)(x:F)
namespace ah5
variable {g:s.adR}{p:age (s:=s) r}{z:K}
variable (y:ah5 g p z)
lemma vmn:v4 i x y.m=v4 i x y.c.n:=by rw[m,Kh i x y.w.γn y.c.nn,aUp,zero_add]
lemma vmb:2*v4 i x y.m=v4 i x (f.b z)+v4 i x r.l+v4 i x y.E:=by
 have e:=congrArg (v4 i x) y.mm
 rw[Qg i x y.c.nn,Kh i x (mul_ne_zero y.aDh (low (r:=r))) y.en,
  Kh i x y.aDh (low (r:=r)),<-y.vmn i x] at e
 exact e
lemma vqa:4*v4 i x y.A+v4 i x (f.b z) =
  v4 i x (f.a z*(f.H*f.b z)).derivative+v4 i x r.l+v4 i x y.E:=by
 have e:=congrArg (v4 i x) y.qmu
 rw[Kh i x (mul_ne_zero y.qn (low (r:=r))) y.en,Kh i x y.qn (low (r:=r)),
  Kh i x y.c.nn (pow_ne_zero _ y.an),Qg i x y.an,<-y.vmn i x] at e
 rw[<-y.qeq,Qg i x y.qn]
 have:=y.vmb i x
 omega
lemma va:v4 i x (f.a z)+v4 i x y.m<=v4 i x y.J+1:=by
 have u:=((PY i x (loc (off y.σ)^2)).mul
  (((a4 i x (f.a z)).mul (PY i x r.l)).mul (a4 i x y.c.n)).deriv)
 rw[y.vmn i x];have h:=u y.jn;unfold J;omega
lemma vj:v4 i x y.J<=v4 i x g.t+v4 i x y.E+v4 i x jF:=by
 have a:y.J∣g.t*y.E*jF:=⟨_,y.phase.symm⟩
 have h:=agM i x (mul_ne_zero (mul_ne_zero g.tn y.en) aat) a
 rw[Kh i x (mul_ne_zero g.tn y.en) aat,Kh i x g.tn y.en] at h;exact h
lemma l4i(B:v4 i x g.t=0)(A:v4 i x jF=0)(d:0< v4 i x y.Δ):
  2*v4 i x (f.a z)+2*v4 i x y.σ.R+2*v4 i x y.J<=
   3*v4 i x y.E+2*v4 i x (DF.akY (f.a z)):=by
 have k:0< v4 i x (delta y.σ):=by rw[<-y.dd2,Qg i x y.dn];omega
 obtain⟨rn,rp⟩:=bHI i x y.σ k
 have an:=f.an z y.hz
 have s:v4 i x (f.a z)-1<=v4 i x (DF.akY (f.a z)):=by
  apply(show GF i x (DF.akY (f.a z)) (v4 i x (f.a z)-1) from ?_) (cEn an)
  obtain⟨g₁,g₂,h₁⟩:=hGN (f.a z)
  rw[h₁]
  apply GF.add
  ·apply GF.weaken ((a4 i x (f.a z)).mul (PY i x _))
   omega
  apply GF.weaken ((a4 i x (f.a z)).deriv.mul (PY i x _))
  omega
 have q:=FM i x (DF.akY (f.a z))
 have c:v4 i x y.J+v4 i x y.σ.R<=v4 i x y.E:=by
  have h:GF i x (y.σ.R*g.t+delta y.σ*g.nz z) (v4 i x y.σ.R):=by
   apply GF.add
   ·apply GF.weaken ((a4 i x y.σ.R).mul (PY i x g.t))
    omega
   apply GF.weaken ((a4 i x (delta y.σ)).mul (PY i x (g.nz z)))
   omega
  have v:=(a4 i x y.J).mul h
  rw[y.phase] at v
  have b:=v (mul_ne_zero (mul_ne_zero g.tn y.en) aat)
  rw[Kh i x (mul_ne_zero g.tn y.en) aat,Kh i x g.tn y.en] at b
  omega
 have a:=y.va i x
 have j:=y.vj i x
 have m:=FM i x y.m
 have n:=FM i x (f.a z)
 have e:=FM i x y.E
 by_cases u:2<=v4 i x y.E
 ·omega
 have:=y.cxC i x
 have w:=y.vmb i x
 have:=FM i x (f.b z)
 have:=FM i x r.l
 have o:=cT2 i x y.σ k
 rw[<-y.a] at o
 have p:=FM i x y.σ.R
 omega
lemma esu:delta y.σ∣f.a z*y.σ.R*(jF^2*p.FF z^4):=by
 have b:IsUnit jF.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 apply b.dvd_mul_left.mp
 rw[show jF.derivative*(f.a z*y.σ.R*(jF^2*p.FF z^4))=
  g.t^2*r.l^4*(f.a z*y.σ.R*(part s.V (C (z^q)^4)).derivative) by
   linear_combination -(f.a z*y.σ.R)*(hWN (g:=g) (p:=p) (z:=z))]
 rw[<-y.residue]
 exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
lemma fze(k:v4 i x g.t=0)(j:v4 i x jF=0)(e:p.FF z≠0):
  4*v4 i x y.Δ+2*v4 i x y.J<=8*v4 i x (p.FF z)+3*v4 i x y.E+2*v4 i x (DF.akY (f.a z)):=by
 have l:=FM i x (DF.akY (f.a z))
 by_cases d:0< v4 i x y.Δ
 case neg=>have:=FM i x (p.FF z);have h:=FM i x y.E;have:=y.vj i x;omega
 have r:=(bHI i x y.σ (by rw[<-y.dd2,Qg i x y.dn];omega)).1
 have an:=f.an z y.hz
 have c:=pow_ne_zero 2 aat
 have b:=pow_ne_zero 4 e
 have a:=agM i x (mul_ne_zero (mul_ne_zero an r) (mul_ne_zero c b)) y.esu
 rw[<-y.dd2,Qg i x y.dn,Kh i x (mul_ne_zero an r) (mul_ne_zero c b),
   Kh i x an r,Kh i x c b,Qg i x e,Qg i x aat] at a
 have h:=y.l4i i x k j d
 omega
end ah5
end
section
lemma lYF(a b c t n v P Q R:K[X])
  (d:a*v+b*n^2=t^2*c)
  (p:P^2=(a*c).derivative)
  (q:Q^2=(a*b).derivative)
  (r:R^2=(b*c).derivative):
  t^4*(P^2+Q*R)^2=Q^4*(n^4+t^2*v)+Q^2*a*b*t^2*v.derivative+a^4*v.derivative^2:=by
 have h:(a*b)*n^2+a^2*v=t^2*(a*c):=by linear_combination a*d
 have j:(a*b)*v+b^2*n^2=t^2*(b*c):=by linear_combination b*d
 have e:=congrArg derivative h
 have g:=congrArg derivative j
 rw[derivative_add,derivative_mul (f:=a*b),<-q,RA,mul_zero,add_zero,
  derivative_mul (f:=a^2),RA,zero_mul,zero_add,
  derivative_mul (f:=t^2),RA,zero_mul,zero_add,<-p] at e
 rw[derivative_add,derivative_mul (f:=a*b),<-q,derivative_mul (f:=b^2),
  RA,RA,zero_mul,mul_zero,zero_add,add_zero,
  derivative_mul (f:=t^2),RA,zero_mul,zero_add,<-r] at g
 have E:=congrArg (fun x:K[X]=>x^2) e
 change (Q^2*n^2+a^2*v.derivative)^2=(t^2*P^2)^2 at E
 rw[add_pow_char _ _ 2] at E
 rw[add_pow_char _ _ 2]
 linear_combination -E-Q^2*t^2*g
lemma lYE(a b t N W V c A G μ q l H:K[X])(j:N≠0)
  (f:H*l=N)(g:l*W=c^4)
  (d:t^2*l^4*V=N^2*μ*c^4)
  (h:t^4*(H^2*A)^2=q^4*(H^3*W)+q^2*a*(H*b)*t^2*V+a^4*V^2)
  (k:(q*l)^2=μ*a*(b*l)+N*G^2):
  (t^4*l^2*A)^2=(q*l*G*c^2*t^2)^2+μ^2*a^4*c^8:=by
 have x:t^4*l^8*(H^3*W)=t^4*l^4*N^3*c^4:=by rw[<-f,<-g];ring
 have y:t^4*l^8*(q^2*a*(H*b)*t^2*V)=t^4*l^3*q^2*a*b*N^3*μ*c^4:=by
  rw[<-f] at d ⊢
  linear_combination t^4*l^4*q^2*a*(H*b)*d
 have m:t^4*l^8*V^2=N^4*μ^2*c^8:=by
  rw[show t^4*l^8*V^2=(t^2*l^4*V)^2 by ring,d];ring
 have e:(q*l)^2+μ*a*(b*l)=N*G^2:=by
  rw[k,add_comm (μ*a*(b*l)),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have z:l^8*H^4=l^4*N^4:=by rw[<-f];ring
 apply mul_left_cancel₀ (pow_ne_zero 4 j)
 linear_combination t^4*l^8*h+q^4*x+y+a^4*m-t^8*A^2*z+
  (q*l)^2*t^4*N^3*c^4*e
end
section
include g in
lemma hUz(z:K)(a:z∈S):s.wz z≠0:=by
 intro n
 apply f.noRoot z a (g.nz z) _ g.tn
 rw[g.epN z a,n,mul_zero]
namespace age
include g in
lemma hUO(z:K):(r.l*s.wz z).natDegree+4*r.l.natDegree<=725060:=by
 have b:=bO1 (n:=725060-5*r.l.natDegree) (A:=s.W)
  (fun i=>by have:=g.W60 r i;omega) (z^q) 4
 have h:s.wz z=part s.W (C (z^q)^4):=by
  rw[wz,Mt,<-pow_mul]
 rw[h]
 have d:=natDegree_mul_le (p:=r.l) (q:=part s.W (C (z^q)^4))
 have:=r.ld
 omega
include g in
lemma fUF(z:K):(r.l*s.wz z).natDegree<=725060:=by
 have:=hUO (r:=r) g z;omega
include g in
lemma fn(z:K)(b:z∈S):p.FF z≠0:=by
 by_cases n:p.BB z=0
 ·intro a
  have d:r.l*s.wz z≠0:=mul_ne_zero (ah5.low (r:=r)) (hUz (g:=g) z b)
  apply d;rw[p.zw,n,a];simp
 ·exact(cRf _ _ _ (p.zw z) (fUF g z) n).1
lemma fd(z:K):g.t∣(p.FF z)^2:=by
 rw[FF,part,add_pow_char _ _ 2,mul_pow]
 exact dvd_add (p.cDD g _) (dvd_mul_of_dvd_right (p.cDD g _) _)
include g in
lemma pair(z y:K):p.FF z*p.BB y=p.FF y*p.BB z:=by
 unfold FF BB part
 linear_combination (C (y^q)-C (z^q))*p.dDq g 0 1
end age
lemma mg2(T c l b μ a G Q:K[X])
  (o:T≠0)(f:G≠0)(g:Q≠0)(d:b≠0)(r:T∣b^2)
  (u:4*b.natDegree+4*l.natDegree<=729256)(s:a.natDegree<=329778+G.natDegree)(w:l.natDegree<=122083)
  (cap:c.natDegree<=2*(329778+G.natDegree))(x:μ.natDegree=0)
  (y:Q.natDegree=1048576+G.natDegree)
  (e:(T^4*l^2*c)^2=(Q*G*b^2*T^2)^2+μ^2*a^4*b^8):False:=by
 have j:(Q*G*b^2*T^2)^2=(T^4*l^2*c)^2+μ^2*a^4*b^8:=by
  rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have v:=natDegree_add_le ((T^4*l^2*c)^2) (μ^2*a^4*b^8)
 rw[<-j,natDegree_pow,natDegree_mul (mul_ne_zero (mul_ne_zero g f) (pow_ne_zero _ d))
  (pow_ne_zero _ o),natDegree_mul (mul_ne_zero g f) (pow_ne_zero _ d),
  natDegree_mul g f,natDegree_pow,natDegree_pow,natDegree_pow] at v
 have t:=natDegree_le_of_dvd r (pow_ne_zero _ d)
 have h:=natDegree_mul_le (p:=T^4*l^2) (q:=c)
 have k:=natDegree_mul_le (p:=T^4) (q:=l^2)
 have m:=natDegree_mul_le (p:=μ^2*a^4) (q:=b^8)
 have n:=natDegree_mul_le (p:=μ^2) (q:=a^4)
 simp only[natDegree_pow] at t k m n
 omega
end
namespace ah5
variable {g:s.adR}{p:age (s:=s) r}{z:K}
variable (y:ah5 g p z)
def dgB:=delta y.σ*loc (off y.σ)^2*y.w.C0
lemma lSi:y.D.n3<=y.w.g.natDegree:=by
 let H:=Finset.univ.filter fun j:I=>3<=y.D.k j
 have l:loc H∣y.w.g:=by
  let i:=algebraMap K (AlgebraicClosure K)
  apply utX i (Ox _)
  intro x gn
  by_cases e:0<v4 i x (loc H)
  case neg=>exact(le_of_not_gt e).trans (FM ..)
  have q:loc H∣jF:=by
   rw[bWV]
   exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  have n:=agM i x aat q
  have f:=ar3 i x
  obtain⟨j,hj,hx⟩:=ax7 i x e
  have s:3<=y.D.k j:=(Finset.mem_filter.mp hj).2
  let ℓ:K[X]:=X-C (BinaryIRSProfile.domain j)
  have o:ℓ≠0:=X_sub_C_ne_zero _
  have t:0<v4 i x ℓ:=by
   apply(aol i x o).mpr
   rw[hx,aDC];simp[ℓ]
  have c:=mul_ne_zero aat y.w.m0
  have p:y.D.gj 1≠0:=left_ne_zero_of_mul (show y.D.gj 1*loc (ub2.low y.D)^2≠0 by
   rw[y.w.mm];exact c)
  have d:ℓ^3∣y.D.gj 1:=(pow_dvd_pow _ (by omega:3<=2*y.D.k j-3)).trans
    (ujA.ul2 (D:=y.D) j)
  have v:=agM i x p d
  rw[Qg i x o] at v
  have m:=(a4 i x (y.D.gj 1)).mul (PY i x (loc (ub2.low y.D)^2))
  rw[y.w.mm] at m
  have r:=m c
  rw[Kh i x aat y.w.m0] at r
  have h:=((PY i x (y.D.gj 2)).mul (a4 i x y.w.m)).deriv
  rw[<-y.w.gg] at h
  have b:=h (pow_ne_zero _ gn)
  rw[Qg i x gn] at b
  omega
 have a:=natDegree_le_of_dvd l y.w.gn
 unfold kA.n3
 exact(ada H).symm.le.trans a
lemma hvY:cost y.D+r.l.natDegree<=329778+y.w.g.natDegree:=by
 have a:=y.w.width63
 rw[<-y.lh] at a
 have v:=(y.w.u4d y.unpaid).2.2.2.2.1
 have b:=y.lSi
 omega
lemma jRV:y.dgB.natDegree<=2*(329778+y.w.g.natDegree):=by
 have f:=y.hvY
 obtain⟨_,l,_,_,_,t⟩:=y.bIW
 have d:=y.w.cap.short
 have e:=y.w.hDD
 rw[<-y.lh] at e
 rw[<-y.lh] at d
 have v:=(y.w.u4d y.unpaid).2.2.2.2.1
 have b:=y.w.cd
 rw[<-y.lh] at b
 have a:=natDegree_mul_le (p:=delta y.σ*loc (off y.σ)^2) (q:=y.w.C0)
 have c:=natDegree_mul_le (p:=delta y.σ) (q:=loc (off y.σ)^2)
 rw[natDegree_pow] at c
 unfold dgB
 omega
include y in
lemma bb:p.BB z≠0:=by
 intro b
 have fn:=p.fn g z y.hz
 have w:r.l*s.wz z=p.FF z^4:=by rw[p.zw,b,zero_pow (by decide:4≠0),mul_zero,add_zero]
 have fd:=age.hUO (s:=s) (r:=r) g z
 rw[w,natDegree_pow] at fd
 have d:=lYF (f.a z) (f.H*f.b z) (f.c z) g.t (g.nz z)
  (part s.V (C (z^q)^4)) y.w.p y.w.q y.w.r (g.hRK z y.hz)
  (by rw[y.a,y.q0];exact y.w.p2) (by rw[y.a,y.b];exact y.w.q2)
  (by rw[y.b,y.q0];exact y.w.r2)
 have ck:y.w.p^2+y.w.q*y.w.r=f.H^2*y.dgB:=by rw[y.w.ck,y.hh,dgB];ring
 rw[ck,<-g.dD0 z] at d
 have h:y.w.m=f.b z*r.l:=by
  apply mul_right_cancel₀ y.w.en
  rw[<-y.c.m2,y.mm,E]
 have qq:(y.w.q*r.l)^2=jF.derivative*f.a z*(f.b z*r.l)+jF*y.w.g^2:=by
  rw[y.w.md,y.a,<-h,y.lh,y.w.qq]
 have e:=lYE _ _ _ _ _ _ _ _ _ _ _ _ _ aat r.hl w
  (hWN (g:=g) (p:=p) (z:=z)) d qq
 obtain⟨_,l,_⟩:=y.bIW
 have a:(f.a z).natDegree<=329778+y.w.g.natDegree:=by
  rw[y.a]
  exact(afM _).1.trans ((Nat.le_add_right _ _).trans y.hvY)
 exact mg2 g.t y.dgB r.l (p.FF z) jF.derivative (f.a z) y.w.g y.w.Q
  g.tn y.w.gn y.w.nQ fn (p.fd g z) (fd.trans (by decide)) a l y.jRV (by rw[y.w.md,natDegree_C])
  (y.w.cqq y.w.gn) (by rw[DF.Q,<-y.lh];exact e)
end ah5
namespace age
include g
lemma k23{z:K}(y:ah5 g p z):691168<=2*g.t.natDegree:=by
 by_contra! h
 have b (j:Fin 2):p.B j=0:=by by_contra n;have:=p.dzD g j n;omega
 apply y.bb
 simp[BB,part,b]
lemma bd{z:K}(y:ah5 g p z)(j:Fin 2):
  4*(p.B j).natDegree+691168<=2*g.t.natDegree:=by
 by_cases n:p.B j=0
 ·rw[n,natDegree_zero];exact p.k23 g y
 ·have:=p.dzD g _ n;omega
lemma bdz{z:K}(y:ah5 g p z):
  4*(p.BB z).natDegree+691168<=2*g.t.natDegree:=by
 have b:=natDegree_add_le (p.B 0) (C (z^q)*p.B 1)
 have t:=natDegree_mul_le (p:=C (z^q)) (q:=p.B 1)
 rw[natDegree_C] at t
 have a:=p.bd g y 0
 have c:=p.bd g y 1
 unfold BB part
 omega
lemma fdz{z:K}(y:ah5 g p z):(p.FF z).natDegree<=720000:=by
 have a:=(cRf _ _ _ (p.zw z) (fUF g z) y.bb).2
 have b:=p.bdz g y
 have t:=g.ekA
 omega
