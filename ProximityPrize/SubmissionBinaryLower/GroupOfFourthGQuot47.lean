import ProximityPrize.SubmissionBinaryLower.GroupOfFourthSquareR47
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthGQuot47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
set_option maxHeartbeats 1550000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
section
theorem LNn (κ P:K[X]) (kd:κ.natDegree<=0):
  L κ (L κ P)=0:=by
 have hd:κ.derivative=0:=derivative_of_natDegree_zero (by omega)
 have AM1:hasseDeriv 2 κ=0:=by
  obtain ⟨k,ke⟩:=natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero kd)
  rw[<-ke]
  simp[hasseDeriv_C]
 have e:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 2 2) P
 simp only[LinearMap.comp_apply,LinearMap.smul_apply] at e
 change _=6 • _ at e
 have z:((6:ℕ):K[X])=0:=(CharP.cast_eq_zero_iff _ 2 6).mpr (by decide)
 rw[nsmul_eq_mul,z,zero_mul] at e
 have f:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 2 1) P
 simp only[LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at f
 change _=3 • _ at f
 have o:((3:ℕ):K[X])=1:=by
  have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  norm_cast at two ⊢
 rw[nsmul_eq_mul,o,one_mul] at f
 unfold L
 simp only[map_add,unR,hd,AM1,e,f,Mwp,derivative_mul,
  ukK,mul_zero,zero_mul,zero_add,add_zero]
 exact CharTwo.add_self_eq_zero _
theorem u4F (κ S P:K[X]):
  L κ (S*P)=S*L κ P+S.derivative*P.derivative+L κ S*P:=by
 unfold L
 rw[unR,derivative_mul]
 ring
theorem H9P (κ S M x:K[X]) (mn:M≠0) (flat:L κ M=0)
  (id:S*M=x^4):
  S*L κ S+S.derivative^2=0:=by
 have a:=congrArg (L κ) id
 have b:=congrArg derivative id
 have d:L κ (x^4)=0:=by rw[L,uku,ufG,mul_zero,zero_add]
 rw[u4F,flat,mul_zero,zero_add,d] at a
 rw[derivative_mul,ufG] at b
 apply mul_right_cancel₀ mn
 linear_combination S*a+S.derivative*b-S*S.derivative*M.derivative*CharTwo.two_eq_zero (R:=K[X])
theorem IEt (κ A P:K[X]) (an:A≠0)
  (WU:IsCoprime A A.derivative)
  (id:A*P*L κ (A*P)+(A*P).derivative^2=0):
  A^2∣P:=by
 have sf:Squarefree A:=by
  intro x h
  obtain ⟨y,e⟩:=h
  apply WU.isUnit_of_dvd'
  .exact ⟨x*y,by rw[e];ring⟩
  .refine ⟨x*y.derivative,?_⟩
   rw[show A=x^2*y by rw[e];ring,derivative_mul,uc9]
   ring
 have d:A∣(A*P).derivative^2:=by
  refine ⟨P*L κ (A*P),?_⟩
  linear_combination id-A*P*L κ (A*P)*CharTwo.two_eq_zero (R:=K[X])
 have d1:=(sf.dvd_pow_iff_dvd (by decide:2≠0)).mp d
 rw[derivative_mul] at d1
 have ap:A∣P:=WU.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_right A _)).mp d1)
 obtain ⟨Q,e⟩:=ap
 rw[e,show A*(A*Q)=A^2*Q by ring,u4F,uc9,
  zero_mul,add_zero,derivative_mul,uc9,zero_mul,zero_add,
  show L κ (A^2)=A.derivative^2 by rw[L,ulk,uc9,mul_zero,add_zero]] at id
 have h:(A.derivative*Q)^2=A*(A*(Q*L κ Q+Q.derivative^2)):=by
  apply mul_left_cancel₀ (pow_ne_zero 2 an)
  linear_combination id-A^4*(Q*L κ Q+Q.derivative^2)*CharTwo.two_eq_zero (R:=K[X])
 have aq:=(sf.dvd_pow_iff_dvd (by decide:2≠0)).mp (show A∣(A.derivative*Q)^2 from ⟨_,h⟩)
 obtain ⟨v,vh⟩:=WU.dvd_of_dvd_mul_left aq
 exact ⟨v,by rw[e,vh];ring⟩
end
section
private theorem K5 {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0):
  ∃ c:F[X],c≠0/\c*Px a=a:=by
 let c:=EuclideanDomain.gcd a a.derivative
 have ca:c∣a:=EuclideanDomain.gcd_dvd_left _ _
 have cn:c≠0:=by intro n;rw[n] at ca;exact an (zero_dvd_iff.mp ca)
 exact ⟨c,cn,EuclideanDomain.mul_div_cancel' cn ca⟩
private theorem K3 (A l x:K[X]) (dn:A≠0)
  (WU:IsCoprime A A.derivative) (d:A^2∣x*l^3):A^2∣x*l^2:=by
 have sf:Squarefree A:=by
  intro x h
  obtain ⟨y,e⟩:=h
  apply WU.isUnit_of_dvd'
  .exact ⟨x*y,by rw[e];ring⟩
  .refine ⟨x*y.derivative,?_⟩
   rw[show A=x^2*y by rw[e];ring,derivative_mul,uc9]
   ring
 have once:A∣x*l:=by
  apply (sf.dvd_pow_iff_dvd (by decide:3≠0)).mp
  rw[mul_pow]
  exact (dvd_pow_self A (by decide:2≠0)).trans
   (d.trans (mul_dvd_mul (dvd_pow_self x (by decide:3≠0)) (dvd_refl _)))
 obtain ⟨y,eq⟩:=once
 have sub:A∣y*l^2:=by
  obtain ⟨z,hz⟩:=d
  refine ⟨z,mul_left_cancel₀ dn ?_⟩
  calc
   A*(y*l^2)=x*l^3:=by rw[<-mul_assoc,<-eq];ring
   _=A*(A*z):=by rw[hz];ring
 have Bms:A∣y*l:=by
  apply (sf.dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[mul_pow]
  exact sub.trans (mul_dvd_mul (dvd_pow_self y (by decide:2≠0)) (dvd_refl _))
 obtain ⟨z,hz⟩:=Bms
 exact ⟨z,by rw[show x*l^2=x*l*l by ring,eq,mul_assoc,hz];ring⟩
private theorem K4 (a b l c A:K[X]) (cn:c≠0) (dn:A≠0) (bn:b≠0) (ln:l≠0)
  (Yw:G07 a b l A)
  (f:c*A=a) (WU:IsCoprime A A.derivative) (d:A^2∣c*b*l^3)
  (alt:∀ E q:K[X],E≠0 ->b*E=l*q ->A^2∣c*q*E^3):
  False:=by
 have AHT:=K3 A l (c*b) dn WU d
 have deg:=natDegree_le_of_dvd AHT (mul_ne_zero (mul_ne_zero cn bn) (pow_ne_zero _ ln))
 rw[natDegree_pow,natDegree_mul (mul_ne_zero cn bn) (pow_ne_zero _ ln),
   natDegree_mul cn bn,natDegree_pow] at deg
 have dc:=congrArg natDegree f
 rw[natDegree_mul cn dn] at dc
 rcases Yw with no|O1|⟨E,en,⟨q,hq⟩,O1|gap2⟩
 .apply no
  rw[<-f,show c*A*b*l^3=A*(c*b*l^3) by ring,show A^3=A*A^2 by ring]
  exact mul_dvd_mul_left _ d
 .omega
 ·
  have qn:q≠0:=right_ne_zero_of_mul (show l*q≠0 by rw[<-hq];exact mul_ne_zero bn en)
  have step:A^2∣c*q*l^3:=by
   rw[show c*q*l^3=c*b*l^2*E by linear_combination -(c*l^2)*hq]
   exact dvd_mul_of_dvd_left AHT _
  have KX:=K3 A l (c*q) dn WU step
  have cost:=natDegree_le_of_dvd KX (mul_ne_zero (mul_ne_zero cn qn) (pow_ne_zero _ ln))
  rw[natDegree_pow,natDegree_mul (mul_ne_zero cn qn) (pow_ne_zero _ ln),natDegree_mul cn qn,natDegree_pow] at cost
  have e:=congrArg natDegree hq
  rw[natDegree_mul bn en,natDegree_mul ln qn] at e
  omega
 .have qn:q≠0:=right_ne_zero_of_mul (show l*q≠0 by rw[<-hq];exact mul_ne_zero bn en)
  have KX:=K3 A E (c*q) dn WU (alt E q en hq)
  have cost:=natDegree_le_of_dvd KX (mul_ne_zero (mul_ne_zero cn qn) (pow_ne_zero _ en))
  rw[natDegree_pow,natDegree_mul (mul_ne_zero cn qn) (pow_ne_zero _ en),natDegree_mul cn qn,natDegree_pow] at cost
  have e:=congrArg natDegree hq
  rw[natDegree_mul bn en,natDegree_mul ln qn] at e
  omega
private theorem K7 (a d c b l r M:K[X])
  (f:c*d=a) (e:a*b*M=l*(r^2)^2):
  d*(c*b*l^3)*M=(l*r)^4:=by
 linear_combination l^3*e+b*l^3*M*f
theorem Se7 (κ a b l Q R:K[X]) (kd:κ.natDegree<=0)
  (an:a≠0) (bn:b≠0) (ln:l≠0) (flat:R.derivative=0)
  (eq:a*b*L κ Q=l*R^2)
  (Yw:G07 a b l (Px a)):
  L κ Q=0:=by
 by_contra mn
 obtain ⟨r,re⟩:=(uiP _).mp flat
 obtain ⟨c,cn,f⟩:=K5 a an
 have dn:=(uta _ an).1
 rw[re] at eq
 have prod:=K7 a (Px a) c b l r (L κ Q) f eq
 have e:=H9P κ (Px a*(c*b*l^3)) (L κ Q) (l*r) mn (LNn κ Q kd) prod
 have d:=IEt κ (Px a) (c*b*l^3) dn (ueT a an) e
 exact K4 a b l c _ cn dn bn ln Yw f (ueT a an) d (fun E q _ hq=>by
  have K2:Px a*(c*q*E^3)*(L κ Q)=(E*r)^4:=by
   apply mul_left_cancel₀ ln
   calc
    l*(Px a*(c*q*E^3)*(L κ Q))=(c*Px a)*(l*q)*E^3*(L κ Q):=by ring
    _=a*(b*E)*E^3*(L κ Q):=by rw[f,<-hq]
    _=(a*b*L κ Q)*E^4:=by ring
    _=(l*(r^2)^2)*E^4:=by rw[eq]
    _=l*(E*r)^4:=by ring
  exact IEt κ (Px a) (c*q*E^3) dn (ueT a an)
   (H9P κ _ (L κ Q) (E*r) mn (LNn κ Q kd) K2))
theorem Se6 (κ a b l:K[X])
  (an:a≠0) (bn:b≠0) (ln:l≠0)
  (Yw:G07 a b l (Px a)):
  op a κ (l*b^3)≠0:=by
 intro hn
 have flat:L κ (a^3*(l*b^3))=0:=by
  have e:L κ (a^3*(l*b^3))=a*op a κ (l*b^3):=by
   unfold L op
   rw[show a^3=a^2*a by ring]
   simp only[unR,ulk,derivative_mul,uc9,zero_mul,zero_add]
   ring
  rw[e,hn,mul_zero]
 obtain ⟨c,cn,f⟩:=K5 a an
 have dn:=(uta _ an).1
 have prod:Px a*(c*b*l^3)*(a^3*(l*b^3))=(a*b*l)^4:=by
  calc
   _=(c*Px a)*a^3*b^4*l^4:=by ring
   _=_:=by rw[f];ring
 have mn:=mul_ne_zero (pow_ne_zero 3 an) (mul_ne_zero ln (pow_ne_zero 3 bn))
 have e:=H9P κ _ _ _ mn flat prod
 exact K4 a b l c _ cn dn bn ln Yw f (ueT a an)
  (IEt κ (Px a) (c*b*l^3) dn (ueT a an) e) (fun E q _ hq=>by
  have K2:Px a*(c*q*E^3)*(a^3*(l*b^3))=(a*b*E)^4:=by
   calc
    _=(c*Px a)*a^3*(l*q)*b^3*E^3:=by ring
    _=a*a^3*(b*E)*b^3*E^3:=by rw[f,<-hq]
    _=(a*b*E)^4:=by ring
  exact IEt κ (Px a) (c*q*E^3) dn (ueT a an)
   (H9P κ _ _ (a*b*E) mn flat K2))
namespace AXl
variable {s} (g:s.AXl) (r:f.ARE)
theorem HTQ (w:f.DRG) (z:K) (hz:z∈S) (bn:f.b z≠0):
  g.Mz r z=0:=by
 have ln:r.l≠0:=by intro e;exact ARA (by rw[<-r.hl,e,mul_zero])
 obtain ⟨R,rf,_,eq⟩:=g.Mvt r z hz
 exact Se7 _ _ _ _ _ _ g.kd (f.an z hz) bn ln rf eq (g.mass.Yw z hz r)
def M (i:Fin 2):=L g.κ (r.l*s.W i)
theorem O2D (z:K):
  g.Mz r z=g.M r 0+ABF q z^2*g.M r 1:=by
 rw[Mz,wz,part,show r.l*(s.W 0+ABF q z^2*s.W 1)=r.l*s.W 0+(ABF q z)^2*(r.l*s.W 1) by ring]
 unfold M L
 simp only[map_add,unR,Jsn,ulk,derivative_mul,
  uc9,derivative_C,zero_mul,zero_add,zero_pow (by decide:2≠0)]
 ring
theorem LJf (w:f.DRG) (hq:q=1\/q=2)
  {x y:K} (hx:x∈S) (hy:y∈S) (bx:f.b x≠0) (K8:f.b y≠0) (ne:x≠y):
  ∀i,g.M r i=0:=by
 have Age:=g.HTQ r w x hx bx
 have Ws:=g.HTQ r w y hy K8
 rw[g.O2D] at Age Ws
 have h:(ABF q x-ABF q y)^2*g.M r 1=0:=by
  linear_combination Age-Ws+(ABF q y^2-ABF q x*ABF q y)*g.M r 1*CharTwo.two_eq_zero (R:=K[X])
 have e:=(mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (uoh hq ne).ne_zero)
 rw[e,mul_zero,add_zero] at Age
 intro i
 fin_cases i
 .exact Age
 exact e
end AXl
end
namespace AXl
variable {s} (g:s.AXl) (r:f.ARE)
section
structure Aga where
 A:Fin 2 ->K[X]
 B:Fin 2 ->K[X]
 eq:∀ i,r.l*s.W i=A i^4+LY*B i^4
theorem parts (zero:∀i,L g.κ (r.l*s.W i)=0):Nonempty (Aga (s:=s) r):=by
 obtain ⟨md,mn,_⟩:=ue4
 choose A B eq using fun i=>Jqk _ _ g.κ _ mn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero g.kd)) g.mh (zero i)
 exact ⟨⟨A,B,eq⟩⟩
theorem wp (i:Fin 2):
  LY^3*(r.l*s.W i)=(r.l*(g.t*f.recv i+f.H*g.h i))^4+g.t^2*r.l^4*s.V i:=by
 have e:=s.D4E i
 rw[s.ui,g.dn,g.flat] at e
 have e2:g.t^2*f.recv i^2+f.H^2*(g.h i)^2=(g.t*f.recv i+f.H*g.h i)^2:=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow]
 rw[e2,<-pow_mul] at e
 rw[<-r.hl]
 linear_combination r.l^4*e
theorem GT7 (A B W:K[X]) (e:W=A^4+LY*B^4)
  (wd:W.natDegree<=721516) (bn:B≠0):
  A≠0/\4*A.natDegree=2097152+4*B.natDegree:=by
 have d2:LY*B^4=W+A^4:=by
  rw[e,add_comm (A^4),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have low:=natDegree_add_le W (A^4)
 rw[<-d2,natDegree_mul ARA (pow_ne_zero _ bn),udu,natDegree_pow,natDegree_pow] at low
 have d1:A^4=W+LY*B^4:=by
  rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have hi:=natDegree_add_le W (LY*B^4)
 rw[<-d1,natDegree_pow,natDegree_mul ARA (pow_ne_zero _ bn),udu,natDegree_pow] at hi
 refine ⟨?_,by omega⟩
 intro z
 rw[z,natDegree_zero] at low
 omega
namespace Aga
variable {r} (p:Aga (s:=s) r)
theorem FyC (i:Fin 2):g.t∣(p.A i)^2:=by
 have wz:r.l*s.W i=LY*(g.h i)^4+g.t^2*(r.l*s.v i):=by
  rw[W,g.flat,g.dn,<-r.hl]
  ring
 have v:LY.derivative*(p.A i)^4=g.t^2*
   (LY.derivative*(r.l*s.v i)+LY*(r.l*s.v i).derivative):=by
  have e:=congrArg derivative (p.eq i)
  rw[wz,derivative_add,derivative_mul,ufG,mul_zero,add_zero,
    derivative_mul,uc9,zero_mul,zero_add,
    derivative_add,ufG,zero_add,derivative_mul (f:=LY),
    ufG,mul_zero,add_zero] at e
  have eq:=p.eq i
  rw[wz] at eq
  linear_combination LY*e-LY.derivative*eq -
   LY*g.t^2*(r.l*s.v i).derivative*CharTwo.two_eq_zero (R:=K[X])
 have dn:IsUnit LY.derivative:=by
  rw[ue4.1,isUnit_C,isUnit_iff_ne_zero]
  exact ue4.2.1
 have d4:g.t^2∣(p.A i)^4:=
  dn.dvd_mul_left.mp ⟨_,v⟩
 rw[show (p.A i)^4=((p.A i)^2)^2 by ring] at d4
 exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp d4
end Aga
end
namespace Aga
variable {r} (p:Aga (s:=s) r)
include g
theorem Omx (i:Fin 2) (an:p.A i≠0):
  2*2097152+4*(p.A i).natDegree<=2*g.t.natDegree+5566300:=by
 have E:=g.wp r i
 rw[p.eq,show LY^3*(p.A i^4+LY*p.B i^4)=
   (LY^2*LY)*p.A i^4+(LY*p.B i)^4 by ring] at E
 have e:=congrArg derivative E
 rw[derivative_add,ufG,add_zero,derivative_mul,ufG,mul_zero,
  add_zero,derivative_mul,uc9,zero_mul,zero_add,derivative_add,
  ufG,zero_add,ue4.1] at e
 have n:=C_ne_zero.mpr ue4.2.1
 have d:=congrArg natDegree e
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ ARA) n) (pow_ne_zero _ an),
  natDegree_mul (pow_ne_zero _ ARA) n,natDegree_pow,natDegree_pow,
  natDegree_C,udu] at d
 have h:=natDegree_derivative_le (g.t^2*r.l^4*s.V i)
 have a:=natDegree_mul_le (p:=g.t^2*r.l^4) (q:=s.V i)
 have b:=natDegree_mul_le (p:=g.t^2) (q:=r.l^4)
 rw[natDegree_pow,natDegree_pow] at b
 have c:=FWJ r
 have v:=g.mass.vd i
 omega
theorem HUR (i:Fin 2) (bn:p.B i≠0):
  4*(p.B i).natDegree+725156<=2*g.t.natDegree:=by
 have wd:(r.l*s.W i).natDegree<=721516:=by
  have:=g.W60 r i
  exact natDegree_mul_le.trans (by omega)
 have h:=GT7 _ _ _ (p.eq i) wd bn
 have e:=p.Omx g i h.1
 omega
theorem Seu (i:Fin 2):(r.l*s.W i).natDegree<=687200:=by
 have m:=g.W60 r i
 have c:=FWJ r
 have lim:=natDegree_mul_le (p:=r.l) (q:=s.W i)
 by_cases n:s.W i=0
 .simp [n]
 have d:=congrArg natDegree (s.D4E i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_add_le ((s.U i)^2) (s.D*s.V i)
 rw[natDegree_pow] at b
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.V i)
 have u:=g.mass.ud i
 have v:=g.mass.vd i
 have dd:=g.mass.dd
 have hu:=f.hu
 omega
theorem HXM (i j:Fin 2):p.A i*p.B j=p.A j*p.B i:=by
 have E:(p.A i*p.B j+p.A j*p.B i)^4=
   r.l*s.W i*p.B j^4+r.l*s.W j*p.B i^4:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
  linear_combination -(p.B j)^4*p.eq i-(p.B i)^4*p.eq j-
   LY*(p.B i)^4*(p.B j)^4*CharTwo.two_eq_zero (R:=K[X])
 let D:=p.A i*p.B j+p.A j*p.B i
 have low (x y:Fin 2):
   (r.l*s.W x*p.B y^4).natDegree<2*g.t.natDegree\/r.l*s.W x*p.B y^4=0:=by
  by_cases h:p.B y=0
  .exact Or.inr (by simp[h])
  have b:=p.HUR g y h
  have d:=natDegree_mul_le (p:=r.l*s.W x) (q:=p.B y^4)
  rw[natDegree_pow] at d
  have a:=Seu g (r:=r) x
  exact Or.inl (by omega)
 have dv:g.t∣D^2:=by
  unfold D
  rw[add_pow_char _ _ 2,mul_pow,mul_pow]
  exact dvd_add (dvd_mul_of_dvd_left (p.FyC g i) _) (dvd_mul_of_dvd_left (p.FyC g j) _)
 have de:D=0:=by
  by_contra n
  have d:=natDegree_le_of_dvd dv (pow_ne_zero _ n)
  rw[natDegree_pow] at d
  change D^4=_ at E
  have de:=congrArg natDegree E
  rw[natDegree_pow] at de
  have c:=natDegree_add_le (r.l*s.W i*p.B j^4) (r.l*s.W j*p.B i^4)
  rcases low i j with u|u<;>rcases low j i with v|v
  .omega
  .rw[v,add_zero] at de;omega
  .rw[u,zero_add] at de;omega
  .rw[u,v,zero_add] at E;exact pow_ne_zero _ n E
 exact (eq_neg_of_add_eq_zero_left de).trans (CharTwo.neg_eq _)
end Aga
end AXl
section
theorem OtS (a κ Q:K[X]) (flat:L κ Q=0):op a κ (a*Q)=0:=by
 apply Cyi
 exact (eq_neg_of_add_eq_zero_left flat).trans (CharTwo.neg_eq _)
theorem Oo5 (κ a b c H l t n W R δ:K[X])
  (flat:δ.derivative=0)
  (mh:hasseDeriv 2 (H*l)=κ*(H*l).derivative)
  (wf:L κ (l*W)=0)
  (eq:a*n^4+H*b*t^2*n^2+c*t^4=H^3*a*W)
  (jf:(H*b*t*(R*t+δ*n)).derivative=0):
  (b*t)^4*op a κ (H*l*(H*b*R^2+c*δ^2))=
   (H*b*t*(R*t+δ*n))^2*op a κ (l*b^3):=by
 have E:(b*t)^4*(H*l*(H*b*R^2+c*δ^2))=
   (H*b*t*(R*t+δ*n))^2*(l*b^3)+δ^2*((b*n)^4*(a*(H*l))+(H*b)^4*(a*(l*W))):=by
  rw[mul_pow (H*b*t),add_pow_char _ _ 2]
  linear_combination H*l*b^4*δ^2*eq -
   (H*l*b^4*δ^2*(a*n^4+H*b*t^2*n^2))*CharTwo.two_eq_zero (R:=K[X])
 have u:=congrArg (op a κ) E
 have sq (x:K[X]) (h:x.derivative=0):hasseDeriv 2 (x^2)=0:=by
  rw[ulk,h,zero_pow (by decide:2≠0)]
 rw[ukk _ _ _ _ (ufG _) (uku _),
   op_add,ukk _ _ _ _ (uc9 _) (sq _ jf),
   ukk _ _ _ _ (uc9 _) (sq _ flat),op_add,
   ukk _ _ _ _ (ufG _) (uku _),
   ukk _ _ _ _ (ufG _) (uku _),
   Cyi _ _ _ mh,OtS _ _ _ wf,mul_zero,mul_zero,zero_add,mul_zero,add_zero] at u
 exact u
namespace AXl
variable {s} (g:s.AXl) (r:f.ARE)
theorem SPi (w:f.DRG) (z:K) (hz:z∈S) (bn:f.b z≠0):
  (f.H*f.b z*g.t*g.nz z).derivative=g.t^2*r.M1 z:=by
 obtain ⟨R,_,main,eq⟩:=g.Mvt r z hz
 have ln:r.l≠0:=by intro e;exact ARA (by rw[<-r.hl,e,mul_zero])
 rw[g.HTQ r w z hz bn,mul_zero] at eq
 have n:=sq_eq_zero_iff.mp ((mul_eq_zero.mp eq.symm).resolve_left ln)
 rw[n,mul_zero] at main
 exact (eq_neg_of_add_eq_zero_right main.symm).trans (CharTwo.neg_eq _)
theorem IcP (z:K) (hz:z∈S):
  f.a z*(g.nz z)^4+f.H*f.b z*g.t^2*(g.nz z)^2+f.c z*g.t^4=
   f.H^3*f.a z*s.wz z:=by
 have e:=(s.EYL z hz).1
 rw[g.dn,g.Gcv] at e
 linear_combination g.t^2*e-f.a z*g.HXq z+
  (g.t^4*f.c z-f.a z*g.t^2*part s.V (C (z^q)^4))*CharTwo.two_eq_zero (R:=K[X])
def ASe (z:K) (σ:Ra D):=f.H*f.b z*g.t*(σ.R*g.t+delta σ*g.nz z)
theorem OgG (w:f.DRG) (z:K) (hz:z∈S) (bn:f.b z≠0)
  (σ:Ra D) (b:f.H*f.b z=D.gj 1)
  (m1:r.M1 z=Mi D 1):(g.ASe z σ).derivative=0:=by
 have e:=g.SPi r w z hz bn
 rw[m1] at e
 have e':(f.H*f.b z*σ.R).derivative=delta σ*Mi D 1:=by
  rw[b]
  exact uk2 σ 1
 rw[ASe,show f.H*f.b z*g.t*(σ.R*g.t+delta σ*g.nz z)=
   g.t^2*(f.H*f.b z*σ.R)+delta σ*(f.H*f.b z*g.t*g.nz z) by ring,
   derivative_add,derivative_mul,uc9,zero_mul,zero_add,e',
   derivative_mul (f:=delta σ),show (delta σ).derivative=0 from uif _,
   zero_mul,zero_add,e]
 linear_combination g.t^2*delta σ*Mi D 1*CharTwo.two_eq_zero (R:=K[X])
theorem Lp6 (w:f.DRG) (z:K) (hz:z∈S) (bn:f.b z≠0)
  (σ:Ra D) (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1)
  (c:f.c z=D.gj 0) (m1:r.M1 z=Mi D 1):
  (f.b z*g.t)^4*BMH σ g.κ=(g.ASe z σ)^2*op (f.a z) g.κ (r.l*f.b z^3):=by
 have h:=Oo5 g.κ (f.a z) (f.b z) (f.c z) f.H r.l g.t (g.nz z) (s.wz z) σ.R
  (delta σ) (uif _) (by rw[r.hl];exact g.mh)
  (g.HTQ r w z hz bn) (g.IcP z hz) (g.OgG r w z hz bn σ b m1)
 unfold BMH
 rw[<-a,<-b,<-c,<-r.hl]
 exact h
end AXl
end
namespace AXl
variable {s} (g:s.AXl) (r:f.ARE)
theorem OoT (w:f.DRG) (z:K) (hz:z∈S) (bn:f.b z≠0)
  (σ:Ra D) (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1)
  (c:f.c z=D.gj 0) (m1:r.M1 z=Mi D 1) (op:BMH σ g.κ=0):
  σ.R*g.t=delta σ*g.nz z:=by
 have ln:r.l≠0:=by intro e;exact ARA (by rw[<-r.hl,e,mul_zero])
 have no:=Se6 g.κ _ _ _ (f.an z hz) bn ln (g.mass.Yw z hz r)
 have e:=g.Lp6 r w z hz bn σ a b c m1
 rw[op,mul_zero] at e
 have j:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_right no)
 have d:=(mul_eq_zero.mp j).resolve_left (mul_ne_zero (mul_ne_zero f.hn bn) g.tn)
 exact (eq_neg_of_add_eq_zero_left d).trans (CharTwo.neg_eq _)
theorem M4j (z:K) (hz:z∈S):
  f.a z*part s.V (C (z^q)^4)+f.H*f.b z*(g.nz z)^2=g.t^2*f.c z:=by
 have e:=(s.EYL z hz).1
 rw[g.dn,g.Gcv] at e
 exact e
end AXl
section
open ucl
section
local notation "E" => FractionRing K[X]
theorem Mvp (S:Ra D)
  (κ:K[X]) (mh:hasseDeriv 2 LY=κ*LY.derivative)
  (R T:E) (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  BMH S κ=0:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 obtain ⟨Nr,Dr,drn,hr⟩:=IsFractionRing.div_surjective K[X] R
 obtain ⟨Nt,Dt,dtn,ht⟩:=IsFractionRing.div_surjective K[X] T
 let d:=δ*Dr*Dt
 let v:=S.R*Dr*Dt
 let r:=Nr*δ*Dt
 let t:=Nt*δ*Dr
 have nz (f:K[X]) (fn:f≠0):KT f≠0:=
  fun h=>fn ((IsFractionRing.injective K[X] E) (by simpa using h))
 have F1a:δ≠0:=fun h=>S.hp ((uhb _).mp h)
 have F1Y:=nonZeroDivisors.ne_zero drn
 have F1Z:=nonZeroDivisors.ne_zero dtn
 have dn:d≠0:=mul_ne_zero (mul_ne_zero F1a F1Y) F1Z
 have dn':=nz d dn
 have S8M:=nz δ F1a
 have PfW:=nz Dr F1Y
 have PfX:=nz Dt F1Z
 have an':=nz a D.ucc
 have hv:iV S=KT v/KT d:=by
  change KT S.R/KT δ=_
  simp only[d,v,map_mul]
  field_simp
 have hR:R=KT r/KT d:=by
  rw[<-hr]
  simp only[d,r,map_mul]
  field_simp
 have hT:T=KT t/KT d:=by
  rw[<-ht]
  simp only[d,t,map_mul]
  field_simp
 have HXL:a*v^4+b*v^2*d^2+c*d^4=a*LY^3*r^4+a*LY^4*t^4:=by
  apply IsFractionRing.injective K[X] E
  simp only[map_add,map_mul,map_pow]
  rw[(unF S).1,hv,hR,hT] at normal
  simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
  change (KT a*(KT v/KT d)^4+KT b*(KT v/KT d)^2+
   KT c)/KT a=_ at normal
  field_simp at normal
  linear_combination normal
 let Q:=Dr*Dt
 have clear:(Q^4)*(δ^2*(LY*(b*S.R^2+c*δ^2))+S.R^4*(a*LY))=
   (LY*r)^4*(a*1)+(LY*t)^4*(a*LY):=by
  unfold r t
  unfold d v r t at HXL
  unfold Q
  linear_combination LY*HXL
 have kill:=congrArg (op a κ) clear
 have flat:hasseDeriv 2 (δ^2)=0:=by rw[ulk,show δ.derivative=0 from uif _];simp
 have op1:op a κ (a*1)=0:=Cyi _ _ _ (by simpa using uku (1:K[X]))
 have dnQ:=mul_ne_zero F1Y F1Z
 rw[ukk _ _ _ _ (ufG _) (uku _),
   op_add,ukk _ _ _ _ (uc9 _) flat,
   ukk _ _ _ _ (ufG _) (uku _),Cyi _ _ _ mh,
   mul_zero,add_zero,op_add,
   ukk _ _ _ _ (ufG _) (uku _),
   ukk _ _ _ _ (ufG _) (uku _),
   Cyi _ _ _ mh,op1,mul_zero,mul_zero,zero_add] at kill
 exact (mul_eq_zero.mp ((mul_eq_zero.mp kill).resolve_left (pow_ne_zero _ dnQ))).resolve_left (pow_ne_zero _ F1a)
end
section
theorem Myi {F:Type*} [Field F] [CharP F 2] {a b:F} (h:a^4=b^4):a=b:=by
 have E:(a+b)^4=0:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,show (2:ℕ)^2=4 from rfl,h,CharTwo.add_self_eq_zero]
 have z:a+b=0:=by by_contra n;exact pow_ne_zero 4 n E
 exact (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
theorem R9h (a b c d:RatK)
  (e:a^4+KT LY*b^4=c^4+KT LY*d^4):
  a=c/\b=d:=by
 have eq:=congrArg Ou e
 have flat (t:RatK):Ou (t^4)=0:=by
  change Ou (t^(2*2))=0
  rw[pow_mul,uhJ]
 rw[ufR,ufR,flat,flat,ugO,
   ugO,flat,flat,mul_zero,add_zero,add_zero,
   zero_add,zero_add,ufU,ue4.1] at eq
 have n:KT (C (LY.coeff 1))≠0:=AXR (C_ne_zero.mpr ue4.2.1)
 have f:=mul_left_cancel₀ n eq
 exact ⟨Myi (add_right_cancel (by rw[f] at e;exact e)),Myi f⟩
namespace AXl
variable {s} (g:s.AXl) (r:f.ARE)
namespace Aga
variable {r} (p:Aga (s:=s) r)
def aa (z:K):=part p.A (C (z^q))
def bb (z:K):=part p.B (C (z^q))
include g
omit g in
theorem LSZ (z:K):
  r.l*s.wz z=p.aa z^4+LY*p.bb z^4:=by
 unfold aa bb part wz ABF
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2]
 unfold part
 linear_combination p.eq 0+(C (z^q))^4*p.eq 1
theorem MC8 (z:K):g.t∣(p.aa z)^2:=by
 rw[aa,part,add_pow_char _ _ 2,mul_pow]
 exact dvd_add (p.FyC g 0) (dvd_mul_of_dvd_right (p.FyC g 1) _)
end Aga
theorem normalized (w:f.DRG) (z:K) (hz:z∈S) (bn:f.b z≠0)
  (σ:Ra D) (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1)
  (c:f.c z=D.gj 0) (m1:r.M1 z=Mi D 1) (v:FlN σ):
  KT (r.l*s.wz z)=
    (KT (g.t*r.l)*v.R)^4+KT LY*(KT (g.t*r.l)*v.T)^4:=by
 have normal:=v.input.norm
 have pn:=Mvp σ g.κ g.mh _ _ normal
 have e:=g.OoT r w z hz bn σ a b c m1 pn
 have dn:delta σ≠0:=fun h=>σ.hp ((uhb _).mp h)
 have vn:iV σ=KT (g.nz z)/KT g.t:=by
  change KT σ.R/KT (delta σ)=_
  apply (div_eq_div_iff (AXR dn) (AXR g.tn)).mpr
  rw[<-map_mul,e,mul_comm,map_mul]
 rw[(unF σ).1,vn] at normal
 simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
 rw[<-a,<-b,<-c] at normal
 have an:=AXR (f.an z hz)
 have tn:=AXR g.tn
 have hn:=AXR f.hn
 have row:=congrArg KT (g.IcP z hz)
 simp only[map_add,map_mul,map_pow] at row
 rw[<-r.hl] at normal
 simp only[map_mul] at normal
 rw[<-r.hl,map_mul,map_mul,map_mul]
 field_simp[tn,an] at normal
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hn) an)
 linear_combination -KT r.l*row+KT r.l*normal
end AXl
end
namespace AXl
section
variable {s} (g:s.AXl) (r:f.ARE)
structure Dms where
 p:Aga (s:=s) r
 κ:ℕ
 rows:∀z∈S,∃D:Mt,∃σ:Ra D,∃v:FlN σ,
   cost D=κ/\f.a z=D.gj 2/\f.H*f.b z=D.gj 1/\f.c z=D.gj 0/\r.l.natDegree=D.n0+D.n1/\f.AGt.natDegree=D.n3/\
   KT (p.aa z)=KT (g.t*r.l)*v.R/\
   KT (p.bb z)=KT (g.t*r.l)*v.T
theorem OoX (Yw:f.DRG) (h:f.urN) (hq:q=1\/q=2) (hs:2<=S.card):
  ∃r:f.ARE,Nonempty (g.Dms r):=by
 obtain ⟨_,_,r,κ,w⟩:=h
 have bn (z:K) (hz:z∈S):f.b z≠0:=by
  obtain ⟨D,σ,inp,_,_,b,_⟩:=w z hz
  intro x
  exact inp.nonzero (by rw[<-b,x,mul_zero])
 obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp hs
 obtain ⟨p⟩:=g.parts r (g.LJf r Yw hq hx hy (bn x hx) (bn y hy) ne)
 refine ⟨r,⟨⟨p,κ,?_⟩⟩⟩
 intro z hz
 obtain ⟨D,σ,inp,ke,a,b,c,m,ld,n3,_⟩:=w z hz
 obtain ⟨v⟩:=M1Q inp
 have n:=g.normalized r Yw z hz (bn z hz) σ a b c m v
 rw[p.LSZ,map_add,map_pow,map_mul,map_pow] at n
 exact ⟨D,σ,v,ke,a,b,c,ld,n3,R9h _ _ _ _ n⟩
namespace Dms
variable {g r} (l:g.Dms r)
theorem ln:r.l≠0:=by intro z;exact ARA (by rw[<-r.hl,z,mul_zero])
include l
def Kw:=l.κ+r.l.natDegree
theorem Dn1 (z:K) (hz:z∈S):
  (f.a z).natDegree<=l.Kw/\(f.b z).natDegree<=l.Kw:=by
 obtain ⟨D,σ,v,ke,a,b,_,ld,_⟩:=l.rows z hz
 have hn:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn (ln (r:=r)),udu] at hn
 have bn:=right_ne_zero_of_mul (show f.H*f.b z≠0 by rw[b];exact v.input.bn)
 have bd:=congrArg natDegree b
 rw[natDegree_mul f.hn bn] at bd
 obtain ⟨ta,tb,_⟩:=Aiy D
 unfold wY at tb
 unfold Kw
 rw[a]
 omega
theorem bbn (z:K) (hz:z∈S):l.p.bb z≠0:=by
 obtain ⟨D,σ,v,_,_,_,_,_,_,_,b⟩:=l.rows z hz
 intro h
 have n:=mul_ne_zero (AXR (mul_ne_zero g.tn (ln (r:=r)))) v.input.Tn
 exact n (by rw[<-b,h,map_zero])
theorem bd (i:Fin 2):(l.p.B i).natDegree<=172800:=by
 by_cases n:l.p.B i=0
 .simp[n]
 have a:=l.p.HUR g i n
 have b:=g.H9O
 omega
theorem ratio (z:K) {D:Mt} {σ:Ra D} (v:FlN σ)
  (a:KT (l.p.aa z)=KT (g.t*r.l)*v.R)
  (b:KT (l.p.bb z)=KT (g.t*r.l)*v.T):
  l.p.aa z*v.B.den=l.p.bb z*v.A.WT v.B:=by
 apply IsFractionRing.injective K[X] RatK
 rw[map_mul,map_mul,a,b]
 have er:=v.data.EKO
 have et:=v.data.FMy
 change KT (g.t*r.l)*v.R*KT v.B.den=
   KT (g.t*r.l)*v.T*KT (v.A.WT v.B)
 linear_combination KT (g.t*r.l)*KT v.B.den*er-
  KT (g.t*r.l)*KT (v.A.WT v.B)*et
theorem basis (z:K) (hz:z∈S) {D:Mt} {σ:Ra D} (v:FlN σ)
  (a:KT (l.p.aa z)=KT (g.t*r.l)*v.R)
  (b:KT (l.p.bb z)=KT (g.t*r.l)*v.T):
  ∃m:Fin 2->K[X],(∀i,l.p.A i=v.A.WT v.B*m i)/\
   (∀i,l.p.B i=v.B.den*m i)/\(∀i,(m i).natDegree<=172800):=by
 let G:=v.A.WT v.B
 let e:=v.B.den
 have eq:=l.ratio z v a b
 have eqi (i:Fin 2):l.p.A i*e=l.p.B i*G:=by
  have H:l.p.A i*l.p.bb z=l.p.B i*l.p.aa z:=by
   unfold Aga.aa Aga.bb part
   linear_combination l.p.HXM g i 0+C (z^q)*l.p.HXM g i 1
  apply mul_right_cancel₀ (l.bbn z hz)
  change l.p.aa z*e=l.p.bb z*G at eq
  linear_combination e*H+l.p.B i*eq
 have dv (i:Fin 2):e∣l.p.B i:=by
  apply (v.A.u8l v.B).symm.dvd_of_dvd_mul_right
  exact ⟨l.p.A i,by rw[<-eqi,mul_comm]⟩
 choose m hm using dv
 refine ⟨m,?_,hm,?_⟩
 .intro i
  apply mul_right_cancel₀ v.B.ASI
  rw[eqi,hm]
  unfold e G
  ring
 .intro i
  by_cases h:m i=0
  .simp[h]
  have d:=l.bd i
  rw[hm,natDegree_mul v.B.ASI h] at d
  omega
end Dms
end
section
variable {s} {g:s.AXl} {r:f.ARE} (l:g.Dms r)
section
def D15 (f:Wz S q):ℕ:=S.sup fun z=>(f.a z).natDegree-(Px (f.a z)).natDegree
structure Frame where
 G:K[X]
 e:K[X]
 m:Fin 2 ->K[X]
 RTB:∀ i,(m i).natDegree<=172800
 ac:∀ i,l.p.A i=G*m i
 bc:∀ i,l.p.B i=e*m i
 gn:G≠0
 en:e≠0
 gd:G.natDegree=524288+e.natDegree
 yn:G^4+LY*e^4≠0
 volume:∃ z∈S,3*(G^4+LY*e^4).natDegree+1048576+
  2*(part m (C (z^q))).natDegree<=174500+2*g.t.natDegree/\
  (12*l.Kw+4*D15 f+6*(G^4+LY*e^4).natDegree+4194304+
  8*(part m (C (z^q))).natDegree<=4194303+8*g.t.natDegree+8*f.AGt.natDegree \/
    8*l.Kw+6*D15 f+6*(part m (C (z^q))).natDegree+8*(G^4+LY*e^4).natDegree+1<=
      6*g.t.natDegree+6*f.AGt.natDegree)
namespace Frame
variable {l} (j:Frame l)
def ys:=j.G^4+LY*j.e^4
def mz (z:K):=part j.m (C (z^q))
theorem az (z:K):l.p.aa z=j.G*j.mz z:=by
 unfold Aga.aa mz part
 rw[j.ac,j.ac];ring
theorem bz (z:K):l.p.bb z=j.e*j.mz z:=by
 unfold Aga.bb mz part
 rw[j.bc,j.bc];ring
theorem Heq (z:K) (hz:z∈S):j.mz z≠0:=by
 intro n
 exact l.bbn z hz (by rw[j.bz,n,mul_zero])
theorem O2X (z:K):(j.mz z).natDegree<=172800:=by
 simpa only [mz,pow_one] using EXH j.RTB (z^q) 1
theorem mw (z:K):
  r.l*s.wz z=j.ys*(j.mz z)^4:=by
 rw[l.p.LSZ,j.az,j.bz,ys,mul_pow,mul_pow];ring
theorem ed (hs:S.Nonempty):j.e.natDegree<=172800:=by
 obtain ⟨z,hz⟩:=hs
 have b:(l.p.bb z).natDegree<=172800:=by
  simpa only [Aga.bb,pow_one] using EXH l.bd (z^q) 1
 rw[j.bz,natDegree_mul j.en (j.Heq z hz)] at b
 omega
theorem HbC:j.ys.natDegree<=164800:=by
 obtain ⟨_,_,Kw,_⟩:=j.volume
 have td:=g.H9O
 unfold ys
 omega
theorem rescale (z:K) (hz:z∈S) {D:Mt} {σ:Ra D} (v:FlN σ)
  (a:KT (l.p.aa z)=KT (g.t*r.l)*v.R)
  (b:KT (l.p.bb z)=KT (g.t*r.l)*v.T):
  ∃P:K[X],P≠0/\j.G=v.A.WT v.B*P/\j.e=v.B.den*P/\
    KT (P*j.mz z)=KT (g.t*r.l)*v.data.direction:=by
 have rel:=l.ratio z v a b
 rw[j.az,j.bz,mul_right_comm,mul_right_comm j.e] at rel
 have n:=j.Heq z hz
 have eq:=mul_right_cancel₀ n rel
 have dv:v.B.den∣j.e:=by
  apply (v.A.u8l v.B).symm.dvd_of_dvd_mul_right
  exact ⟨j.G,by rw[<-eq,mul_comm]⟩
 obtain ⟨P,ep⟩:=dv
 have pn:P≠0:=by intro n;exact j.en (by rw[ep,n,mul_zero])
 refine ⟨P,pn,?_,ep,?_⟩
 .rw[ep] at eq
  apply mul_right_cancel₀ v.B.ASI
  linear_combination eq
 .rw[j.bz,ep,map_mul,map_mul] at b
  have e:=v.data.FMy
  rw[map_mul]
  apply mul_left_cancel₀ (AXR v.B.ASI)
  linear_combination b+KT (g.t*r.l)*e
end Frame
end
section
private theorem K6 {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0):
  (Px a).natDegree<=a.natDegree:=by
 let h:=EuclideanDomain.gcd a a.derivative
 have dvd:h∣a:=EuclideanDomain.gcd_dvd_left _ _
 have he:h*Px a=a:=EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero an dvd) dvd
 exact natDegree_le_of_dvd ⟨h,by rw[mul_comm];exact he.symm⟩ an
theorem frame (hs:S.Nonempty):Nonempty (Frame l):=by
 obtain ⟨z,hz,sup⟩:=Finset.exists_mem_eq_sup S hs (fun z=>(f.a z).natDegree-(Px (f.a z)).natDegree)
 obtain ⟨D,σ,v,ke,ae,_,_,ld,n3,a,b⟩:=l.rows z hz
 obtain ⟨m,ma,mb,md⟩:=l.basis z hz v a b
 let G:=v.A.WT v.B
 let e:=v.B.den
 let t:=part m (C (z^q))
 have gn:G≠0:=v.data.Ba0
 have en:e≠0:=v.B.ASI
 have gd:G.natDegree=524288+e.natDegree:=
  (v.A.uln v.B v.input.bn v.input.width).2
 have aa:l.p.aa z=G*t:=by unfold Aga.aa t part;rw[ma,ma];unfold G;ring
 have bb:l.p.bb z=e*t:=by unfold Aga.bb t part;rw[mb,mb];unfold e;ring
 have tn:t≠0:=by intro h;exact l.bbn z hz (by rw[bb,h,mul_zero])
 have ye:G^4+LY*e^4=(C v.A.gamma)^4*ACN (C v.A.eta) v.B.num e:=by
  have d:LY*e^4=(C v.A.gamma)^4*ACN (C v.A.eta) v.B.num e+G^4:=v.B.A1h
  rw[d,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have cy:=pow_ne_zero 4 (C_ne_zero.mpr v.A.AoP)
 have yn:=(uic (c:=C v.A.eta) v.B.coprime).ne_zero
 have nt:G^4+LY*e^4≠0:=by rw[ye];exact mul_ne_zero cy yn
 refine ⟨⟨G,e,m,md,ma,mb,gn,en,gd,nt,z,hz,?_⟩⟩
 have deg:=congrArg Mb a
 have ln:=Dms.ln (r:=r)
 rw[uc8 (AXR (mul_ne_zero g.tn ln)) v.data.A3X,
   AAJ,AAJ,aa,natDegree_mul gn tn,
   natDegree_mul g.tn ln,gd,ld] at deg
 rw[ye,natDegree_mul cy yn,natDegree_pow,natDegree_C]
 have v0:=v.volume
 have v1:=v.joint
 have dd:=K6 (D.gj 2) D.ucc
 have top:D15 f=(D.gj 2).natDegree-(Px (D.gj 2)).natDegree:=by
  exact sup.trans (congrArg (fun a:K[X]=>a.natDegree-(Px a).natDegree) ae)
 rw[top]
 unfold t at deg
 unfold e at deg
 have eq:l.Kw=cost D+(D.n0+D.n1):=by unfold Dms.Kw;rw[ld,ke]
 have hw:=D.ARc
 unfold cost wY at eq
 unfold wY at hw
 clear * - v0 v1 deg dd eq hw n3
 constructor<;>omega
end
end
end AXl
end
end udK
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
noncomputable def CC4:K[X]→+*EL:=(extend (algebraMap K L)).comp KT
theorem Mpx:Function.Injective CC4:=
 (ext).injective.comp (IsFractionRing.injective K[X] E)
theorem uqI {p:K[X]} (pn:p≠0):CC4 p≠0:=by
 intro t
 exact pn (Mpx (t.trans (map_zero CC4).symm))
theorem IB9 (p:K[X]) (pn:p≠0):
  Mb (CC4 p)=(p.natDegree:ℤ):=by
 change Mb (ext (KT p))=_
 rw[uec _ _ (AXR pn),AAJ]
theorem G2X (x:L) (p:K[X]):
  ord x (CC4 p)=(rootMultiplicity x (p.map (algebraMap K L)):ℤ):=by
 change ord x (ext (KT p))=_
 rw[BJl,AKm]
theorem u3h.mult {P:EL} {F G:K[X]} (p:u3h F P)
  (fn:F≠0) (gn:G≠0):u3h (F*G) P:=by
 refine ⟨p.1,?_⟩
 intro n
 obtain ⟨A,h⟩:=p.2 n
 refine ⟨A,fun S hs=>(h S hs).trans_le (Finset.sum_le_sum ?_)⟩
 intro x _
 unfold u5S
 have a:ord x (CC4 (F*G))=0 ->ord x (CC4 F)=0:=by
  rw[map_mul,Tp x (uqI fn) (uqI gn),G2X,G2X]
  omega
 change (if ord x (CC4 F)=0 then _ else _)<=(if ord x (CC4 (F*G))=0 then _ else _)
 split_ifs with h1 h2 h3
 .exact le_rfl
 .exact (neg_nonpos.mpr (abs_nonneg _)).trans (le_max_left _ _)
 .exact (h1 (a h3)).elim
 .exact le_rfl
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
section
set_option maxHeartbeats 1550000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
def u5Q (p:K[X]):Finset L₀:=(p.map ι₀).roots.toFinset
theorem JrV (p:K[X]):(u5Q p).card<=p.natDegree:=by
 apply (Multiset.toFinset_card_le _).trans
 exact (card_roots' _).trans (natDegree_map ι₀).le
namespace ueG
variable {u:K->K[X]} {i:ℕ} {T:Finset K}
theorem Sk0 (hu:ueG S i u) (sub:T⊆S) (n:∃z∈S,u z≠0):
  ∃ U⊆T,T.card<=U.card+i/\∀z∈U,u z≠0:=by
 let V:=T.filter (fun z=>u z=0)
 have bd:V.card<=i:=by
  by_contra! h
  obtain ⟨z,hz,nz⟩:=n
  have vs:V⊆S:=(Finset.filter_subset _ _).trans sub
  apply nz
  rw[hu.interpolate vs h z hz]
  exact Finset.sum_eq_zero fun w hw=>by rw[(Finset.mem_filter.mp hw).2,mul_zero]
 refine ⟨T\V,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left bd _),?_⟩
 intro z hz n0
 exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,n0⟩)
theorem Jre (hu:ueG S i u) (sub:T⊆S) (ne:T.Nonempty):
  ∃ U⊆T,T.card<=U.card+i/\∀z∈U,∀w∈U,(u z).natDegree=(u w).natDegree:=by
 obtain ⟨z,hz,mx⟩:=Finset.exists_max_image T (fun z=>(u z).natDegree) ne
 let V:=T.filter (fun w=>(u w).natDegree<(u z).natDegree)
 have bd:V.card<=i:=by
  by_contra! h
  have vs:V⊆S:=(Finset.filter_subset _ _).trans sub
  have k:(u z).natDegree<=(u z).natDegree-1:=by
   conv_lhs=>rw[hu.interpolate vs h z (sub hz)]
   apply natDegree_sum_le_of_forall_le
   intro w hw
   apply natDegree_mul_le.trans
   rw[natDegree_C,zero_add]
   exact Nat.le_sub_one_of_lt (Finset.mem_filter.mp hw).2
  obtain ⟨w,hw⟩:=Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le i) h)
  have:=(Finset.mem_filter.mp hw).2
  omega
 have eq (w:K) (hw:w∈T\V):(u w).natDegree=(u z).natDegree:=by
  obtain ⟨hw,n⟩:=Finset.mem_sdiff.mp hw
  exact le_antisymm (mx w hw) (le_of_not_gt fun t=>n (Finset.mem_filter.mpr ⟨hw,t⟩))
 exact ⟨T\V,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
   (Nat.add_le_add_left bd _),fun w hw t ht=>(eq w hw).trans (eq t ht).symm⟩
theorem IDc (hu:ueG S i u) (sub:T⊆S) (ne:T.Nonempty)
  (n:∀z∈T,u z≠0) (p:K[X]):
  ∃ U⊆T,T.card<=U.card+p.natDegree*i/\∀z∈U,∀w∈U,∀x∈u5Q p,
   rootMultiplicity x ((u z).map ι₀)=rootMultiplicity x ((u w).map ι₀):=by
 let d (x:L₀) (z:K):=rootMultiplicity x ((u z).map ι₀)
 choose h AEr AVb using fun x:L₀=>Finset.exists_min_image T (d x) ne
 let V (x:L₀):=T.filter fun z=>d x (h x)<d x z
 have bd (x:L₀):(V x).card<=i:=by
  by_contra! m
  have vs:V x⊆S:=(Finset.filter_subset _ _).trans sub
  have k:d x (h x)+1<=d x (h x):=by
   apply (le_rootMultiplicity_iff (map_ne_zero (n _ (AEr x)))).mpr
   conv_rhs=>rw[hu.interpolate vs m _ (sub (AEr x)),Polynomial.map_sum]
   apply Finset.dvd_sum
   intro z hz
   rw[Polynomial.map_mul]
   exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff
    (map_ne_zero (n _ (Finset.mem_filter.mp hz).1))).mp (Finset.mem_filter.mp hz).2) _
  omega
 let A:=(u5Q p).biUnion V
 have Kw:A.card<=p.natDegree*i:=by
  apply Finset.card_biUnion_le.trans
  have b:=Finset.sum_le_card_nsmul (u5Q p) (fun x=>(V x).card) i (fun x _=>bd x)
  exact b.trans (Nat.mul_le_mul_right _ (JrV p))
 have eq (w:K) (hw:w∈T\A) (x:L₀) (hx:x∈u5Q p):d x w=d x (h x):=by
  obtain ⟨hw,hn⟩:=Finset.mem_sdiff.mp hw
  exact le_antisymm (le_of_not_gt (fun t=>hn (Finset.mem_biUnion.mpr
   ⟨x,hx,Finset.mem_filter.mpr ⟨hw,t⟩⟩))) (AVb x w hw)
 exact ⟨T\A,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
  (Nat.add_le_add_left Kw _),fun z hz w hw x hx=>(eq z hz x hx).trans (eq w hw x hx).symm⟩
end ueG
end udK
end
end Wz
end
section
set_option maxHeartbeats 350000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
open ucl
namespace AXl.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g:s.AXl} {r:f.ARE} {l:g.Dms r} (j:Frame l)
def num (z:K):=EYe (f.a z) (f.H*f.b z) j.G j.e f.H g.t (j.mz z)
def den (z:K):=Dn9 (f.a z) (f.H*f.b z) j.G j.e g.t
def pi (z:K):EL:=ucl.CC4 (j.num z)/ucl.CC4 (j.den z)
theorem weight (z:K) (hz:z∈S):
  j.den z≠0/\u3h j.G (j.pi z)/\∃v:RatK,KT (j.num z)=v^4*KT (j.den z):=by
 obtain ⟨D,σ,v,_,ha,hb,_,_,_,a,b⟩:=l.rows z hz
 obtain ⟨P,pn,g0,e0,pm⟩:=j.rescale z hz v a b
 have wh:=SfS v.data v.input pn g0 e0 r.hl g.tn pm
 rw[<-ha,<-hb] at wh
 have dn:j.den z≠0:=wh.1
 have pe:j.pi z=(rho v.data)^4:=
  (div_eq_iff (uqI dn)).mpr wh.2
 refine ⟨dn,?_,?_⟩
 .rw[pe,g0]
  exact (SGw v.data v.input v.variation).mult v.data.Ba0 pn
 .have eq:=wh.2
  rw[M4T,<-map_pow,<-map_mul] at eq
  exact ⟨_,(extend (algebraMap K L₀)).injective eq⟩
theorem GYy (z:K) (hz:z∈S):j.num z≠0:=by
 intro t
 exact (j.weight z hz).2.1.1 (by rw[pi,t,map_zero,zero_div])
theorem ASI (z:K) (hz:z∈S):j.den z≠0:=(j.weight z hz).1
theorem param (h:f.urN) (hq:q=1\/q=2):
  ueG S 344 j.num/\ueG S 344 j.den:=by
 have a:=h.1
 have b:=h.2.1
 have m:ueG S q j.mz:=by
  have d:=(ueG.const (S:=S) (j.m 0)).add
    ((ueG.scalar q).mul (ueG.const (j.m 1)))
  rw[Nat.add_zero,Nat.zero_max] at d
  exact d
 have dx:=(a.mul b).deriv
 have d:=(((ueG.const (j.e^4)).mul dx).mul (ueG.const (LY^2))).add
    ((ueG.const (j.G^4)).mul ((a.mul b).mul (ueG.const LY)).deriv)
 have dn:=(d.pow 2).mul (ueG.const (g.t^4))
 have nw:=((((ueG.const ((C (LY.coeff 1))^2)).mul (a.pow 4)).mul
   (ueG.const (j.G^8))).mul (ueG.const (f.H^4))).mul (m.pow 4)
 have nr:=((dx.mul d).mul (ueG.const (LY^2))).mul (ueG.const (g.t^4))
 have nn:=(ueG.const (j.e^4)).mul (nw.add nr)
 exact ⟨nn.mono (by omega),dn.mono (by decide)⟩
end AXl.Frame
end udK
end
end Wz
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthGQuot47
