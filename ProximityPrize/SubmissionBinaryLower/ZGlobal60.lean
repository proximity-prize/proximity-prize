import ProximityPrize.SubmissionBinaryLower.Narrow62Eight
import ProximityPrize.SubmissionBinaryLower.NarrowShift62
import ProximityPrize.SubmissionBinaryLower.CompanionNs73
import ProximityPrize.SubmissionBinaryLower.CollectNative68
set_option Elab.async false
set_option linter.all false
section UnitNarrow62LowSlope
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
variable {F:Type} [Field F] [CharP F 2]
private lemma wlin :
    atIndex coW62 0 + coh62 * atIndex coV62 0 =
    (cod62 + cog62 * coj62) * atIndex low6 0:=by
  simp only[<- FastBF64.fastMul_eq];decide +kernel
private lemma tlin:atIndex coT62 0 = coj62 * atIndex low6 0:=by simp only[<- FastBF64.fastMul_eq];decide +kernel
lemma uBNv (η:BF64 →+* F)(g:F[X])(i:g.natDegree=0)(a:C (η cod62)-(C (η cog62)+g)*C (η coj62)≠0) :
    (linear η coW62+C (η coh62)*linear η coV62+g*linear η coT62).derivative≠0:=by
  intro d;have e:=congrArg (fun p:F[X]=>p.coeff 0) d
  rw[eq_C_of_natDegree_eq_zero i] at a e;rw[CharTwo.sub_eq_add,<- map_add,<- map_mul,<- map_add] at a
  have f : η cod62 + (η cog62 + g.coeff 0) * η coj62 ≠ 0 :=
    fun h=>a (by rw[h,map_zero])
  have c (xs:List BF64) : (linear η xs).coeff 1 = η (atIndex xs 0) :=
    uek η xs 0
  rw[coeff_derivative,coeff_zero] at e;simp only[Nat.cast_zero,zero_add,one_mul,mul_one,coeff_add,coeff_C_mul,c] at e;have b:=congrArg η wlin;simp only[map_add,map_mul] at b;rw[b,tlin,map_mul] at e
  exact mul_ne_zero f ((map_ne_zero η).mpr (by decide +kernel:atIndex low6 0 ≠ 0))
    (by linear_combination e)
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
variable {F:Type} [Field F] [CharP F 2]
private lemma highMismatch :
    (cod62 - cog62*coj62)*atIndex coT62 6 ≠ coj62*atIndex (sq coV62) 6:=by
  rw[CharTwo.sub_eq_add];decide +kernel
lemma uCWF (η:BF64 →+* F)(P Q:F[X])(b:P.natDegree=0)(d:Q.natDegree=0)(U:F[X])(e:linear η coW62 + C (η coh62)*linear η coV62 +
      P*linear η coT62 + Q + U^2=0) :
    C (η cog62)+P ≠ 0 /\ 0<(linear η coV62 + U).natDegree:=by
  have ds : (U^2).derivative=0:=by
    rw[pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
  have de:=congrArg derivative e
  rw[derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero d,
    derivative_C,add_zero,map_zero] at de
  have a:C (η cod62)=(C (η cog62)+P)*C (η coj62):=by
    by_contra mis
    exact uBNv η P b (sub_ne_zero.mpr mis) de
  constructor
  . intro zero
    rw[zero,zero_mul] at a;exact C_ne_zero.mpr ((map_ne_zero η).mpr (by decide +kernel:cod62 ≠ 0)) a
  rw[eq_C_of_natDegree_eq_zero b,<- map_add,<- map_mul] at a;have f:=C_injective a
  by_contra low
  have c : ((linear η coV62 + U)^2).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt (by rw[natDegree_pow];omega)
  have us:U^2 = linear η coW62 + C (η coh62)*linear η coV62 +
      P*linear η coT62 + Q:=by
    apply sub_eq_zero.mp;rw[CharTwo.sub_eq_add,add_comm,e]
  have j : (linear η coV62)^2=linear η (sq coV62) :=
    (ucw.lsq (C.comp η) coV62 Polynomial.X).symm
  have k : (linear η coW62).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt ((ujC η coW62 4 (by decide)).trans_lt (by decide))
  have i : (linear η coV62).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt ((ujC η coV62 5 (by decide)).trans_lt (by decide))
  have h:Q.coeff (2^6)=0:=coeff_eq_zero_of_natDegree_lt (by rw[d];decide)
  rw[add_pow_char _ _ 2,j,us,eq_C_of_natDegree_eq_zero b] at c;simp only[coeff_add,coeff_C_mul,k,i,h,mul_zero,zero_add,add_zero,uek] at c
  have g : η (atIndex (sq coV62) 6)=P.coeff 0 * η (atIndex coT62 6):=by
    apply sub_eq_zero.mp;rw[CharTwo.sub_eq_add];exact c
  apply highMismatch;apply η.injective;rw[map_mul,map_sub,map_mul,map_mul,g,f];ring
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62LowSlope
section UnitNarrow62Tall
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
noncomputable section
private lemma Padd {a b:F[X]}(u:udn a)(v:udn b) : udn (a+b) :=
 u2Q u v
private lemma Pmul {a b:F[X]}(u:udn a)(v:udn b) : udn (a*b) :=
 uAiU u v
private lemma Psub {a b:F[X]}(u:udn a)(v:udn b) : udn (a-b):=by rw[sub_eq_add_neg,CharTwo.neg_eq];exact Padd u v
private def Free (p q r s u v w z:F[X]) : Prop :=
 ∀ ⦃a b c d e f g h:F[X]⦄,
 udn a -> udn b -> udn c -> udn d -> udn e -> udn f -> udn g -> udn h ->
 a*p+b*q+c*r+d*s+e*u+f*v+g*w+h*z=0 ->
 a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0
private lemma baseFree {p q r s u v w z:F[X]} {k t:ℕ}(pn:p≠0)(dp:p.natDegree=k)(dq:q.natDegree=k+128)(dr:r.natDegree=k+64)(ds:s.natDegree=k+t)(du:u.natDegree=k+192)(dv:v.natDegree=k+128+t)(dw:w.natDegree=k+64+t)(dz:z.natDegree=k+192+t)(tp:0<t)(tl:t<64) : Free p q r s u v w z:=by
 intro a b c d e f g h pa pb pc pd pe pf pg ph he;obtain ⟨a,rfl⟩:=pa;obtain ⟨b,rfl⟩:=pb;obtain ⟨c,rfl⟩:=pc;obtain ⟨d,rfl⟩:=pd;obtain ⟨e,rfl⟩:=pe;obtain ⟨f,rfl⟩:=pf;obtain ⟨g,rfl⟩:=pg;obtain ⟨h,rfl⟩:=ph;let m:=if t=1 then 2 else 1;have mm:m≠t /\ 0<m /\ m<64:=by unfold m;split <;>omega
 have l {A:F[X]} {n:ℕ} (bd:A.natDegree=n) (pos:0<n) : A≠0:=by
  intro x;rw[x,natDegree_zero] at bd;omega
 have ae:Function.Injective (fun j:Fin 9 =>
  ![p.natDegree,q.natDegree,r.natDegree,s.natDegree,u.natDegree,v.natDegree,w.natDegree,z.natDegree,
    ((Polynomial.X:F[X])^(k+m)).natDegree] j%256):=by
   rw[dp,dq,dr,ds,du,dv,dw,dz,natDegree_X_pow];let T:Fin 9 -> ℕ:=![0,128,64,t,192,128+t,64+t,192+t,m]
   have ih:Function.Injective T:=by
    clear*-tp tl mm;let q:Fin 9 -> ℕ:=![0,2,1,0,3,2,1,3,0];let r:Fin 9 -> ℕ:=![0,0,0,t,0,t,t,t,m];let g:Fin 9 -> Fin 3:=![0,0,0,1,0,1,1,1,2]
    have aa : ∀ a:Fin 9,T a = 64 * q a + r a /\ r a < 64:=by
     intro a;fin_cases a <;> dsimp[T,q,r] <;> omega
    have o : ∀ a:Fin 9,r a = match g a with | 0=>0 | 1=>t | 2=>m:=by
     intro a;fin_cases a <;> rfl
    have ac : ∀ a b:Fin 3,(match a with | 0=>0 | 1=>t | 2=>m) = (match b with | 0=>0 | 1=>t | 2=>m) -> a = b:=by
     intro a b hab;fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | omega
    have ab:Function.Injective (fun a:Fin 9=>(g a,q a)):=by decide
    intro x y h;have hx:=aa x;have hy:=aa y
    have hq:q x = q y:=by omega
    have ad:r x = r y:=by omega
    exact ab (Prod.ext (ac (g x) (g y) (by rw[<- o x,<- o y,ad])) hq)
   have bd (x:Fin 9):T x < 256:=by fin_cases x <;> simp[T] <;> omega
   have eq : ![k,k+128,k+64,k+t,k+192,k+128+t,k+64+t,k+192+t,k+m]=
    fun j=>k+T j:=by funext j;fin_cases j <;> simp[T,add_assoc]
   intro i j h;rw[eq] at h;change (k+T i)%256=(k+T j)%256 at h;have:=bd i;have:=bd j;apply ih;omega
 obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ :=
  indep9 a b c d e f g h 0 p q r s u v w z _ ⟨pn,l dq (by omega),l dr (by omega),l ds (by omega),
    l du (by omega),l dv (by omega),l dw (by omega),l dz (by omega),pow_ne_zero _ X_ne_zero⟩
    ae (by simp[he])
 simp
private lemma gram31 {A M E L T a D j:F[X]} {v:ℕ}(i:E≠0)(q:L.natDegree=128)(dt:T.natDegree=64)(o:A.natDegree=E.natDegree+64)(p:M.natDegree=2*E.natDegree+v)(g:a.natDegree=0)(f:D.natDegree=0)(y:j.natDegree=0)(vp:0<v)(vl:v<64) :
 Free (E^3) (L*E^3) (A*E^2) (M*E)
  (L*A*E^2+a*T*E^3) (L*M*E+D*T*E^3) (A*M-a*D*T*E^3)
  (L*(A*M)+a*T*M*E+D*T*A*E^2+a*D*L*T*E^3-a*D*j*T*E^3):=by
 have l {B:F[X]} {n:ℕ} (bd:B.natDegree=n) (pos:0<n) : B≠0:=by
  intro x;rw[x,natDegree_zero] at bd;omega
 have d:=l q (by decide)
 have e:=l o (by omega)
 have h:=l p (by omega)
 have r:=pow_ne_zero 2 i;have s:=pow_ne_zero 3 i;have z:=natDegree_pow E 2;have c:=natDegree_pow E 3;have am:=natDegree_mul e h;have w:=mul_ne_zero e h;have r1:=natDegree_mul d s;have r2:=natDegree_mul e r;have r3:=natDegree_mul h i;have r4:=natDegree_mul (mul_ne_zero d e) r;have r5:=natDegree_mul (mul_ne_zero d h) i;have r7:=natDegree_mul d w;rw[natDegree_mul d e] at r4;rw[natDegree_mul d h] at r5
 have b {u x:F[X]} {n m:ℕ} (hu:u.natDegree<=n) (hx:x.natDegree<=m) :
   (u*x).natDegree<=n+m:=natDegree_mul_le.trans (Nat.add_le_add hu hx)
 have t4:=b (b g.le dt.le) c.le;have t5:=b (b f.le dt.le) c.le;have t6:=b (b (b g.le f.le) dt.le) c.le;have aa:=b (b (b g.le dt.le) p.le) (le_refl E.natDegree);have ab:=b (b (b f.le dt.le) o.le) z.le;have ac:=b (b (b (b g.le f.le) q.le) dt.le) c.le;have ad:=b (b (b (b g.le f.le) y.le) dt.le) c.le;refine baseFree (k:=3*E.natDegree) (t:=v) s c ?_ ?_ ?_ ?_ ?_ ?_ ?_ vp vl
 . omega
 . omega
 . omega
 . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 . rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
 have a1:=natDegree_add_eq_left_of_natDegree_lt (show (a*T*M*E).natDegree < (L*(A*M)).natDegree by omega)
 have a2:=natDegree_add_eq_left_of_natDegree_lt
    (show (D*T*A*E^2).natDegree < (L*(A*M)+a*T*M*E).natDegree by omega)
 have a3:=natDegree_add_eq_left_of_natDegree_lt
    (show (a*D*L*T*E^3).natDegree < (L*(A*M)+a*T*M*E+D*T*A*E^2).natDegree by omega)
 rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)]
 omega
private def uAoA (E L P Q:F[X]) : Prop :=
 ∀ ⦃x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃:F[X]⦄,
   udn x₀ -> udn x₁ -> udn x₂ -> udn x₃ ->
   udn y₀ -> udn y₁ -> udn y₂ -> udn y₃ ->
   (x₀+y₀*L)*E^3+(x₁+y₁*L)*P*E^2+(x₂+y₂*L)*Q*E+(x₃+y₃*L)*P*Q=0 ->
   x₀=0/\x₁=0/\x₂=0/\x₃=0/\y₀=0/\y₁=0/\y₂=0/\y₃=0
private lemma uCbu {A M E L T a D j k:F[X]} {v:ℕ}(s:E≠0)(r:L.natDegree=128)(dt:T.natDegree=64)(m:A.natDegree=E.natDegree+64)(o:M.natDegree=2*E.natDegree+v)(p:a.natDegree=0)(n:D.natDegree=0)(q:j.natDegree=0)(y:0<v)(x:v<64)(c:udn a)(b:udn D)(d:udn j)(e:udn k)(t:L^2=T+j*L+k) : uAoA E L (A+a*L*E) (M+D*L*E^2):=by
 intro aa x₁ x₂ x₃ y₀ y₁ y₂ y₃ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ he;have i:=gram31 s r dt m o p n q y x;have g:=Pmul c q₃;have h:=Pmul b q₃;have f:=Pmul c b
 have z:=Padd (Padd (Padd (Pmul c q₁) (Pmul b q₂)) (Pmul f p₃))
    (Pmul (Pmul f d) q₃)
 have w:=Padd (Padd (Padd (Pmul c p₁) (Pmul b p₂)) q₀) (Pmul (Pmul f e) q₃)
 have l:=i (Padd p₀ (Pmul z e)) (Padd w (Pmul z d))
  (Padd p₁ (Pmul h e)) (Padd p₂ (Pmul g e))
  (Padd (Padd q₁ (Pmul b p₃)) (Pmul h d))
  (Padd (Padd q₂ (Pmul c p₃)) (Pmul g d))
  p₃ q₃ (by
   linear_combination he -
    ((a*y₁+D*y₂+a*D*x₃+a*D*j*y₃)*E^3 +
    y₃*(a*M*E+D*A*E^2+a*D*L*E^3))*t)
 obtain ⟨z0,z1,z2,z3,z4,z5,rfl,rfl⟩:=l;simp only[mul_zero,zero_mul,add_zero] at z2 z3 z4 z5;simp only[z2,z3,z4,z5,mul_zero,zero_mul,add_zero,zero_add] at z0 z1;exact ⟨z0,z2,z3,rfl,z1,z4,z5,rfl⟩
private lemma uDjW {E L P Q R b c g u:F[X]}(af:uAoA E L P Q)(m:b≠0)(i:udn b)(j:udn c)(k:udn g)(pu:udn u)(ad:P=R-c*E)(ae:Q=b*R^2-g*R*E+(g*c-b*u)*E^2) :
 uvA.u56 E R L:=by
 intro n a₁ a₂ a₃ b₀ b₁ b₂ b₃ he;let t:=n^256;let v:=a₁^256;let f:=a₂^256;let d:=a₃^256;let w:=b₀^256;let y:=b₁^256;let h:=b₂^256;let e:=b₃^256
 have z : (t+w*L)*E^3+(v+y*L)*R*E^2+(f+h*L)*R^2*E+(d+e*L)*R^3=0:=by
  unfold t v f d w y h e;linear_combination he
 clear he;have a (x:F[X]) : udn (x^256):=⟨_,rfl⟩;have mx:=Psub (Pmul k j) (Pmul i pu);have gb:=Padd k (Pmul j i);have ms:=Padd mx (Pmul j k);have l:=Pmul i i;have p:udn (b*d):=Pmul i (a _);have o:udn (b*f+(g+c*b)*d):=Padd (Pmul i (a _)) (Pmul gb (a _));have s:=Psub (Padd (Pmul l (a a₁)) (Pmul k o)) (Pmul ms p)
 have aa:=Padd (Psub (Padd (Pmul l (a n)) (Pmul j s)) (Pmul mx o))
     (Pmul (Pmul j mx) p)
 have r:udn (b*e):=Pmul i (a _);have q:udn (b*h+(g+c*b)*e):=Padd (Pmul i (a _)) (Pmul gb (a _));have g₁:=Psub (Padd (Pmul l (a b₁)) (Pmul k q)) (Pmul ms r)
 have ab:=Padd (Psub (Padd (Pmul l (a b₀)) (Pmul j g₁)) (Pmul mx q))
     (Pmul (Pmul j mx) r)
 have ac:=af aa s o p ab g₁ q r (by
  rw[ad,ae]
  change (n^256 + b₀^256*L)*E^3+(a₁^256+b₁^256*L)*R*E^2+
    (f+h*L)*R^2*E+(d+e*L)*R^3=0 at z
  linear_combination b*b*z)
 obtain ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩:=ac;simp only[f,d,h,e,m,mul_eq_zero,or_false,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A3 B3
 simp only[f,d,h,e,A3,B3,zero_pow (by decide : 256 ≠ 0),mul_zero,add_zero,m,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A2 B2
 simp only[f,d,h,e,A2,A3,B2,B3,zero_pow (by decide : 256 ≠ 0),mul_zero,add_zero,sub_zero,m,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A1 B1
 simp only[f,d,h,e,A1,A2,A3,B1,B2,B3,zero_pow (by decide : 256 ≠ 0),mul_zero,add_zero,sub_zero,m,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A0 B0
 exact ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩
lemma uAz6 {E L T R V W a b c d g h u j k:F[X]} {v:ℕ}(f:E≠0)(dl:L.natDegree=128)(dt:T.natDegree=64)(dv:V.natDegree=E.natDegree+v)(dw:W.natDegree<=2*E.natDegree)(vp:0<v)(vl:v<64)(e:b≠0)(m:b*h-g≠0)(n:a.natDegree=0)(db:b.natDegree=0)(dd:d.natDegree=0)(o:g.natDegree=0)(dh:h.natDegree=0)(dj:j.natDegree=0)(r:udn a)(s:udn b)(pj:udn j)(pk:udn k)(pc:udn c)(pd:udn d)(w:udn g)(ph:udn h)(pu:udn u)(ll:L^2=T+j*L+k)(x:R=V+(a*L+b*T+c)*E)(aa:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2) :
 uvA.u56 E R L:=by
 let A:=V+b*T*E;let M:=(b*h-g)*V*E+b*W;let D:=b*d-g*a
 have i {p q:F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0) : (p*q).natDegree=0 :=
    Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
 have l {p q:F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0) : (p-q).natDegree=0 :=
    Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
 have nD:D.natDegree=0:=l (i db dd) (i o n);have y:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
 have dA:A.natDegree=E.natDegree+64:=by
  have t:=natDegree_mul (mul_ne_zero e y) f;rw[natDegree_mul e y] at t;unfold A;rw[natDegree_add_eq_right_of_natDegree_lt (by omega)]
  omega
 have dM:M.natDegree=2*E.natDegree+v:=by
  have t:=natDegree_mul (mul_ne_zero m vn) f;rw[natDegree_mul m vn,l (i db dh) o] at t;have u:=natDegree_mul_le (p:=b) (q:=W);unfold M;rw[natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega
 have base:=uCbu f dl dt dA dM n nD dj vp vl r
   (Psub (Pmul s pd) (Pmul w r)) pj pk ll
 apply uDjW base e s pc w pu
 . unfold A
   rw[x];ring
 . unfold M D
   rw[aa,x];ring
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw uoI
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
noncomputable section
private lemma drop62 (A B:F[X])(c:0<B.natDegree) :
    ∃ K:F[X],K.natDegree=0 /\ (A-K*B).natDegree<=A.natDegree /\ (A-K*B).natDegree≠B.natDegree /\
       ((A-K*B)=A \/ (A-K*B).natDegree<B.natDegree):=by
  by_cases a:A.natDegree=B.natDegree
  . let K:=C (A.leadingCoeff/B.leadingCoeff)
    have b:B≠0:=by intro e;rw[e,natDegree_zero] at c;omega
    have r:(A-K*B).coeff B.natDegree=0:=by
      unfold K
      rw[coeff_sub,coeff_C_mul,<-a,coeff_natDegree,a,coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),sub_self]
    have l:(A-K*B).natDegree<=A.natDegree:=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans a.ge))
    have n:(A-K*B).natDegree≠B.natDegree:=by
      intro h;rw[<-h,coeff_natDegree,leadingCoeff_eq_zero] at r;rw[r,natDegree_zero] at h;omega
    exact ⟨K,natDegree_C _,l,n,.inr (by omega)⟩
  exact ⟨0,by simp,by simp,by simpa using a,Or.inl (by simp)⟩
private lemma uAt4 (A B D:F[X])(a:0<B.natDegree)(b:0<D.natDegree)(h:D.natDegree<B.natDegree) :
    ∃ K J:F[X],K.natDegree=0 /\ J.natDegree=0 /\ (A-K*B-J*D).natDegree<=A.natDegree /\
       (A-K*B-J*D).natDegree≠B.natDegree /\ (A-K*B-J*D).natDegree≠D.natDegree:=by obtain ⟨K,k,kl,kn,_⟩:=drop62 A B a;obtain ⟨J,j,jl,jn,t⟩:=drop62 (A-K*B) D b;refine ⟨K,J,k,j,jl.trans kl,?_,jn⟩;rcases t with t | t;{rw[t];exact kn};omega
lemma uAt5 (A B D:F[X])(a:0<B.natDegree)(c:0<D.natDegree)(h:D.natDegree≠B.natDegree) :
    ∃ K J:F[X],K.natDegree=0 /\ J.natDegree=0 /\ (A-K*B-J*D).natDegree<=A.natDegree /\
       (A-K*B-J*D).natDegree≠B.natDegree /\ (A-K*B-J*D).natDegree≠D.natDegree:=by rcases lt_or_gt_of_ne h with lt|gt;{exact uAt4 A B D a c lt};obtain ⟨J,K,j,k,t,b,d⟩:=uAt4 A D B c a gt;refine ⟨K,J,k,j,?_⟩;rw[sub_right_comm];exact ⟨t,d,b⟩
lemma u6g [IsAlgClosed F] {A:F[X]}(d:A.natDegree=0) : udn A:=by rw[eq_C_of_natDegree_eq_zero d];obtain ⟨q,e⟩:=IsAlgClosed.exists_pow_nat_eq (A.coeff 0) (n:=256) (by decide);exact ⟨C q,by rw[<-map_pow,e]⟩
private lemma low32 (η:BF64 →+* F) {e p K A B J:F[X]}(h:0<e.natDegree)(o:IsCoprime p e)(k:K.natDegree=0)(a:A.natDegree=0)(b:B.natDegree=0)(j:J.natDegree=0)(V W:F[X])(v:V=e*linear η coV62+p-K*e)(w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2)(g:W.natDegree<e.natDegree):
    C (η coh62)+B=0 /\ C (η cog62)+A≠0 /\ e.natDegree<V.natDegree:=by
  obtain ⟨U,R,rl,eq⟩:=uASy e p h;have f:e≠0:=by intro z;rw[z,natDegree_zero] at h;omega
  have l:R≠0:=by
    intro z;have x:e∣p:=⟨U,by rw[<-eq,z,zero_add]⟩
    have uni:=o.isUnit_of_dvd' x (dvd_refl e);have:=natDegree_eq_zero_of_isUnit uni;omega
  let H:=C (η coh62)+B;let P:=linear η coW62+U^2-C (η coh62)*U-A*linear η coT62-B*(linear η coV62+U-K)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
  have r:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl);apply lt_of_le_of_lt (natDegree_sub_le _ _);rw[natDegree_pow];omega
  have c:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 f) hp;rw[natDegree_pow] at d;rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at g
    omega
  have i:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn l) f;rw[natDegree_mul hn l,r] at d;have:=natDegree_pow R 2;rw[id,c,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at g
    omega
  have s:B=C (η coh62):=by
    rw[eq_neg_of_add_eq_zero_right i,CharTwo.neg_eq]
  have q:linear η coW62+C (η coh62)*linear η coV62+A*linear η coT62+(J+B*K)+U^2=0:=by
    unfold P at c;rw[s] at c ⊢;simp only[sub_eq_add_neg,CharTwo.neg_eq] at c;linear_combination c-C (η coh62)*U*CharTwo.two_eq_zero (R:=F[X])
  have m:(J+B*K).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_add_le _ _).trans (max_le j.le (natDegree_mul_le.trans (by omega))))
  obtain ⟨n,t⟩:=uCWF η A (J+B*K) a m U q;refine ⟨i,n,?_⟩
  have deg:0<(linear η coV62+U-K).natDegree:=by
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact t
  have y:linear η coV62+U-K≠0:=by intro z;rw[z,natDegree_zero] at deg;omega
  have dm:=natDegree_mul f y
  have ve:V=e*(linear η coV62+U-K)+R:=by
    rw[v,<-eq];ring
  rw[ve,natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega
private lemma uDcv (η:BF64 →+* F)(A:F[X])(b:A.natDegree=0) :
    let P:=(linear η coV62)^2-A*linear η coT62
    P.natDegree<=32 \/ 64<=P.natDegree:=by
  intro P
  by_cases h:P.natDegree<=32
  . exact Or.inl h
  right
  have c:P≠0:=by intro a;rw[a,natDegree_zero] at h;omega
  have k:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr c
  have se:(linear η coV62)^2=linear η (ucw.sq coV62):=by
    unfold linear;rw[lsq]
  have s:Sparse P:=by
    intro n hn nn;unfold P at nn;rw[se,coeff_sub,eq_C_of_natDegree_eq_zero b,coeff_C_mul] at nn
    by_cases x:(linear η (ucw.sq coV62)).coeff n=0
    . exact ueW η coT62 n hn (by intro t;rw[x,t,mul_zero,sub_zero] at nn;contradiction)
    exact ueW _ _ _ hn x
  obtain ⟨j,hj⟩:=s _ (by omega) k
  obtain l|l:=le_or_gt j 5
  . have:=Nat.pow_le_pow_right (by decide:0<2) l
    omega
  have:=Nat.pow_le_pow_right (by decide:0<2) (show 6<=j by omega)
  omega
private lemma uAp5 (η:BF64 →+* F) {e p K A B J:F[X]}(g:e≠0)(i:p.natDegree=e.natDegree+32)(k:K.natDegree=0)(a:A.natDegree=0)(b:B.natDegree=0)(j:J.natDegree=0)(V W:F[X])(v:V=e*linear η coV62+p-K*e)(w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2)(d:W.natDegree<2*e.natDegree+64)(q:V.natDegree<=e.natDegree):
    W.natDegree<=2*e.natDegree+32:=by
  let P:=(linear η coV62)^2-A*linear η coT62;let R:=e^2*linear η coW62+(V+K*e)^2-C (η coh62)*p*e-B*(V*e)-J*e^2
  have id:W=P*e^2+R:=by
    unfold P R;rw[w,v,sub_add_cancel,add_pow_char _ _ 2];linear_combination -(linear η coV62*e)^2*CharTwo.two_eq_zero (R:=F[X])
  have n:(linear η coW62).natDegree<=16:=ujC η coW62 4 (by decide)
  have de:=natDegree_pow e 2;have c:(K*e).natDegree<=e.natDegree:=natDegree_mul_le.trans (by omega)
  have l:(V+K*e).natDegree<=e.natDegree:=(natDegree_add_le _ _).trans (max_le q c)
  have f:R.natDegree<=2*e.natDegree+32:=by
    unfold R
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans (by omega)) ?_)) ?_)) ?_)) (natDegree_mul_le.trans (by omega)))
    . rw[natDegree_pow];omega
    . exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    . exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega))
  rcases uDcv η A a with x|x
  . change P.natDegree<=32 at x
    rw[id];exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) f)
  change 64<=P.natDegree at x;have h:P≠0:=by intro t;rw[t,natDegree_zero] at x;omega
  have m:=natDegree_mul h (pow_ne_zero 2 g);rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
  omega
lemma uDih75 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(i:e≠0)(l:IsCoprime p e)(lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))(hi:e.natDegree <= 31)(s:p.natDegree=e.natDegree+32) :
    uvA.Independent e (e*linear η high6+p) (linear η low6) \/
      (12288<=256*p.natDegree /\ uvA.u56 e (e*linear η high6+p) (linear η low6)):=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq;let L:=linear η low6;let R:=e*linear η high6+p;have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2;have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have he:0<e.natDegree:=by omega
  have wt:=pow_ne_zero 2 i;have e2:=natDegree_pow e 2;obtain ⟨K,dK,dv,nv,_⟩:=drop62 (e*V₀+p) e he;let V:=e*V₀+p-K*e;change V.natDegree≠e.natDegree at nv
  have ad:V.natDegree<=e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) s.le))
  have vn:V≠0:=by
    intro vz;have nd:e∣p:=⟨K-V₀,by unfold V at vz;linear_combination vz⟩
    have uni:=l.isUnit_of_dvd' nd (dvd_refl e);have:=natDegree_eq_zero_of_isUnit uni;omega
  have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt;let f:=e^2*W₀+p^2-h*p*e
  have ds:f.natDegree<=2*e.natDegree+64:=by
    unfold f;have:=natDegree_pow p 2;apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain ⟨A,dA,la,na,_⟩:=drop62 f (T*e^2) (by omega)
  have ac:(f-A*(T*e^2)).natDegree<2*e.natDegree+64:=by omega
  have ae:=natDegree_mul vn i
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=uAt5 (f-A*(T*e^2)) (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=f-A*(T*e^2)-B*(V*e)-J*e^2;have nw:W.natDegree<2*e.natDegree+64:=lw.trans_lt ac;change W.natDegree≠(V*e).natDegree at ne;change W.natDegree≠(e^2).natDegree at nu
  have wn:W≠0:=by
    intro wz;have nd:e∣p^2:=⟨-e*W₀+h*p+A*T*e+B*V+J*e,by unfold W f at wz;linear_combination wz⟩
    have uni:=l.pow_left (m:=2);have:=natDegree_eq_zero_of_isUnit (uni.isUnit_of_dvd' nd (dvd_refl e));omega
  have pv:V=e*linear η coV62+p-K*e:=by rw[<-eV]
  have pw:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh,<-eT]
  have rv:R=V+(a*L+b*T+(c+K))*e:=by
    unfold V L R;rw[rr];ring
  have ab:R^2=W+(h+B)*(V*e)+(d*L+(g+A)*T+(u+J+h*K))*e^2:=by
    unfold W f V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  have y:udn (h+B):=u2Q ph (u6g dB);have x:udn (g+A):=u2Q pg (u6g dA);have w:udn (c+K):=u2Q pc (u6g dK);have aa:udn (u+J+h*K):=u2Q (u2Q pu (u6g dJ)) (uAiU ph (u6g dK));have r:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le));have o:(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  by_cases big:2*e.natDegree<W.natDegree+32
  . left
    have lt:W.natDegree<V.natDegree+e.natDegree+64:=by
      by_cases q:V.natDegree<=e.natDegree
      . have:=uAp5 η i s dK dA dB dJ V W pv pw nw q;omega
      omega
    exact uBAw i dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) lt (by omega) (by omega) (by omega)
      an bn da db dd o r pa pb pj pk pm pn w pd x y aa pt ll tt rv ab
  right
  obtain ⟨hz,gn,q⟩:=low32 η he l dK dA dB dJ V W pv pw (by omega)
  rw[<-eh] at hz;rw[<-eg] at gn;have D:b*(h+B)-(g+A)≠0:=by rw[hz,mul_zero,zero_sub];exact neg_ne_zero.mpr gn
  refine ⟨by omega,?_⟩
  exact uAz6 (v:=V.natDegree-e.natDegree) i dl dt (V:=V) (W:=W) (by omega)
    (by omega) (by omega) (by omega) bn D da db dd o r dj pa pb pj pk w pd x y aa ll rv ab
lemma uDih [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(c:e≠0)(a:IsCoprime p e)(d:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))(_hi:max e.natDegree p.natDegree <= 55)(b:p.natDegree=e.natDegree+32) :
    uvA.Independent e (e*linear η high6+p) (linear η low6) \/
      (12288<=256*p.natDegree /\ uvA.u56 e (e*linear η high6+p) (linear η low6)):=
  uDih75 η c a d (by omega) b
lemma uDih76_34 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(i:e ≠ 0)(l:IsCoprime p e)(he : 0 < e.natDegree)(hi:e.natDegree <= 31)(s:p.natDegree = e.natDegree + 32) :
    uvA.Independent34 e (e * linear η high6 + p) (linear η low6) \/
      (12288 <= 256 * p.natDegree /\ uvA.u56 e (e * linear η high6 + p) (linear η low6)):=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq;let L:=linear η low6;let R:=e * linear η high6 + p
  have dl:L.natDegree = 128:=udv η low6 7 ujt.1 ujt.2;have dj:j.natDegree = 0:=by rw[ej,natDegree_C]
  have wt:=pow_ne_zero 2 i;have e2:=natDegree_pow e 2;obtain ⟨K,dK,dv,nv,_⟩:=drop62 (e * V₀ + p) e he;let V:=e * V₀ + p - K * e;change V.natDegree ≠ e.natDegree at nv
  have ad:V.natDegree <= e.natDegree + 32 :=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) s.le))
  have vn:V ≠ 0:=by
    intro vz;have nd:e ∣ p:=⟨K - V₀,by unfold V at vz;linear_combination vz⟩
    have uni:=l.isUnit_of_dvd' nd (dvd_refl e);have:=natDegree_eq_zero_of_isUnit uni;omega
  have t0:T ≠ 0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt;let f:=e ^ 2 * W₀ + p ^ 2 - h * p * e
  have ds:f.natDegree <= 2 * e.natDegree + 64:=by
    unfold f;have:=natDegree_pow p 2;apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain ⟨A,dA,la,na,_⟩:=drop62 f (T * e ^ 2) (by omega)
  have ac : (f - A * (T * e ^ 2)).natDegree < 2 * e.natDegree + 64:=by omega
  have ae:=natDegree_mul vn i
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=uAt5 (f - A * (T * e ^ 2)) (V * e) (e ^ 2)
    (by omega) (by omega) (by omega)
  let W:=f - A * (T * e ^ 2) - B * (V * e) - J * e ^ 2;have nw:W.natDegree < 2 * e.natDegree + 64:=lw.trans_lt ac;change W.natDegree ≠ (V * e).natDegree at ne;change W.natDegree ≠ (e ^ 2).natDegree at nu
  have wn:W ≠ 0:=by
    intro wz;have nd:e ∣ p ^ 2:=⟨-e * W₀ + h * p + A * T * e + B * V + J * e,by unfold W f at wz;linear_combination wz⟩
    have uni:=l.pow_left (m:=2);have:=natDegree_eq_zero_of_isUnit (uni.isUnit_of_dvd' nd (dvd_refl e));omega
  have pv:V = e * linear η coV62 + p - K * e:=by rw[<- eV]
  have pw:W = e ^ 2 * linear η coW62 + p ^ 2 - C (η coh62) * p * e - A * (linear η coT62 * e ^ 2) - B * (V * e) - J * e ^ 2:=by
    rw[<- eW,<- eh,<- eT]
  have rv:R = V + (a * L + b * T + (c + K)) * e:=by unfold V L R;rw[rr];ring
  have ab:R ^ 2 = W + (h + B) * (V * e) + (d * L + (g + A) * T + (u + J + h * K)) * e ^ 2:=by
    unfold W f V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  have y:udn (h + B):=u2Q ph (u6g dB);have x:udn (g + A):=u2Q pg (u6g dA);have w:udn (c + K):=u2Q pc (u6g dK);have aa:udn (u + J + h * K):=u2Q (u2Q pu (u6g dJ)) (uAiU ph (u6g dK));have r : (h + B).natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le));have o : (g + A).natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  by_cases big : 2 * e.natDegree < W.natDegree + 32
  . left
    have lt:W.natDegree < V.natDegree + e.natDegree + 64:=by
      by_cases q:V.natDegree <= e.natDegree
      . have:=uAp5 η i s dK dA dB dJ V W pv pw nw q;omega
      . omega
    exact uBAw34 i dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) lt (by omega) (by omega) (by omega)
      da db dd o r pa pb pj pk pm pn w pd x y aa pt ll tt rv ab
  . right
    obtain ⟨hz,gn,q⟩:=low32 η he l dK dA dB dJ V W pv pw (by omega)
    rw[<- eh] at hz;rw[<- eg] at gn
    have D:b * (h + B) - (g + A) ≠ 0:=by rw[hz,mul_zero,zero_sub];exact neg_ne_zero.mpr gn
    refine ⟨by omega,?_⟩
    exact uAz6 (v:=V.natDegree - e.natDegree) i dl dt (V:=V) (W:=W) (by omega)
      (by omega) (by omega) (by omega) bn D da db dd o r dj pa pb pj pk w pd x y aa ll rv ab
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Tall
section UnitNarrow62Sixteen
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
noncomputable section
private def uAVq {K:Type} [Field K](h a b c d e f:K) :=
 ((((a^2+h^2*b)^2+h^6*c)^2+h^14*d)^2+h^30*e)^2+h^62*f
private def at16 (i:ℕ) :=
 cob62^2 * atIndex coW62 i + cob62*(cog62+cob62*coh62)*atIndex coV62 i
private def at16Fast (i:ℕ) : BF64 :=
  FastBF64.fastMul (FastBF64.fastSq cob62) (atIndex coW62 i) +
  FastBF64.fastMul (FastBF64.fastMul cob62 (cog62 + FastBF64.fastMul cob62 coh62)) (atIndex coV62 i)
private lemma at16Fast_eq (i:ℕ) : at16Fast i = at16 i:=by simp only[at16Fast,at16,FastBF64.fastMul_eq,FastBF64.fastSq_eq]
private def uAVqFast (h a b c d e f:BF64) : BF64 :=
  let h2:=FastBF64.fastSq h;let h4:=FastBF64.fastSq h2;let h6:=FastBF64.fastMul h4 h2
  let h8:=FastBF64.fastSq h4;let h14:=FastBF64.fastMul h8 h6;let h16:=FastBF64.fastSq h8
  let h30:=FastBF64.fastMul h16 h14;let h32:=FastBF64.fastSq h16;let h62:=FastBF64.fastMul h32 h30
  let g:=FastBF64.fastSq a + FastBF64.fastMul h2 b;let i:=FastBF64.fastSq g + FastBF64.fastMul h6 c;let j:=FastBF64.fastSq i + FastBF64.fastMul h14 d;let k:=FastBF64.fastSq j + FastBF64.fastMul h30 e
  FastBF64.fastSq k + FastBF64.fastMul h62 f
private lemma uAVqFast_eq (h a b c d e f:BF64) :
    uAVqFast h a b c d e f = uAVq h a b c d e f:=by
  simp only[uAVqFast,uAVq,FastBF64.fastMul_eq,FastBF64.fastSq_eq,<- pow_mul,<- pow_add]
private lemma uBUb :
 uAVq cog62 (at16 0) (at16 1) (at16 2) (at16 3) (at16 4) (at16 5) ≠ 0:=by
 rw[<- uAVqFast_eq,<- at16Fast_eq 0,<- at16Fast_eq 1,<- at16Fast_eq 2,<- at16Fast_eq 3,<- at16Fast_eq 4,<- at16Fast_eq 5];decide +kernel
private lemma uD0t (h d a b c e:F) :
 uAVq h (h*d) (d^2+h*a) (a^2+h*b) (b^2+h*c) (c^2+h*e) (e^2)=0:=by
 unfold uAVq
 have h1 : (h*d)^2+h^2*(d^2+h*a)=h^3*a:=by
  rw[mul_pow,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h2 : (h^3*a)^2+h^6*(a^2+h*b)=h^7*b:=by
  rw[mul_pow,<-pow_mul,show 3*2=6 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h3 : (h^7*b)^2+h^14*(b^2+h*c)=h^15*c:=by
  rw[mul_pow,<-pow_mul,show 7*2=14 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h4 : (h^15*c)^2+h^30*(c^2+h*e)=h^31*e:=by
  rw[mul_pow,<-pow_mul,show 15*2=30 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 rw[h1,h2,h3,h4,mul_pow,<-pow_mul,show 31*2=62 by decide,CharTwo.add_self_eq_zero]
private lemma uCb3 (η:BF64 →+* F)(A:F[X])(d:A.natDegree<=16)
    {H:F[X]}(f:C (η cob62)*H=C (η cog62)) :
 0 < (linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A).natDegree:=by
 by_contra! lo
 let a:=C (η cob62)*A;have e:a.natDegree<=16:=(natDegree_C_mul_le _ _).trans d
 have k:=natDegree_mul_le (p:=(C (η cob62))^2)
   (q:=linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)
 rw[natDegree_pow,natDegree_C] at k
 have v:(C (η cob62))^2*(linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)=
    C (η (cob62^2))*linear η coW62+C (η (cob62*(cog62+cob62*coh62)))*linear η coV62+a^2+C (η cog62)*a:=by
   simp only[a,sub_eq_add_neg,CharTwo.neg_eq,map_pow,map_mul,map_add];rw[<-f];ring
 rw[v] at k
 have c (n:ℕ) : η (at16 n) = (a^2).coeff (2^n) + η cog62*a.coeff (2^n):=by
  have b:=coeff_eq_zero_of_natDegree_lt (n:=2^n) (k.trans_lt (by have:=(show 0 < (2:ℕ)^n by positivity);omega))
  rw[coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,uek,uek] at b;rw[at16,map_add,map_mul,map_mul];rw[add_assoc] at b;exact (eq_neg_of_add_eq_zero_left b).trans (CharTwo.neg_eq _)
 have no:=(map_ne_zero η).mpr uBUb;simp only[uAVq,map_add,map_mul,map_pow,c,uAry] at no;apply no;norm_num[coeff_eq_zero_of_natDegree_lt (e.trans_lt (show 16<32 by decide))]
 exact uD0t _ _ _ _ _ _
lemma uBkm (η:BF64 →+* F) {e p:F[X]}(c : 0<e.natDegree)(j:p.natDegree <= e.natDegree+16) {H:F[X]}(b:C (η cob62)*H=C (η cog62)) :
 2*e.natDegree < (e^2*linear η coW62+p^2-C (η coh62)*p*e-(H-C (η coh62))*(e*linear η coV62+p)*e).natDegree:=by
 obtain ⟨A,B,bl,ef⟩:=uASy e p c;have a:e≠0:=by intro z;rw[z,natDegree_zero] at c;omega
 have i:=uBCZ A B e p _ a j bl.le ef;have o:=uCb3 η A i b
 have k:linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A ≠0:=by
  intro z;rw[z,natDegree_zero] at o;omega
 have h:=natDegree_mul (pow_ne_zero 2 a) k;rw[natDegree_pow] at h;have g:η cob62≠0:=(map_ne_zero η).mpr (by decide +kernel)
 have d:=congrArg natDegree b;rw[natDegree_C_mul g,natDegree_C] at d
 have t : (B^2-H*B*e).natDegree<=2*e.natDegree:=by
   apply (natDegree_sub_le _ _).trans;rw[natDegree_pow];exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
 have f:e^2*linear η coW62+p^2-C (η coh62)*p*e-(H-C (η coh62))*(e*linear η coV62+p)*e=
   e^2*(linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)+(B^2-H*B*e):=by
  rw[<- ef,add_pow_char _ _ 2];ring
 rw[f,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw uoI
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
noncomputable section
private lemma low16 (η:BF64 →+* F) {e p B J:F[X]}(f:0<e.natDegree)(h:IsCoprime p e)(b:B.natDegree=0)(j:J.natDegree=0)(V W:F[X])(v:V=e*linear η coV62+p)(w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-B*(V*e)-J*e^2) :
    e.natDegree<=W.natDegree:=by
  by_contra! low
  obtain ⟨U,R,rl,eq⟩:=uASy e p f;have c:e≠0:=by intro z;rw[z,natDegree_zero] at f;omega
  have g:R≠0:=by
    intro z;have m:e∣p:=⟨U,by rw[<-eq,z,zero_add]⟩
    have uni:=h.isUnit_of_dvd' m (dvd_refl e);have:=natDegree_eq_zero_of_isUnit uni;omega
  let H:=C (η coh62)+B;let P:=linear η coW62+U^2-C (η coh62)*U-B*(linear η coV62+U)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
  have i:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have n:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl);apply lt_of_le_of_lt (natDegree_sub_le _ _);rw[natDegree_pow];omega
  have a:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 c) hp;rw[natDegree_pow] at d;rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  have l:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn g) c;rw[natDegree_mul hn g,i] at d;have:=natDegree_pow R 2;rw[id,a,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low
    omega
  have k:B=C (η coh62):=by
    rw[eq_neg_of_add_eq_zero_right l,CharTwo.neg_eq]
  have q:linear η coW62+C (η coh62)*linear η coV62+0*linear η coT62+J+U^2=0:=by
    unfold P at a;rw[k] at a;simp only[sub_eq_add_neg,CharTwo.neg_eq] at a;linear_combination a-C (η coh62)*U*CharTwo.two_eq_zero (R:=F[X])
  have ds : (U^2).derivative=0:=by
    rw[pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
  have de:=congrArg derivative q
  rw[derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero j,
    derivative_C,add_zero,map_zero] at de
  apply uBNv η 0 natDegree_zero _ de;rw[add_zero,<-map_mul,<-map_mul,<-map_sub,<-map_sub];exact C_ne_zero.mpr ((map_ne_zero η).mpr (by rw[CharTwo.sub_eq_add];decide +kernel))
lemma uDPm75 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(i:e≠0)(ab:IsCoprime p e)(lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))(ad:p.natDegree=e.natDegree+16) :
    uvA.Independent e (e*linear η high6+p) (linear η low6) \/
      (12288<=256*p.natDegree /\ uvA.u56 e (e*linear η high6+p) (linear η low6)):=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq;let L:=linear η low6;let R:=e*linear η high6+p;have s:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2;have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have he:0<e.natDegree:=by omega
  have wt:=pow_ne_zero 2 i;have e2:=natDegree_pow e 2;let V:=e*V₀+p;have nz:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul i nz;unfold V;rw[natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have y:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
  let f:=e^2*W₀+p^2-h*p*e
  have ds:f.natDegree<=2*e.natDegree+32:=by
    unfold f;have:=natDegree_pow p 2;apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have ae:=natDegree_mul y i
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=uAt5 f (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=f-B*(V*e)-J*e^2;have nw:W.natDegree<=2*e.natDegree+32:=lw.trans ds;change W.natDegree≠(V*e).natDegree at ne;change W.natDegree≠(e^2).natDegree at nu;have v:V=e*linear η coV62+p:=by rw[<-eV]
  have w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh]
  have low:=low16 η he ab dB dJ V W v w;have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at low;omega
  have x:R=V+(a*L+b*T+c)*e:=by
    unfold V L R;rw[rr];ring
  have r:R^2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W f V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  have o:udn (h+B):=u2Q ph (u6g dB);have q:udn (u+J):=u2Q pu (u6g dJ);have l:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases big:2*e.natDegree<W.natDegree+32
  . left
    exact uBAw i s dt (V:=V) (W:=W) rfl rfl dn y wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      an bn da db dd dg l pa pb pj pk pm pn pc pd pg o q pt ll tt x r
  right
  have D:b*(h+B)-g≠0:=by
    intro z;have eq:=sub_eq_zero.mp z;rw[eb,eg] at eq;have aa:=uBkm η he ad.le eq
    have ac:e^2*linear η coW62+p^2-C (η coh62)*p*e-((h+B)-C (η coh62))*(e*linear η coV62+p)*e =
        W+J*e^2:=by rw[<-eh,w,v,<-eh];ring
    rw[ac] at aa
    have t:(W+J*e^2).natDegree<=2*e.natDegree:=
      (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    omega
  refine ⟨by omega,?_⟩
  exact uAz6 i s dt dv (W:=W) (by omega) (by decide) (by decide)
    bn D da db dd dg l dj pa pb pj pk pc pd pg o q ll x r
lemma uDPm [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(c:e≠0)(a:IsCoprime p e)(d:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))(_hi:max e.natDegree p.natDegree <= 55)(b:p.natDegree=e.natDegree+16) :
    uvA.Independent e (e*linear η high6+p) (linear η low6) \/
      (12288<=256*p.natDegree /\ uvA.u56 e (e*linear η high6+p) (linear η low6)):=
  uDPm75 η c a d b
lemma uDPm76_34 [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(i:e ≠ 0)(ab:IsCoprime p e)(v : 0 < e.natDegree)(ad:p.natDegree = e.natDegree + 16) :
    uvA.Independent34 e (e * linear η high6 + p) (linear η low6) \/
      (12288 <= 256 * p.natDegree /\ uvA.u56 e (e * linear η high6 + p) (linear η low6)):=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq;let L:=linear η low6;let R:=e * linear η high6 + p
  have s:L.natDegree = 128:=udv η low6 7 ujt.1 ujt.2;have dj:j.natDegree = 0:=by rw[ej,natDegree_C]
  have wt:=pow_ne_zero 2 i;have e2:=natDegree_pow e 2;let V:=e * V₀ + p;have nz:V₀ ≠ 0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have dv:V.natDegree = e.natDegree + 32:=by
    have k:=natDegree_mul i nz;unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have vn:V ≠ 0:=by intro z;rw[z,natDegree_zero] at dv;omega
  let f:=e ^ 2 * W₀ + p ^ 2 - h * p * e
  have ds:f.natDegree <= 2 * e.natDegree + 32:=by
    unfold f;have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have ae:=natDegree_mul vn i;obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=uAt5 f (V * e) (e ^ 2) (by omega) (by omega) (by omega)
  let W:=f - B * (V * e) - J * e ^ 2;have nw:W.natDegree <= 2 * e.natDegree + 32:=lw.trans ds;change W.natDegree ≠ (V * e).natDegree at ne;change W.natDegree ≠ (e ^ 2).natDegree at nu;have w:V = e * linear η coV62 + p:=by rw[<- eV]
  have x:W = e ^ 2 * linear η coW62 + p ^ 2 - C (η coh62) * p * e - B * (V * e) - J * e ^ 2:=by
    rw[<- eW,<- eh]
  have low:=low16 η v ab dB dJ V W w x;have wn:W ≠ 0:=by intro wz;rw[wz,natDegree_zero] at low;omega
  have y:R = V + (a * L + b * T + c) * e:=by unfold V L R;rw[rr];ring
  have r:R ^ 2 = W + (h + B) * (V * e) + (d * L + g * T + (u + J)) * e ^ 2:=by
    unfold W f V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  have o:udn (h + B):=u2Q ph (u6g dB);have q:udn (u + J):=u2Q pu (u6g dJ);have l : (h + B).natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases big : 2 * e.natDegree < W.natDegree + 32
  . left
    exact uBAw34 i s dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      da db dd dg l pa pb pj pk pm pn pc pd pg o q pt ll tt y r
  . right
    have D:b * (h + B) - g ≠ 0:=by
      intro z;have eq:=sub_eq_zero.mp z;rw[eb,eg] at eq;have aa:=uBkm η v ad.le eq
      have ac:e ^ 2 * linear η coW62 + p ^ 2 - C (η coh62) * p * e -
          ((h + B) - C (η coh62)) * (e * linear η coV62 + p) * e = W + J * e ^ 2:=by
        rw[<- eh,x,w,<- eh];ring
      rw[ac] at aa
      have t : (W + J * e ^ 2).natDegree <= 2 * e.natDegree :=
        (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
      omega
    refine ⟨by omega,?_⟩
    exact uAz6 i s dt dv (W:=W) (by omega) (by decide) (by decide)
      bn D da db dd dg l dj pa pb pj pk pc pd pg o q ll y r
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Sixteen
section UnitNarrow62Zero
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw uoI
open scoped BigOperators Classical
noncomputable section
private def z0Ar:BF64:=elt 0x15d6205873e94108
private def z0Dr:BF64:=elt 0x15cf0978b6a32bd1
private def z0Jr:BF64:=elt 0xe901469433e8e879
private def z0T6inv:BF64:=elt 0x477582ba919d4303
private lemma z0Ar_pow:z0Ar ^ 256 = coa62:=by rw[show (256:ℕ) = 2 ^ 8 by decide,<- FastBF64.fastPow2_eq];decide +kernel
private lemma z0Dr_pow:z0Dr ^ 256 = cod62:=by rw[show (256:ℕ) = 2 ^ 8 by decide,<- FastBF64.fastPow2_eq];decide +kernel
private lemma z0Jr_pow:z0Jr ^ 256 = coj62:=by rw[show (256:ℕ) = 2 ^ 8 by decide,<- FastBF64.fastPow2_eq];decide +kernel
private lemma z0T6_mul:z0T6inv * atIndex coT62 6 = 1:=by rw[<- FastBF64.fastMul_eq];decide +kernel
private abbrev P3:=List (ℕ × ℕ × ℕ × BF64)
private def p3Eval {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(a b c:F)(p:P3) : F :=
  (p.map fun t=>η t.2.2.2 * a ^ t.1 * b ^ t.2.1 * c ^ t.2.2.1).sum
private def p3Mul (p q:P3) : P3 :=
  p.flatMap fun a=>q.map fun b=>(a.1 + b.1,a.2.1 + b.2.1,a.2.2.1 + b.2.2.1,FastBF64.fastMul a.2.2.2 b.2.2.2)
private def p3Coeff (p:P3)(i j k:ℕ) : BF64 :=
  (p.filter fun t=>t.1 == i && t.2.1 == j && t.2.2.1 == k).foldl (fun acc t=>acc + t.2.2.2) 0
private def p3AllMonoms:List (ℕ × ℕ × ℕ) :=
  (List.range 5).flatMap fun i =>
    (List.range (5 - i)).flatMap fun j =>
      (List.range (5 - i - j)).map fun k=>(i,j,k)
private def p3Norm (p:P3) : List BF64 :=
  p3AllMonoms.map fun m=>p3Coeff p m.1 m.2.1 m.2.2
private lemma p3Eval_append {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(a b c:F)(p q:P3) :
    p3Eval η a b c (p ++ q) = p3Eval η a b c p + p3Eval η a b c q:=by
  simp[p3Eval]
private lemma p3Eval_map_mul {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(c d e:F)(a:ℕ × ℕ × ℕ × BF64)(q:P3) :
    p3Eval η c d e (q.map fun b=>(a.1 + b.1,a.2.1 + b.2.1,a.2.2.1 + b.2.2.1,FastBF64.fastMul a.2.2.2 b.2.2.2)) =
    (η a.2.2.2 * c ^ a.1 * d ^ a.2.1 * e ^ a.2.2.1) * p3Eval η c d e q:=by
  induction q with
  | nil=>simp[p3Eval]
  | cons b qs ihq =>
    simp only[p3Eval,List.map_cons,List.sum_cons,mul_add] at ihq ⊢;rw[ihq];congr 1
    rw[FastBF64.fastMul_eq,map_mul,pow_add,pow_add,pow_add];ring
private lemma p3Eval_mul {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(c d e:F)(p q:P3) :
    p3Eval η c d e (p3Mul p q) = p3Eval η c d e p * p3Eval η c d e q:=by
  induction p with
  | nil=>simp[p3Mul,p3Eval]
  | cons a ps ih =>
    change p3Eval η c d e ((q.map fun b=>(a.1 + b.1,a.2.1 + b.2.1,a.2.2.1 + b.2.2.1,FastBF64.fastMul a.2.2.2 b.2.2.2)) ++ p3Mul ps q) = _
    rw[p3Eval_append,p3Eval_map_mul,ih];simp only[p3Eval,List.map_cons,List.sum_cons,add_mul]
private lemma foldl_add_map {F:Type} [Field F](η:BF64 →+* F)(l:P3)(b:BF64) :
    η (l.foldl (fun a t=>a + t.2.2.2) b) = η b + (l.map fun t=>η t.2.2.2).sum:=by
  induction l generalizing b with
  | nil=>simp
  | cons t ts ih =>
    simp only[List.foldl_cons,List.map_cons,List.sum_cons,ih,map_add];ring
private lemma p3Eval_eq_norm_sum {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(c d e:F)(p:P3)(i : ∀ t ∈ p,t.1 + t.2.1 + t.2.2.1 <= 4) :
    p3Eval η c d e p = (p3AllMonoms.map fun m=>η (p3Coeff p m.1 m.2.1 m.2.2) * c ^ m.1 * d ^ m.2.1 * e ^ m.2.2).sum:=by
  have o:p3AllMonoms.Nodup:=by decide +kernel
  have j : ∀ (l:List (ℕ × ℕ × ℕ)) (f g:ℕ × ℕ × ℕ -> F),
      (l.map fun m=>f m + g m).sum = (l.map f).sum + (l.map g).sum:=by
    intro l f g;induction l with
    | nil=>simp
    | cons a as ih=>simp only[List.map_cons,List.sum_cons,ih];ring
  have h : ∀ l:List (ℕ × ℕ × ℕ),(l.map fun _=>(0:F)).sum = 0:=by
    intro l;induction l with | nil=>rfl | cons _ _ ih=>simp[ih]
  induction p with
  | nil =>
    have w : ∀ m ∈ p3AllMonoms,η (p3Coeff [] m.1 m.2.1 m.2.2) * c ^ m.1 * d ^ m.2.1 * e ^ m.2.2 = 0:=by
      intro m _;simp[p3Coeff]
    rw[p3Eval,List.map_nil,List.sum_nil,List.map_congr_left w,h]
  | cons t ts ih =>
    have v:=i t (List.mem_cons_self ..);have s : ∀ u ∈ ts,u.1 + u.2.1 + u.2.2.1 <= 4:=fun u hu=>i u (List.mem_cons_of_mem _ hu)
    rw[p3Eval,List.map_cons,List.sum_cons,<- p3Eval,ih s]
    have n (m:ℕ × ℕ × ℕ) :
        η (p3Coeff (t :: ts) m.1 m.2.1 m.2.2) * c ^ m.1 * d ^ m.2.1 * e ^ m.2.2 =
        (if t.1 == m.1 && t.2.1 == m.2.1 && t.2.2.1 == m.2.2 then η t.2.2.2 * c ^ t.1 * d ^ t.2.1 * e ^ t.2.2.1 else 0) +
        η (p3Coeff ts m.1 m.2.1 m.2.2) * c ^ m.1 * d ^ m.2.1 * e ^ m.2.2:=by
      unfold p3Coeff;rw[List.filter_cons];split_ifs with hc
      . rw[List.foldl_cons,zero_add,foldl_add_map,foldl_add_map,map_zero,zero_add]
        simp only[Bool.and_eq_true,beq_iff_eq] at hc;rcases hc with ⟨⟨h1,h2⟩,h3⟩;rw[h1,h2,h3];ring
      . rw[zero_add]
    rw[List.map_congr_left (fun m _=>n m),j];congr 1
    let f:ℕ × ℕ × ℕ -> F:=fun m=>if t.1 == m.1 && t.2.1 == m.2.1 && t.2.2.1 == m.2.2 then η t.2.2.2 * c ^ t.1 * d ^ t.2.1 * e ^ t.2.2.1 else 0
    have q : (t.1,t.2.1,t.2.2.1) ∈ p3AllMonoms:=by
      simp only[p3AllMonoms,List.mem_flatMap,List.mem_map,List.mem_range];exact ⟨t.1,by omega,t.2.1,by omega,t.2.2.1,by omega,rfl⟩
    have k : ∀ l:List (ℕ × ℕ × ℕ),l.Nodup -> (t.1,t.2.1,t.2.2.1) ∈ l ->
        (l.map f).sum = η t.2.2.2 * c ^ t.1 * d ^ t.2.1 * e ^ t.2.2.1:=by
      intro l hl hm
      induction l with
      | nil=>cases hm
      | cons a as iha =>
        rw[List.nodup_cons] at hl;simp only[List.map_cons,List.sum_cons];rcases List.mem_cons.mp hm with rfl | hma
        . have w : ∀ b ∈ as,f b = 0:=fun b hb=>by
            simp only[f];split_ifs with hc
            . simp only[Bool.and_eq_true,beq_iff_eq] at hc
              exfalso;apply hl.1;rcases b with ⟨b1,b2,b3⟩;rcases hc with ⟨⟨rfl,rfl⟩,rfl⟩;exact hb
            . rfl
          have h0 : (as.map f).sum = 0:=by rw[List.map_congr_left w,h]
          rw[h0,add_zero];simp[f]
        . have r:f a = 0:=by
            simp only[f];split_ifs with hc
            . simp only[Bool.and_eq_true,beq_iff_eq] at hc
              exfalso;apply hl.1;rcases a with ⟨a1,a2,a3⟩;rcases hc with ⟨⟨rfl,rfl⟩,rfl⟩;exact hma
            . rfl
          rw[r,zero_add,iha hl.2 hma]
    exact (k p3AllMonoms o q).symm
private lemma p3Eval_eq_of_norm {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(b c d:F)(p q:P3)(f : ∀ t ∈ p,t.1 + t.2.1 + t.2.2.1 <= 4)(g : ∀ t ∈ q,t.1 + t.2.1 + t.2.2.1 <= 4)(e:p3Norm p = p3Norm q) : p3Eval η b c d p = p3Eval η b c d q:=by
  rw[p3Eval_eq_norm_sum η b c d p f,p3Eval_eq_norm_sum η b c d q g]
  have h1 : ∀ (l:List (ℕ × ℕ × ℕ)) (f1 f2:ℕ × ℕ × ℕ -> BF64),l.map f1 = l.map f2 ->
      (l.map fun m=>η (f1 m) * b ^ m.1 * c ^ m.2.1 * d ^ m.2.2).sum =
      (l.map fun m=>η (f2 m) * b ^ m.1 * c ^ m.2.1 * d ^ m.2.2).sum:=by
    intro l f1 f2 h
    induction l with
    | nil=>rfl
    | cons a as iha =>
      simp only[List.map_cons,List.cons.injEq] at h;simp only[List.map_cons,List.sum_cons,h.1,iha h.2]
  exact h1 p3AllMonoms _ _ e
private def z0BetaP:P3:=[(0,0,0,z0Dr),(1,0,0,z0Jr),(0,0,1,z0Ar)]
private def z0DP:P3:=[(0,0,0,z0Dr),(1,0,0,z0Jr),(0,1,0,1),(0,0,1,z0Ar)]
private def p3Pack (p:P3) : P3 :=
  (p3AllMonoms.map fun m=>(m.1,m.2.1,m.2.2,p3Coeff p m.1 m.2.1 m.2.2)).filter fun t=>t.2.2.2 != 0
private lemma p3Eval_filter_nz {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(a b c:F)(l:P3) :
    p3Eval η a b c (l.filter fun t=>t.2.2.2 != 0) = p3Eval η a b c l:=by
  induction l with
  | nil=>rfl
  | cons t ts ih =>
    rw[List.filter_cons]
    by_cases h0:t.2.2.2 = 0
    . simp only[h0,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,p3Eval,List.map_cons,List.sum_cons,map_zero,zero_mul,zero_add] at ih ⊢
      exact ih
    . have d : (t.2.2.2 != 0) = true:=bne_iff_ne.mpr h0
      simp only[d,↓reduceIte,p3Eval,List.map_cons,List.sum_cons] at ih ⊢;exact congrArg _ ih
private lemma p3Eval_pack {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(a b c:F)(p:P3)(d : ∀ t ∈ p,t.1 + t.2.1 + t.2.2.1 <= 4) :
    p3Eval η a b c (p3Pack p) = p3Eval η a b c p:=by
  rw[p3Pack,p3Eval_filter_nz,p3Eval_eq_norm_sum η a b c p d];simp only[p3Eval,List.map_map,Function.comp_def]
private def z0RP (k:ℕ) : P3 :=
  [(0,0,0,atIndex cou62 k + FastBF64.fastMul z0T6inv (atIndex coT62 k)),
   (1,0,0,atIndex coW62 k + FastBF64.fastMul coh62 (atIndex coV62 k) + (if k = 0 then atIndex cok62 0 else 0)),
   (0,1,0,atIndex coV62 k),
   (0,0,1,atIndex coc62 k)]
private def z0L0P:P3:=[(0,0,0,atIndex cou62 0),(1,0,0,atIndex cok62 0),(0,0,1,atIndex coc62 0)]
private def z0DP2:P3:=p3Pack (p3Mul z0DP z0DP)
private def z0BDP:P3:=p3Pack (p3Mul z0BetaP z0DP)
private def z0Eq0P:P3:=p3Pack (p3Mul z0BetaP (z0RP 0) ++ p3Mul z0L0P z0DP)
private def z0Eq6P:P3:=p3Pack (p3Mul [(1,0,0,1)] (p3Mul (z0RP 5) (z0RP 5)) ++ z0DP2)
private def z0EqKP (k:ℕ) : P3 :=
  p3Pack (p3Mul [(1,0,0,1)] (p3Mul (z0RP (k - 1)) (z0RP (k - 1))) ++
    p3Mul z0BDP (z0RP k) ++
    p3Mul z0DP2 [(0,0,0,atIndex cou62 k),(0,0,1,atIndex coc62 k)])
private def z0C1_1:BF64:=elt 0x39c79b59c81afd83
private def z0C1_2:BF64:=elt 0x69a9e9a45273bfba
private def z0C1_3:BF64:=elt 0xb1750832f7222001
private def z0C1_4:BF64:=elt 0x2ce72132362b31e0
private def z0Case1LHS:P3 :=
  p3Mul [(0,0,0,z0C1_1)] (z0RP 1) ++ p3Mul [(0,0,0,z0C1_2)] (z0RP 2) ++
  p3Mul [(0,0,0,z0C1_3)] (z0RP 3) ++ p3Mul [(0,0,0,z0C1_4)] (z0RP 4)
private lemma z0Case1_norm:p3Norm z0Case1LHS = p3Norm [(0,0,0,1)]:=by decide +kernel
private lemma z0Case1_deg : ∀ t ∈ z0Case1LHS,t.1 + t.2.1 + t.2.2.1 <= 4:=by decide +kernel
private def z0M0:P3:=[(0,0,0,elt 0x2430251a69c9329e),(0,0,1,elt 0xfd56166e969a780),(0,0,2,elt 0xd130625b0b98bb10),(0,1,0,elt 0x3244459192cc310b),(0,1,1,elt 0xd65b5995b07ad1d0),(0,2,0,elt 0x5751eb0bcddb36d0),(1,0,0,elt 0x5fcb5dc0d623461e),(1,0,1,elt 0x5110b0154dbfa078),(1,1,0,elt 0x5866ca8e153a4b9c),(2,0,0,elt 0xc34b9a601211d948)]
private def z0M1:P3:=[(0,0,0,elt 0xad1e9fa4d4d2a2d8),(0,0,1,elt 0x3c8550917d168275),(0,1,0,elt 0xa3d6c624409588e8),(1,0,0,elt 0xd1376f0b94a9fb86)]
private def z0M2:P3:=[(0,0,0,elt 0xdb0562345a76a7c2),(0,0,1,elt 0xfba93f700af13b25),(0,1,0,elt 0xafd7671e39376f67),(1,0,0,elt 0xf164f895258182f1)]
private def z0M3:P3:=[(0,0,0,elt 0x42d038cc79368598),(0,0,1,elt 0xc747df6505b623ce),(0,1,0,elt 0x60a1ba992f0d1c3f),(1,0,0,elt 0x7a132f677ad4cb22)]
private def z0M4:P3:=[(0,0,0,elt 0x9a4582c03a9e2524),(0,0,1,elt 0xa32ce6fc5687fe52),(0,1,0,elt 0x708a54f499e0105d),(1,0,0,elt 0xd0c680220351b54c)]
private def z0M6:P3:=[(0,0,0,elt 0xfcc094418123fcbd),(0,0,1,elt 0xf5d1535d26b6253f),(0,1,0,elt 0xb6d8bdbebc6dfa25),(1,0,0,elt 0x43a9ba205374f322)]
private def z0Case2LHS:P3 :=
  p3Mul z0M0 z0Eq0P ++ p3Mul z0M1 (z0EqKP 1) ++ p3Mul z0M2 (z0EqKP 2) ++
  p3Mul z0M3 (z0EqKP 3) ++ p3Mul z0M4 (z0EqKP 4) ++ p3Mul z0M6 z0Eq6P
private lemma z0Case2_norm:p3Norm z0Case2LHS = p3Norm z0DP2:=by decide +kernel
private lemma z0Case2_deg : ∀ t ∈ z0Case2LHS,t.1 + t.2.1 + t.2.2.1 <= 4:=by decide +kernel
private lemma z0Dsq_deg : ∀ t ∈ z0DP2,t.1 + t.2.1 + t.2.2.1 <= 4:=by decide +kernel
private lemma z0_no_WQ {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(A γ a_r g_r:F)(q:F[X])(dq:q.natDegree = 32)(aw:a_r ^ 256 = η cog62 + A + γ * η cob62)(ax:g_r ^ 256 = γ)(v : ∀ k,k <= 6 -> (q ^ 2 + C γ * q + linear η coW62 + C (γ + η coh62) * linear η coV62 + C A * linear η coT62).coeff (2 ^ k) = 0)(l : ∀ k,k <= 6 -> (C a_r * q ^ 2 + C (η z0Dr + g_r * η z0Ar + a_r * η z0Jr) * q +
      linear η cou62 + C g_r * linear η coc62 + C a_r * linear η cok62).coeff (2 ^ k) = 0) : False:=by
  let d:=η z0Dr + g_r * η z0Ar + a_r * η z0Jr
  let a:=a_r
  let c:=a_r * γ
  let b:=g_r
  let D:=c + d
  have j (xs:List BF64) (k:ℕ) : (linear η xs).coeff (2 ^ k) = η (atIndex xs k):=uek η xs k
  have s (k:ℕ) : (q ^ 2).coeff (2 ^ (k + 1)) = (q.coeff (2 ^ k)) ^ 2:=by
    rw[uAry,if_pos ⟨2 ^ k,by ring⟩,show 2 ^ (k + 1) / 2 = 2 ^ k by rw[pow_succ];omega]
  have ag : (q ^ 2).coeff (2 ^ 0) = 0:=by rw[uAry];simp
  have am:q.coeff (2 ^ 6) = 0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have ar : η z0T6inv * η (atIndex coT62 6) = 1:=by rw[<- map_mul,z0T6_mul,map_one]
  have m:=v 6 (by decide)
  have h:=l 6 (by decide)
  simp only[coeff_add,coeff_C_mul,j,s,am,mul_zero,add_zero] at m h
  have ak:atIndex coW62 6 = 0:=by decide +kernel
  have aj:atIndex coV62 6 = 0:=by decide +kernel
  have ai:atIndex cou62 6 = 1:=by decide +kernel
  have ab:atIndex coc62 6 = 0:=by decide +kernel
  have ae:atIndex cok62 6 = 0:=by decide +kernel
  simp only[ak,aj,map_zero,mul_zero,add_zero,zero_add] at m
  simp only[ai,ab,ae,map_one,map_zero,mul_zero,add_zero,zero_add] at h
  have al:a_r * A = η z0T6inv:=by
    have h1:a_r * (q.coeff (2 ^ 5)) ^ 2 = 1:=by
      have:=CharTwo.add_eq_zero.mp h;exact this
    have h2 : (q.coeff (2 ^ 5)) ^ 2 = A * η (atIndex coT62 6):=CharTwo.add_eq_zero.mp m
    rw[h2] at h1
    calc a_r * A = a_r * A * (η z0T6inv * η (atIndex coT62 6)):=by rw[ar,mul_one]
      _ = (a_r * (A * η (atIndex coT62 6))) * η z0T6inv:=by ring
      _ = 1 * η z0T6inv:=by rw[h1]
      _ = η z0T6inv:=one_mul _
  have e (k:ℕ) (hk:k <= 5) : D * q.coeff (2 ^ k) = p3Eval η a c b (z0RP k):=by
    have av:=v k (by omega)
    have au:=l k (by omega)
    have af : (if k = 0 then atIndex cok62 0 else 0) = atIndex cok62 k:=by
      interval_cases k <;> decide +kernel
    simp only[z0RP,p3Eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      FastBF64.fastMul_eq,pow_zero,pow_one,mul_one,add_zero,map_add,map_mul,af]
    change (a_r * γ + d) * q.coeff (2 ^ k) = _
    have p:a_r * (q ^ 2 + C γ * q + linear η coW62 + C (γ + η coh62) * linear η coV62 + C A * linear η coT62).coeff (2 ^ k) +
        (C a_r * q ^ 2 + C d * q + linear η cou62 + C g_r * linear η coc62 + C a_r * linear η cok62).coeff (2 ^ k) = 0:=by
      rw[av,au,mul_zero,add_zero]
    simp only[coeff_add,coeff_C_mul,j] at p
    have w : (a_r * γ + d) * q.coeff (2 ^ k) +
        ((η (atIndex cou62 k) + η z0T6inv * η (atIndex coT62 k)) +
         (η (atIndex coW62 k) + η coh62 * η (atIndex coV62 k) + η (atIndex cok62 k)) * a +
         η (atIndex coV62 k) * c + η (atIndex coc62 k) * b) = 0:=by
      dsimp only[a,c,b]
      have h2 : (2:F) = 0:=CharTwo.two_eq_zero
      linear_combination p - a_r * (q ^ 2).coeff (2 ^ k) * h2 - η (atIndex coT62 k) * al
    have x : (a_r * γ + d) * q.coeff (2 ^ k) =
        ((η (atIndex cou62 k) + η z0T6inv * η (atIndex coT62 k)) +
         (η (atIndex coW62 k) + η coh62 * η (atIndex coV62 k) + η (atIndex cok62 k)) * a +
         η (atIndex coV62 k) * c + η (atIndex coc62 k) * b):=CharTwo.add_eq_zero.mp w
    rw[x];ring
  by_cases g:D = 0
  . have an:p3Eval η a c b (z0RP 1) = 0:=by rw[<- e 1 (by decide),g,zero_mul]
    have ao:p3Eval η a c b (z0RP 2) = 0:=by rw[<- e 2 (by decide),g,zero_mul]
    have ap:p3Eval η a c b (z0RP 3) = 0:=by rw[<- e 3 (by decide),g,zero_mul]
    have aq:p3Eval η a c b (z0RP 4) = 0:=by rw[<- e 4 (by decide),g,zero_mul]
    have f:=p3Eval_eq_of_norm η a c b z0Case1LHS [(0,0,0,1)] z0Case1_deg (by decide) z0Case1_norm
    simp only[z0Case1LHS,p3Eval_append,p3Eval_mul,an,ao,ap,aq,mul_zero,add_zero] at f
    simp only[p3Eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      pow_zero,mul_one,add_zero,map_one] at f
    exact zero_ne_one f
  . have r:p3Eval η a c b z0BetaP = d:=by
      simp only[z0BetaP,p3Eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,d,a,b];ring
    have o:p3Eval η a c b z0DP = D:=by
      simp only[z0DP,p3Eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,map_one,D,d,a,c,b];ring
    have n:p3Eval η a c b z0DP2 = D * D:=by
      rw[z0DP2,p3Eval_pack _ _ _ _ _ (by decide +kernel),p3Eval_mul,o]
    have aa:p3Eval η a c b z0BDP = d * D:=by
      rw[z0BDP,p3Eval_pack _ _ _ _ _ (by decide +kernel),p3Eval_mul,r,o]
    have ac:p3Eval η a c b z0Eq0P = 0:=by
      rw[z0Eq0P,p3Eval_pack _ _ _ _ _ (by decide +kernel),p3Eval_append,p3Eval_mul,p3Eval_mul,r,o,<- e 0 (by decide)]
      have q0:=l 0 (by decide)
      simp only[coeff_add,coeff_C_mul,j,ag,mul_zero,zero_add] at q0
      simp only[z0L0P,p3Eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,a,b]
      linear_combination D * q0
    have ad:p3Eval η a c b z0Eq6P = 0:=by
      rw[z0Eq6P,p3Eval_pack _ _ _ _ _ (by decide +kernel),p3Eval_append,p3Eval_mul,p3Eval_mul,n,<- e 5 (by decide)]
      simp only[p3Eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,map_one,one_mul,a]
      linear_combination D ^ 2 * h
    have i (k:ℕ) (hk1 : 1 <= k) (hk4:k <= 4) : p3Eval η a c b (z0EqKP k) = 0:=by
      have z : ∀ t ∈ p3Mul [(1,0,0,1)] (p3Mul (z0RP (k - 1)) (z0RP (k - 1))) ++
          p3Mul z0BDP (z0RP k) ++
          p3Mul z0DP2 [(0,0,0,atIndex cou62 k),(0,0,1,atIndex coc62 k)],
          t.1 + t.2.1 + t.2.2.1 <= 4:=by interval_cases k <;> decide +kernel
      rw[z0EqKP,p3Eval_pack _ _ _ _ _ z,p3Eval_append,p3Eval_append,p3Eval_mul,p3Eval_mul,
        p3Eval_mul,p3Eval_mul,aa,n,<- e (k - 1) (by omega),<- e k (by omega)]
      have qk:=l k (by omega)
      have y:atIndex cok62 k = 0:=by interval_cases k <;> decide +kernel
      have ah : (q ^ 2).coeff (2 ^ k) = (q.coeff (2 ^ (k - 1))) ^ 2:=by
        have:k = (k - 1) + 1:=by omega
        conv_lhs=>rw[this]
        exact s (k - 1)
      simp only[coeff_add,coeff_C_mul,j,ah,y,map_zero,mul_zero,add_zero] at qk
      simp only[p3Eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,map_one,one_mul,a,b]
      linear_combination D ^ 2 * qk
    have f:=p3Eval_eq_of_norm η a c b z0Case2LHS z0DP2 z0Case2_deg z0Dsq_deg z0Case2_norm
    simp only[z0Case2LHS,p3Eval_append,p3Eval_mul,ac,ad,
      i 1 (by decide) (by decide),i 2 (by decide) (by decide),
      i 3 (by decide) (by decide),i 4 (by decide) (by decide),
      mul_zero,add_zero,n] at f
    exact g (mul_self_eq_zero.mp f.symm)
lemma uDPm76_34_z0 {F:Type} [Field F] [CharP F 2] [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(o:e ≠ 0)(de:e.natDegree = 0)(al:p.natDegree = 16) :
    uvA.Independent34 e (e * linear η high6 + p) (linear η low6) \/
      ∃ Q:F[X],Q ≠ 0 /\ Q.natDegree <= 64 /\
        ∀ x:F,(e * linear η high6 + p).eval x = 0 -> (e ^ 256 * linear η low6 + p ^ 256).eval x = 0 -> Q.eval x = 0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq;let L:=linear η low6;let R:=e * linear η high6 + p
  have dl:L.natDegree = 128:=udv η low6 7 ujt.1 ujt.2;have wt:=pow_ne_zero 2 o;have e2:=natDegree_pow e 2
  set c0:F:=e.coeff 0
  have s:e = C c0:=eq_C_of_natDegree_eq_zero de;have r:c0 ≠ 0:=by intro z;apply o;rw[s,z,map_zero]
  let V:=e * V₀ + p;have nz:V₀ ≠ 0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have dv:V.natDegree = 32:=by
    have kv:=natDegree_mul o nz;unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have vn:V ≠ 0:=by intro z;rw[z,natDegree_zero] at dv;omega
  let i:=e ^ 2 * W₀ + p ^ 2 - h * p * e
  have ds:i.natDegree <= 32:=by
    unfold i;have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have aD:=natDegree_mul vn o;obtain ⟨B,dB,lw1,ne1,_⟩:=drop62 i (V * e) (by omega)
  let f:=i - B * (V * e);let J:F[X]:=C (f.coeff 0 * (c0 ^ 2)⁻¹);have dJ:J.natDegree = 0:=natDegree_C _;let W:=f - J * e ^ 2
  have aA : (J * e ^ 2).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
  have lw:W.natDegree <= i.natDegree:=(natDegree_sub_le _ _).trans (max_le lw1 (by omega))
  have nw:W.natDegree <= 32:=lw.trans ds
  have ap:W.coeff 0 = 0:=by
    unfold W J;rw[coeff_sub,s,<- C_pow,coeff_C_mul,coeff_C_zero,
      mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 r),mul_one,sub_self]
  have ne:W.natDegree ≠ (V * e).natDegree:=by
    change f.natDegree ≠ (V * e).natDegree at ne1
    by_cases h20:f.natDegree = 0
    . have:W.natDegree <= 0:=(natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
      omega
    . have au : (J * e ^ 2).natDegree < f.natDegree:=by omega
      have aB:W.natDegree = f.natDegree:=by
        unfold W;rw[sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_neg];exact au)]
      omega
  have rv:R = V + (a * L + b * T + c) * e:=by unfold V L R;rw[rr];ring
  have ac:R ^ 2 = W + (h + B) * (V * e) + (d * L + g * T + (u + J)) * e ^ 2:=by
    unfold W f i V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  by_cases v:W ≠ 0
  . left
    have ax:udn (h + B):=u2Q ph (u6g dB);have ay:udn (u + J):=u2Q pu (u6g dJ);have ai : (h + B).natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
    have aE : 0 < W.natDegree:=by
      by_contra h0;apply v;have aw:W.natDegree = 0:=by omega
      rw[eq_C_of_natDegree_eq_zero aw,ap,map_zero]
    exact uBAw34 o dl dt (V:=V) (W:=W) rfl rfl dn vn v (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      da db dd dg ai pa pb pj pk pm pn pc pd pg ax ay pt ll tt rv ac
  . push Not at v
    right
    let q:=C c0⁻¹ * p
    have dq:q.natDegree = 16:=by
      unfold q;rw[natDegree_C_mul (inv_ne_zero r),al]
    have av:p = C c0 * q:=by
      unfold q;rw[<- mul_assoc,<- map_mul,mul_inv_cancel₀ r,map_one,one_mul]
    let α:=g + (h + B) * b;let β:=d + (h + B) * a + α * j;let l:=α * q ^ 512 + β * q ^ 256 + (u + J + (h + B) * c + α * k);have w:udn α:=u2Q pg (uAiU (u2Q ph (u6g dB)) pb);have az:udn β:=u2Q (u2Q pd (uAiU (u2Q ph (u6g dB)) pa)) (uAiU w pj)
    have pP:udn l:=u2Q (u2Q (uAiU w ⟨q ^ 2,by ring⟩) (uAiU az ⟨q,rfl⟩))
      (u2Q (u2Q (u2Q pu (u6g dJ)) (uAiU (u2Q ph (u6g dB)) pc)) (uAiU w pk))
    obtain ⟨Q,hQ⟩:=pP
    have y:u.natDegree = 16384:=by
      rw[eu,natDegree_pow,udv η cou62 6 (by decide) (by decide +kernel)];norm_num
    have aj : (h + B).natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le));have aa : α.natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
    have ak : β.natDegree = 0:=by
      have aC:j.natDegree = 0:=by rw[ej,natDegree_C]
      exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
        (natDegree_mul_le.trans (by omega))))
    have ad:c.natDegree = 8192:=by
      rw[ec,natDegree_pow,udv η coc62 5 (by decide) (by decide +kernel)];norm_num
    have ae:k.natDegree = 256:=by
      rw[ek,natDegree_pow,udv η cok62 0 (by decide) (by decide +kernel)];norm_num
    have af : (α * q ^ 512 + β * q ^ 256 + (J + (h + B) * c + α * k)).natDegree < 16384:=by
      refine (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_))
        ((natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt (by omega) ?_)) ?_)))
      . have h:=natDegree_mul_le (p:=α) (q:=q ^ 512);rw[aa,natDegree_pow,dq] at h;omega
      . have h:=natDegree_mul_le (p:=β) (q:=q ^ 256);rw[ak,natDegree_pow,dq] at h;omega
      . have h:=natDegree_mul_le (p:=h + B) (q:=c);rw[aj,ad] at h;omega
      . have h:=natDegree_mul_le (p:=α) (q:=k);rw[aa,ae] at h;omega
    have dP:l.natDegree = 16384:=by
      have aq:l = u + (α * q ^ 512 + β * q ^ 256 + (J + (h + B) * c + α * k)):=by
        unfold l;ring
      rw[aq,natDegree_add_eq_left_of_natDegree_lt (by rw[y];exact af),y]
    have qn:Q ≠ 0:=by intro z;rw[z,zero_pow (by decide)] at hQ;rw[hQ,natDegree_zero] at dP;omega
    have qd:Q.natDegree <= 64:=by rw[hQ,natDegree_pow] at dP;omega
    refine ⟨Q,qn,qd,fun x hRx hUx=>?_⟩
    have am:L.eval x = (q.eval x) ^ 256:=by
      have h1 : (e.eval x) ^ 256 * L.eval x + (p.eval x) ^ 256 = 0:=by
        simpa [L,eval_add,eval_mul,eval_pow] using hUx
      rw[s,eval_C,av,eval_mul,eval_C,mul_pow] at h1;exact mul_left_cancel₀ (pow_ne_zero 256 r) (CharTwo.add_eq_zero.mp h1)
    have ah:R ^ 2 + (h + B) * (R * e) = (α * L ^ 2 + β * L + (u + J + (h + B) * c + α * k)) * e ^ 2:=by
      have hV:V = R + (a * L + b * T + c) * e:=by
        rw[rv,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      have hT:T = L ^ 2 + j * L + k:=by
        change L ^ 2 = T + j * L + k at ll;have h2 : (2:F[X]) = 0:=CharTwo.two_eq_zero;linear_combination -ll - (j * L + k) * h2
      have h2 : (2:F[X]) = 0:=CharTwo.two_eq_zero;dsimp only[α,β]
      linear_combination ac + v + (h + B) * e * hV + (g + (h + B) * b) * e ^ 2 * hT +
        (h + B) * (R * e) * h2
    have ab:=congrArg (eval x) ah;have ag:R.eval x = 0:=hRx;simp only[eval_add,eval_mul,eval_pow,ag,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero] at ab
    have ar:e.eval x ≠ 0:=by rw[s,eval_C];exact r
    have h0:=(mul_eq_zero.mp ab.symm).resolve_right (pow_ne_zero 2 ar)
    have ao : (Q.eval x) ^ 256 = 0:=by
      rw[<- eval_pow,<- hQ];simp only[l,eval_add,eval_mul,eval_pow];rw[show (q.eval x) ^ 512 = ((q.eval x) ^ 256) ^ 2 by ring,<- am]
      exact h0
    exact eq_zero_of_pow_eq_zero ao
lemma uDih76_34_z0 {F:Type} [Field F] [CharP F 2] [IsAlgClosed F](η:BF64 →+* F) {e p:F[X]}(en:e ≠ 0)(de:e.natDegree = 0)(aq:p.natDegree = 32) :
    uvA.Independent34 e (e * linear η high6 + p) (linear η low6) \/
      ∃ Q:F[X],Q ≠ 0 /\ Q.natDegree <= 64 /\
        ∀ x:F,(e * linear η high6 + p).eval x = 0 -> (e ^ 256 * linear η low6 + p ^ 256).eval x = 0 -> Q.eval x = 0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=uASq η;obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq;obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq;let L:=linear η low6;let R:=e * linear η high6 + p
  have dl:L.natDegree = 128:=udv η low6 7 ujt.1 ujt.2
  set c0:F:=e.coeff 0
  have o:e = C c0:=eq_C_of_natDegree_eq_zero de;have s:c0 ≠ 0:=by intro z;apply en;rw[o,z,map_zero]
  let q:=C c0⁻¹ * p;have w:q.natDegree = 32:=by unfold q;rw[natDegree_C_mul (inv_ne_zero s),aq]
  have ag:p = C c0 * q:=by
    unfold q;rw[<- mul_assoc,<- map_mul,mul_inv_cancel₀ s,map_one,one_mul]
  let K:=C ((e * V₀ + p).coeff 0 * c0⁻¹);have dK:K.natDegree = 0:=natDegree_C _;let V:=e * V₀ + p - K * e
  have aJ:V.coeff 0 = 0:=by
    unfold V K;rw[coeff_sub,o,coeff_C_mul,coeff_C_zero,
      mul_assoc,inv_mul_cancel₀ s,mul_one,sub_self]
  have aY:V.natDegree <= 32 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le.trans (by omega)) aq.le)) (natDegree_mul_le.trans (by omega)))
  have rv:R = V + (a * L + b * T + (c + K)) * e:=by unfold V L R;rw[rr];ring
  by_cases vn:V = 0
  . right
    let i:=b * q ^ 512 + (a + b * j) * q ^ 256 + (c + K + b * k)
    have pP:udn i:=u2Q (u2Q (uAiU pb ⟨q ^ 2,by ring⟩) (uAiU (u2Q pa (uAiU pb pj)) ⟨q,rfl⟩))
      (u2Q (u2Q pc (u6g dK)) (uAiU pb pk))
    obtain ⟨Q,hQ⟩:=pP
    have ao : (b * q ^ 512).natDegree = 16384:=by
      have aS:q ≠ 0:=by intro z;rw[z,natDegree_zero] at w;omega
      rw[natDegree_mul bn (pow_ne_zero 512 aS),db,natDegree_pow,w]
    have ay : ((a + b * j) * q ^ 256 + (c + K + b * k)).natDegree < 16384:=by
      have aG:j.natDegree = 0:=by rw[ej,natDegree_C]
      have aw:c.natDegree = 8192:=by rw[ec,natDegree_pow,udv η coc62 5 (by decide) (by decide +kernel)];norm_num
      have aa:k.natDegree = 256:=by rw[ek,natDegree_pow,udv η cok62 0 (by decide) (by decide +kernel)];norm_num
      have aB : (a + b * j).natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le da.le (natDegree_mul_le.trans (by omega))))
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ((natDegree_add_le _ _).trans_lt (max_lt
        ((natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))) ?_)))
      . have h:=natDegree_mul_le (p:=a + b * j) (q:=q ^ 256);rw[aB,natDegree_pow,w] at h;omega
      . have h:=natDegree_mul_le (p:=b) (q:=k);rw[db,aa] at h;omega
    have dP:i.natDegree = 16384:=by
      unfold i;rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt (by rw[ao];exact ay),ao]
    have qn:Q ≠ 0:=by intro z;rw[z,zero_pow (by decide)] at hQ;rw[hQ,natDegree_zero] at dP;omega
    have qd:Q.natDegree <= 64:=by rw[hQ,natDegree_pow] at dP;omega
    refine ⟨Q,qn,qd,fun x hRx hUx=>?_⟩
    have ad:L.eval x = (q.eval x) ^ 256:=by
      have h1 : (e.eval x) ^ 256 * L.eval x + (p.eval x) ^ 256 = 0:=by
        simpa [L,eval_add,eval_mul,eval_pow] using hUx
      rw[o,eval_C,ag,eval_mul,eval_C,mul_pow] at h1;exact mul_left_cancel₀ (pow_ne_zero 256 s) (CharTwo.add_eq_zero.mp h1)
    have ac:R = (b * L ^ 2 + (a + b * j) * L + (c + K + b * k)) * e:=by
      have hT:T = L ^ 2 + j * L + k:=by
        change L ^ 2 = T + j * L + k at ll;have h2 : (2:F[X]) = 0:=CharTwo.two_eq_zero;linear_combination -ll - (j * L + k) * h2
      rw[rv,vn,zero_add,hT];ring
    have y:=congrArg (eval x) ac;have ab:R.eval x = 0:=hRx;simp only[eval_add,eval_mul,eval_pow,ab] at y;have af:e.eval x ≠ 0:=by rw[o,eval_C];exact s
    have h0:=(mul_eq_zero.mp y.symm).resolve_right af
    have ae : (Q.eval x) ^ 256 = 0:=by
      rw[<- eval_pow,<- hQ];simp only[i,eval_add,eval_mul,eval_pow];rw[show (q.eval x) ^ 512 = ((q.eval x) ^ 256) ^ 2 by ring,<- ad]
      exact h0
    exact eq_zero_of_pow_eq_zero ae
  . have a0 : 0 < V.natDegree:=by
      by_contra h0;apply vn
      have ah:V.natDegree = 0:=by omega
      rw[eq_C_of_natDegree_eq_zero ah,aJ,map_zero]
    have wt:=pow_ne_zero 2 en;have e2:=natDegree_pow e 2;have t0:T ≠ 0:=by intro z;rw[z,natDegree_zero] at dt;omega
    have td:=natDegree_mul t0 wt;let l:=e ^ 2 * W₀ + p ^ 2 - h * p * e + h * K * e ^ 2
    have ds:l.natDegree <= 64:=by
      unfold l;have:=natDegree_pow p 2
      apply (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))))
      apply (natDegree_sub_le _ _).trans
      exact max_le ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (by omega)) (by omega)))
        (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
    obtain ⟨A,dA,la,na,_⟩:=drop62 l (T * e ^ 2) (by omega)
    have aH : (l - A * (T * e ^ 2)).natDegree < 64:=by omega
    have aZ:=natDegree_mul vn en;obtain ⟨B,dB,lw1,ne1,_⟩:=drop62 (l - A * (T * e ^ 2)) (V * e) (by omega)
    let r:=l - A * (T * e ^ 2) - B * (V * e);let J:F[X]:=C (r.coeff 0 * (c0 ^ 2)⁻¹);have dJ:J.natDegree = 0:=natDegree_C _;let W:=r - J * e ^ 2
    have aU : (J * e ^ 2).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
    have lw:W.natDegree <= (l - A * (T * e ^ 2)).natDegree :=
      (natDegree_sub_le _ _).trans (max_le lw1 (by omega))
    have nw:W.natDegree < 64:=lw.trans_lt aH
    have aK:W.coeff 0 = 0:=by
      unfold W J;rw[coeff_sub,o,<- C_pow,coeff_C_mul,coeff_C_zero,
        mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 s),mul_one,sub_self]
    have ne:W.natDegree ≠ (V * e).natDegree:=by
      change r.natDegree ≠ (V * e).natDegree at ne1
      by_cases h20:r.natDegree = 0
      . have:W.natDegree <= 0:=(natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
        omega
      . have aM : (J * e ^ 2).natDegree < r.natDegree:=by omega
        have aV:W.natDegree = r.natDegree:=by
          unfold W;rw[sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_neg];exact aM)]
        omega
    have au:R ^ 2 = W + (h + B) * (V * e) + (d * L + (g + A) * T + (u + J)) * e ^ 2:=by
      unfold W r l V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
    by_cases wn:W ≠ 0
    . left
      have aP:udn (h + B):=u2Q ph (u6g dB);have aO:udn (g + A):=u2Q pg (u6g dA);have aN:udn (c + K):=u2Q pc (u6g dK);have aQ:udn (u + J):=u2Q pu (u6g dJ);have aE : (h + B).natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le));have aC : (g + A).natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
      have a1 : 0 < W.natDegree:=by
        by_contra h0;apply wn;have ah:W.natDegree = 0:=by omega
        rw[eq_C_of_natDegree_eq_zero ah,aK,map_zero]
      exact uBAw34 en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        da db dd aC aE pa pb pj pk pm pn aN pd aO aP aQ pt ll tt rv au
    . push Not at wn
      right
      let α:=(g + A) + (h + B) * b;let β:=d + (h + B) * a + α * j;let i:=α * q ^ 512 + β * q ^ 256 + (u + J + (h + B) * (c + K) + α * k);have ai:udn α:=u2Q (u2Q pg (u6g dA)) (uAiU (u2Q ph (u6g dB)) pb);have aR:udn β:=u2Q (u2Q pd (uAiU (u2Q ph (u6g dB)) pa)) (uAiU ai pj)
      have pP:udn i:=u2Q (u2Q (uAiU ai ⟨q ^ 2,by ring⟩) (uAiU aR ⟨q,rfl⟩))
        (u2Q (u2Q (u2Q pu (u6g dJ)) (uAiU (u2Q ph (u6g dB)) (u2Q pc (u6g dK)))) (uAiU ai pk))
      obtain ⟨Q,hQ⟩:=pP
      by_cases ar:i = 0
      . exfalso
        have aj:A = C (A.coeff 0):=eq_C_of_natDegree_eq_zero dA;have ak:B = C (B.coeff 0):=eq_C_of_natDegree_eq_zero dB;have al:J = C (J.coeff 0):=eq_C_of_natDegree_eq_zero dJ;have am:K = C (K.coeff 0):=eq_C_of_natDegree_eq_zero dK;let v:=A.coeff 0;let γ:=η coh62 + B.coeff 0;let αs:=η cog62 + v + γ * η cob62;let βs:=η cod62 + γ * η coa62 + αs * η coj62;obtain ⟨a_r,ha_r⟩:=IsAlgClosed.exists_pow_nat_eq αs (n:=256) (by decide)
        obtain ⟨g_r,hg_r⟩:=IsAlgClosed.exists_pow_nat_eq γ (n:=256) (by decide)
        obtain ⟨j_r,hj_r⟩:=IsAlgClosed.exists_pow_nat_eq (J.coeff 0 + γ * K.coeff 0) (n:=256) (by decide)
        have ax : (C a_r * q ^ 2 + C (η z0Dr + g_r * η z0Ar + a_r * η z0Jr) * q +
            linear η cou62 + C g_r * linear η coc62 + C a_r * linear η cok62 + C j_r) ^ 256 = i:=by
          rw[show (256:ℕ) = 2 ^ 8 by decide]
          simp only[add_pow_char_pow _ _ 2,mul_pow,<- C_pow]
          rw[show (2 ^ 8:ℕ) = 256 by decide,<- map_pow,<- map_pow,<- map_pow,
            z0Dr_pow,z0Ar_pow,z0Jr_pow,ha_r,hg_r,hj_r,show (q ^ 2) ^ 256 = q ^ 512 by ring]
          dsimp only[i,β,α];rw[ea,eb,ej,ek,ec,ed,eg,eh,eu,aj,ak,al,am];simp only[αs,γ,v,map_add,map_mul,coeff_C_zero];ring
        have az:C a_r * q ^ 2 + C (η z0Dr + g_r * η z0Ar + a_r * η z0Jr) * q +
            linear η cou62 + C g_r * linear η coc62 + C a_r * linear η cok62 + C j_r = 0 :=
          eq_zero_of_pow_eq_zero (ax.trans ar)
        have aA:e ^ 2 * (q ^ 2 + C γ * q + linear η coW62 + C (γ + η coh62) * linear η coV62 +
            C v * linear η coT62 + C (γ * K.coeff 0 + J.coeff 0)) = 0:=by
          have aL:W = e ^ 2 * (q ^ 2 + C γ * q + linear η coW62 + C (γ + η coh62) * linear η coV62 +
              C v * linear η coT62 + C (γ * K.coeff 0 + J.coeff 0)):=by
            have h2 : (2:F[X]) = 0:=CharTwo.two_eq_zero;unfold W r l V;rw[eW,eV,eT,eh,aj,ak,al,am,ag,o];simp only[γ,v,map_add,map_mul,CharTwo.sub_eq_add,coeff_C_zero];linear_combination -(C c0 ^ 2 * C (η coh62) * linear η coV62) * h2
          rw[<- aL,wn]
        have av:=(mul_eq_zero.mp aA).resolve_left (pow_ne_zero 2 en);refine z0_no_WQ η v γ a_r g_r q w ha_r hg_r ?_ ?_
        . intro k hk
          have h1:=congrArg (fun f:F[X]=>f.coeff (2 ^ k)) av
          rw[coeff_add,coeff_C,if_neg (by positivity),add_zero,coeff_zero] at h1
          exact h1
        . intro k hk
          have h1:=congrArg (fun f:F[X]=>f.coeff (2 ^ k)) az
          rw[coeff_add,coeff_C,if_neg (by positivity),add_zero,coeff_zero] at h1
          exact h1
      . have aF : (h + B).natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
        have aD : (g + A).natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le));have ap : α.natDegree = 0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le aD.le (natDegree_mul_le.trans (by omega))))
        have aI : β.natDegree = 0:=by
          have aG:j.natDegree = 0:=by rw[ej,natDegree_C]
          exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le
            ((natDegree_add_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
            (natDegree_mul_le.trans (by omega))))
        have aT:u.natDegree = 16384:=by rw[eu,natDegree_pow,udv η cou62 6 (by decide) (by decide +kernel)];norm_num
        have aw:c.natDegree = 8192:=by rw[ec,natDegree_pow,udv η coc62 5 (by decide) (by decide +kernel)];norm_num
        have aa:k.natDegree = 256:=by rw[ek,natDegree_pow,udv η cok62 0 (by decide) (by decide +kernel)];norm_num
        have aW : (c + K).natDegree <= 8192:=(natDegree_add_le _ _).trans (max_le (by omega) (by omega))
        have aX : (h * K).natDegree = 0:=Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
        have dP:i.natDegree <= 16384:=by
          unfold i
          refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
            (by have h:=natDegree_mul_le (p:=α) (q:=q ^ 512);rw[ap,natDegree_pow,w] at h;omega)
            (by have h:=natDegree_mul_le (p:=β) (q:=q ^ 256);rw[aI,natDegree_pow,w] at h;omega)))
            ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
              ((natDegree_add_le _ _).trans (max_le (by omega) (by omega)))
              (natDegree_mul_le.trans (by rw[aF];omega))))
              (by have h:=natDegree_mul_le (p:=α) (q:=k);rw[ap,aa] at h;omega))))
        have qn:Q ≠ 0:=by intro z;apply ar;rw[hQ,z,zero_pow (by decide)]
        have qd:Q.natDegree <= 64:=by rw[hQ,natDegree_pow] at dP;omega
        refine ⟨Q,qn,qd,fun x hRx hUx=>?_⟩
        have ad:L.eval x = (q.eval x) ^ 256:=by
          have h1 : (e.eval x) ^ 256 * L.eval x + (p.eval x) ^ 256 = 0:=by
            simpa [L,eval_add,eval_mul,eval_pow] using hUx
          rw[o,eval_C,ag,eval_mul,eval_C,mul_pow] at h1;exact mul_left_cancel₀ (pow_ne_zero 256 s) (CharTwo.add_eq_zero.mp h1)
        have ac:R ^ 2 + (h + B) * (R * e) =
            (α * L ^ 2 + β * L + (u + J + (h + B) * (c + K) + α * k)) * e ^ 2:=by
          have hV:V = R + (a * L + b * T + (c + K)) * e:=by
            rw[rv,add_assoc,CharTwo.add_self_eq_zero,add_zero]
          have hT:T = L ^ 2 + j * L + k:=by
            change L ^ 2 = T + j * L + k at ll;have h2 : (2:F[X]) = 0:=CharTwo.two_eq_zero;linear_combination -ll - (j * L + k) * h2
          have h2 : (2:F[X]) = 0:=CharTwo.two_eq_zero;dsimp only[α,β]
          linear_combination au + wn + (h + B) * e * hV + ((g + A) + (h + B) * b) * e ^ 2 * hT +
            (h + B) * (R * e) * h2
        have y:=congrArg (eval x) ac;have ab:R.eval x = 0:=hRx;simp only[eval_add,eval_mul,eval_pow,ab,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero] at y
        have af:e.eval x ≠ 0:=by rw[o,eval_C];exact s
        have h0:=(mul_eq_zero.mp y.symm).resolve_right (pow_ne_zero 2 af)
        have ae : (Q.eval x) ^ 256 = 0:=by
          rw[<- eval_pow,<- hQ];simp only[i,eval_add,eval_mul,eval_pow];rw[show (q.eval x) ^ 512 = ((q.eval x) ^ 256) ^ 2 by ring,<- ad]
          exact h0
        exact eq_zero_of_pow_eq_zero ae
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Zero
section UnitNarrow62
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw uoI
open scoped BigOperators Classical
noncomputable section
namespace umz
variable {F:Type} [Field F]
section StratumAndPrice62
variable [CharP F 2]
variable {S:Source F} {p:F[X]}(η:BF64 →+* F)
local notation "Hi" => linear η high6
local notation "Lo" => linear η low6
attribute [local irreducible] linear
lemma uAds (f:Frame S 256 8192 Hi Lo p)(k c n r M:ℕ)(cc:max S.e.natDegree p.natDegree <= c)(y : 0 < r)(x:r <= 256)(m:k + 8192 + n * S.U.natDegree < (M + 1) * r)(i : (c + k + 1) * r < (n + 1) * (2 * (k + 1)))(s : ∀ A1 A0:F[X],A1.natDegree <= k -> A0.natDegree <= k ->
      S.U ∣ A1 * Hi + A0 -> A1 = 0 /\ A0 = 0) : Cut S M:=by
  have a : (Hi).natDegree = 8192:=udv η high6 13 unA.1 unA.2;obtain ⟨e0,e1⟩:=f.u4e a (by decide) c cc
  obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _);have dv : (S.e ^ S.ℓ).natDegree <= S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
  let u:=S.e ^ S.ℓ
  let B (z:Fin (n + 1) × Fin 2 × Fin (k + 1)) : F[X] :=
    Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val * u ^ z.1.val * S.U ^ (n - z.1.val)
  have pk (z:Fin (n + 1) × Fin 2 × Fin (k + 1)) : Packed S 1 (n * S.ℓ) (c + k) (B z):=by
    have p1:Packed S 1 0 c (Hi ^ z.2.1.val):=by
      have hz:z.2.1.val = 0 \/ z.2.1.val = 1:=by omega
      rcases hz with h0 | h1
      . rw[h0,pow_zero];exact e0
      . rw[h1,pow_one];exact e1
    have p2:Packed S 1 0 (c + k) (Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val) :=
      (p1.shift z.2.2.val).raise (by have:=z.2.2.isLt;omega)
    have q:=(p2.mul (pv.pow z.1.val)).mul (pu.pow (n - z.1.val));simp only[mul_zero,add_zero,zero_add] at q;rw[<- add_mul,Nat.add_sub_of_le (show z.1.val <= n by omega)] at q
    exact q
  have top (z:Fin (n + 1) × Fin 2 × Fin (k + 1)) : (B z).natDegree <= k + 8192 + n * S.U.natDegree:=by
    have d1:z.2.1.val <= 1:=by omega
    have d2:z.2.2.val <= k:=by have:=z.2.2.isLt;omega
    apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;rw[add_assoc];refine Nat.add_le_add ?_ ?_
    . apply natDegree_mul_le.trans
      rw[natDegree_pow,a,natDegree_X_pow];omega
    . have h1 : (u ^ z.1.val).natDegree <= z.1.val * S.U.natDegree:=by
        rw[natDegree_pow];exact Nat.mul_le_mul_left _ dv
      have h2 : (S.U ^ (n - z.1.val)).natDegree <= (n - z.1.val) * S.U.natDegree:=by
        rw[natDegree_pow]
      apply le_trans (Nat.add_le_add h1 h2);rw[<- add_mul,Nat.add_sub_of_le (show z.1.val <= n by omega)]
  have v (w:Fin (n + 1) × Fin 2 × Fin (k + 1) -> F) (ne:w ≠ 0) : (∑ z,C (w z) * B z) ≠ 0:=by
    let rA (j:Fin (n + 1)) (b:Fin 2) : F[X]:=row (fun t=>w (j,b,t))
    let W (j:Fin (n + 1)) : F[X]:=rA j 1 * Hi + rA j 0
    have d (j:Fin (n + 1)) (hd:S.U ∣ W j) : rA j 1 = 0 /\ rA j 0 = 0 :=
      s (rA j 1) (rA j 0) (row_deg _) (row_deg _) hd
    have l (j:Fin (n + 1)) (hd:S.U ∣ W j) : W j = 0:=by
      obtain ⟨h1,h0⟩:=d j hd;simp[W,h1,h0]
    intro zero
    have o : (∑ j:Fin (n + 1),W j * u ^ j.val * S.U ^ (n - j.val)) = 0:=by
      rw[<- zero,Fintype.sum_prod_type];apply Finset.sum_congr rfl;intro j _;rw[Fintype.sum_prod_type,Fin.sum_univ_two]
      have h (b:Fin 2) :
          (∑ t:Fin (k + 1),C (w (j,b,t)) * B (j,b,t)) =
            rA j b * Hi ^ b.val * u ^ j.val * S.U ^ (n - j.val):=by
        unfold rA row;rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl;intro t _;unfold B;ring
      rw[h 0,h 1];unfold W;simp only[Fin.val_zero,pow_zero,mul_one,Fin.val_one,pow_one];ring
    have z:=uk4.layers f.un f.redU n W l o;apply ne;funext ⟨j,b,t⟩;obtain ⟨h1,h0⟩:=d j (by rw[z j];exact dvd_zero _)
    fin_cases b
    . exact row_zero _ h0 t
    . exact row_zero _ h1 t
  have nc : (c + k + 1) * r < Fintype.card (Fin (n + 1) × Fin 2 × Fin (k + 1)):=by
    simpa only[Fintype.card_prod,Fintype.card_fin] using i
  obtain ⟨g,gn,dg,w⟩:=interpolateWith S B 1 (n * S.ℓ) (c + k) r _ pk top v (by rw[f.len];exact x) nc
  exact ⟨r,y,g,gn,dg.trans_lt m,w⟩
private lemma uDKt (y:ℕ)(f : 2151 <= y)(dy : 256 ∣ y)(a:y ≠ 4096)(b:y ≠ 8192) :
    Function.Injective (fun z:Fin (1 + 1) × Fin (16 + 1) × Fin (0 + 1) × Fin (255 + 1) =>
      z.1.val * 8192 + z.2.1.val * y + z.2.2.1.val * 0 + z.2.2.2.val):=by
  have c (i j i' j' x x' : ℕ) (li:i <= 1) (lxx:x <= 255) (lx:x' <= 255)
      (h:i * 8192 + j * y + x = i' * 8192 + j' * y + x') (li' : i' <= 1) : j <= j':=by
    by_contra! ne
    obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le ne.le;rw[hv,add_mul] at h
    have g:v <= 3:=by
      by_contra! bad
      have bound : 4 * 2151 <= v * y:=Nat.mul_le_mul bad f;omega
    have big : 1 <= v:=by omega
    interval_cases v <;> omega
  rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq;simp only[Nat.mul_zero,add_zero] at eq;have e:=c _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
  have d:=c _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
  rw[le_antisymm e d] at eq;ext <;> dsimp only <;> omega
lemma sep62 (f:Frame S 256 8192 Hi Lo p) : S.U.Separable:=by
  have d (q:F[X]) : (q^2).derivative=0:=by
    rw[pow_two,derivative_mul,mul_comm q,CharTwo.add_self_eq_zero]
  have c (q:F[X]) : (q^256).derivative=0:=by
    rw[show (256:ℕ)=128*2 by decide,pow_mul,d]
  have g : (Lo).derivative=C (η (elt 0xd1a5130963a5418d)):=by
    simp only[linear,low6,ucw.leval,RingHom.comp_apply,derivative_add,derivative_mul,
      derivative_C,derivative_X,d,mul_zero,mul_one,zero_mul,zero_add,add_zero,map_zero]
  have i:S.U.derivative=C (η (elt 0xd1a5130963a5418d))*S.e^S.ℓ:=by
    rw[f.eu,f.len,derivative_add,derivative_mul,c,c,g,mul_zero,add_zero,add_zero]
  have k : (elt 0xd1a5130963a5418d) ≠ 0:=by decide +kernel
  have j : η (elt 0xd1a5130963a5418d) ≠ 0:=fun h=>k (η.injective (h.trans (map_zero η).symm))
  change IsCoprime S.U S.U.derivative;rw[i];have u:IsUnit (C (η (elt 0xd1a5130963a5418d)) : F[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr j);obtain ⟨Q,hQ⟩:=(u.dvd : (C (η (elt 0xd1a5130963a5418d)) : F[X]) ∣ 1);obtain ⟨a,b,e⟩:=f.redU;refine ⟨a,b*Q,?_⟩;linear_combination e-(b*S.e^S.ℓ)*hQ
lemma pass62 [IsAlgClosed F](f:Frame S 256 8192 Hi Lo p)
    {R:Finset F}(l:ujy.Joint S R)(s : 3200 <= S.U.natDegree)(q:S.U.natDegree <= 9344)(k:ℕ)(r:k + max S.e.natDegree p.natDegree < R.card)(t:k + (8319 + 164*S.U.natDegree)/256 < S.U.natDegree)(A B:F[X])(o:A.natDegree <= k)(db:B.natDegree <= k)(n:S.U ∣ A * Hi + B) : A = 0 /\ B = 0:=by
  have u : ∀ x:F,S.U.eval x = 0 -> (A * Hi + B).eval x = 0:=by
    obtain ⟨Q,eq⟩:=n;intro x hx;rw[eq,eval_mul,hx,zero_mul]
  have z:A * p + B * S.e = 0:=by
    apply ujy.vanish_on _ R
    . exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add o (le_max_right ..)))
        (natDegree_mul_le.trans (Nat.add_le_add db (le_max_left ..))))) r
    intro x hx;have j:=(l x hx).1;have a:=u x (l x hx).2.1;rw[f.ej,eval_add,eval_mul] at j;rw[eval_add,eval_mul] at a;rw[eval_add,eval_mul,eval_mul];linear_combination A.eval x*j+S.e.eval x*a-A.eval x*S.e.eval x*(Hi).eval x*CharTwo.two_eq_zero (R:=F)
  have zero:A = 0:=by
    by_contra an
    let T:=S.U.roots.toFinset
    have card:T.card = S.U.natDegree:=by
      rw[show T=S.U.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (nodup_roots (sep62 η f)),
        IsAlgClosed.card_roots_eq_natDegree]
    have m:ujy.Joint S (T \ A.roots.toFinset):=by
      intro x hx;obtain ⟨xT,xA⟩:=Finset.mem_sdiff.mp hx;have g:S.U.eval x=0:=(mem_roots f.un).mp (Multiset.mem_toFinset.mp xT);have ax:A.eval x≠0:=fun h=>xA (Multiset.mem_toFinset.mpr ((mem_roots an).mpr h))
      have a:=u x g;have j:=congrArg (eval x) z;rw[eval_add,eval_mul] at a;rw[eval_add,eval_mul,eval_mul,eval_zero] at j;refine ⟨?_,g,?_⟩
      . apply mul_left_cancel₀ ax
        rw[f.ej,eval_add,eval_mul,mul_zero];linear_combination j+S.e.eval x*a-B.eval x*S.e.eval x*CharTwo.two_eq_zero (R:=F)
      intro h;obtain ⟨C0,D0,cd⟩:=f.redU;have i:=congrArg (eval x) cd;rw[f.len,eval_add,eval_mul,eval_mul,g,eval_pow,h,zero_pow (by decide),mul_zero,mul_zero,zero_add,eval_one] at i
      exact zero_ne_one i
    have c:=ujy.cut_card (unL.uAHQ η f s q) m;have b:T.card <= (T \ A.roots.toFinset).card + A.roots.toFinset.card:=Finset.card_le_card_sdiff_add_card;have d:=A.roots.toFinset_card_le.trans (card_roots' A);omega
  rw[zero,zero_mul,zero_add] at z;exact ⟨zero,(mul_eq_zero.mp z).resolve_right f.en⟩
lemma uC81 [IsAlgClosed F](f:Frame S 256 8192 Hi Lo p)
    {R:Finset F}(a:ujy.Joint S R)(n:S.U.natDegree <= 8192) :
    3 * R.card <= 4300 + S.U.natDegree:=by
  have d:=f.top
  by_cases j:S.U.natDegree < 3200
  . have l:R.card <= S.U.natDegree:=by
      by_contra! h
      exact f.un (ujy.vanish_on S.U R h (fun x hx=>(a _ hx).2.1))
    by_cases b:0<S.e.natDegree
    . have c:=ujy.cut_card (uk4.uAZf η f b (by omega)) a
      omega
    by_cases k:S.U.natDegree <= 2150
    . omega
    have i:S.e.natDegree=0:=by omega
    have g:0+max 0 p.natDegree<=32:=by omega
    obtain ⟨u,v⟩:=f.axes i (T:=S.U.natDegree) (by omega) g
    have cut:Cut S ((8447 + 16 * S.U.natDegree) / 29):=by
      apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw[f.len];decide)
      . exact uDKt _ (by omega) (by omega) (by omega) (by omega)
      . omega
      . decide
    have c:=ujy.cut_card cut a;omega
  by_contra! h
  by_cases o:S.U.natDegree <= 4480
  . have c:=ujy.cut_card (unL.uAHQ η f (by omega) (by omega)) a
    omega
  by_cases m:S.U.natDegree <= 7808
  . have cut:=uAds η f 1500 31 130 255 ((9692+130*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (pass62 η f a (by omega) (by omega) 1500 (by omega) (by omega))
    have c:=ujy.cut_card cut a;omega
  have cut:=uAds η f 2720 32 128 255 ((10912+128*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (pass62 η f a (by omega) (by omega) 2720 (by omega) (by omega))
  have c:=ujy.cut_card cut a;omega
lemma high62 [PerfectRing F 2](f:Frame S 256 8192 Hi Lo p)
    {R:Finset F}(a:ujy.Joint S R)(i : 14208 <= S.U.natDegree) :
    3 * R.card <= 4550 + S.U.natDegree:=by
  have d:=f.top
  by_cases hi:S.U.natDegree <= 17152
  . have c:=ujy.cut_card (uADQ.uBCB η f (by omega) hi) a
    omega
  by_cases g:S.U.natDegree <= 20352
  . have e:(Hi).natDegree=8192:=udv η high6 13 unA.1 unA.2
    have cut:=f.uDGl e 2 1 800 80 5 ((17184+S.U.natDegree)/5)
      (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
    have c:=ujy.cut_card cut a;omega
  have j:=f.jd
  have b:R.card <= S.J.natDegree:=by
    by_contra! h
    exact f.jn (ujy.vanish_on S.J R h (fun x hx=>(a x hx).1))
  omega
lemma uAeU [IsAlgClosed F] {R:Finset F}(f:Frame S 256 8192 Hi Lo p)(b:ujy.Joint S R) :
    3 * R.card <= 4550 + S.U.natDegree:=by
  by_cases h:S.U.natDegree<=8192
  . have:=uC81 η f b h
    omega
  by_cases l:14208<=S.U.natDegree
  . exact high62 η f b l
  have t:=f.top;have lo:8192<S.U.natDegree:=by omega
  have hi:S.U.natDegree<=14080:=by omega
  have g:8192 < max (256 * S.e.natDegree + 128) (256 * p.natDegree):=by omega
  have i:max S.e.natDegree p.natDegree <= 55:=by omega
  have c:(Hi).natDegree=8192:=udv η high6 13 unA.1 unA.2
  have d:IsCoprime p S.e:=by
    obtain ⟨u,v,eq⟩:=f.red;rw[f.ej] at eq;refine ⟨u,u*Hi+v,?_⟩;linear_combination eq
  by_cases j:p.natDegree=S.e.natDegree+16
  . rcases uDPm η f.en d g i j with a|⟨s,a⟩
    . exact uvA.price f b c lo.le hi a
    exact uvA.uBCA f b c (by omega) hi a
  by_cases k:p.natDegree=S.e.natDegree+32
  . rcases uDih η f.en d g i k with a|⟨s,a⟩
    . exact uvA.price f b c lo.le hi a
    exact uvA.uBCA f b c (by omega) hi a
  apply uvA.price f b c lo.le hi
  by_cases m:p.natDegree=S.e.natDegree+8
  . exact uAuI η f.en d g i m
  exact uAz7 η f.en d g (by omega) m j k
lemma uAib [IsAlgClosed F] {R:Finset F}(f:Frame S 256 8192 Hi Lo p)(g:ujy.Joint S R)(l:12416<S.U.natDegree)(k:S.U.natDegree<14976):
 8*R.card<=17312+2*S.U.natDegree \/
 ((S.U.natDegree=256*S.e.natDegree+2048 \/ S.U.natDegree=256*S.e.natDegree+4096) /\
  7*R.card<=25794+S.U.natDegree) \/ S.U.natDegree=256*S.e.natDegree+8192:=by
 have t:=f.top;have d:(Hi).natDegree=8192:=udv η high6 13 unA.1 unA.2
 by_cases i:p.natDegree=S.e.natDegree+32
 .right;right;omega
 by_cases j:p.natDegree=S.e.natDegree+8 \/ p.natDegree=S.e.natDegree+16
 .have c:S.U.natDegree=256*S.e.natDegree+2048 \/ S.U.natDegree=256*S.e.natDegree+4096:=by omega
  have cut:=f.uCHt d 3 58 1218 7 ((25794+S.U.natDegree)/7)
    (by omega) le_rfl c (by decide) (by decide) (by omega) (by decide)
  have:=ujy.cut_card cut g;exact .inr (.inl ⟨c,by omega⟩)
 left
 have h:IsCoprime p S.e:=by
  obtain ⟨a,b,ab⟩:=f.red;rw[f.ej] at ab;refine ⟨a,a*Hi+b,?_⟩;linear_combination ab
 apply uvA.uBCD f g d (by omega) (by omega)
 exact uAz7 η f.en h (by omega) (by omega) (by omega) (by omega) i
end StratumAndPrice62
end umz
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
end UnitNarrow62
section UnitZSimple60
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial ucw ucG ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
section
lemma u6n (p:F[X])(x:F)(d:p.derivative≠0):
  p.rootMultiplicity x-1<=p.derivative.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x with hk
 by_cases h0:k=0
 .omega
 .have b:(Polynomial.X-Polynomial.C x)^k∣p:=hk ▸ pow_rootMultiplicity_dvd p x
  rcases b with ⟨q,hq⟩
  have c:(Polynomial.X-Polynomial.C x)^k=(Polynomial.X-Polynomial.C x)^(k-1)*(Polynomial.X-Polynomial.C x):=by
   conv_lhs=> rw[<- Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),pow_succ]
  have a:(Polynomial.X-Polynomial.C x)^(k-1)∣p.derivative:=by
   rw[hq,derivative_mul,derivative_pow];refine dvd_add ?_ ?_
   .refine ⟨C (k:F)*(Polynomial.X-Polynomial.C x).derivative*q,?_⟩
    ring
   .rw[c]
    exact ⟨(Polynomial.X-Polynomial.C x)*q.derivative,by ring⟩
  exact (Polynomial.le_rootMultiplicity_iff d).mpr a
lemma uAP5 (P:F[X]):P.derivative.derivative=0:=by
 have d:P.derivative.derivative=0:=by
  ext n
  rw[Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.coeff_zero]
  have e:((n:F)+1)*((n:F)+1+1)=0:=by
   have c:(2:F)=0:=CharTwo.two_eq_zero
   by_cases f:n % 2=0
   .have:((n+2:ℕ):F)=0:=by
     have a:n+2=2*((n+2)/2):=by omega
     calc
      ((n+2:ℕ):F)=((2*((n+2)/2):ℕ):F):=congrArg Nat.cast a
      _=(2:F)*(((n+2)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[c,zero_mul]
    have b:(n:F)+1+1=((n+2:ℕ):F):=by push_cast;ring
    rw[b,this,mul_zero]
   .have:((n+1:ℕ):F)=0:=by
     have a:n+1=2*((n+1)/2):=by omega
     calc
      ((n+1:ℕ):F)=((2*((n+1)/2):ℕ):F):=congrArg Nat.cast a
      _=(2:F)*(((n+1)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[c,zero_mul]
    have b:(n:F)+1=((n+1:ℕ):F):=by push_cast;ring
    rw[b,this,zero_mul]
  calc
   P.coeff (n+1+1)*(((n+1:ℕ):F)+1)*((n:F)+1)
    = P.coeff (n+1+1)*(((n:F)+1)*((n:F)+1+1)):=by push_cast;ring
   _=0:=by rw[e,mul_zero]
 exact d
end
section
lemma uAcz (p:F[X])(x:F)(l:p≠0)(b:p.rootMultiplicity x%2=1):
  p.derivative≠0/\p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x;let a:=Polynomial.X-C x;obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd l x;have k:g.eval x≠0:=fun z=> gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro i;have d:=(CharP.cast_eq_zero_iff F 2 m).mp i;have t:=Nat.mod_eq_zero_of_dvd d;change m%2=1 at b;omega
 have mp:m-1+1=m:=by change m%2=1 at b;omega
 let H:=C (m:F)*g+a*g.derivative
 have f:H.eval x≠0:=by
  simpa [H,a,eval_add,eval_mul] using (mul_ne_zero mc k)
 have c:H≠0:=fun z=> f (by simp[z])
 have h:p.derivative=a^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow];change C (m:F)*a^(m-1)*g+a^m*g.derivative=_
  conv_lhs=> arg 2;arg 1;rw[<-mp,pow_succ]
  unfold H;ring
 have j:p.derivative≠0:=by
  rw[h];exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) c
 refine ⟨j,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) c),
  rootMultiplicity_eq_zero f]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m;rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
abbrev uARU (S:Source F)(η:BF64 →+* F)(p:F[X]):=
 Frame S 256 8192 (linear η high6) (linear η low6) p
lemma uA8i (η:BF64 →+* F)(u v M:F[X])(un:u≠0)(h:v≠0)(f:IsCoprime u v)(s:u.natDegree=v.natDegree+8192)(m:M=linear η low6+(linear η high6)^(2^8)):
  ∃ (S:Source F)(p:F[X]),uARU S η p/\S.J=u/\S.e=v /\
   S.U=M*v^(2^8)+u^(2^8):=by
 let c:=linear η low6;let d:=linear η high6;let p:=u+d*v;let U:=M*v^(2^8)+u^(2^8);let S:Source F:=⟨v,u,U,2^8⟩
 have l:u=d*v+p:=by
  unfold p;linear_combination -(d*v)*CharTwo.two_eq_zero (R:=F[X])
 have g:U=c*v^(2^8)+p^(2^8):=by
  unfold U p;rw[m,add_pow_char_pow _ _ 2,mul_pow];unfold c d;ring
 have dt:c.natDegree=128:=udv η low6 7 (by decide) (by decide +kernel)
 have o:c≠0:=by intro n;rw[n,natDegree_zero] at dt;omega
 have top:U.natDegree=max (256*v.natDegree+128) (256*p.natDegree):=by
  have j:(c*v^(2^8)).natDegree=256*v.natDegree+128:=by
   rw[natDegree_mul o (pow_ne_zero _ h),dt,natDegree_pow,add_comm]
   rfl
  have k:(p^(2^8)).natDegree=256*p.natDegree:=natDegree_pow _ _;rw[g];rcases lt_or_gt_of_ne (show (c*v^(2^8)).natDegree≠(p^(2^8)).natDegree by omega) with lt|gt
  .rw[natDegree_add_eq_right_of_natDegree_lt lt,k,max_eq_right (by omega)]
  .rw[natDegree_add_eq_left_of_natDegree_lt gt,j,max_eq_left (by omega)]
 have q:U≠0:=by intro n;rw[n,natDegree_zero] at top;omega
 have i:IsCoprime U (v^(2^8)):=by
  have r:IsCoprime (u^(2^8)) (v^(2^8)):=f.pow;obtain ⟨a,b,t⟩:=r;refine ⟨a,b-a*M,?_⟩;unfold U;linear_combination t
 exact ⟨S,p,⟨rfl,⟨8,rfl⟩,un,h,q,f,i,add_linear _ _,add_linear _ _,l,g,s,top⟩,
  rfl,rfl,rfl⟩
lemma uCWd [IsAlgClosed F](η:BF64 →+* F)(M B J D:F[X])(μ:F)(l:M=linear η low6+(linear η high6)^(2^8))(deg:M.natDegree=2097152)(a:D≠0)(m:J≠0)(d:M≠0)(h:μ≠0)(o:B.natDegree<=424000)(id:J=M*D+C μ*B)(j: ∀ i,i<8->hasseD (2^i) J D=0):
  ∃ (S:Source F)(p g:F[X]),uARU S η p/\g≠0 /\
   J=g*S.J^(2^8)/\D=g*S.e^(2^8)/\S.U.natDegree+g.natDegree=B.natDegree:=by
 obtain ⟨g,u,v,gn,un,vn,cop,hj,hd⟩:=pair_frob J D m a 8 j
 have lo:(C μ*B).natDegree<(M*D).natDegree:=by
  rw[natDegree_C_mul h,natDegree_mul d a,deg];omega
 have n:u.natDegree=v.natDegree+8192:=by
  have b:J.natDegree=(M*D).natDegree:=by
   rw[id,natDegree_add_eq_left_of_natDegree_lt lo]
  rw[natDegree_mul d a,hj,hd,natDegree_mul gn (pow_ne_zero _ un),
   natDegree_mul gn (pow_ne_zero _ vn),natDegree_pow,natDegree_pow,deg] at b
  norm_num at b;omega
 obtain ⟨S,p,f,us,vs,hu⟩:=uA8i η u v M un vn cop n l
 have k:S.U*g=C μ*B:=by
  rw[hu];rw[hj,hd] at id;linear_combination id+M*(g*v^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have c:=congrArg natDegree k;rw[natDegree_mul f.un gn,natDegree_C_mul h] at c;exact ⟨S,p,g,f,gn,by rw[us,hj],by rw[vs,hd],c⟩
def uAQv (L:Type) [Field L] [CharP L 2] : Prop :=
 ∀ {S:Source L} {η:BF64 →+* L} {p:L[X]} (f:uARU S η p) {R:Finset L},
   Joint S R -> 8192<S.U.natDegree -> 3*R.card<=4550+S.U.natDegree
lemma uCRU (L:Type) [Field L] [CharP L 2] [IsAlgClosed L] : uAQv L:=by intro S η p f R rt _;exact umz.uAeU η f rt
end
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.ujy
open umy ufC uqc
open Polynomial ucw ucG
open ubQ (uj9 ujo)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
section
lemma both60 (x:F)(J D:F[X])(k:ℕ)(a:hasseD k J D≠0):
  J.rootMultiplicity x+D.rootMultiplicity x<=(hasseD k J D).rootMultiplicity x+k:=by
 apply Nat.sub_le_iff_le_add.mp;apply (le_rootMultiplicity_iff a).mpr
 have loss (P:F[X]):(X-C x)^(P.rootMultiplicity x-k)∣hasseDeriv k P:=by
  obtain ⟨U,h⟩:=pow_rootMultiplicity_dvd P x;have t:=u0x x U (P.rootMultiplicity x) k;rwa[<-h] at t
 apply dvd_add
 .have h:=mul_dvd_mul (pow_rootMultiplicity_dvd D x) (loss J)
  rw[<-pow_add] at h;exact (pow_dvd_pow _ (by omega)).trans h
 .have h:=mul_dvd_mul (pow_rootMultiplicity_dvd J x) (loss D)
  rw[<-pow_add] at h;exact (pow_dvd_pow _ (by omega)).trans h
private lemma uCc7 {F:Type*} [Field F] [CharP F 2] {J D:F[X]} {x:F}(c:J≠0)(g:D≠0)(f:4∣J.rootMultiplicity x)(a:hasseD 2 J D=0)(k:D.rootMultiplicity x=2):False:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have i:U.eval x≠0:=by
  intro h;apply (rootMultiplicity_le_iff c x _).mp le_rfl;rw[pow_succ];obtain ⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h);exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=f;let A:=(Polynomial.X-C x)^d
 have b:J=A^(2^2)*U:=by
  unfold A;rw[<-pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[b,n,zero_mul] at c;contradiction
 unfold hasseD at a
 rw[b,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),<-mul_add] at a
 have z:hasseD 2 D U=0:=by
  unfold hasseD;have e:=(mul_eq_zero.mp a).resolve_left an;linear_combination e
 have j:4∣D.rootMultiplicity x:=u7w x D U g i 1 (by omega) z
 omega
private lemma uDz8 (P:F[X])(x:F)(b:P≠0)(a:P.rootMultiplicity x=0):P.eval x≠0:=
 fun t=>Nat.ne_of_gt ((rootMultiplicity_pos b).mpr t) a
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ujy
open ubQ (uj9 ujo)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
lemma uAXB (a c M W d v:F[X])(μ:F)(k:μ≠0)(m:W≠0)(g:d≠0)(f:(a*c).derivative=W)(e:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4)):
  ∃ U:F[X],M.derivative=C μ/\C μ*U^4=a^2*(C μ*(a*c)+W*M):=by
 have l:W.derivative=0:=by rw[<-f];exact uAP5 _
 have de:=congrArg derivative e
 simp only[derivative_mul,derivative_C,derivative_add,uAD3,ur4,
  zero_mul,mul_zero,zero_add,add_zero,l,f] at de
 have j:M.derivative=C μ:=by
  apply mul_left_cancel₀ (mul_ne_zero m (pow_ne_zero 4 g));linear_combination -de
 have un:C μ*C (μ⁻¹)=(1:F[X]):=by rw[<-map_mul,mul_inv_cancel₀ k,map_one]
 have b:C μ*(a*v)^4=d^4*(a^2*(C μ*(a*c)+W*M)):=by
  linear_combination -(a^2)*e- (a^2*W*M*d^4)*CharTwo.two_eq_zero (R:=F[X])
 have i:d∣a*v:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine ⟨C (μ⁻¹)*(a^2*(C μ*(a*c)+W*M)),?_⟩;linear_combination C (μ⁻¹)*b-((a*v)^4)*un
 obtain ⟨U,h⟩:=i;rw[h,mul_pow] at b;refine ⟨U,j,mul_left_cancel₀ (pow_ne_zero 4 g) ?_⟩;linear_combination b
private lemma uCGS (x y:F[X]):(x+y)^4=x^4+y^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  <- pow_mul,<- pow_mul]
lemma uAXD (a c M W P V n m H U:F[X])(μ:F)(l:μ≠0)(m0:M≠0)(k:M.derivative=C μ)(f:P=a*V^4+c*W^4)(i:(a*c).derivative=W)(d:P*n^12*m^7=a*M^11*H)(g:C μ*U^4=a^2*(C μ*(a*c)+W*M)):
  ∃ A:F[X],M^3*A=n^4*m^2*(a*V+W*U) /\
   C μ*A^4=(a*n)^4*(H*m).derivative:=by
 let B:=H*m;let R:=n^4*m^2*(a*V+W*U);have b:=u9K a c M W P V n m H f i d;change a^2*M^10*(M*B).derivative=_ at b;rw[derivative_mul,k] at b;rw[f] at d
 have e:C μ*R^4=(M^3)^4*((a*n)^4*B.derivative):=by
  dsimp only[R];rw[mul_pow,mul_pow,uCGS,mul_pow,mul_pow];dsimp only[B] at b ⊢
  linear_combination W^4*n^16*m^8*g-a^2*M*n^4*b+C μ*a^3*n^4*m*d +
   (C μ*n^4*m*a^4*M^11*H)*CharTwo.two_eq_zero (R:=F[X])
 have un:C μ*C (μ⁻¹)=(1:F[X]):=by rw[<-map_mul,mul_inv_cancel₀ l,map_one]
 have j:M^3∣R:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine ⟨C (μ⁻¹)*((a*n)^4*B.derivative),?_⟩;linear_combination C (μ⁻¹)*e-R^4*un
 obtain ⟨A,h⟩:=j;rw[h,mul_pow] at e;refine ⟨A,h.symm,mul_left_cancel₀ (pow_ne_zero 4 (pow_ne_zero 3 m0)) ?_⟩;change (M^3)^4*(C μ*A^4)=(M^3)^4*((a*n)^4*B.derivative);linear_combination e
lemma uAXC (a c M W V n m U A u l:F[X])(d:M^3*A=n^4*m^2*(a*V+W*U))(b:(a*c).derivative=W)(g:V=a*l+c*u)(ud:u.derivative=0)(f:l.derivative=0):
  M^2*(M*A).derivative=n^4*m^2*W*(u+U.derivative):=by
 have h:W.derivative=0:=by rw[<-b];exact uAP5 _
 have e:M^2*(M*A)=n^4*m^2*(a^2*l+a*c*u+W*U):=by
  rw[g] at d;linear_combination d
 have de:=congrArg derivative e;rw[derivative_mul,ur4,zero_mul,zero_add] at de
 conv_rhs at de =>
  rw[derivative_mul,derivative_mul,ur4,uAD3,zero_mul,mul_zero,
   zero_add,zero_mul,zero_add,derivative_add,derivative_add,derivative_mul,derivative_mul,b,
   derivative_mul,h,ud,f,ur4]
 linear_combination de
end ProximityPrize.SubmissionBinaryLower.umy
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.umy
open Polynomial ujy uqc
open ubQ (uj9 ujo)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
private lemma uDL4 (M B A J:F[X])(μ:F)(b:M.derivative=C μ)(a:J=(M*B).derivative):
  C μ*(A*B).derivative=A.derivative*J+(M*A).derivative*B.derivative:=by
 rw[a,derivative_mul,derivative_mul,derivative_mul,b];linear_combination -(A.derivative*M*B.derivative)*CharTwo.two_eq_zero (R:=F[X])
private lemma uDL6 (M B A a n m J W r:F[X])(μ:F)(x:F)(mn:μ≠0)(md:M.derivative=C μ)(je:J=(M*B).derivative)(jn:J≠0)(t:W≠0)(f:M≠0)(i:a≠0)(d:n≠0)(j:m≠0)(ae:m.rootMultiplicity x<=1)(Ae:C μ*A^4=(a*n)^4*B.derivative)(aa:M^2*(M*A).derivative=n^4*m^2*W*r)(ac:a^2*M^10*J=W^5*n^12*m^8)(g:ℕ)(ab:g=0\/(g=40/\16<=B.rootMultiplicity x))(y:(A*B).derivative≠0):
  2*a.rootMultiplicity x+J.rootMultiplicity x+g<=5*(A*B).derivative.rootMultiplicity x:=by
 have v:A≠0:=by intro e;apply y;rw[e,zero_mul,derivative_zero]
 have s:C μ≠0:=C_ne_zero.mpr mn
 have o:B.derivative≠0:=by
  intro e;apply mul_ne_zero s (pow_ne_zero 4 v)
  rw[Ae,e,mul_zero]
 have ad:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ac
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 i) (pow_ne_zero 10 f)) jn),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 i) (pow_ne_zero 10 f)),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 t) (pow_ne_zero 12 d)) (pow_ne_zero 8 j)),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 t) (pow_ne_zero 12 d)),
   uiK _ i,uiK _ f,uiK _ t,
   uiK _ d,uiK _ j] at ad
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) Ae
 rw[rootMultiplicity_mul (mul_ne_zero s (pow_ne_zero 4 v)),u08 _ mn,
  uiK _ v,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero i d)) o),
  uiK _ (mul_ne_zero i d),rootMultiplicity_mul (mul_ne_zero i d)] at ao
 have pay:g=0\/(g=40/\15<=J.rootMultiplicity x/\15<=B.derivative.rootMultiplicity x):=by
  rcases ab with hz|⟨c,hb⟩
  .exact .inl hz
  have b0:B≠0:=by intro e;rw[e,rootMultiplicity_zero] at hb;omega
  have q:=u6n (M*B) x (by rwa[<-je])
  rw[<-je,rootMultiplicity_mul (mul_ne_zero f b0)] at q;have w:=u6n B x o;exact .inr ⟨c,by omega,by omega⟩
 let k:=(2*a.rootMultiplicity x+J.rootMultiplicity x+g+4)/5
 have l:(X-C x)^k∣A.derivative*J:=by
  by_cases b:A.derivative=0
  .rw[b,zero_mul];exact dvd_zero _
  rw[<-le_rootMultiplicity_iff (mul_ne_zero b jn),rootMultiplicity_mul (mul_ne_zero b jn)];have dr:=u6n A x b;dsimp only[k];rcases pay with zero | pay
  case inr=>omega
  by_cases ay:a.rootMultiplicity x=1
  .by_cases nz:n.rootMultiplicity x=0
   .have jp:0<J.rootMultiplicity x:=by omega
    omega
   omega
  omega
 have z:(X-C x)^k∣(M*A).derivative*B.derivative:=by
  by_cases b:(M*A).derivative=0
  .rw[b,zero_mul];exact dvd_zero _
  have nz:n^4*m^2*W*r≠0:=by rw[<-aa];exact mul_ne_zero (pow_ne_zero 2 f) b
  have dd:=congrArg (fun p:F[X]=>p.rootMultiplicity x) aa
  rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 f) b),uiK _ f,
   rootMultiplicity_mul nz,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 d)
     (pow_ne_zero 2 j)) t),rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 d) (pow_ne_zero 2 j)),
   uiK _ d,uiK _ j] at dd
  rw[<-le_rootMultiplicity_iff (mul_ne_zero b o),rootMultiplicity_mul (mul_ne_zero b o)];dsimp only[k];omega
 have h:=dvd_add l z
 rw[<-uDL4 M B A J μ md je,<-le_rootMultiplicity_iff (mul_ne_zero s y),
  rootMultiplicity_mul (mul_ne_zero s y),u08 _ mn] at h
 dsimp only[k] at h;omega
lemma uAlz [IsAlgClosed F](M B A a n m J W r:F[X])(μ:F)(c:μ≠0)(p:M.derivative=C μ)(k:J=(M*B).derivative)(jn:J≠0)(wn:W≠0)(g:M≠0)(i:a≠0)(l:n≠0)(mm:m≠0)(q:∀ x,m.rootMultiplicity x<=1)(d:C μ*A^4=(a*n)^4*B.derivative)(o:M^2*(M*A).derivative=n^4*m^2*W*r)(w:a^2*M^10*J=W^5*n^12*m^8)(b:Finset F)(z:∀ y∈b,16<=B.rootMultiplicity y)(sz:B.natDegree<M.natDegree)(aa:12*a.natDegree+20*n.natDegree+21*B.natDegree<4*M.natDegree+160*b.card):
  M^2*A*J=B*(n^4*m^2*W*r):=by
 have v:(A*B).derivative=0:=by
  by_contra en
  let s:=a.roots.toFinset ∪ J.roots.toFinset ∪ b
  have hv (x:F) (_:x∈s):=uDL6 M B A a n m J W r μ x c p k jn wn g i l mm (q x) d o w
    (if x∈b then 40 else 0) (by
     split
     .exact .inr ⟨rfl,z x (by assumption)⟩
     .exact .inl rfl) en
  have t:=Finset.sum_le_sum hv
  have sum:(∑ x∈s,if x∈b then (40:ℕ) else 0)=b.card*40:=by
   rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul];have f:s.filter (fun x=>x∈b)=b:=by ext;simp[s];tauto
   rw[f]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,sum,
   ujo a s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_left _ h)),
   ujo J s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_right _ h))] at t
  have top:=uj9 (A*B).derivative s;have cn:C μ≠0:=C_ne_zero.mpr c;have An:A≠0:=by intro e;apply en;rw[e,zero_mul,derivative_zero]
  have j:B.derivative≠0:=by
   intro e;apply mul_ne_zero cn (pow_ne_zero 4 An)
   rw[d,e,mul_zero]
  have dc:=congrArg natDegree d
  rw[natDegree_C_mul c,natDegree_pow,natDegree_mul (pow_ne_zero 4 (mul_ne_zero i l)) j,
   natDegree_pow,natDegree_mul i l] at dc
  have db:=natDegree_derivative_le B;have ep:=(natDegree_derivative_le (A*B)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  have jd:J.natDegree=M.natDegree+B.derivative.natDegree:=by
   rw[k,derivative_mul,p,add_comm,natDegree_add_eq_left_of_natDegree_lt,natDegree_mul g j];rw[natDegree_C_mul c,natDegree_mul g j];omega
  omega
 rw[<-o,k];have e:(A*B).derivative=0:=v;rw[derivative_mul] at e;rw[derivative_mul,derivative_mul];linear_combination M^3*e-(M^3*B*A.derivative)*CharTwo.two_eq_zero (R:=F[X])
end ProximityPrize.SubmissionBinaryLower.umy
end
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.umy
open Polynomial ujy uqc
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
private lemma low60 (p:F[X])(x:F)(b:p≠0)(m:ℕ)(a:m<=p.rootMultiplicity x):
  (X-C x)^m∣p:=(le_rootMultiplicity_iff b).mp a
private lemma uDMM (a c W P V u l:F[X])(x:F)(κ:ℕ)(k:1<=κ)(d:a≠0)(f:c≠0)(n:W≠0)(i:P≠0)(g:P=a*V^4+c*W^4)(m:V=a*l+c*u)(e:κ<=c.rootMultiplicity x)(h:(X-C x)^κ∣l)(o:2<=a.rootMultiplicity x)(q:a.rootMultiplicity x+κ-1<=W.rootMultiplicity x)(p:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):u.eval x≠0:=by
 intro uz;have up:X-C x∣u:=dvd_iff_isRoot.mpr uz
 have vd:(X-C x)^(κ+1)∣V:=by
  rw[m];apply dvd_add
  .rw[add_comm,pow_add];exact mul_dvd_mul (low60 a x d 1 (by omega)) h
  .rw[pow_succ];exact mul_dvd_mul (low60 c x f _ e) up
 let j:=a.rootMultiplicity x+4*κ+1
 have b:(X-C x)^j∣P:=by
  rw[g];apply dvd_add
  .have v:=(mul_dvd_mul (low60 a x d _ le_rfl) (pow_dvd_pow_of_dvd vd 4))
   rw[<-pow_mul,<-pow_add] at v;exact (pow_dvd_pow _ (by unfold j;omega)).trans v
  .have r:=mul_dvd_mul (low60 c x f _ e) (pow_dvd_pow_of_dvd (low60 W x n _ le_rfl) 4)
   rw[<-pow_mul,<-pow_add] at r;exact (pow_dvd_pow _ (by unfold j;omega)).trans r
 rw[<-le_rootMultiplicity_iff i] at b;dsimp only[j] at b;omega
private lemma uDMJ (a c W M U:F[X])(x:F)(μ:F)(d:μ≠0)(i:c≠0)(m:W≠0)(f:M≠0)(g:a≠0)(e:C μ*U^4=a^2*(C μ*(a*c)+W*M))(l:M.rootMultiplicity x=1)(h:2<=a.rootMultiplicity x)(j:1<=c.rootMultiplicity x)(wp:2<=W.rootMultiplicity x):U.derivative.eval x=0:=by
 by_cases uz:U=0
 .rw[uz,derivative_zero,eval_zero]
 have k:(X-C x)^5∣C μ*U^4:=by
  rw[e,show 5=2*2+1 by decide,pow_add,pow_mul]
  refine mul_dvd_mul (pow_dvd_pow_of_dvd (low60 a x g _ h) 2) (dvd_add ?_ ?_)
  .exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (low60 c x i _ j) _) _
  .exact dvd_mul_of_dvd_right (low60 M x f 1 l.ge) _
 rw[<-le_rootMultiplicity_iff (mul_ne_zero (C_ne_zero.mpr d) (pow_ne_zero 4 uz)),
  rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr d) (pow_ne_zero 4 uz)),
  uiK _ uz,u08 μ d] at k
 obtain ⟨b,hb⟩:=low60 U x uz 2 (by omega)
 rw[hb,derivative_mul,ur4,zero_mul,zero_add,eval_mul,eval_pow,eval_sub,
  eval_X,eval_C,sub_self,zero_pow (by decide:2≠0),zero_mul]
lemma uDMD [IsAlgClosed F](a c W M P V u l n m H d v:F[X])(μ:F)(x:F)(k:μ≠0)(dn:d≠0)(f:a≠0)(cn:c≠0)(i:W≠0)(pn:P≠0)(g:M≠0)(b:n≠0)(j:m≠0)(hn:H≠0)(ab:∀ y,m.rootMultiplicity y<=1)(ad:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))(s:P=a*V^4+c*W^4)(o:(a*c).derivative=W)(aa:P*n^12*m^7=a*M^11*H)(vp:V=a*l+c*u)(ud:u.derivative=0)(ld:l.derivative=0)(tr:Finset F)(ag:∀ y∈tr,16<=(H*m).rootMultiplicity y)(sz:(H*m).natDegree<M.natDegree)(af:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)(z:M.rootMultiplicity x=1)(np:n.rootMultiplicity x=0)(bp:H.rootMultiplicity x+m.rootMultiplicity x=1)(κ:ℕ)(kt:κ+2*m.rootMultiplicity x=3)(cd:κ<=c.rootMultiplicity x)(lp:(X-C x)^κ∣l)(wd:a.rootMultiplicity x+κ-1<=W.rootMultiplicity x)(pp:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):
  a.rootMultiplicity x<=1:=by
 by_contra! h
 have sm:=ab x;obtain ⟨U,md,form⟩:=uAXB a c M W d v μ k i dn o ad;obtain ⟨A,rel,ae⟩:=uAXD a c M W P V n m H U μ k g md s o aa form;have dl:=uAXC a c M W V n m U A u l rel o vp ud ld;let B:=H*m;let J:=(M*B).derivative;have r:B≠0:=mul_ne_zero hn j;have bo:B.rootMultiplicity x=1:=by rw[show B=H*m from rfl,rootMultiplicity_mul r,bp]
 have bx:B.derivative.eval x≠0:=uAQH B x r bo;have bd:B.derivative≠0:=fun e=>bx (by rw[e,eval_zero])
 have q:A≠0:=by
  intro e;apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero f b)) bd;rw[<-ae,e,zero_pow (by decide:4≠0),mul_zero]
 have t:a^2*M^10*J=W^5*n^12*m^8:=u9K a c M W P V n m H s o aa;have ac:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 i) (pow_ne_zero 12 b)) (pow_ne_zero 8 j);have w:J≠0:=fun e=>ac (by rw[<-t,e,mul_zero])
 have ev:=uAlz M B A a n m J W (u+U.derivative) μ k md rfl w i g f b j ab ae dl t tr ag sz af;have uv:=uDMM a c W P V u l x κ (by omega) f cn i pn s vp cd lp h wd pp
 have Uv:=uDMJ a c W M U x μ k cn i g f form z h (by omega) (by omega)
 have rv:(u+U.derivative).eval x≠0:=by rw[eval_add,Uv,add_zero];exact uv
 have rn:u+U.derivative≠0:=fun e=>rv (by rw[e,eval_zero])
 have w0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 4 b) (pow_ne_zero 2 j)) i;have eq:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ev
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 g) q) w),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 g) q),uiK _ g,
  rootMultiplicity_mul (mul_ne_zero r (mul_ne_zero w0 rn)),rootMultiplicity_mul (mul_ne_zero w0 rn),
  rootMultiplicity_mul w0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 b) (pow_ne_zero 2 j)),
  uiK _ b,uiK _ j,rootMultiplicity_eq_zero rv,z,np,bo] at eq
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ae
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr k) (pow_ne_zero 4 q)),
  u08 _ k,uiK _ q,
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero f b)) bd),
  uiK _ (mul_ne_zero f b),rootMultiplicity_mul (mul_ne_zero f b),
  rootMultiplicity_eq_zero bx,np] at ao
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) t
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 f) (pow_ne_zero 10 g)) w),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 f) (pow_ne_zero 10 g)),
  rootMultiplicity_mul ac,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 i) (pow_ne_zero 12 b)),
  uiK _ f,uiK _ g,uiK _ i,
  uiK _ b,uiK _ j,np,z] at jo
 omega
end ProximityPrize.SubmissionBinaryLower.umy
end UnitZSimple60
section UnitZMiss63
section EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open ujy
variable {F:Type} [Field F] [CharP F 2]
lemma uDIP [IsAlgClosed F](a c W M P V u l n m H d v:F[X])(μ:F)(x:F)(q:μ≠0)(dn:d≠0)(b:a≠0)(cn:c≠0)(g:W≠0)(pn:P≠0)(h:M≠0)(i:n≠0)(j:m≠0)(hn:H≠0)(ab:∀ y,m.rootMultiplicity y<=1)(aa:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))(z:P=a*V^4+c*W^4)(f:(a*c).derivative=W)(s:P*n^12*m^7=a*M^11*H)(vp:V=a*l+c*u)(ud:u.derivative=0)(ld:l.derivative=0)(r:Finset F)(ad:∀ y∈r,16<=(H*m).rootMultiplicity y)(sz:(H*m).natDegree<M.natDegree)(ac:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*r.card)(np:n.eval x≠0)(w:(H*m).eval x=0)(db:(H*m).derivative.eval x≠0):
  M.eval x=0:=by
 by_contra hx
 obtain ⟨U,md,form⟩:=uAXB a c M W d v μ q g dn f aa;obtain ⟨A,rel,ae⟩:=uAXD a c M W P V n m H U μ q h md z f s form;have dl:=uAXC a c M W V n m U A u l rel f vp ud ld;let B:=H*m;let J:=(M*B).derivative;have b0:B≠0:=mul_ne_zero hn j;have k:B.derivative.eval x≠0:=db;have bd:B.derivative≠0:=fun e=>k (by rw[e,eval_zero])
 have af:A≠0:=by
  intro e;apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero b i)) bd;rw[<-ae,e,zero_pow (by decide:4≠0),mul_zero]
 have o:a^2*M^10*J=W^5*n^12*m^8:=u9K a c M W P V n m H z f s;have t:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 g) (pow_ne_zero 12 i)) (pow_ne_zero 8 j);have jn:J≠0:=fun e=>t (by rw[<-o,e,mul_zero])
 have ev:=uAlz M B A a n m J W (u+U.derivative) μ q md rfl jn g h b i j ab ae dl o r ad sz ac
 have jx:J.eval x≠0:=by
  unfold J;rw[derivative_mul,eval_add,eval_mul,show B.eval x=0 from w,mul_zero,zero_add,eval_mul];exact mul_ne_zero hx k
 have ag:A.eval x=0:=by
  have e:=congrArg (eval x) ev;simp only[eval_mul,eval_pow,show B.eval x=0 from w,zero_mul] at e;exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right jx)).resolve_left (pow_ne_zero _ hx)
 have ax:a.eval x=0:=by
  have e:=congrArg (eval x) ae;rw[eval_mul,eval_pow,ag,zero_pow (by decide:4≠0),mul_zero,eval_mul,eval_pow,eval_mul] at e
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e.symm).resolve_right k))).resolve_right np
 have ah:0<a.rootMultiplicity x:=(rootMultiplicity_pos b).mpr ax;have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) o
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 b) (pow_ne_zero 10 h)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 b) (pow_ne_zero 10 h)),
  uiK _ b,uiK _ h,
  rootMultiplicity_mul t,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 g) (pow_ne_zero 12 i)),
  uiK _ g,uiK _ i,uiK _ j,
  rootMultiplicity_eq_zero hx,rootMultiplicity_eq_zero jx] at jo
 have d:=u6n (a*c) x (f.symm ▸ g);rw[f,rootMultiplicity_mul (mul_ne_zero b cn)] at d;omega
lemma uCan {D:ubN}(S:ubh D)(g:D.gj 1=0)(R T:E)(r:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]}(b:H≠0)(k:uog D=uof D*H)(h:ℕ)(upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1<=h+2097176)(af:D.n1+h<=424000)(ag:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)(q:(ufV D 3).card=D.n3)(ad:∀ x∈ufV D 3,16<=H.rootMultiplicity x)(x:L)(bp:(H*uhp (ufV D 1)).eval x=0)(db:(H*uhp (ufV D 1)).derivative.eval x≠0):
  (Ndom.map ι).eval x=0:=by
 by_contra hx
 have ab:∀i:I,ι (BinaryIRSProfile.domain i)≠x:=by
  intro j hj;apply hx;rw[<- hj];apply (rootMultiplicity_pos z43_mn).mp;rw[uup];decide
 let i:I:=Classical.arbitrary I
 have f:∀ p:K[X],p≠0 -> p.map ι≠0 :=
  fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have w:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
  f _ (uoi S g (D.y i)).2.2.2.1
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S g R T r;obtain ⟨d,v,dn,form⟩:=nform (D.y i);obtain ⟨_,grad,wn,_,_,res⟩:=uoi S g (D.y i);let c:=(D.gj 0+D.gj 2*C (D.y i^4)).map ι;let a:=(D.gj 2).map ι;let u:=((D.A0sh (D.y i) 2).comp (X^2)).map ι;let l:=((D.A0sh (D.y i) 0).comp (X^2)).map ι;let M:=Ndom.map ι;let W:=(D.gj 2*D.gj 0).derivative.map ι;let n:=uhp (ufV D 0);let m:=uhp (ufV D 1);have o:n≠0:=ulM _;have e:m≠0:=ulM _;have md:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W;rw[<-Polynomial.map_mul,derivative_map,grad]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have ac:(H*m).natDegree<M.natDegree:=by
  unfold m M;rw[natDegree_mul b e,urI,utz,z43_M];have ff:=u5z D b k;omega
 have z (x:L) (hx:x∈ufV D 3):16<=(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero b e)];exact (ad x hx).trans (Nat.le_add_right _ _)
 have s:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(ufV D 3).card:=by
  rw[q];unfold n m M a;rw[natDegree_mul b e,urI,urI,u3S,utz,z43_M];have aa:=z43_t D;have ff:=u5z D b k;omega
 have np:n.eval x≠0:=by
  intro ae;have pos:0<n.rootMultiplicity x:=(rootMultiplicity_pos o).mpr ae;unfold n at pos;rw[uqa,ite_eq_right (u5y ab D 0)] at pos;omega
 apply hx
 exact uDIP a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  x m0 (f d dn) (z43_an D) w (f _ wn) (z43_fn D) z43_mn o e b
  md ff rr gg k rfl du dl _ z ac s np bp db
end ProximityPrize.SubmissionBinaryLower.umy
end
end EarlierProof
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial ucw ucG ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
def uAQy (L:Type) [Field L] [CharP L 2] : Prop :=
 ∀ {S:Source L} {η:BF64 →+* L} {p:L[X]} (f:uARU S η p) {R:Finset L},
   Joint S R -> 4*R.card<=512+3*S.U.natDegree /\ 5*R.card<=1024+3*S.U.natDegree /\ 6*R.card<=1536+3*S.U.natDegree
lemma uCDL [IsAlgClosed F](aw:uAQy F)(η:BF64 →+* F)(M B J D:F[X])(μ:F)(eq:M=linear η low6+(linear η high6)^(2^8))(deg:M.natDegree=2097152)(jn:J≠0)(mn:M≠0)(nn:μ≠0)(h:ℕ)(s R:Finset F)(l exc:Finset F)(aO:Disjoint s exc)(aK:Disjoint (s ∪ exc) l)(c:Finset F)(ay:Disjoint ((s ∪ exc) ∪ l) c)(aE: ∀ x∈c,4<=B.rootMultiplicity x)(bn:B≠0)(ag:D=B.derivative)(aD: ∀ x∈l,16<= B.rootMultiplicity x)(bd:B.natDegree<= s.card+h)(ax:s.card+h <=424000)(ai:D.derivative=0)(id:J=M*D+C μ*B)(aI: ∀ i,i<8->hasseD (2^i) J D=0)(ae: ∀ x∈R,M.eval x=0/\B.eval x=0/\D.eval x≠0)(ap: ∀ x∈s,x∉R->4<=B.rootMultiplicity x)(ao:∀ x,B.eval x=0->D.eval x≠0->M.eval x=0)(al:∀ x∈(s ∪ exc) ∪ l,M.eval x=0)(ar: ∀ x∈s ∪ exc,x∉R->B.eval x=0/\D.eval x=0):
  R.card=0 \/
   (s.card+2*exc.card+16*l.card+2*c.card<=512+h /\
    2*s.card+2*exc.card+16*l.card+2*c.card<=1024+h /\
    3*s.card+2*exc.card+16*l.card+2*c.card<=1536+h):=by
 by_cases aq:R.card=0
 .omega
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero aq);have dn:D≠0:=by intro n;apply (ae _ hx).2.2;rw[n,eval_zero]
 obtain ⟨S,p,g,f,gn,hj,hd,dy⟩:=uCWd η M B J D μ eq deg dn jn mn nn (bd.trans ax) id aI
 have joint:Joint S R:=by
  intro y hy;obtain ⟨m,b,d⟩:=ae y hy;have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,m,b,zero_mul,mul_zero,add_zero]
  rw[hd,eval_mul,eval_pow] at d;have ge:=(mul_ne_zero_iff.mp d).1;have en:S.e.eval y≠0:=by intro n;apply d;rw[n,zero_pow (by decide:(2:ℕ)^8≠0),mul_zero]
  rw[hj,eval_mul,eval_pow] at j;have o:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ge)
  have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
   rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
   linear_combination -((linear η high6)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
  exact ⟨o,by rw[hs,eval_add,eval_mul,eval_pow,eval_pow,m,o,zero_mul,
   zero_pow (by decide:(2:ℕ)^8≠0),add_zero],en⟩
 have gd:g.derivative=0:=by
  have ep:S.e^(2^8)≠0:=by
   intro ez;exact dn (by rw[hd,ez,mul_zero])
  have pd:(S.e^(2^8)).derivative=0:=by
   rw[derivative_pow];have aA:((2^8:ℕ):F)=0:=by rw[Nat.cast_pow,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_pow (by decide:(8:ℕ)≠0)]
   rw[aA,C_0,zero_mul,zero_mul]
  rw[hd,derivative_mul,pd,mul_zero,add_zero] at ai;exact (mul_eq_zero.mp ai).resolve_right ep
 have aF (y:F) (hy:y∈(s ∪ exc) \ R):0< g.rootMultiplicity y:=by
  obtain ⟨ins,out⟩:=Finset.mem_sdiff.mp hy;obtain ⟨b,d⟩:=ar y ins out;have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,d,b,mul_zero,mul_zero,add_zero]
  apply (rootMultiplicity_pos gn).mpr
  by_contra ng
  change g.eval y≠0 at ng;rw[hj,eval_mul,eval_pow] at j;rw[hd,eval_mul,eval_pow] at d;have o:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ng);have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d).resolve_left ng);obtain ⟨u,v,w⟩:=f.red;have t:=congrArg (eval y) w;simp only[eval_add,eval_mul,o,e0,mul_zero,add_zero,eval_one] at t;exact zero_ne_one t
 have av (y:F) (hy:y∈(s ∪ exc) \ R):2<= g.rootMultiplicity y:=by
  have gv:g.IsRoot y:=(rootMultiplicity_pos gn).mp (aF y hy);obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr gv;have qv:=congrArg (eval y) gd
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] at qv
  rw[le_rootMultiplicity_iff gn,_root_.sq,hq];exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr qv)
 have ac (y:F) (k:ℕ) (hy:k+1<=B.rootMultiplicity y):k<=g.rootMultiplicity y:=by
  have ah:k<=D.rootMultiplicity y:=by
   rw[ag];have d':=u6n B y (by rwa[<- ag])
   omega
  have aG:k<=J.rootMultiplicity y:=by
   rw[le_rootMultiplicity_iff jn,id]
   exact dvd_add (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff dn).mp ah) _)
    (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp (by omega)) _)
  by_contra ng
  have e0:S.e.eval y=0:=by
   by_contra nz
   have ed:(S.e^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.en)).mp (Nat.pos_of_ne_zero h);exact pow_ne_zero _ nz (by simpa only[eval_pow] using (show (S.e^(2^8)).eval y=0 from r))
   rw[hd,rootMultiplicity_mul (show g*S.e^(2^8)≠0 by rwa[<- hd]),ed] at ah
   omega
  have o:S.J.eval y=0:=by
   by_contra nz
   have ed:(S.J^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.jn)).mp (Nat.pos_of_ne_zero h);exact pow_ne_zero _ nz (by simpa only[eval_pow] using (show (S.J^(2^8)).eval y=0 from r))
   rw[hj,rootMultiplicity_mul (show g*S.J^(2^8)≠0 by rwa[<- hj]),ed] at aG
   omega
  obtain ⟨u,v,w⟩:=f.red;have t:=congrArg (eval y) w;simp only[eval_add,eval_mul,o,e0,mul_zero,add_zero,eval_one] at t;exact zero_ne_one t
 have aa (y:F):g.rootMultiplicity y%2=0:=by
  by_contra ne
  exact (uAcz g y gn (by omega)).1 gd
 have ak (y:F) (hy:y∈l):16<=g.rootMultiplicity y:=by
  have r:=ac y 15 (aD y hy);have:=aa y;omega
 have aj (y:F) (hy:y∈c):4<=g.rootMultiplicity y:=by
  have r:=ac y 3 (aE y hy);have:=aa y;omega
 have aH (y:F) (hy:y∈(s ∪ exc) \ R):
   2+(if y∈s then 2 else 0)<=g.rootMultiplicity y:=by
  split
  next hh=>
   have r:=ac y 3 (ap y hh (Finset.mem_sdiff.mp hy).2);have:=aa y;omega
  next=>exact av y hy
 have aB:Disjoint ((s ∪ exc) \ R) l:=
  Finset.disjoint_left.mpr fun _ hy ht=> Finset.disjoint_left.mp aK (Finset.mem_sdiff.mp hy).1 ht
 let U:=S.U.roots.toFinset;let T:=U.filter (fun x=> M.eval x=0)
 have uc:U.card=S.U.natDegree:=by
  unfold U
  rw[Multiset.toFinset_card_of_nodup (nodup_roots (umz.sep62 η f)),
   IsAlgClosed.card_roots_eq_natDegree]
 have uz (x:F) (hx:x∈U):S.U.eval x=0:=
  (mem_roots f.un).mp (Multiset.mem_toFinset.mp hx)
 have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
  rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
  linear_combination -((linear η high6)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have ext:Joint S T:=by
  intro x hx;obtain ⟨mem,me⟩:=Finset.mem_filter.mp hx;have ue:=uz x mem
  have jx:S.J.eval x=0:=by
   rw[hs,eval_add,eval_mul,me,zero_mul,zero_add,eval_pow] at ue;exact eq_zero_of_pow_eq_zero ue
  refine ⟨jx,ue,?_⟩;intro ex;obtain ⟨a,b,h⟩:=f.red;have z:=congrArg (eval x) h;simp only[eval_add,eval_mul,jx,ex,mul_zero,add_zero,eval_one] at z;exact zero_ne_one z
 have aN:R⊆T:=by
  intro x hx;exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots f.un).mpr (joint x hx).2.1),(ae x hx).1⟩
 have tr:=Finset.card_le_card aN;have ts:T⊆U:=Finset.filter_subset _ _
 have ab:(U \ T).card=S.U.natDegree-T.card:=by
  rw[Finset.card_sdiff_of_subset ts,uc]
 have us:=Finset.card_le_card ts
 have bz (x:F) (hx:x∈U):B.eval x=0:=by
  apply (mul_eq_zero.mp (show μ*B.eval x=0 from ?_)).resolve_left nn;have z:=congrArg (eval x) id;have e:=uz x hx;rw[hs,eval_add,eval_mul,eval_pow,eval_pow] at e;rw[hj,hd,eval_mul,eval_pow,eval_add,eval_mul,eval_mul,eval_pow,eval_mul,eval_C] at z;linear_combination -z+g.eval x*e-(M.eval x*g.eval x*S.e.eval x^(2^8))*CharTwo.two_eq_zero (R:=F)
 have extra (x:F) (hx:x∈U \ T):2<=g.rootMultiplicity x:=by
  obtain ⟨mem,ab⟩:=Finset.mem_sdiff.mp hx;have ne:M.eval x≠0:=fun e=>ab (Finset.mem_filter.mpr ⟨mem,e⟩)
  have dx:D.eval x=0:=by by_contra bad;exact ne (ao x (bz x mem) bad)
  have jx:J.eval x=0:=by rw[id,eval_add,eval_mul,eval_mul,dx,bz x mem,mul_zero,mul_zero,add_zero]
  have pos:0<g.rootMultiplicity x:=by
   apply (rootMultiplicity_pos gn).mpr
   by_contra neg
   rw[hj,eval_mul,eval_pow] at jx;rw[hd,eval_mul,eval_pow] at dx;have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp dx).resolve_left neg);have o:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp jx).resolve_left neg);obtain ⟨a,b,r⟩:=f.red;have z:=congrArg (eval x) r;simp only[eval_add,eval_mul,o,e0,mul_zero,add_zero,eval_one] at z;exact zero_ne_one z
  have:=aa x;omega
 let V:=U \ T
 have aC:Disjoint (((s ∪ exc) \ R) ∪ l) (c ∪ V):=by
  refine Disjoint.mono_left (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)) ?_;apply Finset.disjoint_union_right.mpr;refine ⟨ay,Finset.disjoint_left.mpr ?_⟩;intro x hx hm;obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hm;exact b (Finset.mem_filter.mpr ⟨a,al x hx⟩)
 have aJ (x:F) (hx:x∈c ∪ V):
   2+(if x∈c ∩ V then 2 else 0)<=g.rootMultiplicity x:=by
  by_cases a:x∈c
  .have:=aj x a;split<;>omega
  have:=extra x ((Finset.mem_union.mp hx).resolve_left a);simp[a,this]
 have af:=uj9 g ((((s ∪ exc) \ R) ∪ l) ∪ (c ∪ V));rw[Finset.sum_union aC,Finset.sum_union aB] at af;have au:=Finset.card_le_card (show R ∩ (s ∪ exc) ⊆ R from Finset.inter_subset_left)
 have ad:=(Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum aH) (Finset.sum_le_sum ak))
    (Finset.sum_le_sum aJ)).trans af
 simp only[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,<-Finset.sum_filter] at ad;have aL:((s ∪ exc) \ R).filter (fun y=>y∈s)=s \ R:=by ext;simp;tauto
 have aM:(c ∪ V).filter (fun x=>x∈c ∩ V)=c ∩ V:=by ext;simp;tauto
 rw[aL,aM,Finset.card_sdiff,Finset.card_sdiff,Finset.card_union_of_disjoint aO] at ad;have az:=Finset.card_union_add_card_inter c V;change V.card=S.U.natDegree-T.card at ab;have am:=Finset.card_le_card (show R ∩ s ⊆ R from Finset.inter_subset_left);have an:=Finset.card_le_card (show R ∩ s ⊆ s from Finset.inter_subset_right);obtain ⟨tiny,low,high⟩:=aw f ext
 right
 clear*-ad au am an tr tiny low high dy az ab uc us bd;omega
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
end UnitZMiss63
section UnitZGlobal60
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
lemma uDL5 {D:ubN}(S:ubh D)(f:D.gj 1=0)(R T:E)(ab:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]}(b:H≠0)(q:uog D=uof D*H)(h:ℕ)(upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1<=h+2097176)(am:D.n1+h<=424000)(an:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)(af:(ufV D 3).card=D.n3)(al:∀ x∈ufV D 3,16<=H.rootMultiplicity x)(i:I)(e:(D.k i=1/\H.rootMultiplicity (ufu i)=0)\/
    (D.k i=2/\H.rootMultiplicity (ufu i)=1)):
  ((D.gj 2).map ι).rootMultiplicity (ufu i)<=1 /\
    (D.k i=2->((D.gj 2).map ι).rootMultiplicity (ufu i)=0):=by
 have w:∀ p:K[X],p≠0 -> p.map ι≠0 :=
  fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have z:=u1L S f R T ab (D.y i) (ufu i);dsimp only at z;have hM:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i;rw[hM,mul_one] at z;obtain ⟨hmod,hm_ge,h1,hform⟩:=z;have ac:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have hL:(X-C (ufu i)) ^ (2*D.k i)∣((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι:=by
  rw[ac]
  simpa only[Fin.val_zero,Nat.sub_zero] using
   u8D (D.upQ i 0).1
 have hB:(X-C (ufu i)) ^ (2*(D.k i-2))∣((D.A0sh (D.y i) 2).comp (X ^ 2)).map ι :=
  u8D (D.upQ i 2).1
 have j:=uABS S f (D.y i) (ufu i) (2*D.k i) (2*(D.k i-2)) hL hB
 have ag:(X-C (ufu i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
  have ae:=u2U D f i
  have ak:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
   rw[<- map_pow];ring
  rw[ak] at ae;have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) ae;rw[ac]
  simpa only[Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have ad:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
  w _ (uoi S f (D.y i)).2.2.2.1
 have g:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (ufu i) :=
  (Polynomial.le_rootMultiplicity_iff ad).mpr ag
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S f R T ab;obtain ⟨d,v,dn,form⟩:=nform (D.y i);obtain ⟨_,grad,wn,_,_,res⟩:=uoi S f (D.y i);let c:=(D.gj 0+D.gj 2*C (D.y i^4)).map ι;let a:=(D.gj 2).map ι;let u:=((D.A0sh (D.y i) 2).comp (X^2)).map ι;let l:=((D.A0sh (D.y i) 0).comp (X^2)).map ι;let M:=Ndom.map ι;let W:=(D.gj 2*D.gj 0).derivative.map ι;let n:=uhp (ufV D 0);let m:=uhp (ufV D 1);have nn:n≠0:=ulM _;have s:m≠0:=ulM _;have md:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W;rw[<-Polynomial.map_mul,derivative_map,grad]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have aj:(H*m).natDegree<M.natDegree:=by
  unfold m M;rw[natDegree_mul b s,urI,utz,z43_M];have ff:=u5z D b q;omega
 have ai (x:L) (hx:x∈ufV D 3):16<=(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero b s)];exact (al x hx).trans (Nat.le_add_right _ _)
 have ah:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(ufV D 3).card:=by
  rw[af];unfold n m M a;rw[natDegree_mul b s,urI,urI,u3S,utz,z43_M];have o:=z43_t D;have ff:=u5z D b q;omega
 have r:=uACl D b q i
 have nz:n.rootMultiplicity (ufu i)=0:=by
  unfold n;rw[uxS,ite_eq_right (by clear*-e;omega)]
 have bz:H.rootMultiplicity (ufu i)+m.rootMultiplicity (ufu i)=1:=by
  unfold m;rw[uxS];clear*-e;split<;>omega
 have kt:2*D.k i-1+2*m.rootMultiplicity (ufu i)=3:=by
  unfold m;rw[uxS];clear*-e;split<;>omega
 have pp:(D.ResY.map ι).rootMultiplicity (ufu i)=a.rootMultiplicity (ufu i)+4*(2*D.k i-1):=by
  unfold a;clear*-r j e;split_ifs at r<;>omega
 have o:=uDMD a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  (ufu i) m0 (w d dn) (z43_an D) ad (w _ wn) (z43_fn D) z43_mn nn s b
  md ff rr gg q rfl du dl _ ai aj ah hM nz bz _ kt g
  ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hL) (by unfold a W;clear*-hmod hm_ge h1 hform j g r pp e;omega) pp
 refine ⟨o,?_⟩;intro hk;unfold a at o pp;rw[hk] at j pp g;clear*-j pp g hmod hm_ge h1 hform r hk o e;omega
end ProximityPrize.SubmissionBinaryLower.umy
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial ucw ucG ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open umy
private lemma bad60 (j k:ℕ)(d:5<=k)(c:k<8)(b:2^k∣j)(a:uACn 1 j):2^k+64<=j:=by
 obtain ⟨_,w,_,e,g,_⟩:=a
 interval_cases k<;>norm_num at b ⊢<;>omega
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
namespace ProximityPrize.SubmissionBinaryLower.ujy
open umy ucw
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
noncomputable def uAXG (D:ubN)(H:L[X]):Finset L:=
 let B:=H*uhp (ufV D 1)
 (Finset.univ.map ufu).filter (fun x=> B.eval x=0/\B.derivative.eval x≠0)
lemma uD2A {D:ubN}(S:ubh D)(c:D.gj 1=0)(R T:E)(j:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]}(p:H≠0)(o:uog D=uof D*H)(a:Finset L)(f: ∀ x∈a,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) /\
   ((D.gj 2).map ι).eval x=0/\((D.gj 0).map ι).eval x=0):
  ((∑ i,H.rootMultiplicity (ufu i))+4*a.card<= H.natDegree) /\
  (∀ x∈a,4<=H.rootMultiplicity x):=by
 let b:=Finset.univ.map ufu
 have m:Disjoint b a:=by
  refine Finset.disjoint_left.mpr ?_;intro x h hx;obtain ⟨i,_,hi⟩:=Finset.mem_map.mp h;exact (f x hx).1 i hi
 have credit (x:L) (hx:x∈a):4<= H.rootMultiplicity x:=by
  obtain ⟨away,ax,cx⟩:=f x hx;have g: ∀ i,ufu i≠x:=away;have e:=uAnc D p o x
  rw[u5P x away,ite_eq_right (u5y g D 0),
    ite_eq_right (u5y g D 1),mul_zero,add_zero,add_zero,add_zero] at e
  have u:=u1L S c R T j 0 x;dsimp only at u;have l:=uABS S c 0 x 0 0 (by simp) (by simp)
  simp only[mul_zero,add_zero] at l;have an:=(Polynomial.map_ne_zero_iff ι.injective).mpr D.ucc
  have n:=(Polynomial.map_ne_zero_iff ι.injective).mpr
   (uoi S c 0).2.2.2.1
  have ap:=(rootMultiplicity_pos an).mpr (show ((D.gj 2).map ι).IsRoot x from ax)
  have q:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
   apply (rootMultiplicity_pos n).mpr;simpa [Polynomial.IsRoot] using cx
  have w:=u.2.1;omega
 refine ⟨?_,credit⟩;have k:=Finset.sum_le_sum credit;rw[Finset.sum_const,smul_eq_mul] at k;have d:=uj9 H (b ∪ a);rw[Finset.sum_union m] at d;unfold b at d;rw[Finset.sum_map] at d;omega
private lemma uAtH {F:Type*} [Field F] [CharP F 2](p:F[X])(x:F)(l:p≠0)(b:p.rootMultiplicity x%2=1):
  p.derivative≠0/\p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x;let a:=Polynomial.X-C x;obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd l x;have k:g.eval x≠0:=fun z=> gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro i;have d:=(CharP.cast_eq_zero_iff F 2 m).mp i;have t:=Nat.mod_eq_zero_of_dvd d;change m%2=1 at b;omega
 have mp:m-1+1=m:=by change m%2=1 at b;omega
 let H:=C (m:F)*g+a*g.derivative
 have f:H.eval x≠0:=by
  simpa [H,a,eval_add,eval_mul] using (mul_ne_zero mc k)
 have c:H≠0:=fun z=> f (by simp[z])
 have h:p.derivative=a^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow];change C (m:F)*a^(m-1)*g+a^m*g.derivative=_
  conv_lhs=> arg 2;arg 1;rw[<-mp,pow_succ]
  unfold H;ring
 have j:p.derivative≠0:=by
  rw[h];exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) c
 refine ⟨j,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) c),
  rootMultiplicity_eq_zero f]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m;rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
private lemma uA93 {D:ubN}(S:ubh D)(a:D.gj 1=0)(cap: ∀ i,D.k i<=3)(R T:E)(n:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]}(w:H≠0)(v:uog D=uof D*H)(i:I)(f:D.k i=1):H.rootMultiplicity (ufu i)≠1:=by
 intro r
 have l: ∀ p:K[X],p≠0→p.map ι≠0:=
  fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have c:=u1L S a R T n (D.y i) (ufu i);dsimp only at c;have b:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i;rw[b,mul_one] at c;obtain ⟨hmod,hm_ge,h1,hform⟩:=c;have o:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have m:(X-C (ufu i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
  have d:=u2U D a i
  have t:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
   rw[<- map_pow];ring
  rw[t] at d;have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) d;rw[o]
  simpa only[Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have s:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
  l _ (uoi S a (D.y i)).2.2.2.1
 have x:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (ufu i):=
  (Polynomial.le_rootMultiplicity_iff s).mpr m
 have e:=mul_ne_zero w (ulM (ufV D 1));have h:=mul_ne_zero z43_mn e
 have q:(Ndom.map ι*(H*uhp (ufV D 1))).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul h,b,rootMultiplicity_mul e,uxS,f,r];decide
 have j:=(uAtH _ (ufu i) h (by rw[q])).2
 rw[q] at j;change (z43J D H).rootMultiplicity (ufu i)+1=3 at j;have g:=(uzj S a v).2 (ufu i);simp only[utL,f,one_ne_zero,↓reduceIte,b,mul_one,add_zero,z43W] at g;omega
private lemma uCc6 {F:Type*} [Field F] [CharP F 2] {J D:F[X]} {x:F}(c:J≠0)(g:D≠0)(f:4∣J.rootMultiplicity x)(a:hasseD 2 J D=0)(k:D.rootMultiplicity x=2):False:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have i:U.eval x≠0:=by
  intro h;apply (rootMultiplicity_le_iff c x _).mp le_rfl;rw[pow_succ];obtain ⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h);exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=f;let A:=(Polynomial.X-C x)^d
 have b:J=A^(2^2)*U:=by
  unfold A;rw[<-pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[b,n,zero_mul] at c;contradiction
 unfold hasseD at a
 rw[b,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),<-mul_add] at a
 have z:hasseD 2 D U=0:=by
  unfold hasseD;have e:=(mul_eq_zero.mp a).resolve_left an;linear_combination e
 have j:4∣D.rootMultiplicity x:=u7w x D U g i 1 (by omega) z
 omega
private lemma uA92 {D:ubN}(S:ubh D)(a:D.gj 1=0)(R T:E)(e:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]}(l:H≠0)(j:uog D=uof D*H)(m:hasseD 2 (z43J D H) (H*uhp (ufV D 1)).derivative=0)(i:I)(d:D.k i=1):H.rootMultiplicity (ufu i)≠2:=by
 intro h;have n:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i;have b:=mul_ne_zero l (ulM (ufV D 1))
 have f:(H*uhp (ufV D 1)).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul b,h,uxS,d];decide
 obtain ⟨dn,t⟩:=uAtH _ (ufu i) b (by rw[f])
 obtain ⟨jn,g⟩:=uzj S a j;have u:=g (ufu i);have c:=(u1L S a R T e (D.y i) (ufu i)).1;simp only[utL,d,one_ne_zero,↓reduceIte,n,mul_one,add_zero,z43W] at u c;exact uCc6 (x:=ufu i) jn dn (by omega) m (by omega)
lemma uAt3 {D:ubN}(S:ubh D)(n:D.gj 1=0)(cap: ∀ i,D.k i<=3)(R T:E)(m:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]}(q:H≠0)(p:uog D=uof D*H)(k:ℕ)(r:k<=3)(s:k=3->hasseD 2 (z43J D H) (H*uhp (ufV D 1)).derivative=0)(o:ℕ)(d:(∑ i,H.rootMultiplicity (ufu i))+4*o<= H.natDegree):
  let exc:=(Finset.univ.filter fun i:I=> D.k i=2 /\
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map ufu
  k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*o <=
   k*((ufV D 1).filter fun x=> H.rootMultiplicity x=0).card+H.natDegree:=by
 intro exc;let a:=(ufV D 1).filter fun x=> H.rootMultiplicity x=0
 let c (i:I):=(if D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 then
   H.rootMultiplicity (ufu i) else 0)+(if 3<= D.k i then 16 else 0)
 have pt: ∀ i∈(Finset.univ:Finset I),
   k*(if D.k i=1 then 1 else 0)+c i <=
   k*(if ufu i∈a then 1 else 0)+H.rootMultiplicity (ufu i):=by
  intro i _;have l:=(uACm S n cap R T m i).1;have j:=uACl D q p i
  by_cases b:D.k i=1
  .have z:c i=0:=by simp[c,b]
   have no:=uA93 S n cap R T m q p i b;have v (h3:k=3):=uA92 S n R T m q p (s h3) i b;simp only[a,Finset.mem_filter,utL,b,true_and,z,↓reduceIte]
   by_cases e:H.rootMultiplicity (ufu i) = 0
   . rw[if_pos e];clear*-;omega
   . rw[if_neg e,mul_one,mul_zero,zero_add,add_zero]
     by_cases h3:k = 3
     . have t:=v h3;clear*-r h3 no t e;omega
     . clear*-r h3 no e;omega
  .rw[ite_eq_right b,mul_zero,zero_add]
   unfold c u1M at *
   by_cases g:ufu i ∈ a
   . rw[if_pos g,mul_one];clear*-l j b;split_ifs at l j ⊢ <;> omega
   . rw[if_neg g,mul_zero,zero_add];clear*-l j b;split_ifs at l j ⊢ <;> omega
 have y: ∑ i,c i=(∑ x∈exc,H.rootMultiplicity x)+16*D.n3:=by
  unfold c exc ubN.n3
  rw[Finset.sum_add_distrib,Finset.sum_map,<- Finset.sum_filter,<- Finset.sum_filter,
   Finset.sum_const,smul_eq_mul]
  ring
 have h:=Finset.sum_le_sum pt;rw[Finset.sum_add_distrib,y,Finset.sum_add_distrib,<- Finset.mul_sum,<- Finset.mul_sum] at h
 have g: ∑ i,(if ufu i∈a then (1:ℕ) else 0)<= a.card:=by
  have f: ∑ x∈Finset.univ.map ufu,(if x∈a then (1:ℕ) else 0)<= a.card:=by
   rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one];exact Finset.card_le_card fun _ h=> (Finset.mem_filter.mp h).2
  simpa only[Finset.sum_map] using f
 have w: ∑ i,(if D.k i=1 then (1:ℕ) else 0)=D.n1:=by
  unfold ubN.n1;rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 change k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*o<=k*a.card+_;rw[w] at h;have cut:=Nat.mul_le_mul_left k g;omega
end
section
lemma uAXS:Ndom.map ι =
  linear (ι.comp (algebraMap BF64 K)) low6+(linear (ι.comp (algebraMap BF64 K)) high6)^(2^8):=by
 have map (xs:List BF64):(linear (algebraMap BF64 K) xs).map ι =
    linear (ι.comp (algebraMap BF64 K)) xs:=by
  have e:(mapRingHom ι).comp (C.comp (algebraMap BF64 K)) =
    C.comp (ι.comp (algebraMap BF64 K)):=by ext;simp
  unfold linear;have h:=leval_map (C.comp (algebraMap BF64 K)) (mapRingHom ι) xs (Polynomial.X:K[X]);rw[e] at h;simpa using h
 rw[split6,Polynomial.map_add,Polynomial.map_pow,map,map]
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
