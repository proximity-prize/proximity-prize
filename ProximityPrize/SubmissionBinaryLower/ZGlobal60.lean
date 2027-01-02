import ProximityPrize.SubmissionBinaryLower.Narrow62Eight
import ProximityPrize.SubmissionBinaryLower.NarrowShift62
import ProximityPrize.SubmissionBinaryLower.CompanionNs73
set_option Elab.async false
set_option linter.all false
section UnitNarrow62LowSlope
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.DE.ML
open Polynomial Fq
variable {F:Type} [Field F] [CharP F 2]
private lemma nWP:
  Gg ahb 0+afc*Gg afI 0 =
  (bBy+aXq*buC)*Gg Ih 0:=by
 simp only[<- Ts.aqJ];decide+kernel
private lemma nRt:Gg apW 0=buC*Gg Ih 0:=by
 simp only[<- Ts.aqJ];decide+kernel
lemma fxT(η:BF64 →+* F)(g:F[X])(dg:g.natDegree=0)
    (c:C (η bBy)-(C (η aXq)+g)*C (η buC)≠0):
    (linear η ahb+C (η afc)*linear η afI+g*linear η apW).derivative≠0:=by
  intro a
  have e:=congrArg (fun p:F[X]=>p.coeff 0) a
  rw[eq_C_of_natDegree_eq_zero dg] at c e
  rw[CharTwo.sub_eq_add,<- map_add,<- map_mul,<- map_add] at c
  have b:η bBy+(η aXq+g.coeff 0)*η buC≠0:=
    fun h=>c (by rw[h,map_zero])
  have first (xs:List BF64):(linear η xs).coeff 1=η (Gg xs 0):=
    uek η xs 0
  rw[coeff_derivative,coeff_zero] at e
  simp only[Nat.cast_zero,zero_add,one_mul,mul_one,coeff_add,coeff_C_mul,first] at e
  have d:=congrArg η nWP
  simp only[map_add,map_mul] at d
  rw[d,nRt,map_mul] at e
  exact mul_ne_zero b ((map_ne_zero η).mpr (by decide+kernel:Gg Ih 0≠0))
    (by linear_combination e)
end ProximityPrize.SubmissionBinaryLower.DE.ML
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.DE.ML
open Polynomial Fq
variable {F:Type} [Field F] [CharP F 2]
private lemma ntl:
  (bBy-aXq*buC)*Gg apW 6≠buC*Gg (sq afI) 6:=by
 rw[CharTwo.sub_eq_add]
 decide+kernel
lemma l14(η:BF64 →+* F)(P Q:F[X])(c:P.natDegree=0)(g:Q.natDegree=0)
    (U:F[X])(j:linear η ahb+C (η afc)*linear η afI +
      P*linear η apW+Q+U^2=0):
    C (η aXq)+P≠0/\0<(linear η afI+U).natDegree:=by
  have k:(U^2).derivative=0:=by
    rw[pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
  have h:=congrArg derivative j
  rw[derivative_add,k,add_zero,derivative_add,eq_C_of_natDegree_eq_zero g,
    derivative_C,add_zero,map_zero] at h
  have a:C (η bBy)=(C (η aXq)+P)*C (η buC):=by
    by_contra e
    exact fxT η P c (sub_ne_zero.mpr e) h
  constructor
  · intro zero
    rw[zero,zero_mul] at a
    exact C_ne_zero.mpr ((map_ne_zero η).mpr (by decide+kernel:bBy≠0)) a
  rw[eq_C_of_natDegree_eq_zero c,<- map_add,<- map_mul] at a
  have b:=C_injective a
  by_contra l
  have d:((linear η afI+U)^2).coeff (2^6)=0:=
    coeff_eq_zero_of_natDegree_lt (by rw[natDegree_pow];omega)
  have n:U^2=linear η ahb+C (η afc)*linear η afI +
      P*linear η apW+Q:=by
    apply sub_eq_zero.mp
    rw[CharTwo.sub_eq_add,add_comm,j]
  have p:(linear η afI)^2=linear η (sq afI):=
    (Fq.lsq (C.comp η) afI Polynomial.X).symm
  have q:(linear η ahb).coeff (2^6)=0:=
    coeff_eq_zero_of_natDegree_lt ((ujC η ahb 4 (by decide)).trans_lt (by decide))
  have o:(linear η afI).coeff (2^6)=0:=
    coeff_eq_zero_of_natDegree_lt ((ujC η afI 5 (by decide)).trans_lt (by decide))
  have m:Q.coeff (2^6)=0:=coeff_eq_zero_of_natDegree_lt (by rw[g];decide)
  rw[add_pow_char _ _ 2,p,n,eq_C_of_natDegree_eq_zero c] at d
  simp only[coeff_add,coeff_C_mul,q,o,m,mul_zero,zero_add,add_zero,uek] at d
  have f:η (Gg (sq afI) 6)=P.coeff 0*η (Gg apW 6):=by
    apply sub_eq_zero.mp
    rw[CharTwo.sub_eq_add]
    exact d
  apply ntl
  apply η.injective
  rw[map_mul,map_sub,map_mul,map_mul,f,b]
  ring
end ProximityPrize.SubmissionBinaryLower.DE.ML
end UnitNarrow62LowSlope
section UnitNarrow62Tall
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.DE.ML
open Polynomial Fq
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
noncomputable section
private lemma bvf{a b:F[X]}(u:Mg a)(v:Mg b):Mg (a+b):=
 u2Q u v
private lemma aPI{a b:F[X]}(u:Mg a)(v:Mg b):Mg (a*b):=
 ajX u v
private lemma fzD{a b:F[X]}(u:Mg a)(v:Mg b):Mg (a-b):=by
 rw[sub_eq_add_neg,CharTwo.neg_eq]
 exact bvf u v
private def Free(p q r s u v w z:F[X]):Prop:=
 ∀ ⦃a b c d e f g h:F[X]⦄,
 Mg a->Mg b->Mg c->Mg d->Mg e->Mg f->Mg g->Mg h ->
 a*p+b*q+c*r+d*s+e*u+f*v+g*w+h*z=0 ->
 a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0
private lemma nvQ{p q r s u v w z:F[X]}{k t:ℕ}
 (pn:p≠0)(R:p.natDegree=k)(M:q.natDegree=k+128)
 (N:r.natDegree=k+64)(ds:s.natDegree=k+t)
 (du:u.natDegree=k+192)(O:v.natDegree=k+128+t)
 (P:w.natDegree=k+64+t)(Q:z.natDegree=k+192+t)
 (tp:0<t)(tl:t<64):Free p q r s u v w z:=by
 intro a b c d e f g h pa pb pc pd pe pf pg ph U
 obtain⟨a,rfl⟩ := pa
 obtain⟨b,rfl⟩ := pb
 obtain⟨c,rfl⟩ := pc
 obtain⟨d,rfl⟩ := pd
 obtain⟨e,rfl⟩ := pe
 obtain⟨f,rfl⟩ := pf
 obtain⟨g,rfl⟩ := pg
 obtain⟨h,rfl⟩ := ph
 let m:=if t=1 then 2 else 1
 have mm:m≠t/\0<m/\m<64:=by unfold m;split<;>omega
 have o {A:F[X]}{n:ℕ}(bd:A.natDegree=n)(pos:0<n):A≠0:=by
  intro x;rw[x,natDegree_zero] at bd;omega
 have J:Function.Injective (fun j:Fin 9 =>
  ![p.natDegree,q.natDegree,r.natDegree,s.natDegree,u.natDegree,v.natDegree,w.natDegree,z.natDegree,
    ((Polynomial.X:F[X])^(k+m)).natDegree] j%256):=by
   rw[R,M,N,ds,du,O,P,Q,natDegree_X_pow]
   let T:Fin 9->ℕ:= ![0,128,64,t,192,128+t,64+t,192+t,m]
   have W:Function.Injective T:=by
    clear*-tp tl mm
    let q:Fin 9->ℕ:= ![0,2,1,0,3,2,1,3,0]
    let r:Fin 9->ℕ:= ![0,0,0,t,0,t,t,t,m]
    let g:Fin 9->Fin 3:= ![0,0,0,1,0,1,1,1,2]
    have C: ∀ a:Fin 9,T a=64*q a+r a/\r a < 64:=by
     intro a;fin_cases a<;>dsimp[T,q,r]<;>omega
    have B: ∀ a:Fin 9,r a=match g a with | 0=>0 | 1=>t | 2=>m:=by
     intro a;fin_cases a<;>rfl
    have G: ∀ a b:Fin 3,(match a with | 0=>0 | 1=>t | 2=>m)=(match b with | 0=>0 | 1=>t | 2=>m)->a=b:=by
     intro a b D;fin_cases a<;>fin_cases b<;>dsimp at D<;>first | rfl | omega
    have l:Function.Injective (fun a:Fin 9=>(g a,q a)):=by decide
    intro x y h
    have hx:=C x;have hy:=C y
    have V:q x=q y:=by omega
    have H:r x=r y:=by omega
    exact l (Prod.ext (G (g x) (g y) (by rw[<- B x, <- B y,H])) V)
   have bd (x:Fin 9):T x < 256:=by fin_cases x<;>simp[T]<;>omega
   have S: ![k,k+128,k+64,k+t,k+192,k+128+t,k+64+t,k+192+t,k+m]=
    fun j=>k+T j:=by funext j;fin_cases j<;>simp[T,add_assoc]
   intro i j h
   rw[S] at h
   change (k+T i)%256=(k+T j)%256 at h
   have:=bd i
   have:=bd j
   apply W
   omega
 obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ :=
  gab a b c d e f g h 0 p q r s u v w z _ ⟨pn,o M (by omega),o N (by omega),o ds (by omega),
    o du (by omega),o O (by omega),o P (by omega),o Q (by omega),pow_ne_zero _ X_ne_zero⟩
    J (by simp[U])
 simp
private lemma nwZ{A M E L T a D j:F[X]}{v:ℕ}(l:E≠0)
 (s:L.natDegree=128)(dt:T.natDegree=64)
 (q:A.natDegree=E.natDegree+64)(r:M.natDegree=2*E.natDegree+v)
 (g:a.natDegree=0)(f:D.natDegree=0)(z:j.natDegree=0)
 (R:0<v)(Q:v<64):
 Free (E^3) (L*E^3) (A*E^2) (M*E)
  (L*A*E^2+a*T*E^3) (L*M*E+D*T*E^3) (A*M-a*D*T*E^3)
  (L*(A*M)+a*T*M*E+D*T*A*E^2+a*D*L*T*E^3-a*D*j*T*E^3):=by
 have p {B:F[X]}{n:ℕ}(bd:B.natDegree=n)(pos:0<n):B≠0:=by
  intro x;rw[x,natDegree_zero] at bd;omega
 have d:=p s (by decide)
 have e:=p q (by omega)
 have h:=p r (by omega)
 have w:=pow_ne_zero 2 l
 have y:=pow_ne_zero 3 l
 have C:=natDegree_pow E 2
 have c:=natDegree_pow E 3
 have W:=natDegree_mul e h
 have o:=mul_ne_zero e h
 have i:=natDegree_mul d y
 have r2:=natDegree_mul e w
 have r3:=natDegree_mul h l
 have G:=natDegree_mul (mul_ne_zero d e) w
 have H:=natDegree_mul (mul_ne_zero d h) l
 have r7:=natDegree_mul d o
 rw[natDegree_mul d e] at G
 rw[natDegree_mul d h] at H
 have b {u x:F[X]}{n m:ℕ}(hu:u.natDegree<=n)(hx:x.natDegree<=m):
   (u*x).natDegree<=n+m:=natDegree_mul_le.trans (Nat.add_le_add hu hx)
 have t4:=b (b g.le dt.le) c.le
 have t5:=b (b f.le dt.le) c.le
 have t6:=b (b (b g.le f.le) dt.le) c.le
 have J:=b (b (b g.le dt.le) r.le) (le_refl E.natDegree)
 have N:=b (b (b f.le dt.le) q.le) C.le
 have O:=b (b (b (b g.le f.le) s.le) dt.le) c.le
 have P:=b (b (b (b g.le f.le) z.le) dt.le) c.le
 refine nvQ (k:=3*E.natDegree) (t:=v) y c ?_ ?_ ?_ ?_ ?_ ?_ ?_ R Q
 ·omega
 ·omega
 ·omega
 ·rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 ·rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 ·rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
 have S:=natDegree_add_eq_left_of_natDegree_lt (show (a*T*M*E).natDegree < (L*(A*M)).natDegree by omega)
 have U:=natDegree_add_eq_left_of_natDegree_lt
    (show (D*T*A*E^2).natDegree < (L*(A*M)+a*T*M*E).natDegree by omega)
 have V:=natDegree_add_eq_left_of_natDegree_lt
    (show (a*D*L*T*E^3).natDegree < (L*(A*M)+a*T*M*E+D*T*A*E^2).natDegree by omega)
 rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)]
 omega
private def niR(E L P Q:F[X]):Prop:=
 ∀ ⦃x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃:F[X]⦄,
  Mg x₀->Mg x₁->Mg x₂->Mg x₃ ->
  Mg y₀->Mg y₁->Mg y₂->Mg y₃ ->
  (x₀+y₀*L)*E^3+(x₁+y₁*L)*P*E^2+(x₂+y₂*L)*Q*E+(x₃+y₃*L)*P*Q=0 ->
  x₀=0/\x₁=0/\x₂=0/\x₃=0/\y₀=0/\y₁=0/\y₂=0/\y₃=0
private lemma nUg{A M E L T a D j k:F[X]}{v:ℕ}(V:E≠0)
 (U:L.natDegree=128)(dt:T.natDegree=64)
 (O:A.natDegree=E.natDegree+64)(Q:M.natDegree=2*E.natDegree+v)
 (R:a.natDegree=0)(P:D.natDegree=0)(S:j.natDegree=0)
 (vp:0<v)(vl:v<64)(n:Mg a)(m:Mg D)(t:Mg j)(u:Mg k)
 (i:L^2=T+j*L+k):niR E L (A+a*L*E) (M+D*L*E^2):=by
 intro G H J q N r s h o d e c p f g b W
 have l:=nwZ V U dt O Q R P S vp vl
 have B:=aPI n b
 have C:=aPI m b
 have x:=aPI n m
 have z:=bvf (bvf (bvf (aPI n f) (aPI m g)) (aPI x c))
    (aPI (aPI x t) b)
 have w:=bvf (bvf (bvf (aPI n d) (aPI m e)) p) (aPI (aPI x u) b)
 have y:=l (bvf o (aPI z u)) (bvf w (aPI z t))
  (bvf d (aPI C u)) (bvf e (aPI B u))
  (bvf (bvf f (aPI m c)) (aPI C t))
  (bvf (bvf g (aPI n c)) (aPI B t))
  c b (by
   linear_combination W -
    ((a*r+D*s+a*D*q+a*D*j*h)*E^3 +
    h*(a*M*E+D*A*E^2+a*D*L*E^3))*i)
 obtain⟨z0,z1,z2,z3,z4,z5,rfl,rfl⟩ := y
 simp only[mul_zero,zero_mul,add_zero] at z2 z3 z4 z5
 simp only[z2,z3,z4,z5,mul_zero,zero_mul,add_zero,zero_add] at z0 z1
 exact⟨z0,z2,z3,rfl,z1,z4,z5,rfl⟩
private lemma nWC{E L P Q R b c g u:F[X]}
 (i:niR E L P Q)(U:b≠0)(t:Mg b)(A:Mg c)
 (N:Mg g)(pu:Mg u)
 (V:P=R-c*E)(W:Q=b*R^2-g*R*E+(g*c-b*u)*E^2):
 uvA.u56 E R L:=by
 intro h j B C k l D G he
 let v:=h^256
 let w:=j^256
 let e:=B^256
 let a:=C^256
 let y:=k^256
 let z:=l^256
 let f:=D^256
 let d:=G^256
 have S:(v+y*L)*E^3+(w+z*L)*R*E^2+(e+f*L)*R^2*E+(a+d*L)*R^3=0:=by
  unfold v w e a y z f d
  linear_combination he
 clear he
 have q (x:F[X]):Mg (x^256):=⟨_,rfl⟩
 have M:=fzD (aPI N A) (aPI t pu)
 have gb:=bvf N (aPI A t)
 have ms:=bvf M (aPI A N)
 have T:=aPI t t
 have n:Mg (b*a):=aPI t (q _)
 have m:Mg (b*e+(g+c*b)*a):=bvf (aPI t (q _)) (aPI gb (q _))
 have r:=fzD (bvf (aPI T (q j)) (aPI N m)) (aPI ms n)
 have H:=bvf (fzD (bvf (aPI T (q h)) (aPI A r)) (aPI M m))
     (aPI (aPI A M) n)
 have p:Mg (b*d):=aPI t (q _)
 have o:Mg (b*f+(g+c*b)*d):=bvf (aPI t (q _)) (aPI gb (q _))
 have s:=fzD (bvf (aPI T (q l)) (aPI N o)) (aPI ms p)
 have J:=bvf (fzD (bvf (aPI T (q k)) (aPI A s)) (aPI M o))
     (aPI (aPI A M) p)
 have O:=i H r m n J s o p (by
  rw[V,W]
  change (h^256+k^256*L)*E^3+(j^256+l^256*L)*R*E^2+
    (e+f*L)*R^2*E+(a+d*L)*R^3=0 at S
  linear_combination b*b*S)
 obtain⟨A0,A1,A2,A3,B0,B1,B2,B3⟩ := O
 simp only[e,a,f,d,U,mul_eq_zero,or_false,false_or,pow_eq_zero_iff (by decide:256≠0)] at A3 B3
 simp only[e,a,f,d,A3,B3,zero_pow (by decide:256≠0),mul_zero,add_zero,U,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide:256≠0)] at A2 B2
 simp only[e,a,f,d,A2,A3,B2,B3,zero_pow (by decide:256≠0),mul_zero,add_zero,sub_zero,U,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide:256≠0)] at A1 B1
 simp only[e,a,f,d,A1,A2,A3,B1,B2,B3,zero_pow (by decide:256≠0),mul_zero,add_zero,sub_zero,U,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide:256≠0)] at A0 B0
 exact⟨A0,A1,A2,A3,B0,B1,B2,B3⟩
lemma ejq{E L T R V W a b c d g h u j k:F[X]}{v:ℕ}
 (m:E≠0)(Q:L.natDegree=128)(dt:T.natDegree=64)
 (S:V.natDegree=E.natDegree+v)(dw:W.natDegree<=2*E.natDegree)
 (vp:0<v)(vl:v<64)(l:b≠0)(r:b*h-g≠0)
 (s:a.natDegree=0)(db:b.natDegree=0)(N:d.natDegree=0)(dg:g.natDegree=0)
 (O:h.natDegree=0)(P:j.natDegree=0)
 (w:Mg a)(x:Mg b)(pj:Mg j)(pk:Mg k)
 (pc:Mg c)(pd:Mg d)(y:Mg g)(ph:Mg h)(pu:Mg u)
 (U:L^2=T+j*L+k)
 (B:R=V+(a*L+b*T+c)*E)
 (o:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2):
 uvA.u56 E R L:=by
 let A:=V+b*T*E
 let M:=(b*h-g)*V*E+b*W
 let D:=b*d-g*a
 have n {p q:F[X]}(dp:p.natDegree=0)(dq:q.natDegree=0):(p*q).natDegree=0:=
    Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
 have f {p q:F[X]}(dp:p.natDegree=0)(dq:q.natDegree=0):(p-q).natDegree=0:=
    Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
 have i:D.natDegree=0:=f (n db N) (n dg s)
 have C:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have G:V≠0:=by intro z;rw[z,natDegree_zero] at S;omega
 have H:A.natDegree=E.natDegree+64:=by
  have t:=natDegree_mul (mul_ne_zero l C) m
  rw[natDegree_mul l C] at t
  unfold A
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega)]
  omega
 have J:M.natDegree=2*E.natDegree+v:=by
  have t:=natDegree_mul (mul_ne_zero r G) m
  rw[natDegree_mul r G,f (n db O) dg] at t
  have u:=natDegree_mul_le (p:=b) (q:=W)
  unfold M
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega
 have e:=nUg m Q dt H J s i P vp vl w
   (fzD (aPI x pd) (aPI y w)) pj pk U
 apply nWC e l x pc y pu
 · unfold A
   rw[B]
   ring
 · unfold M D
   rw[o,B]
   ring
end
end ProximityPrize.SubmissionBinaryLower.DE.ML
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
namespace ProximityPrize.SubmissionBinaryLower.DE.ML
open Polynomial Fq uoI
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
noncomputable section
private lemma a9s(A B:F[X])(c:0<B.natDegree):
    ∃ K:F[X],K.natDegree=0/\(A-K*B).natDegree<=A.natDegree/\(A-K*B).natDegree≠B.natDegree /\
       ((A-K*B)=A\/(A-K*B).natDegree<B.natDegree):=by
  by_cases a:A.natDegree=B.natDegree
  · let K:=C (A.leadingCoeff/B.leadingCoeff)
    have b:B≠0:=by intro e;rw[e,natDegree_zero] at c;omega
    have r:(A-K*B).coeff B.natDegree=0:=by
      unfold K
      rw[coeff_sub,coeff_C_mul,<-a,coeff_natDegree,a,coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),sub_self]
    have l:(A-K*B).natDegree<=A.natDegree:=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans a.ge))
    have n:(A-K*B).natDegree≠B.natDegree:=by
      intro h
      rw[<-h,coeff_natDegree,leadingCoeff_eq_zero] at r
      rw[r,natDegree_zero] at h
      omega
    exact⟨K,natDegree_C _,l,n,.inr (by omega)⟩
  exact⟨0,by simp,by simp,by simpa using a,Or.inl (by simp)⟩
private lemma niW(A B D:F[X])(a:0<B.natDegree)(b:0<D.natDegree)
  (h:D.natDegree<B.natDegree):
  ∃ K J:F[X],K.natDegree=0/\J.natDegree=0/\(A-K*B-J*D).natDegree<=A.natDegree /\
   (A-K*B-J*D).natDegree≠B.natDegree/\(A-K*B-J*D).natDegree≠D.natDegree:=by
 obtain⟨K,k,kl,kn,_⟩:=a9s A B a
 obtain⟨J,j,jl,jn,t⟩:=a9s (A-K*B) D b
 refine⟨K,J,k,j,jl.trans kl,?_,jn⟩
 rcases t with t | t
 ·rw[t];exact kn
 omega
lemma bEQ(A B D:F[X])(a:0<B.natDegree)(c:0<D.natDegree)
  (h:D.natDegree≠B.natDegree):
  ∃ K J:F[X],K.natDegree=0/\J.natDegree=0/\(A-K*B-J*D).natDegree<=A.natDegree /\
   (A-K*B-J*D).natDegree≠B.natDegree/\(A-K*B-J*D).natDegree≠D.natDegree:=by
 rcases lt_or_gt_of_ne h with f|e
 ·exact niW A B D a c f
 obtain⟨J,K,j,k,t,b,d⟩:=niW A D B c a e
 refine⟨K,J,k,j,?_⟩
 rw[sub_right_comm]
 exact⟨t,d,b⟩
lemma u6g[IsAlgClosed F]{A:F[X]}(d:A.natDegree=0):Mg A:=by
 rw[eq_C_of_natDegree_eq_zero d]
 obtain⟨q,e⟩ := IsAlgClosed.exists_pow_nat_eq (A.coeff 0) (n:=256) (by decide)
 exact⟨C q,by rw[<-map_pow,e]⟩
private lemma nab(η:BF64 →+* F){e p K A B J:F[X]}
  (r:0<e.natDegree)(h:IsCoprime p e)
  (k:K.natDegree=0)(a:A.natDegree=0)(b:B.natDegree=0)(j:J.natDegree=0)
  (V W:F[X])(v:V=e*linear η afI+p-K*e)
  (w:W=e^2*linear η ahb+p^2-C (η afc)*p*e-A*(linear η apW*e^2)-B*(V*e)-J*e^2)
  (c:W.natDegree<e.natDegree):
  C (η afc)+B=0/\C (η aXq)+A≠0/\e.natDegree<V.natDegree:=by
 obtain⟨U,R,rl,eq⟩:=brf e p r
 have m:e≠0:=by intro z;rw[z,natDegree_zero] at r;omega
 have y:R≠0:=by
  intro z
  have N:e∣p:=⟨U,by rw[<-eq,z,zero_add]⟩
  have o:=h.isUnit_of_dvd' N (dvd_refl e)
  have:=natDegree_eq_zero_of_isUnit o
  omega
 let H:=C (η afc)+B
 let P:=linear η ahb+U^2-C (η afc)*U-A*linear η apW-B*(linear η afI+U-K)-J
 have x:W=e^2*P+(R^2-H*R*e):=by
  rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
 have D:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
 have i:(R^2-H*R*e).natDegree<2*e.natDegree:=by
  have T:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  rw[natDegree_pow]
  omega
 have g:P=0:=by
  by_contra M
  have d:=natDegree_mul (pow_ne_zero 2 m) M
  rw[natDegree_pow] at d
  rw[x,natDegree_add_eq_left_of_natDegree_lt (by omega)] at c
  omega
 have u:H=0:=by
  by_contra s
  have d:=natDegree_mul (mul_ne_zero s y) m
  rw[natDegree_mul s y,D] at d
  have:=natDegree_pow R 2
  rw[x,g,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at c
  omega
 have G:B=C (η afc):=by
  rw[eq_neg_of_add_eq_zero_right u,CharTwo.neg_eq]
 have q:linear η ahb+C (η afc)*linear η afI+A*linear η apW+(J+B*K)+U^2=0:=by
  unfold P at g
  rw[G] at g ⊢
  simp only[sub_eq_add_neg,CharTwo.neg_eq] at g
  linear_combination g-C (η afc)*U*CharTwo.two_eq_zero (R:=F[X])
 have f:(J+B*K).natDegree=0:=Nat.eq_zero_of_le_zero
  ((natDegree_add_le _ _).trans (max_le j.le (natDegree_mul_le.trans (by omega))))
 obtain⟨n,t⟩:=l14 η A (J+B*K) a f U q
 refine⟨u,n,?_⟩
 have l:0<(linear η afI+U-K).natDegree:=by
  rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact t
 have O:linear η afI+U-K≠0:=by intro z;rw[z,natDegree_zero] at l;omega
 have S:=natDegree_mul m O
 have Q:V=e*(linear η afI+U-K)+R:=by
  rw[v,<-eq];ring
 rw[Q,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
private lemma hWA(η:BF64 →+* F)(A:F[X])(d:A.natDegree=0):
    let P:=(linear η afI)^2-A*linear η apW
    P.natDegree<=32\/64<=P.natDegree:=by
  intro P
  by_cases h:P.natDegree<=32
  ·exact Or.inl h
  right
  have e:P≠0:=by intro c;rw[c,natDegree_zero] at h;omega
  have k:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr e
  have f:(linear η afI)^2=linear η (Fq.sq afI):=by
    unfold linear;rw[lsq]
  have s:aa5 P:=by
    intro n b a
    unfold P at a
    rw[f,coeff_sub,eq_C_of_natDegree_eq_zero d,coeff_C_mul] at a
    by_cases x:(linear η (Fq.sq afI)).coeff n=0
    ·exact ueW η apW n b (by intro t;rw[x,t,mul_zero,sub_zero] at a;contradiction)
    exact ueW _ _ _ b x
  obtain⟨j,hj⟩:=s _ (by omega) k
  obtain l|l:=le_or_gt j 5
  · have:=Nat.pow_le_pow_right (by decide:0<2) l
    omega
  have:=Nat.pow_le_pow_right (by decide:0<2) (show 6<=j by omega)
  omega
private lemma ekU(η:BF64 →+* F){e p K A B J:F[X]}
    (h:e≠0)(l:p.natDegree=e.natDegree+32)
    (k:K.natDegree=0)(a:A.natDegree=0)(b:B.natDegree=0)(j:J.natDegree=0)
    (V W:F[X])(v:V=e*linear η afI+p-K*e)
    (w:W=e^2*linear η ahb+p^2-C (η afc)*p*e-A*(linear η apW*e^2)-B*(V*e)-J*e^2)
    (d:W.natDegree<2*e.natDegree+64)(q:V.natDegree<=e.natDegree):
    W.natDegree<=2*e.natDegree+32:=by
  let P:=(linear η afI)^2-A*linear η apW
  let R:=e^2*linear η ahb+(V+K*e)^2-C (η afc)*p*e-B*(V*e)-J*e^2
  have c:W=P*e^2+R:=by
    unfold P R
    rw[w,v,sub_add_cancel,add_pow_char _ _ 2]
    linear_combination -(linear η afI*e)^2*CharTwo.two_eq_zero (R:=F[X])
  have s:(linear η ahb).natDegree<=16:=ujC η ahb 4 (by decide)
  have r:=natDegree_pow e 2
  have f:(K*e).natDegree<=e.natDegree:=natDegree_mul_le.trans (by omega)
  have n:(V+K*e).natDegree<=e.natDegree:=(natDegree_add_le _ _).trans (max_le q f)
  have g:R.natDegree<=2*e.natDegree+32:=by
    unfold R
    refine(natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans (by omega)) ?_)) ?_)) ?_)) (natDegree_mul_le.trans (by omega)))
    ·rw[natDegree_pow];omega
    ·exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    ·exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega))
  rcases hWA η A a with x|x
  · change P.natDegree<=32 at x
    rw[c]
    exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) g)
  change 64<=P.natDegree at x
  have m:P≠0:=by intro t;rw[t,natDegree_zero] at x;omega
  have o:=natDegree_mul m (pow_ne_zero 2 h)
  rw[c,natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
  omega
lemma gch[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(w:e≠0)(l:IsCoprime p e)
    (lo:8192 < max (256*e.natDegree+128) (256*p.natDegree))
    (hi:e.natDegree<=31)(x:p.natDegree=e.natDegree+32):
    uvA.bhj e (e*linear η FY+p) (linear η Ih) \/
      (12288<=256*p.natDegree/\uvA.u56 e (e*linear η FY+p) (linear η Ih)):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=aWp η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η Ih
  let R:=e*linear η FY+p
  have U:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have i:0<e.natDegree:=by omega
  have wt:=pow_ne_zero 2 w
  have e2:=natDegree_pow e 2
  obtain⟨K,dK,dv,nv,_⟩:=a9s (e*V₀+p) e i
  let V:=e*V₀+p-K*e
  change V.natDegree≠e.natDegree at nv
  have wa:V.natDegree<=e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) x.le))
  have vn:V≠0:=by
    intro vz
    have S:e∣p:=⟨K-V₀,by unfold V at vz;linear_combination vz⟩
    have o:=l.isUnit_of_dvd' S (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit o
    omega
  have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt
  let f:=e^2*W₀+p^2-h*p*e
  have ds:f.natDegree<=2*e.natDegree+64:=by
    unfold f
    have:=natDegree_pow p 2
    apply(natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain⟨A,dA,la,na,_⟩:=a9s f (T*e^2) (by omega)
  have Q:(f-A*(T*e^2)).natDegree<2*e.natDegree+64:=by omega
  have wb:=natDegree_mul vn w
  obtain⟨B,J,dB,dJ,lw,ne,nu⟩:=bEQ (f-A*(T*e^2)) (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=f-A*(T*e^2)-B*(V*e)-J*e^2
  have nw:W.natDegree<2*e.natDegree+64:=lw.trans_lt Q
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have wn:W≠0:=by
    intro wz
    have S:e∣p^2:=⟨-e*W₀+h*p+A*T*e+B*V+J*e,by unfold W f at wz;linear_combination wz⟩
    have o:=l.pow_left (m:=2)
    have:=natDegree_eq_zero_of_isUnit (o.isUnit_of_dvd' S (dvd_refl e))
    omega
  have pv:V=e*linear η afI+p-K*e:=by rw[<-eV]
  have pw:W=e^2*linear η ahb+p^2-C (η afc)*p*e-A*(linear η apW*e^2)-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh,<-eT]
  have rv:R=V+(a*L+b*T+(c+K))*e:=by
    unfold V L R
    rw[rr]
    ring
  have O:R^2=W+(h+B)*(V*e)+(d*L+(g+A)*T+(u+J+h*K))*e^2:=by
    unfold W f V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have H:Mg (h+B):=u2Q ph (u6g dB)
  have G:Mg (g+A):=u2Q pg (u6g dA)
  have y:Mg (c+K):=u2Q pc (u6g dK)
  have M:Mg (u+J+h*K):=u2Q (u2Q pu (u6g dJ)) (ajX ph (u6g dK))
  have s:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have r:(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  by_cases P:2*e.natDegree<W.natDegree+32
  · left
    have lt:W.natDegree<V.natDegree+e.natDegree+64:=by
      by_cases q:V.natDegree<=e.natDegree
      ·have:=ekU η w x dK dA dB dJ V W pv pw nw q;omega
      omega
    exact fxJ w U dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) P
      (by omega) (by omega) (by omega) lt (by omega) (by omega) (by omega)
      an bn da db dd r s pa pb pj pk pm pn y pd G H M pt ll tt rv O
  right
  obtain⟨hz,gn,q⟩:=nab η i l dK dA dB dJ V W pv pw (by omega)
  rw[<-eh] at hz
  rw[<-eg] at gn
  have D:b*(h+B)-(g+A)≠0:=by rw[hz,mul_zero,zero_sub];exact neg_ne_zero.mpr gn
  refine⟨by omega,?_⟩
  exact ejq (v:=V.natDegree-e.natDegree) w U dt (V:=V) (W:=W) (by omega)
    (by omega) (by omega) (by omega) bn D da db dd r s dj pa pb pj pk y pd G H M ll rv O
lemma dta[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(c:e≠0)(a:IsCoprime p e)
  (d:8192 < max (256*e.natDegree+128) (256*p.natDegree))
  (_hi:max e.natDegree p.natDegree<=55)(b:p.natDegree=e.natDegree+32):
  uvA.bhj e (e*linear η FY+p) (linear η Ih) \/
   (12288<=256*p.natDegree/\uvA.u56 e (e*linear η FY+p) (linear η Ih)):=
 gch η c a d (by omega) b
lemma iIY[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(w:e≠0)(l:IsCoprime p e)
    (i:0 < e.natDegree)(hi:e.natDegree<=31)(x:p.natDegree=e.natDegree+32):
    uvA.cbj e (e*linear η FY+p) (linear η Ih) \/
      (12288<=256*p.natDegree/\uvA.u56 e (e*linear η FY+p) (linear η Ih)):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=aWp η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η Ih;let R:=e*linear η FY+p
  have U:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have wt:=pow_ne_zero 2 w
  have e2:=natDegree_pow e 2
  obtain⟨K,dK,dv,nv,_⟩ := a9s (e*V₀+p) e i
  let V:=e*V₀+p-K*e
  change V.natDegree≠e.natDegree at nv
  have wa:V.natDegree<=e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) x.le))
  have vn:V≠0:=by
    intro vz
    have S:e∣p:=⟨K-V₀,by unfold V at vz;linear_combination vz⟩
    have o:=l.isUnit_of_dvd' S (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit o
    omega
  have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt
  let f:=e^2*W₀+p^2-h*p*e
  have ds:f.natDegree<=2*e.natDegree+64:=by
    unfold f
    have:=natDegree_pow p 2
    apply(natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain⟨A,dA,la,na,_⟩ := a9s f (T*e^2) (by omega)
  have Q:(f-A*(T*e^2)).natDegree < 2*e.natDegree+64:=by omega
  have wb:=natDegree_mul vn w
  obtain⟨B,J,dB,dJ,lw,ne,nu⟩ := bEQ (f-A*(T*e^2)) (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=f-A*(T*e^2)-B*(V*e)-J*e^2
  have nw:W.natDegree < 2*e.natDegree+64:=lw.trans_lt Q
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have wn:W≠0:=by
    intro wz
    have S:e∣p^2:=⟨-e*W₀+h*p+A*T*e+B*V+J*e,by unfold W f at wz;linear_combination wz⟩
    have o:=l.pow_left (m:=2)
    have:=natDegree_eq_zero_of_isUnit (o.isUnit_of_dvd' S (dvd_refl e))
    omega
  have pv:V=e*linear η afI+p-K*e:=by rw[<- eV]
  have pw:W=e^2*linear η ahb+p^2-C (η afc)*p*e-A*(linear η apW*e^2)-B*(V*e)-J*e^2:=by
    rw[<- eW, <- eh, <- eT]
  have rv:R=V+(a*L+b*T+(c+K))*e:=by unfold V L R;rw[rr];ring
  have O:R^2=W+(h+B)*(V*e)+(d*L+(g+A)*T+(u+J+h*K))*e^2:=by
    unfold W f V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  have H:Mg (h+B):=u2Q ph (u6g dB)
  have G:Mg (g+A):=u2Q pg (u6g dA)
  have y:Mg (c+K):=u2Q pc (u6g dK)
  have M:Mg (u+J+h*K):=u2Q (u2Q pu (u6g dJ)) (ajX ph (u6g dK))
  have s:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have r:(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  by_cases P:2*e.natDegree < W.natDegree+32
  · left
    have lt:W.natDegree < V.natDegree+e.natDegree+64:=by
      by_cases q:V.natDegree<=e.natDegree
      ·have:=ekU η w x dK dA dB dJ V W pv pw nw q;omega
      ·omega
    exact cfe w U dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) P
      (by omega) (by omega) (by omega) lt (by omega) (by omega) (by omega)
      da db dd r s pa pb pj pk pm pn y pd G H M pt ll tt rv O
  · right
    obtain⟨hz,gn,q⟩ := nab η i l dK dA dB dJ V W pv pw (by omega)
    rw[<- eh] at hz;rw[<- eg] at gn
    have D:b*(h+B)-(g+A)≠0:=by rw[hz,mul_zero,zero_sub];exact neg_ne_zero.mpr gn
    refine⟨by omega, ?_⟩
    exact ejq (v:=V.natDegree-e.natDegree) w U dt (V:=V) (W:=W) (by omega)
      (by omega) (by omega) (by omega) bn D da db dd r s dj pa pb pj pk y pd G H M ll rv O
end
end ProximityPrize.SubmissionBinaryLower.DE.ML
end UnitNarrow62Tall
section UnitNarrow62Sixteen
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.DE.ML
open Polynomial Fq
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
noncomputable section
private def fzQ{K:Type} [Field K](h a b c d e f:K):=
 ((((a^2+h^2*b)^2+h^6*c)^2+h^14*d)^2+h^30*e)^2+h^62*f
private def dtL(i:ℕ):=
 aXp^2*Gg ahb i+aXp*(aXq+aXp*afc)*Gg afI i
private def m6j(i:ℕ):BF64:=
 Ts.apU (Ts.aNs aXp) (Gg ahb i) +
 Ts.apU (Ts.apU aXp (aXq+Ts.apU aXp afc)) (Gg afI i)
private lemma fyM(i:ℕ):m6j i=dtL i:=by
 simp only[m6j,dtL,Ts.aqJ,Ts.bGb]
private def m6o(h d e f g j k:BF64):BF64:=
 let l:=Ts.aNs h;let o:=Ts.aNs l;let p:=Ts.apU o l
 let q:=Ts.aNs o;let a:=Ts.apU q p;let b:=Ts.aNs q
 let c:=Ts.apU b a;let m:=Ts.aNs b;let n:=Ts.apU m c
 let r:=Ts.aNs d+Ts.apU l e
 let s:=Ts.aNs r+Ts.apU p f
 let t:=Ts.aNs s+Ts.apU a g
 let u:=Ts.aNs t+Ts.apU c j
 Ts.aNs u+Ts.apU n k
private lemma ntZ(h a b c d e f:BF64):
  m6o h a b c d e f=fzQ h a b c d e f:=by
 simp only[m6o,fzQ,Ts.aqJ,Ts.bGb, <- pow_mul, <- pow_add]
private lemma nRJ:
 fzQ aXq (dtL 0) (dtL 1) (dtL 2) (dtL 3) (dtL 4) (dtL 5)≠0:=by
 rw[<- ntZ, <- fyM 0, <- fyM 1, <- fyM 2, <- fyM 3, <- fyM 4, <- fyM 5]
 decide+kernel
private lemma nUD(h d a b c e:F):
 fzQ h (h*d) (d^2+h*a) (a^2+h*b) (b^2+h*c) (c^2+h*e) (e^2)=0:=by
 unfold fzQ
 have f:(h*d)^2+h^2*(d^2+h*a)=h^3*a:=by
  rw[mul_pow,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have g:(h^3*a)^2+h^6*(a^2+h*b)=h^7*b:=by
  rw[mul_pow,<-pow_mul,show 3*2=6 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have j:(h^7*b)^2+h^14*(b^2+h*c)=h^15*c:=by
  rw[mul_pow,<-pow_mul,show 7*2=14 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have k:(h^15*c)^2+h^30*(c^2+h*e)=h^31*e:=by
  rw[mul_pow,<-pow_mul,show 15*2=30 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 rw[f,g,j,k,mul_pow,<-pow_mul,show 31*2=62 by decide,CharTwo.add_self_eq_zero]
private lemma nUe(η:BF64 →+* F)(A:F[X])(e:A.natDegree<=16)
    {H:F[X]}(g:C (η aXp)*H=C (η aXq)):
 0 < (linear η ahb-(H-C (η afc))*linear η afI+A^2-H*A).natDegree:=by
 by_contra! h
 let a:=C (η aXp)*A
 have f:a.natDegree<=16:=(natDegree_C_mul_le _ _).trans e
 have k:=natDegree_mul_le (p:=(C (η aXp))^2)
   (q:=linear η ahb-(H-C (η afc))*linear η afI+A^2-H*A)
 rw[natDegree_pow,natDegree_C] at k
 have v:(C (η aXp))^2*(linear η ahb-(H-C (η afc))*linear η afI+A^2-H*A)=
    C (η (aXp^2))*linear η ahb+C (η (aXp*(aXq+aXp*afc)))*linear η afI+a^2+C (η aXq)*a:=by
   simp only[a,sub_eq_add_neg,CharTwo.neg_eq,map_pow,map_mul,map_add]
   rw[<-g]
   ring
 rw[v] at k
 have b (n:ℕ):η (dtL n)=(a^2).coeff (2^n)+η aXq*a.coeff (2^n):=by
  have c:=coeff_eq_zero_of_natDegree_lt (n:=2^n) (k.trans_lt (by have:=(show 0 < (2:ℕ)^n by positivity);omega))
  rw[coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,uek,uek] at c
  rw[dtL,map_add,map_mul,map_mul]
  rw[add_assoc] at c
  exact(eq_neg_of_add_eq_zero_left c).trans (CharTwo.neg_eq _)
 have d:=(map_ne_zero η).mpr nRJ
 simp only[fzQ,map_add,map_mul,map_pow,b,bWC] at d
 apply d
 norm_num[coeff_eq_zero_of_natDegree_lt (f.trans_lt (show 16<32 by decide))]
 exact nUD _ _ _ _ _ _
lemma hU5(η:BF64 →+* F){e p:F[X]}(f:0<e.natDegree)
    (k:p.natDegree<=e.natDegree+16){H:F[X]}(c:C (η aXp)*H=C (η aXq)):
 2*e.natDegree < (e^2*linear η ahb+p^2-C (η afc)*p*e-(H-C (η afc))*(e*linear η afI+p)*e).natDegree:=by
 obtain⟨A,B,bl,ef⟩ := brf e p f
 have b:e≠0:=by intro z;rw[z,natDegree_zero] at f;omega
 have j:=cNt A B e p _ b k bl.le ef
 have o:=nUe η A j c
 have l:linear η ahb-(H-C (η afc))*linear η afI+A^2-H*A≠0:=by
  intro z;rw[z,natDegree_zero] at o;omega
 have h:=natDegree_mul (pow_ne_zero 2 b) l
 rw[natDegree_pow] at h
 have g:η aXp≠0:=(map_ne_zero η).mpr (by decide+kernel)
 have d:=congrArg natDegree c
 rw[natDegree_C_mul g,natDegree_C] at d
 have t:(B^2-H*B*e).natDegree<=2*e.natDegree:=by
   apply(natDegree_sub_le _ _).trans
   rw[natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
 have a:e^2*linear η ahb+p^2-C (η afc)*p*e-(H-C (η afc))*(e*linear η afI+p)*e=
   e^2*(linear η ahb-(H-C (η afc))*linear η afI+A^2-H*A)+(B^2-H*B*e):=by
  rw[<- ef,add_pow_char _ _ 2];ring
 rw[a,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
end
end ProximityPrize.SubmissionBinaryLower.DE.ML
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
namespace ProximityPrize.SubmissionBinaryLower.DE.ML
open Polynomial Fq uoI
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
noncomputable section
private lemma ekh(η:BF64 →+* F){e p B J:F[X]}
  (l:0<e.natDegree)(f:IsCoprime p e)
  (b:B.natDegree=0)(j:J.natDegree=0)
  (V W:F[X])(v:V=e*linear η afI+p)
  (w:W=e^2*linear η ahb+p^2-C (η afc)*p*e-B*(V*e)-J*e^2):
  e.natDegree<=W.natDegree:=by
 by_contra! a
 obtain⟨U,R,rl,eq⟩:=brf e p l
 have k:e≠0:=by intro z;rw[z,natDegree_zero] at l;omega
 have o:R≠0:=by
  intro z
  have y:e∣p:=⟨U,by rw[<-eq,z,zero_add]⟩
  have g:=f.isUnit_of_dvd' y (dvd_refl e)
  have:=natDegree_eq_zero_of_isUnit g
  omega
 let H:=C (η afc)+B
 let P:=linear η ahb+U^2-C (η afc)*U-B*(linear η afI+U)-J
 have n:W=e^2*P+(R^2-H*R*e):=by
  rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
 have r:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
 have D:(R^2-H*R*e).natDegree<2*e.natDegree:=by
  have A:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  rw[natDegree_pow]
  omega
 have c:P=0:=by
  by_contra u
  have d:=natDegree_mul (pow_ne_zero 2 k) u
  rw[natDegree_pow] at d
  rw[n,natDegree_add_eq_left_of_natDegree_lt (by omega)] at a
  omega
 have x:H=0:=by
  by_contra m
  have d:=natDegree_mul (mul_ne_zero m o) k
  rw[natDegree_mul m o,r] at d
  have:=natDegree_pow R 2
  rw[n,c,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at a
  omega
 have t:B=C (η afc):=by
  rw[eq_neg_of_add_eq_zero_right x,CharTwo.neg_eq]
 have q:linear η ahb+C (η afc)*linear η afI+0*linear η apW+J+U^2=0:=by
  unfold P at c
  rw[t] at c
  simp only[sub_eq_add_neg,CharTwo.neg_eq] at c
  linear_combination c-C (η afc)*U*CharTwo.two_eq_zero (R:=F[X])
 have s:(U^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
 have h:=congrArg derivative q
 rw[derivative_add,s,add_zero,derivative_add,eq_C_of_natDegree_eq_zero j,
  derivative_C,add_zero,map_zero] at h
 apply fxT η 0 natDegree_zero _ h
 rw[add_zero,<-map_mul,<-map_mul,<-map_sub,<-map_sub]
 exact C_ne_zero.mpr ((map_ne_zero η).mpr (by rw[CharTwo.sub_eq_add];decide+kernel))
lemma gcg[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(q:e≠0)(x:IsCoprime p e)
    (lo:8192 < max (256*e.natDegree+128) (256*p.natDegree))
    (A:p.natDegree=e.natDegree+16):
    uvA.bhj e (e*linear η FY+p) (linear η Ih) \/
      (12288<=256*p.natDegree/\uvA.u56 e (e*linear η FY+p) (linear η Ih)):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=aWp η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η Ih
  let R:=e*linear η FY+p
  have H:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have P:0<e.natDegree:=by omega
  have wt:=pow_ne_zero 2 q
  have e2:=natDegree_pow e 2
  let V:=e*V₀+p
  have nz:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have M:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul q nz
    unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have i:V≠0:=by intro z;rw[z,natDegree_zero] at M;omega
  let f:=e^2*W₀+p^2-h*p*e
  have ds:f.natDegree<=2*e.natDegree+32:=by
    unfold f
    have:=natDegree_pow p 2
    apply(natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have wa:=natDegree_mul i q
  obtain⟨B,J,dB,dJ,lw,ne,nu⟩:=bEQ f (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=f-B*(V*e)-J*e^2
  have nw:W.natDegree<=2*e.natDegree+32:=lw.trans ds
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have Q:V=e*linear η afI+p:=by rw[<-eV]
  have S:W=e^2*linear η ahb+p^2-C (η afc)*p*e-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh]
  have G:=ekh η P x dB dJ V W Q S
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at G;omega
  have U:R=V+(a*L+b*T+c)*e:=by
    unfold V L R
    rw[rr]
    ring
  have v:R^2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W f V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have r:Mg (h+B):=u2Q ph (u6g dB)
  have s:Mg (u+J):=u2Q pu (u6g dJ)
  have o:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases w:2*e.natDegree<W.natDegree+32
  · left
    exact fxJ q H dt (V:=V) (W:=W) rfl rfl dn i wn (by omega) (by omega) w
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      an bn da db dd dg o pa pb pj pk pm pn pc pd pg r s pt ll tt U v
  right
  have D:b*(h+B)-g≠0:=by
    intro z
    have O:=sub_eq_zero.mp z
    rw[eb,eg] at O
    have l:=hU5 η P A.le O
    have y:e^2*linear η ahb+p^2-C (η afc)*p*e-((h+B)-C (η afc))*(e*linear η afI+p)*e =
        W+J*e^2:=by rw[<-eh,S,Q,<-eh];ring
    rw[y] at l
    have t:(W+J*e^2).natDegree<=2*e.natDegree:=
      (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    omega
  refine⟨by omega,?_⟩
  exact ejq q H dt M (W:=W) (by omega) (by decide) (by decide)
    bn D da db dd dg o dj pa pb pj pk pc pd pg r s ll U v
lemma ds8[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(c:e≠0)(a:IsCoprime p e)
  (d:8192 < max (256*e.natDegree+128) (256*p.natDegree))
  (_hi:max e.natDegree p.natDegree<=55)(b:p.natDegree=e.natDegree+16):
  uvA.bhj e (e*linear η FY+p) (linear η Ih) \/
   (12288<=256*p.natDegree/\uvA.u56 e (e*linear η FY+p) (linear η Ih)):=
 gcg η c a d b
lemma iIX[IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(q:e≠0)(x:IsCoprime p e)
    (P:0 < e.natDegree)(A:p.natDegree=e.natDegree+16):
    uvA.cbj e (e*linear η FY+p) (linear η Ih) \/
      (12288<=256*p.natDegree/\uvA.u56 e (e*linear η FY+p) (linear η Ih)):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=aWp η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η Ih;let R:=e*linear η FY+p
  have H:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have wt:=pow_ne_zero 2 q
  have e2:=natDegree_pow e 2
  let V:=e*V₀+p
  have nz:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have M:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul q nz;unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have i:V≠0:=by intro z;rw[z,natDegree_zero] at M;omega
  let f:=e^2*W₀+p^2-h*p*e
  have ds:f.natDegree<=2*e.natDegree+32:=by
    unfold f;have:=natDegree_pow p 2
    apply(natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have wa:=natDegree_mul i q
  obtain⟨B,J,dB,dJ,lw,ne,nu⟩ := bEQ f (V*e) (e^2) (by omega) (by omega) (by omega)
  let W:=f-B*(V*e)-J*e^2
  have nw:W.natDegree<=2*e.natDegree+32:=lw.trans ds
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have Q:V=e*linear η afI+p:=by rw[<- eV]
  have S:W=e^2*linear η ahb+p^2-C (η afc)*p*e-B*(V*e)-J*e^2:=by
    rw[<- eW, <- eh]
  have G:=ekh η P x dB dJ V W Q S
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at G;omega
  have U:R=V+(a*L+b*T+c)*e:=by unfold V L R;rw[rr];ring
  have v:R^2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W f V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  have r:Mg (h+B):=u2Q ph (u6g dB)
  have s:Mg (u+J):=u2Q pu (u6g dJ)
  have o:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases w:2*e.natDegree < W.natDegree+32
  · left
    exact cfe q H dt (V:=V) (W:=W) rfl rfl dn i wn (by omega) (by omega) w
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      da db dd dg o pa pb pj pk pm pn pc pd pg r s pt ll tt U v
  · right
    have D:b*(h+B)-g≠0:=by
      intro z
      have O:=sub_eq_zero.mp z
      rw[eb,eg] at O
      have l:=hU5 η P A.le O
      have y:e^2*linear η ahb+p^2-C (η afc)*p*e -
          ((h+B)-C (η afc))*(e*linear η afI+p)*e=W+J*e^2:=by
        rw[<- eh,S,Q, <- eh];ring
      rw[y] at l
      have t:(W+J*e^2).natDegree<=2*e.natDegree:=
        (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
      omega
    refine⟨by omega, ?_⟩
    exact ejq q H dt M (W:=W) (by omega) (by decide) (by decide)
      bn D da db dd dg o dj pa pb pj pk pc pd pg r s ll U v
end
end ProximityPrize.SubmissionBinaryLower.DE.ML
end UnitNarrow62Sixteen
section UnitNarrow62Zero
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.ML
open Polynomial Fq uoI
open scoped BigOperators Classical
noncomputable section
private def fyG:BF64:=iU 1573480684086444296
private def fyH:BF64:=iU 1571485209040464849
private def fyI:BF64:=iU 16789778488153925753
private def dts:BF64:=iU 5149165486786560771
private lemma nwg:fyG^256=cYT:=by
 rw[show (256:ℕ)=2^8 by decide, <- Ts.ctf];decide+kernel
private lemma nwh:fyH^256=bBy:=by
 rw[show (256:ℕ)=2^8 by decide, <- Ts.ctf];decide+kernel
private lemma nwi:fyI^256=buC:=by
 rw[show (256:ℕ)=2^8 by decide, <- Ts.ctf];decide+kernel
private lemma nwj:dts*Gg apW 6=1:=by
 rw[<- Ts.aqJ];decide+kernel
private abbrev P3:=List (ℕ×ℕ×ℕ×BF64)
private def aSw{F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(a b c:F)(p:P3):F:=
 (p.map fun t=>η t.2.2.2*a^t.1*b^t.2.1*c^t.2.2.1).sum
private def bop(p q:P3):P3:=
 p.flatMap fun a=>q.map fun b=>(a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,Ts.apU a.2.2.2 b.2.2.2)
private def ej6(p:P3)(i j k:ℕ):BF64:=
 (p.filter fun t=>t.1 == i && t.2.1 == j && t.2.2.1 == k).foldl (fun a t=>a+t.2.2.2) 0
private def dxa:List (ℕ×ℕ×ℕ):=
 (List.range 5).flatMap fun i =>
  (List.range (5-i)).flatMap fun j =>
   (List.range (5-i-j)).map fun k=>(i,j,k)
private def fzf(p:P3):List BF64:=
 dxa.map fun m=>ej6 p m.1 m.2.1 m.2.2
private lemma enG{F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(a b c:F)(p q:P3):
  aSw η a b c (p ++ q)=aSw η a b c p+aSw η a b c q:=by
 simp[aSw]
private lemma nro{F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(c d e:F)
  (a:ℕ×ℕ×ℕ×BF64)(q:P3):
  aSw η c d e (q.map fun b=>(a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,Ts.apU a.2.2.2 b.2.2.2)) =
  (η a.2.2.2*c^a.1*d^a.2.1*e^a.2.2.1)*aSw η c d e q:=by
 induction q with
 | nil=>simp[aSw]
 | cons b qs ihq =>
  simp only[aSw,List.map_cons,List.sum_cons,mul_add] at ihq ⊢
  rw[ihq];congr 1
  rw[Ts.aqJ,map_mul,pow_add,pow_add,pow_add];ring
private lemma cNE{F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(c d e:F)(p q:P3):
  aSw η c d e (bop p q)=aSw η c d e p*aSw η c d e q:=by
 induction p with
 | nil=>simp[bop,aSw]
 | cons a ps ih =>
  change aSw η c d e ((q.map fun b=>(a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,Ts.apU a.2.2.2 b.2.2.2)) ++ bop ps q)=_
  rw[enG,nro,ih]
  simp only[aSw,List.map_cons,List.sum_cons,add_mul]
private lemma m3i{F:Type} [Field F](η:BF64 →+* F)(l:P3)(b:BF64):
  η (l.foldl (fun a t=>a+t.2.2.2) b)=η b+(l.map fun t=>η t.2.2.2).sum:=by
 induction l generalizing b with
 | nil=>simp
 | cons t ts ih =>
  simp only[List.foldl_cons,List.map_cons,List.sum_cons,ih,map_add];ring
private lemma ibP{F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(o q r:F)
    (p:P3)(n: ∀ t∈p,t.1+t.2.1+t.2.2.1<=4):
    aSw η o q r p=(dxa.map fun m=>η (ej6 p m.1 m.2.1 m.2.2)*o^m.1*q^m.2.1*r^m.2.2).sum:=by
  have j:dxa.Nodup:=by decide+kernel
  have c: ∀ (l:List (ℕ×ℕ×ℕ))(f g:ℕ×ℕ×ℕ->F),
      (l.map fun m=>f m+g m).sum=(l.map f).sum+(l.map g).sum:=by
    intro l f g;induction l with
    | nil=>simp
    | cons a as ih=>simp only[List.map_cons,List.sum_cons,ih];ring
  have e: ∀ l:List (ℕ×ℕ×ℕ),(l.map fun _=>(0:F)).sum=0:=by
    intro l;induction l with | nil=>rfl | cons _ _ ih=>simp[ih]
  induction p with
  | nil =>
    have z: ∀ m∈dxa,η (ej6 [] m.1 m.2.1 m.2.2)*o^m.1*q^m.2.1*r^m.2.2=0:=by
      intro m _;simp[ej6]
    rw[aSw,List.map_nil,List.sum_nil,List.map_congr_left z,e]
  | cons t ts ih =>
    have S:=n t (List.mem_cons_self ..)
    have y: ∀ u∈ts,u.1+u.2.1+u.2.2.1<=4:=fun u J=>n u (List.mem_cons_of_mem _ J)
    rw[aSw,List.map_cons,List.sum_cons, <- aSw,ih y]
    have h (m:ℕ×ℕ×ℕ):
        η (ej6 (t::ts) m.1 m.2.1 m.2.2)*o^m.1*q^m.2.1*r^m.2.2 =
        (if t.1 == m.1 && t.2.1 == m.2.1 && t.2.2.1 == m.2.2 then η t.2.2.2*o^t.1*q^t.2.1*r^t.2.2.1 else 0) +
        η (ej6 ts m.1 m.2.1 m.2.2)*o^m.1*q^m.2.1*r^m.2.2:=by
      unfold ej6
      rw[List.filter_cons]
      split_ifs with k
      · rw[List.foldl_cons,zero_add,m3i,m3i,map_zero,zero_add]
        simp only[Bool.and_eq_true,beq_iff_eq] at k
        rcases k with ⟨⟨C,D⟩,G⟩;rw[C,D,G];ring
      ·rw[zero_add]
    rw[List.map_congr_left (fun m _=>h m),c];congr 1
    let f:ℕ×ℕ×ℕ->F:=fun m=>if t.1 == m.1 && t.2.1 == m.2.1 && t.2.2.1 == m.2.2 then η t.2.2.2*o^t.1*q^t.2.1*r^t.2.2.1 else 0
    have v:(t.1,t.2.1,t.2.2.1)∈dxa:=by
      simp only[dxa,List.mem_flatMap,List.mem_map,List.mem_range]
      exact⟨t.1,by omega,t.2.1,by omega,t.2.2.1,by omega,rfl⟩
    have d: ∀ l:List (ℕ×ℕ×ℕ),l.Nodup->(t.1,t.2.1,t.2.2.1)∈l ->
        (l.map f).sum=η t.2.2.2*o^t.1*q^t.2.1*r^t.2.2.1:=by
      intro l w A
      induction l with
      | nil=>cases A
      | cons a as iha =>
        rw[List.nodup_cons] at w
        simp only[List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp A with rfl | s
        · have z: ∀ b∈as,f b=0:=fun b H=>by
            simp only[f];split_ifs with k
            · simp only[Bool.and_eq_true,beq_iff_eq] at k
              exfalso;apply w.1;rcases b with ⟨P,Q,R⟩;rcases k with ⟨⟨rfl,rfl⟩,rfl⟩;exact H
            ·rfl
          have B:(as.map f).sum=0:=by rw[List.map_congr_left z,e]
          rw[B,add_zero];simp[f]
        · have x:f a=0:=by
            simp only[f];split_ifs with k
            · simp only[Bool.and_eq_true,beq_iff_eq] at k
              exfalso;apply w.1;rcases a with ⟨M,N,O⟩;rcases k with ⟨⟨rfl,rfl⟩,rfl⟩;exact s
            ·rfl
          rw[x,zero_add,iha w.2 s]
    exact(d dxa j v).symm
private lemma m2s{F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(b c d:F)
  (p q:P3)(k: ∀ t∈p,t.1+t.2.1+t.2.2.1<=4)(n: ∀ t∈q,t.1+t.2.1+t.2.2.1<=4)
  (g:fzf p=fzf q):aSw η b c d p=aSw η b c d q:=by
 rw[ibP η b c d p k,ibP η b c d q n]
 have j: ∀ (l:List (ℕ×ℕ×ℕ))(e f:ℕ×ℕ×ℕ->BF64),l.map e=l.map f ->
   (l.map fun m=>η (e m)*b^m.1*c^m.2.1*d^m.2.2).sum =
   (l.map fun m=>η (f m)*b^m.1*c^m.2.1*d^m.2.2).sum:=by
  intro l e f h
  induction l with
  | nil=>rfl
  | cons a as iha =>
   simp only[List.map_cons,List.cons.injEq] at h
   simp only[List.map_cons,List.sum_cons,h.1,iha h.2]
 exact j dxa _ _ g
private def hYm:P3:=[(0,0,0,fyH),(1,0,0,fyI),(0,0,1,fyG)]
private def fzX:P3:=[(0,0,0,fyH),(1,0,0,fyI),(0,1,0,1),(0,0,1,fyG)]
private def eCm(p:P3):P3:=
 (dxa.map fun m=>(m.1,m.2.1,m.2.2,ej6 p m.1 m.2.1 m.2.2)).filter fun t=>t.2.2.2 != 0
private lemma nqX{F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(b c d:F)(l:P3):
    aSw η b c d (l.filter fun t=>t.2.2.2 != 0)=aSw η b c d l:=by
  induction l with
  | nil=>rfl
  | cons t ts ih =>
    rw[List.filter_cons]
    by_cases a:t.2.2.2=0
    · simp only[a,bne_self_eq_false,Bool.false_eq_true, ↓reduceIte,aSw,List.map_cons,List.sum_cons,map_zero,zero_mul,zero_add] at ih ⊢
      exact ih
    · have e:(t.2.2.2 != 0)=true:=bne_iff_ne.mpr a
      simp only[e, ↓reduceIte,aSw,List.map_cons,List.sum_cons] at ih ⊢
      exact congrArg _ ih
private lemma fJo{F:Type} [Field F] [CharP F 2](η:BF64 →+* F)(a b c:F)
  (p:P3)(d: ∀ t∈p,t.1+t.2.1+t.2.2.1<=4):
  aSw η a b c (eCm p)=aSw η a b c p:=by
 rw[eCm,nqX,ibP η a b c p d]
 simp only[aSw,List.map_map,Function.comp_def]
private def bWH(k:ℕ):P3:=
 [(0,0,0,Gg bae k+Ts.apU dts (Gg apW k)),
  (1,0,0,Gg ahb k+Ts.apU afc (Gg afI k)+(if k=0 then Gg a2M 0 else 0)),
  (0,1,0,Gg afI k),
  (0,0,1,Gg a6q k)]
private def nal:P3:=[(0,0,0,Gg bae 0),(1,0,0,Gg a2M 0),(0,0,1,Gg a6q 0)]
private def ekj:P3:=eCm (bop fzX fzX)
private def hZi:P3:=eCm (bop hYm fzX)
private def jep:P3:=eCm (bop hYm (bWH 0) ++ bop nal fzX)
private def jeq:P3:=eCm (bop [(1,0,0,1)] (bop (bWH 5) (bWH 5)) ++ ekj)
private def fzj(k:ℕ):P3:=
  eCm (bop [(1,0,0,1)] (bop (bWH (k-1)) (bWH (k-1))) ++
    bop hZi (bWH k) ++
    bop ekj [(0,0,0,Gg bae k),(0,0,1,Gg a6q k)])
private def nxx:BF64:=iU 4163467190438919555
private def nxy:BF64:=iU 7613873537013759930
private def nxz:BF64:=iU 12787135731975987201
private def nxA:BF64:=iU 3235591356829872608
private def hXT:P3:=
 bop [(0,0,0,nxx)] (bWH 1) ++ bop [(0,0,0,nxy)] (bWH 2) ++
 bop [(0,0,0,nxz)] (bWH 3) ++ bop [(0,0,0,nxA)] (bWH 4)
private lemma ntL:fzf hXT=fzf [(0,0,0,1)]:=by decide+kernel
private lemma nt6: ∀ t∈hXT,t.1+t.2.1+t.2.2.1<=4:=by decide+kernel
private def nWQ:P3:=[(0,0,0,iU 2607624979621687966),(0,0,1,iU 1140925175238862720),(0,0,2,iU 15073656095985154832),(0,1,0,iU 3622096491848151307),(0,1,1,iU 15446037846443086288),(0,2,0,iU 6292068590344156880),(1,0,0,iU 6902713936683157022),(1,0,1,iU 5841362322244739192),(1,1,0,iU 6370001434552454044),(2,0,0,iU 14072511198059944264)]
private def nWR:P3:=[(0,0,0,iU 12474583548156879576),(0,0,1,iU 4360980399977300597),(0,1,0,iU 11805841332202997992),(1,0,0,iU 15075640373175516038)]
private def nWS:P3:=[(0,0,0,iU 15782128446185318338),(0,0,1,iU 18134095125036481317),(0,1,0,iU 12670709456136793959),(1,0,0,iU 17394300980274758385)]
private def nWT:P3:=[(0,0,0,iU 4814410452517160344),(0,0,1,iU 14359691561874629582),(0,1,0,iU 6963051665973648447),(1,0,0,iU 8796426618673613602)]
private def nWU:P3:=[(0,0,0,iU 11116435017362711844),(0,0,1,iU 11758026698615422546),(0,1,0,iU 8109387488564351069),(1,0,0,iU 15043852488850650444)]
private def nWV:P3:=[(0,0,0,iU 18212719902146690237),(0,0,1,iU 17713030468971406655),(0,1,0,iU 13175489336775146021),(1,0,0,iU 4875632719607165730)]
private def hXU:P3:=
 bop nWQ jep ++ bop nWR (fzj 1) ++ bop nWS (fzj 2) ++
 bop nWT (fzj 3) ++ bop nWU (fzj 4) ++ bop nWV jeq
private lemma ntM:fzf hXU=fzf ekj:=by decide+kernel
private lemma nt7: ∀ t∈hXU,t.1+t.2.1+t.2.2.1<=4:=by decide+kernel
private lemma nvD: ∀ t∈ekj,t.1+t.2.1+t.2.2.1<=4:=by decide+kernel
private lemma nwk{F:Type} [Field F] [CharP F 2](η:BF64 →+* F)
    (A γ a l:F)(q:F[X])(dq:q.natDegree=32)
    (wg:a^256=η aXq+A+γ*η aXp)
    (wh:l^256=γ)
    (hw: ∀ k,k<=6->(q^2+C γ*q+linear η ahb+C (γ+η afc)*linear η afI+C A*linear η apW).coeff (2^k)=0)
    (T: ∀ k,k<=6->(C a*q^2+C (η fyH+l*η fyG+a*η fyI)*q +
      linear η bae+C l*linear η a6q+C a*linear η a2M).coeff (2^k)=0):False:=by
  let d:=η fyH+l*η fyG+a*η fyI
  let b:=a
  let f:=a*γ
  let c:=l
  let D:=f+d
  have j (xs:List BF64)(k:ℕ):(linear η xs).coeff (2^k)=η (Gg xs k):=uek η xs k
  have N (k:ℕ):(q^2).coeff (2^(k+1))=(q.coeff (2^k))^2:=by
    rw[bWC,if_pos ⟨2^k,by ring⟩,show 2^(k+1)/2=2^k by rw[pow_succ];omega]
  have O:(q^2).coeff (2^0)=0:=by rw[bWC];simp
  have W:q.coeff (2^6)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have wd:η dts*η (Gg apW 6)=1:=by rw[<- map_mul,nwj,map_one]
  have g:=hw 6 (by decide)
  have e:=T 6 (by decide)
  simp only[coeff_add,coeff_C_mul,j,N,W,mul_zero,add_zero] at g e
  have S:Gg ahb 6=0:=by decide+kernel
  have R:Gg afI 6=0:=by decide+kernel
  have Q:Gg bae 6=1:=by decide+kernel
  have B:Gg a6q 6=0:=by decide+kernel
  have J:Gg a2M 6=0:=by decide+kernel
  simp only[S,R,map_zero,mul_zero,add_zero,zero_add] at g
  simp only[Q,B,J,map_one,map_zero,mul_zero,add_zero,zero_add] at e
  have V:a*A=η dts:=by
    have h1:a*(q.coeff (2^5))^2=1:=by
      have:=CharTwo.add_eq_zero.mp e;exact this
    have U:(q.coeff (2^5))^2=A*η (Gg apW 6):=CharTwo.add_eq_zero.mp g
    rw[U] at h1
    calc a*A=a*A*(η dts*η (Gg apW 6)):=by rw[wd,mul_one]
      _=(a*(A*η (Gg apW 6)))*η dts:=by ring
      _=1*η dts:=by rw[h1]
      _=η dts:=one_mul _
  have u (k:ℕ)(hk:k<=5):D*q.coeff (2^k)=aSw η b f c (bWH k):=by
    have wf:=hw k (by omega)
    have we:=T k (by omega)
    have M:(if k=0 then Gg a2M 0 else 0)=Gg a2M k:=by
      interval_cases k<;>decide+kernel
    simp only[bWH,aSw,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Ts.aqJ,pow_zero,pow_one,mul_one,add_zero,map_add,map_mul,M]
    change (a*γ+d)*q.coeff (2^k)=_
    have s:a*(q^2+C γ*q+linear η ahb+C (γ+η afc)*linear η afI+C A*linear η apW).coeff (2^k) +
        (C a*q^2+C d*q+linear η bae+C l*linear η a6q+C a*linear η a2M).coeff (2^k)=0:=by
      rw[wf,we,mul_zero,add_zero]
    simp only[coeff_add,coeff_C_mul,j] at s
    have o:(a*γ+d)*q.coeff (2^k) +
        ((η (Gg bae k)+η dts*η (Gg apW k)) +
         (η (Gg ahb k)+η afc*η (Gg afI k)+η (Gg a2M k))*b +
         η (Gg afI k)*f+η (Gg a6q k)*c)=0:=by
      dsimp only[b,f,c]
      have U:(2:F)=0:=CharTwo.two_eq_zero
      linear_combination s-a*(q^2).coeff (2^k)*U-η (Gg apW k)*V
    have p:(a*γ+d)*q.coeff (2^k) =
        ((η (Gg bae k)+η dts*η (Gg apW k)) +
         (η (Gg ahb k)+η afc*η (Gg afI k)+η (Gg a2M k))*b +
         η (Gg afI k)*f+η (Gg a6q k)*c):=CharTwo.add_eq_zero.mp o
    rw[p];ring
  by_cases x:D=0
  · have i:aSw η b f c (bWH 1)=0:=by rw[<- u 1 (by decide),x,zero_mul]
    have wa:aSw η b f c (bWH 2)=0:=by rw[<- u 2 (by decide),x,zero_mul]
    have wb:aSw η b f c (bWH 3)=0:=by rw[<- u 3 (by decide),x,zero_mul]
    have wc:aSw η b f c (bWH 4)=0:=by rw[<- u 4 (by decide),x,zero_mul]
    have m:=m2s η b f c hXT [(0,0,0,1)] nt6 (by decide) ntL
    simp only[hXT,enG,cNE,i,wa,wb,wc,mul_zero,add_zero] at m
    simp only[aSw,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      pow_zero,mul_one,add_zero,map_one] at m
    exact zero_ne_one m
  · have z:aSw η b f c hYm=d:=by
      simp only[hYm,aSw,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,d,b,c];ring
    have w:aSw η b f c fzX=D:=by
      simp only[fzX,aSw,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,map_one,D,d,b,f,c];ring
    have n:aSw η b f c ekj=D*D:=by
      rw[ekj,fJo _ _ _ _ _ (by decide+kernel),cNE,w]
    have y:aSw η b f c hZi=d*D:=by
      rw[hZi,fJo _ _ _ _ _ (by decide+kernel),cNE,z,w]
    have G:aSw η b f c jep=0:=by
      rw[jep,fJo _ _ _ _ _ (by decide+kernel),enG,cNE,cNE,z,w, <- u 0 (by decide)]
      have q0:=T 0 (by decide)
      simp only[coeff_add,coeff_C_mul,j,O,mul_zero,zero_add] at q0
      simp only[nal,aSw,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,b,c]
      linear_combination D*q0
    have H:aSw η b f c jeq=0:=by
      rw[jeq,fJo _ _ _ _ _ (by decide+kernel),enG,cNE,cNE,n, <- u 5 (by decide)]
      simp only[aSw,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,map_one,one_mul,b]
      linear_combination D^2*e
    have h (k:ℕ)(hk1:1<=k)(hk4:k<=4):aSw η b f c (fzj k)=0:=by
      have v: ∀ t∈bop [(1,0,0,1)] (bop (bWH (k-1)) (bWH (k-1))) ++
          bop hZi (bWH k) ++
          bop ekj [(0,0,0,Gg bae k),(0,0,1,Gg a6q k)],
          t.1+t.2.1+t.2.2.1<=4:=by interval_cases k<;>decide+kernel
      rw[fzj,fJo _ _ _ _ _ v,enG,enG,cNE,cNE,
        cNE,cNE,y,n, <- u (k-1) (by omega), <- u k (by omega)]
      have qk:=T k (by omega)
      have r:Gg a2M k=0:=by interval_cases k<;>decide+kernel
      have P:(q^2).coeff (2^k)=(q.coeff (2^(k-1)))^2:=by
        have:k=(k-1)+1:=by omega
        conv_lhs=>rw[this]
        exact N (k-1)
      simp only[coeff_add,coeff_C_mul,j,P,r,map_zero,mul_zero,add_zero] at qk
      simp only[aSw,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,map_one,one_mul,b,c]
      linear_combination D^2*qk
    have m:=m2s η b f c hXU ekj nt7 nvD ntM
    simp only[hXU,enG,cNE,G,H,
      h 1 (by decide) (by decide),h 2 (by decide) (by decide),
      h 3 (by decide) (by decide),h 4 (by decide) (by decide),
      mul_zero,add_zero,n] at m
    exact x (mul_self_eq_zero.mp m.symm)
lemma iqU{F:Type} [Field F] [CharP F 2] [IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(H:e≠0)
    (de:e.natDegree=0)(wd:p.natDegree=16):
    uvA.cbj e (e*linear η FY+p) (linear η Ih) \/
      ∃ Q:F[X],Q≠0/\Q.natDegree<=64 /\
        ∀ x:F,(e*linear η FY+p).eval x=0->(e^256*linear η Ih+p^256).eval x=0->Q.eval x=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=aWp η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η Ih;let R:=e*linear η FY+p
  have dl:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have wt:=pow_ne_zero 2 H
  have e2:=natDegree_pow e 2
  set D:F:=e.coeff 0
  have v:e=C D:=eq_C_of_natDegree_eq_zero de
  have O:D≠0:=by intro z;apply H;rw[v,z,map_zero]
  let V:=e*V₀+p
  have nz:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=32:=by
    have kv:=natDegree_mul H nz;unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
  let f:=e^2*W₀+p^2-h*p*e
  have ds:f.natDegree<=32:=by
    unfold f;have:=natDegree_pow p 2
    apply(natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have ww:=natDegree_mul vn H
  obtain⟨B,dB,lw1,ne1,_⟩ := a9s f (V*e) (by omega)
  let w:=f-B*(V*e)
  let J:F[X]:=C (w.coeff 0*(D^2)⁻¹)
  have dJ:J.natDegree=0:=natDegree_C _
  let W:=w-J*e^2
  have ws:(J*e^2).natDegree=0:=
    Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
  have lw:W.natDegree<=f.natDegree:=(natDegree_sub_le _ _).trans (max_le lw1 (by omega))
  have nw:W.natDegree<=32:=lw.trans ds
  have wi:W.coeff 0=0:=by
    unfold W J;rw[coeff_sub,v, <- C_pow,coeff_C_mul,coeff_C_zero,
      mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 O),mul_one,sub_self]
  have ne:W.natDegree≠(V*e).natDegree:=by
    change w.natDegree≠(V*e).natDegree at ne1
    by_cases wx:w.natDegree=0
    · have:W.natDegree<=0:=(natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
      omega
    · have wl:(J*e^2).natDegree < w.natDegree:=by omega
      have wu:W.natDegree=w.natDegree:=by
        unfold W;rw[sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_neg];exact wl)]
      omega
  have rv:R=V+(a*L+b*T+c)*e:=by unfold V L R;rw[rr];ring
  have U:R^2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W w f V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
  by_cases i:W≠0
  · left
    have wp:Mg (h+B):=u2Q ph (u6g dB)
    have wq:Mg (u+J):=u2Q pu (u6g dJ)
    have wa:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
    have wy:0 < W.natDegree:=by
      by_contra h0;apply i;have wo:W.natDegree=0:=by omega
      rw[eq_C_of_natDegree_eq_zero wo,wi,map_zero]
    exact cfe H dl dt (V:=V) (W:=W) rfl rfl dn vn i (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      da db dd dg wa pa pb pj pk pm pn pc pd pg wp wq pt ll tt rv U
  · push Not at i
    right
    let q:=C D⁻¹*p
    have dq:q.natDegree=16:=by
      unfold q;rw[natDegree_C_mul (inv_ne_zero O),wd]
    have wm:p=C D*q:=by
      unfold q;rw[<- mul_assoc, <- map_mul,mul_inv_cancel₀ O,map_one,one_mul]
    let α:=g+(h+B)*b
    let β:=d+(h+B)*a+α*j
    let l:=α*q^512+β*q^256+(u+J+(h+B)*c+α*k)
    have A:Mg α:=u2Q pg (ajX (u2Q ph (u6g dB)) pb)
    have wr:Mg β:=u2Q (u2Q pd (ajX (u2Q ph (u6g dB)) pa)) (ajX A pj)
    have pP:Mg l:=u2Q (u2Q (ajX A ⟨q^2,by ring⟩) (ajX wr ⟨q,rfl⟩))
      (u2Q (u2Q (u2Q pu (u6g dJ)) (ajX (u2Q ph (u6g dB)) pc)) (ajX A pk))
    obtain⟨Q,hQ⟩ := pP
    have o:u.natDegree=16384:=by
      rw[eu,natDegree_pow,Kt η bae 6 (by decide) (by decide+kernel)];norm_num
    have wb:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
    have G:α.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
    have wc:β.natDegree=0:=by
      have wv:j.natDegree=0:=by rw[ej,natDegree_C]
      exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
        (natDegree_mul_le.trans (by omega))))
    have r:c.natDegree=8192:=by
      rw[ec,natDegree_pow,Kt η a6q 5 (by decide) (by decide+kernel)];norm_num
    have s:k.natDegree=256:=by
      rw[ek,natDegree_pow,Kt η a2M 0 (by decide) (by decide+kernel)];norm_num
    have y:(α*q^512+β*q^256+(J+(h+B)*c+α*k)).natDegree < 16384:=by
      refine(natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_))
        ((natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt (by omega) ?_)) ?_)))
      ·have h:=natDegree_mul_le (p:=α) (q:=q^512);rw[G,natDegree_pow,dq] at h;omega
      ·have h:=natDegree_mul_le (p:=β) (q:=q^256);rw[wc,natDegree_pow,dq] at h;omega
      ·have h:=natDegree_mul_le (p:=h+B) (q:=c);rw[wb,r] at h;omega
      ·have h:=natDegree_mul_le (p:=α) (q:=k);rw[G,s] at h;omega
    have dP:l.natDegree=16384:=by
      have wj:l=u+(α*q^512+β*q^256+(J+(h+B)*c+α*k)):=by
        unfold l;ring
      rw[wj,natDegree_add_eq_left_of_natDegree_lt (by rw[o];exact y),o]
    have qn:Q≠0:=by intro z;rw[z,zero_pow (by decide)] at hQ;rw[hQ,natDegree_zero] at dP;omega
    have qd:Q.natDegree<=64:=by rw[hQ,natDegree_pow] at dP;omega
    refine⟨Q,qn,qd,fun x wg wh => ?_⟩
    have we:L.eval x=(q.eval x)^256:=by
      have h1:(e.eval x)^256*L.eval x+(p.eval x)^256=0:=by
        simpa [L,eval_add,eval_mul,eval_pow] using wh
      rw[v,eval_C,wm,eval_mul,eval_C,mul_pow] at h1
      exact mul_left_cancel₀ (pow_ne_zero 256 O) (CharTwo.add_eq_zero.mp h1)
    have S:R^2+(h+B)*(R*e)=(α*L^2+β*L+(u+J+(h+B)*c+α*k))*e^2:=by
      have hV:V=R+(a*L+b*T+c)*e:=by
        rw[rv,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      have hT:T=L^2+j*L+k:=by
        change L^2=T+j*L+k at ll
        have h2:(2:F[X])=0:=CharTwo.two_eq_zero;linear_combination -ll-(j*L+k)*h2
      have h2:(2:F[X])=0:=CharTwo.two_eq_zero
      dsimp only[α,β]
      linear_combination U+i+(h+B)*e*hV+(g+(h+B)*b)*e^2*hT +
        (h+B)*(R*e)*h2
    have P:=congrArg (eval x) S
    have M:R.eval x=0:=wg
    simp only[eval_add,eval_mul,eval_pow,M,zero_pow (by decide:2≠0),zero_mul,mul_zero,add_zero] at P
    have wk:e.eval x≠0:=by rw[v,eval_C];exact O
    have h0:=(mul_eq_zero.mp P.symm).resolve_right (pow_ne_zero 2 wk)
    have wf:(Q.eval x)^256=0:=by
      rw[<- eval_pow, <- hQ]
      simp only[l,eval_add,eval_mul,eval_pow]
      rw[show (q.eval x)^512=((q.eval x)^256)^2 by ring, <- we]
      exact h0
    exact eq_zero_of_pow_eq_zero wf
lemma iqV{F:Type} [Field F] [CharP F 2] [IsAlgClosed F](η:BF64 →+* F){e p:F[X]}(en:e≠0)
    (de:e.natDegree=0)(ws:p.natDegree=32):
    uvA.cbj e (e*linear η FY+p) (linear η Ih) \/
      ∃ Q:F[X],Q≠0/\Q.natDegree<=64 /\
        ∀ x:F,(e*linear η FY+p).eval x=0->(e^256*linear η Ih+p^256).eval x=0->Q.eval x=0:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=aWp η
  obtain⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η Ih;let R:=e*linear η FY+p
  have dl:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  set S:F:=e.coeff 0
  have s:e=C S:=eq_C_of_natDegree_eq_zero de
  have P:S≠0:=by intro z;apply en;rw[s,z,map_zero]
  let q:=C S⁻¹*p
  have dq:q.natDegree=32:=by unfold q;rw[natDegree_C_mul (inv_ne_zero P),ws]
  have wg:p=C S*q:=by
    unfold q;rw[<- mul_assoc, <- map_mul,mul_inv_cancel₀ P,map_one,one_mul]
  let K:=C ((e*V₀+p).coeff 0*S⁻¹)
  have dK:K.natDegree=0:=natDegree_C _
  let V:=e*V₀+p-K*e
  have wE:V.coeff 0=0:=by
    unfold V K;rw[coeff_sub,s,coeff_C_mul,coeff_C_zero,
      mul_assoc,inv_mul_cancel₀ P,mul_one,sub_self]
  have wS:V.natDegree<=32:=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le.trans (by omega)) ws.le)) (natDegree_mul_le.trans (by omega)))
  have rv:R=V+(a*L+b*T+(c+K))*e:=by unfold V L R;rw[rr];ring
  by_cases vn:V=0
  · right
    let l:=b*q^512+(a+b*j)*q^256+(c+K+b*k)
    have pP:Mg l:=u2Q (u2Q (ajX pb ⟨q^2,by ring⟩) (ajX (u2Q pa (ajX pb pj)) ⟨q,rfl⟩))
      (u2Q (u2Q pc (u6g dK)) (ajX pb pk))
    obtain⟨Q,hQ⟩ := pP
    have wq:(b*q^512).natDegree=16384:=by
      have wN:q≠0:=by intro z;rw[z,natDegree_zero] at dq;omega
      rw[natDegree_mul bn (pow_ne_zero 512 wN),db,natDegree_pow,dq]
    have U:((a+b*j)*q^256+(c+K+b*k)).natDegree < 16384:=by
      have wB:j.natDegree=0:=by rw[ej,natDegree_C]
      have H:c.natDegree=8192:=by rw[ec,natDegree_pow,Kt η a6q 5 (by decide) (by decide+kernel)];norm_num
      have r:k.natDegree=256:=by rw[ek,natDegree_pow,Kt η a2M 0 (by decide) (by decide+kernel)];norm_num
      have wp:(a+b*j).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le da.le (natDegree_mul_le.trans (by omega))))
      refine(natDegree_add_le _ _).trans_lt (max_lt ?_ ((natDegree_add_le _ _).trans_lt (max_lt
        ((natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))) ?_)))
      ·have h:=natDegree_mul_le (p:=a+b*j) (q:=q^256);rw[wp,natDegree_pow,dq] at h;omega
      ·have h:=natDegree_mul_le (p:=b) (q:=k);rw[db,r] at h;omega
    have dP:l.natDegree=16384:=by
      unfold l;rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt (by rw[wq];exact U),wq]
    have qn:Q≠0:=by intro z;rw[z,zero_pow (by decide)] at hQ;rw[hQ,natDegree_zero] at dP;omega
    have qd:Q.natDegree<=64:=by rw[hQ,natDegree_pow] at dP;omega
    refine⟨Q,qn,qd,fun x wd we => ?_⟩
    have wa:L.eval x=(q.eval x)^256:=by
      have v:(e.eval x)^256*L.eval x+(p.eval x)^256=0:=by
        simpa [L,eval_add,eval_mul,eval_pow] using we
      rw[s,eval_C,wg,eval_mul,eval_C,mul_pow] at v
      exact mul_left_cancel₀ (pow_ne_zero 256 P) (CharTwo.add_eq_zero.mp v)
    have D:R=(b*L^2+(a+b*j)*L+(c+K+b*k))*e:=by
      have hT:T=L^2+j*L+k:=by
        change L^2=T+j*L+k at ll
        have i:(2:F[X])=0:=CharTwo.two_eq_zero;linear_combination -ll-(j*L+k)*i
      rw[rv,vn,zero_add,hT];ring
    have y:=congrArg (eval x) D
    have w:R.eval x=0:=wd
    simp only[eval_add,eval_mul,eval_pow,w] at y
    have wf:e.eval x≠0:=by rw[s,eval_C];exact P
    have h0:=(mul_eq_zero.mp y.symm).resolve_right wf
    have wb:(Q.eval x)^256=0:=by
      rw[<- eval_pow, <- hQ]
      simp only[l,eval_add,eval_mul,eval_pow]
      rw[show (q.eval x)^512=((q.eval x)^256)^2 by ring, <- wa]
      exact h0
    exact eq_zero_of_pow_eq_zero wb
  · have wV:0 < V.natDegree:=by
      by_contra h0;apply vn
      have wh:V.natDegree=0:=by omega
      rw[eq_C_of_natDegree_eq_zero wh,wE,map_zero]
    have wt:=pow_ne_zero 2 en
    have e2:=natDegree_pow e 2
    have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
    have td:=natDegree_mul t0 wt
    let o:=e^2*W₀+p^2-h*p*e+h*K*e^2
    have ds:o.natDegree<=64:=by
      unfold o;have:=natDegree_pow p 2
      apply(natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))))
      apply(natDegree_sub_le _ _).trans
      exact max_le ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (by omega)) (by omega)))
        (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
    obtain⟨A,dA,la,na,_⟩ := a9s o (T*e^2) (by omega)
    have wC:(o-A*(T*e^2)).natDegree < 64:=by omega
    have wT:=natDegree_mul vn en
    obtain⟨B,dB,lw1,ne1,_⟩ := a9s (o-A*(T*e^2)) (V*e) (by omega)
    let O:=o-A*(T*e^2)-B*(V*e)
    let J:F[X]:=C (O.coeff 0*(S^2)⁻¹)
    have dJ:J.natDegree=0:=natDegree_C _
    let W:=O-J*e^2
    have wO:(J*e^2).natDegree=0:=
      Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
    have lw:W.natDegree<=(o-A*(T*e^2)).natDegree:=
      (natDegree_sub_le _ _).trans (max_le lw1 (by omega))
    have nw:W.natDegree < 64:=lw.trans_lt wC
    have wF:W.coeff 0=0:=by
      unfold W J;rw[coeff_sub,s, <- C_pow,coeff_C_mul,coeff_C_zero,
        mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 P),mul_one,sub_self]
    have ne:W.natDegree≠(V*e).natDegree:=by
      change O.natDegree≠(V*e).natDegree at ne1
      by_cases wU:O.natDegree=0
      · have:W.natDegree<=0:=(natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
        omega
      · have wH:(J*e^2).natDegree < O.natDegree:=by omega
        have wP:W.natDegree=O.natDegree:=by
          unfold W;rw[sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_neg];exact wH)]
        omega
    have wv:R^2=W+(h+B)*(V*e)+(d*L+(g+A)*T+(u+J))*e^2:=by
      unfold W O o V L R;rw[add_pow_char _ _ 2,mul_pow,ss];ring
    by_cases wn:W≠0
    · left
      have wK:Mg (h+B):=u2Q ph (u6g dB)
      have wJ:Mg (g+A):=u2Q pg (u6g dA)
      have wI:Mg (c+K):=u2Q pc (u6g dK)
      have wL:Mg (u+J):=u2Q pu (u6g dJ)
      have wz:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
      have wx:(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
      have wW:0 < W.natDegree:=by
        by_contra h0;apply wn;have wh:W.natDegree=0:=by omega
        rw[eq_C_of_natDegree_eq_zero wh,wF,map_zero]
      exact cfe en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        da db dd wx wz pa pb pj pk pm pn wI pd wJ wK wL pt ll tt rv wv
    · push Not at wn
      right
      let α:=(g+A)+(h+B)*b
      let β:=d+(h+B)*a+α*j
      let l:=α*q^512+β*q^256+(u+J+(h+B)*(c+K)+α*k)
      have wj:Mg α:=u2Q (u2Q pg (u6g dA)) (ajX (u2Q ph (u6g dB)) pb)
      have wM:Mg β:=u2Q (u2Q pd (ajX (u2Q ph (u6g dB)) pa)) (ajX wj pj)
      have pP:Mg l:=u2Q (u2Q (ajX wj ⟨q^2,by ring⟩) (ajX wM ⟨q,rfl⟩))
        (u2Q (u2Q (u2Q pu (u6g dJ)) (ajX (u2Q ph (u6g dB)) (u2Q pc (u6g dK)))) (ajX wj pk))
      obtain⟨Q,hQ⟩ := pP
      by_cases wu:l=0
      · exfalso
        have wk:A=C (A.coeff 0):=eq_C_of_natDegree_eq_zero dA
        have wl:B=C (B.coeff 0):=eq_C_of_natDegree_eq_zero dB
        have wm:J=C (J.coeff 0):=eq_C_of_natDegree_eq_zero dJ
        have wo:K=C (K.coeff 0):=eq_C_of_natDegree_eq_zero dK
        let As:=A.coeff 0
        let γ:=η afc+B.coeff 0
        let αs:=η aXq+As+γ*η aXp
        let βs:=η bBy+γ*η cYT+αs*η buC
        obtain⟨a_r,ha_r⟩ := IsAlgClosed.exists_pow_nat_eq αs (n:=256) (by decide)
        obtain⟨g_r,hg_r⟩ := IsAlgClosed.exists_pow_nat_eq γ (n:=256) (by decide)
        obtain⟨j_r,hj_r⟩ := IsAlgClosed.exists_pow_nat_eq (J.coeff 0+γ*K.coeff 0) (n:=256) (by decide)
        have M:(C a_r*q^2+C (η fyH+g_r*η fyG+a_r*η fyI)*q +
            linear η bae+C g_r*linear η a6q+C a_r*linear η a2M+C j_r)^256=l:=by
          rw[show (256:ℕ)=2^8 by decide]
          simp only[add_pow_char_pow _ _ 2,mul_pow, <- C_pow]
          rw[show (2^8:ℕ)=256 by decide, <- map_pow, <- map_pow, <- map_pow,
            nwh,nwg,nwi,ha_r,hg_r,hj_r,show (q^2)^256=q^512 by ring]
          dsimp only[l,β,α]
          rw[ea,eb,ej,ek,ec,ed,eg,eh,eu,wk,wl,wm,wo]
          simp only[αs,γ,As,map_add,map_mul,coeff_C_zero]
          ring
        have wc:C a_r*q^2+C (η fyH+g_r*η fyG+a_r*η fyI)*q +
            linear η bae+C g_r*linear η a6q+C a_r*linear η a2M+C j_r=0:=
          eq_zero_of_pow_eq_zero (M.trans wu)
        have wi:e^2*(q^2+C γ*q+linear η ahb+C (γ+η afc)*linear η afI +
            C As*linear η apW+C (γ*K.coeff 0+J.coeff 0))=0:=by
          have wG:W=e^2*(q^2+C γ*q+linear η ahb+C (γ+η afc)*linear η afI +
              C As*linear η apW+C (γ*K.coeff 0+J.coeff 0)):=by
            have i:(2:F[X])=0:=CharTwo.two_eq_zero
            unfold W O o V
            rw[eW,eV,eT,eh,wk,wl,wm,wo,wg,s]
            simp only[γ,As,map_add,map_mul,CharTwo.sub_eq_add,coeff_C_zero]
            linear_combination -(C S^2*C (η afc)*linear η afI)*i
          rw[<- wG,wn]
        have G:=(mul_eq_zero.mp wi).resolve_left (pow_ne_zero 2 en)
        refine nwk η As γ a_r g_r q dq ha_r hg_r ?_ ?_
        · intro k hk
          have v:=congrArg (fun f:F[X]=>f.coeff (2^k)) G
          rw[coeff_add,coeff_C,if_neg (by positivity),add_zero,coeff_zero] at v
          exact v
        · intro k hk
          have v:=congrArg (fun f:F[X]=>f.coeff (2^k)) wc
          rw[coeff_add,coeff_C,if_neg (by positivity),add_zero,coeff_zero] at v
          exact v
      · have wA:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
        have wy:(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
        have wr:α.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le wy.le (natDegree_mul_le.trans (by omega))))
        have wD:β.natDegree=0:=by
          have wB:j.natDegree=0:=by rw[ej,natDegree_C]
          exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le
            ((natDegree_add_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
            (natDegree_mul_le.trans (by omega))))
        have ww:u.natDegree=16384:=by rw[eu,natDegree_pow,Kt η bae 6 (by decide) (by decide+kernel)];norm_num
        have H:c.natDegree=8192:=by rw[ec,natDegree_pow,Kt η a6q 5 (by decide) (by decide+kernel)];norm_num
        have r:k.natDegree=256:=by rw[ek,natDegree_pow,Kt η a2M 0 (by decide) (by decide+kernel)];norm_num
        have wQ:(c+K).natDegree<=8192:=(natDegree_add_le _ _).trans (max_le (by omega) (by omega))
        have wR:(h*K).natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
        have dP:l.natDegree<=16384:=by
          unfold l
          refine(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
            (by have h:=natDegree_mul_le (p:=α) (q:=q^512);rw[wr,natDegree_pow,dq] at h;omega)
            (by have h:=natDegree_mul_le (p:=β) (q:=q^256);rw[wD,natDegree_pow,dq] at h;omega)))
            ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
              ((natDegree_add_le _ _).trans (max_le (by omega) (by omega)))
              (natDegree_mul_le.trans (by rw[wA];omega))))
              (by have h:=natDegree_mul_le (p:=α) (q:=k);rw[wr,r] at h;omega))))
        have qn:Q≠0:=by intro z;apply wu;rw[hQ,z,zero_pow (by decide)]
        have qd:Q.natDegree<=64:=by rw[hQ,natDegree_pow] at dP;omega
        refine⟨Q,qn,qd,fun x wd we => ?_⟩
        have wa:L.eval x=(q.eval x)^256:=by
          have v:(e.eval x)^256*L.eval x+(p.eval x)^256=0:=by
            simpa [L,eval_add,eval_mul,eval_pow] using we
          rw[s,eval_C,wg,eval_mul,eval_C,mul_pow] at v
          exact mul_left_cancel₀ (pow_ne_zero 256 P) (CharTwo.add_eq_zero.mp v)
        have D:R^2+(h+B)*(R*e) =
            (α*L^2+β*L+(u+J+(h+B)*(c+K)+α*k))*e^2:=by
          have hV:V=R+(a*L+b*T+(c+K))*e:=by
            rw[rv,add_assoc,CharTwo.add_self_eq_zero,add_zero]
          have hT:T=L^2+j*L+k:=by
            change L^2=T+j*L+k at ll
            have i:(2:F[X])=0:=CharTwo.two_eq_zero;linear_combination -ll-(j*L+k)*i
          have i:(2:F[X])=0:=CharTwo.two_eq_zero
          dsimp only[α,β]
          linear_combination wv+wn+(h+B)*e*hV+((g+A)+(h+B)*b)*e^2*hT +
            (h+B)*(R*e)*i
        have y:=congrArg (eval x) D
        have w:R.eval x=0:=wd
        simp only[eval_add,eval_mul,eval_pow,w,zero_pow (by decide:2≠0),zero_mul,mul_zero,add_zero] at y
        have wf:e.eval x≠0:=by rw[s,eval_C];exact P
        have h0:=(mul_eq_zero.mp y.symm).resolve_right (pow_ne_zero 2 wf)
        have wb:(Q.eval x)^256=0:=by
          rw[<- eval_pow, <- hQ]
          simp only[l,eval_add,eval_mul,eval_pow]
          rw[show (q.eval x)^512=((q.eval x)^256)^2 by ring, <- wa]
          exact h0
        exact eq_zero_of_pow_eq_zero wb
end
end ProximityPrize.SubmissionBinaryLower.DE.ML
end UnitNarrow62Zero
section UnitNarrow62
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial Fq uoI
open scoped BigOperators Classical
noncomputable section
namespace ML
variable {F:Type} [Field F]
section StratumAndPrice62
variable [CharP F 2]
variable {S:Source F}{p:F[X]}(η:BF64 →+* F)
local notation "Hi" => linear η FY
local notation "Lo" => linear η Ih
attribute [local irreducible] linear
lemma fqH(f:Frame S 256 8192 Hi Lo p)
    (k c n r M:ℕ)
    (G:max S.e.natDegree p.natDegree<=c)
    (y:0 < r)(x:r<=256)
    (m:k+8192+n*S.U.natDegree < (M+1)*r)
    (d:(c+k+1)*r < (n+1)*(2*(k+1)))
    (s: ∀ A1 A0:F[X],A1.natDegree<=k->A0.natDegree<=k ->
      S.U∣A1*Hi+A0->A1=0/\A0=0):Pb S M:=by
  have A:(Hi).natDegree=8192:=Kt η FY 13 unA.1 unA.2
  obtain⟨e0,e1⟩:=f.u4e A (by decide) c G
  obtain⟨_,_,pu,pv⟩ := f.pack (le_refl _)
  have H:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
  let u:=S.e^S.ℓ
  let B (z:Fin (n+1)×Fin 2×Fin (k+1)):F[X]:=
    Hi^z.2.1.val*Polynomial.X^z.2.2.val*u^z.1.val*S.U^(n-z.1.val)
  have R (z:Fin (n+1)×Fin 2×Fin (k+1)):GQ S 1 (n*S.ℓ) (c+k) (B z):=by
    have P:GQ S 1 0 c (Hi^z.2.1.val):=by
      have N:z.2.1.val=0\/z.2.1.val=1:=by omega
      rcases N with l | h1
      ·rw[l,pow_zero];exact e0
      ·rw[h1,pow_one];exact e1
    have Q:GQ S 1 0 (c+k) (Hi^z.2.1.val*Polynomial.X^z.2.2.val):=
      (P.shift z.2.2.val).raise (by have:=z.2.2.isLt;omega)
    have q:=(Q.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
    simp only[mul_zero,add_zero,zero_add] at q
    rw[<- add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at q
    exact q
  have top (z:Fin (n+1)×Fin 2×Fin (k+1)):(B z).natDegree<=k+8192+n*S.U.natDegree:=by
    have T:z.2.1.val<=1:=by omega
    have V:z.2.2.val<=k:=by have:=z.2.2.isLt;omega
    apply natDegree_mul_le.trans
    apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
    rw[add_assoc]
    refine Nat.add_le_add ?_ ?_
    · apply natDegree_mul_le.trans
      rw[natDegree_pow,A,natDegree_X_pow]
      omega
    · have h1:(u^z.1.val).natDegree<=z.1.val*S.U.natDegree:=by
        rw[natDegree_pow];exact Nat.mul_le_mul_left _ H
      have J:(S.U^(n-z.1.val)).natDegree<=(n-z.1.val)*S.U.natDegree:=by
        rw[natDegree_pow]
      apply le_trans (Nat.add_le_add h1 J)
      rw[<- add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
  have v (w:Fin (n+1)×Fin 2×Fin (k+1)->F)(ne:w≠0):(∑ z,C (w z)*B z)≠0:=by
    let a (j:Fin (n+1))(b:Fin 2):F[X]:=row (fun t=>w (j,b,t))
    let W (j:Fin (n+1)):F[X]:=a j 1*Hi+a j 0
    have D (j:Fin (n+1))(hd:S.U∣W j):a j 1=0/\a j 0=0:=
      s (a j 1) (a j 0) (arF _) (arF _) hd
    have h (j:Fin (n+1))(hd:S.U∣W j):W j=0:=by
      obtain⟨h1,l⟩ := D j hd
      simp[W,h1,l]
    intro zero
    have o:(∑ j:Fin (n+1),W j*u^j.val*S.U^(n-j.val))=0:=by
      rw[<- zero,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw[Fintype.sum_prod_type,Fin.sum_univ_two]
      have mk (b:Fin 2):
          (∑ t:Fin (k+1),C (w (j,b,t))*B (j,b,t)) =
            a j b*Hi^b.val*u^j.val*S.U^(n-j.val):=by
        unfold a row
        rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        unfold B;ring
      rw[mk 0,mk 1]
      unfold W;simp only[Fin.val_zero,pow_zero,mul_one,Fin.val_one,pow_one];ring
    have z:=uk4.b2b f.un f.redU n W h o
    apply ne
    funext ⟨j,b,t⟩
    obtain⟨h1,l⟩ := D j (by rw[z j];exact dvd_zero _)
    fin_cases b
    ·exact row_zero _ l t
    ·exact row_zero _ h1 t
  have O:(c+k+1)*r < Fintype.card (Fin (n+1)×Fin 2×Fin (k+1)):=by
    simpa only[Fintype.card_prod,Fintype.card_fin] using d
  obtain⟨g,gn,dg,w⟩ := atq S B 1 (n*S.ℓ) (c+k) r _ R top v (by rw[f.len];exact x) O
  exact⟨r,y,g,gn,dg.trans_lt m,w⟩
private lemma nVi(y:ℕ)(m:2151<=y)(dy:256∣y)(a:y≠4096)(b:y≠8192):
    Function.Injective (fun z:Fin (1+1)×Fin (16+1)×Fin (0+1)×Fin (255+1) =>
      z.1.val*8192+z.2.1.val*y+z.2.2.1.val*0+z.2.2.2.val):=by
  have c (i j i' j' x x':ℕ)(li:i<=1)(lxx:x<=255)(lx:x'<=255)
      (h:i*8192+j*y+x=i'*8192+j'*y+x')(li':i'<=1):j<=j':=by
    by_contra! n
    obtain⟨v,hv⟩ := Nat.exists_eq_add_of_le n.le
    rw[hv,add_mul] at h
    have o:v<=3:=by
      by_contra! d
      have e:4*2151<=v*y:=Nat.mul_le_mul d m
      omega
    have g:1<=v:=by omega
    interval_cases v<;>omega
  rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  simp only[Nat.mul_zero,add_zero] at eq
  have l:=c _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
  have f:=c _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
  rw[le_antisymm l f] at eq
  ext<;>dsimp only<;>omega
lemma gzn(f:Frame S 256 8192 Hi Lo p):S.U.Separable:=by
 have d (q:F[X]):(q^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm q,CharTwo.add_self_eq_zero]
 have c (q:F[X]):(q^256).derivative=0:=by
  rw[show (256:ℕ)=128*2 by decide,pow_mul,d]
 have g:(Lo).derivative=C (η (iU 15106501456131604877)):=by
  simp only[linear,Ih,Fq.leval,RingHom.comp_apply,derivative_add,derivative_mul,
   derivative_C,derivative_X,d,mul_zero,mul_one,zero_mul,zero_add,add_zero,map_zero]
 have j:S.U.derivative=C (η (iU 15106501456131604877))*S.e^S.ℓ:=by
  rw[f.eu,f.len,derivative_add,derivative_mul,c,c,g,mul_zero,add_zero,add_zero]
 have l:(iU 15106501456131604877)≠0:=by decide+kernel
 have k:η (iU 15106501456131604877)≠0:=fun h=>l (η.injective (h.trans (map_zero η).symm))
 change IsCoprime S.U S.U.derivative
 rw[j]
 have u:IsUnit (C (η (iU 15106501456131604877)):F[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr k)
 obtain⟨Q,hQ⟩ := (u.dvd:(C (η (iU 15106501456131604877)):F[X])∣1)
 obtain⟨a,b,e⟩ := f.redU
 refine⟨a,b*Q,?_⟩
 linear_combination e-(b*S.e^S.ℓ)*hQ
lemma eCp[IsAlgClosed F](f:Frame S 256 8192 Hi Lo p)
    {R:Finset F}(q:ujy.agz S R)
    (y:3200<=S.U.natDegree)(v:S.U.natDegree<=9344)
    (k:ℕ)(w:k+max S.e.natDegree p.natDegree < R.card)
    (C:k+(8319+164*S.U.natDegree)/256 < S.U.natDegree)
    (A B:F[X])(t:A.natDegree<=k)(db:B.natDegree<=k)
    (m:S.U∣A*Hi+B):A=0/\B=0:=by
  have u: ∀ x:F,S.U.eval x=0->(A*Hi+B).eval x=0:=by
    obtain⟨Q,eq⟩ := m
    intro x g
    rw[eq,eval_mul,g,zero_mul]
  have z:A*p+B*S.e=0:=by
    apply ujy.bms _ R
    · exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add t (le_max_right ..)))
        (natDegree_mul_le.trans (Nat.add_le_add db (le_max_left ..))))) w
    intro x g
    have j:=(q x g).1
    have a:=u x (q x g).2.1
    rw[f.ej,eval_add,eval_mul] at j
    rw[eval_add,eval_mul] at a
    rw[eval_add,eval_mul,eval_mul]
    linear_combination A.eval x*j+S.e.eval x*a-A.eval x*S.e.eval x*(Hi).eval x*CharTwo.two_eq_zero (R:=F)
  have zero:A=0:=by
    by_contra r
    let T:=S.U.roots.toFinset
    have card:T.card=S.U.natDegree:=by
      rw[show T=S.U.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (nodup_roots (gzn η f)),
        IsAlgClosed.card_roots_eq_natDegree]
    have l:ujy.agz S (T \ A.roots.toFinset):=by
      intro x g
      obtain⟨xT,xA⟩ := Finset.mem_sdiff.mp g
      have n:S.U.eval x=0:=(mem_roots f.un).mp (Multiset.mem_toFinset.mp xT)
      have s:A.eval x≠0:=fun h=>xA (Multiset.mem_toFinset.mpr ((mem_roots r).mpr h))
      have a:=u x n
      have j:=congrArg (eval x) z
      rw[eval_add,eval_mul] at a
      rw[eval_add,eval_mul,eval_mul,eval_zero] at j
      refine⟨?_,n, ?_⟩
      · apply mul_left_cancel₀ s
        rw[f.ej,eval_add,eval_mul,mul_zero]
        linear_combination j+S.e.eval x*a-B.eval x*S.e.eval x*CharTwo.two_eq_zero (R:=F)
      intro h
      obtain⟨C0,D0,cd⟩:=f.redU
      have o:=congrArg (eval x) cd
      rw[f.len,eval_add,eval_mul,eval_mul,n,eval_pow,h,zero_pow (by decide),mul_zero,mul_zero,zero_add,eval_one] at o
      exact zero_ne_one o
    have c:=ujy.aju (unL.cMU η f y v) l
    have b:T.card<=(T \ A.roots.toFinset).card+A.roots.toFinset.card:=Finset.card_le_card_sdiff_add_card
    have d:=A.roots.toFinset_card_le.trans (card_roots' A)
    omega
  rw[zero,zero_mul,zero_add] at z
  exact⟨zero,(mul_eq_zero.mp z).resolve_right f.en⟩
lemma lKa[IsAlgClosed F](f:Frame S 256 8192 Hi Lo p)
    {R:Finset F}(b:ujy.agz S R)(r:S.U.natDegree<=8192):
    3*R.card<=4300+S.U.natDegree:=by
  have d:=f.top
  by_cases j:S.U.natDegree < 3200
  · have o:R.card<=S.U.natDegree:=by
      by_contra! h
      exact f.un (ujy.bms S.U R h (fun x n=>(b _ n).2.1))
    by_cases g:0<S.e.natDegree
    · have c:=ujy.aju (uk4.fm5 η f g (by omega)) b
      omega
    by_cases k:S.U.natDegree<=2150
    ·omega
    have m:S.e.natDegree=0:=by omega
    have l:0+max 0 p.natDegree<=32:=by omega
    obtain⟨u,v⟩:=f.ae1 m (T:=S.U.natDegree) (by omega) l
    have a:Pb S ((8447+16*S.U.natDegree)/29):=by
      apply FU u v (flat S) 1 16 0 255 29 _ (by decide) (by rw[f.len];decide)
      ·exact nVi _ (by omega) (by omega) (by omega) (by omega)
      ·omega
      ·decide
    have c:=ujy.aju a b
    omega
  by_contra! h
  by_cases s:S.U.natDegree<=4480
  · have c:=ujy.aju (unL.cMU η f (by omega) (by omega)) b
    omega
  by_cases q:S.U.natDegree<=7808
  · have a:=fqH η f 1500 31 130 255 ((9692+130*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (eCp η f b (by omega) (by omega) 1500 (by omega) (by omega))
    have c:=ujy.aju a b
    omega
  have a:=fqH η f 2720 32 128 255 ((10912+128*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (eCp η f b (by omega) (by omega) 2720 (by omega) (by omega))
  have c:=ujy.aju a b
  omega
lemma i82[PerfectRing F 2](f:Frame S 256 8192 Hi Lo p)
    {R:Finset F}(e:ujy.agz S R)(n:14208<=S.U.natDegree):
    3*R.card<=4550+S.U.natDegree:=by
  have d:=f.top
  by_cases k:S.U.natDegree<=17152
  · have c:=ujy.aju (fll.hOU η f (by omega) k) e
    omega
  by_cases m:S.U.natDegree<=20352
  · have g:(Hi).natDegree=8192:=Kt η FY 13 unA.1 unA.2
    have a:=f.mjN g 2 1 800 80 5 ((17184+S.U.natDegree)/5)
      (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
    have c:=ujy.aju a e
    omega
  have j:=f.jd
  have b:R.card<=S.J.natDegree:=by
    by_contra! h
    exact f.jn (ujy.bms S.J R h (fun x l=>(e x l).1))
  omega
lemma ekT[IsAlgClosed F]{R:Finset F}
    (f:Frame S 256 8192 Hi Lo p)(g:ujy.agz S R):
    3*R.card<=4550+S.U.natDegree:=by
  by_cases h:S.U.natDegree<=8192
  · have:=lKa η f g h
    omega
  by_cases l:14208<=S.U.natDegree
  ·exact i82 η f g l
  have t:=f.top
  have o:8192<S.U.natDegree:=by omega
  have n:S.U.natDegree<=14080:=by omega
  have c:8192 < max (256*S.e.natDegree+128) (256*p.natDegree):=by omega
  have d:max S.e.natDegree p.natDegree<=55:=by omega
  have m:(Hi).natDegree=8192:=Kt η FY 13 unA.1 unA.2
  have b:IsCoprime p S.e:=by
    obtain⟨u,v,eq⟩:=f.red
    rw[f.ej] at eq
    refine⟨u,u*Hi+v,?_⟩
    linear_combination eq
  by_cases j:p.natDegree=S.e.natDegree+16
  · rcases ds8 η f.en b c d j with a|⟨s,a⟩
    ·exact uvA.MS f g m o.le n a
    exact uvA.hOT f g m (by omega) n a
  by_cases k:p.natDegree=S.e.natDegree+32
  · rcases dta η f.en b c d k with a|⟨s,a⟩
    ·exact uvA.MS f g m o.le n a
    exact uvA.hOT f g m (by omega) n a
  apply uvA.MS f g m o.le n
  by_cases q:p.natDegree=S.e.natDegree+8
  ·exact cN3 η f.en b c d q
  exact dsU η f.en b c (by omega) q j k
lemma k3S[IsAlgClosed F]{R:Finset F}(f:Frame S 256 8192 Hi Lo p)
 (j:ujy.agz S R)(n:12416<S.U.natDegree)(m:S.U.natDegree<14976):
 8*R.card<=17312+2*S.U.natDegree \/
 ((S.U.natDegree=256*S.e.natDegree+2048\/S.U.natDegree=256*S.e.natDegree+4096) /\
  7*R.card<=25794+S.U.natDegree)\/S.U.natDegree=256*S.e.natDegree+8192:=by
 have t:=f.top
 have h:(Hi).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 by_cases k:p.natDegree=S.e.natDegree+32
 ·right;right;omega
 by_cases l:p.natDegree=S.e.natDegree+8\/p.natDegree=S.e.natDegree+16
 ·have c:S.U.natDegree=256*S.e.natDegree+2048\/S.U.natDegree=256*S.e.natDegree+4096:=by omega
  have g:=f.fx7 h 3 58 1218 7 ((25794+S.U.natDegree)/7)
    (by omega) le_rfl c (by decide) (by decide) (by omega) (by decide)
  have:=ujy.aju g j
  exact .inr (.inl ⟨c,by omega⟩)
 left
 have d:IsCoprime p S.e:=by
  obtain⟨a,b,ab⟩:=f.red
  rw[f.ej] at ab
  refine⟨a,a*Hi+b,?_⟩
  linear_combination ab
 apply uvA.hOW f j h (by omega) (by omega)
 exact dsU η f.en d (by omega) (by omega) (by omega) (by omega) k
end StratumAndPrice62
end ML
end
end ProximityPrize.SubmissionBinaryLower.DE
end
end UnitNarrow62
section UnitZSimple60
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial Fq DE ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F}{η:BF64 →+* F}{p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
section
lemma u6n(p:F[X])(x:F)(d:p.derivative≠0):
  p.rootMultiplicity x-1<=p.derivative.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x with f
 by_cases e:k=0
 ·omega
 ·have b:(Polynomial.X-Polynomial.C x)^k∣p:=f ▸ pow_rootMultiplicity_dvd p x
  rcases b with ⟨q,g⟩
  have c:(Polynomial.X-Polynomial.C x)^k=(Polynomial.X-Polynomial.C x)^(k-1)*(Polynomial.X-Polynomial.C x):=by
   conv_lhs=>rw[<- Nat.sub_add_cancel (Nat.pos_of_ne_zero e),pow_succ]
  have a:(Polynomial.X-Polynomial.C x)^(k-1)∣p.derivative:=by
   rw[g,derivative_mul,derivative_pow]
   refine dvd_add ?_ ?_
   ·refine⟨C (k:F)*(Polynomial.X-Polynomial.C x).derivative*q, ?_⟩
    ring
   ·rw[c]
    exact⟨(Polynomial.X-Polynomial.C x)*q.derivative,by ring⟩
  exact(Polynomial.le_rootMultiplicity_iff d).mpr a
lemma dqQ(P:F[X]):P.derivative.derivative=0:=by
 have d:P.derivative.derivative=0:=by
  ext n
  rw[Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.coeff_zero]
  have e:((n:F)+1)*((n:F)+1+1)=0:=by
   have c:(2:F)=0:=CharTwo.two_eq_zero
   by_cases f:n % 2=0
   ·have:((n+2:ℕ):F)=0:=by
     have a:n+2=2*((n+2)/2):=by omega
     calc
      ((n+2:ℕ):F)=((2*((n+2)/2):ℕ):F):=congrArg Nat.cast a
      _=(2:F)*(((n+2)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[c,zero_mul]
    have b:(n:F)+1+1=((n+2:ℕ):F):=by push_cast;ring
    rw[b,this,mul_zero]
   ·have:((n+1:ℕ):F)=0:=by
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
lemma hC4(p:F[X])(x:F)(n:p≠0)
  (b:p.rootMultiplicity x%2=1):
  p.derivative≠0/\p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let a:=Polynomial.X-C x
 obtain⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd n x
 have k:g.eval x≠0:=fun z=>gd (dvd_iff_isRoot.mpr z)
 have l:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at b
  omega
 have mp:m-1+1=m:=by change m%2=1 at b;omega
 let H:=C (m:F)*g+a*g.derivative
 have f:H.eval x≠0:=by
  simpa [H,a,eval_add,eval_mul] using (mul_ne_zero l k)
 have c:H≠0:=fun z=>f (by simp[z])
 have h:p.derivative=a^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*a^(m-1)*g+a^m*g.derivative=_
  conv_lhs=>arg 2;arg 1;rw[<-mp,pow_succ]
  unfold H
  ring
 have j:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) c
 refine⟨j,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) c),
  rootMultiplicity_eq_zero f]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
abbrev edr(S:Source F)(η:BF64 →+* F)(p:F[X]):=
 Frame S 256 8192 (linear η FY) (linear η Ih) p
lemma hA9(η:BF64 →+* F)(u v M:F[X])
  (B:u≠0)(l:v≠0)(d:IsCoprime u v)
  (A:u.natDegree=v.natDegree+8192)
  (s:M=linear η Ih+(linear η FY)^(2^8)):
  ∃ (S:Source F)(p:F[X]),edr S η p/\S.J=u/\S.e=v /\
   S.U=M*v^(2^8)+u^(2^8):=by
 let c:=linear η Ih
 let g:=linear η FY
 let p:=u+g*v
 let U:=M*v^(2^8)+u^(2^8)
 let S:Source F:=⟨v,u,U,2^8⟩
 have q:u=g*v+p:=by
  unfold p
  linear_combination -(g*v)*CharTwo.two_eq_zero (R:=F[X])
 have k:U=c*v^(2^8)+p^(2^8):=by
  unfold U p
  rw[s,add_pow_char_pow _ _ 2,mul_pow]
  unfold c g
  ring
 have j:c.natDegree=128:=Kt η Ih 7 (by decide) (by decide+kernel)
 have x:c≠0:=by intro n;rw[n,natDegree_zero] at j;omega
 have f:U.natDegree=max (256*v.natDegree+128) (256*p.natDegree):=by
  have m:(c*v^(2^8)).natDegree=256*v.natDegree+128:=by
   rw[natDegree_mul x (pow_ne_zero _ l),j,natDegree_pow,add_comm]
   rfl
  have o:(p^(2^8)).natDegree=256*p.natDegree:=natDegree_pow _ _
  rw[k]
  rcases lt_or_gt_of_ne (show (c*v^(2^8)).natDegree≠(p^(2^8)).natDegree by omega) with y|w
  ·rw[natDegree_add_eq_right_of_natDegree_lt y,o,max_eq_right (by omega)]
  ·rw[natDegree_add_eq_left_of_natDegree_lt w,m,max_eq_left (by omega)]
 have z:U≠0:=by intro n;rw[n,natDegree_zero] at f;omega
 have h:IsCoprime U (v^(2^8)):=by
  have r:IsCoprime (u^(2^8)) (v^(2^8)):=d.pow
  obtain⟨a,b,t⟩:=r
  refine⟨a,b-a*M,?_⟩
  unfold U
  linear_combination t
 exact⟨S,p,⟨rfl,⟨8,rfl⟩,B,l,z,d,h,add_linear _ _,add_linear _ _,q,k,A,f⟩,
  rfl,rfl,rfl⟩
lemma l2q[IsAlgClosed F](η:BF64 →+* F)(M B J D:F[X])(μ:F)
  (m:M=linear η Ih+(linear η FY)^(2^8))
  (deg:M.natDegree=2097152)(c:D≠0)(n:J≠0)
  (k:M≠0)(l:μ≠0)
  (h:B.natDegree<=424000)
  (d:J=M*D+C μ*B)(zero: ∀ i,i<8->Ny (2^i) J D=0):
  ∃ (S:Source F)(p g:F[X]),edr S η p/\g≠0 /\
   J=g*S.J^(2^8)/\D=g*S.e^(2^8)/\S.U.natDegree+g.natDegree=B.natDegree:=by
 obtain⟨g,u,v,gn,un,vn,XA,hj,hd⟩:=iHa J D n c 8 zero
 have o:(C μ*B).natDegree<(M*D).natDegree:=by
  rw[natDegree_C_mul l,natDegree_mul k c,deg];omega
 have q:u.natDegree=v.natDegree+8192:=by
  have a:J.natDegree=(M*D).natDegree:=by
   rw[d,natDegree_add_eq_left_of_natDegree_lt o]
  rw[natDegree_mul k c,hj,hd,natDegree_mul gn (pow_ne_zero _ un),
   natDegree_mul gn (pow_ne_zero _ vn),natDegree_pow,natDegree_pow,deg] at a
  norm_num at a
  omega
 obtain⟨S,p,f,us,vs,hu⟩:=hA9 η u v M un vn XA q m
 have j:S.U*g=C μ*B:=by
  rw[hu]
  rw[hj,hd] at d
  linear_combination d+M*(g*v^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have b:=congrArg natDegree j
 rw[natDegree_mul f.un gn,natDegree_C_mul l] at b
 exact⟨S,p,g,f,gn,by rw[us,hj],by rw[vs,hd],b⟩
def ec2(L:Type) [Field L] [CharP L 2]:Prop:=
 ∀ {S:Source L}{η:BF64 →+* L}{p:L[X]}(f:edr S η p){R:Finset L},
  agz S R->8192<S.U.natDegree->3*R.card<=4550+S.U.natDegree
lemma lZo(L:Type) [Field L] [CharP L 2] [IsAlgClosed L]:ec2 L:=by
 intro S η p f R a _
 exact ML.ekT η f a
end
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.ujy
open umy ufC uqc
open Polynomial Fq DE
open ubQ (uj9 ujo)
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
section
lemma i4u(x:F)(J D:F[X])(k:ℕ)(b:Ny k J D≠0):
  J.rootMultiplicity x+D.rootMultiplicity x<=(Ny k J D).rootMultiplicity x+k:=by
 apply Nat.sub_le_iff_le_add.mp
 apply(le_rootMultiplicity_iff b).mpr
 have a (P:F[X]):(X-C x)^(P.rootMultiplicity x-k)∣hasseDeriv k P:=by
  obtain⟨U,h⟩:=pow_rootMultiplicity_dvd P x
  have t:=u0x x U (P.rootMultiplicity x) k
  rwa [<-h] at t
 apply dvd_add
 ·have h:=mul_dvd_mul (pow_rootMultiplicity_dvd D x) (a J)
  rw[<-pow_add] at h
  exact(pow_dvd_pow _ (by omega)).trans h
 ·have h:=mul_dvd_mul (pow_rootMultiplicity_dvd J x) (a D)
  rw[<-pow_add] at h
  exact(pow_dvd_pow _ (by omega)).trans h
private lemma nqz{F:Type*} [Field F] [CharP F 2]{J D:F[X]}{x:F}
  (f:J≠0)(k:D≠0)(a:4∣J.rootMultiplicity x)(b:Ny 2 J D=0)
  (m:D.rootMultiplicity x=2):False:=by
 obtain⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have l:U.eval x≠0:=by
  intro h
  apply(rootMultiplicity_le_iff f x _).mp le_rfl
  rw[pow_succ]
  obtain⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain⟨d,hd⟩:=a
 let A:=(Polynomial.X-C x)^d
 have c:J=A^(2^2)*U:=by
  unfold A
  rw[<-pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have g:A^(2^2)≠0:=by intro n;rw[c,n,zero_mul] at f;contradiction
 unfold Ny at b
 rw[c,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),<-mul_add] at b
 have z:Ny 2 D U=0:=by
  unfold Ny
  have e:=(mul_eq_zero.mp b).resolve_left g
  linear_combination e
 have j:4∣D.rootMultiplicity x:=u7w x D U k l 1 (by omega) z
 omega
private lemma nqA(P:F[X])(x:F)(a:P≠0)(zero:P.rootMultiplicity x=0):P.eval x≠0:=
 fun t=>Nat.ne_of_gt ((rootMultiplicity_pos a).mpr t) zero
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
local notation (priority:=high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
lemma ehP(a c M W d v:F[X])(μ:F)(m:μ≠0)(p:W≠0)
  (j:d≠0)(e:(a*c).derivative=W)
  (b:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4)):
  ∃ U:F[X],M.derivative=C μ/\C μ*U^4=a^2*(C μ*(a*c)+W*M):=by
 have o:W.derivative=0:=by rw[<-e];exact dqQ _
 have g:=congrArg derivative b
 simp only[derivative_mul,derivative_C,derivative_add,dg3,ur4,
  zero_mul,mul_zero,zero_add,add_zero,o,e] at g
 have l:M.derivative=C μ:=by
  apply mul_left_cancel₀ (mul_ne_zero p (pow_ne_zero 4 j))
  linear_combination -g
 have n:C μ*C (μ⁻¹)=(1:F[X]):=by rw[<-map_mul,mul_inv_cancel₀ m,map_one]
 have f:C μ*(a*v)^4=d^4*(a^2*(C μ*(a*c)+W*M)):=by
  linear_combination -(a^2)*b- (a^2*W*M*d^4)*CharTwo.two_eq_zero (R:=F[X])
 have k:d∣a*v:=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine⟨C (μ⁻¹)*(a^2*(C μ*(a*c)+W*M)),?_⟩
  linear_combination C (μ⁻¹)*f-((a*v)^4)*n
 obtain⟨U,h⟩:=k
 rw[h,mul_pow] at f
 refine⟨U,l,mul_left_cancel₀ (pow_ne_zero 4 j) ?_⟩
 linear_combination f
private lemma nTI(x y:F[X]):(x+y)^4=x^4+y^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  <- pow_mul,<- pow_mul]
lemma ehR(a c M W P V n m H U:F[X])(μ:F)(o:μ≠0)
  (m0:M≠0)(l:M.derivative=C μ)
  (j:P=a*V^4+c*W^4)(e:(a*c).derivative=W)
  (b:P*n^12*m^7=a*M^11*H)
  (d:C μ*U^4=a^2*(C μ*(a*c)+W*M)):
  ∃ A:F[X],M^3*A=n^4*m^2*(a*V+W*U) /\
   C μ*A^4=(a*n)^4*(H*m).derivative:=by
 let B:=H*m
 let R:=n^4*m^2*(a*V+W*U)
 have f:=u9K a c M W P V n m H j e b
 change a^2*M^10*(M*B).derivative=_ at f
 rw[derivative_mul,l] at f
 rw[j] at b
 have g:C μ*R^4=(M^3)^4*((a*n)^4*B.derivative):=by
  dsimp only[R]
  rw[mul_pow,mul_pow,nTI,mul_pow,mul_pow]
  dsimp only[B] at f ⊢
  linear_combination W^4*n^16*m^8*d-a^2*M*n^4*f+C μ*a^3*n^4*m*b +
   (C μ*n^4*m*a^4*M^11*H)*CharTwo.two_eq_zero (R:=F[X])
 have p:C μ*C (μ⁻¹)=(1:F[X]):=by rw[<-map_mul,mul_inv_cancel₀ o,map_one]
 have k:M^3∣R:=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine⟨C (μ⁻¹)*((a*n)^4*B.derivative),?_⟩
  linear_combination C (μ⁻¹)*g-R^4*p
 obtain⟨A,h⟩:=k
 rw[h,mul_pow] at g
 refine⟨A,h.symm,mul_left_cancel₀ (pow_ne_zero 4 (pow_ne_zero 3 m0)) ?_⟩
 change (M^3)^4*(C μ*A^4)=(M^3)^4*((a*n)^4*B.derivative)
 linear_combination g
lemma ehQ(a c M W V n m U A u l:F[X])
  (d:M^3*A=n^4*m^2*(a*V+W*U))(b:(a*c).derivative=W)
  (j:V=a*l+c*u)(h:u.derivative=0)(g:l.derivative=0):
  M^2*(M*A).derivative=n^4*m^2*W*(u+U.derivative):=by
 have k:W.derivative=0:=by rw[<-b];exact dqQ _
 have f:M^2*(M*A)=n^4*m^2*(a^2*l+a*c*u+W*U):=by
  rw[j] at d
  linear_combination d
 have e:=congrArg derivative f
 rw[derivative_mul,ur4,zero_mul,zero_add] at e
 conv_rhs at e =>
  rw[derivative_mul,derivative_mul,ur4,dg3,zero_mul,mul_zero,
   zero_add,zero_mul,zero_add,derivative_add,derivative_add,derivative_mul,derivative_mul,b,
   derivative_mul,k,h,g,ur4]
 linear_combination e
end ProximityPrize.SubmissionBinaryLower.umy
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.umy
open Polynomial ujy uqc
open ubQ (uj9 ujo)
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
private lemma nVk(M B A J:F[X])(μ:F)
  (b:M.derivative=C μ)(a:J=(M*B).derivative):
  C μ*(A*B).derivative=A.derivative*J+(M*A).derivative*B.derivative:=by
 rw[a,derivative_mul,derivative_mul,derivative_mul,b]
 linear_combination -(A.derivative*M*B.derivative)*CharTwo.two_eq_zero (R:=F[X])
private lemma nVl(M B A a n m J W r:F[X])(μ:F)(x:F)
  (R:μ≠0)(md:M.derivative=C μ)(P:J=(M*B).derivative)
  (Q:J≠0)(H:W≠0)(g:M≠0)(j:a≠0)(f:n≠0)(u:m≠0)
  (G:m.rootMultiplicity x<=1)
  (T:C μ*A^4=(a*n)^4*B.derivative)
  (o:M^2*(M*A).derivative=n^4*m^2*W*r)
  (t:a^2*M^10*J=W^5*n^12*m^8)
  (b:ℕ)(s:b=0\/(b=40/\16<=B.rootMultiplicity x))
  (O:(A*B).derivative≠0):
  2*a.rootMultiplicity x+J.rootMultiplicity x+b<=5*(A*B).derivative.rootMultiplicity x:=by
 have N:A≠0:=by intro e;apply O;rw[e,zero_mul,derivative_zero]
 have D:C μ≠0:=C_ne_zero.mpr R
 have y:B.derivative≠0:=by
  intro e;apply mul_ne_zero D (pow_ne_zero 4 N)
  rw[T,e,mul_zero]
 have S:=congrArg (fun p:F[X]=>p.rootMultiplicity x) t
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 j) (pow_ne_zero 10 g)) Q),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 j) (pow_ne_zero 10 g)),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 H) (pow_ne_zero 12 f)) (pow_ne_zero 8 u)),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 H) (pow_ne_zero 12 f)),
   uiK _ j,uiK _ g,uiK _ H,
   uiK _ f,uiK _ u] at S
 have V:=congrArg (fun p:F[X]=>p.rootMultiplicity x) T
 rw[rootMultiplicity_mul (mul_ne_zero D (pow_ne_zero 4 N)),u08 _ R,
  uiK _ N,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero j f)) y),
  uiK _ (mul_ne_zero j f),rootMultiplicity_mul (mul_ne_zero j f)] at V
 have v:b=0\/(b=40/\15<=J.rootMultiplicity x/\15<=B.derivative.rootMultiplicity x):=by
  rcases s with hz|⟨c,hb⟩
  ·exact .inl hz
  have i:B≠0:=by intro e;rw[e,rootMultiplicity_zero] at hb;omega
  have q:=u6n (M*B) x (by rwa [<-P])
  rw[<-P,rootMultiplicity_mul (mul_ne_zero g i)] at q
  have w:=u6n B x y
  exact .inr ⟨c,by omega,by omega⟩
 let k:=(2*a.rootMultiplicity x+J.rootMultiplicity x+b+4)/5
 have l:(X-C x)^k∣A.derivative*J:=by
  by_cases d:A.derivative=0
  ·rw[d,zero_mul];exact dvd_zero _
  rw[<-le_rootMultiplicity_iff (mul_ne_zero d Q),rootMultiplicity_mul (mul_ne_zero d Q)]
  have dr:=u6n A x d
  dsimp only[k]
  rcases v with zero | v
  case inr=>omega
  by_cases ay:a.rootMultiplicity x=1
  ·by_cases U:n.rootMultiplicity x=0
   ·have jp:0<J.rootMultiplicity x:=by omega
    omega
   omega
  omega
 have z:(X-C x)^k∣(M*A).derivative*B.derivative:=by
  by_cases d:(M*A).derivative=0
  ·rw[d,zero_mul];exact dvd_zero _
  have U:n^4*m^2*W*r≠0:=by rw[<-o];exact mul_ne_zero (pow_ne_zero 2 g) d
  have dd:=congrArg (fun p:F[X]=>p.rootMultiplicity x) o
  rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 g) d),uiK _ g,
   rootMultiplicity_mul U,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 f)
     (pow_ne_zero 2 u)) H),rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 f) (pow_ne_zero 2 u)),
   uiK _ f,uiK _ u] at dd
  rw[<-le_rootMultiplicity_iff (mul_ne_zero d y),rootMultiplicity_mul (mul_ne_zero d y)]
  dsimp only[k]
  omega
 have h:=dvd_add l z
 rw[<-nVk M B A J μ md P,<-le_rootMultiplicity_iff (mul_ne_zero D O),
  rootMultiplicity_mul (mul_ne_zero D O),u08 _ R] at h
 dsimp only[k] at h
 omega
lemma fvT[IsAlgClosed F](M B A a n m J W r:F[X])(μ:F)
  (l:μ≠0)(H:M.derivative=C μ)(v:J=(M*B).derivative)
  (S:J≠0)(V:W≠0)(p:M≠0)(q:a≠0)(w:n≠0)(T:m≠0)
  (b:∀ x,m.rootMultiplicity x<=1)
  (o:C μ*A^4=(a*n)^4*B.derivative)
  (g:M^2*(M*A).derivative=n^4*m^2*W*r)
  (k:a^2*M^10*J=W^5*n^12*m^8)
  (c:Finset F)(u:∀ y∈c,16<=B.rootMultiplicity y)
  (sz:B.natDegree<M.natDegree)
  (z:12*a.natDegree+20*n.natDegree+21*B.natDegree<4*M.natDegree+160*c.card):
  M^2*A*J=B*(n^4*m^2*W*r):=by
 have j:(A*B).derivative=0:=by
  by_contra G
  let s:=a.roots.toFinset∪J.roots.toFinset∪c
  have Q (x:F)(_:x∈s):=nVl M B A a n m J W r μ x l H v S V p q w T (b x) o g k
    (if x∈c then 40 else 0) (by
     split
     ·exact .inr ⟨rfl,u x (by assumption)⟩
     ·exact .inl rfl) G
  have d:=Finset.sum_le_sum Q
  have D:(∑ x∈s,if x∈c then (40:ℕ) else 0)=c.card*40:=by
   rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul]
   have f:s.filter (fun x=>x∈c)=c:=by ext;simp[s];tauto
   rw[f]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,D,
   ujo a s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_left _ h)),
   ujo J s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_right _ h))] at d
  have U:=uj9 (A*B).derivative s
  have O:C μ≠0:=C_ne_zero.mpr l
  have N:A≠0:=by intro e;apply G;rw[e,zero_mul,derivative_zero]
  have t:B.derivative≠0:=by
   intro e;apply mul_ne_zero O (pow_ne_zero 4 N)
   rw[o,e,mul_zero]
  have P:=congrArg natDegree o
  rw[natDegree_C_mul l,natDegree_pow,natDegree_mul (pow_ne_zero 4 (mul_ne_zero q w)) t,
   natDegree_pow,natDegree_mul q w] at P
  have i:=natDegree_derivative_le B
  have ep:=(natDegree_derivative_le (A*B)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  have jd:J.natDegree=M.natDegree+B.derivative.natDegree:=by
   rw[v,derivative_mul,H,add_comm,natDegree_add_eq_left_of_natDegree_lt,natDegree_mul p t]
   rw[natDegree_C_mul l,natDegree_mul p t]
   omega
  omega
 rw[<-g,v]
 have e:(A*B).derivative=0:=j
 rw[derivative_mul] at e
 rw[derivative_mul,derivative_mul]
 linear_combination M^3*e-(M^3*B*A.derivative)*CharTwo.two_eq_zero (R:=F[X])
end ProximityPrize.SubmissionBinaryLower.umy
end
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.umy
open Polynomial ujy uqc
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
private lemma chd(p:F[X])(x:F)(b:p≠0)(m:ℕ)(a:m<=p.rootMultiplicity x):
 (X-C x)^m∣p:=(le_rootMultiplicity_iff b).mp a
private lemma nVr(a c W P V u l:F[X])(x:F)
  (κ:ℕ)(k:1<=κ)(d:a≠0)(f:c≠0)(s:W≠0)(m:P≠0)
  (g:P=a*V^4+c*W^4)(q:V=a*l+c*u)
  (e:κ<=c.rootMultiplicity x)(h:(X-C x)^κ∣l)
  (t:2<=a.rootMultiplicity x)(y:a.rootMultiplicity x+κ-1<=W.rootMultiplicity x)
  (w:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):u.eval x≠0:=by
 intro o
 have n:X-C x∣u:=dvd_iff_isRoot.mpr o
 have p:(X-C x)^(κ+1)∣V:=by
  rw[q]
  apply dvd_add
  ·rw[add_comm,pow_add];exact mul_dvd_mul (chd a x d 1 (by omega)) h
  ·rw[pow_succ];exact mul_dvd_mul (chd c x f _ e) n
 let j:=a.rootMultiplicity x+4*κ+1
 have b:(X-C x)^j∣P:=by
  rw[g]
  apply dvd_add
  ·have v:=(mul_dvd_mul (chd a x d _ le_rfl) (pow_dvd_pow_of_dvd p 4))
   rw[<-pow_mul,<-pow_add] at v
   exact(pow_dvd_pow _ (by unfold j;omega)).trans v
  ·have r:=mul_dvd_mul (chd c x f _ e) (pow_dvd_pow_of_dvd (chd W x s _ le_rfl) 4)
   rw[<-pow_mul,<-pow_add] at r
   exact(pow_dvd_pow _ (by unfold j;omega)).trans r
 rw[<-le_rootMultiplicity_iff m] at b
 dsimp only[j] at b
 omega
private lemma nVq(a c W M U:F[X])(x:F)(μ:F)
  (f:μ≠0)(k:c≠0)(n:W≠0)(g:M≠0)(h:a≠0)
  (d:C μ*U^4=a^2*(C μ*(a*c)+W*M))
  (mp:M.rootMultiplicity x=1)(j:2<=a.rootMultiplicity x)
  (l:1<=c.rootMultiplicity x)(o:2<=W.rootMultiplicity x):U.derivative.eval x=0:=by
 by_cases e:U=0
 ·rw[e,derivative_zero,eval_zero]
 have m:(X-C x)^5∣C μ*U^4:=by
  rw[d,show 5=2*2+1 by decide,pow_add,pow_mul]
  refine mul_dvd_mul (pow_dvd_pow_of_dvd (chd a x h _ j) 2) (dvd_add ?_ ?_)
  ·exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (chd c x k _ l) _) _
  ·exact dvd_mul_of_dvd_right (chd M x g 1 mp.ge) _
 rw[<-le_rootMultiplicity_iff (mul_ne_zero (C_ne_zero.mpr f) (pow_ne_zero 4 e)),
  rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr f) (pow_ne_zero 4 e)),
  uiK _ e,u08 μ f] at m
 obtain⟨b,hb⟩:=chd U x e 2 (by omega)
 rw[hb,derivative_mul,ur4,zero_mul,zero_add,eval_mul,eval_pow,eval_sub,
  eval_X,eval_C,sub_self,zero_pow (by decide:2≠0),zero_mul]
lemma mnx[IsAlgClosed F](a c W M P V u l n m H d v:F[X])(μ:F)(x:F)
  (z:μ≠0)(dn:d≠0)(k:a≠0)(cn:c≠0)(s:W≠0)(pn:P≠0)
  (o:M≠0)(j:n≠0)(t:m≠0)(hn:H≠0)(g:∀ y,m.rootMultiplicity y<=1)
  (r:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (N:P=a*V^4+c*W^4)(f:(a*c).derivative=W)
  (b:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u)(ud:u.derivative=0)(ld:l.derivative=0)
  (T:Finset F)(O:∀ y∈T,16<=(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (w:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*T.card)
  (mp:M.rootMultiplicity x=1)(S:n.rootMultiplicity x=0)
  (bp:H.rootMultiplicity x+m.rootMultiplicity x=1)
  (κ:ℕ)(kt:κ+2*m.rootMultiplicity x=3)
  (cd:κ<=c.rootMultiplicity x)(lp:(X-C x)^κ∣l)
  (wd:a.rootMultiplicity x+κ-1<=W.rootMultiplicity x)
  (pp:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):
  a.rootMultiplicity x<=1:=by
 by_contra! h
 have sm:=g x
 obtain⟨U,md,form⟩:=ehP a c M W d v μ z s dn f r
 obtain⟨A,rel,ae⟩:=ehR a c M W P V n m H U μ z o md N f b form
 have dl:=ehQ a c M W V n m U A u l rel f vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have G:B≠0:=mul_ne_zero hn t
 have bo:B.rootMultiplicity x=1:=by rw[show B=H*m from rfl,rootMultiplicity_mul G,bp]
 have bx:B.derivative.eval x≠0:=drJ B x G bo
 have bd:B.derivative≠0:=fun e=>bx (by rw[e,eval_zero])
 have q:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero k j)) bd
  rw[<-ae,e,zero_pow (by decide:4≠0),mul_zero]
 have Q:a^2*M^10*J=W^5*n^12*m^8:=u9K a c M W P V n m H N f b
 have D:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 s) (pow_ne_zero 12 j)) (pow_ne_zero 8 t)
 have R:J≠0:=fun e=>D (by rw[<-Q,e,mul_zero])
 have ev:=fvT M B A a n m J W (u+U.derivative) μ z md rfl R s o k j t g ae dl Q T O sz w
 have uv:=nVr a c W P V u l x κ (by omega) k cn s pn N vp cd lp h wd pp
 have Uv:=nVq a c W M U x μ z cn s o k form mp h (by omega) (by omega)
 have rv:(u+U.derivative).eval x≠0:=by rw[eval_add,Uv,add_zero];exact uv
 have rn:u+U.derivative≠0:=fun e=>rv (by rw[e,eval_zero])
 have i:=mul_ne_zero (mul_ne_zero (pow_ne_zero 4 j) (pow_ne_zero 2 t)) s
 have eq:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ev
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 o) q) R),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 o) q),uiK _ o,
  rootMultiplicity_mul (mul_ne_zero G (mul_ne_zero i rn)),rootMultiplicity_mul (mul_ne_zero i rn),
  rootMultiplicity_mul i,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 j) (pow_ne_zero 2 t)),
  uiK _ j,uiK _ t,rootMultiplicity_eq_zero rv,mp,S,bo] at eq
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ae
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr z) (pow_ne_zero 4 q)),
  u08 _ z,uiK _ q,
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero k j)) bd),
  uiK _ (mul_ne_zero k j),rootMultiplicity_mul (mul_ne_zero k j),
  rootMultiplicity_eq_zero bx,S] at ao
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) Q
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 k) (pow_ne_zero 10 o)) R),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 k) (pow_ne_zero 10 o)),
  rootMultiplicity_mul D,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 s) (pow_ne_zero 12 j)),
  uiK _ k,uiK _ o,uiK _ s,
  uiK _ j,uiK _ t,S,mp] at jo
 omega
end ProximityPrize.SubmissionBinaryLower.umy
end UnitZSimple60
section UnitZMiss63
section EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N jF)
open ubi ubw NQ
open lY lY.kA lY.pX
open Hv Fl ueD ujV
open ubQ (uj9 ujo)
open Ef (HV)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open ujy
variable {F:Type} [Field F] [CharP F 2]
lemma mlg[IsAlgClosed F](a c W M P V u l n m H d v:F[X])(μ:F)(x:F)
  (N:μ≠0)(dn:d≠0)(j:a≠0)(cn:c≠0)(o:W≠0)(pn:P≠0)
  (q:M≠0)(r:n≠0)(t:m≠0)(hn:H≠0)(h:∀ y,m.rootMultiplicity y<=1)
  (g:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (R:P=a*V^4+c*W^4)(b:(a*c).derivative=W)
  (f:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u)(ud:u.derivative=0)(ld:l.derivative=0)
  (O:Finset F)(z:∀ y∈O,16<=(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (k:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*O.card)
  (np:n.eval x≠0)(Q:(H*m).eval x=0)(db:(H*m).derivative.eval x≠0):
  M.eval x=0:=by
 by_contra D
 obtain⟨U,md,form⟩:=ehP a c M W d v μ N o dn b g
 obtain⟨A,rel,ae⟩:=ehR a c M W P V n m H U μ N q md R b f form
 have dl:=ehQ a c M W V n m U A u l rel b vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn t
 have w:B.derivative.eval x≠0:=db
 have bd:B.derivative≠0:=fun e=>w (by rw[e,eval_zero])
 have wa:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero j r)) bd
  rw[<-ae,e,zero_pow (by decide:4≠0),mul_zero]
 have G:a^2*M^10*J=W^5*n^12*m^8:=u9K a c M W P V n m H R b f
 have s:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 o) (pow_ne_zero 12 r)) (pow_ne_zero 8 t)
 have S:J≠0:=fun e=>s (by rw[<-G,e,mul_zero])
 have ev:=fvT M B A a n m J W (u+U.derivative) μ N md rfl S o q j r t h ae dl G O z sz k
 have T:J.eval x≠0:=by
  unfold J
  rw[derivative_mul,eval_add,eval_mul,show B.eval x=0 from Q,mul_zero,zero_add,eval_mul]
  exact mul_ne_zero D w
 have i:A.eval x=0:=by
  have e:=congrArg (eval x) ev
  simp only[eval_mul,eval_pow,show B.eval x=0 from Q,zero_mul] at e
  exact(mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right T)).resolve_left (pow_ne_zero _ D)
 have ax:a.eval x=0:=by
  have e:=congrArg (eval x) ae
  rw[eval_mul,eval_pow,i,zero_pow (by decide:4≠0),mul_zero,eval_mul,eval_pow,eval_mul] at e
  exact(mul_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e.symm).resolve_right w))).resolve_right np
 have wb:0<a.rootMultiplicity x:=(rootMultiplicity_pos j).mpr ax
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) G
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 j) (pow_ne_zero 10 q)) S),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 j) (pow_ne_zero 10 q)),
  uiK _ j,uiK _ q,
  rootMultiplicity_mul s,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 o) (pow_ne_zero 12 r)),
  uiK _ o,uiK _ r,uiK _ t,
  rootMultiplicity_eq_zero D,rootMultiplicity_eq_zero T] at jo
 have d:=u6n (a*c) x (b.symm ▸ o)
 rw[b,rootMultiplicity_mul (mul_ne_zero j cn)] at d
 omega
lemma l6e{D:kA}(S:pX D)
  (g:D.gj 1=0)
  (R T:E)
  (f:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(o:H≠0)(B:uog D=uof D*H)
  (h:ℕ)(P:8*(D.W_F-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (O:D.n1+h<=424000)(U:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (e:(ufV D 3).card=D.n3)(J:∀ x∈ufV D 3,16<=H.rootMultiplicity x)
  (x:L)(V:(H*uhp (ufV D 1)).eval x=0)
  (db:(H*uhp (ufV D 1)).derivative.eval x≠0):
  (jF.map ι).eval x=0:=by
 by_contra w
 have none:∀i:I,ι (BinaryIRSProfile.domain i)≠x:=by
  intro j hj
  apply w
  rw[<- hj]
  apply(rootMultiplicity_pos aPg).mp
  rw[uup]
  decide
 let i:I:=Classical.arbitrary I
 have b:∀ p:K[X],p≠0->p.map ι≠0:=
  fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have q:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
  b _ (uoi S g (D.y i)).2.2.2.1
 obtain⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S g R T f
 obtain⟨d,v,dn,form⟩:=nform (D.y i)
 obtain⟨_,aRY,wn,_,_,res⟩:=uoi S g (D.y i)
 let c:=(D.gj 0+D.gj 2*C (D.y i^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.ahV (D.y i) 2).comp (X^2)).map ι
 let l:=((D.ahV (D.y i) 0).comp (X^2)).map ι
 let M:=jF.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have Q:n≠0:=ulM _
 have z:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have G:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[<-Polynomial.map_mul,derivative_map,aRY]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have F:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have A:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul o z,urI,utz,boz]
  have G:=u5z D o B
  omega
 have r (x:L)(w:x∈ufV D 3):16<=(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero o z)]
  exact(J x w).trans (Nat.le_add_right _ _)
 have k:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(ufV D 3).card:=by
  rw[e]
  unfold n m M a
  rw[natDegree_mul o z,urI,urI,u3S,utz,boz]
  have aa:=dOc D
  have G:=u5z D o B
  omega
 have np:n.eval x≠0:=by
  intro N
  have s:0<n.rootMultiplicity x:=(rootMultiplicity_pos Q).mpr N
  unfold n at s
  rw[uqa,ite_eq_right (u5y none D 0)] at s
  omega
 apply w
 exact mlg a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  x m0 (b d dn) (biA D) q (b _ wn) (cfh D) aPg Q z o
  md G rr gg B rfl du F _ r A k np V db
end ProximityPrize.SubmissionBinaryLower.umy
end
end EarlierProof
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial Fq DE ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F}{η:BF64 →+* F}{p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
def ec4(L:Type) [Field L] [CharP L 2]:Prop:=
 ∀ {S:Source L}{η:BF64 →+* L}{p:L[X]}(f:edr S η p){R:Finset L},
  agz S R->4*R.card<=512+3*S.U.natDegree/\5*R.card<=1024+3*S.U.natDegree/\6*R.card<=1536+3*S.U.natDegree
lemma lOT[IsAlgClosed F](wo:ec4 F)(η:BF64 →+* F)(M B J D:F[X])(μ:F)
  (eq:M=linear η Ih+(linear η FY)^(2^8))
  (deg:M.natDegree=2097152)(jn:J≠0)(mn:M≠0)(nn:μ≠0)
  (h:ℕ)(s R:Finset F)
  (l exc:Finset F)(wH:Disjoint s exc)(wD:Disjoint (s∪exc) l)
  (c:Finset F)(wq:Disjoint ((s∪exc)∪l) c)
  (ww: ∀ x∈c,4<=B.rootMultiplicity x)
  (bn:B≠0)(wf:D=B.derivative)(wv: ∀ x∈l,16<=B.rootMultiplicity x)
  (bd:B.natDegree<=s.card+h)
  (wp:s.card+h<=424000)
  (ws:D.derivative=0)
  (id:J=M*D+C μ*B)(zero: ∀ i,i<8->Ny (2^i) J D=0)
  (wk: ∀ x∈R,M.eval x=0/\B.eval x=0/\D.eval x≠0)
  (wh: ∀ x∈s,x∉R->4<=B.rootMultiplicity x)
  (we:∀ x,B.eval x=0->D.eval x≠0->M.eval x=0)
  (wb:∀ x∈(s∪exc)∪l,M.eval x=0)
  (first: ∀ x∈s∪exc,x∉R->B.eval x=0/\D.eval x=0):
  R.card=0 \/
   (s.card+2*exc.card+16*l.card+2*c.card<=512+h /\
    2*s.card+2*exc.card+16*l.card+2*c.card<=1024+h /\
    3*s.card+2*exc.card+16*l.card+2*c.card<=1536+h /\
    3*s.card+2*exc.card+16*l.card+2*c.card+3*R.card<=13650+h):=by
 by_cases wi:R.card=0
 ·omega
 obtain⟨x,A⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero wi)
 have dn:D≠0:=by intro n;apply(wk _ A).2.2;rw[n,eval_zero]
 obtain⟨S,p,g,f,gn,hj,hd,dy⟩:=l2q η M B J D μ eq deg dn jn mn nn (bd.trans wp) id zero
 have wm:agz S R:=by
  intro y G
  obtain⟨m,b,d⟩:=wk y G
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,m,b,zero_mul,mul_zero,add_zero]
  rw[hd,eval_mul,eval_pow] at d
  have ge:=(mul_ne_zero_iff.mp d).1
  have en:S.e.eval y≠0:=by intro n;apply d;rw[n,zero_pow (by decide:(2:ℕ)^8≠0),mul_zero]
  rw[hj,eval_mul,eval_pow] at j
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ge)
  have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
   rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
   linear_combination -((linear η FY)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
  exact⟨j0,by rw[hs,eval_add,eval_mul,eval_pow,eval_pow,m,j0,zero_mul,
   zero_pow (by decide:(2:ℕ)^8≠0),add_zero],en⟩
 have gd:g.derivative=0:=by
  have ep:S.e^(2^8)≠0:=by
   intro ez
   exact dn (by rw[hd,ez,mul_zero])
  have pd:(S.e^(2^8)).derivative=0:=by
   rw[derivative_pow]
   have cast:((2^8:ℕ):F)=0:=by rw[Nat.cast_pow,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_pow (by decide:(8:ℕ)≠0)]
   rw[cast,C_0,zero_mul,zero_mul]
  rw[hd,derivative_mul,pd,mul_zero,add_zero] at ws
  exact(mul_eq_zero.mp ws).resolve_right ep
 have wx (y:F)(G:y∈(s∪exc) \ R):0< g.rootMultiplicity y:=by
  obtain⟨ins,out⟩:=Finset.mem_sdiff.mp G
  obtain⟨b,d⟩:=first y ins out
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,d,b,mul_zero,mul_zero,add_zero]
  apply(rootMultiplicity_pos gn).mpr
  by_contra ng
  change g.eval y≠0 at ng
  rw[hj,eval_mul,eval_pow] at j
  rw[hd,eval_mul,eval_pow] at d
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ng)
  have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d).resolve_left ng)
  obtain⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have wn (y:F)(G:y∈(s∪exc) \ R):2<=g.rootMultiplicity y:=by
  have gv:g.IsRoot y:=(rootMultiplicity_pos gn).mp (wx y G)
  obtain⟨q,hq⟩:=dvd_iff_isRoot.mpr gv
  have qv:=congrArg (eval y) gd
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] at qv
  rw[le_rootMultiplicity_iff gn,_root_.sq,hq]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr qv)
 have P (y:F)(k:ℕ)(G:k+1<=B.rootMultiplicity y):k<=g.rootMultiplicity y:=by
  have wg:k<=D.rootMultiplicity y:=by
   rw[wf]
   have d':=u6n B y (by rwa [<- wf])
   omega
  have wy:k<=J.rootMultiplicity y:=by
   rw[le_rootMultiplicity_iff jn,id]
   exact dvd_add (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff dn).mp wg) _)
    (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp (by omega)) _)
  by_contra ng
  have e0:S.e.eval y=0:=by
   by_contra nz
   have ed:(S.e^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.en)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only[eval_pow] using (show (S.e^(2^8)).eval y=0 from r))
   rw[hd,rootMultiplicity_mul (show g*S.e^(2^8)≠0 by rwa [<- hd]),ed] at wg
   omega
  have j0:S.J.eval y=0:=by
   by_contra nz
   have ed:(S.J^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.jn)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only[eval_pow] using (show (S.J^(2^8)).eval y=0 from r))
   rw[hj,rootMultiplicity_mul (show g*S.J^(2^8)≠0 by rwa [<- hj]),ed] at wy
   omega
  obtain⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have o (y:F):g.rootMultiplicity y%2=0:=by
  by_contra ne
  exact(hC4 g y gn (by omega)).1 gd
 have O (y:F)(G:y∈l):16<=g.rootMultiplicity y:=by
  have r:=P y 15 (wv y G)
  have:=o y
  omega
 have N (y:F)(G:y∈c):4<=g.rootMultiplicity y:=by
  have r:=P y 3 (ww y G)
  have:=o y
  omega
 have wA (y:F)(G:y∈(s∪exc) \ R):
   2+(if y∈s then 2 else 0)<=g.rootMultiplicity y:=by
  split
  next hh=>
   have r:=P y 3 (wh y hh (Finset.mem_sdiff.mp G).2)
   have:=o y
   omega
  next=>exact wn y G
 have wt:Disjoint ((s∪exc) \ R) l:=
  Finset.disjoint_left.mpr fun _ G ht=>Finset.disjoint_left.mp wD (Finset.mem_sdiff.mp G).1 ht
 let U:=S.U.roots.toFinset
 let T:=U.filter (fun x=>M.eval x=0)
 have uc:U.card=S.U.natDegree:=by
  unfold U
  rw[Multiset.toFinset_card_of_nodup (nodup_roots (ML.gzn η f)),
   IsAlgClosed.card_roots_eq_natDegree]
 have uz (x:F)(A:x∈U):S.U.eval x=0:=
  (mem_roots f.un).mp (Multiset.mem_toFinset.mp A)
 have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
  rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
  linear_combination -((linear η FY)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have ext:agz S T:=by
  intro x A
  obtain⟨mem,me⟩:=Finset.mem_filter.mp A
  have ue:=uz x mem
  have jx:S.J.eval x=0:=by
   rw[hs,eval_add,eval_mul,me,zero_mul,zero_add,eval_pow] at ue
   exact eq_zero_of_pow_eq_zero ue
  refine⟨jx,ue,?_⟩
  intro ex
  obtain⟨a,b,h⟩:=f.red
  have z:=congrArg (eval x) h
  simp only[eval_add,eval_mul,jx,ex,mul_zero,add_zero,eval_one] at z
  exact zero_ne_one z
 have wG:R⊆T:=by
  intro x A
  exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots f.un).mpr (wm x A).2.1),(wk x A).1⟩
 have tr:=Finset.card_le_card wG
 have ts:T⊆U:=Finset.filter_subset _ _
 have H:(U \ T).card=S.U.natDegree-T.card:=by
  rw[Finset.card_sdiff_of_subset ts,uc]
 have us:=Finset.card_le_card ts
 have bz (x:F)(A:x∈U):B.eval x=0:=by
  apply(mul_eq_zero.mp (show μ*B.eval x=0 from ?_)).resolve_left nn
  have z:=congrArg (eval x) id
  have e:=uz x A
  rw[hs,eval_add,eval_mul,eval_pow,eval_pow] at e
  rw[hj,hd,eval_mul,eval_pow,eval_add,eval_mul,eval_mul,eval_pow,eval_mul,eval_C] at z
  linear_combination -z+g.eval x*e-(M.eval x*g.eval x*S.e.eval x^(2^8))*CharTwo.two_eq_zero (R:=F)
 have wj (x:F)(A:x∈U \ T):2<=g.rootMultiplicity x:=by
  obtain⟨mem,H⟩:=Finset.mem_sdiff.mp A
  have ne:M.eval x≠0:=fun e=>H (Finset.mem_filter.mpr ⟨mem,e⟩)
  have dx:D.eval x=0:=by by_contra wC;exact ne (we x (bz x mem) wC)
  have jx:J.eval x=0:=by rw[id,eval_add,eval_mul,eval_mul,dx,bz x mem,mul_zero,mul_zero,add_zero]
  have wI:0<g.rootMultiplicity x:=by
   apply(rootMultiplicity_pos gn).mpr
   by_contra wz
   rw[hj,eval_mul,eval_pow] at jx
   rw[hd,eval_mul,eval_pow] at dx
   have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp dx).resolve_left wz)
   have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp jx).resolve_left wz)
   obtain⟨a,b,r⟩:=f.red
   have z:=congrArg (eval x) r
   simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at z
   exact zero_ne_one z
  have:=o x
  omega
 let V:=U \ T
 have wu:Disjoint (((s∪exc) \ R)∪l) (c∪V):=by
  refine Disjoint.mono_left (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)) ?_
  apply Finset.disjoint_union_right.mpr
  refine⟨wq,Finset.disjoint_left.mpr ?_⟩
  intro x A hm
  obtain⟨a,b⟩:=Finset.mem_sdiff.mp hm
  exact b (Finset.mem_filter.mpr ⟨a,wb x A⟩)
 have wB (x:F)(A:x∈c∪V):
   2+(if x∈c∩V then 2 else 0)<=g.rootMultiplicity x:=by
  by_cases a:x∈c
  ·have:=N x a;split<;>omega
  have:=wj x ((Finset.mem_union.mp A).resolve_left a)
  simp[a,this]
 have W:=uj9 g ((((s∪exc) \ R)∪l)∪(c∪V))
 rw[Finset.sum_union wu,Finset.sum_union wt] at W
 have wl:=Finset.card_le_card (show R∩(s∪exc)⊆R from Finset.inter_subset_left)
 have Q:=(Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum wA) (Finset.sum_le_sum O))
    (Finset.sum_le_sum wB)).trans W
 simp only[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,<-Finset.sum_filter] at Q
 have wE:((s∪exc) \ R).filter (fun y=>y∈s)=s \ R:=by ext;simp;tauto
 have wF:(c∪V).filter (fun x=>x∈c∩V)=c∩V:=by ext;simp;tauto
 rw[wE,wF,Finset.card_sdiff,Finset.card_sdiff,Finset.card_union_of_disjoint wH] at Q
 have wr:=Finset.card_union_add_card_inter c V
 change V.card=S.U.natDegree-T.card at H
 have wc:=Finset.card_le_card (show R∩s⊆R from Finset.inter_subset_left)
 have wd:=Finset.card_le_card (show R∩s⊆s from Finset.inter_subset_right)
 obtain⟨a4M,low,high⟩:=wo f ext
 have wa:=ML.ekT η f ext
 right
 clear*-Q wl wc wd tr a4M low high wa dy wr H uc us bd
 omega
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
end UnitZMiss63
section UnitZGlobal60
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N jF)
open ubi ubw NQ
open lY lY.kA lY.pX
open Hv Fl ueD ujV
open ubQ (uj9 ujo)
open Ef (HV)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
lemma mmC{D:kA}(S:pX D)
  (o:D.gj 1=0)
  (R T:E)
  (j:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(B:H≠0)(P:uog D=uof D*H)
  (h:ℕ)(wc:8*(D.W_F-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (wb:D.n1+h<=424000)(wd:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (s:(ufV D 3).card=D.n3)(wa:∀ x∈ufV D 3,16<=H.rootMultiplicity x)
  (i:I)
  (b:(D.k i=1/\H.rootMultiplicity (ufu i)=0)\/
    (D.k i=2/\H.rootMultiplicity (ufu i)=1)):
  ((D.gj 2).map ι).rootMultiplicity (ufu i)<=1 /\
    (D.k i=2->((D.gj 2).map ι).rootMultiplicity (ufu i)=0):=by
 have e:∀ p:K[X],p≠0->p.map ι≠0:=
  fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S o R T j (D.y i) (ufu i)
 dsimp only at hu
 have hM:(jF.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[hM,mul_one] at hu
 obtain⟨hmod,hm_ge,h1,aXr⟩:=hu
 have q:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have hL:(X-C (ufu i))^(2*D.k i)∣((D.ahV (D.y i) 0).comp (X^2)).map ι:=by
  rw[q]
  simpa only[Fin.val_zero,Nat.sub_zero] using
   u8D (D.upQ i 0).1
 have hB:(X-C (ufu i))^(2*(D.k i-2))∣((D.ahV (D.y i) 2).comp (X^2)).map ι:=
  u8D (D.upQ i 2).1
 have g:=cLR S o (D.y i) (ufu i) (2*D.k i) (2*(D.k i-2)) hL hB
 have w:(X-C (ufu i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
  have A:=u2U D o i
  have F:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
   rw[<- map_pow];ring
  rw[F] at A
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) A
  rw[q]
  simpa only[Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have z:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
  e _ (uoi S o (D.y i)).2.2.2.1
 have f:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (ufu i):=
  (Polynomial.le_rootMultiplicity_iff z).mpr w
 obtain⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S o R T j
 obtain⟨d,v,dn,form⟩:=nform (D.y i)
 obtain⟨_,aRY,wn,_,_,res⟩:=uoi S o (D.y i)
 let c:=(D.gj 0+D.gj 2*C (D.y i^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.ahV (D.y i) 2).comp (X^2)).map ι
 let l:=((D.ahV (D.y i) 0).comp (X^2)).map ι
 let M:=jF.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have Q:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have V:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only[Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[<-Polynomial.map_mul,derivative_map,aRY]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have U:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul B Q,urI,utz,boz]
  have V:=u5z D B P
  omega
 have J (x:L)(hx:x∈ufV D 3):16<=(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero B Q)]
  exact(wa x hx).trans (Nat.le_add_right _ _)
 have G:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(ufV D 3).card:=by
  rw[s]
  unfold n m M a
  rw[natDegree_mul B Q,urI,urI,u3S,utz,boz]
  have O:=dOc D
  have V:=u5z D B P
  omega
 have r:=cME D B P i
 have nz:n.rootMultiplicity (ufu i)=0:=by
  unfold n
  rw[uxS,ite_eq_right (by clear*-b;omega)]
 have bz:H.rootMultiplicity (ufu i)+m.rootMultiplicity (ufu i)=1:=by
  unfold m;rw[uxS];clear*-b;split<;>omega
 have kt:2*D.k i-1+2*m.rootMultiplicity (ufu i)=3:=by
  unfold m;rw[uxS];clear*-b;split<;>omega
 have N:(D.ResY.map ι).rootMultiplicity (ufu i)=a.rootMultiplicity (ufu i)+4*(2*D.k i-1):=by
  unfold a;clear*-r g b;split_ifs at r<;>omega
 have O:=mnx a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  (ufu i) m0 (e d dn) (biA D) z (e _ wn) (cfh D) aPg nn Q B
  md V rr gg P rfl du dl _ J U G hM nz bz _ kt f
  ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hL) (by unfold a W;clear*-hmod hm_ge h1 aXr g f r N b;omega) N
 refine⟨O,?_⟩
 intro hk
 unfold a at O N
 rw[hk] at g N f
 clear*-g N f hmod hm_ge h1 aXr r hk O b;omega
end ProximityPrize.SubmissionBinaryLower.umy
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial Fq DE ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open umy
private lemma m98(j k:ℕ)(d:5<=k)(c:k<8)(b:2^k∣j)(a:cph 1 j):2^k+64<=j:=by
 obtain⟨_,w,_,e,g,_⟩:=a
 interval_cases k<;>norm_num at b ⊢<;>omega
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
namespace ProximityPrize.SubmissionBinaryLower.ujy
open umy Fq
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N jF)
open ubi ubw NQ
open lY lY.kA lY.pX
open Hv Fl ueD ujV
open ubQ (uj9 ujo)
open Ef (HV)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
noncomputable def ehU (D:kA)(H:L[X]):Finset L:=
 let B:=H*uhp (ufV D 1)
 (Finset.univ.map ufu).filter (fun x=>B.eval x=0/\B.derivative.eval x≠0)
lemma mf7{D:kA}(S:pX D)
  (k:D.gj 1=0)
  (R T:E)
  (j:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(s:H≠0)(r:uog D=uof D*H)
  (a:Finset L)(c: ∀ x∈a,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) /\
   ((D.gj 2).map ι).eval x=0/\((D.gj 0).map ι).eval x=0):
  ((∑ i,H.rootMultiplicity (ufu i))+4*a.card<=H.natDegree) /\
  (∀ x∈a,4<=H.rootMultiplicity x):=by
 let b:=Finset.univ.map ufu
 have n:Disjoint b a:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h o
  obtain⟨i,_,hi⟩:=Finset.mem_map.mp h
  exact(c x o).1 i hi
 have f (x:L)(o:x∈a):4<=H.rootMultiplicity x:=by
  obtain⟨away,ax,cx⟩:=c x o
  have g: ∀ i,ufu i≠x:=away
  have e:=fwV D s r x
  rw[u5P x away,ite_eq_right (u5y g D 0),
    ite_eq_right (u5y g D 1),mul_zero,add_zero,add_zero,add_zero] at e
  have u:=u1L S k R T j 0 x
  dsimp only at u
  have l:=cLR S k 0 x 0 0 (by simp) (by simp)
  simp only[mul_zero,add_zero] at l
  have p:=(Polynomial.map_ne_zero_iff ι.injective).mpr D.GV
  have q:=(Polynomial.map_ne_zero_iff ι.injective).mpr
   (uoi S k 0).2.2.2.1
  have t:=(rootMultiplicity_pos p).mpr (show ((D.gj 2).map ι).IsRoot x from ax)
  have v:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
   apply(rootMultiplicity_pos q).mpr
   simpa [Polynomial.IsRoot] using cx
  have w:=u.2.1
  omega
 refine⟨?_,f⟩
 have m:=Finset.sum_le_sum f
 rw[Finset.sum_const,smul_eq_mul] at m
 have d:=uj9 H (b∪a)
 rw[Finset.sum_union n] at d
 unfold b at d
 rw[Finset.sum_map] at d
 omega
private lemma hIy{F:Type*} [Field F] [CharP F 2](p:F[X])(x:F)(n:p≠0)
  (b:p.rootMultiplicity x%2=1):
  p.derivative≠0/\p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let a:=Polynomial.X-C x
 obtain⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd n x
 have k:g.eval x≠0:=fun z=>gd (dvd_iff_isRoot.mpr z)
 have l:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at b
  omega
 have mp:m-1+1=m:=by change m%2=1 at b;omega
 let H:=C (m:F)*g+a*g.derivative
 have f:H.eval x≠0:=by
  simpa [H,a,eval_add,eval_mul] using (mul_ne_zero l k)
 have c:H≠0:=fun z=>f (by simp[z])
 have h:p.derivative=a^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*a^(m-1)*g+a^m*g.derivative=_
  conv_lhs=>arg 2;arg 1;rw[<-mp,pow_succ]
  unfold H
  ring
 have j:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) c
 refine⟨j,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) c),
  rootMultiplicity_eq_zero f]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
private lemma k3F{D:kA}(S:pX D)
  (c:D.gj 1=0)(cap: ∀ i,D.k i<=3)
  (R T:E)
  (d:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(x:H≠0)(v:uog D=uof D*H)
  (i:I)(t:D.k i=1):H.rootMultiplicity (ufu i)≠1:=by
 intro h
 have a: ∀ p:K[X],p≠0->p.map ι≠0:=
  fun p z=>(Polynomial.map_ne_zero_iff ι.injective).mpr z
 have o:=u1L S c R T d (D.y i) (ufu i)
 dsimp only at o
 have m:(jF.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[m,mul_one] at o
 obtain⟨hmod,hm_ge,h1,aXr⟩:=o
 have f:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have b:(X-C (ufu i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
  have e:=u2U D c i
  have n:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
   rw[<- map_pow];ring
  rw[n] at e
  have w:=_root_.map_dvd (Polynomial.mapRingHom ι) e
  rw[f]
  simpa only[Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using w
 have l:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
  a _ (uoi S c (D.y i)).2.2.2.1
 have r:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (ufu i):=
  (Polynomial.le_rootMultiplicity_iff l).mpr b
 have s:=mul_ne_zero x (ulM (ufV D 1))
 have u:=mul_ne_zero aPg s
 have q:(jF.map ι*(H*uhp (ufV D 1))).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul u,m,rootMultiplicity_mul s,uxS,t,h]
  decide
 have j:=(hIy _ (ufu i) u (by rw[q])).2
 rw[q] at j
 change (aJC D H).rootMultiplicity (ufu i)+1=3 at j
 have g:=(uzj S c v).2 (ufu i)
 simp only[utL,t,one_ne_zero,↓reduceIte,m,mul_one,add_zero,bgO] at g
 omega
private lemma l7b{F:Type*} [Field F] [CharP F 2]{J D:F[X]}{x:F}
  (f:J≠0)(k:D≠0)(a:4∣J.rootMultiplicity x)(b:Ny 2 J D=0)
  (m:D.rootMultiplicity x=2):False:=by
 obtain⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have l:U.eval x≠0:=by
  intro h
  apply(rootMultiplicity_le_iff f x _).mp le_rfl
  rw[pow_succ]
  obtain⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain⟨d,hd⟩:=a
 let A:=(Polynomial.X-C x)^d
 have c:J=A^(2^2)*U:=by
  unfold A
  rw[<-pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have g:A^(2^2)≠0:=by intro n;rw[c,n,zero_mul] at f;contradiction
 unfold Ny at b
 rw[c,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),<-mul_add] at b
 have z:Ny 2 D U=0:=by
  unfold Ny
  have e:=(mul_eq_zero.mp b).resolve_left g
  linear_combination e
 have j:4∣D.rootMultiplicity x:=u7w x D U k l 1 (by omega) z
 omega
private lemma k3E{D:kA}(S:pX D)
  (b:D.gj 1=0)(R T:E)
  (a:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(l:H≠0)(j:uog D=uof D*H)
  (m:Ny 2 (aJC D H) (H*uhp (ufV D 1)).derivative=0)
  (i:I)(f:D.k i=1):H.rootMultiplicity (ufu i)≠2:=by
 intro h
 have n:(jF.map ι).rootMultiplicity (ufu i)=1:=uup i
 have e:=mul_ne_zero l (ulM (ufV D 1))
 have d:(H*uhp (ufV D 1)).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul e,h,uxS,f]
  decide
 obtain⟨dn,t⟩:=hIy _ (ufu i) e (by rw[d])
 obtain⟨jn,g⟩:=uzj S b j
 have u:=g (ufu i)
 have c:=(u1L S b R T a (D.y i) (ufu i)).1
 simp only[utL,f,one_ne_zero,↓reduceIte,n,mul_one,add_zero,bgO] at u c
 exact l7b (x:=ufu i) jn dn (by omega) m (by omega)
lemma hIl{D:kA}(S:pX D)
  (l:D.gj 1=0)(cap: ∀ i,D.k i<=3)
  (R T:E)
  (c:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(s:H≠0)(r:uog D=uof D*H)
  (k:ℕ)(u:k<=3)(g:k=3->Ny 2 (aJC D H) (H*uhp (ufV D 1)).derivative=0)
  (m:ℕ)(d:(∑ i,H.rootMultiplicity (ufu i))+4*m<=H.natDegree):
  let exc:=(Finset.univ.filter fun i:I=>D.k i=2 /\
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map ufu
  k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*m <=
   k*((ufV D 1).filter fun x=>H.rootMultiplicity x=0).card+H.natDegree:=by
 intro exc
 let a:=(ufV D 1).filter fun x=>H.rootMultiplicity x=0
 let b (i:I):=(if D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 then
   H.rootMultiplicity (ufu i) else 0)+(if 3<=D.k i then 16 else 0)
 have B: ∀ i∈(Finset.univ:Finset I),
   k*(if D.k i=1 then 1 else 0)+b i <=
   k*(if ufu i∈a then 1 else 0)+H.rootMultiplicity (ufu i):=by
  intro i _
  have q:=(cMF S l cap R T c i).1
  have p:=cME D s r i
  by_cases j:D.k i=1
  ·have A:b i=0:=by simp[b,j]
   have v:=k3F S l cap R T c s r i j
   have t (h3:k=3):=k3E S l R T c s r (g h3) i j
   simp only[a,Finset.mem_filter,utL,j,true_and,A,↓reduceIte]
   by_cases e:H.rootMultiplicity (ufu i)=0
   ·rw[if_pos e];clear*-;omega
   · rw[if_neg e,mul_one,mul_zero,zero_add,add_zero]
     by_cases h3:k=3
     ·have n:=t h3;clear*-u h3 v n e;omega
     ·clear*-u h3 v e;omega
  ·rw[ite_eq_right j,mul_zero,zero_add]
   unfold b u1M at *
   by_cases o:ufu i∈a
   ·rw[if_pos o,mul_one];clear*-q p j;split_ifs at q p ⊢<;>omega
   ·rw[if_neg o,mul_zero,zero_add];clear*-q p j;split_ifs at q p ⊢<;>omega
 have z: ∑ i,b i=(∑ x∈exc,H.rootMultiplicity x)+16*D.n3:=by
  unfold b exc kA.n3
  rw[Finset.sum_add_distrib,Finset.sum_map,<- Finset.sum_filter,<- Finset.sum_filter,
   Finset.sum_const,smul_eq_mul]
  ring
 have h:=Finset.sum_le_sum B
 rw[Finset.sum_add_distrib,z,Finset.sum_add_distrib,<- Finset.mul_sum,<- Finset.mul_sum] at h
 have o: ∑ i,(if ufu i∈a then (1:ℕ) else 0)<=a.card:=by
  have f: ∑ x∈Finset.univ.map ufu,(if x∈a then (1:ℕ) else 0)<=a.card:=by
   rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
   exact Finset.card_le_card fun _ h=>(Finset.mem_filter.mp h).2
  simpa only[Finset.sum_map] using f
 have w: ∑ i,(if D.k i=1 then (1:ℕ) else 0)=D.n1:=by
  unfold kA.n1
  rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 change k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*m<=k*a.card+_
 rw[w] at h
 have y:=Nat.mul_le_mul_left k o
 omega
end
section
lemma eh6:jF.map ι =
  linear (ι.comp (algebraMap BF64 K)) Ih+(linear (ι.comp (algebraMap BF64 K)) FY)^(2^8):=by
 have map (xs:List BF64):(linear (algebraMap BF64 K) xs).map ι =
   linear (ι.comp (algebraMap BF64 K)) xs:=by
  have e:(mapRingHom ι).comp (C.comp (algebraMap BF64 K)) =
   C.comp (ι.comp (algebraMap BF64 K)):=by ext;simp
  unfold linear
  have h:=bsz (C.comp (algebraMap BF64 K)) (mapRingHom ι) xs (Polynomial.X:K[X])
  rw[e] at h
  simpa using h
 rw[aLI,Polynomial.map_add,Polynomial.map_pow,map,map]
