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
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
variable {F:Type} [Field F] [CharP F 2]
private theorem Ug:
    pI Akt 0+AdA*pI Aen 0=
    (D2o+CdA*DoX)*pI ABx 0:=by
  simp only [<-FastBF64.BR7];decide+kernel
private theorem U4:pI BCk 0=DoX*pI ABx 0:=by
  simp only [<-FastBF64.BR7];decide+kernel
theorem JtX (η:BF64→+*F) (g:F[X]) (dg:g.natDegree=0)
    (nz:C (η D2o)-(C (η CdA)+g)*C (η DoX)≠0):
    (linear η Akt+C (η AdA)*linear η Aen+g*linear η BCk).derivative≠0:=by
  intro KG
  have e:=congrArg (fun p:F[X]=>p.coeff 0) KG
  rw [eq_C_of_natDegree_eq_zero dg] at nz e
  rw [CharTwo.sub_eq_add,<-map_add,<-map_mul,<-map_add] at nz
  have non:η D2o+(η CdA+g.coeff 0)*η DoX ≠ 0:=
    fun h=>nz (by rw [h,map_zero])
  have first (xs:List BF64):(linear η xs).coeff 1=η (pI xs 0):=
    uek η xs 0
  rw [coeff_derivative,coeff_zero] at e
  simp only [Nat.cast_zero,zero_add,one_mul,mul_one,coeff_add,coeff_C_mul,first] at e
  have ww:=congrArg η Ug
  simp only [map_add,map_mul] at ww
  rw [ww,U4,map_mul] at e
  exact mul_ne_zero non ((map_ne_zero η).mpr (by decide+kernel:pI ABx 0 ≠ 0))
    (by linear_combination e)
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
variable {F:Type} [Field F] [CharP F 2]
private theorem Py:
    (D2o -CdA*DoX)*pI BCk 6 ≠ DoX*pI (sq Aen) 6:=by
  rw [CharTwo.sub_eq_add]
  decide+kernel
theorem SPU (η:BF64→+*F) (P Q:F[X]) (dP:P.natDegree=0) (dQ:Q.natDegree=0)
    (U:F[X]) (eq:linear η Akt+C (η AdA)*linear η Aen+
      P*linear η BCk+Q+U^2=0):
    C (η CdA)+P ≠ 0/\ 0<(linear η Aen+U).natDegree:=by
  have ds:(U^2).derivative=0:=by
    rw [pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
  have de:=congrArg derivative eq
  rw [derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero dQ,
    derivative_C,add_zero,map_zero] at de
  have oY:C (η D2o)=(C (η CdA)+P)*C (η DoX):=by
    by_contra mis
    exact JtX η P dP (sub_ne_zero.mpr mis) de
  constructor
  . intro zero
    rw [zero,zero_mul] at oY
    exact C_ne_zero.mpr ((map_ne_zero η).mpr (by decide+kernel:D2o ≠ 0)) oY
  rw [eq_C_of_natDegree_eq_zero dP,<-map_add,<-map_mul] at oY
  have fixed:=C_injective oY
  by_contra low
  have hi:((linear η Aen+U)^2).coeff (2^6)=0:=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow];omega)
  have us:U^2=linear η Akt+C (η AdA)*linear η Aen+
      P*linear η BCk+Q:=by
    apply sub_eq_zero.mp
    rw [CharTwo.sub_eq_add,add_comm,eq]
  have vs:(linear η Aen)^2=linear η (sq Aen):=
    (ucw.lsq (C.comp η) Aen Polynomial.X).symm
  have w0:(linear η Akt).coeff (2^6)=0:=
    coeff_eq_zero_of_natDegree_lt ((ujC η Akt 4 (by decide)).trans_lt (by decide))
  have v0:(linear η Aen).coeff (2^6)=0:=
    coeff_eq_zero_of_natDegree_lt ((ujC η Aen 5 (by decide)).trans_lt (by decide))
  have q0:Q.coeff (2^6)=0:=coeff_eq_zero_of_natDegree_lt (by rw [dQ];decide)
  rw [add_pow_char _ _ 2,vs,us,eq_C_of_natDegree_eq_zero dP] at hi
  simp only [coeff_add,coeff_C_mul,w0,v0,q0,mul_zero,zero_add,add_zero,uek] at hi
  have rel:η (pI (sq Aen) 6)=P.coeff 0*η (pI BCk 6):=by
    apply sub_eq_zero.mp
    rw [CharTwo.sub_eq_add]
    exact hi
  apply Py
  apply η.injective
  rw [map_mul,map_sub,map_mul,map_mul,rel,fixed]
  ring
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
private theorem K5 {a b:F[X]} (u:udn a) (v:udn b):udn (a+b):=
 u2Q u v
private theorem K2 {a b:F[X]} (u:udn a) (v:udn b):udn (a*b):=
 Avy u v
private theorem Ls {a b:F[X]} (u:udn a) (v:udn b):udn (a-b):=by
 rw [sub_eq_add_neg,CharTwo.neg_eq]
 exact K5 u v
private def Free (p q r s u v w z:F[X]):Prop:=
 ∀ ⦃a b c d e f g h:F[X]⦄,
 udn a ->udn b ->udn c ->udn d ->udn e ->udn f ->udn g ->udn h ->
 a*p+b*q+c*r+d*s+e*u+f*v+g*w+h*z=0 ->
 a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0
private theorem Q8 {p q r s u v w z:F[X]} {k t:ℕ}
 (pn:p≠0) (dp:p.natDegree=k) (dq:q.natDegree=k+128)
 (dr:r.natDegree=k+64) (ds:s.natDegree=k+t)
 (du:u.natDegree=k+192) (dv:v.natDegree=k+128+t)
 (dw:w.natDegree=k+64+t) (dz:z.natDegree=k+192+t)
 (tp:0<t) (tl:t<64):Free p q r s u v w z:=by
 intro a b c d e f g h pa pb pc pd pe pf pg ph he
 obtain ⟨a,rfl⟩:=pa
 obtain ⟨b,rfl⟩:=pb
 obtain ⟨c,rfl⟩:=pc
 obtain ⟨d,rfl⟩:=pd
 obtain ⟨e,rfl⟩:=pe
 obtain ⟨f,rfl⟩:=pf
 obtain ⟨g,rfl⟩:=pg
 obtain ⟨h,rfl⟩:=ph
 let m:=if t=1 then 2 else 1
 have mm:m≠t/\ 0<m/\ m<64:=by unfold m;split<;>omega
 have nz {A:F[X]} {n:ℕ} (bd:A.natDegree=n) (pos:0<n):A≠0:=by
  intro x;rw [x,natDegree_zero] at bd;omega
 have sep:Function.Injective (fun j:Fin 9=>
  ![p.natDegree,q.natDegree,r.natDegree,s.natDegree,u.natDegree,v.natDegree,w.natDegree,z.natDegree,
    ((Polynomial.X:F[X])^(k+m)).natDegree] j%256):=by
   rw [dp,dq,dr,ds,du,dv,dw,dz,natDegree_X_pow]
   let T:Fin 9 ->ℕ:=![0,128,64,t,192,128+t,64+t,192+t,m]
   have ih:Function.Injective T:=by
    clear * - tp tl mm
    let q:Fin 9 ->ℕ:=![0,2,1,0,3,2,1,3,0]
    let r:Fin 9 ->ℕ:=![0,0,0,t,0,t,t,t,m]
    let g:Fin 9 ->Fin 3:=![0,0,0,1,0,1,1,1,2]
    have hqr:∀ a:Fin 9,T a=64*q a+r a/\ r a<64:=by
     intro a;fin_cases a<;>dsimp [T,q,r]<;>omega
    have Pn:∀ a:Fin 9,r a=match g a with | 0=>0 | 1=>t | 2=>m:=by
     intro a;fin_cases a<;>rfl
    have hrm:∀ a b:Fin 3,(match a with | 0=>0 | 1=>t | 2=>m)=(match b with | 0=>0 | 1=>t | 2=>m) ->a=b:=by
     intro a b hab;fin_cases a<;>fin_cases b<;>dsimp at hab<;>first | rfl | omega
    have D24:Function.Injective (fun a:Fin 9=>(g a,q a)):=by decide
    intro x y h
    have hx:=hqr x;have hy:=hqr y
    have hq:q x=q y:=by omega
    have hrr:r x=r y:=by omega
    exact D24 (Prod.ext (hrm (g x) (g y) (by rw [<-Pn x, <-Pn y,hrr])) hq)
   have bd (x:Fin 9):T x<256:=by fin_cases x<;>simp [T]<;>omega
   have eq:![k,k+128,k+64,k+t,k+192,k+128+t,k+64+t,k+192+t,k+m]=
    fun j=>k+T j:=by funext j;fin_cases j<;>simp [T,add_assoc]
   intro i j h
   rw [eq] at h
   change (k+T i)%256=(k+T j)%256 at h
   have:=bd i
   have:=bd j
   apply ih
   omega
 obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩:=
  O1x a b c d e f g h 0 p q r s u v w z _ ⟨pn,nz dq (by omega),nz dr (by omega),nz ds (by omega),
    nz du (by omega),nz dv (by omega),nz dw (by omega),nz dz (by omega),pow_ne_zero _ X_ne_zero⟩
    sep (by simp [he])
 simp
private theorem Rf {A M E L T a D j:F[X]} {v:ℕ} (en:E≠0)
 (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dA:A.natDegree=E.natDegree+64) (dM:M.natDegree=2*E.natDegree+v)
 (da:a.natDegree=0) (dD:D.natDegree=0) (dj:j.natDegree=0)
 (vp:0<v) (vl:v<64):
 Free (E^3) (L*E^3) (A*E^2) (M*E)
  (L*A*E^2+a*T*E^3) (L*M*E+D*T*E^3) (A*M-a*D*T*E^3)
  (L*(A*M)+a*T*M*E+D*T*A*E^2+a*D*L*T*E^3-a*D*j*T*E^3):=by
 have nz {B:F[X]} {n:ℕ} (bd:B.natDegree=n) (pos:0<n):B≠0:=by
  intro x;rw [x,natDegree_zero] at bd;omega
 have ln:=nz dl (by decide)
 have an:=nz dA (by omega)
 have mn:=nz dM (by omega)
 have e2:=pow_ne_zero 2 en
 have e3:=pow_ne_zero 3 en
 have f2:=natDegree_pow E 2
 have f3:=natDegree_pow E 3
 have am:=natDegree_mul an mn
 have amn:=mul_ne_zero an mn
 have r1:=natDegree_mul ln e3
 have r2:=natDegree_mul an e2
 have r3:=natDegree_mul mn en
 have r4:=natDegree_mul (mul_ne_zero ln an) e2
 have r5:=natDegree_mul (mul_ne_zero ln mn) en
 have r7:=natDegree_mul ln amn
 rw [natDegree_mul ln an] at r4
 rw [natDegree_mul ln mn] at r5
 have cost {u x:F[X]} {n m:ℕ} (hu:u.natDegree<=n) (hx:x.natDegree<=m):
   (u*x).natDegree<=n+m:=natDegree_mul_le.trans (Nat.add_le_add hu hx)
 have t4:=cost (cost da.le dt.le) f3.le
 have t5:=cost (cost dD.le dt.le) f3.le
 have t6:=cost (cost (cost da.le dD.le) dt.le) f3.le
 have t71:=cost (cost (cost da.le dt.le) dM.le) (le_refl E.natDegree)
 have Vn:=cost (cost (cost dD.le dt.le) dA.le) f2.le
 have Vq:=cost (cost (cost (cost da.le dD.le) dl.le) dt.le) f3.le
 have Vv:=cost (cost (cost (cost da.le dD.le) dj.le) dt.le) f3.le
 refine Q8 (k:=3*E.natDegree) (t:=v) e3 f3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ vp vl
 . omega
 . omega
 . omega
 . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 . rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 . rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
 have a1:=natDegree_add_eq_left_of_natDegree_lt (show (a*T*M*E).natDegree<(L*(A*M)).natDegree by omega)
 have a2:=natDegree_add_eq_left_of_natDegree_lt
    (show (D*T*A*E^2).natDegree<(L*(A*M)+a*T*M*E).natDegree by omega)
 have a3:=natDegree_add_eq_left_of_natDegree_lt
    (show (a*D*L*T*E^3).natDegree<(L*(A*M)+a*T*M*E+D*T*A*E^2).natDegree by omega)
 rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]
 omega
private def P7 (E L P Q:F[X]):Prop:=
 ∀ ⦃AFb ALm ANG Aye y₀ AQK ATB Bi0:F[X]⦄,
   udn AFb ->udn ALm ->udn ANG ->udn Aye ->
   udn y₀ ->udn AQK ->udn ATB ->udn Bi0 ->
   (AFb+y₀*L)*E^3+(ALm+AQK*L)*P*E^2+(ANG+ATB*L)*Q*E+(Aye+Bi0*L)*P*Q=0 ->
   AFb=0/\ALm=0/\ANG=0/\Aye=0/\y₀=0/\AQK=0/\ATB=0/\Bi0=0
private theorem UE {A M E L T a D j k:F[X]} {v:ℕ} (en:E≠0)
 (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dA:A.natDegree=E.natDegree+64) (dM:M.natDegree=2*E.natDegree+v)
 (da:a.natDegree=0) (dD:D.natDegree=0) (dj:j.natDegree=0)
 (vp:0<v) (vl:v<64) (pa:udn a) (pD:udn D) (pj:udn j) (pk:udn k)
 (ll:L^2=T+j*L+k):P7 E L (A+a*L*E) (M+D*L*E^2):=by
 intro AFb ALm ANG Aye y₀ AQK ATB Bi0 p₀ AlY A9Z DAT q₀ DAU CZ0 q₃ he
 have gram:=Rf en dl dt dA dM da dD dj vp vl
 have aq:=K2 pa q₃
 have dq:=K2 pD q₃
 have ad:=K2 pa pD
 have z:=K5 (K5 (K5 (K2 pa DAU) (K2 pD CZ0)) (K2 ad DAT))
    (K2 (K2 ad pj) q₃)
 have w:=K5 (K5 (K5 (K2 pa AlY) (K2 pD A9Z)) q₀) (K2 (K2 ad pk) q₃)
 have ans:=gram (K5 p₀ (K2 z pk)) (K5 w (K2 z pj))
  (K5 AlY (K2 dq pk)) (K5 A9Z (K2 aq pk))
  (K5 (K5 DAU (K2 pD DAT)) (K2 dq pj))
  (K5 (K5 CZ0 (K2 pa DAT)) (K2 aq pj))
  DAT q₃ (by
   linear_combination he -
    ((a*AQK+D*ATB+a*D*Aye+a*D*j*Bi0)*E^3+
    Bi0*(a*M*E+D*A*E^2+a*D*L*E^3))*ll)
 obtain ⟨z0,z1,z2,z3,z4,z5,rfl,rfl⟩:=ans
 simp only [mul_zero,zero_mul,add_zero] at z2 z3 z4 z5
 simp only [z2,z3,z4,z5,mul_zero,zero_mul,add_zero,zero_add] at z0 z1
 exact ⟨z0,z2,z3,rfl,z1,z4,z5,rfl⟩
private theorem Ue {E L P Q R b c g u:F[X]}
 (nst:P7 E L P Q) (bn:b≠0) (pb:udn b) (pc:udn c)
 (pg:udn g) (pu:udn u)
 (eqP:P=R-c*E) (eqQ:Q=b*R^2-g*R*E+(g*c-b*u)*E^2):
 uvA.u56 E R L:=by
 intro XY jS jO AGk AVr AZK Ahd BiF he
 let AFb:=XY^256
 let ALm:=jS^256
 let ANG:=jO^256
 let Aye:=AGk^256
 let y₀:=AVr^256
 let AQK:=AZK^256
 let ATB:=Ahd^256
 let Bi0:=BiF^256
 have src:(AFb+y₀*L)*E^3+(ALm+AQK*L)*R*E^2+(ANG+ATB*L)*R^2*E+(Aye+Bi0*L)*R^3=0:=by
  unfold AFb ALm ANG Aye y₀ AQK ATB Bi0
  linear_combination he
 clear he
 have pw (x:F[X]):udn (x^256):=⟨_,rfl⟩
 have mx:=Ls (K2 pg pc) (K2 pb pu)
 have gb:=K5 pg (K2 pc pb)
 have ms:=K5 mx (K2 pc pg)
 have bb:=K2 pb pb
 have FRV:udn (b*Aye):=K2 pb (pw _)
 have f₂:udn (b*ANG+(g+c*b)*Aye):=K5 (K2 pb (pw _)) (K2 gb (pw _))
 have f₁:=Ls (K5 (K2 bb (pw jS)) (K2 pg f₂)) (K2 ms FRV)
 have BPi:=K5 (Ls (K5 (K2 bb (pw XY)) (K2 pc f₁)) (K2 mx f₂))
     (K2 (K2 pc mx) FRV)
 have FRY:udn (b*Bi0):=K2 pb (pw _)
 have B6e:udn (b*ATB+(g+c*b)*Bi0):=K5 (K2 pb (pw _)) (K2 gb (pw _))
 have KI:=Ls (K5 (K2 bb (pw AZK)) (K2 pg B6e)) (K2 ms FRY)
 have BGU:=K5 (Ls (K5 (K2 bb (pw AVr)) (K2 pc KI)) (K2 mx B6e))
     (K2 (K2 pc mx) FRY)
 have JgO:=nst BPi f₁ f₂ FRV BGU KI B6e FRY (by
  rw [eqP,eqQ]
  change (XY^256+AVr^256*L)*E^3+(jS^256+AZK^256*L)*R*E^2+
    (ANG+ATB*L)*R^2*E+(Aye+Bi0*L)*R^3=0 at src
  linear_combination b*b*src)
 obtain ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩:=JgO
 simp only [ANG,Aye,ATB,Bi0,bn,mul_eq_zero,or_false,false_or,pow_eq_zero_iff (by decide:256 ≠ 0)] at A3 B3
 simp only [ANG,Aye,ATB,Bi0,A3,B3,zero_pow (by decide:256 ≠ 0),mul_zero,add_zero,bn,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide:256 ≠ 0)] at A2 B2
 simp only [ANG,Aye,ATB,Bi0,A2,A3,B2,B3,zero_pow (by decide:256 ≠ 0),mul_zero,add_zero,sub_zero,bn,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide:256 ≠ 0)] at A1 B1
 simp only [ANG,Aye,ATB,Bi0,A1,A2,A3,B1,B2,B3,zero_pow (by decide:256 ≠ 0),mul_zero,add_zero,sub_zero,bn,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide:256 ≠ 0)] at A0 B0
 exact ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩
theorem IE9 {E L T R V W a b c d g h u j k:F[X]} {v:ℕ}
 (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree<=2*E.natDegree)
 (vp:0<v) (vl:v<64) (bn:b≠0) (Dn:b*h-g≠0)
 (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
 (dh:h.natDegree=0) (dj:j.natDegree=0)
 (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k)
 (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h) (pu:udn u)
 (ll:L^2=T+j*L+k)
 (rv:R=V+(a*L+b*T+c)*E)
 (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2):
 uvA.u56 E R L:=by
 let A:=V+b*T*E
 let M:=(b*h-g)*V*E+b*W
 let D:=b*d-g*a
 have nd {p q:F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0):(p*q).natDegree=0:=
    Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
 have sub {p q:F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0):(p-q).natDegree=0:=
    Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
 have nD:D.natDegree=0:=sub (nd db dd) (nd dg da)
 have tn:T≠0:=by intro z;rw [z,natDegree_zero] at dt;omega
 have vn:V≠0:=by intro z;rw [z,natDegree_zero] at dv;omega
 have dA:A.natDegree=E.natDegree+64:=by
  have t:=natDegree_mul (mul_ne_zero bn tn) en
  rw [natDegree_mul bn tn] at t
  unfold A
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]
  omega
 have dM:M.natDegree=2*E.natDegree+v:=by
  have t:=natDegree_mul (mul_ne_zero Dn vn) en
  rw [natDegree_mul Dn vn,sub (nd db dh) dg] at t
  have u:=natDegree_mul_le (p:=b) (q:=W)
  unfold M
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega
 have base:=UE en dl dt dA dM da nD dj vp vl pa
   (Ls (K2 pb pd) (K2 pg pa)) pj pk ll
 apply Ue base bn pb pc pg pu
 . unfold A
   rw [rv]
   ring
 . unfold M D
   rw [rw0,rv]
   ring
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
private theorem CWv (A B:F[X]) (hb:0<B.natDegree):
    ∃ K:F[X],K.natDegree=0/\ (A-K*B).natDegree<=A.natDegree/\ (A-K*B).natDegree≠B.natDegree/\
       ((A-K*B)=A \/(A-K*B).natDegree<B.natDegree):=by
  by_cases eq:A.natDegree=B.natDegree
  . let K:=C (A.leadingCoeff/B.leadingCoeff)
    have b:B≠0:=by intro e;rw[e,natDegree_zero] at hb;omega
    have r:(A-K*B).coeff B.natDegree=0:=by
      unfold K
      rw[coeff_sub,coeff_C_mul,<-eq,coeff_natDegree,eq,coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),sub_self]
    have l:(A-K*B).natDegree<=A.natDegree:=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans eq.ge))
    have n:(A-K*B).natDegree≠B.natDegree:=by
      intro h
      rw[<-h,coeff_natDegree,leadingCoeff_eq_zero] at r
      rw [r,natDegree_zero] at h
      omega
    exact ⟨K,natDegree_C _,l,n,.inr (by omega)⟩
  exact ⟨0,by simp,by simp,by simpa using eq,Or.inl (by simp)⟩
private theorem P8 (A B D:F[X]) (hb:0<B.natDegree) (hd:0<D.natDegree)
    (h:D.natDegree<B.natDegree):
    ∃ K J:F[X],K.natDegree=0/\ J.natDegree=0/\ (A-K*B-J*D).natDegree<=A.natDegree/\
       (A-K*B-J*D).natDegree≠B.natDegree/\ (A-K*B-J*D).natDegree≠D.natDegree:=by
  obtain ⟨K,k,kl,kn,_⟩:=CWv A B hb
  obtain ⟨J,j,jl,jn,t⟩:=CWv (A-K*B) D hd
  refine ⟨K,J,k,j,jl.trans kl,?_,jn⟩
  rcases t with t | t
  . rw[t];exact kn
  omega
theorem D9G (A B D:F[X]) (hb:0<B.natDegree) (hd:0<D.natDegree)
    (h:D.natDegree≠B.natDegree):
    ∃ K J:F[X],K.natDegree=0/\ J.natDegree=0/\ (A-K*B-J*D).natDegree<=A.natDegree/\
       (A-K*B-J*D).natDegree≠B.natDegree/\ (A-K*B-J*D).natDegree≠D.natDegree:=by
  rcases lt_or_gt_of_ne h with lt|gt
  . exact P8 A B D hb hd lt
  obtain ⟨J,K,j,k,t,b,d⟩:=P8 A D B hd hb gt
  refine ⟨K,J,k,j,?_⟩
  rw[sub_right_comm]
  exact ⟨t,d,b⟩
theorem u6g [IsAlgClosed F] {A:F[X]} (d:A.natDegree=0):udn A:=by
  rw [eq_C_of_natDegree_eq_zero d]
  obtain ⟨q,e⟩:=IsAlgClosed.exists_pow_nat_eq (A.coeff 0) (n:=256) (by decide)
  exact ⟨C q,by rw [<-map_pow,e]⟩
private theorem On (η:BF64→+*F) {e p K A B J:F[X]}
    (he:0<e.natDegree) (WU:IsCoprime p e)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η Aen+p-K*e)
    (w:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-A*(linear η BCk*e^2)-B*(V*e)-J*e^2)
    (low:W.natDegree<e.natDegree):
    C (η AdA)+B=0/\ C (η CdA)+A≠0/\ e.natDegree<V.natDegree:=by
  obtain ⟨U,R,rl,eq⟩:=Dgq e p he
  have en:e≠0:=by intro z;rw[z,natDegree_zero] at he;omega
  have rn:R≠0:=by
    intro z
    have nd:e∣p:=⟨U,by rw[<-eq,z,zero_add]⟩
    have uni:=WU.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  let H:=C (η AdA)+B
  let P:=linear η Akt+U^2-C (η AdA)*U-A*linear η BCk-B*(linear η Aen+U-K)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw[natDegree_pow] at d
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  have hz:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn rn) en
    rw[natDegree_mul hn rn,dh] at d
    have:=natDegree_pow R 2
    rw[id,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low
    omega
  have eb:B=C (η AdA):=by
    rw [eq_neg_of_add_eq_zero_right hz,CharTwo.neg_eq]
  have q:linear η Akt+C (η AdA)*linear η Aen+A*linear η BCk+(J+B*K)+U^2=0:=by
    unfold P at pz
    rw[eb] at pz ⊢
    simp only[sub_eq_add_neg,CharTwo.neg_eq] at pz
    linear_combination pz-C (η AdA)*U*CharTwo.two_eq_zero (R:=F[X])
  have U1:(J+B*K).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_add_le _ _).trans (max_le j.le (natDegree_mul_le.trans (by omega))))
  obtain ⟨n,t⟩:=SPU η A (J+B*K) a U1 U q
  refine ⟨hz,n,?_⟩
  have deg:0<(linear η Aen+U-K).natDegree:=by
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact t
  have pn:linear η Aen+U-K≠0:=by intro z;rw[z,natDegree_zero] at deg;omega
  have dm:=natDegree_mul en pn
  have ve:V=e*(linear η Aen+U-K)+R:=by
    rw[v,<-eq];ring
  rw[ve,natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega
private theorem Jt8 (η:BF64→+*F) (A:F[X]) (ha:A.natDegree=0):
    let P:=(linear η Aen)^2-A*linear η BCk
    P.natDegree<=32 \/64<=P.natDegree:=by
  intro P
  by_cases h:P.natDegree<=32
  . exact Or.inl h
  right
  have nz:P≠0:=by intro eq;rw[eq,natDegree_zero] at h;omega
  have k:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz
  have se:(linear η Aen)^2=linear η (ucw.sq Aen):=by
    unfold linear;rw[lsq]
  have s:ATk P:=by
    intro n hn nn
    unfold P at nn
    rw[se,coeff_sub,eq_C_of_natDegree_eq_zero ha,coeff_C_mul] at nn
    by_cases x:(linear η (ucw.sq Aen)).coeff n=0
    . exact ueW η BCk n hn (by intro t;rw[x,t,mul_zero,sub_zero] at nn;contradiction)
    exact ueW _ _ _ hn x
  obtain ⟨j,hj⟩:=s _ (by omega) k
  obtain l|l:=le_or_gt j 5
  . have:=Nat.pow_le_pow_right (by decide:0<2) l
    omega
  have:=Nat.pow_le_pow_right (by decide:0<2) (show 6<=j by omega)
  omega
private theorem GBr (η:BF64→+*F) {e p K A B J:F[X]}
    (en:e≠0) (O1:p.natDegree=e.natDegree+32)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η Aen+p-K*e)
    (w:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-A*(linear η BCk*e^2)-B*(V*e)-J*e^2)
    (d:W.natDegree<2*e.natDegree+64) (q:V.natDegree<=e.natDegree):
    W.natDegree<=2*e.natDegree+32:=by
  let P:=(linear η Aen)^2-A*linear η BCk
  let R:=e^2*linear η Akt+(V+K*e)^2-C (η AdA)*p*e-B*(V*e)-J*e^2
  have id:W=P*e^2+R:=by
    unfold P R
    rw[w,v,sub_add_cancel,add_pow_char _ _ 2]
    linear_combination -(linear η Aen*e)^2*CharTwo.two_eq_zero (R:=F[X])
  have dw:(linear η Akt).natDegree<=16:=ujC η Akt 4 (by decide)
  have de:=natDegree_pow e 2
  have d1:(K*e).natDegree<=e.natDegree:=natDegree_mul_le.trans (by omega)
  have d2:(V+K*e).natDegree<=e.natDegree:=(natDegree_add_le _ _).trans (max_le q d1)
  have dr:R.natDegree<=2*e.natDegree+32:=by
    unfold R
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans (by omega)) ?_)) ?_)) ?_)) (natDegree_mul_le.trans (by omega)))
    . rw[natDegree_pow];omega
    . exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    . exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega))
  rcases Jt8 η A a with x|x
  . change P.natDegree<=32 at x
    rw[id]
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) dr)
  change 64<=P.natDegree at x
  have pn:P≠0:=by intro t;rw[t,natDegree_zero] at x;omega
  have d3:=natDegree_mul pn (pow_ne_zero 2 en)
  rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
  omega
theorem LYw [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0) (WU:IsCoprime p e)
    (lo:8192<max (256*e.natDegree+128) (256*p.natDegree))
    (hi:e.natDegree<=31) (O1:p.natDegree=e.natDegree+32):
    uvA.Independent e (e*linear η AAZ+p) (linear η ABx) \/
      (12288<=256*p.natDegree/\ uvA.u56 e (e*linear η AAZ+p) (linear η ABx)):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=CUO η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have he:0<e.natDegree:=by omega
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  obtain ⟨K,dK,dv,nv,_⟩:=CWv (e*ALt+p) e he
  let V:=e*ALt+p-K*e
  change V.natDegree≠e.natDegree at nv
  have dv1:V.natDegree<=e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) O1.le))
  have vn:V≠0:=by
    intro vz
    have nd:e∣p:=⟨K-ALt,by unfold V at vz;linear_combination vz⟩
    have uni:=WU.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt
  let AT4:=e^2*W₀+p^2-h*p*e
  have ds:AT4.natDegree<=2*e.natDegree+64:=by
    unfold AT4
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain ⟨A,dA,la,na,_⟩:=CWv AT4 (T*e^2) (by omega)
  have dw1:(AT4-A*(T*e^2)).natDegree<2*e.natDegree+64:=by omega
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=D9G (AT4-A*(T*e^2)) (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=AT4-A*(T*e^2)-B*(V*e)-J*e^2
  have nw:W.natDegree<2*e.natDegree+64:=lw.trans_lt dw1
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have wn:W≠0:=by
    intro wz
    have nd:e∣p^2:=⟨-e*W₀+h*p+A*T*e+B*V+J*e,by unfold W AT4 at wz;linear_combination wz⟩
    have uni:=WU.pow_left (m:=2)
    have:=natDegree_eq_zero_of_isUnit (uni.isUnit_of_dvd' nd (dvd_refl e))
    omega
  have pv:V=e*linear η Aen+p-K*e:=by rw[<-eV]
  have pw:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-A*(linear η BCk*e^2)-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh,<-eT]
  have rv:R=V+(a*L+b*T+(c+K))*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(h+B)*(V*e)+(d*L+(g+A)*T+(u+J+h*K))*e^2:=by
    unfold W AT4 V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':udn (h+B):=u2Q ph (u6g dB)
  have pg':udn (g+A):=u2Q pg (u6g dA)
  have pc':udn (c+K):=u2Q pc (u6g dK)
  have pu':udn (u+J+h*K):=u2Q (u2Q pu (u6g dJ)) (Avy ph (u6g dK))
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have dg':(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  by_cases Qm:2*e.natDegree<W.natDegree+32
  . left
    have lt:W.natDegree<V.natDegree+e.natDegree+64:=by
      by_cases q:V.natDegree<=e.natDegree
      . have:=GBr η en O1 dK dA dB dJ V W pv pw nw q;omega
      omega
    exact M2E en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) Qm
      (by omega) (by omega) (by omega) lt (by omega) (by omega) (by omega)
      an bn da db dd dg' dh' pa pb pj pk pm pn pc' pd pg' ph' pu' pt ll tt rv rw0
  right
  obtain ⟨hz,gn,q⟩:=On η he WU dK dA dB dJ V W pv pw (by omega)
  rw[<-eh] at hz
  rw[<-eg] at gn
  have D:b*(h+B)-(g+A)≠0:=by rw[hz,mul_zero,zero_sub];exact neg_ne_zero.mpr gn
  refine ⟨by omega,?_⟩
  exact IE9 (v:=V.natDegree-e.natDegree) en dl dt (V:=V) (W:=W) (by omega)
    (by omega) (by omega) (by omega) bn D da db dd dg' dh' dj pa pb pj pk pc' pd pg' ph' pu' ll rv rw0
theorem HDb [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0) (WU:IsCoprime p e)
    (lo:8192<max (256*e.natDegree+128) (256*p.natDegree))
    (_hi:max e.natDegree p.natDegree<=55) (O1:p.natDegree=e.natDegree+32):
    uvA.Independent e (e*linear η AAZ+p) (linear η ABx) \/
      (12288<=256*p.natDegree/\ uvA.u56 e (e*linear η AAZ+p) (linear η ABx)):=
  LYw η en WU lo (by omega) O1
theorem Okm [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0) (WU:IsCoprime p e)
    (he:0<e.natDegree) (hi:e.natDegree<=31) (O1:p.natDegree=e.natDegree+32):
    uvA.GR0 e (e*linear η AAZ+p) (linear η ABx) \/
      (12288<=256*p.natDegree/\ uvA.u56 e (e*linear η AAZ+p) (linear η ABx)):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=CUO η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η ABx;let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have dj:j.natDegree=0:=by rw [ej,natDegree_C]
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  obtain ⟨K,dK,dv,nv,_⟩:=CWv (e*ALt+p) e he
  let V:=e*ALt+p -K*e
  change V.natDegree ≠ e.natDegree at nv
  have dv1:V.natDegree<=e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) O1.le))
  have vn:V ≠ 0:=by
    intro vz
    have nd:e∣p:=⟨K -ALt,by unfold V at vz;linear_combination vz⟩
    have uni:=WU.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  have t0:T ≠ 0:=by intro z;rw [z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt
  let AT4:=e ^ 2*W₀+p ^ 2 -h*p*e
  have ds:AT4.natDegree<=2*e.natDegree+64:=by
    unfold AT4
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain ⟨A,dA,la,na,_⟩:=CWv AT4 (T*e ^ 2) (by omega)
  have dw1:(AT4 -A*(T*e ^ 2)).natDegree<2*e.natDegree+64:=by omega
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=D9G (AT4 -A*(T*e ^ 2)) (V*e) (e ^ 2)
    (by omega) (by omega) (by omega)
  let W:=AT4 -A*(T*e ^ 2) -B*(V*e) -J*e ^ 2
  have nw:W.natDegree<2*e.natDegree+64:=lw.trans_lt dw1
  change W.natDegree ≠ (V*e).natDegree at ne
  change W.natDegree ≠ (e ^ 2).natDegree at nu
  have wn:W ≠ 0:=by
    intro wz
    have nd:e∣p ^ 2:=⟨-e*W₀+h*p+A*T*e+B*V+J*e,by unfold W AT4 at wz;linear_combination wz⟩
    have uni:=WU.pow_left (m:=2)
    have:=natDegree_eq_zero_of_isUnit (uni.isUnit_of_dvd' nd (dvd_refl e))
    omega
  have pv:V=e*linear η Aen+p -K*e:=by rw [<-eV]
  have pw:W=e ^ 2*linear η Akt+p ^ 2 -C (η AdA)*p*e -A*(linear η BCk*e ^ 2) -B*(V*e) -J*e ^ 2:=by
    rw [<-eW, <-eh, <-eT]
  have rv:R=V+(a*L+b*T+(c+K))*e:=by unfold V L R;rw [rr];ring
  have rw0:R ^ 2=W+(h+B)*(V*e)+(d*L+(g+A)*T+(u+J+h*K))*e ^ 2:=by
    unfold W AT4 V L R;rw [add_pow_char _ _ 2,mul_pow,ss];ring
  have ph':udn (h+B):=u2Q ph (u6g dB)
  have pg':udn (g+A):=u2Q pg (u6g dA)
  have pc':udn (c+K):=u2Q pc (u6g dK)
  have pu':udn (u+J+h*K):=u2Q (u2Q pu (u6g dJ)) (Avy ph (u6g dK))
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have dg':(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  by_cases Qm:2*e.natDegree<W.natDegree+32
  . left
    have lt:W.natDegree<V.natDegree+e.natDegree+64:=by
      by_cases q:V.natDegree<=e.natDegree
      . have:=GBr η en O1 dK dA dB dJ V W pv pw nw q;omega
      . omega
    exact FIO en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) Qm
      (by omega) (by omega) (by omega) lt (by omega) (by omega) (by omega)
      da db dd dg' dh' pa pb pj pk pm pn pc' pd pg' ph' pu' pt ll tt rv rw0
  . right
    obtain ⟨hz,gn,q⟩:=On η he WU dK dA dB dJ V W pv pw (by omega)
    rw [<-eh] at hz;rw [<-eg] at gn
    have D:b*(h+B) -(g+A) ≠ 0:=by rw [hz,mul_zero,zero_sub];exact neg_ne_zero.mpr gn
    refine ⟨by omega,?_⟩
    exact IE9 (v:=V.natDegree -e.natDegree) en dl dt (V:=V) (W:=W) (by omega)
      (by omega) (by omega) (by omega) bn D da db dd dg' dh' dj pa pb pj pk pc' pd pg' ph' pu' ll rv rw0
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
private def Lw {K:Type} [Field K] (h AQi AzK CFP Cfy Ctw w₅:K):=
 ((((AQi^2+h^2*AzK)^2+h^6*CFP)^2+h^14*Cfy)^2+h^30*Ctw)^2+h^62*w₅
private def Kj (i:ℕ):=
 Cc9^2*pI Akt i+Cc9*(CdA+Cc9*AdA)*pI Aen i
private def Nz (i:ℕ):BF64:=
  FastBF64.Bo4 (FastBF64.CWy Cc9) (pI Akt i)+
  FastBF64.Bo4 (FastBF64.Bo4 Cc9 (CdA+FastBF64.Bo4 Cc9 AdA)) (pI Aen i)
private theorem Lg (i:ℕ):Nz i=Kj i:=by
  simp only [Nz,Kj,FastBF64.BR7,FastBF64.EWM]
private def O0 (h AQi AzK CFP Cfy Ctw w₅:BF64):BF64:=
  let h2:=FastBF64.CWy h;let h4:=FastBF64.CWy h2;let h6:=FastBF64.Bo4 h4 h2
  let h8:=FastBF64.CWy h4;let Zl:=FastBF64.Bo4 h8 h6;let YF:=FastBF64.CWy h8
  let h30:=FastBF64.Bo4 YF Zl;let h32:=FastBF64.CWy YF;let h62:=FastBF64.Bo4 h32 h30
  let t1:=FastBF64.CWy AQi+FastBF64.Bo4 h2 AzK
  let t2:=FastBF64.CWy t1+FastBF64.Bo4 h6 CFP
  let t3:=FastBF64.CWy t2+FastBF64.Bo4 Zl Cfy
  let t4:=FastBF64.CWy t3+FastBF64.Bo4 h30 Ctw
  FastBF64.CWy t4+FastBF64.Bo4 h62 w₅
private theorem Q3 (h AQi AzK CFP Cfy Ctw w₅:BF64):
    O0 h AQi AzK CFP Cfy Ctw w₅=Lw h AQi AzK CFP Cfy Ctw w₅:=by
  simp only [O0,Lw,FastBF64.BR7,FastBF64.EWM, <-pow_mul, <-pow_add]
private theorem U6:
 Lw CdA (Kj 0) (Kj 1) (Kj 2) (Kj 3) (Kj 4) (Kj 5) ≠ 0:=by
 rw [<-Q3, <-Lg 0, <-Lg 1, <-Lg 2, <-Lg 3, <-Lg 4, <-Lg 5]
 decide+kernel
private theorem UN (h AFb ALm ANG Aye x₄:F):
 Lw h (h*AFb) (AFb^2+h*ALm) (ALm^2+h*ANG) (ANG^2+h*Aye) (Aye^2+h*x₄) (x₄^2)=0:=by
 unfold Lw
 have h1:(h*AFb)^2+h^2*(AFb^2+h*ALm)=h^3*ALm:=by
  rw [mul_pow,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h2:(h^3*ALm)^2+h^6*(ALm^2+h*ANG)=h^7*ANG:=by
  rw [mul_pow,<-pow_mul,show 3*2=6 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h3:(h^7*ANG)^2+h^14*(ANG^2+h*Aye)=h^15*Aye:=by
  rw [mul_pow,<-pow_mul,show 7*2=14 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h4:(h^15*Aye)^2+h^30*(Aye^2+h*x₄)=h^31*x₄:=by
  rw [mul_pow,<-pow_mul,show 15*2=30 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,h3,h4,mul_pow,<-pow_mul,show 31*2=62 by decide,CharTwo.add_self_eq_zero]
private theorem UD (η:BF64→+*F) (A:F[X]) (da:A.natDegree<=16)
    {H:F[X]} (eq:C (η Cc9)*H=C (η CdA)):
 0<(linear η Akt-(H-C (η AdA))*linear η Aen+A^2-H*A).natDegree:=by
 by_contra! lo
 let DdP:=C (η Cc9)*A
 have dz:DdP.natDegree<=16:=(natDegree_C_mul_le _ _).trans da
 have k:=natDegree_mul_le (p:=(C (η Cc9))^2)
   (q:=linear η Akt-(H-C (η AdA))*linear η Aen+A^2-H*A)
 rw[natDegree_pow,natDegree_C] at k
 have v:(C (η Cc9))^2*(linear η Akt-(H-C (η AdA))*linear η Aen+A^2-H*A)=
    C (η (Cc9^2))*linear η Akt+C (η (Cc9*(CdA+Cc9*AdA)))*linear η Aen+DdP^2+C (η CdA)*DdP:=by
   simp only[DdP,sub_eq_add_neg,CharTwo.neg_eq,map_pow,map_mul,map_add]
   rw[<-eq]
   ring
 rw[v] at k
 have step (n:ℕ):η (Kj n)=(DdP^2).coeff (2^n)+η CdA*DdP.coeff (2^n):=by
  have hi:=coeff_eq_zero_of_natDegree_lt (n:=2^n) (k.trans_lt (by have:=(show 0<(2:ℕ)^n by positivity);omega))
  rw [coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,uek,uek] at hi
  rw [Kj,map_add,map_mul,map_mul]
  rw[add_assoc] at hi
  exact (eq_neg_of_add_eq_zero_left hi).trans (CharTwo.neg_eq _)
 have no:=(map_ne_zero η).mpr U6
 simp only [Lw,map_add,map_mul,map_pow,step,EgX] at no
 apply no
 norm_num [coeff_eq_zero_of_natDegree_lt (dz.trans_lt (show 16<32 by decide))]
 exact UN _ _ _ _ _ _
theorem M7W (η:BF64→+*F) {e p:F[X]} (he:0<e.natDegree)
    (dp:p.natDegree<=e.natDegree+16) {H:F[X]} (eq:C (η Cc9)*H=C (η CdA)):
 2*e.natDegree<(e^2*linear η Akt+p^2-C (η AdA)*p*e-(H-C (η AdA))*(e*linear η Aen+p)*e).natDegree:=by
 obtain ⟨A,B,bl,ef⟩:=Dgq e p he
 have en:e≠0:=by intro z;rw [z,natDegree_zero] at he;omega
 have da:=GBx A B e p _ en dp bl.le ef
 have o:=UD η A da eq
 have nz:linear η Akt-(H-C (η AdA))*linear η Aen+A^2-H*A ≠0:=by
  intro z;rw [z,natDegree_zero] at o;omega
 have h:=natDegree_mul (pow_ne_zero 2 en) nz
 rw [natDegree_pow] at h
 have b0:η Cc9≠0:=(map_ne_zero η).mpr (by decide+kernel)
 have d:=congrArg natDegree eq
 rw[natDegree_C_mul b0,natDegree_C] at d
 have t:(B^2-H*B*e).natDegree<=2*e.natDegree:=by
   apply (natDegree_sub_le _ _).trans
   rw [natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
 have eq':e^2*linear η Akt+p^2-C (η AdA)*p*e-(H-C (η AdA))*(e*linear η Aen+p)*e=
   e^2*(linear η Akt-(H-C (η AdA))*linear η Aen+A^2-H*A)+(B^2-H*B*e):=by
  rw [<-ef,add_pow_char _ _ 2];ring
 rw [eq',natDegree_add_eq_left_of_natDegree_lt (by omega)]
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
private theorem Gcs (η:BF64→+*F) {e p B J:F[X]}
    (he:0<e.natDegree) (WU:IsCoprime p e)
    (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η Aen+p)
    (w:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-B*(V*e)-J*e^2):
    e.natDegree<=W.natDegree:=by
  by_contra! low
  obtain ⟨U,R,rl,eq⟩:=Dgq e p he
  have en:e≠0:=by intro z;rw[z,natDegree_zero] at he;omega
  have rn:R≠0:=by
    intro z
    have nd:e∣p:=⟨U,by rw[<-eq,z,zero_add]⟩
    have uni:=WU.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  let H:=C (η AdA)+B
  let P:=linear η Akt+U^2-C (η AdA)*U-B*(linear η Aen+U)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw[natDegree_pow] at d
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  have hz:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn rn) en
    rw[natDegree_mul hn rn,dh] at d
    have:=natDegree_pow R 2
    rw[id,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low
    omega
  have eb:B=C (η AdA):=by
    rw [eq_neg_of_add_eq_zero_right hz,CharTwo.neg_eq]
  have q:linear η Akt+C (η AdA)*linear η Aen+0*linear η BCk+J+U^2=0:=by
    unfold P at pz
    rw[eb] at pz
    simp only[sub_eq_add_neg,CharTwo.neg_eq] at pz
    linear_combination pz-C (η AdA)*U*CharTwo.two_eq_zero (R:=F[X])
  have ds:(U^2).derivative=0:=by
    rw [pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
  have de:=congrArg derivative q
  rw [derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero j,
    derivative_C,add_zero,map_zero] at de
  apply JtX η 0 natDegree_zero _ de
  rw [add_zero,<-map_mul,<-map_mul,<-map_sub,<-map_sub]
  exact C_ne_zero.mpr ((map_ne_zero η).mpr (by rw [CharTwo.sub_eq_add];decide+kernel))
theorem LYv [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0) (WU:IsCoprime p e)
    (lo:8192<max (256*e.natDegree+128) (256*p.natDegree))
    (O1:p.natDegree=e.natDegree+16):
    uvA.Independent e (e*linear η AAZ+p) (linear η ABx) \/
      (12288<=256*p.natDegree/\ uvA.u56 e (e*linear η AAZ+p) (linear η ABx)):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=CUO η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have he:0<e.natDegree:=by omega
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  let V:=e*ALt+p
  have nz:ALt≠0:=by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul en nz
    unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
  let AT4:=e^2*W₀+p^2-h*p*e
  have ds:AT4.natDegree<=2*e.natDegree+32:=by
    unfold AT4
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=D9G AT4 (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=AT4-B*(V*e)-J*e^2
  have nw:W.natDegree<=2*e.natDegree+32:=lw.trans ds
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have pv:V=e*linear η Aen+p:=by rw[<-eV]
  have pw:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh]
  have low:=Gcs η he WU dB dJ V W pv pw
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at low;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W AT4 V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':udn (h+B):=u2Q ph (u6g dB)
  have pu':udn (u+J):=u2Q pu (u6g dJ)
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases Qm:2*e.natDegree<W.natDegree+32
  . left
    exact M2E en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) Qm
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      an bn da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
  right
  have D:b*(h+B)-g≠0:=by
    intro z
    have eq:=sub_eq_zero.mp z
    rw[eb,eg] at eq
    have FPg:=M7W η he O1.le eq
    have eq':e^2*linear η Akt+p^2-C (η AdA)*p*e-((h+B)-C (η AdA))*(e*linear η Aen+p)*e=
        W+J*e^2:=by rw[<-eh,pw,pv,<-eh];ring
    rw [eq'] at FPg
    have t:(W+J*e^2).natDegree<=2*e.natDegree:=
      (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    omega
  refine ⟨by omega,?_⟩
  exact IE9 en dl dt dv (W:=W) (by omega) (by decide) (by decide)
    bn D da db dd dg dh' dj pa pb pj pk pc pd pg ph' pu' ll rv rw0
theorem HDa [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0) (WU:IsCoprime p e)
    (lo:8192<max (256*e.natDegree+128) (256*p.natDegree))
    (_hi:max e.natDegree p.natDegree<=55) (O1:p.natDegree=e.natDegree+16):
    uvA.Independent e (e*linear η AAZ+p) (linear η ABx) \/
      (12288<=256*p.natDegree/\ uvA.u56 e (e*linear η AAZ+p) (linear η ABx)):=
  LYv η en WU lo O1
theorem Okl [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0) (WU:IsCoprime p e)
    (he:0<e.natDegree) (O1:p.natDegree=e.natDegree+16):
    uvA.GR0 e (e*linear η AAZ+p) (linear η ABx) \/
      (12288<=256*p.natDegree/\ uvA.u56 e (e*linear η AAZ+p) (linear η ABx)):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=CUO η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η ABx;let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have dj:j.natDegree=0:=by rw [ej,natDegree_C]
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  let V:=e*ALt+p
  have nz:ALt ≠ 0:=by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul en nz;unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have vn:V ≠ 0:=by intro z;rw [z,natDegree_zero] at dv;omega
  let AT4:=e ^ 2*W₀+p ^ 2 -h*p*e
  have ds:AT4.natDegree<=2*e.natDegree+32:=by
    unfold AT4;have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=D9G AT4 (V*e) (e ^ 2) (by omega) (by omega) (by omega)
  let W:=AT4 -B*(V*e) -J*e ^ 2
  have nw:W.natDegree<=2*e.natDegree+32:=lw.trans ds
  change W.natDegree ≠ (V*e).natDegree at ne
  change W.natDegree ≠ (e ^ 2).natDegree at nu
  have pv:V=e*linear η Aen+p:=by rw [<-eV]
  have pw:W=e ^ 2*linear η Akt+p ^ 2 -C (η AdA)*p*e -B*(V*e) -J*e ^ 2:=by
    rw [<-eW, <-eh]
  have low:=Gcs η he WU dB dJ V W pv pw
  have wn:W ≠ 0:=by intro wz;rw [wz,natDegree_zero] at low;omega
  have rv:R=V+(a*L+b*T+c)*e:=by unfold V L R;rw [rr];ring
  have rw0:R ^ 2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e ^ 2:=by
    unfold W AT4 V L R;rw [add_pow_char _ _ 2,mul_pow,ss];ring
  have ph':udn (h+B):=u2Q ph (u6g dB)
  have pu':udn (u+J):=u2Q pu (u6g dJ)
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases Qm:2*e.natDegree<W.natDegree+32
  . left
    exact FIO en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) Qm
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
  . right
    have D:b*(h+B) -g ≠ 0:=by
      intro z
      have eq:=sub_eq_zero.mp z
      rw [eb,eg] at eq
      have FPg:=M7W η he O1.le eq
      have eq':e ^ 2*linear η Akt+p ^ 2 -C (η AdA)*p*e -
          ((h+B) -C (η AdA))*(e*linear η Aen+p)*e=W+J*e ^ 2:=by
        rw [<-eh,pw,pv, <-eh];ring
      rw [eq'] at FPg
      have t:(W+J*e ^ 2).natDegree<=2*e.natDegree:=
        (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
      omega
    refine ⟨by omega,?_⟩
    exact IE9 en dl dt dv (W:=W) (by omega) (by decide) (by decide)
      bn D da db dd dg dh' dj pa pb pj pk pc pd pg ph' pu' ll rv rw0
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
private def LI:BF64:=HE 1573480684086444296
private def LL:BF64:=HE 1571485209040464849
private def LP:BF64:=HE 16789778488153925753
private def K9:BF64:=HE 5149165486786560771
private theorem QL:LI ^ 256=Gbl:=by
  rw [show (256:ℕ)=2 ^ 8 by decide, <-FastBF64.HSY];decide+kernel
private theorem Qn:LL ^ 256=D2o:=by
  rw [show (256:ℕ)=2 ^ 8 by decide, <-FastBF64.HSY];decide+kernel
private theorem Qv:LP ^ 256=DoX:=by
  rw [show (256:ℕ)=2 ^ 8 by decide, <-FastBF64.HSY];decide+kernel
private theorem RK:K9*pI BCk 6=1:=by
  rw [<-FastBF64.BR7];decide+kernel
private abbrev P3:=List (ℕ × ℕ × ℕ × BF64)
private def K3 {F:Type} [Field F] [CharP F 2] (η:BF64→+*F) (vx vy vz:F) (p:P3):F:=
  (p.map fun t=>η t.2.2.2*vx ^ t.1*vy ^ t.2.1*vz ^ t.2.2.1).sum
private def K4 (p q:P3):P3:=
  p.flatMap fun a=>q.map fun b=>(a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,FastBF64.Bo4 a.2.2.2 b.2.2.2)
private def L7 (p:P3) (i j k:ℕ):BF64:=
  (p.filter fun t=>t.1==i && t.2.1==j && t.2.2.1==k).foldl (fun acc t=>acc+t.2.2.2) 0
private def L5:List (ℕ × ℕ × ℕ):=
  (List.range 5).flatMap fun i=>
    (List.range (5 -i)).flatMap fun j=>
      (List.range (5 -i -j)).map fun k=>(i,j,k)
private def Ln (p:P3):List BF64:=
  L5.map fun m=>L7 p m.1 m.2.1 m.2.2
private theorem L9 {F:Type} [Field F] [CharP F 2] (η:BF64→+*F) (vx vy vz:F) (p q:P3):
    K3 η vx vy vz (p++q)=K3 η vx vy vz p+K3 η vx vy vz q:=by
  simp [K3]
private theorem Pq {F:Type} [Field F] [CharP F 2] (η:BF64→+*F) (vx vy vz:F)
    (a:ℕ × ℕ × ℕ × BF64) (q:P3):
    K3 η vx vy vz (q.map fun b=>(a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,FastBF64.Bo4 a.2.2.2 b.2.2.2))=
    (η a.2.2.2*vx ^ a.1*vy ^ a.2.1*vz ^ a.2.2.1)*K3 η vx vy vz q:=by
  induction q with
  | nil=>simp [K3]
  | cons b qs ihq=>
    simp only [K3,List.map_cons,List.sum_cons,mul_add] at ihq ⊢
    rw [ihq];congr 1
    rw [FastBF64.BR7,map_mul,pow_add,pow_add,pow_add];ring
private theorem K8 {F:Type} [Field F] [CharP F 2] (η:BF64→+*F) (vx vy vz:F) (p q:P3):
    K3 η vx vy vz (K4 p q)=K3 η vx vy vz p*K3 η vx vy vz q:=by
  induction p with
  | nil=>simp [K4,K3]
  | cons a ps ih=>
    change K3 η vx vy vz ((q.map fun b=>(a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,FastBF64.Bo4 a.2.2.2 b.2.2.2))++K4 ps q)=_
    rw [L9,Pq,ih]
    simp only [K3,List.map_cons,List.sum_cons,add_mul]
private theorem Nt {F:Type} [Field F] (η:BF64→+*F) (l:P3) (acc:BF64):
    η (l.foldl (fun a t=>a+t.2.2.2) acc)=η acc+(l.map fun t=>η t.2.2.2).sum:=by
  induction l generalizing acc with
  | nil=>simp
  | cons t ts ih=>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,map_add];ring
private theorem Mp {F:Type} [Field F] [CharP F 2] (η:BF64→+*F) (vx vy vz:F)
    (p:P3) (AOH:∀ t∈p,t.1+t.2.1+t.2.2.1<=4):
    K3 η vx vy vz p=(L5.map fun m=>η (L7 p m.1 m.2.1 m.2.2)*vx ^ m.1*vy ^ m.2.1*vz ^ m.2.2).sum:=by
  have S3:L5.Nodup:=by decide+kernel
  have HUj:∀ (l:List (ℕ × ℕ × ℕ)) (f g:ℕ × ℕ × ℕ ->F),
      (l.map fun m=>f m+g m).sum=(l.map f).sum+(l.map g).sum:=by
    intro l f g;induction l with
    | nil=>simp
    | cons a as ih=>simp only [List.map_cons,List.sum_cons,ih];ring
  have hzero:∀ l:List (ℕ × ℕ × ℕ),(l.map fun _=>(0:F)).sum=0:=by
    intro l;induction l with | nil=>rfl | cons _ _ ih=>simp [ih]
  induction p with
  | nil=>
    have hz:∀ m∈L5,η (L7 [] m.1 m.2.1 m.2.2)*vx ^ m.1*vy ^ m.2.1*vz ^ m.2.2=0:=by
      intro m _;simp [L7]
    rw [K3,List.map_nil,List.sum_nil,List.map_congr_left hz,hzero]
  | cons t ts ih=>
    have ht:=AOH t (List.mem_cons_self ..)
    have hts:∀ u∈ts,u.1+u.2.1+u.2.2.1<=4:=fun u hu=>AOH u (List.mem_cons_of_mem _ hu)
    rw [K3,List.map_cons,List.sum_cons, <-K3,ih hts]
    have A2R (m:ℕ × ℕ × ℕ):
        η (L7 (t::ts) m.1 m.2.1 m.2.2)*vx ^ m.1*vy ^ m.2.1*vz ^ m.2.2=
        (if t.1==m.1 && t.2.1==m.2.1 && t.2.2.1==m.2.2 then η t.2.2.2*vx ^ t.1*vy ^ t.2.1*vz ^ t.2.2.1 else 0)+
        η (L7 ts m.1 m.2.1 m.2.2)*vx ^ m.1*vy ^ m.2.1*vz ^ m.2.2:=by
      unfold L7
      rw [List.filter_cons]
      split_ifs with hc
      . rw [List.foldl_cons,zero_add,Nt,Nt,map_zero,zero_add]
        simp only [Bool.and_eq_true,beq_iff_eq] at hc
        rcases hc with ⟨⟨h1,h2⟩,h3⟩;rw [h1,h2,h3];ring
      . rw [zero_add]
    rw [List.map_congr_left (fun m _=>A2R m),HUj];congr 1
    let f:ℕ × ℕ × ℕ ->F:=fun m=>if t.1==m.1 && t.2.1==m.2.1 && t.2.2.1==m.2.2 then η t.2.2.2*vx ^ t.1*vy ^ t.2.1*vz ^ t.2.2.1 else 0
    have AEr:(t.1,t.2.1,t.2.2.1)∈L5:=by
      simp only [L5,List.mem_flatMap,List.mem_map,List.mem_range]
      exact ⟨t.1,by omega,t.2.1,by omega,t.2.2.1,by omega,rfl⟩
    have Q9:∀ l:List (ℕ × ℕ × ℕ),l.Nodup ->(t.1,t.2.1,t.2.2.1)∈l ->
        (l.map f).sum=η t.2.2.2*vx ^ t.1*vy ^ t.2.1*vz ^ t.2.2.1:=by
      intro l hl hm
      induction l with
      | nil=>cases hm
      | cons a as iha=>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp hm with rfl | hma
        . have hz:∀ b∈as,f b=0:=fun b hb=>by
            simp only [f];split_ifs with hc
            . simp only [Bool.and_eq_true,beq_iff_eq] at hc
              exfalso;apply hl.1;rcases b with ⟨b1,b2,b3⟩;rcases hc with ⟨⟨rfl,rfl⟩,rfl⟩;exact hb
            . rfl
          have h0:(as.map f).sum=0:=by rw [List.map_congr_left hz,hzero]
          rw [h0,add_zero];simp [f]
        . have ha0:f a=0:=by
            simp only [f];split_ifs with hc
            . simp only [Bool.and_eq_true,beq_iff_eq] at hc
              exfalso;apply hl.1;rcases a with ⟨a1,a2,a3⟩;rcases hc with ⟨⟨rfl,rfl⟩,rfl⟩;exact hma
            . rfl
          rw [ha0,zero_add,iha hl.2 hma]
    exact (Q9 L5 S3 AEr).symm
private theorem Nr {F:Type} [Field F] [CharP F 2] (η:BF64→+*F) (vx vy vz:F)
    (p q:P3) (hp:∀ t∈p,t.1+t.2.1+t.2.2.1<=4) (hq:∀ t∈q,t.1+t.2.1+t.2.2.1<=4)
    (heq:Ln p=Ln q):K3 η vx vy vz p=K3 η vx vy vz q:=by
  rw [Mp η vx vy vz p hp,Mp η vx vy vz q hq]
  have h1:∀ (l:List (ℕ × ℕ × ℕ)) (f1 f2:ℕ × ℕ × ℕ ->BF64),l.map f1=l.map f2 ->
      (l.map fun m=>η (f1 m)*vx ^ m.1*vy ^ m.2.1*vz ^ m.2.2).sum=
      (l.map fun m=>η (f2 m)*vx ^ m.1*vy ^ m.2.1*vz ^ m.2.2).sum:=by
    intro l f1 f2 h
    induction l with
    | nil=>rfl
    | cons a as iha=>
      simp only [List.map_cons,List.cons.injEq] at h
      simp only [List.map_cons,List.sum_cons,h.1,iha h.2]
  exact h1 L5 _ _ heq
private def Mc:P3:=[(0,0,0,LL),(1,0,0,LP),(0,0,1,LI)]
private def Lx:P3:=[(0,0,0,LL),(1,0,0,LP),(0,1,0,1),(0,0,1,LI)]
private def LC (p:P3):P3:=
  (L5.map fun m=>(m.1,m.2.1,m.2.2,L7 p m.1 m.2.1 m.2.2)).filter fun t=>t.2.2.2 !=0
private theorem Po {F:Type} [Field F] [CharP F 2] (η:BF64→+*F) (vx vy vz:F) (l:P3):
    K3 η vx vy vz (l.filter fun t=>t.2.2.2 !=0)=K3 η vx vy vz l:=by
  induction l with
  | nil=>rfl
  | cons t ts ih=>
    rw [List.filter_cons]
    by_cases h0:t.2.2.2=0
    . simp only [h0,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,K3,List.map_cons,List.sum_cons,map_zero,zero_mul,zero_add] at ih ⊢
      exact ih
    . have hb:(t.2.2.2 !=0)=true:=bne_iff_ne.mpr h0
      simp only [hb,↓reduceIte,K3,List.map_cons,List.sum_cons] at ih ⊢
      exact congrArg _ ih
private theorem M5 {F:Type} [Field F] [CharP F 2] (η:BF64→+*F) (vx vy vz:F)
    (p:P3) (hp:∀ t∈p,t.1+t.2.1+t.2.2.1<=4):
    K3 η vx vy vz (LC p)=K3 η vx vy vz p:=by
  rw [LC,Po,Mp η vx vy vz p hp]
  simp only [K3,List.map_map,Function.comp_def]
private def K6 (k:ℕ):P3:=
  [(0,0,0,pI C7M k+FastBF64.Bo4 K9 (pI BCk k)),
   (1,0,0,pI Akt k+FastBF64.Bo4 AdA (pI Aen k)+(if k=0 then pI CqX 0 else 0)),
   (0,1,0,pI Aen k),
   (0,0,1,pI CyV k)]
private def P5:P3:=[(0,0,0,pI C7M 0),(1,0,0,pI CqX 0),(0,0,1,pI CyV 0)]
private def L8:P3:=LC (K4 Lx Lx)
private def Mo:P3:=LC (K4 Mc Lx)
private def N0:P3:=LC (K4 Mc (K6 0)++K4 P5 Lx)
private def N1:P3:=LC (K4 [(1,0,0,1)] (K4 (K6 5) (K6 5))++L8)
private def Lq (k:ℕ):P3:=
  LC (K4 [(1,0,0,1)] (K4 (K6 (k -1)) (K6 (k -1)))++
    K4 Mo (K6 k)++
    K4 L8 [(0,0,0,pI C7M k),(0,0,1,pI CyV k)])
private def SF:BF64:=HE 4163467190438919555
private def SS:BF64:=HE 7613873537013759930
private def SW:BF64:=HE 12787135731975987201
private def Sm:BF64:=HE 3235591356829872608
private def MT:P3:=
  K4 [(0,0,0,SF)] (K6 1)++K4 [(0,0,0,SS)] (K6 2)++
  K4 [(0,0,0,SW)] (K6 3)++K4 [(0,0,0,Sm)] (K6 4)
private theorem Q0:Ln MT=Ln [(0,0,0,1)]:=by decide+kernel
private theorem Q4:∀ t∈MT,t.1+t.2.1+t.2.2.1<=4:=by decide+kernel
private def Uh:P3:=[(0,0,0,HE 2607624979621687966),(0,0,1,HE 1140925175238862720),(0,0,2,HE 15073656095985154832),(0,1,0,HE 3622096491848151307),(0,1,1,HE 15446037846443086288),(0,2,0,HE 6292068590344156880),(1,0,0,HE 6902713936683157022),(1,0,1,HE 5841362322244739192),(1,1,0,HE 6370001434552454044),(2,0,0,HE 14072511198059944264)]
private def Uj:P3:=[(0,0,0,HE 12474583548156879576),(0,0,1,HE 4360980399977300597),(0,1,0,HE 11805841332202997992),(1,0,0,HE 15075640373175516038)]
private def Uk:P3:=[(0,0,0,HE 15782128446185318338),(0,0,1,HE 18134095125036481317),(0,1,0,HE 12670709456136793959),(1,0,0,HE 17394300980274758385)]
private def Ul:P3:=[(0,0,0,HE 4814410452517160344),(0,0,1,HE 14359691561874629582),(0,1,0,HE 6963051665973648447),(1,0,0,HE 8796426618673613602)]
private def Um:P3:=[(0,0,0,HE 11116435017362711844),(0,0,1,HE 11758026698615422546),(0,1,0,HE 8109387488564351069),(1,0,0,HE 15043852488850650444)]
private def Un:P3:=[(0,0,0,HE 18212719902146690237),(0,0,1,HE 17713030468971406655),(0,1,0,HE 13175489336775146021),(1,0,0,HE 4875632719607165730)]
private def MZ:P3:=
  K4 Uh N0++K4 Uj (Lq 1)++K4 Uk (Lq 2)++
  K4 Ul (Lq 3)++K4 Um (Lq 4)++K4 Un N1
private theorem Q1:Ln MZ=Ln L8:=by decide+kernel
private theorem Q6:∀ t∈MZ,t.1+t.2.1+t.2.2.1<=4:=by decide+kernel
private theorem Q7:∀ t∈L8,t.1+t.2.1+t.2.2.1<=4:=by decide+kernel
private theorem Rd {F:Type} [Field F] [CharP F 2] (η:BF64→+*F)
    (A γ a_r g_r:F) (q:F[X]) (dq:q.natDegree=32)
    (N5:a_r ^ 256=η CdA+A+γ*η Cc9)
    (N7:g_r ^ 256=γ)
    (hw:∀ k,k<=6 ->(q ^ 2+C γ*q+linear η Akt+C (γ+η AdA)*linear η Aen+C A*linear η BCk).coeff (2 ^ k)=0)
    (hq:∀ k,k<=6 ->(C a_r*q ^ 2+C (η LL+g_r*η LI+a_r*η LP)*q+
      linear η C7M+C g_r*linear η CyV+C a_r*linear η CqX).coeff (2 ^ k)=0):False:=by
  let L6:=η LL+g_r*η LI+a_r*η LP
  let vx:=a_r
  let vy:=a_r*γ
  let vz:=g_r
  let D:=vy+L6
  have ASi (xs:List BF64) (k:ℕ):(linear η xs).coeff (2 ^ k)=η (pI xs k):=uek η xs k
  have hsq (k:ℕ):(q ^ 2).coeff (2 ^ (k+1))=(q.coeff (2 ^ k)) ^ 2:=by
    rw [EgX,if_pos ⟨2 ^ k,by ring⟩,show 2 ^ (k+1)/2=2 ^ k by rw [pow_succ];omega]
  have FRx:(q ^ 2).coeff (2 ^ 0)=0:=by rw [EgX];simp
  have hq6:q.coeff (2 ^ 6)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have Ur:η K9*η (pI BCk 6)=1:=by rw [<-map_mul,RK,map_one]
  have N4:=hw 6 (by decide)
  have Md:=hq 6 (by decide)
  simp only [coeff_add,coeff_C_mul,ASi,hsq,hq6,mul_zero,add_zero] at N4 Md
  have Tq:pI Akt 6=0:=by decide+kernel
  have To:pI Aen 6=0:=by decide+kernel
  have Tf:pI C7M 6=1:=by decide+kernel
  have T9:pI CyV 6=0:=by decide+kernel
  have TT:pI CqX 6=0:=by decide+kernel
  simp only [Tq,To,map_zero,mul_zero,add_zero,zero_add] at N4
  simp only [Tf,T9,TT,map_one,map_zero,mul_zero,add_zero,zero_add] at Md
  have Uq:a_r*A=η K9:=by
    have h1:a_r*(q.coeff (2 ^ 5)) ^ 2=1:=by
      have:=CharTwo.add_eq_zero.mp Md;exact this
    have h2:(q.coeff (2 ^ 5)) ^ 2=A*η (pI BCk 6):=CharTwo.add_eq_zero.mp N4
    rw [h2] at h1
    calc a_r*A=a_r*A*(η K9*η (pI BCk 6)):=by rw [Ur,mul_one]
      _=(a_r*(A*η (pI BCk 6)))*η K9:=by ring
      _=1*η K9:=by rw [h1]
      _=η K9:=one_mul _
  have hR (k:ℕ) (hk:k<=5):D*q.coeff (2 ^ k)=K3 η vx vy vz (K6 k):=by
    have V1:=hw k (by omega)
    have Us:=hq k (by omega)
    have Td:(if k=0 then pI CqX 0 else 0)=pI CqX k:=by
      interval_cases k<;>decide+kernel
    simp only [K6,K3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      FastBF64.BR7,pow_zero,pow_one,mul_one,add_zero,map_add,map_mul,Td]
    change (a_r*γ+L6)*q.coeff (2 ^ k)=_
    have comb:a_r*(q ^ 2+C γ*q+linear η Akt+C (γ+η AdA)*linear η Aen+C A*linear η BCk).coeff (2 ^ k)+
        (C a_r*q ^ 2+C L6*q+linear η C7M+C g_r*linear η CyV+C a_r*linear η CqX).coeff (2 ^ k)=0:=by
      rw [V1,Us,mul_zero,add_zero]
    simp only [coeff_add,coeff_C_mul,ASi] at comb
    have Rt:(a_r*γ+L6)*q.coeff (2 ^ k)+
        ((η (pI C7M k)+η K9*η (pI BCk k))+
         (η (pI Akt k)+η AdA*η (pI Aen k)+η (pI CqX k))*vx+
         η (pI Aen k)*vy+η (pI CyV k)*vz)=0:=by
      dsimp only [vx,vy,vz]
      have h2:(2:F)=0:=CharTwo.two_eq_zero
      linear_combination comb -a_r*(q ^ 2).coeff (2 ^ k)*h2 -η (pI BCk k)*Uq
    have Rv:(a_r*γ+L6)*q.coeff (2 ^ k)=
        ((η (pI C7M k)+η K9*η (pI BCk k))+
         (η (pI Akt k)+η AdA*η (pI Aen k)+η (pI CqX k))*vx+
         η (pI Aen k)*vy+η (pI CyV k)*vz):=CharTwo.add_eq_zero.mp Rt
    rw [Rv];ring
  by_cases hD:D=0
  . have hr1:K3 η vx vy vz (K6 1)=0:=by rw [<-hR 1 (by decide),hD,zero_mul]
    have hr2:K3 η vx vy vz (K6 2)=0:=by rw [<-hR 2 (by decide),hD,zero_mul]
    have hr3:K3 η vx vy vz (K6 3)=0:=by rw [<-hR 3 (by decide),hD,zero_mul]
    have hr4:K3 η vx vy vz (K6 4)=0:=by rw [<-hR 4 (by decide),hD,zero_mul]
    have hev:=Nr η vx vy vz MT [(0,0,0,1)] Q4 (by decide) Q0
    simp only [MT,L9,K8,hr1,hr2,hr3,hr4,mul_zero,add_zero] at hev
    simp only [K3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      pow_zero,mul_one,add_zero,map_one] at hev
    exact zero_ne_one hev
  . have Pe:K3 η vx vy vz Mc=L6:=by
      simp only [Mc,K3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,L6,vx,vz];ring
    have hdp:K3 η vx vy vz Lx=D:=by
      simp only [Lx,K3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,map_one,D,L6,vx,vy,vz];ring
    have N6:K3 η vx vy vz L8=D*D:=by
      rw [L8,M5 _ _ _ _ _ (by decide+kernel),K8,hdp]
    have T8:K3 η vx vy vz Mo=L6*D:=by
      rw [Mo,M5 _ _ _ _ _ (by decide+kernel),K8,Pe,hdp]
    have TH:K3 η vx vy vz N0=0:=by
      rw [N0,M5 _ _ _ _ _ (by decide+kernel),L9,K8,K8,Pe,hdp, <-hR 0 (by decide)]
      have q0:=hq 0 (by decide)
      simp only [coeff_add,coeff_C_mul,ASi,FRx,mul_zero,zero_add] at q0
      simp only [P5,K3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,vx,vz]
      linear_combination D*q0
    have TR:K3 η vx vy vz N1=0:=by
      rw [N1,M5 _ _ _ _ _ (by decide+kernel),L9,K8,K8,N6, <-hR 5 (by decide)]
      simp only [K3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,map_one,one_mul,vx]
      linear_combination D ^ 2*Md
    have heqk (k:ℕ) (hk1:1<=k) (Ve:k<=4):K3 η vx vy vz (Lq k)=0:=by
      have Sq:∀ t∈K4 [(1,0,0,1)] (K4 (K6 (k -1)) (K6 (k -1)))++
          K4 Mo (K6 k)++
          K4 L8 [(0,0,0,pI C7M k),(0,0,1,pI CyV k)],
          t.1+t.2.1+t.2.2.1<=4:=by interval_cases k<;>decide+kernel
      rw [Lq,M5 _ _ _ _ _ Sq,L9,L9,K8,K8,
        K8,K8,T8,N6, <-hR (k -1) (by omega), <-hR k (by omega)]
      have qk:=hq k (by omega)
      have S0:pI CqX k=0:=by interval_cases k<;>decide+kernel
      have Te:(q ^ 2).coeff (2 ^ k)=(q.coeff (2 ^ (k -1))) ^ 2:=by
        have:k=(k -1)+1:=by omega
        conv_lhs=>rw [this]
        exact hsq (k -1)
      simp only [coeff_add,coeff_C_mul,ASi,Te,S0,map_zero,mul_zero,add_zero] at qk
      simp only [K3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        pow_zero,pow_one,mul_one,add_zero,map_one,one_mul,vx,vz]
      linear_combination D ^ 2*qk
    have hev:=Nr η vx vy vz MZ L8 Q6 Q7 Q1
    simp only [MZ,L9,K8,TH,TR,
      heqk 1 (by decide) (by decide),heqk 2 (by decide) (by decide),
      heqk 3 (by decide) (by decide),heqk 4 (by decide) (by decide),
      mul_zero,add_zero,N6] at hev
    exact hD (mul_self_eq_zero.mp hev.symm)
theorem OUY {F:Type} [Field F] [CharP F 2] [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0)
    (de:e.natDegree=0) (O1:p.natDegree=16):
    uvA.GR0 e (e*linear η AAZ+p) (linear η ABx) \/
      ∃ Q:F[X],Q ≠ 0/\ Q.natDegree<=64/\
        ∀ x:F,(e*linear η AAZ+p).eval x=0 ->(e ^ 256*linear η ABx+p ^ 256).eval x=0 ->Q.eval x=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=CUO η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η ABx;let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  set c0:F:=e.coeff 0
  have he0:e=C c0:=eq_C_of_natDegree_eq_zero de
  have hc:c0 ≠ 0:=by intro z;apply en;rw [he0,z,map_zero]
  let V:=e*ALt+p
  have nz:ALt ≠ 0:=by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=32:=by
    have kv:=natDegree_mul en nz;unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have vn:V ≠ 0:=by intro z;rw [z,natDegree_zero] at dv;omega
  let AT4:=e ^ 2*W₀+p ^ 2 -h*p*e
  have ds:AT4.natDegree<=32:=by
    unfold AT4;have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have dve:=natDegree_mul vn en
  obtain ⟨B,dB,lw1,ne1,_⟩:=CWv AT4 (V*e) (by omega)
  let W2:=AT4 -B*(V*e)
  let J:F[X]:=C (W2.coeff 0*(c0 ^ 2)⁻¹)
  have dJ:J.natDegree=0:=natDegree_C _
  let W:=W2 -J*e ^ 2
  have Sz:(J*e ^ 2).natDegree=0:=
    Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
  have lw:W.natDegree<=AT4.natDegree:=(natDegree_sub_le _ _).trans (max_le lw1 (by omega))
  have nw:W.natDegree<=32:=lw.trans ds
  have hW0:W.coeff 0=0:=by
    unfold W J;rw [coeff_sub,he0, <-C_pow,coeff_C_mul,coeff_C_zero,
      mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hc),mul_one,sub_self]
  have ne:W.natDegree ≠ (V*e).natDegree:=by
    change W2.natDegree ≠ (V*e).natDegree at ne1
    by_cases W3:W2.natDegree=0
    . have:W.natDegree<=0:=(natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
      omega
    . have hlt:(J*e ^ 2).natDegree<W2.natDegree:=by omega
      have I8g:W.natDegree=W2.natDegree:=by
        unfold W;rw [sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg];exact hlt)]
      omega
  have rv:R=V+(a*L+b*T+c)*e:=by unfold V L R;rw [rr];ring
  have rw0:R ^ 2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e ^ 2:=by
    unfold W W2 AT4 V L R;rw [add_pow_char _ _ 2,mul_pow,ss];ring
  by_cases wn:W ≠ 0
  . left
    have ph':udn (h+B):=u2Q ph (u6g dB)
    have pu':udn (u+J):=u2Q pu (u6g dJ)
    have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
    have hwp:0<W.natDegree:=by
      by_contra h0;apply wn;have hv0:W.natDegree=0:=by omega
      rw [eq_C_of_natDegree_eq_zero hv0,hW0,map_zero]
    exact FIO en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
  . push Not at wn
    right
    let q:=C c0⁻¹*p
    have dq:q.natDegree=16:=by
      unfold q;rw [natDegree_C_mul (inv_ne_zero hc),O1]
    have hpe:p=C c0*q:=by
      unfold q;rw [<-mul_assoc, <-map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
    let α:=g+(h+B)*b
    let β:=d+(h+B)*a+α*j
    let K7:=α*q ^ 512+β*q ^ 256+(u+J+(h+B)*c+α*k)
    have LR:udn α:=u2Q pg (Avy (u2Q ph (u6g dB)) pb)
    have NL:udn β:=u2Q (u2Q pd (Avy (u2Q ph (u6g dB)) pa)) (Avy LR pj)
    have pP:udn K7:=u2Q (u2Q (Avy LR ⟨q ^ 2,by ring⟩) (Avy NL ⟨q,rfl⟩))
      (u2Q (u2Q (u2Q pu (u6g dJ)) (Avy (u2Q ph (u6g dB)) pc)) (Avy LR pk))
    obtain ⟨Q,hQ⟩:=pP
    have Mx:u.natDegree=16384:=by
      rw [eu,natDegree_pow,udv η C7M 6 (by decide) (by decide+kernel)];norm_num
    have N8:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
    have MN:α.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
    have N9:β.natDegree=0:=by
      have dj0:j.natDegree=0:=by rw [ej,natDegree_C]
      exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
        (natDegree_mul_le.trans (by omega))))
    have Mr:c.natDegree=8192:=by
      rw [ec,natDegree_pow,udv η CyV 5 (by decide) (by decide+kernel)];norm_num
    have M8:k.natDegree=256:=by
      rw [ek,natDegree_pow,udv η CqX 0 (by decide) (by decide+kernel)];norm_num
    have N2:(α*q ^ 512+β*q ^ 256+(J+(h+B)*c+α*k)).natDegree<16384:=by
      refine (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_))
        ((natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt (by omega) ?_)) ?_)))
      . have h:=natDegree_mul_le (p:=α) (q:=q ^ 512);rw [MN,natDegree_pow,dq] at h;omega
      . have h:=natDegree_mul_le (p:=β) (q:=q ^ 256);rw [N9,natDegree_pow,dq] at h;omega
      . have h:=natDegree_mul_le (p:=h+B) (q:=c);rw [N8,Mr] at h;omega
      . have h:=natDegree_mul_le (p:=α) (q:=k);rw [MN,M8] at h;omega
    have dP:K7.natDegree=16384:=by
      have heq:K7=u+(α*q ^ 512+β*q ^ 256+(J+(h+B)*c+α*k)):=by
        unfold K7;ring
      rw [heq,natDegree_add_eq_left_of_natDegree_lt (by rw [Mx];exact N2),Mx]
    have qn:Q ≠ 0:=by intro z;rw [z,zero_pow (by decide)] at hQ;rw [hQ,natDegree_zero] at dP;omega
    have qd:Q.natDegree<=64:=by rw [hQ,natDegree_pow] at dP;omega
    refine ⟨Q,qn,qd,fun x hRx hUx=>?_⟩
    have MP:L.eval x=(q.eval x) ^ 256:=by
      have h1:(e.eval x) ^ 256*L.eval x+(p.eval x) ^ 256=0:=by
        simpa [L,eval_add,eval_mul,eval_pow] using hUx
      rw [he0,eval_C,hpe,eval_mul,eval_C,mul_pow] at h1
      exact mul_left_cancel₀ (pow_ne_zero 256 hc) (CharTwo.add_eq_zero.mp h1)
    have MM:R ^ 2+(h+B)*(R*e)=(α*L ^ 2+β*L+(u+J+(h+B)*c+α*k))*e ^ 2:=by
      have hV:V=R+(a*L+b*T+c)*e:=by
        rw [rv,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      have hT:T=L ^ 2+j*L+k:=by
        change L ^ 2=T+j*L+k at ll
        have h2:(2:F[X])=0:=CharTwo.two_eq_zero;linear_combination -ll -(j*L+k)*h2
      have h2:(2:F[X])=0:=CharTwo.two_eq_zero
      dsimp only [α,β]
      linear_combination rw0+wn+(h+B)*e*hV+(g+(h+B)*b)*e ^ 2*hT+
        (h+B)*(R*e)*h2
    have hev:=congrArg (eval x) MM
    have M9:R.eval x=0:=hRx
    simp only [eval_add,eval_mul,eval_pow,M9,zero_pow (by decide:2 ≠ 0),zero_mul,mul_zero,add_zero] at hev
    have hex:e.eval x ≠ 0:=by rw [he0,eval_C];exact hc
    have h0:=(mul_eq_zero.mp hev.symm).resolve_right (pow_ne_zero 2 hex)
    have PD:(Q.eval x) ^ 256=0:=by
      rw [<-eval_pow, <-hQ]
      simp only [K7,eval_add,eval_mul,eval_pow]
      rw [show (q.eval x) ^ 512=((q.eval x) ^ 256) ^ 2 by ring, <-MP]
      exact h0
    exact eq_zero_of_pow_eq_zero PD
theorem OUZ {F:Type} [Field F] [CharP F 2] [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e ≠ 0)
    (de:e.natDegree=0) (O1:p.natDegree=32):
    uvA.GR0 e (e*linear η AAZ+p) (linear η ABx) \/
      ∃ Q:F[X],Q ≠ 0/\ Q.natDegree<=64/\
        ∀ x:F,(e*linear η AAZ+p).eval x=0 ->(e ^ 256*linear η ABx+p ^ 256).eval x=0 ->Q.eval x=0:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv0,dw0,dn,Hq⟩:=CUO η
  obtain ⟨an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,Hq⟩:=Hq
  obtain ⟨ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=Hq
  let L:=linear η ABx;let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  set c0:F:=e.coeff 0
  have he0:e=C c0:=eq_C_of_natDegree_eq_zero de
  have hc:c0 ≠ 0:=by intro z;apply en;rw [he0,z,map_zero]
  let q:=C c0⁻¹*p
  have dq:q.natDegree=32:=by unfold q;rw [natDegree_C_mul (inv_ne_zero hc),O1]
  have hpe:p=C c0*q:=by
    unfold q;rw [<-mul_assoc, <-map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  let K:=C ((e*ALt+p).coeff 0*c0⁻¹)
  have dK:K.natDegree=0:=natDegree_C _
  let V:=e*ALt+p -K*e
  have Up:V.coeff 0=0:=by
    unfold V K;rw [coeff_sub,he0,coeff_C_mul,coeff_C_zero,
      mul_assoc,inv_mul_cancel₀ hc,mul_one,sub_self]
  have dv1:V.natDegree<=32:=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le.trans (by omega)) O1.le)) (natDegree_mul_le.trans (by omega)))
  have rv:R=V+(a*L+b*T+(c+K))*e:=by unfold V L R;rw [rr];ring
  by_cases vn:V=0
  . right
    let K7:=b*q ^ 512+(a+b*j)*q ^ 256+(c+K+b*k)
    have pP:udn K7:=u2Q (u2Q (Avy pb ⟨q ^ 2,by ring⟩) (Avy (u2Q pa (Avy pb pj)) ⟨q,rfl⟩))
      (u2Q (u2Q pc (u6g dK)) (Avy pb pk))
    obtain ⟨Q,hQ⟩:=pP
    have PR:(b*q ^ 512).natDegree=16384:=by
      have Ut:q ≠ 0:=by intro z;rw [z,natDegree_zero] at dq;omega
      rw [natDegree_mul bn (pow_ne_zero 512 Ut),db,natDegree_pow,dq]
    have N2:((a+b*j)*q ^ 256+(c+K+b*k)).natDegree<16384:=by
      have dj0:j.natDegree=0:=by rw [ej,natDegree_C]
      have Mr:c.natDegree=8192:=by rw [ec,natDegree_pow,udv η CyV 5 (by decide) (by decide+kernel)];norm_num
      have M8:k.natDegree=256:=by rw [ek,natDegree_pow,udv η CqX 0 (by decide) (by decide+kernel)];norm_num
      have T2:(a+b*j).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le da.le (natDegree_mul_le.trans (by omega))))
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ((natDegree_add_le _ _).trans_lt (max_lt
        ((natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))) ?_)))
      . have h:=natDegree_mul_le (p:=a+b*j) (q:=q ^ 256);rw [T2,natDegree_pow,dq] at h;omega
      . have h:=natDegree_mul_le (p:=b) (q:=k);rw [db,M8] at h;omega
    have dP:K7.natDegree=16384:=by
      unfold K7;rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt (by rw [PR];exact N2),PR]
    have qn:Q ≠ 0:=by intro z;rw [z,zero_pow (by decide)] at hQ;rw [hQ,natDegree_zero] at dP;omega
    have qd:Q.natDegree<=64:=by rw [hQ,natDegree_pow] at dP;omega
    refine ⟨Q,qn,qd,fun x hRx hUx=>?_⟩
    have MP:L.eval x=(q.eval x) ^ 256:=by
      have h1:(e.eval x) ^ 256*L.eval x+(p.eval x) ^ 256=0:=by
        simpa [L,eval_add,eval_mul,eval_pow] using hUx
      rw [he0,eval_C,hpe,eval_mul,eval_C,mul_pow] at h1
      exact mul_left_cancel₀ (pow_ne_zero 256 hc) (CharTwo.add_eq_zero.mp h1)
    have MM:R=(b*L ^ 2+(a+b*j)*L+(c+K+b*k))*e:=by
      have hT:T=L ^ 2+j*L+k:=by
        change L ^ 2=T+j*L+k at ll
        have h2:(2:F[X])=0:=CharTwo.two_eq_zero;linear_combination -ll -(j*L+k)*h2
      rw [rv,vn,zero_add,hT];ring
    have hev:=congrArg (eval x) MM
    have M9:R.eval x=0:=hRx
    simp only [eval_add,eval_mul,eval_pow,M9] at hev
    have hex:e.eval x ≠ 0:=by rw [he0,eval_C];exact hc
    have h0:=(mul_eq_zero.mp hev.symm).resolve_right hex
    have PD:(Q.eval x) ^ 256=0:=by
      rw [<-eval_pow, <-hQ]
      simp only [K7,eval_add,eval_mul,eval_pow]
      rw [show (q.eval x) ^ 512=((q.eval x) ^ 256) ^ 2 by ring, <-MP]
      exact h0
    exact eq_zero_of_pow_eq_zero PD
  . have hvp:0<V.natDegree:=by
      by_contra h0;apply vn
      have hv0:V.natDegree=0:=by omega
      rw [eq_C_of_natDegree_eq_zero hv0,Up,map_zero]
    have wt:=pow_ne_zero 2 en
    have e2:=natDegree_pow e 2
    have t0:T ≠ 0:=by intro z;rw [z,natDegree_zero] at dt;omega
    have td:=natDegree_mul t0 wt
    let AT4:=e ^ 2*W₀+p ^ 2 -h*p*e+h*K*e ^ 2
    have ds:AT4.natDegree<=64:=by
      unfold AT4;have:=natDegree_pow p 2
      apply (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))))
      apply (natDegree_sub_le _ _).trans
      exact max_le ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (by omega)) (by omega)))
        (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
    obtain ⟨A,dA,la,na,_⟩:=CWv AT4 (T*e ^ 2) (by omega)
    have dw1:(AT4 -A*(T*e ^ 2)).natDegree<64:=by omega
    have dve:=natDegree_mul vn en
    obtain ⟨B,dB,lw1,ne1,_⟩:=CWv (AT4 -A*(T*e ^ 2)) (V*e) (by omega)
    let W2:=AT4 -A*(T*e ^ 2) -B*(V*e)
    let J:F[X]:=C (W2.coeff 0*(c0 ^ 2)⁻¹)
    have dJ:J.natDegree=0:=natDegree_C _
    let W:=W2 -J*e ^ 2
    have Sz:(J*e ^ 2).natDegree=0:=
      Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
    have lw:W.natDegree<=(AT4 -A*(T*e ^ 2)).natDegree:=
      (natDegree_sub_le _ _).trans (max_le lw1 (by omega))
    have nw:W.natDegree<64:=lw.trans_lt dw1
    have hW0:W.coeff 0=0:=by
      unfold W J;rw [coeff_sub,he0, <-C_pow,coeff_C_mul,coeff_C_zero,
        mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hc),mul_one,sub_self]
    have ne:W.natDegree ≠ (V*e).natDegree:=by
      change W2.natDegree ≠ (V*e).natDegree at ne1
      by_cases W3:W2.natDegree=0
      . have:W.natDegree<=0:=(natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
        omega
      . have hlt:(J*e ^ 2).natDegree<W2.natDegree:=by omega
        have I8g:W.natDegree=W2.natDegree:=by
          unfold W;rw [sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg];exact hlt)]
        omega
    have rw0:R ^ 2=W+(h+B)*(V*e)+(d*L+(g+A)*T+(u+J))*e ^ 2:=by
      unfold W W2 AT4 V L R;rw [add_pow_char _ _ 2,mul_pow,ss];ring
    by_cases wn:W ≠ 0
    . left
      have ph':udn (h+B):=u2Q ph (u6g dB)
      have pg':udn (g+A):=u2Q pg (u6g dA)
      have pc':udn (c+K):=u2Q pc (u6g dK)
      have pu':udn (u+J):=u2Q pu (u6g dJ)
      have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
      have dg':(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
      have hwp:0<W.natDegree:=by
        by_contra h0;apply wn;have hv0:W.natDegree=0:=by omega
        rw [eq_C_of_natDegree_eq_zero hv0,hW0,map_zero]
      exact FIO en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        da db dd dg' dh' pa pb pj pk pm pn pc' pd pg' ph' pu' pt ll tt rv rw0
    . push Not at wn
      right
      let α:=(g+A)+(h+B)*b
      let β:=d+(h+B)*a+α*j
      let K7:=α*q ^ 512+β*q ^ 256+(u+J+(h+B)*(c+K)+α*k)
      have LR:udn α:=u2Q (u2Q pg (u6g dA)) (Avy (u2Q ph (u6g dB)) pb)
      have NL:udn β:=u2Q (u2Q pd (Avy (u2Q ph (u6g dB)) pa)) (Avy LR pj)
      have pP:udn K7:=u2Q (u2Q (Avy LR ⟨q ^ 2,by ring⟩) (Avy NL ⟨q,rfl⟩))
        (u2Q (u2Q (u2Q pu (u6g dJ)) (Avy (u2Q ph (u6g dB)) (u2Q pc (u6g dK)))) (Avy LR pk))
      obtain ⟨Q,hQ⟩:=pP
      by_cases hPz:K7=0
      . exfalso
        have dA0:A=C (A.coeff 0):=eq_C_of_natDegree_eq_zero dA
        have dB0:B=C (B.coeff 0):=eq_C_of_natDegree_eq_zero dB
        have P9:J=C (J.coeff 0):=eq_C_of_natDegree_eq_zero dJ
        have PL:K=C (K.coeff 0):=eq_C_of_natDegree_eq_zero dK
        let As:=A.coeff 0
        let γ:=η AdA+B.coeff 0
        let Nn:=η CdA+As+γ*η Cc9
        let W1:=η D2o+γ*η Gbl+Nn*η DoX
        obtain ⟨a_r,N5⟩:=IsAlgClosed.exists_pow_nat_eq Nn (n:=256) (by decide)
        obtain ⟨g_r,N7⟩:=IsAlgClosed.exists_pow_nat_eq γ (n:=256) (by decide)
        obtain ⟨j_r,hj_r⟩:=IsAlgClosed.exists_pow_nat_eq (J.coeff 0+γ*K.coeff 0) (n:=256) (by decide)
        have Rh:(C a_r*q ^ 2+C (η LL+g_r*η LI+a_r*η LP)*q+
            linear η C7M+C g_r*linear η CyV+C a_r*linear η CqX+C j_r) ^ 256=K7:=by
          rw [show (256:ℕ)=2 ^ 8 by decide]
          simp only [add_pow_char_pow _ _ 2,mul_pow, <-C_pow]
          rw [show (2 ^ 8:ℕ)=256 by decide, <-map_pow, <-map_pow, <-map_pow,
            Qn,QL,Qv,N5,N7,hj_r,show (q ^ 2) ^ 256=q ^ 512 by ring]
          dsimp only [K7,β,α]
          rw [ea,eb,ej,ek,ec,ed,eg,eh,eu,dA0,dB0,P9,PL]
          simp only [Nn,γ,As,map_add,map_mul,coeff_C_zero]
          ring
        have Sn:C a_r*q ^ 2+C (η LL+g_r*η LI+a_r*η LP)*q+
            linear η C7M+C g_r*linear η CyV+C a_r*linear η CqX+C j_r=0:=
          eq_zero_of_pow_eq_zero (Rh.trans hPz)
        have Su:e ^ 2*(q ^ 2+C γ*q+linear η Akt+C (γ+η AdA)*linear η Aen+
            C As*linear η BCk+C (γ*K.coeff 0+J.coeff 0))=0:=by
          have heq:W=e ^ 2*(q ^ 2+C γ*q+linear η Akt+C (γ+η AdA)*linear η Aen+
              C As*linear η BCk+C (γ*K.coeff 0+J.coeff 0)):=by
            have h2:(2:F[X])=0:=CharTwo.two_eq_zero
            unfold W W2 AT4 V
            rw [eW,eV,eT,eh,dA0,dB0,P9,PL,hpe,he0]
            simp only [γ,As,map_add,map_mul,CharTwo.sub_eq_add,coeff_C_zero]
            linear_combination -(C c0 ^ 2*C (η AdA)*linear η Aen)*h2
          rw [<-heq,wn]
        have Re:=(mul_eq_zero.mp Su).resolve_left (pow_ne_zero 2 en)
        refine Rd η As γ a_r g_r q dq N5 N7 ?_ ?_
        . intro k hk
          have h1:=congrArg (fun f:F[X]=>f.coeff (2 ^ k)) Re
          rw [coeff_add,coeff_C,if_neg (by positivity),add_zero,coeff_zero] at h1
          exact h1
        . intro k hk
          have h1:=congrArg (fun f:F[X]=>f.coeff (2 ^ k)) Sn
          rw [coeff_add,coeff_C,if_neg (by positivity),add_zero,coeff_zero] at h1
          exact h1
      . have N8:(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
        have Uo:(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
        have MN:α.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le Uo.le (natDegree_mul_le.trans (by omega))))
        have N9:β.natDegree=0:=by
          have dj0:j.natDegree=0:=by rw [ej,natDegree_C]
          exact Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le
            ((natDegree_add_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
            (natDegree_mul_le.trans (by omega))))
        have Mx:u.natDegree=16384:=by rw [eu,natDegree_pow,udv η C7M 6 (by decide) (by decide+kernel)];norm_num
        have Mr:c.natDegree=8192:=by rw [ec,natDegree_pow,udv η CyV 5 (by decide) (by decide+kernel)];norm_num
        have M8:k.natDegree=256:=by rw [ek,natDegree_pow,udv η CqX 0 (by decide) (by decide+kernel)];norm_num
        have V2:(c+K).natDegree<=8192:=(natDegree_add_le _ _).trans (max_le (by omega) (by omega))
        have V3:(h*K).natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
        have dP:K7.natDegree<=16384:=by
          unfold K7
          refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
            (by have h:=natDegree_mul_le (p:=α) (q:=q ^ 512);rw [MN,natDegree_pow,dq] at h;omega)
            (by have h:=natDegree_mul_le (p:=β) (q:=q ^ 256);rw [N9,natDegree_pow,dq] at h;omega)))
            ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
              ((natDegree_add_le _ _).trans (max_le (by omega) (by omega)))
              (natDegree_mul_le.trans (by rw [N8];omega))))
              (by have h:=natDegree_mul_le (p:=α) (q:=k);rw [MN,M8] at h;omega))))
        have qn:Q ≠ 0:=by intro z;apply hPz;rw [hQ,z,zero_pow (by decide)]
        have qd:Q.natDegree<=64:=by rw [hQ,natDegree_pow] at dP;omega
        refine ⟨Q,qn,qd,fun x hRx hUx=>?_⟩
        have MP:L.eval x=(q.eval x) ^ 256:=by
          have h1:(e.eval x) ^ 256*L.eval x+(p.eval x) ^ 256=0:=by
            simpa [L,eval_add,eval_mul,eval_pow] using hUx
          rw [he0,eval_C,hpe,eval_mul,eval_C,mul_pow] at h1
          exact mul_left_cancel₀ (pow_ne_zero 256 hc) (CharTwo.add_eq_zero.mp h1)
        have MM:R ^ 2+(h+B)*(R*e)=
            (α*L ^ 2+β*L+(u+J+(h+B)*(c+K)+α*k))*e ^ 2:=by
          have hV:V=R+(a*L+b*T+(c+K))*e:=by
            rw [rv,add_assoc,CharTwo.add_self_eq_zero,add_zero]
          have hT:T=L ^ 2+j*L+k:=by
            change L ^ 2=T+j*L+k at ll
            have h2:(2:F[X])=0:=CharTwo.two_eq_zero;linear_combination -ll -(j*L+k)*h2
          have h2:(2:F[X])=0:=CharTwo.two_eq_zero
          dsimp only [α,β]
          linear_combination rw0+wn+(h+B)*e*hV+((g+A)+(h+B)*b)*e ^ 2*hT+
            (h+B)*(R*e)*h2
        have hev:=congrArg (eval x) MM
        have M9:R.eval x=0:=hRx
        simp only [eval_add,eval_mul,eval_pow,M9,zero_pow (by decide:2 ≠ 0),zero_mul,mul_zero,add_zero] at hev
        have hex:e.eval x ≠ 0:=by rw [he0,eval_C];exact hc
        have h0:=(mul_eq_zero.mp hev.symm).resolve_right (pow_ne_zero 2 hex)
        have PD:(Q.eval x) ^ 256=0:=by
          rw [<-eval_pow, <-hQ]
          simp only [K7,eval_add,eval_mul,eval_pow]
          rw [show (q.eval x) ^ 512=((q.eval x) ^ 256) ^ 2 by ring, <-MP]
          exact h0
        exact eq_zero_of_pow_eq_zero PD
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
variable {S:Source F} {p:F[X]} (η:BF64→+*F)
local notation "Hi" => linear η AAZ
local notation "Lo" => linear η ABx
attribute [local irreducible] linear
theorem Jme (f:Frame S 256 8192 Hi Lo p)
    (k c n r M:ℕ)
    (cc:max S.e.natDegree p.natDegree<=c)
    (pos:0<r) (low:r<=256)
    (high:k+8192+n*S.U.natDegree<(M+1)*r)
    (count:(c+k+1)*r<(n+1)*(2*(k+1)))
    (pass:∀ A1 A0:F[X],A1.natDegree<=k ->A0.natDegree<=k ->
      S.U∣A1*Hi+A0 ->A1=0/\ A0=0):Cut S M:=by
  have dh:(Hi).natDegree=8192:=udv η AAZ 13 unA.1 unA.2
  obtain ⟨e0,e1⟩:=f.u4e dh (by decide) c cc
  obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
  have dv:(S.e ^ S.ℓ).natDegree<=S.U.natDegree:=by rw [natDegree_pow,f.len,f.top];omega
  let u:=S.e ^ S.ℓ
  let B (z:Fin (n+1) × Fin 2 × Fin (k+1)):F[X]:=
    Hi ^ z.2.1.val*Polynomial.X ^ z.2.2.val*u ^ z.1.val*S.U ^ (n -z.1.val)
  have pk (z:Fin (n+1) × Fin 2 × Fin (k+1)):ABj S 1 (n*S.ℓ) (c+k) (B z):=by
    have p1:ABj S 1 0 c (Hi ^ z.2.1.val):=by
      have hz:z.2.1.val=0 \/z.2.1.val=1:=by omega
      rcases hz with h0 | h1
      . rw [h0,pow_zero];exact e0
      . rw [h1,pow_one];exact e1
    have p2:ABj S 1 0 (c+k) (Hi ^ z.2.1.val*Polynomial.X ^ z.2.2.val):=
      (p1.shift z.2.2.val).raise (by have:=z.2.2.isLt;omega)
    have q:=(p2.mul (pv.pow z.1.val)).mul (pu.pow (n -z.1.val))
    simp only [mul_zero,add_zero,zero_add] at q
    rw [<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at q
    exact q
  have top (z:Fin (n+1) × Fin 2 × Fin (k+1)):(B z).natDegree<=k+8192+n*S.U.natDegree:=by
    have d1:z.2.1.val<=1:=by omega
    have d2:z.2.2.val<=k:=by have:=z.2.2.isLt;omega
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
    rw [add_assoc]
    refine Nat.add_le_add ?_ ?_
    . apply natDegree_mul_le.trans
      rw [natDegree_pow,dh,natDegree_X_pow]
      omega
    . have h1:(u ^ z.1.val).natDegree<=z.1.val*S.U.natDegree:=by
        rw [natDegree_pow];exact Nat.mul_le_mul_left _ dv
      have h2:(S.U ^ (n -z.1.val)).natDegree<=(n -z.1.val)*S.U.natDegree:=by
        rw [natDegree_pow]
      apply le_trans (Nat.add_le_add h1 h2)
      rw [<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
  have inj (w:Fin (n+1) × Fin 2 × Fin (k+1) ->F) (ne:w ≠ 0):(∑ z,C (w z)*B z) ≠ 0:=by
    let rA (j:Fin (n+1)) (b:Fin 2):F[X]:=row (fun t=>w (j,b,t))
    let W (j:Fin (n+1)):F[X]:=rA j 1*Hi+rA j 0
    have hW (j:Fin (n+1)) (hd:S.U∣W j):rA j 1=0/\ rA j 0=0:=
      pass (rA j 1) (rA j 0) (BYu _) (BYu _) hd
    have A4y (j:Fin (n+1)) (hd:S.U∣W j):W j=0:=by
      obtain ⟨h1,h0⟩:=hW j hd
      simp [W,h1,h0]
    intro zero
    have ACa:(∑ j:Fin (n+1),W j*u ^ j.val*S.U ^ (n -j.val))=0:=by
      rw [<-zero,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_prod_type,Fin.sum_univ_two]
      have mk (b:Fin 2):
          (∑ t:Fin (k+1),C (w (j,b,t))*B (j,b,t))=
            rA j b*Hi ^ b.val*u ^ j.val*S.U ^ (n -j.val):=by
        unfold rA row
        rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        unfold B;ring
      rw [mk 0,mk 1]
      unfold W;simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_one,pow_one];ring
    have z:=uk4.Er0 f.un f.AsZ n W A4y ACa
    apply ne
    funext ⟨j,b,t⟩
    obtain ⟨h1,h0⟩:=hW j (by rw [z j];exact dvd_zero _)
    fin_cases b
    . exact row_zero _ h0 t
    . exact row_zero _ h1 t
  have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × Fin 2 × Fin (k+1)):=by
    simpa only [Fintype.card_prod,Fintype.card_fin] using count
  obtain ⟨g,gn,dg,w⟩:=BhN S B 1 (n*S.ℓ) (c+k) r _ pk top inj (by rw [f.len];exact low) nc
  exact ⟨r,pos,g,gn,dg.trans_lt high,w⟩
private theorem UR (y:ℕ) (lo:2151<=y) (dy:256∣y) (a:y ≠ 4096) (b:y ≠ 8192):
    Function.Injective (fun z:Fin (1+1) × Fin (16+1) × Fin (0+1) × Fin (255+1)=>
      z.1.val*8192+z.2.1.val*y+z.2.2.1.val*0+z.2.2.2.val):=by
  have aux (i j i' j' x x':ℕ) (li:i<=1) (lxx:x<=255) (lx:x'<=255)
      (h:i*8192+j*y+x=i'*8192+j'*y+x') (li':i'<=1):j<=j':=by
    by_contra! ne
    obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le ne.le
    rw [hv,add_mul] at h
    have sm:v<=3:=by
      by_contra! KG
      have bound:4*2151<=v*y:=Nat.mul_le_mul KG lo
      omega
    have Qm:1<=v:=by omega
    interval_cases v<;>omega
  rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  simp only [Nat.mul_zero,add_zero] at eq
  have jj:=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
  have jj':=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
  rw [le_antisymm jj jj'] at eq
  ext<;>dsimp only<;>omega
theorem LqQ (f:Frame S 256 8192 Hi Lo p):S.U.Separable:=by
  have sq (q:F[X]):(q^2).derivative=0:=by
    rw [pow_two,derivative_mul,mul_comm q,CharTwo.add_self_eq_zero]
  have hd (q:F[X]):(q^256).derivative=0:=by
    rw [show (256:ℕ)=128*2 by decide,pow_mul,sq]
  have hl:(Lo).derivative=C (η (HE 15106501456131604877)):=by
    simp only [linear,ABx,ucw.leval,RingHom.comp_apply,derivative_add,derivative_mul,
      derivative_C,derivative_X,sq,mul_zero,mul_one,zero_mul,zero_add,add_zero,map_zero]
  have hu:S.U.derivative=C (η (HE 15106501456131604877))*S.e^S.ℓ:=by
    rw [f.eu,f.len,derivative_add,derivative_mul,hd,hd,hl,mul_zero,add_zero,add_zero]
  have zn:(HE 15106501456131604877) ≠ 0:=by decide+kernel
  have nn:η (HE 15106501456131604877) ≠ 0:=fun h=>zn (η.injective (h.trans (map_zero η).symm))
  change IsCoprime S.U S.U.derivative
  rw [hu]
  have u:IsUnit (C (η (HE 15106501456131604877)):F[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr nn)
  obtain ⟨Q,hQ⟩:=(u.dvd:(C (η (HE 15106501456131604877)):F[X])∣1)
  obtain ⟨a,b,e⟩:=f.AsZ
  refine ⟨a,b*Q,?_⟩
  linear_combination e-(b*S.e^S.ℓ)*hQ
theorem ImN [IsAlgClosed F] (f:Frame S 256 8192 Hi Lo p)
    {R:Finset F} (rt:ujy.A0L S R)
    (lo:3200<=S.U.natDegree) (hi:S.U.natDegree<=9344)
    (k:ℕ) (kr:k+max S.e.natDegree p.natDegree<R.card)
    (ku:k+(8319+164*S.U.natDegree)/256<S.U.natDegree)
    (A B:F[X]) (da:A.natDegree<=k) (db:B.natDegree<=k)
    (dvd:S.U∣A*Hi+B):A=0/\ B=0:=by
  have u:∀ x:F,S.U.eval x=0 ->(A*Hi+B).eval x=0:=by
    obtain ⟨Q,eq⟩:=dvd
    intro x hx
    rw [eq,eval_mul,hx,zero_mul]
  have z:A*p+B*S.e=0:=by
    apply ujy.Dzu _ R
    . exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add da (le_max_right ..)))
        (natDegree_mul_le.trans (Nat.add_le_add db (le_max_left ..))))) kr
    intro x hx
    have j:=(rt x hx).1
    have a:=u x (rt x hx).2.1
    rw [f.ej,eval_add,eval_mul] at j
    rw [eval_add,eval_mul] at a
    rw [eval_add,eval_mul,eval_mul]
    linear_combination A.eval x*j+S.e.eval x*a-A.eval x*S.e.eval x*(Hi).eval x*CharTwo.two_eq_zero (R:=F)
  have zero:A=0:=by
    by_contra an
    let T:=S.U.roots.toFinset
    have card:T.card=S.U.natDegree:=by
      rw [show T=S.U.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (nodup_roots (LqQ η f)),
        IsAlgClosed.card_roots_eq_natDegree]
    have good:ujy.A0L S (T \ A.roots.toFinset):=by
      intro x hx
      obtain ⟨xT,xA⟩:=Finset.mem_sdiff.mp hx
      have vx:S.U.eval x=0:=(mem_roots f.un).mp (Multiset.mem_toFinset.mp xT)
      have ax:A.eval x≠0:=fun h=>xA (Multiset.mem_toFinset.mpr ((mem_roots an).mpr h))
      have a:=u x vx
      have j:=congrArg (eval x) z
      rw [eval_add,eval_mul] at a
      rw [eval_add,eval_mul,eval_mul,eval_zero] at j
      refine ⟨?_,vx,?_⟩
      . apply mul_left_cancel₀ ax
        rw [f.ej,eval_add,eval_mul,mul_zero]
        linear_combination j+S.e.eval x*a-B.eval x*S.e.eval x*CharTwo.two_eq_zero (R:=F)
      intro h
      obtain ⟨C0,D0,cd⟩:=f.AsZ
      have e0:=congrArg (eval x) cd
      rw [f.len,eval_add,eval_mul,eval_mul,vx,eval_pow,h,zero_pow (by decide),mul_zero,mul_zero,zero_add,eval_one] at e0
      exact zero_ne_one e0
    have c:=ujy.BMD (unL.GBJ η f lo hi) good
    have b:T.card<=(T \ A.roots.toFinset).card+A.roots.toFinset.card:=Finset.card_le_card_sdiff_add_card
    have d:=A.roots.toFinset_card_le.trans (card_roots' A)
    omega
  rw [zero,zero_mul,zero_add] at z
  exact ⟨zero,(mul_eq_zero.mp z).resolve_right f.en⟩
theorem R9Z [IsAlgClosed F] (f:Frame S 256 8192 Hi Lo p)
    {R:Finset F} (rt:ujy.A0L S R) (hi:S.U.natDegree<=8192):
    3*R.card<=4300+S.U.natDegree:=by
  have d:=f.top
  by_cases small:S.U.natDegree<3200
  . have low:R.card<=S.U.natDegree:=by
      by_contra! h
      exact f.un (ujy.Dzu S.U R h (fun x hx=>(rt _ hx).2.1))
    by_cases I7b:0<S.e.natDegree
    . have c:=ujy.BMD (uk4.Jiy η f I7b (by omega)) rt
      omega
    by_cases AYf:S.U.natDegree<=2150
    . omega
    have e0:S.e.natDegree=0:=by omega
    have cc:0+max 0 p.natDegree<=32:=by omega
    obtain ⟨u,v⟩:=f.Ag5 e0 (T:=S.U.natDegree) (by omega) cc
    have MG:Cut S ((8447+16*S.U.natDegree)/29):=by
      apply oD u v (flat S) 1 16 0 255 29 _ (by decide) (by rw [f.len];decide)
      . exact UR _ (by omega) (by omega) (by omega) (by omega)
      . omega
      . decide
    have c:=ujy.BMD MG rt
    omega
  by_contra! h
  by_cases sm:S.U.natDegree<=4480
  . have c:=ujy.BMD (unL.GBJ η f (by omega) (by omega)) rt
    omega
  by_cases med:S.U.natDegree<=7808
  . have MG:=Jme η f 1500 31 130 255 ((9692+130*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (ImN η f rt (by omega) (by omega) 1500 (by omega) (by omega))
    have c:=ujy.BMD MG rt
    omega
  have MG:=Jme η f 2720 32 128 255 ((10912+128*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (ImN η f rt (by omega) (by omega) 2720 (by omega) (by omega))
  have c:=ujy.BMD MG rt
  omega
theorem O1k [PerfectRing F 2] (f:Frame S 256 8192 Hi Lo p)
    {R:Finset F} (rt:ujy.A0L S R) (lo:14208<=S.U.natDegree):
    3*R.card<=4550+S.U.natDegree:=by
  have d:=f.top
  by_cases hi:S.U.natDegree<=17152
  . have c:=ujy.BMD (uADQ.M2Q η f (by omega) hi) rt
    omega
  by_cases med:S.U.natDegree<=20352
  . have hd:(Hi).natDegree=8192:=udv η AAZ 13 unA.1 unA.2
    have MG:=f.uDGl hd 2 1 800 80 5 ((17184+S.U.natDegree)/5)
      (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
    have c:=ujy.BMD MG rt
    omega
  have j:=f.jd
  have b:R.card<=S.J.natDegree:=by
    by_contra! h
    exact f.jn (ujy.Dzu S.J R h (fun x hx=>(rt x hx).1))
  omega
theorem Jm7 [IsAlgClosed F] {R:Finset F}
    (f:Frame S 256 8192 Hi Lo p) (rt:ujy.A0L S R):
    3*R.card<=4550+S.U.natDegree:=by
  by_cases h:S.U.natDegree<=8192
  . have:=R9Z η f rt h
    omega
  by_cases l:14208<=S.U.natDegree
  . exact O1k η f rt l
  have t:=f.top
  have lo:8192<S.U.natDegree:=by omega
  have hi:S.U.natDegree<=14080:=by omega
  have lo':8192<max (256*S.e.natDegree+128) (256*p.natDegree):=by omega
  have hi':max S.e.natDegree p.natDegree<=55:=by omega
  have hd:(Hi).natDegree=8192:=udv η AAZ 13 unA.1 unA.2
  have WU:IsCoprime p S.e:=by
    obtain ⟨u,v,eq⟩:=f.red
    rw[f.ej] at eq
    refine ⟨u,u*Hi+v,?_⟩
    linear_combination eq
  by_cases d16:p.natDegree=S.e.natDegree+16
  . rcases HDa η f.en WU lo' hi' d16 with a|⟨s,a⟩
    . exact uvA.X7 f rt hd lo.le hi a
    exact uvA.M2P f rt hd (by omega) hi a
  by_cases d32:p.natDegree=S.e.natDegree+32
  . rcases HDb η f.en WU lo' hi' d32 with a|⟨s,a⟩
    . exact uvA.X7 f rt hd lo.le hi a
    exact uvA.M2P f rt hd (by omega) hi a
  apply uvA.X7 f rt hd lo.le hi
  by_cases d8:p.natDegree=S.e.natDegree+8
  . exact GBt η f.en WU lo' hi' d8
  exact HDS η f.en WU lo' (by omega) d8 d16 d32
theorem IEZ [IsAlgClosed F] {R:Finset F} (f:Frame S 256 8192 Hi Lo p)
 (rt:ujy.A0L S R) (lo:12416<S.U.natDegree) (hi:S.U.natDegree<14976):
 8*R.card<=17312+2*S.U.natDegree \/
 ((S.U.natDegree=256*S.e.natDegree+2048 \/S.U.natDegree=256*S.e.natDegree+4096)/\
  7*R.card<=25794+S.U.natDegree) \/S.U.natDegree=256*S.e.natDegree+8192:=by
 have t:=f.top
 have hd:(Hi).natDegree=8192:=udv η AAZ 13 unA.1 unA.2
 by_cases eq:p.natDegree=S.e.natDegree+32
 .right;right;omega
 by_cases O1:p.natDegree=S.e.natDegree+8 \/p.natDegree=S.e.natDegree+16
 .have sep:S.U.natDegree=256*S.e.natDegree+2048 \/S.U.natDegree=256*S.e.natDegree+4096:=by omega
  have MG:=f.uCHt hd 3 58 1218 7 ((25794+S.U.natDegree)/7)
    (by omega) le_rfl sep (by decide) (by decide) (by omega) (by decide)
  have:=ujy.BMD MG rt
  exact .inr (.inl ⟨sep,by omega⟩)
 left
 have WU:IsCoprime p S.e:=by
  obtain ⟨a,b,ab⟩:=f.red
  rw[f.ej] at ab
  refine ⟨a,a*Hi+b,?_⟩
  linear_combination ab
 apply uvA.M2S f rt hd (by omega) (by omega)
 exact HDS η f.en WU (by omega) (by omega) (by omega) (by omega) eq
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
variable {S:Source F} {η:BF64→+*F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
section
theorem u6n (p:F[X]) (x:F) (hp':p.derivative≠0):
  p.rootMultiplicity x-1<=p.derivative.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x with hk
 by_cases h0:k=0
 .omega
 .have AuL:(Polynomial.X-Polynomial.C x)^k∣p:=hk ▸ pow_rootMultiplicity_dvd p x
  rcases AuL with ⟨q,hq⟩
  have BUH:(Polynomial.X-Polynomial.C x)^k=(Polynomial.X-Polynomial.C x)^(k-1)*(Polynomial.X-Polynomial.C x):=by
   conv_lhs=>rw[<-Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),pow_succ]
  have BIj:(Polynomial.X-Polynomial.C x)^(k-1)∣p.derivative:=by
   rw[hq,derivative_mul,derivative_pow]
   refine dvd_add ?_ ?_
   .refine ⟨C (k:F)*(Polynomial.X-Polynomial.C x).derivative*q,?_⟩
    ring
   .rw[BUH]
    exact ⟨(Polynomial.X-Polynomial.C x)*q.derivative,by ring⟩
  exact (Polynomial.le_rootMultiplicity_iff hp').mpr BIj
theorem HB7 (P:F[X]):P.derivative.derivative=0:=by
 have I8F:P.derivative.derivative=0:=by
  ext n
  rw[Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.coeff_zero]
  have hmul:((n:F)+1)*((n:F)+1+1)=0:=by
   have h2F:(2:F)=0:=CharTwo.two_eq_zero
   by_cases hev:n % 2=0
   .have:((n+2:ℕ):F)=0:=by
     have hdiv:n+2=2*((n+2)/2):=by omega
     calc
      ((n+2:ℕ):F)=((2*((n+2)/2):ℕ):F):=congrArg Nat.cast hdiv
      _=(2:F)*(((n+2)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[h2F,zero_mul]
    have Ahi:(n:F)+1+1=((n+2:ℕ):F):=by push_cast;ring
    rw[Ahi,this,mul_zero]
   .have:((n+1:ℕ):F)=0:=by
     have hdiv:n+1=2*((n+1)/2):=by omega
     calc
      ((n+1:ℕ):F)=((2*((n+1)/2):ℕ):F):=congrArg Nat.cast hdiv
      _=(2:F)*(((n+1)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[h2F,zero_mul]
    have Ahi:(n:F)+1=((n+1:ℕ):F):=by push_cast;ring
    rw[Ahi,this,zero_mul]
  calc
   P.coeff (n+1+1)*(((n+1:ℕ):F)+1)*((n:F)+1)
    =P.coeff (n+1+1)*(((n:F)+1)*((n:F)+1+1)):=by push_cast;ring
   _=0:=by rw[hmul,mul_zero]
 exact I8F
end
section
theorem MsV (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0/\p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=Polynomial.X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=>gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=>Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=>arg 2;arg 1;rw[<-mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
abbrev IAA (S:Source F) (η:BF64→+*F) (p:F[X]):=
 Frame S 256 8192 (linear η AAZ) (linear η ABx) p
theorem MrR (η:BF64→+*F) (u v M:F[X])
  (un:u≠0) (vn:v≠0) (red:IsCoprime u v)
  (sm:u.natDegree=v.natDegree+8192)
  (eq:M=linear η ABx+(linear η AAZ)^(2^8)):
  ∃ (S:Source F) (p:F[X]),IAA S η p/\S.J=u/\S.e=v/\
   S.U=M*v^(2^8)+u^(2^8):=by
 let Lp:=linear η ABx
 let Hp:=linear η AAZ
 let p:=u+Hp*v
 let U:=M*v^(2^8)+u^(2^8)
 let S:Source F:=⟨v,u,U,2^8⟩
 have ej:u=Hp*v+p:=by
  unfold p
  linear_combination -(Hp*v)*CharTwo.two_eq_zero (R:=F[X])
 have eu:U=Lp*v^(2^8)+p^(2^8):=by
  unfold U p
  rw[eq,add_pow_char_pow _ _ 2,mul_pow]
  unfold Lp Hp
  ring
 have dt:Lp.natDegree=128:=udv η ABx 7 (by decide) (by decide+kernel)
 have ln:Lp≠0:=by intro n;rw[n,natDegree_zero] at dt;omega
 have top:U.natDegree=max (256*v.natDegree+128) (256*p.natDegree):=by
  have d1:(Lp*v^(2^8)).natDegree=256*v.natDegree+128:=by
   rw[natDegree_mul ln (pow_ne_zero _ vn),dt,natDegree_pow,add_comm]
   rfl
  have d2:(p^(2^8)).natDegree=256*p.natDegree:=natDegree_pow _ _
  rw[eu]
  rcases lt_or_gt_of_ne (show (Lp*v^(2^8)).natDegree≠(p^(2^8)).natDegree by omega) with lt|gt
  .rw[natDegree_add_eq_right_of_natDegree_lt lt,d2,max_eq_right (by omega)]
  .rw[natDegree_add_eq_left_of_natDegree_lt gt,d1,max_eq_left (by omega)]
 have nz:U≠0:=by intro n;rw[n,natDegree_zero] at top;omega
 have WU:IsCoprime U (v^(2^8)):=by
  have r:IsCoprime (u^(2^8)) (v^(2^8)):=red.pow
  obtain ⟨a,b,t⟩:=r
  refine ⟨a,b-a*M,?_⟩
  unfold U
  linear_combination t
 exact ⟨S,p,⟨rfl,⟨8,rfl⟩,un,vn,nz,red,WU,add_linear _ _,add_linear _ _,ej,eu,sm,top⟩,
  rfl,rfl,rfl⟩
theorem SPn [IsAlgClosed F] (η:BF64→+*F) (M B J D:F[X]) (μ:F)
  (eq:M=linear η ABx+(linear η AAZ)^(2^8))
  (deg:M.natDegree=2097152) (dn:D≠0) (jn:J≠0)
  (mn:M≠0) (nn:μ≠0)
  (small:B.natDegree<=424000)
  (id:J=M*D+C μ*B) (zero:∀ i,i<8->AFK (2^i) J D=0):
  ∃ (S:Source F) (p g:F[X]),IAA S η p/\g≠0/\
   J=g*S.J^(2^8)/\D=g*S.e^(2^8)/\S.U.natDegree+g.natDegree=B.natDegree:=by
 obtain ⟨g,u,v,gn,un,vn,WU,hj,hd⟩:=Ojb J D jn dn 8 zero
 have lo:(C μ*B).natDegree<(M*D).natDegree:=by
  rw[natDegree_C_mul nn,natDegree_mul mn dn,deg];omega
 have sz:u.natDegree=v.natDegree+8192:=by
  have GpQ:J.natDegree=(M*D).natDegree:=by
   rw[id,natDegree_add_eq_left_of_natDegree_lt lo]
  rw[natDegree_mul mn dn,hj,hd,natDegree_mul gn (pow_ne_zero _ un),
   natDegree_mul gn (pow_ne_zero _ vn),natDegree_pow,natDegree_pow,deg] at GpQ
  norm_num at GpQ
  omega
 obtain ⟨S,p,f,us,vs,hu⟩:=MrR η u v M un vn WU sz eq
 have src:S.U*g=C μ*B:=by
  rw[hu]
  rw[hj,hd] at id
  linear_combination id+M*(g*v^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have A09:=congrArg natDegree src
 rw[natDegree_mul f.un gn,natDegree_C_mul nn] at A09
 exact ⟨S,p,g,f,gn,by rw[us,hj],by rw[vs,hd],A09⟩
def H9k (L:Type) [Field L] [CharP L 2]:Prop:=
 ∀ {S:Source L} {η:BF64→+*L} {p:L[X]} (f:IAA S η p) {R:Finset L},
   A0L S R ->8192<S.U.natDegree ->3*R.card<=4550+S.U.natDegree
theorem SNW (L:Type) [Field L] [CharP L 2] [IsAlgClosed L]:H9k L:=by
 intro S η p f R rt _
 exact umz.Jm7 η f rt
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
theorem OyJ (x:F) (J D:F[X]) (k:ℕ) (hn:AFK k J D≠0):
  J.rootMultiplicity x+D.rootMultiplicity x<=(AFK k J D).rootMultiplicity x+k:=by
 apply Nat.sub_le_iff_le_add.mp
 apply (le_rootMultiplicity_iff hn).mpr
 have XC (P:F[X]):(X-C x)^(P.rootMultiplicity x-k)∣hasseDeriv k P:=by
  obtain ⟨U,h⟩:=pow_rootMultiplicity_dvd P x
  have t:=u0x x U (P.rootMultiplicity x) k
  rwa [<-h] at t
 apply dvd_add
 .have h:=mul_dvd_mul (pow_rootMultiplicity_dvd D x) (XC J)
  rw[<-pow_add] at h
  exact (pow_dvd_pow _ (by omega)).trans h
 .have h:=mul_dvd_mul (pow_rootMultiplicity_dvd J x) (XC D)
  rw[<-pow_add] at h
  exact (pow_dvd_pow _ (by omega)).trans h
private theorem M8N {F:Type*} [Field F] [CharP F 2] {J D:F[X]} {x:F}
  (jn:J≠0) (dn:D≠0) (four:4∣J.rootMultiplicity x) (hz:AFK 2 J D=0)
  (two:D.rootMultiplicity x=2):False:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff jn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=four
 let A:=(Polynomial.X-C x)^d
 have eq:J=A^(2^2)*U:=by
  unfold A
  rw[<-pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[eq,n,zero_mul] at jn;contradiction
 unfold AFK at hz
 rw[eq,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),<-mul_add] at hz
 have z:AFK 2 D U=0:=by
  unfold AFK
  have e:=(mul_eq_zero.mp hz).resolve_left an
  linear_combination e
 have div:4∣D.rootMultiplicity x:=u7w x D U dn hu 1 (by omega) z
 omega
private theorem M8z (P:F[X]) (x:F) (pn:P≠0) (zero:P.rootMultiplicity x=0):P.eval x≠0:=
 fun t=>Nat.ne_of_gt ((rootMultiplicity_pos pn).mpr t) zero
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
theorem IDj (a c M W d v:F[X]) (μ:F) (mn:μ≠0) (wn:W≠0)
  (dn:d≠0) (A2Y:(a*c).derivative=W)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4)):
  ∃ U:F[X],M.derivative=C μ/\C μ*U^4=a^2*(C μ*(a*c)+W*M):=by
 have wd:W.derivative=0:=by rw[<-A2Y];exact HB7 _
 have de:=congrArg derivative normal
 simp only[derivative_mul,derivative_C,derivative_add,G1B,ur4,
  zero_mul,mul_zero,zero_add,add_zero,wd,A2Y] at de
 have md:M.derivative=C μ:=by
  apply mul_left_cancel₀ (mul_ne_zero wn (pow_ne_zero 4 dn))
  linear_combination -de
 have un:C μ*C (μ⁻¹)=(1:F[X]):=by rw[<-map_mul,mul_inv_cancel₀ mn,map_one]
 have eq:C μ*(a*v)^4=d^4*(a^2*(C μ*(a*c)+W*M)):=by
  linear_combination -(a^2)*normal-(a^2*W*M*d^4)*CharTwo.two_eq_zero (R:=F[X])
 have dv:d∣a*v:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine ⟨C (μ⁻¹)*(a^2*(C μ*(a*c)+W*M)),?_⟩
  linear_combination C (μ⁻¹)*eq-((a*v)^4)*un
 obtain ⟨U,h⟩:=dv
 rw[h,mul_pow] at eq
 refine ⟨U,md,mul_left_cancel₀ (pow_ne_zero 4 dn) ?_⟩
 linear_combination eq
private theorem U7 (x y:F[X]):(x+y)^4=x^4+y^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  <-pow_mul,<-pow_mul]
theorem IDl (a c M W P V n m H U:F[X]) (μ:F) (mn:μ≠0)
  (m0:M≠0) (md:M.derivative=C μ)
  (fr:P=a*V^4+c*W^4) (A2Y:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (form:C μ*U^4=a^2*(C μ*(a*c)+W*M)):
  ∃ A:F[X],M^3*A=n^4*m^2*(a*V+W*U)/\
   C μ*A^4=(a*n)^4*(H*m).derivative:=by
 let B:=H*m
 let R:=n^4*m^2*(a*V+W*U)
 have jj:=u9K a c M W P V n m H fr A2Y factor
 change a^2*M^10*(M*B).derivative=_ at jj
 rw[derivative_mul,md] at jj
 rw[fr] at factor
 have eq:C μ*R^4=(M^3)^4*((a*n)^4*B.derivative):=by
  dsimp only[R]
  rw[mul_pow,mul_pow,U7,mul_pow,mul_pow]
  dsimp only[B] at jj ⊢
  linear_combination W^4*n^16*m^8*form-a^2*M*n^4*jj+C μ*a^3*n^4*m*factor+
   (C μ*n^4*m*a^4*M^11*H)*CharTwo.two_eq_zero (R:=F[X])
 have un:C μ*C (μ⁻¹)=(1:F[X]):=by rw[<-map_mul,mul_inv_cancel₀ mn,map_one]
 have dv:M^3∣R:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine ⟨C (μ⁻¹)*((a*n)^4*B.derivative),?_⟩
  linear_combination C (μ⁻¹)*eq-R^4*un
 obtain ⟨A,h⟩:=dv
 rw[h,mul_pow] at eq
 refine ⟨A,h.symm,mul_left_cancel₀ (pow_ne_zero 4 (pow_ne_zero 3 m0)) ?_⟩
 change (M^3)^4*(C μ*A^4)=(M^3)^4*((a*n)^4*B.derivative)
 linear_combination eq
theorem IDk (a c M W V n m U A u l:F[X])
  (rel:M^3*A=n^4*m^2*(a*V+W*U)) (A2Y:(a*c).derivative=W)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0):
  M^2*(M*A).derivative=n^4*m^2*W*(u+U.derivative):=by
 have wd:W.derivative=0:=by rw[<-A2Y];exact HB7 _
 have eq:M^2*(M*A)=n^4*m^2*(a^2*l+a*c*u+W*U):=by
  rw[vp] at rel
  linear_combination rel
 have de:=congrArg derivative eq
 rw[derivative_mul,ur4,zero_mul,zero_add] at de
 conv_rhs at de=>
  rw[derivative_mul,derivative_mul,ur4,G1B,zero_mul,mul_zero,
   zero_add,zero_mul,zero_add,derivative_add,derivative_add,derivative_mul,derivative_mul,A2Y,
   derivative_mul,wd,ud,ld,ur4]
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
private theorem Ua (M B A J:F[X]) (μ:F)
  (md:M.derivative=C μ) (je:J=(M*B).derivative):
  C μ*(A*B).derivative=A.derivative*J+(M*A).derivative*B.derivative:=by
 rw[je,derivative_mul,derivative_mul,derivative_mul,md]
 linear_combination -(A.derivative*M*B.derivative)*CharTwo.two_eq_zero (R:=F[X])
private theorem Ub (M B A a n m J W r:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (md:M.derivative=C μ) (je:J=(M*B).derivative)
  (jn:J≠0) (wn:W≠0) (M0:M≠0) (an:a≠0) (nn:n≠0) (mm:m≠0)
  (simple:m.rootMultiplicity x<=1)
  (Ae:C μ*A^4=(a*n)^4*B.derivative)
  (der:M^2*(M*A).derivative=n^4*m^2*W*r)
  (A2Y:a^2*M^10*J=W^5*n^12*m^8)
  (cost:ℕ) (good:cost=0\/(cost=40/\16<=B.rootMultiplicity x))
  (en:(A*B).derivative≠0):
  2*a.rootMultiplicity x+J.rootMultiplicity x+cost<=5*(A*B).derivative.rootMultiplicity x:=by
 have An:A≠0:=by intro e;apply en;rw[e,zero_mul,derivative_zero]
 have cn:C μ≠0:=C_ne_zero.mpr mn
 have bn:B.derivative≠0:=by
  intro e;apply mul_ne_zero cn (pow_ne_zero 4 An)
  rw[Ae,e,mul_zero]
 have val:=congrArg (fun p:F[X]=>p.rootMultiplicity x) A2Y
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
   uiK _ an,uiK _ M0,uiK _ wn,
   uiK _ nn,uiK _ mm] at val
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) Ae
 rw[rootMultiplicity_mul (mul_ne_zero cn (pow_ne_zero 4 An)),u08 _ mn,
  uiK _ An,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bn),
  uiK _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn)] at ao
 have KX:cost=0\/(cost=40/\15<=J.rootMultiplicity x/\15<=B.derivative.rootMultiplicity x):=by
  rcases good with hz|⟨c,hb⟩
  .exact .inl hz
  have b0:B≠0:=by intro e;rw[e,rootMultiplicity_zero] at hb;omega
  have q:=u6n (M*B) x (by rwa [<-je])
  rw[<-je,rootMultiplicity_mul (mul_ne_zero M0 b0)] at q
  have w:=u6n B x bn
  exact .inr ⟨c,by omega,by omega⟩
 let k:=(2*a.rootMultiplicity x+J.rootMultiplicity x+cost+4)/5
 have l:(X-C x)^k∣A.derivative*J:=by
  by_cases dz:A.derivative=0
  .rw[dz,zero_mul];exact dvd_zero _
  rw[<-le_rootMultiplicity_iff (mul_ne_zero dz jn),rootMultiplicity_mul (mul_ne_zero dz jn)]
  have dr:=u6n A x dz
  dsimp only[k]
  rcases KX with zero | KX
  case inr=>omega
  by_cases ay:a.rootMultiplicity x=1
  .by_cases nz:n.rootMultiplicity x=0
   .have jp:0<J.rootMultiplicity x:=by omega
    omega
   omega
  omega
 have z:(X-C x)^k∣(M*A).derivative*B.derivative:=by
  by_cases dz:(M*A).derivative=0
  .rw[dz,zero_mul];exact dvd_zero _
  have nz:n^4*m^2*W*r≠0:=by rw[<-der];exact mul_ne_zero (pow_ne_zero 2 M0) dz
  have dd:=congrArg (fun p:F[X]=>p.rootMultiplicity x) der
  rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 M0) dz),uiK _ M0,
   rootMultiplicity_mul nz,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nn)
     (pow_ne_zero 2 mm)) wn),rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)),
   uiK _ nn,uiK _ mm] at dd
  rw[<-le_rootMultiplicity_iff (mul_ne_zero dz bn),rootMultiplicity_mul (mul_ne_zero dz bn)]
  dsimp only[k]
  omega
 have h:=dvd_add l z
 rw[<-Ua M B A J μ md je,<-le_rootMultiplicity_iff (mul_ne_zero cn en),
  rootMultiplicity_mul (mul_ne_zero cn en),u08 _ mn] at h
 dsimp only[k] at h
 omega
theorem Jrq [IsAlgClosed F] (M B A a n m J W r:F[X]) (μ:F)
  (mn:μ≠0) (md:M.derivative=C μ) (je:J=(M*B).derivative)
  (jn:J≠0) (wn:W≠0) (M0:M≠0) (an:a≠0) (nn:n≠0) (mm:m≠0)
  (simple:∀ x,m.rootMultiplicity x<=1)
  (Ae:C μ*A^4=(a*n)^4*B.derivative)
  (der:M^2*(M*A).derivative=n^4*m^2*W*r)
  (A2Y:a^2*M^10*J=W^5*n^12*m^8)
  (tr:Finset F) (UZ:∀ y∈tr,16<=B.rootMultiplicity y)
  (sz:B.natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*B.natDegree<4*M.natDegree+160*tr.card):
  M^2*A*J=B*(n^4*m^2*W*r):=by
 have flat:(A*B).derivative=0:=by
  by_contra en
  let s:=a.roots.toFinset ∪ J.roots.toFinset ∪ tr
  have hv (x:F) (_:x∈s):=Ub M B A a n m J W r μ x mn md je jn wn M0 an nn mm (simple x) Ae der A2Y
    (if x∈tr then 40 else 0) (by
     split
     .exact .inr ⟨rfl,UZ x (by assumption)⟩
     .exact .inl rfl) en
  have cost:=Finset.sum_le_sum hv
  have sum:(∑ x∈s,if x∈tr then (40:ℕ) else 0)=tr.card*40:=by
   rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul]
   have f:s.filter (fun x=>x∈tr)=tr:=by ext;simp[s];tauto
   rw[f]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,sum,
   ujo a s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_left _ h)),
   ujo J s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_right _ h))] at cost
  have top:=uj9 (A*B).derivative s
  have cn:C μ≠0:=C_ne_zero.mpr mn
  have An:A≠0:=by intro e;apply en;rw[e,zero_mul,derivative_zero]
  have bn:B.derivative≠0:=by
   intro e;apply mul_ne_zero cn (pow_ne_zero 4 An)
   rw[Ae,e,mul_zero]
  have dc:=congrArg natDegree Ae
  rw[natDegree_C_mul mn,natDegree_pow,natDegree_mul (pow_ne_zero 4 (mul_ne_zero an nn)) bn,
   natDegree_pow,natDegree_mul an nn] at dc
  have db:=natDegree_derivative_le B
  have ep:=(natDegree_derivative_le (A*B)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  have jd:J.natDegree=M.natDegree+B.derivative.natDegree:=by
   rw[je,derivative_mul,md,add_comm,natDegree_add_eq_left_of_natDegree_lt,natDegree_mul M0 bn]
   rw[natDegree_C_mul mn,natDegree_mul M0 bn]
   omega
  omega
 rw[<-der,je]
 have e:(A*B).derivative=0:=flat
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
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
private theorem Dog (p:F[X]) (x:F) (ne:p≠0) (m:ℕ) (lt:m<=p.rootMultiplicity x):
  (X-C x)^m∣p:=(le_rootMultiplicity_iff ne).mp lt
private theorem Ud (a c W P V u l:F[X]) (x:F)
  (κ:ℕ) (k:1<=κ) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (fr:P=a*V^4+c*W^4) (vp:V=a*l+c*u)
  (cd:κ<=c.rootMultiplicity x) (ld:(X-C x)^κ∣l)
  (ap:2<=a.rootMultiplicity x) (wd:a.rootMultiplicity x+κ-1<=W.rootMultiplicity x)
  (pp:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):u.eval x≠0:=by
 intro uz
 have up:X-C x∣u:=dvd_iff_isRoot.mpr uz
 have vd:(X-C x)^(κ+1)∣V:=by
  rw[vp]
  apply dvd_add
  .rw[add_comm,pow_add];exact mul_dvd_mul (Dog a x an 1 (by omega)) ld
  .rw[pow_succ];exact mul_dvd_mul (Dog c x cn _ cd) up
 let j:=a.rootMultiplicity x+4*κ+1
 have high:(X-C x)^j∣P:=by
  rw[fr]
  apply dvd_add
  .have v:=(mul_dvd_mul (Dog a x an _ le_rfl) (pow_dvd_pow_of_dvd vd 4))
   rw[<-pow_mul,<-pow_add] at v
   exact (pow_dvd_pow _ (by unfold j;omega)).trans v
  .have r:=mul_dvd_mul (Dog c x cn _ cd) (pow_dvd_pow_of_dvd (Dog W x wn _ le_rfl) 4)
   rw[<-pow_mul,<-pow_add] at r
   exact (pow_dvd_pow _ (by unfold j;omega)).trans r
 rw[<-le_rootMultiplicity_iff pn] at high
 dsimp only[j] at high
 omega
private theorem Uc (a c W M U:F[X]) (x:F) (μ:F)
  (mn:μ≠0) (cn:c≠0) (wn:W≠0) (M0:M≠0) (an:a≠0)
  (form:C μ*U^4=a^2*(C μ*(a*c)+W*M))
  (mp:M.rootMultiplicity x=1) (ap:2<=a.rootMultiplicity x)
  (cp:1<=c.rootMultiplicity x) (wp:2<=W.rootMultiplicity x):U.derivative.eval x=0:=by
 by_cases uz:U=0
 .rw[uz,derivative_zero,eval_zero]
 have dv:(X-C x)^5∣C μ*U^4:=by
  rw[form,show 5=2*2+1 by decide,pow_add,pow_mul]
  refine mul_dvd_mul (pow_dvd_pow_of_dvd (Dog a x an _ ap) 2) (dvd_add ?_ ?_)
  .exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Dog c x cn _ cp) _) _
  .exact dvd_mul_of_dvd_right (Dog M x M0 1 mp.ge) _
 rw[<-le_rootMultiplicity_iff (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
  rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
  uiK _ uz,u08 μ mn] at dv
 obtain ⟨b,hb⟩:=Dog U x uz 2 (by omega)
 rw[hb,derivative_mul,ur4,zero_mul,zero_add,eval_mul,eval_pow,eval_sub,
  eval_X,eval_C,sub_self,zero_pow (by decide:2≠0),zero_mul]
theorem Slb [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y<=1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (A2Y:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (UZ:∀ y∈tr,16<=(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)
  (mp:M.rootMultiplicity x=1) (np:n.rootMultiplicity x=0)
  (bp:H.rootMultiplicity x+m.rootMultiplicity x=1)
  (κ:ℕ) (kt:κ+2*m.rootMultiplicity x=3)
  (cd:κ<=c.rootMultiplicity x) (lp:(X-C x)^κ∣l)
  (wd:a.rootMultiplicity x+κ-1<=W.rootMultiplicity x)
  (pp:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):
  a.rootMultiplicity x<=1:=by
 by_contra! h
 have sm:=simple x
 obtain ⟨U,md,form⟩:=IDj a c M W d v μ mn wn dn A2Y normal
 obtain ⟨A,rel,ae⟩:=IDl a c M W P V n m H U μ mn M0 md fr A2Y factor form
 have dl:=IDk a c M W V n m U A u l rel A2Y vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have bo:B.rootMultiplicity x=1:=by rw[show B=H*m from rfl,rootMultiplicity_mul b0,bp]
 have bx:B.derivative.eval x≠0:=HCm B x b0 bo
 have bd:B.derivative≠0:=fun e=>bx (by rw[e,eval_zero])
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[<-ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=u9K a c M W P V n m H fr A2Y factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[<-jg,e,mul_zero])
 have ev:=Jrq M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr UZ sz space
 have uv:=Ud a c W P V u l x κ (by omega) an cn wn pn fr vp cd lp h wd pp
 have Uv:=Uc a c W M U x μ mn cn wn M0 an form mp h (by omega) (by omega)
 have rv:(u+U.derivative).eval x≠0:=by rw[eval_add,Uv,add_zero];exact uv
 have rn:u+U.derivative≠0:=fun e=>rv (by rw[e,eval_zero])
 have w0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)) wn
 have eq:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ev
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M0) an0) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 M0) an0),uiK _ M0,
  rootMultiplicity_mul (mul_ne_zero b0 (mul_ne_zero w0 rn)),rootMultiplicity_mul (mul_ne_zero w0 rn),
  rootMultiplicity_mul w0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)),
  uiK _ nn,uiK _ mm,rootMultiplicity_eq_zero rv,mp,np,bo] at eq
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ae
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 an0)),
  u08 _ mn,uiK _ an0,
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd),
  uiK _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn),
  rootMultiplicity_eq_zero bx,np] at ao
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) jg
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
  rootMultiplicity_mul nn0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
  uiK _ an,uiK _ M0,uiK _ wn,
  uiK _ nn,uiK _ mm,np,mp] at jo
 omega
end ProximityPrize.SubmissionBinaryLower.umy
end UnitZSimple60
section UnitZMiss63
section EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucn
open ubY ubY.Mt ubY.Ra
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (sK)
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
theorem Sj0 [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y<=1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (A2Y:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (UZ:∀ y∈tr,16<=(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)
  (np:n.eval x≠0) (bp:(H*m).eval x=0) (db:(H*m).derivative.eval x≠0):
  M.eval x=0:=by
 by_contra hx
 obtain ⟨U,md,form⟩:=IDj a c M W d v μ mn wn dn A2Y normal
 obtain ⟨A,rel,ae⟩:=IDl a c M W P V n m H U μ mn M0 md fr A2Y factor form
 have dl:=IDk a c M W V n m U A u l rel A2Y vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have bx:B.derivative.eval x≠0:=db
 have bd:B.derivative≠0:=fun e=>bx (by rw[e,eval_zero])
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[<-ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=u9K a c M W P V n m H fr A2Y factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[<-jg,e,mul_zero])
 have ev:=Jrq M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr UZ sz space
 have jx:J.eval x≠0:=by
  unfold J
  rw[derivative_mul,eval_add,eval_mul,show B.eval x=0 from bp,mul_zero,zero_add,eval_mul]
  exact mul_ne_zero hx bx
 have ag:A.eval x=0:=by
  have e:=congrArg (eval x) ev
  simp only [eval_mul,eval_pow,show B.eval x=0 from bp,zero_mul] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right jx)).resolve_left (pow_ne_zero _ hx)
 have ax:a.eval x=0:=by
  have e:=congrArg (eval x) ae
  rw[eval_mul,eval_pow,ag,zero_pow (by decide:4≠0),mul_zero,eval_mul,eval_pow,eval_mul] at e
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e.symm).resolve_right bx))).resolve_right np
 have pos:0<a.rootMultiplicity x:=(rootMultiplicity_pos an).mpr ax
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) jg
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
  uiK _ an,uiK _ M0,
  rootMultiplicity_mul nn0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
  uiK _ wn,uiK _ nn,uiK _ mm,
  rootMultiplicity_eq_zero hx,rootMultiplicity_eq_zero jx] at jo
 have d:=u6n (a*c) x (A2Y.symm ▸ wn)
 rw[A2Y,rootMultiplicity_mul (mul_ne_zero an cn)] at d
 omega
theorem STA {D:Mt} (S:Ra D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (h:ℕ) (upper:8*(D.Mg-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (small:D.n1+h<=424000) (vK:12*(D.Mg-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(ufV D 3).card=D.n3) (UZ:∀ x∈ufV D 3,16<=H.rootMultiplicity x)
  (x:L) (bp:(H*uhp (ufV D 1)).eval x=0)
  (db:(H*uhp (ufV D 1)).derivative.eval x≠0):
  (LY.map ι).eval x=0:=by
 by_contra hx
 have none:∀i:I,ι (BinaryIRSProfile.domain i)≠x:=by
  intro j hj
  apply hx
  rw[<-hj]
  apply (rootMultiplicity_pos CHK).mp
  rw[uup]
  decide
 let i:I:=Classical.arbitrary I
 have A2P:∀ p:K[X],p≠0 ->p.map ι≠0:=
  fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have Csx:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0:=
  A2P _ (uoi S mid (D.y i)).2.2.2.1
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform (D.y i)
 obtain ⟨_,A2Y,wn,_,_,res⟩:=uoi S mid (D.y i)
 let c:=(D.gj 0+D.gj 2*C (D.y i^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.AlS (D.y i) 2).comp (X^2)).map ι
 let l:=((D.AlS (D.y i) 0).comp (X^2)).map ι
 let M:=LY.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have mm:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.APd.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[<-Polynomial.map_mul,derivative_map,A2Y]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have bz0:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul hn mm,urI,utz,DcP]
  have ff:=u5z D hn eq
  omega
 have AwU (x:L) (hx:x∈ufV D 3):16<=(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero hn mm)]
  exact (UZ x hx).trans (Nat.le_add_right _ _)
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(ufV D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,urI,urI,u3S,utz,DcP]
  have aa:=HhE D
  have ff:=u5z D hn eq
  omega
 have np:n.eval x≠0:=by
  intro hx'
  have pos:0<n.rootMultiplicity x:=(rootMultiplicity_pos nn).mpr hx'
  unfold n at pos
  rw[uqa,ite_eq_right (u5y none D 0)] at pos
  omega
 apply hx
 exact Sj0 a c W M (D.APd.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  x m0 (A2P d dn) (DP8 D) Csx (A2P _ wn) (FIj D) CHK nn mm hn
  md ff rr gg eq rfl du dl _ AwU bz0 space np bp db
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
variable {S:Source F} {η:BF64→+*F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
def H9m (L:Type) [Field L] [CharP L 2]:Prop:=
 ∀ {S:Source L} {η:BF64→+*L} {p:L[X]} (f:IAA S η p) {R:Finset L},
   A0L S R ->4*R.card<=512+3*S.U.natDegree/\ 5*R.card<=1024+3*S.U.natDegree/\ 6*R.card<=1536+3*S.U.natDegree
theorem SDa [IsAlgClosed F] (X7:H9m F) (η:BF64→+*F) (M B J D:F[X]) (μ:F)
  (eq:M=linear η ABx+(linear η AAZ)^(2^8))
  (deg:M.natDegree=2097152) (jn:J≠0) (mn:M≠0) (nn:μ≠0)
  (h:ℕ) (s R:Finset F)
  (triples ZJ:Finset F) (sep:Disjoint s ZJ) (dis:Disjoint (s ∪ ZJ) triples)
  (AOM:Finset F) (away:Disjoint ((s ∪ ZJ) ∪ triples) AOM)
  (I8M:∀ x∈AOM,4<=B.rootMultiplicity x)
  (bn:B≠0) (P6:D=B.derivative) (Hr2:∀ x∈triples,16<=B.rootMultiplicity x)
  (bd:B.natDegree<=s.card+h)
  (small:s.card+h<=424000)
  (der:D.derivative=0)
  (id:J=M*D+C μ*B) (zero:∀ i,i<8->AFK (2^i) J D=0)
  (UZ:∀ x∈R,M.eval x=0/\B.eval x=0/\D.eval x≠0)
  (Gbo:∀ x∈s,x∉R->4<=B.rootMultiplicity x)
  (simple:∀ x,B.eval x=0->D.eval x≠0->M.eval x=0)
  (domain:∀ x∈(s ∪ ZJ) ∪ triples,M.eval x=0)
  (first:∀ x∈s ∪ ZJ,x∉R->B.eval x=0/\D.eval x=0):
  R.card=0 \/
   (s.card+2*ZJ.card+16*triples.card+2*AOM.card<=512+h/\
    2*s.card+2*ZJ.card+16*triples.card+2*AOM.card<=1024+h/\
    3*s.card+2*ZJ.card+16*triples.card+2*AOM.card<=1536+h):=by
 by_cases empty:R.card=0
 .omega
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
 have dn:D≠0:=by intro n;apply (UZ _ hx).2.2;rw[n,eval_zero]
 obtain ⟨S,p,g,f,gn,hj,hd,dy⟩:=SPn η M B J D μ eq deg dn jn mn nn (bd.trans small) id zero
 have joint:A0L S R:=by
  intro y hy
  obtain ⟨m,b,d⟩:=UZ y hy
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,m,b,zero_mul,mul_zero,add_zero]
  rw[hd,eval_mul,eval_pow] at d
  have ge:=(mul_ne_zero_iff.mp d).1
  have en:S.e.eval y≠0:=by intro n;apply d;rw[n,zero_pow (by decide:(2:ℕ)^8≠0),mul_zero]
  rw[hj,eval_mul,eval_pow] at j
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ge)
  have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
   rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
   linear_combination -((linear η AAZ)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
  exact ⟨j0,by rw[hs,eval_add,eval_mul,eval_pow,eval_pow,m,j0,zero_mul,
   zero_pow (by decide:(2:ℕ)^8≠0),add_zero],en⟩
 have gd:g.derivative=0:=by
  have ep:S.e^(2^8)≠0:=by
   intro ez
   exact dn (by rw[hd,ez,mul_zero])
  have pd:(S.e^(2^8)).derivative=0:=by
   rw[derivative_pow]
   have cast:((2^8:ℕ):F)=0:=by rw[Nat.cast_pow,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_pow (by decide:(8:ℕ)≠0)]
   rw[cast,C_0,zero_mul,zero_mul]
  rw[hd,derivative_mul,pd,mul_zero,add_zero] at der
  exact (mul_eq_zero.mp der).resolve_right ep
 have DJk (y:F) (hy:y∈(s ∪ ZJ) \ R):0<g.rootMultiplicity y:=by
  obtain ⟨ins,out⟩:=Finset.mem_sdiff.mp hy
  obtain ⟨b,d⟩:=first y ins out
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,d,b,mul_zero,mul_zero,add_zero]
  apply (rootMultiplicity_pos gn).mpr
  by_contra ng
  change g.eval y≠0 at ng
  rw[hj,eval_mul,eval_pow] at j
  rw[hd,eval_mul,eval_pow] at d
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ng)
  have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d).resolve_left ng)
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have lost2 (y:F) (hy:y∈(s ∪ ZJ) \ R):2<=g.rootMultiplicity y:=by
  have gv:g.IsRoot y:=(rootMultiplicity_pos gn).mp (DJk y hy)
  obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr gv
  have qv:=congrArg (eval y) gd
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] at qv
  rw[le_rootMultiplicity_iff gn,_root_.sq,hq]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr qv)
 have deep (y:F) (k:ℕ) (hy:k+1<=B.rootMultiplicity y):k<=g.rootMultiplicity y:=by
  have DJl:k<=D.rootMultiplicity y:=by
   rw[P6]
   have d':=u6n B y (by rwa [<-P6])
   omega
  have Tu:k<=J.rootMultiplicity y:=by
   rw[le_rootMultiplicity_iff jn,id]
   exact dvd_add (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff dn).mp DJl) _)
    (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp (by omega)) _)
  by_contra ng
  have e0:S.e.eval y=0:=by
   by_contra nz
   have ed:(S.e^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.en)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.e^(2^8)).eval y=0 from r))
   rw[hd,rootMultiplicity_mul (show g*S.e^(2^8)≠0 by rwa [<-hd]),ed] at DJl
   omega
  have j0:S.J.eval y=0:=by
   by_contra nz
   have ed:(S.J^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.jn)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.J^(2^8)).eval y=0 from r))
   rw[hj,rootMultiplicity_mul (show g*S.J^(2^8)≠0 by rwa [<-hj]),ed] at Tu
   omega
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have Erh (y:F):g.rootMultiplicity y%2=0:=by
  by_contra ne
  exact (MsV g y gn (by omega)).1 gd
 have highloss (y:F) (hy:y∈triples):16<=g.rootMultiplicity y:=by
  have r:=deep y 15 (Hr2 y hy)
  have:=Erh y
  omega
 have awayloss (y:F) (hy:y∈AOM):4<=g.rootMultiplicity y:=by
  have r:=deep y 3 (I8M y hy)
  have:=Erh y
  omega
 have plus (y:F) (hy:y∈(s ∪ ZJ) \ R):
   2+(if y∈s then 2 else 0)<=g.rootMultiplicity y:=by
  split
  next hh=>
   have r:=deep y 3 (Gbo y hh (Finset.mem_sdiff.mp hy).2)
   have:=Erh y
   omega
  next=>exact lost2 y hy
 have T4:Disjoint ((s ∪ ZJ) \ R) triples:=
  Finset.disjoint_left.mpr fun _ hy ht=>Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp hy).1 ht
 let U:=S.U.roots.toFinset
 let T:=U.filter (fun x=>M.eval x=0)
 have uc:U.card=S.U.natDegree:=by
  unfold U
  rw[Multiset.toFinset_card_of_nodup (nodup_roots (umz.LqQ η f)),
   IsAlgClosed.card_roots_eq_natDegree]
 have uz (x:F) (hx:x∈U):S.U.eval x=0:=
  (mem_roots f.un).mp (Multiset.mem_toFinset.mp hx)
 have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
  rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
  linear_combination -((linear η AAZ)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have ext:A0L S T:=by
  intro x hx
  obtain ⟨mem,me⟩:=Finset.mem_filter.mp hx
  have ue:=uz x mem
  have jx:S.J.eval x=0:=by
   rw[hs,eval_add,eval_mul,me,zero_mul,zero_add,eval_pow] at ue
   exact eq_zero_of_pow_eq_zero ue
  refine ⟨jx,ue,?_⟩
  intro ex
  obtain ⟨a,b,h⟩:=f.red
  have z:=congrArg (eval x) h
  simp only[eval_add,eval_mul,jx,ex,mul_zero,add_zero,eval_one] at z
  exact zero_ne_one z
 have inc:R⊆T:=by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots f.un).mpr (joint x hx).2.1),(UZ x hx).1⟩
 have tr:=Finset.card_le_card inc
 have ts:T⊆U:=Finset.filter_subset _ _
 have AUr:(U \ T).card=S.U.natDegree-T.card:=by
  rw[Finset.card_sdiff_of_subset ts,uc]
 have us:=Finset.card_le_card ts
 have bz (x:F) (hx:x∈U):B.eval x=0:=by
  apply (mul_eq_zero.mp (show μ*B.eval x=0 from ?_)).resolve_left nn
  have z:=congrArg (eval x) id
  have e:=uz x hx
  rw[hs,eval_add,eval_mul,eval_pow,eval_pow] at e
  rw[hj,hd,eval_mul,eval_pow,eval_add,eval_mul,eval_mul,eval_pow,eval_mul,eval_C] at z
  linear_combination -z+g.eval x*e-(M.eval x*g.eval x*S.e.eval x^(2^8))*CharTwo.two_eq_zero (R:=F)
 have extra (x:F) (hx:x∈U \ T):2<=g.rootMultiplicity x:=by
  obtain ⟨mem,AUr⟩:=Finset.mem_sdiff.mp hx
  have ne:M.eval x≠0:=fun e=>AUr (Finset.mem_filter.mpr ⟨mem,e⟩)
  have dx:D.eval x=0:=by by_contra KG;exact ne (simple x (bz x mem) KG)
  have jx:J.eval x=0:=by rw[id,eval_add,eval_mul,eval_mul,dx,bz x mem,mul_zero,mul_zero,add_zero]
  have pos:0<g.rootMultiplicity x:=by
   apply (rootMultiplicity_pos gn).mpr
   by_contra neg
   rw[hj,eval_mul,eval_pow] at jx
   rw[hd,eval_mul,eval_pow] at dx
   have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp dx).resolve_left neg)
   have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp jx).resolve_left neg)
   obtain ⟨a,b,r⟩:=f.red
   have z:=congrArg (eval x) r
   simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at z
   exact zero_ne_one z
  have:=Erh x
  omega
 let V:=U \ T
 have T7:Disjoint (((s ∪ ZJ) \ R) ∪ triples) (AOM ∪ V):=by
  refine Disjoint.mono_left (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)) ?_
  apply Finset.disjoint_union_right.mpr
  refine ⟨away,Finset.disjoint_left.mpr ?_⟩
  intro x hx hm
  obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hm
  exact b (Finset.mem_filter.mpr ⟨a,domain x hx⟩)
 have aux (x:F) (hx:x∈AOM ∪ V):
   2+(if x∈AOM ∩ V then 2 else 0)<=g.rootMultiplicity x:=by
  by_cases a:x∈AOM
  .have:=awayloss x a;split<;>omega
  have:=extra x ((Finset.mem_union.mp hx).resolve_left a)
  simp [a,this]
 have total:=uj9 g ((((s ∪ ZJ) \ R) ∪ triples) ∪ (AOM ∪ V))
 rw[Finset.sum_union T7,Finset.sum_union T4] at total
 have inter:=Finset.card_le_card (show R ∩ (s ∪ ZJ) ⊆ R from Finset.inter_subset_left)
 have ABc:=(Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum plus) (Finset.sum_le_sum highloss))
    (Finset.sum_le_sum aux)).trans total
 simp only[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,<-Finset.sum_filter] at ABc
 have eq1:((s ∪ ZJ) \ R).filter (fun y=>y∈s)=s \ R:=by ext;simp;tauto
 have eq2:(AOM ∪ V).filter (fun x=>x∈AOM ∩ V)=AOM ∩ V:=by ext;simp;tauto
 rw[eq1,eq2,Finset.card_sdiff,Finset.card_sdiff,Finset.card_union_of_disjoint sep] at ABc
 have both:=Finset.card_union_add_card_inter AOM V
 change V.card=S.U.natDegree-T.card at AUr
 have S5:=Finset.card_le_card (show R ∩ s ⊆ R from Finset.inter_subset_left)
 have SE:=Finset.card_le_card (show R ∩ s ⊆ s from Finset.inter_subset_right)
 obtain ⟨AYf,low,high⟩:=X7 f ext
 right
 clear * - ABc inter S5 SE tr AYf low high dy both AUr uc us bd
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
open ubl (wY N LY)
open ubi ubw ucn
open ubY ubY.Mt ubY.Ra
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (sK)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem Sk5 {D:Mt} (S:Ra D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (h:ℕ) (upper:8*(D.Mg-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (small:D.n1+h<=424000) (vK:12*(D.Mg-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(ufV D 3).card=D.n3) (UZ:∀ x∈ufV D 3,16<=H.rootMultiplicity x)
  (i:I)
  (EIr:(D.k i=1/\H.rootMultiplicity (ufu i)=0)\/
    (D.k i=2/\H.rootMultiplicity (ufu i)=1)):
  ((D.gj 2).map ι).rootMultiplicity (ufu i)<=1/\
    (D.k i=2->((D.gj 2).map ι).rootMultiplicity (ufu i)=0):=by
 have A2P:∀ p:K[X],p≠0 ->p.map ι≠0:=
  fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal (D.y i) (ufu i)
 dsimp only at hu
 have hM:(LY.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[hM,mul_one] at hu
 obtain ⟨Axs,Brw,h1,CdD⟩:=hu
 have BdI:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have hL:(X-C (ufu i)) ^ (2*D.k i)∣((D.AlS (D.y i) 0).comp (X ^ 2)).map ι:=by
  rw[BdI]
  simpa only [Fin.val_zero,Nat.sub_zero] using
   u8D (D.upQ i 0).1
 have hB:(X-C (ufu i)) ^ (2*(D.k i-2))∣((D.AlS (D.y i) 2).comp (X ^ 2)).map ι:=
  u8D (D.upQ i 2).1
 have AdN:=GAK S mid (D.y i) (ufu i) (2*D.k i) (2*(D.k i-2)) hL hB
 have DE2:(X-C (ufu i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
  have hrec:=u2U D mid i
  have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
   rw[<-map_pow];ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[BdI]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have Csx:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0:=
  A2P _ (uoi S mid (D.y i)).2.2.2.1
 have Csw:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (ufu i):=
  (Polynomial.le_rootMultiplicity_iff Csx).mpr DE2
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform (D.y i)
 obtain ⟨_,A2Y,wn,_,_,res⟩:=uoi S mid (D.y i)
 let c:=(D.gj 0+D.gj 2*C (D.y i^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.AlS (D.y i) 2).comp (X^2)).map ι
 let l:=((D.AlS (D.y i) 0).comp (X^2)).map ι
 let M:=LY.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have mm:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x<=1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.APd.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[<-Polynomial.map_mul,derivative_map,A2Y]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have bz0:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul hn mm,urI,utz,DcP]
  have ff:=u5z D hn eq
  omega
 have AwU (x:L) (hx:x∈ufV D 3):16<=(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero hn mm)]
  exact (UZ x hx).trans (Nat.le_add_right _ _)
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(ufV D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,urI,urI,u3S,utz,DcP]
  have aa:=HhE D
  have ff:=u5z D hn eq
  omega
 have r:=GA9 D hn eq i
 have nz:n.rootMultiplicity (ufu i)=0:=by
  unfold n
  rw[uxS,ite_eq_right (by clear * - EIr;omega)]
 have bz:H.rootMultiplicity (ufu i)+m.rootMultiplicity (ufu i)=1:=by
  unfold m;rw[uxS];clear * - EIr;split<;>omega
 have kt:2*D.k i-1+2*m.rootMultiplicity (ufu i)=3:=by
  unfold m;rw[uxS];clear * - EIr;split<;>omega
 have pp:(D.APd.map ι).rootMultiplicity (ufu i)=a.rootMultiplicity (ufu i)+4*(2*D.k i-1):=by
  unfold a;clear * - r AdN EIr;split_ifs at r<;>omega
 have aa:=Slb a c W M (D.APd.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  (ufu i) m0 (A2P d dn) (DP8 D) Csx (A2P _ wn) (FIj D) CHK nn mm hn
  md ff rr gg eq rfl du dl _ AwU bz0 space hM nz bz _ kt Csw
  ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hL) (by unfold a W;clear * - Axs Brw h1 CdD AdN Csw r pp EIr;omega) pp
 refine ⟨aa,?_⟩
 intro hk
 unfold a at aa pp
 rw[hk] at AdN pp Csw
 clear * - AdN pp Csw Axs Brw h1 CdD r hk aa EIr;omega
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
private theorem Lcy (j k:ℕ) (lo:5<=k) (hi:k<8) (dj:2^k∣j) (cl:FWr 1 j):2^k+64<=j:=by
 obtain ⟨_,w,_,e,g,_⟩:=cl
 interval_cases k<;>norm_num at dj ⊢<;>omega
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
namespace ProximityPrize.SubmissionBinaryLower.ujy
open umy ucw
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N LY)
open ubi ubw ucn
open ubY ubY.Mt ubY.Ra
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (sK)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
noncomputable def IDo (D:Mt) (H:L[X]):Finset L:=
 let B:=H*uhp (ufV D 1)
 (Finset.univ.map ufu).filter (fun x=>B.eval x=0/\B.derivative.eval x≠0)
theorem SfD {D:Mt} (S:Ra D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (AOM:Finset L) (common:∀ x∈AOM,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x)/\
   ((D.gj 2).map ι).eval x=0/\((D.gj 0).map ι).eval x=0):
  ((∑ i,H.rootMultiplicity (ufu i))+4*AOM.card<=H.natDegree)/\
  (∀ x∈AOM,4<=H.rootMultiplicity x):=by
 let nodes:=Finset.univ.map ufu
 have dis:Disjoint nodes AOM:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,_,hi⟩:=Finset.mem_map.mp h
  exact (common x hx).1 i hi
 have AFp (x:L) (hx:x∈AOM):4<=H.rootMultiplicity x:=by
  obtain ⟨away,ax,cx⟩:=common x hx
  have O2:∀ i,ufu i≠x:=away
  have e:=Jsm D hn eq x
  rw[u5P x away,ite_eq_right (u5y O2 D 0),
    ite_eq_right (u5y O2 D 1),mul_zero,add_zero,add_zero,add_zero] at e
  have u:=u1L S mid R T normal 0 x
  dsimp only at u
  have l:=GAK S mid 0 x 0 0 (by simp) (by simp)
  simp only[mul_zero,add_zero] at l
  have an:=(Polynomial.map_ne_zero_iff ι.injective).mpr D.ucc
  have cn:=(Polynomial.map_ne_zero_iff ι.injective).mpr
   (uoi S mid 0).2.2.2.1
  have ap:=(rootMultiplicity_pos an).mpr (show ((D.gj 2).map ι).IsRoot x from ax)
  have cp:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
   apply (rootMultiplicity_pos cn).mpr
   simpa [Polynomial.IsRoot] using cx
  have w:=u.2.1
  omega
 refine ⟨?_,AFp⟩
 have AwU:=Finset.sum_le_sum AFp
 rw[Finset.sum_const,smul_eq_mul] at AwU
 have d:=uj9 H (nodes ∪ AOM)
 rw[Finset.sum_union dis] at d
 unfold nodes at d
 rw[Finset.sum_map] at d
 omega
private theorem HDP {F:Type*} [Field F] [CharP F 2] (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0/\p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=Polynomial.X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=>gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=>Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=>arg 2;arg 1;rw[<-mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
private theorem Jhq {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (Kw:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (ufu i)≠1:=by
 intro small
 have A2P:∀ p:K[X],p≠0→p.map ι≠0:=
  fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal (D.y i) (ufu i)
 dsimp only at hu
 have hM:(LY.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[hM,mul_one] at hu
 obtain ⟨Axs,Brw,h1,CdD⟩:=hu
 have BdI:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have DE2:(X-C (ufu i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
  have hrec:=u2U D mid i
  have heq:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
   rw[<-map_pow];ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[BdI]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have Csx:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
  A2P _ (uoi S mid (D.y i)).2.2.2.1
 have Csw:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (ufu i):=
  (Polynomial.le_rootMultiplicity_iff Csx).mpr DE2
 have hb:=mul_ne_zero hn (ulM (ufV D 1))
 have hz:=mul_ne_zero CHK hb
 have q:(LY.map ι*(H*uhp (ufV D 1))).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul hz,hM,rootMultiplicity_mul hb,uxS,hk,small]
  decide
 have j:=(HDP _ (ufu i) hz (by rw[q])).2
 rw[q] at j
 change (B3G D H).rootMultiplicity (ufu i)+1=3 at j
 have g:=(uzj S mid eq).2 (ufu i)
 simp only[utL,hk,one_ne_zero,↓reduceIte,hM,mul_one,add_zero,DKn] at g
 omega
private theorem Jt0 {F:Type*} [Field F] [CharP F 2] {J D:F[X]} {x:F}
  (jn:J≠0) (dn:D≠0) (four:4∣J.rootMultiplicity x) (hz:AFK 2 J D=0)
  (two:D.rootMultiplicity x=2):False:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff jn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=four
 let A:=(Polynomial.X-C x)^d
 have eq:J=A^(2^2)*U:=by
  unfold A
  rw[<-pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[eq,n,zero_mul] at jn;contradiction
 unfold AFK at hz
 rw[eq,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),<-mul_add] at hz
 have z:AFK 2 D U=0:=by
  unfold AFK
  have e:=(mul_eq_zero.mp hz).resolve_left an
  linear_combination e
 have div:4∣D.rootMultiplicity x:=u7w x D U dn hu 1 (by omega) z
 omega
private theorem Jhp {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (hz:AFK 2 (B3G D H) (H*uhp (ufV D 1)).derivative=0)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (ufu i)≠2:=by
 intro h
 have pm:(LY.map ι).rootMultiplicity (ufu i)=1:=uup i
 have hb:=mul_ne_zero hn (ulM (ufV D 1))
 have ord:(H*uhp (ufV D 1)).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul hb,h,uxS,hk]
  decide
 obtain ⟨dn,t⟩:=HDP _ (ufu i) hb (by rw[ord])
 obtain ⟨jn,g⟩:=uzj S mid eq
 have u:=g (ufu i)
 have c:=(u1L S mid R T normal (D.y i) (ufu i)).1
 simp only[utL,hk,one_ne_zero,↓reduceIte,pm,mul_one,add_zero,DKn] at u c
 exact Jt0 (x:=ufu i) jn dn (by omega) hz (by omega)
theorem Mwg {D:Mt} (S:Ra D)
  (mid:D.gj 1=0) (Kw:∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (k:ℕ) (ck:k<=3) (AA0:k=3->AFK 2 (B3G D H) (H*uhp (ufV D 1)).derivative=0)
  (off:ℕ) (d:(∑ i,H.rootMultiplicity (ufu i))+4*off<=H.natDegree):
  let ZJ:=(Finset.univ.filter fun i:I=>D.k i=2/\
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map ufu
  k*D.n1+(∑ x∈ZJ,H.rootMultiplicity x)+16*D.n3+4*off<=
   k*((ufV D 1).filter fun x=>H.rootMultiplicity x=0).card+H.natDegree:=by
 intro ZJ
 let clean:=(ufV D 1).filter fun x=>H.rootMultiplicity x=0
 let cost (i:I):=(if D.k i=2/\D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 then
   H.rootMultiplicity (ufu i) else 0)+(if 3<=D.k i then 16 else 0)
 have pt:∀ i∈(Finset.univ:Finset I),
   k*(if D.k i=1 then 1 else 0)+cost i<=
   k*(if ufu i∈clean then 1 else 0)+H.rootMultiplicity (ufu i):=by
  intro i _
  have hl:=(GBA S mid Kw R T normal i).1
  have hh:=GA9 D hn eq i
  by_cases hk:D.k i=1
  .have nb:cost i=0:=by simp[cost,hk]
   have no:=Jhq S mid Kw R T normal hn eq i hk
   have no2 (h3:k=3):=Jhp S mid R T normal hn eq (AA0 h3) i hk
   simp only[clean,Finset.mem_filter,utL,hk,true_and,nb,↓reduceIte]
   by_cases hm0:H.rootMultiplicity (ufu i)=0
   . rw [if_pos hm0]; clear * -; omega
   . rw [if_neg hm0,mul_one,mul_zero,zero_add,add_zero]
     by_cases h3:k=3
     . have EMy := no2 h3; clear * - ck h3 no EMy hm0; omega
     . clear * - ck h3 no hm0; omega
  .rw[ite_eq_right hk,mul_zero,zero_add]
   unfold cost u1M at*
   by_cases hc:ufu i∈clean
   . rw [if_pos hc, mul_one]; clear * - hl hh hk; split_ifs at hl hh ⊢ <;> omega
   . rw [if_neg hc, mul_zero, zero_add]; clear * - hl hh hk; split_ifs at hl hh ⊢ <;> omega
 have hb:∑ i,cost i=(∑ x∈ZJ,H.rootMultiplicity x)+16*D.n3:=by
  unfold cost ZJ Mt.n3
  rw[Finset.sum_add_distrib,Finset.sum_map,<-Finset.sum_filter,<-Finset.sum_filter,
   Finset.sum_const,smul_eq_mul]
  ring
 have h:=Finset.sum_le_sum pt
 rw[Finset.sum_add_distrib,hb,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum] at h
 have hc:∑ i,(if ufu i∈clean then (1:ℕ) else 0)<=clean.card:=by
  have f:∑ x∈Finset.univ.map ufu,(if x∈clean then (1:ℕ) else 0)<=clean.card:=by
   rw[<-Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
   exact Finset.card_le_card fun _ h=>(Finset.mem_filter.mp h).2
  simpa only [Finset.sum_map] using f
 have c1:∑ i,(if D.k i=1 then (1:ℕ) else 0)=D.n1:=by
  unfold Mt.n1
  rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 change k*D.n1+(∑ x∈ZJ,H.rootMultiplicity x)+16*D.n3+4*off<=k*clean.card+_
 rw[c1] at h
 have MG:=Nat.mul_le_mul_left k hc
 omega
end
section
theorem IDy:LY.map ι=
  linear (ι.comp (algebraMap BF64 K)) ABx+(linear (ι.comp (algebraMap BF64 K)) AAZ)^(2^8):=by
 have map (xs:List BF64):(linear (algebraMap BF64 K) xs).map ι=
    linear (ι.comp (algebraMap BF64 K)) xs:=by
  have e:(mapRingHom ι).comp (C.comp (algebraMap BF64 K))=
    C.comp (ι.comp (algebraMap BF64 K)):=by ext;simp
  unfold linear
  have h:=Dzp (C.comp (algebraMap BF64 K)) (mapRingHom ι) xs (Polynomial.X:K[X])
  rw[e] at h
  simpa using h
 rw[Ci1,Polynomial.map_add,Polynomial.map_pow,map,map]
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
end UnitZGlobal60
