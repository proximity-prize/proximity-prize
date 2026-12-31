import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
set_option Elab.async false
set_option linter.all false
section ProofsRootBudget67
section UnitQSquare60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr
open Polynomial ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1550000
local notation "K" => BinaryIRSProfile.Field
attribute [local irreducible] Ndom
variable {S:Finset K}{q:ℕ}{f:ubr S q}
namespace udK
variable (s:f.udK)
theorem pay60(z:K)(D:K[X])(du:∀i,s.D∣D*(f.H*s.U i)):
 s.D∣D*f.H^2*s.wz z:=by
 have w (i:Fin 2):s.D∣D*f.H^2*s.W i:=by
  obtain⟨u,ue⟩:=du i
  rw[s.ui] at ue
  refine⟨u*s.u i+D*f.H^2*s.v i-D*f.H*(f.recv i)^2*s.u i,?_⟩
  rw[W]
  linear_combination s.u i*ue
 unfold wz part
 rw[mul_add,mul_left_comm _ (zc47 q z^2)]
 exact dvd_add (w 0) (dvd_mul_of_dvd_right (w 1) _)
theorem cut60{H l G e B m d:K[X]}(sq:Squarefree H)(hl:H*l=Ndom)
 (h:d∣B*m^4*H^2)(g:d∣G^4*m^4):
 d∣B*m^4*(G^4+Ndom*e^4)^2:=by
 let c:=gcd H (G^4)
 have hc:c∣H:=gcd_dvd_left _ _
 have cs:=Squarefree.squarefree_of_dvd hc sq
 have cg:c∣G:=(cs.dvd_pow_iff_dvd (by decide:4≠0)).mp (gcd_dvd_right _ _)
 have cy:c∣G^4+Ndom*e^4:=
  dvd_add (cg.trans (dvd_pow_self _ (by decide:4≠0)))
   (dvd_mul_of_dvd_left (hc.trans ⟨l,hl.symm⟩) _)
 have g':d∣B*m^4*G^4:=g.trans ⟨B,by ring⟩
 have b:d∣B*m^4*gcd (H^2) (G^4):=(dvd_gcd h g').trans (gcd_mul_left' _ _ _).dvd
 exact b.trans (mul_dvd_mul_left _
   (gcd_pow_left_dvd_pow_gcd.trans (pow_dvd_pow_of_dvd cy 2)))
end udK
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr
end UnitQSquare60
section UnitRootBudget67
namespace ProximityPrize.SubmissionBinaryLower.uAok
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
variable {F:Type*} [Field F]
private theorem ord_pow(x:F){p:F[X]}(hp:p≠0)(n:ℕ) :
   rootMultiplicity x (p^n)=n*rootMultiplicity x p:=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp),ih,Nat.succ_mul]
private theorem ord_mul(x:F){p q:F[X]}(hp:p≠0)(hq:q≠0) :
  rootMultiplicity x (p*q)=rootMultiplicity x p+rootMultiplicity x q:=
 rootMultiplicity_mul (mul_ne_zero hp hq)
private theorem uDJy{T H D u v a b W:F[X]}
 (wu:W=H*u^2+T^2*v)
 (loc:T^2∣a*v+b*u)
 (line:T^2∣D*H^3*u) :
 T^2∣D*H^2*W/\T^4∣D^2*H^6*a*W:=by
 have cut:T^2∣D*H^3*a*v:=by
  have hh:=dvd_mul_of_dvd_right loc (D*H^3)
  have hv:=dvd_mul_of_dvd_left line b
  convert dvd_sub hh hv using 1
  ring
 constructor
 ·rw[wu,mul_add]
  apply dvd_add
  ·convert dvd_mul_of_dvd_left line u using 1
   ring
  ·exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
 ·rw[wu,mul_add]
  apply dvd_add
  ·have h:=dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd line 2) (a*H)
   rw[<-pow_mul] at h
   convert h using 1<;>ring
  ·have h:=dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl (T^2)) cut) (D*H^3)
   rw[<-pow_add] at h
   convert h using 1<;>ring
private theorem simple_row(x:F){T H u v a b W:F[X]}(tn:T≠0)(hn:H≠0)(wn:W≠0)
 (an:a≠0)(wu:W=H*u^2+T^2*v)(loc:T^2∣a*v+b*u)
 (h:rootMultiplicity x H=1)(n:ℕ)
 (ht:rootMultiplicity x T=2*n)(hw:rootMultiplicity x W<=4*n) :
 2*n<=rootMultiplicity x a\/rootMultiplicity x W<4*n:=by
 by_cases low:rootMultiplicity x W<4*n
 ·exact Or.inr low
 left
 have tq:(Polynomial.X-Polynomial.C x)^(4*n)∣T^2:=by
  apply(le_rootMultiplicity_iff (pow_ne_zero 2 tn)).mp
  rw[ord_pow x tn,ht];omega
 have q:(Polynomial.X-Polynomial.C x)^(4*n)∣H*u^2:=by
  have k:(Polynomial.X-Polynomial.C x)^(4*n)∣W:=(le_rootMultiplicity_iff wn).mp (by omega)
  rw[wu] at k
  exact(dvd_add_left (dvd_mul_of_dvd_left tq v)).mp k
 have up:(Polynomial.X-Polynomial.C x)^(2*n)∣u:=by
  by_cases un:u=0
  ·simp[un]
  have z:=(le_rootMultiplicity_iff (mul_ne_zero hn (pow_ne_zero 2 un))).mpr q
  rw[ord_mul x hn (pow_ne_zero 2 un),h,ord_pow x un] at z
  exact(le_rootMultiplicity_iff un).mp (by omega)
 have vx:¬ (Polynomial.X-Polynomial.C x)∣v:=by
  intro d
  have hd:(Polynomial.X-Polynomial.C x)^(4*n+1)∣W:=by
   rw[wu,pow_succ]
   apply dvd_add
   ·have hu:=pow_dvd_pow_of_dvd up 2
    rw[<-pow_mul,show 2*n*2=4*n by omega] at hu
    have hd:(Polynomial.X-Polynomial.C x)∣H:=by
     simpa only[pow_one] using (le_rootMultiplicity_iff hn (a:=x) (n:=1)).mp h.ge
    rw[mul_comm H]
    exact mul_dvd_mul hu hd
   ·exact mul_dvd_mul tq d
  have:=(le_rootMultiplicity_iff wn).mpr hd
  omega
 have av:(Polynomial.X-Polynomial.C x)^(2*n)∣a*v:=by
  have div:=(pow_dvd_pow (Polynomial.X-Polynomial.C x) (show 2*n<=4*n by omega)).trans (tq.trans loc)
  exact(dvd_add_left (dvd_mul_of_dvd_right up b)).mp div
 by_cases vz:v=0
 ·exact False.elim (vx (by rw[vz];exact dvd_zero _))
 have low:=(le_rootMultiplicity_iff (mul_ne_zero an vz)).mpr av
 rw[ord_mul x an vz] at low
 have h0:¬1<=rootMultiplicity x v:=by
  intro h1
  exact vx (by simpa only[pow_one] using (le_rootMultiplicity_iff vz).mp h1)
 omega
private theorem uCTb(x:F){T H D u v a b W M y0 G l e N B:F[X]}
 (tn:T≠0)(hn:H≠0)(dn:D≠0)(an:a≠0)(wn:W≠0)
 (mn:M≠0)(yn:y0≠0)(gn:G≠0)(ln:l≠0)
 (wu:W=H*u^2+T^2*v)(loc:T^2∣a*v+b*u)(line:T^2∣D*H^3*u)
 (eq:l*W=y0*M^4)(nd:H*l=N)(ye:y0=G^4+N*e^4)(gd:T∣(G*M)^2)
 (low:rootMultiplicity x H+rootMultiplicity x l<=1)
 (aa:rootMultiplicity x a<=rootMultiplicity x B+1):
 4*rootMultiplicity x T<=2*rootMultiplicity x D+6*rootMultiplicity x M+
    2*rootMultiplicity x B+8*rootMultiplicity x y0:=by
 have eq0:=congrArg (rootMultiplicity x) eq
 rw[ord_mul x ln wn,ord_mul x yn (pow_ne_zero 4 mn),ord_pow x mn] at eq0
 obtain⟨large,full⟩:=uDJy wu loc line
 have bd:=rootMultiplicity_le_rootMultiplicity_of_dvd
   (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 hn)) an) wn) full x
 rw[ord_pow x tn,ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 hn)) an) wn,
    ord_mul x (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 hn)) an,
    ord_mul x (pow_ne_zero 2 dn) (pow_ne_zero 6 hn),ord_pow x dn,ord_pow x hn] at bd
 by_cases hit:rootMultiplicity x y0=0
 ·by_cases ht:rootMultiplicity x H=0
  ·have f0:=rootMultiplicity_le_rootMultiplicity_of_dvd
     (mul_ne_zero (mul_ne_zero dn (pow_ne_zero 2 hn)) wn) large x
   rw[ord_pow x tn,ord_mul x (mul_ne_zero dn (pow_ne_zero 2 hn)) wn,
     ord_mul x dn (pow_ne_zero 2 hn),ord_pow x hn] at f0
   omega
  have hh:rootMultiplicity x H=1:=by omega
  have zero:rootMultiplicity x G=0:=by
   by_contra gp
   have hx:(Polynomial.X-Polynomial.C x)∣H:=by
    simpa only[pow_one] using (le_rootMultiplicity_iff hn (a:=x) (n:=1)).mp hh.ge
   have gx:(Polynomial.X-Polynomial.C x)∣G:=by
    simpa only[pow_one] using (le_rootMultiplicity_iff gn (a:=x) (n:=1)).mp (by omega)
   have dy:(Polynomial.X-Polynomial.C x)^1∣y0:=by
    rw[pow_one,ye,<-nd]
    exact dvd_add (gx.trans (dvd_pow_self _ (by decide:4≠0)))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx _) _)
   have:=(le_rootMultiplicity_iff yn).mpr dy
   omega
  have tg:=rootMultiplicity_le_rootMultiplicity_of_dvd (pow_ne_zero 2 (mul_ne_zero gn mn)) gd x
  rw[ord_pow x (mul_ne_zero gn mn),ord_mul x gn mn,zero] at tg
  by_cases big:4<=rootMultiplicity x M
  ·omega
  by_cases top:rootMultiplicity x T=2*rootMultiplicity x M
  ·have adv:=simple_row x tn hn wn an wu loc hh _ top (by omega)
   omega
  omega
 omega
private theorem uCWj(x:F){T H D u v a b W M y0 G l e N B:F[X]}
 (tn:T≠0)(hn:H≠0)(dn:D≠0)(an:a≠0)(wn:W≠0)
 (mn:M≠0)(yn:y0≠0)(gn:G≠0)(ln:l≠0)(bn:B≠0)
 (wu:W=H*u^2+T^2*v)(loc:T^2∣a*v+b*u)(line:T^2∣D*H^3*u)
 (eq:l*W=y0*M^4)(nd:H*l=N)(ye:y0=G^4+N*e^4)(gd:T∣(G*M)^2)
 (unit:IsUnit N.derivative)(comb:∃ R S:F[X],B=a*R+a.derivative*S):
 rootMultiplicity x (T^4)<=rootMultiplicity x (D^2*M^6*B^2*y0^8):=by
 have low:rootMultiplicity x H+rootMultiplicity x l<=1:=by
  rw[<-ord_mul x hn ln,nd]
  by_contra ng
  have nn:N≠0:=by rw[<-nd];exact mul_ne_zero hn ln
  have h:(Polynomial.X-Polynomial.C x)^2∣N:=(le_rootMultiplicity_iff nn).mp (by omega)
  have dp:(Polynomial.X-Polynomial.C x)∣N.derivative:=by
   simpa using pow_sub_one_dvd_derivative_of_pow_dvd h
  exact(prime_X_sub_C x).not_unit (isUnit_of_dvd_unit dp unit)
 have aa:rootMultiplicity x a<=rootMultiplicity x B+1:=by
  have pa:=pow_rootMultiplicity_dvd a x
  have pb:(Polynomial.X-Polynomial.C x)^(rootMultiplicity x a-1)∣B:=by
   obtain⟨R,S,ab⟩:=comb
   rw[ab]
   exact dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans pa) _)
      (dvd_mul_of_dvd_left (pow_sub_one_dvd_derivative_of_pow_dvd pa) _)
  have:=(le_rootMultiplicity_iff bn).mpr pb
  omega
 have h0:=uCTb x tn hn dn an wn mn yn gn ln wu loc line eq nd ye gd low aa
 rw[ord_pow x tn,ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 mn))
    (pow_ne_zero 2 bn)) (pow_ne_zero 8 yn),ord_mul x (mul_ne_zero (pow_ne_zero 2 dn)
    (pow_ne_zero 6 mn)) (pow_ne_zero 2 bn),ord_mul x (pow_ne_zero 2 dn) (pow_ne_zero 6 mn),
    ord_pow x dn,ord_pow x mn,ord_pow x bn,ord_pow x yn]
 exact h0
theorem degree{T H D u v a b W M y0 G l e N:F[X]}
 (tn:T≠0)(hn:H≠0)(dn:D≠0)(an:a≠0)
 (mn:M≠0)(yn:y0≠0)(gn:G≠0)(ln:l≠0)
 (wu:W=H*u^2+T^2*v)(loc:T^2∣a*v+b*u)(line:T^2∣D*H^3*u)
 (eq:l*W=y0*M^4)(nd:H*l=N)(ye:y0=G^4+N*e^4)(gd:T∣(G*M)^2)
 (unit:IsUnit N.derivative):
 4*T.natDegree<=2*D.natDegree+6*M.natDegree+
   2*(EuclideanDomain.gcd a a.derivative).natDegree+8*y0.natDegree:=by
 let B:=EuclideanDomain.gcd a a.derivative
 have bn:B≠0:=ne_zero_of_dvd_ne_zero an (EuclideanDomain.gcd_dvd_left _ _)
 have wn:W≠0:=by
  intro h
  rw[h,mul_zero] at eq
  exact mul_ne_zero yn (pow_ne_zero 4 mn) eq.symm
 let ι:=algebraMap F (AlgebraicClosure F)
 have d:T^4∣D^2*M^6*B^2*y0^8:=by
  apply(Polynomial.map_dvd_map' ι).mp
  apply(IsAlgClosed.splits _).dvd_of_roots_le_roots (map_ne_zero (f:=ι) (pow_ne_zero 4 tn))
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots]
  simp only[Polynomial.map_mul,Polynomial.map_pow]
  apply uCWj x (map_ne_zero (f:=ι) tn) (map_ne_zero (f:=ι) hn) (map_ne_zero (f:=ι) dn)
    (map_ne_zero (f:=ι) an) (map_ne_zero (f:=ι) wn) (map_ne_zero (f:=ι) mn) (map_ne_zero (f:=ι) yn)
    (map_ne_zero (f:=ι) gn) (map_ne_zero (f:=ι) ln) (map_ne_zero (f:=ι) bn)
    (u:=u.map ι) (v:=v.map ι) (b:=b.map ι) (N:=N.map ι) (e:=e.map ι)
  ·simp only[wu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  ·simpa only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow] using
     (Polynomial.map_dvd_map' ι).mpr loc
  ·simpa only[Polynomial.map_mul,Polynomial.map_pow] using
     (Polynomial.map_dvd_map' ι).mpr line
  ·rw[<-Polynomial.map_mul,eq,Polynomial.map_mul,Polynomial.map_pow]
  ·rw[<-Polynomial.map_mul,nd]
  ·simp only[ye,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  ·simpa only[Polynomial.map_mul,Polynomial.map_pow] using
     (Polynomial.map_dvd_map' ι).mpr gd
  ·rw[derivative_map]
   exact unit.map (mapRingHom ι)
  ·refine⟨(EuclideanDomain.gcdA a a.derivative).map ι,(EuclideanDomain.gcdB a a.derivative).map ι,?_⟩
   unfold B
   rw[EuclideanDomain.gcd_eq_gcd_ab,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,derivative_map]
 have bnd:=natDegree_le_of_dvd d (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn)
  (pow_ne_zero 6 mn)) (pow_ne_zero 2 bn)) (pow_ne_zero 8 yn))
 rw[natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 mn))
     (pow_ne_zero 2 bn)) (pow_ne_zero 8 yn),
    natDegree_mul (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 mn)) (pow_ne_zero 2 bn),
    natDegree_mul (pow_ne_zero 2 dn) (pow_ne_zero 6 mn)] at bnd
 simpa only[natDegree_pow] using bnd
end
end ProximityPrize.SubmissionBinaryLower.uAok
end UnitRootBudget67
end ProofsRootBudget67
section ProofsGroupOfFourthShiftRatio47
section UnitGroupOfFourthVDeg47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 850000
namespace ubr
open V47
variable {S:Finset K}{q:ℕ}{f:ubr S q}
namespace Duo47
variable (a:Duo47 f)
section
noncomputable def χ:K[X]:=det (V47.sq a.p) a.d
noncomputable def Δ:K[X]:=a.g^3*a.χ
noncomputable def T:K[X]:=a.g^2*a.χ
noncomputable def F:Vec:=fun j=>det (V47.sq a.p) (col a.M j)
theorem χn:a.χ≠0:=a.nz
theorem tn:a.T≠0:=mul_ne_zero (pow_ne_zero _ a.gn) a.χn
theorem χd:a.χ.natDegree<=2*ht a.p+ht a.d:=by
 have d:=det_deg (V47.sq a.p) a.d
 rw[ht_sq] at d
 exact d
theorem xjet(j:Bool) :
  ∃ r:K[X],a.F j=a.e*a.p j*a.B^2+f.H*a.g*a.χ*(msg47 f j)^2+f.H^3*r:=by
 obtain⟨l,h⟩:=a.jet false j
 obtain⟨r,k⟩:=a.jet true j
 refine⟨a.p true^2*l+a.p false^2*r,?_⟩
 unfold F B χ det col V47.sq M
 rw[add_pow_char _ _ 2]
 linear_combination a.p true^2*h+a.p false^2*k -
  (a.p true^2*(a.e*a.p j*(msg47 f false)^4+f.H*(a.g*a.d false)*(msg47 f j)^2)
  +a.p false^2*(a.e*a.p j*(msg47 f true)^4+f.H*(a.g*a.d true)*(msg47 f j)^2))*CharTwo.two_eq_zero (R:=K[X])
structure Project (l:a.Link) where
 A:Vec
 zz:Vec
 high:∀j,f.H*A j=a.g^2*a.F j+a.e*a.p j*l.L^2
 low:∀j,A j=a.Δ*(msg47 f j)^2+f.H^2*zz j
 z:∀j,∃ v:K[X],zz j=a.g^2*v+f.H*a.e*a.p j*l.err^2
namespace Link
variable {a}(l:a.Link)
theorem project:Nonempty (a.Project l):=by
 choose v hv using a.xjet
 let zz:Vec:=fun j=>a.g^2*v j+f.H*a.e*a.p j*l.err^2
 let A:Vec:=fun j=>a.Δ*(msg47 f j)^2+f.H^2*zz j
 refine⟨A,zz,?_,fun _=>rfl,fun j=>⟨v j,rfl⟩⟩
 intro j
 unfold A zz Δ
 rw[hv j,l.low,add_pow_char _ _ 2]
 linear_combination -a.g^2*a.e*a.p j*a.B^2*CharTwo.two_eq_zero (R:=K[X])
end Link
end
namespace Project
variable {a}{l:a.Link}(b:a.Project l)
section
theorem crossed:det a.p b.A=a.T*l.L:=by
 apply mul_left_cancel₀ f.hn
 have x:=b.high false
 have y:=b.high true
 have h:=l.rel false
 have k:=l.rel true
 unfold F col det V47.sq at x y
 unfold O det at h k
 unfold det T χ det V47.sq
 linear_combination a.p true*x+a.p false*y+a.g^2*a.p true^2*h+a.g^2*a.p false^2*k
  + a.e*a.p false*a.p true*l.L^2*CharTwo.two_eq_zero (R:=K[X])
noncomputable def err:Mat:=fun i j =>
 a.Δ^2*a.M i j+a.e*a.p j*(b.A i)^2+f.H*a.g*a.d i*a.Δ*b.A j
theorem row_zero(i:Bool):det a.p (b.err i)=0:=by
 have h:=l.rel i
 have k:=b.crossed
 unfold det T at k
 unfold O det at h
 unfold det err Δ
 linear_combination (a.g^3*a.χ)^2*h+f.H*a.g*a.d i*(a.g^3*a.χ)*k +
  (a.p true*a.e*a.p false*b.A i^2+f.H*a.d i*l.L*(a.g^3*a.χ)^2)*CharTwo.two_eq_zero (R:=K[X])
theorem col_zero(j:Bool):det (V47.sq a.p) (col b.err j)=0:=by
 have s:=congrArg (fun x:K[X]=>x^2) b.crossed
 have h:=b.high j
 unfold det T at s
 rw[add_pow_char _ _ 2] at s
 unfold F det V47.sq col at h
 change _=_
 unfold det V47.sq col err Δ
 have t:a.p true^2*a.d false+a.p false^2*a.d true=a.χ:=rfl
 linear_combination-(a.g^2*a.χ)^2*h+a.e*a.p j*s+f.H*a.g^4*a.χ*b.A j*t+
  f.H*(a.g^2*a.χ)^2*b.A j*CharTwo.two_eq_zero (R:=K[X])
theorem extend(i j:Bool) :
  ∃v:K[X],b.err i j=f.H^3*(a.Δ^2*v+f.H*a.e*a.p j*(b.zz i)^2+a.g*a.d i*a.Δ*b.zz j):=by
 obtain⟨v,h⟩:=a.jet i j
 refine⟨v,?_⟩
 unfold err M
 rw[b.low,b.low,add_pow_char _ _ 2]
 linear_combination a.Δ^2*h
end
section
theorem weave:∃ w:K[X],∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w:=by
 have single (i:Bool):∃r:K[X],∀j,b.err i j=f.H^3*a.p j*r:=by
  obtain⟨k,hk⟩:=a.pp.factor (b.row_zero i)
  have div:f.H^3∣k:=by
   apply a.pp.remove
   intro j
   rw[<-hk]
   obtain⟨z,r⟩:=b.extend i j
   rw[r]
   exact dvd_mul_right _ _
  obtain⟨r,hr⟩:=div
  exact⟨r,fun j=>by rw[hk,hr];ring⟩
 choose v h using single
 obtain⟨j,hj,_⟩:=a.pp.live
 have con:det (V47.sq a.p) v=0:=by
  have r:=b.col_zero j
  unfold det col at r
  rw[h,h] at r
  unfold det
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 f.hn) hj)
  linear_combination r
 obtain⟨w,hw⟩:=a.pp.squared.factor con
 refine⟨w,fun i j => ?_⟩
 rw[h,hw];unfold V47.sq;ring
theorem entry{w:K[X]}(e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)(i j:Bool) :
  ∃v:K[X],a.p j*(a.p i)^2*w=a.Δ^2*v+f.H*a.e*a.p j*(b.zz i)^2+a.g*a.d i*a.Δ*b.zz j:=by
 obtain⟨v,h⟩:=b.extend i j
 refine⟨v,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 3 f.hn)
 rw[<-h,e];ring
theorem nonzero(hs:100000000<=S.card){w:K[X]}(e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (s:∀i,∃n:K[X],a.g*a.χ*b.A i=n^2):w≠0:=by
 intro z
 choose n hn using s
 apply a.root_out hs n a.T a.tn
 intro i j
 rw[show (n i)^4=((n i)^2)^2 by ring,<- hn,<- hn]
 have h:=e i j
 rw[z,mul_zero] at h
 unfold err Δ at h
 unfold T
 linear_combination (a.g*a.χ)^2*h
end
section
theorem costL{c:ℕ}(cc:∀ i j,(a.M i j).natDegree<=c) :
  l.L.natDegree+f.H.natDegree+ht a.d<=c+ht a.p\/l.L.natDegree=0:=by
 by_cases n:l.L=0
 ·exact Or.inr (by rw[n,natDegree_zero])
 obtain⟨i,ni,hi⟩:=a.dd.live
 have u:(a.O i).natDegree<=ht a.p+c :=
  (det_deg _ _).trans (Nat.add_le_add_left (le_ht (cc i)) _)
 rw[l.rel,natDegree_mul (mul_ne_zero f.hn ni) n,natDegree_mul f.hn ni,hi] at u
 left;omega
theorem costA{c:ℕ}(cc:∀ i j,(a.M i j).natDegree<=c) :
  ht b.A+f.H.natDegree<=max (2*a.g.natDegree+2*ht a.p+c)
   (a.e.natDegree+ht a.p+2*l.L.natDegree)\/ht b.A=0:=by
 obtain⟨j,hj⟩:=ach b.A
 by_cases n:b.A j=0
 ·exact Or.inr (by rw[<-hj,n,natDegree_zero])
 left
 rw[<-hj,add_comm,<-natDegree_mul f.hn n,b.high]
 apply(natDegree_add_le _ _).trans
 apply max_le_max
 ·have u:=det_deg (V47.sq a.p) (col a.M j)
  rw[ht_sq] at u
  have hc:ht (col a.M j)<=c:=le_ht (fun i=>cc i j)
  apply natDegree_mul_le.trans
  rw[natDegree_pow]
  unfold F
  omega
 ·apply natDegree_mul_le.trans
  rw[natDegree_pow]
  exact Nat.add_le_add_right (natDegree_mul_le.trans (Nat.add_le_add_left (at_le _ _) _)) _
theorem costW{c:ℕ}(cc:∀ i j,(a.M i j).natDegree<=c)
  {w:K[X]}(e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)(wn:w≠0) :
  w.natDegree+3*f.H.natDegree+3*ht a.p <=
  max (max (6*a.g.natDegree+2*a.χ.natDegree+c) (a.e.natDegree+ht a.p+2*ht b.A))
   (f.H.natDegree+4*a.g.natDegree+ht a.d+a.χ.natDegree+ht b.A):=by
 obtain⟨i,ni,hi⟩:=a.pp.live
 have x:w.natDegree+3*f.H.natDegree+3*ht a.p=(b.err i i).natDegree:=by
  have nf:=pow_ne_zero 3 f.hn
  have np:=mul_ne_zero nf ni
  rw[e,natDegree_mul (mul_ne_zero np (pow_ne_zero 2 ni)) wn,natDegree_mul np
   (pow_ne_zero _ ni),natDegree_mul nf ni,natDegree_pow,natDegree_pow,hi]
  omega
 have h:a.Δ.natDegree<=3*a.g.natDegree+a.χ.natDegree:=by
  apply natDegree_mul_le.trans
  rw[natDegree_pow]
 rw[x,err]
 apply(natDegree_add_le _ _).trans
 apply max_le_max
 ·apply(natDegree_add_le _ _).trans
  apply max_le_max
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   have:=cc i i
   omega
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   have u:=natDegree_mul_le (p:=a.e) (q:=a.p i)
   have:=at_le b.A i
   omega
 ·have u:=(natDegree_mul_le (p:=f.H*a.g*a.d i*a.Δ) (q:=b.A i))
  have v:=natDegree_mul_le (p:=f.H*a.g*a.d i) (q:=a.Δ)
  have t:=natDegree_mul_le (p:=f.H*a.g) (q:=a.d i)
  have r:=natDegree_mul_le (p:=f.H) (q:=a.g)
  have:=at_le b.A i
  have:=at_le a.d i
  omega
end
section
theorem sqA(sm:3*(a.g.natDegree+ht a.d)+4*ht a.p+2477437<=2*f.H.natDegree)
  (joint:a.e.natDegree+5*ht a.p+5335163<=3*f.H.natDegree)(i:Bool) :
  ∃n:K[X],a.g*a.χ*b.A i=n^2:=by
 apply(uiP _).mp
 have dv:f.H^2∣(a.g*a.χ*b.A i).derivative:=by
  have e:a.g*a.χ*b.A i=(a.T*msg47 f i)^2+f.H^2*(a.g*a.χ*b.zz i):=by
   rw[b.low];unfold T Δ;ring
  rw[e,derivative_add,uc9,zero_add,derivative_mul,uc9,
   zero_mul,zero_add]
  exact dvd_mul_right _ _
 by_contra n
 have e:=natDegree_le_of_dvd dv n
 have v:=natDegree_derivative_le (a.g*a.χ*b.A i)
 have g:=natDegree_mul_le (p:=a.g*a.χ) (q:=b.A i)
 have m:=natDegree_mul_le (p:=a.g) (q:=a.χ)
 rw[natDegree_pow] at e
 have:=a.χd
 have:=a.dg
 have:=a.pe
 have:=at_le b.A i
 have:=b.costA a.cf
 have:=l.ld
 have:=f.hd
 lia
end
section
private theorem uDHN{p:Vec}(cp:prim p)
  (fl:∀i,(p i).derivative=0)(R U:K[X])
  (dv:∀i,∃m:K[X],R∣(p i)^2*U+m^4) :
  ∃y:K[X],R∣U+y^4:=by
 obtain⟨s,t,e⟩:=cp
 obtain⟨x,hx⟩:=(uiP _).mp (fl false)
 obtain⟨z,hz⟩:=(uiP _).mp (fl true)
 obtain⟨m,dm⟩:=dv false
 obtain⟨n,dn⟩:=dv true
 have ep:(s*x)^4*(p false)^2+(t*z)^4*(p true)^2=1:=by
  have e4:=congrArg (fun v:K[X]=>v^4) e
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,one_pow,hx,hz] at e4
  rw[hx,hz]
  linear_combination e4
 refine⟨s*x*m+t*z*n,?_⟩
 have k:=dvd_add (dvd_mul_of_dvd_right dm ((s*x)^4)) (dvd_mul_of_dvd_right dn ((t*z)^4))
 convert k using 1
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
 linear_combination -U*ep
theorem fourth_div(fl:∀ i,(a.p i).derivative=0)
  {w:K[X]}(e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (s:∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
  (u:K[X])(hl:f.H*u=Ndom) :
  ∃y:K[X],a.g^6*a.e^3*u^4*a.χ^3*f.H^3*EuclideanDomain.gcd a.g f.H∣Ndom^3*((a.g*a.χ)^2*a.e^3*u*w)+y^4:=by
 apply uDHN a.pp fl
 intro i
 have sqz:(a.g*a.χ*b.zz i).derivative=0:=by
  obtain⟨n,qn⟩:=s i
  rw[b.low,mul_add,show a.g*a.χ*(a.Δ*msg47 f i^2)=(a.T*msg47 f i)^2 by unfold Δ T;ring,
   show a.g*a.χ*(f.H^2*b.zz i)=f.H^2*(a.g*a.χ*b.zz i) by ring] at qn
  have m:=congrArg derivative qn
  rw[derivative_add,uc9,derivative_mul,uc9,uc9,zero_mul,
    zero_add,zero_add] at m
  exact(mul_eq_zero.mp m).resolve_left (pow_ne_zero 2 f.hn)
 obtain⟨n,dn⟩:=(uiP _).mp sqz
 refine⟨f.H*a.e*u*n,?_⟩
 apply a.pp.remove
 intro j
 obtain⟨v,t⟩:=b.entry e i j
 unfold Δ at t
 have dg:=EuclideanDomain.gcd_dvd_left a.g f.H
 have dh:=EuclideanDomain.gcd_dvd_right a.g f.H
 have dg2:=dvd_pow dg (by decide:(2:ℕ)≠0)
 have dz:EuclideanDomain.gcd a.g f.H∣b.zz j:=by
  obtain⟨v',hv'⟩:=b.z j
  rw[hv']
  exact dvd_add (dvd_mul_of_dvd_left dg2 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dh _) _) _)
 have de:=dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dg2 a.χ) v) (dvd_mul_of_dvd_right dz (a.d i))
 obtain⟨r,hr⟩:=de
 refine⟨r,?_⟩
 rw[mul_assoc _ (EuclideanDomain.gcd _ _) r,<-hr]
 rw[<-hl,show (f.H*a.e*u*n)^4=(f.H*a.e*u)^4*(n^2)^2 by ring,<-dn]
 linear_combination (a.g*a.χ)^2*a.e^3*u^4*f.H^3*t+
  a.p j*(f.H*a.e*u)^4*(a.g*a.χ*b.zz i)^2*CharTwo.two_eq_zero (R:=K[X])
end
end Project
end Duo47
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
section
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace ubr
open V47
variable {S:Finset K}{q:ℕ}{f:ubr S q}
namespace Duo47
variable (a:Duo47 f)
private theorem alive(x:L₀) :
  ∃i,a.p i≠0/\v4 ι₀ x (a.p i)=0:=by
 have some:∃i,((a.p i).map ι₀).eval x≠0:=by
  by_contra! h
  obtain⟨u,v,e⟩:=a.pp
  have d:=congrArg (fun t:K[X]=>(t.map ι₀).eval x) e
  simp[h] at d
 obtain⟨i,h⟩:=some
 refine⟨i,?_,vunit ι₀ x h⟩
 intro hi
 simp[hi] at h
namespace Project
variable {a}{l:a.Link}(b:a.Project l){w:K[X]}
private theorem paid_entry(e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (wn:w≠0)(x:L₀)(m:ℤ)(sm:m<=1)
  (gg:At4 ι₀ x a.g 1)(hh:At4 ι₀ x f.H m)(zz:∀i,At4 ι₀ x (b.zz i) 1) :
  m+2<=v4 ι₀ x w:=by
 obtain⟨i,pn,pu⟩:=a.alive x
 obtain⟨v,hv⟩:=b.entry e i i
 have d:At4 ι₀ x a.Δ 3 :=
  ((gg.pow 3).mul (a40 ι₀ x a.χ)).weaken (by norm_num)
 have pay:At4 ι₀ x (a.p i*(a.p i)^2*w) (m+2):=by
  rw[hv]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact((d.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact(((hh.mul (a40 ι₀ x a.e)).mul (a40 ι₀ x (a.p i))).mul
    ((zz i).pow 2)).weaken (by omega)
  ·exact(((gg.mul (a40 ι₀ x (a.d i))).mul d).mul (zz i)).weaken (by omega)
 have o:=pay (mul_ne_zero (mul_ne_zero pn (pow_ne_zero _ pn)) wn)
 rw[vmul ι₀ x (mul_ne_zero pn (pow_ne_zero _ pn)) wn,
  vmul ι₀ x pn (pow_ne_zero _ pn),vpow ι₀ x pn,pu] at o
 simpa using o
theorem uAW0(e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (wn:w≠0)(x:L₀)
  (ge:0<v4 ι₀ x a.g)(he:0<v4 ι₀ x f.H)(ee:0<v4 ι₀ x a.e):
  6<=v4 ι₀ x w:=by
 have gg:At4 ι₀ x a.g 1:=fun _=>ge
 have hh:At4 ι₀ x f.H 1:=fun _=>he
 have ev:At4 ι₀ x a.e 1:=fun _=>ee
 have zz (i:Bool):At4 ι₀ x (b.zz i) 2:=by
  obtain⟨v,hv⟩:=b.z i
  rw[hv]
  refine At4.add ?_ ?_
  ·exact((gg.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact(((hh.mul ev).mul (a40 ι₀ x (a.p i))).mul (a40 ι₀ x (l.err^2))).weaken (by omega)
 obtain⟨i,pn,pu⟩:=a.alive x
 obtain⟨v,hv⟩:=b.entry e i i
 have d:At4 ι₀ x a.Δ 3 :=
  ((gg.pow 3).mul (a40 ι₀ x a.χ)).weaken (by norm_num)
 have pay:At4 ι₀ x (a.p i*(a.p i)^2*w) 6:=by
  rw[hv]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact((d.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact(((hh.mul ev).mul (a40 ι₀ x (a.p i))).mul
    ((zz i).pow 2)).weaken (by omega)
  ·exact(((gg.mul (a40 ι₀ x (a.d i))).mul d).mul (zz i)).weaken (by omega)
 have o:=pay (mul_ne_zero (mul_ne_zero pn (pow_ne_zero _ pn)) wn)
 rw[vmul ι₀ x (mul_ne_zero pn (pow_ne_zero _ pn)) wn,
  vmul ι₀ x pn (pow_ne_zero _ pn),vpow ι₀ x pn,pu] at o
 simpa using o
theorem shared(e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (wn:w≠0)(x:L₀)(gg:0< rootMultiplicity x (a.g.map ι₀))
  (hh:0< rootMultiplicity x (f.H.map ι₀)) :
  3<=rootMultiplicity x (w.map ι₀):=by
 have g:At4 ι₀ x a.g 1:=by intro nz;unfold v4 mult;omega
 have h:At4 ι₀ x f.H 1:=by intro nz;unfold v4 mult;omega
 have z (i:Bool):At4 ι₀ x (b.zz i) 1:=by
  obtain⟨v,hv⟩:=b.z i
  rw[hv]
  refine At4.add ?_ ?_
  ·exact((g.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact(((h.mul (a40 ι₀ x a.e)).mul (a40 ι₀ x (a.p i))).mul
    (a40 ι₀ x (l.err^2))).weaken (by omega)
 have pay:=b.paid_entry e wn x 1 (by decide) g h z
 unfold v4 mult at pay
 omega
theorem sharedC(e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (wn:w≠0)(x:L₀)(gg:0< rootMultiplicity x (a.χ.map ι₀))
  (hh:0< rootMultiplicity x (f.H.map ι₀)\/0< rootMultiplicity x (a.e.map ι₀)) :
  1<=rootMultiplicity x (w.map ι₀):=by
 obtain⟨i,pn,pu⟩:=a.alive x
 obtain⟨v,hv⟩:=b.entry e i i
 have g:At4 ι₀ x a.χ 1:=by intro nz;unfold v4 mult;omega
 have h:At4 ι₀ x (f.H*a.e) 1:=by
  intro nz
  rw[vmul ι₀ x f.hn a.en]
  unfold v4 mult
  omega
 have d:At4 ι₀ x a.Δ 1:=((a40 ι₀ x (a.g^3)).mul g).weaken (by omega)
 have pay:At4 ι₀ x (a.p i*(a.p i)^2*w) 1:=by
  rw[hv]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact((d.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact((h.mul (a40 ι₀ x (a.p i))).mul (a40 ι₀ x ((b.zz i)^2))).weaken (by omega)
  ·exact(((a40 ι₀ x (a.g*a.d i)).mul d).mul (a40 ι₀ x (b.zz i))).weaken (by omega)
 have o:=pay (mul_ne_zero (mul_ne_zero pn (pow_ne_zero _ pn)) wn)
 rw[vmul ι₀ x (mul_ne_zero pn (pow_ne_zero _ pn)) wn,
  vmul ι₀ x pn (pow_ne_zero _ pn),vpow ι₀ x pn,pu] at o
 simp only[zero_mul,add_zero,zero_add,mul_zero] at o
 unfold v4 mult at o
 omega
theorem uDK6(e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (wn:w≠0)(x:L₀)(gg:0< rootMultiplicity x (a.g.map ι₀))
  (hh:0< rootMultiplicity x (f.H.map ι₀)\/0< rootMultiplicity x (a.e.map ι₀)) :
  1<=rootMultiplicity x (w.map ι₀):=by
 obtain⟨i,pn,pu⟩:=a.alive x
 obtain⟨v,hv⟩:=b.entry e i i
 have g:At4 ι₀ x a.g 1:=by intro nz;unfold v4 mult;omega
 have h:At4 ι₀ x (f.H*a.e) 1:=by
  intro nz
  rw[vmul ι₀ x f.hn a.en]
  unfold v4 mult
  omega
 have d:At4 ι₀ x a.Δ 1:=((g.pow 3).mul (a40 ι₀ x a.χ)).weaken (by norm_num)
 have pay:At4 ι₀ x (a.p i*(a.p i)^2*w) 1:=by
  rw[hv]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact((d.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact((h.mul (a40 ι₀ x (a.p i))).mul (a40 ι₀ x ((b.zz i)^2))).weaken (by omega)
  ·exact(((a40 ι₀ x (a.g*a.d i)).mul d).mul (a40 ι₀ x (b.zz i))).weaken (by omega)
 have o:=pay (mul_ne_zero (mul_ne_zero pn (pow_ne_zero _ pn)) wn)
 rw[vmul ι₀ x (mul_ne_zero pn (pow_ne_zero _ pn)) wn,
  vmul ι₀ x pn (pow_ne_zero _ pn),vpow ι₀ x pn,pu] at o
 simp only[zero_mul,add_zero,zero_add,mul_zero] at o
 unfold v4 mult at o
 omega
theorem odd(e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (s:∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)(wn:w≠0)
  (x:L₀)(gg:rootMultiplicity x (a.g.map ι₀)%2=1)
  (cc:rootMultiplicity x (a.χ.map ι₀)=0) :
  2<=rootMultiplicity x (w.map ι₀):=by
 by_cases hh:0< rootMultiplicity x (f.H.map ι₀)
 ·exact le_trans (by decide:2<=3) (b.shared e wn x (by omega) hh)
 have g:At4 ι₀ x a.g 1:=by intro nz;unfold v4 mult;omega
 have d:At4 ι₀ x a.Δ 3 :=
  ((g.pow 3).mul (a40 ι₀ x a.χ)).weaken (by norm_num)
 have hv:v4 ι₀ x f.H=0:=by unfold v4 mult;omega
 have z (i:Bool):At4 ι₀ x (b.zz i) 1:=by
  have aa:At4 ι₀ x (b.A i) 1:=by
   intro an
   obtain⟨n,en⟩:=s i
   have nn:n≠0:=by
    intro h
    exact(mul_ne_zero (mul_ne_zero a.gn a.χn) an) (en.trans (by simp[h]))
   have va:=congrArg (v4 ι₀ x) en
   rw[vmul ι₀ x (mul_ne_zero a.gn a.χn) an,vmul ι₀ x a.gn a.χn,vpow ι₀ x nn] at va
   unfold v4 mult at va ⊢
   omega
  have bzz:At4 ι₀ x (f.H^2*b.zz i) 1:=by
   have showz:f.H^2*b.zz i=b.A i+a.Δ*(msg47 f i)^2:=by
    rw[b.low]
    linear_combination -(a.Δ*(msg47 f i)^2)*CharTwo.two_eq_zero (R:=K[X])
   rw[showz]
   exact aa.add ((d.mul (a40 ι₀ x ((msg47 f i)^2))).weaken (by omega))
  intro zn
  have order:=bzz (mul_ne_zero (pow_ne_zero 2 f.hn) zn)
  rw[vmul ι₀ x (pow_ne_zero _ f.hn) zn,vpow ι₀ x f.hn,hv] at order
  simpa using order
 have pay:=b.paid_entry e wn x 0 (by decide) g (a40 ι₀ x f.H) z
 unfold v4 mult at pay
 omega
end Project
end Duo47
end ubr
end
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace udK
variable {f}(s:f.udK)
theorem uAcp(κ M P:K[X])(mh:hasseDeriv 2 M=κ*M.derivative) :
  M*L κ (M^3*P)+M.derivative*(M^3*P).derivative=M^4*L κ P:=by
 rw[show M^3=M^2*M by ring]
 unfold L
 simp only[unR,ulk,mh,derivative_mul,uc9,zero_mul,zero_add]
 linear_combination (M^2*M.derivative^2*P+M^3*M.derivative*P.derivative +
   κ*M^3*M.derivative*P)*CharTwo.two_eq_zero (R:=K[X])
theorem cubic_flat(κ M P t V e n:K[X])(mh:hasseDeriv 2 M=κ*M.derivative)
  (h:M^3*P=n^4+t^2*e^4*V) :
  M^4*L κ P=M*L κ (t^2*e^4*V)+M.derivative*(t^2*e^4*V).derivative:=by
 rw[<-uAcp κ M P mh,h,L,map_add,uku,derivative_add,ufG,
   zero_add,zero_add]
 rfl
theorem delta_row(κ M e h t v:K[X])(mh:hasseDeriv 2 M=κ*M.derivative) :
  L κ (M*h^4+t^2*(e*v))=t.derivative^2*e*v+t^2*L κ (e*v):=by
 unfold L
 simp only[map_add,unR,ulk,uku,mh,derivative_mul,
  ufG,uc9,mul_zero,zero_mul,add_zero,zero_add]
 linear_combination κ*M.derivative*h^4*CharTwo.two_eq_zero (R:=K[X])
end udK
end
end ubr
section
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Rank3
section
variable {F:Type*} [Field F] [CharP F 2]
theorem L_four(κ P Q:F[X]):L κ (P^4*Q)=P^4*L κ Q:=by
 rw[L,L,unR,uku,derivative_mul,ufG]
 ring
theorem L_map(i:K→+*F)(κ P:K[X]) :
  (L κ P).map i=L (κ.map i) (P.map i):=by
 rw[L,L,Polynomial.map_add,Polynomial.map_mul,hasseDeriv_map,derivative_map]
theorem L_third(κ:F[X])(x:F)(R:F[X])
  (zero:L κ ((X-C x)^3*R)=0):(X-C x)∣R:=by
 let z:=X-C x
 have zn:z≠0:=X_sub_C_ne_zero x
 have zd:z.derivative=1:=by unfold z;simp
 have eq:z*R+z^2*L κ (z*R)=0:=by
  change L κ (z^3*R)=0 at zero
  rw[show z^3*R=z^2*(z*R) by ring,L,unR,ulk,derivative_mul (f:=z^2),
   uc9,zd] at zero
  unfold L
  linear_combination zero
 have div:z^2∣z*R :=
  ⟨-L κ (z*R),by rw[mul_neg];exact eq_neg_of_add_eq_zero_left eq⟩
 rw[pow_two,mul_dvd_mul_iff_left zn] at div
 exact div
theorem L_residue(κ P:F[X])(x:F)(pn:P≠0)(zero:L κ P=0) :
  rootMultiplicity x P%4≠3:=by
 intro o
 let r:=rootMultiplicity x P/4
 let z:=X-C x
 have m:rootMultiplicity x P=4*r+3:=by unfold r;omega
 obtain⟨R,e⟩:=pow_rootMultiplicity_dvd P x
 rw[m,pow_add,mul_comm 4 r,pow_mul,mul_assoc] at e
 have zn:=X_sub_C_ne_zero x
 rw[e,L_four] at zero
 have q:=(mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ (pow_ne_zero _ zn))
 obtain⟨T,eq⟩:=L_third κ x R q
 have d:4*r+4<=rootMultiplicity x P:=by
  apply(le_rootMultiplicity_iff pn).mpr
  refine⟨T,?_⟩
  rw[e,eq,pow_add,mul_comm 4 r,pow_mul]
  ring
 omega
theorem uBT5(i:K→+*F)(x:F){κ P:K[X]}{n:ℤ}
  (h:At4 i x P n)(hn:0<=n)(hd:n%4=0) :
  At4 i x (L κ P) n/\At4 i x P.derivative n:=by
 by_cases zero:P=0
 ·subst P;simp[L,At4]
 let m:=n.toNat/4
 have m0:n=((m*4:ℕ):ℤ):=by unfold m;omega
 have a:m*4<=rootMultiplicity x (P.map i):=by
  have d:=h zero
  unfold v4 mult at d
  omega
 obtain⟨Q,e⟩:=(le_rootMultiplicity_iff (mapN i zero)).mp a
 rw[pow_mul] at e
 constructor
 ·intro ln
  rw[m0,v4,mult,Int.ofNat_le]
  apply(le_rootMultiplicity_iff (mapN i ln)).mpr
  rw[L_map,e,L_four,pow_mul]
  exact dvd_mul_right _ _
 ·intro dn
  rw[m0,v4,mult,Int.ofNat_le]
  apply(le_rootMultiplicity_iff (mapN i dn)).mpr
  rw[<-derivative_map,e,derivative_mul,ufG,zero_mul,zero_add,pow_mul]
  exact dvd_mul_right _ _
end
section
open ubr.udK
variable {F:Type*} [Field F] [CharP F 2](i:K→+*F)(x:F)
theorem atL(κ P:K[X]){d:ℤ}(h:At4 i x P d):At4 i x (L κ P) (d-2):=by
 apply At4.add
 ·exact(h.hasse 2).weaken (by omega)
 ·exact((a40 i x κ).mul h.deriv).weaken (by omega)
theorem delta4{κ E y:K[X]}(mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (n:L κ E≠0){k:ℤ}(h:At4 i x (Ndom^3*E+y^4) k) :
  k-2+v4 i x Ndom<=4*v4 i x Ndom+v4 i x (L κ E) /\
  (0<=k->k%4=0->k<=4*v4 i x Ndom+v4 i x (L κ E)):=by
 let R:=Ndom^3*E+y^4
 have eq:Ndom^4*L κ E=Ndom*L κ R+Ndom.derivative*R.derivative:=by
  rw[<-uAcp κ Ndom E mh]
  unfold R L
  rw[map_add,uku,derivative_add,ufG,add_zero,add_zero]
 have nod:=vnode i x
 have nd:=vnn i x Ndom
 have lift (b:ℤ)(j:At4 i x (L κ R) (b-v4 i x Ndom))(p:At4 i x R.derivative b) :
   b<=4*v4 i x Ndom+v4 i x (L κ E):=by
  have e:At4 i x (Ndom^4*L κ E) b:=by
   rw[eq]
   exact(((a4 i x Ndom).mul j).weaken (by omega)).add
    (((a40 i x Ndom.derivative).mul p).weaken (by omega))
  have v:=e (mul_ne_zero (pow_ne_zero _ ndomN) n)
  rw[vmul i x (pow_ne_zero _ ndomN) n,vpow i x ndomN] at v
  exact v
 refine⟨lift _ ((atL i x κ _ h).weaken (by omega)) (h.deriv.weaken (by omega)),?_⟩
 intro hn hd
 obtain⟨l,r⟩:=uBT5 i x (κ:=κ) h hn hd
 exact lift _ (l.weaken (by omega)) r
private theorem uBkz(h l g e w c n b:ℤ)
  (h0:0<=h)(h1:h<=1)(g0:0<=g)(l0:0<=l)(e0:0<=e)(w0:0<=w)(c0:0<=c)(b0:0<=b)
  (node:n=h+l)
  (sharedC:0< c->0< h->1<=w)
  (shared:0< g->0< h->3<=w)(odd:g%2=1->c=0->2<=w)
  (base:3*e-2<=b)(lo:6*g+3*e+4*l+3*c+3*h-2<=4*n+b)
  (strong:(6*g+3*e+4*l+3*c+3*h)%4=0->6*g+3*e+4*l+3*c+3*h<=4*n+b) :
  6*g+e+c<=b+w:=by
 by_cases z:g=0
 ·by_cases cpos:0< c
  ·by_cases hs:0< h
   ·have:=sharedC cpos hs
    omega
   omega
  omega
 by_cases hs:0< h
 ·have:=shared (by omega) hs
  omega
 by_cases ec:0< e+c\/2<=w
 ·omega
 have gn:g%2=0:=by
  by_contra ng
  have:=odd (by omega) (by omega)
  omega
 have ez:e=0:=by omega
 have mod:(6*g+3*e+4*l+3*c+3*h)%4=0:=by
  rw[show 6*g+3*e+4*l+3*c+3*h=4*(3*(g/2)+l) by omega]
  simp
 have:=strong mod
 omega
def u59(H g e:K[X])(A:Finset F):Prop:=
 ∀ y∈A,0<v4 i y H/\0<v4 i y g/\0<v4 i y e
def Low74(l g:K[X])(U:Finset F):Prop:=
 ∀ y∈U,0<v4 i y l/\0<v4 i y g
def uARN(H g e:K[X])(B:Finset F):Prop:=
 ∀ y∈B,0<v4 i y H/\0<v4 i y g/\v4 i y e=0
theorem u0D(A S:Finset F)(sub:A⊆S):
 (∑ y∈S,if y∈A then (1:ℤ) else 0)=(A.card:ℤ):=by
 rw[<-Finset.sum_filter,show S.filter (·∈A)=A from by
  ext y
  simp only[Finset.mem_filter]
  exact⟨And.right,fun h=>⟨sub h,h⟩⟩]
 simp
theorem uAsX(A S:Finset F)(sub:A⊆S):
 (∑ y∈S,if y∈A then (5:ℤ) else 0)=5*(A.card:ℤ):=by
 rw[<-Finset.sum_filter,show S.filter (·∈A)=A from by
  ext y
  simp only[Finset.mem_filter]
  exact⟨And.right,fun h=>⟨sub h,h⟩⟩]
 simp [mul_comm]
theorem sum6x75(A S:Finset F)(sub:A⊆S):
 (∑ y∈S,if y∈A then (8:ℤ) else 0)=8*(A.card:ℤ):=by
 rw[<-Finset.sum_filter,show S.filter (·∈A)=A from by
  ext y
  simp only[Finset.mem_filter]
  exact⟨And.right,fun h=>⟨sub h,h⟩⟩]
 simp [mul_comm]
theorem sumSecondary80(A S:Finset F)(sub:A⊆S):
 (∑ y∈S,if y∈A then (2:ℤ) else 0)=2*(A.card:ℤ):=by
 rw[<-Finset.sum_filter,show S.filter (·∈A)=A from by
  ext y
  simp only[Finset.mem_filter]
  exact⟨And.right,fun h=>⟨sub h,h⟩⟩]
 simp [mul_comm]
private theorem lift80{P y:K[X]}{k:ℤ}(pn:P≠0)
    (h:At4 i x (P+y^4) k)(m:v4 i x P%4=2)(odd:k%2=1):
    At4 i x (P+y^4) (k+1):=by
 have p:At4 i x P (k+1):=by
  intro _
  by_contra! no
  have less:v4 i x P+1<=k:=by omega
  have y0:At4 i x (y^4) (v4 i x P):=by
   have q:=(h.weaken (by omega:v4 i x P<=k)).add (a4 i x P)
   rwa[add_right_comm,CharTwo.add_self_eq_zero,zero_add] at q
  have y1:At4 i x (y^4) (v4 i x P+1):=by
   intro yn
   have y2:=y0 yn
   have yn0:y≠0:=by intro z;simp[z] at yn
   rw[vpow i x yn0] at y2 ⊢
   omega
  have e:=(h.weaken less).add y1
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at e
  have:=e pn
  omega
 have y0:At4 i x (y^4) k:=by
  have q:=h.add (p.weaken (by omega))
  rwa[add_right_comm,CharTwo.add_self_eq_zero,zero_add] at q
 apply p.add
 intro yn
 have y2:=y0 yn
 have yn0:y≠0:=by intro z;simp[z] at yn
 rw[vpow i x yn0] at y2 ⊢
 omega
private theorem delta80{κ E y:K[X]}(mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (n:L κ E≠0){k:ℤ}(h:At4 i x (Ndom^3*E+y^4) k)
  (hit:v4 i x Ndom=1)(hk:0<=k)(ke:k%4=3):
  k+1<=4+v4 i x (L κ E):=by
 have a:At4 i x (Ndom*(Ndom^3*E+y^4)) (k+1):=((a4 i x _).mul h).weaken (by omega)
 have b:=(uBT5 i x (κ:=κ) a (by omega) (by omega)).1
 have z:L κ Ndom=0:=by rw[L,mh,CharTwo.add_self_eq_zero]
 rw[show Ndom*(Ndom^3*E+y^4)=Ndom^4*E+y^4*Ndom by ring,L,map_add,derivative_add,mul_add,
   add_add_add_comm,<-L,<-L,L_four,L_four,z,mul_zero,add_zero] at b
 have q:=b (mul_ne_zero (pow_ne_zero 4 ndomN) n)
 rw[vmul i x (pow_ne_zero 4 ndomN) n,vpow i x ndomN,hit] at q
 simpa using q
theorem uBk0{H l g e w c y κ:K[X]}{A:Finset F}(marks:u59 i H g e A){B:Finset F}(secondary:uARN i H g e B)(hl:H*l=Ndom)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (dv:g^6*e^3*l^4*c^3*H^3*EuclideanDomain.gcd g H∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
  (n:L κ ((g*c)^2*e^3*l*w)≠0)
  (sharedC:0< v4 i x c->0< v4 i x H->1<=v4 i x w)
  (marked:0<v4 i x g->0<v4 i x H->0<v4 i x e->6<=v4 i x w)
  (shared:0< v4 i x g->0< v4 i x H->3<=v4 i x w)
  (odd:v4 i x g%2=1->v4 i x c=0->2<=v4 i x w) :
  6*v4 i x g+v4 i x e+v4 i x c+(if x∈A then 8 else 0)+(if x∈B then 2 else 0)<=v4 i x (L κ ((g*c)^2*e^3*l*w))+v4 i x w:=by
 have hn:=left_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have ln:=right_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have node:v4 i x Ndom=v4 i x H+v4 i x l:=by rw[<-hl,vmul i x hn ln]
 have cg:At4 i x (EuclideanDomain.gcd g H) (if x∈A\/x∈B then 1 else 0):=by
  split
  next hit =>
   have both:0<v4 i x H/\0<v4 i x g:=by
    rcases hit with ma|mb
    ·exact⟨(marks x ma).1,(marks x ma).2.1⟩
    exact⟨(secondary x mb).1,(secondary x mb).2.1⟩
   obtain⟨hh,gg⟩:=both
   rw[EuclideanDomain.gcd_eq_gcd_ab]
   exact At4.add ((show At4 i x g 1 from fun _=>gg).mul (a40 i x _) |>.weaken (by omega))
     ((show At4 i x H 1 from fun _=>hh).mul (a40 i x _) |>.weaken (by omega))
  next=>exact a40 _ _ _
 have d:At4 i x (Ndom^3*((g*c)^2*e^3*l*w)+y^4) (6*v4 i x g+3*v4 i x e+4*v4 i x l+3*v4 i x c+3*v4 i x H+(if x∈A\/x∈B then 1 else 0)):=by
  obtain⟨r,re⟩:=dv
  rw[re]
  exact((((((((a4 i x g).pow 6).mul ((a4 i x e).pow 3)).mul ((a4 i x l).pow 4)).mul ((a4 i x c).pow 3)).mul ((a4 i x H).pow 3)).mul cg).mul
   (a40 i x r)).weaken (by omega)
 obtain⟨lo,more⟩:=delta4 i x mh n d
 have a:At4 i x ((g*c)^2*e^3*l*w) (3*v4 i x e):=by
  exact((((a40 i x ((g*c)^2)).mul ((a4 i x e).pow 3)).mul (a40 i x l)).mul
   (a40 i x w)).weaken (by omega)
 have c0:=vnn i x c
 have g0:=vnn i x g
 have e0:=vnn i x e
 have l0:=vnn i x l
 have h1:=vnode i x
 have hh:=vnn i x H
 by_cases hit:x∈A
 ·obtain⟨h₁,g₁,e₁⟩:=marks x hit
  have w₁:=marked g₁ h₁ e₁
  have nb:x∉B:=by intro h;have:=(secondary x h).2.2;omega
  rw[if_pos hit,if_neg nb]
  have top:x∈A\/x∈B:=.inl hit
  rw[if_pos top] at lo d
  have w0:=vnn i x w
  have node1:v4 i x Ndom=1:=by omega
  by_contra! bad
  have ex:v4 i x e=1:=by omega
  have cx:v4 i x c=0:=by omega
  have wx:v4 i x w=6:=by omega
  have lx:v4 i x l=0:=by omega
  have hx:v4 i x H=1:=by omega
  rw[ex,cx,lx,hx] at d
  by_cases even:v4 i x g%2=0
  ·have b:=delta80 i x mh n d node1 (by omega) (by omega)
   omega
  have nn:(g*c)^2*e^3*l*w≠0:=by intro z;apply n;rw[z];simp[L]
  have wn:=right_ne_zero_of_mul nn
  have sl:=left_ne_zero_of_mul nn
  have nl:=right_ne_zero_of_mul sl
  have pe:=left_ne_zero_of_mul sl
  have cg2:=left_ne_zero_of_mul pe
  have e3:=right_ne_zero_of_mul pe
  have ne:e≠0:=by intro z;simp[z] at e3
  have gc:g*c≠0:=by intro z;simp[z] at cg2
  have mul:Ndom^3*((g*c)^2*e^3*l*w)≠0:=mul_ne_zero (pow_ne_zero _ ndomN) nn
  have m:v4 i x (Ndom^3*((g*c)^2*e^3*l*w))%4=2:=by
   rw[vmul i x (pow_ne_zero 3 ndomN) nn,vpow i x ndomN,vmul i x sl wn,vmul i x pe nl,
     vmul i x cg2 e3,vpow i x gc,vpow i x ne,vmul i x (left_ne_zero_of_mul gc) (right_ne_zero_of_mul gc)]
   omega
  have q:=lift80 i x mul d m (by omega)
  have u:=(delta4 i x mh n q).1
  omega
 rw[if_neg hit,add_zero]
 by_cases second:x∈B
 ·obtain⟨h₁,g₁,e₁⟩:=secondary x second
  have w₁:=shared g₁ h₁
  have top:x∈A\/x∈B:=.inr second
  rw[if_pos top] at lo
  rw[if_pos second]
  omega
 have low:¬(x∈A\/x∈B):=by simp[hit,second]
 rw[if_neg low,add_zero] at lo more
 rw[if_neg second,add_zero]
 exact uBkz _ _ _ _ _ _ _ _ (vnn i x H) (by omega) g0 l0 e0 (vnn i x w)
  (vnn i x c) (vnn i x _) node sharedC shared odd (atL i x κ _ a n) (by omega) (more (by omega))
end
end Rank3
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1000000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Rank3
variable {F:Type*} [Field F] [CharP F 2](i:K→+*F)
theorem uAs8(x:F)(e:K[X])(en:e≠0):v4 i x (denominator e)<=1:=by
 by_contra! h
 obtain⟨a,b⟩:=(vtwo i x (uta e en).1).mp h
 obtain⟨u,v,c⟩:=ueT e en
 have t:=congrArg (fun p:K[X]=>(p.map i).eval x) c
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,eval_add,eval_mul,
  a,b,mul_zero,add_zero,eval_one] at t
 exact zero_ne_one t
private theorem denom_dvd{A:Type*} [Field A] [CharP A 2](e:A[X])(en:e≠0) :
  denominator e∣e:=by
 let r:=EuclideanDomain.gcd e e.derivative
 have re:r∣e:=EuclideanDomain.gcd_dvd_left _ _
 have rn:=ne_zero_of_dvd_ne_zero en re
 exact⟨r,by rw[mul_comm];exact(EuclideanDomain.mul_div_cancel' rn re).symm⟩
theorem denom_cost(x:F){H l g e w c κ:K[X]}{A:Finset F}(marks:u59 i H g e A)
  (marked:0<v4 i x g->0<v4 i x H->0<v4 i x e->6<=v4 i x w)
  (shared:0<v4 i x g->0<v4 i x H->3<=v4 i x w)
  (ln:l≠0)(gn:g≠0)(en:e≠0)(wn:w≠0)(cn:c≠0)
  (zero:L κ ((g*c)^2*e^3*l*w)=0)
  (same:0<v4 i x c->0<v4 i x e->1<=v4 i x w)
  (odd:v4 i x g%2=1->v4 i x c=0->2<=v4 i x w) :
  2*v4 i x (denominator e)+(if x∈A then 5 else 0)<=v4 i x e+v4 i x l+v4 i x w:=by
 have d0:=vnn i x (denominator e)
 have d1:=uAs8 i x e en
 have de:=vdvd i x en (denom_dvd e en)
 have c0:=vnn i x c
 have l0:=vnn i x l
 have w0:=vnn i x w
 by_cases hit:x∈A
 ·obtain⟨h₁,g₁,e₁⟩:=marks x hit
  have w₁:=marked g₁ h₁ e₁
  rw[if_pos hit]
  omega
 rw[if_neg hit,add_zero]
 by_contra! bad
 have cn0:v4 i x c=0:=by by_contra neq;have:=same (by omega) (by omega);omega
 have ne:v4 i x g%2=0:=by
  by_contra h
  have:=odd (by omega) (by omega)
  omega
 have ec:v4 i x e=1:=by omega
 have ln0:v4 i x l=0:=by omega
 have wn0:v4 i x w=0:=by omega
 have p:=mul_ne_zero (pow_ne_zero 2 (mul_ne_zero gn cn)) (pow_ne_zero 3 en)
 have pl:=mul_ne_zero p ln
 have plw:=mul_ne_zero pl wn
 have z:=congrArg (Polynomial.map i) zero
 rw[L_map,Polynomial.map_zero] at z
 have o:=L_residue _ _ x (mapN i plw) z
 have m:v4 i x ((g*c)^2*e^3*l*w)=2*v4 i x g+3:=by
  rw[vmul i x pl wn,vmul i x p ln,vmul i x (pow_ne_zero _ (mul_ne_zero gn cn))
   (pow_ne_zero _ en),vpow i x (mul_ne_zero gn cn),vpow i x en,vmul i x gn cn]
  omega
 unfold v4 mult at m ne
 omega
theorem uCEL[IsAlgClosed F]{H l g e w c y κ:K[X]}{A:Finset F}
  (marks:u59 i H g e A){B:Finset F}(secondary:uARN i H g e B)
  (hl:H*l=Ndom)(kd:κ.natDegree<=0)(mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (cap:L κ ((g*c)^2*e^3*l*w)≠0 ->
   (L κ ((g*c)^2*e^3*l*w)).natDegree+w.natDegree<6*g.natDegree+e.natDegree+c.natDegree+8*A.card+2*B.card)
  (dv:g^6*e^3*l^4*c^3*H^3*EuclideanDomain.gcd g H∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
  (sharedC:∀x:F,0< v4 i x c->0< v4 i x H->1<=v4 i x w)
  (marked:∀x:F,0<v4 i x g->0<v4 i x H->0<v4 i x e->6<=v4 i x w)
  (shared:∀x:F,0< v4 i x g->0< v4 i x H->3<=v4 i x w)
  (odd:∀x:F,v4 i x g%2=1->v4 i x c=0->2<=v4 i x w) :
  L κ ((g*c)^2*e^3*l*w)=0:=by
 by_contra ne
 let E:=(g*c)^2*e^3*l*w
 let S:=(g.map i).roots.toFinset∪(e.map i).roots.toFinset∪(c.map i).roots.toFinset∪(A∪B)
 have b:=Finset.sum_le_sum (s:=S) (fun x _=>uBk0 i x marks secondary hl mh dv ne (sharedC x) (marked x) (shared x) (odd x))
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,<-Finset.mul_sum,
   sum6x75 A S (Finset.subset_union_left.trans Finset.subset_union_right),
   sumSecondary80 B S (Finset.subset_union_right.trans Finset.subset_union_right),
   vFull i g S ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left),
   vFull i e S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left),
   vFull i c S (Finset.subset_union_right.trans Finset.subset_union_left)] at b
 have kl:=vSum i (L κ E) S
 have kw:=vSum i w S
 have:=cap ne
 unfold E at kl
 omega
theorem uDCR[IsAlgClosed F]{H l g e w c y κ:K[X]}{A:Finset F}
  (marks:u59 i H g e A){B:Finset F}(secondary:uARN i H g e B)
  {U:Finset F}(low:Low74 i l g U)
  (joint:∀x:F,0<v4 i x g->0<v4 i x e->1<=v4 i x w)
  (hl:H*l=Ndom)(gn:g≠0)(en:e≠0)(wn:w≠0)(cn:c≠0)
  (kd:κ.natDegree<=0)(mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (cap:L κ ((g*c)^2*e^3*l*w)≠0 ->
   (L κ ((g*c)^2*e^3*l*w)).natDegree+w.natDegree<6*g.natDegree+e.natDegree+c.natDegree+8*A.card+2*B.card)
  (wide:e.natDegree+l.natDegree+w.natDegree<2*(denominator e).natDegree+5*A.card+3*B.card+U.card)
  (dv:g^6*e^3*l^4*c^3*H^3*EuclideanDomain.gcd g H∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
  (sharedC:∀x:F,0< v4 i x c->(0< v4 i x H\/0< v4 i x e)->1<=v4 i x w)
  (marked:∀x:F,0<v4 i x g->0<v4 i x H->0<v4 i x e->6<=v4 i x w)
  (shared:∀x:F,0< v4 i x g->0< v4 i x H->3<=v4 i x w)
  (odd:∀x:F,v4 i x g%2=1->v4 i x c=0->2<=v4 i x w):False:=by
 have ln:=right_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have z:=uCEL i marks secondary hl kd mh cap dv (fun x u v=>sharedC x u (.inl v)) marked shared odd
 let S:=(((denominator e).map i).roots.toFinset∪A)∪(B∪U)
 have charge (x:F) :
   2*v4 i x (denominator e)+(if x∈A then 5 else 0)+3*(if x∈B then 1 else 0)+(if x∈U then 1 else 0)<=
   v4 i x e+v4 i x l+v4 i x w:=by
  by_cases hu:x∈U
  ·obtain⟨lu,gu⟩:=low x hu
   have hn:=left_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
   have vh:=vnode i x
   rw[<-hl,vmul i x hn ln] at vh
   have na:x∉A:=by intro h;have:=(marks x h).1;omega
   have nb:x∉B:=by intro h;have:=(secondary x h).1;omega
   have dv0:=vdvd i x en (denom_dvd e en)
   have d1:=uAs8 i x e en
   have wn0:=vnn i x w
   have pay:=joint x gu
   rw[if_neg na,if_neg nb,if_pos hu]
   omega
  rw[if_neg hu,add_zero]
  by_cases hb:x∈B
  ·obtain⟨h₁,g₁,e₁⟩:=secondary x hb
   have ha:x∉A:=by intro he;exact(ne_of_gt (marks x he).2.2) e₁
   have w₁:=shared x g₁ h₁
   have le:=vdvd i x en (denom_dvd e en)
   have ll:=vnn i x l
   rw[if_pos hb,if_neg ha]
   omega
  rw[if_neg hb,mul_zero,add_zero]
  exact denom_cost i x marks (marked x) (shared x) ln gn en wn cn z
    (fun u v=>sharedC x u (.inr v)) (odd x)
 have d:=Finset.sum_le_sum (s:=S) (fun x _=>charge x)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at d
 rw[uAsX A S (Finset.subset_union_right.trans Finset.subset_union_left),
   u0D B S (Finset.subset_union_left.trans Finset.subset_union_right),
   u0D U S (Finset.subset_union_right.trans Finset.subset_union_right),
   vFull i (denominator e) S (Finset.subset_union_left.trans Finset.subset_union_left)] at d
 have he:=vSum i e S
 have hl:=vSum i l S
 have hw:=vSum i w S
 omega
end Rank3
theorem uDCS(H l g e w c y κ:K[X]){A:Finset L₀}
  (marks:Rank3.u59 ι₀ H g e A){B:Finset L₀}(secondary:Rank3.uARN ι₀ H g e B)
  {U:Finset L₀}(low:Rank3.Low74 ι₀ l g U)
  (joint:∀x:L₀,0<rootMultiplicity x (g.map ι₀) ->
    (0<rootMultiplicity x (H.map ι₀)\/0<rootMultiplicity x (e.map ι₀)) ->
    1<=rootMultiplicity x (w.map ι₀))
  (hl:H*l=Ndom)(gn:g≠0)(en:e≠0)(wn:w≠0)(cn:c≠0)
  (kd:κ.natDegree<=0)(mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (cap:L κ ((g*c)^2*e^3*l*w)≠0 ->
   (L κ ((g*c)^2*e^3*l*w)).natDegree+w.natDegree<6*g.natDegree+e.natDegree+c.natDegree+8*A.card+2*B.card)
  (wide:e.natDegree+l.natDegree+w.natDegree<2*(denominator e).natDegree+5*A.card+3*B.card+U.card)
  (dv:g^6*e^3*l^4*c^3*H^3*EuclideanDomain.gcd g H∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
  (sharedC:∀x:L₀,0< rootMultiplicity x (c.map ι₀)->(0< rootMultiplicity x (H.map ι₀)\/0< rootMultiplicity x (e.map ι₀)) ->
   1<=rootMultiplicity x (w.map ι₀))
  (marked:∀x:L₀,0<v4 ι₀ x g->0<v4 ι₀ x H->0<v4 ι₀ x e->6<=v4 ι₀ x w)
  (shared:∀x:L₀,0< rootMultiplicity x (g.map ι₀)->0< rootMultiplicity x (H.map ι₀) ->
   3<=rootMultiplicity x (w.map ι₀))
  (odd:∀x:L₀,rootMultiplicity x (g.map ι₀)%2=1->rootMultiplicity x (c.map ι₀)=0 ->
   2<=rootMultiplicity x (w.map ι₀)):False:=by
 refine Rank3.uDCR ι₀ marks secondary low ?_ hl gn en wn cn kd mh cap wide dv ?_ marked ?_ ?_
 ·intro x gx ex
  have:=joint x
  unfold v4 mult at *
  omega
 ·intro x
  have:=sharedC x
  unfold v4 mult
  omega
 ·intro x
  have:=shared x
  unfold v4 mult
  omega
 ·intro x
  have:=odd x
  unfold v4 mult
  omega
end
section
set_option maxHeartbeats 850000
namespace ubr
open V47
variable {S:Finset K}{q:ℕ}{f:ubr S q}
namespace Duo47
variable (a:Duo47 f)
section
structure Tangent (l:a.Link) where
 s:K[X]
 n:Vec
 sn:s≠0
 deriv:(a.p false*a.p true).derivative=s^2
 nd:∀ i,(a.g*a.p i*l.L).derivative=n i^2
namespace Link
variable {a}(l:a.Link)
theorem tangent(nz:(a.p false*a.p true).derivative≠0):Nonempty (a.Tangent l):=by
 obtain⟨s,hs⟩:=(uiP _).mp (ukK (a.p false*a.p true))
 have sn:s≠0:=by intro z;rw[hs,z,zero_pow (by decide:(2:ℕ)≠0)] at nz;exact nz rfl
 have sqd (i:Bool):∃n:K[X],(a.g*a.p i*l.L).derivative=n^2 :=
  (uiP _).mp (ukK _)
 choose n hn using sqd
 exact⟨s,n,sn,hs,hn⟩
end Link
namespace Tangent
variable {a}{l:a.Link}(b:a.Tangent l)
noncomputable def T:=a.g*b.s
theorem tn:b.T≠0:=mul_ne_zero a.gn b.sn
theorem sd:b.s.natDegree<=ht a.p:=by
 have u:=(natDegree_derivative_le (a.p false*a.p true)).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 rw[b.deriv,natDegree_pow] at u
 have:=at_le a.p false
 have:=at_le a.p true
 omega
theorem td:b.T.natDegree<=a.g.natDegree+ht a.p :=
 natDegree_mul_le.trans (Nat.add_le_add_left b.sd _)
theorem ns(i:Bool) :
  2*(b.n i).natDegree<=a.g.natDegree+ht a.p+l.L.natDegree:=by
 have u:=(natDegree_derivative_le (a.g*a.p i*l.L)).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 rw[b.nd,natDegree_pow] at u
 exact u.trans (Nat.add_le_add_right
  (natDegree_mul_le.trans (Nat.add_le_add_left (at_le _ _) _)) _)
theorem sumD(p:Vec)(z:K[X]) :
  det p (fun i=>(p i*z).derivative)=(p false*p true).derivative*z:=by
 unfold det
 simp only[derivative_mul]
 linear_combination p false*p true*z.derivative*CharTwo.two_eq_zero (R:=K[X])
theorem nsum:det a.p (V47.sq b.n)=a.g*b.s^2*l.L:=by
 have e:V47.sq b.n=(fun i=>(a.p i*(a.g*l.L)).derivative):=by
  funext i
  change b.n i^2=_
  rw[<-b.nd,mul_right_comm,mul_comm (a.g*l.L)]
 rw[e,sumD,b.deriv]
 ring
noncomputable def R (l:a.Link):Vec:=fun i=>(a.g*a.p i*l.err).derivative
theorem rsum:det a.p (R l)=b.T*b.s*l.err:=by
 have e:R l=(fun i=>(a.p i*(a.g*l.err)).derivative):=by
  funext i
  rw[R,mul_right_comm,mul_comm (a.g*l.err)]
 rw[e,sumD,b.deriv,T]
 ring
theorem prodB(i:Bool):a.p i*a.B=
  (a.p false*a.p true)*(msg47 f i)^2+(a.p i*msg47 f (!i))^2:=by
 unfold B det V47.sq
 cases i<;>simp only[Bool.not_true,Bool.not_false]<;>ring
theorem shift(i:Bool) :
  b.n i^2=b.T^2*(msg47 f i)^2+f.H^2*R l i:=by
 have e:a.g*a.p i*l.L=a.g^2*(a.p i*a.B)+(a.g*a.p i*l.err)*f.H^2:=by
  rw[l.low];ring
 rw[<-b.nd,e,prodB,map_add,derivative_mul,uc9,zero_mul,zero_add,
  map_add,uc9,add_zero,derivative_mul,uc9,mul_zero,
  add_zero,b.deriv,derivative_mul,uc9,mul_zero,add_zero]
 unfold T R
 ring
end Tangent
end
namespace Tangent
variable {a}{l:a.Link}(b:a.Tangent l)
section
noncomputable def A:Mat:=fun i j =>
 b.T^4*a.M i j+a.e*a.p j*(b.n i)^4+f.H*(a.g*a.d i)*b.T^2*(b.n j)^2
theorem row_zero(i:Bool):det a.p (b.A i)=0:=by
 have h:det a.p (a.M i)=f.H*a.d i*l.L:=l.rel i
 have k:=b.nsum
 unfold det V47.sq at k
 unfold det at h
 unfold det A
 unfold T
 linear_combination
  (a.g*b.s)^4*h+f.H*(a.g*a.d i)*(a.g*b.s)^2*k +
  (a.p true*a.e*a.p false*b.n i^4+f.H*a.d i*l.L*(a.g*b.s)^4)*CharTwo.two_eq_zero (R:=K[X])
theorem shift4(i:Bool) :
  b.n i^4=b.T^4*(msg47 f i)^4+f.H^4*(R l i)^2:=by
 rw[show b.n i^4=(b.n i^2)^2 by ring,b.shift,add_pow_char _ _ 2];ring
theorem project(i j:Bool):∃ z:K[X],
  b.A i j=f.H^3*(b.T^4*z+f.H*a.e*a.p j*(R l i)^2+a.g*a.d i*b.T^2*R l j):=by
 obtain⟨z,eq⟩:=a.jet i j
 refine⟨z,?_⟩
 unfold A M
 rw[b.shift4,b.shift]
 linear_combination b.T^4*eq
theorem extract:∃ W:Vec,∀i j,b.A i j=f.H^3*a.p j*W i:=by
 have single (i:Bool):∃r:K[X],∀j,b.A i j=f.H^3*a.p j*r:=by
  obtain⟨k,hk⟩:=a.pp.factor (b.row_zero i)
  have div:f.H^3∣k:=by
   apply a.pp.remove
   intro j
   rw[<-hk]
   obtain⟨z,w⟩:=b.project i j
   rw[w]
   exact dvd_mul_right _ _
  obtain⟨r,hr⟩:=div
  exact⟨r,fun j=>by rw[hk,hr];ring⟩
 choose W h using single
 exact⟨W,h⟩
theorem reduceW{W:Vec}(e:∀i j,b.A i j=f.H^3*a.p j*W i)
  (i j:Bool):b.T^2∣a.p j*W i-f.H*a.e*a.p j*(R l i)^2:=by
 obtain⟨z,h⟩:=b.project i j
 rw[e,mul_assoc] at h
 have k:=mul_left_cancel₀ (pow_ne_zero _ f.hn) h
 refine⟨b.T^2*z+a.g*a.d i*R l j,?_⟩
 linear_combination k
theorem divW{W:Vec}(e:∀i j,b.A i j=f.H^3*a.p j*W i) :
  b.T^2∣det (V47.sq a.p) W:=by
 apply a.pp.remove
 intro j
 obtain⟨u,h⟩:=b.reduceW e false j
 obtain⟨v,k⟩:=b.reduceW e true j
 have rr:=congrArg (fun x:K[X]=>x^2) b.rsum
 unfold det at rr
 rw[add_pow_char _ _ 2] at rr
 refine⟨(a.p true)^2*u+(a.p false)^2*v+f.H*a.e*a.p j*(b.s*l.err)^2,?_⟩
 unfold det V47.sq
 linear_combination a.p true^2*h+a.p false^2*k+f.H*a.e*a.p j*rr
end
section
theorem contracted{W:Vec}(e:∀i j,b.A i j=f.H^3*a.p j*W i)
  {U:K[X]}(hu:det (V47.sq a.p) W=b.T^2*U)(j:Bool) :
  f.H^3*a.p j*U =
   b.T^2*det (V47.sq a.p) (col a.M j)+a.e*a.p j*b.s^2*l.L^2+
   f.H*a.g*det (V47.sq a.p) a.d*(b.n j)^2:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 b.tn)
 have h:=e false j
 have k:=e true j
 have nd:=congrArg (fun x:K[X]=>x^2) b.nsum
 unfold det V47.sq at hu nd ⊢
 rw[add_pow_char _ _ 2] at nd
 unfold A at h k
 unfold col
 unfold T at h k hu ⊢
 linear_combination -(a.p true)^2*h-(a.p false)^2*k-f.H^3*a.p j*hu+a.e*a.p j*nd
private theorem three_lt{x y z:K[X]}{n:ℕ}
  (a:x.natDegree< n)(b:y.natDegree< n)(c:z.natDegree< n) :
  (x+y+z).natDegree< n :=
 (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt a b)) c)
private theorem mult4(x y z w:K[X]) :
  (x*y*z*w).natDegree<=x.natDegree+y.natDegree+z.natDegree+w.natDegree :=
 natDegree_mul_le.trans (Nat.add_le_add_right
  (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)) _)
set_option maxHeartbeats 2600000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
private theorem uBOr(hard:f.Hard)(hq:q=1\/q=2)(hs:100000000<=S.card)
   (bn:∀ z∈S,f.b z≠0)(P:K[X])
   (tiny:∀ x:L₀,v4 ι₀ x f.H=1->2<=v4 ι₀ x a.g->1<=v4 ι₀ x a.e->4<=v4 ι₀ x P):
   2*(a.e.natDegree+ht a.p+1768213)+2*(2097152-f.H.natDegree)/5<=2*(f.H.natDegree+ht a.d)+(P.natDegree/2) /\
   2*a.g.natDegree+3*(2097152-f.H.natDegree)/5<=661000+(P.natDegree/2) /\
   ht a.p+1768213<=f.H.natDegree:=by
 obtain⟨_,_,r,costs⟩:=hard
 have card:=a.t.card
 obtain⟨J,sub,sz,cp⟩:=udK.uAUG f.hn a.pp hq a.t.I₀
 have gd:=a.dg
 have hu:=f.hu
 have js:4<=J.card:=by omega
 have paired (z:K)(hz':z∈J):
    2*(a.e.natDegree+(atx a.p (zc47 q z)).natDegree+1768213)+2*(2097152-f.H.natDegree)/5<=2*(f.H.natDegree+ht a.d)+(P.natDegree/2) /\
    2*(a.g.natDegree+(atx a.d ((zc47 q z)^2)).natDegree)+3*(2097152-f.H.natDegree)/5<=661000+(P.natDegree/2)+2*ht a.d /\
    (atx a.p (zc47 q z)).natDegree+1768213<=f.H.natDegree:=by
  have hz:=sub hz'
  have mem:=a.t.sub hz
  obtain⟨u,ha,hb,_⟩:=a.factored z hz
  obtain⟨_,D,s,fa,fb,_,hh,cap,_⟩:=costs z mem
  have az:=f.an z mem
  have bz:=bn z mem
  have be:D.gj 1≠0:=by rw[<-fb];exact mul_ne_zero f.hn bz
  rw[ha] at az
  rw[hb] at bz
  have un:=left_ne_zero_of_mul (left_ne_zero_of_mul az)
  let R:=atx a.d ((zc47 q z)^2)
  have rn:R≠0:=right_ne_zero_of_mul bz
  let F:=loc (Frame.ueZ D)
  let J:=(F.map ι₀).roots.toFinset
  have hd:F∣f.H:=by
   rw[hh]
   apply Finset.prod_dvd_prod_of_subset
   intro j hj
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_trans (by decide:2<=3) (Finset.mem_filter.mp hj).2⟩
  have point (x:L₀)(_hx:x∈J):
     4*v4 ι₀ x F<=4*v4 ι₀ x u+4*v4 ι₀ x R+v4 ι₀ x P /\
     v4 ι₀ x F<=v4 ι₀ x u+v4 ι₀ x a.e:=by
   have pv:=vnn ι₀ x P
   have rv:=vnn ι₀ x R
   have ev:=vnn ι₀ x a.e
   have uv:=vnn ι₀ x u
   by_cases hit:0<v4 ι₀ x F
   case neg=>constructor<;>omega
   have tv:=Frame.ukH ι₀ x hit
   change v4 ι₀ x Ndom=1/\v4 ι₀ x F=1 at tv
   have hpos:=hit.trans_le (vdvd ι₀ x f.hn hd)
   have hlim:=vdvd ι₀ x ndomN (show f.H∣Ndom by rw[<-r.hl];exact dvd_mul_right _ _)
   have h1:v4 ι₀ x f.H=1:=by omega
   obtain⟨j,hj,hj'⟩:=vloc (A:=Frame.ueZ D) ι₀ x hit
   obtain⟨_,_,b1,a1⟩:=Frame.u5U (S:=s) ι₀ x be j hj' (Finset.mem_filter.mp hj).2
   have bx:D.gj 1=f.H*(u*a.g*R):=by rw[<-fb,hb]
   rw[bx,vmul ι₀ x f.hn bz,vmul ι₀ x (mul_ne_zero un a.gn) rn,vmul ι₀ x un a.gn] at b1
   have gh:=(vroot ι₀ x f.hn).mp hpos
   have pu:((atx a.p (zc47 q z)).map ι₀).eval x≠0:=by
    intro h
    obtain⟨α,β,eq⟩:=(show IsCoprime f.H (atx a.p (zc47 q z)) from cp z hz')
    have l:=congrArg (fun t:K[X]=>(t.map ι₀).eval x) eq
    simp[gh,h] at l
   have pn:=right_ne_zero_of_mul az
   rw[<-fa,ha,vmul ι₀ x (mul_ne_zero un a.en) pn,vmul ι₀ x un a.en,vunit ι₀ x pu] at a1
   refine⟨?_,by omega⟩
   by_cases hg:2<=v4 ι₀ x a.g
   ·by_cases ud:0<v4 ι₀ x u
    ·omega
    have:=tiny x h1 hg (by omega)
    omega
   omega
  have bound:=Finset.sum_le_sum (s:=J) (fun x hx=>(point x hx).1)
  have rootCount73:=Finset.sum_le_sum (s:=J) (fun x hx=>(point x hx).2)
  rw[Finset.sum_add_distrib,vFull ι₀ F J Finset.Subset.rfl] at rootCount73
  have ed:=vSum ι₀ a.e J
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum,vFull ι₀ F J Finset.Subset.rfl] at bound
  have upd:=vSum ι₀ u J
  have rd:=vSum ι₀ R J
  have pd:=vSum ι₀ P J
  have fd:F.natDegree=D.n3:=Frame.urk
  have dx:R.natDegree<=ht a.d:=atx_deg a.d (show ((zc47 q z)^2).natDegree=0 by rw[natDegree_pow,upZ])
  have low:=congrArg natDegree hh
  rw[loc_deg,uk0] at low
  have size:=D.n_sum_eq_N
  norm_num[N] at size
  have price:=cap.2.2.2.1
  have cost:=(degABC D).1
  rw[<-fa,ha,natDegree_mul (mul_ne_zero un a.en) (right_ne_zero_of_mul az),natDegree_mul un a.en] at cost
  have span76:=cap.2.1.1
  have upper:=cap.1
  have deg:=(degABC D).2.1
  rw[<-fb,hb,natDegree_mul f.hn bz,natDegree_mul (mul_ne_zero un a.gn) rn,natDegree_mul un a.gn] at deg
  unfold R at dx rd bound deg
  norm_num[wY] at deg
  have width:=cap.2.2.2.2.2.1.2.1
  have span2:=cap.2.1.2
  have paidJoint80:10*ub2.cost D+13*(D.n0+D.n1)<=3304990+10*D.n3:=by
   clear*-width price span2 upper
   omega
  have first80:10*ub2.cost D+12*(D.n0+D.n1)<=3289390+10*D.n3:=by
   clear*-upper width
   omega
  clear*-paidJoint80 first80 bound upd rd pd fd dx low size cost deg rootCount73 ed
  refine⟨?_,?_,?_⟩<;>omega
 refine⟨?_,?_,?_⟩
 ·obtain⟨z,hz,px⟩:=ht_point a.p hq js false
  change ht a.p<=(atx a.p (zc47 q z)).natDegree at px
  have px2:=(paired z hz).1
  exact(Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.add_le_add_left px _) _)) _).trans px2
 ·obtain⟨z,hz,dx⟩:=ht_point a.d hq js true
  change ht a.d<=(atx a.d ((zc47 q z)^2)).natDegree at dx
  have dx2:=(paired z hz).2.1
  clear*-dx dx2
  omega
 ·obtain⟨z,hz,px⟩:=ht_point a.p hq js false
  change ht a.p<=(atx a.p (zc47 q z)).natDegree at px
  have pc:=(paired z hz).2.2
  omega
private theorem uBAS(x:L₀)(hh:v4 ι₀ x f.H=1)(hg:2<=v4 ι₀ x a.g)(i:Bool):
    At4 ι₀ x (b.n i^2) 2:=by
 have hv:At4 ι₀ x f.H 1:=fun _=>hh.ge
 have gv:At4 ι₀ x a.g 2:=fun _=>hg
 have tv:At4 ι₀ x b.T 2:=gv.mul (a40 _ _ b.s)
 rw[b.shift]
 exact(((tv.pow 2).mul (a40 _ _ _)).weaken (by decide)).add
    (((hv.pow 2).mul (a40 _ _ _)).weaken (by decide))
private theorem uCc2{W:Vec}(e:∀i j,b.A i j=f.H^3*a.p j*W i)
  {U:K[X]}(hu:det (V47.sq a.p) W=b.T^2*U)(un:U≠0)
  (x:L₀)(hh:v4 ι₀ x f.H=1)(hg:2<=v4 ι₀ x a.g)(he:1<=v4 ι₀ x a.e):2<=v4 ι₀ x U:=by
 obtain⟨j,pn,p0⟩:=a.alive x
 have hv:At4 ι₀ x f.H 1:=fun _=>hh.ge
 have gv:At4 ι₀ x a.g 2:=fun _=>hg
 have ev:At4 ι₀ x a.e 1:=fun _=>he
 have tv:At4 ι₀ x b.T 2:=gv.mul (a40 _ _ b.s)
 have lv:At4 ι₀ x l.L 2:=by
  rw[l.low]
  exact(gv.mul (a40 _ _ _)).add (((hv.pow 2).mul (a40 _ _ _)).weaken (by decide))
 have mv (i:Bool):At4 ι₀ x (a.M i j) 1:=by
  obtain⟨zM,ze⟩:=a.jet i j
  have eq:a.M i j=f.H^3*zM+a.e*a.p j*(msg47 f i)^4+f.H*(a.g*a.d i)*(msg47 f j)^2:=by
   unfold M
   rw[<-ze]
   linear_combination -(a.e*a.p j*(msg47 f i)^4+f.H*(a.g*a.d i)*(msg47 f j)^2)*CharTwo.two_eq_zero (R:=K[X])
  rw[eq]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact((hv.pow 3).mul (a40 _ _ _)).weaken (by decide)
  ·exact((ev.mul (a40 _ _ _)).mul (a40 _ _ _)).weaken (by decide)
  ·exact((hv.mul (a40 _ _ _)).mul (a40 _ _ _)).weaken (by decide)
 have cv:At4 ι₀ x (det (V47.sq a.p) (col a.M j)) 1:=by
  unfold det col
  exact At4.add (((a40 _ _ _).mul (mv false)).weaken (by decide))
    (((a40 _ _ _).mul (mv true)).weaken (by decide))
 have high:At4 ι₀ x (f.H^3*a.p j*U) 5:=by
  rw[b.contracted e hu j]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact((tv.pow 2).mul cv).weaken (by decide)
  ·exact(((ev.mul (a40 _ _ _)).mul (a40 _ _ _)).mul (lv.pow 2)).weaken (by decide)
  ·exact((((hv.mul gv).mul (a40 _ _ _)).mul (b.uBAS x hh hg j))).weaken (by decide)
 have vt:=high (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 f.hn) pn) un)
 rw[vmul ι₀ x (mul_ne_zero (pow_ne_zero 3 f.hn) pn) un,vmul ι₀ x (pow_ne_zero 3 f.hn) pn,
   vpow ι₀ x f.hn,hh,p0] at vt
 norm_num at vt
 omega
include b in
private theorem uCc3{W:Vec}(e:∀i j,b.A i j=f.H^3*a.p j*W i)
   {w:K[X]}(ew:∀i,W i=(V47.sq a.p) i*w)(wn:w≠0)
   (x:L₀)(hh:v4 ι₀ x f.H=1)(hg:2<=v4 ι₀ x a.g)(he:1<=v4 ι₀ x a.e):4<=v4 ι₀ x w:=by
 obtain⟨j,pn,p0⟩:=a.alive x
 have hv:At4 ι₀ x f.H 1:=fun _=>hh.ge
 have gv:At4 ι₀ x a.g 2:=fun _=>hg
 have ev:At4 ι₀ x a.e 1:=fun _=>he
 have tv:At4 ι₀ x b.T 2:=gv.mul (a40 _ _ b.s)
 have lv:At4 ι₀ x l.L 2:=by
  rw[l.low]
  exact(gv.mul (a40 _ _ _)).add (((hv.pow 2).mul (a40 _ _ _)).weaken (by decide))
 have nv:At4 ι₀ x (b.n j^2) 3:=by
  rw[<-b.nd]
  exact(((gv.mul (a40 _ _ _)).mul lv).deriv).weaken (by decide)
 have high:At4 ι₀ x (b.A j j) 7:=by
  unfold A
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact((tv.pow 4).mul (a40 _ _ _)).weaken (by decide)
  ·rw[show b.n j^4=(b.n j^2)^2 by ring]
   exact((ev.mul (a40 _ _ _)).mul (nv.pow 2)).weaken (by decide)
  ·exact(((a40 _ _ _).mul (tv.pow 2)).mul nv).weaken (by decide)
 rw[e,ew] at high
 unfold V47.sq at high
 have hp:=mul_ne_zero (pow_ne_zero 3 f.hn) pn
 have sq:=pow_ne_zero 2 pn
 have vt:=high (mul_ne_zero hp (mul_ne_zero sq wn))
 rw[vmul ι₀ x hp (mul_ne_zero sq wn),vmul ι₀ x (pow_ne_zero 3 f.hn) pn,
    vmul ι₀ x sq wn,vpow ι₀ x f.hn,vpow ι₀ x pn,hh,p0] at vt
 norm_num at vt
 omega
theorem low_cross(j:Bool)(fg:a.g.natDegree+ht a.d+1695060<=f.H.natDegree)(fence:a.e.natDegree+ht a.p+1716863<=f.H.natDegree)
  {m:ℕ}(charge:2*(a.e.natDegree+ht a.p+1768213)+2*(2097152-f.H.natDegree)/5<=2*(f.H.natDegree+ht a.d)+m/\2*a.g.natDegree+3*(2097152-f.H.natDegree)/5<=661000+m/\ht a.p+1768213<=f.H.natDegree) :
  (b.T^2*det (V47.sq a.p) (col a.M j)+a.e*a.p j*b.s^2*l.L^2+
   f.H*a.g*det (V47.sq a.p) a.d*(b.n j)^2).natDegree <
   3*f.H.natDegree+ht a.p+m:=by
 have h:=f.hd
 have hu:=f.hu
 have e:=a.pe
 have g:=a.dg
 have td:=b.td
 have sd:=b.sd
 have ld:=l.ld
 have pj:=at_le a.p j
 apply three_lt
 ·have c:ht (col a.M j)<=2477437+f.H.natDegree:=le_ht (fun i=>a.cf i j)
  have u:=det_deg (V47.sq a.p) (col a.M j)
  rw[ht_sq] at u
  apply natDegree_mul_le.trans_lt
  rw[natDegree_pow]
  omega
 ·apply(mult4 _ _ _ _).trans_lt
  rw[natDegree_pow,natDegree_pow]
  omega
 ·have u:=det_deg (V47.sq a.p) a.d
  rw[ht_sq] at u
  have:=b.ns j
  apply(mult4 _ _ _ _).trans_lt
  rw[natDegree_pow]
  omega
private theorem uD1I(hard:f.Hard)(hq:q=1\/q=2)(hs:100000000<=S.card)(bn:∀z∈S,f.b z≠0):
  3*(a.g.natDegree+ht a.d)+2*(2097152-f.H.natDegree)<=1143103:=by
 obtain⟨_,_,_,costs⟩:=hard
 have card:=a.t.card
 obtain⟨z,hz,dx⟩:=ht_point a.d hq (by omega:4<=a.t.I₀.card) true
 change ht a.d<=(atx a.d ((zc47 q z)^2)).natDegree at dx
 have mem:=a.t.sub hz
 obtain⟨u,_,hb,_⟩:=a.factored z hz
 obtain⟨_,D,_,_,fb,_,hh,cap,_⟩:=costs z mem
 have bz:=bn z mem
 have deg:=(degABC D).2.1
 rw[<-fb,natDegree_mul f.hn bz] at deg
 rw[hb] at bz deg
 rw[natDegree_mul (left_ne_zero_of_mul bz) (right_ne_zero_of_mul bz),
   natDegree_mul (left_ne_zero_of_mul (left_ne_zero_of_mul bz)) a.gn] at deg
 have low:=congrArg natDegree hh
 rw[loc_deg,uk0] at low
 have size:=D.n_sum_eq_N
 have da:=Twin.unP _ D.ucc
 have dc:=(degABC D).1
 have fund:=cap.2.2.1.1
 norm_num[N,wY] at size deg
 clear*-deg low size da dc fund dx
 omega
theorem low_A(i j:Bool)(fg:a.g.natDegree+ht a.d+1695060<=f.H.natDegree)(fence:a.e.natDegree+ht a.p+1716863<=f.H.natDegree)
  (middle:3*(a.g.natDegree+ht a.d)+2*(2097152-f.H.natDegree)<=1143103)
  {m:ℕ}(charge:2*(a.e.natDegree+ht a.p+1768213)+2*(2097152-f.H.natDegree)/5<=2*(f.H.natDegree+ht a.d)+m/\2*a.g.natDegree+3*(2097152-f.H.natDegree)/5<=661000+m/\ht a.p+1768213<=f.H.natDegree) :
  (b.A i j).natDegree<3*f.H.natDegree+3*ht a.p+2*m:=by
 have h:=f.hd
 have hu:=f.hu
 have e:=a.pe
 have g:=a.dg
 have td:=b.td
 have ld:=l.ld
 have pj:=at_le a.p j
 have di:=at_le a.d i
 have ni:=b.ns i
 have nj:=b.ns j
 unfold A
 apply three_lt
 ·have c:=a.cf i j
  apply natDegree_mul_le.trans_lt
  rw[natDegree_pow]
  omega
 ·apply(natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)).trans_lt
  rw[natDegree_pow]
  omega
 ·have dg:(a.g*a.d i).natDegree<=a.g.natDegree+(a.d i).natDegree:=natDegree_mul_le
  apply(mult4 _ _ _ _).trans_lt
  rw[natDegree_pow,natDegree_pow]
  omega
include b in
theorem impossible(hq:q=1\/q=2)(hs:100000000<=S.card)(hard:f.Hard)(bn:∀z∈S,f.b z≠0)(fg:a.g.natDegree+ht a.d+1695060<=f.H.natDegree):False:=by
 have fence:a.e.natDegree+ht a.p+1716863<=f.H.natDegree:=by
  have:=a.t.card
  have ge (z:K)(hz:z∈a.t.I₀):
    a.e.natDegree+(atx a.p (zc47 q z)).natDegree+1716863<=f.H.natDegree:=by
   obtain⟨m,ha,_⟩:=a.factored z hz
   have an:=f.an z (a.t.sub hz)
   have d:=f.support z (a.t.sub hz)
   rw[ha] at an d
   have hn:=left_ne_zero_of_mul an
   rw[natDegree_mul hn (right_ne_zero_of_mul an),natDegree_mul (left_ne_zero_of_mul hn) a.en] at d
   omega
  have sl:4<=a.t.I₀.card:=by omega
  obtain⟨z,hz⟩:=Finset.card_pos.mp (by omega:0<a.t.I₀.card)
  have:=ge z hz
  have le:ht a.p<=f.H.natDegree-1716863-a.e.natDegree:=by
   apply linearDeg _ hq sl
   intro y hy
   have:=ge y hy
   omega
  omega
 obtain⟨W,e⟩:=b.extract
 obtain⟨U,u⟩:=b.divW e
 obtain⟨j,pn,pd⟩:=a.pp.live
 have hn:=pow_ne_zero 3 f.hn
 have uz:U=0:=by
  by_contra un
  have projected77:=uBOr (a:=a) hard hq hs bn (U^2) (by
   intro x hh hg he
   have:=b.uCc2 e u un x hh hg he
   rw[vpow ι₀ x un]
   norm_num
   omega)
  rw[natDegree_pow,Nat.mul_div_cancel_left _ (by decide:0<2)] at projected77
  have c:=b.low_cross j fg fence projected77
  rw[<-b.contracted e u,natDegree_mul (mul_ne_zero hn pn) un,natDegree_mul hn pn,
   natDegree_pow,pd] at c
  omega
 rw[uz,mul_zero] at u
 obtain⟨w,ew⟩:=a.pp.squared.factor u
 have wz:w=0:=by
  by_contra wn
  have c:=b.low_A j j fg fence (uD1I (a:=a) hard hq hs bn) (uBOr (a:=a) hard hq hs bn w (b.uCc3 e ew wn))
  rw[e,ew] at c
  unfold V47.sq at c
  rw[natDegree_mul (mul_ne_zero hn pn) (mul_ne_zero (pow_ne_zero _ pn) wn),
   natDegree_mul hn pn,natDegree_mul (pow_ne_zero _ pn) wn,natDegree_pow,natDegree_pow,pd] at c
  omega
 apply a.root_out hs b.n b.T b.tn
 intro i k
 change b.A i k=0
 rw[e,ew,wz,mul_zero,mul_zero]
end
end Tangent
end Duo47
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthVDeg47
section UnitGroupOfFourthShiftRatio47
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 4200000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
private theorem co75{F:Type*} [Field F] [CharP F 2]{p:F[X]}(pn:p≠0):
 Twin.core47 p≠0/\Twin.core47 p*denominator p=p:=by
 have gd:Twin.core47 p∣p:=EuclideanDomain.gcd_dvd_left _ _
 have gn0:=ne_zero_of_dvd_ne_zero pn gd
 exact⟨gn0,EuclideanDomain.mul_div_cancel' gn0 gd⟩
private theorem den75{F:Type*} [Field F] [CharP F 2]{h e q:F[X]}(hn:h≠0)(en:e≠0)(qn:q≠0)(flat:q.derivative=0):
 (denominator (h*e*q)).natDegree+(Twin.core47 h).natDegree<=h.natDegree+(denominator e).natDegree:=by
 have dv:Twin.core47 h*Twin.core47 e*q∣Twin.core47 (h*e*q):=by
  apply EuclideanDomain.dvd_gcd
  ·exact mul_dvd_mul (mul_dvd_mul (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)) (dvd_refl _)
  rw[derivative_mul,flat,mul_zero,add_zero,derivative_mul]
  exact mul_dvd_mul (dvd_add
   (mul_dvd_mul (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
   (mul_dvd_mul (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))) (dvd_refl _)
 have gn (x:F[X])(n:x≠0):Twin.core47 x≠0:=ne_zero_of_dvd_ne_zero n (EuclideanDomain.gcd_dvd_left _ _)
 have ne:=mul_ne_zero (mul_ne_zero hn en) qn
 have b:=natDegree_le_of_dvd dv (gn _ ne)
 rw[natDegree_mul (mul_ne_zero (gn _ hn) (gn _ en)) qn,natDegree_mul (gn _ hn) (gn _ en)] at b
 have d:=Twin.unP _ ne
 rw[natDegree_mul (mul_ne_zero hn en) qn,natDegree_mul hn en] at d
 have:=Twin.unP _ en
 omega
private theorem uCWo{D:ubN}(s:ubh D)
    {H u g e r p:K[X]}(en:e≠0)(gn:g≠0)(pn:p≠0)(rn:r≠0)
    (hl:H*u=Ndom)(hh:H=loc (ugY D))
    {q:K[X]}(qn:q≠0)(cp:IsCoprime g q)(cr:IsCoprime H r)(ha:D.gj 2=e*(p*q))(hb:D.gj 1=H*(p*g)*r)
    (bn:D.gj 1≠0)(ord:ubr.u9c D):
    ∃ A B U:Finset L₀,Rank3.u59 ι₀ H g e A/\Rank3.uARN ι₀ H g e B/\
      Rank3.Low74 ι₀ u g U/\D.n3<=A.card+p.natDegree/\
      D.n3<=A.card+B.card+(Twin.core47 p).natDegree /\
       8*cost D+10*(D.n0+D.n1)<=2097154+2*(denominator (D.gj 2)).natDegree+
         5*A.card+3*B.card+2*p.natDegree+(Twin.core47 p).natDegree+r.natDegree+U.card:=by
 let F:=loc (Frame.ueZ D)
 let T:=(F.map ι₀).roots.toFinset∪(u.map ι₀).roots.toFinset
 let A:=T.filter (fun x=>0<v4 ι₀ x H/\0<v4 ι₀ x g/\0<v4 ι₀ x e)
 let B:=T.filter (fun x=>0<v4 ι₀ x H/\0<v4 ι₀ x g/\v4 ι₀ x e=0)
 let U:=T.filter (fun x=>0<v4 ι₀ x u/\0<v4 ι₀ x g)
 refine⟨A,B,U,fun x h=>(Finset.mem_filter.mp h).2,fun x h=>(Finset.mem_filter.mp h).2,
    fun x h=>(Finset.mem_filter.mp h).2,?_⟩
 have bd:B⊆T:=Finset.filter_subset _ _
 have ad:A⊆T:=Finset.filter_subset _ _
 have hn:H≠0:=left_ne_zero_of_mul (show H*u≠0 by rw[hl];exact ndomN)
 have hd:F∣H:=by
  rw[hh]
  apply Finset.prod_dvd_prod_of_subset
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_trans (by decide:2<=3) (Finset.mem_filter.mp hj).2⟩
 have point (x:L₀)(hx:x∈T):
    v4 ι₀ x F<=(if x∈A then (1:ℤ) else 0)+v4 ι₀ x p /\
    2*v4 ι₀ x F<=2*(if x∈A then (1:ℤ) else 0)+(if x∈B then 1 else 0)+v4 ι₀ x p:=by
  have pv:=vnn ι₀ x p
  by_cases hit:0<v4 ι₀ x F
  case neg=>split_ifs<;>omega
  have tv:=Frame.ukH ι₀ x hit
  change v4 ι₀ x Ndom=1/\v4 ι₀ x F=1 at tv
  have hpos:=hit.trans_le (vdvd ι₀ x hn hd)
  by_cases good:x∈A
  ·rw[if_pos good];split<;>omega
  rw[if_neg good]
  obtain⟨j,hj,hj'⟩:=vloc (A:=Frame.ueZ D) ι₀ x hit
  obtain⟨_,_,b,a⟩:=Frame.u5U (S:=s) ι₀ x bn j hj' (Finset.mem_filter.mp hj).2
  have hlim:=vdvd ι₀ x ndomN (show H∣Ndom by rw[<-hl];exact dvd_mul_right _ _)
  have ru:(r.map ι₀).eval x≠0:=by
   intro eq
   obtain⟨α,β,id⟩:=cr
   have hh₀:=(vroot ι₀ x hn).mp hpos
   have id':=congrArg (fun t:K[X]=>(t.map ι₀).eval x) id
   simp[hh₀,eq] at id'
  rw[hb,vmul ι₀ x (mul_ne_zero hn (mul_ne_zero pn gn)) rn,vmul ι₀ x hn (mul_ne_zero pn gn),
    vmul ι₀ x pn gn,vunit ι₀ x ru] at b
  by_cases gpos:0<v4 ι₀ x g
  case neg=>split<;>omega
  have pu:(q.map ι₀).eval x≠0:=by
   intro z
   obtain⟨α,β,eq⟩:=cp
   have gh:=(vroot ι₀ x gn).mp gpos
   have l:=congrArg (fun t:K[X]=>(t.map ι₀).eval x) eq
   simp[gh,z] at l
  rw[ha,vmul ι₀ x en (mul_ne_zero pn qn),vmul ι₀ x pn qn,vunit ι₀ x pu] at a
  have ev:v4 ι₀ x e=0:=by
   have nn:=vnn ι₀ x e
   by_contra! ne
   exact good (Finset.mem_filter.mpr ⟨hx,hpos,gpos,by omega⟩)
  have hitB:x∈B:=Finset.mem_filter.mpr ⟨hx,hpos,gpos,ev⟩
  rw[if_pos hitB];omega
 have h1:=Finset.sum_le_sum (s:=T) (fun x hx=>(point x hx).1)
 have h2:=Finset.sum_le_sum (s:=T) (fun x hx=>(point x hx).2)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h1 h2
 rw[Rank3.u0D A T ad,vFull ι₀ F T Finset.subset_union_left] at h1
 rw[Rank3.u0D A T ad,Rank3.u0D B T bd,vFull ι₀ F T Finset.subset_union_left] at h2
 have pd:=vSum ι₀ p T
 have fd:F.natDegree=D.n3:=Frame.urk
 have extra (x:L₀)(hx:x∈T):v4 ι₀ x F<=(if x∈A then (1:ℤ) else 0)+(if x∈B then 1 else 0)+v4 ι₀ x (Twin.core47 p):=by
  have fdv:=point x hx
  have oc:=vnn ι₀ x (Twin.core47 p)
  have dn:=(uta _ pn).1
  obtain⟨gn0,eq⟩:=co75 pn
  have v:=congrArg (v4 ι₀ x) eq
  rw[vmul ι₀ x gn0 dn] at v
  have one:=Rank3.uAs8 ι₀ x p pn
  by_cases hit:0<v4 ι₀ x F
  ·have val:=(Frame.ukH ι₀ x hit).2
   split_ifs at *<;>omega
  split_ifs<;>omega
 have hx:=Finset.sum_le_sum (s:=T) extra
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Rank3.u0D A T ad,Rank3.u0D B T bd,vFull ι₀ F T Finset.subset_union_left] at hx
 have hc:=vSum ι₀ (Twin.core47 p) T
 refine⟨by omega,by omega,?_⟩
 obtain⟨_,_,cut79⟩:=ord
 rcases cut79 with base|⟨_,paid79⟩
 ·omega
 rcases paid79 with base|⟨E,n,k,en0,nn,ne,div80,cap⟩
 ·omega
 have un:=right_ne_zero_of_mul (show H*u≠0 by rw[hl];exact ndomN)
 have lowdeg:u.natDegree=D.n0+D.n1:=by
  have eq:=congrArg natDegree hl
  rw[natDegree_mul hn un,udu,hh,loc_deg,uk0] at eq
  have:=D.n_sum_eq_N
  norm_num[N] at this
  omega
 have both (x:L₀)(hx:x∈T):
   2*v4 ι₀ x F+k*v4 ι₀ x F+v4 ι₀ x u<=2*(if x∈A then (1:ℤ) else 0)+(if x∈B then 1 else 0)+
    v4 ι₀ x p+v4 ι₀ x E+v4 ι₀ x r+(if x∈U then 1 else 0):=by
  have ee:=vnn ι₀ x E
  have rr:=vnn ι₀ x r
  have pp:=vnn ι₀ x p
  have vg:=vnn ι₀ x g
  have vh:=vnn ι₀ x H
  have vf:=vdvd ι₀ x hn hd
  have ord:=vnode ι₀ x
  have hv:=congrArg (v4 ι₀ x) hl
  rw[vmul ι₀ x hn un] at hv
  have basic:=(point x hx).2
  have ev:=vdvd ι₀ x en0 div80
  rw[vpow ι₀ x (udS _)] at ev
  change (k:ℤ)*v4 ι₀ x F<=v4 ι₀ x E at ev
  by_cases h:0<v4 ι₀ x u
  case neg=>split_ifs at basic ⊢<;>omega
  have zero:v4 ι₀ x F=0:=by have:=vnn ι₀ x F;omega
  rw[zero,mul_zero,mul_zero]
  by_cases gg:0<v4 ι₀ x g
  ·rw[if_pos (show x∈U from Finset.mem_filter.mpr ⟨hx,h,gg⟩)];omega
  have mv:=congrArg (v4 ι₀ x) ne
  rw[vmul ι₀ x ndomN (pow_ne_zero _ nn),vpow ι₀ x nn,
    vmul ι₀ x (mul_ne_zero bn (pow_ne_zero 2 (udS _))) en0,
    vmul ι₀ x bn (pow_ne_zero 2 (udS _)),vpow ι₀ x (udS _),
    hb,vmul ι₀ x (mul_ne_zero hn (mul_ne_zero pn gn)) rn,vmul ι₀ x hn (mul_ne_zero pn gn),
    vmul ι₀ x pn gn] at mv
  have debt:1<=v4 ι₀ x p+v4 ι₀ x E+v4 ι₀ x r:=by omega
  clear*-debt vf vh hv ord h
  split_ifs<;>omega
 have joint:=Finset.sum_le_sum (s:=T) both
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at joint
 rw[Rank3.u0D A T ad,Rank3.u0D B T bd,Rank3.u0D U T (Finset.filter_subset _ _),
    vFull ι₀ F T Finset.subset_union_left,vFull ι₀ u T Finset.subset_union_right] at joint
 have re:=vSum ι₀ r T
 have ed:=vSum ι₀ E T
 rw[fd] at joint
 clear*-joint cap pd re ed fd lowdeg h2 hx hc
 omega
theorem uBfp(c l t h den u k paid loose young r:ℕ)
 (order:8*c+10*l<=2097154+2*den+5*paid+3*loose+2*h+r+young)
 (degree:den<=h+t)
 (lower:u+h<=c+l)(upper:u<=k):
 u<=min k (c+l)/\4*min k (c+l)+4*u+2*l<2097156+2*t+5*paid+3*loose+young+r:=by
 have first:u<=min k (c+l):=by omega
 have second:min k (c+l)<=c+l:=min_le_right _ _
 exact⟨first,by linarith only[second,lower,order,degree,Nat.zero_le paid,Nat.zero_le loose]⟩
theorem uBUr(k j den mid e g p d c l h r x w a t paid loose young:ℕ)
  (pick:(4*k+l<=1048577+den\/16*k+l<=3530896+7*den)/\4*k+l<=1143103+den/\k+l<=402092)
  (young77:young<=l)
  (dues:1186*max (g+d) (e+p+l)+266*l<=319387000+186*k+1186*paid /\
    1210*(max (g+d) (e+p+l)+den)+278*l<=318991000+210*k+1210*(paid+loose+t) /\
    j<=k/\max (g+d) (e+p+l)<=j/\4*j+4*max (g+d) (e+p+l)+2*l<2097156+2*t+5*paid+3*loose+young+d)
  (hl:h+l=2097152)(ad:e+p+l<=k)(bd:g+d<=k)(cd:c+l<=4194300+j)
  (ps:den+p+l<=k)(wide:den+e+p+l<=k+t)(wide2:den+g+d<=k+t)
  (ub:t<=e)(md:mid+e+p+l<=k+g+d)(rd:r+h+d<=c+p\/r=0)
  (xd:x<=2*p+d)(aa:a+h<=max (2*g+2*p+c) (e+p+2*r)\/a=0)
  (ww:w+3*h+3*p<=max (max (6*g+2*x+c) (e+p+2*a)) (h+4*g+d+x+a)):
  2*e+l+2*x+w+max (2*g+x+c) (h+d+a)<3*h+3*p+8*paid+2*loose/\e+l+w<2*t+5*paid+3*loose+young:=by
 let u:=max (g+d) (e+p+l)
 have ua:=show g+d<=u from le_max_left _ _
 have ub':=show e+p+l<=u from le_max_right _ _
 have uc:u<=k:=max_le bd ad
 have ud:den+u<=k+t:=by clear*-wide wide2;unfold u;omega
 have uq:1186*u+266*l<=319387000+186*k+1186*paid:=dues.1
 have pair78:1210*(u+den)+278*l<=318991000+210*k+1210*(paid+loose+t):=dues.2.1
 have jk:j<=k:=dues.2.2.1
 have uj:u<=j:=dues.2.2.2.1
 have together:4*j+4*u+2*l<2097156+2*t+5*paid+3*loose+young+d:=dues.2.2.2.2
 have ar:a+2*d<=u+2*j+2*p+2097148:=by
  clear*-ua ub' uj aa rd cd hl;omega
 have wr:w+4*d+2097156<=3*u+4*j+p+2*l:=by
  clear*-ua ub' uj ar ww xd cd hl;omega
 have mx:max (2*g+x+c) (h+d+a)+d+l<=u+2*j+2*p+4194300:=by
  clear*-ua uj ar xd cd hl;omega
 have last:2*e+5*l+4*p+6*j+4*u<4194312+3*d+8*paid+2*loose /\
     e+3*l+4*j+3*u+p<2097156+4*d+2*t+5*paid+3*loose+young:=by
  constructor
  ·linarith only[pick.2.1,ub',uc,ud,uq,ub,jk,pair78,together,young77,Nat.zero_le p,Nat.zero_le d,Nat.zero_le l,Nat.zero_le loose,Nat.zero_le paid]
  ·linarith only[together,ub',Nat.zero_le d]
 clear*-last wr mx hl xd
 omega
end
section
set_option maxHeartbeats 850000
namespace ubr
open V47
variable {S:Finset K}{q:ℕ}{f:ubr S q}
namespace Duo47
variable (a:Duo47 f)
namespace Project
variable {a}{l:a.Link}(b:a.Project l)
private theorem compression(κ p E W₀ R:K[X])
  (pn:p≠0)(dp:p.derivative=0)
  (kd:κ.natDegree<=0)(mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (eq:p*(Ndom^3*(p^2*E)+W₀^4)=R)
  (nz:L κ E≠0):
  3*2097152+3*p.natDegree+(L κ E).natDegree<=R.natDegree:=by
 let V:=Ndom^3*(p^2*E)+W₀^4
 have sm:L κ (p^2*E)=p^2*L κ E:=by
  unfold L
  rw[unR,ulk,dp,derivative_mul,uc9]
  ring
 have ident:Ndom^4*(p^2*L κ E)=Ndom*L κ V+Ndom.derivative*V.derivative:=by
  rw[<-sm,<-udK.uAcp κ Ndom _ mh]
  unfold L V
  rw[map_add,uku,derivative_add,ufG,add_zero,add_zero]
 have vn:V≠0:=by
  intro e
  have lhs:=mul_ne_zero (pow_ne_zero 4 ndomN) (mul_ne_zero (pow_ne_zero 2 pn) nz)
  apply lhs
  rw[ident,e]
  simp[L]
 have vl:(L κ V).natDegree<=V.natDegree:=by
  apply(natDegree_add_le _ _).trans
  apply max_le
  ·exact(Polynomial.natDegree_hasseDeriv_le V 2).trans (Nat.sub_le _ _)
  ·have h:=natDegree_mul_le (p:=κ) (q:=V.derivative)
   have:=natDegree_derivative_le V
   omega
 have a:=(natDegree_add_le (Ndom*L κ V) (Ndom.derivative*V.derivative)).trans
  (max_le_max (natDegree_mul_le.trans (Nat.add_le_add (Nat.le_refl _) vl))
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_derivative_le Ndom)
    (natDegree_derivative_le V))))
 rw[<-ident,natDegree_mul (pow_ne_zero 4 ndomN) (mul_ne_zero (pow_ne_zero 2 pn) nz),
  natDegree_mul (pow_ne_zero 2 pn) nz,natDegree_pow,natDegree_pow,udu] at a
 change p*V=R at eq
 rw[<-eq,natDegree_mul pn vn]
 omega
theorem uBgr{w:K[X]}(fl: ∀ i,(a.p i).derivative=0)
  (e: ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (s: ∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
  (u:K[X])(hl:f.H*u=Ndom)
  (κ:K[X])(kd:κ.natDegree<=0)(mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (c:ℕ)(cc: ∀i j,(a.M i j).natDegree<=c)
  (nz:L κ ((a.g*a.χ)^2*a.e^3*u*w)≠0):
  3*2097152+3*ht a.p+(L κ ((a.g*a.χ)^2*a.e^3*u*w)).natDegree <=
  6*a.g.natDegree+3*a.e.natDegree+4*u.natDegree+3*a.χ.natDegree+
   max (2*a.g.natDegree+a.χ.natDegree+c) (f.H.natDegree+ht a.d+ht b.A):=by
 obtain⟨i,ni,hi⟩:=a.pp.live
 obtain⟨n,dn⟩:=s i
 have eq:a.p i*(Ndom^3*((a.p i)^2*((a.g*a.χ)^2*a.e^3*u*w))+(a.e*u*n)^4)=
   a.g^6*a.e^3*u^4*a.χ^3*(a.g^2*a.χ*a.M i i+f.H*a.d i*b.A i):=by
  have t:=e i i
  unfold err Δ at t
  rw[<-hl,show (a.e*u*n)^4=(a.e*u)^4*(n^2)^2 by ring,<-dn]
  linear_combination -(a.g*a.χ)^2*a.e^3*u^4*t+
   a.p i*(a.e*u)^4*(a.g*a.χ*b.A i)^2*CharTwo.two_eq_zero (R:=K[X])
 rw[<-hi]
 apply(compression _ _ _ _ _ ni (fl i) kd mh eq nz).trans
 apply natDegree_mul_le.trans
 apply Nat.add_le_add
 ·have h:=natDegree_mul_le (p:=a.g^6*a.e^3*u^4) (q:=a.χ^3)
  have h':=natDegree_mul_le (p:=a.g^6*a.e^3) (q:=u^4)
  have h'':=natDegree_mul_le (p:=a.g^6) (q:=a.e^3)
  simp only[natDegree_pow] at h h' h''
  omega
 ·apply(natDegree_add_le _ _).trans
  apply max_le_max
  ·apply natDegree_mul_le.trans
   apply Nat.add_le_add _ (cc i i)
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
  ·exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add_left (at_le _ _) _)) (at_le _ _))
end Project
end Duo47
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 850000
namespace ubr
open V47
variable {S:Finset K}{q:ℕ}{f:ubr S q}
namespace Duo47
variable (a:Duo47 f)
namespace Project
variable {a}{l:a.Link}(b:a.Project l)
variable {k den mid:ℕ}(p:f.Bands k den mid)
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
theorem dues69(flat:∀i,(a.p i).derivative=0)(hq:q=1\/q=2)(hard:f.Hard)(bn:∀z∈S,f.b z≠0)(hs:100000000<=S.card):
   ∃ A B U:Finset L₀,Rank3.u59 ι₀ f.H a.g a.e A/\Rank3.uARN ι₀ f.H a.g a.e B/\Rank3.Low74 ι₀ p.r.l a.g U /\
    1186*max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)+266*p.r.l.natDegree<=
       319387000+186*k+1186*A.card /\
    1210*(max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)+den)+278*p.r.l.natDegree<=318991000+210*k+1210*(A.card+B.card+(denominator a.e).natDegree) /\
    ∃ j:ℕ,(∀i m,(a.M i m).natDegree<=4194300+j-p.r.l.natDegree)/\j<=k /\
     max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)<=j /\
     4*j+4*max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)+2*p.r.l.natDegree<2097156+2*(denominator a.e).natDegree+5*A.card+3*B.card+U.card+ht a.d:=by
 obtain⟨_,_,_,costs⟩:=hard
 have card:=a.t.card
 obtain⟨J₀,sub₀,sz₀,cp₀⟩:=udK.uAUG a.gn a.pp hq a.t.I₀
 obtain⟨J,sub₁,sz₁,cd₁⟩:=udK.uCMK f.hn a.dd hq J₀
 have sub:=sub₁.trans sub₀
 have cp (z:K)(hz:z∈J):=cp₀ z (sub₁ hz)
 have hdeg:f.H.natDegree<=2097152:=by
  have hn0:=congrArg natDegree p.r.hl
  have ln:=right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)
  rw[natDegree_mul f.hn ln,udu] at hn0
  omega
 have gd:=a.dg
 let Bad:=J.filter (fun z=>(atx a.d ((zc47 q z)^2)).natDegree<ht a.d)
 have few:Bad.card<4:=by
  by_contra! m
  obtain⟨z,hz,h⟩:=ht_point a.d hq m true
  exact(not_le.mpr (Finset.mem_filter.mp hz).2) h
 have js:4<=(J\Bad).card:=by have u:=Finset.le_card_sdiff (t:=J) (s:=Bad);omega
 obtain⟨z,hz',hp⟩:=ht_point a.p hq js false
 obtain⟨jz,bz'⟩:=Finset.mem_sdiff.mp hz'
 have dx:ht a.d<=(atx a.d ((zc47 q z)^2)).natDegree:=by
  by_contra! n
  exact bz' (Finset.mem_filter.mpr ⟨jz,n⟩)
 have hz:=sub jz
 change ht a.p<=(atx a.p (zc47 q z)).natDegree at hp
 have mem:=a.t.sub hz
 obtain⟨h,ha,hb,_⟩:=a.factored z hz
 obtain⟨_,D,s,fa,fb,_,hh,cap,_,_,_,_,_,cross⟩:=costs z mem
 have az:=f.an z mem
 have bz:=bn z mem
 rw[ha] at az
 rw[hb] at bz
 have pn:=right_ne_zero_of_mul az
 have hn:=left_ne_zero_of_mul (left_ne_zero_of_mul az)
 have rn:=right_ne_zero_of_mul bz
 have be:D.gj 1≠0:=by rw[<-fb,hb];exact mul_ne_zero f.hn bz
 obtain⟨A,B,U,good,other,young,pay,pair78,pay2⟩:=uCWo s a.en a.gn hn rn p.r.hl hh pn (cp z jz) (cd₁ z jz)
   (by rw[<-fa,ha];ring) (by rw[<-fb,hb,mul_assoc f.H]) be cap.2.2.2.2.2.1
 refine⟨A,B,U,good,other,young,?_⟩
 have low:=congrArg natDegree hh
 rw[loc_deg,uk0] at low
 have size:=D.n_sum_eq_N
 norm_num[N] at size
 have hn0:=congrArg natDegree p.r.hl
 have ln:=right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)
 rw[natDegree_mul f.hn ln,udu] at hn0
 have price:=cap.2.2.2.1
 have width79:=cap.2.2.2.2.2.1.2.1
 have dp:(atx a.p (zc47 q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (upZ q z),flat,flat]
  ring
 have denlow:=den75 hn a.en pn dp
 rw[<-ha,fa] at denlow
 have deg:=p.ad z mem
 have mid:=p.bd z mem
 have cost:=(degABC D).1
 have costB:=(degABC D).2.1
 rw[<-fa] at cost
 rw[<-fb,natDegree_mul f.hn (bn z mem)] at costB
 norm_num[wY] at costB
 rw[ha,natDegree_mul (mul_ne_zero hn a.en) pn,natDegree_mul hn a.en] at deg cost
 rw[hb,natDegree_mul (mul_ne_zero hn a.gn) rn,natDegree_mul hn a.gn] at mid costB
 have rd:=atx_deg a.d (show ((zc47 q z)^2).natDegree=0 by rw[natDegree_pow,upZ])
 let j:=min k (ub2.cost D+p.r.l.natDegree)
 have width:D.n0+D.n1=p.r.l.natDegree:=by clear*-low size hn0;omega
 rw[width] at pay2
 have um:max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)+h.natDegree<=ub2.cost D+p.r.l.natDegree:=by
  clear*-cost costB hp dx hn0 width;omega
 have uk:max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)<=k:=by
  clear*-deg mid hp dx;omega
 constructor
 ·clear*-deg cost mid costB low size hn0 width79 hp dx rd pay
  omega
 have dl78:=p.wd z mem
 rw[fa] at dl78
 constructor
 ·clear*-deg cost mid costB low size hn0 price hp dx rd pair78 dl78 denlow
  omega
 refine⟨j,?_,min_le_left _ _,uBfp (ub2.cost D) p.r.l.natDegree _ h.natDegree _ _ k A.card B.card U.card
    (ht a.d) (by clear*-pay2 rd denlow;omega) (le_refl _) um uk⟩
 have c (y:K)(hy:y∈a.t.I₀) :
   (ugz (zc47 q y) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃).natDegree<=4194300+j-p.r.l.natDegree:=by
  obtain⟨u,ha',_,hc'⟩:=a.factored y hy
  have any:=f.an y (a.t.sub hy)
  have cd:(f.c y).natDegree+p.r.l.natDegree<=4194300+j:=by
   have h₀:=p.cd y (a.t.sub hy)
   have h₁:=cross y (a.t.sub hy)
   clear*-h₀ h₁
   unfold j;omega
  rw[ha'] at any
  rw[hc'] at cd
  by_cases zero:ugz (zc47 q y) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃=0
  ·rw[zero,natDegree_zero];omega
  rw[natDegree_mul (left_ne_zero_of_mul (left_ne_zero_of_mul any)) zero] at cd
  clear*-cd;omega
 obtain⟨r₀,r₁,r₂,r₃⟩:=uwj hq (by omega:4<=a.t.I₀.card) c
 rintro(_|_) (_|_)
 ·exact r₀
 ·exact r₁
 ·exact r₂
 ·exact r₃
theorem price_end(hq:q=1\/q=2)(hs:100000000<=S.card)
  (bn: ∀z∈S,f.b z≠0)(pick:(4*k+p.r.l.natDegree<=1048577+den\/16*k+p.r.l.natDegree<=3530896+7*den)/\
    4*k+p.r.l.natDegree<=1143103+den/\k+p.r.l.natDegree<=402092)
  (paid loose young:ℕ)(young77:young<=p.r.l.natDegree)(dues:1186*max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)+266*p.r.l.natDegree<=
       319387000+186*k+1186*paid /\
    1210*(max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)+den)+278*p.r.l.natDegree<=318991000+210*k+1210*(paid+loose+(denominator a.e).natDegree) /\
    ∃ j:ℕ,(∀i m,(a.M i m).natDegree<=4194300+j-p.r.l.natDegree)/\j<=k /\
     max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)<=j /\
     4*j+4*max (a.g.natDegree+ht a.d) (a.e.natDegree+ht a.p+p.r.l.natDegree)+2*p.r.l.natDegree<2097156+2*(denominator a.e).natDegree+5*paid+3*loose+young+ht a.d)
  (flat: ∀ i,(a.p i).derivative=0)
  {w:K[X]}(e: ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)(wn:w≠0)
  (s: ∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
  (κ:K[X])(kd:κ.natDegree<=0)(mh:hasseDeriv 2 Ndom=κ*Ndom.derivative):
  (L κ ((a.g*a.χ)^2*a.e^3*p.r.l*w)≠0 ->
   (L κ ((a.g*a.χ)^2*a.e^3*p.r.l*w)).natDegree+w.natDegree <
    6*a.g.natDegree+a.e.natDegree+a.χ.natDegree+8*paid+2*loose) /\
  a.e.natDegree+p.r.l.natDegree+w.natDegree<2*(denominator a.e).natDegree+5*paid+3*loose+young:=by
 obtain⟨price,pair78,j,hc,jk,uj,owed⟩:=dues
 obtain⟨ad,ps,wide,md⟩:=a.pp_cost p flat hq hs
 obtain⟨bd,wide2⟩:=a.dd_cost p flat hq hs bn
 have hl:=congrArg natDegree p.r.hl
 have l0:p.r.l≠0:=right_ne_zero_of_mul
  (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)
 rw[natDegree_mul f.hn l0,udu] at hl
 have ht:=p.r.ld
 have low:=p.ld
 obtain⟨eq,le⟩:=uBUr k j den mid _ _ _ _ _ _ _ _ _ _ _ _ paid loose young pick young77 ⟨price,pair78,jk,uj,owed⟩ hl
  ad bd (by omega) ps wide wide2 a.den_le md (costL (l:=l) hc) a.χd
  (b.costA hc) (b.costW hc e wn)
 refine⟨?_,le⟩
 intro nz
 have:=b.uBgr flat e s p.r.l p.r.hl κ kd mh _ hc nz
 omega
end Project
variable {k den mid:ℕ}(p:f.Bands k den mid)
include a p in
theorem impossible(hq:q=1\/q=2)(hs:100000000<=S.card)(wide:f.Wider)
  (bn: ∀z∈S,f.b z≠0)(hard:f.Hard)(pick:(4*k+p.r.l.natDegree<=1048577+den\/16*k+p.r.l.natDegree<=3530896+7*den)/\
    4*k+p.r.l.natDegree<=1143103+den/\k+p.r.l.natDegree<=402092):False:=by
 obtain⟨l⟩:=a.link
 by_cases flat:(a.p false*a.p true).derivative=0
 ·have fl:=a.flat_of flat
  obtain⟨b⟩:=l.project
  obtain⟨w,e⟩:=b.weave
  have small:=a.psmall fl wide hq hs p.ad p.wd pick.2.1
  obtain⟨bound,denom,_,_⟩:=a.pp_cost p fl hq hs
  have h:=congrArg natDegree p.r.hl
  rw[natDegree_mul f.hn (right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)),udu] at h
  have joint:a.e.natDegree+5*ht a.p+5335163<=3*f.H.natDegree:=by
   have wi:163944+ht a.p+p.r.l.natDegree<=k:=(a.pp_cost (show f.Bands k 163944 mid from ⟨p.r,p.ad,p.bd,p.cd,wide,p.md,p.ld⟩) fl hq hs).2.1
   clear*-small bound denom pick h wi
   omega
  have triple:3*(a.g.natDegree+ht a.d)+4*ht a.p+2477437<=2*f.H.natDegree:=by
   have boundg:=(a.dd_cost p fl hq hs bn).1
   clear*-small boundg pick h denom
   omega
  have s:=b.sqA triple joint
  have wn:=b.nonzero hs e s
  obtain⟨κ,kd,mh⟩:=u7l
  obtain⟨A,B,U,marks,other,young,dues⟩:=Project.dues69 (a:=a) p fl hq hard bn hs
  have young77:U.card<=p.r.l.natDegree:=by
   have r:=Finset.sum_le_sum (s:=U) (fun x hx=>show (1:ℤ)<=v4 (algebraMap K (AlgebraicClosure K)) x p.r.l from (young x hx).1)
   have t:=r.trans (vSum (algebraMap K (AlgebraicClosure K)) p.r.l U)
   simpa using t
  obtain⟨cap,wd⟩:=b.price_end p hq hs bn pick A.card B.card U.card young77 dues fl e wn s κ kd mh
  obtain⟨y,dv⟩:=b.fourth_div fl e s p.r.l p.r.hl
  exact uDCS f.H p.r.l a.g a.e w a.χ y κ marks other young (b.uDK6 e wn) p.r.hl a.gn a.en wn a.χn
    kd mh cap wd dv (b.sharedC e wn) (b.uAW0 e wn) (b.shared e wn) (b.odd e s wn)
 ·obtain⟨b⟩:=l.tangent flat
  apply b.impossible hq hs hard bn
  have:=a.t.card
  obtain⟨z,hz,hh⟩:=ht_point a.d hq (by omega:4<=a.t.I₀.card) true
  change ht a.d<=(atx a.d ((zc47 q z)^2)).natDegree at hh
  obtain⟨m,_,he,_⟩:=a.factored z hz
  have n:=bn z (a.t.sub hz)
  have d:=p.bd z (a.t.sub hz)
  have an:=f.an z (a.t.sub hz)
  have ad:=p.ad z (a.t.sub hz)
  have wd:=p.wd z (a.t.sub hz)
  have adeg:(denominator (f.a z)).natDegree<=(f.a z).natDegree:=by
   simpa using (denom_add an (one_ne_zero:(1:K[X])≠0)
    (one_ne_zero:(1:K[X])≠0) derivative_one).1
  rw[he] at n d
  have hn:=left_ne_zero_of_mul n
  rw[natDegree_mul hn (right_ne_zero_of_mul n),natDegree_mul (left_ne_zero_of_mul hn) a.gn] at d
  have h:=congrArg natDegree p.r.hl
  rw[natDegree_mul f.hn (right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)),udu] at h
  omega
end Duo47
end ubr
end
section
set_option maxHeartbeats 960000
namespace ubr
open V47
variable {S:Finset K}{q:ℕ}(f:ubr S q)
private theorem nontrivial{R T U V:K[X]}(hq:q=1\/q=2)(hs:4<=S.card)
  (nz:U≠0\/V≠0\/R≠0\/T≠0)
  (rel:∀z∈S,f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T):
  R≠0\/T≠0:=by
 by_contra! h
 have j (z:K)(hz:z∈S):
   0∣ugz (zc47 q z) U 0 V 0:=by
  have e:=rel z hz
  rw[ax47,h.1,h.2,mul_zero,add_zero,mul_zero] at e
  simpa [ugz,bx47] using (mul_eq_zero.mp e).resolve_left (f.an z hz)
 obtain⟨a,_,b,_⟩:=u4A hq hs j
 simp at a b
 simp[a,b,h.1,h.2] at nz
private theorem lin_slope{R T U V:K[X]}(hq:q=1\/q=2)(hs:4<=S.card)
  (nz:U≠0\/V≠0\/R≠0\/T≠0)(e:rs47 R T U 0 V=0)
  (rel:∀z∈S,f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T):
  ∃A B D:K[X],D≠0/\∀z∈S,ax47 (zc47 q z) R T≠0 ->
    f.a z*(A+zc47 q z*B)=f.b z*D:=by
 have hn:=f.nontrivial hq hs nz rel
 unfold rs47 at e
 rw[mul_zero,sub_zero] at e
 by_cases n:T=0
 ·have nr:=hn.resolve_right (not_not.mpr n)
  have v:V=0:=by
   rw[n,zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
   exact(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ nr)
  exact⟨U,0,R,nr,fun z hz _=>by simpa [v,n,bx47,ax47] using rel z hz⟩
 refine⟨R*V,T*V,T^2,pow_ne_zero _ n,?_⟩
 intro z hz h
 have t:=rel z hz
 apply mul_left_cancel₀ h
 have d:R^2*V=T^2*U:=by
  linear_combination e-T^2*U*CharTwo.two_eq_zero (R:=K[X])
 unfold ax47 bx47 at *
 linear_combination T^2*t+f.a z*d+f.a z*R*zc47 q z*T*V*CharTwo.two_eq_zero (R:=K[X])
private theorem ax_lost{R T:K[X]}(hq:q=1\/q=2)(n:R≠0\/T≠0):
  (S.filter fun z=>ax47 (zc47 q z) R T=0).card<=1:=by
 apply Finset.card_le_one.mpr
 intro x hx y hy
 by_contra ne
 have d:(zc47 q x-zc47 q y)*T=0:=by
  have e:=(Finset.mem_filter.mp hx).2
  have h:=(Finset.mem_filter.mp hy).2
  unfold ax47 at e h
  linear_combination e-h
 have tz:=(mul_eq_zero.mp d).resolve_left (uoh hq ne).ne_zero
 have r:=(Finset.mem_filter.mp hx).2
 rw[ax47,tz,mul_zero,add_zero] at r
 simp[tz,r] at n
theorem to_linear(hq:q=1\/q=2)(hs:100000001<=S.card)(dep:f.Dependent):
  Nonempty (f.Duo47)\/∃ U:Finset K,∃sub:U⊆S,100000000<=U.card/\(f.restrict sub).Linear:=by
 obtain⟨U,V,R,T,nz,rel⟩:=dep
 have r (z:K)(hz:z∈S):
   f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T:=by
  unfold bx47 ax47 zc47
  rw[mul_zero,add_zero,<- pow_mul]
  exact rel z hz
 have n:=f.nontrivial hq (by omega) nz r
 by_cases e:rs47 R T U 0 V=0
 ·right
  obtain⟨u,v,d,dn,s⟩:=f.lin_slope hq (by omega) nz e r
  let J:=S.filter fun z=> ¬ax47 (zc47 q z) R T=0
  have sub:J⊆S:=Finset.filter_subset _ _
  have c:=Finset.card_filter_add_card_filter_not (s:=S) (fun z=>ax47 (zc47 q z) R T=0)
  have small:=ax_lost (S:=S) hq n
  refine⟨J,sub,?_,u,v,d,dn,?_⟩
  ·unfold J;omega
  intro z hz
  exact s z (sub hz) (Finset.mem_filter.mp hz).2
 left
 have ac (z:K)(hz:z∈S):ax47 (zc47 q z) R T≠0:=by
  intro eq
  have h:=r z hz
  rw[eq,mul_zero] at h
  have t:=(mul_eq_zero.mp h).resolve_left (f.an z hz)
  exact e (by rw[uBFN (zc47 q z),t,eq,mul_zero,zero_mul,add_zero])
 have pair:Pair47 f False R T U 0 V:=⟨ac,r,False.elim,fun _=>⟨rfl,e⟩⟩
 obtain⟨t⟩:=pair.pack hq (by omega)
 exact t.duo hq (by omega)
end ubr
end
namespace Twin
variable {S:ubh D}(f:Twin S)
section
theorem uAXW{a b:K[X]}(h:a^2=b^2):a=b:=by
 have z:(a+b)^2=0:=by rw[add_pow_char _ _ 2,h,CharTwo.add_self_eq_zero]
 exact(eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp z)).trans (CharTwo.neg_eq _)
structure Cool (f:Twin S) where
 α:K[X]
 β:K[X]
 c:K[X]
 n:K[X]
 an:α≠0
 bn:β≠0
 cn:c≠0
 nn:n≠0
 hh:f.H=α^2
 jj:f.J=β^2
 cc:f.C0=c^2
 m2:n^2=f.m*f.E
 qh:f.Q*f.E=n*α^2
 gj:f.g*f.E=n*β^2
theorem cool(flat:f.C0.derivative=0):Nonempty (Cool f):=by
 obtain⟨α,ha⟩:=(uiP _).mp f.Hflat
 obtain⟨β,hb⟩:=(uiP _).mp f.jd
 obtain⟨c,hc⟩:=(uiP _).mp flat
 obtain⟨n,hn⟩:=(uiP _).mp (f.mflat flat)
 have a:α≠0:=by intro z;apply f.Hn;rw[ha,z,zero_pow (by decide:2≠0)]
 have b:β≠0:=by intro z;apply f.Jn;rw[hb,z,zero_pow (by decide:2≠0)]
 have d:c≠0:=by intro z;apply f.cn;rw[hc,z,zero_pow (by decide:2≠0)]
 have n0:n≠0:=by intro z;apply mul_ne_zero f.m0 f.en;rw[hn,z,zero_pow (by decide:2≠0)]
 refine⟨⟨α,β,c,n,a,b,d,n0,ha,hb,hc,hn.symm,?_,?_⟩⟩
 ·rw[<-ha]
  apply uAXW
  rw[mul_pow,mul_pow,<-hn]
  linear_combination -f.E*f.mH flat
 ·rw[<-hb]
  apply uAXW
  rw[mul_pow,mul_pow,<-hn]
  linear_combination -f.E*f.mJ flat
theorem uAEU{F:Type*} [Field F] [CharP F 2](a:F[X]):
  (core47 a).derivative=0:=by
 let g:=core47 a
 have ga:g∣a:=EuclideanDomain.gcd_dvd_left a a.derivative
 have gd:g∣a.derivative:=EuclideanDomain.gcd_dvd_right a a.derivative
 have eg:=congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab a a.derivative)
 simp only[derivative_add,derivative_mul,ukK,zero_mul,zero_add] at eg
 have dg:g∣g.derivative:=by
  change g∣(EuclideanDomain.gcd a a.derivative).derivative
  rw[eg]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left ga _))
   (dvd_mul_of_dvd_left gd _)
 by_cases h:g.natDegree=0
 ·exact derivative_of_natDegree_zero h
 by_contra nz
 exact((Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd dg nz))
theorem uASs{F:Type*} [Field F]{a:F[X]}(an:a≠0):core47 a≠0:=by
 have d:core47 a∣a:=EuclideanDomain.gcd_dvd_left a a.derivative
 intro h;rw[h] at d;exact an (zero_dvd_iff.mp d)
include f in
private theorem corePaid78 :
 (denominator f.E).natDegree+2097166+10*D.n3<=
   6*cost D+8*(D.n0+D.n1)+(denominator (D.gj 2)).natDegree:=by
 let j:=algebraMap K (AlgebraicClosure K)
 let R:=loc (Frame.ueZ D)
 let M:=((D.gj 2).map j).roots.toFinset∪(R.map j).roots.toFinset
 have coreFact (P:K[X])(n:P≠0):core47 P*denominator P=P:=
  (co75 n).2
 have ce (x:AlgebraicClosure K)(P:K[X])(n:P≠0):
   v4 j x (core47 P)=v4 j x P-v4 j x P%2:=by
  have eq:=congrArg (v4 j x) (coreFact P n)
  rw[vmul j x (uASs n) (uta _ n).1] at eq
  have val:=uAk9 j P n x
  unfold v4 mult at *
  omega
 have point (x:AlgebraicClosure K):
   v4 j x (core47 (D.gj 2))+2*v4 j x R<=v4 j x (core47 f.E):=by
  rw[ce _ _ D.ucc,ce _ _ f.en]
  have h:=f.uA2d j x
  have nr:=vnn j x R
  change _+3*v4 j x R<=_ at h
  omega
 have due:=(Finset.sum_le_sum (s:=M) (fun x _=>point x)).trans (vSum j _ M)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,vFull j R M Finset.subset_union_right] at due
 have sub:((core47 (D.gj 2)).map j).roots.toFinset⊆M:=by
  intro x hx
  have root:=(mem_roots ((Polynomial.map_ne_zero_iff j.injective).mpr (uASs D.ucc))).mp (Multiset.mem_toFinset.mp hx)
  apply Finset.mem_union_left
  apply Multiset.mem_toFinset.mpr
  apply(mem_roots ((Polynomial.map_ne_zero_iff j.injective).mpr D.ucc)).mpr
  rw[<-coreFact _ D.ucc,Polynomial.map_mul]
  rw[Polynomial.IsRoot.def,eval_mul,root.eq_zero,zero_mul]
 rw[vFull j _ M sub,show R.natDegree=D.n3 from Frame.urk] at due
 have a:=unP _ D.ucc
 have b:=unP _ f.en
 have c:=(degABC D).1
 have slack:=f.slack
 have sy:=f.cap.syz
 have len:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
set_option maxHeartbeats 2200000 in
include f in
private theorem triple80(p:Cool f)(u:K[X])(ha:u∣D.gj 2)(hb:u∣D.gj 1)(cop:IsCoprime u Ndom):
  2*u.natDegree+2*(denominator (D.gj 2)).natDegree+14*D.n3+2097168<=10*cost D+8*(D.n0+D.n1):=by
 let R:=loc (Frame.ueZ D)
 let L:=loc (low D)
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ndomN f.m0)
 have ln:L≠0:=udS _
 have rn:R≠0:=udS _
 have eq:Ndom*p.n^2=D.gj 1*L^2*f.E:=by rw[p.m2,<-mul_assoc,<-f.mm]
 have cut:R^3∣p.n:=by
  apply umV
  intro j hj
  let i:=RingHom.id K
  let x:=BinaryIRSProfile.domain j
  have hit:0<v4 i x R:=by
   have h:=vdvd i x rn (loc_factor j _ hj)
   have xh:0<v4 i x (X-C (BinaryIRSProfile.domain j)):=by
    apply(vroot i x (X_sub_C_ne_zero _)).mpr
    change Polynomial.eval (i (BinaryIRSProfile.domain j)) _=0
    rw[veval];simp
   exact xh.trans_le h
  have vm:=(Frame.u5U (S:=S) i x bn j rfl (Finset.mem_filter.mp hj).2).2.2.1
  have te:=f.tE60 i x hit
  have vc:=vnode i x
  have nn:=vnn i x L
  have ve:=congrArg (v4 i x) eq
  rw[vmul i x ndomN (pow_ne_zero 2 p.nn),vmul i x (mul_ne_zero bn (pow_ne_zero _ ln)) f.en,
    vmul i x bn (pow_ne_zero _ ln),vpow i x p.nn,vpow i x ln] at ve
  apply(le_rootMultiplicity_iff p.nn).mp
  change 3<=rootMultiplicity x p.n
  have low:(3:ℤ)<=v4 i x p.n:=by norm_num at ve;omega
  unfold v4 mult at low
  simpa [i] using low
 have dl:L∣p.n:=by
  have dis:L∣Ndom:=by rw[uAXz];exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  have sf:Squarefree Ndom:=by rw[uAXz];exact ubr.uAGD _
  have hit:L^2∣Ndom*p.n^2:=by rw[eq];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have sl:=sf.squarefree_of_dvd dis
  obtain⟨q,hq⟩:=dis
  rw[hq] at sf
  rw[sq,hq,mul_assoc] at hit
  exact(sl.dvd_pow_iff_dvd (by decide:2≠0)).mp ((squarefree_mul_iff.mp sf).1.isCoprime.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left ln).mp hit))
 have sub:R*L∣Ndom:=by
  have dis:Disjoint (Frame.ueZ D) (low D):=by
   rw[Finset.disjoint_left]
   intro j hj hl
   have a:=(Finset.mem_filter.mp hj).2
   have b:=(Finset.mem_filter.mp hl).2
   omega
  rw[uAXz]
  unfold R L loc
  rw[<-Finset.prod_union dis]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
 have sf:Squarefree Ndom:=by rw[uAXz];exact ubr.uAGD _
 have cr:=(squarefree_mul_iff.mp (sf.squarefree_of_dvd sub)).1.isCoprime
 obtain⟨w,ew⟩:=cr.pow_left.mul_dvd cut dl
 have wn:=right_ne_zero_of_mul (show R^3*L*w≠0 by rw[<-ew];exact p.nn)
 have uw:u∣w^2:=by
  have uv:=cop.of_isCoprime_of_dvd_right sub
  apply((uv.of_mul_right_left.pow_right.mul_right uv.of_mul_right_right).pow_right).dvd_of_dvd_mul_left
  rw[<-mul_pow,<-ew]
  apply cop.dvd_of_dvd_mul_left
  rw[eq]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _
 obtain⟨x,ex⟩:=ha
 have xn:=right_ne_zero_of_mul (show u*x≠0 by rw[<-ex];exact D.ucc)
 have un:=left_ne_zero_of_mul (show u*x≠0 by rw[<-ex];exact D.ucc)
 have sfa:Squarefree (denominator (D.gj 2)):=Polynomial.Separable.squarefree (ueT _ D.ucc)
 have price:(denominator (D.gj 2)).natDegree<=(x*w).natDegree:=by
  apply natDegree_le_of_dvd _ (mul_ne_zero xn wn)
  apply(sfa.dvd_pow_iff_dvd (by decide:2≠0)).mp
  apply dvd_trans (show denominator (D.gj 2)∣D.gj 2 from ⟨core47 (D.gj 2),by rw[mul_comm];exact(co75 D.ucc).2.symm⟩)
  rw[ex,mul_pow,mul_comm (x^2)]
  exact mul_dvd_mul uw (dvd_pow_self x (by decide:2≠0))
 rw[natDegree_mul xn wn] at price
 have m:=congrArg natDegree eq
 have nw:=congrArg natDegree ew
 have ax:=congrArg natDegree ex
 rw[natDegree_mul (mul_ne_zero bn (pow_ne_zero _ ln)) f.en,natDegree_mul bn (pow_ne_zero _ ln),
   natDegree_pow,natDegree_mul ndomN (pow_ne_zero _ p.nn),natDegree_pow,udu] at m
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ rn) ln) wn,natDegree_mul (pow_ne_zero _ rn) ln,natDegree_pow] at nw
 rw[natDegree_mul un xn] at ax
 have raw:=f.cap.raw
 have sy:=f.cap.syz
 have up:f.E.natDegree+2097166+8*D.n3<=7*cost D+8*(D.n0+D.n1):=by
  have len:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
  have hi:=f.cap.high
  have ee:=f.even67
  omega
 have da:=(degABC D).1
 have db:=(degABC D).2.1
 unfold wY at db
 have lr:R.natDegree=D.n3:=Frame.urk
 have ll:L.natDegree=D.n0+D.n1:=by unfold L;rw[loc_deg,low_card]
 omega
theorem uCc0(flat:f.C0.derivative=0)
 (bonus:1000000*(cost D:ℤ)+2434298*D.n0+1217079*D.n1-
  1122903*D.n3-74742*(denominator (D.gj 2)).natDegree<296892000000):
 ubr.u9c D:=by
 have raw:=f.cap.raw
 have sy:=f.cap.syz
 have hi:=f.cap.high
 have ee:=f.even67
 have len:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 have h:2097166+11*D.n3<=7*cost D+8*(D.n0+D.n1):=by omega
 have upper:f.E.natDegree+2097166+8*D.n3<=7*cost D+8*(D.n0+D.n1):=by omega
 have width79:=f.width63
 rw[loc_deg,low_card] at width79
 refine⟨by clear*-bonus;omega,by clear*-width79;omega,Or.inr ?_⟩
 obtain⟨p⟩:=f.cool flat
 refine⟨f.triple80 p,?_⟩
 by_cases ok:8*cost D+10*(D.n0+D.n1)<=2097154+2*(denominator (D.gj 2)).natDegree+5*D.n3
 ·exact Or.inl ok
 right
 push Not at ok
 obtain⟨R,eq⟩:=(uiP _).mp (uAEU f.E)
 have red:R^2*denominator f.E=f.E:=by
  rw[<-eq]
  exact(co75 f.en).2
 have rn:R≠0:=by intro h;apply f.en;rw[<-red,h,zero_pow (by decide:2≠0),zero_mul]
 have rp:R∣p.n:=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[p.m2,<-red]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
 obtain⟨w,ew⟩:=rp
 have wn:w≠0:=right_ne_zero_of_mul (show R*w≠0 by rw[<-ew];exact p.nn)
 by_cases small:8*cost D+9*(D.n0+D.n1)+(denominator f.E).natDegree<=2097154+2*(denominator (D.gj 2)).natDegree+5*D.n3
 ·refine⟨denominator f.E,w,0,(uta _ f.en).1,wn,?_,by simp,by simpa using small⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 rn)
  calc
   _=Ndom*(R*w)^2:=by ring
   _=D.gj 1*loc (low D)^2*f.E:=by rw[<-ew,f.mm,p.m2,mul_assoc]
   _=R^2*(D.gj 1*loc (low D)^2*denominator f.E):=by
    conv_lhs=>rw[<-red]
    ring
 refine⟨f.E,p.n,3,f.en,p.nn,by rw[p.m2,<-mul_assoc,<-f.mm],?_,?_⟩
 ·apply umV
  intro j hj
  let i:=RingHom.id K
  let x:=BinaryIRSProfile.domain j
  have hit:0<v4 i x (loc (Frame.ueZ D)):=by
   have h:=vdvd i x (udS (Frame.ueZ D)) (loc_factor j _ hj)
   have xh:0<v4 i x (X-C (BinaryIRSProfile.domain j)):=by
    apply(vroot i x (X_sub_C_ne_zero _)).mpr
    change Polynomial.eval (i (BinaryIRSProfile.domain j)) _=0
    rw[veval];simp[x,i]
   exact xh.trans_le h
  have low:=f.tE60 i x hit
  apply(le_rootMultiplicity_iff f.en).mp
  unfold v4 mult at low
  simpa [i,x] using low
 ·push Not at small
  have u:=f.corePaid78
  have ds:=unP _ D.ucc
  have ax:=(degABC D).1
  linarith only[ee,bonus,ok,u,h,Nat.zero_le D.n0,Nat.zero_le D.n3,small,upper,ds,ax]
namespace Cool
variable {f:Twin S}(p:Cool f)
include p
end Cool
end
end Twin
namespace Twin.Cool
variable {S:ubh D}{f:Twin S}(p:Cool f)
section
structure Link (p:Cool f) where
 w:K[X]
 r:K[X]
 wn:w≠0
 ws:w^2=p.n*f.E*f.Y
 wa:p.α*w=f.E*f.Δ*loc (low D)*loc (off S)*(f.B+delta S*loc (off S)*p.c)
 rs:f.r*loc (low D)*f.E=p.n*r^2
 mw:Ndom*w=p.n*loc (low D)*loc (off S)*(p.α*S.R+delta S*r)
namespace Link
variable {p:Cool f}(v:Link p)
noncomputable def G:=p.n*loc (low D)*f.E*p.α+loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*v.w
end Link
end
end Twin.Cool
namespace Twin.Cool.Link
variable {S:ubh D}{f:Twin S}{p:Cool f}(v:Link p)
section
end
section
variable {F:Type*} [Field F](i:K →+* F)(x:F)
end
section
variable {F:Type*} [Field F](i:K →+* F)(x:F)
end
section
structure Bridge (v:Link p) where
 W:K[X]
 H:K[X]
 U:K[X]
 HH:H^2=(D.gj 2*(p.n*loc (low D))).derivative
 UU:U^2=(loc (off S)*W).derivative
 gw:v.G*v.w=delta S*(W+p.n*loc (low D)*f.E^2*loc (low D)*loc (off S)^2*f.Δ*p.c)
namespace Bridge
variable {v:Link p}(b:Bridge v)
end Bridge
end
end Twin.Cool.Link
section
theorem utX{F:Type*} [Field F] [IsAlgClosed F](i:K →+* F)
  {A B:K[X]}(an:A≠0)(v: ∀ x:F,At4 i x B (v4 i x A)):A∣B:=by
 by_cases z:B=0
 ·rw[z];exact dvd_zero _
 apply(Polynomial.map_dvd_map' i).mp
 apply((IsAlgClosed.splits _).dvd_iff_roots_le_roots (mapN i an) (mapN i z)).mpr
 rw[Multiset.le_iff_count]
 intro y
 rw[count_roots,count_roots]
 have h:=v y z
 unfold v4 mult at h
 omega
namespace Twin.Cool
variable {S:ubh D}{f:Twin S}(p:Cool f)
noncomputable def Uden:=
 C f.γ*D.gj 2*f.E*loc (low D)*loc (off S)*f.Δ*f.Z0+
 p.n*p.β^2*loc (low D)*loc (off S)^2*delta S*f.Δ*f.B
end Twin.Cool
end
namespace Twin.Cool.Link
variable {S:ubh D}{f:Twin S}{p:Cool f}(v:Link p)
namespace Bridge
variable {v:Link p}(b:Bridge v)
noncomputable def Fdual (θ:K[X]):=
 θ*f.E*b.H*v.w+p.n*p.β*delta S*b.U
end Bridge
end Twin.Cool.Link
namespace Twin
theorem uBhu{F:Type*} [Field F] [CharP F 2]{a b c g:F[X]}
  (gs:g^2=core47 a)(dv:c^2∣a*b^2):c∣g*b:=by
 obtain⟨r,h⟩:=dv
 have e:=congrArg derivative h
 rw[derivative_mul,uc9,mul_zero,add_zero,derivative_mul,
  uc9,zero_mul,zero_add] at e
 apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow,gs,core47,EuclideanDomain.gcd_eq_gcd_ab,add_mul,
   mul_right_comm a _ (b^2),mul_right_comm a.derivative _ (b^2),h,e]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
   (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
namespace Cool.Link.Bridge
variable {S:ubh D}{f:Twin S}{p:Cool f}{v:Link p}(b:Bridge v)
end Cool.Link.Bridge
end Twin
namespace Twin.Cool.Link.Bridge
variable {S:ubh D}{f:Twin S}{p:Cool f}{v:Link p}
variable (b:Bridge v)
structure Fuse (b:Bridge v) where
 θ:K
 g:K[X]
 h:K[X]
 D0:K[X]
 ht:(C θ)^2=C f.γ
 gs:g^2=core47 (D.gj 2)
 gn:g≠0
 lh:g*b.Fdual (C θ)=p.n*f.E*p.α*h
 norm:p.Uden=p.n*p.α^2*D0
namespace Fuse
variable {b:Bridge v}(z:Fuse b)
end Fuse
end Twin.Cool.Link.Bridge
namespace Twin.Cool
variable {S:ubh D}{f:Twin S}(p:Cool f)
theorem a4:p.α^4=C f.μ*D.gj 2*f.E+Ndom*p.β^4:=by
 have h:=f.Hsq
 rw[p.hh,p.jj,<-pow_mul,<-pow_mul] at h
 norm_num at h
 linear_combination -h-Ndom*p.β^4*CharTwo.two_eq_zero (R:=K[X])
theorem meb:Ndom*f.E*D.gj 1*loc (low D)^2=(Ndom*p.n)^2:=by
 rw[mul_pow,p.m2]
 linear_combination Ndom*f.E*f.mm
namespace Link
variable {p:Cool f}(v:Link p)
structure Root (v:Link p) where
 ρ:K[X]
 V:K[X]
 vn:V≠0
 pf:ph S=loc (ueL S)^3*ρ
 vw:v.w=p.n*V
 dv:(f.E*loc (low D)*loc (off S)*ρ).derivative=V^4
end Link
end Twin.Cool
namespace Twin.Cool.Link.Root
variable {S:ubh D}{f:Twin S}{p:Cool f}{v:Link p}
variable (s:Root v)(b:Bridge v)
section
variable {F:Type*} [Field F](i:K →+* F)(x:F)
noncomputable def lp (p:Cool f):=loc (low D)^2*f.E^3*loc (off S)^2*f.Δ*p.c
end
section
noncomputable def g1:=loc (low D)*f.E*p.α+loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*s.V
structure Small (s:Root v)(b:Bridge v) where
 C1:K[X]
 Z1:K[X]
 cw:f.E*b.W=p.n*C1
 cq:s.V*f.E*v.G=delta S*(C1+lp p)
 gz:f.E*s.g1=f.Δ*Z1
 zd:Z1^2=(D.gj 2*f.E*loc (low D)*loc (off S)*C1).derivative
namespace Small
variable {s:Root v}{b:Bridge v}(h:Small s b)
end Small
end
end Twin.Cool.Link.Root
namespace Twin.Cool.Link.Root
variable {S:ubh D}{f:Twin S}{p:Cool f}{v:Link p}
variable (s:Root v)
section
noncomputable def F:=C f.μ*(f.E*loc (low D)*loc (off S)*s.ρ)
structure Jet (s:Root v) where
 ZZ:K[X]
 Rr:K[X]
 J:K[X]
 θ:K
 ht:(C θ)^2=C f.γ
 zs:ZZ^2=s.F+Ndom*s.V^4
 zd:ZZ.derivative=C f.μ*J^2
 zr:ZZ=Rr^2+Ndom*J^2
namespace Jet
variable {s:Root v}(j:Jet s)
end Jet
end
end Twin.Cool.Link.Root
namespace Twin.Cool.Link.Root.Jet
variable {S:ubh D}{f:Twin S}{p:Cool f}{v:Link p}
variable {s:Root v}(j:Jet s)
structure Low (j:Jet s) where
 m:K[X]
 m0:K[X]
 u:K[X]
 t:K[X]
 y:K[X]
 mm:Ndom=m0+m^4
 md:m.derivative.natDegree<=0
 m0d:m0.natDegree<4
 al:p.α=u+m*p.β
 rt:j.Rr=t+m*s.V+m^2*j.J
 qy:p.α*j.J+p.β*s.V=f.Δ*y
namespace Low
variable {j:Jet s}(r:Low j)
end Low
end Twin.Cool.Link.Root.Jet
namespace Twin.Cool.Link.Root
variable {S:ubh D}{f:Twin S}{p:Cool f}{v:Link p}
variable (s:Root v)
section
variable {F:Type*} [Field F](i:K →+* F)(x:F)
end
section
variable {F:Type*} [Field F](i:K →+* F)(x:F)
end
section
end
end Twin.Cool.Link.Root
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthShiftRatio47
end ProofsGroupOfFourthShiftRatio47
