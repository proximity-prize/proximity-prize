import ProximityPrize.SubmissionBinaryLower.ExtraLong74
import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.CubicLayer67
import ProximityPrize.SubmissionBinaryLower.JointMain67
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.C71
open Polynomial ukp u3V R67
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation "ι" => (algebraMap F[X] (RatFunc F))
def poly(a b c d:F[X]):F[X][X]:=C d+C c*Polynomial.X+C b*Polynomial.X^2+C a*Polynomial.X^3
lemma sizes{m:ℕ}{a b c d:F[X]}
 (g:a.natDegree<=m)(db:b.natDegree<=m)(h:c.natDegree<=m)(k:d.natDegree<=m):
 (poly a b c d).natDegree<=3/\wdegBi 0 (poly a b c d)<=m:=by
 have e:(poly a b c d).natDegree<=3:=by
  unfold poly
  compute_degree!
 refine⟨e,?_⟩
 unfold wdegBi;rw[Finset.sup_le_iff]
 intro j f
 have l:=(le_trans (le_natDegree_of_ne_zero (mem_support_iff.mp f)) e)
 interval_cases j<;>simp[poly,coeff_X_pow,coeff_mul_X_pow]<;>assumption
lemma val{a b c d p e:F[X]}(f:e≠0):
  eval₂ ι (ι p/ι e) (poly a b c d)*ι e^3=ι (XL a b c d p e):=by
 have g:ι e≠0:=fun z=>f ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
 simp only[poly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,XL,map_add,map_mul,map_pow]
 field_simp
<;>ring
private lemma bound{A:F[X][X]}{p e:F[X]}(h:A.natDegree<=2)
 (b:wdegBi 0 A<=27)(c:e≠0)(k:p.natDegree<=237)(g:e.natDegree<=237):
 ∃P:F[X],P.natDegree<=501/\eval₂ ι (ι p/ι e) A*ι e^2=ι P:=by
 have d:ι e≠0:=fun z=>c ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
 have a (i:ℕ):(A.coeff i).natDegree<=27:=by
  by_cases z:A.coeff i=0
  ·simp[z]
  exact le_trans (by simpa [wdegBi] using (Finset.le_sup (f:=fun j=>(A.coeff j).natDegree+j*0)
   (mem_support_iff.mpr z))) b
 refine⟨A.coeff 0*e^2+A.coeff 1*p*e+A.coeff 2*p^2,?_,?_⟩
 ·have l:=a 0
  have m:=a 1
  have n:=a 2
  apply(natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  ·apply natDegree_mul_le.trans;apply(Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
  apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 rw[eval₂_eq_sum_range' ι (show A.natDegree<3 by omega)]
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,zero_mul,one_mul,pow_zero,pow_one,
    map_add,map_mul,map_pow]
 field_simp
<;>ring
lemma coprime{A B:F[X][X]}{p e h:F[X]}
 (l:e≠0)(y:p.natDegree<=237)(x:e.natDegree<=237)(M:h.natDegree=512)
 (a:A.natDegree<=3)(b:B.natDegree<=3)(t:wdegBi 0 A<=27)(w:wdegBi 0 B<=27)
 (f:eval₂ ι (ι p/ι e) A≠0)
 (d:eval₂ ι (ι p/ι e) A*ι h+eval₂ ι (ι p/ι e) B=0):
 IsRelPrime (A.map ι) (B.map ι):=by
 have c:=IsFractionRing.injective F[X] (RatFunc F)
 have D:h≠0:=by intro z;rw[z,natDegree_zero] at M;omega
 have N:ι h≠0:=fun z=>D (c (z.trans (map_zero ι).symm))
 have o:A≠0:=by intro z;apply f;rw[z,eval₂_zero]
 have J:B≠0:=by intro z;rw[z,eval₂_zero,add_zero] at d;exact mul_ne_zero f N d
 intro q C O
 have G:q≠0:=by
  rintro rfl
  exact(Polynomial.map_ne_zero_iff c).mpr o (zero_dvd_iff.mp C)
 by_contra k
 have S:0<q.natDegree:=by
  by_contra! Q
  apply k
  rw[Polynomial.isUnit_iff_degree_eq_zero,degree_eq_natDegree G,show q.natDegree=0 by omega]
  rfl
 obtain⟨g,gp,gn,gd,ga⟩:=u4M q G
 obtain⟨r,ar⟩:=gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans C)
 obtain⟨s,bs⟩:=gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans O)
 have H:r≠0:=by intro z;apply o;rw[ar,z,mul_zero]
 have I:s≠0:=by intro z;apply J;rw[bs,z,mul_zero]
 rw[ar,natDegree_mul gn H] at a
 rw[bs,natDegree_mul gn I] at b
 change agy 0 A<=27 at t
 change agy 0 B<=27 at w
 rw[ar,cMz 0 gn H] at t
 rw[bs,cMz 0 gn I] at w
 obtain⟨u,du,eu⟩:=bound (show r.natDegree<=2 by omega)
  (show agy 0 r<=27 by omega) l y x
 obtain⟨v,dv,ev⟩:=bound (show s.natDegree<=2 by omega)
  (show agy 0 s<=27 by omega) l y x
 rw[ar,eval₂_mul] at f
 rw[ar,bs,eval₂_mul,eval₂_mul,mul_assoc,<-mul_add] at d
 have n:=(mul_eq_zero.mp d).resolve_left (left_ne_zero_of_mul f)
 have m:ι e≠0:=fun z=>l (c (z.trans (map_zero ι).symm))
 have R:u≠0:=by
  intro z
  rw[z,map_zero] at eu
  exact mul_ne_zero (right_ne_zero_of_mul f) (pow_ne_zero 2 m) eu
 have j:u*h+v=0:=by
  apply c
  rw[map_add,map_mul,map_zero,<-eu,<-ev]
  linear_combination (ι e)^2*n
 have P:=natDegree_mul R D
 rw[eq_neg_of_add_eq_zero_left j,natDegree_neg] at P
 omega
open A67
lemma iz6{a b c d r s t u p e h:F[X]}{m:ℕ}
 (l:e≠0)(C:p.natDegree<=237)(w:e.natDegree<=237)(G:h.natDegree=512)
 (v:m<=27)
 (T:a.natDegree<=m)(db:b.natDegree<=m)(U:c.natDegree<=m)(V:d.natDegree<=m)
 (W:r.natDegree<=m)(ds:s.natDegree<=m)(dt:t.natDegree<=m)(du:u.natDegree<=m)
 (O:XL a b c d p e≠0)
 (D:XL a b c d p e*h+XL r s t u p e=0):
 let A:=poly a b c d
 let B:=poly r s t u
 let R:=resultant A B A.natDegree B.natDegree
 R≠0/\R.natDegree<=6*m/\0<A.natDegree+B.natDegree:=by
 intro A B R
 have f:=IsFractionRing.injective F[X] (RatFunc F)
 have I:h≠0:=by intro z;rw[z,natDegree_zero] at G;omega
 have n:ι e≠0:=fun z=>l (f (z.trans (map_zero ι).symm))
 have h1:ι h≠0:=fun z=>I (f (z.trans (map_zero ι).symm))
 have H:eval₂ ι (ι p/ι e) A*ι e^3=ι (XL a b c d p e):=val l
 have i:eval₂ ι (ι p/ι e) B*ι e^3=ι (XL r s t u p e):=val l
 have o:eval₂ ι (ι p/ι e) A≠0:=by
  intro z;apply O;apply f;rw[<-H,z,zero_mul,map_zero]
 have g:eval₂ ι (ι p/ι e) A*ι h+eval₂ ι (ι p/ι e) B=0:=by
  apply mul_right_cancel₀ (pow_ne_zero 3 n)
  rw[add_mul,mul_right_comm,H,i,zero_mul,<-map_mul,<-map_add,D,map_zero]
 have J:A≠0:=by intro z;apply o;rw[z,eval₂_zero]
 have M:B≠0:=by intro z;rw[z,eval₂_zero,add_zero] at g;exact mul_ne_zero o h1 g
 obtain⟨a3,ah⟩:=sizes T db U V
 obtain⟨b3,bh⟩:=sizes W ds dt du
 have S:=coprime l C w G a3 b3 (ah.trans v) (bh.trans v) o g
 refine⟨u8Z A B J M S,?_,?_⟩
 ·have q:=urX 0 m m A.natDegree B.natDegree A B ah bh le_rfl le_rfl
  have j:=Nat.mul_le_mul_right m a3
  have k:=Nat.mul_le_mul_right m b3
  exact q.trans ((Nat.sub_le _ _).trans ((Nat.add_le_add k j).trans (by omega)))
 by_contra! P
 have N:A.natDegree<=2:=by omega
 have Q:B.natDegree<=2:=by omega
 obtain⟨x,dx,ex⟩:=bound N (ah.trans v) l C w
 obtain⟨y,dy,ey⟩:=bound Q (bh.trans v) l C w
 have xn:x≠0:=by intro z;rw[z,map_zero] at ex;exact mul_ne_zero o (pow_ne_zero 2 n) ex
 have lk:x*h+y=0:=by
  apply f;rw[map_add,map_mul,map_zero,<-ex,<-ey]
  linear_combination (ι e)^2*g
 have hu:=natDegree_mul xn I
 rw[eq_neg_of_add_eq_zero_left lk,natDegree_neg] at hu
 omega
private lemma uvf(p:F[X]):derivative (p^2)=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative p) p,CharTwo.add_self_eq_zero]
private lemma flat[PerfectRing F 2]{a b c d l:F[X]}{x z:F}(n:derivative l=C z)(p:z≠0)
 (k:(Polynomial.X-C x)^4∣XL (a^64) (b^64) (c^64) (d^64) l 1):
 a.eval x=0/\b.eval x=0/\c.eval x=0/\d.eval x=0:=by
 have o:(derivative l).eval x≠0:=by rw[n,eval_C];exact p
 simp only[XL,one_pow,mul_one] at k
 let q:=Polynomial.X-C x
 have g:q^4∣a^64*l^2+c^64:=by
  obtain⟨f,h⟩:=k
  change _=q^4*f at h
  have m:=congrArg derivative h
  have t:derivative (q^4)=0:=by rw[show q^4=(q^2)^2 by ring,uvf]
  have s:derivative (l^3)=l^2*C z:=by
   rw[show l^3=l^2*l by ring,derivative_mul,uvf,n,zero_mul,zero_add]
  simp only[map_add,derivative_mul,u0E,s,uvf,n,zero_mul,mul_zero,zero_add,add_zero,t] at m
  refine⟨C z⁻¹*derivative f,?_⟩
  have r:C z⁻¹*C z=1:=by rw[<-C_mul,inv_mul_cancel₀ p,map_one]
  linear_combination C z⁻¹*m-(a^64*l^2+c^64)*r
 have j:q^4∣b^64*l^2+d^64:=by
  have m:a^64*l^3+b^64*l^2+c^64*l+d^64=(a^64*l^2+c^64)*l+(b^64*l^2+d^64):=by ring
  rw[m] at k
  exact(dvd_add_right (dvd_mul_of_dvd_left g l)).mp k
 have e {f:F[X]}(qf:q^4∣f):q^3∣f:=dvd_trans (pow_dvd_pow q (by decide:3<=4)) qf
 obtain⟨za,_,zc⟩:=b1T (a:=a) (b:=0) (c:=c) o (by simpa using e g)
 obtain⟨zb,_,zd⟩:=b1T (a:=b) (b:=0) (c:=d) o (by simpa using e j)
 exact⟨za,zb,zc,zd⟩
def bOy(a b c d r s t u:F[X]):Prop:=∀x:F,
 a.eval x=0->b.eval x=0->c.eval x=0->d.eval x=0->
 r.eval x=0->s.eval x=0->t.eval x=0->u.eval x=0->False
lemma height[PerfectRing F 2] [IsAlgClosed F]{a b c d r s t u p e h M l:F[X]}{m:ℕ}
 (en:e≠0)(dp:p.natDegree<=237)(de:e.natDegree<=237)(dh:h.natDegree=512)
 (dm:m<=27)
 (V:a.natDegree<=m)(db:b.natDegree<=m)(W:c.natDegree<=m)(dd:d.natDegree<=m)
 (dr:r.natDegree<=m)(ds:s.natDegree<=m)(dt:t.natDegree<=m)(du:u.natDegree<=m)
 (T:XL a b c d p e≠0)
 (H:XL a b c d p e*h+XL r s t u p e=0)
 (y:bOy a b c d r s t u)
 {z:F}(N:derivative l=C z)(Q:z≠0)(O:M≠0)
 (o:M∣XL (a^64) (b^64) (c^64) (d^64) l 1)
 (q:M∣XL (r^64) (s^64) (t^64) (u^64) l 1):
 M.natDegree<=18*m:=by
 let A:=poly a b c d
 let B:=poly r s t u
 let R:=resultant A B A.natDegree B.natDegree
 have g:R≠0/\R.natDegree<=6*m/\0<A.natDegree+B.natDegree:=
  iz6 en dp de dh dm V db W dd dr ds dt du T H
 have G (x:F):M.rootMultiplicity x<=3:=by
  by_contra! U
  have J:(Polynomial.X-C x)^4∣M:=(le_rootMultiplicity_iff O).mp (by omega)
  obtain⟨za,zb,zc,zd⟩:=flat N Q (dvd_trans J o)
  obtain⟨zr,zs,zt,zu⟩:=flat N Q (dvd_trans J q)
  exact y x za zb zc zd zr zs zt zu
 have I:M∣R^3:=by
  apply(IsAlgClosed.splits _).dvd_of_roots_le_roots O
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,show R^3=R*R*R by ring,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero g.1 g.1) g.1),rootMultiplicity_mul (mul_ne_zero g.1 g.1)]
  by_cases S:M.eval x=0
  ·let w:=((frobeniusEquiv F 2).symm^[6]) (l.eval x)
   have dw:w^64=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 6
   have f {i j k v:F[X]}(h0:M∣XL (i^64) (j^64) (k^64) (v^64) l 1):
      ((poly i j k v).map (evalRingHom x)).eval w=0:=by
    have P:(XL (i^64) (j^64) (k^64) (v^64) l 1).eval x=0:=by
     obtain⟨s0,hs0⟩:=h0;rw[hs0,eval_mul,S,zero_mul]
    simp only[XL,eval_add,one_pow,mul_one,eval_mul,eval_pow,<-dw] at P
    simp only[poly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X,coe_evalRingHom]
    apply eq_zero_of_pow_eq_zero (n:=2^6)
    rw[add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
    linear_combination P
   have v:R.eval x=0:=by
    change evalRingHom x (resultant A B A.natDegree B.natDegree)=0
    rw[<-Polynomial.resultant_map_map]
    exact uoN.u7K natDegree_map_le natDegree_map_le
      g.2.2 (f o) (f q)
   have pd:=(rootMultiplicity_pos g.1).mpr (show R.IsRoot x from v)
   have:=G x
   omega
  rw[rootMultiplicity_eq_zero S];simp
 have D:=natDegree_le_of_dvd I (pow_ne_zero 3 g.1)
 rw[natDegree_pow] at D
 omega
end
end ProximityPrize.SubmissionBinaryLower.DE.C71
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE.C71
open Polynomial Fq A67 R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
lemma a4M(η:BF64 →+* F):
 let s:=unt η
 ∃ (k:F)(r:F[X]),r.natDegree<=16/\s.t^2=C k*linear η ueg+r:=by
 intro s
 let L:=linear η ueg
 let P:=linear η (Fq.sq aWo)
 have c:s.t^2=P:=by
  change (linear η aWo)^2=linear η (Fq.sq aWo)
  unfold linear;rw[lsq]
 have b:L.natDegree=32:=s.dl
 have e:P.natDegree=32:=by rw[<-c,natDegree_pow,s.dt]
 have h:L≠0:=by intro z;rw[z,natDegree_zero] at b;omega
 have f:L.coeff 32≠0:=by rw[<-b];exact leadingCoeff_ne_zero.mpr h
 let k:=P.coeff 32/L.coeff 32
 refine⟨k,P-C k*L,?_,by change _=C k*L+_;rw[c];ring⟩
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n m
 rw[coeff_sub,coeff_C_mul]
 by_cases d:32<n
 ·rw[coeff_eq_zero_of_natDegree_lt (e.trans_lt d),coeff_eq_zero_of_natDegree_lt (b.trans_lt d)]
  ring
 by_cases p:n=32
 ·subst n;rw[show k=P.coeff 32/L.coeff 32 from rfl,div_mul_cancel₀ _ f,sub_self]
 have nil (xs:List BF64):(linear η xs).coeff n=0:=by
  by_contra l
  obtain⟨j,hj⟩:=usv η xs n l
  have o:4<j:=by
   by_contra! a
   have g:=Nat.pow_le_pow_right (by decide:0<2) a
   omega
  have g:=Nat.pow_le_pow_right (by decide:0<2) (show 5<=j by omega)
  omega
 rw[show P.coeff n=0 from nil _,show L.coeff n=0 from nil _,mul_zero,sub_self]
variable {l y:F[X]}(s:Shape l y)
def ben(s:Shape l y)(p:F[X]):Prop:=
 ∃a b c d:F[X],Block a/\Block b/\Block c/\Block d/\p=a*s.t*l+(b*s.t+c*l+d)
private lemma levels{a b c d:F[X]}(j:Block a)(k:Block b)(m:Block c)(o:Block d):
 let n:=a*s.t*l+(b*s.t+c*l+d)
 (a≠0->a.natDegree+48<=n.natDegree)/\(b≠0->b.natDegree+16<=n.natDegree) /\
 (c≠0->c.natDegree+32<=n.natDegree)/\d.natDegree<=n.natDegree/\n.natDegree%16=0:=by
 dsimp only
 obtain⟨db,dc,dd,qr⟩:=u4i s k m o
 have q:=j.deg
 by_cases z:a=0
 ·rw[z,zero_mul,zero_mul,zero_add]
  exact⟨by tauto,db,dc,dd,by omega⟩
 have dt:=s.dt
 have dl:=s.dl
 have g:s.t≠0:=by intro e;rw[e,natDegree_zero] at dt;omega
 have p:l≠0:=by intro e;rw[e,natDegree_zero] at dl;omega
 have h:(a*s.t*l).natDegree=a.natDegree+48:=by
  rw[natDegree_mul (mul_ne_zero z g) p,natDegree_mul z g];omega
 have f:(a*s.t*l).natDegree≠(b*s.t+c*l+d).natDegree:=by omega
 rw[aJ9 f,h]
 exact⟨fun _=>le_max_left _ _,fun u=>(db u).trans (le_max_right _ _),
  fun u=>(dc u).trans (le_max_right _ _),dd.trans (le_max_right _ _),by omega⟩
lemma ben.Tj{s:Shape l y}{p:F[X]}(h:ben s p):p.natDegree%16=0:=by
 obtain⟨a,b,c,d,ha,hb,hc,hd,rfl⟩:=h
 exact(levels s ha hb hc hd).2.2.2.2
lemma ben.add{s:Shape l y}{p q:F[X]}(h:ben s p)(g:ben s q):ben s (p+q):=by
 obtain⟨a,b,c,d,ha,hb,hc,hd,rfl⟩:=h
 obtain⟨a',b',c',d',h1,h2,h3,h4,rfl⟩:=g
 exact⟨a+a',b+b',c+c',d+d',ha.add h1,hb.add h2,hc.add h3,hd.add h4,by ring⟩
variable [PerfectRing F 2]
lemma ben.sc{s:Shape l y}{p:F[X]}(h:ben s p)(k:F):ben s (C k*p):=by
 obtain⟨a,b,c,d,ha,hb,hc,hd,rfl⟩:=h
 exact⟨_,_,_,_,ha.sc k,hb.sc k,hc.sc k,hd.sc k,by ring⟩
private lemma iY7{a b c d:F[X]}(g:Block a)(m:Block b)(o:Block c)(p:Block d)
 {k:F}{r:F[X]}(j:r.natDegree<=16)(h:s.t^2=C k*l+r):
 let n:=a*s.t*l+(b*s.t+c*l+d)
 ∃u v:F[X],ben s u/\v.natDegree<=n.natDegree/\s.t*n=u+v:=by
 intro n
 obtain⟨da,db,_,_,_⟩:=levels s g m o p
 have f:(a*l*r).natDegree<=n.natDegree:=by
  by_cases z:a=0
  ·simp[z]
  specialize da z
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[s.dl];exact le_trans (by omega) da
 have e:(b*r).natDegree<=n.natDegree:=by
  by_cases z:b=0
  ·simp[z]
  specialize db z;apply natDegree_mul_le.trans;exact le_trans (by omega) db
 refine⟨c*s.t*l+((d+C k*a)*s.t+C k*(C s.β*a+b)*l+C k*(a*s.q)),a*l*r+b*r,
   ⟨_,_,_,_,o,p.add (g.sc k),((g.sc _).add m).sc _,(g.mul s.dq).sc _,rfl⟩,
   (natDegree_add_le _ _).trans (max_le f e),?_⟩
 unfold n
 linear_combination (a*l+b)*h+C k*a*s.low
private lemma iWD{a b c d:F[X]}(f:Block a)(m:Block b)(g:Block c)(o:Block d)
 {k:F}{r:F[X]}(j:r.natDegree<=16)(h:s.t^2=C k*l+r):
 let n:=a*s.t*l+(b*s.t+c*l+d)
 ∃u v:F[X],ben s u/\v.natDegree<=n.natDegree/\l*n=u+v:=by
 intro n
 have e:(a*r).natDegree<=n.natDegree:=by
  by_cases z:a=0
  ·simp[z]
  have p:=(levels s f m g o).1 z
  apply natDegree_mul_le.trans;exact le_trans (by omega) p
 refine⟨(C s.β*a+b)*s.t*l+((a*s.q+c)*s.t+(C k*a+C s.β*c+d)*l+c*s.q),
  a*r,⟨_,_,_,_,(f.sc _).add m,(f.mul s.dq).add g,((f.sc k).add (g.sc _)).add o,g.mul s.dq,rfl⟩,e,?_⟩
 unfold n
 linear_combination a*h+(a*s.t+c)*s.low
lemma bM0{n t p e:F[X]}(q:ben s n)(J:ben s t)
 {k:F}{r:F[X]}(f:r.natDegree<=16)(j:s.t^2=C k*l+r)
 (A:n≠0)(m:e≠0)(o:p*n=e*(y*n+t)):
 ∃i:ℕ,p.natDegree=e.natDegree+8*i/\0 < i:=by
 have x:=q.Tj
 obtain⟨a,b,c,d,ha,hb,hc,hd,split⟩:=q
 obtain⟨u,v,hu,dv,rel⟩:=iY7 s ha hb hc hd f j
 obtain⟨w,z,hw,dz,rel'⟩:=iWD s ha hb hc hd f j
 rw[<-split] at dv dz rel rel'
 let B:=C s.γ*w+C s.δ*u+t
 let Q:=C s.γ*z+C s.δ*v
 have hb:ben s B:=((hw.sc _).add (hu.sc _)).add J
 have b:=hb.Tj
 have P:Q.natDegree<=n.natDegree:=(natDegree_add_le _ _).trans
  (max_le ((natDegree_C_mul_le _ _).trans dz) ((natDegree_C_mul_le _ _).trans dv))
 have O:s.z≠0:=by intro zero;have:=s.dz;rw[zero,natDegree_zero] at this;omega
 have M:(s.z*n).natDegree=8+n.natDegree:=by rw[natDegree_mul O A,s.dz]
 have D:(s.z*n+Q).natDegree=8+n.natDegree:=by
  rw[natDegree_add_eq_left_of_natDegree_lt (show Q.natDegree<(s.z*n).natDegree by omega),M]
 have G:y*n+t=s.z*n+Q+B:=by unfold Q B;linear_combination n*s.high+C s.γ*rel'+C s.δ*rel
 have I:(y*n+t).natDegree=max (8+n.natDegree) B.natDegree:=by
  rw[G,aJ9 (by omega),D]
 have g:y*n+t≠0:=by intro h;rw[h,natDegree_zero] at I;omega
 have N:p≠0:=left_ne_zero_of_mul (o.symm ▸ mul_ne_zero m g)
 have H:=congrArg Polynomial.natDegree o
 rw[natDegree_mul N A,natDegree_mul m g] at H
 exact⟨(p.natDegree-e.natDegree)/8,by omega,by omega⟩
theorem slots(a b c d:F[X]):
 let n:=XL (a^64) (b^64) (c^64) (d^64) l 1
 ben s n/\64*a.natDegree<=n.natDegree/\64*b.natDegree<=n.natDegree /\
 64*c.natDegree<=n.natDegree+64/\64*d.natDegree<=n.natDegree+64 /\
 (n=0->a=0/\b=0/\c=0/\d=0):=by
 intro n
 let A:=a^64
 let B:=b^64+C s.β*A
 let G:=c^64+A*s.q+C s.β*B
 let D:=d^64+B*s.q
 have ha:Block A:=⟨a,rfl⟩
 have hb:Block B:=(show Block (b^64) from ⟨b,rfl⟩).add (ha.sc _)
 have hc:Block G:=((show Block (c^64) from ⟨c,rfl⟩).add (ha.mul s.dq)).add (hb.sc _)
 have hd:Block D:=(show Block (d^64) from ⟨d,rfl⟩).add (hb.mul s.dq)
 have split:n=A*s.t*l+(B*s.t+G*l+D):=by
  unfold n XL D G B A
  linear_combination (a^64*l+b^64+C s.β*a^64)*s.low
 refine⟨⟨_,_,_,_,ha,hb,hc,hd,split⟩,?_⟩
 obtain⟨da,db,dg,dd,_⟩:=levels s ha hb hc hd
 rw[<-split] at da db dg dd
 have ma:A.natDegree≤n.natDegree:=by by_cases z:A=0;·simp[z]
                                     exact le_trans (by omega) (da z)
 have mb:B.natDegree≤n.natDegree:=by by_cases z:B=0;·simp[z]
                                     exact le_trans (by omega) (db z)
 have mg:G.natDegree≤n.natDegree:=by by_cases z:G=0;·simp[z]
                                     exact le_trans (by omega) (dg z)
 have ib:b^64=B-C s.β*A:=by unfold B;ring
 have ic:c^64=G-A*s.q-C s.β*B:=by unfold G;ring
 have id:d^64=D-B*s.q:=by unfold D;ring
 refine⟨by rw[<-natDegree_pow];exact ma,?_,?_,?_,?_⟩
 ·rw[<-natDegree_pow,ib]
  exact(natDegree_sub_le _ _).trans (max_le mb ((natDegree_C_mul_le _ _).trans ma))
 ·rw[<-natDegree_pow,ic]
  exact(natDegree_sub_le _ _).trans (max_le
   ((natDegree_sub_le _ _).trans (max_le (mg.trans (Nat.le_add_right _ _))
     (natDegree_mul_le.trans (Nat.add_le_add ma s.qd))))
   ((natDegree_C_mul_le _ _).trans (mb.trans (Nat.le_add_right _ _))))
 ·rw[<-natDegree_pow,id]
  exact(natDegree_sub_le _ _).trans (max_le (dd.trans (Nat.le_add_right _ _))
    (natDegree_mul_le.trans (Nat.add_le_add mb s.qd)))
 intro nz
 rw[nz,natDegree_zero] at da db dg
 have za:A=0:=by by_contra z;have:=da z;omega
 have zb:B=0:=by by_contra z;have:=db z;omega
 have zg:G=0:=by by_contra z;have:=dg z;omega
 simp only[za,zb,zg,zero_mul,zero_add,nz] at split
 have zd:D=0:=split.symm
 exact⟨eq_zero_of_pow_eq_zero za,eq_zero_of_pow_eq_zero (n:=64) (by simp[ib,zb,za]),
   eq_zero_of_pow_eq_zero (n:=64) (by simp[ic,zg,zb,za]),
   eq_zero_of_pow_eq_zero (n:=64) (by simp[id,zd,zb])⟩
end
end ProximityPrize.SubmissionBinaryLower.DE.C71
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.DE.C71
open Polynomial Fq A67 R67
open scoped Classical
noncomputable section
variable {F:Type} [Field F]
private def band(d s n:ℕ)(x:F[X]):Prop:=
 x=0 \/ ∃i c:ℕ,i<=n/\c<=7/\x.natDegree=d+i*s+c
private lemma top{d s n:ℕ}(q:7<s){a b:F[X]}
 (m:a=0\/∃c:ℕ,c<=7/\a.natDegree=d+(n+1)*s+c)
 (g:band d s n b):band d s (n+1) (a+b):=by
 rcases m with l|⟨c,o,e⟩
 ·rw[l,zero_add]
  rcases g with h|⟨i,v,j,k,f⟩
  ·exact .inl h
  exact .inr ⟨i,v,by omega,k,f⟩
 have p:b.natDegree<a.natDegree:=by
  rw[e,Nat.succ_mul]
  rcases g with h|⟨i,v,j,k,f⟩
  ·rw[h,natDegree_zero];omega
  have:=Nat.mul_le_mul_right s j
  omega
 exact .inr ⟨n+1,c,le_rfl,o,(natDegree_add_eq_left_of_natDegree_lt p).trans e⟩
private lemma gk6{a b c d u v:F[X]}{s:ℕ}(f:7<s)(e:u≠0)(g:v≠0)
 (du:u.natDegree=v.natDegree+s)
 (h:a.natDegree<=7)(db:b.natDegree<=7)(j:c.natDegree<=7)(k:d.natDegree<=7):
 band (3*v.natDegree) s 3 (XL a b c d u v):=by
 unfold XL
 rw[add_assoc,add_assoc]
 apply top (n:=2) f
 ·by_cases z:a=0
  ·left;rw[z,zero_mul]
  right;refine⟨_,h,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ e),natDegree_pow];omega
 apply top (n:=1) f
 ·by_cases z:b=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ e)) g,
    natDegree_mul z (pow_ne_zero _ e),natDegree_pow];omega
 apply top (n:=0) f
 ·by_cases z:c=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine⟨_,j,?_⟩
  rw[natDegree_mul (mul_ne_zero z e) (pow_ne_zero _ g),natDegree_mul z e,natDegree_pow];omega
 by_cases z:d=0
 ·left;rw[z,zero_mul]
 right;refine⟨0,_,le_rfl,k,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ g),natDegree_pow];omega
private lemma eKm{i m n d a b:ℕ}(g:1<=i)(k:i<=29)(h:m<=3)(j:n<=3)
 (e:a<=7)(f:b<=7)
 (c:512+(d+m*(8*i)+a)=d+n*(8*i)+b):False:=by
 interval_cases m<;>interval_cases n<;>omega
variable [CharP F 2]
private lemma core[IsAlgClosed F] [PerfectRing F 2](η:BF64 →+* F)
 {e p a b c d r s t u:F[X]}{m:ℕ}
 (O:IsCoprime e p)(C:e≠0)(top:164<=max p.natDegree e.natDegree)
 (W:p.natDegree<=237)(P:e.natDegree<=237)(dm:m<=27)
 (da:a.natDegree<=m)(db:b.natDegree<=m)(dc:c.natDegree<=m)(dd:d.natDegree<=m)
 (dr:r.natDegree<=m)(ds:s.natDegree<=m)(dt:t.natDegree<=m)(du:u.natDegree<=m)
 (V:a≠0\/b≠0\/c≠0\/d≠0)
 (D:bOy a b c d r s t u)
 (A:XL a b c d p e*linear η aph+XL r s t u p e=0)
 (g:p*XL (a^64) (b^64) (c^64) (d^64) (linear η ueg) 1=
  e*(linear η akR*XL (a^64) (b^64) (c^64) (d^64) (linear η ueg) 1+
  XL (r^64) (s^64) (t^64) (u^64) (linear η ueg) 1)):False:=by
 let l:=linear η ueg
 let y:=linear η akR
 let h:=linear η aph
 let N:=XL (a^64) (b^64) (c^64) (d^64) l 1
 let T:=XL (r^64) (s^64) (t^64) (u^64) l 1
 have dy:y.natDegree=32:=Kt η akR 5 (by decide) (by decide+kernel)
 have H:h.natDegree=512:=bHJ η
 have Q:h≠0:=by intro z;rw[z,natDegree_zero] at H;omega
 obtain⟨ns,an,bn,cn,dn,eq⟩:=slots (unt η) a b c d
 obtain⟨ts,rn,sn,tn,un,_⟩:=slots (unt η) r s t u
 have U:N≠0:=by intro z;obtain⟨za,zb,zc,zd⟩:=eq z;exact V.elim (· za) (fun x=>x.elim (· zb) (fun v=>v.elim (· zc) (· zd)))
 change p*N=e*(y*N+T) at g
 change XL a b c d p e*h+XL r s t u p e=0 at A
 obtain⟨k,q,small,red⟩:=a4M η
 obtain⟨i,di,pos⟩:=bM0 (unt η) ns ts small red U C g
 have hp:164<=p.natDegree:=by omega
 have J:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have o:XL a b c d p e≠0:=by
  intro zero
  let w:Fin 4->F[X]:=![a,b,c,d]
  have f (j:Fin 4):(w j).natDegree<=27:=by fin_cases j<;>simp[w]<;>omega
  have I:(∑j:Fin 4,w j*e^j.val*p^(3-j.val))=0:=by
   rw[Fin.sum_univ_four]
   change a*e^0*p^3+b*e^1*p^2+c*e^2*p^1+d*e^3*p^0=0
   unfold XL at zero
   linear_combination zero
  have z:=uk4.b2b J O.symm 3 w (by
   intro j dv
   by_contra ne
   have:=natDegree_le_of_dvd dv ne
   have:=f j
   omega) I
  exact V.elim (· (z 0)) (fun x=>x.elim (· (z 1)) (fun v=>v.elim (· (z 2)) (· (z 3))))
 have ed:e∣N:=O.dvd_of_dvd_mul_left ⟨_,g⟩
 obtain⟨M,mx⟩:=ed
 have R:M≠0:=by intro z;apply U;rw[mx,z,mul_zero]
 have S:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ C
  rw[mx] at g
  linear_combination -g
 let j:=max (max (max a.natDegree b.natDegree) (max c.natDegree d.natDegree))
   (max (max r.natDegree s.natDegree) (max t.natDegree u.natDegree))
 obtain⟨z,zn,ln⟩:=u1v η
 have mm:M.natDegree<=18*j:=height (m:=j) C W P H (by unfold j;omega)
   (by unfold j;omega) (by unfold j;omega) (by unfold j;omega) (by unfold j;omega)
   (by unfold j;omega) (by unfold j;omega) (by unfold j;omega) (by unfold j;omega)
   o A D ln zn R ⟨e,mx.trans (mul_comm _ _)⟩ ⟨p-y*e,S.trans (mul_comm _ _)⟩
 have md:N.natDegree=e.natDegree+M.natDegree:=by rw[mx,natDegree_mul C R]
 have td:T.natDegree<=269+M.natDegree:=by
  have x1:(y*e).natDegree<=269:=natDegree_mul_le.trans (by omega)
  have x2:(p-y*e).natDegree<=269:=(natDegree_sub_le p (y*e)).trans (max_le (by omega) x1)
  rw[S];exact natDegree_mul_le.trans (Nat.add_le_add x2 le_rfl)
 have f:j<=7:=by
  change 64*a.natDegree<=N.natDegree at an
  change 64*b.natDegree<=N.natDegree at bn
  change 64*c.natDegree<=N.natDegree+64 at cn
  change 64*d.natDegree<=N.natDegree+64 at dn
  change 64*r.natDegree<=T.natDegree at rn
  change 64*s.natDegree<=T.natDegree at sn
  change 64*t.natDegree<=T.natDegree+64 at tn
  change 64*u.natDegree<=T.natDegree+64 at un
  clear*-mm md td P an bn cn dn rn sn tn un
  have j1:64*j<=333+M.natDegree:=by unfold j;omega
  omega
 have B:XL r s t u p e≠0:=by
  intro z;rw[z,add_zero] at A;exact mul_ne_zero o Q A
 obtain⟨m₁,aa,hm,ha,ta⟩:=(gk6 (by omega:7<8*i) J C di
   (by unfold j at f;omega:a.natDegree<=7) (by unfold j at f;omega:b.natDegree<=7)
   (by unfold j at f;omega:c.natDegree<=7) (by unfold j at f;omega:d.natDegree<=7)).resolve_left o
 obtain⟨n,bb,hx,hb,tb⟩:=(gk6 (by omega:7<8*i) J C di
   (by unfold j at f;omega:r.natDegree<=7) (by unfold j at f;omega:s.natDegree<=7)
   (by unfold j at f;omega:t.natDegree<=7) (by unfold j at f;omega:u.natDegree<=7)).resolve_left B
 have G:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left A)
 rw[natDegree_mul o Q,natDegree_neg,H,ta,tb,add_comm _ 512] at G
 exact eKm pos (by omega) hm hx ha hb G
private lemma unU{m:ℕ}{a:F[X]}{x:F}(u:a.eval x=0)(d:a.natDegree<=m):
 ∃r:F[X],a=(Polynomial.X-C x)*r/\r.natDegree<=m-1/\(a≠0->0<m):=by
 obtain⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u)
 refine⟨r,e,?_⟩
 by_cases b:r=0
 ·simp[b] at e
  simp[b,e]
 rw[e,natDegree_mul (X_sub_C_ne_zero x) b,natDegree_X_sub_C] at d
 exact⟨by omega,fun _=>by omega⟩
private lemma eo8(k a b c d u v:F[X]):
 XL (k*a) (k*b) (k*c) (k*d) u v=k*XL a b c d u v:=by unfold XL;ring
private lemma minimal[IsAlgClosed F] [PerfectRing F 2](η:BF64 →+* F)
 {e p a b c d r s t u:F[X]}{m:ℕ}
 (G:IsCoprime e p)(M:e≠0)(top:164<=max p.natDegree e.natDegree)
 (J:p.natDegree<=237)(H:e.natDegree<=237)(I:m<=27)
 (n:a.natDegree<=m)(db:b.natDegree<=m)(o:c.natDegree<=m)(w:d.natDegree<=m)
 (y:r.natDegree<=m)(ds:s.natDegree<=m)(dt:t.natDegree<=m)(du:u.natDegree<=m)
 (l:a≠0\/b≠0\/c≠0\/d≠0)
 (h:XL a b c d p e*linear η aph+XL r s t u p e=0)
 (g:p*XL (a^64) (b^64) (c^64) (d^64) (linear η ueg) 1=
  e*(linear η akR*XL (a^64) (b^64) (c^64) (d^64) (linear η ueg) 1+
  XL (r^64) (s^64) (t^64) (u^64) (linear η ueg) 1)):False:=by
 induction m generalizing a b c d r s t u with
 | zero =>
  by_cases f:bOy a b c d r s t u
  ·exact core η G M top J H I n db o w y ds dt du l f h g
  unfold bOy at f;push Not at f
  obtain⟨x,za,zb,zc,zd,_,_,_,_,_⟩:=f
  obtain⟨_,_,_,ha⟩:=unU za n;obtain⟨_,_,_,hb⟩:=unU zb db
  obtain⟨_,_,_,hc⟩:=unU zc o;obtain⟨_,_,_,hd⟩:=unU zd w
  have N:0<0:=l.elim ha (fun q=>q.elim hb (fun v=>v.elim hc hd))
  omega
 | succ m ih =>
  by_cases f:bOy a b c d r s t u
  ·exact core η G M top J H I n db o w y ds dt du l f h g
  unfold bOy at f
  push Not at f
  obtain⟨x,za,zb,zc,zd,zr,zs,zt,zu,_⟩:=f
  obtain⟨A,ea,ua,_⟩:=unU za n
  obtain⟨B,eb,ub,_⟩:=unU zb db
  obtain⟨C,ec,uc,_⟩:=unU zc o
  obtain⟨D,ed,ud,_⟩:=unU zd w
  obtain⟨R,er,ur,_⟩:=unU zr y
  obtain⟨S,es,us,_⟩:=unU zs ds
  obtain⟨T,et,ut,_⟩:=unU zt dt
  obtain⟨U,eu,uu,_⟩:=unU zu du
  apply ih (by omega) ua ub uc ud ur us ut uu
  ·by_contra! z
   rw[ea,eb,ec,ed,z.1,z.2.1,z.2.2.1,z.2.2.2] at l
   simp at l
  ·rw[ea,eb,ec,ed,er,es,et,eu,eo8,eo8,mul_assoc,<-mul_add] at h
   exact(mul_eq_zero.mp h).resolve_left (X_sub_C_ne_zero x)
  rw[ea,eb,ec,ed,er,es,et,eu] at g
  simp only[mul_pow,eo8] at g
  apply mul_left_cancel₀ (pow_ne_zero 64 (X_sub_C_ne_zero x))
  have j (x1 k x2:F[X]):x1*(k*x2)=k*(x1*x2):=by ring
  rw[j p,j (linear η akR),<-mul_add,j e] at g
  exact g
lemma eka(η:BF64 →+* F)
 {e p a b c d r s t u:F[X]}
 (o:IsCoprime e p)(q:e≠0)(top:164<=max p.natDegree e.natDegree)
 (D:p.natDegree<=237)(B:e.natDegree<=237)
 (y:a.natDegree<=27)(db:b.natDegree<=27)(z:c.natDegree<=27)(A:d.natDegree<=27)
 (G:r.natDegree<=27)(ds:s.natDegree<=27)(dt:t.natDegree<=27)(du:u.natDegree<=27)
 (w:a≠0\/b≠0\/c≠0\/d≠0)
 (j:XL a b c d p e*linear η aph+XL r s t u p e=0)
 (g:p*XL (a^64) (b^64) (c^64) (d^64) (linear η ueg) 1=
  e*(linear η akR*XL (a^64) (b^64) (c^64) (d^64) (linear η ueg) 1+
  XL (r^64) (s^64) (t^64) (u^64) (linear η ueg) 1)):False:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 let φ:F[X]→+*L[X]:=mapRingHom σ
 have h {a:F[X]}(n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n
 have f (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have k (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[bsz]
  have l:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[l];simp[φ]
 apply minimal (m:=27) (a:=φ a) (b:=φ b) (c:=φ c) (d:=φ d) (r:=φ r) (s:=φ s) (t:=φ t) (u:=φ u)
   (σ.comp η) (o.map φ) (h q) (by rwa[f,f]) (by rwa[f]) (by rwa[f])
   le_rfl (by rwa[f]) (by rwa[f]) (by rwa[f]) (by rwa[f])
   (by rwa[f]) (by rwa[f]) (by rwa[f]) (by rwa[f])
   (w.imp h (fun x=>x.imp h (fun v=>v.imp h h)))
 ·simpa only[XL,map_add,map_mul,map_pow,map_zero,k] using congrArg φ j
 simpa only[XL,map_add,map_mul,map_pow,map_one,k] using congrArg φ g
end
end ProximityPrize.SubmissionBinaryLower.DE.C71
end
section
section UnitSplitCubic67
section EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.DE.C71
open Fq Polynomial R67 A67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
private lemma single{x y a r:F[X]}(b:IsCoprime y x)
 (dy:3582<y.natDegree)(c:a.natDegree<=3582)(k:ℕ)(e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have g:y∣a:=(b.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra d
  exact(not_le.mpr dy) ((natDegree_le_of_dvd g d).trans c)
 have f:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact⟨z,(mul_eq_zero.mp e).resolve_right f⟩
private lemma bzp{a b c d f g h x y:F[X]}(e:IsCoprime y x)(dy:3582<y.natDegree)
 (j:a.natDegree<=3582)
 (db:b.natDegree<=3582)
 (k:c.natDegree<=3582)
 (l:d.natDegree<=3582)
 (m:f.natDegree<=3582)
 (dg:g.natDegree<=3582)
 (o:h.natDegree<=3582)
 (n:a*x^6+b*x^5*y+c*x^4*y^2+d*x^3*y^3+f*x^2*y^4+g*x*y^5+h*y^6=0):
 a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0:=by
 obtain⟨za,z⟩:=single (r:=b*x^5+c*x^4*y+d*x^3*y^2+f*x^2*y^3+g*x*y^4+h*y^5) e dy j 6 (by linear_combination n)
 obtain⟨zb,z⟩:=single (r:=c*x^4+d*x^3*y+f*x^2*y^2+g*x*y^3+h*y^4) e dy db 5 (by linear_combination z)
 obtain⟨zc,z⟩:=single (r:=d*x^3+f*x^2*y+g*x*y^2+h*y^3) e dy k 4 (by linear_combination z)
 obtain⟨zd,z⟩:=single (r:=f*x^2+g*x*y+h*y^2) e dy l 3 (by linear_combination z)
 obtain⟨zf,z⟩:=single (r:=g*x+h*y) e dy m 2 (by linear_combination z)
 obtain⟨zg,z⟩:=single (r:=h) e dy dg 1 (by linear_combination z)
 exact⟨za,zb,zc,zd,zf,zg,z⟩
lemma specialize{A B C₀ D E G H J a b c d e f g h x y:F[X]}(U:IsCoprime y x)(s:3582<max x.natDegree y.natDegree)
 (t:A.natDegree<=1791)
 (v:B.natDegree<=1791)
 (j:C₀.natDegree<=1791)
 (w:D.natDegree<=1791)
 (C:E.natDegree<=1791)
 (I:G.natDegree<=1791)
 (M:H.natDegree<=1791)
 (N:J.natDegree<=1791)
 (O:a.natDegree<=1791)
 (db:b.natDegree<=1791)
 (P:c.natDegree<=1791)
 (Q:d.natDegree<=1791)
 (R:e.natDegree<=1791)
 (S:f.natDegree<=1791)
 (dg:g.natDegree<=1791)
 (T:h.natDegree<=1791)
 (V:XL A B C₀ D x y*XL e f g h x y=XL E G H J x y*XL a b c d x y)(l:F[X]):
 XL A B C₀ D l 1*XL e f g h l 1=XL E G H J l 1*XL a b c d l 1:=by
 unfold XL at *
 let k:=(A*e)-(E*a)
 have W:k.natDegree<=3582:=by
  unfold k
  exact(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add t R)) (natDegree_mul_le.trans (Nat.add_le_add C O)))
 let m:=(A*f+B*e)-(E*b+G*a)
 have i:m.natDegree<=3582:=by
  unfold m
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add t S)) (natDegree_mul_le.trans (Nat.add_le_add v R)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add C db)) (natDegree_mul_le.trans (Nat.add_le_add I O)))))
 let n:=(A*g+B*f+C₀*e)-(E*c+G*b+H*a)
 have h2:n.natDegree<=3582:=by
  unfold n
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add t dg)) (natDegree_mul_le.trans (Nat.add_le_add v S)))) (natDegree_mul_le.trans (Nat.add_le_add j R)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add C P)) (natDegree_mul_le.trans (Nat.add_le_add I db)))) (natDegree_mul_le.trans (Nat.add_le_add M O)))))
 let o:=(A*h+B*g+C₀*f+D*e)-(E*d+G*c+H*b+J*a)
 have h3:o.natDegree<=3582:=by
  unfold o
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add t T)) (natDegree_mul_le.trans (Nat.add_le_add v dg)))) (natDegree_mul_le.trans (Nat.add_le_add j S)))) (natDegree_mul_le.trans (Nat.add_le_add w R)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add C Q)) (natDegree_mul_le.trans (Nat.add_le_add I P)))) (natDegree_mul_le.trans (Nat.add_le_add M db)))) (natDegree_mul_le.trans (Nat.add_le_add N O)))))
 let p:=(B*h+C₀*g+D*f)-(G*d+H*c+J*b)
 have h4:p.natDegree<=3582:=by
  unfold p
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add v T)) (natDegree_mul_le.trans (Nat.add_le_add j dg)))) (natDegree_mul_le.trans (Nat.add_le_add w S)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add I Q)) (natDegree_mul_le.trans (Nat.add_le_add M P)))) (natDegree_mul_le.trans (Nat.add_le_add N db)))))
 let q:=(C₀*h+D*g)-(H*d+J*c)
 have h5:q.natDegree<=3582:=by
  unfold q
  exact(natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add j T)) (natDegree_mul_le.trans (Nat.add_le_add w dg)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add M Q)) (natDegree_mul_le.trans (Nat.add_le_add N P)))))
 let r:=(D*h)-(J*d)
 have h6:r.natDegree<=3582:=by
  unfold r
  exact(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add w T)) (natDegree_mul_le.trans (Nat.add_le_add N Q)))
 have z:k=0/\m=0/\n=0/\o=0/\p=0/\q=0/\r=0:=by
  rcases lt_max_iff.mp s with u|u
  ·obtain⟨z6,z5,z4,z3,z2,z1,z0⟩:=bzp U.symm u h6 h5 h4 h3 h2 i W (by
    unfold k m n o p q r
    linear_combination V)
   exact⟨z0,z1,z2,z3,z4,z5,z6⟩
  apply bzp U u W i h2 h3 h4 h5 h6
  unfold k m n o p q r
  linear_combination V
 obtain⟨z0,z1,z2,z3,z4,z5,z6⟩:=z
 unfold k at z0
 unfold m at z1
 unfold n at z2
 unfold o at z3
 unfold p at z4
 unfold q at z5
 unfold r at z6
 linear_combination l^6*z0+l^5*z1+l^4*z2+l^3*z3+l^2*z4+l*z5+z6
end
end ProximityPrize.SubmissionBinaryLower.DE.C71
end EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.DE.C71
open Fq Polynomial R67 A67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open uoI
private lemma aUJ(i:ℕ)(p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro⟨u,v⟩ mem
  have a:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^64).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain⟨k,hk,_⟩:=uiL q 6 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%64=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro⟨u,v⟩ mem
 have a:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^64).coeff v=0
 ·rw[z,mul_zero]
 obtain⟨k,hk,_⟩:=uiL q 6 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%64≠i by omega),zero_mul]
private lemma cTU[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain⟨a,ea⟩:=hp
  obtain⟨b,eb⟩:=hq
  exact⟨a+b,by rw[residue_add,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases e:n%64=i
  ·have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c
   have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6
   refine⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/64*64=n by omega]
  refine⟨0,?_⟩
  rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma root[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64/\64*q.natDegree<=p.natDegree:=by
 obtain⟨q,e⟩:=cTU i p
 refine⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have a:(residue 64 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt b]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at a
 omega
private lemma recover(p:F[X]):(∑i∈Finset.range 64,residue 64 i p)=p:=by
 ext k
 rw[finsetSum_coeff]
 simp only[coeff_residue]
 rw[Finset.sum_ite_eq]
 exact if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
private lemma eq9{a b c d l:F[X]}(e:XL a b c d l 1≠0):
 ∃i:ℕ,XL (residue 64 i a) (residue 64 i b) (residue 64 i c) (residue 64 i d) l 1≠0:=by
 by_contra! h
 apply e
 have f:=Finset.sum_eq_zero (s:=Finset.range 64) (fun i _=>h i)
 unfold XL at f ⊢
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul,recover] at f
 exact f
private lemma project{A B C₀ D a b c d:F[X]}{i:ℕ}(p e:F[X])
 (h:residue 64 i A=Polynomial.X^i*a^64)
 (j:residue 64 i B=Polynomial.X^i*b^64)
 (k:residue 64 i C₀=Polynomial.X^i*c^64)
 (l:residue 64 i D=Polynomial.X^i*d^64):
 residue 64 i (XL A B C₀ D (p^64) (e^64))=
  Polynomial.X^i*XL (a^64) (b^64) (c^64) (d^64) (p^64) (e^64):=by
 have g (u:F[X]):(u^64)^2=(u^2)^64:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 have f (u:F[X]):(u^64)^3=(u^3)^64:=by rw[<-pow_mul,<-pow_mul,mul_comm]
 unfold XL
 rw[residue_add,residue_add,residue_add,g,g e,f,f e,
  aUJ,aUJ,aUJ,aUJ,aUJ,aUJ,h,j,k,l]
 ring
private lemma QB(a b c d p e:F[X]):
 (XL a b c d p e)^64=XL (a^64) (b^64) (c^64) (d^64) (p^64) (e^64):=by
 unfold XL
 rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private lemma cNF[PerfectRing F 2](η:BF64 →+* F)
 {A B C₀ D E G H J p e:F[X]}
 (r:164<=max p.natDegree e.natDegree)
 (W:p.natDegree<=237)(V:e.natDegree<=237)
 (en:e≠0)(C:IsCoprime (e^64) (p^64))
 (top:3582<max (p^64).natDegree (e^64).natDegree)
 (N:A.natDegree<=1791)
 (O:B.natDegree<=1791)
 (o:C₀.natDegree<=1791)
 (P:D.natDegree<=1791)
 (Q:E.natDegree<=1791)
 (R:G.natDegree<=1791)
 (S:H.natDegree<=1791)
 (U:J.natDegree<=1791)
 (m:XL A B C₀ D (linear η ueg) 1≠0)
 (v:XL A B C₀ D (p^64) (e^64)*(linear η aph)^64+XL E G H J (p^64) (e^64)=0)
 (u:p*XL A B C₀ D (linear η ueg) 1=e*(linear η akR*XL A B C₀ D (linear η ueg) 1+XL E G H J (linear η ueg) 1)):
 False:=by
 let l:=linear η ueg
 let y:=linear η akR
 let h:=linear η aph
 change XL A B C₀ D l 1≠0 at m
 change XL A B C₀ D (p^64) (e^64)*h^64+XL E G H J (p^64) (e^64)=0 at v
 change p*XL A B C₀ D l 1=e*(y*XL A B C₀ D l 1+XL E G H J l 1) at u
 obtain⟨i,hi⟩:=eq9 m
 obtain⟨a,ea,da⟩:=root i A
 obtain⟨b,eb,db⟩:=root i B
 obtain⟨c,ec,dc⟩:=root i C₀
 obtain⟨d,ed,dd⟩:=root i D
 obtain⟨e₁,ee,de1⟩:=root i E
 obtain⟨f,ef,df⟩:=root i G
 obtain⟨g,eg,dg⟩:=root i H
 obtain⟨j,ej,dj⟩:=root i J
 let M:=XL (a^64) (b^64) (c^64) (d^64)
 let T:=XL (e₁^64) (f^64) (g^64) (j^64)
 have mn:M l 1≠0:=by
  rw[ea,eb,ec,ed] at hi
  intro I
  apply hi
  unfold M XL at I
  unfold XL
  linear_combination Polynomial.X^i*I
 have x:M (p^64) (e^64)*h^64+T (p^64) (e^64)=0:=by
  have q:=congrArg (residue 64 i) v
  have rz:residue 64 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,aUJ,project _ _ ea eb ec ed,project _ _ ee ef eg ej,
    rz,mul_assoc,<-mul_add] at q
  exact(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have k:XL A B C₀ D l 1*T l 1=XL E G H J l 1*M l 1:=by
  unfold M T
  apply specialize C top N O o P Q R S U
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
  unfold M T at x
  linear_combination XL A B C₀ D (p^64) (e^64)*x-
    XL (a^64) (b^64) (c^64) (d^64) (p^64) (e^64)*v
 have t:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ m
  change XL A B C₀ D l 1*_=XL A B C₀ D l 1*_
  linear_combination M l 1*u-e*k
 have w:XL a b c d p e*h+XL e₁ f g j p e=0:=by
  apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[add_pow_char_pow _ _ 2,mul_pow,show (2^6:ℕ)=64 by decide,QB,QB]
  exact x
 have nz:a≠0\/b≠0\/c≠0\/d≠0:=by
  by_contra! z
  simp[M,XL,z.1,z.2.1,z.2.2.1,z.2.2.2] at mn
 have s:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp C
 exact eka η s en r W V (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (by omega) nz w t
end
end ProximityPrize.SubmissionBinaryLower.DE.C71
end UnitSplitCubic67
section
set_option maxHeartbeats 4600000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.C71
open Fq Polynomial R67 A67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma trans(a b c d l x z:F[X]):
 XL a b c d (l*z+x) z=XL a (a*l+b) (a*l^2+c) (XL a b c d l 1) x z:=by
 have e:(l*z+x)^2=(l*z)^2+x^2:=CharTwo.add_sq _ _
 unfold XL
 rw[pow_succ (l*z+x) 2,e]
 ring
private lemma back(a b c d l:F[X]):
 XL a (a*l+b) (a*l^2+c) (XL a b c d l 1) l 1=d:=by
 have s:=trans a b c d l l 1
 rw[mul_one,CharTwo.add_self_eq_zero] at s
 simp only[XL,zero_pow (by decide:(3:ℕ)≠0),zero_pow (by decide:(2:ℕ)≠0),
  mul_zero,zero_add,one_pow,mul_one] at s
 simpa only[XL,one_pow,mul_one] using s.symm
private lemma cYR(a b c d u v w r x z y:F[X]):
 XL (y*a+u) (y*b+v) (y*c+w) (y*d+r) x z=y*XL a b c d x z+XL u v w r x z:=by
 unfold XL
 ring
private lemma c5W{a b c d l:F[X]}(e:l.natDegree=32)
 (h:a.natDegree<=1659)(db:b.natDegree<=1659)(j:c.natDegree<=1659)(k:d.natDegree<=1659):
 a.natDegree<=1755/\(a*l+b).natDegree<=1755/\(a*l^2+c).natDegree<=1755 /\
 (XL a b c d l 1).natDegree<=1755:=by
 have f:(l^2).natDegree=64:=by rw[natDegree_pow,e]
 have g:(l^3).natDegree=96:=by rw[natDegree_pow,e]
 refine⟨by omega,?_,?_,?_⟩
 ·exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 ·exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 simp only[XL,one_pow,mul_one]
 apply(natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) (by omega)
 all_goals apply natDegree_mul_le.trans;omega
lemma translate[PerfectRing F 2](η:BF64 →+* F)
 {a b c d u v w r p e:F[X]}
 (I:e≠0)(t:IsCoprime (e^64) (p^64))
 (top:3582<max (p^64).natDegree (e^64).natDegree)
 (x:a.natDegree<=1659)(db:b.natDegree<=1659)(z:c.natDegree<=1659)(A:d.natDegree<=1659)
 (du:u.natDegree<=1659)(G:v.natDegree<=1659)(H:w.natDegree<=1659)(D:r.natDegree<=1659)
 (h:164<=max p.natDegree e.natDegree)(C:p.natDegree<=237)(B:e.natDegree<=237)
 (q:d≠0)
 (o:linear η ujv*XL a b c d (linear η ueg*e^64+p^64) (e^64)+
  XL u v w r (linear η ueg*e^64+p^64) (e^64)=0)
 (k:p*d=e*r):
 False:=by
 let l:=linear η ueg
 let y:=linear η akR
 let s:=unt η
 have g:=c5W s.dl x db z A
 have j:=c5W s.dl du G H D
 have f {m n:F[X]}(hm:m.natDegree<=1755)(hn:n.natDegree<=1755):
   (y*m+n).natDegree<=1791:=by
  have J:y.natDegree=32:=Kt η akR 5 (by decide) (by decide+kernel)
  exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 apply cNF η h C B I t top
   (g.1.trans (by decide)) (g.2.1.trans (by decide)) (g.2.2.1.trans (by decide)) (g.2.2.2.trans (by decide))
   (f g.1 j.1) (f g.2.1 j.2.1) (f g.2.2.1 j.2.2.1) (f g.2.2.2 j.2.2.2)
 ·rwa[back]
 ·rw[bdT η,trans,trans u v w r] at o
  rw[cYR]
  unfold y
  linear_combination o
 rw[cYR,back,back]
 rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 exact k
end
end ProximityPrize.SubmissionBinaryLower.DE.C71
end
end
section
section LowerCube71
section EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.DE.C71
open Fq Polynomial R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open J65
private lemma eCn{a b u v:F[X]}(g:u≠0)(d:IsCoprime u v)
 (du:1659<u.natDegree)(db:b.natDegree<=1659)(e:a*u+b*v=0):a=0/\b=0:=by
 have f:u∣b:=d.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra c
  exact(not_le.mpr du) ((natDegree_le_of_dvd f c).trans db)
 rw[z,zero_mul,add_zero] at e
 exact⟨(mul_eq_zero.mp e).resolve_right g,z⟩
private lemma eKN{h x y:F[X]}(d:h.natDegree=32768)(dy:y.natDegree<=32767)
 (a:h*x+y=0):x=0/\y=0:=by
 have b:x=0:=by
  by_contra g
  have f:h≠0:=by intro z;rw[z,natDegree_zero] at d;omega
  have e:h*x= -y:=eq_neg_of_add_eq_zero_left a
  have c:=natDegree_mul f g
  rw[e,natDegree_neg] at c
  omega
 exact⟨b,by simpa[b] using a⟩
private lemma u1A{a b c u v:F[X]}(j:u≠0)(g:IsCoprime u v)
 (du:1659<u.natDegree)(db:b.natDegree<=1659)(k:c.natDegree<=1659)
 (d:VT a b c u v=0):a=0/\b=0/\c=0:=by
 unfold VT at d
 have f:u∣c:=(g.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination d⟩
 have h:c=0:=by
  by_contra l
  exact(not_le.mpr du) ((natDegree_le_of_dvd f l).trans k)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ j
  rw[h] at d
  linear_combination d
 obtain⟨aa,bb⟩:=eCn j g du db e
 exact⟨aa,bb,h⟩
lemma bYV[PerfectRing F 2](η:BF64 →+* F){S:Source F}
 {p a b c d A B C₀ D:F[X]}(f:Frame S 64 32768 (linear η ujv) (linear η ueg) p)
 (M:10539<=S.U.natDegree)(G:S.U.natDegree<=15231)
 (x:a.natDegree<=1659)(db:b.natDegree<=1659)(o:c.natDegree<=1659)(y:d.natDegree<=1659)
 (s:A.natDegree<=1659)(m:B.natDegree<=1659)(n:C₀.natDegree<=1659)(w:D.natDegree<=1659)
 (j:linear η ujv*XL a b c d S.U (S.e^S.ℓ)+XL A B C₀ D S.U (S.e^S.ℓ)=0)
 (g:p*d=S.e*D):
 a=0/\b=0/\c=0/\d=0/\A=0/\B=0/\C₀=0/\D=0:=by
 let h:=linear η ujv
 let u:=S.U
 let v:=S.e^S.ℓ
 have P:v≠0:=pow_ne_zero _ f.en
 have I:v.natDegree=64*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 have C:h.natDegree=32768:=Kt η ujv 15 (by decide) (by decide+kernel)
 change h*XL a b c d u v+XL A B C₀ D u v=0 at j
 by_cases z:d=0
 ·have q:D=0:=by rw[z,mul_zero] at g;exact(mul_eq_zero.mp g.symm).resolve_left f.en
  have l:h*VT a b c u v+VT A B C₀ u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold XL at j
   unfold VT
   rw[z,q] at j
   linear_combination j
  have k:(VT A B C₀ u v).natDegree<=32767:=by
   have N:u.natDegree<=15231:=G
   have O:v.natDegree<=15231:=by omega
   unfold VT
   apply(natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   ·apply natDegree_mul_le.trans
    have J:(B*u).natDegree<=B.natDegree+u.natDegree:=natDegree_mul_le
    omega
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
  obtain⟨ab,de⟩:=eKN C k l
  obtain⟨aa,bb,cc⟩:=u1A f.un f.redU (by omega) db o ab
  obtain⟨xx,yy,zz⟩:=u1A f.un f.redU (by omega) m n de
  exact⟨aa,bb,cc,z,xx,yy,zz,q⟩
 exfalso
 have r:IsCoprime (S.e^64) (p^64):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:3582<max (p^64).natDegree (S.e^64).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have H:linear η ujv*XL a b c d (linear η ueg*S.e^64+p^64) (S.e^64)+
   XL A B C₀ D (linear η ueg*S.e^64+p^64) (S.e^64)=0:=by
  unfold u v at j
  rwa[f.eu,f.len] at j
 exact C71.translate η f.en r top x db o y s m n w (by omega) (by omega) (by omega) z H g
end
end ProximityPrize.SubmissionBinaryLower.DE.C71
end EarlierProof
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
open Fq R67 C71
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK ujv
local notation "loK" => linear ηK ueg
private lemma mew(f:Frame S 64 32768 hiK loK p)
 (u:10539<=S.U.natDegree)(t:S.U.natDegree<=15231)
 (m:max S.e.natDegree p.natDegree<=237)
 {B:ℕ}(c:237+1659<=B)(C:¬Witness S B)
 (w:Fin 4->Bool->K[X])(d:∀j i,(w j i).natDegree<=1659)
 (eq:(∑j:Fin 4,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(3-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 4,(w j true+hiK*w j false)*v^j.val*S.U^(3-j.val))=0 at eq
 rw[Fin.sum_univ_four] at eq
 change (w 0 true+hiK*w 0 false)*v^0*S.U^3+
  (w 1 true+hiK*w 1 false)*v^1*S.U^2+(w 2 true+hiK*w 2 false)*v^2*S.U^1+
  (w 3 true+hiK*w 3 false)*v^3*S.U^0=0 at eq
 have h:S.U∣w 3 true+hiK*w 3 false:=by
  apply(f.redU.pow_right (n:=3)).dvd_of_dvd_mul_right
  refine⟨-((w 0 true+hiK*w 0 false)*S.U^2+(w 1 true+hiK*w 1 false)*v*S.U+
   (w 2 true+hiK*w 2 false)*v^2),?_⟩
  change _*v^3=_
  linear_combination eq
 have k:p*w 3 false=S.e*w 3 true:=by
  let a:=w 3 true
  let b:=w 3 false
  have o:=d 3 true
  have q:=d 3 false
  change a.natDegree<=1659 at o
  change b.natDegree<=1659 at q
  change S.U∣a+hiK*b at h
  have eq:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have g:S.e*a-p*b=0:=by
   by_contra A
   apply C
   apply f.witness
   refine⟨1,by decide,_,A,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans m) o).trans c))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans m) q).trans c))))
   intro R _ _ σ x y nil r s _
   rw[pow_one] at nil
   rw[nil,add_zero,eq]
   obtain⟨z,hz⟩:=h
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,r,s,zero_mul,zero_mul,mul_zero,sub_zero]
  exact(sub_eq_zero.mp g).symm
 have l:hiK*XL (w 0 false) (w 1 false) (w 2 false) (w 3 false) S.U v+
   XL (w 0 true) (w 1 true) (w 2 true) (w 3 true) S.U v=0:=by
  unfold XL
  linear_combination eq
 obtain⟨z0,z1,z2,z3,z4,z5,z6,z7⟩:=C71.bYV ηK f u t
   (d 0 false) (d 1 false) (d 2 false) (d 3 false)
   (d 0 true) (d 1 true) (d 2 true) (d 3 true) l k
 intro j i
 fin_cases j<;>cases i
 ·exact z0
 ·exact z4
 ·exact z1
 ·exact z5
 ·exact z2
 ·exact z6
 ·exact z3
 ·exact z7
lemma Frame.hH9(f:Frame S 64 32768 hiK loK p)
 (lo:10539<=S.U.natDegree)(F:S.U.natDegree<=15231)
 (k n c r B:ℕ)(N:k<=1659)(O:n=3)(M:c<=237)
 (d:max S.e.natDegree p.natDegree<=c)
 (a:237+1659<=B)(m:0<r)(wa:r<=64)
 (high:32768+k+n*S.U.natDegree<(B+1)*r)
 (b:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have T:(hiK).natDegree=32768:=Kt ηK ujv 15 (by decide) (by decide+kernel)
 by_contra o
 have G:GQ S 1 0 c (1:K[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans d),?_⟩
  intro R _ _ σ x y nil h Q V
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have J:GQ S 1 0 c hiK:=by
  refine⟨OX S.e*C hiK-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ d
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil h Q V
  rw[f.ej,eval₂_add,eval₂_mul] at h
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination h
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have D:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:GQ S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact G;exact J
  have p1:GQ S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=32768+k+n*S.U.natDegree:=by
  have s:(pick (1:K[X]) hiK z.2.1).natDegree<=32768:=by unfold pick;split;simp;exact T.le
  have A:(H z.2).natDegree<=32768+k:=natDegree_mul_le.trans
    (Nat.add_le_add s (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add A ((Nat.add_le_add (Nat.mul_le_mul_left _ D) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have l (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1))(i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have P (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have q:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[P] at q
  subst n
  have z:=mew f lo F (d.trans M) a o w
   (fun _ _=>(arF _).trans N) q
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using b
 obtain⟨g,gn,dg,hg⟩:=atq S R 1 (n*S.ℓ) (c+k) r _ pk top l (by rwa[f.len]) nc
 exact o (f.witness ⟨r,m,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.DE
end LowerCube71
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma lZg(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(o:J≠0)(l:e≠0)
  (m:A.tA B=J^(2^4))(k:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  15232<=(U.natDegree:ℤ)\/448*Sw (A.tA B) U b<=2097152+199*(U.natDegree:ℤ):=by
 intro U
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e o l m k num b ueg ujv 32768
  (by decide) (Kt emb ueg 5 (by decide) (by decide+kernel)) b9U
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases r:15232<=S.U.natDegree
 ·left;omega
 right
 let c:=S.U.natDegree/64
 let M:=(32768+7*c+3*S.U.natDegree)/7
 have n:(linear emb ujv).natDegree=32768:=Kt emb ujv 15 (by decide) (by decide+kernel)
 have j:max S.e.natDegree a.natDegree<=c:=by unfold c;omega
 have g:Witness S M:=by
  by_cases d:10539<=S.U.natDegree
  ·exact f.hH9 d (by omega) (7*c) 3 c 7 M (by unfold c;omega) rfl (by unfold c;omega)
    j (by unfold M;omega) (by decide) (by decide) (by unfold M;omega) (by omega)
  exact f.u0e n c (7*c) 3 7 M j (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
 have h:=bound _ g
 unfold M c at h
 omega
lemma lZf(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(f:J≠0)(c:e≠0)
  (d:A.tA B=J^(2^4))(b:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (a:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  13520<=(U.natDegree:ℤ)\/448*Sw (A.tA B) U a<=2097152+199*(U.natDegree:ℤ):=by
 intro U
 rcases lZg A B J e f c d b num a with h|h
 ·exact .inl (le_trans (by decide:(13520:ℤ)<=15232) h)
 exact .inr h
end ProximityPrize.SubmissionBinaryLower.DE
end
end
