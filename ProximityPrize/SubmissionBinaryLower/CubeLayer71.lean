import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.GroupOfP64Light
import ProximityPrize.SubmissionBinaryLower.CubicLayer67
import ProximityPrize.SubmissionBinaryLower.JointMain67
import ProximityPrize.SubmissionBinaryLower.ExtraLong74
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.C71
open Polynomial ukp u3V R67
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation "ι" => (algebraMap F[X] (RatFunc F))
def poly (a b c d:F[X]):F[X][X]:=C d + C c*Polynomial.X + C b*Polynomial.X^2 + C a*Polynomial.X^3
lemma sizes {m:ℕ} {a b c d:F[X]}(e:a.natDegree≤m)(db:b.natDegree≤m)(f:c.natDegree≤m)(g:d.natDegree≤m):
 (poly a b c d).natDegree≤3 ∧ wdegBi 0 (poly a b c d)≤m:=by
 have deg:(poly a b c d).natDegree≤3:=by
  unfold poly
  compute_degree!
 refine ⟨deg,?_⟩;unfold wdegBi;rw[Finset.sup_le_iff]
 intro j hj;have le:=(le_trans (le_natDegree_of_ne_zero (mem_support_iff.mp hj)) deg)
 interval_cases j <;>simp[poly,coeff_X_pow,coeff_mul_X_pow] <;>assumption
lemma val {a b c d p e:F[X]}(f:e≠0):
  eval₂ ι (ι p/ι e) (poly a b c d)*ι e^3=ι (cube a b c d p e):=by
 have g:ι e≠0:=fun z=>f ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
 simp only[poly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,cube,map_add,map_mul,map_pow];field_simp
 <;>ring
private lemma bound {A:F[X][X]} {p e:F[X]}(h:A.natDegree≤2)(b:wdegBi 0 A≤27)(a:e≠0)(g:p.natDegree≤237)(d:e.natDegree≤237):
 ∃P:F[X],P.natDegree≤501 ∧ eval₂ ι (ι p/ι e) A*ι e^2=ι P:=by
 have c:ι e≠0:=fun z=>a ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
 have cap (i:ℕ):(A.coeff i).natDegree≤27:=by
  by_cases z:A.coeff i=0
  .simp[z]
  exact le_trans (by simpa [wdegBi] using (Finset.le_sup (f:=fun j=>(A.coeff j).natDegree+j*0)
   (mem_support_iff.mpr z))) b
 refine ⟨A.coeff 0*e^2+A.coeff 1*p*e+A.coeff 2*p^2,?_,?_⟩
 .have h0:=cap 0
  have h1:=cap 1;have h2:=cap 2;apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  .apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  .apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
  apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 rw[eval₂_eq_sum_range' ι (show A.natDegree<3 by omega)]
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,zero_mul,one_mul,pow_zero,pow_one,
    map_add,map_mul,map_pow]
 field_simp
 <;>ring
lemma coprime {A B:F[X][X]} {p e h:F[X]}(i:e≠0)(n:p.natDegree≤237)(m:e.natDegree≤237)(dh:h.natDegree=512)(a:A.natDegree≤3)(b:B.natDegree≤3)(k:wdegBi 0 A≤27)(l:wdegBi 0 B≤27)(c:eval₂ ι (ι p/ι e) A≠0)(f:eval₂ ι (ι p/ι e) A*ι h+eval₂ ι (ι p/ι e) B=0):
 IsRelPrime (A.map ι) (B.map ι):=by
 have d:=IsFractionRing.injective F[X] (RatFunc F);have o:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have h1:ι h≠0:=fun z=>o (d (z.trans (map_zero ι).symm))
 have j:A≠0:=by intro z;apply c;rw[z,eval₂_zero]
 have B0:B≠0:=by intro z;rw[z,eval₂_zero,add_zero] at f;exact mul_ne_zero c h1 f
 intro q ha hb
 have t:q≠0:=by
  rintro rfl;exact (Polynomial.map_ne_zero_iff d).mpr j (zero_dvd_iff.mp ha)
 by_contra bad
 have qd:0<q.natDegree:=by
  by_contra! low
  apply bad;rw[Polynomial.isUnit_iff_degree_eq_zero,degree_eq_natDegree t,show q.natDegree=0 by omega]
  rfl
 obtain ⟨g,gp,gn,gd,ga⟩:=u4M q t;obtain ⟨r,ar⟩:=gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans ha);obtain ⟨s,bs⟩:=gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans hb);have w:r≠0:=by intro z;apply j;rw[ar,z,mul_zero]
 have x:s≠0:=by intro z;apply B0;rw[bs,z,mul_zero]
 rw[ar,natDegree_mul gn w] at a;rw[bs,natDegree_mul gn x] at b;change wdegBiDom 0 A≤27 at k;change wdegBiDom 0 B≤27 at l;rw[ar,uACf 0 gn w] at k;rw[bs,uACf 0 gn x] at l
 obtain ⟨u,du,eu⟩:=bound (show r.natDegree≤2 by omega)
  (show wdegBiDom 0 r≤27 by omega) i n m
 obtain ⟨v,dv,ev⟩:=bound (show s.natDegree≤2 by omega)
  (show wdegBiDom 0 s≤27 by omega) i n m
 rw[ar,eval₂_mul] at c;rw[ar,bs,eval₂_mul,eval₂_mul,mul_assoc,←mul_add] at f;have ab:=(mul_eq_zero.mp f).resolve_left (left_ne_zero_of_mul c);have aa:ι e≠0:=fun z=>i (d (z.trans (map_zero ι).symm))
 have un:u≠0:=by
  intro z;rw[z,map_zero] at eu;exact mul_ne_zero (right_ne_zero_of_mul c) (pow_ne_zero 2 aa) eu
 have y:u*h+v=0:=by
  apply d;rw[map_add,map_mul,map_zero,←eu,←ev];linear_combination (ι e)^2*ab
 have hu:=natDegree_mul un o;rw[eq_neg_of_add_eq_zero_left y,natDegree_neg] at hu;omega
open A67
lemma nonzeroRes {a b c d r s t u p e h:F[X]} {m:ℕ}(f:e≠0)(v:p.natDegree≤237)(o:e.natDegree≤237)(dh:h.natDegree=512)(n:m≤27)(da:a.natDegree≤m)(db:b.natDegree≤m)(dc:c.natDegree≤m)(dd:d.natDegree≤m)(dr:r.natDegree≤m)(ds:s.natDegree≤m)(dt:t.natDegree≤m)(du:u.natDegree≤m)(an:cube a b c d p e≠0)(aa:cube a b c d p e*h+cube r s t u p e=0):
 let A:=poly a b c d;let B:=poly r s t u;let R:=resultant A B A.natDegree B.natDegree
 R≠0 ∧ R.natDegree≤6*m ∧ 0<A.natDegree+B.natDegree:=by
 intro A B R;have g:=IsFractionRing.injective F[X] (RatFunc F);have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have w:ι e≠0:=fun z=>f (g (z.trans (map_zero ι).symm))
 have h1:ι h≠0:=fun z=>hn (g (z.trans (map_zero ι).symm))
 have ea:eval₂ ι (ι p/ι e) A*ι e^3=ι (cube a b c d p e):=val f;have eb:eval₂ ι (ι p/ι e) B*ι e^3=ι (cube r s t u p e):=val f
 have l:eval₂ ι (ι p/ι e) A≠0:=by
  intro z;apply an;apply g;rw[←ea,z,zero_mul,map_zero]
 have i:eval₂ ι (ι p/ι e) A*ι h+eval₂ ι (ι p/ι e) B=0:=by
  apply mul_right_cancel₀ (pow_ne_zero 3 w);rw[add_mul,mul_right_comm,ea,eb,zero_mul,←map_mul,←map_add,aa,map_zero]
 have A0:A≠0:=by intro z;apply l;rw[z,eval₂_zero]
 have B0:B≠0:=by intro z;rw[z,eval₂_zero,add_zero] at i;exact mul_ne_zero l h1 i
 obtain ⟨a3,ah⟩:=sizes da db dc dd;obtain ⟨b3,bh⟩:=sizes dr ds dt du;have co:=coprime f v o dh a3 b3 (ah.trans n) (bh.trans n) l i;refine ⟨u8Z A B A0 B0 co,?_,?_⟩
 .have q:=urX 0 m m A.natDegree B.natDegree A B ah bh le_rfl le_rfl
  have j:=Nat.mul_le_mul_right m a3;have k:=Nat.mul_le_mul_right m b3;exact q.trans ((Nat.sub_le _ _).trans ((Nat.add_le_add k j).trans (by omega)))
 by_contra! bad
 have al:A.natDegree≤2:=by omega
 have bl:B.natDegree≤2:=by omega
 obtain ⟨x,dx,ex⟩:=bound al (ah.trans n) f v o;obtain ⟨y,dy,ey⟩:=bound bl (bh.trans n) f v o;have xn:x≠0:=by intro z;rw[z,map_zero] at ex;exact mul_ne_zero l (pow_ne_zero 2 w) ex
 have lk:x*h+y=0:=by
  apply g;rw[map_add,map_mul,map_zero,←ex,←ey]
  linear_combination (ι e)^2*i
 have hu:=natDegree_mul xn hn;rw[eq_neg_of_add_eq_zero_left lk,natDegree_neg] at hu;omega
private lemma uvf (p:F[X]):derivative (p^2)=0:=by rw[pow_two,derivative_mul,mul_comm (derivative p) p,CharTwo.add_self_eq_zero]
private lemma flat [PerfectRing F 2] {a b c d l:F[X]} {x z:F}(i:derivative l=C z)(n:z≠0)(e:(Polynomial.X-C x)^4∣cube (a^64) (b^64) (c^64) (d^64) l 1):
 a.eval x=0 ∧ b.eval x=0 ∧ c.eval x=0 ∧ d.eval x=0:=by
 have m:(derivative l).eval x≠0:=by rw[i,eval_C];exact n
 simp only[cube,one_pow,mul_one] at e;let q:=Polynomial.X-C x
 have k:q^4∣a^64*l^2+c^64:=by
  obtain ⟨f,h⟩:=e;change _=q^4*f at h;have g:=congrArg derivative h;have r:derivative (q^4)=0:=by rw[show q^4=(q^2)^2 by ring,uvf]
  have p:derivative (l^3)=l^2*C z:=by
   rw[show l^3=l^2*l by ring,derivative_mul,uvf,i,zero_mul,zero_add]
  simp only[map_add,derivative_mul,u0E,p,uvf,i,zero_mul,mul_zero,zero_add,add_zero,r] at g;refine ⟨C z⁻¹*derivative f,?_⟩;have iv:C z⁻¹*C z=1:=by rw[←C_mul,inv_mul_cancel₀ n,map_one]
  linear_combination C z⁻¹*g-(a^64*l^2+c^64)*iv
 have o:q^4∣b^64*l^2+d^64:=by
  have g:a^64*l^3+b^64*l^2+c^64*l+d^64=(a^64*l^2+c^64)*l+(b^64*l^2+d^64):=by ring
  rw[g] at e;exact (dvd_add_right (dvd_mul_of_dvd_left k l)).mp e
 have j {f:F[X]} (qf:q^4∣f):q^3∣f:=dvd_trans (pow_dvd_pow q (by decide:3≤4)) qf
 obtain ⟨za,_,zc⟩:=flat67 (a:=a) (b:=0) (c:=c) m (by simpa using j k)
 obtain ⟨zb,_,zd⟩:=flat67 (a:=b) (b:=0) (c:=d) m (by simpa using j o)
 exact ⟨za,zb,zc,zd⟩
def Primitive (a b c d r s t u:F[X]):Prop:=∀x:F,
 a.eval x=0→b.eval x=0→c.eval x=0→d.eval x=0→
 r.eval x=0→s.eval x=0→t.eval x=0→u.eval x=0→False

lemma height [PerfectRing F 2] [IsAlgClosed F] {a b c d r s t u p e h M l:F[X]} {m:ℕ}(en:e≠0)(dp:p.natDegree≤237)(de:e.natDegree≤237)(dh:h.natDegree=512)(dm:m≤27)(da:a.natDegree≤m)(db:b.natDegree≤m)(dc:c.natDegree≤m)(dd:d.natDegree≤m)(dr:r.natDegree≤m)(ds:s.natDegree≤m)(dt:t.natDegree≤m)(du:u.natDegree≤m)(an:cube a b c d p e≠0)(ac:cube a b c d p e*h+cube r s t u p e=0)(aa:Primitive a b c d r s t u)
 {z:F}(ln:derivative l=C z)(zn:z≠0)(mn:M≠0)(o:M∣cube (a^64) (b^64) (c^64) (d^64) l 1)(q:M∣cube (r^64) (s^64) (t^64) (u^64) l 1):
 M.natDegree≤18*m:=by
 let A:=poly a b c d;let B:=poly r s t u;let R:=resultant A B A.natDegree B.natDegree
 have f:R≠0 ∧ R.natDegree≤6*m ∧ 0<A.natDegree+B.natDegree:=
  nonzeroRes en dp de dh dm da db dc dd dr ds dt du an ac
 have cap (x:F):M.rootMultiplicity x≤3:=by
  by_contra! bad
  have y:(Polynomial.X-C x)^4∣M:=(le_rootMultiplicity_iff mn).mp (by omega)
  obtain ⟨za,zb,zc,zd⟩:=flat ln zn (dvd_trans y o);obtain ⟨zr,zs,zt,zu⟩:=flat ln zn (dvd_trans y q);exact aa x za zb zc zd zr zs zt zu
 have ad:M∣R^3:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots mn;apply Multiset.le_iff_count.mpr;intro x;rw[count_roots,count_roots,show R^3=R*R*R by ring,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero f.1 f.1) f.1),rootMultiplicity_mul (mul_ne_zero f.1 f.1)]
  by_cases zx:M.eval x=0
  .let w:=((frobeniusEquiv F 2).symm^[6]) (l.eval x)
   have dw:w^64=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 6
   have g {i j k v:F[X]} (h0:M∣cube (i^64) (j^64) (k^64) (v^64) l 1):
      ((poly i j k v).map (evalRingHom x)).eval w=0:=by
    have t0:(cube (i^64) (j^64) (k^64) (v^64) l 1).eval x=0:=by
     obtain ⟨s0,hs0⟩:=h0;rw[hs0,eval_mul,zx,zero_mul]
    simp only[cube,eval_add,one_pow,mul_one,eval_mul,eval_pow,←dw] at t0
    simp only[poly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,eval_add,eval_mul,eval_pow,eval_C,eval_X,coe_evalRingHom]
    apply eq_zero_of_pow_eq_zero (n:=2^6);rw[add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2];linear_combination t0
   have v:R.eval x=0:=by
    change evalRingHom x (resultant A B A.natDegree B.natDegree)=0;rw[←Polynomial.resultant_map_map]
    exact uoN.u7K natDegree_map_le natDegree_map_le
      f.2.2 (g o) (g q)
   have pd:=(rootMultiplicity_pos f.1).mpr (show R.IsRoot x from v);have:=cap x;omega
  rw[rootMultiplicity_eq_zero zx];simp
 have ab:=natDegree_le_of_dvd ad (pow_ne_zero 3 f.1);rw[natDegree_pow] at ab;omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.C71
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG.C71
open Polynomial ucw A67 R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
lemma tiny (η:BF64 →+* F):
 let s:=unt η
 ∃ (k:F) (r:F[X]),r.natDegree≤16 ∧ s.t^2=C k*linear η ueg+r:=by
 intro s;let L:=linear η ueg;let P:=linear η (ucw.sq rowT)
 have c:s.t^2=P:=by
  change (linear η rowT)^2=linear η (ucw.sq rowT);unfold linear;rw[lsq]
 have a:L.natDegree=32:=s.dl;have e:P.natDegree=32:=by rw[←c,natDegree_pow,s.dt]
 have f:L≠0:=by intro z;rw[z,natDegree_zero] at a;omega
 have lc:L.coeff 32≠0:=by rw[←a];exact leadingCoeff_ne_zero.mpr f
 let k:=P.coeff 32/L.coeff 32;refine ⟨k,P-C k*L,?_,by change _=C k*L+_;rw[c];ring⟩
 apply natDegree_le_iff_coeff_eq_zero.mpr;intro n hn;rw[coeff_sub,coeff_C_mul]
 by_cases d:32<n
 .rw[coeff_eq_zero_of_natDegree_lt (e.trans_lt d),coeff_eq_zero_of_natDegree_lt (a.trans_lt d)]
  ring
 by_cases ne:n=32
 .subst n;rw[show k=P.coeff 32/L.coeff 32 from rfl,div_mul_cancel₀ _ lc,sub_self]
 have b (xs:List BF64):(linear η xs).coeff n=0:=by
  by_contra nz
  obtain ⟨j,hj⟩:=usv η xs n nz
  have g:4<j:=by
   by_contra! bad
   have le:=Nat.pow_le_pow_right (by decide:0<2) bad
   omega
  have le:=Nat.pow_le_pow_right (by decide:0<2) (show 5≤j by omega)
  omega
 rw[show P.coeff n=0 from b _,show L.coeff n=0 from b _,mul_zero,sub_self]

variable {l y:F[X]}(s:Shape l y)
def Space (s:Shape l y)(p:F[X]):Prop:=
 ∃a b c d:F[X],Block a ∧ Block b ∧ Block c ∧ Block d ∧ p=a*s.t*l+(b*s.t+c*l+d)
private lemma levels {a b c d:F[X]}(h:Block a)(i:Block b)(j:Block c)(k:Block d):
 let n:=a*s.t*l+(b*s.t+c*l+d)
 (a≠0→a.natDegree+48≤n.natDegree) ∧ (b≠0→b.natDegree+16≤n.natDegree) ∧
 (c≠0→c.natDegree+32≤n.natDegree) ∧ d.natDegree≤n.natDegree ∧ n.natDegree%16=0:=by
 dsimp only;obtain ⟨db,dc,dd,qr⟩:=u4i s i j k;have m:=h.deg
 by_cases z:a=0
 .rw[z,zero_mul,zero_mul,zero_add]
  exact ⟨by tauto,db,dc,dd,by omega⟩
 have dt:=s.dt;have dl:=s.dl;have f:s.t≠0:=by intro e;rw[e,natDegree_zero] at dt;omega
 have nl:l≠0:=by intro e;rw[e,natDegree_zero] at dl;omega
 have de:(a*s.t*l).natDegree=a.natDegree+48:=by
  rw[natDegree_mul (mul_ne_zero z f) nl,natDegree_mul z f];omega
 have g:(a*s.t*l).natDegree≠(b*s.t+c*l+d).natDegree:=by omega
 rw[dom67 g,de]
 exact ⟨fun _=>le_max_left _ _,fun u=>(db u).trans (le_max_right _ _),
  fun u=>(dc u).trans (le_max_right _ _),dd.trans (le_max_right _ _),by omega⟩
lemma Space.rest {s:Shape l y} {p:F[X]}(h:Space s p):p.natDegree%16=0:=by obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩:=h;exact (levels s ha hb hc hd).2.2.2.2
lemma Space.add {s:Shape l y} {p q:F[X]}(h:Space s p)(g:Space s q):Space s (p+q):=by obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩:=h;obtain ⟨a',b',c',d',h1,h2,h3,h4,rfl⟩:=g;exact ⟨a+a',b+b',c+c',d+d',ha.add h1,hb.add h2,hc.add h3,hd.add h4,by ring⟩
variable [PerfectRing F 2]
lemma Space.sc {s:Shape l y} {p:F[X]}(h:Space s p)(k:F):Space s (C k*p):=by obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩:=h;exact ⟨_,_,_,_,ha.sc k,hb.sc k,hc.sc k,hd.sc k,by ring⟩
private lemma tReduce {a b c d:F[X]}(e:Block a)(f:Block b)(g:Block c)(h:Block d)
 {k:F} {r:F[X]}(m:r.natDegree≤16)(j:s.t^2=C k*l+r):
 let n:=a*s.t*l+(b*s.t+c*l+d)
 ∃u v:F[X],Space s u ∧ v.natDegree≤n.natDegree ∧ s.t*n=u+v:=by
 intro n;obtain ⟨da,db,_,_,_⟩:=levels s e f g h
 have bound:(a*l*r).natDegree≤n.natDegree:=by
  by_cases z:a=0
  .simp[z]
  specialize da z;apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;rw[s.dl];exact le_trans (by omega) da
 have i:(b*r).natDegree≤n.natDegree:=by
  by_cases z:b=0
  .simp[z]
  specialize db z;apply natDegree_mul_le.trans;exact le_trans (by omega) db
 refine ⟨c*s.t*l+((d+C k*a)*s.t+C k*(C s.β*a+b)*l+C k*(a*s.q)),a*l*r+b*r,
   ⟨_,_,_,_,g,h.add (e.sc k),((e.sc _).add f).sc _,(e.mul s.dq).sc _,rfl⟩,
   (natDegree_add_le _ _).trans (max_le bound i),?_⟩
 unfold n;linear_combination (a*l+b)*j + C k*a*s.low
private lemma lReduce {a b c d:F[X]}(e:Block a)(g:Block b)(f:Block c)(h:Block d)
 {k:F} {r:F[X]}(m:r.natDegree≤16)(i:s.t^2=C k*l+r):
 let n:=a*s.t*l+(b*s.t+c*l+d)
 ∃u v:F[X],Space s u ∧ v.natDegree≤n.natDegree ∧ l*n=u+v:=by
 intro n
 have bound:(a*r).natDegree≤n.natDegree:=by
  by_cases z:a=0
  .simp[z]
  have j:=(levels s e g f h).1 z;apply natDegree_mul_le.trans;exact le_trans (by omega) j
 refine ⟨(C s.β*a+b)*s.t*l+((a*s.q+c)*s.t+(C k*a+C s.β*c+d)*l+c*s.q),
  a*r,⟨_,_,_,_,(e.sc _).add g,(e.mul s.dq).add f,((e.sc k).add (f.sc _)).add h,f.mul s.dq,rfl⟩,bound,?_⟩
 unfold n;linear_combination a*i+(a*s.t+c)*s.low
lemma jump {n t p e:F[X]}(q:Space s n)(ht:Space s t)
 {k:F} {r:F[X]}(f:r.natDegree≤16)(j:s.t^2=C k*l+r)(x:n≠0)(m:e≠0)(o:p*n=e*(y*n+t)):
 ∃i:ℕ,p.natDegree=e.natDegree+8*i ∧ 0 < i:=by
 have ab:=q.rest;obtain ⟨a,b,c,d,ha,hb,hc,hd,split⟩:=q;obtain ⟨u,v,hu,dv,rel⟩:=tReduce s ha hb hc hd f j;obtain ⟨w,z,hw,dz,rel'⟩:=lReduce s ha hb hc hd f j;rw[←split] at dv dz rel rel';let B:=C s.γ*w+C s.δ*u+t;let Q:=C s.γ*z+C s.δ*v;have hb:Space s B:=((hw.sc _).add (hu.sc _)).add ht;have b:=hb.rest
 have qm:Q.natDegree≤n.natDegree:=(natDegree_add_le _ _).trans
  (max_le ((natDegree_C_mul_le _ _).trans dz) ((natDegree_C_mul_le _ _).trans dv))
 have zn:s.z≠0:=by intro aa;have:=s.dz;rw[aa,natDegree_zero] at this;omega
 have nz:(s.z*n).natDegree=8+n.natDegree:=by rw[natDegree_mul zn x,s.dz]
 have de:(s.z*n+Q).natDegree=8+n.natDegree:=by
  rw[natDegree_add_eq_left_of_natDegree_lt (show Q.natDegree<(s.z*n).natDegree by omega),nz]
 have ee:y*n+t=s.z*n+Q+B:=by unfold Q B;linear_combination n*s.high+C s.γ*rel'+C s.δ*rel
 have hi:(y*n+t).natDegree=max (8+n.natDegree) B.natDegree:=by
  rw[ee,dom67 (by omega),de]
 have g:y*n+t≠0:=by intro h;rw[h,natDegree_zero] at hi;omega
 have pn:p≠0:=left_ne_zero_of_mul (o.symm ▸ mul_ne_zero m g);have he:=congrArg Polynomial.natDegree o;rw[natDegree_mul pn x,natDegree_mul m g] at he;exact ⟨(p.natDegree-e.natDegree)/8,by omega,by omega⟩

lemma slots (a b c d:F[X]):
 let n:=cube (a^64) (b^64) (c^64) (d^64) l 1
 Space s n ∧ 64*a.natDegree≤n.natDegree ∧ 64*b.natDegree≤n.natDegree ∧
 64*c.natDegree≤n.natDegree+64 ∧ 64*d.natDegree≤n.natDegree+64 ∧
 (n=0→a=0∧b=0∧c=0∧d=0):=by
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
  unfold n cube D G B A
  linear_combination (a^64*l+b^64+C s.β*a^64)*s.low
 refine ⟨⟨_,_,_,_,ha,hb,hc,hd,split⟩,?_⟩
 obtain ⟨da,db,dg,dd,_⟩:=levels s ha hb hc hd
 rw[←split] at da db dg dd
 have ma:A.natDegree≤n.natDegree:=by by_cases z:A=0;·simp[z]
                                     exact le_trans (by omega) (da z)
 have mb:B.natDegree≤n.natDegree:=by by_cases z:B=0;·simp[z]
                                     exact le_trans (by omega) (db z)
 have mg:G.natDegree≤n.natDegree:=by by_cases z:G=0;·simp[z]
                                     exact le_trans (by omega) (dg z)
 have ib:b^64=B-C s.β*A:=by unfold B;ring
 have ic:c^64=G-A*s.q-C s.β*B:=by unfold G;ring
 have id:d^64=D-B*s.q:=by unfold D;ring
 refine ⟨by rw[←natDegree_pow];exact ma,?_,?_,?_,?_⟩
 .rw[←natDegree_pow,ib]
  exact (natDegree_sub_le _ _).trans (max_le mb ((natDegree_C_mul_le _ _).trans ma))
 .rw[←natDegree_pow,ic]
  exact (natDegree_sub_le _ _).trans (max_le
   ((natDegree_sub_le _ _).trans (max_le (mg.trans (Nat.le_add_right _ _))
     (natDegree_mul_le.trans (Nat.add_le_add ma s.qd))))
   ((natDegree_C_mul_le _ _).trans (mb.trans (Nat.le_add_right _ _))))
 .rw[←natDegree_pow,id]
  exact (natDegree_sub_le _ _).trans (max_le (dd.trans (Nat.le_add_right _ _))
    (natDegree_mul_le.trans (Nat.add_le_add mb s.qd)))
 intro nz
 rw[nz,natDegree_zero] at da db dg
 have za:A=0:=by by_contra z;have:=da z;omega
 have zb:B=0:=by by_contra z;have:=db z;omega
 have zg:G=0:=by by_contra z;have:=dg z;omega
 simp only[za,zb,zg,zero_mul,zero_add,nz] at split
 have zd:D=0:=split.symm
 exact ⟨eq_zero_of_pow_eq_zero za,eq_zero_of_pow_eq_zero (n:=64) (by simp[ib,zb,za]),
   eq_zero_of_pow_eq_zero (n:=64) (by simp[ic,zg,zb,za]),
   eq_zero_of_pow_eq_zero (n:=64) (by simp[id,zd,zb])⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.C71
end

section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.C71
open Polynomial ucw A67 R67
open scoped Classical
noncomputable section
variable {F:Type} [Field F]
private def band (d s n:ℕ)(x:F[X]):Prop:=
 x=0 ∨ ∃i c:ℕ,i≤n ∧ c≤7 ∧ x.natDegree=d+i*s+c

private lemma top {d s n:ℕ}(j:7<s) {a b:F[X]}(f:a=0∨∃c:ℕ,c≤7∧a.natDegree=d+(n+1)*s+c)(e:band d s n b):band d s (n+1) (a+b):=by
 rcases f with eq|⟨c,hc,ea⟩
 .rw[eq,zero_add]
  rcases e with h|⟨i,v,hi,hv,eb⟩
  .exact .inl h
  exact .inr ⟨i,v,by omega,hv,eb⟩
 have g:b.natDegree<a.natDegree:=by
  rw[ea,Nat.succ_mul];rcases e with h|⟨i,v,hi,hv,eb⟩
  .rw[h,natDegree_zero];omega
  have:=Nat.mul_le_mul_right s hi;omega
 exact .inr ⟨n+1,c,le_rfl,hc,(natDegree_add_eq_left_of_natDegree_lt g).trans ea⟩

private lemma bands {a b c d u v:F[X]} {s:ℕ}(e:7<s)(un:u≠0)(f:v≠0)(j:u.natDegree=v.natDegree+s)(g:a.natDegree≤7)(db:b.natDegree≤7)(h:c.natDegree≤7)(i:d.natDegree≤7):
 band (3*v.natDegree) s 3 (cube a b c d u v):=by
 unfold cube;rw[add_assoc,add_assoc];apply top (n:=2) e
 .by_cases z:a=0
  .left;rw[z,zero_mul]
  right;refine ⟨_,g,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=1) e
 .by_cases z:b=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) f,
    natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=0) e
 .by_cases z:c=0
  .left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,h,?_⟩
  rw[natDegree_mul (mul_ne_zero z un) (pow_ne_zero _ f),natDegree_mul z un,natDegree_pow];omega
 by_cases z:d=0
 .left;rw[z,zero_mul]
 right;refine ⟨0,_,le_rfl,i,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ f),natDegree_pow];omega


private lemma clash {i m n d a b:ℕ}(g:1 ≤ i)(ui:i≤29)(h:m≤3)(j:n≤3)(e:a≤7)(f:b≤7)(c:512+(d+m*(8*i)+a)=d+n*(8*i)+b):False:=by
 interval_cases m <;> interval_cases n <;> omega

variable [CharP F 2]
private lemma core [IsAlgClosed F] [PerfectRing F 2](η:BF64 →+* F)
 {e p a b c d r s t u:F[X]} {m:ℕ}(cp:IsCoprime e p)(f:e≠0)(top:164≤max p.natDegree e.natDegree)(dp:p.natDegree≤237)(de:e.natDegree≤237)(dm:m≤27)(da:a.natDegree≤m)(db:b.natDegree≤m)(dc:c.natDegree≤m)(dd:d.natDegree≤m)(dr:r.natDegree≤m)(ds:s.natDegree≤m)(dt:t.natDegree≤m)(du:u.natDegree≤m)(nz:a≠0∨b≠0∨c≠0∨d≠0)(ae:Primitive a b c d r s t u)(o:cube a b c d p e*linear η rowH+cube r s t u p e=0)(g:p*cube (a^64) (b^64) (c^64) (d^64) (linear η ueg) 1=
  e*(linear η rowY*cube (a^64) (b^64) (c^64) (d^64) (linear η ueg) 1+
  cube (r^64) (s^64) (t^64) (u^64) (linear η ueg) 1)):False:=by
 let l:=linear η ueg
 let y:=linear η rowY
 let h:=linear η rowH
 let N:=cube (a^64) (b^64) (c^64) (d^64) l 1
 let T:=cube (r^64) (s^64) (t^64) (u^64) l 1
 have dy:y.natDegree=32:=udv η rowY 5 (by decide) (by decide +kernel)
 have dh:h.natDegree=512:=degH67 η
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 obtain ⟨ns,an,bn,cn,dn,eq⟩:=slots (unt η) a b c d
 obtain ⟨ts,rn,sn,tn,un,_⟩:=slots (unt η) r s t u
 have nn:N≠0:=by intro z;obtain ⟨za,zb,zc,zd⟩:=eq z;exact nz.elim (· za) (fun x=>x.elim (· zb) (fun v=>v.elim (· zc) (· zd)))
 change p*N=e*(y*N+T) at g
 change cube a b c d p e*h+cube r s t u p e=0 at o
 obtain ⟨k,q,small,red⟩:=tiny η
 obtain ⟨i,di,pos⟩:=jump (unt η) ns ts small red nn f g
 have hp:164≤p.natDegree:=by omega
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have ab:cube a b c d p e≠0:=by
  intro zero
  let w:Fin 4→F[X]:=![a,b,c,d]
  have bound (j:Fin 4):(w j).natDegree≤27:=by fin_cases j <;>simp[w] <;>omega
  have af:(∑j:Fin 4,w j*e^j.val*p^(3-j.val))=0:=by
   rw[Fin.sum_univ_four]
   change a*e^0*p^3+b*e^1*p^2+c*e^2*p^1+d*e^3*p^0=0
   unfold cube at zero
   linear_combination zero
  have z:=uk4.layers pn cp.symm 3 w (by
   intro j dv
   by_contra ne
   have:=natDegree_le_of_dvd dv ne
   have:=bound j
   omega) af
  exact nz.elim (· (z 0)) (fun x=>x.elim (· (z 1)) (fun v=>v.elim (· (z 2)) (· (z 3))))
 have ed:e∣N:=cp.dvd_of_dvd_mul_left ⟨_,g⟩
 obtain ⟨M,mx⟩:=ed
 have mn:M≠0:=by intro z;apply nn;rw[mx,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ f
  rw[mx] at g
  linear_combination -g
 let j:=max (max (max a.natDegree b.natDegree) (max c.natDegree d.natDegree))
   (max (max r.natDegree s.natDegree) (max t.natDegree u.natDegree))
 obtain ⟨z,zn,ln⟩:=u1v η
 have mm:M.natDegree≤18*j:=height (m:=j) f dp de dh (by unfold j;omega)
   (by unfold j;omega) (by unfold j;omega) (by unfold j;omega) (by unfold j;omega)
   (by unfold j;omega) (by unfold j;omega) (by unfold j;omega) (by unfold j;omega)
   ab o ae ln zn mn ⟨e,mx.trans (mul_comm _ _)⟩ ⟨p-y*e,mt.trans (mul_comm _ _)⟩
 have md:N.natDegree=e.natDegree+M.natDegree:=by rw[mx,natDegree_mul f mn]
 have td:T.natDegree≤269+M.natDegree:=by
  have x1:(y*e).natDegree≤269:=natDegree_mul_le.trans (by omega)
  have x2:(p-y*e).natDegree≤269:=(natDegree_sub_le p (y*e)).trans (max_le (by omega) x1)
  rw[mt];exact natDegree_mul_le.trans (Nat.add_le_add x2 le_rfl)
 have bound:j≤7:=by
  change 64*a.natDegree≤N.natDegree at an
  change 64*b.natDegree≤N.natDegree at bn
  change 64*c.natDegree≤N.natDegree+64 at cn
  change 64*d.natDegree≤N.natDegree+64 at dn
  change 64*r.natDegree≤T.natDegree at rn
  change 64*s.natDegree≤T.natDegree at sn
  change 64*t.natDegree≤T.natDegree+64 at tn
  change 64*u.natDegree≤T.natDegree+64 at un
  clear*-mm md td de an bn cn dn rn sn tn un
  have j1:64*j≤333+M.natDegree:=by unfold j;omega
  omega
 have ad:cube r s t u p e≠0:=by
  intro z;rw[z,add_zero] at o;exact mul_ne_zero ab hn o
 obtain ⟨m₁,aa,hm,ha,ta⟩:=(bands (by omega:7<8*i) pn f di
   (by unfold j at bound;omega:a.natDegree≤7) (by unfold j at bound;omega:b.natDegree≤7)
   (by unfold j at bound;omega:c.natDegree≤7) (by unfold j at bound;omega:d.natDegree≤7)).resolve_left ab
 obtain ⟨n,bb,hx,hb,tb⟩:=(bands (by omega:7<8*i) pn f di
   (by unfold j at bound;omega:r.natDegree≤7) (by unfold j at bound;omega:s.natDegree≤7)
   (by unfold j at bound;omega:t.natDegree≤7) (by unfold j at bound;omega:u.natDegree≤7)).resolve_left ad
 have ac:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left o)
 rw[natDegree_mul ab hn,natDegree_neg,dh,ta,tb,add_comm _ 512] at ac
 exact clash pos (by omega) hm hx ha hb ac
private lemma unU {m:ℕ} {a:F[X]} {x:F}(u:a.eval x=0)(d:a.natDegree≤m):
 ∃r:F[X],a=(Polynomial.X-C x)*r ∧ r.natDegree≤m-1 ∧ (a≠0→0<m):=by obtain ⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u);refine ⟨r,e,?_⟩;by_cases b:r=0;{simp[b] at e;simp[b,e]};rw[e,natDegree_mul (X_sub_C_ne_zero x) b,natDegree_X_sub_C] at d;exact ⟨by omega,fun _=>by omega⟩
private lemma minimal [IsAlgClosed F] [PerfectRing F 2](η:BF64 →+* F)
 {e p a b c d r s t u:F[X]} {m:ℕ}(o:IsCoprime e p)(en:e≠0)(top:164≤max p.natDegree e.natDegree)(dp:p.natDegree≤237)(w:e.natDegree≤237)(y:m≤27)(i:a.natDegree≤m)(db:b.natDegree≤m)(j:c.natDegree≤m)(k:d.natDegree≤m)(l:r.natDegree≤m)(ds:s.natDegree≤m)(dt:t.natDegree≤m)(n:u.natDegree≤m)(h:a≠0∨b≠0∨c≠0∨d≠0)(g:cube a b c d p e*linear η rowH+cube r s t u p e=0)(f:p*cube (a^64) (b^64) (c^64) (d^64) (linear η ueg) 1=
  e*(linear η rowY*cube (a^64) (b^64) (c^64) (d^64) (linear η ueg) 1+
  cube (r^64) (s^64) (t^64) (u^64) (linear η ueg) 1)):False:=by
 induction m using Nat.strong_induction_on generalizing a b c d r s t u with
 | ind m ih=>
  by_cases prim:Primitive a b c d r s t u
  .exact core η o en top dp w y i db j k l ds dt n h prim g f
  unfold Primitive at prim
  push Not at prim
  obtain ⟨x,za,zb,zc,zd,zr,zs,zt,zu,_⟩:=prim;obtain ⟨A,ea,ua,ha⟩:=unU za i;obtain ⟨B,eb,ub,hb⟩:=unU zb db;obtain ⟨C,ec,uc,hc⟩:=unU zc j;obtain ⟨D,ed,ud,hd⟩:=unU zd k;obtain ⟨R,er,ur,hr⟩:=unU zr l;obtain ⟨S,es,us,hs⟩:=unU zs ds;obtain ⟨T,et,ut,ht⟩:=unU zt dt;obtain ⟨U,eu,uu,hu⟩:=unU zu n;have aa:0<m:=h.elim ha (fun q=>q.elim hb (fun v=>v.elim hc hd))
  apply ih (m-1) (by omega) (by omega) ua ub uc ud ur us ut uu
  .by_contra! z
   rw[ea,eb,ec,ed,z.1,z.2.1,z.2.2.1,z.2.2.2] at h;simp at h
  .apply mul_left_cancel₀ (X_sub_C_ne_zero x)
   rw[ea,eb,ec,ed,er,es,et,eu] at g;unfold cube at g ⊢;linear_combination g
  apply mul_left_cancel₀ (pow_ne_zero 64 (X_sub_C_ne_zero x));rw[ea,eb,ec,ed,er,es,et,eu] at f;simp only[mul_pow] at f;unfold cube at f ⊢;linear_combination f
lemma reject (η:BF64 →+* F)
 {e p a b c d r s t u:F[X]}(l:IsCoprime e p)(o:e≠0)(top:164≤max p.natDegree e.natDegree)(dp:p.natDegree≤237)(de:e.natDegree≤237)(w:a.natDegree≤27)(db:b.natDegree≤27)(y:c.natDegree≤27)(z:d.natDegree≤27)(dr:r.natDegree≤27)(ds:s.natDegree≤27)(dt:t.natDegree≤27)(du:u.natDegree≤27)(q:a≠0∨b≠0∨c≠0∨d≠0)(j:cube a b c d p e*linear η rowH+cube r s t u p e=0)(i:p*cube (a^64) (b^64) (c^64) (d^64) (linear η ueg) 1=
  e*(linear η rowY*cube (a^64) (b^64) (c^64) (d^64) (linear η ueg) 1+
  cube (r^64) (s^64) (t^64) (u^64) (linear η ueg) 1)):False:=by
 let L:=AlgebraicClosure F;let σ:=algebraMap F L;let φ:F[X]→+*L[X]:=mapRingHom σ;have g {a:F[X]} (n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n;have f (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have h (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear;rw[leval_map];have k:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[k];simp[φ]
 apply minimal (m:=27) (a:=φ a) (b:=φ b) (c:=φ c) (d:=φ d) (r:=φ r) (s:=φ s) (t:=φ t) (u:=φ u)
   (σ.comp η) (l.map φ) (g o) (by rwa[f,f]) (by rwa[f]) (by rwa[f])
   le_rfl (by rwa[f]) (by rwa[f]) (by rwa[f]) (by rwa[f])
   (by rwa[f]) (by rwa[f]) (by rwa[f]) (by rwa[f])
   (q.imp g (fun x=>x.imp g (fun v=>v.imp g g)))
 .simpa only[cube,map_add,map_mul,map_pow,map_zero,h] using congrArg φ j
 simpa only[cube,map_add,map_mul,map_pow,map_one,h] using congrArg φ i
end
end ProximityPrize.SubmissionBinaryLower.ucG.C71
end

section
section UnitSplitCubic67
section EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.C71
open ucw Polynomial R67 A67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
private lemma single {x y a r:F[X]}(b:IsCoprime y x)(dy:3582<y.natDegree)(c:a.natDegree≤3582)(k:ℕ)(e:a*x^k+r*y=0):
 a=0∧r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(b.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans c)
 have d:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e;exact ⟨z,(mul_eq_zero.mp e).resolve_right d⟩

private lemma separate {a b c d f g h x y:F[X]}(e:IsCoprime y x)(dy:3582<y.natDegree)(i:a.natDegree≤3582)(db:b.natDegree≤3582)(j:c.natDegree≤3582)(k:d.natDegree≤3582)(l:f.natDegree≤3582)(m:g.natDegree≤3582)(o:h.natDegree≤3582)(n:a*x^6+b*x^5*y+c*x^4*y^2+d*x^3*y^3+f*x^2*y^4+g*x*y^5+h*y^6=0):
 a=0∧b=0∧c=0∧d=0∧f=0∧g=0∧h=0:=by obtain ⟨za,z⟩:=single (r:=b*x^5+c*x^4*y+d*x^3*y^2+f*x^2*y^3+g*x*y^4+h*y^5) e dy i 6 (by linear_combination n);obtain ⟨zb,z⟩:=single (r:=c*x^4+d*x^3*y+f*x^2*y^2+g*x*y^3+h*y^4) e dy db 5 (by linear_combination z);obtain ⟨zc,z⟩:=single (r:=d*x^3+f*x^2*y+g*x*y^2+h*y^3) e dy j 4 (by linear_combination z);obtain ⟨zd,z⟩:=single (r:=f*x^2+g*x*y+h*y^2) e dy k 3 (by linear_combination z);obtain ⟨zf,z⟩:=single (r:=g*x+h*y) e dy l 2 (by linear_combination z);obtain ⟨zg,z⟩:=single (r:=h) e dy m 1 (by linear_combination z);exact ⟨za,zb,zc,zd,zf,zg,z⟩
lemma specialize {A B C₀ D E G H J a b c d e f g h x y:F[X]}(cp:IsCoprime y x)(aa:3582<max x.natDegree y.natDegree)(r:A.natDegree≤1791)(s:B.natDegree≤1791)(q:C₀.natDegree≤1791)(t:D.natDegree≤1791)(v:E.natDegree≤1791)(w:G.natDegree≤1791)(dH:H.natDegree≤1791)(dJ:J.natDegree≤1791)(da:a.natDegree≤1791)(db:b.natDegree≤1791)(dc:c.natDegree≤1791)(dd:d.natDegree≤1791)(de:e.natDegree≤1791)(df:f.natDegree≤1791)(dg:g.natDegree≤1791)(dh:h.natDegree≤1791)(eq:cube A B C₀ D x y*cube e f g h x y=cube E G H J x y*cube a b c d x y)(l:F[X]):
 cube A B C₀ D l 1*cube e f g h l 1=cube E G H J l 1*cube a b c d l 1:=by
 unfold cube at *;let i:=(A*e)-(E*a)
 have h0:i.natDegree≤3582:=by
  unfold i;exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add r de)) (natDegree_mul_le.trans (Nat.add_le_add v da)))
 let j:=(A*f+B*e)-(E*b+G*a)
 have h1:j.natDegree≤3582:=by
  unfold j;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add r df)) (natDegree_mul_le.trans (Nat.add_le_add s de)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add v db)) (natDegree_mul_le.trans (Nat.add_le_add w da)))))
 let k:=(A*g+B*f+C₀*e)-(E*c+G*b+H*a)
 have h2:k.natDegree≤3582:=by
  unfold k;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add r dg)) (natDegree_mul_le.trans (Nat.add_le_add s df)))) (natDegree_mul_le.trans (Nat.add_le_add q de)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add v dc)) (natDegree_mul_le.trans (Nat.add_le_add w db)))) (natDegree_mul_le.trans (Nat.add_le_add dH da)))))
 let m:=(A*h+B*g+C₀*f+D*e)-(E*d+G*c+H*b+J*a)
 have h3:m.natDegree≤3582:=by
  unfold m;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add r dh)) (natDegree_mul_le.trans (Nat.add_le_add s dg)))) (natDegree_mul_le.trans (Nat.add_le_add q df)))) (natDegree_mul_le.trans (Nat.add_le_add t de)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add v dd)) (natDegree_mul_le.trans (Nat.add_le_add w dc)))) (natDegree_mul_le.trans (Nat.add_le_add dH db)))) (natDegree_mul_le.trans (Nat.add_le_add dJ da)))))
 let n:=(B*h+C₀*g+D*f)-(G*d+H*c+J*b)
 have h4:n.natDegree≤3582:=by
  unfold n;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add s dh)) (natDegree_mul_le.trans (Nat.add_le_add q dg)))) (natDegree_mul_le.trans (Nat.add_le_add t df)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add w dd)) (natDegree_mul_le.trans (Nat.add_le_add dH dc)))) (natDegree_mul_le.trans (Nat.add_le_add dJ db)))))
 let o:=(C₀*h+D*g)-(H*d+J*c)
 have h5:o.natDegree≤3582:=by
  unfold o;exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add q dh)) (natDegree_mul_le.trans (Nat.add_le_add t dg)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dH dd)) (natDegree_mul_le.trans (Nat.add_le_add dJ dc)))))
 let p:=(D*h)-(J*d)
 have h6:p.natDegree≤3582:=by
  unfold p;exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add t dh)) (natDegree_mul_le.trans (Nat.add_le_add dJ dd)))
 have z:i=0∧j=0∧k=0∧m=0∧n=0∧o=0∧p=0:=by
  rcases lt_max_iff.mp aa with u|u
  .obtain ⟨z6,z5,z4,z3,z2,z1,z0⟩:=separate cp.symm u h6 h5 h4 h3 h2 h1 h0 (by
    unfold i j k m n o p;linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4,z5,z6⟩
  apply separate cp u h0 h1 h2 h3 h4 h5 h6;unfold i j k m n o p;linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5,z6⟩:=z;unfold i at z0;unfold j at z1;unfold k at z2;unfold m at z3;unfold n at z4;unfold o at z5;unfold p at z6;linear_combination l^6*z0+l^5*z1+l^4*z2+l^3*z3+l^2*z4+l*z5+z6
end
end ProximityPrize.SubmissionBinaryLower.ucG.C71
end EarlierProof

set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.C71
open ucw Polynomial R67 A67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open uoI
private lemma filterMul (i:ℕ)(p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n;rw[coeff_residue,coeff_mul,coeff_mul];split_ifs with h
 .apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
  by_cases z:(q^64).coeff v=0
  .rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 6 v z;norm_num at hk;rw[coeff_residue,ite_eq_left (show u%64=i by omega)]
 symm
 apply Finset.sum_eq_zero;rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
 by_cases z:(q^64).coeff v=0
 .rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 6 v z;norm_num at hk;rw[coeff_residue,ite_eq_right (show u%64≠i by omega),zero_mul]
private lemma rootAux [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp;obtain ⟨b,eb⟩:=hq;exact ⟨a+b,by rw[residue_add,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases e:n%64=i
  .have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    .subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c;have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6;refine ⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,←C_mul_X_pow_eq_monomial,mul_pow,←map_pow,d,←pow_mul,mul_left_comm,←pow_add,
    show i+n/64*64=n by omega]
  refine ⟨0,?_⟩;rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  .subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma root [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64∧64*q.natDegree≤p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p;refine ⟨q,e,?_⟩
 by_cases a:q=0
 .simp[a]
 have bound:(residue 64 i p).natDegree≤p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ a),
  natDegree_X_pow,natDegree_pow] at bound
 omega


private lemma recover (p:F[X]):(∑i ∈ Finset.range 64,residue 64 i p)=p:=by ext k;rw[finsetSum_coeff];simp only[coeff_residue];rw[Finset.sum_ite_eq];exact if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
private lemma pickIndex {a b c d l:F[X]}(f:cube a b c d l 1≠0):
 ∃i:ℕ,cube (residue 64 i a) (residue 64 i b) (residue 64 i c) (residue 64 i d) l 1 ≠ 0:=by
 by_contra! h
 apply f;have e:=Finset.sum_eq_zero (s:=Finset.range 64) (fun i _=>h i)
 unfold cube at e ⊢;simp only[Finset.sum_add_distrib,←Finset.sum_mul,recover] at e;exact e

private lemma project {A B C₀ D a b c d:F[X]} {i:ℕ}(p e:F[X])(h:residue 64 i A=Polynomial.X^i*a^64)(j:residue 64 i B=Polynomial.X^i*b^64)(k:residue 64 i C₀=Polynomial.X^i*c^64)(l:residue 64 i D=Polynomial.X^i*d^64):
 residue 64 i (cube A B C₀ D (p^64) (e^64))=
  Polynomial.X^i*cube (a^64) (b^64) (c^64) (d^64) (p^64) (e^64):=by
 have g (u:F[X]):(u^64)^2=(u^2)^64:=by rw[←pow_mul,←pow_mul,mul_comm]
 have f (u:F[X]):(u^64)^3=(u^3)^64:=by rw[←pow_mul,←pow_mul,mul_comm]
 unfold cube
 rw[residue_add,residue_add,residue_add,g,g e,f,f e,
  filterMul,filterMul,filterMul,filterMul,filterMul,filterMul,h,j,k,l]
 ring


private lemma power (a b c d p e:F[X]):
 (cube a b c d p e)^64=cube (a^64) (b^64) (c^64) (d^64) (p^64) (e^64):=by unfold cube;rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2];ring
private lemma projected [PerfectRing F 2](η:BF64 →+* F)
 {A B C₀ D E G H J p e:F[X]}(w:164≤max p.natDegree e.natDegree)(dp:p.natDegree≤237)(de:e.natDegree≤237)(en:e≠0)(r:IsCoprime (e^64) (p^64))(top:3582<max (p^64).natDegree (e^64).natDegree)(dA:A.natDegree≤1791)(dB:B.natDegree≤1791)(v:C₀.natDegree≤1791)(dD:D.natDegree≤1791)(dE:E.natDegree≤1791)(dG:G.natDegree≤1791)(dH:H.natDegree≤1791)(dJ:J.natDegree≤1791)

 (k:cube A B C₀ D (linear η ueg) 1≠0)(m:cube A B C₀ D (p^64) (e^64)*(linear η rowH)^64+cube E G H J (p^64) (e^64)=0)(o:p*cube A B C₀ D (linear η ueg) 1=e*(linear η rowY*cube A B C₀ D (linear η ueg) 1+cube E G H J (linear η ueg) 1)):
 False:=by
 let l:=linear η ueg;let y:=linear η rowY;let h:=linear η rowH;change cube A B C₀ D l 1≠0 at k;change cube A B C₀ D (p^64) (e^64)*h^64+cube E G H J (p^64) (e^64)=0 at m;change p*cube A B C₀ D l 1=e*(y*cube A B C₀ D l 1+cube E G H J l 1) at o;obtain ⟨i,hi⟩:=pickIndex k;obtain ⟨a,ea,da⟩:=root i A;obtain ⟨b,eb,db⟩:=root i B;obtain ⟨c,ec,dc⟩:=root i C₀;obtain ⟨d,ed,dd⟩:=root i D;obtain ⟨e₁,ee,de1⟩:=root i E;obtain ⟨f,ef,df⟩:=root i G;obtain ⟨g,eg,dg⟩:=root i H;obtain ⟨j,ej,dj⟩:=root i J

 let M:=cube (a^64) (b^64) (c^64) (d^64);let T:=cube (e₁^64) (f^64) (g^64) (j^64)
 have mn:M l 1 ≠ 0:=by
  rw[ea,eb,ec,ed] at hi;intro s;apply hi;unfold M cube at s;unfold cube;linear_combination Polynomial.X^i*s
 have up:M (p^64) (e^64)*h^64+T (p^64) (e^64)=0:=by
  have q:=congrArg (residue 64 i) m;have rz:residue 64 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb ec ed,project _ _ ee ef eg ej,
    rz,mul_assoc,←mul_add] at q
  exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have t:cube A B C₀ D l 1*T l 1=cube E G H J l 1*M l 1:=by
  unfold M T
  apply specialize r top dA dB v dD dE dG dH dJ
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)

  unfold M T at up
  linear_combination cube A B C₀ D (p^64) (e^64)*up-
    cube (a^64) (b^64) (c^64) (d^64) (p^64) (e^64)*m
 have aa:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ k;change cube A B C₀ D l 1*_=cube A B C₀ D l 1*_;linear_combination M l 1*o-e*t
 have ab:cube a b c d p e*h+cube e₁ f g j p e=0:=by
  apply eq_zero_of_pow_eq_zero (n:=2^6);rw[add_pow_char_pow _ _ 2,mul_pow,show (2^6:ℕ)=64 by decide,power,power]
  exact up
 have nz:a≠0∨b≠0∨c≠0∨d≠0:=by
  by_contra! z
  simp[M,cube,z.1,z.2.1,z.2.2.1,z.2.2.2] at mn
 have x:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp r
 exact reject η x en w dp de (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (by omega) nz ab aa
end
end ProximityPrize.SubmissionBinaryLower.ucG.C71
end UnitSplitCubic67

section
set_option maxHeartbeats 4600000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.C71
open ucw Polynomial R67 A67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma trans (a b c d l x z:F[X]):
 cube a b c d (l*z+x) z=cube a (a*l+b) (a*l^2+c) (cube a b c d l 1) x z:=by have e:(l*z+x)^2=(l*z)^2+x^2:=CharTwo.add_sq _ _;unfold cube;rw[pow_succ (l*z+x) 2,e];ring
private lemma back (a b c d l:F[X]):
 cube a (a*l+b) (a*l^2+c) (cube a b c d l 1) l 1=d:=by
 have s:=trans a b c d l l 1;rw[mul_one,CharTwo.add_self_eq_zero] at s
 simp only[cube,zero_pow (by decide:(3:ℕ)≠0),zero_pow (by decide:(2:ℕ)≠0),
  mul_zero,zero_add,one_pow,mul_one] at s
 simpa only[cube,one_pow,mul_one] using s.symm

private lemma along (a b c d u v w r x z y:F[X]):
 cube (y*a+u) (y*b+v) (y*c+w) (y*d+r) x z=y*cube a b c d x z+cube u v w r x z:=by unfold cube;ring
private lemma dims {a b c d l:F[X]}(e:l.natDegree=32)(h:a.natDegree≤1659)(db:b.natDegree≤1659)(i:c.natDegree≤1659)(j:d.natDegree≤1659):
 a.natDegree≤1755 ∧ (a*l+b).natDegree≤1755 ∧ (a*l^2+c).natDegree≤1755 ∧
 (cube a b c d l 1).natDegree≤1755:=by
 have f:(l^2).natDegree=64:=by rw[natDegree_pow,e]
 have g:(l^3).natDegree=96:=by rw[natDegree_pow,e]
 refine ⟨by omega,?_,?_,?_⟩
 .exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 .exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 simp only[cube,one_pow,mul_one];apply (natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) (by omega)
 all_goals apply natDegree_mul_le.trans;omega

lemma translate [PerfectRing F 2](η:BF64 →+* F)
 {a b c d u v w r p e:F[X]}(en:e≠0)(k:IsCoprime (e^64) (p^64))(top:3582<max (p^64).natDegree (e^64).natDegree)(o:a.natDegree≤1659)(db:b.natDegree≤1659)(q:c.natDegree≤1659)(t:d.natDegree≤1659)(du:u.natDegree≤1659)(dv:v.natDegree≤1659)(dw:w.natDegree≤1659)(dr:r.natDegree≤1659)(i:164≤max p.natDegree e.natDegree)(z:p.natDegree≤237)(x:e.natDegree≤237)(aa:d≠0)(h:linear η ujv*cube a b c d (linear η ueg*e^64+p^64) (e^64)+
  cube u v w r (linear η ueg*e^64+p^64) (e^64)=0)(j:p*d=e*r):
 False:=by
 let l:=linear η ueg;let y:=linear η rowY;let s:=unt η;have f:=dims s.dl o db q t;have g:=dims s.dl du dv dw dr
 have bound {m n:F[X]} (hm:m.natDegree≤1755) (hn:n.natDegree≤1755):
   (y*m+n).natDegree≤1791:=by
  have dy:y.natDegree=32:=udv η rowY 5 (by decide) (by decide +kernel)
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 apply projected η i z x en k top
   (f.1.trans (by decide)) (f.2.1.trans (by decide)) (f.2.2.1.trans (by decide)) (f.2.2.2.trans (by decide))
   (bound f.1 g.1) (bound f.2.1 g.2.1) (bound f.2.2.1 g.2.2.1) (bound f.2.2.2 g.2.2.2)
 .rwa[back]
 .rw[high67 η,trans,trans u v w r] at h
  rw[along];unfold y;linear_combination h
 rw[along,back,back];rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add];exact j

end
end ProximityPrize.SubmissionBinaryLower.ucG.C71
end
end

section
section LowerCube71
section EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.ucG.C71
open ucw Polynomial R67
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open J65
private lemma pair65 {a b u v:F[X]}(un:u≠0)(c:IsCoprime u v)(d:1659<u.natDegree)(db:b.natDegree≤1659)(e:a*u+b*v=0):a=0∧b=0:=by
 have f:u∣b:=c.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr d) ((natDegree_le_of_dvd f bn).trans db)
 rw[z,zero_mul,add_zero] at e;exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩

private lemma gap66 {h x y:F[X]}(b:h.natDegree=32768)(dy:y.natDegree≤32767)(a:h*x+y=0):x=0∧y=0:=by
 have zx:x=0:=by
  by_contra nz
  have d:h≠0:=by intro z;rw[z,natDegree_zero] at b;omega
  have c:h*x= -y:=eq_neg_of_add_eq_zero_left a;have dd:=natDegree_mul d nz;rw[c,natDegree_neg] at dd;omega
 exact ⟨zx,by simpa[zx] using a⟩

private lemma u1A {a b c u v:F[X]}(un:u≠0)(f:IsCoprime u v)(h:1659<u.natDegree)(db:b.natDegree≤1659)(j:c.natDegree≤1659)(d:form65 a b c u v=0):a=0∧b=0∧c=0:=by
 unfold form65 at d
 have i:u∣c:=(f.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination d⟩
 have g:c=0:=by
  by_contra nz
  exact (not_le.mpr h) ((natDegree_le_of_dvd i nz).trans j)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ un;rw[g] at d;linear_combination d
 obtain ⟨aa,bb⟩:=pair65 un f h db e;exact ⟨aa,bb,g⟩


lemma obstruction [PerfectRing F 2](η:BF64 →+* F) {S:Source F}
 {p a b c d A B C₀ D:F[X]}(f:Frame S 64 32768 (linear η ujv) (linear η ueg) p)(lo:10539≤S.U.natDegree)(x:S.U.natDegree≤15231)(r:a.natDegree≤1659)(db:b.natDegree≤1659)(l:c.natDegree≤1659)(s:d.natDegree≤1659)(o:A.natDegree≤1659)(j:B.natDegree≤1659)(k:C₀.natDegree≤1659)(q:D.natDegree≤1659)(g:linear η ujv*cube a b c d S.U (S.e^S.ℓ)+cube A B C₀ D S.U (S.e^S.ℓ)=0)(i:p*d=S.e*D):
 a=0∧b=0∧c=0∧d=0∧A=0∧B=0∧C₀=0∧D=0:=by
 let h:=linear η ujv;let u:=S.U;let v:=S.e^S.ℓ;have vn:v≠0:=pow_ne_zero _ f.en;have y:v.natDegree=64*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top;have w:h.natDegree=32768:=udv η ujv 15 (by decide) (by decide +kernel)
 change h*cube a b c d u v+cube A B C₀ D u v=0 at g
 by_cases z:d=0
 .have zD:D=0:=by rw[z,mul_zero] at i;exact (mul_eq_zero.mp i.symm).resolve_left f.en
  have m:h*form65 a b c u v+form65 A B C₀ u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un);unfold cube at g;unfold form65;rw[z,zD] at g;linear_combination g
  have cap:(form65 A B C₀ u v).natDegree≤32767:=by
   have su:u.natDegree≤15231:=x;have sv:v.natDegree≤15231:=by omega
   unfold form65;apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   .apply natDegree_mul_le.trans
    rw[natDegree_pow];omega
   .apply natDegree_mul_le.trans
    have hh:(B*u).natDegree≤B.natDegree+u.natDegree:=natDegree_mul_le;omega
   .apply natDegree_mul_le.trans
    rw[natDegree_pow];omega
  obtain ⟨ab,de⟩:=gap66 w cap m;obtain ⟨aa,bb,cc⟩:=u1A f.un f.redU (by omega) db l ab
  obtain ⟨xx,yy,zz⟩:=u1A f.un f.redU (by omega) j k de
  exact ⟨aa,bb,cc,z,xx,yy,zz,zD⟩
 exfalso
 have n:IsCoprime (S.e^64) (p^64):=by
  have a:=f.redU.symm;rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a;exact a
 have top:3582<max (p^64).natDegree (S.e^64).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 have tr:linear η ujv*cube a b c d (linear η ueg*S.e^64+p^64) (S.e^64)+
   cube A B C₀ D (linear η ueg*S.e^64+p^64) (S.e^64)=0:=by
  unfold u v at g;rwa[f.eu,f.len] at g
 exact C71.translate η f.en n top r db l s o j k q (by omega) (by omega) (by omega) z tr i
end
end ProximityPrize.SubmissionBinaryLower.ucG.C71
end EarlierProof

set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}


open ucw R67 C71
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK ujv
local notation "loK" => linear ηK ueg
private lemma uD00 (f:Frame S 64 32768 hiK loK p)(s:10539≤S.U.natDegree)(r:S.U.natDegree≤15231)(k:max S.e.natDegree p.natDegree≤237)
 {B:ℕ}(g:237+1659≤B)(no:¬Witness S B)

 (w:Fin 4→Bool→K[X])(c:∀j i,(w j i).natDegree≤1659)(d:(∑j:Fin 4,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(3-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ;change (∑j:Fin 4,(w j true+hiK*w j false)*v^j.val*S.U^(3-j.val))=0 at d;rw[Fin.sum_univ_four] at d
 change (w 0 true+hiK*w 0 false)*v^0*S.U^3+
  (w 1 true+hiK*w 1 false)*v^1*S.U^2+(w 2 true+hiK*w 2 false)*v^2*S.U^1+
  (w 3 true+hiK*w 3 false)*v^3*S.U^0=0 at d
 have h:S.U∣w 3 true+hiK*w 3 false:=by
  apply (f.redU.pow_right (n:=3)).dvd_of_dvd_mul_right
  refine ⟨-((w 0 true+hiK*w 0 false)*S.U^2+(w 1 true+hiK*w 1 false)*v*S.U+
   (w 2 true+hiK*w 2 false)*v^2),?_⟩
  change _*v^3=_;linear_combination d
 have o:p*w 3 false=S.e*w 3 true:=by
  let a:=w 3 true;let b:=w 3 false;have l:=c 3 true;have db:=c 3 false;change a.natDegree≤1659 at l;change b.natDegree≤1659 at db;change S.U∣a+hiK*b at h;have d:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have m:S.e*a-p*b=0:=by
   by_contra ne
   apply no;apply f.witness;refine ⟨1,by decide,_,ne,?_,?_⟩
   .rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans k) l).trans g))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans k) db).trans g))))
   intro R _ _ σ x y nil hJ hU _;rw[pow_one] at nil;rw[nil,add_zero,d];obtain ⟨z,hz⟩:=h;rw[hz];change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_;rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp m).symm

 have q:hiK*cube (w 0 false) (w 1 false) (w 2 false) (w 3 false) S.U v+
   cube (w 0 true) (w 1 true) (w 2 true) (w 3 true) S.U v=0:=by
  unfold cube;linear_combination d
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7⟩:=C71.obstruction ηK f s r
   (c 0 false) (c 1 false) (c 2 false) (c 3 false)
   (c 0 true) (c 1 true) (c 2 true) (c 3 true) q o
 intro j i
 fin_cases j <;> cases i
 .exact z0
 .exact z4
 .exact z1
 .exact z5
 .exact z2
 .exact z6
 .exact z3
 .exact z7

lemma Frame.uAsn (f:Frame S 64 32768 hiK loK p)(lo:10539≤S.U.natDegree)(hi:S.U.natDegree≤15231)(k n c r B:ℕ)(ek:k≤1659)(aa:n=3)(ec:c≤237)(a:max S.e.natDegree p.natDegree≤c)(b:237+1659≤B)(l:0<r)(ab:r≤64)(high:32768+k+n*S.U.natDegree<(B+1)*r)(d:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=32768:=udv ηK ujv 15 (by decide) (by decide +kernel)
 by_contra no
 have q:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans a),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have s:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ a
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact q;exact s
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤32768+k+n*S.U.natDegree:=by
  have m:(pick (1:K[X]) hiK z.2.1).natDegree≤32768:=by unfold pick;split;simp;exact hd.le
  have o:(H z.2).natDegree≤32768+k:=natDegree_mul_le.trans
    (Nat.add_le_add m (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add o ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have h (u:Fin (n+1) × I→K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[←zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uD00 f lo hi (a.trans ec) b no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using d
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top h (by rwa[f.len]) nc
 exact no (f.witness ⟨r,l,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
end LowerCube71

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
/-- Projection leaves degree at most 27. The resulting bands of width seven
remain disjoint at every positive jump divisible by eight. -/
lemma uCRK (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(J e:K[X])(k:J≠0)(h:e≠0)(i:A.secondG B=J^(2^4))(g:B.den=e^(2^4))(num:2^4*J.natDegree=524288+B.den.natDegree)(b:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  15232≤(U.natDegree:ℤ) ∨ 448*Mass (A.secondG B) U b≤2097152+199*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e k h i g num b ueg ujv 32768
  (by decide) (udv emb ueg 5 (by decide) (by decide +kernel)) uAPo
 change S.U.natDegree=U.natDegree at dy;change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U b≤(M:ℤ) at bound;have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top

 by_cases l:15232≤S.U.natDegree
 .left;omega
 right
 let c:=S.U.natDegree/64;let M:=(32768+7*c+3*S.U.natDegree)/7;have j:(linear emb ujv).natDegree=32768:=udv emb ujv 15 (by decide) (by decide +kernel)
 have d:max S.e.natDegree a.natDegree≤c:=by unfold c;omega
 have cut:Witness S M:=by
  by_cases big:10539≤S.U.natDegree
  .exact f.uAsn big (by omega) (7*c) 3 c 7 M (by unfold c;omega) rfl (by unfold c;omega)
    d (by unfold M;omega) (by decide) (by decide) (by unfold M;omega) (by omega)
  exact f.u0e j c (7*c) 3 7 M d (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
 have pay:=bound _ cut;unfold M c at pay;omega

lemma uCRJ (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(J e:K[X])(f:J≠0)(c:e≠0)(d:A.secondG B=J^(2^4))(b:B.den=e^(2^4))(num:2^4*J.natDegree=524288+B.den.natDegree)(a:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  13520≤(U.natDegree:ℤ) ∨ 448*Mass (A.secondG B) U a≤2097152+199*(U.natDegree:ℤ):=by intro U;rcases uCRK A B J e f c d b num a with h|h;{exact .inl (le_trans (by decide : (13520:ℤ)≤15232) h)};exact .inr h
end ProximityPrize.SubmissionBinaryLower.ucG
end
end
