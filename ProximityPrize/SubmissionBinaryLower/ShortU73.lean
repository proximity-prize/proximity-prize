import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.Squeeze67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
def bil(a b c d f g:F[X]):Prop:=∀x:F,
 a.eval x=0->b.eval x=0->c.eval x=0->d.eval x=0->f.eval x=0->g.eval x=0->False
private theorem iO2{a b c d f g e p h:F[X]}
 (hp:808<=p.natDegree)(dp:p.natDegree<=1247)(de:e.natDegree<=600)
 (en:e≠0)(dh:h.natDegree=2048)
 (db:b.natDegree<=200)(dc:c.natDegree<=200)(dd:d.natDegree<=200)
 (df:f.natDegree<=200)(dg:g.natDegree<=200)(nz:a≠0\/b≠0\/c≠0)
 (low:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0) :
 a=0/\b=0/\c≠0/\d≠0/\c.natDegree+2*e.natDegree+2048=d.natDegree+2*p.natDegree:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have sz {q:F[X]}(hq:q.natDegree<=200):(q*e^2).natDegree<=800+e.natDegree:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 have bt {q:F[X]}(hq:q.natDegree<=200):(q*p*e).natDegree<=200+p.natDegree+e.natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (by omega)) le_rfl)
 have dl:(d*p^2).natDegree<=2694:=by apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 have tr:(f*p*e+g*e^2).natDegree<=200+p.natDegree+e.natDegree:=
   (natDegree_add_le _ _).trans (max_le (bt df) ((sz dg).trans (by omega)))
 rw[add_assoc (d*p^2)] at low
 have uu:=congrArg natDegree (eq_neg_of_add_eq_zero_left low)
 rw[natDegree_neg] at uu
 have sm:(a*p^2+b*p*e+c*e^2).natDegree<=646:=by
  have bnd:(d*p^2+(f*p*e+g*e^2)).natDegree<=2694:=(natDegree_add_le _ _).trans (max_le dl (by omega))
  by_cases z:a*p^2+b*p*e+c*e^2=0
  ·rw[z,natDegree_zero];omega
  rw[natDegree_mul z hn] at uu;omega
 have za:a=0:=by
  by_contra an
  have dt:=natDegree_mul an (pow_ne_zero 2 pn)
  rw[natDegree_pow] at dt
  have u:=(natDegree_add_le (b*p*e) (c*e^2)).trans (max_le_max (bt db) (sz dc))
  rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt (by omega)] at sm
  omega
 have zb:b=0:=by
  by_contra bn
  have dt:=natDegree_mul (mul_ne_zero bn pn) en
  rw[natDegree_mul bn pn] at dt
  have u:=sz dc
  rw[za,zero_mul,zero_add,natDegree_add_eq_left_of_natDegree_lt (by omega)] at sm
  omega
 have cn:c≠0:=nz.resolve_left (not_not.mpr za) |>.resolve_left (not_not.mpr zb)
 rw[za,zb,zero_mul,zero_mul,zero_mul,zero_add,zero_add,
    natDegree_mul (mul_ne_zero cn (pow_ne_zero _ en)) hn,natDegree_mul cn (pow_ne_zero _ en),natDegree_pow] at uu
 have EV:(f*p*e+g*e^2).natDegree<(d*p^2).natDegree:=by
  have:=natDegree_add_le (d*p^2) (f*p*e+g*e^2);omega
 have dn:d≠0:=by intro z;rw[z,zero_mul,natDegree_zero] at EV;omega
 rw[natDegree_add_eq_left_of_natDegree_lt EV,natDegree_mul dn (pow_ne_zero _ pn),natDegree_pow] at uu
 exact⟨za,zb,cn,dn,by omega⟩
private theorem iIc[IsAlgClosed F]{c d f g e p l y:F[X]}
 (s:Shape l y)(dl:∀x:F,(derivative l).eval x≠0)
 (hp:808<=p.natDegree)(de:e.natDegree<=600)
 (cp:IsCoprime e p)(en:e≠0)(cn:c≠0)(dn:d≠0)(dv:e∣d)
 (prim:bil 0 0 c d f g)
 (top:c.natDegree+2*e.natDegree+2048=d.natDegree+2*p.natDegree)
 (high:p*c^32=e*(y*c^32+(d^32*l^2+f^32*l+g^32))):
 c.natDegree=0/\e.natDegree=0/\p.natDegree=1024/\d.natDegree=0/\f.natDegree<=31/\g.natDegree<=32:=by
 let T:=d^32*l^2+f^32*l+g^32
 have ed:e∣c^32:=cp.dvd_of_dvd_mul_left ⟨_,high⟩
 obtain⟨M,mx⟩:=ed
 have mn:M≠0:=by intro z;rw[z,mul_zero] at mx;exact pow_ne_zero _ cn mx
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[mx] at high
  unfold T;linear_combination -high
 have cap:M∣c^2:=by
  classical
  apply(IsAlgClosed.splits _).dvd_of_roots_le_roots mn
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero cn cn)]
  by_cases z:M.eval x=0
  ·have eq:c.eval x=0:=by
    apply eq_zero_of_pow_eq_zero (n:=32)
    rw[<-eval_pow,mx,eval_mul,z,mul_zero]
   have pd:=(rootMultiplicity_pos cn).mpr (show c.IsRoot x from eq)
   by_contra! jR
   have v:(Polynomial.X-C x)^3∣M:=(le_rootMultiplicity_iff mn).mp (by omega)
   obtain⟨dd,df,dg⟩:=b1T (a:=d) (b:=f) (c:=g) (dl x)
     (dvd_trans v (show M∣T by rw[mt];exact dvd_mul_left _ _))
   exact prim x (by simp) (by simp) eq dd df dg
  rw[rootMultiplicity_eq_zero z];simp
 have dm:=natDegree_le_of_dvd cap (pow_ne_zero _ cn)
 rw[natDegree_pow] at dm
 have me:=congrArg natDegree mx
 rw[natDegree_pow,natDegree_mul en mn] at me
 have dyd:(y*e).natDegree<p.natDegree:=lt_of_le_of_lt natDegree_mul_le (by rw[s.dy];omega)
 have dt:T.natDegree=p.natDegree+M.natDegree:=by
  have ne:p-y*e≠0:=by intro z;have hh:=congrArg natDegree (sub_eq_zero.mp z);omega
  rw[mt,natDegree_mul ne mn,natDegree_sub_eq_left_of_natDegree_lt dyd]
 obtain⟨bl,dd,df,dg,_⟩:=u5Y s d f g
 have Tj:=bl.Tj
 change T.natDegree%32=0\/T.natDegree%32=8\/T.natDegree%32=16 at Tj
 change 32*d.natDegree<=T.natDegree at dd
 change 32*f.natDegree<=T.natDegree at df
 change 32*g.natDegree<=T.natDegree+32 at dg
 have dd0:=natDegree_le_of_dvd dv dn
 have cz:c.natDegree<=1:=by omega
 have zc:c.natDegree=0:=by omega
 have ez:e.natDegree=0:=by omega
 have pd:p.natDegree=1024:=by omega
 have dz:d.natDegree=0:=by omega
 have f31:f.natDegree<=31:=by
  by_contra! h
  have f32:f.natDegree=32:=by omega
  have fn:f≠0:=by intro z;rw[z,natDegree_zero] at f32;omega
  have nd:=natDegree_mul (pow_ne_zero 32 fn) (show l≠0 by intro z;have:=s.dl;rw[z,natDegree_zero] at this;omega)
  rw[natDegree_pow,s.dl] at nd
  have dl0:(d^32*l^2).natDegree<=32:=by apply natDegree_mul_le.trans;rw[natDegree_pow,natDegree_pow,s.dl,dz]
  unfold T at dt
  have ee0:=natDegree_add_eq_right_of_natDegree_lt (show (d^32*l^2).natDegree < (f^32*l).natDegree by omega)
  have ng:(g^32).natDegree=32*g.natDegree:=by rw[natDegree_pow]
  rw[aJ9 (by omega)] at dt
  omega
 have g32:g.natDegree<=32:=by
  have low:(d^32*l^2+f^32*l).natDegree<=1024:=by
   apply(natDegree_add_le _ _).trans;apply max_le<;>apply natDegree_mul_le.trans
   ·rw[natDegree_pow,natDegree_pow,s.dl,dz];omega
   rw[natDegree_pow,s.dl];omega
  by_contra! h
  have ng:(g^32).natDegree=32*g.natDegree:=by rw[natDegree_pow]
  unfold T at dt
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega)] at dt
  omega
 exact⟨zc,ez,pd,dz,f31,g32⟩
theorem fwc[IsAlgClosed F]{p e h l y a b c d f g:F[X]}
 (s:Shape l y)(dh:h.natDegree=2048)(dl:∀x:F,(derivative l).eval x≠0)
 (cp:IsCoprime e p)(en:e≠0)(hp:808<=p.natDegree)
 (dp:p.natDegree<=1247)(de:e.natDegree<=600)
 (db:b.natDegree<=200)(dc:c.natDegree<=200)
 (dd:d.natDegree<=200)(df:f.natDegree<=200)(dg:g.natDegree<=200)
 (nz:a≠0\/b≠0\/c≠0)(prim:bil a b c d f g)
 (low:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*l^2+b^32*l+c^32)=e*(y*(a^32*l^2+b^32*l+c^32)+(d^32*l^2+f^32*l+g^32))):
 a=0/\b=0/\c.natDegree=0/\e.natDegree=0/\p.natDegree=1024/\d.natDegree=0/\f.natDegree<=31/\g.natDegree<=32:=by
 obtain⟨za,zb,cn,dn,top⟩:=iO2 hp dp de en dh db dc dd df dg nz low
 subst a;subst b
 simp only[zero_pow (by decide:(32:ℕ)≠0),zero_mul,zero_add] at low high
 have dv:e∣d:=by
  apply(cp.pow_right (n:=2)).dvd_of_dvd_mul_right
  refine⟨-(c*e*h+f*p+g*e),?_⟩
  linear_combination low
 exact⟨rfl,rfl,iIc s dl hp de cp en cn dn dv prim top high⟩
theorem mma{d f g t h l y:F[X]}(dt:t.natDegree=1024)
 (dh:(derivative h).natDegree=0)(dy:(derivative y).natDegree=0)
 (dn:derivative l≠0)(dl:(derivative l).natDegree=0)
 (dd:d.natDegree=0)(df:f.natDegree<=31)(dg:g.natDegree<=32)
 (low:h=d*t^2+f*t+g)(high:t=y+(d^32*l^2+f^32*l+g^32)):
 f.natDegree=0:=by
 have ds (x:F[X]):derivative (x^2)=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative x) x,CharTwo.add_self_eq_zero]
 have dd0:derivative d=0:=by
  obtain⟨r,hr⟩:=natDegree_eq_zero.mp dd
  rw[<-hr,derivative_C]
 have d1:derivative h=derivative f*t+f*derivative t+derivative g:=by
  rw[low]
  simp only[map_add,derivative_mul,ds,dd0,zero_mul,mul_zero,zero_add,add_zero]
 have d2:derivative t=derivative y+f^32*derivative l:=by
  conv=>lhs;rw[high]
  simp only[map_add,derivative_mul,ds,u0E,zero_mul,mul_zero,zero_add,add_zero]
 by_contra nz
 have fn:f≠0:=by intro z;apply nz;rw[z,natDegree_zero]
 have td:(derivative t).natDegree=32*f.natDegree:=by
  have mul:=(natDegree_mul (pow_ne_zero 32 fn) dn)
  rw[natDegree_pow] at mul
  rw[d2,natDegree_add_eq_right_of_natDegree_lt (by omega),mul,dl,add_zero]
 have tn:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have nf:derivative t≠0:=by intro z;rw[z,natDegree_zero] at td;omega
 have md:=natDegree_mul fn nf
 have gd:=natDegree_derivative_le g
 have sz:(f*derivative t+derivative g).natDegree=(f*derivative t).natDegree:=
   natDegree_add_eq_left_of_natDegree_lt (by omega)
 rw[d1,add_assoc] at dh
 by_cases z:derivative f=0
 ·rw[z,zero_mul,zero_add] at dh;omega
 have vd:=natDegree_mul z tn
 have fd:=natDegree_derivative_le f
 rw[aJ9 (p:=derivative f*t) (q:=f*derivative t+derivative g) (by omega)] at dh
 omega
end
end ProximityPrize.SubmissionBinaryLower.DE.A73
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial Fq
open scoped Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
omit [CharP F 2] [PerfectRing F 2] in
private theorem icG{a b c p e:F[X]}(cp:IsCoprime e p)
 (hp:808<=p.natDegree)(db:b.natDegree<=200)(dc:c.natDegree<=200)
 (nz:a≠0\/b≠0\/c≠0):a*p^2+b*p*e+c*e^2≠0:=by
 intro eq
 have h (x:F[X])(dx:x.natDegree<=200)(w:p∣x):x=0:=by
  by_contra nzx
  have:=natDegree_le_of_dvd w nzx
  omega
 have zc:c=0:=h _ dc ((show IsCoprime p (e^2) from cp.symm.pow_right).dvd_of_dvd_mul_right
   ⟨-(a*p+b*e),by linear_combination eq⟩)
 rw[zc,zero_mul,add_zero] at eq
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have small:a*p+b*e=0:=by
  apply mul_left_cancel₀ pn
  linear_combination eq
 have zb:b=0:=h _ db (cp.symm.dvd_of_dvd_mul_right ⟨-a,by linear_combination small⟩)
 rw[zb,zero_mul,add_zero] at small
 have za:=(mul_eq_zero.mp small).resolve_right pn
 exact nz.elim (· za) (fun u=>u.elim (· zb) (· zc))
private theorem ihD{a b c d f g l:F[X]}{x:F}
 (u:(a^32*l^2+b^32*l+c^32).eval x=0)
 (v:(d^32*l^2+f^32*l+g^32).eval x=0):
 (A67.baf a b c d f g).eval x=0:=by
 let t:=((frobeniusEquiv F 2).symm^[5]) (l.eval x)
 have dt:t^32=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 5
 have grab {A B C₀:F[X]}(h:(A^32*l^2+B^32*l+C₀^32).eval x=0):
   A.eval x*t^2+B.eval x*t+C₀.eval x=0:=by
  simp only[eval_add,eval_mul,eval_pow,<-dt] at h
  apply eq_zero_of_pow_eq_zero (n:=2^5)
  rw[add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
  linear_combination h
 have ax:=grab u
 have dx:=grab v
 let P:=a.eval x*f.eval x-b.eval x*d.eval x
 have left:a.eval x*g.eval x-c.eval x*d.eval x= -P*t:=by
  unfold P
  linear_combination a.eval x*dx-d.eval x*ax
 have right:b.eval x*g.eval x-c.eval x*f.eval x=P*t^2:=by
  unfold P
  linear_combination b.eval x*dx-f.eval x*ax
 simp only[A67.baf,eval_sub,eval_mul,eval_pow]
 rw[left,right]
 unfold P;ring
theorem ihj[IsAlgClosed F]{a b c d f g l M:F[X]}{m:ℕ}
 (da:a.natDegree<=m)(db:b.natDegree<=m)(dc:c.natDegree<=m)
 (dd:d.natDegree<=m)(df:f.natDegree<=m)(dg:g.natDegree<=m)
 (dn:A67.baf a b c d f g≠0)(prim:bil a b c d f g)
 (dl:∀x:F,(derivative l).eval x≠0)
 (mn:M≠0)(inN:M∣a^32*l^2+b^32*l+c^32)(inT:M∣d^32*l^2+f^32*l+g^32):
 (∀x:F,M.rootMultiplicity x<=2)/\M.natDegree<=8*m:=by
 classical
 have cap (x:F):M.rootMultiplicity x<=2:=by
  by_contra! jR
  have dv:(Polynomial.X-C x)^3∣M:=(le_rootMultiplicity_iff mn).mp (by omega)
  obtain⟨za,zb,zc⟩:=b1T (dl x) (dvd_trans dv inN)
  obtain⟨zd,zf,zg⟩:=b1T (dl x) (dvd_trans dv inT)
  exact prim x za zb zc zd zf zg
 refine⟨cap,?_⟩
 have sub:M∣(A67.baf a b c d f g)^2:=by
  apply(IsAlgClosed.splits _).dvd_of_roots_le_roots mn
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero dn dn)]
  by_cases z:M.eval x=0
  ·have vanish {u:F[X]}(d:M∣u):u.eval x=0:=by
    obtain⟨r,rfl⟩:=d;rw[eval_mul,z,zero_mul]
   have v:=ihD (vanish inN) (vanish inT)
   have pd:=(rootMultiplicity_pos dn).mpr (show (A67.baf a b c d f g).IsRoot x from v)
   have:=cap x
   omega
  rw[rootMultiplicity_eq_zero z];simp
 have size:=natDegree_le_of_dvd sub (pow_ne_zero 2 dn)
 rw[natDegree_pow] at size
 have:=A67.hU7 da db dc dd df dg
 omega
theorem ilF[IsAlgClosed F]{p e h l y a b c d f g:F[X]}
 (s:Shape l y)(dh:h.natDegree=2048)(dl:∀x:F,(derivative l).eval x≠0)
 (cp:IsCoprime e p)(en:e≠0)(hp:808<=p.natDegree)(dp:p.natDegree<=1247)
 (deLo:600<e.natDegree)(deHi:e.natDegree<=1202)
 (gap:e.natDegree+54<=p.natDegree)
 (da:a.natDegree<=200)(db:b.natDegree<=200)(dc:c.natDegree<=200)
 (dd:d.natDegree<=200)(df:f.natDegree<=200)(dg:g.natDegree<=200)
 (nz:a≠0\/b≠0\/c≠0)(prim:bil a b c d f g)
 (low:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*l^2+b^32*l+c^32)=e*(y*(a^32*l^2+b^32*l+c^32)+(d^32*l^2+f^32*l+g^32))):False:=by
 let A:=a*p^2+b*p*e+c*e^2
 have akD:A≠0:=icG cp hp db dc nz
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have small:A.natDegree+2048<=200+2*p.natDegree:=by
  have bd:(d*p^2+f*p*e+g*e^2).natDegree<=200+2*p.natDegree:=by
   apply(natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
   ·apply natDegree_mul_le.trans;apply(Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
   apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  have hA:=natDegree_mul akD hn
  change A*h+(d*p^2+f*p*e+g*e^2)=0 at low
  rw[eq_neg_of_add_eq_zero_left low,natDegree_neg] at hA
  omega
 have az:a≠0:=by
  intro z
  have ea:e∣A:=⟨b*p+c*e,by unfold A;rw[z];ring⟩
  have h:=natDegree_le_of_dvd ea akD
  have pe:p≠0:=by intro v;rw[v,natDegree_zero] at hp;omega
  have ce:(c*e^2).natDegree<=200+2*e.natDegree:=by
   apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  unfold A at small akD
  rw[z,zero_mul,zero_add] at small akD
  by_cases bz:b=0
  ·rw[bz,zero_mul,zero_mul,zero_add] at small akD
   rw[natDegree_mul (left_ne_zero_of_mul akD) (pow_ne_zero _ en),natDegree_pow] at small
   omega
  have bp:=natDegree_mul (mul_ne_zero bz pe) en
  rw[natDegree_mul bz pe] at bp
  have ub:e.natDegree+2048<=200+2*p.natDegree:=by
   unfold A at h
   rw[z,zero_mul,zero_add] at h
   omega
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega)] at small
  omega
 have detn:A67.baf a b c d f g≠0:=by
  have large:2048<=(a*h+d).natDegree:=by
   have dg':=natDegree_mul az hn
   rw[natDegree_add_eq_left_of_natDegree_lt (by omega:d.natDegree<(a*h).natDegree)]
   omega
  let P:=a*f-b*d
  let Q:=a*g-c*d
  have rel:e*(P*p+Q*e)= -(a*h+d)*A:=by
   unfold P Q A
   linear_combination a*low
  intro zero
  have fac:P^2*A=(P*p+Q*e)*(a*P*p+(b*P-a*Q)*e):=by
   unfold P Q A
   unfold A67.baf at zero
   linear_combination a*e^2*zero
  have nzp:P≠0:=by
   intro z
   have q:Q^2=0:=by
    change Q^2-P*(b*g-c*f)=0 at zero
    simpa only [z,zero_mul,sub_zero] using zero
   have ne:a*h+d≠0:=by intro w;rw[w,natDegree_zero] at large;omega
   have nz:=mul_ne_zero (neg_ne_zero.mpr ne) akD
   rw[<-rel,z,eq_zero_of_pow_eq_zero q,zero_mul,zero_mul,zero_add,mul_zero] at nz
   exact nz rfl
  let u:=a*P*p+(b*P-a*Q)*e
  have link:P^2*e= -(a*h+d)*u:=by
   apply mul_right_cancel₀ akD
   change P^2*e*A= -(a*h+d)*u*A
   linear_combination e*fac+u*rel
  have degp:P.natDegree<=400:=(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans
     (by omega)) (natDegree_mul_le.trans (by omega)))
  have mn: -(a*h+d)*u≠0:=link ▸ mul_ne_zero (pow_ne_zero _ nzp) en
  have md:=natDegree_mul (left_ne_zero_of_mul mn) (right_ne_zero_of_mul mn)
  rw[<-link,natDegree_mul (pow_ne_zero _ nzp) en,natDegree_pow,natDegree_neg] at md
  omega
 let N:=a^32*l^2+b^32*l+c^32
 let T:=d^32*l^2+f^32*l+g^32
 obtain⟨ns,an,bn,cn,eq⟩:=u5Y s a b c
 obtain⟨ts,dn,fn,gn,_⟩:=u5Y s d f g
 have nn:N≠0:=fun h=>az (eq h).1
 change p*N=e*(y*N+T) at high
 obtain⟨M,mx⟩:=cp.dvd_of_dvd_mul_left (show e∣p*N from ⟨_,high⟩)
 have mn:M≠0:=by intro z;apply nn;rw[mx,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[mx] at high
  linear_combination -high
 let m:=max (max (max a.natDegree b.natDegree) c.natDegree)
   (max (max d.natDegree f.natDegree) g.natDegree)
 obtain⟨_,bound⟩:=ihj (m:=m) (M:=M)
   (by unfold m;omega) (by unfold m;omega) (by unfold m;omega)
   (by unfold m;omega) (by unfold m;omega) (by unfold m;omega)
   detn prim dl mn ⟨e,by rw[mul_comm M];exact mx⟩ ⟨p-y*e,by rw[mul_comm M];exact mt⟩
 have nd:N.natDegree<=1202+8*m:=by rw[mx];exact natDegree_mul_le.trans (Nat.add_le_add deHi bound)
 have td:T.natDegree<=1247+8*m:=by
  rw[mt];apply natDegree_mul_le.trans
  apply Nat.add_le_add _ bound
  exact(natDegree_sub_le _ _).trans (max_le (by omega)
      (natDegree_mul_le.trans (by rw[s.dy];omega)))
 have m52:m<=53:=by
  change (a^32*l^2+b^32*l+c^32).natDegree<=1202+8*m at nd
  change (d^32*l^2+f^32*l+g^32).natDegree<=1247+8*m at td
  have h:32*m<=1279+8*m:=by clear*-an bn cn dn fn gn nd td m;unfold m at *;omega
  omega
 unfold m at m52
 have ad:=natDegree_mul az (pow_ne_zero 2 (show p≠0 by intro z;rw[z,natDegree_zero] at hp;omega))
 rw[natDegree_pow] at ad
 have bt:(b*p*e).natDegree<=b.natDegree+p.natDegree+e.natDegree:=
  natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
 have ct:(c*e^2).natDegree<=c.natDegree+2*e.natDegree:=by
  apply natDegree_mul_le.trans
  rw[natDegree_pow]
 have dom:(b*p*e+c*e^2).natDegree<(a*p^2).natDegree:=
  lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
 unfold A at small
 rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt dom] at small
 omega
end
end ProximityPrize.SubmissionBinaryLower.DE.A73
