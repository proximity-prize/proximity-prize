import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.Squeeze67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
def Prim67 (a b c d f g:F[X]):Prop:=∀x:F,
 a.eval x=0→b.eval x=0→c.eval x=0→d.eval x=0→f.eval x=0→g.eval x=0->False
private lemma shortTop {a b c d f g e p h:F[X]}(hp:768<=p.natDegree)(dp:p.natDegree<=1202)(de:e.natDegree<=560)(k:e≠0)(x:h.natDegree=2048)(db:b.natDegree<=200)(o:c.natDegree<=200)(dd:d.natDegree<=200)(v:f.natDegree<=200)(w:g.natDegree<=200)(nz:a≠0\/b≠0\/c≠0)(m:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0) :
 a=0 /\ b=0 /\ c≠0 /\ d≠0 /\ c.natDegree+2*e.natDegree+2048=d.natDegree+2*p.natDegree:=by
 have i:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have s:h≠0:=by intro z;rw[z,natDegree_zero] at x;omega
 have l {q:F[X]} (hq:q.natDegree<=200):(q*e^2).natDegree<=760+e.natDegree:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 have n {q:F[X]} (hq:q.natDegree<=200):(q*p*e).natDegree<=200+p.natDegree+e.natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (by omega)) le_rfl)
 have y:(d*p^2).natDegree<=2604:=by apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 have tr:(f*p*e+g*e^2).natDegree<=200+p.natDegree+e.natDegree:=
   (natDegree_add_le _ _).trans (max_le (n v) ((l w).trans (by omega)))
 rw[add_assoc (d*p^2)] at m;have uu:=congrArg natDegree (eq_neg_of_add_eq_zero_left m);rw[natDegree_neg] at uu
 have t: (a*p^2+b*p*e+c*e^2).natDegree<=556:=by
  have aa: (d*p^2+(f*p*e+g*e^2)).natDegree<=2604:=(natDegree_add_le _ _).trans (max_le y (by omega))
  by_cases z:a*p^2+b*p*e+c*e^2=0
  .rw[z,natDegree_zero];omega
  rw[natDegree_mul z s] at uu;omega
 have za:a=0:=by
  by_contra an
  have dt:=natDegree_mul an (pow_ne_zero 2 i);rw[natDegree_pow] at dt;have u:=(natDegree_add_le (b*p*e) (c*e^2)).trans (max_le_max (n db) (l o));rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt (by omega)] at t
  omega
 have zb:b=0:=by
  by_contra bn
  have dt:=natDegree_mul (mul_ne_zero bn i) k;rw[natDegree_mul bn i] at dt;have u:=l o;rw[za,zero_mul,zero_add,natDegree_add_eq_left_of_natDegree_lt (by omega)] at t
  omega
 have j:c≠0:=nz.resolve_left (not_not.mpr za) |>.resolve_left (not_not.mpr zb)
 rw[za,zb,zero_mul,zero_mul,zero_mul,zero_add,zero_add,
    natDegree_mul (mul_ne_zero j (pow_ne_zero _ k)) s,natDegree_mul j (pow_ne_zero _ k),natDegree_pow] at uu
 have big:(f*p*e+g*e^2).natDegree<(d*p^2).natDegree:=by
  have:=natDegree_add_le (d*p^2) (f*p*e+g*e^2);omega
 have r:d≠0:=by intro z;rw[z,zero_mul,natDegree_zero] at big;omega
 rw[natDegree_add_eq_left_of_natDegree_lt big,natDegree_mul r (pow_ne_zero _ i),natDegree_pow] at uu;exact ⟨za,zb,j,r,by omega⟩
private lemma smallCoef [IsAlgClosed F] {c d f g e p l y:F[X]}(s:Shape l y)(dl:∀x:F,(derivative l).eval x≠0)(hp:768<=p.natDegree)(de:e.natDegree<=560)(cp:IsCoprime e p)(o:e≠0)(i:c≠0)(dn:d≠0)(dv:e∣d)(w:Prim67 0 0 c d f g)(top:c.natDegree+2*e.natDegree+2048=d.natDegree+2*p.natDegree)(k:p*c^32=e*(y*c^32+(d^32*l^2+f^32*l+g^32))):
 c.natDegree=0 /\ e.natDegree=0 /\ p.natDegree=1024 /\ d.natDegree=0 /\ f.natDegree<=31 /\ g.natDegree<=32:=by
 let T:=d^32*l^2+f^32*l+g^32;have ed:e∣c^32:=cp.dvd_of_dvd_mul_left ⟨_,k⟩;obtain ⟨M,mx⟩:=ed;have j:M≠0:=by intro z;rw[z,mul_zero] at mx;exact pow_ne_zero _ i mx
 have r:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ o;rw[mx] at k;unfold T;linear_combination -k
 have cap:M∣c^2:=by
  classical
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots j;apply Multiset.le_iff_count.mpr;intro x;rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero i i)]
  by_cases z:M.eval x=0
  .have q:c.eval x=0:=by
    apply eq_zero_of_pow_eq_zero (n:=32);rw[<-eval_pow,mx,eval_mul,z,mul_zero]
   have t:=(rootMultiplicity_pos i).mpr (show c.IsRoot x from q)
   by_contra! bad
   have v:(Polynomial.X-C x)^3∣M:=(le_rootMultiplicity_iff j).mp (by omega)
   obtain ⟨dd,df,dg⟩:=flat67 (a:=d) (b:=f) (c:=g) (dl x)
     (dvd_trans v (show M∣T by rw[r];exact dvd_mul_left _ _))
   exact w x (by simp) (by simp) q dd df dg
  rw[rootMultiplicity_eq_zero z];simp
 have dm:=natDegree_le_of_dvd cap (pow_ne_zero _ i);rw[natDegree_pow] at dm;have me:=congrArg natDegree mx;rw[natDegree_pow,natDegree_mul o j] at me;have aa:(y*e).natDegree<p.natDegree:=lt_of_le_of_lt natDegree_mul_le (by rw[s.dy];omega)
 have dt:T.natDegree=p.natDegree+M.natDegree:=by
  have ne:p-y*e≠0:=by intro z;have hh:=congrArg natDegree (sub_eq_zero.mp z);omega
  rw[r,natDegree_mul ne j,natDegree_sub_eq_left_of_natDegree_lt aa]
 obtain ⟨bl,dd,df,dg,_⟩:=u5Y s d f g;have rest:=bl.rest;change T.natDegree%32=0 \/ T.natDegree%32=8 \/ T.natDegree%32=16 at rest;change 32*d.natDegree<=T.natDegree at dd;change 32*f.natDegree<=T.natDegree at df;change 32*g.natDegree<=T.natDegree+32 at dg;have ae:=natDegree_le_of_dvd dv dn;have cz:c.natDegree<=1:=by omega
 have zc:c.natDegree=0:=by omega
 have ez:e.natDegree=0:=by omega
 have t:p.natDegree=1024:=by omega
 have m:d.natDegree=0:=by omega
 have ab:f.natDegree<=31:=by
  by_contra! h
  have ac:f.natDegree=32:=by omega
  have fn:f≠0:=by intro z;rw[z,natDegree_zero] at ac;omega
  have nd:=natDegree_mul (pow_ne_zero 32 fn) (show l≠0 by intro z;have:=s.dl;rw[z,natDegree_zero] at this;omega)
  rw[natDegree_pow,s.dl] at nd;have af:(d^32*l^2).natDegree<=32:=by apply natDegree_mul_le.trans;rw[natDegree_pow,natDegree_pow,s.dl,m]
  unfold T at dt;have ag:=natDegree_add_eq_right_of_natDegree_lt (show (d^32*l^2).natDegree < (f^32*l).natDegree by omega)
  have ng:(g^32).natDegree=32*g.natDegree:=by rw[natDegree_pow]
  rw[dom67 (by omega)] at dt
  omega
 have ad:g.natDegree<=32:=by
  have ah:(d^32*l^2+f^32*l).natDegree<=1024:=by
   apply (natDegree_add_le _ _).trans;apply max_le <;> apply natDegree_mul_le.trans
   .rw[natDegree_pow,natDegree_pow,s.dl,m];omega
   rw[natDegree_pow,s.dl];omega
  by_contra! h
  have ng:(g^32).natDegree=32*g.natDegree:=by rw[natDegree_pow]
  unfold T at dt;rw[natDegree_add_eq_right_of_natDegree_lt (by omega)] at dt
  omega
 exact ⟨zc,ez,t,m,ab,ad⟩
lemma uAmV [IsAlgClosed F] {p e h l y a b c d f g:F[X]}(s:Shape l y)(dh:h.natDegree=2048)(dl:∀x:F,(derivative l).eval x≠0)(k:IsCoprime e p)(o:e≠0)(q:768<=p.natDegree)(dp:p.natDegree<=1202)(m:e.natDegree<=560)(db:b.natDegree<=200)(t:c.natDegree<=200)(v:d.natDegree<=200)(w:f.natDegree<=200)(z:g.natDegree<=200)(nz:a≠0\/b≠0\/c≠0)(r:Prim67 a b c d f g)(i:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0)(j:p*(a^32*l^2+b^32*l+c^32)=e*(y*(a^32*l^2+b^32*l+c^32)+(d^32*l^2+f^32*l+g^32))):
 a=0 /\ b=0 /\ c.natDegree=0 /\ e.natDegree=0 /\ p.natDegree=1024 /\ d.natDegree=0 /\ f.natDegree<=31 /\ g.natDegree<=32:=by
 obtain ⟨za,zb,cn,dn,top⟩:=shortTop q dp m o dh db t v w z nz i;subst a;subst b
 simp only[zero_pow (by decide:(32:ℕ)≠0),zero_mul,zero_add] at i j
 have dv:e∣d:=by
  apply (k.pow_right (n:=2)).dvd_of_dvd_mul_right;refine ⟨-(c*e*h+f*p+g*e),?_⟩;linear_combination i
 exact ⟨rfl,rfl,smallCoef s dl q m k o cn dn dv r top j⟩
lemma uDKZ {d f g t h l y:F[X]}(dt:t.natDegree=1024)(a:(derivative h).natDegree=0)(dy:(derivative y).natDegree=0)(o:derivative l≠0)(n:(derivative l).natDegree=0)(m:d.natDegree=0)(df:f.natDegree<=31)(dg:g.natDegree<=32)(i:h=d*t^2+f*t+g)(c:t=y+(d^32*l^2+f^32*l+g^32)):
 f.natDegree=0:=by
 have ds (x:F[X]):derivative (x^2)=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative x) x,CharTwo.add_self_eq_zero]
 have e:derivative d=0:=by
  obtain ⟨r,hr⟩:=natDegree_eq_zero.mp m;rw[<-hr,derivative_C]
 have j:derivative h=derivative f*t+f*derivative t+derivative g:=by
  rw[i];simp only[map_add,derivative_mul,ds,e,zero_mul,mul_zero,zero_add,add_zero]
 have k:derivative t=derivative y+f^32*derivative l:=by
  conv=>lhs;rw[c]
  simp only[map_add,derivative_mul,ds,u0E,zero_mul,mul_zero,zero_add,add_zero]
 by_contra nz
 have b:f≠0:=by intro z;apply nz;rw[z,natDegree_zero]
 have v:(derivative t).natDegree=32*f.natDegree:=by
  have mul:=(natDegree_mul (pow_ne_zero 32 b) o);rw[natDegree_pow] at mul;rw[k,natDegree_add_eq_right_of_natDegree_lt (by omega),mul,n,add_zero]
 have w:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have s:derivative t≠0:=by intro z;rw[z,natDegree_zero] at v;omega
 have md:=natDegree_mul b s;have gd:=natDegree_derivative_le g
 have sz:(f*derivative t+derivative g).natDegree=(f*derivative t).natDegree:=
   natDegree_add_eq_left_of_natDegree_lt (by omega)
 rw[j,add_assoc] at a
 by_cases z:derivative f=0
 .rw[z,zero_mul,zero_add] at a;omega
 have vd:=natDegree_mul z w;have fd:=natDegree_derivative_le f;rw[dom67 (p:=derivative f*t) (q:=f*derivative t+derivative g) (by omega)] at a
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw
open scoped Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
omit [CharP F 2] [PerfectRing F 2] in
private lemma nonzeroQuadratic {a b c p e:F[X]}(g:IsCoprime e p)(l:768<=p.natDegree)(db:b.natDegree<=200)(k:c.natDegree<=200)(m:a≠0\/b≠0\/c≠0):a*p^2+b*p*e+c*e^2≠0:=by
 intro f
 have h (x:F[X]) (dx:x.natDegree<=200) (w:p∣x):x=0:=by
  by_contra nzx
  have:=natDegree_le_of_dvd w nzx
  omega
 have j:c=0:=h _ k ((show IsCoprime p (e^2) from g.symm.pow_right).dvd_of_dvd_mul_right
   ⟨-(a*p+b*e),by linear_combination f⟩)
 rw[j,zero_mul,add_zero] at f
 have i:p≠0:=by intro z;rw[z,natDegree_zero] at l;omega
 have d:a*p+b*e=0:=by
  apply mul_left_cancel₀ i
  linear_combination f
 have zb:b=0:=h _ db (g.symm.dvd_of_dvd_mul_right ⟨-a,by linear_combination d⟩)
 rw[zb,zero_mul,add_zero] at d
 have za:=(mul_eq_zero.mp d).resolve_right i
 exact m.elim (· za) (fun u=>u.elim (· zb) (· j))
private lemma evalConicMinor {a b c d f g l:F[X]} {x:F}(u:(a^32*l^2+b^32*l+c^32).eval x=0)(v:(d^32*l^2+f^32*l+g^32).eval x=0):
 (A67.det67 a b c d f g).eval x=0:=by
 let t:=((frobeniusEquiv F 2).symm^[5]) (l.eval x);have dt:t^32=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 5
 have e {A B C₀:F[X]} (h:(A^32*l^2+B^32*l+C₀^32).eval x=0):
    A.eval x*t^2+B.eval x*t+C₀.eval x=0:=by
  simp only[eval_add,eval_mul,eval_pow,<-dt] at h;apply eq_zero_of_pow_eq_zero (n:=2^5);rw[add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2];linear_combination h
 have i:=e u;have j:=e v;let P:=a.eval x*f.eval x-b.eval x*d.eval x
 have m:a.eval x*g.eval x-c.eval x*d.eval x= -P*t:=by
  unfold P;linear_combination a.eval x*j-d.eval x*i
 have k:b.eval x*g.eval x-c.eval x*f.eval x=P*t^2:=by
  unfold P;linear_combination b.eval x*j-f.eval x*i
 simp only[A67.det67,eval_sub,eval_mul,eval_pow];rw[m,k];unfold P;ring
lemma conicRootBound [IsAlgClosed F] {a b c d f g l M:F[X]} {m:ℕ}(t:a.natDegree<=m)(db:b.natDegree<=m)(w:c.natDegree<=m)(y:d.natDegree<=m)(df:f.natDegree<=m)(dg:g.natDegree<=m)(e:A67.det67 a b c d f g≠0)(p:Prim67 a b c d f g)(k:∀x:F,(derivative l).eval x≠0)(o:M≠0)(i:M∣a^32*l^2+b^32*l+c^32)(j:M∣d^32*l^2+f^32*l+g^32):
 (∀x:F,M.rootMultiplicity x<=2) /\ M.natDegree<=8*m:=by
 classical
 have cap (x:F):M.rootMultiplicity x<=2:=by
  by_contra! bad
  have n:(Polynomial.X-C x)^3∣M:=(le_rootMultiplicity_iff o).mp (by omega)
  obtain ⟨za,zb,zc⟩:=flat67 (k x) (dvd_trans n i);obtain ⟨zd,zf,zg⟩:=flat67 (k x) (dvd_trans n j);exact p x za zb zc zd zf zg
 refine ⟨cap,?_⟩
 have s:M∣(A67.det67 a b c d f g)^2:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots o;apply Multiset.le_iff_count.mpr;intro x;rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero e e)]
  by_cases z:M.eval x=0
  .have h {u:F[X]} (d:M∣u):u.eval x=0:=by
    obtain ⟨r,rfl⟩:=d;rw[eval_mul,z,zero_mul]
   have v:=evalConicMinor (h i) (h j);have pd:=(rootMultiplicity_pos e).mpr (show (A67.det67 a b c d f g).IsRoot x from v);have:=cap x;omega
  rw[rootMultiplicity_eq_zero z];simp
 have q:=natDegree_le_of_dvd s (pow_ne_zero 2 e);rw[natDegree_pow] at q;have:=A67.uBlO t db w y df dg;omega
lemma largeDenConic [IsAlgClosed F] {p e h l y a b c d f g:F[X]}(s:Shape l y)(dh:h.natDegree=2048)(dl:∀x:F,(derivative l).eval x≠0)(cp:IsCoprime e p)(t:e≠0)(hp:768<=p.natDegree)(dp:p.natDegree<=1202)(ak:560<e.natDegree)(ae:e.natDegree<=1202)(ao:e.natDegree+54<=p.natDegree)(da:a.natDegree<=200)(db:b.natDegree<=200)(dc:c.natDegree<=200)(dd:d.natDegree<=200)(df:f.natDegree<=200)(dg:g.natDegree<=200)(n:a≠0\/b≠0\/c≠0)(ag:Prim67 a b c d f g)(o:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0)(i:p*(a^32*l^2+b^32*l+c^32)=e*(y*(a^32*l^2+b^32*l+c^32)+(d^32*l^2+f^32*l+g^32))):False:=by
 let A:=a*p^2+b*p*e+c*e^2;have j:A≠0:=nonzeroQuadratic cp hp db dc n;have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have v:A.natDegree<=556:=by
  have bd:(d*p^2+f*p*e+g*e^2).natDegree<=2604:=by
   apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   .apply natDegree_mul_le.trans;rw[natDegree_pow];omega
   .apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
   apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  have hA:=natDegree_mul j hn;change A*h+(d*p^2+f*p*e+g*e^2)=0 at o;rw[eq_neg_of_add_eq_zero_left o,natDegree_neg] at hA;omega
 have r:a≠0:=by
  intro z;have ea:e∣A:=⟨b*p+c*e,by unfold A;rw[z];ring⟩
  have h:=natDegree_le_of_dvd ea j;omega
 have af:A67.det67 a b c d f g≠0:=by
  have large:2048<=(a*h+d).natDegree:=by
   have am:=natDegree_mul r hn;rw[natDegree_add_eq_left_of_natDegree_lt (by omega:d.natDegree<(a*h).natDegree)]
   omega
  let P:=a*f-b*d;let Q:=a*g-c*d
  have ac:e*(P*p+Q*e)= -(a*h+d)*A:=by
   unfold P Q A;linear_combination a*o
  intro zero
  have ai:P^2*A=(P*p+Q*e)*(a*P*p+(b*P-a*Q)*e):=by
   unfold P Q A;unfold A67.det67 at zero;linear_combination a*e^2*zero
  have ab:P≠0:=by
   intro z
   have q:Q^2=0:=by
    change Q^2-P*(b*g-c*f)=0 at zero;simpa only[z,zero_mul,sub_zero] using zero
   have ne:a*h+d≠0:=by intro w;rw[w,natDegree_zero] at large;omega
   have n:=mul_ne_zero (neg_ne_zero.mpr ne) j;rw[<-ac,z,eq_zero_of_pow_eq_zero q,zero_mul,zero_mul,zero_add,mul_zero] at n;exact n rfl
  let u:=a*P*p+(b*P-a*Q)*e
  have aa:P^2*e= -(a*h+d)*u:=by
   apply mul_right_cancel₀ j;change P^2*e*A= -(a*h+d)*u*A;linear_combination e*ai+u*ac
  have al:P.natDegree<=400:=(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans
     (by omega)) (natDegree_mul_le.trans (by omega)))
  have k: -(a*h+d)*u≠0:=aa ▸ mul_ne_zero (pow_ne_zero _ ab) t;have md:=natDegree_mul (left_ne_zero_of_mul k) (right_ne_zero_of_mul k);rw[<-aa,natDegree_mul (pow_ne_zero _ ab) t,natDegree_pow,natDegree_neg] at md;omega
 let N:=a^32*l^2+b^32*l+c^32;let T:=d^32*l^2+f^32*l+g^32;obtain ⟨ns,an,bn,cn,eq⟩:=u5Y s a b c;obtain ⟨ts,dn,fn,gn,_⟩:=u5Y s d f g;have nn:N≠0:=fun h=>r (eq h).1
 change p*N=e*(y*N+T) at i;obtain ⟨M,mx⟩:=cp.dvd_of_dvd_mul_left (show e∣p*N from ⟨_,i⟩);have k:M≠0:=by intro z;apply nn;rw[mx,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ t;rw[mx] at i;linear_combination -i
 let m:=max (max (max a.natDegree b.natDegree) c.natDegree)
   (max (max d.natDegree f.natDegree) g.natDegree)
 obtain ⟨_,bound⟩:=conicRootBound (m:=m) (M:=M)
   (by unfold m;omega) (by unfold m;omega) (by unfold m;omega)
   (by unfold m;omega) (by unfold m;omega) (by unfold m;omega)
   af ag dl k ⟨e,by rw[mul_comm M];exact mx⟩ ⟨p-y*e,by rw[mul_comm M];exact mt⟩
 have nd:N.natDegree<=1202+8*m:=by rw[mx];exact natDegree_mul_le.trans (Nat.add_le_add ae bound)
 have td:T.natDegree<=1218+8*m:=by
  rw[mt];apply natDegree_mul_le.trans
  apply Nat.add_le_add _ bound
  exact (natDegree_sub_le _ _).trans (max_le (by omega)
      (natDegree_mul_le.trans (by rw[s.dy];omega)))
 have aj:m<=52:=by
  change (a^32*l^2+b^32*l+c^32).natDegree<=1202+8*m at nd;change (d^32*l^2+f^32*l+g^32).natDegree<=1218+8*m at td;have h:32*m<=1250+8*m:=by clear*-an bn cn dn fn gn nd td m;unfold m at *;omega
  omega
 unfold m at aj;have ad:=natDegree_mul r (pow_ne_zero 2 (show p≠0 by intro z;rw[z,natDegree_zero] at hp;omega))
 rw[natDegree_pow] at ad
 have bt:(b*p*e).natDegree<=b.natDegree+p.natDegree+e.natDegree:=
  natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
 have ct:(c*e^2).natDegree<=c.natDegree+2*e.natDegree:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow]
 have ah:(b*p*e+c*e^2).natDegree<(a*p^2).natDegree:=
  lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
 unfold A at v;rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt ah] at v;omega
end
