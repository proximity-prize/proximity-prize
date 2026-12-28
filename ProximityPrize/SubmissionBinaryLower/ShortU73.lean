import ProximityPrize.SubmissionBinaryLower.TAsymJet70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
def Prim67 (a b c d f g:F[X]):Prop:=∀x:F,
 a.eval x=0->b.eval x=0->c.eval x=0->d.eval x=0->f.eval x=0->g.eval x=0->False
private theorem shortTop {a b c d f g e p h:F[X]}
 (hp:1000<=p.natDegree) (dp:p.natDegree<=1200) (de:e.natDegree<=500)
 (en:e≠0) (dh:h.natDegree=2048)
 (db:b.natDegree<=200) (dc:c.natDegree<=200) (dd:d.natDegree<=200)
 (df:f.natDegree<=200) (dg:g.natDegree<=200) (nz:a≠0\/b≠0\/c≠0)
 (low:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0) :
 a=0 /\ b=0 /\ c≠0 /\ d≠0 /\ c.natDegree+2*e.natDegree+2048=d.natDegree+2*p.natDegree:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have sz {q:F[X]} (hq:q.natDegree<=200):(q*e^2).natDegree<=700+e.natDegree:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 have bt {q:F[X]} (hq:q.natDegree<=200):(q*p*e).natDegree<=200+p.natDegree+e.natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (by omega)) le_rfl)
 have dl:(d*p^2).natDegree<=2600:=by apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 have tr:(f*p*e+g*e^2).natDegree<=1900:=
   (natDegree_add_le _ _).trans (max_le ((bt df).trans (by omega)) ((sz dg).trans (by omega)))
 rw[add_assoc (d*p^2)] at low
 have uu:=congrArg natDegree (eq_neg_of_add_eq_zero_left low)
 rw[natDegree_neg] at uu
 have sm: (a*p^2+b*p*e+c*e^2).natDegree<=552:=by
  have bnd: (d*p^2+(f*p*e+g*e^2)).natDegree<=2600:=(natDegree_add_le _ _).trans (max_le dl (by omega))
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
 have big:(f*p*e+g*e^2).natDegree<(d*p^2).natDegree:=by
  have:=natDegree_add_le (d*p^2) (f*p*e+g*e^2);omega
 have dn:d≠0:=by intro z;rw[z,zero_mul,natDegree_zero] at big;omega
 rw[natDegree_add_eq_left_of_natDegree_lt big,natDegree_mul dn (pow_ne_zero _ pn),natDegree_pow] at uu
 exact ⟨za,zb,cn,dn,by omega⟩
private theorem smallCoef [IsAlgClosed F] {c d f g e p l y:F[X]}
 (s:Shape l y) (dl:∀x:F,(derivative l).eval x≠0)
 (hp:1000<=p.natDegree) (de:e.natDegree<=500)
 (cp:IsCoprime e p) (en:e≠0) (cn:c≠0) (dn:d≠0) (dv:e∣d)
 (prim:Prim67 0 0 c d f g)
 (top:c.natDegree+2*e.natDegree+2048=d.natDegree+2*p.natDegree)
 (high:p*c^32=e*(y*c^32+(d^32*l^2+f^32*l+g^32))):
 c.natDegree=0 /\ e.natDegree=0 /\ p.natDegree=1024 /\ d.natDegree=0 /\ f.natDegree<=31 /\ g.natDegree<=32:=by
 let T:=d^32*l^2+f^32*l+g^32
 have ed:e∣c^32:=cp.dvd_of_dvd_mul_left ⟨_,high⟩
 obtain ⟨M,mx⟩:=ed
 have mn:M≠0:=by intro z;rw[z,mul_zero] at mx;exact pow_ne_zero _ cn mx
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[mx] at high
  unfold T;linear_combination -high
 have cap:M∣c^2:=by
  classical
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots mn
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero cn cn)]
  by_cases z:M.eval x=0
  ·have eq:c.eval x=0:=by
    apply eq_zero_of_pow_eq_zero (n:=32)
    rw[←eval_pow,mx,eval_mul,z,mul_zero]
   have pd:=(rootMultiplicity_pos cn).mpr (show c.IsRoot x from eq)
   by_contra! bad
   have v:(Polynomial.X-C x)^3∣M:=(le_rootMultiplicity_iff mn).mp (by omega)
   obtain ⟨dd,df,dg⟩:=flat67 (a:=d) (b:=f) (c:=g) (dl x)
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
 obtain ⟨bl,dd,df,dg,_⟩:=u5Y s d f g
 have rest:=bl.rest
 change T.natDegree%32=0 \/ T.natDegree%32=8 \/ T.natDegree%32=16 at rest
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
  rw[dom67 (by omega)] at dt
  omega
 have g32:g.natDegree<=32:=by
  have low:(d^32*l^2+f^32*l).natDegree<=1024:=by
   apply (natDegree_add_le _ _).trans;apply max_le <;> apply natDegree_mul_le.trans
   ·rw[natDegree_pow,natDegree_pow,s.dl,dz];omega
   rw[natDegree_pow,s.dl];omega
  by_contra! h
  have ng:(g^32).natDegree=32*g.natDegree:=by rw[natDegree_pow]
  unfold T at dt
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega)] at dt
  omega
 exact ⟨zc,ez,pd,dz,f31,g32⟩
theorem uAmV [IsAlgClosed F] {p e h l y a b c d f g:F[X]}
 (s:Shape l y) (dh:h.natDegree=2048) (dl:∀x:F,(derivative l).eval x≠0)
 (cp:IsCoprime e p) (en:e≠0) (hp:1000<=p.natDegree)
 (dp:p.natDegree<=1200) (de:e.natDegree<=500)
 (db:b.natDegree<=200) (dc:c.natDegree<=200)
 (dd:d.natDegree<=200) (df:f.natDegree<=200) (dg:g.natDegree<=200)
 (nz:a≠0\/b≠0\/c≠0) (prim:Prim67 a b c d f g)
 (low:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*l^2+b^32*l+c^32)=e*(y*(a^32*l^2+b^32*l+c^32)+(d^32*l^2+f^32*l+g^32))):
 a=0 /\ b=0 /\ c.natDegree=0 /\ e.natDegree=0 /\ p.natDegree=1024 /\ d.natDegree=0 /\ f.natDegree<=31 /\ g.natDegree<=32:=by
 obtain ⟨za,zb,cn,dn,top⟩:=shortTop hp dp de en dh db dc dd df dg nz low
 subst a; subst b
 simp only[zero_pow (by decide:(32:ℕ)≠0),zero_mul,zero_add] at low high
 have dv:e∣d:=by
  apply (cp.pow_right (n:=2)).dvd_of_dvd_mul_right
  refine ⟨-(c*e*h+f*p+g*e),?_⟩
  linear_combination low
 exact ⟨rfl,rfl,smallCoef s dl hp de cp en cn dn dv prim top high⟩
theorem uDKZ {d f g t h l y:F[X]} (dt:t.natDegree=1024)
 (dh:(derivative h).natDegree=0) (dy:(derivative y).natDegree=0)
 (dn:derivative l≠0) (dl:(derivative l).natDegree=0)
 (dd:d.natDegree=0) (df:f.natDegree<=31) (dg:g.natDegree<=32)
 (low:h=d*t^2+f*t+g) (high:t=y+(d^32*l^2+f^32*l+g^32)):
 f.natDegree=0:=by
 have ds (x:F[X]):derivative (x^2)=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative x) x,CharTwo.add_self_eq_zero]
 have dd0:derivative d=0:=by
  obtain ⟨r,hr⟩:=natDegree_eq_zero.mp dd
  rw[←hr,derivative_C]
 have d1:derivative h=derivative f*t+f*derivative t+derivative g:=by
  rw[low]
  simp only[map_add,derivative_mul,ds,dd0,zero_mul,mul_zero,zero_add,add_zero]
 have d2:derivative t=derivative y+f^32*derivative l:=by
  conv => lhs;rw[high]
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
 rw[dom67 (p:=derivative f*t) (q:=f*derivative t+derivative g) (by omega)] at dh
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
