import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
section UnitMinor67
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F]
def det67 (a b c d f g:F[X]):F[X]:=(a*g-c*d)^2-(a*f-b*d)*(b*g-c*f)
lemma uBlO {a b c d f g:F[X]} {m:ℕ}(h:a.natDegree<=m)(db:b.natDegree<=m)(i:c.natDegree<=m)(j:d.natDegree<=m)(k:f.natDegree<=m)(l:g.natDegree<=m):
 (det67 a b c d f g).natDegree<=4*m:=by
 have e {w x y z:F[X]} (dw:w.natDegree<=m) (dx:x.natDegree<=m)
   (dy:y.natDegree<=m) (dz:z.natDegree<=m):(w*x-y*z).natDegree<=m+m:=
  (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dw dx))
     (natDegree_mul_le.trans (Nat.add_le_add dy dz)))
 apply (natDegree_sub_le _ _).trans
 refine max_le ?_ (natDegree_mul_le.trans (le_trans (Nat.add_le_add (e h k db j)
    (e db l i k)) (by omega)))
 rw[natDegree_pow];have:=e h l i j;omega
lemma uAvo {a b c p e:F[X]}(g:IsCoprime e p)(l:246<=p.natDegree)(db:b.natDegree<=22)(k:c.natDegree<=22)(m:a≠0\/b≠0\/c≠0):a*p^2+b*p*e+c*e^2≠0:=by
 intro f
 have h (x:F[X]) (dx:x.natDegree<=22) (w:p∣x):x=0:=by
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
lemma uBlQ {a b c d f g h p e:F[X]}(cp:IsCoprime e p)(j:e≠0)(hp:246<=p.natDegree)(dp:p.natDegree<=269)(de:e.natDegree<=269)(dh:h.natDegree=512)(da:a.natDegree<=22)(db:b.natDegree<=22)(dc:c.natDegree<=22)(dd:d.natDegree<=22)(df:f.natDegree<=22)(dg:g.natDegree<=22)(k:a≠0\/b≠0\/c≠0)(m:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0):
 det67 a b c d f g≠0:=by
 let A:=a*p^2+b*p*e+c*e^2;have l:A≠0:=uAvo cp hp db dc k;have r:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have ad {u v:F[X]} (dv:v.natDegree<512) (we:u*h+v=0):u=0:=by
  by_contra un
  have d:=natDegree_mul un r;rw[eq_neg_of_add_eq_zero_left we,natDegree_neg] at d;omega
 by_cases i:a=0
 .have af:(d*p^2+f*p*e+g*e^2).natDegree<=560:=by
   apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   .apply natDegree_mul_le.trans;rw[natDegree_pow];omega
   .apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
   apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  have n:=natDegree_mul l r;unfold A at n;rw[eq_neg_of_add_eq_zero_left m,natDegree_neg] at n
  have o:b=0:=by
   by_contra bn
   have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
   rw[i,zero_mul,zero_add,show b*p*e+c*e^2=(b*p+c*e)*e by ring,
      natDegree_mul (left_ne_zero_of_mul (show (b*p+c*e)*e≠0 from by
       simpa only [A,i,zero_mul,zero_add,show b*p*e+c*e^2=(b*p+c*e)*e by ring] using l)) j] at n
   have d1:=natDegree_mul bn pn;have d2:(c*e).natDegree<=c.natDegree+e.natDegree:=natDegree_mul_le;rw[natDegree_add_eq_left_of_natDegree_lt (by omega:(c*e).natDegree<(b*p).natDegree)] at n
   omega
  have y: c≠0:=(k.resolve_left (not_not.mpr i)).resolve_left (not_not.mpr o)
  have dn:d≠0:=by
   intro dz
   have ab:(b*p+c*e)*h+(f*p+g*e)=0:=by
    apply mul_left_cancel₀ j;rw[i,dz] at m;linear_combination m
   have gv:(f*p+g*e).natDegree<512:=by
    apply lt_of_le_of_lt (natDegree_add_le _ _);apply max_lt <;> apply lt_of_le_of_lt natDegree_mul_le <;> omega
   have zw:=ad gv ab;rw[o,zero_mul,zero_add] at zw;exact (mul_ne_zero y j) zw
  simp [det67,i,o,y,dn]
 have aa:512<=(a*h+d).natDegree:=by
  have ag:=natDegree_mul i r;rw[natDegree_add_eq_left_of_natDegree_lt (by omega:d.natDegree<(a*h).natDegree)]
  omega
 let P:=a*f-b*d;let Q:=a*g-c*d
 have x:e*(P*p+Q*e)= -(a*h+d)*A:=by
  unfold P Q A;linear_combination a*m
 intro zero
 have ac:P^2*A=(P*p+Q*e)*(a*P*p+(b*P-a*Q)*e):=by
  unfold P Q A;unfold det67 at zero;linear_combination a*e^2*zero
 have t:P≠0:=by
  intro z
  have q:Q^2=0:=by
   change Q^2-P*(b*g-c*f)=0 at zero;simpa only [z,zero_mul,sub_zero] using zero
  have ne:a*h+d≠0:=by intro w;rw[w,natDegree_zero] at aa;omega
  have k:=mul_ne_zero (neg_ne_zero.mpr ne) l;rw[<-x,z,eq_zero_of_pow_eq_zero q,zero_mul,zero_mul,zero_add,mul_zero] at k;exact k rfl
 let u:=a*P*p+(b*P-a*Q)*e
 have s:P^2*e= -(a*h+d)*u:=by
  apply mul_right_cancel₀ l;change P^2*e*A= -(a*h+d)*u*A;linear_combination e*ac+u*x
 have ae:P.natDegree<=44:=(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans
    (by omega)) (natDegree_mul_le.trans (by omega)))
 have mn: -(a*h+d)*u≠0:=s ▸ mul_ne_zero (pow_ne_zero _ t) j;have md:=natDegree_mul (left_ne_zero_of_mul mn) (right_ne_zero_of_mul mn);rw[<-s,natDegree_mul (pow_ne_zero _ t) j,natDegree_pow,natDegree_neg] at md;omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitMinor67
section UnitRise67
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open scoped Classical
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
variable {l y:F[X]}(s:Shape l y)
private lemma keep67 {n r v:F[X]}(b:uok s v)(a:n.natDegree+8<=r.natDegree)(e:r.natDegree%64=8 \/ r.natDegree%64=40 \/ r.natDegree%64=48):
 n.natDegree+8<=(r+v).natDegree:=by
 have d:=b.rest;have c:r.natDegree≠v.natDegree:=by omega
 rw[dom67 c];exact a.trans (le_max_left _ _)
private lemma uDbH {n a b c v:F[X]}(m:uok s v)(k:n=a*s.t+b*l+c)(h:a≠0→a.natDegree+64<=n.natDegree)(db:b≠0→b.natDegree+64<=n.natDegree)(i:c.natDegree=n.natDegree)(e:Block c)(o:c≠0):n.natDegree+8<=(y*n+v).natDegree:=by
 have f:(a*s.t).natDegree+32<=n.natDegree \/ a*s.t=0:=by
  by_cases z:a=0
  .right;simp [z]
  left;have:=(show (a*s.t).natDegree<=a.natDegree+s.t.natDegree from natDegree_mul_le)
  have:=s.dt;specialize h z;omega
 have g:(b*l).natDegree+32<=n.natDegree \/ b*l=0:=by
  by_cases z:b=0
  .right;simp [z]
  left;have:=(show (b*l).natDegree<=b.natDegree+l.natDegree from natDegree_mul_le)
  have:=s.dl;specialize db z;omega
 have w:(y*(a*s.t+b*l)).natDegree<=n.natDegree:=by
  by_cases z:a*s.t=0/\b*l=0
  .simp [z.1,z.2]
  apply natDegree_mul_le.trans;apply (Nat.add_le_add le_rfl (natDegree_add_le _ _)).trans;rw[s.dy];rcases f with aa|aa <;> rcases g with bb|bb
  .omega
  .rw[bb,natDegree_zero];omega
  .rw[aa,natDegree_zero];omega
  exact (z ⟨aa,bb⟩).elim
 have p:s.z≠0:=by intro z;have d:=s.dz;rw[z,natDegree_zero] at d;omega
 let r:=s.z*c+y*(a*s.t+b*l)
 have j:r.natDegree=n.natDegree+8:=by
  have d:(s.z*c).natDegree=n.natDegree+8:=by rw[natDegree_mul p o,s.dz,i,add_comm]
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans d
 let u:=C s.δ*c*s.t+C s.γ*c*l+0;have cut:uok s u:=⟨_,_,_,e.sc _,e.sc _,⟨0,by simp⟩,rfl⟩
 rw[show y*n+v=r+(v+u) by unfold r u;rw[k];simp only[s.high];ring]
 have q:=e.deg;exact keep67 s (m.plus cut) j.ge (by omega)
private lemma uCXQ {n a b c v:F[X]}(hv:uok s v)(x:n=a*s.t+b*l+c)(da:a.natDegree<=b.natDegree)(dc:c.natDegree<=b.natDegree)(db:n.natDegree=b.natDegree+32)(ha:Block a)(e:Block b)(j:b≠0):
 n.natDegree+8<=(y*n+v).natDegree:=by
 let m:=C s.δ*b+C s.γ*a;let r:=m*l*s.t+s.z*b*l;let q:=(C s.δ*s.t+s.z)*a*s.t+y*c;have k:s.z≠0:=by intro z;have d:=s.dz;rw[z,natDegree_zero] at d;omega
 have nt:s.t≠0:=by intro z;have d:=s.dt;rw[z,natDegree_zero] at d;omega
 have g:l≠0:=by intro z;have d:=s.dl;rw[z,natDegree_zero] at d;omega
 have mb:Block m:=(e.sc _).add (ha.sc _);have b0:=e.deg
 have h:n.natDegree+8<=r.natDegree /\ (r.natDegree%64=40 \/ r.natDegree%64=48):=by
  have dz:(s.z*b*l).natDegree=b.natDegree+40:=by
   rw[natDegree_mul (mul_ne_zero k j) g,natDegree_mul k j,s.dz,s.dl];omega
  unfold r
  by_cases f:m=0
  .rw[f,zero_mul,zero_mul,zero_add,dz];omega
  have md:(m*l*s.t).natDegree=m.natDegree+48:=by
   rw[natDegree_mul (mul_ne_zero f g) nt,natDegree_mul f g,s.dl,s.dt]
  have:=mb.deg;rw[dom67 (p:=m*l*s.t) (q:=s.z*b*l) (by omega)]
  omega
 have dq:q.natDegree<=n.natDegree:=by
  have d:(C s.δ*s.t+s.z).natDegree<=16:=(natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans s.dt.le) (s.dz.trans_le (by decide)))
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  .apply natDegree_mul_le.trans
   apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;rw[s.dt];omega
  apply natDegree_mul_le.trans;rw[s.dy];omega
 have o:y*n+v=r+q+(v+C s.γ*b*l^2):=by unfold r m q;rw[x];simp only[s.high];ring
 rw[o];have w:=hv.plus (uAp0 s (e.sc s.γ));have i:(r+q).natDegree=r.natDegree:=natDegree_add_eq_left_of_natDegree_lt (by omega)
 exact keep67 s w (by rw[i];exact h.1) (by rw[i];exact .inr h.2)
lemma rise67 {n v:F[X]}(l:uok s n)(f:uok s v)(i:n≠0):
 n.natDegree+8<=(y*n+v).natDegree:=by
 obtain ⟨a,b,c,ha,hb,hc,eq⟩:=l;obtain ⟨da,db,dc,dn⟩:=u4i s ha hb hc;rw[<-eq] at da db dc dn;have r:=ha.deg;have x:=hb.deg;have c0:=hc.deg
 have m (h:n.natDegree%64=0) :
   (a≠0→a.natDegree+64<=n.natDegree) /\ (b≠0→b.natDegree+64<=n.natDegree):=by
  exact ⟨fun na=>by specialize da na;omega,fun nb=>by specialize db nb;omega⟩
 have top (h:n.natDegree≠0):n.natDegree<=max (max (if a=0 then 0 else a.natDegree+16)
   (if b=0 then 0 else b.natDegree+32)) c.natDegree:=by
  rw[eq];apply (natDegree_add_le _ _).trans;apply max_le_max _ le_rfl;apply (natDegree_add_le _ _).trans;apply max_le_max
  .split
   .rename_i he;simp[he]
   rw[<-s.dt];exact natDegree_mul_le
  split
  .rename_i he;simp[he]
  rw[<-s.dl];exact natDegree_mul_le
 rcases dn with dz|dz|dz
 .obtain ⟨ca,cb⟩:=m dz
  have g:c.natDegree=n.natDegree /\ c≠0:=by
   by_cases o:n.natDegree=0
   .have e:a=0:=by by_contra nz;specialize ca nz;omega
    have k:b=0:=by by_contra nz;specialize cb nz;omega
    simp only[e,k,zero_mul,zero_add] at eq;exact eq ▸ ⟨rfl,i⟩
   have u:=top o
   have p:(if a=0 then 0 else a.natDegree+16)<n.natDegree:=by
    split
    .omega
    .specialize ca (by assumption);omega
   have q:(if b=0 then 0 else b.natDegree+32)<n.natDegree:=by
    split
    .omega
    .specialize cb (by assumption);omega
   exact ⟨by omega,by intro z;rw[z,natDegree_zero] at dc u;omega⟩
  exact uDbH s f eq ca cb g.1 hc g.2
 .have yn:y≠0:=by intro z;have d:=s.dy;rw[z,natDegree_zero] at d;omega
  have d:n.natDegree+32=(y*n).natDegree:=by rw[natDegree_mul yn i,s.dy,add_comm]
  exact keep67 s f (by omega) (by omega)
 have t:=top (by omega)
 have w:a.natDegree+16<n.natDegree:=by
  by_cases e:a=0
  .rw[e,natDegree_zero];omega
  specialize da e;omega
 have nb:b≠0:=by
  intro z;rw[if_pos z] at t
  split at t <;> omega
 have j:n.natDegree=b.natDegree+32:=by
  rw[if_neg nb] at t;specialize db nb
  split at t <;> omega
 exact uCXQ s f eq (by omega) (by omega) j ha hb nb
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitRise67
section UnitSqueeze67
section EarlierProof
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
def Prim67 (a b c d f g:F[X]):Prop:=∀x:F,
 a.eval x=0→b.eval x=0→c.eval x=0→d.eval x=0→f.eval x=0→g.eval x=0->False
private lemma uBT8 {a b c d f g l:F[X]} {x:F}(u:(a^64*l^2+b^64*l+c^64).eval x=0)(v:(d^64*l^2+f^64*l+g^64).eval x=0):
 (det67 a b c d f g).eval x=0:=by
 let t:=((frobeniusEquiv F 2).symm^[6]) (l.eval x);have dt:t^64=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 6
 have e {A B C₀:F[X]} (h:(A^64*l^2+B^64*l+C₀^64).eval x=0):
    A.eval x*t^2+B.eval x*t+C₀.eval x=0:=by
  simp only[eval_add,eval_mul,eval_pow,<-dt] at h;apply eq_zero_of_pow_eq_zero (n:=2^6);rw[add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2];linear_combination h
 have i:=e u;have j:=e v;let P:=a.eval x*f.eval x-b.eval x*d.eval x
 have m:a.eval x*g.eval x-c.eval x*d.eval x= -P*t:=by
  unfold P;linear_combination a.eval x*j-d.eval x*i
 have k:b.eval x*g.eval x-c.eval x*f.eval x=P*t^2:=by
  unfold P;linear_combination b.eval x*j-f.eval x*i
 simp only[det67,eval_sub,eval_mul,eval_pow];rw[m,k];unfold P;ring
lemma uCNf [IsAlgClosed F] {a b c d f g l M:F[X]} {m:ℕ}(t:a.natDegree<=m)(db:b.natDegree<=m)(w:c.natDegree<=m)(y:d.natDegree<=m)(df:f.natDegree<=m)(dg:g.natDegree<=m)(e:det67 a b c d f g≠0)(p:Prim67 a b c d f g)(k:∀x:F,(derivative l).eval x≠0)(o:M≠0)(i:M∣a^64*l^2+b^64*l+c^64)(j:M∣d^64*l^2+f^64*l+g^64):
 (∀x:F,M.rootMultiplicity x<=2) /\ M.natDegree<=8*m:=by
 classical
 have cap (x:F):M.rootMultiplicity x<=2:=by
  by_contra! bad
  have n:(Polynomial.X-C x)^3∣M:=(le_rootMultiplicity_iff o).mp (by omega)
  obtain ⟨za,zb,zc⟩:=flat67 (k x) (dvd_trans n i);obtain ⟨zd,zf,zg⟩:=flat67 (k x) (dvd_trans n j);exact p x za zb zc zd zf zg
 refine ⟨cap,?_⟩
 have s:M∣(det67 a b c d f g)^2:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots o;apply Multiset.le_iff_count.mpr;intro x;rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero e e)]
  by_cases z:M.eval x=0
  .have h {u:F[X]} (d:M∣u):u.eval x=0:=by
    obtain ⟨r,rfl⟩:=d;rw[eval_mul,z,zero_mul]
   have v:=uBT8 (h i) (h j);have pd:=(rootMultiplicity_pos e).mpr (show (det67 a b c d f g).IsRoot x from v);have:=cap x;omega
  rw[rootMultiplicity_eq_zero z];simp
 have q:=natDegree_le_of_dvd s (pow_ne_zero 2 e);rw[natDegree_pow] at q;have:=uBlO t db w y df dg;omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
private lemma u5Z {p e a b c:F[X]}(k:246<=p.natDegree)(j:e≠0)(m:e.natDegree+8<=p.natDegree)(h:(a*p^2+b*p*e+c*e^2).natDegree<=48)(db:b.natDegree<=6)(o:c.natDegree<=6):a=0 /\ b=0:=by
 have d:p≠0:=by intro z;rw[z,natDegree_zero] at k;omega
 have n:(c*e^2).natDegree<=c.natDegree+2*e.natDegree:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow]
 have f:a=0:=by
  by_contra an
  have i:=natDegree_mul an (pow_ne_zero 2 d);rw[natDegree_pow] at i
  have g:(b*p*e).natDegree<=b.natDegree+p.natDegree+e.natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
  have l:(b*p*e+c*e^2).natDegree<(a*p^2).natDegree:=
    lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
  rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt l] at h;omega
 refine ⟨f,?_⟩
 by_contra bn
 have g:=natDegree_mul (mul_ne_zero bn d) j;rw[natDegree_mul bn d] at g;rw[f,zero_mul,zero_add,natDegree_add_eq_left_of_natDegree_lt (by omega)] at h
 omega
lemma uDdp [IsAlgClosed F] {p e h l y a b c d f g:F[X]}(s:Shape l y)(dh:h.natDegree=512)(dl:∀x:F,(derivative l).eval x≠0)(n:IsCoprime e p)(j:e≠0)(top:246<=max p.natDegree e.natDegree)(dp:p.natDegree<=269)(de:e.natDegree<=269)(da:a.natDegree<=22)(db:b.natDegree<=22)(w:c.natDegree<=22)(dd:d.natDegree<=22)(df:f.natDegree<=22)(dg:g.natDegree<=22)(q:a≠0\/b≠0\/c≠0)(ac:Prim67 a b c d f g)(t:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0)(i:p*(a^64*l^2+b^64*l+c^64)=e*(y*(a^64*l^2+b^64*l+c^64)+(d^64*l^2+f^64*l+g^64))):
 a=0 /\ b=0 /\ 246<=p.natDegree /\ d.natDegree<=6 /\ f.natDegree<=6 /\ g.natDegree<=6 /\
 ∃M:F[X],M≠0 /\ c^64=e*M /\ ∀x:F,M.rootMultiplicity x<=2:=by
 let N:=a^64*l^2+b^64*l+c^64
 let T:=d^64*l^2+f^64*l+g^64
 obtain ⟨ns,an,bn,cn,eq⟩:=u5Y s a b c
 obtain ⟨ts,dn,fn,gn,_⟩:=u5Y s d f g
 have o:N≠0:=by intro z;obtain ⟨r,u,v⟩:=eq z;exact q.elim (· r) (fun h=>h.elim (· u) (· v))
 have aa:N.natDegree+8<=(y*N+T).natDegree:=rise67 s ns ts o
 have wn:y*N+T≠0:=by intro z;rw[z,natDegree_zero] at aa;omega
 change p*N=e*(y*N+T) at i
 have pn:p≠0:=left_ne_zero_of_mul (show p*N≠0 from i.symm ▸ mul_ne_zero j wn)
 have ae:=congrArg natDegree i
 rw[natDegree_mul pn o,natDegree_mul j wn] at ae
 have ad:e.natDegree+8<=p.natDegree:=by omega
 have k:246<=p.natDegree:=by omega
 have ab:=uBlQ n j k dp de dh da db w dd df dg q t
 have ed:e∣N:=n.dvd_of_dvd_mul_left ⟨_,i⟩
 obtain ⟨M,mx⟩:=ed
 have mn:M≠0:=by intro z;apply o;rw[mx,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ j
  rw[mx] at i
  linear_combination -i
 let m:=max (max (max a.natDegree b.natDegree) c.natDegree)
    (max (max d.natDegree f.natDegree) g.natDegree)
 obtain ⟨cap,bound⟩:=uCNf (m:=m) (M:=M) (by unfold m;clear*-;omega)
    (by unfold m;clear*-;omega) (by unfold m;clear*-;omega) (by unfold m;clear*-;omega) (by unfold m;clear*-;omega)
    (by unfold m;clear*-;omega) ab ac dl mn ⟨e,by rw[mul_comm M];exact mx⟩
    ⟨p-y*e,by rw[mul_comm M];exact mt⟩
 have nd:N.natDegree<=269+8*m:=by rw[mx];exact natDegree_mul_le.trans (Nat.add_le_add de bound)
 have td:T.natDegree<=301+8*m:=by
  rw[mt];apply natDegree_mul_le.trans
  apply Nat.add_le_add _ bound
  exact (natDegree_sub_le _ _).trans (max_le (by omega)
      (natDegree_mul_le.trans (by rw[s.dy];omega)))
 have m6:m<=6:=by
  change (a^64*l^2+b^64*l+c^64).natDegree<=269+8*m at nd
  change (d^64*l^2+f^64*l+g^64).natDegree<=301+8*m at td
  have r:64*m<=365+8*m:=by clear*-an bn cn dn fn gn nd td m;unfold m at *;omega
  omega
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have sd:=natDegree_mul (uAvo n k db w q) hn
 rw[eq_neg_of_add_eq_zero_left t,natDegree_neg] at sd
 have af:(d*p^2+f*p*e+g*e^2).natDegree<=560:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  .apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  .apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
  apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 unfold m at m6
 obtain ⟨za,zb⟩:=u5Z (a:=a) (b:=b) (c:=c) k j ad (by omega) (by omega) (by omega)
 refine ⟨za,zb,k,by omega,by omega,by omega,M,mn,?_,cap⟩
 simpa only[N,za,zb,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] using mx
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitSqueeze67
