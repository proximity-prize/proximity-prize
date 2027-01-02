import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
section UnitMinor67
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F]
def baf(a b c d f g:F[X]):F[X]:=(a*g-c*d)^2-(a*f-b*d)*(b*g-c*f)
lemma hU7{a b c d f g:F[X]}{m:ℕ}
 (h:a.natDegree<=m)(db:b.natDegree<=m)(j:c.natDegree<=m)
 (k:d.natDegree<=m)(l:f.natDegree<=m)(dg:g.natDegree<=m):
 (baf a b c d f g).natDegree<=4*m:=by
 have e {w x y z:F[X]}(dw:w.natDegree<=m)(dx:x.natDegree<=m)
   (dy:y.natDegree<=m)(dz:z.natDegree<=m):(w*x-y*z).natDegree<=m+m:=
  (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dw dx))
     (natDegree_mul_le.trans (Nat.add_le_add dy dz)))
 apply(natDegree_sub_le _ _).trans
 refine max_le ?_ (natDegree_mul_le.trans (le_trans (Nat.add_le_add (e h l db k)
    (e db dg j l)) (by omega)))
 rw[natDegree_pow]
 have:=e h dg j k
 omega
lemma hKH{a b c p e:F[X]}(j:IsCoprime e p)
 (o:246<=p.natDegree)(db:b.natDegree<=22)(n:c.natDegree<=22)
 (q:a≠0\/b≠0\/c≠0):a*p^2+b*p*e+c*e^2≠0:=by
 intro f
 have h (x:F[X])(dx:x.natDegree<=22)(w:p∣x):x=0:=by
  by_contra g
  have:=natDegree_le_of_dvd w g
  omega
 have m:c=0:=h _ n ((show IsCoprime p (e^2) from j.symm.pow_right).dvd_of_dvd_mul_right
   ⟨-(a*p+b*e),by linear_combination f⟩)
 rw[m,zero_mul,add_zero] at f
 have k:p≠0:=by intro z;rw[z,natDegree_zero] at o;omega
 have d:a*p+b*e=0:=by
  apply mul_left_cancel₀ k
  linear_combination f
 have l:b=0:=h _ db (j.symm.dvd_of_dvd_mul_right ⟨-a,by linear_combination d⟩)
 rw[l,zero_mul,add_zero] at d
 have r:=(mul_eq_zero.mp d).resolve_right k
 exact q.elim (· r) (fun u=>u.elim (· l) (· m))
lemma lvq{a b c d f g h p e:F[X]}(N:IsCoprime e p)(o:e≠0)
 (I:246<=p.natDegree)(dp:p.natDegree<=269)(de:e.natDegree<=269)(S:h.natDegree=512)
 (da:a.natDegree<=22)(db:b.natDegree<=22)(O:c.natDegree<=22)
 (dd:d.natDegree<=22)(df:f.natDegree<=22)(dg:g.natDegree<=22)
 (r:a≠0\/b≠0\/c≠0)
 (x:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0):
 baf a b c d f g≠0:=by
 let A:=a*p^2+b*p*e+c*e^2
 have j:A≠0:=hKH N I db O r
 have E:h≠0:=by intro z;rw[z,natDegree_zero] at S;omega
 have D {u v:F[X]}(dv:v.natDegree<512)(we:u*h+v=0):u=0:=by
  by_contra un
  have d:=natDegree_mul un E
  rw[eq_neg_of_add_eq_zero_left we,natDegree_neg] at d
  omega
 by_cases n:a=0
 ·have J:(d*p^2+f*p*e+g*e^2).natDegree<=560:=by
   apply(natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
   ·apply natDegree_mul_le.trans;apply(Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
   apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  have y:=natDegree_mul j E
  unfold A at y
  rw[eq_neg_of_add_eq_zero_left x,natDegree_neg] at y
  have B:b=0:=by
   by_contra M
   have pn:p≠0:=by intro z;rw[z,natDegree_zero] at I;omega
   rw[n,zero_mul,zero_add,show b*p*e+c*e^2=(b*p+c*e)*e by ring,
      natDegree_mul (left_ne_zero_of_mul (show (b*p+c*e)*e≠0 from by
       simpa only[A,n,zero_mul,zero_add,show b*p*e+c*e^2=(b*p+c*e)*e by ring] using j)) o] at y
   have d1:=natDegree_mul M pn
   have d2:(c*e).natDegree<=c.natDegree+e.natDegree:=natDegree_mul_le
   rw[natDegree_add_eq_left_of_natDegree_lt (by omega:(c*e).natDegree<(b*p).natDegree)] at y
   omega
  have G:c≠0:=(r.resolve_left (not_not.mpr n)).resolve_left (not_not.mpr B)
  have T:d≠0:=by
   intro U
   have m:(b*p+c*e)*h+(f*p+g*e)=0:=by
    apply mul_left_cancel₀ o
    rw[n,U] at x
    linear_combination x
   have V:(f*p+g*e).natDegree<512:=by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt<;>apply lt_of_le_of_lt natDegree_mul_le<;>omega
   have L:=D V m
   rw[B,zero_mul,zero_add] at L
   exact(mul_ne_zero G o) L
  simp[baf,n,B,G,T]
 have l:512<=(a*h+d).natDegree:=by
  have R:=natDegree_mul n E
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega:d.natDegree<(a*h).natDegree)]
  omega
 let P:=a*f-b*d
 let Q:=a*g-c*d
 have t:e*(P*p+Q*e)= -(a*h+d)*A:=by
  unfold P Q A
  linear_combination a*x
 intro zero
 have C:P^2*A=(P*p+Q*e)*(a*P*p+(b*P-a*Q)*e):=by
  unfold P Q A
  unfold baf at zero
  linear_combination a*e^2*zero
 have s:P≠0:=by
  intro z
  have q:Q^2=0:=by
   change Q^2-P*(b*g-c*f)=0 at zero
   simpa only[z,zero_mul,sub_zero] using zero
  have i:a*h+d≠0:=by intro w;rw[w,natDegree_zero] at l;omega
  have r:=mul_ne_zero (neg_ne_zero.mpr i) j
  rw[<-t,z,eq_zero_of_pow_eq_zero q,zero_mul,zero_mul,zero_add,mul_zero] at r
  exact r rfl
 let u:=a*P*p+(b*P-a*Q)*e
 have k:P^2*e= -(a*h+d)*u:=by
  apply mul_right_cancel₀ j
  change P^2*e*A= -(a*h+d)*u*A
  linear_combination e*C+u*t
 have H:P.natDegree<=44:=(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans
    (by omega)) (natDegree_mul_le.trans (by omega)))
 have K: -(a*h+d)*u≠0:=k ▸ mul_ne_zero (pow_ne_zero _ s) o
 have W:=natDegree_mul (left_ne_zero_of_mul K) (right_ne_zero_of_mul K)
 rw[<-k,natDegree_mul (pow_ne_zero _ s) o,natDegree_pow,natDegree_neg] at W
 omega
end
end ProximityPrize.SubmissionBinaryLower.DE.A67
end UnitMinor67
section UnitRise67
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open scoped Classical
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
variable {l y:F[X]}(s:Shape l y)
private lemma eB8{n r v:F[X]}(b:uok s v)
 (a:n.natDegree+8<=r.natDegree)
 (d:r.natDegree%64=8\/r.natDegree%64=40\/r.natDegree%64=48):
 n.natDegree+8<=(r+v).natDegree:=by
 have c:=b.Tj
 have e:r.natDegree≠v.natDegree:=by omega
 rw[aJ9 e]
 exact a.trans (le_max_left _ _)
private lemma mGa{n a b c v:F[X]}(w:uok s v)
 (q:n=a*s.t+b*l+c)(m:a≠0->a.natDegree+64<=n.natDegree)
 (db:b≠0->b.natDegree+64<=n.natDegree)(o:c.natDegree=n.natDegree)
 (h:Block c)(x:c≠0):n.natDegree+8<=(y*n+v).natDegree:=by
 have j:(a*s.t).natDegree+32<=n.natDegree\/a*s.t=0:=by
  by_cases z:a=0
  ·right;simp[z]
  left;have:=(show (a*s.t).natDegree<=a.natDegree+s.t.natDegree from natDegree_mul_le)
  have:=s.dt
  specialize m z
  omega
 have k:(b*l).natDegree+32<=n.natDegree\/b*l=0:=by
  by_cases z:b=0
  ·right;simp[z]
  left;have:=(show (b*l).natDegree<=b.natDegree+l.natDegree from natDegree_mul_le)
  have:=s.dl
  specialize db z
  omega
 have D:(y*(a*s.t+b*l)).natDegree<=n.natDegree:=by
  by_cases z:a*s.t=0/\b*l=0
  ·simp[z.1,z.2]
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add le_rfl (natDegree_add_le _ _)).trans
  rw[s.dy]
  rcases j with e|e<;>rcases k with f|f
  ·omega
  ·rw[f,natDegree_zero];omega
  ·rw[e,natDegree_zero];omega
  exact(z ⟨e,f⟩).elim
 have A:s.z≠0:=by intro z;have d:=s.dz;rw[z,natDegree_zero] at d;omega
 let r:=s.z*c+y*(a*s.t+b*l)
 have p:r.natDegree=n.natDegree+8:=by
  have d:(s.z*c).natDegree=n.natDegree+8:=by rw[natDegree_mul A x,s.dz,o,add_comm]
  exact(natDegree_add_eq_left_of_natDegree_lt (by omega)).trans d
 let u:=C s.δ*c*s.t+C s.γ*c*l+0
 have g:uok s u:=⟨_,_,_,h.sc _,h.sc _,⟨0,by simp⟩,rfl⟩
 rw[show y*n+v=r+(v+u) by unfold r u;rw[q];simp only[s.high];ring]
 have B:=h.deg
 exact eB8 s (w.plus g) p.ge (by omega)
private lemma l26{n a b c v:F[X]}(B:uok s v)
 (x:n=a*s.t+b*l+c)(H:a.natDegree<=b.natDegree)
 (I:c.natDegree<=b.natDegree)(db:n.natDegree=b.natDegree+32)
 (A:Block a)(f:Block b)(o:b≠0):
 n.natDegree+8<=(y*n+v).natDegree:=by
 let m:=C s.δ*b+C s.γ*a
 let r:=m*l*s.t+s.z*b*l
 let q:=(C s.δ*s.t+s.z)*a*s.t+y*c
 have u:s.z≠0:=by intro z;have d:=s.dz;rw[z,natDegree_zero] at d;omega
 have E:s.t≠0:=by intro z;have d:=s.dt;rw[z,natDegree_zero] at d;omega
 have h:l≠0:=by intro z;have d:=s.dl;rw[z,natDegree_zero] at d;omega
 have D:Block m:=(f.sc _).add (A.sc _)
 have G:=f.deg
 have j:n.natDegree+8<=r.natDegree/\(r.natDegree%64=40\/r.natDegree%64=48):=by
  have dz:(s.z*b*l).natDegree=b.natDegree+40:=by
   rw[natDegree_mul (mul_ne_zero u o) h,natDegree_mul u o,s.dz,s.dl];omega
  unfold r
  by_cases g:m=0
  ·rw[g,zero_mul,zero_mul,zero_add,dz];omega
  have K:(m*l*s.t).natDegree=m.natDegree+48:=by
   rw[natDegree_mul (mul_ne_zero g h) E,natDegree_mul g h,s.dl,s.dt]
  have:=D.deg
  rw[aJ9 (p:=m*l*s.t) (q:=s.z*b*l) (by omega)]
  omega
 have J:q.natDegree<=n.natDegree:=by
  have d:(C s.δ*s.t+s.z).natDegree<=16:=(natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans s.dt.le) (s.dz.trans_le (by decide)))
  refine(natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·apply natDegree_mul_le.trans
   apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
   rw[s.dt];omega
  apply natDegree_mul_le.trans
  rw[s.dy];omega
 have e:y*n+v=r+q+(v+C s.γ*b*l^2):=by unfold r m q;rw[x];simp only[s.high];ring
 rw[e]
 have w:=B.plus (hEy s (f.sc s.γ))
 have k:(r+q).natDegree=r.natDegree:=natDegree_add_eq_left_of_natDegree_lt (by omega)
 exact eB8 s w (by rw[k];exact j.1) (by rw[k];exact .inr j.2)
lemma gbd{n v:F[X]}(A:uok s n)(q:uok s v)(w:n≠0):
 n.natDegree+8<=(y*n+v).natDegree:=by
 obtain⟨a,b,c,ha,hb,hc,eq⟩:=A
 obtain⟨da,db,dc,dn⟩:=u4i s ha hb hc
 rw[<-eq] at da db dc dn
 have G:=ha.deg
 have I:=hb.deg
 have J:=hc.deg
 have B (h:n.natDegree%64=0):
   (a≠0->a.natDegree+64<=n.natDegree)/\(b≠0->b.natDegree+64<=n.natDegree):=by
  exact⟨fun C=>by specialize da C;omega,fun f=>by specialize db f;omega⟩
 have k (h:n.natDegree≠0):n.natDegree<=max (max (if a=0 then 0 else a.natDegree+16)
   (if b=0 then 0 else b.natDegree+32)) c.natDegree:=by
  rw[eq]
  apply(natDegree_add_le _ _).trans
  apply max_le_max _ le_rfl
  apply(natDegree_add_le _ _).trans
  apply max_le_max
  ·split
   ·rename_i p;simp[p]
   rw[<-s.dt];exact natDegree_mul_le
  split
  ·rename_i p;simp[p]
  rw[<-s.dl];exact natDegree_mul_le
 rcases dn with o|o|o
 ·obtain⟨ca,cb⟩:=B o
  have e:c.natDegree=n.natDegree/\c≠0:=by
   by_cases D:n.natDegree=0
   ·have l:a=0:=by by_contra r;specialize ca r;omega
    have x:b=0:=by by_contra r;specialize cb r;omega
    simp only[l,x,zero_mul,zero_add] at eq
    exact eq ▸ ⟨rfl,w⟩
   have u:=k D
   have g:(if a=0 then 0 else a.natDegree+16)<n.natDegree:=by
    split
    ·omega
    ·specialize ca (by assumption);omega
   have m:(if b=0 then 0 else b.natDegree+32)<n.natDegree:=by
    split
    ·omega
    ·specialize cb (by assumption);omega
   exact⟨by omega,by intro z;rw[z,natDegree_zero] at dc u;omega⟩
  exact mGa s q eq ca cb e.1 hc e.2
 ·have E:y≠0:=by intro z;have d:=s.dy;rw[z,natDegree_zero] at d;omega
  have d:n.natDegree+32=(y*n).natDegree:=by rw[natDegree_mul E w,s.dy,add_comm]
  exact eB8 s q (by omega) (by omega)
 have t:=k (by omega)
 have H:a.natDegree+16<n.natDegree:=by
  by_cases l:a=0
  ·rw[l,natDegree_zero];omega
  specialize da l;omega
 have f:b≠0:=by
  intro z
  rw[if_pos z] at t
  split at t<;>omega
 have j:n.natDegree=b.natDegree+32:=by
  rw[if_neg f] at t
  specialize db f
  split at t<;>omega
 exact l26 s q eq (by omega) (by omega) j ha hb f
end
end ProximityPrize.SubmissionBinaryLower.DE.A67
end UnitRise67
section UnitSqueeze67
section EarlierProof
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
def bil(a b c d f g:F[X]):Prop:=∀x:F,
 a.eval x=0->b.eval x=0->c.eval x=0->d.eval x=0->f.eval x=0->g.eval x=0->False
private lemma lg3{a b c d f g l:F[X]}{x:F}
 (u:(a^64*l^2+b^64*l+c^64).eval x=0)
 (v:(d^64*l^2+f^64*l+g^64).eval x=0):
 (baf a b c d f g).eval x=0:=by
 let t:=((frobeniusEquiv F 2).symm^[6]) (l.eval x)
 have m:t^64=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 6
 have e {A B C₀:F[X]}(h:(A^64*l^2+B^64*l+C₀^64).eval x=0):
   A.eval x*t^2+B.eval x*t+C₀.eval x=0:=by
  simp only[eval_add,eval_mul,eval_pow,<-m] at h
  apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
  linear_combination h
 have j:=e u
 have k:=e v
 let P:=a.eval x*f.eval x-b.eval x*d.eval x
 have left:a.eval x*g.eval x-c.eval x*d.eval x= -P*t:=by
  unfold P
  linear_combination a.eval x*k-d.eval x*j
 have right:b.eval x*g.eval x-c.eval x*f.eval x=P*t^2:=by
  unfold P
  linear_combination b.eval x*k-f.eval x*j
 simp only[baf,eval_sub,eval_mul,eval_pow]
 rw[left,right]
 unfold P;ring
lemma lXb[IsAlgClosed F]{a b c d f g l M:F[X]}{m:ℕ}
 (A:a.natDegree<=m)(db:b.natDegree<=m)(B:c.natDegree<=m)
 (D:d.natDegree<=m)(E:f.natDegree<=m)(dg:g.natDegree<=m)
 (p:baf a b c d f g≠0)(n:bil a b c d f g)
 (s:∀x:F,(derivative l).eval x≠0)
 (w:M≠0)(j:M∣a^64*l^2+b^64*l+c^64)(k:M∣d^64*l^2+f^64*l+g^64):
 (∀x:F,M.rootMultiplicity x<=2)/\M.natDegree<=8*m:=by
 classical
 have h (x:F):M.rootMultiplicity x<=2:=by
  by_contra! y
  have t:(Polynomial.X-C x)^3∣M:=(le_rootMultiplicity_iff w).mp (by omega)
  obtain⟨za,zb,zc⟩:=b1T (s x) (dvd_trans t j)
  obtain⟨zd,zf,zg⟩:=b1T (s x) (dvd_trans t k)
  exact n x za zb zc zd zf zg
 refine⟨h,?_⟩
 have q:M∣(baf a b c d f g)^2:=by
  apply(IsAlgClosed.splits _).dvd_of_roots_le_roots w
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero p p)]
  by_cases z:M.eval x=0
  ·have e {u:F[X]}(d:M∣u):u.eval x=0:=by
    obtain⟨r,rfl⟩:=d;rw[eval_mul,z,zero_mul]
   have v:=lg3 (e j) (e k)
   have G:=(rootMultiplicity_pos p).mpr (show (baf a b c d f g).IsRoot x from v)
   have:=h x
   omega
  rw[rootMultiplicity_eq_zero z];simp
 have o:=natDegree_le_of_dvd q (pow_ne_zero 2 p)
 rw[natDegree_pow] at o
 have:=hU7 A db B D E dg
 omega
end
end ProximityPrize.SubmissionBinaryLower.DE.A67
end EarlierProof
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
private lemma u5Z{p e a b c:F[X]}(o:246<=p.natDegree)(m:e≠0)
 (n:e.natDegree+8<=p.natDegree)(k:(a*p^2+b*p*e+c*e^2).natDegree<=48)
 (db:b.natDegree<=6)(s:c.natDegree<=6):a=0/\b=0:=by
 have f:p≠0:=by intro z;rw[z,natDegree_zero] at o;omega
 have r:(c*e^2).natDegree<=c.natDegree+2*e.natDegree:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow]
 have g:a=0:=by
  by_contra l
  have d:=natDegree_mul l (pow_ne_zero 2 f)
  rw[natDegree_pow] at d
  have j:(b*p*e).natDegree<=b.natDegree+p.natDegree+e.natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
  have q:(b*p*e+c*e^2).natDegree<(a*p^2).natDegree:=
    lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
  rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt q] at k
  omega
 refine⟨g,?_⟩
 by_contra h
 have j:=natDegree_mul (mul_ne_zero h f) m
 rw[natDegree_mul h f] at j
 rw[g,zero_mul,zero_add,natDegree_add_eq_left_of_natDegree_lt (by omega)] at k
 omega
lemma mHq[IsAlgClosed F]{p e h l y a b c d f g:F[X]}
 (s:Shape l y)(J:h.natDegree=512)(V:∀x:F,(derivative l).eval x≠0)
 (B:IsCoprime e p)(k:e≠0)(top:246<=max p.natDegree e.natDegree)
 (W:p.natDegree<=269)(I:e.natDegree<=269)
 (R:a.natDegree<=22)(db:b.natDegree<=22)(H:c.natDegree<=22)
 (S:d.natDegree<=22)(U:f.natDegree<=22)(dg:g.natDegree<=22)
 (G:a≠0\/b≠0\/c≠0)(t:bil a b c d f g)
 (q:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0)
 (j:p*(a^64*l^2+b^64*l+c^64)=e*(y*(a^64*l^2+b^64*l+c^64)+(d^64*l^2+f^64*l+g^64))):
 a=0/\b=0/\246<=p.natDegree/\d.natDegree<=6/\f.natDegree<=6/\g.natDegree<=6 /\
 ∃M:F[X],M≠0/\c^64=e*M /\ ∀x:F,M.rootMultiplicity x<=2:=by
 let N:=a^64*l^2+b^64*l+c^64
 let T:=d^64*l^2+f^64*l+g^64
 obtain⟨ns,an,bn,cn,eq⟩:=u5Y s a b c
 obtain⟨ts,dn,fn,gn,_⟩:=u5Y s d f g
 have E:N≠0:=by intro z;obtain⟨r,u,v⟩:=eq z;exact G.elim (· r) (fun h=>h.elim (· u) (· v))
 have n:N.natDegree+8<=(y*N+T).natDegree:=gbd s ns ts E
 have Q:y*N+T≠0:=by intro z;rw[z,natDegree_zero] at n;omega
 change p*N=e*(y*N+T) at j
 have pn:p≠0:=left_ne_zero_of_mul (show p*N≠0 from j.symm ▸ mul_ne_zero k Q)
 have D:=congrArg natDegree j
 rw[natDegree_mul pn E,natDegree_mul k Q] at D
 have C:e.natDegree+8<=p.natDegree:=by omega
 have A:246<=p.natDegree:=by omega
 have o:=lvq B k A W I J R db H S U dg G q
 have i:e∣N:=B.dvd_of_dvd_mul_left ⟨_,j⟩
 obtain⟨M,mx⟩:=i
 have K:M≠0:=by intro z;apply E;rw[mx,z,mul_zero]
 have L:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ k
  rw[mx] at j
  linear_combination -j
 let m:=max (max (max a.natDegree b.natDegree) c.natDegree)
    (max (max d.natDegree f.natDegree) g.natDegree)
 obtain⟨cap,bound⟩:=lXb (m:=m) (M:=M) (by unfold m;clear*-;omega)
    (by unfold m;clear*-;omega) (by unfold m;clear*-;omega) (by unfold m;clear*-;omega) (by unfold m;clear*-;omega)
    (by unfold m;clear*-;omega) o t V K ⟨e,by rw[mul_comm M];exact mx⟩
    ⟨p-y*e,by rw[mul_comm M];exact L⟩
 have O:N.natDegree<=269+8*m:=by rw[mx];exact natDegree_mul_le.trans (Nat.add_le_add I bound)
 have P:T.natDegree<=301+8*m:=by
  rw[L];apply natDegree_mul_le.trans
  apply Nat.add_le_add _ bound
  exact(natDegree_sub_le _ _).trans (max_le (by omega)
      (natDegree_mul_le.trans (by rw[s.dy];omega)))
 have m6:m<=6:=by
  change (a^64*l^2+b^64*l+c^64).natDegree<=269+8*m at O
  change (d^64*l^2+f^64*l+g^64).natDegree<=301+8*m at P
  have r:64*m<=365+8*m:=by clear*-an bn cn dn fn gn O P m;unfold m at *;omega
  omega
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at J;omega
 have sd:=natDegree_mul (hKH B A db H G) hn
 rw[eq_neg_of_add_eq_zero_left q,natDegree_neg] at sd
 have w:(d*p^2+f*p*e+g*e^2).natDegree<=560:=by
  apply(natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  ·apply natDegree_mul_le.trans;apply(Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
  apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 unfold m at m6
 obtain⟨za,zb⟩:=u5Z (a:=a) (b:=b) (c:=c) A k C (by omega) (by omega) (by omega)
 refine⟨za,zb,A,by omega,by omega,by omega,M,K,?_,cap⟩
 simpa only[N,za,zb,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] using mx
