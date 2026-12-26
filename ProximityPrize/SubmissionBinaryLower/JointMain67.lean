import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.JQuart65

set_option Elab.async false
section Batch68Squeeze67
set_option linter.all false

section UnitMinor67
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F]

def det67 (a b c d f g:F[X]):F[X]:=(a*g-c*d)^2-(a*f-b*d)*(b*g-c*f)

theorem detBound67 {a b c d f g:F[X]} {m:ℕ}
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dc:c.natDegree≤m)
 (dd:d.natDegree≤m) (df:f.natDegree≤m) (dg:g.natDegree≤m):
 (det67 a b c d f g).natDegree≤4*m:=by
 have pair {w x y z:F[X]} (dw:w.natDegree≤m) (dx:x.natDegree≤m)
   (dy:y.natDegree≤m) (dz:z.natDegree≤m):(w*x-y*z).natDegree≤m+m:=
  (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dw dx))
     (natDegree_mul_le.trans (Nat.add_le_add dy dz)))
 apply (natDegree_sub_le _ _).trans
 refine max_le ?_ (natDegree_mul_le.trans (le_trans (Nat.add_le_add (pair da df db dd)
    (pair db dg dc df)) (by omega)))
 rw[natDegree_pow]
 have:=pair da dg dc dd
 omega

theorem formLive67 {a b c p e:F[X]} (cp:IsCoprime e p)
 (hp:246≤p.natDegree) (db:b.natDegree≤22) (dc:c.natDegree≤22)
 (nz:a≠0∨b≠0∨c≠0):a*p^2+b*p*e+c*e^2≠0:=by
 intro eq
 have h (x:F[X]) (dx:x.natDegree≤22) (w:p∣x):x=0:=by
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

theorem detLive67 {a b c d f g h p e:F[X]} (cp:IsCoprime e p) (en:e≠0)
 (hp:246≤p.natDegree) (dp:p.natDegree≤269) (de:e.natDegree≤269) (dh:h.natDegree=512)
 (da:a.natDegree≤22) (db:b.natDegree≤22) (dc:c.natDegree≤22)
 (dd:d.natDegree≤22) (df:f.natDegree≤22) (dg:g.natDegree≤22)
 (nz:a≠0∨b≠0∨c≠0)
 (eq:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0):
 det67 a b c d f g≠0:=by
 let A:=a*p^2+b*p*e+c*e^2
 have live:A≠0:=formLive67 cp hp db dc nz
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have gap {u v:F[X]} (dv:v.natDegree<512) (we:u*h+v=0):u=0:=by
  by_contra un
  have d:=natDegree_mul un hn
  rw[eq_neg_of_add_eq_zero_left we,natDegree_neg] at d
  omega
 by_cases az:a=0
 ·have lowB:(d*p^2+f*p*e+g*e^2).natDegree≤560:=by
   apply (natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
   ·apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
   apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  have sz:=natDegree_mul live hn
  unfold A at sz
  rw[eq_neg_of_add_eq_zero_left eq,natDegree_neg] at sz
  have bz:b=0:=by
   by_contra bn
   have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
   rw[az,zero_mul,zero_add,show b*p*e+c*e^2=(b*p+c*e)*e by ring,
      natDegree_mul (left_ne_zero_of_mul (show (b*p+c*e)*e≠0 from by
       simpa only [A,az,zero_mul,zero_add,show b*p*e+c*e^2=(b*p+c*e)*e by ring] using live)) en] at sz
   have d1:=natDegree_mul bn pn
   have d2:(c*e).natDegree≤c.natDegree+e.natDegree:=natDegree_mul_le
   rw[natDegree_add_eq_left_of_natDegree_lt (by omega:(c*e).natDegree<(b*p).natDegree)] at sz
   omega
  have cn: c≠0:=(nz.resolve_left (not_not.mpr az)).resolve_left (not_not.mpr bz)
  have dn:d≠0:=by
   intro dz
   have short:(b*p+c*e)*h+(f*p+g*e)=0:=by
    apply mul_left_cancel₀ en
    rw[az,dz] at eq
    linear_combination eq
   have gv:(f*p+g*e).natDegree<512:=by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt <;> apply lt_of_le_of_lt natDegree_mul_le <;> omega
   have zw:=gap gv short
   rw[bz,zero_mul,zero_add] at zw
   exact (mul_ne_zero cn en) zw
  simp [det67,az,bz,cn,dn]
 have large:512≤(a*h+d).natDegree:=by
  have dg':=natDegree_mul az hn
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega:d.natDegree<(a*h).natDegree)]
  omega
 let P:=a*f-b*d
 let Q:=a*g-c*d
 have rel:e*(P*p+Q*e)= -(a*h+d)*A:=by
  unfold P Q A
  linear_combination a*eq
 intro zero
 have fac:P^2*A=(P*p+Q*e)*(a*P*p+(b*P-a*Q)*e):=by
  unfold P Q A
  unfold det67 at zero
  linear_combination a*e^2*zero
 have nzp:P≠0:=by
  intro z
  have q:Q^2=0:=by
   change Q^2-P*(b*g-c*f)=0 at zero
   simpa only [z,zero_mul,sub_zero] using zero
  have ne:a*h+d≠0:=by intro w;rw[w,natDegree_zero] at large;omega
  have nz:=mul_ne_zero (neg_ne_zero.mpr ne) live
  rw[←rel,z,eq_zero_of_pow_eq_zero q,zero_mul,zero_mul,zero_add,mul_zero] at nz
  exact nz rfl
 let u:=a*P*p+(b*P-a*Q)*e
 have link:P^2*e= -(a*h+d)*u:=by
  apply mul_right_cancel₀ live
  change P^2*e*A= -(a*h+d)*u*A
  linear_combination e*fac+u*rel
 have degp:P.natDegree≤44:=(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans
    (by omega)) (natDegree_mul_le.trans (by omega)))
 have mn: -(a*h+d)*u≠0:=link ▸ mul_ne_zero (pow_ne_zero _ nzp) en
 have md:=natDegree_mul (left_ne_zero_of_mul mn) (right_ne_zero_of_mul mn)
 rw[←link,natDegree_mul (pow_ne_zero _ nzp) en,natDegree_pow,natDegree_neg] at md
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end UnitMinor67

section UnitRise67
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open scoped Classical
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
variable {l y:F[X]} (s:Shape l y)

private theorem keep67 {n r v:F[X]} (hv:Blocks67 s v)
 (hi:n.natDegree+8≤r.natDegree)
 (mod:r.natDegree%64=8 ∨ r.natDegree%64=40 ∨ r.natDegree%64=48):
 n.natDegree+8≤(r+v).natDegree:=by
 have hv0:=hv.rest
 have ne:r.natDegree≠v.natDegree:=by omega
 rw[dom67 ne]
 exact hi.trans (le_max_left _ _)

private theorem smallTail67 {n a b c v:F[X]} (hv:Blocks67 s v)
 (eq:n=a*s.t+b*l+c) (da:a≠0→a.natDegree+64≤n.natDegree)
 (db:b≠0→b.natDegree+64≤n.natDegree) (dc:c.natDegree=n.natDegree)
 (hc:Block c) (nc:c≠0):n.natDegree+8≤(y*n+v).natDegree:=by
 have al:(a*s.t).natDegree+32≤n.natDegree ∨ a*s.t=0:=by
  by_cases z:a=0
  ·right;simp [z]
  left;have:=(show (a*s.t).natDegree≤a.natDegree+s.t.natDegree from natDegree_mul_le)
  have:=s.dt
  specialize da z
  omega
 have bl:(b*l).natDegree+32≤n.natDegree ∨ b*l=0:=by
  by_cases z:b=0
  ·right;simp [z]
  left;have:=(show (b*l).natDegree≤b.natDegree+l.natDegree from natDegree_mul_le)
  have:=s.dl
  specialize db z
  omega
 have nl:(y*(a*s.t+b*l)).natDegree≤n.natDegree:=by
  by_cases z:a*s.t=0∧b*l=0
  ·simp [z.1,z.2]
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add le_rfl (natDegree_add_le _ _)).trans
  rw[s.dy]
  rcases al with aa|aa <;> rcases bl with bb|bb
  ·omega
  ·rw[bb,natDegree_zero];omega
  ·rw[aa,natDegree_zero];omega
  exact (z ⟨aa,bb⟩).elim
 have zn:s.z≠0:=by intro z;have d:=s.dz;rw[z,natDegree_zero] at d;omega
 let r:=s.z*c+y*(a*s.t+b*l)
 have dr:r.natDegree=n.natDegree+8:=by
  have d:(s.z*c).natDegree=n.natDegree+8:=by rw[natDegree_mul zn nc,s.dz,dc,add_comm]
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans d
 let u:=C s.δ*c*s.t+C s.γ*c*l+0
 have cut:Blocks67 s u:=⟨_,_,_,hc.sc _,hc.sc _,⟨0,by simp⟩,rfl⟩
 rw[show y*n+v=r+(v+u) by unfold r u;rw[eq];simp only[s.high];ring]
 have cd:=hc.deg
 exact keep67 s (hv.plus cut) dr.ge (by omega)

private theorem middleTail67 {n a b c v:F[X]} (hv:Blocks67 s v)
 (eq:n=a*s.t+b*l+c) (da:a.natDegree≤b.natDegree)
 (dc:c.natDegree≤b.natDegree) (db:n.natDegree=b.natDegree+32)
 (ha:Block a) (hb:Block b) (nb:b≠0):
 n.natDegree+8≤(y*n+v).natDegree:=by
 let m:=C s.δ*b+C s.γ*a
 let r:=m*l*s.t+s.z*b*l
 let q:=(C s.δ*s.t+s.z)*a*s.t+y*c
 have nz:s.z≠0:=by intro z;have d:=s.dz;rw[z,natDegree_zero] at d;omega
 have nt:s.t≠0:=by intro z;have d:=s.dt;rw[z,natDegree_zero] at d;omega
 have nl:l≠0:=by intro z;have d:=s.dl;rw[z,natDegree_zero] at d;omega
 have mb:Block m:=(hb.sc _).add (ha.sc _)
 have b0:=hb.deg
 have dr:n.natDegree+8≤r.natDegree ∧ (r.natDegree%64=40 ∨ r.natDegree%64=48):=by
  have dz:(s.z*b*l).natDegree=b.natDegree+40:=by
   rw[natDegree_mul (mul_ne_zero nz nb) nl,natDegree_mul nz nb,s.dz,s.dl];omega
  unfold r
  by_cases mz:m=0
  ·rw[mz,zero_mul,zero_mul,zero_add,dz];omega
  have md:(m*l*s.t).natDegree=m.natDegree+48:=by
   rw[natDegree_mul (mul_ne_zero mz nl) nt,natDegree_mul mz nl,s.dl,s.dt]
  have:=mb.deg
  rw[dom67 (p:=m*l*s.t) (q:=s.z*b*l) (by omega)]
  omega
 have dq:q.natDegree≤n.natDegree:=by
  have d:(C s.δ*s.t+s.z).natDegree≤16:=(natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans s.dt.le) (s.dz.trans_le (by decide)))
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·apply natDegree_mul_le.trans
   apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
   rw[s.dt];omega
  apply natDegree_mul_le.trans
  rw[s.dy];omega
 have eq':y*n+v=r+q+(v+C s.γ*b*l^2):=by unfold r m q;rw[eq];simp only[s.high];ring
 rw[eq']
 have dv:=hv.plus (blocksSquare67 s (hb.sc s.γ))
 have hq:(r+q).natDegree=r.natDegree:=natDegree_add_eq_left_of_natDegree_lt (by omega)
 exact keep67 s dv (by rw[hq];exact dr.1) (by rw[hq];exact .inr dr.2)

theorem rise67 {n v:F[X]} (hn:Blocks67 s n) (hv:Blocks67 s v) (nn:n≠0):
 n.natDegree+8≤(y*n+v).natDegree:=by
 obtain ⟨a,b,c,ha,hb,hc,eq⟩:=hn
 obtain ⟨da,db,dc,dn⟩:=levels67 s ha hb hc
 rw[←eq] at da db dc dn
 have a0:=ha.deg
 have b0:=hb.deg
 have c0:=hc.deg
 have lt (h:n.natDegree%64=0) :
   (a≠0→a.natDegree+64≤n.natDegree) ∧ (b≠0→b.natDegree+64≤n.natDegree):=by
  exact ⟨fun na=>by specialize da na;omega,fun nb=>by specialize db nb;omega⟩
 have top (h:n.natDegree≠0):n.natDegree≤max (max (if a=0 then 0 else a.natDegree+16)
   (if b=0 then 0 else b.natDegree+32)) c.natDegree:=by
  rw[eq]
  apply (natDegree_add_le _ _).trans
  apply max_le_max _ le_rfl
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  ·split
   ·rename_i he; simp[he]
   rw[←s.dt];exact natDegree_mul_le
  split
  ·rename_i he; simp[he]
  rw[←s.dl];exact natDegree_mul_le
 rcases dn with dz|dz|dz
 ·obtain ⟨ca,cb⟩:=lt dz
  have both:c.natDegree=n.natDegree ∧ c≠0:=by
   by_cases sm:n.natDegree=0
   ·have az:a=0:=by by_contra nz;specialize ca nz;omega
    have bz:b=0:=by by_contra nz;specialize cb nz;omega
    simp only[az,bz,zero_mul,zero_add] at eq
    exact eq ▸ ⟨rfl,nn⟩
   have u:=top sm
   have outside:(if a=0 then 0 else a.natDegree+16)<n.natDegree:=by
    split
    ·omega
    ·specialize ca (by assumption);omega
   have inside:(if b=0 then 0 else b.natDegree+32)<n.natDegree:=by
    split
    ·omega
    ·specialize cb (by assumption);omega
   exact ⟨by omega,by intro z;rw[z,natDegree_zero] at dc u;omega⟩
  exact smallTail67 s hv eq ca cb both.1 hc both.2
 ·have yn:y≠0:=by intro z;have d:=s.dy;rw[z,natDegree_zero] at d;omega
  have d:n.natDegree+32=(y*n).natDegree:=by rw[natDegree_mul yn nn,s.dy,add_comm]
  exact keep67 s hv (by omega) (by omega)
 have t:=top (by omega)
 have aa:a.natDegree+16<n.natDegree:=by
  by_cases az:a=0
  ·rw[az,natDegree_zero];omega
  specialize da az;omega
 have nb:b≠0:=by
  intro z
  rw[if_pos z] at t
  split at t <;> omega
 have same:n.natDegree=b.natDegree+32:=by
  rw[if_neg nb] at t
  specialize db nb
  split at t <;> omega
 exact middleTail67 s hv eq (by omega) (by omega) same ha hb nb
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end UnitRise67

section UnitSqueeze67
section EarlierProof
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]

def Prim67 (a b c d f g:F[X]):Prop:=∀x:F,
 a.eval x=0→b.eval x=0→c.eval x=0→d.eval x=0→f.eval x=0→g.eval x=0→False

private theorem atRoot67 {a b c d f g l:F[X]} {x:F}
 (u:(a^64*l^2+b^64*l+c^64).eval x=0)
 (v:(d^64*l^2+f^64*l+g^64).eval x=0):
 (det67 a b c d f g).eval x=0:=by
 let t:=((frobeniusEquiv F 2).symm^[6]) (l.eval x)
 have dt:t^64=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 6
 have grab {A B C₀:F[X]} (h:(A^64*l^2+B^64*l+C₀^64).eval x=0):
    A.eval x*t^2+B.eval x*t+C₀.eval x=0:=by
  simp only [eval_add,eval_mul,eval_pow,←dt] at h
  apply eq_zero_of_pow_eq_zero (n:=2^6)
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
 simp only[det67,eval_sub,eval_mul,eval_pow]
 rw[left,right]
 unfold P;ring

theorem height67 [IsAlgClosed F] {a b c d f g l M:F[X]} {m:ℕ}
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dc:c.natDegree≤m)
 (dd:d.natDegree≤m) (df:f.natDegree≤m) (dg:g.natDegree≤m)
 (dn:det67 a b c d f g≠0) (prim:Prim67 a b c d f g)
 (dl:∀x:F,(derivative l).eval x≠0)
 (mn:M≠0) (inN:M∣a^64*l^2+b^64*l+c^64) (inT:M∣d^64*l^2+f^64*l+g^64):
 (∀x:F,M.rootMultiplicity x≤2) ∧ M.natDegree≤8*m:=by
 classical
 have cap (x:F):M.rootMultiplicity x≤2:=by
  by_contra! bad
  have dv:(Polynomial.X-C x)^3∣M:=(le_rootMultiplicity_iff mn).mp (by omega)
  obtain ⟨za,zb,zc⟩:=flat67 (dl x) (dvd_trans dv inN)
  obtain ⟨zd,zf,zg⟩:=flat67 (dl x) (dvd_trans dv inT)
  exact prim x za zb zc zd zf zg
 refine ⟨cap,?_⟩
 have sub:M∣(det67 a b c d f g)^2:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots mn
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero dn dn)]
  by_cases z:M.eval x=0
  ·have vanish {u:F[X]} (d:M∣u):u.eval x=0:=by
    obtain ⟨r,rfl⟩:=d;rw[eval_mul,z,zero_mul]
   have v:=atRoot67 (vanish inN) (vanish inT)
   have pd:=(rootMultiplicity_pos dn).mpr (show (det67 a b c d f g).IsRoot x from v)
   have:=cap x
   omega
  rw[rootMultiplicity_eq_zero z];simp
 have size:=natDegree_le_of_dvd sub (pow_ne_zero 2 dn)
 rw[natDegree_pow] at size
 have:=detBound67 da db dc dd df dg
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end EarlierProof

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]

private theorem small67 {p e a b c:F[X]} (hp:246≤p.natDegree) (en:e≠0)
 (gap:e.natDegree+8≤p.natDegree) (sz:(a*p^2+b*p*e+c*e^2).natDegree≤48)
 (db:b.natDegree≤6) (dc:c.natDegree≤6):a=0 ∧ b=0:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have cg:(c*e^2).natDegree≤c.natDegree+2*e.natDegree:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow]
 have az:a=0:=by
  by_contra an
  have atp:=natDegree_mul an (pow_ne_zero 2 pn)
  rw[natDegree_pow] at atp
  have bt:(b*p*e).natDegree≤b.natDegree+p.natDegree+e.natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
  have lt:(b*p*e+c*e^2).natDegree<(a*p^2).natDegree:=
    lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
  rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt lt] at sz
  omega
 refine ⟨az,?_⟩
 by_contra bn
 have bt:=natDegree_mul (mul_ne_zero bn pn) en
 rw[natDegree_mul bn pn] at bt
 rw[az,zero_mul,zero_add,natDegree_add_eq_left_of_natDegree_lt (by omega)] at sz
 omega

theorem squeeze67 [IsAlgClosed F] {p e h l y a b c d f g:F[X]}
 (s:Shape l y) (dh:h.natDegree=512) (dl:∀x:F,(derivative l).eval x≠0)
 (cp:IsCoprime e p) (en:e≠0) (top:246≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤269) (de:e.natDegree≤269)
 (da:a.natDegree≤22) (db:b.natDegree≤22) (dc:c.natDegree≤22)
 (dd:d.natDegree≤22) (df:f.natDegree≤22) (dg:g.natDegree≤22)
 (nz:a≠0∨b≠0∨c≠0) (prim:Prim67 a b c d f g)
 (low:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^64*l^2+b^64*l+c^64)=e*(y*(a^64*l^2+b^64*l+c^64)+(d^64*l^2+f^64*l+g^64))):
 a=0 ∧ b=0 ∧ 246≤p.natDegree ∧ d.natDegree≤6 ∧ f.natDegree≤6 ∧ g.natDegree≤6 ∧
 ∃M:F[X],M≠0 ∧ c^64=e*M ∧ ∀x:F,M.rootMultiplicity x≤2:=by
 let N:=a^64*l^2+b^64*l+c^64
 let T:=d^64*l^2+f^64*l+g^64
 obtain ⟨ns,an,bn,cn,eq⟩:=slices67 s a b c
 obtain ⟨ts,dn,fn,gn,_⟩:=slices67 s d f g
 have nn:N≠0:=by intro z;obtain ⟨r,u,v⟩:=eq z;exact nz.elim (· r) (fun h=>h.elim (· u) (· v))
 have grow:N.natDegree+8≤(y*N+T).natDegree:=rise67 s ns ts nn
 have wn:y*N+T≠0:=by intro z;rw[z,natDegree_zero] at grow;omega
 change p*N=e*(y*N+T) at high
 have pn:p≠0:=left_ne_zero_of_mul (show p*N≠0 from high.symm ▸ mul_ne_zero en wn)
 have hdp:=congrArg natDegree high
 rw[natDegree_mul pn nn,natDegree_mul en wn] at hdp
 have gap:e.natDegree+8≤p.natDegree:=by omega
 have hp:246≤p.natDegree:=by omega
 have live:=detLive67 cp en hp dp de dh da db dc dd df dg nz low
 have ed:e∣N:=cp.dvd_of_dvd_mul_left ⟨_,high⟩
 obtain ⟨M,mx⟩:=ed
 have mn:M≠0:=by intro z;apply nn;rw[mx,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[mx] at high
  linear_combination -high
 let m:=max (max (max a.natDegree b.natDegree) c.natDegree)
    (max (max d.natDegree f.natDegree) g.natDegree)
 obtain ⟨cap,bound⟩:=height67 (m:=m) (M:=M) (by unfold m;clear * -;omega)
    (by unfold m;clear * -;omega) (by unfold m;clear * -;omega) (by unfold m;clear * -;omega) (by unfold m;clear * -;omega)
    (by unfold m;clear * -;omega) live prim dl mn ⟨e,by rw[mul_comm M];exact mx⟩
    ⟨p-y*e,by rw[mul_comm M];exact mt⟩
 have nd:N.natDegree≤269+8*m:=by rw[mx];exact natDegree_mul_le.trans (Nat.add_le_add de bound)
 have td:T.natDegree≤301+8*m:=by
  rw[mt];apply natDegree_mul_le.trans
  apply Nat.add_le_add _ bound
  exact (natDegree_sub_le _ _).trans (max_le (by omega)
      (natDegree_mul_le.trans (by rw[s.dy];omega)))
 have m6:m≤6:=by
  change (a^64*l^2+b^64*l+c^64).natDegree≤269+8*m at nd
  change (d^64*l^2+f^64*l+g^64).natDegree≤301+8*m at td
  have r:64*m≤365+8*m:=by clear * - an bn cn dn fn gn nd td m;unfold m at *;omega
  omega
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have sd:=natDegree_mul (formLive67 cp hp db dc nz) hn
 rw[eq_neg_of_add_eq_zero_left low,natDegree_neg] at sd
 have boundB:(d*p^2+f*p*e+g*e^2).natDegree≤560:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  ·apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
  apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 unfold m at m6
 obtain ⟨za,zb⟩:=small67 (a:=a) (b:=b) (c:=c) hp en gap (by omega) (by omega) (by omega)
 refine ⟨za,zb,hp,by omega,by omega,by omega,M,mn,?_,cap⟩
 simpa only[N,za,zb,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] using mx
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end UnitSqueeze67
end Batch68Squeeze67

section Batch68NoSmall67
set_option linter.all false

set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field J65
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F)

private structure Tri where
 a : BF64
 b : BF64
 c : BF64
 deriving DecidableEq
private structure Row where
 a : BF64
 b : BF64
 c : BF64
 d : BF64
 e : BF64
 f : BF64
 g : BF64
 deriving DecidableEq
private def val3 (q:Tri) (x y:F):F:=η q.a+η q.b*x+η q.c*y
private def val7 (q:Row) (x y:F):F:=η q.a+η q.b*x+η q.c*y+
 η q.d*(x*x^64)+η q.e*(x*y^64+y*x^128)+η q.f*(y*y^128)+η q.g*(y*x^128)
private theorem squaring (x:BF64) (n:ℕ):BF64.powTwoPow x n=x^(2^n):=by
 induction n generalizing x with
 | zero=>simp [BF64.powTwoPow]
 | succ n ih=>
  rw[BF64.powTwoPow,ih,←_root_.sq,←pow_mul,pow_succ']
private theorem powSix (x:BF64):BF64.powTwoPow x 6=x^64:=squaring x 6
private theorem powSeven (x:BF64):BF64.powTwoPow x 7=x^128:=squaring x 7
private def step (n:BF64) (a b:Tri):Row:=
 ⟨n,BF64.powTwoPow a.a 6,BF64.powTwoPow b.a 7,BF64.powTwoPow a.b 6,BF64.powTwoPow a.c 6,BF64.powTwoPow b.c 7,BF64.powTwoPow b.b 7+BF64.powTwoPow a.c 6⟩
private def plus7 (p q:Row):Row:=
 ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.f+q.f,p.g+q.g⟩
private def sc7 (a:BF64) (q:Row):Row:=
 ⟨a*q.a,a*q.b,a*q.c,a*q.d,a*q.e,a*q.f,a*q.g⟩
private def basis (q:Tri) (d e f:BF64):Row:=⟨q.a,q.b,q.c,d,e,f,0⟩
private theorem add7 (p q:Row) (x y:F):
 val7 η (plus7 p q) x y=val7 η p x y+val7 η q x y:=by
 simp only[val7,plus7,map_add];ring
private theorem mul7 (a:BF64) (q:Row) (x y:F):
 val7 η (sc7 a q) x y=η a*val7 η q x y:=by
 simp only[val7,sc7,map_mul];ring
private theorem link (n:BF64) (a b:Tri) (x y:F):
 η n+x*(val3 η a x y)^64+y*(val3 η b x y)^128=val7 η (step n a b) x y:=by
 have pow6 (a:F) (b:F):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6
 have pow7 (a:F) (b:F):(a+b)^128=a^128+b^128:=add_pow_char_pow a b 2 7
 simp only[val3,val7,step,powSix,powSeven,pow6,pow7,mul_pow,map_add,map_pow]
 ring_nf
 simp [CharTwo.two_eq_zero]
private theorem first (n a b:BF64) (x y:F):
 η n+x*(η a)^64+y*(η b)^128=val3 η ⟨n,a^64,b^128⟩ x y:=by
 simp only[val3,map_pow];ring
private def nt (j:ℕ):BF64:=atIndex row21 j
private def early (j:ℕ):Tri:=
 ⟨nt j,if 6≤j then BF64.powTwoPow (nt (j-6)) 6 else 0,if 7≤j then BF64.powTwoPow (nt (j-7)) 7 else 0⟩
private def part (j:ℕ):Row:=step (nt j) (early (j-6)) (early (j-7))

private theorem low (U:F[X]) (i j:ℕ) (h:i<j):
 (U^(2^j)).coeff (2^i)=0:=by
 by_contra nz
 obtain ⟨k,e,_⟩:=support_pow U j _ nz
 have pos:k≠0:=by intro z;rw[z,zero_mul] at e;exact (pow_ne_zero i (by decide:(2:ℕ)≠0)) e
 have gt:2^i<2^j:=Nat.pow_lt_pow_right (by decide) h
 exact (not_le.mpr gt) (e.symm ▸ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero pos)))
private theorem coeffShift67 (U:F[X]) (i j:ℕ) (h:j≤ i):
 (U^(2^j)).coeff (2^i)=(U.coeff (2^(i-j)))^(2^j):=by
 have eq:2^i=2^(i-j)*2^j:=by rw[←pow_add,Nat.sub_add_cancel h]
 rw[eq,power]
private def atU (U:F[X]) (j:ℕ):F:=U.coeff (2^j)
private theorem rec67 (U:F[X]) (x y:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128) (j:ℕ):
 atU U j=η (nt j)+x*(if 6≤j then atU U (j-6) else 0)^64+
 y*(if 7≤j then atU U (j-7) else 0)^128:=by
 have obs:=congrArg (fun p:F[X]=>p.coeff (2^j)) eq
 simp only[coeff_add,coeff_C_mul,coeff_linear] at obs
 have sh (i:ℕ):(U^(2^i)).coeff (2^j)=(if i≤j then atU U (j-i) else 0)^(2^i):=by
  split
  ·exact coeffShift67 U j i (by assumption)
  rw[low U j i (by omega),zero_pow (by positivity)]
 have a:=sh 6
 have b:=sh 7
 norm_num only [Nat.reducePow] at a b
 rw[a,b] at obs
 unfold atU nt at *
 rw[obs]
 ring_nf
 simp [CharTwo.two_eq_zero]
private theorem initial67 (U:F[X]) (x y:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128) (j:ℕ) (hj:j≤11):
 atU U j=val3 η (early j) x y:=by
 have base (i:ℕ) (hi:i<6):atU U i=η (nt i):=by
  rw[rec67 η U x y eq i,ite_eq_right (by omega),ite_eq_right (by omega)]
  simp
 rw[rec67 η U x y eq j]
 simp only[early,powSix,powSeven]
 by_cases j6:6≤j
 ·rw[ite_eq_left j6,ite_eq_left j6,base _ (by omega)]
  by_cases j7:7≤j
  ·rw[ite_eq_left j7,ite_eq_left j7,base _ (by omega)]
   exact first η _ _ _ _ _
  rw[ite_eq_right j7,ite_eq_right j7]
  simp [val3,map_pow,mul_comm]
 rw[ite_eq_right j6,ite_eq_right j6,ite_eq_right (show ¬7≤j by omega),ite_eq_right (show ¬7≤j by omega)]
 simp[val3]
private theorem middle67 (U:F[X]) (x y:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128) (j:ℕ) (jl:12≤j) (jh:j≤17):
 atU U j=val7 η (part j) x y:=by
 rw[rec67 η U x y eq j,ite_eq_left (by omega),ite_eq_left (by omega),
    initial67 η U x y eq _ (by omega),initial67 η U x y eq _ (by omega),link]
 rfl
private def t0:Tri:=⟨(elt 8620866668711431908),(elt 11916834224063242944),(elt 3286089005457822784)⟩
private def rel0:Row:=basis t0 1 0 0
private theorem init0 (x y:F) (rows:∀j:ℕ,15≤j→j≤17→val7 η (part j) x y=0):
 val7 η rel0 x y=0:=by
 have ident:rel0=(plus7 (plus7 (sc7 (elt 3634751319665097230) (part 15)) (sc7 (elt 3457032982635224745) (part 16))) (sc7 (elt 15578997910338227190) (part 17))):=by decide +kernel
 rw[ident]
 simp only[add7,mul7,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t1:Tri:=⟨(elt 2002307087836827154),(elt 4567364386512829430),(elt 13763107994094687858)⟩
private def rel1:Row:=basis t1 0 1 0
private theorem init1 (x y:F) (rows:∀j:ℕ,15≤j→j≤17→val7 η (part j) x y=0):
 val7 η rel1 x y=0:=by
 have ident:rel1=(plus7 (plus7 (sc7 (elt 14756316103163810102) (part 15)) (sc7 (elt 14361349626804636320) (part 16))) (sc7 (elt 7121297420524664347) (part 17))):=by decide +kernel
 rw[ident]
 simp only[add7,mul7,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]
private def t2:Tri:=⟨(elt 7279346194736602230),(elt 6276536689604073365),(elt 10438326998816632659)⟩
private def rel2:Row:=basis t2 0 0 1
private theorem init2 (x y:F) (rows:∀j:ℕ,15≤j→j≤17→val7 η (part j) x y=0):
 val7 η rel2 x y=0:=by
 have ident:rel2=(plus7 (plus7 (sc7 (elt 14748034384381301719) (part 15)) (sc7 (elt 9201367707385978392) (part 16))) (sc7 (elt 10575200489331793640) (part 17))):=by decide +kernel
 rw[ident]
 simp only[add7,mul7,rows 15 (by decide) (by decide),rows 16 (by decide) (by decide),
  rows 17 (by decide) (by decide),mul_zero,add_zero]

private def reduce (q:Row):Row:=plus7 (plus7 (plus7 q (sc7 q.d rel0)) (sc7 q.e rel1)) (sc7 q.f rel2)
private theorem reduced (x y:F) (rows:∀j:ℕ,15≤j→j≤17→val7 η (part j) x y=0)
 (q:Row):val7 η (reduce q) x y=val7 η q x y:=by
 simp only[reduce,add7,mul7,init0 η x y rows,init1 η x y rows,init2 η x y rows,mul_zero,add_zero]
private def t11:Tri:=⟨(elt 92055202510182831),(elt 7825478973355827276),(elt 645572570188276247)⟩
private def t12:Tri:=⟨(elt 9151258879119567319),(elt 2112470306285754900),(elt 5718097662689068474)⟩
private def t13:Tri:=⟨(elt 16673674406434219953),(elt 13624337454534763883),(elt 7120132310840191637)⟩
private def t14:Tri:=⟨(elt 1469846569889792572),(elt 13109899475585273943),(elt 11272738919846544084)⟩
private def t15:Tri:=⟨0,0,0⟩

/-- The coefficients at indices 15 through 21 exclude an additive
composition with a right factor of degree below 32768. -/
theorem noSmall67 (U:F[X]) (x y:F)
 (eq:linear η row21=U+C x*U^64+C y*U^128) (bound:U.natDegree<32768):False:=by
 have high (j:ℕ) (lo:15≤j):atU U j=0:=by
  exact coeff_eq_zero_of_natDegree_lt (bound.trans_le (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo))
 have rows (j:ℕ) (lo:15≤j) (hi:j≤17):val7 η (part j) x y=0:=by
  rw[←middle67 η U x y eq j (by omega) hi,high j lo]
 have c11:atU U 11=val3 η t11 x y:=by
  rw[initial67 η U x y eq 11 (by decide),show early 11=t11 by decide +kernel]
 have c15:atU U 15=val3 η t15 x y:=by rw[high _ (by decide)];simp [t15,val3]
 have c12:atU U 12=val3 η t12 x y:=by
  rw[middle67 η U x y eq 12 (by decide) (by decide),←reduced η x y rows,
    show reduce (part 12)=basis t12 0 0 0 by decide +kernel]
  simp [basis,val3,val7]
 have c13:atU U 13=val3 η t13 x y:=by
  rw[middle67 η U x y eq 13 (by decide) (by decide),←reduced η x y rows,
    show reduce (part 13)=basis t13 0 0 0 by decide +kernel]
  simp [basis,val3,val7]
 have c14:atU U 14=val3 η t14 x y:=by
  rw[middle67 η U x y eq 14 (by decide) (by decide),←reduced η x y rows,
    show reduce (part 14)=basis t14 0 0 0 by decide +kernel]
  simp [basis,val3,val7]
 have r18:val7 η (reduce (step (nt 18) t12 t11)) x y=0:=by
  rw[reduced η x y rows,←link,←c12,←c11]
  have e:=rec67 η U x y eq 18
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have r19:val7 η (reduce (step (nt 19) t13 t12)) x y=0:=by
  rw[reduced η x y rows,←link,←c13,←c12]
  have e:=rec67 η U x y eq 19
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have r20:val7 η (reduce (step (nt 20) t14 t13)) x y=0:=by
  rw[reduced η x y rows,←link,←c14,←c13]
  have e:=rec67 η U x y eq 20
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have r21:val7 η (reduce (step (nt 21) t15 t14)) x y=0:=by
  rw[reduced η x y rows,←link,←c15,←c14]
  have e:=rec67 η U x y eq 21
  rw[high _ (by decide),ite_eq_left (by decide),ite_eq_left (by decide)] at e
  exact e.symm
 have cert:(plus7 (plus7 (plus7 (sc7 (elt 8968504643123027756) (reduce (step (nt 18) t12 t11))) (sc7 (elt 12283441206227589913) (reduce (step (nt 19) t13 t12)))) (sc7 (elt 2072923543973923946) (reduce (step (nt 20) t14 t13)))) (sc7 (elt 877730943227156053) (reduce (step (nt 21) t15 t14))))=⟨1,0,0,0,0,0,0⟩:=by decide +kernel
 have obs:=congrArg (fun r=>val7 η r x y) cert
 simp only[add7,mul7,r18,r19,r20,r21,mul_zero,add_zero] at obs
 simp [val7] at obs
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end Batch68NoSmall67

section Batch68Unit67
set_option linter.all false

section UnitThin67
section EarlierProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open B6444Field Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F)

def rowY:List BF64:=[elt 18433010755362860723,elt 8556972696170984457,elt 11821946058436123297,elt 9987272087023918810,elt 17238781532404800204,elt 17990884516848347489]
def rowH:List BF64:=[elt 2774053160146792314,elt 8031593149098091057,elt 1626954117443241611,elt 6945055332103790914,elt 9896383770254419902,elt 16930338137087454346,elt 9184863446473525817,elt 16213640378404798014,elt 18050574894283569328,elt 1]
def rowT:List BF64:=[elt 16819956056692186561,elt 9270484580301123792,elt 1863629968400869734,elt 15601605607791515073,elt 7342153488776947098]
def rowZ:List BF64:=[elt 17403365362646950789,elt 3027368343805186331,elt 5370330777261878818,elt 10950438356955336862]
private theorem splitH:highIndex4=plus rowY (B6444Field.shift 6 rowH):=by decide +kernel
private theorem splitL:B6444Field.sq lowIndex4=plus (plus rowT (B6444Field.scale (elt 10555525045555184428) lowIndex4)) (B6444Field.shift 6 [elt 3219054769039023589]):=by decide +kernel
private theorem splitY:rowY=plus (plus (B6444Field.scale (elt 9966186532851526947) lowIndex4) (B6444Field.scale (elt 13452271917889840253) rowT)) rowZ:=by decide +kernel

theorem high67:linear η highIndex4=linear η rowY+(linear η rowH)^64:=by
 unfold linear
 rw[splitH,lplus,lshift]
 rfl

theorem degH67:(linear η rowH).natDegree=512:=
 linear_degree η rowH 9 (by decide) (by decide +kernel)

def shape67:Shape (linear η lowIndex4) (linear η rowY) where
 t:=linear η rowT
 z:=linear η rowZ
 β:=η (elt 10555525045555184428)
 γ:=η (elt 9966186532851526947)
 δ:=η (elt 13452271917889840253)
 q:=(linear η [elt 3219054769039023589])^64
 dl:=linear_degree η lowIndex4 5 (by decide) (by decide +kernel)
 dy:=linear_degree η rowY 5 (by decide) (by decide +kernel)
 dt:=linear_degree η rowT 4 (by decide) (by decide +kernel)
 dz:=linear_degree η rowZ 3 (by decide) (by decide +kernel)
 dq:=⟨_,rfl⟩
 qd:=by rw[natDegree_pow];exact Nat.mul_le_mul_left 64 (linear_degree_le η _ 0 (by decide))
 low:=by
  unfold linear
  rw[←lsq,splitL,lplus,lplus,lscale,lshift]
  rfl
 high:=by
  unfold linear
  conv => lhs;rw[splitY,lplus,lplus,lscale,lscale]
  rfl

theorem derivLinear67 (xs:List BF64):derivative (linear η xs)=C (η (atIndex xs 0)):=by
 cases xs with
 | nil=>simp [linear,B6444Field.leval,atIndex]
 | cons a as=>
  rw[linear_cons,derivative_add,derivative_C_mul,derivative_X,derivative_expand]
  rw[CharP.cast_eq_zero (R:=F[X]) 2];simp [atIndex]

theorem derivLow67:∃ a:F,a≠0 ∧ derivative (linear η lowIndex4)=C a:=
 ⟨_, (map_ne_zero η).mpr (show atIndex lowIndex4 0≠0 from by decide +kernel),derivLinear67 η _⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end EarlierProof

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]

-- The possible degrees in [246,269] lie in three residue classes modulo 64.
private theorem first67 {d f g t h l y:F[X]} (s:Shape l y)
 (dh:h.natDegree=512) (lo:246≤t.natDegree) (hi:t.natDegree≤269)
 (dd:d.natDegree≤6) (df:f.natDegree≤6) (dg:g.natDegree≤6)
 (low:h=d*t^2+f*t+g) (high:t=y+(d^64*l^2+f^64*l+g^64)):
 d.natDegree=0 ∧ f.natDegree≤4 ∧ t.natDegree=256:=by
 let w:=d^64*l^2+f^64*l+g^64
 obtain ⟨hw,_,fw,_,_⟩:=slices67 s d f g
 have dw:w.natDegree=t.natDegree:=by
  have wy:w=t-y:=by unfold w;rw[high];ring
  apply le_antisymm
  ·rw[wy];exact (natDegree_sub_le _ _).trans (max_le le_rfl (s.dy.trans_le (by omega)))
  have m:t.natDegree≤max y.natDegree w.natDegree:=by
   rw[high];apply natDegree_add_le
  rw[s.dy] at m;omega
 have hr:=hw.rest
 change w.natDegree%64=0 ∨ w.natDegree%64=16 ∨ w.natDegree%64=32 at hr
 change 64*f.natDegree≤w.natDegree at fw
 have dt:t.natDegree=256:=by omega
 have tn:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 refine ⟨?_,by omega,dt⟩
 by_cases z:d=0
 ·simp[z]
 have big:=natDegree_mul z (pow_ne_zero 2 tn)
 rw[natDegree_pow] at big
 have small:(f*t).natDegree≤f.natDegree+t.natDegree:=natDegree_mul_le
 rw[low,add_assoc,natDegree_add_eq_left_of_natDegree_lt] at dh
 ·omega
 apply lt_of_le_of_lt (natDegree_add_le _ _);omega

private theorem second67 {d f g t h l y:F[X]} (dt:t.natDegree=256)
 (dh:(derivative h).natDegree=0) (dy:(derivative y).natDegree=0)
 (dn:derivative l≠0) (dl:(derivative l).natDegree=0)
 (dd:d.natDegree=0) (df:f.natDegree≤4) (dg:g.natDegree≤6)
 (low:h=d*t^2+f*t+g) (high:t=y+(d^64*l^2+f^64*l+g^64)):
 f.natDegree=0:=by
 have ds (x:F[X]):derivative (x^2)=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative x) x,CharTwo.add_self_eq_zero]
 have dd0:derivative d=0:=by
  obtain ⟨r,hr⟩:=natDegree_eq_zero.mp dd
  rw[←hr,derivative_C]
 have d1:derivative h=derivative f*t+f*derivative t+derivative g:=by
  rw[low]
  simp only[map_add,derivative_mul,ds,dd0,zero_mul,mul_zero,zero_add,add_zero]
 have d2:derivative t=derivative y+f^64*derivative l:=by
  conv => lhs;rw[high]
  simp only[map_add,derivative_mul,ds,dBlock67,zero_mul,mul_zero,zero_add,add_zero]
 by_contra nz
 have fn:f≠0:=by intro z;apply nz;rw[z,natDegree_zero]
 have td:(derivative t).natDegree=64*f.natDegree:=by
  have mul:=(natDegree_mul (pow_ne_zero 64 fn) dn)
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

theorem thin67 (η:BF64 →+* F) {d f g t:F[X]} (lo:246≤t.natDegree) (hi:t.natDegree≤269)
 (dd:d.natDegree≤6) (df:f.natDegree≤6) (dg:g.natDegree≤6)
 (low:linear η rowH=d*t^2+f*t+g)
 (high:t=linear η rowY+(d^64*(linear η lowIndex4)^2+f^64*linear η lowIndex4+g^64)):
 d.natDegree=0 ∧ f.natDegree=0:=by
 obtain ⟨dz,df',dt⟩:=first67 (shape67 η) (degH67 η) lo hi dd df dg low high
 obtain ⟨r,nr,dr⟩:=derivLow67 η
 exact ⟨dz,second67 dt (by rw[derivLinear67,natDegree_C]) (by rw[derivLinear67,natDegree_C])
    (by rw[dr];exact C_ne_zero.mpr nr) (by rw[dr,natDegree_C]) dz df' dg low high⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end UnitThin67

section UnitUnit67
section EarlierProof
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]

theorem plus64 (a b:F[X]):(a+b)^64=a^64+b^64:=add_pow_char_pow a b 2 6

private theorem join67 {d f g t h y l:F[X]}
 (low:h=d*t^2+f*t+g) (high:t=y+(d^64*l^2+f^64*l+g^64)):
 y+h^64=t+f^64*(l+t^64)+d^64*(l+t^64)^2:=by
 rw[low,plus64,plus64,mul_pow,mul_pow,CharTwo.add_sq]
 linear_combination (norm := (ring_nf;try simp [CharTwo.two_eq_zero])) -high

private theorem split21 (η:BF64 →+* F):
 linear η row21=linear η lowIndex4+(linear η highIndex4)^64:=by
 have j:row21=plus lowIndex4 (B6444Field.shift 6 highIndex4):=by decide +kernel
 unfold linear;rw[j,lplus,lshift];rfl

theorem compose67 (η:BF64 →+* F) {d f g t:F[X]} (lo:246≤t.natDegree) (hi:t.natDegree≤269)
 (dd:d.natDegree≤6) (df:f.natDegree≤6) (dg:g.natDegree≤6)
 (low:linear η rowH=d*t^2+f*t+g)
 (high:t=linear η rowY+(d^64*(linear η lowIndex4)^2+f^64*linear η lowIndex4+g^64)):False:=by
 obtain ⟨d0,f0⟩:=thin67 η lo hi dd df dg low high
 obtain ⟨u,ue⟩:=natDegree_eq_zero.mp d0
 obtain ⟨v,ve⟩:=natDegree_eq_zero.mp f0
 let l:=linear η lowIndex4
 let U:=l+t^64
 apply noSmall67 η U ((v^64)^64) ((u^64)^64)
 ·rw[split21,high67,join67 low high,←ue,←ve]
  change l+(t+(C v)^64*U+(C u)^64*U^2)^64=_
  rw[plus64,plus64,mul_pow,mul_pow,map_pow,map_pow,map_pow,map_pow]
  change _=l+t^64+_+_
  ring
 apply lt_of_le_of_lt (natDegree_add_le _ _)
 have dl:l.natDegree=32:=(shape67 η).dl
 rw[natDegree_pow,dl];omega

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end EarlierProof

set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]

private theorem constant67 [IsAlgClosed F] {e c M:F[X]}
 (mn:M≠0) (cn:c≠0) (en:e≠0) (de:e.natDegree≤21)
 (eq:c^64=e*M) (cap:∀x:F,M.rootMultiplicity x≤2):
 c.natDegree=0 ∧ e.natDegree=0:=by
 have cz:c.natDegree=0:=by
  by_contra nz
  have nd:c.degree≠0:=by intro d;apply nz;rw[natDegree,d];rfl
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_root c nd
  have dv:(Polynomial.X-C x)^64∣e*M:=eq ▸ pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hx) 64
  have m:=(le_rootMultiplicity_iff (mul_ne_zero en mn)).mpr dv
  rw[rootMultiplicity_mul (mul_ne_zero en mn)] at m
  have h:=cap x
  have t:e.rootMultiplicity x≤e.natDegree:=by
   classical
   rw[←count_roots]
   exact (Multiset.count_le_card _ _).trans (card_roots' _)
  omega
 have h:=congrArg natDegree eq
 rw[natDegree_pow,natDegree_mul en mn,cz] at h
 exact ⟨cz,by omega⟩

private theorem quo67 {c:F[X]} (cn:c≠0) (cz:c.natDegree=0) (u:F[X]):
 ∃v:F[X],u=c*v ∧ u.natDegree=v.natDegree:=by
 obtain ⟨x,hx⟩:=natDegree_eq_zero.mp cz
 have nx:x≠0:=by intro z;apply cn;rw[←hx,z,map_zero]
 exact ⟨C x⁻¹*u,by rw[←hx,←mul_assoc,←map_mul,mul_inv_cancel₀ nx,map_one,one_mul],
    (natDegree_C_mul (inv_ne_zero nx)).symm⟩

theorem unit67 [IsAlgClosed F] (η:BF64 →+* F) {c d f g p e M:F[X]}
 (mn:M≠0) (cn:c≠0) (en:e≠0) (de:e.natDegree≤21)
 (hp:246≤p.natDegree) (dp:p.natDegree≤269)
 (dd:d.natDegree≤6) (df:f.natDegree≤6) (dg:g.natDegree≤6)
 (eq:c^64=e*M) (cap:∀x:F,M.rootMultiplicity x≤2)
 (low:c*e^2*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*c^64=e*(linear η rowY*c^64+(d^64*(linear η lowIndex4)^2+f^64*linear η lowIndex4+g^64))):False:=by
 obtain ⟨cz,ez⟩:=constant67 mn cn en de eq cap
 obtain ⟨t,tp,td⟩:=quo67 en ez p
 obtain ⟨D,du,Dd⟩:=quo67 cn cz d
 obtain ⟨B,bu,Bd⟩:=quo67 cn cz f
 obtain ⟨G,gu,Gd⟩:=quo67 cn cz g
 apply compose67 (d:=D) (f:=B) (g:=G) (t:=t) η (by omega) (by omega)
    (by omega) (by omega) (by omega)
 ·apply mul_left_cancel₀ (mul_ne_zero cn (pow_ne_zero 2 en))
  rw[du,bu,gu,tp] at low
  rw[←CharTwo.neg_eq (D*t^2+B*t+G)]
  linear_combination low
 apply mul_left_cancel₀ (mul_ne_zero en (pow_ne_zero 64 cn))
 rw[du,bu,gu,tp,mul_pow,mul_pow,mul_pow] at high
 linear_combination high
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end UnitUnit67
end Batch68Unit67

section Batch68JointMain67
set_option linter.all false

section UnitMap67
section EarlierProof
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem lower67 {m:ℕ} {a:F[X]} {x:F} (u:a.eval x=0) (d:a.natDegree≤m):
 ∃r:F[X],a=(Polynomial.X-C x)*r ∧ r.natDegree≤m-1 ∧ (a≠0→0<m):=by
 obtain ⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u)
 refine ⟨r,e,?_⟩
 by_cases zr:r=0
 ·simp [zr] at e
  simp [zr,e]
 rw[e,natDegree_mul (X_sub_C_ne_zero x) zr,natDegree_X_sub_C] at d
 exact ⟨by omega,fun _=>by omega⟩

theorem primitive67 [IsAlgClosed F] [PerfectRing F 2] (η:BF64 →+* F)
 {e p a b c d f g:F[X]} {m:ℕ}
 (cp:IsCoprime e p) (en:e≠0) (top:246≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤269) (de:e.natDegree≤269) (dm:m≤22)
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dc:c.natDegree≤m)
 (dd:d.natDegree≤m) (df:f.natDegree≤m) (dg:g.natDegree≤m)
 (nz:a≠0∨b≠0∨(c≠0∧e.natDegree≤21))
 (low:(a*p^2+b*p*e+c*e^2)*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^64*(linear η lowIndex4)^2+b^64*linear η lowIndex4+c^64)=
  e*(linear η rowY*(a^64*(linear η lowIndex4)^2+b^64*linear η lowIndex4+c^64)+
  (d^64*(linear η lowIndex4)^2+f^64*linear η lowIndex4+g^64))):False:=by
 induction m using Nat.strong_induction_on generalizing a b c d f g with
 | ind m ih=>
  by_cases prim:Prim67 a b c d f g
  ·have dl:∀x:F,(derivative (linear η lowIndex4)).eval x≠0:=by
    obtain ⟨r,nr,eq⟩:=derivLow67 η
    intro x;rw[eq,eval_C];exact nr
   obtain ⟨za,zb,hp,dd',df',dg',M,mn,eq,cap⟩:=squeeze67 (shape67 η) (degH67 η) dl
     cp en top dp de (da.trans dm) (db.trans dm) (dc.trans dm) (dd.trans dm) (df.trans dm)
     (dg.trans dm) (nz.imp_right (fun h=> h.imp_right And.left)) prim low high
   obtain ⟨cn,es⟩:c≠0∧e.natDegree≤21:=by simpa only[za,zb,ne_eq,not_true_eq_false,false_or] using nz
   apply unit67 η mn cn en es hp dp dd' df' dg' eq cap
   ·simpa only[za,zb,zero_mul,zero_add] using low
   simpa only[za,zb,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] using high
  unfold Prim67 at prim
  push Not at prim
  obtain ⟨x,za,zb,zc,zd,zf,zg,_⟩:=prim
  obtain ⟨A,ea,ua,ha⟩:=lower67 za da
  obtain ⟨B,eb,ub,hb⟩:=lower67 zb db
  obtain ⟨C₀,ec,uc,hc⟩:=lower67 zc dc
  obtain ⟨D,ed,ud,_⟩:=lower67 zd dd
  obtain ⟨V,ef,uf,_⟩:=lower67 zf df
  obtain ⟨G,eg,ug,_⟩:=lower67 zg dg
  have pos:0<m:=nz.elim ha (fun h=>h.elim hb (fun t=>hc t.1))
  apply ih (m-1) (by omega) (by omega) ua ub uc ud uf ug
  ·rw[ea,eb,ec] at nz
   exact nz.imp right_ne_zero_of_mul (fun h=>h.imp right_ne_zero_of_mul (fun t=>⟨right_ne_zero_of_mul t.1,t.2⟩))
  ·apply mul_left_cancel₀ (X_sub_C_ne_zero x)
   rw[ea,eb,ec,ed,ef,eg] at low
   linear_combination low
  apply mul_left_cancel₀ (pow_ne_zero 64 (X_sub_C_ne_zero x))
  rw[ea,eb,ec,ed,ef,eg] at high
  simp only[mul_pow] at high
  linear_combination high
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end EarlierProof

set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

theorem reject67 (η:BF64 →+* F)
 {e p a b c d f g:F[X]}
 (cp:IsCoprime e p) (en:e≠0) (top:246≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤269) (de:e.natDegree≤269)
 (da:a.natDegree≤22) (db:b.natDegree≤22) (dc:c.natDegree≤22)
 (dd:d.natDegree≤22) (df:f.natDegree≤22) (dg:g.natDegree≤22)
 (nz:a≠0∨b≠0∨(c≠0∧e.natDegree≤21))
 (low:(a*p^2+b*p*e+c*e^2)*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^64*(linear η lowIndex4)^2+b^64*linear η lowIndex4+c^64)=
  e*(linear η rowY*(a^64*(linear η lowIndex4)^2+b^64*linear η lowIndex4+c^64)+
  (d^64*(linear η lowIndex4)^2+f^64*linear η lowIndex4+g^64))):False:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 let φ:F[X]→+*L[X]:=mapRingHom σ
 have nn {a:F[X]} (n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n
 have hd (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have hl (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[leval_map]
  have cm:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[cm];simp[φ]
 apply primitive67 (m:=22) (a:=φ a) (b:=φ b) (c:=φ c) (d:=φ d) (f:=φ f) (g:=φ g)
   (σ.comp η) (cp.map φ) (nn en) (by rwa[hd,hd]) (by rwa[hd]) (by rwa[hd])
   le_rfl (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd])
 ·rw[hd]
  exact nz.imp nn (fun h=>h.imp nn (fun t=>⟨nn t.1,t.2⟩))
 ·simpa only[map_add,map_mul,map_pow,map_zero,hl] using congrArg φ low
 simpa only[map_add,map_mul,map_pow,hl] using congrArg φ high
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end UnitMap67

section UnitProject67
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem lift67 {x y a r:F[X]} (cp:IsCoprime y x)
 (dy:3200<y.natDegree) (da:a.natDegree≤3200) (k:ℕ) (e:a*x^k+r*y=0):
 a=0∧r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(cp.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans da)
 have ny:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact ⟨z,(mul_eq_zero.mp e).resolve_right ny⟩

private theorem clear67 {a b c d f x y:F[X]} (cp:IsCoprime y x)
 (dy:3200<y.natDegree)
 (da:a.natDegree≤3200) (db:b.natDegree≤3200) (dc:c.natDegree≤3200)
 (dd:d.natDegree≤3200) (df:f.natDegree≤3200)
 (eq:a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4=0):
 a=0∧b=0∧c=0∧d=0∧f=0:=by
 obtain ⟨za,z⟩:=lift67 (r:=b*x^3+c*x^2*y+d*x*y^2+f*y^3) cp dy da 4 (by linear_combination eq)
 obtain ⟨zb,z⟩:=lift67 (r:=c*x^2+d*x*y+f*y^2) cp dy db 3 (by linear_combination z)
 obtain ⟨zc,z⟩:=lift67 (r:=d*x+f*y) cp dy dc 2 (by linear_combination z)
 obtain ⟨zd,zf⟩:=lift67 (r:=f) cp dy dd 1 (by linear_combination z)
 exact ⟨za,zb,zc,zd,zf⟩

theorem specialize67 {A B C₀ D E G a b c d f g x y:F[X]} (cp:IsCoprime y x)
 (top:3200<max x.natDegree y.natDegree)
 (dA:A.natDegree≤1600)
 (dB:B.natDegree≤1600)
 (dC₀:C₀.natDegree≤1600)
 (dD:D.natDegree≤1600)
 (dE:E.natDegree≤1600)
 (dG:G.natDegree≤1600)
 (da:a.natDegree≤1600)
 (db:b.natDegree≤1600)
 (dc:c.natDegree≤1600)
 (dd:d.natDegree≤1600)
 (df:f.natDegree≤1600)
 (dg:g.natDegree≤1600)
 (eq:form65 A B C₀ x y*form65 d f g x y=form65 D E G x y*form65 a b c x y) (l:F[X]):
 form65 A B C₀ l 1*form65 d f g l 1=form65 D E G l 1*form65 a b c l 1:=by
 unfold form65 at *
 let q0:=(A*d)-(D*a)
 have h0:q0.natDegree≤3200:=by
  unfold q0
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dA dd))
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dD da))
 let q1:=(A*f+B*d)-(D*b+E*a)
 have h1:q1.natDegree≤3200:=by
  unfold q1
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA df)) (natDegree_mul_le.trans (Nat.add_le_add dB dd))))
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD db)) (natDegree_mul_le.trans (Nat.add_le_add dE da))))
 let q2:=(A*g+B*f+C₀*d)-(D*c+E*b+G*a)
 have h2:q2.natDegree≤3200:=by
  unfold q2
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA dg)) (natDegree_mul_le.trans (Nat.add_le_add dB df)))) (natDegree_mul_le.trans (Nat.add_le_add dC₀ dd))))
  ·exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD dc)) (natDegree_mul_le.trans (Nat.add_le_add dE db)))) (natDegree_mul_le.trans (Nat.add_le_add dG da))))
 let q3:=(B*g+C₀*f)-(E*c+G*b)
 have h3:q3.natDegree≤3200:=by
  unfold q3
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB dg)) (natDegree_mul_le.trans (Nat.add_le_add dC₀ df))))
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dE dc)) (natDegree_mul_le.trans (Nat.add_le_add dG db))))
 let q4:=(C₀*g)-(G*c)
 have h4:q4.natDegree≤3200:=by
  unfold q4
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dC₀ dg))
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dG dc))
 have z:q0=0∧q1=0∧q2=0∧q3=0∧q4=0:=by
  rcases lt_max_iff.mp top with u|u
  ·obtain ⟨z4,z3,z2,z1,z0⟩:=clear67 cp.symm u h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4
    linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4⟩
  apply clear67 cp u h0 h1 h2 h3 h4
  unfold q0 q1 q2 q3 q4
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4⟩:=z
 unfold q0 at z0
 unfold q1 at z1
 unfold q2 at z2
 unfold q3 at z3
 unfold q4 at z4
 linear_combination l^4*z0+l^3*z1+l^2*z2+l*z3+z4
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end EarlierProof

set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open B6407SeedResidue
private theorem filterMul (i:ℕ) (p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^64).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=support_pow q 6 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%64=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^64).coeff v=0
 ·rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=support_pow q 6 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%64≠i by omega),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%64=i
  ·have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c
   have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6
   refine ⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,←C_mul_X_pow_eq_monomial,mul_pow,←map_pow,d,←pow_mul,mul_left_comm,←pow_add,
    show i+n/64*64=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64∧64*q.natDegree≤p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have bound:(residue 64 i p).natDegree≤p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega

private theorem project {A B C₀ a b c:F[X]} {i:ℕ} (p e:F[X])
 (ea:residue 64 i A=Polynomial.X^i*a^64)
 (eb:residue 64 i B=Polynomial.X^i*b^64)
 (ec:residue 64 i C₀=Polynomial.X^i*c^64):
 residue 64 i (form65 A B C₀ (p^64) (e^64))=Polynomial.X^i*(form65 a b c p e)^64:=by
 unfold form65
 rw[residue_add,residue_add,←pow_mul,←pow_mul, show (64*2:ℕ)=2*64 by decide,
   pow_mul,pow_mul,filterMul,filterMul,filterMul,filterMul,ea,eb,ec]
 rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring

private theorem raise67 (a b c p e:F[X]):
 (form65 a b c p e)^64=form65 (a^64) (b^64) (c^64) (p^64) (e^64):=by
 unfold form65
 rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring

private theorem choose65 {A B:F[X]} (nz:A≠0∨B≠0):
 ∃ i:ℕ,residue 64 i A≠0∨residue 64 i B≠0:=by
 have aux (x:F[X]) (nx:x≠0):residue 64 (x.natDegree%64) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases nz with h|h
 ·exact ⟨_,Or.inl (aux _ h)⟩
 exact ⟨_,Or.inr (aux _ h)⟩

theorem minor67 [PerfectRing F 2] (η:BF64 →+* F)
 {A B C₀ D E G p e:F[X]}
 (dA:A.natDegree≤1409) (dB:B.natDegree≤1409) (dC:C₀.natDegree≤1409)
 (dD:D.natDegree≤1409) (dE:E.natDegree≤1409) (dG:G.natDegree≤1441)
 (nz:A≠0∨B≠0∨(C₀≠0∧e.natDegree≤21)) (dp:p.natDegree≤269) (de67:e.natDegree≤269) (large:246≤max p.natDegree e.natDegree)
 (en:e≠0) (cp:IsCoprime (e^64) (p^64))
 (top:3200<max (p^64).natDegree (e^64).natDegree)
 (live:form65 A B C₀ (linear η lowIndex4) 1≠0)
 (eq:form65 A B C₀ (p^64) (e^64)*(linear η rowH)^64+form65 D E G (p^64) (e^64)=0)
 (mix:p*form65 A B C₀ (linear η lowIndex4) 1=
  e*((linear η rowY)*form65 A B C₀ (linear η lowIndex4) 1+form65 D E G (linear η lowIndex4) 1)):False:=by
 obtain ⟨i,hi⟩:∃i:ℕ,residue 64 i A≠0 ∨ residue 64 i B≠0 ∨ (residue 64 i C₀≠0∧e.natDegree≤21):=by
  rcases nz with a|b|⟨c,de⟩
  ·obtain ⟨i,h⟩:=choose65 (B:=B) (.inl a)
   exact ⟨i,h.imp_right Or.inl⟩
  ·obtain ⟨i,h⟩:=choose65 (A:=A) (.inr b)
   exact ⟨i,h.imp_right Or.inl⟩
  obtain ⟨i,h⟩:=choose65 (A:=C₀) (B:=C₀) (.inl c)
  exact ⟨i,h.elim (fun t=>.inr (.inr ⟨t,de⟩)) (fun t=>.inr (.inr ⟨t,de⟩))⟩
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨c,ec,dc⟩:=root i C₀
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨f,ef,df⟩:=root i E
 obtain ⟨g,eg,dg⟩:=root i G
 let h:=linear η rowH
 let y:=linear η rowY
 let l:=linear η lowIndex4
 have low:form65 a b c p e*h+form65 d f g p e=0:=by
  have q:=congrArg (residue 64 i) eq
  have rz:residue 64 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb ec,project _ _ ed ef eg,rz,mul_assoc,←mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have up:=congrArg (fun z:F[X]=>z^(2^6)) low
 rw[add_pow_char_pow _ _ 2,mul_pow,zero_pow (by decide:(2^6:ℕ)≠0),show (2^6:ℕ)=64 by decide,
     raise67,raise67] at up
 let N:=form65 (a^64) (b^64) (c^64) l 1
 let T:=form65 (d^64) (f^64) (g^64) l 1
 have rel:form65 A B C₀ l 1*T=form65 D E G l 1*N:=by
  apply specialize67 cp top (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change form65 A B C₀ (p^64) (e^64)*h^64+form65 D E G (p^64) (e^64)=0 at eq
  linear_combination form65 A B C₀ (p^64) (e^64)*up-form65 (a^64) (b^64) (c^64) (p^64) (e^64)*eq
 have link:p*N=e*(y*N+T):=by
  change p*form65 A B C₀ l 1=e*(y*form65 A B C₀ l 1+form65 D E G l 1) at mix
  apply mul_left_cancel₀ live
  change form65 A B C₀ l 1*_=form65 A B C₀ l 1*_
  linear_combination N*mix-e*rel
 have nn:a≠0∨b≠0∨(c≠0∧e.natDegree≤21):=by
  rcases hi with u|v|⟨w,sm⟩
  ·exact .inl (by intro zz;apply u;simp [ea,zz])
  ·exact .inr (.inl (by intro zz;apply v;simp [eb,zz]))
  exact .inr (.inr ⟨by intro zz;apply w;simp[ec,zz],sm⟩)
 have small:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp cp
 apply reject67 (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) (g:=g) η small en large dp de67
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) nn low
 simpa only[N,T,form65,mul_one,one_pow] using link
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end UnitProject67

section UnitLayer67
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem gap67 {h x y:F[X]} (dh:h.natDegree=32768) (dy:y.natDegree≤19000)
 (eq:h*x+y=0):x=0∧y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩

private theorem pair67 {a b u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:1345<u.natDegree) (db:b.natDegree≤1345) (e:a*u+b*v=0):a=0∧b=0:=by
 have dv:u∣b:=cp.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr du) ((natDegree_le_of_dvd dv bn).trans db)
 rw[z,zero_mul,add_zero] at e
 exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩

private theorem translate67 {A B C₀ D E G p e u:F[X]} [PerfectRing F 2] (η:BF64 →+* F)
 (en:e≠0) (cp:IsCoprime (e^64) (p^64))
 (top:3200<max (p^64).natDegree (e^64).natDegree)
 (eu:u=linear η lowIndex4*e^64+p^64)
 (dA:A.natDegree≤1345) (dB:B.natDegree≤1345) (dC:C₀.natDegree≤1345)
 (dD:D.natDegree≤1345) (dE:E.natDegree≤1345) (dG:G.natDegree≤1345)
 (nz:A≠0∨B≠0∨(C₀≠0∧e.natDegree≤21)) (dp:p.natDegree≤269) (de67:e.natDegree≤269) (large:246≤max p.natDegree e.natDegree) (cn:C₀≠0)
 (eq:linear η highIndex4*form65 A B C₀ u (e^64)+form65 D E G u (e^64)=0)
 (mix:p*C₀=e*G):False:=by
 let y:=linear η rowY
 let h:=linear η rowH
 let l:=linear η lowIndex4
 have dy:y.natDegree≤32:=linear_degree_le η rowY 5 (by decide)
 have dl:l.natDegree≤32:=linear_degree_le η lowIndex4 5 (by decide)
 let V:=A*l^2+B*l+C₀
 let W:=D*l^2+E*l+G
 have bound (a b c:F[X]) (da:a.natDegree≤1345) (db:b.natDegree≤1345) (dc:c.natDegree≤1345):
    (a*l^2+b*l+c).natDegree≤1409:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have dv:V.natDegree≤1409:=bound A B C₀ dA dB dC
 have dw:W.natDegree≤1409:=bound D E G dD dE dG
 have dd:(D+A*y).natDegree≤1409:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have de:(E+B*y).natDegree≤1409:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have dg:(W+V*y).natDegree≤1441:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have ident:form65 A B V l 1=C₀:=by
  unfold form65 V
  ring_nf
  simp [CharTwo.two_eq_zero]
 apply minor67 η (by exact dA.trans (by decide)) (by exact dB.trans (by decide))
  dv dd de dg (by by_cases za:A=0 <;> by_cases zb:B=0 <;> simp [V,za,zb] at nz ⊢ <;> tauto) dp de67 large en cp top
 ·exact ident.symm ▸ cn
 ·rw[high67 η] at eq
  change (y+h^64)*form65 A B C₀ u (e^64)+form65 D E G u (e^64)=0 at eq
  change u=l*e^64+p^64 at eu
  rw[eu] at eq
  change form65 A B V (p^64) (e^64)*h^64+form65 (D+A*y) (E+B*y) (W+V*y) (p^64) (e^64)=0
  unfold form65 at *
  rw[CharTwo.add_sq] at eq
  unfold W V
  linear_combination eq
 ·change p*form65 A B V l 1=e*(y*form65 A B V l 1+form65 (D+A*y) (E+B*y) (W+V*y) l 1)
  rw[ident]
  unfold form65 V W
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) mix

theorem conic67 [PerfectRing F 2] (η:BF64 →+* F) {S:Source F} {p A B C₀ D E G:F[X]}
 (f:Frame S 64 32768 (linear η highIndex4) (linear η lowIndex4) p)
 (lo:15776≤S.U.natDegree) (hi:S.U.natDegree≤17216)
 (dA:A.natDegree≤1345) (dB:B.natDegree≤1345) (dC:C₀.natDegree≤1345)
 (dD:D.natDegree≤1345) (dE:E.natDegree≤1345) (dG:G.natDegree≤1345)
 (eq:linear η highIndex4*form65 A B C₀ S.U (S.e^S.ℓ)+form65 D E G S.U (S.e^S.ℓ)=0)
 (mix:p*C₀=S.e*G):
 A=0∧B=0∧C₀=0∧D=0∧E=0∧G=0:=by
 let h:=linear η highIndex4
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=64*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 have dh:h.natDegree=32768:=linear_degree η highIndex4 15 (by decide) (by decide +kernel)
 change h*form65 A B C₀ u v+form65 D E G u v=0 at eq
 by_cases z:C₀=0
 ·have zg:G=0:=by rw[z,mul_zero] at mix;exact (mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:h*(A*u+B*v)+(D*u+E*v)=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold form65 at eq
   rw[z,zg] at eq
   linear_combination eq
  have cap:(D*u+E*v).natDegree≤19000:=by
   apply (natDegree_add_le _ _).trans
   apply max_le <;> apply natDegree_mul_le.trans <;> unfold u at * <;> omega
  obtain ⟨wa,wd⟩:=gap67 dh cap rel
  obtain ⟨za,zb⟩:=pair67 f.un f.redU (by omega) dB wa
  obtain ⟨zd,ze⟩:=pair67 f.un f.redU (by omega) dE wd
  exact ⟨za,zb,z,zd,ze,zg⟩
 have nz:A≠0∨B≠0∨(C₀≠0∧S.e.natDegree≤21):=by
  by_cases sm:S.e.natDegree≤21
  ·exact .inr (.inr ⟨z,sm⟩)
  suffices A≠0∨B≠0 from by tauto
  by_contra! nz
  unfold form65 at eq
  rw[nz.1,nz.2] at eq
  have rel:D*u^2+((h*C₀+G)*v+E*u)*v=0:=by linear_combination eq
  have cut:1345<v.natDegree:=by omega
  obtain ⟨w,zd⟩:=pair67 vn f.redU.symm.pow_right cut dD
   (show ((h*C₀+G)*v+E*u)*v+D*u^2=0 by rw[add_comm];exact rel)
  obtain ⟨r,_⟩:=pair67 vn f.redU.symm cut dE w
  exact z (gap67 dh (dG.trans (by decide)) r).1
 exfalso
 have cp:IsCoprime (S.e^64) (p^64):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:3200<max (p^64).natDegree (S.e^64).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply translate67 (u:=S.U) η f.en cp top (by simpa only[f.len] using f.eu)
  dA dB dC dD dE dG nz (by omega) (by omega) (by omega) z _ mix
 unfold v at eq
 rwa[f.len] at eq
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
end EarlierProof

set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}


open B6444Field J65 A67
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK highIndex4
local notation "loK" => linear ηK lowIndex4
private theorem vanish67 (f:Frame S 64 32768 hiK loK p)
 (lo:15776≤S.U.natDegree) (hi:S.U.natDegree≤17216)
 (cc:max S.e.natDegree p.natDegree≤269)
 {B:ℕ} (cheap:269+1345≤B) (no:¬Witness S B)
 (w:Fin 3→Bool→K[X]) (dw:∀j i,(w j i).natDegree≤1345)
 (eq:(∑j:Fin 3,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(2-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 3,(w j true+hiK*w j false)*v^j.val*S.U^(2-j.val))=0 at eq
 rw[Fin.sum_univ_three] at eq
 change (w 0 true+hiK*w 0 false)*v^0*S.U^2+
  (w 1 true+hiK*w 1 false)*v^1*S.U^1+(w 2 true+hiK*w 2 false)*v^2*S.U^0=0 at eq
 have div:S.U∣w 2 true+hiK*w 2 false:=by
  apply (f.redU.pow_right (n:=2)).dvd_of_dvd_mul_right
  refine ⟨-((w 0 true+hiK*w 0 false)*S.U+(w 1 true+hiK*w 1 false)*v),?_⟩
  change _*v^2=_
  linear_combination eq
 have mix:p*w 2 false=S.e*w 2 true:=by
  let a:=w 2 true
  let b:=w 2 false
  have da:=dw 2 true
  have db:=dw 2 false
  change a.natDegree≤1345 at da
  change b.natDegree≤1345 at db
  change S.U∣a+hiK*b at div
  have eq:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have short:S.e*a-p*b=0:=by
   by_contra ne
   apply no
   apply f.witness
   refine ⟨1,by decide,_,ne,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans cheap))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans cheap))))
   intro R _ _ σ x y nil hJ hU _
   rw[pow_one] at nil
   rw[nil,add_zero,eq]
   obtain ⟨z,hz⟩:=div
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp short).symm
 have rel:hiK*form65 (w 0 false) (w 1 false) (w 2 false) S.U v+
   form65 (w 0 true) (w 1 true) (w 2 true) S.U v=0:=by
  unfold form65
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5⟩:=conic67 ηK f lo hi (dw 0 false) (dw 1 false) (dw 2 false)
   (dw 0 true) (dw 1 true) (dw 2 true) rel mix
 intro j i
 fin_cases j <;> cases i
 ·exact z0
 ·exact z3
 ·exact z1
 ·exact z4
 ·exact z2
 ·exact z5

theorem Frame.first67 (f:Frame S 64 32768 hiK loK p)
 (lo:15776≤S.U.natDegree) (hi:S.U.natDegree≤17216)
 (k n c r B:ℕ) (ek:k≤1345) (ene:n=2) (ec:c≤269)
 (cc:max S.e.natDegree p.natDegree≤c)
 (cheap:269+1345≤B) (pos:0<r) (low:r≤64)
 (high:32768+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=32768:=linear_degree ηK highIndex4 15 (by decide) (by decide +kernel)
 by_contra no
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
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
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:= (p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤32768+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree≤32768:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree≤32768+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (u:Fin (n+1) × I→K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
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
  have z:=vanish67 f lo hi (cc.trans ec) cheap no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitLayer67

section UnitJointMain67
set_option maxHeartbeats 580000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}


/-- A rectangular interpolation with two high columns and arbitrarily many
source layers.  Their two degree ranges are disjoint. -/
theorem Frame.lowLayers67 (f:Frame S P D h l p)
    (hd:h.natDegree=D) (c k n r B:ℕ)
    (cc:max S.e.natDegree p.natDegree≤c)
    (small:k<S.U.natDegree) (gap:k+n*S.U.natDegree<D)
    (pos:0<r) (low:r≤P)
    (high:D+k+n*S.U.natDegree<(B+1)*r)
    (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 h i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 h z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:= (p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤D+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) h z.2.1).natDegree≤D:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree≤D+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (u:Fin (n+1) × I→K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by

  let b (i:Bool) (j:Fin (n+1)):=row (fun z:Fin (k+1)=>u (j,i,z))
  let block (i:Bool):=∑j:Fin (n+1),b i j*v^j.val*S.U^(n-j.val)
  have db (i:Bool):(block i).natDegree<D:=by
   apply lt_of_le_of_lt _ gap
   apply natDegree_sum_le_of_forall_le
   intro j _
   apply natDegree_mul_le.trans
   apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
   rw[add_assoc,natDegree_pow,show (S.U^(n-j.val)).natDegree=(n-j.val)*S.U.natDegree by rw[natDegree_pow]]
   refine Nat.add_le_add (row_deg _) ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
   rw[←add_mul,Nat.add_sub_of_le (show j.val≤n by omega)]
  have kill (i:Bool) (zero:block i=0):∀j,b i j=0:=by
   refine Pole53.layers f.un f.redU n (b i) ?_ zero
   intro j div
   by_contra nz
   exact (not_le.mpr small) ((natDegree_le_of_dvd div nz).trans (row_deg _))
  intro zero
  have eq:block true+h*block false=0:=by
   rw[←zero,Fintype.sum_prod_type]
   unfold block
   rw[Finset.mul_sum,←Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro j _
   have pair:(∑i:I,C (u (j,i))*H i)=b true j+h*b false j:=by
    change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
    rw[Fintype.sum_prod_type,Fintype.sum_bool]
    simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,b,row,Finset.mul_sum]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring
   rw[←mul_assoc h (b false j*v^j.val),←mul_assoc h (b false j),
    ←add_mul,←add_mul,←pair,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:block false=0:=by
   by_contra nz
   have hn:h≠0:=by intro zero;rw[zero,natDegree_zero] at hd;omega
   have deg:=natDegree_mul hn nz
   rw[eq_neg_of_add_eq_zero_right eq,natDegree_neg] at deg
   have:=db true
   omega
  rw[z,mul_zero,add_zero] at eq
  apply ne
  funext ⟨j,i,t⟩
  cases i
  ·exact row_zero _ (kill false z j) t
  exact row_zero _ (kill true eq j) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩


/-- The first rectangle leaves enough unused roots for a tall stack.
A second stack buys room for the final low order interpolation. -/
theorem Frame.upper16_67 (f:Frame S 64 32768 h l p) (hd:h.natDegree=32768)
  (sep:S.U.Separable) (lo:17248≤S.U.natDegree) (hi:S.U.natDegree≤31000):
  ∃ M:ℕ, Witness S M ∧ 576*M≤2097152+265*S.U.natDegree:=by
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 let c:=S.U.natDegree/64
 have cc:max S.e.natDegree p.natDegree≤c:=by unfold c;omega
 have cl:269≤c ∧ 64*c≤S.U.natDegree ∧ S.U.natDegree<64*c+64:=by unfold c;omega
 let M:=(32768+S.U.natDegree+3*c)/3
 have ini:=f.witness (f.rectCut53 hd 1 c (3*c) 3 M cc (by omega) (by omega)
    (by decide) (by decide) (by unfold M;omega) (by omega))
 let k:=49*c/43
 let N:=(32768+k+45*S.U.natDegree)/49
 have step1:=f.layer64 sep hd ini c k 45 49 N cc
   (by unfold M k;omega) (by unfold N k;omega) (by decide) (by decide)
   (by unfold N;omega) (by unfold k;omega)
 let R:=(32768+2*c+30*S.U.natDegree)/40
 have step2:=f.layer64 sep hd step1 c (2*c) 30 40 R cc
   (by unfold N k;omega) (by unfold R;omega) (by decide) (by decide)
   (by unfold R;omega) (by omega)
 let T:=(32768+9*c+4*S.U.natDegree)/9
 have last:=f.layer64 sep hd step2 c (9*c) 4 9 T cc
   (by unfold R;omega) (by unfold T;omega) (by decide) (by decide)
   (by unfold T;omega) (by omega)
 exact ⟨T,last,by unfold T;omega⟩

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem joint16Pair68 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  31000≤(U.natDegree:ℤ) ∨
    320*Mass (A.secondG B) U sites≤2097152+133*(U.natDegree:ℤ) ∧
     ((U.natDegree:ℤ)≤17248 ∨
       576*Mass (A.secondG B) U sites≤2097152+265*(U.natDegree:ℤ)):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=prepareFresh64 A B 4 J e jn en gd ed num sites lowIndex4 highIndex4 32768
  (by decide) (linear_degree emb lowIndex4 5 (by decide) (by decide +kernel)) splitIndex4
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top

 by_cases hi:31000≤S.U.natDegree
 ·left;omega
 right
 have hd:(linear emb highIndex4).natDegree=32768:=linear_degree emb highIndex4 15 (by decide) (by decide +kernel)
 by_cases wide:17248≤S.U.natDegree
 ·obtain ⟨M,hM,price⟩:=f.upper16_67 hd sep wide (by omega)
  have:=bound M hM
  omega
 let c:=S.U.natDegree/64
 let M:=(32768+5*c+2*S.U.natDegree)/5
 by_cases mid:15776≤S.U.natDegree
 ·have cut:=f.first67 mid (by omega) (5*c) 2 c 5 M
    (by unfold c;omega) rfl (by unfold c;omega) (by unfold c;omega)
    (by unfold M;omega) (by decide) (by decide) (by unfold M;omega) (by omega)
  have pay:=bound _ cut
  unfold M c at pay
  omega
 have cut:=f.lowLayers67 hd c (5*c) 2 5 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by unfold M;omega) (by omega)
 have pay:=bound _ cut
 unfold M c at pay
 omega

theorem joint16_67 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  31000≤(U.natDegree:ℤ) ∨
    320*Mass (A.secondG B) U sites≤2097152+133*(U.natDegree:ℤ):=by
 intro U
 rcases joint16Pair68 A B J e jn en gd ed num sites with high|⟨low,_⟩
 ·exact .inl high
 exact .inr low
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
end UnitJointMain67
end Batch68JointMain67
