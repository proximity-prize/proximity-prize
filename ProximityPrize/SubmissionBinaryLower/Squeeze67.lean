import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false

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
