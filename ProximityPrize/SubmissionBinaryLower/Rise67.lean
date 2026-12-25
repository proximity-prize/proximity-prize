import ProximityPrize.SubmissionBinaryLower.Levels67
set_option linter.all false
set_option Elab.async false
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
