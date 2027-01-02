import ProximityPrize.SubmissionBinaryLower.ShortU73
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2] [IsAlgClosed F]
private lemma residue81 {l y N T U V:F[X]}(s:Shape l y)
 (nn:N≠0)(nr:uok s N)(tr:uok s T)(du:U.natDegree≤N.natDegree)(bv:Block V):
 N.natDegree+4≤(s.z*N+V*s.t*l+U+T).natDegree:=by
 have zz:=s.dz
 have tt:=s.dt
 have ll:=s.dl
 have zn:s.z≠0:=by intro e;rw[e,natDegree_zero] at zz;omega
 have tn:s.t≠0:=by intro e;rw[e,natDegree_zero] at tt;omega
 have ln:l≠0:=by intro e;rw[e,natDegree_zero] at ll;omega
 have A:=nr.Tj
 have B:=tr.Tj
 have C₀:=bv.deg
 have a:=natDegree_mul zn nn
 have b:(V*s.t*l).natDegree=0∨(V*s.t*l).natDegree=V.natDegree+24:=by
  by_cases z:V=0
  ·left;simp[z]
  right
  rw[natDegree_mul (mul_ne_zero z tn) ln,natDegree_mul z tn]
  omega
 have c:=aJ9 (p:=s.z*N) (q:=V*s.t*l) (by omega)
 have d:=natDegree_add_eq_left_of_natDegree_lt
   (by omega:U.natDegree<(s.z*N+V*s.t*l).natDegree)
 rw[aJ9 (by omega:(s.z*N+V*s.t*l+U).natDegree≠T.natDegree)]
 omega
private lemma ygap81 {l y a c T:F[X]}(s:Shape l y)(βn:s.β≠0)
 (an:a≠0)(tr:uok s T):
 let N:=a^32*l^2+c^32
 N≠0∧N.natDegree+4≤(y*N+T).natDegree:=by
 intro N
 let U:=a^32
 let V:=C s.β*U
 let G:=U*s.q+c^32
 have bu:Block U:=⟨a,rfl⟩
 have bv:Block V:=bu.sc _
 have bg:Block G:=(bu.mul s.dq).add ⟨c,rfl⟩
 have vn:V≠0:=mul_ne_zero (C_ne_zero.mpr βn) (pow_ne_zero _ an)
 have vd:V.natDegree=U.natDegree:=by
  unfold V
  rw[natDegree_mul (C_ne_zero.mpr βn) (show U≠0 from pow_ne_zero _ an),natDegree_C,zero_add]
 have eq:N=U*s.t+V*l+G:=by unfold N V G U;rw[s.low];ring
 have nr:uok s N:=⟨_,_,_,bu,bv,bg,eq⟩
 have bd:U.natDegree+16≤N.natDegree:=by rw[eq,←vd];exact (u4i s bu bv bg).2.1 vn
 have nn:N≠0:=by intro e;rw[e,natDegree_zero] at bd;omega
 let R:=C s.δ*G*s.t+C s.γ*G*l+0
 have hr:uok s R:=⟨_,_,_,bg.sc _,bg.sc _,⟨0,by simp⟩,rfl⟩
 have ht:=((hEy s (bv.sc s.γ)).plus hr).plus tr
 have d:(C s.δ*U*s.t^2).natDegree≤N.natDegree:=by
  apply natDegree_mul_le.trans
  rw[natDegree_pow,s.dt]
  exact (Nat.add_le_add_right (natDegree_C_mul_le _ _) _).trans bd
 refine ⟨nn,?_⟩
 convert residue81 s nn nr ht d ((bu.sc s.γ).add (bv.sc s.δ)) using 2
 unfold R
 rw[eq]
 conv=>lhs;lhs;lhs;rw[s.high]
 ring
private lemma upper81 {a c d f g e p h:F[X]}
 (dc:c.natDegree≤53)(dd:d.natDegree≤53)(df:f.natDegree≤53)(dg:g.natDegree≤53)
 (an:a≠0)(dp:e.natDegree+4≤p.natDegree)(dh:h.natDegree=2048)
 (low:(a*p^2+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0):
 a.natDegree+8≤c.natDegree ∧
 ((a*p^2+c*e^2)=0 ∨ (a*p^2+c*e^2).natDegree+1600≤2*e.natDegree):=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at dp;omega
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have dp2:=natDegree_mul an (pow_ne_zero 2 pn)
 rw[natDegree_pow] at dp2
 have ce:=(natDegree_mul_le (p:=c) (q:=e^2))
 rw[natDegree_pow] at ce
 have r:(d*p^2+f*p*e+g*e^2).natDegree≤53+2*p.natDegree:=by
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·apply (natDegree_add_le _ _).trans
   apply max_le
   ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
   ·apply natDegree_mul_le.trans
    have t:=natDegree_mul_le (p:=f) (q:=p)
    omega
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 have dl:=congrArg natDegree (eq_neg_of_add_eq_zero_left low)
 rw[natDegree_neg] at dl
 have bound:(a*p^2).natDegree≤(c*e^2).natDegree:=by
  by_contra! z
  have nz:a*p^2+c*e^2≠0:=by
   intro q
   have t:=natDegree_add_eq_left_of_natDegree_lt z
   rw[q,natDegree_zero] at t
   omega
  rw[natDegree_mul nz hn,natDegree_add_eq_left_of_natDegree_lt z] at dl
  omega
 refine ⟨by omega,?_⟩
 by_cases z:a*p^2+c*e^2=0
 ·exact Or.inl z
 rw[natDegree_mul z hn] at dl
 right;omega
theorem flatSmall81
 (η:BF64 →+* F) {a c d f g e p:F[X]}
 (da:a.natDegree≤53)(dc:c.natDegree≤53)(dd:d.natDegree≤53)(df:f.natDegree≤53)(dg:g.natDegree≤53)
 (an:a≠0)(fn:f≠0)(en:e≠0)(XA:IsCoprime e p)(dn:A67.baf a 0 c d f g≠0)(prim:bil a 0 c d f g)
 (top:808≤max p.natDegree e.natDegree)(dp:p.natDegree≤1247)(de:e.natDegree≤1202)(eg:600<e.natDegree)
 (low:(a*p^2+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*(linear η anF)^2+c^32)=
  e*(linear η akR*(a^32*(linear η anF)^2+c^32)+
  (d^32*(linear η anF)^2+f^32*linear η anF+g^32)))
 : let l:=linear η anF
   let y:=linear η akR
   let N:=a^32*l^2+c^32
   let T:=d^32*l^2+f^32*l+g^32
   let Q:=(a*y^2+c)*N^2+a*T^2
   a.natDegree+8≤c.natDegree ∧ N.natDegree=32*c.natDegree ∧
    (Q=0 ∨ Q.natDegree+1600≤2*N.natDegree) := by
 intro l y N T Q
 let s:=unt η
 have βn:s.β≠0:=(map_ne_zero η).mpr (show iU 9695297803910308202 ≠ 0 from by decide+kernel)
 have tr:uok s T:=(u5Y s d f g).1
 obtain ⟨nn,bnd⟩:=ygap81 (c:=c) s βn an tr
 change N≠0 at nn
 change N.natDegree+4≤(y*N+T).natDegree at bnd
 have nt:y*N+T≠0:=by intro z;rw[z,natDegree_zero] at bnd;omega
 change p*N=e*(y*N+T) at high
 have pe:=congrArg natDegree high
 rw[natDegree_mul en nt] at pe
 have degp:e.natDegree+4≤p.natDegree:=by
  have j:=natDegree_mul_le (p:=p) (q:=N)
  omega
 obtain ⟨ac,hp⟩:=upper81 dc dd df dg an degp (bHJ η) low
 refine ⟨ac,?_,?_⟩
 ·have j:=natDegree_mul_le (p:=a^32) (q:=l^2)
  have dl:l.natDegree=16:=s.dl
  rw[natDegree_pow,natDegree_pow] at j
  have h:(a^32*l^2).natDegree<(c^32).natDegree:=by rw[natDegree_pow];omega
  exact (natDegree_add_eq_right_of_natDegree_lt h).trans (natDegree_pow _ _)
 have q:e^2*Q=(a*p^2+c*e^2)*N^2:=by
  have h:=congrArg (fun v:F[X]=>v^2) high
  simp only[mul_pow,CharTwo.add_sq] at h
  unfold Q
  linear_combination -a*h
 by_cases z:Q=0
 ·exact Or.inl z
 have ne:=mul_ne_zero (pow_ne_zero 2 en) z
 rcases hp with t|t
 ·rw[t,zero_mul] at q
  exact (ne q).elim
 right
 have j:=natDegree_mul_le (p:=a*p^2+c*e^2) (q:=N^2)
 rw[←q,natDegree_mul (pow_ne_zero 2 en) z,natDegree_pow,natDegree_pow] at j
 omega
