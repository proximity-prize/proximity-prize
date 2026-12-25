import ProximityPrize.SubmissionBinaryLower.Shape67
import ProximityPrize.SubmissionBinaryLower.Root67
set_option linter.all false

set_option Elab.async false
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
