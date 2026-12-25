import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.sub (.add (.mul 2 (.v 2)) (.k 1)) (.mul 6 (.v 3))) (.add (.mul 2 (.v 0)) (.v 1))
private noncomputable def fr1:FQ.R:=.le (.add (.mul 2 (.v 0)) (.v 1)) (.sub (.sub (.sub (.add (.mul 2 (.v 2)) (.k 1)) (.mul 4 (.v 3))) (.mul 0 (.v 3))) (.mul 2 (.v 3)))
private noncomputable def fr2:FQ.R:=.lt (.sub (.add (.mul 2 (.v 1)) (.k 1)) (.mul 6 (.v 2))) (.add (.add (.v 3) (.v 4)) (.v 0))
private noncomputable def fr3:FQ.R:=.le (.add (.mul 2 (.v 3)) (.v 0)) (.sub (.sub (.sub (.add (.mul 2 (.v 1)) (.k 1)) (.mul 4 (.v 2))) (.mul 2 (.v 2))) (.mul 2 (.v 2)))
private noncomputable def fr4:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 0)) (.sub (.sub (.sub (.add (.mul 2 (.v 1)) (.k 1)) (.mul 2 (.v 2))) (.mul 0 (.v 2))) (.mul 2 (.v 2)))
private noncomputable def fr5:FQ.R:=.lt (.sub (.add (.mul 2 (.v 1)) (.k 1)) (.mul 6 (.v 2))) (.add (.v 5) (.v 0))
private noncomputable def fr6:FQ.R:=.le (.v 5) (.add (.v 3) (.v 4))
private noncomputable def fr7:FQ.R:=.le (.add (.add (.v 3) (.v 4)) (.v 0)) (.sub (.add (.mul 2 (.v 1)) (.k 1)) (.mul 6 (.v 2)))
private noncomputable def fr8:FQ.R:=.lt (.mul 2 (.sub (.add (.v 0) (.k 1)) (.mul 5 (.v 1)))) (.add (.add (.sub (.v 2) (.k 4194304)) (.v 3)) (.k 5))
private noncomputable def fr9:FQ.R:=.le (.add (.v 2) (.v 3)) (.sub (.add (.mul 2 (.v 0)) (.k 1)) (.mul 6 (.v 1)))
private noncomputable def fr10:FQ.R:=.eq (.add (.mul 2 (.v 1)) (.k 2)) (.k 2097152)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1],[1,1]⟩,⟨[fr8,fr9,fr10],[1,1,2]⟩]
private theorem frk0:FQ.allOk 4 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr2,fr3,fr4],[2,1,1]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr5,fr6,fr7],[1,1,1]⟩]
private theorem frk2:FQ.allOk 6 frc2=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem loc_ne:Ndom≠0:=fun e=> by
 have h:=locator_degree
 rw[e,natDegree_zero] at h
 omega
theorem native_square_middle_q_degree {D:KerD45Data} {q:K[X]}
  (bn:D.gj 1≠0) (qn:q≠0)
  (qSquare:C (Ndom.coeff 1)*(D.gj 2*D.gj 1)=Ndom*q^2):
  2*(q.natDegree:ℤ)=((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152:=by
 have e:=congrArg natDegree qSquare
 rw[natDegree_C_mul locator_structure.2.1,
  natDegree_mul D.g2_ne_zero bn,natDegree_mul loc_ne (pow_ne_zero _ qn),
  natDegree_pow,locator_degree] at e
 omega
theorem three_term_degree {a b c:E} {da db dc:ℤ}
  (ha:a=0∨spatialDegree a≤ da) (hb:b=0∨spatialDegree b≤ db)
  (hc:c=0∨spatialDegree c≤ dc) (hn:a+b+c≠0):
  spatialDegree (a+b+c)≤ max (max da db) dc:=by
 have pair {u v:E} {du dv:ℤ} (hu:u=0∨spatialDegree u≤ du)
   (hv:v=0∨spatialDegree v≤ dv) (h:u+v≠0):
   spatialDegree (u+v)≤ max du dv:=by
  rcases hu with uz | ub
  ·rw[uz,zero_add] at h ⊢
   exact (hv.resolve_left h).trans (le_max_right _ _)
  rcases hv with vz | vb
  ·rw[vz,add_zero] at h ⊢
   exact ub.trans (le_max_left _ _)
  exact (spatialDegree_add_le h).trans (max_le_max ub vb)
 by_cases z:a+b=0
 ·exact pair (Or.inl z) hc hn
 exact pair (Or.inr (pair ha hb z)) hc hn
end
section
open Polynomial B6401Params B6407Table4Common B6407ExteriorNative
open B6407TerminalResultant B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem mn:planeMap Ndom≠0:=nz _ (fun e=> by
 have d:=locator_degree
 rw[e,natDegree_zero] at d
 omega)
theorem native_wronskian_cap_with_excess {D:KerD45Data} (S:KerD45Syzygy D)
  (i j:Fin 3) (u:K[X]) (un:u≠0) (sq:u^2=(D.gj i*D.gj j).derivative):
  2*(u.natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-wY)≤
   2*(D.W_F:ℤ)+1-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY:=by
 let w:=wY
 let I:=2*i.val*w
 let J:=2*j.val*w
 change 2*(u.natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-w)≤
  2*(D.W_F:ℤ)+1-(2*(i.val:ℤ)*w)-(2*(j.val:ℤ)*w)-2*w
 have iEq:(I:ℤ)=2*(i.val:ℤ)*w:=by unfold I;push_cast;rfl
 have jEq:(J:ℤ)=2*(j.val:ℤ)*w:=by unfold J;push_cast;rfl
 rw[←iEq,←jEq]
 have wf:5*w≤ D.W_F+1:=D.hWF_lo
 have il:I+w≤5*w:=by
  have h:2*i.val+1≤5:=by have e:=i.isLt;omega
  simpa only [Nat.add_mul,one_mul,I] using Nat.mul_le_mul_right w h
 have jl:J+w≤5*w:=by
  have h:2*j.val+1≤5:=by have e:=j.isLt;omega
  simpa only [Nat.add_mul,one_mul,J] using Nat.mul_le_mul_right w h
 have ip:I≤ D.W_F:=by
  have pos:0< w:=by decide
  omega
 have jp:J≤ D.W_F:=by
  have pos:0< w:=by decide
  omega
 have gNat (k:Fin 3):=D.natDegree_gj_le k
 have gi:((D.gj i).natDegree:ℤ)≤(D.W_F:ℤ)+1-I-w:=by
  have h:(D.gj i).natDegree≤ D.W_F+1-(I+w):=by
   simpa only [Nat.add_mul,one_mul,I] using gNat i
  omega
 have gj:((D.gj j).natDegree:ℤ)≤(D.W_F:ℤ)+1-J-w:=by
  have h:(D.gj j).natDegree≤ D.W_F+1-(J+w):=by
   simpa only [Nat.add_mul,one_mul,J] using gNat j
  omega
 have plain:2*(u.natDegree:ℤ)≤2*(D.W_F:ℤ)+1-I-J-2*w:=by
  have hn:(D.gj i*D.gj j).derivative≠0:=fun z=> pow_ne_zero _ un (sq.trans z)
  have hl:(D.gj i*D.gj j).natDegree≠0:=fun z=> hn (derivative_of_natDegree_zero z)
  have l:=natDegree_derivative_lt hl
  rw[←sq,natDegree_pow] at l
  have m:(D.gj i*D.gj j).natDegree≤(D.gj i).natDegree+(D.gj j).natDegree:=natDegree_mul_le
  omega
 by_cases pos:w< spatialDegree (planeValue S)
 ·have vn:planeValue S≠0:=fun z=> by
   rw[z,show spatialDegree (0:E)=0 by simp[spatialDegree]] at pos
   omega
  let Cᵢ:=(D.Pj i).comp (X^2)
  let Cⱼ:=(D.Pj j).comp (X^2)
  have ci:(Cᵢ.natDegree:ℤ)≤(D.W_F:ℤ)-I:=by
   have d:=D.two_mul_natDegree_Pj_le i
   change 2*(D.Pj i).natDegree≤ D.W_F-I at d
   have h:Cᵢ.natDegree=2*(D.Pj i).natDegree:=natDegree_comp_X_sq _
   omega
  have cj:(Cⱼ.natDegree:ℤ)≤(D.W_F:ℤ)-J:=by
   have d:=D.two_mul_natDegree_Pj_le j
   change 2*(D.Pj j).natDegree≤ D.W_F-J at d
   have h:Cⱼ.natDegree=2*(D.Pj j).natDegree:=natDegree_comp_X_sq _
   omega
  have rel:=native_plane_wronskian_product S i j
  change planeMap (D.gj i*D.gj j).derivative*planeValue S=
   planeMap (D.gj i*Cⱼ+D.gj j*Cᵢ) at rel
  rw[←sq,map_pow] at rel
  have deg:=congrArg spatialDegree rel
  rw[spatialDegree_mul (pow_ne_zero _ (nz _ un)) vn,spatialDegree_pow (nz _ un),
   spatialDegree_algebraMap,spatialDegree_algebraMap] at deg
  have h:((D.gj i*Cⱼ+D.gj j*Cᵢ).natDegree:ℤ)≤
    max (((D.gj i).natDegree:ℤ)+Cⱼ.natDegree) (((D.gj j).natDegree:ℤ)+Cᵢ.natDegree):=by
   exact_mod_cast (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  have b:(max (((D.gj i).natDegree:ℤ)+Cⱼ.natDegree)
    (((D.gj j).natDegree:ℤ)+Cᵢ.natDegree))≤2*(D.W_F:ℤ)+1-I-J-w:=
   max_le (by omega) (by omega)
  rw[max_eq_right (by omega)]
  omega
 ·rw[max_eq_left (by omega),add_zero]
  exact plain
theorem native_wronskian_sum_cap {D:KerD45Data} (S:KerD45Syzygy D)
  {p q r:K[X]} (det_ne:p^2+q*r≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  ((p^2+q*r).natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-wY)≤
   2*(D.W_F:ℤ)+1-6*wY:=by
 let ε:=max 0 (spatialDegree (planeValue S)-wY)
 change ((p^2+q*r).natDegree:ℤ)+ε≤_
 have eps (u:K[X]) (i j:Fin 3) (un:u≠0) (sq:u^2=(D.gj i*D.gj j).derivative):=
  native_wronskian_cap_with_excess S i j u un sq
 have pBound:p=0∨(2*(p.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-6*wY):=by
  by_cases z:p=0
  ·exact Or.inl z
  right
  have h:=eps p 2 0 z p2
  change 2*(p.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
  exact Int.not_lt.mp fun ζ=>FQ.f4 frk0 0 ⟨ζ,h,trivial⟩
 have qrBound:q*r=0∨(((q.natDegree:ℤ)+r.natDegree)+ε≤2*(D.W_F:ℤ)+1-6*wY):=by
  by_cases z:q*r=0
  ·exact Or.inl z
  right
  have hq:=eps q 2 1 (left_ne_zero_of_mul z) q2
  have hr:=eps r 1 0 (right_ne_zero_of_mul z) r2
  change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at hq
  change 2*(r.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at hr
  exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ⟨ζ,hq,hr,trivial⟩
 have sumBound:((p^2+q*r).natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-6*wY:=by
  rcases pBound with z|h<;>rcases qrBound with e|k
  ·exact False.elim (det_ne (by rw[z,e,zero_pow (by decide:(2:ℕ)≠0),zero_add]))
  ·rw[z,zero_pow (by decide:(2:ℕ)≠0),zero_add]
   have b:((q*r).natDegree:ℤ)≤(q.natDegree:ℤ)+r.natDegree:=by exact_mod_cast natDegree_mul_le
   exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 0 ⟨ζ,b,k,trivial⟩
  ·rw[e,add_zero,natDegree_pow]
   push_cast
   linarith only[h]
  ·have l:((p^2+q*r).natDegree:ℤ)≤ max (2*(p.natDegree:ℤ)) ((q.natDegree:ℤ)+r.natDegree):=by
    exact_mod_cast (natDegree_add_le _ _).trans (max_le_max (by rw[natDegree_pow]) natDegree_mul_le)
   have le:((p^2+q*r).natDegree:ℤ)+ε≤
     max (2*(p.natDegree:ℤ)) ((q.natDegree:ℤ)+r.natDegree)+ε:=
    add_le_add l le_rfl
   rw[←max_add_add_right] at le
   exact le.trans (max_le h k)
 exact sumBound
theorem native_wronskian_quotient_cap {D:KerD45Data} (S:KerD45Syzygy D)
  {p q r:K[X]} (nonzero:((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  spatialDegree (((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2)+
   max 0 (spatialDegree (planeValue S)-wY)+5≤2*((D.W_F:ℤ)+1-5*wY):=by
 have eq:((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2=
   planeMap (p^2+q*r)/(planeMap Ndom)^2:=by simp only[map_add,map_mul,map_pow]
 have det_ne:p^2+q*r≠0:=fun h=> nonzero (by rw[eq,h,map_zero,zero_div])
 have cap:=native_wronskian_sum_cap S det_ne p2 q2 r2
 rw[eq,spatialDegree_div (nz _ det_ne) (pow_ne_zero _ mn),spatialDegree_pow mn,
  spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree]
 have w:(2:ℤ)*wY+2=2097152:=by decide
 push_cast
 exact Int.not_lt.mp fun ζ=>FQ.f4 frk0 1 ⟨ζ,cap,w,trivial⟩
