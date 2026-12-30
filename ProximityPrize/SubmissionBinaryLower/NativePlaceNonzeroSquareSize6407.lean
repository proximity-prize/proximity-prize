import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ubY.ubN
open ucP ucB uu7
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem loc_ne:Ndom≠0:=fun e=> by
 have h:=udu
 rw[e,natDegree_zero] at h
 omega
theorem uCam {D:ubN} {q:K[X]}
  (bn:D.gj 1≠0) (qn:q≠0)
  (qSquare:C (Ndom.coeff 1)*(D.gj 2*D.gj 1)=Ndom*q^2):
  2*(q.natDegree:ℤ)=((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152:=by
 have e:=congrArg natDegree qSquare
 rw[natDegree_C_mul ue4.2.1,
  natDegree_mul D.ucc bn,natDegree_mul loc_ne (pow_ne_zero _ qn),
  natDegree_pow,udu] at e
 omega
theorem uBPI {a b c:E} {da db dc:ℤ}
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
  exact (ukm h).trans (max_le_max ub vb)
 by_cases z:a+b=0
 ·exact pair (Or.inl z) hc hn
 exact pair (Or.inr (pair ha hb z)) hc hn
end
section
open Polynomial ubl ubY ucP
open ucB ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem mn:planeMap Ndom≠0:=nz _ (fun e=> by
 have d:=udu
 rw[e,natDegree_zero] at d
 omega)
theorem u2V654 {D:ubN} (S:ubh D)
  (i j:Fin 3) (u:K[X]) (un:u≠0) (sq:u^2=(D.gj i*D.gj j).derivative):
  2*(u.natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-wY)≤
   2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY:=by
 let w:=wY
 let I:=2*i.val*w
 let J:=2*j.val*w
 change 2*(u.natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-w)≤
  2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-(2*(i.val:ℤ)*w)-(2*(j.val:ℤ)*w)-2*w
 have iEq:(I:ℤ)=2*(i.val:ℤ)*w:=by unfold I;push_cast;rfl
 have jEq:(J:ℤ)=2*(j.val:ℤ)*w:=by unfold J;push_cast;rfl
 rw[←iEq,←jEq]
 have ie:(I:ℤ)%2=0:=by unfold I;rw[Nat.mul_assoc];omega
 have je:(J:ℤ)%2=0:=by unfold J;rw[Nat.mul_assoc];omega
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
 have gNat (k:Fin 3):=D.uh3 k
 have gi:((D.gj i).natDegree:ℤ)≤(D.W_F:ℤ)+1-I-w:=by
  have h:(D.gj i).natDegree≤ D.W_F+1-(I+w):=by
   simpa only [Nat.add_mul,one_mul,I] using gNat i
  omega
 have gj:((D.gj j).natDegree:ℤ)≤(D.W_F:ℤ)+1-J-w:=by
  have h:(D.gj j).natDegree≤ D.W_F+1-(J+w):=by
   simpa only [Nat.add_mul,one_mul,J] using gNat j
  omega
 have plain:2*(u.natDegree:ℤ)≤2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-I-J-2*w:=by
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
  have ci:(Cᵢ.natDegree:ℤ)≤(D.W_F:ℤ)-I-(D.W_F:ℤ)%2:=by
   have d:=D.ulA i
   change 2*(D.Pj i).natDegree≤ D.W_F-I at d
   have h:Cᵢ.natDegree=2*(D.Pj i).natDegree:=ujX _
   omega
  have cj:(Cⱼ.natDegree:ℤ)≤(D.W_F:ℤ)-J-(D.W_F:ℤ)%2:=by
   have d:=D.ulA j
   change 2*(D.Pj j).natDegree≤ D.W_F-J at d
   have h:Cⱼ.natDegree=2*(D.Pj j).natDegree:=ujX _
   omega
  have rel:=uy7 S i j
  change planeMap (D.gj i*D.gj j).derivative*planeValue S=
   planeMap (D.gj i*Cⱼ+D.gj j*Cᵢ) at rel
  rw[←sq,map_pow] at rel
  have deg:=congrArg spatialDegree rel
  rw[uc8 (pow_ne_zero _ (nz _ un)) vn,udA (nz _ un),
   spatialDegree_algebraMap,spatialDegree_algebraMap] at deg
  have h:((D.gj i*Cⱼ+D.gj j*Cᵢ).natDegree:ℤ)≤
    max (((D.gj i).natDegree:ℤ)+Cⱼ.natDegree) (((D.gj j).natDegree:ℤ)+Cᵢ.natDegree):=by
   exact_mod_cast (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  have b:(max (((D.gj i).natDegree:ℤ)+Cⱼ.natDegree)
    (((D.gj j).natDegree:ℤ)+Cᵢ.natDegree))≤2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-I-J-w:=
   max_le (by omega) (by omega)
  rw[max_eq_right (by omega)]
  omega
 ·rw[max_eq_left (by omega),add_zero]
  exact plain
theorem uCa0 {D:ubN} (S:ubh D)
  {p q r:K[X]} (det_ne:p^2+q*r≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  ((p^2+q*r).natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-wY)≤
   2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-6*wY:=by
 let ε:=max 0 (spatialDegree (planeValue S)-wY)
 change ((p^2+q*r).natDegree:ℤ)+ε≤_
 have eps (u:K[X]) (i j:Fin 3) (un:u≠0) (sq:u^2=(D.gj i*D.gj j).derivative):=
  u2V654 S i j u un sq
 have pBound:p=0∨(2*(p.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-6*wY):=by
  by_cases z:p=0
  ·exact Or.inl z
  right
  have h:=eps p 2 0 z p2
  change 2*(p.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
  linarith only[h]
 have qrBound:q*r=0∨(((q.natDegree:ℤ)+r.natDegree)+ε≤2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-6*wY):=by
  by_cases z:q*r=0
  ·exact Or.inl z
  right
  have hq:=eps q 2 1 (left_ne_zero_of_mul z) q2
  have hr:=eps r 1 0 (right_ne_zero_of_mul z) r2
  change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at hq
  change 2*(r.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at hr
  linarith only[hq,hr]
 have sumBound:((p^2+q*r).natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-6*wY:=by
  rcases pBound with z|h<;>rcases qrBound with e|k
  ·exact False.elim (det_ne (by rw[z,e,zero_pow (by decide:(2:ℕ)≠0),zero_add]))
  ·rw[z,zero_pow (by decide:(2:ℕ)≠0),zero_add]
   have b:((q*r).natDegree:ℤ)≤(q.natDegree:ℤ)+r.natDegree:=by exact_mod_cast natDegree_mul_le
   linarith only[b,k]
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
theorem u4z654 {D:ubN} (S:ubh D)
  {p q r:K[X]} (nonzero:((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  spatialDegree (((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2)+
   max 0 (spatialDegree (planeValue S)-wY)+5+(D.W_F:ℤ)%2≤2*((D.W_F:ℤ)+1-5*wY):=by
 have eq:((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2=
   planeMap (p^2+q*r)/(planeMap Ndom)^2:=by simp only[map_add,map_mul,map_pow]
 have det_ne:p^2+q*r≠0:=fun h=> nonzero (by rw[eq,h,map_zero,zero_div])
 have cap:=uCa0 S det_ne p2 q2 r2
 rw[eq,ufz (nz _ det_ne) (pow_ne_zero _ mn),udA mn,
  spatialDegree_algebraMap,spatialDegree_algebraMap,udu]
 have w:(2:ℤ)*wY+2=2097152:=by decide
 push_cast
 linarith only[cap,w]
theorem u2V {D:ubN} (S:ubh D)
  (i j:Fin 3) (u:K[X]) (un:u≠0) (sq:u^2=(D.gj i*D.gj j).derivative):
  2*(u.natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-wY)≤
   2*(D.W_F:ℤ)+1-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY:=by
 have h:=u2V654 S i j u un sq
 omega
theorem u4z {D:ubN} (S:ubh D)
  {p q r:K[X]} (nonzero:((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  spatialDegree (((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2)+
   max 0 (spatialDegree (planeValue S)-wY)+5≤2*((D.W_F:ℤ)+1-5*wY):=by
 have h:=u4z654 S nonzero p2 q2 r2
 omega
