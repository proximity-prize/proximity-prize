import ProximityPrize.SubmissionBinaryLower.FourthRoofWr48
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucP
open ucB ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem mn:KT LY≠0:=nz _ (fun e=>by
 have d:=udu
 rw[e,natDegree_zero] at d
 omega)
open ub2 ub2.Wz ub2.Wz.vP.AAA.Reduced.uez
theorem IEW {D:Mt} (S:Ra D) {ix:ℕ} (H:uj3 D ix)
  {p q r:K[X]} (CHH:p^2+q*r≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  ((p^2+q*r).natDegree:ℤ)+max (2*(ix:ℤ)) (max 0 (Mb (iV S)-wY))<=
   2*(D.Mg:ℤ)+1-6*wY-3*ix:=by
 let ε:=max (2*(ix:ℤ)) (max 0 (Mb (iV S)-wY))
 change ((p^2+q*r).natDegree:ℤ)+ε<=_
 have eps (u:K[X]) (i j:Fin 3) (un:u≠0) (sq:u^2=(D.gj i*D.gj j).derivative):=
  MsI S H i j u un sq
 have GY1:p=0\/(2*(p.natDegree:ℤ)+ε<=2*(D.Mg:ℤ)+1-6*wY-3*ix):=by
  by_cases z:p=0
  .exact Or.inl z
  right
  have h:=eps p 2 0 z p2
  change 2*(p.natDegree:ℤ)+2*(2:ℤ)*ix+2*(0:ℤ)*ix+ε<=2*(D.Mg:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY+ix at h
  linarith only[h]
 have Iiy:q*r=0\/(((q.natDegree:ℤ)+r.natDegree)+ε<=2*(D.Mg:ℤ)+1-6*wY-3*ix):=by
  by_cases z:q*r=0
  .exact Or.inl z
  right
  have hq:=eps q 2 1 (left_ne_zero_of_mul z) q2
  have hr:=eps r 1 0 (right_ne_zero_of_mul z) r2
  change 2*(q.natDegree:ℤ)+2*(2:ℤ)*ix+2*(1:ℤ)*ix+ε<=2*(D.Mg:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY+ix at hq
  change 2*(r.natDegree:ℤ)+2*(1:ℤ)*ix+2*(0:ℤ)*ix+ε<=2*(D.Mg:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY+ix at hr
  linarith only[hq,hr]
 have GVT:((p^2+q*r).natDegree:ℤ)+ε<=2*(D.Mg:ℤ)+1-6*wY-3*ix:=by
  rcases GY1 with z|h<;>rcases Iiy with e|k
  .exact False.elim (CHH (by rw[z,e,zero_pow (by decide:(2:ℕ)≠0),zero_add]))
  .rw[z,zero_pow (by decide:(2:ℕ)≠0),zero_add]
   have b:((q*r).natDegree:ℤ)<=(q.natDegree:ℤ)+r.natDegree:=by exact_mod_cast natDegree_mul_le
   linarith only[b,k]
  .rw[e,add_zero,natDegree_pow]
   push_cast
   linarith only[h]
  .have l:((p^2+q*r).natDegree:ℤ)<=max (2*(p.natDegree:ℤ)) ((q.natDegree:ℤ)+r.natDegree):=by
    exact_mod_cast (natDegree_add_le _ _).trans (max_le_max (by rw[natDegree_pow]) natDegree_mul_le)
   have le:((p^2+q*r).natDegree:ℤ)+ε<=
     max (2*(p.natDegree:ℤ)) ((q.natDegree:ℤ)+r.natDegree)+ε:=
    add_le_add l le_rfl
   rw[<-max_add_add_right] at le
   exact le.trans (max_le h k)
 exact GVT
theorem STL {D:Mt} (S:Ra D) {ix:ℕ} (H:uj3 D ix)
  {p q r:K[X]} (nonzero:((KT p)^2+KT q*KT r)/(KT LY)^2≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  Mb (((KT p)^2+KT q*KT r)/(KT LY)^2)+
   max (2*(ix:ℤ)) (max 0 (Mb (iV S)-wY))+3*ix+5<=2*((D.Mg:ℤ)+1-5*wY):=by
 have eq:((KT p)^2+KT q*KT r)/(KT LY)^2=
   KT (p^2+q*r)/(KT LY)^2:=by simp only[map_add,map_mul,map_pow]
 have CHH:p^2+q*r≠0:=fun h=>nonzero (by rw[eq,h,map_zero,zero_div])
 have Kw:=IEW S H CHH p2 q2 r2
 rw[eq,ufz (nz _ CHH) (pow_ne_zero _ mn),udA mn,
  AAJ,AAJ,udu]
 have w:(2:ℤ)*wY+2=2097152:=by decide
 push_cast
 linarith only[Kw,w]
