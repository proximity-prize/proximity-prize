import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveGlobal47
import ProximityPrize.SubmissionBinaryLower.FourthNatPartition48
import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTNormalize47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
open Anchor47 Roof47 B6430Wall1R
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U V:K[X]} {W:Finset K}
theorem det_id (a b:K):
    u.numer a*p.r b+u.numer b*p.r a=p.r u.z*u.det47 a b:=by
  apply mul_right_cancel₀ v.tn
  calc
    _=u.numer a*u.denom b+u.numer b*u.denom a:=by rw [add_mul,mul_assoc,mul_assoc];rfl
    _=u.denom u.z*u.det47 a b:=u.detspec a b
    _=_:=by unfold denom;ring
theorem pr_deg {a:K} (ha:a∈u.V):
    (u.numer a).natDegree≤1048575+(p.r u.z).natDegree+v.t.natDegree+excess v u.z:=by
  have e:(v.u u.z a).natDegree≤ v.V.natDegree:=by
    change ((C (u.z^q)+C (a^q))*v.V).natDegree≤_
    rw [←map_add]
    exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add])
  unfold numer excess
  apply (natDegree_add_le _ _).trans
  refine max_le ?_ ?_
  · have:=w.pd _ (u.good a ha).mem
    apply natDegree_mul_le.trans
    have d:=natDegree_mul_le (p:=p.r u.z) (q:=v.t)
    norm_num [wY] at *
    omega
  · norm_num [wY] at *;omega
theorem pr_ha (x:Pin f w g P Az) (ch:Chosen u g B):
    let D:=(x.d u.z u.hz.mem).D
    (D.gj 2).natDegree+4*excess v u.z+5242874≤ D.W_F ∧
    (D.gj 1).natDegree+2*excess v u.z+2+5242874≤2097152+D.W_F:=by
  dsimp only
  obtain ⟨a,b⟩:=ch.safe
  have t:=(x.d u.z u.hz.mem).D.hWF_lo
  rw [←x.a u.z u.hz.mem,←x.b u.z u.hz.mem,(x.d u.z u.hz.mem).weight]
  rw [(x.d u.z u.hz.mem).weight] at t
  norm_num [wY] at *
  omega
theorem pr_t (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B):
    TInput47 (x.d u.z u.hz.mem).D v.t:=by
  refine ⟨v.tn,?_,?_⟩
  · rw [←x.m2 u.z u.hz.mem,←x.m1 u.z u.hz.mem,←x.a u.z u.hz.mem,←x.b u.z u.hz.mem,←x.c u.z u.hz.mem]
    exact u.tcharges47 x hq ch.rt
  · rw [(x.d u.z u.hz.mem).orders]
    exact fun i hi=>u.tclear47 x hq i hi ch.rt
theorem pr_pole_degree6451 (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B):
    let D:=(x.d u.z u.hz.mem).D
    (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree+
      4*v.t.natDegree+4*excess v u.z+5242874≤D.W_F:=by
  obtain ⟨_,_,a,_,eq,_⟩:=(u.pr_t x hq ch).charges
  have div:=Pencil.move_core47 (D:=(x.d u.z u.hz.mem).D) (T₀:=v.t) ⟨a,eq⟩
  have ha:=(u.pr_ha x ch).1
  dsimp only at ha ⊢
  omega
theorem pr_cop (hq:q=1∨q=2) (ch:Chosen u g B) {a b:K} (ne:a≠b):
    IsCoprime v.t (u.numer a*p.r b+u.numer b*p.r a):=by
  rw [u.det_id,det47,denom,denom,←mul_assoc,←mul_assoc,←add_mul]
  have gu:IsUnit (gap (q:=q) a b):=(unit47 (gapn hq ne)).mpr (gapd _ _)
  have ug:IsCoprime v.t (v.u a b):=((isCoprime_zero_left.mpr gu).of_isCoprime_of_dvd_left (dvd_zero _)).mul_right v.cop
  exact ch.rt.symm.mul_right (ug.mul_add_right_right _)
set_option maxHeartbeats 480000 in
theorem pr_data (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈W,u.Admit B g y) (sz:6≤ W.card) (inj:Set.InjOn u.tag47 W)
    (hu:j.h u.z=U*V) (ur:U∣p.r u.z^84573) (hc:IsCoprime (p.r u.z) V)
    {loss:ℕ} (lostB:∀y∈W,320+(u.lost x y).card≤ loss):
    Projective47 (x.d u.z u.hz.mem).D W u.numer p.r (p.r u.z) v.t U (excess v u.z) loss:=by
  obtain ⟨l,hl⟩:=Finset.card_pos.mp (by omega:0< W.card)
  have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn u.z u.hz.mem)
  refine ⟨u.hz.rn,v.tn,un,ur,ch.rt,ch.rn,(u.pr_t x hq ch).clear,
    u.movdivbig x (all l hl).mem (all l hl).rx ⟨_,hu⟩ ur,?_,?_,?_,?_,?_⟩
  · intro y hy
    have d:=all y hy
    exact ⟨d.good.rn,(u.same y d.mem).symm,d.sn,by rw [←x.a u.z u.hz.mem];exact d.sa,d.st,d.sr⟩
  · exact fun y hy=>u.pr_deg (all y hy).mem
  · intro y hy
    refine ⟨?_,u.hprofile x ch (all y hy).mem (all y hy).rg hu hc⟩
    rw [←x.cform p u.z u.hz.mem]
    exact u.imagecon x (all y hy).mem
  · intro y hy
    have hs:=u.many x y (all y hy).mem
    have hm:=lostB y hy
    unfold denom at hs
    omega
  · intro y hy z hz ne
    rw [u.det_id]
    have n:u.tag47 y≠u.tag47 z:=fun eq=>ne (inj hy hz eq)
    exact ⟨mul_ne_zero u.hz.rn (u.detne (all y hy).mem (all z hz).mem n),dvd_mul_right _ _⟩
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
