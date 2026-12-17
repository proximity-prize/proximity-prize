import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveTFit47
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
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}

namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open B6407Prefix.Sphere47

open Layer47

open B6407HybridP64 (BadOn6407)

theorem positiveBad51 (x:Pin f w g P Az) (hq:q=1∨q=2)
    (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z)) (td:v.t.natDegree=0)
    {a y:K} (ya:y≠a) (hy:u.Admit B g y) (ha:u.Admit B g a)
    (e:u.tag47 y=u.tag47 a) : 0<(u.bad47 x y).card:=by
  by_contra nh
  have no:=Finset.card_eq_zero.mp (le_antisymm (le_of_not_gt nh) (Nat.zero_le _))
  have ny:=hy.good.mem
  have na:=ha.good.mem
  have dy:(w.P y).natDegree≤wY:=by rw [x.msg y ny];exact (x.d y ny).D.hPdeg
  have da:(w.P a).natDegree≤wY:=by rw [x.msg a na];exact (x.d a na).D.hPdeg
  have non:=power_ne47 hq ya
  let r:=y^q+a^q
  let p₁:=C r⁻¹*(w.P y+w.P a)
  let p₀:=w.P y-C (y^q)*p₁
  have pd:p₁.natDegree≤wY:=by
    unfold p₁
    exact (natDegree_C_mul_le _ _).trans (natDegree_add_le _ _ |>.trans (max_le dy da))
  apply bad y ny
  refine ⟨p₀,p₁,natDegree_sub_le _ _ |>.trans (max_le dy ((natDegree_C_mul_le _ _).trans pd)),pd,?_⟩
  intro i hi
  have z:u.deviation47 g i=0:=by
    by_contra ng
    have h:i∈u.bad47 x y:=Finset.mem_filter.mpr ⟨hi,ng⟩
    rw [no] at h
    exact Finset.notMem_empty _ h
  have fy:=u.msg_receiver47 x hy.mem i hi
  have fa:(w.P a).eval (BinaryIRSProfile.domain i)=u₀ i+a^q*u₁ i:=by
    apply mul_right_cancel₀ (u.denom_eval47 td hy.sn i)
    have h:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) (u.collision_det47 hy.mem ha.mem e)
    simp only [det47,eval_add,eval_zero,eval_mul,fy] at h
    have d:=u.deviation_formula47 g y a i
    dsimp only at d
    rw [z,mul_zero] at d
    linear_combination h-d
  have ev:p₁.eval (BinaryIRSProfile.domain i)=u₁ i:=by
    rw [show p₁=C r⁻¹*(w.P y+w.P a) from rfl,eval_mul,eval_C,eval_add,fy,fa,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←add_mul]
    exact inv_mul_cancel_left₀ non _
  exact ⟨by rw [show p₀=w.P y-C (y^q)*p₁ from rfl,eval_sub,eval_mul,eval_C,fy,ev,add_sub_cancel_right],ev⟩

theorem widthBad51 (x:Pin f w g P Az) (hq:q=1∨q=2)
    (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z)) (ch:Chosen u g B)
    (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card) (td:v.t.natDegree=0)
    (j:RatK) (hit:2≤(group u.tag47 U j).card) :
    (group u.tag47 U j).card≤(x.d u.z u.hz.mem).D.n0:=by
  obtain ⟨y,hy,minimal⟩:=Finset.exists_min_image (group u.tag47 U j)
    (fun y=>(u.bad47 x y).card) (Finset.card_pos.mp (by omega))
  obtain ⟨a,ha,neq⟩:=Finset.exists_mem_ne (show 1<(group u.tag47 U j).card from hit) y
  obtain ⟨my,ey⟩:=Finset.mem_filter.mp hy
  obtain ⟨ma,ea⟩:=Finset.mem_filter.mp ha
  have pos:=u.positiveBad51 x hq bad td neq.symm (all _ my) (all _ ma) (ey.trans ea.symm)
  have cost:=u.bad_mass47 x hq ch all sz td (a:=y) (y:=y) (all _ my).mem
    (group u.tag47 U j).card (by rw [ey]) (by rw [ey];exact minimal)
  have same:(x.d y (all y my).good.mem).D.n0=(x.d u.z u.hz.mem).D.n0:=by
    unfold KerD45Data.n0
    rw [(x.d y _).orders,(x.d u.z _).orders]
  exact (Nat.le_mul_of_pos_right _ pos).trans ((cost.1.trans cost.2.1).trans same.le)

end Equiv
end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
