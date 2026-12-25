import ProximityPrize.SubmissionBinaryLower.BlendPlace60
set_option linter.all false
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
open Darboux51.Push
open Darboux51.Push.Blend
local notation "μ" => mapRingHom ι
variable {U:Finset K} {w H G J m e:ℕ} {g A:BiPoly L} {P Q:K→ K[X]}
local notation "p₀" => (fun i:↥U=>μ (P i))
local notation "q₀" => (fun i:↥U=>μ (Q i))
include NL in
theorem atFinite60 (ct:ChartNative47 D) (S:KerD45Syzygy D) (kcap:∀i,D.k i≤3)
 (sh:Sheet w G J m e g A p₀ q₀) (room:2*m+14≤e)
 (eq:∀i:↥U,let y:=ψ (μ (P i))/ψ (μ (Q i))
    V(y) (f D)=V(y) (h D)*dL.d1 y∧V(y) A=(V(y) g)^2*(V(y) (h D))^3*dL.d2 y)
 (v:L) (qn:∀j∈U,(μ (Q j)).eval v≠0)
 (sol:∀j∈U,liftC D (P j) (Q j)=0∧liftH D (P j) (Q j)≠0)
 (k:Option L→↥U→ℕ) (ke:∀i:↥U,k (some v) i=bill60 D (P i) (Q i) v):
 fixes w G J m e g A p₀ q₀ k (some v) ∧
 covers w G m g p₀ q₀ k (some v) (4*(rootMultiplicity v (resultant47 D):ℝ)+capAt60 D v):=by
 let z:=centre60 D v
 let r (i:K):=r51 D (P i) (Q i) v
 let B:=U.sup r
 obtain ⟨c,an,hp,rn,rs,cf,ch,sect⟩:=chart51 ct v z U P Q B qn sol (fun i hi=>Finset.le_sup (f:=r) hi)
 obtain ⟨grid,n,o,inp,fee,cap,wd,mx⟩:=stamp60 ct S kcap v c an hp rn (near51 cf) (near51 ch)
 choose s sr sy st sm using fun j:↥U=>sect j j.property
 let y (i:↥U):=move v (ψ (μ (P i))/ψ (μ (Q i)))
 let p:=up w p₀ q₀ (some v)
 let q:=dn q₀ (some v)
 have qq (i:↥U):(q i).eval 0≠0:=by
  change (taylor v (μ (Q i))).eval 0≠0
  rw[taylor_eval,zero_add];exact qn i i.property
 have rep (i:↥U):ψ (q i)*y i=ψ (p i):=by
  have b:ψ (μ (Q i))≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective _ _)).mpr (sh.qn i)
  have t:=congrArg (move v) (mul_div_cancel₀ (ψ (μ (P i))) b)
  rw[map_mul,move_map,move_map] at t
  exact t
 have hit (i:↥U):(p i).eval 0=z*(q i).eval 0↔(μ (P i)).eval v=z*(μ (Q i)).eval v:=by
  change (taylor v (μ (P i))).eval 0=z*(taylor v (μ (Q i))).eval 0↔_
  rw[taylor_eval,taylor_eval,zero_add]
 have ex (i:↥U):high (r i) (V(y i) ((h D).map (shifted v)))∧
    ¬high (r i+1) (V(y i) ((h D).map (shifted v))):=
  order60 D _ _ v (qn i i.property) (sol i i.property).2 ct.hc.le
 constructor
 ·refine Blend.corr (f:=(f D).map (shifted v)) (g:=g.map (shifted v)) (B:=A.map (shifted v)) NL z p q y (fun i=>r i) (k (some v)) (feeAt60 D v) (tr_src60 D v)
    (natDegree_map_le.trans ct.hc.le) (natDegree_map_le.trans ct.fc)
    (natDegree_map_le.trans sh.gd) (natDegree_map_le.trans sh.bd) room qq rep ?_ ?_
    (fun i=>(ex i).1) (fun i=>(ex i).2) wd ?_ ?_
  ·intro i
   have h₁:=congrArg (move v) (eq i).1
   rw[map_mul,move_eval,move_eval,(move_d12 NL v _).1] at h₁
   exact h₁.symm
  ·intro i
   have h₁:=congrArg (move v) (eq i).2
   rw[map_mul,map_mul,map_pow,map_pow,move_eval,move_eval,move_eval,(move_d12 NL v _).2,
    mul_assoc] at h₁
   exact h₁
  ·intro i hi
   by_cases pos:0<feeAt60 D v
   ·have eq:=(inp.2.2.2 (mx pos).1).1.first (s i) ((st i).mpr ((hit i).mp hi))
    have t:=(s i).step 0
    rw[(s i).zero,eq,zero_add] at t
    have a:=(s i).leR (0+1)
    have b:(s i).r=r i:=sr i
    have k:=(mx pos).2
    omega
   omega
  ·intro i
   rw[ke,bill60,if_congr (hit i) rfl rfl]
 refine Blend.span inp s p q y (C z) qq rep ?_ _ _ ?_ ?_ _ ?_
 ·intro i
  have a:=sy i
  rw[quotient60] at a
  exact a
 ·intro i
  rw[ke,bill60,fee,sr,if_congr (st i) rfl rfl]
  rfl
 ·intro i;exact Nat.le_add_left _ _
 rw[rs]
 exact add_le_add le_rfl (by exact_mod_cast cap)
