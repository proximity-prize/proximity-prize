import ProximityPrize.SubmissionLower.Jet4_Low77Marks
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k

set_option Elab.async false

namespace Koala6977.Low.Alpha
open Finset MvPolynomial Koala6977.Low.Mark
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k

def weightTuple (p : Params) := (480*p.wb,480*p.wj,480*p.wt)
def weightActual (p : Params) :=
  let B := markBox p
  baLinWeights (mkBAGram B) B.b B.j B.t

structure Rates {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) (ex : Nat) (a : Array Nat) : Prop where
  excess : EX_DEN*(∑ i ∈ ctx.T,(ctx.vP i ctx.g0-1)*ctx.w i) ≤ ex*ctx.M
  slopes : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ ctx.g0 ∣ f → (shape4 f).t ≤ 4320 →
    ∀ i < 14, SCALE_A * (∑ u ∈ ctx.T, ctx.vP u f*ctx.w u) ≤
      a[i]! * slopeVal i (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M

def cap (p : Params) (ex : Nat) (a : Array Nat) (r : Nat) :=
  match typeAE0Find24k p.bl p.jl p.tl (1920*p.mu*CAP_UNIT) ex (weightTuple p) a r (r+1) 0 with
  | none => 0
  | some e => if e == 0 then S4_24000 else min S4_24000
      (ambCount24000_ub4_shift (32160-e*p.bl) (13920-e*p.jl) (4320-e*p.tl) (e*p.bl))

theorem cap_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) (p : Params) (ha : Applicable ctx p)
    (heq : weightActual p = weightTuple p) (hmu : capW8000 p.w = p.mu)
    (hb : 1 ≤ p.bl) (hj : 1 ≤ p.jl) (ht : 1 ≤ p.tl) (hw : 1 ≤ p.w)
    (ex : Nat) (a : Array Nat) (hrates : Rates ctx ex a) (r : Nat) :
    Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ cap p ex a r := by
  have hM : capW8000 p.w*CAP_UNIT ≤ ctx.M := hmu ▸ ha.mass
  have h := typeAE0Find24k_dim_bound ctx hb hj ht hw ha.lowerB ha.lowerJ ha.lowerT ha.upperB
    ha.upperJ ha.upperT hM hrates.excess (r:=r) hrates.slopes
  change (match typeAE0Find24k p.bl p.jl p.tl (1920*capW8000 p.w*CAP_UNIT) ex (weightActual p)
      a r (r+1) 0 with
    | none => _ = 0
    | some e => _ ≤ if e == 0 then S4_24000 else min S4_24000
        (ambCount24000_ub4_shift (32160-e*p.bl) (13920-e*p.jl) (4320-e*p.tl) (e*p.bl))) at h
  rw [heq,hmu] at h
  unfold cap
  split at h
  · exact h.le
  · exact h
end Koala6977.Low.Alpha
namespace Koala6977.Low.Alpha
open Koala6977.Low.Mark
structure Node where
  p : Params
  ex : Nat
  a : Array Nat
structure Entry where
  node : Node
  r : Nat
  fee : Nat
def entryOK (v : Entry) := decide (cap v.node.p v.node.ex v.node.a v.r ≤ v.fee)
end Koala6977.Low.Alpha
