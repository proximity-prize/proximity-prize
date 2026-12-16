import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSlopeOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossScalar6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private theorem nz (x : K[X]) (h : x≠0) : planeMap x≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

theorem NativeAlphaData.TerminalData.cross_order {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r : K[X]}
    (data : A.TerminalData B r) (x : L) :
    ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (A.terminalCross B)) := by
  have e (u : E) (hn : u≠0) : ext u≠0 := (_root_.map_ne_zero ext).mpr hn
  have fn := e _ B.next_ne
  have wn := e _ (nz _ data.cross_ne)
  have gn := e _ (nz _ (C_ne_zero.mpr A.gamma_ne))
  have h := congrArg (ord x ∘ ext) (A.cross_eq B)
  have o : ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))) := by
    simpa only [Function.comp_apply,map_mul,map_pow,ord_mul x fn (pow_ne_zero 2 wn),
      ord_pow x wn,Nat.cast_ofNat] using h
  unfold NativeAlphaData.terminalCross
  rw [map_mul,ord_mul x gn wn,extended_constant_order,zero_add]
  exact o





end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
