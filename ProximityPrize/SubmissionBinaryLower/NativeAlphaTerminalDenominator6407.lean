import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalCost6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSFinite6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 500000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private theorem terminal_denominator_arithmetic (v x k c s z allowance third one : ℤ)
    (ve : k=2*v+4*x) (cost : c=k-2*x-z-2*s)
    (simple : c≤2*x+5*allowance-4*third) (sLower : 4*third-3*allowance+one≤s)
    (allowanceNonneg : 0≤allowance) (third0 : 0≤third) (z0 : 0≤z)
    (one0 : 0≤one) (oneLe : one≤allowance) :
    2*max 0 (-v)-2*x+c≤6*allowance-one-4*third := by
  rcases le_total 0 v with pos|neg
  · rw [max_eq_left (by omega)]
    omega
  · rw [max_eq_right (by omega)]
    omega

theorem NativeAlphaData.TerminalData.denominator_order_budget
    {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r : K[X]}
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ allowance,D.k allowance≤3)
    (primitive : ∀ allowance, D.f0.map (evalRingHom (BinaryIRSProfile.domain allowance))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain allowance))≠0) (x : L) :
    let v := ord x (ext (A.terminalV B))
    let xx := ord x (ext (A.terminalD B))
    let k := ord x (ext (nativeDeterminantValue p q r))
    let cost := -ord x (ext (nativeShiftedQuotient s q r))-k
    2*max 0 (-v)-2*xx+cost≤6*squarePolarAllowance D x-orderOneCredit D x-4*alphaThreeCredit D x := by
  let v := ord x (ext (A.terminalV B))
  let xx := ord x (ext (A.terminalD B))
  let k := ord x (ext (nativeDeterminantValue p q r))
  let c := -ord x (ext (nativeShiftedQuotient s q r))-k
  let sc := ord x (ext data.S)
  let zz := ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
  let g₁ := ord x (ext (planeMap (A.secondG B)))
  let w := ord x (ext (A.terminalCross B))
  let f := ord x (ext A.phi)
  let o := ord x (ext A.layer.next)
  let f₂ := ord x (ext B.next)
  let ρ := ord x (ext R)
  let κ := ord x (ext A.terminalK)
  let allowance := squarePolarAllowance D x
  let t := alphaThreeCredit D x
  let one := orderOneCredit D x
  obtain ⟨xEq,vEq,kEq,scEq,jEq,fEq,fEq',qEq,lEq,tri,wpC,fwL,line⟩ := data.order_rows qn p0 q2 r2 x
  have f₁N := (_root_.map_ne_zero ext).mpr A.layer.next_ne
  have f₂N := (_root_.map_ne_zero ext).mpr B.next_ne
  have yN : ext (planeMap (alphaY (C A.eta) B.num B.den))≠0 := (_root_.map_ne_zero ext).mpr
    ((_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr (alphaY_separable B.coprime).ne_zero)
  have src := congrArg (ord x ∘ ext) B.factor
  simp only [Function.comp_apply,map_mul,map_pow,ord_mul x (pow_ne_zero 2 f₂N) yN,
    ord_pow x f₂N,Nat.cast_ofNat] at src
  change o=2*f₂+zz at src
  change xx=f₂+w at xEq
  change sc=k+ρ-g₁ at scEq
  change f=w+ρ-g₁ at fEq'
  change -ord x (ext (nativeShiftedQuotient s q r))=-(o+2*f) at lEq
  have costRel : c+k=-(o+2*f) := by unfold c; linarith only [lEq]
  change v=κ-2*xx at vEq
  change k=2*κ at kEq
  have ve : k=2*v+4*xx := by linarith only [vEq,kEq]
  have ce : c=k-2*xx-zz-2*sc := by linarith only [src,scEq,fEq',costRel,xEq]
  have bound := data.cost_bound p0 bn qn p2 q2 r2 Tn norm width cap primitive x
  have slo := data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  have allowanceNonneg : 0≤allowance := by unfold allowance squarePolarAllowance; split <;> decide
  have t0 : 0≤t := by unfold t alphaThreeCredit; split <;> decide
  have z0 : 0≤zz := by dsimp only [zz]; rw [extended_polynomial_order]; positivity
  have one0 : 0≤one := by unfold one orderOneCredit; split <;> decide
  have oneLe : one≤allowance := by
    unfold one orderOneCredit allowance squarePolarAllowance
    by_cases h1 : x ∈ orderOneSites D
    · obtain ⟨j, hj, hx⟩ := Finset.mem_map.mp h1
      have hk1 : D.k j = 1 := (Finset.mem_filter.mp hj).2
      rw [if_pos h1, if_pos]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hx⟩
    · rw [if_neg h1]
      split <;> decide
  exact terminal_denominator_arithmetic v xx k c sc zz allowance t one ve ce bound slo allowanceNonneg t0 z0 one0 oneLe


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
