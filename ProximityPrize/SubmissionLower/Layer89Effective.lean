import ProximityPrize.SubmissionLower.Layer89Credit
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}


open HelperBankRank (cells)
open HelperAvoidance (power debitAt)
open PadeNativeQuotient (axis)
open KoalaRect (rectComplete rectEvaluated)
open K1_14_1 (centerEval)
open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Module




open Dir
open Koala6978.Band78A1.Helper5 Koala6978.Band78A1.HelperForbid Koala6978.Band78A1.WideData
open Koala6978.ShaveS2Core
open Lower6960.PrefixRows (Common)
variable {j:Fin 5} {d:Fin 4} {H E:Jet} {q0:ℕ}


def boost (i:Fin 25):Prop:=i.val∈[8,11,20,21,22,23,24]
instance (i:Fin 25):Decidable (boost i):=by unfold boost;infer_instance
def fresh (i:Fin 25) (d:Fin 4):Four:=
 match i.val with
 | 8 => ![Reg20.N8,Reg21.N8,Reg22.N8,Reg23.N8] d
 | 11 => ![Reg20.N11,Reg21.N11,Reg22.N11,Reg23.N11] d
 | 20 => ![Reg30.N20,Reg31.N20,Reg32.N20,Reg33.N20] d
 | 21 => ![Reg30.N21,Reg31.N21,Reg32.N21,Reg33.N21] d
 | 22 => ![Reg40.N22,Reg41.N22,Reg42.N22,Reg43.N22] d
 | 23 => ![Reg40.N23,Reg41.N23,Reg42.N23,Reg43.N23] d
 | 24 => ![Reg40.N24,Reg41.N24,Reg42.N24,Reg43.N24] d
 | _=>⟨0,0,0,0⟩

theorem boost_active {i:Fin 25} (hi:boost i):2≤(helperIdx i).val:=by
  revert hi
  fin_cases i <;>decide

theorem boost_limit {i:Fin 25} (sel:boost i)
    (b:Holds S P Crt word (deck (helperIdx i) d) (helperReserve (helperIdx i)+1) (target d) H)
    (cap:RowCaps P (freeShape i)) (on:∀I∈S,orderOn I P (reserve i+1)) (k:Fin 4) :
    mass S k ≤ (fresh i d).get k:=by
  have sm:=reserve_small i
  fin_cases i <;> try (exfalso; revert sel;decide)
  · fin_cases d
    · exact b.limit cap sm on Reg20.go24 (by decide) Reg20.ordok (Reg20.L8 k)
    · exact b.limit cap sm on Reg21.go24 (by decide) Reg21.ordok (Reg21.L8 k)
    · exact b.limit cap sm on Reg22.go24 (by decide) Reg22.ordok (Reg22.L8 k)
    · exact b.limit cap sm on Reg23.go24 (by decide) Reg23.ordok (Reg23.L8 k)
  · fin_cases d
    · exact b.limit cap sm on Reg20.go24 (by decide) Reg20.ordok (Reg20.L11 k)
    · exact b.limit cap sm on Reg21.go24 (by decide) Reg21.ordok (Reg21.L11 k)
    · exact b.limit cap sm on Reg22.go24 (by decide) Reg22.ordok (Reg22.L11 k)
    · exact b.limit cap sm on Reg23.go24 (by decide) Reg23.ordok (Reg23.L11 k)
  · fin_cases d
    · exact b.limit cap sm on Reg30.go61 (by decide) Reg30.ordok (Reg30.L20 k)
    · exact b.limit cap sm on Reg31.go61 (by decide) Reg31.ordok (Reg31.L20 k)
    · exact b.limit cap sm on Reg32.go61 (by decide) Reg32.ordok (Reg32.L20 k)
    · exact b.limit cap sm on Reg33.go61 (by decide) Reg33.ordok (Reg33.L20 k)
  · fin_cases d
    · exact b.limit cap sm on Reg30.go61 (by decide) Reg30.ordok (Reg30.L21 k)
    · exact b.limit cap sm on Reg31.go61 (by decide) Reg31.ordok (Reg31.L21 k)
    · exact b.limit cap sm on Reg32.go61 (by decide) Reg32.ordok (Reg32.L21 k)
    · exact b.limit cap sm on Reg33.go61 (by decide) Reg33.ordok (Reg33.L21 k)
  · fin_cases d
    · exact b.limit cap sm on Reg40.go200 (by decide) Reg40.ordok (Reg40.L22 k)
    · exact b.limit cap sm on Reg41.go200 (by decide) Reg41.ordok (Reg41.L22 k)
    · exact b.limit cap sm on Reg42.go200 (by decide) Reg42.ordok (Reg42.L22 k)
    · exact b.limit cap sm on Reg43.go200 (by decide) Reg43.ordok (Reg43.L22 k)
  · fin_cases d
    · exact b.limit cap sm on Reg40.go200 (by decide) Reg40.ordok (Reg40.L23 k)
    · exact b.limit cap sm on Reg41.go200 (by decide) Reg41.ordok (Reg41.L23 k)
    · exact b.limit cap sm on Reg42.go200 (by decide) Reg42.ordok (Reg42.L23 k)
    · exact b.limit cap sm on Reg43.go200 (by decide) Reg43.ordok (Reg43.L23 k)
  · fin_cases d
    · exact b.limit cap sm on Reg40.go200 (by decide) Reg40.ordok (Reg40.L24 k)
    · exact b.limit cap sm on Reg41.go200 (by decide) Reg41.ordok (Reg41.L24 k)
    · exact b.limit cap sm on Reg42.go200 (by decide) Reg42.ordok (Reg42.L24 k)
    · exact b.limit cap sm on Reg43.go200 (by decide) Reg43.ordok (Reg43.L24 k)

theorem bound_axis {i:Fin 2} (b:AxHolds S P Crt word axisBank i (side4 d) 81 (target d) H)
    (sx:Ax.wid P i≤14924) (sj:P.natDegree≤950)
    (on:∀I∈S,orderOn I P 243): (∑ I∈S,axisLength i I) ≤ axisLimit d/2:=by
  refine b.limit (s:={bankwideFree25.shape with U:=14924}) sx sj (by decide) on (by decide) ?_
  fin_cases d
  · exact AX0.result
  · exact AX1.result
  · exact AX2.result
  · exact AX3.result

end Layer89
end
