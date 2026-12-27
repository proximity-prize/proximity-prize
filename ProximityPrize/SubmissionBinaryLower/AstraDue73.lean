import ProximityPrize.SubmissionBinaryLower.AstraMark73
import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438

namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable (A : NativeAlphaData s p q R T)
variable (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)

-- This lower bound does not import the later interpolation apparatus.
def Claim73 (r cut pole : K[X]) (v : L) : Prop :=
  rootMultiplicity v (cut.map jK) = 0 ∧ rootMultiplicity v (pole.map jK) = 0 ∧
  ∃ (data : A.TerminalData B r) (_ : NativeInputs A r) (kind : TerminalSiteKind) (m : ℤ),
    TerminalSiteAt D v kind ∧ TerminalPointRows kind (data.pointNumbers v m) ∧
    Mark73 kind (data.pointNumbers v m)

def due73 (r cut pole : K[X]) (v : L) : ℕ :=
  if 0 < rootMultiplicity v (D.ResY.map jK) then
    max (refund49 D cut pole v) (if Claim73 A B r cut pole v then 10 else 0)
  else 0

def cash73 (r cut pole : K[X]) : ℕ :=
  ∑ v ∈ (D.ResY.map jK).roots.toFinset, due73 A B r cut pole v

theorem due_sum73 (r cut pole : K[X]) (S : Finset L) :
    (∑v∈S, due73 A B r cut pole v) ≤ cash73 A B r cut pole := by
  let V := (D.ResY.map jK).roots.toFinset
  apply le_trans (Finset.sum_le_sum_of_subset (show S ⊆ V ∪ S from Finset.subset_union_right))
  apply le_of_eq
  symm
  apply Finset.sum_subset (show V ⊆ V ∪ S from Finset.subset_union_left)
  intro v _ hv
  have zr : rootMultiplicity v (D.ResY.map jK) = 0 := by
    rw [← count_roots]
    exact Multiset.count_eq_zero.mpr (fun hm => hv (Multiset.mem_toFinset.mpr hm))
  rw [due73, if_neg (not_lt.mpr zr.le)]

theorem old_le_cash73 (r cut pole : K[X]) :
    rebate49 D cut pole ≤ cash73 A B r cut pole := by
  unfold rebate49 cash73
  refine Finset.sum_le_sum fun v hv => ?_
  have h : 0 < rootMultiplicity v (D.ResY.map jK) := by
    rw [← count_roots]
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hv)
  rw [due73,if_pos h]
  exact le_max_left _ _

variable {A B}
theorem due_of_mark73 (data : A.TerminalData B r) (input : NativeInputs A r)
    {v : L} {kind : TerminalSiteKind} {m : ℤ} (site : TerminalSiteAt D v kind)
    (pr : TerminalPointRows kind (data.pointNumbers v m))
    (cut pole : K[X]) (mark : Mark73 kind (data.pointNumbers v m))
    (hc : ord v (ext (planeMap cut)) = 0) (hp : ord v (ext (planeMap pole)) = 0) :
    10 ≤ (due73 A B r cut pole v : ℤ) := by
  have re := data.resultant_order input.p2 input.q2 input.r2 v
  rw [site.site_values.1, extended_polynomial_order] at re
  let n := data.pointNumbers v m
  change (rootMultiplicity v (D.ResY.map jK) : ℤ) =
    11*kind.isNode+n.leading+n.finalSource+4*n.resultantDirection at re
  obtain ⟨_,_,e,_,_,_,_,_,_,dir,_,_,ln,_⟩ := mark.orders pr
  have kn : 0 ≤ kind.isNode := by cases kind <;> decide
  have pos : 0 < rootMultiplicity v (D.ResY.map jK) := by
    change (rootMultiplicity v (D.ResY.map jK) : ℤ) =
      11*kind.isNode+(data.pointNumbers v m).leading+(data.pointNumbers v m).finalSource+
        4*(data.pointNumbers v m).resultantDirection at re
    clear * - re kn e dir ln
    omega
  rw [extended_polynomial_order] at hc hp
  have claim : Claim73 A B r cut pole v :=
    ⟨by exact_mod_cast hc,by exact_mod_cast hp,data,input,kind,m,site,pr,mark⟩
  rw [due73,if_pos pos,if_pos claim]
  exact Int.ofNat_le.mpr (le_max_right _ 10)
end
end ProximityPrize.SubmissionBinaryLower.T60
