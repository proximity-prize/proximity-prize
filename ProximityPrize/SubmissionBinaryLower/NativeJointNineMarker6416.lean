import ProximityPrize.SubmissionBinaryLower.NativeJointNineSource6416
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap K L
local notation "ext" => extend jK
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
attribute [local irreducible] Ndom

noncomputable def nineMarker (y : K[X]) (z : L) : ℤ :=
  if ∃ i : I, z=jK (BinaryIRSProfile.domain i) ∧ y.eval (BinaryIRSProfile.domain i)=0 then 1 else 0

theorem nineMarker_sum (a y b : K[X]) (γ : K) (bn : b≠0) (bdeg : b.natDegree=0) (ydeg : y.natDegree=1024)
    (loc : Ndom*b^4=(C γ)^4*y+a^2048) (sites : Finset L) :
    ∑ z∈sites,nineMarker y z ≤ 1 := by
  classical
  by_cases has : ∃ i : BinaryIRSProfile.Index, y.eval (BinaryIRSProfile.domain i)=0
  · obtain ⟨i,hit⟩ := has
    let pt := algebraMap K L (BinaryIRSProfile.domain i)
    have each (x : L) : nineMarker y x≤(if x=pt then 1 else 0) := by
      unfold nineMarker
      split_ifs with h eq eq
      · decide
      · obtain ⟨j,xj,hj⟩ := h
        exact (eq (xj.trans (congrArg (algebraMap K L) (R3Locator6416.nine_common_source_point a y b γ bn bdeg ydeg loc j i hj hit)))).elim
      · decide
      · decide
    have b := Finset.sum_le_sum (s:=sites) (fun x _ => each x)
    simpa only [Finset.sum_ite_eq',le_refl,ite_self] using b.trans (show (∑ x∈sites, if x=pt then (1:ℤ) else 0)≤1 by
      simp only [Finset.sum_ite_eq'];split <;> decide)
  · have zero (x : L) : nineMarker y x=0 := by
      unfold nineMarker
      rw [if_neg (fun ⟨i,_,h⟩ => has ⟨i,h⟩)]
    simp [zero]

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
theorem site_nine_marker {D : KerD45Data} {x : L} {kind : TerminalSiteKind}
    (site : TerminalSiteAt D x kind) (y : K[X]) (sep : y.Separable) :
    kind.isNode*ord x (ext (planeMap y))=nineMarker y x := by
  classical
  have node (i : I) (hi : x=jK (BinaryIRSProfile.domain i)) (kindNode : kind.isNode=1) :
      kind.isNode*ord x (ext (planeMap y))=nineMarker y x := by
    let pt := BinaryIRSProfile.domain i
    have im : ∀ j : I, jK pt=jK (BinaryIRSProfile.domain j) → pt=BinaryIRSProfile.domain j :=
      fun j h => (algebraMap K L).injective h
    have hit : (∃ j : I, jK pt=jK (BinaryIRSProfile.domain j) ∧ y.eval (BinaryIRSProfile.domain j)=0) ↔ y.eval pt=0 := by
      constructor
      · rintro ⟨j,e,h⟩
        exact (congrArg y.eval (im j e)).trans h
      · exact fun h => ⟨i,rfl,h⟩
    have mk : nineMarker y (jK pt)=(if y.eval pt=0 then 1 else 0) := by
      unfold nineMarker
      exact if_congr hit rfl rfl
    have ordEq := extended_polynomial_order (jK pt) y
    have rootEq := eq_rootMultiplicity_map (p:=y) (algebraMap K L).injective pt
    rw [kindNode,one_mul,hi]
    change ord (jK pt) (ext (planeMap y))=nineMarker y (jK pt)
    rw [ordEq,←rootEq,mk]
    by_cases root : y.eval pt=0
    · have positive := (rootMultiplicity_pos sep.ne_zero).mpr root
      have bound := rootMultiplicity_le_one_of_separable sep pt
      rw [if_pos root];omega
    · have none : y.rootMultiplicity pt=0 := rootMultiplicity_eq_zero root
      rw [if_neg root,none,Nat.cast_zero]
  cases site with
  | exterior out =>
    change 0 * _ = nineMarker y x
    rw [zero_mul]
    unfold nineMarker
    symm
    apply if_neg
    rintro ⟨i,hi,_⟩; exact out ⟨i,hi⟩
  | high i hi _ _ => exact node i hi rfl
  | exception i hi _ => exact node i hi rfl
  | three i hi _ => exact node i hi rfl
  | one i hi _ => exact node i hi rfl
  | zero i hi _ => exact node i hi rfl
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
