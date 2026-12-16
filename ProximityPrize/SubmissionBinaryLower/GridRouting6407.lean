import ProximityPrize.SubmissionBinaryLower.Native6407Grid
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart23
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4NonK
import ProximityPrize.SubmissionBinaryLower.Binary6407IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GridRouting
open B6401Params hiding A
open B6407T4Rows B6407IntFarkas B6407GridProfile B6407Table4Common B6407Table4K
open Native6407Grid
set_option autoImplicit false
set_option maxHeartbeats 2400000

def arity : Branch → ℕ
| .inl a => t4aNumVars a
| .inr _ => 49

def rows (k : Key) : Array SparseRow × Array SparseRow :=
  let build := match k.branch with | .inl a => buildT4ARows a | .inr b => buildT4BRows b
  build k.cLoNum k.cLoDen k.cHiNum k.cHiDen k.gap.1 k.gap.2.1 k.gap.2.2.1 k.gap.2.2.2

def Point (D : KerD45Data) (n : ℕ) (data : Array SparseRow × Array SparseRow) : Prop :=
  ∃ h : 5<n, ∃ x : Fin (n) → ℚ,
    (∀ j,0≤x j) ∧ x ⟨0,by omega⟩=(D.n0:ℚ)/N ∧ x ⟨1,by omega⟩=(D.n1:ℚ)/N ∧
    x ⟨2,by omega⟩=(D.n2:ℚ)/N ∧ x ⟨3,by omega⟩=(D.n3:ℚ)/N ∧ x ⟨4,by omega⟩=(D.nt:ℚ)/N ∧
    x ⟨n-1,by omega⟩=(D.W_F:ℚ)/wY ∧
    (∀ r∈data.1.toList,RowValid (n) r ∧ RowSatLe x r) ∧
    (∀ r∈data.2.toList,RowValid (n) r ∧ RowSatEq x r)





end ProximityPrize.SubmissionBinaryLower.B6407GridRouting
