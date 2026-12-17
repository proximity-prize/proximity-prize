import ProximityPrize.SubmissionLower.Tree114
import ProximityPrize.SubmissionLower.Band78A1_Banks
import ProximityPrize.SubmissionLower.Oct86Cover
import ProximityPrize.SubmissionLower.R6966ProofPhysicalHelperTariff
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
namespace Aux114
open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (L Jet)
open K1_14_1 (PoleData CRTLift evaluated)
open Polynomial
noncomputable section
open Research6969.PhysicalWindow (Request agreement Cover)
open Koala6978.Band78A1.Banks
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open P1_7_4_1 (ownShape)
open Lower6960.HelperSource (WidthGuard cutoffCount)

def Supply (bank:P1_7.Bank) (r:ℕ) {h : ℕ} {D : PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (G:Jet) : Prop :=
  ∃ Q∈evaluated Crt word bank.shape (cutoffCount bank.shape 179497 h r - 1), ¬G∣Q

def ask (bank:P1_7.Bank) (r a j u:ℕ): Request :=
  ⟨bank, r, a, j, 128367*a, u⟩

private theorem answer {b:P1_7.Bank} {r a j u x y:ℕ} {ends:List ℕ}
    (xy : x ≤ y) (yu:y≤b.shape.U)
    (cert:Cover (Oct86.Check (ask b r a j u) x y) 2703 2401 ends)
    (good:P3_7_1.BankOK b) (jb:b.shape.J < 131071 - 2703)
    (su:b.shape.U<K1.p) (rb:2*r≤b.shape.B) (fit:WidthGuard b 179497 2401 r)
    (jp:0<j)
    {h:ℕ} (lo:2401≤h) (hi:h≤2703)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Jet} (ir:Irreducible G) (us:UsesSeed G)
    (jj:a≤jetDegree G ∧ j≤G.natDegree ∧ u≤seedDegree G) :
    Supply b r Crt word G := by
  obtain ⟨ja,jb',td⟩:=jj
  have sl:=jp.trans_le jb'
  obtain ⟨M⟩:=HelperPhysicalModel.exists_model Crt ir sl
  have w:=HelperWeightCap.weight_lower M ir.ne_zero (131071-h) (by omega)
  have bound : G.natDegree ≤ jetDegree G := by
    have coef : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr ir.ne_zero)
    have v := (K1_14_2_2_2_1.jetDegree_le G _).1 le_rfl _ _ coef
    omega
  have cost : 128367*a ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw:=by
    have ge:=Nat.mul_le_mul_right (jetDegree G) (by omega:128368≤131071-h)
    omega
  exact Oct86.avoiding (ask b r a j u) x y 2401 2703 ends xy yu cert good jb su rb fit
    jp lo hi (by omega) (by omega) Crt word M ir sl us ja jb' cost td


def Delivery (R:Rule) (q:Ticket) : Prop :=
  ∃ (b:P1_7.Bank) (r:ℕ), b.shape=R.b ∧ q.k=r+1 ∧
    r<K1.p ∧ 2*r≤b.shape.B ∧ WidthGuard b 179497 2401 r ∧
    ∀ {h:ℕ},2401≤h → h≤2703 → ∀ {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
      (G:Jet), Irreducible G → UsesSeed G → Below q.b (ownShape G) → Supply b r Crt word G

def Registered (R:Rule) : Prop :=
  ∃ tr:Tree, test R ⟨1,1,1⟩ ⟨0,0,0⟩ tr=true ∧ all (Delivery R) tr

theorem deliver {R:Rule} {q:Ticket} {b:P1_7.Bank} {r a j u x y:ℕ} {ends:List ℕ}
    (xy : x ≤ y) (yu:y≤b.shape.U)
    (cert:Cover (Oct86.Check (ask b r a j u) x y) 2703 2401 ends)
    (good:P3_7_1.BankOK b) (jb:b.shape.J < 131071 - 2703)
    (su:b.shape.U<K1.p) (rb:2*r≤b.shape.B) (fit:WidthGuard b 179497 2401 r)
    (jp:0<j) (sm:r<K1.p) (eq:b.shape=R.b) (qe:q=⟨a,j,u,r+1⟩) :
    Delivery R q:=by
  subst q
  exact ⟨b,r,eq,rfl,sm,rb,fit,fun {h} lo hi {D} Crt word G ir us jj =>
    answer xy yu cert good jb su rb fit jp lo hi Crt word ir us jj⟩

end
end Aux114
