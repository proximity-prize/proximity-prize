import ProximityPrize.SubmissionLower.Z6970H2313OrdinaryPacketCore

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Koala6971.Band2327.Early
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet Equation jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open _root_.Lower6960.Far6969RescueGeometry (Model Family OnSurface word)
open Research6970.Height2313.Lower6960.Prefix6969Main (Pricing Band)
open Research6970.Height2313.Lower6960.Prefix6969Rescue (EarlyPrice graphShape)
open Research6970.Height2313.Lower6960.Prefix6969Early (Exit settle extra_eq UniformAllowed)
open _root_.Lower6960 _root_.Research6969 Research6966
open scoped Classical BigOperators

structure NearCase (a l u w : ℕ) where
  main : Research6970.Height2313.Lower6960.Prefix6969Main.Plan
  mp : Pricing
  valid : main.Valid
  mainPrice : mp.Valid main Band.near
  mainSource : main.Sources 2326 2335 Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank 128637 a l w
  rescue : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan
  rp : EarlyPrice
  rescueSource : rescue.Sources 2326 2335
  rescuePrice : rp.Valid rescue Band.near
  rdegree : rescue.degree = a
  rshape : rescue.primeShape = graphShape a u
  rseed : rescue.seedFloor = l
  rfloor : rescue.physicalFloor ≤ max w ((131071 - 2335) * a - 1)
  exit : Exit
  checks : exit.Valid main rescue rp
  mainFee : ℕ
  mainBill : Research6970.Height2313.Lower6960.Prefix6969Pair.MainAllowance main mp Band.near mainFee

def NearCase.fee {a l u w} (c : NearCase a l u w) : ℕ :=
  c.mainFee + c.rp.fee + c.exit.extra Band.near c.rp

theorem NearCase.run {a l u w : ℕ} (c : NearCase a l u w)
    {u₀ del} {M : Model u₀ del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2326 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2335)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (known : PrefixRows.Common (evaluated Crt (word M) Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (Research6970.Height2313.Lower6960.Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (slope : G.natDegree = 1) (degree : jetDegree G = a) (nonlinear : 2 ≤ a)
    (seed : l ≤ seedDegree G) (upper : seedDegree G ≤ u)
    (floor : w ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw) :
    Nonempty (_root_.Lower6960.Prefix6969Early.Packet F Crt c.fee (c.mp.retainedCredit 0) (c.mp.retainedCredit 1 + c.mp.retainedCredit 2)
      c.exit.mDegree c.exit.mWidth) := by
  have caps : RowCaps G c.rescue.primeShape := by
    rw [c.rshape]
    intro j i hn
    have h : G.coeff j ≠ 0 := fun eq => hn (by simp [eq])
    exact ⟨(K1_14_2_2_2_1.jetDegree_le G a).mp degree.le j i hn,
      (le_natDegree_of_ne_zero h).trans slope.le,
      (K1_14_2_2_2_1.seedDegree_le G u).mp upper j i⟩
  have base := HelperWeightCap.weight_lower phys known.1.ne_zero (131071 - M.overhead.toNat) (by omega)
  rw [degree, slope] at base
  have endpoint : 128736 ≤ 131071 - M.overhead.toNat := by omega
  have mul := Nat.mul_le_mul_right a endpoint
  have nativeFloor : (131071 - 2335) * a - 1 ≤ RawPhysicalDegree.weight
      (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by omega
  exact settle F Crt c.valid c.mainPrice c.mainBill c.mainSource c.rescueSource c.rescuePrice
    c.exit c.checks (by decide) lo hi noPole residues phys
    (_root_.Lower6960.Prefix6969MiddleTransfer.prime_of_irred known.1) slope known.2.2.1 caps known
    (degree.symm ▸ nonlinear) degree.ge seed floor
    (c.rdegree.symm ▸ degree.ge) (c.rseed.symm ▸ seed) (c.rfloor.trans (max_le floor nativeFloor))

def NearCase.uniform {a l u w : ℕ} (c : NearCase a l u w) : Prop :=
  c.exit.mDegree ≤ _root_.Lower6960.Prefix6969Early.nearGrade ∧ c.exit.mWidth ≤ 6143 ∧
    c.fee + (_root_.Lower6960.Prefix6969Early.nearOrd - c.mp.retainedCredit 0) * c.exit.mDegree +
      (1810000000000 - (c.mp.retainedCredit 1 + c.mp.retainedCredit 2)) * c.exit.mWidth ≤ 237500000000000000

end
end Koala6971.Band2327.Early
