import ProximityPrize.SubmissionLower.Band2351_ZCoverFast
import ProximityPrize.SubmissionLower.Band2351_ZFastHist
import ProximityPrize.SubmissionLower.Band2351_ZFastPrice
import ProximityPrize.SubmissionLower.Band2351_ZNativeAffineTariff
import ProximityPrize.SubmissionLower.Band2351_ZPack0558
import ProximityPrize.SubmissionLower.Band2351_ZPack0559
import ProximityPrize.SubmissionLower.Band2351_ZPack0589
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap
import ProximityPrize.SubmissionLower.R6966ProofPhysicalHelperTariff

set_option Elab.async true
-- merged module: Band2351_ZPack0590
section
set_option Elab.async true

namespace B2351

set_option Elab.async true





-- Source: Research6969.PrefixMiddleTransfer
section Z6969Source0684
set_option autoImplicit true
set_option Elab.async true
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.Prefix6969MiddleTransfer
open _root_.Lower6960
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet Equation jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open Far6969RescueGeometry (Model Family OnSurface word)
open Prefix6969Main (Pricing Band)
open Prefix6969Rescue (EarlyPrice graphShape)
open _root_.Research6969 B2351.Research6969 _root_.Research6966 B2351.Research6966
open scoped Classical BigOperators

abbrev fee : ℕ := 231489655095942611
abbrev ordCredit : ℕ := 131528572298280
abbrev seedCredit : ℕ := 1592972508796
abbrev grade : ℕ := 342
abbrev width : ℕ := 6105

structure Packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) where
  paid : Finset K
  parents : Finset Surface
  projected : Equation
  project : JointProjection.Product parents projected
  geo : ∀ q∈parents,Parent q
  terminal : ∀ q∈parents,TerminalBanks.Pass Crt (word M) 179672 Research6969.SpreadCatalogue.shape q
  degree_cap : projected.natDegree ≤ grade
  seed_cap : K1_14_4.seedDegree projected ≤ width
  bill : paid.card+ordCredit*projected.natDegree+seedCredit*K1_14_4.seedDegree projected≤fee
  cover : ∀ z∈Γ,z∈paid ∨ ∃q∈parents,OnSurface F q z

private theorem cap_nat {n k : ℕ} {q : ℚ}
    (cap : (n : ℚ) ≤ q) (rounded : q < (k : ℚ)+1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast cap.trans_lt rounded

structure Budget (mp : Pricing) (rp : EarlyPrice) where
  mDegree : ℕ
  mWidth : ℕ
  rDegree : ℕ
  rWidth : ℕ
  marked : Bool

def Budget.extra {mp rp} (b : Budget mp rp) : ℕ :=
  if b.marked then
    (JointLedger.coefficient b.rDegree-rp.credit 1)*b.rWidth+2*b.rDegree^2
  else
    (JointRouted.seedWeight 133804 rp.seed^2-rp.credit 0)*b.rDegree+
    (2*JointRouted.seedWeight 133804 rp.seed*JointRouted.ordWeight 133804 (rp.degree-1)-rp.credit 1)*b.rWidth

def Budget.adjust {mp rp} (b : Budget mp rp) : ℕ :=
  (ordCredit-mp.retainedCredit 0)*b.mDegree+(seedCredit-mp.retainedCredit 1)*b.mWidth

structure Budget.Valid {mp rp} (b : Budget mp rp) (main : Prefix6969Main.Plan)
    (rescue : Prefix6969Rescue.Plan) : Prop where
  mDegree : main.history main.last 0 < (b.mDegree : ℚ)+1
  mWidth : main.history main.last 1 < (b.mWidth : ℚ)+1
  rDegree : rescue.history rp.stop 0 < (b.rDegree : ℚ)+1
  rWidth : rescue.history rp.stop 1 < (b.rWidth : ℚ)+1
  grade : b.mDegree ≤ grade
  width : b.mWidth ≤ width
  tame : b.marked=true → b.rDegree<64 ∧ (2*b.rDegree-1)*b.rWidth<p
  fee : mp.fee+rp.fee+b.extra+b.adjust≤fee

end
end Lower6960.Prefix6969MiddleTransfer
end Z6969Source0684




-- Source: Research6969.PrefixNearLowWeight
section Z6969Source0688
set_option autoImplicit true
set_option Elab.async true
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.Prefix6969Early
open _root_.Lower6960
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (Jet jetAt L)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct nodeL)
open Far6969RescueGeometry (Model Family)
open _root_.Research6966 B2351.Research6966

abbrev lowFee : ℕ := 21000000000000000
abbrev seed (i : Fin 56) : ℕ := i.val+1
def threshold (i : Fin 56) : ℕ :=
  ![308035,308026,308012,307992,307967,307936,307899,307857,307809,307755,307696,307631,307560,307484,307402,307312,307214,307110,307001,306885,306764,306637,306503,306364,306219,306068,305911,305748,305580,305405,305224,305038,304845,304647,304443,304233,304016,303794,303566,303332,303093,302847,302595,302338,302074,301805,301529,301248,300961,300668,300369,300064,299753,299436,299114,298785] i
private def votes (i : Fin 56) : ℕ := 179672-(threshold i-1-128483)
private def bad (i : Fin 56) : ℕ := 3*(seed i+p*seed i)
private def upper (i : Fin 56) : ℕ :=
  ((262144-179672)*((2*133658-1)*seed i)+179672)^2/(179672-133658)^2

private theorem receipt (i : Fin 56) :
    0<votes i ∧ bad i≤lowFee ∧ 262144*upper i≤(lowFee-bad i)*votes i := by
  fin_cases i <;> decide +kernel

private theorem per_node {d : ℕ} (hd : d≤133658) (i : Fin 56) :
    ((262144-179672)*((2*d-1)*seed i)+(179672-d))^2/(179672-d)^2≤upper i := by
  have power:(2*d-1)*seed i≤(2*133658-1)*seed i:=Nat.mul_le_mul_right _ (by omega)
  have top:(262144-179672)*((2*d-1)*seed i)+(179672-d)≤
      (262144-179672)*((2*133658-1)*seed i)+179672 :=
    Nat.add_le_add (Nat.mul_le_mul_left _ power) (Nat.sub_le ..)
  have bottom:(179672-133658)^2≤(179672-d)^2:=Nat.pow_le_pow_left (by omega) 2
  exact (Nat.div_le_div_right (Nat.pow_le_pow_left top 2)).trans
    (Nat.div_le_div_left bottom (by decide))

/-- Count all marks of the original quadratic helper in the low physical
weight interval directly on the production word family. -/
theorem low_quadratic_count {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T⊆Γ)
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (lo : 2490≤M.overhead.toNat) (hi : M.overhead.toNat≤2587)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈T,MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (ns : G.natDegree=1) (quad : K1_14_2_2_2_1.jetDegree G=2) (i : Fin 56)
    (cap : K1_14_2_2_2_1.seedDegree G≤seed i)
    (low : RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw<threshold i)
    (root : ∀ γ∈T,jetAt G (M.label γ) (F.scalar γ)=0) :
    T.card≤lowFee := by
  let h := M.overhead.toNat
  let d : ℕ := 131071+h
  let W := RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw
  let v := 179672-(W-(131071-h-1))
  have hp : 0<h := by omega
  have hs : h≤131070 := by omega
  have hd : d≤133658 := by dsimp [d,h]; omega
  have sw : seed i≤56 := by have := i.isLt; dsimp [seed]; omega
  have nodes (j : I) : (poleProduct D).eval (algebraMap K L (K1.node j))≠0 := by
    rw [poleProduct,eval_mul]
    exact mul_ne_zero (noPole 0 j) (noPole 1 j)
  have height : 131071+M.overhead≤(d:ℤ) := by dsimp [d,h]; push_cast; omega
  have cnt := PhysicalHelperTariff.price F sub hp hs phys prime ns quad (seed i) d
    ((K1_14_2_2_2_1.seedDegree_le G (seed i)).mp cap) (by change 3*seed i<2130706433; omega)
    height le_rfl (hd.trans_lt (by decide)) (hd.trans_lt (by decide)) nodes residues root
  rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)] at cnt
  change T.card*v≤bad i*v+262144*
    (((262144-179672)*((2*d-1)*seed i)+(179672-d))^2/(179672-d)^2) at cnt
  have vv : votes i≤v := by
    unfold votes v W
    dsimp [h]
    omega
  obtain ⟨pos,feeFit,paid⟩ := receipt i
  have bill : 262144*(((262144-179672)*((2*d-1)*seed i)+(179672-d))^2/(179672-d)^2)
      ≤(lowFee-bad i)*v :=
    (Nat.mul_le_mul_left _ (per_node hd i)).trans
      (paid.trans (Nat.mul_le_mul_left _ vv))
  apply Nat.le_of_mul_le_mul_right _ (pos.trans_le vv)
  apply cnt.trans
  calc
   _ ≤ bad i*v+(lowFee-bad i)*v := Nat.add_le_add_left bill _
   _ = _ := by rw [←Nat.add_mul,Nat.add_sub_of_le feeFit]

end
end Lower6960.Prefix6969Early
end Z6969Source0688


-- Source: Research6969.PrefixMainHeightFast
section Z6969Source0690
set_option autoImplicit true
set_option Elab.async true
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Lower6960.Prefix6969Main.Pricing
open _root_.Lower6960
noncomputable section

open K1 (p)

private def ratio (a : ℕ) : ℚ := (a : ℚ) / ((p+1 : ℕ) : ℚ)
private def slope (b : Band) : ℚ := 2*(1+2*b.lambda)
private def constant (b : Band) : ℚ := b.mu-(1+2*b.lambda)

def quadratic (b : Band) (a : ℕ) : ℚ := ratio a * slope b
def linear (b : Band) (a : ℕ) : ℚ := slope b - ratio a * constant b

private def raw (b : Band) (a : ℕ) (g : ℚ) : ℚ :=
  (1-ratio a*g)*(slope b*g+constant b)

private theorem unit_eq (b : Band) (g : ℕ) :
    b.curveUnit g = slope b*(g : ℚ)+constant b := by
  cases b
  · change (2*(g:ℚ)-1)*(1+2*Prefix6969Rates.density*Prefix6969Rates.endpointDegree)+
      Prefix6969Wide.mu = _
    unfold slope constant Band.lambda Band.mu Prefix6969Rates.density
    norm_num [Band.last, Prefix6969Rates.endpointDegree, Prefix6969Wide.mu, Prefix6969Rates.siteRatio]; ring
  · change (2*(g:ℚ)-1)*(1+2*Prefix6969MiddleRates.density*Prefix6969MiddleRates.endpointDegree)+
      Prefix6969Middle.mu = _
    unfold slope constant Band.lambda Band.mu Prefix6969MiddleRates.density
    norm_num [Band.last, Prefix6969MiddleRates.endpointDegree, Prefix6969Middle.mu, Prefix6969MiddleRates.siteRatio]; ring

private theorem unit_nonneg (b : Band) {g : ℕ} (pg : 0 < g) :
    0 ≤ b.curveUnit g := by
  rw [unit_eq]
  have h : (1 : ℚ) ≤ g := by exact_mod_cast pg
  have l : 0 ≤ 1 + 2*b.lambda := by linarith [b.lambda_nonneg]
  unfold slope constant
  have m : 0 ≤ (2*(g:ℚ)-1)*(1+2*b.lambda) :=
    mul_nonneg (by linarith only [h]) l
  linarith only [m, b.mu_nonneg]

private theorem raw_difference (b : Band) (a : ℕ) (g k : ℚ) :
    raw b a g - raw b a k = (g-k)*(linear b a - quadratic b a*(g+k)) := by
  unfold raw linear quadratic
  ring

private theorem fold_bound {r : ℚ} (hr : 0 ≤ r) (l : List ℚ) (h : ∀ z∈l,z ≤ r) :
    l.foldr max 0 ≤ r := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    exact max_le (h _ (List.mem_cons_self ..)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

/-- Three scalar inequalities at the discrete maximum bound all 80 rates. -/
theorem height_from_critical (b : Band) (a k h : ℕ)
    (pk : 0 < k) (_kl : k ≤ 80)
    (left : k=1 ∨ 0 ≤ linear b a - quadratic b a*(2*(k:ℚ)-1))
    (right : k=80 ∨ linear b a - quadratic b a*(2*(k:ℚ)+1) ≤ 0)
    (top : max 0 (1-(a:ℚ)*k/((p+1:ℕ):ℚ)) * b.curveUnit k ≤ h) :
    heightBound b a ≤ h := by
  have qa : 0 ≤ quadratic b a := by
    unfold quadratic ratio slope
    have l := b.lambda_nonneg
    positivity
  have rawTop : raw b a k ≤ h := by
    have q := mul_le_mul_of_nonneg_right
      (le_max_right 0 (1-(a:ℚ)*k/((p+1:ℕ):ℚ))) (unit_nonneg b pk)
    rw [unit_eq] at q
    apply le_trans _ (q.trans (by simpa only [unit_eq] using top))
    unfold raw ratio
    rw [div_mul_eq_mul_div]
  have point (g : ℕ) (pg : 0 < g) (hg : g ≤ 80) : raw b a g ≤ raw b a k := by
    have nd : raw b a g - raw b a k ≤ 0 := by
      rw [raw_difference]
      rcases lt_trichotomy g k with gl | eq | gr
      · have glq : (g:ℚ) ≤ (k:ℚ)-1 := by
          have gnext : g+1 ≤ k := gl
          have gn : (g:ℚ)+1 ≤ k := by exact_mod_cast gnext
          linarith
        have before := left.resolve_left (by omega)
        refine mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_
        have m := mul_le_mul_of_nonneg_left (show (g:ℚ)+k ≤ 2*(k:ℚ)-1 by linarith) qa
        linarith only [m, before]
      · rw [eq, sub_self, zero_mul]
      · have grq : (k:ℚ)+1 ≤ (g:ℚ) := by exact_mod_cast (show k+1 ≤ g from gr)
        have after := right.resolve_left (by omega)
        refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
        have m := mul_le_mul_of_nonneg_left (show 2*(k:ℚ)+1 ≤ (g:ℚ)+k by linarith) qa
        linarith only [m, after]
    linarith only [nd]
  unfold heightBound
  refine fold_bound (Nat.cast_nonneg _) _ ?_
  intro g mem
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
  have ip : 0 < i+1 := Nat.succ_pos _
  have il : i+1 ≤ 80 := List.mem_range.mp hi
  have nonneg := unit_nonneg b ip
  change max 0 (1-(a:ℚ)*(i+1:ℕ)/((p+1:ℕ):ℚ)) * b.curveUnit (i+1) ≤ h
  rw [max_mul_of_nonneg _ _ nonneg, zero_mul]
  apply max_le (Nat.cast_nonneg _)
  have cmp := (point _ ip il).trans rawTop
  unfold raw ratio at cmp
  rw [div_mul_eq_mul_div] at cmp
  simpa only [unit_eq] using cmp


def CriticalHeight (b : Band) (a k h : ℕ) : Prop :=
  0 < k ∧ k ≤ 80 ∧
    (k = 1 ∨ 0 ≤ linear b a - quadratic b a * (2*(k:ℚ)-1)) ∧
    (k = 80 ∨ linear b a - quadratic b a * (2*(k:ℚ)+1) ≤ 0) ∧
    max 0 (1-(a:ℚ)*k/((p+1:ℕ):ℚ)) * b.curveUnit k ≤ h

instance (b : Band) (a k h : ℕ) : Decidable (CriticalHeight b a k h) := by
  unfold CriticalHeight
  infer_instance

def CriticalTable (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ) : Prop :=
  ∀ i : Fin s.count, CriticalHeight b (x.degreeRate i) (ks.getD i 0) (x.heightRate i)

instance (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ) :
    Decidable (CriticalTable b x s ks) := by
  unfold CriticalTable
  infer_instance

theorem height_from_table (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ)
    (h : CriticalTable b x s ks) (i : Fin s.count) :
    heightBound b (x.degreeRate i) ≤ (x.heightRate i : ℚ) := by
  obtain ⟨lo, hi, left, right, top⟩ := h i
  exact height_from_critical _ _ _ _ lo hi left right top

end
end Lower6960.Prefix6969Main.Pricing
end Z6969Source0690


end B2351

end

-- merged module: Band2351_LowWeight
section
set_option Elab.async true
set_option autoImplicit true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-!
# Low-Weight Quadratic Tariff on `[2351, 2428]` (`Band2351_LowWeight`)

Bounds the zero locus of any quadratic prime seed `G` (`deg_z = 1`, `jetDegree G = 2`,
`seedDegree G ≤ seed i`) whose physical weight lies strictly below `threshold i`, uniformly
for all `2351 ≤ M.overhead.toNat ≤ 2428`: `T.card ≤ lowFee` (`21.0 Q`).
-/

namespace Koala6976.Band2351.LowWeight
open B2351
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet jetAt L)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.B2351.Lower6960.Far6969RescueGeometry (Model Family)
open _root_.B2351.Lower6960.Prefix6969Early (seed threshold lowFee)
open _root_.Lower6960 Research6966
open scoped Classical BigOperators

private def lowVotes (i : Fin 56) : ℕ := 179672 - (threshold i - 1 - 128642)
private def lowBad (i : Fin 56) : ℕ := 3 * (seed i + p * seed i)
private def lowUpper (i : Fin 56) : ℕ :=
  ((262144 - 179672) * ((2 * 133499 - 1) * seed i) + 179672) ^ 2 / (179672 - 133499) ^ 2

private theorem lowReceipt (i : Fin 56) :
    0 < lowVotes i ∧ lowBad i ≤ lowFee ∧ 262144 * lowUpper i ≤ (lowFee - lowBad i) * lowVotes i := by
  fin_cases i <;> decide +kernel

private theorem lowPerNode {d : ℕ} (hd : d ≤ 133499) (i : Fin 56) :
    ((262144 - 179672) * ((2 * d - 1) * seed i) + (179672 - d)) ^ 2 / (179672 - d) ^ 2 ≤ lowUpper i := by
  have power : (2 * d - 1) * seed i ≤ (2 * 133499 - 1) * seed i := Nat.mul_le_mul_right _ (by omega)
  have top : (262144 - 179672) * ((2 * d - 1) * seed i) + (179672 - d) ≤
      (262144 - 179672) * ((2 * 133499 - 1) * seed i) + 179672 :=
    Nat.add_le_add (Nat.mul_le_mul_left _ power) (Nat.sub_le ..)
  have bottom : (179672 - 133499) ^ 2 ≤ (179672 - d) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact (Nat.div_le_div_right (Nat.pow_le_pow_left top 2)).trans (Nat.div_le_div_left bottom (by decide))

theorem low_count {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (ns : G.natDegree = 1) (quad : jetDegree G = 2) (i : Fin 56)
    (cap : seedDegree G ≤ seed i)
    (low : RawPhysicalDegree.weight (131071 - M.overhead.toNat)
      (131071 - M.overhead.toNat - 1) phys.raw < threshold i)
    (root : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ lowFee := by
  let h := M.overhead.toNat
  let d : ℕ := 131071 + h
  let W := RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw
  let v := 179672 - (W - (131071 - h - 1))
  have hp : 0 < h := by omega
  have hs : h ≤ 131070 := by omega
  have hd : d ≤ 133499 := by dsimp [d, h]; omega
  have sw : seed i ≤ 56 := by have := i.isLt; dsimp [seed]; omega
  have nodes (j : I) : (poleProduct D).eval (algebraMap K L (K1.node j)) ≠ 0 := by
    rw [poleProduct, eval_mul]; exact mul_ne_zero (noPole 0 j) (noPole 1 j)
  have height : 131071 + M.overhead ≤ (d : ℤ) := by dsimp [d, h]; push_cast; omega
  have cnt := PhysicalHelperTariff.price F sub hp hs phys prime ns quad (seed i) d
    ((K1_14_2_2_2_1.seedDegree_le G (seed i)).mp cap) (by change 3 * seed i < 2130706433; omega)
    height le_rfl (hd.trans_lt (by decide)) (hd.trans_lt (by decide)) nodes residues root
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)] at cnt
  change T.card * v ≤ lowBad i * v + 262144 *
    (((262144 - 179672) * ((2 * d - 1) * seed i) + (179672 - d)) ^ 2 / (179672 - d) ^ 2) at cnt
  have vv : lowVotes i ≤ v := by unfold lowVotes v W; dsimp [h]; omega
  obtain ⟨pos, feeFit, paid⟩ := lowReceipt i
  have bill : 262144 * (((262144 - 179672) * ((2 * d - 1) * seed i) + (179672 - d)) ^ 2 / (179672 - d) ^ 2)
      ≤ (lowFee - lowBad i) * v :=
    (Nat.mul_le_mul_left _ (lowPerNode hd i)).trans (paid.trans (Nat.mul_le_mul_left _ vv))
  apply Nat.le_of_mul_le_mul_right _ (pos.trans_le vv)
  apply cnt.trans
  calc _ ≤ lowBad i * v + (lowFee - lowBad i) * v := Nat.add_le_add_left bill _
       _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le feeFit]

end
end Koala6976.Band2351.LowWeight

end
