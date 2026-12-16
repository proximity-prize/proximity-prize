import ProximityPrize.SubmissionLower.MiddleHistoryData6990
import ProximityPrize.SubmissionLower.MiddleHistory6990
import ProximityPrize.SubmissionLower.HistoryTiers6990

/-!
Aggregate bounds on actual second-window survivors. The weighted and layer
estimates are adapted from gunjoh001's Apache-2.0 submission
8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
-/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.WideRows6990
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14_1 (CRTLift PoleData)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass mass_mono Active dual)
open Lower6960.Far6978RescueGeometry (Model Family word)
open P1_7_4 (massQ)
open Layer89.Ninety.Dir.History6990
open WideData (Ext)
open scoped Classical

abbrev massBank (i : Fin 25) : Layer89.Ninety.Bank :=
  ⟨helperBank (helperIndex (.inl i)),(helperShape (helperIndex (.inl i))).U⟩

private def tierStages : List (Fin 25) := [6,8,11,20,21,22,23,24]

private def tierCap (i : Fin 25) : Fin 4 → ℕ :=
  match i.val with
  | 6 => H1.cap6.get
  | 8 => H2.cap8.get
  | 11 => H2.cap11.get
  | 20 => H3.cap20.get
  | 21 => H3.cap21.get
  | 22 => H4.cap22.get
  | 23 => H4.cap23.get
  | 24 => H4.cap24.get
  | _ => fun _ => 0

def previous (i : Fin 25) : Fin 25 := ⟨i.val-1,(Nat.sub_le ..).trans_lt i.isLt⟩

private def rates (i : Fin 25) (k : Fin 4) : ℕ × ℕ × ℕ :=
  match i.val,k.val with
  | 1,0 => (3,1,4)
  | 2,0 => (7,1,16)
  | 5,0 | 5,1 | 5,2 => (9,1,25)
  | _,_ => (0,0,0)

private def Weighted (i : Fin 25) (k : Fin 4) : Prop :=
  let (a,b,d) := rates i k
  Weighted82.validRate (order (.inl i)) k a b d ∧
    Weighted82.bound (shape (.inl i)) (movingShape (.inl i)) k
      ((a : ℚ)/d) ((b : ℚ)/d) < ((history i k + 1 : ℕ) : ℚ)

private instance (i : Fin 25) (k : Fin 4) : Decidable (Weighted i k) := by
  unfold Weighted
  rcases rates i k with ⟨a,b,d⟩
  dsimp only
  unfold Weighted82.validRate
  infer_instance

private theorem history_check (i : Fin 25) (k : Fin 4) :
    history (previous i) k ≤ history i k ∨ Weighted i k ∨
      (i ∈ tierStages ∧ tierCap i k ≤ history i k) := by
  fin_cases i <;> fin_cases k <;> decide +kernel

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K} {F : Family M Γ}
  {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}

theorem Initial.kept_geom (ini : Initial R) {n : ℕ} {J : Ideal Ambient} (mem : J ∈ ini.kept n) :
    Active J ∧ dual J ∧ J.height = 2 ∧ R.Clean J :=
  ini.parent_geom J (mem_filter.mp mem).1

theorem Initial.kept_pass (ini : Initial R) {n : ℕ} {J : Ideal Ambient} (mem : J ∈ ini.kept n)
    (i : Fin 25) (pos : 0 < i.val) (le : i.val ≤ n) : R.StagePass i J :=
  (mem_filter.mp mem).2 i pos le

private theorem Initial.weighted (ini : Initial R) (i : Fin 25) (pos : 0 < i.val) (k : Fin 4)
    (good : Weighted i k) : mass (ini.kept i.val) k ≤ history i k := by
  let e : Ext := .inl i
  let slot := R.slot (helperIndex e)
  rcases eq : rates i k with ⟨a,b,d⟩
  unfold Weighted at good
  rw [eq] at good
  obtain ⟨rate,cap⟩ := good
  have h := Weighted82.stageBound (shape e) (movingShape e) (order e) k a b d rate
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (R.free e) (R.moving e)
    (shape_small e) (by fin_cases i <;> decide) (slot.free_ne e) (pow_ne_zero _ slot.helper_ne)
    (slot.free_caps e) (slot.moving_caps e) (slot.no_moving e) (R.fixedFree e) (R.fixedMoving i)
    (ini.kept i.val) (fun _ mem => (ini.kept_geom mem).2.1) (by
      intro J mem
      have geo := ini.kept_geom mem
      have passes := (ini.kept_pass mem i pos le_rfl).1
      exact ⟨geo.1,passes.2.2,geo.2.2.2.1 e,geo.2.2.2.2 i,passes.1,passes.2.1⟩)
  have lt : ((mass (ini.kept i.val) k : ℕ) : ℚ) < ((history i k + 1 : ℕ) : ℚ) :=
    h.trans_lt cap
  have ltNat : mass (ini.kept i.val) k < history i k + 1 := by exact_mod_cast lt
  omega

private theorem Initial.tier_control (ini : Initial R) (i : Fin 25) (pos : 0 < i.val)
    (needed : needExtra i) (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (k : Fin 4) {qm : ℕ} {p1 p2 : Layer89.Ninety.Dir.OrdinaryRow} {N : ℕ}
    (fit : (massBank i).Fit qm) (iniOrder : helperOrder (helperIndex (.inl i)) ≤ qm)
    (ord : Layer89.Ninety.Dir.OrdinaryOK (massBank i) qm p1 p2)
    (ticket : Layer89.Ninety.Dir.Ledger (massBank i) (helperOrder (helperIndex (.inl i))) qm
      es k (order (.inl i)) (shape (.inl i)) N) :
    mass (ini.kept i.val) k ≤ N := by
  let e : Ext := .inl i
  let slot := R.slot (helperIndex e)
  let S := ini.kept i.val
  have extra (J : Ideal Ambient) (mem : J ∈ S) := (ini.kept_pass mem i pos le_rfl).2.1 needed
  have good : P3_7_1.BankOK (massBank i).base :=
    WideHelper6990.bank_ok (helperIndex e)
  have stage : Layer89.Stage S (R.free e) (massBank i).shape :=
    Layer89.makeStage (fun _ mem => ⟨(ini.kept_geom mem).1,(ini.kept_geom mem).2.1⟩)
      (by fin_cases i <;> decide) (slot.free_ne e) (slot.free_caps e) (shape_small e)
      (R.fixedFree e) (fun _ mem => (ini.kept_geom mem).2.2.2.1 e) (fun J mem => (extra J mem).2.1)
  have basis : Layer89.Ninety.Dir.Basis (R.free e) Crt (word M) (massBank i)
      (fun _ => (massBank i).side) (helperOrder (helperIndex e)) es := by
    refine ⟨⟨0,0,0⟩,by simp [es],1,good,lo,hi,Nat.succ_pos _,one_ne_zero,
      isRelPrime_one_left,⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,?_⟩
    intro U sub W lt Q mem
    simp
  have holds : Layer89.Ninety.Dir.Holds S (R.free e) Crt (word M) (massBank i)
      (helperOrder (helperIndex e)) es (R.helper (helperIndex e)) :=
    ⟨basis,stage,slot.free_ne e,R.helper_caps _ _ slot.helper_mem,
      Layer89.lower_moving (slot.no_moving e) (copies_pos e),
      (fun J mem => (extra J mem).1),fun J mem => (extra J mem).2.2⟩
  exact holds.limit (slot.free_caps e) (show order e < p by fin_cases i <;> decide)
    (fun _ mem => (ini.kept_pass mem i pos le_rfl).1.1) fit iniOrder ord ticket

private theorem Initial.tier_mass (ini : Initial R) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619) (i : Fin 25) (whereTier : i ∈ tierStages) (k : Fin 4) :
    mass (ini.kept i.val) k ≤ tierCap i k := by
  simp only [tierStages,List.mem_cons,List.not_mem_nil,or_false] at whereTier
  rcases whereTier with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ini.tier_control 6 (by decide) (Or.inr (Or.inl rfl)) lo hi k (by decide) (by decide)
      H1.ordinary_ok (H1.ledger6 k)
  · exact ini.tier_control 8 (by decide) (Or.inl (by decide)) lo hi k (by decide) (by decide)
      H2.ordinary_ok (H2.ledger8 k)
  · exact ini.tier_control 11 (by decide) (Or.inl (by decide)) lo hi k (by decide) (by decide)
      H2.ordinary_ok (H2.ledger11 k)
  · exact ini.tier_control 20 (by decide) (Or.inl (by decide)) lo hi k (by decide) (by decide)
      H3.ordinary_ok (H3.ledger20 k)
  · exact ini.tier_control 21 (by decide) (Or.inl (by decide)) lo hi k (by decide) (by decide)
      H3.ordinary_ok (H3.ledger21 k)
  · exact ini.tier_control 22 (by decide) (Or.inr (Or.inr (by decide))) lo hi k (by decide) (by decide)
      H4.ordinary_ok (H4.ledger22 k)
  · exact ini.tier_control 23 (by decide) (Or.inr (Or.inr (by decide))) lo hi k (by decide) (by decide)
      H4.ordinary_ok (H4.ledger23 k)
  · exact ini.tier_control 24 (by decide) (Or.inr (Or.inr (by decide))) lo hi k (by decide) (by decide)
      H4.ordinary_ok (H4.ledger24 k)

theorem Initial.history_bound (ini : Initial R) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619) (n : ℕ) (hn : n < 25) (k : Fin 4) :
    mass (ini.kept n) k ≤ history ⟨n,hn⟩ k := by
  induction n with
  | zero =>
    have le : ini.kept 0 ⊆ ini.rank ∪ ini.parents :=
      (filter_subset _ _).trans subset_union_right
    exact (mass_mono le k).trans (ini.fits k)
  | succ n ih =>
    let i : Fin 25 := ⟨n+1,hn⟩
    rcases history_check i k with follows | weighted | ⟨isTier,cap⟩
    · have prev : previous i = ⟨n,by omega⟩ := Fin.ext (by simp [previous,i])
      rw [prev] at follows
      exact ((mass_mono (ini.kept_anti (Nat.le_succ n)) k).trans (ih (by omega))).trans follows
    · exact ini.weighted i (by change 0 < n+1; omega) k weighted
    · exact (ini.tier_mass lo hi i isTier k).trans cap

theorem Initial.final_degree (ini : Initial R) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619) : mass ini.final 0 ≤ 309 :=
  (mass_mono (filter_subset _ _) 0).trans ((ini.history_bound lo hi 24 (by decide) 0).trans (by decide +kernel))

#print axioms Initial.history_bound
#print axioms Initial.final_degree

end
end Koala6978.Band78A1.WideRows6990
