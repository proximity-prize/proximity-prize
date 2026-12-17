/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixWeighted93
import ProximityPrize.SubmissionLower.SuffixHistory93
/- Suffix filtration on prepared rows. From the private q280 construction and
   gunjoh001 8991a39f, Apache-2.0. Codex GPT-6. -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978.Band78A1.SuffixRows93
noncomputable section
open K1 (I K)
open K1_14_1 (CRTLift PoleData)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass orderOn)
open K1_14_2_2R (chainCompatible)
open H4Late93 (Model Family word)
open SuffixHistory93 (Kept Evidence Early)
open SuffixTickets93 (history)
open scoped Classical
variable {u : P1.Words} {deleted : Finset I} {M : Model u deleted} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {S : Kept}

abbrev target (i : Fin 25) : Layer89.SuffixTier93.Bank :=
  let b := helperBank (helperIndex (.inl i))
  ⟨b,b.shape.U⟩

def Boosted (R : Rows F Crt) (S : Kept) (i : Fin 25) : Prop :=
  Ready R (S i) i ∧ ∀ J ∈ S i,
    orderOn J (R.helper (helperIndex (.inl i))) (helperOrder (helperIndex (.inl i))) ∧
    chainCompatible (R.free (.inl i)) (R.free (.inl i)) J ∧
    Layer89.SuffixTier93.Dir.Reserve Crt (word M) (target i).shape J

private theorem staged (R : Rows F Crt) (i : Fin 25) (ok : Boosted R S i) :
    Layer89.Stage (S i) (R.free (.inl i)) (target i).shape := by
  let e : WideData.Ext := .inl i
  let sl := R.slot (helperIndex e)
  exact Layer89.makeStage (fun J m => ⟨(ok.1 J m).1,(ok.1 J m).2.1⟩)
    (by fin_cases i <;> decide) (sl.free_ne e) (sl.free_caps e) (shape_small e)
    (R.fixedFree e) (fun J m => (ok.1 J m).2.2.1.1 e) (fun J m => (ok.2 J m).2.1)

private theorem early (R : Rows F Crt) (lo : 2412 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2669) (i : Fin 25) (ok : Boosted R S i)
    (good : P3_7_1.BankOK (target i).base) :
    Early S Crt (word M) i (target i) (helperOrder (helperIndex (.inl i))) := by
  let e : WideData.Ext := .inl i
  let sl := R.slot (helperIndex e)
  refine ⟨R.free e,R.helper (helperIndex e),⟨?_,staged R i ok,sl.free_ne e,
    R.helper_caps _ _ sl.helper_mem,Layer89.lower_moving (sl.no_moving e) (copies_pos e),
    (fun J m => (ok.2 J m).1),(fun J m => (ok.2 J m).2.2)⟩,
    sl.free_caps e,fun J m => (ok.1 J m).2.2.2.1⟩
  refine ⟨⟨0,0,0⟩,List.mem_singleton.mpr rfl,1,good,lo,hi,Nat.succ_pos _,one_ne_zero,
    isRelPrime_one_left,⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,?_⟩
  intro U sub W lt Q mem
  simp

theorem all_history (R : Rows F Crt) (lo : 2412 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2669) (anti : Antitone S)
    (start : ∀ k, mass (S 0) k ≤ history 0 k)
    (ready : ∀ i ∈ ([1,2,5] : List (Fin 25)), Ready R (S i) i)
    (boost : ∀ i ∈ ([6,8,11,20,21,22,23,24] : List (Fin 25)), Boosted R S i) :
    ∀ i k, mass (S i) k ≤ history i k := by
  obtain ⟨a,b,c⟩ := opening R (S := S) (ready 1 (by decide)) (ready 2 (by decide)) (ready 5 (by decide))
  refine SuffixHistory93.history_bound (Crt := Crt) (word := word M) ?_ anti
  exact ⟨start,a,b,c,
    early R lo hi 6 (boost 6 (by decide)) (SuffixHelper93.bank_ok 1),
    early R lo hi 8 (boost 8 (by decide)) (SuffixHelper93.bank_ok 2),
    early R lo hi 11 (boost 11 (by decide)) (SuffixHelper93.bank_ok 2),
    early R lo hi 20 (boost 20 (by decide)) (SuffixHelper93.bank_ok 3),
    early R lo hi 21 (boost 21 (by decide)) (SuffixHelper93.bank_ok 3),
    early R lo hi 22 (boost 22 (by decide)) H4Helper93.bank_ok,
    early R lo hi 23 (boost 23 (by decide)) H4Helper93.bank_ok,
    early R lo hi 24 (boost 24 (by decide)) H4Helper93.bank_ok⟩
#print axioms all_history
end
end Koala6978.Band78A1.SuffixRows93
