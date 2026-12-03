import ProximityPrize.SubmissionLower.CP_Batch_LowJoinCompanionCert00_025a6ccd6d64fae4
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinCompanionCert08_c39d748136827775
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinCompanionCert24_ff141dcc9eb0f941

set_option Elab.async false
set_option autoImplicit false

namespace LowJoinCompanionEval
open Height2307Companion (Rule)
open LowJoinCompanionEnvelope

def exactRates : List Nat := [13905620854393643,22936125407937435,25256969642453783,7276464170140378,16025335244425003,25256969642453783,6571069410508662,22936125407937435,22936125407937435,22060189621229946,25256969642453783,25256969642453783,3570095017398297,2865096937682110,3285046470489024,2865079643621837,3000006033941526,2865079643621837,2865062349561564,2167422189773061,1430520609415662,1004923590479968,1668146414883179,1668139578134432,1004923590479968,1588984865021192,1004923590479968,145490116675975,574281834994943]

def exactRules : List Rule :=
  List.zipWith (fun r rate => {r with rate := rate}) Height2307Companion.rules exactRates

private theorem zip_map_exact (xs : List Rule) : List.zipWith
    (fun r rate => {r with rate := rate}) xs (xs.map LowJoinCompanion.rateFold) =
      xs.map LowJoinCompanion.reprice := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.zipWith_cons_cons,ih,LowJoinCompanion.rateFold_eq] <;> rfl

private theorem rate_checked : exactRates = Height2307Companion.rules.map LowJoinCompanion.rateFold := by
  simp only [exactRates,Height2307Companion.rules,List.map_cons,List.map_nil,
    rate_0,rate_1,rate_2,rate_3,rate_4,rate_5,rate_6,rate_7,rate_8,rate_9,rate_10,rate_11,rate_12,rate_13,rate_14,rate_15,rate_16,rate_17,rate_18,rate_19,rate_20,rate_21,rate_22,rate_23,rate_24,rate_25,rate_26,rate_27,rate_28]

theorem exactRules_eq : exactRules = LowJoinCompanion.rules := by
  unfold exactRules LowJoinCompanion.rules
  rw [rate_checked]
  exact zip_map_exact _

def fastBook : Book :=
  fun k r => Height2307Companion.fromRules k.val r exactRules

theorem fastBook_eq : fastBook = LowJoinCompanion.book := by
  funext k r
  exact congrArg (Height2307Companion.fromRules k.val r) exactRules_eq

theorem certified_rows (k : Height2307Bands.Band) (rows : List LowJoinTileTable.RawRow)
    (h : rows.all (checkRow fastBook k) = true) :
    rows.all (LowJoinTileTable.RawRow.OK k) = true :=
  rows_ok fastBook_eq k rows h

theorem certified_rows_fast (k : Height2307Bands.Band) (rows : List LowJoinTileTable.RawRow)
    (h : rows.all (LowJoinTileTable.RawRow.OKFB fastBook k) = true) :
    rows.all (LowJoinTileTable.RawRow.OK k) = true :=
  LowJoinTileTable.RawRow.all_ok_of_fastB fastBook_eq h

end LowJoinCompanionEval
