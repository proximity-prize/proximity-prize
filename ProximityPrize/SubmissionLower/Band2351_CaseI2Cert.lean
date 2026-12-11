import ProximityPrize.SubmissionLower.Band2351_RescueDataB0
import ProximityPrize.SubmissionLower.Band2351_RescueDataB2

set_option Elab.async true
-- merged module: Band2351_RescueDataB1
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.RescueTables
open B2351

theorem heavy_all_ok_1a :
    ((List.range 8).map (· + 1)).all (fun am =>
      [0, 1, 2].all (fun wm =>
        [0, 1, 2].all (fun dm =>
          [false, true].all (fun hh1p =>
            [false, true].all (fun idp =>
              if (heavyIvls am wm dm hh1p idp).isEmpty then true
              else heavyKeyOk am wm dm hh1p idp))))) = true := by
  decide +kernel

theorem heavy_all_ok_1b :
    ((List.range 7).map (· + 9)).all (fun am =>
      [0, 1, 2].all (fun wm =>
        [0, 1, 2].all (fun dm =>
          [false, true].all (fun hh1p =>
            [false, true].all (fun idp =>
              if (heavyIvls am wm dm hh1p idp).isEmpty then true
              else heavyKeyOk am wm dm hh1p idp))))) = true := by
  decide +kernel

end Koala6976.Band2351.RescueTables

end

-- merged module: Band2351_RescueDataB
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.RescueTables
open B2351

private theorem heavy_all_ok_1 :
    ((List.range 15).map (· + 1)).all (fun am =>
      [0, 1, 2].all (fun wm =>
        [0, 1, 2].all (fun dm =>
          [false, true].all (fun hh1p =>
            [false, true].all (fun idp =>
              if (heavyIvls am wm dm hh1p idp).isEmpty then true
              else heavyKeyOk am wm dm hh1p idp))))) = true := by
  rw [List.all_eq_true]; intro am ham
  simp only [List.mem_map, List.mem_range] at ham
  obtain ⟨k, hk, rfl⟩ := ham
  by_cases h8 : k < 8
  · exact List.all_eq_true.mp heavy_all_ok_1a (k + 1) (List.mem_map.mpr ⟨k, List.mem_range.mpr h8, rfl⟩)
  · exact List.all_eq_true.mp heavy_all_ok_1b (k + 1)
      (List.mem_map.mpr ⟨k - 8, List.mem_range.mpr (by omega), by omega⟩)

private theorem heavy_all_ok_2 :
    ((List.range 15).map (· + 16)).all (fun am =>
      [0, 1, 2].all (fun wm =>
        [0, 1, 2].all (fun dm =>
          [false, true].all (fun hh1p =>
            [false, true].all (fun idp =>
              if (heavyIvls am wm dm hh1p idp).isEmpty then true
              else heavyKeyOk am wm dm hh1p idp))))) = true := by
  rw [List.all_eq_true]; intro am ham
  simp only [List.mem_map, List.mem_range] at ham
  obtain ⟨k, hk, rfl⟩ := ham
  by_cases h8 : k < 8
  · exact List.all_eq_true.mp heavy_all_ok_2a (k + 16) (List.mem_map.mpr ⟨k, List.mem_range.mpr h8, rfl⟩)
  · exact List.all_eq_true.mp heavy_all_ok_2b (k + 16)
      (List.mem_map.mpr ⟨k - 8, List.mem_range.mpr (by omega), by omega⟩)

theorem heavy_all_ok (am wm dm : ℕ) (hh1p idp : Bool)
    (ham1 : 1 ≤ am) (ham30 : am ≤ 30) (hwm : wm ≤ 2) (hdm : dm ≤ 2)
    (hne : (heavyIvls am wm dm hh1p idp).isEmpty = false) :
    heavyKeyOk am wm dm hh1p idp = true := by
  have h1 : ∀ am ∈ ((List.range 15).map (· + 1)),
      if (heavyIvls am wm dm hh1p idp).isEmpty then true else heavyKeyOk am wm dm hh1p idp = true := by
    intro x hx
    have h0 := List.all_eq_true.mp heavy_all_ok_1 x hx
    have hwm' : wm ∈ ([0, 1, 2] : List ℕ) := by simp; omega
    have hdm' : dm ∈ ([0, 1, 2] : List ℕ) := by simp; omega
    have hh1' : hh1p ∈ ([false, true] : List Bool) := by cases hh1p <;> simp
    have hid' : idp ∈ ([false, true] : List Bool) := by cases idp <;> simp
    have r := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h0 wm hwm') dm hdm') hh1p hh1') idp hid'
    split_ifs at r ⊢ <;> simp [r]
  have h2 : ∀ am ∈ ((List.range 15).map (· + 16)),
      if (heavyIvls am wm dm hh1p idp).isEmpty then true else heavyKeyOk am wm dm hh1p idp = true := by
    intro x hx
    have h0 := List.all_eq_true.mp heavy_all_ok_2 x hx
    have hwm' : wm ∈ ([0, 1, 2] : List ℕ) := by simp; omega
    have hdm' : dm ∈ ([0, 1, 2] : List ℕ) := by simp; omega
    have hh1' : hh1p ∈ ([false, true] : List Bool) := by cases hh1p <;> simp
    have hid' : idp ∈ ([false, true] : List Bool) := by cases idp <;> simp
    have r := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h0 wm hwm') dm hdm') hh1p hh1') idp hid'
    split_ifs at r ⊢ <;> simp [r]
  by_cases hle : am ≤ 15
  · have hm : am ∈ ((List.range 15).map (· + 1)) :=
      List.mem_map.mpr ⟨am - 1, List.mem_range.mpr (by omega), by omega⟩
    have := h1 am hm; simpa [hne] using this
  · have hm : am ∈ ((List.range 15).map (· + 16)) :=
      List.mem_map.mpr ⟨am - 16, List.mem_range.mpr (by omega), by omega⟩
    have := h2 am hm; simpa [hne] using this

/-- Sound interval upgrader for `checkHybrid`: returns either `iv` itself OR a matching
entry `y ∈ lightPerA am wm dm` / `heavyIvls am wm dm hh1p idp` with identical `(a, slo, shi)` and `!y.isLW`. -/
def upgradeIvl (am wm dm : ℕ) (ih hh1p idp : Bool) (iv : ChoiceRec) : ChoiceRec :=
  if !ih then
    match (lightPerA am wm dm).find? (fun y => !y.isLW && y.a == iv.a && y.slo == iv.slo && y.shi == iv.shi) with
    | some y => y
    | none => iv
  else if iv.isLW then iv
  else
    match (heavyIvls am wm dm hh1p idp).find? (fun y => !y.isLW && y.a == iv.a && y.slo == iv.slo && y.shi == iv.shi) with
    | some y => y
    | none => iv

theorem upgradeIvl_spec (am wm dm : ℕ) (ih hh1p idp : Bool) (iv : ChoiceRec) :
    let y := upgradeIvl am wm dm ih hh1p idp iv
    y = iv ∨
    (ih = false ∧ y ∈ lightPerA am wm dm ∧ y.isLW = false ∧ y.a = iv.a ∧ y.slo = iv.slo ∧ y.shi = iv.shi) ∨
    (ih = true ∧ iv.isLW = false ∧ y ∈ heavyIvls am wm dm hh1p idp ∧ y.isLW = false ∧ y.a = iv.a ∧ y.slo = iv.slo ∧ y.shi = iv.shi) := by
  unfold upgradeIvl
  dsimp only
  cases ih
  · simp only [Bool.not_false, ↓reduceIte]
    cases hfind : (lightPerA am wm dm).find? (fun y => !y.isLW && y.a == iv.a && y.slo == iv.slo && y.shi == iv.shi) with
    | none => exact Or.inl rfl
    | some y =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpred
      exact Or.inr (Or.inl ⟨trivial, hmem, hpred.1.1.1, hpred.1.1.2, hpred.1.2, hpred.2⟩)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hlw : iv.isLW
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfind : (heavyIvls am wm dm hh1p idp).find? (fun y => !y.isLW && y.a == iv.a && y.slo == iv.slo && y.shi == iv.shi) with
      | none => exact Or.inl rfl
      | some y =>
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpred
        exact Or.inr (Or.inr ⟨trivial, trivial, hmem, hpred.1.1.1, hpred.1.1.2, hpred.1.2, hpred.2⟩)
    · simp

/-! ### Case I-1 (`30/30`) & `H1'` Subcase 2 (`h1p_na_hvy` / `h1p_k0_dp`) -/

def checkCaseI1One (sm : ℕ) : Bool :=
  let am := 31 - sm
  let bpLight := prunedProfs sm 0 0
  let bpHvy   := prunedProfs sm sm 0
  let bpDp    := prunedProfs sm sm sm
  let okL := (lightPerA am 0 0).all (fun iv => coversChoices bpLight sm [sm] [boxSummary [iv]])
  let okH := !(heavyIvls am 0 0 (am == 3) false).isEmpty &&
    (heavyIvls am 0 0 (am == 3) false).all (fun iv => coversChoices bpHvy sm [sm] [boxSummary [iv]])
  let okD := !(heavyIvls am 0 0 (am == 3) true).isEmpty &&
    (heavyIvls am 0 0 (am == 3) true).all (fun iv => coversChoices bpDp sm [sm] [boxSummary [iv]])
  okL && okH && okD

theorem caseI1_all_ok : ((List.range 30).map (· + 1)).all checkCaseI1One = true := by
  decide +kernel

def choiceFitsProf (pid : ProfId) (extraF : ℕ) (iv : ChoiceRec) : Bool :=
  let (pc, dc, wc, oC, sC) := profParams pid
  fastFitsAnyBook pc dc wc oC sC (extraF + iv.f1) iv.e1 iv.v1 ||
  (iv.has2 && fastFitsAnyBook pc dc wc oC sC (extraF + iv.f2) iv.e2 iv.v2)

def pairFitsProf (pid : ProfId) (iv1 iv2 : ChoiceRec) : Bool :=
  let (pc, dc, wc, oC, sC) := profParams pid
  fastFitsAnyBook pc dc wc oC sC (iv1.f1 + iv2.f1) (iv1.e1 + iv2.e1) (iv1.v1 + iv2.v1) ||
  (iv1.has2 && fastFitsAnyBook pc dc wc oC sC (iv1.f2 + iv2.f1) (iv1.e2 + iv2.e1) (iv1.v2 + iv2.v1)) ||
  (iv2.has2 && fastFitsAnyBook pc dc wc oC sC (iv1.f1 + iv2.f2) (iv1.e1 + iv2.e2) (iv1.v1 + iv2.v2)) ||
  (iv1.has2 && iv2.has2 && fastFitsAnyBook pc dc wc oC sC (iv1.f2 + iv2.f2) (iv1.e2 + iv2.e2) (iv1.v2 + iv2.v2))

theorem h1pS2_deep_ok :
    !(heavyIvls 3 0 0 false true).isEmpty &&
    (heavyIvls 3 0 0 false true).all (choiceFitsProf .h1p_k0_dp 0) = true := by
  decide +kernel

theorem h1pS2_hvy_caseA_ok :
    !(heavyIvls 3 0 0 false false).isEmpty &&
    (heavyIvls 3 0 0 false false).all (choiceFitsProf .h1p_raw_hvy (affineFeeK 0)) = true := by
  decide +kernel

theorem h1pS2_hvy_caseB_ok :
    [0, 1].all (fun w4f =>
      [0, 1].all (fun d4f =>
        let wi := if w4f == 0 then 0 else 1
        let di := if d4f == 0 then 0 else 1
        let w0 := if w4f == 1 then 0 else 1
        let d0 := if d4f == 1 then 0 else 1
        !(heavyIvls 3 wi di false false).isEmpty &&
        !(lightPerA 28 w0 d0).isEmpty &&
        !(heavyIvls 28 w0 d0 false false).isEmpty &&
        !(heavyIvls 28 w0 d0 false true).isEmpty &&
        (heavyIvls 3 wi di false false).all (fun xi =>
          (lightPerA 28 w0 d0).all (pairFitsProf .h1p_na_hvy xi) &&
          (heavyIvls 28 w0 d0 false false).all (pairFitsProf .h1p_hvy_hvy xi) &&
          (heavyIvls 28 w0 d0 false true).all (pairFitsProf .h1p_dp_hvy xi)))) = true := by
  decide +kernel

/-! ### Case I-2 Combined Fast + Box-Level `PairEdge5` Hybrid Checker -/

def partSetsComp (part : List ℕ) (hmask dmask w4f d4f : ℕ) : List (List ChoiceRec) :=
  (part.zip (List.range part.length)).map (fun (sm, i) =>
    let am := 31 - sm
    let ih := ((hmask >>> i) &&& 1) == 1
    let idp := ((dmask >>> i) &&& 1) == 1
    let wm0 := if i != w4f then 1 else 0
    let dm0 := if i != d4f then 1 else 0
    if !ih then [lightComp am wm0 dm0]
    else heavyIvls am wm0 dm0 (am == 3) idp)

def partSetsExp (part : List ℕ) (hmask dmask w4f d4f : ℕ) : List (List ChoiceRec) :=
  (part.zip (List.range part.length)).map (fun (sm, i) =>
    let am := 31 - sm
    let ih := ((hmask >>> i) &&& 1) == 1
    let idp := ((dmask >>> i) &&& 1) == 1
    let wm0 := if i != w4f then 1 else 0
    let dm0 := if i != d4f then 1 else 0
    if !ih then lightPerA am wm0 dm0
    else heavyIvls am wm0 dm0 (am == 3) idp)

def upFnForPart (part : List ℕ) (hmask dmask : ℕ) (i wm dm : ℕ) (iv : ChoiceRec) : ChoiceRec :=
  let sm := part.getD i 0
  let am := 31 - sm
  let ih := ((hmask >>> i) &&& 1) == 1
  let idp := ((dmask >>> i) &&& 1) == 1
  upgradeIvl am wm dm ih (am == 3 && ih) idp iv

def checkOneComboI2 (part : List ℕ) (hmask dmask w4f d4f : ℕ) : Bool :=
  let naSlots := nonaffMask part
  let hvSlots := slotsMaskOf part hmask
  let dpSlots := slotsMaskOf part dmask
  let bprofs  := prunedProfs naSlots hvSlots dpSlots
  let setsC   := partSetsComp part hmask dmask w4f d4f
  let setsE   := partSetsExp part hmask dmask w4f d4f
  setsE.all (fun s => !s.isEmpty) &&
  (checkBBoxOnly 5 bprofs naSlots part setsC ||
   let m := part.length
   let w0s := (List.range m).map (fun i => if i != w4f then 1 else 0)
   let d0s := (List.range m).map (fun i => if i != d4f then 1 else 0)
   checkHybrid (upFnForPart part hmask dmask) 22 bprofs naSlots part w0s d0s setsE)

def checkPartI2 (part : List ℕ) : Bool :=
  let m := part.length
  (List.range (1 <<< m)).all (fun hmask =>
    (List.range (1 <<< m)).all (fun dmask =>
      if (dmask &&& hmask) != dmask then true
      else
        (List.range m).all (fun w4f =>
          (List.range m).all (fun d4f =>
            checkOneComboI2 part hmask dmask w4f d4f))))

/-- Master semantic extraction for Case I-2: from `checkOneComboI2 = true`, extracts an allowed
profile `pid`, maximal independent sets `(fW5, fD5)` extending `(badW5, badD5)`, and valid choices `cs`
closing the upgraded `ChoiceRec` tuple! -/
theorem exists_prof_of_checkOneComboI2 {part : List ℕ} {hmask dmask w4f d4f : ℕ}
    (hpart : ∀ sm ∈ part, 1 ≤ sm ∧ sm ≤ 30)
    (hchk : checkOneComboI2 part hmask dmask w4f d4f = true)
    (xs : List ChoiceRec) (hlen : xs.length = part.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < (partSetsExp part hmask dmask w4f d4f).length),
      xs[i]'h1 ∈ (partSetsExp part hmask dmask w4f d4f)[i]'h2)
    (badW5 badD5 : ℕ) (hWlt : badW5 < 1 <<< part.length) (hDlt : badD5 < 1 <<< part.length)
    (hW_ind : ∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
      pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (((badW5 >>> i) &&& 1) = 1 ∧ ((badW5 >>> j) &&& 1) = 1))
    (hD_ind : ∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
      pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (((badD5 >>> i) &&& 1) = 1 ∧ ((badD5 >>> j) &&& 1) = 1)) :
    let naSlots := nonaffMask part
    let hvSlots := slotsMaskOf part hmask
    let dpSlots := slotsMaskOf part dmask
    let w0s := (List.range part.length).map (fun i => if i != w4f then 1 else 0)
    let d0s := (List.range part.length).map (fun i => if i != d4f then 1 else 0)
    ∃ pid, profAllowedFor naSlots hvSlots dpSlots pid = true ∧
      ∃ fW5 fD5 : ℕ,
        (∀ i < xs.length, ((fW5 >>> i) &&& 1) = 0 → ((badW5 >>> i) &&& 1) = 0) ∧
        (∀ i < xs.length, ((fD5 >>> i) &&& 1) = 0 → ((badD5 >>> i) &&& 1) = 0) ∧
        let ys := (xs.zip (List.range xs.length)).map (fun (x, i) =>
          let gw := ((fW5 >>> i) &&& 1) == 0
          let gd := ((fD5 >>> i) &&& 1) == 0
          if !gw && !gd then x
          else upFnForPart part hmask dmask i (if gw then 2 else w0s.getD i 0) (if gd then 2 else d0s.getD i 0) x)
        ∃ cs : List Bool,
          cs.length = ys.length ∧
          (∀ i (h1 : i < cs.length) (h2 : i < ys.length), cs[i]'h1 = true → (ys[i]'h2).has2 = true) ∧
          profClosesConcrete naSlots part (pickChoices ys cs) pid = true := by
  unfold checkOneComboI2 at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
  obtain ⟨_, hfast | hhyb⟩ := hchk
  · -- Fast path (`checkBBoxOnly` on compressed light `setsC`): lift `xs` to `xsC`
    let xsC : List ChoiceRec := (xs.zip (List.range xs.length)).map (fun (x, i) =>
      let sm := part.getD i 0
      let am := 31 - sm
      let ih := ((hmask >>> i) &&& 1) == 1
      let wm0 := if i != w4f then 1 else 0
      let dm0 := if i != d4f then 1 else 0
      if !ih then lightComp am wm0 dm0 else x)
    have hlenC : xsC.length = (partSetsComp part hmask dmask w4f d4f).length := by
      simp [xsC, partSetsComp, hlen]
    have hmemC : ∀ i (h1 : i < xsC.length) (h2 : i < (partSetsComp part hmask dmask w4f d4f).length),
        xsC[i]'h1 ∈ (partSetsComp part hmask dmask w4f d4f)[i]'h2 := by
      intro i h1 h2
      have hi_x : i < xs.length := by simp [xsC] at h1; exact h1
      have hi_p : i < part.length := by omega
      have hi_e : i < (partSetsExp part hmask dmask w4f d4f).length := by simp [partSetsExp, hi_p]
      simp only [xsC, partSetsComp, List.getElem_map, List.getElem_zip, List.getElem_range]
      have hget : part.getD i 0 = part[i]'hi_p := by simp [List.getD, hi_p]
      rw [hget]
      cases hih : (((hmask >>> i) &&& 1) == 1)
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hm := hmem i hi_x hi_e
        simp only [partSetsExp, List.getElem_map, List.getElem_zip, List.getElem_range, hih,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
        exact hm
    obtain ⟨pid, hpid, cs, hclen, hcok, hcloseC⟩ :=
      exists_prof_of_checkBBoxOnly 5 _ _ part _ hfast xsC hlenC hmemC
    have hclen' : cs.length = xs.length := by simp [xsC] at hclen; exact hclen
    have hfull_bit : ∀ i < xs.length, ((((1 <<< xs.length) - 1) >>> i) &&& 1) = 1 := by
      intro i hi
      have : Nat.testBit ((1 <<< xs.length) - 1) i = true := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      rw [Nat.testBit_eq_decide_div_mod_eq] at this; simpa using this
    have hys_eq : (xs.zip (List.range xs.length)).map (fun (x, i) =>
        let gw := ((((1 <<< xs.length) - 1) >>> i) &&& 1) == 0
        let gd := ((((1 <<< xs.length) - 1) >>> i) &&& 1) == 0
        if !gw && !gd then x
        else upFnForPart part hmask dmask i
          (if gw then 2 else ((List.range part.length).map (fun i => if i != w4f then 1 else 0)).getD i 0)
          (if gd then 2 else ((List.range part.length).map (fun i => if i != d4f then 1 else 0)).getD i 0) x) = xs := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_zip, List.getElem_range, hfull_bit i h2]
      rfl
    refine ⟨pid, prunedProfs_allowed _ _ _ hpid, (1 <<< xs.length) - 1, (1 <<< xs.length) - 1,
      fun i hi h0 => by have := hfull_bit i hi; omega,
      fun i hi h0 => by have := hfull_bit i hi; omega, ?_⟩
    dsimp only
    rw [hys_eq]
    have hlc_bounds : ∀ i (hi : i < xs.length), (((hmask >>> i) &&& 1) == 1) = false →
        let sm := part[i]'(by omega)
        let am := 31 - sm
        let wm0 := if i != w4f then 1 else 0
        let dm0 := if i != d4f then 1 else 0
        let lc := lightComp am wm0 dm0
        lc.has2 = false ∧ lc.e1 = 0 ∧ lc.v1 = 0 ∧
        (xs[i]'hi).f1 ≤ lc.f1 ∧ (xs[i]'hi).e1 = 0 ∧ (xs[i]'hi).v1 = 0 := by
      intro i hi hih
      have hi_p : i < part.length := by omega
      have hsm_mem : part[i]'hi_p ∈ part := List.getElem_mem hi_p
      have ⟨hsm1, hsm30⟩ := hpart _ hsm_mem
      have ham_mem : 31 - part[i]'hi_p ∈ ((List.range 30).map (· + 1)) :=
        List.mem_map.mpr ⟨30 - part[i]'hi_p, List.mem_range.mpr (by omega), by omega⟩
      have hwm_mem : (if i != w4f then 1 else 0) ∈ ([0, 1] : List ℕ) := by split_ifs <;> simp
      have hdm_mem : (if i != d4f then 1 else 0) ∈ ([0, 1] : List ℕ) := by split_ifs <;> simp
      have hbd := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp lightComp_bounds_lightPerA _ ham_mem) _ hwm_mem) _ hdm_mem
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, Nat.ble_eq] at hbd
      have hi_e : i < (partSetsExp part hmask dmask w4f d4f).length := by simp [partSetsExp, hi_p]
      have hx_in := hmem i hi hi_e
      simp only [partSetsExp, List.getElem_map, List.getElem_zip, List.getElem_range, hih,
        Bool.not_false, ↓reduceIte] at hx_in
      have hx_bd := hbd.2 _ hx_in
      exact ⟨hbd.1.1.1, hbd.1.1.2, hbd.1.2, hx_bd.1.1, hx_bd.1.2, hx_bd.2⟩
    refine ⟨cs, hclen', ?_, ?_⟩
    · intro i h1 h2 hc
      have h1C : i < xsC.length := by simp [xsC]; omega
      have hhas := hcok i h1 h1C hc
      simp only [xsC, List.getElem_map, List.getElem_zip, List.getElem_range] at hhas
      have hget : part.getD i 0 = part[i]'(by omega) := by simp [List.getD, show i < part.length by omega]
      rw [hget] at hhas
      cases hih : (((hmask >>> i) &&& 1) == 1)
      · simp only [hih, Bool.not_false, ↓reduceIte] at hhas
        have hlc := hlc_bounds i h2 hih
        rw [hlc.1] at hhas; cases hhas
      · simp only [hih, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hhas
        exact hhas
    · unfold profClosesConcrete at hcloseC ⊢
      have hsum := sumBoxesMask_mono (nonaffMask part) (profKillMask pid)
        (part.zip (pickChoices xs cs)) (part.zip (pickChoices xsC cs))
        (by simp [pickChoices, xsC, hlen, hclen'])
        (fun i h1 h2 => by simp [List.getElem_zip])
        (fun i h1 h2 => by
          simp only [List.length_zip, pickChoices, xsC, List.length_map, List.length_range, Nat.min_self] at h1 h2
          have hi_x : i < xs.length := by omega
          have hi_cs : i < cs.length := by omega
          have hi_C : i < xsC.length := by simp [xsC, hi_x]
          simp only [List.getElem_zip, pickChoices, List.getElem_map]
          have hget : part.getD i 0 = part[i]'(by omega) := by simp [List.getD, show i < part.length by omega]
          cases hih : (((hmask >>> i) &&& 1) == 1)
          · have hlc := hlc_bounds i hi_x hih
            have hcf : cs[i]'hi_cs = false := by
              by_contra hne
              have hct : cs[i]'hi_cs = true := by cases h : cs[i]'hi_cs <;> simp_all
              have hhas := hcok i hi_cs hi_C hct
              simp only [xsC, List.getElem_map, List.getElem_zip, List.getElem_range, hget, hih, Bool.not_false, ↓reduceIte] at hhas
              rw [hlc.1] at hhas; cases hhas
            simp only [xsC, List.getElem_map, List.getElem_zip, List.getElem_range, hget, hih,
              Bool.not_false, ↓reduceIte, hcf, ChoiceRec.pick, ChoiceRec.box1, Bool.false_eq_true]
            exact ⟨hlc.2.2.2.1, by omega, by omega⟩
          · simp only [xsC, List.getElem_map, List.getElem_zip, List.getElem_range, hih,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨le_rfl, le_rfl, le_rfl⟩)
      exact fitsAnyBook_mono hsum.1 hsum.2.1 hsum.2.2 hcloseC
  · -- Hybrid path (`checkHybrid` on expanded light `setsE`)
    have hlenE : xs.length = (partSetsExp part hmask dmask w4f d4f).length := by
      simp [partSetsExp, hlen]
    obtain ⟨pid, hpid, fW5, fD5, hfW, hfD, cs, hclen, hcok, hclose⟩ :=
      exists_prof_of_checkHybrid (upFnForPart part hmask dmask) 22 _ _ part _ _ _ hhyb
        xs hlenE hmem badW5 badD5 (by simpa [partSetsExp] using hWlt) (by simpa [partSetsExp] using hDlt)
        hW_ind hD_ind
    exact ⟨pid, prunedProfs_allowed _ _ _ hpid, fW5, fD5, hfW, hfD, cs, hclen, hcok, hclose⟩

end Koala6976.Band2351.RescueTables

end

-- merged module: Band2351_CaseI2Fast
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.RescueTables
open B2351

/-!
# Fast Kernel-Replay Case I-2 Engine (`Band2351_CaseI2Fast`)

Eliminates the three kernel bottlenecks of naive `checkHybrid`:
1. **`FastProf`**: pre-unpacks `(pid, km, affFee, pc, dc, wc, oC, sC)` ONCE per `(hmask, dmask)`
   (zero 106-way `ProfId` pattern matches or `affFeeForMask` loops inside recursion).
2. **`FastIvl`**: pre-attaches `(b00, b10, b01, b11 : BoxPair)` ONCE per hybrid combo
   (zero `heavyIvls` / `lightPerA` / `List.find?` calls inside recursion).
3. **`aMinsFast` + spread-based split**: computes `boxAdjFast` over per-`a` minimum `slo`
   (length ≤ 6, 100% exact equivalence to pairwise `pairEdge5B`), and splits the group with
   largest `(e, f)` spread (cutting hybrid nodes nearly in half).
-/

/-! ### 1. `FastProf` and `fastCoversChoices` -/

structure FastProf where
  pid : ProfId
  km : ℕ
  affFee : ℕ
  pc : ℕ
  dc : ℕ
  wc : ℕ
  oC : ℕ
  sC : ℕ

def mkFastProf (naSlots : ℕ) (pid : ProfId) : FastProf :=
  let km := profKillMask pid
  let (pc, dc, wc, oC, sC) := profParams pid
  ⟨pid, km, affFeeForMask naSlots km, pc, dc, wc, oC, sC⟩

def sumBoxesFast (km affFee : ℕ) : List ℕ → List Box → Box
  | sm :: ps, b :: bs =>
    let r := sumBoxesFast km affFee ps bs
    if (sm &&& (31 - km)) == 0 then r
    else ⟨r.f + b.f, r.e + b.e, r.v + b.v⟩
  | _, _ => ⟨affFee, 0, 0⟩

theorem sumBoxesFast_eq (naSlots km : ℕ) (part : List ℕ) (bs : List Box) :
    sumBoxesFast km (affFeeForMask naSlots km) part bs =
      sumBoxesMask naSlots km (part.zip bs) := by
  induction part generalizing bs with
  | nil => simp [sumBoxesFast, sumBoxesMask]
  | cons sm ps ih =>
    cases bs with
    | nil => simp [sumBoxesFast, sumBoxesMask]
    | cons b bs' =>
      simp only [sumBoxesFast, List.zip_cons_cons, sumBoxesMask, ih]

def anyChoiceFitsGo (pc dc wc oC sC keep : ℕ) (f e v : ℕ) : List ℕ → List BoxPair → Bool
  | sm :: ps, bp :: rest =>
    if (sm &&& keep) == 0 then anyChoiceFitsGo pc dc wc oC sC keep f e v ps rest
    else
      anyChoiceFitsGo pc dc wc oC sC keep (f + bp.b1.f) (e + bp.b1.e) (v + bp.b1.v) ps rest ||
      (bp.h2 && anyChoiceFitsGo pc dc wc oC sC keep (f + bp.b2.f) (e + bp.b2.e) (v + bp.b2.v) ps rest)
  | _, _ => fastFitsAnyBook pc dc wc oC sC f e v

def fastCoversChoices (bprofs : List FastProf) (part : List ℕ) (bps : List BoxPair) : Bool :=
  bprofs.any (fun fp =>
    anyChoiceFitsGo fp.pc fp.dc fp.wc fp.oC fp.sC (31 - fp.km) fp.affFee 0 0 part bps)

private theorem exists_of_anyChoiceFitsGo (pc dc wc oC sC keep : ℕ)
    (part : List ℕ) (bps : List BoxPair) (f0 e0 v0 : ℕ)
    (h : anyChoiceFitsGo pc dc wc oC sC keep f0 e0 v0 part bps = true) :
    ∃ cs : List Bool,
      cs.length = bps.length ∧
      (∀ i (h1 : i < cs.length) (h2 : i < bps.length), cs[i]'h1 = true → (bps[i]'h2).h2 = true) ∧
      let s := (part.zip (pickBoxes bps cs)).foldr (fun (sm, b) (acc : Box) =>
        if (sm &&& keep) == 0 then acc else ⟨acc.f + b.f, acc.e + b.e, acc.v + b.v⟩) ⟨f0, e0, v0⟩
      fastFitsAnyBook pc dc wc oC sC s.f s.e s.v = true := by
  induction part generalizing bps f0 e0 v0 with
  | nil =>
    cases bps with
    | nil =>
      simp only [anyChoiceFitsGo] at h
      exact ⟨[], rfl, fun _ h1 _ _ => by simp at h1, h⟩
    | cons bp rest =>
      simp only [anyChoiceFitsGo] at h
      exact ⟨List.replicate (rest.length + 1) false, by simp, fun i h1 _ hc => by simp at hc, by simpa using h⟩
  | cons sm ps ih =>
    cases bps with
    | nil =>
      simp only [anyChoiceFitsGo] at h
      exact ⟨[], rfl, fun _ h1 _ _ => by simp at h1, by simpa [pickBoxes] using h⟩
    | cons bp rest =>
      simp only [anyChoiceFitsGo] at h
      by_cases hkill : ((sm &&& keep) == 0) = true
      · simp only [hkill, ↓reduceIte] at h
        obtain ⟨cs, hlen, hok, hfit⟩ := ih rest f0 e0 v0 h
        refine ⟨false :: cs, by simp [hlen], fun i h1 h2 hc => ?_, ?_⟩
        · cases i with
          | zero => simp at hc
          | succ j => exact hok j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) hc
        · simp only [pickBoxes, List.zip_cons_cons, List.map_cons, List.foldr_cons, hkill, ↓reduceIte]
          exact hfit
      · simp only [hkill, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at h
        have hfold_add : ∀ (ps' : List ℕ) (bs' : List Box) (f1 e1 v1 df de dv : ℕ),
            let r1 := (ps'.zip bs').foldr (fun (sm', b) (acc : Box) =>
              if (sm' &&& keep) == 0 then acc else ⟨acc.f + b.f, acc.e + b.e, acc.v + b.v⟩) ⟨f1 + df, e1 + de, v1 + dv⟩
            let r0 := (ps'.zip bs').foldr (fun (sm', b) (acc : Box) =>
              if (sm' &&& keep) == 0 then acc else ⟨acc.f + b.f, acc.e + b.e, acc.v + b.v⟩) ⟨f1, e1, v1⟩
            r1 = ⟨r0.f + df, r0.e + de, r0.v + dv⟩ := by
          intro ps' bs' f1 e1 v1 df de dv
          induction ps' generalizing bs' with
          | nil => simp
          | cons s' t' ih' =>
            cases bs' with
            | nil => simp
            | cons b' bt' =>
              simp only [List.zip_cons_cons, List.foldr_cons]
              have hr := ih' bt'
              dsimp only at hr
              rw [hr]
              split_ifs
              · rfl
              · simp only [Box.mk.injEq]; omega
        rcases h with h1 | ⟨hh2, h2⟩
        · obtain ⟨cs, hlen, hok, hfit⟩ := ih rest (f0 + bp.b1.f) (e0 + bp.b1.e) (v0 + bp.b1.v) h1
          refine ⟨false :: cs, by simp [hlen], fun i h1' h2' hc => ?_, ?_⟩
          · cases i with
            | zero => simp at hc
            | succ j => exact hok j (Nat.lt_of_succ_lt_succ h1') (Nat.lt_of_succ_lt_succ h2') hc
          · simp only [pickBoxes, List.zip_cons_cons, List.map_cons, BoxPair.pick,
              Bool.false_eq_true, ↓reduceIte, List.foldr_cons, hkill]
            have ha := hfold_add ps (pickBoxes rest cs) f0 e0 v0 bp.b1.f bp.b1.e bp.b1.v
            dsimp only at ha hfit ⊢
            rw [ha] at hfit
            exact hfit
        · obtain ⟨cs, hlen, hok, hfit⟩ := ih rest (f0 + bp.b2.f) (e0 + bp.b2.e) (v0 + bp.b2.v) h2
          refine ⟨true :: cs, by simp [hlen], fun i h1' h2' hc => ?_, ?_⟩
          · cases i with
            | zero => exact hh2
            | succ j => exact hok j (Nat.lt_of_succ_lt_succ h1') (Nat.lt_of_succ_lt_succ h2') hc
          · simp only [pickBoxes, List.zip_cons_cons, List.map_cons, BoxPair.pick,
              ↓reduceIte, List.foldr_cons, hkill, Bool.false_eq_true]
            have ha := hfold_add ps (pickBoxes rest cs) f0 e0 v0 bp.b2.f bp.b2.e bp.b2.v
            dsimp only at ha hfit ⊢
            rw [ha] at hfit
            exact hfit

private theorem foldr_eq_sumBoxesMask (naSlots km : ℕ) (l : List (ℕ × Box)) :
    l.foldr (fun (sm, b) (acc : Box) =>
      if (sm &&& (31 - km)) == 0 then acc else ⟨acc.f + b.f, acc.e + b.e, acc.v + b.v⟩)
      ⟨affFeeForMask naSlots km, 0, 0⟩ = sumBoxesMask naSlots km l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨sm, b⟩
    simp only [List.foldr_cons, sumBoxesMask, ih]

theorem exists_of_fastCoversChoices {bprofs : List ProfId} {naSlots : ℕ} {part : List ℕ}
    {cur : List (List ChoiceRec)} {xs : List ChoiceRec}
    (hlen : xs.length = cur.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < cur.length), xs[i]'h1 ∈ cur[i]'h2)
    (hcov : fastCoversChoices (bprofs.map (mkFastProf naSlots)) part (cur.map boxSummary) = true) :
    ∃ pid ∈ bprofs, ∃ cs : List Bool,
      cs.length = xs.length ∧
      (∀ i (h1 : i < cs.length) (h2 : i < xs.length), cs[i]'h1 = true → (xs[i]'h2).has2 = true) ∧
      profClosesConcrete naSlots part (pickChoices xs cs) pid = true := by
  unfold fastCoversChoices at hcov
  rw [List.any_map] at hcov
  obtain ⟨pid, hpid, hgo⟩ := List.any_eq_true.mp hcov
  dsimp only [Function.comp_def, mkFastProf] at hgo
  obtain ⟨cs, hcslen, hcsok, hfast⟩ := exists_of_anyChoiceFitsGo _ _ _ _ _ _ part (cur.map boxSummary) _ 0 0 hgo
  dsimp only at hfast
  rw [foldr_eq_sumBoxesMask] at hfast
  have hlen_cs : cs.length = xs.length := by simp at hcslen; omega
  refine ⟨pid, hpid, cs, hlen_cs, ?_, ?_⟩
  · intro i h1 h2 hc
    have hi_cur : i < cur.length := by omega
    have hsum := mem_boxSummary_le (hmem i h2 hi_cur)
    have h2t : (boxSummary (cur[i]'hi_cur)).h2 = true := by
      have := hcsok i h1 (by simp; omega) hc
      simpa using this
    exact (hsum.2.2.2 h2t).1
  · unfold profClosesConcrete
    have hfits := fitsAnyBook_of_fast hfast
    have hsum := sumBoxesMask_mono naSlots (profKillMask pid)
      (part.zip (pickChoices xs cs)) (part.zip (pickBoxes (cur.map boxSummary) cs))
      (by simp [pickChoices, pickBoxes, hlen, hlen_cs])
      (fun i h1 h2 => by simp [List.getElem_zip])
      (fun i h1 h2 => by
        simp only [List.length_zip, pickChoices, pickBoxes, List.length_map] at h1 h2
        have hi_x : i < xs.length := by omega
        have hi_c : i < cur.length := by omega
        have hi_cs : i < cs.length := by omega
        simp only [List.getElem_zip, pickChoices, pickBoxes, List.getElem_map]
        have hm := mem_boxSummary_le (hmem i hi_x hi_c)
        cases hc : cs[i]'hi_cs
        · simp only [ChoiceRec.pick, BoxPair.pick, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
        · simp only [ChoiceRec.pick, BoxPair.pick, ↓reduceIte]
          have h2t : (boxSummary (cur[i]'hi_c)).h2 = true := by
            have := hcsok i hi_cs (by simp; omega) hc
            simpa using this
          have := hm.2.2.2 h2t
          exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩)
    exact fitsAnyBook_mono hsum.1 hsum.2.1 hsum.2.2 hfits

/-! ### 2. `BoxPair`-level `boxSummaryBP` and Spread-Based `checkBBoxFast` -/

def toBoxPair (x : ChoiceRec) : BoxPair := ⟨x.box1, x.box2, x.has2⟩

def boxPairStep (acc bp : BoxPair) : BoxPair :=
  ⟨boxMax acc.b1 bp.b1, if bp.h2 then boxMax acc.b2 bp.b2 else acc.b2, acc.h2 && bp.h2⟩

def boxSummaryBP (s : List BoxPair) : BoxPair :=
  s.foldl boxPairStep ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩

theorem boxSummaryBP_map_toBoxPair (s : List ChoiceRec) :
    boxSummaryBP (s.map toBoxPair) = boxSummary s := by
  unfold boxSummaryBP boxSummary
  rw [List.foldl_map]
  rfl

def spreadScoreBPs (s : List BoxPair) : ℕ :=
  match s with
  | [] => 0
  | [_] => 0
  | bp0 :: rest =>
    let (mnf, mxf, mne, mxe, mnv, mxv) := rest.foldl
      (fun (mnf, mxf, mne, mxe, mnv, mxv) bp =>
        (min mnf bp.b1.f, max mxf bp.b1.f,
         min mne bp.b1.e, max mxe bp.b1.e,
         min mnv bp.b1.v, max mxv bp.b1.v))
      (bp0.b1.f, bp0.b1.f, bp0.b1.e, bp0.b1.e, bp0.b1.v, bp0.b1.v)
    (mxf - mnf) + (mxe - mne) * 10000000000000 + (mxv - mnv) * 1000000000000 + s.length

def findSplitIdxByGo {α : Type} (proj : α → BoxPair) (i : ℕ) (best : Option (ℕ × ℕ)) :
    List (List α) → Option ℕ
  | [] => best.map Prod.fst
  | s :: rest =>
    let sc := spreadScoreBPs (s.map proj)
    let best' :=
      if 1 < s.length then
        match best with
        | none => some (i, sc)
        | some (_, bsc) => if bsc < sc then some (i, sc) else best
      else best
    findSplitIdxByGo proj (i + 1) best' rest

def findSplitIdxBy {α : Type} (proj : α → BoxPair) (sets : List (List α)) : Option ℕ :=
  findSplitIdxByGo proj 0 none sets

def splitByE {α : Type} (proj : α → BoxPair) (s : List α) : List α × List α :=
  let s0 := s.filter (fun x => (proj x).b1.e == 0)
  let s1 := s.filter (fun x => (proj x).b1.e != 0)
  if !s0.isEmpty && !s1.isEmpty then (s0, s1)
  else
    let m := s.length / 2
    (s.take m, s.drop m)

theorem mem_splitByE {α : Type} (proj : α → BoxPair) {x : α} {s : List α} (hx : x ∈ s) :
    x ∈ (splitByE proj s).1 ∨ x ∈ (splitByE proj s).2 := by
  unfold splitByE
  dsimp only
  split_ifs
  · by_cases he : (proj x).b1.e = 0
    · left; exact List.mem_filter.mpr ⟨hx, by simp [he]⟩
    · right; exact List.mem_filter.mpr ⟨hx, by simp [he]⟩
  · have hsp : s = s.take (s.length / 2) ++ s.drop (s.length / 2) := (List.take_append_drop _ _).symm
    rw [hsp, List.mem_append] at hx
    exact hx

structure FastBP where
  orig : ChoiceRec
  bp : BoxPair

def checkBBoxFast : ℕ → List FastProf → List ℕ → List (List FastBP) → Bool
  | 0, _, _, _ => false
  | fuel + 1, bprofs, part, sets =>
    if fastCoversChoices bprofs part (sets.map (fun s => boxSummaryBP (s.map FastBP.bp))) then true
    else
      match findSplitIdxBy FastBP.bp sets with
      | none => false
      | some idx =>
        let (s1, s2) := splitByE FastBP.bp (sets.getD idx [])
        checkBBoxFast fuel bprofs part (sets.set idx s1) &&
        checkBBoxFast fuel bprofs part (sets.set idx s2)

theorem exists_prof_of_checkBBoxFast (fuel : ℕ) (bprofs : List ProfId) (naSlots : ℕ)
    (part : List ℕ) (sets : List (List FastBP))
    (hvalid : ∀ s ∈ sets, ∀ x ∈ s, x.bp = toBoxPair x.orig)
    (hchk : checkBBoxFast fuel (bprofs.map (mkFastProf naSlots)) part sets = true)
    (xs : List ChoiceRec) (hlen : xs.length = sets.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < sets.length),
      ∃ fb ∈ sets[i]'h2, fb.orig = xs[i]'h1) :
    ∃ pid ∈ bprofs, ∃ cs : List Bool,
      cs.length = xs.length ∧
      (∀ i (h1 : i < cs.length) (h2 : i < xs.length), cs[i]'h1 = true → (xs[i]'h2).has2 = true) ∧
      profClosesConcrete naSlots part (pickChoices xs cs) pid = true := by
  induction fuel generalizing sets with
  | zero => simp [checkBBoxFast] at hchk
  | succ k ih =>
    unfold checkBBoxFast at hchk
    split_ifs at hchk with hcov
    · have hmap : sets.map (fun s => boxSummaryBP (s.map FastBP.bp)) =
          (sets.map (fun s => s.map FastBP.orig)).map boxSummary := by
        rw [List.map_map]
        apply List.map_congr_left
        intro s hs
        have hbp : s.map FastBP.bp = (s.map FastBP.orig).map toBoxPair := by
          rw [List.map_map]
          exact List.map_congr_left (fun x hx => hvalid s hs x hx)
        rw [hbp, boxSummaryBP_map_toBoxPair]; rfl
      rw [hmap] at hcov
      refine exists_of_fastCoversChoices (by simpa using hlen) ?_ hcov
      intro i h1 h2
      have hi_s : i < sets.length := by simpa using h2
      obtain ⟨fb, hfb, horig⟩ := hmem i h1 hi_s
      simp only [List.getElem_map]
      exact List.mem_map.mpr ⟨fb, hfb, horig⟩
    · cases hsp : findSplitIdxBy FastBP.bp sets with
      | none => rw [hsp] at hchk; cases hchk
      | some idx =>
        rw [hsp] at hchk
        simp only [Bool.and_eq_true] at hchk
        obtain ⟨h1, h2⟩ := hchk
        by_cases hidx : idx < sets.length
        · have hi_x : idx < xs.length := by omega
          obtain ⟨fb, hfb, horig⟩ := hmem idx hi_x hidx
          have hget : sets.getD idx [] = sets[idx]'hidx := by simp [List.getD, hidx]
          have hmem_s : ∀ s ∈ sets.set idx (splitByE FastBP.bp (sets.getD idx [])).1,
              ∀ x ∈ s, x.bp = toBoxPair x.orig := by
            intro s hs x hx
            rcases List.mem_or_eq_of_mem_set hs with hfold | rfl
            · exact hvalid s hfold x hx
            · rw [hget] at hx
              have : x ∈ sets[idx]'hidx := by
                unfold splitByE at hx; dsimp only at hx; split_ifs at hx
                · exact (List.mem_filter.mp hx).1
                · exact List.mem_of_mem_take hx
              exact hvalid _ (List.getElem_mem hidx) x this
          have hmem_s2 : ∀ s ∈ sets.set idx (splitByE FastBP.bp (sets.getD idx [])).2,
              ∀ x ∈ s, x.bp = toBoxPair x.orig := by
            intro s hs x hx
            rcases List.mem_or_eq_of_mem_set hs with hfold | rfl
            · exact hvalid s hfold x hx
            · rw [hget] at hx
              have : x ∈ sets[idx]'hidx := by
                unfold splitByE at hx; dsimp only at hx; split_ifs at hx
                · exact (List.mem_filter.mp hx).1
                · exact List.mem_of_mem_drop hx
              exact hvalid _ (List.getElem_mem hidx) x this
          rcases mem_splitByE FastBP.bp (hget.symm ▸ hfb) with hin1 | hin2
          · apply ih _ hmem_s h1 (by simpa using hlen)
            intro i hi1 hi2
            by_cases heq : i = idx
            · subst heq; refine ⟨fb, ?_, horig⟩; simpa [List.getElem_set_self] using hin1
            · rw [List.getElem_set_ne (Ne.symm heq)]; exact hmem i hi1 (by simpa using hi2)
          · apply ih _ hmem_s2 h2 (by simpa using hlen)
            intro i hi1 hi2
            by_cases heq : i = idx
            · subst heq; refine ⟨fb, ?_, horig⟩; simpa [List.getElem_set_self] using hin2
            · rw [List.getElem_set_ne (Ne.symm heq)]; exact hmem i hi1 (by simpa using hi2)
        · have hset : sets.set idx (splitByE FastBP.bp (sets.getD idx [])).1 = sets :=
            List.set_eq_of_length_le (Nat.le_of_not_lt hidx)
          rw [hset] at h1
          exact ih sets hvalid h1 hlen hmem

/-! ### 3. `FastIvl` + Exact `aMinsFast` + `checkHybridFast` -/

structure FastIvl where
  orig : ChoiceRec
  a : ℕ
  slo : ℕ
  b00 : BoxPair
  b10 : BoxPair
  b01 : BoxPair
  b11 : BoxPair

def FastIvl.Valid (up10 up01 up11 : ChoiceRec → ChoiceRec) (fc : FastIvl) : Prop :=
  fc.a = fc.orig.a ∧ fc.slo = fc.orig.slo ∧
  fc.b00 = toBoxPair fc.orig ∧
  fc.b10 = toBoxPair (up10 fc.orig) ∧
  fc.b01 = toBoxPair (up01 fc.orig) ∧
  fc.b11 = toBoxPair (up11 fc.orig)

def insertAMin (a s : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(a, s)]
  | (a', s') :: rest =>
    if a == a' then (a', min s s') :: rest
    else (a', s') :: insertAMin a s rest

def aMinsFast (l : List FastIvl) : List (ℕ × ℕ) :=
  l.foldl (fun acc fc => insertAMin fc.a fc.slo acc) []

private theorem mem_insertAMin_self (a s : ℕ) (acc : List (ℕ × ℕ)) :
    ∃ m, (a, m) ∈ insertAMin a s acc ∧ m ≤ s := by
  induction acc with
  | nil => exact ⟨s, List.mem_cons_self .., le_rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨a', s'⟩
    simp only [insertAMin]
    split_ifs with h
    · have ha : a = a' := beq_iff_eq.mp h
      subst ha
      exact ⟨min s s', List.mem_cons_self .., Nat.min_le_left s s'⟩
    · obtain ⟨m, hm, hle⟩ := ih
      exact ⟨m, List.mem_cons_of_mem _ hm, hle⟩

private theorem mem_insertAMin_old (a s : ℕ) {acc : List (ℕ × ℕ)} {a0 m0 : ℕ}
    (h0 : (a0, m0) ∈ acc) :
    ∃ m, (a0, m) ∈ insertAMin a s acc ∧ m ≤ m0 := by
  induction acc with
  | nil => cases h0
  | cons hd tl ih =>
    rcases hd with ⟨a', s'⟩
    simp only [insertAMin]
    rcases List.mem_cons.mp h0 with heq | htl
    · injection heq with ha hm; subst ha; subst hm
      split_ifs with h
      · exact ⟨min s m0, List.mem_cons_self .., Nat.min_le_right s m0⟩
      · exact ⟨m0, List.mem_cons_self .., le_rfl⟩
    · split_ifs with h
      · exact ⟨m0, List.mem_cons_of_mem _ htl, le_rfl⟩
      · obtain ⟨m, hm, hle⟩ := ih htl
        exact ⟨m, List.mem_cons_of_mem _ hm, hle⟩

theorem mem_aMinsFast {fc : FastIvl} {l : List FastIvl} (hfc : fc ∈ l) :
    ∃ m, (fc.a, m) ∈ aMinsFast l ∧ m ≤ fc.slo := by
  suffices ∀ acc : List (ℕ × ℕ),
      (fc ∈ l → ∃ m, (fc.a, m) ∈ l.foldl (fun a x => insertAMin x.a x.slo a) acc ∧ m ≤ fc.slo) ∧
      (∀ m0, (fc.a, m0) ∈ acc →
        ∃ m, (fc.a, m) ∈ l.foldl (fun a x => insertAMin x.a x.slo a) acc ∧ m ≤ m0) from
    (this []).1 hfc
  clear hfc
  intro acc
  induction l generalizing acc with
  | nil =>
    exact ⟨fun h => False.elim (List.not_mem_nil h), fun m0 h0 => ⟨m0, h0, le_rfl⟩⟩
  | cons y ys ih =>
    simp only [List.foldl_cons]
    constructor
    · intro hmem
      rcases List.mem_cons.mp hmem with rfl | hys
      · obtain ⟨m1, hm1, hle1⟩ := mem_insertAMin_self fc.a fc.slo acc
        obtain ⟨m2, hm2, hle2⟩ := (ih (insertAMin fc.a fc.slo acc)).2 m1 hm1
        exact ⟨m2, hm2, hle2.trans hle1⟩
      · exact (ih _).1 hys
    · intro m0 h0
      obtain ⟨m1, hm1, hle1⟩ := mem_insertAMin_old y.a y.slo h0
      obtain ⟨m2, hm2, hle2⟩ := (ih (insertAMin y.a y.slo acc)).2 m1 hm1
      exact ⟨m2, hm2, hle2.trans hle1⟩

theorem pairEdge5B_mono {a1 s1 s1' a2 s2 s2' : ℕ}
    (h1 : s1 ≤ s1') (h2 : s2 ≤ s2')
    (he : pairEdge5B a1 s1 a2 s2 = true) : pairEdge5B a1 s1' a2 s2' = true := by
  unfold pairEdge5B at he ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at he ⊢
  omega

def boxAdjFast (cur : List (List FastIvl)) : List ℕ :=
  let m := cur.length
  let mins := cur.map aMinsFast
  (List.range m).map (fun i =>
    let mi := mins.getD i []
    (List.range m).foldl (fun acc j =>
      if i == j then acc
      else
        let mj := mins.getD j []
        if mi.all (fun (a1, s1) => mj.all (fun (a2, s2) => pairEdge5B a1 s1 a2 s2)) then
          acc ||| (1 <<< j)
        else acc) 0)

def findFirstFailMisGoD (bprofs : List FastProf) (part : List ℕ) (m : ℕ)
    (up00 up10 up01 up11 : List BoxPair) (fW5 : ℕ) : List ℕ → Option (ℕ × ℕ)
  | [] => none
  | fD5 :: ds =>
    let bps := (List.range m).map (fun i =>
      let gw := ((fW5 >>> i) &&& 1) == 0
      let gd := ((fD5 >>> i) &&& 1) == 0
      if !gw && !gd then up00.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
      else if gw && !gd then up10.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
      else if !gw && gd then up01.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
      else up11.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩)
    if fastCoversChoices bprofs part bps then findFirstFailMisGoD bprofs part m up00 up10 up01 up11 fW5 ds
    else some (fW5, fD5)

def findFirstFailMisGoW (bprofs : List FastProf) (part : List ℕ) (m : ℕ)
    (up00 up10 up01 up11 : List BoxPair) (mis : List ℕ) : List ℕ → Option (ℕ × ℕ)
  | [] => none
  | fW5 :: ws =>
    match findFirstFailMisGoD bprofs part m up00 up10 up01 up11 fW5 mis with
    | some p => some p
    | none => findFirstFailMisGoW bprofs part m up00 up10 up01 up11 mis ws

def findFirstFailMis (bprofs : List FastProf) (part : List ℕ) (m : ℕ)
    (up00 up10 up01 up11 : List BoxPair) (mis : List ℕ) : Option (ℕ × ℕ) :=
  findFirstFailMisGoW bprofs part m up00 up10 up01 up11 mis mis

private theorem findFirstFailMisGoD_none_iff (bprofs : List FastProf) (part : List ℕ) (m : ℕ)
    (up00 up10 up01 up11 : List BoxPair) (fW5 : ℕ) (ds : List ℕ) :
    findFirstFailMisGoD bprofs part m up00 up10 up01 up11 fW5 ds = none ↔
      (ds.all (fun fD5 =>
        let bps := (List.range m).map (fun i =>
          let gw := ((fW5 >>> i) &&& 1) == 0
          let gd := ((fD5 >>> i) &&& 1) == 0
          if !gw && !gd then up00.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
          else if gw && !gd then up10.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
          else if !gw && gd then up01.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
          else up11.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩)
        fastCoversChoices bprofs part bps)) = true := by
  induction ds with
  | nil => simp [findFirstFailMisGoD]
  | cons fD5 dst ihD =>
    simp only [findFirstFailMisGoD, List.all_cons]
    by_cases hc : fastCoversChoices bprofs part ((List.range m).map (fun i =>
        let gw := ((fW5 >>> i) &&& 1) == 0
        let gd := ((fD5 >>> i) &&& 1) == 0
        if !gw && !gd then up00.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
        else if gw && !gd then up10.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
        else if !gw && gd then up01.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
        else up11.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩)) = true
    · rw [if_pos hc, ihD, hc, Bool.true_and]
    · rw [if_neg hc, Bool.eq_false_iff.mpr hc, Bool.false_and]; simp only [reduceCtorEq]

private theorem findFirstFailMis_none_iff (bprofs : List FastProf) (part : List ℕ) (m : ℕ)
    (up00 up10 up01 up11 : List BoxPair) (mis : List ℕ) :
    findFirstFailMis bprofs part m up00 up10 up01 up11 mis = none ↔
      (mis.all (fun fW5 =>
        mis.all (fun fD5 =>
          let bps := (List.range m).map (fun i =>
            let gw := ((fW5 >>> i) &&& 1) == 0
            let gd := ((fD5 >>> i) &&& 1) == 0
            if !gw && !gd then up00.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
            else if gw && !gd then up10.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
            else if !gw && gd then up01.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
            else up11.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩)
          fastCoversChoices bprofs part bps))) = true := by
  unfold findFirstFailMis
  suffices ∀ ws,
      findFirstFailMisGoW bprofs part m up00 up10 up01 up11 mis ws = none ↔
        (ws.all (fun fW5 => mis.all (fun fD5 =>
          let bps := (List.range m).map (fun i =>
            let gw := ((fW5 >>> i) &&& 1) == 0
            let gd := ((fD5 >>> i) &&& 1) == 0
            if !gw && !gd then up00.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
            else if gw && !gd then up10.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
            else if !gw && gd then up01.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
            else up11.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩)
          fastCoversChoices bprofs part bps))) = true from this mis
  intro ws
  induction ws with
  | nil => simp [findFirstFailMisGoW]
  | cons fW5 wst ihW =>
    simp only [findFirstFailMisGoW, List.all_cons]
    rw [Bool.and_eq_true]
    cases hd : findFirstFailMisGoD bprofs part m up00 up10 up01 up11 fW5 mis with
    | none =>
      have hd' := (findFirstFailMisGoD_none_iff bprofs part m up00 up10 up01 up11 fW5 mis).mp hd
      rw [ihW, hd']; simp only [true_and]
    | some p =>
      have hne : findFirstFailMisGoD bprofs part m up00 up10 up01 up11 fW5 mis ≠ none := by rw [hd]; simp
      have hff : ¬ (mis.all (fun fD5 =>
          let bps := (List.range m).map (fun i =>
            let gw := ((fW5 >>> i) &&& 1) == 0
            let gd := ((fD5 >>> i) &&& 1) == 0
            if !gw && !gd then up00.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
            else if gw && !gd then up10.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
            else if !gw && gd then up01.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
            else up11.getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩)
          fastCoversChoices bprofs part bps)) = true := fun ht =>
        hne ((findFirstFailMisGoD_none_iff bprofs part m up00 up10 up01 up11 fW5 mis).mpr ht)
      simp only [reduceCtorEq, false_iff, not_and]
      intro ht; exact (hff ht).elim

def activeBP (fW5 fD5 i : ℕ) (fc : FastIvl) : BoxPair :=
  let gw := ((fW5 >>> i) &&& 1) == 0
  let gd := ((fD5 >>> i) &&& 1) == 0
  if !gw && !gd then fc.b00
  else if gw && !gd then fc.b10
  else if !gw && gd then fc.b01
  else fc.b11

def tryEdgeSplitAtGoJ (mins : List (List (ℕ × ℕ))) (i : ℕ) (si : List FastIvl) (ai : ℕ) :
    List ℕ → Option (ℕ × List FastIvl × List FastIvl)
  | [] => none
  | j :: js =>
    if i == j || ((ai >>> j) &&& 1) == 1 then tryEdgeSplitAtGoJ mins i si ai js
    else
      let mj := mins.getD j []
      let e1 := si.filter (fun fc => mj.all (fun (a2, s2) => pairEdge5B fc.a fc.slo a2 s2))
      let e2 := si.filter (fun fc => !(mj.all (fun (a2, s2) => pairEdge5B fc.a fc.slo a2 s2)))
      if !e1.isEmpty && !e2.isEmpty then some (i, e1, e2)
      else tryEdgeSplitAtGoJ mins i si ai js

def tryEdgeSplitAt (m : ℕ) (mins : List (List (ℕ × ℕ))) (adj : List ℕ)
    (cur : List (List FastIvl)) (i : ℕ) : Option (ℕ × List FastIvl × List FastIvl) :=
  let si := cur.getD i []
  if si.length ≤ 1 then none
  else tryEdgeSplitAtGoJ mins i si (adj.getD i 0) (List.range m)

def pickHybridSplitGoBest (w4f d4f failFW failFD : ℕ) (i : ℕ) (best : Option (ℕ × ℕ)) :
    List (List FastIvl) → Option ℕ
  | [] => best.map Prod.fst
  | s :: rest =>
    let best' :=
      if 1 < s.length then
        let sc0 := spreadScoreBPs (s.map (activeBP failFW failFD i))
        let sc := if i == w4f || i == d4f then sc0 + 100000000000000000 else sc0
        match best with
        | none => some (i, sc)
        | some (_, bsc) => if bsc < sc then some (i, sc) else best
      else best
    pickHybridSplitGoBest w4f d4f failFW failFD (i + 1) best' rest

def pickHybridSplit (m w4f d4f failFW failFD : ℕ) (mins : List (List (ℕ × ℕ))) (adj : List ℕ)
    (cur : List (List FastIvl)) : Option (ℕ × List FastIvl × List FastIvl) :=
  let edgeTry :=
    match tryEdgeSplitAt m mins adj cur w4f with
    | some r => some r
    | none =>
      match tryEdgeSplitAt m mins adj cur d4f with
      | some r => some r
      | none => (List.range m).findSome? (tryEdgeSplitAt m mins adj cur)
  match edgeTry with
  | some r => some r
  | none =>
    match pickHybridSplitGoBest w4f d4f failFW failFD 0 none cur with
    | none => none
    | some idx =>
      let (s1, s2) := splitByE (activeBP failFW failFD idx) (cur.getD idx [])
      some (idx, s1, s2)

private theorem tryEdgeSplitAt_spec {m : ℕ} {mins : List (List (ℕ × ℕ))} {adj : List ℕ}
    {cur : List (List FastIvl)} {i idx : ℕ} {s1 s2 : List FastIvl}
    (h : tryEdgeSplitAt m mins adj cur i = some (idx, s1, s2)) :
    idx = i ∧
    (∀ x ∈ s1, x ∈ cur.getD idx []) ∧
    (∀ x ∈ s2, x ∈ cur.getD idx []) ∧
    (∀ x ∈ cur.getD idx [], x ∈ s1 ∨ x ∈ s2) := by
  unfold tryEdgeSplitAt at h
  dsimp only at h
  split_ifs at h with hle
  suffices ∀ (js : List ℕ),
      tryEdgeSplitAtGoJ mins i (cur.getD i []) (adj.getD i 0) js = some (idx, s1, s2) →
      idx = i ∧
      (∀ x ∈ s1, x ∈ cur.getD idx []) ∧
      (∀ x ∈ s2, x ∈ cur.getD idx []) ∧
      (∀ x ∈ cur.getD idx [], x ∈ s1 ∨ x ∈ s2) from this (List.range m) h
  intro js
  induction js with
  | nil => intro h0; cases h0
  | cons j rest ih =>
    intro h0
    unfold tryEdgeSplitAtGoJ at h0
    dsimp only at h0
    split_ifs at h0 with hskip hne
    · exact ih h0
    · injection h0 with h0'; injection h0' with hidx hpair; injection hpair with hs1 hs2
      subst hidx; subst hs1; subst hs2
      refine ⟨rfl, fun x hx => (List.mem_filter.mp hx).1,
        fun x hx => (List.mem_filter.mp hx).1, fun x hx => ?_⟩
      cases hp : (mins.getD j []).all (fun (a2, s2) => pairEdge5B x.a x.slo a2 s2)
      · right; exact List.mem_filter.mpr ⟨hx, by rw [hp]; rfl⟩
      · left; exact List.mem_filter.mpr ⟨hx, hp⟩
    · exact ih h0

private theorem pickHybridSplit_spec {m w4f d4f failFW failFD : ℕ}
    {mins : List (List (ℕ × ℕ))} {adj : List ℕ} {cur : List (List FastIvl)}
    {idx : ℕ} {s1 s2 : List FastIvl}
    (h : pickHybridSplit m w4f d4f failFW failFD mins adj cur = some (idx, s1, s2)) :
    (∀ x ∈ s1, x ∈ cur.getD idx []) ∧
    (∀ x ∈ s2, x ∈ cur.getD idx []) ∧
    (∀ x ∈ cur.getD idx [], x ∈ s1 ∨ x ∈ s2) := by
  unfold pickHybridSplit at h
  dsimp only at h
  have hedge : ∀ r, (match tryEdgeSplitAt m mins adj cur w4f with
      | some r => some r
      | none =>
        match tryEdgeSplitAt m mins adj cur d4f with
        | some r => some r
        | none => (List.range m).findSome? (tryEdgeSplitAt m mins adj cur)) = some r →
      (∀ x ∈ r.2.1, x ∈ cur.getD r.1 []) ∧
      (∀ x ∈ r.2.2, x ∈ cur.getD r.1 []) ∧
      (∀ x ∈ cur.getD r.1 [], x ∈ r.2.1 ∨ x ∈ r.2.2) := by
    intro ⟨idx', s1', s2'⟩ he
    cases hw : tryEdgeSplitAt m mins adj cur w4f with
    | some r =>
      rw [hw] at he; injection he with hr; subst hr
      exact (tryEdgeSplitAt_spec hw).2
    | none =>
      rw [hw] at he
      cases hd : tryEdgeSplitAt m mins adj cur d4f with
      | some r =>
        rw [hd] at he; injection he with hr; subst hr
        exact (tryEdgeSplitAt_spec hd).2
      | none =>
        rw [hd] at he
        obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some he
        exact (tryEdgeSplitAt_spec hi).2
  cases he : (match tryEdgeSplitAt m mins adj cur w4f with
      | some r => some r
      | none =>
        match tryEdgeSplitAt m mins adj cur d4f with
        | some r => some r
        | none => (List.range m).findSome? (tryEdgeSplitAt m mins adj cur)) with
  | some r =>
    rw [he] at h; injection h with hr; subst hr
    exact hedge _ he
  | none =>
    rw [he] at h
    cases hb : pickHybridSplitGoBest w4f d4f failFW failFD 0 none cur with
    | none => rw [hb] at h; cases h
    | some idx' =>
      rw [hb] at h; injection h with h'; injection h' with hidx hpair; injection hpair with hs1 hs2
      subst hidx; subst hs1; subst hs2
      refine ⟨?_, ?_, fun x hx => mem_splitByE _ hx⟩
      · intro x hx
        unfold splitByE at hx; dsimp only at hx; split_ifs at hx
        · exact (List.mem_filter.mp hx).1
        · exact List.mem_of_mem_take hx
      · intro x hx
        unfold splitByE at hx; dsimp only at hx; split_ifs at hx
        · exact (List.mem_filter.mp hx).1
        · exact List.mem_of_mem_drop hx

def checkHybridFast (w4f d4f : ℕ) : ℕ → List FastProf → List ℕ → List (List FastIvl) → Bool
  | 0, _, _, _ => false
  | fuel + 1, bprofs, part, cur =>
    let up00 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b00))
    if fastCoversChoices bprofs part up00 then true
    else
      let m := cur.length
      let mins := cur.map aMinsFast
      let adj := (List.range m).map (fun i =>
        let mi := mins.getD i []
        (List.range m).foldl (fun acc j =>
          if i == j then acc
          else
            let mj := mins.getD j []
            if mi.all (fun (a1, s1) => mj.all (fun (a2, s2) => pairEdge5B a1 s1 a2 s2)) then
              acc ||| (1 <<< j)
            else acc) 0)
      let failOpt : Option (ℕ × ℕ) :=
        if adj.any (fun a => a != 0) then
          let mis := allMis m adj
          let up10 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b10))
          let up01 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b01))
          let up11 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b11))
          findFirstFailMis bprofs part m up00 up10 up01 up11 mis
        else some ((1 <<< m) - 1, (1 <<< m) - 1)
      match failOpt with
      | none => true
      | some (failFW, failFD) =>
        match pickHybridSplit m w4f d4f failFW failFD mins adj cur with
        | none => false
        | some (idx, s1, s2) =>
          checkHybridFast w4f d4f fuel bprofs part (cur.set idx s1) &&
          checkHybridFast w4f d4f fuel bprofs part (cur.set idx s2)

private theorem foldl_or_bit_iff' (m : ℕ) (P : ℕ → Bool) (acc k : ℕ) :
    ((List.range m).foldl (fun a j => if P j then a ||| (1 <<< j) else a) acc >>> k) &&& 1 = 1 ↔
      ((acc >>> k) &&& 1 = 1 ∨ (k < m ∧ P k = true)) := by
  induction m generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hbit : ∀ mask i j, (((mask ||| (1 <<< i)) >>> j) &&& 1) =
        if j = i then 1 else ((mask >>> j) &&& 1) := by
      intro mask i j
      rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have htb := Nat.testBit_or mask (1 <<< i) j
      have h1 : (1 <<< i).testBit j = decide (j = i) := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; by_cases h : i = j <;> simp [h, eq_comm]
      rw [h1] at htb
      have heq1 : (mask ||| 1 <<< i) / 2 ^ j % 2 = if (mask ||| 1 <<< i).testBit j then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt := Nat.mod_lt ((mask ||| 1 <<< i) / 2 ^ j) (by decide : 0 < 2)
        by_cases h : (mask ||| 1 <<< i) / 2 ^ j % 2 = 1 <;> simp [h] <;> omega
      have heq2 : mask / 2 ^ j % 2 = if mask.testBit j then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt := Nat.mod_lt (mask / 2 ^ j) (by decide : 0 < 2)
        by_cases h : mask / 2 ^ j % 2 = 1 <;> simp [h] <;> omega
      rw [heq1, heq2, htb]; by_cases h : j = i <;> simp [h]
    split_ifs with hPn
    · rw [hbit]
      split_ifs with hkn
      · subst hkn; simp [hPn]
      · rw [ih acc]; constructor
        · rintro (h | ⟨hlt, hp⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Nat.lt_succ_of_lt hlt, hp⟩
        · rintro (h | ⟨hlt, hp⟩)
          · exact Or.inl h
          · exact Or.inr ⟨by omega, hp⟩
    · rw [ih acc]; constructor
      · rintro (h | ⟨hlt, hp⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Nat.lt_succ_of_lt hlt, hp⟩
      · rintro (h | ⟨hlt, hp⟩)
        · exact Or.inl h
        · have : k ≠ n := by intro heq; subst heq; exact hPn hp
          exact Or.inr ⟨by omega, hp⟩

private theorem foldl_or_lt_two_pow' (m : ℕ) (P : ℕ → Bool) (acc : ℕ) (hacc : acc < 1 <<< m) :
    (List.range m).foldl (fun a j => if P j then a ||| (1 <<< j) else a) acc < 1 <<< m := by
  suffices ∀ n ≤ m, (List.range n).foldl (fun a j => if P j then a ||| (1 <<< j) else a) acc < 1 <<< m from
    this m le_rfl
  intro n hn
  induction n with
  | zero => simpa using hacc
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih (by omega)
    split_ifs
    · have hk : 1 <<< k < 1 <<< m := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      simpa [Nat.shiftLeft_eq] using Nat.or_lt_two_pow
        (by simpa [Nat.shiftLeft_eq] using hprev) (by simpa [Nat.shiftLeft_eq] using hk)
    · exact hprev

private theorem pairEdge5B_symm' (a1 s1 a2 s2 : ℕ) :
    pairEdge5B a1 s1 a2 s2 = pairEdge5B a2 s2 a1 s1 := by
  unfold pairEdge5B; rw [Nat.add_comm a1 a2, Nat.add_comm s1 s2]

theorem exists_prof_of_checkHybridFast (upFn : ℕ → ℕ → ℕ → ChoiceRec → ChoiceRec)
    (w4f d4f fuel : ℕ) (bprofs : List ProfId) (naSlots : ℕ)
    (part w0s d0s : List ℕ) (cur : List (List FastIvl))
    (hvalid : ∀ i (hi : i < cur.length), ∀ fc ∈ cur[i]'hi,
      fc.Valid (upFn i 2 (d0s.getD i 0)) (upFn i (w0s.getD i 0) 2) (upFn i 2 2))
    (hchk : checkHybridFast w4f d4f fuel (bprofs.map (mkFastProf naSlots)) part cur = true)
    (xs : List ChoiceRec) (hlen : xs.length = cur.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < cur.length),
      ∃ fc ∈ cur[i]'h2, fc.orig = xs[i]'h1)
    (badW5 badD5 : ℕ) (hWlt : badW5 < 1 <<< cur.length) (hDlt : badD5 < 1 <<< cur.length)
    (hW_ind : ∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
      pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (((badW5 >>> i) &&& 1) = 1 ∧ ((badW5 >>> j) &&& 1) = 1))
    (hD_ind : ∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
      pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (((badD5 >>> i) &&& 1) = 1 ∧ ((badD5 >>> j) &&& 1) = 1)) :
    ∃ pid ∈ bprofs, ∃ fW5 fD5 : ℕ,
      (∀ i < xs.length, ((fW5 >>> i) &&& 1) = 0 → ((badW5 >>> i) &&& 1) = 0) ∧
      (∀ i < xs.length, ((fD5 >>> i) &&& 1) = 0 → ((badD5 >>> i) &&& 1) = 0) ∧
      let ys := (xs.zip (List.range xs.length)).map (fun (x, i) =>
        let gw := ((fW5 >>> i) &&& 1) == 0
        let gd := ((fD5 >>> i) &&& 1) == 0
        if !gw && !gd then x
        else upFn i (if gw then 2 else w0s.getD i 0) (if gd then 2 else d0s.getD i 0) x)
      ∃ cs : List Bool,
        cs.length = ys.length ∧
        (∀ i (h1 : i < cs.length) (h2 : i < ys.length), cs[i]'h1 = true → (ys[i]'h2).has2 = true) ∧
        profClosesConcrete naSlots part (pickChoices ys cs) pid = true := by
  induction fuel generalizing cur with
  | zero => simp [checkHybridFast] at hchk
  | succ k ih =>
    unfold checkHybridFast at hchk
    dsimp only at hchk
    by_cases hcov : fastCoversChoices (bprofs.map (mkFastProf naSlots)) part
        (cur.map (fun s => boxSummaryBP (s.map FastIvl.b00))) = true
    · -- Closed without E5: fW5 = fD5 = (1 <<< m) - 1
      have hmap00 : cur.map (fun s => boxSummaryBP (s.map FastIvl.b00)) =
          (cur.map (fun s => s.map FastIvl.orig)).map boxSummary := by
        rw [List.map_map]
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        have hi : i < cur.length := by simpa using hi1
        simp only [List.getElem_map, Function.comp_def]
        have hbp : (cur[i]'hi).map FastIvl.b00 = ((cur[i]'hi).map FastIvl.orig).map toBoxPair := by
          rw [List.map_map]
          exact List.map_congr_left (fun fc hfc => (hvalid i hi fc hfc).2.2.1)
        rw [hbp, boxSummaryBP_map_toBoxPair]
      rw [hmap00] at hcov
      obtain ⟨pid, hpid, cs, hclen, hcok, hclose⟩ :=
        exists_of_fastCoversChoices (by simpa using hlen) (fun i h1 h2 => by
          have hi : i < cur.length := by simpa using h2
          obtain ⟨fc, hfc, horig⟩ := hmem i h1 hi
          simp only [List.getElem_map]
          exact List.mem_map.mpr ⟨fc, hfc, horig⟩) hcov
      have hfull_bit : ∀ i < xs.length, ((((1 <<< xs.length) - 1) >>> i) &&& 1) = 1 := by
        intro i hi
        rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
        have htb : ((1 <<< xs.length) - 1).testBit i = true := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
        rw [Nat.testBit_eq_decide_div_mod_eq] at htb
        simpa using htb
      have hys_eq : (xs.zip (List.range xs.length)).map (fun (x, i) =>
          let gw := ((((1 <<< xs.length) - 1) >>> i) &&& 1) == 0
          let gd := ((((1 <<< xs.length) - 1) >>> i) &&& 1) == 0
          if !gw && !gd then x
          else upFn i (if gw then 2 else w0s.getD i 0) (if gd then 2 else d0s.getD i 0) x) = xs := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
        have hb := hfull_bit i hi2
        simp [hb]
      refine ⟨pid, hpid, (1 <<< xs.length) - 1, (1 <<< xs.length) - 1,
        fun i hi h0 => by have := hfull_bit i hi; omega,
        fun i hi h0 => by have := hfull_bit i hi; omega, ?_⟩
      dsimp only; rw [hys_eq]
      exact ⟨cs, hclen, hcok, hclose⟩
    · rw [if_neg hcov] at hchk
      set m := cur.length
      set adj := boxAdjFast cur
      have hadj_def : (List.range m).map (fun i =>
          let mi := (cur.map aMinsFast).getD i []
          (List.range m).foldl (fun acc j =>
            if i == j then acc
            else
              let mj := (cur.map aMinsFast).getD j []
              if mi.all (fun (a1, s1) => mj.all (fun (a2, s2) => pairEdge5B a1 s1 a2 s2)) then
                acc ||| (1 <<< j)
              else acc) 0) = adj := rfl
      cases hfail : (if adj.any (fun a => a != 0) then
          let mis := allMis m adj
          let up00 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b00))
          let up10 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b10))
          let up01 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b01))
          let up11 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b11))
          findFirstFailMis (bprofs.map (mkFastProf naSlots)) part m up00 up10 up01 up11 mis
        else some ((1 <<< m) - 1, (1 <<< m) - 1)) with
      | none =>
        -- Closed via E5!
        have hany : adj.any (fun a => a != 0) = true := by
          by_contra hno
          have hf : adj.any (fun a => a != 0) = false := Bool.eq_false_iff.mpr hno
          simp [hf] at hfail
        simp only [hany, ↓reduceIte] at hfail
        have he5 := (findFirstFailMis_none_iff _ _ _ _ _ _ _ _).mp hfail
        have hadj_bit' : ∀ i < m, ∀ j < m,
            ((adj.getD i 0 >>> j) &&& 1) = 1 ↔
              (i ≠ j ∧ ((cur.map aMinsFast).getD i []).all (fun (a1, s1) =>
                ((cur.map aMinsFast).getD j []).all (fun (a2, s2) => pairEdge5B a1 s1 a2 s2)) = true) := by
          intro i hi j hj
          have hget : adj.getD i 0 = adj[i]'(by simp [adj, boxAdjFast, m, hi]) :=
            List.getD_eq_getElem adj 0 (by simp [adj, boxAdjFast, m, hi])
          rw [hget]
          simp only [adj, boxAdjFast, List.getElem_map, List.getElem_range]
          have hfn : (fun acc j' =>
              if (i == j') = true then acc
              else if ((cur.map aMinsFast).getD i []).all (fun (a1, s1) =>
                  ((cur.map aMinsFast).getD j' []).all (fun (a2, s2) => pairEdge5B a1 s1 a2 s2)) = true
                then acc ||| 1 <<< j' else acc) =
              (fun acc j' =>
                if ((!(i == j')) && ((cur.map aMinsFast).getD i []).all (fun (a1, s1) =>
                  ((cur.map aMinsFast).getD j' []).all (fun (a2, s2) => pairEdge5B a1 s1 a2 s2))) = true
                then acc ||| 1 <<< j' else acc) := by
            funext acc j'; cases (i == j') <;>
              simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
          rw [hfn, foldl_or_bit_iff']
          simp [m, hj]
        have hsym : ∀ i < m, ∀ j < m, ((adj.getD i 0 >>> j) &&& 1) = 1 → ((adj.getD j 0 >>> i) &&& 1) = 1 := by
          intro i hi j hj hbit
          rw [hadj_bit' i hi j hj] at hbit
          rw [hadj_bit' j hj i hi]
          refine ⟨hbit.1.symm, ?_⟩
          rw [List.all_eq_true]
          intro p2 hp2
          rcases p2 with ⟨a2, s2⟩
          rw [List.all_eq_true]
          intro p1 hp1
          rcases p1 with ⟨a1, s1⟩
          have := List.all_eq_true.mp (List.all_eq_true.mp hbit.2 (a1, s1) hp1) (a2, s2) hp2
          dsimp only at this ⊢
          rw [pairEdge5B_symm']; exact this
        have hirref : ∀ i < m, ((adj.getD i 0 >>> i) &&& 1) = 0 := by
          intro i hi
          have hle1 : ((adj.getD i 0 >>> i) &&& 1) ≤ 1 := Nat.and_le_right
          by_contra hne
          have h1 : ((adj.getD i 0 >>> i) &&& 1) = 1 := by omega
          exact ((hadj_bit' i hi i hi).mp h1).1 rfl
        have hbound : ∀ i < m, adj.getD i 0 < 1 <<< m := by
          intro i hi
          have hget : adj.getD i 0 = adj[i]'(by simp [adj, boxAdjFast, m, hi]) :=
            List.getD_eq_getElem adj 0 (by simp [adj, boxAdjFast, m, hi])
          rw [hget]
          simp only [adj, boxAdjFast, List.getElem_map, List.getElem_range]
          have hfn : (fun acc j' =>
              if (i == j') = true then acc
              else if ((cur.map aMinsFast).getD i []).all (fun (a1, s1) =>
                  ((cur.map aMinsFast).getD j' []).all (fun (a2, s2) => pairEdge5B a1 s1 a2 s2)) = true
                then acc ||| 1 <<< j' else acc) =
              (fun acc j' =>
                if ((!(i == j')) && ((cur.map aMinsFast).getD i []).all (fun (a1, s1) =>
                  ((cur.map aMinsFast).getD j' []).all (fun (a2, s2) => pairEdge5B a1 s1 a2 s2))) = true
                then acc ||| 1 <<< j' else acc) := by
            funext acc j'; cases (i == j') <;>
              simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
          rw [hfn]
          exact foldl_or_lt_two_pow' m _ 0 (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.two_pow_pos m)
        have hEdgeOfBit : ∀ i (hi : i < m) j (hj : j < m), ((adj.getD i 0 >>> j) &&& 1) = 1 →
            i ≠ j ∧ pairEdge5B (xs[i]'(by omega)).a (xs[i]'(by omega)).slo
                               (xs[j]'(by omega)).a (xs[j]'(by omega)).slo = true := by
          intro i hi j hj hbit
          obtain ⟨hne, hall⟩ := (hadj_bit' i hi j hj).mp hbit
          refine ⟨hne, ?_⟩
          obtain ⟨fci, hfci, horigi⟩ := hmem i (by omega) hi
          obtain ⟨fcj, hfcj, horigj⟩ := hmem j (by omega) hj
          have hvi := hvalid i hi fci hfci
          have hvj := hvalid j hj fcj hfcj
          obtain ⟨mi, hmi, hlei⟩ := mem_aMinsFast hfci
          obtain ⟨mj, hmj, hlej⟩ := mem_aMinsFast hfcj
          have hgi : (cur.map aMinsFast).getD i [] = aMinsFast (cur[i]'hi) := by
            rw [List.getD_eq_getElem _ _ (by simp [m, hi]), List.getElem_map]
          have hgj : (cur.map aMinsFast).getD j [] = aMinsFast (cur[j]'hj) := by
            rw [List.getD_eq_getElem _ _ (by simp [m, hj]), List.getElem_map]
          rw [hgi, hgj] at hall
          have hpe := List.all_eq_true.mp (List.all_eq_true.mp hall (fci.a, mi) hmi) (fcj.a, mj) hmj
          have hpe' := pairEdge5B_mono hlei hlej hpe
          rw [hvi.1, hvi.2.1, hvj.1, hvj.2.1, horigi, horigj] at hpe'
          exact hpe'
        have mkInd : ∀ bad, (∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
            pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
            ¬ (((bad >>> i) &&& 1) = 1 ∧ ((bad >>> j) &&& 1) = 1)) →
            isIndepMask m adj bad = true := by
          intro bad hind_b
          unfold isIndepMask
          rw [List.all_eq_true]
          intro i hi
          rw [List.mem_range] at hi
          by_cases hbi : ((bad >>> i) &&& 1 == 1) = true
          · simp only [hbi, ↓reduceIte, beq_iff_eq]
            apply Nat.eq_of_testBit_eq; intro j
            simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
            cases hbj : bad.testBit j
            · exact Or.inl rfl
            · right
              cases haj : (adj.getD i 0).testBit j
              · rfl
              · exfalso
                have hjlt : j < m := by
                  by_contra hge
                  have hlt_a := hbound i hi
                  rw [Nat.shiftLeft_eq, one_mul] at hlt_a
                  have hle_j : m ≤ j := Nat.le_of_not_lt hge
                  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_a (Nat.pow_le_pow_right (by decide) hle_j))
                  rw [this] at haj; cases haj
                have hb1 : ((bad >>> i) &&& 1) = 1 := by simpa using hbi
                have hb2 : ((bad >>> j) &&& 1) = 1 := by
                  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
                  rw [Nat.testBit_eq_decide_div_mod_eq] at hbj; simpa using hbj
                have ha1 : ((adj.getD i 0 >>> j) &&& 1) = 1 := by
                  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
                  rw [Nat.testBit_eq_decide_div_mod_eq] at haj; simpa using haj
                obtain ⟨hne, hpe⟩ := hEdgeOfBit i hi j hjlt ha1
                exact hind_b i (by omega) j (by omega) hne hpe ⟨hb1, hb2⟩
          · simp only [hbi, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨fW5, hfW5, hsubW⟩ := exists_maximal_indep_subset hsym hirref hbound hWlt (mkInd badW5 hW_ind)
        obtain ⟨fD5, hfD5, hsubD⟩ := exists_maximal_indep_subset hsym hirref hbound hDlt (mkInd badD5 hD_ind)
        have hcovPair := List.all_eq_true.mp (List.all_eq_true.mp he5 fW5 hfW5) fD5 hfD5
        let ys := (xs.zip (List.range xs.length)).map (fun (x, i) =>
          let gw := ((fW5 >>> i) &&& 1) == 0
          let gd := ((fD5 >>> i) &&& 1) == 0
          if !gw && !gd then x
          else upFn i (if gw then 2 else w0s.getD i 0) (if gd then 2 else d0s.getD i 0) x)
        let curU : List (List ChoiceRec) := (List.range m).map (fun i =>
          let gw := ((fW5 >>> i) &&& 1) == 0
          let gd := ((fD5 >>> i) &&& 1) == 0
          let s := (cur.getD i []).map FastIvl.orig
          if !gw && !gd then s
          else if gw && !gd then s.map (upFn i 2 (d0s.getD i 0))
          else if !gw && gd then s.map (upFn i (w0s.getD i 0) 2)
          else s.map (upFn i 2 2))
        have hbps_eq : (List.range m).map (fun i =>
            let gw := ((fW5 >>> i) &&& 1) == 0
            let gd := ((fD5 >>> i) &&& 1) == 0
            if !gw && !gd then (cur.map (fun s => boxSummaryBP (s.map FastIvl.b00))).getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
            else if gw && !gd then (cur.map (fun s => boxSummaryBP (s.map FastIvl.b10))).getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
            else if !gw && gd then (cur.map (fun s => boxSummaryBP (s.map FastIvl.b01))).getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩
            else (cur.map (fun s => boxSummaryBP (s.map FastIvl.b11))).getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩) =
            curU.map boxSummary := by
          apply List.ext_getElem (by simp [curU])
          intro i hi1 hi2
          have hi : i < cur.length := by simpa [m] using hi1
          simp only [curU, List.getElem_map, List.getElem_range]
          have hgi : cur.getD i [] = cur[i]'hi := List.getD_eq_getElem cur [] hi
          have hg00 : (cur.map (fun s => boxSummaryBP (s.map FastIvl.b00))).getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩ =
              boxSummary ((cur[i]'hi).map FastIvl.orig) := by
            rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
            have : (cur[i]'hi).map FastIvl.b00 = ((cur[i]'hi).map FastIvl.orig).map toBoxPair := by
              rw [List.map_map]; exact List.map_congr_left (fun fc hfc => (hvalid i hi fc hfc).2.2.1)
            rw [this, boxSummaryBP_map_toBoxPair]
          have hg10 : (cur.map (fun s => boxSummaryBP (s.map FastIvl.b10))).getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩ =
              boxSummary (((cur[i]'hi).map FastIvl.orig).map (upFn i 2 (d0s.getD i 0))) := by
            rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
            have : (cur[i]'hi).map FastIvl.b10 = (((cur[i]'hi).map FastIvl.orig).map (upFn i 2 (d0s.getD i 0))).map toBoxPair := by
              rw [List.map_map, List.map_map]; exact List.map_congr_left (fun fc hfc => (hvalid i hi fc hfc).2.2.2.1)
            rw [this, boxSummaryBP_map_toBoxPair]
          have hg01 : (cur.map (fun s => boxSummaryBP (s.map FastIvl.b01))).getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩ =
              boxSummary (((cur[i]'hi).map FastIvl.orig).map (upFn i (w0s.getD i 0) 2)) := by
            rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
            have : (cur[i]'hi).map FastIvl.b01 = (((cur[i]'hi).map FastIvl.orig).map (upFn i (w0s.getD i 0) 2)).map toBoxPair := by
              rw [List.map_map, List.map_map]; exact List.map_congr_left (fun fc hfc => (hvalid i hi fc hfc).2.2.2.2.1)
            rw [this, boxSummaryBP_map_toBoxPair]
          have hg11 : (cur.map (fun s => boxSummaryBP (s.map FastIvl.b11))).getD i ⟨⟨0,0,0⟩,⟨0,0,0⟩,false⟩ =
              boxSummary (((cur[i]'hi).map FastIvl.orig).map (upFn i 2 2)) := by
            rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
            have : (cur[i]'hi).map FastIvl.b11 = (((cur[i]'hi).map FastIvl.orig).map (upFn i 2 2)).map toBoxPair := by
              rw [List.map_map, List.map_map]; exact List.map_congr_left (fun fc hfc => (hvalid i hi fc hfc).2.2.2.2.2)
            rw [this, boxSummaryBP_map_toBoxPair]
          rw [hgi]
          cases (((fW5 >>> i) &&& 1) == 0) <;> cases (((fD5 >>> i) &&& 1) == 0) <;>
            simp only [Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, hg00, hg10, hg01, hg11]
        rw [hbps_eq] at hcovPair
        have hlenU : ys.length = curU.length := by simp [ys, curU, hlen, m]
        have hmemU : ∀ i (h1 : i < ys.length) (h2 : i < curU.length), ys[i]'h1 ∈ curU[i]'h2 := by
          intro i h1 h2
          have hi_x : i < xs.length := by simp [ys] at h1; exact h1
          have hi_c : i < cur.length := by omega
          simp only [ys, curU, List.getElem_map, List.getElem_zip, List.getElem_range]
          have hgi : cur.getD i [] = cur[i]'hi_c := List.getD_eq_getElem cur [] hi_c
          rw [hgi]
          obtain ⟨fc, hfc, horig⟩ := hmem i hi_x hi_c
          have hxm : xs[i]'hi_x ∈ (cur[i]'hi_c).map FastIvl.orig := List.mem_map.mpr ⟨fc, hfc, horig⟩
          cases (((fW5 >>> i) &&& 1) == 0) <;> cases (((fD5 >>> i) &&& 1) == 0) <;>
            first
            | (simp only [Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]; exact hxm)
            | (simp only [Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]; exact List.mem_map_of_mem hxm)
        obtain ⟨pid, hpid, cs, hclen, hcok, hclose⟩ := exists_of_fastCoversChoices hlenU hmemU hcovPair
        exact ⟨pid, hpid, fW5, fD5, fun i hi => hsubW i (by omega), fun i hi => hsubD i (by omega),
          cs, hclen, hcok, hclose⟩
      | some pfail =>
        rcases pfail with ⟨failFW, failFD⟩
        rw [hadj_def] at hchk
        change (match (if adj.any (fun a => a != 0) then
            let mis := allMis m adj
            let up00 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b00))
            let up10 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b10))
            let up01 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b01))
            let up11 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b11))
            findFirstFailMis (bprofs.map (mkFastProf naSlots)) part m up00 up10 up01 up11 mis
          else some ((1 <<< m) - 1, (1 <<< m) - 1)) with
          | none => true
          | some (failFW, failFD) =>
            match pickHybridSplit m w4f d4f failFW failFD (cur.map aMinsFast) adj cur with
            | none => false
            | some (idx, s1, s2) =>
              checkHybridFast w4f d4f k (bprofs.map (mkFastProf naSlots)) part (cur.set idx s1) &&
              checkHybridFast w4f d4f k (bprofs.map (mkFastProf naSlots)) part (cur.set idx s2)) = true at hchk
        rw [hfail] at hchk
        dsimp only at hchk
        cases hsp : pickHybridSplit m w4f d4f failFW failFD (cur.map aMinsFast) adj cur with
        | none => rw [hsp] at hchk; cases hchk
        | some r =>
          rcases r with ⟨idx, s1, s2⟩
          rw [hsp] at hchk
          simp only [Bool.and_eq_true] at hchk
          obtain ⟨h1, h2⟩ := hchk
          obtain ⟨hsub1, hsub2, hcovS⟩ := pickHybridSplit_spec hsp
          by_cases hidx : idx < cur.length
          · have hi_x : idx < xs.length := by omega
            obtain ⟨fc, hfc, horig⟩ := hmem idx hi_x hidx
            have hget : cur.getD idx [] = cur[idx]'hidx := List.getD_eq_getElem cur [] hidx
            have hv1 : ∀ i (hi : i < (cur.set idx s1).length),
                ∀ x ∈ (cur.set idx s1)[i]'hi,
                x.Valid (upFn i 2 (d0s.getD i 0)) (upFn i (w0s.getD i 0) 2) (upFn i 2 2) := by
              intro i hi x hx
              by_cases heq : i = idx
              · subst heq
                simp only [List.getElem_set_self] at hx
                exact hvalid i hidx x (hget ▸ hsub1 x hx)
              · rw [List.getElem_set_ne (Ne.symm heq)] at hx
                exact hvalid i (by simpa using hi) x hx
            have hv2 : ∀ i (hi : i < (cur.set idx s2).length),
                ∀ x ∈ (cur.set idx s2)[i]'hi,
                x.Valid (upFn i 2 (d0s.getD i 0)) (upFn i (w0s.getD i 0) 2) (upFn i 2 2) := by
              intro i hi x hx
              by_cases heq : i = idx
              · subst heq
                simp only [List.getElem_set_self] at hx
                exact hvalid i hidx x (hget ▸ hsub2 x hx)
              · rw [List.getElem_set_ne (Ne.symm heq)] at hx
                exact hvalid i (by simpa using hi) x hx
            rcases hcovS fc (hget.symm ▸ hfc) with hin1 | hin2
            · apply ih _ hv1 h1 (by simpa using hlen) ?_ (by simpa using hWlt) (by simpa using hDlt)
              intro i hi1 hi2
              by_cases heq : i = idx
              · subst heq; refine ⟨fc, ?_, horig⟩; simpa [List.getElem_set_self] using hin1
              · rw [List.getElem_set_ne (Ne.symm heq)]; exact hmem i hi1 (by simpa using hi2)
            · apply ih _ hv2 h2 (by simpa using hlen) ?_ (by simpa using hWlt) (by simpa using hDlt)
              intro i hi1 hi2
              by_cases heq : i = idx
              · subst heq; refine ⟨fc, ?_, horig⟩; simpa [List.getElem_set_self] using hin2
              · rw [List.getElem_set_ne (Ne.symm heq)]; exact hmem i hi1 (by simpa using hi2)
          · have hset : cur.set idx s1 = cur := List.set_eq_of_length_le (Nat.le_of_not_lt hidx)
            rw [hset] at h1
            exact ih cur hvalid h1 hlen hmem hWlt hDlt

/-! ### 4. Fast `checkOneComboI2Fast` + `checkPartI2Fast` + Semantic Extraction -/

def upgradeFromList (tbl : List ChoiceRec) (ih : Bool) (iv : ChoiceRec) : ChoiceRec :=
  if !ih then
    match tbl.find? (fun y => !y.isLW && y.a == iv.a && y.slo == iv.slo && y.shi == iv.shi) with
    | some y => y
    | none => iv
  else if iv.isLW then iv
  else
    match tbl.find? (fun y => !y.isLW && y.a == iv.a && y.slo == iv.slo && y.shi == iv.shi) with
    | some y => y
    | none => iv

theorem upgradeFromList_eq (am wm dm : ℕ) (ih hh1p idp : Bool) (iv : ChoiceRec) :
    upgradeFromList (if !ih then lightPerA am wm dm else heavyIvls am wm dm hh1p idp) ih iv =
      upgradeIvl am wm dm ih hh1p idp iv := by
  cases ih <;> rfl

def checkOneComboI2Fast (part : List ℕ) (bprofs : List FastProf)
    (hmask dmask w4f d4f : ℕ) : Bool :=
  let setsE := partSetsExp part hmask dmask w4f d4f
  let setsC : List (List FastBP) := (setsE.zip (List.range part.length)).map (fun (s, i) =>
    let sm := part.getD i 0
    let am := 31 - sm
    let ih := ((hmask >>> i) &&& 1) == 1
    let wm0 := if i != w4f then 1 else 0
    let dm0 := if i != d4f then 1 else 0
    if !ih then
      let lc := lightComp am wm0 dm0
      [⟨lc, toBoxPair lc⟩]
    else s.map (fun x => ⟨x, toBoxPair x⟩))
  setsE.all (fun s => !s.isEmpty) &&
  (checkBBoxFast 3 bprofs part setsC ||
   let m := part.length
   let w0s := (List.range m).map (fun i => if i != w4f then 1 else 0)
   let d0s := (List.range m).map (fun i => if i != d4f then 1 else 0)
   let fastSets : List (List FastIvl) := (setsE.zip (List.range m)).map (fun (s, i) =>
     let sm := part.getD i 0
     let am := 31 - sm
     let ih := ((hmask >>> i) &&& 1) == 1
     let idp := ((dmask >>> i) &&& 1) == 1
     let hh1p := am == 3 && ih
     let w0 := w0s.getD i 0
     let d0 := d0s.getD i 0
     let t10 := if !ih then lightPerA am 2 d0 else heavyIvls am 2 d0 hh1p idp
     let t01 := if !ih then lightPerA am w0 2 else heavyIvls am w0 2 hh1p idp
     let t11 := if !ih then lightPerA am 2 2 else heavyIvls am 2 2 hh1p idp
     s.map (fun x =>
       ⟨x, x.a, x.slo, toBoxPair x,
        toBoxPair (upgradeFromList t10 ih x),
        toBoxPair (upgradeFromList t01 ih x),
        toBoxPair (upgradeFromList t11 ih x)⟩))
   checkHybridFast w4f d4f 22 bprofs part fastSets)

def checkPartI2Range (part : List ℕ) (hLo hHi : ℕ) : Bool :=
  let m := part.length
  let naSlots := nonaffMask part
  (List.range (hHi - hLo)).all (fun dh =>
    let hmask := hLo + dh
    let hvSlots := slotsMaskOf part hmask
    (List.range (1 <<< m)).all (fun dmask =>
      if (dmask &&& hmask) != dmask then true
      else
        let dpSlots := slotsMaskOf part dmask
        let bprofs := (prunedProfs naSlots hvSlots dpSlots).map (mkFastProf naSlots)
        (List.range m).all (fun w4f =>
          (List.range m).all (fun d4f =>
            checkOneComboI2Fast part bprofs hmask dmask w4f d4f))))

def checkPartI2Fast (part : List ℕ) : Bool :=
  checkPartI2Range part 0 (1 <<< part.length)

theorem exists_prof_of_checkOneComboI2Fast {part : List ℕ} {hmask dmask w4f d4f : ℕ}
    (hpart : ∀ sm ∈ part, 1 ≤ sm ∧ sm ≤ 30)
    (hchk : checkOneComboI2Fast part
      ((prunedProfs (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask)).map
        (mkFastProf (nonaffMask part)))
      hmask dmask w4f d4f = true)
    (xs : List ChoiceRec) (hlen : xs.length = part.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < (partSetsExp part hmask dmask w4f d4f).length),
      xs[i]'h1 ∈ (partSetsExp part hmask dmask w4f d4f)[i]'h2)
    (badW5 badD5 : ℕ) (hWlt : badW5 < 1 <<< part.length) (hDlt : badD5 < 1 <<< part.length)
    (hW_ind : ∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
      pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (((badW5 >>> i) &&& 1) = 1 ∧ ((badW5 >>> j) &&& 1) = 1))
    (hD_ind : ∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
      pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (((badD5 >>> i) &&& 1) = 1 ∧ ((badD5 >>> j) &&& 1) = 1)) :
    let naSlots := nonaffMask part
    let hvSlots := slotsMaskOf part hmask
    let dpSlots := slotsMaskOf part dmask
    let w0s := (List.range part.length).map (fun i => if i != w4f then 1 else 0)
    let d0s := (List.range part.length).map (fun i => if i != d4f then 1 else 0)
    ∃ pid, profAllowedFor naSlots hvSlots dpSlots pid = true ∧
      ∃ fW5 fD5 : ℕ,
        (∀ i < xs.length, ((fW5 >>> i) &&& 1) = 0 → ((badW5 >>> i) &&& 1) = 0) ∧
        (∀ i < xs.length, ((fD5 >>> i) &&& 1) = 0 → ((badD5 >>> i) &&& 1) = 0) ∧
        let ys := (xs.zip (List.range xs.length)).map (fun (x, i) =>
          let gw := ((fW5 >>> i) &&& 1) == 0
          let gd := ((fD5 >>> i) &&& 1) == 0
          if !gw && !gd then x
          else upFnForPart part hmask dmask i (if gw then 2 else w0s.getD i 0) (if gd then 2 else d0s.getD i 0) x)
        ∃ cs : List Bool,
          cs.length = ys.length ∧
          (∀ i (h1 : i < cs.length) (h2 : i < ys.length), cs[i]'h1 = true → (ys[i]'h2).has2 = true) ∧
          profClosesConcrete naSlots part (pickChoices ys cs) pid = true := by
  unfold checkOneComboI2Fast at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
  obtain ⟨_, hfast | hhyb⟩ := hchk
  · -- Fast BBox path
    let setsE := partSetsExp part hmask dmask w4f d4f
    let setsC : List (List FastBP) := (setsE.zip (List.range part.length)).map (fun (s, i) =>
      let sm := part.getD i 0
      let am := 31 - sm
      let ih := ((hmask >>> i) &&& 1) == 1
      let wm0 := if i != w4f then 1 else 0
      let dm0 := if i != d4f then 1 else 0
      if !ih then
        let lc := lightComp am wm0 dm0
        [⟨lc, toBoxPair lc⟩]
      else s.map (fun x => ⟨x, toBoxPair x⟩))
    have hvalidC : ∀ s ∈ setsC, ∀ x ∈ s, x.bp = toBoxPair x.orig := by
      intro s hs x hx
      obtain ⟨⟨se, i⟩, _, rfl⟩ := List.mem_map.mp hs
      dsimp only at hx
      by_cases hih : (!(((hmask >>> i) &&& 1) == 1)) = true
      · rw [if_pos hih] at hx; simp at hx; rw [hx]
      · rw [if_neg hih] at hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; rfl
    let xsC : List ChoiceRec := (xs.zip (List.range xs.length)).map (fun (x, i) =>
      let sm := part.getD i 0
      let am := 31 - sm
      let ih := ((hmask >>> i) &&& 1) == 1
      let wm0 := if i != w4f then 1 else 0
      let dm0 := if i != d4f then 1 else 0
      if !ih then lightComp am wm0 dm0 else x)
    have hlenC : xsC.length = setsC.length := by simp [xsC, setsC, setsE, partSetsExp, hlen]
    have hmemC : ∀ i (h1 : i < xsC.length) (h2 : i < setsC.length),
        ∃ fb ∈ setsC[i]'h2, fb.orig = xsC[i]'h1 := by
      intro i h1 h2
      have hi_x : i < xs.length := by simp [xsC] at h1; exact h1
      have hi_p : i < part.length := by omega
      have hi_e : i < setsE.length := by simp [setsE, partSetsExp, hi_p]
      simp only [xsC, setsC, List.getElem_map, List.getElem_zip, List.getElem_range]
      cases hih : (((hmask >>> i) &&& 1) == 1)
      · simp only [Bool.not_false, ↓reduceIte]
        exact ⟨⟨lightComp (31 - part.getD i 0) (if (i != w4f) = true then 1 else 0)
                 (if (i != d4f) = true then 1 else 0), _⟩, List.mem_cons_self .., rfl⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨xs[i]'hi_x, toBoxPair (xs[i]'hi_x)⟩, List.mem_map_of_mem (hmem i hi_x hi_e), rfl⟩
    obtain ⟨pid, hpid, cs, hclen, hcok, hcloseC⟩ :=
      exists_prof_of_checkBBoxFast 3 _ _ part setsC hvalidC hfast xsC hlenC hmemC
    have hclen' : cs.length = xs.length := by simp [xsC] at hclen; exact hclen
    have hfull_bit : ∀ i < xs.length, ((((1 <<< xs.length) - 1) >>> i) &&& 1) = 1 := by
      intro i hi
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      have htb : ((1 <<< xs.length) - 1).testBit i = true := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
      rw [Nat.testBit_eq_decide_div_mod_eq] at htb; simpa using htb
    have hys_eq : (xs.zip (List.range xs.length)).map (fun (x, i) =>
        let gw := ((((1 <<< xs.length) - 1) >>> i) &&& 1) == 0
        let gd := ((((1 <<< xs.length) - 1) >>> i) &&& 1) == 0
        if !gw && !gd then x
        else upFnForPart part hmask dmask i
          (if gw then 2 else ((List.range part.length).map (fun i => if i != w4f then 1 else 0)).getD i 0)
          (if gd then 2 else ((List.range part.length).map (fun i => if i != d4f then 1 else 0)).getD i 0) x) = xs := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
      have hb := hfull_bit i hi2; simp [hb]
    have hle_each : ∀ i (hi1 : i < xs.length) (hi2 : i < xsC.length),
        (xs[i]'hi1).box1.f ≤ (xsC[i]'hi2).box1.f ∧
        (xs[i]'hi1).box1.e ≤ (xsC[i]'hi2).box1.e ∧
        (xs[i]'hi1).box1.v ≤ (xsC[i]'hi2).box1.v ∧
        ((xsC[i]'hi2).has2 = true →
          (xs[i]'hi1).has2 = true ∧
          (xs[i]'hi1).box2.f ≤ (xsC[i]'hi2).box2.f ∧
          (xs[i]'hi1).box2.e ≤ (xsC[i]'hi2).box2.e ∧
          (xs[i]'hi1).box2.v ≤ (xsC[i]'hi2).box2.v) := by
      intro i hi1 hi2
      have hi_p : i < part.length := by omega
      have hi_e : i < (partSetsExp part hmask dmask w4f d4f).length := by simp [partSetsExp, hi_p]
      simp only [xsC, List.getElem_map, List.getElem_zip, List.getElem_range]
      have hget : part.getD i 0 = part[i]'hi_p := by simp [List.getD, hi_p]
      rw [hget]
      cases hih : (((hmask >>> i) &&& 1) == 1)
      · simp only [Bool.not_false, ↓reduceIte]
        have hm := hmem i hi1 hi_e
        simp only [partSetsExp, List.getElem_map, List.getElem_zip, List.getElem_range, hih,
          Bool.not_false, ↓reduceIte] at hm
        have hsm := hpart (part[i]'hi_p) (List.getElem_mem hi_p)
        have ham_mem : (31 - part[i]'hi_p) ∈ (List.range 30).map (· + 1) :=
          List.mem_map.mpr ⟨31 - part[i]'hi_p - 1, List.mem_range.mpr (by omega), by omega⟩
        have hwm_mem : (if (i != w4f) = true then 1 else 0) ∈ ([0, 1] : List ℕ) := by split_ifs <;> simp
        have hdm_mem : (if (i != d4f) = true then 1 else 0) ∈ ([0, 1] : List ℕ) := by split_ifs <;> simp
        have hbd := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp lightComp_bounds_lightPerA
          (31 - part[i]'hi_p) ham_mem) _ hwm_mem) _ hdm_mem
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, Nat.ble_eq] at hbd
        obtain ⟨⟨⟨hlc_h2, hlc_e⟩, hlc_v⟩, hall_le⟩ := hbd
        obtain ⟨⟨hf1, he1⟩, hv1⟩ := hall_le (xs[i]'hi1) hm
        refine ⟨hf1, by dsimp [ChoiceRec.box1]; omega, by dsimp [ChoiceRec.box1]; omega,
          fun hc2 => by rw [hlc_h2] at hc2; cases hc2⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨le_rfl, le_rfl, le_rfl, fun h => ⟨h, le_rfl, le_rfl, le_rfl⟩⟩
    refine ⟨pid, prunedProfs_allowed _ _ _ hpid, (1 <<< xs.length) - 1, (1 <<< xs.length) - 1,
      fun i hi h0 => by have := hfull_bit i hi; omega,
      fun i hi h0 => by have := hfull_bit i hi; omega, ?_⟩
    dsimp only; rw [hys_eq]
    refine ⟨cs, hclen', fun i h1 h2 hc => ?_, ?_⟩
    · have hiC : i < xsC.length := by simp [xsC, h2]
      exact (hle_each i h2 hiC).2.2.2 (hcok i h1 hiC hc) |>.1
    · unfold profClosesConcrete at hcloseC ⊢
      have hsum := sumBoxesMask_mono (nonaffMask part) (profKillMask pid)
        (part.zip (pickChoices xs cs)) (part.zip (pickChoices xsC cs))
        (by simp [pickChoices, xsC, hlen, hclen'])
        (fun i h1 h2 => by simp [List.getElem_zip])
        (fun i h1 h2 => by
          simp only [List.length_zip, pickChoices, List.length_map] at h1 h2
          have hi_x : i < xs.length := by omega
          have hi_C : i < xsC.length := by simp [xsC, hi_x]
          have hi_cs : i < cs.length := by omega
          simp only [List.getElem_zip, pickChoices, List.getElem_map]
          have he := hle_each i hi_x hi_C
          cases hci : cs[i]'hi_cs
          · simp only [ChoiceRec.pick, Bool.false_eq_true, ↓reduceIte]; exact ⟨he.1, he.2.1, he.2.2.1⟩
          · simp only [ChoiceRec.pick, ↓reduceIte]
            have := he.2.2.2 (hcok i hi_cs hi_C hci)
            exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩)
      exact fitsAnyBook_mono hsum.1 hsum.2.1 hsum.2.2 hcloseC
  · -- Hybrid Fast path
    set m := part.length
    let w0s := (List.range m).map (fun i => if i != w4f then 1 else 0)
    let d0s := (List.range m).map (fun i => if i != d4f then 1 else 0)
    let setsE := partSetsExp part hmask dmask w4f d4f
    let fastSets : List (List FastIvl) := (setsE.zip (List.range m)).map (fun (s, i) =>
      let sm := part.getD i 0
      let am := 31 - sm
      let ih := ((hmask >>> i) &&& 1) == 1
      let idp := ((dmask >>> i) &&& 1) == 1
      let hh1p := am == 3 && ih
      let w0 := w0s.getD i 0
      let d0 := d0s.getD i 0
      let t10 := if !ih then lightPerA am 2 d0 else heavyIvls am 2 d0 hh1p idp
      let t01 := if !ih then lightPerA am w0 2 else heavyIvls am w0 2 hh1p idp
      let t11 := if !ih then lightPerA am 2 2 else heavyIvls am 2 2 hh1p idp
      s.map (fun x =>
        ⟨x, x.a, x.slo, toBoxPair x,
         toBoxPair (upgradeFromList t10 ih x),
         toBoxPair (upgradeFromList t01 ih x),
         toBoxPair (upgradeFromList t11 ih x)⟩))
    have hlenF : xs.length = fastSets.length := by simp [fastSets, setsE, partSetsExp, hlen, m]
    have hvalidF : ∀ i (hi : i < fastSets.length), ∀ fc ∈ fastSets[i]'hi,
        fc.Valid (upFnForPart part hmask dmask i 2 (d0s.getD i 0))
                 (upFnForPart part hmask dmask i (w0s.getD i 0) 2)
                 (upFnForPart part hmask dmask i 2 2) := by
      intro i hi fc hfc
      simp only [fastSets, List.getElem_map, List.getElem_zip, List.getElem_range] at hfc
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hfc
      exact ⟨rfl, rfl, rfl,
        congrArg toBoxPair (upgradeFromList_eq _ _ _ _ _ _ x),
        congrArg toBoxPair (upgradeFromList_eq _ _ _ _ _ _ x),
        congrArg toBoxPair (upgradeFromList_eq _ _ _ _ _ _ x)⟩
    have hmemF : ∀ i (h1 : i < xs.length) (h2 : i < fastSets.length),
        ∃ fc ∈ fastSets[i]'h2, fc.orig = xs[i]'h1 := by
      intro i h1 h2
      have hi_e : i < setsE.length := by simp [setsE, partSetsExp]; omega
      simp only [fastSets, List.getElem_map, List.getElem_zip, List.getElem_range]
      exact ⟨_, List.mem_map_of_mem (hmem i h1 hi_e), rfl⟩
    obtain ⟨pid, hpid, fW5, fD5, hsubW, hsubD, cs, hclen, hcok, hclose⟩ :=
      exists_prof_of_checkHybridFast (upFnForPart part hmask dmask) w4f d4f 22 _ _ part w0s d0s fastSets
        hvalidF hhyb xs hlenF hmemF badW5 badD5
        (by simpa [fastSets, setsE, partSetsExp, m] using hWlt)
        (by simpa [fastSets, setsE, partSetsExp, m] using hDlt) hW_ind hD_ind
    exact ⟨pid, prunedProfs_allowed _ _ _ hpid, fW5, fD5, hsubW, hsubD, cs, hclen, hcok, hclose⟩

/-! ### 5. Zero-Typeclass Pure-`Nat` Mirrors for Kernel Replay Speedup -/

def nMaxF (a b : ℕ) : ℕ := bif Nat.ble a b then b else a
def nMinF (a b : ℕ) : ℕ := bif Nat.ble a b then a else b

theorem nMaxF_eq (a b : ℕ) : nMaxF a b = max a b := by
  unfold nMaxF; cases h : Nat.ble a b
  · have : b < a := by
      by_contra h'; push Not at h'; rw [Nat.ble_eq_true_of_le h'] at h; cases h
    simp [Nat.max_eq_left (Nat.le_of_lt this)]
  · simp [Nat.max_eq_right (Nat.le_of_ble_eq_true h)]

theorem nMinF_eq (a b : ℕ) : nMinF a b = min a b := by
  unfold nMinF; cases h : Nat.ble a b
  · have : b < a := by
      by_contra h'; push Not at h'; rw [Nat.ble_eq_true_of_le h'] at h; cases h
    simp [Nat.min_eq_right (Nat.le_of_lt this)]
  · simp [Nat.min_eq_left (Nat.le_of_ble_eq_true h)]

def boxMaxF (a b : Box) : Box := ⟨nMaxF a.f b.f, nMaxF a.e b.e, nMaxF a.v b.v⟩

theorem boxMaxF_eq (a b : Box) : boxMaxF a b = boxMax a b := by
  unfold boxMaxF boxMax; simp only [nMaxF_eq]

def boxPairStepF (acc bp : BoxPair) : BoxPair :=
  ⟨boxMaxF acc.b1 bp.b1, bif bp.h2 then boxMaxF acc.b2 bp.b2 else acc.b2, acc.h2 && bp.h2⟩

theorem boxPairStepF_eq (acc bp : BoxPair) : boxPairStepF acc bp = boxPairStep acc bp := by
  unfold boxPairStepF boxPairStep; cases bp.h2 <;> simp [boxMaxF_eq]

def boxSummaryBPGoF (acc : BoxPair) : List BoxPair → BoxPair
  | [] => acc
  | bp :: rest => boxSummaryBPGoF (boxPairStepF acc bp) rest

def boxSummaryBPF (s : List BoxPair) : BoxPair :=
  boxSummaryBPGoF ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩ s

private theorem boxSummaryBPGoF_eq (acc : BoxPair) (s : List BoxPair) :
    boxSummaryBPGoF acc s = s.foldl boxPairStep acc := by
  induction s generalizing acc with
  | nil => rfl
  | cons bp rest ih =>
    simp only [boxSummaryBPGoF, List.foldl_cons, boxPairStepF_eq]
    exact ih _

theorem boxSummaryBPF_eq (s : List BoxPair) : boxSummaryBPF s = boxSummaryBP s :=
  boxSummaryBPGoF_eq _ s

def boxSummaryFBPGo (acc : BoxPair) : List FastBP → BoxPair
  | [] => acc
  | fb :: rest => boxSummaryFBPGo (boxPairStepF acc fb.bp) rest

def boxSummaryFBP (s : List FastBP) : BoxPair :=
  boxSummaryFBPGo ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩ s

theorem boxSummaryFBP_eq (s : List FastBP) :
    boxSummaryFBP s = boxSummaryBP (s.map FastBP.bp) := by
  unfold boxSummaryFBP boxSummaryBP
  suffices ∀ acc, boxSummaryFBPGo acc s = (s.map FastBP.bp).foldl boxPairStep acc from this _
  intro acc
  induction s generalizing acc with
  | nil => rfl
  | cons fb rest ih =>
    simp only [boxSummaryFBPGo, List.map_cons, List.foldl_cons, boxPairStepF_eq]
    exact ih _

def chkBF (pf pd pw oC sC bf boc bsc : ℕ) : Bool :=
  Nat.ble oC boc && Nat.ble sC bsc &&
  Nat.ble (Nat.add (Nat.add pf (Nat.mul (Nat.sub boc oC) pd)) (Nat.mul (Nat.sub bsc sC) pw)) bf

def feeMergeF (pw : ℕ) : ℕ :=
  bif Nat.ble pw 7200 then
    bif Nat.ble pw 5800 then 206377662110720950
    else bif Nat.ble pw 6600 then 205782291013732400
    else 205335746911884247
  else bif Nat.ble pw 7850 then
    bif Nat.ble pw 7550 then 202509762312637127 else 199544315152361678
  else bif Nat.ble pw 8150 then 196578825376946050
  else bif Nat.ble pw 8450 then 193613284637354032
  else 190153539399179041

def fastFits2 (pc dc wc oC sC fP eP vP : ℕ) : Bool :=
  let pd := Nat.add dc eP
  let pw := Nat.add wc vP
  let pf := Nat.add (Nat.add (Nat.add pc fP) (Nat.mul oC eP)) (Nat.mul sC vP)
  (Nat.ble pd 259 && Nat.ble pw 4946 && chkBF pf pd pw oC sC 207013263080374122 93621852930000 1931946740425) ||
  (Nat.ble pd 950 && Nat.ble pw 8800 && chkBF pf pd pw oC sC (feeMergeF pw) 93621852930000 1931946740425)

private theorem checkBook_pickMerge (pc dc wc oC sC fP eP vP : ℕ)
    (hd : Nat.ble (dc + eP) 950 = true) (hw : Nat.ble (wc + vP) 8800 = true) :
    chkBF (pc + fP + oC * eP + sC * vP)
      (dc + eP) (wc + vP) oC sC (feeMergeF (wc + vP)) 93621852930000 1931946740425 =
    RescueSpecs.checkBook pc dc wc oC sC (pickMerge (wc + vP)) fP eP vP := by
  have hw' : wc + vP ≤ 8800 := Nat.le_of_ble_eq_true hw
  unfold feeMergeF pickMerge
  simp only [Bool.cond_eq_ite]
  split_ifs <;> (
    unfold chkBF RescueSpecs.checkBook RescueSpecs.bookParams
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, hd, Bool.true_and]
    have hble : Nat.ble (wc + vP) _ = true := Nat.ble_eq_true_of_le (by
      all_goals (try have := Nat.le_of_ble_eq_true ‹_›); omega)
    simp only [hble, Bool.true_and, Bool.and_assoc])

theorem fastFits2_eq (pc dc wc oC sC fP eP vP : ℕ) :
    fastFits2 pc dc wc oC sC fP eP vP = fastFitsAnyBook pc dc wc oC sC fP eP vP := by
  unfold fastFits2 fastFitsAnyBook
  dsimp only
  simp only [Nat.add_eq, Nat.mul_eq]
  congr 1
  · cases hd : Nat.ble (dc + eP) 259
    · simp
    · cases hw : Nat.ble (wc + vP) 4946
      · simp
      · simp only [Bool.true_and]
        unfold chkBF RescueSpecs.checkBook RescueSpecs.bookParams
        simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, hd, hw, Bool.true_and, Bool.and_assoc]
  · cases hd : Nat.ble (dc + eP) 950
    · simp
    · cases hw : Nat.ble (wc + vP) 8800
      · simp
      · simp only [Bool.true_and]
        exact checkBook_pickMerge pc dc wc oC sC fP eP vP hd hw

def anyChoiceFitsGoF (pc dc wc oC sC keep : ℕ) (f e v : ℕ) : List ℕ → List BoxPair → Bool
  | sm :: ps, bp :: rest =>
    bif Nat.beq (Nat.land sm keep) 0 then anyChoiceFitsGoF pc dc wc oC sC keep f e v ps rest
    else
      anyChoiceFitsGoF pc dc wc oC sC keep
        (Nat.add f bp.b1.f) (Nat.add e bp.b1.e) (Nat.add v bp.b1.v) ps rest ||
      (bp.h2 &&
        anyChoiceFitsGoF pc dc wc oC sC keep
          (Nat.add f bp.b2.f) (Nat.add e bp.b2.e) (Nat.add v bp.b2.v) ps rest)
  | _, _ => fastFits2 pc dc wc oC sC f e v

theorem anyChoiceFitsGoF_eq (pc dc wc oC sC keep f e v : ℕ) (part : List ℕ) (bps : List BoxPair) :
    anyChoiceFitsGoF pc dc wc oC sC keep f e v part bps =
      anyChoiceFitsGo pc dc wc oC sC keep f e v part bps := by
  induction part generalizing bps f e v with
  | nil => cases bps <;> exact fastFits2_eq ..
  | cons sm ps ih =>
    cases bps with
    | nil => exact fastFits2_eq ..
    | cons bp rest =>
      unfold anyChoiceFitsGoF anyChoiceFitsGo
      have hcond : Nat.beq (Nat.land sm keep) 0 = ((sm &&& keep) == 0) := rfl
      rw [hcond]
      cases ((sm &&& keep) == 0)
      · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, ih]
      · simp only [Bool.cond_true, ↓reduceIte, ih]

def fastCoversChoicesF (bprofs : List FastProf) (part : List ℕ) (bps : List BoxPair) : Bool :=
  bprofs.any (fun fp =>
    anyChoiceFitsGoF fp.pc fp.dc fp.wc fp.oC fp.sC (Nat.sub 31 fp.km) fp.affFee 0 0 part bps)

theorem fastCoversChoicesF_eq (bprofs : List FastProf) (part : List ℕ) (bps : List BoxPair) :
    fastCoversChoicesF bprofs part bps = fastCoversChoices bprofs part bps := by
  unfold fastCoversChoicesF fastCoversChoices
  congr 1; funext fp
  exact anyChoiceFitsGoF_eq ..

private def spreadFBPGo (mnf mxf mne mxe mnv mxv len : ℕ) : List FastBP → ℕ
  | [] =>
    Nat.add (Nat.add (Nat.add (Nat.sub mxf mnf) (Nat.mul (Nat.sub mxe mne) 10000000000000))
      (Nat.mul (Nat.sub mxv mnv) 1000000000000)) len
  | fb :: rest =>
    spreadFBPGo
      (nMinF mnf fb.bp.b1.f) (nMaxF mxf fb.bp.b1.f)
      (nMinF mne fb.bp.b1.e) (nMaxF mxe fb.bp.b1.e)
      (nMinF mnv fb.bp.b1.v) (nMaxF mxv fb.bp.b1.v)
      (Nat.add len 1) rest

def spreadScoreFBP : List FastBP → ℕ
  | [] => 0
  | [_] => 0
  | fb0 :: rest =>
    spreadFBPGo fb0.bp.b1.f fb0.bp.b1.f fb0.bp.b1.e fb0.bp.b1.e fb0.bp.b1.v fb0.bp.b1.v 1 rest

private theorem spreadFBPGo_eq (mnf mxf mne mxe mnv mxv len : ℕ) (rest : List FastBP) :
    spreadFBPGo mnf mxf mne mxe mnv mxv len rest =
      let r := (rest.map FastBP.bp).foldl
        (fun (a, b, c, d, e, f) bp =>
          (min a bp.b1.f, max b bp.b1.f, min c bp.b1.e, max d bp.b1.e, min e bp.b1.v, max f bp.b1.v))
        (mnf, mxf, mne, mxe, mnv, mxv)
      (r.2.1 - r.1) + (r.2.2.2.1 - r.2.2.1) * 10000000000000 +
        (r.2.2.2.2.2 - r.2.2.2.2.1) * 1000000000000 + (len + rest.length) := by
  induction rest generalizing mnf mxf mne mxe mnv mxv len with
  | nil => simp [spreadFBPGo, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  | cons fb tl ih =>
    simp only [spreadFBPGo, List.map_cons, List.foldl_cons, List.length_cons,
      nMinF_eq, nMaxF_eq, Nat.add_eq]
    rw [ih]
    dsimp only
    congr 1; omega

theorem spreadScoreFBP_eq (s : List FastBP) :
    spreadScoreFBP s = spreadScoreBPs (s.map FastBP.bp) := by
  cases s with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      unfold spreadScoreFBP spreadScoreBPs
      simp only [List.map_cons, List.length_cons, List.length_map]
      rw [spreadFBPGo_eq]
      dsimp only
      simp only [List.length_cons]
      congr 1; omega

def findSplitFBPGo (i : ℕ) (best : Option (ℕ × ℕ)) : List (List FastBP) → Option ℕ
  | [] => best.map Prod.fst
  | s :: rest =>
    let best' :=
      match s with
      | _ :: _ :: _ =>
        let sc := spreadScoreFBP s
        match best with
        | none => some (i, sc)
        | some (_, bsc) => bif Nat.blt bsc sc then some (i, sc) else best
      | _ => best
    findSplitFBPGo (Nat.add i 1) best' rest

theorem findSplitFBPGo_eq (i : ℕ) (best : Option (ℕ × ℕ)) (sets : List (List FastBP)) :
    findSplitFBPGo i best sets = findSplitIdxByGo FastBP.bp i best sets := by
  induction sets generalizing i best with
  | nil => rfl
  | cons s rest ih =>
    unfold findSplitFBPGo findSplitIdxByGo
    have hbest : (match s with
        | _ :: _ :: _ =>
          let sc := spreadScoreFBP s
          match best with
          | none => some (i, sc)
          | some (_, bsc) => bif Nat.blt bsc sc then some (i, sc) else best
        | _ => best) =
        (if 1 < s.length then
          match best with
          | none => some (i, spreadScoreBPs (s.map FastBP.bp))
          | some (_, bsc) =>
            if bsc < spreadScoreBPs (s.map FastBP.bp) then some (i, spreadScoreBPs (s.map FastBP.bp))
            else best
        else best) := by
      cases s with
      | nil => simp
      | cons a tl =>
        cases tl with
        | nil => simp
        | cons b tl2 =>
          simp only [List.length_cons, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, ↓reduceIte,
            spreadScoreFBP_eq]
          cases best with
          | none => rfl
          | some p =>
            rcases p with ⟨bi, bsc⟩
            simp only [Bool.cond_eq_ite, Nat.blt_eq]
    rw [hbest]
    exact ih (i + 1) _

private def splitByEFBPGo : List FastBP → List FastBP × List FastBP
  | [] => ([], [])
  | x :: rest =>
    let (a, b) := splitByEFBPGo rest
    bif Nat.beq x.bp.b1.e 0 then (x :: a, b) else (a, x :: b)

private theorem splitByEFBPGo_eq (s : List FastBP) :
    splitByEFBPGo s = (s.filter (fun x => x.bp.b1.e == 0), s.filter (fun x => x.bp.b1.e != 0)) := by
  induction s with
  | nil => rfl
  | cons x rest ih =>
    simp only [splitByEFBPGo, ih, List.filter_cons, bne]
    have hbeq : Nat.beq x.bp.b1.e 0 = (x.bp.b1.e == 0) := rfl
    rw [hbeq]
    cases (x.bp.b1.e == 0) <;> simp

def splitByEFBP (s : List FastBP) : List FastBP × List FastBP :=
  let (s0, s1) := splitByEFBPGo s
  bif !s0.isEmpty && !s1.isEmpty then (s0, s1)
  else
    let m := Nat.shiftRight s.length 1
    (s.take m, s.drop m)

theorem splitByEFBP_eq (s : List FastBP) : splitByEFBP s = splitByE FastBP.bp s := by
  unfold splitByEFBP splitByE
  rw [splitByEFBPGo_eq]
  have hm : Nat.shiftRight s.length 1 = s.length / 2 :=
    Nat.shiftRight_eq_div_pow s.length 1
  rw [hm]
  simp [Bool.cond_eq_ite]

def checkBBoxGoF : ℕ → List FastProf → List ℕ → List (List FastBP) → List BoxPair → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, bprofs, part, sets, sums =>
    bif fastCoversChoicesF bprofs part sums then true
    else
      match findSplitFBPGo 0 none sets with
      | none => false
      | some idx =>
        let (s1, s2) := splitByEFBP (sets.getD idx [])
        checkBBoxGoF fuel bprofs part (sets.set idx s1) (sums.set idx (boxSummaryFBP s1)) &&
        checkBBoxGoF fuel bprofs part (sets.set idx s2) (sums.set idx (boxSummaryFBP s2))

theorem checkBBoxGoF_eq (fuel : ℕ) (bprofs : List FastProf) (part : List ℕ)
    (sets : List (List FastBP)) (sums : List BoxPair)
    (hsums : sums = sets.map (fun s => boxSummaryBP (s.map FastBP.bp))) :
    checkBBoxGoF fuel bprofs part sets sums = checkBBoxFast fuel bprofs part sets := by
  induction fuel generalizing sets sums with
  | zero => rfl
  | succ k ih =>
    unfold checkBBoxGoF checkBBoxFast
    rw [hsums, fastCoversChoicesF_eq, findSplitFBPGo_eq]
    cases fastCoversChoices bprofs part (sets.map (fun s => boxSummaryBP (s.map FastBP.bp))) with
    | true => simp
    | false =>
      simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, findSplitIdxBy]
      cases findSplitIdxByGo FastBP.bp 0 none sets with
      | none => rfl
      | some idx =>
        dsimp only
        rw [splitByEFBP_eq]
        have hmap_set : ∀ t : List FastBP,
            (sets.map (fun s => boxSummaryBP (s.map FastBP.bp))).set idx (boxSummaryFBP t) =
            (sets.set idx t).map (fun s => boxSummaryBP (s.map FastBP.bp)) := by
          intro t
          rw [boxSummaryFBP_eq, List.map_set]
        rw [ih _ _ (hmap_set _), ih _ _ (hmap_set _)]

def insertAMinF (a s : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(a, s)]
  | (a', s') :: rest =>
    bif Nat.beq a a' then (a', nMinF s s') :: rest
    else (a', s') :: insertAMinF a s rest

theorem insertAMinF_eq (a s : ℕ) (l : List (ℕ × ℕ)) :
    insertAMinF a s l = insertAMin a s l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a', s'⟩
    unfold insertAMinF insertAMin
    have h : Nat.beq a a' = (a == a') := rfl
    rw [h, nMinF_eq, ih]
    cases (a == a') <;> simp

def aMinsFastFGo (acc : List (ℕ × ℕ)) : List FastIvl → List (ℕ × ℕ)
  | [] => acc
  | fc :: rest => aMinsFastFGo (insertAMinF fc.a fc.slo acc) rest

def aMinsFastF (l : List FastIvl) : List (ℕ × ℕ) := aMinsFastFGo [] l

theorem aMinsFastF_eq (l : List FastIvl) : aMinsFastF l = aMinsFast l := by
  unfold aMinsFastF aMinsFast
  suffices ∀ acc, aMinsFastFGo acc l = l.foldl (fun a x => insertAMin x.a x.slo a) acc from this []
  intro acc
  induction l generalizing acc with
  | nil => rfl
  | cons fc rest ih =>
    simp only [aMinsFastFGo, List.foldl_cons, insertAMinF_eq]
    exact ih _

def pairEdge5F (a1 s1 a2 s2 : ℕ) : Bool :=
  let asum := Nat.add a1 a2
  let ssum := Nat.add s1 s2
  (Nat.ble 4 asum && Nat.ble 50 ssum) ||
  (Nat.ble 5 asum && Nat.ble 45 ssum) ||
  (Nat.ble 6 asum && Nat.ble 40 ssum) ||
  (Nat.ble 7 asum && Nat.ble 21 ssum) ||
  (Nat.ble 8 asum && Nat.ble 19 ssum) ||
  (Nat.ble 9 asum && Nat.ble 2 ssum)

theorem pairEdge5F_eq (a1 s1 a2 s2 : ℕ) : pairEdge5F a1 s1 a2 s2 = pairEdge5B a1 s1 a2 s2 := rfl

private def boxAdjRowF (i : ℕ) (mi : List (ℕ × ℕ)) (j acc : ℕ) : List (List (ℕ × ℕ)) → ℕ
  | [] => acc
  | mj :: rest =>
    let acc' :=
      bif Nat.beq i j then acc
      else bif mi.all (fun p1 => mj.all (fun p2 => pairEdge5F p1.1 p1.2 p2.1 p2.2)) then
        Nat.lor acc (Nat.shiftLeft 1 j)
      else acc
    boxAdjRowF i mi (Nat.add j 1) acc' rest

private def boxAdjRowsF (allMins : List (List (ℕ × ℕ))) (i : ℕ) : List (List (ℕ × ℕ)) → List ℕ
  | [] => []
  | mi :: rest => boxAdjRowF i mi 0 0 allMins :: boxAdjRowsF allMins (Nat.add i 1) rest

def boxAdjFastF (cur : List (List FastIvl)) : List ℕ :=
  let mins := cur.map aMinsFastF
  boxAdjRowsF mins 0 mins

private theorem boxAdjRowF_eq (i : ℕ) (mi : List (ℕ × ℕ)) (allMins : List (List (ℕ × ℕ)))
    (j acc : ℕ) (hdrop : j ≤ allMins.length) :
    boxAdjRowF i mi j acc (allMins.drop j) =
      ((List.range (allMins.length - j)).map (· + j)).foldl (fun a k =>
        if i == k then a
        else
          let mk := allMins.getD k []
          if mi.all (fun (a1, s1) => mk.all (fun (a2, s2) => pairEdge5B a1 s1 a2 s2)) then
            a ||| (1 <<< k)
          else a) acc := by
  generalize hn : allMins.length - j = n
  induction n generalizing j acc with
  | zero =>
    have hge : allMins.length ≤ j := by omega
    rw [List.drop_of_length_le hge]
    rfl
  | succ n ih =>
    have hj : j < allMins.length := by omega
    rw [List.drop_eq_getElem_cons hj, List.range_succ_eq_map, List.map_cons, List.foldl_cons]
    simp only [Nat.zero_add, boxAdjRowF]
    have hget : allMins.getD j [] = allMins[j]'hj := List.getD_eq_getElem allMins [] hj
    have hstep :
        (bif Nat.beq i j then acc
         else bif mi.all (fun p1 => (allMins[j]'hj).all (fun p2 => pairEdge5F p1.1 p1.2 p2.1 p2.2)) then
           Nat.lor acc (Nat.shiftLeft 1 j)
         else acc) =
        (if i == j then acc
         else
           let mj := allMins.getD j []
           if mi.all (fun (a1, s1) => mj.all (fun (a2, s2) => pairEdge5B a1 s1 a2 s2)) then
             acc ||| (1 <<< j)
           else acc) := by
      rw [hget]
      have hbeq : Nat.beq i j = (i == j) := rfl
      rw [hbeq]
      cases (i == j)
      · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, Bool.cond_eq_ite, pairEdge5F_eq]
        rfl
      · simp
    rw [hstep]
    have hmap : ((List.range n).map (· + 1)).map (· + j) = (List.range n).map (· + (j + 1)) := by
      rw [List.map_map]; apply List.map_congr_left; intro k _; dsimp; omega
    rw [hmap]
    exact ih (j + 1) _ (by omega) (by omega)

theorem boxAdjFastF_eq (cur : List (List FastIvl)) : boxAdjFastF cur = boxAdjFast cur := by
  unfold boxAdjFastF boxAdjFast
  have hmins : cur.map aMinsFastF = cur.map aMinsFast :=
    List.map_congr_left (fun s _ => aMinsFastF_eq s)
  rw [hmins]
  set mins := cur.map aMinsFast
  have hlen : mins.length = cur.length := List.length_map ..
  suffices ∀ i, i ≤ mins.length →
      boxAdjRowsF mins i (mins.drop i) =
      ((List.range (mins.length - i)).map (· + i)).map (fun k =>
        let mi := mins.getD k []
        (List.range mins.length).foldl (fun acc j =>
          if k == j then acc
          else
            let mj := mins.getD j []
            if mi.all (fun (a1, s1) => mj.all (fun (a2, s2) => pairEdge5B a1 s1 a2 s2)) then
              acc ||| (1 <<< j)
            else acc) 0) by
    have h0 := this 0 (Nat.zero_le _)
    simpa [hlen] using h0
  intro i hi
  generalize hn : mins.length - i = n
  induction n generalizing i with
  | zero =>
    rw [List.drop_of_length_le (by omega)]
    rfl
  | succ n ih =>
    have hj : i < mins.length := by omega
    rw [List.drop_eq_getElem_cons hj, List.range_succ_eq_map, List.map_cons, List.map_cons]
    simp only [Nat.zero_add, boxAdjRowsF]
    congr 1
    · have hget : mins.getD i [] = mins[i]'hj := List.getD_eq_getElem mins [] hj
      rw [hget]
      have hr := boxAdjRowF_eq i (mins[i]'hj) mins 0 0 (Nat.zero_le _)
      simpa using hr
    · have hmap : ((List.range n).map (· + 1)).map (· + i) = (List.range n).map (· + (i + 1)) := by
        rw [List.map_map]; apply List.map_congr_left; intro k _; dsimp; omega
      rw [hmap]
      exact ih (i + 1) (by omega) (by omega)

def findUpF (a slo shi : ℕ) (defv : ChoiceRec) : List ChoiceRec → ChoiceRec
  | [] => defv
  | y :: rest =>
    bif !y.isLW && Nat.beq y.a a && Nat.beq y.slo slo && Nat.beq y.shi shi then y
    else findUpF a slo shi defv rest

def upgradeFromListF (tbl : List ChoiceRec) (ih : Bool) (iv : ChoiceRec) : ChoiceRec :=
  bif !ih then findUpF iv.a iv.slo iv.shi iv tbl
  else bif iv.isLW then iv
  else findUpF iv.a iv.slo iv.shi iv tbl

private theorem findUpF_eq (a slo shi : ℕ) (defv : ChoiceRec) (tbl : List ChoiceRec) :
    findUpF a slo shi defv tbl =
      match tbl.find? (fun y => !y.isLW && y.a == a && y.slo == slo && y.shi == shi) with
      | some y => y
      | none => defv := by
  induction tbl with
  | nil => rfl
  | cons y rest ih =>
    unfold findUpF
    simp only [List.find?_cons]
    have h : (!y.isLW && Nat.beq y.a a && Nat.beq y.slo slo && Nat.beq y.shi shi) =
        (!y.isLW && y.a == a && y.slo == slo && y.shi == shi) := rfl
    rw [h]
    cases (!y.isLW && y.a == a && y.slo == slo && y.shi == shi)
    · simpa using ih
    · rfl

theorem upgradeFromListF_eq (tbl : List ChoiceRec) (ih : Bool) (iv : ChoiceRec) :
    upgradeFromListF tbl ih iv = upgradeFromList tbl ih iv := by
  unfold upgradeFromListF upgradeFromList
  cases ih <;> cases iv.isLW <;> simp [findUpF_eq]

end Koala6976.Band2351.RescueTables

end

-- merged module: Band2351_CaseI2Cert
section
set_option Elab.async true
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.RescueTables
open B2351

/-!
# Witness-Guided Kernel Replay Certificates for Case I-2 (`Band2351_CaseI2Cert`)

Replays precomputed split + witness trees (`I2Cert`) with ZERO search in Lean's kernel,
then reduces every `.L` and `.E` leaf directly to `checkHybridFast 0 0 1` so soundness
inherits `exists_prof_of_checkHybridFast` with minimal boilerplate.
-/

inductive I2Cert where
  | L (w : ℕ) : I2Cert
  | E (ws : List ℕ) : I2Cert
  | S (idx mask : ℕ) (l r : I2Cert) : I2Cert

def checkOneWitnessGo (pc dc wc oC sC keep cmask : ℕ) (f e v : ℕ) :
    List ℕ → List BoxPair → Bool
  | sm :: ps, bp :: rest =>
    if (sm &&& keep) == 0 then
      checkOneWitnessGo pc dc wc oC sC keep (cmask >>> 1) f e v ps rest
    else if (cmask &&& 1) == 1 then
      bp.h2 && checkOneWitnessGo pc dc wc oC sC keep (cmask >>> 1)
        (f + bp.b2.f) (e + bp.b2.e) (v + bp.b2.v) ps rest
    else
      checkOneWitnessGo pc dc wc oC sC keep (cmask >>> 1)
        (f + bp.b1.f) (e + bp.b1.e) (v + bp.b1.v) ps rest
  | _, _ => fastFitsAnyBook pc dc wc oC sC f e v

def checkOneWitness4Go (pc dc wc oC sC keep fW5 fD5 cmask : ℕ) (f e v : ℕ) :
    List ℕ → List (BoxPair × BoxPair × BoxPair × BoxPair) → Bool
  | sm :: ps, (b00, b10, b01, b11) :: rest =>
    if (sm &&& keep) == 0 then
      checkOneWitness4Go pc dc wc oC sC keep (fW5 >>> 1) (fD5 >>> 1) (cmask >>> 1) f e v ps rest
    else
      let gw := (fW5 &&& 1) == 0
      let gd := (fD5 &&& 1) == 0
      let bp :=
        if !gw && !gd then b00
        else if gw && !gd then b10
        else if !gw && gd then b01
        else b11
      if (cmask &&& 1) == 1 then
        bp.h2 && checkOneWitness4Go pc dc wc oC sC keep (fW5 >>> 1) (fD5 >>> 1) (cmask >>> 1)
          (f + bp.b2.f) (e + bp.b2.e) (v + bp.b2.v) ps rest
      else
        checkOneWitness4Go pc dc wc oC sC keep (fW5 >>> 1) (fD5 >>> 1) (cmask >>> 1)
          (f + bp.b1.f) (e + bp.b1.e) (v + bp.b1.v) ps rest
  | _, _ => fastFitsAnyBook pc dc wc oC sC f e v

def checkWitness (bprofs : List FastProf) (part : List ℕ) (bps : List BoxPair) (w : ℕ) : Bool :=
  match bprofs[w / 32]? with
  | none => false
  | some fp =>
    checkOneWitnessGo fp.pc fp.dc fp.wc fp.oC fp.sC (31 - fp.km) (w % 32) fp.affFee 0 0 part bps

def checkWitness4 (bprofs : List FastProf) (part : List ℕ)
    (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) (fW5 fD5 w : ℕ) : Bool :=
  match bprofs[w / 32]? with
  | none => false
  | some fp =>
    checkOneWitness4Go fp.pc fp.dc fp.wc fp.oC fp.sC (31 - fp.km) fW5 fD5 (w % 32) fp.affFee 0 0 part ups

def checkE5WitnessGoD (bprofs : List FastProf) (part : List ℕ)
    (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) (fW5 : ℕ) :
    List ℕ → List ℕ → Option (List ℕ)
  | [], ws => some ws
  | fD5 :: ds, w :: ws =>
    if checkWitness4 bprofs part ups fW5 fD5 w then
      checkE5WitnessGoD bprofs part ups fW5 ds ws
    else none
  | _, [] => none

def checkE5WitnessGoW (bprofs : List FastProf) (part : List ℕ)
    (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) (mis : List ℕ) :
    List ℕ → List ℕ → Bool
  | [], _ => true
  | fW5 :: fws, ws =>
    match checkE5WitnessGoD bprofs part ups fW5 mis ws with
    | none => false
    | some ws2 => checkE5WitnessGoW bprofs part ups mis fws ws2

def boxSummaryBP00Go (acc : BoxPair) : List FastIvl → BoxPair
  | [] => acc
  | x :: rest => boxSummaryBP00Go (boxPairStep acc x.b00) rest

def boxSummaryBP00 (s : List FastIvl) : BoxPair :=
  boxSummaryBP00Go ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩ s

def boxSummary4Go (a00 a10 a01 a11 : BoxPair) :
    List FastIvl → BoxPair × BoxPair × BoxPair × BoxPair
  | [] => (a00, a10, a01, a11)
  | x :: rest =>
    boxSummary4Go (boxPairStep a00 x.b00) (boxPairStep a10 x.b10)
      (boxPairStep a01 x.b01) (boxPairStep a11 x.b11) rest

def boxSummary4 (s : List FastIvl) : BoxPair × BoxPair × BoxPair × BoxPair :=
  let z : BoxPair := ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩
  boxSummary4Go z z z z s

def splitByMask (mask : ℕ) : List FastIvl → List FastIvl × List FastIvl
  | [] => ([], [])
  | x :: rest =>
    let (a, b) := splitByMask (mask >>> 1) rest
    if (mask &&& 1) == 1 then (x :: a, b) else (a, x :: b)

def checkI2Cert (bprofs : List FastProf) (part : List ℕ) : List (List FastIvl) → I2Cert → Bool
  | cur, .L w =>
    checkWitness bprofs part (cur.map boxSummaryBP00) w
  | cur, .E ws =>
    let m := cur.length
    let adj := boxAdjFast cur
    if adj.any (fun a => a != 0) then
      let mis := allMis m adj
      let ups := cur.map boxSummary4
      checkE5WitnessGoW bprofs part ups mis mis ws
    else false
  | cur, .S idx mask l r =>
    let (s1, s2) := splitByMask mask (cur.getD idx [])
    checkI2Cert bprofs part (cur.set idx s1) l &&
    checkI2Cert bprofs part (cur.set idx s2) r

def mkFastSets (part : List ℕ) (hmask dmask w4f d4f : ℕ) : List (List FastIvl) :=
  let m := part.length
  let w0s := (List.range m).map (fun i => if i != w4f then 1 else 0)
  let d0s := (List.range m).map (fun i => if i != d4f then 1 else 0)
  let setsE := partSetsExp part hmask dmask w4f d4f
  (setsE.zip (List.range m)).map (fun (s, i) =>
    let sm := part.getD i 0
    let am := 31 - sm
    let ih := ((hmask >>> i) &&& 1) == 1
    let idp := ((dmask >>> i) &&& 1) == 1
    let hh1p := am == 3 && ih
    let w0 := w0s.getD i 0
    let d0 := d0s.getD i 0
    let t10 := if !ih then lightPerA am 2 d0 else heavyIvls am 2 d0 hh1p idp
    let t01 := if !ih then lightPerA am w0 2 else heavyIvls am w0 2 hh1p idp
    let t11 := if !ih then lightPerA am 2 2 else heavyIvls am 2 2 hh1p idp
    s.map (fun x =>
      ⟨x, x.a, x.slo, toBoxPair x,
       toBoxPair (upgradeFromList t10 ih x),
       toBoxPair (upgradeFromList t01 ih x),
       toBoxPair (upgradeFromList t11 ih x)⟩))

def mkCompactSets (part : List ℕ) (hmask dmask w4f d4f : ℕ) : List (List FastBP) :=
  let setsE := partSetsExp part hmask dmask w4f d4f
  (setsE.zip (List.range part.length)).map (fun (s, i) =>
    let sm := part.getD i 0
    let am := 31 - sm
    let ih := ((hmask >>> i) &&& 1) == 1
    let wm0 := if i != w4f then 1 else 0
    let dm0 := if i != d4f then 1 else 0
    if !ih then
      let lc := lightComp am wm0 dm0
      [⟨lc, toBoxPair lc⟩]
    else s.map (fun x => ⟨x, toBoxPair x⟩))

def checkOneComboI2Cert (part : List ℕ) (bprofs : List FastProf)
    (hmask dmask w4f d4f : ℕ) (certs : List I2Cert) : Option (List I2Cert) :=
  let setsE := partSetsExp part hmask dmask w4f d4f
  if !(setsE.all (fun s => !s.isEmpty)) then none
  else if checkBBoxFast 3 bprofs part (mkCompactSets part hmask dmask w4f d4f) then some certs
  else
    match certs with
    | [] => none
    | c :: rest =>
      if checkI2Cert bprofs part (mkFastSets part hmask dmask w4f d4f) c then some rest else none

def checkD4fCertGo (part : List ℕ) (bprofs : List FastProf) (hmask dmask w4f : ℕ) :
    List ℕ → List I2Cert → Option (List I2Cert)
  | [], certs => some certs
  | d4f :: ds, certs =>
    match checkOneComboI2Cert part bprofs hmask dmask w4f d4f certs with
    | none => none
    | some certs' => checkD4fCertGo part bprofs hmask dmask w4f ds certs'

def checkW4fCertGo (part : List ℕ) (bprofs : List FastProf) (hmask dmask : ℕ) (d4fs : List ℕ) :
    List ℕ → List I2Cert → Option (List I2Cert)
  | [], certs => some certs
  | w4f :: ws, certs =>
    match checkD4fCertGo part bprofs hmask dmask w4f d4fs certs with
    | none => none
    | some certs' => checkW4fCertGo part bprofs hmask dmask d4fs ws certs'

def checkDmaskCertGo (part : List ℕ) (naSlots hmask hvSlots : ℕ) (w4fs d4fs : List ℕ) :
    List ℕ → List I2Cert → Option (List I2Cert)
  | [], certs => some certs
  | dmask :: dms, certs =>
    if (dmask &&& hmask) != dmask then
      checkDmaskCertGo part naSlots hmask hvSlots w4fs d4fs dms certs
    else
      let dpSlots := slotsMaskOf part dmask
      let bprofs := (prunedProfs naSlots hvSlots dpSlots).map (mkFastProf naSlots)
      match checkW4fCertGo part bprofs hmask dmask d4fs w4fs certs with
      | none => none
      | some certs' => checkDmaskCertGo part naSlots hmask hvSlots w4fs d4fs dms certs'

def checkHmaskCertGo (part : List ℕ) (naSlots : ℕ) (dms w4fs d4fs : List ℕ) :
    List ℕ → List I2Cert → Option (List I2Cert)
  | [], certs => some certs
  | hmask :: hms, certs =>
    let hvSlots := slotsMaskOf part hmask
    match checkDmaskCertGo part naSlots hmask hvSlots w4fs d4fs dms certs with
    | none => none
    | some certs' => checkHmaskCertGo part naSlots dms w4fs d4fs hms certs'

/-! ### Fast Pure-`Nat` + Per-`(hmask, dmask)` Cached Engine -/

def getFastProfF : ℕ → List FastProf → Option FastProf
  | _, [] => none
  | 0, fp :: _ => some fp
  | k + 1, _ :: rest => getFastProfF k rest

def checkOneWitnessGoF (pc dc wc oC sC keep cmask : ℕ) (f e v : ℕ) :
    List ℕ → List BoxPair → Bool
  | sm :: ps, bp :: rest =>
    bif Nat.beq (Nat.land sm keep) 0 then
      checkOneWitnessGoF pc dc wc oC sC keep (Nat.shiftRight cmask 1) f e v ps rest
    else bif Nat.beq (Nat.land cmask 1) 1 then
      bp.h2 && checkOneWitnessGoF pc dc wc oC sC keep (Nat.shiftRight cmask 1)
        (Nat.add f bp.b2.f) (Nat.add e bp.b2.e) (Nat.add v bp.b2.v) ps rest
    else
      checkOneWitnessGoF pc dc wc oC sC keep (Nat.shiftRight cmask 1)
        (Nat.add f bp.b1.f) (Nat.add e bp.b1.e) (Nat.add v bp.b1.v) ps rest
  | _, _ => fastFits2 pc dc wc oC sC f e v

def checkOneWitness4GoF (pc dc wc oC sC keep fW5 fD5 cmask : ℕ) (f e v : ℕ) :
    List ℕ → List (BoxPair × BoxPair × BoxPair × BoxPair) → Bool
  | sm :: ps, (b00, b10, b01, b11) :: rest =>
    bif Nat.beq (Nat.land sm keep) 0 then
      checkOneWitness4GoF pc dc wc oC sC keep (Nat.shiftRight fW5 1) (Nat.shiftRight fD5 1) (Nat.shiftRight cmask 1) f e v ps rest
    else
      let gw := Nat.beq (Nat.land fW5 1) 0
      let gd := Nat.beq (Nat.land fD5 1) 0
      let bp :=
        bif gw then (bif gd then b11 else b10)
        else (bif gd then b01 else b00)
      bif Nat.beq (Nat.land cmask 1) 1 then
        bp.h2 && checkOneWitness4GoF pc dc wc oC sC keep (Nat.shiftRight fW5 1) (Nat.shiftRight fD5 1) (Nat.shiftRight cmask 1)
          (Nat.add f bp.b2.f) (Nat.add e bp.b2.e) (Nat.add v bp.b2.v) ps rest
      else
        checkOneWitness4GoF pc dc wc oC sC keep (Nat.shiftRight fW5 1) (Nat.shiftRight fD5 1) (Nat.shiftRight cmask 1)
          (Nat.add f bp.b1.f) (Nat.add e bp.b1.e) (Nat.add v bp.b1.v) ps rest
  | _, _ => fastFits2 pc dc wc oC sC f e v

def checkWitnessF (bprofs : List FastProf) (part : List ℕ) (bps : List BoxPair) (w : ℕ) : Bool :=
  match getFastProfF (Nat.shiftRight w 5) bprofs with
  | none => false
  | some fp =>
    checkOneWitnessGoF fp.pc fp.dc fp.wc fp.oC fp.sC (Nat.sub 31 fp.km) (Nat.land w 31) fp.affFee 0 0 part bps

def checkWitness4F (bprofs : List FastProf) (part : List ℕ)
    (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) (fW5 fD5 w : ℕ) : Bool :=
  match getFastProfF (Nat.shiftRight w 5) bprofs with
  | none => false
  | some fp =>
    checkOneWitness4GoF fp.pc fp.dc fp.wc fp.oC fp.sC (Nat.sub 31 fp.km) fW5 fD5 (Nat.land w 31) fp.affFee 0 0 part ups

def checkE5WitnessGoDF (bprofs : List FastProf) (part : List ℕ)
    (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) (fW5 : ℕ) :
    List ℕ → List ℕ → Option (List ℕ)
  | [], ws => some ws
  | fD5 :: ds, w :: ws =>
    bif checkWitness4F bprofs part ups fW5 fD5 w then
      checkE5WitnessGoDF bprofs part ups fW5 ds ws
    else none
  | _, [] => none

def checkE5WitnessGoWF (bprofs : List FastProf) (part : List ℕ)
    (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) (mis : List ℕ) :
    List ℕ → List ℕ → Bool
  | [], _ => true
  | fW5 :: fws, ws =>
    match checkE5WitnessGoDF bprofs part ups fW5 mis ws with
    | none => false
    | some ws2 => checkE5WitnessGoWF bprofs part ups mis fws ws2

def boxSummaryBP00GoF (acc : BoxPair) : List FastIvl → BoxPair
  | [] => acc
  | x :: rest => boxSummaryBP00GoF (boxPairStepF acc x.b00) rest

def boxSummaryBP00F (s : List FastIvl) : BoxPair :=
  boxSummaryBP00GoF ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩ s

def boxSummary4GoF (a00 a10 a01 a11 : BoxPair) :
    List FastIvl → BoxPair × BoxPair × BoxPair × BoxPair
  | [] => (a00, a10, a01, a11)
  | x :: rest =>
    boxSummary4GoF (boxPairStepF a00 x.b00) (boxPairStepF a10 x.b10)
      (boxPairStepF a01 x.b01) (boxPairStepF a11 x.b11) rest

def boxSummary4F (s : List FastIvl) : BoxPair × BoxPair × BoxPair × BoxPair :=
  let z : BoxPair := ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩
  boxSummary4GoF z z z z s

def splitByMaskF (mask : ℕ) : List FastIvl → List FastIvl × List FastIvl
  | [] => ([], [])
  | x :: rest =>
    bif Nat.beq mask 0 then ([], x :: rest)
    else
      let (a, b) := splitByMaskF (Nat.shiftRight mask 1) rest
      bif Nat.beq (Nat.land mask 1) 1 then (x :: a, b) else (a, x :: b)

def isMaxIndepRowF (mask rem : ℕ) : List ℕ → Bool
  | [] => true
  | ai :: rest =>
    bif Nat.beq (Nat.land rem 1) 1 then
      Nat.beq (Nat.land mask ai) 0 && isMaxIndepRowF mask (Nat.shiftRight rem 1) rest
    else
      !(Nat.beq (Nat.land mask ai) 0) && isMaxIndepRowF mask (Nat.shiftRight rem 1) rest

def allMisFGo (adj : List ℕ) (mask : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    bif isMaxIndepRowF mask mask adj then mask :: allMisFGo adj (Nat.add mask 1) r
    else allMisFGo adj (Nat.add mask 1) r

def allMisF (m : ℕ) (adj : List ℕ) : List ℕ :=
  allMisFGo adj 0 (Nat.shiftLeft 1 m)

def checkI2CertF (bprofs : List FastProf) (part : List ℕ) : List (List FastIvl) → I2Cert → Bool
  | cur, .L w =>
    checkWitnessF bprofs part (cur.map boxSummaryBP00F) w
  | cur, .E ws =>
    let adj := boxAdjFastF cur
    bif adj.any (fun a => !Nat.beq a 0) then
      let mis := allMisF cur.length adj
      let ups := cur.map boxSummary4F
      checkE5WitnessGoWF bprofs part ups mis mis ws
    else false
  | cur, .S idx mask l r =>
    let (s1, s2) := splitByMaskF mask (cur.getD idx [])
    checkI2CertF bprofs part (cur.set idx s1) l &&
    checkI2CertF bprofs part (cur.set idx s2) r

structure GroupCache where
  ne00 : Bool
  ne10 : Bool
  ne01 : Bool
  ne11 : Bool
  c00 : List FastBP
  s00 : BoxPair
  c10 : List FastBP
  s10 : BoxPair
  c01 : List FastBP
  s01 : BoxPair
  c11 : List FastBP
  s11 : BoxPair
  f00 : List FastIvl
  f10 : List FastIvl
  f01 : List FastIvl
  f11 : List FastIvl

private def mkFastList (raw t10 t01 t11 : List ChoiceRec) (ih : Bool) : List FastIvl :=
  raw.map (fun x =>
    ⟨x, x.a, x.slo, toBoxPair x,
     toBoxPair (upgradeFromListF t10 ih x),
     toBoxPair (upgradeFromListF t01 ih x),
     toBoxPair (upgradeFromListF t11 ih x)⟩)

private def mkCompList (am w0 d0 : ℕ) (ih : Bool) (raw : List ChoiceRec) : List FastBP :=
  bif !ih then
    let lc := lightComp am w0 d0
    [⟨lc, toBoxPair lc⟩]
  else raw.map (fun x => ⟨x, toBoxPair x⟩)

def mkGroupCacheEntry (sm : ℕ) (ih idp : Bool) : GroupCache :=
  let am := Nat.sub 31 sm
  let hh1p := Nat.beq am 3 && ih
  let r00 := bif !ih then lightPerA am 0 0 else heavyIvls am 0 0 hh1p idp
  let r10 := bif !ih then lightPerA am 1 0 else heavyIvls am 1 0 hh1p idp
  let r01 := bif !ih then lightPerA am 0 1 else heavyIvls am 0 1 hh1p idp
  let r11 := bif !ih then lightPerA am 1 1 else heavyIvls am 1 1 hh1p idp
  let t10_0 := bif !ih then lightPerA am 2 0 else heavyIvls am 2 0 hh1p idp
  let t10_1 := bif !ih then lightPerA am 2 1 else heavyIvls am 2 1 hh1p idp
  let t01_0 := bif !ih then lightPerA am 0 2 else heavyIvls am 0 2 hh1p idp
  let t01_1 := bif !ih then lightPerA am 1 2 else heavyIvls am 1 2 hh1p idp
  let t11 := bif !ih then lightPerA am 2 2 else heavyIvls am 2 2 hh1p idp
  let c00 := mkCompList am 0 0 ih r00
  let c10 := mkCompList am 1 0 ih r10
  let c01 := mkCompList am 0 1 ih r01
  let c11 := mkCompList am 1 1 ih r11
  { ne00 := !r00.isEmpty, ne10 := !r10.isEmpty, ne01 := !r01.isEmpty, ne11 := !r11.isEmpty,
    c00 := c00, s00 := boxSummaryFBP c00,
    c10 := c10, s10 := boxSummaryFBP c10,
    c01 := c01, s01 := boxSummaryFBP c01,
    c11 := c11, s11 := boxSummaryFBP c11,
    f00 := mkFastList r00 t10_0 t01_0 t11 ih,
    f10 := mkFastList r10 t10_0 t01_1 t11 ih,
    f01 := mkFastList r01 t10_1 t01_0 t11 ih,
    f11 := mkFastList r11 t10_1 t01_1 t11 ih }

def mkGroupCache (hmask dmask : ℕ) : List ℕ → List GroupCache
  | [] => []
  | sm :: rest =>
    mkGroupCacheEntry sm (Nat.beq (Nat.land hmask 1) 1) (Nat.beq (Nat.land dmask 1) 1) ::
    mkGroupCache (Nat.shiftRight hmask 1) (Nat.shiftRight dmask 1) rest

private def cacheAllNe (w4f d4f i : ℕ) : List GroupCache → Bool
  | [] => true
  | g :: rest =>
    let ok :=
      bif Nat.beq i w4f then (bif Nat.beq i d4f then g.ne00 else g.ne01)
      else (bif Nat.beq i d4f then g.ne10 else g.ne11)
    ok && cacheAllNe w4f d4f (Nat.add i 1) rest

private def cacheCompSets (w4f d4f i : ℕ) : List GroupCache → List (List FastBP)
  | [] => []
  | g :: rest =>
    let c :=
      bif Nat.beq i w4f then (bif Nat.beq i d4f then g.c00 else g.c01)
      else (bif Nat.beq i d4f then g.c10 else g.c11)
    c :: cacheCompSets w4f d4f (Nat.add i 1) rest

private def cacheCompSums (w4f d4f i : ℕ) : List GroupCache → List BoxPair
  | [] => []
  | g :: rest =>
    let s :=
      bif Nat.beq i w4f then (bif Nat.beq i d4f then g.s00 else g.s01)
      else (bif Nat.beq i d4f then g.s10 else g.s11)
    s :: cacheCompSums w4f d4f (Nat.add i 1) rest

private def cacheFastSets (w4f d4f i : ℕ) : List GroupCache → List (List FastIvl)
  | [] => []
  | g :: rest =>
    let f :=
      bif Nat.beq i w4f then (bif Nat.beq i d4f then g.f00 else g.f01)
      else (bif Nat.beq i d4f then g.f10 else g.f11)
    f :: cacheFastSets w4f d4f (Nat.add i 1) rest

def checkOneComboCached (part : List ℕ) (cache : List GroupCache) (bprofs : List FastProf)
    (w4f d4f : ℕ) (certs : List I2Cert) : Option (List I2Cert) :=
  bif !(cacheAllNe w4f d4f 0 cache) then none
  else bif checkBBoxGoF 3 bprofs part (cacheCompSets w4f d4f 0 cache) (cacheCompSums w4f d4f 0 cache) then some certs
  else
    match certs with
    | [] => none
    | c :: rest =>
      bif checkI2CertF bprofs part (cacheFastSets w4f d4f 0 cache) c then some rest else none

def checkD4fCached (part : List ℕ) (cache : List GroupCache) (bprofs : List FastProf) (w4f : ℕ) :
    List ℕ → List I2Cert → Option (List I2Cert)
  | [], certs => some certs
  | d4f :: ds, certs =>
    match checkOneComboCached part cache bprofs w4f d4f certs with
    | none => none
    | some certs' => checkD4fCached part cache bprofs w4f ds certs'

def checkW4fCached (part : List ℕ) (cache : List GroupCache) (bprofs : List FastProf) (d4fs : List ℕ) :
    List ℕ → List I2Cert → Option (List I2Cert)
  | [], certs => some certs
  | w4f :: ws, certs =>
    match checkD4fCached part cache bprofs w4f d4fs certs with
    | none => none
    | some certs' => checkW4fCached part cache bprofs d4fs ws certs'

def checkDmaskCached (part : List ℕ) (naSlots hmask hvSlots : ℕ) (w4fs d4fs : List ℕ) :
    List ℕ → List I2Cert → Option (List I2Cert)
  | [], certs => some certs
  | dmask :: dms, certs =>
    bif !Nat.beq (Nat.land dmask hmask) dmask then
      checkDmaskCached part naSlots hmask hvSlots w4fs d4fs dms certs
    else
      let dpSlots := slotsMaskOf part dmask
      let bprofs := (prunedProfs naSlots hvSlots dpSlots).map (mkFastProf naSlots)
      let cache := mkGroupCache hmask dmask part
      match checkW4fCached part cache bprofs d4fs w4fs certs with
      | none => none
      | some certs' => checkDmaskCached part naSlots hmask hvSlots w4fs d4fs dms certs'

def checkHmaskCached (part : List ℕ) (naSlots : ℕ) (dms w4fs d4fs : List ℕ) :
    List ℕ → List I2Cert → Option (List I2Cert)
  | [], certs => some certs
  | hmask :: hms, certs =>
    let hvSlots := slotsMaskOf part hmask
    match checkDmaskCached part naSlots hmask hvSlots w4fs d4fs dms certs with
    | none => none
    | some certs' => checkHmaskCached part naSlots dms w4fs d4fs hms certs'

def checkPartI2CertRange (part : List ℕ) (hLo hHi : ℕ) (certs : List I2Cert) : Bool :=
  let m := part.length
  let naSlots := nonaffMask part
  let hms := (List.range (hHi - hLo)).map (· + hLo)
  let dms := List.range (1 <<< m)
  let w4fs := List.range m
  (checkHmaskCached part naSlots dms w4fs w4fs hms certs).isSome

def checkPartI2Cert (part : List ℕ) (certs : List I2Cert) : Bool :=
  checkPartI2CertRange part 0 (1 <<< part.length) certs

def checkPartI2CertRangeD (part : List ℕ) (hmask dLo dHi : ℕ) (certs : List I2Cert) : Bool :=
  let m := part.length
  let naSlots := nonaffMask part
  let hvSlots := slotsMaskOf part hmask
  let dms := (List.range (dHi - dLo)).map (· + dLo)
  let w4fs := List.range m
  (checkDmaskCached part naSlots hmask hvSlots w4fs w4fs dms certs).isSome

def checkPartI2CertRangeDW (part : List ℕ) (hmask dmask wLo wHi : ℕ) (certs : List I2Cert) : Bool :=
  let m := part.length
  let naSlots := nonaffMask part
  let hvSlots := slotsMaskOf part hmask
  let dpSlots := slotsMaskOf part dmask
  let bprofs := (prunedProfs naSlots hvSlots dpSlots).map (mkFastProf naSlots)
  let cache := mkGroupCache hmask dmask part
  let ws := (List.range (wHi - wLo)).map (· + wLo)
  let d4fs := List.range m
  (checkW4fCached part cache bprofs d4fs ws certs).isSome

def ComboI2CertOk (part : List ℕ) (bprofs : List FastProf)
    (hmask dmask w4f d4f : ℕ) : Prop :=
  (partSetsExp part hmask dmask w4f d4f).all (fun s => !s.isEmpty) = true ∧
  (checkBBoxFast 3 bprofs part (mkCompactSets part hmask dmask w4f d4f) = true ∨
   ∃ c : I2Cert, checkI2Cert bprofs part (mkFastSets part hmask dmask w4f d4f) c = true)

/-! ### Soundness of `I2Cert` -/

private theorem anyChoiceFitsGo_of_checkOneWitnessGo
    (pc dc wc oC sC keep cmask f e v : ℕ) (part : List ℕ) (bps : List BoxPair)
    (h : checkOneWitnessGo pc dc wc oC sC keep cmask f e v part bps = true) :
    anyChoiceFitsGo pc dc wc oC sC keep f e v part bps = true := by
  induction part generalizing bps cmask f e v with
  | nil => cases bps <;> simpa [checkOneWitnessGo, anyChoiceFitsGo] using h
  | cons sm ps ih =>
    cases bps with
    | nil => simpa [checkOneWitnessGo, anyChoiceFitsGo] using h
    | cons bp rest =>
      simp only [checkOneWitnessGo, anyChoiceFitsGo] at h ⊢
      split_ifs at h with hk hc
      · simp only [hk, ↓reduceIte]
        exact ih (cmask >>> 1) f e v rest h
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
        simp only [Bool.and_eq_true] at h
        exact Or.inr ⟨h.1, ih (cmask >>> 1) (f + bp.b2.f) (e + bp.b2.e) (v + bp.b2.v) rest h.2⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
        exact Or.inl (ih (cmask >>> 1) (f + bp.b1.f) (e + bp.b1.e) (v + bp.b1.v) rest h)

private theorem fastCoversChoices_of_checkWitness
    {bprofs : List FastProf} {part : List ℕ} {bps : List BoxPair} {w : ℕ}
    (h : checkWitness bprofs part bps w = true) :
    fastCoversChoices bprofs part bps = true := by
  unfold checkWitness at h
  cases hget : bprofs[w / 32]? with
  | none => rw [hget] at h; cases h
  | some fp =>
    rw [hget] at h
    unfold fastCoversChoices
    exact List.any_eq_true.mpr ⟨fp, List.mem_of_getElem? hget,
      anyChoiceFitsGo_of_checkOneWitnessGo _ _ _ _ _ _ _ _ _ _ _ _ h⟩

private theorem checkOneWitness4Go_eq
    (pc dc wc oC sC keep fW5 fD5 cmask f e v : ℕ) (part : List ℕ)
    (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) :
    checkOneWitness4Go pc dc wc oC sC keep fW5 fD5 cmask f e v part ups =
      checkOneWitnessGo pc dc wc oC sC keep cmask f e v part
        ((ups.zip (List.range ups.length)).map (fun ((b00, b10, b01, b11), i) =>
          let gw := ((fW5 >>> i) &&& 1) == 0
          let gd := ((fD5 >>> i) &&& 1) == 0
          if !gw && !gd then b00
          else if gw && !gd then b10
          else if !gw && gd then b01
          else b11)) := by
  induction part generalizing ups fW5 fD5 cmask f e v with
  | nil => cases ups <;> simp [checkOneWitness4Go, checkOneWitnessGo]
  | cons sm ps ih =>
    cases ups with
    | nil => simp [checkOneWitness4Go, checkOneWitnessGo]
    | cons u rest =>
      rcases u with ⟨b00, b10, b01, b11⟩
      have hzip : ((b00, b10, b01, b11) :: rest).zip (List.range (rest.length + 1)) =
          ((b00, b10, b01, b11), 0) :: (rest.zip (List.range rest.length)).map (fun (x, i) => (x, i + 1)) := by
        rw [List.range_succ_eq_map, List.zip_cons_cons, List.zip_map_right]
        rfl
      have htail :
          ((rest.zip (List.range rest.length)).map (fun (x, i) => (x, i + 1))).map
            (fun ((b00, b10, b01, b11), i) =>
              let gw := ((fW5 >>> i) &&& 1) == 0
              let gd := ((fD5 >>> i) &&& 1) == 0
              if !gw && !gd then b00
              else if gw && !gd then b10
              else if !gw && gd then b01
              else b11) =
          (rest.zip (List.range rest.length)).map
            (fun ((b00, b10, b01, b11), i) =>
              let gw := (((fW5 >>> 1) >>> i) &&& 1) == 0
              let gd := (((fD5 >>> 1) >>> i) &&& 1) == 0
              if !gw && !gd then b00
              else if gw && !gd then b10
              else if !gw && gd then b01
              else b11) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro p _
        rcases p with ⟨⟨c00, c10, c01, c11⟩, i⟩
        have h1 : fW5 >>> (i + 1) = (fW5 >>> 1) >>> i := by
          rw [← Nat.shiftRight_add, Nat.add_comm, Nat.shiftRight_add]
        have h2 : fD5 >>> (i + 1) = (fD5 >>> 1) >>> i := by
          rw [← Nat.shiftRight_add, Nat.add_comm, Nat.shiftRight_add]
        simp only [Function.comp_def, h1, h2]
      simp only [List.length_cons, hzip, List.map_cons, htail, Nat.shiftRight_zero,
        checkOneWitness4Go, checkOneWitnessGo]
      by_cases hk : ((sm &&& keep) == 0) = true
      · simp only [hk, ↓reduceIte]
        exact ih (fW5 >>> 1) (fD5 >>> 1) (cmask >>> 1) f e v rest
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        by_cases hc : ((cmask &&& 1) == 1) = true
        · simp only [hc, ↓reduceIte]; congr 1
          exact ih (fW5 >>> 1) (fD5 >>> 1) (cmask >>> 1) _ _ _ rest
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact ih (fW5 >>> 1) (fD5 >>> 1) (cmask >>> 1) _ _ _ rest

private theorem boxSummaryBP00Go_eq (acc : BoxPair) (s : List FastIvl) :
    boxSummaryBP00Go acc s = (s.map FastIvl.b00).foldl boxPairStep acc := by
  induction s generalizing acc with
  | nil => rfl
  | cons x rest ih => exact ih (boxPairStep acc x.b00)

private theorem boxSummaryBP00_eq (s : List FastIvl) :
    boxSummaryBP00 s = boxSummaryBP (s.map FastIvl.b00) :=
  boxSummaryBP00Go_eq ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩ s

private theorem boxSummary4Go_eq (a00 a10 a01 a11 : BoxPair) (s : List FastIvl) :
    boxSummary4Go a00 a10 a01 a11 s =
      ((s.map FastIvl.b00).foldl boxPairStep a00,
       (s.map FastIvl.b10).foldl boxPairStep a10,
       (s.map FastIvl.b01).foldl boxPairStep a01,
       (s.map FastIvl.b11).foldl boxPairStep a11) := by
  induction s generalizing a00 a10 a01 a11 with
  | nil => rfl
  | cons x rest ih =>
    exact ih (boxPairStep a00 x.b00) (boxPairStep a10 x.b10)
      (boxPairStep a01 x.b01) (boxPairStep a11 x.b11)

private theorem boxSummary4_eq (s : List FastIvl) :
    boxSummary4 s =
      (boxSummaryBP (s.map FastIvl.b00),
       boxSummaryBP (s.map FastIvl.b10),
       boxSummaryBP (s.map FastIvl.b01),
       boxSummaryBP (s.map FastIvl.b11)) :=
  boxSummary4Go_eq ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩ ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩
    ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩ ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, true⟩ s

private theorem ups_pick_eq (cur : List (List FastIvl)) (fW5 fD5 : ℕ) :
    let ups := cur.map boxSummary4
    let up00 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b00))
    let up10 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b10))
    let up01 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b01))
    let up11 := cur.map (fun s => boxSummaryBP (s.map FastIvl.b11))
    ((ups.zip (List.range ups.length)).map (fun ((b00, b10, b01, b11), i) =>
      let gw := ((fW5 >>> i) &&& 1) == 0
      let gd := ((fD5 >>> i) &&& 1) == 0
      if !gw && !gd then b00
      else if gw && !gd then b10
      else if !gw && gd then b01
      else b11)) =
    (List.range cur.length).map (fun i =>
      let gw := ((fW5 >>> i) &&& 1) == 0
      let gd := ((fD5 >>> i) &&& 1) == 0
      if !gw && !gd then up00.getD i ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩
      else if gw && !gd then up10.getD i ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩
      else if !gw && gd then up01.getD i ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩
      else up11.getD i ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩) := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  have hi : i < cur.length := by simpa using hi2
  simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
  rw [boxSummary4_eq (cur[i]'hi)]
  have h00 : (cur.map (fun s => boxSummaryBP (s.map FastIvl.b00))).getD i ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩ =
      boxSummaryBP ((cur[i]'hi).map FastIvl.b00) := by simp [List.getD, hi]
  have h10 : (cur.map (fun s => boxSummaryBP (s.map FastIvl.b10))).getD i ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩ =
      boxSummaryBP ((cur[i]'hi).map FastIvl.b10) := by simp [List.getD, hi]
  have h01 : (cur.map (fun s => boxSummaryBP (s.map FastIvl.b01))).getD i ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩ =
      boxSummaryBP ((cur[i]'hi).map FastIvl.b01) := by simp [List.getD, hi]
  have h11 : (cur.map (fun s => boxSummaryBP (s.map FastIvl.b11))).getD i ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩ =
      boxSummaryBP ((cur[i]'hi).map FastIvl.b11) := by simp [List.getD, hi]
  rw [h00, h10, h01, h11]

private theorem findFirstFailMisGoD_none_of_checkE5WitnessGoD
    (bprofs : List FastProf) (part : List ℕ) (cur : List (List FastIvl))
    (fW5 : ℕ) (ds ws ws' : List ℕ)
    (h : checkE5WitnessGoD bprofs part (cur.map boxSummary4) fW5 ds ws = some ws') :
    findFirstFailMisGoD bprofs part cur.length
      (cur.map (fun s => boxSummaryBP (s.map FastIvl.b00)))
      (cur.map (fun s => boxSummaryBP (s.map FastIvl.b10)))
      (cur.map (fun s => boxSummaryBP (s.map FastIvl.b01)))
      (cur.map (fun s => boxSummaryBP (s.map FastIvl.b11)))
      fW5 ds = none := by
  induction ds generalizing ws with
  | nil => rfl
  | cons fD5 ds ih =>
    cases ws with
    | nil => simp [checkE5WitnessGoD] at h
    | cons w ws =>
      simp only [checkE5WitnessGoD] at h
      split_ifs at h with hw
      · have hcov : fastCoversChoices bprofs part
            ((List.range cur.length).map (fun i =>
              let gw := ((fW5 >>> i) &&& 1) == 0
              let gd := ((fD5 >>> i) &&& 1) == 0
              if !gw && !gd then (cur.map (fun s => boxSummaryBP (s.map FastIvl.b00))).getD i ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩
              else if gw && !gd then (cur.map (fun s => boxSummaryBP (s.map FastIvl.b10))).getD i ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩
              else if !gw && gd then (cur.map (fun s => boxSummaryBP (s.map FastIvl.b01))).getD i ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩
              else (cur.map (fun s => boxSummaryBP (s.map FastIvl.b11))).getD i ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, false⟩)) = true := by
          unfold checkWitness4 at hw
          cases hget : bprofs[w / 32]? with
          | none => rw [hget] at hw; cases hw
          | some fp =>
            rw [hget] at hw
            dsimp only at hw
            rw [checkOneWitness4Go_eq, ups_pick_eq cur fW5 fD5] at hw
            exact List.any_eq_true.mpr ⟨fp, List.mem_of_getElem? hget,
              anyChoiceFitsGo_of_checkOneWitnessGo _ _ _ _ _ _ _ _ _ _ _ _ hw⟩
        simp only [findFirstFailMisGoD, hcov, ↓reduceIte]
        exact ih ws h

private theorem findFirstFailMisGoW_none_of_checkE5WitnessGoW
    (bprofs : List FastProf) (part : List ℕ) (cur : List (List FastIvl))
    (mis fws ws : List ℕ)
    (h : checkE5WitnessGoW bprofs part (cur.map boxSummary4) mis fws ws = true) :
    findFirstFailMisGoW bprofs part cur.length
      (cur.map (fun s => boxSummaryBP (s.map FastIvl.b00)))
      (cur.map (fun s => boxSummaryBP (s.map FastIvl.b10)))
      (cur.map (fun s => boxSummaryBP (s.map FastIvl.b01)))
      (cur.map (fun s => boxSummaryBP (s.map FastIvl.b11)))
      mis fws = none := by
  induction fws generalizing ws with
  | nil => rfl
  | cons fW5 fws ih =>
    simp only [checkE5WitnessGoW] at h
    cases hd : checkE5WitnessGoD bprofs part (cur.map boxSummary4) fW5 mis ws with
    | none => rw [hd] at h; cases h
    | some ws2 =>
      rw [hd] at h
      simp only [findFirstFailMisGoW,
        findFirstFailMisGoD_none_of_checkE5WitnessGoD bprofs part cur fW5 mis ws ws2 hd]
      exact ih ws2 h

private theorem splitByMask_spec (mask : ℕ) (s : List FastIvl) :
    (∀ x ∈ (splitByMask mask s).1, x ∈ s) ∧
    (∀ x ∈ (splitByMask mask s).2, x ∈ s) ∧
    (∀ x ∈ s, x ∈ (splitByMask mask s).1 ∨ x ∈ (splitByMask mask s).2) := by
  induction s generalizing mask with
  | nil => simp [splitByMask]
  | cons y rest ih =>
    obtain ⟨h1, h2, hc⟩ := ih (mask >>> 1)
    unfold splitByMask
    dsimp only
    split_ifs
    · refine ⟨fun x hx => ?_, fun x hx => List.mem_cons_of_mem _ (h2 x hx), fun x hx => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (h1 x hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl (List.mem_cons_self ..)
        · exact (hc x hx).imp (List.mem_cons_of_mem _) id
    · refine ⟨fun x hx => List.mem_cons_of_mem _ (h1 x hx), fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (h2 x hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (List.mem_cons_self ..)
        · exact (hc x hx).imp id (List.mem_cons_of_mem _)

theorem exists_prof_of_checkI2Cert (upFn : ℕ → ℕ → ℕ → ChoiceRec → ChoiceRec)
    (bprofs : List ProfId) (naSlots : ℕ)
    (part w0s d0s : List ℕ) (cur : List (List FastIvl)) (c : I2Cert)
    (hvalid : ∀ i (hi : i < cur.length), ∀ fc ∈ cur[i]'hi,
      fc.Valid (upFn i 2 (d0s.getD i 0)) (upFn i (w0s.getD i 0) 2) (upFn i 2 2))
    (hchk : checkI2Cert (bprofs.map (mkFastProf naSlots)) part cur c = true)
    (xs : List ChoiceRec) (hlen : xs.length = cur.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < cur.length),
      ∃ fc ∈ cur[i]'h2, fc.orig = xs[i]'h1)
    (badW5 badD5 : ℕ) (hWlt : badW5 < 1 <<< cur.length) (hDlt : badD5 < 1 <<< cur.length)
    (hW_ind : ∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
      pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (((badW5 >>> i) &&& 1) = 1 ∧ ((badW5 >>> j) &&& 1) = 1))
    (hD_ind : ∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
      pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (((badD5 >>> i) &&& 1) = 1 ∧ ((badD5 >>> j) &&& 1) = 1)) :
    ∃ pid ∈ bprofs, ∃ fW5 fD5 : ℕ,
      (∀ i < xs.length, ((fW5 >>> i) &&& 1) = 0 → ((badW5 >>> i) &&& 1) = 0) ∧
      (∀ i < xs.length, ((fD5 >>> i) &&& 1) = 0 → ((badD5 >>> i) &&& 1) = 0) ∧
      let ys := (xs.zip (List.range xs.length)).map (fun (x, i) =>
        let gw := ((fW5 >>> i) &&& 1) == 0
        let gd := ((fD5 >>> i) &&& 1) == 0
        if !gw && !gd then x
        else upFn i (if gw then 2 else w0s.getD i 0) (if gd then 2 else d0s.getD i 0) x)
      ∃ cs : List Bool,
        cs.length = ys.length ∧
        (∀ i (h1 : i < cs.length) (h2 : i < ys.length), cs[i]'h1 = true → (ys[i]'h2).has2 = true) ∧
        profClosesConcrete naSlots part (pickChoices ys cs) pid = true := by
  induction c generalizing cur with
  | L w =>
    simp only [checkI2Cert] at hchk
    have hcov := fastCoversChoices_of_checkWitness hchk
    have hmap : cur.map boxSummaryBP00 = cur.map (fun s => boxSummaryBP (s.map FastIvl.b00)) :=
      List.map_congr_left (fun s _ => boxSummaryBP00_eq s)
    rw [hmap] at hcov
    have hhyb : checkHybridFast 0 0 1 (bprofs.map (mkFastProf naSlots)) part cur = true := by
      unfold checkHybridFast; simp [hcov]
    exact exists_prof_of_checkHybridFast upFn 0 0 1 bprofs naSlots part w0s d0s cur
      hvalid hhyb xs hlen hmem badW5 badD5 hWlt hDlt hW_ind hD_ind
  | E ws =>
    simp only [checkI2Cert] at hchk
    split_ifs at hchk with hany
    · have hnone : findFirstFailMis (bprofs.map (mkFastProf naSlots)) part cur.length
          (cur.map (fun s => boxSummaryBP (s.map FastIvl.b00)))
          (cur.map (fun s => boxSummaryBP (s.map FastIvl.b10)))
          (cur.map (fun s => boxSummaryBP (s.map FastIvl.b01)))
          (cur.map (fun s => boxSummaryBP (s.map FastIvl.b11)))
          (allMis cur.length (boxAdjFast cur)) = none :=
        findFirstFailMisGoW_none_of_checkE5WitnessGoW _ _ cur _ _ ws hchk
      have hhyb : checkHybridFast 0 0 1 (bprofs.map (mkFastProf naSlots)) part cur = true := by
        unfold checkHybridFast
        dsimp only
        by_cases hcov : fastCoversChoices (bprofs.map (mkFastProf naSlots)) part
            (cur.map (fun s => boxSummaryBP (s.map FastIvl.b00))) = true
        · simp [hcov]
        · rw [if_neg hcov]
          have hadj : (List.range cur.length).map (fun i =>
              let mi := (cur.map aMinsFast).getD i []
              (List.range cur.length).foldl (fun acc j =>
                if i == j then acc
                else
                  let mj := (cur.map aMinsFast).getD j []
                  if mi.all (fun (a1, s1) => mj.all (fun (a2, s2) => pairEdge5B a1 s1 a2 s2)) then
                    acc ||| (1 <<< j)
                  else acc) 0) = boxAdjFast cur := rfl
          simp only [hadj, hany, ↓reduceIte, hnone]
      exact exists_prof_of_checkHybridFast upFn 0 0 1 bprofs naSlots part w0s d0s cur
        hvalid hhyb xs hlen hmem badW5 badD5 hWlt hDlt hW_ind hD_ind
  | S idx mask l r ihl ihr =>
    simp only [checkI2Cert, Bool.and_eq_true] at hchk
    obtain ⟨h1, h2⟩ := hchk
    set sp := splitByMask mask (cur.getD idx [])
    obtain ⟨hsub1, hsub2, hcovS⟩ := splitByMask_spec mask (cur.getD idx [])
    by_cases hidx : idx < cur.length
    · have hi_x : idx < xs.length := by omega
      obtain ⟨fc, hfc, horig⟩ := hmem idx hi_x hidx
      have hget : cur.getD idx [] = cur[idx]'hidx := List.getD_eq_getElem cur [] hidx
      have hv1 : ∀ i (hi : i < (cur.set idx sp.1).length),
          ∀ x ∈ (cur.set idx sp.1)[i]'hi,
          x.Valid (upFn i 2 (d0s.getD i 0)) (upFn i (w0s.getD i 0) 2) (upFn i 2 2) := by
        intro i hi x hx
        by_cases heq : i = idx
        · subst heq; simp only [List.getElem_set_self] at hx
          exact hvalid i hidx x (hget ▸ hsub1 x hx)
        · rw [List.getElem_set_ne (Ne.symm heq)] at hx
          exact hvalid i (by simpa using hi) x hx
      have hv2 : ∀ i (hi : i < (cur.set idx sp.2).length),
          ∀ x ∈ (cur.set idx sp.2)[i]'hi,
          x.Valid (upFn i 2 (d0s.getD i 0)) (upFn i (w0s.getD i 0) 2) (upFn i 2 2) := by
        intro i hi x hx
        by_cases heq : i = idx
        · subst heq; simp only [List.getElem_set_self] at hx
          exact hvalid i hidx x (hget ▸ hsub2 x hx)
        · rw [List.getElem_set_ne (Ne.symm heq)] at hx
          exact hvalid i (by simpa using hi) x hx
      rcases hcovS fc (hget.symm ▸ hfc) with hin1 | hin2
      · apply ihl _ hv1 h1 (by simpa using hlen) ?_ (by simpa using hWlt) (by simpa using hDlt)
        intro i hi1 hi2
        by_cases heq : i = idx
        · subst heq; refine ⟨fc, ?_, horig⟩; rw [List.getElem_set_self]; exact hin1
        · rw [List.getElem_set_ne (Ne.symm heq)]; exact hmem i hi1 (by simpa using hi2)
      · apply ihr _ hv2 h2 (by simpa using hlen) ?_ (by simpa using hWlt) (by simpa using hDlt)
        intro i hi1 hi2
        by_cases heq : i = idx
        · subst heq; refine ⟨fc, ?_, horig⟩; rw [List.getElem_set_self]; exact hin2
        · rw [List.getElem_set_ne (Ne.symm heq)]; exact hmem i hi1 (by simpa using hi2)
    · have hset : cur.set idx sp.1 = cur := List.set_eq_of_length_le (Nat.le_of_not_lt hidx)
      rw [hset] at h1
      exact ihl cur hvalid h1 hlen hmem hWlt hDlt

theorem comboI2CertOk_of_checkOneComboI2Cert {part : List ℕ} {bprofs : List FastProf}
    {hmask dmask w4f d4f : ℕ} {certs certs' : List I2Cert}
    (h : checkOneComboI2Cert part bprofs hmask dmask w4f d4f certs = some certs') :
    ComboI2CertOk part bprofs hmask dmask w4f d4f := by
  unfold checkOneComboI2Cert at h
  dsimp only at h
  by_cases hne : (partSetsExp part hmask dmask w4f d4f).all (fun s => !s.isEmpty) = true
  · simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbb : checkBBoxFast 3 bprofs part (mkCompactSets part hmask dmask w4f d4f) = true
    · exact ⟨hne, Or.inl hbb⟩
    · simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
      cases certs with
      | nil => cases h
      | cons c rest =>
        dsimp only at h
        split_ifs at h with hc
        · exact ⟨hne, Or.inr ⟨c, hc⟩⟩
  · have hf : (partSetsExp part hmask dmask w4f d4f).all (fun s => !s.isEmpty) = false :=
      Bool.eq_false_iff.mpr hne
    simp [hf] at h

private theorem checkD4fCertGo_ok {part : List ℕ} {bprofs : List FastProf}
    {hmask dmask w4f : ℕ} {ds : List ℕ} {certs certs' : List I2Cert}
    (h : checkD4fCertGo part bprofs hmask dmask w4f ds certs = some certs') :
    ∀ d4f ∈ ds, ComboI2CertOk part bprofs hmask dmask w4f d4f := by
  induction ds generalizing certs with
  | nil => intro _ hm; cases hm
  | cons d4f ds ih =>
    simp only [checkD4fCertGo] at h
    cases h1 : checkOneComboI2Cert part bprofs hmask dmask w4f d4f certs with
    | none => rw [h1] at h; cases h
    | some c1 =>
      rw [h1] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact comboI2CertOk_of_checkOneComboI2Cert h1
      · exact ih h x hx

private theorem checkW4fCertGo_ok {part : List ℕ} {bprofs : List FastProf}
    {hmask dmask : ℕ} {d4fs ws : List ℕ} {certs certs' : List I2Cert}
    (h : checkW4fCertGo part bprofs hmask dmask d4fs ws certs = some certs') :
    ∀ w4f ∈ ws, ∀ d4f ∈ d4fs, ComboI2CertOk part bprofs hmask dmask w4f d4f := by
  induction ws generalizing certs with
  | nil => intro _ hm; cases hm
  | cons w4f ws ih =>
    simp only [checkW4fCertGo] at h
    cases h1 : checkD4fCertGo part bprofs hmask dmask w4f d4fs certs with
    | none => rw [h1] at h; cases h
    | some c1 =>
      rw [h1] at h
      intro x hx d4f hd
      rcases List.mem_cons.mp hx with rfl | hx
      · exact checkD4fCertGo_ok h1 d4f hd
      · exact ih h x hx d4f hd

private theorem checkDmaskCertGo_ok {part : List ℕ} {naSlots hmask hvSlots : ℕ}
    {w4fs d4fs dms : List ℕ} {certs certs' : List I2Cert}
    (h : checkDmaskCertGo part naSlots hmask hvSlots w4fs d4fs dms certs = some certs') :
    ∀ dmask ∈ dms, (dmask &&& hmask) = dmask →
      ∀ w4f ∈ w4fs, ∀ d4f ∈ d4fs,
        ComboI2CertOk part
          ((prunedProfs naSlots hvSlots (slotsMaskOf part dmask)).map (mkFastProf naSlots))
          hmask dmask w4f d4f := by
  induction dms generalizing certs with
  | nil => intro _ hm; cases hm
  | cons dmask dms ih =>
    simp only [checkDmaskCertGo] at h
    split_ifs at h with hne
    · intro x hx hsub w4f hw d4f hd
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [hsub] at hne
      · exact ih h x hx hsub w4f hw d4f hd
    · cases h1 : checkW4fCertGo part
          ((prunedProfs naSlots hvSlots (slotsMaskOf part dmask)).map (mkFastProf naSlots))
          hmask dmask d4fs w4fs certs with
      | none => rw [h1] at h; cases h
      | some c1 =>
        rw [h1] at h
        intro x hx hsub w4f hw d4f hd
        rcases List.mem_cons.mp hx with rfl | hx
        · exact checkW4fCertGo_ok h1 w4f hw d4f hd
        · exact ih h x hx hsub w4f hw d4f hd

private theorem checkHmaskCertGo_ok {part : List ℕ} {naSlots : ℕ}
    {dms w4fs d4fs hms : List ℕ} {certs certs' : List I2Cert}
    (h : checkHmaskCertGo part naSlots dms w4fs d4fs hms certs = some certs') :
    ∀ hmask ∈ hms, ∀ dmask ∈ dms, (dmask &&& hmask) = dmask →
      ∀ w4f ∈ w4fs, ∀ d4f ∈ d4fs,
        ComboI2CertOk part
          ((prunedProfs naSlots (slotsMaskOf part hmask) (slotsMaskOf part dmask)).map (mkFastProf naSlots))
          hmask dmask w4f d4f := by
  induction hms generalizing certs with
  | nil => intro _ hm; cases hm
  | cons hmask hms ih =>
    simp only [checkHmaskCertGo] at h
    cases h1 : checkDmaskCertGo part naSlots hmask (slotsMaskOf part hmask) w4fs d4fs dms certs with
    | none => rw [h1] at h; cases h
    | some c1 =>
      rw [h1] at h
      intro x hx dmask hd hsub w4f hw d4f hd4
      rcases List.mem_cons.mp hx with rfl | hx
      · exact checkDmaskCertGo_ok h1 dmask hd hsub w4f hw d4f hd4
      · exact ih h x hx dmask hd hsub w4f hw d4f hd4

/-! ### Equivalence of Cached Pure-`Nat` Engine to Reference Spec -/

private theorem getFastProfF_eq (idx : ℕ) (l : List FastProf) :
    getFastProfF idx l = l[idx]? := by
  induction l generalizing idx with
  | nil => cases idx <;> rfl
  | cons fp rest ih =>
    cases idx with
    | zero => rfl
    | succ k => exact ih k

private theorem checkOneWitnessGoF_eq (pc dc wc oC sC keep cmask f e v : ℕ)
    (part : List ℕ) (bps : List BoxPair) :
    checkOneWitnessGoF pc dc wc oC sC keep cmask f e v part bps =
      checkOneWitnessGo pc dc wc oC sC keep cmask f e v part bps := by
  induction part generalizing bps cmask f e v with
  | nil => cases bps <;> exact fastFits2_eq ..
  | cons sm ps ih =>
    cases bps with
    | nil => exact fastFits2_eq ..
    | cons bp rest =>
      unfold checkOneWitnessGoF checkOneWitnessGo
      have h1 : Nat.beq (Nat.land sm keep) 0 = ((sm &&& keep) == 0) := rfl
      have h2 : Nat.beq (Nat.land cmask 1) 1 = ((cmask &&& 1) == 1) := rfl
      rw [h1, h2]
      cases ((sm &&& keep) == 0)
      · cases ((cmask &&& 1) == 1) <;> simp only [Bool.cond_false, Bool.cond_true,
          Bool.false_eq_true, ↓reduceIte, Nat.add_eq] <;> [exact ih ..; exact congrArg (bp.h2 && ·) (ih ..)]
      · simp only [Bool.cond_true, ↓reduceIte]; exact ih ..

private theorem checkOneWitness4GoF_eq (pc dc wc oC sC keep fW5 fD5 cmask f e v : ℕ)
    (part : List ℕ) (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) :
    checkOneWitness4GoF pc dc wc oC sC keep fW5 fD5 cmask f e v part ups =
      checkOneWitness4Go pc dc wc oC sC keep fW5 fD5 cmask f e v part ups := by
  induction part generalizing ups fW5 fD5 cmask f e v with
  | nil => cases ups <;> exact fastFits2_eq ..
  | cons sm ps ih =>
    cases ups with
    | nil => exact fastFits2_eq ..
    | cons u rest =>
      rcases u with ⟨b00, b10, b01, b11⟩
      unfold checkOneWitness4GoF checkOneWitness4Go
      dsimp only
      have h1 : Nat.beq (Nat.land sm keep) 0 = ((sm &&& keep) == 0) := rfl
      have h2 : Nat.beq (Nat.land cmask 1) 1 = ((cmask &&& 1) == 1) := rfl
      have hgw : Nat.beq (Nat.land fW5 1) 0 = ((fW5 &&& 1) == 0) := rfl
      have hgd : Nat.beq (Nat.land fD5 1) 0 = ((fD5 &&& 1) == 0) := rfl
      rw [h1, h2, hgw, hgd]
      cases ((sm &&& keep) == 0)
      · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
        have hbp : (bif ((fW5 &&& 1) == 0) then (bif ((fD5 &&& 1) == 0) then b11 else b10)
            else (bif ((fD5 &&& 1) == 0) then b01 else b00)) =
            (if !((fW5 &&& 1) == 0) && !((fD5 &&& 1) == 0) then b00
             else if ((fW5 &&& 1) == 0) && !((fD5 &&& 1) == 0) then b10
             else if !((fW5 &&& 1) == 0) && ((fD5 &&& 1) == 0) then b01
             else b11) := by
          cases ((fW5 &&& 1) == 0) <;> cases ((fD5 &&& 1) == 0) <;> rfl
        rw [hbp]
        cases ((cmask &&& 1) == 1)
        · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, Nat.add_eq]; exact ih ..
        · simp only [Bool.cond_true, ↓reduceIte, Nat.add_eq]; exact congrArg (_ && ·) (ih ..)
      · simp only [Bool.cond_true, ↓reduceIte]; exact ih ..

private theorem checkWitnessF_eq (bprofs : List FastProf) (part : List ℕ) (bps : List BoxPair) (w : ℕ) :
    checkWitnessF bprofs part bps w = checkWitness bprofs part bps w := by
  unfold checkWitnessF checkWitness
  have hsh : Nat.shiftRight w 5 = w / 32 := Nat.shiftRight_eq_div_pow w 5
  have hmd : Nat.land w 31 = w % 32 := Nat.and_two_pow_sub_one_eq_mod w 5
  rw [getFastProfF_eq, hsh, hmd]
  cases bprofs[w / 32]? with
  | none => rfl
  | some fp => exact checkOneWitnessGoF_eq ..

private theorem checkWitness4F_eq (bprofs : List FastProf) (part : List ℕ)
    (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) (fW5 fD5 w : ℕ) :
    checkWitness4F bprofs part ups fW5 fD5 w = checkWitness4 bprofs part ups fW5 fD5 w := by
  unfold checkWitness4F checkWitness4
  have hsh : Nat.shiftRight w 5 = w / 32 := Nat.shiftRight_eq_div_pow w 5
  have hmd : Nat.land w 31 = w % 32 := Nat.and_two_pow_sub_one_eq_mod w 5
  rw [getFastProfF_eq, hsh, hmd]
  cases bprofs[w / 32]? with
  | none => rfl
  | some fp => exact checkOneWitness4GoF_eq ..

private theorem checkE5WitnessGoDF_eq (bprofs : List FastProf) (part : List ℕ)
    (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) (fW5 : ℕ) (ds ws : List ℕ) :
    checkE5WitnessGoDF bprofs part ups fW5 ds ws = checkE5WitnessGoD bprofs part ups fW5 ds ws := by
  induction ds generalizing ws with
  | nil => rfl
  | cons fD5 ds ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      unfold checkE5WitnessGoDF checkE5WitnessGoD
      rw [checkWitness4F_eq]
      cases checkWitness4 bprofs part ups fW5 fD5 w <;> simp [ih]

private theorem checkE5WitnessGoWF_eq (bprofs : List FastProf) (part : List ℕ)
    (ups : List (BoxPair × BoxPair × BoxPair × BoxPair)) (mis fws ws : List ℕ) :
    checkE5WitnessGoWF bprofs part ups mis fws ws = checkE5WitnessGoW bprofs part ups mis fws ws := by
  induction fws generalizing ws with
  | nil => rfl
  | cons fW5 fws ih =>
    unfold checkE5WitnessGoWF checkE5WitnessGoW
    rw [checkE5WitnessGoDF_eq]
    cases checkE5WitnessGoD bprofs part ups fW5 mis ws with
    | none => rfl
    | some ws2 => exact ih ws2

private theorem boxSummaryBP00F_eq (s : List FastIvl) :
    boxSummaryBP00F s = boxSummaryBP00 s := by
  unfold boxSummaryBP00F boxSummaryBP00
  suffices ∀ acc, boxSummaryBP00GoF acc s = boxSummaryBP00Go acc s from this _
  intro acc
  induction s generalizing acc with
  | nil => rfl
  | cons x rest ih => simp only [boxSummaryBP00GoF, boxSummaryBP00Go, boxPairStepF_eq]; exact ih _

private theorem boxSummary4F_eq (s : List FastIvl) :
    boxSummary4F s = boxSummary4 s := by
  unfold boxSummary4F boxSummary4
  suffices ∀ a00 a10 a01 a11, boxSummary4GoF a00 a10 a01 a11 s = boxSummary4Go a00 a10 a01 a11 s from this ..
  intro a00 a10 a01 a11
  induction s generalizing a00 a10 a01 a11 with
  | nil => rfl
  | cons x rest ih =>
    simp only [boxSummary4GoF, boxSummary4Go, boxPairStepF_eq]
    exact ih ..

private theorem splitByMask_zero (s : List FastIvl) : splitByMask 0 s = ([], s) := by
  induction s with
  | nil => rfl
  | cons x rest ih => simp [splitByMask, ih]

private theorem splitByMaskF_eq (mask : ℕ) (s : List FastIvl) :
    splitByMaskF mask s = splitByMask mask s := by
  induction s generalizing mask with
  | nil => rfl
  | cons x rest ih =>
    unfold splitByMaskF
    cases h0 : Nat.beq mask 0 with
    | true =>
      have hm : mask = 0 := Nat.eq_of_beq_eq_true h0
      subst hm
      exact (splitByMask_zero (x :: rest)).symm
    | false =>
      simp only [Bool.cond_false, ih, splitByMask]
      have h1 : Nat.beq (Nat.land mask 1) 1 = ((mask &&& 1) == 1) := rfl
      rw [h1]
      cases ((mask &&& 1) == 1) <;> simp

private theorem isMaxIndepRowF_eq (mask : ℕ) (adj : List ℕ) (k : ℕ) (hk : k ≤ adj.length) :
    isMaxIndepRowF mask (mask >>> k) (adj.drop k) =
      (((List.range (adj.length - k)).map (· + k)).all (fun i =>
        if ((mask >>> i) &&& 1) == 1 then (mask &&& adj.getD i 0) == 0 else true) &&
       ((List.range (adj.length - k)).map (· + k)).all (fun i =>
        if ((mask >>> i) &&& 1) == 0 then (mask &&& adj.getD i 0) != 0 else true)) := by
  generalize hn : adj.length - k = n
  induction n generalizing k with
  | zero =>
    rw [List.drop_of_length_le (by omega)]
    rfl
  | succ n ih =>
    have hlt : k < adj.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.range_succ_eq_map, List.map_cons, List.all_cons, List.all_cons]
    simp only [Nat.zero_add, isMaxIndepRowF]
    have hsh : Nat.shiftRight (mask >>> k) 1 = mask >>> (k + 1) := by
      change (mask >>> k) >>> 1 = _; rw [← Nat.shiftRight_add]
    have hmap : ((List.range n).map (· + 1)).map (· + k) = (List.range n).map (· + (k + 1)) := by
      rw [List.map_map]; apply List.map_congr_left; intro x _; dsimp; omega
    have hget : adj.getD k 0 = adj[k]'hlt := List.getD_eq_getElem adj 0 hlt
    rw [hsh, hmap, ih (k + 1) (by omega) (by omega), hget]
    have hbit : ((mask >>> k) &&& 1) < 2 := by
      rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    have hland1 : Nat.land (mask >>> k) 1 = ((mask >>> k) &&& 1) := rfl
    have hland2 : Nat.land mask (adj[k]'hlt) = (mask &&& adj[k]'hlt) := rfl
    have hbq : Nat.beq (mask &&& adj[k]'hlt) 0 = ((mask &&& adj[k]'hlt) == 0) := rfl
    rw [hland1, hland2, hbq]
    rcases (show ((mask >>> k) &&& 1) = 0 ∨ ((mask >>> k) &&& 1) = 1 by omega) with hb | hb <;>
      rw [hb] <;>
      cases hzero : ((mask &&& adj[k]'hlt) == 0) <;>
      simp only [hzero, bne, Bool.not_true, Bool.not_false,
        Bool.cond_true, Bool.cond_false, ↓reduceIte, Bool.false_eq_true,
        Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
        Bool.and_assoc, Bool.and_left_comm] <;>
      (try rfl) <;>
      (try (change _ = false; simp)) <;>
      (try (change false = _; simp)) <;>
      (try (dsimp only [Nat.beq]; simp [Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and]))

private theorem allMisFGo_eq (adj : List ℕ) (m : ℕ) (hlen : adj.length = m) (mask rem : ℕ) :
    allMisFGo adj mask rem =
      ((List.range rem).map (· + mask)).filter (isMaximalIndep m adj) := by
  induction rem generalizing mask with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.filter_cons]
    simp only [Nat.zero_add, allMisFGo]
    have hmap : ((List.range r).map (· + 1)).map (· + mask) = (List.range r).map (· + (mask + 1)) := by
      rw [List.map_map]; apply List.map_congr_left; intro x _; dsimp; omega
    have hrow : isMaxIndepRowF mask mask adj = isMaximalIndep m adj mask := by
      have h0 := isMaxIndepRowF_eq mask adj 0 (Nat.zero_le _)
      simpa [isMaximalIndep, isIndepMask, hlen] using h0
    rw [hrow, hmap, ← ih (mask + 1)]
    cases isMaximalIndep m adj mask <;> rfl

private theorem allMisF_eq (m : ℕ) (adj : List ℕ) (hlen : adj.length = m) :
    allMisF m adj = allMis m adj := by
  unfold allMisF allMis
  have h := allMisFGo_eq adj m hlen 0 (1 <<< m)
  simpa using h

private theorem checkI2CertF_eq (bprofs : List FastProf) (part : List ℕ)
    (cur : List (List FastIvl)) (c : I2Cert) :
    checkI2CertF bprofs part cur c = checkI2Cert bprofs part cur c := by
  induction c generalizing cur with
  | L w =>
    unfold checkI2CertF checkI2Cert
    rw [checkWitnessF_eq]
    congr 1
    exact List.map_congr_left (fun s _ => boxSummaryBP00F_eq s)
  | E ws =>
    unfold checkI2CertF checkI2Cert
    dsimp only
    rw [boxAdjFastF_eq]
    have hany : (boxAdjFast cur).any (fun a => !Nat.beq a 0) =
        (boxAdjFast cur).any (fun a => a != 0) := rfl
    rw [hany]
    cases (boxAdjFast cur).any (fun a => a != 0) with
    | false => rfl
    | true =>
      simp only [Bool.cond_true, ↓reduceIte]
      have hlen : (boxAdjFast cur).length = cur.length := by simp [boxAdjFast]
      rw [allMisF_eq cur.length (boxAdjFast cur) hlen, checkE5WitnessGoWF_eq]
      have hups : cur.map boxSummary4F = cur.map boxSummary4 :=
        List.map_congr_left (fun s _ => boxSummary4F_eq s)
      rw [hups]
  | S idx mask l r ihl ihr =>
    unfold checkI2CertF checkI2Cert
    rw [splitByMaskF_eq]
    dsimp only
    rw [ihl, ihr]

private theorem mkGroupCache_length (hmask dmask : ℕ) (part : List ℕ) :
    (mkGroupCache hmask dmask part).length = part.length := by
  induction part generalizing hmask dmask with
  | nil => rfl
  | cons sm rest ih => simp [mkGroupCache, ih]

private theorem mkGroupCache_getElem (hmask dmask : ℕ) (part : List ℕ) (i : ℕ)
    (hi : i < part.length) :
    (mkGroupCache hmask dmask part)[i]'(by rw [mkGroupCache_length]; exact hi) =
      mkGroupCacheEntry (part[i]'hi) (((hmask >>> i) &&& 1) == 1) (((dmask >>> i) &&& 1) == 1) := by
  induction part generalizing hmask dmask i with
  | nil => cases hi
  | cons sm rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [mkGroupCache, List.getElem_cons_succ]
      rw [ih (Nat.shiftRight hmask 1) (Nat.shiftRight dmask 1) k (Nat.lt_of_succ_lt_succ hi)]
      have h1 : (Nat.shiftRight hmask 1) >>> k = hmask >>> (k + 1) := by
        change (hmask >>> 1) >>> k = _; rw [← Nat.shiftRight_add, Nat.add_comm]
      have h2 : (Nat.shiftRight dmask 1) >>> k = dmask >>> (k + 1) := by
        change (dmask >>> 1) >>> k = _; rw [← Nat.shiftRight_add, Nat.add_comm]
      rw [h1, h2]

private theorem cacheAllNe_eq (part : List ℕ) (hmask dmask w4f d4f : ℕ) :
    cacheAllNe w4f d4f 0 (mkGroupCache hmask dmask part) =
      (partSetsExp part hmask dmask w4f d4f).all (fun s => !s.isEmpty) := by
  set cache := mkGroupCache hmask dmask part
  have hlen : cache.length = part.length := mkGroupCache_length hmask dmask part
  suffices ∀ i, i ≤ part.length →
      cacheAllNe w4f d4f i (cache.drop i) =
      ((partSetsExp part hmask dmask w4f d4f).drop i).all (fun s => !s.isEmpty) by
    simpa using this 0 (Nat.zero_le _)
  intro i hi
  generalize hn : part.length - i = n
  induction n generalizing i with
  | zero =>
    rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by simp [partSetsExp]; omega)]
    rfl
  | succ n ih =>
    have hlt : i < part.length := by omega
    have hltc : i < cache.length := by omega
    have hlte : i < (partSetsExp part hmask dmask w4f d4f).length := by simp [partSetsExp]; omega
    rw [List.drop_eq_getElem_cons hltc, List.drop_eq_getElem_cons hlte, List.all_cons]
    simp only [cacheAllNe]
    rw [ih (i + 1) (by omega) (by omega)]
    congr 1
    rw [mkGroupCache_getElem hmask dmask part i hlt]
    simp only [partSetsExp, List.getElem_map, List.getElem_zip, List.getElem_range, mkGroupCacheEntry]
    have hw : Nat.beq i w4f = (i == w4f) := rfl
    have hd : Nat.beq i d4f = (i == d4f) := rfl
    rw [hw, hd]
    cases hw' : (i == w4f) <;> cases hd' : (i == d4f) <;>
      cases hh' : (((hmask >>> i) &&& 1) == 1) <;>
      simp only [bne, hw', hd', hh', Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false,
        Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true, Nat.sub_eq] <;>
      rfl

private theorem cacheCompSets_eq (part : List ℕ) (hmask dmask w4f d4f : ℕ) :
    cacheCompSets w4f d4f 0 (mkGroupCache hmask dmask part) =
      mkCompactSets part hmask dmask w4f d4f := by
  set cache := mkGroupCache hmask dmask part
  have hlen : cache.length = part.length := mkGroupCache_length hmask dmask part
  suffices ∀ i, i ≤ part.length →
      cacheCompSets w4f d4f i (cache.drop i) =
      (mkCompactSets part hmask dmask w4f d4f).drop i by
    simpa using this 0 (Nat.zero_le _)
  intro i hi
  generalize hn : part.length - i = n
  induction n generalizing i with
  | zero =>
    rw [List.drop_of_length_le (by omega),
      List.drop_of_length_le (by simp [mkCompactSets, partSetsExp]; omega)]
    rfl
  | succ n ih =>
    have hlt : i < part.length := by omega
    have hltc : i < cache.length := by omega
    have hlte : i < (mkCompactSets part hmask dmask w4f d4f).length := by
      simp [mkCompactSets, partSetsExp]; omega
    rw [List.drop_eq_getElem_cons hltc, List.drop_eq_getElem_cons hlte]
    simp only [cacheCompSets]
    rw [ih (i + 1) (by omega) (by omega)]
    congr 1
    rw [mkGroupCache_getElem hmask dmask part i hlt]
    have hget : part.getD i 0 = part[i]'hlt := List.getD_eq_getElem part 0 hlt
    simp only [mkCompactSets, partSetsExp, List.getElem_map, List.getElem_zip, List.getElem_range,
      hget, mkGroupCacheEntry, mkCompList]
    have hw : Nat.beq i w4f = (i == w4f) := rfl
    have hd : Nat.beq i d4f = (i == d4f) := rfl
    rw [hw, hd]
    cases hw' : (i == w4f) <;> cases hd' : (i == d4f) <;>
      cases hh' : (((hmask >>> i) &&& 1) == 1) <;>
      simp only [bne, hw', hd', hh', Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false,
        Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true, Nat.sub_eq] <;>
      rfl

private theorem cacheCompSums_eq' (part : List ℕ) (hmask dmask w4f d4f : ℕ) :
    cacheCompSums w4f d4f 0 (mkGroupCache hmask dmask part) =
      (mkCompactSets part hmask dmask w4f d4f).map (fun s => boxSummaryBP (s.map FastBP.bp)) := by
  rw [← cacheCompSets_eq]
  suffices ∀ (p : List ℕ) (hm dm i : ℕ),
      cacheCompSums w4f d4f i (mkGroupCache hm dm p) =
      (cacheCompSets w4f d4f i (mkGroupCache hm dm p)).map (fun s => boxSummaryBP (s.map FastBP.bp)) from
    this part hmask dmask 0
  intro p
  induction p with
  | nil => intro _ _ _; rfl
  | cons sm rest ih =>
    intro hm dm i
    simp only [mkGroupCache, cacheCompSums, cacheCompSets, List.map_cons, ih]
    congr 1
    dsimp only [mkGroupCacheEntry]
    cases Nat.beq i w4f <;> cases Nat.beq i d4f <;> simp [boxSummaryFBP_eq]

private theorem cacheFastSets_eq (part : List ℕ) (hmask dmask w4f d4f : ℕ) :
    cacheFastSets w4f d4f 0 (mkGroupCache hmask dmask part) =
      mkFastSets part hmask dmask w4f d4f := by
  set cache := mkGroupCache hmask dmask part
  have hlen : cache.length = part.length := mkGroupCache_length hmask dmask part
  suffices ∀ i, i ≤ part.length →
      cacheFastSets w4f d4f i (cache.drop i) =
      (mkFastSets part hmask dmask w4f d4f).drop i by
    simpa using this 0 (Nat.zero_le _)
  intro i hi
  generalize hn : part.length - i = n
  induction n generalizing i with
  | zero =>
    rw [List.drop_of_length_le (by omega),
      List.drop_of_length_le (by simp [mkFastSets, partSetsExp]; omega)]
    rfl
  | succ n ih =>
    have hlt : i < part.length := by omega
    have hltc : i < cache.length := by omega
    have hlte : i < (mkFastSets part hmask dmask w4f d4f).length := by
      simp [mkFastSets, partSetsExp]; omega
    rw [List.drop_eq_getElem_cons hltc, List.drop_eq_getElem_cons hlte]
    simp only [cacheFastSets]
    rw [ih (i + 1) (by omega) (by omega)]
    congr 1
    rw [mkGroupCache_getElem hmask dmask part i hlt]
    have hget : part.getD i 0 = part[i]'hlt := List.getD_eq_getElem part 0 hlt
    have hw0 : ((List.range part.length).map (fun j => if j != w4f then 1 else 0)).getD i 0 =
        (if i != w4f then 1 else 0) := by simp [List.getD, hlt]
    have hd0 : ((List.range part.length).map (fun j => if j != d4f then 1 else 0)).getD i 0 =
        (if i != d4f then 1 else 0) := by simp [List.getD, hlt]
    simp only [mkFastSets, partSetsExp, List.getElem_map, List.getElem_zip, List.getElem_range,
      hget, hw0, hd0, mkGroupCacheEntry, mkFastList]
    have hw : Nat.beq i w4f = (i == w4f) := rfl
    have hd : Nat.beq i d4f = (i == d4f) := rfl
    rw [hw, hd]
    cases hw' : (i == w4f) <;> cases hd' : (i == d4f) <;>
      cases hh' : (((hmask >>> i) &&& 1) == 1) <;>
      simp only [bne, hw', hd', hh', Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false,
        Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true, Nat.sub_eq, upgradeFromListF_eq] <;>
      rfl

private theorem checkOneComboCached_eq (part : List ℕ) (bprofs : List FastProf)
    (hmask dmask w4f d4f : ℕ) (certs : List I2Cert) :
    checkOneComboCached part (mkGroupCache hmask dmask part) bprofs w4f d4f certs =
      checkOneComboI2Cert part bprofs hmask dmask w4f d4f certs := by
  unfold checkOneComboCached checkOneComboI2Cert
  dsimp only
  rw [cacheAllNe_eq, cacheCompSets_eq,
    checkBBoxGoF_eq 3 bprofs part _ _ (cacheCompSums_eq' part hmask dmask w4f d4f),
    cacheFastSets_eq]
  cases ((partSetsExp part hmask dmask w4f d4f).all (fun s => !s.isEmpty)) with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
    cases checkBBoxFast 3 bprofs part (mkCompactSets part hmask dmask w4f d4f) with
    | true => rfl
    | false =>
      simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      cases certs with
      | nil => rfl
      | cons c rest =>
        dsimp only
        rw [checkI2CertF_eq]
        cases checkI2Cert bprofs part (mkFastSets part hmask dmask w4f d4f) c <;> rfl

private theorem checkD4fCached_eq (part : List ℕ) (bprofs : List FastProf)
    (hmask dmask w4f : ℕ) (ds : List ℕ) (certs : List I2Cert) :
    checkD4fCached part (mkGroupCache hmask dmask part) bprofs w4f ds certs =
      checkD4fCertGo part bprofs hmask dmask w4f ds certs := by
  induction ds generalizing certs with
  | nil => rfl
  | cons d4f ds ih =>
    unfold checkD4fCached checkD4fCertGo
    rw [checkOneComboCached_eq]
    cases checkOneComboI2Cert part bprofs hmask dmask w4f d4f certs with
    | none => rfl
    | some certs' => exact ih certs'

private theorem checkW4fCached_eq (part : List ℕ) (bprofs : List FastProf)
    (hmask dmask : ℕ) (d4fs ws : List ℕ) (certs : List I2Cert) :
    checkW4fCached part (mkGroupCache hmask dmask part) bprofs d4fs ws certs =
      checkW4fCertGo part bprofs hmask dmask d4fs ws certs := by
  induction ws generalizing certs with
  | nil => rfl
  | cons w4f ws ih =>
    unfold checkW4fCached checkW4fCertGo
    rw [checkD4fCached_eq]
    cases checkD4fCertGo part bprofs hmask dmask w4f d4fs certs with
    | none => rfl
    | some certs' => exact ih certs'

private theorem checkDmaskCached_eq (part : List ℕ) (naSlots hmask hvSlots : ℕ)
    (w4fs d4fs dms : List ℕ) (certs : List I2Cert) :
    checkDmaskCached part naSlots hmask hvSlots w4fs d4fs dms certs =
      checkDmaskCertGo part naSlots hmask hvSlots w4fs d4fs dms certs := by
  induction dms generalizing certs with
  | nil => rfl
  | cons dmask dms ih =>
    unfold checkDmaskCached checkDmaskCertGo
    have hcond : (!Nat.beq (Nat.land dmask hmask) dmask) = ((dmask &&& hmask) != dmask) := rfl
    rw [hcond]
    cases ((dmask &&& hmask) != dmask) with
    | true => simp only [Bool.cond_true, ↓reduceIte]; exact ih certs
    | false =>
      simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [checkW4fCached_eq]
      cases checkW4fCertGo part ((prunedProfs naSlots hvSlots (slotsMaskOf part dmask)).map (mkFastProf naSlots))
          hmask dmask d4fs w4fs certs with
      | none => rfl
      | some certs' => exact ih certs'

private theorem checkHmaskCached_eq (part : List ℕ) (naSlots : ℕ)
    (dms w4fs d4fs hms : List ℕ) (certs : List I2Cert) :
    checkHmaskCached part naSlots dms w4fs d4fs hms certs =
      checkHmaskCertGo part naSlots dms w4fs d4fs hms certs := by
  induction hms generalizing certs with
  | nil => rfl
  | cons hmask hms ih =>
    unfold checkHmaskCached checkHmaskCertGo
    dsimp only
    rw [checkDmaskCached_eq]
    cases checkDmaskCertGo part naSlots hmask (slotsMaskOf part hmask) w4fs d4fs dms certs with
    | none => rfl
    | some certs' => exact ih certs'

theorem comboI2CertOk_of_checkPartI2CertRange {part : List ℕ} {hLo hHi : ℕ} {certs : List I2Cert}
    (h : checkPartI2CertRange part hLo hHi certs = true)
    {hmask dmask w4f d4f : ℕ}
    (hlo : hLo ≤ hmask) (hhi : hmask < hHi)
    (hdm : dmask < 1 <<< part.length) (hsub : (dmask &&& hmask) = dmask)
    (hw4 : w4f < part.length) (hd4 : d4f < part.length) :
    ComboI2CertOk part
      ((prunedProfs (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask)).map
        (mkFastProf (nonaffMask part)))
      hmask dmask w4f d4f := by
  unfold checkPartI2CertRange at h
  dsimp only at h
  rw [checkHmaskCached_eq] at h
  cases hgo : checkHmaskCertGo part (nonaffMask part) (List.range (1 <<< part.length))
      (List.range part.length) (List.range part.length)
      ((List.range (hHi - hLo)).map (· + hLo)) certs with
  | none => rw [hgo] at h; cases h
  | some certs' =>
    have hhm_mem : hmask ∈ (List.range (hHi - hLo)).map (· + hLo) :=
      List.mem_map.mpr ⟨hmask - hLo, List.mem_range.mpr (by omega), by omega⟩
    exact checkHmaskCertGo_ok hgo hmask hhm_mem dmask (List.mem_range.mpr hdm) hsub
      w4f (List.mem_range.mpr hw4) d4f (List.mem_range.mpr hd4)

theorem comboI2CertOk_of_checkPartI2Cert {part : List ℕ} {certs : List I2Cert}
    (h : checkPartI2Cert part certs = true)
    {hmask dmask w4f d4f : ℕ}
    (hhm : hmask < 1 <<< part.length) (hdm : dmask < 1 <<< part.length)
    (hsub : (dmask &&& hmask) = dmask)
    (hw4 : w4f < part.length) (hd4 : d4f < part.length) :
    ComboI2CertOk part
      ((prunedProfs (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask)).map
        (mkFastProf (nonaffMask part)))
      hmask dmask w4f d4f :=
  comboI2CertOk_of_checkPartI2CertRange h (Nat.zero_le _) hhm hdm hsub hw4 hd4

theorem comboI2CertOk_of_checkPartI2CertRangeD {part : List ℕ} {hmask dLo dHi : ℕ} {certs : List I2Cert}
    (h : checkPartI2CertRangeD part hmask dLo dHi certs = true)
    {dmask w4f d4f : ℕ}
    (hlo : dLo ≤ dmask) (hhi : dmask < dHi)
    (hsub : (dmask &&& hmask) = dmask)
    (hw4 : w4f < part.length) (hd4 : d4f < part.length) :
    ComboI2CertOk part
      ((prunedProfs (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask)).map
        (mkFastProf (nonaffMask part)))
      hmask dmask w4f d4f := by
  unfold checkPartI2CertRangeD at h
  dsimp only at h
  rw [checkDmaskCached_eq] at h
  cases hgo : checkDmaskCertGo part (nonaffMask part) hmask (slotsMaskOf part hmask)
      (List.range part.length) (List.range part.length)
      ((List.range (dHi - dLo)).map (· + dLo)) certs with
  | none => rw [hgo] at h; cases h
  | some certs' =>
    have hdm_mem : dmask ∈ (List.range (dHi - dLo)).map (· + dLo) :=
      List.mem_map.mpr ⟨dmask - dLo, List.mem_range.mpr (by omega), by omega⟩
    exact checkDmaskCertGo_ok hgo dmask hdm_mem hsub
      w4f (List.mem_range.mpr hw4) d4f (List.mem_range.mpr hd4)

theorem comboI2CertOk_of_checkPartI2CertRangeDW {part : List ℕ} {hmask dmask wLo wHi : ℕ} {certs : List I2Cert}
    (h : checkPartI2CertRangeDW part hmask dmask wLo wHi certs = true)
    {w4f d4f : ℕ}
    (hlo : wLo ≤ w4f) (hhi : w4f < wHi) (hd4 : d4f < part.length) :
    ComboI2CertOk part
      ((prunedProfs (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask)).map
        (mkFastProf (nonaffMask part)))
      hmask dmask w4f d4f := by
  unfold checkPartI2CertRangeDW at h
  dsimp only at h
  rw [checkW4fCached_eq] at h
  cases hgo : checkW4fCertGo part
      ((prunedProfs (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask)).map
        (mkFastProf (nonaffMask part)))
      hmask dmask (List.range part.length) ((List.range (wHi - wLo)).map (· + wLo)) certs with
  | none => rw [hgo] at h; cases h
  | some certs' =>
    have hw_mem : w4f ∈ (List.range (wHi - wLo)).map (· + wLo) :=
      List.mem_map.mpr ⟨w4f - wLo, List.mem_range.mpr (by omega), by omega⟩
    exact checkW4fCertGo_ok hgo w4f hw_mem d4f (List.mem_range.mpr hd4)

theorem exists_prof_of_comboI2CertOk {part : List ℕ} {hmask dmask w4f d4f : ℕ}
    (hpart : ∀ sm ∈ part, 1 ≤ sm ∧ sm ≤ 30)
    (hok : ComboI2CertOk part
      ((prunedProfs (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask)).map
        (mkFastProf (nonaffMask part)))
      hmask dmask w4f d4f)
    (xs : List ChoiceRec) (hlen : xs.length = part.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < (partSetsExp part hmask dmask w4f d4f).length),
      xs[i]'h1 ∈ (partSetsExp part hmask dmask w4f d4f)[i]'h2)
    (badW5 badD5 : ℕ) (hWlt : badW5 < 1 <<< part.length) (hDlt : badD5 < 1 <<< part.length)
    (hW_ind : ∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
      pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (((badW5 >>> i) &&& 1) = 1 ∧ ((badW5 >>> j) &&& 1) = 1))
    (hD_ind : ∀ i (hi : i < xs.length) j (hj : j < xs.length), i ≠ j →
      pairEdge5B (xs[i]'hi).a (xs[i]'hi).slo (xs[j]'hj).a (xs[j]'hj).slo = true →
      ¬ (((badD5 >>> i) &&& 1) = 1 ∧ ((badD5 >>> j) &&& 1) = 1)) :
    ∃ pid : ProfId,
      profAllowedFor (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask) pid = true ∧
      ∃ fW5 fD5 : ℕ,
        (∀ i < xs.length, ((fW5 >>> i) &&& 1) = 0 → ((badW5 >>> i) &&& 1) = 0) ∧
        (∀ i < xs.length, ((fD5 >>> i) &&& 1) = 0 → ((badD5 >>> i) &&& 1) = 0) ∧
        let ys := (xs.zip (List.range xs.length)).map (fun (x, i) =>
          let gw := ((fW5 >>> i) &&& 1) == 0
          let gd := ((fD5 >>> i) &&& 1) == 0
          if !gw && !gd then x
          else upFnForPart part hmask dmask i
            (if gw then 2 else ((List.range part.length).map (fun i => if i != w4f then 1 else 0)).getD i 0)
            (if gd then 2 else ((List.range part.length).map (fun i => if i != d4f then 1 else 0)).getD i 0) x)
        ∃ cs : List Bool,
          cs.length = ys.length ∧
          (∀ i (h1 : i < cs.length) (h2 : i < ys.length), cs[i]'h1 = true → (ys[i]'h2).has2 = true) ∧
          profClosesConcrete (nonaffMask part) part (pickChoices ys cs) pid = true := by
  rcases hok with ⟨hne, hbb | ⟨c, hc⟩⟩
  · -- Compact BBoxFast path: directly implies checkOneComboI2Fast = true!
    have hfast : checkOneComboI2Fast part
        ((prunedProfs (nonaffMask part) (slotsMaskOf part hmask) (slotsMaskOf part dmask)).map
          (mkFastProf (nonaffMask part))) hmask dmask w4f d4f = true := by
      unfold checkOneComboI2Fast
      simp only [Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨hne, Or.inl hbb⟩
    exact exists_prof_of_checkOneComboI2Fast hpart hfast xs hlen hmem badW5 badD5 hWlt hDlt hW_ind hD_ind
  · -- Certified hybrid path
    set m := part.length
    let w0s := (List.range m).map (fun i => if i != w4f then 1 else 0)
    let d0s := (List.range m).map (fun i => if i != d4f then 1 else 0)
    let setsE := partSetsExp part hmask dmask w4f d4f
    let fastSets := mkFastSets part hmask dmask w4f d4f
    have hlenF : xs.length = fastSets.length := by simp [fastSets, mkFastSets, partSetsExp, hlen, m]
    have hvalidF : ∀ i (hi : i < fastSets.length), ∀ fc ∈ fastSets[i]'hi,
        fc.Valid (upFnForPart part hmask dmask i 2 (d0s.getD i 0))
                 (upFnForPart part hmask dmask i (w0s.getD i 0) 2)
                 (upFnForPart part hmask dmask i 2 2) := by
      intro i hi fc hfc
      simp only [fastSets, mkFastSets, List.getElem_map, List.getElem_zip, List.getElem_range] at hfc
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hfc
      exact ⟨rfl, rfl, rfl,
        congrArg toBoxPair (upgradeFromList_eq _ _ _ _ _ _ x),
        congrArg toBoxPair (upgradeFromList_eq _ _ _ _ _ _ x),
        congrArg toBoxPair (upgradeFromList_eq _ _ _ _ _ _ x)⟩
    have hmemF : ∀ i (h1 : i < xs.length) (h2 : i < fastSets.length),
        ∃ fc ∈ fastSets[i]'h2, fc.orig = xs[i]'h1 := by
      intro i h1 h2
      have hi_e : i < setsE.length := by simp [setsE, partSetsExp]; omega
      simp only [fastSets, mkFastSets, List.getElem_map, List.getElem_zip, List.getElem_range]
      exact ⟨_, List.mem_map_of_mem (hmem i h1 hi_e), rfl⟩
    obtain ⟨pid, hpid, fW5, fD5, hsubW, hsubD, cs, hclen, hcok, hclose⟩ :=
      exists_prof_of_checkI2Cert (upFnForPart part hmask dmask) _ _ part w0s d0s fastSets c
        hvalidF hc xs hlenF hmemF badW5 badD5
        (by simpa [fastSets, mkFastSets, partSetsExp, m] using hWlt)
        (by simpa [fastSets, mkFastSets, partSetsExp, m] using hDlt) hW_ind hD_ind
    exact ⟨pid, prunedProfs_allowed _ _ _ hpid, fW5, fD5, hsubW, hsubD, cs, hclen, hcok, hclose⟩

end Koala6976.Band2351.RescueTables

end
