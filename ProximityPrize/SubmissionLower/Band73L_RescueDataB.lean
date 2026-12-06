import ProximityPrize.SubmissionLower.Band73L_RescueDataA
import ProximityPrize.SubmissionLower.Band73L_HeavyData1
import ProximityPrize.SubmissionLower.Band73L_HeavyData2

namespace LowBand

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6972.Band2283.RescueTables

def heavyIvls (am wm dm : ℕ) (hh1p idp : Bool) : List ChoiceRec :=
  let key := (((am * 3 + wm) * 3 + dm) * 2 + (if hh1p then 1 else 0)) * 2 + (if idp then 1 else 0)
  if Nat.ble am 15 then heavyIvls1 key else heavyIvls2 key

def heavyKeyOk (am wm dm : ℕ) (hh1p idp : Bool) : Bool :=
  let sm := 31 - am
  let ivls := heavyIvls am wm dm hh1p idp
  ivls.all (fun iv =>
    let hasLW := ivls.any (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi)
    choiceRecOk am wm dm hh1p hasLW iv) &&
  ([2, 3, 4, 5, 6, 7] : List ℕ).all (fun a =>
    let hmin := heavyMinOf a
    let smax := smaxMask sm a
    if Nat.ble hmin smax then
      (List.range (smax + 1 - hmin)).all (fun d =>
        let s := hmin + d
        if isDeepOf a s == idp then
          ivls.any (fun iv => !iv.isLW && iv.a == a && Nat.ble iv.slo s && Nat.ble s iv.shi)
        else true)
    else true)

private theorem heavy_all_ok_1 :
    ((List.range 15).map (· + 1)).all (fun am =>
      [0, 1, 2].all (fun wm =>
        [0, 1, 2].all (fun dm =>
          [false, true].all (fun hh1p =>
            [false, true].all (fun idp =>
              if (heavyIvls am wm dm hh1p idp).isEmpty then true
              else heavyKeyOk am wm dm hh1p idp))))) = true := by
  decide +kernel

private theorem heavy_all_ok_2 :
    ((List.range 15).map (· + 16)).all (fun am =>
      [0, 1, 2].all (fun wm =>
        [0, 1, 2].all (fun dm =>
          [false, true].all (fun hh1p =>
            [false, true].all (fun idp =>
              if (heavyIvls am wm dm hh1p idp).isEmpty then true
              else heavyKeyOk am wm dm hh1p idp))))) = true := by
  decide +kernel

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

/-! ### Case I-1 (`30/30`) & `H1'` Subcase 2 (`h1p_k0_hvy` / `h1p_k0_dp`) -/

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
          choiceFitsProf .h1p_k0_hvy 0 xi ||
          ((lightPerA 28 w0 d0).all (pairFitsProf .h1p_na_hvy xi) &&
           (heavyIvls 28 w0 d0 false false).all (pairFitsProf .h1p_hvy_hvy xi) &&
           (heavyIvls 28 w0 d0 false true).all (pairFitsProf .h1p_dp_hvy xi))))) = true := by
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

end Koala6972.Band2283.RescueTables

end LowBand
