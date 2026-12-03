import ProximityPrize.SubmissionLower.Band2295_CaseI2Tbl

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000

/-!
# Fast Pruned Bounding-Box Engine for Non-Solo Case I-2 (`Band2295_CaseI2Fast`)

Uses O(1) depth-5 binary-tree lookup tables from `Band2295_CaseI2Tbl` (ZERO `heavyLookup`/`lightLookup`
calls during `CaseI2A..E`!), plus `p4 = false`, `prunedProfs`, `FastA`, and `FastB1`.
-/

namespace Koala6971.Band2295.CaseI2Fast

open Koala6971.Band2295.RescueTables
open Koala6971.Band2295.CaseI2Tbl

def nonSoloCandsNoP4 (part : List ℕ) (hmask f_pw4 f_pd4 f_pw5 f_pd5 : ℕ) : List (List TagBox) :=
  let use5 := decide (2 ≤ pop5 hmask)
  (part.zip (List.range part.length)).map (fun (sm, i) =>
    let amask := 31 - sm
    let ih := ((hmask >>> i) &&& 1) == 1
    let pw4 := i != f_pw4
    let pd4 := i != f_pd4
    if !ih then
      let r := lightLookup amask false pw4 pd4
      [⟨0, ⟨r.fee, 0, 0⟩, 0⟩]
    else
      let (pw, pd, u5) :=
        if use5 && (i != f_pw5 || i != f_pd5) then (i != f_pw5, i != f_pd5, true)
        else (pw4, pd4, false)
      heavyCandsNoP4 sm pw pd u5)

def fastCandsNoP4 (part : List ℕ) (hmask f_pw4 f_pd4 f_pw5 f_pd5 : ℕ) : List (List TagBox) :=
  let use5 := decide (2 ≤ pop5 hmask)
  (part.zip (List.range part.length)).map (fun (sm, i) =>
    let amask := 31 - sm
    let ih := ((hmask >>> i) &&& 1) == 1
    let pw4 := i != f_pw4
    let pd4 := i != f_pd4
    if !ih then
      [⟨0, ⟨fastLightFee amask pw4 pd4, 0, 0⟩, 0⟩]
    else
      let (pw, pd, u5) :=
        if use5 && (i != f_pw5 || i != f_pd5) then (i != f_pw5, i != f_pd5, true)
        else (pw4, pd4, false)
      fastHeavyCands sm pw pd u5)

theorem fastCandsNoP4_eq {part : List ℕ} (hsm : ∀ sm ∈ part, 1 ≤ sm ∧ sm ≤ 30)
    (hmask f_pw4 f_pd4 f_pw5 f_pd5 : ℕ) :
    fastCandsNoP4 part hmask f_pw4 f_pd4 f_pw5 f_pd5 =
    nonSoloCandsNoP4 part hmask f_pw4 f_pd4 f_pw5 f_pd5 := by
  unfold fastCandsNoP4 nonSoloCandsNoP4
  apply List.map_congr_left
  intro ⟨sm, i⟩ hzi
  have hmem : sm ∈ part := (List.of_mem_zip hzi).1
  obtain ⟨h1, h2⟩ := hsm sm hmem
  dsimp only
  split_ifs
  · rw [fastLightFee_eq (by omega) (by omega)]
  · rw [fastHeavyCands_eq h1 h2]
  · rw [fastHeavyCands_eq h1 h2]

def pruneProfsAux (seen : List (Option ℕ)) : List ProfId → List ProfId
  | [] => []
  | p :: ps =>
    let ks := profKilledSlot p
    if seen.contains ks then pruneProfsAux seen ps
    else p :: pruneProfsAux (ks :: seen) ps

theorem pruneProfsAux_sub (seen : List (Option ℕ)) (ps : List ProfId) {p : ProfId}
    (hp : p ∈ pruneProfsAux seen ps) : p ∈ ps := by
  induction ps generalizing seen with
  | nil => cases hp
  | cons q qs ih =>
    unfold pruneProfsAux at hp; dsimp only at hp
    split_ifs at hp with h
    · exact List.mem_cons_of_mem q (ih seen hp)
    · rcases List.mem_cons.mp hp with rfl | hq
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem q (ih _ hq)

def prunedProfs (part : List ℕ) (hmask : ℕ) : List ProfId :=
  pruneProfsAux [] ((soundNonSoloProfs.filter (profAllowedForPart part hmask)).reverse)

theorem prunedProfs_sub (part : List ℕ) (hmask : ℕ) {pid : ProfId}
    (h : pid ∈ prunedProfs part hmask) :
    pid ∈ soundNonSoloProfs.filter (profAllowedForPart part hmask) :=
  List.mem_reverse.mp (pruneProfsAux_sub [] _ h)

def profCoversBoxesNoA6 (n_aff : ℕ) (part : List ℕ) (bboxes : List Box) (pid : ProfId) : Bool :=
  match pid with
  | .p4_killH3 => false
  | _ =>
    let (pc, dc, wc, oC, sC) := profParams pid
    let tot := sumBoxes n_aff (profKilledSlot pid) (part.zip bboxes)
    fastFitsAnyBook pc dc wc oC sC tot.f tot.e tot.v

theorem profClosesConcrete_of_coversBoxesNoA6 {n_aff : ℕ} {part : List ℕ} {bboxes : List Box}
    {xs : List TagBox} {pid : ProfId}
    (hpid : pid ∈ soundNonSoloProfs)
    (hlen : xs.length = bboxes.length)
    (hle : ∀ i (h1 : i < xs.length) (h2 : i < bboxes.length),
      (xs[i]'h1).box.f ≤ (bboxes[i]'h2).f ∧
      (xs[i]'h1).box.e ≤ (bboxes[i]'h2).e ∧
      (xs[i]'h1).box.v ≤ (bboxes[i]'h2).v)
    (hcov : profCoversBoxesNoA6 n_aff part bboxes pid = true) :
    profClosesConcrete n_aff part xs pid = true := by
  have hne4 : pid ≠ .p4_killH3 := by
    intro h; subst h; simp [profCoversBoxesNoA6] at hcov
  have hflags0 : profReqD pid = 0 ∧ profReq24 pid = 0 ∧ profReq26 pid = 0 := by
    cases pid <;> simp [soundNonSoloProfs, profReqD, profReq24, profReq26] at hpid ⊢
  have hfit : let (pc, dc, wc, oC, sC) := profParams pid
      let tot := sumBoxes n_aff (profKilledSlot pid) (part.zip bboxes)
      fastFitsAnyBook pc dc wc oC sC tot.f tot.e tot.v = true := by
    cases pid <;> first | exact (hne4 rfl).elim | exact hcov
  unfold profClosesConcrete
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases pid <;> first | exact (hne4 rfl).elim | trivial
  · simp [hflags0.1, hflags0.2.1, hflags0.2.2]
  · have hfast := fitsAnyBook_of_fast hfit
    have hsum := sumBoxes_mono n_aff (profKilledSlot pid)
      (part.zip (xs.map TagBox.box)) (part.zip bboxes)
      (by simp [hlen])
      (fun i h1 h2 => by simp [List.getElem_zip])
      (fun i h1 h2 => by
        have hi_x : i < xs.length := by simp at h1; omega
        have hi_b : i < bboxes.length := by omega
        simpa [List.getElem_zip] using hle i hi_x hi_b)
    exact fitsAnyBook_mono hsum.1 hsum.2.1 hsum.2.2 hfast

def checkHmaskFast (part : List ℕ) (hmask : ℕ) : Bool :=
  let m := part.length
  let n_aff := 5 - pop5 (nonaffMask part)
  let use5 := decide (2 ≤ pop5 hmask)
  let bprofs := prunedProfs part hmask
  let gboxes := (part.zip (List.range m)).map (fun (sm, i) =>
    if ((hmask >>> i) &&& 1) == 1 then fastHeavyGlobal sm use5 else fastLightMax (31 - sm))
  if bprofs.any (profCoversBoxesNoA6 n_aff part gboxes) then true
  else
    let hIdxs := (List.range m).filter (fun i => ((hmask >>> i) &&& 1) == 1)
    let lIdxs := (List.range m).filter (fun i => ((hmask >>> i) &&& 1) == 0)
    if !use5 then
      (List.range m).all (fun f_pw4 =>
        (List.range m).all (fun f_pd4 =>
          if hasSoloPrime part hmask f_pw4 f_pd4 0 0 then true
          else checkBBox 20 bprofs n_aff part (fastCandsNoP4 part hmask f_pw4 f_pd4 0 0)))
    else
      hIdxs.all (fun f_pw5 =>
        hIdxs.all (fun f_pd5 =>
          let b1 := (part.zip (List.range m)).map (fun (sm, i) =>
            if ((hmask >>> i) &&& 1) != 1 then fastLightMax (31 - sm)
            else if i != f_pw5 || i != f_pd5 then fastHeavyBox sm (i != f_pw5) (i != f_pd5) true
            else fastHeavyAll4 sm)
          if bprofs.any (profCoversBoxesNoA6 n_aff part b1) then true
          else
            let pw4List := if f_pw5 != f_pd5 && lIdxs.isEmpty then [m] else f_pw5 :: m :: lIdxs
            let pd4List := if f_pw5 != f_pd5 && lIdxs.isEmpty then [m] else f_pd5 :: m :: lIdxs
            pw4List.all (fun f_pw4 =>
              pd4List.all (fun f_pd4 =>
                if hasSoloPrime part hmask f_pw4 f_pd4 f_pw5 f_pd5 then true
                else checkBBox 20 bprofs n_aff part (fastCandsNoP4 part hmask f_pw4 f_pd4 f_pw5 f_pd5)))))

def checkPartFast (part : List ℕ) : Bool :=
  (List.range (1 <<< part.length)).all (checkHmaskFast part)

private theorem allPartitions_sm_bounds_check :
    allPartitions.all (fun part => part.all (fun sm => decide (1 ≤ sm) && decide (sm ≤ 30))) = true := by
  decide +kernel

theorem allPartitions_sm_bounds {part : List ℕ} (hmem : part ∈ allPartitions) :
    ∀ sm ∈ part, 1 ≤ sm ∧ sm ≤ 30 := by
  intro sm hsm
  have h1 := List.all_eq_true.mp allPartitions_sm_bounds_check part hmem
  have h2 := List.all_eq_true.mp h1 sm hsm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2

theorem exists_prof_of_checkHmaskFast (part : List ℕ) (hsm : ∀ sm ∈ part, 1 ≤ sm ∧ sm ≤ 30)
    (hmask : ℕ) (hfast : checkHmaskFast part hmask = true)
    (f_pw4 f_pd4 f_pw5 f_pd5 : ℕ)
    (hfpw : if 2 ≤ pop5 hmask then
      f_pw5 ∈ (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 1) ∧
      f_pw4 ∈ f_pw5 :: part.length :: (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 0)
      else f_pw4 < part.length)
    (hfpd : if 2 ≤ pop5 hmask then
      f_pd5 ∈ (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 1) ∧
      f_pd4 ∈ f_pd5 :: part.length :: (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 0)
      else f_pd4 < part.length)
    (hns : hasSoloPrime part hmask f_pw4 f_pd4 (if 2 ≤ pop5 hmask then f_pw5 else 0)
      (if 2 ≤ pop5 hmask then f_pd5 else 0) = false)
    (xs : List TagBox) (hlen : xs.length = part.length)
    (hmem0 : ∀ i (h1 : i < xs.length) (h2 : i < (nonSoloCandsNoP4 part hmask f_pw4 f_pd4
        (if 2 ≤ pop5 hmask then f_pw5 else 0) (if 2 ≤ pop5 hmask then f_pd5 else 0)).length),
      xs[i]'h1 ∈ (nonSoloCandsNoP4 part hmask f_pw4 f_pd4
        (if 2 ≤ pop5 hmask then f_pw5 else 0) (if 2 ≤ pop5 hmask then f_pd5 else 0))[i]'h2) :
    ∃ pid ∈ soundNonSoloProfs.filter (profAllowedForPart part hmask),
      profClosesConcrete (5 - pop5 (nonaffMask part)) part xs pid = true := by
  let use5 := decide (2 ≤ pop5 hmask)
  let pw5' := if 2 ≤ pop5 hmask then f_pw5 else 0
  let pd5' := if 2 ≤ pop5 hmask then f_pd5 else 0
  have hmem : ∀ i (h1 : i < xs.length) (h2 : i < (fastCandsNoP4 part hmask f_pw4 f_pd4 pw5' pd5').length),
      xs[i]'h1 ∈ (fastCandsNoP4 part hmask f_pw4 f_pd4 pw5' pd5')[i]'h2 := by
    intro i h1 h2
    have heq := fastCandsNoP4_eq hsm hmask f_pw4 f_pd4 pw5' pd5'
    have h2' : i < (nonSoloCandsNoP4 part hmask f_pw4 f_pd4 pw5' pd5').length := by rw [← heq]; exact h2
    simpa only [heq] using hmem0 i h1 h2'
  have hns_i : ∀ i (hi : i < part.length),
      ¬((((hmask >>> i) &&& 1) == 1) = true ∧ (i == f_pw4) = true ∧ (i == f_pd4) = true ∧
        (!use5 || ((i == pw5') && (i == pd5'))) = true ∧ 31 - part[i]'hi ≤ 3) := by
    intro i hi hbad
    have hzip : (part[i]'hi, i) ∈ part.zip (List.range part.length) := by
      have hlenz : i < (part.zip (List.range part.length)).length := by simp [hi]
      have hm := List.getElem_mem hlenz
      simpa [List.getElem_zip, hi] using hm
    have hany : hasSoloPrime part hmask f_pw4 f_pd4 pw5' pd5' = true := by
      unfold hasSoloPrime
      refine List.any_eq_true.mpr ⟨(part[i]'hi, i), hzip, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hbad.1, hbad.2.1⟩, hbad.2.2.1⟩, hbad.2.2.2.1⟩, hbad.2.2.2.2⟩
    rw [hns] at hany; cases hany
  unfold checkHmaskFast at hfast
  dsimp only at hfast
  split at hfast
  · -- FastA closed!
    rename_i hA
    obtain ⟨pid, hpid, hcov⟩ := List.any_eq_true.mp hA
    have hpid' := prunedProfs_sub part hmask hpid
    refine ⟨pid, hpid', profClosesConcrete_of_coversBoxesNoA6 (List.mem_filter.mp hpid').1 (by simp [hlen]) ?_ hcov⟩
    intro i h1 h2
    have hi : i < part.length := by omega
    obtain ⟨hsm1, hsm2⟩ := hsm (part[i]'hi) (List.getElem_mem hi)
    have hx := hmem i h1 (by simp [fastCandsNoP4, hi])
    simp only [fastCandsNoP4, List.getElem_map, List.getElem_zip, List.getElem_range] at hx ⊢
    by_cases hih : ((hmask >>> i) &&& 1) == 1
    · simp only [hih, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      by_cases hu : (decide (2 ≤ pop5 hmask) && (i != pw5' || i != pd5')) = true
      · simp only [hu, ↓reduceIte] at hx
        have hu' := Bool.and_eq_true_iff.mp hu
        have hdisj := Bool.or_eq_true_iff.mp hu'.2
        have hle := le_fastHeavyBox hsm1 hsm2 hx
        have hg := le_fastHeavyGlobal hsm1 hsm2 (pw := i != pw5') (pd := i != pd5') (u5 := true) (use5 := decide (2 ≤ pop5 hmask))
          (fun _ => ⟨hu'.1, hdisj⟩)
          (fun ⟨_, hp1, hp2⟩ => by rcases hdisj with h | h <;> simp_all)
        exact ⟨hle.1.trans hg.1, hle.2.1.trans hg.2.1, hle.2.2.trans hg.2.2⟩
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hx
        have hle := le_fastHeavyBox hsm1 hsm2 hx
        have hg := le_fastHeavyGlobal hsm1 hsm2 (pw := i != f_pw4) (pd := i != f_pd4) (u5 := false) (use5 := decide (2 ≤ pop5 hmask))
          (fun h => by cases h)
          (fun ⟨h3, hp1, hp2⟩ => by
            have hf1 : (i == f_pw4) = true := by simpa [bne] using hp1
            have hf2 : (i == f_pd4) = true := by simpa [bne] using hp2
            have hu' : (!use5 || ((i == pw5') && (i == pd5'))) = true := by
              by_cases h25 : 2 ≤ pop5 hmask
              · have hnot : ¬((i != f_pw5 || i != f_pd5) = true) := fun h => hu (by simpa [pw5', pd5', h25] using h)
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hnot
                simp [use5, pw5', pd5', h25, ← hnot.1, ← hnot.2]
              · simp [use5, h25]
            exact hns_i i hi ⟨hih, hf1, hf2, hu', h3⟩)
        exact ⟨hle.1.trans hg.1, hle.2.1.trans hg.2.1, hle.2.2.trans hg.2.2⟩
    · simp only [hih, Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hx ⊢
      rw [hx]
      exact le_fastLightMax (by omega) (by omega) (i != f_pw4) (i != f_pd4)
  · -- Not FastA: split on `!use5`
    split at hfast
    · rename_i hnu5
      have hlt2 : ¬(2 ≤ pop5 hmask) := by simpa using hnu5
      simp only [hlt2, ↓reduceIte] at hfpw hfpd hns
      have h1 := List.all_eq_true.mp hfast f_pw4 (List.mem_range.mpr hfpw)
      have h2 := List.all_eq_true.mp h1 f_pd4 (List.mem_range.mpr hfpd)
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at h2
      have hmem' : ∀ i (h1 : i < xs.length) (h2 : i < (fastCandsNoP4 part hmask f_pw4 f_pd4 0 0).length),
          xs[i]'h1 ∈ (fastCandsNoP4 part hmask f_pw4 f_pd4 0 0)[i]'h2 := by
        simpa only [pw5', pd5', hlt2, ↓reduceIte] using hmem
      obtain ⟨pid, hpid, hcl⟩ := exists_prof_of_checkBBox 20 _ _ part _ h2 xs (by simp [fastCandsNoP4, hlen]) hmem'
      exact ⟨pid, prunedProfs_sub part hmask hpid, hcl⟩
    · rename_i hu5
      have hge2 : 2 ≤ pop5 hmask := by
        have : ¬(decide (2 ≤ pop5 hmask) = false) := by simpa using hu5
        by_contra h; exact this (decide_eq_false h)
      simp only [hge2, ↓reduceIte] at hfpw hfpd hns
      have h1 := List.all_eq_true.mp hfast f_pw5 hfpw.1
      have h2 := List.all_eq_true.mp h1 f_pd5 hfpd.1
      split at h2
      · -- FastB1 closed!
        rename_i hB1
        obtain ⟨pid, hpid, hcov⟩ := List.any_eq_true.mp hB1
        have hpid' := prunedProfs_sub part hmask hpid
        refine ⟨pid, hpid', profClosesConcrete_of_coversBoxesNoA6 (List.mem_filter.mp hpid').1 (by simp [hlen]) ?_ hcov⟩
        intro i h1i h2i
        have hi : i < part.length := by omega
        obtain ⟨hsm1, hsm2⟩ := hsm (part[i]'hi) (List.getElem_mem hi)
        have hx := hmem i h1i (by simp [fastCandsNoP4, hi])
        simp only [fastCandsNoP4, pw5', pd5', hge2, ↓reduceIte, List.getElem_map, List.getElem_zip, List.getElem_range] at hx ⊢
        by_cases hih : ((hmask >>> i) &&& 1) == 1
        · have hih' : (((hmask >>> i) &&& 1) != 1) = false := by rw [bne, hih]; rfl
          simp only [hih, hih', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          have hu2 : decide (2 ≤ pop5 hmask) = true := decide_eq_true hge2
          by_cases hne5 : (i != f_pw5 || i != f_pd5) = true
          · simp only [hu2, hne5, Bool.and_self, ↓reduceIte] at hx ⊢
            exact le_fastHeavyBox hsm1 hsm2 hx
          · simp only [hu2, hne5, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hx ⊢
            have hle := le_fastHeavyBox hsm1 hsm2 hx
            have h4 := le_fastHeavyAll4 hsm1 hsm2 (pw := i != f_pw4) (pd := i != f_pd4)
              (fun ⟨h3, hp1, hp2⟩ => by
                have hf1 : (i == f_pw4) = true := by simpa [bne] using hp1
                have hf2 : (i == f_pd4) = true := by simpa [bne] using hp2
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hne5
                have hu' : (!use5 || ((i == pw5') && (i == pd5'))) = true := by
                  simp [use5, pw5', pd5', hge2, ← hne5.1, ← hne5.2]
                exact hns_i i hi ⟨hih, hf1, hf2, hu', h3⟩)
            exact ⟨hle.1.trans h4.1, hle.2.1.trans h4.2.1, hle.2.2.trans h4.2.2⟩
        · have hih' : (((hmask >>> i) &&& 1) != 1) = true := by rw [bne, Bool.eq_false_iff.mpr hih]; rfl
          simp only [hih, hih', Bool.not_false, ↓reduceIte, List.mem_singleton] at hx ⊢
          rw [hx]
          exact le_fastLightMax (by omega) (by omega) (i != f_pw4) (i != f_pd4)
      · -- Fallback checkBBox!
        have hmem2 : ∀ i (h1 : i < xs.length) (h2 : i < (fastCandsNoP4 part hmask f_pw4 f_pd4 f_pw5 f_pd5).length),
            xs[i]'h1 ∈ (fastCandsNoP4 part hmask f_pw4 f_pd4 f_pw5 f_pd5)[i]'h2 := by
          simpa only [pw5', pd5', hge2, ↓reduceIte] using hmem
        by_cases hskip : (f_pw5 != f_pd5 && ((List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 0)).isEmpty) = true
        · simp only [hskip, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true] at h2
          simp only [Bool.and_eq_true, bne_iff_ne] at hskip
          have hEmpty : (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 0) = [] := by
            cases hL : (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 0)
            · rfl
            · rw [hL] at hskip; simp at hskip
          have hnsM : hasSoloPrime part hmask part.length part.length f_pw5 f_pd5 = false := by
            unfold hasSoloPrime
            rw [List.any_eq_false]
            intro ⟨sm, i⟩ hzi
            obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hzi
            simp only [List.length_zip, List.length_range, min_self, List.getElem_zip, List.getElem_range] at hj heq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            have : (j == part.length) = false := beq_false_of_ne (by omega)
            simp [this]
          simp only [hnsM, Bool.false_eq_true, ↓reduceIte] at h2
          have heqC' : fastCandsNoP4 part hmask f_pw4 f_pd4 f_pw5 f_pd5 =
              fastCandsNoP4 part hmask part.length part.length f_pw5 f_pd5 := by
            unfold fastCandsNoP4
            apply List.map_congr_left
            intro ⟨sm, i⟩ hzi
            obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hzi
            simp only [List.length_zip, List.length_range, min_self, List.getElem_zip, List.getElem_range] at hj heq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            have hih : (((hmask >>> j) &&& 1) == 1) = true := by
              by_contra hno
              have hbit : ((hmask >>> j) &&& 1) = 0 := by
                have hle1 : ((hmask >>> j) &&& 1) ≤ 1 := Nat.and_le_right
                have hne1 : ((hmask >>> j) &&& 1) ≠ 1 := fun h => hno (beq_iff_eq.mpr h)
                omega
              have hmemL : j ∈ (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 0) :=
                List.mem_filter.mpr ⟨List.mem_range.mpr hj, beq_iff_eq.mpr hbit⟩
              rw [hEmpty] at hmemL; cases hmemL
            have hne5 : (j != f_pw5 || j != f_pd5) = true := by
              by_contra hno
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hno
              exact hskip.1 (hno.1.symm.trans hno.2)
            simp only [hih, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true hge2, hne5, Bool.and_self]
          have hmem' : ∀ i (h1 : i < xs.length) (h2 : i < (fastCandsNoP4 part hmask part.length part.length f_pw5 f_pd5).length),
              xs[i]'h1 ∈ (fastCandsNoP4 part hmask part.length part.length f_pw5 f_pd5)[i]'h2 := by
            rw [← heqC']; exact hmem2
          obtain ⟨pid, hpid, hcl⟩ := exists_prof_of_checkBBox 20 _ _ part _ h2 xs (by simp [fastCandsNoP4, hlen]) hmem'
          exact ⟨pid, prunedProfs_sub part hmask hpid, hcl⟩
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h2
          have h3 := List.all_eq_true.mp h2 f_pw4 hfpw.2
          have h4 := List.all_eq_true.mp h3 f_pd4 hfpd.2
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at h4
          obtain ⟨pid, hpid, hcl⟩ := exists_prof_of_checkBBox 20 _ _ part _ h4 xs (by simp [fastCandsNoP4, hlen]) hmem2
          exact ⟨pid, prunedProfs_sub part hmask hpid, hcl⟩

theorem exists_prof_of_checkPartFast (part : List ℕ) (hsm : ∀ sm ∈ part, 1 ≤ sm ∧ sm ≤ 30)
    (hfast : checkPartFast part = true)
    (hmask : ℕ) (hhm : hmask < 1 <<< part.length)
    (f_pw4 f_pd4 f_pw5 f_pd5 : ℕ)
    (hfpw : if 2 ≤ pop5 hmask then
      f_pw5 ∈ (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 1) ∧
      f_pw4 ∈ f_pw5 :: part.length :: (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 0)
      else f_pw4 < part.length)
    (hfpd : if 2 ≤ pop5 hmask then
      f_pd5 ∈ (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 1) ∧
      f_pd4 ∈ f_pd5 :: part.length :: (List.range part.length).filter (fun i => ((hmask >>> i) &&& 1) == 0)
      else f_pd4 < part.length)
    (hns : hasSoloPrime part hmask f_pw4 f_pd4 (if 2 ≤ pop5 hmask then f_pw5 else 0)
      (if 2 ≤ pop5 hmask then f_pd5 else 0) = false)
    (xs : List TagBox) (hlen : xs.length = part.length)
    (hmem : ∀ i (h1 : i < xs.length) (h2 : i < (nonSoloCandsNoP4 part hmask f_pw4 f_pd4
        (if 2 ≤ pop5 hmask then f_pw5 else 0) (if 2 ≤ pop5 hmask then f_pd5 else 0)).length),
      xs[i]'h1 ∈ (nonSoloCandsNoP4 part hmask f_pw4 f_pd4
        (if 2 ≤ pop5 hmask then f_pw5 else 0) (if 2 ≤ pop5 hmask then f_pd5 else 0))[i]'h2) :
    ∃ pid ∈ soundNonSoloProfs.filter (profAllowedForPart part hmask),
      profClosesConcrete (5 - pop5 (nonaffMask part)) part xs pid = true :=
  exists_prof_of_checkHmaskFast part hsm hmask (List.all_eq_true.mp hfast hmask (List.mem_range.mpr hhm))
    f_pw4 f_pd4 f_pw5 f_pd5 hfpw hfpd hns xs hlen hmem

end Koala6971.Band2295.CaseI2Fast
