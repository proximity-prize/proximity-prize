import ProximityPrize.SubmissionLower.Band74M_RescueDataB

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6974.Band74M.RescueTables

/-!
# Fast Kernel-Replay Case I-2 Engine (`Band74M_CaseI2Fast`)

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
  Nat.ble (Nat.add (Nat.add pf (Nat.mul (Nat.sub boc oC) pd)) (Nat.mul (Nat.sub bsc sC) pw)) bf

def feeG950F_t0 (pw : ℕ) : ℕ :=
  (bif Nat.ble pw 7200 then (bif Nat.ble pw 6200 then (bif Nat.ble pw 5700 then (bif Nat.ble pw 5450 then (bif Nat.ble pw 5200 then 179910308691512930 else 178765813954793180) else 177621319218073430) else (bif Nat.ble pw 5950 then 176476824481353680 else 175332329744633930)) else (bif Nat.ble pw 6700 then (bif Nat.ble pw 6450 then 174187835007914180 else 173043340271194430) else (bif Nat.ble pw 6950 then 171898845534474680 else 170754350797754930))) else (bif Nat.ble pw 8450 then (bif Nat.ble pw 7700 then (bif Nat.ble pw 7450 then 168785667863442566 else 165180207196607816) else (bif Nat.ble pw 8200 then 164790817444589663 else 163497220199502151)) else (bif Nat.ble pw 8950 then (bif Nat.ble pw 8700 then 160163424602874901 else 156829629006247651) else (bif Nat.ble pw 9200 then 153495833409620401 else 150162037812993151))))

def feeG950F_t1 (pw : ℕ) : ℕ :=
  (bif Nat.ble pw 6950 then (bif Nat.ble pw 5950 then (bif Nat.ble pw 5450 then (bif Nat.ble pw 5200 then 179941392682770930 else 178794288991092430) else (bif Nat.ble pw 5700 then 177647185299413930 else 176500081607735430)) else (bif Nat.ble pw 6450 then (bif Nat.ble pw 6200 then 175352977916056930 else 174205874224378430) else (bif Nat.ble pw 6700 then 173058770532699930 else 171911666841021430))) else (bif Nat.ble pw 8200 then (bif Nat.ble pw 7450 then (bif Nat.ble pw 7200 then 170764563149342930 else 168738860472891816) else (bif Nat.ble pw 7700 then 165130790851098316 else 164741119331944618)) else (bif Nat.ble pw 8700 then (bif Nat.ble pw 8450 then 163438910110936401 else 160102505559350401) else (bif Nat.ble pw 8950 then 156766101007764401 else 153429696456178401))))

def feeG950F_t2 (pw : ℕ) : ℕ :=
  (bif Nat.ble pw 7200 then (bif Nat.ble pw 6450 then (bif Nat.ble pw 5950 then (bif Nat.ble pw 5700 then 177732450728260930 else 176583578750759930) else (bif Nat.ble pw 6200 then 175434706773258930 else 174285834795757930)) else (bif Nat.ble pw 6950 then (bif Nat.ble pw 6700 then 173136962818256930 else 171988090840755930) else 170839218863254930)) else (bif Nat.ble pw 8200 then (bif Nat.ble pw 7700 then (bif Nat.ble pw 7450 then 168731689155661316 else 165121851248045316) else 164731988754022788) else (bif Nat.ble pw 8700 then (bif Nat.ble pw 8450 then 163423095871095901 else 160084923033687401) else 156746750196278901)))

def feeG950F_t3 (pw : ℕ) : ℕ :=
  (bif Nat.ble pw 7450 then (bif Nat.ble pw 6700 then (bif Nat.ble pw 6450 then (bif Nat.ble pw 6200 then 175501743048344930 else 174351437647226430) else 173201132246107930) else (bif Nat.ble pw 7200 then (bif Nat.ble pw 6950 then 172050826844989430 else 170900521443870930) else 168726160259899816)) else (bif Nat.ble pw 8450 then (bif Nat.ble pw 8200 then (bif Nat.ble pw 7700 then 165114888928666316 else 164724871624893098) else 163410550966104401) else (bif Nat.ble pw 8700 then 160070944705078401 else 156731338444052401)))


def fastFits2 (pc dc wc oC sC fP eP vP : ℕ) : Bool :=
  let pd := Nat.add dc eP
  let pw := Nat.add wc vP
  let pf := Nat.add (Nat.add (Nat.add pc fP) (Nat.mul oC eP)) (Nat.mul sC vP)
  let ok302 :=
    bif Nat.ble pd 302 then
      (Nat.ble pw 5200 && chkBF pf pd pw oC sC 179910308693135522 48884371420000 1511580038635) ||
      (Nat.ble pw 5200 && chkBF pf pd pw oC sC 179941392684393522 49951249600000 1501144218800) ||
      (Nat.ble pw 5200 && chkBF pf pd pw oC sC 180030194684885522 51521028920000 1494071075510) ||
      (Nat.ble pw 5600 && chkBF pf pd pw oC sC 178262476012651922 52803343680000 1488337381040)
    else false
  let ok950 :=
    bif Nat.ble pd 950 then
      (Nat.ble pw 9450 && chkBF pf pd pw oC sC (feeG950F_t0 pw) 48884371420000 1511580038635) ||
      (Nat.ble pw 9200 && chkBF pf pd pw oC sC (feeG950F_t1 pw) 49951249600000 1501144218800) ||
      (Nat.ble pw 8950 && chkBF pf pd pw oC sC (feeG950F_t2 pw) 51521028920000 1494071075510) ||
      (Nat.ble pw 8950 && chkBF pf pd pw oC sC (feeG950F_t3 pw) 52803343680000 1488337381040)
    else false
  ok302 || ok950

private theorem checkBook_302_0 (pc dc wc oC sC fP eP vP : ℕ)
    (hd : Nat.ble (dc + eP) 302 = true) :
    (Nat.ble (wc + vP) 5200 && chkBF (pc + fP + oC * eP + sC * vP) (dc + eP) (wc + vP) oC sC 179910308693135522 48884371420000 1511580038635) =
    RescueSpecs.checkBook pc dc wc oC sC .z302_t0_5200 fP eP vP := by
  unfold chkBF RescueSpecs.checkBook RescueSpecs.bookParams
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, hd, Bool.true_and]

private theorem checkBook_302_1 (pc dc wc oC sC fP eP vP : ℕ)
    (hd : Nat.ble (dc + eP) 302 = true) :
    (Nat.ble (wc + vP) 5200 && chkBF (pc + fP + oC * eP + sC * vP) (dc + eP) (wc + vP) oC sC 179941392684393522 49951249600000 1501144218800) =
    RescueSpecs.checkBook pc dc wc oC sC .z302_t1_5200 fP eP vP := by
  unfold chkBF RescueSpecs.checkBook RescueSpecs.bookParams
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, hd, Bool.true_and]

private theorem checkBook_302_2 (pc dc wc oC sC fP eP vP : ℕ)
    (hd : Nat.ble (dc + eP) 302 = true) :
    (Nat.ble (wc + vP) 5200 && chkBF (pc + fP + oC * eP + sC * vP) (dc + eP) (wc + vP) oC sC 180030194684885522 51521028920000 1494071075510) =
    RescueSpecs.checkBook pc dc wc oC sC .z302_t2_5200 fP eP vP := by
  unfold chkBF RescueSpecs.checkBook RescueSpecs.bookParams
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, hd, Bool.true_and]

private theorem checkBook_302_3 (pc dc wc oC sC fP eP vP : ℕ)
    (hd : Nat.ble (dc + eP) 302 = true) :
    (Nat.ble (wc + vP) 5600 && chkBF (pc + fP + oC * eP + sC * vP) (dc + eP) (wc + vP) oC sC 178262476012651922 52803343680000 1488337381040) =
    RescueSpecs.checkBook pc dc wc oC sC .z302_t3_5600 fP eP vP := by
  unfold chkBF RescueSpecs.checkBook RescueSpecs.bookParams
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, hd, Bool.true_and]

private theorem checkBook_pickG950_t0 (pc dc wc oC sC fP eP vP : ℕ)
    (hd : Nat.ble (dc + eP) 950 = true) (hw : Nat.ble (wc + vP) 9450 = true) :
    chkBF (pc + fP + oC * eP + sC * vP)
      (dc + eP) (wc + vP) oC sC (feeG950F_t0 (wc + vP)) 48884371420000 1511580038635 =
    RescueSpecs.checkBook pc dc wc oC sC (pickG950_t0 (wc + vP)) fP eP vP := by
  have hw' : wc + vP ≤ 9450 := Nat.le_of_ble_eq_true hw
  unfold feeG950F_t0 pickG950_t0
  simp only [Bool.cond_eq_ite]
  split_ifs <;> (
    unfold chkBF RescueSpecs.checkBook RescueSpecs.bookParams
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, hd, Bool.true_and]
    have hble : Nat.ble (wc + vP) _ = true := Nat.ble_eq_true_of_le (by
      all_goals (try have := Nat.le_of_ble_eq_true ‹_›); omega)
    simp only [hble, Bool.true_and])

private theorem checkBook_pickG950_t1 (pc dc wc oC sC fP eP vP : ℕ)
    (hd : Nat.ble (dc + eP) 950 = true) (hw : Nat.ble (wc + vP) 9200 = true) :
    chkBF (pc + fP + oC * eP + sC * vP)
      (dc + eP) (wc + vP) oC sC (feeG950F_t1 (wc + vP)) 49951249600000 1501144218800 =
    RescueSpecs.checkBook pc dc wc oC sC (pickG950_t1 (wc + vP)) fP eP vP := by
  have hw' : wc + vP ≤ 9200 := Nat.le_of_ble_eq_true hw
  unfold feeG950F_t1 pickG950_t1
  simp only [Bool.cond_eq_ite]
  split_ifs <;> (
    unfold chkBF RescueSpecs.checkBook RescueSpecs.bookParams
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, hd, Bool.true_and]
    have hble : Nat.ble (wc + vP) _ = true := Nat.ble_eq_true_of_le (by
      all_goals (try have := Nat.le_of_ble_eq_true ‹_›); omega)
    simp only [hble, Bool.true_and])

private theorem checkBook_pickG950_t2 (pc dc wc oC sC fP eP vP : ℕ)
    (hd : Nat.ble (dc + eP) 950 = true) (hw : Nat.ble (wc + vP) 8950 = true) :
    chkBF (pc + fP + oC * eP + sC * vP)
      (dc + eP) (wc + vP) oC sC (feeG950F_t2 (wc + vP)) 51521028920000 1494071075510 =
    RescueSpecs.checkBook pc dc wc oC sC (pickG950_t2 (wc + vP)) fP eP vP := by
  have hw' : wc + vP ≤ 8950 := Nat.le_of_ble_eq_true hw
  unfold feeG950F_t2 pickG950_t2
  simp only [Bool.cond_eq_ite]
  split_ifs <;> (
    unfold chkBF RescueSpecs.checkBook RescueSpecs.bookParams
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, hd, Bool.true_and]
    have hble : Nat.ble (wc + vP) _ = true := Nat.ble_eq_true_of_le (by
      all_goals (try have := Nat.le_of_ble_eq_true ‹_›); omega)
    simp only [hble, Bool.true_and])

private theorem checkBook_pickG950_t3 (pc dc wc oC sC fP eP vP : ℕ)
    (hd : Nat.ble (dc + eP) 950 = true) (hw : Nat.ble (wc + vP) 8950 = true) :
    chkBF (pc + fP + oC * eP + sC * vP)
      (dc + eP) (wc + vP) oC sC (feeG950F_t3 (wc + vP)) 52803343680000 1488337381040 =
    RescueSpecs.checkBook pc dc wc oC sC (pickG950_t3 (wc + vP)) fP eP vP := by
  have hw' : wc + vP ≤ 8950 := Nat.le_of_ble_eq_true hw
  unfold feeG950F_t3 pickG950_t3
  simp only [Bool.cond_eq_ite]
  split_ifs <;> (
    unfold chkBF RescueSpecs.checkBook RescueSpecs.bookParams
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, hd, Bool.true_and]
    have hble : Nat.ble (wc + vP) _ = true := Nat.ble_eq_true_of_le (by
      all_goals (try have := Nat.le_of_ble_eq_true ‹_›); omega)
    simp only [hble, Bool.true_and])


theorem fastFits2_eq (pc dc wc oC sC fP eP vP : ℕ) :
    fastFits2 pc dc wc oC sC fP eP vP = fastFitsAnyBook pc dc wc oC sC fP eP vP := by
  unfold fastFits2 fastFitsAnyBook
  dsimp only
  simp only [Nat.add_eq, Nat.mul_eq]
  congr 1
  · cases hd : Nat.ble (dc + eP) 302 with
    | false => rfl
    | true =>
      simp only [Bool.cond_true, ↓reduceIte]
      rw [checkBook_302_0 pc dc wc oC sC fP eP vP hd, checkBook_302_1 pc dc wc oC sC fP eP vP hd, checkBook_302_2 pc dc wc oC sC fP eP vP hd, checkBook_302_3 pc dc wc oC sC fP eP vP hd]
  · cases hd : Nat.ble (dc + eP) 950 with
    | false => rfl
    | true =>
      simp only [Bool.cond_true, ↓reduceIte]
      have h9_0 : (Nat.ble (wc + vP) 9450 && chkBF (pc + fP + oC * eP + sC * vP) (dc + eP) (wc + vP) oC sC (feeG950F_t0 (wc + vP)) 48884371420000 1511580038635) =
          (Nat.ble (wc + vP) 9450 && RescueSpecs.checkBook pc dc wc oC sC (pickG950_t0 (wc + vP)) fP eP vP) := by
        cases hw : Nat.ble (wc + vP) 9450 with
        | false => rfl
        | true => simpa using checkBook_pickG950_t0 pc dc wc oC sC fP eP vP hd hw
      have h9_1 : (Nat.ble (wc + vP) 9200 && chkBF (pc + fP + oC * eP + sC * vP) (dc + eP) (wc + vP) oC sC (feeG950F_t1 (wc + vP)) 49951249600000 1501144218800) =
          (Nat.ble (wc + vP) 9200 && RescueSpecs.checkBook pc dc wc oC sC (pickG950_t1 (wc + vP)) fP eP vP) := by
        cases hw : Nat.ble (wc + vP) 9200 with
        | false => rfl
        | true => simpa using checkBook_pickG950_t1 pc dc wc oC sC fP eP vP hd hw
      have h9_2 : (Nat.ble (wc + vP) 8950 && chkBF (pc + fP + oC * eP + sC * vP) (dc + eP) (wc + vP) oC sC (feeG950F_t2 (wc + vP)) 51521028920000 1494071075510) =
          (Nat.ble (wc + vP) 8950 && RescueSpecs.checkBook pc dc wc oC sC (pickG950_t2 (wc + vP)) fP eP vP) := by
        cases hw : Nat.ble (wc + vP) 8950 with
        | false => rfl
        | true => simpa using checkBook_pickG950_t2 pc dc wc oC sC fP eP vP hd hw
      have h9_3 : (Nat.ble (wc + vP) 8950 && chkBF (pc + fP + oC * eP + sC * vP) (dc + eP) (wc + vP) oC sC (feeG950F_t3 (wc + vP)) 52803343680000 1488337381040) =
          (Nat.ble (wc + vP) 8950 && RescueSpecs.checkBook pc dc wc oC sC (pickG950_t3 (wc + vP)) fP eP vP) := by
        cases hw : Nat.ble (wc + vP) 8950 with
        | false => rfl
        | true => simpa using checkBook_pickG950_t3 pc dc wc oC sC fP eP vP hd hw
      rw [h9_0, h9_1, h9_2, h9_3]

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

end Koala6974.Band74M.RescueTables

end Band74M
