import ProximityPrize.SubmissionLower.Band2283_CaseI2Fast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6972.Band2283.RescueTables

/-!
# Witness-Guided Kernel Replay Certificates for Case I-2 (`Band2283_CaseI2Cert`)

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

def checkPartI2CertRange (part : List ℕ) (hLo hHi : ℕ) (certs : List I2Cert) : Bool :=
  let m := part.length
  let naSlots := nonaffMask part
  let hms := (List.range (hHi - hLo)).map (· + hLo)
  let dms := List.range (1 <<< m)
  let w4fs := List.range m
  (checkHmaskCertGo part naSlots dms w4fs w4fs hms certs).isSome

def checkPartI2Cert (part : List ℕ) (certs : List I2Cert) : Bool :=
  checkPartI2CertRange part 0 (1 <<< part.length) certs

def checkPartI2CertRangeD (part : List ℕ) (hmask dLo dHi : ℕ) (certs : List I2Cert) : Bool :=
  let m := part.length
  let naSlots := nonaffMask part
  let hvSlots := slotsMaskOf part hmask
  let dms := (List.range (dHi - dLo)).map (· + dLo)
  let w4fs := List.range m
  (checkDmaskCertGo part naSlots hmask hvSlots w4fs w4fs dms certs).isSome

def checkPartI2CertRangeDW (part : List ℕ) (hmask dmask wLo wHi : ℕ) (certs : List I2Cert) : Bool :=
  let m := part.length
  let naSlots := nonaffMask part
  let hvSlots := slotsMaskOf part hmask
  let dpSlots := slotsMaskOf part dmask
  let bprofs := (prunedProfs naSlots hvSlots dpSlots).map (mkFastProf naSlots)
  let ws := (List.range (wHi - wLo)).map (· + wLo)
  let d4fs := List.range m
  (checkW4fCertGo part bprofs hmask dmask d4fs ws certs).isSome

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

end Koala6972.Band2283.RescueTables
