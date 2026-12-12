import ProximityPrize.SubmissionLower.Band2351_CaseI2Fast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.RescueTables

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

/-- Keep the cursor aligned with the stored partition witnesses. A combo
that becomes cheap only after repricing must still consume its witness.
The actual box check is required independently. -/
private def pacedProfiles (part : List ℕ) (ps : List FastProf) : List FastProf :=
  ps.map fun fp =>
    let n := (part.filter fun sm => !(Nat.beq (Nat.land sm (Nat.sub 31 fp.km)) 0)).length
    {fp with pc := Nat.add fp.pc (Nat.sub 1000000000000000 (Nat.mul 80000000000000 (Nat.add n (Nat.div fp.affFee 3706453212357114))))}

def checkOneComboI2Cert (part : List ℕ) (bprofs : List FastProf)
    (hmask dmask w4f d4f : ℕ) (certs : List I2Cert) : Option (List I2Cert) :=
  let setsE := partSetsExp part hmask dmask w4f d4f
  if !(setsE.all (fun s => !s.isEmpty)) then none
  else if checkBBoxFast 3 bprofs part (mkCompactSets part hmask dmask w4f d4f) &&
      checkBBoxFast 3 (pacedProfiles part bprofs) part (mkCompactSets part hmask dmask w4f d4f) then some certs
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
  else bif checkBBoxGoF 3 bprofs part (cacheCompSets w4f d4f 0 cache) (cacheCompSums w4f d4f 0 cache) &&
      checkBBoxGoF 3 (pacedProfiles part bprofs) part (cacheCompSets w4f d4f 0 cache) (cacheCompSums w4f d4f 0 cache) then some certs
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
    · simp only [Bool.eq_false_iff.mpr hbb, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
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
    checkBBoxGoF_eq 3 (pacedProfiles part bprofs) part _ _ (cacheCompSums_eq' part hmask dmask w4f d4f),
    cacheFastSets_eq]
  cases ((partSetsExp part hmask dmask w4f d4f).all (fun s => !s.isEmpty)) with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
    cases (checkBBoxFast 3 bprofs part (mkCompactSets part hmask dmask w4f d4f) &&
        checkBBoxFast 3 (pacedProfiles part bprofs) part (mkCompactSets part hmask dmask w4f d4f)) with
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
