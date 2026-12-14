import ProximityPrize.SubmissionLower.W88Band2581_WideProfile
import ProximityPrize.SubmissionLower.W88Band2581_RescueSpecs
import ProximityPrize.SubmissionLower.Band2581_PairBanks
import ProximityPrize.SubmissionLower.Order2_6978Upper

namespace Middle88

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-!
# Complete 1-Book / 1-Profile / 100%-Early Closure on `[2666, 2821]` (`Band2581_NearModel`)

Closes ALL heights `2666 ≤ M.overhead ≤ 2821` (`A = 179,662`, `H = 33,911`) using:
- 1 single profile (`Band2581_WideProfile.p0_raw`, `prefixCap = 76.17 Q, degCap = 260, widCap = 2950`)
- 1 single merge book (`Band2581_Books.count_b2950`, `fee = 215.0 Q`, `1` `OrdSource`)
- 100% pure Early single-prime rescue (`Order2_6978Upper`, `Band2581_LowWeight`, 7 solo ladders,
  and 1-segment pair banks `W4`/`D4`), verified via pure-`Nat` `QPos` `mkEarlyHalf`!
-/

namespace Koala6978.Band2581.NearModel
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 _root_.Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL poleProduct)
open K1_14_2 (UsesSeed toJet eval_toJet)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open PrefixRows (Common)
open Koala6978.Band2581.Helper5 (helperBank helperReserve helperCutoff helper_common_caps helper_not_two)
open Koala6978.Band2581.HelperForbid (forbidCutoff seed_lt_forbidCutoff)
open Koala6978.Band2581.PairBanks (reqW4 reqD4 avoiding_W4 avoiding_D4)
open Koala6978.Band2581.Wide (affineFee affine_roots)
open Koala6978.Band2581.WideShrink (Rows HelperSlot free_rows_with_contact)
open Koala6978.Band2581.WideProfile (p0_raw p0_raw_valid)
open Koala6978.Band2581.RescueCore (row_of_helper)
open Koala6978.Band2581.RescueSrc
open Koala6978.Band2581.RescueSpecs (mkEarlyHalf earlyHalfOk earlyHalfFastOk earlyHalfFastOk_spec count_of_b2950)
open Koala6978.Band2581.LowWeight (lowFee lowThresh low_count)
open Koala6978.Order2Upper (seedCap seed_zero_card_le_30)
open scoped Classical BigOperators

/-! ### 1. Computable Stage Builders, Box Caps & Partition Verification -/

def smaxMask (smask a : ℕ) : ℕ :=
  let c (k : Fin 5) : ℕ := if (smask &&& (1 <<< k.val)) != 0 then forbidCutoff k a - 1 else 99
  min (c 0) (min (c 1) (min (c 2) (min (c 3) (c 4))))

def boxCap : ℕ → ℕ → ℕ
  |  1, 0 => 26709679476666799 |  1, 1 => 21593808584838096 |  1, 2 => 22313221410272311 |  1, 3 => 20336350753567228
  |  2, 0 => 26668609036840255 |  2, 1 => 21552736944360464 |  2, 2 => 22272147853074679 |  2, 3 => 20295277196369597
  |  3, 0 => 26893294997850673 |  3, 1 => 21777426530525422 |  3, 2 => 22496843256279637 |  3, 3 => 20519972599574554
  |  4, 0 => 28252834372236753 |  4, 1 => 22714553408403756 |  4, 2 => 23511413964603934 |  4, 3 => 21359470280052878
  |  5, 0 => 26730797639253624 |  5, 1 => 21614926747424921 |  5, 2 => 22334339572859136 |  5, 3 => 20357468916154053
  |  6, 0 => 26773358544879179 |  6, 1 => 21657486452399388 |  6, 2 => 22376897361113603 |  6, 3 => 20400026704408520
  |  7, 0 => 27992337230210718 |  7, 1 => 22875113933543537 |  7, 2 => 23594544568817752 |  7, 3 => 21617673912112669
  |  8, 0 => 28267426122602162 |  8, 1 => 22729145158769165 |  8, 2 => 23526005714969343 |  8, 3 => 21374062030418287
  |  9, 0 => 26747151236383996 |  9, 1 => 21631280344555293 |  9, 2 => 22350693169989508 |  9, 3 => 20373822513284425
  | 10, 0 => 26706080796557452 | 10, 1 => 21590208704077661 | 10, 2 => 22309619612791876 | 10, 3 => 20332748956086793
  | 11, 0 => 26928849700714538 | 11, 1 => 21812981233389287 | 11, 2 => 22532397959143502 | 11, 3 => 20555527302438419
  | 12, 0 => 28371156275844899 | 12, 1 => 22832875312011902 | 12, 2 => 23629735868212080 | 12, 3 => 21477792183661024
  | 13, 0 => 26844707266875567 | 13, 1 => 21728836375046864 | 13, 2 => 22448249200481079 | 13, 3 => 20471378543775996
  | 14, 0 => 27155288792097487 | 14, 1 => 22039416699617696 | 14, 2 => 22758827608331911 | 14, 3 => 20781956951626829
  | 15, 0 => 34736335200270071 | 15, 1 => 29590195438594517 | 15, 2 => 30309665903188731 | 15, 3 => 28332795246483649
  | 16, 0 => 37192723195254610 | 16, 1 => 24031943712274735 | 16, 2 => 29710641485215113 | 16, 3 => 22575125720470062
  | 17, 0 => 33207022657242246 | 17, 1 => 21716942213203127 | 17, 2 => 26757211096991994 | 17, 3 => 20459484381932259
  | 18, 0 => 33165952326344179 | 18, 1 => 21675870572725495 | 18, 2 => 26716137539794363 | 18, 3 => 20418410824734628
  | 19, 0 => 33393892690575379 | 19, 1 => 21900560158890453 | 19, 2 => 26940832942999320 | 19, 3 => 20643106227939585
  | 20, 0 => 35178763488343025 | 20, 1 => 22841979416477927 | 20, 2 => 28221972497306386 | 20, 3 => 21486896288127049
  | 21, 0 => 33228140819829071 | 21, 1 => 21738060375789952 | 21, 2 => 26778329259578819 | 21, 3 => 20480602544519084
  | 22, 0 => 33270701834383102 | 22, 1 => 21780620080764419 | 22, 2 => 26820887047833286 | 22, 3 => 20523160332773551
  | 23, 0 => 34503953518578290 | 23, 1 => 22997923368306326 | 23, 2 => 28038210061935193 | 23, 3 => 21740483346875458
  | 24, 0 => 55759502446161201 | 24, 1 => 23238998474387253 | 24, 2 => 33722652939907733 | 24, 3 => 21883915346036374
  | 25, 0 => 52633913520052291 | 25, 1 => 22123951126515727 | 25, 2 => 32301090397236134 | 25, 3 => 20866493295244860
  | 26, 0 => 52590003101979277 | 26, 1 => 22082879486038096 | 26, 2 => 32260016840038502 | 26, 3 => 20825419738047228
  | 27, 0 => 52821206783790923 | 27, 1 => 22305652015349722 | 27, 2 => 32482795186390128 | 27, 3 => 21048198084398854
  | 28, 0 => 86186233621315849 | 28, 1 => 24122898225272286 | 28, 2 => 35592730872752766 | 28, 3 => 22767815096921408
  | 29, 0 => 81876105523306617 | 29, 1 => 22975392027880391 | 29, 2 => 34113278007848416 | 29, 3 => 21717934196609523
  | 30, 0 => 86012199782380074 | 30, 1 => 25931881703857482 | 30, 2 => 40448196061292174 | 30, 3 => 24674421955866615
  | 31, 0 => 86012199782380074 | 31, 1 => 86012199782380074 | 31, 2 => 86012199782380074 | 31, 3 => 86012199782380074
  | _, _ => 0

def helperPairStages (amask pm : ℕ) : List (P1_7.Bank × ℕ) :=
  let hs := ([(0 : Fin 5), 1, 2, 3, 4].filter (fun k => (amask &&& (1 <<< k.val)) != 0)).map
    (fun k => (helperBank k, helperReserve k))
  let hs0 := match hs with
    | [] => []
    | (b, r) :: rest => if r == 0 then (b, r) :: rest else (b, 0) :: (b, r) :: rest
  let w4 := if pm == 1 || pm == 3 then [(reqW4.bank, reqW4.reserve)] else []
  let d4 := if pm == 2 || pm == 3 then [(reqD4.bank, reqD4.reserve)] else []
  hs0 ++ w4 ++ d4

def soloStages (a s : ℕ) : List (P1_7.Bank × ℕ) :=
  if a == 2 then stages_a2_31
  else if a == 3 then
    if 18 ≤ s then stages_a3_18 else if 10 ≤ s then stages_a3_10 else stages_a3_1
  else if a == 4 then
    if 10 ≤ s then stages_a4_10 else stages_a4_1
  else stages_a5_1

/-- Check that for `(smask, pm, a, s)`, EITHER the helper+pair EarlySpec fits `boxCap smask pm`,
OR the solo/Order2/LowWeight bound fits `boxCap smask pm`! -/
def checkOneAS (smask pm a s : ℕ) : Bool :=
  let cap := boxCap smask pm
  match (a == 2 && Nat.ble s 30 && Nat.ble (seedCap s) cap) with
  | true => true
  | false =>
    let hp := helperPairStages (31 ^^^ smask) pm
    match Nat.ble 2 hp.length with
    | true =>
      match earlyHalfFastOk hp a s cap with
      | true => true
      | false =>
        if a == 2 && Nat.ble s 30 then Nat.ble (seedCap s) cap
        else if a == 2 then Nat.ble lowFee cap && earlyHalfFastOk (soloStages 2 s) 2 s cap
        else earlyHalfFastOk (soloStages a s) a s cap
    | false =>
      if a == 2 && Nat.ble s 30 then Nat.ble (seedCap s) cap
      else if a == 2 then Nat.ble lowFee cap && earlyHalfFastOk (soloStages 2 s) 2 s cap
      else earlyHalfFastOk (soloStages a s) a s cap

private def checkRangeS (smask pm a : ℕ) : ℕ → Bool
  | 0 => true
  | s + 1 => checkOneAS smask pm a (s + 1) && checkRangeS smask pm a s

private def checkOneBox (smask pm : ℕ) : Bool :=
  [2, 3, 4, 5, 6, 7].all (fun a => checkRangeS smask pm a (smaxMask smask a))

private def checkBoxesForPM (pm : ℕ) : Bool :=
  (List.range 31).all (fun i => checkOneBox (i + 1) pm)

private theorem boxes_pm0_ok : checkBoxesForPM 0 = true := by decide +kernel
private theorem boxes_pm1_ok : checkBoxesForPM 1 = true := by decide +kernel
private theorem boxes_pm2_ok : checkBoxesForPM 2 = true := by decide +kernel
private theorem boxes_pm3_ok : checkBoxesForPM 3 = true := by decide +kernel

private theorem checkOneAS_of_boxes {smask pm a s : ℕ}
    (hsm1 : 1 ≤ smask) (hsm31 : smask ≤ 31) (hpm : pm ≤ 3)
    (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs : s ≤ smaxMask smask a) :
    checkOneAS smask pm a s = true := by
  have hpm_ok : checkBoxesForPM pm = true := by
    interval_cases pm
    · exact boxes_pm0_ok
    · exact boxes_pm1_ok
    · exact boxes_pm2_ok
    · exact boxes_pm3_ok
  have hmem_i : smask - 1 ∈ List.range 31 := List.mem_range.mpr (by omega)
  have hbox : checkOneBox smask pm = true := by
    have h1 := List.all_eq_true.mp hpm_ok (smask - 1) hmem_i
    rwa [show smask - 1 + 1 = smask by omega] at h1
  have hmem_a : a ∈ [2, 3, 4, 5, 6, 7] := by interval_cases a <;> decide
  have hrng : checkRangeS smask pm a (smaxMask smask a) = true :=
    List.all_eq_true.mp hbox a hmem_a
  have go : ∀ n, checkRangeS smask pm a n = true → ∀ t, 1 ≤ t → t ≤ n → checkOneAS smask pm a t = true := by
    intro n
    induction n with
    | zero => intro _ t ht1 ht0; omega
    | succ k ih =>
      intro h t ht1 htk
      simp only [checkRangeS, Bool.and_eq_true] at h
      by_cases heq : t = k + 1
      · subst heq; exact h.1
      · exact ih h.2 t ht1 (by omega)
  exact go (smaxMask smask a) hrng s hs1 hs

/-! ### 2. Computable RGS Partitions & 1-Book Budget Closure -/

def pop5 (m : ℕ) : ℕ :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1)

def isRGS (r0 r1 r2 r3 r4 : Fin 6) : Bool :=
  Nat.ble r0.val 1 &&
  Nat.ble r1.val (r0.val + 1) &&
  Nat.ble r2.val (max r0.val r1.val + 1) &&
  Nat.ble r3.val (max (max r0.val r1.val) r2.val + 1) &&
  Nat.ble r4.val (max (max (max r0.val r1.val) r2.val) r3.val + 1)

def max5 (r0 r1 r2 r3 r4 : Fin 6) : ℕ :=
  max r0.val (max r1.val (max r2.val (max r3.val r4.val)))

def smaskOf (r : Fin 5 → Fin 6) (c : ℕ) : ℕ :=
  (if (r 0).val == c then 1 else 0) +
  (if (r 1).val == c then 2 else 0) +
  (if (r 2).val == c then 4 else 0) +
  (if (r 3).val == c then 8 else 0) +
  (if (r 4).val == c then 16 else 0)

def partOfRGS (r : Fin 5 → Fin 6) : List ℕ :=
  (List.range (max5 (r 0) (r 1) (r 2) (r 3) (r 4))).map (fun i => smaskOf r (i + 1))

private def sumPartFor (part : List ℕ) (iW iD : ℕ) : ℕ :=
  (part.zipIdx).foldl (fun acc (sm, idx) =>
    let pm := (if idx == iW then 0 else 1) + (if idx == iD then 0 else 2)
    acc + boxCap sm pm) 0

private def checkRGSOne (r : Fin 5 → Fin 6) : Bool :=
  if !isRGS (r 0) (r 1) (r 2) (r 3) (r 4) then true
  else
    let m := max5 (r 0) (r 1) (r 2) (r 3) (r 4)
    let part := partOfRGS r
    let naff := 5 - part.foldl (fun acc sm => acc + pop5 sm) 0
    if m == 0 then
      Nat.ble (p0_raw.prefixCap + 5 * affineFee) 215000000000000000
    else if m == 1 then
      Nat.ble (p0_raw.prefixCap + naff * affineFee + boxCap (smaskOf r 1) 0) 215000000000000000
    else
      (List.range m).all (fun iW =>
        (List.range m).all (fun iD =>
          Nat.ble (p0_raw.prefixCap + naff * affineFee + sumPartFor part iW iD) 215000000000000000))

private def allRGSCheck : Bool :=
  (List.finRange 6).all fun r0 =>
  (List.finRange 6).all fun r1 =>
  (List.finRange 6).all fun r2 =>
  (List.finRange 6).all fun r3 =>
  (List.finRange 6).all fun r4 =>
    checkRGSOne ![r0, r1, r2, r3, r4]

private theorem allRGS_ok : allRGSCheck = true := by decide +kernel

private theorem checkRGSOne_true (r : Fin 5 → Fin 6) : checkRGSOne r = true := by
  have h := allRGS_ok
  unfold allRGSCheck at h
  have h0 := List.all_eq_true.mp h (r 0) (List.mem_finRange _)
  have h1 := List.all_eq_true.mp h0 (r 1) (List.mem_finRange _)
  have h2 := List.all_eq_true.mp h1 (r 2) (List.mem_finRange _)
  have h3 := List.all_eq_true.mp h2 (r 3) (List.mem_finRange _)
  have h4 := List.all_eq_true.mp h3 (r 4) (List.mem_finRange _)
  have heq : ![r 0, r 1, r 2, r 3, r 4] = r := by
    funext k; fin_cases k <;> rfl
  rwa [heq] at h4

/-! ### 3. 5-Helper Classification & Single-Prime Box Bound -/

private def zeroSet {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)

private theorem zeroSet_one_empty {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ) :
    zeroSet F 1 = ∅ := by
  ext γ; simp only [zeroSet, mem_filter, notMem_empty, iff_false, not_and]
  intro _; rw [← eval_toJet, map_one, map_one]; exact one_ne_zero

private theorem zeroSet_eq_of_associated {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {G₁ G₂ : Jet} (hass : Associated G₁ G₂) :
    zeroSet F G₁ = zeroSet F G₂ := by
  obtain ⟨u, hu⟩ := hass
  ext γ
  simp only [zeroSet, mem_filter, and_congr_right_iff]
  intro _
  rw [← hu, ← eval_toJet, ← eval_toJet, map_mul, map_mul]
  have hu_ne : (K1_14_2.jetMarkHom (M.label γ) (F.scalar γ)) (toJet (u : Jet)) ≠ 0 := by
    intro hz
    have h1 := congrArg (fun x => (K1_14_2.jetMarkHom (M.label γ) (F.scalar γ)) (toJet x)) u.mul_inv
    rw [map_mul, map_mul, map_one, map_one, hz, zero_mul] at h1
    exact zero_ne_one h1
  exact (mul_eq_zero_iff_right hu_ne).symm

private inductive HelperKind {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) where
  | unit (hno : ∀ Q : Jet, ¬ Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) Q)
  | aff (G : Jet) (com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
      (prime : Prime G) (slope : G.natDegree = 1) (jd1 : jetDegree G = 1) (sd56 : seedDegree G ≤ 56)
  | nonaff (G : Jet) (phys : HelperPhysicalModel.Model Crt G)
      (com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
      (prime : Prime G) (slope : G.natDegree = 1)
      (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7)
      (sd1 : 1 ≤ seedDegree G) (sd56 : seedDegree G ≤ 56)
      (sdLt : seedDegree G < forbidCutoff k (jetDegree G))
      (wtConst : jetDegree G * 128250 - 1 ≤
        RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)

private def HelperKind.ex {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {k : Fin 5} :
    HelperKind Crt word k → Jet
  | .unit _ => 1
  | .aff G .. => G
  | .nonaff G .. => G

private def HelperKind.isNonaff {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {k : Fin 5} :
    HelperKind Crt word k → Prop
  | .nonaff .. => True
  | _ => False

private def classifyHelper {h : ℕ} (lo : 2666 ≤ h) (hi : h ≤ 2821) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) : HelperKind Crt word k :=
  if hex : ∃ G : Jet, Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G then
    let G := Classical.choose hex
    let com := Classical.choose_spec hex
    have hiAll : h ≤ 33989 := hi.trans (by decide)
    have hcaps := helper_common_caps k Crt word lo hiAll com.1 com.2.2.1 com.2.1 com.2.2.2
    have hprime : Prime G := Prefix6969MiddleTransfer.prime_of_irred com.1
    if hjd1 : jetDegree G = 1 then
      .aff G com hprime hcaps.1 hjd1 hcaps.2.2.2.2
    else
      let phys : HelperPhysicalModel.Model Crt G :=
        Classical.choice (HelperPhysicalModel.exists_model Crt com.1 com.2.1)
      have hwt : jetDegree G * 128250 - 1 ≤
          RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
        have h1 := HelperWeightCap.weight_lower phys com.1.ne_zero (131071 - h) (by omega)
        rw [hcaps.1] at h1
        have h2 : 128250 * jetDegree G ≤ (131071 - h) * jetDegree G := Nat.mul_le_mul_right _ (by omega)
        have h3 : jetDegree G * 128250 = 128250 * jetDegree G := Nat.mul_comm _ _
        omega
      have hjd2 : 2 ≤ jetDegree G := by
        have h1 : 1 ≤ jetDegree G := hcaps.2.1
        omega
      .nonaff G phys com hprime hcaps.1 hjd2 hcaps.2.2.1 hcaps.2.2.2.1 hcaps.2.2.2.2
        (seed_lt_forbidCutoff k lo hi Crt word phys com.1 hcaps.1 com.2.2.1 hjd2 hcaps.2.2.1 com.2.2.2) hwt
  else
    .unit (fun Q hQ => hex ⟨Q, hQ⟩)

private theorem isRelPrime_of_not_associated {G₁ G₂ : Jet}
    (p1 : Prime G₁) (p2 : Prime G₂) (hna : ¬ Associated G₁ G₂) : IsRelPrime G₁ G₂ := by
  intro d hd1 hd2
  obtain ⟨q1, hq1⟩ := hd1
  rcases p1.irreducible.isUnit_or_isUnit hq1 with hu | hq
  · exact hu
  · exfalso
    have hq_inv : q1 * ((hq.unit⁻¹ : Jetˣ) : Jet) = 1 := by
      simpa [IsUnit.unit_spec] using hq.unit.mul_inv
    have hdG1 : G₁ ∣ d := ⟨((hq.unit⁻¹ : Jetˣ) : Jet), by rw [hq1, mul_assoc, hq_inv, mul_one]⟩
    obtain ⟨q2, hq2⟩ := hdG1.trans hd2
    rcases p2.irreducible.isUnit_or_isUnit hq2 with h1u | hq2u
    · exact p1.not_isUnit h1u
    · exact hna ⟨hq2u.unit, hq2.symm⟩

private theorem avoids_helper_of_not_associated {h : ℕ} (lo : 2666 ≤ h) (hi : h ≤ 2821)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5)
    (hk : HelperKind Crt word k) {G : Jet} (primeG : Prime G) (slG : G.natDegree = 1)
    (usG : UsesSeed G) (hna : ¬ Associated G hk.ex) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q := by
  by_contra hall; push Not at hall
  have hiAll : h ≤ 33989 := hi.trans (by decide)
  cases hk with
  | unit hno => exact hno G ⟨primeG.irreducible, by omega, usG, hall⟩
  | aff H com primeH _ _ _ =>
    exact helper_not_two k Crt word lo hiAll primeG.irreducible com.1
      (isRelPrime_of_not_associated primeG primeH hna) (by omega) com.2.1 usG com.2.2.1 hall com.2.2.2
  | nonaff H _ com primeH _ _ _ _ _ _ _ =>
    exact helper_not_two k Crt word lo hiAll primeG.irreducible com.1
      (isRelPrime_of_not_associated primeG primeH hna) (by omega) com.2.1 usG com.2.2.1 hall com.2.2.2

private theorem exists_atMostOne_fail {α : Type*} (P : α → Prop)
    (hpair : ∀ x y, x ≠ y → P x ∨ P y) (l : List α) (hnd : l.Nodup) :
    ∃ bad : ℕ, ∀ i : Fin l.length, i.val ≠ bad → P (l[i.val]'i.isLt) := by
  by_cases hall : ∀ i : Fin l.length, P (l[i.val]'i.isLt)
  · exact ⟨l.length, fun i _ => hall i⟩
  · push Not at hall
    obtain ⟨i0, hi0⟩ := hall
    refine ⟨i0.val, fun i hne => ?_⟩
    have hne_val : l[i.val]'i.isLt ≠ l[i0.val]'i0.isLt := by
      intro heq
      exact hne ((List.Nodup.getElem_inj_iff hnd).mp heq)
    exact (hpair _ _ hne_val).resolve_right hi0

private theorem avoids_solo {h : ℕ} (lo : 2666 ≤ h) (hi : h ≤ 2821)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha2 : 2 ≤ jetDegree G) (hs1 : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128250 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hquad : jetDegree G = 2 → lowThresh ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (h2s : jetDegree G = 2 → 31 ≤ seedDegree G) :
    ∀ st ∈ soloStages (jetDegree G) (seedDegree G),
      ∃ Q ∈ evaluated Crt word st.1.shape (HelperSource.cutoffCount st.1.shape 179613 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  set a := jetDegree G; set s := seedDegree G
  unfold soloStages at hst
  split_ifs at hst with ha2e ha3e hs18 hs10 ha4e hs10'
  · have ha : a = 2 := by simpa using ha2e
    have hs31 : 31 ≤ s := h2s ha
    have hw2 : 298775 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := hquad ha
    simp only [stages_a2_31, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
    · exact avoids_a2_31_s0 lo hi Crt word phys irr sl us ha2 hw2 hs31
    · exact avoids_a2_31_s1 lo hi Crt word phys irr sl us ha2 hw2 hs31
    · exact avoids_a2_31_s2 lo hi Crt word phys irr sl us ha2 hw2 hs31
    · exact avoids_a2_31_s3 lo hi Crt word phys irr sl us ha2 hw2 hs31
    · exact avoids_a2_31_s4 lo hi Crt word phys irr sl us ha2 hw2 hs31
    · exact avoids_a2_31_s5 lo hi Crt word phys irr sl us ha2 hw2 hs31
  · have ha : 3 ≤ a := by simp at ha3e; omega
    have hw3 : 384749 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by omega
    simp only [stages_a3_18, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl
    · exact avoids_a3_18_s0 lo hi Crt word phys irr sl us ha hw3 hs18
    · exact avoids_a3_18_s1 lo hi Crt word phys irr sl us ha hw3 hs18
    · exact avoids_a3_18_s2 lo hi Crt word phys irr sl us ha hw3 hs18
    · exact avoids_a3_18_s3 lo hi Crt word phys irr sl us ha hw3 hs18
    · exact avoids_a3_18_s4 lo hi Crt word phys irr sl us ha hw3 hs18
  · have ha : 3 ≤ a := by simp at ha3e; omega
    have hw3 : 384749 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by omega
    simp only [stages_a3_10, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl
    · exact avoids_a3_10_s0 lo hi Crt word phys irr sl us ha hw3 hs10
    · exact avoids_a3_10_s1 lo hi Crt word phys irr sl us ha hw3 hs10
    · exact avoids_a3_10_s2 lo hi Crt word phys irr sl us ha hw3 hs10
    · exact avoids_a3_10_s3 lo hi Crt word phys irr sl us ha hw3 hs10
    · exact avoids_a3_10_s4 lo hi Crt word phys irr sl us ha hw3 hs10
  · have ha : 3 ≤ a := by simp at ha3e; omega
    have hw3 : 384749 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by omega
    simp only [stages_a3_1, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl
    · exact avoids_a3_1_s0 lo hi Crt word phys irr sl us ha hw3 hs1
    · exact avoids_a3_1_s1 lo hi Crt word phys irr sl us ha hw3 hs1
    · exact avoids_a3_1_s2 lo hi Crt word phys irr sl us ha hw3 hs1
    · exact avoids_a3_1_s3 lo hi Crt word phys irr sl us ha hw3 hs1
    · exact avoids_a3_1_s4 lo hi Crt word phys irr sl us ha hw3 hs1
  · have ha : 4 ≤ a := by simp at ha4e; omega
    have hw4 : 512999 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by omega
    simp only [stages_a4_10, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl
    · exact avoids_a4_10_s0 lo hi Crt word phys irr sl us ha hw4 hs10'
    · exact avoids_a4_10_s1 lo hi Crt word phys irr sl us ha hw4 hs10'
    · exact avoids_a4_10_s2 lo hi Crt word phys irr sl us ha hw4 hs10'
    · exact avoids_a4_10_s3 lo hi Crt word phys irr sl us ha hw4 hs10'
    · exact avoids_a4_10_s4 lo hi Crt word phys irr sl us ha hw4 hs10'
  · have ha : 4 ≤ a := by simp at ha4e; omega
    have hw4 : 512999 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by omega
    simp only [stages_a4_1, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl
    · exact avoids_a4_1_s0 lo hi Crt word phys irr sl us ha hw4 hs1
    · exact avoids_a4_1_s1 lo hi Crt word phys irr sl us ha hw4 hs1
    · exact avoids_a4_1_s2 lo hi Crt word phys irr sl us ha hw4 hs1
    · exact avoids_a4_1_s3 lo hi Crt word phys irr sl us ha hw4 hs1
    · exact avoids_a4_1_s4 lo hi Crt word phys irr sl us ha hw4 hs1
  · have ha : 5 ≤ a := by simp at ha2e ha3e ha4e; omega
    have hw5 : 641249 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by omega
    simp only [stages_a5_1, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
    · exact avoids_a5_1_s0 lo hi Crt word phys irr sl us ha hw5 hs1
    · exact avoids_a5_1_s1 lo hi Crt word phys irr sl us ha hw5 hs1
    · exact avoids_a5_1_s2 lo hi Crt word phys irr sl us ha hw5 hs1
    · exact avoids_a5_1_s3 lo hi Crt word phys irr sl us ha hw5 hs1
    · exact avoids_a5_1_s4 lo hi Crt word phys irr sl us ha hw5 hs1
    · exact avoids_a5_1_s5 lo hi Crt word phys irr sl us ha hw5 hs1

private theorem prime_card_le_boxCap {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2666 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2821)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (prime : Prime G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7)
    (sd1 : 1 ≤ seedDegree G) (sd56 : seedDegree G ≤ 56)
    (wtConst : jetDegree G * 128250 - 1 ≤
      RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (smask pm : ℕ) (hsm1 : 1 ≤ smask) (hsm31 : smask ≤ 31) (hpm : pm ≤ 3)
    (hsmax : seedDegree G ≤ smaxMask smask (jetDegree G))
    (havH : ∀ k : Fin 5, ((31 ^^^ smask) &&& (1 <<< k.val)) != 0 →
      ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q)
    (havW4 : (pm == 1 || pm == 3) = true →
      ∃ Q ∈ evaluated Crt (word M) reqW4.shape (reqW4.top M.overhead.toNat - 1), ¬ G ∣ Q)
    (havD4 : (pm == 2 || pm == 3) = true →
      ∃ Q ∈ evaluated Crt (word M) reqD4.shape (reqD4.top M.overhead.toNat - 1), ¬ G ∣ Q) :
    (zeroSet F G).card ≤ boxCap smask pm := by
  set a := jetDegree G; set s := seedDegree G
  have hchk := checkOneAS_of_boxes hsm1 hsm31 hpm jd2 jd7 sd1 hsmax
  unfold checkOneAS at hchk
  have hor : (Nat.ble 2 (helperPairStages (31 ^^^ smask) pm).length &&
      earlyHalfFastOk (helperPairStages (31 ^^^ smask) pm) a s (boxCap smask pm)) = true ∨
      (if a == 2 && Nat.ble s 30 then Nat.ble (seedCap s) (boxCap smask pm)
       else if a == 2 then Nat.ble lowFee (boxCap smask pm) && earlyHalfFastOk (soloStages 2 s) 2 s (boxCap smask pm)
       else earlyHalfFastOk (soloStages a s) a s (boxCap smask pm)) = true := by
    cases h0 : (a == 2 && Nat.ble s 30 && Nat.ble (seedCap s) (boxCap smask pm))
    · simp only [h0] at hchk
      cases hlen : Nat.ble 2 (helperPairStages (31 ^^^ smask) pm).length <;> simp only [hlen] at hchk
      · exact Or.inr hchk
      · cases he : earlyHalfFastOk (helperPairStages (31 ^^^ smask) pm) a s (boxCap smask pm) <;> simp only [he] at hchk
        · exact Or.inr hchk
        · exact Or.inl rfl
    · simp only [Bool.and_eq_true] at h0
      exact Or.inr (by simp [h0.1, h0.2])
  rcases hor with hhp | hsolo
  · simp only [Bool.and_eq_true] at hhp
    obtain ⟨_, hfast⟩ := hhp
    obtain ⟨hspOk, hle'⟩ := earlyHalfFastOk_spec _ _ _ _ hfast
    have hrows : ∀ st ∈ helperPairStages (31 ^^^ smask) pm,
        ∃ Q ∈ evaluated Crt (word M) st.1.shape
          (HelperSource.cutoffCount st.1.shape 179613 M.overhead.toNat st.2 - 1), ¬ G ∣ Q := by
      intro st hst
      unfold helperPairStages at hst
      simp only [List.mem_append] at hst
      rcases hst with (hhs | hw4) | hd4
      · have hmem_hs : ∀ st' ∈ ([(0 : Fin 5), 1, 2, 3, 4].filter
            (fun k => ((31 ^^^ smask) &&& (1 <<< k.val)) != 0)).map
            (fun k => (helperBank k, helperReserve k)),
            ∃ Q ∈ evaluated Crt (word M) st'.1.shape
              (HelperSource.cutoffCount st'.1.shape 179613 M.overhead.toNat st'.2 - 1), ¬ G ∣ Q := by
          intro st' hst'
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hst'
          have hk' := (List.mem_filter.mp hk).2
          exact havH k hk'
        generalize hl : ([(0 : Fin 5), 1, 2, 3, 4].filter
            (fun k => ((31 ^^^ smask) &&& (1 <<< k.val)) != 0)).map
            (fun k => (helperBank k, helperReserve k)) = hs at hhs hmem_hs
        cases hs with
        | nil => simp at hhs
        | cons hd tl =>
          by_cases hr0 : hd.2 == 0
          · simp only [hr0, ↓reduceIte] at hhs
            exact hmem_hs st hhs
          · simp only [hr0, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hhs
            rcases hhs with rfl | hrest
            · obtain ⟨Q, hQ, hav⟩ := hmem_hs hd (List.mem_cons_self ..)
              exact RescueCore.row_of_larger_reserve Crt (word M) hd.1 (Nat.zero_le _) hQ hav
            · exact hmem_hs st (List.mem_cons.mpr hrest)
      · split_ifs at hw4 with hpw
        · simp only [List.mem_singleton] at hw4; subst hw4; exact havW4 hpw
        · simp at hw4
      · split_ifs at hd4 with hpd
        · simp only [List.mem_singleton] at hd4; subst hd4; exact havD4 hpd
        · simp at hd4
    exact (RescueSpecs.early_card_of_spec F Crt _ hspOk lo hi noPole residues prime sl jd2 le_rfl le_rfl hrows).trans hle'
  · by_cases ha2 : a = 2
    · by_cases hs30 : s ≤ 30
      · have hcond : (a == 2 && Nat.ble s 30) = true := by simp [ha2, Nat.ble_eq.mpr hs30]
        simp only [hcond, ↓reduceIte, Nat.ble_eq] at hsolo
        exact (seed_zero_card_le_30 F (filter_subset _ _) Crt (by omega) hi noPole residues sd1 hs30 prime sl ha2 le_rfl
          (fun γ hγ => (mem_filter.mp hγ).2)).trans hsolo
      · split_ifs at hsolo with h1 h2
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h1
          omega
        · simp only [Bool.and_eq_true, Nat.ble_eq] at hsolo
          obtain ⟨hlowLe, hfast⟩ := hsolo
          obtain ⟨hspOk, htotLe⟩ := earlyHalfFastOk_spec _ _ _ _ hfast
          by_cases hlow : RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw < lowThresh
          · exact (low_count F (filter_subset _ _) lo hi noPole (fun γ hγ => residues γ (mem_filter.mp hγ).1)
              phys prime sl ha2 sd56 hlow (fun γ hγ => (mem_filter.mp hγ).2)).trans hlowLe
          · have hrows := avoids_solo lo hi Crt (word M) phys prime.irreducible sl us jd2 sd1 wtConst
              (fun _ => by omega) (fun _ => by omega)
            have hrows' : ∀ st ∈ (mkEarlyHalf (soloStages 2 s) 2 s).stages,
                ∃ Q ∈ evaluated Crt (word M) st.1.shape
                  (HelperSource.cutoffCount st.1.shape 179613 M.overhead.toNat st.2 - 1), ¬ G ∣ Q := by
              simpa only [mkEarlyHalf, ← ha2] using hrows
            have ha2' : jetDegree G ≤ (mkEarlyHalf (soloStages 2 s) 2 s).a := by
              change a ≤ 2; omega
            exact (RescueSpecs.early_card_of_spec F Crt _ hspOk lo hi noPole residues prime sl jd2 ha2' le_rfl hrows').trans htotLe
        · exfalso; simp [ha2] at h2
    · split_ifs at hsolo with h1 h2
      · exfalso; simp [ha2] at h1
      · exfalso; simp [ha2] at h2
      · obtain ⟨hspOk, htotLe⟩ := earlyHalfFastOk_spec _ _ _ _ hsolo
        have hrows := avoids_solo lo hi Crt (word M) phys prime.irreducible sl us jd2 sd1 wtConst
          (fun h => (ha2 h).elim) (fun h => (ha2 h).elim)
        exact (RescueSpecs.early_card_of_spec F Crt _ hspOk lo hi noPole residues prime sl jd2 le_rfl le_rfl hrows).trans htotLe

/-! ### 4. Main Unconditional Count Theorem on `[2666, 2821]` -/

private theorem mkRGS5 (na : Fin 5 → Prop) (eqv : Fin 5 → Fin 5 → Prop)
    (hrefl : ∀ i, eqv i i) (hsym : ∀ i j, eqv i j → eqv j i)
    (htrans : ∀ i j k, eqv i j → eqv j k → eqv i k) :
    ∃ r : Fin 5 → Fin 6,
      isRGS (r 0) (r 1) (r 2) (r 3) (r 4) = true ∧
      (∀ k : Fin 5, (r k).val = 0 ↔ ¬ na k) ∧
      (∀ k₁ k₂ : Fin 5, na k₁ → na k₂ → (r k₁ = r k₂ ↔ eqv k₁ k₂)) := by
  have step : ∀ (n : ℕ), n ≤ 5 →
      ∃ (f : Fin 5 → ℕ),
        (∀ i : Fin 5, i.val < n → f i ≤ i.val + 1) ∧
        (∀ i : Fin 5, i.val < n → (f i = 0 ↔ ¬ na i)) ∧
        (∀ i j : Fin 5, i.val < n → j.val < n → na i → na j → (f i = f j ↔ eqv i j)) ∧
        (∀ i : Fin 5, i.val < n → f i ≤ (Finset.univ.filter (fun j : Fin 5 => j.val < i.val)).sup f + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ => 0, fun _ h => by omega, fun _ h => by omega, fun _ _ h => by omega, fun _ h => by omega⟩
    | succ k ih =>
      intro hk5
      obtain ⟨f, hle, hz, heq, hrgs⟩ := ih (by omega)
      let idx : Fin 5 := ⟨k, hk5⟩
      let mx : ℕ := (Finset.univ.filter (fun j : Fin 5 => j.val < k)).sup f
      have hmx_le : mx ≤ k := by
        apply Finset.sup_le
        intro j hj
        have hjk : j.val < k := (mem_filter.mp hj).2
        have := hle j hjk
        omega
      let v : ℕ :=
        if hna : na idx then
          if hex : ∃ j : Fin 5, j.val < k ∧ na j ∧ eqv idx j then
            f (Classical.choose hex)
          else mx + 1
        else 0
      have hv_le_mx : v ≤ mx + 1 := by
        dsimp [v]
        by_cases hna : na idx
        · rw [if_pos hna]
          by_cases hex : ∃ j : Fin 5, j.val < k ∧ na j ∧ eqv idx j
          · rw [dif_pos hex]
            have hj := Classical.choose_spec hex
            have hmem : Classical.choose hex ∈ Finset.univ.filter (fun j : Fin 5 => j.val < k) :=
              mem_filter.mpr ⟨mem_univ _, hj.1⟩
            have := Finset.le_sup (f := f) hmem
            omega
          · rw [dif_neg hex]
        · rw [if_neg hna]; omega
      have hv_zero : v = 0 ↔ ¬ na idx := by
        dsimp [v]
        by_cases hna : na idx
        · rw [if_pos hna]
          by_cases hex : ∃ j : Fin 5, j.val < k ∧ na j ∧ eqv idx j
          · rw [dif_pos hex]
            have hj := Classical.choose_spec hex
            have hne : f (Classical.choose hex) ≠ 0 := mt (hz _ hj.1).mp (not_not.mpr hj.2.1)
            exact ⟨fun h => (hne h).elim, fun h => (h hna).elim⟩
          · rw [dif_neg hex]
            exact ⟨fun h => by omega, fun h => (h hna).elim⟩
        · rw [if_neg hna]; exact ⟨fun _ => hna, fun _ => rfl⟩
      have hv_eq : ∀ j : Fin 5, j.val < k → na idx → na j → (v = f j ↔ eqv idx j) := by
        intro j hjk hnai hnaj
        dsimp [v]
        rw [if_pos hnai]
        by_cases hex : ∃ j : Fin 5, j.val < k ∧ na j ∧ eqv idx j
        · rw [dif_pos hex]
          obtain ⟨hj0k, hnaj0, heqv0⟩ := Classical.choose_spec hex
          rw [heq _ j hj0k hjk hnaj0 hnaj]
          exact ⟨fun h => htrans _ _ _ heqv0 h, fun h => htrans _ _ _ (hsym _ _ heqv0) h⟩
        · rw [dif_neg hex]
          have hmem : j ∈ Finset.univ.filter (fun j : Fin 5 => j.val < k) :=
            mem_filter.mpr ⟨mem_univ _, hjk⟩
          have hfj : f j ≤ mx := Finset.le_sup (f := f) hmem
          exact ⟨fun h => by omega, fun h => (hex ⟨j, hjk, hnaj, h⟩).elim⟩
      let f' : Fin 5 → ℕ := fun i => if i = idx then v else f i
      refine ⟨f', ?_, ?_, ?_, ?_⟩
      · intro i hik
        dsimp [f']; split_ifs with hi
        · subst hi; change v ≤ k + 1; omega
        · exact hle i (by have : i.val ≠ k := fun h => hi (Fin.ext h); omega)
      · intro i hik
        dsimp [f']; split_ifs with hi
        · subst hi; exact hv_zero
        · exact hz i (by have : i.val ≠ k := fun h => hi (Fin.ext h); omega)
      · intro i j hik hjk hnai hnaj
        dsimp [f']
        by_cases hi : i = idx <;> by_cases hj : j = idx
        · simp only [hi, hj, ↓reduceIte]; subst hi; subst hj; exact ⟨fun _ => hrefl _, fun _ => trivial⟩
        · simp only [hi, hj, ↓reduceIte]
          subst hi; exact hv_eq j (by have : j.val ≠ k := fun h => hj (Fin.ext h); omega) hnai hnaj
        · simp only [hi, hj, ↓reduceIte]
          subst hj; rw [eq_comm, hv_eq i (by have : i.val ≠ k := fun h => hi (Fin.ext h); omega) hnaj hnai]
          exact ⟨hsym _ _, hsym _ _⟩
        · simp only [hi, hj, ↓reduceIte]
          exact heq i j (by have : i.val ≠ k := fun h => hi (Fin.ext h); omega)
            (by have : j.val ≠ k := fun h => hj (Fin.ext h); omega) hnai hnaj
      · intro i hik
        have hsup_eq : (Finset.univ.filter (fun j : Fin 5 => j.val < i.val)).sup f' =
            (Finset.univ.filter (fun j : Fin 5 => j.val < i.val)).sup f := by
          apply Finset.sup_congr rfl
          intro j hj
          have hji : j.val < i.val := (mem_filter.mp hj).2
          have hne : j ≠ idx := fun h => by subst h; change k < i.val at hji; omega
          simp [f', hne]
        rw [hsup_eq]
        dsimp [f']; split_ifs with hi
        · subst hi; exact hv_le_mx
        · exact hrgs i (by have : i.val ≠ k := fun h => hi (Fin.ext h); omega)
  obtain ⟨f, hle, hz, heq, hrgs⟩ := step 5 le_rfl
  let r : Fin 5 → Fin 6 := fun i => ⟨f i, by have := hle i i.isLt; have := i.isLt; omega⟩
  refine ⟨r, ?_, fun k => hz k k.isLt, fun k₁ k₂ h1 h2 => ?_⟩
  · unfold isRGS
    have h0 : f 0 ≤ 1 := by have := hle 0 (by decide); omega
    have h1 : f 1 ≤ f 0 + 1 := by
      have := hrgs 1 (by decide)
      have hs : (Finset.univ.filter (fun j : Fin 5 => j.val < (1 : Fin 5).val)) = {0} := by decide
      rw [hs, Finset.sup_singleton] at this; exact this
    have h2 : f 2 ≤ max (f 0) (f 1) + 1 := by
      have := hrgs 2 (by decide)
      have hs : (Finset.univ.filter (fun j : Fin 5 => j.val < (2 : Fin 5).val)) = {0, 1} := by decide
      rw [hs, Finset.sup_insert, Finset.sup_singleton] at this; exact this
    have h3 : f 3 ≤ max (max (f 0) (f 1)) (f 2) + 1 := by
      have := hrgs 3 (by decide)
      have hs : (Finset.univ.filter (fun j : Fin 5 => j.val < (3 : Fin 5).val)) = {0, 1, 2} := by decide
      rw [hs, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton] at this
      change f 3 ≤ max (f 0) (max (f 1) (f 2)) + 1 at this; omega
    have h4 : f 4 ≤ max (max (max (f 0) (f 1)) (f 2)) (f 3) + 1 := by
      have := hrgs 4 (by decide)
      have hs : (Finset.univ.filter (fun j : Fin 5 => j.val < (4 : Fin 5).val)) = {0, 1, 2, 3} := by decide
      rw [hs, Finset.sup_insert, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton] at this
      change f 4 ≤ max (f 0) (max (f 1) (max (f 2) (f 3))) + 1 at this; omega
    simp only [r, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  · simp only [Fin.ext_iff, r]
    exact heq k₁ k₂ k₁.isLt k₂.isLt h1 h2

private theorem testBit_smaskOf (r : Fin 5 → Fin 6) (c : ℕ) (k : Fin 5) :
    ((smaskOf r c &&& (1 <<< k.val)) != 0) = ((r k).val == c) := by
  unfold smaskOf
  have h : ∀ (b0 b1 b2 b3 b4 : Bool) (i : Fin 5),
      ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0)) &&& (1 <<< i.val)) != 0) =
        ![b0, b1, b2, b3, b4] i := by decide
  have hk := h ((r 0).val == c) ((r 1).val == c) ((r 2).val == c) ((r 3).val == c) ((r 4).val == c) k
  fin_cases k <;> simpa using hk

private theorem smaskOf_bounds (r : Fin 5 → Fin 6) (c : ℕ) (hex : ∃ k : Fin 5, (r k).val = c) :
    1 ≤ smaskOf r c ∧ smaskOf r c ≤ 31 := by
  obtain ⟨k, hk⟩ := hex
  have h1 : (smaskOf r c &&& (1 <<< k.val)) != 0 := by rw [testBit_smaskOf]; simp [hk]
  have hpos : smaskOf r c ≠ 0 := by intro hz; simp [hz] at h1
  unfold smaskOf at hpos ⊢
  split_ifs at hpos ⊢ <;> omega

private def pop5CheckBool : Bool :=
  (List.finRange 6).all fun r0 =>
  (List.finRange 6).all fun r1 =>
  (List.finRange 6).all fun r2 =>
  (List.finRange 6).all fun r3 =>
  (List.finRange 6).all fun r4 =>
    !isRGS r0 r1 r2 r3 r4 ||
      ((partOfRGS ![r0, r1, r2, r3, r4]).foldl (fun acc sm => acc + pop5 sm) 0 ==
        (if r0.val != 0 then 1 else 0) + (if r1.val != 0 then 1 else 0) +
        (if r2.val != 0 then 1 else 0) + (if r3.val != 0 then 1 else 0) +
        (if r4.val != 0 then 1 else 0))

private theorem pop5CheckBool_ok : pop5CheckBool = true := by decide +kernel

private theorem foldl_pop5_eq (r : Fin 5 → Fin 6) (hr : isRGS (r 0) (r 1) (r 2) (r 3) (r 4) = true) :
    (partOfRGS r).foldl (fun acc sm => acc + pop5 sm) 0 =
      (Finset.univ.filter (fun k : Fin 5 => (r k).val ≠ 0)).card := by
  have h1 := List.all_eq_true.mp pop5CheckBool_ok (r 0) (List.mem_finRange _)
  have h2 := List.all_eq_true.mp h1 (r 1) (List.mem_finRange _)
  have h3 := List.all_eq_true.mp h2 (r 2) (List.mem_finRange _)
  have h4 := List.all_eq_true.mp h3 (r 3) (List.mem_finRange _)
  have h5 := List.all_eq_true.mp h4 (r 4) (List.mem_finRange _)
  simp only [hr, Bool.not_true, Bool.false_or, beq_iff_eq] at h5
  have heq : ![r 0, r 1, r 2, r 3, r 4] = r := by funext k; fin_cases k <;> rfl
  rw [heq] at h5
  rw [h5, Finset.card_filter, Fin.sum_univ_five]
  congr 1 <;> (try congr 1) <;> (try congr 1) <;> (try congr 1) <;> simp [bne_iff_ne]

theorem count {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2666 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2821)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    Γ.card ≤ 274793500000000000 := by
  -- Step 1: Build raw free rows and raw 5-helper slots for p0_raw!
  obtain ⟨P, hPnz, hPcaps, hPcon⟩ := free_rows_with_contact F Crt lo hi noPoleBlock residues
  let hk (k : Fin 5) : HelperKind Crt (word M) k := classifyHelper lo hi Crt (word M) k
  have hslot_ex (k : Fin 5) :
      ∃ sl : HelperSlot F P (p0_raw.helperShape k) (helperReserve k), sl.out.exception = (hk k).ex := by
    have hsh : p0_raw.helperShape k = (helperBank k).shape := by fin_cases k <;> rfl
    rw [hsh]
    cases hkk : hk k with
    | unit hno =>
      exact HelperSlot.ofRawUnit P hPnz hPcaps k lo hi noPoleBlock residues hno
    | aff G com _ _ _ _ =>
      exact HelperSlot.ofRawKnown P hPnz hPcaps k lo hi noPoleBlock residues com
    | nonaff G _ com _ _ _ _ _ _ _ _ =>
      exact HelperSlot.ofRawKnown P hPnz hPcaps k lo hi noPoleBlock residues com
  choose slot hsl_eq using hslot_ex
  let R : Rows p0_raw F Crt := Rows.ofSlots p0_raw p0_raw_valid P hPcon slot
  -- Exception union = ⋃_k zeroSet F (hk k).ex
  let E : Finset K := Γ.filter (fun γ => ∃ k : Fin 5,
    jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)
  have hE_sub : E ⊆ Finset.univ.biUnion (fun k : Fin 5 => zeroSet F (hk k).ex) := by
    intro γ hγ
    obtain ⟨hγΓ, k, hk0⟩ := mem_filter.mp hγ
    refine mem_biUnion.mpr ⟨k, mem_univ k, mem_filter.mpr ⟨hγΓ, ?_⟩⟩
    rwa [← hsl_eq k]
  -- Step 2: Canonical RGS partition on non-affine helpers!
  obtain ⟨r, hrgs, hr0, hassoc⟩ := mkRGS5 (fun k => (hk k).isNonaff)
    (fun k₁ k₂ => Associated (hk k₁).ex (hk k₂).ex)
    (fun _ => Associated.refl _) (fun _ _ h => h.symm) (fun _ _ _ h1 h2 => h1.trans h2)
  let m := max5 (r 0) (r 1) (r 2) (r 3) (r 4)
  -- Separate affine/unit slots (`(r k).val = 0`) from non-affine slots (`(r k).val > 0`)
  let affSlots : Finset (Fin 5) := Finset.univ.filter (fun k => (r k).val = 0)
  let naSlots : Finset (Fin 5) := Finset.univ.filter (fun k => (r k).val ≠ 0)
  have haff_card : ∀ k ∈ affSlots, (zeroSet F (hk k).ex).card ≤ affineFee := by
    intro k hkA
    have hnot : ¬ (hk k).isNonaff := (hr0 k).mp (mem_filter.mp hkA).2
    cases hkk : hk k with
    | unit _ => rw [HelperKind.ex, zeroSet_one_empty]; exact Nat.zero_le _
    | aff G _ prime sl jd1 sd56 =>
      exact affine_roots F (filter_subset _ _) hi prime sl jd1 sd56 (fun γ hγ => (mem_filter.mp hγ).2)
    | nonaff _ _ _ _ _ _ _ _ _ _ _ => exact (hnot (by rw [hkk]; trivial)).elim
  have haff_sum : (affSlots.biUnion (fun k => zeroSet F (hk k).ex)).card ≤ affSlots.card * affineFee := by
    calc (affSlots.biUnion _).card ≤ ∑ k ∈ affSlots, (zeroSet F (hk k).ex).card := card_biUnion_le
      _ ≤ ∑ _ ∈ affSlots, affineFee := Finset.sum_le_sum haff_card
      _ = affSlots.card * affineFee := by rw [Finset.sum_const, smul_eq_mul]
  have haff_count : affSlots.card = 5 - (partOfRGS r).foldl (fun acc sm => acc + pop5 sm) 0 := by
    rw [foldl_pop5_eq r hrgs]
    change affSlots.card = 5 - naSlots.card
    have hdisj : Disjoint affSlots naSlots := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : affSlots ∪ naSlots = Finset.univ := by
      ext k; simp only [affSlots, naSlots, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
    have h5 : affSlots.card + naSlots.card = 5 := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    omega
  have hr_le_m (k : Fin 5) : (r k).val ≤ m := by
    have h : ∀ (a0 a1 a2 a3 a4 : Fin 6) (i : Fin 5), (![a0, a1, a2, a3, a4] i).val ≤ max5 a0 a1 a2 a3 a4 := by
      intro a0 a1 a2 a3 a4 i; fin_cases i <;> dsimp [max5] <;> omega
    have heq : ![r 0, r 1, r 2, r 3, r 4] = r := by funext i; fin_cases i <;> rfl
    simpa [heq, m] using h (r 0) (r 1) (r 2) (r 3) (r 4) k
  -- Helper: finish via count_of_b2950 given any feeP with p0_raw.prefixCap + feeP ≤ 215Q!
  have close_b2950 (feeP : ℕ) (hE : E.card ≤ feeP)
      (hfit : p0_raw.prefixCap + feeP ≤ 215000000000000000) :
      Γ.card ≤ 274793500000000000 :=
    count_of_b2950 R lo hi noPoleBlock noPoleProd residues hE (by decide) (by decide)
      (by
        have h1 : (91548561366000 - p0_raw.retainedCredit 0) * p0_raw.degCap = 0 := by decide
        have h2 : (1920000000000 - (p0_raw.retainedCredit 1 + p0_raw.retainedCredit 2)) * p0_raw.widCap = 0 := by decide
        omega)
  have hchkRGS := checkRGSOne_true r
  unfold checkRGSOne at hchkRGS
  simp only [hrgs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchkRGS
  -- Branch 1: m = 0 (no non-affine primes!)
  by_cases hm0 : m = 0
  · have hm0' : (max5 (r 0) (r 1) (r 2) (r 3) (r 4) == 0) = true := by simp [m] at hm0; simp [hm0]
    simp only [hm0', ↓reduceIte, Nat.ble_eq] at hchkRGS
    have hall_aff : affSlots = Finset.univ := by
      ext k; simp only [affSlots, mem_filter, mem_univ, true_and, iff_true]
      have : (r k).val ≤ m := hr_le_m k
      omega
    have hE_le : E.card ≤ 5 * affineFee := by
      calc E.card ≤ (affSlots.biUnion (fun k => zeroSet F (hk k).ex)).card := by
              rw [hall_aff]; exact card_le_card hE_sub
        _ ≤ affSlots.card * affineFee := haff_sum
        _ = 5 * affineFee := by rw [hall_aff, card_univ, Fintype.card_fin]
    exact close_b2950 (5 * affineFee) hE_le hchkRGS
  -- For m ≥ 1: each class c ∈ 1..m has a non-empty class representative k_c : Fin 5!
  have hclass_ex (c : ℕ) (hc1 : 1 ≤ c) (hcm : c ≤ m) : ∃ k : Fin 5, (r k).val = c := by
    have hcheck : ∀ r0 r1 r2 r3 r4 : Fin 6, isRGS r0 r1 r2 r3 r4 = true →
        ∀ c, 1 ≤ c → c ≤ max5 r0 r1 r2 r3 r4 →
          r0.val = c ∨ r1.val = c ∨ r2.val = c ∨ r3.val = c ∨ r4.val = c := by
      intro r0 r1 r2 r3 r4 hr' c' hc1' hcm'
      unfold isRGS at hr'; simp only [Bool.and_eq_true, Nat.ble_eq] at hr'
      unfold max5 at hcm'; omega
    rcases hcheck (r 0) (r 1) (r 2) (r 3) (r 4) hrgs c hc1 hcm with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  -- For any class c ∈ 1..m with representative rep (r rep = c) and any pair mode pm ≤ 3
  -- where rep avoids W4 (if pm=1,3) and D4 (if pm=2,3), its class zero set has card ≤ boxCap (smaskOf r c) pm!
  have hclass_bound (c : ℕ) (hc1 : 1 ≤ c) (hcm : c ≤ m) (rep : Fin 5) (hrep : (r rep).val = c)
      (pm : ℕ) (hpm : pm ≤ 3)
      (havW4 : (pm == 1 || pm == 3) = true →
        ∃ Q ∈ evaluated Crt (word M) reqW4.shape (reqW4.top M.overhead.toNat - 1), ¬ (hk rep).ex ∣ Q)
      (havD4 : (pm == 2 || pm == 3) = true →
        ∃ Q ∈ evaluated Crt (word M) reqD4.shape (reqD4.top M.overhead.toNat - 1), ¬ (hk rep).ex ∣ Q) :
      (zeroSet F (hk rep).ex).card ≤ boxCap (smaskOf r c) pm := by
    have hna : (hk rep).isNonaff := by
      by_contra hnot; have := (hr0 rep).mpr hnot; omega
    cases hkk : hk rep with
    | unit _ => exfalso; rw [hkk] at hna; exact hna
    | aff _ _ _ _ _ _ => exfalso; rw [hkk] at hna; exact hna
    | nonaff G phys com prime sl jd2 jd7 sd1 sd56 _ wtConst =>
      have hGeq : (hk rep).ex = G := by rw [hkk]; rfl
      rw [hGeq] at havW4 havD4
      change (zeroSet F G).card ≤ boxCap (smaskOf r c) pm
      have hsmB := smaskOf_bounds r c ⟨rep, hrep⟩
      have hsmax : seedDegree G ≤ smaxMask (smaskOf r c) (jetDegree G) := by
        unfold smaxMask
        have hb (k : Fin 5) : seedDegree G ≤
            (if (smaskOf r c &&& (1 <<< k.val)) != 0 then forbidCutoff k (jetDegree G) - 1 else 99) := by
          rw [testBit_smaskOf]
          split_ifs with hkc
          · have hkeq : (r k).val = c := beq_iff_eq.mp hkc
            have hna_k : (hk k).isNonaff := by by_contra hno; have := (hr0 k).mpr hno; omega
            have hass : Associated (hk rep).ex (hk k).ex := (hassoc rep k hna hna_k).mp (Fin.ext (by omega))
            rw [hGeq] at hass
            have hcom_k : ∀ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), G ∣ Q := by
              cases hkk2 : hk k with
              | unit _ => exfalso; rw [hkk2] at hna_k; exact hna_k
              | aff _ _ _ _ _ _ => exfalso; rw [hkk2] at hna_k; exact hna_k
              | nonaff H _ comH _ _ _ _ _ _ _ _ =>
                rw [hkk2] at hass
                intro Q hQ; exact hass.dvd.trans (comH.2.2.2 Q hQ)
            have hlt := seed_lt_forbidCutoff k lo hi Crt (word M) phys com.1 sl com.2.2.1 jd2 jd7 hcom_k
            omega
          · omega
        exact le_min (hb 0) (le_min (hb 1) (le_min (hb 2) (le_min (hb 3) (hb 4))))
      have havH (k : Fin 5) (hbit : ((31 ^^^ smaskOf r c) &&& (1 <<< k.val)) != 0) :
          ∃ Q ∈ evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat), ¬ G ∣ Q := by
        have hnotIn : ((smaskOf r c &&& (1 <<< k.val)) != 0) = false := by
          have hk5 : k.val < 5 := k.isLt
          have hsm31 := hsmB.2
          have : ∀ x : ℕ, x ≤ 31 → ∀ i : Fin 5, (((31 ^^^ x) &&& (1 <<< i.val)) != 0) = true →
              ((x &&& (1 <<< i.val)) != 0) = false := by
            intro x hx i
            interval_cases x <;> fin_cases i <;> decide
          exact this (smaskOf r c) hsm31 k hbit
        rw [testBit_smaskOf] at hnotIn
        have hkne : (r k).val ≠ c := by simpa using hnotIn
        have hna_not_assoc : ¬ Associated G (hk k).ex := by
          intro hass
          by_cases hna_k : (hk k).isNonaff
          · rw [← hGeq] at hass
            have heq := (hassoc rep k hna hna_k).mpr hass
            exact hkne (by rw [← heq, hrep])
          · cases hkk2 : hk k with
            | unit _ => rw [hkk2] at hass; exact prime.not_unit (associated_one_iff_isUnit.mp hass)
            | aff H _ _ _ jd1 _ =>
              rw [hkk2] at hass
              have hjd_eq : jetDegree G = jetDegree H := by
                obtain ⟨u, hu⟩ := hass
                change G * (u : Jet) = H at hu
                have hd1 : jetDegree G ≤ jetDegree H := by
                  rw [← hu]
                  have h1 : jetDegree (G * (u : Jet)) = jetDegree G + jetDegree (u : Jet) :=
                    K1_14_2_2_2_1.jetDegree_mul prime.ne_zero u.ne_zero
                  omega
                omega
              omega
            | nonaff _ _ _ _ _ _ _ _ _ _ _ => exact hna_k (by rw [hkk2]; trivial)
        exact avoids_helper_of_not_associated lo hi Crt (word M) k (hk k) prime sl com.2.2.1 hna_not_assoc
      exact prime_card_le_boxCap F Crt lo hi noPoleBlock residues phys prime sl com.2.2.1
        jd2 jd7 sd1 sd56 wtConst (smaskOf r c) pm hsmB.1 hsmB.2 hpm hsmax havH havW4 havD4
  -- Branch 2: m = 1 (single non-affine prime class!)
  by_cases hm1 : m = 1
  · have hm0f : (max5 (r 0) (r 1) (r 2) (r 3) (r 4) == 0) = false := by simp [m] at hm1; simp [hm1]
    have hm1t : (max5 (r 0) (r 1) (r 2) (r 3) (r 4) == 1) = true := by simp [m] at hm1; simp [hm1]
    simp only [hm0f, Bool.false_eq_true, ↓reduceIte, hm1t, Nat.ble_eq] at hchkRGS
    obtain ⟨rep, hrep⟩ := hclass_ex 1 le_rfl (by omega)
    have hE_sub1 : E ⊆ affSlots.biUnion (fun k => zeroSet F (hk k).ex) ∪ zeroSet F (hk rep).ex := by
      intro γ hγ
      obtain ⟨k, _, hγk⟩ := mem_biUnion.mp (hE_sub hγ)
      by_cases hk0 : (r k).val = 0
      · exact mem_union_left _ (mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hk0⟩, hγk⟩)
      · have hkle : (r k).val ≤ 1 := by have := hr_le_m k; omega
        have hk1 : (r k).val = 1 := by omega
        have hna_k : (hk k).isNonaff := by by_contra hno; have := (hr0 k).mpr hno; omega
        have hna_r : (hk rep).isNonaff := by by_contra hno; have := (hr0 rep).mpr hno; omega
        have hass : Associated (hk k).ex (hk rep).ex := (hassoc k rep hna_k hna_r).mp (Fin.ext (by omega))
        rw [zeroSet_eq_of_associated F hass] at hγk
        exact mem_union_right _ hγk
    have hrep_le := hclass_bound 1 le_rfl (by omega) rep hrep 0 (by decide) (by intro h; simp at h) (by intro h; simp at h)
    have hE_le : E.card ≤ affSlots.card * affineFee + boxCap (smaskOf r 1) 0 :=
      (card_le_card hE_sub1).trans ((card_union_le _ _).trans (Nat.add_le_add haff_sum hrep_le))
    rw [haff_count] at hE_le
    exact close_b2950 _ hE_le (by rwa [← Nat.add_assoc])
  -- Branch 3: 2 ≤ m ≤ 5 (Case I-2: ALL 171 partitions using W4 + D4 pair banks!)
  have hm2 : 2 ≤ m := by omega
  have hm0f : (max5 (r 0) (r 1) (r 2) (r 3) (r 4) == 0) = false := by simp [m] at hm2; simp [show max5 (r 0) (r 1) (r 2) (r 3) (r 4) ≠ 0 by omega]
  have hm1f : (max5 (r 0) (r 1) (r 2) (r 3) (r 4) == 1) = false := by simp [m] at hm2; simp [show max5 (r 0) (r 1) (r 2) (r 3) (r 4) ≠ 1 by omega]
  simp only [hm0f, hm1f, Bool.false_eq_true, ↓reduceIte] at hchkRGS
  -- Pick one representative rep : Fin m → Fin 5 for each class c = i.val + 1!
  have hrep_ex (i : Fin m) : ∃ k : Fin 5, (r k).val = i.val + 1 := hclass_ex (i.val + 1) (by omega) (by omega)
  choose rep hrep using hrep_ex
  -- Pairwise distinct classes -> pairwise coprime non-affine primes -> at most 1 fails W4, at most 1 fails D4!
  let repsList : List (Fin m) := List.finRange m
  have hrep_nonaff (i : Fin m) : (hk (rep i)).isNonaff := by
    by_contra hno; have := (hr0 (rep i)).mpr hno; have := hrep i; omega
  have hrep_pair (i j : Fin m) (hne : i ≠ j) :
      ((∃ Q ∈ evaluated Crt (word M) reqW4.shape (reqW4.top M.overhead.toNat - 1), ¬ (hk (rep i)).ex ∣ Q) ∨
       (∃ Q ∈ evaluated Crt (word M) reqW4.shape (reqW4.top M.overhead.toNat - 1), ¬ (hk (rep j)).ex ∣ Q)) ∧
      ((∃ Q ∈ evaluated Crt (word M) reqD4.shape (reqD4.top M.overhead.toNat - 1), ¬ (hk (rep i)).ex ∣ Q) ∨
       (∃ Q ∈ evaluated Crt (word M) reqD4.shape (reqD4.top M.overhead.toNat - 1), ¬ (hk (rep j)).ex ∣ Q)) := by
    have hna_i := hrep_nonaff i; have hna_j := hrep_nonaff j
    have hna_assoc : ¬ Associated (hk (rep i)).ex (hk (rep j)).ex := by
      intro ha
      have heq := (hassoc (rep i) (rep j) hna_i hna_j).mpr ha
      have h1 := hrep i; have h2 := hrep j
      exact hne (Fin.ext (by rw [heq] at h1; omega))
    cases hki : hk (rep i) with
    | unit _ => exfalso; rw [hki] at hna_i; exact hna_i
    | aff _ _ _ _ _ _ => exfalso; rw [hki] at hna_i; exact hna_i
    | nonaff Gi physi comi pi sli j2i _ s1i _ _ _ =>
      cases hkj : hk (rep j) with
      | unit _ => exfalso; rw [hkj] at hna_j; exact hna_j
      | aff _ _ _ _ _ _ => exfalso; rw [hkj] at hna_j; exact hna_j
      | nonaff Gj physj comj pj slj j2j _ s1j _ _ _ =>
        rw [hki, hkj] at hna_assoc
        have hcop := isRelPrime_of_not_associated pi pj hna_assoc
        exact ⟨avoiding_W4 lo hi Crt (word M) physi physj pi.irreducible pj.irreducible hcop sli slj comi.2.2.1 comj.2.2.1 j2i j2j s1i s1j,
               avoiding_D4 lo hi Crt (word M) physi physj pi.irreducible pj.irreducible hcop sli slj comi.2.2.1 comj.2.2.1 j2i j2j s1i s1j⟩
  obtain ⟨badW, hbadW⟩ := exists_atMostOne_fail
    (fun i : Fin m => ∃ Q ∈ evaluated Crt (word M) reqW4.shape (reqW4.top M.overhead.toNat - 1), ¬ (hk (rep i)).ex ∣ Q)
    (fun i j hne => (hrep_pair i j hne).1) repsList (List.nodup_finRange m)
  obtain ⟨badD, hbadD⟩ := exists_atMostOne_fail
    (fun i : Fin m => ∃ Q ∈ evaluated Crt (word M) reqD4.shape (reqD4.top M.overhead.toNat - 1), ¬ (hk (rep i)).ex ∣ Q)
    (fun i j hne => (hrep_pair i j hne).2) repsList (List.nodup_finRange m)
  let iW : ℕ := if badW < m then badW else 0
  let iD : ℕ := if badD < m then badD else 0
  have hiW : iW < m := by dsimp [iW]; split_ifs <;> omega
  have hiD : iD < m := by dsimp [iD]; split_ifs <;> omega
  -- Bound each class i : Fin m using pm_i = (if i.val == iW then 0 else 1) + (if i.val == iD then 0 else 2)!
  let pmOf (idx : ℕ) : ℕ := (if idx == iW then 0 else 1) + (if idx == iD then 0 else 2)
  have hcls (i : Fin m) : (zeroSet F (hk (rep i)).ex).card ≤ boxCap (smaskOf r (i.val + 1)) (pmOf i.val) := by
    refine hclass_bound (i.val + 1) (by omega) (by omega) (rep i) (hrep i) (pmOf i.val) ?_ ?_ ?_
    · dsimp [pmOf]; split_ifs <;> omega
    · intro hpw
      have hneW : i.val ≠ badW := by
        intro heqW
        have hltW : badW < m := heqW ▸ i.isLt
        have hiWeq : iW = i.val := by dsimp [iW]; rw [if_pos hltW, heqW]
        dsimp [pmOf] at hpw
        rw [hiWeq, beq_self_eq_true, if_pos rfl] at hpw
        split_ifs at hpw <;> simp at hpw
      have hget : repsList[i.val]'(by simp [repsList]) = i := by simp [repsList]
      have hW := hbadW ⟨i.val, by simp [repsList]⟩ hneW
      rw [hget] at hW; exact hW
    · intro hpd
      have hneD : i.val ≠ badD := by
        intro heqD
        have hltD : badD < m := heqD ▸ i.isLt
        have hiDeq : iD = i.val := by dsimp [iD]; rw [if_pos hltD, heqD]
        dsimp [pmOf] at hpd
        rw [hiDeq, beq_self_eq_true, if_pos rfl] at hpd
        split_ifs at hpd <;> simp at hpd
      have hget : repsList[i.val]'(by simp [repsList]) = i := by simp [repsList]
      have hD := hbadD ⟨i.val, by simp [repsList]⟩ hneD
      rw [hget] at hD; exact hD
  have hE_sub2 : E ⊆ affSlots.biUnion (fun k => zeroSet F (hk k).ex) ∪
      Finset.univ.biUnion (fun i : Fin m => zeroSet F (hk (rep i)).ex) := by
    intro γ hγ
    obtain ⟨k, _, hγk⟩ := mem_biUnion.mp (hE_sub hγ)
    by_cases hk0 : (r k).val = 0
    · exact mem_union_left _ (mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hk0⟩, hγk⟩)
    · have hkle : (r k).val ≤ m := hr_le_m k
      let i : Fin m := ⟨(r k).val - 1, by omega⟩
      have hna_k : (hk k).isNonaff := by by_contra hno; have := (hr0 k).mpr hno; omega
      have hrepi : (r (rep i)).val = (r k).val := by
        have h1 := hrep i
        change (r (rep i)).val = (r k).val - 1 + 1 at h1
        omega
      have hass : Associated (hk k).ex (hk (rep i)).ex :=
        (hassoc k (rep i) hna_k (hrep_nonaff i)).mp (Fin.ext hrepi.symm)
      rw [zeroSet_eq_of_associated F hass] at hγk
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, hγk⟩)
  -- Relate Finset.sum over Fin m to sumPartFor (partOfRGS r) iW iD!
  have hsum_eq : ∑ i : Fin m, boxCap (smaskOf r (i.val + 1)) (pmOf i.val) = sumPartFor (partOfRGS r) iW iD := by
    unfold sumPartFor partOfRGS
    change ∑ i : Fin m, boxCap (smaskOf r (i.val + 1)) (pmOf i.val) =
      (((List.range m).map (fun i => smaskOf r (i + 1))).zipIdx).foldl
        (fun acc p => acc + boxCap p.1 (pmOf p.2)) 0
    have hfold : ∀ (n : ℕ),
        (((List.range n).map (fun i => smaskOf r (i + 1))).zipIdx).foldl
          (fun acc p => acc + boxCap p.1 (pmOf p.2)) 0 =
        ∑ i ∈ Finset.range n, boxCap (smaskOf r (i + 1)) (pmOf i) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.zipIdx_append,
            List.foldl_append, ih, Finset.sum_range_succ]
        simp [List.zipIdx, List.length_map, List.length_range]
    rw [hfold m, ← Fin.sum_univ_eq_sum_range (fun i => boxCap (smaskOf r (i + 1)) (pmOf i)) m]
  have hE_le : E.card ≤ affSlots.card * affineFee + sumPartFor (partOfRGS r) iW iD := by
    calc E.card ≤ (affSlots.biUnion (fun k => zeroSet F (hk k).ex)).card +
            (Finset.univ.biUnion (fun i : Fin m => zeroSet F (hk (rep i)).ex)).card :=
            (card_le_card hE_sub2).trans (card_union_le _ _)
      _ ≤ affSlots.card * affineFee + ∑ i : Fin m, (zeroSet F (hk (rep i)).ex).card :=
            Nat.add_le_add haff_sum card_biUnion_le
      _ ≤ affSlots.card * affineFee + ∑ i : Fin m, boxCap (smaskOf r (i.val + 1)) (pmOf i.val) :=
            Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hcls i) _
      _ = affSlots.card * affineFee + sumPartFor (partOfRGS r) iW iD := by rw [hsum_eq]
  rw [haff_count] at hE_le
  have hfit_iW := List.all_eq_true.mp hchkRGS iW (List.mem_range.mpr hiW)
  have hfit_iD := List.all_eq_true.mp hfit_iW iD (List.mem_range.mpr hiD)
  exact close_b2950 _ hE_le (by have := Nat.ble_eq.mp hfit_iD; omega)

end
end Koala6978.Band2581.NearModel

end Middle88
