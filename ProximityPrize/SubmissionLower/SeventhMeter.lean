import ProximityPrize.SubmissionLower.BevelMeter
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 19000

namespace Aster71.Bevel
open Swell Biv Contact
variable {a b c d e g h i j l m n p u w z q₀ r₀ L L₀ L₁ t₀ δ g₀ g₁ : ℕ}

/-- After restricting the last coordinate, the total degree at which the
line calculation is valid also depends on contact order. -/
def cutOrder (b u a w z p L₀ t₀ r₀ L₁ v j δ : ℕ) :=
  let y := min (a+w-L₀) (a-b-v)
  let x := y+L₁-(b+u)
  decide (b+u ≤ y+L₁ ∧ x≤y) &&
    checksFit a w z p y v && checksFit (a-b) (w-u) (z-t₀) (p-r₀) x (v-j) &&
    rebateTest b u a w z p t₀ r₀ y x v j δ

def cutMeter (b u a w z p L₀ t₀ r₀ L₁ m e δ : ℕ) :=
  if a+w ≤ L₀ then meterTestB b u a w z p L₀ t₀ r₀ L₁ m e δ
  else
    decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀) &&
    hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
    Tests.check (fun j => cutOrder b u a w z p L₀ t₀ r₀ L₁ (m-e*j) j δ) (b+u+1)

theorem cutMeter_sound (h : cutMeter b u a w z p L₀ t₀ r₀ L₁ m e δ=true) :
    MeterC b u a w z p L₀ t₀ r₀ L₁ m e δ := by
  unfold cutMeter at h
  split at h
  next => exact meter_soundB h
  next h₀ =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha,hw,hz,hp,hL⟩,ht⟩,hs⟩ := h
    refine ⟨ha,hw,hz,hp,hL,hotTest_sound ht,fun j hj => ?_⟩
    have hh := Tests.checked hs (Nat.lt_succ_of_le hj)
    simp only [cutOrder,Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨⟨⟨hx,hx'⟩,h₁⟩,h₂⟩,he⟩ := hh
    let y := min (a+w-L₀) (a-b-(m-e*j))
    have h₃ : y ≤ a+w-L₀ := min_le_left ..
    have h₄ : b+u≤y+L₁ := hx
    refine ⟨a+w-y,by omega,?_⟩
    have hq := rebate_sound hx' (fit_sound h₁) (fit_sound h₂) he
    rw [Nat.succ_mul,←Nat.sub_sub,show a+w-y-L₁=a-b+(w-u)-(y+L₁-(b+u)) by omega]
    exact hq

def Ticket.checkCut (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g₁
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁ ∧ (g₀=g₁ ∨ a-b+(w-u)≤L₀-L₁)) &&
  ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
  decide (d≤e ∧ (i=131071*b ∨ 132040*b≤ i) ∧ max i (132040*b)≤j ∧
    e*(j+178353-131071)+j+131071*(a-b)≤m*178353) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132040*b)) 969 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 969 &&
    cutMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.soundCut (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.checkCut b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤969) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsB b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,localY₀⟩
  simp only [checkCut,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178353-(131071+h)≤j+178353-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,allowed_down ha hr hh,
    cutMeter_sound hm,hL,hL₀,hL₁,hw,
    GoodB.trapezoid ha hi hj (corner_soundB hM hN hF hG h₀)
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
      (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

@[inline] private def minN (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => x | false => y

private theorem minN_eq (x y : ℕ) : minN x y = min x y := by
  unfold minN
  cases h : Nat.ble x y
  · have : ¬ x ≤ y := fun hle => by rw [Nat.ble_eq.mpr hle] at h; contradiction
    dsimp only; omega
  · have := Nat.ble_eq.mp h; dsimp only; omega

@[inline] private def maxN (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => y | false => x

private theorem maxN_eq (x y : ℕ) : maxN x y = max x y := by
  unfold maxN
  cases h : Nat.ble x y
  · have : ¬ x ≤ y := fun hle => by rw [Nat.ble_eq.mpr hle] at h; contradiction
    dsimp only; omega
  · have := Nat.ble_eq.mp h; dsimp only; omega

def checkCutFast (pb : PackBase) (tc : TrimCache) (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) : Bool :=
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  let L' := Nat.sub tc.L₀ pb.L₁
  let i' := maxN i (Nat.mul 132040 b)
  let bu := Nat.add b u
  Nat.ble a tc.L₀ && Nat.ble pb.a' L' && Nat.ble pb.L₁ tc.L₀ &&
  (Nat.beq g₀ g₁ || Nat.ble (Nat.add pb.a' pb.w') L') &&
  checksFit a w z q₀ tc.yA 0 && checksFit pb.a' pb.w' pb.z' pb.q' tc.yB 0 &&
  Nat.ble d e && (Nat.beq i (Nat.mul 131071 b) || Nat.ble (Nat.mul 132040 b) i) && Nat.ble i' j &&
  Nat.ble (Nat.add (Nat.add (Nat.mul e (Nat.sub (Nat.add j 178353) 131071)) j) (Nat.mul 131071 pb.a')) (Nat.mul m 178353) &&
  cornerBFast tc l m e δ c i 0 && cornerBFast tc l m e δ c i' 969 &&
  cornerBFast tc l m e δ c j 0 && cornerBFast tc l m e δ c j 969 &&
  pb.hotP.eval pb.a' pb.w' m &&
  (match tc.fullFlag with
   | true =>
     Nat.ble (Nat.add pb.a' pb.w') L' &&
     allJ (fun k => pb.bulkP.eval b u a w z q₀ t₀ r₀ (Nat.sub m (Nat.mul e k)) k δ) (Nat.add bu 1)
   | false =>
     allJ (fun k =>
       let v := Nat.sub m (Nat.mul e k)
       let y := minN tc.yA (Nat.sub pb.a' v)
       let yL1 := Nat.add y pb.L₁
       let xv := Nat.sub yL1 bu
       Nat.ble bu yL1 && Nat.ble xv y &&
         checksFit a w z q₀ y v && checksFit pb.a' pb.w' pb.z' pb.q' xv (Nat.sub v k) &&
         rebateFast pb.bulkP b u a w z q₀ t₀ r₀ y xv v k δ) (Nat.add bu 1))

private theorem checkCutFast_sound {b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ} {x : Ticket}
    (hpb : (makePackBase b u a w z q₀ t₀ r₀ l g₁).ok = true)
    (hx : checkCutFast (makePackBase b u a w z q₀ t₀ r₀ l g₁)
            (makeTrimCache (makePackBase b u a w z q₀ t₀ r₀ l g₁) a w z q₀ g₀ g₁ x.trim)
            b u a w z q₀ t₀ r₀ l d c g₀ g₁ i x = true) :
    x.checkCut b u a w z q₀ t₀ r₀ l d c g₀ g₁ i = true := by
  unfold makePackBase at hpb
  dsimp only at hpb
  simp only [Bool.and_eq_true, Nat.ble_eq] at hpb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hal, hba⟩, huw⟩, htz⟩, hrq⟩, hmtA⟩, hmtB⟩, hhotS⟩, hbulkS⟩ := hpb
  unfold checkCutFast at hx
  dsimp only at hx
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at hx
  rw [maxN_eq, cornerBFast_eq, cornerBFast_eq, cornerBFast_eq, cornerBFast_eq,
      makeTrimCache_L₀, makeTrimCache_yA, makeTrimCache_yB, makeTrimCache_fullFlag] at hx
  dsimp only [makePackBase] at hx
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haL0, ha'L'⟩, hL1L0⟩, hg⟩, hfitA0⟩, hfitB0⟩, hde⟩, hi⟩, hij⟩, hlim⟩,
    hc0⟩, hc1⟩, hc2⟩, hc3⟩, hhotE⟩, hmet⟩ := hx
  unfold Ticket.checkCut ready cutMeter
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hal, haL0, ha'L', hg⟩, ⟨hmtA, hfitA0⟩⟩, ⟨hmtB, hfitB0⟩⟩,
    ⟨hde, hi, hij, hlim⟩⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, ?_⟩
  by_cases hfull : a + w ≤ a + w - x.trim
  · rw [if_pos hfull]
    rw [Nat.ble_eq.mpr hfull] at hmet
    dsimp only at hmet
    rw [Bool.and_eq_true, Nat.ble_eq] at hmet
    unfold meterTestB
    dsimp only
    rw [if_pos hfull]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hba, huw, htz, hrq, hL1L0⟩, HotPre.sound hhotS hhotE⟩,
      ⟨hmet.1, allJ_to_tests (fun k _ hk => BulkPre.sound hbulkS hk) hmet.2⟩⟩
  · have hnb : Nat.ble (a + w) (a + w - x.trim) = false := by
      cases hq : Nat.ble (a + w) (a + w - x.trim)
      · rfl
      · exact absurd (Nat.ble_eq.mp hq) hfull
    rw [if_neg hfull]
    rw [hnb] at hmet
    dsimp only at hmet
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hba, huw, htz, hrq, hL1L0⟩, HotPre.sound hhotS hhotE⟩, ?_⟩
    refine allJ_to_tests (fun k _ hk => ?_) hmet
    rw [minN_eq] at hk
    simp only [Bool.and_eq_true, Nat.ble_eq] at hk
    obtain ⟨⟨⟨⟨hbu, hxy⟩, hf1⟩, hf2⟩, hreb⟩ := hk
    unfold cutOrder
    dsimp only
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hbu, hxy⟩, hf1⟩, hf2⟩, rebateFast_sound hbulkS hreb⟩

def cutPackLoop (pb : PackBase) (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) :
    TrimCache → ℕ → List Ticket → Bool
  | _, i, [] => Nat.ble j i
  | tc, i, x :: xs =>
    let tc' := match Nat.beq x.trim tc.trim with
      | true => tc
      | false => makeTrimCache pb a w z q₀ g₀ g₁ x.trim
    checkCutFast pb tc' b u a w z q₀ t₀ r₀ l d c g₀ g₁ i x &&
      cutPackLoop pb b u a w z q₀ t₀ r₀ l d c g₀ g₁ j tc' (Nat.add x.top 1) xs

def cutPack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i : ℕ) (xs : List Ticket) : Bool :=
  match xs with
  | [] => Nat.ble j i
  | x :: _ =>
    let pb := makePackBase b u a w z q₀ t₀ r₀ l g₁
    pb.ok && cutPackLoop pb b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (makeTrimCache pb a w z q₀ g₀ g₁ x.trim) i xs

theorem cutAgree {xs : List Ticket}
    (hx : cutPack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  cases xs with
  | nil =>
    unfold cutPack at hx
    have hji := Nat.ble_eq.mp hx
    intro h L g hh hd hl hr hg hk
    omega
  | cons x0 xs0 =>
    unfold cutPack at hx
    dsimp only at hx
    rw [Bool.and_eq_true] at hx
    let pb := makePackBase b u a w z q₀ t₀ r₀ l g₁
    have hpb : pb.ok = true := hx.1
    have ht0 : (makeTrimCache pb a w z q₀ g₀ g₁ x0.trim).trim = x0.trim :=
      makeTrimCache_trim pb a w z q₀ g₀ g₁ x0.trim
    suffices ∀ (xs : List Ticket) (tc : TrimCache) (i : ℕ),
        tc = makeTrimCache pb a w z q₀ g₀ g₁ tc.trim →
        cutPackLoop pb b u a w z q₀ t₀ r₀ l d c g₀ g₁ j tc i xs = true →
        Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ from
      this (x0 :: xs0) _ i (by rw [ht0]) hx.2
    intro xs
    induction xs with
    | nil =>
      intro tc i _ hlp
      unfold cutPackLoop at hlp
      have hji := Nat.ble_eq.mp hlp
      intro h L g hh hd hl hr hg hk
      omega
    | cons x xs ih =>
      intro tc i htc hlp
      unfold cutPackLoop at hlp
      dsimp only at hlp
      rw [Bool.and_eq_true] at hlp
      have htc' : (match Nat.beq x.trim tc.trim with
          | true => tc
          | false => makeTrimCache pb a w z q₀ g₀ g₁ x.trim) =
          makeTrimCache pb a w z q₀ g₀ g₁ x.trim := by
        cases hq : Nat.beq x.trim tc.trim
        · rfl
        · rw [Nat.beq_eq.mp hq]; exact htc
      rw [htc'] at hlp
      have hchk := checkCutFast_sound hpb hlp.1
      have hnext := ih (makeTrimCache pb a w z q₀ g₀ g₁ x.trim) (x.top + 1)
        (by rw [makeTrimCache_trim]) hlp.2
      intro h L g hh hd hl hr hg hk
      by_cases he : L ≤ x.top
      · exact x.soundCut hg hk hchk hh hl he hd
      exact hnext h L g hh hd (by omega) hr hg hk

end Aster71.Bevel
