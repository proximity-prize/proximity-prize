import ProximityPrize.SubmissionBinaryLower.JetBridge42
import ProximityPrize.SubmissionBinaryLower.AlphaZScore42
import ProximityPrize.SubmissionBinaryLower.AlphaWallRows6436
import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6438

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9500000
set_option maxRecDepth 6000

def oldWindow (t : Window) (H : ℤ) : Window6438 :=
  match t with
  | .h16 | .h32 | .h64 => .low
  | .h128 => if H=128 then .low else .mid
  | .h512 => .high
  | .sp => .special

def select39 (t : Window) (k : FifthJet.Trial) : Method :=
  match t with
  | .h16 => .simple
  | _ => match k with
    | .psi => .psi0
    | .aux => .aux
    | .skip => .skip

theorem uses39 (t : Window) (k : FifthJet.Trial) : (select39 t k).uses k := by
  cases t <;> cases k <;> simp [select39,Method.uses]

def tariff39 (t : Window) (d : FifthJet.Branch) (k : FifthJet.Trial) : Weight :=
  match d with
  | .z => match t with
    | .h16 => ⟨246,237,94,180,109,44,23,19,0,2,577,526,0,0,0⟩
    | .h32 => ⟨246,237,94,180,109,44,23,19,0,2,577,526,0,0,0⟩
    | .h64 => ⟨246,237,94,180,109,44,23,19,0,2,577,526,0,0,0⟩
    | .h128 => ⟨246,237,94,180,109,44,23,19,0,2,577,526,0,0,0⟩
    | .h512 => ⟨182,307,11,265,489,130,45,0,0,130,577,193,0,0,0⟩
    | .sp => ⟨246,237,94,180,109,44,23,19,0,2,577,526,0,0,0⟩
  | _ => table t d (select39 t k)

theorem zScore39 (t : Window) (H : ℤ) (k : FifthJet.Trial) (K r w G e c Λ X V z v i b joint S : ℤ) :
    (tariff39 t .z k).score K r w G e c Λ X V z v i b joint S =
    (oldWindow t H).score42 .z K r w G e c Λ X V z v i b joint := by
  by_cases hb : H=128 <;> cases t <;> simp [hb,Weight.score,tariff39,oldWindow,Window6438.score42,zero_mul,add_zero,sub_zero]

theorem oldBound39 (t : Window) (H : ℤ) (h : t.bound H) : (oldWindow t H).bound H := by
  by_cases hb : H=128 <;> cases t <;> simp [hb,Window.bound,oldWindow,Window6438.bound] at * <;> omega

theorem row_of_scores (t : Window) (d : FifthJet.Branch) (k : FifthJet.Trial)
    (degR zDen degK degU degY nLow nOne nThree K c Λ X V low joint S : ℤ)
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ 0)
    (hx : 4*X ≤ 8*zDen+degY)
    (hv : V ≤ FifthJet.Price d zDen degY)
    (hi : low ≤ nLow)
    (hj : t=.sp → joint ≤ 256)
    (hzz : 0 ≤ zDen)
    (hs41 : 2*S ≤ k.price42 zDen (degY-4*zDen) (8*zDen+2*degK-4*degU-4*degR))
    (h : 0 ≤ (tariff39 t d k).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ X V zDen
      nThree low nOne joint S)
    (skip41 : t≠.h16 → d≠.z → k=.skip → 572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤ 194*degK+600*degU+444*degR+1312*nLow+0*256) :
    t.row degR zDen degK degU degY nLow nOne nThree := by
  have hs : 2*S ≤ k.price42 zDen degY (8*zDen+2*degK-4*degU-4*degR) := by
    clear * - hs41 hzz
    cases k <;> simp only [FifthJet.Trial.price42] at hs41 ⊢ <;> omega
  cases t <;> cases d
  · simp only [tariff39,select39,table,Weight.score] at h
    simp only [FifthJet.Price] at hv
    have hInt : 580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤ 240*degK+516*degU+292*degR+2608*nLow+0*256 := by
      linarith only [hk,hc,hl,hx,hi,hzz,hv,h]
    have hQ := Int.cast_le (R := ℚ).mpr hInt
    push_cast at hQ
    simp only [Window.row]
    left
    norm_num at hQ ⊢
    exact hQ
  · simp only [tariff39,select39,table,Weight.score] at h
    simp only [FifthJet.Price] at hv
    have hInt : 568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤ 240*degK+508*degU+304*degR+2608*nLow+0*256 := by
      linarith only [hk,hc,hl,hx,hi,hzz,hv,h]
    have hQ := Int.cast_le (R := ℚ).mpr hInt
    push_cast at hQ
    simp only [Window.row]
    right; left
    norm_num at hQ ⊢
    exact hQ
  · simp only [tariff39,select39,table,Weight.score] at h
    simp only [FifthJet.Price] at hv
    have hInt : 1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256 := by
      linarith only [hk,hc,hl,hx,hi,hzz,hv,h]
    have hQ := Int.cast_le (R := ℚ).mpr hInt
    push_cast at hQ
    simp only [Window.row]
    right; right
    norm_num at hQ ⊢
    exact hQ
  · cases k <;> simp only [tariff39,select39,table,Weight.score] at h <;> simp only [FifthJet.Trial.price42] at hs hs41
    · rcases max_choice (0:ℤ) (8*zDen+2*degK-4*degU-4*degR) with he|he <;> rw [he] at hs41
      · have hInt : 55972*524288+41168*zDen+19387*degY+117176*nThree+129820*nOne ≤ 22802*degK+53252*degU+28868*degR+259704*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        left
        norm_num at hQ ⊢
        exact hQ
      · have hInt : 55972*524288+17104*zDen+19387*degY+117176*nThree+129820*nOne ≤ 28818*degK+41220*degU+16836*degR+259704*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        right; left
        norm_num at hQ ⊢
        exact hQ
    · have hInt : 28036*524288+13156*zDen+7689*degY+58588*nThree+64908*nOne ≤ 14430*degK+20592*degU+10360*degR+129872*nLow+0*256 := by
        linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; left
      norm_num at hQ ⊢
      exact hQ
    · have hInt := skip41 (by intro h; cases h) (by intro h; cases h) rfl
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; right; left
      norm_num at hQ ⊢
      exact hQ
  · cases k <;> simp only [tariff39,select39,table,Weight.score] at h <;> simp only [FifthJet.Trial.price42] at hs hs41
    · rcases max_choice (0:ℤ) (8*zDen+2*degK-4*degU-4*degR) with he|he <;> rw [he] at hs41
      · have hInt : 55972*524288+41168*zDen+19387*degY+117176*nThree+129820*nOne ≤ 22802*degK+53252*degU+28868*degR+259704*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        left
        norm_num at hQ ⊢
        exact hQ
      · have hInt : 55972*524288+17104*zDen+19387*degY+117176*nThree+129820*nOne ≤ 28818*degK+41220*degU+16836*degR+259704*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        right; left
        norm_num at hQ ⊢
        exact hQ
    · have hInt : 28036*524288+13156*zDen+7689*degY+58588*nThree+64908*nOne ≤ 14430*degK+20592*degU+10360*degR+129872*nLow+0*256 := by
        linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; left
      norm_num at hQ ⊢
      exact hQ
    · have hInt := skip41 (by intro h; cases h) (by intro h; cases h) rfl
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; right; left
      norm_num at hQ ⊢
      exact hQ
  · simp only [tariff39,select39,table,Weight.score] at h
    simp only [FifthJet.Price] at hv
    have hInt : 1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256 := by
      linarith only [hk,hc,hl,hx,hi,hzz,hv,h]
    have hQ := Int.cast_le (R := ℚ).mpr hInt
    push_cast at hQ
    simp only [Window.row]
    right; right; right; right
    norm_num at hQ ⊢
    exact hQ
  · cases k <;> simp only [tariff39,select39,table,Weight.score] at h <;> simp only [FifthJet.Trial.price42] at hs hs41
    · rcases max_choice (0:ℤ) (8*zDen+2*degK-4*degU-4*degR) with he|he <;> rw [he] at hs41
      · have hInt : 279916*524288+211148*zDen+97270*degY+585884*nThree+649116*nOne ≤ 115138*degK+263776*degU+138380*degR+1298280*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        left
        norm_num at hQ ⊢
        exact hQ
      · have hInt : 279916*524288+93804*zDen+97270*degY+585884*nThree+649116*nOne ≤ 144474*degK+205104*degU+79708*degR+1298280*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        right; left
        norm_num at hQ ⊢
        exact hQ
    · have hInt : 280336*524288+133764*zDen+77787*degY+585884*nThree+649116*nOne ≤ 144264*degK+205508*degU+99824*degR+1298264*nLow+0*256 := by
        linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; left
      norm_num at hQ ⊢
      exact hQ
    · have hInt := skip41 (by intro h; cases h) (by intro h; cases h) rfl
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; right; left
      norm_num at hQ ⊢
      exact hQ
  · cases k <;> simp only [tariff39,select39,table,Weight.score] at h <;> simp only [FifthJet.Trial.price42] at hs hs41
    · rcases max_choice (0:ℤ) (8*zDen+2*degK-4*degU-4*degR) with he|he <;> rw [he] at hs41
      · have hInt : 279916*524288+211148*zDen+97270*degY+585884*nThree+649116*nOne ≤ 115138*degK+263776*degU+138380*degR+1298280*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        left
        norm_num at hQ ⊢
        exact hQ
      · have hInt : 279916*524288+93804*zDen+97270*degY+585884*nThree+649116*nOne ≤ 144474*degK+205104*degU+79708*degR+1298280*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        right; left
        norm_num at hQ ⊢
        exact hQ
    · have hInt : 280336*524288+133764*zDen+77787*degY+585884*nThree+649116*nOne ≤ 144264*degK+205508*degU+99824*degR+1298264*nLow+0*256 := by
        linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; left
      norm_num at hQ ⊢
      exact hQ
    · have hInt := skip41 (by intro h; cases h) (by intro h; cases h) rfl
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; right; left
      norm_num at hQ ⊢
      exact hQ
  · simp only [tariff39,select39,table,Weight.score] at h
    simp only [FifthJet.Price] at hv
    have hInt : 1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256 := by
      linarith only [hk,hc,hl,hx,hi,hzz,hv,h]
    have hQ := Int.cast_le (R := ℚ).mpr hInt
    push_cast at hQ
    simp only [Window.row]
    right; right; right; right
    norm_num at hQ ⊢
    exact hQ
  · cases k <;> simp only [tariff39,select39,table,Weight.score] at h <;> simp only [FifthJet.Trial.price42] at hs41
    · rcases max_choice (0:ℤ) (8*zDen+2*degK-4*degU-4*degR) with he|he <;> rw [he] at hs41
      · have hInt : 559572*524288+428860*zDen+197188*degY+1171768*nThree+1298232*nOne ≤ 228410*degK+531196*degU+273612*degR+2596480*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        left
        norm_num at hQ ⊢
        exact hQ
      · have hInt : 559572*524288+201692*zDen+197188*degY+1171768*nThree+1298232*nOne ≤ 285202*degK+417612*degU+160028*degR+2596480*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        right; left
        norm_num at hQ ⊢
        exact hQ
    · have hInt : 55984*524288+22252*zDen+17673*degY+117176*nThree+129820*nOne ≤ 27080*degK+44648*degU+18580*degR+259656*nLow+0*256 := by
        linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; left
      norm_num at hQ ⊢
      exact hQ
    · have hInt := skip41 (by intro h; cases h) (by intro h; cases h) rfl
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; right; left
      norm_num at hQ ⊢
      exact hQ
  · cases k <;> simp only [tariff39,select39,table,Weight.score] at h <;> simp only [FifthJet.Trial.price42] at hs41
    · rcases max_choice (0:ℤ) (8*zDen+2*degK-4*degU-4*degR) with he|he <;> rw [he] at hs41
      · have hInt : 559572*524288+428860*zDen+197188*degY+1171768*nThree+1298232*nOne ≤ 228410*degK+531196*degU+273612*degR+2596480*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        left
        norm_num at hQ ⊢
        exact hQ
      · have hInt : 559572*524288+201692*zDen+197188*degY+1171768*nThree+1298232*nOne ≤ 285202*degK+417612*degU+160028*degR+2596480*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        right; left
        norm_num at hQ ⊢
        exact hQ
    · have hInt : 55984*524288+22252*zDen+17673*degY+117176*nThree+129820*nOne ≤ 27080*degK+44648*degU+18580*degR+259656*nLow+0*256 := by
        linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; left
      norm_num at hQ ⊢
      exact hQ
    · have hInt := skip41 (by intro h; cases h) (by intro h; cases h) rfl
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; right; left
      norm_num at hQ ⊢
      exact hQ
  · simp only [tariff39,select39,table,Weight.score] at h
    simp only [FifthJet.Price] at hv
    have hInt : 1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256 := by
      linarith only [hk,hc,hl,hx,hi,hzz,hv,h]
    have hQ := Int.cast_le (R := ℚ).mpr hInt
    push_cast at hQ
    simp only [Window.row]
    right; right; right; right
    norm_num at hQ ⊢
    exact hQ
  · cases k <;> simp only [tariff39,select39,table,Weight.score] at h <;> simp only [FifthJet.Trial.price42] at hs41
    · rcases max_choice (0:ℤ) (8*zDen+2*degK-4*degU-4*degR) with he|he <;> rw [he] at hs41
      · have hInt : 278548*524288+214024*zDen+456401*degY+585884*nThree+649116*nOne ≤ 115036*degK+263984*degU+137268*degR+1298288*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        left
        norm_num at hQ ⊢
        exact hQ
      · have hInt : 278548*524288+99528*zDen+456401*degY+585884*nThree+649116*nOne ≤ 143660*degK+206736*degU+80020*degR+1298288*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        right; left
        norm_num at hQ ⊢
        exact hQ
    · have hInt : 557748*524288+11528*zDen+872057*degY+1171768*nThree+1298232*nOne ≤ 217998*degK+552036*degU+146952*degR+2596496*nLow+0*256 := by
        linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; left
      norm_num at hQ ⊢
      exact hQ
    · have hInt := skip41 (by intro h; cases h) (by intro h; cases h) rfl
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; right; left
      norm_num at hQ ⊢
      exact hQ
  · cases k <;> simp only [tariff39,select39,table,Weight.score] at h <;> simp only [FifthJet.Trial.price42] at hs41
    · rcases max_choice (0:ℤ) (8*zDen+2*degK-4*degU-4*degR) with he|he <;> rw [he] at hs41
      · have hInt : 278548*524288+214024*zDen+456401*degY+585884*nThree+649116*nOne ≤ 115036*degK+263984*degU+137268*degR+1298288*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        left
        norm_num at hQ ⊢
        exact hQ
      · have hInt : 278548*524288+99528*zDen+456401*degY+585884*nThree+649116*nOne ≤ 143660*degK+206736*degU+80020*degR+1298288*nLow+0*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        right; left
        norm_num at hQ ⊢
        exact hQ
    · have hInt : 557748*524288+11528*zDen+872057*degY+1171768*nThree+1298232*nOne ≤ 217998*degK+552036*degU+146952*degR+2596496*nLow+0*256 := by
        linarith only [hk,hc,hl,hx,hi,hzz,hs41,h]
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; left
      norm_num at hQ ⊢
      exact hQ
    · have hInt := skip41 (by intro h; cases h) (by intro h; cases h) rfl
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; right; left
      norm_num at hQ ⊢
      exact hQ
  · simp only [tariff39,select39,table,Weight.score] at h
    simp only [FifthJet.Price] at hv
    have hInt : 1104*524288+64*zDen+1826*degY+2308*nThree+0*nOne ≤ 364*degK+1228*degU+44*degR+772*nLow+0*256 := by
      linarith only [hk,hc,hl,hx,hi,hzz,hv,h]
    have hQ := Int.cast_le (R := ℚ).mpr hInt
    push_cast at hQ
    simp only [Window.row]
    right; right; right; right
    norm_num at hQ ⊢
    exact hQ
  · cases k <;> simp only [tariff39,select39,table,Weight.score] at h <;> simp only [FifthJet.Trial.price42] at hs41
    · rcases max_choice (0:ℤ) (8*zDen+2*degK-4*degU-4*degR) with he|he <;> rw [he] at hs41
      · have hInt : 279620*524288-1298208*zDen+456303*degY+585884*nThree+649116*nOne ≤ 115246*degK+263580*degU+137428*degR+1298304*nLow+770004*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hj rfl, hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        left
        norm_num at hQ ⊢
        exact hQ
      · have hInt : 279620*524288-1412032*zDen+456303*degY+585884*nThree+649116*nOne ≤ 143702*degK+206668*degU+80516*degR+1298304*nLow+770004*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hj rfl, hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        right; left
        norm_num at hQ ⊢
        exact hQ
    · have hInt : 559956*524288-2471468*zDen+871833*degY+1171768*nThree+1298232*nOne ≤ 219382*degK+549260*degU+146444*degR+2596488*nLow+1389428*256 := by
        linarith only [hk,hc,hl,hx,hi,hzz,hj rfl, hs41,h]
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; left
      norm_num at hQ ⊢
      exact hQ
    · have hInt := skip41 (by intro h; cases h) (by intro h; cases h) rfl
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; right; left
      norm_num at hQ ⊢
      exact hQ
  · cases k <;> simp only [tariff39,select39,table,Weight.score] at h <;> simp only [FifthJet.Trial.price42] at hs41
    · rcases max_choice (0:ℤ) (8*zDen+2*degK-4*degU-4*degR) with he|he <;> rw [he] at hs41
      · have hInt : 279620*524288-1298208*zDen+456303*degY+585884*nThree+649116*nOne ≤ 115246*degK+263580*degU+137428*degR+1298304*nLow+770004*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hj rfl, hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        left
        norm_num at hQ ⊢
        exact hQ
      · have hInt : 279620*524288-1412032*zDen+456303*degY+585884*nThree+649116*nOne ≤ 143702*degK+206668*degU+80516*degR+1298304*nLow+770004*256 := by
          linarith only [hk,hc,hl,hx,hi,hzz,hj rfl, hs41,h]
        have hQ := Int.cast_le (R := ℚ).mpr hInt
        push_cast at hQ
        simp only [Window.row]
        right; left
        norm_num at hQ ⊢
        exact hQ
    · have hInt : 559956*524288-2471468*zDen+871833*degY+1171768*nThree+1298232*nOne ≤ 219382*degK+549260*degU+146444*degR+2596488*nLow+1389428*256 := by
        linarith only [hk,hc,hl,hx,hi,hzz,hj rfl, hs41,h]
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; left
      norm_num at hQ ⊢
      exact hQ
    · have hInt := skip41 (by intro h; cases h) (by intro h; cases h) rfl
      have hQ := Int.cast_le (R := ℚ).mpr hInt
      push_cast at hQ
      simp only [Window.row]
      right; right; right; left
      norm_num at hQ ⊢
      exact hQ
  · simp only [tariff39,select39,table,Weight.score] at h
    simp only [FifthJet.Price] at hv
    have hInt : 1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256 := by
      linarith only [hk,hc,hl,hx,hi,hzz,hj rfl, hv,h]
    have hQ := Int.cast_le (R := ℚ).mpr hInt
    push_cast at hQ
    simp only [Window.row]
    right; right; right; right
    norm_num at hQ ⊢
    exact hQ

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
