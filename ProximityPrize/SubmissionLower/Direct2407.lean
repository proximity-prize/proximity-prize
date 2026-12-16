import ProximityPrize.SubmissionLower.DirectTable

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000


namespace Koala6980.Filtration
open Koala6978.Band78.Order2Small
open Koala6974.Order2Peel
open ProximityPrize.SubmissionLower.PeelRankLB
open K1_14 (FX L)
open Koala6971.Order2
open K1 (K I p)
open K1_14 (Jet jetAt triangle)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Research6966
open _root_.Research6969
open Koala6971.Order2 (jacDet)

private theorem linear_supply_on_interval {lo hi t : ℕ} (hlo : lo ≤ t) (hhi : t ≤ hi)
    (c1 c2 c3 c4 c5 : ℕ)
    (hL : c1 * lo + c2 < c3 - c4 * (131071 - lo) - c5)
    (hR : c1 * hi + c2 < c3 - c4 * (131071 - hi) - c5)
    (hhiD : hi ≤ 131071) :
    c1 * t + c2 < c3 - c4 * (131071 - t) - c5 := by
  have hL' : c1 * lo + c2 + c4 * (131071 - lo) + c5 < c3 := by omega
  have hR' : c1 * hi + c2 + c4 * (131071 - hi) + c5 < c3 := by omega
  have h1 : t - lo + (hi - t) = hi - lo := by omega
  have hloD : lo ≤ 131071 := hlo.trans (hhi.trans hhiD)
  have htD : t ≤ 131071 := hhi.trans hhiD
  have hsub : (hi - lo : ℤ) * ((c1 : ℤ) * t + c2 + c4 * (131071 - t) + c5) =
      (hi - t : ℤ) * ((c1 : ℤ) * lo + c2 + c4 * (131071 - lo) + c5) +
      (t - lo : ℤ) * ((c1 : ℤ) * hi + c2 + c4 * (131071 - hi) + c5) := by ring
  by_cases heq : lo = hi
  · have : t = lo := by omega
    rw [this]; exact hL
  · have hpos : (0 : ℤ) < (hi - lo : ℤ) := by omega
    have hZ : (c1 : ℤ) * t + c2 + c4 * (131071 - t) + c5 < c3 := by
      have hLZ : (c1 : ℤ) * lo + c2 + c4 * (131071 - lo) + c5 < c3 := by
        have : ((c1 * lo + c2 + c4 * (131071 - lo) + c5 : ℕ) : ℤ) < (c3 : ℤ) := by exact_mod_cast hL'
        push_cast [Nat.cast_sub hloD] at this; linarith
      have hRZ : (c1 : ℤ) * hi + c2 + c4 * (131071 - hi) + c5 < c3 := by
        have : ((c1 * hi + c2 + c4 * (131071 - hi) + c5 : ℕ) : ℤ) < (c3 : ℤ) := by exact_mod_cast hR'
        push_cast [Nat.cast_sub hhiD] at this; linarith
      have hwt : (hi - t : ℤ) * ((c1 : ℤ) * lo + c2 + c4 * (131071 - lo) + c5) +
          (t - lo : ℤ) * ((c1 : ℤ) * hi + c2 + c4 * (131071 - hi) + c5) <
          (hi - lo : ℤ) * (c3 : ℤ) := by
        have ha : (0 : ℤ) ≤ (hi - t : ℤ) := by omega
        have hb : (0 : ℤ) ≤ (t - lo : ℤ) := by omega
        nlinarith
      nlinarith
    have hNat : c1 * t + c2 + c4 * (131071 - t) + c5 < c3 := by
      have hZ' : ((c1 * t + c2 + c4 * (131071 - t) + c5 : ℕ) : ℤ) < (c3 : ℤ) := by
        push_cast [Nat.cast_sub htD]; exact hZ
      exact_mod_cast hZ'
    omega

private theorem supply_forall_of_endpoints {lo hi U slots sord sdeg pm jbc peel m : ℕ}
    (hhiD : hi ≤ 131071)
    (hL : supplyAt lo U slots sord sdeg pm jbc peel m = true)
    (hR : supplyAt hi U slots sord sdeg pm jbc peel m = true) :
    ∀ t, lo ≤ t → t ≤ hi →
      3 * t * jbc <
        (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord - sdeg * (131071 - t)) -
          ((Oct86.area3 U (U-59) (U-59)) * (262144 * peel) + 2 * t * (U - 59 + 1) * pm) := by
  intro t hlo hhi
  have hLn := Nat.blt_eq.mp hL
  have hRn := Nat.blt_eq.mp hR
  have h1 : (3 * jbc + 2 * (U - 59 + 1) * pm) * lo + 0 <
      (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - lo) -
        (Oct86.area3 U (U-59) (U-59)) * (262144 * peel) := by
    have hmulL : (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord - sdeg * (131071 - lo)) =
        (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - lo) := by
      rw [Nat.mul_sub, Nat.mul_assoc]
    rw [hmulL] at hLn
    have hrew : (3 * jbc + 2 * (U - 59 + 1) * pm) * lo + 0 =
        3 * lo * jbc + 2 * lo * (U - 59 + 1) * pm := by ring
    rw [hrew]; omega
  have h2 : (3 * jbc + 2 * (U - 59 + 1) * pm) * hi + 0 <
      (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - hi) -
        (Oct86.area3 U (U-59) (U-59)) * (262144 * peel) := by
    have hmulR : (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord - sdeg * (131071 - hi)) =
        (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - hi) := by
      rw [Nat.mul_sub, Nat.mul_assoc]
    rw [hmulR] at hRn
    have hrew : (3 * jbc + 2 * (U - 59 + 1) * pm) * hi + 0 =
        3 * hi * jbc + 2 * hi * (U - 59 + 1) * pm := by ring
    rw [hrew]; omega
  have ht := linear_supply_on_interval hlo hhi _ 0 _ _ _ h1 h2 hhiD
  have hmulT : (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord - sdeg * (131071 - t)) =
      (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179526) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - t) := by
    rw [Nat.mul_sub, Nat.mul_assoc]
  rw [hmulT]
  have hrew : (3 * jbc + 2 * (U - 59 + 1) * pm) * t + 0 =
      3 * t * jbc + 2 * t * (U - 59 + 1) * pm := by ring
  rw [hrew] at ht
  omega

private theorem price_eq_hi (hi : ℕ) :
    Jet88.price (Fintype.card I) (131071 + hi) 179526 =
      ((262144 * (131072 + hi) : ℕ) : ℚ) / (179526 : ℚ) := by
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  unfold Jet88.price
  push_cast; ring

private theorem price_eq_133499 :
    MarkedAdaptive.price (Fintype.card I) 133670 179526 = (70081576960 : ℚ) / (179526 : ℚ) := by
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  unfold MarkedAdaptive.price
  norm_num

private theorem cap_nat_of_rat_lt {n cap : ℕ} {rhs : ℚ}
    (h1 : (n : ℚ) ≤ rhs) (h2 : rhs < ((cap + 1 : ℕ) : ℚ)) : n ≤ cap := by
  have hlt : (n : ℚ) < ((cap + 1 : ℕ) : ℚ) := h1.trans_lt h2
  have hltN : n < cap + 1 := by exact_mod_cast hlt
  omega

private theorem caseA_rat_lt {hi B J U a s : ℕ} {cap : ℕ → ℕ → ℕ}
    (hblt : check88 hi B J U cap a s = true) :
    (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      (((Jet88.rateSlope (a-1) s (B+J/2*(a-1)) (U+J/2*s) J : ℕ) : ℚ)) *
        Jet88.price (Fintype.card I) (131071 + hi) 179526 ^ 2 <
      ((cap a s + 1 : ℕ) : ℚ) := by
  unfold check88 at hblt
  dsimp only at hblt
  have hnat := Nat.blt_eq.mp hblt
  have hrat : ((((2 * a - 1) * (2130706434 * s)) * (179526 * 179526) +
      (Jet88.rateSlope (a-1) s (B+J/2*(a-1)) (U+J/2*s) J) *
        ((262144 * (131072 + hi)) * (262144 * (131072 + hi))) : ℕ) : ℚ) <
      (((cap a s + 1) * (179526 * 179526) : ℕ) : ℚ) := by exact_mod_cast hnat
  rw [price_eq_hi]
  have hp : p + 1 = 2130706434 := by decide
  rw [hp]
  have hd : (0 : ℚ) < (179526 : ℚ) * 179526 := by norm_num
  rw [← mul_lt_mul_iff_left₀ hd]
  push_cast at hrat ⊢
  linarith

private theorem caseB_rat_lt {a s : ℕ} {cap : ℕ → ℕ → ℕ}
    (hblt : checkCaseB2428 cap a s = true) :
    (((2 * a - 1) * ((p + 1) * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2 : ℕ) : ℚ) +
      ((((2 * a * s) ^ 2 + a ^ 2 : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133670 179526 +
      (((((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3 : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133670 179526 ^ 2 <
      ((cap a s + 1 : ℕ) : ℚ) := by
  unfold checkCaseB2428 at hblt
  dsimp only at hblt
  have hnat := Nat.blt_eq.mp hblt
  have hrat : ((((2 * a - 1) * (2130706434 * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2) *
        (179526 * 179526) +
      ((2 * a * s) ^ 2 + a ^ 2) * (70081576960 * 179526) +
      (((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3) *
        (70081576960 * 70081576960) : ℕ) : ℚ) <
      (((cap a s + 1) * (179526 * 179526) : ℕ) : ℚ) := by exact_mod_cast hnat
  rw [price_eq_133499]
  have hp : p + 1 = 2130706434 := by decide
  rw [hp]
  have hd : (0 : ℚ) < (179526 : ℚ) * 179526 := by norm_num
  rw [← mul_lt_mul_iff_left₀ hd]
  push_cast at hrat ⊢
  linarith


theorem strongDirect {x : Source} (good : Sound x) {U a l s : ℕ} {cap : ℕ → ℕ → ℕ}
    (hwidth : x.b * (131071-2407) < x.m * 179526)
    (ok : checkDirect x U a l s cap = true)
    {u del} {M : P1.ModelAt 34163 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179526 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2407 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2599)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs74 : s ≤ 74)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (lower : l ≤ seedDegree G) (hseed : seedDegree G ≤ s)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ cap a s := by

  unfold checkDirect at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨lft,rgt⟩,okA⟩,okB⟩ := ok
  by_cases hJ : jacDet G = 0
  · exact cap_nat_of_rat_lt
      (caseB_zero_card_le_gen74 F sub hhi ha2 ha7 hs1 hs74 hprime hslope hjet hseed hJ hzeros)
      (caseB_rat_lt okB)
  let h := M.overhead.toNat
  let word := Lower6960.Far6969RescueGeometry.word M
  have hw : rawWidthCond2 h x.b x.j (x.m * 179526 - 1) := by
    intro q hq r _
    have hmul := (Nat.mul_le_mul hq (Nat.sub_le_sub_left hlo 131071)).trans_lt hwidth
    dsimp [h] at *;omega
  have hge := evaluated2_sum_ge_clip87 (hpos := by omega)
    (hchar := by change M.overhead.toNat < 2130706433; omega) (hhi := by omega) Crt word (m := x.m) (U := U) (Nat.sub_le U 59) hw
  have hvol := rawSlotVolume2_eq hw
  have plus := Nat.sub_add_cancel (show 1 ≤ x.m * 179526 by have := hwidth;omega)
  rw [good.c,good.o,good.d,plus] at hvol
  rw [Nat.mul_comm (131071-h),Nat.mul_comm (x.m * 179526)] at hvol
  have vol := Nat.eq_sub_of_add_eq hvol
  dsimp only [h] at vol
  rw [good.peel,good.pm,vol,show Fintype.card I = 262144 from Fintype.card_fin (2^18),plus] at hge
  have hlt : 3 * h * debit x.b x.j U a l <
      ∑ k ∈ Finset.range (x.m * 179526), Module.finrank FX (evaluated2 Crt word x.m x.b x.j U k) := by
    have hs := supply_forall_of_endpoints (by decide : 2599 ≤ 131071) lft rgt h hlo hhi
    rw [Nat.mul_left_comm ((Oct86.area3 U (U-59) (U-59))) 262144 x.peel] at hs
    dsimp only [h] at *;omega
  exact cap_nat_of_rat_lt (caseA_zero_card_le_slope74 le_rfl F sub Crt hhi hnoPole
    (fun γ m => hres γ (sub m)) ha2 ha7 hs1 hs74 hprime hslope hjet hseed
    (escape good.small Crt word hlt hprime hslope hJ hjet.ge lower) hzeros) (caseA_rat_lt okA)

theorem direct2407 {u del} {M : P1.ModelAt 34163 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179526 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2407 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2599)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs74 : s ≤ 74)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s)
    (hzeros : ∀ γ ∈ T, K1_14.jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ directCap a s :=
  by
    have t := all_directTest a (seedDegree G) ha2 ha7 (hseed.trans hs74)
    unfold directTest at t
    rw [Bool.and_eq_true] at t
    obtain ⟨ok,mono⟩ := t
    have bound := strongDirect (okAny (directItem a (seedDegree G)).1) (widthAny _) ok F sub Crt hlo hhi hnoPole hres ha2 ha7
      (by omega) (by omega) hprime hslope hjet le_rfl (le_max_right _ _) hzeros
    have mm := List.all_eq_true.mp mono (s-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hs1] at mm
    apply bound.trans
    have hh : Nat.ble (seedDegree G) s = true := Nat.ble_eq.mpr hseed
    rw [hh] at mm
    simpa [Nat.ble_eq] using mm


#print axioms direct2407
end Koala6980.Filtration
