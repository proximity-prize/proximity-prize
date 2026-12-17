/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SmallDegen93
import ProximityPrize.SubmissionLower.Order2OctSupply87
import ProximityPrize.SubmissionLower.Escape80
import ProximityPrize.SubmissionLower.Numbers80_49
import ProximityPrize.SubmissionLower.Numbers80_44
import ProximityPrize.SubmissionLower.Numbers80_53
import ProximityPrize.SubmissionLower.Numbers80_41

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000


namespace Koala6993.Tail93
open Koala6993.Order2Small93 Koala6980.Filtration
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

def checkCaseB2428 (cap : ℕ → ℕ → ℕ) (a s : ℕ) : Bool :=
  let numR := 70118277120
  Nat.blt
    (((2 * a - 1) * (2130706434 * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2) *
        (179506 * 179506) +
      ((2 * a * s) ^ 2 + a ^ 2) * (numR * 179506) +
      (((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3) * (numR * numR))
    ((cap a s + 1) * (179506 * 179506))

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

/-! ### Computable Supply & Table Checkers -/

def supplyAt (t U slots sord sdeg pm jbc peel m : ℕ) : Bool :=
  let tr := (Oct86.area3 U (U-59) (U-59))
  Nat.blt (3 * t * jbc)
    (tr * (slots * (m * 179506) + sord - sdeg * (131071 - t)) -
      (tr * (262144 * peel) + 2 * t * pm))

private theorem supply_forall_of_endpoints {lo hi U slots sord sdeg pm jbc peel m : ℕ}
    (hhiD : hi ≤ 131071)
    (hL : supplyAt lo U slots sord sdeg pm jbc peel m = true)
    (hR : supplyAt hi U slots sord sdeg pm jbc peel m = true) :
    ∀ t, lo ≤ t → t ≤ hi →
      3 * t * jbc <
        (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179506) + sord - sdeg * (131071 - t)) -
          ((Oct86.area3 U (U-59) (U-59)) * (262144 * peel) + 2 * t * pm) := by
  intro t hlo hhi
  have hLn := Nat.blt_eq.mp hL
  have hRn := Nat.blt_eq.mp hR
  have h1 : (3 * jbc + 2 * pm) * lo + 0 <
      (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179506) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - lo) -
        (Oct86.area3 U (U-59) (U-59)) * (262144 * peel) := by
    have hmulL : (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179506) + sord - sdeg * (131071 - lo)) =
        (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179506) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - lo) := by
      rw [Nat.mul_sub, Nat.mul_assoc]
    rw [hmulL] at hLn
    have hrew : (3 * jbc + 2 * pm) * lo + 0 =
        3 * lo * jbc + 2 * lo * pm := by ring
    rw [hrew]; omega
  have h2 : (3 * jbc + 2 * pm) * hi + 0 <
      (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179506) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - hi) -
        (Oct86.area3 U (U-59) (U-59)) * (262144 * peel) := by
    have hmulR : (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179506) + sord - sdeg * (131071 - hi)) =
        (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179506) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - hi) := by
      rw [Nat.mul_sub, Nat.mul_assoc]
    rw [hmulR] at hRn
    have hrew : (3 * jbc + 2 * pm) * hi + 0 =
        3 * hi * jbc + 2 * hi * pm := by ring
    rw [hrew]; omega
  have ht := linear_supply_on_interval hlo hhi _ 0 _ _ _ h1 h2 hhiD
  have hmulT : (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179506) + sord - sdeg * (131071 - t)) =
      (Oct86.area3 U (U-59) (U-59)) * (slots * (m * 179506) + sord) - ((Oct86.area3 U (U-59) (U-59)) * sdeg) * (131071 - t) := by
    rw [Nat.mul_sub, Nat.mul_assoc]
  rw [hmulT]
  have hrew : (3 * jbc + 2 * pm) * t + 0 =
      3 * t * jbc + 2 * t * pm := by ring
  rw [hrew] at ht
  omega

private theorem price_eq_hi (hi : ℕ) :
    Jet88.price (Fintype.card I) (131071 + hi) 179506 =
      ((262144 * (131072 + hi) : ℕ) : ℚ) / (179506 : ℚ) := by
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  unfold Jet88.price
  push_cast; ring

private theorem price_eq_133499 :
    MarkedAdaptive.price (Fintype.card I) 133740 179506 = (70118277120 : ℚ) / (179506 : ℚ) := by
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  unfold MarkedAdaptive.price
  norm_num

private theorem cap_nat_of_rat_lt {n cap : ℕ} {rhs : ℚ}
    (h1 : (n : ℚ) ≤ rhs) (h2 : rhs < ((cap + 1 : ℕ) : ℚ)) : n ≤ cap := by
  have hlt : (n : ℚ) < ((cap + 1 : ℕ) : ℚ) := h1.trans_lt h2
  have hltN : n < cap + 1 := by exact_mod_cast hlt
  omega

def check88 (hi B J U : ℕ) (cap : ℕ → ℕ → ℕ) (a s : ℕ) : Bool :=
  let d := 262144 * (131072 + hi)
  let r := Jet88.rate (a-1) s (B+(J+J/2)*(a-1)) (U+(J+J/2)*s)
  Nat.blt (((2*a-1)*(2130706434*s))*(179506*179506)+r*(d*d))
    ((cap a s+1)*(179506*179506))

private theorem caseA_rat_lt {hi B J U a s : ℕ} {cap : ℕ → ℕ → ℕ}
    (hblt : check88 hi B J U cap a s = true) :
    (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      (((Jet88.rate (a-1) s (B+(J+J/2)*(a-1)) (U+(J+J/2)*s) : ℕ) : ℚ)) *
        Jet88.price (Fintype.card I) (131071 + hi) 179506 ^ 2 <
      ((cap a s + 1 : ℕ) : ℚ) := by
  unfold check88 at hblt
  dsimp only at hblt
  have hnat := Nat.blt_eq.mp hblt
  have hrat : ((((2 * a - 1) * (2130706434 * s)) * (179506 * 179506) +
      (Jet88.rate (a-1) s (B+(J+J/2)*(a-1)) (U+(J+J/2)*s)) *
        ((262144 * (131072 + hi)) * (262144 * (131072 + hi))) : ℕ) : ℚ) <
      (((cap a s + 1) * (179506 * 179506) : ℕ) : ℚ) := by exact_mod_cast hnat
  rw [price_eq_hi]
  have hp : p + 1 = 2130706434 := by decide
  rw [hp]
  have hd : (0 : ℚ) < (179506 : ℚ) * 179506 := by norm_num
  rw [← mul_lt_mul_iff_left₀ hd]
  push_cast at hrat ⊢
  linarith

private theorem caseB_rat_lt {a s : ℕ} {cap : ℕ → ℕ → ℕ}
    (hblt : checkCaseB2428 cap a s = true) :
    (((2 * a - 1) * ((p + 1) * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2 : ℕ) : ℚ) +
      ((((2 * a * s) ^ 2 + a ^ 2 : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133740 179506 +
      (((((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3 : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133740 179506 ^ 2 <
      ((cap a s + 1 : ℕ) : ℚ) := by
  unfold checkCaseB2428 at hblt
  dsimp only at hblt
  have hnat := Nat.blt_eq.mp hblt
  have hrat : ((((2 * a - 1) * (2130706434 * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2) *
        (179506 * 179506) +
      ((2 * a * s) ^ 2 + a ^ 2) * (70118277120 * 179506) +
      (((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3) *
        (70118277120 * 70118277120) : ℕ) : ℚ) <
      (((cap a s + 1) * (179506 * 179506) : ℕ) : ℚ) := by exact_mod_cast hnat
  rw [price_eq_133499]
  have hp : p + 1 = 2130706434 := by decide
  rw [hp]
  have hd : (0 : ℚ) < (179506 : ℚ) * 179506 := by norm_num
  rw [← mul_lt_mul_iff_left₀ hd]
  push_cast at hrat ⊢
  linarith


structure Source where
  m : ℕ
  b : ℕ
  j : ℕ
  slots : ℕ
  ord : ℕ
  deg : ℕ
  pm : ℕ
  extra : ℕ
  peel : ℕ

structure Sound (x : Source) : Prop where
  c : sumSlots2 x.b x.j = x.slots
  o : sumOrd2 x.b x.j = x.ord
  d : sumDeg2 x.b x.j = x.deg
  pm : moment89 x.b x.j = x.pm
  extra : extra91 x.b x.j = x.extra
  peel : peelLB 2 x.m x.b x.j = x.peel
  w : x.b * (131071-2412) < x.m * 179506
  small : x.j < p

/-- Cost per pole after the first seven high probes on each jet are
read in Taylor coordinates. The excess rows cost the original area. -/
def charge91 (x : Source) (u : ℕ) : ℕ :=
  Oct86.area3 u (u-59) (u-59) * x.extra + (u-59+1) * x.pm

def check (x : Source) (u a l s : ℕ) (cap : ℕ → ℕ → ℕ) : Bool :=
  let bill := debit x.b x.j u a l
  supplyAt 2412 u x.slots x.ord x.deg (charge91 x u) bill x.peel x.m &&
  supplyAt 2669 u x.slots x.ord x.deg (charge91 x u) bill x.peel x.m &&
  check88 2669 x.b x.j u cap a s && checkCaseB2428 cap a s

theorem strong {x : Source} (good : Sound x) {U a l s : ℕ} {cap : ℕ → ℕ → ℕ}
    (ok : check x U a l s cap = true)
    {u del} {M : P1.ModelAt 34203 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179506 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2412 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2669)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs55 : s ≤ 55)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (lower : l ≤ seedDegree G) (hseed : seedDegree G ≤ s)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ cap a s := by

  unfold check at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨lft,rgt⟩,okA⟩,okB⟩ := ok
  by_cases hJ : jacDet G = 0
  · exact cap_nat_of_rat_lt
      (caseB_zero_card_le_gen F sub hhi ha2 ha7 hs1 hs55 hprime hslope hjet hseed hJ hzeros)
      (caseB_rat_lt okB)
  let h := M.overhead.toNat
  let word := word91 M
  have hw : rawWidthCond2 h x.b x.j (x.m * 179506 - 1) := by
    intro q hq r _
    have hmul := (Nat.mul_le_mul hq (Nat.sub_le_sub_left hlo 131071)).trans_lt good.w
    dsimp [h] at *;omega
  have hge := evaluated2_sum_ge_clip87 (hpos := by omega)
    (hchar := by change M.overhead.toNat < 2130706433; omega) (hhi := by omega) Crt word (m := x.m) (U := U) (Nat.sub_le U 59) hw
  have hvol := rawSlotVolume2_eq hw
  have plus := Nat.sub_add_cancel (show 1 ≤ x.m * 179506 by have := good.w;omega)
  rw [good.c,good.o,good.d,plus] at hvol
  rw [Nat.mul_comm (131071-h),Nat.mul_comm (x.m * 179506)] at hvol
  have vol := Nat.eq_sub_of_add_eq hvol
  dsimp only [h] at vol
  rw [good.peel,good.pm,good.extra,vol,show Fintype.card I = 262144 from Fintype.card_fin (2^18),plus] at hge
  have hlt : 3 * h * debit x.b x.j U a l <
      ∑ k ∈ Finset.range (x.m * 179506), Module.finrank FX (evaluated2 Crt word x.m x.b x.j U k) := by
    have hs := supply_forall_of_endpoints (by decide : 2669 ≤ 131071) lft rgt h hlo hhi
    unfold charge91 at hs
    rw [Nat.mul_left_comm ((Oct86.area3 U (U-59) (U-59))) 262144 x.peel] at hs
    dsimp only [h] at *;omega
  exact cap_nat_of_rat_lt (caseA_zero_card_le_88 le_rfl F sub Crt hhi hnoPole
    (fun γ m => hres γ (sub m)) ha2 ha7 hs1 hs55 hprime hslope hjet hseed
    (escape good.small Crt word hlt hprime hslope hJ hjet.ge lower) hzeros) (caseA_rat_lt okA)

open Koala6980.Numbers
def src49 : Source := ⟨49,67,19,6435,78430,245135,7296046,794,93995⟩
theorem ok49 : Sound src49 := ⟨sumSlots2_67_19,sumOrd2_67_19,sumDeg2_67_19,by decide +kernel,by decide +kernel,peel_49,by decide,by decide⟩
def src44 : Source := ⟨44,60,17,4725,51420,161160,4216670,710,62325⟩
theorem ok44 : Sound src44 := ⟨sumSlots2_60_17,sumOrd2_60_17,sumDeg2_60_17,by decide +kernel,by decide +kernel,peel_44,by decide,by decide⟩
def src53 : Source := ⟨53,72,21,8250,111232,338866,10890543,878,130679⟩
theorem ok53 : Sound src53 := ⟨sumSlots2_72_21,sumOrd2_72_21,sumDeg2_72_21,by decide +kernel,by decide +kernel,peel_53,by decide,by decide⟩
def src41 : Source := ⟨41,56,15,3564,34188,112728,2749574,626,44172⟩
theorem ok41 : Sound src41 := ⟨sumSlots2_56_15,sumOrd2_56_15,sumDeg2_56_15,by decide +kernel,by decide +kernel,peel_41,by decide,by decide⟩
end Koala6993.Tail93
