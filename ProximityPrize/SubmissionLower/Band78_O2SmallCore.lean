import ProximityPrize.SubmissionLower.Band78_O2SmallDegen

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-!
# Shared 4-Bank ExactPeelRankD2 Order-2 Small-Seed Closure (`Band78_O2SmallCore`)

Shared across all near-band windows `[lo, hi] ⊆ [2397, 2703]` at `A = 179497`.
Combines the 4 parametric Case A banks `(56, 77, 21)`, `(60, 82, 23)`, `(68, 93, 25)`,
`(78, 107, 29)` (`Band78_O2SmallSubst`) with Case B (`Band78_O2SmallDegen` at `D = 133774`)
into a single computable checker `checkAll4` + `seed_zero_card_le_4bank`.
-/

namespace Koala6978.Band78.Order2Small

open K1 (K I p)
open K1_14 (Jet jetAt triangle)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Research6966
open _root_.Research6969
open Koala6971.Order2 (jacDet)

/-! ### Linear-in-`t` Endpoint Transfer for Order-2 Supply Inequalities -/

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
  let tr := triangle U
  Nat.blt (3 * t * tr * jbc)
    (tr * (slots * (m * 179497) + sord - sdeg * (131071 - t)) -
      (tr * (262144 * peel) + 2 * t * (U + 1) * pm))

def checkSupply56 (lo hi U : ℕ) : Bool :=
  supplyAt lo U 8910 120362 388366 19678450 90662 148302 56 &&
  supplyAt hi U 8910 120362 388366 19678450 90662 148302 56

def checkSupply60 (lo hi U : ℕ) : Bool :=
  supplyAt lo U 11154 165126 519428 27987102 124228 199368 60 &&
  supplyAt hi U 11154 165126 519428 27987102 124228 199368 60

def checkSupply68 (lo hi U : ℕ) : Bool :=
  supplyAt lo U 14833 239239 779688 47679996 179907 301847 68 &&
  supplyAt hi U 14833 239239 779688 47679996 179907 301847 68

def checkSupply78 (lo hi U : ℕ) : Bool :=
  supplyAt lo U 22440 420520 1358440 95474200 315800 520200 78 &&
  supplyAt hi U 22440 420520 1358440 95474200 315800 520200 78

def checkCaseA (hi B J U : ℕ) (cap : ℕ → ℕ → ℕ) (a s : ℕ) : Bool :=
  let numR := 2 * 262144 * (131071 + hi)
  let Kdeg := J + J / 2
  Nat.blt
    (((2 * a - 1) * (2130706434 * s)) * (179497 * 179497) +
      ((B + Kdeg * (a - 1)) * s ^ 2 + 2 * (U + Kdeg * s) * (a - 1) * s) * (numR * numR))
    ((cap a s + 1) * (179497 * 179497))

def checkCaseB2428 (cap : ℕ → ℕ → ℕ) (a s : ℕ) : Bool :=
  let numR := 70136102912
  Nat.blt
    (((2 * a - 1) * (2130706434 * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2) *
        (179497 * 179497) +
      ((2 * a * s) ^ 2 + a ^ 2) * (numR * 179497) +
      (((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3) * (numR * numR))
    ((cap a s + 1) * (179497 * 179497))

def checkAll4 (lo hi U56 U60 U68 U78 : ℕ) (cap : ℕ → ℕ → ℕ) : Bool :=
  checkSupply56 lo hi U56 && checkSupply60 lo hi U60 &&
  checkSupply68 lo hi U68 && checkSupply78 lo hi U78 &&
  (List.range 6).all fun da =>
    (List.range 55).all fun ds =>
      let a := da + 2
      let s := ds + 1
      (checkCaseA hi 77 21 U56 cap a s ||
       checkCaseA hi 82 23 U60 cap a s ||
       checkCaseA hi 93 25 U68 cap a s ||
       checkCaseA hi 107 29 U78 cap a s) &&
      checkCaseB2428 cap a s

private theorem supply_forall_of_endpoints {lo hi U slots sord sdeg pm jbc peel m : ℕ}
    (hhiD : hi ≤ 131071)
    (hL : supplyAt lo U slots sord sdeg pm jbc peel m = true)
    (hR : supplyAt hi U slots sord sdeg pm jbc peel m = true) :
    ∀ t, lo ≤ t → t ≤ hi →
      3 * t * triangle U * jbc <
        triangle U * (slots * (m * 179497) + sord - sdeg * (131071 - t)) -
          (triangle U * (262144 * peel) + 2 * t * (U + 1) * pm) := by
  intro t hlo hhi
  have hLn := Nat.blt_eq.mp hL
  have hRn := Nat.blt_eq.mp hR
  have h1 : (3 * triangle U * jbc + 2 * (U + 1) * pm) * lo + 0 <
      triangle U * (slots * (m * 179497) + sord) - (triangle U * sdeg) * (131071 - lo) -
        triangle U * (262144 * peel) := by
    have hmulL : triangle U * (slots * (m * 179497) + sord - sdeg * (131071 - lo)) =
        triangle U * (slots * (m * 179497) + sord) - (triangle U * sdeg) * (131071 - lo) := by
      rw [Nat.mul_sub, Nat.mul_assoc]
    rw [hmulL] at hLn
    have hrew : (3 * triangle U * jbc + 2 * (U + 1) * pm) * lo + 0 =
        3 * lo * triangle U * jbc + 2 * lo * (U + 1) * pm := by ring
    rw [hrew]; omega
  have h2 : (3 * triangle U * jbc + 2 * (U + 1) * pm) * hi + 0 <
      triangle U * (slots * (m * 179497) + sord) - (triangle U * sdeg) * (131071 - hi) -
        triangle U * (262144 * peel) := by
    have hmulR : triangle U * (slots * (m * 179497) + sord - sdeg * (131071 - hi)) =
        triangle U * (slots * (m * 179497) + sord) - (triangle U * sdeg) * (131071 - hi) := by
      rw [Nat.mul_sub, Nat.mul_assoc]
    rw [hmulR] at hRn
    have hrew : (3 * triangle U * jbc + 2 * (U + 1) * pm) * hi + 0 =
        3 * hi * triangle U * jbc + 2 * hi * (U + 1) * pm := by ring
    rw [hrew]; omega
  have ht := linear_supply_on_interval hlo hhi _ 0 _ _ _ h1 h2 hhiD
  have hmulT : triangle U * (slots * (m * 179497) + sord - sdeg * (131071 - t)) =
      triangle U * (slots * (m * 179497) + sord) - (triangle U * sdeg) * (131071 - t) := by
    rw [Nat.mul_sub, Nat.mul_assoc]
  rw [hmulT]
  have hrew : (3 * triangle U * jbc + 2 * (U + 1) * pm) * t + 0 =
      3 * t * triangle U * jbc + 2 * t * (U + 1) * pm := by ring
  rw [hrew] at ht
  omega

private theorem price_eq_hi (hi : ℕ) :
    MarkedAdaptive.price (Fintype.card I) (131071 + hi) 179497 =
      ((2 * 262144 * (131071 + hi) : ℕ) : ℚ) / (179497 : ℚ) := by
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  unfold MarkedAdaptive.price
  push_cast; ring

private theorem price_eq_133499 :
    MarkedAdaptive.price (Fintype.card I) 133774 179497 = (70136102912 : ℚ) / (179497 : ℚ) := by
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  unfold MarkedAdaptive.price
  norm_num

private theorem cap_nat_of_rat_lt {n cap : ℕ} {rhs : ℚ}
    (h1 : (n : ℚ) ≤ rhs) (h2 : rhs < ((cap + 1 : ℕ) : ℚ)) : n ≤ cap := by
  have hlt : (n : ℚ) < ((cap + 1 : ℕ) : ℚ) := h1.trans_lt h2
  have hltN : n < cap + 1 := by exact_mod_cast hlt
  omega

private theorem caseA_rat_lt {hi B J U a s : ℕ} {cap : ℕ → ℕ → ℕ}
    (hblt : checkCaseA hi B J U cap a s = true) :
    (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      ((((B + (J + J / 2) * (a - 1)) * s ^ 2 +
          2 * (U + (J + J / 2) * s) * (a - 1) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) (131071 + hi) 179497 ^ 2 <
      ((cap a s + 1 : ℕ) : ℚ) := by
  unfold checkCaseA at hblt
  dsimp only at hblt
  have hnat := Nat.blt_eq.mp hblt
  have hrat : ((((2 * a - 1) * (2130706434 * s)) * (179497 * 179497) +
      ((B + (J + J / 2) * (a - 1)) * s ^ 2 + 2 * (U + (J + J / 2) * s) * (a - 1) * s) *
        ((2 * 262144 * (131071 + hi)) * (2 * 262144 * (131071 + hi))) : ℕ) : ℚ) <
      (((cap a s + 1) * (179497 * 179497) : ℕ) : ℚ) := by exact_mod_cast hnat
  rw [price_eq_hi]
  have hp : p + 1 = 2130706434 := by decide
  rw [hp]
  have hd : (0 : ℚ) < (179497 : ℚ) * 179497 := by norm_num
  rw [← mul_lt_mul_iff_left₀ hd]
  push_cast at hrat ⊢
  linarith

private theorem caseB_rat_lt {a s : ℕ} {cap : ℕ → ℕ → ℕ}
    (hblt : checkCaseB2428 cap a s = true) :
    (((2 * a - 1) * ((p + 1) * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2 : ℕ) : ℚ) +
      ((((2 * a * s) ^ 2 + a ^ 2 : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133774 179497 +
      (((((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3 : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133774 179497 ^ 2 <
      ((cap a s + 1 : ℕ) : ℚ) := by
  unfold checkCaseB2428 at hblt
  dsimp only at hblt
  have hnat := Nat.blt_eq.mp hblt
  have hrat : ((((2 * a - 1) * (2130706434 * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2) *
        (179497 * 179497) +
      ((2 * a * s) ^ 2 + a ^ 2) * (70136102912 * 179497) +
      (((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3) *
        (70136102912 * 70136102912) : ℕ) : ℚ) <
      (((cap a s + 1) * (179497 * 179497) : ℕ) : ℚ) := by exact_mod_cast hnat
  rw [price_eq_133499]
  have hp : p + 1 = 2130706434 := by decide
  rw [hp]
  have hd : (0 : ℚ) < (179497 : ℚ) * 179497 := by norm_num
  rw [← mul_lt_mul_iff_left₀ hd]
  push_cast at hrat ⊢
  linarith

/-- **Universal 4-Bank Order-2 Small-Seed Bound on `[lo, hi] ⊆ [2397, 2703]`**:
verified in one `decide +kernel` call to `checkAll4 lo hi U56 U60 U68 U78 cap = true`. -/
theorem seed_zero_card_le_4bank {lo hi U56 U60 U68 U78 : ℕ} {cap : ℕ → ℕ → ℕ}
    (hlo0 : 2401 ≤ lo) (hhi0 : hi ≤ 2703)
    (hcheck : checkAll4 lo hi U56 U60 U68 U78 cap = true)
    {u del} {M : P1.ModelAt 34221 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179497 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : lo ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ hi)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs55 : s ≤ 55)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ cap a s := by
  unfold checkAll4 checkSupply56 checkSupply60 checkSupply68 checkSupply78 at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨h56L, h56R⟩, ⟨h60L, h60R⟩⟩, ⟨h68L, h68R⟩⟩, ⟨h78L, h78R⟩⟩, htbl⟩ := hcheck
  have hcell := htbl (a - 2) (List.mem_range.mpr (by omega)) (s - 1) (List.mem_range.mpr (by omega))
  have hae : a - 2 + 2 = a := by omega
  have hse : s - 1 + 1 = s := by omega
  simp only [hae, hse, Bool.and_eq_true, Bool.or_eq_true] at hcell
  by_cases hJ : jacDet G = 0
  · exact cap_nat_of_rat_lt
      (caseB_zero_card_le_gen F sub (hhi.trans hhi0) ha2 ha7 hs1 (hs55.trans (by decide)) hprime hslope hjet hseed hJ hzeros)
      (caseB_rat_lt hcell.2)
  · have hhiD : hi ≤ 131071 := by omega
    have hresT : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ) := fun γ hγ => hres γ (sub hγ)
    rcases hcell.1 with ((hA56 | hA60) | hA68) | hA78
    · exact cap_nat_of_rat_lt
        (caseA_zero_card_le_param hhi0 F sub Crt hhi hnoPole hresT ha2 ha7 hs1 (hs55.trans (by decide)) hprime hslope hjet hseed
          (escape_56_param hlo0 hhi0 hlo hhi (supply_forall_of_endpoints hhiD h56L h56R) Crt _ G hJ) hzeros)
        (caseA_rat_lt hA56)
    · exact cap_nat_of_rat_lt
        (caseA_zero_card_le_param hhi0 F sub Crt hhi hnoPole hresT ha2 ha7 hs1 (hs55.trans (by decide)) hprime hslope hjet hseed
          (escape_60_param hlo0 hhi0 hlo hhi (supply_forall_of_endpoints hhiD h60L h60R) Crt _ G hJ) hzeros)
        (caseA_rat_lt hA60)
    · exact cap_nat_of_rat_lt
        (caseA_zero_card_le_param hhi0 F sub Crt hhi hnoPole hresT ha2 ha7 hs1 (hs55.trans (by decide)) hprime hslope hjet hseed
          (escape_68_param hlo0 hhi0 hlo hhi (supply_forall_of_endpoints hhiD h68L h68R) Crt _ G hJ) hzeros)
        (caseA_rat_lt hA68)
    · exact cap_nat_of_rat_lt
        (caseA_zero_card_le_param hhi0 F sub Crt hhi hnoPole hresT ha2 ha7 hs1 (hs55.trans (by decide)) hprime hslope hjet hseed
          (escape_78_param hlo0 hhi0 hlo hhi (supply_forall_of_endpoints hhiD h78L h78R) Crt _ G hJ) hzeros)
        (caseA_rat_lt hA78)

end Koala6978.Band78.Order2Small
