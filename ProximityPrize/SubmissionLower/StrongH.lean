import ProximityPrize.SubmissionLower.Band78_O2SmallDegen
import ProximityPrize.SubmissionLower.ExtraH
import ProximityPrize.SubmissionLower.PriceO2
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

open K1_14 (Equation atX)
open Research6966.NonlinearMarkRows (evaluate)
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


def checkH (x : Source) (U a l : ℕ) : Bool :=
  let bill := debit x.b x.j U a l
  decide (40 ≤ x.b ∧ 10 ≤ x.j ∧ x.b * (131071 - 2407) < x.m * 179526) &&
  supplyAt 2407 U x.slots x.ord x.deg x.pm bill x.peel x.m &&
  supplyAt 2599 U x.slots x.ord x.deg x.pm bill x.peel x.m

theorem strongH {x : Source} (good : Sound x) {U a l s : ℕ}
    (ok : checkH x U a l = true)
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
    ∃ (S : Finset K) (H : Equation), S ⊆ T ∧ ((T \ S).card : ℚ) ≤ extra a s ∧
      H ≠ 0 ∧ H.natDegree ≤ x.b+(x.j+x.j/2)*(a-1) ∧
      (∀ i, (H.coeff i).totalDegree ≤ U+(x.j+x.j/2)*s) ∧
      ∀ γ ∈ S, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by

  unfold checkH at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hb,hj,hwidth⟩,lft⟩,rgt⟩ := ok
  by_cases hJ : jacDet G = 0
  · obtain ⟨S,H,hS,hc,hne,hdeg,hs,he⟩ :=
      caseB_rowH F sub hhi ha2 ha7 hs1 hs74 hprime hslope hjet hseed hJ hzeros
    have hd : a + 2 ≤ x.j + x.j/2 := by omega
    exact ⟨S,H,hS,hc,hne,hdeg.trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hd)),
      fun i => (hs i).trans ((Nat.mul_le_mul_right _ hd).trans (Nat.le_add_left _ _)),he⟩
  let h := M.overhead.toNat
  let word := fun i => algebraMap K L (M.word i)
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

  obtain ⟨H,hne,hdeg,hs,he⟩ := caseA_rowH (hi := 2599) le_rfl F sub Crt hhi hnoPole
    (fun γ m => hres γ (sub m)) ha2 hprime hslope hjet hseed
    (escape good.small Crt word hlt hprime hslope hJ hjet.ge lower) hzeros
  exact ⟨T,H,Finset.Subset.refl _,by simpa using extra_nonneg a s,hne,hdeg,hs,he⟩

#print axioms strongH
end Koala6980.Filtration
