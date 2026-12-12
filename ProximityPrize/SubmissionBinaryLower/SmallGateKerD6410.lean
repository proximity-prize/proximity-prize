import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallLabels6407
import ProximityPrize.SubmissionBinaryLower.MixedTotalRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.H16TotalProfiles6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410BoostedTicket

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402HardFactor B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear
open B6407MixedTotal (three regular_capture_cleared)
open B6407GateOrdinary (count)
open B6407HybridP64 (BadOn6407 linePow eval_linePow)
open B6401FactorBound (G_val)
open P64LineOrder (lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def weight (m b n₃ : ℕ) : ℕ := 2*(m*1481386+b*n₃)-1

noncomputable def depth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (m b : ℕ) (i : I) : ℕ :=
  m+if i∈three f then b else 0

def localCost (m s q T H k : ℕ) : ℤ :=
  (rankKerD m s:ℤ)*(T+1)-q*localMoment m s-
    ((rankKerD (m-k) (s-1):ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) (s-1))

def groupedCost (m s b q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := localCost m s q T H 2
  2097152*c+n₀*(localCost m s q T H 0-c)+n₁*(localCost m s q T H 1-c)+
    n₃*(localCost (m+b) s q T H 3-c)

theorem cost_grouped {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (m s b T H : ℕ) (kcap : ∀ i,f.k i≤3) :
    (∑ i,localCost (depth f m b i) s q T H (f.k i)) =
      groupedCost m s b q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  classical
  let c := localCost m s q T H 2
  have term (i : I) :
      localCost (depth f m b i) s q T H (f.k i) =
      c+(if f.k i=0 then localCost m s q T H 0-c else 0)+
        (if f.k i=1 then localCost m s q T H 1-c else 0)+
        (if f.k i=3 then localCost (m+b) s q T H 3-c else 0) := by
    have h := kcap i
    interval_cases k : f.k i <;> simp [depth,three,k,c]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedCost,c]
  rfl

def Surplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (m s b J T : ℕ) : Prop :=
  let H := mixed q f.F
  let W := weight m b (three f).card
  (∑ i,Fintype.card (Seeds (depth f m b i) s q T))+
    Fintype.card (TotalSlots wY (W-f.WF) (s-1) q (T-H) (J-5)) <
    Fintype.card (TotalSlots wY W s q T J)+
    ∑ i,Fintype.card (Seeds (depth f m b i-f.k i) (s-1) q (T-H))

theorem surplus_of_linear {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (m s b J T : ℕ) (kern : ∀ i,f.k i≤3) (height : mixed q f.F≤T)
    (loc : q*(s+2*(m+b))≤T-mixed q f.F+1)
    (sourceRoom : wY*J≤weight m b (three f).card)
    (cofactorRoom : wY*(J-5)≤weight m b (three f).card-f.WF)
    (budget : let H := mixed q f.F; let W := weight m b (three f).card
      (linearDimension wY (W-f.WF) (s-1) q (T-H) (J-5) 2:ℤ)+
        2*groupedCost m s b q T H (count f.k 0) (count f.k 1) (count f.k 3) <
      (linearDimension wY W s q T J 1:ℤ)) :
    Surplus f m s b J T := by
  classical
  let H := mixed q f.F
  let W := weight m b (three f).card
  have depthLe (i : I) : depth f m b i≤m+b := by
    unfold depth
    split_ifs <;> omega
  have eq (i : I) :
      localCost (depth f m b i) s q T H (f.k i)=
        (Fintype.card (Seeds (depth f m b i) s q T):ℤ)-
          Fintype.card (Seeds (depth f m b i-f.k i) (s-1) q (T-H)) := by
    have a := Nat.mul_le_mul_left q (show s+2*depth f m b i≤s+2*(m+b) by have := depthLe i; omega)
    have b₀ := Nat.mul_le_mul_left q (show s-1+2*(depth f m b i-f.k i)≤s+2*(m+b) by have := depthLe i; omega)
    have r := seeds_exact (depth f m b i) s q T (a.trans (loc.trans (by omega)))
    have r' := seeds_exact (depth f m b i-f.k i) (s-1) q (T-H) (b₀.trans loc)
    have ht : H≤T := height
    unfold localCost
    zify [ht] at r r'
    omega
  have lower := (linearDimension_bounds wY W s q T J (by decide) sourceRoom).1
  have upper := (linearDimension_bounds wY (W-f.WF) (s-1) q (T-H) (J-5) (by decide) cofactorRoom).2
  dsimp only at budget
  rw [←cost_grouped f m s b T H kern] at budget
  simp only [eq,Finset.sum_sub_distrib,←Nat.cast_sum] at budget
  dsimp only [W,H] at lower upper budget
  unfold Surplus
  dsimp only
  omega

theorem labels_of_surplus {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (m s b J T Wmax Hmax Gmax cap : ℕ) (witness : B6407IntFarkas.CapWitness)
    (hm : 0<m) (hs : 1≤s) (height : mixed q f.F≤T)
    (kcap : ∀ i,f.k i≤3) (surplus : Surplus f m s b J T)
    (weightCap : weight m b (three f).card+s*(f.WF-(wY-1))≤Wmax)
    (seedCap : T+s*mixed q f.F≤Hmax)
    (price : B6410CapSound.allowance m (J+4*s) Wmax (s*Gmax) q Hmax cap witness=true)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481386≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤(Gmax:ℤ)) :
    S.card≤cap := by
  classical
  let H := mixed q f.F
  let W := weight m b (three f).card
  have budget := surplus
  unfold Surplus at budget
  rw [←f.fw] at budget
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩ := regular_capture_cleared
    (R:=Fin 0) (w:=wY) (W:=W) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H) (J:=J)
    (by decide) hs height BinaryIRSProfile.domain (linePow u₀ u₁ q)
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (depth f m b) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) m 0 b 1481386 hm (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W,weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using budget)
  simp only [Fintype.card_fin,zero_mul] at exc
  have emp : E=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have root (z : K) (hz : z∈S) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 :=
    roots z (by simp [emp]) (P z) (Az z) (deg z hz) (van z hz)
      (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
  have wt' : weightedSupportDegree Q wY≤W+s*(f.WF-(wY-1)) := by simpa using wt
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        (2*m:ℤ)*((Az z).card-1481386)≤(s*Gmax:ℕ) := by
    have site (i : I) :
        (2*m:ℤ)+(if i∈three f then (2*b:ℤ) else 0)+(s:ℤ)*B6402ResidualGap.charge (f.k i)≤
          lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
      have o : resultantOrder (depth f m b i) (f.k i) s≤
          lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        simpa using ord i
      have k := kcap i
      unfold resultantOrder depth at o
      unfold B6402ResidualGap.charge
      rw [min_eq_left k]
      by_cases hi : i∈three f <;> simp only [hi,ite_true,ite_false,add_zero] at o ⊢ <;>
        interval_cases h : f.k i <;> simp [h] at o ⊢ <;> omega
    have sumL := Finset.sum_le_sum (fun i (_ : i∈Az z) => site i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
      Finset.sum_const,Finset.sum_const,←Finset.mul_sum] at sumL
    simp only [nsmul_eq_mul] at sumL
    have cg : (f.WF : ℤ) - (1048574 : ℤ) - ∑ i ∈ Az z, (B6402ResidualGap.charge (f.k i) : ℤ) =
        G_val f.WF f.k (Az z) := by
      have hterm (i : I) : (B6402ResidualGap.charge (f.k i) : ℤ) =
          (if f.k i = 0 then (-1 : ℤ) else 0) + (if f.k i = 1 then 1 else 0) +
          (if f.k i = 2 then 3 else 0) + (if 3 ≤ f.k i then 5 else 0) := by
        have hk := kcap i
        interval_cases h : f.k i <;> simp [B6402ResidualGap.charge, h]
      have hsum : (∑ i ∈ Az z, (B6402ResidualGap.charge (f.k i) : ℤ)) =
          -((Az z).filter fun i => f.k i = 0).card + ((Az z).filter fun i => f.k i = 1).card +
          3 * ((Az z).filter fun i => f.k i = 2).card + 5 * ((Az z).filter fun i => 3 ≤ f.k i).card := by
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const_zero, add_zero]
        ring
      unfold G_val
      rw [hsum]
      push_cast
      rw [show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide]
      ring
    have gg := gap z hz
    rw [←cg] at gg
    set t3 : ℕ := (three f).card
    have pos : 1≤2*(m*1481386+b*t3) := by
      have h1 : 1 ≤ m * 1481386 := Nat.mul_pos hm (by decide)
      have h2 : 1 ≤ m * 1481386 + b * t3 := h1.trans (Nat.le_add_right _ _)
      exact h2.trans (Nat.le_mul_of_pos_left _ (by decide))
    have intW := Int.ofNat_le.mpr wt'
    have hfl : wY - 1 ≤ f.WF := f.lower
    have hWeq : (W : ℤ) = 2 * ((m : ℤ) * 1481386 + (b : ℤ) * t3) - 1 := by
      change ((2 * (m * 1481386 + b * t3) - 1 : ℕ) : ℤ) = _
      rw [Nat.cast_sub pos]
      push_cast
      ring
    push_cast [Nat.cast_sub hfl] at intW
    rw [hWeq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at intW
    push_cast at sumL ⊢
    nlinarith only [sumL,intW,mul_le_mul_of_nonneg_left gg (Int.natCast_nonneg s)]
  exact_mod_cast B6410CapSound.priced_labels u₀ u₁ m (J+4*s) Hmax Wmax (s*Gmax) q cap witness hq price
    Q qn (wt'.trans weightCap) qd (fun j a => (zcap j a).trans seedCap) S P Az deg root many agree bad deficit

theorem payment_of_surplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (m s b J T Wmax Hmax Gmax cap : ℕ) (witness : B6407IntFarkas.CapWitness)
    (hm : 0<m) (hs : 1≤s) (height : mixed q f.F≤T)
    (kcap : ∀ i,f.k i≤3) (surplus : Surplus f m s b J T)
    (weightCap : weight m b (three f).card+s*(f.WF-(wY-1))≤Wmax)
    (seedCap : T+s*mixed q f.F≤Hmax)
    (price : B6410CapSound.allowance m (J+4*s) Wmax (s*Gmax) q Hmax cap witness=true)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481386≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤(Gmax:ℤ)) :
    B6407NativeLabelAssembly.FamilyPayment u₀ u₁ q S P Az cap := by
  classical
  let H := mixed q f.F
  let W := weight m b (three f).card
  have budget := surplus
  unfold Surplus at budget
  rw [←f.fw] at budget
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩ := regular_capture_cleared
    (R:=Fin 0) (w:=wY) (W:=W) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H) (J:=J)
    (by decide) hs height BinaryIRSProfile.domain (linePow u₀ u₁ q)
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (depth f m b) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) m 0 b 1481386 hm (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W,weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using budget)
  simp only [Fintype.card_fin,zero_mul] at exc
  have emp : E=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have root (z : K) (hz : z∈S) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 :=
    roots z (by simp [emp]) (P z) (Az z) (deg z hz) (van z hz)
      (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
  have wt' : weightedSupportDegree Q wY≤W+s*(f.WF-(wY-1)) := by simpa using wt
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        (2*m:ℤ)*((Az z).card-1481386)≤(s*Gmax:ℕ) := by
    have site (i : I) :
        (2*m:ℤ)+(if i∈three f then (2*b:ℤ) else 0)+(s:ℤ)*B6402ResidualGap.charge (f.k i)≤
          lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
      have o : resultantOrder (depth f m b i) (f.k i) s≤
          lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        simpa using ord i
      have k := kcap i
      unfold resultantOrder depth at o
      unfold B6402ResidualGap.charge
      rw [min_eq_left k]
      by_cases hi : i∈three f <;> simp only [hi,ite_true,ite_false,add_zero] at o ⊢ <;>
        interval_cases h : f.k i <;> simp [h] at o ⊢ <;> omega
    have sumL := Finset.sum_le_sum (fun i (_ : i∈Az z) => site i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
      Finset.sum_const,Finset.sum_const,←Finset.mul_sum] at sumL
    simp only [nsmul_eq_mul] at sumL
    have cg : (f.WF : ℤ) - (1048574 : ℤ) - ∑ i ∈ Az z, (B6402ResidualGap.charge (f.k i) : ℤ) =
        G_val f.WF f.k (Az z) := by
      have hterm (i : I) : (B6402ResidualGap.charge (f.k i) : ℤ) =
          (if f.k i = 0 then (-1 : ℤ) else 0) + (if f.k i = 1 then 1 else 0) +
          (if f.k i = 2 then 3 else 0) + (if 3 ≤ f.k i then 5 else 0) := by
        have hk := kcap i
        interval_cases h : f.k i <;> simp [B6402ResidualGap.charge, h]
      have hsum : (∑ i ∈ Az z, (B6402ResidualGap.charge (f.k i) : ℤ)) =
          -((Az z).filter fun i => f.k i = 0).card + ((Az z).filter fun i => f.k i = 1).card +
          3 * ((Az z).filter fun i => f.k i = 2).card + 5 * ((Az z).filter fun i => 3 ≤ f.k i).card := by
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const_zero, add_zero]
        ring
      unfold G_val
      rw [hsum]
      push_cast
      rw [show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide]
      ring
    have gg := gap z hz
    rw [←cg] at gg
    set t3 : ℕ := (three f).card
    have pos : 1≤2*(m*1481386+b*t3) := by
      have h1 : 1 ≤ m * 1481386 := Nat.mul_pos hm (by decide)
      have h2 : 1 ≤ m * 1481386 + b * t3 := h1.trans (Nat.le_add_right _ _)
      exact h2.trans (Nat.le_mul_of_pos_left _ (by decide))
    have intW := Int.ofNat_le.mpr wt'
    have hfl : wY - 1 ≤ f.WF := f.lower
    have hWeq : (W : ℤ) = 2 * ((m : ℤ) * 1481386 + (b : ℤ) * t3) - 1 := by
      change ((2 * (m * 1481386 + b * t3) - 1 : ℕ) : ℤ) = _
      rw [Nat.cast_sub pos]
      push_cast
      ring
    push_cast [Nat.cast_sub hfl] at intW
    rw [hWeq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at intW
    push_cast at sumL ⊢
    nlinarith only [sumL,intW,mul_le_mul_of_nonneg_left gg (Int.natCast_nonneg s)]
  have ticket : B6407NativeLabelAssembly.SliceTicket u₀ u₁ q S P Az cap :=
    B6407NativeLabelAssembly.SliceTicket.lineOrder Q m (J+4*s) Hmax Wmax (s*Gmax) witness
      price qn qd (fun j a => (zcap j a).trans seedCap) (wt'.trans weightCap) root
      (fun z hz => by simpa only [B6407HybridP64.A, Nat.cast_ofNat] using deficit z hz)
  refine ⟨∅, 1, fun _ => S, fun _ => cap, fun _ => subset_rfl, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hz⟩)
  · simp

end ProximityPrize.SubmissionBinaryLower.B6410BoostedTicket
namespace ProximityPrize.SubmissionBinaryLower.B6410SmallGate

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6402PrimarySystem B6402SeedCoordinates B6407TotalDegree B6407MixedGradedShear B6410BoostedTicket
open B6407GateOrdinary (count)
open B6407MixedTotal (regular three)
open B6407HybridP64 (BadOn6407 linePow eval_linePow)
open B6401FactorBound (G_val)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-! ### Part A: O(1) Closed-Form Moment Proofs & Local-Rank Receipts -/
private theorem moments_proj_eq (w s n : ℕ) (m0 m1 m2 m3 : ℕ)
    (h0 : ((∑ d ∈ Finset.range n, gradeCount s d : ℕ) : ℤ) = m0)
    (h1 : ((∑ d ∈ Finset.range n, d * gradeCount s d : ℕ) : ℤ) = m1)
    (h2 : ((∑ d ∈ Finset.range n, gradeCharge w s d : ℕ) : ℤ) = m2)
    (h3 : ((∑ d ∈ Finset.range n, d * gradeCharge w s d : ℕ) : ℤ) = m3) :
    moments w s n = (m0, m1, m2, m3) := by
  have p1 : (moments w s n).1 = ∑ d ∈ Finset.range n, gradeCount s d :=
    map_sum (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) _ _
  have p2 : (moments w s n).2.1 = ∑ d ∈ Finset.range n, d * gradeCount s d :=
    map_sum ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ))) _ _
  have p3 : (moments w s n).2.2.1 = ∑ d ∈ Finset.range n, gradeCharge w s d :=
    map_sum ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  have p4 : (moments w s n).2.2.2 = ∑ d ∈ Finset.range n, d * gradeCharge w s d :=
    map_sum ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  apply Prod.ext
  · rw [p1]; exact Int.ofNat.inj h0
  apply Prod.ext
  · rw [p2]; exact Int.ofNat.inj h1
  apply Prod.ext
  · rw [p3]; exact Int.ofNat.inj h2
  · rw [p4]; exact Int.ofNat.inj h3

private theorem diag_lt (s d : ℕ) (h : d < s) : diagonalTop s d = d := by
  unfold diagonalTop; rw [min_eq_right (Nat.le_of_lt h), ite_eq_right (by omega), Nat.sub_zero]

private theorem diag_even (s k : ℕ) : diagonalTop s (s + 2 * k) = s := by
  unfold diagonalTop; rw [min_eq_left (by omega), ite_eq_right (by omega), Nat.sub_zero]

private theorem diag_odd (s k : ℕ) (_hs : 1 ≤ s) : diagonalTop s (s + 2 * k + 1) = s - 1 := by
  unfold diagonalTop; rw [min_eq_left (by omega), ite_eq_left (by omega)]

private theorem two_mul_tri (a : ℕ) : 2 * (a * (a + 1) / 2) = a * (a + 1) := by
  have h : 2 ∣ a * (a + 1) := by
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Nat.mul_div_cancel' h

private theorem charge_lt_int (w s d : ℕ) (hw : 1 ≤ w) (hd : d < s) :
    2 * (gradeCharge w s d : ℤ) = (2 * (w : ℤ) - 1) * (d : ℤ) * ((d : ℤ) + 1) := by
  unfold gradeCharge gradeCount
  rw [diag_lt s d hd]
  have hle : d * (d + 1) / 2 ≤ w * d * (d + 1) := by
    have h1 : d * (d + 1) / 2 ≤ d * (d + 1) := Nat.div_le_self _ _
    have h2 : d * (d + 1) ≤ w * d * (d + 1) := Nat.mul_le_mul_right (d + 1) (by nlinarith)
    exact h1.trans h2
  have ht := two_mul_tri d
  zify [hle] at *
  linarith

private theorem charge_even_int (w s k : ℕ) (hw : 1 ≤ w) :
    2 * (gradeCharge w s (s + 2 * k) : ℤ) =
      2 * (w : ℤ) * ((s : ℤ) + 2 * k) * ((s : ℤ) + 1) - (s : ℤ) * ((s : ℤ) + 1) := by
  unfold gradeCharge gradeCount
  rw [diag_even s k]
  have hle : s * (s + 1) / 2 ≤ w * (s + 2 * k) * (s + 1) := by
    have h1 : s * (s + 1) / 2 ≤ s * (s + 1) := Nat.div_le_self _ _
    have h2 : s * (s + 1) ≤ w * (s + 2 * k) * (s + 1) := Nat.mul_le_mul_right (s + 1) (by nlinarith)
    exact h1.trans h2
  have ht := two_mul_tri s
  zify [hle] at *
  linarith

private theorem charge_odd_int (w s k : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s) :
    2 * (gradeCharge w s (s + 2 * k + 1) : ℤ) =
      2 * (w : ℤ) * ((s : ℤ) + 2 * k + 1) * (s : ℤ) - ((s : ℤ) - 1) * (s : ℤ) := by
  unfold gradeCharge gradeCount
  rw [diag_odd s k hs, Nat.sub_add_cancel hs]
  have hle : (s - 1) * s / 2 ≤ w * (s + 2 * k + 1) * s := by
    have h1 : (s - 1) * s / 2 ≤ (s - 1) * s := Nat.div_le_self _ _
    have h2a : s - 1 ≤ w * (s + 2 * k + 1) := by
      calc s - 1 ≤ s + 2 * k + 1 := by omega
        _ = 1 * (s + 2 * k + 1) := by ring
        _ ≤ w * (s + 2 * k + 1) := Nat.mul_le_mul_right _ hw
    have h2 : (s - 1) * s ≤ w * (s + 2 * k + 1) * s := Nat.mul_le_mul_right s h2a
    exact h1.trans h2
  have ht : 2 * ((s - 1) * s / 2) = (s - 1) * s := by
    simpa [Nat.sub_add_cancel hs] using two_mul_tri (s - 1)
  zify [hle, hs] at *
  linarith

private theorem prefix_sums_int (w s L : ℕ) (hw : 1 ≤ w) (hL : L ≤ s) :
    2 * ((∑ d ∈ Finset.range L, gradeCount s d : ℕ) : ℤ) = (L : ℤ) * ((L : ℤ) + 1) ∧
    3 * ((∑ d ∈ Finset.range L, d * gradeCount s d : ℕ) : ℤ) = ((L : ℤ) - 1) * (L : ℤ) * ((L : ℤ) + 1) ∧
    6 * ((∑ d ∈ Finset.range L, gradeCharge w s d : ℕ) : ℤ) = (2 * (w : ℤ) - 1) * ((L : ℤ) - 1) * (L : ℤ) * ((L : ℤ) + 1) ∧
    24 * ((∑ d ∈ Finset.range L, d * gradeCharge w s d : ℕ) : ℤ) =
      (2 * (w : ℤ) - 1) * ((L : ℤ) - 1) * (L : ℤ) * ((L : ℤ) + 1) * (3 * (L : ℤ) - 2) := by
  induction L with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih (by omega)
    have hk : k < s := by omega
    have hgc : (gradeCount s k : ℤ) = (k : ℤ) + 1 := by
      unfold gradeCount; rw [diag_lt s k hk]; push_cast; ring
    have hch := charge_lt_int w s k hw hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h0, hgc]; push_cast; ring
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h1, Nat.cast_mul, hgc]; push_cast; ring
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h2]; push_cast; linarith
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h3, Nat.cast_mul]
      have hmul : 24 * ((k : ℤ) * (gradeCharge w s k : ℤ)) = 12 * (k : ℤ) * (2 * (gradeCharge w s k : ℤ)) := by ring
      rw [hmul, hch]; push_cast; ring

private theorem tail_pairs_sums_int (w s p : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s) :
    ((∑ d ∈ Finset.range (2 * p), gradeCount s (s + d) : ℕ) : ℤ) = (p : ℤ) * (2 * (s : ℤ) + 1) ∧
    ((∑ d ∈ Finset.range (2 * p), (s + d) * gradeCount s (s + d) : ℕ) : ℤ) =
      (p : ℤ) * (2 * (s : ℤ) * s + 2 * s) + (2 * (s : ℤ) + 1) * p * ((p : ℤ) - 1) ∧
    ((∑ d ∈ Finset.range (2 * p), gradeCharge w s (s + d) : ℕ) : ℤ) =
      (w : ℤ) * ((p : ℤ) * (2 * (s : ℤ) * s + 2 * s) + (2 * (s : ℤ) + 1) * p * ((p : ℤ) - 1)) - (p : ℤ) * s * s ∧
    6 * ((∑ d ∈ Finset.range (2 * p), (s + d) * gradeCharge w s (s + d) : ℕ) : ℤ) =
      3 * (2 * (w : ℤ) * ((2 * (s : ℤ) ^ 3 + 3 * s ^ 2 + s) * p + (4 * s ^ 2 + 4 * s) * p * ((p : ℤ) - 1)) -
        (2 * (s : ℤ) ^ 3 + s ^ 2 - s) * p - 2 * s ^ 2 * p * ((p : ℤ) - 1)) +
      2 * (w : ℤ) * (4 * (s : ℤ) + 2) * ((p : ℤ) - 1) * p * (2 * p - 1) := by
  induction p with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have step : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have gce : (gradeCount s (s + 2 * k) : ℤ) = (s : ℤ) + 1 := by
      unfold gradeCount; rw [diag_even s k]; push_cast; ring
    have gco : (gradeCount s (s + 2 * k + 1) : ℤ) = (s : ℤ) := by
      unfold gradeCount; rw [diag_odd s k hs, Nat.sub_add_cancel hs]
    have che := charge_even_int w s k hw
    have cho := charge_odd_int w s k hw hs
    have ha : s + (2 * k + 1) = s + 2 * k + 1 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, h0, ha, gce, gco]
      push_cast; ring
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, h1, ha,
          Nat.cast_mul, Nat.cast_mul, gce, gco]
      push_cast; ring
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, h2, ha]
      have h2sum : 2 * ((gradeCharge w s (s + 2 * k) : ℤ) + (gradeCharge w s (s + 2 * k + 1) : ℤ)) =
          2 * ((w : ℤ) * (((s : ℤ) + 2 * k) * ((s : ℤ) + 1) + ((s : ℤ) + 2 * k + 1) * (s : ℤ)) - (s : ℤ) * s) := by
        linarith
      push_cast; linarith
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, mul_add, mul_add, h3, ha,
          Nat.cast_mul, Nat.cast_mul]
      have hm1 : 6 * (((s + 2 * k : ℕ) : ℤ) * (gradeCharge w s (s + 2 * k) : ℤ)) =
          3 * ((s : ℤ) + 2 * k) * (2 * (gradeCharge w s (s + 2 * k) : ℤ)) := by push_cast; ring
      have hm2 : 6 * (((s + 2 * k + 1 : ℕ) : ℤ) * (gradeCharge w s (s + 2 * k + 1) : ℤ)) =
          3 * ((s : ℤ) + 2 * k + 1) * (2 * (gradeCharge w s (s + 2 * k + 1) : ℤ)) := by push_cast; ring
      rw [hm1, hm2, che, cho]; push_cast; ring

private theorem moments_closed_even (w s p m0 m1 m2 m3 : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s)
    (e0 : 2 * (m0 : ℤ) = (s : ℤ) * (s + 1) + 2 * ((p : ℤ) * (2 * s + 1)))
    (e1 : 3 * (m1 : ℤ) = ((s : ℤ) - 1) * s * (s + 1) + 3 * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)))
    (e2 : 6 * (m2 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) +
      6 * ((w : ℤ) * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)) - p * s * s))
    (e3 : 24 * (m3 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) * (3 * s - 2) +
      4 * (3 * (2 * (w : ℤ) * ((2 * s ^ 3 + 3 * s ^ 2 + s) * p + (4 * s ^ 2 + 4 * s) * p * (p - 1)) -
        (2 * s ^ 3 + s ^ 2 - s) * p - 2 * s ^ 2 * p * (p - 1)) +
      2 * (w : ℤ) * (4 * s + 2) * (p - 1) * p * (2 * p - 1))) :
    moments w s (s + 2 * p) = (m0, m1, m2, m3) := by
  obtain ⟨p0, p1, p2, p3⟩ := prefix_sums_int w s s hw le_rfl
  obtain ⟨t0, t1, t2, t3⟩ := tail_pairs_sums_int w s p hw hs
  apply moments_proj_eq
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith

private theorem moments_closed_odd (w s p m0 m1 m2 m3 : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s)
    (e0 : 2 * (m0 : ℤ) = (s : ℤ) * (s + 1) + 2 * ((p : ℤ) * (2 * s + 1)) + 2 * (s + 1))
    (e1 : 3 * (m1 : ℤ) = ((s : ℤ) - 1) * s * (s + 1) + 3 * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)) +
      3 * ((s : ℤ) + 2 * p) * (s + 1))
    (e2 : 6 * (m2 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) +
      6 * ((w : ℤ) * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)) - p * s * s) +
      3 * (2 * (w : ℤ) * (s + 2 * p) * (s + 1) - s * (s + 1)))
    (e3 : 24 * (m3 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) * (3 * s - 2) +
      4 * (3 * (2 * (w : ℤ) * ((2 * s ^ 3 + 3 * s ^ 2 + s) * p + (4 * s ^ 2 + 4 * s) * p * (p - 1)) -
        (2 * s ^ 3 + s ^ 2 - s) * p - 2 * s ^ 2 * p * (p - 1)) +
      2 * (w : ℤ) * (4 * s + 2) * (p - 1) * p * (2 * p - 1)) +
      12 * ((s : ℤ) + 2 * p) * (2 * (w : ℤ) * (s + 2 * p) * (s + 1) - s * (s + 1))) :
    moments w s (s + 2 * p + 1) = (m0, m1, m2, m3) := by
  obtain ⟨p0, p1, p2, p3⟩ := prefix_sums_int w s s hw le_rfl
  obtain ⟨t0, t1, t2, t3⟩ := tail_pairs_sums_int w s p hw hs
  have gce : (gradeCount s (s + 2 * p) : ℤ) = (s : ℤ) + 1 := by
    unfold gradeCount; rw [diag_even s p]; push_cast; ring
  have che := charge_even_int w s p hw
  have hs2 : ((s + 2 * p : ℕ) : ℤ) = (s : ℤ) + 2 * (p : ℤ) := by push_cast; ring
  apply moments_proj_eq
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add, gce]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hs2, gce]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    have hm : 24 * (((s + 2 * p : ℕ) : ℤ) * (gradeCharge w s (s + 2 * p) : ℤ)) =
        12 * ((s : ℤ) + 2 * p) * (2 * (gradeCharge w s (s + 2 * p) : ℤ)) := by rw [hs2]; ring
    rw [che] at hm
    linarith


private theorem regBSourceMoments : moments 1048575 864 17073 = (14386361, 125880713768, 131995363281808056, 1503559365173103323448) :=
  moments_closed_odd 1048575 864 8104 14386361 125880713768 131995363281808056 1503559365173103323448 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem regBCofactorMoments : moments 1048575 863 17068 = (14365834, 125661651298, 131765659868186632, 1500501145213706404198) :=
  moments_closed_odd 1048575 863 8102 14365834 125661651298 131765659868186632 1500501145213706404198 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem fbSourceMoments : moments 1048575 80 2826 = (224293, 321249436, 336854118481180, 634682052866264380) :=
  moments_closed_even 1048575 80 1373 224293 321249436 336854118481180 634682052866264380 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem fbCofactorMoments : moments 1048575 79 2821 = (221149, 316138690, 331495118228179, 623476228928157010) :=
  moments_closed_even 1048575 79 1371 221149 316138690 331495118228179 623476228928157010 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem locB_5998_863 : rankKerD 5998 863=28941430823 ∧ localMoment 5998 863=124244988251290 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locB_6000_864 : rankKerD 6000 864=28992602280 ∧ localMoment 6000 864=124513403854840 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locB_6088_863 : rankKerD 6088 863=29847218588 ∧ localMoment 6088 863=129921095938240 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locB_6090_864 : rankKerD 6090 864=29899711335 ∧ localMoment 6090 864=130199846981170 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locB_6221_863 : rankKerD 6221 863=31211382165 ∧ localMoment 6221 863=138621689925472 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locB_6222_864 : rankKerD 6222 864=31255471257 ∧ localMoment 6222 864=138849232590518 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locB_6444_863 : rankKerD 6444 863=33567215490 ∧ localMoment 6444 863=154066935232140 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locB_6444_864 : rankKerD 6444 864=33603552270 ∧ localMoment 6444 864=154245439902180 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locB_7485_863 : rankKerD 7485 863=45700839789 ∧ localMoment 7485 863=241430975448896 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem locB_7488_864 : rankKerD 7488 864=45788492304 ∧ localMoment 7488 864=242001375357192 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem fbLoc_998_79 : rankKerD 998 79=76190139 ∧ localMoment 998 79=52687317942 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem fbLoc_999_79 : rankKerD 999 79=76345820 ∧ localMoment 999 79=52845844420 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem fbLoc_1000_79 : rankKerD 1000 79=76501660 ∧ localMoment 1000 79=53004688580 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem fbLoc_1000_80 : rankKerD 1000 80=77425820 ∧ localMoment 1000 80=53671516740 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem fbLoc_1397_79 : rankKerD 1397 79=150931617 ∧ localMoment 1397 79=144505004028 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem fbLoc_1400_80 : rankKerD 1400 80=153442020 ∧ localMoment 1400 80=147267457940 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

/-! ### Part B: Shared Helpers & Unboosted Fallback (`218000 ≤ n₀ + n₁`) -/

private theorem sum_ite_card_sg {α : Type} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] (c : ℤ) :
    (∑ i : α, if p i then c else 0) = ((Finset.univ.filter p).card : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem sum_ite_mem_card_sg {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (c : ℤ) :
    (∑ i : α, if i ∈ S then c else 0) = (S.card : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

private theorem sum_int_sub_sg {α : Type} [Fintype α] (f g : α→ℕ) :
    (∑ i : α,((f i:ℤ)-(g i:ℤ))) = (((∑ i : α,f i):ℕ):ℤ)-(((∑ i : α,g i):ℕ):ℤ) := by
  simp only [Finset.sum_sub_distrib,Nat.cast_sum]

private theorem cardinal_surplus_sg (P A R C V lc lv : ℕ)
    (lo : lv≤2*V) (hi : 2*C≤lc)
    (b : (lc:ℤ)+2*((P:ℤ)-A+R)<lv) : P+R+C<V+A := by omega

private theorem reg_enum_sg {α : Type} [DecidableEq α] (S : Finset α) :
    ∃ reg : Fin S.card→α, (∀ r,reg r∈S) ∧ ∀ i∈S,∃ r,reg r=i := by
  let e : Fin S.card≃↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val,fun r => (e r).property,?_⟩
  intro i hi
  exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩

private theorem reg_counts_partition {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (kcap : ∀ i, f.k i ≤ 3) :
    count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 = 2097152 ∧
    (regular f).card + (B6407LabelAlphabet.exceptions f).card = count f.k 2 := by
  classical
  constructor
  · have h := BinaryLargeGap.weighted_partition f.k Finset.univ (fun _ => 1)
    simp only [Finset.sum_const,Finset.card_univ,BinaryLargeGap.index_card,nsmul_eq_mul,mul_one] at h
    have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k Finset.univ j=count f.k j := by
      unfold BinaryLargeGap.fittedCount count
      apply congrArg Finset.card; ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,min_eq_left (kcap i)]
    rw [fc 0,fc 1,fc 2,fc 3] at h
    exact_mod_cast h.symm
  · have hdisj : Disjoint (regular f) (B6407LabelAlphabet.exceptions f) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      exact (Finset.mem_filter.mp hi1).2.2 (Finset.mem_filter.mp hi2).2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    unfold count; apply congrArg Finset.card; ext i
    simp only [Finset.mem_union, regular, B6407LabelAlphabet.exceptions, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hx : B6407LabelFibre.exceptional f i
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl ⟨h, hx⟩

private def fbSourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((400000000*(q:ℤ)+1)*224293-q*321249436)-
    ((400000000*(q:ℤ)+1)*336854118481180-q*634682052866264380)

private def fbCofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((400000000*(q:ℤ)-H+1)*221149-q*316138690)-
    ((400000000*(q:ℤ)-H+1)*331495118228179-q*623476228928157010)

private def fbMargin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 2962771999+800*n₃
  fbSourcePart q W-fbCofactorPart q H W WF-
    2*groupedCost 1000 80 400 q (400000000*q) H n₀ n₁ n₃

private theorem fbMargin_affine (q H : ℕ)
    (lo : 5*q≤H) (hi : H≤106*q) (qp : 0<q) (WF n₀ n₁ n₃ : ℤ)
    (a : 0<fbMargin q (5*q) WF n₀ n₁ n₃) (b : 0<fbMargin q (106*q) WF n₀ n₁ n₃) :
    0<fbMargin q H WF n₀ n₁ n₃ := by
  have eq : 101*(q:ℤ)*fbMargin q H WF n₀ n₁ n₃=
      (106*(q:ℤ)-H)*fbMargin q (5*q) WF n₀ n₁ n₃+
      ((H:ℤ)-5*q)*fbMargin q (106*q) WF n₀ n₁ n₃ := by
    unfold fbMargin fbSourcePart fbCofactorPart groupedCost localCost
    push_cast; ring
  by_contra! fail
  have z0 : 0≤106*(q:ℤ)-H := by omega
  have z1 : 0≤(H:ℤ)-5*q := by omega
  have no := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤101*(q:ℤ)) fail
  rcases (show 0<106*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q by omega) with h|h
  · have a' := mul_pos h a; have b' := mul_nonneg z1 b.le; omega
  · have a' := mul_nonneg z0 a.le; have b' := mul_pos h b; omega

private theorem fb_arith (q H wf c3 : ℕ) (hq : q = 1 ∨ q = 2)
    (hH : H ≤ 106 * q) (wcap : wf ≤ 5544499) :
    let W := weight 1000 400 c3
    let T := 400000000 * q
    H ≤ T ∧ q * (80 + 2 * (1000 + 400)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 2825 ≤ W ∧ wY * (2825 - 5) ≤ W - wf ∧
      q * 2825 ≤ T + 1 ∧ q * (2825 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 2962771999 + 800 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (1000 * 1481386 + 400 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem fb_surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5544499)
    (positive : 0<fbMargin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 1000 80 400 2825 (400000000*q) := by
  let W := weight 1000 400 (three f).card
  let H := mixed q f.F
  let T := 400000000*q
  have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := fb_arith q H f.WF (three f).card hq hH wcap
  have hw' : f.WF ≤ W := hw
  have ht' : H ≤ T := ht
  have wc : (W:ℤ)=2962771999+800*(count f.k 3:ℤ) := by rw [← h3]; exact wc0
  have se := dimension_eq_moments 1048575 W 80 q T 2825 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 79 q (T-H) 2820 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [fbSourceMoments] at se
  rw [fbCofactorMoments] at ce
  dsimp only at se ce
  zify [hw',ht'] at se ce
  have sl : (linearDimension wY W 80 q T 2825 1:ℤ)=fbSourcePart q W := by
    unfold fbSourcePart; change (linearDimension 1048575 W 80 q (400000000*q) 2825 1:ℤ) = _
    dsimp only [T] at se; push_cast at se; linear_combination se
  have cl : (linearDimension wY (W-f.WF) 79 q (T-H) 2820 2:ℤ)=fbCofactorPart q H W f.WF := by
    unfold fbCofactorPart; change (linearDimension 1048575 (W-f.WF) 79 q (400000000*q - H) 2820 2:ℤ) = _
    dsimp only [T] at ce; push_cast at ce; linear_combination ce
  apply surplus_of_linear f 1000 80 400 2825 T kcap ht loc sw cw
  dsimp only; rw [sl,cl,wc]; unfold fbMargin at positive; linarith only [positive]

private theorem fbEncoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    fbMargin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -490746615446694222952+88459282976714*WF+249216162766556*n₀+124544481701596*n₁-13697994939596*n₃
        else -490746195858126698838+88459260640665*WF+249216099839314*n₀+124544450254034*n₁-13695223878952*n₃
      else
        if upper=false then -981493229666521378730+176918565732279*WF+498432324910070*n₀+249088963091830*n₁-27395989844948*n₃
        else -981492390489386330502+176918521060181*WF+498432199055586*n₀+249088900196706*n₁-27390447723660*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [fbMargin,fbSourcePart,fbCofactorPart,groupedCost,localCost,
      fbLoc_998_79.1, fbLoc_998_79.2, fbLoc_999_79.1, fbLoc_999_79.2, fbLoc_1000_79.1, fbLoc_1000_79.2, fbLoc_1000_80.1, fbLoc_1000_80.2, fbLoc_1397_79.1, fbLoc_1397_79.2, fbLoc_1400_80.1, fbLoc_1400_80.2] <;> ring

private theorem fb_margin_pos (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (WF n₀ n₁ n₃ : ℕ) (lo : 5242874≤WF) (lead : n₃≤WF-5242874) (hpair : 218000≤n₀+n₁) :
    0<fbMargin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃ := by
  rw [fbEncoded q hq upper]
  have wl : (5242874:ℤ)≤WF := by exact_mod_cast lo
  have n0 : (0:ℤ)≤n₀ := by positivity
  have n1 : (0:ℤ)≤n₁ := by positivity
  have n3Lo : (0:ℤ)≤n₃ := by positivity
  have n3Hi : (n₃:ℤ)+5242874≤(WF:ℤ) := by exact_mod_cast (show n₃+5242874≤WF by omega)
  have hp : (218000:ℤ)≤(n₀:ℤ)+n₁ := by exact_mod_cast hpair
  rcases hq with rfl|rfl <;> cases upper <;> norm_num <;>
    linarith only [wl,n0,n1,n3Lo,n3Hi,hp]

private def witnessFb (q : ℕ) : B6407IntFarkas.CapWitness :=
  ⟨true,25,63949030,3345,4701,428110,248958808,6123662123*q,0,0⟩

private theorem price_fb (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 1000 3145 3342445999 1677680 q (400008480*q) (350000000000000000*q) (witnessFb q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

/-! ### Tilted fit and regular-site interpolation -/

noncomputable def regBWeight {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  (12666*1481386+180*(regular f).card+3420*(three f).card+222*1048574)-222*f.WF-1

noncomputable def regBDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  5778+222*(3-min (f.k i) 3)+(if i∈regular f then 90 else 0)+(if i∈three f then 1710 else 0)

noncomputable def regBMiss {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i∈regular f then 90 else 0

def RegBSurplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 600000000*q
  (∑ i,Fintype.card (Seeds (regBDepth f i) 864 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 6090 864 90 17072 (T+864*H))+
    Fintype.card (TotalSlots wY (regBWeight f-f.WF) 863 q (T-H) 17067) <
    Fintype.card (TotalSlots wY (regBWeight f) 864 q T 17072)+
    ∑ i,Fintype.card (Seeds (regBDepth f i-f.k i) 863 q (T-H))

private def regBLocalCost (q T H mm k : ℕ) : ℤ :=
  (rankKerD mm 864 : ℤ)*(T+1) - q*(localMoment mm 864) -
    ((rankKerD (mm-k) 863 : ℤ)*((T:ℤ)-H+1) - q*(localMoment (mm-k) 863))

private def regBGroupedCost (q T H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let c := regBLocalCost q T H 6000 2
  2097152*c+(n₀:ℤ)*(regBLocalCost q T H 6444 0-c)+
    n₁*(regBLocalCost q T H 6222 1-c)+n₃*(regBLocalCost q T H 7488 3-c)+
    nᵣ*(regBLocalCost q T H 6090 2-c)

private theorem regB_local_cost_grouped {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i,f.k i≤3) :
    (∑ i,regBLocalCost q T H (regBDepth f i) (f.k i)) =
      regBGroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card := by
  classical
  let c := regBLocalCost q T H 6000 2
  have p (i : I) : regBLocalCost q T H (regBDepth f i) (f.k i) =
      c+(if f.k i=0 then regBLocalCost q T H 6444 0-c else 0)+
      (if f.k i=1 then regBLocalCost q T H 6222 1-c else 0)+
      (if f.k i=3 then regBLocalCost q T H 7488 3-c else 0)+
      (if i∈regular f then regBLocalCost q T H 6090 2-c else 0) := by
    have h := kcap i
    interval_cases k : f.k i <;>
      simp [regBDepth,regular,three,k,c] <;>
      split_ifs <;> simp [c]
  simp only [p,Finset.sum_add_distrib]
  rw [sum_ite_mem_card_sg (regular f),sum_ite_card_sg,sum_ite_card_sg,sum_ite_card_sg,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card]
  rfl

def regBExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let T := 600000000*q
  ((W+1)*(((T:ℤ)+1)*14386361-q*125880713768) -
    (((T:ℤ)+1)*131995363281808056-q*1503559365173103323448)) -
  ((W-WF+2)*(((T:ℤ)-H+1)*14365834-q*125661651298) -
    (((T:ℤ)-H+1)*131765659868186632-q*1500501145213706404198)) -
  2*(regBGroupedCost q T H n₀ n₁ n₃ nᵣ+
    nᵣ*(feeRows 6090 864 90 17072)*(T+864*H+1))

def regBEncodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q=1 then
    if upper=false then -32640401158027517023460+5885210962120972*WF+17801405784798154*n₀+8498753003616792*n₁-1655913331283454*n₃+19434842490*nₑ
    else -32638436108738175265674+5884887400441790*WF+17800485000723750*n₀+8498308097874038*n₁-1654322861085976*n₃+33059270820*nₑ
  else
    if upper=false then -65280802261654231110342+11770421914433104*WF+35602811539926954*n₀+16997505993068854*n₁-3311826659807132*n₃+38869684980*nₑ
    else -65276872163075547594770+11769774791074740*WF+35600969971778146*n₀+16996616181583346*n₁-3308645719412176*n₃+66118541640*nₑ

private theorem regB_exact_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀+n₁+n₃+nᵣ+nₑ=2097152)
    (hW : W=12666*1481386+180*(nᵣ:ℤ)+3420*(n₃:ℤ)+222*1048574-222*WF-1) :
    regBExactMargin q W WF ((if upper then 106 else 5)*q) n₀ n₁ n₃ nᵣ =
      regBEncodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [hW]
  have part : (nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ := by omega
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [regBExactMargin,regBEncodedMargin,regBGroupedCost,regBLocalCost,feeRows,
      locB_5998_863.1, locB_5998_863.2, locB_6000_864.1, locB_6000_864.2, locB_6088_863.1, locB_6088_863.2, locB_6090_864.1, locB_6090_864.2, locB_6221_863.1, locB_6221_863.2, locB_6222_864.1, locB_6222_864.2, locB_6444_863.1, locB_6444_863.2, locB_6444_864.1, locB_6444_864.2, locB_7485_863.1, locB_7485_863.2, locB_7488_864.1, locB_7488_864.2,part] <;>
    ring

private theorem regB_endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ)
    (hp : 0<q) (lo : 5*q≤H) (hi : H≤106*q)
    (p : 0<regBExactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ)
    (p' : 0<regBExactMargin q W WF (106*q) n₀ n₁ n₃ nᵣ) :
    0<regBExactMargin q W WF H n₀ n₁ n₃ nᵣ := by
  have eq : (101*(q:ℤ))*regBExactMargin q W WF H n₀ n₁ n₃ nᵣ =
      ((106*(q:ℤ))-H)*regBExactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ +
      ((H:ℤ)-5*q)*regBExactMargin q W WF (106*q) n₀ n₁ n₃ nᵣ := by
    unfold regBExactMargin regBGroupedCost regBLocalCost
    push_cast; ring
  by_contra! n
  have left : 101*(q:ℤ)*regBExactMargin q W WF H n₀ n₁ n₃ nᵣ≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0≤(H:ℤ)-5*q := by omega
  have hip : 0≤106*(q:ℤ)-H := by omega
  rcases (show 0<(H:ℤ)-5*q ∨ 0<106*(q:ℤ)-H by omega) with a|a
  · have a0 := mul_pos a p'; have a1 := mul_nonneg hip p.le; omega
  · have a0 := mul_pos a p; have a1 := mul_nonneg lop p'.le; omega

private theorem regB_cofactor_room (q H : ℕ) (hq : q=1 ∨ q=2)
    (hi : H≤106*q) : q*17067≤600000000*q-H+1 := by
  rcases hq with rfl|rfl <;> omega

private theorem regB_surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q) (kcap : ∀ i,f.k i≤3)
    (sourceRoom : wY*17072≤regBWeight f) (cofactorRoom : wY*17067≤regBWeight f-f.WF)
    (pos : 0<regBExactMargin q (regBWeight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card) : RegBSurplus f := by
  classical
  let T := 600000000*q
  let H := mixed q f.F
  let W := regBWeight f
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hW : f.WF≤W := by
    have c : 1≤W-f.WF := (by decide : 1≤wY*17067).trans cofactorRoom
    omega
  have depth (i : I) : regBDepth f i≤8466 := by
    have hr : (if i ∈ regular f then 90 else 0 : ℕ) ≤ 90 := by split <;> decide
    have ht : (if i ∈ three f then 1710 else 0 : ℕ) ≤ 1710 := by split <;> decide
    have hc := Nat.mul_le_mul_left 222 (Nat.sub_le 3 (min (f.k i) 3))
    have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hc 5778) hr) ht
    exact hs.trans (by decide)
  have room1 (i : I) : q*(864+2*regBDepth f i)≤T+1 := by
    have b := Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (depth i)) 864)
    rcases hq with rfl|rfl <;> dsimp [T] at * <;> omega
  have room2 (i : I) : q*(863+2*(regBDepth f i-f.k i))≤T-H+1 := by
    have h := (Nat.sub_le (regBDepth f i) (f.k i)).trans (depth i)
    have b := Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 863)
    rcases hq with rfl|rfl <;> dsimp [T,H] at * <;> omega
  have local_eq (i : I) : regBLocalCost q T H (regBDepth f i) (f.k i) =
      (Fintype.card (Seeds (regBDepth f i) 864 q T) : ℤ) -
        Fintype.card (Seeds (regBDepth f i-f.k i) 863 q (T-H)) := by
    have a := seeds_exact (regBDepth f i) 864 q T (room1 i)
    have b := seeds_exact (regBDepth f i-f.k i) 863 q (T-H) (room2 i)
    unfold regBLocalCost; zify [hT] at a b; omega
  have rt : q*17072≤T+1 := by rcases hq with rfl|rfl <;> decide
  have rc : q*17067≤T-H+1 := regB_cofactor_room q H hq height
  have se := dimension_eq_moments 1048575 W 864 q T 17072 1 (by decide) (by decide) sourceRoom rt
  have ce := dimension_eq_moments 1048575 (W-f.WF) 863 q (T-H) 17067 2 (by decide) (by decide) cofactorRoom rc
  dsimp only at se ce
  rw [regBSourceMoments] at se
  rw [regBCofactorMoments] at ce
  dsimp only at se ce
  zify [hW,hT] at se ce
  have budget : (linearDimension wY (W-f.WF) 863 q (T-H) 17067 2 : ℤ)+
      2*((∑ i,regBLocalCost q T H (regBDepth f i) (f.k i))+
        (regular f).card*(feeRows 6090 864 90 17072)*(T+864*H+1)) <
      (linearDimension wY W 864 q T 17072 1 : ℤ) := by
    rw [regB_local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 863 q (T-H) 17067 2 : ℤ) + _ <
      (linearDimension 1048575 W 864 q T 17072 1 : ℤ)
    unfold regBExactMargin at pos
    dsimp only [T,H,W] at se ce pos ⊢
    push_cast at se ce pos ⊢
    linarith only [se, ce, pos]
  have low := (linearDimension_bounds wY W 864 q T 17072 (by decide) sourceRoom).1
  have high := (linearDimension_bounds wY (W-f.WF) 863 q (T-H) 17067 (by decide) cofactorRoom).2
  simp only [local_eq] at budget
  rw [sum_int_sub_sg] at budget
  unfold RegBSurplus
  dsimp only
  rw [B6402RegularSystem.card_tests 6090 864 90 17072 _ (by decide) (by decide)]
  apply cardinal_surplus_sg _ _ _ _ _ _ _ low high
  change _+2*(_- _+(((regular f).card*(feeRows 6090 864 90 17072*(T+864*H+1)):ℕ):ℤ)) < _
  push_cast
  rw [←mul_assoc ((regular f).card:ℤ)]
  push_cast at budget
  exact budget

private theorem regB_site {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i∈regular f) : f.k i=2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ regBDepth f i=6090 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i∉three f := fun hd => by
    have eq := fibre.1.symm.trans (Finset.mem_filter.mp hd).2
    exact (by decide : (2:ℕ)≠3) eq
  exact ⟨fibre.1,fibre.2,by simp [regBDepth, h, nt, fibre.1]⟩

private theorem regB_capturing_equation {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q) (surplus : RegBSurplus f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤20528 ∧
      E.card≤2097152*(106*q) ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤600091584*q) ∧
      weightedSupportDegree Q wY+2*90*(regular f).card≤regBWeight f+864*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (regBDepth f i) (f.k i) 864≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*90 else 0)) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I),z∉E →
        P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        (regBWeight f < ∑ i, (if i∈Az then 2*regBDepth f i else 2*regBMiss f i)) → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let H := mixed q f.F
  let T := 600000000*q
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  let R := Fin (regular f).card
  obtain ⟨reg,mem,onto⟩ := reg_enum_sg (regular f)
  have facts (r : R) := regB_site f (reg r) (mem r)
  have num :
      (∑ i,Fintype.card (Seeds (regBDepth f i) 864 q T))+
        (∑ r : R,Fintype.card (B6402RegularSystem.Tests (regBDepth f (reg r)) 864 90 17072 (T+864*H)))+
        Fintype.card (TotalSlots wY (regBWeight f-wdeg wY f.F) 863 q (T-mixed q f.F) 17067) <
      Fintype.card (TotalSlots wY (regBWeight f) 864 q T 17072)+
        (∑ i,Fintype.card (Seeds (regBDepth f i-f.k i) 863 q (T-H))) := by
    have tc : (∑ r : R,Fintype.card (B6402RegularSystem.Tests (regBDepth f (reg r)) 864 90 17072 (T+864*H))) =
        Fintype.card R*Fintype.card (B6402RegularSystem.Tests 6090 864 90 17072 (T+864*H)) := by
      simp only [fun r => (facts r).2.2,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ]
    rw [tc,show Fintype.card R=(regular f).card from Fintype.card_fin _,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ r : R,reg r=i ∧ 90=90 := by
    obtain ⟨r,hr⟩ := onto i hi; exact ⟨r,hr,rfl⟩
  have marks (i : I) (hi : regBMiss f i≠0) : ∃ r : R,reg r=i ∧ 90=regBMiss f i := by
    by_cases hh : i∈regular f
    · obtain ⟨r,hr⟩ := onto i hh; exact ⟨r,hr,by simp only [regBMiss,ite_eq_left hh]⟩
    · exact (hi (by simp only [regBMiss,ite_eq_right hh])).elim
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,cap⟩ := B6407MixedTotal.regular_capture_with_load
    (w:=wY) (W:=regBWeight f) (WF:=f.WF) (s:=864) (q:=q) (T:=T) (H:=H) (J:=17072)
    (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (regBDepth f) (regBMiss f)
    reg (fun _ => 90) marks (regular f) 90 cover f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have r := Finset.card_le_univ (regular f)
  rw [BinaryLargeGap.index_card] at r
  rw [show Fintype.card R=(regular f).card from Fintype.card_fin _] at ec
  have exc : E.card≤2097152*(106*q) := (ec.trans (Nat.mul_le_mul_right H r)).trans (Nat.mul_le_mul_left _ height)
  refine ⟨Q,E,proper,qcap.trans (by decide),exc,?_,wt,ordQ,fun z P Az safe => cap z safe P Az⟩
  intro j a
  have h1 := (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 864 height) T)
  exact h1.trans (by dsimp [T]; rcases hq with rfl|rfl <;> omega)

private theorem regB_fit_load {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : B6407NativeLabelAssembly.NativeAt f z P Az)
    (cap : ∀ i,f.k i≤3) (forced : three f⊆Az) (many : 1481386≤Az.card) (hi : f.WF≤5544499) :
    (regBWeight f < ∑ i, (if i∈Az then 2*regBDepth f i else 2*regBMiss f i)) := by
  classical
  have split (i : I) :
      ((if i∈Az then 2*regBDepth f i else 2*regBMiss f i : ℕ):ℤ) =
      (if i∈regular f then (180:ℤ) else 0)+(if i∈three f then (3420:ℤ) else 0)+
      (if i∈Az then 12666-222*(2*(f.k i:ℤ)-1) else 0) := by
    have hc := cap i
    by_cases ha : i∈Az
    · by_cases hr : i∈regular f <;> by_cases ht : i∈three f <;> interval_cases hki : f.k i <;>
        simp [ha,hr,ht,regBDepth,regBMiss,hki] <;> norm_num
    · have hn : i∉three f := fun h => ha (forced h)
      by_cases hr : i∈regular f <;> simp [ha,hr,hn,regBMiss]
  have sm : ((∑ i,if i∈Az then 2*regBDepth f i else 2*regBMiss f i:ℕ):ℤ) =
      180*((regular f).card:ℤ)+3420*((three f).card:ℤ)+12666*(Az.card:ℤ)-222*(∑ i∈Az,(2*(f.k i:ℤ)-1)) := by
    rw [Nat.cast_sum]
    simp only [split,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
    ring
  have ch := B6407BetaMarked.charge_identity d cap
  have nonneg : 0≤G_val d.D.W_F d.D.k d.D.Az := by
    rw [B6407NativeLabelAssembly.gap_native]
    have order := d.D.a1_3a2_5a3_le
    have lo := d.D.hWF_lo
    unfold wY at order lo
    omega
  rw [d.weight,d.orders,d.fitSet] at nonneg
  unfold regBWeight
  omega

private theorem regB_order_at (k r t l : ℕ) (hk : k≤3)
    (eq : resultantOrder (5778+222*(3-min k 3)+r+t) k 864≤l+2*r) :
    (12666:ℤ)+2*t+642*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem regB_cleaned_weight {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF≤5544499) (n3 : (three f).card≤25000)
    (wt : weightedSupportDegree Q wY+2*90*(regular f).card≤regBWeight f+864*(f.WF-(wY-1))) :
    weightedSupportDegree Q wY≤21735118925 := by
  unfold regBWeight at wt
  unfold wY at wt ⊢
  omega

private theorem regB_cleaned_deficit {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i,f.k i≤3) (forced : three f⊆Az) (many : 1481386≤Az.card) (hi : f.WF≤5544499)
    (wt : weightedSupportDegree Q wY+2*90*(regular f).card≤regBWeight f+864*(f.WF-(wY-1)))
    (ordQ : ∀ i,resultantOrder (regBDepth f i) (f.k i) 864≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*90 else 0))
    (gap : G_val f.WF f.k Az≤20971) :
    (weightedSupportDegree Q wY:ℤ)-
      (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
      2*(6000:ℤ)*((Az.card:ℤ)-1481386)≤13463382 := by
  have site (i : I) :
      (12666:ℤ)+(if i∈three f then (2*1710:ℤ) else 0)+642*(2*(f.k i:ℤ)-1)≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := regB_order_at (f.k i) (if i∈regular f then 90 else 0)
      (if i∈three f then 1710 else 0) (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
      (kcap i) (by simpa only [regBDepth,mul_ite,mul_zero] using ordQ i)
    push_cast at h
    norm_num [mul_ite,mul_zero] at h ⊢
    exact h
  have sumL := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
    Finset.sum_const,Finset.sum_const,←Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az,B6402ResidualGap.charge (f.k i) := by
    have hsum : (∑ i∈Az,B6402ResidualGap.charge (f.k i)) =
        (((Az.filter fun i => f.k i = 1).card + 3 * (Az.filter fun i => f.k i = 2).card +
          5 * (Az.filter fun i => 3 ≤ f.k i).card : ℕ) : ℤ) -
        ((Az.filter fun i => f.k i = 0).card : ℤ) := by
      have term (i : I) : B6402ResidualGap.charge (f.k i) = (if f.k i = 1 then (1:ℤ) else 0) +
          (if f.k i = 2 then 3 else 0) + (if 3 ≤ f.k i then 5 else 0) -
          (if f.k i = 0 then 1 else 0) := by
        unfold B6402ResidualGap.charge; split_ifs <;> omega
      simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
      push_cast; ring
    unfold G_val; omega
  have chEq : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1) :=
    Finset.sum_congr rfl fun i _ => by unfold B6402ResidualGap.charge; rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have wI : (weightedSupportDegree Q wY:ℤ)+180*(regular f).card≤
      12666*1481386+180*((regular f).card:ℤ)+3420*((three f).card:ℤ)+222*1048574-222*(f.WF:ℤ)-1+864*((f.WF:ℤ)-(wY-1:ℕ)) := by
    unfold regBWeight at wt
    have hwf := f.lower
    unfold wY at hwf wt ⊢
    omega
  have hG : (f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤20971 := cg ▸ gap
  push_cast at sumL hG ⊢
  have mh : (1481386:ℤ)≤Az.card := by exact_mod_cast many
  have wY_prev : (wY - 1 : ℕ) = 1048574 := by decide
  rw [wY_prev] at wI hG
  push_cast at wI hG
  linarith only [wI,sumL,hG,mh]

private theorem regB_partition_rooms (wf n0 n1 n2 n3 nr ne : ℕ)
    (hi : wf ≤ 5544499) (hpair : n0 + n1 < 218000)
    (hN : n0 + n1 + n2 + n3 = 2097152) (hcard : nr + ne = n2) (hch : ne + 3 * n3 ≤ 75002) :
    n0 + n1 + n3 + nr + ne = 2097152 ∧
    1048575 * 17072 ≤ (12666*1481386+180*nr+3420*n3+222*1048574)-222*wf-1 ∧
    1048575 * 17067 ≤ (12666*1481386+180*nr+3420*n3+222*1048574)-222*wf-1 - wf := by
  omega

private theorem regB_weight_int {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (hi : f.WF≤5544499) :
    (regBWeight f:ℤ)=12666*1481386+180*((regular f).card:ℤ)+3420*((three f).card:ℤ)+222*1048574-222*(f.WF:ℤ)-1 := by
  unfold regBWeight
  omega

private def witnessRegB (q : ℕ) : B6407IntFarkas.CapWitness :=
  ⟨true,80,3098068003,449,1426,431385,812763141,3098150915*q,0,0⟩

theorem priceB (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 6000 20528 21735118925 13463382 q (600091584*q) (999000000000000000*q) (witnessRegB q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel


private theorem regB_geometry_of_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (WF n₀ n₁ n₃ nₑ : ℕ) (lo : 5242874≤WF) (hi : WF≤5544499)
    (shell : WF≤5518542+2*n₃) (ncap : n₃≤25000)
    (hchg : nₑ+3*n₃≤75002) (lead : n₃≤WF-5242874)
    (failed : regBEncodedMargin q upper WF n₀ n₁ n₃ nₑ≤0) :
    WF-5242874+2*(n₀+n₁)<421270 ∧
    WF-5242874+(n₀+n₁)<524288 ∧
    3*(WF-5242874)+4*(n₀+n₁)<1048576 ∧
    7*(WF-5242874)+8*(n₀+n₁)<2097163+8*n₃ ∧
    5*(WF-5242874)+6*(n₀+n₁)<2097152 := by
  let t := WF-5242874
  have width : (WF:ℤ)=t+5242874 := by unfold t; omega
  have t0 : (0:ℤ)≤(t:ℤ) := by positivity
  have tHi : (t:ℤ)≤301625 := by unfold t; omega
  have n3Hi : (n₃:ℤ)≤25000 := by exact_mod_cast ncap
  have n3Lo : (0:ℤ)≤n₃ := by positivity
  have ne0 : (0:ℤ)≤nₑ := by positivity
  have chg' : (nₑ:ℤ)+3*n₃≤75002 := by exact_mod_cast hchg
  have lead' : (n₃:ℤ)≤t := by exact_mod_cast lead
  have shell' : (t:ℤ)≤275668+2*n₃ := by unfold t; omega
  have n0 : (0:ℤ)≤n₀ := by positivity
  have n1 : (0:ℤ)≤n₁ := by positivity
  have rates :
      (t:ℤ)+2*((n₀:ℤ)+n₁)<421270 ∧
      (t:ℤ)+((n₀:ℤ)+n₁)<524288 ∧
      3*(t:ℤ)+4*((n₀:ℤ)+n₁)<1048576 ∧
      7*(t:ℤ)+8*((n₀:ℤ)+n₁)<2097163+8*n₃ ∧
      5*(t:ℤ)+6*((n₀:ℤ)+n₁)<2097152 := by
    rcases hq with rfl|rfl <;> cases upper <;>
      simp only [regBEncodedMargin, ite_true, ite_false, show (2:ℕ) ≠ 1 by decide,
        show (true = false) ↔ False by decide] at failed <;>
      refine ⟨?_,?_,?_,?_,?_⟩ <;>
      linarith only [failed,width,t0,tHi,n3Hi,n3Lo,ne0,chg',lead',shell',n0,n1]
  obtain ⟨a,b,c,d,e⟩ := rates
  exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c,
    by exact_mod_cast d,by exact_mod_cast e⟩

private theorem det_and_fourth_arith (wf a0 a1 a2 a3 : ℕ)
    (lo : 5242874 ≤ wf) (deriv : 3 * (wf - 5242874) + 4 * (a0 + a1) < 1048576)
    (fourth : 7 * (wf - 5242874) + 8 * (a0 + a1) < 2097163+8*a3)
    (part : 2097152 = a0 + a1 + a2 + a3) :
    3 * wf - 8 * 1048575 + 1 < 2 * (a2 * 2 + a3 * 5) ∧
      7 * wf + 2097152 + 8 < 8 * (a2 + 2*a3) + 23 * 1048575 := by
  omega

/-! ### Part D: Small-gate payment and residual geometry (`plane6410 < 421270`) -/

theorem strong_gates_or_payment_6410 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : B6407NativeLabelAssembly.ResidualWindow f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (B6407NativeLabelAssembly.NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, G_val f.WF f.k (Az z) < 20972)
    (z₀ : K) (rep : B6407NativeLabelAssembly.NativeAt f z₀ (P z₀) (Az z₀))
    (low : B6407NativeLabelAssembly.LowRepresentative rep) :
    B6407NativeLabelAssembly.FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q - 500000000*q) ∨
      (B6407SmallGateOrdinary.Geometry f ∧ B6407SmallGateOrdinary.DerivativeGate f ∧
        f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) < 421270) := by
  have kcap : ∀ i, f.k i ≤ 3 := fun i => rep.orders ▸ low.orderCap i
  have hlo : 5 * q ≤ mixed q f.F := B6402MixedDegree.quartic_lower q f.F f.quartic
  have hhi : mixed q f.F ≤ 106 * q := by have h40 := window.height; omega
  have h3eq : (three f).card = rep.D.n3 := by
    change count f.k 3 = rep.D.n3
    exact (B6407GateOrdinary.same_counts rep kcap).2.2.2.symm
  have ncap : (three f).card ≤ 25000 := by rw [h3eq]; exact low.n3Cap
  have shell : f.WF ≤ 5518542 + 2 * (three f).card := by
    rw [h3eq, ← rep.weight]; exact low.weightHi
  have lead : (three f).card ≤ f.WF - 5242874 := by
    rw [h3eq, ← rep.weight]
    have hsub : (Finset.univ.filter fun i : I => rep.D.k i = 3).image BinaryIRSProfile.domain ⊆
        (rep.D.gj 2).roots.toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hk3 : rep.D.k i = 3 := (Finset.mem_filter.mp hi).2
      have hex : B6407LabelFibre.exceptional f i :=
        B6407LabelFibre.order_three_exceptional f i (rep.orders ▸ hk3)
      have hf1z : rep.D.f1.map (Polynomial.evalRingHom (BinaryIRSProfile.domain i)) = 0 :=
        (rep.slopeFibre i).mpr hex
      have hg2z : (rep.D.gj 2).eval (BinaryIRSProfile.domain i) = 0 := by
        have h4 := congrArg (fun p : K[X] => p.coeff 4) hf1z
        rw [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_evalRingHom] at h4
        have hev : rep.D.f1.coeff 4 = rep.D.gj 2 := by simpa only [Fin.val_two] using rep.D.f1_coeff_even 2
        rwa [hev] at h4
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots rep.D.g2_ne_zero).mpr hg2z)
    have hcard : rep.D.n3 ≤ (rep.D.gj 2).natDegree := by
      have hn3 : rep.D.n3 = (Finset.univ.filter fun i : I => rep.D.k i = 3).card := by
        unfold B6407Table4Common.KerD45Data.n3
        apply congrArg Finset.card; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := low.orderCap i; omega
      rw [hn3, ← Finset.card_image_of_injective _ BinaryIRSProfile.domain.injective]
      exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    have hdeg := rep.D.natDegree_gj_le 2
    norm_num [wY] at hdeg
    omega
  let n₀ := count f.k 0
  let n₁ := count f.k 1
  let n₂ := count f.k 2
  let n₃ := count f.k 3
  let nₑ := (B6407LabelAlphabet.exceptions f).card
  have h3 : (three f).card = n₃ := by unfold three n₃ count; congr 1
  have h3f : (three f).card = (B6407LabelAlphabet.forced f).card := by
    unfold three B6407LabelAlphabet.forced; congr 1
  have lowCharge : B6407LabelAlphabet.charge f ≤ 75002 := by
    have := window.charge; omega
  have hch : nₑ + 3 * n₃ ≤ 75002 := by rw [← h3, h3f]; exact lowCharge
  have hdegS (z : K) (hz : z ∈ S) : (P z).natDegree ≤ wY := by
    obtain ⟨d⟩ := native z hz; exact d.message ▸ d.D.hPdeg
  have hvanS (z : K) (hz : z ∈ S) : evalContact (evalZContact f.F z) (P z) = 0 := by
    obtain ⟨d⟩ := native z hz; rw [← d.message, ← d.contact]; unfold B6407Table4Common.KerD45Data.F; exact d.D.hFvan
  have hmanyS (z : K) (hz : z ∈ S) : 1481386 ≤ (Az z).card := by
    obtain ⟨d⟩ := native z hz; rw [← d.fitSet]; exact d.D.hAz_card
  have hagreeS (z : K) (hz : z ∈ S) (i : I) :
      i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i := by
    obtain ⟨d⟩ := native z hz; rw [← d.fitSet, d.fullFits, d.message, d.received]
  have hforcedS (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    intro i hi; obtain ⟨d⟩ := native z hz; rw [← d.fitSet]
    exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
  have hgapS (z : K) (hz : z ∈ S) : G_val f.WF f.k (Az z) ≤ 20971 := by
    have := gap z hz; omega
  by_cases hpair : n₀ + n₁ < 218000
  · obtain ⟨hN, hcard⟩ := reg_counts_partition f kcap
    obtain ⟨partB, srcRoomB, cofRoomB⟩ := regB_partition_rooms f.WF n₀ n₁ n₂ n₃ (regular f).card nₑ
      window.weightCap hpair hN hcard hch
    have geometricB (upper : Bool)
        (fail : regBEncodedMargin q upper f.WF n₀ n₁ n₃ nₑ ≤ 0) :
        B6407SmallGateOrdinary.Geometry f ∧ B6407SmallGateOrdinary.DerivativeGate f ∧
          f.WF-5242874+2*(n₀+n₁)<421270 := by
      obtain ⟨plane,height,deriv,fourth,ram⟩ := regB_geometry_of_endpoint q hq upper f.WF n₀ n₁ n₃ nₑ
        window.lower window.weightCap (h3 ▸ shell) (h3 ▸ ncap) hch (h3 ▸ lead) fail
      have det := B6407GateOrdinary.determinant_sum f.k kcap
      obtain ⟨hdet, hfourth⟩ := det_and_fourth_arith f.WF n₀ n₁ n₂ n₃ window.lower deriv fourth hN.symm
      have hplane1 : f.WF - 5242874 + 2 * (n₀ + n₁) < 433774 := Nat.lt_trans plane (by decide)
      have hplane2 : f.WF - 5242874 + 2 * (n₀ + n₁) < 433694 := Nat.lt_trans plane (by decide)
      refine ⟨⟨?_,?_,hplane1,hplane2,height,ram⟩,deriv,plane⟩
      · unfold B6407GateOrdinary.DeterminantGate; rw [det]; exact hdet
      · unfold B6407GateOrdinary.FourthGate; exact hfourth
    by_cases aB : 0 < regBEncodedMargin q false f.WF n₀ n₁ n₃ nₑ
    · by_cases bB : 0 < regBEncodedMargin q true f.WF n₀ n₁ n₃ nₑ
      · left
        have wB := regB_weight_int f window.weightCap
        rw [h3] at wB
        rw [← regB_exact_endpoint q hq false _ _ _ _ _ _ _ partB wB] at aB
        rw [← regB_exact_endpoint q hq true _ _ _ _ _ _ _ partB wB] at bB
        have posB := regB_endpoint_positive q _ _ _ _ _ _ _ (by rcases hq with rfl | rfl <;> decide) hlo hhi aB bB
        have surpB := regB_surplus_of_margin hq f hhi kcap
          (by simpa [regBWeight, wY, h3] using srcRoomB)
          (by simpa [regBWeight, wY, h3] using cofRoomB) posB
        obtain ⟨Q,E,proper,qcap,exc,upper,wt,ordQ,cap⟩ := regB_capturing_equation hq f hhi surpB
        have qw : weightedSupportDegree Q wY ≤ 21735118925 := regB_cleaned_weight window.weightCap ncap wt
        let G := S \ E
        have memS {z : K} (hz : z ∈ G) : z ∈ S := (Finset.mem_sdiff.mp hz).1
        have notE {z : K} (hz : z ∈ G) : z ∉ E := (Finset.mem_sdiff.mp hz).2
        have roots (z : K) (hz : z ∈ G) : BCHKSSubstitutionVanish.triEval Q z (P z) = 0 :=
          cap z (P z) (Az z) (notE hz) (hdegS z (memS hz)) (hvanS z (memS hz))
            (fun i => by rw [eval_linePow]; exact hagreeS z (memS hz) i)
            (by obtain ⟨dd⟩ := native z (memS hz); exact regB_fit_load dd kcap (hforcedS z (memS hz)) (hmanyS z (memS hz)) window.weightCap)
        have deficit (z : K) (hz : z ∈ G) :
            (weightedSupportDegree Q wY:ℤ)-
              (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
              2*(6000:ℤ)*((Az z).card-B6407HybridP64.A)≤13463382 := by
          simpa only [B6407HybridP64.A, Nat.cast_ofNat] using
            regB_cleaned_deficit kcap (hforcedS z (memS hz)) (hmanyS z (memS hz)) window.weightCap wt ordQ (hgapS z (memS hz))
        have ticket : B6407NativeLabelAssembly.SliceTicket u₀ u₁ q G P Az (999000000000000000*q) :=
          B6407NativeLabelAssembly.SliceTicket.lineOrder Q 6000 20528 (600091584*q) 21735118925 13463382
            (witnessRegB q) (priceB q hq) proper qcap upper qw roots deficit
        refine ⟨E, 1, fun _ => G, fun _ => 999000000000000000*q, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
        · intro z hz
          by_cases hE : z ∈ E
          · exact Finset.mem_union_left _ hE
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, hE⟩⟩)
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
          omega
      · exact Or.inr (geometricB true (le_of_not_gt bB))
    · exact Or.inr (geometricB false (le_of_not_gt aB))
  · left
    have hpairGe : 218000 ≤ n₀ + n₁ := by omega
    have a := fb_margin_pos q hq false f.WF n₀ n₁ n₃ window.lower (h3 ▸ lead) hpairGe
    have b := fb_margin_pos q hq true f.WF n₀ n₁ n₃ window.lower (h3 ▸ lead) hpairGe
    have pos := fbMargin_affine q _ hlo hhi (by omega) _ _ _ _ a b
    have hw := window.weightCap
    have wt : weight 1000 400 (three f).card + 80 * (f.WF - (wY - 1)) ≤ 3342445999 := by
      unfold weight; norm_num [wY]; omega
    have ht : 400000000*q + 80*mixed q f.F ≤ 400008480*q := by omega
    have paySmall := payment_of_surplus f 1000 80 400 2825 (400000000*q) 3342445999 (400008480*q)
      20971 (350000000000000000*q) (witnessFb q) (by decide) (by decide)
      (hhi.trans (Nat.mul_le_mul_right q (by decide))) kcap
      (fb_surplus_of_margin hq f kcap hhi window.weightCap pos) wt ht (price_fb q hq) S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgapS
    obtain ⟨E, n, parts, cost, sub, cov, tickets, total⟩ := paySmall
    refine ⟨E, n, parts, cost, sub, cov, tickets, total.trans ?_⟩
    omega

end ProximityPrize.SubmissionBinaryLower.B6410SmallGate
