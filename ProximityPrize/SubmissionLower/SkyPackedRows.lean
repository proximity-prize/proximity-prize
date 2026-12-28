-- This file extends the segment checker of Sky002 with synchronized residual tests.
import ProximityPrize.SubmissionLower.SkyRowBits
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

namespace Iris71.Certificate
open Finset
namespace JointPlan

-- [ag1 esp_quinticrows_nat: runCheck]
private def runCheckLoop (n lim : ℕ) (test : ℕ → ℕ → ℕ → ℕ → Bool)
    (cost : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, l, _, _, acc => Nat.beq l n && Nat.ble (Nat.add acc 1) lim
  | rem + 1, l, hdr, args, acc =>
    let r := Nat.land hdr 2047
    let t := Nat.land (Nat.shiftRight hdr 11) 3
    let q := Nat.land args 34359738367
    Nat.ble (Nat.add l 1) r && Nat.ble r n && test l r t q &&
    runCheckLoop n lim test cost rem r (Nat.shiftRight hdr 13) (Nat.shiftRight args 35)
      (Nat.add acc (cost l r t q))

def runCheck (n m p : ℕ) (test : ℕ → ℕ → ℕ → ℕ → Bool)
    (cost : ℕ → ℕ → ℕ → ℕ → ℕ) : Bool :=
  let bl := Nat.land p 15
  runCheckLoop n (Nat.mul n m) test cost bl 0
    (Nat.shiftRight p 4) (Nat.shiftRight p (Nat.add 4 (Nat.mul bl 13))) 0

theorem segments_telescope (p n : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ range n, segment (stop p i) (stop p (i+1)) f) =
      ∑ j ∈ range (stop p n), f j := by
  induction n with
  | zero => simp [stop]
  | succ n ih => rw [sum_range_succ,ih,segment]; ring

private theorem runCheckLoop_sound {n lim s : ℕ} {test : ℕ → ℕ → ℕ → ℕ → Bool}
    {cost : ℕ → ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℚ} (hs : 0 < s)
    (hblock : ∀ l r t q, l < r → r ≤ n → test l r t q = true →
      segment l r f ≤ rat s (cost l r t q))
    (rem l hdr args acc : ℕ)
    (h : runCheckLoop n lim test cost rem l hdr args acc = true) :
    (∑ j ∈ range n, f j) - (∑ j ∈ range l, f j) + rat s acc < rat s lim := by
  induction rem generalizing l hdr args acc with
  | zero =>
    unfold runCheckLoop at h
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    rcases h with ⟨rfl, hacc⟩
    rw [sub_self, zero_add]
    have hs' : 0 < (s : ℚ) := by exact_mod_cast hs
    rw [rat, rat, div_lt_div_iff_of_pos_right hs']
    have hlt : acc < lim := by change acc + 1 ≤ lim at hacc; omega
    exact_mod_cast hlt
  | succ rem ih =>
    unfold runCheckLoop at h
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨hlr, hrn⟩, htest⟩, hrec⟩
    have hlt : l < Nat.land hdr 2047 := by change l + 1 ≤ _ at hlr; omega
    have hih := ih _ _ _ _ hrec
    have hseg := hblock _ _ _ _ hlt hrn htest
    unfold segment at hseg
    have hadd : rat s (Nat.add acc (cost l (Nat.land hdr 2047) (Nat.land (Nat.shiftRight hdr 11) 3) (Nat.land args 34359738367))) =
        rat s acc + rat s (cost l (Nat.land hdr 2047) (Nat.land (Nat.shiftRight hdr 11) 3) (Nat.land args 34359738367)) :=
      rat_add s acc _
    rw [hadd] at hih
    linarith only [hih, hseg]

theorem runCheck.sound {n m p s : ℕ} {test : ℕ → ℕ → ℕ → ℕ → Bool}
    {cost : ℕ → ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℚ} (hs : 0 < s)
    (hblock : ∀ l r t q, l < r → r ≤ n → test l r t q = true →
      segment l r f ≤ rat s (cost l r t q))
    (h : runCheck n m p test cost = true) :
    ∑ j ∈ range n, f j < (n : ℚ) * rat s m := by
  unfold runCheck at h
  dsimp only at h
  have hres := runCheckLoop_sound hs hblock _ 0 _ _ 0 h
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, rat, Nat.cast_zero, zero_div, add_zero] at hres ⊢
  have hm : ((Nat.mul n m : ℕ) : ℚ) / (s : ℚ) = (n : ℚ) * ((m : ℚ) / (s : ℚ)) := by
    change ((n * m : ℕ) : ℚ) / (s : ℚ) = _
    rw [Nat.cast_mul, mul_div_assoc]
  rwa [hm] at hres

def test (n S T₀ d mode s b v denom z a T u c D : ℕ) (P : ℕ → ℕ)
    (l r t q : ℕ) : Bool :=
  if t = 3 then
    let h := decode s mode a T z l q
    jointTest mode n S T₀ s b v denom z (a + h.extra) T (width q) h.p h.p₂ h.p₃ h.u h.v h.f l
  else moveTest d S a T u c D P l r t q

def cost (S z a T D : ℕ) (R P «X» : ℕ → ℕ) (l r t q : ℕ) : ℕ :=
  if t = 3 then min (diff «X» l r) ((r-l)*width q)
  else moveCost S z a T D R P «X» l r t q

def check (n S M T₀ d mode s b v denom z a T u c D plan : ℕ) (R P «X» : ℕ → ℕ) : Bool :=
  runCheck n M plan (test n S T₀ d mode s b v denom z a T u c D P) (cost S z a T D R P «X»)

variable {ι κ : Type*} {I : Finset ι} {weight t N : ι → ℚ}
variable {n S M T₀ mode s b v denom z a T u c D plan : ℕ} {R P «X» : ℕ → ℕ}
variable {F : Motion} {Q W : ℚ} {L : Layers (rat S M)}

theorem check.sound
    (H : F.Linked κ mode L I weight t N (rat S T₀) (rat S s) (rat S b) Q)
    (hX : PayTable L n S «X») (hR : Roots n S F.dim R P)
    (hS : S = 100000000) (hs : 0 < s) (hb : 0 < b) (hr : 0 < denom)
    (hQ : rat denom v ≤ Q) (hRate : MotionRate F W (rat S a) (rat S T))
    (h : check n S M T₀ F.dim mode s b v denom z a T u c D plan R P «X» = true) :
    AtMass I weight t W (rat S z) := by
  intro J hJ hp hw
  by_contra! hz
  have h₁ := fun i hi => H.nonneg i (hJ hi)
  have h₂ := fun i hi => H.price i (hJ hi)
  have hv : Moving L F.dim (mean J weight t) (rat S a) (rat S T) :=
    fun i hi hiR => (H.source.layer J hJ hp i hi hiR).moving hRate h₁ hw h₂
  have hm := moving_increase hv hz.le
  apply (L.integrate_density (rat_nonneg _ _) hR.count).not_gt
  apply runCheck.sound hR.scale _ h
  intro l r k q hlr hbound ht
  unfold test at ht
  unfold cost
  by_cases hk : k = 3
  · rw [ite_eq_left hk] at ht ⊢
    rw [rat_min_cap hR.scale]
    refine le_min (hX.segment hlr.le hbound) ?_
    calc
      _ ≤ segment l r (fun _ => rat S (width q)) := by
        apply segment_le hlr.le
        intro j hlj _
        apply L.density_le
        refine ⟨rat_nonneg _ _,?_⟩
        intro i hi hji
        have hli : strip n l < L.R i :=
          lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlj) (Nat.cast_nonneg n)) hji
        have hiR := (strip_nonneg n l).trans_lt hli
        obtain ⟨U,V,hP,hSlope,hal,hfixed⟩ := H.layer J hJ hp i hi hiR
        have hc := hfixed.moving hRate h₁ hw h₂
        exact jointTest.sound hR.count hS hs hb hr ht hP hSlope hQ hli hal
          ((rat_le hR.scale).mpr (Nat.le_add_right ..)) hz.le hc
      _ = _ := by rw [segment_const,rat,rat,Nat.cast_mul,Nat.cast_sub hlr.le,mul_div_assoc]
  rw [ite_eq_right hk] at ht ⊢
  -- [ag1 esp_quinticrows_nat: twoPaneMove]
  unfold moveTest at ht
  unfold moveCost
  rcases k with _ | _ | k
  · exact hX.segment hlr.le hbound
  · exact (end_segment hR hm F.good hRate.scale (rat_nonneg _ _) hlr hbound
      (endOK.sound F.good hR.scale ht)).trans (endCost.sound hR.scale hlr.le)
  · exact (affine_segment hR hm F.good hRate.scale (rat_nonneg _ _) hlr hbound
      (affineOK.sound F.good hR.scale ht)).trans (affineCost.sound hR.scale hlr.le)

end JointPlan

def MoveRows.linkCheck (J : MoveRows) (n S M T₀ TE d mode s b v denom : ℕ) (C : Rates)
    (R P «X» : ℕ → ℕ) : Bool :=
  J.toRows.check T₀ TE fun i =>
    C.check S (J.w i) (J.a i) (J.T i) &&
    JointPlan.check n S M T₀ d mode s b v denom (J.z (i+1)) (J.a i) (J.T i)
      (J.u i) (J.c i) (J.D i) (J.plan i) R P «X»

theorem MoveRows.linkReady {ι κ : Type*} {I : Finset ι} {weight t N : ι → ℚ}
    {J : MoveRows} {n S M T₀ TE mode s b v denom : ℕ} {L : Layers (rat S M)}
    {F : Motion} {Q : ℚ} {C : Rates} {R P «X» : ℕ → ℕ}
    (H : F.Linked κ mode L I weight t N (rat S T₀) (rat S s) (rat S b) Q)
    (hX : PayTable L n S «X») (hR : Roots n S F.dim R P) (hC : C.Valid F)
    (hS : S = 100000000) (hs : 0 < s) (hb : 0 < b) (hr : 0 < denom) (hQ : rat denom v ≤ Q)
    (h : J.linkCheck n S M T₀ TE F.dim mode s b v denom C R P «X» = true) :
    J.toRows.Ready S T₀ TE I weight t := by
  apply Rows.ready hR.scale h
  intro j _ hj
  rw [Bool.and_eq_true] at hj
  exact JointPlan.check.sound H hX hR hS hs hb hr hQ (Rates.check.sound hR.scale hC hj.1) hj.2

end Iris71.Certificate
