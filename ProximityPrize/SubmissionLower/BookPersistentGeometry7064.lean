import ProximityPrize.SubmissionLower.BookPersistentSeries7064
import ProximityPrize.SubmissionLower.BookLayerLead7059

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2350000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Persistent
noncomputable section

open Finset
open scoped Classical BigOperators
open K1 (K)
open K1_14 (L)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (Poly4 p7000)
open Koala7000.StaticDiff (b7000 zCoeff hasCap4_zCoeff)
open Koala7000.StaticSurface (exactCap4 zvCoeff4)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4)
open Koala7024.Contact (Factors factors_exist)
open Koala7014.Bezout4Cap
open Koala7054.Columns
open Rect Rect.Ladder Rect.Ladder.LocalCount
open Roof

def fills : ℕ → Schedule → Bool
  | r, [] => decide (p7000 ≤ r)
  | r, (t,d)::s => decide (t = r) && fills (t+d) s

lemma integrate {a m : ℚ} {U I : ℕ → ℚ} {s : Schedule} {r : ℕ}
    (hend : ∀ t, p7000 ≤ t → U t = 0)
    (hstep : ∀ t k, t ≤ k → U k ≤ U (k+1) + a * gap m (I t)^3)
    (hs : fills r s = true) : U r ≤ a * spent m I s := by
  induction s generalizing r with
  | nil =>
    have h : p7000 ≤ r := of_decide_eq_true hs
    rw [hend r h,spent,mul_zero]
  | cons td s ih =>
    obtain ⟨t,d⟩ := td
    simp only [fills,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨rfl,hs⟩ := hs
    have hblock (k : ℕ) :
        U t ≤ U (t+k) + a * ((k:ℚ) * gap m (I t)^3) := by
      induction k with
      | zero => simp
      | succ k hk =>
        rw [←Nat.add_assoc t k 1,Nat.cast_succ]
        linarith only [hk,hstep t (t+k) (Nat.le_add_right ..)]
    rw [spent]
    linarith only [hblock d,ih hs]

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
  {D w A W n j r R : ℕ} {U : Submodule L Source2} {T G₀ B₀ : ℚ}
  {q : Poly4} {v : ℕ → ℕ} {z I : ℕ → ℚ}

lemma shelf_top (h : Limit M F D w A W T G₀ B₀ U)
    (hn : shelf M U D w A W 0 ≠ ⊥) :
    ∃ R < W, (∀ r, shelf M U D w A W r ≠ ⊥ → r ≤ R) ∧
      ∃ q, Hold M F D w A R q ∧ ∃ j, zCoeff j q ≠ 0 ∧ Roof.weighted M (zCoeff j q) := by
  have hlo : 0 < W := by
    by_contra! hh
    exact hn (pool_gone (by have : b7000 = 131071 := rfl; omega) hh)
  let seriesY := (range W).filter fun k => shelf M U D w A W k ≠ ⊥
  have hy : seriesY.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr hlo,hn⟩⟩
  obtain ⟨R,hR,hmax⟩ := exists_max_image seriesY id hy
  obtain ⟨hr,hne⟩ := mem_filter.mp hR
  obtain ⟨P,hP,hp⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨i,hi⟩ := live_col hP.1 hp
  have hw := weighed (M:=M) hP.1 ((Nat.sub_le _ _).trans h.narrow) hi
  refine ⟨R,mem_range.mp hr,?_,_,chosen hP.1 (h.pay R P hP hp),i,hi,hw⟩
  intro k hk
  have hv : k < W := by
    by_contra! he
    exact hk (pool_gone (by have : b7000 = 131071 := rfl; omega) he)
  exact hmax k (mem_filter.mpr ⟨mem_range.mpr hv,hk⟩)

/-- Choose one nonzero column at the *last* live layer. The same irreducibles
    can now be charged at every earlier threshold. -/
theorem funded_series (h : Limit M F D w A W T G₀ B₀ U)
    (hq : Hold M F D w A R q) (hn : zCoeff j q ≠ 0)
    (hw : Roof.weighted M (zCoeff j q)) (α : Factors (zCoeff j q))
    (hv : Monotone v) (hz : z 0 = 0) (hzp : ∀ i, 0 ≤ z i)
    (hf : ∀ i < n, Force M F D w A T (v i) (z (i+1))) :
    ∃ seriesX seriesY : ℕ → ℚ, seriesY 0 = 0 ∧ (∀ i < n, 0 ≤ seriesX i) ∧
      (∀ k ≤ n, z k ≤ seriesY k) ∧ (∀ i < n, seriesY (i+1) - seriesY i ≤ price G₀ B₀ (seriesX i)) ∧
      (∀ r ≤ R, used v seriesX n r ≤
        ∑ i ∈ range (ticks r), coins (Slim.box D w) (fixed M F D w A (prog r i) α.s)) := by
  let s (k : ℕ) := fixed M F D w A k α.s
  have hm : Monotone s := fun _ _ h₀ => fixed_mono _ h₀
  have ht := h.tariff
  apply extend (Q:=fun k => coins (Slim.box D w) (s k)) (seriesZ:=fun k => charge T (s k))
    ht.posG ht.posB hv (fun _ _ hi => (change_bound ht (hm hi)).1)
    (fun _ => coins_nn ht.ok _) (fun _ => charge_nn ht.t _) (fun _ => total_charge ht _)
    (fun _ _ hi => (change_bound ht (hm hi)).2.2) hz hzp
  intro i hi hR
  exact hf i hi q (hq.mono hR) j hn hw α

/-- Apply the existing fixed-factor pile at the residue progression ending at r.
    All columns in the shelf share that divisor. -/
lemma divisor (h : Limit M F D w A W T G₀ B₀ U)
    (hq : Hold M F D w A R q) (hn : zCoeff j q ≠ 0)
    (α : Factors (zCoeff j q)) (hr : r ≤ R) (hW : R < W) :
    ∃ g : Poly4, g ≠ 0 ∧ leCap4 (exactCap4 g) (Slim.box D w) ∧
      (∑ i ∈ range (ticks r), coins (Slim.box D w) (fixed M F D w A (prog r i) α.s)) =
        stake (Slim.box D w) (exactCap4 g) ∧
      ∀ P ∈ shelf M U D w A W r, ∀ i ≤ A, g ∣ col P i := by
  have hc := hasCap4_zCoeff hq.cap j
  have hs (i : ℕ) : prog r i + 47729 ≤ prog r (i+1) := by unfold prog; omega
  have hn' : ticks r ≤ p7000 := by have := h.narrow; unfold ticks; omega
  have he : prog r (ticks r) ≤ r + 47729 := by unfold prog ticks; omega
  have hd := pile_dvd α h.low hn hc hs hn' he (hq.mono hr) j
  refine ⟨_,pile_live α,exact_le hn hc hd,(pile_coins α).symm,?_⟩
  intro Q hQ i _
  by_cases h₀ : Q = 0
  · subst Q
    rw [col,zCoeff_coeff_sourceToPoly5]
    have hzero : zvCoeff4 0 i 0 = 0 := by
      ext x
      rw [coeff_zvCoeff4]
      simp [Koala6971.Order2.coeffAt2_zero]
    rw [hzero,map_zero]
    exact dvd_zero _
  exact pile_dvd α h.low hn hc hs hn' he (chosen hQ.1 (h.pay _ _ hQ h₀)) i

/-- Pass from the accumulated usage to a bound on one rank difference. -/
lemma row (h : Limit M F D w A W T G₀ B₀ U)
    (hq : Hold M F D w A R q) (hn : zCoeff j q ≠ 0) (α : Factors (zCoeff j q))
    (hW : R < W) (hR : ∀ r, shelf M U D w A W r ≠ ⊥ → r ≤ R)
    {m : ℚ} (hm : 1 + stake (Slim.box D w) ray4 ≤ m)
    (hi : Monotone I) (hI : ∀ r ≤ R, I r ≤
      ∑ i ∈ range (ticks r), coins (Slim.box D w) (fixed M F D w A (prog r i) α.s))
    (t r : ℕ) (hr : t ≤ r) :
    Layer.rank M U D w A W r ≤ Layer.rank M U D w A W (r+1) +
      ((A:ℚ)+1) * power (Slim.box D w) * gap m (I t)^3 := by
  have ht := h.tariff
  have hp := power_pos ht.ok ht.pos
  have hg₀ : 0 ≤ gap m (I t) := le_max_left _ _
  by_cases hbot : shelf M U D w A W r = ⊥
  · rw [rank_zero hbot,Layer.rank]
    positivity
  have hr' := hR r hbot
  obtain ⟨g,hg,hb,hl,hd⟩ := divisor h hq hn α hr' hW
  have hq' : 24 * (Slim.count (spaceLeft D w (exactCap4 g)) : ℚ) ≤
      power (Slim.box D w) * gap m (I t)^3 := by
    have he : w ≤ D := ht.ok.2.1
    have hs := space_price hb he ht.pos
    have hc : Chamber4 (spaceLeft D w (exactCap4 g)) := pack_ch ..
    refine (count_tangent hc ht.ok ht.pos).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg (stake_pos ht.ok _) (stake_pos ht.ok _)) ?_ 3) hp.le)
    have hx := (hi hr).trans ((hI _ hr').trans hl.le)
    linarith only [hm,hs,hx,show m-I t ≤ gap m (I t) from le_max_right _ _]
  have hl' : shelf M U D w A W r ≤ Amb D w A (b7000+M.overhead.toNat) (W-(r+1)+1) := by
    rw [show W-(r+1)+1=W-r by omega]
    exact inf_le_left
  have hh := drop_bound _ hl' hg hd
  rw [shelf_next (hr'.trans_lt hW)] at hh
  have he := (Nat.cast_le (α:=ℚ)).mpr hh
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he
  unfold Layer.rank
  linarith only [he,mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ (A:ℚ)+1)]

variable {m : ℕ} {e : ℕ → ℕ → ℕ} {s : Schedule}

/-- The full supply is impossible if each finite partition passes its bill. -/
theorem close (h : Limit M F D w A W T G₀ B₀ U) (hu : shelf M U D w A W 0 ≠ ⊥)
    (hv : Monotone v) (hz : z 0 = 0) (hzp : ∀ i, 0 ≤ z i)
    (hf : ∀ i < n, Force M F D w A T (v i) (z (i+1)))
    (he : ∀ j ≤ n, ∀ i < j, z i + price G₀ B₀ (norm (e i j)) ≤ z j)
    (hm : 1 + stake (Slim.box D w) ray4 ≤ norm m)
    (hs : fills 0 s = true) :
    ∃ p, Path v e n p ∧ Layer.rank M U D w A W 0 ≤
      ((A:ℚ)+1) * power (Slim.box D w) * ((bill m p s : ℚ) / 1000000^3) := by
  obtain ⟨R,hW,hR,q,hq,i,hi,hw⟩ := shelf_top h hu
  obtain ⟨α⟩ := factors_exist hi
  obtain ⟨seriesX,seriesY,hY,hX,hf',hd,hI⟩ := funded_series h hq hi hw α hv hz hzp hf
  obtain ⟨p,hp,ht⟩ := worst h.tariff.posG h.tariff.posB hz hY hX hf' hd he v m s
  have hfin (r : ℕ) (hr : p7000 ≤ r) : Layer.rank M U D w A W r = 0 :=
    rank_zero (pool_gone (by have : b7000 = 131071 := rfl; omega) (h.narrow.trans hr))
  have hrow := row h hq hi α hW hR hm (used_mono hX v) hI
  have hpos := power_pos h.tariff.ok h.tariff.pos
  refine ⟨p,hp,(integrate hfin hrow hs).trans ?_⟩
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end
end Koala7054.Layer.Persistent
