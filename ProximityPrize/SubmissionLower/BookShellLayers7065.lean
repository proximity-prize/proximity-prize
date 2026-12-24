import ProximityPrize.SubmissionLower.BookShellWeight7065
import ProximityPrize.SubmissionLower.BookShellCount7065
import ProximityPrize.SubmissionLower.BookShellBill7065

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Persistent.Shell
noncomputable section

open Finset Module
open scoped Classical BigOperators
open K1 (K)
open K1_14 (L)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (Poly4 BaseField p7000)
open Koala7000.StaticDiff (b7000 zCoeff hasCap4_zCoeff IsZFree isZFree_of_hasCap4)
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.Bezout4Cap
open Koala7024.Contact (Factors factors_exist)
open Koala7054.Columns
open Rect Rect.Ladder Rect.Ladder.LocalCount Motion Roof

structure Parcel where
  D : ℕ
  w : ℕ
  m : ℕ
  l : ℕ
  n : ℕ
  v : ℕ → ℕ
  e : ℕ → ℕ → ℕ

def Parcel.P (b : Parcel) := Slim.box b.D b.w
def Parcel.vol (b : Parcel) := power b.P
def Parcel.cost (b : Parcel) (I : ℕ → ℚ) (t : ℕ) :=
  b.vol * shell (norm b.m) (norm b.l) (I t)

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {D w A W d a r R j n : ℕ} {g q : Poly4}
  {U : Submodule L Source2} {T G₀ B₀ : ℚ} {b c : Parcel} {I : ℕ → ℚ}

structure Encloses (b c : Parcel) : Prop where
  degree : c.D ≤ b.D
  width : c.w ≤ b.w
  deg : (b.D:ℚ) - c.D + 2 ≤ (norm b.m - norm b.l) * b.D
  wid : (b.w:ℚ) - c.w + 2 ≤ (norm b.m - norm b.l) * b.w

structure Backed (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (A : ℕ) (b : Parcel) (T G₀ B₀ : ℚ) (z : ℕ → ℚ) : Prop where
  tar : Tariff b.P T G₀ B₀
  low : b.D < p7000
  pad : 1 + stake b.P ray4 ≤ norm b.m
  ineq : norm b.l ≤ norm b.m
  order : Monotone b.v
  first : z 0 = 0
  positive : ∀ i, 0 ≤ z i
  force : ∀ i < b.n, Force M F b.D b.w A T (b.v i) (z (i+1))
  fees : ∀ j ≤ b.n, ∀ i < j, z i + Layer.price G₀ B₀ (norm (b.e i j)) ≤ z j

def Funded (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (A : ℕ) (b : Parcel) := ∃ T G B z, Backed M F A b T G B z

structure Priced (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (A W : ℕ) (b : Parcel) (I : ℕ → ℚ) : Prop where
  ok : Chamber4 b.P
  pos : 0 < b.w
  pad : 1 + stake b.P ray4 ≤ norm b.m
  ineq : norm b.l ≤ norm b.m
  nonneg : ∀ t, 0 ≤ I t
  quote : ∀ s, ∃ p, Path b.v b.e b.n p ∧
    total (norm b.m) (norm b.l) I s ≤ ((bill b.m p s : ℚ) - bill b.l p s) / 1000000^3
  factor : ∀ t r, t ≤ r → r < W → witness M F b.D b.w A r →
    ∃ g : Poly4, g ≠ 0 ∧ IsZFree g ∧ leCap4 (exactCap4 g) b.P ∧
      I t ≤ stake b.P (exactCap4 g) ∧ ∀ q, Hold M F b.D b.w A r q → g ∣ q

lemma Priced.width (h : Priced M F A W b I) : b.w ≤ b.D := h.ok.2.1
lemma Priced.voltage (h : Priced M F A W b I) : 0 < b.vol := power_pos h.ok h.pos
lemma Priced.cost_nn (h : Priced M F A W b I) (t : ℕ) : 0 ≤ b.cost I t :=
  mul_nonneg h.voltage.le (shell_nn h.ineq _)

lemma used_nn {v : ℕ → ℕ} {x : ℕ → ℚ} (h : ∀ i < n, 0 ≤ x i) (r : ℕ) :
    0 ≤ used v x n r :=
  sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (h i (mem_range.mp hi))

lemma quote_of {x y z : ℕ → ℚ} (h : Backed M F A b T G₀ B₀ z)
    (h₀ : y 0 = 0) (hx : ∀ i < b.n, 0 ≤ x i)
    (hy : ∀ i ≤ b.n, z i ≤ y i)
    (hs : ∀ i < b.n, y (i+1) - y i ≤ Layer.price G₀ B₀ (x i))
    (s : Schedule) :
    ∃ p, Path b.v b.e b.n p ∧
      total (norm b.m) (norm b.l) (used b.v x b.n) s ≤
        ((bill b.m p s : ℚ) - bill b.l p s) / 1000000^3 :=
  worst_shell h.tar.posG h.tar.posB h.first h₀ hx hy hs h.fees b.v b.m b.l h.ineq s

/-- A last weighted witness controls all earlier layers in its box. Empty
    boxes can use an arbitrary valid continuation, since the factor assertion
    is only invoked in a layer where a weighted witness exists. -/
theorem pricing (h : Funded M F A b) (hW : W ≤ p7000) :
    ∃ I, Priced M F A W b I := by
  obtain ⟨T,G,B,z,h⟩ := h
  let S := (range W).filter fun r => witness M F b.D b.w A r
  by_cases hs : S.Nonempty
  · obtain ⟨R,hR,hmax⟩ := exists_max_image S id hs
    obtain ⟨hr,q,hq,j,hn,hw⟩ := mem_filter.mp hR
    obtain ⟨α⟩ := factors_exist hn
    have limit : Limit M F b.D b.w A W T G B ⊥ :=
      ⟨h.tar,h.low,hW,fun _ _ hm hne => (hne ((Submodule.mem_bot _).mp hm.2)).elim⟩
    obtain ⟨x,y,hy,hx,hyz,hfe,hI⟩ :=
      funded_series limit hq hn hw α h.order h.first h.positive h.force
    refine ⟨used b.v x b.n,h.tar.ok,h.tar.pos,h.pad,h.ineq,used_nn hx,quote_of h hy hx hyz hfe,?_⟩
    intro t r htr hwr hwit
    have hrR : r ≤ R := hmax r (mem_filter.mpr ⟨mem_range.mpr hwr,hwit⟩)
    have hc := hasCap4_zCoeff hq.cap j
    have hprog (i : ℕ) : prog r i + 47729 ≤ prog r (i+1) := by unfold prog; omega
    have hcount : ticks r ≤ p7000 := by unfold ticks; omega
    have hlast : prog r (ticks r) ≤ r + 47729 := by unfold prog ticks; omega
    have hd := pile_dvd α h.low hn hc hprog hcount hlast (hq.mono hrR) j
    have hleft := (used_mono hx b.v htr).trans (hI r hrR)
    refine ⟨_,pile_live α,isZFree_of_hasCap4 (divides_cap hn hc hd),exact_le hn hc hd,
      hleft.trans_eq (pile_coins α).symm,?_⟩
    intro f hf
    exact of_cols fun i => pile_dvd α h.low hn hc hprog hcount hlast hf i
  · let x := fun i => 1 + z (i+1)/G
    have hx (i : ℕ) (_ : i < b.n) : 0 ≤ x i :=
      add_nonneg zero_le_one (div_nonneg (h.positive _) h.tar.posG.le)
    have hy (i : ℕ) (_ : i < b.n) : z (i+1) - z i ≤ Layer.price G B (x i) :=
      (sub_le_self _ (h.positive _)).trans (slack h.tar.posG h.tar.posB (h.positive _))
    exact ⟨used b.v x b.n,h.tar.ok,h.tar.pos,h.pad,h.ineq,used_nn hx,
      quote_of h h.first hx (fun _ _ => le_rfl) hy,
      fun _ r _ hr hw => (hs ⟨r,mem_filter.mpr ⟨mem_range.mpr hr,hw⟩⟩).elim⟩

def dim (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (A r : ℕ) (b : Parcel) : ℚ := 24 * (finrank BaseField (rows M F b.D b.w A r) : ℚ)

lemma shell_bound (h : Priced M F A W b I) {J : ℕ → ℚ} (hc : Priced M F A W c J)
    (hbc : Encloses b c) {t : ℕ} (ht : t ≤ r) (hr : r < W)
    (hw : witness M F b.D b.w A r) :
    dim M F A r b ≤ dim M F A r c + ((A:ℚ)+1) * b.cost I t := by
  obtain ⟨g,hg,hz,hbox,hprice,hdiv⟩ := h.factor t r ht hr hw
  have hs := shell_count (chamber4_exactCap4 g) hbox h.pos h.width hc.pos hc.width
    hbc.degree hbc.width h.pad (by unfold norm; positivity) h.ineq hbc.deg hbc.wid hprice
  have hu := project_rows hbc.degree hbc.width hg hz hdiv
  have hv := (Nat.cast_le (α:=ℚ)).mpr hu
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hv
  change _ + ((A:ℚ)+1) * (coreCount c.D c.w (exactCap4 g) : ℚ) ≤ _ at hv
  unfold dim Parcel.cost Parcel.vol Parcel.P shell
  linarith only [hv,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (A:ℚ)+1)]

lemma core_bound (h : Priced M F A W b I) (hl : b.l = 0)
    {t : ℕ} (ht : t ≤ r) (hr : r < W) (hw : witness M F b.D b.w A r) :
    dim M F A r b ≤ ((A:ℚ)+1) * b.cost I t := by
  obtain ⟨g,hg,hz,hbox,hprice,hdiv⟩ := h.factor t r ht hr hw
  haveI : Module.Finite BaseField (multiples g b.D b.w A) := multiples_finite
  have he := Submodule.finrank_mono (rows_le hg hdiv)
  rw [multiples_rank hg] at he
  have hv := (Nat.cast_le (α:=ℚ)).mpr he
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hv
  have hc : Chamber4 (spaceLeft b.D b.w (exactCap4 g)) := pack_ch ..
  have hs := space_price hbox h.width h.pos
  change stake b.P (spaceLeft b.D b.w (exactCap4 g)) + stake b.P (exactCap4 g) ≤ 1 at hs
  have hq : 24 * (Slim.count (spaceLeft b.D b.w (exactCap4 g)) : ℚ) ≤
      b.vol * gap (norm b.m) (I t)^3 := by
    refine (count_tangent hc h.ok h.pos).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg (stake_pos h.ok _) (stake_pos h.ok _)) ?_ 3) h.voltage.le)
    linarith only [h.pad,hs,hprice,show norm b.m-I t ≤ gap (norm b.m) (I t) from le_max_right _ _]
  have hh : gap (norm b.l) (I t) = 0 := by
    rw [hl,show norm 0 = 0 by simp [norm]]
    exact max_eq_left (sub_nonpos.mpr (h.nonneg t))
  rw [Parcel.cost,shell,hh,zero_pow (by decide : 3 ≠ 0),sub_zero]
  unfold dim
  linarith only [hv,mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (A:ℚ)+1)]

end
end Koala7054.Layer.Persistent.Shell
