import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.Sky035
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate
open Finset
variable {ι : Type} {I : Finset ι} {weight t N : ι → ℚ}
variable {S T₀ TE n : ℕ}
def MoveRows.tight (J : MoveRows) (n S M T₀ TE d : ℕ) (C : DualRate)
    (R P «X» : ℕ → ℕ) : Bool :=
  J.toRows.check T₀ TE fun i =>
    C.check S (J.w i) (J.a i) (J.T i) &&
    moveCheck n S M d (J.z (i+1)) (J.a i) (J.T i) (J.u i) (J.c i) (J.D i) (J.plan i) R P «X»
theorem MoveRows.readyTight {J : MoveRows} {M : ℕ} {L : Layers (rat S M)}
    {F : Motion} {C : DualRate} {R P «X» : ℕ → ℕ}
    {cut x y z b Q : ℚ} {mode : ℕ}
    (H : F.Timed cut mode L I weight t N x y z b Q) (hX : PayTable L n S «X»)
    (hR : Roots n S F.dim R P) (hC : C.Valid F S cut)
    (h : J.tight n S M T₀ TE F.dim C R P «X» = true) :
    J.toRows.Ready S T₀ TE I weight t := by
  apply Rows.ready hR.scale h
  intro j _ hj
  rw [Bool.and_eq_true] at hj
  have hr := DualRate.check.sound hR.scale hC hj.1
  intro K hK hp hm
  have hv : Moving L F.dim (mean K weight t) (rat S (J.a j)) (rat S (J.T j)) := by
    intro i hi hiR
    obtain ⟨_,U,_,_,h⟩ := H.layer K hK hp i hi hiR
    have p := h.1
    have hcost := h.moving hr (fun k hk => H.nonneg k (hK hk)) hm (fun k hk => H.price k (hK hk))
    refine ⟨U.r₁,U.r₂/U.r₁,p.pos,p.unit,div_nonneg p.nonneg p.pos.le,p.rank,?_⟩
    apply hcost.trans_eq
    have ht := p.pos
    field_simp
  exact (moveCheck.sound hR hX F.good hr.scale hv hj.2).le
end Iris71.Certificate
end

section
set_option maxHeartbeats 1900000
set_option autoImplicit false
namespace Iris71.Certificate
open Finset
-- [ag1 esp_quinticrows_nat: outerRate]
private theorem or_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem or_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem or_sub (a b : ℕ) : Nat.sub a b = a - b := rfl

def outerRate (C : DualRate) (S T₀ s W z T k : ℕ) : Bool :=
  let v := Nat.sub z T₀
  let t2 := Nat.mul T T
  Nat.ble T₀ z && Nat.ble (Nat.add v 1) s && Nat.ble 1 T &&
  Nat.ble (Nat.add t2 (Nat.mul k v)) (Nat.mul k s) &&
  Nat.ble (Nat.mul C.second (Nat.mul (Nat.mul S S) S)) (Nat.mul (Nat.mul t2 W) C.d)
variable {n S T₀ s W z T k : ℕ} {C : DualRate} {F : Motion}
theorem outerRate.sound (hS : 0 < S) {cut : ℚ} (HC : C.Valid F S cut)
    (h : outerRate C S T₀ s W z T k = true) :
    T₀ ≤ z ∧ CoarseFit (rat S s) (rat S (z-T₀)) (rat S T) (rat S k) ∧
    F.E*F.V ≤ rat S T ^ 2 * rat S W := by
  unfold outerRate at h; dsimp only at h
  simp only [Bool.and_eq_true, Nat.ble_eq, or_add, or_mul, or_sub] at h
  obtain ⟨⟨⟨⟨hz, hv0⟩, hT0⟩, hb0⟩, hs0⟩ := h
  have hv : z - T₀ < s := by omega
  have hT : 0 < T := by omega
  have hb : T ^ 2 + k * (z - T₀) ≤ k * s := by simpa only [sq] using hb0
  have hs : C.second * S ^ 3 ≤ T ^ 2 * W * C.d := by
    have h1 : S * S * S = S ^ 3 := by ring
    have h2 : T * T * W * C.d = T ^ 2 * W * C.d := by ring
    rw [h1, h2] at hs0; exact hs0
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hd : 0 < (C.d : ℚ) := by exact_mod_cast HC.den
  refine ⟨hz,⟨rat_nonneg _ _,rat_lt hS hv,rat_pos hS hT,rat_nonneg _ _,?_⟩,
    HC.volume.trans ?_⟩
  · have hh := Nat.cast_le (α := ℚ) |>.mpr hb
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at hh
    unfold rat
    field_simp
    linarith only [hh]
  · have hh := Nat.cast_le (α := ℚ) |>.mpr hs
    push_cast at hh
    unfold rat
    field_simp
    linarith only [hh]
def CoarseRows.tight (J : CoarseRows) (n S M T₀ TE s : ℕ) (C : DualRate)
    (R P «X» U V : ℕ → ℕ) : Bool :=
  J.toRows.check T₀ TE fun i =>
    outerRate C S T₀ s (J.w i) (J.z (i+1)) (J.T i) (J.k i) &&
    coarseCheck n S M T₀ s (J.z (i+1)-T₀) (J.T i) (J.k i) (J.plan i) R P «X» U V
theorem CoarseRows.readyTight {ι : Type*} {I : Finset ι} {weight t : ι → ℚ}
    {J : CoarseRows} {M TE : ℕ} {L : Layers (rat S M)} {R P «X» U V : ℕ → ℕ}
    (H : CoarseSource L (rat S T₀) (rat S s) (F.E*F.V) I weight t)
    (hX : PayTable L n S «X») (hR : Quad n S R P U V) {cut : ℚ} (hC : C.Valid F S cut)
    (h : J.tight n S M T₀ TE s C R P «X» U V = true) :
    J.toRows.Ready S T₀ TE I weight t := by
  apply Rows.ready hR.roots.scale h
  intro j _ hj
  rw [Bool.and_eq_true] at hj
  obtain ⟨hz,hF,hT⟩ := outerRate.sound hR.roots.scale hC hj.1
  intro K hK hp hm
  have hT' := hT.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have Hc := coarse_of_debit H.gap (fun i hi => H.nonneg i (hK hi)) hp hT'
    (H.layer K hK hp)
  have hb := coarseCheck.sound hR hX hF Hc hj.2
  rw [rat_sub hz,add_sub_cancel] at hb
  exact hb.le
end Iris71.Certificate
end
section
set_option maxHeartbeats 1900000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo
open scoped Classical
variable {N : Net Ω (Fin 5)} {C M : ℕ} {E : ℚ} {L : Layers (value M)} {i : Bin}
variable {pool : Finset (Ideal R)} {row : Ideal R → Dual.Entry} {b : Ideal R → Bool}
variable {tariff : Interval.Terms E} {J : Rows} {a : Lot}

-- [ag1 esp_quinticrows_nat: lotAffords]
def Lot.affords (a : Lot) (J : Rows) : Bool :=
  allN (Nat.add J.last 1) fun j =>
    let zj := J.z j
    match Nat.ble a.stop zj with
    | true => true
    | false => Nat.ble (Nat.mul (J.w j) (Nat.sub a.stop zj)) a.denom

theorem Lot.cost (ok : a.affords J = true) (j : ℕ) (hj : j ≤ J.last) :
    value (J.w j)*max 0 (value a.stop-value (J.z j)) ≤ budget a.denom := by
  have check := allN_eq.mp ok j (Nat.lt_succ_of_le hj)
  have hx : J.w j * (a.stop - J.z j) ≤ a.denom := by
    dsimp only at check
    cases hle : Nat.ble a.stop (J.z j)
    · rw [hle] at check; exact Nat.ble_eq.mp check
    · have h1 : a.stop ≤ J.z j := Nat.ble_eq.mp hle
      have h2 : a.stop - J.z j = 0 := Nat.sub_eq_zero_of_le h1
      rw [h2, mul_zero]; exact Nat.zero_le _
  unfold value
  rcases le_total a.stop (J.z j) with h|h
  · rw [max_eq_left (sub_nonpos.mpr ((rat_le (by decide : 0 < 100000000)).mpr h)),mul_zero]
    unfold budget
    positivity
  rw [max_eq_right (sub_nonneg.mpr ((rat_le (by decide : 0 < 100000000)).mpr h))]
  rw [← rat_sub h]
  have hr := (Nat.cast_le (α:=ℚ)).mpr hx
  rw [Nat.cast_mul] at hr
  unfold rat budget
  linarith only [hr]

open Iris71.Certificate.Data
structure WindowRows where
  jet : MoveRows
  front : MoveRows
  side : CoarseRows
  widths : ℕ → ℕ

namespace WindowRows
def cap (p : WindowRows) (i : Bin) : ℕ → ℕ :=
  if i.lo = 0 then unbounded 1024 100000000 else p.widths

def clock (p : WindowRows) (i : Bin) (M : ℕ) :=
  if i.lo = 0 then decide (M ≤ 100000000) else
  clockTable 1024 100000000 215000 i.gap (i.stop-215000) 170000 i.lo 200 fourthR twoThirds p.widths

def pick (p : WindowRows) : ℕ → Rows
  | 0 => p.jet.toRows
  | 1 => p.front.toRows
  | _ => p.side.toRows

def test (p : WindowRows) (tariff : Interval.Terms E) (i : Bin) (M slot : ℕ) : Bool :=
  match slot with
  | 0 => p.jet.tight 1024 100000000 M 215000 i.stop 3 tariff.gl thirdR thirdP (p.cap i)
  | 1 => p.front.tight 1024 100000000 M 215000 i.stop 4 tariff.hl fourthR fourthP (p.cap i)
  | _ => p.side.tight 1024 100000000 M 215000 i.stop i.gap tariff.gl
      fourthR fourthP (p.cap i) cumU cumV

def threshold (k : ℕ) (first : Bool) : ℕ :=
  match k with
  | 0 => if first then 4500 else 4830
  | 1 => if first then 3700 else 4500
  | 2 => 3700
  | 3 => if first then 3700 else 4500
  | _ => 2000
def serves (k : ℕ) (i : Bin) : ℕ → Bool
  | 0 => decide (i.lo ≤ threshold k true)
  | 1 => decide (i.lo ≤ threshold k false)
  | _ => true

def valid (p : WindowRows) (tariff : Interval.Terms E) (i : Bin) (M k : ℕ) : Bool :=
  p.clock i M &&
  (if serves k i 0 then p.test tariff i M 0 else true) &&
  (if serves k i 1 then p.test tariff i M 1 else true) &&
  p.test tariff i M 2 &&
  (fees k i).lots.all fun a => if serves k i a.slot then a.affords (p.pick a.slot) else true

def Booked (k M : ℕ) (tariff : Interval.Terms E) (i : Bin) : Prop :=
  ∃ p : WindowRows, p.valid tariff i M k = true
def Scheduled (k M : ℕ) (tariff : Interval.Terms E) (l : List Bin) : Prop :=
  ∀ i ∈ l, Booked k M tariff i
theorem cons {k M : ℕ} {tariff : Interval.Terms E} {l : List Bin}
    (h : Booked k M tariff i) (hs : Scheduled k M tariff l) : Scheduled k M tariff (i::l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|h'
  · exact h
  exact hs a h'
theorem empty {k M : ℕ} {tariff : Interval.Terms E} : Scheduled k M tariff [] := by
  intro a ha
  simp at ha

variable {p : WindowRows} {j : Bin} {l : List Bin} {cost : ℕ → ℕ → Prop} {G : ℕ}

theorem pay (sv : WindowSurvey N G C E L) (loc : Located N C L cost l i j)
    (hc : p.clock i M = true) : PayTable L 1024 100000000 (p.cap i) := by
  have hq : ClockPressure L (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo) :=
    fun a ha hr hz => EitherPane.row loc.lower sv.left sv.right a ha hr hz
  obtain ⟨hs,hδ,ht,hu⟩ := clock_range loc.valid
  unfold clock at hc
  unfold cap
  split
  next hlo =>
    rw [ite_eq_left hlo] at hc
    have ha : M ≤ 100000000 := of_decide_eq_true hc
    apply PayTable.free (by decide) (by decide)
    exact (Dual.val_le.mpr ha).trans (by norm_num [Dual.val,Dual.unit,rat])
  next hlo =>
    rw [ite_eq_right hlo] at hc
    have hδ' : 0 < i.stop - 215000 := by
      by_contra! h
      rw [show i.stop - 215000 = 0 by omega] at hδ
      norm_num [value,rat] at hδ
    have hs' : 0 < i.gap := by
      by_contra! h
      rw [show i.gap = 0 by omega] at hs
      norm_num [value,rat] at hs
    exact clockTable.pay fourthRoots twoThirdsValid hs' hδ'
      (Dual.val_le.mp (ht.trans hu)) (by decide) (by decide) (Nat.pos_of_ne_zero hlo) hc hq le_rfl

theorem ready (src : FourSources tariff N C L i pool row)
    (hd : i.check = true) (hx : PayTable L 1024 100000000 (p.cap i)) (slot : ℕ)
    (ok : p.test tariff i M slot = true) :
    (p.pick slot).Ready 100000000 215000 i.stop pool (fun P => coord slot (row P)) (fun P => (row P).t) := by
  have he : tariff.g.E*tariff.g.V = E*Dual.V := by rw [tariff.gc.heavy,tariff.gc.volume]
  have hb := src.B
  have hj := src.J
  rw [← he] at hb hj
  have hg : tariff.g.dim = 3 := tariff.gc.size
  have hh : tariff.h.dim = 4 := tariff.hc.size
  match slot with
  | 0 =>
    have roots : Roots 1024 100000000 tariff.g.dim thirdR thirdP := by rw [hg]; exact thirdRoots
    refine MoveRows.readyTight (J:=p.jet) src.jet hx roots tariff.gv
      ?_
    rw [hg];exact ok
  | 1 =>
    have roots : Roots 1024 100000000 tariff.h.dim fourthR fourthP := by rw [hh]; exact fourthRoots
    refine MoveRows.readyTight (J:=p.front) src.plane hx roots tariff.hv
      ?_
    rw [hh];exact ok
  | 2 => exact CoarseRows.readyTight (J:=p.side) hb hx commonQuad tariff.gv ok
  | _+3 => exact CoarseRows.readyTight (J:=p.side) hj hx commonQuad tariff.gv ok

theorem receipt {k : ℕ} (good : Booked k M tariff i)
    (sv : WindowSurvey N G C E L) (loc : Located N C L cost l i j)
    (src : FourSources tariff N C L i pool row) (reg : Register N C E i pool b row)
    (a : Lot) (ha : a ∈ (fees k i).lots) (hs : serves k i a.slot = true) : GridBound pool row a := by
  obtain ⟨p,check⟩ := good
  simp only [valid,Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨hc,hg⟩,hh⟩,hb⟩,ht⟩ := check
  have claim (s : ℕ) (h : serves k i s = true) : p.test tariff i M s = true := by
    match s with
    | 0 => rwa [if_pos h] at hg
    | 1 => rwa [if_pos h] at hh
    | _+2 => exact hb
  have enough : a.affords (p.pick a.slot) = true := by
    have hz := List.all_eq_true.mp ht a ha
    rwa [if_pos hs] at hz
  refine ⟨(p.pick a.slot).last,(fun j => value ((p.pick a.slot).w j)),
    (fun j => value ((p.pick a.slot).z j)),value 215000,value i.stop,
    ready (p:=p) src loc.valid (pay (p:=p) sv loc hc) _ (claim _ hs),?_,Lot.cost enough⟩
  refine ⟨?_,reg.time,reg.stop⟩
  match a.slot with
  | 0 => exact src.jet.nonneg
  | 1 => exact src.plane.nonneg
  | 2 => exact src.B.nonneg
  | _+3 => exact src.J.nonneg

end WindowRows
end Iris71.Certificate.Corridor.Auction
end
