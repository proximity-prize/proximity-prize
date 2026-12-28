-- PairPrefix
import ProximityPrize.SubmissionLower.HingeFast
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section PairPrefix
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}

theorem volume_twice (ha : w≤a) (t : ℕ) :
    2 * vol a w t = (w+1-t)*(num t)*(2*a+1+t%2+num t-w) := by
  rw [←volume ha,tail_sum,mul_sum,sum_congr rfl (fun i hi => cross ha (mem_range.mp hi)),
    ←mul_sum,ascending,mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]

theorem volume_prefix (ha : w≤a) (j : ℕ) :
    (strip a w j).card = ∑ t ∈ range j,vol a w t := by
  induction j with
  | zero => simp [strip]
  | succ j ih =>
    have h := row_split a w 0 j
    rw [slices,ite_eq_left (Nat.zero_le j),Nat.sub_zero,volume ha] at h
    rw [sum_range_succ,←ih]
    exact h

theorem strip_all (ha : w≤a) : (strip a w (w+1)).card=massFast a w := by
  rw [←mass_fast ha,sizeBox]
  refine congrArg Finset.card (filter_true_of_mem ?_)
  intro x hx
  rw [tail_eq]
  rw [entry,ord_eq] at hx
  omega

/-- Four times the total volume in q complete groups of six rows.
The remaining width is u and x is twice the total degree plus one minus the width. -/
def periodTotal (q u x : ℕ) :=
  (Nat.mul q (Nat.add (Nat.add (Nat.add (Nat.mul x (Nat.add (Nat.add (Nat.mul q (Nat.add (Nat.add (Nat.mul 12 q) (Nat.mul 6 u)) 21)) (Nat.mul 4 u)) 9)) (Nat.mul q (Nat.add (Nat.add (Nat.mul q (Nat.add (Nat.add (Nat.mul 6 q) (Nat.mul 4 u)) 20)) (Nat.mul 7 u)) 21))) (Nat.mul 3 u)) 7))

def periodTail (q u x r : ℕ) :=
  let y := (Nat.mul (Nat.mul (Nat.add u 1) (Nat.add q 1)) (Nat.add x (Nat.add q 1)))
  let y1 := (Nat.add y (Nat.mul (Nat.mul u q) (Nat.add (Nat.add x 1) q)))
  let y2 := (Nat.add y1 (Nat.mul (Nat.mul (Nat.sub u 1) (Nat.add q 1)) (Nat.add x (Nat.add q 1))))
  let y3 := (Nat.add y2 (Nat.mul (Nat.mul (Nat.sub u 2) (Nat.add q 1)) (Nat.add (Nat.add x 1) (Nat.add q 1))))
  let y4 := (Nat.add y3 (Nat.mul (Nat.mul (Nat.sub u 3) (Nat.add q 1)) (Nat.add x (Nat.add q 1))))
  match r with
  | 0 => y
  | 1 => y1
  | 2 => y2
  | 3 => y3
  | 4 => y4
  | _ => (Nat.add y4 (Nat.mul (Nat.mul (Nat.sub u 4) (Nat.add q 1)) (Nat.add (Nat.add x 1) (Nat.add q 1))))

def prefixMass (a w j : ℕ) :=
  let q := (Nat.div j 6)
  let u := (Nat.sub w (Nat.mul 6 q))
  let x := (Nat.sub (Nat.add (Nat.mul 2 a) 1) w)
  Nat.div (Nat.add (periodTotal q u x) (Nat.mul 2 (periodTail q u x (Nat.mod j 6)))) 4

private theorem use_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem use_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem use_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem use_div (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem use_mod (a b : ℕ) : Nat.mod a b = a % b := rfl

private def rowTerm (q u x r : ℕ) :=
  let k := if r=1 then q else q+1
  (u+1-r)*k*(x+r%2+k)
private theorem period_row (ha : w≤a) (hq : 6*q≤w) (hr : r<6) :
    2*vol a w (6*q+r) = rowTerm q (w-6*q) (2*a+1-w) r := by
  have hn : num (6*q+r) = (if r=1 then q else q+1) := by
    unfold num
    split <;> omega
  rw [volume_twice ha, hn, show w+1-(6*q+r) = w-6*q+1-r by omega,
    show (6*q+r)%2=r%2 by omega,
    show 2*a+1+r%2+(if r=1 then q else q+1)-w =
      2*a+1-w+r%2+(if r=1 then q else q+1) by omega]
  rfl

private def periodSum (a w j : ℕ) := 4 * ∑ t ∈ range j, vol a w t

private theorem period_step (ha : w≤a) (hq : 6*q≤w) (hr : r<6) :
    periodSum a w (6*q+(r+1)) = periodSum a w (6*q+r) +
      2*rowTerm q (w-6*q) (2*a+1-w) r := by
  rw [← Nat.add_assoc, periodSum, periodSum, sum_range_succ, Nat.mul_add,
    ←period_row ha hq hr, ←Nat.mul_assoc]
private theorem period_end (ha : w≤a) (hq : 6*q≤w) (hr : r<6) :
    periodSum a w (6*q+(r+1)) = periodSum a w (6*q) +
      2*periodTail q (w-6*q) (2*a+1-w) r := by
  induction r with
  | zero => exact period_step ha hq hr
  | succ r ih =>
    rw [period_step ha hq hr, ih (by omega), Nat.add_assoc, ←Nat.mul_add]
    have hr' : r<5 := by omega
    interval_cases r <;> rfl
private theorem period_full (ha : w≤a) (hq : 6*q≤w) :
    periodSum a w (6*q) = periodTotal q (w-6*q) (2*a+1-w) := by
  induction q with
  | zero => simp [periodSum, periodTotal]
  | succ q ih =>
    have hb : 6*q≤w := by omega
    rw [show 6*(q+1) = 6*q+(5+1) by omega,period_end ha hb (by decide : 5<6),ih hb]
    generalize he : w-(6*q+(5+1)) = u
    rw [show w-6*q=u+6 by omega]
    generalize 2*a+1-w=x
    simp only [periodTotal, periodTail, use_add, use_sub, use_mul, use_div, use_mod]
    rw [show u+6-1=u+5 by omega, show u+6-2=u+4 by omega,
      show u+6-3=u+3 by omega, show u+6-4=u+2 by omega]
    ring

theorem prefix_eq (ha : w≤a) (hj : j≤w) (hp : 0<j) :
    (strip a w (j+1)).card=prefixMass a w j := by
  have hb : 6*(j/6)≤w := by omega
  have he := period_end ha hb (Nat.mod_lt j (by decide : 0<6))
  rw [period_full ha hb,show 6*(j/6)+(j%6+1)=j+1 by omega] at he
  rw [volume_prefix ha, prefixMass]
  simp only [use_add, use_sub, use_mul, use_div, use_mod]
  rw [←he,periodSum,Nat.mul_div_cancel_left _ (by decide)]
end Aster71.Swell
end
end PairPrefix

section PairTiers
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}


variable {z : ℕ}

theorem row_sum (a w q j : ℕ) :
    (∑ t ∈ range j,(Banner.row a w q t).card) = (strip a w (j-q)).card := by
  induction j with
  | zero => simp [strip]
  | succ j ih => rw [sum_range_succ,ih,row_split]

theorem inc_sum (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card) (j : ℕ) :
    (∑ t ∈ range j,increment a w b u q t) =
      (strip a w j).card - (strip (a-b) (w-u) (j-q)).card := by
  have he := sum_congr (s₁:=range j) rfl (fun t _ =>
    show increment a w b u q t+(Banner.row (a-b) (w-u) q t).card=(Banner.row a w 0 t).card from
      Nat.sub_add_cancel (hf t))
  rw [sum_add_distrib,row_sum,row_sum,Nat.sub_zero] at he
  omega

theorem strip_mono (a w : ℕ) (h : i≤ j) :
    (strip a w i).card ≤ (strip a w j).card :=
  card_le_card (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le
    (mem_filter.mp hx).2 h⟩)

theorem inc_full (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (ha : w≤a) (hr : w-u≤a-b) (hq : q≤u) (hu : u≤w) :
    (∑ t ∈ range (w+1),increment a w b u q t) ≤ massFast a w-massFast (a-b) (w-u) := by
  rw [inc_sum hf,strip_all ha,←strip_all hr]
  exact Nat.sub_le_sub_left (strip_mono _ _ (by omega)) _

def partialMass (a w b u j : ℕ) :=
  prefixMass a w j - prefixMass (a-b) (w-u) (j-3)

theorem inc_part (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (ha : w≤a) (hr : w-u≤a-b) (ht : 4≤ j) (hj : j+u≤w) (hq : 3≤q) :
    partialMass a w b u j ≤ (∑ t ∈ range (j+1),increment a w b u q t) := by
  rw [inc_sum hf,partialMass,←prefix_eq ha (by omega) (by omega),←prefix_eq hr (by omega) (by omega)]
  exact Nat.sub_le_sub_left (strip_mono _ _ (by omega)) _

theorem piece_sum (f : ℕ → ℕ) (hi : i≤w) (c : ℕ) :
    (∑ t ∈ range (w+1),f t*(if t≤ i then c else 0)) =
      (∑ t ∈ range (i+1),f t)*c := by
  have he : (range (w+1)).filter (fun t => t≤ i)=range (i+1) := by
    ext t; simp only [mem_filter,mem_range];omega
  simp_rw [mul_ite,mul_zero]
  rw [←sum_filter,he,sum_mul]

structure Tiers where
  cap : ℕ
  z : ℕ
  levels : List (ℕ × ℕ)

namespace Tiers
def cost (h : Tiers) (_a _w _b _u _i _j : ℕ) := h.cap
def stop (w u q k : ℕ) := min (w-u) ((6*k+5)/q)
def first (z : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => z
  | p::_ => p.2
def feeAt (w u z q t : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => z
  | p::ps => if t ≤ stop w u q p.1 then p.2 else feeAt w u z q t ps
def rowFee (h : Tiers) (w u q t : ℕ) := feeAt w u h.z q t h.levels
def rebate (a w b u z q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p::ps =>
    let s := stop w u q p.1
    (if q<s then (prefixMass a w s - prefixMass (a-b) (w-u) (s-q))*(first z ps-p.2)
      else 0) + rebate a w b u z q ps

def valid (z : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | p::ps => decide (p.2 ≤ first z ps) && valid z ps
theorem lowFee {ps : List (ℕ × ℕ)} (hv : valid z ps) :
    first z ps ≤ feeAt w u z q t ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    rw [feeAt,first]
    split
    · exact le_rfl
    exact hv.1.trans (ih hv.2)

theorem savings {ps : List (ℕ × ℕ)}
    (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (ha : w≤a) (hr : w-u≤a-b) (hq : 3≤q) (hu : q≤u) (huw : u≤w)
    (hv : valid z ps) :
    (∑ t ∈ range (w+1),increment a w b u q t*feeAt w u z q t ps) +
      rebate a w b u z q ps ≤ (massFast a w - massFast (a-b) (w-u))*z := by
  induction ps with
  | nil =>
    simp only [rebate,feeAt,add_zero,←sum_mul]
    exact Nat.mul_le_mul_right _ (inc_full hf ha hr hu huw)
  | cons p ps ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    let s := stop w u q p.1
    have hs : s≤w-u := min_le_left .. 
    let g := first z ps-p.2
    let f := increment a w b u q
    have h₁ := sum_le_sum (s:=range (w+1)) (fun t _ =>
      show f t*feeAt w u z q t (p::ps) + f t*(if t≤s then g else 0) ≤
        f t*feeAt w u z q t ps by
        rw [←mul_add,feeAt]
        have ht := lowFee (w:=w) (u:=u) (t:=t) (q:=q) hv.2
        change f t*((if t≤s then p.2 else _) + _) ≤ _
        apply Nat.mul_le_mul_left
        unfold g
        split <;> omega)
    rw [sum_add_distrib,piece_sum f (by omega : s≤w)] at h₁
    have h₂ := ih hv.2
    rw [rebate]
    unfold f g s at h₁
    split
    · rename_i h
      have he : prefixMass a w s - prefixMass (a-b) (w-u) (s-q) =
          ∑ t ∈ range (s+1),increment a w b u q t := by
        change q<s at h
        rw [inc_sum hf,←prefix_eq ha (by omega) (by omega),
          ←prefix_eq hr (by omega) (by omega),show s+1-q=s-q+1 by omega]
      unfold s at he
      rw [he]
      omega
    · omega
end Tiers
end Aster71.Swell
end
end PairTiers

section PairBill
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests

def plainGross (b u a w : ℕ) : ℕ :=
  let s := plainHorizontal b u
  let t := vertical u
  117445 ^ 2 * t * ((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)

def plainBill (b u a w : ℕ) : ℕ := (plainGross b u a w + 35999999)/36000000

def plainBillRate (b u : ℕ) := plainBill b u (b-1) (u-2)

theorem plainGross_identity (ht : vertical u₁≤plainHorizontal b u₁) (a w : ℕ) :
    (plainGross b u₁ a w:ℚ) = 36 * plainPrice b u₁ a w := by
  have he : 11*u₁*w*vertical u₁ ≤
      (6*u₁*a+6*w*b)*vertical u₁+12*u₁*w*plainHorizontal b u₁ := by
    refine (Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  unfold plainGross plainPrice
  rw [Nat.cast_mul,Nat.cast_sub he]
  unfold Census.mixed
  push_cast
  ring

theorem plainPrice_le (hp : admitted b u₁) (a w : ℕ) :
    plainPrice b u₁ a w ≤ 1000000*(plainBill b u₁ a w:ℚ) := by
  have he := plainGross_identity hp.bounds.2.2.1.le a w
  have hh : (plainGross b u₁ a w:ℚ) ≤ 36000000*(plainBill b u₁ a w:ℚ) := by
    exact_mod_cast (show plainGross b u₁ a w ≤ 36000000*plainBill b u₁ a w by unfold plainBill;omega)
  linarith only [he,hh]


variable {u : ℕ}
def plainBoth (b u a w l : ℕ) := 2*l*plainBill b u a w
def plainDrift (b u l : ℕ) := l*plainBillRate b u

structure plainOffer (b u a w l e p : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1007*k<y
  cap : y≤1007*l
  gain : Cut p (1007*(plainBoth b u a w l+plainDrift b u l)) (plainDrift b u l)
    (1007*plainBoth b u a w l*47273) y (y-1007*k) y (y/1007)
  bend : Cut p (1007*(plainBoth b u a w l+plainDrift b u l)) (plainDrift b u l)
    (1007*plainBoth b u a w l*hazard u) y (y-1007*k) e (y/1007)
def plainNodeTest (b u a w l e p k y : ℕ) :=
  let m := plainBoth b u a w l
  let n := plainDrift b u l
  decide (1007*k<y ∧ y≤1007*l) &&
    oldCutTest p (1007*(m+n)) n (1007*m*47273) y (y-1007*k) y y &&
    oldCutTest p (1007*(m+n)) n (1007*m*hazard u) y (y-1007*k) e y

theorem plainNode_sound (he : 0<e) (h : plainNodeTest b u a w l e p k j=true) :
    plainOffer b u a w l e p k j := by
  simp only [plainNodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := oldCut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := oldCut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

theorem plainOffer.slope {y : ℚ} (he : 0<e) (h : plainOffer b u a w l e p k y) :
    ∃ κ μ τ : ℚ,47273≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1007=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash p (plainBoth b u a w l) (plainDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47273 ((hazard u:ℚ)*y/e)
  have hk : 47273≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1007/κ,y/1007,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,oldSlash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]
theorem Slash.plainToll (hp : admitted b u) (hl : l<4000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash p (plainBoth b u a w l) (plainDrift b u l) k μ τ) :
    Deck.shared l k μ τ (plainPrice b u a w) (plainPrice b u (b-1) (u-2)) ≤
      1000000*((p:ℚ)+4) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*τ*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hx : 0≤x := by unfold x;positivity
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*plainPrice b u a w ≤ 1000000*(plainBoth b u a w l:ℚ) := by
    unfold plainBoth
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (plainPrice_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*plainPrice b u (b-1) (u-2) ≤ 1000000*x*(plainDrift b u l:ℚ) := by
    unfold plainDrift plainBillRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (plainPrice_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
    (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (plainDrift b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(plainBoth b u a w l:ℚ)+1000000*(τ+1)*(plainDrift b u l:ℚ))/(τ*τ) =
      1000000*(((plainBoth b u a w l:ℚ)+plainDrift b u l)/(τ*τ)+(plainDrift b u l:ℚ)/τ) := by
    field_simp
    <;> ring
  rw [he,mul_div_assoc]
  change ((plainBoth b u a w l:ℚ)+plainDrift b u l)/(τ*τ)+(plainDrift b u l:ℚ)/τ+(plainBoth b u a w l:ℚ)/D<_ at hh
  linarith only [hh]


end Aster71.Swell
end
end PairBill
