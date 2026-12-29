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

theorem row_balance (ha : w≤a) (hj : j+1≤w) (ht : t≤j+1) :
    2*vol a w t+(w-(j+1))*(vol (a-1) j t + vol (a-(w-(j+1))) j t) =
    2*vol (a-(w-(j+1))) (j+1) t+
      (w-(j+1))*(vol a (j+1) t+vol (a-(w-(j+1))+1) (j+1) t) := by
  let d := w-(j+1)
  let x := a-d
  let y := x-j
  let z := j+1-t
  have hx : j+1≤x := by unfold x d;omega
  have hw : w=j+1+d := by unfold d;omega
  have ha' : a=x+d := by unfold x d;omega
  change 2*vol a w t+d*(vol (a-1) j t+vol x j t) =
    2*vol x (j+1) t+d*(vol a (j+1) t+vol (x+1) (j+1) t)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  rw [mul_add,←mul_assoc, mul_comm 2 2, mul_assoc,volume_twice ha,
    mul_left_comm 2 d,mul_add 2 (vol _ _ _),volume_twice (by omega),volume_twice (by omega),
    mul_add 2,volume_twice (by omega),mul_left_comm 2 d,
    mul_add 2 (vol _ _ _),volume_twice (by omega),volume_twice (by omega)]
  rw [show w+1-t=z+d+1 by unfold z;omega,
    show j+1+1-t=z+1 by unfold z;omega,
    show j+1-t=z by rfl,
    show 2*a+1+t%2+num t-w = x+y+d+t%2+num t by unfold y;omega,
    show 2*(a-1)+1+t%2+num t-j=x+y+2*d-1+t%2+num t by unfold y;omega,
    show 2*x+1+t%2+num t-j=x+y+1+t%2+num t by unfold y;omega,
    show 2*x+1+t%2+num t-(j+1)=x+y+t%2+num t by unfold y;omega,
    show 2*a+1+t%2+num t-(j+1)=x+y+2*d+t%2+num t by unfold y;omega,
    show 2*(x+1)+1+t%2+num t-(j+1)=x+y+2+t%2+num t by unfold y;omega,
    show x+y+2*d-1=x+(y-1)+2*d by unfold y;omega]
  generalize hy : y-1=i
  have he : y=i+1 := by unfold y at *;omega
  rw [he]
  ring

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

theorem strip_more (ha : w≤a) (hj : w≤j) :
    (∑ t ∈ range (j+1),vol a w t) = massFast a w := by
  rw [←volume_prefix ha,←strip_all ha]
  congr 1
  ext x
  rw [strip_mem,strip_mem,tail_eq,ord_eq]
  omega

def prefixMass (a w j : ℕ) :=
  let d := w-j
  (2*massFast (a-d) j + d*(massFast a j + massFast (a-d+1) j)
    -d*(massFast (a-1) (j-1) + massFast (a-d) (j-1)))/2

theorem prefix_eq (ha : w≤a) (hj : j≤w) (hp : 0<j) :
    (strip a w (j+1)).card=prefixMass a w j := by
  cases j with
  | zero => omega
  | succ j =>
    have h := sum_congr (s₁:=range (j+1+1)) rfl
      (fun t ht => row_balance ha hj (Nat.le_of_lt_succ (mem_range.mp ht)))
    simp only [sum_add_distrib,←mul_sum] at h
    rw [strip_more (by omega : j≤a-1) (by omega),
        strip_more (by omega : j≤a-(w-(j+1))) (by omega),
        strip_more (by omega : j+1≤a-(w-(j+1))) le_rfl,
        strip_more (by omega : j+1≤a) le_rfl,
        strip_more (by omega : j+1≤a-(w-(j+1))+1) le_rfl] at h
    rw [volume_prefix ha,prefixMass, Nat.succ_sub_one, ←h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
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
  117532 ^ 2 * t * ((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)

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
  step : 0<k
  above : 1007*k<y
  cap : y≤1007*l
  gain : Cut p (1007*(plainBoth b u a w l+plainDrift b u l)) (plainDrift b u l)
    (39*1007*plainBoth b u a w l*47253) y (y-1007*k) (38*y+40*1007*k) (y/1007)
  bend : Turn p (plainBoth b u a w l) (plainDrift b u l)
    (plainBoth b u a w l*hazard u) k (y-1007*k) e (y/1007)

def plainNodeTest (b u a w l e p k y : ℕ) :=
  let m := plainBoth b u a w l
  let n := plainDrift b u l
  decide (0<k ∧ 1007*k<y ∧ y≤1007*l) &&
    cutTest p (1007*(m+n)) n (39*1007*m*47253) y (y-1007*k) (38*y+40*1007*k) y &&
    cutTest p (1007*(m+n)) n (39*1007*(m*hazard u)*y) y (y-1007*k) ((38*y+40*1007*k)*e) y

theorem plainNode_sound (he : 0<e) (h : plainNodeTest b u a w l e p k j=true) :
    plainOffer b u a w l e p k j := by
  simp only [plainNodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
    (show 0<38*j+40*1007*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_sub ha.le] at hx
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

theorem plainOffer.slope {y : ℚ} (he : 0<e) (h : plainOffer b u a w l e p k y) :
    ∃ κ μ τ : ℚ,47253≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1007=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF p (plainBoth b u a w l) (plainDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47253 ((hazard u:ℚ)*y/e)
  have hk : 47253≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1007/κ,y/1007,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

theorem SlashF.plainToll (hp : admitted b u) (hl : l<4000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF p (plainBoth b u a w l) (plainDrift b u l) k μ τ) :
    Deck.sharpened l k μ τ (plainPrice b u a w) (plainPrice b u (b-1) (u-2)) ≤
      1000000*((p:ℚ)+4) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*Gauge.shiftWidth μ τ k*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hx : 0≤x := by unfold x;positivity
  have hD : 0<D := mul_pos (mul_pos hμ
    (Gauge.shiftWidth_pos μ hτ (by exact_mod_cast hk₀ : (0:ℚ)<k))) (sub_pos.mpr hk)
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
