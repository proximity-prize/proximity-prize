import ProximityPrize.SubmissionLower.BendRows
import ProximityPrize.SubmissionLower.DoubleGuard
import ProximityPrize.SubmissionLower.BevelGridTwo
import ProximityPrize.SubmissionLower.BevelRate
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section MixedTotal
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Aster71.LinearRows
variable {a b u w t : ℕ}

/-- Evaluate the integral by two natural products and one final subtraction. -/
def plain (a w t : ℕ) :=
  let z := w+t/2-2*t
  let n := min (t/2+1) (w+t/2+1-2*t)
  let h := 2*(a-(t-t/2))+2
  n*(6*(z+1)*(h-z)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12

theorem plain_eq (ha : w ≤ a) (t : ℕ) : plain a w t = vol a w t := by
  let z := rem w t
  let n := length w t
  let h := 2*(a-cut t)+2
  have hz : z ≤ h := by unfold h z rem cut;omega
  let L := 6*(z+1)*(h-z)+(n-1)*(2*n-1)
  let R := 3*(h+1)*(n-1)
  have hh : (2:ℤ)*(a-cut t:ℕ)+2-(z:ℤ) = ↑(h-z) := by unfold h at *;omega
  have he : integrated z (↑(h-z:ℕ)) n = (↑(n*L):ℤ)-↑(n*R) := by
    unfold integrated L R
    by_cases hn : n = 0
    · simp [hn]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub hz,Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ 2*n by omega)]
    ring
  change n*(L-R)/12=(integrated z (2*(a-cut t:ℕ)+2-(z:ℤ)) n/12).toNat
  rw [hh,he,Nat.mul_sub]
  omega

def simple (a w b u q t : ℕ) :=
  plain a w t - (if q ≤ t then plain (a-b) (w-u) (t-q) else 0)

theorem simple_eq (ha : w≤a) (ht : w-u ≤ a-b) (q : ℕ) :
    simple a w b u q = count a w b u q := by
  funext t
  simp only [simple,count,plain_eq ha,plain_eq ht]
end Aster71.LinearRows

namespace Aster71.Swell
variable {a b c d e i j l q r u w x z : ℕ} {xs : List Node}
open Finset
theorem cropRow (i x : ℕ) (xs : List Node) (a w b u : ℕ) :
    rowSeries (LinearRows.simple a w b u 3) w 5 9 0 i x xs =
    rowSeries (LinearRows.simple a w b u 3) (2*w/3) 5 9 0 i x xs := by
  rw [rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
  symm
  refine sum_subset (fun t ht => ?_) ?_
  · simp only [mem_Ico] at ht ⊢
    omega
  intro t ht hn
  simp only [mem_Ico] at ht hn
  have h₀ : w+t/2+1-2*t = 0 := by omega
  have hz : LinearRows.plain a w t = 0 := by
    simp only [LinearRows.plain,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
  rw [LinearRows.simple,hz,Nat.zero_sub,zero_mul]

end Aster71.Swell
end
end MixedTotal

section BevelBank
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

def planD (b a w z p r : ℕ) (cuts : List ℕ) : RowPlan where
  eval := fun t => clearRow a w z p r 0 t-clearRow (a-b) (w-6) (z-2) (p-r) r (2*r) t
  stride := if r=2 then 2 else 6
  valid := fun i j => if r=2 then
    twoInterval w z p 0 i j && twoInterval (w-6) (z-2) (p-r) (2*r) i j
    else threeInterval w z p 0 i j && threeInterval (w-6) (z-2) (p-r) (2*r) i j
  breaks := cuts

def OrderedD (b a w z p r : ℕ) := ∀ t : ℕ,
    (rowC (a-b) (w-6) (z-2) (p-r) r (2*r) t).card ≤ (rowC a w z p r 0 t).card

theorem planD_sound (ha : WindowFit a w z p) (hr : r=2 ∨ r=3)
    (ht : WindowFit (a-b) (w-6) (z-2) (p-r)) (ho : OrderedD b a w z p r) :
    (planD b a w z p r cuts).Sound (incrementC a w z p r b 6 (2*r)) := by
  constructor
  · simp only [planD]
    split <;> decide
  · intro t
    simp only [planD,incrementC,Nat.cast_sub (ho t),mul_sub,clearRow]
    simp only [
      DoubleCut.volume_eq ha.cap.tall hr,DoubleCut.volume_eq ht.cap.tall hr]
  · intro i j hh
    rcases hr with rfl|rfl
    · simp only [planD,ite_true,Bool.and_eq_true] at hh ⊢
      exact (two_series ha hh.1).sub (two_series ht hh.2)
    simp only [planD,show ¬(3:ℕ)=2 by decide,ite_false,Bool.and_eq_true] at hh ⊢
    exact (three_series ha hh.1).sub (three_series ht hh.2)

theorem bankD (ha : WindowFit a w z p) (hr : r=2 ∨ r=3)
    (ht : WindowFit (a-b) (w-6) (z-2) (p-r))
    (hs : (planD b a w z p r cuts).full w 0 i x xs=some c)
    (ho : OrderedD b a w z p r) :
    (∑ t ∈ range (w+1),incrementC a w z p r b 6 (2*r) t*bdr 6 6 i x xs t) ≤ c := by
  have he := RowPlan.full_sound (planD_sound ha hr ht ho) (Nat.zero_le _) hs
  rw [←range_eq_Ico] at he
  simp only [bdr,show 6*radius 6=6 by decide,show ∀ t:ℕ,6*t/6=t by intro t;omega]
  exact he

end Aster71.Swell
end
end BevelBank

section BevelCards
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤cash b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<18000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix b u a w l e i x xs=true) :
    Basics b u a w l e ∧ chainMix b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

structure Card (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,start u≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),increment a w b u q t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (r t)

theorem card (h : pageMix b u a w l e i x xs=true)
    (hs : ∀ q,start u≤q → q≤u → rowSeries (count a w b u q) w u q 0 i x xs ≤ c) :
    Card b u a w l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,fun q hq hk => ⟨bdr u q i x xs,?_,fun t ht => bdr_mix ha.positive hk ht hc⟩⟩
  have hp : 0<q := by unfold start at hq;split at hq <;> omega
  have hv := hs q hq hk
  rw [rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
  rw [total_eq ha.large ha.residual,total,Contact.loop_eq]
  exact hv

structure CardC (b u a w z l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Clipped.incrementC a w z b u u t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l e u t (r t)

theorem cardC (h : pageMix b u a w l e i x xs=true) (hu : 0<u)
    (hf₁ : fitsTest a w z=true) (hf₂ : fitsTest (a-b) (w-u) (z-2)=true)
    (hs : rowSeries (countC a w z b u u) w u u 0 i x xs≤c) :
    CardC b u a w z l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,bdr u u i x xs,?_,fun t ht => bdr_mix ha.positive le_rfl ht hc⟩
  rw [rowSeries_eq _ hu (Nat.zero_le _),←range_eq_Ico] at hs
  rw [totalC_eq (fits_sound hf₁) (fits_sound hf₂),totalC,Contact.loop_eq]
  exact hs

structure CardD (b u a w z p r l e c : ℕ) : Prop extends Basics b u a w l e where
  rule : r=2 ∨ r=3
  supply : OrderedD b a w z p r → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e u t (f t)

def withinCardCost (c : ℕ) (o : Option ℕ) : Bool :=
  match o with
  | none => false
  | some z => decide (z≤c)

theorem withinCardCost_sound {o : Option ℕ} (h : withinCardCost c o=true) :
    ∃ z, o=some z ∧ z≤c := by
  cases o with
  | none => contradiction
  | some z => exact ⟨z,rfl,of_decide_eq_true h⟩

-- [ag1 esp_rowplan_nat: cardDCheckFast]
private theorem rp_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem rp_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem rp_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem rp_div (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem rp_mod (a b : ℕ) : Nat.mod a b = a % b := rfl
private theorem rp_ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h
    by_contra hle
    have := Nat.ble_eq.mpr (Nat.le_of_not_lt hle)
    rw [this] at h
    exact Bool.false_ne_true h.symm
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · have := Nat.ble_eq.mp hb; omega

def newtonNat6 (n a b c d e : ℕ) : ℕ :=
  let n1 := Nat.sub n 1
  let n2 := Nat.sub n 2
  let n3 := Nat.sub n 3
  let n4 := Nat.sub n 4
  let f1 := Nat.mul n n1
  let f2 := Nat.mul f1 n2
  let f3 := Nat.mul f2 n3
  let f4 := Nat.mul f3 n4
  let nn := Nat.mul n n
  let n3p := Nat.mul nn n
  let c0 := Nat.mul n (Nat.sub (Nat.add (Nat.add (Nat.mul nn nn) (Nat.mul 85 nn)) 274)
                               (Nat.add (Nat.mul 15 n3p) (Nat.mul 225 n)))
  let c1 := Nat.mul f1 (Nat.sub (Nat.add (Nat.mul 4 n3p) (Nat.mul 219 n))
                                (Nat.add (Nat.mul 51 nn) 326))
  let c2 := Nat.mul f2 (Nat.sub (Nat.add (Nat.mul 6 nn) 137) (Nat.mul 57 n))
  let c3 := Nat.mul f3 (Nat.sub (Nat.mul 4 n) 21)
  Nat.sub (Nat.add (Nat.add (Nat.mul c0 a) (Nat.mul c2 c)) (Nat.mul f4 e))
          (Nat.add (Nat.mul c1 b) (Nat.mul c3 d))

theorem newtonNat6_eq {n : ℕ} (hn : 6 ≤ n) (a b c d e : ℕ)
    (hnn : 0 ≤ newtonSum (n : ℤ) a b c d e) :
    (newtonNat6 n a b c d e : ℤ) = newtonSum (n : ℤ) a b c d e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold newtonNat6
  dsimp only
  simp only [rp_add, rp_mul, rp_sub]
  have h1 : 1 ≤ 6 + k := by omega
  have h2 : 2 ≤ 6 + k := by omega
  have h3 : 3 ≤ 6 + k := by omega
  have h4 : 4 ≤ 6 + k := by omega
  have hc0 : 15 * ((6 + k) * (6 + k) * (6 + k)) + 225 * (6 + k) ≤
      (6 + k) * (6 + k) * ((6 + k) * (6 + k)) + 85 * ((6 + k) * (6 + k)) + 274 := by
    have he : (6 + k) * (6 + k) * ((6 + k) * (6 + k)) + 85 * ((6 + k) * (6 + k)) + 274 =
        15 * ((6 + k) * (6 + k) * (6 + k)) + 225 * (6 + k) +
        (k * k * k * k + 9 * k * k * k + 31 * k * k + 39 * k + 40) := by ring
    omega
  have hc1 : 51 * ((6 + k) * (6 + k)) + 326 ≤
      4 * ((6 + k) * (6 + k) * (6 + k)) + 219 * (6 + k) := by
    have he : 4 * ((6 + k) * (6 + k) * (6 + k)) + 219 * (6 + k) =
        51 * ((6 + k) * (6 + k)) + 326 + (4 * k * k * k + 21 * k * k + 39 * k + 16) := by ring
    omega
  have hc2 : 57 * (6 + k) ≤ 6 * ((6 + k) * (6 + k)) + 137 := by
    have he : 6 * ((6 + k) * (6 + k)) + 137 = 57 * (6 + k) + (6 * k * k + 15 * k + 11) := by ring
    omega
  have hc3 : 21 ≤ 4 * (6 + k) := by omega
  have hring :
      ((((6 + k) * ((6 + k) * (6 + k) * ((6 + k) * (6 + k)) + 85 * ((6 + k) * (6 + k)) + 274 -
        (15 * ((6 + k) * (6 + k) * (6 + k)) + 225 * (6 + k))) * a +
        (6 + k) * (6 + k - 1) * (6 + k - 2) * (6 * ((6 + k) * (6 + k)) + 137 - 57 * (6 + k)) * c +
        (6 + k) * (6 + k - 1) * (6 + k - 2) * (6 + k - 3) * (6 + k - 4) * e : ℕ) : ℤ) -
       (((6 + k) * (6 + k - 1) * (4 * ((6 + k) * (6 + k) * (6 + k)) + 219 * (6 + k) -
         (51 * ((6 + k) * (6 + k)) + 326)) * b +
         (6 + k) * (6 + k - 1) * (6 + k - 2) * (6 + k - 3) * (4 * (6 + k) - 21) * d : ℕ) : ℤ)) =
      newtonSum ((6 + k : ℕ) : ℤ) a b c d e := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hc0, Nat.cast_sub hc1, Nat.cast_sub hc2,
      Nat.cast_sub hc3, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_sub h4]
    unfold newtonSum
    push_cast
    ring
  have hle :
      (6 + k) * (6 + k - 1) * (4 * ((6 + k) * (6 + k) * (6 + k)) + 219 * (6 + k) -
        (51 * ((6 + k) * (6 + k)) + 326)) * b +
      (6 + k) * (6 + k - 1) * (6 + k - 2) * (6 + k - 3) * (4 * (6 + k) - 21) * d ≤
      (6 + k) * ((6 + k) * (6 + k) * ((6 + k) * (6 + k)) + 85 * ((6 + k) * (6 + k)) + 274 -
        (15 * ((6 + k) * (6 + k) * (6 + k)) + 225 * (6 + k))) * a +
      (6 + k) * (6 + k - 1) * (6 + k - 2) * (6 * ((6 + k) * (6 + k)) + 137 - 57 * (6 + k)) * c +
      (6 + k) * (6 + k - 1) * (6 + k - 2) * (6 + k - 3) * (6 + k - 4) * e := by
    omega
  rw [Nat.cast_sub hle, hring]

def quadNat6 (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true => newtonNat6 n (f 0) (f 1) (f 2) (f 3) (f 4)
  | false =>
    match n with
    | 0 => 0
    | 1 => Nat.mul 120 (f 0)
    | 2 => Nat.mul 120 (Nat.add (f 0) (f 1))
    | 3 => Nat.mul 120 (Nat.add (Nat.add (f 0) (f 1)) (f 2))
    | 4 => Nat.mul 120 (Nat.add (Nat.add (Nat.add (f 0) (f 1)) (f 2)) (f 3))
    | _ => Nat.mul 120 (Nat.add (Nat.add (Nat.add (Nat.add (f 0) (f 1)) (f 2)) (f 3)) (f 4))

theorem quadNat6_eq {f : ℕ → ℕ} {n : ℕ}
    (hnn : 0 ≤ quadrature (fun k => (f k : ℤ)) n) :
    (quadNat6 f n : ℤ) = quadrature (fun k => (f k : ℤ)) n := by
  unfold quadNat6
  by_cases h6 : 6 ≤ n
  · rw [Nat.ble_eq.mpr h6]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h6
    have hq : quadrature (fun k => (f k : ℤ)) (6 + m) =
        newtonSum ((6 + m : ℕ) : ℤ) (f 0) (f 1) (f 2) (f 3) (f 4) := by
      have he : 6 + m = (m + 1) + 5 := by omega
      rw [he, quadrature]
    rw [hq] at hnn ⊢
    exact newtonNat6_eq (by omega) _ _ _ _ _ hnn
  · have hb : Nat.ble 6 n = false := by
      cases hq : Nat.ble 6 n
      · rfl
      · exact absurd (Nat.ble_eq.mp hq) h6
    rw [hb]
    have hlt : n < 6 := Nat.lt_of_not_ge h6
    interval_cases n <;>
      simp only [quadrature, newtonSum, rp_mul, rp_add, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] <;>
      push_cast <;> ring

theorem quadrature_congr {f g : ℕ → ℤ} {n : ℕ} (h : ∀ k < n, f k = g k) :
    quadrature f n = quadrature g n := by
  match n with
  | 0 => simp [quadrature,newtonSum]
  | 1 => simp only [quadrature,newtonSum,h 0 (by omega)] <;> push_cast <;> ring
  | 2 => simp only [quadrature,newtonSum,h 0 (by omega), h 1 (by omega)] <;> push_cast <;> ring
  | 3 => simp only [quadrature,newtonSum,h 0 (by omega), h 1 (by omega), h 2 (by omega)] <;> push_cast <;> ring
  | 4 => simp only [quadrature,newtonSum,h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)] <;> push_cast <;> ring
  | m + 5 =>
    simp only [quadrature, h 0 (by omega), h 1 (by omega), h 2 (by omega),
      h 3 (by omega), h 4 (by omega)]

theorem quadrature_scale3 (f : ℕ → ℤ) (n : ℕ) :
    quadrature (fun k => 3 * f k) n = 3 * quadrature f n := by
  unfold quadrature newtonSum
  ring

theorem quadrature_zero (n : ℕ) : quadrature (fun _ => (0 : ℤ)) n = 0 := by
  unfold quadrature newtonSum
  ring

theorem quad6_step_eq {f : ℕ → ℤ} {fN : ℕ → ℕ} {i j A0 Aneg B r : ℕ}
    (hr : r < 6) (hser : Series f 6 i j)
    (hf : ∀ t ∈ Ico i j, f t = 3 * (fN t : ℤ))
    (hlin : ∀ t ∈ Ico i j, (Aneg : ℤ) ≤ (A0 : ℤ) + (B : ℤ) * (t : ℤ)) :
    quadrature (fun k => let t := i + r + 6 * k; f t * (((A0 : ℤ) - Aneg) + B * t)) (many (j - i) 6 r) =
    3 * (quadNat6 (fun k =>
      let t := Nat.add (Nat.add i r) (Nat.mul 6 k)
      Nat.mul (fN t) (Nat.sub (Nat.add A0 (Nat.mul B t)) Aneg)) (many (j - i) 6 r) : ℤ) := by
  let g : ℕ → ℕ := fun k =>
    let t := Nat.add (Nat.add i r) (Nat.mul 6 k)
    Nat.mul (fN t) (Nat.sub (Nat.add A0 (Nat.mul B t)) Aneg)
  have hpt : ∀ k < many (j - i) 6 r,
      f (i + r + 6 * k) * (((A0 : ℤ) - Aneg) + B * (i + r + 6 * k : ℕ)) = 3 * (g k : ℤ) := by
    intro k hk
    have hlt : i + r + 6 * k < j := by
      have := (within (by decide : 0 < 6) hr).mp hk
      omega
    have hmem : i + r + 6 * k ∈ Ico i j := mem_Ico.mpr ⟨by omega, hlt⟩
    have hft := hf _ hmem
    have hl := hlin _ hmem
    have hle : Aneg ≤ A0 + B * (i + r + 6 * k) := by omega
    dsimp only [g]
    simp only [rp_add, rp_mul, rp_sub, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add]
    rw [hft]
    ring
  have hq1 : quadrature (fun k => let t := i + r + 6 * k; f t * (((A0 : ℤ) - Aneg) + B * t)) (many (j - i) 6 r) =
      3 * quadrature (fun k => (g k : ℤ)) (many (j - i) 6 r) := by
    rw [← quadrature_scale3]
    exact quadrature_congr hpt
  have hnn3 : 0 ≤ quadrature (fun k => let t := i + r + 6 * k; f t * (((A0 : ℤ) - Aneg) + B * t)) (many (j - i) 6 r) := by
    have hhe : (fun k => let t := i + r + 6 * k; f t * (((A0 : ℤ) - Aneg) + B * t)) =
        (fun k => f (i + r + 6 * k) * ((((A0 : ℤ) - Aneg) + B * (i + r : ℕ)) + (B * 6) * (k : ℤ))) := by
      funext k; dsimp only; push_cast; ring
    rw [hhe, ← quadrature_eq (hser r hr)]
    refine mul_nonneg (by decide) (sum_nonneg fun k hk => ?_)
    have hlt := mem_range.mp hk
    have heq : f (i + r + 6 * k) * ((((A0 : ℤ) - Aneg) + B * (i + r : ℕ)) + (B * 6) * (k : ℤ)) =
        f (i + r + 6 * k) * (((A0 : ℤ) - Aneg) + B * (i + r + 6 * k : ℕ)) := by push_cast; ring
    rw [heq, hpt k hlt]
    positivity
  have hnn : 0 ≤ quadrature (fun k => (g k : ℤ)) (many (j - i) 6 r) := by omega
  rw [hq1, quadNat6_eq hnn]

theorem gridSumNat6_div_eq {f : ℕ → ℤ} {fN : ℕ → ℕ} {i j A0 Aneg B d : ℕ}
    (hser : Series f 6 i j)
    (hf : ∀ t ∈ Ico i j, f t = 3 * (fN t : ℤ))
    (hlin : ∀ t ∈ Ico i j, (Aneg : ℤ) ≤ (A0 : ℤ) + (B : ℤ) * (t : ℤ)) :
    (gridSum f 6 i j ((A0 : ℤ) - Aneg) B).toNat / (720 * d) =
    Nat.div
      (let len := Nat.sub j i
       let g (r : ℕ) : ℕ :=
         let n := Nat.div (Nat.sub (Nat.add len 5) r) 6
         let ir := Nat.add i r
         quadNat6 (fun k =>
           let t := Nat.add ir (Nat.mul 6 k)
           Nat.mul (fN t) (Nat.sub (Nat.add A0 (Nat.mul B t)) Aneg)) n
       Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (g 0) (g 1)) (g 2)) (g 3)) (g 4)) (g 5))
      (Nat.mul 240 d) := by
  rw [gridSum, quadratureFast_eq]
  dsimp only [iSum]
  rw [quad6_step_eq (by decide : 0 < 6) hser hf hlin,
      quad6_step_eq (by decide : 1 < 6) hser hf hlin,
      quad6_step_eq (by decide : 2 < 6) hser hf hlin,
      quad6_step_eq (by decide : 3 < 6) hser hf hlin,
      quad6_step_eq (by decide : 4 < 6) hser hf hlin,
      quad6_step_eq (by decide : 5 < 6) hser hf hlin]
  dsimp only [many, rp_add, rp_mul, rp_sub, rp_div]
  have hmany : ∀ r, (j - i + 6 - 1 - r) / 6 = (j - i + 5 - r) / 6 := fun r => by
    have : j - i + 6 - 1 = j - i + 5 := by omega
    rw [this]
  simp only [hmany, zero_add]
  set s0 := quadNat6 (fun k => fN (i + 0 + 6 * k) * (A0 + B * (i + 0 + 6 * k) - Aneg)) ((j - i + 5 - 0) / 6)
  set s1 := quadNat6 (fun k => fN (i + 1 + 6 * k) * (A0 + B * (i + 1 + 6 * k) - Aneg)) ((j - i + 5 - 1) / 6)
  set s2 := quadNat6 (fun k => fN (i + 2 + 6 * k) * (A0 + B * (i + 2 + 6 * k) - Aneg)) ((j - i + 5 - 2) / 6)
  set s3 := quadNat6 (fun k => fN (i + 3 + 6 * k) * (A0 + B * (i + 3 + 6 * k) - Aneg)) ((j - i + 5 - 3) / 6)
  set s4 := quadNat6 (fun k => fN (i + 4 + 6 * k) * (A0 + B * (i + 4 + 6 * k) - Aneg)) ((j - i + 5 - 4) / 6)
  set s5 := quadNat6 (fun k => fN (i + 5 + 6 * k) * (A0 + B * (i + 5 + 6 * k) - Aneg)) ((j - i + 5 - 5) / 6)
  have hsum : 3 * (s0 : ℤ) + 3 * (s1 : ℤ) + 3 * (s2 : ℤ) + 3 * (s3 : ℤ) + 3 * (s4 : ℤ) + 3 * (s5 : ℤ) =
      ((3 * (s0 + s1 + s2 + s3 + s4 + s5) : ℕ) : ℤ) := by push_cast; ring
  rw [hsum, Int.toNat_natCast, show 720 * d = 3 * (240 * d) by omega,
      Nat.mul_div_mul_left _ _ (by decide : 0 < 3)]

-- r = 3 pure-Nat cardD checker (factor of 3 cancelled: 720 -> 240)
private def clearVol3C (w1 aw21 z p2 q t : ℕ) : ℕ :=
  match Nat.ble q t with
  | false => 0
  | true =>
    let u := Nat.sub t q
    let st1 := Nat.mod u 2
    let st2 := Nat.sub u p2
    let st := match Nat.ble st1 st2 with | true => st2 | false => st1
    let u3 := Nat.div u 3
    let mz := match Nat.ble z u3 with | true => z | false => u3
    let len := Nat.div (Nat.sub (Nat.add mz 2) st) 2
    Nat.mul (Nat.mul (Nat.sub w1 u) len) (Nat.add (Nat.add aw21 st) len)

private theorem clearVol3C_eq {a w : ℕ} (ha : w ≤ a) (z p q t : ℕ) :
    3 * (clearVol3C (Nat.add w 1) (Nat.sub (Nat.add (Nat.mul 2 a) 1) w) z (Nat.mul 2 p) q t : ℤ) =
    clearRow a w z p 3 q t := by
  unfold clearVol3C clearRow DoubleCut.volume
  by_cases hq : q ≤ t
  · rw [Nat.ble_eq.mpr hq, if_pos hq, if_neg (by decide : ¬ (3 : ℕ) = 2)]
    dsimp only
    simp only [rp_add, rp_mul, rp_sub, rp_div, rp_mod]
    have hst : (match Nat.ble ((t - q) % 2) (t - q - 2 * p) with
        | true => t - q - 2 * p | false => (t - q) % 2) = DoubleCut.start p (t - q) := by
      unfold DoubleCut.start
      cases hb : Nat.ble ((t - q) % 2) (t - q - 2 * p)
      · have hlt : ¬ (t - q) % 2 ≤ t - q - 2 * p := fun h => by rw [Nat.ble_eq.mpr h] at hb; exact Bool.false_ne_true hb.symm
        exact (Nat.max_eq_left (Nat.le_of_not_ge hlt)).symm
      · exact (Nat.max_eq_right (Nat.ble_eq.mp hb)).symm
    have hmz : (match Nat.ble z ((t - q) / 3) with | true => z | false => (t - q) / 3) =
        min z ((t - q) / 3) := by
      cases hb : Nat.ble z ((t - q) / 3)
      · have hlt : ¬ z ≤ (t - q) / 3 := fun h => by rw [Nat.ble_eq.mpr h] at hb; exact Bool.false_ne_true hb.symm
        exact (Nat.min_eq_right (Nat.le_of_not_ge hlt)).symm
      · exact (Nat.min_eq_left (Nat.ble_eq.mp hb)).symm
    rw [hst, hmz]
    change 3 * (((w + 1 - (t - q)) * DoubleCut.length z p (t - q) *
        (2 * a + 1 - w + DoubleCut.start p (t - q) + DoubleCut.length z p (t - q)) : ℕ) : ℤ) =
      6 * (DoubleCut.vol3 a w z p (t - q) : ℤ)
    have h3 := congrArg (fun m : ℕ => (m : ℤ)) (triple_vol ha z p (t - q))
    have haw : 2 * a + 1 - w + DoubleCut.start p (t - q) + DoubleCut.length z p (t - q) =
        2 * a + 1 + DoubleCut.start p (t - q) + DoubleCut.length z p (t - q) - w := by omega
    rw [haw]
    push_cast at h3 ⊢
    linarith
  · have hb : Nat.ble q t = false := by
      cases h : Nat.ble q t
      · rfl
      · exact absurd (Nat.ble_eq.mp h) hq
    rw [hb, if_neg hq]; simp

private def evalPt3 (w1 aw21 z p2 w1' aw21' z' p2' A0 Aneg B t : ℕ) : ℕ :=
  Nat.mul (Nat.sub (clearVol3C w1 aw21 z p2 0 t) (clearVol3C w1' aw21' z' p2' 6 t))
          (Nat.sub (Nat.add A0 (Nat.mul B t)) Aneg)

private def gridSum6D3 (w1 aw21 z p2 w1' aw21' z' p2' i j A0 Aneg B : ℕ) : ℕ :=
  let len := Nat.sub j i
  let g (r : ℕ) : ℕ :=
    let n := Nat.div (Nat.sub (Nat.add len 5) r) 6
    let ir := Nat.add i r
    quadNat6 (fun k =>
      evalPt3 w1 aw21 z p2 w1' aw21' z' p2' A0 Aneg B (Nat.add ir (Nat.mul 6 k))) n
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (g 0) (g 1)) (g 2)) (g 3)) (g 4)) (g 5)

private def threeIntFast (w1 z3_1 z3 p2_1 p2 q i j : ℕ) : Bool :=
  Nat.ble j q || Nat.ble w1 i ||
  (Nat.ble q i && Nat.ble j w1 &&
    (Nat.ble j z3_1 ||
     (Nat.ble z3 i && Nat.ble j p2_1) ||
     Nat.ble p2 i))

private theorem threeIntFast_eq (w z p q i j : ℕ) :
    threeIntFast (Nat.add (Nat.add q w) 1) (Nat.add (Nat.add q (Nat.mul 3 z)) 1)
      (Nat.add q (Nat.mul 3 z)) (Nat.add (Nat.add q (Nat.mul 2 p)) 1)
      (Nat.add q (Nat.mul 2 p)) q i j = threeInterval w z p q i j := by
  unfold threeIntFast threeInterval
  simp only [rp_add, rp_mul]
  cases h : (Nat.ble j q || Nat.ble (q + w + 1) i ||
      (Nat.ble q i && Nat.ble j (q + w + 1) &&
        (Nat.ble j (q + 3 * z + 1) || (Nat.ble (q + 3 * z) i && Nat.ble j (q + 2 * p + 1)) ||
         Nat.ble (q + 2 * p) i)))
  · symm; rw [decide_eq_false_iff_not]
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, rp_ble_false] at h
    omega
  · symm; rw [decide_eq_true_eq]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    omega

private def splitD3Fast (w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 j A0 Aneg B d : ℕ) :
    ℕ → List ℕ → Option ℕ
  | i, [] =>
    match Nat.beq i j with
    | true => some 0
    | false =>
      match threeIntFast w1 z3_1 z3 p2_1 p2 0 i j && threeIntFast w1'6 z3'1 z3' p2'61 p2'6 6 i j with
      | true => some (Nat.div (gridSum6D3 w1 aw21 z p2 w1' aw21' z' p2' i j A0 Aneg B) (Nat.mul 240 d))
      | false => none
  | i, k :: ks =>
    match Nat.beq i j with
    | true => some 0
    | false =>
      match threeIntFast w1 z3_1 z3 p2_1 p2 0 i j && threeIntFast w1'6 z3'1 z3' p2'61 p2'6 6 i j with
      | true => some (Nat.div (gridSum6D3 w1 aw21 z p2 w1' aw21' z' p2' i j A0 Aneg B) (Nat.mul 240 d))
      | false =>
        match Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j with
        | true =>
          match threeIntFast w1 z3_1 z3 p2_1 p2 0 i k && threeIntFast w1'6 z3'1 z3' p2'61 p2'6 6 i k with
          | true =>
            match splitD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 j A0 Aneg B d k ks with
            | some v => some (Nat.add (Nat.div (gridSum6D3 w1 aw21 z p2 w1' aw21' z' p2' i k A0 Aneg B) (Nat.mul 240 d)) v)
            | none => none
          | false => none
        | false => splitD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 j A0 Aneg B d i ks

private theorem splitD3Fast_eq {b a w z p : ℕ} (ha : WindowFit a w z p)
    (ht : WindowFit (a - b) (w - 6) (z - 2) (p - 3)) (ho : OrderedD b a w z p 3)
    (cuts : List ℕ) {j A0 Aneg B d i : ℕ} (ks : List ℕ)
    (hlin : ∀ t ∈ Ico i j, (Aneg : ℤ) ≤ (A0 : ℤ) + (B : ℤ) * (t : ℤ)) :
    splitD3Fast (Nat.add w 1) (Nat.sub (Nat.add (Nat.mul 2 a) 1) w) z
      (Nat.mul 3 z) (Nat.add (Nat.mul 3 z) 1) (Nat.mul 2 p) (Nat.add (Nat.mul 2 p) 1)
      (Nat.add (Nat.sub w 6) 1) (Nat.add (Nat.add (Nat.sub w 6) 1) 6)
      (Nat.sub (Nat.add (Nat.mul 2 (Nat.sub a b)) 1) (Nat.sub w 6)) (Nat.sub z 2)
      (Nat.add 6 (Nat.mul 3 (Nat.sub z 2))) (Nat.add (Nat.add 6 (Nat.mul 3 (Nat.sub z 2))) 1)
      (Nat.mul 2 (Nat.sub p 3)) (Nat.add 6 (Nat.mul 2 (Nat.sub p 3)))
      (Nat.add (Nat.add 6 (Nat.mul 2 (Nat.sub p 3))) 1) j A0 Aneg B d i ks =
    (planD b a w z p 3 cuts).splitSum j ((A0 : ℤ) - Aneg) B d i ks := by
  have hps := planD_sound (cuts := cuts) ha (Or.inr rfl) ht ho
  have hfN : ∀ t, (planD b a w z p 3 cuts).eval t =
      3 * ((Nat.sub
        (clearVol3C (Nat.add w 1) (Nat.sub (Nat.add (Nat.mul 2 a) 1) w) z (Nat.mul 2 p) 0 t)
        (clearVol3C (Nat.add (Nat.sub w 6) 1) (Nat.sub (Nat.add (Nat.mul 2 (Nat.sub a b)) 1) (Nat.sub w 6))
          (Nat.sub z 2) (Nat.mul 2 (Nat.sub p 3)) 6 t) : ℕ) : ℤ) := by
    intro t
    have h1 := clearVol3C_eq ha.cap.tall z p 0 t
    have h2 := clearVol3C_eq ht.cap.tall (z - 2) (p - 3) 6 t
    have hord := hps.clear t
    dsimp only [planD] at hord ⊢
    simp only [rp_add, rp_mul, rp_sub] at h1 h2 hord ⊢
    rw [← h1, ← h2] at hord ⊢
    have hle : clearVol3C (w - 6 + 1) (2 * (a - b) + 1 - (w - 6)) (z - 2) (2 * (p - 3)) 6 t ≤
        clearVol3C (w + 1) (2 * a + 1 - w) z (2 * p) 0 t := by
      omega
    rw [Nat.cast_sub hle]; ring
  have hval : ∀ u v,
      (threeIntFast (Nat.add w 1) (Nat.add (Nat.mul 3 z) 1) (Nat.mul 3 z)
        (Nat.add (Nat.mul 2 p) 1) (Nat.mul 2 p) 0 u v &&
       threeIntFast (Nat.add (Nat.add (Nat.sub w 6) 1) 6)
        (Nat.add (Nat.add 6 (Nat.mul 3 (Nat.sub z 2))) 1) (Nat.add 6 (Nat.mul 3 (Nat.sub z 2)))
        (Nat.add (Nat.add 6 (Nat.mul 2 (Nat.sub p 3))) 1) (Nat.add 6 (Nat.mul 2 (Nat.sub p 3))) 6 u v) =
      (planD b a w z p 3 cuts).valid u v := by
    intro u v
    have hA := threeIntFast_eq w z p 0 u v
    have hB := threeIntFast_eq (w - 6) (z - 2) (p - 3) 6 u v
    simp only [rp_add, rp_mul, rp_sub, zero_add] at hA hB ⊢
    have h6w : 6 + (w - 6) + 1 = w - 6 + 1 + 6 := by omega
    rw [h6w] at hB
    simp only [planD, show ¬ (3 : ℕ) = 2 by decide, ite_false]
    rw [hA, hB]
  have hleaf : ∀ u v, (planD b a w z p 3 cuts).valid u v = true →
      (∀ t ∈ Ico u v, (Aneg : ℤ) ≤ (A0 : ℤ) + (B : ℤ) * (t : ℤ)) →
      Nat.div (gridSum6D3 (Nat.add w 1) (Nat.sub (Nat.add (Nat.mul 2 a) 1) w) z (Nat.mul 2 p)
        (Nat.add (Nat.sub w 6) 1) (Nat.sub (Nat.add (Nat.mul 2 (Nat.sub a b)) 1) (Nat.sub w 6))
        (Nat.sub z 2) (Nat.mul 2 (Nat.sub p 3)) u v A0 Aneg B) (Nat.mul 240 d) =
      (planD b a w z p 3 cuts).leaf u v ((A0 : ℤ) - Aneg) B d := by
    intro u v hv hlu
    have hser : Series (planD b a w z p 3 cuts).eval 6 u v := hps.series u v hv
    have heq := gridSumNat6_div_eq (d := d) hser (fun t _ => hfN t) hlu
    unfold RowPlan.leaf
    have hst : (planD b a w z p 3 cuts).stride = 6 := by simp [planD]
    rw [hst, heq]
    rfl
  induction ks generalizing i with
  | nil =>
    unfold splitD3Fast RowPlan.splitSum
    by_cases hij : i = j
    · rw [Nat.beq_eq.mpr hij, if_pos hij]
    · have hne : Nat.beq i j = false := by
        cases hq : Nat.beq i j
        · rfl
        · exact absurd (Nat.beq_eq.mp hq) hij
      rw [hne, if_neg hij, hval]
      cases hv : (planD b a w z p 3 cuts).valid i j
      · rw [if_neg Bool.false_ne_true]
      · rw [if_pos rfl, hleaf i j hv hlin]
  | cons k ks ih =>
    unfold splitD3Fast RowPlan.splitSum
    by_cases hij : i = j
    · rw [Nat.beq_eq.mpr hij, if_pos hij]
    · have hne : Nat.beq i j = false := by
        cases hq : Nat.beq i j
        · rfl
        · exact absurd (Nat.beq_eq.mp hq) hij
      rw [hne, if_neg hij, hval]
      cases hv : (planD b a w z p 3 cuts).valid i j
      · rw [if_neg Bool.false_ne_true]
        by_cases hk : i < k ∧ k < j
        · have hkb : (Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j) = true := by
            rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact hk
          rw [hkb, if_pos hk, hval]
          cases hvk : (planD b a w z p 3 cuts).valid i k
          · rw [if_neg Bool.false_ne_true]
          · rw [if_pos rfl, ih (fun t ht => hlin t (mem_Ico.mpr ⟨by have := (mem_Ico.mp ht).1; omega, (mem_Ico.mp ht).2⟩))]
            rw [hleaf i k hvk (fun t ht => hlin t (mem_Ico.mpr ⟨(mem_Ico.mp ht).1, by have := (mem_Ico.mp ht).2; omega⟩))]
            cases (planD b a w z p 3 cuts).splitSum j ((A0 : ℤ) - Aneg) B d k ks <;> rfl
        · have hkb : (Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j) = false := by
            cases hq : (Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j)
            · rfl
            · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hq; exact absurd hq hk
          rw [hkb, if_neg hk]
          exact ih hlin
      · rw [if_pos rfl, hleaf i j hv hlin]

private def fullD3Fast (w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 : ℕ)
    (cuts : List ℕ) (st s i x : ℕ) : List Node → Option ℕ
  | [] => splitD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 w1 x 0 0 1 s cuts
  | ⟨j0, y⟩ :: xs =>
    let j := Nat.mul st j0
    let j1 := Nat.add j 1
    let m1 := match Nat.ble w1 j1 with | true => w1 | false => j1
    let r := match Nat.ble s m1 with | true => m1 | false => s
    match Nat.ble (Nat.add i 1) j with
    | true =>
      let s1 := match Nat.ble s i with | true => i | false => s
      let mid := match Nat.ble r s1 with | true => r | false => s1
      let d := Nat.sub j i
      let b := Nat.sub y x
      match splitD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 mid x 0 0 1 s cuts,
            splitD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 r (Nat.mul x d) (Nat.mul i b) b d mid cuts,
            fullD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 cuts st r j y xs with
      | some v1, some v2, some v3 => some (Nat.add (Nat.add v1 v2) v3)
      | _, _, _ => none
    | false => none

-- r = 2 pure-Nat cardD checker (single even residue r = i % 2!)
private def clearVol2C (a w z p2 q t : ℕ) : ℕ :=
  match Nat.ble q t with
  | false => 0
  | true =>
    let u := Nat.sub t q
    match Nat.ble u w && Nat.beq (Nat.mod u 2) 0 && Nat.ble u p2 with
    | false => 0
    | true =>
      let m := Nat.sub w u
      let u2 := Nat.div u 2
      let h := Nat.sub a u2
      let mz := match Nat.ble z u2 with | true => z | false => u2
      let n := Nat.add (match Nat.ble m mz with | true => m | false => mz) 1
      let pos := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 6 h) m) (Nat.mul 9 h)) 7) (Nat.mul (Nat.mul 3 n) m)
      let neg := Nat.add (Nat.add (Nat.mul n n) (Nat.mul (Nat.mul 3 n) h)) (Nat.mul (Nat.mul 3 m) m)
      Nat.mul n (Nat.sub pos neg)

private theorem clearVol2C_eq {a w : ℕ} (ha : w ≤ a) (z p q t : ℕ) :
    (clearVol2C a w z (Nat.mul 2 p) q t : ℤ) = clearRow a w z p 2 q t := by
  unfold clearVol2C clearRow DoubleCut.volume
  by_cases hq : q ≤ t
  · rw [Nat.ble_eq.mpr hq, if_pos hq, if_pos rfl]
    dsimp only
    simp only [rp_add, rp_mul, rp_sub, rp_div, rp_mod]
    by_cases hc : t - q ≤ w ∧ (t - q) % 2 = 0 ∧ t - q ≤ 2 * p
    · have hcb : (Nat.ble (t - q) w && Nat.beq ((t - q) % 2) 0 && Nat.ble (t - q) (2 * p)) = true := by
        simp [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, hc.1, hc.2.1, hc.2.2]
      rw [hcb]
      dsimp only
      have hmz : (match Nat.ble z ((t - q) / 2) with | true => z | false => (t - q) / 2) = min z ((t - q) / 2) := by
        cases hb : Nat.ble z ((t - q) / 2)
        · have hlt : ¬ z ≤ (t - q) / 2 := fun h => by rw [Nat.ble_eq.mpr h] at hb; exact Bool.false_ne_true hb.symm
          exact (Nat.min_eq_right (Nat.le_of_not_ge hlt)).symm
        · exact (Nat.min_eq_left (Nat.ble_eq.mp hb)).symm
      rw [hmz]
      have hch : (match Nat.ble (w - (t - q)) (min z ((t - q) / 2)) with
          | true => w - (t - q) | false => min z ((t - q) / 2)) + 1 = DoubleCut.choices w z (t - q) := by
        unfold DoubleCut.choices
        cases hb : Nat.ble (w - (t - q)) (min z ((t - q) / 2))
        · have hlt : ¬ w - (t - q) ≤ min z ((t - q) / 2) := fun h => by rw [Nat.ble_eq.mpr h] at hb; exact Bool.false_ne_true hb.symm
          rw [Nat.min_eq_right (Nat.le_of_not_ge hlt)]
        · rw [Nat.min_eq_left (Nat.ble_eq.mp hb)]
      rw [hch]
      have htf := two_formula (z := z) (p := p) ha hq (by omega) (by omega) hc.2.1
      unfold clearRow DoubleCut.volume at htf
      rw [if_pos hq, if_pos rfl] at htf
      rw [htf]
      unfold DoubleCut.integrated
      set m := w - (t - q)
      set h := a - (t - q) / 2
      set n := DoubleCut.choices w z (t - q)
      have hn0 : 0 < n := by unfold n DoubleCut.choices; omega
      have hnn : 0 ≤ (n : ℤ) * (6 * h * m + 9 * h + 7 + 3 * n * m - n ^ 2 - 3 * n * h - 3 * m ^ 2) := by
        change 0 ≤ DoubleCut.integrated (m : ℤ) (h : ℤ) (n : ℤ)
        rw [← htf]; positivity
      have hfac : 0 ≤ (6 * (h : ℤ) * m + 9 * h + 7 + 3 * n * m - n ^ 2 - 3 * n * h - 3 * m ^ 2) := by
        by_contra hlt
        have hlt' : (6 * (h : ℤ) * m + 9 * h + 7 + 3 * n * m - n ^ 2 - 3 * n * h - 3 * m ^ 2) < 0 := lt_of_not_ge hlt
        have := mul_neg_of_pos_of_neg (by exact_mod_cast hn0 : (0 : ℤ) < n) hlt'
        omega
      have hle : n * n + 3 * n * h + 3 * m * m ≤ 6 * h * m + 9 * h + 7 + 3 * n * m := by
        have : ((n * n + 3 * n * h + 3 * m * m : ℕ) : ℤ) ≤ ((6 * h * m + 9 * h + 7 + 3 * n * m : ℕ) : ℤ) := by
          push_cast; linarith
        exact Int.ofNat_le.mp this
      rw [Nat.cast_mul, Nat.cast_sub hle]
      push_cast; ring
    · have hcb : (Nat.ble (t - q) w && Nat.beq ((t - q) % 2) 0 && Nat.ble (t - q) (2 * p)) = false := by
        cases h : (Nat.ble (t - q) w && Nat.beq ((t - q) % 2) 0 && Nat.ble (t - q) (2 * p))
        · rfl
        · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
          exact absurd ⟨h.1.1, h.1.2, h.2⟩ hc
      rw [hcb]
      unfold DoubleCut.vol2
      rw [if_neg hc]; simp
  · have hb : Nat.ble q t = false := by
      cases h : Nat.ble q t
      · rfl
      · exact absurd (Nat.ble_eq.mp h) hq
    rw [hb, if_neg hq]; simp

private def evalPt2 (a w z p2 a' w' z' p2' A0 Aneg B t : ℕ) : ℕ :=
  Nat.mul (Nat.sub (clearVol2C a w z p2 0 t) (clearVol2C a' w' z' p2' 4 t))
          (Nat.sub (Nat.add A0 (Nat.mul B t)) Aneg)

private def gridSum2D2 (a w z p2 a' w' z' p2' i j A0 Aneg B : ℕ) : ℕ :=
  let len := Nat.sub j i
  let r := Nat.mod i 2
  let n := Nat.div (Nat.sub (Nat.add len 1) r) 2
  let ir := Nat.add i r
  quadNat6 (fun k =>
    evalPt2 a w z p2 a' w' z' p2' A0 Aneg B (Nat.add ir (Nat.mul 2 k))) n

private def twoIntF (w z p q i j : ℕ) : Bool :=
  let qp2_1 := Nat.add (Nat.add q (Nat.mul 2 p)) 1
  let qz2 := Nat.add q (Nat.mul 2 z)
  let qz2_1 := Nat.add qz2 1
  let qw := Nat.add q w
  let qw1 := Nat.add qw 1
  Nat.ble j q || Nat.ble qp2_1 i ||
  (Nat.ble q i && Nat.ble j qp2_1 &&
    (Nat.ble j qz2_1 ||
     (Nat.ble qz2 i && Nat.ble (Nat.add j z) qw1) ||
     Nat.ble qw (Nat.add i z)))

private theorem twoIntF_eq (w z p q i j : ℕ) :
    twoIntF w z p q i j = twoInterval w z p q i j := by
  unfold twoIntF twoInterval
  dsimp only
  simp only [rp_add, rp_mul]
  cases h : (Nat.ble j q || Nat.ble (q + 2 * p + 1) i ||
      (Nat.ble q i && Nat.ble j (q + 2 * p + 1) &&
        (Nat.ble j (q + 2 * z + 1) ||
         (Nat.ble (q + 2 * z) i && Nat.ble (j + z) (q + w + 1)) ||
         Nat.ble (q + w) (i + z))))
  · symm; rw [decide_eq_false_iff_not]
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, rp_ble_false] at h
    omega
  · symm; rw [decide_eq_true_eq]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    omega

private def splitD2Fast (a w z p p2 a' w' z' p' p2' j A0 Aneg B d : ℕ) :
    ℕ → List ℕ → Option ℕ
  | i, [] =>
    match Nat.beq i j with
    | true => some 0
    | false =>
      match twoIntF w z p 0 i j && twoIntF w' z' p' 4 i j with
      | true => some (Nat.div (gridSum2D2 a w z p2 a' w' z' p2' i j A0 Aneg B) (Nat.mul 720 d))
      | false => none
  | i, k :: ks =>
    match Nat.beq i j with
    | true => some 0
    | false =>
      match twoIntF w z p 0 i j && twoIntF w' z' p' 4 i j with
      | true => some (Nat.div (gridSum2D2 a w z p2 a' w' z' p2' i j A0 Aneg B) (Nat.mul 720 d))
      | false =>
        match Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j with
        | true =>
          match twoIntF w z p 0 i k && twoIntF w' z' p' 4 i k with
          | true =>
            match splitD2Fast a w z p p2 a' w' z' p' p2' j A0 Aneg B d k ks with
            | some v => some (Nat.add (Nat.div (gridSum2D2 a w z p2 a' w' z' p2' i k A0 Aneg B) (Nat.mul 720 d)) v)
            | none => none
          | false => none
        | false => splitD2Fast a w z p p2 a' w' z' p' p2' j A0 Aneg B d i ks

private theorem gridSum2D2_div_eq {b a w z p : ℕ} (ha : WindowFit a w z p)
    (ht : WindowFit (a - b) (w - 6) (z - 2) (p - 2)) (ho : OrderedD b a w z p 2)
    (cuts : List ℕ) {u v A0 Aneg B d : ℕ}
    (hv : (planD b a w z p 2 cuts).valid u v = true)
    (hlu : ∀ t ∈ Ico u v, (Aneg : ℤ) ≤ (A0 : ℤ) + (B : ℤ) * (t : ℤ)) :
    Nat.div (gridSum2D2 a w z (Nat.mul 2 p) (Nat.sub a b) (Nat.sub w 6) (Nat.sub z 2)
      (Nat.mul 2 (Nat.sub p 2)) u v A0 Aneg B) (Nat.mul 720 d) =
    (planD b a w z p 2 cuts).leaf u v ((A0 : ℤ) - Aneg) B d := by
  have hps := planD_sound (cuts := cuts) ha (Or.inl rfl) ht ho
  have hser : Series (planD b a w z p 2 cuts).eval 2 u v := hps.series u v hv
  have hfN : ∀ t, (planD b a w z p 2 cuts).eval t =
      ((Nat.sub (clearVol2C a w z (Nat.mul 2 p) 0 t)
                (clearVol2C (Nat.sub a b) (Nat.sub w 6) (Nat.sub z 2) (Nat.mul 2 (Nat.sub p 2)) 4 t) : ℕ) : ℤ) := by
    intro t
    have h1 := clearVol2C_eq ha.cap.tall z p 0 t
    have h2 := clearVol2C_eq ht.cap.tall (z - 2) (p - 2) 4 t
    have hord := hps.clear t
    dsimp only [planD] at hord ⊢
    simp only [rp_add, rp_mul, rp_sub] at h1 h2 hord ⊢
    rw [← h1, ← h2] at hord ⊢
    have hle : clearVol2C (a - b) (w - 6) (z - 2) (2 * (p - 2)) 4 t ≤ clearVol2C a w z (2 * p) 0 t := by omega
    rw [Nat.cast_sub hle]
  have hodd : ∀ t, t % 2 = 1 → (planD b a w z p 2 cuts).eval t = 0 := by
    intro t htodd
    dsimp only [planD, clearRow, DoubleCut.volume, DoubleCut.vol2]
    rw [if_pos (Nat.zero_le t), if_pos rfl, Nat.sub_zero,
        if_neg (by omega : ¬ (t ≤ w ∧ t % 2 = 0 ∧ t ≤ 2 * p))]
    by_cases h4 : 4 ≤ t
    · rw [if_pos h4, if_pos rfl, if_neg (by omega : ¬ (t - 4 ≤ w - 6 ∧ (t - 4) % 2 = 0 ∧ t - 4 ≤ 2 * (p - 2)))]; simp
    · rw [if_neg h4]; simp
  have hstep : ∀ r < 2,
      quadrature (fun k => let t := u + r + 2 * k; (planD b a w z p 2 cuts).eval t * (((A0 : ℤ) - Aneg) + B * t))
        (many (v - u) 2 r) =
      if (u + r) % 2 = 0 then
        (quadNat6 (fun k => evalPt2 a w z (Nat.mul 2 p) (Nat.sub a b) (Nat.sub w 6) (Nat.sub z 2)
          (Nat.mul 2 (Nat.sub p 2)) A0 Aneg B (Nat.add (Nat.add u r) (Nat.mul 2 k))) (many (v - u) 2 r) : ℤ)
      else 0 := by
    intro r hr
    by_cases hev : (u + r) % 2 = 0
    · rw [if_pos hev]
      have hpt : ∀ k < many (v - u) 2 r,
          (planD b a w z p 2 cuts).eval (u + r + 2 * k) * (((A0 : ℤ) - Aneg) + B * (u + r + 2 * k : ℕ)) =
          (evalPt2 a w z (Nat.mul 2 p) (Nat.sub a b) (Nat.sub w 6) (Nat.sub z 2)
            (Nat.mul 2 (Nat.sub p 2)) A0 Aneg B (Nat.add (Nat.add u r) (Nat.mul 2 k)) : ℤ) := by
        intro k hk
        have hlt : u + r + 2 * k < v := by have := (within (by decide : 0 < 2) hr).mp hk; omega
        have hl := hlu _ (mem_Ico.mpr ⟨by omega, hlt⟩)
        have hle : Aneg ≤ A0 + B * (u + r + 2 * k) := by omega
        rw [hfN]
        dsimp only [evalPt2]
        simp only [rp_add, rp_mul, rp_sub, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add]
        ring
      rw [quadrature_congr hpt]
      have hnn : 0 ≤ quadrature (fun k =>
          (evalPt2 a w z (Nat.mul 2 p) (Nat.sub a b) (Nat.sub w 6) (Nat.sub z 2)
            (Nat.mul 2 (Nat.sub p 2)) A0 Aneg B (Nat.add (Nat.add u r) (Nat.mul 2 k)) : ℤ)) (many (v - u) 2 r) := by
        rw [← quadrature_congr hpt]
        have hhe : (fun k => (planD b a w z p 2 cuts).eval (u + r + 2 * k) * (((A0 : ℤ) - Aneg) + B * (u + r + 2 * k : ℕ))) =
            (fun k => (planD b a w z p 2 cuts).eval (u + r + 2 * k) * ((((A0 : ℤ) - Aneg) + B * (u + r : ℕ)) + (B * 2) * (k : ℤ))) := by
          funext k; push_cast; ring
        rw [hhe, ← quadrature_eq (hser r hr)]
        refine mul_nonneg (by decide) (sum_nonneg fun k hk => ?_)
        have heq : (planD b a w z p 2 cuts).eval (u + r + 2 * k) * ((((A0 : ℤ) - Aneg) + B * (u + r : ℕ)) + (B * 2) * (k : ℤ)) =
            (planD b a w z p 2 cuts).eval (u + r + 2 * k) * (((A0 : ℤ) - Aneg) + B * (u + r + 2 * k : ℕ)) := by push_cast; ring
        rw [heq, hpt k (mem_range.mp hk)]
        positivity
      exact (quadNat6_eq hnn).symm
    · rw [if_neg hev]
      have hpt : ∀ k < many (v - u) 2 r,
          (planD b a w z p 2 cuts).eval (u + r + 2 * k) * (((A0 : ℤ) - Aneg) + B * (u + r + 2 * k : ℕ)) = 0 := by
        intro k _
        rw [hodd (u + r + 2 * k) (by omega), zero_mul]
      rw [quadrature_congr hpt, quadrature_zero]
  unfold RowPlan.leaf
  have hst : (planD b a w z p 2 cuts).stride = 2 := by simp [planD]
  rw [hst]
  rw [gridSum, quadratureFast_eq]
  dsimp only [iSum]
  rw [hstep 0 (by decide), hstep 1 (by decide), zero_add]
  unfold gridSum2D2
  dsimp only [many, rp_add, rp_mul, rp_sub, rp_div, rp_mod]
  have hmany : ∀ r, (v - u + 2 - 1 - r) / 2 = (v - u + 1 - r) / 2 := fun r => by
    have : v - u + 2 - 1 = v - u + 1 := by omega
    rw [this]
  rcases Nat.mod_two_eq_zero_or_one u with hu | hu
  · rw [hu, if_pos (by omega), if_neg (by omega)]
    simp only [Nat.add_zero, add_zero, Int.toNat_natCast, hmany]
  · rw [hu, if_neg (by omega), if_pos (by omega)]
    simp only [zero_add, Int.toNat_natCast, hmany]

private theorem splitD2Fast_eq {b a w z p : ℕ} (ha : WindowFit a w z p)
    (ht : WindowFit (a - b) (w - 6) (z - 2) (p - 2)) (ho : OrderedD b a w z p 2)
    (cuts : List ℕ) {j A0 Aneg B d i : ℕ} (ks : List ℕ)
    (hlin : ∀ t ∈ Ico i j, (Aneg : ℤ) ≤ (A0 : ℤ) + (B : ℤ) * (t : ℤ)) :
    splitD2Fast a w z p (Nat.mul 2 p) (Nat.sub a b) (Nat.sub w 6) (Nat.sub z 2)
      (Nat.sub p 2) (Nat.mul 2 (Nat.sub p 2)) j A0 Aneg B d i ks =
    (planD b a w z p 2 cuts).splitSum j ((A0 : ℤ) - Aneg) B d i ks := by
  have hval : ∀ u v, (twoIntF w z p 0 u v && twoIntF (Nat.sub w 6) (Nat.sub z 2) (Nat.sub p 2) 4 u v) =
      (planD b a w z p 2 cuts).valid u v := by
    intro u v
    simp only [planD, ite_true, rp_sub]
    rw [twoIntF_eq, twoIntF_eq]
  induction ks generalizing i with
  | nil =>
    unfold splitD2Fast RowPlan.splitSum
    by_cases hij : i = j
    · rw [Nat.beq_eq.mpr hij, if_pos hij]
    · have hne : Nat.beq i j = false := by
        cases hq : Nat.beq i j
        · rfl
        · exact absurd (Nat.beq_eq.mp hq) hij
      rw [hne, if_neg hij, hval]
      cases hv : (planD b a w z p 2 cuts).valid i j
      · rw [if_neg Bool.false_ne_true]
      · rw [if_pos rfl, gridSum2D2_div_eq ha ht ho cuts hv hlin]
  | cons k ks ih =>
    unfold splitD2Fast RowPlan.splitSum
    by_cases hij : i = j
    · rw [Nat.beq_eq.mpr hij, if_pos hij]
    · have hne : Nat.beq i j = false := by
        cases hq : Nat.beq i j
        · rfl
        · exact absurd (Nat.beq_eq.mp hq) hij
      rw [hne, if_neg hij, hval]
      cases hv : (planD b a w z p 2 cuts).valid i j
      · rw [if_neg Bool.false_ne_true]
        by_cases hk : i < k ∧ k < j
        · have hkb : (Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j) = true := by
            rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact hk
          rw [hkb, if_pos hk, hval]
          cases hvk : (planD b a w z p 2 cuts).valid i k
          · rw [if_neg Bool.false_ne_true]
          · rw [if_pos rfl, ih (fun t ht => hlin t (mem_Ico.mpr ⟨by have := (mem_Ico.mp ht).1; omega, (mem_Ico.mp ht).2⟩))]
            rw [gridSum2D2_div_eq ha ht ho cuts hvk (fun t ht => hlin t (mem_Ico.mpr ⟨(mem_Ico.mp ht).1, by have := (mem_Ico.mp ht).2; omega⟩))]
            cases (planD b a w z p 2 cuts).splitSum j ((A0 : ℤ) - Aneg) B d k ks <;> rfl
        · have hkb : (Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j) = false := by
            cases hq : (Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j)
            · rfl
            · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hq; exact absurd hq hk
          rw [hkb, if_neg hk]
          exact ih hlin
      · rw [if_pos rfl, gridSum2D2_div_eq ha ht ho cuts hv hlin]

private def fullD2Fast (a w z p p2 a' w' z' p' p2' : ℕ) (cuts : List ℕ) (st s i x : ℕ) :
    List Node → Option ℕ
  | [] => splitD2Fast a w z p p2 a' w' z' p' p2' (Nat.add w 1) x 0 0 1 s cuts
  | ⟨j0, y⟩ :: xs =>
    let w1 := Nat.add w 1
    let j := Nat.mul st j0
    let j1 := Nat.add j 1
    let m1 := match Nat.ble w1 j1 with | true => w1 | false => j1
    let r := match Nat.ble s m1 with | true => m1 | false => s
    match Nat.ble (Nat.add i 1) j with
    | true =>
      let s1 := match Nat.ble s i with | true => i | false => s
      let mid := match Nat.ble r s1 with | true => r | false => s1
      let d := Nat.sub j i
      let b := Nat.sub y x
      match splitD2Fast a w z p p2 a' w' z' p' p2' mid x 0 0 1 s cuts,
            splitD2Fast a w z p p2 a' w' z' p' p2' r (Nat.mul x d) (Nat.mul i b) b d mid cuts,
            fullD2Fast a w z p p2 a' w' z' p' p2' cuts st r j y xs with
      | some v1, some v2, some v3 => some (Nat.add (Nat.add v1 v2) v3)
      | _, _, _ => none
    | false => none

def cardDCheckFast (b a w z p r c : ℕ) (cuts : List ℕ) (st i x : ℕ) (xs : List Node) : Bool :=
  let a' := Nat.sub a b
  let w' := Nat.sub w 6
  let z' := Nat.sub z 2
  let p' := Nat.sub p r
  let p2 := Nat.mul 2 p
  let p2' := Nat.mul 2 p'
  let res :=
    match Nat.beq r 2 with
    | true => fullD2Fast a w z p p2 a' w' z' p' p2' cuts st 0 (Nat.mul st i) x xs
    | false =>
      let w1 := Nat.add w 1
      let aw21 := Nat.sub (Nat.add (Nat.mul 2 a) 1) w
      let z3 := Nat.mul 3 z
      let z3_1 := Nat.add z3 1
      let p2_1 := Nat.add p2 1
      let w1' := Nat.add w' 1
      let w1'6 := Nat.add w1' 6
      let aw21' := Nat.sub (Nat.add (Nat.mul 2 a') 1) w'
      let z3' := Nat.add 6 (Nat.mul 3 z')
      let z3'1 := Nat.add z3' 1
      let p2'6 := Nat.add 6 p2'
      let p2'61 := Nat.add p2'6 1
      fullD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 cuts st 0 (Nat.mul st i) x xs
  match res with
  | none => false
  | some v => Nat.ble v c

private theorem match_min_eq (a b : ℕ) : (match Nat.ble a b with | true => a | false => b) = min a b := by
  cases h : Nat.ble a b
  · exact (Nat.min_eq_right (Nat.le_of_not_ge (fun hl => by rw [Nat.ble_eq.mpr hl] at h; exact Bool.false_ne_true h.symm))).symm
  · exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm

private theorem match_max_eq (a b : ℕ) : (match Nat.ble a b with | true => b | false => a) = max a b := by
  cases h : Nat.ble a b
  · exact (Nat.max_eq_left (Nat.le_of_not_ge (fun hl => by rw [Nat.ble_eq.mpr hl] at h; exact Bool.false_ne_true h.symm))).symm
  · exact (Nat.max_eq_right (Nat.ble_eq.mp h)).symm

private theorem add_some3 {o1 o2 o3 : Option ℕ} :
    (match o1, o2, o3 with | some v1, some v2, some v3 => some (v1 + v2 + v3) | _, _, _ => none) =
    RowPlan.add (RowPlan.add o1 o2) o3 := by
  cases o1 <;> cases o2 <;> cases o3 <;> rfl

theorem cardDCheckFast_sound {b a w z p r c st i x : ℕ} {cuts : List ℕ} {xs : List Node}
    (ha : WindowFit a w z p) (hr : r = 2 ∨ r = 3)
    (ht : WindowFit (a - b) (w - 6) (z - 2) (p - r))
    (ho : OrderedD b a w z p r)
    (hs : cardDCheckFast b a w z p r c cuts st i x xs = true) :
    ∃ c₀, (planD b a w z p r cuts).full w 0 (st * i) x (xs.map fun v => (⟨st * v.step, v.level⟩ : Node)) = some c₀ ∧ c₀ ≤ c := by
  unfold cardDCheckFast at hs
  dsimp only at hs
  rcases hr with rfl | rfl
  · rw [show Nat.beq 2 2 = true from rfl] at hs
    dsimp only at hs
    have hfull : ∀ (xs : List Node) (s i x : ℕ),
        fullD2Fast a w z p (Nat.mul 2 p) (Nat.sub a b) (Nat.sub w 6) (Nat.sub z 2)
          (Nat.sub p 2) (Nat.mul 2 (Nat.sub p 2)) cuts st s i x xs =
        (planD b a w z p 2 cuts).full w s i x (xs.map fun v => (⟨st * v.step, v.level⟩ : Node)) := by
      intro xs
      induction xs with
      | nil =>
        intro s i x
        unfold fullD2Fast RowPlan.full RowPlan.constantSum
        have hsp := splitD2Fast_eq ha ht ho cuts (j := w + 1) (A0 := x) (Aneg := 0) (B := 0) (d := 1) (i := s) cuts
          (fun _ _ => by omega)
        simpa only [List.map, planD, Nat.cast_zero, sub_zero, rp_add] using hsp
      | cons nd xs ih =>
        rcases nd with ⟨j0, y⟩
        intro s i x
        simp only [List.map]
        unfold fullD2Fast RowPlan.full RowPlan.chordSum RowPlan.constantSum
        dsimp only
        rw [match_min_eq, match_max_eq, match_max_eq, match_min_eq]
        by_cases hij : i < st * j0
        · have hble : Nat.ble (Nat.add i 1) (Nat.mul st j0) = true := Nat.ble_eq.mpr hij
          rw [hble, if_pos hij]
          have h1 := splitD2Fast_eq ha ht ho cuts
            (j := min (max s (min (w + 1) (st * j0 + 1))) (max s i)) (A0 := x) (Aneg := 0) (B := 0) (d := 1) (i := s) cuts
            (fun _ _ => by omega)
          have h2 := splitD2Fast_eq ha ht ho cuts
            (j := max s (min (w + 1) (st * j0 + 1)))
            (A0 := x * (st * j0 - i)) (Aneg := i * (y - x)) (B := y - x) (d := st * j0 - i)
            (i := min (max s (min (w + 1) (st * j0 + 1))) (max s i)) cuts
            (fun t ht' => by
              have hti : i ≤ t := by
                have := (mem_Ico.mp ht').1
                have := (mem_Ico.mp ht').2
                omega
              have hmul : i * (y - x) ≤ (y - x) * t := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hti
              have : ((i * (y - x) : ℕ) : ℤ) ≤ ((x * (st * j0 - i) + (y - x) * t : ℕ) : ℤ) :=
                Int.ofNat_le.mpr (hmul.trans (Nat.le_add_left ..))
              simpa only [Nat.cast_add, Nat.cast_mul] using this)
          simp only [rp_add, rp_mul, rp_sub, Nat.cast_zero, sub_zero, Nat.cast_mul] at h1 h2 ih ⊢
          have hbr : (planD b a w z p 2 cuts).breaks = cuts := rfl
          rw [hbr, h1, h2, ih, add_some3]
        · have hb : Nat.ble (Nat.add i 1) (Nat.mul st j0) = false := by
            cases hq : Nat.ble (Nat.add i 1) (Nat.mul st j0)
            · rfl
            · exact absurd (Nat.ble_eq.mp hq) hij
          rw [hb, if_neg hij]
    rw [hfull] at hs
    rw [rp_mul] at hs
    cases hq : (planD b a w z p 2 cuts).full w 0 (st * i) x (xs.map fun v => (⟨st * v.step, v.level⟩ : Node))
    · rw [hq] at hs; exact absurd hs Bool.false_ne_true
    · rw [hq] at hs; exact ⟨_, rfl, Nat.ble_eq.mp hs⟩
  · rw [show Nat.beq 3 2 = false from rfl] at hs
    dsimp only at hs
    have hfull : ∀ (xs : List Node) (s i x : ℕ),
        fullD3Fast (Nat.add w 1) (Nat.sub (Nat.add (Nat.mul 2 a) 1) w) z
          (Nat.mul 3 z) (Nat.add (Nat.mul 3 z) 1) (Nat.mul 2 p) (Nat.add (Nat.mul 2 p) 1)
          (Nat.add (Nat.sub w 6) 1) (Nat.add (Nat.add (Nat.sub w 6) 1) 6)
          (Nat.sub (Nat.add (Nat.mul 2 (Nat.sub a b)) 1) (Nat.sub w 6)) (Nat.sub z 2)
          (Nat.add 6 (Nat.mul 3 (Nat.sub z 2))) (Nat.add (Nat.add 6 (Nat.mul 3 (Nat.sub z 2))) 1)
          (Nat.mul 2 (Nat.sub p 3)) (Nat.add 6 (Nat.mul 2 (Nat.sub p 3)))
          (Nat.add (Nat.add 6 (Nat.mul 2 (Nat.sub p 3))) 1) cuts st s i x xs =
        (planD b a w z p 3 cuts).full w s i x (xs.map fun v => (⟨st * v.step, v.level⟩ : Node)) := by
      intro xs
      induction xs with
      | nil =>
        intro s i x
        unfold fullD3Fast RowPlan.full RowPlan.constantSum
        have hsp := splitD3Fast_eq ha ht ho cuts (j := w + 1) (A0 := x) (Aneg := 0) (B := 0) (d := 1) (i := s) cuts
          (fun _ _ => by omega)
        simpa only [List.map, planD, Nat.cast_zero, sub_zero, rp_add] using hsp
      | cons nd xs ih =>
        rcases nd with ⟨j0, y⟩
        intro s i x
        simp only [List.map]
        unfold fullD3Fast RowPlan.full RowPlan.chordSum RowPlan.constantSum
        dsimp only
        rw [match_min_eq, match_max_eq, match_max_eq, match_min_eq]
        by_cases hij : i < st * j0
        · have hble : Nat.ble (Nat.add i 1) (Nat.mul st j0) = true := Nat.ble_eq.mpr hij
          rw [hble, if_pos hij]
          have h1 := splitD3Fast_eq ha ht ho cuts
            (j := min (max s (min (w + 1) (st * j0 + 1))) (max s i)) (A0 := x) (Aneg := 0) (B := 0) (d := 1) (i := s) cuts
            (fun _ _ => by omega)
          have h2 := splitD3Fast_eq ha ht ho cuts
            (j := max s (min (w + 1) (st * j0 + 1)))
            (A0 := x * (st * j0 - i)) (Aneg := i * (y - x)) (B := y - x) (d := st * j0 - i)
            (i := min (max s (min (w + 1) (st * j0 + 1))) (max s i)) cuts
            (fun t ht' => by
              have hti : i ≤ t := by
                have := (mem_Ico.mp ht').1
                have := (mem_Ico.mp ht').2
                omega
              have hmul : i * (y - x) ≤ (y - x) * t := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hti
              have : ((i * (y - x) : ℕ) : ℤ) ≤ ((x * (st * j0 - i) + (y - x) * t : ℕ) : ℤ) :=
                Int.ofNat_le.mpr (hmul.trans (Nat.le_add_left ..))
              simpa only [Nat.cast_add, Nat.cast_mul] using this)
          simp only [rp_add, rp_mul, rp_sub, Nat.cast_zero, sub_zero, Nat.cast_mul] at h1 h2 ih ⊢
          have hbr : (planD b a w z p 3 cuts).breaks = cuts := rfl
          rw [hbr, h1, h2, ih, add_some3]
        · have hb : Nat.ble (Nat.add i 1) (Nat.mul st j0) = false := by
            cases hq : Nat.ble (Nat.add i 1) (Nat.mul st j0)
            · rfl
            · exact absurd (Nat.ble_eq.mp hq) hij
          rw [hb, if_neg hij]
    rw [hfull] at hs
    rw [rp_mul] at hs
    cases hq : (planD b a w z p 3 cuts).full w 0 (st * i) x (xs.map fun v => (⟨st * v.step, v.level⟩ : Node))
    · rw [hq] at hs; exact absurd hs Bool.false_ne_true
    · rw [hq] at hs; exact ⟨_, rfl, Nat.ble_eq.mp hs⟩

theorem cardD (h : pageMix b 6 a w l e i x xs=true)
    (hf₁ : fitD a w z p=true) (hf₂ : fitD (a-b) (w-6) (z-2) (p-r)=true)
    (hr : r=2 ∨ r=3) (hs : cardDCheckFast b a w z p r c cuts 1 i x xs=true) :
    CardD b 6 a w z p r l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,hr,fun ho => ?_⟩
  obtain ⟨c₀,hc₀,hcost⟩ := cardDCheckFast_sound (fitD_sound hf₁) hr (fitD_sound hf₂) ho hs
  have hxs : (xs.map fun v => (⟨1 * v.step, v.level⟩ : Node)) = xs := by
    induction xs with
    | nil => rfl
    | cons v vs ih => simp [ih]
  rw [one_mul, hxs] at hc₀
  exact ⟨bdr 6 6 i x xs,(bankD (fitD_sound hf₁) hr (fitD_sound hf₂) hc₀ ho).trans hcost,
    fun t ht => bdr_mix ha.positive le_rfl ht hc⟩

def MixedLin (b u a w l e t r : ℕ) :=
  ∃ (k:ℕ) (y:ℚ), 3*t<4*(k+1) ∧ y<r+1 ∧ (Offer b u a w l e k y ∨ OfferF b u a w l e k y)

structure CardM (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
      ∀ t≤w,MixedLin b u a w l e t (r t)

theorem cardM (h : pageMix b 6 a w l e i x xs=true)
    (hs : rowSeries (LinearRows.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c) :
    CardM b 6 a w l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRow,LinearRows.simple_eq ha.large ha.residual,
      rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
    simp_rw [LinearRows.count_eq ha.large ha.residual]
    exact hs
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := march_mix ha.positive hk hc
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩

end Aster71.Swell
end
end BevelCards
