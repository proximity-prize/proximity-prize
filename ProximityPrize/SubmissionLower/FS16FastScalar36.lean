import ProximityPrize.SubmissionLower.FS16FastScalar35
set_option Elab.async false

/- BevelKind -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section FastHinge
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Hinge
open Finset Contact
variable {a w k p m b u t r j δ : ℕ}
structure HingeSide where
  a : ℕ
  w : ℕ
  n : ℕ
  aSub : ℕ
  C2 : ℕ
  C1 : ℕ
  C0 : ℕ
  D2 : ℕ
  D1 : ℕ
  D0 : ℕ

def makeSide (a w k p : ℕ) : HingeSide :=
  let K := k + 1
  let n := w - 3 * K
  let t := Biv.momentN 0 n
  let m1 := Biv.momentN 1 n
  match Nat.ble (2 * (p + 1)) w with
  | true =>
    let r := w - 2 * (p + 1)
    let aa := (r + 2) * (r + 4)
    let u := w % 2
    let P2 := aa * (40 * r + 60)
    let P1 := aa * (10 * r * r + 60 * r + 60) + u * 60 * w
    let P0 := aa * (28 * r * r * r + 97 * r * r + 20 * r * w * w + 54 * r + 30 * w * w)
    let N2 := u * 60
    let N1 := aa * (40 * r * w + 60 * w) + u * 30
    let N0 := aa * (30 * r * r * w + 60 * r * w) + u * 15 * (2 * w * w + 6 * w + 3)
    ⟨a, w, n, a - K, N2, 960 * K * t + N1, 960 * K * m1 + N0, P2, P1, 960 * K * ((K + n) * t) + P0⟩
  | false =>
    ⟨a, w, n, a - K, 0, 960 * K * t, 960 * K * m1, 0, 0, 960 * K * ((K + n) * t)⟩

def evalSide (s : HingeSide) (m : ℕ) : ℕ × ℕ :=
  match s with
  | ⟨a, w, n, aSub, C2, C1, C0, D2, D1, D0⟩ =>
    (960 * Biv.costFast a w m + (C2 * m + C1) * m + C0,
     960 * Biv.costFast aSub n m + (D2 * m + D1) * m + D0)

theorem evalSide_value (hp : 2 * p ≤ w) (m : ℕ) :
    ((evalSide (makeSide a w k p) m).1 : ℤ) - (evalSide (makeSide a w k p) m).2 =
    80 * value a w k p m := by
  have h80 : 80 * rebate w p m = residualFee w p m := by
    have h : 80 * refund w p m = atEnd w p (antiderivative w m) := by
      exact boundary (fun P R => stepPoly m P R) _ _ (by
        intro P R he
        rw [he]
        push_cast
        unfold stepPoly antiderivative
        ring) hp
    rw [← rebate_eq hp, ← residualFee_eq hp] at h
    exact h
  have hdiff :
      ((evalSide (makeSide a w k p) m).1 : ℤ) - (evalSide (makeSide a w k p) m).2 =
      960 * Trim.price a w k m - residualFee w p m := by
    unfold evalSide makeSide Trim.price residualFee
    dsimp only
    by_cases h : 2 * (p + 1) ≤ w
    · rw [Nat.ble_eq.mpr h, if_pos h]
      dsimp only
      push_cast
      ring
    · have hf : Nat.ble (2 * (p + 1)) w = false := by
        cases hq : Nat.ble (2 * (p + 1)) w
        · rfl
        · exact absurd (Nat.ble_eq.mp hq) h
      rw [hf, if_neg h]
      dsimp only
      push_cast
      ring
  unfold value
  omega


def paySide (a w k p m a' w' k' p' m' fee δ : ℕ) : Bool :=
  let f := evalSide (makeSide a w k p) m
  let g := evalSide (makeSide a' w' k' p') m'
  Nat.ble (Nat.mul 2 p) w && Nat.ble (Nat.mul 2 p') w' &&
    Nat.ble (Nat.add (Nat.add f.1 g.2) (Nat.mul 960 fee))
      (Nat.add (Nat.add f.2 g.1) (Nat.mul 960 δ))

theorem paySide_sound {a' w' k' p' m' fee : ℕ}
    (h : paySide a w k p m a' w' k' p' m' fee δ = true) :
    value a w k p m + 12*(fee:ℤ) ≤ 12*(δ:ℤ) + value a' w' k' p' m' := by
  have ad (x y : ℕ) : Nat.add x y = x+y := rfl
  have mu (x y : ℕ) : Nat.mul x y = x*y := rfl
  simp only [paySide,Bool.and_eq_true,Nat.ble_eq,ad,mu] at h
  have h₁ := evalSide_value (a:=a) (k:=k) h.1.1 m
  have h₂ := evalSide_value (a:=a') (k:=k') h.1.2 m'
  omega

def approvedN (a w k p b r m δ j : ℕ) : Bool :=
  allowed a w k p m && allowed (a-b) (w-6) (k-2) (p-r) (m-j) &&
    decide (b≤a ∧ j≤m ∧ 2≤k ∧ 3≤p ∧ 2*(p+1)≤w ∧ (r=2 ∨ r=3)) &&
    paySide a w k p m (a-b) (w-6) (k-2) (p-r) (m-j) (penalty a w k m b j + budgetTail a w p m b r j) δ

theorem approvedN_sound (h : approvedN a w k p b r m δ j=true) :
    approved a w k p b r m δ j=true := by
  simp only [approvedN,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2.1,
    h.1.2.2.2.2.2.1,h.1.2.2.2.2.2.2,paySide_sound h.2⟩

def pairApprovedN (a w k p b u t r m δ j : ℕ) : Bool :=
  allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
    decide (b≤a ∧ j≤m ∧ w-u-3*(k-t+1)≤w-3*(k+1) ∧ 3≤p ∧ 2*(p+1)+1≤w ∧
      (u=6 ∨ u=7 ∧ w%2=1) ∧ (r=2 ∨ r=3)) &&
    paySide a w k p m (a-b) (w-u) (k-t) (p-r) (m-j) (pairFee a w k m b u t j + budgetPair a w p m b u r j) δ

theorem pairApprovedN_sound (h : pairApprovedN a w k p b u t r m δ j=true) :
    pairApproved a w k p b u t r m δ j=true := by
  simp only [pairApprovedN,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [pairApproved,Bool.and_eq_true,decide_eq_true_eq]
  obtain ⟨⟨ha,hb,hj,hk,hp,hw,hu,hr⟩,hf⟩ := h
  exact ⟨ha,hb,hj,hk,hp,hw,hu,hr,paySide_sound hf⟩

end FS16Aster71.Hinge
end
end FastHinge

section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}

def modelTest (a w z p : ℕ) : Bool :=
  if w≤z then decide (w≤a ∧ w≤2*p+1)
  else fitsTest a w z && decide (w≤2*p+1 ∨ (2*p≤w ∧ (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4) ∧ w≤2*p+z))

theorem modelTest_sound (hh : modelTest a w z p=true) : Model a w z p := by
  unfold modelTest at hh
  split at hh
  next h =>
    rw [decide_eq_true_eq] at hh
    exact .plain hh.1 hh.2 h
  rw [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨h,hp|⟨h₁,h₂,h₃⟩⟩ := hh
  · exact .cropped hp (fits_sound h)
  exact .both h₁ h₂ h₃ (fits_sound h)

def hotTest (a w z p m : ℕ) :=
  if w≤z then decide (w≤a ∧ w≤2*p+1) && hot a w m
  else decide (m≤a+2*w ∧ (w≤2*p+1 ∨ (2*p≤w ∧ (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4) ∧ w≤2*p+z))) &&
    hotC a w z

theorem hotTest_sound (hh : hotTest a w z p m=true) :
    ∃ n, m≤n ∧ DoubleCut.BalancedC a w z p n := by
  unfold hotTest at hh
  split at hh
  next hz =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨n,hm,hb⟩ := hot_sound hh.1.1 hh.2
    exact ⟨n,hm,full_balance hh.1.2 hz hb⟩
  rw [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hm,hp⟩,hc⟩ := hh
  have h := hotC_sound hc
  refine ⟨_,hm,?_⟩
  rcases hp with hp|⟨h₁,h₂,h₃⟩
  · exact crop_balance hp h
  simp only [hotC,decide_eq_true_eq] at hc
  refine ⟨le_rfl,?_⟩
  rw [DoubleCut.amount,←Hinge.bill_eq (by omega)]
  exact Hinge.balanced hc.1 le_rfl h₂ h₁ h₃ h.2

def bulkTest (b u a w z p t₀ r₀ m j δ : ℕ) : Bool :=
  if w≤z then
    decide (w≤a ∧ w-u≤a-b ∧ w≤2*p+1 ∧ w-u≤2*(p-r₀)+1 ∧ w-u≤z-t₀ ∧
      costFast a w m ≤ δ + costFast (a-b) (w-u) (m-j))
  else if w≤2*p+1 then
    decide (w-u≤2*(p-r₀)+1) && Trim.testStepAt t₀ a w z b u m 0 δ j
  else if t₀=2 ∧ u=6 then
    decide (t₀=2 ∧ u=6 ∧ 3*z≤w ∧ 3*(z-2)≤w-6) && Hinge.approvedN a w z p b r₀ m δ j
  else decide (3*z≤w ∧ 3*(z-t₀)≤w-u) && Hinge.pairApprovedN a w z p b u t₀ r₀ m δ j

theorem bulkTest_sound (hh : bulkTest b u a w z p t₀ r₀ m j δ=true) :
    bulk a w z p m ≤ δ + bulk (a-b) (w-u) (z-t₀) (p-r₀) (m-j) := by
  unfold bulkTest at hh
  split at hh
  next hz =>
    rw [decide_eq_true_eq] at hh
    obtain ⟨ha,ht,hp,hq,hk,he⟩ := hh
    rw [full_bulk hp hz,full_bulk hq hk,cost_fast ha,cost_fast ht]
    exact he
  split at hh
  next hp =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨hr,hh⟩ := hh
    rw [wide_bulk hp,wide_bulk hr]
    simpa only [zero_mul,Nat.sub_zero,zero_add,one_mul] using Trim.checked_stepAt hh
  split at hh
  · rw [Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨rfl,rfl,hz,hk⟩,hh⟩ := hh
    rw [bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
    exact Hinge.approved_le (Hinge.approvedN_sound hh)
  rw [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨hz,hk⟩,hh⟩ := hh
  rw [bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
  exact Hinge.pairApproved_le (Hinge.pairApprovedN_sound hh)

end FS16Aster71.Bevel
end
end
end

/- BevelCouple -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelCouple
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)





variable {Y₀ Y₁ X₀ X₁ : ℕ}


theorem delta_change {x y d : ℕ} (h : x ≤ y+d) :
    delta34 x ≤ delta34 y+((d+2)/3+1) := by
  unfold delta34
  by_cases h₁ : y ≤ x
  · omega
  omega

def extra (Y₀ X₀ d : ℕ) :=
  ((X₀/2+1)*(X₀/2+2)/2)*((X₀+1)*(Y₀/2+1))*((d+2)/3+1)

/-- Compare the capped tails pointwise on the residual board. Only the entries
stamped by a point in the small triangle can contribute to the error. -/
theorem compare_delta {a' w' z' m' : ℕ} (hc : Y₁ ≤ Y₀) (hz : Y₀ ≤ 2*z)
    (h₁ : m'+w'+a+4*z ≤ m+w+a'+4*z'+d) (h₂ : m'+w'+Y₁ ≤ a'+4*z'+X₀) :
    surplus a' w' z' Y₁ m' ≤ surplus a w z Y₀ m + extra Y₀ X₀ d := by
  let S := activeCorner a' w' z' Y₁ m'
  have hm : S ⊆ pocket Y₀ := (filter_subset ..).trans (pocket_mono hc)
  have ha : surplus a' w' z' Y₁ m' = ∑ v ∈ S,delta34 (corner a' w' z' m' v) := by
    refine (sum_subset (filter_subset ..) ?_).symm
    intro v hv hn
    have hn' : corner a' w' z' m' v=0 :=
      Nat.eq_zero_of_not_pos fun ht => hn (mem_filter.mpr ⟨hv,ht⟩)
    rw [hn']
    decide
  rw [ha]
  have hd (v : Quad) (hv : v ∈ S) : corner a' w' z' m' v ≤ corner a w z m v+d := by
    rcases v with ⟨i,j,t,r⟩
    have := mem_pocket.mp (hm hv)
    simp only [corner,height]
    omega
  have he := sum_le_sum (fun v hv => delta_change (hd v hv))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at he
  refine he.trans (Nat.add_le_add (sum_le_sum_of_subset hm) (Nat.mul_le_mul_right _ ?_))
  have ht := active_bound h₂
  exact ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))

theorem compare_bill {a' w' z' m' p' : ℕ} (hc : Y₁ ≤ Y₀)
    (h : Fits a w z p Y₀ m) (h' : Fits a' w' z' p' Y₁ m')
    (h₁ : m'+w'+a+4*z ≤ m+w+a'+4*z'+d) (h₂ : m'+w'+Y₁ ≤ a'+4*z'+X₀)
    (hr : (∑ x ∈ Hinge.pool a w z p,Hinge.charge w z p m x) + baseLine a' w' Y₁ m' +
         extra Y₀ X₀ d ≤
      (∑ x ∈ Hinge.pool a' w' z' p',Hinge.charge w' z' p' m' x) + baseLine a w Y₀ m + r) :
    bill a w z p (a+w-Y₀) m ≤ bill a' w' z' p' (a'+w'-Y₁) m' + r := by
  have ht := compare_delta hc h.third h₁ h₂
  rw [charge_sum h,charge_sum h',split_gain,split_gain] at hr
  omega

end FS16Aster71.Bevel
end
end
end BevelCouple

section BevelBill
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Bevel
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}

theorem bill_full (h : a+w ≤ L₀) (z p m : ℕ) :
    bill a w z p L₀ m = bulk a w z p m := by
  have ht : tiles a w z p L₀ = Hinge.pool a w z p := by
    ext x
    rw [tile,Hinge.inside,ord_eq]
    omega
  rw [bill,ht,bulk]
  symm
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
  have hh := deg_eq x
  rw [ord_eq] at hw
  by_cases ho : offset L₀ x.degree = 0
  · simp only [charge,Hinge.charge,ho,Nat.sub_zero]
  unfold offset at ho
  let t := offset L₀ x.degree
  let v := w-(x 1+2*x 2+3*x 3)
  have hv : v ≤ x 0-t := by unfold v t offset;omega
  rw [Hinge.charge,charge]
  dsimp only [Tickets.Joint.fee,Tickets.Joint.saved]
  rw [gain_tall (show v ≤ x 0 by omega),gain_tall hv]
  generalize Tickets.pairedGain v (x 1) (x 2) v (z-x 3) (p-(x 2+x 3)) = g
  have ha' : t ≤ x 0 := by unfold t offset;omega
  change m-(x 0+_) = m-t-(x 0-t+_)
  omega


-- [ag1 esp_fastline_nat: checksFit]
def checksFit (a w z p Y₀ m : ℕ) :=
  Nat.ble (Nat.mul 2 w) a && Nat.ble (Nat.mul 2 Y₀) w &&
  Nat.ble Y₀ (Nat.mul 2 z) && Nat.ble Y₀ p &&
  Nat.ble (Nat.add m Y₀) a &&
  Nat.ble (Nat.add (Nat.add m w) (Nat.mul 3 Y₀)) (Nat.add a (Nat.mul 4 p)) &&
  Nat.ble (Nat.add (Nat.add m w) Y₀) (Nat.add a (Nat.mul 2 (Nat.add z p)))

theorem fit_sound (h : checksFit a w z p Y₀ m=true) : Fits a w z p Y₀ m := by
  unfold checksFit at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩ := h
  exact ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆, h₇⟩

theorem Fits.lower (h : Fits a w z p Y₀ m) (hn : n ≤ m) :
    Fits a w z p Y₀ n := by
  have h₁ := h.first
  have h₂ := h.second
  have h₃ := h.last
  exact ⟨h.toFit,by omega,by omega,by omega⟩

def shock (a w z Y₀ m a' w' z' Y₁ m' : ℕ) :=
  extra Y₀ (m'+w'+Y₁-(a'+4*z')) (m'+w'+a+4*z-(m+w+a'+4*z'))

def rebateTest (b u a w z p t₀ r₀ Y₀ Y₁ m j δ : ℕ) :=
  let out := fastLine (a-b) (w-u) Y₁ (m-j) + shock a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
  let income := fastLine a w Y₀ m + δ
  decide (out ≤ income) && bulkTest b u a w z p t₀ r₀ m j (income-out)

theorem rebate_sound (hc : Y₁≤Y₀) (h : Fits a w z p Y₀ m)
    (h' : Fits (a-b) (w-u) (z-t₀) (p-r₀) Y₁ (m-j))
    (he : rebateTest b u a w z p t₀ r₀ Y₀ Y₁ m j δ=true) :
    bill a w z p (a+w-Y₀) m ≤
    δ + bill (a-b) (w-u) (z-t₀) (p-r₀) (a-b+(w-u)-Y₁) (m-j) := by
  simp only [rebateTest,Bool.and_eq_true,decide_eq_true_eq,fastLine_eq] at he
  have hb := bulkTest_sound he.2
  rw [add_comm δ]
  refine compare_bill (d:=m-j+(w-u)+a+4*z-(m+w+(a-b)+4*(z-t₀)))
    (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by omega) (by omega) ?_
  unfold bulk at hb
  unfold shock at he hb
  omega

end FS16Aster71.Bevel
end
end
end BevelBill
end

/- ScalarPairRate -/
set_option linter.all false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

section
namespace FS16Aster71.Hinge.Four
open Finset Contact
variable {a w p n m k P R v r j b t x z e δ : ℕ}
theorem tail_shift (hv : m+P+R≤a+v) (hp : 2≤P) (hb : b≤a) (hj : j≤m) :
    tail a m P R ≤ tail (a-b) (m-j) (P-2) R + triangle (R+1)*(v*(j+2-b)) := by
  unfold tail tailLoss
  refine tail_mono _ fun d t _ _ => ?_
  refine (loss_lip _ _ _).trans (Nat.add_le_add_left ?_ _)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem wide_shift (hp : 2≤p) (hw : 2*p≤w) (hb : b≤a) (hj : j≤m) :
    correction a w p m ≤ correction (a-b) (w-4) (p-2) (m-j) +
      tower w p * (peak a w p m*(j+2-b)) := by
  rw [correction,correction,tower,show (w-4)/2-(p-2)=w/2-p by omega,sum_mul,
    ←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [show w-4-2*(p-2+1+i)=w-2*(p+1+i) by omega,
    show p-2+1+i=p+1+i-2 by omega]
  exact tail_shift (by unfold peak;omega) (by omega) hb hj

theorem narrow_shift (hp : 1≤p) (hw : 2*(p+1)≤w) (hb : b≤a) (hj : j≤m) :
    correction a w p m ≤ correction (a-b) (w-4) (p-1) (m-j) +
      tower w p * (peak a w p m*(j+2-b)) +
      triangle (w-2*(p+1)+1) * triangle (peak a w p m-1) := by
  have h := wide_shift (p:=p+1) (by omega) hw hb hj
  rw [show p+1-2=p-1 by omega] at h
  have h₁ : correction a w p m = correction a w (p+1) m + tail a m (p+1) (w-2*(p+1)) := by
    unfold correction
    rw [show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm 1]
  have h₂ : tower w (p+1)≤tower w p := by
    unfold tower
    rw [show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine sum_le_sum fun i _ => ?_
    rw [show p+1+(i+1)=p+1+1+i by omega]
  rw [h₁]
  refine Nat.add_le_add (h.trans (Nat.add_le_add_left ?_ _)) (tail_max (by unfold peak;omega))
  exact Nat.mul_le_mul h₂ (Nat.mul_le_mul_right _ (by unfold peak;omega))

def budgetTail (a w p m b r j : ℕ) :=
  let v := peak a w p m
  rows w p * (v*(j+2-b)) +
    (if r=1 then tri (w-2*(p+1)+1)*tri (v-1) else 0)

theorem both (hp : 2≤p) (hw : 2*(p+1)≤w) (hb : b≤a) (hj : j≤m) (hr : r=1 ∨ r=2) :
    correction a w p m ≤ correction (a-b) (w-4) (p-r) (m-j) + budgetTail a w p m b r j := by
  simp only [budgetTail,rows_eq (by omega : 2*p≤w),tri_eq]
  rcases hr with rfl | rfl
  · rw [if_pos rfl,←Nat.add_assoc]
    exact narrow_shift (by omega) hw hb hj
  · rw [if_neg (by decide : ¬ (2:ℕ)=1),Nat.add_zero]
    exact wide_shift hp (by omega) hb hj

def penalty (a w k m b j : ℕ) :=
  Trim.changeFee (w-3*(k+1)) (w-4-3*(k-1+1)) (Trim.arg w m a k)
    (Trim.arg (w-4) (m-j) (a-b) (k-1))

theorem error_shift (b j : ℕ) (hw : 4≤w) (hk : 1≤k) (a m : ℕ) :
    Trim.errorFix (a-b) (w-4) (k-1) (m-j) ≤ Trim.errorFix a w k m + penalty a w k m b j := by
  unfold Trim.errorFix penalty
  exact Trim.change_bound (by omega) (by omega)

def approved (a w k p b r m δ j : ℕ) : Bool :=
  allowed a w k p m && allowed (a-b) (w-4) (k-1) (p-r) (m-j) &&
    decide (b≤a ∧ j≤m ∧ 1≤k ∧ 2≤p ∧ 2*(p+1)≤w ∧ (r=1 ∨ r=2) ∧
      value a w k p m + 12*(penalty a w k m b j + budgetTail a w p m b r j : ℕ) ≤
      12*(δ:ℤ) + value (a-b) (w-4) (k-1) (p-r) (m-j))

theorem approved_le (h : approved a w k p b r m δ j = true) :
    bill a w k p m ≤ δ + bill (a-b) (w-4) (k-1) (p-r) (m-j) := by
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hr,hg⟩ := h
  have x := bill_value (allowed_scope h₁)
  have y := bill_value (allowed_scope h₂)
  have u := both hp hw hb hj hr
  have v := error_shift b j (by omega : 4≤w) hk a m
  omega

end FS16Aster71.Hinge.Four
end

section
noncomputable section
namespace FS16Aster71.Bevel.Four
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ Y₀ Y₁ X₀ : ℕ}

def bulkTest (b u a w z p t₀ r₀ m j δ : ℕ) : Bool :=
  decide (t₀=1 ∧ u=4 ∧ 3*z≤w ∧ 3*(z-1)≤w-4) && Hinge.Four.approved a w z p b r₀ m δ j

theorem bulkTest_sound (hh : bulkTest b u a w z p t₀ r₀ m j δ=true) :
    bulk a w z p m ≤ δ + bulk (a-b) (w-u) (z-t₀) (p-r₀) (m-j) := by
  simp only [bulkTest,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨rfl,rfl,hz,hk⟩,hh⟩ := hh
  rw [bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
  exact Hinge.Four.approved_le hh

def rebateTest (b u a w z p t₀ r₀ Y₀ Y₁ m j δ : ℕ) :=
  let out := fastLine (a-b) (w-u) Y₁ (m-j) + shock a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
  let income := fastLine a w Y₀ m + δ
  decide (out ≤ income) && bulkTest b u a w z p t₀ r₀ m j (income-out)

theorem rebate_sound (hc : Y₁≤Y₀) (h : Fits a w z p Y₀ m)
    (h' : Fits (a-b) (w-u) (z-t₀) (p-r₀) Y₁ (m-j))
    (he : rebateTest b u a w z p t₀ r₀ Y₀ Y₁ m j δ=true) :
    bill a w z p (a+w-Y₀) m ≤
    δ + bill (a-b) (w-u) (z-t₀) (p-r₀) (a-b+(w-u)-Y₁) (m-j) := by
  simp only [rebateTest,Bool.and_eq_true,decide_eq_true_eq,fastLine_eq] at he
  have hb := bulkTest_sound he.2
  rw [add_comm δ]
  refine compare_bill (d:=m-j+(w-u)+a+4*z-(m+w+(a-b)+4*(z-t₀)))
    (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by omega) (by omega) ?_
  unfold bulk at hb
  unfold shock at he hb
  omega


variable {B : ℕ}

def trim (B : ℕ) (a w z p y r t j : ℕ) :=
  min y (min (a-B-t) (min ((a+4*p-t-w)/3)
    (min ((a-B+4*(p-r)-(t-j)-(w-4))/3)
      (min (a+2*(z+p)-t-w) (a-B+2*(z-1+(p-r))-(t-j)-(w-4))))))

def clipped (B : ℕ) (a w z p y l r t j δ : ℕ) :=
  let h := trim B a w z p y r t j
  let v := h+l-(B+4)
  decide ((B+4)≤h+l ∧ v≤h) &&
    checksFit a w z p h t && checksFit (a-B) (w-4) (z-1) (p-r) v (t-j) &&
    rebateTest B 4 a w z p 1 r h v t j δ

def bare (w t j : ℕ) := 2*t < 3*w ∨ 2*(t-j) < 3*(w-4)
instance (w t j : ℕ) : Decidable (bare w t j) := by unfold bare; infer_instance

def testOne (B : ℕ) (a w z p y l r t j δ : ℕ) :=
  if bare w t j then Flat.testOrder B 4 a w y l t j δ else clipped B a w z p y l r t j δ

def extra (_a _w _z _p _y _l _r _t _j : ℕ) := (0:ℕ)

def need (B : ℕ) :=
  max (262144*158+2795889*(B-2)+241*(131071*(B-2)))
    (max (262144*318+2795889*min (B-3) 5+241*(131071*(B-3)))
      (262144*397+2795889*min (B-4) 4+241*(131071*(B-4))))

def coupon (B : ℕ) (rare : Bool) (j : ℕ) : ℕ :=
  if rare then 160*(B+4-j) else B-2-j

def base (B : ℕ) (rare : Bool) : ℕ :=
  if rare then 160*(B+4)*262144-need B else if B=10 then 262142 else 262144

def rate (B : ℕ) (rare : Bool) : ℕ :=
  if rare then 241 else if B=10 then 2 else 1

def credit (B : ℕ) (rare : Bool) (_l _r i : ℕ) : ℕ :=
  base B rare-rate B rare*(i-131071*B)

def tariff (B : ℕ) (rare : Bool) (f i δ : ℕ) : ℕ :=
  δ+rate B rare*f*(i-131071*B)

variable {rare : Bool}

def checkAt (B : ℕ) (rare : Bool) (a w z p y l r m e U f j : ℕ) :=
  decide (B≤a ∧ 4≤w ∧ 1≤z ∧ r≤p ∧ l≤a+w-y ∧ coupon B rare 0*f≤U) &&
  Flat.hotTest (a-B) (w-4) m && hotTest (a-B) (w-4) (z-1) (p-r) m &&
  testOne B a w z p y l r (m-e*j) j (U-coupon B rare j*f)

def meter (B : ℕ) (rare : Bool) (a w z p y l r m e U f : ℕ) :=
  Flat.check (fun j =>
    let x := extra a w z p y l r (m-e*j) j
    checkAt B rare (a+x) w z p (y+x) l r m e U f j) (B+5)

def height (B : ℕ) (a w z p y r t j : ℕ) :=
  if bare w t j then Flat.localCap B 4 a w y t else a+w-trim B a w z p y r t j

def column (w z t j : ℕ) := if bare w t j then w-4 else z

def localRank [CharP k 2130706433] (B : ℕ) (H : Form k) (α β : k) (a w z p y d N t g h l : ℕ) :=
  finrank k ((stock k a w z p (a+w-y) d N).map (modTestC H α β (a-B) (w-4) g h l t))

theorem local_fee_at [CharP k 2130706433] (hH : H ∈ frame k B 4 1 r l)
    (hu : Raw.index H=4) (h : checkAt B rare a w z p Y₀ l r m e n f j=true)
    (hp : Precision α β H j) (hj : j≤(B+4)) (d N : ℕ) :
    localRank B H α β a w z p Y₀ d N (m-e*j) (column w (z-1) (m-e*j) j) (column w (p-r) (m-e*j) j) (height B a w z p Y₀ r (m-e*j) j-l) + coupon B rare j*f ≤ n := by
  simp only [checkAt,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb,hw,hz,hr,hl,hn⟩,ht⟩,hc⟩,he⟩ := h
  have hpay := Nat.mul_le_mul_right f (show coupon B rare j≤coupon B rare 0 by unfold coupon; split_ifs <;> omega)
  suffices hh : localRank B H α β a w z p Y₀ d N (m-e*j) (column w (z-1) (m-e*j) j) (column w (p-r) (m-e*j) j) (height B a w z p Y₀ r (m-e*j) j-l) ≤ n-coupon B rare j*f by omega
  unfold testOne at he
  unfold column height
  by_cases h0 : bare w (m-e*j) j
  · simp only [if_pos h0] at he ⊢
    unfold localRank
    obtain ⟨t,ht,hB⟩ := Flat.hotTest_sound ht
    simp only [Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨hy,hi,hv⟩,hs⟩ := he
    have hc' : a+w-Y₀ ≤ Flat.localCap B 4 a w Y₀ (m-e*j) :=
      Nat.sub_le_sub_left (min_le_left ..) _
    have hb' : H ∈ frame k B 4 4 4 l :=
      joint_box.mpr ⟨(joint_box.mp hH).1, hu.le, (index_caps H).1.trans hu.le,
        (index_caps H).2.trans hu.le,(joint_box.mp hH).2.2.2.2⟩
    have hl' : stock k a w z p (a+w-Y₀) d N ≤
        frame k a w w w (Flat.localCap B 4 a w Y₀ (m-e*j)) := by
      intro P hP
      obtain ⟨h₁,h₂,_,_,h₅⟩ := joint_box.mp (stock_le hP)
      exact joint_box.mpr ⟨h₁,h₂,(index_caps P).1.trans h₂,(index_caps P).2.trans h₂,h₅.trans hc'⟩
    have hx := modTest_boundC hb' hb hw hw hw (hl.trans hc') hp hB
      (show m-e*j-j ≤ t by omega) _ hl'
    apply Nat.le_of_add_le_add_right
    refine hx.trans ?_
    unfold Flat.localCap
    rw [show a+w-Flat.localTrim B 4 a w Y₀ (m-e*j)-l =
        a-B+(w-4)-(Flat.localTrim B 4 a w Y₀ (m-e*j)+l-(B+4)) by omega]
    exact Flat.step_sound (Flat.plain_of hi) (Flat.plain_of hv) hs
  simp only [if_neg h0] at he ⊢
  unfold localRank
  obtain ⟨t,hm,hB⟩ := hotTest_sound hc
  simp only [clipped,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hy,hs⟩,hi⟩,hv⟩,he⟩ := he
  have hc' : a+w-Y₀ ≤ a+w-trim B a w z p Y₀ r (m-e*j) j :=
    Nat.sub_le_sub_left (min_le_left ..) _
  have hl' : stock k a w z p (a+w-Y₀) d N ≤
      frame k a w z p (a+w-trim B a w z p Y₀ r (m-e*j) j) := by
    intro P hP
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := joint_box.mp (stock_le hP)
    exact joint_box.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans hc'⟩
  have hx := modTest_boundC hH hb hw hz hr (hl.trans hc') hp hB
    (show m-e*j-j ≤ t by omega) _ hl'
  apply Nat.le_of_add_le_add_right
  refine hx.trans ?_
  rw [show a+w-trim B a w z p Y₀ r (m-e*j) j-l =
    a-B+(w-4)-(trim B a w z p Y₀ r (m-e*j) j+l-(B+4)) by omega]
  exact rebate_sound hs (fit_sound hi) (fit_sound hv) he

theorem local_fee [CharP k 2130706433] (hH : H ∈ frame k B 4 1 r l)
    (hu : Raw.index H=4) (h : meter B rare a w z p Y₀ l r m e n f=true)
    (hp : Precision α β H j) (hj : j≤(B+4)) (d N : ℕ) :
    let x := extra a w z p Y₀ l r (m-e*j) j
    finrank k ((stock k a w z p (a+w-Y₀) d N).map
      (modTestC H α β (a+x-B) (w-4) (column w (z-1) (m-e*j) j)
        (column w (p-r) (m-e*j) j) (height B (a+x) w z p (Y₀+x) r (m-e*j) j-l) (m-e*j))) +
        coupon B rare j*f ≤ n := by
  let x := extra a w z p Y₀ l r (m-e*j) j
  have hc : checkAt B rare (a+x) w z p (Y₀+x) l r m e n f j=true :=
    by unfold meter at h; have h₀ := Flat.checked h (by omega : j<(B+5)); exact h₀
  have he := local_fee_at hH hu hc hp hj d N
  have hi : stock k a w z p (a+w-Y₀) d N ≤ stock k (a+x) w z p (a+x+w-(Y₀+x)) d N := by
    intro F hF
    refine stock_mem.mpr fun u hu => ?_
    obtain ⟨ht,hh⟩ := stock_mem.mp hF u hu
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := tile.mp ht
    exact ⟨tile.mpr ⟨h₀.trans (Nat.le_add_right ..),h₁,h₂,h₃,by omega⟩,hh⟩
  unfold localRank at he
  exact le_trans (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hi)) _) he

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} [CharP k 2130706433]

theorem level_credit (hc : Fintype.card ι=262144)
    (hs : 160*(∑ i,μ i) ≤ need B + 241*(j-131071*B)) (l r : ℕ) :
    credit B true l r j ≤ ∑ i,coupon B true (μ i) := by
  have h (i : ι) : 160*(B+4) ≤ 160*μ i+coupon B true (μ i) := by
    change 160*(B+4) ≤ 160*μ i+160*(B+4-μ i)
    omega
  have hh := sum_le_sum (s:=univ) fun i _ => h i
  simp only [sum_const,card_univ,hc,smul_eq_mul,sum_add_distrib,←mul_sum] at hh
  change 160*(B+4)*262144-need B-241*(j-131071*B) ≤ _
  omega

theorem nine_credit (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hx : x∈H.support) (ht : Finsupp.weight slope x=topSlope H)
    (hd : x.degree=9) (hw : x 0<7) (l r : ℕ) :
    credit 9 false l r (altitude 131071 H) ≤ ∑ i,coupon 9 false (μ i) := by
  change 262144-1*(altitude 131071 H-1179639) ≤ ∑ i,(7-μ i)
  have := crest_bound hi hc hp hx ht hw 131071
  omega

theorem nine_peak (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=9) (hu : Raw.index H=4) (hs : 13 ≤ topSlope H) (l r : ℕ) :
    credit 9 false l r (altitude 131071 H) ≤ ∑ i,coupon 9 false (μ i) := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ H.totalDegree := le_totalDegree hx
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := hs.trans_eq ht.symm
  have hd := deg_eq x
  rw [slope_eq] at hz
  rw [ord_eq] at hw
  exact nine_credit hi hc hp hx ht (by omega) (by omega) l r

theorem crest_credit (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hx : x∈H.support) (ht : Finsupp.weight slope x=topSlope H)
    (hd : x.degree=9 ∧ x 0≤6 ∨ x.degree=10 ∧ x 0≤7)
    (l r : ℕ) :
    credit 10 false l r (altitude 131071 H) ≤ ∑ i,coupon 10 false (μ i) := by
  change 262142-2*(altitude 131071 H-1310710) ≤ ∑ i,(8-μ i)
  rcases hd with ⟨hd,hw⟩|⟨hd,hw⟩
  · let v := fun i => if x 0 < μ i then 1 else (0:ℕ)
    have hv (i : ι) : 2 ≤ (8-μ i)+2*v i := by unfold v;split <;> omega
    have hh := sum_le_sum (s:=univ) fun i _ => hv i
    simp only [sum_const,card_univ,hc,smul_eq_mul,sum_add_distrib,←mul_sum] at hh
    have hr := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
      unfold v
      split
      · rw [pow_one];exact peak_zero (hp i).divides hx ht ‹_›
      rw [pow_zero];exact one_dvd _)
    have hz := Raw.ceiling 131071 H x hx
    omega
  have := crest_bound hi hc hp hx ht (by omega : x 0 < 8) 131071
  omega

theorem slope_credit (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=10) (hu : Raw.index H=4) (hs : 13 ≤ topSlope H) (l r : ℕ) :
    credit 10 false l r (altitude 131071 H) ≤ ∑ i,coupon 10 false (μ i) := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  refine crest_credit hi hc hp hx ht ?_ l r
  have ha : x.degree ≤ H.totalDegree := le_totalDegree hx
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := hs.trans_eq ht.symm
  rw [slope_eq,deg_eq] at hz
  rw [deg_eq] at ha ⊢
  rw [ord_eq] at hw
  omega

theorem cap_four (hu : Raw.index H = 4) : Clipped.endWeight H ≤ 1 := by
  refine Finset.sup_le fun x hx => ?_
  have hh : Contact.ord x ≤ 4 := (show Contact.ord x ≤ Raw.index H from
    Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
  rw [Clipped.tag_eq]
  rw [ord_eq] at hh
  omega
theorem topPair_cases (hu : Raw.index H = 4) (htop : Clipped.endWeight H = 1) :
    DoubleCut.topPair H = 1 ∨ DoubleCut.topPair H = 2 := by
  have hlo : 1 ≤ DoubleCut.topPair H := by
    rw [←htop]
    refine Finset.sup_le fun x hx => ?_
    have hj : Finsupp.weight DoubleCut.tag x ≤ DoubleCut.topPair H :=
      Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw [Clipped.tag_eq]
    rw [DoubleCut.tag_eq] at hj
    omega
  have hhi : DoubleCut.topPair H ≤ 2 := by
    refine Finset.sup_le fun x hx => ?_
    have hh : Contact.ord x ≤ 4 := (show Contact.ord x ≤ Raw.index H from
      Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
    rw [DoubleCut.tag_eq]
    rw [ord_eq] at hh
    omega
  omega



def advantage (B : ℕ) (a w z p y l r N i δ : ℕ) :=
  δ + volume (a-B) (w-4) (z-1) (p-r) (a+w-y-l) 131071 (N-i) <
    volume a w z p (a+w-y) 131071 N

def ticket (B : ℕ) (rare : Bool) (a w z p y l r m e U f i δ : ℕ) :=
  meter B rare a w z p y l r m e U f && decide (
    262144*U ≤ δ + base B rare*f)

theorem separate (hh : Raw.Atom R H) (hi : Function.Injective pin)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hb : H.totalDegree=B) (hu : Raw.index H=4) (ht : Clipped.endWeight H=1)
    (hr : DoubleCut.topPair H=r) (hs : topSlope H=l)
    (hP : credit B rare l r (altitude 131071 H) ≤ ∑ i,coupon B rare (μ i))
    (hm : ticket B rare a w z p Y₀ l r m e n f (altitude 131071 H) δ=true)
    (hg : advantage B a w z p Y₀ l r q (altitude 131071 H) (tariff B rare f (altitude 131071 H) δ)) :
    ∃ F ∈ physical k a w w 131071 q,¬H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F := by
  have hf : H ∈ frame k B 4 1 r l :=
    joint_box.mpr ⟨hb.le,hu.le,ht.le,hr.le,hs.le⟩
  rw [ticket,Bool.and_eq_true,decide_eq_true_eq] at hm
  have h₀ : volume a w z p (a+w-Y₀) 131071 q ≤ tariff B rare f (altitude 131071 H) δ +
      finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z p (a+w-Y₀) 131071 q) := by
    let col₁ i := column w (z-1) (m-e*μ i) (μ i)
    let col₂ i := column w (p-r) (m-e*μ i) (μ i)
    let dx i := extra a w z p Y₀ l r (m-e*μ i) (μ i)
    let col₃ i := height B (a+dx i) w z p (Y₀+dx i) r (m-e*μ i) (μ i)-l
    let g (i : ι) := modTestC H (pin i) (msg i) (a+dx i-B) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
    let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
      (a+dx i-B) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
    let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
    let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
    let S := stock k a w z p (a+w-Y₀) 131071 q
    have ha := simultaneous (V:=stock k a w z p (a+w-Y₀) 131071 q)
      (W:=reserveC pin msg (fun i => m-e*μ i) H a w z p (a+w-Y₀) 131071 q) (P:=T) g (by
        intro F hF ha
        refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
        obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (ha i)
        exact ⟨G,hg⟩)
    rw [stock_dim] at ha
    refine ha.trans (Nat.add_le_add_right ?_ _)
    have hlocal : (∑ i,finrank k (S.map (g i))) + (∑ i,coupon B rare (μ i))*f ≤ 262144*n := by
      rw [sum_mul,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
      refine sum_le_sum fun i _ => local_fee hf hu hm.1 (hp i) ?_ 131071 q
      have := contact_bound hh (hp i).divides
      omega
    have hsum := Nat.mul_le_mul_right f hP
    have hnum := hm.2
    change (∑ i,finrank k (S.map (g i))) ≤ tariff B rare f (altitude 131071 H) δ
    have hbase : base B rare ≤ credit B rare l r (altitude 131071 H) +
        rate B rare*(altitude 131071 H-131071*B) := by unfold credit;omega
    have hfee := Nat.mul_le_mul_right f hbase
    rw [Nat.add_mul,show rate B rare*(altitude 131071 H-131071*B)*f =
      rate B rare*f*(altitude 131071 H-131071*B) by ring] at hfee
    unfold tariff
    omega
  by_contra! h
  have he : reserveC pin msg (fun i => m-e*μ i) H a w z p (a+w-Y₀) 131071 q ≤
      multipleC H a w z p (a+w-Y₀) 1 r l 131071 q := by
    intro F hF
    obtain ⟨hS,hc⟩ := in_reserveC.mp hF
    apply factor_physicalC (.inl ht) (.inl hr) (.inl hs) hS
    by_contra hn
    exact h F (stock_full hS) hn hc
  have h₁ := (Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)
  rw [hb,hu] at h₁
  exact (show ¬ volume a w z p (a+w-Y₀) 131071 q ≤ _ from Nat.not_le.mpr hg)
    (h₀.trans (Nat.add_le_add_left h₁ _))


def shapeTest (a w z p l : ℕ) :=
  modelTest a w z p && checksFit a w z p (a+w-l) 0

theorem columns (ha : 131071*a≤n) (hb : shapeTest a w z p l=true) :
    volume a w z p l 131071 n + 131071*valueDegree a w z p l =
    n*valueCount a w z p l := by
  rw [shapeTest,Bool.and_eq_true] at hb
  have hf := (fit_sound hb.2).toFit
  have hm := modelTest_sound hb.1
  rw [valueDegree_eq hf hm,valueCount_eq hf hm,degree,count,volume,mul_sum,←sum_add_distrib]
  have he := sum_congr (s₁:=tiles a w z p l) (s₂:=tiles a w z p l) rfl
    (f:=fun x : Shape => n-131071*x.degree+131071*x.degree) (g:=fun _ => n)
    (fun x hx => Nat.sub_add_cancel ((Nat.mul_le_mul_left 131071 (tile.mp hx).1).trans ha))
  rw [he,sum_const,smul_eq_mul,mul_comm]

def volumeTest (B : ℕ) (a w z p y l r N i δ : ℕ) :=
  let L := a+w-y
  shapeTest a w z p L && shapeTest (a-B) (w-4) (z-1) (p-r) (L-l) &&
  decide (131071*a≤N ∧ 131071*(a-B)≤N-i ∧
    δ+(N-i)*valueCount (a-B) (w-4) (z-1) (p-r) (L-l)+131071*valueDegree a w z p L <
    N*valueCount a w z p L + 131071*valueDegree (a-B) (w-4) (z-1) (p-r) (L-l))

theorem volume_sound (h : volumeTest B a w z p Y₀ l r n i δ=true) :
    advantage B a w z p Y₀ l r n i δ := by
  simp only [volumeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hg⟩,ha,hb,h⟩ := h
  have h₁ := columns ha hf
  have h₂ := columns hb hg
  unfold advantage
  omega
end FS16Aster71.Bevel.Four
end
end
end

/- ScalarDisc -/
set_option linter.all false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] {n b e z m : ℕ}
abbrev Biv (k : Type) [Field k] := Polynomial (Polynomial k)
variable {P : Biv k} {t : Polynomial k}

def res (P : Biv k) (b : ℕ) := resultant P (derivative P) b (b-1)
theorem move (hP : P.natDegree=b) (t : Polynomial k) :
    res (taylor t P) b = res P b := by
  let ι := algebraMap (Polynomial k) (FractionRing (Polynomial k))
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  apply hi
  unfold res
  rw [←resultant_map_map,←resultant_map_map,←derivative_map,←derivative_map,map_taylor,←taylor_derivative]
  have hdeg : (P.map ι).natDegree=b := (natDegree_map_eq_of_injective hi _).trans hP
  have he := FS16Aster71.Pool.resultant_shift (P.map ι)
    (show (derivative (P.map ι)).natDegree ≤ b-1 by
      simpa only [hdeg] using natDegree_derivative_le (P.map ι)) (ι t)
  rwa [hdeg] at he

theorem det_dvd {A : Matrix (Fin n) (Fin n) (Polynomial k)} (r c : Fin n → ℕ)
    (hw : ∀ i j,t^(r i-c j) ∣ A i j)
    (hh : e+∑ j,c j ≤ ∑ i,r i) : t^e ∣ A.det := by
  rw [Matrix.det_apply']
  refine dvd_sum fun σ _ => dvd_mul_of_dvd_right ?_ _
  have h : e ≤ ∑ j,(r (σ j)-c j) := by
    have hsum : (∑ j,r (σ j)) ≤ (∑ j,(r (σ j)-c j)) + ∑ j,c j := by
      rw [←sum_add_distrib]
      exact sum_le_sum fun _ _ => by omega
    rw [Equiv.sum_comp σ r] at hsum
    omega
  refine (pow_dvd_pow _ h).trans ?_
  rw [←prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ (fun _ _ => hw _ _)

theorem det_high {A : Matrix (Fin n) (Fin n) (Polynomial k)} (r c : Fin n → ℕ)
    (hw : ∀ i j,A i j ≠ 0 → (A i j).natDegree+r i ≤ c j)
    (hh : ∑ j,c j ≤ e+∑ i,r i) : A.det.natDegree ≤ e := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  by_cases hz : ∏ j,A (σ j) j = 0
  · simp [hz]
  refine (natDegree_mul_le ..).trans ?_
  rw [natDegree_intCast,zero_add]
  apply (natDegree_prod_le _ _).trans
  have hs := sum_le_sum (s:=univ) (fun j hj => hw (σ j) j (fun h => hz (prod_eq_zero hj h)))
  rw [sum_add_distrib,Equiv.sum_comp σ r] at hs
  omega

def top (P : Biv k) (z : ℕ) :=
  ∀ i,P.coeff i ≠ 0 → (P.coeff i).natDegree + 131071*i ≤ z

def fee (b z : ℕ) := (b+(b-1))*z-131071*(b*b)

theorem res_high (hp : top P z) (hb : 0<b) (hu : b≤8) (hz : 131071*b ≤ z) :
    (res P b).natDegree ≤ fee b z := by
  let r (i : Fin (b+(b-1))) := 131071*i.val
  let c (j : Fin (b+(b-1))) : ℕ := j.addCases
    (fun x : Fin b => z-131071+131071*x.val) (fun x : Fin (b-1) => z+131071*x.val)
  apply det_high r c
  · intro i j
    unfold sylvester r c
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left,Fin.addCases_left]
      split
      next hj =>
        rw [coeff_derivative]
        intro hn
        have he := hp _ (left_ne_zero_of_mul hn)
        refine (Nat.add_le_add_right (natDegree_mul_le ..) _).trans ?_
        rw [←Nat.cast_succ,natDegree_natCast,add_zero]
        have := hj.1
        omega
      exact fun hn => (hn rfl).elim
    | right j =>
      rw [Fin.addCases_right,Fin.addCases_right]
      split
      next hj =>
        intro hn
        have he := hp _ hn
        have := hj.1
        omega
      exact fun hn => (hn rfl).elim
  unfold c r
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,Fin.coe_castAdd,Fin.val_natAdd,
    Nat.mul_add,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  unfold fee
  interval_cases b <;> simp only [Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> omega

def lower (t : Polynomial k) (P : Biv k) (b : ℕ) (w : List ℕ) :=
  ∀ i : ℕ,i ≤ b → t^(w.getD i 0) ∣ P.coeff i

def charge (b : ℕ) (c : List ℕ) (j : Fin (b+(b-1))) : ℕ :=
  j.addCases (fun u : Fin b => c.getD u.val 0)
    (fun u : Fin (b-1) => c.getD (b+u.val) 0)

def valid (b e : ℕ) (w r c : List ℕ) :=
  (e+∑ j,charge b c j ≤ ∑ i : Fin (b+(b-1)),r.getD i.val 0) ∧
  (∀ (i : Fin (b+(b-1))) (j : Fin b), j.val ≤ i.val → i.val ≤ j.val+(b-1) →
    r.getD i.val 0 ≤ c.getD j.val 0+w.getD (i.val-j.val+1) 0) ∧
  (∀ (i : Fin (b+(b-1))) (j : Fin (b-1)), j.val ≤ i.val → i.val ≤ j.val+b →
    r.getD i.val 0 ≤ c.getD (b+j.val) 0+w.getD (i.val-j.val) 0)

instance (b e : ℕ) (w r c : List ℕ) : Decidable (valid b e w r c) := by
  unfold valid
  infer_instance

theorem res_low {w r c : List ℕ} (hl : lower t P b w) (h : valid b e w r c) :
    t^e ∣ res P b := by
  apply det_dvd (fun i => r.getD i.val 0) (charge b c) _ h.1
  intro i j
  unfold sylvester charge
  rw [Matrix.of_apply]
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.addCases_left,Fin.addCases_left]
    split
    next hj =>
      rw [coeff_derivative]
      have hh := h.2.1 i j hj.1 hj.2
      have := j.isLt
      have := hj.2
      exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le_iff_le_add'.mpr hh)).trans
        (hl _ (by omega))) _
    exact dvd_zero _
  | right j =>
    rw [Fin.addCases_right,Fin.addCases_right]
    split
    next hj =>
      have hh := h.2.2 i j hj.1 hj.2
      have := hj.2
      exact (pow_dvd_pow _ (Nat.sub_le_iff_le_add'.mpr hh)).trans (hl _ (by omega))
    exact dvd_zero _

end FS16Scalar7109.Discs
end

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] {n b e z m : ℕ}
variable {P Q G E : Biv k} {t : Polynomial k}
structure Gauge (k : Type) [Field k] where
  val : Polynomial k → ℤ
  mul : ∀ x y,x≠0 → y≠0 → val (x*y)=val x+val y
  sub : ∀ x y (b : ℤ),(x≠0 → b≤val x) → (y≠0 → b≤val y) → x-y≠0 → b≤val (x-y)

variable (g : Gauge k) (u : ℤ)
def low (P : Biv k) (b : ℤ) :=
  ∀ i,P.coeff i ≠ 0 → b ≤ g.val (P.coeff i)+u*i

theorem first (h : P ≠ 0) : ∃ i,P.coeff i ≠ 0 ∧
    ∀ j,P.coeff j≠0 → g.val (P.coeff i)+u*i ≤ g.val (P.coeff j)+u*j ∧
      (g.val (P.coeff i)+u*i = g.val (P.coeff j)+u*j → i≤j) := by
  let f (i : ℕ) := g.val (P.coeff i)+u*i
  obtain ⟨i,hi,he⟩ := exists_min_image P.support f (Polynomial.support_nonempty.mpr h)
  let A := P.support.filter fun j => f j=f i
  obtain ⟨j,hj,hm⟩ := exists_min_image A id ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨hj,eq⟩ := mem_filter.mp hj
  refine ⟨j,mem_support_iff.mp hj,fun r hr => ⟨eq.trans_le (he _ (mem_support_iff.mpr hr)),?_⟩⟩
  intro hx
  exact hm _ (mem_filter.mpr ⟨mem_support_iff.mpr hr,hx.symm.trans eq⟩)

theorem split_low {b : ℤ} (h : low g u (P*Q) b)
    (i j : ℕ) (hi : P.coeff i ≠ 0) (hj : Q.coeff j ≠ 0) :
    b ≤ g.val (P.coeff i)+u*i+(g.val (Q.coeff j)+u*j) := by
  obtain ⟨a,ha,hm⟩ := first g u (show P≠0 by intro he; rw [he,coeff_zero] at hi;contradiction)
  obtain ⟨c,hc,hn⟩ := first g u (show Q≠0 by intro he; rw [he,coeff_zero] at hj;contradiction)
  apply le_trans _ (add_le_add (hm _ hi).1 (hn _ hj).1)
  by_contra! hsmall
  let f (p : ℕ × ℕ) := P.coeff p.1*Q.coeff p.2
  let M := g.val (P.coeff a*Q.coeff c)+1
  have hm' : M = g.val (P.coeff a)+g.val (Q.coeff c)+1 := by unfold M;rw [g.mul _ _ ha hc]
  have key (s : Finset (ℕ × ℕ)) (hs : ∀ p∈s,p.1+p.2=a+c ∧ p≠(a,c)) :
      ∀ x : Polynomial k,(x≠0 → M≤g.val x) →
      x-∑ p∈s,f p≠0 → M≤g.val (x-∑ p∈s,f p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      intro x hx
      rw [sum_insert hp,←sub_sub]
      apply ih (fun r hr => hs r (mem_insert_of_mem hr))
      apply g.sub _ _ _ hx
      intro hne
      obtain ⟨he,hd⟩ := hs p (mem_insert_self ..)
      have h₁ := left_ne_zero_of_mul hne
      have h₂ := right_ne_zero_of_mul hne
      obtain ⟨h₃,h₄⟩ := hm p.1 h₁
      obtain ⟨h₅,h₆⟩ := hn p.2 h₂
      have he' : u*(p.1:ℤ)+u*p.2=u*(a:ℤ)+u*c := by
        rw [←mul_add,←mul_add,←Nat.cast_add,←Nat.cast_add,he]
      unfold f
      rw [g.mul _ _ h₁ h₂]
      by_contra! hh
      apply hd
      apply Prod.ext <;> simp only <;> omega
  have hh : (P*Q).coeff (a+c)≠0 → M ≤ g.val ((P*Q).coeff (a+c)) := by
    intro hh
    have he := h _ hh
    rw [Nat.cast_add,mul_add] at he
    omega
  have hmem : (a,c) ∈ antidiagonal (a+c) := by simp
  have he := key ((antidiagonal (a+c)).erase (a,c)) (fun p hp =>
    ⟨mem_antidiagonal.mp (mem_erase.mp hp).2,(mem_erase.mp hp).1⟩) _ hh
  rw [coeff_mul,←add_sum_erase _ _ hmem,add_sub_cancel_right] at he
  have hh' : g.val (P.coeff a*Q.coeff c)+1 ≤ g.val (P.coeff a*Q.coeff c) := he (mul_ne_zero ha hc)
  omega

def highGauge (k : Type) [Field k] : Gauge k where
  val x := -(x.natDegree:ℤ)
  mul x y hx hy := by rw [natDegree_mul hx hy];omega
  sub x y b hx hy h := by
    by_cases hx' : x=0
    · subst x
      rw [zero_sub,natDegree_neg]
      exact hy (by simpa using h)
    by_cases hy' : y=0
    · subst y
      rw [sub_zero]
      exact hx hx'
    have := natDegree_sub_le x y
    specialize hx hx'
    specialize hy hy'
    omega

def localGauge (α : k) (v : ℕ) : Gauge k where
  val x := ↑(v*rootMultiplicity α x)
  mul x y hx hy := by rw [rootMultiplicity_mul (mul_ne_zero hx hy),Nat.mul_add,Nat.cast_add]
  sub x y b hx hy h := by
    by_cases hx' : x=0
    · subst x
      have hy0 : y≠0 := by simpa using h
      have hh := (le_rootMultiplicity_iff h).mpr (dvd_sub (dvd_zero _) (pow_rootMultiplicity_dvd y α))
      exact (hy hy0).trans (by exact_mod_cast Nat.mul_le_mul_left v hh)
    by_cases hy' : y=0
    · subst y
      rw [sub_zero]
      exact hx hx'
    have hl : min (rootMultiplicity α x) (rootMultiplicity α y) ≤ rootMultiplicity α (x-y) :=
      (le_rootMultiplicity_iff h).mpr (dvd_sub ((le_rootMultiplicity_iff hx').mp (min_le_left ..))
        ((le_rootMultiplicity_iff hy').mp (min_le_right ..)))
    have hh := Nat.mul_le_mul_left v hl
    rcases le_total (rootMultiplicity α x) (rootMultiplicity α y) with he|he
    · rw [min_eq_left he] at hh
      exact (hx hx').trans (by exact_mod_cast hh)
    rw [min_eq_right he] at hh
    specialize hx hx'
    specialize hy hy'
    omega

def weight (P : Biv k) := P.support.sup fun i => (P.coeff i).natDegree+131071*i

theorem weight_le : weight P ≤ z ↔ top P z := by
  simp only [weight,Finset.sup_le_iff,mem_support_iff,top]

theorem degree_le (h : P≠0) : 131071*P.natDegree ≤ weight P := by
  have hh := (weight_le.mp le_rfl : top P (weight P)) _ (show P.coeff P.natDegree ≠ 0 by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h)
  omega

theorem weight_mul (hp : P≠0) (hq : Q≠0) :
    weight P+weight Q ≤ weight (P*Q) := by
  have h : low (highGauge k) (-131071) (P*Q) (-(weight (P*Q):ℤ)) := by
    intro i hi
    have := (weight_le.mp le_rfl : top (P*Q) (weight (P*Q))) i hi
    simp only [highGauge]
    omega
  obtain ⟨i,hi,he⟩ := P.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hp)
    (fun i => (P.coeff i).natDegree+131071*i)
  obtain ⟨j,hj,hf⟩ := Q.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hq)
    (fun i => (Q.coeff i).natDegree+131071*i)
  have hs := split_low _ _ h i j (mem_support_iff.mp hi) (mem_support_iff.mp hj)
  simp only [highGauge] at hs
  unfold weight at hs
  unfold weight
  rw [he,hf]
  omega

variable (K' : Type) [Field K'] [Algebra (Polynomial k) K'] [IsFractionRing (Polynomial k) K']
local notation "φ" => algebraMap (Polynomial k) K'

theorem prim (hp : Irreducible P) (hd : 0<P.natDegree) : P.IsPrimitive := by
  refine isPrimitive_iff_isUnit_of_C_dvd.mpr fun x hx => ?_
  obtain ⟨a,ha⟩ := hx
  rcases hp.isUnit_or_isUnit ha with h|h
  · simpa using h.map (evalRingHom (0:Polynomial k))
  have h₁ := natDegree_mul_le (p:=C x) (q:=a)
  rw [←ha,natDegree_C,natDegree_eq_zero_of_isUnit h] at h₁
  omega

variable [CharP K' 2130706433]
include K' in
theorem disc_ne (hg : Irreducible G) (hd : 0<G.natDegree) (hu : G.natDegree≤8) :
    res G G.natDegree≠0 := by
  have hi : Function.Injective φ := IsFractionRing.injective _ _
  have hm := ((prim hg hd).irreducible_iff_irreducible_map_fraction_map (K:=K')).mp hg
  have hc := FS16Aster71.Pool.derivative_regular hm (by rw [natDegree_map_eq_of_injective hi];omega)
  intro he
  have hx := FS16Aster71.Pool.resultant_long hm.ne_zero (natDegree_derivative_le _) hc
  rw [derivative_map,natDegree_map_eq_of_injective hi,resultant_map_map] at hx
  exact hx (by unfold res at he;rw [he,map_zero])

def tr (P : Biv k) (f : Polynomial k) : Polynomial k :=
  P.coeff (P.natDegree-1)+(P.natDegree:Polynomial k)*P.leadingCoeff*f

theorem tr_eq (hd : 0<P.natDegree) (f : Polynomial k) :
    (taylor f P).coeff (P.natDegree-1) = tr P f := by
  have hh : (hasseDeriv (P.natDegree-1) P).natDegree < 2 :=
    (natDegree_hasseDeriv_le ..).trans_lt (by omega)
  rw [taylor_coeff,eval_eq_sum_range' hh,Finset.sum_range_succ,Finset.sum_range_one]
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,pow_one,
    Nat.add_comm 1 (P.natDegree-1),Nat.sub_add_cancel hd,coeff_natDegree]
  unfold tr
  rw [←Nat.choose_symm (Nat.sub_le P.natDegree 1),Nat.sub_sub_self hd,Nat.choose_one_right]

theorem tr_deg (hp : P≠0) (hd : 0<P.natDegree) (f : Polynomial k) (hf : f.natDegree≤131071) :
    (tr P f).natDegree+131071*P.natDegree ≤ weight P + 131071 := by
  have ht : top P (weight P) := weight_le.mp le_rfl
  have h₁ := ht _ (show P.coeff P.natDegree ≠ 0 by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp)
  rw [coeff_natDegree] at h₁
  have h₂ : (P.coeff (P.natDegree-1)).natDegree+131071*(P.natDegree-1) ≤ weight P := by
    by_cases he : P.coeff (P.natDegree-1)=0
    · rw [he,natDegree_zero];omega
    exact ht _ he
  unfold tr
  refine le_trans (Nat.add_le_add_right (natDegree_add_le ..) _) ?_
  have h₃ := natDegree_mul_le (p:=(P.natDegree:Polynomial k)) (q:=P.leadingCoeff)
  rw [natDegree_natCast] at h₃
  have h₄ := natDegree_mul_le (p:=(P.natDegree:Polynomial k)*P.leadingCoeff) (q:=f)
  omega

theorem lead_deg (hp : P≠0) :
    P.leadingCoeff.natDegree+131071*P.natDegree ≤ weight P := by
  have ht : top P (weight P) := weight_le.mp le_rfl
  have h₁ := ht _ (show P.coeff P.natDegree ≠ 0 by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp)
  rwa [coeff_natDegree] at h₁

def stamp (α : k) (P : Biv k) := rootMultiplicity α P.leadingCoeff

variable {α β : k} {f : Polynomial k}
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
def Notes (pin msg : ι → k) (P : Biv k) : Prop :=
  ∃ f : Polynomial k, f.natDegree ≤ 131071 ∧ tr P f ≠ 0 ∧
    178315 ≤ (∑ i,if f.eval (pin i)=msg i then 1 else 0 : ℕ)

theorem total {f : Polynomial k} (hi : Function.Injective pin) (hn : f≠0) :
    (∑ i,rootMultiplicity (pin i) f) ≤ f.natDegree :=
  FS16Aster71.Contact.roots_bound hi hn (fun i _ => pow_rootMultiplicity_dvd f (pin i))

theorem receipt (hd : 0<G.natDegree) (hn : tr G f≠0) {b : ℕ}
    (hl : b ≤ stamp α G+1)
    (hh : (Polynomial.X-C α)^b ∣ (taylor (C β) G).coeff (G.natDegree-1)) :
    b ≤ rootMultiplicity α (tr G f) + (if f.eval α=β then 0 else 1 : ℕ) := by
  rw [tr_eq hd] at hh
  let δ : ℕ := if f.eval α=β then 1 else 0
  have hev : (Polynomial.X-C α)^δ ∣ f-C β := by
    unfold δ
    split
    next h =>
      rw [pow_one,dvd_iff_isRoot]
      change eval α (f-C β)=0
      rw [eval_sub,eval_C,h,sub_self]
    rw [pow_zero];exact one_dvd _
  have hv : (Polynomial.X-C α)^(stamp α G+δ) ∣ tr G f - tr G (C β) := by
    rw [tr,tr,add_sub_add_left_eq_sub,←mul_sub,mul_assoc,pow_add]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (pow_rootMultiplicity_dvd ..) hev) _
  have hs := dvd_add ((pow_dvd_pow _ (min_le_right b _)).trans hv)
    ((pow_dvd_pow _ (min_le_left b (stamp α G+δ))).trans hh)
  rw [sub_add_cancel] at hs
  have ht := (le_rootMultiplicity_iff hn).mpr hs
  unfold δ at ht
  split_ifs at ht ⊢ <;> omega

def toll (α β : k) (G : Biv k) (f : Polynomial k) :=
  rootMultiplicity α (tr G f) + (if f.eval α=β then 0 else 1 : ℕ)

theorem toll_sum (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hg : G≠0) (hd : 0<G.natDegree) (hf : f.natDegree≤131071) (hn : tr G f≠0)
    (hm : 178315 ≤ (∑ i,if f.eval (pin i)=msg i then 1 else 0 : ℕ)) :
    (∑ i,toll (pin i) (msg i) G f)+131071*G.natDegree ≤ weight G+214900 := by
  have h₀ : (∑ i,if f.eval (pin i)=msg i then 0 else 1 : ℕ) +
      (∑ i,if f.eval (pin i)=msg i then 1 else 0 : ℕ) = 262144 := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _i : ι,(1:ℕ) := by refine sum_congr rfl fun i _ => ?_;split <;> rfl
      _ = _ := by simp [hc]
  have he := total hi hn
  have hh := tr_deg hg hd f hf
  unfold toll
  rw [sum_add_distrib]
  omega


end FS16Scalar7109.Discs
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] {n b e z m v i h r d : ℕ}
variable {P Q G E : Biv k} {t : Polynomial k} {α β : k} {f : Polynomial k}
variable {ι : Type} [Fintype ι] {pin msg : ι → k}

/-- Minimum order after translating the second variable by the received value. -/
def level (α β : k) (v : ℕ) (P : Biv k) :=
  sInf {n : ℕ | ∃ i,(taylor (C β) P).coeff i ≠ 0 ∧
    n=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i}

theorem level_le (h : (taylor (C β) P).coeff i ≠ 0) (α : k) (v : ℕ) :
    level α β v P ≤ v*rootMultiplicity α ((taylor (C β) P).coeff i)+i :=
  Nat.sInf_le ⟨i,h,rfl⟩

theorem attained (hp : P ≠ 0) (α β : k) (v : ℕ) :
    ∃ i,(taylor (C β) P).coeff i ≠ 0 ∧
      level α β v P=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i := by
  have hi : (taylor (C β) P).coeff (taylor (C β) P).natDegree ≠ 0 := by
    rw [coeff_natDegree,leadingCoeff_taylor]
    exact leadingCoeff_ne_zero.mpr hp
  apply Nat.sInf_mem (s:={n : ℕ | ∃ i,(taylor (C β) P).coeff i ≠ 0 ∧
    n=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i})
  exact ⟨_,_,hi,rfl⟩

theorem level_mul (hp : P≠0) (hq : Q≠0) (α β : k) (v : ℕ) :
    level α β v (P*Q) ≤ level α β v P + level α β v Q := by
  obtain ⟨i,hi,he⟩ := attained hp α β v
  obtain ⟨j,hj,hf⟩ := attained hq α β v
  have hl : low (localGauge α v) 1 (taylor (C β) P*taylor (C β) Q)
      (level α β v (P*Q)) := by
    rw [←taylor_mul]
    intro b hb
    simp only [localGauge,one_mul]
    exact_mod_cast level_le hb α v
  have hx := split_low _ _ hl i j hi hj
  simp only [localGauge,one_mul] at hx
  omega

theorem level_cap (hp : Irreducible P) (hd : 0<P.natDegree) (α β : k) :
    level α β 2 P ≤ P.natDegree := by
  by_contra! h
  have hdv : C (Polynomial.X-C α) ∣ taylor (C β) P := by
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro i
    by_cases he : (taylor (C β) P).coeff i = 0
    · rw [he];exact dvd_zero _
    have hi : i ≤ P.natDegree := by
      rw [←natDegree_taylor P (C β)]
      exact le_of_not_gt (fun h => he (coeff_eq_zero_of_natDegree_lt h))
    have hx := level_le he α 2
    have he' := (le_rootMultiplicity_iff (a:=α) (n:=1) he).mp (by omega)
    rwa [pow_one] at he'
  obtain ⟨R,hR⟩ := hdv
  have hx : C (Polynomial.X-C α) ∣ P := by
    refine ⟨taylor (-C β) R,?_⟩
    have ht := congrArg (taylor (-C β)) hR
    rwa [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
  have hh := natDegree_eq_zero_of_isUnit ((isPrimitive_iff_isUnit_of_C_dvd.mp (prim hp hd)) _ hx)
  rw [natDegree_X_sub_C] at hh
  omega

theorem level_shape (hp : P≠0) (α β : k) :
    level α β 1 P ≤ level α β 2 P ∧ level α β 2 P ≤ 2*level α β 1 P := by
  obtain ⟨i,hi,he⟩ := attained hp α β 1
  obtain ⟨j,hj,hf⟩ := attained hp α β 2
  have := level_le hi α 2
  have := level_le hj α 1
  omega

theorem level_dvd (hh : h≤level α β 2 G) (hr : r≤level α β 1 G)
    (hi : b=0 ∨ 2*(b-1)+i<h ∨ b-1+i<r) :
    (Polynomial.X-C α)^b ∣ (taylor (C β) G).coeff i := by
  by_cases hx : (taylor (C β) G).coeff i=0
  · rw [hx]; exact dvd_zero _
  have := level_le hx α 2
  have := level_le hx α 1
  exact (le_rootMultiplicity_iff hx).mp (by omega)

theorem max_toll (hd : 0<G.natDegree) (hn : tr G f≠0)
    (hh : G.natDegree ≤ level α β 2 G) : 1 ≤ toll α β G f :=
  receipt hd hn (Nat.succ_pos _) (level_dvd hh le_rfl (by omega))

theorem level_row {w R S : List ℕ} (hh : h≤level α β 2 G) (hr : r≤level α β 1 G)
    (hd : G.natDegree=d) (hn : res G G.natDegree≠0)
    (hw : ∀ i : Fin (d+1), let b := w.getD i.val 0
          b=0 ∨ 2*(b-1)+i.val<h ∨ b-1+i.val<r)
    (hv : valid d b w R S) :
    b ≤ rootMultiplicity α (res G G.natDegree) := by
  apply (le_rootMultiplicity_iff hn).mpr
  rw [hd,←move hd (C β)]
  exact res_low (fun i hi => level_dvd hh hr (hw ⟨i,by omega⟩)) hv

/-- Each linear factor pays through its trace. Higher degree irreducible factors
also pay through the resultant with their derivative. -/
def effort (α β : k) (G : Biv k) := 81*level α β 2 G + 79*level α β 1 G

end FS16Scalar7109.Discs
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] {n b e z m v i h r d : ℕ}
variable {P Q G E : Biv k} {t : Polynomial k} {α β : k} {f : Polynomial k}
variable {ι : Type} [Fintype ι] {pin msg : ι → k}


theorem cost_1 (hg : Irreducible G) (hd : G.natDegree=1) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    1*effort α β G ≤ 0+160*toll α β G f+0*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  omega

theorem cost_2 (hg : Irreducible G) (hd : G.natDegree=2) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    1*effort α β G ≤ 160+2*toll α β G f+79*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h2 : 2 ≤ level α β 2 G
  · have xh : level α β 2 G = 2 := by omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 2 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,1,0]) (R:=[2,1,0]) (S:=[1,0,0]) h2 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r1 : 1 ≤ level α β 1 G
    · have hx : 1 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[1,1,0]) (R:=[1,0,0]) (S:=[0,0,0]) h2 r1 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

theorem cost_3 (hg : Irreducible G) (hd : G.natDegree=3) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    3*effort α β G ≤ 802+164*toll α β G f+79*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h3 : 3 ≤ level α β 2 G
  · have xh : level α β 2 G = 3 := by omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,0]) (R:=[4,3,2,1,0]) (S:=[2,1,0,1,0]) h3 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 3 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,1,1,0]) (R:=[2,1,1,0,0]) (S:=[1,0,0,0,0]) h3 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h2 : 2 ≤ level α β 2 G
  · have xh : level α β 2 G = 2 := by omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 2 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,1,0,0]) (R:=[2,1,0,0,0]) (S:=[1,0,0,0,0]) h2 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

theorem cost_4 (hg : Irreducible G) (hd : G.natDegree=4) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    1*effort α β G ≤ 320+52*toll α β G f+27*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h4 : 4 ≤ level α β 2 G
  · have xh : level α β 2 G = 4 := by omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 12 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,0]) (R:=[6,5,4,3,2,1,0]) (S:=[3,2,1,0,2,1,0]) h4 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 7 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,1,0]) (R:=[4,3,2,1,1,0,0]) (S:=[2,1,0,0,1,0,0]) h4 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,2,1,1,0]) (R:=[3,2,2,1,1,0,0]) (S:=[1,1,0,0,1,0,0]) h4 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h3 : 3 ≤ level α β 2 G
  · have xh : level α β 2 G = 3 := by omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,0,0]) (R:=[4,3,2,1,0,0,0]) (S:=[2,1,0,0,1,0,0]) h3 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 3 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,1,1,0,0]) (R:=[2,1,1,0,0,0,0]) (S:=[1,0,0,0,0,0,0]) h3 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

theorem cost_5 (hg : Irreducible G) (hd : G.natDegree=5) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    3*effort α β G ≤ 1130+6*toll α β G f+79*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h5 : 5 ≤ level α β 2 G
  · have xh : level α β 2 G = 5 := by omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 20 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,0]) (R:=[8,7,6,5,4,3,2,1,0]) (S:=[4,3,2,1,0,3,2,1,0]) h5 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 13 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,1,0]) (R:=[6,5,4,3,2,1,1,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h5 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 10 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,2,1,1,0]) (R:=[4,3,3,2,2,1,1,0,0]) (S:=[2,1,1,0,0,1,1,0,0]) h5 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h4 : 4 ≤ level α β 2 G
  · have xh : level α β 2 G = 4 := by omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 12 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,0,0]) (R:=[6,5,4,3,2,1,0,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h4 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 7 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,1,0,0]) (R:=[4,3,2,1,1,0,0,0,0]) (S:=[2,1,0,0,0,1,0,0,0]) h4 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,2,1,1,0,0]) (R:=[3,2,2,1,1,0,0,0,0]) (S:=[1,1,0,0,0,1,0,0,0]) h4 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h3 : 3 ≤ level α β 2 G
  · have xh : level α β 2 G = 3 := by omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,0,0,0]) (R:=[4,3,2,1,0,0,0,0,0]) (S:=[2,1,0,0,0,1,0,0,0]) h3 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 3 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,1,1,0,0,0]) (R:=[2,1,1,0,0,0,0,0,0]) (S:=[1,0,0,0,0,0,0,0,0]) h3 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

theorem cost_6 (hg : Irreducible G) (hd : G.natDegree=6) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    1*effort α β G ≤ 461+21*toll α β G f+20*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h6 : 6 ≤ level α β 2 G
  · have xh : level α β 2 G = 6 := by omega
    by_cases r6 : 6 ≤ level α β 1 G
    · have hx : 30 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[6,5,4,3,2,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0]) (S:=[5,4,3,2,1,0,4,3,2,1,0]) h6 r6 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 21 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,1,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h6 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 16 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,2,1,1,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0]) (S:=[3,2,1,1,0,0,2,1,1,0,0]) h6 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 15 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,3,2,2,1,1,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0]) (S:=[2,2,1,1,0,0,2,1,1,0,0]) h6 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h5 : 5 ≤ level α β 2 G
  · have xh : level α β 2 G = 5 := by omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 20 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h5 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 13 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,1,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h5 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 10 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,2,1,1,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,1,1,0,0,0,1,1,0,0,0]) h5 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h4 : 4 ≤ level α β 2 G
  · have xh : level α β 2 G = 4 := by omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 12 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h4 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 7 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,1,0,0,0]) (R:=[4,3,2,1,1,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,1,0,0,0,0]) h4 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r2 : 2 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[2,2,1,1,0,0,0]) (R:=[3,2,2,1,1,0,0,0,0,0,0]) (S:=[1,1,0,0,0,0,1,0,0,0,0]) h4 r2 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h3 : 3 ≤ level α β 2 G
  · have xh : level α β 2 G = 3 := by omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 6 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,0,0,0,0]) (R:=[4,3,2,1,0,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,1,0,0,0,0]) h3 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

theorem cost_7 (hg : Irreducible G) (hd : G.natDegree=7) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    13*effort α β G ≤ 6722+0*toll α β G f+241*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h7 : 7 ≤ level α β 2 G
  · have xh : level α β 2 G = 7 := by omega
    by_cases r7 : 7 ≤ level α β 1 G
    · have hx : 42 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[7,6,5,4,3,2,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[6,5,4,3,2,1,0,5,4,3,2,1,0]) h7 r7 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r6 : 6 ≤ level α β 1 G
    · have hx : 31 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[6,5,4,3,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h7 r6 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 24 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,2,1,1,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,1,1,0,0,3,2,1,1,0,0]) h7 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 21 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,3,2,2,1,1,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,2,2,1,1,0,0,2,2,1,1,0,0]) h7 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h6 : 6 ≤ level α β 2 G
  · have xh : level α β 2 G = 6 := by omega
    by_cases r6 : 6 ≤ level α β 1 G
    · have hx : 30 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[6,5,4,3,2,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h6 r6 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 21 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,1,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h6 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 16 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,2,1,1,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 15 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,3,2,2,1,1,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h5 : 5 ≤ level α β 2 G
  · have xh : level α β 2 G = 5 := by omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 20 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h5 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 13 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,1,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,2,1,0,0,0,0]) h5 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 10 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,2,1,1,0,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,1,1,0,0,0,0,1,1,0,0,0,0]) h5 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h4 : 4 ≤ level α β 2 G
  · have xh : level α β 2 G = 4 := by omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 12 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,0,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,2,1,0,0,0,0]) h4 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 7 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,1,1,0,0,0,0]) (R:=[4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,0,1,0,0,0,0,0]) h4 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

theorem cost_8 (hg : Irreducible G) (hd : G.natDegree=8) (hz : res G G.natDegree≠0)
    (hn : tr G f≠0) (α β : k) :
    1*effort α β G ≤ 578+1*toll α β G f+16*rootMultiplicity α (res G G.natDegree) := by
  have hc := level_cap hg (by omega) α β
  obtain ⟨hs,ht⟩ := level_shape hg.ne_zero α β
  have hp := max_toll (α:=α) (β:=β) (by omega : 0<G.natDegree) hn
  unfold effort
  by_cases h8 : 8 ≤ level α β 2 G
  · have xh : level α β 2 G = 8 := by omega
    by_cases r8 : 8 ≤ level α β 1 G
    · have hx : 56 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[8,7,6,5,4,3,2,1,0]) (R:=[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[7,6,5,4,3,2,1,0,6,5,4,3,2,1,0]) h8 r8 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r7 : 7 ≤ level α β 1 G
    · have hx : 43 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[7,6,5,4,3,2,1,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h8 r7 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r6 : 6 ≤ level α β 1 G
    · have hx : 34 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[6,5,4,3,2,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[5,4,3,2,1,1,0,0,4,3,2,1,1,0,0]) h8 r6 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 29 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,3,2,2,1,1,0]) (R:=[8,7,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 28 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,4,3,3,2,2,1,1,0]) (R:=[7,6,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h7 : 7 ≤ level α β 2 G
  · have xh : level α β 2 G = 7 := by omega
    by_cases r7 : 7 ≤ level α β 1 G
    · have hx : 42 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[7,6,5,4,3,2,1,0,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h7 r7 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r6 : 6 ≤ level α β 1 G
    · have hx : 31 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[6,5,4,3,2,1,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h7 r6 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 24 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,2,1,1,0,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[4,3,2,1,1,0,0,0,3,2,1,1,0,0,0]) h7 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 21 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,3,2,2,1,1,0,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,2,1,1,0,0,0,2,2,1,1,0,0,0]) h7 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h6 : 6 ≤ level α β 2 G
  · have xh : level α β 2 G = 6 := by omega
    by_cases r6 : 6 ≤ level α β 1 G
    · have hx : 30 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[6,5,4,3,2,1,0,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h6 r6 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 21 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h6 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 16 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,2,1,1,0,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 15 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,3,2,2,1,1,0,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h5 : 5 ≤ level α β 2 G
  · have xh : level α β 2 G = 5 := by omega
    by_cases r5 : 5 ≤ level α β 1 G
    · have hx : 20 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[5,4,3,2,1,0,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h5 r5 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 13 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,1,0,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,2,1,0,0,0,0,0]) h5 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    by_cases r3 : 3 ≤ level α β 1 G
    · have hx : 10 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[3,2,2,1,1,0,0,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,1,1,0,0,0,0,0,1,1,0,0,0,0,0]) h5 r3 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  by_cases h4 : 4 ≤ level α β 2 G
  · have xh : level α β 2 G = 4 := by omega
    by_cases r4 : 4 ≤ level α β 1 G
    · have hx : 12 ≤ rootMultiplicity α (res G G.natDegree) :=
        level_row (w:=[4,3,2,1,0,0,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,2,1,0,0,0,0,0]) h4 r4 hd hz
          (by decide +kernel) (by decide +kernel)
      omega
    omega
  omega

end FS16Scalar7109.Discs
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] {n b e z m v i h r d : ℕ}
variable {P Q G E : Biv k} {t : Polynomial k} {α β : k} {f : Polynomial k}
variable {ι : Type} [Fintype ι] {pin msg : ι → k}

theorem constant_effort (hi : Function.Injective pin) (hp : P≠0) (hd : P.natDegree=0) :
    (∑ i,effort (pin i) (msg i) P) ≤ 2795889*P.natDegree + 241*weight P := by
  have hh (i : ι) : effort (pin i) (msg i) P ≤
      241*rootMultiplicity (pin i) P.leadingCoeff := by
    let T := taylor (C (msg i)) P
    have hc : T.coeff T.natDegree=P.leadingCoeff := by rw [coeff_natDegree]; exact leadingCoeff_taylor ..
    have ht : T.coeff T.natDegree≠0 := by rw [hc];exact leadingCoeff_ne_zero.mpr hp
    have h₁ := level_le ht (pin i) 1
    have h₂ := level_le ht (pin i) 2
    rw [hc] at h₁ h₂
    have he : T.natDegree=0 := (natDegree_taylor ..).trans hd
    unfold effort
    omega
  have hz := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [←mul_sum] at hz
  have := total hi (leadingCoeff_ne_zero.mpr hp)
  have := lead_deg hp
  omega

variable (K' : Type) [Field K'] [Algebra (Polynomial k) K'] [IsFractionRing (Polynomial k) K']
  [CharP K' 2130706433]

include K' in
theorem irreducible_effort (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hg : Irreducible G) (hu : G.natDegree≤8)
    (hn : ∀ F : Biv k,F≠0 → 0<F.natDegree → F.natDegree≤8 → Notes pin msg F) :
    (∑ i,effort (pin i) (msg i) G) ≤ 2795889*G.natDegree + 241*weight G := by
  by_cases hz : G.natDegree=0
  · exact constant_effort hi hg.ne_zero hz
  have hd : 0<G.natDegree := by omega
  have hv := disc_ne K' hg hd hu
  obtain ⟨f,hf,ht,hm⟩ := hn G hg.ne_zero hd hu
  have h₁ := toll_sum hi hc hg.ne_zero hd hf ht hm
  have h₂ := (total hi hv).trans (res_high (weight_le.mp le_rfl : top G (weight G)) hd hu
    (degree_le hg.ne_zero))
  have h₃ := degree_le hg.ne_zero
  have cases : G.natDegree=1 ∨ G.natDegree=2 ∨ G.natDegree=3 ∨ G.natDegree=4 ∨
      G.natDegree=5 ∨ G.natDegree=6 ∨ G.natDegree=7 ∨ G.natDegree=8 := by omega
  rcases cases with h|h|h|h|h|h|h|h
  · have he := sum_le_sum (s:=univ) fun i _ => cost_1 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_2 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_3 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_4 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_5 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_6 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_7 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega
  · have he := sum_le_sum (s:=univ) fun i _ => cost_8 hg h hv ht (pin i) (msg i)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
    rw [h] at h₁ h₂ h₃ he ⊢
    norm_num [fee] at h₂
    omega

include K' in
theorem effort_bound (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : P≠0) (hu : P.natDegree≤8)
    (hn : ∀ F : Biv k,F≠0 → 0<F.natDegree → F.natDegree≤8 → Notes pin msg F) :
    (∑ i,effort (pin i) (msg i) P) ≤ 2795889*P.natDegree + 241*weight P := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu' => exact constant_effort hi hp (natDegree_eq_zero_of_isUnit hu')
  | mul P G hP hG ih =>
    rw [natDegree_mul hG.ne_zero hP] at hu ⊢
    have h₁ := irreducible_effort K' hi hc hG (by omega) hn
    have h₂ := ih hP (by omega)
    have h₃ := weight_mul hG.ne_zero hP
    have h₄ : (∑ i,effort (pin i) (msg i) (G*P)) ≤
        (∑ i,effort (pin i) (msg i) G)+(∑ i,effort (pin i) (msg i) P) := by
      rw [←sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have := level_mul hG.ne_zero hP (pin i) (msg i) 1
      have := level_mul hG.ne_zero hP (pin i) (msg i) 2
      unfold effort
      omega
    omega

end FS16Scalar7109.Discs
end
end
