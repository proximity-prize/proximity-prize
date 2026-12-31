import ProximityPrize.SubmissionLower.WideView
import ProximityPrize.SubmissionLower.QuinticSupply
import Mathlib.Algebra.BigOperators.Intervals
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Finset

namespace SecantCost
open Finset

def quad (a b n : ℕ) :=
  n*(6*a*(a+1)+3*b*(2*a+1)*(n-1)+b*b*(n-1)*(2*n-1))

theorem quad_eq (a b n : ℕ) :
    quad a b n = 6*∑ k ∈ range n, (a+b*k)*(a+b*k+1) := by
  induction n with
  | zero => simp [quad,mul_assoc]
  | succ n ih =>
    rw [sum_range_succ,mul_add,← ih]
    cases n with
    | zero => simp [quad,mul_assoc]
    | succ n =>
      unfold quad
      rw [show n+1+1-1=n+1 by omega,show n+1-1=n by omega,
        show 2*(n+1)-1=2*n+1 by omega,show 2*(n+1+1)-1=2*(n+1)+1 by omega]
      ring

theorem sum_min (k v : ℕ) :
    2*(∑ j ∈ range k, min (j+1) v) + (k-v)*((k-v)+1) = k*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,mul_add]
    by_cases hv : k < v
    · rw [min_eq_left (by omega : k+1≤v),show k+1-v=0 by omega]
      rw [show k-v=0 by omega] at ih
      nlinarith
    · rw [min_eq_right (by omega : v≤k+1),show k+1-v=k-v+1 by omega]
      have hm : k-v+v=k := by omega
      nlinarith

def unit (d w j k : ℕ) : ℕ :=
  if j ≤ k ∧ w - 2*k + 4 ≤ d - k then min (3*j) (d - k + 4*(w - 2*k) + 1) else 0

theorem one (d w L k : ℕ) (hl : k≤L) (hd : k≤d) (hw : 2*k≤w)
    (ha : w+4-d ≤ k) :
    3*(k*(k+1)) ≤ 2*(∑ j ∈ range L, unit d w (j+1) k) +
      3*((4*k-(d+4*w+1)/3)*((4*k-(d+4*w+1)/3)+1)) := by
  let v := (d-k+4*(w-2*k)+1)/3
  have h : 3 * (∑ j ∈ range k, min (j+1) v) ≤ ∑ j ∈ range L, unit d w (j+1) k := by
    rw [mul_sum]
    apply le_trans _ (Finset.sum_le_sum_of_subset (range_mono hl))
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    unfold unit v
    rw [if_pos (by omega)]
    omega
  rw [show 4*k-(d+4*w+1)/3=k-v by unfold v; omega]
  have h₁ := sum_min k v
  omega

def lower (d w : ℕ) : ℕ :=
  let a := w+4-d
  let T := (d+4*w+1)/3
  let b := max a (T/4+1)
  let U := min d (w/2)+1
  quad a 1 (U-a) - quad (4*b-T) 4 (U-b)

theorem lower_le (d w L : ℕ) (hl : min d (w/2) ≤ L) :
    lower d w ≤ 4*(∑ k ∈ range (min d (w/2)+1), ∑ j ∈ range L, unit d w (j+1) k) := by
  let a := w+4-d
  let T := (d+4*w+1)/3
  let b := max a (T/4+1)
  let U := min d (w/2)+1
  let g (k : ℕ) := ∑ j ∈ range L, unit d w (j+1) k
  have hq : quad a 1 (U-a) = 6*(∑ k ∈ Ico a U, k*(k+1)) := by
    simp [quad_eq,sum_Ico_eq_sum_range]
  have hb : quad (4*b-T) 4 (U-b) = 6*(∑ k ∈ Ico a U, (4*k-T)*((4*k-T)+1)) := by
    have he : ∑ k ∈ Ico b U, (4*k-T)*((4*k-T)+1) =
        ∑ k ∈ Ico a U, (4*k-T)*((4*k-T)+1) := by
      apply sum_subset
      · intro k hk
        simp only [mem_Ico] at *
        unfold b at *
        omega
      · intro k hk hn
        have h : 4*k-T=0 := by
          simp only [mem_Ico] at hk hn
          unfold b at hn
          omega
        rw [h,zero_mul]
    rw [← he,quad_eq,sum_Ico_eq_sum_range]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [show 4*(b+k)-T = 4*b-T + 4*k by unfold b; omega]
  have hSum : 3*(∑ k ∈ Ico a U, k*(k+1)) ≤ 2*(∑ k ∈ Ico a U, g k)
      + 3*(∑ k ∈ Ico a U, (4*k-T)*((4*k-T)+1)) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    rw [mem_Ico] at hk
    unfold U at hk
    exact one d w L k (by omega) (by omega) (by omega) hk.1
  have ht : ∑ k ∈ Ico a U, g k ≤ ∑ k ∈ range U, g k := by
    apply sum_le_sum_of_subset
    exact fun i hi => mem_range.mpr (mem_Ico.mp hi).2
  change quad a 1 (U-a) - quad (4*b-T) 4 (U-b) ≤ 4*(∑ k ∈ range U, g k)
  rw [hq,hb]
  omega

def retained (d w : ℕ) :=
  lower d w - (quad 0 1 (min d (w/2)+1-2998)+3)/4

def earn (d w j k : ℕ) :=
  if k ≤ 2*j+3000 then unit d w (j+1) k else 0

theorem earn_le (d w L k : ℕ) :
    16 * (∑ j ∈ range L, unit d w (j+1) k) ≤
      16 * (∑ j ∈ range L, earn d w j k) + 6*((k-2998)*(k-2998+1)) := by
  let t := (k-2999)/2
  have hp : (∑ j ∈ range L, unit d w (j+1) k) ≤
      (∑ j ∈ range L, earn d w j k) + 3 * (∑ j ∈ range t, (j+1)) := by
    have hb : (∑ j ∈ range L, if j < t then j+1 else 0) ≤ ∑ j ∈ range t, (j+1) := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset; intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
    apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hb) _)
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    unfold earn
    split
    · omega
    next h =>
      rw [if_pos (show j < t by unfold t; omega)]
      unfold unit
      split <;> omega
  have hs : 2 * (∑ j ∈ range t, (j+1)) = t*(t+1) := by
    have hh := sum_min t t
    rw [show (∑ j ∈ range t, min (j+1) t) = ∑ j ∈ range t, (j+1) from
      by apply sum_congr rfl; intro j hj; exact min_eq_left (mem_range.mp hj)] at hh
    simpa using hh
  by_cases hh : k ≤ 2999
  · have ht : t = 0 := by unfold t;omega
    rw [ht] at hp
    simp only [range_zero,sum_empty,mul_zero,add_zero] at hp
    omega
  have hr : (2*t)*(2*(t+1)) ≤ (k-2998)*(k-2998+1) :=
    Nat.mul_le_mul (by unfold t;omega) (by unfold t;omega)
  rw [show 2*t*(2*(t+1)) = 4*(t*(t+1)) by ring] at hr
  omega

theorem retained_le (d w L : ℕ) (hL : min d (w/2) ≤ L) :
    retained d w ≤ 4*(∑ k ∈ range (min d (w/2)+1), ∑ j ∈ range L, earn d w j k) := by
  let U := min d (w/2)+1
  have ht : 6 * (∑ k ∈ range U, (k-2998)*(k-2998+1)) = quad 0 1 (U-2998) := by
    rw [quad_eq]
    congr 1
    have hf : (∑ k ∈ range U, (k-2998)*(k-2998+1)) = ∑ k ∈ Ico 2998 U, (k-2998)*(k-2998+1) := by
      symm
      apply sum_subset (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
      intro k hk hn
      simp only [mem_range,mem_Ico] at hk hn
      rw [show k-2998 = 0 by omega,zero_mul]
    rw [hf,sum_Ico_eq_sum_range]
    simp
  have hm := sum_le_sum (s:=range U) (fun k _ => earn_le d w L k)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,ht] at hm
  have hl := lower_le d w L hL
  unfold retained
  unfold U at hm
  omega

theorem earnings (q : Tray) (i j : ℕ) :
    halfDiscount q i (j+1) = ∑ k ∈ range (limit q i+1),
      earn (q.depth i) (q.room i) j k * (q.A-q.a*i) * (q.B-q.b*i) := by
  unfold halfDiscount
  have he : pivotCap q i (j+1) = min (limit q i) (2*j+3000) := by simp [pivotCap]
  rw [he]
  let f := fun k => earn (q.depth i) (q.room i) j k * (q.A-q.a*i) * (q.B-q.b*i)
  trans ∑ k ∈ range (min (limit q i) (2*j+3000)+1), f k
  · apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    unfold f earn
    rw [if_pos (by omega)]
    unfold unit cutWeight
    split <;> simp
  apply sum_subset (range_mono (by omega))
  intro k hk hn
  simp only [mem_range] at hk hn
  simp [f,earn,show ¬ k ≤ 2*j+3000 by omega]

theorem lower_discount (q : Tray) (i : ℕ) :
    retained (q.depth i) (q.room i) * (q.A-q.a*i) * (q.B-q.b*i) ≤
      4 * (∑ j ∈ range (limit q 0), halfDiscount q i (j+1)) := by
  have hL : min (q.depth i) (q.room i/2) ≤ limit q 0 := by
    unfold limit Tray.depth Tray.room
    omega
  have h := retained_le (q.depth i) (q.room i) (limit q 0) hL
  simp_rw [earnings,← Finset.sum_mul]
  rw [Finset.sum_comm,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

end SecantCost

namespace SecantCost

def tally (D W A B a b n : ℕ) : ℕ :=
  blocks (fun i => retained (D-5*i) (W-i) * (A-a*i) * (B-b*i)) n

theorem tally_le {D W A B a b ahi bhi n : ℕ} (ha : a ≤ ahi) (hb : b ≤ bhi) (hb₀ : 0 < b) :
    tally D W A B ahi bhi n ≤
      4 * halfSaving ⟨5,1,a,b,A,B,D,W⟩ (min n ((B-1)/b+1)) := by
  let f (i : ℕ) := retained (D-5*i) (W-i) * (A-ahi*i) * (B-bhi*i)
  have he : ∑ i ∈ range (min n ((B-1)/b+1)), f i = ∑ i ∈ range n, f i := by
    apply sum_subset (range_mono (min_le_left _ _))
    intro i hi hno
    simp only [mem_range] at hi hno
    have hlt : B-1 < i*b := (Nat.div_lt_iff_lt_mul hb₀).mp (by omega)
    have := Nat.mul_le_mul_right i hb
    rw [mul_comm i b] at hlt
    simp only [f, show B-bhi*i=0 by omega, mul_zero]
  rw [tally,blocks_eq,← he,halfSaving,mul_sum]
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (lower_discount ⟨5,1,a,b,A,B,D,W⟩ i)
  simp only [f,Tray.depth,Tray.room,one_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right i ha) A))
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right i hb) B)

end SecantCost

end Iris71.Geo.Radial.Quintic
end

section
set_option maxHeartbeats 1350000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {i j k τ t c cut p M m n R₀ d e : ℕ} {μ : ℚ} {q : Tray}


theorem HalfTable.wide {b : ℕ → ℕ → ℚ} (tab : HalfTable q i τ c cut p7000 M R₀ μ b)
    (hc : 0 < c) (hu : 0 < τ) (hw : q.capW < p7000) (t : ℕ) :
    halfWidePricing q i τ t c cut p7000 M R₀ μ b := by
  refine ⟨tab.nonneg,?_⟩
  intro n hn
  let k := min (limit q i) ((n-start i τ t cut)/c)
  let m := fun j => (n-(start i τ t cut+c*j))/τ
  have hk : k ≤ limit q i := min_le_left _ _
  have hh (j : ℕ) (hj : j ≤ k) := pricing_time (q:=q) hc hu hn hj
  have hp (j : ℕ) (hj : j ≤ k) := tab.price j k (m j) hj hk (hh j hj).2.2.1
  have hprice (j : ℕ) (hj : j ≤ k) := (hp j hj).2
  unfold PriceAt at hprice
  choose! u s hs using hprice
  have hkd : k ≤ q.depth i := hk.trans (min_le_left _ _)
  have hkw : 2*k ≤ q.room i := by unfold limit at hk;omega
  let row : halfWideRow q i τ t c (n+1) p7000 M μ :=
    ⟨k,fun j => cut+m j+1,u,s,hkd,hkw,fun j hj => factorial_ne
      (by unfold Tray.room at hkw;omega),fun j hj => (hh j hj).2.2.2,
      fun j hj => (hp j hj).1,fun _ _ => Nat.succ_pos _,fun j hj => (hs j hj).1,
      fun j hj => (hs j hj).2.1,fun j hj => (hs j hj).2.2.1,fun j hj => (hs j hj).2.2.2.1⟩
  refine ⟨row,rfl,?_⟩
  unfold halfWideRow.pay wideCharge residual
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
    (fun j hj _ => course_nn (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  refine (hs j hj').2.2.2.2.trans ?_
  have hn' := tab.nonneg j (hj'.trans hk)
  split
  next h => exact course_le hn' h (hh j hj').1 (hh j hj').2.1
  exact course_nn hn' _ _ _
end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ : Finset K}
variable {d A B τ t c d₀ w₀ cut R₀ I₀ M : ℕ} {μ : ℚ}

def Orthogonal (F : R) (H : Raw) : Prop :=
  ∃ G : Root F, ∃ law : Law F (jetH H) (topH H) (botH H) G,
    letI : Fact (Irreducible (plane F)) := ⟨law.irred⟩
    ∃ L T den num : MvPolynomial (Fin 3) Ω, Data F H G (planeA F) (planeB F) L T den num ∧
      3 ≤ degreeOf 0 den

/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem bound (hor : Orthogonal F H) (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Γ, WOrd (jetWeights τ t c) (point g s z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥) (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, halfWidePricing (tray F A B d₀ w₀) i τ t c cut p7000 M R₀ μ (b i)) (H₀ : ℕ)
    (hsurplus : bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b - (c:ℚ)*halfSaving (tray F A B d₀ w₀) I₀ < ∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) :
    Γ.card < M + 2900*p7000*planeB F := by
  obtain ⟨G,law,Hg⟩ := hor
  letI : Fact (Irreducible (plane F)) := ⟨law.irred⟩
  let ok (z : K) := Smooth F (jetH H) (botH H) (point g s z)
  let good := Γ.filter ok
  let bad := Γ.filter fun z => ¬ok z
  have hbad' := nonsmooth_price hprice hμ hr (show bad ⊆ Γ from filter_subset _ _) l graph
    law light (fun z hz => on₀ z (mem_filter.mp hz).1) (fun z hz => (mem_filter.mp hz).2) hx hy ha ha' hb
  have hbad : bad.card ≤ 2900*p7000*planeB F := by exact_mod_cast hbad'
  have hcount : good.card + bad.card = Γ.card := card_filter_add_card_filter_not ok
  by_contra! hh
  obtain ⟨Δ,hsub,hcard⟩ := exists_subset_card_eq (show M ≤ good.card by omega)
  have hΓ : Δ ⊆ Γ := hsub.trans (filter_subset _ _)
  have hok (z : K) (hz : z ∈ Δ) : Smooth F (jetH H) (botH H) (point g s z) :=
    (mem_filter.mp (hsub hz)).2
  apply hsurplus.not_ge
  obtain ⟨L,T,den,num,gdata,hden⟩ := Hg
  exact halfTotal_orthogonal (Z₅:=point g s) (Y₂:=pair g s) (p:=p7000) law l gdata hx hy hden
    (fun z hz => (hok z hz).1) (fun z hz => (hok z hz).2) hc₀ ht hc (fun z _ => seeds_eq g s z)
    (fun z _ => rfl) (pair_injective g s).injOn (restrict_price hprice hΓ) hμ U hU
    (fun n v hv z hz => hon n v hv z (hΓ hz)) hend b (by rw [hcard];exact hpay) H₀
end Iris71.Geo.Radial.Quintic.Wide
end
end

section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset (hor : Orthogonal F H) (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hi : d₀ < 5*I₀ ∨ w₀ < I₀ ∨ A ≤ planeA F*I₀ ∨ B ≤ planeB F*I₀)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, halfWidePricing (tray F A B d₀ w₀) i τ (2*h) c cut p7000 M R₀ μ (b i))
    (hsurplus : 36 * (bill (tray F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b - (c:ℚ)*halfSaving (tray F A B d₀ w₀) I₀) <
      (income S d₀ w₀ J (A-1) (B-1) h:ℚ)) :
    Γ.card < M + 2900*p7000*planeB F := by
  obtain ⟨nh,U,u⟩ := obtain_mixed (A-1) (B-1) ch agree he hlift fit ht
  have hh := fit.low
  refine bound hor l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
    (bundle g s U₀ A B d₀ w₀ τ (2*h) c) (fun _ => bundle_box F hA hB)
    (fun _ _ hv _ hz => bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
  · apply bin_empty
    simpa only [tray,hx,hy,one_mul,mul_zero,add_zero] using hi
  · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end Iris71.Geo.Radial.Quintic.Wide
end
end


section
namespace Iris71.Geo.Radial.Quintic.Wide
variable {q : Tray} {τ t c cut p I₀ R₀ : ℕ}
lemma surplus {R : ℤ} {b : ℕ → ℕ → ℕ → ℕ}
    (h : 36 * (spending q τ t c cut p I₀ R₀ b:ℤ) <
      6*1024^2*R + 36*6*1024^2*c*halfSaving q I₀) :
    36 * (bill q τ t c cut I₀ R₀ (fun i j m => quoteUnits p (b i j m)) -
      (c:ℚ)*halfSaving q I₀) < (R:ℚ) := by
  have hh : 36 * (spending q τ t c cut p I₀ R₀ b:ℚ) <
      6*1024^2*(R:ℚ) + 36*6*1024^2*c*halfSaving q I₀ := by exact_mod_cast h
  rw [spending_eq] at hh
  linarith only [hh]
end Iris71.Geo.Radial.Quintic.Wide
end

section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {τ₀ c₀ lo hi top fee : ℕ}
structure Receipt (q : Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee : ℕ)
    (b : ℕ → ℕ → ℕ → ℕ) : Prop where
  tag : 0 < q.A
  span : 0 < q.B
  char : q.capW < p7000
  budget : q.A+q.a*(q.capW+q.capW/2) ≤ p7000
  low : lo ≤ q.b
  high : q.b ≤ hi
  active : ∀ i < I₀, q.b*i < q.B
  endBox : q.capD < 5*I₀ ∨ q.capW < I₀ ∨ q.A ≤ q.a*I₀ ∨ q.B ≤ q.b*I₀
  steps : 0 < c₀
  motion : 0 < c
  ceiling : τ*c₀ ≤ τ₀*c
  cost : p7000*M + 2900*p7000*q.b ≤ fee*100000000000000
  cover : ∀ i < I₀, ∀ j ≤ limit q i, ∀ m, halfCovers q lo hi τ₀ c₀ cut p7000 M top i j m
    (if m < R₀ then b i j m else 0)
  surplus : 36 * (spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
    6*1024^2 * income S q.capD q.capW J (q.A-1) (q.B-1) h + 36*6*1024^2*c*halfSaving q I₀

theorem subset_of_receipt (hor : Orthogonal F H) (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c)
    (b : ℕ → ℕ → ℕ → ℕ) (hprice' : μ ≤ rate p7000 top)
    (rc : Receipt (tray F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b) :
    Γ.card < fee*100000000000000 := by
  have hc := rc.motion
  have hτ := hc.trans_le hlift.2.1
  refine lt_of_lt_of_le ?_ rc.cost
  refine count_subset hor l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
    rc.tag rc.span rc.endBox (fun i j m => quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
  intro i hi'
  have tab := halfOfCells rc.low rc.high rc.tag rc.budget (rc.active i hi')
      rc.steps hc rc.ceiling hμ hprice' (b i) (rc.cover i hi')
  exact tab.wide hc hτ rc.char (2*h)
end Iris71.Geo.Radial.Quintic.Wide
end
end

section
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j k u v I₀ : ℕ}

open Atlas71.Physical.Mixed Atlas71.Physical ProximityPrize.Benchmark
variable {h J S τ c fee : ℕ}
theorem halfAudit.wideReceipt (ok : a.halfAudit 0 a.stop v) (hv : v < reject) (fit : a.Within q τ c I₀ fee)
    (hs : 36*(a.totalSix q τ (2*h) c I₀ v:ℤ) <
      6*1024^2*Atlas71.Physical.Mixed.income S q.capD q.capW J (q.A-1) (q.B-1) h + 36*6*1024^2*c*halfSaving q I₀) :
    ∃ b, Wide.Receipt q τ (2*h) c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b := by
  obtain ⟨b,hb,hc⟩ := ok.afford hv fit.matchesTray fit.bound
  refine ⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
    fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_⟩
  have hh : spending q τ (2*h) c a.cut p7000 I₀ a.length b ≤ a.totalSix q τ (2*h) c I₀ v :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end Iris71.Geo.Radial.Quintic.Page
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Wide
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical

structure Book where
  p : Page
  x : Stock
  J : ℕ
  A : ℕ
  al : ℕ
  ah : ℕ
  lo : ℕ
  simple : ℕ
  save : ℕ
  fee : ℕ
  F : ℕ
  tailCount : ℕ
  V : ℕ
  base : ℕ
  rebate : ℕ

namespace Book
def rail (r : Book) (b : ℕ) := min r.p.stop ((r.p.B-1)/b+1)
def panel (r : Book) (a b : ℕ) : Tray := ⟨5,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent (h m : ℕ) := 47275+h-2*m
def breadth (r : Book) (h : ℕ) := 3*(h-r.save)
def full (r : Book) := jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail (r : Book) := r.tailCount*r.A*r.p.B
def margin (r : Book) (h : ℤ) : ℤ :=
  let y : ℤ := r.p.τ+h-r.lo
  let z : ℤ := r.base+3*(h-r.lo)
  6*1024^2*r.x.bank r.J r.A r.p.B h -
    36*(1024^2*(2*h*r.F+y*r.p.cut*r.full+z*r.tail-6*z*r.rebate)+6*y*p7000*r.V)

def highMargin (r : Book) (h : ℤ) : ℤ :=
  let y : ℤ := 47275+h-2*((r.lo:ℤ)-3*r.save)
  let z : ℤ := 3*h
  6*1024^2*r.x.bank r.J r.A r.p.B h -
    36*(1024^2*(2*h*r.F+y*r.p.cut*r.full+z*r.tail-6*z*r.rebate)+6*y*p7000*r.V)

def Ready (r : Book) : Prop :=
  r.x.D=r.p.D ∧ r.x.W=r.p.W ∧ 0<r.A ∧ 0<r.p.B ∧ 0<r.p.lo ∧
  r.p.W < p7000 ∧ r.A+r.ah*(r.p.W+r.p.W/2) ≤ p7000 ∧
  (r.p.D < 5*r.p.stop ∨ r.p.W < r.p.stop ∨ r.p.B ≤ r.p.lo*r.p.stop) ∧
  r.base = 3*(r.lo-r.save) ∧ r.p.τ = 47275+r.lo-2*r.simple ∧
  0 < r.base ∧ r.base ≤ 3*r.p.τ ∧ 2*r.lo ≤ r.base ∧
  p7000*r.p.M+2900*p7000*r.p.hi ≤ r.fee*100000000000000 ∧
  970 ≤ r.lo ∧ r.lo < r.p.top ∧ r.p.top ≤ 5526 ∧ r.simple ≤ r.lo ∧
  Mixed.altitude r.x.S r.p.D r.p.W r.p.top ≤ 6*K1.p ∧
  2*r.J ≤ r.p.W ∧ r.p.W+2*r.J ≤ r.p.D ∧ 2*r.x.S+8*r.J ≤ r.p.W+2*r.p.D ∧
  r.p.D*(131071+r.lo-2*r.lo) ≤ r.x.S*178305+r.p.W ∧
  r.V < Page.reject ∧ 0 < r.margin (max r.lo (1043 : ℕ) : ℕ) ∧ 0 < r.margin r.p.top ∧ (1043 : ℕ) < r.p.top ∧
  (r.save = 0 ∨ (3*r.save ≤ r.lo ∧ 0 < r.highMargin r.lo ∧ 0 < r.highMargin r.p.top))
instance (r : Book) : Decidable r.Ready := by unfold Ready;infer_instance

structure Checked (r : Book) : Prop where
  stock : r.x.Verified
  audit : r.p.halfAudit 0 r.p.stop r.V
  drift : Quintic.drift r.p.D r.p.W r.A r.p.B 5 r.al r.p.lo r.p.stop = r.F
  tails : depthTail r.p.D r.p.W = r.tailCount
  ready : r.Ready
  wide : r.p.c = r.base ∧ r.p.W < r.p.τ
  paid : 4*r.rebate ≤ SecantCost.tally r.p.D r.p.W r.A r.p.B r.ah r.p.hi r.p.stop

variable {r : Book} {a b h m : ℕ}

theorem interpolate (r : Book) (l t h : ℤ) :
    (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t := by
  unfold margin Stock.bank
  ring

theorem profit (ok : r.Checked) (low : r.lo ≤ h) (cut : (1043 : ℕ) ≤ h) (high : h ≤ r.p.top) : 0 < r.margin h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop,_⟩ := ok.ready
  have hl : ((max r.lo (1043 : ℕ) : ℕ):ℤ) ≤ h := by exact_mod_cast (max_le low cut)
  have ht : (h:ℤ) ≤ r.p.top := by exact_mod_cast high
  have hl' : ((max r.lo (1043 : ℕ) : ℕ):ℤ) < r.p.top := by omega
  have hm := interpolate r (max r.lo (1043 : ℕ) : ℕ) r.p.top h
  have hh : 0 < ((r.p.top:ℤ)-((max r.lo (1043 : ℕ) : ℕ):ℤ))*r.margin h := by
    rw [hm]
    rcases lt_or_eq_of_le hl with h'|h'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
        (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem highInterpolate (r : Book) (l t h : ℤ) :
    (t-l)*r.highMargin h=(t-h)*r.highMargin l+(h-l)*r.highMargin t := by
  unfold highMargin Stock.bank
  ring

theorem highProfit (ok : r.Checked) (low : r.lo ≤ h) (save : r.save ≠ 0) (high : h ≤ r.p.top) : 0 < r.highMargin h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,_,_,_,hopt⟩ := ok.ready
  obtain ⟨_,h₀,h₁⟩ := hopt.resolve_left save
  have hl : (r.lo:ℤ) ≤ h := by exact_mod_cast low
  have ht : (h:ℤ) ≤ r.p.top := by exact_mod_cast high
  have hl' : (r.lo:ℤ) < r.p.top := by omega
  have hm := highInterpolate r r.lo r.p.top h
  have hh : 0 < ((r.p.top:ℤ)-(r.lo:ℤ))*r.highMargin h := by
    rw [hm]
    rcases lt_or_eq_of_le hl with h'|h'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
        (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)

theorem drift_le (ok : r.Checked) (ha : r.al ≤ a) (hb : r.p.lo ≤ b) :
    driftSix (r.panel a b) (r.rail b) ≤ r.F := by
  rw [← ok.drift,drift,blocks_eq]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
  unfold driftSix
  apply sum_le_sum
  intro i _
  simp only [boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq (ok : r.Checked) (a b : ℕ) :
    tailSix (r.panel a b) = r.tail := by
  rw [tail,← ok.tails,depthTail,blocks_eq]
  simp only [tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]

end Book
end Iris71.Geo.Radial.Quintic.Wide
end

section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Wide.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

structure Window (r : Book) (a b h m : ℕ) : Prop where
  low : r.lo ≤ h
  cutoff : (1043 : ℕ) ≤ h
  high : h ≤ r.p.top
  simple : r.simple ≤ m
  cap : m ≤ h
  tags : r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem fits (ok : r.Checked) (w : r.Window a b h m) : Mixed.Fits r.x.S r.p.D r.p.W r.J h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩ := ok.ready
  have low := w.low
  have high := w.high
  refine ⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
  · apply le_trans _ hh
    unfold Mixed.altitude
    gcongr
  · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase

theorem height (ok : r.Checked) (w : r.Window a b h m) :
    2*h ≤ r.breadth h ∧ tangent h m ≤ r.p.τ+(h-r.lo) ∧ r.breadth h = r.base+3*(h-r.lo) ∧
    tangent h m*r.base ≤ r.p.τ*r.breadth h := by
  obtain ⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩ := ok.ready
  have low := w.low
  have hn := w.simple
  have hy : tangent h m ≤ r.p.τ+(h-r.lo) := by unfold tangent;omega
  have hz : r.breadth h = r.base+3*(h-r.lo) := by unfold breadth;omega
  refine ⟨by omega,hy,hz,?_⟩
  rw [hz]
  linarith only [Nat.mul_le_mul_right r.base hy,Nat.mul_le_mul_right (h-r.lo) hs]

theorem within (ok : r.Checked) (w : r.Window a b h m) :
    r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee := by
  obtain ⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩ := ok.ready
  obtain ⟨_,ha',hb,hb'⟩ := w.tags
  have hp : 0 < b := hlo.trans_le hb
  have hz := height ok w
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,by rw [ok.wide.1];exact hc,
    (by omega),le_trans (Nat.mul_le_mul_left _ (show r.p.c ≤ r.base from by rw [ok.wide.1])) hz.2.2.2,?_⟩
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
  · intro i hi
    change b*i < r.p.B
    have hu : i ≤ (r.p.B-1)/b := by unfold rail at hi;omega
    rw [mul_comm]
    have := (Nat.le_div_iff_mul_le hp).mp hu
    omega
  · simp only [panel]
    have hh := Nat.mul_le_mul_right r.p.stop hb
    have he : r.p.B-1 < ((r.p.B-1)/b+1)*b :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    rw [mul_comm _ b] at he
    unfold rail
    rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
    · rw [min_eq_left h];omega
    · rw [min_eq_right h];omega
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2900*p7000) hb') (p7000*r.p.M)) hfee

end Iris71.Geo.Radial.Quintic.Wide.Book
end

section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Radial.Quintic.Wide.Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

theorem cash (ok : r.Checked) (w : r.Window a b h m) :
    36*(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V : ℤ) <
      6*1024^2*Mixed.income r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h +
        36*6*1024^2*r.breadth h*halfSaving (r.panel a b) (r.rail b) := by
  obtain ⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := ok.ready
  have hx := profit ok w.low w.cutoff w.high
  have hs := Stock.bank_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
  rw [hd,hw] at hs
  have hy := height ok w
  have low := w.low
  have hh : (r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V : ℤ) ≤
      1024^2*(2*(h:ℤ)*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
        (r.base+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V := by
    have h₁ : (tangent h m:ℤ) ≤ r.p.τ+h-(r.lo:ℤ) := by omega
    have h₂ : (r.breadth h:ℤ) = r.base+3*((h:ℤ)-r.lo) := by omega
    have h₃ := drift_le ok w.tags.1 w.tags.2.2.1
    have h₄ : boxSix (r.panel a b) 0 0 = r.full := by simp [panel,boxSix,full]
    rw [Page.totalSix,h₄,tail_eq ok]
    push_cast
    rw [h₂]
    gcongr
  unfold margin at hx
  dsimp only at hx
  have hb : 0 < b := lt_of_lt_of_le ok.ready.2.2.2.2.1 w.tags.2.2.1
  have hsav : 4*r.rebate ≤ 4*halfSaving (r.panel a b) (r.rail b) :=
    ok.paid.trans (SecantCost.tally_le w.tags.2.1 w.tags.2.2.2 hb)
  have hsav' : (r.rebate:ℤ) ≤ halfSaving (r.panel a b) (r.rail b) := by omega
  have hsav'' := mul_le_mul_of_nonneg_left hsav' (show (0:ℤ) ≤ r.breadth h by omega)
  have h₂ : (r.breadth h:ℤ) = r.base+3*((h:ℤ)-r.lo) := by omega
  rw [h₂] at hsav'' ⊢
  linarith only [hh,hx,hs,hsav'']

theorem highCash (ok : r.Checked) (w : r.Window a b h m) (hm : h < m+3*r.save) :
    36*(r.p.totalSix (r.panel a b) (tangent h m) (2*h) ((3*h)) (r.rail b) r.V : ℤ) <
      6*1024^2*Mixed.income r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h +
        36*6*1024^2*(3*h)*halfSaving (r.panel a b) (r.rail b) := by
  obtain ⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := ok.ready
  have hm' := w.cap
  have hu := w.high
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,top,_⟩ := ok.ready
  have hx := highProfit ok w.low (by omega) w.high
  have hs := Stock.bank_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
  rw [hd,hw] at hs
  have hy := height ok w
  have low := w.low
  have hh : (r.p.totalSix (r.panel a b) (tangent h m) (2*h) ((3*h)) (r.rail b) r.V : ℤ) ≤
      1024^2*(2*(h:ℤ)*r.F+(47275+h-2*((r.lo:ℤ)-3*r.save))*r.p.cut*r.full+
        (3*(h:ℤ))*r.tail)+6*(47275+h-2*((r.lo:ℤ)-3*r.save))*p7000*r.V := by
    have h₁ : (tangent h m:ℤ) ≤ 47275+h-2*((r.lo:ℤ)-3*r.save) := by unfold tangent;omega
    have h₃ := drift_le ok w.tags.1 w.tags.2.2.1
    have h₄ : boxSix (r.panel a b) 0 0 = r.full := by simp [panel,boxSix,full]
    rw [Page.totalSix,h₄,tail_eq ok]
    push_cast
    gcongr
  unfold highMargin at hx
  dsimp only at hx
  have hb : 0 < b := lt_of_lt_of_le ok.ready.2.2.2.2.1 w.tags.2.2.1
  have hsav : 4*r.rebate ≤ 4*halfSaving (r.panel a b) (r.rail b) :=
    ok.paid.trans (SecantCost.tally_le w.tags.2.1 w.tags.2.2.2 hb)
  have hsav' : (r.rebate:ℤ) ≤ halfSaving (r.panel a b) (r.rail b) := by omega
  have hsav'' := mul_le_mul_of_nonneg_left hsav' (show (0:ℤ) ≤ (3*h) by omega)
  linarith only [hh,hx,hs,hsav'']


def coupled (r : Book) (h m : ℕ) := if m+3*r.save ≤ h then r.breadth h else 3*h
theorem normal_le (r : Book) (h m : ℕ) : r.breadth h ≤ r.coupled h m := by
  unfold coupled breadth; split <;> omega
theorem produce (ok : r.Checked) (w : r.Window a b h m) :
    ∃ f, Receipt (r.panel a b) (tangent h m) (2*h) (r.coupled h m) r.x.S r.J h r.p.cut (r.rail b)
      r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩ := ok.ready
  have h₀ := within ok w
  have hb := normal_le r h m
  have hfit : r.p.Within (r.panel a b) (tangent h m) (r.coupled h m) (r.rail b) r.fee :=
    { h₀ with motion := h₀.motion.trans_le hb
              ceiling := h₀.ceiling.trans (Nat.mul_le_mul_left _ hb) }
  apply ok.audit.wideReceipt hv hfit
  unfold coupled
  split
  · exact cash ok w
  next hm => exact highCash ok w (by omega)

end Iris71.Geo.Radial.Quintic.Wide.Book
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog

/-- A row of the price table, on an inclusive range of tags. -/
def Row (l t s k f A B x y : ℕ) : Prop :=
  ∀ a b, A ≤ a → a ≤ B → x ≤ b → b ≤ y →
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=f ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem Row.single {r : Book} (ok : r.Checked) :
    Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi :=
  fun _ _ ha ha' hb hb' => ⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩

variable {l t s k f A B x y : ℕ}

theorem Row.extend (m : ℕ) (u : Row l t s k f A B x m) (v : Row l t s k f A B (m+1) y) :
    Row l t s k f A B x y := by
  intro a b ha ha' hb hb'
  rcases le_or_gt b m with h|h
  · exact u a b ha ha' hb h
  · exact v a b ha ha' h hb'


def Column (l t s k f g A B : ℕ) : Prop :=
  Row l t s k f A B 1 16

def Lane (l t s k : ℕ) (peak : Bool) : Prop :=
  Column l t s k (if peak then 730 else 785) (if peak then 980 else 1050) 1 900 ∧
  Column l t s k (if peak then 770 else 830) (if peak then 980 else 1050) 901 3000 ∧
  Column l t s k (if peak then 830 else 870) (if peak then 980 else 1050) 3001 6000 ∧
  Column l t s k (if peak then 919 else 960) (if peak then 980 else 1050) 6001 11000

theorem Column.find {g : ℕ} (c : Column l t s k f g A B) {a b : ℕ} (ha : A ≤ a) (ha' : a ≤ B)
    (hb : 0 < b) (hb' : b ≤ 16) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=(if 80 < b then g else f) ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
  rw [if_neg (show ¬ 80 < b by omega)]
  exact c a b ha ha' hb hb'

theorem Lane.find {peak : Bool} (u : Lane l t s k peak) {a b : ℕ}
    (ha : 0 < a) (ha' : a ≤ 11000) (hb : 0 < b) (hb' : b ≤ 16) :
    ∃ r : Book, r.Checked ∧ r.lo=l ∧ r.p.top=t ∧ r.simple=s ∧ r.save=k ∧
      r.fee=Quintic.Catalog.charge peak a b ∧ r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi := by
  unfold Quintic.Catalog.charge
  by_cases h : a ≤ 900
  · simp only [if_pos h]
    exact Column.find u.1 ha h hb hb'
  simp only [if_neg h]
  by_cases j : a ≤ 3000
  · simp only [if_pos j]
    exact Column.find u.2.1 (by omega) j hb hb'
  simp only [if_neg j]
  by_cases k' : a ≤ 6000
  · simp only [if_pos k']
    exact Column.find u.2.2.1 (by omega) k' hb hb'
  simp only [if_neg k']
  exact Column.find u.2.2.2 (by omega) ha' hb hb'

end Iris71.Geo.Radial.Quintic.Wide.Catalog
end

section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {book : Book} {m : ℕ}

/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound (hor : Orthogonal F H) (ok : book.Checked) (win : book.Window (planeA F) (planeB F) h m)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h (Book.tangent h m) (book.coupled h m))
    (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hprice' : μ ≤ rate p7000 book.p.top) :
    Γ.card < book.fee*100000000000000 := by
  obtain ⟨b,hb'⟩ := Book.produce ok win
  have hf : tray F book.A book.p.B book.p.D book.p.W = book.panel (planeA F) (planeB F) := by
    simp only [tray,hx,hy,Book.panel]
  rw [← hf] at hb'
  exact subset_of_receipt hor l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
    (Book.fits ok win) ((Book.height ok win).1.trans (Book.normal_le book h m)) b hprice' hb'
end Iris71.Geo.Radial.Quintic.Wide
end
end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h m l t j k : ℕ} {μ : ℚ} {peak : Bool}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem Lane.price (hor : Orthogonal F H) (u : Lane l t j k peak) (cutoff : (1043 : ℕ) ≤ h)
    (hl : l ≤ h) (hu : h ≤ t) (hm : j ≤ m) (hm' : m ≤ h) (hk : 3*k+m ≤ h)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (hb' : planeB F ≤ 16) (on₀ : On g s P Γ)
    (hp : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hw : μ ≤ rate p7000 h) :
    Γ.card < Quintic.Catalog.charge peak (planeA F) (planeB F)*100000000000000 := by
  obtain ⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩ := u.find ha ha' hb hb'
  have win : b.Window (planeA F) (planeB F) h m := ⟨by omega,cutoff,by omega,by omega,hm',ht⟩
  have hi : h ≤ b.p.top := win.high
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩ := hc.ready
  have hh : HasMixedLift g s U₀ h (Book.tangent h m) (b.coupled h m) := by
    unfold Book.coupled Book.tangent Book.breadth
    split <;> apply lif <;> omega
  rw [← h₄]
  apply Book.label_bound hor hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
  apply hw.trans
  have hprice := quoteMono71 hi
  unfold rate
  gcongr


end Iris71.Geo.Radial.Quintic.Wide.Catalog
end
end
