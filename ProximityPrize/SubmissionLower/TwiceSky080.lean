-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky079
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzSlopeTick -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
variable {H J : ℕ}
def width (E H l i : ℕ) := H + 1 + E*(l-i) - E*i
@[ext] structure Tick (E H n : ℕ) where
  j : ℕ
  l : ℕ
  i : ℕ
  z : ℕ
  hj : j < n
  hl : l < n-3*j
  hi : i ≤ l
  hz : z < width E H l i
namespace Tick
def bundle (E H n : ℕ) :
    Tick E H n ≃ ((j : Fin n) × (l : Fin (n-3*j.val)) ×
      (i : Fin (l.val+1)) × Fin (width E H l.val i.val)) where
  toFun t := ⟨⟨t.j,t.hj⟩,⟨t.l,t.hl⟩,⟨t.i,Nat.lt_succ_of_le t.hi⟩,⟨t.z,t.hz⟩⟩
  invFun t := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2,t.1.isLt,t.2.1.isLt,Nat.le_of_lt_succ t.2.2.1.isLt,
    t.2.2.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance finite (E H n : ℕ) : Fintype (Tick E H n) :=
  Fintype.ofEquiv _ (bundle E H n).symm
def jet (t : Tick E H n) := vector t.j t.i (t.l+3*t.j) t.z
theorem injective : Function.Injective (jet (E := E) (H := H) (n := n)) := by
  intro t s he
  have h₁ : t.j = s.j := DFunLike.congr_fun he 0
  have h₂ : t.l+3*t.j = s.l+3*s.j := DFunLike.congr_fun he 2
  exact Tick.ext h₁ (by omega) (DFunLike.congr_fun he 1) (DFunLike.congr_fun he 3)
theorem width_iff {j l i z : ℕ} (hi : i ≤ l) :
    z < width E H l i ↔ z+E*(2*i+3*j) ≤ H+E*(l+3*j) := by
  unfold width
  rw [Nat.mul_sub,two_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  have := Nat.mul_le_mul_left E hi
  omega
theorem mem :
    d ∈ Set.range (jet : Tick E H n → Exp) ↔ fits E H d ∧ d 2 < n := by
  constructor
  · rintro ⟨t,rfl⟩
    simp only [jet,fits,vector₀,vector₁,vector₂,vector₃]
    have hh := t.hl
    exact ⟨⟨Nat.add_le_add_right t.hi _,(width_iff t.hi).mp t.hz⟩,by omega⟩
  · rintro ⟨⟨hi,hz⟩,hl⟩
    refine ⟨⟨d 0,d 2-3*d 0,d 1,d 3,by omega,by omega,by omega,?_⟩,?_⟩
    · rw [width_iff (j := d 0) (by omega), Nat.sub_add_cancel (by omega)]
      exact hz
    · ext i
      fin_cases i <;> simp [jet] <;> omega
end Tick
end Slope
end Pressure
end Quartz71
end
end

/- QuartzSlopeTickCount -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
variable {H J : ℕ}
def size (n : ℕ) := ∑ j ∈ range n, ∑ l ∈ range (n-3*j), (l+1)
theorem sum_width {l : ℕ} (h : E*l ≤ H+1) :
    ∑ i ∈ range (l+1), width E H l i = (l+1)*(H+1) := by
  have he (i : ℕ) (hi : i ∈ range (l+1)) :
      width E H l i + E*i = H + 1 + E*(l-i) := by
    apply Nat.sub_add_cancel
    exact (Nat.mul_le_mul_left E (Nat.le_of_lt_succ (mem_range.mp hi))).trans
      (h.trans (Nat.le_add_right ..))
  have ht := sum_congr (s₁ := range (l+1)) rfl he
  have hm := sum_range_reflect (fun i => E*i) (l+1)
  simp only [Nat.add_sub_cancel] at hm
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,hm] at ht
  exact Nat.add_right_cancel ht
theorem card (h : E*n ≤ H+1) : Fintype.card (Tick E H n) = size n*(H+1) := by
  rw [Fintype.card_congr (Tick.bundle E H n)]
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [size,sum_mul,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun l _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => width E H l.val i)]
  exact sum_width ((Nat.mul_le_mul_left E (l.isLt.le.trans (Nat.sub_le ..))).trans h)
open Module
def shade (E H n : ℕ) : Submodule L Panel :=
  restrictSupport L (Set.range (Tick.jet : Tick E H n → Exp))
def shadeBasis (E H n : ℕ) : Basis (Tick E H n) L (shade E H n) :=
  (basisRestrictSupport L (Set.range (Tick.jet : Tick E H n → Exp))).reindex
    (Equiv.ofInjective _ Tick.injective).symm
instance (E H n : ℕ) : Module.Finite L (shade E H n) := .of_basis (shadeBasis E H n)
theorem shade_rank (hh : E*n ≤ H+1) : finrank L (shade E H n) = size n*(H+1) :=
  (finrank_eq_card_basis (shadeBasis E H n)).trans (card hh)
theorem mem_shade (h : P ∈ shade E H n) (hd : d ∈ P.support) : fits E H d ∧ d 2 < n := by
  rw [shade,mem_restrictSupport_iff] at h
  exact Tick.mem.mp (h hd)
theorem shade_shape (Q : shade E H n) : Shape E H Q.val :=
  fun _ hd => (mem_shade Q.property hd).1
theorem shade_zero (Q : shade E H n) (h : xVar^n ∣ Q.val) : Q = 0 := by
  apply Subtype.ext
  change Q.val = 0
  by_contra hn
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  exact (mem_shade Q.property hd).2.not_ge (divide_iff.mp h d hd)
def test (E H n : ℕ) : Panel →ₗ[L] (Tick E H n → L) :=
  LinearMap.pi (fun i => MvPolynomial.lcoeff L (Tick.jet i))
theorem test_zero (h : Shape E H P) (hz : test E H n P = 0) : xVar^n ∣ P := by
  refine divide_iff.mpr fun d hd => le_of_not_gt fun h' => ?_
  obtain ⟨i,rfl⟩ := Tick.mem.mpr ⟨h d hd,h'⟩
  exact mem_support_iff.mp hd (congrFun hz i)
end Slope
end Pressure
end Quartz71
end
end

/- QuartzSlopeReport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
variable {H J : ℕ}
open Module
abbrev reserve (B w S E : ℕ) := S+B+w*E
abbrev Pad (B w S E n : ℕ) := shade E (reserve B w S E - 2*E) (n-3)
def board (P : Panel) (D : Frame) (B w S h E n : ℕ) :
    (box B w S h × Pad B w S E n) →ₗ[L] (Tick E (reserve B w S E) n → L) :=
  (test E (reserve B w S E) n).comp (LinearMap.coprod
    ((project D P w).comp (box B w S h).subtype)
    ((LinearMap.mulLeft L (project D P 1 P)).comp
      (shade E (reserve B w S E - 2*E) (n-3)).subtype))
def Active (P : Panel) (A D : Frame) (n : ℕ) :=
  n ≠ 0 → Branch P A D ∧ grad (D.shift P) ≠ 0
theorem board_zero (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (hs : (n+2)*E ≤ S)
    {R : Pad B w S E n} {U : box B w S h}
    (hz : board P D B w S h E n (U,R) = 0) :
    xVar^n ∣ project D P w U.val + project D P 1 P * R.val := by
  have hm : 2*E + (reserve B w S E - 2*E) = reserve B w S E := by
    unfold reserve
    rw [add_mul] at hs
    omega
  have ht := (law_shape hu hv he D).mul (shade_shape R)
  rw [hm] at ht
  exact test_zero ((report_shape hu he D U.property).add ht) hz
theorem inject (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (hs : (n+2)*E ≤ S)
    (ha : Active P A D n)
    (R : Pad B w S E n) (hz : board P D B w S h E n (0,R) = 0) : R = 0 := by
  have hd := board_zero hu hv he hs hz
  rw [Submodule.coe_zero,map_zero,zero_add] at hd
  apply shade_zero
  by_cases hn : n = 0
  · subst n; change xVar^0 ∣ R.val; rw [pow_zero]; exact one_dvd _
  obtain ⟨j,hj⟩ := ha hn
  exact free j hv hj (bias (D.shift P)) hd
abbrev Report (P : Panel) (D : Frame) (B w S h E n : ℕ) :=
  Discount.Space (board P D B w S h E n)
def cost (B w S E n : ℕ) :=
  size n*(reserve B w S E+1) - size (n-3)*(reserve B w S E - 2*E+1)
theorem rank (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (hs : (n+2)*E ≤ S)
    (ha : Active P A D n) (B w h : ℕ) :
    finrank L (Report P D B w S h E n) = cost B w S E n := by
  have hh := Discount.rank _ (inject (h := h) (B := B) (w := w) hu hv he hs ha)
  have h₀ : E*n ≤ reserve B w S E+1 := by
    unfold reserve
    rw [add_mul,mul_comm n E] at hs
    omega
  have h₁ : E*(n-3) ≤ reserve B w S E-2*E+1 := by
    unfold reserve
    rw [add_mul,mul_comm n E] at hs
    rw [Nat.mul_sub]
    omega
  rw [finrank_pi L,card h₀,shade_rank h₁] at hh
  exact Nat.eq_sub_of_add_eq hh
theorem report_contact (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (hs : (n+2)*E ≤ S)
    (ha : Active P A D n) {U : box B w S h}
    (hz : Discount.outer (board P D B w S h E n) U = 0)
    (hp : sample f z P = 0) (hd : D.hit f z) (hk : (key (D.shift P)).eval z ≠ 0) :
    (Polynomial.X - Polynomial.C D.α)^n ∣ sample f z U.val := by
  by_cases hn : n = 0
  · rw [hn,pow_zero]; exact one_dvd _
  obtain ⟨R,hR⟩ := Discount.lift hz
  have ht := board_zero hu hv he hs hR
  have hw : degreeOf 1 U.val ≤ w := degreeOf_le_iff.mpr fun d hd => (mem_box.mp U.property d hd).2.1
  apply contact (ha hn).1 hw hv hp hd hk (-R.val)
  rw [mul_neg,sub_neg_eq_add]
  exact ht
end Slope
end Pressure
end Quartz71
end
end

/- QuartzSlopeGroup -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {f : K → Polynomial L} {Γ : Finset K}
namespace Cards
variable (R : Cards P A q)
def order (d : Plan) (i : I) :=
  if R.tags i = .once ∧ Slope.grad ((R.alt i).shift P) ≠ 0 then d.b₁ else 0
def slopeFee (d : Plan) (S E : ℕ) (t : Tag) :=
  if t = .once then Slope.cost d.B d.w S E d.b₁ else 0
abbrev Slopes (d : Plan) (S h E : ℕ) :=
  (i : I) → Slope.Report P (R.alt i) d.B d.w S h E (R.order d i)
instance (d : Plan) (S h E : ℕ) : Module.Finite L (R.Slopes d S h E) := by
  unfold Slopes
  infer_instance
def slopeGate (d : Plan) (S h E : ℕ) :
    box d.B d.w S h →ₗ[L] R.Slopes d S h E :=
  LinearMap.pi fun i => Discount.outer (Slope.board P (R.alt i) d.B d.w S h E (R.order d i))
theorem live (d : Plan) (i : I) : Slope.Active P (A i) (R.alt i) (R.order d i) := by
  intro hn
  rw [order] at hn
  split at hn
  · rename_i h
    exact ⟨(R i).branch (Or.inl h.1),h.2⟩
  · contradiction
theorem room (hs : (d.b₁+2)*E ≤ S) (i : I) : (R.order d i+2)*E ≤ S := by
  refine le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ _)) hs
  unfold order
  split <;> omega
theorem rank (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (hs : (d.b₁+2)*E ≤ S) (h : ℕ) :
    finrank L (R.Slopes d S h E) ≤ ∑ i, slopeFee d S E (R.tags i) := by
  let _ : ∀ i : I, Module.Free L (Slope.Report P (R.alt i) d.B d.w S h E (R.order d i)) :=
    fun _ => inferInstance
  unfold Slopes
  rw [finrank_pi_fintype]
  refine sum_le_sum fun i _ => ?_
  rw [Slope.rank hu hv he (R.room hs i) (R.live d i)]
  unfold order slopeFee
  split
  · rename_i h
    rw [ite_eq_left h.1]
  · simp only [Slope.cost,Slope.size,range_zero,sum_empty,zero_mul,zero_tsub,zero_le]
def inclined (d : Plan) (P' : Panel) (f : K → Polynomial L) (Γ : Finset K) :=
  ∀ y ∈ Γ, ∀ i, (R i).tag = .once → (R.alt i).hit (f y) (label y) →
    (Slope.key ((R.alt i).shift P)).eval (label y) ≠ 0 →
    (Polynomial.X-Polynomial.C (A i).α)^d.b₁ ∣ sample (f y) (label y) P'
theorem incline (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (hs : (d.b₁+2)*E ≤ S)
    (hp : Solves f Γ P) {U : box d.B d.w S h}
    (hz : R.slopeGate d S h E U = 0) : R.inclined d U.val f Γ := by
  intro y hy i ho hh hk
  have hg := Slope.key_live ((R i).branch (Or.inl ho)) (hp y hy) hh hk
  have hn : Slope.grad ((R.alt i).shift P) ≠ 0 :=
    fun e => hg (by rw [show (R i).D = R.alt i from rfl,e,Polynomial.eval_zero])
  have hx := Slope.report_contact hu hv he (R.room hs i) (R.live d i) (U := U)
    (congrFun hz i) (hp y hy) hh hk
  have hi : (R.alt i).α = (A i).α := (R i).same
  rwa [hi,order,ite_eq_left (And.intro (show R.tags i = .once from ho) hn)] at hx
end Cards
end Deck
end Pressure
end Quartz71
end
end

/- QuartzSlopePlan -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {f : K → Polynomial L} {Γ : Finset K}
variable {m : Bool}
namespace Adjust
def charge (m : Bool) (t : Tag) :=
  if m = true ∧ (t.simple ∨ t.moving) then 4 else t.credit
def gain (m : Bool) (d : Plan) (t : Tag) := d.bonus t + d.k*charge m t
def need (m : Bool) (d : Plan) (t : Tag) := d.m + gain m d t - d.k*t.main
def limit (m : Bool) (d : Plan) :=
  max (max (gain m d .once) (gain m d .twice))
    (max (gain m d .mobile) (max (gain m d .forced) (gain m d .five)))
def backup (d : Plan) (t : Tag) := if t = .twice then d.b₂ else 0
def primary (m : Bool) (d : Plan) (t : I → Tag) : Scheme :=
  ⟨d.B,d.w,fun i => need m d (t i)⟩
def secondary (d : Plan) (t : I → Tag) : Scheme :=
  ⟨d.B,d.w,fun i => backup d (t i)⟩
theorem under (m : Bool) (d : Plan) {t : Tag} (h : 4 ≤ t.main) :
    gain m d t ≤ limit m d := by
  unfold limit
  cases t <;> first | contradiction | simp [Tag.main] at h | omega
  all_goals omega
variable {A : Frame} {n : ℕ} (e : Entry P A n) (u : Polynomial L) (z : L)
def mark (e : Entry P A n) :=
  Entry.fixedMark P A * if e.tag = .once then Slope.key (e.D.shift P) else 1
def loss := ¬ A.hit u z ∧ 4 ≤ n ∧ (mark e).eval z = 0
theorem held (hh : ¬loss e u z) : ¬ e.stationary u z := by
  intro hs
  apply hh
  refine ⟨hs.1,e.order_ge (Or.imp_right Or.inl hs.2.1),?_⟩
  rw [mark,Polynomial.eval_mul,hs.2.2,zero_mul]
theorem unmarked (hm : ¬ A.hit u z) (hh : ¬loss e u z)
    (hs : e.tag.simple ∨ e.tag.moving) : (line (A.move P)).eval z ≠ 0 := by
  have hn : line (A.move P) ≠ 0 :=
    hs.elim (fun g => (e.branch g).active) (fun g => (e.mobile g).line_ne)
  have hc := e.order_ge (Or.imp_right Or.inr hs)
  intro he
  apply hh
  refine ⟨hm,hc,?_⟩
  rw [mark,Entry.fixedMark,ite_eq_right hn,Polynomial.eval_mul,he,zero_mul]
theorem live (hm : ¬ A.hit u z) (hh : ¬loss e u z) (hs : e.tag = .once) :
    (Slope.key (e.D.shift P)).eval z ≠ 0 := by
  intro he
  apply hh
  refine ⟨hm,e.order_ge (Or.inl (Or.inl hs)),?_⟩
  rw [mark,ite_eq_left hs,Polynomial.eval_mul,he,mul_zero]
def loan (m : Bool) := if A.hit u z then n else if loss e u z then 0 else charge m e.tag
def value (m : Bool) (d : Plan) := if A.hit u z then need m d e.tag else
    if loss e u z ∨ e.variableMiss d.bM u z then 0 else d.bonus e.tag
theorem local_credit (m : Bool) (d : Plan) :
    (if A.hit u z then d.m else 0) + gain m d e.tag ≤
    value e u z m d + d.k*loan e u z m +
      (if loss e u z then limit m d else 0) +
      (if e.variableMiss d.bM u z then d.bM else 0) := by
  by_cases hh : A.hit u z
  · rw [ite_eq_left hh,value,ite_eq_left hh,loan,ite_eq_left hh,need,e.main]
    omega
  rw [ite_eq_right hh,value,ite_eq_right hh,loan,ite_eq_right hh,zero_add]
  by_cases hx : loss e u z
  · simp only [ite_eq_left hx]
    have hp := under m d (t := e.tag) (by rw [e.main]; exact hx.2.1)
    omega
  simp only [ite_eq_right hx,add_zero]
  by_cases hy : e.variableMiss d.bM u z
  · rw [ite_eq_left hy]
    have hb : e.tag = .mobile := hy.2.1
    rw [gain,hb,Plan.bonus]
    omega
  · rw [ite_eq_right hy,ite_eq_right (not_or.mpr ⟨hx,hy⟩),gain]
    omega
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzSlopeDebit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {f : K → Polynomial L} {Γ : Finset K}
variable {m : Bool}
namespace Adjust
variable (R : Cards P A q)
theorem marked {D : Frame} {n : ℕ} (e : Entry P D n)
    (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : xVar^n ∣ D.shift P) (hn : 4 ≤ n) :
    mark e ≠ 0 ∧ (mark e).natDegree ≤ 2*E := by
  have hr := Flank.ready hi hu hv ((pow_dvd_pow _ hn).trans hh)
  have hm := (D.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
  have hj := Entry.fixedMark_ne hr
  have hd := Entry.fixedMark_bound hm
  rw [mark,two_mul]
  split
  · rename_i ht
    have hs := e.sharp
    rw [ht,Tag.second] at hs
    exact ⟨mul_ne_zero hj (Slope.key_ne (e.branch (Or.inl ht)) hs),
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd ((Slope.key_degree _).trans
        (Slope.seed_shift e.D hu he)))⟩
  rw [mul_one]
  exact ⟨hj,hd.trans (Nat.le_add_right ..)⟩
def faults (f : Polynomial L) (z : L) := (univ.filter fun i => loss (R i) f z).card
theorem debit (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q) (f : K → Polynomial L)
    (Γ : Finset K) (μ : ℕ) :
    (μ+1)*(Γ.filter fun y => μ < faults R (f y) (label y)).card ≤ 2*cnt q 4 * E := by
  have hc : Cards.count R.tags (fun t => 4 ≤ t.main) = cnt q 4 := by
    simp only [Cards.count,Cards.tags,Entry.main,cnt]
  rw [← hc,mul_comm 2,mul_assoc]
  refine R.debit (fun y i => loss (R i) (f y) (label y)) ?_
  intro i
  simp only [Cards.tags,Entry.main]
  split
  · rename_i hn
    obtain ⟨hm,hd⟩ := marked (R i) hi hu hv he (hh.vanish i) hn
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hm label.injective.injOn
      (fun _ h => (mem_filter.mp h).2.2.2)).trans hd
  · rename_i hn
    have hz : (Γ.filter fun y => loss (R i) (f y) (label y)) = ∅ :=
      eq_empty_of_forall_notMem (fun _ h => hn (mem_filter.mp h).2.2.1)
    rw [hz,card_empty]
def total (m : Bool) (d : Plan) := ∑ i, gain m d (R.tags i)
def Loan (m : Bool) (f : Polynomial L) (z : L) := (∑ i, loan (R i) f z m) ≤ ht P
theorem credit {f : Polynomial L} {z : L} (ha : target ≤ score A f z)
    (hl : Loan R m f z) (hs : faults R f z ≤ μ) (hm : R.movingLoss d f z ≤ ν) :
    d.m*target + total R m d ≤ (∑ i, value (R i) f z m d) +
      d.k*ht P + limit m d*μ + d.bM*ν := by
  have ht := sum_le_sum (s := univ) fun i _ => local_credit (R i) f z m d
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at ht
  have hc := Nat.mul_le_mul_left d.m ha
  have hd := Nat.mul_le_mul_left d.k hl
  have hf := Nat.mul_le_mul_left (limit m d) hs
  have hg := Nat.mul_le_mul_left d.bM hm
  unfold score at hc
  unfold faults at hf
  unfold Cards.movingLoss Cards.drift at hg
  unfold total Cards.tags
  rw [Nat.mul_comm d.m (Finset.card _)] at hc
  rw [Nat.mul_comm (limit m d) (Finset.card _)] at hf
  rw [Nat.mul_comm d.bM (Finset.card _)] at hg
  exact (Nat.add_le_add_right hc _).trans (ht.trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hd _) hf) hg))
theorem basic {u : Polynomial L} {z : L} (hh : Exact A P q) (hp : sample u z P = 0)
    (hl : Projection.Loan A P u z) : Loan R false u z := by
  apply hl
  intro i
  dsimp only [loan]
  split
  · exact ⟨A i,rfl,by assumption,hh.vanish i⟩
  split
  · exact Projection.Allowed.zero _ _ _ _
  · have he : charge false (R i).tag = (R i).tag.credit := by simp [charge]
    rw [he]
    exact (R i).alt_credit hp (by assumption) (held _ _ _ (by assumption))
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzSlopeAdvance -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
open Deck.Adjust
theorem extra_loan {J : Companion C₀.P} (hJ : Split C₀.P J.Q) (he : Exceptional C₀ R)
    (hy : y ∈ C₀.Γ) (hn : sample (raw C₀.f y) (label y) J.Q ≠ 0) :
    Adjust.Loan R true (raw C₀.f y) (label y) := by
  have hp := C₀.solves _ hy
  refine (degree_floor C₀.grid.injective (C₀.grid.degree y hy) hn _ ?_).trans J.height
  intro i
  dsimp only [loan]
  have hx := C₀.exact_order.vanish i
  split
  · exact (frame r B V F w i).contact_at (by assumption) (J.contact _ _ hx)
  · rename_i hf
    split
    · rw [pow_zero]; exact one_dvd _
    · rename_i hh
      by_cases hb : (R i).tag.simple ∨ (R i).tag.moving
      · rw [charge,ite_eq_left (And.intro rfl hb)]
        have h₄ := (R i).order_ge (Or.imp_right Or.inr hb)
        exact C₀.sweep R hJ he i ((pow_dvd_pow _ h₄).trans hx) hp (unmarked _ _ _ hf hh hb)
      have hc : charge true (R i).tag = 0 := by
        rw [charge,ite_eq_right (by simp [hb])]
        cases hi : (R i).tag <;> simp [hi,Tag.simple,Tag.moving,Tag.credit] at hb ⊢
      rw [hc,pow_zero]
      exact one_dvd _
theorem favorable (hs : 1000000000 ≤ degreeOf 3 C₀.P)
    {m : Bool} (he : m = true → Exceptional C₀ R) :
    ∃ Δ ⊆ C₀.Γ, C₀.Γ.card ≤ Δ.card + 109*E ∧
      ∀ z ∈ Δ, Adjust.Loan R m (raw C₀.f z) (label z) := by
  obtain ⟨U⟩ := C₀.witness hs
  let Δ := C₀.Γ.filter (fun y => ¬sample (raw C₀.f y) (label y) U.J.Q = 0)
  have hΔ : Δ ⊆ C₀.Γ := filter_subset ..
  refine ⟨Δ,hΔ,?_,?_⟩
  · have hc : (C₀.Exc U.J).card + Δ.card = C₀.Γ.card := card_filter_add_card_filter_not _
    have := C₀.exc_budget U.J
    omega
  · intro z hz
    have hn := (mem_filter.mp hz).2
    cases m
    · exact basic R C₀.exact_order (C₀.solves _ (hΔ hz)) (U.J.loan C₀.grid (hΔ hz) hn)
    · exact C₀.extra_loan R U.split (he rfl) (hΔ hz) hn
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSlopeContact -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {f : K → Polynomial L} {Γ : Finset K}
variable {m : Bool}
namespace Adjust
variable (R : Cards P A q)
theorem contact (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q) {y : K} (hy : y ∈ Γ) (hp : sample (f y) (label y) P = 0)
    (ht : trained₄ A q (primary m d R.tags) P Q)
    (ht' : trained₄ R.alt R.second (secondary d R.tags) P Q)
    (hm : Pulse.trained P Q A f Γ (R.mobile d)) (hl : R.inclined d Q f Γ) (i : I) :
    (Polynomial.X-Polynomial.C (A i).α)^(value (R i) (f y) (label y) m d) ∣ sample (f y) (label y) Q := by
  let e := R i
  rw [value]
  split
  · exact Cards.trained_at ht hp i (by assumption)
  · rename_i hmiss
    split
    · rw [pow_zero]; exact one_dvd _
    · rename_i hn
      obtain ⟨hk,hy'⟩ := not_or.mp hn
      have hx := held _ _ _ hk
      by_cases hs : e.tag.simple
      · have hh := e.at_branch hp hs hmiss hx
        rcases hs with h₁|h₂
        · rw [show (R i).tag = .once from h₁,Plan.bonus]
          exact hl y hy i h₁ hh (live _ _ _ hmiss hk h₁)
        · have hd := Cards.trained_at ht' hp i hh
          have ha : (R.alt i).α = (A i).α := e.same
          have hb : (secondary d R.tags).need i = d.bonus (R i).tag := by
            simp only [secondary,backup,Cards.tags,show (R i).tag = .twice from h₂,
              ite_true,Plan.bonus]
          rwa [ha,hb] at hd
      by_cases hm' : e.tag.moving
      · have hz : (Pulse.Site.mark ((A i).move P) (R.mobile d i)).eval (label y) ≠ 0 := by
          have hd : R.mobile d i = d.bM := ite_eq_left hm'
          rw [hd]
          exact fun hh => hy' ⟨hmiss,hm',hh⟩
        have hh := hm y hy i hmiss hz
        have hb : R.mobile d i = d.bonus (R i).tag := by
          unfold Cards.mobile Cards.tags Plan.pulse
          change (if e.tag.moving then d.bM else 0) = d.bonus e.tag
          rw [ite_eq_left hm',show e.tag = .mobile from hm']
          rfl
        rwa [hb] at hh
      have hf : ¬ e.tag.high := by
        intro he
        have hr := e.ready_here hi hu hv (hh.vanish i) (.inr (.inl he))
        exact hx ⟨hmiss,.inr he,e.forced_miss hp he hr hmiss⟩
      rw [d.ordinary _ hs hm' hf,pow_zero]
      exact one_dvd _
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzSlopeTrain -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {f : K → Polynomial L} {Γ : Finset K}
variable {m : Bool}
namespace Adjust
def fit (R : Cards P A q) (m : Bool) (d : Plan) (S h a u E : ℕ) :=
  Discount.combined P (primary m d R.tags) (fun i => backup d (R.tags i)) q R.second S h a u
    (Pulse.prices (R.mobile d) d.B d.w S E + ∑ i, Cards.slopeFee d S E (R.tags i))
theorem train {a : ℕ} {f : K → Polynomial L} (R : Cards P A q)
    {J : Switch} (hJ : Layout J a)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q) (hz : Solves f Γ P) (he : degreeOf 3 P + 4 ≤ E)
    (hs : (d.b₁+2)*E ≤ S)
    (hb : Bounds (primary m d R.tags) P u S h) (hc : fit R m d S h a u E) :
    ∃ Q ∈ box d.B d.w S h, ¬P ∣ Q ∧ trained₄ A q (primary m d R.tags) P Q ∧
      trained₄ R.alt R.second (secondary d R.tags) P Q ∧ residue J P Q d.B u ∧
      Pulse.trained P Q A f Γ (R.mobile d) ∧ R.inclined d Q f Γ := by
  have H := R.sites d hi hu.le hv he hh hz
  have hh' : finrank L (Pulse.Reports H d.B d.w S × R.Slopes d S h E) ≤
      Pulse.prices (R.mobile d) d.B d.w S E + ∑ i, Cards.slopeFee d S E (R.tags i) := by
    rw [finrank_prod]
    exact Nat.add_le_add (Pulse.rank H d.B d.w S) (R.rank hu.le hv.le he hs h)
  obtain ⟨Q,hn,ht,ht',hr,hq⟩ := @Discount.train
    (Pulse.Reports H d.B d.w S × R.Slopes d S h E) inferInstance inferInstance
    P (primary m d R.tags) A R.alt q R.second J a u S h
    (Pulse.prices (R.mobile d) d.B d.w S E + ∑ i, Cards.slopeFee d S E (R.tags i)) (fun i => backup d (R.tags i))
    hJ hi hu hv hh R.exact hb inferInstance ((Pulse.gate H d.B d.w S h).prod (R.slopeGate d S h E)) hh' hc
  exact ⟨Q,Q.property,hn,ht,ht',hr,Pulse.gate_zero H (Q := Q) (congrArg Prod.fst hq),
    R.incline hu.le hv.le he hs hz (U := Q) (congrArg Prod.snd hq)⟩
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzSlopeReach -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
theorem zero (R : Cards P (frame r B V F w) q)
    (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hg : GridData (frame r B V F w) (raw f) Γ)
    (hΓ : Γ ⊆ t) (hy : z ∈ Γ) (hi : Irreducible P) (hu : jdeg P = 4)
    (hv : degreeOf 1 P = 1) (hp : Exact (frame r B V F w) P q)
    (he : sample (raw f z) (label z) P = 0) (hq : jdeg Q ≤ d.B)
    (ht : trained₄ (frame r B V F w) q (primary m d R.tags) P Q)
    (ht' : trained₄ R.alt R.second (secondary d R.tags) P Q)
    (hr : residue (bank B V F w) P Q d.B u)
    (hm : Pulse.trained P Q (frame r B V F w) (raw f) Γ (R.mobile d))
    (hi' : R.inclined d Q (raw f) Γ)
    (hl : Loan R m (raw f z) (label z))
    (hs : faults R (raw f z) (label z) ≤ μ)
    (hd : R.movingLoss d (raw f z) (label z) ≤ ν)
    (hx : Pressure.ht Q + d.k*Pressure.ht P + limit m d*μ + d.bM*ν < d.m*target + total R m d + u*a) :
    sample (raw f z) (label z) Q = 0 := by
  by_contra hn
  have hz := hΓ hy
  have h₀ := residue_dvd hr (bank_transfer hh ho).toBase (bank_fit hh ho hz)
    (bank_coprime hh hz _) hu hq he
  rw [bank_value hh] at h₀
  have h₁ := floor_degree hg.injective (ho.degree hh hz) hn h₀ (lift_clean (hh.safe z hz))
    _ (contact R hi hu.le hv hp hy he ht ht' hm hi')
  rw [lift_degree,hh.height z hz] at h₁
  have h₂ := credit R (hg.hits z hy) hl hs hd
  omega
theorem reach (R : Cards P (frame r B V F w) q)
    (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hp : Exact (frame r B V F w) P q) (hz : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hb : Bounds (primary m d R.tags) P u S h)
    (hs' : (d.b₁+2)*E ≤ S)
    (hl : ∀ z ∈ Γ, Loan R m (raw f z) (label z))
    (hs : ∀ z ∈ Γ, faults R (raw f z) (label z) ≤ μ)
    (hd : ∀ z ∈ Γ, R.movingLoss d (raw f z) (label z) ≤ ν)
    (hx : h + d.k*ht P + limit m d*μ + d.bM*ν ≤ d.m*target + total R m d + u*a)
    (hc : fit R m d S h a u E) :
    let n := d.B+3*d.w
    let c := S+d.w*E+n
    10000*Γ.card ≤ 10000*n + 10000*c + 89000*(n-1)*c := by
  obtain ⟨Q,hQ,hnd,ht,ht',hr,hm,hi'⟩ := train R (layout hh ho) hi hu hv hp hz he hs' hb hc
  have hn : Q ≠ 0 := fun hz => hnd (hz ▸ dvd_zero _)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := box_caps hQ hn
  have he' := (cancel_seed P h₁).trans
    (Nat.add_le_add h₂.le (Nat.mul_le_mul_left _ (show degreeOf 3 P ≤ E by omega)))
  have hmin : 2 ≤ d.B+3*d.w := by have : 4 ≤ d.B := hb.regular.1; omega
  refine hg.values (Subset.refl _) (cancel_ne hi hv h₁ hnd) (cancel_low hv.le _ _)
    (cancel_degree₄ hu.le h₀ h₁) he' hmin hb.size ?_
  intro z hy
  exact cancel_zero h₁ (hz z hy)
    (zero R hh ho hg hΓ hy hi hu hv hp (hz z hy) h₀ ht ht' hr hm hi' (hl z hy)
      (hs z hy) (hd z hy) (by omega))
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzSlopePrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
def outside (d : Plan) (t : I → Tag) (q : I → ℕ) (μ ν : ℕ) :=
  (2*cnt q 4 + μ)/(μ+1) + (Cards.count t Tag.moving*(d.bM+4)+ν)/(ν+1)
theorem filter_reach (R : Cards P (frame r B V F w) q)
    (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hp : Exact (frame r B V F w) P q) (hz : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hmin : 1000000000 ≤ degreeOf 3 P)
    (hb : Bounds (primary m d R.tags) P u (s*(degreeOf 3 P+4)) h)
    (hs' : d.b₁+2 ≤ s)
    (hl : ∀ z ∈ Γ, Loan R m (raw f z) (label z))
    (hx : h + d.k*ht P + limit m d*μ + d.bM*ν ≤ d.m*target + total R m d + u*a)
    (hc : fit R m d (s*(degreeOf 3 P+4)) h a u (degreeOf 3 P+4))
    (hd : d.bM ≤ 128)
    (hp' : (10000+89000*(d.B+3*d.w-1))*(s+d.w) + 10000*(outside d R.tags q μ ν+1)
      ≤ 10000*342363) : Γ.card ≤ 342363*E := by
  let Ω := Γ.filter fun z => ¬ μ < faults R (raw f z) (label z)
  let Δ := Ω.filter fun z => ¬ ν < R.movingLoss d (raw f z) (label z)
  have hΩ : Ω ⊆ Γ := filter_subset ..
  have hΔ : Δ ⊆ Ω := filter_subset ..
  have hs := hΔ.trans hΩ
  have h₁ := debit_price (debit R hi hu.le hv he hp (raw f) Γ μ)
  have hh' := R.mobile_debit hu.le he hd (raw f) Ω ν
  rw [← mul_assoc] at hh'
  have h₂ := debit_price hh'
  have hsize : Γ.card ≤ Δ.card + outside d R.tags q μ ν * E := by
    have h₃ : (Γ.filter fun z => μ < faults R (raw f z) (label z)).card + Ω.card =
        Γ.card := card_filter_add_card_filter_not _
    have h₄ : (Ω.filter fun z => ν < R.movingLoss d (raw f z) (label z)).card + Δ.card =
        Ω.card := card_filter_add_card_filter_not _
    unfold outside
    rw [add_mul]
    omega
  have hc' := reach R hh ho (hs.trans hΓ) (hg.mono hs) hi hu hv hp
    (fun z hz' => hz z (hs hz')) le_rfl hb (Nat.mul_le_mul_right _ hs') (fun z hz' => hl z (hs hz'))
    (fun z hz' => le_of_not_gt (mem_filter.mp (hΔ hz')).2)
    (fun z hz' => le_of_not_gt (mem_filter.mp hz').2) hx hc
  have hcost := price (hmin.trans (Nat.le_add_right _ 4)) he
    (show d.B+3*d.w ≤ 448 from hb.size) hp'
  unfold usage at hcost
  rw [add_mul s d.w] at hcost
  dsimp only at hc'
  clear h₁ h₂ hh'
  omega
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzSlopeTall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : Frame} {n g l E : ℕ} {z : L}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {h : Input r g t B V F a w} (C₀ : Axis.Shared.Fixed h E)
open Congruence
namespace Adjust
def Valid (R : Cards C₀.P (frame r B V F w) C₀.q) (m : Bool) (d : Plan) (s H u μ ν : ℕ) : Prop :=
  let e := degreeOf 3 C₀.P+4
  (m = true → C₀.Exceptional R) ∧ d.b₁+2 ≤ s ∧
  Bounds (primary m d R.tags) C₀.P u (s*e) H ∧
  H + d.k*ht C₀.P + limit m d*μ + d.bM*ν ≤ d.m*target + total R m d + u*a ∧
  fit R m d (s*e) H a u e ∧ d.bM ≤ 128 ∧
  (10000+89000*(d.B+3*d.w-1))*(s+d.w) + 10000*(outside d R.tags C₀.q μ ν+1) ≤ 10000*342363
def Approved (h : Input r g t B V F a w) (E : ℕ) : Prop :=
  ∀ C : Axis.Shared.Fixed h E, 1000000000 ≤ degreeOf 3 C.P →
    ∀ R : Cards C.P (frame r B V F w) C.q, ∃ m d s H u μ ν, Valid C R m d s H u μ ν
theorem tall (hc : Approved h E) : Axis.Shared.Tall h E := by
  intro C hs
  obtain ⟨R⟩ := classify_all C
  obtain ⟨m,d,s,H,u,μ,ν,hc',hb',hb,hx,hf,hd,hp⟩ := hc C hs R
  obtain ⟨Δ,hΔ,hsize,hl⟩ := C.favorable R hs hc'
  have ht := filter_reach R h C.out (hΔ.trans C.sub) (C.grid.mono hΔ)
    C.irr C.jet C.slope_deg C.exact_order (fun z hz => C.solves z (hΔ hz))
    C.seed hs hb hb' hl hx hf hd hp
  have hh := C.size
  omega
end Adjust
end Deck
end Pressure
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {b : ℕ}
theorem Input.quartic_of_adjusted (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (ha : degreeOf 2 H ≤ 450000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H)
    (hl : Pressure.Deck.Adjust.Approved h (p*b+(degreeOf 2 H+100))) :
    Γ.card ≤ 342500*(p*b+(degreeOf 2 H+100)) := by
  exact h.quartic_of_tall hΓ hn hx hv hw ha hb hc (Pressure.Deck.Adjust.tall hl)
end Quartz71
end
end

/- QuartzRound -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
structure Bill where
  low : ℕ
  third : ℕ
  mobile : ℕ
  once : ℕ
  twice : ℕ
  fifth : ℕ
def Bill.atTag (v : Bill) : Tag → ℕ
  | .n₃ => v.third
  | .five => v.fifth
  | .mobile | .forced => v.mobile
  | .once => v.once
  | .twice => v.twice
  | _ => v.low
structure Round where
  d : Plan
  boost : Bool
  s : ℕ
  u : ℕ
  μ : ℕ
  ν : ℕ
  drop : ℕ
  full : ℕ
  big : ℕ
  sub : ℕ
  small : ℕ
  primaryRate : ℕ
  bank : ℕ
  bill : Bill
namespace Round
variable (p : Round)
def main (t : Tag) := need p.boost p.d t
def allFee (t : Tag) := area p.d.B p.d.w (p.main t) + area p.d.B p.d.w (backup p.d t)
def shadow (t : Tag) :=
  area (p.d.B-4) (p.d.w-1) (p.main t-t.main) +
  area (p.d.B-4) (p.d.w-1) (backup p.d t-t.second)
def mobileFee (t : Tag) :=
  let v := p.d.pulse t
  v*(p.s+p.d.B)+(v*(v-1)+v*p.d.w)*(v+3)
def plus (t : Tag) := if t = .once then Slope.size p.d.b₁ else 0
def minus (t : Tag) := if t = .once then Slope.size (p.d.b₁-3) else 0
def extra (t : Tag) := p.mobileFee t + p.plus t*(p.s+p.d.w) - p.minus t*(p.s+p.d.w-2)
def Good (t : Tag) :=
  p.s*p.allFee t+p.extra t ≤ p.bill.atTag t + (p.s-1)*p.shadow t ∧
  p.allFee t+p.shadow t+p.d.pulse t+p.plus t ≤ 10000000 ∧
  p.minus t*(p.s+p.d.w-2) ≤ p.plus t*(p.s+p.d.w)
def Safe :=
  4 ≤ p.d.B ∧ p.d.B ≤ 170 ∧ 1 ≤ p.d.w ∧ p.d.w ≤ 45 ∧ p.d.B+3*p.d.w ≤ 448 ∧
  4 ≤ p.u ∧ p.u ≤ 250 ∧ p.d.bM ≤ 128 ∧ p.d.b₁+2 ≤ p.s ∧
  p.d.b₄ = gain p.boost p.d .mobile ∧
  (10000+89000*(p.d.B+3*p.d.w-1))*(p.s+p.d.w) + 10000*(p.drop+1) ≤ 10000*342363
def Match :=
  cols p.d.B p.d.w = p.full ∧ weights p.d.B p.d.w = p.big ∧
  cols (p.d.B-4) (p.d.w-1) = p.sub ∧ weights (p.d.B-4) (p.d.w-1) = p.small ∧
  p.s*p.full = p.primaryRate + (p.s-1)*p.sub ∧
  p.s*(p.d.w+1)*tri p.u = p.bank + (p.s-1)*p.d.w*tri (p.u-4) ∧
  tri p.u ≤ 32000 ∧ p.sub ≤ 10000
def Checked :=
  p.Good .n₀ ∧ p.Good .n₁ ∧ p.Good .n₂ ∧ p.Good .n₃ ∧ p.Good .mobile ∧
  p.Good .once ∧ p.Good .twice ∧ p.Good .forced ∧ p.Good .five
structure Sound : Prop where
  safe : p.Safe
  match_eq : p.Match
  checked : p.Checked
theorem good (h : p.Checked) (t : Tag) : p.Good t := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  cases t <;> assumption
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundEval -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
variable (p : Round)
def pulse (d : Plan) : Tag → ℕ
  | .mobile => d.bM
  | _ => 0
theorem pulse_eq (d : Plan) (t : Tag) : d.pulse t = pulse d t := by
  cases t <;> simp [pulse,Plan.pulse,Tag.moving]
def contact (m : Bool) : Tag → ℕ
  | .mobile => if m then 4 else 0
  | .once => if m then 4 else 1
  | .twice => if m then 4 else 2
  | _ => 0
theorem charge_eq (m : Bool) (t : Tag) : charge m t = contact m t := by
  cases m <;> cases t <;> simp [contact,charge,Tag.simple,Tag.moving,Tag.credit]
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundProfile -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
structure Profile where
  a : ℕ
  b : ℕ
  m : ℕ
  n : ℕ
  j : ℕ
  x : ℕ
  M : ℕ
  R : ℕ
  low : ℕ
  third : ℕ
  once : ℕ
namespace Profile
variable (v : Profile)
def Condition := v.a+980 ≤ v.b ∧ v.b ≤ v.a+5433 ∧ v.b ≤ 21100 ∧
  v.m + v.low = sites ∧ v.n + v.third = v.m ∧ v.j + v.M + v.R + v.once = v.n ∧
  d₀+3*v.x ≤ v.m+2*v.n+v.j ∧ v.n+3*v.b ≤ v.x ∧
  2*v.m+v.n+3*v.j+6*v.b ≤ 3*d₀+3*v.x ∧ 3*v.m+v.n+4*v.j+8*v.b ≤ 4*d₀+5*v.x ∧
  3*d₀+2*v.x+3*v.a+v.b ≤ 2*v.m+v.n+2*v.j ∧
  8*d₀+5*v.x+6*v.a+2*v.b ≤ 2*sites+3*v.m+3*v.n+4*v.j ∧
  205367*1476+2052*v.x ≤ 1476*v.m+1452*v.n+1428*v.j ∧
  5902 ≤ v.n ∧ 32000 ≤ v.x
def ordinary := 3*v.m+2*v.n+4*v.j+6*v.b ≤ 4*d₀+5*v.x+v.M
def balanced := 2*v.m+2*v.n+2*v.j+2*v.b ≤ 3*d₀+3*v.x
def cubic := 2*v.m+v.n+3*v.j+v.R+4*v.b ≤ 3*d₀+3*v.x
def second := 5*v.m+3*v.n+4*v.j+4*v.b ≤ 8*d₀+5*v.x
def thirdBound := 3*v.m+2*v.n+2*v.j+2*v.b ≤ 5*d₀+3*v.x
def charge (p : Round) := v.low*p.bill.low + v.third*p.bill.third + v.M*p.bill.mobile +
    v.once*p.bill.once + v.R*p.bill.twice + v.j*p.bill.fifth
def credit (p : Round) :=
    v.M*gain p.boost p.d .mobile + v.once*gain p.boost p.d .once +
    v.R*gain p.boost p.d .twice + v.j*p.d.b₅
end Profile
namespace Round
variable (p : Round) (v : Profile)
def income := p.d.m*target + v.credit p + p.u*v.a
def debt := p.d.k*(4*d₀+v.x) + limit p.boost p.d*p.μ + p.d.bM*p.ν
def balance :=
    v.charge p + p.bank*v.a + 1000000 + p.s*d₀*p.big + p.primaryRate*p.debt v ≤
    p.primaryRate*p.income v + (p.s-1)*(d₀*p.small+p.sub*(4*d₀+v.x))
def floor := d₀*p.d.B+v.x+p.debt v ≤ p.income v
def ceiling := p.income v ≤ 80000000+p.debt v
def loss := 2*v.n*(p.ν+1)+v.M*(p.d.bM+4)*(p.μ+1) +
    2*(p.μ+1)*(p.ν+1) ≤ p.drop*(p.μ+1)*(p.ν+1)
def Ready := p.balance v ∧ p.floor v ∧ p.loss v ∧ p.ceiling v
def Failure := ¬p.balance v ∨ ¬p.floor v ∨ ¬p.loss v ∨ ¬p.ceiling v
theorem failure (h : ¬p.Ready v) : p.Failure v := by
  unfold Failure
  unfold Ready at h
  tauto
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundTally -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
variable (R : Cards P A q)
def mobile (t : Tag) := t = Tag.mobile ∨ t = .forced
def profile (R : Cards P A q) (a b : ℕ) : Profile :=
  ⟨a,b,cnt q 3,cnt q 4,cnt q 5,ht P - 4*d₀,
   Cards.count R.tags mobile, Cards.count R.tags (· = .twice),
   Cards.count R.tags (fun t => t.main ≤ 2), Cards.count R.tags (· = .n₃),
   Cards.count R.tags (· = .once)⟩
def Profile.weight (v : Profile) (b : Bill) :=
  v.low*b.low + v.third*b.third + v.M*b.mobile + v.once*b.once + v.R*b.twice + v.j*b.fifth
theorem tag_eq (t : Tag) (b : Bill) : b.atTag t =
    (if t.main ≤ 2 then b.low else 0) +
    (if t = .n₃ then b.third else 0) +
    (if mobile t then b.mobile else 0) +
    (if t = .once then b.once else 0) +
    (if t = .twice then b.twice else 0) +
    (if 5 ≤ t.main then b.fifth else 0) := by
  cases t <;> simp [Tag.main,Bill.atTag,mobile]
theorem weight (R : Cards P A q) (a b : ℕ) (B : Bill) :
    ∑ i, B.atTag (R.tags i) = (profile R a b).weight B := by
  simp only [tag_eq,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,Profile.weight,profile,
    Cards.count,Cards.tags,Entry.main,cnt]
theorem sum_tag (R : Cards P A q) (a b : ℕ) (B : Bill) (c : Tag → ℕ)
    (h : ∀ t, c t = B.atTag t) :
    ∑ i, c (R.tags i) = (profile R a b).weight B := by
  rw [← weight]
  exact sum_congr rfl fun i _ => h _
theorem sum_at (R : Cards P A q) (a b k : ℕ) (B : Bill)
    (h : ∀ t, (if k ≤ t.main then 1 else 0) = B.atTag t) :
    cnt q k = (profile R a b).weight B := by
  have hh := sum_tag R a b B _ h
  simp only [Cards.tags,Entry.main,← sum_filter,sum_const,smul_eq_mul,mul_one] at hh
  exact hh
theorem generic_all {ι : Type} [Fintype ι] {v : ℕ} (hc : Fintype.card ι = sites)
    (hs : (∑ _ : ι, 1) = v) : sites = v := by
  rwa [sum_const,smul_eq_mul,mul_one,card_univ,hc] at hs
theorem sum_all (R : Cards P A q) (a b : ℕ) :
    sites = (profile R a b).weight ⟨1,1,1,1,1,1⟩ := by
  have hh := sum_tag R a b ⟨1,1,1,1,1,1⟩ (fun _ => 1) (fun t => by cases t <;> rfl)
  exact generic_all (ι := I) (by rw [IRSProfile.card_index]) hh
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundFacts -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
variable (R : Cards P A q)
variable (b : ℕ)
theorem tally₃ : (profile R a b).m = (profile R a b).weight ⟨0,1,1,1,1,1⟩ := by
  dsimp only [profile]
  exact sum_at R a b 3 ⟨0,1,1,1,1,1⟩ (by intro t; cases t <;> decide)
theorem tally₄ : (profile R a b).n = (profile R a b).weight ⟨0,0,1,1,1,1⟩ := by
  simp only [profile]
  exact sum_at R a b 4 ⟨0,0,1,1,1,1⟩ (by intro t; cases t <;> decide)
theorem totals :
    (profile R a b).m + (profile R a b).low = sites ∧
    (profile R a b).n + (profile R a b).third = (profile R a b).m ∧
    (profile R a b).j + (profile R a b).M + (profile R a b).R + (profile R a b).once =
      (profile R a b).n := by
  have ht := sum_all R a b
  have h₁ := tally₃ (a := a) R b
  have h₂ := tally₄ (a := a) R b
  simp only [Profile.weight,mul_one,mul_zero] at ht h₁ h₂
  omega
theorem mobile_le : Cards.count R.tags Tag.moving ≤ (profile R a b).M := by
  simp only [profile,Cards.count]
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp hi).2⟩
theorem sum_charge (p : Round) :
    (∑ i, p.bill.atTag (R.tags i)) = (profile R a b).charge p :=
  weight R a b p.bill
theorem sum_credit {p : Round} (hs : p.Safe) :
    total R p.boost p.d = (profile R a b).credit p := by
  have he := hs.2.2.2.2.2.2.2.2.2.1
  let B₀ : Bill := ⟨0,0,gain p.boost p.d .mobile,gain p.boost p.d .once,
    gain p.boost p.d .twice,p.d.b₅⟩
  have equal (t : Tag) : gain p.boost p.d t = B₀.atTag t := by
    cases t <;> simp [B₀,gain,Plan.bonus,charge,Tag.credit,Tag.simple,Tag.moving,Bill.atTag]
    simpa [gain,Plan.bonus,charge,Tag.credit,Tag.simple,Tag.moving] using he
  have ht := sum_tag R a b B₀ _ equal
  unfold total Profile.credit
  simpa only [B₀,Profile.weight,mul_zero,zero_add] using ht
end Adjust
end Deck
end Pressure
end Quartz71
end
end

/- QuartzRoundInputs -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck Deck.Adjust
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
abbrev facts := profile R a B.natDegree
theorem ceiling : ht C₀.P-4*d₀ ≤ 243346 := by
  have := C₀.ordered
  have := C₀.triple_height
  have := C₀.moment_paid
  have := cnt_le C₀.q 3
  have := h.lower
  unfold d₀ sites at *
  omega
theorem condition : (C₀.facts R).Condition := by
  obtain ⟨h₁,h₂,h₃⟩ := totals (a := a) R B.natDegree
  simp only [Profile.Condition,facts,profile] at h₁ h₂ h₃ ⊢
  refine ⟨by have := h.lower; omega,h.upper,h.cap,h₁,h₂,h₃,?_,C₀.triple_height,C₀.moment_paid,C₀.flow_paid,
    C₀.cost.le,?_,?_,C₀.high.le,C₀.height.le⟩
  · have := C₀.ordered
    omega
  · have := C₀.joint
    have := cnt_le C₀.q 2
    omega
  · have hh := C₀.range
    rw [min_eq_left (C₀.ceiling.trans (by decide))] at hh
    omega
theorem ordinary_profile (hc : Ordinary C₀ R) : (C₀.facts R).ordinary := by
  have ht := sum_tag R a B.natDegree ⟨0,3,4,5,5,9⟩ pWeight (by intro t; cases t <;> rfl)
  unfold Ordinary at hc
  rw [ht] at hc
  have hh := C₀.condition R
  unfold Profile.Condition at hh
  change (C₀.facts R).weight _+6*(C₀.facts R).b ≤ 4*d₀+5*(C₀.facts R).x at hc
  simp only [Profile.weight] at hc
  unfold Profile.ordinary
  omega
theorem cubic_profile (hc : CubicBound C₀ R) : (C₀.facts R).cubic := by
  have ht := sum_tag R a B.natDegree ⟨0,2,3,3,4,6⟩ Cubic.row (by intro t; cases t <;> rfl)
  unfold CubicBound at hc
  rw [ht] at hc
  have hh := C₀.condition R
  unfold Profile.Condition at hh
  change (C₀.facts R).weight _+4*(C₀.facts R).b ≤ 3*d₀+3*(C₀.facts R).x at hc
  simp only [Profile.weight] at hc
  unfold Profile.cubic
  omega
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzRoundFee -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
variable (p : Round)
variable {e : ℕ} (t : Tag)
theorem width (hs : p.Safe) : 2 ≤ p.s := by
  have h := hs.2.2.2.2.2.2.2.2.1
  omega
theorem delta (hs : p.Safe) :
    (p.s-1)*E+E = p.s*E := by
  rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel ((by decide : 1 ≤ 2).trans (p.width hs))]
theorem slope (hs : p.Safe) :
    Cards.slopeFee p.d (p.s*E) E t =
    p.plus t*((p.s+p.d.w)*E+p.d.B+1) -
    p.minus t*((p.s+p.d.w-2)*E+p.d.B+1) := by
  have hh : Slope.reserve p.d.B p.d.w (p.s*E) E = (p.s+p.d.w)*E+p.d.B := by
    unfold Slope.reserve
    ring
  have h₂ : (p.s+p.d.w)*E+p.d.B-2*E = (p.s+p.d.w-2)*E+p.d.B := by
    have h := Nat.mul_le_mul_right E (show 2 ≤ p.s+p.d.w from
      (p.width hs).trans (Nat.le_add_right _ _))
    rw [Nat.sub_mul]
    omega
  by_cases ht : t = .once
  · simp only [Cards.slopeFee,ht,ite_true,Slope.cost,plus,minus,hh,h₂]
  · simp [Cards.slopeFee,ht,plus,minus]
theorem extra_le (hs : p.Sound) :
    Pulse.Site.cost p.d.B p.d.w (p.s*E) E (p.d.pulse t) +
      Cards.slopeFee p.d (p.s*E) E t ≤
    E*p.extra t + (p.d.B+1)*(p.d.pulse t+p.plus t) := by
  have he := (p.good hs.checked t).2.2
  have hl := Nat.sub_add_cancel (he.trans (Nat.le_add_left _ (p.mobileFee t)))
  have hm : Pulse.Site.cost p.d.B p.d.w (p.s*E) E (p.d.pulse t) =
      E*p.mobileFee t+(p.d.B+1)*p.d.pulse t := by
    unfold Pulse.Site.cost mobileFee
    ring
  rw [hm,p.slope t hs.safe]
  have hd : p.mobileFee t+p.plus t*(p.s+p.d.w) = p.extra t+p.minus t*(p.s+p.d.w-2) := hl.symm
  have hz : p.plus t*((p.s+p.d.w)*E+p.d.B+1) -
      p.minus t*((p.s+p.d.w-2)*E+p.d.B+1) ≤
      E*(p.plus t*(p.s+p.d.w)-p.minus t*(p.s+p.d.w-2)) + (p.d.B+1)*p.plus t := by
    rw [Nat.sub_le_iff_le_add]
    have hx := Nat.sub_add_cancel he
    linarith only [congrArg (E*·) hx, Nat.zero_le ((p.d.B+1)*p.minus t)]
  linarith only [hz,congrArg (E*·) hd,congrArg (E*·) (Nat.sub_add_cancel he)]
theorem per_site (hs : p.Sound) (he : e ≤ E) :
    (p.s*E+p.d.B)*p.allFee t +
        (Pulse.Site.cost p.d.B p.d.w (p.s*E) E (p.d.pulse t) +
          Cards.slopeFee p.d (p.s*E) E t) ≤
      E*p.bill.atTag t + (p.s*E-e-p.d.B)*p.shadow t + (p.d.B+1)*10000000 := by
  obtain ⟨h₁,h₂,_⟩ := p.good hs.checked t
  have hh : (p.s-1)*E ≤ p.s*E-e-p.d.B + p.d.B := by
    have := p.delta (E := E) hs.safe
    omega
  linarith only [p.extra_le (E := E) t hs,Nat.mul_le_mul_left E h₁,
    Nat.mul_le_mul_left (p.d.B+1) h₂,Nat.mul_le_mul_right (p.shadow t) hh,
    Nat.zero_le (p.allFee t),Nat.zero_le (p.shadow t)]
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
end Twice
