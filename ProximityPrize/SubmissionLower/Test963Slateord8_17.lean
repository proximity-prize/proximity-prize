-- TiltReserve
import ProximityPrize.SubmissionLower.Test963Slateord6_19
import ProximityPrize.SubmissionLower.Test963BevelShadow
import ProximityPrize.SubmissionLower.Test963Arc024
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
variable {ξ χ : ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}
variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}

def Balance [Fintype ι] (L : ℕ) (μ : ι → ℕ) :=
  ∀ M, M*178373 ≤ (∑ i, (M-μ i)) + L

theorem unmarked [CharP k 2130706433] [Fintype ι] (hi : Function.Injective pin)
    {P : Polynomial k} (hp : P.natDegree ≤ d) {J : Finset ι}
    (hs : ∀ i ∈ J, P.eval (pin i) = msg i) (hc : J.card=178373)
    (hμ : ∀ i, Precision (pin i) (msg i) H (μ i))
    (hn : eval (state P) H ≠ 0) : Balance (altitude d H) μ := by
  have hr := (roots_bound (J:=J) (μ:=μ) hi hn
    (fun i h => read_order (hs i h) (hμ i).divides)).trans (read_degree hp H)
  intro M
  have h := sum_shortfall J μ 1 M
  rw [hc,one_mul] at h
  simp only [one_mul] at h
  exact h.trans (Nat.add_le_add (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) hr)


def payAt (m e ξ j : ℕ) := Sprig.supplement (m-ξ) e (5*ξ) j

theorem payAt_le (ht : 5*ξ≤e) (m j : ℕ) : payAt m e ξ j ≤ m := by
  unfold payAt Sprig.supplement
  have := Nat.mul_le_mul ht (Nat.sub_le j 9)
  omega

def reserveOrder (χ : ℕ) : ℕ := if χ < 1700000 then 9 else 10

structure Savings [Fintype ι] (χ b u L h L₁ x y : ℕ) (μ : ι → ℕ) : Prop where
  base : Balance L μ
  floor : ∀ M,7≤M → M≤8 → b≤M+2 →
    (if M=7 then 1285078+3*h else 1463451+3*h) ≤ (∑ i,(M-μ i)) + L
  high : 10≤b → b≤13 → b+4≤L₁ → x<y → 262144+(b-1)*131071 ≤ (∑ i,(b-3-μ i)) + L
  five : 10≤b → b≤11 → b+5≤L₁ → x<y → 262144+b*131071 ≤ (∑ i,(b-2-μ i)) + L
  pivot : b=12 → 15≤L₁ → x<y → 1620154+9*h ≤ (∑ i,(9-μ i)) + L
  reserve : χ ≤ (∑ i,(reserveOrder χ-μ i)) + L
  flat : b=11 → χ=1 → 1572854 ≤ (∑ i,(8-μ i)) + L ∨
    1678295 ≤ (∑ i,(9-μ i)) + L

def Pays (χ b u L h L₁ x y M v V r : ℕ) :=
  ∀ {ι : Type} [Fintype ι] {μ : ι → ℕ}, Savings χ b u L h L₁ x y μ →
    262144*r ≤ v*(∑ i,(M-μ i))+V*(∑ i,(8-μ i))

structure Sliding (χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h : ℕ) : Prop where
  limit : 5*ξ≤e
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  sloped : L₁≤L₀
  high : ∃ n,m ≤ n ∧ DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
  localFee : ∃ M v V r, Pays χ b u L h L₁ (L₀-L₁) (a-b+(w-u)) M v V r ∧
    ∀ j ≤ b+u,
    bill a w z q₀ L₀ (payAt m e ξ j) + v*(M-j) + V*(8-j) ≤ δ + r +
      bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (payAt m e ξ j-j)

variable [Fintype ι] {δ L Ht : ℕ}
theorem reserve_sliding [CharP k 2130706433] (h : Sliding χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
    (bal : Savings χ H.totalDegree (Raw.index H) L Ht L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => payAt m e ξ (μ i)) H a w z q₀ L₀ d n) := by
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) (payAt m e ξ (μ i))
  let T (i : ι) := Image (pin i) (payAt m e ξ (μ i)) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) (payAt m e ξ (μ i))
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ L₀ d n)
    (W:=reserveC pin msg (fun i => payAt m e ξ (μ i)) H a w z q₀ L₀ d n) (P:=T) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  obtain ⟨M,v,V,r,cap,fee⟩ := h.localFee
  obtain ⟨u,hu,hb⟩ := h.high
  have hf (i : ι) : finrank k ((stock k a w z q₀ L₀ d n).map (f i)) +
      (v*(M-μ i)+V*(8-μ i)) ≤ δ+r := by
    have hv := payAt_le h.limit m (μ i)
    have hh' := modTest_boundC (H:=H) hh
      h.size h.width h.cap h.joint h.sloped (hp i) hb (show payAt m e ξ (μ i)-μ i ≤ u by omega)
      (stock k a w z q₀ L₀ d n) stock_le
    have hl := fee (μ i) (contact_bound hH (hp i).divides)
    unfold f
    omega
  have hsum := sum_le_sum (s:=univ) (fun i _ => hf i)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
  have bound := cap bal
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)

end Aster71.Bevel
end
