-- SpotReserve
import ProximityPrize.SubmissionLower.Test963BevelShadow
import ProximityPrize.SubmissionLower.Test963Arc024
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel.Spot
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

/-- For the sloped rows the lower bound also uses the top coefficient. -/
def quota (b s M : ℕ) : ℕ :=
  if b=11 ∧ 17≤s ∧ M=8 then 262144+11*131071
  else if (b=11 ∨ b=12 ∧ s≤14) ∧ M=9 then 1594522
  else if 7≤M ∧ M≤8 ∧ (b≤M+2 ∨ b=11 ∧ M=8) then (if M=7 then 1285078 else
    if b=11 ∧ 15≤s then 262144+10*131071 else if b=11 ∧ 14≤s then 1489083 else 1463451)
  else if 11≤b ∧ b≤13 ∧ b+4≤s ∧ b=M+3 then 262144+131071*(b-1)
  else if b=12 ∧ 15≤s ∧ M=9 then 1620154
  else M*178373-47302

def threshold (b u a w L₀ L₁ : ℕ) : ℕ :=
  if a-b+(w-u)≤L₀-L₁ then 0 else L₁

def Balance [Fintype ι] (b s L : ℕ) (μ : ι → ℕ) :=
  ∀ M, quota b s M ≤ (∑ i, (M-μ i)) + L

structure Sliding (b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L : ℕ) : Prop where
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  sloped : L₁≤L₀
  high : ∃ n,m ≤ n ∧ DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
  localFee : ∃ M v r, 262144*r ≤ v*(quota b (threshold b u a w L₀ L₁) M-L) ∧
    ∀ j ≤ b+u,
    bill a w z q₀ L₀ (m-e*j) + v*(M-j) ≤ δ + r +
      bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-(e+1)*j)

variable [Fintype ι] {δ L : ℕ}
theorem reserve_sliding [CharP k 2130706433] (h : Sliding H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L) (bal : Balance H.totalDegree (threshold H.totalDegree (Raw.index H) a w L₀ L₁) L μ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) := by
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ L₀ d n)
    (W:=reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) (P:=T) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  obtain ⟨M,v,r,cap,fee⟩ := h.localFee
  obtain ⟨u,hu,hb⟩ := h.high
  have hf (i : ι) : finrank k ((stock k a w z q₀ L₀ d n).map (f i)) +
      v*(M-μ i) ≤ δ+r := by
    have hh' := modTest_boundC (H:=H) hh
      h.size h.width h.cap h.joint h.sloped (hp i) hb (show m-e*μ i-μ i ≤ u by omega)
      (stock k a w z q₀ L₀ d n) stock_le
    have hl := fee (μ i) (contact_bound hH (hp i).divides)
    rw [Nat.succ_mul,←Nat.sub_sub] at hl
    unfold f
    omega
  have hsum := sum_le_sum (s:=univ) (fun i _ => hf i)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
  have bound := cap.trans (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr (bal M)))
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)

end Aster71.Bevel.Spot
end
