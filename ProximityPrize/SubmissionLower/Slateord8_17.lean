-- TiltReserve
import ProximityPrize.SubmissionLower.Slateord6_19
import ProximityPrize.SubmissionLower.BevelShadow
import ProximityPrize.SubmissionLower.Arc024
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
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
  ∀ M, M*178334 ≤ (∑ i, (M-μ i)) + L

theorem unmarked [CharP k 2130706433] [Fintype ι] (hi : Function.Injective pin)
    {P : Polynomial k} (hp : P.natDegree ≤ d) {J : Finset ι}
    (hs : ∀ i ∈ J, P.eval (pin i) = msg i) (hc : J.card=178334)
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

def quota (χ b M : ℕ) :=
  if 2 ≤ M ∧ M ≤ 7 then
    if χ = 5 ∧ M = 7 then 1441783 else (M-1)*178334+2*131071
  else if M = 8 then
    if χ = 2 then 1572854
    else if χ = 3 then 1463217
    else if b ≤ 10 then 1441783 else 0
  else if M = 9 then
    if χ = 3 ∨ χ = 5 then 1678100
    else if χ = 0 then 1594288 else 0
  else 0

def enhanced (χ b M L₁ g h : ℕ) :=
  let d := 131071+h
  max (if b=11 ∧ χ%10=0 ∧ L₁=12 ∧ M=9 then 618812+8*d else 0) (max (if b=11 ∧ χ%10=0 ∧ L₁=11 ∧ M=9 then 6*178334+83810+4*d else 0) (max (if χ=18 ∧ M=9 then 1416006+2*d else 0)
    (max (if χ=17 ∧ M=9 then min (262144+178334+9*d) (178334+11*d) else 0)
    (max (if χ=17 ∧ M=10 then 524286+10*d else 0)
    (max (if b=8 ∧ M=8 then 6*178334+3*d else 0) (max (if b=9 ∧ χ=26 ∧ M=8 then 6*178334+3*d else 0)
    (max (if b=9 ∧ χ=27 ∧ M=7 then 262144+9*d else 0)
    (max (if b=10 ∧ χ=26 ∧ M=10 then 524288+10*d else 0)
    (max (if b=10 ∧ χ=26 ∧ M=8 then 524286+8*d else 0)
    (max (if b=10 ∧ χ=27 ∧ M=9 then 524288+9*d else 0)
    (max (if b=10 ∧ χ=28 ∧ M=8 then 262144+10*d else 0)
    (max (if b=10 ∧ χ=28 ∧ M=9 then 3*178334+83810+8*d else 0)
    (max (if b=10 ∧ χ=29 ∧ M=10 then 524288+10*d else 0)
    (max (if b=10 ∧ χ=29 ∧ M=9 then 3*178334+83810+8*d else 0)
    (max (if b=10 ∧ χ=29 ∧ M=8 then 6*178334+3*d else 0)
    (max (if b=12 ∧ g=3 ∧ χ=14 ∧ M=10 then 524286+10*d else 0)
    (max (if b=12 ∧ g=3 ∧ χ=16 ∧ M=9 then 524286+9*d else 0)
    (max (if χ<20 then M*178334 else 0)
    (max (if 2≤M ∧ M≤7 then (M-1)*178334+2*d else 0)
    (max (if M=8 ∧ b≤10 then 262144+9*d else 0)
    (max (if 4≤g ∧ b-3≤M ∧ b≤13 then 262144+(b-1)*d else 0)
    (max (if M=9 ∧ b=12 ∧ (3≤g ∨ χ=25) then min (262144+178334+9*d) (178334+11*d) else 0)
    (max (if M=8 ∧ χ%10=1 then 262144+10*d else 0)
    (max (if M=9 ∧ χ%10=3 then 2*262144+5*178334+2*d else 0)
    (max (if M=9 ∧ χ%10=0 then 6*178334+4*d else 0)
    (max (if 5≤g ∧ b-4≤M then 262144+(b-1)*d else 0)
    (max (if 6≤g ∧ b-5≤M then 262144+b*d else 0)
    (max (if 5≤g ∧ b-2≤M ∧ b≤12 then 262144+b*d else 0)
    (if g=6 ∧ b-1≤M ∧ b≤11 then 2*262144+b*d else 0)))))))))))))))))))))))))))))

def spill (χ b M g : ℕ) :=
  let u := if χ≤31 then 6 else 7
  max (if u=6 ∧ b≤11 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0) (max (if χ%2=1 then M*178334 else 0)
    (max (if u≤g+1 ∧ b<M+g then 262144+(b+g-u)*131071 else 0)
      (if u=6 ∧ 4≤g ∧ b≤13 ∧ b≤M+3 then 262144+(b-1)*131071 else 0)))

def baseCredit (χ b M L₁ x y h : ℕ) :=
  if χ < 10 then quota χ b M else if 30≤χ then spill χ b M (if x<y then L₁-b else 0) else enhanced χ b M L₁ (if x < y then L₁-b else 0) h

theorem baseCredit_up (χ b M L₁ x y h : ℕ) :
    baseCredit χ b M L₁ x y 0 ≤ baseCredit χ b M L₁ x y h := by
  unfold baseCredit
  split
  · exact le_rfl
  split
  · exact le_rfl
  generalize (if x < y then L₁-b else 0) = g
  unfold enhanced
  dsimp only
  repeat' apply max_le_max
  all_goals split <;> first | exact le_rfl | gcongr <;> omega

def optLine (χ M : ℕ) : ℕ :=
  let u := χ/100
  (if M=8 then u else if M=9 then u/100000000 else if M=10 then u/10000000000000000
   else if M=11 then u/1000000000000000000000000 else 0)%100000000

def credit (χ b M L₁ x y h : ℕ) :=
  if χ<100 then baseCredit χ b M L₁ x y h
  else max (baseCredit (χ%100) b M L₁ x y h) (optLine χ M/16 + (optLine χ M%16)*h)
theorem credit_up (χ b M L₁ x y h : ℕ) :
    credit χ b M L₁ x y 0 ≤ credit χ b M L₁ x y h := by
  unfold credit
  split
  · exact baseCredit_up ..
  exact max_le_max (baseCredit_up ..) (by rw [Nat.mul_zero];omega)

def Savings [Fintype ι] (χ b _u L _h L₁ x y : ℕ) (μ : ι → ℕ) :=
  (∀ M, credit χ b M L₁ x y _h ≤ (∑ i,(M-μ i)) + L) ∧
  (χ=31 → b=11 → 3145704 ≤ (∑ i,(9-μ i)) + (∑ i,(8-μ i)) + L + L)

/-- Single-order tickets keep order eight for their second estimate.
For two orders, write the auxiliary order followed by two digits for the main order. -/
def mainOrder (M : ℕ) := M%100
def bonusOrder (M : ℕ) := if M<100 then 8 else M/100%100
/-- The next two digits store a third order. The higher digits store its weight.
This weight vanishes for single and double tickets. -/
def extraOrder (M : ℕ) := M/10000%100
def extraWeight (M : ℕ) := M/1000000

def Pays (χ b u L h L₁ x y M v V r : ℕ) :=
  ∀ {ι : Type} [Fintype ι] {μ : ι → ℕ}, Savings χ b u L h L₁ x y μ →
    262144*r ≤ v*(∑ i,(mainOrder M-μ i))+V*(∑ i,(bonusOrder M-μ i))+extraWeight M*(∑ i,(extraOrder M-μ i))

structure Sliding (χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h : ℕ) : Prop where
  limit : 5*ξ≤e
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  sloped : L₁≤L₀
  localFee : ∃ M v V r, Pays χ b u L h L₁ (L₀-L₁) (a-b+(w-u)) M v V r ∧
    ∀ j ≤ b+u, ∃ U Z₀ P T R, L₀≤U ∧ z≤Z₀ ∧ q₀≤P ∧ t₀≤T ∧ r₀≤R ∧ T≤Z₀ ∧ R≤P ∧
      (∃ n,m ≤ n ∧ DoubleCut.BalancedC (a-b) (w-u) (Z₀-T) (P-R) n) ∧
      bill a w Z₀ P U (payAt m e ξ j) + v*(mainOrder M-j) + V*(bonusOrder M-j) + extraWeight M*(extraOrder M-j) ≤ δ + r +
        bill (a-b) (w-u) (Z₀-T) (P-R) (U-L₁) (payAt m e ξ j-j)

variable [Fintype ι] {δ L Ht : ℕ}
theorem reserve_sliding [CharP k 2130706433] (h : Sliding χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
    (bal : Savings χ H.totalDegree (Raw.index H) L Ht L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => payAt m e ξ (μ i)) H a w z q₀ L₀ d n) := by
  obtain ⟨M,v,V,r,cap,fee⟩ := h.localFee
  choose U Z₀ P A B hu hz hp₀ htq hr htz hrp hhigh hfee using fun i => fee (μ i) (contact_bound hH (hp i).divides)
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (Z₀ i-A i) (P i-B i) (U i-L₁) (payAt m e ξ (μ i))
  let T (i : ι) := Image (pin i) (payAt m e ξ (μ i)) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (Z₀ i-A i) (P i-B i) (U i-L₁) (payAt m e ξ (μ i))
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
  have hf (i : ι) : finrank k ((stock k a w z q₀ L₀ d n).map (f i)) +
      (v*(mainOrder M-μ i)+V*(bonusOrder M-μ i) + extraWeight M*(extraOrder M-μ i)) ≤ δ+r := by
    have hv := payAt_le h.limit m (μ i)
    obtain ⟨u,hcap,hb⟩ := hhigh i
    have hcut : stock k a w z q₀ L₀ d n ≤ frame k a w (Z₀ i) (P i) (U i) := by
      intro F hF
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := joint_box.mp (stock_le hF)
      exact joint_box.mpr ⟨h₁,h₂,h₃.trans (hz i),h₄.trans (hp₀ i),h₅.trans (hu i)⟩
    have hwide : H ∈ frame k H.totalDegree (Raw.index H) (A i) (B i) L₁ := by
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := joint_box.mp hh
      exact joint_box.mpr ⟨h₁,h₂,h₃.trans (htq i),h₄.trans (hr i),h₅⟩
    have hh' := modTest_boundC (H:=H) hwide
      h.size h.width (htz i) (hrp i) (h.sloped.trans (hu i)) (hp i) hb (show payAt m e ξ (μ i)-μ i ≤ u by omega)
      (stock k a w z q₀ L₀ d n) hcut
    have hl := hfee i
    unfold f
    omega
  have hsum := sum_le_sum (s:=univ) (fun i _ => hf i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
  have bound := cap bal
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)

end Aster71.Bevel
end
