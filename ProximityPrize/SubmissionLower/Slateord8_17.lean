import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.Arc024
import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.Arc022
import ProximityPrize.SubmissionLower.CroppedInterpolation
import ProximityPrize.SubmissionLower.Arc026
import ProximityPrize.SubmissionLower.MixedTotal
import ProximityPrize.SubmissionLower.DoubleShadow

set_option linter.all false
set_option Elab.async false

section UnitSlateord8_17
-- TiltReserve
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
  ∀ M, M*178344 ≤ (∑ i, (M-μ i)) + L

theorem unmarked [CharP k 2130706433] [Fintype ι] (hi : Function.Injective pin)
    {P : Polynomial k} (hp : P.natDegree ≤ d) {J : Finset ι}
    (hs : ∀ i ∈ J, P.eval (pin i) = msg i) (hc : J.card=178344)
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
    if χ = 5 ∧ M = 7 then 1441783 else (M-1)*178344+2*131071
  else if M = 8 then
    if χ = 2 then 1572854
    else if χ = 3 then 1463277
    else if b ≤ 10 then 1441783 else 0
  else if M = 9 then
    if χ = 3 ∨ χ = 5 then 1678150
    else if χ = 0 then 1594348 else 0
  else 0

def enhanced (χ b M L₁ g h : ℕ) :=
  let d := 131071+h
  max (if b=11 ∧ χ%10=0 ∧ L₁=12 ∧ M=9 then 618832+8*d else 0) (max (if b=11 ∧ χ%10=0 ∧ L₁=11 ∧ M=9 then 6*178344+83800+4*d else 0) (max (if χ=18 ∧ M=9 then 1416006+2*d else 0)
    (max (if χ=17 ∧ M=9 then min (262144+178344+9*d) (178344+11*d) else 0)
    (max (if χ=17 ∧ M=10 then 524286+10*d else 0)
    (max (if b=8 ∧ M=8 then 6*178344+3*d else 0) (max (if b=9 ∧ χ=26 ∧ M=8 then 6*178344+3*d else 0)
    (max (if b=9 ∧ χ=27 ∧ M=7 then 262144+9*d else 0)
    (max (if b=10 ∧ χ=26 ∧ M=10 then 524288+10*d else 0)
    (max (if b=10 ∧ χ=26 ∧ M=8 then 524286+8*d else 0)
    (max (if b=10 ∧ χ=27 ∧ M=9 then 524288+9*d else 0)
    (max (if b=10 ∧ χ=28 ∧ M=8 then 262144+10*d else 0)
    (max (if b=10 ∧ χ=28 ∧ M=9 then 3*178344+83800+8*d else 0)
    (max (if b=10 ∧ χ=29 ∧ M=10 then 524288+10*d else 0)
    (max (if b=10 ∧ χ=29 ∧ M=9 then 3*178344+83800+8*d else 0)
    (max (if b=10 ∧ χ=29 ∧ M=8 then 6*178344+3*d else 0)
    (max (if b=12 ∧ g=3 ∧ χ=14 ∧ M=10 then 524286+10*d else 0)
    (max (if b=12 ∧ g=3 ∧ χ=16 ∧ M=9 then 524286+9*d else 0)
    (max (if χ<20 then M*178344 else 0)
    (max (if 2≤M ∧ M≤7 then (M-1)*178344+2*d else 0)
    (max (if M=8 ∧ b≤10 then 262144+9*d else 0)
    (max (if 4≤g ∧ b-3≤M ∧ b≤13 then 262144+(b-1)*d else 0)
    (max (if M=9 ∧ b=12 ∧ (3≤g ∨ χ=25) then min (262144+178344+9*d) (178344+11*d) else 0)
    (max (if M=8 ∧ χ%10=1 then 262144+10*d else 0)
    (max (if M=9 ∧ χ%10=3 then 2*262144+5*178344+2*d else 0)
    (max (if M=9 ∧ χ%10=0 then 6*178344+4*d else 0)
    (max (if 5≤g ∧ b-4≤M then 262144+(b-1)*d else 0)
    (max (if 6≤g ∧ b-5≤M then 262144+b*d else 0)
    (max (if 5≤g ∧ b-2≤M ∧ b≤12 then 262144+b*d else 0)
    (if g=6 ∧ b-1≤M ∧ b≤11 then 2*262144+b*d else 0)))))))))))))))))))))))))))))

def spill (χ b M g : ℕ) :=
  let u := if χ≤31 then 6 else 7
  max (if u=6 ∧ b≤11 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0) (max (if χ%2=1 then M*178344 else 0)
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
end UnitSlateord8_17

section UnitBevelBill
-- CrestScale
set_option autoImplicit false

section CrestScale
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def uniform (α : k) : Form k →ₐ[Polynomial k] Form k :=
  aeval fun i : Coord => lineX α^2 * xx i

def crown (α β : k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![lineX α * cc (Polynomial.C β) + xx 0 + lineX α*xx 1 +
    lineX α^2*xx 2 + lineX α^3*xx 3,xx 0,-2*xx 1,6*xx 2]

theorem uniform_X (α : k) (i : Coord) : uniform α (xx i) = lineX α^2 * xx i := aeval_X _ _

theorem crown_X (α β : k) (i : Coord) :
    crown α β (xx i) = ![lineX α * cc (Polynomial.C β) + xx 0 + lineX α*xx 1 +
      lineX α^2*xx 2 + lineX α^3*xx 3,xx 0,-2*xx 1,6*xx 2] i := aeval_X _ _

theorem uniform_front (α β : k) (i : Coord) :
    uniform α (crown α β (xx i)) = lineX α ^ slope i * tube α β (xx i) := by
  rw [crown_X,tube_X]
  fin_cases i <;> simp [uniform_X,lead,slope,lineX,algHom_C,map_ofNat] <;> ring

theorem uniform_mono (α : k) (x : Shape) (P : Polynomial k) :
    uniform α (monomial x P) = monomial x (localX α^(2*x.degree)*P) := by
  have he : ∑ i : Coord,2*x i=2*x.degree := by rw [deg_eq];simp [Fin.sum_univ_succ];ring
  rw [←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
    algHom_C,algebraMap_eq,map_prod]
  simp_rw [map_pow (uniform α),uniform_X,mul_pow,←pow_mul]
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he,lineX,map_pow]
  ring

theorem uniform_coeff (α : k) (F : Form k) (x : Shape) :
    (uniform α F).coeff x = localX α^(2*x.degree)*F.coeff x := by
  conv => lhs;rw [F.as_sum,map_sum,MvPolynomial.coeff_sum]
  simp_rw [uniform_mono,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  next h => rw [notMem_support_iff.mp h,mul_zero]

theorem straight_mono (α β : k) (x : Shape) (P : Polynomial k) :
    uniform α (crown α β (monomial x P)) =
      lineX α ^ Finsupp.weight slope x * tube α β (monomial x P) := by
  have he : ∑ i : Coord,slope i*x i = Finsupp.weight slope x := by
    rw [slope_eq,deg_eq];simp [Fin.sum_univ_succ,slope];ring
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_mul,map_prod,map_pow,uniform_front,algHom_C,AlgHom.commutes,mul_pow,←pow_mul]
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he]
  ring

def leadingBox (α : k) (H : Form k) : Form k :=
  ∑ x ∈ H.support,lineX α ^ (topSlope H-Finsupp.weight slope x) * monomial x (H.coeff x)

theorem leading_scale (α β : k) (H : Form k) :
    uniform α (crown α β (leadingBox α H)) = lineX α ^ topSlope H * tube α β H := by
  conv => rhs;arg 2;rw [H.as_sum]
  rw [map_sum,mul_sum,leadingBox,map_sum,map_sum]
  refine sum_congr rfl fun x hx => ?_
  have ht : Finsupp.weight slope x ≤ topSlope H :=
    Finset.le_sup (f:=fun x : Shape => Finsupp.weight slope x) hx
  rw [map_mul,map_mul,straight_mono,←mul_assoc,map_pow,map_pow,lineX,algHom_C,algebraMap_eq,
    algHom_C,algebraMap_eq,←pow_add,Nat.sub_add_cancel ht]

theorem leading_order (h : lineX α^m ∣ tube α β H) (hy : 2*y.degree < topSlope H + m) :
    localX α ∣ (crown α β (leadingBox α H)).coeff y := by
  have hp : lineX α^(topSlope H+m) ∣ uniform α (crown α β (leadingBox α H)) := by
    rw [leading_scale,pow_add];exact mul_dvd_mul (dvd_refl _) h
  have ht := line_coeff.mp hp y
  rw [uniform_coeff] at ht
  have hd := (pow_dvd_pow (localX α) hy).trans ht
  rw [pow_succ] at hd
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hd

end Aster71.Bevel
end
end CrestScale

section CrestRoot
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def collapsed (x : Shape) : Shape :=
  Finsupp.single 0 (x 0+x 1) + Finsupp.single 1 (x 2) + Finsupp.single 2 (x 3)

theorem same_key (hs : Finsupp.weight slope x=Finsupp.weight slope y)
    (he : collapsed x=collapsed y) : x=y := by
  have a := DFunLike.congr_fun he 0
  have b := DFunLike.congr_fun he 1
  have c := DFunLike.congr_fun he 2
  simp [collapsed] at a b c
  rw [slope_eq,slope_eq,deg_eq,deg_eq] at hs
  ext i
  fin_cases i <;> simp <;> omega

theorem collapsed_degree (x : Shape) : (collapsed x).degree=x.degree := by
  rw [deg_eq,deg_eq]
  simp [collapsed]

local notation "Ck" => MvPolynomial.C (σ:=Coord) (R:=k)
local notation "Xk" => MvPolynomial.X (R:=k) (σ:=Coord)

theorem crown_mono (α β : k) (x : Shape) (p : Polynomial k) :
    MvPolynomial.map (Polynomial.evalRingHom α) (crown α β (monomial x p)) =
    monomial (collapsed x) (p.eval α * (-2:k)^(x 2)*6^(x 3)) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  have h₀ : crown α β (xx 0)=lineX α * cc (Polynomial.C β) + xx 0 + lineX α*xx 1 +
      lineX α^2*xx 2 + lineX α^3*xx 3 := crown_X α β 0
  have h₁ : crown α β (xx 1)=xx 0 := crown_X α β 1
  have h₂ : crown α β (xx 2)= -2*xx 1 := crown_X α β 2
  have h₃ : crown α β (xx 3)= 6*xx 2 := crown_X α β 3
  have h₄ : (∏ n : Coord,xx n ^ x n) = xx 0^x 0 * xx 1^x 1 * xx 2^x 2 * xx 3^x 3 := by
    simp [Fin.prod_univ_succ,mul_assoc]
  rw [h₄]
  simp only [map_mul,map_pow,h₀,h₁,h₂,h₃,algHom_C,algebraMap_eq]
  simp [lineX,localX,map_ofNat,mul_pow]
  rw [←neg_mul,mul_pow,show (-2: MvPolynomial Coord k)=Ck (-2) by rw [map_neg,map_ofNat],
    show (6: MvPolynomial Coord k)=Ck 6 by rw [map_ofNat]]
  simp only [←map_pow,MvPolynomial.X_pow_eq_monomial,C_mul_monomial,monomial_mul_monomial,
    one_mul,mul_one,collapsed,Finsupp.single_add,add_assoc,mul_assoc]


theorem fold_at (hx : x ∈ H.support) (ht : Finsupp.weight slope x=topSlope H)
    (α β : k) :
    (MvPolynomial.map (Polynomial.evalRingHom α) (crown α β (leadingBox α H))).coeff (collapsed x)=
      (H.coeff x).eval α * (-2:k)^(x 2)*6^(x 3) := by
  let ρ := MvPolynomial.map (σ:=Coord) (Polynomial.evalRingHom α)
  have hl : ρ (lineX α)=0 := by simp [ρ,lineX,localX]
  change (ρ _).coeff _=_
  rw [leadingBox,map_sum,map_sum,MvPolynomial.coeff_sum,Finset.sum_eq_single_of_mem x hx]
  · rw [ht,Nat.sub_self,pow_zero,one_mul]
    exact (congrArg (fun f : MvPolynomial Coord k => f.coeff (collapsed x))
      (crown_mono α β x (H.coeff x))).trans ((coeff_monomial _ _ _).trans (ite_eq_left rfl))
  intro y hy hn
  have hs : Finsupp.weight slope y ≤ topSlope H :=
    Finset.le_sup (f:=fun x : Shape => Finsupp.weight slope x) hy
  rcases lt_or_eq_of_le hs with hv|hv
  · have h₀ : ρ (crown α β (lineX α))=0 := by rw [lineX,algHom_C,algebraMap_eq];exact hl
    rw [map_mul,map_mul,map_pow,map_pow,h₀,zero_pow (Nat.sub_pos_of_lt hv).ne',zero_mul];simp
  rw [hv,Nat.sub_self,pow_zero,one_mul]
  have h₁ : collapsed y ≠ collapsed x := fun h => hn (same_key (hv.trans ht.symm) h)
  unfold ρ
  rw [crown_mono,coeff_monomial]
  split <;> first | contradiction | rfl

theorem peak_zero [CharP k 2130706433] (h : lineX α^m ∣ tube α β H)
    (hx : x ∈ H.support) (ht : Finsupp.weight slope x=topSlope H) (hv : x 0 < m) :
    localX α ∣ H.coeff x := by
  have hp : 2*(collapsed x).degree < topSlope H + m := by
    rw [collapsed_degree,←ht,slope_eq,deg_eq];omega
  have he := leading_order h hp
  rw [localX,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def] at he ⊢
  have hh := fold_at hx ht α β
  rw [MvPolynomial.coeff_map,Polynomial.coe_evalRingHom,he] at hh
  have hu : (2:k)≠0 := by
    rw [←Nat.cast_ofNat];exact mt (CharP.cast_eq_zero_iff k 2130706433 2).mp (by decide)
  have hw : (6:k)≠0 := by
    rw [←Nat.cast_ofNat];exact mt (CharP.cast_eq_zero_iff k 2130706433 6).mp (by decide)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero _ hw))).resolve_right
    (pow_ne_zero _ (neg_ne_zero.mpr hu))

end Aster71.Bevel
end
end CrestRoot

section CrestBound
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ}
variable [Fintype ι] [CharP k 2130706433]

theorem crest_bound (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hx : x∈H.support) (ht : Finsupp.weight slope x=topSlope H) (hv : x 0 < m) (d : ℕ) :
    262144 + d*x.degree ≤ (∑ i,(m-μ i)) + altitude d H := by
  let v := fun i => if x 0 < μ i then 1 else (0:ℕ)
  have hv' : 262144 ≤ (∑ i,(m-μ i)) + ∑ i,v i := by
    have he : 262144 = ∑ _i : ι,(1:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have hr := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    · rw [pow_one];exact peak_zero (hp i).divides hx ht ‹_›
    rw [pow_zero];exact one_dvd _)
  have hh := Raw.ceiling d H x hx
  omega

theorem slope_five (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=12) (hu : Raw.index H=6) (hs : 17 ≤ topSlope H) (d : ℕ) :
    262144 + d*11 ≤ (∑ i,(9-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ H.totalDegree := le_totalDegree hx
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := hs.trans_eq ht.symm
  rw [slope_eq,deg_eq] at hz
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  have hl : 11≤x.degree := by rw [deg_eq];omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left d hl) _).trans
    (crest_bound hi hc hp hx ht (by omega : x 0 < 9) _)

end Aster71.Bevel
end
end CrestBound
end UnitBevelBill

section UnitSlateord9_16
-- TripleCap
set_option autoImplicit false

section TripleCap
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]
open Aster71.Bevel

theorem two_rows (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hj : j≤5) (hm : j+5 ≤ m) :
    lineX α^2 ∣ tube α β (iter 0 j (iter 1 6 H)) := by
  obtain ⟨B,hB⟩ := rowbase (n:=j+6) ho h (by omega)
  obtain ⟨G,hG⟩ := row3 (n:=j+5) ho h (by omega)
  interval_cases j
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
      show Nat.choose 5 6=0 by decide,show Nat.choose 5 5=1 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG ⊢
    apply strip_unit (small_unit (n:=1) (by decide) (by decide))
    refine ⟨1*B - 6*G,?_⟩
    linear_combination 1 * hB - 6 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
      show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=7) (by decide) (by decide))
    refine ⟨2*B - 7*G,?_⟩
    linear_combination 2 * hB - 7 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
      show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=28) (by decide) (by decide))
    refine ⟨3*B - 8*G,?_⟩
    linear_combination 3 * hB - 8 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
      show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=84) (by decide) (by decide))
    refine ⟨4*B - 9*G,?_⟩
    linear_combination 4 * hB - 9 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
      show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=42) (by decide) (by decide))
    refine ⟨1*B - 2*G,?_⟩
    linear_combination 1 * hB - 2 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 11 6=462 by decide,show Nat.choose 11 5=462 by decide,
      show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=462) (by decide) (by decide))
    refine ⟨6*B - 11*G,?_⟩
    linear_combination 6 * hB - 11 * hG

theorem six_shape (ho : Raw.index H ≤ 6) (hs : topSlope H ≤ n+12) :
    Raw.index (iter 1 6 H) ≤ 0 ∧ (iter 1 6 H).totalDegree ≤ n := by
  have hw (j : ℕ) :
      Raw.index (iter 1 j H) ≤ 6-j ∧ topSlope (iter 1 j H) ≤ n+12-2*j := by
    induction j with
    | zero => simpa only [iter_zero,mul_zero,Nat.sub_zero] using And.intro ho hs
    | succ j ih =>
      rw [iter_more]
      have he := (weightedTotalDegree_pderiv_le_sub slope 1 (iter 1 j H)).trans
        (Nat.sub_le_sub_right ih.2 _)
      rw [show slope 1=2 by decide] at he
      constructor
      · exact (index_lo 1 ih.1).trans (by simp; omega)
      · exact he.trans (by omega)
  exact ⟨(hw 6).1,(slope_range _).1.trans ((hw 6).2.trans (by omega))⟩

theorem six_coord (ho : Raw.index H ≤ 6) (hs : topSlope H ≤ n+12) (hn : n≤5)
    (h : lineX α^m ∣ tube α β H) (hm : n+5≤m) : lineX α^2 ∣ iter 1 6 H := by
  obtain ⟨hi,hd⟩ := six_shape ho hs
  exact lift_dvd (β:=β) hi hd (by omega)
    (fun j hj => two_rows ho h (by omega) (by omega))

end Triple
end Aster71.Contact
end
end TripleCap

section TripleGran
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]
open Aster71.Bevel

theorem iter_coeff_div (i : Coord) (hh : y i + n < 2130706433)
    (h : localX α^m ∣ (iter i n H).coeff y) :
    localX α^m ∣ H.coeff (y + Finsupp.single i n) := by
  induction n generalizing H with
  | zero => simpa only [iter_zero,Finsupp.single_zero,add_zero] using h
  | succ n ih =>
    rw [iter_next] at h
    have he := ih (by omega) h
    rw [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,
      ←Finsupp.single_add] at he
    have hu : IsUnit (((y i + n:ℕ):Polynomial k)+1) := by
      have hv : ((y i+n+1:ℕ):k)≠0 := (CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      simpa only [map_natCast,Nat.cast_add_one,map_add,map_one] using
        (isUnit_iff_ne_zero.mpr hv).map Polynomial.C
    obtain ⟨a,ha⟩ := hu.exists_right_inv
    have ht := dvd_mul_of_dvd_left he a
    rwa [mul_assoc,ha,mul_one] at ht

theorem six_coeff (ho : Raw.index H ≤ 6) (hs : topSlope H ≤ n+12) (hn : n≤5)
    (h : lineX α^m ∣ tube α β H) (hm : n+5≤m) (hx : x 1 = 6) :
    localX α^2 ∣ H.coeff x := by
  have he := six_coord ho hs hn h hm
  have hx' : Finsupp.single (1:Coord) 6 ≤ x := Finsupp.single_le_iff.mpr hx.ge
  let y := x - Finsupp.single 1 6
  have hy : y + Finsupp.single 1 6 = x := tsub_add_cancel_of_le hx'
  have h₆ : y 1 + 6 < 2130706433 := by
    have hv := congrArg (fun z : Shape => z 1) hy
    simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hv
    omega
  exact hy ▸ iter_coeff_div 1 h₆ (line_coeff.mp he y)

end Triple
end Aster71.Contact
end
end TripleGran

section TripleFour
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ}
variable [Fintype ι] [CharP k 2130706433]
open Aster71.Bevel

theorem slope_four (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=6) (hs : b+4 ≤ topSlope H)
    (hl : 8≤b) (hr : b≤13) (hm : b≤m+3) (d : ℕ) (hd : d≤262144) :
    262144 + d*(b-1) ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  by_cases hdeg : b-1 ≤ x.degree
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
      (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)
  have hx₁ : x 1 = 6 := by omega
  have ht' : topSlope H ≤ (b-8)+12 := by omega
  let v := fun i => if m ≤ μ i then 2 else if m-1 ≤ μ i then 1 else (0:ℕ)
  have hv : 2*262144 ≤ (∑ i,(m-μ i)) + ∑ i,v i := by
    have he : 2*262144 = ∑ _i : ι,(2:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split_ifs <;> omega)
  have hh := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    · exact six_coeff hu.le ht' (by omega) (hp i).divides (by omega) hx₁
    split
    · rw [pow_one];exact peak_zero (hp i).divides hx ht (by omega)
    rw [pow_zero];exact one_dvd _)
  have hh' := Raw.ceiling d H x hx
  rw [show b-1=x.degree+1 by omega,mul_add,mul_one]
  omega

end Triple
end Aster71.Contact
end
end TripleFour
end UnitSlateord9_16

section UnitSlateord6_3
-- SlopeJet
set_option autoImplicit false

section SlopeJet
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv
def triad (α β : k) (H : Form k) (n : ℕ) : ℕ → Form k
  | 0 => term α β H n 0
  | 1 => term α β H n 1 + lineX α * term α β H n 0
  | r+2 => term α β H n (r+2) + lineX α * term α β H n (r+1) + lineX α^2 * term α β H n r

theorem triad_step :
    triad α β (pd 0 H) n (r+1) + triad α β (pd 1 H) n r =
      triad α β H (n+1) (r+1) := by
  cases r with
  | zero => rw [triad,triad,triad,←term_step,term_base];ring
  | succ r =>
    cases r with
    | zero => rw [triad,triad,triad,←term_step,←term_step,term_base];ring
    | succ r =>
      rw [triad,triad,triad,←term_step,←term_step,←term_step]
      ring

theorem thrice (n r : ℕ) (H : Form k) (ho : Raw.index H ≤ r) :
    ∃ B : Form k, lineX α^r * iter 0 n (tube α β H) =
      lineX α^n * (triad α β H n r + lineX α^3 * B) := by
  induction n generalizing r H with
  | zero =>
    cases r with
    | zero => exact ⟨0,by simp [triad,term]⟩
    | succ r =>
      cases r with
      | zero => exact ⟨0,by simp [triad,term]⟩
      | succ r =>
        cases r with
        | zero => exact ⟨0,by simp [triad,term]⟩
        | succ r =>
          refine ⟨lineX α^r * tube α β H,?_⟩
          simp [triad,term,Nat.choose_eq_zero_of_lt,pow_succ]
          ring
  | succ n ih =>
    have h0 : Raw.index (pd 0 H) ≤ r := index_lo 0 ho
    rw [iter_jet]
    cases r with
    | zero =>
      have h1 : pd 1 H = 0 := gone (show Raw.index H < (1:Coord).val by exact lt_of_le_of_lt ho (by decide))
      obtain ⟨B,hB⟩ := ih 0 _ h0
      refine ⟨B,?_⟩
      simp only [h1,map_zero,iter_null,pow_zero,one_mul,add_zero,triad,term_base] at hB ⊢
      rw [hB,pow_succ' (lineX α) n,mul_assoc]
    | succ r =>
      have h1 : Raw.index (pd 1 H) ≤ r := (index_lo 1 ho).trans (by simp)
      obtain ⟨B,hB⟩ := ih (r+1) _ h0
      obtain ⟨C',hC⟩ := ih r _ h1
      refine ⟨B+C',?_⟩
      rw [mul_add,show lineX α^(r+1)*(lineX α * iter 0 n (tube α β (pd 0 H))) =
        lineX α * (lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
        hB,pow_succ' (lineX α) r,mul_assoc,hC,←triad_step,pow_succ' (lineX α) n]
      ring

theorem wide_clean (h : lineX α^(n+3) ∣ F)
    (e : F = lineX α^n * (G + lineX α^3 * H)) : lineX α^3 ∣ G := by
  rw [e,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))] at h
  exact (dvd_add_left (dvd_mul_right _ _)).mp h

theorem widebase (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+0+3 ≤ 6+m) : lineX α^3 ∣
      1 * triad α β (H) n 6 := by
  have hd : lineX α^(n+0+3) ∣ lineX α^6 * iter 0 n (tube α β H) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)
  obtain ⟨b,e⟩ := thrice (α:=α) (β:=β) n 6 (H) ho
  apply wide_clean (H:=1 * b) hd
  linear_combination 1 * lineX α^0 * e
theorem wide3 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+1+3 ≤ 3+m) : lineX α^3 ∣
      1 * triad α β (pd 0 (H)) n 6 := by
  have hd : lineX α^(n+1+3) ∣ lineX α^3 * iter 0 n (pd 3 (tube α β H)) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 3 h))
  obtain ⟨b0,e0⟩ := thrice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))
  apply wide_clean (H:=1 * b0) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 1]
  linear_combination 1 * lineX α^1 * e0

end Triple
end Aster71.Contact
end
end SlopeJet

section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
theorem five_double (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 9 ≤ m) (hz : iter 0 3 (iter 1 6 H)=0) :
    lineX α^2 ∣ tube α β (iter 0 4 (iter 1 5 H)) := by
  obtain ⟨B,hB⟩ := widebase (n:=9) ho h (by omega)
  obtain ⟨G,hG⟩ := wide3 (n:=8) ho h (by omega)
  simp only [triad,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 9 4=126 by decide,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 4=70 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG
  apply strip_unit (small_unit (n:=126) (by decide) (by decide))
  refine ⟨5*B-9*G,?_⟩
  apply mul_left_cancel₀ (lineX_ne α)
  linear_combination 5*hB-9*hG

theorem mixed_double (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 9 ≤ m) (hz : iter 0 3 (iter 1 6 H)=0) :
    lineX α^2 ∣ tube α β (iter 0 4 (iter 1 4 (pd 2 H))) := by
  obtain ⟨B,hB⟩ := rowbase (n:=9) ho h (by omega)
  obtain ⟨G,hG⟩ := row1 (n:=8) ho h (by omega)
  obtain ⟨U,hU⟩ := row13 (n:=7) ho h (by omega)
  simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 4=70 by decide,
    show Nat.choose 8 3=56 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 4=35 by decide,
    show Nat.choose 7 3=35 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG hU
  apply strip_unit (small_unit (n:=1260) (by decide) (by decide))
  refine ⟨8*B-45*G+72*U,?_⟩
  linear_combination 8*hB-45*hG+72*hU

theorem five_single (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m) (hz₀ : iter 0 3 (iter 1 6 H)=0) (hj : j≤1) :
    lineX α ∣ tube α β (iter 0 j (iter 0 4 (iter 1 5 H))) := by
  have hz' : iter 0 4 (iter 1 6 H)=0 := by rw [iter_more,hz₀,map_zero]
  interval_cases j
  · rw [iter_zero]
    have hz := hz₀
    obtain ⟨B,hB⟩ := rowbase (n:=9) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 9 6=84 by decide,
      show Nat.choose 9 5=126 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=126) (by decide) (by decide))
    refine ⟨B,?_⟩
    apply mul_left_cancel₀ (lineX_ne α)
    linear_combination hB
  · rw [iter_one,←iter_more]
    have hz := hz'
    obtain ⟨B,hB⟩ := rowbase (n:=10) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 10 6=210 by decide,
      show Nat.choose 10 5=252 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=252) (by decide) (by decide))
    refine ⟨B,?_⟩
    apply mul_left_cancel₀ (lineX_ne α)
    linear_combination hB

theorem mixed_single (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m) (hz₀ : iter 0 3 (iter 1 6 H)=0) (hj : j≤1) :
    lineX α ∣ tube α β (iter 0 j (iter 0 4 (iter 1 4 (pd 2 H)))) := by
  have hz' : iter 0 4 (iter 1 6 H)=0 := by rw [iter_more,hz₀,map_zero]
  interval_cases j
  · rw [iter_zero]
    have hz := hz₀
    obtain ⟨B,hB⟩ := row1 (n:=8) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 8 6=28 by decide,
      show Nat.choose 8 5=56 by decide,
      show Nat.choose 8 4=70 by decide,
      show Nat.choose 8 3=56 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=140) (by decide) (by decide))
    refine ⟨56*tube α β (iter 0 4 (iter 1 5 H)) -
      112*tube α β (iter 0 5 (iter 1 3 (pd 2 H))) - lineX α*B,?_⟩
    linear_combination -hB
  · rw [iter_one,←iter_more]
    have hz := hz'
    obtain ⟨B,hB⟩ := row1 (n:=9) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 9 6=84 by decide,
      show Nat.choose 9 5=126 by decide,
      show Nat.choose 9 4=126 by decide,
      show Nat.choose 9 3=84 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=252) (by decide) (by decide))
    refine ⟨126*tube α β (iter 0 5 (iter 1 5 H)) -
      168*tube α β (iter 0 6 (iter 1 3 (pd 2 H))) - lineX α*B,?_⟩
    linear_combination -hB


end Triple
end Aster71.Contact
end
end SlopeRows

-- SlopeShape

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel

theorem iter_source (i : Coord) (hn : iter i n F ≠ 0) : F ≠ 0 := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    apply ih
    intro he
    rw [iter_more,he,map_zero] at hn
    exact hn rfl

theorem iter_cost (i : Coord) (hn : iter i n F ≠ 0) (d : ℕ) :
    altitude d (iter i n F)+n*d ≤ altitude d F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iter_more] at hn ⊢
    have h := ih (fun he => hn (by rw [he,map_zero]))
    rw [Nat.succ_mul]
    have := partial_height i hn d
    omega

theorem iter_slope (i : Coord) (n : ℕ) (H : Form k) :
    topSlope (iter i n H) ≤ topSlope H-n*Bevel.slope i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iter_more,Nat.succ_mul,←Nat.sub_sub]
    exact (weightedTotalDegree_pderiv_le_sub Bevel.slope i _).trans (Nat.sub_le_sub_right ih _)

theorem linear_shape (hs : topSlope F ≤ 1) : Raw.index F ≤ 0 ∧ F.totalDegree ≤ 1 := by
  refine ⟨?_, (slope_range F).1.trans hs⟩
  apply Finset.sup_le
  intro x hx
  have h : Finsupp.weight Bevel.slope x ≤ 1 := (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx).trans hs
  change ord x ≤ 0
  rw [ord_eq]
  rw [slope_eq,deg_eq] at h
  omega

theorem nonzero_after (i : Coord) (hh : y i + n < 2130706433)
    (h : H.coeff (y + Finsupp.single i n) ≠ 0) :
    (iter i n H).coeff y ≠ 0 := by
  induction n generalizing H with
  | zero => simpa only [iter_zero,Finsupp.single_zero,add_zero] using h
  | succ n ih =>
    rw [iter_next]
    apply ih (by omega)
    rw [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,←Finsupp.single_add]
    apply mul_ne_zero h
    have hv : ((y i+n+1:ℕ):k)≠0 := (CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    simpa only [map_natCast,Nat.cast_add_one,map_add,map_one,Polynomial.C_ne_zero] using
      (Polynomial.C_ne_zero.mpr hv)

theorem six_left (hx : x∈H.support) (h₀ : x 0=3) (h₁ : x 1=6) (h₂ : x 2=0) (h₃ : x 3=0) :
    iter 0 3 (iter 1 6 H) ≠ 0 := by
  have he : x = (0:Shape) + Finsupp.single 0 3 + Finsupp.single 1 6 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) hn)
  intro hz
  exact hh (by simp [hz])

theorem five_left (hx : x∈H.support) (h₀ : x 0=5) (h₁ : x 1=5) (h₂ : x 2=0) (h₃ : x 3=0) :
    iter 0 4 (iter 1 5 H) ≠ 0 := by
  have he : x = Finsupp.single 0 1 + Finsupp.single 0 4 + Finsupp.single 1 5 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) hn)
  intro hz
  exact hh (by simp [hz])

theorem mixed_left (hx : x∈H.support) (h₀ : x 0=5) (h₁ : x 1=4) (h₂ : x 2=1) (h₃ : x 3=0) :
    iter 0 4 (iter 1 4 (pd 2 H)) ≠ 0 := by
  have he : x = Finsupp.single 0 1 + Finsupp.single 0 4 +
      Finsupp.single 1 4 + Finsupp.single 2 1 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) (nonzero_after 2 (by simp) hn))
  rw [iter_one] at hh
  intro hz
  exact hh (by simp [hz])

end Triple
end Aster71.Contact
end
end UnitSlateord6_3

section UnitLBudget
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
theorem to_flat_dvd {α β : k} (hs : topSlope F≤0)
    (h : lineX α^m ∣ tube α β F) : lineX α^m ∣ F := by
  have hi := (linear_shape (show topSlope F≤1 by omega)).1
  have hd := (slope_range F).1.trans hs
  refine lift_dvd (β:=β) hi hd (by decide) ?_
  intro j hj
  rw [show j=0 by omega,iter_zero]
  exact h

def cut (x : Shape) (H : Form k) :=
  iter 0 (x 0) (iter 1 (x 1) (iter 2 (x 2) (iter 3 (x 3) H)))

theorem cut_cost (hn : cut x H ≠ 0) (d : ℕ) :
    altitude d (cut x H) + x.degree*d ≤ altitude d H := by
  unfold cut at *
  have h₁ := iter_source 0 hn
  have h₂ := iter_source 1 h₁
  have h₃ := iter_source 2 h₂
  have v₀ := iter_cost 0 hn d
  have v₁ := iter_cost 1 h₁ d
  have v₂ := iter_cost 2 h₂ d
  have v₃ := iter_cost 3 h₃ d
  simp only [deg_eq,add_mul]
  omega

theorem step_mem (i : Coord) (n : ℕ) (h : x∈(iter i n H).support) :
    x+Finsupp.single i n ∈ H.support := by
  induction n generalizing H with
  | zero => simpa using h
  | succ n ih =>
    rw [iter_next] at h
    have hh := mem_support_iff.mp (ih h)
    rw [coeff_pderiv,add_assoc,←Finsupp.single_add] at hh
    exact mem_support_iff.mpr (left_ne_zero_of_mul hh)

theorem cut_flat (hu : ord x=6) (hm : ∀ y∈H.support, ord y=6 → y.degree≤x.degree)
    (hi : Raw.index H=6) : topSlope (cut x H)≤0 := by
  apply Finset.sup_le
  intro y hy
  unfold cut at hy
  have h := step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
  rw [show y + Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) + Finsupp.single 2 (x 2)
      + Finsupp.single 3 (x 3) = y+x by ext i;fin_cases i <;> simp] at h
  have hl : ord (y+x) ≤ 6 := (Finset.le_sup (f:=fun z : Shape => ord z) h).trans hi.le
  have he : ord (y+x)=6 := by
    rw [ord_eq] at hu hl ⊢
    simp only [Finsupp.add_apply] at hl ⊢
    omega
  have hd := hm _ h he
  rw [map_add Finsupp.degree,deg_eq] at hd
  rw [slope_eq,deg_eq]
  omega

theorem cut_ne (hx : x∈H.support) (hd : x.degree≤16) : cut x H ≠ 0 := by
  have hu : x = (0:Shape) + Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) +
      Finsupp.single 2 (x 2) + Finsupp.single 3 (x 3) := by ext i;fin_cases i <;> simp
  have hn := mem_support_iff.mp hx
  rw [hu] at hn
  rw [deg_eq] at hd
  have he := nonzero_after 0 (by simp;omega) (nonzero_after 1 (by simp;omega)
    (nonzero_after 2 (by simp;omega) (nonzero_after 3 (by simp;omega) hn)))
  intro h
  unfold cut at h
  rw [h] at he
  exact he rfl

theorem two_zero (ht : Clipped.endWeight H≤1) : pd 3 (pd 3 H)=0 := by
  by_contra hz
  obtain ⟨x,hx⟩ := support_nonempty.mpr hz
  have h := step_mem 3 2 (H:=H) (x:=x) hx
  have hl := (Finset.le_sup (f:=Finsupp.weight Clipped.tag) h).trans ht
  rw [Clipped.tag_eq,Finsupp.add_apply,Finsupp.single_eq_same] at hl
  omega

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem budget (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hd : 131071≤d)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤10 →
      ∀ i, lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1441781 ≤ (∑ i,(8-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn d
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have hh := Nat.mul_le_mul_left v.degree hd
  by_cases hl : 11≤v.degree
  · omega
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (12-v.degree)/2
  let val := fun i => min (μ i) 8-(8-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv : R*262144 ≤ (∑ i,(8-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling d _ y hy
  unfold R at hv
  omega
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end UnitLBudget

section UnitSlateord7_9
-- TiltCarry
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

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable [Fintype ι] [CharP k 2130706433]

theorem archive_sliding (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : Sliding χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => payAt m e ξ (μ i)) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
  have h₃ := exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
  have h₄ := exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
  have h₅ := reserve_sliding hM bal ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i => payAt m e ξ (μ i))
    (131071+h) (n+h*a)
  exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg



end Aster71.Bevel
end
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

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


structure Flexible (χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c : ℕ) : Prop where
  meter : Sliding χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateSliding (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ DoubleCut.roofC φ l a w z q₀ r₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.roof_startC φ l a w z q₀ r₀) (DoubleCut.roof_monoC φ l a w z q₀ r₀)
    (fun _ => DoubleCut.roof_finiteC) (fun t _ => hr t)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩



end Aster71.Bevel
end
end UnitSlateord7_9

section UnitSlateord8_16
-- TiltRates
set_option autoImplicit false

section TiltRates
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ trim₀ trim₁ X₀ : ℕ}



variable {M B C J V Z₁ h₀ χ ξ : ℕ}

def atHeight (χ b x y L₁ M B V C J Z₁ h₀ : ℕ) :=
  decide (262144*(C-(1007-h₀)*Z₁) ≤
    B*(credit χ b (mainOrder M) L₁ x y h₀-J)+V*(credit χ b (bonusOrder M) L₁ x y h₀-J) + extraWeight M*(credit χ b (extraOrder M) L₁ x y h₀-J))

/-- Discrete convexity between a height and the last two heights. -/
def Chord (h a b c : ℕ) := (1007-h)*b ≤ a+(1006-h)*c

theorem Chord.high {h a b c a' b' c' : ℕ} (hx : Chord h a b c)
    (hy : Chord h a' b' c') : Chord h (max a a') (max b b') (max c c') := by
  unfold Chord at *
  rcases le_total b b' with he|he
  · rw [max_eq_right he]
    exact hy.trans (Nat.add_le_add (le_max_right ..) (Nat.mul_le_mul_left _ (le_max_right ..)))
  rw [max_eq_left he]
  exact hx.trans (Nat.add_le_add (le_max_left ..) (Nat.mul_le_mul_left _ (le_max_left ..)))

theorem Chord.line {h : ℕ} (x y : ℕ) (hh : h≤1006) :
    Chord h (x+y*(131071+h)) (x+y*(131071+1006)) (x+y*(131071+1007)) := by
  unfold Chord
  have h₀ : 1007-h = 1006-h+1 := by omega
  rw [h₀]
  have h₁ : h+(1006-h) = 1006 := by omega
  nlinarith only [congrArg (fun v : ℕ => v*y) h₁]

theorem Chord.flat {h : ℕ} (x : ℕ) (hh : h≤1006) : Chord h x x x := by
  simpa using Chord.line x 0 hh

theorem baseCredit_chord (χ b M L₁ x y h : ℕ) (hl : 1≤h) (hh : h≤1006) :
    Chord h (baseCredit χ b M L₁ x y h) (baseCredit χ b M L₁ x y 1006) (baseCredit χ b M L₁ x y 1007) := by
  unfold baseCredit
  split
  · exact Chord.flat _ hh
  split
  · exact Chord.flat _ hh
  generalize (if x < y then L₁-b else 0) = g
  unfold enhanced
  dsimp only
  repeat' apply Chord.high
  all_goals split
  all_goals try first | exact Chord.flat _ hh | exact Chord.line _ _ hh
  all_goals rw [min_eq_left (by omega),min_eq_left (by decide),min_eq_left (by decide)]
  all_goals exact Chord.line _ _ hh

theorem credit_chord (χ b M L₁ x y h : ℕ) (hl : 1≤h) (hh : h≤1006) :
    Chord h (credit χ b M L₁ x y h) (credit χ b M L₁ x y 1006) (credit χ b M L₁ x y 1007) := by
  unfold credit
  split
  · exact baseCredit_chord _ _ _ _ _ _ _ hl hh
  apply Chord.high (baseCredit_chord _ _ _ _ _ _ _ hl hh)
  have line (p q : ℕ) : Chord h (p+q*h) (p+q*1006) (p+q*1007) := by
    unfold Chord
    have h₀ : 1007-h=1006-h+1 := by omega
    rw [h₀]
    have h₁ : h+(1006-h)=1006 := by omega
    nlinarith only [congrArg (fun v : ℕ => v*q) h₁]
  exact line _ _

theorem Chord.net {h a b c : ℕ} (hx : Chord h a b c) (hh : h≤1006) (J : ℕ) :
    Chord h (a-J) (b-J) (c-J) := by
  unfold Chord at *
  rw [Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  apply hx.trans
  rw [show 1007-h=1006-h+1 by omega,add_mul,one_mul]
  have hy : (1006-h)*c ≤ (1006-h)*((c-J)+J) := Nat.mul_le_mul_left _ (by omega)
  rw [mul_add] at hy
  omega

def grant (χ b x y L₁ M B V J h : ℕ) :=
  B*(credit χ b (mainOrder M) L₁ x y h-J)+V*(credit χ b (bonusOrder M) L₁ x y h-J) + extraWeight M*(credit χ b (extraOrder M) L₁ x y h-J)

def endCheck (χ b x y L₁ M B V C J Z₁ : ℕ) :=
  let f := grant χ b x y L₁ M B V J
  decide (262144*C ≤ f 1007 ∧ f 1007 ≤ f 1006+262144*Z₁) &&
    atHeight χ b x y L₁ M B V C J Z₁ 0

theorem endCheck_sound {x y : ℕ} (ht : endCheck χ b x y L₁ M B V C J Z₁=true)
    (hs : h₀≤1007) : atHeight χ b x y L₁ M B V C J Z₁ h₀=true := by
  simp only [endCheck,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨ha,hb⟩,hc⟩ := ht
  by_cases hlo : h₀=0
  · rwa [hlo]
  rw [atHeight,decide_eq_true_eq]
  by_cases hhi : h₀=1007
  · rw [hhi,Nat.sub_self,zero_mul,Nat.sub_zero]
    exact ha
  have hh : h₀≤1006 := by omega
  have he (i : ℕ) := (credit_chord χ b i L₁ x y h₀ (by omega) hh).net hh J
  let f := grant χ b x y L₁ M B V J
  have hq : (1007-h₀)*f 1006 ≤ f h₀ + (1006-h₀)*f 1007 := by
    have hm := he (mainOrder M)
    have hn := he (bonusOrder M)
    have ho := he (extraOrder M)
    unfold Chord at hm hn ho
    unfold f grant
    nlinarith only [Nat.mul_le_mul_left B hm,Nat.mul_le_mul_left V hn,Nat.mul_le_mul_left (extraWeight M) ho]
  change f 1007 ≤ f 1006+262144*Z₁ at hb
  change 262144*C ≤ f 1007 at ha
  rw [Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  apply ha.trans
  change f 1007 ≤ f h₀+_
  have hz := Nat.mul_le_mul_left (1007-h₀) hb
  rw [show 1007-h₀=1006-h₀+1 by omega] at hz hq ⊢
  nlinarith only [hz,hq]

def singleRefund (χ b x y L₁ M B V C J Z₁ : ℕ) :=
  if Z₁=0 then atHeight χ b x y L₁ M B V C J Z₁ 0
  else if endCheck χ b x y L₁ M B V C J Z₁=true then true
  else Tests.check (atHeight χ b x y L₁ M B V C J Z₁) 1008

theorem singleRefund_sound {x y : ℕ} (ht : singleRefund χ b x y L₁ M B V C J Z₁=true)
    (hl : L ≤ J) (hs : h₀≤1007) : Pays χ b u L h₀ L₁ x y M B V (C-(1007-h₀)*Z₁) := by
  intro ι _ μ bal
  have hh := bal.1 (mainOrder M)
  have hh' := bal.1 (bonusOrder M)
  have hh₃ := bal.1 (extraOrder M)
  have hpay : atHeight χ b x y L₁ M B V C J Z₁ h₀=true := by
    rw [singleRefund] at ht
    split at ht
    next h =>
      simp only [atHeight,h,mul_zero,tsub_zero,decide_eq_true_eq] at ht ⊢
      exact ht.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (credit_up χ b (mainOrder M) L₁ x y h₀) _)) (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (credit_up χ b (bonusOrder M) L₁ x y h₀) _))) (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (credit_up χ b (extraOrder M) L₁ x y h₀) _)))
    split at ht
    next he => exact endCheck_sound he hs
    exact Tests.checked ht (Nat.lt_succ_of_le hs)
  rw [atHeight,decide_eq_true_eq] at hpay
  exact hpay.trans (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left B (show credit χ b (mainOrder M) L₁ x y h₀-J ≤ ∑ i,(mainOrder M-μ i) by omega))
    (Nat.mul_le_mul_left V (show credit χ b (bonusOrder M) L₁ x y h₀-J ≤ ∑ i,(bonusOrder M-μ i) by omega)))
    (Nat.mul_le_mul_left (extraWeight M) (show credit χ b (extraOrder M) L₁ x y h₀-J ≤ ∑ i,(extraOrder M-μ i) by omega)))

def refundTest (χ b x y L₁ M B V C J Z₁ : ℕ) :=
  singleRefund χ b x y L₁ M B V C J Z₁ || decide (χ=31 ∧ b=11 ∧ M=9 ∧ V=B ∧ Z₁=0 ∧ 262144*C ≤ B*(3145704-J-J))

theorem refund_sound {x y : ℕ} (ht : refundTest χ b x y L₁ M B V C J Z₁=true)
    (hl : L ≤ J) (hs : h₀≤1007) : Pays χ b u L h₀ L₁ x y M B V (C-(1007-h₀)*Z₁) := by
  rw [refundTest,Bool.or_eq_true,decide_eq_true_eq] at ht
  rcases ht with ht|⟨rfl,rfl,rfl,rfl,rfl,hC⟩
  · exact singleRefund_sound ht hl hs
  intro ι _ μ bal
  have hv := bal.2 rfl rfl
  simp only [mul_zero,Nat.sub_zero,show mainOrder 9=9 by decide,show bonusOrder 9=8 by decide,show extraWeight 9=0 by decide,zero_mul,add_zero]
  rw [←Nat.mul_add]
  exact hC.trans (Nat.mul_le_mul_left _ (by omega))

end Aster71.Bevel
end
end
end TiltRates

section TiltMeter
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false


set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
variable {ξ χ : ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ trim₀ trim₁ X₀ : ℕ}

variable {M B C J V ξ χ Z₁ h₀ : ℕ}

def adjust (b u a w _z p _t₀ r₀ L₁ y t j : ℕ) :=
  min (min y (a-b-t))
    (min ((a+4*p-t-w)/3) ((a-b+4*(p-r₀)-(t-j)-(w-u))/3))

def adjustedTest (b u a w z p t₀ r₀ L₀ L₁ t j c : ℕ) :=
  let trim := adjust b u a w z p t₀ r₀ L₁ (a+w-L₀) t j
  let U := a+w-trim
  let v := a-b+(w-u)-(U-L₁)
  decide (L₀ ≤ U ∧ U-L₁≤a-b+(w-u) ∧ v≤trim) &&
    checksFit a w z p trim t && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v (t-j) &&
    rebateTest b u a w z p t₀ r₀ trim v t j c

theorem adjusted_sound (ht : adjustedTest b u a w z p t₀ r₀ L₀ L₁ m j c=true) :
    ∃ U,L₀≤U ∧ bill a w z p U m ≤
      c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j) := by
  unfold adjustedTest at ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨hu,hv,hy⟩,h₁⟩,h₂⟩,h⟩ := ht
  refine ⟨_,hu,?_⟩
  have hm := rebate_sound hy (fit_sound h₁) (fit_sound h₂) h
  rwa [Nat.sub_sub_self hv] at hm

def meterAt (b u a w z p t₀ r₀ L₀ L₁ t j c : ℕ) :=
  if z=w ∧ p=w ∧ t₀=u ∧ r₀=u then
    Flat.testOrder b u a w (a+w-L₀) L₁ t j c
  else adjustedTest b u a w z p t₀ r₀ L₀ L₁ t j c

theorem meterAt_sound (hb : b≤a) (hu : u≤w)
    (ht : meterAt b u a w z p t₀ r₀ L₀ L₁ m j c=true) (hl : L₀ < a+w) :
    ∃ U,L₀≤U ∧ bill a w z p U m ≤
      c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j) := by
  unfold meterAt at ht
  split at ht
  next hh =>
    obtain ⟨hz,hp,ht₀,hr₀⟩ := hh
    subst z p t₀ r₀
    simp only [Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨hz,hx,hy⟩,hc⟩ := ht
    let localY := Flat.localTrim b u a w (a+w-L₀) m
    have hY : localY ≤ a+w-L₀ := min_le_left ..
    have hZ : b+u≤L₁+localY := hz
    refine ⟨a+w-localY,by omega,?_⟩
    have hq := Flat.step_sound (Flat.plain_of hx) (Flat.plain_of hy) hc
    rw [show a+w-localY-L₁=a-b+(w-u)-(localY+L₁-(b+u)) by omega]
    exact hq
  exact adjusted_sound ht

def feeAt (b u a w z p t₀ r₀ L₀ L₁ t j c : ℕ) :=
  if a+w≤L₀ then
    decide (a-b+(w-u)≤L₀-L₁) && bulkTest b u a w z p t₀ r₀ t j c
  else meterAt b u a w z p t₀ r₀ L₀ L₁ t j c

theorem feeAt_sound (ha : b≤a) (hw : u≤w)
    (hf : feeAt b u a w z p t₀ r₀ L₀ L₁ m j c=true) :
    ∃ U,L₀≤U ∧ bill a w z p U m ≤
      c+bill (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j) := by
  unfold feeAt at hf
  split at hf
  next hz =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at hf
    refine ⟨L₀,le_rfl,?_⟩
    rw [bill_full hz,bill_full hf.1]
    exact bulkTest_sound hf.2
  exact meterAt_sound ha hw hf (by omega)

/-- For each contact order we can enlarge the frame locally. The stock used
for the global dimension and the interpolation step keeps its original caps. -/
def slideTest (b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁ : ℕ) :=
  refundTest χ b (L₀-L₁) (a-b+(w-u)) L₁ M B V C J Z₁ &&
  decide (5*ξ≤e ∧ b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  Tests.check (fun j =>
    let test := fun z' p' t' r' => feeAt b u a w z' p' t' r' L₀ L₁
      (payAt m e ξ j) j (δ+C-(B*(mainOrder M-j)+V*(bonusOrder M-j)+extraWeight M*(extraOrder M-j)))
    decide ((B*(mainOrder M-j)+V*(bonusOrder M-j)+extraWeight M*(extraOrder M-j))≤δ+C) &&
    (test z p t₀ r₀ ||
      (decide (p≤w ∧ r₀≤u) && hotTest (a-b) (w-u) (z-t₀) (w-u) m && test z w t₀ u) ||
      (decide (p≤w ∧ r₀≤u ∧ z≤w ∧ t₀≤u) && hotTest (a-b) (w-u) (w-u) (w-u) m && test w w u u)))
    (b+u+1)

theorem slide_sound {L : ℕ} (h : slideTest b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁=true)
    (hl : L ≤ J) (hheight : h₀≤1007) : Sliding χ ξ b u a w z p L₀ t₀ r₀ L₁ m e (δ+(1007-h₀)*Z₁) L h₀ := by
  unfold slideTest at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨he,hξ,ha,hw,hz,hp,hL⟩,ht⟩,h⟩ := h
  refine ⟨hξ,ha,hw,hz,hp,hL,M,B,V,C-(1007-h₀)*Z₁,refund_sound he hl hheight,fun j hj => ?_⟩
  have hx := Tests.checked h (Nat.lt_succ_of_le hj)
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hx
  rcases hx with ⟨hpay,(h₁|⟨⟨⟨h₁,h₂⟩,hh⟩,h₃⟩)|⟨⟨⟨h₁,h₂,h₃,h₄⟩,hh⟩,h₅⟩⟩
  · obtain ⟨U,hu,hc⟩ := feeAt_sound ha hw h₁
    exact ⟨U,z,p,t₀,r₀,hu,le_rfl,le_rfl,le_rfl,le_rfl,hz,hp,hotTest_sound ht,by omega⟩
  · obtain ⟨U,hu,hc⟩ := feeAt_sound ha hw h₃
    exact ⟨U,z,w,t₀,u,hu,le_rfl,h₁,le_rfl,h₂,hz,hw,hotTest_sound hh,by omega⟩
  · obtain ⟨U,hu,hc⟩ := feeAt_sound ha hw h₅
    exact ⟨U,w,w,u,u,hu,h₃,h₁,h₄,h₂,hw,hw,hotTest_sound hh,by omega⟩

end Aster71.Bevel
end
end
end TiltMeter
end UnitSlateord8_16

section UnitLBudgetU
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem budget7 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hd : 131071≤d)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤9 →
      ∀ i, lineX (pin i)^(min (μ i) 7-(7-(11-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1310710 ≤ (∑ i,(7-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn d
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have hh := Nat.mul_le_mul_left v.degree hd
  by_cases hl : 10≤v.degree
  · omega
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (11-v.degree)/2
  let val := fun i => min (μ i) 7-(7-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv : R*262144 ≤ (∑ i,(7-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling d _ y hy
  unfold R at hv
  omega
theorem budget8 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hd : 131071≤d)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤10 →
      ∀ i, lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1441781 ≤ (∑ i,(8-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn d
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have hh := Nat.mul_le_mul_left v.degree hd
  by_cases hl : 11≤v.degree
  · omega
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (12-v.degree)/2
  let val := fun i => min (μ i) 8-(8-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv : R*262144 ≤ (∑ i,(8-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling d _ y hy
  unfold R at hv
  omega
theorem budget9 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hd : 131071≤d)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤11 →
      ∀ i, lineX (pin i)^(min (μ i) 9-(9-(13-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1572852 ≤ (∑ i,(9-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn d
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have hh := Nat.mul_le_mul_left v.degree hd
  by_cases hl : 12≤v.degree
  · omega
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (13-v.degree)/2
  let val := fun i => min (μ i) 9-(9-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv : R*262144 ≤ (∑ i,(9-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling d _ y hy
  unfold R at hv
  omega
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end UnitLBudgetU

section UnitLinearCrop
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.ClipLin
open Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def stripC (a w z r : ℕ) := (Contact.entries a w z).filter (fun x => Banner.tailLin x<r)

def tailBoxC (E : Type) [Field E] (a w z r : ℕ) :=
  restrictSupport E (↑(stripC a w z r) : Set Shape)

theorem strip_memC : x∈stripC a w z r ↔ x.degree≤a ∧ ord x≤w ∧ x 3≤z ∧ Banner.tailLin x<r := by
  rw [stripC,mem_filter,entry,ord_eq]
  omega

theorem tail_memC : F∈tailBoxC E a w z r ↔ ∀ x∈F.support,x∈stripC a w z r :=
  mem_restrictSupport_iff E

theorem tail_monoC (a w z : ℕ) : Monotone (tailBoxC E a w z) := by
  intro r s hrs F hF
  refine tail_memC.mpr fun x hx => ?_
  obtain ⟨hx,hh,hz,ht⟩ := strip_memC.mp (tail_memC.mp hF x hx)
  exact strip_memC.mpr ⟨hx,hh,hz,ht.trans_le hrs⟩

theorem tail_iffC (hn : F≠0) : F∈tailBoxC E a w z r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ endWeight F≤z ∧ widthLin F<r := by
  rw [tail_memC]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight scaleLin y)
    refine ⟨Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).2.1,?_,?_⟩
    · exact Finset.sup_le fun x hx => (tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
    rw [widthLin,weightedTotalDegree,hg]
    exact (strip_memC.mp (h x hx)).2.2.2
  rintro ⟨ha,hw,hz,hr⟩ x hx
  exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hz),
    (highest scaleLin F _ hx).trans_lt hr⟩

instance tail_finite_spaceC : Module.Finite E (tailBoxC E a w z r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeC (E : Type) [Field E] (a w z r : ℕ) :
    finrank E (tailBoxC E a w z r)=(stripC a w z r).card := by
  rw [tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Aster71.ClipLin
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.ClipLin
open Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailC (H : MvPolynomial Coord E) (a w z r : ℕ) :=
  tailBoxC E (a-H.totalDegree) (w-idx H) (z-1) (r-widthLin H)

def tailViewC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z r : ℕ) :=
  (tailBoxC E a w z r).map φ.toLinearMap

instance view_finiteC : Module.Finite E (tailViewC φ a w z r) := by
  unfold tailViewC
  infer_instance

theorem tail_productC (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=1) (hz : 1≤z) :
    H*F ∈ tailBoxC E a w z r ↔ F ∈ residualTailC H a w z r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
    idx,widthLin,endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  simp only [idx,widthLin,endWeight] at ht hu ⊢
  omega

theorem tail_kernelC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=1) (hz : 1≤z)
    (r : ℕ) : tailBoxC E a w z r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailC H a w z r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxC E a w z r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productC hh hb hu ht hz).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productC hh hb hu ht hz).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=1) (hz : 1≤z)
    (r : ℕ) : finrank E (tailViewC φ a w z r)+(stripC (a-H.totalDegree) (w-idx H) (z-1) (r-widthLin H)).card =
      (stripC a w z r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxC E a w z r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz,inj_map_dim _ hx,
    residualTailC,tail_sizeC,tail_sizeC] at hg
  exact hg

end Aster71.ClipLin
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.ClipLin
open Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rowC (a w z q t : ℕ) := (Contact.entries a w z).filter (fun x => Banner.tailLin x+q=t)

theorem row_splitC (a w z q t : ℕ) :
    (stripC a w z (t+1-q)).card=(stripC a w z (t-q)).card+(rowC a w z q t).card := by
  have he : stripC a w z (t+1-q)=stripC a w z (t-q) ∪ rowC a w z q t := by
    ext x
    by_cases hx : x ∈ Contact.entries a w z <;> simp [rowC,stripC,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z : ℕ) :
    Monotone (tailViewC φ a w z) :=
  fun _ _ hrs => Submodule.map_mono (tail_monoC a w z hrs)

theorem view_startC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z : ℕ) :
    tailViewC φ a w z 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iffC he).mp hF).2.2.2
  rw [hz,map_zero]
  exact zero_mem _

def incrementC (a w z b u q t : ℕ) := (rowC a w z 0 t).card-(rowC (a-b) (w-u) (z-1) q t).card

theorem view_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : endWeight H=1) (hz : 1≤z) (t : ℕ) :
    finrank E (tailViewC φ a w z (t+1)) = finrank E (tailViewC φ a w z t)+
      incrementC a w z H.totalDegree (idx H) (widthLin H) t ∧
    (rowC (a-H.totalDegree) (w-idx H) (z-1) (widthLin H) t).card≤(rowC a w z 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoC φ a w z (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumC hp hh hb hu ht hz t
  have h₂ := tail_rank_sumC hp hh hb hu ht hz (t+1)
  have he := row_splitC a w z 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitC,he] at h₂
  unfold incrementC
  omega

def roofC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z t : ℕ) :=
  Banner.palette l (tailViewC φ a w z t)

theorem roof_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z : ℕ) :
    Monotone (roofC φ l a w z) := fun _ _ ht => palette_mono le_rfl (view_monoC φ a w z ht)

theorem roof_startC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z : ℕ) : roofC φ l a w z 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roofC,view_startC] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finiteC : Module.Finite E (roofC φ l a w z t) := palette_finite

theorem roof_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : endWeight H=1) (hz : 1≤z) (l t : ℕ) :
    finrank E (roofC φ l a w z (t+1)) = finrank E (roofC φ l a w z t)+
      (l+1)*incrementC a w z H.totalDegree (idx H) (widthLin H) t := by
  rw [roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz t).1,mul_add]

end Aster71.ClipLin
end
end

noncomputable section
namespace Aster71.ClipLin
open Aster71.Clipped Aster71.Banner Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k E L : Type} [Field k] [Field E] [Field L] [Algebra E L]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {P : Labels k} {a w z l t : ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem project_capC (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ rackC k l a w z) :
    Banner.project k φ P ∈ roofC φ l a w z (w+1) := by
  obtain ⟨hd,hf⟩ := in_rackC.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_memC.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,hz⟩ := entry.mp (mem_box.mp (hf i) _ hx)
  exact strip_memC.mpr ⟨ha,hw,hz,by rw [tail_eqLin];rw [ord_eq] at hw;omega⟩

theorem widen_roof (φ : MvPolynomial Coord E →ₐ[E] L) :
    roofC φ l a w z t ≤ roofLin φ l a w t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine tail_memLin.mpr fun x hx => ?_
  obtain ⟨hd,hw,_,ht⟩ := strip_memC.mp (tail_memC.mp hF _ hx)
  exact strip_memLin.mpr ⟨hd,hw,ht⟩


end Aster71.ClipLin
end

set_option autoImplicit false
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.ClipLinRows
open Aster71.LinearRows
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z : ℕ}

open Contact Biv Koala73.Geometry.Halyard71

def tails (w z t : ℕ) := (sheets w).filter (fun x => x.2.2.1≤z ∧ x.2.1+2*x.2.2.1=t)

theorem slices (a w z q t : ℕ) :
    (ClipLin.rowC a w z q t).card =
      if q≤t then ∑ x ∈ tails w z (t-q),(a+1-prefixDegree x) else 0 := by
  by_cases hq : q≤t
  · rw [ite_eq_left hq]
    let f (x : Shape) := if x 3≤z ∧ Banner.tailLin x+q=t then 1 else 0
    have he : (ClipLin.rowC a w z q t).card = ∑ x ∈ Contact.entries a w w,f x := by
      have hf : ClipLin.rowC a w z q t =
          (Contact.entries a w w).filter (fun x => x 3≤z ∧ Banner.tailLin x+q=t) := by
        ext x
        simp only [ClipLin.rowC,mem_filter,entry,ord_eq]
        constructor <;> intro h <;> omega
      rw [hf,card_filter]
    rw [he,tails,sum_filter]
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    simp_rw [f,Banner.tail_eqLin]
    change ∑ _ ∈ range (a+1-(b+c+d)),(if d≤z ∧ c+2*d+q=t then 1 else 0) =
      (if d≤z ∧ c+2*d=t-q then a+1-(b+c+d) else 0)
    simp [show (c+2*d+q=t)=(c+2*d=t-q) from propext (by omega)]
  · rw [ite_eq_right hq,card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx =>
      hq (by rw [←(mem_filter.mp hx).2];exact Nat.le_add_left ..)

theorem descending {f : ℕ → ℕ} (h : ∀ j<n,2*f j+2*j=k+(n-1)) :
    2*∑ j ∈ range n,f j = n*k := by
  have he : ∑ j ∈ range n,(2*f j+2*j) = ∑ _ ∈ range n,(k+(n-1)) :=
    sum_congr rfl fun j hj => h j (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑ j ∈ range n,j),
    sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
  exact Nat.add_right_cancel he


def bound (z t : ℕ) := min (t/2) z
theorem bound_le (z t : ℕ) : bound z t ≤ z := min_le_right _ _
theorem bound_mul (z t : ℕ) : 2*bound z t ≤ t := by
  unfold bound
  omega
theorem le_bound {d z t : ℕ} (h₀ : d≤z) (h₁ : 2*d≤t) : d≤bound z t := by
  unfold bound
  omega
def length (w z t : ℕ) := min (bound z t+1) (w+bound z t+1-2*t)
def rem (w z t : ℕ) := w+bound z t-2*t
def cut (z t : ℕ) := t-bound z t
def plot (w z t : ℕ) (x : Σ _ : ℕ, ℕ) : Cell :=
  (x.2,t-2*(bound z t-x.1),bound z t-x.1,rem w z t-x.1-x.2)
theorem tails_mem : (b,c,d,s) ∈ tails w z t ↔ b+2*c+3*d+s=w ∧ d≤z ∧ c+2*d=t := by
  rw [tails,mem_filter,sheet_mem]
theorem slices_sum (a w t : ℕ) :
    ∑ x ∈ tails w z t,(a+1-prefixDegree x) =
      ∑ i ∈ range (length w z t), ∑ j ∈ range (rem w z t-i+1),(a+1-(j+cut z t+i)) := by
  symm
  rw [sum_sigma']
  refine sum_bij' (fun x _ => plot w z t x) (fun y _ => ⟨bound z t-y.2.2.1,y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length,rem] at hij
    rw [plot,tails_mem]
    simp only [rem] at *
    have h₀ := bound_le z t
    have h₁ := bound_mul z t
    omega
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [mem_sigma,mem_range,length,rem]
    obtain ⟨h₀,h₁,h₂⟩ := h
    have h₃ := le_bound h₁ (by omega : 2*d≤t)
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length] at hij
    change (⟨bound z t-(bound z t-i),j⟩ : Σ _ : ℕ,ℕ)=⟨i,j⟩
    rw [show bound z t-(bound z t-i)=i by omega]
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [plot,rem,Prod.mk.injEq,true_and]
    obtain ⟨h₀,h₁,h₂⟩ := h
    have h₃ := le_bound h₁ (by omega : 2*d≤t)
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_sigma,mem_range,length] at hij
    change a+1-(j+cut z t+i)=a+1-(j+(t-2*(bound z t-i))+(bound z t-i))
    unfold cut
    have h₁ := bound_mul z t
    omega

def integrated (z h n : ℤ) :=
  6*n*(z+1)*h-3*(z+1+h)*n*(n-1)+n*(n-1)*(2*n-1)
def vol (a w z t : ℕ) :=
  (integrated (rem w z t) (2*(a-cut z t:ℕ)+2-(rem w z t:ℤ)) (length w z t)/12).toNat
theorem families (ha : w≤a) (hn : n≤length w z t) :
    12*((∑ i ∈ range n,∑ j ∈ range (rem w z t-i+1),(a+1-(j+cut z t+i)):ℕ):ℤ) =
      integrated (rem w z t) (2*(a-cut z t:ℕ)+2-(rem w z t:ℤ)) n := by
  induction n with
  | zero => simp [integrated]
  | succ n ih =>
    have hn' := hn
    unfold length at hn'
    have hm : rem w z t + cut z t ≤ a := by have hb := bound_mul z t; unfold rem cut; omega
    have hr : n≤rem w z t := by unfold rem;omega
    have hf : 2*∑ j ∈ range (rem w z t-n+1),(a+1-(j+cut z t+n)) =
        (rem w z t-n+1)*(2*(a-cut z t)+2-rem w z t-n) := by
      refine descending fun j hj => ?_
      omega
    have hg := congrArg (fun y : ℕ => (y:ℤ)) hf
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub hr,Nat.cast_sub (by omega : n≤2*(a-cut z t)+2-rem w z t),
      Nat.cast_sub (by omega : rem w z t≤2*(a-cut z t)+2)] at hg
    rw [sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
    unfold integrated
    linear_combination 6*hg

theorem volume (ha : w≤a) (t : ℕ) :
    ∑ x ∈ tails w z t,(a+1-prefixDegree x)=vol a w z t := by
  rw [slices_sum,vol,←families ha le_rfl,Int.mul_ediv_cancel_left _ (by decide),Int.toNat_natCast]

def count (a w z b u q t : ℕ) :=
  vol a w z t-(if q≤t then vol (a-b) (w-u) (z-1) (t-q) else 0)

theorem count_eq (ha : w≤a) (ht : w-u≤a-b) (q t : ℕ) :
    ClipLin.incrementC a w z b u q t=count a w z b u q t := by
  rw [ClipLin.incrementC,slices,slices,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
    volume ht,count]
def plain (a w z t : ℕ) :=
  let y := rem w z t
  let n := length w z t
  let h := 2*(a-cut z t)+2
  n*(6*(y+1)*(h-y)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12

theorem plain_eq (ha : w ≤ a) (t : ℕ) : plain a w z t = vol a w z t := by
  let y := rem w z t
  let n := length w z t
  let h := 2*(a-cut z t)+2
  have hz : y ≤ h := by unfold h y rem cut bound;omega
  let L := 6*(y+1)*(h-y)+(n-1)*(2*n-1)
  let R := 3*(h+1)*(n-1)
  have hh : (2:ℤ)*(a-cut z t:ℕ)+2-(y:ℤ) = ↑(h-y) := by unfold h at *;omega
  have he : integrated y (↑(h-y:ℕ)) n = (↑(n*L):ℤ)-↑(n*R) := by
    unfold integrated L R
    by_cases hn : n = 0
    · simp [hn]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub hz,Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ 2*n by omega)]
    ring
  change n*(L-R)/12=(integrated y (2*(a-cut z t:ℕ)+2-(y:ℤ)) n/12).toNat
  rw [hh,he,Nat.mul_sub]
  omega

def simple (a w z b u q t : ℕ) :=
  plain a w z t - (if q ≤ t then plain (a-b) (w-u) (z-1) (t-q) else 0)

theorem simple_eq (ha : w≤a) (ht : w-u ≤ a-b) (q : ℕ) :
    simple a w z b u q = count a w z b u q := by
  funext t
  simp only [simple,count,plain_eq ha,plain_eq ht]

end Aster71.ClipLinRows
end
end

set_option autoImplicit false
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

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


variable [Fintype ι] [CharP k 2130706433]
theorem extraClipLin (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 1) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 1 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      ClipLin.incrementC a w z H.totalDegree (Raw.index H) (widthLin (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roofLin φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤1 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := ClipLin.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (ClipLin.roof_startC φ l a w z) (ClipLin.roof_monoC φ l a w z)
    (fun _ => ClipLin.roof_finiteC) (fun t _ => hr t)
    (fun P hP => ClipLin.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,ClipLin.widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Aster71.Bevel
end

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.Swell.Affine.ClipLin
open Aster71.Swell.Affine
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z zc χ : ℕ} {xs : List Node}

def lane (χ : ℕ) : Scheme := ((if χ%2=1 then 31 else 30,0,false),false)
theorem cropRow (i x : ℕ) (xs : List Node) (a w z b u : ℕ) :
    rowSeries (ClipLinRows.simple a w z b u 3) w 5 9 0 i x xs =
    rowSeries (ClipLinRows.simple a w z b u 3) (min w ((w+z)/2)) 5 9 0 i x xs := by
  rw [rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
  symm
  refine sum_subset (fun t ht => ?_) ?_
  · simp only [mem_Ico] at ht ⊢
    omega
  intro t ht hn
  simp only [mem_Ico] at ht hn
  have h₀ : w+ClipLinRows.bound z t+1-2*t = 0 := by have hb := ClipLinRows.bound_le z t; omega
  have hz : ClipLinRows.plain a w z t = 0 := by
    simp only [ClipLinRows.plain,ClipLinRows.length,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
  rw [ClipLinRows.simple,hz,Nat.zero_sub,zero_mul]

def lineChain (χ b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest (lane χ) b u a 0 l e i x || nodeTestF (lane χ) b u a 0 l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest (lane χ) b u a 0 l e i x j y &&
      lineChain χ b u a w l e j y xs

theorem line_march (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : lineChain χ b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer (lane χ) b u a 0 l e s z ∨ OfferF (lane χ) b u a 0 l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [lineChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [lineChain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def MixedLin (χ b u a w l e t r : ℕ) :=
  ∃ (k:ℕ) (y:ℚ), 3*t<4*(k+1) ∧ y<r+1 ∧ (Offer (lane χ) b u a w l e k y ∨ OfferF (lane χ) b u a w l e k y)

def linearPage (χ b u a w l e z i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel (lane χ) b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b ∧ LinearPermit b u a w z) && lineChain χ b u z w l e i x xs

theorem linearPage_basic (h : linearPage χ b u a w l e z i x xs=true) :
    Basics (lane χ) b u a w l e ∧ LinearPermit b u a w z ∧ lineChain χ b u z w l e i x xs=true := by
  rw [linearPage,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩

structure LineCardM (χ b u a w zc l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : ∃ z : ℕ, LinearPermit b u a w z ∧ ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Aster71.ClipLin.incrementC a w zc b u 3 t*r t)≤c ∧
      ∀ t≤w,MixedLin χ b u z 0 l e t (r t)

theorem lineCardM (h : linearPage χ b 6 a w l e z i x xs=true)
    (hs : rowSeries (ClipLinRows.simple a w zc b 6 3) (min w ((w+zc)/2)) 5 9 0 i x xs≤c) :
    LineCardM χ b 6 a w zc l e c := by
  obtain ⟨ha,hp,hc⟩ := linearPage_basic h
  refine ⟨ha,z,hp,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRow,ClipLinRows.simple_eq ha.large ha.residual,
      rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
    simp_rw [ClipLinRows.count_eq ha.large ha.residual]
    exact hs
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := line_march ha.positive hk hc
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩


end Aster71.Swell.Affine.ClipLin
end
end UnitLinearCrop

section UnitSlopeGeometry
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SlopeTrim

open Aster71.Contact Aster71.Bevel Aster71.Banner MvPolynomial Finset Module
open Koala73.Geometry Koala73.Loom
open Layers Raw Census
open scoped Classical
local notation "Coord" => Fin 4

structure FrameBounds where
  degree : ℕ
  index : ℕ
  third : ℕ
  pair : ℕ
  slope : ℕ

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {F H : MvPolynomial Coord E}
  {A : FrameBounds} {ω : Coord → ℕ} {r t : ℕ} {x : Shape}

def FrameBounds.allows (A : FrameBounds) (F : MvPolynomial Coord E) : Prop :=
  F.totalDegree≤A.degree ∧ idx F≤A.index ∧ Clipped.endWeight F≤A.third ∧
    topPair F≤A.pair ∧ topSlope F≤A.slope

def FrameBounds.residual (A : FrameBounds) (H : MvPolynomial Coord E) : FrameBounds :=
  ⟨A.degree-H.totalDegree,A.index-idx H,A.third-Clipped.endWeight H,
    A.pair-topPair H,A.slope-topSlope H⟩

def FrameBounds.cells (A : FrameBounds) :=
  Bevel.tiles A.degree A.index A.third A.pair A.slope

def strip (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :=
  A.cells.filter (fun x => Finsupp.weight ω x<r)

def box (E : Type) [Field E] (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :=
  restrictSupport E (↑(strip A ω r) : Set Shape)

theorem mem_strip : x∈strip A ω r ↔
    x.degree≤A.degree ∧ ord x≤A.index ∧ Finsupp.weight Clipped.tag x≤A.third ∧
    Finsupp.weight DoubleCut.tag x≤A.pair ∧ Finsupp.weight Bevel.slope x≤A.slope ∧
    Finsupp.weight ω x<r := by
  rw [strip,mem_filter,FrameBounds.cells,Bevel.tile,Clipped.tag_eq,DoubleCut.tag_eq,Bevel.slope_eq]
  tauto

theorem mem_box : F∈box E A ω r ↔ ∀ x∈F.support,x∈strip A ω r :=
  mem_restrictSupport_iff E

theorem box_iff (hn : F≠0) :
    F∈box E A ω r ↔ A.allows F ∧ weightedTotalDegree ω F<r := by
  rw [mem_box]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight ω y)
    refine ⟨⟨Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).1,
      Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).2.1,
      Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).2.2.1,
      Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).2.2.2.1,
      Finset.sup_le fun x hx => (mem_strip.mp (h x hx)).2.2.2.2.1⟩,?_⟩
    rw [weightedTotalDegree,hg]
    exact (mem_strip.mp (h x hx)).2.2.2.2.2
  rintro ⟨⟨ha,hw,hz,hp,hs⟩,ht⟩ x hx
  exact mem_strip.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (highest Clipped.tag F _ hx).trans hz,(highest DoubleCut.tag F _ hx).trans hp,
    (highest Bevel.slope F _ hx).trans hs,(highest ω F _ hx).trans_lt ht⟩

theorem box_mono (E : Type) [Field E] (A : FrameBounds) (ω : Coord → ℕ) :
    Monotone (box E A ω) := by
  intro r s hrs F hF
  exact mem_box.mpr fun x hx => by
    obtain ⟨hm,hn⟩ := (Finset.mem_filter.mp (mem_box.mp hF x hx))
    exact Finset.mem_filter.mpr ⟨hm,hn.trans_le hrs⟩

instance box_finite : Module.Finite E (box E A ω r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem box_size (E : Type) [Field E] (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :
    finrank E (box E A ω r)=(strip A ω r).card := by
  rw [box,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

def view (φ : MvPolynomial Coord E →ₐ[E] L) (A : FrameBounds) (ω : Coord → ℕ) (r : ℕ) :=
  (box E A ω r).map φ.toLinearMap

instance view_finite : Module.Finite E (view φ A ω r) := by
  unfold view
  infer_instance

theorem box_product (hh : H≠0) (ha : A.allows H) :
    H*F ∈ box E A ω r ↔ F ∈ box E (A.residual H) ω (r-weightedTotalDegree ω H) := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [box_iff (mul_ne_zero hh he),box_iff he]
  unfold FrameBounds.allows FrameBounds.residual at *
  simp only at *
  unfold idx Clipped.endWeight topPair topSlope at *
  rw [totalDegree_mul_of_isDomain hh he,weight_mul _ hh he,weight_mul _ hh he,
    weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  omega

theorem box_kernel (hp : principal φ H) (hh : H≠0) (ha : A.allows H) :
    box E A ω r ⊓ LinearMap.ker φ.toLinearMap =
      (box E (A.residual H) ω (r-weightedTotalDegree ω H)).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈box E A ω r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(box_product hh ha).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(box_product hh ha).mpr hG,dvd_mul_right _ G⟩

theorem rank_sum (hp : principal φ H) (hh : H≠0) (ha : A.allows H) (r : ℕ) :
    finrank E (view φ A ω r)+(strip (A.residual H) ω (r-weightedTotalDegree ω H)).card =
      (strip A ω r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (box E A ω r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,box_kernel hp hh ha,inj_map_dim _ hx,
    box_size,box_size] at hg
  exact hg

def row (A : FrameBounds) (ω : Coord → ℕ) (q t : ℕ) :=
  A.cells.filter (fun x => Finsupp.weight ω x+q=t)

theorem row_split (A : FrameBounds) (ω : Coord → ℕ) (q t : ℕ) :
    (strip A ω (t+1-q)).card=(strip A ω (t-q)).card+(row A ω q t).card := by
  have he : strip A ω (t+1-q)=strip A ω (t-q) ∪ row A ω q t := by
    ext x
    by_cases hx : x ∈ A.cells <;> simp [row,strip,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_mono (φ : MvPolynomial Coord E →ₐ[E] L) (A : FrameBounds) (ω : Coord → ℕ) :
    Monotone (view φ A ω) := fun _ _ hrs => Submodule.map_mono (box_mono E A ω hrs)

theorem view_start (φ : MvPolynomial Coord E →ₐ[E] L) (A : FrameBounds) (ω : Coord → ℕ) :
    view φ A ω 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((box_iff he).mp hF).2
  rw [hz,map_zero]
  exact zero_mem _

def increment (A B : FrameBounds) (ω : Coord → ℕ) (q t : ℕ) :=
  (row A ω 0 t).card-(row B ω q t).card

theorem view_increment (hp : principal φ H) (hh : H≠0) (ha : A.allows H) (t : ℕ) :
    finrank E (view φ A ω (t+1)) = finrank E (view φ A ω t)+
      increment A (A.residual H) ω (weightedTotalDegree ω H) t := by
  have hm := Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := rank_sum (ω:=ω) hp hh ha t
  have h₂ := rank_sum (ω:=ω) hp hh ha (t+1)
  have he := row_split A ω 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_split,he] at h₂
  unfold increment
  omega

theorem row_order (hp : principal φ H) (hh : H≠0) (ha : A.allows H) (t : ℕ) :
    (row (A.residual H) ω (weightedTotalDegree ω H) t).card ≤ (row A ω 0 t).card := by
  have hm := Submodule.finrank_mono (view_mono φ A ω (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := rank_sum (ω:=ω) hp hh ha t
  have h₂ := rank_sum (ω:=ω) hp hh ha (t+1)
  have he := row_split A ω 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_split,he] at h₂
  omega

def roof (φ : MvPolynomial Coord E →ₐ[E] L) (l : ℕ) (A : FrameBounds) (ω : Coord → ℕ) (t : ℕ) :=
  Banner.palette l (view φ A ω t)

theorem roof_mono (φ : MvPolynomial Coord E →ₐ[E] L) (l : ℕ) (A : FrameBounds) (ω : Coord → ℕ) :
    Monotone (roof φ l A ω) := fun _ _ ht => palette_mono le_rfl (view_mono φ A ω ht)

theorem roof_start (φ : MvPolynomial Coord E →ₐ[E] L) (l : ℕ) (A : FrameBounds) (ω : Coord → ℕ) :
    roof φ l A ω 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roof,view_start] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finite {l : ℕ} : Module.Finite E (roof φ l A ω t) := palette_finite

theorem roof_increment (hp : principal φ H) (hh : H≠0) (ha : A.allows H) (l t : ℕ) :
    finrank E (roof φ l A ω (t+1)) = finrank E (roof φ l A ω t)+
      (l+1)*increment A (A.residual H) ω (weightedTotalDegree ω H) t := by
  rw [roof,roof,palette_dim,palette_dim,view_increment hp hh ha t,mul_add]

end Aster71.SlopeTrim
end

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Aster71.SlopeTrim
open Finset
open scoped Classical

def omitted (m y : ℕ) :=
  let n := min (m+1) y
  n*(2*y+1-n)/2

theorem twice_omit (m y : ℕ) :
    2*(∑ j ∈ range (m+1),(y-(m-j))) =
      min (m+1) y*(2*y+1-min (m+1) y) := by
  let n := min (m+1) y
  have href : ∑ j ∈ range (m+1),(y-(m-j))=∑ j ∈ range (m+1),(y-j) := by
    simpa using sum_range_reflect (fun j => y-j) (m+1)
  rw [href]
  have hs : ∑ j ∈ range (m+1),(y-j)=∑ j ∈ range n,(y-j) := by
    symm
    refine sum_subset (range_mono (min_le_left ..)) ?_
    intro j hj hn
    simp only [mem_range,not_lt,n] at hj hn
    omega
  rw [hs]
  exact Aster71.DoubleCut.descending (n:=n) fun j hj => by have hn : n≤y := min_le_right ..; omega

theorem omit_eq (m y : ℕ) :
    ∑ j ∈ range (m+1),(y-(m-j))=omitted m y := by
  rw [omitted,←twice_omit,Nat.mul_comm,Nat.mul_div_cancel _ (by decide)]

/-- Six times the omitted column count up to a row-position cutoff. -/
def lossNumerator (m y : ℕ) :=
  let n := min m y
  n*(n+1)*(3*y+1-n)+3*(m-n)*y*(y+1)

theorem loss_cast (m y : ℕ) :
    (lossNumerator m y : ℤ)=
      let n : ℤ := ↑(min m y)
      n*(n+1)*(3*(y:ℤ)+1-n)+3*((m:ℤ)-n)*y*(y+1) := by
  unfold lossNumerator
  have hm : min m y≤m := min_le_left ..
  have hy : min m y≤3*y+1 := (min_le_right ..).trans (by omega)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_sub hy,Nat.cast_ofNat,Nat.cast_one]

theorem loss_prefix (m y : ℕ) :
    lossNumerator m y=6*∑ i ∈ range m,omitted i y := by
  induction m with
  | zero => simp [lossNumerator]
  | succ m ih =>
    rw [sum_range_succ,mul_add,←ih]
    apply Nat.cast_injective (R:=ℤ)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,loss_cast]
    have h₀ := twice_omit m y
    rw [omit_eq] at h₀
    have ht := congrArg (fun x : ℕ => (x:ℤ)) h₀
    have hy : min (m+1) y≤2*y+1 := (min_le_right ..).trans (by omega)
    simp only [Nat.cast_mul,Nat.cast_sub hy,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at ht
    by_cases h : m<y
    · rw [min_eq_left (by omega : m+1≤y),min_eq_left h.le] at *
      simp only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] at *
      linear_combination -3*ht
    · have hm := Nat.le_of_not_gt h
      rw [min_eq_right (by omega : y≤m+1),min_eq_right hm] at *
      simp only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] at *
      linear_combination -3*ht

def lossInterval (lo hi y : ℕ) :=
  (lossNumerator hi y-lossNumerator lo y)/6

theorem loss_interval (lo hi y : ℕ) (h : lo≤hi) :
    ∑ i ∈ Ico lo hi,omitted i y=lossInterval lo hi y := by
  unfold lossInterval
  rw [loss_prefix,loss_prefix,←Nat.mul_sub,Nat.mul_comm 6,Nat.mul_div_cancel _ (by decide)]
  have hsum := sum_range_add_sum_Ico (omitted · y) h
  omega

end Aster71.SlopeTrim

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.SlopeTrim
open Aster71.Contact Aster71.Biv Finset Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable {a w z p y q t : ℕ} {ω : Coord → ℕ}

def bareRow (a w z p : ℕ) (ω : Coord → ℕ) (q t : ℕ) :=
  (Hinge.pool a w z p).filter (fun x => Finsupp.weight ω x+q=t)

def removedRow (a w z p y : ℕ) (ω : Coord → ℕ) (q t : ℕ) :=
  (bareRow a w z p ω q t).filter (fun x => a+w-y < Finsupp.weight Bevel.slope x)

def sourceCells (w z p : ℕ) (mark : ℕ → ℕ → ℕ) (q t : ℕ) :=
  (sheets w).filter (fun x => x.2.2.1≤z ∧ x.2.1+x.2.2.1≤p ∧ mark x.2.1 x.2.2.1+q=t)

theorem sourceCells_mem {mark : ℕ → ℕ → ℕ} {j c d s : ℕ} :
    (j,c,d,s)∈sourceCells w z p mark q t ↔
      j+2*c+3*d+s=w ∧ d≤z ∧ c+d≤p ∧ mark c d+q=t := by
  rw [sourceCells,mem_filter,sheet_mem]

def cellLoss (y : ℕ) (x : Cell) :=
  y-(x.2.1+2*x.2.2.1+x.2.2.2)

theorem sum_ge (n m : ℕ) :
    ∑ i ∈ range n,(if m ≤ i then 1 else 0)=n-m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    split <;> omega

theorem removedRow_eq (ha : w≤a) (hy : y≤a-w)
    {mark : ℕ → ℕ → ℕ}
    (hmark : ∀ i j c d,Finsupp.weight ω (vec i j c d)=mark c d) :
    (removedRow a w z p y ω q t).card =
      ∑ x ∈ sourceCells w z p mark q t,cellLoss y x := by
  let f (x : Shape) := if x 3≤z ∧ x 2+x 3≤p ∧ Finsupp.weight ω x+q=t ∧
    a+w-y < Finsupp.weight Bevel.slope x then 1 else 0
  have he : removedRow a w z p y ω q t =
      (Contact.entries a w w).filter (fun x => x 3≤z ∧ x 2+x 3≤p ∧ Finsupp.weight ω x+q=t ∧
        a+w-y < Finsupp.weight Bevel.slope x) := by
    ext x
    simp only [removedRow,bareRow,mem_filter,Hinge.inside,entry,ord_eq]
    constructor <;> intro h <;> omega
  have hcard : (removedRow a w z p y ω q t).card =
      ∑ x ∈ Contact.entries a w w,f x := by
    rw [he,card_filter]
  rw [hcard,sourceCells,sum_filter]
  refine sheet_transfer a w _ _ fun j c d s h => ?_
  have hs (i : ℕ) : Finsupp.weight Bevel.slope (vec i j c d)=i+2*(j+c+d) := by
    rw [Bevel.slope_eq,deg_eq]
    simp [vec]
    omega
  simp only [f,hmark,hs]
  change (∑ i ∈ range (a+1-(j+c+d)),
      if d≤z ∧ c+d≤p ∧ mark c d+q=t ∧ a+w-y < i+2*(j+c+d) then 1 else 0) =
      if d≤z ∧ c+d≤p ∧ mark c d+q=t then y-(c+2*d+s) else 0
  by_cases hq : d≤z ∧ c+d≤p ∧ mark c d+q=t
  · have hw : 2*(j+c+d)≤a+w-y := by omega
    have hr (i : ℕ) : (a+w-y < i+2*(j+c+d))=((a+w-y-2*(j+c+d))+1 ≤ i) :=
      propext (by omega)
    simp only [←and_assoc,hq,true_and,hr,ite_true,sum_ge]
    omega
  · have hz (i : ℕ) : ¬(d≤z ∧ c+d≤p ∧ mark c d+q=t ∧ a+w-y < i+2*(j+c+d)) :=
      fun h => hq ⟨h.1,h.2.1,h.2.2.1⟩
    simp [hq,hz]

theorem row_slope_sub (ha : w≤a) (hy : y≤a-w)
    {mark : ℕ → ℕ → ℕ}
    (hmark : ∀ i j c d,Finsupp.weight ω (vec i j c d)=mark c d) :
    (row ⟨a,w,z,p,a+w-y⟩ ω q t).card = (bareRow a w z p ω q t).card -
      ∑ x ∈ sourceCells w z p mark q t,cellLoss y x := by
  rw [←removedRow_eq ha hy hmark]
  have hpart : bareRow a w z p ω q t=
      row ⟨a,w,z,p,a+w-y⟩ ω q t ∪ removedRow a w z p y ω q t := by
    ext x
    by_cases hs : Finsupp.weight Bevel.slope x≤a+w-y
    · simp only [row,FrameBounds.cells,Bevel.tiles,removedRow,bareRow,mem_union,mem_filter,
        hs,not_lt.mpr hs,true_and,and_false,or_false]
      tauto
    · simp only [row,FrameBounds.cells,Bevel.tiles,removedRow,bareRow,mem_union,mem_filter,
        hs,lt_of_not_ge hs,false_and,and_false,false_or,and_true]
  have hdis : Disjoint (row ⟨a,w,z,p,a+w-y⟩ ω q t) (removedRow a w z p y ω q t) := by
    rw [disjoint_left]
    intro x h₁ h₂
    simp only [row,FrameBounds.cells,Bevel.tiles,removedRow,bareRow,mem_filter] at h₁ h₂
    omega
  conv => rhs; lhs; rw [hpart,card_union_of_disjoint hdis]
  omega

end Aster71.SlopeTrim
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.SlopeTrim

open Aster71.Contact Aster71.Bevel Aster71.Banner MvPolynomial Finset Module
open Layers Raw Census Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a w z q₀ l L₀ L₁ Lmax : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {φ : MvPolynomial Coord E →ₐ[E] L} {P : Labels k} {ω : Coord → ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "AB" => FrameBounds.mk a w z q₀ Lmax

theorem base_slope (H : Form k) : topSlope (toE H)=topSlope H := by
  unfold topSlope weightedTotalDegree
  rw [Raw.base_support]

theorem base_pair (H : Form k) : Bevel.topPair (toE H)=Bevel.topPair H := by
  unfold Bevel.topPair weightedTotalDegree
  rw [Raw.base_support]

theorem project_slope (hP : P∈shelf k l a w z q₀ L₀) (hL : L₀≤Lmax)
    (hw : ∀ x : Shape,Finsupp.weight ω x≤ord x) :
    Banner.project k φ P∈roof φ l AB ω (w+1) := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply mem_box.mpr
  intro x hx
  rw [Raw.base_support] at hx
  have h := Bevel.tile.mp (Bevel.member.mp (hf i) _ hx)
  exact mem_strip.mpr ⟨h.1,h.2.1,(Clipped.tag_eq x).le.trans h.2.2.1,
    (DoubleCut.tag_eq x).le.trans h.2.2.2.1,
    (Bevel.slope_eq x).le.trans (h.2.2.2.2.trans hL),
    Nat.lt_succ_of_le ((hw x).trans h.2.1)⟩

theorem widen_double {r t : ℕ} :
    roof φ l AB (DoubleCut.rate r) t ≤ DoubleCut.roofC φ l a w z q₀ r t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine DoubleCut.tail_memC.mpr fun x hx => ?_
  obtain ⟨ha,hw,hz,hp,_,ht⟩ := mem_strip.mp (mem_box.mp hF x hx)
  exact DoubleCut.strip_memC.mpr ⟨ha,hw,(Clipped.tag_eq x).symm.le.trans hz,
    (DoubleCut.tag_eq x).symm.le.trans hp,ht⟩

theorem widen_linear {t : ℕ} :
    roof φ l AB Banner.scaleLin t ≤ Banner.roofLin φ l a w t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine Banner.tail_memLin.mpr fun x hx => ?_
  obtain ⟨ha,hw,_,_,_,ht⟩ := mem_strip.mp (mem_box.mp hF x hx)
  exact Banner.strip_memLin.mpr ⟨ha,hw,ht⟩

theorem rate_ord (r : ℕ) (x : Shape) :
    Finsupp.weight (DoubleCut.rate r) x≤ord x := by
  change DoubleCut.mark r x≤ord x
  rw [DoubleCut.mark_eq,ord_eq]
  split <;> omega

theorem linear_ord (x : Shape) : Finsupp.weight Banner.scaleLin x≤ord x := by
  change Banner.tailLin x≤ord x
  rw [Banner.tail_eqLin,ord_eq]
  omega

theorem span_two (H : MvPolynomial Coord E) :
    weightedTotalDegree (DoubleCut.rate 2) H=2*topPair H := by
  have hmark (x : Shape) : Finsupp.weight (DoubleCut.rate 2) x=2*Finsupp.weight DoubleCut.tag x := by
    change DoubleCut.mark 2 x=_
    rw [DoubleCut.mark_eq,DoubleCut.tag_eq,if_pos rfl]
    omega
  by_cases he : H=0
  · subst H
    simp [topPair,weightedTotalDegree]
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    rw [hmark]
    exact Nat.mul_le_mul_left 2 (highest DoubleCut.tag H x hx)
  obtain ⟨x,hx,heq⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr he)
    (fun y => Finsupp.weight DoubleCut.tag y)
  have hb := highest (DoubleCut.rate 2) H x hx
  rw [hmark,←heq] at hb
  exact hb

variable {F H R : Form k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {π : Labels k →ₗ[k] Labels k}
  {χ ξ t₀ r₀ m e δ c : ℕ} {bdr : ℕ → ℕ}
variable [Fintype ι] [CharP k 2130706433]

theorem weighted_sliding (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H≤r₀)
    (hp₀ : topPair H=r₀ ∨ w-Raw.index H≤q₀-r₀) (hS : topSlope H=L₁)
    (hL : L₀≤Lmax) (hω : ∀ x : Shape,Finsupp.weight ω x≤ord x)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      increment AB (FrameBounds.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l AB ω (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS.le⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hf₀ : FrameBounds.allows AB (toE H) := by
    unfold FrameBounds.allows
    dsimp only
    rw [base_degree,base_index,DoubleCut.base_top,base_pair,base_slope,hZ,hS]
    exact ⟨hM.meter.size,hM.meter.width,hM.meter.cap,hQ.trans hM.meter.joint,hM.meter.sloped.trans hL⟩
  have hr (t : ℕ) := roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) hp₀ (Or.inl hS) store_le
    (roof_start φ l AB ω) (roof_mono φ l AB ω)
    (fun _ => roof_finite) (fun t _ => hr t)
    (fun P hP => project_slope (palette_mono le_rfl stock_le (store_le hP)) hL hω) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Aster71.SlopeTrim
end
end UnitSlopeGeometry
