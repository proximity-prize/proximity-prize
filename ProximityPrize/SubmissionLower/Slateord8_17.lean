import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.Arc024
import ProximityPrize.SubmissionLower.BevelSieve
set_option linter.all false
set_option Elab.async false

section AgMerge_Slateord6_19
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Φ : Type} [Field Φ] [Algebra E Φ] {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {U V : Polynomial Φ} {y₀ : Coord → E} {ζ : Φ}


def supplement (m e v j : ℕ) := m + v*(j-9)-e*j

theorem excess_count {L : ℕ} (hs : (∑ i ∈ J, μ i)+δ=L+γ)
    (hr : (∑ i ∈ J,(min (μ i) 9-3))+4*d ≤ L)
    (hc : J.card=178353) (hd : d+γ=178353) (h₀ : 131071≤d) :
    36449 ≤ (∑ i∈J,(μ i-9))+δ := by
  have hsum : (∑ i∈J,μ i) ≤ (∑ i∈J,(μ i-9))+(∑ i∈J,(min (μ i) 9-3))+∑ _i∈J,(3:ℕ) := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by omega)
  rw [sum_const,hc,smul_eq_mul] at hsum
  omega

theorem credit_total {L : ℕ} (hs : (∑ i ∈ J, μ i)+δ=L+γ)
    (hr : 36449 ≤ (∑ i∈J,(μ i-9))+δ)
    (hb : b+e*(L+γ)=m*J.card+h*a+v*36449)
    (hv : v≤e) :
    b+(e-v)*δ ≤ h*a+∑ i∈J, supplement m e v (μ i) := by
  have hsum : (∑ _i∈J,m)+(∑ i∈J,v*(μ i-9)) ≤
      (∑ i∈J,supplement m e v (μ i))+∑ i∈J,e*μ i := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold supplement;omega)
  rw [sum_const,smul_eq_mul,mul_comm J.card,←mul_sum,←mul_sum] at hsum
  have hh := Nat.mul_le_mul_left v hr
  rw [mul_add] at hh
  rw [←hs,mul_add] at hb
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right δ hv
  omega

theorem credit_contra {y q₀ r₀ : ℕ}
    (hb : b+(e-v)*δ ≤ h*a+y)
    (hf : h*(a-i)+y≤q₀) (ht : q₀+r<b+(g+ε*δ)*r₀)
    (hj : g*r₀+h*i≤r) (hi : ε*r₀≤e-v) : False := by
  rw [add_mul,mul_right_comm ε] at ht
  have h₁ := Nat.mul_le_mul_right δ hi
  have h₂ : h*a≤h*(a-i)+h*i := by
    rw [←mul_add]
    exact Nat.mul_le_mul_left h (by omega)
  omega

variable {σ : ι → ℕ}
namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem cancel_paid (hl : Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
    (hd : D≠0) (hz : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ layer (archive pin msg (fun i=>σ i) H D (S.swap l) l a w d b) H l a w d b r)
    (hb : b+(e-v)*δ ≤ D.natDegree*a+∑ j∈J,σ j)
    (hx : x.degree≤n) (h₁ : g*x.degree+D.natDegree*i≤r) (h₂ : ε*x.degree≤e-v) :
    (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0 := by
  by_contra he
  have ht := trial_height hl.depth hx
    (hl.height_all ctx.degree ctx.reach (by rw [locator_degree,ctx.count])) hp.2 z i he
  have hg := label_grid hp.1 z i
  have hv := pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp.1 i
  have hu (j) (hj:j∈J) : localX (pin j)^(σ j) ∣
      (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x := by
    obtain ⟨G,hG⟩ := hg j
    exact trial_grid hl.depth hx
      (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
  exact credit_contra hb (trial_roots hd ctx.inj hs he hu hv) ht h₁ h₂

theorem here_paid (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ layer (archive pin msg (fun i=>σ i) H D (S.swap l) l a w d b) H l a w d b r)
    (hb : b+(e-v)*δ ≤ D.natDegree*a+∑ j∈J,σ j)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e-v) :
    Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)) := by
  obtain ⟨A,Q,hl⟩ := ctx.lift hh he j
  refine hl.local_order hz ctx.regular hφ (deep_iff.mpr fun x hx => ?_)
  have hu := Nat.le_of_lt_succ hx
  exact ctx.cancel_paid hl hd hz' hs hc hr hp hb hu
    ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
    ((Nat.mul_le_mul_left ε hu).trans h₂)
theorem triangle_paid (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hb : b+(e-v)*δ ≤ D.natDegree*a+∑ j∈J,σ j)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e-v) :
    towerSpace φ pin msg (fun i=>σ i) H D (S.swap l) l a w d b r ≤
      touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨T,hT,rfl⟩
  rw [SetLike.mem_coe,touch_iff,label_coeff,germ_iff]
  exact ctx.here_paid hz hφ hh he hd hz' hs hc hr hT hb h₁ h₂

end Hit
end Aster71.Sprig
end
end AgMerge_Slateord6_19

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
  ∀ M, M*178353 ≤ (∑ i, (M-μ i)) + L

theorem unmarked [CharP k 2130706433] [Fintype ι] (hi : Function.Injective pin)
    {P : Polynomial k} (hp : P.natDegree ≤ d) {J : Finset ι}
    (hs : ∀ i ∈ J, P.eval (pin i) = msg i) (hc : J.card=178353)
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
    if χ = 5 ∧ M = 7 then 1441783 else (M-1)*178353+2*131071
  else if M = 8 then
    if χ = 2 then 1572854
    else if χ = 3 then 1463331
    else if b ≤ 10 then 1441783 else 0
  else if M = 9 then
    if χ = 3 ∨ χ = 5 then 1678195
    else if χ = 0 then 1594402 else 0
  else 0

def enhanced (χ b M g h : ℕ) :=
  let d := 131071+h
  max (if χ<20 then M*178353 else 0)
    (max (if 2≤M ∧ M≤7 then (M-1)*178353+2*d else 0)
    (max (if M=8 ∧ b≤10 then 262144+9*d else 0)
    (max (if 4≤g ∧ b-3≤M ∧ b≤13 then 262144+(b-1)*d else 0)
    (max (if M=9 ∧ b=12 ∧ (3≤g ∨ χ=25) then min (262144+178353+9*d) (178353+11*d) else 0)
    (max (if M=8 ∧ χ%10=1 then 262144+10*d else 0)
    (max (if M=9 ∧ χ%10=3 then 2*262144+5*178353+2*d else 0)
    (max (if M=9 ∧ χ%10=0 then 6*178353+4*d else 0)
    (max (if 5≤g ∧ b-4≤M then 262144+(b-1)*d else 0)
    (max (if 6≤g ∧ b-5≤M then 262144+b*d else 0)
    (max (if 5≤g ∧ b-2≤M ∧ b≤12 then 262144+b*d else 0)
    (if g=6 ∧ b-1≤M ∧ b≤11 then 2*262144+b*d else 0)))))))))))

def spill (χ b M g : ℕ) :=
  let u := if χ≤31 then 6 else 7
  max (if χ%2=1 then M*178353 else 0)
    (max (if u≤g+1 ∧ b<M+g then 262144+(b+g-u)*131071 else 0)
      (if u=6 ∧ 4≤g ∧ b≤13 ∧ b≤M+3 then 262144+(b-1)*131071 else 0))

def credit (χ b M L₁ x y h : ℕ) :=
  if χ < 10 then quota χ b M else if 30≤χ then spill χ b M (if x<y then L₁-b else 0) else enhanced χ b M (if x < y then L₁-b else 0) h

theorem credit_up (χ b M L₁ x y h : ℕ) :
    credit χ b M L₁ x y 0 ≤ credit χ b M L₁ x y h := by
  unfold credit
  split
  · exact le_rfl
  split
  · exact le_rfl
  generalize (if x < y then L₁-b else 0) = g
  unfold enhanced
  dsimp only
  repeat' apply max_le_max
  all_goals split <;> first | exact le_rfl | gcongr <;> omega

def Savings [Fintype ι] (χ b _u L _h L₁ x y : ℕ) (μ : ι → ℕ) :=
  ∀ M, credit χ b M L₁ x y _h ≤ (∑ i,(M-μ i)) + L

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
    ∀ j ≤ b+u, ∃ U, L₀≤U ∧
    bill a w z q₀ U (payAt m e ξ j) + v*(M-j) + V*(8-j) ≤ δ + r +
      bill (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (payAt m e ξ j-j)

variable [Fintype ι] {δ L Ht : ℕ}
theorem reserve_sliding [CharP k 2130706433] (h : Sliding χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
    (bal : Savings χ H.totalDegree (Raw.index H) L Ht L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => payAt m e ξ (μ i)) H a w z q₀ L₀ d n) := by
  obtain ⟨M,v,V,r,cap,fee⟩ := h.localFee
  choose U hu hfee using fun i => fee (μ i) (contact_bound hH (hp i).divides)
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (U i-L₁) (payAt m e ξ (μ i))
  let T (i : ι) := Image (pin i) (payAt m e ξ (μ i)) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (U i-L₁) (payAt m e ξ (μ i))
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
  obtain ⟨u,hcap,hb⟩ := h.high
  have hf (i : ι) : finrank k ((stock k a w z q₀ L₀ d n).map (f i)) +
      (v*(M-μ i)+V*(8-μ i)) ≤ δ+r := by
    have hv := payAt_le h.limit m (μ i)
    have hcut : stock k a w z q₀ L₀ d n ≤ frame k a w z q₀ (U i) := by
      intro F hF
      obtain ⟨hs,hx⟩ := caps.mp (stock_le hF)
      exact caps.mpr ⟨hs,WeightCap.mono hx (hu i)⟩
    have hh' := modTest_boundC (H:=H) hh
      h.size h.width h.cap h.joint (h.sloped.trans (hu i)) (hp i) hb (show payAt m e ξ (μ i)-μ i ≤ u by omega)
      (stock k a w z q₀ L₀ d n) hcut
    have hl := hfee i
    unfold f
    omega
  have hsum := sum_le_sum (s:=univ) (fun i _ => hf i)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
  have bound := cap bal
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)

end Aster71.Bevel
end
