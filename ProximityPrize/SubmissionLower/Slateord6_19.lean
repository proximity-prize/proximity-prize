import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.BevelRank
import ProximityPrize.SubmissionLower.Arc024
import ProximityPrize.SubmissionLower.BevelQuartic
import ProximityPrize.SubmissionLower.DoubleTangent

set_option linter.all false
set_option Elab.async false

section UnitSlateord6_19
-- SlopeCharge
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
    (hc : J.card=178315) (hd : d+γ=178315) (h₀ : 131071≤d) :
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
end UnitSlateord6_19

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
  ∀ M, M*178315 ≤ (∑ i, (M-μ i)) + L

theorem unmarked [CharP k 2130706433] [Fintype ι] (hi : Function.Injective pin)
    {P : Polynomial k} (hp : P.natDegree ≤ d) {J : Finset ι}
    (hs : ∀ i ∈ J, P.eval (pin i) = msg i) (hc : J.card=178315)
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
    if χ = 5 ∧ M = 7 then 1441783 else (M-1)*178324+2*131071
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
  max (if b=11 ∧ χ%10=0 ∧ L₁=12 ∧ M=9 then 618832+8*d else 0) (max (if b=11 ∧ χ%10=0 ∧ L₁=11 ∧ M=9 then 6*178324+83810+4*d else 0) (max (if χ=18 ∧ M=9 then 1416006+2*d else 0)
    (max (if χ=17 ∧ M=9 then min (262144+178324+9*d) (178324+11*d) else 0)
    (max (if χ=17 ∧ M=10 then 524286+10*d else 0)
    (max (if b=8 ∧ M=8 then 6*178324+3*d else 0) (max (if b=9 ∧ χ=26 ∧ M=8 then 6*178324+3*d else 0)
    (max (if b=9 ∧ χ=27 ∧ M=7 then 262144+9*d else 0)
    (max (if b=10 ∧ χ=26 ∧ M=10 then 524288+10*d else 0)
    (max (if b=10 ∧ χ=26 ∧ M=8 then 524286+8*d else 0)
    (max (if b=10 ∧ χ=27 ∧ M=9 then 524288+9*d else 0)
    (max (if b=10 ∧ χ=28 ∧ M=8 then 262144+10*d else 0)
    (max (if b=10 ∧ χ=28 ∧ M=9 then 3*178324+83810+8*d else 0)
    (max (if b=10 ∧ χ=29 ∧ M=10 then 524288+10*d else 0)
    (max (if b=10 ∧ χ=29 ∧ M=9 then 3*178324+83810+8*d else 0)
    (max (if b=10 ∧ χ=29 ∧ M=8 then 6*178324+3*d else 0)
    (max (if b=12 ∧ g=3 ∧ χ=14 ∧ M=10 then 524286+10*d else 0)
    (max (if b=12 ∧ g=3 ∧ χ=16 ∧ M=9 then 524286+9*d else 0)
    (max (if χ<20 then M*178324 else 0)
    (max (if 2≤M ∧ M≤7 then (M-1)*178324+2*d else 0)
    (max (if M=8 ∧ b≤10 then 262144+9*d else 0)
    (max (if 4≤g ∧ b-3≤M ∧ b≤13 then 262144+(b-1)*d else 0)
    (max (if M=9 ∧ b=12 ∧ (3≤g ∨ χ=25) then min (262144+178324+9*d) (178324+11*d) else 0)
    (max (if M=8 ∧ χ%10=1 then 262144+10*d else 0)
    (max (if M=9 ∧ χ%10=3 then 2*262144+5*178324+2*d else 0)
    (max (if M=9 ∧ χ%10=0 then 6*178324+4*d else 0)
    (max (if 5≤g ∧ b-4≤M then 262144+(b-1)*d else 0)
    (max (if 6≤g ∧ b-5≤M then 262144+b*d else 0)
    (max (if 5≤g ∧ b-2≤M ∧ b≤12 then 262144+b*d else 0)
    (if g=6 ∧ b-1≤M ∧ b≤11 then 2*262144+b*d else 0)))))))))))))))))))))))))))))

def spill (χ b M g : ℕ) :=
  let u := if χ≤31 then 6 else 7
  max (if u=6 ∧ b≤11 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0) (max (if χ%2=1 then M*178315 else 0)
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
    (hn : altitude (131071+D.natDegree) H ≤ n ∧
      altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n+96*131071)
    (hg : debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c +
      (l+1)*Banner.sliverAmt a H.totalDegree w (Raw.index H) n (altitude (131071+D.natDegree) H) <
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
  exact Aster71.Banner.paidSliver (l+1) a n L h δ c (Banner.sliverAmt a b w u n L) _ _ _ _ _ _
    (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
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
  whole : L≤limitAt (131071+h) L m e ∧ L+131071*(a-b)≤limitAt (131071+h) L m e+96*131071
  extra : debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c +
    (l+1)*Banner.sliverAmt a b w u (limitAt (131071+h) L m e) L <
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
  decide (262144*(C-(1049-h₀)*Z₁) ≤
    B*(credit χ b (mainOrder M) L₁ x y h₀-J)+V*(credit χ b (bonusOrder M) L₁ x y h₀-J) + extraWeight M*(credit χ b (extraOrder M) L₁ x y h₀-J))

/-- Discrete convexity between a height and the last two heights. -/
def Chord (h a b c : ℕ) := (1049-h)*b ≤ a+(1048-h)*c

theorem Chord.high {h a b c a' b' c' : ℕ} (hx : Chord h a b c)
    (hy : Chord h a' b' c') : Chord h (max a a') (max b b') (max c c') := by
  unfold Chord at *
  rcases le_total b b' with he|he
  · rw [max_eq_right he]
    exact hy.trans (Nat.add_le_add (le_max_right ..) (Nat.mul_le_mul_left _ (le_max_right ..)))
  rw [max_eq_left he]
  exact hx.trans (Nat.add_le_add (le_max_left ..) (Nat.mul_le_mul_left _ (le_max_left ..)))

theorem Chord.line {h : ℕ} (x y : ℕ) (hh : h≤1048) :
    Chord h (x+y*(131071+h)) (x+y*(131071+1048)) (x+y*(131071+1049)) := by
  unfold Chord
  have h₀ : 1049-h = 1048-h+1 := by omega
  rw [h₀]
  have h₁ : h+(1048-h) = 1048 := by omega
  nlinarith only [congrArg (fun v : ℕ => v*y) h₁]

theorem Chord.flat {h : ℕ} (x : ℕ) (hh : h≤1048) : Chord h x x x := by
  simpa using Chord.line x 0 hh

theorem baseCredit_chord (χ b M L₁ x y h : ℕ) (hl : 1≤h) (hh : h≤1048) :
    Chord h (baseCredit χ b M L₁ x y h) (baseCredit χ b M L₁ x y 1048) (baseCredit χ b M L₁ x y 1049) := by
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

theorem credit_chord (χ b M L₁ x y h : ℕ) (hl : 1≤h) (hh : h≤1048) :
    Chord h (credit χ b M L₁ x y h) (credit χ b M L₁ x y 1048) (credit χ b M L₁ x y 1049) := by
  unfold credit
  split
  · exact baseCredit_chord _ _ _ _ _ _ _ hl hh
  apply Chord.high (baseCredit_chord _ _ _ _ _ _ _ hl hh)
  have line (p q : ℕ) : Chord h (p+q*h) (p+q*1048) (p+q*1049) := by
    unfold Chord
    have h₀ : 1049-h=1048-h+1 := by omega
    rw [h₀]
    have h₁ : h+(1048-h)=1048 := by omega
    nlinarith only [congrArg (fun v : ℕ => v*q) h₁]
  exact line _ _

theorem Chord.net {h a b c : ℕ} (hx : Chord h a b c) (hh : h≤1048) (J : ℕ) :
    Chord h (a-J) (b-J) (c-J) := by
  unfold Chord at *
  rw [Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  apply hx.trans
  rw [show 1049-h=1048-h+1 by omega,add_mul,one_mul]
  have hy : (1048-h)*c ≤ (1048-h)*((c-J)+J) := Nat.mul_le_mul_left _ (by omega)
  rw [mul_add] at hy
  omega

def grant (χ b x y L₁ M B V J h : ℕ) :=
  B*(credit χ b (mainOrder M) L₁ x y h-J)+V*(credit χ b (bonusOrder M) L₁ x y h-J) + extraWeight M*(credit χ b (extraOrder M) L₁ x y h-J)

def endCheck (χ b x y L₁ M B V C J Z₁ : ℕ) :=
  let f := grant χ b x y L₁ M B V J
  decide (262144*C ≤ f 1049 ∧ f 1049 ≤ f 1048+262144*Z₁) &&
    atHeight χ b x y L₁ M B V C J Z₁ 0

theorem endCheck_sound {x y : ℕ} (ht : endCheck χ b x y L₁ M B V C J Z₁=true)
    (hs : h₀≤1049) : atHeight χ b x y L₁ M B V C J Z₁ h₀=true := by
  simp only [endCheck,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨ha,hb⟩,hc⟩ := ht
  by_cases hlo : h₀=0
  · rwa [hlo]
  rw [atHeight,decide_eq_true_eq]
  by_cases hhi : h₀=1049
  · rw [hhi,Nat.sub_self,zero_mul,Nat.sub_zero]
    exact ha
  have hh : h₀≤1048 := by omega
  have he (i : ℕ) := (credit_chord χ b i L₁ x y h₀ (by omega) hh).net hh J
  let f := grant χ b x y L₁ M B V J
  have hq : (1049-h₀)*f 1048 ≤ f h₀ + (1048-h₀)*f 1049 := by
    have hm := he (mainOrder M)
    have hn := he (bonusOrder M)
    have ho := he (extraOrder M)
    unfold Chord at hm hn ho
    unfold f grant
    nlinarith only [Nat.mul_le_mul_left B hm,Nat.mul_le_mul_left V hn,Nat.mul_le_mul_left (extraWeight M) ho]
  change f 1049 ≤ f 1048+262144*Z₁ at hb
  change 262144*C ≤ f 1049 at ha
  rw [Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  apply ha.trans
  change f 1049 ≤ f h₀+_
  have hz := Nat.mul_le_mul_left (1049-h₀) hb
  rw [show 1049-h₀=1048-h₀+1 by omega] at hz hq ⊢
  nlinarith only [hz,hq]

def singleRefund (χ b x y L₁ M B V C J Z₁ : ℕ) :=
  if Z₁=0 then atHeight χ b x y L₁ M B V C J Z₁ 0
  else if endCheck χ b x y L₁ M B V C J Z₁=true then true
  else Tests.check (atHeight χ b x y L₁ M B V C J Z₁) 1050

theorem singleRefund_sound {x y : ℕ} (ht : singleRefund χ b x y L₁ M B V C J Z₁=true)
    (hl : L ≤ J) (hs : h₀≤1049) : Pays χ b u L h₀ L₁ x y M B V (C-(1049-h₀)*Z₁) := by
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
    (hl : L ≤ J) (hs : h₀≤1049) : Pays χ b u L h₀ L₁ x y M B V (C-(1049-h₀)*Z₁) := by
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
    (hl : L ≤ J) (hheight : h₀≤1049) : Sliding χ ξ b u a w z p L₀ t₀ r₀ L₁ m e (δ+(1049-h₀)*Z₁) L h₀ := by
  unfold slideTest at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨he,hξ,ha,hw,hz,hp,hL⟩,ht⟩,h⟩ := h
  refine ⟨hξ,ha,hw,hz,hp,hL,M,B,V,C-(1049-h₀)*Z₁,refund_sound he hl hheight,fun j hj => ?_⟩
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

section UnitVault107
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Aster71
structure Vault where
  order : ℕ
  wage : ℕ
  refund : ℕ
def Vault.paid {ι : Type} [Fintype ι] (v : Vault) (μ : ι → ℕ) :=
  262144*v.refund ≤ v.wage*∑ i,(v.order-μ i)
end Aster71

noncomputable section
namespace Aster71.Bevel
variable {χ : Vault} {ξ : ℕ}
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

structure VaultSlide (χ : Vault) (ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h : ℕ) : Prop where
  limit : 5*ξ≤e
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  sloped : L₁≤L₀

  high : ∃ n,m ≤ n ∧ DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
  localFee : ∀ j ≤ b+u, ∃ U, L₀≤U ∧
    bill a w z q₀ U (payAt m e ξ j) + χ.wage*(χ.order-j) ≤ δ + χ.refund +
      bill (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (payAt m e ξ j-j)
variable [Fintype ι] {δ L Ht : ℕ}
theorem reserve_vault [CharP k 2130706433] (h : VaultSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
    (bal : χ.paid μ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => payAt m e ξ (μ i)) H a w z q₀ L₀ d n) := by
  have fee := h.localFee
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
  have hf (i : ι) : finrank k ((stock k a w z q₀ L₀ d n).map (f i)) +
      χ.wage*(χ.order-μ i) ≤ δ+χ.refund := by
    have hv := payAt_le h.limit m (μ i)
    obtain ⟨u,hcap,hb⟩ := h.high
    have hcut : stock k a w z q₀ L₀ d n ≤ frame k a w z q₀ (U i) := by
      intro F hF
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := joint_box.mp (stock_le hF)
      exact joint_box.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans (hu i)⟩
    have hh' := modTest_boundC (H:=H) hh
      h.size h.width h.cap h.joint (h.sloped.trans (hu i)) (hp i) hb (show payAt m e ξ (μ i)-μ i ≤ u by omega)
      (stock k a w z q₀ L₀ d n) hcut
    have hl := hfee i
    unfold f
    omega
  have hsum := sum_le_sum (s:=univ) (fun i _ => hf i)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
  unfold Vault.paid at bal
  have bound := bal
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)

end Aster71.Bevel
end
noncomputable section
namespace Aster71.Bevel
variable {χ : Vault} {ξ : ℕ}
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

theorem archive_vault (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : VaultSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
    (bal : χ.paid μ)
    (hn : altitude (131071+D.natDegree) H ≤ n ∧
      altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n+96*131071)
    (hg : debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c +
      (l+1)*Banner.sliverAmt a H.totalDegree w (Raw.index H) n (altitude (131071+D.natDegree) H) <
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
  have h₅ := reserve_vault hM bal ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i => payAt m e ξ (μ i))
    (131071+h) (n+h*a)
  exact Aster71.Banner.paidSliver (l+1) a n L h δ c (Banner.sliverAmt a b w u n L) _ _ _ _ _ _
    (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg



end Aster71.Bevel
end
noncomputable section
namespace Aster71.Bevel
variable {χ : Vault} {ξ : ℕ}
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


structure VaultPlan (χ : Vault) (ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c : ℕ) : Prop where
  meter : VaultSlide χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L≤limitAt (131071+h) L m e ∧ L+131071*(a-b)≤limitAt (131071+h) L m e+96*131071
  extra : debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c +
    (l+1)*Banner.sliverAmt a b w u (limitAt (131071+h) L m e) L <
    creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem full_vault (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : χ.paid μ)
    (hφ : principal φ (toE H))
    (hM : VaultPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_vault hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := roof_increment hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
    (roof_start φ l a w) (roof_mono φ l a w)
    (fun _ => roof_finite) (fun t _ => hr t)
    (fun P hP => project_cap φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Aster71.Bevel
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

variable {F H R : Form k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {π : Labels k →ₗ[k] Labels k}
  {χ : Vault} {ξ t₀ r₀ m e δ c : ℕ} {bdr : ℕ → ℕ}
variable [Fintype ι] [CharP k 2130706433]

theorem weighted_vault (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : Clipped.endWeight H=t₀ ∨ w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀)
    (hp₀ : topPair H=r₀ ∨ w-Raw.index H≤q₀-r₀) (hS : topSlope H=L₁)
    (hL : L₀≤Lmax) (hω : ∀ x : Shape,Finsupp.weight ω x≤ord x)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : χ.paid μ)
    (hφ : principal φ (toE H))
    (hM : VaultPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      increment AB (FrameBounds.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l AB ω (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS.le⟩)
  have h₁ := archive_vault hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hf₀ : FrameBounds.allows AB (toE H) := by
    unfold FrameBounds.allows
    dsimp only
    rw [base_degree,base_index,DoubleCut.base_top,base_pair,base_slope,hS]
    exact ⟨hM.meter.size,hM.meter.width,hZ.trans hM.meter.cap,hQ.trans hM.meter.joint,hM.meter.sloped.trans hL⟩
  have hr (t : ℕ) := roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) hz₀ hp₀ (Or.inl hS) store_le
    (roof_start φ l AB ω) (roof_mono φ l AB ω)
    (fun _ => roof_finite) (fun t _ => hr t)
    (fun P hP => project_slope (palette_mono le_rfl stock_le (store_le hP)) hL hω) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Aster71.SlopeTrim
end
end UnitVault107

section UnitArc177
set_option autoImplicit false

section Arc177
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterSprigSolve12 -/
section
/-! Lift the fourth-order contact equation after rescaling the linear coefficient. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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


variable {P₃ P₄ : Form k}

theorem correct_four (hf : constantCoeff F=0) (hg : constantCoeff G=1)
    (hF : Slope g (-L) F) (hG : Slope g 0 G) (hH : Slope g L H) (hZ : Slope g (L+L) P₃)
    (hW : Slope g (L+L+L) P₄) (n : ℕ) :
    ∃ Q : Form k,constantCoeff Q=0 ∧ Slope g (-L) Q ∧ Deep (n+1) (F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4) := by
  induction n with
  | zero =>
    refine ⟨0,map_zero _,Slope.zero _ _,deep_one.mpr ?_⟩
    simp [hf]
  | succ n ih =>
    obtain ⟨Q,hq,hQ,h⟩ := ih
    let V := F+G*Q+H*Q^2+P₃*Q^3+P₄*Q^4
    have hv : constantCoeff V=0 := h.cc (Nat.succ_pos _)
    have hVs : Slope g (-L) V := by
      refine ((hF.quad hG hH hQ).add ?_).add ?_
      · rw [show P₃*Q^3=P₃*Q*Q*Q by ring]
        exact (((hZ.mul hQ).mul hQ).mul hQ).mono (by omega)
      rw [show P₄*Q^4=P₄*Q*Q*Q*Q by ring]
      exact ((((hW.mul hQ).mul hQ).mul hQ).mul hQ).mono (by omega)
    refine ⟨Q-V,by rw [map_sub,hq,hv,sub_zero],hQ.sub hVs,?_⟩
    have hx : Deep 1 (1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)) := by
      rw [deep_one]
      simp [hq,hg,hv]
    have he : F+G*(Q-V)+H*(Q-V)^2+P₃*(Q-V)^3+P₄*(Q-V)^4 =
        V*(1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)-P₄*(4*Q^3-6*Q^2*V+4*Q*V^2-V^3)) := by unfold V;ring
    rw [he]
    exact h.mul hx

theorem solve_four (hF : Slope g ((δ:ℤ)-γ) F) (hf : constantCoeff F=0)
    (hG : Slope g δ G) (hH : Slope g ((γ:ℤ)+δ) H)
    (hZ : Slope g ((γ:ℤ)+γ+δ) P₃) (hW : Slope g ((γ:ℤ)+γ+γ+δ) P₄)
    (hA : A=constantCoeff G) (n : ℕ) :
    ∃ Q : Form k,constantCoeff Q=0 ∧ Slope (g+2*δ) (-(γ:ℤ)) Q ∧
      Deep (n+1) (dial (A^2) F+dial (A^2) G*Q+dial (A^2) H*Q^2+dial (A^2) P₃*Q^3+dial (A^2) P₄*Q^4) := by
  have ha : A.natDegree≤δ := hA.symm ▸ origin_bound hG
  let L' : ℤ := γ+δ
  let U := shave A 2 2 F
  have hu : constantCoeff U=0 := (shave_origin ..).trans hf
  have hU : Slope (g+2*δ) (-L') U := by
    have hx := shave_rate ha hF (le_rfl : 2≤2) (Or.inr hf)
    apply hx.mono
    unfold L'
    push_cast
    linarith
  obtain ⟨V,hv,hV,hy⟩ := normalize_linear hG (show 1≤2 by decide)
  rw [←hA] at hy
  have hz := slope_nat.mpr (TiltBound.const ha (g+2*δ))
  have hZ' : Slope (g+2*δ) (L'+L') (cc A*dial (A^2) P₃) :=
    (hz.mul (dial_rate ha hZ 2)).mono (by unfold L';omega)
  have hW' : Slope (g+2*δ) (L'+L'+L') (cc A*cc A*dial (A^2) P₄) :=
    ((hz.mul hz).mul (dial_rate ha hW 2)).mono (by unfold L';omega)
  obtain ⟨Q,hq,hQ,h⟩ := correct_four hu hv hU hV (dial_rate ha hH 2) hZ' hW' n
  refine ⟨cc A*Q,by rw [map_mul,hq,mul_zero],(hz.mul hQ).mono (by unfold L';omega),?_⟩
  rw [shave_eq A (le_rfl : 2≤2) (Or.inr hf),hy]
  convert h.left (cc (A^2)) using 1
  unfold U
  rw [map_pow]
  ring

theorem Slope.triple (h : Slope g L F) : Slope g L (3*F) := by
  rw [show (3:Form k)*F = F+F+F by ring]
  exact (h.add h).add h
theorem Slope.fourfold (h : Slope g L F) : Slope g L (4*F) := by
  rw [show (4:Form k)*F = 2*(2*F) by ring]
  exact h.twice.twice
theorem Slope.dozen (h : Slope g L F) : Slope g L (12*F) := by
  rw [show (12:Form k)*F = 4*(3*F) by ring]
  exact h.triple.fourfold
theorem unit24 [CharP k 2130706433] {M : Type} [CommRing M] (φ : Polynomial k →+* M) : IsUnit (24:M) := by
  have hh : (24:k) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff k 2130706433 24).not.mpr (by decide)
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (φ.comp Polynomial.C)
theorem top_four (hF : pderiv 3 F=0)
    (v : Coord → Form k) (Q : Form k) (hf : aeval (raise v Q) F=aeval v F)
    (hi : i≤4) :
    24*aeval (raise v Q) (F*xx 3^i)=24*aeval v (F*xx 3^i)+
      (24*aeval v (pderiv 3 (F*xx 3^i)))*Q+
      12*aeval v (pderiv 3 (pderiv 3 (F*xx 3^i)))*Q^2+
      4*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i))))*Q^3+
      aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i)))))*Q^4 := by
  simp [raise] at hf
  interval_cases i <;> simp [show xx 3^4=xx 3^3*xx 3 by ring,show xx 3^3=xx 3^2*xx 3 by ring,sq,hF,raise,hf] <;> ring

theorem mono_four (x : Shape) (P : Polynomial k) (v : Coord → Form k) (Q : Form k)
    (hi : x 3≤4) :
    24*aeval (raise v Q) (monomial x P)=24*aeval v (monomial x P)+
      (24*aeval v (pderiv 3 (monomial x P)))*Q+
      12*aeval v (pderiv 3 (pderiv 3 (monomial x P)))*Q^2+
      4*aeval v (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P))))*Q^3+
      aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P)))))*Q^4 := by
  rw [mono_eq]
  exact top_four (bottom_der x P) v Q (bottom_fix x P v Q) hi

theorem quartic (hh : Raw.index H ≤ 13) (v : Coord → Form k) (Q : Form k) :
    24*aeval (raise v Q) H=24*aeval v H+
      (24*aeval v (pderiv 3 H))*Q+
      12*aeval v (pderiv 3 (pderiv 3 H))*Q^2+
      4*aeval v (pderiv 3 (pderiv 3 (pderiv 3 H)))*Q^3+
      aeval v (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H))))*Q^4 := by
  rw [H.as_sum]
  simp only [map_sum,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun x hx => mono_four x _ v Q ?_
  have h₀ : ord x ≤ 13 := (Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
  rw [ord_eq] at h₀
  omega

theorem cleared_four (hh : Raw.index H ≤ 13)
    {Z₀ : Polynomial k}
    (hf : cc B*F=2*aeval (perturb P Z₀) H)
    (hg : cc B*G=2*(cc W*aeval (perturb P Z₀) (pderiv 3 H)))
    (hr : cc B*R=cc (W^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)))
    (hz : cc B*P₃=cc (W^3)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 H))))
    (hw : cc B*P₄=cc (W^4)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))))
    (A : Polynomial k) (Q : Form k) :
    24*aeval (corrected P Z₀ A W Q) H =
      cc B*(dial A (12*F)+dial A (12*G)*Q+dial A (12*R)*Q^2+dial A (4*P₃)*Q^3+dial A P₄*Q^4) := by
  have h₁ := congrArg (dial A) hf
  have h₂ := congrArg (dial A) hg
  have h₃ := congrArg (dial A) hr
  have h₄ := congrArg (dial A) hz
  have h₅ := congrArg (dial A) hw
  simp only [map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃ h₄ h₅
  rw [corrected,quartic hh]
  simp only [motion_eval,map_mul,map_ofNat]
  linear_combination -12*h₁ - 12*Q*h₂ - 12*Q^2*h₃ - 4*Q^3*h₄ - Q^4*h₅

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem third : ∃ P₃ : Form k,cc (bundle pin J μ)*P₃=
    cc ((locator pin J)^3)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 H))) ∧
    Slope g ((γ:ℤ)+γ+δ) P₃ := by
  have hp (i : ι) : lineX (pin i)^(μ i-3) ∣ tube (pin i) (msg i) (pderiv 3 (pderiv 3 (pderiv 3 H))) := by
    have hx := partial_drop (partial_drop (partial_drop (ctx.contact i).divides))
    rw [Nat.sub_sub,Nat.sub_sub] at hx
    exact hx
  obtain ⟨P₃,hz,hZ,_⟩ := ctx.cut hp (fun hh => by
    have h₁ := partial_height 3 hh d
    have h₂ := second_cost (F:=H) (fun he => hh (by rw [he,map_zero])) d
    omega)
  exact ⟨P₃,hz,hZ.mono (by push_cast;omega)⟩

theorem fourth : ∃ P₄ : Form k,cc (bundle pin J μ)*P₄=
    cc ((locator pin J)^4)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))) ∧
    Slope g ((γ:ℤ)+γ+γ+δ) P₄ := by
  have hp (i : ι) : lineX (pin i)^(μ i-4) ∣ tube (pin i) (msg i) (pderiv 3 (pderiv 3 (pderiv 3 (pderiv 3 H)))) := by
    have hx := partial_drop (partial_drop (partial_drop (partial_drop (ctx.contact i).divides)))
    rw [Nat.sub_sub,Nat.sub_sub,Nat.sub_sub] at hx
    exact hx
  obtain ⟨P₄,hw,hW,_⟩ := ctx.cut hp (fun hh => by
    have h₁ := second_cost hh d
    have h₂ := second_cost (F:=H) (fun he => hh (by rw [he,map_zero,map_zero])) d
    omega)
  exact ⟨P₄,hw,hW.mono (by push_cast;omega)⟩

theorem lift_four (hh : Raw.index H ≤ 13) (n : ℕ) :
    ∃ A Q,Lift P Z₀ (locator pin J) H γ g (2*δ) n A Q := by
  obtain ⟨F,hf,hF,hf₀⟩ := ctx.low
  obtain ⟨G,hg,hG,hg₀⟩ := ctx.middle
  obtain ⟨R,hr,hR,_⟩ := ctx.high
  obtain ⟨P₃,hz,hZ⟩ := ctx.third
  obtain ⟨P₄,hw,hW⟩ := ctx.fourth
  obtain ⟨Q,hq,hQ,h⟩ := solve_four hF.dozen (by rw [map_mul,hf₀,mul_zero]) hG.dozen hR.dozen hZ.fourfold hW rfl n
  have h₃ : (12:Polynomial k)≠0 :=
    (isUnit_of_dvd_unit (show (12:Polynomial k) ∣ 24 from ⟨2,by norm_num⟩)
       (unit24 (RingHom.id (Polynomial k)))).ne_zero
  have hn : constantCoeff (12*G) ≠ 0 := by rw [map_mul,map_ofNat];exact mul_ne_zero h₃ hg₀
  refine ⟨constantCoeff (12*G)^2,Q,pow_ne_zero _ hn,?_,hq,hQ,?_⟩
  · rw [Polynomial.natDegree_pow]
    exact Nat.mul_le_mul_left _ (origin_bound hG.dozen)
  obtain ⟨u,hu⟩ := (unit24 (cc)).exists_left_inv
  have hv := h.left (cc (bundle pin J μ))
  rw [←cleared_four hh hf hg hr hz hw] at hv
  have hx := hv.left u
  rwa [←mul_assoc,hu,one_mul] at hx

end Hit
end Aster71.Sprig
end
end
/- AsterSprigAt71 -/
section
/-! Weighted contact in the label chart and the jet chart at a regular sample. -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem here_four (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H ≤ 13)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ layer (archive pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b) H l a w d b r)
    (hb : b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : 2*j≤e) :
    Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)) := by
  obtain ⟨A,Q,hl⟩ := ctx.lift_four hh j
  refine hl.local_order hz ctx.regular hφ (deep_iff.mpr fun x hx => ?_)
  have hu := Nat.le_of_lt_succ hx
  exact ctx.cancel hl hd hz' hs hc hr hp hb hu
    ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
    ((Nat.mul_le_mul_left 2 hu).trans h₂)

theorem triangle_four (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H ≤ 13)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hb : b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : 2*j≤e) :
    towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b r ≤
      touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨T,hT,rfl⟩
  rw [SetLike.mem_coe,touch_iff,label_coeff,germ_iff]
  exact ctx.here_four hz hφ hh hd hz' hs hc hr hT hb h₁ h₂

end Hit
end Aster71.Sprig
end
end
end Arc177

section Arc178
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

theorem Trace.further (τ : Trace ρ fam D S)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 13)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hφ : principal φ (toE H))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hy : y ∈ towerSpace φ (grid ρ) (word ρ fam) (fun i => m-e*μ i) H D
      (S.swap l) l a w (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
    (hz : z ∈ clearSet (toE H) jets (hits fam jets H))
    (h₁ : 47253*j+D.natDegree*i≤r) (h₂ : hazard (Raw.index H)*j≤e) :
    y ∈ Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) := by
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  obtain ⟨hl,hv⟩ := mem_filter.mp hz'
  rw [pderiv_map] at hr
  obtain ⟨J,δ,hc,ctx⟩ := τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
  have hε : hazard (Raw.index H)=1 ∧ Raw.index H≤5 ∨ hazard (Raw.index H)=2 := by
    unfold hazard
    split <;> omega
  have hzero : φ (toE H)=0 := (hφ _).mpr dvd_rfl
  have hne := mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
  by_cases hh8 : Raw.index H ≤ 8
  · exact ctx.triangle hne hzero hh8 hε τ.nonzero
      (dvd_mul_left ..) (fun i _ => τ.sites i) τ.clean (τ.residue z hl)
      (τ.cost_eq ha hc a) h₁ h₂ hy
  rw [hazard,if_neg (by omega : Raw.index H ≠ 5)] at h₂
  exact ctx.triangle_four hne hzero hu τ.nonzero
    (dvd_mul_left ..) (fun i _ => τ.sites i) τ.clean (τ.residue z hl)
    (τ.cost_eq ha hc a) h₁ h₂ hy

end Aster71.Swell
end
end

/- AsterCoastClosure71 -/
section
/-! Fund the simultaneous interpolant and eliminate all possible tails. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

theorem full_width (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 13) :
    start (Raw.index H) ≤ Banner.width (toE H) := by
  unfold start
  split
  · rename_i h
    exact Plane.mixed_width (hh.mixed h)
  exact Plane.partial_width hh.full.derivative

end Aster71.Swell
end
end
end Arc178
end UnitArc177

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

section UnitPairOrder107
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.SlopeTrim.PairOrder
open Contact Biv Finset Koala73.Geometry.Halyard71 Koala73.Geometry MvPolynomial Swell
open scoped Classical
variable {a b w z p q t y i j n g l : ℕ}

def drop3 (i : ℤ) := i*(i+1)*(i+2)

theorem drop3_diff (v : ℕ) :
    drop3 (v:ℤ) - drop3 (↑(v-1:ℕ):ℤ) = 3*(v:ℤ)*(v+1) := by
  cases v <;> simp only [drop3,Nat.succ_sub_one] <;> push_cast <;> ring

theorem sum_drop (m v : ℕ) (hv : v ≤ m+1) :
    6*(↑(∑ s ∈ range (m+1),(v-s)):ℤ) = drop3 v-drop3 (↑(v-1:ℕ):ℤ) := by
  rw [drop3_diff]
  have h := twice_omit m v
  rw [min_eq_right hv] at h
  have hs := sum_range_reflect (fun i => v-i) (m+1)
  simp only [Nat.add_sub_cancel] at hs
  rw [hs,show 2*v+1-v=v+1 by omega] at h
  have hh := congrArg (Nat.cast : ℕ → ℤ) h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hh
  linear_combination 3*hh

theorem tower (m v n : ℕ) (hv : v≤m+1) :
    6*(↑(∑ d ∈ range n,∑ s ∈ range (m-d+1),(v-d-s)):ℤ) =
    drop3 v-drop3 (↑(v-n:ℕ):ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add,mul_add,ih,sum_drop _ _ (by omega),Nat.sub_sub]
    ring

def axis (c d : ℕ) := c+d
theorem removed (hz : w≤z) (hp : w≤p) (hy : 2*y≤w)
    (hq : q≤t) (ht : 2*(t-q)≤w) :
    6*(↑(∑ x ∈ sourceCells w z p axis q t,cellLoss y x):ℤ) =
      drop3 (↑(y-(t-q):ℕ):ℤ)-drop3 (↑(y-2*(t-q)-1:ℕ):ℤ) := by
  let r := t-q
  have hs : (∑ x ∈ sourceCells w z p axis q t,cellLoss y x) =
      ∑ d ∈ range (r+1),∑ s ∈ range (w-2*r-d+1),(y-r-d-s) := by
    by_cases hm : r≤w-2*r
    · symm
      rw [sum_sigma']
      refine sum_bij' (fun x _ => (w-2*r-x.1-x.2,r-x.1,x.1,x.2))
        (fun x _ => ⟨x.2.2.1,x.2.2.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨d,s⟩ hx
        simp only [mem_sigma,mem_range] at hx
        rw [sourceCells_mem]
        simp only [axis]
        unfold r at *
        omega
      · rintro ⟨b,c,d,s⟩ hx
        rw [sourceCells_mem] at hx
        unfold axis at hx
        simp only [mem_sigma,mem_range,r]
        omega
      · rintro ⟨d,s⟩ _
        rfl
      · rintro ⟨b,c,d,s⟩ hx
        rw [sourceCells_mem] at hx
        unfold axis at hx
        simp only [Prod.mk.injEq,true_and,and_true,r]
        omega
      · rintro ⟨d,s⟩ hx
        simp only [mem_sigma,mem_range] at hx
        dsimp only [cellLoss]
        omega
    let nn := w-2*r+1
    have hx : (∑ d ∈ range (r+1),∑ s ∈ range (w-2*r-d+1),(y-r-d-s)) =
        ∑ d ∈ range nn,∑ s ∈ range (w-2*r-d+1),(y-r-d-s) := by
      symm
      apply sum_subset (range_mono (by unfold nn;omega))
      intro d hd hn
      simp only [mem_range,nn] at hd hn
      exact sum_eq_zero fun s _ => by omega
    rw [hx]
    symm
    rw [sum_sigma']
    refine sum_bij' (fun x _ => (w-2*r-x.1-x.2,r-x.1,x.1,x.2))
      (fun x _ => ⟨x.2.2.1,x.2.2.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d,s⟩ hx
      simp only [mem_sigma,mem_range,nn] at hx
      rw [sourceCells_mem]
      simp only [axis]
      unfold r at *
      omega
    · rintro ⟨b,c,d,s⟩ hx
      rw [sourceCells_mem] at hx
      unfold axis at hx
      simp only [mem_sigma,mem_range,nn,r]
      omega
    · rintro ⟨d,s⟩ _
      rfl
    · rintro ⟨b,c,d,s⟩ hx
      rw [sourceCells_mem] at hx
      unfold axis at hx
      simp only [Prod.mk.injEq,true_and,and_true,r]
      omega
    · rintro ⟨d,s⟩ hx
      simp only [mem_sigma,mem_range,nn] at hx
      dsimp only [cellLoss]
      omega
  rw [hs,tower _ _ _ (by unfold r;omega),show y-r-(r+1)=y-2*(t-q)-1 by unfold r;omega]

def clear (a w y q t : ℕ) : ℤ :=
  let r := t-q
  if q≤t ∧ 2*r≤w then
    DoubleCut.integrated (w-2*r:ℕ) (a-r:ℕ) (min (w-2*r) r+1:ℕ) -
    drop3 (↑(y-r:ℕ):ℤ)+drop3 (↑(y-2*r-1:ℕ):ℤ) else 0

theorem clear_eq (ha : w≤a) (hy : y≤a-w) (hY : 2*y≤w) (hz : w≤z) (hp : w≤p) (q t : ℕ) :
    clear a w y q t = 6*((row ⟨a,w,z,p,a+w-y⟩ DoubleCut.tag q t).card:ℤ) := by
  have hmark (i j c d : ℕ) : Finsupp.weight DoubleCut.tag (vec i j c d)=axis c d := by
    rw [DoubleCut.tag_eq]
    rfl
  have hb : bareRow a w z p DoubleCut.tag q t=DoubleCut.rowC a w z p 2 (2*q) (2*t) := by
    ext x
    simp only [bareRow,DoubleCut.rowC,mem_filter,DoubleCut.mark_eq,ite_true,DoubleCut.tag_eq]
    constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h,by omega⟩
  have hl : ∑ x ∈ sourceCells w z p axis q t,cellLoss y x ≤ (bareRow a w z p DoubleCut.tag q t).card := by
    rw [←removedRow_eq ha hy hmark]
    exact card_le_card (filter_subset ..)
  rw [row_slope_sub ha hy hmark,Nat.cast_sub hl,mul_sub]
  dsimp only [clear]
  split
  next hc =>
    have bare : 6*((bareRow a w z p DoubleCut.tag q t).card:ℤ) =
        DoubleCut.integrated (w-2*(t-q):ℕ) (a-(t-q):ℕ) (min (w-2*(t-q)) (t-q)+1:ℕ) := by
      rw [hb,DoubleCut.volume_eq ha (Or.inl rfl)]
      change clearRow a w z p 2 (2*q) (2*t) = _
      rw [two_formula ha (by omega) (by omega) (by omega) (by omega)]
      unfold DoubleCut.choices
      rw [show 2*t-2*q=2*(t-q) by omega,show 2*(t-q)/2=t-q by omega,
        min_eq_right (by omega : t-q≤z)]
    rw [bare,removed hz hp hY hc.1 hc.2]
    ring
  next hc =>
    have he : bareRow a w z p DoubleCut.tag q t=∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      simp only [bareRow,mem_filter,Hinge.inside,ord_eq,DoubleCut.tag_eq] at hx
      omega
    rw [he,card_empty] at hl ⊢
    rw [Nat.eq_zero_of_le_zero hl]
    simp

def bounds (w y q i j : ℕ) :=
  decide (j≤q ∨ 2*(i-q)>w ∨ (q≤ i ∧ 2*j≤2*q+w+2 ∧
      (3*j≤3*q+w+3 ∨ w+3*q≤3*i) ∧
      (j≤q+y ∨ q+y≤ i) ∧ (2*j≤2*q+y+1 ∨ y+2*q≤2*i+1)))

theorem polyDrop {f : ℕ → ℕ} (hf : LinearOn n f) :
    Cubic n (fun k => drop3 (f k:ℤ)) := by
  have h := hf.fits
  exact ((h.mul (h.add (fixed 1))).mul (h.add (fixed 2))).cubic

theorem series (ha : w≤a) (hc : bounds w y q i j=true) : Series (clear a w y q) 1 i j := by
  intro r hr
  obtain rfl : r=0 := by omega
  let n := many (j-i) 1 0
  have reach (k : ℕ) (hk : k<n) : i+k<j := by
    have := (within (by decide : 0<1) (by decide : 0<1)).mp hk
    omega
  rw [bounds,decide_eq_true_eq] at hc
  rcases hc with h|h|⟨h₁,h₂,h₃,h₄,h₅⟩
  · refine Cubic.zero fun k hk => ?_
    have := reach k hk
    simp [clear,show ¬q≤ i+k by omega]
  · refine Cubic.zero fun k hk => ?_
    simp [clear,show ¬2*(i+k-q)≤w by omega]
  let f := fun k => i+k-q
  have hA : LinearOn n (fun k => w-2*f k) := by
    refine ⟨↑(w-2*(i-q)),-2,fun k hk => ?_⟩
    have := reach k hk
    dsimp only [f]
    omega
  have hB : LinearOn n (fun k => a-f k) := by
    refine ⟨↑(a-(i-q)),-1,fun k hk => ?_⟩
    have := reach k hk
    dsimp only [f]
    omega
  have hC : LinearOn n (fun k => min (w-2*f k) (f k)+1) := by
    rcases h₃ with h₃|h₃
    · refine ⟨↑(i-q+1),1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    · refine ⟨↑(w-2*(i-q)+1),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
  have hD : LinearOn n (fun k => y-f k) := by
    rcases h₄ with h₄|h₄
    · refine ⟨↑(y-(i-q)),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    exact ⟨0,0,fun k _ => by dsimp only [f];omega⟩
  have hE : LinearOn n (fun k => y-2*f k-1) := by
    rcases h₅ with h₅|h₅
    · refine ⟨↑(y-2*(i-q)-1),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [f]
      omega
    exact ⟨0,0,fun k _ => by dsimp only [f];omega⟩
  refine ((hA.integrate hB hC).sub ((polyDrop hD).sub (polyDrop hE))).congr fun k hk => ?_
  have := reach k hk
  simp only [clear,f,Nat.add_zero,one_mul,if_pos (by omega : q≤ i+k ∧ 2*(i+k-q)≤w)]
  ring

def addBreak (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y::ys => if x≤y then x::y::ys else y::addBreak x ys

def sorted : List ℕ → List ℕ
  | [] => []
  | x::xs => addBreak x (sorted xs)

def edges (w y q : ℕ) := [q,q+w/3+1,q+w/2+1,q+y,q+(y+1)/2]
def plan (a w b y g : ℕ) : RowPlan where
  eval := fun t => clear a w y 0 t - clear (a-b) (w-6) (y+g-6) 2 t
  stride := 1
  valid := fun i j => bounds w y 0 i j && bounds (w-6) (y+g-6) 2 i j
  breaks := sorted (edges w y 0 ++ edges (w-6) (y+g-6) 2)

theorem sound {z' p' : ℕ}
    (ha : w≤a) (hy : y≤a-w) (hY : 2*y≤w) (hz : w≤z) (hp : w≤p)
    (ha' : w-6≤a-b) (hy' : y+g-6≤a-b-(w-6)) (hY' : 2*(y+g-6)≤w-6)
    (hz' : w-6≤z') (hp' : w-6≤p')
    (h : ∀ t,(row ⟨a-b,w-6,z',p',a-b+(w-6)-(y+g-6)⟩ DoubleCut.tag 2 t).card ≤
      (row ⟨a,w,z,p,a+w-y⟩ DoubleCut.tag 0 t).card) :
    (plan a w b y g).Sound
      (increment ⟨a,w,z,p,a+w-y⟩ ⟨a-b,w-6,z',p',a-b+(w-6)-(y+g-6)⟩ DoubleCut.tag 2) := by
  refine ⟨Nat.succ_pos 0,?_,?_⟩
  · intro t
    simp only [plan,increment,Nat.cast_sub (h t),clear_eq ha hy hY hz hp,
      clear_eq ha' hy' hY' hz' hp',mul_sub]
  intro i j hj
  change (_ && _)=true at hj
  rw [Bool.and_eq_true] at hj
  exact (series ha hj.1).sub (series ha' hj.2)
end Aster71.SlopeTrim.PairOrder
end
end UnitPairOrder107

section UnitSwellSpan
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Swell
open Biv Banner Contact
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {L δ i' h' k' z cashX cashY cashZ : ℕ}

/- Couple the two dimension estimates before interpolating on the height interval. -/
def Cross (b u a w l m e c z cashX cashY cashZ L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  z*(debit l a w b u n h 0 c + (l+1)*Banner.sliverAmt a b w u n L) + (l+1)*(cashX+cashY*L) <
    z*credit l a w b u n L h + (l+1)*cashZ

theorem Cross.linear (hp : 0<p+q)
    (hj : OnLine p q i j k) (hh : OnLine p q i' h' k')
    (hi : allowed (131071+i') i m e) (hd : allowed (131071+h') j m e)
    (hk : allowed (131071+k') k m e)
    (h₀ : Cross b u a w l m e c z cashX cashY cashZ i i') (h₁ : Cross b u a w l m e c z cashX cashY cashZ k k') :
    Cross b u a w l m e c z cashX cashY cashZ j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hr := ((((((ht.right (sizeBox (a-b) (w-u))).add
    (OnLine.fixed p q (131071*degBox a w))).add (hh.right (derBox a w))).add
    (OnLine.fixed p q (262144*0))).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (poleBox a w))
  have hs := (((((ht.right (sizeBox a w)).add (hj.right (sizeBox (a-b) (w-u)))).add
    (OnLine.fixed p q (131071*degBox (a-b) (w-u)))).add
    (hh.right (derBox (a-b) (w-u)))).scale (l+1)).add (hh.right (poleBox (a-b) (w-u)))
  have hD := ((hr.below.add (belowLine_sliver a b w u l hj ht)).scale z).add
    (((OnLine.fixed p q cashX).add (hj.scale cashY)).scale (l+1)).below
  have hC := (hs.scale z).add (OnLine.fixed p q ((l+1)*cashZ))
  exact hD.strict hC hp h₀ h₁

theorem Cross.trapezoid (hs : allowed 131071 j m e)
    (hi : i=131071*b ∨ 132075*b≤ i) (hj : max i (132075*b)≤j)
    (h₀ : Cross b u a w l m e c z cashX cashY cashZ i 0) (h₁ : Cross b u a w l m e c z cashX cashY cashZ (max i (132075*b)) 1004)
    (h₂ : Cross b u a w l m e c z cashX cashY cashZ j 0) (h₃ : Cross b u a w l m e c z cashX cashY cashZ j 1004)
    (hh : h≤1004) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    Cross b u a w l m e c z cashX cashY cashZ L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hh₀ := (max_le hl hd)
  have hx := allowed_down hs (hh₀.trans hr) hh
  have hy := allowed_down hs le_rfl hh
  have hA := Cross.linear hp (lower_line hh hq hi) hq
    (allowed_down hs (hl.trans hr) (by decide)) hx
    (allowed_down hs hj le_rfl) h₀ h₁
  have hB := Cross.linear hp (OnLine.fixed p q j) hq
    (allowed_down hs le_rfl (by decide)) hy
    (allowed_down hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact Cross.linear hp hr' (OnLine.fixed r s h) hx (allowed_down hs hr hh) hy hA hB

def crossTest (b u a w l m e c z cashX cashY cashZ L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  decide (z*((l+1)*(n*massFast (a-b) (w-u)+131071*degFast a w+h*derFast a w+262144*0+c)
    +h*poleFast a w + (l+1)*Banner.sliverAmt a b w u n L) + (l+1)*(cashX+cashY*L) <
    z*((l+1)*(n*massFast a w+L*massFast (a-b) (w-u)+131071*degFast (a-b) (w-u)+
      h*derFast (a-b) (w-u))+h*poleFast (a-b) (w-u)) + (l+1)*cashZ)

theorem crossTest_sound (ha : w≤a) (ht : w-u≤a-b) (hc : crossTest b u a w l m e c z cashX cashY cashZ L h=true) :
    Cross b u a w l m e c z cashX cashY cashZ L h := by
  unfold Cross
  dsimp only [debit,credit]
  rw [mass_fast ha,mass_fast ht,deg_fast ha,deg_fast ht,der_fast ha,der_fast ht,
    pole_fast ha,pole_fast ht]
  exact of_decide_eq_true hc


theorem allocate {z s x v cashA cashB cashX cashY : ℕ}
    (hr : z*s+q*v ≤ 262144*δ)
    (ht : cashX ≤ v+cashY+x)
    (hd : z*cashA+(l+1)*(262144*δ+q*cashY+z*262144+q*x) <
      z*cashB+(l+1)*(q*cashX)) (hz : 0<z) :
    cashA+(l+1)*(262144*(s/262144+1)) < cashB := by
  have hh : 262144*(s/262144+1) ≤ s+262144 := by omega
  have hv := Nat.mul_le_mul_left q ht
  have hw := Nat.mul_le_mul_left z hh
  have hy : z*(262144*(s/262144+1)) + q*cashX ≤ 262144*δ+q*cashY+z*262144+q*x := by
    rw [mul_add,mul_add] at hv
    rw [mul_add z s 262144] at hw
    refine (Nat.add_le_add hw hv).trans ?_
    have h₁ := Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right hr (q*cashY)) (z*262144)) (q*x)
    refine le_trans (le_of_eq ?_) h₁
    ac_rfl
  have h₀ := lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left (l+1) hy) (z*cashA)) hd
  rw [mul_add,←add_assoc,mul_left_comm (l+1) z,←mul_add] at h₀
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right h₀)

theorem Cross.use {s v M r cashC cashY : ℕ}
    (hh : Cross b u a w l m e c z (262144*δ+q*cashY+z*262144) (q*r*cashC) (q*(M*cashC)) L h)
    (hz : 0<z) (hr : z*s+q*v ≤ 262144*δ)
    (hc : (M-r*L)*cashC ≤ v+cashY) :
    Good b u a w l m e (s/262144+1) c L h := by
  have ht : M*cashC ≤ v+cashY+r*L*cashC := by rw [Nat.sub_mul] at hc;omega
  unfold Cross at hh
  dsimp only at hh
  rw [show q*r*cashC*L=q*(r*L*cashC) by ring] at hh
  have h₀ := allocate hr ht hh hz
  unfold Good
  dsimp only [debit] at h₀ ⊢
  convert h₀ using 1
  ring

end Aster71.Swell
end
end UnitSwellSpan

section UnitBevelChord
section BevelChordProof
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

open Koala73.Slices Koala73.Slices.Orbit

variable {B V : Polynomial K} {F : Decoders} {w₀ : K}

theorem exact_trace [IsAlgClosed k] (ρ : K →+* k)
    (h : Chord fam.r fam.g fam.labels B V F a w₀)
    (lo : a+1≤B.natDegree) (hi : B.natDegree≤a+1004) :
    ∃ D : Polynomial k,D.natDegree=B.natDegree-a ∧ Trace ρ fam D (axis ρ F V w₀) := by
  have ht : B.natDegree-a ≤ (B.map ρ).natDegree := by
    rw [Polynomial.natDegree_map]
    exact Nat.sub_le ..
  obtain ⟨D,hD,he⟩ := split_factor ht
  refine ⟨D,he,by omega,by omega,?_,?_,?_,?_⟩
  · intro z hz
    exact (h.degree z hz).trans (by omega)
  · intro i
    apply IsCoprime.of_isCoprime_of_dvd_left _ hD
    apply IsCoprime.symm
    refine (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
    intro hx
    have hv : (B.map ρ).eval (grid ρ i)=0 := Polynomial.dvd_iff_isRoot.mp hx
    rw [grid,Polynomial.eval_map_apply] at hv
    exact (h.sites i) (ρ.injective (hv.trans (map_zero ρ).symm))
  · have ha := (Polynomial.isCoprime_map ρ).mpr (h.clean w₀ h.anchor)
    rw [h.affine w₀,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ha
    exact IsCoprime.of_isCoprime_of_dvd_left
      (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
  · intro z hz
    have ht := (Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
    rw [h.affine z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_sub ρ,
      Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ht
    unfold Axis.residue Axis.factorAt axis
    dsimp only
    apply hD.trans
    convert dvd_neg.mpr ht using 1
    rw [map_sub]
    ring

end Aster71.Swell
end
end BevelChordProof
end UnitBevelChord
