import ProximityPrize.SubmissionLower.FastScalar28
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section

section
/-! A finite test sufficient for the full quotient tariff at every possible contact. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {δ : ℕ}

def hot (a w m : ℕ) :=
  let n := max m (a+2*w)
  decide (costFast a w n ≤ n*massFast a w-degFast a w)
theorem hot_sound (ha : w≤a) (h : hot a w m=true) :
    ∃ n,m≤n ∧ Contact.Balanced a w n := by
  let n := max m (a+2*w)
  refine ⟨n,le_max_left ..,le_max_right ..,?_⟩
  have hd : 1*a≤n := by unfold n;omega
  rw [cost_fast ha,linear_fast ha hd,one_mul]
  exact of_decide_eq_true h

end Aster71.Biv
end
end

end
/- BevelBill -/
set_option linter.all false
section
-- CrestScale


set_option linter.all false
set_option Elab.async false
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
end

/- DoubleStore -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section DoubleStore
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem rack_cC (hF : F ∈ cell k a w z q₀) : LC F ∈ shelf k 0 a w z q₀ := by
  refine in_shelf.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_xC (hP : P ∈ shelf k l a w z q₀) : P*LV ∈ shelf k (l+1) a w z q₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_lineC (hP : P ∈ shelf k l a w z q₀) (A B : Polynomial k) :
    P*line A B ∈ shelf k (l+1) a w z q₀ := by
  have h₁ := shelf_const A (rack_xC hP)
  have h₂ := shelf_const B hP
  rw [Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : shelf k l a w z q₀ ≤ shelf k (l+1) a w z q₀ := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_powC (hP : P ∈ shelf k l a w z q₀) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ shelf k (l+i) a w z q₀ := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_lineC ih A B

theorem polar_rackC (hP : P ∈ shelf k l a w z q₀) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ shelf k l a w z q₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem stable_axis (A : Axis k) (P : Labels k) (hp : P ∈ shelf k l a w z q₀) :
    A.swap l P ∈ shelf k l a w z q₀ :=
  polar_rackC hp _ _ _ _

theorem linear_lowerC (a w z q₀ d n : ℕ) :
    n*count a w z q₀ ≤ Hinge.space a w z q₀ d n+d*degree a w z q₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,Hinge.space,degree,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem linear_exactC (hn : d*a≤n) (w z q₀ : ℕ) :
    n*count a w z q₀ = Hinge.space a w z q₀ d n+d*degree a w z q₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,Hinge.space,degree,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (Hinge.inside.mp hx).1).trans hn)).symm


theorem stretchC (hh : H ∈ cell k c u 2 r₀) (hc : c≤a) (hu : u≤w) (hz : 2≤z) (hr : r₀≤q₀)
    (hP : P ∈ shelf k l (a-c) (w-u) (z-2) (q₀-r₀)) : LC H*P ∈ shelf k l a w z q₀ := by
  have hx := shelf_product hh hP
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr] at hx

def store (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (D : Polynomial k)
    (π : Labels k →ₗ[k] Labels k) (l a w z q₀ r₀ d n : ℕ) :=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_store : P ∈ store pin msg μ H D π l a w z q₀ r₀ d n ↔
    P ∈ Banner.palette l (reserveC pin msg μ H a w z q₀ d n) ∧
      ∃ S ∈ shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀),π P-LC H*S ∈ atPole D a := by
  unfold store
  exact in_curtail (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n))
    (LinearMap.mulLeft k (LC H)) π P

theorem store_le : store pin msg μ H D π l a w z q₀ r₀ d n ≤ Banner.palette l (stock k a w z q₀ d n) :=
  fun _ hp => palette_mono le_rfl reserve_leC (in_store.mp hp).1

theorem store_sub : store pin msg μ H D π l a w z q₀ r₀ d n ≤ archive pin msg μ H D π l a w d n := by
  intro P hp
  obtain ⟨hP,S,hS,he⟩ := in_store.mp hp
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
  intro F hF
  exact ⟨stock_full hF.1,hF.2⟩

instance store_finite : Module.Finite k (store pin msg μ H D π l a w z q₀ r₀ d n) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub

theorem store_rank (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w) (hz : 2≤z) (hr : r₀≤q₀)
    (ht : H ∈ cell k H.totalDegree (Raw.index H) 2 r₀)
    (hp : ∀ P ∈ shelf k l a w z q₀,π P ∈ shelf k l a w z q₀)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserveC pin msg μ H a w z q₀ d n)+
        finrank k (poleImg D l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) a) ≤
      finrank k (poleImg D l a w z q₀ a)+finrank k (store pin msg μ H D π l a w z q₀ r₀ d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (shelf k l a w z q₀) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (all_finite hD l a w z q₀ a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z q₀ d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
  have h₄ := h₃ (fun P hP => stretchC ht ha hw hz hr hP)
  have h₅ := h₄ (fun P => pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
  rw [←palette_dim]
  exact h₅


end Aster71.DoubleCut
end
end
end DoubleStore

section DoubleCash
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def creditC (l a w z q₀ r₀ b u n L h : ℕ) :=
  (l+1)*(n*count a w z q₀+L*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree (a-b) (w-u) (z-2) (q₀-r₀)+
    h*depth (a-b) (w-u) (z-2) (q₀-r₀))+h*poles (a-b) (w-u) (z-2) (q₀-r₀)

def debitC (l a w z q₀ r₀ b u n h δ c : ℕ) :=
  (l+1)*(n*count (a-b) (w-u) (z-2) (q₀-r₀)+131071*degree a w z q₀+h*depth a w z q₀+262144*δ+c)+h*poles a w z q₀


theorem residual_columnsC {L : ℕ} (hn : L+131071*(a-b)≤n) (w z q₀ h : ℕ) :
    (n+h*a)*count (a-b) w z q₀ =
      Hinge.space (a-b) w z q₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀+L*count (a-b) w z q₀ := by
  have he : (131071+h)*(a-b) ≤ n+h*a-L := by
    rw [add_mul]
    have := Nat.mul_le_mul_left h (Nat.sub_le a b)
    omega
  rw [←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

variable [Fintype ι] [CharP k 2130706433]

theorem archive_surplusC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l)
    (ht : H ∈ cell k H.totalDegree (Raw.index H) 2 r₀)
    (hp : ∀ P ∈ shelf k l a w z q₀,π P ∈ shelf k l a w z q₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : MeterC H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ r₀ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ r₀ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*Hinge.space (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => m-e*μ i) H D π l a w z q₀ r₀ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-2) (q₀-r₀) h
  have h₃ := exact_rank hD (show a≤a from le_rfl) hl w z q₀
  have h₄ := exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl (w-u) (z-2) (q₀-r₀)
  have h₅ := reserve_boundC hM ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint ht hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀) (count (a-b) (w-u) (z-2) (q₀-r₀))
    (degree a w z q₀) (degree (a-b) (w-u) (z-2) (q₀-r₀)) (depth a w z q₀) (depth (a-b) (w-u) (z-2) (q₀-r₀))
    (poles a w z q₀) (poles (a-b) (w-u) (z-2) (q₀-r₀)) h₁ h₂ h₃ h₄ h₅ h₆ hg


end Aster71.DoubleCut
end
end
end DoubleCash
end

/- DoubleSieve -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def topPair {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree tag F

theorem pair_mul (hf : F≠0) (hg : G≠0) : topPair (F*G)=topPair F+topPair G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topPair (φ T) = topPair T := by
    unfold topPair weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topPair,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

theorem joint_box : F ∈ cell k a w z q₀ ↔
    F.totalDegree≤a ∧ Raw.index F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ := by
  rw [caps,Clipped.clipped_box,topPair,weightedTotalDegree,Finset.sup_le_iff]
  tauto

def multipleC (H : Form k) (a w z q₀ r₀ d n : ℕ) :=
  (stock k (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finiteC : Module.Finite k (multipleC H a w z q₀ r₀ d n) := by
  unfold multipleC
  infer_instance

theorem multiple_dimC (H : Form k) (a w z q₀ r₀ d n : ℕ) :
    finrank k (multipleC H a w z q₀ r₀ d n) ≤
      Hinge.space (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) d (n-altitude d H) := by
  rw [←stock_dim k]
  exact Submodule.finrank_map_le ..

theorem factor_physicalC (ht : Clipped.endWeight H = 2) (hp : topPair H = r₀) (hF : F ∈ stock k a w z q₀ d n) (hd : H ∣ F) :
    F ∈ multipleC H a w z q₀ r₀ d n := by
  by_cases h₀ : F = 0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩ := support_nonempty.mpr h₀
  have hn := (Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
  obtain ⟨G,rfl⟩ := hd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩ := (stock_iff hn).mp hF
  rw [joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
    Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,ht,pair_mul h₁ h₂,hp] at hb
  rw [altitude_mul h₁ h₂] at hh
  refine ⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩


variable {V : Submodule k (Labels k)}
theorem layer_stopC (htop : Clipped.endWeight H = 2) (hp₀ : topPair H = r₀) (hv : V≤Banner.palette l (stock k a w z q₀ d n))
    (hh : ∀ P ∈ layer V H l a w d n r,LC H ∣ P) :
    finrank k (layer V H l a w d n r) ≤ (l+1)*Hinge.space (a-H.totalDegree)
      (w-Raw.index H) (z-2) (q₀-r₀) d (n-Raw.altitude d H) := by
  have he : layer V H l a w d n r ≤ Banner.palette l (multipleC H a w z q₀ r₀ d n) := by
    intro P hP
    obtain ⟨hd,hf⟩ := mem_palette.mp (hv hP.1)
    have ht := (Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
    exact mem_palette.mpr ⟨hd,fun i => factor_physicalC htop hp₀ (hf i) (ht i)⟩
  refine (Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
  rw [palette_dim]
  exact Nat.mul_le_mul_left _ (multiple_dimC ..)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {ρ : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {fees bdr : ℕ → ℕ}

theorem sieveC [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = 2) (hp₀ : topPair H = r₀) (hv : V≤Banner.palette l (stock k a w z q₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ c)
    (hp : (l+1)*c+(l+1)*Hinge.space (a-H.totalDegree) (w-Raw.index H)
      (z-2) (q₀-r₀) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ y ∈ fleet E ρ (layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤w,Disjoint (fleet E ρ (layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ layer V H l a w d n (bdr w),LC H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*fees t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=due w (fun t => (l+1)*fees t) bdr) (m:=bdr w) hz
    (fun r _ => fleet_limit h₀ hc hf hm hV hr r)
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hv hs)))



end Aster71.DoubleCut
end
end
end

/- DoubleStrip -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section DoubleStrip
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rate (r₀ : ℕ) (i : Coord) := if r₀=2 then 2*tag i else Banner.scale i
def mark (r₀ : ℕ) (x : Shape) := Finsupp.weight (rate r₀) x
def spanIndex (r₀ : ℕ) (F : MvPolynomial Coord E) := weightedTotalDegree (rate r₀) F

theorem mark_eq (r₀ : ℕ) (x : Shape) :
    mark r₀ x = 2*x 2+(if r₀=2 then 2 else 3)*x 3 := by
  by_cases he : r₀=2
  · rw [mark,Finsupp.weight_eq_sum]
    simp [Fin.sum_univ_succ,smul_eq_mul,rate,he,tag];ring
  · have hr : rate r₀=Banner.scale := by funext i;simp [rate,he]
    simpa only [mark,hr,he,ite_false,Banner.tail] using Banner.tail_eq x

def stripC (a w z q₀ r₀ r : ℕ) := (Hinge.pool a w z q₀).filter (fun x => mark r₀ x<r)

def tailBoxC (E : Type) [Field E] (a w z q₀ r₀ r : ℕ) :=
  restrictSupport E (↑(stripC a w z q₀ r₀ r) : Set Shape)

theorem strip_memC : x∈stripC a w z q₀ r₀ r ↔ x.degree≤a ∧ ord x≤w ∧ x 3≤z ∧ x 2+x 3≤q₀ ∧ mark r₀ x<r := by
  rw [stripC,mem_filter,Hinge.inside,ord_eq]
  omega

theorem tail_memC : F∈tailBoxC E a w z q₀ r₀ r ↔ ∀ x∈F.support,x∈stripC a w z q₀ r₀ r :=
  mem_restrictSupport_iff E

theorem tail_monoC (a w z q₀ r₀ : ℕ) : Monotone (tailBoxC E a w z q₀ r₀) := by
  intro r s hrs F hF
  refine tail_memC.mpr fun x hx => ?_
  obtain ⟨hx,hh,hz,hj,ht⟩ := strip_memC.mp (tail_memC.mp hF x hx)
  exact strip_memC.mpr ⟨hx,hh,hz,hj,ht.trans_le hrs⟩

theorem tail_iffC (hn : F≠0) : F∈tailBoxC E a w z q₀ r₀ r ↔
    F.totalDegree≤a ∧ idx F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ ∧ spanIndex r₀ F<r := by
  rw [tail_memC]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight (rate r₀) y)
    refine ⟨Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).2.1,?_,?_,?_⟩
    · exact Finset.sup_le fun x hx => (Clipped.tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
    · exact Finset.sup_le fun x hx => (tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.2.1
    rw [spanIndex,weightedTotalDegree,hg]
    exact (strip_memC.mp (h x hx)).2.2.2.2
  rintro ⟨ha,hw,hz,hq,hr⟩ x hx
  exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (Clipped.tag_eq x).symm.le.trans ((highest Clipped.tag F _ hx).trans hz),
    (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hq),
    (highest (rate r₀) F _ hx).trans_lt hr⟩

instance tail_finite_spaceC : Module.Finite E (tailBoxC E a w z q₀ r₀ r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeC (E : Type) [Field E] (a w z q₀ r₀ r : ℕ) :
    finrank E (tailBoxC E a w z q₀ r₀ r)=(stripC a w z q₀ r₀ r).card := by
  rw [tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Aster71.DoubleCut
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def residualTailC (H : MvPolynomial Coord E) (a w z q₀ r₀ r : ℕ) :=
  tailBoxC E (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (r-spanIndex r₀ H)

def tailViewC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z q₀ r₀ r : ℕ) :=
  (tailBoxC E a w z q₀ r₀ r).map φ.toLinearMap

instance view_finiteC : Module.Finite E (tailViewC φ a w z q₀ r₀ r) := by
  unfold tailViewC
  infer_instance

theorem tail_productC (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀) :
    H*F ∈ tailBoxC E a w z q₀ r₀ r ↔ F ∈ residualTailC H a w z q₀ r₀ r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
    idx,spanIndex,topPair,Clipped.endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  simp only [idx,spanIndex,topPair,Clipped.endWeight] at ht hu hq ⊢
  omega

theorem tail_kernelC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀)
    (r : ℕ) : tailBoxC E a w z q₀ r₀ r ⊓ LinearMap.ker φ.toLinearMap =
      (residualTailC H a w z q₀ r₀ r).map (LinearMap.mulLeft E H) := by
  ext F
  rw [Submodule.mem_inf,LinearMap.mem_ker]
  change F∈tailBoxC E a w z q₀ r₀ r ∧ φ F = 0 ↔ _
  rw [hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact ⟨G,(tail_productC hh hb hu ht hz hq hv).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact ⟨(tail_productC hh hb hu ht hz hq hv).mpr hG,dvd_mul_right _ G⟩

theorem tail_rank_sumC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀)
    (r : ℕ) : finrank E (tailViewC φ a w z q₀ r₀ r)+(stripC (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (r-spanIndex r₀ H)).card =
      (stripC a w z q₀ r₀ r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxC E a w z q₀ r₀ r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz hq hv,inj_map_dim _ hx,
    residualTailC,tail_sizeC,tail_sizeC] at hg
  exact hg

end Aster71.DoubleCut
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rowC (a w z q₀ r₀ q t : ℕ) := (Hinge.pool a w z q₀).filter (fun x => mark r₀ x+q=t)

theorem row_splitC (a w z q₀ r₀ q t : ℕ) :
    (stripC a w z q₀ r₀ (t+1-q)).card=(stripC a w z q₀ r₀ (t-q)).card+(rowC a w z q₀ r₀ q t).card := by
  have he : stripC a w z q₀ r₀ (t+1-q)=stripC a w z q₀ r₀ (t-q) ∪ rowC a w z q₀ r₀ q t := by
    ext x
    by_cases hx : x ∈ Hinge.pool a w z q₀ <;> simp [rowC,stripC,hx] <;> omega
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hx').2
  omega

theorem view_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z q₀ r₀ : ℕ) :
    Monotone (tailViewC φ a w z q₀ r₀) :=
  fun _ _ hrs => Submodule.map_mono (tail_monoC a w z q₀ r₀ hrs)

theorem view_startC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z q₀ r₀ : ℕ) :
    tailViewC φ a w z q₀ r₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨F,hF,rfl⟩
  have hz : F=0 := by
    by_contra he
    exact Nat.not_lt_zero _ ((tail_iffC he).mp hF).2.2.2.2
  rw [hz,map_zero]
  exact zero_mem _

def incrementC (a w z q₀ r₀ b u q t : ℕ) := (rowC a w z q₀ r₀ 0 t).card-(rowC (a-b) (w-u) (z-2) (q₀-r₀) r₀ q t).card

theorem view_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀) (t : ℕ) :
    finrank E (tailViewC φ a w z q₀ r₀ (t+1)) = finrank E (tailViewC φ a w z q₀ r₀ t)+
      incrementC a w z q₀ r₀ H.totalDegree (idx H) (spanIndex r₀ H) t ∧
    (rowC (a-H.totalDegree) (w-idx H) (z-2) (q₀-r₀) r₀ (spanIndex r₀ H) t).card≤(rowC a w z q₀ r₀ 0 t).card := by
  have hm := Submodule.finrank_mono (view_monoC φ a w z q₀ r₀ (Nat.le_succ t))
  rw [Nat.succ_eq_add_one] at hm
  have h₁ := tail_rank_sumC hp hh hb hu ht hz hq hv t
  have h₂ := tail_rank_sumC hp hh hb hu ht hz hq hv (t+1)
  have he := row_splitC a w z q₀ r₀ 0 t
  rw [Nat.sub_zero,Nat.sub_zero] at he
  rw [row_splitC,he] at h₂
  unfold incrementC
  omega

def roofC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ r₀ t : ℕ) :=
  Banner.palette l (tailViewC φ a w z q₀ r₀ t)

theorem roof_monoC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ r₀ : ℕ) :
    Monotone (roofC φ l a w z q₀ r₀) := fun _ _ ht => palette_mono le_rfl (view_monoC φ a w z q₀ r₀ ht)

theorem roof_startC (φ : MvPolynomial Coord E →ₐ[E] L) (l a w z q₀ r₀ : ℕ) : roofC φ l a w z q₀ r₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  rw [Submodule.mem_bot]
  rw [roofC,view_startC] at hP
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (mem_palette.mp hP).2 i

instance roof_finiteC : Module.Finite E (roofC φ l a w z q₀ r₀ t) := palette_finite

theorem roof_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : Clipped.endWeight H=2) (hz : 2≤z) (hq : topPair H=r₀) (hv : r₀≤q₀) (l t : ℕ) :
    finrank E (roofC φ l a w z q₀ r₀ (t+1)) = finrank E (roofC φ l a w z q₀ r₀ t)+
      (l+1)*incrementC a w z q₀ r₀ H.totalDegree (idx H) (spanIndex r₀ H) t := by
  rw [roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz hq hv t).1,mul_add]

end Aster71.DoubleCut
end
end
end DoubleStrip

section DoubleInterpolation
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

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


theorem base_top (H : Form k) : Clipped.endWeight (toE H) = Clipped.endWeight H := by
  unfold Clipped.endWeight weightedTotalDegree
  rw [base_support]

theorem base_pair (H : Form k) : topPair (toE H) = topPair H := by
  unfold topPair weightedTotalDegree
  rw [base_support]

theorem span_width (ht : Clipped.endWeight H=2) (hu : Raw.index H=6) (hq : topPair H=r₀) :
    spanIndex r₀ (toE H) = 2*r₀ := by
  have h₁ : Clipped.endWeight (toE H)=2 := (base_top H).trans ht
  have h₂ : topPair (toE H)=r₀ := (base_pair H).trans hq
  have h₃ : idx (toE H)=6 := (base_index H).trans hu
  have hm : ∀ x ∈ (toE H).support, x 2+x 3≤r₀ := by
    intro x hx
    rw [←tag_eq]
    exact (highest tag _ _ hx).trans h₂.le
  have hu' : ∀ x ∈ (toE H).support, 2*x 2+3*x 3 ≤ 6 := by
    intro x hx
    have he : ord x≤6 := (highest Fin.val _ _ hx).trans h₃.le
    rw [ord_eq] at he
    omega
  have he : 2≤r₀ := by
    rw [←h₁]
    exact Finset.sup_le fun x hx => by rw [Clipped.tag_eq];have := hm x hx;omega
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    change mark r₀ x ≤ _
    rw [mark_eq];have := hm x hx;have := hu' x hx;split <;> omega
  have hz : topPair (toE H) ≤ spanIndex r₀ (toE H)/2 := by
    refine Finset.sup_le fun x hx => ?_
    rw [tag_eq]
    have hx' : mark r₀ x ≤ spanIndex r₀ (toE H) := highest _ _ _ hx
    rw [mark_eq] at hx'
    split at hx' <;> omega
  omega

theorem project_capC (φ : MvPolynomial Coord E →ₐ[E] L) (hP : P ∈ shelf k l a w z q₀) :
    Banner.project k φ P ∈ roofC φ l a w z q₀ r₀ (w+1) := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply tail_memC.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨ha,hw,hz,hq⟩ := Hinge.inside.mp (member.mp (hf i) _ hx)
  refine strip_memC.mpr ⟨ha,hw,hz,hq,?_⟩
  rw [mark_eq];rw [ord_eq] at hw;split <;> omega

structure Funded (b u L h l a w z q₀ r₀ m e δ c : ℕ) : Prop where
  meter : MeterC b u a w z q₀ r₀ m e δ
  labels : a≤l
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ r₀ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ r₀ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀)
    (hp : ∀ P ∈ shelf k l a w z q₀,π P ∈ shelf k l a w z q₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ r₀ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (spanIndex r₀ (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roofC φ l a w z q₀ r₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ from ⟨le_rfl,le_rfl,hZ.le,hQ.le⟩)
  have h₁ := archive_surplusC hh hD hM.labels hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((base_top H).trans hZ) hM.meter.cap ((base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) hZ hQ store_le
    (roof_startC φ l a w z q₀ r₀) (roof_monoC φ l a w z q₀ r₀)
    (fun _ => roof_finiteC) (fun t _ => hr t)
    (fun P hP => project_capC φ (palette_mono le_rfl stock_le (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩


end Aster71.DoubleCut
end
end
end DoubleInterpolation
end

/- CroppedInterpolation -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def stripC (a w z r : ℕ) := (Contact.entries a w z).filter (fun x => Banner.tail x<r)

def tailBoxC (E : Type) [Field E] (a w z r : ℕ) :=
  restrictSupport E (↑(stripC a w z r) : Set Shape)

theorem strip_memC : x∈stripC a w z r ↔ x.degree≤a ∧ ord x≤w ∧ x 3≤z ∧ Banner.tail x<r := by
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
    F.totalDegree≤a ∧ idx F≤w ∧ endWeight F≤z ∧ width F<r := by
  rw [tail_memC]
  constructor
  · intro h
    obtain ⟨x,hx,hg⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
      (fun y => Finsupp.weight scale y)
    refine ⟨Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).1,
      Finset.sup_le fun x hx => (strip_memC.mp (h x hx)).2.1,?_,?_⟩
    · exact Finset.sup_le fun x hx => (tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
    rw [width,weightedTotalDegree,hg]
    exact (strip_memC.mp (h x hx)).2.2.2
  rintro ⟨ha,hw,hz,hr⟩ x hx
  exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
    (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hz),
    (highest scale F _ hx).trans_lt hr⟩

instance tail_finite_spaceC : Module.Finite E (tailBoxC E a w z r) :=
  Module.Finite.of_basis (basisRestrictSupport E _)

theorem tail_sizeC (E : Type) [Field E] (a w z r : ℕ) :
    finrank E (tailBoxC E a w z r)=(stripC a w z r).card := by
  rw [tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
  exact Fintype.card_coe _

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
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
  tailBoxC E (a-H.totalDegree) (w-idx H) (z-2) (r-width H)

def tailViewC (φ : MvPolynomial Coord E →ₐ[E] L) (a w z r : ℕ) :=
  (tailBoxC E a w z r).map φ.toLinearMap

instance view_finiteC : Module.Finite E (tailViewC φ a w z r) := by
  unfold tailViewC
  infer_instance

theorem tail_productC (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z) :
    H*F ∈ tailBoxC E a w z r ↔ F ∈ residualTailC H a w z r := by
  by_cases he : F=0
  · rw [he,mul_zero]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
    idx,width,endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
  simp only [idx,width,endWeight] at ht hu ⊢
  omega

theorem tail_kernelC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z)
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

theorem tail_rank_sumC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a) (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z)
    (r : ℕ) : finrank E (tailViewC φ a w z r)+(stripC (a-H.totalDegree) (w-idx H) (z-2) (r-width H)).card =
      (stripC a w z r).card := by
  have hx : Function.Injective (LinearMap.mulLeft E H) := fun _ _ he => mul_left_cancel₀ hh he
  have hg := (φ.toLinearMap.domRestrict (tailBoxC E a w z r)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz,inj_map_dim _ hx,
    residualTailC,tail_sizeC,tail_sizeC] at hg
  exact hg

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4


open Aster71.Banner
variable {a b c d e f g h i j l m n p q r s t u v w z : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial Coord E →ₐ[E] L} {x : Shape}
  {F G H : MvPolynomial Coord E}

def rowC (a w z q t : ℕ) := (Contact.entries a w z).filter (fun x => Banner.tail x+q=t)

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

def incrementC (a w z b u q t : ℕ) := (rowC a w z 0 t).card-(rowC (a-b) (w-u) (z-2) q t).card

theorem view_incrementC (hp : principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z) (t : ℕ) :
    finrank E (tailViewC φ a w z (t+1)) = finrank E (tailViewC φ a w z t)+
      incrementC a w z H.totalDegree (idx H) (width H) t ∧
    (rowC (a-H.totalDegree) (w-idx H) (z-2) (width H) t).card≤(rowC a w z 0 t).card := by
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
    (hu : idx H≤w) (ht : endWeight H=2) (hz : 2≤z) (l t : ℕ) :
    finrank E (roofC φ l a w z (t+1)) = finrank E (roofC φ l a w z t)+
      (l+1)*incrementC a w z H.totalDegree (idx H) (width H) t := by
  rw [roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz t).1,mul_add]

end Aster71.Clipped
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Clipped
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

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

theorem base_top (H : Form k) : endWeight (toE H) = endWeight H := by
  unfold endWeight weightedTotalDegree
  rw [base_support]

theorem top_width (ht : endWeight H = 2) (hu : Raw.index H = 6) :
    Banner.width (toE H) = 6 := by
  have hv : Banner.width (toE H) ≤ 6 := (width_bound _).trans ((Raw.base_index _).le.trans hu.le)
  apply le_antisymm hv
  have he : endWeight (toE H) = 2 := (base_top H).trans ht
  by_contra! hw
  have hu' : endWeight (toE H) ≤ 1 := by
    refine Finset.sup_le fun x hx => ?_
    rw [tag_eq]
    have hh : Banner.tail x ≤ Banner.width (toE H) := highest scale _ x hx
    rw [tail_eq] at hh
    omega
  omega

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
  exact strip_memC.mpr ⟨ha,hw,hz,by rw [tail_eq];rw [ord_eq] at hw;omega⟩

theorem widen_roof (φ : MvPolynomial Coord E →ₐ[E] L) :
    roofC φ l a w z t ≤ roof φ l a w t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine tail_mem.mpr fun x hx => ?_
  obtain ⟨hd,hw,_,ht⟩ := strip_memC.mp (tail_memC.mp hF _ hx)
  exact strip_mem.mpr ⟨hd,hw,ht⟩

structure Funded (b u L h l a w z m e δ c : ℕ) : Prop where
  meter : MeterC b u a w z m e δ
  large : Fits a w z
  small : Fits (a-b) (w-u) (z-2)
  labels : a≤l
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateC (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : endWeight H = 2)
    (hp : ∀ P ∈ rackC k l a w z,π P ∈ rackC k l a w z)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z m e δ c)
    (ht : ∑ t ∈ range (w+1),
      incrementC a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := clipped_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ endWeight H≤2 from ⟨le_rfl,le_rfl,hZ.le⟩)
  have h₁ := archive_surplusC hh hD hM.large hM.small hM.labels hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) hZ store_le
    (roof_startC φ l a w z) (roof_monoC φ l a w z)
    (fun _ => roof_finiteC) (fun t _ => hr t)
    (fun P hP => project_capC φ (palette_mono le_rfl phys_le (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Aster71.Clipped
end
end
end

/- BevelInterpolation -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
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


structure Funded (b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c : ℕ) : Prop where
  meter : MeterC b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

theorem interpolateDouble (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H=r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ DoubleCut.roofC φ l a w z q₀ r₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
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


theorem interpolateCrop (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = 2) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      Clipped.incrementC a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤2 ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := Clipped.roof_incrementC hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (Clipped.roof_startC φ l a w z) (Clipped.roof_monoC φ l a w z)
    (fun _ => Clipped.roof_finiteC) (fun t _ => hr t)
    (fun P hP => Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,Clipped.widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩


theorem interpolateFull (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : Funded H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_surplusC hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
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
end
end

/- CroppedPages -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Clipped Biv Banner Contact
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z : ℕ}
variable {L δ i' h' k' : ℕ}

def fitsTest (a w z : ℕ) :=
  decide (w≤a ∧ 3*(z+1)≤w ∧ poleFast (a-(z+1)) (w-3*(z+1)) ≤ poleFast a w)

theorem fits_sound (h : fitsTest a w z=true) : Clipped.Fits a w z := by
  rw [fitsTest,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2⟩
def hotC (a w z : ℕ) :=
  let n := a+2*w
  let v := w-3*(z+1)
  decide (2*w≤a ∧ 3*(z+1)≤w ∧
    costFast a w n = n*massFast a w-1*degFast a w ∧
    costFast (a-z-1) v n = n*massFast (a-z-1) v-1*degFast (a-z-1) v)

theorem hotC_sound (h : hotC a w z=true) : BalancedC a w z (a+2*w) := by
  simp only [hotC,decide_eq_true_eq] at h
  obtain ⟨ha,hw,h₁,h₂⟩ := h
  exact ⟨le_rfl,Trim.balance ha (n:=w-3*(z+1)) (by omega) rfl h₁ h₂⟩

end Aster71.Swell
end
end
end
/- PairShift -/
set_option linter.all false
section
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1600000
namespace Aster71.Hinge
open Finset
variable {a w p P R b m k v r t j u δ : ℕ}

theorem odd_tail (hR : 0<R) (hv : m+P+R≤a+v) :
    tail a m P R ≤ tail a m P (R-1) + (R+1)*triangle (v-1) := by
  unfold tail
  rw [sum_range_succ']
  rw [Nat.sub_zero,show R-1+1=R by omega]
  refine Nat.add_le_add (sum_le_sum fun i hi => ?_) ?_
  · rw [show R-(i+1)=R-1-i by omega]
  unfold tailLoss
  rw [show (R+1)*triangle (v-1) = ∑ _ ∈ range (R+1), triangle (v-1) by rw [sum_const,card_range,smul_eq_mul]]
  exact sum_le_sum fun i _ => (loss_mono _ (by omega : m+P+R-(a+2*i)≤v)).trans (budget_loss ..)

def spare (w p : ℕ) := 2*tri (w/2-p)
theorem odd_correction (hw : w%2=1) (hp : 2*p≤w) :
    correction a w p m ≤ correction a (w-1) p m +
      spare w p * triangle (peak a w p m-1) := by
  rw [correction,correction,spare,tri_eq,triangle,show (w-1)/2=w/2 by omega,
    mul_sum,sum_mul,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  rw [show w-1-2*(p+1+i)=w-2*(p+1+i)-1 by omega,
      show 2*(w/2-p-i)=w-2*(p+1+i)+1 by omega]
  exact odd_tail (by omega) (by unfold peak;omega)

def budgetPair (a w p m b u r j : ℕ) :=
  if u=6 then budgetTail a w p m b r j else
    budgetTail a (w-1) p m b r j + spare w p * tri (peak a w p m-1)

theorem pair_correction (hp : 3≤p) (hw : 2*(p+1)+1≤w) (hb : b≤a) (hj : j≤m)
    (hu : u=6 ∨ u=7 ∧ w%2=1) (hr : r=2 ∨ r=3) :
    correction a w p m ≤ correction (a-b) (w-u) (p-r) (m-j) + budgetPair a w p m b u r j := by
  unfold budgetPair
  rcases hu with rfl|⟨rfl,ho⟩
  · rw [if_pos rfl]
    exact both hp (by omega) hb hj hr
  rw [if_neg (by decide : ¬ (7:ℕ)=6),tri_eq,←Nat.add_assoc,show w-7=w-1-6 by omega]
  exact (odd_correction ho (by omega)).trans
    (Nat.add_le_add_right (both hp (by omega) hb hj hr) _)

def pairFee (a w k m b u t j : ℕ) :=
  Trim.changeFee (w-3*(k+1)) (w-u-3*(k-t+1)) (Trim.arg w m a k)
    (Trim.arg (w-u) (m-j) (a-b) (k-t))

def pairApproved (a w k p b u t r m δ j : ℕ) : Bool :=
  allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
    decide (b≤a ∧ j≤m ∧ w-u-3*(k-t+1)≤w-3*(k+1) ∧ 3≤p ∧ 2*(p+1)+1≤w ∧
      (u=6 ∨ u=7 ∧ w%2=1) ∧ (r=2 ∨ r=3) ∧
      value a w k p m + 12*(pairFee a w k m b u t j + budgetPair a w p m b u r j : ℕ) ≤
      12*(δ:ℤ) + value (a-b) (w-u) (k-t) (p-r) (m-j))

theorem pairApproved_le (h : pairApproved a w k p b u t r m δ j=true) :
    bill a w k p m ≤ δ + bill (a-b) (w-u) (k-t) (p-r) (m-j) := by
  simp only [pairApproved,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hu,hr,hg⟩ := h
  have x := bill_value (allowed_scope h₁)
  have y := bill_value (allowed_scope h₂)
  have he := pair_correction hp hw hb hj hu hr
  have hf : Trim.errorFix (a-b) (w-u) (k-t) (m-j) ≤ Trim.errorFix a w k m + pairFee a w k m b u t j := by
    unfold Trim.errorFix pairFee
    exact Trim.change_bound hk (Nat.sub_le k t)
  omega
end Aster71.Hinge
end
