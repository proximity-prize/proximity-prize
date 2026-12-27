import ProximityPrize.SubmissionLower.CroppedRank
import ProximityPrize.SubmissionLower.Arc024
import ProximityPrize.SubmissionLower.CroppedFee
set_option Elab.async false
set_option linter.all false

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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}
structure MeterC (b u a w z m e δ : ℕ) : Prop where
  size : b ≤ a
  width : u ≤ w
  cap : 2 ≤ z
  high : ∃ n,m ≤ n ∧ BalancedC (a-b) (w-u) (z-2) n
  localFee : ∀ j ≤ b+u,
    cost a w z (m-e*j) ≤ δ + cost (a-b) (w-u) (z-2) (m-(e+1)*j)

variable {δ : ℕ}

theorem MeterC.fee [CharP k 2130706433] (h : MeterC H.totalDegree (Raw.index H) a w z m e δ)
    (hh : H ∈ box k H.totalDegree (Raw.index H) 2) (hH : Atom R H) (hp : Precision α β H j) (d n : ℕ) :
    finrank k ((physical k a w z d n).map
      (modTestC H α β (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*j))) ≤ δ := by
  obtain ⟨t,ht,hb⟩ := h.high
  have hh := modTest_boundC (H:=H) hh
    h.size h.width h.cap hp hb (show m-e*j-j ≤ t by omega)
    (physical k a w z d n) phys_le
  have hl := h.localFee j (contact_bound hH hp.divides)
  rw [Nat.succ_mul,←Nat.sub_sub] at hl
  exact Nat.le_of_add_le_add_right (hh.trans hl)


section
def reserveC (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (a w z d n : ℕ) : Submodule k (Form k) where
  carrier := {F | F ∈ physical k a w z d n ∧ congruent pin msg μ H F}
  zero_mem' := ⟨zero_mem _,fun _ => ⟨0,by rw [mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
  add_mem' := by
    rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
    refine ⟨Submodule.add_mem _ hF hG,fun i => ?_⟩
    obtain ⟨F',hf⟩ := h₁ i
    obtain ⟨G',hg⟩ := h₂ i
    use F'+G'
    rw [mul_add,add_sub_add_comm,map_add]
    exact dvd_add hf hg
  smul_mem' := by
    rintro c F ⟨hF,hh⟩
    refine ⟨Submodule.smul_mem _ _ hF,fun i => ?_⟩
    obtain ⟨G,hg⟩ := hh i
    use c • G
    rw [mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
    exact dvd_mul_of_dvd_right hg _

theorem in_reserveC : F ∈ reserveC pin msg μ H a w z d n ↔
    F ∈ physical k a w z d n ∧ congruent pin msg μ H F := Iff.rfl

theorem reserve_leC : reserveC pin msg μ H a w z d n ≤ physical k a w z d n :=
  fun _ hf => hf.1

instance finite_reserveC : Module.Finite k (reserveC pin msg μ H a w z d n) :=
  Submodule.finiteDimensional_of_le reserve_leC

variable [Fintype ι]

theorem reserve_boundC [CharP k 2130706433] (h : MeterC H.totalDegree (Raw.index H) a w z m e δ)
    (hh : H ∈ box k H.totalDegree (Raw.index H) 2) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    columns a w z d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z d n) := by
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w z d n)
    (W:=reserveC pin msg (fun i => m-e*μ i) H a w z d n) (P:=T) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,hg⟩)
  rw [physical_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => h.fee hh hH (hp i) d n

end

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


def rackC (k : Type) [Field k] (l a w z : ℕ) := Banner.palette l (box k a w z)

theorem in_rackC : P ∈ rackC k l a w z ↔
    P.natDegree≤l ∧ ∀ i,P.coeff i ∈ box k a w z := mem_palette

theorem rackC_le : rackC k l a w z ≤ rack k l a w :=
  palette_mono le_rfl (fun _ h => (caps.mp h).1)

theorem rack_productC (hF : F ∈ box k b u r) (hP : P ∈ rackC k l a w z) :
    LC F * P ∈ rackC k l (b+a) (u+w) (r+z) := by
  obtain ⟨hd,h⟩ := in_rackC.mp hP
  refine in_rackC.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact product hF (h i)

theorem rack_constC (D : Polynomial k) (hP : P ∈ rackC k l a w z) :
    LC (cc D) * P ∈ rackC k l a w z := by
  simpa only [zero_add] using rack_productC (const_box (a:=0) (w:=0) D) hP

theorem rack_cC (hF : F ∈ box k a w z) : LC F ∈ rackC k 0 a w z := by
  refine in_rackC.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_xC (hP : P ∈ rackC k l a w z) : P*LV ∈ rackC k (l+1) a w z := by
  obtain ⟨hd,hf⟩ := in_rackC.mp hP
  refine in_rackC.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_lineC (hP : P ∈ rackC k l a w z) (A B : Polynomial k) :
    P*line A B ∈ rackC k (l+1) a w z := by
  have h₁ := rack_constC A (rack_xC hP)
  have h₂ := rack_constC B hP
  rw [Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : rackC k l a w z ≤ rackC k (l+1) a w z := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_powC (hP : P ∈ rackC k l a w z) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ rackC k (l+i) a w z := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_lineC ih A B

theorem polar_rackC (hP : P ∈ rackC k l a w z) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ rackC k l a w z := by
  obtain ⟨hd,hf⟩ := in_rackC.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem stable_axis (A : Axis k) (P : Labels k) (hp : P ∈ rackC k l a w z) :
    A.swap l P ∈ rackC k l a w z :=
  polar_rackC hp _ _ _ _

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


theorem tag_past (hP : P ∈ rackC k l a w z) (i : ℕ) :
    WeightCap tag z ((Polynomial.taylor (xx 0) P).coeff i) := by
  rw [Polynomial.taylor_coeff,Polynomial.eval_eq_sum,Polynomial.sum_def]
  apply WeightCap.sum
  intro j _
  rw [Polynomial.hasseDeriv_coeff]
  have hf := (caps.mp ((in_rackC.mp hP).2 (j+i))).2
  have hc : WeightCap tag 0 (((j+i).choose i:ℕ):Form k) := by
    rw [← map_natCast (MvPolynomial.C (σ:=Coord) (R:=Polynomial k))]
    exact WeightCap.const _
  have hv : WeightCap tag 0 (xx 0 : Form k) := WeightCap.var 0
  exact ((hc.mul hf).mul (hv.pow j)).mono (by omega)

theorem divisible_x3 (F : Form k) (D : Polynomial k) (t : ℕ) :
    cc D ∣ (xx 3 : Form k)^t * F ↔ cc D ∣ F := by
  constructor
  · intro h
    rw [C_dvd_iff_dvd_coeff] at h ⊢
    intro x
    have hh := h (Finsupp.single 3 t+x)
    rwa [MvPolynomial.X_pow_eq_monomial,coeff_monomial_mul,one_mul] at hh
  · intro hd; exact dvd_mul_of_dvd_right hd _

theorem pole_raised (S : Labels k) (D : Polynomial k) (b t : ℕ) :
    LC (xx 3 ^ t)*S ∈ atPole D b ↔ S ∈ atPole D b := by
  rw [at_iff,at_iff]
  simp only [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,
    ←map_pow,divisible_x3]

theorem split_cancellation (hP : P ∈ rackC k l a w z)
    (he : P-LC (xx 3^(z+1))*S ∈ atPole D b) : P ∈ atPole D b := by
  rw [at_iff] at he ⊢
  intro i hi
  have hv := he i hi
  rw [map_sub,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_sub,
    Polynomial.coeff_C_mul,←map_pow,C_dvd_iff_dvd_coeff] at hv
  rw [←map_pow,C_dvd_iff_dvd_coeff]
  intro x
  by_cases ht : x 3 ≤ z
  · specialize hv x
    have hn : ¬ Finsupp.single (3:Coord) (z+1) ≤ x := by
      intro h
      have hh := h 3
      simp only [Finsupp.single_eq_same] at hh
      omega
    rw [MvPolynomial.coeff_sub,X_pow_eq_monomial,coeff_monomial_mul',if_neg hn,sub_zero] at hv
    exact hv
  · have hh : x ∉ ((Polynomial.taylor (xx 0) P).coeff i).support :=
      fun hx => ht (by rw [←tag_eq];exact tag_past hP i x hx)
    rw [notMem_support_iff.mp hh]
    exact dvd_zero _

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


open Aster71.Trim

theorem mono_in_box (hx : x ∈ Contact.entries a w z) (A : Polynomial k) :
    MvPolynomial.monomial x A ∈ box k a w z := by
  refine mem_box.mpr fun y hy => ?_
  have he : y=x := mem_singleton.mp (support_monomial_subset hy)
  rwa [he]

theorem raise_rack (ha : z≤a) (hw : 3*z≤w) (hP : P ∈ rack k l (a-z) (w-3*z)) :
    LC (xx 3 ^ z)*P ∈ rack k l a w := by
  have hx : Finsupp.single 3 z ∈ Contact.entries z (3*z) (3*z) := by
    rw [entry,ord_eq,Finsupp.degree_single]
    norm_num [Finsupp.single_apply]
    omega
  have ht : (xx 3:Form k)^z ∈ box k z (3*z) (3*z) := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact mono_in_box hx _
  have hd := rack_product ht hP
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at hd

theorem const_power (hF : F ∈ box k a w z) (hi : i≤l) :
    LC F * LV^i ∈ rackC k l a w z := by
  have hh : LC F * LV^i ∈ rackC k (0+i) a w z := by
    clear hi
    induction i with
    | zero => rw [pow_zero,mul_one];exact rack_cC hF
    | succ i ih =>
      rw [pow_succ,←mul_assoc,←Nat.add_assoc]
      exact rack_xC ih
  exact palette_mono (by omega : 0+i≤l) le_rfl hh

theorem loose_eq : rackC k l a w w = rack k l a w := rfl

def raised (k : Type) [Field k] (l a w j : ℕ) : Submodule k (Labels k) :=
  (rack k l (a-j) (w-3*j)).map (LinearMap.mulLeft k (Polynomial.C ((MvPolynomial.X 3 : Form k)^j)))

theorem rack_sum (k : Type) [Field k] (l : ℕ) (ha : z+1≤a) (hw : 3*(z+1)≤w) :
    rack k l a w = rackC k l a w z ⊔ raised k l a w (z+1) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨hd,hf⟩ := in_rack.mp hP
    rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hh := hf i
    generalize P.coeff i = F at hh ⊢
    rw [F.as_sum,map_sum,sum_mul]
    refine Submodule.sum_mem _ fun x hx => ?_
    obtain ⟨hd',ho,_⟩ := entry.mp (mem_box.mp hh x hx)
    by_cases ht : x 3 ≤ z
    · exact Submodule.mem_sup_left (const_power
        (mono_in_box (entry.mpr ⟨hd',ho,ht⟩) _) hi')
    · apply Submodule.mem_sup_right
      let y := Trim.sub3 (z+1) x
      have hxy : Trim.add3 (z+1) y=x := Trim.add3_sub3 x (by omega)
      have hy : y ∈ Contact.entries (a-(z+1)) (w-3*(z+1)) (w-3*(z+1)) := by
        have h₁ := Trim.add3_degree y (z+1)
        have h₂ := Trim.add3_order y (z+1)
        rw [hxy] at h₁ h₂
        have := ord_eq y
        rw [entry]
        omega
      refine ⟨_,const_power (mono_in_box hy (F.coeff x)) hi',?_⟩
      rw [LinearMap.mulLeft_apply,←mul_assoc,←Polynomial.C_mul,mul_comm ((MvPolynomial.X 3 : Form k) ^ (z+1)),←monomial_add_single]
      unfold Trim.add3 at hxy
      rw [hxy]
  · refine sup_le rackC_le ?_
    rintro _ ⟨S,hS,rfl⟩
    exact raise_rack ha hw hS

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


def shortPole (D : Polynomial k) (l a w z b : ℕ) :=
  (rackC k l a w z).map (testPole D b)

def longPole (D : Polynomial k) (l a w z b : ℕ) :=
  (raised k l a w z).map (testPole D b)

theorem short_le : shortPole D l a w z b ≤ poleImage D l a w b :=
  Submodule.map_mono rackC_le

theorem long_le (ha : z≤a) (hw : 3*z≤w) : longPole D l a w z b ≤ poleImage D l a w b := by
  apply Submodule.map_mono
  rintro _ ⟨P,hP,rfl⟩
  exact raise_rack ha hw hP

theorem long_rank (D : Polynomial k) (l a w z b : ℕ) :
    finrank k (longPole D l a w z b) = finrank k (poleImage D l (a-z) (w-3*z) b) := by
  let V := rack k l (a-z) (w-3*z)
  let θ : Labels k →ₗ[k] Labels k := LinearMap.mulLeft k (LC (xx 3 ^ z))
  let f := testPole D b
  have h (S : Labels k) : (f.comp θ) S = 0 ↔ f S = 0 := by
    change testPole D b (LC (xx 3 ^ z) * S) = 0 ↔ testPole D b S = 0
    exact pole_eq_zero.trans ((pole_raised S D b z).trans pole_eq_zero.symm)
  have he := Contact.same_rank V (f.comp θ) f h
  rw [Submodule.map_comp] at he
  exact he

theorem short_separate (D : Polynomial k) (l a w z b : ℕ) :
    Disjoint (shortPole D l a w z b) (longPole D l a w (z+1) b) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P,hP,rfl⟩ ⟨_,⟨S,hS,rfl⟩,he⟩
  rw [LinearMap.mulLeft_apply] at he
  rw [pole_eq_zero]
  apply split_cancellation (S:=S) hP
  rw [←pole_eq_zero,map_sub,he,sub_self]

theorem short_rank (hD : 0<D.natDegree) (ha : z+1≤a) (hw : 3*(z+1)≤w) (l b : ℕ) :
    finrank k (poleImage D l a w b) = finrank k (shortPole D l a w z b) +
      finrank k (poleImage D l (a-(z+1)) (w-3*(z+1)) b) := by
  haveI : Module.Finite k (poleImage D l a w b) := pole_finite hD l a w b
  haveI : Module.Finite k (shortPole D l a w z b) :=
    Submodule.finiteDimensional_of_le short_le
  haveI : Module.Finite k (longPole D l a w (z+1) b) :=
    Submodule.finiteDimensional_of_le (long_le ha hw)
  have hs : poleImage D l a w b =
      shortPole D l a w z b ⊔ longPole D l a w (z+1) b := by
    rw [poleImage,rack_sum k l ha hw,Submodule.map_sup];rfl
  rw [hs,add_dim _ _ (short_separate ..),long_rank]

end Aster71.Clipped
end
end
