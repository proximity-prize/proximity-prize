import ProximityPrize.SubmissionLower.LegacyPart122
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.FirstOrder.AgreementCounting
set_option linter.all false

set_option Elab.async false

section GroupLegacyPart123
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Square
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
variable {a d e H n : ℕ} {s : Finset F}
local notation "Bi" => Polynomial (Polynomial F)
variable {R : Polynomial (Polynomial F)}
theorem thick_eval (R : Bi) (hR : narrow R H) (L : F[X] →ₗ[F] F) :
    ∃ p : F[X], p.natDegree ≤ H ∧ ∀ z : F, eval z p = L (R.map (evalRingHom z)) := by
  refine ⟨∑ i ∈ R.support, R.coeff i * C (L (Polynomial.X^i)), ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_mul_C_le _ _).trans (hR i)
  intro z
  have he : R.map (evalRingHom z) = ∑ i ∈ R.support, eval z (R.coeff i) • Polynomial.X^i := by
    conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
    change (mapRingHom (evalRingHom z)) _ = _
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [coe_mapRingHom,C_mul',Polynomial.map_smul,Polynomial.map_pow,map_X]
    rfl
  rw [eval_finsetSum,he,map_sum]
  exact sum_congr rfl fun i _ => by simp
end Koala73.Square
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Soft
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {g : Decoders}
open Koala73.Square
local notation "BK" => Polynomial (Polynomial K)
abbrev atS (R : BK) (z : K) : K[X] := R.map (evalRingHom z)
theorem low_of_narrow {R : Polynomial (Polynomial K)} (hr : narrow R H) :
    low s (atS R) H := by
  intro L
  obtain ⟨p,hp,he⟩ := thick_eval R hr L
  exact ⟨p,hp,fun z _ => he z⟩
end Koala73.Slices.Soft
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
abbrev Form2 := MvPolynomial (Fin 2) K
abbrev Form3 := MvPolynomial (Fin 3) K
def below (w : ν → ℕ) : Set (ν →₀ ℕ) := {j | ∀ i, j i ≤ w i}
def choices (w : ν → ℕ) : ↥(below w) ≃ ((i : ν) → Fin (w i + 1)) where
  toFun j i := ⟨j.val i,Nat.lt_succ_of_le (j.property i)⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).val,
    fun i => by simp;exact Nat.le_of_lt_succ (a i).isLt⟩
  left_inv j := by ext; simp
  right_inv a := by ext; simp
def space (w : ν → ℕ) := restrictSupport K (below w)
instance finite_space : Module.Finite K (space w) := by
  let _ := Fintype.ofEquiv _ (choices w).symm
  exact Module.Finite.of_basis (basisRestrictSupport K (below w))
theorem dimension (w : ν → ℕ) : finrank K (space w) = ∏ i, (w i + 1) := by
  let _ := Fintype.ofEquiv _ (choices w).symm
  unfold space
  rw [finrank_eq_card_basis (basisRestrictSupport K (below w)),Fintype.card_congr (choices w),
    Fintype.card_pi]
  simp only [Fintype.card_fin]
omit [Fintype ν] in
theorem in_space (r : MvPolynomial ν K) : r ∈ space w ↔ ∀ i, degreeOf i r ≤ w i := by
  rw [space,mem_restrictSupport_iff]
  constructor
  · intro h i; exact degreeOf_le_iff.mpr fun j hj => h hj i
  intro h j hj i
  exact degreeOf_le_iff.mp (h i) j hj
def bd2 (a b : ℕ) : Fin 2 → ℕ := ![a,b]
def bd3 (d a b : ℕ) : Fin 3 → ℕ := ![d,a,b]
theorem volume2 (a b : ℕ) : finrank K (space (bd2 a b)) = (a+1)*(b+1) := by
  simp [dimension,bd2,Fin.prod_univ_succ]
theorem volume3 (d a b : ℕ) :
    finrank K (space (bd3 d a b)) = (d+1)*((a+1)*(b+1)) := by
  simp [dimension,bd3,Fin.prod_univ_succ]
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
abbrev Form := MvPolynomial (Fin 5) K
abbrev Powers := Fin 5 →₀ ℕ
def height (d : ℕ) : Fin 5 → ℕ := ![1,0,0,d,d]
def values : Fin 5 → ℕ := ![0,0,0,1,1]
def joint : Fin 5 → ℕ := ![0,1,1,1,1]
def seeds : Fin 3 → ℕ := ![0,1,1]
open Finsupp (weight)
theorem ht (d : ℕ) (i : Powers) : weight (height d) i = i 0 + d*(i 3+i 4) := by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_succ,height];ring
theorem val_wt (i : Powers) : weight values i = i 3+i 4 := by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_succ,values]
theorem both (i : Powers) : weight joint i = i 1+i 2+(i 3+i 4) := by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_succ,joint,add_assoc]
theorem seed_wt (i : Fin 3 →₀ ℕ) : weight seeds i = i 1+i 2 := by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_succ,seeds]
def slots (d n B H : ℕ) : Set Powers :=
  {i | i 0 + d*(i 3+i 4) < n ∧ i 3+i 4 ≤ B ∧ i 1+i 2+(i 3+i 4) ≤ H}
def box (d n B H : ℕ) := restrictSupport K (slots d n B H)
abbrev Pair (a : ℕ) := Σ t : Fin (a+1), Fin (t.val+1)
abbrev Ticket (d n B H : ℕ) := Σ j : Fin (min B H+1),
    Fin (n-d*j.val) × Fin (j.val+1) × Pair (H-j.val)
theorem ticket_ext {l k : Ticket d n B H} (h₁ : l.1.val = k.1.val)
    (h₂ : l.2.1.val = k.2.1.val) (h₃ : l.2.2.1.val = k.2.2.1.val)
    (h₄ : l.2.2.2.1.val = k.2.2.2.1.val) (h₅ : l.2.2.2.2.val = k.2.2.2.2.val) :
    l = k := by
  rcases l with ⟨i,x,y,z,t⟩
  rcases k with ⟨i',x',y',z',t'⟩
  dsimp at *
  have he : i = i' := Fin.ext h₁
  subst i'
  have hf : z = z' := Fin.ext h₄
  subst z'
  rw [Fin.ext h₂,Fin.ext h₃,Fin.ext h₅]
def issue (i : ↥(slots d n B H)) : Ticket d n B H :=
  have hl : i.val 0 + d*(i.val 3+i.val 4) < n := i.property.1
  have hx : i.val 3+i.val 4 ≤ B := i.property.2.1
  have hy : i.val 1+i.val 2+(i.val 3+i.val 4) ≤ H := i.property.2.2
  ⟨⟨i.val 3+i.val 4,by omega⟩,⟨i.val 0,by dsimp;omega⟩,⟨i.val 3,by dsimp;omega⟩,
    ⟨i.val 1+i.val 2,by dsimp;omega⟩,⟨i.val 1,by dsimp;omega⟩⟩
def read (v : Ticket d n B H) : ↥(slots d n B H) :=
  ⟨Finsupp.equivFunOnFinite.symm ![v.2.1.val,v.2.2.2.2.val,v.2.2.2.1.val-v.2.2.2.2.val,
    v.2.2.1.val,v.1.val-v.2.2.1.val],by
    rcases v with ⟨j,x,y,z,t⟩
    have hx := x.isLt
    have hz := z.isLt
    have hy : y.val ≤ j.val := Nat.le_of_lt_succ y.isLt
    have ht : t.val ≤ z.val := Nat.le_of_lt_succ t.isLt
    simp [slots,Nat.add_sub_of_le hy,Nat.add_sub_of_le ht]
    omega⟩
def listing (d n B H : ℕ) : ↥(slots d n B H) ≃ Ticket d n B H where
  toFun := issue
  invFun := read
  left_inv i := by
    apply Subtype.ext
    ext j
    fin_cases j <;> simp [read,issue]
  right_inv v := by
    rcases v with ⟨j,x,y,z,t⟩
    have hy : y.val ≤ j.val := Nat.le_of_lt_succ y.isLt
    have ht : t.val ≤ z.val := Nat.le_of_lt_succ t.isLt
    apply ticket_ext <;> simp [issue,read,Nat.add_sub_of_le hy,Nat.add_sub_of_le ht]
instance finite_box : Module.Finite K (box d n B H) := by
  let _ := Fintype.ofEquiv _ (listing d n B H).symm
  exact Module.Finite.of_basis (basisRestrictSupport K (slots d n B H))
theorem pairs (a : ℕ) : Fintype.card (Pair a) = (a+2)*(a+1)/2 := by
  simp only [Pair,Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1),sum_add_distrib,sum_range_id,
    sum_const,card_range,smul_eq_mul,mul_one]
  rw [show (a+2)*(a+1) = (a+1)*(a+1-1)+2*(a+1) by rw [Nat.add_sub_cancel];ring]
  omega
def volume (d n B H : ℕ) := ∑ j ∈ range (min B H+1),
  (n-d*j)*((j+1)*(((H-j+2)*(H-j+1))/2))
theorem size (d n B H : ℕ) : finrank K (box d n B H) = volume d n B H := by
  let _ := Fintype.ofEquiv _ (listing d n B H).symm
  unfold box
  rw [finrank_eq_card_basis (basisRestrictSupport K (slots d n B H)),
    Fintype.card_congr (listing d n B H),Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin,pairs]
  exact Fin.sum_univ_eq_sum_range (fun j => (n-d*j)*((j+1)*(((H-j+2)*(H-j+1))/2))) _
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
def tally : ℕ := 7 * 176547
def budget (r : ℕ) := 189 - 9*r
def left (r : ℕ) := volume 131071 tally 9 (budget r)
def spent (r : ℕ) := volume 131071 (tally - (131071+21905)) 8 (budget r-r)
def localCost (r : ℕ) := volume 1 7 6 (budget r)
def localBack (r : ℕ) := volume 1 6 5 (budget r-r)
theorem amount (lo : 1 ≤ r) (hi : r ≤ 16) :
    262144 * localCost r + spent r < left r + 262144 * localBack r := by
  interval_cases r <;> decide +kernel
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
abbrev layers := finSuccEquiv K 2
def look (x : K) : Form3 →+* Form2 :=
  (Polynomial.evalRingHom (C x)).comp layers.toAlgHom.toRingHom
theorem look_apply (x : K) (P : Form3) :
    look x P = Polynomial.eval (C x) (layers P) := rfl
theorem look_smul (x c : K) (P : Form3) : look x (c • P) = c • look x P := by
  rw [look_apply,look_apply,map_smul,Polynomial.eval_smul]
theorem look_degree (x : K) (P : Form3) (i : Fin 2) :
    degreeOf i (look x P) ≤ degreeOf i.succ P := by
  rw [look_apply,Polynomial.eval_eq_sum_range]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun k _ => ?_)
  rw [←map_pow]
  exact (degreeOf_mul_C_le ..).trans (degreeOf_coeff_finSuccEquiv P i k)
def feed (u : Words) (i : I) : Form2 := C (u 0 i) + MvPolynomial.X 0*C (u 1 i)
def feed' (u : Words) (i : I) : Form2 :=
  C (Soft.Twist.σ (u 0 i)) + MvPolynomial.X 1*C (Soft.Twist.σ (u 1 i))
theorem feed_degree (u : Words) (i : I) (j : Fin 2) :
    degreeOf j (feed u i) ≤ if j = 0 then 1 else 0 :=
  (degreeOf_add_le ..).trans (max_le (by simp) ((degreeOf_mul_C_le ..).trans_eq (degreeOf_X ..)))
theorem feed_degree' (u : Words) (i : I) (j : Fin 2) :
    degreeOf j (feed' u i) ≤ if j = 1 then 1 else 0 :=
  (degreeOf_add_le ..).trans (max_le (by simp) ((degreeOf_mul_C_le ..).trans_eq (degreeOf_X ..)))
abbrev Data (d t a b : ℕ) :=
  ↥(space (bd3 d a (b+1))) × ↥(space (bd3 t (a+1) b)) × ↥(space (bd3 176546 (a+1) (b+1)))
def site (u : Words) (i : I) : Data d t a b →ₗ[K] Form2 where
  toFun r := look (P1.node i) r.1.val * feed u i +
    look (P1.node i) r.2.1.val * feed' u i - look (P1.node i) r.2.2.val
  map_add' r s := by simp [add_mul];abel
  map_smul' c r := by simp [look_smul,smul_add,smul_sub]
theorem fits (u : Words) (i : I) (r : Data d t a b) :
    site u i r ∈ space (bd2 (a+1) (b+1)) := by
  apply (in_space _).mpr
  intro j
  have h₁ := (look_degree (P1.node i) r.1.val j).trans ((in_space _).mp r.1.property _)
  have h₂ := (look_degree (P1.node i) r.2.1.val j).trans ((in_space _).mp r.2.1.property _)
  have h₃ := (look_degree (P1.node i) r.2.2.val j).trans ((in_space _).mp r.2.2.property _)
  refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans ((Nat.add_le_add h₁ (feed_degree u i j)).trans ?_))
    ((degreeOf_mul_le ..).trans ((Nat.add_le_add h₂ (feed_degree' u i j)).trans ?_)))) (h₃.trans ?_))
  all_goals fin_cases j <;> simp [bd2,bd3]
def demand (u : Words) : Data d t a b →ₗ[K] (I → ↥(space (bd2 (a+1) (b+1)))) :=
  LinearMap.pi fun i => (site u i).codRestrict _ (fits u i)
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
structure Line (u : Words) where
  A : Form3
  B : Form3
  R : Form3
  live : A ≠ 0 ∨ B ≠ 0 ∨ R ≠ 0
  eqns : ∀ i, look (P1.node i) A * feed u i +
    look (P1.node i) B * feed' u i = look (P1.node i) R
def Bounds (T : Line u) (d t a b : ℕ) :=
  (∀ j, degreeOf j T.A ≤ bd3 d a (b+1) j) ∧
  (∀ j, degreeOf j T.B ≤ bd3 t (a+1) b j) ∧
  (∀ j, degreeOf j T.R ≤ bd3 176546 (a+1) (b+1) j)
def works (d t a b : ℕ) :=
  85597*((a+2)*(b+2)) < (d+1)*((a+1)*(b+2))+(t+1)*((a+2)*(b+1))
theorem data_size :
    finrank K (Data d t a b) =
    (d+1)*((a+1)*(b+2))+(t+1)*((a+2)*(b+1))+176547*((a+2)*(b+2)) := by
  rw [finrank_prod,finrank_prod,volume3,volume3,volume3]
  ring
theorem target_size :
    finrank K (I → ↥(space (bd2 (a+1) (b+1)))) = 262144*((a+2)*(b+2)) := by
  rw [finrank_pi_fintype]
  simp only [volume2,sum_const,card_univ,smul_eq_mul,Fintype.card_fin]
  rfl
theorem interpolate (u : Words) (hc : works d t a b) : ∃ T : Line u, Bounds T d t a b := by
  let L : Data d t a b →ₗ[K] (I → ↥(space (bd2 (a+1) (b+1)))) := demand u
  have hn : ¬ Function.Injective L := by
    intro he
    have hl := LinearMap.finrank_le_finrank_of_injective he
    rw [target_size,data_size] at hl
    unfold works at hc
    omega
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨x,y,he,hxy⟩ := hn
  let r := x-y
  have hv : r ≠ 0 := sub_ne_zero.mpr hxy
  have hz : demand u r = 0 := (map_sub L x y).trans (sub_eq_zero.mpr he)
  have hne : r.1.val ≠ 0 ∨ r.2.1.val ≠ 0 ∨ r.2.2.val ≠ 0 := by
    by_contra! ha
    exact hv (Prod.ext (Subtype.ext ha.1) (Prod.ext (Subtype.ext ha.2.1) (Subtype.ext ha.2.2)))
  refine ⟨⟨r.1.val,r.2.1.val,r.2.2.val,hne,?_⟩,(in_space _).mp r.1.property,
    (in_space _).mp r.2.1.property,(in_space _).mp r.2.2.property⟩
  intro i
  have hl : site u i r = 0 := congrArg Subtype.val (congrFun hz i)
  exact sub_eq_zero.mp hl
theorem four (u : Words) :
    (∃ T : Line u, Bounds T 40121 45475 85600 85600) ∧
    (∃ T : Line u, Bounds T 45475 40121 85600 85600) ∧
    (∃ T : Line u, Bounds T 45475 45475 7 150) ∧
    (∃ T : Line u, Bounds T 45475 45475 150 7) :=
  ⟨interpolate u (by unfold works;decide +kernel),interpolate u (by unfold works;decide +kernel),
    interpolate u (by unfold works;decide +kernel),interpolate u (by unfold works;decide +kernel)⟩
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
def encode : Form2 →+* Polynomial K :=
  eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X^p]
def point (z : K) : Form2 →+* K := eval ![z, σ z]
theorem point_eq (z : K) :
    (Polynomial.evalRingHom z).comp encode = point z := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [encode,point]
  · intro i
    fin_cases i <;> simp [encode,point,σ,frobenius_def]
def weight (m : Fin 2 →₀ ℕ) := m 0 + p*m 1
theorem encode_term (m : Fin 2 →₀ ℕ) (a : K) :
    encode (monomial m a) = Polynomial.C a * Polynomial.X^weight m := by
  unfold encode
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ,weight,pow_add,pow_mul]
theorem encode_sum (r : Form2) :
    encode r = ∑ m ∈ r.support, Polynomial.C (r.coeff m) * Polynomial.X^weight m := by
  conv_lhs => rw [r.as_sum,map_sum]
  exact sum_congr rfl (fun m _ => encode_term m _)
theorem encode_degree (r : Form2) :
    (encode r).natDegree ≤ degreeOf 0 r + p*degreeOf 1 r := by
  rw [encode_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  refine (Polynomial.natDegree_C_mul_le ..).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.add_le_add (degreeOf_le_iff.mp le_rfl _ hm)
    (Nat.mul_le_mul_left _ (degreeOf_le_iff.mp le_rfl _ hm))
theorem weight_inj (m n : Fin 2 →₀ ℕ) (hm : m 0 < p) (hn : n 0 < p)
    (he : weight m = weight n) : m = n := by
  unfold weight p at *
  ext i; fin_cases i
  · change m 0 = n 0;omega
  · change m 1 = n 1;omega
theorem encode_zero (r : Form2) (hr : degreeOf 0 r < p) (he : encode r = 0) :
    r = 0 := by
  apply MvPolynomial.ext
  intro m
  change r.coeff m = 0
  by_contra hn
  have hm := MvPolynomial.mem_support_iff.mpr hn
  have hx := congrArg (fun q : Polynomial K => q.coeff (weight m)) he
  rw [encode_sum] at hx
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hx
  rw [sum_eq_single_of_mem m hm] at hx
  · simp [Polynomial.coeff_C_mul] at hx; exact hn hx
  intro n hne hnm
  have he' : weight m ≠ weight n := by
    intro eq
    exact hnm (weight_inj m n ((degreeOf_le_iff.mp le_rfl _ hm).trans_lt hr)
      ((degreeOf_le_iff.mp le_rfl _ hne).trans_lt hr) eq).symm
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right he',mul_zero]
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
def value (z : K) : Form3 →+* Polynomial K :=
  (Polynomial.mapRingHom (point z)).comp layers.toAlgHom.toRingHom
def push : Form3 →+* Polynomial (Polynomial K) :=
  (Polynomial.mapRingHom encode).comp layers.toAlgHom.toRingHom
theorem push_coeff (n : ℕ) (P : Form3) :
    (push P).coeff n = encode ((layers P).coeff n) :=
  Polynomial.coeff_map encode n
theorem value_apply (z : K) (P : Form3) :
    value z P = (layers P).map (point z) := rfl
theorem push_eval (z : K) (P : Form3) :
    (push P).map (Polynomial.evalRingHom z) = value z P := by
  change ((layers P).map encode).map _ = _
  rw [Polynomial.map_map,point_eq,value_apply]
theorem eval_value (x z : K) (P : Form3) :
    Polynomial.eval x (value z P) = point z (look x P) := by
  have hx : point z (C x) = x := by simp [point]
  rw [look_apply,value_apply,←Polynomial.eval_map_apply,hx]
theorem value_degree (z : K) (P : Form3) :
    (value z P).natDegree ≤ degreeOf 0 P :=
  Polynomial.natDegree_map_le.trans_eq (natDegree_finSuccEquiv P)
theorem encoded (h₁ : degreeOf 1 P ≤ a) (h₂ : degreeOf 2 P ≤ b) :
    narrow (push P) (a+p*b) := by
  intro i
  rw [push_coeff]
  exact (encode_degree _).trans (Nat.add_le_add
    ((degreeOf_coeff_finSuccEquiv P 0 i).trans h₁)
    (Nat.mul_le_mul_left _ ((degreeOf_coeff_finSuccEquiv P 1 i).trans h₂)))
theorem recover (h₁ : degreeOf 1 P < p) (he : push P = 0) : P = 0 := by
  apply layers.injective
  rw [map_zero]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  rw [Polynomial.coeff_zero]
  apply encode_zero _ ((degreeOf_coeff_finSuccEquiv P 0 n).trans_lt h₁)
  change encode ((layers P).coeff n) = 0
  rw [←push_coeff,he,Polynomial.coeff_zero]
def thin (n : ℕ) (P : Form3) := degreeOf 1 P ≤ n ∧ degreeOf 2 P ≤ n
theorem thin.mul (h : thin n P) (l : thin a Q) : thin (n+a) (P*Q) :=
  ⟨(degreeOf_mul_le ..).trans (Nat.add_le_add h.1 l.1),
   (degreeOf_mul_le ..).trans (Nat.add_le_add h.2 l.2)⟩
theorem thin.sub (h : thin n P) (l : thin n Q) : thin n (P-Q) :=
  ⟨(degreeOf_sub_le ..).trans (max_le h.1 l.1),
   (degreeOf_sub_le ..).trans (max_le h.2 l.2)⟩
theorem thin.low (h : thin n P) : Soft.low s (fun z => value z P) (n+p*n) := by
  have he := Soft.low_of_narrow (s:=s) (encoded h.1 h.2)
  apply Soft.Twist.low_eq he
  exact fun z _ => (push_eval z P).symm
theorem thin.only (h : thin n P) (hn : n < p) (hs : n+p*n < s.card)
    (he : ∀ z ∈ s, value z P = 0) : P = 0 :=
  recover (h.1.trans_lt hn) ((encoded h.1 h.2).zero hs
    (fun z hz => (push_eval z P).trans (he z hz)))
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
structure Allowed (T : Line u) : Prop where
  da : degreeOf 0 T.A ≤ 45475
  db : degreeOf 0 T.B ≤ 45475
  dr : degreeOf 0 T.R ≤ 176546
  sa : thin 85601 T.A
  sb : thin 85601 T.B
  sr : thin 85601 T.R
theorem Bounds.allow (ht : Bounds T d t a b) (hd : d ≤ 45475) (ht' : t ≤ 45475)
    (ha : a ≤ 85600) (hb : b ≤ 85600) : Allowed T :=
  ⟨(ht.1 0).trans hd,(ht.2.1 0).trans ht',ht.2.2 0,
    ⟨(ht.1 1).trans (ha.trans (by decide)),(ht.1 2).trans (Nat.succ_le_succ hb)⟩,
    ⟨(ht.2.1 1).trans (Nat.succ_le_succ ha),(ht.2.1 2).trans (hb.trans (by decide))⟩,
    ⟨(ht.2.2 1).trans (Nat.succ_le_succ ha),(ht.2.2 2).trans (Nat.succ_le_succ hb)⟩⟩
theorem Line.eval_eq (T : Line u) (i : I) (z : K) :
    Polynomial.eval (P1.node i) (value z T.A) * (u 0 i + z*u 1 i) +
    Polynomial.eval (P1.node i) (value z T.B) * (u 0 i + z*u 1 i)^p =
    Polynomial.eval (P1.node i) (value z T.R) := by
  have hx : point z (feed u i) = u 0 i + z*u 1 i := by simp [point,feed]
  have hy : point z (feed' u i) = (u 0 i + z*u 1 i)^p := by
    change _ = σ (u 0 i+z*u 1 i)
    simp [point,feed']
  have he := congrArg (point z) (T.eqns i)
  rw [map_add,map_mul,map_mul,hx,hy] at he
  rw [eval_value,eval_value,eval_value]
  exact he
theorem Allowed.compare (ht : Allowed T) (h : Family u f s) (z : K) (hz : z ∈ s) :
    value z T.A * f z + value z T.B * primeMap f z = value z T.R := by
  by_contra hn
  let r := value z T.A * f z + value z T.B * primeMap f z - value z T.R
  have he : r ≠ 0 := sub_ne_zero.mpr hn
  have hd : r.natDegree ≤ 176546 := by
    have ha := (value_degree z T.A).trans ht.da
    have hb := (value_degree z T.B).trans ht.db
    have hc := (value_degree z T.R).trans ht.dr
    have hf := Soft.poly_bound h z hz
    have hg : (primeMap f z).natDegree ≤ 131071 := Polynomial.natDegree_map_le.trans hf
    exact (Polynomial.natDegree_sub_le ..).trans (max_le ((Polynomial.natDegree_add_le ..).trans
      (max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hf))
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hb hg)))) hc)
  have hx : (zeros u f z).card ≤ r.natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he P1.node.injective.injOn
    intro i hi
    have ha := sub_eq_zero.mp (show Polynomial.eval (P1.node i) (f z) - (u 0 i + z * u 1 i) = 0 from
      (mem_filter.mp hi).2)
    unfold r primeMap
    rw [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
      Soft.Twist.conjugate,ha,sub_eq_zero]
    exact T.eval_eq i z
  exact (by decide : ¬176547 ≤ 176546) ((h.mass z hz).trans (hx.trans hd))
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
theorem collapse (h : Critical u f s) (hn : n ≤ 171202)
    (hp : thin n P) (hq : thin n Q)
    (he : ∀ z ∈ s, value z P * f z = value z Q) : P = 0 ∧ Q = 0 := by
  have ht : n < p := hn.trans_lt (by decide)
  have hw : n+p*n ≤ 171202+p*171202 :=
    Nat.add_le_add hn (Nat.mul_le_mul_left _ hn)
  have hs : n+p*n < s.card :=
    hw.trans_lt (by rw [h.size_eq,criticalSize];decide +kernel)
  have hx : ∀ z ∈ s, value z P = 0 := by
    by_contra! hh
    have hc := Soft.rational_count h.toFamily (g:=fun z => value z P) hh hp.low
      (Soft.Twist.low_eq hq.low he)
    rw [h.size_eq,criticalSize] at hc
    unfold p at hw
    unfold p at hc
    omega
  refine ⟨hp.only ht hs hx,hq.only ht hs (fun z hz => ?_)⟩
  rw [←he z hz,hx z hz,zero_mul]
theorem Allowed.live (ht : Allowed T) (h : Critical u f s) : T.B ≠ 0 := by
  intro hb
  have he (z : K) (hz : z ∈ s) : value z T.A * f z = value z T.R := by
    have hv := ht.compare h.toFamily z hz
    rwa [hb,map_zero,zero_mul,add_zero] at hv
  obtain ⟨ha,hr⟩ := collapse h (by decide : 85601 ≤ 171202) ht.sa ht.sr he
  exact T.live.elim (fun hn => hn ha) (fun hv => hv.elim (fun hn => hn hb) (fun hn => hn hr))
theorem Allowed.parallel (ht : Allowed T) (hw : Allowed W) (h : Critical u f s) :
    T.A * W.B = W.A * T.B ∧ T.R * W.B = W.R * T.B := by
  have ha := (ht.sa.mul hw.sb).sub (hw.sa.mul ht.sb)
  have hr := (ht.sr.mul hw.sb).sub (hw.sr.mul ht.sb)
  suffices he : ∀ z ∈ s,
      value z (T.A*W.B - W.A*T.B) * f z = value z (T.R*W.B - W.R*T.B) by
    obtain ⟨h₁,h₂⟩ := collapse h (by decide : 85601+85601 ≤ 171202) ha hr he
    exact ⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₂⟩
  intro z hz
  rw [map_sub,map_sub,map_mul,map_mul,map_mul,map_mul,←ht.compare h.toFamily z hz,
    ←hw.compare h.toFamily z hz]
  ring
end Koala73.Slices.Twin
end
end
end GroupLegacyPart123

section GroupLegacyPart124
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
theorem at_least_one (hr : IsRelPrime P Q) (x : K) : look x P ≠ 0 ∨ look x Q ≠ 0 := by
  by_contra! hn
  let L := Polynomial.X - Polynomial.C (C x : Form2)
  have f (R : Form3) (he : look x R = 0) : layers.symm L ∣ R := by
    have h : L ∣ layers R := Polynomial.dvd_iff_isRoot.mpr he
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd layers.symm h
  have ha := (hr (f P hn.1) (f Q hn.2)).map layers
  rw [AlgEquiv.apply_symm_apply] at ha
  exact Polynomial.not_isUnit_X_sub_C _ ha
theorem divide {a b c : Form3} (hr : IsRelPrime P Q) (hp : P ≠ 0) (hc : c ≠ 0)
    (he : a * (c*Q) = b * (c*P)) : ∃ r, a = r*P ∧ b = r*Q := by
  rw [←mul_assoc,mul_right_comm,←mul_assoc b,mul_right_comm b] at he
  have hv := mul_right_cancel₀ hc he
  have hd : P ∣ a := hr.dvd_of_dvd_mul_right (show P ∣ a * Q from ⟨b,by rw [hv,mul_comm]⟩)
  obtain ⟨r,rfl⟩ := hd
  refine ⟨r,mul_comm ..,mul_right_cancel₀ hp ?_⟩
  rw [←hv];ring
theorem transfer (i : I) (a b r m : Form3)
    (ha : T.A = a*m) (hb : T.B = b*m) (hc : T.R = r*m) (hn : look (P1.node i) m ≠ 0) :
    look (P1.node i) a * feed u i + look (P1.node i) b * feed' u i = look (P1.node i) r := by
  have h := T.eqns i
  rw [ha,hb,hc,map_mul,map_mul,map_mul] at h
  apply mul_right_cancel₀ hn
  rw [add_mul,mul_right_comm _ _ (look _ m),mul_right_comm (look _ b) _ (look _ m)]
  exact h
def Dominates (T W : Line u) :=
  (∀ i, degreeOf i T.A ≤ degreeOf i W.A) ∧
  (∀ i, degreeOf i T.B ≤ degreeOf i W.B) ∧
  (∀ i, degreeOf i T.R ≤ degreeOf i W.R)
theorem deg_le {m a b : Form3} (hm : m ≠ 0) (h : b = a*m) (i : Fin 3) :
    degreeOf i a ≤ degreeOf i b := by
  rw [h]
  by_cases ha : a = 0
  · simp [ha]
  rw [degreeOf_mul_eq ha hm];omega
theorem meet (ht : Allowed T) (hw : Allowed W) (h : Critical u f s) :
    ∃ U : Line u, Dominates U T ∧ Dominates U W := by
  obtain ⟨m,n,b,hr,hb,hb'⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors T.B (ht.live h) W.B
  have hn := hw.live h
  have hm := ht.live h
  rw [←hb] at hm
  rw [←hb'] at hn
  have h₁ := right_ne_zero_of_mul hm
  have h₂ := right_ne_zero_of_mul hn
  have h₀ := left_ne_zero_of_mul hm
  obtain ⟨ea,ec⟩ := ht.parallel hw h
  rw [←hb,←hb'] at ea ec
  obtain ⟨a,ha,ha'⟩ := divide hr h₁ h₀ ea
  obtain ⟨r,hc,hc'⟩ := divide hr h₁ h₀ ec
  have ht (i : I) : look (P1.node i) a * feed u i + look (P1.node i) b * feed' u i =
      look (P1.node i) r := by
    rcases at_least_one hr (P1.node i) with hy|hy
    · exact transfer i a b r m ha hb.symm hc hy
    exact transfer i a b r n ha' hb'.symm hc' hy
  exact ⟨⟨a,b,r,.inr (.inl h₀),ht⟩,⟨deg_le h₁ ha,deg_le h₁ hb.symm,deg_le h₁ hc⟩,
    ⟨deg_le h₂ ha',deg_le h₂ hb'.symm,deg_le h₂ hc'⟩⟩
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
variable {d' t' a' b' : ℕ}
theorem Dominates.inherit (h : Dominates S T) (hb : Bounds T d t a b) :
    Bounds S d t a b :=
  ⟨fun i => (h.1 i).trans (hb.1 i),fun i => (h.2.1 i).trans (hb.2.1 i),
    fun i => (h.2.2 i).trans (hb.2.2 i)⟩
theorem Bounds.minimize (ht : Bounds T d t a b) (ht' : Bounds T d' t' a' b') :
    Bounds T (min d d') (min t t') (min a a') (min b b') := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · have h₀ := ht.1 i
    have h₁ := ht'.1 i
    fin_cases i <;> simp [bd3] at h₀ h₁ ⊢ <;> omega
  · have h₀ := ht.2.1 i
    have h₁ := ht'.2.1 i
    fin_cases i <;> simp [bd3] at h₀ h₁ ⊢ <;> omega
  have h₀ := ht.2.2 i
  have h₁ := ht'.2.2 i
  fin_cases i <;> simp [bd3] at h₀ h₁ ⊢ <;> omega
theorem fuse (h : Critical u f s) (ht : Bounds T d t a b) (hw : Bounds W d' t' a' b')
    (ht' : Allowed T) (hw' : Allowed W) :
    ∃ U : Line u, Bounds U (min d d') (min t t') (min a a') (min b b') := by
  obtain ⟨U,h₁,h₂⟩ := meet ht' hw' h
  exact ⟨U,(h₁.inherit ht).minimize (h₂.inherit hw)⟩
theorem join (h : Critical u f s) : ∃ L : Line u, Bounds L 40121 40121 7 7 := by
  obtain ⟨⟨P,hp⟩,⟨Q,hq⟩,⟨R,hr⟩,⟨S,hs⟩⟩ := four u
  obtain ⟨U,hu⟩ := fuse h hp hq (hp.allow (by decide) (by decide) (by decide) (by decide))
    (hq.allow (by decide) (by decide) (by decide) (by decide))
  obtain ⟨V,hv⟩ := fuse h hr hs (hr.allow (by decide) (by decide) (by decide) (by decide))
    (hs.allow (by decide) (by decide) (by decide) (by decide))
  exact fuse h hu hv (hu.allow (by decide) (by decide) (by decide) (by decide))
    (hv.allow (by decide) (by decide) (by decide) (by decide))
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
open Soft.Twist (missed)
theorem Allowed.error (ht : Allowed T) (h : Family u f s) (z : K) (hz : z ∈ s) (i : I) :
    Polynomial.eval (P1.node i) (value z T.A) * err u f z i +
    Polynomial.eval (P1.node i) (value z T.B) * (err u f z i)^p = 0 := by
  have h₁ := congrArg (Polynomial.eval (P1.node i)) (ht.compare h z hz)
  unfold primeMap at h₁
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Soft.Twist.conjugate] at h₁
  have h₂ := T.eval_eq i z
  have hs (a b : K) : (a-b)^p = a^p-b^p := map_sub σ a b
  unfold err
  rw [hs,mul_sub,mul_sub,sub_add_sub_comm,h₁,h₂,sub_self]
theorem Allowed.left (ht : Allowed T) (h : Critical u f s)
    (hb : degreeOf 0 T.B ≤ 43690) : T.A ≠ 0 := by
  intro he
  let L := s.filter fun z => value z T.B ≠ 0
  have near (z : K) (hz : z ∈ L) : (missed u f z).card ≤ 43690 := by
    obtain ⟨hy,hn⟩ := mem_filter.mp hz
    refine le_trans ?_ ((value_degree z T.B).trans hb)
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn P1.node.injective.injOn
    intro i hi
    have hv := ht.error h.toFamily z hy i
    rw [he,map_zero,Polynomial.eval_zero,zero_mul,zero_add] at hv
    exact (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ (mem_filter.mp hi).2)
  have hl := Soft.Twist.few_near (h.toFamily.sub (show L ⊆ s from filter_subset ..)) near
  have hm : 85601+p*85601 < (s \ L).card := by
    rw [card_sdiff_of_subset (show L ⊆ s from filter_subset ..),h.size_eq,criticalSize]
    unfold p
    omega
  apply ht.live h
  apply ht.sb.only (by decide) hm
  intro z hz
  exact by_contra fun hn => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hn⟩)
theorem thin.few (h : thin n P) (hn : n < p) (he : P ≠ 0) (s : Finset K) :
    (s.filter fun z => value z P = 0).card ≤ n+p*n :=
  le_of_not_gt fun hc => he (h.only hn hc (fun _ hz => (mem_filter.mp hz).2))
def short (T : Line u) := Bounds T 40121 40121 7 7
theorem short.allowed (h : short T) : Allowed T :=
  Bounds.allow h (by decide) (by decide) (by decide) (by decide)
theorem short.live (ht : short T) (h : Critical u f s) : T.A ≠ 0 ∧ T.B ≠ 0 :=
  ⟨ht.allowed.left h ((show degreeOf 0 T.B ≤ 40121 from ht.2.1 0).trans (by decide)),
    ht.allowed.live h⟩
theorem short.thinA (h : short T) : thin 8 T.A :=
  ⟨(show degreeOf 1 T.A ≤ 7 from h.1 1).trans (by decide),h.1 2⟩
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
def Primitive (P Q R : Form3) :=
  ∀ F : Form3, F ∣ P → F ∣ Q → F ∣ R → IsUnit F
theorem Primitive.cancel {D M : Form3} (h : Primitive P Q R) (hd : D ≠ 0)
    (hp : D ∣ M*P) (hq : D ∣ M*Q) (hr : D ∣ M*R) : D ∣ M := by
  obtain ⟨a,b,c,hh,h₁,h₂⟩ := UniqueFactorizationMonoid.exists_reduced_factors D hd M
  have hc : c ≠ 0 := left_ne_zero_of_mul (h₁.symm ▸ hd : c*a ≠ 0)
  have hv (T : Form3) (hy : D ∣ M*T) : a ∣ T := by
    apply hh.dvd_of_dvd_mul_left
    rw [←h₁,←h₂,mul_assoc] at hy
    exact (mul_dvd_mul_iff_left hc).mp hy
  rw [←h₁,←h₂]
  exact mul_dvd_mul_left _ ((h a (hv P hp) (hv Q hq) (hv R hr)).dvd)
theorem extract (hn : P ≠ 0) (Q R : Form3) :
    ∃ G A B E : Form3, G ≠ 0 ∧ P = G*A ∧ Q = G*B ∧ R = G*E ∧ Primitive A B E := by
  obtain ⟨a,b,c,hc,ha,hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors P hn Q
  have hcn : c ≠ 0 := left_ne_zero_of_mul (ha.symm ▸ hn : c*a ≠ 0)
  obtain ⟨d,e,g,hg,hd,he⟩ := UniqueFactorizationMonoid.exists_reduced_factors c hcn R
  have hgn : g ≠ 0 := left_ne_zero_of_mul (hd.symm ▸ hcn : g*d ≠ 0)
  refine ⟨g,d*a,d*b,e,hgn,by rw [←mul_assoc,hd,ha],by rw [←mul_assoc,hd,hb],he.symm,?_⟩
  intro F hf hq hr
  have hrel : IsRelPrime F d := fun _ hu hv => hg hv (hu.trans hr)
  exact hc (hrel.dvd_of_dvd_mul_left hf) (hrel.dvd_of_dvd_mul_left hq)
theorem Primitive.site (h : Primitive P Q R) (x : K) :
    look x P ≠ 0 ∨ look x Q ≠ 0 ∨ look x R ≠ 0 := by
  by_contra! hn
  let L := Polynomial.X - Polynomial.C (C x : Form2)
  have f (T : Form3) (he : look x T = 0) : layers.symm L ∣ T := by
    have hw : L ∣ layers T := Polynomial.dvd_iff_isRoot.mpr he
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd layers.symm hw
  have ha := (h _ (f P hn.1) (f Q hn.2.1) (f R hn.2.2)).map layers
  rw [AlgEquiv.apply_symm_apply] at ha
  exact Polynomial.not_isUnit_X_sub_C _ ha
theorem small_factor {m a b : Form3} (hm : m ≠ 0) (h : b = m*a) (i : Fin 3) :
    degreeOf i a ≤ degreeOf i b := deg_le hm (h.trans (mul_comm ..)) i
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
structure Reduced (P Q R : Form3) : Prop where
  prim : Primitive P Q R
  lp : P ≠ 0
  lq : Q ≠ 0
  ca : ∀ i, degreeOf i P ≤ bd3 40121 7 8 i
  cb : ∀ i, degreeOf i Q ≤ bd3 40121 8 7 i
  cr : ∀ i, degreeOf i R ≤ bd3 176546 8 8 i
def defect (u : Words) (P Q R : Form3) (i : I) : Form2 :=
  look (P1.node i) P * feed u i + look (P1.node i) Q * feed' u i - look (P1.node i) R
theorem Reduced.site (h : Reduced P Q R) (u : Words) (i : I) (j : Fin 2) :
    degreeOf j (defect u P Q R i) ≤ 8 := by
  let r : Data 40121 40121 7 7 :=
    (⟨P,(in_space _).mpr h.ca⟩,⟨Q,(in_space _).mpr h.cb⟩,⟨R,(in_space _).mpr h.cr⟩)
  have ht := (in_space _).mp (fits u i r) j
  have hx : bd2 (7+1) (7+1) j = 8 := by fin_cases j <;> rfl
  exact ht.trans_eq hx
theorem Reduced.cost (h : Reduced P Q R) (u : Words) (i : I) (s : Finset K) :
    (s.filter fun z => point z (defect u P Q R i) = 0 ∧ defect u P Q R i ≠ 0).card ≤ 8+p*8 := by
  let V := defect u P Q R i
  by_cases hv : V = 0
  · simp [show defect u P Q R i = 0 from hv]
  have hx : encode V ≠ 0 := fun he => hv (encode_zero V ((h.site u i 0).trans_lt (by decide)) he)
  apply le_trans _ ((encode_degree V).trans
    (Nat.add_le_add (h.site u i 0) (Nat.mul_le_mul_left p (h.site u i 1))))
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hx Function.injective_id.injOn
  intro z hz
  change ((Polynomial.evalRingHom z).comp encode) V = 0
  rw [point_eq]
  exact (mem_filter.mp hz).2.1
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
def matchOn (u : Words) (f : Decoders) (s : Finset K) (P Q R : Form3) :=
  ∀ z ∈ s, ∀ i ∈ zeros u f z, defect u P Q R i = 0
def describes (f : Decoders) (s : Finset K) (P Q R : Form3) :=
  ∀ z ∈ s, value z P * f z + value z Q * primeMap f z = value z R
structure Marked (u : Words) (f : Decoders) (s : Finset K) (P Q R : Form3) : Prop where
  family : Family u f s
  large : 133021931750570104 ≤ s.card
  red : Reduced P Q R
  marked : matchOn u f s P Q R
  law : describes f s P Q R
theorem hit_zero {z : K} {i : I} (hi : i ∈ zeros u f z)
    (he : value z P * f z + value z Q * primeMap f z = value z R) :
    point z (defect u P Q R i) = 0 := by
  have hx : point z (feed u i) = u 0 i + z*u 1 i := by simp [point,feed]
  have hy : point z (feed' u i) = (u 0 i + z*u 1 i)^p := by
    change _ = σ (u 0 i+z*u 1 i)
    simp [point,feed']
  have ha := sub_eq_zero.mp (show Polynomial.eval (P1.node i) (f z) - (u 0 i + z * u 1 i) = 0 from
      (mem_filter.mp hi).2)
  have hv := congrArg (Polynomial.eval (P1.node i)) he
  unfold primeMap at hv
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Soft.Twist.conjugate,ha,
    eval_value,eval_value,eval_value] at hv
  rw [defect,map_sub,map_add,map_mul,map_mul,hx,hy,hv,sub_self]
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
def up : Form3 →+* Form := eval₂Hom C ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2]
def down : Form →+* Form3 := eval₂Hom C ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,0,0]
def row (P Q R : Form3) : Form := up P*MvPolynomial.X 3 + up Q*MvPolynomial.X 4 - up R
@[simp] theorem down_up (P : Form3) : down (up P) = P := by
  suffices down.comp up = RingHom.id _ from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c; simp [up,down]
  · intro j; fin_cases j <;> simp [up,down]
theorem up_ne (hp : P ≠ 0) : up P ≠ 0 := by
  intro h
  exact hp (by rw [←down_up P,h,map_zero])
theorem up_values (P : Form3) : WeightCap values 0 (up P) := by
  have h : WeightCap (fun _ => 0) 0 P := by
    intro j _
    simp [Finsupp.weight_eq_sum]
  apply h.substitute
  · intro c; simp only [up,eval₂Hom_C]; exact WeightCap.const _
  · intro j; fin_cases j <;> simp [up] <;> exact WeightCap.var _
theorem independent (h : WeightCap values 0 F) (j : Fin 5) (hj : j = 3 ∨ j = 4) :
    pderiv j F = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h'
  obtain ⟨e,he,hj'⟩ := coord_term h'
  have hx := h e he
  rw [val_wt] at hx
  rcases hj with rfl|rfl <;> omega
theorem row_y (P Q R : Form3) : pderiv 3 (row P Q R) = up P := by
  have he (S : Form3) := independent (up_values S) 3 (.inl rfl)
  simp [row,he,pderiv_X]
theorem row_w (P Q R : Form3) : pderiv 4 (row P Q R) = up Q := by
  have he (S : Form3) := independent (up_values S) 4 (.inr rfl)
  simp [row,he,pderiv_X]
theorem row_down (P Q R : Form3) : down (row P Q R) = -R := by
  rw [row,map_sub,map_add,map_mul,map_mul,down_up,down_up,down_up]
  simp [down]
theorem row_ne (hp : P ≠ 0) (Q R : Form3) : row P Q R ≠ 0 := by
  intro he
  exact up_ne hp (by rw [←row_y P Q R,he,map_zero])
theorem row_values (hp : P ≠ 0) (Q R : Form3) :
    weightedTotalDegree values (row P Q R) = 1 := by
  have hv : WeightCap values 1 (row P Q R) :=
    (((up_values P).mul (WeightCap.var 3)).add
      ((up_values Q).mul (WeightCap.var 4))).sub ((up_values R).mono (by decide))
  have h := cap_iff.mp hv
  by_contra hn
  have he := independent (cap_iff.mpr (show weightedTotalDegree values (row P Q R) ≤ 0
    from by omega)) 3 (.inl rfl)
  rw [row_y] at he
  exact up_ne hp he
theorem joint_pos (hp : P ≠ 0) (Q R : Form3) : 1 ≤ weightedTotalDegree joint (row P Q R) := by
  rw [←row_values hp Q R]
  exact cap_iff.mp ((cap_iff.mpr le_rfl).decrease _ (by intro i;fin_cases i <;> decide))
theorem up_joint (hp : WeightCap seeds n P) : WeightCap joint n (up P) := by
  apply hp.substitute
  · intro c; simp only [up,eval₂Hom_C]; exact WeightCap.const _
  · intro j; fin_cases j <;> simp [up] <;> exact WeightCap.var _
theorem seed_box (hp : ∀ i, degreeOf i P ≤ bd3 d a b i) : WeightCap seeds (a+b) P := by
  intro j hj
  rw [seed_wt]
  exact Nat.add_le_add (degreeOf_le_iff.mp (hp 1) _ hj) (degreeOf_le_iff.mp (hp 2) _ hj)
theorem joint_le (h : Reduced P Q R) : weightedTotalDegree joint (row P Q R) ≤ 16 := by
  apply cap_iff.mp
  exact (((up_joint (seed_box h.ca)).mul (WeightCap.var 3)).add
    ((up_joint (seed_box h.cb)).mul (WeightCap.var 4))).sub (up_joint (seed_box (a:=8) (b:=8) h.cr))
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
theorem Reduced.sa (h : Reduced P Q R) : thin 8 P :=
  ⟨(show degreeOf 1 P ≤ 7 from h.ca 1).trans (by decide),h.ca 2⟩
theorem Reduced.sb (h : Reduced P Q R) : thin 8 Q :=
  ⟨h.cb 1,(show degreeOf 2 Q ≤ 7 from h.cb 2).trans (by decide)⟩
theorem Reduced.sr (h : Reduced P Q R) : thin 8 R := ⟨h.cr 1,h.cr 2⟩
def widthPair (P Q : Form3) := max (degreeOf 0 P) (degreeOf 0 Q)
theorem Marked.height (h : Marked u f s P Q R) :
    degreeOf 0 R ≤ 131071 + widthPair P Q := by
  rw [←natDegree_finSuccEquiv,Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  let r := (layers R).coeff n
  have ha : degreeOf 0 r ≤ 8 := (degreeOf_coeff_finSuccEquiv R 0 n).trans h.red.sr.1
  have hb : degreeOf 1 r ≤ 8 := (degreeOf_coeff_finSuccEquiv R 1 n).trans h.red.sr.2
  apply encode_zero r (ha.trans_lt (by decide))
  by_contra he
  have hx : s.card ≤ (encode r).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
    intro z hz
    change ((Polynomial.evalRingHom z).comp encode) r = 0
    rw [point_eq]
    have hd := Soft.poly_bound h.family z hz
    have hd' : (primeMap f z).natDegree ≤ 131071 := Polynomial.natDegree_map_le.trans hd
    have hr : (value z R).natDegree ≤ 131071 + widthPair P Q := by
      rw [←h.law z hz,add_comm 131071]
      exact (Polynomial.natDegree_add_le ..).trans (max_le
        (Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add ((value_degree z P).trans (le_max_left ..)) hd))
        (Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add ((value_degree z Q).trans (le_max_right ..)) hd')))
    have hc := Polynomial.coeff_eq_zero_of_natDegree_lt (hr.trans_lt hn)
    rw [value_apply,Polynomial.coeff_map] at hc
    exact hc
  exact (by decide +kernel : ¬133021931750570104 ≤ 8+p*8)
    (h.large.trans (hx.trans ((encode_degree r).trans (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)))))
theorem low_collapse (h : Family u f s) (hh : 133021931750570104 ≤ s.card)
    (hp : thin 25 P) (hq : thin 25 Q) (he : ∀ z ∈ s, value z P * f z = value z Q) :
    P = 0 ∧ Q = 0 := by
  have hs : 25+p*25 < s.card := lt_of_lt_of_le (by decide +kernel) hh
  have hx : ∀ z ∈ s, value z P = 0 := by
    by_contra! hn
    have hc := Soft.rational_count h (g:=fun z => value z P) hn hp.low
      (Soft.Twist.low_eq hq.low he)
    exact (by decide +kernel : ¬133021931750570104 ≤ max 128399
      (10 * max (25+p*25) (25+p*25+1))) (hh.trans hc)
  refine ⟨hp.only (by decide) hs hx,hq.only (by decide) hs (fun z hz => ?_)⟩
  rw [←he z hz,hx z hz,zero_mul]
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
def xOnly : Fin 3 → ℕ := ![1,0,0]
theorem lower_deg (hp : WeightCap (height d) n F) : degreeOf 0 (down F) ≤ n := by
  have hx : WeightCap xOnly n (down F) := by
    apply hp.substitute
    · intro c; simp only [down,eval₂Hom_C]; exact WeightCap.const _
    · intro j;fin_cases j <;> simp [down]
      all_goals first | exact WeightCap.zero | exact WeightCap.var _
  apply degreeOf_le_iff.mpr
  intro i hi
  simpa [xOnly,Finsupp.weight_eq_sum,Fin.sum_univ_succ] using hx _ hi
theorem lower_seeds (hp : WeightCap joint n F) : WeightCap seeds n (down F) := by
  apply hp.substitute
  · intro c; simp only [down,eval₂Hom_C]; exact WeightCap.const _
  · intro j;fin_cases j <;> simp [down]
    all_goals first | exact WeightCap.zero | exact WeightCap.var _
theorem row_cost (hp : WeightCap joint n (row P Q R)) :
    WeightCap seeds (n-1) P ∧ WeightCap seeds (n-1) Q ∧ WeightCap seeds n R := by
  have ha := lower_seeds (hp.pd 3)
  have hb := lower_seeds (hp.pd 4)
  have hc := (lower_seeds hp).neg
  rw [row_y,down_up] at ha
  rw [row_w,down_up] at hb
  rw [row_down,neg_neg] at hc
  exact ⟨ha,hb,hc⟩
theorem lower_height (hw : 21905 ≤ widthPair P Q) :
    131071+21905 ≤ weightedTotalDegree (height 131071) (row P Q R) := by
  let h := weightedTotalDegree (height 131071) (row P Q R)
  have hc : WeightCap (height 131071) h (row P Q R) := cap_iff.mpr le_rfl
  have ha := lower_deg (hc.pd 3)
  have hb := lower_deg (hc.pd 4)
  rw [row_y,down_up] at ha
  rw [row_w,down_up] at hb
  have hl : 21905 ≤ h-131071 := hw.trans (max_le ha hb)
  change _ ≤ h
  omega
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
abbrev Axis := JetVariable 1
abbrev At := Axis → Generic
abbrev Space (A : Type*) [CommRing A] := MvPolynomial Axis A
abbrev JetRing := Space Generic
abbrev Series := Space (Polynomial K)
abbrev gen := MvPolynomial.map (σ := Axis) toGeneric
def jet (f : Decoders) (z : K) : Axis → Polynomial K
  | none => f z
  | some j => Polynomial.C (if j = 0 then z else z^2130706433)
abbrev atJet (f : Decoders) (z : K) := toGeneric ∘ jet f z
theorem atJet_inj (f : Decoders) : Function.Injective (atJet f) := by
  intro a b he
  apply (toGeneric.comp Polynomial.C).injective
  simpa only [atJet,Function.comp_apply,jet,ite_true,RingHom.comp_apply] using congrFun he (some 0)
def group : Axis → Fin 2
  | none => 0
  | some _ => 1
def weights (H B : ℕ) : Axis → ℕ
  | none => B
  | some _ => H
abbrev Seg := Blocks group
abbrev ProductRing := MvPolynomial Seg Generic
structure Scale (H B : ℕ) : Prop where
  x : 0 < H
  y : 0 < B
  sum : H+B < 2130706433
theorem Scale.pos (h : Scale H B) (i : Axis) : 0 < weights H B i := by
  cases i
  · exact h.y
  · exact h.x
theorem Scale.small (h : Scale H B) (i : Axis) : (weights H B i : Generic) ≠ 0 := by
  intro he
  have hn := (CharP.cast_eq_zero_iff Generic 2130706433 _).mp he
  apply Nat.not_dvd_of_pos_of_lt (h.pos _) _ hn
  have := h.sum
  cases i <;> simp only [weights] <;> omega
theorem axis_size : Nat.card Axis = 3 := by
  rw [Nat.card_eq_fintype_card]; simp [Axis,JetVariable]
theorem bill : GraphBill group 3 := by
  intro n
  let b : Fin 2 → ℕ := fun i => if i=0 then 1 else 2
  have he : (∏ i, (n + Fintype.card (Block group i)).choose (Fintype.card (Block group i))) =
      ∏ i, (n + b i).choose (b i) := by
    apply prod_congr rfl
    intro i _
    have h : Fintype.card (Block group i) = b i := by fin_cases i <;> decide +kernel
    rw [h]
  rw [axis_size]
  refine le_trans (le_of_eq ?_) (show (∏ i, (n + b i).choose (b i)) ≤ _ from ?_)
  · convert he using 1
    simp only [←Nat.card_eq_fintype_card]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  norm_num [b]
  have ht := Nat.add_one_mul_choose_eq (n+2) 2
  rw [show n+3=n+2+1 by omega,mul_comm 3]
  exact (Nat.mul_le_mul_right _ (show n+1 ≤ n+2+1 by omega)).trans_eq ht
def limit (H B : ℕ) (ℓ : ℕ := 389397) : ℕ := (3 + max (85598 / B) ℓ) * (H*B)
theorem default_limit : limit H B = 389400 * (H*B) := by
  unfold limit
  rw [max_eq_right (show 85598 / B ≤ 389397 from (Nat.div_le_self _ _).trans (by decide))]
def scaleRate (H B ℓ i : ℕ) : ℕ := if i=3 then H*B+2 else limit H B ℓ
theorem Scale.aux (h : Scale H B) : 0 < H*B ∧ H ≤ H*B ∧ B ≤ H*B := by
  exact ⟨Nat.mul_pos h.x h.y,Nat.le_mul_of_pos_right H h.y,Nat.le_mul_of_pos_left B h.x⟩
theorem Scale.rate (h : Scale H B) (i : ℕ) : H*B+2 ≤ scaleRate H B ℓ i := by
  have := h.aux.1
  unfold scaleRate limit
  rw [Nat.add_mul]
  split <;> omega
theorem lift_cost {p : JetRing} {a b w e : ℕ} (h : Limits a b w p)
    (hz : B*a ≤ e) (hy : H*b ≤ e) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ e ∧ seg group Q = pull (weights H B) c p := by
  refine seg_lift (fun i => WeightCap.power ?_ c)
  fin_cases i
  · refine ((h.label.scale _).mono hz).decrease _ ?_
    rintro (_|j) <;> simp [colour,group,fee,weights]
  · refine ((h.jets.scale _).mono hy).decrease _ ?_
    rintro (_|j) <;> simp [colour,group,fee,weights]
structure Grid (f : Decoders) (s : Finset K) (H B L : ℕ) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated L (T.image (segPoint group)) P
  projected : ∀ x ∈ T, ∃ z ∈ s, project (weights H B) c x = atJet f z
  scale : Scale H B
end Koala73.Slices.PairSeed
end
end
end GroupLegacyPart124

section GroupLegacyPart125
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
def charge (H B : ℕ) (ℓ : ℕ := 389397) := 3 * (3 + max (85598 / B) ℓ)^2 * (H*B^2+2*B)
theorem Scale.price (h : Scale H B) (hs : charge H B ℓ < s.card) :
    allowance (scaleRate H B ℓ) (Nat.card Axis) * 3 < s.card * ∏ i, weights H B i := by
  have hp : 0 < B * H * H := Nat.mul_pos (Nat.mul_pos h.y h.x) h.x
  rw [axis_size,Fintype.prod_option]
  norm_num [Fin.prod_univ_succ,weights,allowance,scaleRate,limit]
  unfold charge at hs
  convert Nat.mul_lt_mul_of_pos_right hs hp using 1 <;> ring
theorem Grid.lower_dimension (V : Grid f s H B (H*B+2)) {p : JetRing}
    (hne : p ≠ 0) (hp : Limits H B B p) (hz : ∀ z ∈ s, eval (atJet f z) p = 0) :
    dim V.P ≤ 2 := by
  have hb := V.scale.aux.1
  obtain ⟨Q,hQ,heq⟩ := lift_cost (H := H) (B := B) hp (mul_comm _ _).le le_rfl V.c
  have hc : 1 < ((H*B+2 : ℕ) : ℚ) := by exact_mod_cast (show 1 < H*B+2 by omega)
  have hd : (Fintype.card (Fin 2) : ℚ) < ((H*B+2 : ℕ) : ℚ) := by
    rw [Fintype.card_fin]; exact_mod_cast (show 2 < H*B+2 by omega)
  have hm : Q ∈ V.P := by
    refine V.dense.impose (by linarith) (by decide : 0 < 1) ?_ ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      obtain ⟨z,hz',hproj⟩ := V.projected y hy
      rw [thick_one,aeval_eq_eval,seg_eval,heq,eval_pull,hproj,hz z hz']
    · rw [Nat.cast_one,mul_one]
      exact_mod_cast (hQ.trans_lt (show H*B < H*B+2 by omega))
  have hP : (graph group Generic).IsPrime := RingHom.ker_isPrime _
  have hn : Q ∉ graph group Generic := by
    rw [graph,RingHom.mem_ker,heq]
    exact (map_ne_zero_iff _ (pull_injective _ V.scale.pos _)).mpr hne
  have hu := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hP (f := Q) hn le_rfl).1
  have hr : dim V.P ≤ dim (graph group Generic ⊔ Ideal.span {Q}) :=
    natDegree_affineHilbertPolynomial_le_of_le
      (sup_le (V.dense.graph_le hc hd) ((Ideal.span_singleton_le_iff_mem _).mpr hm))
  exact (hr.trans hu).trans_eq (congrArg (· - 1) ((graph_dim _).trans axis_size))
abbrev Cloud (f : Decoders) (s : Finset K) (H B : ℕ) (ℓ : ℕ := 389397) := Grid f s H B (limit H B ℓ)
theorem Scale.choose (h : Scale H B) (hs : charge H B ℓ < s.card) {p : JetRing}
    (hne : p ≠ 0) (hp : Limits H B B p) (hz : ∀ z ∈ s, eval (atJet f z) p = 0) :
    Nonempty (Cloud f s H B ℓ) := by
  have hcard := h.price hs
  rw [← Finset.card_image_of_injective s (atJet_inj f)] at hcard
  obtain ⟨c,T,hT,hproj⟩ := full_fibres h.pos h.small (s.image (atJet f))
  rw [← hT] at hcard
  let R' := scaleRate H B ℓ
  let y : ℕ → ℚ := fun i => (allowance R' i : ℚ)
  have hpos (i : ℕ) : 0 < y i := by
    unfold y
    exact_mod_cast (allowance_pos R' (fun j => lt_of_lt_of_le (by omega) (h.rate (ℓ := ℓ) j)) i)
  obtain ⟨P,hcl,hu⟩ := bill.choose (T := T) (p := y) (by simp [y,allowance]) hpos
    (by unfold y; exact_mod_cast hcard)
  have hv : Concentrated (R' (dim P)) (T.image (segPoint group)) P := by
    refine ⟨y,hpos,?_,hcl⟩
    change (allowance R' (dim P - 1) : ℚ) * R' (dim P) ≤ allowance R' (dim P)
    suffices hh : allowance R' (dim P - 1) * R' (dim P) = allowance R' (dim P) by
      exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  have hm : ∀ x ∈ T, ∃ z ∈ s, project (weights H B) c x = atJet f z := by
    intro x hx
    obtain ⟨z,hz,hv⟩ := mem_image.mp (hproj x hx)
    exact ⟨z,hz,hv.symm⟩
  by_cases hd : dim P = 3
  · have hr : R' (dim P) = H*B+2 := by simp [R',scaleRate,hd]
    rw [hr] at hv
    let V : Grid f s H B (H*B+2) := ⟨c,T,P,hv,hm,h⟩
    have hh : dim P ≤ 2 := V.lower_dimension hne hp hz
    omega
  · have hr : R' (dim P) = limit H B ℓ := by simp [R',scaleRate,hd]
    rw [hr] at hv
    exact ⟨⟨c,T,P,hv,hm,h⟩⟩
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
namespace Grid
variable (V : Cloud f s H B ℓ)
abbrev population := V.T.image (segPoint group)
abbrev sample := sites V.population V.P
def labels : Finset K := s.filter fun z =>
  ∃ x, segPoint group x ∈ V.sample ∧ project (weights H B) V.c x = atJet f z
theorem sub : V.labels ⊆ s := filter_subset _ _
theorem labelled (y : Seg → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = segPoint group x ∧ project (weights H B) V.c x = atJet f z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
theorem above (V : Cloud f s H B ℓ) : H*B+2 ≤ limit H B ℓ := by
  have := V.scale.aux.1
  unfold limit
  rw [Nat.add_mul]
  omega
include V in
theorem large : (Fintype.card (Fin 2) : ℚ) < limit H B ℓ := by
  rw [Fintype.card_fin]
  exact_mod_cast (show 2 < limit H B ℓ by have := V.scale.aux.1; have := V.above; omega)
include V in
theorem one_lt : 1 < (limit H B ℓ : ℚ) := by
  exact_mod_cast (show 1 < limit H B ℓ by have := V.above; omega)
include V in
theorem pay_pos : 0 < (limit H B ℓ : ℚ) := by linarith [V.one_lt]
theorem inhabited : V.labels.Nonempty := by
  obtain ⟨x,hx⟩ := V.dense.samples V.pay_pos
  obtain ⟨z,hz,_⟩ := V.labelled x hx
  exact ⟨z,hz⟩
def floor : Ideal (JetRing) := V.P.comap (lineLift group)
def locus : Ideal (JetRing) := downstairs (weights H B) V.c V.floor
theorem prime : V.locus.IsPrime := prime_down (V.dense.prime.comap _)
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ V.scale.pos]
  let g : JetRing ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (lineLift group) le_rfl
  have hg (p : JetRing) : g (Ideal.Quotient.mk V.floor p) =
      Ideal.Quotient.mk V.P (lineLift group p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk V.floor (seg group P),?_⟩
    exact (Ideal.Quotient.eq.mpr (V.dense.graph_mod V.one_lt V.large P)).symm
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change lineLift group (u-v) ∈ V.P
    rwa [map_sub]
variable {p : JetRing} {j₁ j₂ W e : ℕ}
theorem on {z : K} (hp : p ∈ V.locus) (hz : z ∈ V.labels) :
    eval (atJet f z) p = 0 := by
  obtain ⟨x,hx,he⟩ := (mem_filter.mp hz).2
  have hv := (mem_filter.mp hx).2 _ (show lineLift group (pull (weights H B) V.c p) ∈ V.P from hp)
  rwa [aeval_eq_eval,seg_back,eval_pull,he] at hv
theorem identity (h : Limits j₁ j₂ W p)
    (hz : B*j₁ ≤ e) (hy : H*j₂ ≤ e)
    (he : e < limit H B ℓ) (hv : ∀ z ∈ V.labels, eval (atJet f z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := lift_cost h hz hy V.c
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,seg_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt he
  have hm' := V.dense.graph_mod V.one_lt V.large Q
  rw [hq] at hm'
  change lineLift group (pull (weights H B) V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
end Grid
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
namespace Grid
variable (V : Cloud f s H B ℓ)
theorem nonconstant (a : Generic) : MvPolynomial.X (some 0) - C a ∉ V.locus := by
  intro he
  obtain ⟨z,hz⟩ := V.inhabited
  have hv (x : K) (hx : x ∈ V.labels) : atJet f x (some 0) = a := by
    simpa [sub_eq_zero] using V.on he hx
  have hs (x : K) (hx : x ∈ V.labels) : x = z :=
    (toGeneric.comp Polynomial.C).injective ((hv x hx).trans (hv z hz).symm)
  have linear (i : Axis) : MvPolynomial.X i - C (atJet f z i) ∈ V.locus := by
    refine V.identity (j₁ := 1) (j₂ := 1) (W := 1) (e := H*B)
      (Limits.sub ?_ (Limits.const _)) (by simpa using V.scale.aux.2.2)
      (by simpa using V.scale.aux.2.1) (by have := V.above; omega) ?_
    · cases i with
      | none => exact Limits.label_var.mono le_rfl (by decide) (by decide)
      | some i => exact (Limits.jet_var i).mono (by decide) le_rfl (by omega)
    · intro x hx
      rw [hs x hx]; simp
  have hsub : zeroLocus Generic V.locus ⊆ {atJet f z} := by
    intro x hx
    apply Set.mem_singleton_iff.mpr
    funext i
    have ht := hx _ (linear i)
    simpa [sub_eq_zero] using ht
  have hz0 := (finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero _).mp
    ((Set.finite_singleton _).subset hsub)
  exact V.dense.positive.ne' (V.dim_locus.symm.trans hz0)
def live (p : JetRing) := V.labels.filter (fun z => eval (atJet f z) p ≠ 0)
def pin (x : K) : JetRing := MvPolynomial.X (some 0) - C (toGeneric (Polynomial.C x))
theorem pins (T : Finset K) : Limits 0 T.card 0 (∏ z ∈ T, pin z) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    simpa using (Limits.const (d := 1) (H := 0) (B := 0) (W := 0) (1 : Generic))
  | @insert a t ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,add_comm t.card]
    exact ((Limits.jet_var (0 : Fin 2)).sub (Limits.const _)).mul ih
theorem many {p : JetRing} (h : Limits (2*H) (2*B) j p) (hn : p ∉ V.locus) :
    85599 ≤ (V.live p).card := by
  by_contra! hl
  have hp := h.mul (pins (V.live p))
  have hm : p * ∏ z ∈ V.live p, pin z ∈ V.locus := by
    refine V.identity hp (e := H*(2*B+85598)) ?_ ?_ ?_ ?_
    · rw [add_zero]
      nlinarith
    · exact Nat.mul_le_mul_left H (by omega)
    · have h₁ : 85598 < (max (85598 / B) ℓ + 1)*B :=
        (Nat.div_lt_iff_lt_mul V.scale.y).mp (Nat.lt_succ_of_le (le_max_left ..))
      unfold limit
      convert Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left h₁ (2*B)) V.scale.x using 1 <;> ring
    intro z hz
    rw [map_mul,map_prod]
    by_cases he : eval (atJet f z) p = 0
    · rw [he,zero_mul]
    have hlz : z ∈ V.live p := mem_filter.mpr ⟨hz,he⟩
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hlz (by simp [pin,atJet,jet]))
  have := V.prime
  obtain ⟨x,_,hx⟩ := Ideal.IsPrime.prod_mem_iff.mp ((V.prime.mem_or_mem hm).resolve_left hn)
  exact V.nonconstant _ hx
end Grid
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
theorem to_curve (f : Decoders) (z : K) (p : Series) :
    eval (atJet f z) (gen p) = toGeneric (eval (jet f z) p) := by
  have he : atJet f z = toGeneric ∘ jet f z := rfl
  rw [he,gen,eval_map,eval₂_comp]
structure Regular (V : Cloud f s H B ℓ) (p : Series) : Prop where
  zero : gen p ∈ V.locus
  cost : Limits H B B p
  diff : gen (pderiv none p) ∉ V.locus
def visible (f : Decoders) (s : Finset K) (q : Series) :=
  ∀ z ∈ s, ∃ n : ℕ, eval (jet f z) ((pderiv none)^[n] q) ≠ 0
theorem Grid.regular (V : Cloud f s H B ℓ) {q : Series}
    (hq : Limits H B B q) (hz : ∀ z ∈ s, eval (jet f z) q = 0)
    (hv : visible f s q) : ∃ p, Regular V p := by
  have h₀ : gen q ∈ V.locus := by
    apply V.identity (hq.mapped toGeneric) (e:=H*B) (mul_comm ..).le le_rfl
      (by have := V.above;omega)
    intro z h
    rw [to_curve,hz z (V.sub h),map_zero]
  obtain ⟨z,hz'⟩ := V.inhabited
  obtain ⟨n,hv'⟩ := hv z (V.sub hz')
  have hn : gen ((pderiv none)^[n] q) ∉ V.locus := by
    intro he
    have hh := V.on he hz'
    rw [to_curve] at hh
    exact hv' ((map_eq_zero_iff _ injGeneric).mp hh)
  by_contra! hnone
  apply hn
  clear hn hv'
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have hp (n : ℕ) : Limits H B B ((pderiv none)^[n] q) := by
      induction n with
      | zero => exact hq
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ih.pd none
    rw [Function.iterate_succ_apply']
    exact by_contra fun hn => hnone _ ⟨ih,hp n,hn⟩
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
variable {V : Cloud f s H B ℓ} {p : Series} {z : K}
theorem curve_zero (h : Regular V p) (hz : z ∈ V.labels) : eval (jet f z) p = 0 := by
  have hv := V.on h.zero hz
  rw [to_curve] at hv
  exact (map_eq_zero_iff _ injGeneric).mp hv
variable {g r n : ℕ}
def stride (_ : Axis) : Series := 0
theorem stride_cost (j : Axis) :
    WeightCap (fee 1 g r 0) (fee 1 g r 0 j) (stride j) := WeightCap.zero
def pivot (p : Series) := (pderiv none p)^2
def travel (h : WeightCap (fee 1 g r 0) n p) :=
  (Motion.implicitStep none stride_cost h).square
theorem follows (h : Regular V p) (hz : z ∈ V.labels) (hw : WeightCap (fee 1 g r 0) n p) :
    (travel hw).Path (jet f z) := by
  apply Motion.implicit_path none stride_cost hw _ (curve_zero h hz) rfl
  intro j hj
  cases j with
  | none => contradiction
  | some j => simp [stride,jet]
theorem travel_eq (hp : WeightCap (fee 1 g r 0) n p)
    {g' r' n' : ℕ} (hq : WeightCap (fee 1 g' r' 0) n' p) (q : Series) (m : ℕ) :
    (travel hp).follow q m = (travel hq).follow q m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Motion.follow,Motion.follow,ih];rfl
def traceJet (h : Regular V p) (m : ℕ) : Series :=
  (travel h.cost.label).follow (MvPolynomial.X none) m
theorem trace_cost (h : Regular V p) (m : ℕ) :
    Limits (1+m*(2*H)) (m*(2*B)) (m*(2*B)) (traceJet h m) := by
  let y : Series := MvPolynomial.X none
  have hY : Limits 1 0 0 y := Limits.label_var
  have ht : WeightCap (fee 1 0 1 0) (m*(2*B)) (traceJet h m) := by
    rw [traceJet,travel_eq _ h.cost.jets]
    simpa only [zero_add] using (travel h.cost.jets).follow_bound hY.jets m
  refine ⟨(travel h.cost.label).follow_bound hY.label m,ht,ht.decrease _ ?_⟩
  rintro (_|j)
  · exact le_rfl
  simp [fee];omega
theorem trace_value (h : Regular V p) (hz : z ∈ V.labels) (m : ℕ) :
    eval (jet f z) (traceJet h m) =
      eval (jet f z) (pivot p) ^ m * Polynomial.derivative^[m] (f z) := by
  rw [traceJet,Motion.follow_apply _ (follows h hz h.cost.label),eval_X]
  rfl
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
variable {V : Cloud f s H B ℓ} {p : Series} {z : K}
def gate (p : Series) := gen (pivot p)
def factor (p : Series) (f : Decoders) (z : K) :=
  eval (atJet f z) (gate p)
theorem gate_cost (h : Regular V p) : Limits (2*H) (2*B) (2*B) (gate p) := by
  exact Limits.mapped ((h.cost.pd none).pow 2) toGeneric
theorem gate_active (h : Regular V p) : gate p ∉ V.locus := by
  intro hm
  rw [gate,pivot,map_pow,pow_two] at hm
  exact h.diff ((V.prime.mem_or_mem hm).elim id id)
theorem fac7 {m : ℕ} (hm : m < 2130706433) : (m.factorial : K) ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    intro hz
    exact Nat.not_dvd_of_pos_of_lt (by omega) hm ((CharP.cast_eq_zero_iff K 2130706433 _).mp hz)
abbrev ReadCost (H B m : ℕ) (q : JetRing) :=
  Limits (m*(2*H)+1) (m*(2*B)+1) (m*(2*B)+1) q
def reader (h : Regular V p) (m j : ℕ) : JetRing :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    (gate p ^ (m-j) * gen (traceJet h j))
theorem reader_cost (h : Regular V p) {m j : ℕ} (hj : j ≤ m) :
    ReadCost H B m (reader h m j) := by
  have hc := (trace_cost h j).mapped toGeneric
  refine ((((gate_cost h).pow (m-j)).mul hc).mono ?_ ?_ ?_).scal _
  · rw [add_comm 1,←add_assoc,←Nat.add_mul,Nat.sub_add_cancel hj]
  all_goals rw [←Nat.add_mul,Nat.sub_add_cancel hj];omega
theorem reader_apply (h : Regular V p) {m j : ℕ} (hj : j ≤ m)
    (hm : m < 2130706433) (hz : z ∈ V.labels) :
    eval (atJet f z) (reader h m j) =
      factor p f z ^ m * toGeneric (Polynomial.hasseDeriv j (f z)) := by
  rw [reader,map_mul,eval_C,map_mul,map_pow,to_curve,trace_value h hz,
    ←hasse_from_iterate (fac7 (hj.trans_lt hm)),map_mul,map_mul,map_pow,factor,gate,to_curve]
  have he := Nat.sub_add_cancel hj
  conv_rhs => lhs; rw [←he,pow_add]
  ring
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
variable {V : Cloud f s H B ℓ} {p : Series} {z : K}
abbrev baseK : K →+* Generic := toGeneric.comp Polynomial.C
abbrev window (J : Finset I) := 131072 - J.card
theorem side_data (J : Finset I) (t : I) :
    ∃ (α : Fin (window J) → Generic) (β : ↥J → Generic),
      ∀ q : Polynomial K, q.natDegree ≤ 131071 →
        baseK (q.eval (P1.node t)) =
          (∑ j, α j * toGeneric (Polynomial.hasseDeriv j.val q)) +
            ∑ j, β j * baseK (q.eval (P1.node j.val)) := by
  let x : ↥J → Generic := fun j => baseK (P1.node j.val)
  have hi : Function.Injective x := fun i j he =>
    Subtype.ext (P1.node.injective (baseK.injective he))
  have hd (j : ↥J) : x j ≠ toGeneric Polynomial.X := fun he =>
    Polynomial.X_ne_C (P1.node j.val) (injGeneric he.symm)
  have hm : 131071 < window J + Fintype.card ↥J := by
    rw [Fintype.card_coe]; unfold window; omega
  obtain ⟨α,β,he⟩ := mixed_read hi hd hm (baseK (P1.node t))
  refine ⟨α,β,fun q hq => ?_⟩
  have h := he (q.map baseK) (Polynomial.natDegree_map_le.trans hq)
  simp only [x,Polynomial.eval_map_apply,Polynomial.hasseDeriv_map] at h
  simp only [baseK,centre_eval] at h
  exact h
def target (u : Words) (p : Series) (m : ℕ) (t : I) : JetRing :=
  gate p ^ m * (C (baseK (u 0 t)) + C (baseK (u 1 t)) * MvPolynomial.X (some 0))
theorem target_cost (h : Regular V p) (m : ℕ) (u : Words) (t : I) :
    ReadCost H B m (target u p m t) := by
  have h₀ : Limits 0 1 0 (C (baseK (u 0 t)) +
      C (baseK (u 1 t)) * MvPolynomial.X (some 0) : JetRing) :=
    (Limits.const _).add ((Limits.jet_var (0 : Fin 2)).scal _)
  exact (((gate_cost h).pow m).mul h₀).mono (by omega) le_rfl (by omega)
theorem target_apply (p : Series) (m : ℕ) (u : Words) (t : I)
    (z : K) (f : Decoders) :
    eval (atJet f z) (target u p m t) =
      factor p f z ^ m * baseK (u 0 t + z * u 1 t) := by
  rw [target,map_mul,map_pow,map_add,eval_C,map_mul,eval_X,eval_C,map_add,map_mul]
  change _ * (_ + _ * baseK z) = _
  rw [mul_comm (baseK (u 1 t))]
  rfl
def sharedHits (V : Cloud f s H B ℓ) (p : Series) (u : Words) :=
  common u f (V.live (gate p))
theorem sharedHits_lt (h : Regular V p) (hu : Family u f s) :
    (sharedHits V p u).card < 131072 := by
  have ha : V.live (gate p) ⊆ s := (filter_subset _ _).trans V.sub
  have ht := V.many (gate_cost h) (gate_active h)
  exact lt_of_not_ge fun hc => (by
    have hh := common_bound (hu.sub ha) hc
    omega)
theorem known_value (h : Regular V p) (hu : Family u f s)
    (t : ↥(sharedHits V p u)) (hz : z ∈ V.labels) :
    eval (atJet f z) (target u p (window (sharedHits V p u)) t.val) =
      factor p f z ^ window (sharedHits V p u) * baseK ((f z).eval (P1.node t.val)) := by
  rw [target_apply]
  by_cases hf : factor p f z = 0
  · have ht := sharedHits_lt h hu
    have hn : window (sharedHits V p u) ≠ 0 := by unfold window; omega
    rw [hf,zero_pow hn,zero_mul,zero_mul]
  have hz' : z ∈ V.live (gate p) := mem_filter.mpr ⟨hz,hf⟩
  have ht : err u f z t.val = 0 := (mem_filter.mp t.property).2 z hz'
  rw [sub_eq_zero.mp ht]
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
variable {V : Cloud f s H B ℓ} {p : Series} {z : K}
theorem read_test (h : Regular V p) (hu : Family u f s) (t : I) :
    ∃ q : JetRing, ReadCost H B (window (sharedHits V p u)) q ∧
      ∀ z ∈ V.labels, eval (atJet f z) q =
        factor p f z ^ window (sharedHits V p u) * baseK (err u f z t) := by
  let J := sharedHits V p u
  let m := window J
  have hm : m < 2130706433 := by unfold m window; omega
  obtain ⟨α,β,he⟩ := side_data J t
  let g := ∑ j : Fin m, C (α j) * reader h m j.val
  let r := ∑ j : ↥J, C (β j) * target u p m j.val
  have hg : ReadCost H B m g := Limits.sum fun j _ =>
    (reader_cost h j.isLt.le).scal _
  have hr : ReadCost H B m r := Limits.sum fun j _ =>
    (target_cost h m u j.val).scal _
  refine ⟨g+r-target u p m t,(hg.add hr).sub (target_cost h m u t),?_⟩
  intro z hz
  have hp : (f z).natDegree ≤ 131071 := by
    by_cases hq : f z = 0
    · simp [hq]
    exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hq).mpr (hu.deg z (V.sub hz)))
  rw [map_sub,map_add,target_apply,err,map_sub,mul_sub]
  refine congrArg (· - factor p f z ^ m * baseK (u 0 t + z * u 1 t)) ?_
  rw [he _ hp,mul_add,Finset.mul_sum,Finset.mul_sum]
  unfold g r
  rw [map_sum,map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro j _
    rw [map_mul,eval_C,reader_apply h j.isLt.le hm hz]
    exact mul_left_comm _ _ _
  · intro j _
    rw [map_mul,eval_C,known_value h hu j hz]
    exact mul_left_comm _ _ _
def meter (H B m : ℕ) := (2*m+1)*(H*B)
theorem proper_test (h : Regular V p) (hu : Family u f s) (t : I)
    (ht : t ∉ sharedHits V p u) :
    ∃ Q : ProductRing, Q.totalDegree ≤ meter H B (window (sharedHits V p u)) ∧ Q ∉ V.P ∧
      ∀ z ∈ V.labels, ∀ x : At, project (weights H B) V.c x = atJet f z →
        t ∈ zeros u f z → eval (segPoint group x) Q = 0 := by
  obtain ⟨q,hq,hv⟩ := read_test h hu t
  obtain ⟨Q,hQ,hq'⟩ := lift_cost (H := H) (B := B) (e := meter H B (window (sharedHits V p u))) hq
    (by unfold meter; nlinarith only [V.scale.aux.2.2])
    (by unfold meter; nlinarith only [V.scale.aux.2.1]) V.c
  refine ⟨Q,hQ,?_,?_⟩
  · intro hP
    apply ht
    refine mem_filter.mpr ⟨mem_univ _,fun z hz => ?_⟩
    obtain ⟨hz',hn⟩ := mem_filter.mp hz
    obtain ⟨x,hx,he⟩ := (mem_filter.mp hz').2
    have hm := (mem_filter.mp hx).2 Q hP
    rw [aeval_eq_eval,seg_eval,hq',eval_pull,he,hv z hz'] at hm
    exact (map_eq_zero_iff baseK baseK.injective).mp
      ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hn))
  · intro z hz x hx hi
    rw [seg_eval,hq',eval_pull,hx,hv z hz,(mem_filter.mp hi).2,map_zero,mul_zero]
end Koala73.Slices.PairSeed
end
end
end GroupLegacyPart125

section GroupLegacyPart126
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {V : Cloud f s H B} {p : Series} {z : K}
theorem invoice (h : Scale H B) (c : ℕ) (hc : c < 131072) :
    (262144-c) * meter H B (131072-c) < limit H B * (A-c) := by
  have hh : (262144-c) * (2*(131072-c)+1) < 389400 * (A-c) := by
    unfold A
    have h₁ : c ≤ 262144 := by omega
    have h₂ : c ≤ 176547 := by omega
    zify [h₁,h₂,hc.le]
    nlinarith [mul_nonneg (Int.natCast_nonneg c)
      (show 0 ≤ 131072 - (c : ℤ) by omega)]
  rw [default_limit]
  unfold meter
  rw [← mul_assoc, mul_right_comm 389400]
  exact Nat.mul_lt_mul_of_pos_right hh h.aux.1
theorem price (h : Scale H B) {J : Finset I} (hc : J.card < 131072) {Q : I → ProductRing}
    (hq : ∀ t ∉ J, (Q t).totalDegree ≤ meter H B (window J)) :
    (∏ t ∈ univ \ J, Q t).totalDegree < limit H B * (A-J.card) := by
  refine (totalDegree_finsetProd _ _).trans_lt ?_
  refine (sum_le_sum fun t ht => hq t (mem_sdiff.mp ht).2).trans_lt ?_
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
  exact invoice h _ hc
theorem contact {d : ℕ} {J : Finset I} {Q : I → ProductRing} {x : Seg → Generic}
    (hz : d ≤ (zeros u f z).card)
    (hv : ∀ t ∉ J, t ∈ zeros u f z → eval x (Q t) = 0) :
    ∏ t ∈ univ \ J, Q t ∈ thick x (d-J.card) := by
  let H := zeros u f z \ J
  have hs : H ⊆ univ \ J := sdiff_subset_sdiff (subset_univ _) le_rfl
  have ha : d - J.card ≤ H.card :=
    (Nat.sub_le_sub_right hz _).trans (le_card_sdiff ..)
  have hi : ∏ t ∈ H, Q t ∈ ∏ _t ∈ H, thick x 1 := by
    apply Ideal.prod_mem_prod
    intro t ht
    rw [thick_one,aeval_eq_eval]
    exact hv t (mem_sdiff.mp ht).2 (mem_sdiff.mp ht).1
  rw [prod_const] at hi
  rw [thick_eq_pow,←prod_sdiff hs]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right ha hi)
theorem on_all_sites (V : Cloud f s H B) {d : ℕ} {J : Finset I} {Q : I → ProductRing}
    (hm : ∀ z ∈ s, d ≤ (zeros u f z).card)
    (hv : ∀ t ∉ J, ∀ z ∈ V.labels, ∀ x : At, project (weights H B) V.c x = atJet f z →
        t ∈ zeros u f z → eval (segPoint group x) (Q t) = 0) :
    ∀ y ∈ V.sample, ∏ t ∈ univ \ J, Q t ∈ thick y (d-J.card) := by
  intro y hy
  obtain ⟨z,hz,x,rfl,he⟩ := V.labelled y hy
  exact contact (hm z (V.sub hz)) (fun t ht => hv t ht z hz x he)
theorem eliminate (V : Cloud f s H B) {d : ℕ} {J : Finset I} {Q : I → ProductRing}
    (hm : ∀ z ∈ s, d ≤ (zeros u f z).card)
    (ht : 0 < d-J.card)
    (hc : (∏ t ∈ univ \ J, Q t).totalDegree < limit H B * (d-J.card))
    (hn : ∀ t ∉ J, Q t ∉ V.P)
    (hv : ∀ t ∉ J, ∀ z ∈ V.labels, ∀ x : At, project (weights H B) V.c x = atJet f z →
        t ∈ zeros u f z → eval (segPoint group x) (Q t) = 0) : False := by
  have hsites := on_all_sites (u := u) (d := d) (J := J) (Q := Q) V hm hv
  have he : ∏ t ∈ univ \ J, Q t ∈ V.P :=
    V.dense.impose V.pay_pos ht hsites (by exact_mod_cast hc)
  have := V.dense.prime
  obtain ⟨t,ht,hh⟩ := Ideal.IsPrime.prod_mem_iff.mp he
  exact hn t (mem_sdiff.mp ht).2 hh
theorem exclude (h : Regular V p) (hu : Family u f s) : False := by
  let J := sharedHits V p u
  have hc : J.card < 131072 := sharedHits_lt h hu
  choose! Q hq hn hv using proper_test h hu
  have ht : 0 < A-J.card := by unfold A; omega
  exact eliminate V hu.mass ht (price V.scale hc hq) hn hv
theorem count (h : Scale H B) (hu : Family u f s) {q : Series}
    (hn : q ≠ 0) (hp : Limits H B B q) (hz : ∀ z ∈ s, eval (jet f z) q = 0)
    (hv : visible f s q) : s.card ≤ charge H B := by
  by_contra! hs
  have hne : gen q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn
  have he (z : K) (hh : z ∈ s) : eval (atJet f z) (gen q) = 0 := by
    rw [to_curve,hz z hh,map_zero]
  obtain ⟨V⟩ := h.choose hs hne (hp.mapped toGeneric) he
  obtain ⟨p,hh⟩ := V.regular hp hz hv
  exact exclude hh hu
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
theorem constant_term {q : Series} {d : ℕ}
    (hn : gen q ≠ 0) (hd : (gen q).totalDegree ≤ d) (hb : d < 2130706433) :
    ∃ n : ℕ, let r := gen ((pderiv none)^[n] q)
             r ≠ 0 ∧ r.totalDegree ≤ d ∧ none ∉ r.vars := by
  induction d generalizing q with
  | _ =>
    by_cases hi : none ∈ (gen q).vars
    · have he := active_partial (hd.trans_lt hb) hi
      have hh := partial_degree _ he
      rw [pderiv_map] at he hh
      first
      | omega
      | rename_i d ih
        obtain ⟨n,h₁,h₂,h₃⟩ := ih (q := pderiv none q) he (by unfold gen at *;omega) (by omega)
        refine ⟨n+1,?_⟩
        rw [Function.iterate_succ_apply]
        exact ⟨h₁,h₂.trans (Nat.le_succ _),h₃⟩
    · exact ⟨0,hn,hd,hi⟩
def compress : JetRing →+* Polynomial Generic :=
  eval₂Hom Polynomial.C (fun i : Axis =>
    i.elim 1 (fun j => if j = 0 then Polynomial.X else Polynomial.X^2130706433))
def index (m : Axis →₀ ℕ) : ℕ := m (some 0) + 2130706433*m (some 1)
theorem compress_term (m : Axis →₀ ℕ) (a : Generic) :
    compress (monomial m a) = Polynomial.C a * Polynomial.X^index m := by
  unfold compress
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp [Axis,JetVariable,Fintype.prod_option,Fin.prod_univ_succ,index,pow_add,pow_mul]
theorem compress_sum (r : JetRing) :
    compress r = ∑ m ∈ r.support, Polynomial.C (r.coeff m) * Polynomial.X^index m := by
  conv_lhs => rw [r.as_sum,map_sum]
  exact sum_congr rfl (fun m _ => compress_term m _)
variable {r : JetRing}
theorem compress_degree (r : JetRing) :
    (compress r).natDegree ≤ r.totalDegree * 2130706434 := by
  rw [compress_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  refine (Polynomial.natDegree_C_mul_le ..).trans ?_
  rw [Polynomial.natDegree_X_pow]
  have hd (i : Axis) : m i ≤ r.totalDegree :=
    (le_degreeOf_of_mem_support _ hm).trans (degreeOf_le_totalDegree _ _)
  unfold index
  have := hd (some 0)
  have := hd (some 1)
  omega
theorem absent {m : Axis →₀ ℕ} (hr : none ∉ r.vars) (hm : m ∈ r.support) : m none = 0 := by
  have he : degreeOf none r = 0 := by
    by_contra hn
    exact hr (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support _ hm).trans_eq he)
theorem index_inj (hr : none ∉ r.vars) (hd : r.totalDegree < 2130706433)
    {m n : Axis →₀ ℕ} (hm : m ∈ r.support) (hn : n ∈ r.support)
    (he : index m = index n) : m = n := by
  have ha := (le_degreeOf_of_mem_support (some 0) hm).trans_lt
    ((degreeOf_le_totalDegree _ _).trans_lt hd)
  have hb := (le_degreeOf_of_mem_support (some 0) hn).trans_lt
    ((degreeOf_le_totalDegree _ _).trans_lt hd)
  unfold index at he
  ext i
  cases i with
  | none => rw [absent hr hm,absent hr hn]
  | some i =>
    fin_cases i
    · change m (some 0) = n (some 0);omega
    · change m (some 1) = n (some 1);omega
theorem compress_ne (hr : none ∉ r.vars) (hd : r.totalDegree < 2130706433)
    (hn : r ≠ 0) : compress r ≠ 0 := by
  intro he
  obtain ⟨m,hm⟩ := support_nonempty.mpr hn
  have hx := congrArg (fun q : Polynomial Generic => q.coeff (index m)) he
  rw [compress_sum] at hx
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hx
  rw [sum_eq_single_of_mem m hm] at hx
  · simp [Polynomial.coeff_C_mul] at hx; exact mem_support_iff.mp hm hx
  intro n hne hnm
  have he' : index m ≠ index n := fun h => hnm (index_inj hr hd hm hne h).symm
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right he',mul_zero]
theorem compress_apply (hr : none ∉ r.vars) (f : Decoders) (z : K) :
    Polynomial.eval (baseK z) (compress r) = eval (atJet f z) r := by
  rw [compress_sum,Polynomial.eval_finsetSum]
  conv_rhs => rw [r.as_sum,map_sum]
  apply sum_congr rfl
  intro m hm
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  have hx := absent hr hm
  simp [Axis,JetVariable,Fintype.prod_option,Fin.prod_univ_succ,index,pow_add,pow_mul,
    atJet,baseK,jet,hx]
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
theorem bound (h : Scale H B) (hu : Family u f s) {q : Series}
    (hn : q ≠ 0) (hp : Limits H B B q) (hz : ∀ z ∈ s, eval (jet f z) q = 0) :
    s.card ≤ charge H B + (H+B) * 2130706434 := by
  have he : gen q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn
  obtain ⟨n,hr,hd,ha⟩ := constant_term he (hp.mapped toGeneric).total h.sum
  let r := gen ((pderiv none)^[n] q)
  let t := s.filter fun z => eval (atJet f z) r = 0
  have ht : t.card ≤ (H+B) * 2130706434 := by
    refine le_trans ?_ ((compress_degree r).trans (Nat.mul_le_mul_right _ hd))
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (compress_ne ha (hd.trans_lt h.sum) hr) baseK.injective.injOn
    intro z hz'
    rw [compress_apply ha f]
    exact (mem_filter.mp hz').2
  have vis : visible f (s \ t) q := by
    intro z hs
    refine ⟨n,fun h₁ => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,?_⟩)⟩
    unfold r
    rw [to_curve,h₁,map_zero]
  have hsub : s \ t ⊆ s := sdiff_subset
  have hv := count h (hu.sub hsub) hn hp (fun z ht' => hz z (hsub ht')) vis
  have hl := le_card_sdiff t s
  omega
theorem stop (hu : Family u f s) (hs : 133021931750570104 ≤ s.card) {q : Series}
    (hn : q ≠ 0) (hp : Limits 9 180 180 q) (hz : ∀ z ∈ s, eval (jet f z) q = 0) :
    False := by
  have hl := bound ⟨by decide, by decide, by decide⟩ hu hn hp hz
  exact (not_lt_of_ge (hs.trans hl)) (by decide +kernel)
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
abbrev Source (r : ℕ) := box 131071 tally 9 (budget r)
abbrev Expense (r : ℕ) := box 131071 (tally-(131071+21905)) 8 (budget r-r)
abbrev Refund (r : ℕ) := box 1 6 5 (budget r-r)
theorem in_box (hn : 0 < n) :
    F ∈ box d n B H ↔ WeightCap (height d) (n-1) F ∧ WeightCap values B F ∧
      WeightCap joint H F := by
  rw [box,mem_restrictSupport_iff]
  constructor
  · intro hs
    refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
    · rw [ht]; exact Nat.le_sub_one_of_lt (hs hi).1
    · rw [val_wt]; exact (hs hi).2.1
    · rw [both]; exact (hs hi).2.2
  · rintro ⟨ha,hb,hc⟩ e he
    refine ⟨?_,?_,?_⟩
    · rw [←ht];exact (ha e he).trans_lt (by omega)
    · rw [←val_wt]; exact hb e he
    · rw [←both]; exact hc e he
theorem divide (h : Reduced P Q R) (hl : 21905 ≤ widthPair P Q)
    (hr : weightedTotalDegree joint (row P Q R) = r)
    (hf : F ∈ Source r) (he : F = row P Q R * G) : G ∈ Expense r := by
  by_cases hg : G = 0
  · rw [hg];exact Submodule.zero_mem _
  have hn := row_ne h.lp Q R
  obtain ⟨ha,hb,hc⟩ := (in_box (by decide : 0 < tally)).mp hf
  have h₁ := cap_iff.mp ha
  have h₂ := cap_iff.mp hb
  have h₃ := cap_iff.mp hc
  rw [he,cap_mul hn hg] at h₁ h₂ h₃
  rw [row_values h.lp] at h₂
  rw [hr] at h₃
  have hm := lower_height (R:=R) hl
  apply (in_box (by decide : 0 < tally-(131071+21905))).mpr
  exact ⟨cap_iff.mpr (by omega),cap_iff.mpr (by omega),cap_iff.mpr (by omega)⟩
def multiples (L : Form) (r : ℕ) : ↥(Expense r) →ₗ[K] Form where
  toFun x := L*x.val
  map_add' x y := mul_add _ _ _
  map_smul' c x := mul_smul_comm _ _ _
theorem select {M N : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Finite K N]
    (g : M →ₗ[K] N) (t : M →ₗ[K] Form)
    (hi : ∀ x ∈ LinearMap.ker g, t x = 0 → x = 0)
    (hl : finrank K N + finrank K (Expense r) < finrank K M) (L : Form) :
    ∃ x ∈ LinearMap.ker g, t x ∉ LinearMap.range (multiples L r) := by
  by_contra! hn
  let φ := t.comp (LinearMap.ker g).subtype
  have hh : Function.Injective φ := by
    intro a b he
    exact Subtype.ext (sub_eq_zero.mp (hi (a.val-b.val)
      (Submodule.sub_mem _ a.property b.property) ((map_sub ..).trans (sub_eq_zero.mpr he))))
  have hx : LinearMap.range φ ≤ LinearMap.range (multiples L r) := by
    rintro _ ⟨x,rfl⟩
    exact hn _ x.property
  have hker := (LinearMap.finrank_range_of_inj hh).symm.le.trans
    ((Submodule.finrank_mono hx).trans (LinearMap.finrank_range_le _))
  have hdim := g.finrank_range_add_finrank_ker
  have hi' := (LinearMap.range g).finrank_le
  omega
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
def pin (i : ν) (x : K) : MvPolynomial ν K →+* MvPolynomial ν K :=
  eval₂Hom C (fun j => if i = j then C x else MvPolynomial.X j)
omit [Fintype ν] in
@[simp] theorem pin_C (i : ν) (x c : K) : pin i x (C c) = C c := eval₂Hom_C ..
omit [Fintype ν] in
@[simp] theorem pin_X (i j : ν) (x : K) :
    pin i x (MvPolynomial.X j) = if i = j then C x else MvPolynomial.X j :=
  eval₂Hom_X' ..
theorem pin_cap (i : ν) (x : K) (g : MvPolynomial ν K) (j : ν) :
    degreeOf j (pin i x g) ≤ if i = j then 0 else degreeOf j g := by
  conv_lhs => rw [g.as_sum,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun m hm => ?_)
  rw [pin,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  refine (degreeOf_C_mul_le ..).trans ((degreeOf_prod_le ..).trans ?_)
  rw [sum_eq_single j]
  · refine (degreeOf_pow_le ..).trans ?_
    by_cases hj : i = j
    · simp [hj]
    simpa [hj,degreeOf_X] using (degreeOf_le_iff.mp le_rfl m hm : m j ≤ degreeOf j g)
  · intro k _ hne
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_pow_le ..).trans ?_
    split <;> simp [degreeOf_X,hne.symm]
  · simp
theorem pin_mono (i : ν) (x : K) (g : MvPolynomial ν K) (j : ν) :
    degreeOf j (pin i x g) ≤ degreeOf j g :=
  (pin_cap ..).trans (by split <;> omega)
theorem pin_constant (i : ν) (x : K) (g : MvPolynomial ν K) :
    degreeOf i (pin i x g) = 0 :=
  Nat.eq_zero_of_le_zero ((pin_cap ..).trans (by simp))
@[simp] theorem look_C (x c : K) : look x (C c) = C c := by
  rw [look_apply,layers,finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply,Polynomial.eval_C]
@[simp] theorem look_X (x : K) (j : Fin 2) :
    look x (MvPolynomial.X j.succ) = MvPolynomial.X j := by
  rw [look_apply,layers,finSuccEquiv_X_succ,Polynomial.eval_C]
@[simp] theorem look_X0 (x : K) : look x (MvPolynomial.X 0) = C x := by
  rw [look_apply,layers,finSuccEquiv_X_zero,Polynomial.eval_X]
theorem commute (j : Fin 2) (x z : K) (P : Form3) :
    look x (pin j.succ z P) = pin j z (look x P) := by
  suffices hh : (look x).comp (pin j.succ z) = (pin j z).comp (look x) by
    exact DFunLike.congr_fun hh P
  apply MvPolynomial.ringHom_ext
  · intro c;simp
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  simp only [RingHom.comp_apply,pin_X,look_X,Fin.succ_inj]
  by_cases h : j = i <;> simp [h]
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
def coord (i : Fin 2) (z : K) := ![z,σ z] i
theorem coord_inj (i : Fin 2) : Function.Injective (coord i) := by
  fin_cases i
  · exact Function.injective_id
  exact σ.injective
theorem value_C (z c : K) : value z (C c) = Polynomial.C c := by
  rw [value_apply,layers,finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply,Polynomial.map_C]
  simp [point]
theorem value_X (z : K) (i : Fin 2) :
    value z (MvPolynomial.X i.succ) = Polynomial.C (coord i z) := by
  rw [value_apply,layers,finSuccEquiv_X_succ,Polynomial.map_C]
  simp [point,coord]
theorem specialized (i : Fin 2) (z : K) (P : Form3) :
    value z (pin i.succ (coord i z) P) = value z P := by
  suffices he : (value z).comp (pin i.succ (coord i z)) = value z by
    exact DFunLike.congr_fun he P
  apply MvPolynomial.ringHom_ext
  · intro c;simp
  intro j
  rw [RingHom.comp_apply,pin_X]
  split_ifs with h
  · subst j;rw [value_C,value_X]
  rfl
theorem pick (i : Fin 2) (hn : P ≠ 0) (hp : thin 8 P) (s : Finset K)
    (hl : 133021931750570104 ≤ s.card) :
    ∃ a b : K, a ≠ b ∧ pin i.succ a P ≠ 0 ∧ pin i.succ b P ≠ 0 := by
  let B := s.filter fun z => value z P = 0
  have hh : B.card ≤ 8+p*8 := hp.few (by decide) hn s
  have hx : 1 < (s \ B).card := by
    rw [card_sdiff_of_subset (show B ⊆ s from filter_subset ..)]
    unfold p at hh;omega
  have hne (z : K) (hz : z ∈ s \ B) : pin i.succ (coord i z) P ≠ 0 := by
    intro h
    have he := specialized i z P
    rw [h,map_zero] at he
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he.symm⟩)
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hx
  exact ⟨_,_,(coord_inj i).ne hab,hne a ha,hne b hb⟩
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
theorem term (e : Powers) (a : K) :
    monomial e a = C a * (MvPolynomial.X 0^e 0 * (MvPolynomial.X 1^e 1 * (MvPolynomial.X 2^e 2 * (MvPolynomial.X 3^e 3 * MvPolynomial.X 4^e 4)))) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ]
theorem up_down (h : WeightCap values 0 F) : up (down F) = F := by
  rw [F.as_sum,map_sum,map_sum]
  refine sum_congr rfl ?_
  intro e he
  have hw := h e he
  rw [val_wt] at hw
  have hl : e 3 = 0 := by omega
  have hr : e 4 = 0 := by omega
  simp [term e,hl,hr,up,down]
theorem unit_factor (hp : Primitive P Q R) (he : row P Q R = F*G)
    (hf : WeightCap values 0 F) : IsUnit F := by
  have h₁ : F ∣ up P := by
    rw [←row_y P Q R,he,pderiv_mul,independent hf 3 (.inl rfl),zero_mul,zero_add]
    exact dvd_mul_right _ _
  have h₂ : F ∣ up Q := by
    rw [←row_w P Q R,he,pderiv_mul,independent hf 4 (.inr rfl),zero_mul,zero_add]
    exact dvd_mul_right _ _
  have h₃ : down F ∣ R := by
    rw [←dvd_neg,←row_down P Q R,he,map_mul]
    exact dvd_mul_right _ _
  have hi := hp (down F) (by simpa only [down_up] using map_dvd down h₁)
    (by simpa only [down_up] using map_dvd down h₂) h₃
  rw [←up_down hf]
  exact hi.map up
theorem row_add (h : Reduced P Q R) (he : row P Q R = F*G) :
    weightedTotalDegree values F + weightedTotalDegree values G = 1 := by
  have hn : F*G ≠ 0 := he ▸ row_ne h.lp Q R
  rw [←cap_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),←he,row_values h.lp]
theorem row_not_dvd (h : Reduced P Q R) (hn : F ≠ 0) (hf : WeightCap values 0 F) :
    ¬row P Q R ∣ F := by
  rintro ⟨G,hg⟩
  have hg' : G ≠ 0 := right_ne_zero_of_mul (hg ▸ hn : row P Q R*G ≠ 0)
  have hl := cap_iff.mp hf
  rw [hg,cap_mul (row_ne h.lp Q R) hg',row_values h.lp] at hl
  omega
theorem row_prime (h : Reduced P Q R) : Prime (row P Q R) := by
  rw [←irreducible_iff_prime,irreducible_iff]
  refine ⟨fun he => row_not_dvd h (one_ne_zero : (1:Form) ≠ 0) WeightCap.one he.dvd,?_⟩
  intro F G he
  have hc := row_add h he
  rcases (show weightedTotalDegree values F ≤ 0 ∨ weightedTotalDegree values G ≤ 0
    from by omega) with hf|hg
  · exact .inl (unit_factor h.prim he (cap_iff.mpr hf))
  · exact .inr (unit_factor h.prim (he.trans (mul_comm ..)) (cap_iff.mpr hg))
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
def run (f : Decoders) (z : K) : Form →+* Polynomial K :=
  eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.C z,Polynomial.C (σ z),f z,primeMap f z]
def pack : Form3 →+* Series :=
  eval₂Hom (C.comp Polynomial.C) ![C Polynomial.X,MvPolynomial.X (some 0),MvPolynomial.X (some 1)]
def embed : Series →+* Form :=
  eval₂Hom (Polynomial.eval₂RingHom C (MvPolynomial.X 0))
    (fun i : Axis => i.elim (MvPolynomial.X 3) (fun j => if j = 0 then MvPolynomial.X 1 else MvPolynomial.X 2))
theorem embed_pack (P : Form3) : embed (pack P) = up P := by
  suffices embed.comp pack = up from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c; simp [pack,embed,up]
  · intro i; fin_cases i <;> simp [pack,embed,up]
theorem run_base (f : Decoders) (z : K) :
    (run f z).comp (Polynomial.eval₂RingHom C (MvPolynomial.X 0)) = RingHom.id (Polynomial K) := by
  apply Polynomial.ringHom_ext
  · intro c; simp [run]
  · simp [run]
theorem run_embed (f : Decoders) (z : K) (q : Series) :
    run f z (embed q) = eval (jet f z) q := by
  suffices (run f z).comp embed = eval (jet f z) from DFunLike.congr_fun this q
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,embed,eval₂Hom_C,eval_C]
    exact DFunLike.congr_fun (run_base f z) c
  · rintro (_|j)
    · simp [run,embed,jet]
    · fin_cases j
      · change run f z (embed (MvPolynomial.X (some 0))) = eval (jet f z) (MvPolynomial.X (some 0))
        have he : jet f z (some 0) = Polynomial.C z := by rw [jet,ite_eq_left rfl]
        rw [eval_X,he]
        simp [run,embed]
      · have he : jet f z (some 1) = Polynomial.C (σ z) := by
          rw [jet,ite_eq_right (by decide)]
          exact congrArg Polynomial.C (frobenius_def p z).symm
        change run f z (embed (MvPolynomial.X (some 1))) = eval (jet f z) (MvPolynomial.X (some 1))
        rw [eval_X,he]
        simp [run,embed]
theorem run_up (f : Decoders) (z : K) (P : Form3) : run f z (up P) = value z P := by
  suffices (run f z).comp up = value z from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c; simp [run,up,value_C]
  · intro i
    induction i using Fin.cases with
    | zero =>
      rw [RingHom.comp_apply,value_apply,layers,finSuccEquiv_X_zero,Polynomial.map_X]
      simp [run,up]
    | succ i =>
      rw [RingHom.comp_apply,value_X]
      fin_cases i <;> simp [up,run,coord]
theorem run_row (h : Marked u f s P Q R) (hz : z ∈ s) : run f z (row P Q R) = 0 := by
  rw [row,map_sub,map_add,map_mul,map_mul,run_up,run_up,run_up]
  rw [run,eval₂Hom_X',eval₂Hom_X']
  exact sub_eq_zero.mpr (h.law z hz)
theorem pack_limits (hp : WeightCap seeds n P) : Limits 0 n n (pack P) := by
  have h₀ : WeightCap (fun _ => 0) 0 P := by intro i _; simp [Finsupp.weight_eq_sum]
  have hj : WeightCap (fee 1 0 1 0) n (pack P) := by
    apply hp.substitute
    · intro c; simp only [pack,eval₂Hom_C,RingHom.comp_apply];exact WeightCap.const _
    · intro i; fin_cases i <;> simp [pack]
      all_goals first | exact WeightCap.const _ | exact WeightCap.var _
  refine ⟨?_,hj,hj.decrease _ ?_⟩
  · apply h₀.substitute
    · intro c; simp only [pack,eval₂Hom_C,RingHom.comp_apply];exact WeightCap.const _
    · intro i; fin_cases i <;> simp [pack]
      all_goals first | exact WeightCap.const _ | exact WeightCap.var _
  · rintro (_|j)
    · decide
    · fin_cases j <;> decide
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
def rise (u : Words) (i : I) : Form := C (u 0 i) + MvPolynomial.X 1*C (u 1 i)
def rise' (u : Words) (i : I) : Form := C (σ (u 0 i)) + MvPolynomial.X 2*C (σ (u 1 i))
def center (u : Words) (i : I) : Form →+* Form := eval₂Hom C
  ![MvPolynomial.X 0+C (P1.node i), MvPolynomial.X 1,MvPolynomial.X 2,MvPolynomial.X 3+rise u i,MvPolynomial.X 4+rise' u i]
def base : Form →+* Form2 := eval₂Hom C ![0,MvPolynomial.X 0,MvPolynomial.X 1,0,0]
theorem base_on (u : Words) (i : I) (P : Form3) :
    base (center u i (up P)) = look (P1.node i) P := by
  suffices base.comp ((center u i).comp up) = look (P1.node i) from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [look_apply,layers,finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply]
    simp [base,center,up]
  · intro j
    induction j using Fin.cases with
    | zero =>
      rw [look_apply,layers,finSuccEquiv_X_zero]
      simp [base,center,up]
    | succ j =>
      rw [look_apply,layers,finSuccEquiv_X_succ]
      fin_cases j <;> simp [base,center,up]
theorem center_cost (hf : WeightCap joint n F) (u : Words) (i : I) :
    WeightCap joint n (center u i F) := by
  apply hf.substitute
  · intro c; simp only [center,eval₂Hom_C]; exact WeightCap.const _
  · intro j
    have hx (c : K) : WeightCap joint 0 (C c : Form) := WeightCap.const c
    have ht (a b : K) (l : Fin 5) (hl : joint l = 1) :
        WeightCap joint 1 (C a+MvPolynomial.X l*C b) :=
      ((hx a).mono (by decide)).add
        (((WeightCap.var l).mul (hx b)).mono (by omega))
    rw [center,eval₂Hom_X']
    fin_cases j
    · exact (WeightCap.var 0).add (hx _)
    · exact WeightCap.var 1
    · exact WeightCap.var 2
    · exact (WeightCap.var 3).add (ht _ _ 1 rfl)
    · exact (WeightCap.var 4).add (ht _ _ 2 rfl)
theorem center_smul (u : Words) (i : I) (a : K) (F : Form) :
    center u i (a • F) = a • center u i F := by
  rw [smul_eq_C_mul,map_mul,center,eval₂Hom_C,smul_eq_C_mul]
end Koala73.Slices.Cut
end
end
end GroupLegacyPart126

section GroupLegacyPart127
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
theorem depth_base (hd : depth (height 1) 1 F) : base F = 0 := by
  rw [F.as_sum,map_sum]
  apply sum_eq_zero
  intro e he
  have hx := hd e he
  rw [ht,one_mul] at hx
  rcases (show e 0 ≠ 0 ∨ e 3 ≠ 0 ∨ e 4 ≠ 0 from by omega) with hv|hv|hv <;>
    simp [term,base,zero_pow hv]
theorem depth_pd {j : Fin 5} (hj : height 1 j = 1)
    (hd : depth (height 1) 2 F) : depth (height 1) 1 (pderiv j F) := by
  intro e he
  have hx : e + Finsupp.single j 1 ∈ F.support := by
    rw [MvPolynomial.mem_support_iff]
    exact left_ne_zero_of_mul (by rw [←coeff_pderiv]; exact MvPolynomial.mem_support_iff.mp he)
  have hh := hd _ hx
  rw [map_add,Finsupp.weight_single,one_smul,hj] at hh
  omega
theorem center_pd {j : Fin 5} (hj : j=3 ∨ j=4) (u : Words) (i : I) (F : Form) :
    pderiv j (center u i F) = center u i (pderiv j F) := by
  have hc (k : Fin 5) : pderiv j (center u i (MvPolynomial.X k)) = center u i (pderiv j (MvPolynomial.X k)) := by
    rcases hj with rfl|rfl <;> fin_cases k <;> simp [center,rise,rise',pderiv_X]
  induction F using MvPolynomial.induction_on with
  | C a => simp [center]
  | add U V hu hv => rw [map_add,map_add,hu,hv,map_add,map_add]
  | mul_X U k hu => rw [map_mul,pderiv_mul,hu,hc,pderiv_mul,map_add,map_mul,map_mul]
theorem shallow (h : Reduced P Q R) :
    ∃ e ∈ (center u i (row P Q R)).support, Finsupp.weight (height 1) e ≤ 1 := by
  by_contra! hn
  have hd : depth (height 1) 2 (center u i (row P Q R)) := hn
  have hi : defect u P Q R i = 0 := by
    have hv := depth_base (F:=center u i (row P Q R)) (fun e he =>
      (show 1 ≤ 2 by decide).trans (hd e he))
    rw [row,map_sub,map_add,map_mul,map_mul,map_sub,map_add,map_mul,map_mul,
      base_on,base_on,base_on] at hv
    simpa [defect,base,center,rise,rise',feed,feed'] using hv
  have hy := depth_base (depth_pd (j:=3) rfl hd)
  have hw := depth_base (depth_pd (j:=4) rfl hd)
  rw [center_pd (.inl rfl),row_y,base_on] at hy
  rw [center_pd (.inr rfl),row_w,base_on] at hw
  have hr := ((h.prim.site (P1.node i)).resolve_left (not_not.mpr hy)).resolve_left
    (not_not.mpr hw)
  rw [defect,hy,hw,zero_mul,zero_mul,add_zero,zero_sub,neg_eq_zero] at hi
  exact hr hi
theorem local_inj (h : Reduced P Q R)
    (hg : G ∈ box 1 6 5 H)
    (hd : depth (height 1) 7 (center u i (row P Q R) * G)) : G = 0 := by
  obtain ⟨e,he,hw⟩ := shallow (u:=u) (i:=i) h
  have ho := depth_cancel (m:=6) he hw hd
  by_contra hn
  obtain ⟨x,hx⟩ := support_nonempty.mpr hn
  have hl := ho x hx
  rw [ht] at hl
  exact (not_lt_of_ge hl) (((mem_restrictSupport_iff K).mp hg hx).1)
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
instance slotType : Fintype ↥(slots d n B H) := Fintype.ofEquiv _ (listing d n B H).symm
abbrev DataSet (r : ℕ) := ↥(Source r) × (I → ↥(Refund r))
abbrev Layer (r : ℕ) := ↥(slots 1 7 6 (budget r)) → K
abbrev Receipts (r : ℕ) := I → Layer r
theorem layer_size (r : ℕ) : finrank K (Layer r) = localCost r := by
  rw [finrank_pi]
  exact (finrank_eq_card_basis (basisRestrictSupport K (slots 1 7 6 (budget r)))).symm.trans
    (size 1 7 6 _)
theorem room (hl : 1 ≤ r) (hr : r ≤ 16) :
    finrank K (Receipts r) + finrank K (Expense r) < finrank K (DataSet r) := by
  have many (M : Type) [AddCommGroup M] [Module K M] [Module.Finite K M] :
      finrank K (I → M) = 262144 * finrank K M := by
    rw [finrank_pi_fintype,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
  rw [finrank_prod,many (Layer r),many ↥(Refund r)]
  simp only [layer_size,Expense,Refund,Source,size]
  exact amount hl hr
def demandAt (u : Words) (L : Form) (r : ℕ) (i : I) : DataSet r →ₗ[K] Form where
  toFun x := center u i x.1.val - center u i L * (x.2 i).val
  map_add' x y := by simp [mul_add];abel
  map_smul' c x := by simp [center_smul,smul_sub]
def coefficients (r : ℕ) : Form →ₗ[K] Layer r where
  toFun F e := F.coeff e.val
  map_add' F G := by funext e;exact map_add (coeffAddMonoidHom e.val) F G
  map_smul' c F := by funext e;exact coeff_smul _ _ _
def impose (u : Words) (L : Form) (r : ℕ) : DataSet r →ₗ[K] Receipts r :=
  LinearMap.pi fun i => (coefficients r).comp (demandAt u L r i)
def globalPart (r : ℕ) : DataSet r →ₗ[K] Form :=
  (Source r).subtype.comp (LinearMap.fst _ _ _)
theorem local_depth (hr : weightedTotalDegree joint L = r) (hle : r ≤ 16)
    {x : DataSet r} (hx : x ∈ LinearMap.ker (impose u L r)) (i : I) :
    depth (height 1) 7 (demandAt u L r i x) := by
  have h : r ≤ budget r := by unfold budget;omega
  have htot : ∀ e ∈ (demandAt u L r i x).support, Finsupp.weight joint e ≤ budget r := by
    have hf := ((in_box (by decide : 0 < tally)).mp x.1.property).2.2
    have hg := ((in_box (by decide : 0 < 6)).mp (x.2 i).property).2.2
    have hc : WeightCap joint r L := cap_iff.mpr hr.le
    exact (center_cost hf u i).sub (((center_cost hc u i).mul hg).mono (by omega))
  intro e he
  by_contra! hn'
  rw [ht,one_mul] at hn'
  have hh := htot e he
  rw [both] at hh
  have hs : e ∈ slots 1 7 6 (budget r) := ⟨by omega,by omega,hh⟩
  have hz := LinearMap.mem_ker.mp hx
  exact MvPolynomial.mem_support_iff.mp he (congrFun (congrFun hz i) ⟨e,hs⟩)
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
def repeats (u : Words) (L F : Form) := ∀ i : I, ∃ G : Form,
  depth (height 1) 7 (center u i F - center u i L * G)
theorem unique_global (h : Reduced P Q R) (hr : weightedTotalDegree joint (row P Q R) = r)
    (x : DataSet r) (hx : x ∈ LinearMap.ker (impose u (row P Q R) r))
    (hz : globalPart r x = 0) : x = 0 := by
  have h₀ : x.1.val = 0 := hz
  refine Prod.ext (Subtype.ext h₀) (funext fun i => Subtype.ext ?_)
  have hd := local_depth hr (hr ▸ joint_le h) hx i
  change depth _ _ (center u i x.1.val - _ * (x.2 i).val) at hd
  rw [h₀,map_zero,zero_sub] at hd
  exact local_inj (u:=u) (i:=i) h (x.2 i).property
    (fun e he => hd e (by rwa [support_neg]))
theorem interpolate (u : Words) (h : Reduced P Q R) (hl : 21905 ≤ widthPair P Q) :
    ∃ F ∈ Source (weightedTotalDegree joint (row P Q R)),
      ¬ (row P Q R ∣ F) ∧ repeats u (row P Q R) F := by
  let r := weightedTotalDegree joint (row P Q R)
  have hp := joint_pos h.lp Q R
  have hh := joint_le h
  obtain ⟨x,hx,hn⟩ := select (impose u (row P Q R) r) (globalPart r)
    (unique_global h rfl) (room hp hh) (row P Q R)
  refine ⟨x.1.val,x.1.property,?_,fun i => ⟨(x.2 i).val,local_depth rfl hh hx i⟩⟩
  rintro ⟨G,he⟩
  exact hn ⟨⟨G,divide h hl rfl x.1.property he⟩,he.symm⟩
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
def place (u : Words) (f : Decoders) (z : K) (i : I) : Form →+* Polynomial K :=
  eval₂Hom Polynomial.C ![Polynomial.X-Polynomial.C (P1.node i), Polynomial.C z,
    Polynomial.C (σ z), f z-Polynomial.C (u 0 i + z*u 1 i),
    primeMap f z-Polynomial.C (σ (u 0 i+z*u 1 i))]
theorem place_center (u : Words) (f : Decoders) (z : K) (i : I) (F : Form) :
    place u f z i (center u i F) = run f z F := by
  suffices (place u f z i).comp (center u i) = run f z from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro c; simp [place,center,run]
  · intro j
    fin_cases j <;> simp [place,center,run,rise,rise']
abbrev van (i : I) := Polynomial.X-Polynomial.C (P1.node i)
theorem at_hit (hi : i ∈ zeros u f z) :
    van i ∣ f z-Polynomial.C (u 0 i + z*u 1 i) ∧
    van i ∣ primeMap f z-Polynomial.C (σ (u 0 i+z*u 1 i)) := by
  have hx : Polynomial.eval (P1.node i) (f z) = u 0 i + z*u 1 i :=
    sub_eq_zero.mp (mem_filter.mp hi).2
  constructor <;> apply Polynomial.dvd_iff_isRoot.mpr <;>
    rw [Polynomial.IsRoot,Polynomial.eval_sub,Polynomial.eval_C]
  · rw [hx,sub_self]
  · rw [primeMap,Soft.Twist.conjugate,hx]
    exact sub_self _
theorem multiple {F : Form} (hi : i ∈ zeros u f z) (hd : depth (height 1) 7 F) :
    van i^7 ∣ place u f z i F := by
  obtain ⟨hy,hw⟩ := at_hit hi
  rw [F.as_sum,map_sum]
  apply dvd_sum
  intro e he
  have hb := hd e he
  rw [ht,one_mul] at hb
  refine (pow_dvd_pow (van i) hb).trans ?_
  rw [pow_add,pow_add,term]
  simp only [place,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X']
  exact dvd_mul_of_dvd_right (mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow_of_dvd hy _) (pow_dvd_pow_of_dvd hw _)) _) _)) _
theorem repeated (hi : i ∈ zeros u f z) (hl : run f z L = 0) (ht : repeats u L F) :
    van i^7 ∣ run f z F := by
  obtain ⟨G,hg⟩ := ht i
  have hh := multiple hi hg
  rw [map_sub,map_mul,place_center,place_center,hl,zero_mul,sub_zero] at hh
  exact hh
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
def stem (e : Powers) (a : K) : Series :=
  C (Polynomial.C a * Polynomial.X^e 0) *
    (MvPolynomial.X (some 0)^e 1 * (MvPolynomial.X (some 1)^e 2 * MvPolynomial.X none^e 3))
def top (P R : Form3) : Series := pack R - pack P * MvPolynomial.X none
def clearTerm (P Q R : Form3) (e : Powers) (a : K) : Series :=
  stem e a * (pack Q ^ (9-e 4) * top P R ^ e 4)
def clearRow (P Q R : Form3) (F : Form) : Series :=
  ∑ e ∈ F.support, clearTerm P Q R e (F.coeff e)
theorem stem_cost (e : Powers) (a : K) : Limits (e 3) (e 1+e 2) (e 1+e 2) (stem e a) := by
  have h₀ : Limits 0 1 1 (MvPolynomial.X (some 0) : Series) :=
    (Limits.jet_var _).mono le_rfl le_rfl (by decide)
  have h₁ : Limits 0 1 1 (MvPolynomial.X (some 1) : Series) := Limits.jet_var (d:=1) 1
  have h₂ : Limits 1 0 0 (MvPolynomial.X none : Series) := Limits.label_var
  exact ((((h₀.pow (e 1)).mul ((h₁.pow (e 2)).mul (h₂.pow (e 3)))).mono
    (by simp) (by simp) (by simp))).scal _
theorem top_cost (h : WeightCap joint r (row P Q R)) :
    Limits 1 r r (top P R) := by
  obtain ⟨ha,_,hr⟩ := row_cost h
  have hy : Limits 1 0 0 (MvPolynomial.X none : Series) := Limits.label_var
  exact ((pack_limits hr).mono (by decide) le_rfl le_rfl).sub
    (((pack_limits ha).mul hy).mono le_rfl (by omega) (by omega))
theorem term_cost (h : WeightCap joint r (row P Q R)) (a : K)
    (he : e 3+e 4 ≤ 9) (hj : e 1+e 2+(e 3+e 4) ≤ budget r) (hr : r ≤ 16) (hl : 1 ≤ r) :
    Limits 9 180 180 (clearTerm P Q R e a) := by
  have hq := pack_limits (row_cost h).2.1
  have hcost := (stem_cost e a).mul ((hq.pow (9-e 4)).mul ((top_cost h).pow (e 4)))
  have hh : (9-e 4)*(r-1)+e 4*r = 9*(r-1)+e 4 := by
    have h₀ : e 4 * r = e 4 * (r-1) + e 4 := by
      conv_lhs => rhs; rw [← Nat.sub_add_cancel hl]
      simp [mul_add]
    rw [h₀,←add_assoc,←add_mul,Nat.sub_add_cancel (by omega)]
  unfold budget at hj
  exact hcost.mono (by simp;omega) (by omega) (by omega)
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
theorem stem_embed (e : Powers) (a : K) :
    monomial e a = embed (stem e a) * MvPolynomial.X 4 ^ e 4 := by
  rw [term]
  simp [stem,embed,mul_assoc]
theorem top_embed (P R : Form3) : embed (top P R) = up R - up P*MvPolynomial.X 3 := by
  rw [top,map_sub,map_mul,embed_pack,embed_pack]
  simp [embed]
theorem congr_term (P Q R : Form3) (a : K) (he : e 4 ≤ 9) :
    row P Q R ∣ up Q^9*monomial e a - embed (clearTerm P Q R e a) := by
  rw [stem_embed,clearTerm,map_mul,map_mul,map_pow,map_pow,embed_pack]
  have hrow : row P Q R = up Q*MvPolynomial.X 4 - embed (top P R) := by
    rw [row,top_embed];ring
  have hq : up Q^9 = up Q^(9-e 4)*up Q^e 4 := by
    rw [←pow_add,Nat.sub_add_cancel he]
  have heq : up Q^9*(embed (stem e a)*MvPolynomial.X 4^e 4) -
      embed (stem e a) * (up Q^(9-e 4)*embed (top P R)^e 4) =
      embed (stem e a)*up Q^(9-e 4)*((up Q*MvPolynomial.X 4)^e 4-embed (top P R)^e 4) := by
    rw [mul_pow,hq];ring
  rw [heq,hrow]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow ..) _
theorem congr_row (P Q R : Form3) (h : WeightCap values 9 F) :
    row P Q R ∣ up Q^9*F-embed (clearRow P Q R F) := by
  conv_rhs => lhs;rhs;rw [F.as_sum]
  rw [mul_sum,clearRow,map_sum,←sum_sub_distrib]
  apply dvd_sum
  intro e he
  have hv := h e he
  rw [val_wt] at hv
  exact congr_term _ _ _ _ (by omega)
theorem clear_nonzero (h : Reduced P Q R) (hc : WeightCap values 9 F)
    (hn : ¬row P Q R ∣ F) : clearRow P Q R F ≠ 0 := by
  intro he
  have hd := congr_row P Q R hc
  rw [he,map_zero,sub_zero] at hd
  have hp := row_prime h
  rcases hp.dvd_or_dvd hd with hq|hf
  · exact row_not_dvd h (up_ne h.lq) (up_values Q) (hp.dvd_of_dvd_pow hq)
  exact hn hf
theorem clear_zero (h : Marked u f s P Q R) (hz : z ∈ s) (hc : WeightCap values 9 F)
    (he : run f z F = 0) : eval (jet f z) (clearRow P Q R F) = 0 := by
  have hd := map_dvd (run f z) (congr_row P Q R hc)
  rw [run_row h hz,zero_dvd_iff,map_sub,map_mul,he,mul_zero,zero_sub,neg_eq_zero,run_embed] at hd
  exact hd
theorem impossible (h : Marked u f s P Q R) (hn : ¬row P Q R ∣ F)
    (hf : F ∈ box 131071 tally 9 (budget (weightedTotalDegree joint (row P Q R))))
    (hv : ∀ z ∈ s, run f z F = 0) : False := by
  have hs := (mem_restrictSupport_iff K).mp hf
  have hc : WeightCap values 9 F := by
    intro e he; rw [val_wt]; exact (hs he).2.1
  refine PairSeed.stop h.family h.large (clear_nonzero h.red hc hn) ?_
    (fun z hz => clear_zero h hz hc (hv z hz))
  unfold clearRow
  apply Limits.sum
  intro e he
  exact term_cost (cap_iff.mpr le_rfl) _ (hs he).2.1 (hs he).2.2 (joint_le h.red) (joint_pos h.red.lp Q R)
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
def side (i : Fin 2) (P Q : Form3) := if i = 0 then P else Q
def gap (i : Fin 2) (a : K) : Form3 := C a - MvPolynomial.X i.succ
def elim (i : Fin 2) (a b : K) (L G : Form3) :=
  gap i b * (pin i.succ b L * pin i.succ a G) -
  gap i a * (pin i.succ a L * pin i.succ b G)
theorem elim_top (i : Fin 2) (a b : K) (L : Form3) :
    elim i a b L L = C (b-a) * pin i.succ a L * pin i.succ b L := by
  rw [elim,gap,gap,map_sub];ring
theorem gap_deg (i : Fin 2) (a : K) (j : Fin 3) :
    degreeOf j (gap i a) ≤ if j = i.succ then 1 else 0 := by
  exact (degreeOf_sub_le ..).trans (max_le (by simp) (degreeOf_X ..).le)
theorem elim_horizontal (i : Fin 2) (a b : K) (L G : Form3) :
    degreeOf 0 (elim i a b L G) ≤ degreeOf 0 L + degreeOf 0 G := by
  have hv (x : K) : degreeOf 0 (gap i x) ≤ 0 := (gap_deg ..).trans (by fin_cases i <;> decide)
  have hx (x y : K) : degreeOf 0 (gap i x * (pin i.succ x L * pin i.succ y G)) ≤
      degreeOf 0 L + degreeOf 0 G := by
    apply (degreeOf_mul_le ..).trans
    simpa only [zero_add] using (Nat.add_le_add (hv x)
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (pin_mono i.succ x L 0) (pin_mono i.succ y G 0))))
  exact (degreeOf_sub_le ..).trans (max_le (hx b a) (hx a b))
theorem elim_own (i : Fin 2) (a b : K) (L G : Form3) :
    degreeOf i.succ (elim i a b L G) ≤ 1 := by
  have hx (x y : K) : degreeOf i.succ (gap i x * (pin i.succ x L * pin i.succ y G)) ≤ 1 := by
    apply (degreeOf_mul_le ..).trans
    have h := Nat.add_le_add (gap_deg i x i.succ)
      (degreeOf_mul_le i.succ (pin i.succ x L) (pin i.succ y G))
    simpa only [pin_constant,ite_true,add_zero] using h
  exact (degreeOf_sub_le ..).trans (max_le (hx b a) (hx a b))
theorem elim_thin (i : Fin 2) (a b : K) {L G : Form3} (hl : thin 8 L) (hg : thin 8 G) :
    thin 17 (elim i a b L G) := by
  have hx (x y : K) : thin 17 (gap i x * (pin i.succ x L * pin i.succ y G)) := by
    have hv : thin 1 (gap i x) :=
      ⟨(gap_deg ..).trans (by split <;> decide),(gap_deg ..).trans (by split <;> decide)⟩
    have hm : thin 8 (pin i.succ x L) :=
      ⟨(pin_mono ..).trans hl.1,(pin_mono ..).trans hl.2⟩
    have hn : thin 8 (pin i.succ y G) :=
      ⟨(pin_mono ..).trans hg.1,(pin_mono ..).trans hg.2⟩
    exact hv.mul (hm.mul hn)
  exact (hx b a).sub (hx a b)
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
def slope (i : Fin 2) (u : Words) (k : I) : Form2 :=
  if i = 0 then C (u 1 k) else C (σ (u 1 k))
theorem shift (i : Fin 2) (a : K) (k : I) (u : Words) (P Q R : Form3) :
    defect u (pin i.succ a P) (pin i.succ a Q) (pin i.succ a R) k +
      look (P1.node k) (gap i a) * look (P1.node k) (pin i.succ a (side i P Q)) * slope i u k =
    pin i a (defect u P Q R k) := by
  rw [gap,map_sub,look_C,look_X]
  simp only [defect,map_mul,map_add,map_sub,commute]
  fin_cases i <;> simp [feed,feed',slope,side] <;> ring
theorem elim_defect (i : Fin 2) (a b : K) (k : I) (u : Words) (L P Q R : Form3) :
    defect u (elim i a b L P) (elim i a b L Q) (elim i a b L R) k =
      look (P1.node k) (gap i b) * look (P1.node k) (pin i.succ b L) *
        defect u (pin i.succ a P) (pin i.succ a Q) (pin i.succ a R) k -
      look (P1.node k) (gap i a) * look (P1.node k) (pin i.succ a L) *
        defect u (pin i.succ b P) (pin i.succ b Q) (pin i.succ b R) k := by
  simp only [elim,defect,map_sub,map_mul]
  ring
theorem matchOn.eliminate (he : matchOn u f s P Q R) (i : Fin 2) (a b : K) :
    let E := elim i a b (side i P Q)
    matchOn u f s (E P) (E Q) (E R) := by
  intro E z hz k hk
  have hv (x : K) := shift i x k u P Q R
  simp only [he z hz k hk,map_zero] at hv
  dsimp only [E]
  rw [elim_defect,eq_neg_of_add_eq_zero_left (hv a),eq_neg_of_add_eq_zero_left (hv b)]
  ring
theorem matchOn.describe (h : Family u f s) (he : matchOn u f s P Q R)
    (hp : degreeOf 0 P ≤ 45475) (hq : degreeOf 0 Q ≤ 45475)
    (hr : degreeOf 0 R ≤ 176546) : describes f s P Q R := by
  intro z hz
  by_contra hn
  let r := value z P * f z + value z Q * primeMap f z - value z R
  have hn' : r ≠ 0 := sub_ne_zero.mpr hn
  have hd : r.natDegree ≤ 176546 := by
    have ha := (value_degree z P).trans hp
    have hb := (value_degree z Q).trans hq
    have hc := (value_degree z R).trans hr
    have hf := Soft.poly_bound h z hz
    have hg : (primeMap f z).natDegree ≤ 131071 := Polynomial.natDegree_map_le.trans hf
    exact (Polynomial.natDegree_sub_le ..).trans (max_le ((Polynomial.natDegree_add_le ..).trans
      (max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hf))
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hb hg)))) hc)
  have hx : (zeros u f z).card ≤ r.natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn' P1.node.injective.injOn
    intro k hk
    have ha := sub_eq_zero.mp (show Polynomial.eval (P1.node k) (f z) - (u 0 k + z * u 1 k) = 0 from
      (mem_filter.mp hk).2)
    have hq' := congrArg (point z) (he z hz k hk)
    have hya : point z (feed u k) = u 0 k + z*u 1 k := by simp [point,feed]
    have hyb : point z (feed' u k) = (u 0 k + z*u 1 k)^p := by
      change _ = σ (u 0 k+z*u 1 k)
      simp [point,feed']
    rw [defect,map_sub,map_add,map_mul,map_mul,hya,hyb,map_zero] at hq'
    unfold r primeMap
    rw [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
      Soft.Twist.conjugate,ha,eval_value,eval_value,eval_value]
    exact hq'
  exact (by decide : ¬176547 ≤ 176546) ((h.mass z hz).trans (hx.trans hd))
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
theorem Marked.balance (h : Marked u f s P Q R) {L M N : Form3}
    (hl : thin 17 L) (hm : thin 17 M) (hn : thin 17 N)
    (he : describes f s L M N) :
    L * Q = P * M ∧ N * Q = R * M ∧ N * P = R * L := by
  have ha : thin 25 (L*Q - P*M) :=
    (hl.mul h.red.sb).sub (h.red.sa.mul hm)
  have hr : thin 25 (N*Q - R*M) :=
    (hn.mul h.red.sb).sub (h.red.sr.mul hm)
  have hv (z : K) (hz : z ∈ s) :
      value z (L*Q - P*M) * f z = value z (N*Q - R*M) := by
    rw [map_sub,map_sub,map_mul,map_mul,map_mul,map_mul,←h.law z hz,←he z hz]
    ring
  obtain ⟨h₁,h₂⟩ := low_collapse h.family h.large ha hr hv
  have hp := sub_eq_zero.mp h₁
  have hq := sub_eq_zero.mp h₂
  refine ⟨hp,hq,mul_right_cancel₀ h.red.lq ?_⟩
  rw [mul_right_comm N P Q,hq,mul_assoc R, mul_assoc R L, hp, mul_comm M P]
theorem Marked.in_width (h : Marked u f s P Q R) (i : Fin 2) (a b : K)
    (he : widthPair P Q ≤ 22737) :
    let E := elim i a b (side i P Q)
    E P * Q = P * E Q ∧ E R * Q = R * E Q ∧ E R * P = R * E P := by
  let L := side i P Q
  have hl : thin 8 L := by unfold L side;split;exact h.red.sa;exact h.red.sb
  have hd : degreeOf 0 L ≤ widthPair P Q := by
    unfold L side widthPair
    split
    · exact le_max_left ..
    exact le_max_right ..
  apply h.balance (elim_thin i a b hl h.red.sa) (elim_thin i a b hl h.red.sb)
    (elim_thin i a b hl h.red.sr)
  apply (h.marked.eliminate i a b).describe h.family
  · exact (elim_horizontal ..).trans ((Nat.add_le_add (hd.trans he)
      ((le_max_left ..).trans he)).trans (by decide))
  · exact (elim_horizontal ..).trans ((Nat.add_le_add (hd.trans he)
      ((le_max_right ..).trans he)).trans (by decide))
  exact (elim_horizontal ..).trans ((Nat.add_le_add (hd.trans he)
    (h.height.trans (Nat.add_le_add_left he 131071))).trans (by decide))
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
theorem ratios (h : Marked u f s P Q R) (i : Fin 2) (a b : K)
    (he : widthPair P Q ≤ 22737) :
    let L := side i P Q
    let E := elim i a b L
    E L * P = L * E P ∧ E L * Q = L * E Q ∧ E L * R = L * E R := by
  have hv := h.in_width i a b he
  dsimp only
  dsimp only at hv
  unfold side at hv ⊢
  split_ifs at hv ⊢ with hi
  · refine ⟨mul_comm ..,hv.1,?_⟩
    rw [mul_comm,←hv.2.2,mul_comm]
  · refine ⟨?_,mul_comm ..,?_⟩
    · rw [mul_comm,←hv.1,mul_comm]
    rw [mul_comm,←hv.2.1,mul_comm]
theorem top_const (i : Fin 2) (a b : K) (L : Form3) :
    degreeOf i.succ (elim i a b L L) = 0 := by
  rw [elim_top]
  apply Nat.eq_zero_of_le_zero
  exact (degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_C_mul_le ..) le_rfl).trans
    (by rw [pin_constant,pin_constant]))
theorem price_one (i : Fin 2) (a b : K) (L G : Form3)
    (hn : elim i a b L L ≠ 0) (hl : degreeOf i.succ L = 0)
    (he : elim i a b L L * G = L * elim i a b L G) :
    degreeOf i.succ G ≤ 1 := by
  by_cases hg : G = 0
  · simp [hg]
  have ht := degreeOf_mul_le i.succ L (elim i a b L G)
  rw [←he,degreeOf_mul_eq hn hg,hl,zero_add,top_const,zero_add] at ht
  exact ht.trans (elim_own ..)
theorem Marked.affine (h : Marked u f s P Q R) (he : widthPair P Q ≤ 22737) (i : Fin 2) :
    degreeOf i.succ (side i P Q) = 0 ∧ degreeOf i.succ P ≤ 1 ∧ degreeOf i.succ Q ≤ 1 ∧
    degreeOf i.succ R ≤ 1 := by
  let L := side i P Q
  have hl : thin 8 L ∧ L ≠ 0 := by
    unfold L side
    split
    · exact ⟨h.red.sa,h.red.lp⟩
    exact ⟨h.red.sb,h.red.lq⟩
  obtain ⟨a,b,hab,ha,hb⟩ := pick i hl.2 hl.1 s h.large
  let E := elim i a b L
  have hn : E L ≠ 0 := by
    unfold E
    rw [elim_top]
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero_iff C (MvPolynomial.C_injective (Fin 3) K)).mpr
      (sub_ne_zero.mpr hab.symm)) ha) hb
  have hv := ratios h i a b he
  dsimp only at hv
  have hd : L ∣ E L :=
    h.red.prim.cancel hl.2 ⟨_,hv.1⟩ ⟨_,hv.2.1⟩ ⟨_,hv.2.2⟩
  obtain ⟨D,hD⟩ := hd
  have hdn : D ≠ 0 := right_ne_zero_of_mul (hD ▸ hn : L*D ≠ 0)
  have hz : degreeOf i.succ L = 0 :=
    Nat.eq_zero_of_le_zero ((deg_le hdn hD i.succ).trans_eq (top_const ..))
  exact ⟨hz,price_one i a b L P hn hz hv.1,price_one i a b L Q hn hz hv.2.1,
    price_one i a b L R hn hz hv.2.2⟩
end Koala73.Slices.Twin
end
end
end GroupLegacyPart127

section GroupLegacyPart128
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
theorem run_term (a : K) (e : Powers) (hf : (f z).natDegree ≤ 131071) :
    (run f z (monomial e a)).natDegree ≤ e 0 + 131071*(e 3+e 4) := by
  have hg : (primeMap f z).natDegree ≤ 131071 := Polynomial.natDegree_map_le.trans hf
  rw [term]
  simp only [run,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X']
  refine (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
  change ((Polynomial.X:Polynomial K)^e 0).natDegree +
    (Polynomial.C z^e 1*(Polynomial.C (σ z)^e 2*(f z^e 3*primeMap f z^e 4))).natDegree ≤ _
  rw [Polynomial.natDegree_X_pow]
  refine Nat.add_le_add_left ?_ _
  rw [←map_pow,←map_pow]
  refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_C_mul_le ..).trans
    (Polynomial.natDegree_mul_le.trans ?_))
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow,mul_comm 131071,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hf) (Nat.mul_le_mul_left _ hg)
theorem run_degree (hf : (f z).natDegree ≤ 131071) (hs : F ∈ Source r) :
    (run f z F).natDegree < tally := by
  rw [F.as_sum,map_sum]
  apply lt_of_le_of_lt _ (show tally-1 < tally by decide +kernel)
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  exact (run_term _ _ hf).trans (Nat.le_sub_one_of_lt (((mem_restrictSupport_iff K).mp hs he).1))
theorem run_zero (h : Marked u f s P Q R) (hf : F ∈ Source r)
    (hm : repeats u (row P Q R) F) (z : K) (hz : z ∈ s) : run f z F = 0 := by
  apply zero_by_contacts (m:=7) P1.node (zeros u f z)
  · intro i hi;exact repeated hi (run_row h hz) hm
  · exact (run_degree (Soft.poly_bound h.family z hz) hf).trans_le
      (Nat.mul_le_mul_left 7 (h.family.mass z hz))
theorem fine_width (h : Marked u f s P Q R) : widthPair P Q ≤ 21904 := by
  by_contra! hn
  obtain ⟨F,hf,hne,hm⟩ := interpolate u h.red hn
  exact impossible h hne hf (run_zero h hf hm)
theorem small_width (h : Marked u f s P Q R) : widthPair P Q ≤ 22737 :=
  (fine_width h).trans (by decide)
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
def funOf (P : Form3) : Decoders := fun z => value z P
theorem priced (s : Finset K) (P : Form3) (h : degreeOf 1 P + degreeOf 2 P ≤ a) :
    Cost s a (funOf P) := by
  apply Cost.of_coeff
  intro i
  let T := (layers P).coeff i
  have hd : T.totalDegree ≤ a := by
    apply Finset.sup_le
    intro e he
    have h₀ : e 0 ≤ degreeOf 1 P := (le_degreeOf_of_mem_support 0 he).trans
      (degreeOf_coeff_finSuccEquiv P 0 i)
    have h₁ : e 1 ≤ degreeOf 2 P := (le_degreeOf_of_mem_support 1 he).trans
      (degreeOf_coeff_finSuccEquiv P 1 i)
    change Finsupp.degree e ≤ _
    rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
    simpa [Fin.sum_univ_succ] using (Nat.add_le_add h₀ h₁).trans h
  let j : Fin 2 → Fin 6 := ![0,1]
  refine ⟨rename j T,(totalDegree_rename_le ..).trans hd,?_⟩
  intro z hz
  have he : orbit z ∘ j = ![z,σ z] := by
    funext k
    fin_cases k
    · exact first z
    · exact second z
  change _ = (value z P).coeff i
  rw [eval_rename,he,value_apply,Polynomial.coeff_map]
  rfl
theorem affine (h : Marked u f s P Q R) : degreeOf 1 P = 0 ∧ degreeOf 2 P ≤ 1 ∧
    degreeOf 1 Q ≤ 1 ∧ degreeOf 2 Q = 0 ∧ degreeOf 1 R ≤ 1 ∧ degreeOf 2 R ≤ 1 := by
  have ha := h.affine (Cut.small_width h) 0
  have hb := h.affine (Cut.small_width h) 1
  exact ⟨ha.1,hb.2.1,ha.2.2.1,hb.1,ha.2.2.2,hb.2.2.2⟩
theorem norm_bound (h : Marked u f s P Q R) :
    (s.filter (fun z => det (funOf P) (funOf Q) z ≠ 0)).card ≤ level := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := affine h
  exact det_bound h.family (priced s _ (by omega)) (priced s _ (by omega))
    (priced s R (by omega)) h.law
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
def regular (P : Form3) (z : K) := value z P ≠ 0 ∧ (value z P).natDegree = degreeOf 0 P
def drops (s : Finset K) (P : Form3) := s.filter fun z => ¬regular P z
theorem drops_bound (h : thin 1 P) (hn : P ≠ 0) (s : Finset K) :
    (drops s P).card ≤ 1+p*1 := by
  let j := degreeOf 0 P
  let r := (layers P).coeff j
  have h₀ : degreeOf 0 r ≤ 1 := (degreeOf_coeff_finSuccEquiv P 0 j).trans h.1
  have h₁ : degreeOf 1 r ≤ 1 := (degreeOf_coeff_finSuccEquiv P 1 j).trans h.2
  have hr : r ≠ 0 := by
    have hl : layers P ≠ 0 := (map_ne_zero_iff _ layers.injective).mpr hn
    unfold r j
    rw [←natDegree_finSuccEquiv]
    exact Polynomial.leadingCoeff_ne_zero.mpr hl
  have he : encode r ≠ 0 := fun h => hr (encode_zero r (h₀.trans_lt (by decide)) h)
  refine le_trans ?_ ((encode_degree r).trans (Nat.add_le_add h₀ (Nat.mul_le_mul_left _ h₁)))
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
  intro z hz
  change ((Polynomial.evalRingHom z).comp encode) r = 0
  rw [point_eq]
  by_contra hne
  have hc : (value z P).coeff j ≠ 0 := by rw [value_apply,Polynomial.coeff_map];exact hne
  exact (mem_filter.mp hz).2 ⟨fun h => hc (by rw [h,Polynomial.coeff_zero]),
    le_antisymm (value_degree z P) (le_of_not_gt fun h => hc
      (Polynomial.coeff_eq_zero_of_natDegree_lt h))⟩
structure Clean (P Q : Form3) (z : K) : Prop where
  left : regular P z
  right : regular Q z
  same : cycleProd (value z P) 6 = cycleProd (-value z Q) 6
theorem Clean.equal (h : Clean P Q z) : degreeOf 0 P = degreeOf 0 Q := by
  have hl := (cycle_height h.left.1 6).2
  have hr := (cycle_height (neg_ne_zero.mpr h.right.1) 6).2
  rw [h.same,h.left.2] at hl
  rw [Polynomial.natDegree_neg,h.right.2] at hr
  omega
theorem clean (h : Marked u f s P Q R) :
    ∃ t ⊆ s, 117915795889157236 ≤ t.card ∧ ∀ z ∈ t, Clean P Q z := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := affine h
  let A := s.filter (fun z => det (funOf P) (funOf Q) z ≠ 0)
  let D := (A ∪ drops s P) ∪ drops s Q
  have ha : A.card ≤ level := norm_bound h
  have hb := drops_bound ⟨h₁.le.trans (by decide),h₂⟩ h.red.lp s
  have hc := drops_bound ⟨h₃,h₄.le.trans (by decide)⟩ h.red.lq s
  have hd : D.card ≤ level+(1+p*1)+(1+p*1) :=
    (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add ha hb)) hc)
  refine ⟨s \ D,sdiff_subset,?_,?_⟩
  · refine le_trans ?_ (le_card_sdiff _ _)
    exact (show 117915795889157236 ≤ 133021931750570104 - (level+(1+p*1)+(1+p*1))
      by decide +kernel).trans ((Nat.sub_le_sub_right h.large _).trans (Nat.sub_le_sub_left hd _))
  intro z hz
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hz
  unfold D at hn
  simp only [mem_union,A,drops,mem_filter,hs,true_and,not_or,not_not] at hn
  exact ⟨hn.1.2,hn.2,sub_eq_zero.mp hn.1.1⟩
theorem equal_degree (h : Marked u f s P Q R) : degreeOf 0 P = degreeOf 0 Q := by
  obtain ⟨t,_,ht,hc⟩ := clean h
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide) ht)
  exact (hc z hz).equal
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
theorem pin_fixed (h : degreeOf 1 P = 0) (c : K) : pin 1 c P = P := by
  rw [P.as_sum,map_sum]
  refine sum_congr rfl ?_
  intro e he
  have h₁ : e 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support _ he).trans_eq h)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ,h₁]
def num (f : Decoders) (Q R : Form3) (z c : K) :=
  value z (pin 1 c R) - value z (pin 1 c Q)*primeMap f z
theorem width_eq (h : Marked u f s P Q R) : widthPair P Q = degreeOf 0 P := by
  rw [widthPair,←equal_degree h,max_self]
theorem num_degree (h : Marked u f s P Q R) (hz : z ∈ s) (c : K) :
    (num f Q R z c).natDegree ≤ 131071+degreeOf 0 P := by
  have hd := h.height
  rw [width_eq h] at hd
  have hg : (primeMap f z).natDegree ≤ 131071 := Polynomial.natDegree_map_le.trans
    (Soft.poly_bound h.family z hz)
  refine (Polynomial.natDegree_sub_le ..).trans (max_le
    ((value_degree _ _).trans ((pin_mono _ _ _ _).trans hd))
    (Polynomial.natDegree_mul_le.trans ?_))
  rw [add_comm 131071,equal_degree h]
  exact Nat.add_le_add ((value_degree _ _).trans (pin_mono _ _ _ _)) hg
theorem num_hit (h : Marked u f s P Q R) (hz : z ∈ s)
    (hi : i ∈ zeros u f z) (c : K) :
    Polynomial.eval (P1.node i) (num f Q R z c) =
      Polynomial.eval (P1.node i) (value z P) * (u 0 i + c*u 1 i) := by
  have he := congrArg (point z) (congrArg (pin 0 c) (h.marked z hz i hi))
  have hx : point z (pin 0 c (feed u i)) = u 0 i + c*u 1 i := by simp [point,feed]
  have hy : point z (pin 0 c (feed' u i)) = (u 0 i + z*u 1 i)^p := by
    change _ = σ (u 0 i+z*u 1 i)
    simp [point,feed']
  have hf : Polynomial.eval (P1.node i) (f z) = u 0 i + z*u 1 i :=
    sub_eq_zero.mp (mem_filter.mp hi).2
  simp only [defect,map_sub,map_add,map_mul,map_zero,hx,hy,←commute] at he
  rw [show (0:Fin 2).succ = 1 from rfl,pin_fixed (affine h).1] at he
  rw [num,Polynomial.eval_sub,Polynomial.eval_mul,eval_value,eval_value,eval_value,
    primeMap,Soft.Twist.conjugate,hf]
  exact sub_eq_iff_eq_add.mpr (sub_eq_zero.mp he).symm
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
open FrobeniusLocator
structure Lift (u : Words) (f : Decoders) (z : K) (L : Polynomial K) where
  U : Polynomial K
  V : Polynomial K
  left : U.natDegree ≤ 131071 + L.natDegree
  right : V.natDegree ≤ 131071 + L.natDegree
  x : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) U = Polynomial.eval (P1.node i) L * u 0 i
  y : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) V = Polynomial.eval (P1.node i) L * u 1 i
def lift (h : Marked u f s P Q R) (hz : z ∈ s) (hp : regular P z) :
    Lift u f z (value z P) where
  U := num f Q R z 0
  V := num f Q R z 1 - num f Q R z 0
  left := (num_degree h hz _).trans_eq (by rw [hp.2])
  right := (Polynomial.natDegree_sub_le ..).trans
    ((max_le (num_degree h hz 1) (num_degree h hz 0)).trans_eq (by rw [hp.2]))
  x i hi := by rw [num_hit h hz hi,zero_mul,add_zero]
  y i hi := by
    rw [Polynomial.eval_sub,num_hit h hz hi,num_hit h hz hi,one_mul,zero_mul,add_zero,
      mul_add,add_sub_cancel_left]
variable {L U V : Polynomial K}
theorem small_quot (hl : L ≠ 0) (hd : (L*U).natDegree ≤ 131071 + L.natDegree) :
    U.natDegree ≤ 131071 := by
  by_cases hu : U = 0
  · simp [hu]
  rw [Polynomial.natDegree_mul hl hu] at hd
  omega
theorem extend_quot (hl : L ≠ 0) (hd : U.natDegree ≤ 131071 + L.natDegree)
    (hc : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) L ≠ 0)
    (w : I → K)
    (he : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) U = Polynomial.eval (P1.node i) L * w i)
    (hv : L ∣ U) : ExtendsOn P1.node w P1.k (zeros u f z) := by
  obtain ⟨g,rfl⟩ := hv
  refine ⟨g,(Polynomial.natDegree_le_iff_degree_le.mp (small_quot hl hd)).trans_lt
    (WithBot.coe_lt_coe.mpr (by decide)),?_⟩
  intro i hi
  apply mul_left_cancel₀ (hc i hi)
  rw [←Polynomial.eval_mul,he i hi]
theorem Lift.bad (W : Lift u f z L) (h : Family u f s) (hz : z ∈ s)
    (hl : L ≠ 0) (hc : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) L ≠ 0)
    (ha : L ∣ W.U) (hb : L ∣ W.V) : False :=
  h.bad z hz ⟨extend_quot hl W.left hc _ W.x ha,extend_quot hl W.right hc _ W.y hb⟩
theorem positive (h : Marked u f s P Q R) : 1 ≤ degreeOf 0 P := by
  obtain ⟨t,hs,ht,hc⟩ := clean h
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide) ht)
  have hl := (hc z hz).left
  by_contra! hn
  have he : (value z P).natDegree = 0 := hl.2.trans (by omega)
  obtain ⟨a,ha⟩ := Polynomial.natDegree_eq_zero.mp he
  have hh : a ≠ 0 := fun h' => hl.1 (by rw [←ha,h',map_zero])
  have hn' : IsUnit (value z P) := ha ▸ (isUnit_iff_ne_zero.mpr hh).map Polynomial.C
  exact (lift h (hs hz) hl).bad h.family (hs hz) hl.1
    (fun i _ => by rw [←ha,Polynomial.eval_C];exact hh) hn'.dvd hn'.dvd
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
def collapse : (MvPolynomial (Fin 2) E) →+* Polynomial E :=
  eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X^p]
def diagonal (z : E) : (MvPolynomial (Fin 2) E) →+* E := eval ![z, z^p]
theorem diagonal_eq (z : E) :
    (Polynomial.evalRingHom z).comp collapse = diagonal z := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [collapse,diagonal]
  · intro i
    fin_cases i <;> simp [collapse,diagonal]
def scaleIdx (m : Fin 2 →₀ ℕ) := m 0 + p*m 1
theorem collapse_term (m : Fin 2 →₀ ℕ) (a : E) :
    collapse (monomial m a) = Polynomial.C a * Polynomial.X^scaleIdx m := by
  unfold collapse
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ,scaleIdx,pow_add,pow_mul]
theorem collapse_sum (r : (MvPolynomial (Fin 2) E)) :
    collapse r = ∑ m ∈ r.support, Polynomial.C (r.coeff m) * Polynomial.X^scaleIdx m := by
  conv_lhs => rw [r.as_sum,map_sum]
  exact sum_congr rfl (fun m _ => collapse_term m _)
variable [Nontrivial E]
theorem collapse_degree (r : (MvPolynomial (Fin 2) E)) :
    (collapse r).natDegree ≤ degreeOf 0 r + p*degreeOf 1 r := by
  rw [collapse_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  refine (Polynomial.natDegree_C_mul_le ..).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.add_le_add (degreeOf_le_iff.mp le_rfl _ hm)
    (Nat.mul_le_mul_left _ (degreeOf_le_iff.mp le_rfl _ hm))
theorem scaleIdx_inj (m n : Fin 2 →₀ ℕ) (hm : m 0 < p) (hn : n 0 < p)
    (he : scaleIdx m = scaleIdx n) : m = n := by
  unfold scaleIdx p at *
  ext i; fin_cases i
  · change m 0 = n 0;omega
  · change m 1 = n 1;omega
theorem collapse_zero (r : (MvPolynomial (Fin 2) E)) (hr : degreeOf 0 r < p) (he : collapse r = 0) :
    r = 0 := by
  apply MvPolynomial.ext
  intro m
  change r.coeff m = 0
  by_contra hn
  have hm := mem_support_iff.mpr hn
  have hx := congrArg (fun q : Polynomial E => q.coeff (scaleIdx m)) he
  rw [collapse_sum] at hx
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hx
  rw [sum_eq_single_of_mem m hm] at hx
  · simp [Polynomial.coeff_C_mul] at hx; exact hn hx
  intro n hne hnm
  have he' : scaleIdx m ≠ scaleIdx n := by
    intro eq
    exact hnm (scaleIdx_inj m n ((degreeOf_le_iff.mp le_rfl _ hm).trans_lt hr)
      ((degreeOf_le_iff.mp le_rfl _ hne).trans_lt hr) eq).symm
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right he',mul_zero]
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
def coef (φ : Form3 →+* E) : K →+* E := φ.comp C
def read (φ : Form3 →+* E) : Polynomial K →+* E :=
  Polynomial.eval₂RingHom (coef φ) (φ (MvPolynomial.X 0))
def freeze (φ : Form3 →+* E) : Form3 →+* MvPolynomial (Fin 2) E :=
  eval₂Hom (C.comp (coef φ)) ![C (φ (MvPolynomial.X 0)),MvPolynomial.X 0,MvPolynomial.X 1]
def thaw (φ : Form3 →+* E) : MvPolynomial (Fin 2) E →+* E :=
  eval ![φ (MvPolynomial.X 1), φ (MvPolynomial.X 2)]
theorem thaw_freeze (φ : Form3 →+* E) (P : Form3) : thaw φ (freeze φ P) = φ P := by
  suffices (thaw φ).comp (freeze φ) = φ from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c; simp [thaw,freeze,coef]
  · intro i; fin_cases i <;> simp [thaw,freeze]
theorem realize (φ : Form3 →+* E) (z : K) (P : Form3) :
    diagonal (coef φ z) (freeze φ P) = read φ (value z P) := by
  suffices (diagonal (coef φ z)).comp (freeze φ) = (read φ).comp (value z)
      from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro c; simp [diagonal,freeze,value_C,read]
  · intro j
    induction j using Fin.cases with
    | zero =>
      rw [RingHom.comp_apply,RingHom.comp_apply,value_apply,layers,finSuccEquiv_X_zero,
        Polynomial.map_X]
      simp [read,diagonal,freeze]
    | succ j =>
      rw [RingHom.comp_apply,RingHom.comp_apply,value_X]
      fin_cases j <;> simp [diagonal,freeze,read,coord,σ,frobenius_def]
      rw [←map_pow Polynomial.C,Polynomial.eval₂_C,map_pow]
theorem freeze_const (φ : Form3 →+* E) (P : Form3) (h₁ : degreeOf 1 P = 0)
    (h₂ : degreeOf 2 P = 0) : freeze φ P = C (φ P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro e he
  have hl (i : Fin 3) (hh : degreeOf i P = 0) :
      e i = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support i he).trans_eq hh)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ,freeze,coef,hl 1 h₁,hl 2 h₂]
theorem freeze_degree [Nontrivial E] (φ : Form3 →+* E) (P : Form3) (i : Fin 2) :
    degreeOf i (freeze φ P) ≤ degreeOf i.succ P := by
  conv_lhs => rw [P.as_sum,map_sum]
  apply (degreeOf_sum_le ..).trans
  refine Finset.sup_le ?_
  intro e he
  rw [freeze,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp only [RingHom.comp_apply,Fin.prod_univ_succ,Finset.prod_empty,
    Finset.univ_eq_empty,Fin.isValue,mul_one]
  have hl := le_degreeOf_of_mem_support i.succ he
  refine (degreeOf_C_mul_le ..).trans ((degreeOf_mul_le ..).trans
    ((Nat.add_le_add (degreeOf_pow_le ..) ((degreeOf_mul_le ..).trans
      (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)))).trans ?_))
  fin_cases i <;> simpa [degreeOf_X] using hl
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem fixed_zero {D : Form3} (φ : Form3 →+* E) (h : Marked u f s P Q R)
    (hd : D ∣ P) (hd' : D ∣ Q) (hz : φ D = 0) :
    freeze φ P = 0 ∧ freeze φ Q = 0 := by
  have ha : degreeOf 1 D = 0 := by
    obtain ⟨L,he⟩ := hd
    have hx := (affine h).1
    rw [he,degreeOf_mul_eq (left_ne_zero_of_mul (he ▸ h.red.lp : D * L ≠ 0))
      (right_ne_zero_of_mul (he ▸ h.red.lp : D * L ≠ 0))] at hx
    omega
  have hb : degreeOf 2 D = 0 := by
    obtain ⟨L,he⟩ := hd'
    have hx := (affine h).2.2.2.1
    rw [he,degreeOf_mul_eq (left_ne_zero_of_mul (he ▸ h.red.lq : D * L ≠ 0))
      (right_ne_zero_of_mul (he ▸ h.red.lq : D * L ≠ 0))] at hx
    omega
  have hh := freeze_const φ D ha hb
  rw [hz,map_zero] at hh
  exact ⟨zero_dvd_iff.mp (hh ▸ map_dvd (freeze φ) hd : 0 ∣ freeze φ P),
    zero_dvd_iff.mp (hh ▸ map_dvd (freeze φ) hd' : 0 ∣ freeze φ Q)⟩
theorem forces [IsDomain E] (φ : Form3 →+* E) (h : Marked u f s P Q R)
    (hp : freeze φ P = 0) (hq : freeze φ Q = 0) : φ R = 0 := by
  have he (z : K) (hz : z ∈ s) : diagonal (coef φ z) (freeze φ R) = 0 := by
    have ha := (realize φ z P).symm
    have hb := (realize φ z Q).symm
    rw [hp,map_zero] at ha
    rw [hq,map_zero] at hb
    rw [realize,←h.law z hz,map_add,map_mul,map_mul,ha,hb,zero_mul,zero_mul,add_zero]
  have hl := (freeze_degree φ R 0).trans (affine h).2.2.2.2.1
  have hr := (freeze_degree φ R 1).trans (affine h).2.2.2.2.2
  rw [←thaw_freeze φ R]
  have hv : collapse (freeze φ R) = 0 := by
    by_contra hn
    have hc := Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
      ((coef φ).injective.injOn (s:=(s : Set K))) (fun z hz => by
        change ((Polynomial.evalRingHom (coef φ z)).comp collapse) _ = 0
        rw [diagonal_eq,he z hz])
    have hn' := h.large.trans (hc.trans
      ((collapse_degree _).trans (Nat.add_le_add hl (Nat.mul_le_mul_left p hr))))
    exact (show ¬133021931750570104 ≤ 1 + p*1 by decide) hn'
  rw [collapse_zero _ (hl.trans_lt (by decide)) hv,map_zero]
theorem coprime (h : Marked u f s P Q R) : IsRelPrime P Q := by
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors h.red.lp).mpr
  intro D hd hd' hp
  let J := Ideal.span ({D} : Set Form3)
  haveI : J.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let φ := Ideal.Quotient.mk J
  have hz : φ D = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (by simp))
  obtain ⟨hp',hq'⟩ := fixed_zero φ h hd hd' hz
  have hr : D ∣ R := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (forces φ h hp' hq'))
  exact hp.not_isUnit (h.red.prim D hd hd' hr)
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem matrix_ne [IsDomain E] {ι M N : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [AddCommGroup N] [Module E M] [Module E N]
    (v : Module.Basis ι E M) (w : Module.Basis ι E N) (g : M →ₗ[E] N)
    (hi : Function.Injective g) : (LinearMap.toMatrix v w g).det ≠ 0 := by
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_col
  apply Matrix.mulVec_injective_iff.mp
  intro x y he
  obtain ⟨x,rfl⟩ := v.equivFun.surjective x
  obtain ⟨y,rfl⟩ := v.equivFun.surjective y
  rw [Module.Basis.equivFun_apply,Module.Basis.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr] at he
  exact congrArg v.equivFun (hi (w.equivFun.injective he))
theorem resultant_ne [IsDomain E] [DecompositionMonoid (Polynomial E)] {F G : Polynomial E}
    (hp : IsRelPrime F G) (hf : F ≠ 0) :
    F.resultant G F.natDegree G.natDegree ≠ 0 := by
  rw [Polynomial.resultant, ← Polynomial.toMatrix_sylvesterMap' F G le_rfl le_rfl]
  apply matrix_ne
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨U,V⟩ he
  have h₀ : F * (V : Polynomial E) + G * (U : Polynomial E) = 0 :=
    congrArg Subtype.val he
  have he' : G * (U : Polynomial E) = -(F * (V : Polynomial E)) :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h₀)
  have hd : F ∣ (U : Polynomial E) := hp.dvd_of_dvd_mul_left
    (he'.symm ▸ dvd_neg.mpr (dvd_mul_right _ _))
  have hu : (U : Polynomial E) = 0 := by
    by_contra hne
    have hl := Polynomial.degree_le_of_dvd hd hne
    rw [Polynomial.degree_eq_natDegree hf] at hl
    exact (not_lt.mpr hl) (Polynomial.mem_degreeLT.mp U.property)
  rw [hu,mul_zero,add_zero] at h₀
  exact Prod.ext (Subtype.ext hu) (Subtype.ext ((mul_eq_zero.mp h₀).resolve_left hf))
def deltaSeed (P Q : Form3) : Form2 :=
  (layers P).resultant (layers Q) (layers P).natDegree (layers Q).natDegree
theorem deltaSeed_ne (h : Marked u f s P Q R) : deltaSeed P Q ≠ 0 := by
  apply resultant_ne
  · intro d hd hd'
    have hp : layers.symm d ∣ P := by simpa using map_dvd layers.symm hd
    have hq : layers.symm d ∣ Q := by simpa using map_dvd layers.symm hd'
    simpa using ((coprime h) hp hq).map layers
  · exact (map_ne_zero_iff layers layers.injective).mpr h.red.lp
end Koala73.Slices.Orbit
end
end
end GroupLegacyPart128

section GroupLegacyPart129
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem bound_result (j : Fin 2) (F G : Polynomial Form2) (m n B D : ℕ)
    (hf : ∀ i, degreeOf j (F.coeff i) ≤ B) (hg : ∀ i, degreeOf j (G.coeff i) ≤ D) :
    degreeOf j (F.resultant G m n) ≤ m * D + n * B := by
  let A := F.sylvester G m n
  have hl (i : Fin (m + n)) (l : Fin m) : degreeOf j (A i (l.castAdd n)) ≤ D := by
    simp only [A, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split
    · apply hg
    · simp
  have hr (i : Fin (m + n)) (l : Fin n) : degreeOf j (A i (l.natAdd m)) ≤ B := by
    simp only [A, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split
    · apply hf
    · simp
  change degreeOf j A.det ≤ _
  rw [Matrix.det_apply]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro π _
  have hp : degreeOf j (∏ i, A (π i) i) ≤ m * D + n * B := by
    apply (degreeOf_prod_le j Finset.univ _).trans
    rw [Fin.sum_univ_add]
    have h₁ : ∑ l : Fin m, degreeOf j (A (π (l.castAdd n)) (l.castAdd n)) ≤ ∑ _l : Fin m, D :=
      Finset.sum_le_sum fun l _ => hl _ l
    have h₂ : ∑ l : Fin n, degreeOf j (A (π (l.natAdd m)) (l.natAdd m)) ≤ ∑ _l : Fin n, B :=
      Finset.sum_le_sum fun l _ => hr _ l
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      using Nat.add_le_add h₁ h₂
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hh | hh <;>
    simpa [hh, degreeOf_neg] using hp
theorem delta_cap (h : Marked u f s P Q R) :
    degreeOf 0 (deltaSeed P Q) ≤ 22737 ∧ degreeOf 1 (deltaSeed P Q) ≤ 22737 := by
  obtain ⟨ha,hb,hc,hd,_⟩ := affine h
  have hw := Cut.small_width h
  unfold widthPair at hw
  constructor
  · refine (bound_result _ _ _ _ _ 0 1
      (fun i => (degreeOf_coeff_finSuccEquiv P 0 i).trans ha.le)
      (fun i => (degreeOf_coeff_finSuccEquiv Q 0 i).trans hc)).trans ?_
    rw [mul_zero,add_zero,mul_one,natDegree_finSuccEquiv]
    exact (le_max_left ..).trans hw
  · refine (bound_result _ _ _ _ _ 1 0
      (fun i => (degreeOf_coeff_finSuccEquiv P 1 i).trans hb)
      (fun i => (degreeOf_coeff_finSuccEquiv Q 1 i).trans hd.le)).trans ?_
    rw [mul_zero,zero_add,mul_one,natDegree_finSuccEquiv]
    exact (le_max_right ..).trans hw
theorem at_delta (hc : Clean P Q z) (hd : point z (deltaSeed P Q) ≠ 0) :
    IsCoprime (value z P) (value z Q) := by
  by_contra hn
  have hz := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hc.left.1,hn⟩
  rw [hc.left.2,hc.right.2,←natDegree_finSuccEquiv,←natDegree_finSuccEquiv,
    value_apply,value_apply,Polynomial.resultant_map_map] at hz
  exact hd hz
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
structure Clear (P Q : Form3) (z : K)  : Prop extends Clean P Q z where
  rel : IsCoprime (value z P) (value z Q)
theorem cycle_ne {L : Polynomial K} (h : Polynomial.eval (P1.node i) L ≠ 0) (n : ℕ) :
    Polynomial.eval (P1.node i) (cycleProd L n) ≠ 0 := by
  induction n with
  | zero => rw [cycleProd,Polynomial.eval_one];exact one_ne_zero
  | succ n ih =>
    rw [cycleProd,Polynomial.eval_mul]
    apply mul_ne_zero h
    change Polynomial.eval (P1.node i) ((cycleProd L n).map σ) ≠ 0
    rw [Soft.Twist.conjugate]
    exact pow_ne_zero _ ih
theorem Clear.nonvanishing (h : Clear P Q z) (i : I) :
    Polynomial.eval (P1.node i) (value z P) ≠ 0 ∧
    Polynomial.eval (P1.node i) (value z Q) ≠ 0 := by
  have he : Polynomial.eval (P1.node i) (cycleProd (value z P) 6) ≠ 0 := by
    by_contra hn
    have hp : Polynomial.eval (P1.node i) (value z P) = 0 := by
      by_contra hh
      exact cycle_ne hh 6 hn
    have hq : Polynomial.eval (P1.node i) (value z Q) = 0 := by
      by_contra hh
      rw [h.same] at hn
      exact cycle_ne (L := -value z Q) (by rw [Polynomial.eval_neg];exact neg_ne_zero.mpr hh) 6 hn
    obtain ⟨a,b,hb⟩ := h.rel
    have h₀ := congrArg (Polynomial.eval (P1.node i)) hb
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,hp,hq,mul_zero,mul_zero,
      add_zero,Polynomial.eval_one] at h₀
    exact zero_ne_one h₀
  constructor
  · rw [cycleProd,Polynomial.eval_mul] at he
    exact left_ne_zero_of_mul he
  rw [h.same,cycleProd,Polynomial.eval_mul,Polynomial.eval_neg] at he
  exact neg_ne_zero.mp (left_ne_zero_of_mul he)
theorem clear (h : Marked u f s P Q R) :
    ∃ t ⊆ s, 117867350016967378 ≤ t.card ∧ ∀ z ∈ t, Clear P Q z := by
  obtain ⟨t,hs,ht,hc⟩ := clean h
  let D := t.filter (fun z => point z (deltaSeed P Q) = 0)
  obtain ⟨ha,hb⟩ := delta_cap h
  have he : encode (deltaSeed P Q) ≠ 0 :=
    fun hn => deltaSeed_ne h (encode_zero _ (ha.trans_lt (by decide)) hn)
  have hd : D.card ≤ 22737+p*22737 := by
    refine le_trans ?_ ((encode_degree _).trans (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)))
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
    intro z hz
    change ((Polynomial.evalRingHom z).comp encode) (deltaSeed P Q) = 0
    rw [point_eq]
    exact (mem_filter.mp hz).2
  refine ⟨t \ D,Subset.trans sdiff_subset hs,le_trans ?_ (le_card_sdiff _ _),?_⟩
  · exact (show 117867350016967378 ≤ 117915795889157236 - (22737+p*22737)
      by decide +kernel).trans ((Nat.sub_le_sub_right ht _).trans (Nat.sub_le_sub_left hd _))
  intro z hz
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
  exact ⟨hc z hm,at_delta (hc z hm) (fun he => hn (mem_filter.mpr ⟨hm,he⟩))⟩
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Matrix
theorem product_limits {ι : Type} [Fintype ι] {q : ι → JetRing} {A C : ι → ℕ}
    (h : ∀ i, Limits (A i) (C i) (C i) (q i)) :
    Limits (∑ i, A i) (∑ i, C i) (∑ i, C i) (∏ i, q i) :=
  ⟨WeightCap.prod fun i _ => (h i).label,WeightCap.prod fun i _ => (h i).jets,
    WeightCap.prod fun i _ => (h i).index⟩
theorem det_cost {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι JetRing)
    {A C : ι → ℕ} (h : ∀ i j, Limits (A j) (C j) (C j) (M i j)) :
    Limits (∑ i, A i) (∑ i, C i) (∑ i, C i) M.det := by
  rw [det_apply']
  refine Limits.sum fun π _ => ?_
  have hp := product_limits (fun i => h (π i) i)
  rw [← map_intCast (MvPolynomial.C (σ := Axis) (R := Generic))]
  exact hp.scal _
theorem detect {M : Type} [AddCommGroup M] [Module Generic M]
    {ι : Type} [Fintype ι] [DecidableEq ι] (v : Module.Basis ι Generic M)
    (q : Matrix ι ι JetRing) (x : At) (L : M →ₗ[Generic] M)
    (he : ∀ i j, eval x (q i j) = v.repr (L (v j)) i) :
    eval x q.det ≠ 0 ↔ Function.Injective L := by
  have hd : (eval x).mapMatrix q = LinearMap.toMatrix v v L := by
    ext i j
    exact (he i j).trans (LinearMap.toMatrix_apply ..).symm
  rw [RingHom.map_det,hd]
  refine ⟨fun h => ?_,Orbit.matrix_ne _ _ _⟩
  have hi := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr h))
  intro y z hy
  apply v.equivFun.injective
  apply hi
  rw [Module.Basis.equivFun_apply,Module.Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr,
    LinearMap.toMatrix_mulVec_repr,hy]
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
def Fits (f : Decoders) (A B : ℕ) (u : K → Generic) :=
  ∃ q : JetRing, Limits A B B q ∧ ∀ z : K, eval (atJet f z) q = u z
theorem combine {ι : Type} [Fintype ι] (L : (ι → Generic) →ₗ[Generic] Generic)
    {u : K → ι → Generic} (h : ∀ i, Fits f a b (fun z => u z i)) :
    Fits f a b (fun z => L (u z)) := by
  choose q hc he using h
  obtain ⟨c,hc'⟩ := row_repr L
  refine ⟨∑ i, C (c i) * q i,Limits.sum fun i _ => (hc i).scal _,fun z => ?_⟩
  dsimp only
  rw [map_sum,hc']
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,eval_C,he]
theorem minor {M ι R : Type} [AddCommGroup M] [Module Generic M]
    [Fintype R] [Fintype ι] [DecidableEq ι] (v : Module.Basis ι Generic M)
    (A B : ι → ℕ) (L : K → M →ₗ[Generic] (R → Generic))
    (h : ∀ j i, Fits f (A j) (B j) (fun z => L z (v j) i))
    (w : K) (hi : Function.Injective (L w)) :
    ∃ q : JetRing, Limits (∑ i, A i) (∑ i, B i) (∑ i, B i) q ∧
      eval (atJet f w) q ≠ 0 ∧ ∀ z : K, eval (atJet f z) q ≠ 0 → Function.Injective (L z) := by
  obtain ⟨g,hg⟩ := (L w).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have ent (i j : ι) : Fits f (A j) (B j) (fun z => v.repr (g (L z (v j))) i) := by
    exact combine ((v.coord i).comp g) (u := fun z => L z (v j)) (h j)
  choose q hq hq' using ent
  let T : Matrix ι ι JetRing := Matrix.of q
  have ht (z : K) : eval (atJet f z) T.det ≠ 0 ↔ Function.Injective (g.comp (L z)) :=
    detect v T _ _ (fun i j => hq' i j z)
  refine ⟨T.det,det_cost T hq,(ht w).mpr ?_,fun z hz x y hxy => (ht z).mp hz (congrArg g hxy)⟩
  rw [hg]
  exact Function.injective_id
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Module
theorem column {M R : Type} [AddCommGroup M] [Module Generic M] [FiniteDimensional Generic M]
    [Fintype R] (L : K → (M × Generic) →ₗ[Generic] (R → Generic))
    (h : ∀ (x : M) i, Fits f 0 1 (fun z => L z (x,0) i))
    (hy : ∀ i, Fits f a b (fun z => L z (0,1) i))
    (w : K) (hi : Function.Injective (L w)) :
    ∃ q : JetRing, Limits a (b + finrank Generic M) (b + finrank Generic M) q ∧
      eval (atJet f w) q ≠ 0 ∧ ∀ z : K, eval (atJet f z) q ≠ 0 → Function.Injective (L z) := by
  let v := (finBasis Generic M).prod (Basis.singleton Unit Generic)
  let A : Fin (finrank Generic M) ⊕ Unit → ℕ := Sum.elim (fun _ => 0) (fun _ => a)
  let B : Fin (finrank Generic M) ⊕ Unit → ℕ := Sum.elim (fun _ => 1) (fun _ => b)
  have hx : ∀ j i, Fits f (A j) (B j) (fun z => L z (v j) i) := by
    rintro (j|⟨⟩) i
    · simpa [A,B,v,Basis.prod_apply] using h (finBasis Generic M j) i
    · simpa [A,B,v,Basis.prod_apply] using hy i
  have h₁ : ∑ i, A i = a := by simp [A,Fintype.sum_sum_type]
  have h₂ : ∑ i, B i = b + finrank Generic M := by simp [B,Fintype.sum_sum_type,add_comm]
  simpa only [h₁,h₂] using minor v A B L hx w hi
theorem Fits.constant (c : Generic) : Fits f a b (fun _ => c) :=
  ⟨C c,Limits.const _,fun _ => eval_C _⟩
theorem Fits.add {g h : K → Generic} (hg : Fits f a b g) (hh : Fits f a b h) :
    Fits f a b (fun z => g z + h z) := by
  obtain ⟨p,hp,he⟩ := hg
  obtain ⟨q,hq,he'⟩ := hh
  exact ⟨p+q,hp.add hq,fun z => by rw [map_add,he,he']⟩
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
theorem Fits.sum {ι : Type} {t : Finset ι} {g : ι → K → Generic}
    (h : ∀ i ∈ t, Fits f a b (g i)) : Fits f a b (fun z => ∑ i ∈ t, g i z) := by
  induction t using Finset.induction_on with
  | empty => simpa using (Fits.constant (f:=f) (a:=a) (b:=b) 0)
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))
theorem Fits.mul {g h : K → Generic} (hg : Fits f a b g) (hh : Fits f d e h) :
    Fits f (a+d) (b+e) (fun z => g z * h z) := by
  obtain ⟨p,hp,he⟩ := hg
  obtain ⟨q,hq,he'⟩ := hh
  exact ⟨p*q,hp.mul hq,fun z => by rw [map_mul,he,he']⟩
theorem Fits.scale {g : K → Generic} (hg : Fits f a b g) (c : Generic) :
    Fits f a b (fun z => g z * c) := hg.mul (Fits.constant (a:=0) (b:=0) c)
theorem coefficient (hp : degreeOf 1 P + degreeOf 2 P ≤ n) (i : ℕ) :
    Fits f 0 n (fun z => ((value z P).map baseK).coeff i) := by
  let T := (layers P).coeff i
  simp only [Polynomial.coeff_map,value_apply]
  conv => rhs; ext z; rw [show (layers P).coeff i = T from rfl,T.as_sum,map_sum,map_sum]
  apply Fits.sum
  intro w hw
  have h₀ : w 0 ≤ degreeOf 1 P := (le_degreeOf_of_mem_support 0 hw).trans
    (degreeOf_coeff_finSuccEquiv P 0 i)
  have h₁ : w 1 ≤ degreeOf 2 P := (le_degreeOf_of_mem_support 1 hw).trans
    (degreeOf_coeff_finSuccEquiv P 1 i)
  have hx : Limits 0 1 1 (MvPolynomial.X (some 0) : JetRing) :=
    (Limits.jet_var _).mono le_rfl le_rfl (by decide)
  have hy : Limits 0 1 1 (MvPolynomial.X (some 1) : JetRing) := Limits.jet_var (d:=1) 1
  refine ⟨C (baseK (T.coeff w)) * (MvPolynomial.X (some 0)^w 0 * MvPolynomial.X (some 1)^w 1),
    (((hx.pow _).mul (hy.pow _)).mono (by simp) (by omega) (by omega)).scal _,?_⟩
  intro z
  dsimp only
  rw [point,eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ,atJet,jet,baseK,Soft.Twist.σ,frobenius_def]
theorem priced_mul (hp : degreeOf 1 P + degreeOf 2 P ≤ n) (i : ℕ) (F : Polynomial Generic) :
    Fits f 0 n (fun z => (((value z P).map baseK) * F).coeff i) := by
  simp only [Polynomial.coeff_mul]
  apply Fits.sum
  intro j _
  exact (coefficient hp _).scale _
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
abbrev center := toGeneric Polynomial.X
def pointAt (i : I) := baseK (P1.node i)
theorem vanish {F L : Polynomial Generic} (hd : F.natDegree ≤ 131071)
    (hl : 131071 < L.natDegree + m + J.card) (hn : L.eval center ≠ 0)
    (hs : ∀ i ∈ J, L.eval (pointAt i) ≠ 0) (h : L ∣ F)
    (ht : ∀ j : Fin m, Polynomial.eval center (Polynomial.hasseDeriv j.val F) = 0)
    (hx : ∀ i ∈ J, F.eval (pointAt i) = 0) : F = 0 := by
  have ha : (Polynomial.X - Polynomial.C center)^m ∣ F := by
    rw [← Polynomial.X_pow_dvd_taylor_iff_X_sub_C_pow_dvd, Polynomial.X_pow_dvd_iff]
    intro j hj
    rw [Polynomial.taylor_coeff]
    exact ht ⟨j,hj⟩
  have hb : IsCoprime (Polynomial.X - Polynomial.C center) L :=
    (Polynomial.prime_X_sub_C _).coprime_iff_not_dvd.mpr
      (fun h => hn (Polynomial.dvd_iff_isRoot.mp h))
  obtain ⟨G,rfl⟩ := h
  by_cases hg : G = 0
  · rw [hg,mul_zero]
  have hl' : L ≠ 0 := fun he => hn (by rw [he,Polynomial.eval_zero])
  rw [Polynomial.natDegree_mul hl' hg] at hd
  have hdiv := (hb.pow_left (m := m)).dvd_of_dvd_mul_left ha
  rw [←Polynomial.X_pow_dvd_taylor_iff_X_sub_C_pow_dvd,Polynomial.X_pow_dvd_iff] at hdiv
  let x : ↥J → Generic := fun i => pointAt i.val
  have hi : Function.Injective x := fun _ _ hh => Subtype.ext (P1.node.injective (baseK.injective hh))
  have hh (i : ↥J) : x i ≠ center := fun he =>
    Polynomial.X_ne_C (P1.node i.val) (injGeneric he.symm)
  refine (hg (mixed_zero hi hh (by rw [Fintype.card_coe];omega :
    G.natDegree < m + Fintype.card ↥J) le_rfl ?_ ?_)).elim
  · intro j
    rw [← Polynomial.taylor_coeff]; exact hdiv _ j.isLt
  intro i
  have he := hx i.val i.property
  rw [Polynomial.eval_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (hs _ i.property)
def width (J : Finset I) := max (109971-J.card) 1
theorem independent (hc : Orbit.Clear P Q z) (he : 21101 ≤ degreeOf 0 Q)
    {F G : Polynomial Generic} (hd : F.natDegree ≤ 131071)
    (h : (value z P).map baseK * F + (value z Q).map baseK * G = 0)
    (ht : ∀ j : Fin (width J), Polynomial.eval center (Polynomial.hasseDeriv j.val F) = 0)
    (hx : ∀ i ∈ J, F.eval (pointAt i) = 0) : F = 0 ∧ G = 0 := by
  have hr : IsCoprime ((value z P).map baseK) ((value z Q).map baseK) :=
    hc.rel.map (Polynomial.mapRingHom baseK)
  have hdv : (value z Q).map baseK ∣ F :=
    hr.symm.dvd_of_dvd_mul_left ((eq_neg_of_add_eq_zero_left h).symm ▸
      dvd_neg.mpr (dvd_mul_right _ _))
  have hn : Polynomial.eval center ((value z Q).map baseK) ≠ 0 := by
    rw [center,baseK,centre_eval]
    exact (map_ne_zero_iff toGeneric injGeneric).mpr hc.right.1
  have hs (i : I) (_ : i ∈ J) : Polynomial.eval (pointAt i) ((value z Q).map baseK) ≠ 0 := by
    rw [pointAt,Polynomial.eval_map_apply]
    exact (map_ne_zero_iff _ baseK.injective).mpr (hc.nonvanishing i).2
  have hf := vanish hd (by rw [Polynomial.natDegree_map,hc.right.2];unfold width;omega) hn hs hdv ht hx
  rw [hf,mul_zero,zero_add] at h
  exact ⟨hf,(mul_eq_zero.mp h).resolve_left (fun hz => hn (by rw [hz,Polynomial.eval_zero]))⟩
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
abbrev Vector := Polynomial.degreeLT Generic 131072
abbrev Unknown := Vector × Vector
abbrev Keys (J : Finset I) (m : ℕ) := Fin 153809 ⊕ Fin m ⊕ ↥J
abbrev Assign (J : Finset I) (m : ℕ) := Keys J m → Generic
theorem dimension : Module.finrank Generic Unknown = 262144 := by
  rw [Module.finrank_prod, (Polynomial.degreeLTEquiv Generic 131072).finrank_eq,
    Module.finrank_pi,Fintype.card_fin]
theorem vector_degree (F : Vector) : F.val.natDegree ≤ 131071 := by
  by_cases hn : F.val = 0
  · simp [hn]
  exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr
    (Polynomial.mem_degreeLT.mp F.property))
def asVector (F : Polynomial K) (hd : F.natDegree ≤ 131071) : Vector :=
  ⟨F.map baseK,Polynomial.mem_degreeLT.mpr (by
    apply lt_of_le_of_lt Polynomial.degree_map_le
    by_cases hn : F = 0
    · rw [hn,Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    exact (Polynomial.natDegree_lt_iff_degree_lt hn).mp (Nat.lt_succ_of_le hd))⟩
def relation (P Q : Form3) (z : K) : Unknown →ₗ[Generic] Polynomial Generic :=
  ((LinearMap.mulLeft Generic ((value z P).map baseK)).comp (Polynomial.degreeLT Generic 131072).subtype).coprod
    ((LinearMap.mulLeft Generic ((value z Q).map baseK)).comp (Polynomial.degreeLT Generic 131072).subtype)
theorem relation_apply (F : Unknown) :
    relation P Q z F = (value z P).map baseK * F.1.val + (value z Q).map baseK * F.2.val := rfl
def observe (P Q : Form3) (J : Finset I) (m : ℕ) (z : K) :
    Unknown →ₗ[Generic] Assign J m :=
  let π := (Polynomial.degreeLT Generic 131072).subtype.comp (LinearMap.fst Generic Vector Vector)
  LinearMap.pi (fun i => Sum.elim
    (fun j : Fin 153809 => (Polynomial.lcoeff Generic j.val).comp (relation P Q z))
    (Sum.elim
      (fun j : Fin m => ((Polynomial.leval center).comp (Polynomial.hasseDeriv j.val)).comp π)
      (fun j : ↥J => (Polynomial.leval (pointAt j.val)).comp π)) i)
theorem observe_cost (h : Marked u f s P Q R) (F : Unknown) (i : Keys J m) :
    Fits f 0 1 (fun z => observe P Q J m z F i) := by
  obtain ⟨ha,hb,hc,hd,_⟩ := Orbit.affine h
  rcases i with i | i | i
  · exact (priced_mul (by omega : degreeOf 1 P + degreeOf 2 P ≤ 1) i.val F.1.val).add
      (priced_mul (by omega : degreeOf 1 Q + degreeOf 2 Q ≤ 1) i.val F.2.val)
  · exact Fits.constant (Polynomial.eval center (Polynomial.hasseDeriv i.val F.1.val))
  · exact Fits.constant (F.1.val.eval (pointAt i.val))
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
theorem relation_degree (h : Marked u f s P Q R) (F : Unknown) :
    (relation P Q z F).natDegree ≤ 153808 := by
  have he := Cut.small_width h
  unfold widthPair at he
  have hp := (value_degree z P).trans ((le_max_left ..).trans he)
  have hq := (value_degree z Q).trans ((le_max_right ..).trans he)
  rw [relation_apply]
  refine (Polynomial.natDegree_add_le ..).trans (max_le (Polynomial.natDegree_mul_le.trans ?_)
    (Polynomial.natDegree_mul_le.trans ?_)) <;> rw [Polynomial.natDegree_map] <;>
    have := vector_degree F.1 <;> have := vector_degree F.2 <;> omega
theorem observe_inj (h : Marked u f s P Q R) (hc : Orbit.Clear P Q z)
    (he : 21101 ≤ degreeOf 0 Q) :
    Function.Injective (observe P Q J (width J) z) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro F hF
  have h₀ : relation P Q z F = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    change (relation P Q z F).coeff n = (0 : Polynomial Generic).coeff n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < 153809
    · exact congrFun hF (.inl ⟨n,hn⟩)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((relation_degree h F).trans_lt (by omega))
  rw [relation_apply] at h₀
  obtain ⟨ha,hb⟩ := independent (J := J) hc he (vector_degree F.1) h₀
    (fun j => congrFun hF (.inr (.inl j))) (fun i hi => congrFun hF (.inr (.inr ⟨i,hi⟩)))
  exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
def actual (h : Marked u f s P Q R) (hz : z ∈ s) : Unknown :=
  ⟨asVector (f z) (Soft.poly_bound h.family z hz),
    asVector (Soft.Twist.primeMap f z) (Polynomial.natDegree_map_le.trans
      (Soft.poly_bound h.family z hz))⟩
theorem actual_row (h : Marked u f s P Q R) (hz : z ∈ s) :
    relation P Q z (actual h hz) = (value z R).map baseK := by
  rw [← h.law z hz,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
  rfl
theorem actual_jet (h : Marked u f s P Q R) (hz : z ∈ s) (j : ℕ) :
    Polynomial.eval center (Polynomial.hasseDeriv j (actual h hz).1.val) =
      toGeneric (Polynomial.hasseDeriv j (f z)) := by
  change Polynomial.eval center (Polynomial.hasseDeriv j ((f z).map baseK)) = _
  rw [Polynomial.hasseDeriv_map,center,baseK,centre_eval]
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
variable {U ι : Type} [AddCommGroup U] [Module Generic U]
def adjoin (T : U →ₗ[Generic] (ι → Generic)) (b : ι → Generic)
    (g : U →ₗ[Generic] Generic) (c : Generic) :
    U × Generic →ₗ[Generic] (Option ι → Generic) :=
  let A := T.coprod ((LinearMap.id (R:=Generic) (M:=Generic)).smulRight b)
  let C' := g.coprod ((LinearMap.id (R:=Generic) (M:=Generic)).smulRight c)
  LinearMap.pi fun i => Option.elim i C' (fun j => (LinearMap.proj j).comp A)
theorem adjoin_spec {T : U →ₗ[Generic] (ι → Generic)} {b : ι → Generic}
    {g : U →ₗ[Generic] Generic} {c : Generic} {v : U} (ht : Function.Injective T)
    (hb : T v = b) :
    Function.Injective (adjoin T b g c) ↔ g v ≠ c := by
  subst b
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro hn he
    have hz : adjoin T (T v) g c (-v,1) = 0 := by
      funext i
      cases i <;> simp [adjoin,he]
    exact one_ne_zero (congrArg Prod.snd (hn _ hz))
  rintro h ⟨x,y⟩ hx
  have hh : T (x + y • v) = T 0 := by
    rw [map_add,map_smul,map_zero]
    exact funext (fun j => congrFun hx (some j))
  have hg : g x + y * c = 0 := congrFun hx none
  have he : g x + y * g v = 0 := by
    rw [← smul_eq_mul,← map_smul,← map_add,ht hh,map_zero]
  have hz : y = 0 := (mul_eq_zero.mp (show y * (g v - c) = 0 by
    rw [mul_sub];linear_combination he - hg)).resolve_right (sub_ne_zero.mpr h)
  subst y
  simpa using (show (x, (0:Generic)) = (0,0) from Prod.ext (by simpa using ht hh) rfl)
theorem criterion [Fintype ι] [FiniteDimensional Generic U]
    (T : K → U →ₗ[Generic] (ι → Generic)) (B : K → ι → Generic)
    (g : U →ₗ[Generic] Generic) (C' : K → Generic)
    (hc : ∀ v i, Fits f 0 1 (fun z => T z v i))
    (hb : ∀ i, Fits f a b (fun z => B z i)) (hd : Fits f a b C')
    {w : K} (hi : Function.Injective (adjoin (T w) (B w) g (C' w))) :
    ∃ q : JetRing, Limits a (b + Module.finrank Generic U) (b + Module.finrank Generic U) q ∧
      eval (atJet f w) q ≠ 0 ∧
        ∀ z, eval (atJet f z) q ≠ 0 → Function.Injective (adjoin (T z) (B z) g (C' z)) := by
  refine column (fun z => adjoin (T z) (B z) g (C' z)) ?_ ?_ w hi
  · rintro v (_|i)
    · simpa [adjoin] using (Fits.constant (f:=f) (a:=0) (b:=1) (g v))
    · simpa [adjoin] using hc v i
  · rintro (_|i)
    · simpa [adjoin] using hd
    · simpa [adjoin] using hb i
end Recover
end Koala73.Slices.PairSeed
end
end
end GroupLegacyPart129

section GroupLegacyPart130
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
variable {V : Cloud f s H B ℓ} {p : Series} {t : I}
def site (t : I) : Unknown →ₗ[Generic] Generic :=
  (Polynomial.leval (pointAt t)).comp
    ((Polynomial.degreeLT Generic 131072).subtype.comp (LinearMap.fst Generic Vector Vector))
def expect (f : Decoders) (p : Series) (u : Words) (m : ℕ) (t : I) (z : K) :=
  factor p f z ^ m * baseK (u 0 t + z * u 1 t)
def rhs (h : Regular V p) (u : Words) (R : Form3) (J : Finset I) (m : ℕ) (z : K) :
    Assign J m :=
  Sum.elim
    (fun i => factor p f z ^ m * ((value z R).map baseK).coeff i.val)
    (Sum.elim (fun j => eval (atJet f z) (reader h m j.val))
      (fun i => expect f p u m i.val z))
abbrev Pay (f : Decoders) (H B m : ℕ) (d : K → Generic) :=
  Fits f (m*(2*H)+1) (m*(2*B)+2) d
theorem expect_fit (h : Regular V p) (u : Words) (m : ℕ) (t : I) :
    Pay f H B m (expect f p u m t) :=
  ⟨target u p m t,(target_cost h m u t).mono le_rfl (by omega) (by omega),
    fun z => target_apply p m u t z f⟩
theorem right_fit {S : Finset K} (h : Regular V p) (hu : Marked u f S P Q R) (i : Keys J m) :
    Pay f H B m (fun z => rhs h u R J m z i) := by
  rcases i with i | i | i
  · obtain ⟨_,_,_,_,ha,hb⟩ := Orbit.affine hu
    have hg : Fits f (m*(2*H)+1) (m*(2*B)) (fun z => factor p f z ^ m) :=
      ⟨gate p ^ m,((gate_cost h).pow m).mono (by omega) le_rfl le_rfl,fun _ => map_pow ..⟩
    exact hg.mul (coefficient (P := R) (n := 2) (by omega) i.val)
  · exact ⟨reader h m i.val,(reader_cost h i.isLt.le).mono le_rfl (by omega) (by omega),fun _ => rfl⟩
  · exact expect_fit h u m i.val
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
variable {V : Cloud f s H B ℓ} {p : Series} {t : I}
variable {S : Finset K}
structure Reliable (u : Words) (f : Decoders) (S s : Finset K) (P Q R : Form3) : Prop where
  law : Marked u f S P Q R
  sub : s ⊆ S
  ok : ∀ z ∈ s, Orbit.Clear P Q z
  high : 21101 ≤ degreeOf 0 Q
def depth (V : Cloud f s H B ℓ) (p : Series) (u : Words) := width (sharedHits V p u)
theorem match_rhs (h : Regular V p) (hs : Reliable u f S s P Q R) (hz : z ∈ V.labels) :
    observe P Q (sharedHits V p u) (depth V p u) z
      (factor p f z ^ depth V p u • actual hs.law (hs.sub (V.sub hz))) =
      rhs h u R (sharedHits V p u) (depth V p u) z := by
  let J := sharedHits V p u
  let m := depth V p u
  have hm : m < 2130706433 := by unfold m depth width;omega
  have hm' : m ≠ 0 := by unfold m depth width;omega
  have hx := hs.sub (V.sub hz)
  rw [map_smul]
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  rcases i with i | i | i
  · change factor p f z ^ m * (relation P Q z (actual hs.law hx)).coeff i.val =
      factor p f z ^ m * ((value z R).map baseK).coeff i.val
    rw [actual_row]
  · change factor p f z ^ m * Polynomial.eval center
        (Polynomial.hasseDeriv i.val (actual hs.law hx).1.val) =
      eval (atJet f z) (reader h m i.val)
    rw [actual_jet,reader_apply h i.isLt.le hm hz]
  · change factor p f z ^ m * Polynomial.eval (baseK (P1.node i.val)) ((f z).map baseK) =
      expect f p u m i.val z
    rw [expect,Polynomial.eval_map_apply]
    by_cases hn : factor p f z = 0
    · rw [hn,zero_pow hm',zero_mul,zero_mul]
    have ha : z ∈ V.live (gate p) := mem_filter.mpr ⟨hz,hn⟩
    have hi : err u f z i.val = 0 := (mem_filter.mp i.property).2 z ha
    rw [sub_eq_zero.mp hi]
def system (h : Regular V p) (u : Words) (P Q R : Form3) (t : I) (z : K) :=
  adjoin (observe P Q (sharedHits V p u) (depth V p u) z)
    (rhs h u R (sharedHits V p u) (depth V p u) z) (site t) (expect f p u (depth V p u) t z)
theorem test_exact (h : Regular V p) (hs : Reliable u f S s P Q R) (hz : z ∈ V.labels) :
    Function.Injective (system h u P Q R t z) ↔
      z ∈ V.live (gate p) ∧ err u f z t ≠ 0 := by
  erw [system,adjoin_spec (observe_inj hs.law (hs.ok z (V.sub hz)) hs.high) (match_rhs h hs hz)]
  let m := depth V p u
  have hm : m ≠ 0 := by unfold m depth width;omega
  rw [map_smul,smul_eq_mul]
  change factor p f z ^ m * Polynomial.eval (baseK (P1.node t)) ((f z).map baseK) ≠
    expect f p u m t z ↔ _
  rw [expect,Polynomial.eval_map_apply,←sub_ne_zero,←mul_sub,←map_sub,mul_ne_zero_iff,
    map_ne_zero_iff _ baseK.injective]
  unfold err
  rw [show factor p f z ^ m ≠ 0 ↔ factor p f z ≠ 0 from
    ⟨fun hh he => hh (by rw [he,zero_pow hm]),fun hh => pow_ne_zero _ hh⟩]
  simp only [Grid.live,mem_filter,hz,true_and,factor]
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
variable {V : Cloud f s H B ℓ} {p : Series} {t : I}
variable {S : Finset K}
theorem test (h : Regular V p) (hs : Reliable u f S s P Q R) (t : I)
    (ht : t ∉ sharedHits V p u) :
    ∃ q : JetRing, Limits (depth V p u*(2*H)+1) (depth V p u*(2*B)+262146)
      (depth V p u*(2*B)+262146) q ∧
      q ∉ V.locus ∧ ∀ z ∈ V.labels, t ∈ zeros u f z → eval (atJet f z) q = 0 := by
  have hw : ∃ w ∈ V.live (gate p), err u f w t ≠ 0 := by
    by_contra! hn
    exact ht (mem_filter.mpr ⟨mem_univ _,hn⟩)
  obtain ⟨w,hw,he⟩ := hw
  have hw' := (mem_filter.mp hw).1
  have hi := (test_exact (t:=t) h hs hw').mpr ⟨hw,he⟩
  let J := sharedHits V p u
  let m := depth V p u
  obtain ⟨q,hq,hn,hv⟩ := criterion (observe P Q J m) (rhs h u R J m) (site t) (expect f p u m t)
    (observe_cost hs.law) (right_fit h hs.law) (expect_fit h u m t) (w := w) hi
  rw [dimension,add_assoc,show 2+262144=262146 by rfl] at hq
  refine ⟨q,hq,fun hh => hn (V.on hh hw'),fun z hz h₁ => ?_⟩
  by_contra hne
  exact ((test_exact h hs hz).mp (hv z hne)).2 (mem_filter.mp h₁).2
def meter' (m : ℕ) := (2*m+1748)*(16*150)
theorem proper {V : Cloud f s 16 150 ℓ} (h : Regular V p) (hs : Reliable u f S s P Q R)
    (t : I) (ht : t ∉ sharedHits V p u) :
    ∃ q : ProductRing, q.totalDegree ≤ meter' (depth V p u) ∧ q ∉ V.P ∧
      ∀ z ∈ V.labels, ∀ x : At, project (weights 16 150) V.c x = atJet f z →
        t ∈ zeros u f z → eval (segPoint group x) q = 0 := by
  obtain ⟨q,hq,hn,hv⟩ := test h hs t ht
  obtain ⟨L,hL,he⟩ := lift_cost (H:=16) (B:=150) (e:=meter' (depth V p u)) hq
    (by unfold meter';omega) (by unfold meter';omega) V.c
  refine ⟨L,hL,?_,fun z hz x hx hi => ?_⟩
  · intro h'
    apply hn
    have hm := V.dense.graph_mod V.one_lt V.large L
    rw [he] at hm
    change lineLift group (pull (weights 16 150) V.c q) ∈ V.P
    simpa only [sub_sub_cancel] using V.P.sub_mem h' hm
  rw [seg_eval,he,eval_pull,hx,hv z hz hi]
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
variable {V : Cloud f s H B ℓ} {p : Series} {t : I}
variable {S : Finset K}
abbrev bill := 329997
theorem invoice (c : ℕ) (hc : c < 131072) :
    (262144-c) * meter' (max (109971-c) 1) < limit 16 150 bill * (A-c) := by
  have hh : (262144-c) * (2*max (109971-c) 1+1748) < 330000 * (A-c) := by
    unfold A
    by_cases he : c < 109971
    · rw [max_eq_left (by omega : 1 ≤ 109971-c)]
      have h₁ : c ≤ 262144 := by omega
      have h₂ : c ≤ 176547 := by omega
      zify [h₁,h₂,he.le]
      nlinarith [mul_nonneg (Int.natCast_nonneg c) (show 0 ≤ 109971 - (c : ℤ) by omega)]
    rw [max_eq_right (by omega : 109971-c ≤ 1)]
    omega
  rw [show limit 16 150 bill = 330000*(16*150) by decide,meter',←mul_assoc,mul_right_comm 330000]
  exact Nat.mul_lt_mul_of_pos_right hh (by decide)
theorem on_all_sites (V : Cloud f s H B ℓ) {d : ℕ} {J : Finset I} {Q : I → ProductRing}
    (hm : ∀ z ∈ s, d ≤ (zeros u f z).card)
    (hv : ∀ t ∉ J, ∀ z ∈ V.labels, ∀ x : At, project (weights H B) V.c x = atJet f z →
        t ∈ zeros u f z → eval (segPoint group x) (Q t) = 0) :
    ∀ y ∈ V.sample, ∏ t ∈ univ \ J, Q t ∈ thick y (d-J.card) := by
  intro y hy
  obtain ⟨z,hz,x,rfl,he⟩ := V.labelled y hy
  exact contact (hm z (V.sub hz)) (fun t ht => hv t ht z hz x he)
theorem eliminate (V : Cloud f s H B ℓ) {d : ℕ} {J : Finset I} {Q : I → ProductRing}
    (hm : ∀ z ∈ s, d ≤ (zeros u f z).card)
    (ht : 0 < d-J.card)
    (hc : (∏ t ∈ univ \ J, Q t).totalDegree < limit H B ℓ * (d-J.card))
    (hn : ∀ t ∉ J, Q t ∉ V.P)
    (hv : ∀ t ∉ J, ∀ z ∈ V.labels, ∀ x : At, project (weights H B) V.c x = atJet f z →
        t ∈ zeros u f z → eval (segPoint group x) (Q t) = 0) : False := by
  have hsites := on_all_sites (u := u) (d := d) (J := J) (Q := Q) V hm hv
  have he : ∏ t ∈ univ \ J, Q t ∈ V.P :=
    V.dense.impose V.pay_pos ht hsites (by exact_mod_cast hc)
  have := V.dense.prime
  obtain ⟨t,ht,hh⟩ := Ideal.IsPrime.prod_mem_iff.mp he
  exact hn t (mem_sdiff.mp ht).2 hh
theorem exclude {V : Cloud f s 16 150 bill} (h : Regular V p)
    (hs : Reliable u f S s P Q R) : False := by
  let J := sharedHits V p u
  have hu := hs.law.family.sub hs.sub
  have hc : J.card < 131072 := sharedHits_lt h hu
  choose! q hq hn hv using proper h hs
  have ht : 0 < A-J.card := by unfold A; omega
  refine eliminate (u := u) (Q := q) V hu.mass ht ?_ hn hv
  refine (totalDegree_finsetProd _ _).trans_lt ?_
  refine (sum_le_sum fun t ht => hq t (mem_sdiff.mp ht).2).trans_lt ?_
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
  exact invoice J.card hc
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.PairSeed
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
namespace Recover
variable {m n d e ℓ : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {J : Finset I}
variable {V : Cloud f s H B ℓ} {p : Series} {t : I}
variable {S T : Finset K}
theorem Reliable.restrict (hs : Reliable u f S s P Q R) (ht : T ⊆ s) :
    Reliable u f S T P Q R :=
  ⟨hs.law,Subset.trans ht hs.sub,fun z hz => hs.ok z (ht hz),hs.high⟩
theorem count (hs : Reliable u f S s P Q R) {q : Series} (hn : q ≠ 0)
    (hp : Limits 16 150 150 q) (hz : ∀ z ∈ s, eval (jet f z) q = 0)
    (hv : visible f s q) : s.card ≤ charge 16 150 bill := by
  by_contra! hl
  have h : Scale 16 150 := ⟨by decide,by decide,by decide⟩
  have hne : gen q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn
  have he (z : K) (hh : z ∈ s) : eval (atJet f z) (gen q) = 0 := by
    rw [to_curve,hz z hh,map_zero]
  obtain ⟨V⟩ := h.choose hl hne (hp.mapped toGeneric) he
  obtain ⟨p,hh⟩ := V.regular hp hz hv
  exact exclude hh hs
theorem bound (hs : Reliable u f S s P Q R) {q : Series}
    (hn : q ≠ 0) (hp : Limits 16 150 150 q) (hz : ∀ z ∈ s, eval (jet f z) q = 0) :
    s.card ≤ charge 16 150 bill + (16+150) * 2130706434 := by
  have h : Scale 16 150 := ⟨by decide,by decide,by decide⟩
  have he : gen q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn
  obtain ⟨n,hr,hd,ha⟩ := constant_term he (hp.mapped toGeneric).total h.sum
  let r := gen ((pderiv none)^[n] q)
  let t := s.filter fun z => eval (atJet f z) r = 0
  have ht : t.card ≤ (16+150) * 2130706434 := by
    refine le_trans ?_ ((compress_degree r).trans (Nat.mul_le_mul_right _ hd))
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (compress_ne ha (hd.trans_lt h.sum) hr) baseK.injective.injOn
    intro z hz'
    rw [compress_apply ha f]
    exact (mem_filter.mp hz').2
  have vis : visible f (s \ t) q := by
    intro z hs
    refine ⟨n,fun h₁ => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,?_⟩)⟩
    unfold r
    rw [to_curve,h₁,map_zero]
  have hsub : s \ t ⊆ s := sdiff_subset
  have hv := count (hs.restrict hsub) hn hp (fun z ht' => hz z (hsub ht')) vis
  have hl := le_card_sdiff t s
  omega
theorem stop (h : Marked u f s P Q R) (he : 21101 ≤ widthPair P Q) {q : Series}
    (hn : q ≠ 0) (hp : Limits 16 150 150 q) (hz : ∀ z ∈ s, eval (jet f z) q = 0) : False := by
  obtain ⟨t,ha,ht,hc⟩ := Orbit.clear h
  rw [widthPair,Orbit.equal_degree h,max_self] at he
  have hs : Reliable u f s t P Q R := ⟨h,ha,hc,he⟩
  have hb := bound hs hn hp (fun z hh => hz z (ha hh))
  exact (not_lt_of_ge (ht.trans hb)) (by decide +kernel)
end Recover
end Koala73.Slices.PairSeed
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut.Further
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
theorem small_seed (h : degreeOf 1 P + degreeOf 2 P ≤ n) : WeightCap seeds n P := by
  intro e he
  rw [seed_wt]
  exact (Nat.add_le_add (le_degreeOf_of_mem_support 1 he) (le_degreeOf_of_mem_support 2 he)).trans h
theorem joint_cap (h : Marked u f s P Q R) :
    weightedTotalDegree joint (row P Q R) ≤ 2 := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := Orbit.affine h
  apply cap_iff.mp
  have hp := up_joint (small_seed (by omega : degreeOf 1 P + degreeOf 2 P ≤ 1))
  have hq := up_joint (small_seed (by omega : degreeOf 1 Q + degreeOf 2 Q ≤ 1))
  exact ((hp.mul (WeightCap.var 3)).add (hq.mul (WeightCap.var 4))).sub
    (up_joint (small_seed (by omega : degreeOf 1 R + degreeOf 2 R ≤ 2)))
def tally : ℕ := 12 * 176547
def budget (r : ℕ) := 166 - 16*r
def left (r : ℕ) := volume 131071 tally 16 (budget r)
def spent (r : ℕ) := volume 131071 (tally - (131071+21101)) 15 (budget r-r)
def localCost (r : ℕ) := volume 1 12 11 (budget r)
def localBack (r : ℕ) := volume 1 11 10 (budget r-r)
theorem amount (lo : 1 ≤ r) (hi : r ≤ 2) :
    262144 * localCost r + spent r < left r + 262144 * localBack r := by
  interval_cases r <;> decide +kernel
theorem lower_height (hw : 21101 ≤ widthPair P Q) :
    131071+21101 ≤ weightedTotalDegree (height 131071) (row P Q R) := by
  let h := weightedTotalDegree (height 131071) (row P Q R)
  have hc : WeightCap (height 131071) h (row P Q R) := cap_iff.mpr le_rfl
  have ha := lower_deg (hc.pd 3)
  have hb := lower_deg (hc.pd 4)
  rw [row_y,down_up] at ha
  rw [row_w,down_up] at hb
  have hl : 21101 ≤ h-131071 := hw.trans (max_le ha hb)
  change _ ≤ h
  omega
abbrev Source (r : ℕ) := box 131071 tally 16 (budget r)
abbrev Expense (r : ℕ) := box 131071 (tally-(131071+21101)) 15 (budget r-r)
abbrev Refund (r : ℕ) := box 1 11 10 (budget r-r)
theorem divide (h : Reduced P Q R) (hl : 21101 ≤ widthPair P Q)
    (hr : weightedTotalDegree joint (row P Q R) = r)
    (hf : F ∈ Source r) (he : F = row P Q R * G) : G ∈ Expense r := by
  by_cases hg : G = 0
  · rw [hg];exact Submodule.zero_mem _
  have hn := row_ne h.lp Q R
  obtain ⟨ha,hb,hc⟩ := (in_box (by decide : 0 < tally)).mp hf
  have h₁ := cap_iff.mp ha
  have h₂ := cap_iff.mp hb
  have h₃ := cap_iff.mp hc
  rw [he,cap_mul hn hg] at h₁ h₂ h₃
  rw [row_values h.lp] at h₂
  rw [hr] at h₃
  have hm := lower_height (R:=R) hl
  apply (in_box (by decide : 0 < tally-(131071+21101))).mpr
  exact ⟨cap_iff.mpr (by omega),cap_iff.mpr (by omega),cap_iff.mpr (by omega)⟩
def multiples (L : Form) (r : ℕ) : ↥(Expense r) →ₗ[K] Form where
  toFun x := L*x.val
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _
theorem select {M N : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Finite K N]
    (g : M →ₗ[K] N) (t : M →ₗ[K] Form)
    (hi : ∀ x ∈ LinearMap.ker g, t x = 0 → x = 0)
    (hl : finrank K N + finrank K (Expense r) < finrank K M) (L : Form) :
    ∃ x ∈ LinearMap.ker g, t x ∉ LinearMap.range (multiples L r) := by
  by_contra! hn
  let φ := t.comp (LinearMap.ker g).subtype
  have hh : Function.Injective φ := by
    intro a b he
    exact Subtype.ext (sub_eq_zero.mp (hi (a.val-b.val)
      (Submodule.sub_mem _ a.property b.property) ((map_sub ..).trans (sub_eq_zero.mpr he))))
  have hx : LinearMap.range φ ≤ LinearMap.range (multiples L r) := by
    rintro _ ⟨x,rfl⟩
    exact hn _ x.property
  have hker := (LinearMap.finrank_range_of_inj hh).symm.le.trans
    ((Submodule.finrank_mono hx).trans (LinearMap.finrank_range_le _))
  have hdim := g.finrank_range_add_finrank_ker
  have hi' := (LinearMap.range g).finrank_le
  omega
end Koala73.Slices.Cut.Further
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut.Further
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
theorem local_inj (h : Reduced P Q R)
    (hg : G ∈ box 1 11 10 H)
    (hd : depth (height 1) 12 (center u i (row P Q R) * G)) : G = 0 := by
  obtain ⟨e,he,hw⟩ := shallow (u:=u) (i:=i) h
  have ho := depth_cancel (m:=11) he hw hd
  by_contra hn
  obtain ⟨x,hx⟩ := support_nonempty.mpr hn
  have hl := ho x hx
  rw [ht] at hl
  exact (not_lt_of_ge hl) (((mem_restrictSupport_iff K).mp hg hx).1)
abbrev DataSet (r : ℕ) := ↥(Source r) × (I → ↥(Refund r))
abbrev Layer (r : ℕ) := ↥(slots 1 12 11 (budget r)) → K
abbrev Receipts (r : ℕ) := I → Layer r
theorem layer_size (r : ℕ) : finrank K (Layer r) = localCost r := by
  rw [finrank_pi]
  exact (finrank_eq_card_basis (basisRestrictSupport K (slots 1 12 11 (budget r)))).symm.trans
    (size 1 12 11 _)
theorem room (hl : 1 ≤ r) (hr : r ≤ 2) :
    finrank K (Receipts r) + finrank K (Expense r) < finrank K (DataSet r) := by
  have many (M : Type) [AddCommGroup M] [Module K M] [Module.Finite K M] :
      finrank K (I → M) = 262144 * finrank K M := by
    rw [finrank_pi_fintype,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
  rw [finrank_prod,many (Layer r),many ↥(Refund r)]
  simp only [layer_size,Expense,Refund,Source,size]
  exact amount hl hr
def demandAt (u : Words) (L : Form) (r : ℕ) (i : I) : DataSet r →ₗ[K] Form where
  toFun x := center u i x.1.val - center u i L * (x.2 i).val
  map_add' x y := by simp [mul_add];abel
  map_smul' c x := by simp [center_smul,smul_sub]
def coefficients (r : ℕ) : Form →ₗ[K] Layer r where
  toFun F e := F.coeff e.val
  map_add' F G := by funext e;exact map_add (coeffAddMonoidHom e.val) F G
  map_smul' c F := by funext e;exact coeff_smul _ _ _
def impose (u : Words) (L : Form) (r : ℕ) : DataSet r →ₗ[K] Receipts r :=
  LinearMap.pi fun i => (coefficients r).comp (demandAt u L r i)
def globalPart (r : ℕ) : DataSet r →ₗ[K] Form :=
  (Source r).subtype.comp (LinearMap.fst _ _ _)
theorem local_depth (hr : weightedTotalDegree joint L = r) (hle : r ≤ 2)
    {x : DataSet r} (hx : x ∈ LinearMap.ker (impose u L r)) (i : I) :
    depth (height 1) 12 (demandAt u L r i x) := by
  have h : r ≤ budget r := by unfold budget;omega
  have htot : ∀ e ∈ (demandAt u L r i x).support, Finsupp.weight joint e ≤ budget r := by
    have hf := ((in_box (by decide : 0 < tally)).mp x.1.property).2.2
    have hg := ((in_box (by decide : 0 < 11)).mp (x.2 i).property).2.2
    have hc : WeightCap joint r L := cap_iff.mpr hr.le
    exact (center_cost hf u i).sub (((center_cost hc u i).mul hg).mono (by omega))
  intro e he
  by_contra! hn'
  rw [ht,one_mul] at hn'
  have hh := htot e he
  rw [both] at hh
  have hs : e ∈ slots 1 12 11 (budget r) := ⟨by omega,by omega,hh⟩
  have hz := LinearMap.mem_ker.mp hx
  exact MvPolynomial.mem_support_iff.mp he (congrFun (congrFun hz i) ⟨e,hs⟩)
def repeats (u : Words) (L F : Form) := ∀ i : I, ∃ G : Form,
  depth (height 1) 12 (center u i F - center u i L * G)
theorem unique_global (h : Marked u f s P Q R) (hr : weightedTotalDegree joint (row P Q R) = r)
    (x : DataSet r) (hx : x ∈ LinearMap.ker (impose u (row P Q R) r))
    (hz : globalPart r x = 0) : x = 0 := by
  have h₀ : x.1.val = 0 := hz
  refine Prod.ext (Subtype.ext h₀) (funext fun i => Subtype.ext ?_)
  have hd := local_depth hr (hr ▸ joint_cap h) hx i
  change depth _ _ (center u i x.1.val - _ * (x.2 i).val) at hd
  rw [h₀,map_zero,zero_sub] at hd
  exact local_inj (u:=u) (i:=i) h.red (x.2 i).property
    (fun e he => hd e (by rwa [support_neg]))
theorem interpolate (h : Marked u f s P Q R) (hl : 21101 ≤ widthPair P Q) :
    ∃ F ∈ Source (weightedTotalDegree joint (row P Q R)),
      ¬ (row P Q R ∣ F) ∧ repeats u (row P Q R) F := by
  let r := weightedTotalDegree joint (row P Q R)
  have hp := joint_pos h.red.lp Q R
  have hh := joint_cap h
  obtain ⟨x,hx,hn⟩ := select (impose u (row P Q R) r) (globalPart r)
    (unique_global h rfl) (room hp hh) (row P Q R)
  refine ⟨x.1.val,x.1.property,?_,fun i => ⟨(x.2 i).val,local_depth rfl hh hx i⟩⟩
  rintro ⟨G,he⟩
  exact hn ⟨⟨G,divide h.red hl rfl x.1.property he⟩,he.symm⟩
end Koala73.Slices.Cut.Further
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut.Further
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
def clearTerm (P Q R : Form3) (e : Powers) (a : K) : Series :=
  stem e a * (pack Q ^ (16-e 4) * top P R ^ e 4)
def clearRow (P Q R : Form3) (F : Form) : Series :=
  ∑ e ∈ F.support, clearTerm P Q R e (F.coeff e)
theorem term_cost (h : WeightCap joint r (row P Q R)) (a : K)
    (he : e 3+e 4 ≤ 16) (hj : e 1+e 2+(e 3+e 4) ≤ budget r) (hr : r ≤ 2) (hl : 1 ≤ r) :
    Limits 16 150 150 (clearTerm P Q R e a) := by
  have hq := pack_limits (row_cost h).2.1
  have hcost := (stem_cost e a).mul ((hq.pow (16-e 4)).mul ((top_cost h).pow (e 4)))
  have hh : (16-e 4)*(r-1)+e 4*r = 16*(r-1)+e 4 := by
    have h₀ : e 4 * r = e 4 * (r-1) + e 4 := by
      conv_lhs => rhs; rw [← Nat.sub_add_cancel hl]
      simp [mul_add]
    rw [h₀,←add_assoc,←add_mul,Nat.sub_add_cancel (by omega)]
  unfold budget at hj
  exact hcost.mono (by simp;omega) (by omega) (by omega)
theorem congr_term (P Q R : Form3) (a : K) (he : e 4 ≤ 16) :
    row P Q R ∣ up Q^16*monomial e a - embed (clearTerm P Q R e a) := by
  rw [stem_embed,clearTerm,map_mul,map_mul,map_pow,map_pow,embed_pack]
  have hrow : row P Q R = up Q*MvPolynomial.X 4 - embed (top P R) := by
    rw [row,top_embed];ring
  have hq : up Q^16 = up Q^(16-e 4)*up Q^e 4 := by
    rw [←pow_add,Nat.sub_add_cancel he]
  have heq : up Q^16*(embed (stem e a)*MvPolynomial.X 4^e 4) -
      embed (stem e a) * (up Q^(16-e 4)*embed (top P R)^e 4) =
      embed (stem e a)*up Q^(16-e 4)*((up Q*MvPolynomial.X 4)^e 4-embed (top P R)^e 4) := by
    rw [mul_pow,hq];ring
  rw [heq,hrow]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow ..) _
theorem congr_row (P Q R : Form3) (h : WeightCap values 16 F) :
    row P Q R ∣ up Q^16*F-embed (clearRow P Q R F) := by
  conv_rhs => lhs;rhs;rw [F.as_sum]
  rw [mul_sum,clearRow,map_sum,←sum_sub_distrib]
  apply dvd_sum
  intro e he
  have hv := h e he
  rw [val_wt] at hv
  exact congr_term _ _ _ _ (by omega)
theorem clear_nonzero (h : Reduced P Q R) (hc : WeightCap values 16 F)
    (hn : ¬row P Q R ∣ F) : clearRow P Q R F ≠ 0 := by
  intro he
  have hd := congr_row P Q R hc
  rw [he,map_zero,sub_zero] at hd
  have hp := row_prime h
  rcases hp.dvd_or_dvd hd with hq|hf
  · exact row_not_dvd h (up_ne h.lq) (up_values Q) (hp.dvd_of_dvd_pow hq)
  exact hn hf
theorem clear_zero (h : Marked u f s P Q R) (hz : z ∈ s) (hc : WeightCap values 16 F)
    (he : run f z F = 0) : eval (jet f z) (clearRow P Q R F) = 0 := by
  have hd := map_dvd (run f z) (congr_row P Q R hc)
  rw [run_row h hz,zero_dvd_iff,map_sub,map_mul,he,mul_zero,zero_sub,neg_eq_zero,run_embed] at hd
  exact hd
theorem impossible (h : Marked u f s P Q R) (he : 21101 ≤ widthPair P Q) (hn : ¬row P Q R ∣ F)
    (hf : F ∈ box 131071 tally 16 (budget (weightedTotalDegree joint (row P Q R))))
    (hv : ∀ z ∈ s, run f z F = 0) : False := by
  have hs := (mem_restrictSupport_iff K).mp hf
  have hc : WeightCap values 16 F := by
    intro e he; rw [val_wt]; exact (hs he).2.1
  refine PairSeed.Recover.stop h he (clear_nonzero h.red hc hn) ?_
    (fun z hz => clear_zero h hz hc (hv z hz))
  unfold clearRow
  apply Limits.sum
  intro e he
  exact term_cost (cap_iff.mpr le_rfl) _ (hs he).2.1 (hs he).2.2 (joint_cap h) (joint_pos h.red.lp Q R)
end Koala73.Slices.Cut.Further
end
end
end GroupLegacyPart130

section GroupLegacyPart131
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut.Further
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
theorem multiple {F : Form} (hi : i ∈ zeros u f z) (hd : depth (height 1) 12 F) :
    van i^12 ∣ place u f z i F := by
  obtain ⟨hy,hw⟩ := at_hit hi
  rw [F.as_sum,map_sum]
  apply dvd_sum
  intro e he
  have hb := hd e he
  rw [ht,one_mul] at hb
  refine (pow_dvd_pow (van i) hb).trans ?_
  rw [pow_add,pow_add,term]
  simp only [place,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X']
  exact dvd_mul_of_dvd_right (mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow_of_dvd hy _) (pow_dvd_pow_of_dvd hw _)) _) _)) _
theorem repeated (hi : i ∈ zeros u f z) (hl : run f z L = 0) (ht : repeats u L F) :
    van i^12 ∣ run f z F := by
  obtain ⟨G,hg⟩ := ht i
  have hh := multiple hi hg
  rw [map_sub,map_mul,place_center,place_center,hl,zero_mul,sub_zero] at hh
  exact hh
theorem run_degree (hf : (f z).natDegree ≤ 131071) (hs : F ∈ Source r) :
    (run f z F).natDegree < tally := by
  rw [F.as_sum,map_sum]
  apply lt_of_le_of_lt _ (show tally-1 < tally by decide +kernel)
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  exact (run_term _ _ hf).trans (Nat.le_sub_one_of_lt (((mem_restrictSupport_iff K).mp hs he).1))
theorem run_zero (h : Marked u f s P Q R) (hf : F ∈ Source r)
    (hm : repeats u (row P Q R) F) (z : K) (hz : z ∈ s) : run f z F = 0 := by
  apply zero_by_contacts (m:=12) P1.node (zeros u f z)
  · intro i hi;exact repeated hi (run_row h hz) hm
  · exact (run_degree (Soft.poly_bound h.family z hz) hf).trans_le
      (Nat.mul_le_mul_left 12 (h.family.mass z hz))
theorem fine_width (h : Marked u f s P Q R) : widthPair P Q ≤ 21100 := by
  by_contra! hn
  obtain ⟨F,hf,hne,hm⟩ := interpolate h hn
  exact impossible h hn hne hf (run_zero h hf hm)
end Koala73.Slices.Cut.Further
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem value_X0 (z : K) : value z (MvPolynomial.X 0) = Polynomial.X := by
  rw [value_apply,layers,finSuccEquiv_X_zero,Polynomial.map_X]
theorem swapQ (h : degreeOf 2 Q = 0) (z c : K) : value z (pin 1 c Q) = value c Q := by
  rw [Q.as_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl ?_
  intro e he
  have h₂ : e 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support _ he).trans_eq h)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  have hx : value c (MvPolynomial.X 1) = Polynomial.C c := value_X c 0
  simp [Fin.prod_univ_succ,h₂,hx,value_X0,value_C]
def mix (R : Form3) (c z : K) := value z (pin 1 c R)
theorem mix_self (R : Form3) (z : K) : mix R z z = value z R := specialized 0 z R
theorem mix_site (h : Marked u f s P Q R) (hi : defect u P Q R i = 0) (c z : K) :
    Polynomial.eval (P1.node i) (mix R c z) =
      Polynomial.eval (P1.node i) (value z P) * (u 0 i + c*u 1 i) +
      Polynomial.eval (P1.node i) (value c Q) * (u 0 i + z*u 1 i)^p := by
  have he := congrArg (point z) (congrArg (pin 0 c) hi)
  have hx : point z (pin 0 c (feed u i)) = u 0 i + c*u 1 i := by simp [point,feed]
  have hy : point z (pin 0 c (feed' u i)) = (u 0 i+z*u 1 i)^p := by
    change _ = σ (u 0 i+z*u 1 i)
    simp [point,feed']
  simp only [defect,map_sub,map_add,map_mul,map_zero,hx,hy,←commute] at he
  rw [show (0:Fin 2).succ = 1 from rfl,pin_fixed (affine h).1] at he
  rw [mix,eval_value,eval_value]
  have hQ := congrArg (Polynomial.eval (P1.node i)) (swapQ (affine h).2.2.2.1 z c)
  rw [eval_value] at hQ
  rw [hQ] at he
  exact (sub_eq_zero.mp he).symm
def skew (Q R : Form3) (z c w : K) :=
  value z Q * mix R c w - value c Q * mix R z w
theorem swap_cancel (a b c d e f : E) : a*(b*c+d*e)-d*(b*f+a*e) = b*(a*c-d*f) := by
  ring
theorem skew_site (h : Marked u f s P Q R) (hi : i ∈ active u f s) (z c w : K) :
    Polynomial.eval (P1.node i) (skew Q R z c w) =
      Polynomial.eval (P1.node i) (value w P) *
        (Polynomial.eval (P1.node i) (value z Q) * (u 0 i + c*u 1 i) -
         Polynomial.eval (P1.node i) (value c Q) * (u 0 i + z*u 1 i)) := by
  obtain ⟨t,ht,ht'⟩ := mem_biUnion.mp (show i ∈ s.biUnion (zeros u f) from hi)
  have he := h.marked t ht i ht'
  rw [skew,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,
     mix_site h he,mix_site h he]
  exact swap_cancel _ _ _ _ _ _
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem active_large (h : Marked u f s P Q R) : 237781 ≤ (active u f s).card := by
  by_contra! hn
  have hl := (spread_of_family h.family).at237780 s (Subset.refl _) (Nat.zero_le _) (by omega)
  exact (by decide : ¬133021931750570104 ≤ 120755205555423613) (h.large.trans hl)
theorem cross_cap (h : Marked u f s P Q R) (z c w y : K) :
    (value y P * skew Q R z c w).natDegree ≤ 199282 := by
  have hw := Cut.small_width h
  have ha (t : K) : (value t P).natDegree ≤ 22737 :=
    (value_degree _ _).trans ((le_max_left ..).trans hw)
  have hb (t : K) : (value t Q).natDegree ≤ 22737 :=
    (value_degree _ _).trans ((le_max_right ..).trans hw)
  have hc (t : K) : (mix R t w).natDegree ≤ 131071+22737 :=
    (value_degree _ _).trans ((pin_mono ..).trans (h.height.trans (Nat.add_le_add_left hw _)))
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ha y)
    ((Polynomial.natDegree_sub_le ..).trans
      (max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hb z) (hc c)))
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hb c) (hc z))))))
theorem cross (h : Marked u f s P Q R) (z c w y : K) :
    value y P * skew Q R z c w = value w P * skew Q R z c y := by
  by_contra hn
  have hd := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (cross_cap h z c w y) (cross_cap h z c y w))
  have hx : (active u f s).card ≤ 199282 := by
    refine le_trans ?_ hd
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr hn) P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,skew_site h hi,
      skew_site h hi,sub_eq_zero,mul_left_comm]
  exact (by decide : ¬237781 ≤ 199282) ((active_large h).trans hx)
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem numerator (h : Marked u f s P Q R) (hz : z ∈ s) (c : K) :
    value z Q * num f Q R z c =
      skew Q R z c z + value z P * (value c Q * f z) := by
  rw [num,swapQ (affine h).2.2.2.1,skew,mix_self,←h.law z hz,mix]
  ring
theorem exchange (h : Marked u f s P Q R) (hz : z ∈ s) (c w : K) :
    value z Q * (value w P * num f Q R z c) =
      value z P * (skew Q R z c w + value w P * (value c Q * f z)) := by
  rw [mul_left_comm,numerator h hz,mul_add,cross h,mul_left_comm (value w P) (value z P),
    ←mul_add]
theorem divide (h : Marked u f s P Q R) (hz : z ∈ s) (hc : Clear P Q z) (c w : K) :
    value z P ∣ value w P * num f Q R z c :=
  hc.rel.dvd_of_dvd_mul_left ⟨_,exchange h hz c w⟩
variable {L M U : Polynomial K}
theorem reweight (hl : L ≠ 0)
    (h₀ : ∀ i : I, Polynomial.eval (P1.node i) L ≠ 0)
    (w : I → K) (hd : U.natDegree ≤ 131071 + L.natDegree)
    (he : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) U = Polynomial.eval (P1.node i) L * w i)
    (hh : L ∣ M * U) :
    ∃ V : Polynomial K, V.natDegree ≤ 131071 + M.natDegree ∧
      (∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) V = Polynomial.eval (P1.node i) M * w i) ∧
      M * U = L * V := by
  obtain ⟨V,hv⟩ := hh
  refine ⟨V,?_,?_,hv⟩
  · by_cases hn : V = 0
    · simp [hn]
    have hh' : (L*V).natDegree ≤ M.natDegree + (131071+L.natDegree) := by
      rw [←hv]
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left hd _)
    rw [Polynomial.natDegree_mul hl hn] at hh'
    omega
  intro i hi
  apply mul_left_cancel₀ (h₀ i)
  rw [←Polynomial.eval_mul,←hv,Polynomial.eval_mul,he i hi,mul_left_comm]
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
def NoSites (L : Polynomial K) : Prop := ∀ i : I, Polynomial.eval (P1.node i) L ≠ 0
theorem common_denom (h : Marked u f s P Q R) (hz : z ∈ s) (hc : Clear P Q z)
    {M : Polynomial K} (hd : ∀ c, value z P ∣ M * num f Q R z c) :
    Nonempty (Lift u f z M) := by
  have hn : NoSites (value z P) := fun i => (hc.nonvanishing i).1
  let W := lift h hz hc.left
  have hv : value z P ∣ M * W.V := by
    change _ ∣ M * (num f Q R z 1 - num f Q R z 0)
    rw [mul_sub]
    exact dvd_sub (hd 1) (hd 0)
  obtain ⟨U,hu,hu',_⟩ := reweight hc.left.1 hn (u 0) W.left W.x (hd 0)
  obtain ⟨V,hv,hv',_⟩ := reweight hc.left.1 hn (u 1) W.right W.y hv
  exact ⟨⟨U,V,hu,hv,hu',hv'⟩⟩
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {L : Polynomial K} {w : K}
def Lift.read (W : Lift u f z L) (c : K) := W.U + Polynomial.C c * W.V
theorem Lift.cap (W : Lift u f z L) (c : K) :
    (W.read c).natDegree ≤ 131071 + L.natDegree :=
  (Polynomial.natDegree_add_le ..).trans (max_le W.left
    ((Polynomial.natDegree_C_mul_le ..).trans W.right))
theorem Lift.at_hit (W : Lift u f z L) (hi : i ∈ zeros u f z) (c : K) :
    Polynomial.eval (P1.node i) (W.read c) =
      Polynomial.eval (P1.node i) L * (u 0 i + c*u 1 i) := by
  rw [Lift.read,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,W.x i hi,W.y i hi,
    mul_left_comm c,mul_add]
theorem hit_ident (h : Family u f s) (hz : z ∈ s) {F G : Polynomial K}
    (hf : F.natDegree ≤ 176546) (hg : G.natDegree ≤ 176546)
    (he : ∀ i ∈ zeros u f z, Polynomial.eval (P1.node i) F = Polynomial.eval (P1.node i) G) :
    F = G := by
  by_contra hn
  have hx : (zeros u f z).card ≤ (F-G).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hn)
      P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,he i hi,sub_self]
  exact (by decide : ¬176547 ≤ 176546)
    ((h.mass z hz).trans (hx.trans ((Polynomial.natDegree_sub_le ..).trans (max_le hf hg))))
theorem Lift.self (W : Lift u f z L) (h : Family u f s) (hz : z ∈ s)
    (hd : L.natDegree ≤ 22737) : W.read z = L * f z := by
  apply hit_ident h hz ((W.cap z).trans ((Nat.add_le_add_left hd 131071).trans (by decide)))
    (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hd (Soft.poly_bound h z hz)).trans
      (by decide)))
  intro i hi
  have hf : Polynomial.eval (P1.node i) (f z) = u 0 i + z*u 1 i :=
    sub_eq_zero.mp (mem_filter.mp hi).2
  rw [W.at_hit hi,Polynomial.eval_mul,hf]
theorem Lift.distinct (W : Lift u f z L) (B : Lift u f w L) (h : Family u f s)
    (hz : z ∈ s) (hw : w ∈ s) (hl : L ≠ 0) (hn : NoSites L)
    (hd : L.natDegree ≤ 22737) (hu : W.U = B.U) (hv : W.V = B.V) : z = w := by
  by_contra he
  have ha := W.self h hz hd
  have hb := B.self h hw hd
  rw [Lift.read,←hu,←hv] at hb
  rw [Lift.read] at ha
  have dv : L ∣ W.V := by
    have hh : L ∣ Polynomial.C (z-w)*W.V := by
      rw [map_sub,sub_mul,←add_sub_add_left_eq_sub _ _ W.U,ha,hb,←mul_sub]
      exact dvd_mul_right _ _
    have hc := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he)).map Polynomial.C
    obtain ⟨d,hc'⟩ := (hc.dvd : Polynomial.C (z-w) ∣ 1)
    have hv' := dvd_mul_of_dvd_left hh d
    rwa [mul_right_comm,←hc',one_mul] at hv'
  have du : L ∣ W.U := by
    rw [←add_sub_cancel_right W.U (Polynomial.C z * W.V),ha]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right dv _)
  exact W.bad h hz hl (fun i _ => hn i) du dv
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K}
theorem smallP (h : Marked u f s P Q R) (c : K) : (value c P).natDegree ≤ 22737 :=
  (value_degree _ _).trans ((le_max_left ..).trans (Cut.small_width h))
theorem smallQ (h : Marked u f s P Q R) (c : K) : (value c Q).natDegree ≤ 22737 :=
  (value_degree _ _).trans ((le_max_right ..).trans (Cut.small_width h))
theorem skew_bound (h : Marked u f s P Q R) (c d w : K) :
    (skew Q R c d w).natDegree ≤ 176546 := by
  have hm (b : K) : (mix R b w).natDegree ≤ 131071+22737 :=
    (value_degree _ _).trans ((pin_mono ..).trans (h.height.trans
      (Nat.add_le_add_left (Cut.small_width h) _)))
  exact (Polynomial.natDegree_sub_le ..).trans
    ((max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (smallQ h c) (hm d)))
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (smallQ h d) (hm c)))).trans (by decide))
theorem Lift.skew_id (W : Lift u f z (value w P)) (h : Marked u f s P Q R)
    (hz : z ∈ s) (c d : K) :
    value c Q * W.read d - value d Q * W.read c = skew Q R c d w := by
  have hd (b : K) := (W.cap b).trans (Nat.add_le_add_left (smallP h w) _)
  apply hit_ident h.family hz ((Polynomial.natDegree_sub_le ..).trans
    ((max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (smallQ h c) (hd d)))
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (smallQ h d) (hd c)))).trans
      (by decide))) (skew_bound h c d w)
  intro i hi
  have ha : i ∈ active u f s := mem_biUnion.mpr ⟨z,hz,hi⟩
  rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,W.at_hit hi,W.at_hit hi,
    skew_site h ha,mul_sub,mul_left_comm (Polynomial.eval _ (value c Q)),
    mul_left_comm (Polynomial.eval _ (value d Q))]
theorem Lift.inject (W : Lift u f z (value w P)) (B : Lift u f y (value w P))
    (h : Marked u f s P Q R) (hw : Clear P Q w) (hz : z ∈ s) (hy : y ∈ s)
    (hc : value c Q ≠ 0) (he : W.read c = B.read c) : z = y := by
  have ht (d : K) : W.read d = B.read d := by
    apply mul_left_cancel₀ hc
    have hh := (W.skew_id h hz c d).trans (B.skew_id h hy c d).symm
    rw [he] at hh
    exact sub_left_inj.mp hh
  have ha : W.U = B.U := by simpa [Lift.read] using ht 0
  have hb : W.V = B.V := by simpa [Lift.read,ha] using ht 1
  exact W.distinct B h.family hz hy hw.left.1 (fun i => (hw.nonvanishing i).1)
    (smallP h w) ha hb
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem mix_flip (R : Form3) (z w : K) : mix R z w = value z (pin 2 (σ w) R) := by
  suffices hh : (value w).comp (pin 1 z) = (value z).comp (pin 2 (σ w)) by
    exact DFunLike.congr_fun hh R
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [value_C]
  intro j
  have h₁ : value z (MvPolynomial.X 1) = Polynomial.C z := value_X z 0
  have h₂ : value w (MvPolynomial.X 2) = Polynomial.C (σ w) := value_X w 1
  fin_cases j <;> simp [h₁,h₂,value_C,value_X0]
def other (f : Decoders) (P R : Form3) (z w : K) := mix R z w - value w P * f z
theorem other_hit (h : Marked u f s P Q R) (hz : z ∈ s) (hi : i ∈ zeros u f z) (w : K) :
    Polynomial.eval (P1.node i) (other f P R z w) =
      Polynomial.eval (P1.node i) (value z Q) * (u 0 i + w * u 1 i)^p := by
  have he : defect u P Q R i = 0 := h.marked z hz i hi
  have hf : Polynomial.eval (P1.node i) (f z) = u 0 i + z*u 1 i :=
    sub_eq_zero.mp (mem_filter.mp hi).2
  rw [other,Polynomial.eval_sub,Polynomial.eval_mul,mix_site h he,hf,add_sub_cancel_left]
theorem other_cap (h : Marked u f s P Q R) (hz : z ∈ s) (w : K) :
    (other f P R z w).natDegree ≤ 131071+22737 := by
  have hm : (mix R z w).natDegree ≤ 131071+22737 :=
    (value_degree _ _).trans ((pin_mono ..).trans (h.height.trans
      (Nat.add_le_add_left (Cut.small_width h) _)))
  apply (Polynomial.natDegree_sub_le ..).trans (max_le hm ?_)
  rw [add_comm]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (smallP h w)
    (Soft.poly_bound h.family z hz))
theorem eval_turn (i : I) (T : Polynomial K) : Polynomial.eval (P1.node i) (turn T) =
    σ (Polynomial.eval (P1.node i) T) := Soft.Twist.conjugate i T
theorem bridge (h : Marked u f s P Q R) (hz : z ∈ s) (w : K) :
    turn (value z P) * other f P R z w = value z Q * turn (num f Q R z w) := by
  have hn := (num_degree h hz w).trans (Nat.add_le_add_left
    ((le_max_left ..).trans (Cut.small_width h)) 131071)
  apply hit_ident h.family hz
    (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add
      ((turn_degree _).le.trans (smallP h z)) (other_cap h hz w)).trans (by decide)))
    (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (smallQ h z)
      ((turn_degree _).le.trans hn)).trans (by decide)))
  intro i hi
  rw [Polynomial.eval_mul,Polynomial.eval_mul,eval_turn,eval_turn,other_hit h hz hi,
    num_hit h hz hi,map_mul,mul_left_comm]
  rfl
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
def tax (P Q R : Form3) (z w : K) :=
  turn (value z P) * mix R z w - value z Q * turn (mix R w z)
theorem tax_id (h : Marked u f s P Q R) (hz : z ∈ s) (w : K) :
    tax P Q R z w = turn (value z P) * (value w P * f z) -
      value z Q * (turn (value w Q) * turn (primeMap f z)) := by
  have hh := bridge h hz w
  rw [other,num,swapQ (affine h).2.2.2.1,map_sub,map_mul,mul_sub,mul_sub] at hh
  rw [tax,mix,mix]
  rw [mix] at hh
  linear_combination hh
theorem priceP (h : Marked u f s P Q R) (t : Finset K) :
    Cost t 3 (funOf P) := by
  obtain ⟨ha,hb,_⟩ := affine h
  exact priced t _ (by omega)
theorem priceQ (h : Marked u f s P Q R) (t : Finset K) :
    Cost t 3 (funOf Q) := by
  obtain ⟨_,_,ha,hb,_⟩ := affine h
  exact priced t _ (by omega)
theorem price_tax (h : Marked u f s P Q R) (t : Finset K) (w : K) :
    Cost t 7 (fun z => tax P Q R z w) := by
  have hr := (affine h).2.2.2.2
  have hc : Cost t 4 (fun z => mix R z w) := by
    have ha := pin_mono 2 (σ w) R 1
    have hb := pin_mono 2 (σ w) R 2
    exact (priced t (pin 2 (σ w) R) (a:=4) (by omega)).congr (fun z _ => (mix_flip ..).symm)
  have hd : Cost t 4 (fun z => mix R w z) := by
    have ha := pin_mono 1 w R 1
    have hb := pin_mono 1 w R 2
    exact priced t (pin 1 w R) (by omega)
  exact ((priceP h t).turn.mul hc).sub ((priceQ h t).mul hd.turn)
def discrepancy (P Q : Form3) (w y : K) :=
  value w P * turn (value y Q) - value y P * turn (value w Q)
theorem fee (h : Marked u f s P Q R) (hz : z ∈ s) (w y : K) :
    tax P Q R z w * turn (value y Q) - tax P Q R z y * turn (value w Q) =
      (turn (value z P) * discrepancy P Q w y) * f z := by
  rw [tax_id h hz,tax_id h hz,discrepancy]
  ring
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem aligned (h : Marked u f s P Q R) (w y : K) :
    value w P * turn (value y Q) = value y P * turn (value w Q) := by
  by_contra hn
  have he : discrepancy P Q w y ≠ 0 := sub_ne_zero.mpr hn
  obtain ⟨t,ht,hh,hc⟩ := clean h
  let G : Decoders := fun z => turn (value z P) * discrepancy P Q w y
  have hg : ∀ z ∈ t, G z ≠ 0 := fun z hz =>
    mul_ne_zero (Polynomial.map_ne_zero (hc z hz).left.1) he
  have h₁ : Cost t 6 G := (priceP h t).turn.mul (Cost.const (a:=3) _)
  have h₂ : Cost t 7 (fun z => G z * f z) := by
    have ha := (price_tax h t w).mul (Cost.const (a:=0) (turn (value y Q)))
    have hb := (price_tax h t y).mul (Cost.const (a:=0) (turn (value w Q)))
    exact (ha.sub hb).congr (fun z hz => fee h (ht hz) w y)
  exact (show ¬117915795889157236 ≤ level by decide +kernel)
    (hh.trans (bound (h.family.sub ht) hg h₁ h₂))
variable {w y : K}
theorem node_twist_ring (a b c : K) :
    σ a * (a*b) + c * σ (a*b) = σ a * (a*b+c*b^p) := by
  rw [map_mul,mul_add,mul_left_comm c]
  rfl
theorem Lift.twisted (W : Lift u f z (value w P)) (h : Marked u f s P Q R) (hz : z ∈ s) :
    turn (value w P) * W.read w + value w Q * turn (W.read w) =
      turn (value w P) * value w R := by
  have hu := (W.cap w).trans (Nat.add_le_add_left (smallP h w) _)
  have hv := (value_degree w R).trans (h.height.trans (Nat.add_le_add_left (Cut.small_width h) _))
  have hp := (turn_degree _).le.trans (smallP h w)
  have hq := smallQ h w
  apply hit_ident h.family hz ((Polynomial.natDegree_add_le ..).trans
    ((max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hu))
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hq ((turn_degree _).le.trans hu)))).trans
      (by decide)))
    (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hp hv).trans (by decide)))
  intro i hi
  have he := mix_site h (h.marked z hz i hi) w w
  rw [mix_self] at he
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,
    eval_turn,eval_turn,W.at_hit hi,he]
  exact node_twist_ring _ _ _
theorem Lift.twisted_diff (W : Lift u f z (value w P)) (B : Lift u f y (value w P))
    (h : Marked u f s P Q R) (hz : z ∈ s) (hy : y ∈ s) :
    turn (value w P) * (W.read w - B.read w) =
      -value w Q * turn (W.read w - B.read w) := by
  rw [map_sub,mul_sub,mul_sub,neg_mul,neg_mul]
  linear_combination W.twisted h hz - B.twisted h hy
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem norm_product (x y : Polynomial K) (n : ℕ) :
    cycleProd (x*y) n = cycleProd x n * cycleProd y n := by
  induction n with
  | zero => simp [cycleProd]
  | succ n ih => rw [cycleProd,cycleProd,cycleProd,ih,map_mul];ring
theorem norm_rotate (x : Polynomial K) (n : ℕ) :
    x * cycleProd (turn x) n = cycleProd x n * turn^[n] x := by
  induction n with
  | zero => simp [cycleProd]
  | succ n ih =>
    rw [cycleProd,cycleProd,Function.iterate_succ_apply',
      ← map_mul,ih,map_mul,mul_assoc]
theorem norm_turn (x : Polynomial K) : cycleProd (turn x) 6 = cycleProd x 6 := by
  by_cases hx : x = 0
  · rw [hx,map_zero]
  apply mul_left_cancel₀ hx
  rw [norm_rotate,turn_six,mul_comm x (cycleProd ..)]
theorem norm_identity (h : Marked u f s P Q R) (z : K) :
    cycleProd (value z P) 6 = cycleProd (-value z Q) 6 := by
  obtain ⟨t,_,ht,hc⟩ := clean h
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide) ht)
  have he : value z P * turn (-value w Q) = value w P * turn (-value z Q) := by
    rw [map_neg,map_neg,mul_neg,mul_neg,aligned h z w]
  have hh := congrArg (fun y => cycleProd y 6) he
  rw [norm_product,norm_product,norm_turn,norm_turn,(hc w hw).same,
    mul_comm _ (cycleProd (-value z Q) 6)] at hh
  exact mul_right_cancel₀ (cycle_height (neg_ne_zero.mpr (hc w hw).right.1) 6).1 hh
end Koala73.Slices.Orbit
end
end
end GroupLegacyPart131

section GroupLegacyPart132
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {A B S T : Polynomial K}
structure Generator (A B S : Polynomial K) : Prop where
  live : A ≠ 0
  nonzero : S ≠ 0
  acts : A * S = B * turn S
  least : ∀ T : Polynomial K, T ≠ 0 → A * T = B * turn T → S.natDegree ≤ T.natDegree
theorem generator (ha : A ≠ 0) (ht : T ≠ 0) (he : A * T = B * turn T) :
    ∃ S, Generator A B S := by
  have hx : ∃ n : ℕ, ∃ U : Polynomial K, U ≠ 0 ∧ A * U = B * turn U ∧ U.natDegree = n :=
    ⟨_,T,ht,he,rfl⟩
  obtain ⟨S,hs,hb,hd⟩ := Nat.find_spec hx
  exact ⟨S,ha,hs,hb,fun U hu he => hd.le.trans (Nat.find_min' hx ⟨U,hu,he,rfl⟩)⟩
theorem Generator.ratio (g : Generator A B S) (he : A * T = B * turn T) :
    T * turn S = turn T * S := by
  apply mul_left_cancel₀ g.live
  rw [←mul_assoc,he,mul_left_comm A, g.acts,mul_assoc,mul_left_comm B]
theorem Generator.fixed (g : Generator A B S) (he : A * T = B * turn T) :
    σ (T.leadingCoeff / S.leadingCoeff) = T.leadingCoeff / S.leadingCoeff := by
  have hh := congrArg Polynomial.leadingCoeff (g.ratio he)
  change (T*S.map σ).leadingCoeff = (T.map σ *S).leadingCoeff at hh
  rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_map,Polynomial.leadingCoeff_map] at hh
  have hn := Polynomial.leadingCoeff_ne_zero.mpr g.nonzero
  rw [map_div₀,div_eq_div_iff ((map_ne_zero σ).mpr hn) hn]
  exact hh.symm
theorem Generator.sites (g : Generator A B S) : NoSites S := by
  intro i hi
  obtain ⟨U,hU⟩ := Polynomial.dvd_iff_isRoot.mpr (show S.IsRoot (P1.node i) from hi)
  let M := Polynomial.X - Polynomial.C (P1.node i)
  change S = M * U at hU
  have hm : M ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hf : turn M = M := by
    change (Polynomial.X - Polynomial.C (P1.node i)).map σ = _
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
      show σ (P1.node i) = P1.node i from FrobeniusLocator.Native.native_domain_fixed i]
  have he := g.acts
  rw [hU,map_mul,hf,mul_left_comm A,mul_left_comm B] at he
  have hu : U ≠ 0 := right_ne_zero_of_mul (hU ▸ g.nonzero : M * U ≠ 0)
  have hl := g.least U hu (mul_left_cancel₀ hm he)
  rw [hU,Polynomial.natDegree_mul hm hu,show M.natDegree = 1 from
    Polynomial.natDegree_X_sub_C _] at hl
  omega
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 145000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {A B S T : Polynomial K}
theorem Generator.peel (g : Generator A B S) (ht : T ≠ 0) (he : A * T = B * turn T) :
    ∃ M, turn M = M ∧ (T - S*M).degree < T.degree := by
  let c := T.leadingCoeff / S.leadingCoeff
  have hc : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ht)
    (Polynomial.leadingCoeff_ne_zero.mpr g.nonzero)
  let j := T.natDegree - S.natDegree
  let M := Polynomial.C c * Polynomial.X ^ j
  have hm : M ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
    (pow_ne_zero _ Polynomial.X_ne_zero)
  refine ⟨M,?_,Polynomial.degree_sub_lt_left ?_ ht ?_⟩
  · change (Polynomial.C c * Polynomial.X^j).map σ = _
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      show σ c = c from g.fixed he]
  · rw [Polynomial.degree_eq_natDegree ht,
      Polynomial.degree_eq_natDegree (mul_ne_zero g.nonzero hm),
      Polynomial.natDegree_mul g.nonzero hm,
      show M.natDegree = j from Polynomial.natDegree_C_mul_X_pow _ _ hc,
      Nat.add_sub_of_le (g.least T ht he)]
  · rw [Polynomial.leadingCoeff_mul,show M.leadingCoeff = c from
      Polynomial.leadingCoeff_C_mul_X_pow _ _,mul_div_cancel₀ _
        (Polynomial.leadingCoeff_ne_zero.mpr g.nonzero)]
theorem Generator.span (g : Generator A B S) (he : A * T = B * turn T) :
    ∃ N : Polynomial K, turn N = N ∧ T = S*N := by
  induction h : T.natDegree using Nat.strong_induction_on generalizing T with
  | ind n ih =>
  by_cases ht : T = 0
  · exact ⟨0,map_zero _,by rw [mul_zero,ht]⟩
  obtain ⟨M,hm,hd⟩ := g.peel ht he
  by_cases hr : T-S*M = 0
  · exact ⟨M,hm,sub_eq_zero.mp hr⟩
  have hh : A * (T-S*M) = B * turn (T-S*M) := by
    rw [mul_sub,map_sub,map_mul,hm,mul_sub,he,←mul_assoc A,g.acts,mul_assoc B (turn S) M]
  obtain ⟨N,hn,hN⟩ := ih (T-S*M).natDegree (((Polynomial.natDegree_lt_natDegree_iff hr).mpr hd).trans_eq h) hh rfl
  exact ⟨N+M,by rw [map_add,hn,hm],by rw [mul_add,←hN,sub_add_cancel]⟩
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w : K}
structure Tower (u : Words) (f : Decoders) (s t : Finset K) (P Q R : Form3) (w : K) where
  h : Marked u f s P Q R
  sub : t ⊆ s
  mass : 132973481616967378 ≤ t.card
  good : ∀ z ∈ t, Clear P Q z
  center : w ∈ t
  W : ∀ z ∈ t, Lift u f z (value w P)
namespace Tower
variable (T : Tower u f s t P Q R w) {y : K}
def base := T.W w T.center
def step (z : K) (hz : z ∈ t) := (T.W z hz).read w - T.base.read w
theorem inject (hz : z ∈ t) (hy : y ∈ t) (he : T.step z hz = T.step y hy) :
    z = y := by
  have hc := T.good w T.center
  exact (T.W z hz).inject (T.W y hy) T.h hc (T.sub hz) (T.sub hy)
    hc.right.1 (sub_left_inj.mp he)
theorem eqn (hz : z ∈ t) : turn (value w P) * T.step z hz =
    -value w Q * turn (T.step z hz) :=
  (T.W z hz).twisted_diff T.base T.h (T.sub hz) (T.sub T.center)
include T in
theorem scaled : ∃ S, Generator (turn (value w P)) (-value w Q) S := by
  have hh : 1 < t.card := lt_of_lt_of_le (by decide) T.mass
  obtain ⟨z,hz,y,hy,hne⟩ := one_lt_card.mp hh
  have hx : T.step z hz - T.step y hy ≠ 0 :=
    sub_ne_zero.mpr fun h => hne (T.inject hz hy h)
  apply generator (A:=turn (value w P)) (Polynomial.map_ne_zero (T.good w T.center).left.1) hx
  rw [map_sub,mul_sub,mul_sub,T.eqn hz,T.eqn hy]
theorem factor (hz : z ∈ t) (d : K) :
    value w Q * ((T.W z hz).read d - T.base.read d) = value d Q * T.step z hz := by
  have hx := ((T.W z hz).skew_id T.h (T.sub hz) w d).trans
    (T.base.skew_id T.h (T.sub T.center) w d).symm
  rw [step]
  linear_combination hx
end Tower
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w : K}
structure Descent (u : Words) (f : Decoders) (s t : Finset K) (P Q R : Form3) (w : K)
    extends Tower u f s t P Q R w where
  S : Polynomial K
  initial : Generator (turn (value w P)) (-value w Q) S
  g : Decoders
  fixed : ∀ z ∈ t, turn (g z) = g z
  split : ∀ z, ∀ hz : z ∈ t, toTower.step z hz = S * g z
theorem descend (T : Tower u f s t P Q R w) :
    Nonempty (Descent u f s t P Q R w) := by
  obtain ⟨S,hS⟩ := T.scaled
  have hx (z : K) (hz : z ∈ t) := hS.span (T.eqn hz)
  choose! g hg he using hx
  exact ⟨T,S,hS,g,hg,he⟩
namespace Descent
variable (T : Descent u f s t P Q R w) {y : K}
theorem inj : Set.InjOn T.g (t : Set K) := by
  intro a ha b hb he
  exact T.toTower.inject ha hb (by rw [T.split a ha,T.split b hb,he])
theorem degree (hz : z ∈ t) : (T.g z).natDegree ≤
    131071 + degreeOf 0 P - T.S.natDegree := by
  by_cases hg : T.g z = 0
  · simp [hg]
  have hd := (Polynomial.natDegree_sub_le ..).trans (max_le ((T.W z hz).cap w) (T.base.cap w))
  change (T.toTower.step z hz).natDegree ≤ _ at hd
  rw [T.split z hz,Polynomial.natDegree_mul T.initial.nonzero hg,(T.good w T.center).left.2] at hd
  omega
def received (i : I) : K :=
  (Polynomial.eval (P1.node i) (value w P)*(u 0 i + w*u 1 i) -
    Polynomial.eval (P1.node i) (T.base.read w)) / Polynomial.eval (P1.node i) T.S
theorem at_hit (hz : z ∈ t) (hi : i ∈ zeros u f z) :
    Polynomial.eval (P1.node i) (T.g z) = T.received i := by
  apply (eq_div_iff (T.initial.sites i)).mpr
  have hx := congrArg (Polynomial.eval (P1.node i)) (T.split z hz)
  rw [Tower.step,Polynomial.eval_sub,Polynomial.eval_mul,(T.W z hz).at_hit hi] at hx
  exact (mul_comm ..).trans hx.symm
def word (i : I) := if i ∈ active u f t then T.received i else 0
theorem hit (hz : z ∈ t) (hi : i ∈ zeros u f z) :
    Polynomial.eval (P1.node i) (T.g z) = T.word i := by
  rw [word,if_pos (show i ∈ active u f t from mem_biUnion.mpr ⟨z,hz,hi⟩)]
  exact T.at_hit hz hi
theorem prime (i : I) : σ (T.word i) = T.word i := by
  by_cases hi : i ∈ active u f t
  · obtain ⟨z,hz,hx⟩ := mem_biUnion.mp (show i ∈ t.biUnion (zeros u f) from hi)
    rw [←T.hit hz hx,←eval_turn,T.fixed z hz]
  rw [word,if_neg hi,map_zero]
end Descent
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w : K}
def marks (r : I → K) (H : Polynomial K) := univ.filter fun i =>
  Polynomial.eval (P1.node i) H = r i
structure Packet (r : I → K) (g : Decoders) (t : Finset K) (d : ℕ) : Prop where
  inj : Set.InjOn g (t : Set K)
  degree : ∀ z ∈ t, (g z).natDegree ≤ d
  mass : ∀ z ∈ t, 176547 ≤ (marks r (g z)).card
  large : 132973481616967378 ≤ t.card
structure Scalar (r : I → K) (g : Decoders) (t : Finset K) (d : ℕ) : Prop
    extends Packet r g t d where
  prime : ∀ i, σ (r i) = r i
  fixed : ∀ z ∈ t, turn (g z) = g z
theorem Descent.scalar (T : Descent u f s t P Q R w) :
    Scalar T.word T.g t (131071 + degreeOf 0 P - T.S.natDegree) := by
  refine ⟨⟨T.inj,fun _ hz => T.degree hz,?_,T.mass⟩,T.prime,T.fixed⟩
  intro z hz
  apply (T.h.family.mass z (T.sub hz)).trans
  exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ i,T.hit hz hi⟩)
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {L : Polynomial K}
theorem Lift.label (W : Lift u f z L) (h : Family u f s) (hz : z ∈ s)
    (hl : L ≠ 0) (hn : NoSites L) (hd : L.natDegree ≤ 22737) :
    L ∣ W.read c ↔ z = c := by
  have hx : L ∣ W.read z := by rw [W.self h hz hd];exact dvd_mul_right _ _
  refine ⟨fun hc => ?_,fun he => he ▸ hx⟩
  by_contra he
  have dv : L ∣ W.V := by
    have hh : L ∣ Polynomial.C (z-c)*W.V := by
      rw [map_sub,sub_mul,←add_sub_add_left_eq_sub _ _ W.U]
      exact dvd_sub hx hc
    have ht := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he)).map Polynomial.C
    obtain ⟨a,ha⟩ := (ht.dvd : Polynomial.C (z-c) ∣ 1)
    have hv := dvd_mul_of_dvd_left hh a
    rwa [mul_right_comm,←ha,one_mul] at hv
  have du : L ∣ W.U := by
    rw [←add_sub_cancel_right W.U (Polynomial.C z * W.V)]
    exact dvd_sub hx (dvd_mul_of_dvd_right dv _)
  exact W.bad h hz hl (fun i _ => hn i) du dv
namespace Descent
variable (T : Descent u f s t P Q R w)
theorem gap (hz : z ∈ t) (hy : y ∈ t) (c : K) :
    value w Q * ((T.W z hz).read c - (T.W y hy).read c) =
      value c Q * T.S * (T.g z - T.g y) := by
  have ha := T.toTower.factor hz c
  have hb := T.toTower.factor hy c
  rw [T.split z hz] at ha
  rw [T.split y hy] at hb
  linear_combination ha - hb
theorem pole (hz : z ∈ t) (hy : y ∈ t)
    (hd : value w P ∣ value y Q * T.S * (T.g z - T.g y)) : z = y := by
  have hc := T.good w T.center
  have hh := T.h.family
  have he := smallP T.h w
  rw [←T.gap hz hy y] at hd
  have hl := hc.rel.dvd_of_dvd_mul_left hd
  apply ((T.W z hz).label hh (T.sub hz) hc.left.1 (fun i => (hc.nonvanishing i).1) he).mp
  have ha : value w P ∣ (T.W y hy).read y := by
    rw [(T.W y hy).self hh (T.sub hy) he]
    exact dvd_mul_right _ _
  exact (sub_add_cancel _ _ : (T.W z hz).read y - (T.W y hy).read y +
    (T.W y hy).read y = _ ) ▸ dvd_add hl ha
end Descent
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y : K}
structure Conductor (T : Descent u f s t P Q R w) where
  H : Polynomial K
  L : Polynomial K
  U : Polynomial K
  nr : value w P = H * L
  dr : T.S = H * U
  rel : IsCoprime L U
theorem conductor (T : Descent u f s t P Q R w) : Nonempty (Conductor T) := by
  let H := EuclideanDomain.gcd (value w P) T.S
  obtain ⟨L,hL⟩ := EuclideanDomain.gcd_dvd_left (value w P) T.S
  obtain ⟨U,hU⟩ := EuclideanDomain.gcd_dvd_right (value w P) T.S
  change value w P = H * L at hL
  change T.S = H * U at hU
  have hn : H ≠ 0 := left_ne_zero_of_mul (hU ▸ T.initial.nonzero : H * U ≠ 0)
  refine ⟨H,L,U,hL,hU,?_⟩
  let A := EuclideanDomain.gcdA (value w P) T.S
  let B := EuclideanDomain.gcdB (value w P) T.S
  have he : H = value w P * A + T.S * B := EuclideanDomain.gcd_eq_gcd_ab _ _
  refine ⟨A,B,mul_left_cancel₀ hn ?_⟩
  rw [mul_one, mul_add, mul_comm A, mul_comm B, ←mul_assoc, ←mul_assoc H U,
    ←hL,←hU,←he]
namespace Conductor
variable {T : Descent u f s t P Q R w} (C : Conductor T)
theorem h_ne : C.H ≠ 0 := left_ne_zero_of_mul (C.dr ▸ T.initial.nonzero : C.H*C.U ≠ 0)
theorem u_ne : C.U ≠ 0 := right_ne_zero_of_mul (C.dr ▸ T.initial.nonzero : C.H*C.U ≠ 0)
theorem l_ne : C.L ≠ 0 := right_ne_zero_of_mul
  (C.nr ▸ (T.good w T.center).left.1 : C.H*C.L ≠ 0)
theorem eqn : turn C.L * (C.H * C.U) = -value w Q * turn C.U := by
  have he := T.initial.acts
  rw [C.nr,C.dr,map_mul,map_mul,mul_assoc,mul_left_comm (-value w Q)] at he
  exact mul_left_cancel₀ (show turn C.H ≠ 0 from Polynomial.map_ne_zero C.h_ne) he
theorem adj_dvd : turn C.L ∣ value w Q := by
  have hd : turn C.L ∣ -value w Q * turn C.U :=
    C.eqn ▸ dvd_mul_right (turn C.L) (C.H * C.U)
  exact dvd_neg.mp ((C.rel.map turn).dvd_of_dvd_mul_right hd)
theorem adj : IsCoprime C.L (turn C.L) :=
  ((T.good w T.center).rel.of_isCoprime_of_dvd_left (show C.L ∣ value w P from
    ⟨C.H,C.nr.trans (mul_comm ..)⟩)).of_isCoprime_of_dvd_right C.adj_dvd
theorem h_dvd : C.H ∣ turn C.U := by
  have hd : C.H ∣ value w Q * turn C.U := by
    rw [←dvd_neg,←neg_mul,←C.eqn]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact ((T.good w T.center).rel.of_isCoprime_of_dvd_left
    (show C.H ∣ value w P from ⟨C.L,C.nr⟩)).dvd_of_dvd_mul_left hd
end Conductor
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
namespace Conductor
variable {w y : K} {T : Descent u f s t P Q R w} (C : Conductor T)
theorem div_gap (hz : z ∈ t) (hy : y ∈ t) (c : K) :
    turn C.L ∣ value c Q * (T.g z - T.g y) := by
  have he := congrArg (fun x => x * turn C.U) (T.gap hz hy c)
  rw [mul_right_comm (value w Q), ←neg_neg (value w Q * _), ←neg_mul, ←C.eqn,
      C.dr] at he
  apply (C.rel.map turn).dvd_of_dvd_mul_right
  refine ⟨-((T.W z hz).read c - (T.W y hy).read c),?_⟩
  apply mul_left_cancel₀ (mul_ne_zero C.h_ne C.u_ne)
  linear_combination -he
theorem gap_unique (hz : z ∈ t) (hy : y ∈ t)
    (hd : C.L ∣ T.g z - T.g y) : z = y := by
  apply T.pole hz hy
  rw [C.nr,C.dr]
  obtain ⟨G,hG⟩ := hd
  rw [hG]
  exact ⟨value y Q * C.U * G,by ring⟩
theorem heightH : C.H.natDegree ≤ C.U.natDegree :=
  (Polynomial.natDegree_le_of_dvd C.h_dvd (Polynomial.map_ne_zero C.u_ne)).trans
    (turn_degree C.U).le
theorem size :
    degreeOf 0 P = C.H.natDegree + C.L.natDegree ∧
    T.S.natDegree = C.H.natDegree + C.U.natDegree := by
  constructor
  · rw [←(T.good w T.center).left.2,C.nr,Polynomial.natDegree_mul C.h_ne C.l_ne]
  rw [C.dr,Polynomial.natDegree_mul C.h_ne C.u_ne]
end Conductor
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y : K} {T : Descent u f s t P Q R w}
structure Kernel (C : Conductor T) where
  M : Polynomial K
  B : Polynomial K
  prod : C.L = M * B
  gap : ∀ z ∈ t, M ∣ T.g z - T.g w
  fixed : ∀ c : K, turn B ∣ value c Q
namespace Kernel
variable {C : Conductor T} (G : Kernel C)
theorem m_ne : G.M ≠ 0 :=
  left_ne_zero_of_mul (G.prod ▸ C.l_ne : G.M * G.B ≠ 0)
theorem b_ne : G.B ≠ 0 :=
  right_ne_zero_of_mul (G.prod ▸ C.l_ne : G.M * G.B ≠ 0)
theorem degreeB : 1 ≤ G.B.natDegree := by
  by_contra! hn
  have hh : IsUnit G.B := by
    rw [Polynomial.isUnit_iff_degree_eq_zero,Polynomial.degree_eq_natDegree G.b_ne,
      show G.B.natDegree = 0 by omega]
    rfl
  have hx : t.card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz y hy
    apply C.gap_unique hz hy
    rw [G.prod,←sub_sub_sub_cancel_right (T.g z) (T.g y) (T.g w)]
    have hd := mul_dvd_mul (dvd_refl G.M) (hh.dvd : G.B ∣ 1)
    rw [mul_one] at hd
    exact hd.trans (dvd_sub (G.gap z hz) (G.gap y hy))
  have he := T.mass
  omega
end Kernel
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y : K} {T : Descent u f s t P Q R w}
namespace Kernel
variable {C : Conductor T} (G : Kernel C)
theorem splitL : C.L.natDegree = G.M.natDegree + G.B.natDegree := by
  rw [G.prod,Polynomial.natDegree_mul G.m_ne G.b_ne]
theorem sites : NoSites G.M := by
  intro i
  have hh := ((T.good w T.center).nonvanishing i).1
  rw [C.nr,G.prod,Polynomial.eval_mul,Polynomial.eval_mul] at hh
  exact left_ne_zero_of_mul (right_ne_zero_of_mul hh)
theorem sep : IsCoprime G.M (turn G.M) := by
  have hd : G.M ∣ C.L := ⟨G.B,G.prod⟩
  exact (C.adj.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (map_dvd turn hd)
def loss := G.M * turn G.M
theorem loss_ne : G.loss ≠ 0 := mul_ne_zero G.m_ne (Polynomial.map_ne_zero G.m_ne)
theorem loss_sites : NoSites G.loss := by
  intro i
  rw [loss,Polynomial.eval_mul,eval_turn]
  exact mul_ne_zero (G.sites i) ((map_ne_zero σ).mpr (G.sites i))
theorem loss_degree : G.loss.natDegree = 2 * G.M.natDegree := by
  rw [loss,Polynomial.natDegree_mul G.m_ne (show turn G.M ≠ 0 from Polynomial.map_ne_zero G.m_ne),
    turn_degree,two_mul]
theorem loss_gap (hz : z ∈ t) : G.loss ∣ T.g z - T.g w := by
  have hh := map_dvd turn (G.gap z hz)
  rw [map_sub,T.fixed z hz,T.fixed w T.center] at hh
  exact G.sep.mul_dvd (G.gap z hz) hh
def fee := C.U.natDegree + G.M.natDegree
end Kernel
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y : K} {T : Descent u f s t P Q R w}
theorem Tower.uniform (T₀ : Tower u f s t P Q R w) (hz : z ∈ t) (c d : K) :
    value w P ∣ value c P * (T₀.W z hz).read d := by
  obtain ⟨L⟩ := common_denom T₀.h (T₀.sub hz) (T₀.good z hz)
    (fun a => divide T₀.h (T₀.sub hz) (T₀.good z hz) a c)
  have hd (a b : K) (V : Lift u f z (value b P)) :
      (value a P * V.read d).natDegree ≤ 176546 :=
    Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add (smallP T₀.h a)
        ((V.cap d).trans (Nat.add_le_add_left (smallP T₀.h b) 131071))).trans (by decide))
  refine ⟨L.read d,hit_ident T₀.h.family (T₀.sub hz) (hd c w _) (hd w c _) ?_⟩
  intro i hi
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Lift.at_hit _ hi,L.at_hit hi,mul_left_comm]
namespace Conductor
variable (C : Conductor T)
theorem div_left (hz : z ∈ t) (c : K) :
    C.L ∣ value c P * (T.g z - T.g w) := by
  have hv : value w P ∣ value c P * (T.S * (T.g z - T.g w)) := by
    rw [mul_sub,←T.split z hz,←T.split w T.center,Tower.step,Tower.step,
      sub_sub_sub_cancel_right,mul_sub]
    exact dvd_sub (T.toTower.uniform hz c w) (T.toTower.uniform T.center c w)
  rw [C.nr,C.dr,mul_assoc C.H,mul_left_comm (value c P),mul_left_comm (value c P) C.U] at hv
  exact C.rel.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left C.h_ne).mp hv)
theorem both : ∃ G : Kernel C, ∀ c : K, G.B ∣ value c P := by
  let U : Set (Polynomial K) := insert C.L {F | ∃ z ∈ t, F = T.g z - T.g w}
  let J := Ideal.span U
  let M := Submodule.IsPrincipal.generator J
  have hx (V : Polynomial K) (hV : V ∈ U) : M ∣ V :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp (Ideal.subset_span hV)
  obtain ⟨B,hB⟩ := hx C.L (Set.mem_insert ..)
  have hm : M ≠ 0 := left_ne_zero_of_mul (hB ▸ C.l_ne : M * B ≠ 0)
  have hdiv (psi : Polynomial K →+* Polynomial K) (N : Polynomial K)
      (hn : psi M ≠ 0) (hs : ∀ z ∈ t, psi C.L ∣ N * psi (T.g z - T.g w)) :
      psi B ∣ N := by
    have hstep (F : Polynomial K) (hF : F ∈ J) : psi C.L ∣ N * psi F := by
      induction hF using Submodule.span_induction with
      | mem V hv =>
        rcases Set.mem_insert_iff.mp hv with rfl | ⟨z,hz,rfl⟩
        · exact dvd_mul_left _ _
        exact hs z hz
      | zero => rw [map_zero,mul_zero];exact dvd_zero _
      | add x y _ _ hx hy => rw [map_add,mul_add];exact dvd_add hx hy
      | smul a x _ ih =>
        rw [smul_eq_mul,map_mul,mul_left_comm]
        exact dvd_mul_of_dvd_right ih _
    have hh := hstep M ((Submodule.IsPrincipal.mem_iff_generator_dvd J).mpr dvd_rfl)
    rw [hB,map_mul,mul_comm N] at hh
    exact (mul_dvd_mul_iff_left hn).mp hh
  have hr (c : K) : turn B ∣ value c Q := by
    refine hdiv turn (value c Q) (Polynomial.map_ne_zero hm) (fun z hz => ?_)
    rw [map_sub,T.fixed z hz,T.fixed w T.center]
    exact C.div_gap hz T.center c
  refine ⟨⟨M,B,hB,fun z hz => hx _ (Set.mem_insert_of_mem _ ⟨z,hz,rfl⟩),hr⟩,fun c => ?_⟩
  exact hdiv (RingHom.id _) _ hm (fun z hz => C.div_left hz c)
end Conductor
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem bdegree : G.B.natDegree ≤ 22737 := by
  have he := G.splitL
  have hs := C.size.1
  have hh := (le_max_left ..).trans (Cut.small_width T.h)
  omega
theorem b_sites : NoSites G.B := by
  intro i
  have hh := ((T.good w T.center).nonvanishing i).1
  rw [C.nr,G.prod,Polynomial.eval_mul,Polynomial.eval_mul] at hh
  exact right_ne_zero_of_mul (right_ne_zero_of_mul hh)
theorem b_sep : IsCoprime G.B (turn G.B) := by
  have hd : G.B ∣ C.L := ⟨G.M,G.prod.trans (mul_comm ..)⟩
  exact (C.adj.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (map_dvd turn hd)
end Kernel
end Koala73.Slices.Orbit
end
end
end GroupLegacyPart132
