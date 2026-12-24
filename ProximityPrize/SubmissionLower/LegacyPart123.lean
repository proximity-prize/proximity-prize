-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart122
import Mathlib.RingTheory.MvPolynomial.Basic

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
