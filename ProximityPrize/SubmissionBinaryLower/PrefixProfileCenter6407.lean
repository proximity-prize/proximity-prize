import ProximityPrize.SubmissionBinaryLower.SphericalBound6407
set_option Elab.async false

-- merged module PrefixProfileSphere6407
section Merged_PrefixProfileSphere6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open B6407SphericalTensor
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {I U : Type*} [Fintype I] [Fintype U] [DecidableEq I]

private noncomputable def profilePolynomial (z : ℝ) : ℝ := (z-1)*z^2*(z+17/10)^2

private noncomputable def c4 : ℝ := 12/5
private noncomputable def c3 (d : ℝ) : ℝ := -(51/100)+10*d/(d+6)
private noncomputable def c2 (d : ℝ) : ℝ := -(289/100)+c4*(6*d/(d+4))
private noncomputable def c1 (d : ℝ) : ℝ := c3 d*(3*d/(d+2))-15*d^2/((d+6)*(d+4))
private noncomputable def c0 (d : ℝ) : ℝ := c2 d-c4*(3*d^2/((d+4)*(d+2)))

private theorem profile_expansion (d z : ℝ) :
    profilePolynomial z=g5 d z+c4*g4 d z+c3 d*g3 d z+c2 d*g2 z+c1 d*z+c0 d := by
  unfold profilePolynomial g2 g3 g4 g5 c0 c1 c2 c3 c4
  ring

private theorem profile_coeffs (d : ℝ) (large : 2097152≤d) :
    0≤c4 ∧ 0≤c3 d ∧ 0≤c2 d ∧ 0≤c1 d ∧ (2:ℝ)≤c0 d := by
  have rat (i : ℝ) (i0 : 0 ≤ i) (hi : i≤6) :
      (999997:ℝ)/1000000≤d/(d+i) ∧ d/(d+i)≤1 := by
    have pos : 0<d+i := by linarith
    constructor
    · apply (le_div_iff₀ pos).mpr
      linarith
    · apply (div_le_iff₀ pos).mpr
      linarith
  have r2 := rat 2 (by norm_num) (by norm_num)
  have r4 := rat 4 (by norm_num) (by norm_num)
  have r6 := rat 6 (by norm_num) (by norm_num)
  have phys (a b : ℝ) (p : a≤1) (q : b≤1) (bn : 0≤b) : a*b≤1 :=
    (mul_le_mul_of_nonneg_right p bn).trans (by simpa using q)
  have c3lo : (948:ℝ)/100≤c3 d := by
    unfold c3
    rw [mul_div_assoc]
    linarith [r6.1]
  have c2lo : (11509:ℝ)/1000≤c2 d := by
    unfold c2 c4
    rw [mul_div_assoc]
    linarith [r4.1]
  have e (a b : ℝ) : d^2/((d+a)*(d+b))=(d/(d+a))*(d/(d+b)) := by
    rw [div_mul_div_comm,pow_two]
  have h64 : d^2/((d+6)*(d+4))≤1 := by
    rw [e]
    exact phys _ _ r6.2 r4.2 (by linarith [r4.1])
  have h42 : d^2/((d+4)*(d+2))≤1 := by
    rw [e]
    exact phys _ _ r4.2 r2.2 (by linarith [r2.1])
  refine ⟨by norm_num [c4],by linarith,by linarith,?_,?_⟩
  · unfold c1
    rw [mul_div_assoc, mul_div_assoc]
    have lower : (948:ℝ)/100*(3*(999:ℝ)/1000)≤c3 d*(3*(d/(d+2))) := by
      apply mul_le_mul c3lo (by linarith [r2.1]) (by norm_num) (by linarith)
    linarith
  · unfold c0 c4
    rw [mul_div_assoc]
    linarith

private theorem profile_diag (q B : ℝ) (qlo : (1:ℝ)≤q) (qhi : q+17/10≤B) :
    profilePolynomial q≤B^5 := by
  unfold profilePolynomial
  have q0 : 0≤q := by linarith
  have B0 : 0≤B := by linarith
  have h₁ : q-1≤B := by linarith
  have h₂ : q^2≤B^2 := pow_le_pow_left₀ q0 (by linarith) 2
  have h₃ : (q+17/10)^2≤B^2 := pow_le_pow_left₀ (by linarith) qhi 2
  have a := mul_le_mul h₁ h₂ (sq_nonneg _) B0
  have b := mul_le_mul a h₃ (sq_nonneg _) (mul_nonneg B0 (sq_nonneg B))
  exact b.trans_eq (by ring)

private theorem sphere_bound_of_diag (x : U→I→ℝ) (unit : ∀ u,dot (x u) (x u)=1)
    (large : 2097152≤Fintype.card I) (B : ℝ)
    (diag : Real.sqrt (Fintype.card I)+17/10≤B)
    (pair : ∀ u v,u≠v → Real.sqrt (Fintype.card I)*dot (x u) (x v)≤1)
    (cap : ℕ) (priceCap : B^5/(2:ℝ)≤cap) : Fintype.card U≤cap := by
  let d : ℝ := Fintype.card I
  let q := Real.sqrt d
  let z (u v : U) := q*dot (x u) (x v)
  have dl : (2097152:ℝ)≤d := by dsimp only [d]; exact_mod_cast large
  have dp : 0<d := by linarith
  have qp : 0≤q := Real.sqrt_nonneg _
  have q2 : q^2=d := Real.sq_sqrt dp.le
  have qlo : (1:ℝ)≤q := by nlinarith
  obtain ⟨a1,a2,a3,a4,a5⟩ := scaledMoments x unit q qp q2 dp
  obtain ⟨b4,b3,b2,b1,b0⟩ := profile_coeffs d dl
  have lower : c0 d*(Fintype.card U:ℝ)^2≤∑ u,∑ v,profilePolynomial (z u v) := by
    simp_rw [profile_expansion d,Finset.sum_add_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have m1 := mul_nonneg b1 a1
    have m2 := mul_nonneg b2 a2
    have m3 := mul_nonneg b3 a3
    have m4 := mul_nonneg b4 a4
    nlinarith [a5]
  have row (u : U) : (∑ v,profilePolynomial (z u v))≤B^5 := by
    calc
      _ ≤ ∑ v : U,if v=u then B^5 else 0 := by
        apply Finset.sum_le_sum
        intro v _
        by_cases h : v=u
        · subst v
          simpa [z,unit u] using profile_diag q B qlo diag
        · rw [if_neg h]
          unfold profilePolynomial
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pair _ _ (Ne.symm h))) (sq_nonneg _))
            (sq_nonneg _)
      _ = _ := by simp
  have up : (∑ u,∑ v,profilePolynomial (z u v))≤(Fintype.card U:ℝ)*B^5 := by
    exact (Finset.sum_le_sum fun u _ => row u).trans_eq (by simp)
  by_cases hU : Fintype.card U=0
  · simp [hU]
  have lp := lower.trans up
  have count : (0:ℝ)<Fintype.card U := by exact_mod_cast Nat.pos_of_ne_zero hU
  have hmul : (Fintype.card U:ℝ)*(c0 d*Fintype.card U)≤(Fintype.card U:ℝ)*B^5 := by
    simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using lp
  have linear := (mul_le_mul_iff_right₀ count).mp hmul
  have price : (2:ℝ)*Fintype.card U≤B^5 :=
    (mul_le_mul_of_nonneg_right b0 count.le).trans linear
  have exactBound : (Fintype.card U:ℝ)≤cap := by
    calc
      _ ≤ B^5/(2:ℝ) := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rwa [mul_comm])
      _ ≤ _ := priceCap
  exact_mod_cast exactBound

theorem profile_sphere_bound (x : U→I→ℝ) (unit : ∀ u,dot (x u) (x u)=1)
    (lower : 2097152≤Fintype.card I) (upper : Fintype.card I≤2500000)
    (pair : ∀ u v,u≠v → Real.sqrt (Fintype.card I)*dot (x u) (x v)≤1) :
    Fintype.card U≤19248242900000000 := by
  apply sphere_bound_of_diag x unit lower 1584 _ pair _ (by norm_num)
  have dh : (Fintype.card I:ℝ)≤2500000 := by exact_mod_cast upper
  have q0 := Real.sqrt_nonneg (Fintype.card I:ℝ)
  have q2 := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))
  nlinarith

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixProfileSphere6407

-- merged module PrefixProfileGram6407
section Merged_PrefixProfileGram6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open B6407SphericalTensor
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {I U : Type*} [Fintype I] [Fintype U] [DecidableEq I]

private theorem totalDot_nonnegative (x : U→I→ℝ) :
    0≤∑ u,∑ v,dot (x u) (x v) := by
  unfold dot
  rw [Finset.sum_comm]
  have e (v : U) : (∑ u,∑ i,x u i*x v i)=∑ i,∑ u,x u i*x v i := Finset.sum_comm
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i _
  simp_rw [←Finset.sum_mul,←Finset.mul_sum,←pow_two]
  exact sq_nonneg _

private theorem negative_overlap (x : U→I→ℝ)
    (norm : ∀ u,dot (x u) (x u)≤900000000)
    (pair : ∀ u v,u≠v → dot (x u) (x v)≤-246) :
    Fintype.card U≤4000000 := by
  classical
  have rows (u : U) : (∑ v,dot (x u) (x v))≤900000000-246*((Fintype.card U:ℝ)-1) := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ u)]
    have b : (∑ v∈Finset.univ.erase u,dot (x u) (x v))≤∑ v∈Finset.univ.erase u,(-246:ℝ) := by
      apply Finset.sum_le_sum
      intro v hv
      exact pair _ _ (Ne.symm (Finset.mem_erase.mp hv).1)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ,Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨u⟩),Nat.cast_one] at b
    linarith [norm u]
  have bound := totalDot_nonnegative x |>.trans (Finset.sum_le_sum fun u _ => rows u)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
  by_contra! big
  have cb : (4000000:ℝ)<Fintype.card U := by exact_mod_cast big
  have no : 900000000-246*((Fintype.card U:ℝ)-1)<0 := by linarith
  exact (not_lt_of_ge bound) (mul_neg_of_pos_of_neg (by linarith) no)

/-- Count any centered incidence realization supplied by the nonuniform
profile geometry. A nonpositive overlap needs no uniform norm lower bound. -/
theorem profile_gram_count (x : U→I→ℝ) (B : ℝ)
    (big : 2097152≤Fintype.card I) (small : Fintype.card I≤100000000)
    (nPos : ∀ u,0<dot (x u) (x u))
    (nLow : 0<B → ∀ u,(433374:ℝ)≤dot (x u) (x u))
    (nHigh : ∀ u,dot (x u) (x u)≤9*(Fintype.card I:ℝ))
    (overlap : ∀ u v,u≠v → dot (x u) (x v)≤B)
    (a : B≤458)
    (b : B+((Fintype.card I:ℝ)-2359047)/200≤458) :
    Fintype.card U≤19248242900000000 := by
  let n (u : U) := Real.sqrt (dot (x u) (x u))
  let u (v : U) (i : I) := x v i/n v
  have np (v : U) : 0<n v := Real.sqrt_pos.mpr (nPos v)
  have dotnorm (v w : U) : dot (u v) (u w)=dot (x v) (x w)/(n v*n w) := by
    simp only [dot,u,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_inv]
    ring
  have unit (v : U) : dot (u v) (u v)=1 := by
    rw [dotnorm,←pow_two]
    change dot (x v) (x v)/(Real.sqrt (dot (x v) (x v)))^2=1
    rw [Real.sq_sqrt (nPos v).le,div_self (nPos v).ne']
  have ratio (D K M : ℝ) (db : Real.sqrt (Fintype.card I)≤D)
      (Kpos : 0<K) (limit : 0≤M) (bl : B≤K) (cap : D*K/433374≤M)
      (v w : U) (ne : v≠w) :
      Real.sqrt (Fintype.card I)*dot (u v) (u w)≤M := by
    rw [dotnorm]
    have pos : 0<n v*n w := mul_pos (np v) (np w)
    by_cases ep : 0<B
    · have lo (a : U) : Real.sqrt (433374:ℝ)≤n a := Real.sqrt_le_sqrt (nLow ep a)
      have dd : (433374:ℝ)≤n v*n w := by
        have e := mul_le_mul (lo v) (lo w) (Real.sqrt_nonneg _) (np v).le
        rwa [←pow_two,Real.sq_sqrt (by norm_num)] at e
      have L : dot (x v) (x w)/(n v*n w)≤K/433374 := by
        apply (div_le_div_iff₀ pos (by norm_num)).mpr
        exact (mul_le_mul_of_nonneg_right ((overlap v w ne).trans bl) (by norm_num)).trans
          (mul_le_mul_of_nonneg_left dd Kpos.le)
      exact ((mul_le_mul_of_nonneg_left L (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right db (div_nonneg Kpos.le (by norm_num)))).trans
          (by simpa only [mul_div_assoc] using cap)
    · have z := div_nonpos_of_nonpos_of_nonneg ((overlap v w ne).trans (le_of_not_gt ep)) pos.le
      exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) z).trans limit
  by_cases d1 : Fintype.card I≤2400000
  · have f : Real.sqrt (Fintype.card I)≤1550 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
      exact_mod_cast (show Fintype.card I≤1550^2 by omega)
    exact (finiteSphere_prefix_bound u unit big (d1.trans (by decide))
      (ratio 1550 458 (33/20) f (by norm_num) (by norm_num) a (by norm_num))).trans (by decide)
  · by_cases d2 : Fintype.card I≤2500000
    · have h : (2400000:ℝ)<Fintype.card I := by exact_mod_cast lt_of_not_ge d1
      have z : B≤254 := by linarith
      have f : Real.sqrt (Fintype.card I)≤1582 := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
        exact_mod_cast (show Fintype.card I≤1582^2 by omega)
      exact profile_sphere_bound u unit big d2
        (ratio 1582 254 1 f (by norm_num) (by norm_num) z (by norm_num))
    · have h : (2500000:ℝ)<Fintype.card I := by exact_mod_cast lt_of_not_ge d2
      have z : B≤-246 := by linarith
      have hi : (Fintype.card I:ℝ)≤100000000 := by exact_mod_cast small
      exact (negative_overlap x (fun v => (nHigh v).trans (by linarith))
        (fun v w ne => (overlap v w ne).trans z)).trans (by decide)

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixProfileGram6407

-- merged module PrefixProfileCenter6407
section Merged_PrefixProfileCenter6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open B6407SphericalTensor
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {I U : Type*} [Fintype I] [Fintype U] [DecidableEq I]

theorem centered_gram (x y c : I→ℝ) :
    dot (x-c) (y-c)=dot x y-dot x c-dot y c+dot c c := by
  unfold dot
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

theorem optimized_center_adjustment (c a : I→ℝ) (μ ν : ℝ) (positive : 0<dot a a) :
    let δ := (ν-dot c a)/(dot a a)
    let c' : I→ℝ := fun i => c i+δ*a i
    (-2)*(μ+δ*ν)+dot c' c' =
      (-2)*μ+dot c c-(ν-dot c a)^2/(dot a a) := by
  intro δ c'
  have sq : dot c' c'=dot c c+2*δ*dot c a+δ^2*dot a a := by
    unfold dot
    simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [c']
    ring
  rw [sq]
  dsimp only [δ]
  field_simp [positive.ne']
  ring


/-- The priced Gram count from the common center statistic, exact fit
shell, and the two certified affine upper bounds. -/
theorem count_from_common_center (raw : U→I→ℝ) (c : I→ℝ)
    (fits : U→ℕ) (μ β : ℝ)
    (big : 2097152≤Fintype.card I) (dim : Fintype.card I≤100000000)
    (beta : 0≤β ∧ β≤1)
    (shell : ∀ u,1482269≤fits u ∧ fits u≤1482749)
    (raw01 : ∀ u j,raw u j=0 ∨ raw u j=1)
    (center : ∀ j,|c j|≤2)
    (distinct : ∀ u,∃ i,raw u i≠c i)
    (base_norm : ∀ u,(fits u:ℝ)≤dot (raw u) (raw u))
    (base_pair : ∀ u v,u≠v → dot (raw u) (raw v)≤1048575)
    (cross : ∀ u,dot (raw u) c=μ+β*((fits u:ℝ)-1482269))
    (price : 1048575-2*μ+dot c c≤458)
    (priceD : 1048575-2*μ+dot c c+((Fintype.card I:ℝ)-2359047)/200≤458) :
    Fintype.card U≤19248242900000000 := by
  let y (u : U) : I→ℝ := raw u-c
  let B := 1048575-2*μ+dot c c
  have hi (u : U) : dot (y u) (y u)≤9*(Fintype.card I:ℝ) := by
    unfold dot
    calc
      _ ≤ ∑ _ : I,(9:ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have cp := abs_le.mp (center j)
        have h : |y u j|≤3 := by
          apply abs_le.mpr
          change -3≤raw u j-c j ∧ raw u j-c j≤3
          rcases raw01 u j with e | e <;> rw [e] <;>
            constructor <;> linarith only [cp.1,cp.2]
        have m := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs,pow_two] at m
        norm_num at m
        exact m
      _ = _ := by simp [mul_comm]
  have pos (u : U) : 0<dot (y u) (y u) := by
    obtain ⟨i,ne⟩ := distinct u
    have g : y u i≠0 := sub_ne_zero.mpr ne
    unfold dot
    have I := Finset.single_le_sum
      (f := fun j => y u j*y u j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact (mul_self_pos.mpr g).trans_le I
  have lo (ub : 0<B) (u : U) : (433374:ℝ)≤dot (y u) (y u) := by
    have lo : (1482269:ℝ)≤fits u := by exact_mod_cast (shell u).1
    have up : (fits u:ℝ)≤1482749 := by exact_mod_cast (shell u).2
    have z := mul_nonneg (sub_nonneg.mpr beta.2) (sub_nonneg.mpr lo)
    change 0<1048575-2*μ+dot c c at ub
    unfold y
    rw [centered_gram,cross]
    nlinarith only [z,ub,up,base_norm u]
  have pair (u v : U) (ne : u≠v) : dot (y u) (y v)≤B := by
    have loU : (1482269:ℝ)≤fits u := by exact_mod_cast (shell u).1
    have loV : (1482269:ℝ)≤fits v := by exact_mod_cast (shell v).1
    have un := mul_nonneg beta.1 (sub_nonneg.mpr loU)
    have vn := mul_nonneg beta.1 (sub_nonneg.mpr loV)
    unfold y B
    rw [centered_gram,cross,cross]
    linarith only [un,vn,base_pair u v ne]
  exact profile_gram_count y B big dim pos lo hi pair price priceD

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixProfileCenter6407
