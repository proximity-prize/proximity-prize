import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.ScalarSecant6407
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.DensityCover6407
set_option Elab.async false

-- merged module RegularMissResultant6407
section Merged_RegularMissResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RegularMissResultant

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation (priority := high) "X" => Polynomial.X

private def debit : Fin 7→ℕ := ![0,1,3,4,4,5,5]
private def credit : Fin 7→ℕ := ![3,4,4,5,4,5,5]

private theorem det_eight {R : Type*} [CommRing R] (M : Matrix (Fin 7) (Fin 7) R) (π : R)
    (entry : ∀ i j,π^(credit j-debit i)∣M i j) : π^8∣M.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have sumD : (∑ i : Fin 7,debit (σ i))=22 := by
    rw [Equiv.sum_comp]
    decide +kernel
  have sumC : (∑ i : Fin 7,credit i)=30 := by decide +kernel
  have per (i : Fin 7) : credit i≤debit (σ i)+(credit i-debit (σ i)) := by omega
  have tot := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => per i)
  rw [Finset.sum_add_distrib,sumC,sumD] at tot
  apply (pow_dvd_pow _ (show 8≤∑ i : Fin 7,(credit i-debit (σ i)) by omega)).trans
  rw [←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => entry (σ i) i)

noncomputable def quartic {R : Type*} [CommRing R] (a b c : R) : R[X] :=
  monomial 4 a+monomial 2 b+C c

noncomputable def cubic {R : Type*} [CommRing R] (d e f g : R) : R[X] :=
  monomial 3 d+monomial 2 e+monomial 1 f+C g

private def sylvesterForm {R : Type*} [CommRing R] (a b c d e f g : R) : Matrix (Fin 7) (Fin 7) R :=
  Matrix.of ![![g,0,0,0,c,0,0],
    ![f,g,0,0,0,c,0],
    ![e,f,g,0,b,0,c],
    ![d,e,f,g,0,b,0],
    ![0,d,e,f,a,0,b],
    ![0,0,d,e,0,a,0],
    ![0,0,0,d,0,0,a]]

private theorem sylvester_form {R : Type*} [CommRing R] (a b c d e f g : R) :
    Polynomial.sylvester (quartic a b c) (cubic d e f g) 4 3=sylvesterForm a b c d e f g := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Polynomial.sylvester,Fin.addCases,sylvesterForm,quartic,cubic,Finsupp.single_apply,
      Matrix.of_apply,Polynomial.coeff_monomial,Polynomial.coeff_C,Set.mem_Icc]

/-- Local high-order cubic–quartic bound. The proof works without normalization
or separability because each Sylvester term has at least eight orders. -/
theorem resultant_eight {R : Type*} [CommRing R] (π a b c d e f g : R)
    (β : π∣b) (γ : π^4∣c) (ε : π^2∣f) (κ : π^4∣g) :
    π^8∣(quartic a b c).resultant (cubic d e f g) 4 3 := by
  rw [Polynomial.resultant,sylvester_form]
  apply det_eight
  have weak {k l : ℕ} {z : R} (large : π^l∣z) (le : k≤l) : π^k∣z :=
    (pow_dvd_pow _ le).trans large
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [debit,credit,sylvesterForm,Matrix.of_apply] <;>
    first
    | exact γ
    | exact ε
    | exact κ
    | simpa only [pow_one] using β
    | exact weak (k:=2) γ (by decide)
    | exact weak (k:=3) κ (by decide)
    | simpa only [pow_one] using weak (k:=1) κ (by decide)
    | simpa only [pow_one] using weak (k:=1) ε (by decide)

theorem factor_resultant {R : Type*} [CommRing R] [Nontrivial R] (h v : R[X])
    (hd : h.natDegree≤4) (vd : v.natDegree≤3) :
    h.resultant (X*v) 4 5=(h.coeff 4)*(h.coeff 0)*(h.resultant v 4 3) := by
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le vd
  have dx : (X*v).natDegree≤1+v.natDegree := natDegree_mul_le.trans (Nat.add_le_add_right natDegree_X_le _)
  have hg := resultant_mul_right h (Polynomial.X : R[X]) v 4 hd
  simp only [natDegree_X] at hg
  have hx : h.resultant Polynomial.X 4 1=h.coeff 0 := by
    calc
      _ = h.resultant ((Polynomial.X : R[X])^(1:ℕ)) 4 1 := by rw [pow_one]
      _ = (-1:R)^(4*1:ℕ)*(h.coeff 0)^(1:ℕ) := resultant_X_pow_right h 4 1 hd
      _ = _ := by ring
  rw [hx] at hg
  calc
    _ = (h.coeff 4)^(l+1)*h.resultant (X*v) 4 (1+v.natDegree) := by
      have num : (5:ℕ)=(1+v.natDegree)+(l+1) := by omega
      conv_lhs => arg 4; rw [num]
      exact resultant_add_right_deg _ _ _ _ _ dx
    _ = _ := by
      have pad : h.resultant v 4 3=(h.coeff 4)^l*h.resultant v 4 v.natDegree := by
        conv_lhs => arg 4; rw [e]
        exact resultant_add_right_deg _ _ _ _ l le_rfl
      rw [pad,hg,pow_succ]
      ring

theorem padded_taylor {R : Type*} [CommRing R] (h g : R[X]) (p : R) (hd : h.natDegree=4)
    (gd : g.natDegree≤5) :
    (taylor p h).resultant (taylor p g) 4 5=h.resultant g 4 5 := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le gd
  have th : (taylor p h).natDegree=4 := (natDegree_taylor _ _).trans hd
  have tg : (taylor p g).natDegree=g.natDegree := natDegree_taylor _ _
  conv_lhs => arg 4; rw [e,←tg]
  conv_rhs => arg 4; rw [e]
  rw [resultant_add_right_deg _ _ _ _ k le_rfl,resultant_add_right_deg _ _ _ _ k le_rfl]
  have e1 : (taylor p h).coeff 4=h.coeff 4 := by
    calc
      _ = (taylor p h).leadingCoeff := by rw [←th,coeff_natDegree]
      _ = h.leadingCoeff := leadingCoeff_taylor _ _
      _ = _ := by rw [←coeff_natDegree,hd]
  rw [e1]
  have commute := resultant_taylor h g p
  rw [natDegree_taylor,natDegree_taylor,hd] at commute
  rw [tg,commute]


theorem regular_miss_order {K : Type*} [Field K]
    (x : K) (a c R : K[X]) (ha : a.eval x≠0) (hc : c.eval x≠0)
    (nz : R≠0) (p : (X-C x)^11∣a*c*R) : (X-C x)^11∣R := by
  have acn : a*c≠0 := mul_ne_zero (fun h => ha (by simp [h])) (fun h => hc (by simp [h]))
  have n : a*c*R≠0 := mul_ne_zero acn nz
  have t := (le_rootMultiplicity_iff n).mpr p
  rw [rootMultiplicity_mul n,rootMultiplicity_mul acn,rootMultiplicity_eq_zero ha,rootMultiplicity_eq_zero hc,
    zero_add,zero_add] at t
  exact (le_rootMultiplicity_iff nz).mp t

theorem regular_fit_low_order {K : Type*} [Field K]
    (x : K) (a c R : K[X]) (ha : a.eval x≠0) (hc : ¬(X-C x)^4∣c)
    (nz : R≠0) (p : (X-C x)^11∣a*c*R) : (X-C x)^8∣R := by
  have acn : a*c≠0 := mul_ne_zero (fun h => ha (by simp [h])) (fun h => hc (by simp [h]))
  have n : a*c*R≠0 := mul_ne_zero acn nz
  have t := (le_rootMultiplicity_iff n).mpr p
  rw [rootMultiplicity_mul n,rootMultiplicity_mul acn,rootMultiplicity_eq_zero ha,zero_add] at t
  have cbs : c.rootMultiplicity x<4 := Nat.lt_of_not_ge
    (fun e => hc ((le_rootMultiplicity_iff (right_ne_zero_of_mul acn)).mp e))
  exact (le_rootMultiplicity_iff nz).mp (by omega)

theorem count_orders {K I : Type*} [Field K] [DecidableEq I]
    (x : I↪K) (R : K[X]) (nz : R≠0) (sites hits : Finset I) (W : ℕ)
    (degree : R.natDegree≤7*W-19*1048575+3)
    (fit : ∀ i∈sites,i∈hits → (X-C (x i))^8∣R)
    (miss : ∀ i∈sites,i∉hits → (X-C (x i))^11∣R) :
    11*sites.card-3*(sites∩hits).card≤7*W-19*1048575+3 := by
  let e (i : I) := if i∈hits then 8 else 11
  have root (i : I) (hi : i∈sites) : (X-C (x i))^(e i)∣R := by
    by_cases h : i∈hits
    · simpa only [e,ite_eq_left h] using fit i hi h
    · simpa only [e,ite_eq_right h] using miss i hi h
  have total := (B6407Table4Common.sum_ord_le_natDegree_of_dvd sites x x.injective R nz e root).trans degree
  have sum : (∑ i∈sites,e i)=11*sites.card-3*(sites∩hits).card := by
    have e' (i : I) : e i=(if i∈hits then 8 else 0)+(if i∉hits then 11 else 0) := by
      by_cases h : i∈hits <;> simp [e,h]
    have es : sites.filter (·∈hits)=sites∩hits := by ext i; simp
    have ms : sites.filter (·∉hits)=sites\hits := by ext i; simp
    have ec : (∑ _i∈sites∩hits,(8:ℕ))=(sites∩hits).card*8 := by simp
    have mc : (∑ _i∈sites\hits,(11:ℕ))=(sites\hits).card*11 := by simp
    simp only [e',Finset.sum_add_distrib,←Finset.sum_filter,es,ms,ec,mc]
    have card := Finset.card_sdiff_add_card_inter sites hits
    omega
  rwa [sum] at total

theorem uniform_scalar_contradiction (W u : ℕ) (w : W≤5506192) (u_cap : u≤1482749)
    (inequality : 11*2097152-3*u≤7*W-19*1048575+3) : False := by omega

end ProximityPrize.SubmissionBinaryLower.B6407RegularMissResultant

end Merged_RegularMissResultant6407

-- merged module RegularMissNative6407
section Merged_RegularMissNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RegularMissNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6401KerD2 B6407Table4Common
open B6407RegularMissResultant
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem char_add (p : K[X]) : p+p=0 := CharTwo.add_self_eq_zero p

private theorem derivative_twice (p : K[X]) : p.derivative.derivative=0 := by
  apply Polynomial.ext
  intro n
  rw [coeff_derivative,coeff_derivative,coeff_zero]
  rw [Nat.cast_add,Nat.cast_one]
  by_cases o : n%2=0
  · have eq : n=2*(n/2) := by omega
    have hn : (n:K)=0 := by
      have h := congrArg (fun a : ℕ => (a:K)) eq
      push_cast at h
      simpa only [CharTwo.two_eq_zero,zero_mul] using h
    have hz : (n:K)+1+1=0 := by
      rw [hn,zero_add]
      exact CharTwo.add_self_eq_zero (1:K)
    rw [hz,mul_zero,zero_mul]
  · have eq : n+1=2*(n/2+1) := by omega
    have hz : (n:K)+1=0 := by
      have h := congrArg (fun a : ℕ => (a:K)) eq
      push_cast at h
      simpa only [CharTwo.two_eq_zero,zero_mul] using h
    rw [hz,mul_zero]

private theorem quartic_shape (D : KerD45Data) : D.f1=quartic (D.gj 2) (D.gj 1) (D.gj 0) := by
  rw [D.f1_eq_sum,Fin.sum_univ_three,quartic]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,Nat.mul_zero,Nat.mul_one,
    pow_zero,mul_one,map_zero,←C_mul_X_pow_eq_monomial]
  ring

private theorem translate_even_quartic {F : Type*} [CommRing F] [CharP F 2] (a b c p : F) :
    taylor p (quartic a b c)=quartic a b ((quartic a b c).eval p) := by
  have sq : ((X : F[X])+C p)^2=X^2+C (p^2) := by
    rw [add_pow_char (p:=2),map_pow (Polynomial.C : F→+*F[X]) p 2]
  have four : ((X : F[X])+C p)^4=X^4+C (p^4) := by
    have h := add_pow_char_pow (p:=2) (n:=2) (X : F[X]) (C p)
    simpa only [show (2:ℕ)^2=4 by decide,←map_pow (Polynomial.C : F→+*F[X])] using h
  simp only [quartic,map_add,taylor_monomial,taylor_C,eval_add,eval_monomial,eval_C,sq,four]
  simp only [←C_mul_X_pow_eq_monomial,map_add,map_mul]
  ring

private theorem translated_quartic (D : KerD45Data) :
    taylor D.P D.f1=quartic (D.gj 2) (D.gj 1) (D.f1.eval D.P) := by
  rw [quartic_shape D]
  exact translate_even_quartic _ _ _ _

private theorem taylor_coeff_sum {R : Type*} [CommRing R] (p : R[X]) (x : R) (n k : ℕ)
    (d : p.natDegree<n) :
    (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)) := by
  nth_rw 1 [p.as_sum_range' n d]
  simp only [map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]

private theorem f0_degree (D : KerD45Data) (even : (D.gj 2).derivative=0) : D.f0.natDegree≤4 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases eq_or_ne j 5 with eq|ne
  · subst j
    have l := D.f0_coeff_odd 2
    change D.f0.coeff 5=(D.Bj 2).comp (X^2) at l
    rw [l,←derivative_even_odd_char2 (D.Cj 2) (D.Bj 2)]
    exact even
  · exact coeff_eq_zero_of_natDegree_lt (D.f0_natDegree_le.trans_lt (by omega))

noncomputable def H (D : KerD45Data) : BiPoly K := taylor D.P D.f1
noncomputable def G (D : KerD45Data) : BiPoly K := taylor D.P (D.f0+C D.P.derivative*D.f1)
noncomputable def V (D : KerD45Data) : BiPoly K := (G D).divX
noncomputable def R (D : KerD45Data) : K[X] := (H D).resultant (V D) 4 3

private theorem g_base_degree (D : KerD45Data) (even : (D.gj 2).derivative=0) :
    (D.f0+C D.P.derivative*D.f1).natDegree≤4 :=
  (natDegree_add_le _ _).trans (max_le (f0_degree D even)
    (natDegree_mul_le.trans (by rw [natDegree_C,zero_add,D.f1_natDegree_eq])))

private theorem v_degree (D : KerD45Data) (even : (D.gj 2).derivative=0) : (V D).natDegree≤3 := by
  rw [V,natDegree_divX_eq_natDegree_tsub_one,G,natDegree_taylor]
  exact Nat.sub_le_sub_right (g_base_degree D even) 1

private theorem translated_constant_zero {F : Type*} [Field F] [CharP F 2] (Q : ContactPoly F)
    (linear : Q.natDegree≤1) (P : F[X]) (on : evalContact Q P=0) :
    (taylor P (Q.coeff 0+C P.derivative*Q.coeff 1)).coeff 0=0 := by
  rw [B6407ScalarSecant.eval_linear Q linear P] at on
  rw [taylor_coeff_zero,eval_add,eval_mul,eval_C,mul_comm P.derivative]
  exact on

private theorem g_factor (D : KerD45Data) (linear : D.F.natDegree≤1) : G D=X*V D := by
  have hroot : evalContact D.F D.P=0 := by
    unfold KerD45Data.F
    exact D.hFvan
  have e : (G D).coeff 0=0 := by
    simpa only [G,KerD45Data.f0,KerD45Data.f1] using translated_constant_zero D.F linear D.P hroot
  simpa only [V,e,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add (G D)).symm

private theorem f1_C_degree (D : KerD45Data) : (H D).natDegree=4 :=
  (natDegree_taylor _ _).trans D.f1_natDegree_eq

private theorem factor_identity (D : KerD45Data) (linear : D.F.natDegree≤1) (even : (D.gj 2).derivative=0) :
    D.ResY=(D.gj 2)*(D.f1.eval D.P)*R D := by
  have trans : (H D).resultant (G D) 4 5 =
      D.f1.resultant (D.f0+C D.P.derivative*D.f1) 4 5 :=
    padded_taylor _ _ _ D.f1_natDegree_eq ((g_base_degree D even).trans (by decide))
  have add : D.f1.resultant (D.f0+C D.P.derivative*D.f1) 4 5 = D.f1.resultant D.f0 4 5 := by
    rw [mul_comm (C D.P.derivative)]
    exact resultant_add_mul_right _ _ _ _ _ (by rw [natDegree_C]; decide) D.f1_natDegree_eq.le
  have sym : D.f1.resultant D.f0 4 5=D.ResY := by
    unfold KerD45Data.ResY
    rw [resultant_comm D.f1 D.f0]
    rw [show (-1:K[X])^(4*5:ℕ)=1 by ring,one_mul]
  have a : (H D).coeff 4=D.gj 2 := by
    rw [H,translated_quartic D]
    simp [quartic,Polynomial.coeff_monomial,Finsupp.single_apply]
  have c : (H D).coeff 0=D.f1.eval D.P := taylor_coeff_zero _ _
  rw [←sym,←add,←trans,g_factor D linear,factor_resultant _ _ (f1_C_degree D).le (v_degree D even),a,c,R]

private theorem translated_linear_derivative {F : Type*} [Field F] [CharP F 2]
    (Q : ContactPoly F) (linear : Q.natDegree≤1) (inv : contactDeriv Q=0) (P : F[X]) :
    (taylor P (Q.coeff 0+C P.derivative*Q.coeff 1)).coeff 1=((Q.coeff 1).eval P).derivative := by
  obtain ⟨h,g⟩ := B6407ScalarSecant.contact_coefficients Q linear inv
  rw [taylor_coeff_one,derivative_add,derivative_C_mul,h,mul_zero,add_zero,g]
  exact (derivative_eval_of_derivative_eq_zero (Q.coeff 1) P h).symm

private theorem v_constant (D : KerD45Data) (linear : D.F.natDegree≤1) (inv : contactDeriv D.F=0) :
    (V D).coeff 0=(D.f1.eval D.P).derivative := by
  rw [V,coeff_divX,G]
  simpa only [KerD45Data.f0,KerD45Data.f1] using translated_linear_derivative D.F linear inv D.P

private theorem taylor_degree4_second {F : Type*} [CommRing F] [CharP F 2] (p : F[X]) (x : F)
    (deg : p.natDegree≤4) : (taylor x p).coeff 2=p.coeff 2+p.coeff 3*x := by
  have three : (3:F)=1 := by linear_combination (CharP.cast_eq_zero F 2)
  have six : (6:F)=0 := by linear_combination 3*(CharP.cast_eq_zero F 2)
  rw [taylor_coeff_sum p x 5 2 (deg.trans_lt (by decide))]
  norm_num [Finset.sum_range_succ]
  simp only [show Nat.choose 3 2=3 by decide +kernel,show Nat.choose 4 2=6 by decide +kernel,
    Nat.cast_ofNat,three,six,mul_one,mul_zero,add_zero]

private theorem v_linear_square (D : KerD45Data) (even : (D.gj 2).derivative=0) :
    ((V D).coeff 1).derivative=0 := by
  have e : (V D).coeff 1 = D.f0.coeff 2 + D.f0.coeff 3*D.P+D.P.derivative*(D.gj 1) := by
    rw [V,coeff_divX,G,taylor_degree4_second _ _ (g_base_degree D even)]
    have b : D.f1.coeff 2=D.gj 1 := D.f1_coeff_even 1
    simp only [coeff_add,coeff_C_mul,b,D.f1_coeff_odd 3 (by decide),mul_zero,add_zero]
    abel
  have dd : (D.f0.coeff 2).derivative=0 := by
    rw [show D.f0.coeff 2=(D.Pj 1).comp (X^2) from D.f0_coeff_even 1,derivative_comp_X_sq_char2]
  have d3 : (D.f0.coeff 3).derivative=0 := by
    rw [show D.f0.coeff 3=(D.Bj 1).comp (X^2) from D.f0_coeff_odd 1,derivative_comp_X_sq_char2]
  have g : (D.gj 1).derivative=D.f0.coeff 3 := by
    rw [KerD45Data.gj,derivative_even_odd_char2]
    exact (D.f0_coeff_odd 1).symm
  rw [e,derivative_add,derivative_add,derivative_mul,derivative_mul,dd,d3,derivative_twice,g]
  simpa only [zero_add,zero_mul,mul_comm D.P.derivative] using char_add (D.f0.coeff 3*D.P.derivative)

private theorem coeff_weight {w W : ℕ} {p : BiPoly K} (hw : wdegBi w p≤W)
    (j : ℕ) (ne : p.coeff j≠0) : (p.coeff j).natDegree+j*w≤W := by
  exact (wdegBi_le_iff w W p).mp hw j _ (leadingCoeff_ne_zero.mpr ne)

private theorem taylor_weight {w W : ℕ} {p : BiPoly K} (hw : wdegBi w p≤W)
    (P : K[X]) (cap : P.natDegree≤w) :
    wdegBi w (taylor P p)≤W := by
  rw [wdegBi_le_iff]
  intro j i ne
  rw [taylor_coeff_sum p P _ j (Nat.lt_succ_self p.natDegree),Polynomial.finsetSum_coeff] at ne
  obtain ⟨k,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  let v := p.coeff k*(P^(k-j)*(k.choose j:K[X]))
  have nzv : v.coeff i≠0 := nz
  have n1 : p.coeff k≠0 := by intro z; exact nz (by rw [z,zero_mul,coeff_zero])
  have low : j≤k := by
    by_contra h
    exact nz (by rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h),Nat.cast_zero,mul_zero,mul_zero,coeff_zero])
  have vv : v.natDegree≤(p.coeff k).natDegree+(k-j)*w := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add_left
    apply natDegree_mul_le.trans
    have n0 : (k.choose j:K[X]).natDegree=0 := by rw [←C_eq_natCast,natDegree_C]
    rw [n0,add_zero]
    exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ cap)
  have a := (le_natDegree_of_ne_zero nzv).trans vv
  have b := coeff_weight hw k n1
  have c : (k-j)*w+j*w=k*w := by rw [←Nat.add_mul,Nat.sub_add_cancel low]
  omega

private theorem input_weight (D : KerD45Data) (wgt : wdeg wY D.F≤D.W_F) :
    wdegBi wY (D.f0+C D.P.derivative*D.f1)≤D.W_F := by
  have f0 : wdegBi wY D.f0≤D.W_F := by simpa only [KerD45Data.f0,zero_mul,Nat.sub_zero] using wdegBi_coeff_le wgt 0
  have f1 : wdegBi wY D.f1≤D.W_F-(wY-1) := by
    simpa only [KerD45Data.f1,one_mul] using wdegBi_coeff_le wgt 1
  have cdeg : D.P.derivative.natDegree≤wY-1 := (natDegree_derivative_le _).trans (Nat.sub_le_sub_right D.hPdeg _)
  rw [wdegBi_le_iff]
  intro j i he
  by_cases h : (D.f0.coeff j).coeff i=0
  · rw [coeff_add,coeff_C_mul] at he
    rw [coeff_add,h,zero_add] at he
    have n : D.f1.coeff j≠0 := by intro z; exact he (by simp [z])
    have degree := (le_natDegree_of_ne_zero he).trans
      (natDegree_mul_le.trans (Nat.add_le_add_right cdeg (D.f1.coeff j).natDegree))
    have w := coeff_weight f1 j n
    have base : wY-1≤D.W_F := by have a := D.hWF_lo; have w : wY=1048575 := rfl; omega
    omega
  · exact (wdegBi_le_iff _ _ _).mp f0 j i h

theorem degree_bound (D : KerD45Data) (wgt : wdeg wY D.F≤D.W_F)
    (even : (D.gj 2).derivative=0) : (R D).natDegree≤7*D.W_F-19*1048575+3 := by
  have hw : wdegBi wY (H D)≤D.W_F-(wY-1) := by
    apply taylor_weight _ D.P D.hPdeg
    simpa only [KerD45Data.f1,one_mul] using wdegBi_coeff_le wgt 1
  have gw : wdegBi wY (G D)≤D.W_F := taylor_weight (input_weight D wgt) D.P D.hPdeg
  have vw : wdegBi wY (V D)≤D.W_F-wY := by
    rw [wdegBi_le_iff]
    intro j i ne
    rw [V,coeff_divX] at ne
    have v := (wdegBi_le_iff wY D.W_F _).mp gw (j+1) i ne
    rw [Nat.add_mul,one_mul] at v
    omega
  have upper := natDegree_resultant_le_wdegBi wY (D.W_F-(wY-1)) (D.W_F-wY)
    4 3 (H D) (V D) hw vw (f1_C_degree D).le (v_degree D even)
  have large := D.hWF_lo
  have wy : wY=1048575 := rfl
  have u : (R D).natDegree≤_ := upper
  omega

private theorem fibre_coeff (p : BiPoly K) (x y : K) (j : ℕ) :
    (((shiftBi x y p).coeff j).coeff 0)=(taylor y (p.map (evalRingHom x))).coeff j := by
  have hom : (evalRingHom (0:K)).comp (compRingHom (C x+X))=evalRingHom x := by
    apply RingHom.ext
    intro p
    simp [eval_comp]
  have eq : (shiftBi x y p).map (evalRingHom 0)=taylor y (p.map (evalRingHom x)) := by
    unfold shiftBi
    rw [Polynomial.map_comp,map_map,hom]
    simp [taylor_apply,add_comm]
  have h := congrArg (fun g : K[X] => g.coeff j) eq
  simpa only [coeff_map,Polynomial.coe_evalRingHom,coeff_zero_eq_eval_zero] using h

private theorem native_fibre_zero (D : KerD45Data) (i : I) (two : D.k i=2) (j : ℕ) (sm : j<3) :
    (taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff j=0 ∧
      (taylor (D.y i) (D.f1.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff j=0 := by
  obtain ⟨a,b⟩ := D.local_biMult_f0_f1 i
  have lt : 0+j<2*D.k i-1 := by rw [two]; omega
  exact ⟨(fibre_coeff _ _ _ _).symm ▸ a 0 j lt,(fibre_coeff _ _ _ _).symm ▸ b 0 j lt⟩

private theorem linear_root (D : KerD45Data) (i : I) (two : D.k i=2)
    (fit : D.P.eval (BinaryIRSProfile.domain i)=D.y i) :
    ((V D).coeff 1).eval (BinaryIRSProfile.domain i)=0 := by
  let x := BinaryIRSProfile.domain i
  have ⟨g,h⟩ := native_fibre_zero D i two 2 (by decide)
  change D.P.eval x=D.y i at fit
  have ex : ((G D).map (evalRingHom x)).coeff 2=0 := by
    rw [G,Polynomial.map_taylor,Polynomial.coe_evalRingHom,fit]
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.coe_evalRingHom,
      map_add,taylor_mul,taylor_C,coeff_add,coeff_C_mul]
    rw [g,h,mul_zero,add_zero]
  rw [V,coeff_divX]
  simpa only [coeff_map,Polynomial.coe_evalRingHom] using ex

private theorem fibre_middle (D : KerD45Data) (i : I) (two : D.k i=2) :
    (D.gj 1).eval (BinaryIRSProfile.domain i)=0 := by
  let x := BinaryIRSProfile.domain i
  let F := D.f1.map (evalRingHom x)
  have deg : F.natDegree<5 := natDegree_map_le.trans_lt (D.f1_natDegree_eq.trans_lt (by decide))
  have h := (native_fibre_zero D i two 2 (by decide)).2
  change (taylor (D.y i) F).coeff 2=0 at h
  rw [taylor_coeff_sum F (D.y i) 5 2 deg] at h
  have six : (6:K)=0 := by linear_combination 3*(CharP.cast_eq_zero K 2)
  norm_num [Finset.sum_range_succ,F,coeff_map,Polynomial.coe_evalRingHom] at h
  rw [D.f1_coeff_odd 3 (by decide),eval_zero,zero_mul,add_zero,show Nat.choose 4 2=6 by decide +kernel,Nat.cast_ofNat,six,mul_zero,mul_zero,add_zero] at h
  exact (D.f1_coeff_even 1) ▸ h

private theorem f1_at_fibre (D : KerD45Data) (x t : K) :
    ((D.f1.map (evalRingHom x)).eval t) =
      (D.gj 2).eval x*t^4+(D.gj 1).eval x*t^2+(D.gj 0).eval x := by
  rw [quartic_shape D]
  simp only [quartic,Polynomial.map_add,Polynomial.map_monomial,Polynomial.map_C,
    Polynomial.coe_evalRingHom,eval_add,eval_monomial,eval_C]

private theorem regular_denominator (D : KerD45Data) (i : I) (two : D.k i=2)
    (regular : (D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
    (miss : D.P.eval (BinaryIRSProfile.domain i)≠D.y i) :
    (D.f1.eval D.P).eval (BinaryIRSProfile.domain i)≠0 := by
  intro zero
  let x := BinaryIRSProfile.domain i
  let F := D.f1.map (evalRingHom x)
  have mid := fibre_middle D i two
  have y0 := (native_fibre_zero D i two 0 (by decide)).2
  rw [taylor_coeff_zero,f1_at_fibre,mid,zero_mul,add_zero] at y0
  have atP : F.eval (D.P.eval x)=0 :=
    (Polynomial.eval_map_apply (p:=D.f1) (evalRingHom x) D.P).trans zero
  change (D.f1.map (evalRingHom x)).eval (D.P.eval x)=0 at atP
  rw [f1_at_fibre,mid,zero_mul,add_zero] at atP
  have e : (D.gj 2).eval x*((D.P.eval x)^4-(D.y i)^4)=0 := by linear_combination atP-y0
  have ep : (D.P.eval x-D.y i)^4=0 := by
    rw [show (4:ℕ)=2^2 by decide,sub_pow_char_pow]
    exact (mul_eq_zero.mp e).resolve_left regular
  exact miss (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ep))

private theorem derivative_four {p : K[X]} (x : K) (d : (X-C x)^4∣p) : (X-C x)^4∣p.derivative := by
  obtain ⟨v,hv⟩ := d
  rw [hv,derivative_mul,derivative_pow]
  have c4 : (4:K)=0 := by linear_combination 2*(CharP.cast_eq_zero K 2)
  rw [show ((4:ℕ):K)=0 from c4,Polynomial.C_0,zero_mul,zero_mul,zero_mul,zero_add]
  exact dvd_mul_right _ _

private theorem linear_square_order (D : KerD45Data) (even : (D.gj 2).derivative=0)
    (i : I) (two : D.k i=2) (fit : D.P.eval (BinaryIRSProfile.domain i)=D.y i) :
    (X-C (BinaryIRSProfile.domain i))^2∣(V D).coeff 1 := by
  obtain ⟨p,eq⟩ := (derivative_eq_zero_iff_sq _).mp (v_linear_square D even)
  have h := linear_root D i two fit
  rw [eq,eval_pow] at h
  rw [eq]
  exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (eq_zero_of_pow_eq_zero h)) 2

private theorem cubic_shape {F : Type*} [CommRing F] (p : F[X]) (cap : p.natDegree≤3) :
    p=cubic (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) := by
  nth_rw 1 [p.as_sum_range' 4 (cap.trans_lt (by decide))]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,cubic,monomial_zero_left]
  abel

private theorem v_shape (D : KerD45Data) (even : (D.gj 2).derivative=0) :
    V D=cubic ((V D).coeff 3) ((V D).coeff 2) ((V D).coeff 1) ((V D).coeff 0) :=
  cubic_shape _ (v_degree D even)

private theorem fit_high_order (D : KerD45Data) (linear : D.F.natDegree≤1) (inv : contactDeriv D.F=0)
    (even : (D.gj 2).derivative=0) (i : I) (two : D.k i=2)
    (fit : D.P.eval (BinaryIRSProfile.domain i)=D.y i)
    (hc : (X-C (BinaryIRSProfile.domain i))^4∣D.f1.eval D.P) :
    (X-C (BinaryIRSProfile.domain i))^8∣R D := by
  let x := BinaryIRSProfile.domain i
  have hb : (X-C x)∣D.gj 1 := dvd_iff_isRoot.mpr (fibre_middle D i two)
  have hv : (X-C x)^4∣(V D).coeff 0 := by
    rw [v_constant D linear inv]
    exact derivative_four x hc
  change (X-C x)^8∣(H D).resultant (V D) 4 3
  rw [H,translated_quartic D,v_shape D even]
  exact resultant_eight _ _ _ _ _ _ _ _ hb hc (linear_square_order D even i two fit) hv

/-- The native regular-site inequality when the quartic leading coefficient
has zero spatial derivative. The chosen regular sites may be an arbitrary subset. -/
theorem regular_bound (D : KerD45Data) (linear : D.F.natDegree≤1) (inv : contactDeriv D.F=0)
    (wgt : wdeg wY D.F≤D.W_F) (even : (D.gj 2).derivative=0) (S : Finset I)
    (two : ∀ i∈S,D.k i=2) (regular : ∀ i∈S,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0) :
    let fits := Finset.univ.filter fun i : I => D.P.eval (BinaryIRSProfile.domain i)=D.y i
    11*S.card-3*(S∩fits).card≤7*D.W_F-19*1048575+3 := by
  classical
  let fits := Finset.univ.filter fun i : I => D.P.eval (BinaryIRSProfile.domain i)=D.y i
  have eq := factor_identity D linear even
  have nz : R D≠0 := by
    intro z
    apply D.ResY_ne_zero
    rw [eq,z,mul_zero]
  have old (i : I) (hi : i∈S) :
      (X-C (BinaryIRSProfile.domain i))^11∣(D.gj 2)*(D.f1.eval D.P)*R D := by
    rw [←eq]
    simpa only [two i hi,KerD45Data.resOrdU0,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,
      ↓reduceIte] using D.pow_dvd_ResY_U0 i
  apply count_orders BinaryIRSProfile.domain (R D) nz S fits D.W_F (degree_bound D wgt even)
  · intro i hi yes
    by_cases hp : (X-C (BinaryIRSProfile.domain i))^4∣D.f1.eval D.P
    · exact fit_high_order D linear inv even i (two i hi) (Finset.mem_filter.mp yes).2 hp
    · exact regular_fit_low_order _ _ _ _ (regular i hi) hp nz (old i hi)
  · intro i hi no
    have nf : D.P.eval (BinaryIRSProfile.domain i)≠D.y i := fun h =>
      no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact regular_miss_order _ _ _ _ (regular i hi) (regular_denominator D i (two i hi) (regular i hi) nf) nz (old i hi)

theorem uniform_excluded (D : KerD45Data) (linear : D.F.natDegree≤1) (inv : contactDeriv D.F=0)
    (wgt : wdeg wY D.F≤D.W_F) (even : (D.gj 2).derivative=0)
    (two : ∀ i,D.k i=2) (regular : ∀ i,(D.gj 2).eval (BinaryIRSProfile.domain i)≠0)
    (wf : D.W_F≤5506192)
    (cap : (Finset.univ.filter fun i : I => D.P.eval (BinaryIRSProfile.domain i)=D.y i).card≤1482749) :
    False := by
  have h := regular_bound D linear inv wgt even Finset.univ (fun i _ => two i) (fun i _ => regular i)
  simp only [Finset.card_univ,BinaryLargeGap.index_card,Finset.univ_inter] at h
  exact uniform_scalar_contradiction _ _ wf cap h

end ProximityPrize.SubmissionBinaryLower.B6407RegularMissNative

end Merged_RegularMissNative6407
