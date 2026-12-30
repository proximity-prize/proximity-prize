-- Ported from Harry0597 (65f503b22)
import ProximityPrize.SubmissionLower.ContactComplete
import Mathlib.Algebra.MvPolynomial.Funext
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 800000

noncomputable section
namespace Koala29.Contact.Polar
open Polynomial
open scoped Polynomial

variable {K : Type} [Field K]
abbrev R (K : Type) [Field K] := Polynomial (Polynomial K)

def t (K : Type) [Field K] : R K := C X
def dilate (e : ℕ) (f : R K) := f.comp (C (X^e)*X)

variable {e s q : ℕ} {P Q : R K}

theorem undo (hdeg : P.natDegree ≤ q)
    (hv : t K ^ (e*q+1) ∣ dilate e P) : t K ∣ P := by
  unfold t at *
  rw [← map_pow] at hv
  rw [C_dvd_iff_dvd_coeff] at hv ⊢
  intro i
  by_cases h : q < i
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]
    exact dvd_zero _
  have hm := Nat.mul_le_mul_left e (show i ≤ q by omega)
  have ha := X_pow_dvd_iff.mp (hv i) (e*i) (by omega)
  rw [dilate,comp_C_mul_X_coeff,← pow_mul,coeff_mul_X_pow',if_pos le_rfl,tsub_self] at ha
  exact X_dvd_iff.mpr ha

theorem zero_at (h : t K ∣ P) (u : K) : (P.eval (C u)).eval 0 = 0 := by
  obtain ⟨w,rfl⟩ := h
  simp [t]

def sample (e : ℕ) (P Q : R K) (v : R K) :=
  dilate e P + (t K)^(e-1)*(X+t K*v)*dilate e Q

theorem diff (he : 0 < e) (P Q : R K) :
    sample e P Q 1 - sample e P Q 0 = t K ^ e * dilate e Q := by
  have hx : t K ^ e = t K ^ (e-1) * t K := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  rw [hx]
  unfold sample
  ring

theorem recover (he : 0 < e) (P Q : R K) :
    t K * sample e P Q 0 - X*(sample e P Q 1-sample e P Q 0) =
    t K * dilate e P := by
  rw [diff he]
  have hx : t K ^ e = t K ^ (e-1) * t K := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  rw [hx]
  unfold sample
  ring

theorem zero_Q (he : 0 < e) (hq : 0 < q)
    (hdeg : Q.natDegree ≤ q-1)
    (h0 : t K ^ s ∣ sample e P Q 0)
    (h1 : t K ^ s ∣ sample e P Q 1)
    (hs : e*q < s) : t K ∣ Q := by
  have hc : t K ^ (e*q+1) ∣ sample e P Q 1-sample e P Q 0 :=
    dvd_trans (pow_dvd_pow _ hs) (dvd_sub h1 h0)
  have hx : e*q+1=e+(e*(q-1)+1) := by rw [Nat.mul_sub,mul_one];have := Nat.le_mul_of_pos_right e hq;omega
  rw [diff he,hx,pow_add] at hc
  exact undo hdeg ((mul_dvd_mul_iff_left (pow_ne_zero e (by simp [t] : t K ≠ 0))).mp hc)

theorem zero_P (he : 0 < e)
    (hdeg : P.natDegree ≤ q)
    (h0 : t K ^ s ∣ sample e P Q 0)
    (h1 : t K ^ s ∣ sample e P Q 1)
    (hs : e*q+1 < s) : t K ∣ P := by
  have hc : t K ^ (e*q+1+1) ∣ t K * sample e P Q 0-X*(sample e P Q 1-sample e P Q 0) :=
    dvd_trans (pow_dvd_pow _ hs) (dvd_sub (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right (dvd_sub h1 h0) _))
  rw [recover he,pow_succ'] at hc
  exact undo hdeg ((mul_dvd_mul_iff_left (by simp [t] : t K ≠ 0)).mp hc)

end Koala29.Contact.Polar
end

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Polar
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {e H q s : ℕ}

structure Frame (K : Type) [Field K] where
  x : K[X]
  N : K[X]
  D : K[X]
  W : K[X]
  a : K
  b : K

def cc (a : K) : R K := C (C a)
def test (a b : K) (v : R K) : Space K →+* R K :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (C.comp C) ![X,v,cc a,cc b]) (t K)

@[simp] theorem test_x (a b : K) (v : R K) :
    test a b v X = t K := by simp [test]

@[simp] theorem test_var (a b : K) (v : R K) (i : Fin 4) :
    test a b v (C (var K i)) = (![X,v,cc a,cc b] : Fin 4 → R K) i := by
  simp [test,var]

theorem test_smul (a b c : K) (v : R K) (G : Space K) :
    test a b v (c • G) = cc c * test a b v G := by
  rw [Algebra.smul_def,map_mul]
  have h : algebraMap K (Space K) c = C (MvPolynomial.C c) := rfl
  rw [h]
  simp [test,cc]

structure Frame.Fixed (f : Frame K) (p : Center K) : Prop where
  x : ∀ v, test f.a f.b v p.x = C f.x
  N : ∀ v, test f.a f.b v p.N = C f.N
  D : ∀ v, test f.a f.b v p.D = C f.D
  W : ∀ v, test f.a f.b v p.W = C f.W

def Frame.base (f : Frame K) (F : Global K) (H : ℕ) (i : Exp) : R K :=
  cc (F.coeff i) * (C f.x)^(i 0) * (C f.D)^(H-(i 1+2*i 2)) *
    (cc f.a)^(i 3) * (cc f.b)^(i 4)

def Frame.term (f : Frame K) (F : Global K) (e H : ℕ) (i : Exp) (Y Z : R K) : R K :=
  f.base F H i * (C f.W+cc (e : K)*C f.D^2*Z)^(i 2) * (C f.N+C f.D*Y)^(i 1)

def Frame.table (f : Frame K) (F : Global K) (e H : ℕ) (Y Z : R K) :=
  ∑ i ∈ F.support, f.term F e H i Y Z

def Frame.P (f : Frame K) (F : Global K) (e H : ℕ) := f.table F e H X 0
def Frame.Q (f : Frame K) (F : Global K) (e H : ℕ) := f.table F e H X 1 - f.P F e H

variable {f : Frame K} {p : Center K} {F : Global K}

theorem eval_table (f : Frame K) (F : Global K) (e H : ℕ)
    (hz : ∀ i ∈ F.support, i 2 ≤ 1) (Y Z : R K) :
    f.table F e H Y Z = (f.P F e H).comp Y + Z*(f.Q F e H).comp Y := by
  unfold Frame.Q Frame.P Frame.table
  rw [sub_comp,Polynomial.sum_comp,Polynomial.sum_comp,← sum_sub_distrib,
    Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h : i 2 = 0 ∨ i 2 = 1 := by have := hz i hi; omega
  rcases h with h|h <;>
    simp only [Frame.term,Frame.base,cc,h,mul_comp,add_comp,C_comp,pow_comp,
      zero_comp,one_comp,X_comp,pow_zero,pow_one] <;> ring

theorem bound_term (f : Frame K) (F : Global K) (e H : ℕ) (i : Exp) (Z : R K)
    (hz : Z.natDegree = 0) :
    (f.term F e H i X Z).natDegree ≤ i 1 := by
  have hb : (f.base F H i).natDegree = 0 := by
    unfold Frame.base cc
    simp only [← map_pow,← map_mul,natDegree_C]
  have hn : (C f.N+C f.D*(X : R K)).natDegree ≤ 1 :=
    le_trans (natDegree_add_le ..) (max_le (by simp) ((natDegree_C_mul_le ..).trans natDegree_X_le))
  have hw : (C f.W+cc (e : K)*C f.D^2*Z).natDegree ≤ 0 := by
    refine le_trans (natDegree_add_le ..) (max_le (by simp) ?_)
    unfold cc
    rw [← map_pow,← map_mul]
    exact (natDegree_C_mul_le ..).trans hz.le
  unfold Frame.term
  have hp := natDegree_pow_le_of_le (i 2) hw
  have hu := natDegree_pow_le_of_le (i 1) hn
  simpa only [mul_zero,mul_one,zero_add] using
    natDegree_mul_le_of_le (natDegree_mul_le_of_le hb.le hp) hu

theorem bound_P (f : Frame K) (F : Global K) (e H : ℕ)
    (h : ∀ i ∈ F.support, i 1 + i 2 ≤ q) :
    (f.P F e H).natDegree ≤ q := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  exact (bound_term f F e H i 0 (by simp)).trans (by have := h i hi;omega)

theorem bound_Q (f : Frame K) (F : Global K) (e H : ℕ)
    (h : ∀ i ∈ F.support, i 1 + i 2 ≤ q) :
    (f.Q F e H).natDegree ≤ q-1 := by
  unfold Frame.Q Frame.P Frame.table
  rw [← sum_sub_distrib]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  by_cases h0 : i 2 = 0
  · simp [Frame.term,h0]
  have ht : i 1 ≤ q-1 := by have := h i hi; omega
  exact (natDegree_sub_le ..).trans (max_le
    ((bound_term f F e H i 1 (by simp)).trans ht)
    ((bound_term f F e H i 0 (by simp)).trans ht))

theorem Frame.Fixed.run (h : f.Fixed p)
    (hz : ∀ i ∈ F.support, i 2 ≤ 1) (v : R K) :
    test f.a f.b v (p.pull e H F) = sample e (f.P F e H) (f.Q F e H) v := by
  have ht : t K ^ e = C (X^e) := (map_pow C X e).symm
  unfold sample dilate
  rw [← ht]
  rw [← eval_table f F e H hz]
  rw [Center.pull_apply,map_sum,Frame.table]
  apply sum_congr rfl
  intro i _hi
  rw [test_smul,Center.column,Center.first,Center.second]
  simp only [map_mul,map_pow,map_add,h.x,h.N,h.W,h.D,test_smul,y,z,seed,test_x,test_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.cons_val_succ,
    Frame.term,Frame.base]
  rw [show (![X,v,cc f.a,cc f.b] : Fin 4 → R K) 2 = cc f.a by rfl,
      show (![X,v,cc f.a,cc f.b] : Fin 4 → R K) 3 = cc f.b by rfl]
  ring

end Koala29.Contact.Polar
end

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Polar
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {e H q s : ℕ}
variable {f : Frame K} {p : Center K} {F : Global K}

def atU (u : K) : R K →+* K := (evalRingHom 0).comp (evalRingHom (C u))

@[simp] theorem atU_X (u : K) : atU u X = u := by simp [atU]
@[simp] theorem atU_C (u : K) (a : K[X]) : atU u (C a) = a.eval 0 := by simp [atU]
@[simp] theorem atU_cc (u a : K) : atU u (cc a) = a := by simp [cc]

def Frame.pt (f : Frame K) (y z : K) : Fin 5 → K :=
  ![f.x.eval 0,y,z,f.a,f.b]

theorem atU_value (f : Frame K) (F : Global K)
    (hH : ∀ i ∈ F.support, i 1+2*i 2 ≤ H)
    (u v y z : K) (hy : f.N.eval 0+f.D.eval 0*u=f.D.eval 0*y)
    (hz : f.W.eval 0+(e:K)*f.D.eval 0^2*v=f.D.eval 0^2*z) :
    atU u (f.table F e H X (cc v)) =
      f.D.eval 0 ^ H * MvPolynomial.eval (f.pt y z) F := by
  change _ = _ * MvPolynomial.eval₂ (RingHom.id K) (f.pt y z) F
  rw [Frame.table,map_sum,MvPolynomial.eval₂_eq',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hprod : (∏ j, (f.pt y z) j ^ i j) =
      f.x.eval 0^(i 0)*(y^(i 1)*(z^(i 2)*(f.a^(i 3)*(f.b^(i 4)*1)))) := by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty]
    rfl
  rw [hprod]
  simp only [Frame.term,Frame.base,map_mul,map_add,map_pow,atU_X,atU_C,atU_cc,
    hy,hz,RingHom.id_apply,mul_pow,← pow_mul]
  have hD : f.D.eval 0 ^ H = f.D.eval 0 ^ (i 1) *
      f.D.eval 0 ^ (2*i 2) * f.D.eval 0 ^ (H-(i 1+2*i 2)) := by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le (hH i hi)]
  conv_rhs => rw [hD]
  ring

structure Suitable (f : Frame K) (F : Global K) (e H q : ℕ) : Prop where
  den : f.D.eval 0 ≠ 0
  char : (e:K) ≠ 0
  pos : 0 < e
  deg : 0 < q
  size : ∀ i ∈ F.support, i 1+2*i 2 ≤ H
  jet : ∀ i ∈ F.support, i 1+i 2 ≤ q
  width : ∀ i ∈ F.support, i 2 ≤ 1

def Frame.arg (f : Frame K) (y : K) :=
  (f.D.eval 0*y-f.N.eval 0)/f.D.eval 0

theorem Suitable.value (h : Suitable f F e H q) (y z : K) :
    ∃ v : K, atU (f.arg y) (f.P F e H) + v * atU (f.arg y) (f.Q F e H) =
      f.D.eval 0 ^ H * MvPolynomial.eval (f.pt y z) F := by
  let v := (f.D.eval 0 ^ 2*z-f.W.eval 0) / ((e:K)*f.D.eval 0 ^ 2)
  have hy : f.N.eval 0+f.D.eval 0*f.arg y=f.D.eval 0*y := by
    rw [Frame.arg,mul_div_cancel₀ _ h.den]
    ring
  have hz : f.W.eval 0+(e:K)*f.D.eval 0^2*v=f.D.eval 0^2*z := by
    unfold v
    rw [mul_div_cancel₀ _ (mul_ne_zero h.char (pow_ne_zero _ h.den))]
    ring
  have hw := atU_value f F h.size (f.arg y) v y z hy hz
  rw [eval_table f F e H h.width,comp_X,comp_X,map_add,map_mul,atU_cc] at hw
  exact ⟨v,hw⟩

theorem Suitable.zeros (h : Suitable f F e H q) (hp : f.Fixed p)
    (hd : X^s ∣ p.pull e H F) (v : R K) :
    t K ^ s ∣ sample e (f.P F e H) (f.Q F e H) v := by
  have hr := map_dvd (test f.a f.b v) hd
  rw [map_pow,test_x,hp.run h.width] at hr
  exact hr

theorem Suitable.order (h : Suitable f F e H q) (hp : f.Fixed p)
    (hd : X^s ∣ p.pull e H F) {y z : K} (hf : MvPolynomial.eval (f.pt y z) F ≠ 0) :
    s ≤ e*q+1 := by
  by_contra! hs
  have h0 := h.zeros hp hd 0
  have h1 := h.zeros hp hd 1
  have hQ := zero_Q h.pos h.deg (bound_Q f F e H h.jet) h0 h1 (by omega)
  have hP := zero_P h.pos (bound_P f F e H h.jet) h0 h1 hs
  obtain ⟨v,hv⟩ := h.value y z
  rw [show atU (f.arg y) (f.P F e H) = 0 from zero_at hP _,
    show atU (f.arg y) (f.Q F e H) = 0 from zero_at hQ _,mul_zero,add_zero] at hv
  exact (mul_ne_zero (pow_ne_zero H h.den) hf) hv.symm

theorem Suitable.regular (h : Suitable f F e H q) (hp : f.Fixed p)
    (hd : X^s ∣ p.pull e H F) {y z z' : K}
    (hf : MvPolynomial.eval (f.pt y z) F ≠ MvPolynomial.eval (f.pt y z') F) :
    s ≤ e*q := by
  by_contra! hs
  have hQ := zero_Q h.pos h.deg (bound_Q f F e H h.jet)
    (h.zeros hp hd 0) (h.zeros hp hd 1) hs
  obtain ⟨v,hv⟩ := h.value y z
  obtain ⟨w,hw⟩ := h.value y z'
  rw [show atU (f.arg y) (f.Q F e H) = 0 from zero_at hQ _,mul_zero,add_zero] at hv hw
  exact hf (mul_left_cancel₀ (pow_ne_zero H h.den) (hv.symm.trans hw))

end Koala29.Contact.Polar
end

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Polar
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {e H q s : ℕ}
variable {f : Frame K} {p : Center K} {F : Global K} {β : K}

def fiber (β : K) : Global K →+* Ring₄ K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.C β,var K 0,var K 1,var K 2,var K 3]

def freeze (i : Fin 5) (a : K) : Global K →+* Global K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if j=i then MvPolynomial.C a else MvPolynomial.X j)

theorem freeze_sub (F : Global K) (i : Fin 5) (a : K) :
    MvPolynomial.X i - MvPolynomial.C a ∣ F - freeze i a F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [freeze]
  | add P Q hP hQ =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P j hP =>
    rw [map_mul]
    by_cases h : j=i
    · subst j
      have hh : freeze i a (MvPolynomial.X i) = MvPolynomial.C a := by simp [freeze]
      rw [hh,show P*MvPolynomial.X i-freeze i a P*MvPolynomial.C a =
        P*(MvPolynomial.X i-MvPolynomial.C a)+(P-freeze i a P)*MvPolynomial.C a by ring]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left hP _)
    have hh : freeze i a (MvPolynomial.X j) = MvPolynomial.X j := by simp [freeze,h]
    rw [hh,← sub_mul]
    exact dvd_mul_of_dvd_left hP _

theorem fiber_ne (hf : ¬ MvPolynomial.X (0:Fin 5)-MvPolynomial.C β ∣ F) :
    fiber β F ≠ 0 := by
  intro h
  let inc : Ring₄ K →+* Global K := MvPolynomial.rename Fin.succ |>.toRingHom
  have hh : inc.comp (fiber β) = freeze 0 β := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [inc,fiber,freeze]
    · intro i
      fin_cases i <;> simp [inc,fiber,freeze,var]
  have h0 : freeze 0 β F = 0 := by rw [←hh,RingHom.comp_apply,h,map_zero]
  apply hf
  simpa only [h0,sub_zero] using freeze_sub F 0 β

theorem eval_fiber (u : Fin 4 → K) (β : K) (F : Global K) :
    MvPolynomial.eval u (fiber β F) = MvPolynomial.eval ![β,u 0,u 1,u 2,u 3] F := by
  have hh : (MvPolynomial.eval u).comp (fiber β) = MvPolynomial.eval ![β,u 0,u 1,u 2,u 3] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [fiber]
    · intro i
      fin_cases i <;> simp [fiber,var]
  exact RingHom.congr_fun hh F

theorem eval_noJet (β x y s t : K) (F : Global K) :
    MvPolynomial.eval ![β,x,y,s,t] (freeze 2 0 F) =
      MvPolynomial.eval ![β,x,0,s,t] F := by
  have hh : (MvPolynomial.eval ![β,x,y,s,t]).comp (freeze 2 0) =
      MvPolynomial.eval ![β,x,0,s,t] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [freeze]
    · intro i
      fin_cases i <;> simp [freeze]
  exact RingHom.congr_fun hh F

theorem atU_test (u : Fin 4 → K) (P : Space K) :
    atU (u 0) (test (u 2) (u 3) (cc (u 1)) P) = MvPolynomial.eval u (constantCoeff P) := by
  have hh : (atU (u 0)).comp (test (u 2) (u 3) (cc (u 1))) =
      (MvPolynomial.eval u).comp constantCoeff := by
    apply Polynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro a
        simp [test,atU]
      · intro i
        fin_cases i <;> simp [test,atU,cc]
    simp [test,atU,t]
  exact RingHom.congr_fun hh P

structure Ready (p : Center K) (F : Global K) (β : K) (e H q : ℕ) : Prop where
  dry : constantCoeff p.D ≠ 0
  time : constantCoeff p.x = MvPolynomial.C β
  chart : ∀ a b, ∃ f : Frame K, f.Fixed p ∧ f.a=a ∧ f.b=b
  char : (e:K) ≠ 0
  pos : 0 < e
  deg : 0 < q
  size : ∀ i ∈ F.support, i 1+2*i 2 ≤ H
  jet : ∀ i ∈ F.support, i 1+i 2 ≤ q
  width : ∀ i ∈ F.support, i 2 ≤ 1

variable [Infinite K]

theorem Ready.point (h : Ready p F β e H q) {G : Global K}
    (hf : ¬ MvPolynomial.X (0:Fin 5)-MvPolynomial.C β ∣ G) :
    ∃ (f : Frame K) (y z : K), f.Fixed p ∧ Suitable f F e H q ∧
      MvPolynomial.eval (f.pt y z) G ≠ 0 := by
  obtain ⟨u,hu⟩ : ∃ u, MvPolynomial.eval u (fiber β G * constantCoeff p.D) ≠ 0 := by
    by_contra! h0
    exact (mul_ne_zero (fiber_ne hf) h.dry) (MvPolynomial.funext fun u => by rw [h0,map_zero])
  rw [map_mul,eval_fiber] at hu
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hu
  obtain ⟨f,hp,ha,hb⟩ := h.chart (u 2) (u 3)
  have hx := atU_test u p.x
  have hd := atU_test u p.D
  rw [← ha,← hb,hp.x,atU_C,h.time,MvPolynomial.eval_C] at hx
  rw [← ha,← hb,hp.D,atU_C] at hd
  exact ⟨f,u 0,u 1,hp,⟨by rw [hd]; exact h₂,h.char,h.pos,h.deg,h.size,h.jet,h.width⟩,
    by simpa only [Frame.pt,hx,ha,hb] using h₁⟩

theorem Ready.order (h : Ready p F β e H q)
    (hf : ¬ MvPolynomial.X (0:Fin 5)-MvPolynomial.C β ∣ F)
    (hd : X^s ∣ p.pull e H F) : s ≤ e*q+1 := by
  obtain ⟨f,y,z,hp,hs,hv⟩ := h.point hf
  exact hs.order hp hd hv

theorem Ready.regular (h : Ready p F β e H q)
    (hf : ¬ MvPolynomial.X (0:Fin 5)-MvPolynomial.C β ∣ (F-freeze 2 0 F))
    (hd : X^s ∣ p.pull e H F) : s ≤ e*q := by
  obtain ⟨f,y,z,hp,hs,hv⟩ := h.point hf
  rw [map_sub,sub_ne_zero,Frame.pt,eval_noJet] at hv
  exact hs.regular hp hd (y:=y) (z:=z) (z':=0) hv

end Koala29.Contact.Polar
end

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Koala29.Contact.Polar
open Polynomial
open scoped Polynomial
variable {K : Type} [Field K] {e r s m : ℕ} {P Q : R K}
theorem first_Q (he : 0 < e)
    (h0 : t K ^ s ∣ sample e P Q 0)
    (h1 : t K ^ s ∣ sample e P Q 1) (m : ℕ) :
    X^s ∣ Q.coeff m * X^(e*(m+1)) := by
  have hc := dvd_sub h1 h0
  rw [diff he,t,← map_pow,C_dvd_iff_dvd_coeff] at hc
  have ht := hc m
  rw [← map_pow,coeff_C_mul,dilate,comp_C_mul_X_coeff,← pow_mul] at ht
  rw [Nat.mul_add,mul_one,pow_add]
  convert ht using 1
  ring

theorem first_PQ (he : 0 < e) (h0 : t K ^ s ∣ sample e P Q 0) (m : ℕ) :
    X^s ∣ (P.coeff (m+1)*X+Q.coeff m)*X^(e*(m+1)-1) := by
  rw [sample,mul_zero,add_zero,t,← map_pow,C_dvd_iff_dvd_coeff] at h0
  have ht := h0 (m+1)
  rw [coeff_add,dilate,comp_C_mul_X_coeff,←pow_mul,←map_pow,mul_assoc,
    coeff_C_mul,coeff_X_mul,dilate,comp_C_mul_X_coeff,←pow_mul] at ht
  have hx : e*(m+1)-1=e*m+(e-1) := by rw [Nat.mul_add,mul_one];omega
  rw [hx,pow_add]
  rw [show e*(m+1)=e*m+(e-1)+1 by rw [Nat.mul_add,mul_one];omega,pow_succ,pow_add] at ht
  convert ht using 1
  ring

theorem sharp (he : 0 < e)
    (h0 : t K ^ s ∣ sample e P Q 0)
    (h1 : t K ^ s ∣ sample e P Q 1)
    (hq : (Q.coeff m).coeff r ≠ 0) :
    s+1 ≤ e*(m+1)+r+min 1 r := by
  by_contra! hs
  apply hq
  by_cases hr : r=0
  · subst r
    have ht := X_pow_dvd_iff.mp (first_PQ he h0 m) (e*(m+1)-1)
      (by have hp : 0 < e*(m+1) := Nat.mul_pos he (by omega); omega)
    rw [coeff_mul_X_pow',if_pos le_rfl,tsub_self,coeff_add,coeff_mul_X_zero,zero_add] at ht
    exact ht
  have ht := X_pow_dvd_iff.mp (first_Q he h0 h1 m) (r+e*(m+1)) (by omega)
  rw [coeff_mul_X_pow] at ht
  exact ht

theorem physical
    (h0 : t K ^ s ∣ sample 1 P Q 0)
    (h1 : t K ^ s ∣ sample 1 P Q 1)
    (hq : (Q.coeff m).coeff r ≠ 0) :
    s ≤ m+r+min 1 r := by
  have h := sharp (by decide) h0 h1 hq
  omega

theorem physical_bound {c v w j : ℕ}
    (h0 : t K ^ s ∣ sample 1 P Q 0)
    (h1 : t K ^ s ∣ sample 1 P Q 1)
    (hq : (Q.coeff m).coeff c ≠ 0)
    (hmin : (Q.coeff j).coeff w ≠ 0)
    (hd : j+w=r+c) (hv : v=0 → m≤r) :
    s ≤ r+c+(if c+v=0 then 0 else 1) := by
  have hm := physical h0 h1 hq
  have hn := physical h0 h1 hmin
  split <;> omega

theorem radial (h0 : t K ^ s ∣ sample 1 P Q 0) :
    (C X)^s ∣ P.comp (C X*X) + X*Q.comp (C X*X) := by
  simpa [t,sample,dilate] using h0

end Koala29.Contact.Polar
end
