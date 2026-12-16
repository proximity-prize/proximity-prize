import ProximityPrize.SubmissionLower.Jet88Clean

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

open Finset
variable {F:Type*} [Field F] (a b:ℕ)

private def quad (w y x z:ℕ) : Coord →₀ ℕ :=
  ((Finsupp.equivFunOnFinite.symm ![x,z]).optionElim y).optionElim w

private theorem degree_pair (m:Fin 2 →₀ ℕ) : m.degree=m 0+m 1 := by
  change m.sum (fun _ n=>n)=m 0+m 1
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two]

@[simp] private theorem quad_w (w y x z:ℕ) : quad w y x z none=w := by simp [quad]
@[simp] private theorem quad_y (w y x z:ℕ) : quad w y x z (some none)=y := by simp [quad]
@[simp] private theorem quad_x (w y x z:ℕ) : quad w y x z (some (some 0))=x := by simp [quad]
@[simp] private theorem quad_z (w y x z:ℕ) : quad w y x z (some (some 1))=z := by simp [quad]
private theorem quad_eta (m:Coord →₀ ℕ) :
    quad (m none) (m (some none)) (m (some (some 0))) (m (some (some 1)))=m := by
  ext i
  rcases i with _|(_|i)
  · simp
  · simp
  · fin_cases i <;> simp

private theorem lift_monomial (k w y x z:ℕ) (hw:w≤k) (hy:w+y≤a*k) (hz:x+z≤b*k) :
    ∃ Q:MvPolynomial (pts 1 a b) F, Q.totalDegree≤k ∧
      pack F a b Q=monomial (quad w y x z) 1 := by
  classical
  induction k generalizing w y x z with
  | zero =>
    simp only [Nat.mul_zero] at hy hz
    have : w=0 := by omega
    have : y=0 := by omega
    have : x=0 := by omega
    have : z=0 := by omega
    subst_vars
    have zero : quad 0 0 0 0=0 := (quad_eta (0:Coord→₀ℕ))
    exact ⟨1,by simp,by simp [pack,zero]⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hy hz
    let W:=min w 1
    let yy:=min y (a-W)
    let xx:=min x b
    let zz:=min z (b-xx)
    have vw : W ≤ a := by
      by_cases h : a = 0
      · subst a; simp at hy; dsimp [W];omega
      · dsimp [W];omega
    have pw : w-W ≤ a*k := by
      by_cases h : a = 0
      · subst a; simp at hy; omega
      · have hk := Nat.le_mul_of_pos_left k (by omega : 0 < a)
        dsimp [W];omega
    have yp : (w-W)+(y-yy)≤a*k := by dsimp [yy,W] at *;omega
    have rest : (x-xx)+(z-zz)≤b*k := by dsimp [xx,zz] at *;omega
    obtain ⟨Q,bound,eq⟩:=ih (w-W) (y-yy) (x-xx) (z-zz) (by dsimp [W];omega) yp rest
    have fits : quad W yy xx zz ∈ pts 1 a b := by
      change _ ≤ 1 ∧ _ + _ ≤ a ∧ _ ≤ b
      rw [degree_pair]
      simp only [Finsupp.some_apply,quad_w,quad_y,quad_x,quad_z]
      dsimp [W,yy,zz,xx] at *;omega
    let slot : pts 1 a b := ⟨_,fits⟩
    have add : quad W yy xx zz+quad (w-W) (y-yy) (x-xx) (z-zz)=quad w y x z := by
      ext i
      rcases i with _|(_|i)
      · simp only [Finsupp.add_apply,quad_w];dsimp [W];omega
      · simp only [Finsupp.add_apply,quad_y];dsimp [yy];omega
      · fin_cases i
        · simp only [Finsupp.add_apply,Fin.zero_eta,quad_x];dsimp [xx];omega
        · simp only [Finsupp.add_apply,Fin.mk_one,quad_z];dsimp [zz];omega
    refine ⟨MvPolynomial.X slot*Q,(totalDegree_mul _ _).trans ?_,?_⟩
    · rw [totalDegree_X];omega
    · rw [map_mul,eq,pack,aeval_X,monomial_mul_monomial,one_mul]
      exact congrArg (fun m=>monomial m (1:F)) add


theorem exists_lift (k:ℕ) (f:MvPolynomial (Coord) F)
    (support:f∈box F k (a*k) (b*k)) :
    ∃ Q:MvPolynomial (pts 1 a b) F, Q.totalDegree≤k ∧
      pack F a b Q=f := by
  classical
  have per (m:f.support) :
      ∃ Q:MvPolynomial (pts 1 a b) F, Q.totalDegree≤k ∧
        pack F a b Q=monomial m.val 1 := by
    obtain ⟨hy,hz⟩:=(support m.property).2
    rw [degree_pair] at hz
    obtain ⟨Q,hq,eq⟩:=lift_monomial (F:=F) a b k _ _ _ _ (support m.property).1 hy hz
    exact ⟨Q,hq,eq.trans (congrArg (fun d=>monomial d (1:F)) (quad_eta m.val))⟩
  choose Q bound eq using per
  refine ⟨∑ m:f.support,MvPolynomial.C (f.coeff m.val)*Q m,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro m _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add];exact bound m)
  · simp only [map_sum,map_mul,pack,aeval_C,algebraMap_eq] at eq ⊢
    simp_rw [eq,C_mul_monomial,mul_one]
    rw [Finset.sum_coe_sort f.support (fun m=>monomial m (f.coeff m))]
    exact f.support_sum_monomial_coeff

end Research6969.Jet88


