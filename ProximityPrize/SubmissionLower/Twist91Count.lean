import ProximityPrize.SubmissionLower.Twist91Ranks
import ProximityPrize.SubmissionLower.FourthDerivative91

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Proof04
noncomputable section
open Part23 MvPolynomial Finset Module
namespace Twisted
variable {k:Type*} [Field k]

def cut (D:Caps 2) (n:ℕ) (t:Caps 3) (h:ℕ) : Caps 2 :=
  ![t 0-(h+debt n t h*D 0), t 1-(4*h+debt n t h*D 1)]
def Plentiful (D:Caps 2) (n:ℕ) (t:Caps 3) : Prop :=
  n≤t 2 ∧ ∀h≤t 2,h+debt n t h*D 0≤t 0 ∧ 4*h+debt n t h*D 1≤t 1

private theorem coord4 (t:Caps 2) (m:Fin 4 →₀ ℕ) :
    m∈(four.finite_lattice t).toFinset ↔
      m 0+m 1+m 2+m 3≤t 0 ∧ m 1+2*m 2+3*m 3≤t 1 := by
  rw [Set.Finite.mem_toFinset]
  constructor
  · intro hm
    have h0:=hm 0
    have h1:=hm 1
    norm_num [four,Finsupp.weight_eq_sum,Fin.sum_univ_four,smul_eq_mul] at h0 h1
    omega
  · intro h i
    fin_cases i <;> norm_num [four,Finsupp.weight_eq_sum,Fin.sum_univ_four,smul_eq_mul] <;> omega

private def heads (e:E) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![e 0,e 1,e 2,e 3]
private def lift4 (h:ℕ) (e:Fin 4 →₀ ℕ):E:=
  Finsupp.equivFunOnFinite.symm ![e 0,e 1,e 2,e 3,h]

private theorem coord5 (D:Caps 2) (n:ℕ) (t:Caps 3) (ht:Plentiful D n t) (e:E) :
    e∈((gauge D).finite_lattice (face D n t)).toFinset ↔
      e 4 < t 2+1 ∧ heads e ∈ (four.finite_lattice (cut D n t (e 4))).toFinset := by
  rw [Set.Finite.mem_toFinset,mem_gauge ht.1,coord4]
  by_cases h:e 4≤t 2
  · have hh:= ht.2 _ h
    change _ ↔ e 4<t 2+1 ∧ (e 0+e 1+e 2+e 3 ≤ t 0-(e 4+debt n t (e 4)*D 0) ∧
      e 1+2*e 2+3*e 3 ≤ t 1-(4*e 4+debt n t (e 4)*D 1))
    unfold total index; omega
  omega
private def slices (D:Caps 2) (n:ℕ) (t:Caps 3) (ht:Plentiful D n t) :
    ((gauge D).finite_lattice (face D n t)).toFinset ≃
      Σ h:Fin (t 2+1),(four.finite_lattice (cut D n t h.val)).toFinset where
  toFun x :=
    let hx:=(coord5 _ _ _ ht _).mp x.property
    ⟨⟨x.val 4,hx.1⟩,⟨heads x.val,hx.2⟩⟩

  invFun x := by
    refine ⟨lift4 x.1.val x.2.val,(coord5 _ _ _ ht _).mpr ⟨x.1.isLt,?_⟩⟩
    rw [show heads (lift4 x.1.val x.2.val) = x.2.val by ext i;fin_cases i <;>rfl]
    exact x.2.property
  left_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨h,y⟩
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    apply Subtype.ext
    ext i
    fin_cases i <;>rfl

theorem num_sum (D:Caps 2) (n:ℕ) (t:Caps 3) (ht:Plentiful D n t) :
    num D n t = ∑ h∈range (t 2+1),count4 (cut D n t h) := by
  have he:=Fintype.card_congr (slices D n t ht)
  rw [Fintype.card_coe,Fintype.card_sigma] at he
  simp only [Fintype.card_coe] at he
  unfold num counts count4 Weights.count
  rw [he,Nat.cast_sum]
  exact Fin.sum_univ_eq_sum_range (fun h => count4 (cut D n t h)) (t 2+1)

def floor (p:Caps 2) : Caps 3 := ![p 0,p 1,0]

theorem Plentiful.shift {D:Caps 2} {n:ℕ} {t:Caps 3} (ht:Plentiful D n t) (p:Caps 2):
    Plentiful D n (t+floor p) := by
  refine ⟨ht.1.trans (Nat.le_add_right _ _),?_⟩
  intro h hh
  have he:(t+floor p) 2=t 2:=Nat.add_zero _
  rw [he] at hh
  have := ht.2 h hh
  simp only [debt,he] at *
  simp only [Pi.add_apply]
  omega

theorem cut_shift {D:Caps 2} {n:ℕ} {t:Caps 3} (ht:Plentiful D n t) (p:Caps 2) (h:ℕ)
    (hh:h≤t 2) : cut D n (t+floor p) h = cut D n t h + p := by
  have h0:(t+floor p) 0=t 0+p 0:=rfl
  have h1:(t+floor p) 1=t 1+p 1:=rfl
  have h2:(t+floor p) 2=t 2:=Nat.add_zero _
  have := ht.2 h hh
  funext i
  fin_cases i
  · change (t+floor p) 0-(h+debt n (t+floor p) h*D 0)=
      t 0-(h+debt n t h*D 0)+p 0
    simp only [debt,h2,h0] at *;omega
  · change (t+floor p) 1-(4*h+debt n (t+floor p) h*D 1)=
      t 1-(4*h+debt n t h*D 1)+p 1
    simp only [debt,h2,h1] at *;omega

theorem sq_sum {D:Caps 2} {n:ℕ} (p q:Caps 2) {t:Caps 3} (ht:Plentiful D n t):
    sq (num D n) t (floor p) (floor q) =
      ∑h∈range (t 2+1),sq count4 (cut D n t h) p q := by
  have he (v:Caps 3) (z:Caps 2) : (v+floor z) 2=v 2:=Nat.add_zero _
  rw [sq,num_sum _ _ _ ((ht.shift p).shift q),num_sum _ _ _ ht,
      num_sum _ _ _ (ht.shift q),num_sum _ _ _ (ht.shift p)]
  simp only [he]
  rw [←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun h hh=>?_
  have h₁:=Nat.le_of_lt_succ (mem_range.mp hh)
  rw [cut_shift (ht.shift p) q h (by rwa [he]),cut_shift ht p h h₁,cut_shift ht q h h₁]
  rfl


















end Twisted

end
end Koala6979.Proof04

