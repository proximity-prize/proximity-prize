import ProximityPrize.SubmissionLower.Body89
import ProximityPrize.SubmissionLower.Cube89

/-! Continuation of the mixed degree through the first total-degree wall. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace Koala6989
noncomputable section
open Contact83Low48BentLattice Contact83Low48BentCycle
open K1_13 (Shape)
open K1_13_6_2_4_1 (Grade positiveDiagonal positiveDiagonal_apply)
open scoped Pointwise

def mix (c:Caps) (s:Shape) :=mixedDegree (capFamily (first c s)) ⊥ allI
def cube (x n:ℕ) (c:Caps) (s:Shape):ℚ:=
   ∑ J∈allI.powerset,(-1:ℚ)^(allI.card-J.card) * num c s (g x n J)
theorem expansion (c:Caps) (s:Shape) : ∃ N:ℕ,∀x n:ℕ, N≤x → x≤n →
    cube x n c s = (x:ℚ)*n^4*32*mix c s := by
  obtain ⟨p,N,hp,hm,he⟩:=poly (first c s)
  refine ⟨N,?_⟩
  intro x n hx hn
  have ht (J:Finset (Fin 5)) (j:Fin 5):N≤g x n J j:=by
    simp only [g_apply,positiveDiagonal_apply,sc]
    split_ifs <;> omega
  unfold mix cube num
  calc
    _ = ∑ J∈allI.powerset,(-1:ℚ)^(allI.card-J.card) *
        MvPolynomial.eval (fun i=>(g x n J i:ℚ)) p:=by
      refine Finset.sum_congr rfl fun J _=>?_
      rw [he _ (ht J)]
    _ = _ := by rw [scaled_cube x n p hp,hm];ring

def sep (s:Shape) (x:ℕ) := 2*x*s.j
def W (s:Shape) (x:ℕ) := 4*x*(s.b+s.j)+1
def R (c:Caps) (s:Shape) := 4*((∑i∈U,(c i).1.b)+s.b)+1

theorem limits {c:Caps} (hc:Strict c) (s:Shape) (d x n:ℕ)
    (hd:s.j≤s.b+d) (h₁:s.j≤2*s.b+s.t) (h₂:3*s.t≤s.j)
    (hx:0<x) (hn:x≤n) (hu:sep s x≤n) (J:Finset (Fin 5)):
    |num c s (g x n J) + num c (widen s (2*d)) (g x n J)
      - 2*num c (widen s d) (g x n J)| ≤
      6*(W s x:ℚ)*W s x*((R c s:ℚ)*n)^3 := by
  let t:=g x n J
  have h0:t 0 ≤ 2*x:=by
    simp only [t,g_apply,positiveDiagonal_apply,sc]
    split_ifs <;> omega
  have h1:n≤t 3:=by
    simp only [t,g_apply,positiveDiagonal_apply,sc]
    split_ifs <;> omega
  have hg (i:Fin 5):t i ≤ 2*n:=by
    simp only [t,g_apply,positiveDiagonal_apply,sc]
    split_ifs <;> omega
  let v:=∑i∈U,(c i).1.b
  have hy:(remCap c t).1.b ≤ 2*n*v:=by
    unfold v
    rw [Finset.mul_sum]
    change (∑i∈U,t i * (c i).1.b) ≤ _
    exact Finset.sum_le_sum (fun i _=>Nat.mul_le_mul_right (c i).1.b (hg i))
  have hb:=Nat.mul_le_mul_right s.b h0
  have hj:=Nat.mul_le_mul_right s.j h0
  have hb':=Nat.mul_le_mul_right s.b (hg 0)
  have he: W s x = 2*(2*x*s.b)+2*(2*x*s.j)+1:=by unfold W;ring
  have hr:R c s*n=2*(2*n*v+2*n*s.b)+n:=by unfold R v;ring
  have h:=defect hc t s d (W s x) (R c s*n) hd h₁ h₂ (by omega) (by omega)
    (by omega) (hj.trans (hu.trans h1))
  simpa only [Nat.cast_mul] using h

private theorem abs_limit (x z:ℕ) (h:0<x) (D C:ℚ)
    (hu:∀n:ℕ,z≤n→|x*(n:ℚ)^4*32*D|≤C*n^3): D=0:=by
  by_contra hh
  have hpos:0<(x:ℚ)*32*|D|:=by positivity
  obtain ⟨k,hk⟩:=exists_nat_gt (C/((x:ℚ)*32*|D|))
  let n:=z+k+1
  have hn:0<(n:ℚ):=by exact_mod_cast (show 0<n by unfold n;omega)
  have ht:C/((x:ℚ)*32*|D|)<n:=hk.trans (by exact_mod_cast (show k<n by unfold n;omega))
  have hc:=mul_lt_mul_of_pos_right ((div_lt_iff₀ hpos).mp ht) (pow_pos hn 3)
  have he:=hu n (by unfold n;omega)
  rw [abs_mul,abs_of_nonneg (by positivity:0≤(x:ℚ)*n^4*32)] at he
  linarith

theorem continuous_first {c:Caps} (hc:Strict c) (s:Shape) (d:ℕ)
    (hd:s.j≤s.b+d) (h₁:s.j≤2*s.b+s.t) (h₂:3*s.t≤s.j):
    mix c s + mix c (widen s (2*d)) = 2*mix c (widen s d):=by
  obtain ⟨a,ha⟩:=expansion c s
  obtain ⟨b,hb⟩:=expansion c (widen s (2*d))
  obtain ⟨e,he⟩:=expansion c (widen s d)
  let x:=a+b+e+1
  have hx:0<x:=by unfold x;omega
  let C:ℚ:=32*(6*(W s x:ℚ)*W s x*(R c s)^3)
  apply sub_eq_zero.mp
  apply abs_limit x (x+sep s x) hx _ C
  intro n hn
  have hx':x≤n:=by omega
  have hu:sep s x≤n:=by omega
  rw [mul_sub,mul_add,mul_left_comm _ (2:ℚ),←ha x n (by unfold x;omega) hx',
    ←hb x n (by unfold x;omega) hx',←he x n (by unfold x;omega) hx']
  unfold cube
  rw [←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let cost:ℚ:=6*(W s x:ℚ)*W s x*((R c s:ℚ)*n)^3
  calc
    _ ≤ ∑ _J∈allI.powerset,cost:=by
      refine Finset.sum_le_sum fun J _=>?_
      rw [←mul_add,mul_left_comm (2:ℚ),←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact limits hc s d x n hd h₁ h₂ hx hx' hu J
    _ = C*n^3:=by
      rw [Finset.sum_const, nsmul_eq_mul,show allI.powerset.card=32 by decide]
      unfold C cost
      push_cast
      ring

end
end Koala6989

