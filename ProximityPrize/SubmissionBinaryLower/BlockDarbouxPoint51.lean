import ProximityPrize.SubmissionBinaryLower.BlockDarbouxEven51
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixResultantScale6407
import ProximityPrize.SubmissionBinaryLower.PrefixBranch6407
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Coprime.Lemmas
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD B6407Prefix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

theorem sq_coeff51 {R : Type} [CommRing R] [CharP R 2] (A : R[X]) (k : ℕ) :
    (A^2).coeff (k+k)=(A.coeff k)^2 := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [CharTwo.add_sq,coeff_add,hp,hq,coeff_add,CharTwo.add_sq]
  | monomial n a =>
    rw [pow_two,monomial_mul_monomial,coeff_monomial,coeff_monomial]
    by_cases h : n=k
    · simp [h,pow_two]
    · simp [h,show n+n≠k+k by omega]

namespace Jet51
section
omit [CharP K 2]
variable {p q : BiPoly K} {w m n : ℕ}

theorem weight_add (a : WeightedCap w m p) (b : WeightedCap w m q) :
    WeightedCap w m (p+q) := by
  intro j hj
  rw [coeff_add] at hj ⊢
  by_cases hp : p.coeff j=0
  · rw [hp,zero_add] at hj ⊢
    exact b j hj
  by_cases hq : q.coeff j=0
  · rw [hq,add_zero]
    exact a j hp
  have := a j hp
  have := b j hq
  have := natDegree_add_le (p.coeff j) (q.coeff j)
  omega

theorem weight_mul (a : WeightedCap w m p) (b : WeightedCap w n q) :
    WeightedCap w (m+n) (p*q) := by
  intro j hj
  rw [coeff_mul] at hj ⊢
  have each : ∀ i ∈ Finset.antidiagonal j,p.coeff i.1*q.coeff i.2≠0 →
      (p.coeff i.1*q.coeff i.2).natDegree+j*w≤ m+n := by
    intro i hi he
    obtain ⟨ip,iq⟩:=mul_ne_zero_iff.mp he
    have := a i.1 ip
    have := b i.2 iq
    rw [natDegree_mul ip iq,←Finset.mem_antidiagonal.mp hi,add_mul]
    omega
  obtain ⟨i,hi,he⟩:=Finset.exists_ne_zero_of_sum_ne_zero hj
  have := each i hi he
  suffices (∑ x ∈ Finset.antidiagonal j,p.coeff x.1*q.coeff x.2).natDegree ≤ m+n-j*w by omega
  apply natDegree_sum_le_of_forall_le
  intro k hk
  by_cases hn : p.coeff k.1*q.coeff k.2=0
  · rw [hn,natDegree_zero];exact Nat.zero_le _
  have := each k hk hn
  omega

theorem weight_x (a : WeightedCap w m p) : WeightedCap w m (dXBi p) := by
  intro j hj
  rw [coeff_dXBi] at hj ⊢
  have := a j (fun e => hj (by rw [e,derivative_zero]))
  have := natDegree_derivative_le (p.coeff j)
  omega

theorem weight_y (a : WeightedCap w m p) : WeightedCap w (m-w) p.derivative := by
  intro j hj
  rw [coeff_derivative] at hj ⊢
  obtain ⟨ip,iq⟩:=mul_ne_zero_iff.mp hj
  have hp := a _ ip
  rw [add_mul,one_mul] at hp
  rw [natDegree_mul ip iq,←Nat.cast_succ,natDegree_natCast,add_zero]
  omega

end
variable {h f W : BiPoly K} {w t : ℕ}

theorem weight51 (hh : WeightedCap w (4*w+t) h) (fh : WeightedCap w (5*w+t) f)
    (wn : h*dXBi W+f*W.derivative=dXBi h*W+W^2) : WeightedCap w (4*w+t) W := by
  let R := W.support.sup (fun i => (W.coeff i).natDegree+i*w)
  have wt : WeightedCap w R W := by
    intro i hi
    exact Finset.le_sup (f:=fun i => (W.coeff i).natDegree+i*w) (mem_support_iff.mpr hi)
  have wp : WeightedCap w (4*w+t+R) (W^2) := by
    have e : W^2=dXBi h*W+(h*dXBi W+f*W.derivative) := by
      rw [wn,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
    rw [e]
    refine weight_add (weight_mul (weight_x hh) wt)
      (weight_add (weight_mul hh (weight_x wt)) ?_)
    by_cases hw : w ≤ R
    · have eq : 4*w+t+R=(5*w+t)+(R-w) := by omega
      rw [eq]
      exact weight_mul fh (weight_y wt)
    · have wx : W.derivative=0 := by
        apply Polynomial.ext;intro i
        have hz : W.coeff (i+1)=0 := by
          by_contra e
          have := wt _ e
          rw [add_mul,one_mul] at this
          omega
        rw [coeff_derivative,hz,zero_mul,coeff_zero]
      rw [wx,mul_zero]
      intro i hi
      exact False.elim (hi (coeff_zero _))
  have half : R ≤ (4*w+t+R)/2 := by
    refine Finset.sup_le ?_
    intro i hi
    have hc:=mem_support_iff.mp hi
    have cap:=wp (i+i) (by rw [sq_coeff51];exact pow_ne_zero 2 hc)
    rw [sq_coeff51,natDegree_pow,add_mul] at cap
    omega
  intro i hi
  have:=wt i hi
  omega
end Jet51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD B6407Prefix
open scoped Classical
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
namespace Jet51
open B6401KerDOrders
variable {p q : BiPoly K} {m n i j : ℕ}

theorem lower (a : OrdinaryOrder p m) (b : n≤ m) : OrdinaryOrder p n :=
  fun i j h => a i j (by omega)
end Jet51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD B6407Prefix
open scoped Classical
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
namespace Jet51
open B6401KerDOrders
section
omit [CharP K 2]
variable (x y : K)

end
variable {h f B g W : BiPoly K} (x y : K)
end Jet51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD B6407Prefix
open scoped Classical
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
namespace Jet51
open B6401KerDOrders
section
variable {L P Q A B h f W : BiPoly K}

end

structure Ratio51 (P Q : K[X]) where
  H : K[X]
  d : K[X]
  hn : H≠0
  dn : d≠0
  hp : P=d*H
  hq : Q=d*H.derivative
  rel : IsCoprime H H.derivative

theorem Ratio51.minimal {P Q U : K[X]} (z : Ratio51 P Q) (t : P∣U*Q) :
    z.H ∣ U := by
  obtain ⟨H,d,hn,dn,hp,hq,rel⟩:=z
  rw [hp,hq,mul_left_comm U] at t
  exact rel.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left dn).mp t)
end Jet51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD B6407Prefix
open scoped Classical
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
namespace Jet51
open B6401KerDOrders
section
theorem Ratio51.squarefree {P Q : K[X]} (z : Ratio51 P Q) : Squarefree z.H := by
  intro x div
  obtain ⟨r,h⟩:=div
  refine z.rel.isUnit_of_dvd' (show x∣z.H by rw [h];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ?_
  have t:=congrArg derivative h
  rw [←pow_two,derivative_mul,derivative_sq,CharTwo.two_eq_zero (R:=K),map_zero,zero_mul,zero_mul,
    zero_mul,zero_add] at t
  rw [t,pow_two]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem Ratio51.restrict {P Q A R : K[X]} (z : Ratio51 P Q)
    (pa : P=A*R) (qa : A∣Q) : z.H ∣ R := by
  apply z.minimal
  obtain ⟨u,eu⟩:=qa
  rw [pa,eu,mul_left_comm R,←mul_assoc]
  exact dvd_mul_right _ _

theorem Ratio51.support {A B N M V Ω J U : K[X]}
    (z : Ratio51 (N*A) ((N*A).derivative+N*B))
    (n : N=Ω*(M*V)) (a : A=(M*V)^3*(J*U)) (b : M^3∣B)
    (j : J∣A.derivative+B) (cop : IsCoprime M J) : z.H∣Ω*V*U := by
  have p : N*A=(M^4*J)*(Ω*V^4*U) := by rw [n,a];ring
  have md : M^4∣(N*A).derivative+N*B := by
    refine dvd_add ?_ ?_
    · rw [p,mul_assoc,derivative_mul,show (4:ℕ)=2*2 by decide,pow_mul,derivative_sq,
        CharTwo.two_eq_zero (R:=K),map_zero,zero_mul,zero_mul,zero_mul,zero_add]
      exact dvd_mul_right _ _
    · have dd : M∣N := by rw [n]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      exact show M^4∣N*B by rw [show (4:ℕ)=3+1 by decide,pow_succ']; exact mul_dvd_mul dd b
  have jd : J∣(N*A).derivative+N*B := by
    rw [derivative_mul,add_assoc,←mul_add]
    refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right j _)
    rw [a]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hx := z.restrict p (cop.pow_left.mul_dvd md jd)
  apply (z.squarefree.dvd_pow_iff_dvd (by decide : (4:ℕ)≠0)).mp
  rw [mul_pow,mul_pow]
  exact hx.trans (mul_dvd_mul (mul_dvd_mul (dvd_pow_self _ (by decide)) dvd_rfl)
    (dvd_pow_self _ (by decide)))
end
section
end
section
variable {L : Type} [Field L] [CharP L 2] (i : K →+* L)
omit [CharP L 2] [CharP K 2]

theorem form_map (w4 w3 w2 w1 w0 : K[X]) :
    Wform (w4.map i) (w3.map i) (w2.map i) (w1.map i) (w0.map i)=
      (Wform w4 w3 w2 w1 w0).map (mapRingHom i) := by
  simp only [Wform,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,map_C,map_X,coe_mapRingHom]
end
section
variable {L : Type} [Field L] [CharP L 2] (i : K →+* L)

def GoodJet (B g : BiPoly K) (m : ℕ) (x y : K) :=
  ∃ r : ℕ, r%2=0 ∧ OrdinaryOrder (shiftBi x y g) r ∧ ¬OrdinaryOrder (shiftBi x y g) (r+1) ∧
    OrdinaryOrder (shiftBi x y B) (3*m+2*r)

def GoodFactor (B g : BiPoly K) (a b c δ R J : K[X]) :=
  ∀ x : L, (J.map i).eval x=0 →
    ((heval a b c δ R).map i).derivative.eval x≠0 ∧
    (δ.map i).eval x≠0 ∧
    GoodJet (B.map (mapRingHom i)) (g.map (mapRingHom i)) 1 x
      ((R.map i).eval x/(δ.map i).eval x)
end
section
end
section

def GoodPoint (h f B g : BiPoly K) (x y : K) :=
  ∃ (m r : ℕ), 3≤ m ∧
    OrdinaryOrder (shiftBi x y h) m ∧ ¬OrdinaryOrder (shiftBi x y h) (m+1) ∧
    OrdinaryOrder (shiftBi x y f) (min m 4) ∧
    OrdinaryOrder (shiftBi x y g) r ∧ ¬OrdinaryOrder (shiftBi x y g) (r+1) ∧
    (m=3 → r%2=0) ∧ OrdinaryOrder (shiftBi x y B) (if m=3 then 9+2*r else m+7+2*r)
end
end Jet51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
