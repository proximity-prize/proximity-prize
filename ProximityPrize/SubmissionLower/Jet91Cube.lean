import ProximityPrize.SubmissionLower.Jet91Body
import ProximityPrize.SubmissionLower.Jet91Diagonal
import ProximityPrize.SubmissionLower.Cube89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91.Boundary
noncomputable section
open K1_13 (Shape)
open K1_13_6 K1_13_6_2 MvPolynomial PolyCycle91
open K1_13_6_2_4 (ambient_dim Exponent)
open K1_13_6_2_4_1 (Grade Form unitGrade squarefree squarefree_apply piece
  gradedHilbert Represents positiveDiagonal forms_of_counts squarefree_degree positiveDiagonal_apply)
open Contact83Low48BentCycle (diagonalExponents)
open Koala6989 (allI g g_apply sc scaled_cube)
open scoped Pointwise

attribute [local instance] MvPolynomial.weightedGradedAlgebra
private theorem products (A:Shape) (c:Caps) (t:Grade) :
    diagonalProducts (forms A 1 c) t =
      (fun m => monomial m (1:GeoField)) '' diagonalExponents (capFamily A c) t := by
  ext m
  constructor
  · rintro ⟨u,hu,rfl⟩
    change ∀ i j, ∃ d ∈ latticePoints A (c i), twist (1:GeoJets5) (Scale 2 (c i)) d = u i j at hu
    choose v hv he using hu
    refine ⟨∑i,∑j,v i j, ⟨v,hv,rfl⟩,?_⟩
    simp only [←he,twist,one_pow,mul_one,←monomial_sum_one]
  · rintro ⟨n,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨fun i j=>monomial (u i j) 1, fun i j=>⟨u i j,hu i j,?_⟩,?_⟩
    · simp [twist]
    · simp only [←monomial_sum_one]

theorem poly (A:Shape) (c:Caps):
    ∃ (p:Form) (N:ℕ), p.totalDegree≤5 ∧
      mixedDegree (forms A 1 c) ⊥ allI = p.coeff (squarefree allI) / 32 ∧
      ∀ t:Grade, (∀j,N≤t j) → eval (fun j=>(t j:ℚ)) p =
        ((diagonalExponents (capFamily A c) t).ncard:ℚ) := by
  let B:= forms A 1 c
  have h0 (i:Fin 5): 1∈ B i:=form_unit A 1 c i
  have htop : (⊤ : Ideal (SlotRing B)).IsHomogeneous (piece (slot B)) := by
    intro _ _ _
    trivial
  obtain ⟨p,q,hp,_,_⟩:= forms_of_counts K1_13_6_2_4_1_1.proof
    (Generator B) (slot B) (gradedIdeal B ⊥) ⊤ (gradedIdeal_homogeneous B ⊥) htop le_top
  have hdiag (t:Grade) (_:∀j,0<t j) (n:ℕ):=diagonal_hilbert B h0 ⊥ t n
  have hd:=gradedIdeal_degree_le B ⊥ ambient_dim hp hdiag
  have hm:=mixedDegree_eq B ⊥ allI hp hdiag
  obtain ⟨N,hN⟩:=hp
  refine ⟨p,N,hd,by norm_num [allI] at hm; exact hm,?_⟩
  intro t ht
  have hz : 1 ∈ diagonalProducts B t := ⟨fun _ _=>1,fun i _=>h0 i,by simp⟩
  have hl:=diagonal_hilbert B h0 ⊥ t 1
  rw [one_smul,diagonalIdeal,span_hilbert _ hz,pow_one] at hl
  change _ = Module.finrank GeoField (Submodule.span GeoField (diagonalProducts (forms A 1 c) t)) at hl
  rw [products,←restrictSupport_eq_span,Module.finrank_eq_nat_card_basis
    (basisRestrictSupport GeoField _),Nat.card_coe_set_eq] at hl
  rw [hN t ht]
  exact congrArg Nat.cast hl

def mix (A:Shape) (c:Caps) (s:Shape) :=mixedDegree (forms A 1 (first c s)) ⊥ allI
def cube (A:Shape) (x n:ℕ) (c:Caps) (s:Shape):ℚ:=
   ∑ J∈allI.powerset,(-1:ℚ)^(allI.card-J.card) * num A c s (g x n J)
theorem expansion (A:Shape) (c:Caps) (s:Shape) : ∃ N:ℕ,∀x n:ℕ, N≤x → x≤n →
    cube A x n c s = (x:ℚ)*n^4*32*mix A c s := by
  obtain ⟨p,N,hp,hm,he⟩:=poly A (first c s)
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
def R (c:Caps) (s:Shape) := 4*((∑i∈U,(c i).L.b)+s.b)+1

theorem limits {A:Shape} {c:Caps} (hc:Strict A c) (s:Shape) (d x n:ℕ)
    (hd:s.j≤s.b+d) (h₁:s.j≤2*s.b+s.t) (h₂:3*s.t≤s.j)
    (hx:0<x) (hn:x≤n) (hu:sep s x≤n) (J:Finset (Fin 5)):
    |num A c s (g x n J) + num A c (widen s (2*d)) (g x n J)
      - 2*num A c (widen s d) (g x n J)| ≤
      6*(W s x:ℚ)*W s x*((R c s:ℚ)*n)^3 := by
  let t:=g x n J
  have h0:t 0 ≤ 2*x:=by
    simp only [t,g_apply,positiveDiagonal_apply,sc]
    split_ifs <;> omega
  have h1:n≤t 4:=by
    simp only [t,g_apply,positiveDiagonal_apply,sc]
    split_ifs <;> omega
  have hg (i:Fin 5):t i ≤ 2*n:=by
    simp only [t,g_apply,positiveDiagonal_apply,sc]
    split_ifs <;> omega
  let v:=∑i∈U,(c i).L.b
  have hy:(remCap c t).L.b ≤ 2*n*v:=by
    unfold v
    rw [Finset.mul_sum]
    rw [show (remCap c t).L.b=∑i∈U,t i*(c i).L.b from ?_]
    swap
    · rw [show U={1,2,3,4} by decide]
      simp [remCap,Plus,Scale,Shape.plus,Shape.scale,Nat.add_assoc]
    exact Finset.sum_le_sum (fun i _=>Nat.mul_le_mul_right (c i).L.b (hg i))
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

theorem continuous_first {A:Shape} {c:Caps} (hc:Strict A c) (s:Shape) (d:ℕ)
    (hd:s.j≤s.b+d) (h₁:s.j≤2*s.b+s.t) (h₂:3*s.t≤s.j):
    mix A c s + mix A c (widen s (2*d)) = 2*mix A c (widen s d):=by
  obtain ⟨a,ha⟩:=expansion A c s
  obtain ⟨b,hb⟩:=expansion A c (widen s (2*d))
  obtain ⟨e,he⟩:=expansion A c (widen s d)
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
end Jet91.Boundary
