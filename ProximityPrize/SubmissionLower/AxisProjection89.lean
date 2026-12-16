import ProximityPrize.SubmissionLower.AxisRows89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

open NativeGraphExceptional (den rhs den_ne)
open NativeProjectedWitness (graph_eq axis_clear)
open TerminalProjection (cleared)
variable {G:Pade.Row SeedField} {b j x y e k:ℕ}

def proj (N:Native G) (j:ℕ) : Jet →ₗ[FX] Equation where
  toFun Q := cleared (den N) (rhs N) Q j
  map_add' P Q := Polynomial.sum_add_index P Q (fun i a=>a * (rhs N)^i * (den N)^(j-i)) (fun _=>by simp) (fun _ _ _=>by ring)
  map_smul' c Q := by
    unfold cleared
    rw [Polynomial.sum_smul_index' Q c (fun i a=>a * (rhs N)^i * (den N)^(j-i)) (fun _=>by simp)]
    simp only [RingHom.id_apply,Polynomial.sum,Finset.smul_sum,smul_mul_assoc]

theorem proj_zero (N:Native G) (gp:G.primitive) {j:ℕ} (cap:P.natDegree≤j)
    (zero:proj N j P=0) : N.poly∣P := by
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Equation)
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
  by_contra avoid
  have eq:=graph_eq N gp
  apply TerminalProjection.integral_nonzero_of_avoids (den N) (rhs N) P j
    cap (den_ne N gp) (eq ▸ N.primitive) (eq ▸ avoid)
  exact zero

theorem proj_width (N:Native G) (gp:G.primitive) (sh:Rows P b j x y) (jl:j≤900) :
    (proj N j P).natDegree ≤ b+900*G.graphDegree ∧
    axisDegree (proj N j P) 0 ≤ x+900*axis N.poly 0 ∧
    axisDegree (proj N j P) 1 ≤ y+j*axis N.poly 1 := by
  have info:=NativeGraphMarks.equation_degrees N gp
  have width:=TerminalProjection.ordinate_width (den N) (rhs N) P j G.graphDegree b
    sh.top (by unfold Pade.Row.graphDegree;omega) info.1 info.2
    (fun i hi=>sh.cap i (mem_support_iff.mp hi))
  have sx:=axis_clear N P 0 j x (axis N.poly 0) sh.top
    ((axis_le ..).mp sh.fst) ((axis_le ..).mp le_rfl)
  have sy:=axis_clear N P 1 j y (axis N.poly 1) sh.top
    ((axis_le ..).mp sh.snd) ((axis_le ..).mp le_rfl)
  refine ⟨?_,sx.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ jl) _),sy⟩
  refine width.trans (Nat.add_le_add_left ?_ _)
  rw [mul_comm]
  exact Nat.mul_le_mul jl (Nat.sub_le ..)

theorem proj_rank (N:Native G) (gp:G.primitive)
    (h:NativeWitnessBank.witnessed N {q} H)
    (small:e≤axisDegree H 1) (jl:j≤900)
    (V:Submodule FX Jet) (shape:∀ P∈V,Rows P b j x y)
    (ord:∀ P∈V,OrderAt q P k) :
    finrank FX ((proj N j).comp V.subtype).range ≤
    (b+900*G.graphDegree+1)*(x+900*axis N.poly 0+1)*(y+j*axis N.poly 1+1-e*k) := by
  let U:=![x+900*axis N.poly 0,y+j*axis N.poly 1]
  let spent:=![0,e*k]
  have pay:∀ z,spent z≤axisDegree (H^k) z:=by
    intro z
    rw [axisDegree_pow h.1.primitive.ne_zero]
    fin_cases z
    · exact Nat.zero_le _
    · change e*k≤k*axisDegree H 1
      rw [mul_comm e]
      exact Nat.mul_le_mul_left k small
  have r:=KoalaRect.rank_rect_multiples_le ((proj N j).comp V.subtype).range
    (g:=H^k) (pow_ne_zero _ h.1.primitive.ne_zero) (a:=b+900*G.graphDegree+1)
    (yspent:=0) (U:=U) (spent:=spent) (Nat.zero_le _) pay ?_
  · simpa only [U,spent,Matrix.cons_val_zero,Matrix.cons_val_one,Nat.sub_zero] using
      (Module.finrank_le_of_rank_le r)
  · rintro c ⟨⟨P,pv⟩,rfl⟩ _
    obtain ⟨m,l,r⟩:=proj_width N gp (shape P pv) jl
    refine ⟨Nat.lt_succ_of_le m,?_,h.2 P j k (shape P pv).top ?_⟩
    · intro i z
      fin_cases z
      · exact (axisDegree_le_iff ..).mp l i
      · exact (axisDegree_le_iff ..).mp r i
    · simpa using ord P pv

end Research6966.AxisWitness89
end

