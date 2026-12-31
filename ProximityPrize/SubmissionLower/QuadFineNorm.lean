import ProximityPrize.SubmissionLower.QuadQuarticFinish

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


section Algebra
variable {S T : Type} [CommRing S] [CommRing T] (c : Coef S)

def normal : Coef S :=
  ⟨1,1,c.e*c.p,c.e^3*c.q,c.E*c.r,c.E*c.e^2*c.s,c.E*c.e^4*c.t,c.E*c.e^6*c.l⟩

theorem normalize_map (φ : S →+* T) : normal (c.map φ) = (normal c).map φ := by
  simp only [normal,Coef.map,map_one,map_mul,map_pow]

theorem leading :
    c.e^2 * ((normal c).a 1) = c.E*c.A ∧ ((normal c).b 1) = c.E*c.B := by
  simp only [normal,Coef.a,Coef.b,Coef.f,Coef.A,Coef.B,Coef.D,Coef.F]
  constructor <;> ring

theorem nondegenerate [IsDomain S] (h : c.A ≠ 0 ∨ c.B ≠ 0) (hE : c.E ≠ 0) :
    (normal c).a 1 ≠ 0 ∨ (normal c).b 1 ≠ 0 := by
  obtain ⟨ha,hb⟩ := leading c
  rw [hb]
  rcases h with h|h
  · left
    exact right_ne_zero_of_mul (a:=c.e^2) (by rw [ha]; exact mul_ne_zero hE h)
  exact Or.inr (mul_ne_zero hE h)

theorem transformed (V W : S) (h : c.R V W = 0) :
    (normal c).eqn 1 (c.e^2*V) (c.e^3*c.E*W) := by
  simp only [normal,Coef.eqn]
  unfold Coef.R Coef.Z at h
  linear_combination (c.e^6*c.E)*h

theorem value (V W : S) : (normal c).spectral 1 (c.e^2*V) (c.e^3*c.E*W) =
    c.e^3*(2*c.E*W + (c.e*V^2+c.p*V+c.q)) := by
  simp only [normal,Coef.spectral]
  ring

theorem divide_through {U V W D α : S} (hα : D*α=1)
    (hV : V=α*U) (hW : ∃ J, W=α^3*J ∧
      c.E*J^2+(c.e*U^2+c.p*U*D+c.q*D^2)*D*J+
       (c.r*U^3+c.s*U^2*D+c.t*U*D^2+c.l*D^3)*D^3=0) :
    c.R V W = 0 := by
  obtain ⟨J,hJ,h⟩ := hW
  have hu : U = D*V := by rw [hV,←mul_assoc,hα,one_mul]
  have hj : J = D^3*W := by rw [hJ,←mul_assoc,←mul_pow,hα,one_pow,one_mul]
  have hc : D^6*c.R V W = 0 := by
    rw [hu,hj] at h
    unfold Coef.R Coef.Z
    linear_combination h
  rw [←one_mul (c.R V W),←one_pow (n:=6),←hα,mul_pow,mul_comm (D^6),mul_assoc,hc,mul_zero]

end Algebra

structure Low (c : Coef K[X]) : Prop extends Small c where
  hE : c.E.natDegree ≤ 1

theorem low_curve (ι : k →+* K) (ξ y γ s : K) (hw : weightedTotalDegree Fin.val H ≤ 7) :
    Low (coef H (curve ι ξ y γ s)) := by
  refine ⟨small_curve ι ξ y γ s hw,(curve_width ι ξ y γ s (part H 0 2)).trans ?_⟩
  by_cases h : part H 0 2=0
  · simp [h]
  have := part_degree hw h
  omega

theorem width {c : Coef K[X]} (hc : Low c) :
    ((normal c).a 1).natDegree ≤ 6 ∧ ((normal c).b 1).natDegree ≤ 8 ∧
    ((normal c).u 1).natDegree ≤ 2 ∧ ((normal c).w 1).natDegree ≤ 4 := by
  obtain ⟨⟨he,hp,hq,hr,hs,ht,hl⟩,hE⟩ := hc
  have mm {A B : K[X]} {m n : ℕ} (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ n) :
      (A*B).natDegree ≤ m+n := (natDegree_mul_le ..).trans (Nat.add_le_add ha hb)
  have minus {A B : K[X]} {m : ℕ} (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ m) :
      (A-B).natDegree ≤ m := (natDegree_sub_le ..).trans (max_le ha hb)
  have two : (2 : K[X]).natDegree ≤ 0 := (natDegree_natCast 2).le
  have he' (n : ℕ) : (c.e^n).natDegree ≤ 0 := by rw [natDegree_pow,Nat.eq_zero_of_le_zero he,mul_zero]
  have hpr : (c.e*c.p-c.E*c.r).natDegree ≤ 2 := minus (mm he hp) (mm hE hr)
  have hf : (c.E*c.e^2*c.s-(c.e*c.p-c.E*c.r)*(c.E*c.r)).natDegree ≤ 4 :=
    minus (mm (mm hE (he' 2)) hs) (mm hpr (mm hE hr))
  have hq' := minus (mm (he' 3) hq) hf
  simp only [normal,Coef.a,Coef.b,Coef.f,Coef.u,Coef.w,one_mul,mul_one,one_pow]
  refine ⟨minus ((natDegree_add_le ..).trans (max_le (mm (mm hE hr) hq') (mm hpr hf)))
    (mm (mm hE (he' 4)) ht), minus (mm hf hq') (mm (mm hE (he' 6)) hl),
    minus (mm he hp) (mm two (mm hE hr)),minus (mm (he' 3) hq) (mm two hf)⟩

end Fine

end Aster71.Plane.QuadTaylor.Singular
end
