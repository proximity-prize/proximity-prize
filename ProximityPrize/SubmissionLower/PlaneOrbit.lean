import ProximityPrize.SubmissionLower.Arc012
set_option linter.all false
set_option Elab.async false

set_option linter.unusedSectionVars false

/- AsterNewPoint71 -/
section
/-! A fresh rational point specializes to the original jet, and every short
physical equation at the original jet holds at the fresh point. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}

def planePoint (E H : Type) [Field E] [Field H] [Algebra (Polynomial F) H] [Algebra E H]
    (P Q : Polynomial F) : MvPolynomial Coord E →ₐ[E] H :=
  MvPolynomial.aeval (fun i : Coord => if i = 3 then 0 else newJet H P Q i)

structure PlaneOld (k : Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
    (φ : MvPolynomial Coord E →+* F) (δ₀ : Derivation ℤ F F) (P Q : Polynomial F) : Prop where
  old : Physical δ₀ (baseMap φ (algebraMap (Polynomial k) E Polynomial.X))
    (φ (MvPolynomial.X 0)) P Q
  scale : ∀ a : k, baseMap φ (lifted E a) = algebraMap k F a
  fixed : ∀ a : k, δ₀ (algebraMap k F a) = 0
  jets : ∀ i : Coord, φ (MvPolynomial.X i) = if i = 3 then 0 else δ₀^[i.val] (φ (MvPolynomial.X 0))

variable [Algebra E H] [Algebra k F]
variable (h : PlaneOld k φ δ₀ P Q) (hf : Fresh k F E H)

theorem planePoint_var (P Q : Polynomial F) (i : Coord) :
    planePoint E H P Q (MvPolynomial.X i) = if i = 3 then 0 else newJet H P Q i := by
  rw [planePoint,MvPolynomial.aeval_X]

include h hf in
theorem PlaneOld.specialize :
    RingHom.ker (planePoint E H P Q).toRingHom ≤ RingHom.ker φ := by
  refine same_prime (v:=baseMap φ (ν Polynomial.X)) (fun a => ?_) (fun i => ?_)
  · change Same _ _ (planePoint E H P Q (MvPolynomial.C a))
    rw [show planePoint E H P Q (MvPolynomial.C a) = algebraMap E H a from
      (planePoint E H P Q).commutes _]
    exact hf.same (baseMap φ) h.scale a
  · change Same _ _ (planePoint E H P Q (MvPolynomial.X i))
    rw [h.jets i,planePoint_var]
    split
    · exact ⟨0,1,by simp,by simp,by simp⟩
    exact h.old.same_jet i

include h hf in
theorem PlaneOld.lift (R : MvPolynomial Coord (Polynomial k))
    (hR : Sheet Fin.val N g R) (hs : φ (MvPolynomial.map ν R) = 0)
    (hn : ∀ i < g+N*102332,(i+1:F) ≠ 0) :
    planePoint E H P Q (MvPolynomial.map ν R) = 0 := by
  have hq : Q ≠ 0 := fun hh => h.old.live (by rw [hh,eval_zero])
  refine Cleared.continue_value (clear_terms (φ:=φ)
    (ψ:=(planePoint E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
    h.old.deriv hq hn hs
  · intro p
    refine ⟨p.map (algebraMap k F),coeffDer_map _ h.fixed _,?_,?_,?_⟩
    · exact (natDegree_map_le ..).trans (by omega)
    · rw [pow_zero,mul_one,same_map (baseMap φ) h.scale]
      rfl
    · rw [pow_zero,mul_one,←hf]
      exact ((planePoint E H P Q).commutes _).symm
  · intro j
    change Cleared _ _ _ _ _ _ (planePoint E H P Q (MvPolynomial.X j))
    rw [h.jets j,planePoint_var]
    split
    · exact Cleared.zero
    exact h.old.jet_cleared _

theorem PlaneOld.extend {R : MvPolynomial Coord E} (h : PlaneOld k φ δ₀ P Q) (hf : Fresh k F E H)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hR : R ∈ RingHom.ker φ) (hr : ShortEq k R) :
    R ∈ RingHom.ker (planePoint E H P Q).toRingHom := by
  obtain ⟨S,N',g',hs,hn,rfl⟩ := hr
  refine h.lift hf S hs hR ?_
  intro i hi
  have hh := (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr
    (hchar i (by omega))
  rwa [map_add,map_natCast,map_one] at hh

end Aster71
end
end

/- AsterJetOrbit71 -/
section
/-! On the coordinate plane, the three known velocities determine
the remaining differential equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}

variable {R : MvPolynomial Coord E}

def planeMotion (d : Derivation ℤ E E) (Q : MvPolynomial Coord E) :=
  Implicit.motion d (after 2) Q 2 0

theorem plane_fixed (d : Derivation ℤ E E) (Q : MvPolynomial Coord E) :
    (planeMotion d Q).differential d Q = 0 := by
  have h := Implicit.delta_Q d (after 2) Q 2
  rw [Implicit.delta,dr_apply] at h
  unfold planeMotion Motion.differential
  rw [dr_apply]
  simp only [Implicit.motion,mul_assoc]
  rw [←mul_sum,←mul_add,h,mul_zero]

theorem plane_rate (d : Derivation ℤ E E) (Q : MvPolynomial Coord E) :
    (planeMotion d Q).differential d (planeMotion d Q).D =
      (planeMotion d Q).D * (planeMotion d Q).R := by
  have he (P : MvPolynomial Coord E) :
      (planeMotion d Q).differential d P =
        pderiv 2 Q * (Implicit.delta d (after 2) Q 2 P) := by
    unfold planeMotion Motion.differential Implicit.delta
    rw [dr_apply,dr_apply]
    simp only [Implicit.motion,mul_add,mul_sum,mul_assoc]
  rw [he]
  simp only [planeMotion,Implicit.motion,Derivation.leibniz,smul_eq_mul]
  ring

theorem plane_next (d : Derivation ℤ E E) (R : MvPolynomial Coord E)
    (i : Coord) (hi : i < 2) :
    (planeMotion d R).v i = (planeMotion d R).D * MvPolynomial.X ⟨i.val+1,by omega⟩ := by
  simp only [planeMotion,Implicit.motion,Implicit.W,ite_eq_right hi.ne,sub_zero,after,
    dite_eq_left hi,mul_assoc]

theorem Orbit.plane_lower (h : Orbit φ (planeMotion d R) d δ₀) :
    ∀ i : Coord,i ≤ 2 → φ (MvPolynomial.X i) = δ₀^[i.val] (φ (MvPolynomial.X 0)) := by
  have he (i : Coord) (hi : i < 2) :
      φ (MvPolynomial.X ⟨i.val+1,by omega⟩) = δ₀ (φ (MvPolynomial.X i)) := by
    have hh := h.coeff (MvPolynomial.X i)
    rw [Motion.differential,dr_X,plane_next _ _ i hi,map_mul] at hh
    exact mul_left_cancel₀ h.denom hh
  intro i hi
  fin_cases i
  · rfl
  · exact he 0 (by decide)
  · exact (he 1 (by decide)).trans (congrArg δ₀ (he 0 (by decide)))
  · exact False.elim ((by decide : ¬(3:Fin 4) ≤ 2) hi)

theorem plane_velocity (hd : ∀ c,δ (ψ (C c)) = ψ (C (d c)))
    (hv : ∀ i : Coord, i ≠ 2 → ψ (M.v i) = ψ M.D * δ (ψ (MvPolynomial.X i)))
    (R : MvPolynomial Coord E) :
    ψ (M.differential d R) - ψ M.D*δ (ψ R) =
      (ψ (M.v 2) - ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 R) := by
  induction R using MvPolynomial.induction_on with
  | C c => rw [Motion.differential,dr_C,map_mul,hd,pderiv_C,map_zero,mul_zero,sub_self]
  | add p q hp hq =>
    simp only [map_add]
    linear_combination hp + hq
  | mul_X p i hp =>
    have hi : ψ (M.differential d (MvPolynomial.X i)) - ψ M.D*δ (ψ (MvPolynomial.X i)) =
        (ψ (M.v 2) - ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 (MvPolynomial.X i)) := by
      rw [Motion.differential,dr_X]
      by_cases he : i=2
      · subst i; rw [pderiv_X_self,map_one,mul_one]
      rw [pderiv_X_of_ne he,map_zero,mul_zero,hv i (by omega),sub_self]
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul]
    linear_combination ψ p * hi + ψ (MvPolynomial.X i) * hp

theorem orbit_plane (hd : ∀ c,δ (ψ (C c)) = ψ (C (d c)))
    (hv : ∀ i : Coord, i ≠ 2 → ψ (M.v i) = ψ M.D * δ (ψ (MvPolynomial.X i)))
    (hq : ψ R = 0) (hp : ψ (pderiv 2 R) ≠ 0) (hM : M.differential d R = 0)
    (hD : ψ M.D ≠ 0) (hr : M.differential d M.D = M.D*M.R) : Orbit ψ M d δ := by
  have hh := plane_velocity hd hv R
  rw [hq,hM,map_zero,map_zero,mul_zero,sub_zero] at hh
  have he := (mul_eq_zero.mp hh.symm).resolve_right hp
  have h (p : MvPolynomial Coord E) := plane_velocity hd hv p
  have ha (p : MvPolynomial Coord E) : ψ (M.differential d p) = ψ M.D * δ (ψ p) := by
    apply sub_eq_zero.mp
    rw [h,he,zero_mul]
  refine ⟨ha,hD,mul_left_cancel₀ hD ?_⟩
  rw [←ha,hr,map_mul]

end Aster71
end
end

/- AsterNewOrbit71 -/
section
/-! Scalar jet motions on independent centers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}

variable {R : MvPolynomial Coord E}

variable [Algebra k F] [Algebra E H]

theorem PlaneOld.orbit (h : PlaneOld k φ δ₀ P Q)
    (hf : Fresh k F E H) (he : NaturalDeriv k d) (hd : NaturalDeriv F δ)
    (hR : planePoint E H P Q R = 0) (hs : φ (pderiv 2 R) ≠ 0) :
    Orbit (planePoint E H P Q).toRingHom (planeMotion d R) d δ := by
  let g := planePoint E H P Q
  have hp : g (pderiv 2 R) ≠ 0 := fun h' => hs (h.specialize hf h')
  have hD : g (planeMotion d R).D ≠ 0 := by
    change g (pderiv 2 R*pderiv 2 R) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hp hp
  refine orbit_plane ?_ ?_ hR hp (plane_fixed ..) hD (plane_rate ..)
  · intro c
    change δ (g (C c)) = g (C (d c))
    have hc (a : E) : g (C a) = algebraMap E H a := g.commutes a
    rw [hc,hc,hf.deriv he hd]
  · intro i hi
    by_cases hi₃ : i = 3
    · subst i
      change g ((planeMotion d R).v 3) = g (planeMotion d R).D*δ (g (MvPolynomial.X 3))
      have hz : (planeMotion d R).v 3 = 0 := by
        simp [planeMotion,Implicit.motion,Implicit.W,after]
      unfold g
      rw [hz,map_zero,planePoint_var,ite_eq_left rfl,map_zero,mul_zero]
    have hil : i < 2 := by omega
    have his : (⟨i.val+1,by omega⟩ : Coord) ≠ 3 := by intro hh; have hf := congrArg Fin.val hh; change i.val+1 = 3 at hf; omega
    change g ((planeMotion d R).v i) = g (planeMotion d R).D*δ (g (MvPolynomial.X i))
    rw [plane_next _ _ i hil,map_mul]
    congr 1
    unfold g
    rw [planePoint_var,planePoint_var,ite_eq_right his,ite_eq_right hi₃,h.old.new_value hd,h.old.new_value hd]
    exact Function.iterate_succ_apply' _ _ _

theorem Reconstruction.plane_old (h : Reconstruction φ b ι (ν Polynomial.X)
    (planeMotion d R) d n s) (he : NaturalDeriv k d)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hc' : ∀ a,d (ι a) = 0) (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hn : 0 < n) (hs : s ≤ 37236)
    (hx : φ (MvPolynomial.X 3) = 0) :
    PlaneOld k φ h.deriv h.num h.den := by
  refine ⟨h.physical hc' he.var hf hn hs,hc,?_,?_⟩
  · intro c
    have hd : h.deriv (baseMap φ (lifted E c)) =
        baseMap φ (d (lifted E c)) := h.orbit.base _
    rw [←hc,hd,he.constant,map_zero]
  intro i
  split
  · subst i
    exact hx
  exact h.orbit.plane_lower i (by omega)

end Aster71
end
end
