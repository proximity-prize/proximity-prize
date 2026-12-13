import ProximityPrize.SubmissionBinaryLower.JetFinite39

namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u A : F)

/-- Relative to g+u both numerator expressions are quadratic. -/
theorem shifted42 (hu : u ≠ 0) (hg : g s u ≠ 0) (hr : g (plusOne s) u ≠ 0) :
    let r := plusOne s
    let ratio := g r u/g s u
    psiV s u A = (A^2*(t3 r u A)^2+t2 r u A*t4 r u A+
      t2 r u A*A^3*(A/u)^4)*ratio^2 ∧
    auxV s u A = auxV r u A*ratio^2 := by
  dsimp only
  constructor
  · unfold psiV raw t2 t3 t4
    rw [low_eq, ← shift_g]
    change A^10*(u^4*(g3 (plusOne s) u)^2+
      g2 (plusOne s) u*(g (plusOne s) u+u^4*g4 (plusOne s) u))/
      (u^4*g s u^2) = _
    field_simp
    ring
  · unfold auxV
    change A^6*alt (plusOne s) u/(u^2*g s u^2) = _
    field_simp

variable (d : Hasse F) (J e : F) (p : Place F)

theorem multiple42 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0)
    {f : F} (hf : u/g s u=f) (hp : f+1≠0)
    {m z : ℤ} (hm : 2≤m) (hz : 0≤z) (eo : p.ord e=z) (uo : p.ord u=m-z)
    (am : m-1≤p.ord (e*d.d1 J+J*d.d1 e))
    (b : p.lb (num2 d J e) 0) (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (psiV s u A) (2*p.ord (f+1)-2+6*z) ∧
    p.lb (auxV s u A) (2*p.ord (f+1)-2) := by
  let A := e*d.d1 J+J*d.d1 e
  let w := plusOne s
  have ratio : g w u/g s u=f+1 := by rw [shift_g,add_div,div_self hg,hf,add_comm]
  have hw : g w u ≠ 0 := by
    intro hn
    rw [hn,zero_div] at ratio
    exact hp ratio.symm
  have ac : p.lb A (m-1) := Or.inr am
  have l : p.lb (A/u) (z-1) := (ac.div un).weaken (by omega)
  have den : p.lb e z := Or.inr eo.ge
  have gv : p.lb (g w u) (p.ord (g w u)) := Or.inr (le_refl _)
  obtain ⟨a1,a2,a3,a4⟩ := p.jet_bounds d hc ht (Or.inl htv) _ _ gv
  obtain ⟨q1,q2,q3,q4⟩ := jet_lowers w u d J e p hu hw ac b c r den a1 a2 a3 a4
    (j₁:= -1) (j₂:=3*z-1) (j₃:=4*z-2) (j₄:=5*z-1) (by omega)
  have hψ : p.lb (A^2*(t3 w u A)^2+t2 w u A*t4 w u A+
      t2 w u A*A^3*(A/u)^4) (6*z-2) :=
    ((((ac.power 2 (by decide)).mul (q3.power 2 (by decide))).weaken (by omega)).add
      ((q2.mul q4).weaken (by omega))).add
      (((q2.mul (ac.power 3 (by decide))).mul (l.power 4 (by decide))).weaken (by omega))
  have fv : p.lb (u/g w u) (p.ord (u/g w u)) := Or.inr (le_refl _)
  have ha := (normalized_lowers w u A p un hw ac l fv q1 q2 q3 q4
    (v:=min 0 (p.ord (u/g w u))-2) (w:= -2) (by omega)).2
  have hratio : p.lb (g w u/g s u) (p.ord (f+1)) := Or.inr (by rw [ratio])
  obtain ⟨x,y⟩ := shifted42 s u A un hg hw
  change p.lb (psiV s u A) _ ∧ p.lb (auxV s u A) _
  rw [x,y]
  have hs := hratio.power 2 (by decide)
  exact ⟨(hψ.mul hs).weaken (by omega),(ha.mul hs).weaken (by omega)⟩

end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
