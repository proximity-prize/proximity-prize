import ProximityPrize.SubmissionBinaryLower.JetNear39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u A : F)
def t1 : F := A*g1 s u/g s u
def t2 : F := A^3*g2 s u/g s u
def t3 : F := A^4*g3 s u/g s u
def t4 : F := A^7*g4 s u/g s u

theorem cleared (hu : u ≠ 0) (hg : g s u ≠ 0) :
    psiV s u A = A^2*(t3 s u A)^2+t2 s u A*t4 s u A+
      t2 s u A*A^3*(A/u)^4*(1+u/g s u) ∧
    auxV s u A = A*(A/u+t1 s u A)*(A/u*t2 s u A+t3 s u A)+(t2 s u A)^2 := by
  unfold psiV auxV raw t1 t2 t3 t4
  rw [low_eq,alt_eq]
  constructor <;> field_simp <;> ring

variable (d : Hasse F) (J e : F)

theorem first_chain (he : e*u=J) :
    let A := e*d.d1 J+J*d.d1 e
    let B := num2 d J e
    let C := num3 d J e
    let f := g s u
    A*g1 s u=e^2*d.d1 f ∧
    A^3*g2 s u=A*e^4*d.d2 f+e^3*B*d.d1 f ∧
    A^4*g3 s u=A*e^6*d.d3 f+e^4*C*d.d1 f := by
  dsimp only
  obtain ⟨a,b,c,_⟩ := ratio_chain d J e u he
  obtain ⟨x,y,z,_⟩ := d.chain s u
  rw [←a,←b,←c,x,y,z]
  refine ⟨by ring,?_,?_⟩
  · linear_combination -CharTwo.two_eq_zero (R:=F)*(e^6*d.d1 u*d.d2 u*g1 s u)
  · linear_combination -CharTwo.two_eq_zero (R:=F)*(e^8*d.d1 u*d.d3 u*g1 s u)

variable (p : Place F)
theorem jet_lowers (h : e*u=J) (hg : g s u ≠ 0)
    {a b c r t n₁ n₂ n₃ n₄ j₁ j₂ j₃ j₄ : ℤ}
    (ha : p.lb (e*d.d1 J+J*d.d1 e) a) (hb : p.lb (num2 d J e) b)
    (hc : p.lb (num3 d J e) c) (hr : p.lb (num4 d J e) r) (ht : p.lb e t)
    (h1 : p.lb (d.d1 (g s u)) n₁) (h2 : p.lb (d.d2 (g s u)) n₂)
    (h3 : p.lb (d.d3 (g s u)) n₃) (h4 : p.lb (d.d4 (g s u)) n₄)
    (cap :
      let n := p.ord (g s u)
      j₁+n ≤ 2*t+n₁ ∧ j₂+n ≤ a+4*t+n₂ ∧ j₂+n ≤ 3*t+b+n₁ ∧
      j₃+n ≤ a+6*t+n₃ ∧ j₃+n ≤ 4*t+c+n₁ ∧
      j₄+n ≤ 3*a+8*t+n₄ ∧ j₄+n ≤ 2*a+7*t+b+n₃ ∧ j₄+n ≤ a+6*t+2*b+n₂ ∧
      j₄+n ≤ 5*t+2*a+r+n₁ ∧ j₄+n ≤ 5*t+3*b+n₁ ∧ j₄+n ≤ 5*t+a+b+c+n₁) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (t1 s u A) j₁ ∧ p.lb (t2 s u A) j₂ ∧ p.lb (t3 s u A) j₃ ∧ p.lb (t4 s u A) j₄ := by
  dsimp only [t1,t2,t3,t4] at cap ⊢
  obtain ⟨x,y,z⟩ := first_chain s u d J e h
  rw [x,y,z]
  refine ⟨(((ht.power 2 (by decide)).mul h1).div hg).weaken (by omega),?_,?_,?_⟩
  · have a1 := (ha.mul (ht.power 4 (by decide))).mul h2
    have a2 := ((ht.power 3 (by decide)).mul hb).mul h1
    exact (((a1.weaken (m:=j₂+p.ord (g s u)) (by omega)).add (a2.weaken (by omega))).div hg).weaken (by omega)
  · have a1 := (ha.mul (ht.power 6 (by decide))).mul h3
    have a2 := ((ht.power 4 (by decide)).mul hc).mul h1
    exact (((a1.weaken (m:=j₃+p.ord (g s u)) (by omega)).add (a2.weaken (by omega))).div hg).weaken (by omega)
  · exact ((p.fourth_lb d s J e u h ha hb hc hr ht h1 h2 h3 h4 (k:=j₄+p.ord (g s u))
      (by omega)).div hg).weaken (by omega)

theorem normalized_lowers (hu : u≠0) (hg : g s u≠0)
    {a l b j₁ j₂ j₃ j₄ v w : ℤ} (ha : p.lb A a) (hl : p.lb (A/u) l) (hf : p.lb (u/g s u) b)
    (h1 : p.lb (t1 s u A) j₁) (h2 : p.lb (t2 s u A) j₂) (h3 : p.lb (t3 s u A) j₃)
    (h4 : p.lb (t4 s u A) j₄)
    (cap :
      v ≤ 2*a+2*j₃ ∧ v ≤ j₂+j₄ ∧ v ≤ j₂+3*a+4*l+min 0 b ∧
      w ≤ a+min l j₁+min (l+j₂) j₃ ∧ w ≤ 2*j₂) :
    p.lb (psiV s u A) v ∧ p.lb (auxV s u A) w := by
  obtain ⟨x,y⟩ := cleared s u A hu hg
  rw [x,y]
  have z : p.lb (1:F) 0 := Or.inr (one_zero p).ge
  have f := (z.weaken (m:=min 0 b) (by omega)).add (hf.weaken (by omega))
  have P := (hl.weaken (m:=min l j₁) (by omega)).add (h1.weaken (by omega))
  have Q := ((hl.mul h2).weaken (m:=min (l+j₂) j₃) (by omega)).add (h3.weaken (by omega))
  exact ⟨(((((ha.power 2 (by decide)).mul (h3.power 2 (by decide))).weaken (by omega)).add
    ((h2.mul h4).weaken (by omega))).add
      ((((h2.mul (ha.power 3 (by decide))).mul (hl.power 4 (by decide))).mul f).weaken (by omega))),
    (((ha.mul P).mul Q).weaken (by omega)).add ((h2.power 2 (by decide)).weaken (by omega))⟩

theorem global39 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t= -1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0) (u0 : p.ord u ≤ 0) {P z : ℤ}
    (hz : 2*z≤P) (z0 : 0≤z) (den : p.lb e (-z))
    (a : p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b : p.lb (e*d.d2 J+J*d.d2 e) (-P))
    (c : p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r : p.lb (e*d.d4 J+J*d.d4 e) (-P)) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (psiV s u A) (-10*P+min 0 (p.ord (u/g s u)-4*p.ord u)) ∧ p.lb (auxV s u A) (-6*P) := by
  obtain ⟨e1,e2,e3,_⟩ := p.jet_bounds d hc ht (Or.inr htv) e (-z) den
  obtain ⟨B,C,D⟩ := p.coeff_lb d den (e1.weaken (by omega)) (e2.weaken (by omega))
    (e3.weaken (by omega)) a b c r
  have g0 : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨g1',g2',g3',g4'⟩ := p.jet_bounds d hc ht (Or.inr htv) _ _ g0
  obtain ⟨q1,q2,q3,q4⟩ := jet_lowers s u d J e p hu hg a B C D den g1' g2' g3' g4'
    (j₁:= -P) (j₂:= -3*P) (j₃:= -4*P) (j₄:= -7*P) (by omega)
  exact normalized_lowers s u _ p un hg a (a.div un) (b:=p.ord (u/g s u))
    (Or.inr (le_refl _)) q1 q2 q3 q4 (by omega)
end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
