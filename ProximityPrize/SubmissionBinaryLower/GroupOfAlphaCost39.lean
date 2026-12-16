import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.JetInterface

-- Source unit JetSkip41.lean
section UnitOfJetSkip41
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F) (s : Coeff F) (u : F)

/-- A second derivative still has a useful price when the two older
higher-order tests vanish. -/
def Skip41 (m b ν T : ℤ) : Prop :=
  -2 ≤ T ∧ (m=0 → b=0 → 0≤ T) ∧
  (m=1 → (b=4 → -1≤ T) ∧ (b=5 → 1≤ T) ∧
    (b=0 → (2≤ν → 0≤ T) ∧ (4≤ν → 3≤ T)))

theorem simple_two41 {A f : F} (hu : u≠0) (us : p.ord u=1) (hg : g s u≠0)
    (hn : A≠0) (az : p.ord A=0) (fn : f≠0) (fp : f+1≠0)
    (hf : g s u=u/f) (alt0 : alt s u=0) (tw : t2 s u A ≠ 0) :
    Skip41 1 (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)) := by
  have go : p.ord (g s u)=1-p.ord f := by rw [hf,p.div hu fn,us]
  have pay {n : ℤ} (ha : p.lb (g2 s u) n) :
      n-(1-p.ord f)≤ p.ord (t2 s u A) := by
    have z := (((p.power_lb hn 3).mul ha).div hg).resolve_left tw
    unfold t2
    omega
  have z1 : p.lb u 1 := Or.inr us.ge
  have z2 := p.power_lb hu 2
  have z3 := p.power_lb hu 3
  have z4 := p.power_lb hu 4
  have simple {n : ℤ} (lo : -4≤ n) (glo : p.lb (g s u) n) :
      p.lb (c1 s u) (-4) ∧ p.lb (c2 s u) (-4) ∧ p.lb (c3 s u) (-4) := by
    obtain ⟨_,b,c,d,_,t,i,j⟩ := p.weight_lower s u hu (Or.inl us) n glo
    have b0 := improve p (b:=0) b (by omega)
    have c0' := improve p (b:=0) c (by omega)
    have d0 := improve p (b:=0) d (by omega)
    have t0 := improve p (b:= -8) t (by omega)
    have i0 := improve p (b:= -8) i (by omega)
    have j0 := improve p (b:= -8) j (by omega)
    exact ⟨(b0.weaken (by omega)).add ((z4.mul t0).weaken (by omega)),
      (c0'.weaken (by omega)).add ((z4.mul i0).weaken (by omega)),
      (d0.weaken (by omega)).add ((z4.mul j0).weaken (by omega))⟩
  refine ⟨?_,fun h => by omega,fun _ => ⟨?_,?_,?_⟩⟩
  · obtain ⟨_,_,c,d,_,_,i,j⟩ := p.weight_lower s u hu (Or.inl us) (1-p.ord f) (Or.inr go.ge)
    have ch : p.lb (c2 s u) (1-p.ord f-2) := (c.weaken (by omega)).add ((z4.mul i).weaken (by omega))
    have dh : p.lb (c3 s u) (1-p.ord f-3) := (d.weaken (by omega)).add ((z4.mul j).weaken (by omega))
    have := pay (ch.add ((z1.mul dh).weaken (by omega)))
    omega
  · intro h
    obtain ⟨_,c,d⟩ := simple (n:=-4) (by omega) (Or.inr (by omega))
    have := pay (c.add ((z1.mul d).weaken (by omega)))
    omega
  · intro h
    obtain ⟨b,c,d⟩ := simple (n:=-4) (by omega) (Or.inr (by omega))
    have eq : g s u*c2 s u = u^4*(c3 s u)^2+
        (u*c1 s u+u^2*c2 s u+u^3*c3 s u)*c2 s u := by
      unfold g
      unfold alt at alt0
      linear_combination alt0-CharTwo.two_eq_zero (R:=F)*(u^4*(c3 s u)^2)
    have hi : p.lb (g s u*c2 s u) (-7) := by
      rw [eq]
      have tt := ((z1.mul b).add ((z2.mul c).weaken (by omega))).add
        ((z3.mul d).weaken (by omega))
      exact ((z4.mul (d.power 2 (by decide))).weaken (by omega)).add
        ((tt.mul c).weaken (by omega))
    have ch : p.lb (c2 s u) (-3) := by
      have hh := hi.div hg
      rw [mul_div_cancel_left₀ _ hg] at hh
      exact hh.weaken (by omega)
    have := pay (ch.add ((z1.mul d).weaken (by omega)))
    omega
  · intro h
    have hν : p.lb (g (plusOne s) u) (1+p.ord (f+1)) := by
      rw [shift_g,show g s u+u=u*(f+1)/f by rw [hf]; field_simp; ring]
      right
      rw [p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,h]; omega
    obtain ⟨_,_,c,d,_,_,i,j⟩ := p.weight_lower (plusOne s) u hu (Or.inl us) _ hν
    simp only [plusOne] at c d i j
    constructor
    · intro nr
      have ch : p.lb (c2 s u) 4 := ((improve p (b:=8) c (by omega)).weaken (by omega)).add
        ((z4.mul (improve p (b:=0) i (by omega))).weaken (by omega))
      have dh : p.lb (c3 s u) 0 := (improve p (b:=0) d (by omega)).add
        ((z4.mul (improve p (b:=0) j (by omega))).weaken (by omega))
      have := pay ((ch.weaken (m:=1) (by omega)).add ((z1.mul dh).weaken (by omega)))
      omega
    · intro nr
      have ch : p.lb (c2 s u) 4 := ((improve p (b:=8) c (by omega)).weaken (by omega)).add
        ((z4.mul (improve p (b:=0) i (by omega))).weaken (by omega))
      have dh : p.lb (c3 s u) 4 := ((improve p (b:=8) d (by omega)).weaken (by omega)).add
        ((z4.mul (improve p (b:=0) j (by omega))).weaken (by omega))
      have := pay (ch.add ((z1.mul dh).weaken (by omega)))
      omega

end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetSkip41

-- Source unit JetAdapter41.lean
section UnitOfJetAdapter41
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Polynomial B6407NativePlace
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u : F) (d : Hasse F) (J e : F) (p : Place F)
theorem global41 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t= -1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0) (u0 : p.ord u ≤ 0) {P z : ℤ}
    (hz : 2*z≤ P) (z0 : 0≤ z) (den : p.lb e (-z))
    (a : p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b : p.lb (e*d.d2 J+J*d.d2 e) (-P))
    (c : p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r : p.lb (e*d.d4 J+J*d.d4 e) (-P)) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (t2 s u A) (-3*P) := by
  obtain ⟨e1,e2,e3,_⟩ := p.jet_bounds d hc ht (Or.inr htv) e (-z) den
  obtain ⟨B,C,D⟩ := p.coeff_lb d den (e1.weaken (by omega)) (e2.weaken (by omega))
    (e3.weaken (by omega)) a b c r
  have g0 : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨g1',g2',g3',g4'⟩ := p.jet_bounds d hc ht (Or.inr htv) _ _ g0
  obtain ⟨q1,q2,q3,q4⟩ := jet_lowers s u d J e p hu hg a B C D den g1' g2' g3' g4'
    (j₁:= -P) (j₂:= -3*P) (j₃:= -4*P) (j₄:= -7*P) (by omega)
  exact q2
end Trial
namespace Native
open Trial
variable {F : Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d : Hasse (FractionRing F[X])}
variable (N : Native (F:=F) d)
include N

theorem global_jet41 (p : Place E)
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (infty : ∀ a : F[X], p.ord (φ a) = -(a.natDegree:ℤ))
    (s : Coeff E) (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0)
    (hg : g s (φ J / φ e) ≠ 0) (P : ℤ)
    (hz : 2*(e.natDegree:ℤ) ≤ P) (deg : e.natDegree ≤ J.natDegree)
    (cap : ∀ i : ℕ, ((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ P) :
    let A := φ ((J*e).derivative)
    let u := φ J / φ e
    p.lb (t2 s u A) (-3*P) := by
  have xn : φ (X : F[X]) ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
  have xt : p.ord (φ X) = -1 := by rw [infty,natDegree_X]; norm_num
  have q (i : ℕ) : p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P) := by
    right
    rw [← map_mul,← map_mul,← map_add,infty]
    exact neg_le_neg (cap i)
  dsimp only
  rw [← N.Wronskian J e]
  have uo : p.ord (φ J / φ e) ≤0 := by rw [p.div hJ he,infty,infty]; omega
  apply global41 s (φ J / φ e) d (φ J) (φ e) p (N.x_coordinate src) xn xt
    (mul_div_cancel₀ _ he) (div_ne_zero hJ he) hg uo hz (by omega)
  · exact Or.inr (infty e).ge
  · rw [N.map1,N.map1]
    exact q 1
  · rw [N.map2,N.map2]
    exact q 2
  · rw [N.map3,N.map3]
    exact q 3
  · rw [N.map4,N.map4]
    exact q 4


theorem finite_jet41 (p : Place E)
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (x : F) (place : ∀ a : F[X], p.ord (φ a) = (a.rootMultiplicity x : ℤ))
    (s : Coeff E) (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0)
    (ha : φ ((J*e).derivative) ≠ 0)
    (du : d.d1 (φ J / φ e)≠0) (ns : ∀ z : E, z^2≠φ J / φ e)
    (hg : g s (φ J / φ e) ≠ 0) (cop : p.ord (φ J)=1 → p.ord (φ e)=0)
    (f : E) (fn : f≠0) (fp : f+1≠0) (hf : g s (φ J / φ e)=φ J / φ e/f) :
    let A := φ ((J*e).derivative)
    let u := φ J / φ e
    let m := p.ord (φ J)
    alt s u=0 → t2 s u A≠0 → Skip41 m (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)) := by
  dsimp only
  intro ah tw
  by_cases hm : p.ord (φ J)=1
  · obtain ⟨av,us,_⟩ := (N.finite_jet_cap p src x place s J e hJ he ha hg).2.2.2.2.2.2 hm (cop hm)
    rw [hm]
    exact simple_two41 p s (φ J / φ e) (div_ne_zero hJ he) us hg ha av fn fp hf ah tw
  classical
  have xn : φ (X-C x) ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
  have xt : p.ord (φ (X-C x)) = 1 := by
    rw [place,rootMultiplicity_X_sub_C]; simp
  have regular (a : F[X]) : 0 ≤ p.ord (φ a) := by rw [place]; exact Int.natCast_nonneg _
  have den : p.lb (φ e) 0 := Or.inr (regular _)
  have jd := p.regular_jets d (N.translated_coordinate src x) xn xt (φ J) (Or.inr (regular _))
  have ed := p.regular_jets d (N.translated_coordinate src x) xn xt (φ e) den
  have base : p.lb (φ J) 0 := Or.inr (regular _)
  have q {x y : E} (hx : p.lb x 0) (hy : p.lb y 0) :
      p.lb (φ e*x+φ J*y) 0 := ((den.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
  obtain ⟨b,c,r⟩ := p.coeff_lb d den ed.1 ed.2.1 ed.2.2.1 (q jd.1 ed.1)
    (q jd.2.1 ed.2.1) (q jd.2.2.1 ed.2.2.1) (q jd.2.2.2 ed.2.2.2)
  have az : p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))) := by
    rw [N.Wronskian]
    exact Or.inr (le_refl _)
  let u := φ J / φ e
  have gv : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  have a0 := regular ((J*e).derivative)
  have den1 : p.lb (φ e) (p.ord (φ e)) := Or.inr (le_refl _)
  have z0 := regular e
  obtain ⟨a1,a2,a3,a4⟩ := p.jet_bounds d (N.translated_coordinate src x) xn (Or.inl xt) _ _ gv
  have hu : φ e*u=φ J := mul_div_cancel₀ _ he
  rw [←N.Wronskian] at tw ⊢
  obtain ⟨_,base2,_,_⟩ := jet_lowers s u d (φ J) (φ e) p hu hg az b c r den1 a1 a2 a3 a4
    (j₁:= -1) (j₂:= -2) (j₃:= -3) (j₄:= -4) (by omega)
  refine ⟨base2.resolve_left tw,?_,fun h => False.elim (hm h)⟩
  intro hz hf0
  by_cases hp : 1≤ p.ord (φ e)
  · obtain ⟨_,pole,_,_⟩ := jet_lowers s u d (φ J) (φ e) p hu hg az b c r den1 a1 a2 a3 a4
      (j₁:= -1) (j₂:= 0) (j₃:= -3) (j₄:= -4) (by omega)
    exact pole.resolve_left tw
  have gh : p.ord (g s u)=0 := by
    unfold u
    rw [hf,p.div (div_ne_zero hJ he) fn,p.div hJ he]
    omega
  obtain ⟨r1,r2,r3,r4⟩ := p.regular_jets d (N.translated_coordinate src x) xn xt (g s u)
    (Or.inr gh.ge)
  obtain ⟨_,reg,_,_⟩ := jet_lowers s u d (φ J) (φ e) p hu hg az b c r den1 r1 r2 r3 r4
    (j₁:= 0) (j₂:= 0) (j₃:= 0) (j₄:= 0) (by omega)
  exact reg.resolve_left tw
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetAdapter41

-- Source unit JetMore42.lean
section UnitOfJetMore42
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
    {m z : ℤ} (hm : 2≤ m) (hz : 0≤ z) (eo : p.ord e=z) (uo : p.ord u=m-z)
    (am : m-1≤ p.ord (e*d.d1 J+J*d.d1 e))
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
end UnitOfJetMore42

-- Source unit JetBridge42.lean
section UnitOfJetBridge42
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F) (s : Coeff F) (u : F)

/-- Unconditional local certificate for the second relative Hasse coefficient. -/
def Second42 (m b ν T : ℤ) : Prop :=
  -2 ≤ T ∧ (m=0 → b=0 → 0≤ T) ∧
  (m=1 → (b=4 → -1≤ T) ∧ (b=5 → 0≤ T) ∧
    (b=0 → (2≤ν → 0≤ T) ∧ (3≤ν → 3≤ T)))

theorem simple_two42 {A f : F} (hu : u≠0) (us : p.ord u=1) (hg : g s u≠0)
    (hn : A≠0) (az : p.ord A=0) (fn : f≠0) (fp : f+1≠0)
    (hf : g s u=u/f) (tw : t2 s u A ≠ 0) :
    Second42 1 (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)) := by
  have go : p.ord (g s u)=1-p.ord f := by rw [hf,p.div hu fn,us]
  have pay {n : ℤ} (ha : p.lb (g2 s u) n) :
      n-(1-p.ord f)≤ p.ord (t2 s u A) := by
    have z := (((p.power_lb hn 3).mul ha).div hg).resolve_left tw
    unfold t2
    omega
  have z1 : p.lb u 1 := Or.inr us.ge
  have z2 := p.power_lb hu 2
  have z3 := p.power_lb hu 3
  have z4 := p.power_lb hu 4
  have simple {n : ℤ} (lo : -4≤ n) (glo : p.lb (g s u) n) :
      p.lb (c1 s u) (-4) ∧ p.lb (c2 s u) (-4) ∧ p.lb (c3 s u) (-4) := by
    obtain ⟨_,b,c,d,_,t,i,j⟩ := p.weight_lower s u hu (Or.inl us) n glo
    have b0 := improve p (b:=0) b (by omega)
    have c0' := improve p (b:=0) c (by omega)
    have d0 := improve p (b:=0) d (by omega)
    have t0 := improve p (b:= -8) t (by omega)
    have i0 := improve p (b:= -8) i (by omega)
    have j0 := improve p (b:= -8) j (by omega)
    exact ⟨(b0.weaken (by omega)).add ((z4.mul t0).weaken (by omega)),
      (c0'.weaken (by omega)).add ((z4.mul i0).weaken (by omega)),
      (d0.weaken (by omega)).add ((z4.mul j0).weaken (by omega))⟩
  refine ⟨?_,fun h => by omega,fun _ => ⟨?_,?_,?_⟩⟩
  · obtain ⟨_,_,c,d,_,_,i,j⟩ := p.weight_lower s u hu (Or.inl us) (1-p.ord f) (Or.inr go.ge)
    have ch : p.lb (c2 s u) (1-p.ord f-2) := (c.weaken (by omega)).add ((z4.mul i).weaken (by omega))
    have dh : p.lb (c3 s u) (1-p.ord f-3) := (d.weaken (by omega)).add ((z4.mul j).weaken (by omega))
    have := pay (ch.add ((z1.mul dh).weaken (by omega)))
    omega
  · intro h
    obtain ⟨_,c,d⟩ := simple (n:=-4) (by omega) (Or.inr (by omega))
    have := pay (c.add ((z1.mul d).weaken (by omega)))
    omega
  · intro h
    obtain ⟨_,c,d⟩ := simple (n:=-4) (by omega) (Or.inr (by omega))
    have := pay (c.add ((z1.mul d).weaken (by omega)))
    omega
  · intro h
    have hν : p.lb (g (plusOne s) u) (1+p.ord (f+1)) := by
      rw [shift_g,show g s u+u=u*(f+1)/f by rw [hf]; field_simp; ring]
      right
      rw [p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,h]; omega
    obtain ⟨_,_,c,d,_,_,i,j⟩ := p.weight_lower (plusOne s) u hu (Or.inl us) _ hν
    simp only [plusOne] at c d i j
    constructor
    · intro nr
      have ch : p.lb (c2 s u) 4 := ((improve p (b:=8) c (by omega)).weaken (by omega)).add
        ((z4.mul (improve p (b:=0) i (by omega))).weaken (by omega))
      have dh : p.lb (c3 s u) 0 := (improve p (b:=0) d (by omega)).add
        ((z4.mul (improve p (b:=0) j (by omega))).weaken (by omega))
      have := pay ((ch.weaken (m:=1) (by omega)).add ((z1.mul dh).weaken (by omega)))
      omega
    · intro nr
      have ch : p.lb (c2 s u) 4 := ((improve p (b:=8) c (by omega)).weaken (by omega)).add
        ((z4.mul (improve p (b:=0) i (by omega))).weaken (by omega))
      have dh : p.lb (c3 s u) 4 := ((improve p (b:=8) d (by omega)).weaken (by omega)).add
        ((z4.mul (improve p (b:=0) j (by omega))).weaken (by omega))
      have := pay (ch.add ((z1.mul dh).weaken (by omega)))
      omega


def Higher42 (d : Trial) (m b ν T : ℤ) : Prop :=
  match d with
  | .psi => Trial.Local .psi m b ν T ∧ (2≤ m → 0<ν → 2*ν-2≤ T)
  | .aux => ∃ a c : ℤ, T=a+c ∧ Trial.Local .aux m b ν a ∧
        (2≤ m → 0<ν → 2*ν-2≤ a) ∧ Second42 m b ν c
  | .skip => Trial.Local .skip m b ν T

theorem Higher42.forget {k : Trial} {m b ν T : ℤ}
    (h : Higher42 k m b ν T) : Higher42 k m b 0 T := by
  cases k
  · exact ⟨Trial.Local.forget h.1,fun _ n => by omega⟩
  · obtain ⟨a,c,w,x,_,y⟩ := h
    refine ⟨a,c,w,Trial.Local.forget x,fun _ n => by omega,y.1,y.2.1,?_⟩
    exact fun m1 => ⟨(y.2.2 m1).1,(y.2.2 m1).2.1,fun _ => by omega⟩
  · exact Trial.Local.forget (k:=.skip) (m:=m) (b:=b) (ν:=ν) (T:=T) h

def price42 (d : Trial) (Z Y δ : ℤ) : ℤ :=
  match d with
  | .psi => 28*Z+5*Y+2*max 0 δ
  | .aux => 36*Z+5*Y
  | .skip => 0

end Trial
open Polynomial B6407NativePlace
namespace Native
open Trial
variable {F : Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d : Hasse (FractionRing F[X])}
variable (N : Native (F:=F) d)
include N

theorem finite_two42 (p : Place E)
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (x : F) (place : ∀ a : F[X], p.ord (φ a) = (a.rootMultiplicity x : ℤ))
    (s : Coeff E) (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0)
    (ha : φ ((J*e).derivative) ≠ 0)
    (du : d.d1 (φ J / φ e)≠0) (ns : ∀ z : E, z^2≠φ J / φ e)
    (hg : g s (φ J / φ e) ≠ 0) (cop : p.ord (φ J)=1 → p.ord (φ e)=0)
    (f : E) (fn : f≠0) (fp : f+1≠0) (hf : g s (φ J / φ e)=φ J / φ e/f) :
    let A := φ ((J*e).derivative)
    let u := φ J / φ e
    let m := p.ord (φ J)
    t2 s u A≠0 → Second42 m (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)) := by
  dsimp only
  intro tw
  by_cases hm : p.ord (φ J)=1
  · obtain ⟨av,us,_⟩ := (N.finite_jet_cap p src x place s J e hJ he ha hg).2.2.2.2.2.2 hm (cop hm)
    rw [hm]
    exact simple_two42 p s (φ J / φ e) (div_ne_zero hJ he) us hg ha av fn fp hf tw
  classical
  have xn : φ (X-C x) ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
  have xt : p.ord (φ (X-C x)) = 1 := by
    rw [place,rootMultiplicity_X_sub_C]; simp
  have regular (a : F[X]) : 0 ≤ p.ord (φ a) := by rw [place]; exact Int.natCast_nonneg _
  have den : p.lb (φ e) 0 := Or.inr (regular _)
  have jd := p.regular_jets d (N.translated_coordinate src x) xn xt (φ J) (Or.inr (regular _))
  have ed := p.regular_jets d (N.translated_coordinate src x) xn xt (φ e) den
  have base : p.lb (φ J) 0 := Or.inr (regular _)
  have q {x y : E} (hx : p.lb x 0) (hy : p.lb y 0) :
      p.lb (φ e*x+φ J*y) 0 := ((den.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
  obtain ⟨b,c,r⟩ := p.coeff_lb d den ed.1 ed.2.1 ed.2.2.1 (q jd.1 ed.1)
    (q jd.2.1 ed.2.1) (q jd.2.2.1 ed.2.2.1) (q jd.2.2.2 ed.2.2.2)
  have az : p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))) := by
    rw [N.Wronskian]
    exact Or.inr (le_refl _)
  let u := φ J / φ e
  have gv : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  have a0 := regular ((J*e).derivative)
  have den1 : p.lb (φ e) (p.ord (φ e)) := Or.inr (le_refl _)
  have z0 := regular e
  obtain ⟨a1,a2,a3,a4⟩ := p.jet_bounds d (N.translated_coordinate src x) xn (Or.inl xt) _ _ gv
  have hu : φ e*u=φ J := mul_div_cancel₀ _ he
  rw [←N.Wronskian] at tw ⊢
  obtain ⟨_,base2,_,_⟩ := jet_lowers s u d (φ J) (φ e) p hu hg az b c r den1 a1 a2 a3 a4
    (j₁:= -1) (j₂:= -2) (j₃:= -3) (j₄:= -4) (by omega)
  refine ⟨base2.resolve_left tw,?_,fun h => False.elim (hm h)⟩
  intro hz hf0
  by_cases hp : 1≤ p.ord (φ e)
  · obtain ⟨_,pole,_,_⟩ := jet_lowers s u d (φ J) (φ e) p hu hg az b c r den1 a1 a2 a3 a4
      (j₁:= -1) (j₂:= 0) (j₃:= -3) (j₄:= -4) (by omega)
    exact pole.resolve_left tw
  have gh : p.ord (g s u)=0 := by
    unfold u
    rw [hf,p.div (div_ne_zero hJ he) fn,p.div hJ he]
    omega
  obtain ⟨r1,r2,r3,r4⟩ := p.regular_jets d (N.translated_coordinate src x) xn xt (g s u)
    (Or.inr gh.ge)
  obtain ⟨_,reg,_,_⟩ := jet_lowers s u d (φ J) (φ e) p hu hg az b c r den1 r1 r2 r3 r4
    (j₁:= 0) (j₂:= 0) (j₃:= 0) (j₄:= 0) (by omega)
  exact reg.resolve_left tw
theorem finite_multiple42 (p : Place E)
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (x : F) (place : ∀ a : F[X], p.ord (φ a) = (a.rootMultiplicity x : ℤ))
    (s : Coeff E) (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0)
    (ha : φ ((J*e).derivative) ≠ 0)
    (du : d.d1 (φ J / φ e)≠0) (ns : ∀ z : E, z^2≠φ J / φ e)
    (hg : g s (φ J / φ e) ≠ 0) (cop : p.ord (φ J)=1 → p.ord (φ e)=0)
    (f : E) (fn : f≠0) (fp : f+1≠0) (hf : g s (φ J / φ e)=φ J / φ e/f) :
    let A := φ ((J*e).derivative)
    let u := φ J / φ e
    let m := p.ord (φ J)
    2≤ m → p.lb (psiV s u A) (2*p.ord (f+1)-2+6*p.ord (φ e)) ∧
      p.lb (auxV s u A) (2*p.ord (f+1)-2) := by
  dsimp only
  intro hm
  clear du ns cop fn
  classical
  have xn : φ (X-C x) ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
  have xt : p.ord (φ (X-C x)) = 1 := by
    rw [place,rootMultiplicity_X_sub_C]; simp
  have regular (a : F[X]) : 0 ≤ p.ord (φ a) := by rw [place]; exact Int.natCast_nonneg _
  have den : p.lb (φ e) 0 := Or.inr (regular _)
  have jd := p.regular_jets d (N.translated_coordinate src x) xn xt (φ J) (Or.inr (regular _))
  have ed := p.regular_jets d (N.translated_coordinate src x) xn xt (φ e) den
  have base : p.lb (φ J) 0 := Or.inr (regular _)
  have q {x y : E} (hx : p.lb x 0) (hy : p.lb y 0) :
      p.lb (φ e*x+φ J*y) 0 := ((den.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
  obtain ⟨b,c,r⟩ := p.coeff_lb d den ed.1 ed.2.1 ed.2.2.1 (q jd.1 ed.1)
    (q jd.2.1 ed.2.1) (q jd.2.2.1 ed.2.2.1) (q jd.2.2.2 ed.2.2.2)
  have az : p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))) := by
    rw [N.Wronskian]
    exact Or.inr (le_refl _)
  have mt := p.mul hJ he
  rw [← map_mul] at mt
  have hd := (p.jet_bounds d (N.translated_coordinate src x) xn (Or.inl xt)
      (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
  rw [N.map1,hasseDeriv_one] at hd
  have low := hd.resolve_left ha
  have z0 := regular e
  have am : p.ord (φ J)-1 ≤ p.ord (φ ((J*e).derivative)) := by omega
  have fh : φ J / φ e / g s (φ J / φ e)=f := by
    rw [hf]
    exact div_div_cancel₀ (div_ne_zero hJ he)
  rw [←N.Wronskian] at ha am
  have hh := multiple42 s (φ J / φ e) d (φ J) (φ e) p (N.translated_coordinate src x) xn xt
    (mul_div_cancel₀ _ he) (div_ne_zero hJ he) hg fh fp hm z0 rfl
    (p.div hJ he) am (b.weaken (by decide)) (c.weaken (by decide)) (r.weaken (by decide))
  rw [N.Wronskian] at hh
  exact hh
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetBridge42

-- Source unit AlphaWallArithmetic6435.lean
section UnitOfAlphaWallArithmetic6435
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

/-- The shared integer hypotheses for the improved Hasse divisor estimate. -/
structure Point6435 (K r w e v i a H G c L X : ℤ) : Prop where
  hH : 16 ≤ H
  hc : 0 ≤ c
  hL : -H ≤ L
  hX : -2 * H ≤ X
  he : 0 ≤ e ∧ e ≤ 1
  hi : 0 ≤ i
  hv : 0 ≤ v ∧ i + v ≤ 1
  hr : 0 ≤ r
  ha : 0 ≤ a
  hK : -i ≤ K
  hs : 2*w-r-6*i ≤ 4*K
  hv1 : v = 1 → a = 1 ∧ w+4 ≤ 2*K ∧ 1 ≤ r
  he1 : i = 0 → e ≤ r
  hp : (r-e)%2 = 0

variable {K r w e v i a H G c L X : ℤ}

def cost6435 (K r w e v i G c L X : ℤ) :=
  104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v

theorem Point6435.zero (q : Point6435 K r w e v i a H 0 c L X) (z : ℤ)
    (hz : 0 ≤ z) (hw : w ≤ r+i) (hn : w < 0 → -w ≤ K)
    (hv3 : v = 1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1-w ≤ K))
    (hcost : (0 ≤ K-r+w ∧ -104*(K-r+w) ≤ 6*L+10*X) ∨
      (4*(K-r+w) ≤ -H ∧ 64*(K-r+w) ≤ 6*L+10*X+10*z)) :
    0 ≤ cost6435 K r w e v i 0 c L X + 10*z := by
  unfold cost6435
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases hcost with h|h <;> by_cases h3 : v = 1
  · obtain ⟨h1,h2,_⟩ := hv3 h3
    omega
  · by_cases h0 : i = 0
    · have := he1 h0
      omega
    omega
  · obtain ⟨h1,h2,h3n⟩ := hv3 h3
    have := hv1 h3
    by_cases hw0 : w < 0
    · have := h3n hw0
      omega
    omega
  · by_cases hw0 : w < 0
    · have := hn hw0
      omega
    omega

theorem Point6435.far (q : Point6435 K r w e v i a H G c L X)
    (hG : H ≤ G) (hw : w ≤ r)
    (hcase : 2*G-i ≤ r ∨ (2*G+a ≤ w+r ∧ (w ≤ 2*K+3*i ∨ 2*w ≤ r+2*i))) :
    0 ≤ cost6435 K r w e v i G c L X := by
  unfold cost6435
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  by_cases h3 : v = 1
  · have := hv1 h3
    rcases hcase with h|h <;> omega
  rcases hcase with h|h <;> omega

theorem Point6435.near (q : Point6435 K r w e v i a H G c L X)
    (hH2 : H%2=0) (hG : G = H ∨ (2*H ≤ G ∧ 2*G ≤ 3*c)) (hkw : K = r-w)
    (hs3 : 3*w ≤ 2*r+3*i-4*v) (hv3 : v = 1 → 2 ≤ r)
    (hL0 : 0 ≤ L) (hX0 : -H ≤ X)
    (hN : ∃ M : ℤ, (4*(a+2*G-w-r) ≤ M ∨ 4*G-2*(r+i) ≤ M) ∧
      M-H ≤ L ∧ M-2*H ≤ X ∧ (2*H < M → 2*H ≤ L ∧ H ≤ X) ∧
      (3*H < M → 4*H ≤ L ∧ 3*H ≤ X)) :
    0 ≤ cost6435 K r w e v i G c L X := by
  unfold cost6435
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  obtain ⟨M,hM,hML,hMX,high2,high3⟩ := hN
  rcases hG with h|h
  · by_cases big : 3*H ≤ 4*r
    · omega
    by_cases mid : H-2 ≤ 2*r
    · have := high2 (by omega)
      omega
    have hm : 2*r ≤ H-3 := by omega
    have := high3 (by omega)
    by_cases h3 : v = 1
    · have := hv3 h3
      omega
    by_cases h0 : i = 0
    · have := he1 h0
      omega
    omega
  · by_cases big : 3*G ≤ 5*r
    · omega
    have low : 4*G-2*(r+i) ≤ M := by omega
    omega

theorem Point6435.main (q : Point6435 K r w e v i a H G c L X)
    (hmc : G = H ∨ (G = 2*H ∧ c = G) ∨ (3*H ≤ G ∧ 2*G ≤ 3*c))
    (hw : r < w) (hwr : w = 2*G+a-r) (h2r : w ≤ 2*r+i-4*v)
    (h2K : w-3*i ≤ 2*K) (h5 : 5*w ≤ 4*G+4*r-2*e+5*i+2)
    (hodd : i = 0 → w%2 = 1 → w+1 ≤ 2*K)
    (ht : G = H →
      4*(K-r+w) ≤ 3*H ∨
      (4*(K-r+w) = 4*H ∧ 0 ≤ L ∧ -H ≤ X) ∨
      (4*(K-r+w) = 5*H ∧ 0 ≤ X) ∨
      (4*(K-r+w) = 6*H ∧ 0 ≤ L) ∨
      7*H ≤ 4*(K-r+w)) :
    0 ≤ cost6435 K r w e v i G c L X := by
  unfold cost6435
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  let s := 2*K-w+3*i-4*v
  let z := 3*r-2*G
  have hS : 0 ≤ s := by
    unfold s
    by_cases hv' : v = 1
    · have := hv1 hv'
      omega
    omega
  have hsmall : 38*e ≤ 72*s+55*a+44*i+28*v := by
    have hpar : (s-e-a-i)%2=0 := by unfold s; omega
    clear * - hS ha hi hv hpar he
    omega
  have hz1 : a-i+4*v ≤ z := by unfold z; linarith only [h2r,hwr]
  have hz2 : 5*a+2*e-5*i-2 ≤ 3*z := by unfold z; linarith only [h5,hwr]
  have hz3 : 161*a+38*e-260*i+260*v ≤ 120*z := by
    have hz4 : (z-e)%2=0 := by unfold z; omega
    have va : v = 1 → a = 1 := fun h => (hv1 h).1
    clear * - hz1 hz2 hz4 ha hi hv he va
    by_cases h3 : v = 1
    · have := va h3
      omega
    by_cases h3 : 3 ≤ a
    · linarith only [h3,hz2,hi,he.1,show v=0 by omega]
    have av : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have ev : e = 0 ∨ e = 1 := by omega
    have iv : i = 0 ∨ i = 1 := by omega
    rcases av with av|av|av <;> rcases ev with ev|ev <;> rcases iv with iv|iv <;> omega
  have hrel : 104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v =
      72*s+56*G-40*(K-r+w)+55*a+44*i+28*v-38*e+15*c+6*L+10*X := by
    unfold s
    linarith only [hwr]
  have halt : 104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v =
      104*(K-r+w)+120*z-136*G-161*a-38*e+15*c+6*L+10*X+260*i-260*v := by
    unfold z
    linarith only [hwr]
  unfold s at hS
  rcases hmc with gh|gh|gh
  · rcases ht gh with b|⟨b,l,x⟩|⟨b,x⟩|⟨b,l⟩|b
    · linarith only [hrel,hsmall,gh,b,hL,hX,hc]
    · linarith only [hrel,hsmall,gh,b,l,x,hc,hH]
    · linarith only [hrel,hsmall,gh,b,hL,x,hc]
    · linarith only [halt,hz3,gh,b,l,hX,hc]
    · linarith only [halt,hz3,gh,b,hL,hX,hc,hH]
  · linarith only [hS,hwr,h5,gh.1,gh.2,hH,hL,hX,he.2,hi,hv.2,ha]
  · linarith only [hS,hwr,h5,gh.1,gh.2,hH,hL,hX,he.2,hi,hv.2,ha]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfAlphaWallArithmetic6435

-- Source unit AlphaWallWindow6436.lean
section UnitOfAlphaWallWindow6436
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

inductive Window6436 where
  | low
  | high
  | special

def Window6436.bound (t : Window6436) (H : ℤ) : Prop :=
  match t with
  | .low => H = 16 ∨ H = 32 ∨ H = 64 ∨ H = 128 ∨ H = 256
  | .high => 512 ≤ H
  | .special => H = 512

def Window6436.score (t : Window6436) (K r w G e c L X z v i b joint : ℤ) : ℤ :=
  match t with
  | .low =>
    128*K+119*r-70*w-68*G-49*e+13*c+8*L+12*X+3*z-288*v+380*i-52*b
  | .high =>
    95*K+85*r-53*w-47*G-178*e+10*c+5*L+9*X+2*z-212*v+202*i
  | .special =>
    381*K+344*r-209*w-196*G-725*e+38*c+22*L+36*X-854*v+590*i+1169*joint

theorem Window6436.minimum {t : Window6436} {H : ℤ} (h : t.bound H) :
    (t = .low → 16 ≤ H ∧ H ≤ 256) ∧ (t = .high → 512 ≤ H) ∧ (t = .special → H = 512) := by
  cases t <;> simp only [Window6436.bound] at h <;> simp <;> omega


end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfAlphaWallWindow6436

-- Source unit AlphaWallScore6437.lean
section UnitOfAlphaWallScore6437
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def Window6436.score37 (t : Window6436) (d : FifthJet.Branch)
    (K r w G e c L X V z v i b joint : ℤ) : ℤ :=
  match t, d with
  | .low, .e => 253*K+234*r-137*w-136*G-99*e+20*c+15*L+20*X+4*V+16*z-577*v+734*i-86*b
  | .low, .d => 287*K+204*r-134*w-141*G-82*e+16*c+15*L+25*X+3*V+21*z-577*v+738*i-86*b
  | .low, .z => 246*K+237*r-94*w-179*G-109*e+44*c+23*L+18*X-577*v+398*i
  | .high, .e => 257*K+236*r-138*w-137*G-489*e+26*c+15*L+19*X+5*V+21*z-578*v+730*i-300*b
  | .high, .d => 288*K+202*r-132*w-141*G-489*e+15*c+15*L+25*X+3*V+21*z-580*v+545*i
  | .high, .z => 182*K+307*r-11*w-265*G-489*e+130*c+45*L+130*z-577*v+193*i
  | .special, .e => 105*K+97*r-57*w-56*G-168*e+10*c+6*L+8*X+2*V-239*v+162*i+122*joint
  | .special, .d => 288*K+203*r-134*w-141*G-489*e+16*c+15*L+25*X+3*V+46*z-578*v+423*i+825*joint
  | .special, .z => 182*K+307*r-11*w-265*G-489*e+130*c+45*L+130*z-577*v+193*i+599*joint

def Window6436.row37 (t : Window6436) (d : FifthJet.Branch)
    (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  match t, d with
  | .low, .e =>
      1092*524288+532*zDen+324*degY+2308*nThree+344*nOne ≤
      506*degK+936*degU+548*degR+2936*nLow+0*512
  | .low, .d =>
      1100*524288+656*zDen+275*degY+2308*nThree+344*nOne ≤
      574*degK+816*degU+536*degR+2952*nLow+0*512
  | .low, .z =>
      1092*524288+772*zDen+374*degY+2308*nThree+0*nOne ≤
      492*degK+948*degU+376*degR+1592*nLow+0*512
  | .high, .e =>
      1100*524288+440*zDen+1871*degY+2312*nThree+1200*nOne ≤
      514*degK+944*degU+552*degR+2920*nLow+0*512
  | .high, .d =>
      1092*524288+652*zDen+1904*degY+2320*nThree+0*nOne ≤
      576*degK+808*degU+528*degR+2180*nLow+0*512
  | .high, .z =>
      1104*524288+64*zDen+1826*degY+2308*nThree+0*nOne ≤
      364*degK+1228*degU+44*degR+772*nLow+0*512
  | .special, .e =>
      452*524288+220*zDen+638*degY+956*nThree+0*nOne ≤
      210*degK+388*degU+228*degR+648*nLow+488*512
  | .special, .d =>
      1100*524288+556*zDen+1903*degY+2312*nThree+0*nOne ≤
      576*degK+812*degU+536*degR+1692*nLow+3300*512
  | .special, .z =>
      1104*524288+64*zDen+1826*degY+2308*nThree+0*nOne ≤
      364*degK+1228*degU+44*degR+772*nLow+2396*512

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfAlphaWallScore6437

-- Source unit AlphaWallCostZero6437.lean
section UnitOfAlphaWallCostZero6437
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

def Lower37 (d : FifthJet.Branch) (H V : ℤ) : Prop :=
  match d with
  | .e => -4*H ≤ V
  | .d => -2*H ≤ V
  | .z => V=0

theorem lower37 {d : FifthJet.Branch} {H m b ν L V : ℤ}
    (hH : 16 ≤ H) (p : FifthJet.Local d m b ν L V) : Lower37 d H (H*V) := by
  cases d <;> simp only [FifthJet.Local, Lower37] at p ⊢
  · nlinarith only [p.1,hH]
  · nlinarith only [p.1,hH]
  · rw [p.1,mul_zero]

theorem multiLower37 {d : FifthJet.Branch} {H G b ν L V : ℤ}
    (hH : 16 ≤ H) (p : FifthJet.Local d (G/H) b ν L V)
    (hg : 2*H ≤ G) : -2*H ≤ H*V := by
  have hq : 2 ≤ G/H := (Int.le_ediv_iff_mul_le (by omega : 0 < H)).mpr hg
  have hv : -2 ≤ V := by
    cases d <;> simp only [FifthJet.Local] at p
    · exact p.2.1 hq
    · exact p.1
    · omega
  nlinarith only [hv,hH]

theorem zlog37 {H G b ν L V : ℤ} (hH : 16 ≤ H)
    (p : FifthJet.Local .z (G/H) b ν (L/H) V) (hg : G=H) :
    (0≤ L → 2*H ≤ L) ∧ (4*H ≤ L → 6*H ≤ L) := by
  have hpos : 0 < H := by omega
  have ho : G/H = 1 := by rw [hg,Int.ediv_self (by omega : H ≠ 0)]
  have h := p.2 ho
  constructor
  · intro l
    exact (Int.le_ediv_iff_mul_le hpos).mp (h.1 ((Int.le_ediv_iff_mul_le hpos).mpr (by omega)))
  · intro l
    exact (Int.le_ediv_iff_mul_le hpos).mp (h.2 ((Int.le_ediv_iff_mul_le hpos).mpr l))

theorem charge37 {H G c : ℤ} (hH : 16 ≤ H) (hd : H ∣ G)
    (hc : c = G - H*((G/H)%2)) (hg : H ≤ G) :
    G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤ G ∧ 4*G≤5*c) := by
  obtain ⟨m,rfl⟩ := hd
  rw [Int.mul_ediv_cancel_left m (by omega : H≠0)] at hc
  have hp : 1 ≤ m := by by_contra! h; nlinarith only [h,hg,hH]
  have types : m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ 5≤ m := by omega
  rcases types with rfl|rfl|rfl|rfl|hm
  · left; ring
  · norm_num at hc; right; left; omega
  · norm_num at hc; right; right; left; omega
  · norm_num at hc; right; right; right; omega
  have rem : m%2 ≤ 1 := by omega
  right; right; right
  constructor <;> nlinarith only [hH,hm,rem,hc]

theorem costZero37 (H b L h z t V : ℤ) (d : FifthJet.Branch)
    (hH : 16 ≤ H) (hz : 0 ≤ z) (hd : H ∣ z) (hb : H*b = 4*(z+t))
    (hL0 : b%2=0 → 0 ≤ L)
    (hh4 : 4 ∣ b → 0 ≤ h) (hp : b = -1 → -1 ≤ h)
    (p : FifthJet.Local d (0/H) b 0 (L/H) V) :
    (t=0 ∧ 0≤ L ∧ 0≤ H*h ∧ 0≤ H*V) ∨ (t=0 ∧ 0≤ L ∧ 0≤ H*h ∧ H≤ z) ∨
    (4*t=H ∧ -2*H≤ H*V) ∨ (4*t=H ∧ H≤ z) ∨ 2*H≤4*t ∨
    (4*t= -H ∧ -H≤ H*h) ∨ (4*t= -H ∧ H≤ z) ∨ 4*t≤ -2*H := by
  rw [Int.zero_ediv] at p
  obtain ⟨s,hs⟩ := hd
  let u := b-4*s
  have hu : 4*t=H*u := by unfold u; linarith only [hs,hb]
  have hz' : z=0 ∨ H≤ z := by
    by_cases h : z=0
    · exact .inl h
    · exact .inr (Int.le_of_dvd (by omega) ⟨s,hs⟩)
  have hz0 : z=0 → s=0 := by
    intro h
    exact (mul_eq_zero.mp (by omega : H*s=0)).resolve_left (by omega)
  have types : u≤ -2 ∨ u= -1 ∨ u=0 ∨ u=1 ∨ 2≤ u := by omega
  rcases types with h'|h'|h'|h'|h'
  · have : 4*t≤ -2*H := by nlinarith only [hu,h',hH]
    omega
  · rw [h',mul_neg_one] at hu
    rcases hz' with h0|h1
    · have hb' : b= -1 := by have := hz0 h0; unfold u at h'; omega
      have : -H≤ H*h := by nlinarith only [hp hb',hH]
      omega
    omega
  · rw [h',mul_zero] at hu
    have d4 : 4 ∣ b := ⟨s,by unfold u at h'; omega⟩
    have hl := hL0 (by omega)
    have hx : 0≤ H*h := mul_nonneg (by omega) (hh4 d4)
    rcases hz' with h0|h1
    · have hb' : b=0 := by have := hz0 h0; unfold u at h'; omega
      have hv : 0≤ V := by
        cases d <;> simp only [FifthJet.Local] at p
        · exact p.2.2.1 True.intro hb'
        · exact p.2.1 True.intro hb'
        · omega
      exact .inl ⟨by omega,hl,hx,mul_nonneg (by omega) hv⟩
    omega
  · rw [h',mul_one] at hu
    rcases hz' with h0|h1
    · have hb' : b=1 := by have := hz0 h0; unfold u at h'; omega
      have hv : -2≤ V := by
        cases d <;> simp only [FifthJet.Local] at p
        · exact p.2.2.2.1 True.intro (by omega) (by omega)
        · exact p.1
        · omega
      have : -2*H≤ H*V := by nlinarith only [hH,hv]
      omega
    omega
  · have : 2*H≤4*t := by nlinarith only [hu,h',hH]
    omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfAlphaWallCostZero6437

-- Source unit AlphaWallCostMain6437.lean
section UnitOfAlphaWallCostMain6437
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem costMainMult37 {H b L h t : ℤ} (hH : 16 ≤ H)
    (hb : H*b = 4*t)
    (hL0 : b%2=0 → 0 ≤ L)
    (hh4 : 4 ∣ b → -1 ≤ h) :
    (4*t≤9*H ∨ (4*t=10*H ∧ 0≤ L) ∨ 11*H≤4*t) ∧
    (4*t≤15*H ∨ (4*t=16*H ∧ 0≤ L ∧ -H≤ H*h) ∨ 17*H≤4*t) := by
  constructor
  · have casesb : b≤9 ∨ b=10 ∨ 11≤ b := by omega
    rcases casesb with low|rfl|high
    · left; nlinarith only [hb,low,hH]
    · exact .inr (.inl ⟨by linarith only [hb], hL0 (by decide)⟩)
    · right; right; nlinarith only [hb,high,hH]
  · have casesb : b≤15 ∨ b=16 ∨ 17≤ b := by omega
    rcases casesb with low|rfl|high
    · left; nlinarith only [hb,low,hH]
    · exact .inr (.inl ⟨by linarith only [hb], hL0 (by decide),
        by nlinarith only [hH,hh4 (by decide)]⟩)
    · right; right; nlinarith only [hb,high,hH]

theorem costMain37_e {H G b L V h t : ℤ} (hH : 16 ≤ H)
    (hb : H*b = 4*t) (ht : 0≤ t)
    (hL0 : b%2=0 → 0 ≤ L)
    (hh4 : 4 ∣ b → -1 ≤ h)
    (hh1 : 0 < b → b%4=1 → 0 ≤ h)
    (p : FifthJet.Local .e (G/H) b 0 (L/H) V) (hg : G=H) :
    (4*t=0*H ∧ 0≤ L ∧ -H≤ H*h ∧ -4*H≤ H*V) ∨
       (4*t=1*H ∧ 0≤ H*h ∧ 0≤ H*V) ∨
       (4*t=2*H ∧ 0≤ L ∧ -2*H≤ H*V) ∨
       (4*t=3*H ∧ -2*H≤ H*V) ∨
       (4*t=4*H ∧ 0≤ L ∧ -H≤ H*h ∧ -4*H≤ H*V) ∨
       (4*t=5*H ∧ 0≤ H*h ∧ 0≤ H*V) ∨
       (4*t=6*H ∧ 0≤ L ∧ -2*H≤ H*V) ∨ 7*H≤4*t := by
  have hp : G/H=1 := by rw [hg,Int.ediv_self (by omega : H≠0)]
  have first : 0≤ b := by by_contra! h'; nlinarith only [hH,h',hb,ht]
  have types : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ 7≤ b := by omega
  have hv := p.2.2.2.2 hp
  rcases types with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hi
  · exact .inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hh4 (by decide)], by nlinarith only [hH,p.1]⟩
  · exact .inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), mul_nonneg (by omega) (hv.1 (by decide))⟩)
  · exact .inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hv.2.1 (by decide)]⟩))
  · exact .inr (.inr (.inr (.inl ⟨by linarith only [hb], by nlinarith only [hH,hv.2.2.1 (by decide)]⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hh4 (by decide)], by nlinarith only [hH,p.1]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), mul_nonneg (by omega) (hv.1 (by decide))⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hv.2.1 (by decide)]⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by nlinarith only [hH,hi,hb])))))))

theorem costMain37_d {H G b L V h t : ℤ} (hH : 16 ≤ H)
    (hb : H*b = 4*t) (ht : 0≤ t)
    (hL0 : b%2=0 → 0 ≤ L)
    (hh4 : 4 ∣ b → -1 ≤ h)
    (hh1 : 0 < b → b%4=1 → 0 ≤ h)
    (p : FifthJet.Local .d (G/H) b 0 (L/H) V) (hg : G=H) :
    (4*t=0*H ∧ 0≤ L ∧ -H≤ H*h ∧ 2*H≤ H*V) ∨
       (4*t=1*H ∧ 0≤ H*h ∧ 0≤ H*V) ∨
       (4*t=2*H ∧ 0≤ L ∧ -2*H≤ H*V) ∨
       (4*t=3*H ∧ 4*H≤ H*V) ∨
       (4*t=4*H ∧ 0≤ L ∧ -H≤ H*h ∧ 2*H≤ H*V) ∨
       (4*t=5*H ∧ 0≤ H*h ∧ 0≤ H*V) ∨
       (4*t=6*H ∧ 0≤ L ∧ -2*H≤ H*V) ∨ 7*H≤4*t := by
  have hp : G/H=1 := by rw [hg,Int.ediv_self (by omega : H≠0)]
  have first : 0≤ b := by by_contra! h'; nlinarith only [hH,h',hb,ht]
  have types : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ 7≤ b := by omega
  have hv := p.2.2 hp
  rcases types with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hi
  · exact .inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hh4 (by decide)], by nlinarith only [hH,hv.1 (by decide)]⟩
  · exact .inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), mul_nonneg (by omega) (hv.2.1 (by decide))⟩)
  · exact .inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,p.1]⟩))
  · exact .inr (.inr (.inr (.inl ⟨by linarith only [hb], by nlinarith only [hH,hv.2.2 (by decide)]⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hh4 (by decide)], by nlinarith only [hH,hv.1 (by decide)]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), mul_nonneg (by omega) (hv.2.1 (by decide))⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,p.1]⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by nlinarith only [hH,hi,hb])))))))

theorem costMain37_z {H G b L V h t : ℤ} (hH : 16 ≤ H)
    (hb : H*b = 4*t) (ht : 0≤ t)
    (hL0 : b%2=0 → 0 ≤ L)
    (hh4 : 4 ∣ b → -1 ≤ h)
    (hh1 : 0 < b → b%4=1 → 0 ≤ h)
    (p : FifthJet.Local .z (G/H) b 0 (L/H) V) (hg : G=H) :
    (4*t=0*H ∧ 2*H≤ L ∧ -H≤ H*h ∧ 0≤ H*V) ∨
       (4*t=1*H ∧ 0≤ H*h ∧ 0≤ H*V) ∨
       (4*t=2*H ∧ 2*H≤ L ∧ 0≤ H*V) ∨
       (4*t=3*H ∧ 0≤ H*V) ∨
       (4*t=4*H ∧ 2*H≤ L ∧ -H≤ H*h ∧ 0≤ H*V) ∨
       (4*t=5*H ∧ 0≤ H*h ∧ 0≤ H*V) ∨
       (4*t=6*H ∧ 2*H≤ L ∧ 0≤ H*V) ∨ 7*H≤4*t := by
  have hp : G/H=1 := by rw [hg,Int.ediv_self (by omega : H≠0)]
  have first : 0≤ b := by by_contra! h'; nlinarith only [hH,h',hb,ht]
  have types : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ 7≤ b := by omega
  have hl := (zlog37 hH p hg).1
  rcases types with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hi
  · exact .inl ⟨by linarith only [hb], hl (hL0 (by decide)), by nlinarith only [hH,hh4 (by decide)], by rw [p.1,mul_zero]⟩
  · exact .inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), by rw [p.1,mul_zero]⟩)
  · exact .inr (.inr (.inl ⟨by linarith only [hb], hl (hL0 (by decide)), by rw [p.1,mul_zero]⟩))
  · exact .inr (.inr (.inr (.inl ⟨by linarith only [hb], by rw [p.1,mul_zero]⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hl (hL0 (by decide)), by nlinarith only [hH,hh4 (by decide)], by rw [p.1,mul_zero]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), by rw [p.1,mul_zero]⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hl (hL0 (by decide)), by rw [p.1,mul_zero]⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by nlinarith only [hH,hi,hb])))))))


end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfAlphaWallCostMain6437

-- Source unit AlphaWallCostNear6437.lean
section UnitOfAlphaWallCostNear6437
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

def last37 (d : FifthJet.Branch) (H : ℤ) : ℤ :=
  match d with
  | .e => 4*H
  | .d => 2*H
  | .z => 0

theorem detNear37 {H G b L V ν : ℤ} (hH : 16 ≤ H)
    (p : FifthJet.Local .d (G/H) b ν (L/H) V)
    (hb : b=0) (hg : G=H) : 2*H ≤ H*V := by
  have hh : G/H=1 := by rw [hg,Int.ediv_self (by omega : H≠0)]
  have hv := (p.2.2 hh).1 (by omega)
  nlinarith only [hv,hH]

theorem costNear37 {H G b L V h ν a w r i : ℤ} {d : FifthJet.Branch}
    (hH : 16 ≤ H) (hdiv : H ∣ G) (hg : G=H ∨ 2*H≤ G)
    (p : FifthJet.Local d (G/H) b ν (L/H) V) (hb : b=0)
    (hν : 0 < ν)
    (hM : 4*(a+2*G-w-r) ≤ H*ν ∨ 4*G-2*(r+i) ≤ H*ν)
    (hL : H*(ν-ν%2) ≤ L) (hx : ν-2 ≤ h) (hx4 : 4≤ν → 3≤ h) :
    ∃ M : ℤ, (4*(a+2*G-w-r) ≤ M ∨ 4*G-2*(r+i) ≤ M) ∧
      M-H ≤ L ∧ M-2*H ≤ H*h ∧ (4*G-H < M → 4*G ≤ L) ∧ (G≠H → -2*H ≤ H*V) ∧
      (G=H → ((M ≤ H ∧ -4*H ≤ H*V) ∨
          (M ≤ 2*H ∧ 2*H ≤ L ∧ 0 ≤ H*h ∧ -2*H ≤ H*V) ∨
          (M ≤ 3*H ∧ 2*H ≤ L ∧ H ≤ H*h ∧ -2*H ≤ H*V) ∨
          (4*H ≤ L ∧ 3*H ≤ H*h ∧ last37 d H ≤ H*V))) := by
  have hpos : 0 < H := by omega
  refine ⟨H*ν,hM,?_,?_,?_,?_,?_⟩
  · have hm : ν%2≤1 := by omega
    nlinarith only [hL,hm,hH]
  · nlinarith only [hx,hH]
  · intro hm
    obtain ⟨m,hm'⟩ := hdiv
    have a1 : 4*m-1 < ν := by
      by_contra! h'
      nlinarith only [h',hH,hm',hm]
    have a2 : 4*m ≤ ν-ν%2 := by omega
    nlinarith only [a2,hH,hm',hL]
  · exact fun h0 => multiLower37 hH p (by omega)
  intro hg'
  have one : G/H=1 := by rw [hg',Int.ediv_self (by omega : H≠0)]
  have lv : -4 ≤ V := by
    cases d <;> simp only [FifthJet.Local] at p <;> omega
  have mv : 2≤ν → -2≤ V := by
    intro ht
    cases d <;> simp only [FifthJet.Local] at p
    · exact (p.2.2.2.2 one).2.2.2.1 hb ht
    · exact p.1
    · omega
  have hv : 4≤ν → last37 d H ≤ H*V := by
    intro ht
    cases d
    · have h4 := (p.2.2.2.2 one).2.2.2.2 hb ht
      change 4*H ≤ H*V
      nlinarith only [h4,hH]
    · exact detNear37 hH p hb hg'
    · change 0 ≤ H*V
      rw [p.1,mul_zero]
  have types : ν=1 ∨ ν=2 ∨ ν=3 ∨ 4≤ν := by omega
  rcases types with h1|h2|h3|h4
  · exact .inl ⟨by rw [h1,mul_one],by nlinarith only [lv,hH]⟩
  · have hp : 2≤ν-ν%2 := by omega
    have hv2 := mv (by omega)
    exact .inr (.inl ⟨by rw [h2, mul_comm],by nlinarith only [hL,hp,hH],
      by nlinarith only [hH,hx,h2],by nlinarith only [hH,hv2]⟩)
  · have hp : 2≤ν-ν%2 := by omega
    have hv2 := mv (by omega)
    exact .inr (.inr (.inl ⟨by rw [h3, mul_comm],by nlinarith only [hL,hp,hH],
      by nlinarith only [hH,hx,h3],by nlinarith only [hH,hv2]⟩))
  · have hp : 4≤ν-ν%2 := by omega
    exact .inr (.inr (.inr ⟨by nlinarith only [hL,hp,hH],
      by nlinarith only [hH,hx4 h4],hv h4⟩))

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfAlphaWallCostNear6437

-- Source unit Parity6438.lean
section UnitOfParity6438
set_option Elab.async false
set_option autoImplicit false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

theorem far_parity6438 {H b K r w L : ℤ} (pos : 16 ≤ H)
    (hb : H*b = 4*(K-r+w)) (hL : b%2=0 → 0≤ L) :
    4*(K-r+w)≤ H ∨ (4*(K-r+w)=2*H ∧ 0≤ L) ∨ 3*H≤4*(K-r+w) := by
  rcases lt_trichotomy b 2 with l|m|g
  · left
    rw [← hb]
    nlinarith only [pos,show b≤1 by omega]
  · right
    left
    exact ⟨by rw [← hb,m,mul_comm],hL (by omega)⟩
  · right
    right
    rw [← hb]
    nlinarith only [pos,show 3≤ b by omega]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfParity6438

-- Source unit AlphaProfile39.lean
section UnitOfAlphaProfile39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

structure Spec where
  low : ℤ
  penalty : ℤ
  zero : ℤ
  minus : ℤ
  one : ℤ
  near1 : ℤ
  near2 : ℤ
  near4 : ℤ
  main0 : ℤ
  main1 : ℤ
  main2 : ℤ
  main3 : ℤ
  main4 : ℤ
  main5 : ℤ
  main6 : ℤ
  main7 : ℤ
  rest : ℤ
  skip : Bool
  near3 : ℤ
  multi : ℤ

def eSpec : Spec := ⟨-4,0,0,-4,-2,-4,-2,4,-4,0,-2,-2,-4,0,-2,-4,-2,false,-2,0⟩
def dSpec : Spec := ⟨-2,0,0,-2,-2,2,2,2,2,0,-2,4,2,0,-2,-2,-2,false,2,0⟩
def psiSpec : Spec := ⟨-6,1,0,-2,-3,-4,0,6,-6,-6,-6,-4,-2,0,-3,-6,-2,false,0,2⟩
def auxSpec : Spec := ⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,3,2⟩
def skipSpec : Spec := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,true,0,0⟩

structure Info (d : Spec) (m b ν y z : ℤ) : Prop where
  floor : d.low + d.penalty * min 0 b ≤ y
  mult : 2≤ m → 0≤ b → d.rest ≤ y
  plain : m=0 → b=0 → 0≤ y
  pole : m=0 → 0< z → d.zero + d.penalty*min 0 b ≤ y
  left : m=0 → b= -1 → d.minus ≤ y
  right : m=0 → b=1 → d.one ≤ y
  n1 : m=1 → b=0 → 1≤ν → d.near1≤ y
  n2 : m=1 → b=0 → 2≤ν → d.near2≤ y
  n4 : m=1 → b=0 → 4≤ν → d.near4≤ y
  m0 : m=1 → b=0 → d.main0≤ y
  m1 : m=1 → b=1 → d.main1≤ y
  m2 : m=1 → b=2 → d.main2≤ y
  m3 : m=1 → b=3 → d.main3≤ y
  m4 : m=1 → b=4 → d.main4≤ y
  m5 : m=1 → b=5 → d.main5≤ y
  m6 : m=1 → b=6 → d.main6≤ y ∧ d.skip=false
  m7 : m=1 → 7≤ b → d.main7≤ y
  pos : d.penalty=0 ∨ d.penalty=1
  mn : 2≤ m → b=0 → 0<ν → d.rest+d.multi*ν≤ y
  n3 : m=1 → b=0 → 3≤ν → d.near3≤ y

variable {m b ν y z l : ℤ}

theorem eInfo (h : FifthJet.Local .e m b ν l y) (p : 0< z → 0≤ y) : Info eSpec m b ν y z := by
  refine ⟨?_,fun a _ => h.2.1 a,h.2.2.1,?_,fun _ _ => h.1,?_,fun _ _ _ => h.1,
    fun a => (h.2.2.2.2 a).2.2.2.1,fun a => (h.2.2.2.2 a).2.2.2.2,fun _ _ => h.1,
    ?_,?_,?_,fun _ _ => h.1,?_,?_,fun _ _ => h.1,Or.inl rfl,fun a _ _ => by simpa [eSpec] using h.2.1 a,
    fun a x n => (h.2.2.2.2 a).2.2.2.1 x (by omega)⟩
  · simpa [eSpec] using h.1
  · intro _ q; simpa [eSpec] using p q
  · intro a h1; exact h.2.2.2.1 a h1.ge (by omega)
  · intro a h1; exact (h.2.2.2.2 a).1 (by omega)
  · intro a h1; exact (h.2.2.2.2 a).2.1 (by omega)
  · intro a h1; exact (h.2.2.2.2 a).2.2.1 (by omega)
  · intro a h1; exact (h.2.2.2.2 a).1 (by omega)
  · intro a h1; exact ⟨(h.2.2.2.2 a).2.1 (by omega),rfl⟩

theorem dInfo (h : FifthJet.Local .d m b ν l y) (p : 0< z → 0≤ y) : Info dSpec m b ν y z := by
  have b0 (a : m=1) (c : b=0) := (h.2.2 a).1 (by omega)
  refine ⟨?_,fun _ _ => h.1,h.2.1,?_,fun _ _ => h.1,fun _ _ => h.1,
    fun a x _ => b0 a x,fun a x _ => b0 a x,fun a x _ => b0 a x,b0,
    ?_,fun _ _ => h.1,?_,?_,?_,fun _ _ => ⟨h.1,rfl⟩,fun _ _ => h.1,Or.inl rfl,fun _ _ _ => by simpa [dSpec] using h.1,
    fun a x _ => b0 a x⟩
  · simpa [dSpec] using h.1
  · intro _ q; simpa [dSpec] using p q
  · intro a h1; exact (h.2.2 a).2.1 (by omega)
  · intro a h1; exact (h.2.2 a).2.2 (by omega)
  · intro a h1; exact (h.2.2 a).1 (by omega)
  · intro a h1; exact (h.2.2 a).2.1 (by omega)

theorem psiInfo (h42 : FifthJet.Trial.Higher42 .psi m b ν y) (pole : m=0 → 0< z → min 0 b≤ y) : Info psiSpec m b ν y z := by
  have h := h42.1
  have lo (x : 0≤ b) : -6≤ y := by have v:=h.1; omega
  refine ⟨?_,?_,fun a => (h.2.2.1 a).1,?_,fun a => (h.2.2.1 a).2.1,fun a => (h.2.2.1 a).2.2,
    fun a x => ((h.2.2.2 a).2.2.2.2 x).1,fun a x => ((h.2.2.2 a).2.2.2.2 x).2.1,
    fun a x => ((h.2.2.2 a).2.2.2.2 x).2.2,fun _ x => lo x.ge,fun _ x => lo (by omega),
    fun _ x => lo (by omega),fun a => (h.2.2.2 a).1,fun a => (h.2.2.2 a).2.1,
    fun a => (h.2.2.2 a).2.2.1,fun a x => ⟨(h.2.2.2 a).2.2.2.1 x,rfl⟩,
    fun _ x => lo (by omega),Or.inr rfl,
    fun a _ n => by have := h42.2 a n; simp only [psiSpec]; omega,
    fun a x n => ((h.2.2.2 a).2.2.2.2 x).2.1 (by omega)⟩
  · simp [psiSpec]; have := h.1; omega
  · intro a x; have := h.2.1 a; change -2≤ y; omega
  · intro hm hz; simpa [psiSpec] using pole hm hz

theorem auxInfo (h : FifthJet.Trial.Higher42 .aux m b ν y) : Info auxSpec m b ν y z := by
  obtain ⟨a,c,rfl,hr,mr,hq⟩ := h
  simp only [FifthJet.Trial.Local,FifthJet.Trial.Second42] at hr hq
  constructor <;> try simp [auxSpec]
  all_goals grind
theorem skipInfo (h : FifthJet.Trial.Higher42 .skip m b ν y) : Info skipSpec m b ν y z := by
  simp only [FifthJet.Trial.Higher42,FifthJet.Trial.Local] at h
  constructor <;> simp [skipSpec,h.1] <;> exact h.2

variable {H G L h K r w a i : ℤ} {d : Spec}

def Zero (d : Spec) (H t z L X Y : ℤ) : Prop :=
  (t=0 ∧ 0≤ L ∧ 0≤ X ∧ 0≤ Y) ∨ (t=0 ∧ 0≤ L ∧ 0≤ X ∧ H≤ z ∧ d.zero*H≤ Y) ∨
  (4*t=H ∧ d.one*H≤ Y) ∨ (4*t=H ∧ H≤ z ∧ d.zero*H≤ Y) ∨ (2*H≤4*t ∧ d.low*H≤ Y) ∨
  (4*t= -H ∧ -H≤ X ∧ d.minus*H≤ Y) ∨ (4*t= -H ∧ H≤ z ∧ d.zero*H≤ Y) ∨
  (4*t≤ -2*H ∧ d.low*H+d.penalty*(4*t)≤ Y)

theorem zeroCost (t : ℤ) (hH : 16≤ H) (hz : 0≤ z) (hd : H∣z) (hb : H*b=4*(z+t))
    (hL0 : b%2=0 → 0 ≤ L) (hh4 : 4∣b → 0≤ h) (hp : b= -1 → -1≤ h)
    (p : Info d (0/H) b 0 y z) : Zero d H t z L (H*h) (H*y) := by
  rw [Int.zero_ediv] at p
  obtain ⟨s,hs⟩ := hd
  let u := b-4*s
  have hn : 0≤ s := by by_contra! h; nlinarith only [h,hH,hs,hz]
  have hu : 4*t=H*u := by unfold u; linarith only [hs,hb]
  have hz' : z=0 ∨ H≤ z := by
    by_cases h : z=0
    · exact .inl h
    · exact .inr (Int.le_of_dvd (by omega) ⟨s,hs⟩)
  have hz0 : z=0 → s=0 := fun h => (mul_eq_zero.mp (by omega : H*s=0)).resolve_left (by omega)
  have hz1 : H≤ z → 1≤ s := fun h => by
    have : s ≠ 0 := by intro e; rw [e,mul_zero] at hs; omega
    omega
  have m0 (eq : 0≤ b) : d.low*H≤ H*y := by
    have := p.floor
    rw [min_eq_left eq,mul_zero,add_zero] at this
    nlinarith only [this,hH]
  have m1 (hh : H≤ z) (eq : 0≤ b) : d.zero*H≤ H*y := by
    have := p.pole rfl (by omega)
    rw [min_eq_left eq,mul_zero,add_zero] at this
    nlinarith only [this,hH]
  have types : u≤ -2 ∨ u= -1 ∨ u=0 ∨ u=1 ∨ 2≤ u := by omega
  unfold Zero
  rcases types with hu'|hu'|hu'|hu'|hu'
  · have l : d.low + d.penalty*u ≤ y := by
      have := p.floor
      rcases p.pos with h|h <;> rw [h] at this ⊢ <;> unfold u at * <;> omega
    have q : d.low*H+d.penalty*(4*t) ≤ H*y := by rw [hu]; nlinarith only [l,hH]
    have : 4*t≤ -2*H := by nlinarith only [hu,hu',hH]
    omega
  · rw [hu',mul_neg_one] at hu
    rcases hz' with h0|h1
    · have he : b= -1 := by have := hz0 h0; unfold u at hu'; omega
      have : -H≤ H*h := by nlinarith only [hp he,hH]
      have : d.minus*H≤ H*y := by nlinarith only [p.left rfl he,hH]
      omega
    have := m1 h1 (by have := hz1 h1; unfold u at hu'; omega)
    omega
  · rw [hu',mul_zero] at hu
    have d4 : 4∣b := ⟨s,by unfold u at hu'; omega⟩
    have l := hL0 (by omega)
    have x : 0≤ H*h := mul_nonneg (by omega) (hh4 d4)
    rcases hz' with h0|h1
    · have he : b=0 := by have := hz0 h0; unfold u at hu'; omega
      have : 0≤ H*y := mul_nonneg (by omega) (p.plain rfl he)
      omega
    have := m1 h1 (by unfold u at hu'; omega)
    omega
  · rw [hu',mul_one] at hu
    rcases hz' with h0|h1
    · have he : b=1 := by have := hz0 h0; unfold u at hu'; omega
      have : d.one*H≤ H*y := by nlinarith only [p.right rfl he,hH]
      omega
    have := m1 h1 (by unfold u at hu'; omega)
    omega
  · have := m0 (by unfold u at hu'; omega)
    have : 2*H≤4*t := by nlinarith only [hu,hu',hH]
    omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitOfAlphaProfile39

-- Source unit AlphaCost39.lean
section UnitOfAlphaCost39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {m b ν y z H G L h K r w a i : ℤ} {d : Spec}

def Near (d : Spec) (G H a r w i L X Y : ℤ) : Prop :=
  ∃ M : ℤ, (4*(a+2*G-w-r) ≤ M ∨ 4*G-2*(r+i) ≤ M) ∧
  M-H ≤ L ∧ M-2*H ≤ X ∧ (4*G-H < M → 4*G ≤ L ∧ 4*G ≤ M) ∧ (G≠H → d.rest*H+d.multi*M ≤ Y) ∧
  (G=H → ((M ≤ H ∧ d.near1*H ≤ Y) ∨
      (M ≤ 2*H ∧ 2*H ≤ L ∧ 0 ≤ X ∧ d.near2*H ≤ Y) ∨
      (M ≤ 3*H ∧ 2*H ≤ L ∧ H ≤ X ∧ d.near3*H ≤ Y) ∨
      (4*H ≤ L ∧ 3*H ≤ X ∧ d.near4*H ≤ Y)))

theorem nearCost (hH : 16 ≤ H) (hdiv : H ∣ G) (hg : G=H ∨ 2*H≤ G)
    (p : Info d (G/H) b ν y z) (hb : b=0) (hν : 0 < ν)
    (hM : 4*(a+2*G-w-r) ≤ H*ν ∨ 4*G-2*(r+i) ≤ H*ν)
    (hL : H*(ν-ν%2) ≤ L) (hx : ν-2 ≤ h) (hx4 : 4≤ν → 3≤ h) :
    Near d G H a r w i L (H*h) (H*y) := by
  have hpos : 0 < H := by omega
  refine ⟨H*ν,hM,?_,?_,?_,?_,?_⟩
  · have hm : ν%2≤1 := by omega
    nlinarith only [hL,hm,hH]
  · nlinarith only [hx,hH]
  · intro hm
    obtain ⟨m,hm'⟩ := hdiv
    have a1 : 4*m-1 < ν := by
      by_contra! h'
      nlinarith only [h',hH,hm',hm]
    have a2 : 4*m ≤ ν-ν%2 := by omega
    constructor <;> nlinarith only [a2,hH,hm',hL,show 0≤ν%2 by omega]
  · intro no
    have hq : 2≤ G/H := (Int.le_ediv_iff_mul_le hpos).mpr (by omega)
    have pos := mul_le_mul_of_nonneg_left (p.mn hq hb hν) (by omega : 0 ≤ H)
    linarith only [pos]
  intro hg'
  have one : G/H=1 := by rw [hg',Int.ediv_self (by omega : H≠0)]
  have types : ν=1 ∨ ν=2 ∨ ν=3 ∨ 4≤ν := by omega
  rcases types with h1|h2|h3|h4
  · exact .inl ⟨by rw [h1,mul_one],by nlinarith only [p.n1 one hb hν,hH]⟩
  · have hp : 2≤ν-ν%2 := by omega
    exact .inr (.inl ⟨by rw [h2, mul_comm],by nlinarith only [hL,hp,hH],
      by nlinarith only [hH,hx,h2],by nlinarith only [hH,p.n2 one hb (by omega)]⟩)
  · have hp : 2≤ν-ν%2 := by omega
    exact .inr (.inr (.inl ⟨by rw [h3, mul_comm],by nlinarith only [hL,hp,hH],
      by nlinarith only [hH,hx,h3],by nlinarith only [hH,p.n3 one hb (by omega)]⟩))
  · have hp : 4≤ν-ν%2 := by omega
    exact .inr (.inr (.inr ⟨by nlinarith only [hL,hp,hH],
      by nlinarith only [hH,hx4 h4],by nlinarith only [hH,p.n4 one hb h4]⟩))

def Main (d : Spec) (H t L X Y : ℤ) : Prop :=
  (4*t=0*H ∧ 0≤ L ∧ -H≤ X ∧ d.main0*H≤ Y) ∨
  (4*t=1*H ∧ 0≤ X ∧ d.main1*H≤ Y) ∨
  (4*t=2*H ∧ 0≤ L ∧ d.main2*H≤ Y) ∨
  (4*t=3*H ∧ d.main3*H≤ Y) ∨
  (4*t=4*H ∧ 0≤ L ∧ -H≤ X ∧ d.main4*H≤ Y) ∨
  (4*t=5*H ∧ 0≤ X ∧ d.main5*H≤ Y) ∨
  (4*t=6*H ∧ 0≤ L ∧ d.main6*H≤ Y ∧ d.skip=false) ∨
  (7*H≤4*t ∧ d.main7*H≤ Y)

theorem mainCost {t : ℤ} (hH : 16 ≤ H)
    (hb : H*b = 4*t) (ht : 0≤ t)
    (hL0 : b%2=0 → 0 ≤ L)
    (hh4 : 4 ∣ b → -1 ≤ h)
    (hh1 : 0 < b → b%4=1 → 0 ≤ h)
    (p : Info d (G/H) b 0 y z) (hg : G=H) :
    Main d H t L (H*h) (H*y) := by
  have hp : G/H=1 := by rw [hg,Int.ediv_self (by omega : H≠0)]
  have first : 0≤ b := by by_contra! h'; nlinarith only [hH,h',hb,ht]
  have types : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ 7≤ b := by omega
  rcases types with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hi
  · exact .inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hh4 (by decide)], by nlinarith only [hH,p.m0 hp rfl]⟩
  · exact .inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), by nlinarith only [hH,p.m1 hp rfl]⟩)
  · exact .inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,p.m2 hp rfl]⟩))
  · exact .inr (.inr (.inr (.inl ⟨by linarith only [hb], by nlinarith only [hH,p.m3 hp rfl]⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hh4 (by decide)], by nlinarith only [hH,p.m4 hp rfl]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), by nlinarith only [hH,p.m5 hp rfl]⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,(p.m6 hp rfl).1],(p.m6 hp rfl).2⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by nlinarith only [hH,hi,hb],by nlinarith only [hH,p.m7 hp hi]⟩))))))

theorem farCost (hH : 16≤ H) (hb : H*b=4*(K-r+w)) (p : Info d m b 0 y z) :
    d.low*H+d.penalty*min 0 (4*(K-r+w))≤ H*y := by
  have := p.floor
  have h : min 0 (4*(K-r+w))=H*min 0 b := by
    rw [←hb]
    rcases le_total b 0 with l|l
    · rw [min_eq_right l,min_eq_right (mul_nonpos_of_nonneg_of_nonpos (by omega) l)]
    · rw [min_eq_left l,min_eq_left (mul_nonneg (by omega) l),mul_zero]
  rw [h]
  nlinarith only [this,hH]

def Weight.localPrice (t : Weight) (K r w G e c L X Y z v i b joint : ℤ) : ℤ :=
  t.A*K+t.B*r-t.C*w-t.D*G-t.F*e+t.E*c+t.L*L+t.X*X+(t.V+t.S)*Y+
    t.T*z-t.P*v+t.I*i-t.N*b+t.J*joint

structure Valid (t : Window) (d : Spec) (P : Weight) : Prop where
  zero : ∀ {K r w e v i a H c L X Y b z : ℤ}, Point6435 K r w e v i a H 0 c L X →
    t.bound H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t=.sp → z=0) →
    H%16=0 → w≤ r+i → (w<0 → -w≤ K) → (v=1 → e=0 ∧ 2≤ r ∧ w≤0 ∧ (w<0 → 1-w≤ K)) →
    Zero d H (K-r+w) z L X Y → 0≤ P.localPrice K r w 0 e c L X Y z v i b 0
  far : ∀ {K r w G e v i a H c L X Y b z : ℤ}, Point6435 K r w e v i a H G c L X →
    t.bound H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z → 16∣H → H≤ G → w≤ r →
    (2*G-i≤ r ∨ 2*G+a≤ w+r) →
    (4*(K-r+w)≤ H ∨ (4*(K-r+w)=2*H ∧ 0≤ L) ∨ 3*H≤4*(K-r+w)) →
    d.low*H+d.penalty*min 0 (4*(K-r+w))≤ Y →
    0≤ P.localPrice K r w G e c L X Y z v i b e
  near : ∀ {K r w G e v i a H c L X Y b z : ℤ}, Point6435 K r w e v i a H G c L X →
    t.bound H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤ G ∧ 2*G≤3*c)) →
    K=r-w → 3*w≤2*r+3*i-4*v → (16∣H ∧ (v=1 → 2≤ r ∧ e=1)) → 0≤ L → -H≤ X →
    Near d G H a r w i L X Y → 0≤ P.localPrice K r w G e c L X Y z v i b e
  main : ∀ {K r w G e v i a H c L X Y b z : ℤ}, Point6435 K r w e v i a H G c L X →
    t.bound H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤ G ∧ 4*H≤ c ∧ G-H≤ c)) →
    r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
    (2*H≤ G → d.rest*H≤ Y) →
    (G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤ L) ∨ 11*H≤4*(K-r+w)) →
    (G=3*H → (4*(K-r+w)≤15*H ∧ (4*(K-r+w)≤14*H ∨ 4*(K-r+w)=15*H)) ∨ (4*(K-r+w)=16*H ∧ 0≤ L ∧ -H≤ X) ∨ 17*H≤4*(K-r+w)) →
    (G=H → Main d H (K-r+w) L X Y) →
    0≤ P.localPrice K r w G e c L X Y z v i b e

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitOfAlphaCost39
