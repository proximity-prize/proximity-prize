import ProximityPrize.SubmissionBinaryLower.JetAdapter41
import ProximityPrize.SubmissionBinaryLower.JetMore42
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
  -2 ≤ T ∧ (m=0 → b=0 → 0≤T) ∧
  (m=1 → (b=4 → -1≤T) ∧ (b=5 → 0≤T) ∧
    (b=0 → (2≤ν → 0≤T) ∧ (3≤ν → 3≤T)))

theorem simple_two42 {A f : F} (hu : u≠0) (us : p.ord u=1) (hg : g s u≠0)
    (hn : A≠0) (az : p.ord A=0) (fn : f≠0) (fp : f+1≠0)
    (hf : g s u=u/f) (tw : t2 s u A ≠ 0) :
    Second42 1 (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)) := by
  have go : p.ord (g s u)=1-p.ord f := by rw [hf,p.div hu fn,us]
  have pay {n : ℤ} (ha : p.lb (g2 s u) n) :
      n-(1-p.ord f)≤p.ord (t2 s u A) := by
    have z := (((p.power_lb hn 3).mul ha).div hg).resolve_left tw
    unfold t2
    omega
  have z1 : p.lb u 1 := Or.inr us.ge
  have z2 := p.power_lb hu 2
  have z3 := p.power_lb hu 3
  have z4 := p.power_lb hu 4
  have simple {n : ℤ} (lo : -4≤n) (glo : p.lb (g s u) n) :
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
  | .psi => Trial.Local .psi m b ν T ∧ (2≤m → 0<ν → 2*ν-2≤T)
  | .aux => ∃ a c : ℤ, T=a+c ∧ Trial.Local .aux m b ν a ∧
        (2≤m → 0<ν → 2*ν-2≤a) ∧ Second42 m b ν c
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
  by_cases hp : 1≤p.ord (φ e)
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
    2≤m → p.lb (psiV s u A) (2*p.ord (f+1)-2+6*p.ord (φ e)) ∧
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
