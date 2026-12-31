import ProximityPrize.SubmissionLower.QuadPivotLead
import ProximityPrize.SubmissionLower.QuadAngleCertDegree
import ProximityPrize.SubmissionLower.QuadLoomFluxMatch
import ProximityPrize.SubmissionLower.QuadLabelCubicLog
import ProximityPrize.SubmissionLower.QuadAngleTerms
import ProximityPrize.SubmissionLower.QuadArrowDPair
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "R₁" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* R₁)
local notation "ip" => (algebraMap K[X] R₁)
variable {m : Form k →+* K} {i j : Fin 4} {L : (Form k)[X]} {R S : Form k}
local notation "ι₁" => (m.comp c₀)
local notation "ξ₁" => (m (y₀ 0))
local notation "γ₁" => (m (y₀ 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem positive_flight [Infinite k] [CharP K 2130706433] (hm : Function.Injective m) (hi : i=2 ∨ i=3) (hj : j≠i)
    (hpr : Irreducible L) (hL : L.natDegree=1)
    (hw : three_space m i P Q)
    {x s t α β : K} (hs : s=m (y₀ i)) (ht : t=m (y₀ j))
    (p : Ticket ι₁ ξ₁ γ₁ s α P Q H) (q : Ticket ι₁ ξ₁ γ₁ t β R S H)
    (hQ : degreeOf 2 Q=0) (hz : degreeOf 3 Q≤359) {v : K} {a b : k}
    (he : eval₂Hom ι₁ ![ξ₁,γ₁,v,s] (part H 2 1)≠0)
    (hvar : eval₂Hom ι₁ ![ξ₁,γ₁,v,s] (wedge P Q a b)≠0)
    (r : Roots c₁) {A B A' B' U V : K[X]} {l : RatFunc K}
    (hp : Realizes (p.orbit hQ hz v a b he hvar) r A B l)
    (hq : q.point.N=r.D+A'+B')
    (hd : ∃ a b : ℕ,A.coeff a*B.coeff b ≠ A.coeff b*B.coeff a)
    (hn : m (pair L).2≠0) (ha : m (pair L).1=m (pair L).2*x)
    (hdiv : L ∣ pack i P * pack j S - pack j R * pack i Q)
    (hu : U.natDegree=1) (hv : V.natDegree=1)
    (h₁ : A*V=A'*U) (h₂ : B*U=B'*V) (h₃ : U.eval x=V.eval x)
    (h₄ : U.eval x≠0) (h₅ : A.eval x≠B.eval x)
    (hfrac : ∀ c:K,∃ p q:Form k,m q≠0 ∧ c=m p/m q)
    (hA : A.natDegree=1) (hE : (c₁).E≠0) (hn' : ¬∃v:K,V=C v*U)
    (hst : RowStable m i (pair L).1 (pair L).2) (hB : B.natDegree=3) :
    PoleRate m i (pair L).1 (pair L).2 U V (A.coeff 1/((c₁).e.coeff 0)^2) ∧
      Positive.Witness m P Q H i (pair L).1 (pair L).2 U V := by
  subst s t
  obtain ⟨hy,hb⟩ := follow hn ha i
  have hval := link_ratio (rootAt m i L) p q hQ (link_here hi hj hL hb hdiv)
  rw [hq] at hval
  have hc : (c₁).e=C ((c₁).e.coeff 0) :=
    eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (small_curve ι₁ ξ₁ γ₁ 0 0 p.weight).he)
  have hc' : (c₁).e.coeff 0≠0 := by
    have h : (curve ι₁ ξ₁ γ₁ 0 (m (y₀ i)) (part H 2 1)).eval v≠0 := by
      rw [curve_eval,add_zero];exact he
    rw [curve_part ι₁ ξ₁ γ₁ 0 (m (y₀ i)) 0] at h
    change (c₁).e.eval v≠0 at h
    rwa [hc,eval_C] at h
  have hd₀ := (Landing.poly (m (y₀ i)) (Label.strand ι₁ ξ₁ γ₁ 0 Q)).nz
    (by rw [const_ratio p hQ];exact p.nq)
  have hl : Landing (m (y₀ i)) l 1 := by
    obtain ⟨u,w,-,-,h₀,h₆,h₇⟩ := hp.2.2.2.2
    rw [h₇]
    exact Landing.frac (h₆ ▸ h₀) (h₆.trans (mul_one _).symm)

  let a₀ := row m i (pair L).1
  let b₀ := row m i (pair L).2
  have hb' : ip b₀≠0 := hb
  have hN : goldN ι₁ ξ₁ γ₁ P Q H = r.D.map cc + A.map cc * C l + B.map cc * C l⁻¹ := hp.1.1
  rw [hN] at hval
  have hy' := select_cross hy hl h₁ h₂ h₃ h₄ h₅ hval
  have hj' := scale_lift (a:=a₀) hb' hu hv hy'
  have hr : ip (lift_line U a₀ b₀)≠0 := by
    rw [←eval_lift hb' hu]
    exact mul_ne_zero ((hy.val U).nz h₄) hb'
  have hmod : Positive.Model m P Q H l ((c₁).e.coeff 0) A B r.D r.w :=
    ⟨hc,hc',hE,hQ,hd₀,hp.2.2.2.1,hA,hp.1.1,hp.1.2⟩
  have hb₁ : B≠0 := by
    intro hh
    obtain ⟨a,b,hab⟩ := hd
    simp [hh] at hab
  obtain ⟨u,w,-,-,h₀,h₆,h₇⟩ := hp.2.2.2.2
  exact ⟨hmod.track hm hfrac hu hv hn' h₁ hr hj' hst hb₁ h₀ h₆ h₇,
    l,_,A,B,r.D,r.w,hmod,hB,hj'⟩

theorem trajectory [Infinite k] [CharP k 2130706433] [Infinite K] [CharP K 2130706433]
    (hw : Quad.Compressed P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (hm : Function.Injective m) {τ : K →+* K} (ht : τ (m (y₀ 2))=m (y₀ 3))
    {x : K} (c : Contest ι₁ ξ₁ γ₁ (m (y₀ 2)) x σ τ P Q H)
    (hs : eval₂Hom ι₁ ![ξ₁,γ₁,c.v,m (y₀ 2)] (sensor P)≠0)
    (hL : Carrier (physicalF σ P Q) (physicalG σ P Q H) L)
    (hn : m (pair L).2≠0) (ha : m (pair L).1=m (pair L).2*x)
    (hfrac : ∀ c:K,∃ p q:Form k,m q≠0 ∧ c=m p/m q)
    (hA : c.f.A.natDegree=1) (hA' : c.f.A'.natDegree=1) (hB : c.f.B.natDegree=3) :
    ∃ U V:K[X], U.natDegree=1 ∧ V.natDegree=1 ∧ (¬∃v:K,V=C v*U) ∧
      U.eval x=V.eval x ∧ U.eval x≠0 ∧ ∃ a b:K, a*V.coeff 1=b*U.coeff 1 ∧
      PoleRate m 2 (pair L).1 (pair L).2 U V a ∧ PoleRate m 3 (pair L).1 (pair L).2 V U b ∧
      Positive.Witness m P Q H 2 (pair L).1 (pair L).2 U V ∧
      Positive.Witness m (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H 3 (pair L).1 (pair L).2 V U := by
  obtain ⟨hst,hst'⟩ := balanced hw σ hσ hm ht c hs hL hn ha
  have hE : (c₁).E≠0 := by
    have hh : (curve ι₁ ξ₁ γ₁ 0 (m (y₀ 2)) (part H 0 2)).eval c.v≠0 := by
      rw [curve_eval,add_zero];exact c.hE
    rw [curve_part ι₁ ξ₁ γ₁ 0 (m (y₀ 2)) 0] at hh
    change (c₁).E.eval c.v≠0 at hh
    intro hz
    exact hh (by rw [hz,eval_zero])
  obtain ⟨U,V,hu,hv,hx,hx₀,hnv,h₁,h₂⟩ := c.ratio hs
  have hnu : ¬∃v:K,U=C v*V := by
    rintro ⟨v,hv'⟩
    have hv₀ : v≠0 := by
      intro hz
      rw [hz,map_zero,zero_mul] at hv'
      rw [hv',natDegree_zero] at hu
      contradiction
    exact hnv ⟨v⁻¹, by rw [hv',←mul_assoc,←map_mul,inv_mul_cancel₀ hv₀,map_one,one_mul]⟩
  refine ⟨U,V,hu,hv,hnv,hx,hx₀, c.f.A.coeff 1/((c₁).e.coeff 0)^2,
    c.f.A'.coeff 1/((c₁).e.coeff 0)^2,?_,?_⟩
  · have hh := congrArg leadingCoeff h₁
    rw [leadingCoeff_mul,leadingCoeff_mul] at hh
    simp only [leadingCoeff,hA,hA',hu,hv] at hh
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,hh]
  obtain ⟨hr₂,hw₂⟩ := positive_flight hm (i:=2) (j:=3) (.inl rfl) (by decide) hL.prime hL.linear
      (loom_space hw m 2 (.inl rfl)) rfl ht c.p c.q c.hq c.hz c.he c.hv c.r
      c.rep c.f.right.2.1 c.f.distinct hn ha hL.sliced hu hv h₁ h₂ hx hx₀ c.f.simple
      hfrac hA hE hnv hst hB
  have hQ : degreeOf 2 (MvPolynomial.map σ Q)=0 := by rw [mapped_width,c.hq]
  have hz : degreeOf 3 (MvPolynomial.map σ Q)≤359 := by rw [mapped_width];exact c.hz
  have he := signal c
  obtain ⟨l,hl⟩ := alternate c hQ hz
  have hd : L ∣ pack 3 (MvPolynomial.map σ P) * pack 2 Q -
      pack 2 P * pack 3 (MvPolynomial.map σ Q) := by
    rw [←neg_sub]
    exact dvd_neg.mpr hL.sliced
  have hB' : c.f.B'.natDegree=3 := by
    have hg := congrArg natDegree c.f.shiftB
    rw [natDegree_map_eq_of_injective τ.injective,natDegree_C_mul (pow_ne_zero _ c.hd)] at hg
    exact hg.symm.trans hB
  obtain ⟨hr₃,hw₃⟩ := positive_flight hm (i:=3) (j:=2) (.inr rfl) (by decide) hL.prime hL.linear
    (loom_space_map hw σ hσ m 3 (.inr rfl)) ht rfl c.q c.p hQ hz he.1 he.2 c.r
    hl c.f.left.2.1 (opposite c) hn ha hd hv hu h₁.symm h₂.symm hx.symm
    (hx ▸ hx₀) (by rw [←c.f.meetA,←c.f.meetB];exact c.f.simple)
    hfrac hA' hE hnu hst' hB'
  exact ⟨hr₂,hr₃,hw₂,hw₃⟩

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet.Deep
set_option backward.isDefEq.respectTransparency false
section
open Polynomial Cubic.Angle Euler.Simple
open MvPolynomial (pderiv)
variable {k K : Type} [Field k] [Field K]
variable {m : Form k →+* K} {v w : K} {s t p q ξ : k} {F D H N : Form k}
variable {d₀ : K →+ K} {a b c d e f g h P Q R S : k[X]}
set_option maxHeartbeats 750000
set_option maxRecDepth 7500
private theorem resp_det (hs : Spots P Q s t)
    (ha : a.eval ξ*f.eval ξ-b.eval ξ*e.eval ξ ≠ 0) :
    (resp P s t a b).eval ξ * (resp Q s t e f).eval ξ -
    (resp Q s t a b).eval ξ * (resp P s t e f).eval ξ ≠ 0 := by
  simp only [resp,eval_sub,eval_mul,eval_C]
  intro hz
  exact mul_ne_zero ha (sub_ne_zero.mpr hs.det) (by linear_combination hz)

private theorem transfer_raw (hs : Spots P Q s t) (hp : Spots R S p q)
    (hh : First.Sized 170 1 1 H) (hi : BilinearFull ξ P Q R S D H)
    (a b c d «Y» : k[X]) :
    («X»-C ξ)^2130706433 ∣ gridVal s t p q a b c d D «Y» -
      polar (resp P s t a b) (resp Q s t a b) (resp R p q c d) (resp S p q c d) H «Y» := by
  have ha := dvd_mul_of_dvd_right (tested hh hi hs.right hp.right «Y») (a*c)
  have hb := dvd_mul_of_dvd_right (tested hh hi hs.left hp.left «Y») (b*d)
  have hc := dvd_mul_of_dvd_right (tested hh hi hs.left hp.right «Y») (b*c)
  have hd := dvd_mul_of_dvd_right (tested hh hi hs.right hp.left «Y») (a*d)
  have hw := dvd_sub (dvd_add ha hb) (dvd_add hc hd)
  unfold resp gridVal
  rw [polar_mix]
  convert hw using 1
  ring

private theorem transfer_motion (hs : Spots P Q s t) (hp : Spots R S p q)
    (hh : First.Sized 170 1 1 H) (hi : BilinearFull ξ P Q R S D H)
    (ht : Along s t p q a b c d e f g h D) :
    Transverse ξ (resp P s t a b) (resp Q s t a b) (resp R p q c d) (resp S p q c d)
      (resp P s t e f) (resp Q s t e f) (resp R p q g h) (resp S p q g h) H := by
  intro y
  have hw := dvd_add (transfer_raw hs hp hh hi e f c d (C y))
    (transfer_raw hs hp hh hi a b g h (C y))
  rw [←dvd_neg]
  convert hw using 1
  linear_combination -(ht y)

theorem transfer_axis (hs : Spots P Q s t) (hp : Spots R S p q)
    (hh : First.Sized 170 1 1 H) (hi : BilinearFull ξ P Q R S D H)
    (hz : Distinct ξ a b c d e f g h) (ht : Along s t p q a b c d e f g h D) :
    ∃ i j l o : k[X],
      Distinct ξ (resp P s t a b) (resp Q s t a b) (resp R p q c d) (resp S p q c d) i j l o ∧
      Transverse ξ (resp P s t a b) (resp Q s t a b) (resp R p q c d) (resp S p q c d) i j l o H := by
  refine ⟨resp P s t e f,resp Q s t e f,resp R p q g h,resp S p q g h,
    Or.imp (resp_det hs) (resp_det hp) hz,?_⟩
  exact transfer_motion hs hp hh hi ht

private theorem resp_deriv (P : k[X]) (s t : k) (a b : k[X]) :
    (resp P s t a b).derivative = resp P s t a.derivative b.derivative := by
  simp [resp,derivative_mul]

structure Track (ξ : k) (a b c d : k[X]) (N H : Form k) : Prop where
  left : Live ξ a b
  right : Live ξ c d
  num : Meets ξ a b c d N
  den : Meets ξ a b c d H
  vel : Transverse ξ a b c d a.derivative b.derivative c.derivative d.derivative H
  axis : ∃ e f g h : k[X], Distinct ξ a b c d e f g h ∧ Transverse ξ a b c d e f g h H

theorem track [Infinite k] (hm : Function.Injective m)
    (hfrac : ∀ z : K, ∃ x y : Form k, m y ≠ 0 ∧ z = m x / m y)
    (hd₀ : Sense m 0 d₀)
    (hs : Spots P Q s t) (hp : Spots R S p q) (hv : d₀ v ≠ 0)
    (hf : Shifted m s t p q v w F) (hd : Shifted m s t p q v w D)
    (hx : Shifted m s t p q v w (pderiv 0 D))
    (hn : First.Sized 170 1 1 N) (hh : First.Sized 170 1 1 H)
    (hfi : BilinearFull ξ P Q R S F N) (hdi : BilinearFull ξ P Q R S D H) :
    ∃ a b c d : k[X], Track ξ a b c d N H := by
  obtain ⟨a,b,c,d,ha,hc,hv',h₁,h₂,h₃⟩ := clear_motion hm hfrac hd₀ hv hf hd hx
  obtain ⟨a,b,c,d,ha,hc,hv',h₁,h₂,h₃⟩ := center_motion ξ ha hc hv' h₁ h₂ h₃
  have ht := along_deriv h₂ h₃
  obtain ⟨e,f,g,h,he,ht'⟩ := along_reduce ha hc h₂ _ _ _ _ _ hv' le_rfl ht
  refine ⟨_,_,_,_,resp_live hs ha,resp_live hp hc,transfer hs hp hn hfi h₁,
    transfer hs hp hh hdi h₂,?_,transfer_axis hs hp hh hdi he ht'⟩
  rw [resp_deriv,resp_deriv,resp_deriv,resp_deriv]
  exact transfer_motion hs hp hh hdi ht


end
section
set_option linter.all false
open Polynomial
variable {k K : Type} [Field k] [Field K]
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem junction [Infinite k] [CharP K 2130706433]
    {m : Form k →+* K} (hm : Function.Injective m)
    (hfrac : ∀ b : K, ∃ p q : Form k, m q ≠ 0 ∧ b=m p/m q)
    {F D : Form k} (hF : First.Sized 170 359 359 F) (hD : First.Sized 170 359 359 D)
    {U V : K[X]} (hu : U.natDegree=1) (hv : V.natDegree=1) (hne : ratio U ≠ ratio V)
    {x a b : K} (hn : m D≠0) (ha : m F=m D*x)
    (hx : U.eval x=V.eval x) (hx₀ : U.eval x≠0)
    (hab : a*V.coeff 1=b*U.coeff 1)
    (h₂ : PoleRate m 2 F D U V a) (h₃ : PoleRate m 3 F D V U b)
    {P Q R S : k[X]} (hp : BasisPair P Q) (hq : Q≠0) (hr : BasisPair R S) (hs : S≠0)
    {ξ : k} {F' D' : Form k} (hf : First.Sized 170 1 1 F') (hd : First.Sized 170 1 1 D')
    (hfi : BilinearFull ξ P Q R S F F') (hdi : BilinearFull ξ P Q R S D D') :
    ∃ a b c d : k[X], Track ξ a b c d F' D' := by
  obtain ⟨d₀,hd₀⟩ := sense_exists hm hfrac 0
  obtain ⟨d₂,hd₂⟩ := sense_exists hm hfrac 2
  obtain ⟨d₃,hd₃⟩ := sense_exists hm hfrac 3
  have hx' := eval_linear ha hv
  rw [←hx] at hx'
  have hV : m F+ratio V*m D≠0 :=
    right_ne_zero_of_mul (show V.coeff 1*(m F+ratio V*m D)≠0 by
      rw [hx'];exact mul_ne_zero hx₀ hn)
  have he : a*(m F+ratio U*m D)=b*(m F+ratio V*m D) := by
    apply mul_left_cancel₀ (one_ne hu)
    rw [mul_left_comm _ a,eval_linear ha hu,←hx',←mul_assoc a,hab]
    ring
  have hdv := decompose hfrac h₂ h₃ hu hv hne hab he hd₀ hd₂ hd₃
  obtain ⟨s,t,p,q,v,w,hst,hpq,hv',hsf,hsd,hsx⟩ :=
    cross_three hm hfrac hF hD hu hv hne h₂.pos h₃.pos hp hq hr hs hd₀ hd₂ hd₃
      (hd₂.comm hd₃ hfrac) hV hdv (moving hu h₂ hp hq hd₀)
  exact track hm hfrac hd₀ hst hpq hv' hsf hsd hsx hf hd hfi hdi

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet.Deep
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k : Type} [Field k]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
def DeepPair (P A B : Form k) : Prop :=
  ∀ ξ : k, ∃ U V R W : k[X], ∃ A₀ B₀ : Form k,
    BasisPair U V ∧ BasisPair R W ∧
    (First.Sized 170 1 1 A₀ ∧ BilinearFull ξ U V R W A A₀) ∧
    (First.Sized 170 1 1 B₀ ∧ BilinearFull ξ U V R W B B₀) ∧
    ((pack 2 P).coeff 3 ≠ 0 → V ≠ 0 → W ≠ 0 → ∃ a b c d : k[X],
        Meet.Deep.Track ξ a b c d A₀ B₀)


end
section
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C
set_option maxHeartbeats 390000
set_option maxRecDepth 20000
namespace Cross
open Filter Cramer.Flux
variable {a b c d' e' f g' h' : k[X]} {ξ : k}

def ray {R : Type} [CommRing R] (v : Fin 4 → R) (a b c d : R) : R :=
  a*c*v 0 + b*c*v 1 + a*d*v 2 + b*d*v 3

def beam (F : Form k) (a b c d : k[X]) : k[X][X] :=
  C ((a-b)*(c-d))*Flux.plane 0 0 F + C (b*(c-d))*Flux.plane 1 0 F +
    C ((a-b)*d)*Flux.plane 0 1 F + C (b*d)*Flux.plane 1 1 F


private theorem ibp {R : Type} [CommRing R] (a b c d x y z w : R) :
    (a-b)*(c-d)*x+b*(c-d)*y+(a-b)*d*z+b*d*w =
    a*c*x+b*c*(y-x)+a*d*(z-x)+b*d*(w-y-z+x) := by ring

theorem beam_coeff (F : Form k) (a b c d : k[X]) (i : ℕ) :
    (beam F a b c d).coeff i = ray (Aster71.Plane.Cramer.Flux.panel F i) a b c d := by
  simp only [beam,ray,Aster71.Plane.Cramer.Flux.panel,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,coeff_add,coeff_C_mul,coeff_sub]
  exact ibp ..
end Cross
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option linter.all false
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace Cross
variable {D : Type} [CommRing D]
variable {a b c d e f g h u v w z : D} {H J : Fin 4 → D}

theorem convert_axis {x y z u v i j r s : D}
    (h₁ : z∣r*x-s*i) (h₂ : z∣r*y-s*j) (h₃ : z∣x*v-u*y) :
    z ∣ s*(v*i-u*j) := by
  convert dvd_add (dvd_sub (dvd_mul_of_dvd_right h₃ r) (dvd_mul_of_dvd_right h₁ v))
    (dvd_mul_of_dvd_right h₂ u) using 1
  ring

theorem wedge_out {x y z u v i j r s t : D}
    (h₁ : z∣t*x-r*i) (h₂ : z∣t*y-s*i) (h₃ : z∣t*u-r*j) (h₄ : z∣t*v-s*j) :
    z ∣ (t*t)*(x*v-y*u) := by
  convert dvd_sub (dvd_add (dvd_mul_of_dvd_right h₁ (t*v)) (dvd_mul_of_dvd_right h₄ (r*i)))
    (dvd_add (dvd_mul_of_dvd_right h₂ (t*u)) (dvd_mul_of_dvd_right h₃ (s*i))) using 1
  ring

theorem pair_sub {x y z i r s t : D}
    (h₁ : z∣t*x-r*i) (h₂ : z∣t*y-s*i) : z∣t*(x-y)-(r-s)*i := by
  rw [mul_sub,sub_mul,sub_sub_sub_comm]
  exact dvd_sub h₁ h₂

end Cross
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Cross
open Polynomial Euler.Simple
open MvPolynomial (degreeOf)
variable {k : Type} [Field k]
variable {D B B₀ : Form k} {U V R S d : k[X]} {ξ : k}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
private def AxisLinear (V : k[X]) (F : k → k[X]) : Prop :=
  (∀ x, F x = F 0 + C x * (F 1 - F 0)) ∧ (V = 0 → F 1 = F 0)

private theorem axis_sum {ι : Type} {s : Finset ι} {F : ι → k → k[X]}
    (h : ∀ i ∈ s, AxisLinear V (F i)) : AxisLinear V (fun x => ∑ i ∈ s, F i x) := by
  constructor
  · intro x
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (h i hi).1 x
  intro hv
  exact Finset.sum_congr rfl fun i hi => (h i hi).2 hv

private theorem axis_mix {F G : k → k[X]} (hF : AxisLinear V F) (hG : AxisLinear V G)
    (u v : k[X]) : AxisLinear V (fun x => F x*u - G x*v) := by
  constructor
  · intro x
    dsimp only
    rw [hF.1 x, hG.1 x]
    ring
  intro hv
  dsimp only
  rw [hF.2 hv, hG.2 hv]

private theorem axes_linear (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hv : V = 0 → degreeOf 2 D = 0)
    (hs : S = 0 → degreeOf 3 D = 0) (f : k[X]) (c : k) :
    AxisLinear V (fun x => applyTo f x c D) ∧ AxisLinear S (fun x => applyTo f c x D) := by
  have he (m : Fin 4 →₀ ℕ) (a s t : k) :
      applyTo f s t (MvPolynomial.monomial m a) =
        C a * («X»^(m 0) * f^(m 1) * (C s)^(m 2) * (C t)^(m 3)) := by
    simp [applyTo, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_pow, Fin.prod_univ_four]
  rw [MvPolynomial.as_sum D]
  simp only [map_sum]
  constructor
  · refine axis_sum fun m hm => ?_
    have hh := MvPolynomial.monomial_le_degreeOf 2 hm
    have h := hh.trans hd.1
    constructor
    · intro x
      rcases (show m 2=0 ∨ m 2=1 by omega) with hx | hx <;> simp only [he,hx,map_zero,map_one] <;> ring
    intro hx
    simp only [he, Nat.eq_zero_of_le_zero (hh.trans (hv hx).le), pow_zero]
  · refine axis_sum fun m hm => ?_
    have hh := MvPolynomial.monomial_le_degreeOf 3 hm
    have h := hh.trans hd.2
    constructor
    · intro x
      rcases (show m 3=0 ∨ m 3=1 by omega) with hx | hx <;> simp only [he,hx,map_zero,map_one] <;> ring
    intro hx
    simp only [he, Nat.eq_zero_of_le_zero (hh.trans (hs hx).le), pow_zero]

private theorem axis_transfer [Infinite k] {F : k → k[X]} (huv : BasisPair U V)
    (hl : AxisLinear V F) (h : ∀ z, U.eval z ≠ 0 → d ∣ F (V.eval z / U.eval z)) :
    ∀ x, d ∣ F x := by
  have nonzero {p : k[X]} (hp : p ≠ 0) : ∃ z, p.eval z ≠ 0 := by
    by_contra! hn
    exact hp (Polynomial.funext fun z => (hn z).trans eval_zero.symm)
  intro x
  rw [hl.1 x]
  rcases huv.2.2.2 with hv|⟨c,b,hc,hv,_,_⟩
  · obtain ⟨z,hz⟩ := nonzero huv.1
    have h0 := h z hz
    rw [hl.2 hv, sub_self, mul_zero, add_zero]
    simpa [hv] using h0
  have h0 := h c (hc.symm ▸ one_ne_zero)
  rw [hv, zero_div] at h0
  apply dvd_add h0
  apply dvd_mul_of_dvd_right
  by_cases hz : V = 0
  · rw [hl.2 hz, sub_self]
    exact dvd_zero _
  obtain ⟨z,hz⟩ := nonzero (mul_ne_zero huv.1 hz)
  rw [eval_mul] at hz
  have ha := left_ne_zero_of_mul hz
  have hb := right_ne_zero_of_mul hz
  have ht := h z ha
  rw [hl.1] at ht
  have hv' := (dvd_add_right h0).mp ht
  have hp := dvd_mul_of_dvd_right hv' (C (V.eval z / U.eval z)⁻¹)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (div_ne_zero hb ha), map_one, one_mul] at hp

private theorem axes_transfer [Infinite k] (huv : BasisPair U V) (hrs : BasisPair R S)
    (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hv : V = 0 → degreeOf 2 D = 0) (hs : S = 0 → degreeOf 3 D = 0)
    (f g u v : k[X])
    (h : ∀ z w, U.eval z ≠ 0 → R.eval w ≠ 0 →
      d ∣ applyTo f (V.eval z / U.eval z) (S.eval w / R.eval w) D * u -
        applyTo g (V.eval z / U.eval z) (S.eval w / R.eval w) D * v) :
    ∀ s t, d ∣ applyTo f s t D * u - applyTo g s t D * v := by
  intro s t
  refine axis_transfer huv (axis_mix (axes_linear hd hv hs f t).1 (axes_linear hd hv hs g t).1 u v) ?_ s
  intro z hz
  refine axis_transfer hrs (axis_mix (axes_linear hd hv hs f _).2 (axes_linear hd hv hs g _).2 u v) ?_ t
  exact fun w hw => h z w hz hw

private theorem separate_samples (hb : Separated B) (z w z' w' : k) (f g : k[X]) :
    First.sample z w f B * First.sample z' w' g B =
      First.sample z w g B * First.sample z' w' f B := by
  obtain ⟨G,J,rfl,h₂,h₃,h₁⟩ := hb
  have hG (F : k[X]) : First.sample z w F G = First.sample z' w' F G := by
    refine MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl
    have h := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
    fin_cases i
    · rfl
    · rfl
    · exact (h h₂).elim
    · exact (h h₃).elim
  have hJ (s t : k) : First.sample s t f J = First.sample s t g J := by
    refine MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl
    have h := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
    fin_cases i
    · rfl
    · exact (h h₁).elim
    · rfl
    · rfl
  rw [map_mul, map_mul, map_mul, map_mul, hG f, hG g, hJ, hJ]
  ring

private theorem cross_cancel {a b : k} {x y u v p q P Q : k[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (he : p*Q = q*P)
    (hp : d ∣ p - C a*x) (hq : d ∣ q - C a*y)
    (hP : d ∣ P - C b*u) (hQ : d ∣ Q - C b*v) :
    d ∣ x*v - y*u := by
  let π := Ideal.Quotient.mk (Ideal.span ({d} : Set k[X]))
  have lift (s t : k[X]) : d ∣ s-t ↔ π s = π t :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq.symm
  have h := congrArg π he
  rw [map_mul, map_mul, (lift ..).mp hp, (lift ..).mp hQ, (lift ..).mp hq, (lift ..).mp hP,
    map_mul, map_mul, map_mul, map_mul] at h
  apply (lift ..).mpr
  rw [map_mul, map_mul]
  have hu := ((isUnit_iff_ne_zero.mpr ha).map (C : k →+* k[X])).map π
  have hv := ((isUnit_iff_ne_zero.mpr hb).map (C : k →+* k[X])).map π
  apply (hu.mul hv).mul_left_cancel
  calc
    _ = π (C a) * π x * (π (C b) * π v) := by ring
    _ = _ := h.trans (by ring)


theorem separate_full [Infinite k] (hUV : BasisPair U V) (hRS : BasisPair R S)
    (hB : First.Sized 170 1 1 B₀) (hb : BilinearFull ξ U V R S B B₀)
    (hv : V≠0) (hs : S≠0) (hsep : Separated B) (s t s' t' : k) (f g : k[X]) :
    («X»-C ξ)^2130706433 ∣ applyTo f s t B₀ * applyTo g s' t' B₀ -
      applyTo g s t B₀ * applyTo f s' t' B₀ := by
  have hV (h : V=0) : degreeOf 2 B₀ = 0 := (hv h).elim
  have hS (h : S=0) : degreeOf 3 B₀ = 0 := (hs h).elim
  have hD : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B₀ := hB.2
  refine axes_transfer hUV hRS hD hV hS f g _ _ ?_ s t
  intro z w hz hw
  rw [mul_comm (applyTo f _ _ _), mul_comm (applyTo g (V.eval z / U.eval z) _ _)]
  refine axes_transfer hUV hRS hD hV hS g f _ _ ?_ s' t'
  intro z' w' hz' hw'
  rw [mul_comm (applyTo g _ _ _), mul_comm (applyTo f (V.eval z' / U.eval z') _ _)]
  exact cross_cancel (mul_ne_zero hz hw) (mul_ne_zero hz' hw')
    (separate_samples hsep z w z' w' f g)
    (hb z w f hz hw) (hb z w g hz hw) (hb z' w' f hz' hw') (hb z' w' g hz' hw')
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Cross
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
section
namespace Cross
variable {D : Type} [CommRing D]
variable {a b c d e f g h u v w z : D} {H J : Fin 4 → D}

def ul (a b c d : D) : Fin 4 → D := ![b*d,-a*d,-b*c,a*c]

def vl (a b c d e f g h : D) : Fin 4 → D :=
  ![b*h-f*d,e*d-a*h,f*c-b*g,a*g-e*c]

structure Bases (a b c d e f g h u v w z : D) : Prop where
  x : a*v-b*u=1
  y : c*z-d*w=1
  live : IsUnit (a*f-b*e) ∨ IsUnit (c*h-d*g)

theorem vl_x (a b c d e f g h l m : D) :
    ray (vl a b c d e f g h) l m c d = -(a*m-b*l)*(c*h-d*g) := by
  simp [ray,vl]
  ring

theorem vl_y (a b c d e f g h n p : D) :
    ray (vl a b c d e f g h) a b n p = (a*f-b*e)*(c*p-d*n) := by
  simp [ray,vl]
  ring

theorem pinch (t : Bases a b c d e f g h u v w z)
    (h₀ : ray H a b c d=0) (h₁ : ray H e f c d + ray H a b g h=0) :
    (a*f-b*e)*ray H u v c d + (c*h-d*g)*ray H a b w z=0 := by
  have h₂ : (a*f-b*e)*ray H u v c d + (v*e-u*f)*ray H a b c d =
      (a*v-b*u)*ray H e f c d := by unfold ray;ring
  have h₃ : (c*h-d*g)*ray H a b w z + (z*g-w*h)*ray H a b c d =
      (c*z-d*w)*ray H a b g h := by unfold ray;ring
  rw [t.x,h₀,mul_zero,add_zero,one_mul] at h₂
  rw [t.y,h₀,mul_zero,add_zero,one_mul] at h₃
  rwa [h₂,h₃]

private theorem vanish (hx : a*v-b*u=1) (hy : c*z-d*w=1)
    (h₀ : ray H a b c d=0) (h₁ : ray H u v c d=0) (h₂ : ray H a b w z=0) :
    ∀ r, H r=ray H u v w z * ul a b c d r := by
  have he (l m n p : D) : ray H l m n p = (a*m-b*l)*(c*p-d*n)*ray H u v w z := by
    have h' : (a*v-b*u)*(c*z-d*w)*ray H l m n p =
        (v*l-u*m)*(z*n-w*p)*ray H a b c d + (a*m-b*l)*(z*n-w*p)*ray H u v c d +
        (v*l-u*m)*(c*p-d*n)*ray H a b w z + (a*m-b*l)*(c*p-d*n)*ray H u v w z := by
      unfold ray
      ring
    simpa only [hx,hy,h₀,h₁,h₂,one_mul,mul_zero,add_zero,zero_add] using h'
  intro r
  fin_cases r
  · simpa [ray,ul,mul_comm] using he 1 0 1 0
  · simpa [ray,ul,mul_comm] using he 0 1 1 0
  · simpa [ray,ul,mul_comm] using he 1 0 0 1
  · simpa [ray,ul,mul_comm] using he 0 1 0 1

private theorem scale {A B L M : D} (h : IsUnit A ∨ IsUnit B)
    (he : A*L+B*M=0) : ∃ q, L=q*(-B) ∧ M=q*A := by
  rcases h with h|h
  · obtain ⟨q,hq⟩ := (h.dvd : A ∣ M)
    refine ⟨q,h.mul_right_cancel ?_,hq.trans (mul_comm ..)⟩
    rw [hq] at he
    linear_combination he
  · obtain ⟨q,hq⟩ := (h.dvd : B ∣ L)
    refine ⟨-q,by rw [hq];ring,h.mul_right_cancel ?_⟩
    rw [hq] at he
    linear_combination he

theorem Bases.expand (t : Bases a b c d e f g h u v w z)
    (h₀ : ray H a b c d=0) (h₁ : ray H e f c d + ray H a b g h=0) :
    ∃ p q, ∀r, H r = p*ul a b c d r + q*vl a b c d e f g h r := by
  obtain ⟨q,hq,hq'⟩ := scale t.live (pinch t h₀ h₁)
  let V := vl a b c d e f g h
  let F := fun r => H r - q * V r
  have hf (l m n p : D) : ray F l m n p = ray H l m n p - q*ray V l m n p := by
    unfold F ray
    ring
  have ha : ray F a b c d=0 := by
    rw [hf,h₀,show ray V a b c d = _ from vl_y ..]; ring
  have hb : ray F u v c d=0 := by
    rw [hf,hq,show ray V u v c d = _ from vl_x ..,t.x];ring
  have hc : ray F a b w z=0 := by
    rw [hf,hq',show ray V a b w z = _ from vl_y ..,t.y];ring
  refine ⟨ray F u v w z,q,fun r => ?_⟩
  exact sub_eq_iff_eq_add.mp (vanish t.x t.y ha hb hc r)

end Cross
end
section
namespace Cross
variable {D : Type} [CommRing D]
variable {a b c d e f g h u v w z : D} {H J : Fin 4 → D}

def minor (H J : Fin 4 → D) (r s : Fin 4) := H r*J s - H s*J r

def ann (a b c d e f g h : D) (H : Fin 4 → D) : Prop :=
  ray H a b c d=0 ∧ ray H e f c d+ray H a b g h=0

def biv (a b c d e f g h : D) : Fin 4 → Fin 4 → D :=
  minor (ul a b c d) (vl a b c d e f g h)

theorem Bases.image (t : Bases a b c d e f g h u v w z)
    (h₀ : ann a b c d e f g h H) (h₁ : ann a b c d e f g h J) :
    ∃ L, ∀ r s, minor H J r s = L*biv a b c d e f g h r s := by
  obtain ⟨p,q,hp⟩ := t.expand h₀.1 h₀.2
  obtain ⟨x,y,hx⟩ := t.expand h₁.1 h₁.2
  refine ⟨p*y-q*x,fun r s => ?_⟩
  unfold biv minor
  rw [hp,hp,hx,hx]
  ring

theorem Bases.paired (t : Bases a b c d e f g h u v w z)
    {G K : Fin 4 → D} (hH : ann a b c d e f g h H) (hJ : ann a b c d e f g h J)
    (hG : ann a b c d e f g h G) (hK : ann a b c d e f g h K) (i j r s : Fin 4) :
    minor H J i j * minor G K r s = minor H J r s * minor G K i j := by
  obtain ⟨x,hx⟩ := t.image hH hJ
  obtain ⟨y,hy⟩ := t.image hG hK
  rw [hx,hx,hy,hy]
  ring

theorem orient {A B : D} (h : IsUnit A ∨ IsUnit B) : ∃ U V, A*V - B*U=1 := by
  rcases h with h|h
  · obtain ⟨x,hx⟩ := (h.dvd : A ∣ 1)
    exact ⟨0,x,by rw [mul_zero,sub_zero,←hx]⟩
  · obtain ⟨x,hx⟩ := (h.dvd : B ∣ 1)
    exact ⟨-x,0,by rw [mul_zero,mul_neg,zero_sub,neg_neg,←hx]⟩

end Cross
end
end
section
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C
set_option maxHeartbeats 390000
set_option maxRecDepth 20000
section
namespace Cross
open Filter Cramer.Flux
variable {a b c d' e' f g' h' : k[X]} {ξ : k}

theorem plane_val (F : Form k) (s t y : k) :
    (Flux.plane s t F).eval (C y) = applyTo (C y) s t F := by
  suffices (evalRingHom (C y)).comp (Flux.plane s t) = applyTo (C y) s t from DFunLike.congr_fun this F
  refine MvPolynomial.ringHom_ext (fun _ => ?_) (fun i => ?_)
  · simp [Flux.plane,applyTo]
  · fin_cases i <;>simp [Flux.plane,applyTo]


end Cross
end
section
namespace Cross
open Filter Cramer.Flux
variable {a b c d' e' f g' h' : k[X]} {ξ : k}

private theorem shade_aux {R : Type} [CommRing R] {p U V a b c d e f g h : R}
    (h0 : p ∣ U*a-V*e) (h1 : p ∣ U*b-V*f)
    (h2 : p ∣ U*c-V*g) (h3 : p ∣ U*d-V*h) (i j l m : R) :
    p ∣ U*(i*a+j*b+l*c+m*d) - V*(i*e+j*f+l*g+m*h) := by
  have hh := dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h0 i)
    (dvd_mul_of_dvd_right h1 j)) (dvd_mul_of_dvd_right h2 l)) (dvd_mul_of_dvd_right h3 m)
  convert hh using 1
  ring

theorem shade {p U V : k[X]} {y : k}
    (ha : ∀ s t,p ∣ U*applyTo (C y) s t P - V*applyTo (C y) s t A)
    (a b c d : k[X]) : p ∣ U*Meet.polar a b c d P (C y) - V*Meet.polar a b c d A (C y) := by
  exact shade_aux (ha 0 0) (ha 1 0) (ha 0 1) (ha 1 1)
    ((a-b)*(c-d)) (b*(c-d)) ((a-b)*d) (b*d)

end Cross
end
section
namespace Cross
open Filter Cramer.Flux
variable {a b c d' e' f g' h' : k[X]} {ξ : k}

theorem lift_samples [Infinite k] {p : k[X]} {F : k[X][X]}
    (hf : ∀ᶠ y : k in cofinite, p ∣ F.eval (C y)) : C p ∣ F := by
  suffices ∀ n : ℕ, ∀ G : k[X][X], G.natDegree ≤ n →
      (∀ᶠ y : k in cofinite, p ∣ G.eval (C y)) → C p ∣ G from
    this _ F le_rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hn h
    obtain ⟨x,hx⟩ := h.exists
    obtain ⟨«Z»,hz⟩ := X_sub_C_dvd_sub_C_eval (p:=G) (a:=C x)
    have hZ : C p ∣ «Z» := by
      by_cases he : «Z»=0
      · rw [he];exact dvd_zero _
      have hm := natDegree_sub_le G (C (G.eval (C x)))
      rw [hz,natDegree_mul (X_sub_C_ne_zero _) he,natDegree_X_sub_C,natDegree_C] at hm
      apply ih «Z».natDegree (by omega) «Z» le_rfl
      filter_upwards [h,eventually_cofinite_ne x] with y hy hxy
      have hd : p ∣ (G-C (G.eval (C x))).eval (C y) := by
        rw [eval_sub,eval_C]; exact dvd_sub hy hx
      rw [hz,eval_mul,eval_sub,eval_X,eval_C,← Polynomial.C_sub] at hd
      have ht := dvd_mul_of_dvd_right hd (C (y-x)⁻¹)
      rwa [←mul_assoc,← Polynomial.C_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hxy),map_one,one_mul] at ht
    rw [sub_eq_iff_eq_add.mp hz]
    exact dvd_add (dvd_mul_of_dvd_right hZ _) (map_dvd C hx)

theorem release {U V : k[X]} {r : ℕ} (hu : U.eval ξ ≠ 0)
    (h : («X»-C ξ)^r ∣ U*V) : («X»-C ξ)^r ∣ V := by
  by_cases hv : V=0
  · rw [hv];exact dvd_zero _
  have hn : U≠0 := by intro he;rw [he,eval_zero] at hu; contradiction
  rwa [← le_rootMultiplicity_iff (mul_ne_zero hn hv),rootMultiplicity_mul (mul_ne_zero hn hv),
    rootMultiplicity_eq_zero (show ¬U.IsRoot ξ from hu),zero_add,le_rootMultiplicity_iff hv] at h


end Cross
end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
set_option linter.all false
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
section
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C
set_option maxHeartbeats 2000000
section
namespace Cross
open Filter Cramer.Flux
variable {a b c d' e' f g' h' : k[X]} {ξ : k}

theorem beam_val (F : Form k) (a b c d : k[X]) (y : k) :
    (beam F a b c d).eval (C y) = Meet.polar a b c d F (C y) := by
  simp only [beam,eval_add,eval_mul,eval_C,plane_val];rfl

structure Ties (ξ : k) (a b c d e f g h : k[X]) (A B : Form k) : Prop where
  left : Meet.Live ξ a b
  right : Meet.Live ξ c d
  fresh : Meet.Distinct ξ a b c d e f g h
  first : ∀ i, («X»-C ξ)^537785567 ∣ ray (Aster71.Plane.Cramer.Flux.panel A i) a b c d
  second : ∀ i, («X»-C ξ)^537785567 ∣ ray (Aster71.Plane.Cramer.Flux.panel B i) a b c d
  third : ∀ i, («X»-C ξ)^537785567 ∣ ray (Aster71.Plane.Cramer.Flux.panel B i) e f c d + ray (Aster71.Plane.Cramer.Flux.panel B i) a b g h

theorem ties [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hc : Crossed ξ A B P Q) (hs : Small A B) (ht : Meet.Deep.Track ξ a b c d' P Q) :
    ∃ e f g h, Ties ξ a b c d' e f g h A B := by
  let p := («X»-C ξ)^537785567
  have hl : p ∣ («X»-C ξ)^2130706433 := pow_dvd_pow _ (by decide)
  obtain ⟨e,f,l,m,hd,he⟩ := ht.axis
  have hw : ∀ᶠ y : k in cofinite,
      (p ∣ (beam A a b c d').eval (C y)) ∧
      (p ∣ (beam B a b c d').eval (C y)) ∧
      (p ∣ (beam B e f c d'+beam B a b l m).eval (C y)) := by
    filter_upwards [align h hc hs] with y hy
    obtain ⟨U,V,hv⟩ := hy
    rw [eval_add,beam_val,beam_val,beam_val,beam_val]
    refine ⟨?_,?_,?_⟩
    · have hj := dvd_sub (dvd_mul_of_dvd_right (hl.trans (ht.num (C y))) U)
        (shade hv.num a b c d')
      rw [sub_sub_cancel] at hj
      exact release hv.unit hj
    · have hj := dvd_sub (dvd_mul_of_dvd_right (hl.trans (ht.den (C y))) U)
        (shade hv.den a b c d')
      rw [sub_sub_cancel] at hj
      exact release hv.unit hj
    · have hj := dvd_sub (dvd_mul_of_dvd_right (hl.trans (he y)) U)
        (dvd_add (shade hv.den e f c d') (shade hv.den a b l m))
      rw [sub_add_sub_comm,←mul_add,←mul_add,sub_sub_cancel] at hj
      exact release hv.unit hj
  have ha := (C_dvd_iff_dvd_coeff ..).mp (lift_samples (hw.mono fun _ ht => ht.1))
  have hb := (C_dvd_iff_dvd_coeff ..).mp (lift_samples (hw.mono fun _ ht => ht.2.1))
  have hh := (C_dvd_iff_dvd_coeff ..).mp (lift_samples (hw.mono fun _ ht => ht.2.2))
  simp only [coeff_add,beam_coeff] at ha hb hh
  exact ⟨e,f,l,m,ht.left,ht.right,hd,ha,hb,hh⟩
end Cross
end
section
namespace Cross
open Cramer.Flux

private theorem coeff_size [Infinite k] {F : k[X][X]} {n : ℕ}
    (h : ∀ y : k, (F.eval (C y)).natDegree ≤ n) (i : ℕ) :
    (F.coeff i).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  by_cases hi : F.natDegree < i
  · rw [coeff_eq_zero_of_natDegree_lt hi,coeff_zero]
  let G := ∑ r ∈ Finset.range (F.natDegree+1), C ((F.coeff r).coeff j) * «X»^r
  have he (y : k) : G.eval y = (F.eval (C y)).coeff j := by
    conv_rhs => rw [eval_eq_sum_range,finsetSum_coeff]
    unfold G
    rw [eval_finsetSum]
    refine sum_congr rfl fun r _ => ?_
    rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm (F.coeff r),←map_pow C y r,coeff_C_mul,mul_comm]
  have hn : G=0 := Polynomial.funext fun y => by
    rw [he,coeff_eq_zero_of_natDegree_lt ((h y).trans_lt hj),eval_zero]
  have hc := congrArg (fun P : k[X] => P.coeff i) hn
  change G.coeff i = (0:k[X]).coeff i at hc
  have ha : i∈Finset.range (F.natDegree+1) := Finset.mem_range.mpr (by omega)
  unfold G at hc
  rw [finsetSum_coeff,sum_eq_single_of_mem i ha,coeff_C_mul_X_pow,if_pos rfl,coeff_zero] at hc
  · exact hc
  intro j _ hn
  rw [coeff_C_mul_X_pow,if_neg (Ne.symm hn)]

theorem panel_size [Infinite k] {F : Form k} {n : ℕ}
    (h : ∀ y s t : k, (applyTo (C y) s t F).natDegree≤n) (i : ℕ) (r : Fin 4) :
    (Aster71.Plane.Cramer.Flux.panel F i r).natDegree ≤ n := by
  have hc (s t : k) : ((Flux.plane s t F).coeff i).natDegree≤n :=
    coeff_size (fun y => by rw [plane_val];exact h y s t) _
  have sub {p q : k[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
      (p-q).natDegree≤n := (natDegree_sub_le ..).trans (max_le hp hq)
  fin_cases r
  · exact hc _ _
  · simp only [Aster71.Plane.Cramer.Flux.panel,Matrix.cons_val_one,coeff_sub]
    exact sub (hc _ _) (hc _ _)
  · simp only [Aster71.Plane.Cramer.Flux.panel,Matrix.cons_val_two,coeff_sub]
    exact sub (hc _ _) (hc _ _)
  simp only [Aster71.Plane.Cramer.Flux.panel,Matrix.cons_val_three,coeff_add,coeff_sub]
  exact (natDegree_add_le ..).trans (max_le (sub (sub (hc _ _) (hc _ _)) (hc _ _)) (hc _ _))

theorem Small.blade_size [Infinite k] (h : Small A B) (i j : ℕ) (r s : Fin 4) :
    (blade B i j r s).natDegree ≤ 2114592 := by
  have hl := panel_size h.den
  unfold blade
  exact (natDegree_sub_le ..).trans (max_le
    ((natDegree_mul_le ..).trans (Nat.add_le_add (hl ..) (hl ..)))
    ((natDegree_mul_le ..).trans (Nat.add_le_add (hl ..) (hl ..))))

theorem short_zero {x : k} {p : k[X]} {m n : ℕ} (hp : («X»-C x)^n ∣ p)
    (hl : p.natDegree ≤ m) (hn : m<n) : p=0 := by
  by_contra he
  have hh := natDegree_le_of_dvd hp he
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hh
  omega
end Cross
end
end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C
section
set_option maxHeartbeats 330000
namespace Cross
open Cramer.Flux
variable {D : Type} [CommRing D]
variable {a b c l m f u v : k[X]} {ξ : k}

theorem blade_map (φ : k[X] →+* D) (B : Form k) (i j : ℕ) (r s : Fin 4) :
    φ (blade B i j r s) = minor (φ ∘ Aster71.Plane.Cramer.Flux.panel B i) (φ ∘ Aster71.Plane.Cramer.Flux.panel B j) r s := by
  simp only [blade,minor,Function.comp_apply,map_sub,map_mul]

def Alike (B : Form k) : Prop :=
  ∀ (i j r s : ℕ) (p q t w : Fin 4),
    blade B i j p q * blade B r s t w = blade B i j t w * blade B r s p q

end Cross
end
section
set_option maxHeartbeats 340000
namespace Cross
open Cramer.Flux
variable {D : Type} [CommRing D] [IsDomain D] [NormalizedGCDMonoid D]

private theorem common {ι : Type} [Fintype ι] (T : ι → D) (ht : univ.gcd T = 1)
    {r : ι} (hn : T r ≠ 0) (J : ι → D)
    (hm : ∀s,T r*J s=T s*J r) : ∃u:D, ∀s,J s=u*T s := by
  have hd : T r ∣ univ.gcd (fun s => T s*J r) := by
    exact Finset.dvd_gcd fun s _ => by rw [←hm];exact dvd_mul_right _ _
  have he := (Finset.gcd_mul_right' univ T (J r)).dvd
  have hu := hd.trans he
  rw [ht,one_mul] at hu
  obtain ⟨u,hU⟩ := hu
  refine ⟨u,fun s => mul_left_cancel₀ hn ?_⟩
  rw [hm,hU]
  ring


theorem ratio_family {ι : Type} [Fintype ι] (E : ι → D) {i : ι} (hi : E i≠0) :
    ∃ T : ι → D, (∃ x:D, x≠0 ∧ ∀r,E r=x*T r) ∧
      (∀u:D, (∀r,u∣T r) → IsUnit u) ∧
      ∀ J : ι → D, (∀s,E i*J s=E s*J i) → ∃u:D, ∀s,J s=u*T s := by
  obtain ⟨T,hT,ht⟩ := Finset.extract_gcd E (show univ.Nonempty from ⟨i,mem_univ i⟩)
  have he (r : ι) : E r = univ.gcd E*T r := hT r (mem_univ _)
  rw [he] at hi
  refine ⟨T,⟨_,left_ne_zero_of_mul hi,he⟩,?_,?_⟩
  · intro u hu
    apply isUnit_of_dvd_one
    rw [←ht]
    exact Finset.dvd_gcd (fun z _ => hu z)
  intro J hJ
  apply common T ht (right_ne_zero_of_mul hi) J
  intro s
  have hh := hJ s
  rw [he,he,mul_assoc,mul_assoc] at hh
  exact mul_left_cancel₀ (left_ne_zero_of_mul hi) hh
end Cross
end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C
namespace Cross
open Cramer.Flux
private theorem peak {ι : Type} [Fintype ι] (T : ι → k[X]) (h : ∃r,T r≠0) :
    ∃r,T r ≠ 0 ∧ ∀s,(T s).natDegree ≤ (T r).natDegree := by
  let U := univ.filter fun r => T r ≠ 0
  obtain ⟨q,hq⟩ := h
  obtain ⟨r,hr,hm⟩ := Finset.exists_max_image U (fun s => (T s).natDegree)
    ⟨q,mem_filter.mpr ⟨mem_univ _,hq⟩⟩
  refine ⟨r,(mem_filter.mp hr).2,fun s => ?_⟩
  by_cases hs : T s=0
  · rw [hs,natDegree_zero];exact Nat.zero_le _
  exact hm s (mem_filter.mpr ⟨mem_univ _,hs⟩)

def Flat (B : Form k) : Prop := ∀ i j r s, blade B i j r s=0

theorem Alike.plucker (h : Alike B) (hn : ¬Flat B) :
    ∃ T w, Plucker B T w := by
  unfold Flat at hn
  push Not at hn
  obtain ⟨i,j,r,s,h₀⟩ := hn
  let E := fun p : Fin 4 × Fin 4 => blade B i j p.1 p.2

  obtain ⟨T,⟨x,hx,he⟩,hu,hf⟩ := ratio_family E (i:=(r,s)) h₀
  have hl : E (r,s) ≠ 0 := h₀
  rw [he] at hl
  obtain ⟨p,hp,hw⟩ := peak T ⟨(r,s),right_ne_zero_of_mul hl⟩
  refine ⟨fun i j => T (i,j),(T p).natDegree,fun i j => hw (i,j),
    ⟨p.1,p.2,hp,rfl⟩,?_,⟨i,j,x,hx,fun a b => he (a,b)⟩,
    fun u h₁ => hu u (fun q => h₁ q.1 q.2)⟩
  intro l m
  obtain ⟨v,hv⟩ := hf (fun z => blade B l m z.1 z.2) (fun z => h i j l m r s z.1 z.2)
  exact ⟨v,fun i j => hv (i,j)⟩
end Cross
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
