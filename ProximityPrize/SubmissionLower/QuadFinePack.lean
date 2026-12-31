import ProximityPrize.SubmissionLower.QuadFineClash
import ProximityPrize.SubmissionLower.QuadScalarSame
import ProximityPrize.SubmissionLower.QuadFineGeneric
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
section
set_option maxHeartbeats 580000
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


variable {ι : k →+* K} {ξ y s α : K}

theorem conjugate_coef (ι : k →+* K) (ξ y : K) (σ : k →+* k) (τ : K →+* K)
    (hτ : ∀ a, τ (ι a) = ι (σ a)) (hξ : τ ξ=ξ) (hy : τ y=y)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H)) :
    ∃ d : K, d≠0 ∧ (coef H (curve ι ξ y 0 0)).map (mapRingHom τ) =
      scale (coef H (curve ι ξ y 0 0)) (C d) := by
  obtain ⟨δ,hδ,hm⟩ := associated_parts σ ha
  refine ⟨ι δ,(map_ne_zero_iff ι ι.injective).mpr hδ,?_⟩
  have h (i j : ℕ) : (curve ι ξ y 0 0 (part H i j)).map τ =
      C (ι δ)*curve ι ξ y 0 0 (part H i j) := by
    rw [←project_curve ι ξ y 0 0 σ τ hτ hξ hy,hm i j,map_zero,map_mul]
    simp [curve]
  simp only [coef,Coef.map,scale,coe_mapRingHom,h]

theorem Ticket.mapped (p : Ticket ι ξ y s α P Q H) (σ : k →+* k) (τ : K →+* K)
    (hτ : ∀ a, τ (ι a) = ι (σ a)) (hξ : τ ξ=ξ) (hy : τ y=y)
    (hf : FormalFlow (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H) :
    Ticket ι ξ y (τ s) (τ α) (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H := by
  refine ⟨hf,p.weight,(map_ne_zero_iff τ τ.injective).mpr p.nq,?_⟩
  have h := project_curve ι ξ y 0 s σ τ hτ hξ hy Q
  rwa [map_zero,p.chart,map_C] at h

theorem Ticket.mapped_point (p : Ticket ι ξ y s α P Q H) (σ : k →+* k) (τ : K →+* K)
    (hτ : ∀ a, τ (ι a) = ι (σ a)) (hξ : τ ξ=ξ) (hy : τ y=y)
    (q : Ticket ι ξ y (τ s) (τ α) (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H) :
    p.point.V.map τ=q.point.V ∧ p.point.W.map τ=q.point.W := by
  have h (F : Form k) : (curve ι ξ y 0 s F).map τ =
      curve ι ξ y 0 (τ s) (MvPolynomial.map σ F) := by
    rw [←project_curve ι ξ y 0 s σ τ hτ hξ hy,map_zero]
  simp only [point,Polynomial.map_mul,Polynomial.map_pow,map_C,map_inv₀,h,map_jet,and_self]

end Fine

end
section
set_option maxHeartbeats 470000
namespace Fine
open FormalFlow MvPolynomial Vertical Aster71.Plane.Quad

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

structure Setup (P Q : Form k) (H : Frm) : Prop where
  flow : FormalFlow P Q H
  weight : weightedTotalDegree Fin.val H ≤ 7
  total : H.totalDegree ≤ 18
  last : degreeOf 3 H = 2
  prime : Prime H
  pdeg : degreeOf 2 P ≤ 30
  py : degreeOf 1 P ≤ 85
  qy : degreeOf 1 Q ≤ 85
  pz : degreeOf 3 P ≤ 359
  qz : degreeOf 3 Q ≤ 359
  prep : Dense.Prepared P Q
  qne : Q ≠ 0
  qdeg : degreeOf 2 Q = 0
  active : part H 2 1 ≠ 0

structure Shield (T : Form k) : Prop where
  live : T ≠ 0
  ny : T.degreeOf 1 ≤ 500
  nz : T.degreeOf 3 ≤ 359

def Exposed (P Q : Form k) (H : Frm) (U : Form k) (a b : k) (T : Form k) : Prop :=
  T ≠ 0 ∧ T.degreeOf 1 ≤ 1000 ∧ T.degreeOf 3 ≤ 800 ∧
    ∀ {K : Type} [Field K] (φ : Form k →+* K), φ T ≠ 0 →
      φ Q ≠ 0 ∧ φ (part H 2 1) ≠ 0 ∧ φ (part H 0 2) ≠ 0 ∧
      φ (wedge P Q a b) ≠ 0 ∧ (φ (raw H).A ≠ 0 ∨ φ (raw H).B ≠ 0) ∧ φ U ≠ 0

theorem Setup.protect [Infinite k] (h : Setup P Q H) {S : Form k} (hs : Shield S) :
    ∃ a b T, Exposed P Q H S a b T := by
  obtain ⟨a,b,ha⟩ := Label.variation h.prep
  have hx := residual h.weight h.active h.prime h.last
  obtain ⟨U,hu,hr⟩ : ∃ U : Form k, U≠0 ∧ (U=(raw H).A ∨ U=(raw H).B) := by
    rcases hx with hx|hx
    · exact ⟨_,hx,Or.inl rfl⟩
    exact ⟨_,hx,Or.inr rfl⟩
  let T := Q * part H 2 1 * part H 0 2 * wedge P Q a b * U * S
  refine ⟨a,b,T,mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.qne h.active)
    (part_ne h.weight h.last)) ha) hu) hs.live,?_,?_,?_⟩
  · have hu₁ : U.degreeOf 1 ≤ 126 := by
      have hh := raw_width h.total 1 (Or.inl rfl)
      rcases hr with rfl|rfl
      · exact hh.1
      exact hh.2
    have hw := wedge_width P Q a b 1
    simp only [show (1:Fin 4)≠3 by decide,if_false] at hw
    apply (degreeOf_mul_le ..).trans
    apply (Nat.add_le_add ((degreeOf_mul_le ..).trans (Nat.add_le_add ((degreeOf_mul_le ..).trans (Nat.add_le_add
      ((degreeOf_mul_le ..).trans (Nat.add_le_add
        ((degreeOf_mul_le ..).trans (Nat.add_le_add h.qy
          (degree_part_y h.total 2 1))) (degree_part_y h.total 0 2))) (hw.trans (Nat.add_le_add h.py h.qy)))) hu₁)) hs.ny).trans
    decide
  · have hu₃ : U.degreeOf 3 ≤ 0 := by
      have hh := raw_width h.total 3 (Or.inr rfl)
      rcases hr with rfl|rfl
      · exact hh.1
      exact hh.2
    have hw := wedge_width P Q a b 3
    rw [if_pos rfl] at hw
    apply (degreeOf_mul_le ..).trans
    apply (Nat.add_le_add ((degreeOf_mul_le ..).trans (Nat.add_le_add ((degreeOf_mul_le ..).trans (Nat.add_le_add
      ((degreeOf_mul_le ..).trans (Nat.add_le_add
        ((degreeOf_mul_le ..).trans (Nat.add_le_add h.qz
        (part_free H 2 1).le)) (part_free H 0 2).le)) hw)) hu₃)) hs.nz).trans
    decide
  intro K _ φ ht
  simp only [T,map_mul,mul_ne_zero_iff] at ht
  refine ⟨ht.1.1.1.1.1,ht.1.1.1.1.2,ht.1.1.1.2,ht.1.1.2,?_,ht.2⟩
  rcases hr with rfl|rfl
  · exact Or.inl ht.1.2
  exact Or.inr ht.1.2

end Fine
end
section
set_option maxHeartbeats 550000
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


structure Contest (ι : k →+* K) (ξ y s x : K) (σ : k →+* k) (τ : K →+* K)
    (P Q : Form k) (H : Frm) where
  v : K
  α : K
  a : k
  b : k
  d : K
  p : Ticket ι ξ y s α P Q H
  q : Ticket ι ξ y (τ s) (τ α) (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H
  r : Roots (coef H (curve ι ξ y 0 0))
  f : Clash r p.point q.point τ d x
  l : RatFunc K
  hq : degreeOf 2 Q = 0
  hz : degreeOf 3 Q ≤ 359
  he : eval₂Hom ι ![ξ,y,v,s] (part H 2 1)≠0
  hv : eval₂Hom ι ![ξ,y,v,s] (wedge P Q a b)≠0
  hE : eval₂Hom ι ![ξ,y,v,s] (part H 0 2)≠0
  hτ : ∀ a, τ (ι a)=ι (σ a)
  hξ : τ ξ=ξ
  hy : τ y=y
  hd : d≠0
  hc : (coef H (curve ι ξ y 0 0)).map (mapRingHom τ) =
      scale (coef H (curve ι ξ y 0 0)) (C d)
  hyx : p.point.Y.eval x≠0
  rep : Realizes (p.orbit hq hz v a b he hv) r f.A f.B l

variable {ι : k →+* K} {ξ y s x v α : K} {σ : k →+* k} {τ : K →+* K}
variable {S T : Form k} {a b : k}

theorem ticket_of_open (h : Setup P Q H) (hx : Exposed P Q H S a b T)
    (ht : eval₂Hom ι ![ξ,y,v,s] T≠0) :
    ∃ α, Ticket ι ξ y s α P Q H := by
  have hn := (hx.2.2.2 _ ht).1
  refine ⟨_,h.flow,h.weight,?_,single_const ι ξ y s h.qdeg⟩
  have he := curve_eval ι ξ y 0 s v Q
  rw [single_const ι ξ y s h.qdeg,eval_C,add_zero] at he
  rwa [he]

theorem roots_of_open [CharP K 2130706433] (h : Setup P Q H)
    (hx : Exposed P Q H S a b T) (ht : eval₂Hom ι ![ξ,y,v,s] T≠0) :
    Nonempty (Roots (coef H (curve ι ξ y 0 0))) := by
  obtain ⟨-,he,hE,hv,hab,-⟩ := hx.2.2.2 _ ht
  have hl {F : Form k} (hn : eval₂Hom ι ![ξ,y,v,s] F≠0) : curve ι ξ y 0 s F≠0 := by
    intro hf
    have hh := curve_eval ι ξ y 0 s v F
    rw [hf,eval_zero,add_zero] at hh
    exact hn hh.symm
  rw [coef_shift ι ξ y 0 0 s]
  apply obtain_roots (low_curve ι ξ y 0 s h.weight) _ (hl hE)
    (varied_chart ι ξ y 0 v s a b h.flow h.weight h.pz h.qz hv (hl he))
  rw [←raw_A,←raw_B]
  exact hab.imp hl hl

theorem contest_of_ticket [Infinite K] [CharP K 2130706433]
    (h : Setup P Q H) (hop : Exposed P Q H S a b T) (ht : eval₂Hom ι ![ξ,y,v,s] T≠0)
    (p : Ticket ι ξ y s α P Q H)
    (q : Ticket ι ξ y (τ s) (τ α) (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H)
    (hτ : ∀ a, τ (ι a)=ι (σ a)) (hξ : τ ξ=ξ) (hy : τ y=y)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hV : p.point.V.eval x=q.point.V.eval x) (hW : p.point.Y.eval x=q.point.Y.eval x)
    (hn : p.point.Y.eval x≠0) (hne : p.point.V≠q.point.V) :
    ∃ c : Contest ι ξ y s x σ τ P Q H, eval₂Hom ι ![ξ,y,c.v,s] S≠0 := by
  obtain ⟨-,he,hE,hv,-,hs⟩ := hop.2.2.2 _ ht
  obtain ⟨r⟩ := roots_of_open h hop ht
  obtain ⟨d,hd,hc⟩ := conjugate_coef ι ξ y σ τ hτ hξ hy ha
  obtain ⟨hm,hj⟩ := p.mapped_point σ τ hτ hξ hy q
  have hN : p.point.Y≠0 := fun e => hn (by rw [e,eval_zero])
  obtain ⟨f⟩ := clash r p.point q.point τ d x hd hc hm hj hV hW hne hn
  obtain ⟨l,rep⟩ := realize (p.orbit h.qdeg h.qz v a b he hv) r f.left hN
  exact ⟨⟨v,α,a,b,d,p,q,r,f,l,h.qdeg,h.qz,he,hv,hE,hτ,hξ,hy,hd,hc,hn,rep⟩,hs⟩
end Fine

end
end Aster71.Plane.QuadTaylor.Singular
end
set_option maxHeartbeats 620000

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)


def run (g : k[X]) (s t : k) : Form k →+* k[X] :=
  eval₂Hom C ![X,g,C s,C t]

def pack (i : Fin 4) : Form k →+* (Form k)[X] :=
  eval₂Hom (C.comp MvPolynomial.C)
    ![C (MvPolynomial.X 0),C (MvPolynomial.X 1),X,C (MvPolynomial.X i)]

def pulse (P Q : Form k) :=
  Q * Rank.side P + P * pderiv 2 P - P * Rank.side Q

def echo (H : Frm) (P Q : Form k) :=
  2*part H 0 2*pulse P Q+part H 2 1*P^2+part H 1 1*P*Q+part H 0 1*Q^2

def offset (P Q R S : Form k) : (Form k)[X] :=
  pack 2 P*pack 3 S - pack 3 R*pack 2 Q

def twin (E Q J S : Form k) : (Form k)[X] :=
  pack 2 E*pack 3 S^2 + pack 3 J*pack 2 Q^2

theorem pulse_eq (P : Form k) (hQ : degreeOf 2 Q=0) :
    Ray.chartJetFull P Q=Q * pulse P Q := by
  have hn : pderiv 2 Q=0 :=
    MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hv => (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hv) hQ
  unfold Ray.chartJetFull Ray.chartJet pulse
  rw [hn]
  ring

theorem map_pack (g : k[X]) (s t : k) (A : Form k) :
    (pack 2 A).map ((ιp).comp (run g s t))=curve ι Ξ (ιp g) 0 (ι s) A ∧
    (pack 3 A).map ((ιp).comp (run g s t))=curve ι Ξ (ιp g) 0 (ι t) A := by
  constructor
  · suffices (mapRingHom ((ιp).comp (run g s t))).comp (pack 2) =
        curve ι Ξ (ιp g) 0 (ι s) from DFunLike.congr_fun this A
    apply MvPolynomial.ringHom_ext
    · intro a; simp [coe_mapRingHom,pack,run,curve,RatFunc.algebraMap_C]
    intro i; fin_cases i <;> simp [coe_mapRingHom,pack,run,curve,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
  · suffices (mapRingHom ((ιp).comp (run g s t))).comp (pack 3) =
        curve ι Ξ (ιp g) 0 (ι t) from DFunLike.congr_fun this A
    apply MvPolynomial.ringHom_ext
    · intro a; simp [coe_mapRingHom,pack,run,curve,RatFunc.algebraMap_C]
    intro i; fin_cases i <;> simp [coe_mapRingHom,pack,run,curve,RatFunc.algebraMap_X,RatFunc.algebraMap_C]

end Fine

end Aster71.Plane.QuadTaylor.Singular
end
