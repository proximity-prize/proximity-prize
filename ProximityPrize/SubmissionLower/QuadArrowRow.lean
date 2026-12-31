import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.CharP.Subring
import ProximityPrize.SubmissionLower.QuadDualPencil
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import ProximityPrize.SubmissionLower.QuadFineAcross
import ProximityPrize.SubmissionLower.QuadFirstCount
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import ProximityPrize.SubmissionLower.QuadFineGeneric
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option Elab.async false
section
set_option linter.all false
section
open Polynomial
variable {R B : Type} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [WfDvdMonoid R[X]] {F G L : R[X]} {φ : R →+* B} {u : B}
set_option maxHeartbeats 1500000
theorem pick (hn : F.map φ≠0) (h : (F.map φ).eval u=0) :
    ∃ L : R[X], Irreducible L ∧ L ∣ F ∧ L.natDegree ≠ 0 ∧ (L.map φ).eval u=0 := by
  have aux : ∃ L : R[X], Irreducible L ∧ L∣F ∧ (L.map φ).eval u=0 := by
    induction F using WfDvdMonoid.induction_on_irreducible with
    | zero => exact (hn (by rw [Polynomial.map_zero])).elim
    | unit f hf => exact ((hf.map ((evalRingHom u).comp (mapRingHom φ))).ne_zero h).elim
    | mul a i _ hi ih =>
      rw [Polynomial.map_mul] at hn h
      rw [eval_mul] at h
      rcases mul_eq_zero.mp h with h|h
      · exact ⟨i,hi,dvd_mul_right ..,h⟩
      obtain ⟨L,hL,hD,hZ⟩ := ih (right_ne_zero_of_mul hn) h
      exact ⟨L,hL,dvd_mul_of_dvd_right hD _,hZ⟩
  obtain ⟨L,hL,hD,hZ⟩ := aux
  refine ⟨L,hL,hD,?_,hZ⟩
  intro hz
  have hne : L.map φ≠0 := ne_zero_of_dvd_ne_zero hn ((mapRingHom φ).map_dvd hD)
  rw [eq_C_of_natDegree_eq_zero hz,map_C,eval_C] at hZ
  rw [eq_C_of_natDegree_eq_zero hz,map_C,hZ,map_zero] at hne
  contradiction

variable {E K : Type} [Field E] [Algebra R E] [IsFractionRing R E]
  [Field K] [IsAlgClosed K] [NormalizedGCDMonoid R]

theorem component (ψ : E →+* K) (hi : Irreducible L)
    (hd : L.natDegree≠0) (h : ¬L∣G) :
    let m := ψ.comp (algebraMap R E)
    IsCoprime (L.map m) (G.map m) ∧ ∃ x : K, (L.map m).eval x=0 ∧ (G.map m).eval x≠0 := by
  intro m
  have hr := hi.isPrimitive hd
  have hl : Irreducible (L.map (algebraMap R E)) :=
    (hr.irreducible_iff_irreducible_map_fraction_map (K:=E)).mp hi
  have hc : IsCoprime (L.map m) (G.map m) := by
    unfold m
    rw [←Polynomial.map_map,←Polynomial.map_map]
    exact IsCoprime.map (hl.coprime_iff_not_dvd.mpr fun he =>
      h (hr.dvd_of_fraction_map_dvd_fraction_map he)) (mapRingHom ψ)
  have hm : Function.Injective m := ψ.injective.comp (IsFractionRing.injective ..)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (L.map m) (fun h₀ => hd (by
    rw [←natDegree_map_eq_of_injective hm, natDegree_eq_of_degree_eq_some h₀];rfl))
  refine ⟨hc,x,hx,?_⟩
  intro hz
  obtain ⟨a,b,hab⟩ := hc
  have := congrArg (eval x) hab
  rw [eval_add,eval_mul,eval_mul,hx.eq_zero,hz,mul_zero,mul_zero,zero_add,eval_one] at this
  exact zero_ne_one this

theorem descent (ψ : E →+* K) (hl : L∣F)
    (hd : L.natDegree≠0) (hc : IsCoprime (L.map (ψ.comp (algebraMap R E))) (G.map (ψ.comp (algebraMap R E))))
    {x : K} (hx : (L.map (ψ.comp (algebraMap R E))).eval x=0)
    (ht : F.map (ψ.comp (algebraMap R E)) ∣ (X-C x)*G.map (ψ.comp (algebraMap R E))) :
    L.natDegree=1 ∧ F.primPart ∣ L*G := by
  let m := ψ.comp (algebraMap R E)
  have hm : Function.Injective m := ψ.injective.comp (IsFractionRing.injective ..)
  have hv : L.map m ∣ X-C x :=
    hc.dvd_of_dvd_mul_right (dvd_trans ((mapRingHom m).map_dvd hl) ht)
  have hh := natDegree_le_of_dvd hv (X_sub_C_ne_zero _)
  rw [natDegree_X_sub_C, natDegree_map_eq_of_injective hm] at hh
  refine ⟨by omega,F.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (K:=E)
    ((map_dvd_map' ψ).mp ?_)⟩
  rw [Polynomial.map_map,Polynomial.map_map,Polynomial.map_mul]
  exact dvd_trans ((mapRingHom m).map_dvd F.primPart_dvd) (dvd_trans ht
    (mul_dvd_mul_right (dvd_iff_isRoot.mpr hx : X-C x ∣ L.map m) _))

theorem each (hn : F.map φ≠0) (h : (F.map φ).eval u=0) (hG : (G.map φ).eval u≠0)
    (hd : F.primPart ∣ L*G) :
    (L.map φ).eval u=0 := by
  have hc := F.eq_C_content_mul_primPart
  rw [hc] at h
  rw [Polynomial.map_mul,eval_mul] at h
  have hn' : (C F.content).map φ≠0 :=
    ne_zero_of_dvd_ne_zero hn ((mapRingHom φ).map_dvd (show C F.content∣F from ⟨_,hc⟩))
  rw [map_C] at hn' h
  rw [eval_C] at h
  obtain ⟨T,hT⟩ := hd
  have hh := congrArg (fun f : R[X] => (f.map φ).eval u) hT
  simp only [Polynomial.map_mul,eval_mul,(mul_eq_zero.mp h).resolve_left (C_ne_zero.mp hn'),zero_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_right hG

end
section
set_option maxHeartbeats 1400000
theorem extension {E L K : Type} [Field E] [Field L] [Field K] [Algebra E L]
    [Algebra.IsAlgebraic E L] [IsAlgClosed K] (u : E →+* K) :
    ∃ τ : L →+* K, ∀ a, τ (algebraMap E L a)=u a := by
  letI : Algebra E K := u.toAlgebra
  let φ : L →ₐ[E] K := IsAlgClosed.lift
  exact ⟨φ.toRingHom,fun a => φ.commutes a⟩

theorem extend_action {R E K : Type} [CommRing R] [IsDomain R]
    [Field E] [Algebra R E] [IsFractionRing R E]
    [Field K] [Algebra E K] [Algebra.IsAlgebraic E K] [IsAlgClosed K]
    (σ : R →+* R) (hs : Function.Injective σ) :
    let m := (algebraMap E K).comp (algebraMap R E)
    ∃ τ : K →+* K, ∀ a, τ (m a)=m (σ a) := by
  intro m
  have hi : Function.Injective m := (algebraMap E K).injective.comp (IsFractionRing.injective ..)
  let g : E →+* K := IsFractionRing.lift (g:=m.comp σ) (hi.comp hs)
  obtain ⟨τ,hτ⟩ := extension (L:=K) g
  refine ⟨τ,fun a => (hτ _).trans ?_⟩
  exact IsFractionRing.lift_algebraMap (g:=m.comp σ) (hi.comp hs) _

open MvPolynomial
variable {k E K : Type} [Field k] [Field E] [Field K]
local notation "R₀" => MvPolynomial (Fin 4) k
local notation "ν" => RingHom.comp (algebraMap E K) (algebraMap R₀ E)

theorem action [Algebra R₀ E] [IsFractionRing R₀ E]
    [Algebra E K] [Algebra.IsAlgebraic E K] [IsAlgClosed K]
    (σ : k →+* k) :
    ∃ τ : K →+* K, (∀ a, τ (ν (C a))=ν (C (σ a))) ∧ τ (ν (X 0))=ν (X 0) ∧
       τ (ν (X 1))=ν (X 1) ∧ τ (ν (X 2))=ν (X 3) := by
  let p := Equiv.swap (2:Fin 4) 3
  let f := (renameEquiv k p).toRingEquiv
  let s : R₀ →+* R₀ := f.toRingHom.comp (MvPolynomial.map σ)
  have hi : Function.Injective s :=
    f.injective.comp (MvPolynomial.map_injective σ σ.injective)
  obtain ⟨τ,h⟩ := extend_action (E:=E) (K:=K) s hi
  have hc (a : k) : s (C a) = C (σ a) := by
    change rename p (MvPolynomial.map σ (C a)) = _
    rw [map_C,rename_C]
  have hx (i : Fin 4) : s (X i) = X (p i) := by
    change rename p (MvPolynomial.map σ (X i)) = _
    rw [map_X,rename_X]
  exact ⟨τ,fun a => (h _).trans (congrArg ν (hc a)),
    (h _).trans (congrArg ν ((hx 0).trans (congrArg X (by unfold p; decide : p 0=0)))),
    (h _).trans (congrArg ν ((hx 1).trans (congrArg X (by unfold p; decide : p 1=1)))),
    (h _).trans (congrArg ν ((hx 2).trans (congrArg X (by unfold p; decide : p 2=3))))⟩

end
section
open Polynomial
variable {k : Type} [Field k]
local notation "Λ₀" => MvPolynomial (Fin 4) k
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 2200000
structure Carrier (F G L : Λ₀[X]) : Prop where
  prime : Irreducible L
  linear : L.natDegree=1
  sliced : L∣F
  test : ∀ {T : Type} [CommRing T] [IsDomain T] (φ : Λ₀ →+* T) (u : T),
    F.map φ≠0 → (F.map φ).eval u=0 → (G.map φ).eval u≠0 → (L.map φ).eval u=0

def OneCut (σ : k →+* k) (F G : Λ₀[X]) :=
  ∀ (K : Type) [Field K] [Infinite K] [CharP K 2130706433] (m : Λ₀ →+* K),
    Function.Injective m → ∀ τ : K →+* K, (∀ a, τ (m (c₀ a))=m (c₀ (σ a))) →
      τ (m (y₀ 0))=m (y₀ 0) → τ (m (y₀ 1))=m (y₀ 1) → τ (m (y₀ 2))=m (y₀ 3) →
      ∀ x : K, F.map m≠0 → (F.map m).eval x=0 → (G.map m).eval x≠0 →
      F.map m ∣ (X-C x)*G.map m

theorem OneCut.light [Infinite k] [CharP k 2130706433] {σ : k →+* k}
    {F G : Λ₀[X]} (h : OneCut σ F G) {T : Type} [CommRing T] [IsDomain T]
    {φ : Λ₀ →+* T} {u : T} (hn : F.map φ≠0) (hf : (F.map φ).eval u=0)
    (hg : (G.map φ).eval u≠0) :
    ∃ L, Carrier F G L := by
  letI : NormalizedGCDMonoid Λ₀ := Classical.choice inferInstance
  obtain ⟨L,hL,hd,hd',he⟩ := pick hn hf
  have hout : ¬L ∣ G := by
    rintro ⟨A,hA⟩
    apply hg
    rw [hA,Polynomial.map_mul,eval_mul,he,zero_mul]
  let E := FractionRing Λ₀
  let K := AlgebraicClosure E
  let ψ := algebraMap E K
  let m := ψ.comp (algebraMap Λ₀ E)
  have hi : Function.Injective m := ψ.injective.comp (IsFractionRing.injective ..)
  have hin : Function.Injective (m.comp c₀) := hi.comp (MvPolynomial.C_injective _ _)
  letI : Infinite K := Infinite.of_injective (m.comp c₀) hin
  letI : CharP K 2130706433 := charP_of_injective_ringHom hin _
  obtain ⟨τ,hτ,hξ,hy,ht⟩ := action (E:=E) (K:=K) σ
  obtain ⟨hc,x,hx,hg'⟩ := component ψ hL hd' hout
  have hn' : F.map m ≠ 0 := by
    intro heq
    have hz : F=0 := (map_injective m hi) (heq.trans (by rw [Polynomial.map_zero]))
    exact hn (by rw [hz,Polynomial.map_zero])
  have hf' : (F.map m).eval x=0 := by
    obtain ⟨A,hA⟩ := hd
    rw [hA,Polynomial.map_mul,eval_mul,hx,zero_mul]
  obtain ⟨hn₁,hst⟩ :=
    descent ψ hd hd' hc hx (h K m hi τ hτ hξ hy ht x hn' hf' hg')
  exact ⟨L,hL,hn₁,hd,fun _ _ hn hf hg => each hn hf hg hst⟩

end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem generic_curve (m : Form k →+* K) (i : Fin 4) (A : Form k) :
    (pack i A).map m=curve (m.comp c₀) (m (y₀ 0)) (m (y₀ 1)) 0 (m (y₀ i)) A := by
  suffices (mapRingHom m).comp (pack i) =
      curve (m.comp c₀) (m (y₀ 0)) (m (y₀ 1)) 0 (m (y₀ i)) from DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext
  · intro a; simp [pack,curve]
  intro j;fin_cases j <;> simp [pack,curve]

theorem independent (m : Form k →+* K) (hi : Function.Injective m) {T : Form k} (ht : T ≠ 0) :
    eval₂Hom (m.comp c₀) ![m (y₀ 0),m (y₀ 1),m (y₀ 3),m (y₀ 2)] T ≠ 0 := by
  let p := Equiv.swap (2:Fin 4) 3
  let f := (MvPolynomial.renameEquiv k p).toRingEquiv
  have h : eval₂Hom (m.comp c₀) ![m (y₀ 0),m (y₀ 1),m (y₀ 3),m (y₀ 2)] = m.comp f.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.eval₂Hom_C]
      change m (c₀ a)=m (MvPolynomial.rename p (c₀ a))
      rw [MvPolynomial.rename_C]
    intro j
    rw [MvPolynomial.eval₂Hom_X']
    change _=m (MvPolynomial.rename p (y₀ j))
    rw [MvPolynomial.rename_X]
    fin_cases j <;> rfl
  rw [h]
  exact (map_ne_zero_iff (m.comp f.toRingHom) (fun _ _ e => f.injective (hi e))).mpr ht

theorem spectral_meet {c : Coef K[X]} (r : Roots c) (p q : Point c)
    (he : c.e=C (c.e.coeff 0)) (h₀ : c.e.coeff 0 ≠ 0)
    {x : K} (hN : (p.N-q.N).eval x=0) (hY : (p.Y+q.Y).eval x≠0) :
    p.V.eval x=q.V.eval x ∧ p.Y.eval x=q.Y.eval x ∧ p.Y.eval x≠0 := by
  rw [eval_sub,sub_eq_zero] at hN
  have h₁ : p.V.eval x=q.V.eval x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
    rw [Point.N,Point.N,he,eval_mul,eval_pow,eval_C,eval_mul,eval_pow,eval_C] at hN
    exact hN
  have h₂ := congrArg (eval x) (p.on_roots r)
  have h₃ := congrArg (eval x) (q.on_roots r)
  simp only [eval_pow,eval_mul,eval_sub,hN] at h₂ h₃
  rw [eval_add] at hY
  have h₄ : p.Y.eval x=q.Y.eval x := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ hY
    rw [zero_mul]
    linear_combination h₂ - h₃
  refine ⟨h₁,h₄,fun e => hY ?_⟩
  rw [←h₄,e,zero_add]

theorem generic_divide [Infinite k] [CharP k 2130706433] [Infinite K] [CharP K 2130706433]
    (h : Setup P Q H) (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (m : Form k →+* K) (hi : Function.Injective m) (τ : K →+* K)
    (hτ : ∀ a, τ (m (c₀ a))=m (c₀ (σ a))) (hξ : τ (m (y₀ 0))=m (y₀ 0))
    (hy : τ (m (y₀ 1))=m (y₀ 1)) (ht : τ (m (y₀ 2))=m (y₀ 3))
    {x : K} (hne : (physicalF σ P Q).map m≠0)
    (hf : ((physicalF σ P Q).map m).eval x=0) (hg : ((physicalG σ P Q H).map m).eval x≠0) :
    RatioAt ((physicalF σ P Q).map m) ((physicalG σ P Q H).map m) x := by
  let ι := m.comp c₀
  let ξ := m (y₀ 0)
  let y := m (y₀ 1)
  let s := m (y₀ 2)
  let v := m (y₀ 3)
  obtain ⟨a,b,T,hT⟩ := h.protect h.sensor_shield
  have hop : eval₂Hom ι ![ξ,y,v,s] T≠0 := independent m hi hT.1
  obtain ⟨α,p⟩ := ticket_of_open h hT hop
  have q := p.mapped σ τ hτ hξ hy (p.flow.conjugate σ hσ ha)
  have hQ' : degreeOf 2 (MvPolynomial.map σ Q)=0 := by rw [mapped_width,h.qdeg]
  obtain ⟨hu,hw⟩ := p.align q h.qdeg hQ'
  let c := coef H (curve ι ξ y 0 0)
  have he : c.e = C (c.e.coeff 0) :=
    eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (small_curve ι ξ y 0 0 h.weight).he)
  have h₀ : c.e.coeff 0≠0 := by
    have hh := (hT.2.2.2 _ hop).2.1
    have hq : (curve ι ξ y 0 s (part H 2 1)).eval v≠0 := by rw [curve_eval,add_zero];exact hh
    rw [curve_part ι ξ y 0 s 0] at hq
    change c.e.eval v≠0 at hq
    rwa [he,eval_C] at hq
  have heq : (coef H (curve ι ξ y 0 0)).e = C (c.e.coeff 0) := he
  have hα := mul_ne_zero p.nq q.nq
  have hF : C (α*τ α)*(p.point.N-q.point.N) = C (c.e.coeff 0^2)*(physicalF σ P Q).map m := by
    rw [map_pow,←heq,hu]
    simp only [physicalF,offset,Polynomial.map_mul,Polynomial.map_sub,generic_curve]
    rw [show τ s=m (y₀ 3) from ht]
  have hG : C ((α*τ α)^2)*(p.point.Y+q.point.Y) = C (c.e.coeff 0^3)*(physicalG σ P Q H).map m := by
    rw [map_pow C (c.e.coeff 0),←heq,hw]
    simp only [physicalG,twin,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,generic_curve]
    rw [show τ s=m (y₀ 3) from ht]
  have hn : p.point.N-q.point.N ≠ 0 := by
    intro hn
    apply mul_ne_zero (C_ne_zero.mpr (pow_ne_zero 2 h₀)) hne
    rw [←hF,hn,mul_zero]
  obtain ⟨r⟩ := roots_of_open h hT hop
  obtain ⟨he₁,he₂,hny⟩ := spectral_meet r p.point q.point he h₀ (x:=x) (by
    have he := congrArg (eval x) hF
    rw [eval_mul,eval_C,eval_mul,hf,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hα) (by
      intro hy
      have he := congrArg (eval x) hG
      rw [eval_mul,hy,mul_zero,eval_mul,eval_C] at he
      exact mul_ne_zero (pow_ne_zero 3 h₀) hg he.symm)
  have hh : p.point.V≠q.point.V := by
    intro h₁;apply hn;rw [Point.N,Point.N,h₁,sub_self]
  obtain ⟨-,he',hE,hv,-,hs⟩ := hT.2.2.2 _ hop
  obtain ⟨d,hd,hc⟩ := conjugate_coef ι ξ y σ τ hτ hξ hy ha
  obtain ⟨hm,hj⟩ := p.mapped_point σ τ hτ hξ hy q
  have hN : p.point.Y≠0 := fun e => hny (by rw [e,eval_zero])
  obtain ⟨f⟩ := clash r p.point q.point τ d x hd hc hm hj he₁ he₂ hh hny
  obtain ⟨l,rep⟩ := realize (p.orbit h.qdeg h.qz v a b he' hv) r f.left hN
  let a' : Contest ι ξ y s x σ τ P Q H :=
    ⟨v,α,a,b,d,p,q,r,f,l,h.qdeg,h.qz,he',hv,hE,hτ,hξ,hy,hd,hc,hny,rep⟩
  obtain ⟨hd,hd',-⟩ := a'.divide hs
  have hr := a'.f.ratioAt a'.hyx hd hd'
  exact hr.rescale hα (pow_ne_zero 2 h₀) (pow_ne_zero 2 hα) (pow_ne_zero 3 h₀) hF hG

end
section
variable {F G L : (Form k)[X]}
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
def pair (L : (Form k)[X]) : Form k × Form k := (-L.coeff 0,L.coeff 1)

theorem Carrier.screen {T : Type} [CommRing T] [IsDomain T]
    (c : Carrier F G L) (φ : Form k →+* T) (u : T)
    (hn : F.map φ≠0) (hf : (F.map φ).eval u=0) (hg : (G.map φ).eval u≠0) :
    φ (pair L).2≠0 ∧ φ (pair L).1=φ (pair L).2*u := by
  have hx := c.test φ u hn hf hg
  have hl : L.map φ≠0 := ne_zero_of_dvd_ne_zero hn ((mapRingHom φ).map_dvd c.sliced)
  have he : L = C (pair L).2*X-C (pair L).1 := by
    simp only [pair,map_neg,sub_neg_eq_add]
    exact eq_X_add_C_of_natDegree_le_one c.linear.le
  have hm : L.map φ=C (φ (pair L).2)*X-C (φ (pair L).1) := by
    conv_lhs => rw [he,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,map_C]
  rw [hm,eval_sub,eval_mul,eval_C,eval_X,eval_C,sub_eq_zero] at hx
  refine ⟨?_,hx.symm⟩
  intro hz
  apply hl
  rw [hm,←hx,hz,map_zero,zero_mul,zero_mul,map_zero,sub_zero]

theorem Carrier.line [CharP k 2130706433] {σ : k →+* k}
    {z : k} {g : k[X]} (c : Carrier F G L)
    (h : RatioAt (F.map ((algebraMap k[X] (RatFunc k)).comp (run g z (σ z))))
      (G.map ((algebraMap k[X] (RatFunc k)).comp (run g z (σ z))))
      ((algebraMap k[X] (RatFunc k)) g.derivative)) :
    Solves g z (σ z) (pair L) := by
  obtain ⟨hN,hV⟩ := c.screen _ _ h.offset h.center h.unit
  constructor
  · intro hzero
    apply hN
    rw [RingHom.comp_apply,hzero,map_zero]
  · apply RatFunc.algebraMap_injective k
    rw [map_mul]
    exact hV

theorem full_cut [Infinite k] [CharP k 2130706433]
    (h : Setup P Q H) (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H)) :
    OneCut σ (physicalF σ P Q) (physicalG σ P Q H) := by
  intro E _ _ _ m hi τ hτ hξ hy ht x hn hf hg
  exact (generic_divide h σ hσ ha m hi τ hτ hξ hy ht hn hf hg).divide

theorem whole [Infinite k] [CharP k 2130706433]
    (h : Setup P Q H) (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k) (hl : 1800000000000000<Λ.card)
    (hg : Set.InjOn g ↑Λ) (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0) :
    ∃ Γ ⊆ Λ, Λ.card ≤ Γ.card+1800000000000000 ∧
      ∃ L, Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧
        ∀ z∈Γ, Solves (g z) z (σ z) (pair L) := by
  obtain ⟨Γ,hΓ,hc,ht⟩ := h.many h.sensor_shield σ hσ ha Λ g hg hfix he hn
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < Γ.card by omega)
  obtain ⟨c,hs⟩ := ht w hw
  have hr := Special.ratio c hs
  obtain ⟨L,hL⟩ := (full_cut h σ hσ ha).light hr.offset hr.center hr.unit
  refine ⟨Γ,hΓ,hc,L,hL,?_⟩
  intro z hz
  obtain ⟨d,hu⟩ := ht z hz
  exact hL.line (Special.ratio d hu)

end
section
variable {F G L : (Form k)[X]} {i : Fin 4} {d : ℕ}
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem eval_avoid [Infinite k] (hf : F ≠ 0) : ∃ a : k, F.eval (c₀ a) ≠ 0 := by
  by_contra! hs
  apply hf
  apply eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective (MvPolynomial.C_injective (Fin 4) k)).mono
  rintro _ ⟨a,rfl⟩
  exact hs a


theorem step (L : (Form k)[X]) (hf : Across i F d) (hl : L ∣ F)
    {a : k} (ha : F.eval (c₀ a) ≠ 0) : degreeOf i (L.eval (c₀ a)) ≤ d := by
  have hx : degreeOf i (F.eval (c₀ a)) ≤ d := by
    conv_lhs => rw [eval_eq_sum]
    unfold Polynomial.sum
    apply (MvPolynomial.degreeOf_sum_le ..).trans
    refine Finset.sup_le ?_
    intro n _
    apply (MvPolynomial.degreeOf_mul_le ..).trans
    apply (Nat.add_le_add (hf n) (MvPolynomial.degreeOf_pow_le ..)).trans
    simp
  obtain ⟨U,hu⟩ := hl
  rw [hu,eval_mul] at ha hx
  rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul ha) (right_ne_zero_of_mul ha)] at hx
  exact (Nat.le_add_right ..).trans hx

theorem Carrier.bound [Infinite k] (c : Carrier F G L) (hf : Across i F d) (hne : F ≠ 0) :
    degreeOf i (pair L).1 ≤ d ∧ degreeOf i (pair L).2 ≤ d := by
  obtain ⟨a,ha⟩ := eval_avoid hne
  obtain ⟨b,hb⟩ := eval_avoid (mul_ne_zero hne (X_sub_C_ne_zero (c₀ a)))
  rw [eval_mul,eval_sub,eval_X,eval_C] at hb
  have hj := step L hf c.sliced ha
  have hk := step L hf c.sliced (left_ne_zero_of_mul hb)
  have hl (a : k) : L.eval (c₀ a) = (pair L).2 * c₀ a - (pair L).1 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one c.linear.le,eval_add,eval_mul,eval_X,eval_C,eval_C]
    simp [pair]
  rw [hl] at hj hk
  have hw : degreeOf i (pair L).2 ≤ d := by
    have hh := (MvPolynomial.degreeOf_sub_le i _ _).trans (max_le hk hj)
    rw [sub_sub_sub_cancel_right,←mul_sub] at hh
    by_cases hn : (pair L).2=0
    · simp [hn]
    rw [MvPolynomial.degreeOf_mul_eq hn (right_ne_zero_of_mul hb)] at hh
    exact (Nat.le_add_right ..).trans hh
  refine ⟨?_,hw⟩
  have hp : degreeOf i ((pair L).2*c₀ a) ≤ d :=
    (MvPolynomial.degreeOf_mul_le ..).trans (by simpa using hw)
  have hq := (MvPolynomial.degreeOf_sub_le i _ _).trans (max_le hp hj)
  rwa [sub_sub_cancel] at hq

theorem across [Infinite k] (h : Setup P Q H) (σ : k →+* k) (i : Fin 4) (hi : i≠0) :
    Across i (physicalF σ P Q) (if i=1 then 170 else 359) := by
  have hA := Across.packaged 2 i hi h.py h.pz
  have hB := Across.packaged 2 i hi h.qy h.qz
  have hD := Across.packaged 3 i hi (F:=MvPolynomial.map σ P) (a:=85) (b:=359)
    (by rw [mapped_width];exact h.py) (by rw [mapped_width];exact h.pz)
  have hT := Across.packaged 3 i hi (F:=MvPolynomial.map σ Q) (a:=85) (b:=359)
    (by rw [mapped_width];exact h.qy) (by rw [mapped_width];exact h.qz)
  unfold physicalF offset
  apply Across.sub
  · have hh := hA.mul hT
    fin_cases i <;> first | contradiction | simpa using hh
  · have hh := hD.mul hB
    fin_cases i <;> first | contradiction | simpa using hh

theorem dimensions [Infinite k] (h : Setup P Q H) (σ : k →+* k)
    (c : Carrier (physicalF σ P Q) G L) (hne : physicalF σ P Q ≠ 0) :
    First.Sized 170 359 359 (pair L).1 ∧ First.Sized 170 359 359 (pair L).2 := by
  obtain ⟨a,b⟩ := c.bound (across h σ 1 (by decide)) hne
  obtain ⟨d,e⟩ := c.bound (across h σ 2 (by decide)) hne
  obtain ⟨f,g⟩ := c.bound (across h σ 3 (by decide)) hne
  exact ⟨⟨a,d,f⟩,⟨b,e,g⟩⟩

end
end
section
set_option backward.isDefEq.respectTransparency true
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
set_option maxHeartbeats 260000
set_option maxRecDepth 22000
def Landing (s : K) (r : R₁) (a : K) : Prop :=
  ∃ f g : K[X], g.eval s≠0 ∧ f.eval s = g.eval s * a ∧ ip f = ip g*r

variable {s x y : K} {l t : RatFunc K}
theorem Landing.poly (s : K) (f : K[X]) : Landing s (ip f) (f.eval s) :=
  ⟨f,1,by simp,by simp,by simp⟩

theorem Landing.const (s x : K) : Landing s (cc x) x := by
  simpa only [RatFunc.algebraMap_C,eval_C] using Landing.poly s (C x)

theorem Landing.nz (h : Landing s t x) (hx : x≠0) : t≠0 := by
  obtain ⟨f,g,hg,he,ht⟩ := h
  intro e
  rw [e,mul_zero] at ht
  have hz := (map_eq_zero_iff ip (RatFunc.algebraMap_injective K)).mp ht
  exact (mul_ne_zero hg hx) (by rw [←he,hz,eval_zero])

theorem Landing.frac {f g : K[X]} (hg : g.eval s≠0) (he : f.eval s=g.eval s*x) :
    Landing s (ip f/ip g) x := by
  have hn := (Landing.poly s g).nz hg
  exact ⟨f,g,hg,he,by field_simp⟩

theorem Landing.add (h : Landing s t x) (h' : Landing s l y) : Landing s (t+l) (x+y) := by
  obtain ⟨f,g,hg,he,ht⟩ := h
  obtain ⟨u,v,hv,he',hl⟩ := h'
  exact ⟨f*v+g*u,g*v,by rw [eval_mul];exact mul_ne_zero hg hv,by
    rw [eval_add,eval_mul,eval_mul,eval_mul,he,he'];ring,by
    rw [map_add,map_mul,map_mul,map_mul,ht,hl];ring⟩

theorem Landing.mul (h : Landing s t x) (h' : Landing s l y) : Landing s (t*l) (x*y) := by
  obtain ⟨f,g,hg,he,ht⟩ := h
  obtain ⟨u,v,hv,he',hl⟩ := h'
  exact ⟨f*u,g*v,by rw [eval_mul];exact mul_ne_zero hg hv,by
    rw [eval_mul,eval_mul,he,he'];ring,by rw [map_mul,map_mul,ht,hl];ring⟩

theorem Landing.same (h : Landing s t x) (h' : Landing s t y) : x=y := by
  obtain ⟨f,g,hg,he,ht⟩ := h
  obtain ⟨u,v,hv,he',hl⟩ := h'
  have hfg : f*v=g*u := (RatFunc.algebraMap_injective K) (by
    rw [map_mul,map_mul,ht,hl];ring)
  apply mul_left_cancel₀ (mul_ne_zero hg hv)
  have hh := congrArg (eval s) hfg
  rw [eval_mul,eval_mul,he,he'] at hh
  linear_combination hh

theorem Landing.val (h : Landing s t x) (A : K[X]) :
    Landing s ((A.map cc).eval t) (A.eval x) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add,eval_add,eval_add];exact hp.add hq
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
      eval_mul,eval_C,eval_pow,eval_X,eval_mul,eval_C,eval_pow,eval_X]
    apply (Landing.const s a).mul
    induction n with
    | zero => simp only [pow_zero];simpa using Landing.const s 1
    | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
set_option maxHeartbeats 1400000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial
variable {k K : Type} [Field k] [Field K]
local notation "Λ₀" => MvPolynomial (Fin 4) k
local notation "Λ₁" => MvPolynomial (Fin 3) k
/-- Leave the i-th coordinate free, and specialize all the other coordinates by m. -/
def row (m : Λ₀ →+* K) (i : Fin 4) : Λ₀ →+* Polynomial K :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (m.comp MvPolynomial.C))
    (fun j => if j=i then Polynomial.X else Polynomial.C (m (MvPolynomial.X j)))

private theorem sylvester_injective {S : Type} [CommRing S] [IsDomain S]
    {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module S V] [Module S W]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S V) (c : Module.Basis ι S W) (L : V →ₗ[S] W)
    (hk : ∀ x, L x = 0 → x = 0) :
    (L.toMatrix b c).det ≠ 0 := by
  intro h
  obtain ⟨v,hne,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let x := b.equivFun.symm v
  have he : b.equivFun x = v := b.equivFun.apply_symm_apply v
  have hx : L x = 0 := by
    apply c.equivFun.injective
    rw [map_zero]
    change (c.repr (L x) : ι → S) = 0
    rw [← LinearMap.toMatrix_mulVec_repr b]
    rw [← he] at hv
    exact hv
  exact hne (he.symm.trans ((congrArg b.equivFun (hk x hx)).trans (map_zero b.equivFun)))

/-- Injecting the coefficient ring into a field preserves the nonzero resultant. -/
private theorem coprime_in_field {S : Type} [CommRing S] [IsDomain S]
    [DecompositionMonoid (Polynomial S)] {P Q : Polynomial S}
    (ρ : S →+* K) (hρ : Function.Injective ρ) (hP : P ≠ 0) (hp : IsRelPrime P Q) :
    IsCoprime (P.map ρ) (Q.map ρ) := by
  have hr : P.resultant Q ≠ 0 := by
    unfold resultant
    rw [← toMatrix_sylvesterMap' P Q le_rfl le_rfl]
    apply sylvester_injective
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ h
    have he : P*y + Q*x = 0 := congrArg Subtype.val h
    have hd : P ∣ Q*x := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    have hz : x = 0 := eq_zero_of_dvd_of_degree_lt (hp.dvd_of_dvd_mul_left hd) (by
      rw [degree_eq_natDegree hP]
      exact mem_degreeLT.mp hx)
    rw [hz, mul_zero, add_zero] at he
    exact Prod.ext (Subtype.ext hz) (Subtype.ext ((mul_eq_zero.mp he).resolve_left hP))
  have hm : P.map ρ ≠ 0 :=
    fun h => hP (Polynomial.map_injective ρ hρ (h.trans (Polynomial.map_zero _).symm))
  by_contra bad
  have hz := resultant_eq_zero_iff.mpr ⟨Or.inl hm, bad⟩
  rw [natDegree_map_eq_of_injective hρ, natDegree_map_eq_of_injective hρ,
      resultant_map_map] at hz
  exact hr (hρ (hz.trans (map_zero ρ).symm))

private def separate (k : Type) [Field k] (i : Fin 4) :
    MvPolynomial (Fin 4) k ≃+* Polynomial (MvPolynomial (Fin 3) k) :=
  ((MvPolynomial.renameEquiv k (Equiv.swap i 0)).trans (MvPolynomial.finSuccEquiv k 3)).toRingEquiv

private def other (m : Λ₀ →+* K) (i : Fin 4) : Λ₁ →+* K :=
  m.comp ((separate k i).symm.toRingHom.comp Polynomial.C)

private theorem other_inj (m : Λ₀ →+* K) (hm : Function.Injective m) (i : Fin 4) :
    Function.Injective (other m i) :=
  hm.comp ((separate k i).symm.injective.comp Polynomial.C_injective)

private theorem row_eq (m : Λ₀ →+* K) (i : Fin 4) :
    row m i = (Polynomial.mapRingHom (other m i)).comp (separate k i).toRingHom := by
  have const (P : Λ₀) (c : Λ₁) (hc : separate k i P = Polynomial.C c) :
      Polynomial.C (m P) = (separate k i P).map (other m i) := by
    rw [hc, Polynomial.map_C]
    change Polynomial.C (m P) = Polynomial.C (m ((separate k i).symm (Polynomial.C c)))
    rw [← hc, RingEquiv.symm_apply_apply]
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [row, MvPolynomial.eval₂Hom_C]
    apply const _ (MvPolynomial.C x)
    simp [separate, MvPolynomial.finSuccEquiv_apply]
  · intro j
    rw [row, MvPolynomial.eval₂Hom_X']
    by_cases he : j = i
    · subst j
      change (if i=i then Polynomial.X else _) =
        (separate k i (MvPolynomial.X i)).map (other m i)
      simp [separate, MvPolynomial.finSuccEquiv_X_zero]
    · rw [ite_eq_right he]
      have hn : Equiv.swap i (0 : Fin 4) j ≠ 0 := by
        rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
        exact he
      obtain ⟨l,hl⟩ := Fin.exists_succ_eq_of_ne_zero (n:=3) hn
      apply const _ (MvPolynomial.X l)
      simp [separate, ← hl, MvPolynomial.finSuccEquiv_X_succ]

private theorem coeffs_rel {L : Polynomial Λ₀} (hL : Irreducible L)
    (hd : L.natDegree = 1) (i : Fin 4) :
    IsRelPrime (separate k i (L.coeff 1)) (separate k i (-(L.coeff 0))) := by
  intro d h₁ h₀
  have h₁' : (separate k i).symm d ∣ L.coeff 1 := by
    simpa only [RingEquiv.symm_apply_apply] using map_dvd (separate k i).symm h₁
  have h₀' : (separate k i).symm d ∣ L.coeff 0 := by
    apply dvd_neg.mp
    simpa only [RingEquiv.symm_apply_apply] using map_dvd (separate k i).symm h₀
  have hu : IsUnit ((separate k i).symm d) := by
    apply hL.isPrimitive (by omega)
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro n
    rcases n with _ | (_ | n)
    · exact h₀'
    · exact h₁'
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact dvd_zero _
  simpa only [RingEquiv.apply_symm_apply] using hu.map (separate k i)

theorem row_coprime {L : Polynomial Λ₀} (hL : Irreducible L) (hd : L.natDegree = 1)
    (m : Λ₀ →+* K) (hm : Function.Injective m) (i : Fin 4) :
    IsCoprime (row m i (L.coeff 1)) (row m i (-(L.coeff 0))) := by
  have hn : separate k i (L.coeff 1) ≠ 0 := by
    rw [map_ne_zero_iff _ (separate k i).injective, ← hd, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hL.ne_zero
  rw [row_eq]
  exact coprime_in_field _ (other_inj m hm i) hn (coeffs_rel hL hd i)

theorem row_relPrime {P Q : Λ₀} (hp : P ≠ 0) (hc : IsRelPrime P Q)
    (m : Λ₀ →+* K) (hm : Function.Injective m) (i : Fin 4) :
    IsCoprime (row m i P) (row m i Q) := by
  rw [row_eq]
  refine coprime_in_field _ (other_inj m hm i)
    ((map_ne_zero_iff _ (separate k i).injective).mpr hp) ?_
  intro d h₁ h₂
  change d ∣ separate k i P at h₁
  change d ∣ separate k i Q at h₂
  have hP : (separate k i).symm d ∣ P := by
    simpa only [RingEquiv.symm_apply_apply] using map_dvd (separate k i).symm h₁
  have hQ : (separate k i).symm d ∣ Q := by
    simpa only [RingEquiv.symm_apply_apply] using map_dvd (separate k i).symm h₂
  simpa only [RingEquiv.apply_symm_apply] using (hc hP hQ).map (separate k i)

theorem row_width_eq (m : Λ₀ →+* K) (hm : Function.Injective m) (i : Fin 4) (P : Λ₀) :
    (row m i P).natDegree = MvPolynomial.degreeOf i P := by
  rw [row_eq]
  change ((separate k i P).map (other m i)).natDegree = _
  rw [natDegree_map_eq_of_injective (other_inj m hm i)]
  change (MvPolynomial.finSuccEquiv k 3 (MvPolynomial.rename (Equiv.swap i 0) P)).natDegree = _
  rw [MvPolynomial.natDegree_finSuccEquiv]
  simpa only [Equiv.swap_apply_left] using
    MvPolynomial.degreeOf_rename_of_injective (p := P) (Equiv.swap i 0).injective i

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
