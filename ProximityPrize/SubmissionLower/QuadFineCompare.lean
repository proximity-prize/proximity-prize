import ProximityPrize.SubmissionLower.QuadFineSample
import ProximityPrize.SubmissionLower.QuadFinePack
import ProximityPrize.SubmissionLower.QuadFineClash
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
set_option maxRecDepth 16000
section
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

theorem Setup.many [Infinite k] [CharP k 2130706433]
    (h : Setup P Q H) {S : Form k} (hsensor : Shield S) (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k)
    (hg : Set.InjOn g ↑Λ) (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0) :
    ∃ Γ ⊆ Λ, Λ.card ≤ Γ.card+1800000000000000 ∧
      ∀ z∈Γ, ∃ c : Special P Q H σ z (g z), eval₂Hom ι ![Ξ,ιp (g z),c.v,ι z] S≠0 := by
  classical
  letI : Infinite F₀ := Infinite.of_injective ι (ι).injective
  obtain ⟨a,b,T,hT⟩ := h.protect hsensor
  let D (z : k) := ∀ v : k, Label.axis Ξ (ιp (g z)) (ι v) (ι z) T=0
  let A := Λ.filter D
  let B := Λ.filter (fun z => ¬ D z)
  have hA : A ⊆ Λ := Finset.filter_subset _ _
  letI : Fact (Nat.Prime 2130706433) :=
    ⟨(CharP.char_is_prime_or_zero k 2130706433).resolve_right (by decide)⟩
  have hff (z : k) (hz : z∈Λ) : (g z).map (frobenius k 2130706433)=g z := by
    ext i
    have h₁ := congrArg (fun P : Polynomial k => P.coeff i) (hfix z hz)
    simp only [coeff_map] at h₁
    rw [coeff_map]
    exact (congrArg (fun w : k => w^2130706433) h₁).symm.trans (hσ _)
  have hb := Label.bound (frobenius k 2130706433) A g (hg.mono (Finset.coe_subset.mpr hA))
    (fun z hz => hff z (hA hz)) (fun z _ => rfl)
    hT.1 hT.2.1 hT.2.2.1 (by decide) (fun z hz => (Finset.mem_filter.mp hz).2)
  have hs : MvPolynomial.map σ Q ≠ 0 := by
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr h.qne
  have hpz : degreeOf 3 (MvPolynomial.map σ P) ≤ 359 := by rw [mapped_width]; exact h.pz
  have hqz : degreeOf 3 (MvPolynomial.map σ Q) ≤ 359 := by rw [mapped_width]; exact h.qz
  let same (z : k) := Label.Same P Q (MvPolynomial.map σ P) (MvPolynomial.map σ Q) z (σ z)
  let C₁ := B.filter same
  let Γ := B.filter (fun z => ¬same z)
  have hd : ∀ z∈C₁, Label.Same P Q (MvPolynomial.map σ P) (MvPolynomial.map σ Q) z (σ z) :=
    fun z hz => (Finset.mem_filter.mp hz).2
  have hu := Label.distinct P Q _ _ σ hσ h.prep hs h.pz h.qz hpz hqz C₁ hd
  have hh : A.card+B.card=Λ.card := Finset.card_filter_add_card_filter_not ..
  have hh' : C₁.card+Γ.card=B.card := Finset.card_filter_add_card_filter_not ..
  refine ⟨Γ,(Finset.filter_subset _ _).trans (Finset.filter_subset _ _),by omega,?_⟩
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz₀,hz₃⟩ := Finset.mem_filter.mp hz₁
  obtain ⟨v,hv⟩ := not_forall.mp hz₃
  exact contest_sample (v:=v) h hT hv σ hσ ha (hfix z hz₀) (he z hz₀) (hn z hz₀) hz₂

end Fine
end
section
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


section Clear
variable {L : Type} [CommRing L]

theorem clear_jet {a V W P J E e p q : L} (hV : a*V=P) (hW : a^2*W=J) :
    a^2*(e^3*(2*E*W+(e*V^2+p*V+q))) =
      e^3*(2*E*J+e*P^2+p*P*a+q*a^2) := by
  rw [←hV,←hW]
  ring
end Clear

variable {ι₁ : k →+* K} {ξ y s x α : K}
theorem Ticket.balance (p : Ticket ι₁ ξ y s α P Q H) (hQ : degreeOf 2 Q=0) :
    C α*p.point.V=curve ι₁ ξ y 0 s P ∧
    (C α)^2*p.point.Y=(coef H (curve ι₁ ξ y 0 0)).e^3*curve ι₁ ξ y 0 s (echo H P Q) := by
  have hV : C α*p.point.V=curve ι₁ ξ y 0 s P := by
    simp only [Ticket.point,←mul_assoc,←map_mul,mul_inv_cancel₀ p.nq,map_one,one_mul]
  have hW : (C α)^2*p.point.W=curve ι₁ ξ y 0 s (pulse P Q) := by
    have hα : C α^2*C α⁻¹^3*C α=1 := by
      rw [mul_right_comm,←pow_succ,←mul_pow,←map_mul,mul_inv_cancel₀ p.nq,map_one,one_pow]
    simp only [Ticket.point,pulse_eq P hQ,map_mul,p.chart,←mul_assoc,hα,one_mul]
  refine ⟨hV,?_⟩
  simp only [Point.Y,coef,curve_part ι₁ ξ y 0 0 s,echo,map_add,map_mul,map_pow,map_ofNat,p.chart]
  exact clear_jet hV hW

section
variable {R S : Form k} {t β : K}
local notation "c₁" => (coef H (curve ι₁ ξ y 0 0))

theorem Ticket.align (p : Ticket ι₁ ξ y s α P Q H) (q : Ticket ι₁ ξ y t β R S H)
    (hQ : degreeOf 2 Q=0) (hS : degreeOf 2 S=0) :
    C (α*β) * (p.point.N-q.point.N)=(c₁).e^2*
      (curve ι₁ ξ y 0 s P*curve ι₁ ξ y 0 t S-curve ι₁ ξ y 0 t R*curve ι₁ ξ y 0 s Q) ∧
    C ((α*β)^2) * (p.point.Y+q.point.Y)=(c₁).e^3*
      (curve ι₁ ξ y 0 s (echo H P Q)*curve ι₁ ξ y 0 t S^2+
        curve ι₁ ξ y 0 t (echo H R S)*curve ι₁ ξ y 0 s Q^2) := by
  obtain ⟨hV,hY⟩ := p.balance hQ
  obtain ⟨hV',hY'⟩ := q.balance hS
  rw [p.chart,q.chart,map_pow,map_mul]
  constructor
  · rw [Point.N,Point.N,←hV,←hV']
    ring
  linear_combination (C β)^2*hY + (C α)^2*hY'

end
end Fine
end
section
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


structure RatioAt (F G : K[X]) (x : K) : Prop where
  offset : F≠0
  center : F.eval x=0
  divide : F∣(X-C x)*G
  unit : G.eval x≠0
  cap : G.natDegree≤6

theorem RatioAt.simple {F G : K[X]} {x : K} (h : RatioAt F G x) :
    F.derivative.eval x≠0 := by
  intro hn
  obtain ⟨T,he⟩ := h.divide
  have hu := congrArg (fun W : K[X] => W.derivative.eval x) he
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,eval_add,eval_sub,
    eval_mul,eval_X,eval_C,eval_zero,eval_one,h.center,hn,sub_self,zero_mul,add_zero,
    sub_zero,one_mul] at hu
  exact h.unit hu

theorem RatioAt.rescale {F G U V : K[X]} {x a b c d : K} (h : RatioAt F G x)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (hf : C a*F=C b*U) (hg : C c*G=C d*V) : RatioAt U V x := by
  have hF : U=C (b⁻¹*a)*F := by
    rw [map_mul,mul_assoc,hf,←mul_assoc,←map_mul,inv_mul_cancel₀ hb,map_one,one_mul]
  have hG : V=C (d⁻¹*c)*G := by
    rw [map_mul,mul_assoc,hg,←mul_assoc,←map_mul,inv_mul_cancel₀ hd,map_one,one_mul]
  rw [hF,hG]
  refine ⟨mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (inv_ne_zero hb) ha)) h.offset,
    by rw [eval_mul,h.center,mul_zero],?_,?_,(natDegree_C_mul_le ..).trans h.cap⟩
  · apply dvd_trans (b:=F)
    · refine ⟨C (b⁻¹*a)⁻¹,?_⟩
      rw [mul_right_comm,←map_mul,mul_inv_cancel₀ (mul_ne_zero (inv_ne_zero hb) ha),map_one,one_mul]
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right h.divide _
  · rw [eval_mul,eval_C]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hd) hc) h.unit

theorem Clash.ratioAt [CharP K 2130706433] {c : Coef K[X]} {r : Roots c}
    {p q : Point c} {τ : K →+* K} {d x : K} (f : Clash r p q τ d x)
    (hy : p.Y.eval x≠0) (hd : p.N-q.N ∣ (X-C x)*(p.Y+q.Y)) (hn : p.N-q.N≠0) :
    RatioAt (p.N-q.N) (p.Y+q.Y) x := by
  obtain ⟨ha,hb,hc⟩ := f.order
  have hA := f.degA
  have hB := f.degB
  have he : p.N.eval x=q.N.eval x := by
    rw [f.left.2.1,f.right.2.1]
    simp only [eval_add,f.meetA,f.meetB]
  have he' : p.Y.eval x=q.Y.eval x := by
    rw [f.left.2.2,f.right.2.2]
    simp only [eval_mul,eval_sub,f.meetA,f.meetB,he]
  refine ⟨hn,by rw [eval_sub,he,sub_self],hd,?_,?_⟩
  · have h2 : (2:K) ≠ 0 := by simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp (by decide))
    rw [eval_add,←he',←two_mul]
    exact mul_ne_zero h2 hy
  · have hY (n a b : K[X]) (hn : n=r.D+a+b) (ha : a.natDegree ≤ 3)
        (hb : b.natDegree ≤ 3) : ((n-r.w)*(a-b)).natDegree ≤ 6 := by
      rw [hn]
      apply (natDegree_mul_le ..).trans
      exact Nat.add_le_add ((natDegree_sub_le ..).trans (max_le
        ((natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
          (max_le (r.dw.trans (by decide : 2≤3)) ha)) hb)) (r.ww.trans (by decide))))
          ((natDegree_sub_le ..).trans (max_le ha hb))
    rw [f.left.2.2,f.right.2.2]
    exact (natDegree_add_le ..).trans (max_le
      (hY _ _ _ f.left.2.1 (by omega) (by omega)) (hY _ _ _ f.right.2.1 (by omega) (by omega)))
end Fine
end
end Aster71.Plane.QuadTaylor.Singular
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
open Polynomial
private theorem edge_curve {S : Type} [CommRing S]
    {N Y A B D w p q J x u : S} (hxu : x*u=1)
    (hN : N=D+A*x+B*u) (hY : Y=(N-w)*(A*x-B*u))
    (he : Y=J+N^2+p*N+q) :
    J*x^2 + ((D+w+p)*A)*x^3 + (D^2+2*A*B+p*D+q)*x^2 +
      ((3*D-w+p)*B)*x + 2*B^2=0 := by
  have hn : N*x=D*x+A*x^2+B := by linear_combination x*hN + B*hxu
  have hy : Y*x^2 = (N*x-w*x)*(A*x^2-B) := by
    linear_combination x^2*hY - (N-w)*x*B*hxu
  rw [he] at hy
  have he' : J*x^2 + (N*x)^2+p*x*(N*x)+q*x^2 =
      (N*x-w*x)*(A*x^2-B) := by linear_combination hy
  rw [hn] at he'
  linear_combination he'

variable {K : Type} [Field K]
local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)

private theorem constant_zero {a b c d : K} {z : L}
    (ht : ¬ IsAlgebraic K z) (h : cc a*z^3+cc b*z^2+cc c*z+cc d=0) : d=0 := by
  let f : K[X] := C a*X^3+C b*X^2+C c*X+C d
  have he : (aeval z) f=0 := by
    simp only [f,map_add,map_mul,map_pow,aeval_X,aeval_C]
    rw [RatFunc.algebraMap_eq_C];exact h
  have h₀ : f=0 := by_contra fun hn => ht ⟨f,hn,he⟩
  simpa [f] using congrArg (eval 0) h₀

private theorem compare {E e p q A B D w : K[X]} {z : L} {N Y V W : L[X]}
    (ht : ¬ IsAlgebraic K z)
    (hN : N=D.map cc+A.map cc*C z+B.map cc*C z⁻¹)
    (hY : Y=(N-w.map cc)*(A.map cc*C z-B.map cc*C z⁻¹))
    (hv : N=e.map cc^2*V)
    (hw : Y=e.map cc^3*(2*E.map cc*W+(e.map cc*V^2+p.map cc*V+q.map cc))) :
    ∃ a b c : K[X], (2*e.map cc^3*E.map cc*W*C (z^2))+
      a.map cc*C (z^3)+b.map cc*C (z^2)+c.map cc*C z+(2*B^2).map cc=0 := by
  have hn : z≠0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hu : C z*C z⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ hn,map_one]
  have he : Y=2*e.map cc^3*E.map cc*W+N^2+(e*p).map cc*N+(e^3*q).map cc := by
    rw [hv,hw,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow]
    ring
  refine ⟨(D+w+e*p)*A,D^2+2*A*B+e*p*D+e^3*q,(3*D-w+e*p)*B,?_⟩
  have h := edge_curve hu hN hY he
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_ofNat,map_pow] at h ⊢
  exact h

theorem linear_factor [CharP K 2130706433] {E e p q A B D w : K[X]} {z : L} {N Y V W : L[X]}
    (ht : ¬ IsAlgebraic K z)
    (hN : N=D.map cc+A.map cc*C z+B.map cc*C z⁻¹)
    (hY : Y=(N-w.map cc)*(A.map cc*C z-B.map cc*C z⁻¹))
    (hv : N=e.map cc^2*V)
    (hw : Y=e.map cc^3*(2*E.map cc*W+(e.map cc*V^2+p.map cc*V+q.map cc)))
    (he : E.natDegree=1) : E ∣ B := by
  obtain ⟨a,b,c,h⟩ := compare ht hN hY hv hw
  obtain ⟨x,hx⟩ := exists_root_of_natDegree_eq_one he
  have h₀ := congrArg (eval (cc x)) h
  simp only [eval_add,eval_mul,eval_C,eval_zero,eval_map_apply,hx.eq_zero,map_zero,
    mul_zero,zero_mul,zero_add] at h₀
  have h₁ := constant_zero ht h₀
  have h₂ : (2:K) ≠ 0 := by simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp (by decide))
  rw [eval_pow,eval_ofNat] at h₁
  have hb : X-C x ∣ B := dvd_iff_isRoot.mpr (show B.eval x=0 from
    (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp ((mul_eq_zero.mp h₁).resolve_left h₂))
  obtain ⟨f,hf⟩ := dvd_iff_isRoot.mpr hx
  have hn : E≠0 := fun h => by rw [h,natDegree_zero] at he; contradiction
  have hf' : f ≠ 0 := right_ne_zero_of_mul (hf ▸ hn)
  have hd := congrArg natDegree hf
  rw [natDegree_mul (X_sub_C_ne_zero _) hf',natDegree_X_sub_C,he] at hd
  rw [hf,eq_C_of_natDegree_eq_zero (show f.natDegree=0 by omega)]
  have hu : f.coeff 0 ≠ 0 := C_ne_zero.mp ((eq_C_of_natDegree_eq_zero (by omega : f.natDegree=0)) ▸ hf')
  obtain ⟨g,hg⟩ := hb
  refine ⟨C (f.coeff 0)⁻¹*g,?_⟩
  rw [hg,mul_assoc,←mul_assoc (C (f.coeff 0)),←map_mul,mul_inv_cancel₀ hu,map_one,one_mul]

theorem narrow_factor [CharP K 2130706433] {E e p q A B D w : K[X]} {z : L} {N Y V W : L[X]}
    (ht : ¬ IsAlgebraic K z)
    (hN : N=D.map cc+A.map cc*C z+B.map cc*C z⁻¹)
    (hY : Y=(N-w.map cc)*(A.map cc*C z-B.map cc*C z⁻¹))
    (hv : N=e.map cc^2*V)
    (hw : Y=e.map cc^3*(2*E.map cc*W+(e.map cc*V^2+p.map cc*V+q.map cc)))
    (he : E.natDegree=0) (he' : e.natDegree=0) (hw' : W.natDegree≤3) : B.natDegree≤1 := by
  obtain ⟨a,b,c,h⟩ := compare ht hN hY hv hw
  by_contra! hb
  have h₂ : (2:K) ≠ 0 := by simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp (by decide))
  have hn : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; omega
  have hne : (2:K[X])≠0 := by simpa only [map_ofNat] using C_ne_zero.mpr h₂
  have hd : (2*B^2).natDegree=2*B.natDegree := by
    rw [natDegree_mul hne (pow_ne_zero _ hn),natDegree_pow]
    simp
  have hm : (2*e.map cc^3*E.map cc*W).natDegree < (2*B^2).natDegree := by
    apply lt_of_le_of_lt (natDegree_mul_le ..)
    apply lt_of_le_of_lt (Nat.add_le_add_right (natDegree_mul_le ..) _)
    apply lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (natDegree_mul_le ..) _) _)
    rw [natDegree_pow,natDegree_map,natDegree_map,he,he',hd]
    simp;omega
  have h₀ := congrArg (fun f : L[X] => f.coeff (2*B^2).natDegree) h
  simp only [coeff_add,coeff_mul_C,coeff_map,coeff_zero,coeff_eq_zero_of_natDegree_lt hm,
    zero_mul,zero_add] at h₀
  have h₁ := constant_zero ht h₀
  rw [coeff_natDegree] at h₁
  exact leadingCoeff_ne_zero.mpr (mul_ne_zero hne (pow_ne_zero _ hn)) h₁

end Aster71.Plane.QuadTaylor.Singular.Fine
end
