import ProximityPrize.SubmissionLower.QuadTensorTin
import ProximityPrize.SubmissionLower.QuadChannelPure
import ProximityPrize.SubmissionLower.QuadShoreArcJet
import ProximityPrize.SubmissionLower.QuadFreezeExact
import ProximityPrize.SubmissionLower.QuadLoomSmallCenter
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadLoomImage
import ProximityPrize.SubmissionLower.QuadPadExtend
import ProximityPrize.SubmissionLower.QuadLoomFluxMatch
import ProximityPrize.SubmissionLower.QuadLoomFluxRate
import ProximityPrize.SubmissionLower.QuadLensFirm
import ProximityPrize.SubmissionLower.QuadLoomFluxWakeWr
import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadFocusProportional
import ProximityPrize.SubmissionLower.QuadRecastSource
import Mathlib.Algebra.TrivSqZeroExt.Basic
import ProximityPrize.SubmissionLower.QuadTensorRock
import ProximityPrize.SubmissionLower.ContactOrders
import ProximityPrize.SubmissionLower.QuadLoomFluxWakeRefocus
import ProximityPrize.SubmissionLower.QuadLoomFluxScale51
import ProximityPrize.SubmissionLower.QuadLoomFluxScale62W
import ProximityPrize.SubmissionLower.QuadTensorWovenSix
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
def fourAngle {L : Type} [Field L] (P D : L[X][X]) : Prop := (gcd P D).natDegree = 4

theorem Firm.no_angle_weft (h : Firm Γ g S T I site value A B)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=e) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R : (Frozen k)[X][X]} (hs : fixedPlane k P₀=Q*R)
    (h₀ : Q∣angular k A B e) (h₁ : IsRelPrime R (angular k A B e))
    (hj : (e+1=7 ∧ Q.natDegree=4) ∨ (e+1=6 ∧ 3≤Q.natDegree ∧
      Q.natDegree≤4 ∧ ¬Irreducible Q)) : False := by
  have hfq : Q.IsPrimitive := fun g hg => hf _ (hg.trans
    (show Q∣fixedPlane k P₀ by rw [hs];exact dvd_mul_right Q R))
  obtain ⟨o,W,L,he,hq,hs',hw,hi⟩ := Tensor.Weft.select_order hfq hj
  have hD : o.d=max (degreeOf 1 A) (degreeOf 1 B+1) := he.trans hd
  have hu : e≤6 := by omega
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=e+1 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd (by omega) (by omega) hb hv hf
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨β,H,hpure,_⟩ := h.channel hd (by omega) hu hp hB hU'
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hD h.sites
    (fun i _ => (hμ i).1)).2
  have ha : (polar k A).natDegree≤o.d := by rw [polar_natDegree];omega
  let p : Tensor.Weft → ℕ
    | .wide => 532
    | .light => 211
    | .double => 170
    | .pin => 376
    | .pair => 411
    | .thin => 110
  let n : Tensor.Weft → ℕ
    | .wide => 127
    | .light => 113
    | .double => 72
    | .pin => 520
    | .pair => 316
    | .thin => 77
  let X₀ := mesh I site (p o) * mesh I site (n o)
  have hx : X₀≠0 := mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  obtain ⟨q,hqn,hq',h₂,h₃,h₄,h₅,h₆⟩ :=
    Tensor.Weft.collect 132162 o he.symm hp hs hq hs' hw hi h₀ ha
      h.num.2.1 h.den.2.1 hB h₁ (polar_prime h.reduced) hk hx hU'
      (resultant_altitude h.live hD 132162).2 (polar_weights A B 132162).1 (polar_weights A B 132162).2 h.sites
      (h.size.trans Dp) hcap (fun i _ => (hμ i).1)
  have hh := Gulf.grant hqn (by omega : e≠0) hp hB ha hq' h₂ h₃ h₄ h₅
  obtain rfl : e=o.d-1 := by omega
  cases o
  · exact endWoolWide h hD hμ hpure (hh 10334 132162) h₆
  · exact endWoolLight h hD hμ hpure (hh 10399 132162) h₆
  · exact endWoolDouble h hD hμ hpure (hh 10469 132162) h₆
  · exact endWoolPin h hD hμ hpure (hh 11855 132162) h₆
  · exact endWoolPair h hD hμ hpure (hh 11968 132162) h₆
  · exact endWoolThin h hD hμ hpure (hh 12232 132162) h₆

theorem Firm.no_angle_four_seven (h : Firm Γ g S T I site value A B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=6) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : fourAngle (fixedPlane k P₀) (angular k A B 6)) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=7 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd Dp Dp hb hv hf
  obtain ⟨Q,R,hs,hq,h₀,h₁⟩ := Tensor.split_quantity hk hn
  exact h.no_angle_weft (e:=6) hd hp hf hB hs h₀ h₁ (Or.inl ⟨rfl,hq⟩)

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Generic.Budget
open scoped Classical
variable {k : Type} [Field k] {F G : Wide k} {ι α : Type}
    {I : Finset α} {Γ : Finset ι} {site value : α → k}
    {g : ι → Polynomial k} {ψ : ι → Wide k →ₐ[k] k}
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000
def panel_half (W:Filtered k (Wide k)) : Filtered k (Wide k) where
  W n:=W.W (n/2)
  finite n:=W.finite _
  mono:=fun _ _ h=>W.mono (Nat.div_le_div_right h)
  one:=W.one
  mul:=by
    intro n m f g hf hg
    exact W.mono (by omega:n/2+m/2≤(n+m)/2) (W.mul hf hg)
  all:=by
    intro f
    obtain ⟨n,u,hu,hn⟩:=W.all f
    exact ⟨2*n,u,hu,by rw [Nat.mul_div_cancel_left _ (by decide:0<2)];exact hn⟩

theorem panel_cover {W:Filtered k (Wide k)} (h:Covers W Γ ψ g) :
    Covers (fast (panel_half W)) Γ ψ g := by
  intro n hn
  obtain ⟨D,P,hm,hp,hf⟩:=h n hn
  refine ⟨D,P,?_,?_,hf⟩
  · change D∈W.W (2*(n+1)/2)
    rw [Nat.mul_div_cancel_left _ (by decide:0<2)]
    exact hm
  intro j hj
  change P j∈W.W (2*(n+1)/2)
  rw [Nat.mul_div_cancel_left _ (by decide:0<2)]
  exact hp j hj

theorem panel_lower {W:Filtered k (Wide k)} {P:Ideal (Wide k)}
    (h:Lower (panel_half W) P Γ 2 (2*(2*194310)^2)) :
    Lower W P Γ 2 (2*194310^2) := by
  obtain ⟨c,hc⟩:=h
  refine ⟨c,fun n=>?_⟩
  have hx:=le_trans (hc (2*n)) (Nat.mul_le_mul_left _ ((panel_half W).width_mono P
    (show 2*n+c≤2*(n+c) by omega)))
  have he:(panel_half W).width P (2*(n+c))=W.width P (n+c):=by
    change W.width P (2*(n+c)/2)=_
    rw [Nat.mul_div_cancel_left _ (by decide:0<2)]
  rw [he] at hx
  linarith only [hx]

private theorem panel_limit {A B c : ℕ} (h : ∀n, A*n^2 ≤ B*(n+c)^2) : A≤B := by
  apply cube_limit (c:=c)
  intro n
  rw [show 3=2+1 from rfl,pow_succ n 2,pow_succ (n+c) 2]
  rw [←mul_assoc,←mul_assoc B]
  exact Nat.mul_le_mul (h n) (Nat.le_add_right ..)

private theorem panel_width (a : Rect) (ha : ∀ i, 0<a i) (r t : Rect)
    (hf : F≠0) (hg : G≠0) (hr : IsRelPrime F G) (hF : sizes F ≤ r) (hG : sizes G ≤ t)
    (C : ℕ) (hl : Lower (levels k a ha) (Ideal.span {F,G}) Γ 2 C) :
    Γ.card≤C*mix a r t := by
  obtain ⟨c,hc⟩ := hl
  let b := univ.sup (sizes F + sizes G)
  apply panel_limit (c:=b+c+1)
  intro n
  let m := n+b+c
  let v : Rect := fun i => a i * m
  let w : Rect := fun i => a i * (m+1)
  have hv : sizes F + sizes G ≤ v := by
    intro i
    apply le_trans (le_sup (mem_univ i) : (sizes F + sizes G) i ≤ b)
    exact le_trans (by unfold m;omega : b ≤ m) (Nat.le_mul_of_pos_left _ (ha i))
  have hw (i : Fin 4) : v i+1 ≤ w i := by
    unfold v w
    rw [mul_add (a i) m 1,mul_one]
    exact Nat.add_le_add_left (ha i) _
  have hwidth : (levels k a ha).width (Ideal.span {F,G}) m ≤ mix w (sizes F) (sizes G) := by
    have h := width_box hv hr hf hg (levels k a ha) m rfl
    have hh := mix_bound _ _ _ _ hv hw
    omega
  calc
    Γ.card * n ^ 2 ≤ Γ.card * (n+b) ^ 2 := by gcongr; omega
    _ ≤ C * (levels k a ha).width (Ideal.span {F,G}) m := hc (n+b)
    _ ≤ C * mix w r t := Nat.mul_le_mul_left _ (hwidth.trans (mix_mono hF hG))
    _ = C * mix a r t * (m+1)^2 := by unfold w mix;ring
    _ = _ := by rw [show m+1=n+(b+c+1) by unfold m;omega]

theorem panel_project (a : Rect) (ha : ∀ i, 0<a i) (r t : Rect)
    (hf : F≠0) (hg : G≠0) (hr : IsRelPrime F G) (hF : sizes F ≤ r) (hG : sizes G ≤ t)
    (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (ho : ∀ z∈Γ, ∀ w∈Γ, z ≠ w →
      (I.filter fun i => (g z).eval (site i)=value i ∧ (g w).eval (site i)=value i).card ≤132162)
    (hs : Set.InjOn site ↑I) (hz : ∀i∈I, site i ≠ 0)
    (hd : ∀ z∈Γ,(g z).natDegree≤132162) (hi : Set.InjOn g ↑Γ)
    (hp : Covers (levels k a ha) Γ ψ g)
    (he : ∀ z∈Γ, ψ z F=0) (he' : ∀ z∈Γ, ψ z G=0) :
    Γ.card≤2*194310^2*mix a r t := by
  have hh:=panel_cover hp
  exact panel_width a ha r t hf hg hr hF hG _
    (panel_lower (pair hN hA ho (hh.inj hd hi) (hh.tests hd I site value hs hz)
      (fun i => (levels k a ha).mono (by decide : 2≤194310/2) (levels_var _ _ i)) F G he he'))

end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
section
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Finset Arc QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι α:Type} [Field k] {A B R F G:Four k} {d n j:ℕ} {g:Polynomial k} {s t ξ:k}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
namespace Panel

def loadD (A B R:Four k) : Four k := pderiv 0 (B*R)+2*A*pderiv 1 R

def rows (A B R:Four k) : ℕ→Four k
  | 0=>«X» 1
  | j+1=>B*R*pderiv 0 (rows A B R j)+A*R*pderiv 1 (rows A B R j)-
      (j:Four k)*loadD A B R*rows A B R j

def Aligned (B R:Four k) := ∃U:Four k,B=U*R ∧ degreeOf 1 U=0 ∧ degreeOf 2 R=0 ∧ degreeOf 3 R=0

theorem aligned_y (hb:Aligned B R) :
    pderiv 1 (B*R)=2*B*pderiv 1 R := by
  obtain ⟨U,rfl,hu,_,_⟩:=hb
  have hh:pderiv 1 U=0:=pderiv_eq_zero_of_notMem_vars
    (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h hu)
  rw [pderiv_mul,pderiv_mul,hh]
  ring

theorem loadD_eq (hb:Aligned B R)
    (he:applyTo g s t A=applyTo g s t B*g.derivative) :
    applyTo g s t (loadD A B R)=(applyTo g s t (B*R)).derivative := by
  rw [Vanish.chain,aligned_y hb,loadD]
  simp only [map_add,map_mul,map_ofNat,he]
  ring

theorem derivative_power (b f:Polynomial k) (n:ℕ) :
    b*(b^n*f).derivative-(n:Polynomial k)*b.derivative*(b^n*f)=b^(n+1)*f.derivative := by
  rw [Polynomial.derivative_mul,Polynomial.derivative_pow]
  cases n with
  | zero=>simp
  | succ n=>
    simp only [Nat.succ_sub_one,pow_succ,Polynomial.C_eq_natCast,Nat.cast_succ,map_add,map_one]
    ring

theorem rows_eq (hb:Aligned B R) (he:applyTo g s t A=applyTo g s t B*g.derivative) (j:ℕ) :
    applyTo g s t (rows A B R j)=applyTo g s t (B*R)^j*(Polynomial.derivative^[j] g) := by
  induction j with
  | zero=>simp [rows,applyTo]
  | succ j ih =>
    have he₀ (P:Four k) :
        applyTo g s t (B*R*pderiv 0 P + A*R*pderiv 1 P)=
          applyTo g s t (B*R)*(applyTo g s t P).derivative := by
      rw [Vanish.chain]
      simp only [map_add,map_mul,he]
      ring
    rw [rows,map_sub,he₀,map_mul _ ((j:Four k)*loadD A B R),map_mul _ (j:Four k),map_natCast,loadD_eq hb he,ih,
      Function.iterate_succ_apply']
    exact derivative_power _ _ _

end Panel
end
section
namespace Panel

theorem panel_bound {i:Fin 4} {c:ℕ}
    (ha:degreeOf i A+degreeOf i R≤c) (hb:degreeOf i B+degreeOf i R≤c) :
    degreeOf i (loadD A B R)≤c := by
  have ht : (2:Four k)=C (2:k) := (map_ofNat (C:k→+*Four k) 2).symm
  rw [loadD,ht]
  apply (degreeOf_add_le ..).trans
  apply max_le
  · exact (Vanish.grad ..).trans ((degreeOf_mul_le ..).trans hb)
  exact (degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_C_mul_le ..) (Vanish.grad ..)).trans ha)

theorem rows_bound {i:Fin 4} {c:ℕ}
    (ha:degreeOf i A+degreeOf i R≤c) (hb:degreeOf i B+degreeOf i R≤c) (j:ℕ) :
    degreeOf i (rows A B R j)≤degreeOf i («X» 1:Four k)+c*j := by
  induction j with
  | zero=>simp [rows]
  | succ j ih=>
    rw [rows,←C_eq_natCast]
    apply (degreeOf_sub_le ..).trans
    rw [Nat.mul_succ,show degreeOf i («X» 1:Four k)+(c*j+c)=c+(degreeOf i («X» 1:Four k)+c*j) by omega]
    apply max_le
    · apply (degreeOf_add_le ..).trans
      apply max_le
      · exact (degreeOf_mul_le ..).trans
          (Nat.add_le_add ((degreeOf_mul_le ..).trans hb) ((Vanish.grad ..).trans ih))
      exact (degreeOf_mul_le ..).trans
        (Nat.add_le_add ((degreeOf_mul_le ..).trans ha) ((Vanish.grad ..).trans ih))
    exact (degreeOf_mul_le ..).trans
      (Nat.add_le_add ((degreeOf_C_mul_le ..).trans (panel_bound ha hb)) ih)

structure Ready (d:ℕ) (A B R:Four k) : Prop where
  num:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A
  den:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B
  a:degreeOf 1 A≤d
  b:degreeOf 1 B+1≤d
  r:degreeOf 1 R≤d
  along:Aligned B R

theorem Ready.den_box (h:Ready d A B R) (ξ:k) : Box (2*d) 1 (sectionAt ξ (B*R)) := by
  obtain ⟨_,_,_,hs,ht⟩:=h.along
  refine ⟨(section_degree ..).trans ((degreeOf_mul_le ..).trans ?_),
    (section_degree ..).trans ((degreeOf_mul_le ..).trans ?_),
    (section_degree ..).trans ((degreeOf_mul_le ..).trans ?_)⟩
  · change degreeOf 2 B+degreeOf 2 R≤1;rw [hs,add_zero];exact h.den.1
  · change degreeOf 3 B+degreeOf 3 R≤1;rw [ht,add_zero];exact h.den.2
  change degreeOf 1 B+degreeOf 1 R≤2*d*1
  have:=h.b;have:=h.r;omega

theorem Ready.row_box (h:Ready d A B R) (ξ:k) (j:ℕ) :
    degreeOf 0 (sectionAt ξ (rows A B R j))≤j ∧ degreeOf 1 (sectionAt ξ (rows A B R j))≤j ∧
    degreeOf 2 (sectionAt ξ (rows A B R j))≤1+2*d*j := by
  obtain ⟨_,_,_,hs,ht⟩:=h.along
  have h0:=rows_bound (R:=R) (i:=2) (c:=1) (A:=A) (B:=B) (by rw [hs,add_zero];exact h.num.1)
    (by rw [hs,add_zero];exact h.den.1) j
  have h1:=rows_bound (R:=R) (i:=3) (c:=1) (A:=A) (B:=B) (by rw [ht,add_zero];exact h.num.2)
    (by rw [ht,add_zero];exact h.den.2) j
  have h2:=rows_bound (R:=R) (i:=1) (c:=2*d) (A:=A) (B:=B) (by have:=h.a;have:=h.r;omega)
    (by have:=h.b;have:=h.r;omega) j
  simp [degreeOf_X] at h0 h1 h2
  exact ⟨(section_degree ..).trans h0,(section_degree ..).trans h1,(section_degree ..).trans h2⟩

end Panel
end
section
namespace Panel

open Polynomial (taylor derivative)
theorem derivative_at (p:Polynomial k) (ξ:k) (j:ℕ) :
    (derivative^[j] p).eval ξ=(j.factorial:k)*(taylor ξ p).coeff j := by
  have hh : taylor ξ (derivative^[j] p)=derivative^[j] (taylor ξ p) := by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        Polynomial.taylor_derivative,ih]
  rw [←Polynomial.taylor_coeff_zero,hh,Polynomial.coeff_iterate_derivative,zero_add,
    Nat.descFactorial_self,nsmul_eq_mul]

theorem power {F:Tri k} (hf:Box d 1 F) (j:ℕ) : Box d j (F^j) := by
  induction j with
  | zero=>simp [Box]
  | succ j ih=>rw [pow_succ];exact ih.mul hf

theorem Ready.packet [CharP k 2130706433] {Γ:Finset ι} {g:ι→Polynomial k} {S T:ι→k}
    (h:Ready d A B R) (ξ:k)
    (he:∀z∈Γ,applyTo (g z) (S z) (T z) A=applyTo (g z) (S z) (T z) B*(g z).derivative)
    (hr:∀z∈Γ,(applyTo (g z) (S z) (T z) B).eval ξ≠0) (n:ℕ) (hn:n≤132162) :
    ∃ D:Tri k,∃ P:ℕ→Tri k,Box (2*d) (n+1) D ∧ (∀j≤n,Box (2*d) (n+1) (P j)) ∧
    ∀ z∈Γ,eval ![S z,T z,(g z).eval ξ] D≠0 ∧ ∀j≤n,
      eval ![S z,T z,(g z).eval ξ] (P j)=eval ![S z,T z,(g z).eval ξ] D*(taylor ξ (g z)).coeff j := by
  let W:=sectionAt ξ (B*R)
  refine ⟨W^n,fun j=>C (j.factorial:k)⁻¹*(W^(n-j)*sectionAt ξ (rows A B R j)),
    (power (h.den_box ξ) n).up (by omega),?_,?_⟩
  · intro j hj
    have ht:Box (2*d) (j+1) (sectionAt ξ (rows A B R j)):=by
      obtain ⟨hx,hy,hz⟩:=h.row_box ξ j
      exact ⟨by omega,by omega,hz.trans (by rw [Nat.mul_succ];have:=h.b;omega)⟩
    exact (((power (h.den_box ξ) (n-j)).mul ht).up (by omega)).scale _
  intro z hz
  have hw : eval ![S z,T z,(g z).eval ξ] W ≠0 := by
    obtain ⟨U,hB,_⟩:=h.along
    have hh:=hr z hz
    rw [hB,map_mul,Polynomial.eval_mul] at hh
    rw [show W=sectionAt ξ (B*R) from rfl,section_eval,map_mul,Polynomial.eval_mul]
    exact mul_ne_zero (hr z hz) (right_ne_zero_of_mul hh)
  refine ⟨by rw [map_pow];exact pow_ne_zero _ hw,?_⟩
  intro j hj
  have hp: (j.factorial:k)≠0:=by
    induction j with
    | zero=>simp
    | succ j ih=>
      rw [Nat.factorial_succ,Nat.cast_mul]
      apply mul_ne_zero _ (ih (by omega))
      rw [Ne,CharP.cast_eq_zero_iff k 2130706433]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  simp only [W,map_mul,map_pow,eval_C,section_eval,rows_eq h.along (he z hz),
    Polynomial.eval_mul,Polynomial.eval_pow,derivative_at]
  let b:=(applyTo (g z) (S z) (T z) B).eval ξ*(applyTo (g z) (S z) (T z) R).eval ξ
  have hb:b^(n-j)*b^j=b^n := by rw [←pow_add,Nat.sub_add_cancel hj]
  change _⁻¹*(b^(n-j)*(b^j*((j.factorial:k)*_)))=b^n*_
  rw [←mul_assoc (b^(n-j)),hb]
  field_simp

end Panel
end
end
section
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι : Type} [Field k] {α : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem panel_price {Γ : Finset ι} {δ : ι → Polynomial k}
    {I : Finset α} {site value : α → k}
    (h : Chart Γ δ I site value) (S T v : ι → k) (w q u : ℕ) (hw : 1≤w)
    (J : Tri k) (hJ : J≠0) (h₀ : degreeOf 0 J≤q) (h₁ : degreeOf 1 J≤q) (h₂ : degreeOf 2 J≤u)
    (hz : ∀ z∈Γ, eval ![S z,T z,v z] J = 0)
    (hp : ∀ n≤132162, ∃ D : Tri k, ∃ P : ℕ → Tri k,
      Box w (n+1) D ∧ (∀ j≤n, Box w (n+1) (P j)) ∧
      ∀ z∈Γ, eval ![S z,T z,v z] D ≠ 0 ∧ ∀ j≤n,
        eval ![S z,T z,v z] (P j) = eval ![S z,T z,v z] D * (δ z).coeff j) :
    Γ.card ≤ 2*194310^2*(u+2*w*q) := by
  let a : Rect := ![1,1,w,1]
  have ha : ∀i,0<a i := by intro i; fin_cases i <;>simp [a] <;>omega
  let ψ : ι → Wide k →ₐ[k] k := fun z =>
    { toRingHom := eval ![S z,T z,v z,0], commutes' := fun r => eval_C _ }
  have hh : Budget.Covers (levels k a ha) Γ ψ δ := by
    intro n hn
    obtain ⟨D,P,hD,hP,he⟩ := hp n hn
    refine ⟨ontoFourth D, fun j => ontoFourth (P j), fourth_room hD,
      fun j hj => fourth_room (hP j hj), fun z h₀ => ?_⟩
    have ev (F : Tri k) : ψ z (ontoFourth F)=eval ![S z,T z,v z] F := fourth_eval ..
    simp only [ev]
    exact he z h₀
  have hj : ontoFourth J≠0 := (map_ne_zero_iff _ (rename_injective _ (Fin.castSucc_injective 3))).mpr hJ
  have hf : sizes («X» 3 : Wide k) ≤ ![0,0,0,1] := by
    intro i; fin_cases i <;>simp [sizes,degreeOf_X]
  have he (z) (_ : z ∈ Γ) : ψ z («X» 3)=0 := eval_X ..
  have he' (z) (hz' : z∈Γ) : ψ z (ontoFourth J)=0 := (fourth_eval ..).trans (hz z hz')
  exact (Arc.panel_project a ha _ _ (X_ne_zero _) hj (fourth_rel hJ) hf (fourth_size q u h₀ h₁ h₂)
    h.hN h.hA h.overlap h.hs h.hz h.hd h.hi hh he he').trans (le_of_eq (by simp [a,mix];ring))

end
section
open MvPolynomial Finset
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow (drift drift_degree)
open scoped Classical
variable {k ι : Type} [Field k] [Infinite k] [CharP k 2130706433] {α : Type}
    {Γ : Finset ι} {g : ι → Polynomial k} {I : Finset α} {site value : α → k}
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
theorem panel_transfer (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (S T : ι → k) (A B : Four k) (W : ℕ) (hw : 1≤W) {R:Four k} (h:Panel.Ready W A B R) (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hyA : degreeOf 1 A ≤ W) (hyB : degreeOf 1 B ≤ W)
    (he : ∀ z∈Γ,applyTo (g z) (S z) (T z) A = applyTo (g z) (S z) (T z) B * (g z).derivative)
    (hreg : ∀ z∈Γ,applyTo (g z) (S z) (T z) B ≠ 0)
    (q u : ℕ) (J : Four k) (hJ : J≠0)
    (hyJ : degreeOf 1 J ≤ u) (hsJ : degreeOf 2 J ≤ q) (htJ : degreeOf 3 J ≤ q)
    (hz : ∀ z∈Γ,applyTo (g z) (S z) (T z) J = 0) :
    Γ.card ≤ (2*194310)^2*(u+2*W*q) := by
  obtain ⟨ξ,hξ,hr,hj⟩ := good_point I site hreg hJ
  refine le_trans (panel_price (shift_chart hN hA hs hi hd hξ) S T _ (2*W) q u (by omega) (sectionAt ξ J) hj
    ((section_degree ξ J 0).trans hsJ) ((section_degree ξ J 1).trans htJ)
    ((section_degree ξ J 2).trans hyJ) (shift_section_zero ξ hz) ?_) ?_
  · intro n hn
    obtain ⟨D,P,h₁,h₂,hh⟩:=h.packet ξ he hr n hn
    refine ⟨D,P,h₁,h₂,?_⟩
    simp only [Polynomial.taylor_coeff_zero]
    exact hh
  nlinarith only [Nat.zero_le u]

end
end Aster71.Plane.Cubic.Grid.Generic
end
noncomputable section
namespace Aster71.Plane.Cramer
open MvPolynomial Finset QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι : Type} [Field k] [Infinite k] [CharP k 2130706433] {α : Type}
    {Γ : Finset ι} {g : ι → Polynomial k} {I : Finset α} {site value : α → k}
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
theorem panel_force (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (S T : ι → k) (A B : Four k) (W : ℕ) (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hyA : degreeOf 1 A ≤ W) (hyB : degreeOf 1 B + 1 ≤ W)
    (he : ∀ z∈Γ,applyTo (g z) (S z) (T z) A = applyTo (g z) (S z) (T z) B * (g z).derivative)
    (hreg : ∀ z∈Γ,applyTo (g z) (S z) (T z) B ≠ 0)
    (hB : B≠0) (hcop : IsRelPrime A B)
    {R:Four k} (h:Cubic.Grid.Generic.Panel.Ready W A B R)
    (D b L : ℕ)
    (hlarge : (2*194310)^2*(D+b*W+2*W*(L+b)) < Γ.card)
    (G : Aster71.Plane.Cramer.Poly k)
    (hG : ∀ u∈G.support,u 0+u 1≤D ∧ u 1≤b ∧ u 2≤L ∧ u 3≤L)
    (hv : ∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] G=0) :
    law A B ∣ G := by
  by_contra hn
  have h₁ (u) (hu : u∈G.support) := (hG u hu).2.1
  have hJ := collapse_ne hB hcop h₁ hn
  obtain ⟨hy,hs',ht⟩ := collapse_size ha hb hyA (by omega) hG
  apply hlarge.not_ge
  exact Cubic.Grid.Generic.panel_transfer hN hA hs hi hd S T A B W (by omega) h ha hb
    hyA (by omega) he hreg _ _ _ hJ hy hs' ht
    (fun z hz => collapse_eval h₁ (he z hz) (hv z hz))

end Aster71.Plane.Cramer
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
open Origin
open Euler.Simple (applyTo)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 635000
set_option maxRecDepth 25000
def overlap {L : Type} [Field L] (P «Z» : L[X][X]) := (gcd P «Z»).natDegree

theorem overlap_le {L:Type} [Field L] {P «Z»:L[X][X]} (hn:P≠0) :
    overlap P «Z» ≤ P.natDegree := natDegree_le_of_dvd (gcd_dvd_left P «Z») hn

private theorem overlap_three {L:Type} [Field L] {P «Z»:L[X][X]} (hx:overlap P «Z»=3) :
    tripleAngle P «Z» := hx
private theorem overlap_four {L:Type} [Field L] {P «Z»:L[X][X]} (hx:overlap P «Z»=4) :
    fourAngle P «Z» := hx
private theorem overlap_five {L:Type} [Field L] {P «Z»:L[X][X]} (hx:overlap P «Z»=5) :
    fiveAngle P «Z» := hx

theorem Firm.flat_late (h : Firm Γ g S T I site value A B)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 4≤e) (hu : e≤6)
    (hp : (fixedPlane k P₀).natDegree=e) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀) :
    (e=4 ∧ fixedPlane k P₀ ∣ angular k A B e) ∨
    (e=5 ∧ 3≤overlap (fixedPlane k P₀) (angular k A B e)) := by
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hn
  have hn' := right_ne_zero_of_mul hn
  have hb : (polar k B).natDegree+1=e+1 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hn) hn',natDegree_C,zero_add,hp]
  have hv : fixedPlane k P₀ ∣ polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd (by omega) (by omega) hb hv hf
  let q := overlap (fixedPlane k P₀) (angular k A B e)
  have hq : q≤e := (overlap_le hn').trans hp.le
  have hq' : 3≤q := by
    by_contra! hj
    rcases (by omega : q=0 ∨ q=1 ∨ q=2) with hq|hq|hq
    · exact h.no_channel hd (.inl ⟨hl,hu,rfl⟩) hp hB (empty_common hf hq) hk
    · exact h.no_angle_one hd hl hu hp hf hB hq
    exact h.no_angle_two hd hl hu hp hf hB hq
  rcases (by omega : e=4 ∨ e=5 ∨ e=6) with rfl|rfl|rfl
  · left
    refine ⟨rfl,full_common hn' hf ?_⟩
    have hne : q≠3 := fun hh => h.no_angle_three_five hd hp hf hB (overlap_three hh)
    change q=_
    omega
  · exact .inr ⟨rfl,hq'⟩
  exfalso
  have h₃ : q≠3 := fun hh => h.no_angle_three_seven hd hp hf hB (overlap_three hh)
  have h₄ : q≠4 := fun hh => h.no_angle_four_seven hd hp hf hB (overlap_four hh)
  have h₅ : q≠5 := fun hh => h.no_angle_five hd hp hf hB (overlap_five hh)
  apply h.no_full_seven hd hp hf hB (h.angular_ne hp hB)
  apply full_common hn' hf
  change q=_
  omega

theorem Firm.still_den (h : Firm Γ g S T I site value A B)
    (ha : Cross.Flat B) : ∃ (P : k[X][X]) (U : (Frozen k)[X]),
    (fixedPlane k P).natDegree=degreeOf 1 B ∧ (fixedPlane k P).IsPrimitive ∧
    polar k B=C U*fixedPlane k P := by
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  obtain ⟨P,U,_,hf,hB⟩ := ha.still h.den.2 hn
  refine ⟨P,U,?_,hf,hB⟩
  rw [←polar_natDegree,hB]
  rw [hB] at hn
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_C,zero_add]
  rfl

end
section
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ} {μ : α → ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem Firm.lens_wide [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hflat:Cross.Flat B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (he : degreeOf 1 B+2≤δ)
    (hμ : ∀ i, MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B) ∧
      ¬ MvPolynomial.C («X»-C (site i))^(μ i+1) ∣ tube (site i) (value i) (law A B))
    (Δ : Finset k) (hΔ : Δ⊆Γ)
    (D b L a : ℕ) (n : α→ℕ)
    (hd : δ≤D) (hb : 1≤b) (hl : 1≤L) (ho : 2*b≤D) (hi : 2*(b-1)≤D-δ)
    (hcap : 2*(2*194310)^2*(D+D+3*b*δ+2*δ*L)<2*Δ.card)
    (hn : ∀i∈I, μ i≤n i)
    (hv : ∀z∈Δ, a≤∑i∈I.filter (fun i => (g z).eval (site i)=value i),n i) :
    Lens.Window I μ n (altitude 132162 (law A B)) δ D b L a := by
  obtain ⟨q,_⟩ := h.sieve_data hδ hμ
  have hw : Lens.Sieve.Data Δ g S T I site value (law A B) δ 1 132162 μ :=
    ⟨q.ne,Lens.law_slope h.num.2 h.den.2 h.live hδ he,q.velocity,q.fst,q.snd,
     q.lower,q.upper,q.inj,fun z hz => h.degrees z (hΔ hz),fun z hz => q.zero z (hΔ hz)⟩
  refine hw.window ⟨hd,hb,hl,by omega,by omega⟩ ho hi ?_ hv hn
  intro G hG hg
  obtain ⟨P₀,U₀,_,_,hB⟩:=h.still_den hflat
  obtain ⟨β,R,hq,hd₀,ht,hs,_⟩:=split_panel h.live hB
  have hR:degreeOf 1 R≤δ:=by
    have hh : β*R ≠ 0:=by rw [←hq];exact h.live
    have hh' : degreeOf 1 B+2≤δ := he
    rw [hq,MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at hh'
    omega
  have hw':Cubic.Grid.Generic.Panel.Ready δ A B R:=
    ⟨h.num.2,h.den.2,by omega,by omega,hR,β,hq,hd₀,ht,hs⟩
  refine panel_force h.size (fun z hz => le_trans (by decide : 178304≤178305) (h.hits z (hΔ hz)))
    h.sites (h.inj.mono fun _ hz => hΔ hz) (fun z hz => h.degrees z (hΔ hz))
    S T A B δ h.num.2 h.den.2 (by omega) (by omega) (fun z hz => h.equation z (hΔ hz))
    (fun z hz => h.reg z (hΔ hz)) h.live h.reduced hw' (D+D) b L ?_ G ?_ hg
  · rw [show D+D+b*δ+2*δ*(L+b)=D+D+3*b*δ+2*δ*L by ring]
    omega
  intro u hu
  have := hG u hu
  omega

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
section
open scoped Classical
variable {K : Type} [Field K] {P Q L M «Z» : (Polynomial K)[X]} {a b : K}
  {d e u r q w z v H N t s : ℕ} {F G E V : (Polynomial K)}
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
def fanFee (e u:ℕ) := if e=4 then [0,0,8,21,37,60,84].getD u 0
  else [0,0,2,6,11,17,28,36].getD u 0

def fanA (e:ℕ) := if e=4 then 4 else 1
def fanB (e:ℕ) := if e=4 then 9 else 4

def fanDisc (e u w t : ℕ) := floorDisc e w (if t=0 then u else 0)

theorem fan_slip (hd : 4≤e) (hd' : e≤5) (hu : u≤e+2) (hw : w≤e) (ht : u-1≤t+w)
    (hz : t=0 → u≤e ∧ (w=0 → u=0)) :
    fanFee e u ≤ fanA e*fanDisc e u w t + fanB e*(2*(u-w)-1) + fanB e*t := by
  by_cases h₀ : t=0
  · obtain ⟨h₁,h₂⟩ := hz h₀
    subst t
    interval_cases e <;> interval_cases u <;> interval_cases w <;> first | decide +kernel | omega
  simp only [fanDisc,if_neg h₀]
  interval_cases e <;> interval_cases u <;> interval_cases w <;>
    norm_num [fanFee,floorDisc,fanA,fanB] <;> omega

def fanTest (e:ℕ) (Q : (Polynomial K)[X]) (V F : (Polynomial K)) :=
  (polarDisc e Q)^(fanA e) * V^(fanB e) * F^(fanB e)

theorem fan_order (hd : 4≤e) (hd' : e≤5) (hQ : Q.natDegree=e)
    (hL : L.natDegree≤1) (hM : M.natDegree≤1) (hr : fanCross L M=G*V)
    (hprim : Q.IsPrimitive)
    (he : (e:K)≠0) (hF : F*G≠0)
    (hg : G.eval a≠0) (hμ : u≤e+2)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C (F*G)*Q)) (u-1))
    (hD : Koala29.Contact.Syl.ordinary (moved a b (Q*L)) u)
    (hE : Koala29.Contact.Syl.ordinary (moved a b (Q*M)) u)
    (hc : vertical_order (moved a b (C (F*G)*Q)) u) :
    («X»-C a)^(fanFee e u) ∣ fanTest e Q V F := by
  let t := F.rootMultiplicity a
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hprim)
  rw [moved_natDegree,hQ] at hw'
  have hh : (F*G).rootMultiplicity a=t := by
    rw [rootMultiplicity_mul hF,rootMultiplicity_eq_zero (show ¬G.IsRoot a from hg),add_zero]
  have hx := xd_exact hF a
  rw [hh] at hx
  have h₁ := (ExactAt.cast hx.1 hx.2).mul hw
  simp only [_root_.map_mul (moved a b),moved_cast] at hB hD hE hc
  have ht : u-1≤t+w := exact_le h₁ hB
  have h₃ (hz : t=0) : vertical_order (moved a b Q) u := vertical_scalar hF hc (hh.trans hz)
  have hloc : t=0 → u≤e ∧ (w=0 → u=0) := by
    intro hz
    refine ⟨vertical_cap (by rw [moved_natDegree,hQ]) (prim_moved hprim a b) (h₃ hz),?_⟩
    intro hw₀
    by_contra! hn
    apply hw.high
    intro j
    by_cases hj : j=0
    · rw [hj,hw₀,Nat.sub_zero,pow_one]
      exact h₃ hz 0 (by omega)
    rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    exact one_dvd _

  have hx₁ : («X»-C a)^(fanDisc e u w t) ∣ polarDisc e Q := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
    rw [←xd_taylor,fanDisc,←polarDisc_moved a b hQ he]
    refine floor_disc hw.low ?_
    split
    · exact h₃ ‹_›
    exact fun j hj => (by omega)
  have hx₂ := fan_local hL hM (exact_cut hw hD) (exact_cut hw hE) hr hg
  have hx₃ : («X»-C a)^t∣F := pow_rootMultiplicity_dvd ..
  have hp := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hx₁ (fanA e))
    (pow_dvd_pow_of_dvd hx₂ (fanB e))) (pow_dvd_pow_of_dvd hx₃ (fanB e))
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,
    mul_comm (fanDisc e u w t),mul_comm (2*(u-w)-1),mul_comm t] at hp
  exact (pow_dvd_pow _ (fan_slip hd hd' hμ hw' ht hloc)).trans hp

end
section
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
def fanBill (e:ℕ) (I : Finset ι) (μ : ι→ℕ) (H N : ℕ) :=
  (∑i∈I,fanFee e (μ i)) + (3*fanB e)*((e+1)*N) ≤
    (if e=4 then 57 else 24)*N + (3*fanB e)*H

theorem fan_budget (hd : 4≤e) (hd' : e≤5) (hQ : Q.natDegree=e)
    (he : (e:K)≠0) (hF : F*G≠0)
    (hfree : IsRelPrime Q Q.derivative) (hr : fanCross L M≠0) (hv : G∣fanCross L M)
    (hH : (e+1)*N≤H)
    (hB : weighted (C (F*G)*Q) N (H-N))
    (hD : weighted (Q*L) N (H+G.natDegree)) (hE : weighted (Q*M) N (H+G.natDegree))
    (hl : L.natDegree≤1) (hm : M.natDegree≤1)
    (hi : Set.InjOn site ↑I) (hg : ∀i∈I,G.eval (site i)≠0)
    (hμ : ∀i∈I,μ i≤e+2)
    (hc : gates I site value μ P (C (F*G)*Q))
    (hm₁ : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*L)) (μ i))
    (hm₂ : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*M)) (μ i)) :
    fanBill e I μ H N := by
  obtain ⟨hprim,hdisc,_⟩ := simple_axis (by omega : 2≤e) hQ he hfree
  have hq₀ := ne_zero_of_natDegree_gt (by omega : 0<Q.natDegree)
  have hl₀ : L≠0 := by rintro rfl;simp [fanCross] at hr
  have hm₀ : M≠0 := by rintro rfl;simp [fanCross] at hr
  obtain ⟨V,hV⟩ := hv
  rw [hV] at hr
  have hv₀ := right_ne_zero_of_mul hr
  have hn : fanTest e Q V F≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hv₀))
      (pow_ne_zero _ (left_ne_zero_of_mul hF))
  have hfee : (∑i∈I,fanFee e (μ i)) ≤ (fanTest e Q V F).natDegree :=
    charge_length hn hi (fun i h => fan_order hd hd' hQ hl hm hV hprim he hF
      (hg i h) (hμ i h) (hc i h).2.1 (hm₁ i h) (hm₂ i h) (vertical_contact (hc i h).2.2))
  rw [fanTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hv₀))
    (pow_ne_zero _ (left_ne_zero_of_mul hF)),natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hv₀),
    natDegree_pow,natDegree_pow,natDegree_pow] at hfee
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hD
  have h₄ := crest_weighted_iff.mpr hE
  rw [crest_mul (C_ne_zero.mpr hF) hq₀] at h₁
  rw [crest_mul hq₀ hl₀] at h₂
  rw [crest_mul hq₀ hm₀] at h₄
  have h₃ := crest_scalar N hF
  rw [natDegree_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  rw [hQ] at hx
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have hw := crest_weighted_iff.mp hx.le
  rw [Nat.succ_mul] at hz hH
  have hlw : weighted L N (1*N+(z+G.natDegree-x)) := crest_weighted_iff.mp (by omega)
  have hmw : weighted M N (1*N+(z+G.natDegree-x)) := crest_weighted_iff.mp (by omega)
  have h₅ := fan_height hlw hmw
  rw [hV,natDegree_mul (right_ne_zero_of_mul hF) hv₀] at h₅
  unfold fanBill
  interval_cases e
  · have h₆ := polarDisc_height (e:=3) hw
    norm_num [fanA,fanB] at h₆ hfee ⊢
    omega
  have h₆ := polarDisc_height (e:=4) hw
  norm_num [fanA,fanB] at h₆ hfee ⊢
  omega

end
end
section
open QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
variable {k : Type} [Field k] {P₀ : k[X][X]} {e d N : ℕ}
    {G : (Frozen k)[X]} {F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {L M : (Frozen k)[X][X]} {σ τ : Frozen k→+*Frozen k}
    {ι : Type} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem fan_peel (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hf : (fixedPlane k P₀).IsPrimitive) (hF:F.map (Aster71.Plane.Cramer.incl k)*G≠0)
    (hL : swing σ (F.map (Aster71.Plane.Cramer.incl k)*G) (polar k A)=fixedPlane k P₀*L) :
    ∃ R : (Frozen k)[X][X],swing σ G (polar k A)=fixedPlane k P₀*R ∧
      L=C (F.map (Aster71.Plane.Cramer.incl k))*R := by
  have h : C (F.map (Aster71.Plane.Cramer.incl k))*swing σ G (polar k A)=fixedPlane k P₀*L := by
    rw [←hL,swing,swing,Polynomial.map_mul,fixed_map hσ,map_mul,map_mul]
    ring
  have hv := (prim_relConst hf (left_ne_zero_of_mul hF)).dvd_of_dvd_mul_left
    (show fixedPlane k P₀ ∣ C (F.map (Aster71.Plane.Cramer.incl k))*swing σ G (polar k A) from ⟨L,h⟩)
  obtain ⟨R,hr⟩ := hv
  refine ⟨R,hr,mul_left_cancel₀ hf.ne_zero ?_⟩
  rw [←h,hr]
  ring

theorem fan_normal [Infinite k] (N:ℕ)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (ha : (polar k A).natDegree≤e+1)
    (hp : (fixedPlane k P₀).natDegree=e)
    (hB : polar k B=C (F.map (Aster71.Plane.Cramer.incl k)*G)*fixedPlane k P₀)
    (hL : swing σ G (polar k A)=fixedPlane k P₀*L)
    (h₀ : fixedPlane k P₀≠0)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    L.natDegree≤1 ∧ weighted (fixedPlane k P₀*L) N (altitude N (law A B)+G.natDegree) ∧
      ∀ i∈I,Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (fixedPlane k P₀*L)) (μ i) := by
  rw [←hL]
  refine ⟨?_,wedge_weight σ G (numerator_weight A B N),?_⟩
  · by_cases hl:L=0
    · simp [hl]
    have h : (swing σ G (polar k A)).natDegree≤e+1 := (natDegree_sub_le ..).trans (max_le
        ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
        ((natDegree_C_mul_le ..).trans ha))
    rw [hL,natDegree_mul h₀ hl,hp] at h
    omega
  intro i hi
  by_cases h₁ : μ i=0
  · rw [h₁]
    exact ordinary_zero _
  have hx := (center_contact_pow (ht i hi)).2.2 (by omega)
  rw [hB,show μ i-1+2=μ i+1 by omega] at hx
  exact axis_moved (hσ _) (hσ _) (fixed_plane_map hσ _) (fixed_map hσ _) hx


theorem fan_polar [Infinite k] [CharP k 2130706433] (N:ℕ)
    (hd : 4≤e) (hd' : e≤5)
    (hp : (fixedPlane k P₀).natDegree=e) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C (F.map (Aster71.Plane.Cramer.incl k)*G)*fixedPlane k P₀) (hU:F.map (Aster71.Plane.Cramer.incl k)*G≠0)
    (hu : ∀a:k,G.eval (Aster71.Plane.Cramer.incl k a)≠0)
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (ha : (polar k A).natDegree≤e+1) (hH : (e+1)*N≤altitude N (law A B))
    (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤e+2)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B))
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hL : swing σ (F.map (Aster71.Plane.Cramer.incl k)*G) (polar k A)=fixedPlane k P₀*L)
    (hM : swing τ (F.map (Aster71.Plane.Cramer.incl k)*G) (polar k A)=fixedPlane k P₀*M)
    (hne : fanCross L M≠0) :
    fanBill e I μ (altitude N (law A B)) N := by
  obtain ⟨R,hR,rfl⟩ := fan_peel hσ hf hU hL
  obtain ⟨S,hS,rfl⟩ := fan_peel hτ hf hU hM
  have hr : fanCross R S≠0 := by
    intro h
    rw [fanCross,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul] at hne
    apply hne
    calc
      _ = F.map (Aster71.Plane.Cramer.incl k)^2*fanCross R S := by unfold fanCross;ring
      _ = 0 := by rw [h,mul_zero]
  obtain ⟨hl,hD,hm₁⟩ := fan_normal N hσ ha hp hB hR hf.ne_zero ht
  obtain ⟨hm,hE,hm₂⟩ := fan_normal N hτ ha hp hB hS hf.ne_zero ht
  have hv := fan_divide (B:=(polar k A).map (mapRingHom σ))
    (D:=(polar k A).map (mapRingHom τ)) (A:=polar k A) (V:=G.map σ) (W:=G.map τ)
    hf (right_ne_zero_of_mul hU) hl hm hR hS
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB] at hc hw
  exact fan_budget hd hd' hp (small_degree (by omega) (by omega)) hU hk hr hv
    hH hw hD hE hl hm hi' (fun i _=>hu _) hμ hc hm₁ hm₂

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k]
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Aster71.Plane.Cramer.Poly k} {μ : κ → ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
private theorem fan_fee51 (u:ℕ) (hu:u≤6) :
    toll 1896 276 14291 (2626-u) + toll 871 276 14291 (576-u) ≤
      (toll 871 276 14291 (1601-u) + toll 1896 276 14291 (1601-u)) + toll 1896 276 14291 (576-u) + 1538147839776*Tensor.fanFee 4 (u) + 53142498640929648 := by
  interval_cases u <;> decide +kernel

theorem Data.no_fan5 (h : Data Γ g S T I site value F 5 1 132162 μ)
    (hc : Cuts Γ g S T F 1901 277 14292)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤6)
    (hh : 660810≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.fanFee 4 (μ i))+17841870 ≤ 7533234+27*altitude 132162 F) : False := by
  have w : Room 5 1 876 277 14292 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=1025) w hc hit 576 1025 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => fan_fee51 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*41529991673952 + 2745136023943368926016 +
    (1025*I.card+102703680)*411327195295 + I.card*161054778043064524 +
    (∑ i∈I, (toll 871 276 14291 (1601-μ i) + toll 1896 276 14291 (1601-μ i))) + 0 + I.card*6362046571469495 + (∑ i∈I, toll 1896 276 14291 (576-μ i)) ≤
    2787541713565134972576 + I.card*46056196713541999 + 1025*I.card*628840286645 +
    I.card*61692925616628270 + (∑ i∈I, toll 1896 276 14291 (2626-μ i)) + I.card*6362046571469495 + (∑ i∈I, toll 871 276 14291 (576-μ i)) at ht
  omega

private theorem fan_fee61 (u:ℕ) (hu:u≤7) :
    toll 1296 242 11941 (1922-u) + toll 490 242 11941 (310-u) ≤
      (toll 490 242 11941 (1116-u) + toll 1296 242 11941 (1116-u)) + toll 1296 242 11941 (310-u) + 1068515644770*Tensor.fanFee 5 (u) + 21478556418095322 := by
  interval_cases u <;> decide +kernel

theorem Data.no_fan6 (h : Data Γ g S T I site value F 6 1 132162 μ)
    (hc : Cuts Γ g S T F 1302 243 11942)
    (hit : ∀ z∈Γ,178305≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hsize : I.card≤262144) (hμ : ∀ i∈I, μ i≤7)
    (hh : 792972≤altitude 132162 F)
    (hf : (∑ i∈I, Tensor.fanFee 5 (μ i))+9515664 ≤ 3171888+12*altitude 132162 F) : False := by
  have w : Room 6 1 496 243 11942 := ⟨by decide,by decide,by decide,by decide,by decide⟩
  have ht := h.trim (p:=806) w hc hit 310 806 (Trim.zero_bonus h w hc _ _)
  have hq := Finset.sum_le_sum (s:=I) (fun i hi => fan_fee61 (μ i) (hμ i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hq
  change altitude 132162 F*12822187737240 + 506433759182670487392 +
    (806*I.card+55274550)*246339046638 + I.card*49851505055887596 +
    (∑ i∈I, (toll 490 242 11941 (1116-μ i) + toll 1296 242 11941 (1116-μ i))) + 0 + I.card*1018047108376584 + (∑ i∈I, toll 1296 242 11941 (310-μ i)) ≤
    521851496562926420760 + I.card*10635901440035868 + 806*I.card*365981125662 +
    I.card*17657323543573452 + (∑ i∈I, toll 1296 242 11941 (1922-μ i)) + I.card*1020305594909250 + (∑ i∈I, toll 490 242 11941 (310-μ i)) at ht
  omega

end Aster71.Plane.Cramer.Sieve
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze Cramer Cramer.Sieve
open MvPolynomial (degreeOf)
open scoped Classical
section
open Tensor (fixedPlane fanCross swing)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L M : (Frozen k)[X][X]}
    {σ τ : Frozen k→+*Frozen k}
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000
theorem Firm.no_fan (h : Firm Γ g S T I site value A B)
    (hd : d=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 5≤d) (hu : d≤6) (he : e+1=d)
    (hp : (fixedPlane k P₀).natDegree=e) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hσ : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ : ∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hL : swing σ U (polar k A)=fixedPlane k P₀*L)
    (hM : swing τ U (polar k A)=fixedPlane k P₀*M)
    (hne : fanCross L M≠0) : False := by
  rw [← he] at hd hl hu
  clear he
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=e+1 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd hl (by omega) hb hv hf
  have hu' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨F,G,rfl,hg⟩ := Tensor.extract_constants U hu'
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hs := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ha : (polar k A).natDegree≤e+1 := by rw [polar_natDegree];omega
  have ht := Tensor.fan_polar (value:=value) 132162 (by omega : 4≤e) (by omega)
    hp hf hB hu' hg hk ha hh (polar_weights A B 132162).2 h.sites hs
    (fun i _ => (hμ i).1) hσ hτ hL hM hne
  have hdata := (h.sieve_data hd hμ).1
  have e₀:4≤e := by omega
  have e₁:e≤5 := by omega
  interval_cases e
  · exact hdata.no_fan5 (h.mixed_cuts hd _ _ _ Dp) h.hits h.size hs hh ht
  exact hdata.no_fan6 (h.mixed_cuts hd _ _ _ Dp) h.hits h.size hs hh ht

end
section
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]}
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
theorem Firm.full_line (h : Firm Γ g S T I site value A B)
    (hd : d=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 5≤d) (hu : d≤6) (he : e+1=d)
    (hp : (fixedPlane k P₀).natDegree=e) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : angular k A B e≠0)
    (hs : fixedPlane k P₀∣angular k A B e) (ht : fixedPlane k P₀∣angularT k A B e) :
    ∃ (D:k[X]) (R L:k[X][X]) (M:(Frozen k)[X]),
      D≠0 ∧ M≠0 ∧ L≠0 ∧ L.natDegree≤1 ∧ IsRelPrime (fixedPlane k P₀) (fixedPlane k L) ∧
      C (D.map (Aster71.Plane.Cramer.incl k))*polar k A=C U*fixedPlane k R+C M*(fixedPlane k P₀*fixedPlane k L) := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have ha : (polar k A).natDegree≤e+1 := by rw [polar_natDegree];omega
  refine Tensor.pane_full_line h.num.2 h.den.2 ha (by omega) hp hf hB
    (C_ne_zero.mp (left_ne_zero_of_mul hU)) hn hs ht
    (fun L hz=>h.angle_rest hd hl (by omega) he hp hf hB hn hz) ?_
  intro σ τ hσ hτ L M hL hM
  by_contra hne
  exact h.no_fan hd hl hu he hp hf hB hσ hτ hL hM hne

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
section
open Finset
open scoped Classical
section
variable {α ι : Type} {I : Finset α} {Γ : Finset ι}
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
theorem count_fraction (J:Finset α) (hit:ι→α→Prop) (m:ℕ)
    (h : ∀i∈J,(Γ.filter fun z=>¬hit z i).card ≤ m) :
    ∃ Δ:Finset ι, Δ⊆Γ ∧ Γ.card≤Δ.card+12*m ∧
      ∀z∈Δ,11*J.card ≤ 12*(J.filter (hit z)).card := by
  let ok z := 11*J.card≤12*(J.filter (hit z)).card
  let Δ := Γ.filter ok
  let B := Γ.filter fun z=>¬ok z
  refine ⟨Δ,filter_subset ..,?_,fun _ hz=>(mem_filter.mp hz).2⟩
  have hp : Δ.card+B.card=Γ.card := card_filter_add_card_filter_not ok
  by_cases hj : J.card=0
  · have hb : B=∅ := by ext z;simp [B,ok,hj]
    rw [hb,card_empty] at hp
    omega
  have ht : B.card*J.card ≤ 12*∑z∈B,(J.filter fun i=>¬hit z i).card := by
    rw [←sum_const_nat (s:=B) (f:=fun _=>J.card) (fun _ _=>rfl),mul_sum]
    apply sum_le_sum
    intro z hz
    have hn := (mem_filter.mp hz).2
    unfold ok at hn
    have he : (J.filter (hit z)).card + (J.filter (fun i=>¬hit z i)).card=J.card :=
      card_filter_add_card_filter_not (hit z)
    omega
  have hv : (∑z∈B,(J.filter fun i=>¬hit z i).card) ≤ m*J.card := by
    have hcount (z:ι) : (J.filter fun i=>¬hit z i).card=∑i∈J,if ¬hit z i then 1 else 0 := by rw [sum_boole,Nat.cast_id]
    simp only [hcount]
    rw [sum_comm,mul_comm m,←sum_const_nat (s:=J) (f:=fun _=>m) (fun _ _=>rfl)]
    apply sum_le_sum
    intro i hi
    rw [sum_boole,Nat.cast_id]
    exact (card_le_card (filter_subset_filter _ (show B⊆Γ from filter_subset ..))).trans (h i hi)
  have hh := ht.trans (Nat.mul_le_mul_left _ hv)
  rw [←mul_assoc] at hh
  have hc := Nat.le_of_mul_le_mul_right hh (Nat.pos_of_ne_zero hj)
  omega

theorem gather (I:Finset α) (good:α→Prop) (hit:ι→α→Prop)
    (m:ℕ) (h : ∀i∈I,good i → (Γ.filter fun z=>¬hit z i).card ≤ m)
    (hh : ∀z∈Γ,178305 ≤ (I.filter (hit z)).card) :
    ∃ Δ:Finset ι, Δ⊆Γ ∧ Γ.card≤Δ.card+12*m ∧
      ∀z∈Δ,617*178305+311*(I.filter good).card ≤
        ∑i∈I.filter (hit z), (if good i then 957 else 617 : ℕ) := by
  obtain ⟨Δ,hs,hc,hg⟩ := count_fraction (Γ:=Γ) (I.filter good) hit m
    (fun i hi=>h i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  refine ⟨Δ,hs,hc,fun z hz=>?_⟩
  have hu := hg z hz
  have hv := hh z (hs hz)
  have h₁ : ((I.filter good).filter (hit z))=((I.filter (hit z)).filter good) := by
    ext i; simp [and_comm,and_left_comm,and_assoc]
  rw [h₁] at hu
  have h₂ (i:α) : (if good i then 957 else 617 : ℕ)=617+340*(if good i then 1 else 0) := by
    split <;>decide
  simp only [h₂,sum_add_distrib,←mul_sum,sum_boole,sum_const,nsmul_eq_mul,Nat.cast_id]
  change 617*178305+311*(I.filter good).card ≤ (I.filter (hit z)).card*617+340*((I.filter (hit z)).filter good).card
  omega

end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
def needlePrice (u:ℕ) (good:Bool) : ℕ :=
  if good then (if u=4 then 25 else 37) else [0,0,3,9,27,45,63,90].getD u 0

private theorem needle_table (u:ℕ) (hu:u≤7) (good:Prop) [Decidable good]
    (hg : good → 4≤u ∧ u≤5) :
    toll 875 295 9800 (if good then 957 else 617) ≤
      toll 869 294 9799 ((if good then 957 else 617)-u) +
      731567550000*needlePrice u (decide good)+43310249702099+
      230016721236*311*(if good then 1 else 0) := by
  by_cases h : good
  · obtain ⟨h₀,h₁⟩ := hg h
    simp only [if_pos h,decide_eq_true h]
    interval_cases u <;> decide +kernel
  simp only [if_neg h,decide_eq_false h]
  interval_cases u <;> decide +kernel

def needleBill {α:Type} (I:Finset α) (μ:α→ℕ) (good:α→Prop) (H N:ℕ) : Prop :=
  (∑i∈I,needlePrice (μ i) (decide (good i)))+28*(6*N)≤62*N+28*H

theorem needle_quota {α:Type} {I:Finset α} {μ:α→ℕ} {good:α→Prop} {H:ℕ}
    (hI:I.card≤262144) (hμ:∀i∈I,μ i≤7) (hg:∀i∈I, good i → 4≤μ i ∧ μ i≤5)
    (hb : needleBill I μ good H 132162)
    (h : H*cells 869 294 9799 + 132162*degrees 869 294 9799+
      (617*178305+311*(I.filter good).card)*(cells 875 295 9800-cells 869 294 9799)+
      (∑i∈I,toll 869 294 9799 ((if good i then 957 else 617)-μ i)) ≤
      132162*degrees 875 295 9800+(∑i∈I,toll 875 295 9800 (if good i then 957 else 617))) :
    False := by
  have ht := sum_le_sum (s:=I) (fun i hi=>needle_table _ (hμ i hi) _ (hg i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_boole,sum_const,
    smul_eq_mul,Nat.cast_id] at ht
  change (∑i∈I,toll 875 295 9800 (if good i then 957 else 617)) ≤
    (∑i∈I,toll 869 294 9799 ((if good i then 957 else 617)-μ i)) +
    731567550000*(∑i∈I,needlePrice (μ i) (decide (good i))) + I.card*43310249702099 +
    230016721236*311*(I.filter good).card at ht
  change H*20483891400000+1361676415508152800000+
      (617*178305+311*(I.filter good).card)*230016721236+
      (∑i∈I,toll 869 294 9799 ((if good i then 957 else 617)-μ i)) ≤
      1385875177084673961840+(∑i∈I,toll 875 295 9800 (if good i then 957 else 617)) at h
  unfold needleBill at hb
  omega

end
end
section
open Polynomial Finset Koala29.Contact.Syl
section
open scoped Classical
section
variable {K : Type} [Field K] {U V : (Polynomial K)} {P : (Polynomial K)[X]}
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
private theorem zero_unit (hn : U≠0) (hd : U.natDegree=0) : IsUnit U := by
  rw [Polynomial.isUnit_iff_degree_eq_zero,degree_eq_natDegree hn,hd,Nat.cast_zero]

theorem twin_line (hn : U.eval 0≠0) (hd : U.natDegree≤1) :
    IsCoprime U (derivative U) := by
  have hu : U≠0 := fun h=>hn (by rw [h,eval_zero])
  by_cases h : U.natDegree=0
  · exact (zero_unit hu h).isRelPrime_left.isCoprime
  have hh : U.natDegree=1 := by omega
  have he : (derivative U).natDegree=0 := by
    apply Nat.eq_zero_of_le_zero
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_derivative,coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  have hx : derivative U≠0 := by
    intro hx
    apply leadingCoeff_ne_zero.mpr hu
    have hz := congrArg (fun p:(Polynomial K)=>p.coeff 0) hx
    simpa [leadingCoeff,hh,coeff_derivative] using hz
  exact (zero_unit hx he).isRelPrime_left.symm.isCoprime

theorem twin_ratio (hn : U.eval 0≠0) (hd : U.natDegree≤2) (h₂ : (2:K)≠0)
    (hc : ¬IsCoprime U (derivative U)) :
    ∃ R:(Polynomial K), R.natDegree≤1 ∧ (2*U-«X»*derivative U)*R=2*U+«X»*derivative U := by
  let V := 2*U-«X»*derivative U
  let W := 2*U+«X»*derivative U
  have hv₀ : V.eval 0≠0 := by
    rw [show V=U+U-«X»*derivative U by unfold V;ring,eval_sub,eval_add,eval_mul,eval_X,zero_mul,sub_zero,←two_mul]
    exact mul_ne_zero h₂ hn
  have hv : V≠0 := fun h=>hv₀ (by rw [h,eval_zero])
  have he : V.natDegree≤1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n h
    cases n
    · omega
    next n =>
      rw [show V=U+U-«X»*derivative U by unfold V;ring,coeff_sub,coeff_add,coeff_X_mul,
        coeff_derivative]
      by_cases hn : n=1
      · subst n; norm_num;ring
      rw [coeff_eq_zero_of_natDegree_lt (by omega : U.natDegree<n+1)]
      ring
  have hw : W.natDegree≤2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n h
    cases n
    · omega
    next n =>
      rw [show W=U+U+«X»*derivative U by unfold W;ring,coeff_add,coeff_add,coeff_X_mul,
        coeff_derivative,coeff_eq_zero_of_natDegree_lt (by omega : U.natDegree<n+1)]
      ring
  have hh : ¬ IsRelPrime U (derivative U) := fun h=>hc h.isCoprime
  unfold IsRelPrime at hh
  push Not at hh
  obtain ⟨G,h₁,h₂,hg⟩ := hh
  have hx : G∣V := dvd_sub (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)
  have hy : G∣W := dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)
  have hg₀ := ne_zero_of_dvd_ne_zero hv hx
  have hdeg : G.natDegree≠0 := fun t=>hg (zero_unit hg₀ t)
  obtain ⟨R,hR⟩ := hx
  have hr : R≠0 := right_ne_zero_of_mul (hR ▸ hv)
  have ht := natDegree_mul hg₀ hr
  rw [←hR] at ht
  have hdv : V∣W := by
    obtain ⟨J,hJ⟩ := hy
    rw [hR,hJ]
    exact mul_dvd_mul_left G ((zero_unit hr (by omega)).dvd)
  obtain ⟨S,hS⟩ := hdv
  refine ⟨S,?_,hS.symm⟩
  by_cases hz : S=0
  · simp [hz]
  have hs := natDegree_mul hv hz
  rw [←hS] at hs
  omega

theorem twin_fiber (hp : P.natDegree=4) (hn : U.eval 0≠0)
    (hh : fiber P=«X»^2*U) (h₂ : (2:K)≠0) (hc : ¬IsCoprime U (derivative U)) :
    ∃ S:(Polynomial K)[X], S.natDegree≤1 ∧
      fiber (polarTail 4 P)*fiber S = fiber (derivative P)*«X» := by
  have hd : (fiber P).natDegree≤4 := natDegree_map_le.trans hp.le
  rw [hh,natDegree_mul (pow_ne_zero _ X_ne_zero) (fun h=>hn (by rw [h,eval_zero])),
    natDegree_X_pow] at hd
  obtain ⟨R,hr,hR⟩ := twin_ratio hn (by omega) h₂ hc
  refine ⟨R.map C,natDegree_map_le.trans hr,?_⟩
  have hf : fiber (derivative P)=derivative (fiber P) := by
    unfold fiber
    rw [derivative_map]
  have he : fiber (R.map C)=R := by
    ext n
    rw [fiber_coeff,coeff_map,coeff_C_zero]
  have h₀ : fiber (polarTail 4 P) = 4*fiber P-«X»*fiber (derivative P) := by
    simp [fiber,polarTail,Polynomial.map_sub,Polynomial.map_mul,map_ofNat]
  rw [h₀,he,hf,hh,derivative_mul,derivative_X_pow]
  norm_num [map_ofNat]
  linear_combination «X»^2*hR

end
section
variable {K : Type} [Field K] {U t : (Polynomial K)} {A B S P : (Polynomial K)[X]}
set_option maxHeartbeats 2200000
set_option maxRecDepth 18500
private theorem extra_at (ha : A.natDegree=3) (hb : B.natDegree≤3)
    (hx : Koala29.Contact.Syl.ordinary A 1) (hy : Koala29.Contact.Syl.ordinary B 2) (hs : S.natDegree≤1)
    (hf : fiber B*fiber S=fiber A*«X») (ht : «X»∣t) :
    «X»^5∣resultant B A 3 3*B.eval t := by
  let L := «X»-C t
  have hl : Koala29.Contact.Syl.ordinary L 1 := by
    intro i
    by_cases h : i=0
    · simpa [L,h] using ht
    rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    exact one_dvd _
  have h₀ : fiber (A*L-B*S)=0 := by
    have hlin : fiber L=«X» := by
      have hz : t.eval 0=0 := by rw [←coeff_zero_eq_eval_zero]; exact X_dvd_iff.mp ht
      simp [L,fiber,Polynomial.map_sub,hz]
    rw [show fiber (A*L-B*S)=fiber (A*L)-fiber (B*S) from Polynomial.map_sub _,
      fiber_mul,fiber_mul,hlin,hf,sub_self]
  have hv : C «X»∣A*L-B*S := by
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro i
    rw [X_dvd_iff,←fiber_coeff,h₀,coeff_zero]
  obtain ⟨H,hH⟩ := hv
  have hq : Koala29.Contact.Syl.ordinary H 1 := by
    intro i
    by_cases h : i=0
    · subst i
      have he : «X»^2∣(A*L-B*S).coeff 0 := by
        rw [coeff_sub]
        exact dvd_sub (ordinary_mul hx hl 0) (ordinary_mul hy (ordinary_zero S) 0)
      rw [hH,coeff_C_mul,show («X»:(Polynomial K))^2=«X»*«X» by ring,mul_dvd_mul_iff_left X_ne_zero] at he
      simpa using he
    rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    exact one_dvd _
  have he : «X»^5∣resultant B (A*L-B*S) 3 4 := by
    rw [hH,resultant_C_mul_right,show («X»:(Polynomial K))^5=«X»^3*«X»^2 by ring]
    have hr := order_resultant (q:=4) (by decide : 2≤3) hy hq
    rw [mul_one] at hr
    exact mul_dvd_mul (dvd_refl («X»^3)) hr
  have hm := resultant_mul_right B A L 3 hb
  have hl' : L.natDegree=1 := natDegree_X_sub_C t
  rw [ha,hl',show 3+1=4 by rfl] at hm
  rw [show A*L-B*S=A*L+B*(-S) by ring,resultant_add_mul_right B (A*L) (-S) 3 4 (by rw [natDegree_neg];omega) hb,hm,
    show L=«X»-C t from rfl,resultant_X_sub_C_right _ _ _ hb] at he
  norm_num at he
  exact he

theorem extra_pair (ha : A.natDegree=3) (hb : B.natDegree≤3)
    (hx : Koala29.Contact.Syl.ordinary A 1) (hy : Koala29.Contact.Syl.ordinary B 2) (hs : S.natDegree≤1)
    (hf : fiber B*fiber S=fiber A*«X»)
    (h₂ : (2:K)≠0) (hh : (fiber B).coeff 2≠0) : «X»^3∣resultant A B 3 3 := by
  have hh' : ¬«X»∣2*B.coeff 2 := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,show (2:(Polynomial K))=C 2 by norm_num [map_ofNat],eval_C,
      ←coeff_zero_eq_eval_zero,←fiber_coeff]
    exact mul_ne_zero h₂ hh
  have hh₀ := extra_at ha hb hx hy hs hf (dvd_zero _)
  have hh₁ := extra_at ha hb hx hy hs hf (dvd_refl _)
  have hh₂ := extra_at ha hb hx hy hs hf (dvd_neg.mpr (dvd_refl _))
  have he := dvd_sub (dvd_add hh₁ hh₂) (dvd_add hh₀ hh₀)
  have h : B.eval «X»+B.eval (-«X»)-(B.eval 0+B.eval 0)=«X»^2*(2*B.coeff 2) := by
    simp only [eval_eq_sum_range' (show B.natDegree<4 by omega),sum_range_succ]
    ring
  rw [←mul_add,←mul_add,←mul_sub,h,show («X»:(Polynomial K))^5=«X»^2*«X»^3 by ring,
    ← mul_assoc,mul_comm (resultant B A 3 3),mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at he
  rw [resultant_comm]
  exact (isUnit_one.neg.pow _).dvd_mul_left.mpr (prime_X.pow_dvd_of_dvd_mul_right _ hh' he)

private theorem twin_tip (hn : U.eval 0≠0) (hh : fiber P=«X»^2*U) (h₂ : (2:K)≠0) :
    (fiber (polarTail 4 P)).coeff 2 ≠ 0 := by
  have ht : (fiber P).coeff 2=U.eval 0 := by
    rw [hh,coeff_X_pow_mul',←coeff_zero_eq_eval_zero];simp
  rw [fiber_coeff,tail_coeff,coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,←fiber_coeff,ht,
    eval_sub,eval_natCast,eval_natCast]
  norm_num
  exact ⟨hn,h₂⟩
theorem twin_extra (hp : P.natDegree=4) (ho : Koala29.Contact.Syl.ordinary P 2)
    (hn : U.eval 0≠0) (hh : fiber P=«X»^2*U) (h₂ : (2:K)≠0)
    (h₄ : ((4:ℕ):K)≠0) (hc : ¬IsCoprime U (derivative U)) :
    «X»^3∣polarDisc 4 P := by
  obtain ⟨S,hs,hf⟩ := twin_fiber hp hn hh h₂ hc
  have hd := diff_order ho
  rw [show 2-1=1 by decide] at hd
  have ht := extra_pair (A:=derivative P) (B:=polarTail 4 P) (diff_degree (e:=3) hp h₄)
    (tail_degree (e:=3) hp) hd (tail_order ho 4) hs hf h₂ (twin_tip hn hh h₂)
  exact ht

end
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
abbrev pinch (u w p t k:ℕ) := t=1 ∧ 2≤w ∧ w≤3 ∧ u=w+2 ∧ k=w ∧ p=0

def needleRes (u w p:ℕ) := if p=0 then u-w-2 else p*(u-w)
def needleMid (w k:ℕ) := if k=4 then w else 0
def needleBonus (w:ℕ) := if w=2 then 3 else 9
def needleBase (u w p k:ℕ) := 3*floorDisc 4 w k+2*needleMid w k+9*needleRes u w p

private theorem needle_check :
    ∀u:Fin 8,∀w:Fin 5,∀p:Fin 2,∀k:Fin 5, w.val≤k.val → (w.val=0 → k.val=0) →
    ∀t:Fin 8,u.val-1≤t.val+(w.val+p.val) → (t.val=0 → u.val≤p.val+k.val) →
    let y := needleBase u w p k+19*t.val
    if pinch u w p t k then
      needlePrice u true≤y ∧ needlePrice u false≤y+needleBonus w
    else needlePrice u false≤y := by
  decide +kernel

theorem needle_price {u w p t k:ℕ} (hu:u≤7) (hw:w≤4) (hp:p≤1) (hk:k≤4)
    (hl:w≤k) (hz:w=0 → k=0) (ht:u-1≤t+(w+p)) (hv:t=0 → u≤p+k)
    (good:Prop) [Decidable good] (hg:good → 4≤u ∧ u≤5) :
    needlePrice u (decide good) ≤ needleBase u w p k+19*t+
      (if pinch u w p t k ∧ ¬good then needleBonus w else 0) := by
  have hs : needlePrice u (decide good) ≤ needlePrice u false := by
    by_cases h : good
    · obtain ⟨h₁,h₂⟩ := hg h
      rw [decide_eq_true h]
      interval_cases u <;> decide
    simp [h]
  by_cases h:t≤7
  · have hc := needle_check ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ ⟨k,by omega⟩ hl hz
      ⟨t,by omega⟩ ht hv
    dsimp only at hc
    by_cases h₁:pinch u w p t k
    · rw [if_pos h₁] at hc
      by_cases h₂:good
      · simpa [h₂] using hc.1
      rw [if_pos (And.intro h₁ h₂),decide_eq_false h₂]
      exact hc.2
    rw [if_neg h₁] at hc
    exact hs.trans (hc.trans (Nat.le_add_right ..))
  have hb : needlePrice u false≤90 := by interval_cases u <;>decide
  omega

end
section
variable {K:Type} [Field K] {Q R E:(Polynomial K)[X]} {U:(Polynomial K)} {a b:K} {w p u:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000
theorem needle_result (he:E.natDegree≤2) (hr:Koala29.Contact.Syl.ordinary R p) (hp:p≤1)
    (hm:Koala29.Contact.Syl.ordinary E (u-w)) : «X»^(needleRes u w p)∣resultant R E 1 2 := by
  unfold needleRes
  split
  · have hd : C («X»^(u-w-2))∣E := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      by_cases hi : i≤2
      · exact (pow_dvd_pow _ (by omega : u-w-2≤u-w-i)).trans (hm i)
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact dvd_zero _
    obtain ⟨V,hV⟩ := hd
    rw [hV,resultant_C_mul_right,pow_one]
    exact dvd_mul_right ..
  exact order_resultant hp hr hm

private theorem needle_unit {T : (Polynomial K)} {c:K}
    (hc:c≠0) (hh:IsCoprime T T.derivative) : IsCoprime (T*C c) (derivative (T*C c)) := by
  have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  rw [derivative_mul,derivative_C,mul_zero,add_zero]
  exact (hh.mul_right hu.isRelPrime_right.isCoprime).mul_left hu.isRelPrime_left.isCoprime

theorem needle_fail (hq : Q.natDegree=4) (he:E.natDegree≤2)
    (h₂:(2:K)≠0) (h₄:((4:ℕ):K)≠0)
    (h:pinch u w p (U.rootMultiplicity a) w)
    (hw:Sharp (moved a b Q) w) (hp:ExactAt (moved a b R) p)
    (hm:Koala29.Contact.Syl.ordinary (moved a b E) (u-w))
    (hn:¬NeedleSite (Q*R) (Q*E) U a b u) :
    «X»∣resultant (moved a b R) (moved a b E) 1 2 ∨
      (w=2 ∧ «X»^3∣polarDisc 4 (moved a b Q)) := by
  obtain ⟨ht,hl,hh,rfl,_,rfl⟩ := h
  rw [Nat.add_sub_cancel_left] at hm
  by_cases hz : fiber (moved a b E)=0
  · have hd : C «X»∣moved a b E := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      rw [X_dvd_iff,←fiber_coeff,hz,coeff_zero]
    obtain ⟨V,hV⟩ := hd
    left
    rw [hV,resultant_C_mul_right,pow_one]
    exact dvd_mul_right ..
  obtain ⟨T,hT⟩ := ordinary_fiber hw.low
  have ht₀ := hw.top
  rw [←fiber_coeff,hT,coeff_X_pow_mul',if_pos le_rfl,tsub_self,coeff_zero_eq_eval_zero] at ht₀
  have hr₀ : (fiber (moved a b R)).eval 0 ≠ 0 := by
    intro hzero
    apply hp.high
    intro i
    by_cases hi:i=0
    · rw [hi,show 0+1-0=1 by rfl,pow_one,X_dvd_iff,←fiber_coeff,coeff_zero_eq_eval_zero,hzero]
    rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    exact one_dvd _
  obtain ⟨J,hJ⟩ := ordinary_fiber hm
  have hj₀ : J≠0 := right_ne_zero_of_mul (hJ ▸ hz)
  have hd : (fiber (moved a b E)).natDegree≤2 := natDegree_map_le.trans
    (by rw [moved_natDegree];exact he)
  rw [hJ,natDegree_mul (pow_ne_zero _ X_ne_zero) hj₀,natDegree_X_pow] at hd
  have hc : ¬IsCoprime T T.derivative := by
    intro hc
    have heJ := eq_C_of_natDegree_eq_zero (show J.natDegree=0 by omega)
    have hdJ : J.coeff 0≠0 := fun h=>hj₀ (by rw [heJ,h,map_zero])
    apply hn
    refine ⟨w,hl,hh,rfl,ht,T*fiber (moved a b R),T*C (J.coeff 0),?_,?_,?_,?_,needle_unit hdJ hc⟩
    · rw [map_mul,fiber_mul,hT,mul_assoc]
    · rw [eval_mul]
      exact mul_ne_zero ht₀ hr₀
    · rw [map_mul,fiber_mul,hT,hJ]
      nth_rw 1 [heJ]
      ring
    rw [eval_mul,eval_C]
    exact mul_ne_zero ht₀ hdJ
  have hq' : (moved a b Q).natDegree=4 := by rw [moved_natDegree,hq]
  have h₀ : (fiber (moved a b Q)).natDegree≤4 := natDegree_map_le.trans hq'.le
  rw [hT,natDegree_mul (pow_ne_zero _ X_ne_zero) (fun h=>ht₀ (by rw [h,eval_zero])),
    natDegree_X_pow] at h₀
  have hw' : w=2 := by
    by_contra hh'
    exact hc (twin_line ht₀ (by omega))
  subst w
  exact Or.inr ⟨rfl,twin_extra hq' hw.low ht₀ hT h₂ h₄ hc⟩

end
section
variable {K:Type} [Field K] {Q R E A:(Polynomial K)[X]} {U:(Polynomial K)} {a b:K} {w p u k:ℕ}
set_option maxHeartbeats 1700000
set_option maxRecDepth 19000
def needleTest (Q R E:(Polynomial K)[X]) :=
  (polarDisc 4 Q)^3 * (resultant (hasseDeriv 3 Q) Q 1 4)^2 * (resultant R E 1 2)^9

theorem needle_middle (hq : Q.natDegree=4) (h₄:((4:ℕ):K)≠0)
    (hw : ExactAt (moved a b Q) w) (hk : vertical_order (moved a b Q) k) :
    («X»-C a)^needleMid w k ∣ resultant (hasseDeriv 3 Q) Q 1 4 := by
  unfold needleMid
  split
  · next h =>
    subst k
    have hx := moved_resultant (R:=hasseDeriv 3 Q) a b hq.le
    rw [center_line (e:=3) hq h₄] at hx
    rw [←xd_taylor,←hx]
    have hz := order_resultant (q:=4) (by decide : 1≤1) (center_pass (e:=3) hk) hw.low
    rwa [one_mul] at hz
  simp

theorem needle_charge (hu:u≤7) (hq : Q.natDegree=4) (hr : R.natDegree=1)
    (he:E.natDegree≤2) (hQ:Q.IsPrimitive) (hR:R.IsPrimitive)
    (h₂:(2:K)≠0) (h₄:((4:ℕ):K)≠0) (hU:U≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hD : Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) :
    («X»-C a)^(needlePrice u (decide (NeedleSite (Q*R) (Q*E) U a b u)) - 19*U.rootMultiplicity a)
      ∣ needleTest Q R E := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hQ)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hR)
  rw [moved_natDegree,hq] at hw'
  rw [moved_natDegree,hr] at hp'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=4) hw (prim_moved hQ a b) (by rw [moved_natDegree,hq])
  have h₁ : («X»-C a)^floorDisc 4 w (cordV s w) ∣ polarDisc 4 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=3) hq h₄]
    exact floor_disc hw.low hk₁
  have h₂' := needle_middle hq h₄ hw hk₁
  rw [map_mul] at hD
  have hm := exact_cut hw hD
  have hx := moved_resultant (R:=R) a b he
  rw [hr] at hx
  have h₃ : («X»-C a)^needleRes u w p ∣ resultant R E 1 2 := by
    rw [←xd_taylor,←hx]
    exact needle_result (by rw [moved_natDegree];exact he) hp.low hp' hm
  have hb := cord_live (by omega : R.natDegree≤3) hR hp hU hs (vertical_contact hc)
  rw [map_mul,moved_cast,map_mul] at hB
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  let good := NeedleSite (Q*R) (Q*E) U a b u
  have hg : good → 4≤u ∧ u≤5 := by
    rintro ⟨t,h₀,h₁,h₂,_⟩
    omega
  have hv : U.rootMultiplicity a=0 → u≤p+cordV s w := by
    intro hz
    by_contra! hn
    unfold cordV at hn
    split at hn
    · next h =>
      obtain ⟨_,hq,_⟩ := hb ⟨h,hz,by omega⟩
      omega
    omega
  have hz : w=0 → cordV s w=0 := by
    intro h
    have h₀ : s=true := by
      cases s
      · have := hk' rfl
        omega
      rfl
    simp [cordV,h₀,h]
  have hprice := needle_price hu hw' hp' hk (by unfold cordV;split <;>omega) hz
    (by omega : u-1≤U.rootMultiplicity a+(w+p)) hv good hg
  have hsum (x y:ℕ) (hx : («X»-C a)^x∣polarDisc 4 Q) (hy : («X»-C a)^y∣resultant R E 1 2) :
      («X»-C a)^(3*x+2*needleMid w (cordV s w)+9*y)∣needleTest Q R E := by
    rw [mul_comm 3,mul_comm 2,mul_comm 9,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hx 3)
      (pow_dvd_pow_of_dvd h₂' 2)) (pow_dvd_pow_of_dvd hy 9)
  change («X»-C a)^(needlePrice u (decide good)-19*U.rootMultiplicity a) ∣ needleTest Q R E
  unfold needleBase at hprice
  split at hprice
  · next h =>
    obtain ⟨hpin,hbad⟩ := h
    have hh := hpin
    obtain ⟨h₀,h₄',h₅,h₆,h₇,h₈⟩ := hh
    have hs' : s=true := by unfold cordV at h₇;split at h₇ <;>omega
    rw [h₇] at hpin
    have hₐ := needle_fail hq he h₂ h₄ hpin (hs hs') hp hm hbad
    rw [h₇,h₈] at hprice
    simp only [needleRes,if_true,show u-w-2=0 by omega,zero_mul,mul_zero,add_zero] at hprice
    rcases hₐ with hₐ | ⟨hₐ,hₐ'⟩
    · have hd : («X»-C a)^1∣resultant R E 1 2 := by rw [←xd_taylor,←hx,pow_one];exact hₐ
      refine dvd_trans (pow_dvd_pow _ ?_) (hsum _ _ h₁ hd)
      rw [h₇]
      unfold needleBonus at hprice
      split at hprice <;> omega
    have hd : («X»-C a)^3∣polarDisc 4 Q := by rw [←xd_taylor,←polarDisc_moved a b (e:=3) hq h₄];exact hₐ'
    refine dvd_trans (pow_dvd_pow _ ?_) (hsum _ _ hd h₃)
    rw [h₇,hₐ]
    rw [hₐ] at hprice
    norm_num [needleBonus,floorDisc] at hprice
    omega
  exact dvd_trans (pow_dvd_pow _ (by omega)) (hsum _ _ h₁ h₃)

end
section
variable {K:Type} [Field K] {Q R E A:(Polynomial K)[X]} {U F G:(Polynomial K)} {N H:ℕ}
    {ι : Type} {I : Finset ι} {site value : ι→K} {μ : ι→ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
theorem needle_total (hq : Q.natDegree=4) (hr : R.natDegree=1)
    (hQ:Q.IsPrimitive) (hR:R.IsPrimitive) (hirr:Irreducible Q)
    (h₂:(2:K)≠0) (h₄:((4:ℕ):K)≠0) (hU:F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 6*N≤H)
    (hD : weighted (Q*E) N (H+G.natDegree))
    (hn : Q*E≠0) (hl : (Q*E).natDegree≤6)
    (hrel : IsRelPrime R E) (hdisc : polarDisc 4 Q≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree) :
    needleBill I μ (fun i=>NeedleSite (Q*R) (Q*E) (F*G) (site i) (value i) (μ i)) H N := by
  have hq₀ := left_ne_zero_of_mul hn
  have he₀ := right_ne_zero_of_mul hn
  have hr₀ := ne_zero_of_natDegree_gt (by omega : 0<R.natDegree)
  rw [natDegree_mul hq₀ he₀,hq] at hl
  have he : E.natDegree≤2 := by omega
  have h₁ := crest_weighted_iff.mpr hB
  have h₀ := crest_weighted_iff.mpr hD
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ he₀] at h₀
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hq] at hx
  rw [hr] at hy
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have hwQ := crest_weighted_iff.mp hx.le
  have hwR := crest_weighted_iff.mp hy.le
  have hwE : weighted E N (2*N+(z+G.natDegree-x)) := by
    apply crest_weighted_iff.mp
    omega
  have hL := center_line (e:=3) hq h₄
  have hrel' : IsRelPrime Q (hasseDeriv 3 Q) := by
    apply hirr.isRelPrime_iff_not_dvd.mpr
    intro hd
    have hh := natDegree_le_of_dvd hd (ne_zero_of_natDegree_gt (by omega : 0<(hasseDeriv 3 Q).natDegree))
    omega
  have hv := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) he hrel
  have hv' := Koala29.Contact.resultant_ne_of_isRelPrime
    (by omega : 0<(hasseDeriv 3 Q).natDegree) hq.le hrel'.symm
  rw [hr] at hv
  rw [hL] at hv'
  have hn' : needleTest Q R E≠0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hv')) (pow_ne_zero _ hv)
  let v (i : ι) := needlePrice (μ i) (decide (NeedleSite (Q*R) (Q*E) (F*G) (site i) (value i) (μ i)))
  let t (i : ι) := 19*(F*G).rootMultiplicity (site i)
  have ht : (∑i∈I,(v i-t i)) ≤ (needleTest Q R E).natDegree :=
    charge_length hn' hi (fun i h => needle_charge (hμ i h) hq hr he hQ hR h₂ h₄ hU
      (hc i h).2.1 (hc i h).2.2 (hm i h))
  rw [needleTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hv'))
    (pow_ne_zero _ hv),natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hv'),
    natDegree_pow,natDegree_pow,natDegree_pow] at ht
  have h₅ := degree_resultant hwR hwE
  have h₆ : (polarDisc 4 Q).natDegree≤3*(4*N+2*x) := polarDisc_height (e:=3) hwQ
  have h₇ := degree_resultant (center_weight (e:=3) hwQ) hwQ
  have h₈ : ∑i∈I,v i ≤ (∑i∈I,(v i-t i))+19*F.natDegree := by
    refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left 19 hS) _)
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun i _=>by unfold t;omega
  change (∑i∈I,v i)+28*(6*N)≤62*N+28*H
  omega

end
end
section
open QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
variable {k : Type} [Field k] {P₀ : k[X][X]} {e d N : ℕ}
    {U : (Frozen k)[X]} {F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem needle_normal [Infinite k]
    (ha : (polar k A).natDegree≤d)
    (hB : polar k B=C (F.map (Aster71.Plane.Cramer.incl k)*U)*fixedPlane k P₀)
    (e N : ℕ)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    ∃ σ : Frozen k→+*Frozen k,Forward σ ∧ ∃ E : (Frozen k)[X],
      let «Z» := swing σ U (polar k A)
      «Z»*C E=angular k A B e ∧ «Z».natDegree≤d ∧
      weighted «Z» N (altitude N (law A B)+U.natDegree) ∧
      ∀ i∈I,Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) «Z») (μ i) := by
  obtain ⟨σ,hσ,hm⟩ := nudge_lift k
  unfold swing
  refine ⟨σ,⟨hσ,hm⟩,F.map (Aster71.Plane.Cramer.incl k)*(fixedPlane k P₀).coeff e,?_,?_,
    wedge_weight σ U (numerator_weight A B N),?_⟩
  · have hv : (mapRingHom σ) (F.map (Aster71.Plane.Cramer.incl k)*U)=F.map (Aster71.Plane.Cramer.incl k)*U.map σ := by
      change (F.map (Aster71.Plane.Cramer.incl k)*U).map σ=_
      rw [Polynomial.map_mul,fixed_map hσ]
    rw [angular,hm A,← hm B,hB,Polynomial.map_mul,map_C,fixed_plane_map hσ,hv,
      coeff_C_mul,coeff_C_mul,map_mul,map_mul,map_mul,map_mul,map_mul]
    ring
  · exact (natDegree_sub_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
      ((natDegree_C_mul_le ..).trans ha))
  intro i hi
  by_cases h₀ : μ i=0
  · rw [h₀]
    exact ordinary_zero _
  have hx := (center_contact_pow (ht i hi)).2.2 (by omega)
  rw [hB,show μ i-1+2=μ i+1 by omega] at hx
  exact axis_moved (hσ _) (hσ _) (fixed_plane_map hσ _) (fixed_map hσ _) hx
theorem needle_polar [Infinite k] [CharP k 2130706433] (N:ℕ)
    {Q R : (Frozen k)[X][X]}
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hs : fixedPlane k P₀=Q*R) (hq : Q.natDegree=4) (hirr : Irreducible Q)
    (h₀ : Q∣angular k A B 5) (h₁ : IsRelPrime R (angular k A B 5))
    (hB : polar k B=C (F.map (Aster71.Plane.Cramer.incl k)*U)*fixedPlane k P₀) (hU:F.map (Aster71.Plane.Cramer.incl k)*U≠0)
    (hu : ∀a:k,U.eval (Aster71.Plane.Cramer.incl k a)≠0)
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (ha : (polar k A).natDegree≤6) (hH : 6*N≤altitude N (law A B))
    (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    ∃ σ:Frozen k→+*Frozen k,Forward σ ∧ needleBill I μ
      (fun i=> NeedleSite (fixedPlane k P₀) (swing σ U (polar k A)) (F.map (Aster71.Plane.Cramer.incl k)*U)
        (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i)) (altitude N (law A B)) N := by
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  rw [hs] at hpn hp
  have hr : R.natDegree=1 := by
    rw [natDegree_mul (left_ne_zero_of_mul hpn) (right_ne_zero_of_mul hpn)] at hp
    omega
  have hk' : IsRelPrime Q Q.derivative := by rw [hs,mul_comm Q R] at hk;exact relay_simple hk
  have h₄ : ((4:ℕ):Frozen k)≠0 := small_degree Dp Dp
  have h₂ : (2:Frozen k)≠0 := by simpa using small_degree (k:=k) (e:=2) Dp Dp
  obtain ⟨hfq,hdisc,_⟩ := simple_axis Dp hq h₄ hk'
  have hfr : R.IsPrimitive := fun f hv=>hf _ (hv.trans (by rw [hs];exact dvd_mul_left R Q))
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hs] at hc hw
  have hS := scalar_places hU hi (fun i _=>hu _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hS
  obtain ⟨σ,hσ,V,hz,hZ,hW,hM⟩ := needle_normal ha hB 5 N ht
  obtain ⟨E,hE,hn,hrel⟩ := extract_angle hfq (by omega : 0<R.natDegree) hz h₀ h₁
  refine ⟨σ,hσ,?_⟩
  rw [hs,hE]
  rw [hE] at hZ hW hM
  exact needle_total hq hr hfq hfr hirr h₂ h₄ hU hw hH hW hn hZ hrel hdisc hi' hμ hc hM hS

end
end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze Cramer Cramer.Sieve
open MvPolynomial (degreeOf)
open scoped Classical
section
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
    {A B : Form k} {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {μ : α→ℕ}
local notation "pc" => Polynomial.C
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000
private theorem needle_step {ι κ : Type} (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k)
    (F : Aster71.Plane.Cramer.Poly k) (δ D B L : ℕ) (I : Finset κ) (site value : κ→k) (μ : κ→ℕ)
    (N A M : ℕ) (n : κ → ℕ) (hm : ∀ i∈I,n i≤M) (hd : δ≤D) (hb : 1≤B) (hl : 1≤L) (hf : F≠0)
    (hδ : MvPolynomial.weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=1) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬MvPolynomial.C («X»-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hs : Set.InjOn site ↑I) (hdeg : ∀ z∈Γ,(g z).natDegree ≤ N)
    (hit : ∀ z∈Γ, A ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i),n i)
    (hv : ∀ z∈Γ,MvPolynomial.eval ![g z,(g z).derivative,pc (S z),pc (T z)] F=0)
    (hvan : ∀ G : Aster71.Plane.Cramer.Poly k, (∀ u∈G.support,u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) →
      (∀ z∈Γ,MvPolynomial.eval ![g z,(g z).derivative,pc (S z),pc (T z)] G=0) → F ∣ G) (h₁ : B-1≤D-δ) (h₂ : B≤D) :
    altitude N F * Aster71.Plane.Cramer.cells (D-δ) (B-1) (L-1) +
      N * degrees (D-δ) (B-1) (L-1) +
      A * (Aster71.Plane.Cramer.cells D B L - Aster71.Plane.Cramer.cells (D-δ) (B-1) (L-1)) +
      (∑ i∈I, toll (D-δ) (B-1) (L-1) (n i-μ i)) ≤
      N * degrees D B L + (∑i∈I,toll D B L (n i)) := by
  have he := step_charge Γ g S T F δ D B L I site value μ N A M n hm hd hb hl hf
    hδ hV hS hT hμ hs hdeg hit hv hvan
  simp only [card_formula D B L h₂,card_formula _ _ (L-1) h₁,weight_formula D B L h₂,
    weight_formula _ _ (L-1) h₁,price_formula D B L _ h₂,price_formula _ _ (L-1) _ h₁] at he
  exact he

theorem Firm.no_needle (h : Firm Γ g S T I site value A B)
    (hδ : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (d : Data Γ g S T I site value (law A B) 6 1 132162 μ)
    (hμ : ∀i∈I,μ i≤7) (good:α→Prop)
    (hg : ∀i∈I,good i → 4≤μ i ∧ μ i≤5)
    (hh : ∀i∈I,good i → (Γ.filter fun z=>(g z).eval (site i) ≠ value i).card ≤ 2*(2*194310)^2*851)
    (hb : Tensor.needleBill I μ good (altitude 132162 (law A B)) 132162) : False := by
  obtain ⟨Δ,hs,hc,ht⟩ := Tensor.gather I good (fun z i=>(g z).eval (site i)=value i)
    (2*(2*194310)^2*851) hh h.hits
  have hcut : Cuts Δ g S T (law A B) 875 295 9800 := by
    apply Cramer.mixed_force h.size
      (fun z hz=>le_trans (by decide : 178304≤178305) (h.hits z (hs hz))) h.sites
      (h.inj.mono fun _ hz=>hs hz) (fun z hz=>h.degrees z (hs hz)) S T A B 6 h.num.2 h.den.2
      (by omega) (by omega) (fun z hz=>h.equation z (hs hz)) (fun z hz=>h.reg z (hs hz))
      h.live h.reduced 875 295 9800
    have := h.large
    omega
  have he := needle_step Δ g S T (law A B) 6 875 295 9800 I site value μ 132162
    (617*178305+311*(I.filter good).card) 957 (fun i=>if good i then 957 else 617)
    (fun i _=>by split <;> decide) Dp Dp Dp d.ne d.weight
    d.velocity d.fst d.snd d.upper d.inj (fun z hz=>d.height z (hs hz)) ht
    (fun z hz=>d.zero z (hs hz)) hcut
    Dp Dp
  exact Tensor.needle_quota h.size hμ hg hb he

end
section
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k}
    {P₀ : k[X][X]} {U : (Frozen k)[X]}
set_option maxHeartbeats 2300000
set_option maxRecDepth 24500
theorem Firm.no_angle_four_six (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=5) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : fourAngle (fixedPlane k P₀) (angular k A B 5)) : False := by
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hb : (polar k B).natDegree+1=6 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU),
      natDegree_C,zero_add,hp]
  have hv : (fixedPlane k P₀ : (Frozen k)[X][X]) ∣ (polar k B : (Frozen k)[X][X]) := by
    rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hk := h.simple_all hd Dp Dp hb hv hf
  obtain ⟨Q,R,hs,hq,h₀,h₁⟩ := Tensor.split_quantity hk hn
  by_cases hi : Irreducible Q
  · have hu := C_ne_zero.mp (left_ne_zero_of_mul hU)
    obtain ⟨F,G,rfl,hg⟩ := Tensor.extract_constants U hu
    obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
    have hcap := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
      (fun i _ => (hμ i).1)).2
    have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
    have hh := (resultant_altitude h.live hd 132162).2
    have hw := (polar_weights A B 132162).2
    obtain ⟨σ,hσ,hbill⟩ := Tensor.needle_polar (I:=I) (value:=value) (μ:=μ) 132162
      hp hf hs hq hi h₀ h₁ hB hu hg hk ha hh hw h.sites hcap (fun i _=>(hμ i).1)
    refine h.no_needle hd (h.sieve_data hd hμ).1 hcap _ ?_ ?_ hbill
    · rintro i _ ⟨w,hl,hr,he,_⟩
      omega
    intro i _ hx
    exact h.miss_swing (by omega) (by omega) hB hu hσ (hμ i).1 hx
  exact h.no_angle_weft (e:=5) hd hp hf hB hs h₀ h₁ (Or.inr ⟨rfl,by omega,by omega,hi⟩)

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

def tally (m:Fin 4→₀ℕ) := m 1+2*m 2+3*m 3
def Bound (J:Terrain R) (n:ℕ) := ∀m∈J.support,tally m≤n

theorem Size.bound (h:Size D) : Bound D 7 := by
  intro m hm
  have he : Finsupp.weight Fin.val m ≤7 :=
    (Finset.le_sup (f:=Finsupp.weight Fin.val) hm).trans h.weight
  rw [Finsupp.weight_eq_sum] at he
  simp [Fin.sum_univ_succ,smul_eq_mul] at he
  unfold tally;omega

theorem Bound.weaken (h:Bound D n) (he:n≤d) : Bound D d := fun _ hm=>(h _ hm).trans he

theorem Bound.constant (a:R) (n:ℕ) : Bound (C a) n := by
  intro m hm
  by_cases ha:a=0
  · simp [ha] at hm
  · simp [support_C,ha] at hm
    subst m
    simp [tally]

theorem Bound.zero (n:ℕ) : Bound (0:Terrain R) n := by simpa using Bound.constant (0:R) n

theorem Bound.var [Nontrivial R] (i:Fin 4) : Bound («X» i:Terrain R) i.val := by
  intro m hm
  rw [support_X,mem_singleton] at hm
  subst m
  fin_cases i <;> simp [tally,Finsupp.single_apply]

theorem Bound.add (h:Bound D n) (g:Bound J n) : Bound (D+J) n := by
  intro m hm
  rcases mem_union.mp (support_add hm) with he|he
  · exact h _ he
  exact g _ he

theorem Bound.mul (h:Bound D n) (g:Bound J d) : Bound (D*J) (n+d) := by
  intro m hm
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  have ht := h _ ha
  have hs := g _ hb
  simp only [tally,Finsupp.add_apply] at *
  omega

theorem Bound.scale (a:R) (h:Bound D n) : Bound (C a*D) n := by
  simpa using (Bound.constant a 0).mul h

theorem Bound.sub (h:Bound D n) (g:Bound J n) : Bound (D-J) n := by
  simpa [sub_eq_add_neg] using h.add (g.scale (-1))

theorem Bound.pow (h:Bound D n) (m:ℕ) : Bound (D^m) (n*m) := by
  induction m with
  | zero => simpa using Bound.constant (1:R) 0
  | succ m ih => rw [pow_succ,Nat.mul_succ];exact ih.mul h

theorem Bound.sum {β:Type} {I:Finset β} {f:β→Terrain R}
    (h:∀i∈I,Bound (f i) n) : Bound (∑ i∈I,f i) n := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty];exact .zero _
  | @insert a I ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun i hi=>h i (mem_insert_of_mem hi)))

theorem Bound.compose {U V W:Terrain R} (h:Bound D 7) (c:R)
    (hU:Bound U 1) (hV:Bound V 2) (hW:Bound W 3) :
    Bound (eval₂Hom C ![C c,U,V,W] D) 7 := by
  rw [D.as_sum,map_sum]
  apply Bound.sum
  intro m hm
  rw [eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
  exact ((((((Bound.constant _ 0).pow _).mul (hU.pow _)).mul (hV.pow _)).mul
    (hW.pow _)).scale _).weaken (by simpa [tally] using h _ hm)

end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

def haze (D:Terrain R) (f:R→+*T₀) (a b c r:T₀) :=
  ∑ m∈D.support,f (D.coeff m)*b^(m 1)*c^(m 2)*r^(m 3)*a^(7-tally m)

theorem map_haze (f:R→+*T₀) {S:Type} [CommRing S] (g:T₀→+*S) (a b c r:T₀) :
    g (haze D f a b c r) = haze D (g.comp f) (g a) (g b) (g c) (g r) := by
  simp only [haze,map_sum,map_mul,map_pow,RingHom.comp_apply]

theorem haze_run (f:R→+*T₀) (h:Bound D 7) (a b c r:T₀) :
    haze D f a (a*b) (a^2*c) (a^3*r) =
      a^7 * eval₂Hom f ![1,b,c,r] D := by
  unfold haze
  conv_rhs => rw [D.as_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro m hm
  have he:=h _ hm
  conv_rhs => lhs; rw [←Nat.add_sub_of_le he]
  rw [eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
  simp only [tally,show ![1,b,c,r] 0=1 from rfl,show ![1,b,c,r] 1=b from rfl,
    show ![1,b,c,r] 2=c from rfl,show ![1,b,c,r] 3=r from rfl,one_pow,mul_pow]
  ring

theorem haze_diff (f:R→+*T₀) (h:Bound D 7) (a b c r t:T₀) :
    t^2 ∣ haze D f a b c (r+2*t)-2*haze D f a b c (r+t)+haze D f a b c r := by
  simp only [haze,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply Finset.dvd_sum
  intro m hm
  have he:=h _ hm
  unfold tally at he
  rcases (show m 3=0 ∨ m 3=1 ∨ m 3=2 by omega) with e|e|e
  · refine ⟨0,?_⟩;rw [e];ring
  · refine ⟨0,?_⟩;rw [e];ring
  · refine ⟨2*f (D.coeff m)*b^(m 1)*c^(m 2)*a^(7-tally m),?_⟩;rw [e];ring


end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

def side (m:Fin 4→₀ℕ) := m 1+2-m 3
def tier (m:Fin 4→₀ℕ) := m 2+2*m 3
def band (D:Terrain R) (f:R→+*T₀) (n:ℕ) (b e:T₀) :=
  ∑ m∈D.support, if tally m=n then
    f (D.coeff m)*b^side m*e^(m 2)*(2*e^2)^(m 3) else 0
def slope (D:Terrain R) (f:R→+*T₀) (b e:T₀) :=
  ∑ m∈D.support, if tally m=7 then
    f (D.coeff m)*b^side m*e^(m 2)*(m 3:T₀)*(2*e^2)^(m 3-1) else 0

variable {«Y»:Type} [CommRing «Y»]
theorem map_band (f:R→+*T₀) (g:T₀→+*«Y») (b e:T₀) (n:ℕ) :
    g (band D f n b e)=band D (g.comp f) n (g b) (g e) := by
  simp only [band,map_sum,apply_ite g,map_mul,map_pow,map_zero,map_ofNat,RingHom.comp_apply]
theorem map_slope (f:R→+*T₀) (g:T₀→+*«Y») (b e:T₀) :
    g (slope D f b e)=slope D (g.comp f) (g b) (g e) := by
  simp only [slope,map_sum,apply_ite g,map_mul,map_pow,map_zero,map_ofNat,map_natCast,RingHom.comp_apply]

private theorem split_tip {a x y z:R} {j:ℕ} (h:j≤2) :
    a^2 ∣ x*(y+a*z)^j-(x*y^j+a*(z*(x*(j:R)*y^(j-1)))) := by
  interval_cases j
  · refine ⟨0,?_⟩;norm_num
  · refine ⟨0,?_⟩;push_cast;ring
  · refine ⟨x*z^2,?_⟩;push_cast;ring

private theorem split_base {a x y z:R} {j:ℕ} (h:j≤2) :
    a^2 ∣ x*(y+a*z)^j*a-a*(x*y^j) := by
  interval_cases j
  · refine ⟨0,?_⟩;ring
  · refine ⟨x*z,?_⟩;ring
  · refine ⟨x*(2*y*z+a*z^2),?_⟩;ring

theorem band_split (h:Bound D 7) (f:R→+*T₀) {a b e g t:T₀} (hg:b*g=2*e^2+a*t) :
    a^2 ∣ b^2*haze D f a b e g-(band D f 7 b e+a*(band D f 6 b e+t*slope D f b e)) := by
  simp only [haze,band,slope,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply Finset.dvd_sum
  intro m hm
  have hl:=h _ hm
  have hj:m 3≤2 := by unfold tally at hl;omega
  have hi : side m + m 3 = m 1+2 := by unfold side;omega
  have he : b^2*(f (D.coeff m)*b^(m 1)*e^(m 2)*g^(m 3)*a^(7-tally m)) =
      f (D.coeff m)*b^side m*e^(m 2)*(2*e^2+a*t)^(m 3)*a^(7-tally m) := by
    rw [← hg,mul_pow]
    have hb : b^side m*b^(m 3)=b^(m 1)*b^2 := by rw [← pow_add,hi,pow_add]
    linear_combination -f (D.coeff m)*e^(m 2)*g^(m 3)*a^(7-tally m)*hb
  rw [he]
  by_cases h7:tally m=7
  · have h6:tally m≠6:=by omega
    simp only [h7,if_true,show (7:ℕ)≠6 by decide,if_false,Nat.sub_self,pow_zero,mul_one,zero_add]
    exact split_tip hj
  by_cases h6:tally m=6
  · simp only [h6,show (6:ℕ)≠7 by decide,if_false,if_true,mul_zero,add_zero,zero_add,
      show 7-6=1 from rfl,pow_one]
    exact split_base hj
  simp only [h6,h7,if_false,mul_zero,add_zero,sub_zero]
  exact dvd_mul_of_dvd_right (pow_dvd_pow a (by omega)) _

end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

theorem band_up (f:R→+*T₀) (h:Bound D 7) (b e s:T₀) :
    band D f 7 (s*b) (s^2*e) = s^9*band D f 7 b e := by
  simp only [band,mul_sum]
  apply sum_congr rfl
  intro m hm
  split
  next hh =>
    have he : side m+2*m 2+4*m 3=9 := by unfold side;unfold tally at hh;omega
    conv_rhs => lhs; rw [←he,pow_add,pow_add,pow_mul,pow_mul]
    simp only [mul_pow]
    ring
  next => rw [mul_zero]

theorem band_all (f:R→+*K) (h:Bound D 7) {b₀:K} (hb:b₀≠0)
    (hs:∀e:K,band D f 7 b₀ e=0) (b e:K) : band D f 7 b e=0 := by
  by_cases hn:b=0
  · subst b
    refine sum_eq_zero fun m hm=>?_
    split
    next hh =>
      have hi:side m≠0:=by unfold side;unfold tally at hh;omega
      rw [zero_pow hi,mul_zero,zero_mul,zero_mul]
    rfl
  let s:=b/b₀
  have hz : s≠0:=div_ne_zero hn hb
  have he:=band_up f h b₀ (e/s^2) s
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hz),hs,mul_zero,show s*b₀=b from div_mul_cancel₀ _ hb] at he
  exact he

theorem band_poly [Infinite K] (f:R→+*K) (h:Bound D 7) {b₀:K} (hb:b₀≠0)
    (hs:∀e:K,band D f 7 b₀ e=0) (b e:Polynomial K) :
    band D (Polynomial.C.comp f) 7 b e=0 := by
  apply Polynomial.funext
  intro x
  change Polynomial.evalRingHom x _=Polynomial.evalRingHom x 0
  have he : (Polynomial.evalRingHom x).comp (Polynomial.C.comp f)=f := by
    ext; simp
  rw [map_band,he,band_all f h hb hs,map_zero]

end Coal
end
end
section
set_option maxHeartbeats 260000
set_option maxRecDepth 14000
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

section
open Polynomial
local notation "X₀" => Polynomial.X
local notation "C₀" => Polynomial.C

private theorem band_bit (x b:K) (m:Fin 4→₀ℕ) :
    (C₀ x*C₀ b^side m*X₀^(m 2)*(2*X₀^2)^(m 3)).coeff 4 =
      if tier m=4 then x*b^side m*2^(m 3) else 0 := by
  have he : C₀ x*C₀ b^side m*X₀^(m 2)*(2*X₀^2)^(m 3) =
      C₀ (x*b^side m*2^(m 3))*X₀^tier m := by
    simp only [tier,pow_add,pow_mul,map_mul,map_pow,map_ofNat,mul_pow]
    ring
  rw [he,coeff_C_mul_X_pow]
  split_ifs <;> first | rfl | omega

private theorem slope_bit (x b:K) (m:Fin 4→₀ℕ) :
    (C₀ x*C₀ b^side m*X₀^(m 2)*(m 3:Polynomial K)*(2*X₀^2)^(m 3-1)).coeff 2 =
      if tier m=4 then x*b^side m*(m 3:K)*2^(m 3-1) else 0 := by
  by_cases hz:m 3=0
  · simp [hz]
  have he : C₀ x*C₀ b^side m*X₀^(m 2)*(m 3:Polynomial K)*(2*X₀^2)^(m 3-1) =
      C₀ (x*b^side m*(m 3:K)*2^(m 3-1))*X₀^(m 2+2*(m 3-1)) := by
    simp only [pow_add,pow_mul,map_mul,map_pow,map_ofNat,map_natCast,mul_pow]
    ring
  rw [he,coeff_C_mul_X_pow]
  unfold tier
  split_ifs <;> first | rfl | omega

theorem band_four (f:R→+*K) (n:ℕ) (b:K) :
    (band D (Polynomial.C.comp f) n (C₀ b) X₀).coeff 4 =
      ∑ m∈D.support, if tally m=n then
        (if tier m=4 then f (D.coeff m)*b^side m*2^(m 3) else 0) else 0 := by
  rw [band,Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro m _
  split
  · exact band_bit (f (D.coeff m)) b m
  simp

theorem slope_two (f:R→+*K) (b:K) :
    (slope D (Polynomial.C.comp f) (C₀ b) X₀).coeff 2 =
      ∑ m∈D.support,if tally m=7 then
        (if tier m=4 then f (D.coeff m)*b^side m*(m 3:K)*2^(m 3-1) else 0) else 0 := by
  rw [slope,Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro m _
  split
  · exact slope_bit (f (D.coeff m)) b m
  simp

end
end Coal
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

def flash (D:Terrain R) (y v w:R) := eval ![y,v,w] ((endAxis D).coeff 2)

theorem flash_run {D:Terrain K} (h:degreeOf 3 D≤2) (y v w u r:K) :
    eval ![y,v,w,u+2*r] D-2*eval ![y,v,w,u+r] D+eval ![y,v,w,u] D =
      2*r^2*flash D y v w := by
  have he (z:K) : eval ![y,v,w,z] D =
      eval ![y,v,w] ((endAxis D).coeff 0)+eval ![y,v,w] ((endAxis D).coeff 1)*z+
      eval ![y,v,w] ((endAxis D).coeff 2)*z^2 := by
    have hn:(endAxis D).natDegree<3 := by rw [endAxis_degree];omega
    change eval₂Hom (RingHom.id K) ![y,v,w,z] D=_
    rw [← endAxis_run,Polynomial.eval₂_eq_sum_range' _ hn]
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_one,pow_zero,mul_one]
    rfl
  rw [he,he,he,flash]
  ring

theorem pick_flash [Infinite K] {D:Terrain K} (hd:degreeOf 3 D=2)
    (E:Finset K) : ∃ y v w:K,y∉E ∧ flash D y v w≠0 := by
  have hn : (endAxis D).natDegree=2 := (endAxis_degree _).trans hd
  have hc : (endAxis D).coeff 2≠0 := by
    rw [← hn,← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (show 0<(endAxis D).natDegree by omega))
  by_contra! he
  let «Z» : Fin 3→Set K := fun _=>(↑E:Set K)ᶜ
  apply hc
  apply MvPolynomial.funext_set «Z» (fun _=>E.finite_toSet.infinite_compl)
  intro a ha
  have h : ![a 0,a 1,a 2]=a := by ext i;fin_cases i <;> rfl
  rw [map_zero,← h]
  exact he _ _ _ (ha 0 (Set.mem_univ _))

end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

structure Leaf (R:Type) where
  c:R
  x:R
  y:R
  xx:R
  xy:R
  yy:R

def Leaf.map (f:R→+*T₀) (a:Leaf R) : Leaf T₀ :=
  ⟨f a.c,f a.x,f a.y,f a.xx,f a.xy,f a.yy⟩
def Leaf.one (a:Leaf R) (v:R) := a.x+a.y*v
def Leaf.two (a:Leaf R) (v w:R) := a.xx+2*a.xy*v+a.yy*v^2+a.y*w
structure Patch (R:Type) where
  E:Leaf R
  G:Leaf R
  B:Leaf R

namespace Patch
def map (f:R→+*T₀) (a:Patch R) : Patch T₀ :=
  ⟨a.E.map f,a.G.map f,a.B.map f⟩

variable (a:Patch R)
def lin (v:R) := a.E.c*v-a.B.c
def dot (v w:R) := a.E.one v*v+a.E.c*w-a.B.one v
def ddot (v w u:R) := a.E.two v w*v+2*a.E.one v*w+a.E.c*u-a.B.two v w
def Fits (v w u b r q:R) : Prop :=
  a.lin v=a.G.c*b ∧ a.dot v w=a.G.one v*b+a.G.c*r ∧
  a.ddot v w u=a.G.two v w*b+2*a.G.one v*r+a.G.c*q
def first (v w:R) := a.dot v w*a.G.c-a.lin v*a.G.one v
def second (v w u:R) :=
  a.ddot v w u*a.G.c^2-a.lin v*a.G.two v w*a.G.c-2*a.G.one v*a.first v w

theorem fits_of (a:Patch K) (v w u:K) (hg:a.G.c≠0) :
    a.Fits v w u (a.lin v / a.G.c) (a.first v w/a.G.c^2) (a.second v w u/a.G.c^3) := by
  refine ⟨(mul_div_cancel₀ _ hg).symm,?_,?_⟩
  · rw [first];field_simp;ring
  · rw [second];unfold first;field_simp;ring

theorem unique (a:Patch K) (v w u b r q:K) (hg:a.G.c≠0) (h:a.Fits v w u b r q) :
    a.lin v=a.G.c*b ∧ a.first v w=a.G.c^2*r ∧ a.second v w u=a.G.c^3*q := by
  have he : a.first v w=a.G.c^2*r := by rw [first,h.2.1,h.1];ring
  refine ⟨h.1,he,?_⟩
  rw [second,h.2.2,h.1,he];ring


def advance (b i:R) := i*(a.B.c+a.G.c*b)
def speed (v b r i:R) := i*(a.B.one v+a.G.one v*b+a.G.c*r-a.E.one v*v)
def accel (v w b r q i:R) :=
  i*(a.B.two v w+a.G.two v w*b+2*a.G.one v*r+a.G.c*q-a.E.two v w*v-2*a.E.one v*w)

theorem advance_fit (a:Patch K) {v w u b r q:K} (he:a.E.c≠0) :
    a.Fits v w u b r q ↔ v=a.advance b a.E.c⁻¹ ∧ w=a.speed v b r a.E.c⁻¹ ∧
      u=a.accel v w b r q a.E.c⁻¹ := by
  simp only [Fits,lin,dot,ddot,advance,speed,accel,← div_eq_inv_mul,eq_div_iff he]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨by linear_combination h1,by linear_combination h2,by linear_combination h3⟩
  rintro ⟨h1,h2,h3⟩
  exact ⟨by linear_combination h1,by linear_combination h2,by linear_combination h3⟩

end Patch
end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

theorem one_bound {V:Terrain R} (h:Bound V 1) (a:Leaf R) :
    Bound ((a.map C).one V) 1 :=
  (Bound.constant _ 1).add (h.scale _)

theorem two_bound {V W:Terrain R} (h:Bound V 1) (g:Bound W 2) (a:Leaf R) :
    Bound ((a.map C).two V W) 2 := by
  unfold Leaf.two Leaf.map
  dsimp only
  rw [show (2:Terrain R)=C 2 by rw [map_ofNat],←map_mul]
  exact (((Bound.constant _ 2).add ((h.scale _).weaken Dp)).add
    ((h.pow 2).scale _)).add (g.scale _)

namespace Patch
variable (a:Patch K)
def front : Terrain K := (a.map C).advance («X» 1) (C a.E.c⁻¹)
def middle : Terrain K := (a.map C).speed a.front («X» 1) («X» 2) (C a.E.c⁻¹)
def back : Terrain K := (a.map C).accel a.front a.middle («X» 1) («X» 2) («X» 3) (C a.E.c⁻¹)

theorem front_bound : Bound a.front 1 :=
  ((Bound.constant _ 1).add ((Bound.var 1).scale _)).scale _

theorem middle_bound : Bound a.middle 2 := by
  have h:=a.front_bound
  exact (((((one_bound h a.B).weaken (by decide : 1≤2)).add
    ((one_bound h a.G).mul (.var 1))).add ((Bound.var 2).scale _)).sub
      ((one_bound h a.E).mul h)).scale _

theorem back_bound : Bound a.back 3 := by
  have h:=a.front_bound
  have g:=a.middle_bound
  unfold back accel
  rw [show (2:Terrain K)=C 2 by rw [map_ofNat]]
  exact (((((((two_bound h g a.B).weaken (by decide : 2≤3)).add
    ((two_bound h g a.G).mul (.var 1))).add
    (((one_bound h a.G).scale _).mul (.var 2))).add ((Bound.var 3).scale _)).sub
    ((two_bound h g a.E).mul h)).sub (((one_bound h a.E).scale _).mul g)).scale _

def canopy (y:K) (D:Terrain K) :=
  eval₂Hom C ![C y,a.front,a.middle,a.back] D

theorem canopy_bound (y:K) {D:Terrain K} (hd:Bound D 7) : Bound (a.canopy y D) 7 :=
  hd.compose _ a.front_bound a.middle_bound a.back_bound

theorem canopy_run (ψ:K→+*L) (y:K) (D:Terrain K) (b r q:L) :
    let c:=a.map ψ
    let v:=c.advance b (ψ a.E.c⁻¹)
    let w:=c.speed v b r (ψ a.E.c⁻¹)
    eval₂Hom ψ ![1,b,r,q] (a.canopy y D) =
      eval₂Hom ψ ![ψ y,v,w,c.accel v w b r q (ψ a.E.c⁻¹)] D := by
  let h := eval₂Hom ψ ![1,b,r,q]
  let e := eval₂Hom C ![C y,a.front,a.middle,a.back]
  let c:=a.map ψ
  let v:=c.advance b (ψ a.E.c⁻¹)
  let w:=c.speed v b r (ψ a.E.c⁻¹)
  have hf : h a.front=v := by simp [h,v,c,front,advance,map,Leaf.map]
  have hm : h a.middle=w := by
    simp only [middle,speed,Leaf.one,map_add,map_mul,map_sub,hf]
    simp [h,w,c,speed,Leaf.one,map,Leaf.map]
  have hb : h a.back=c.accel v w b r q (ψ a.E.c⁻¹) := by
    simp only [back,accel,Leaf.one,Leaf.two,map_add,map_sub,map_mul,map_pow,hf,hm]
    simp [h,c,accel,Leaf.one,Leaf.two,map,Leaf.map]
  suffices h.comp e=eval₂Hom ψ ![ψ y,v,w,c.accel v w b r q (ψ a.E.c⁻¹)] from
    DFunLike.congr_fun this D
  apply MvPolynomial.ringHom_ext
  · intro x; simp [h,e]
  intro i
  rw [RingHom.comp_apply,eval₂Hom_X']
  rw [eval₂Hom_X']
  fin_cases i
  · exact eval₂Hom_C ..
  · exact hf
  · exact hm
  exact hb
end Patch
end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

def Tops (D:Terrain R) := ∃ b r:R,
  eval ![1,b,r,2] D-2*eval ![1,b,r,1] D+eval ![1,b,r,0] D ≠0

namespace Patch

theorem canopy_fit {a:Patch K} (ψ:K→+*L) (y:K) (D:Terrain K)
    {b r q v w u:L} (he:a.E.c≠0) (h:(a.map ψ).Fits v w u b r q) :
    eval₂Hom ψ ![1,b,r,q] (a.canopy y D) = eval₂Hom ψ ![ψ y,v,w,u] D := by
  have hz : (a.map ψ).E.c≠0 := (map_ne_zero_iff _ ψ.injective).mpr he
  obtain ⟨hv,hw,hu⟩ := ((a.map ψ).advance_fit hz).mp h
  rw [canopy_run,map_inv₀]
  subst u w v
  rfl

theorem canopy_tops {a:Patch K} {D:Terrain K} {y v w:K} (h2:(2:K)≠0)
    (hd:degreeOf 3 D≤2) (he:a.E.c≠0) (hg:a.G.c≠0)
    (hf:flash D y v w≠0) : Tops (a.canopy y D) := by
  let b:=a.lin v/a.G.c
  let r:=a.first v w/a.G.c^2
  let u:=a.accel v w b r 0 a.E.c⁻¹
  let z:=a.G.c/a.E.c
  have h0 : a.Fits v w u b r 0 :=
    ⟨(a.fits_of v w 0 hg).1,(a.fits_of v w 0 hg).2.1,by
      unfold ddot u accel
      field_simp
      ring⟩
  have hj (q:K) : eval ![1,b,r,q] (a.canopy y D) = eval ![y,v,w,u+q*z] D := by
    apply canopy_fit (a:=a) (RingHom.id K) y D he
    change a.Fits v w (u+q*z) b r q
    refine ⟨h0.1,h0.2.1,?_⟩
    have hu:=h0.2.2
    have hx : a.E.c*z=a.G.c := mul_div_cancel₀ _ he
    unfold ddot at hu ⊢
    linear_combination hu + q*hx
  refine ⟨b,r,?_⟩
  rw [hj,hj,hj,one_mul,zero_mul,add_zero,flash_run hd]
  exact mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ (div_ne_zero hg he))) hf
end Patch

end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

private theorem prism_bit (x a r b:K) (m:Fin 4→₀ℕ) (h:tally m≤7) :
    2*b*(x*(1^(m 0)*a^(m 1)*r^(m 2)*2^(m 3))-
      2*(x*(1^(m 0)*a^(m 1)*r^(m 2)*1^(m 3)))+
      x*(1^(m 0)*a^(m 1)*r^(m 2)*0^(m 3))) =
    a*(2*(if tally m=7 then (if tier m=4 then x*b^side m*(m 3:K)*2^(m 3-1) else 0) else 0)-
      (if tally m=7 then (if tier m=4 then x*b^side m*2^(m 3) else 0) else 0))+
      b*(if tally m=6 then (if tier m=4 then x*b^side m*2^(m 3) else 0) else 0) := by
  have hc : m 3=0 ∨ m 3=1 ∨ m 3=2 := by unfold tally at h;omega
  rcases hc with ht|ht|ht
  · have he : tier m≠4:= by unfold tier;unfold tally at h;omega
    simp [ht,he];ring_nf <;> simp
  · by_cases he:tier m=4
    · have hf:tally m=7 := by unfold tier at he;unfold tally at *;omega
      simp [ht,he,hf];ring
    simp [ht,he];ring_nf <;> simp
  have h2:m 2=0:=by unfold tally at h;omega
  rcases (show m 1=0 ∨ m 1=1 by unfold tally at h;omega) with h1|h1 <;>
    simp [tier,side,tally,ht,h2,h1] <;> ring

theorem prism (f:R→+*K) (a r:R) (b:K) (h:Bound D 7) :
    2*b*f (eval ![1,a,r,2] D-2*eval ![1,a,r,1] D+eval ![1,a,r,0] D) =
    f a*(2*(slope D (Polynomial.C.comp f) (Polynomial.C b) Polynomial.X).coeff 2-
      (band D (Polynomial.C.comp f) 7 (Polynomial.C b) Polynomial.X).coeff 4)+
    b*(band D (Polynomial.C.comp f) 6 (Polynomial.C b) Polynomial.X).coeff 4 := by
  conv_lhs => rw [D.as_sum]
  rw [slope_two,band_four,band_four]
  simp only [map_add,map_sub,map_mul,map_ofNat,map_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  simpa [map_ofNat,eval_monomial,Finsupp.prod_pow,Fin.prod_univ_four,mul_assoc] using
    prism_bit (f (D.coeff m)) (f a) (f r) b m (h _ hm)

end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

theorem ridge_obstruction [Infinite K] {D:Terrain L} (f:L→+*K)
    (h:Bound D 7) (ht:Tops D) (h2:(2:K)≠0) {b:K} (hb:b≠0)
    (h7:∀e:K, band D f 7 b e=0)
    (hs:∀e t:K, band D f 6 b e+t*slope D f b e=0) : False := by
  have hv : ∀e:K,band D f 6 b e=0:=fun e=>by simpa using hs e 0
  have hz : ∀e:K,slope D f b e=0:=fun e=>by simpa [hv] using hs e 1
  have hZ : slope D (Polynomial.C.comp f) (Polynomial.C b) Polynomial.X=0 := by
    apply Polynomial.funext
    intro x
    change Polynomial.evalRingHom x _=Polynomial.evalRingHom x 0
    have he : (Polynomial.evalRingHom x).comp (Polynomial.C.comp f)=f := by
      ext; simp
    rw [map_slope,he,show (Polynomial.evalRingHom x) (Polynomial.C b)=b by simp,hz,map_zero]
  have hV : band D (Polynomial.C.comp f) 6 (Polynomial.C b) Polynomial.X=0 := by
    apply Polynomial.funext
    intro x
    change Polynomial.evalRingHom x _=Polynomial.evalRingHom x 0
    have he : (Polynomial.evalRingHom x).comp (Polynomial.C.comp f)=f := by
      ext; simp
    rw [map_band,he,show (Polynomial.evalRingHom x) (Polynomial.C b)=b by simp,hv,map_zero]
  obtain ⟨a,r,hr⟩:=ht
  have hp:=prism f a r b h
  rw [hZ,hV,band_poly f h hb h7,Polynomial.coeff_zero,Polynomial.coeff_zero,
      mul_zero,sub_zero,mul_zero,mul_zero,add_zero] at hp
  exact mul_ne_zero (mul_ne_zero h2 hb) ((map_ne_zero_iff _ f.injective).mpr hr) hp

end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

open Polynomial
local notation "Z₀" => Polynomial.X
local notation "pc" => Polynomial.C

def Pin (D:Terrain L) (f:L→+*K) (α b₀:K) :=
  ∀ c h:K,∃ a b e g t:Polynomial K, a.eval α=0 ∧ a.derivative.eval α≠0 ∧
    b.eval α=b₀ ∧ e.eval α=c ∧ t.eval α=h ∧ b*g=2*e^2+a*t ∧
    (Z₀-pc α)^2 ∣ haze D (Polynomial.C.comp f) a b e g

private theorem clear_twice {p a:Polynomial K} {α:K} (ha:a.eval α=0)
    (hd:a.derivative.eval α≠0) (h:(Z₀-pc α)^2∣a*p) : p.eval α=0 := by
  obtain ⟨z,hz⟩:=h
  rw [pow_two] at hz
  have ht:=congrArg (fun J:Polynomial K=>J.derivative.eval α) hz
  simp only [derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,ha,
    sub_self,zero_mul,mul_zero,add_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left hd

theorem no_pin [Infinite K] {D:Terrain L} (f:L→+*K)
    (h:Bound D 7) (ht:Tops D) (h2:(2:K)≠0) {b₀ α:K} (hb:b₀≠0)
    (hp:Pin D f α b₀) : False := by
  let u:=Polynomial.C.comp f
  have hf : (evalRingHom α).comp u=f := by ext;simp [u]
  have heal (c h':K) : ∃ a b e t:Polynomial K,a.eval α=0 ∧ a.derivative.eval α≠0 ∧
      b.eval α=b₀ ∧ e.eval α=c ∧ t.eval α=h' ∧
      (Z₀-pc α)^2 ∣ band D u 7 b e+a*(band D u 6 b e+t*slope D u b e) := by
    obtain ⟨a,b,e,g,t,ha,hd,hb,he,ht,hg,hz⟩:=hp c h'
    have hj:Z₀-pc α ∣ a:=dvd_iff_isRoot.mpr ha
    refine ⟨a,b,e,t,ha,hd,hb,he,ht,?_⟩
    exact (dvd_sub_right (dvd_mul_of_dvd_right hz (b^2))).mp
      ((pow_dvd_pow_of_dvd hj 2).trans (band_split h u hg))
  have hk (c:K) : band D f 7 b₀ c=0 := by
    obtain ⟨a,b,e,t,ha,hd,hb,he,_,hp'⟩:=heal c 0
    have he' := dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide : 2≠0)).trans hp')
    change evalRingHom α _=0 at he'
    rw [map_add,map_mul,map_band,hf] at he'
    simpa only [coe_evalRingHom,ha,zero_mul,add_zero,hb,he] using he'
  refine ridge_obstruction f h ht h2 hb hk ?_
  intro c r
  obtain ⟨a,b,e,t,ha,hd,hb',he,ht',hp'⟩:=heal c r
  rw [band_poly f h hb hk,zero_add] at hp'
  have hd':=clear_twice ha hd hp'
  change evalRingHom α _=0 at hd'
  rw [map_add,map_mul,map_band,map_slope,hf] at hd'
  simpa only [coe_evalRingHom,hb',he,ht'] using hd'

end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

namespace Patch
variable (a:Patch R)
def fog (v w u:R) :=
  a.G.c*a.lin v*a.ddot v w u-a.G.two v w*(a.lin v)^2-2*a.dot v w*a.first v w

theorem fog_eq (v w u:R) : a.lin v*a.second v w u=2*(a.first v w)^2+a.G.c*a.fog v w u := by
  unfold fog second first
  ring

theorem pick_at (a:Patch K) (hE:a.E.c=0) (hG:a.G.c=0) (hB:a.B.c≠0) (hY:a.G.y≠0)
    (e t:K) : ∃ v w:K, a.first v w=e ∧ a.fog v w 0=t := by
  let v := (e-a.B.c*a.G.x)/(a.B.c*a.G.y)
  have he (w:K) : a.first v w=e := by
    have hv : v*(a.B.c*a.G.y)=e-a.B.c*a.G.x := div_mul_cancel₀ _ (mul_ne_zero hB hY)
    rw [first,hG,lin,hE,Leaf.one]
    linear_combination hv
  let w := (a.fog v 0 0-t)/(a.G.y*a.B.c^2)
  have hw : w*(a.G.y*a.B.c^2)=a.fog v 0 0-t :=
    div_mul_cancel₀ _ (mul_ne_zero hY (pow_ne_zero _ hB))
  refine ⟨v,w,he w,?_⟩
  rw [fog,hG,he,lin,hE,dot,hE,Leaf.two] at hw ⊢
  linear_combination -hw

theorem map_fog (v w u:R) (f:R→+*T₀) :
    f (a.fog v w u)=(a.map f).fog (f v) (f w) (f u) := by
  simp only [fog,second,first,lin,dot,ddot,Leaf.one,Leaf.two,map_mul,map_sub,map_add,
    map_ofNat,map_pow,map,Leaf.map]

theorem map_first (v w:R) (f:R→+*T₀) :
    f (a.first v w)=(a.map f).first (f v) (f w) := by
  simp only [first,dot,lin,Leaf.one,map_mul,map_sub,map_add,map,Leaf.map]

def shadow (a:Patch T₀) (D:Terrain R) (f:R→+*T₀) (v w u:T₀) :=
  haze D f a.G.c (a.lin v) (a.first v w) (a.second v w u)

theorem map_shadow (a:Patch T₀) (D:Terrain R) {«Y»:Type} [CommRing «Y»]
    (f:R→+*T₀) (v w u:T₀) (g:T₀→+*«Y») :
    g (a.shadow D f v w u)=(a.map g).shadow D (g.comp f) (g v) (g w) (g u) := by
  rw [shadow,map_haze,shadow]
  simp only [second,first,dot,ddot,lin,Leaf.one,Leaf.two,map_mul,map_sub,map_add,
    map_ofNat,map_pow,map,Leaf.map]

end Patch
end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

namespace Patch
variable (a:Patch (Polynomial K))

structure SimpleAt (a:Patch (Polynomial K)) (α:K) : Prop where
  den : a.E.c.eval α=0
  dir : a.G.c.eval α=0
  vert : a.G.y.eval α≠0
  grad : a.G.c.derivative.eval α≠0
  num : a.B.c.eval α≠0

theorem thorn [Infinite K] {D:Terrain L} (f:L→+*K) (h:Bound D 7)
    (ht:Tops D) (h2:(2:K)≠0) {α:K} (hp:a.SimpleAt α)
    (hj:∀ v w:K,(Polynomial.X-Polynomial.C α)^2 ∣
       a.shadow D (Polynomial.C.comp f) (Polynomial.C v) (Polynomial.C w) 0) : False := by
  let r:=Polynomial.evalRingHom α
  let b:=a.map r
  have hB : b.B.c≠0 := hp.num
  apply no_pin (α:=α) f h ht h2 (neg_ne_zero.mpr hB)
  intro c t
  obtain ⟨v,w,hv,hw⟩ := pick_at b hp.den hp.dir hB hp.vert c t
  let V:=Polynomial.C v
  let W:=Polynomial.C w
  have hV : r V=v:=Polynomial.eval_C
  have hW : r W=w:=Polynomial.eval_C
  refine ⟨a.G.c,a.lin V,a.first V W,a.second V W 0,a.fog V W 0,
    hp.dir,hp.grad,?_,?_,?_,a.fog_eq V W 0,hj v w⟩
  · rw [lin,Polynomial.eval_sub,Polynomial.eval_mul,hp.den,zero_mul,zero_sub]
    rfl
  · change r (a.first V W)=c
    rw [map_first,hV,hW,hv]
  · change r (a.fog V W 0)=t
    rw [map_fog,hV,hW,map_zero,hw]

theorem shadow_diff (a:Patch T₀) (h:Bound D 7) (f:R→+*T₀) (v w:T₀) :
    (a.E.c*a.G.c^2)^2 ∣
      a.shadow D f v w 2-2*a.shadow D f v w 1+a.shadow D f v w 0 := by
  have he (t:T₀) : a.second v w t=a.second v w 0+t*(a.E.c*a.G.c^2) := by
    unfold second ddot;ring
  simp only [shadow]
  rw [he 2,he 1,one_mul]
  exact haze_diff f h _ _ _ _ _

@[simp] theorem map_map (a:Patch R) {S':Type} [CommRing S'] (f:R→+*T₀) (g:T₀→+*S') :
    (a.map f).map g=a.map (g.comp f) := rfl
@[simp] theorem map_id (a:Patch R) : a.map (RingHom.id R)=a := rfl

end Patch
end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

theorem down_five {M:Type} [CommRing M] [IsDomain M] {p A B:M} (hp:Prime p)
    (hh:p^6 ∣ A*B) (hb:¬ p^2∣B) : p^5∣A := by
  by_cases hd:p∣B
  · obtain ⟨x,rfl⟩:=hd
    have hx:¬p∣x:=by
      intro he
      rw [pow_two] at hb
      exact hb (mul_dvd_mul_left p he)
    rw [show (6:ℕ)=5+1 by decide,pow_succ,←mul_assoc,mul_right_comm] at hh
    exact hp.pow_dvd_of_dvd_mul_right _ hx ((mul_dvd_mul_iff_right hp.ne_zero).mp hh)
  exact (pow_dvd_pow _ (by decide:5≤6)).trans (hp.pow_dvd_of_dvd_mul_right 6 hd hh)

theorem prime_line (a:K) : Prime («X» 0-C a:Terrain K) := by
  apply (MulEquiv.prime_iff (MvPolynomial.finSuccEquiv K 3)).mp
  simpa [MvPolynomial.finSuccEquiv_apply,MvPolynomial.finSuccEquiv_X_zero] using
    (Polynomial.prime_X_sub_C (C (σ:=Fin 3) a))

theorem split_out {D J:Terrain K} (hd:degreeOf 3 D=2) (hj:degreeOf 3 J≤2) (hg:D∣J) :
    ∃ N:Terrain K, J=D*N ∧ degreeOf 3 N=0 := by
  obtain ⟨N,rfl⟩:=hg
  refine ⟨N,rfl,?_⟩
  by_cases hn:N=0
  · simp [hn]
  have hne:D≠0:=by intro he;simp [he] at hd
  rw [degreeOf_mul_eq hne hn,hd] at hj
  omega

def gap (D:Terrain R) (f:R→+*T₀) (y v w:T₀) :=
  eval₂Hom f ![y,v,w,2] D-2*eval₂Hom f ![y,v,w,1] D+eval₂Hom f ![y,v,w,0] D

theorem gap_mul {H:Terrain R} (hn:degreeOf 3 J=0) (f:R→+*T₀) (y v w:T₀) :
    gap (H*J) f y v w = gap H f y v w * eval₂Hom f ![y,v,w,0] J := by
  have he (t:T₀) : eval₂Hom f ![y,v,w,t] J=eval₂Hom f ![y,v,w,0] J := by
    apply eval₂Hom_congr' rfl _ rfl
    intro i hi _
    have h : i≠3 := by
      intro h;subst i;exact mem_vars_iff_degreeOf_ne_zero.mp hi hn
    fin_cases i <;> first | rfl | contradiction
  unfold gap
  rw [map_mul,map_mul,map_mul,he 2,he 1]
  ring

theorem gap_map (D:Terrain R) (f:R→+*T₀) {«Y»:Type} [CommRing «Y»] (g:T₀→+*«Y»)
    (y v w:T₀) : g (gap D f y v w)=gap D (g.comp f) (g y) (g v) (g w) := by
  have he (u:T₀) : (fun i=>g (![y,v,w,u] i))=![g y,g v,g w,g u] := by
    ext i;fin_cases i <;>rfl
  simp only [gap,map_add,map_sub,map_mul,map_eval₂Hom,he,map_one,map_zero,map_ofNat]

end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

def Sketch (f:L→+*K) (a:Patch (Polynomial K)) (H D N:Terrain L) : Prop :=
  ∀ {S:Type} [CommRing S] (ψ:K→+*S) (y v w u:S),
    (a.map (Polynomial.eval₂RingHom ψ y)).shadow D (ψ.comp f) v w u =
      eval₂Hom (ψ.comp f) ![y,v,w,u] H * eval₂Hom (ψ.comp f) ![y,v,w,u] N

namespace Sketch
variable {f:L→+*K} {a:Patch (Polynomial K)} {H D N:Terrain L} {α:K}

theorem not_square [Infinite K] (hs:Sketch f a H D N)
    (h:Bound D 7) (ht:Tops D) (h2:(2:K)≠0) (hp:a.SimpleAt α) :
    ¬ («X» (0:Fin 4)-C α)^2∣eval₂Hom (C.comp f) ![«X» 0,«X» 1,«X» 2,0] N := by
  intro he
  apply a.thorn f h ht h2 hp
  intro v w
  let g:=eval₂Hom (Polynomial.C : K→+*Polynomial K)
    ![Polynomial.X,Polynomial.C v,Polynomial.C w,0]
  have hf : g.comp (C.comp f)=Polynomial.C.comp f := by
    ext x;simp [g]
  have hx : (fun i=>g (![«X» 0,«X» 1,«X» 2,0] i))=
      ![Polynomial.X,Polynomial.C v,Polynomial.C w,0] := by
    ext i;fin_cases i <;> simp [g]
  have hz:=map_dvd g he
  rw [map_pow,map_sub,map_eval₂Hom,hf,hx] at hz
  have h₀ : g («X» 0)=Polynomial.X := by simp [g]
  have h₁ : g (C α)=Polynomial.C α:=eval₂Hom_C ..
  rw [h₀,h₁] at hz
  have hi : Polynomial.eval₂RingHom (Polynomial.C:K→+*Polynomial K) Polynomial.X=RingHom.id _ := by
    apply Polynomial.ringHom_ext <;>simp
  have hj:=hs Polynomial.C Polynomial.X (Polynomial.C v) (Polynomial.C w) 0
  rw [hi,Patch.map_id] at hj
  rw [hj]
  exact dvd_mul_of_dvd_right hz _

theorem five [Infinite K] (hs:Sketch f a H D N)
    (h:Bound D 7) (ht:Tops D) (h2:(2:K)≠0) (hp:a.SimpleAt α) (hn:degreeOf 3 N=0) :
    («X» (0:Fin 4)-C α)^5∣gap H (C.comp f) («X» 0) («X» 1) («X» 2) := by
  let ψ : Polynomial K→+*Terrain K:=Polynomial.eval₂RingHom C («X» 0)
  let p:Terrain K:=«X» 0-C α
  have hd (P:Polynomial K) (hr:P.eval α=0) : p∣ψ P := by
    have hm:=map_dvd ψ (Polynomial.dvd_iff_isRoot.mpr (show Polynomial.IsRoot P α from hr))
    simpa [p,ψ] using hm
  have h3:p^3∣ψ a.E.c*(ψ a.G.c)^2 := by
    rw [show (3:ℕ)=1+2 by decide,pow_add,pow_one]
    exact mul_dvd_mul (hd _ hp.den) (pow_dvd_pow_of_dvd (hd _ hp.dir) 2)
  have he: p^6∣gap (H*N) (C.comp f) («X» 0) («X» 1) («X» 2) := by
    rw [show (6:ℕ)=3*2 by decide,pow_mul]
    apply (pow_dvd_pow_of_dvd h3 2).trans
    unfold gap
    rw [map_mul,map_mul,map_mul,←hs,←hs,←hs]
    exact (a.map ψ).shadow_diff h _ _ _
  rw [gap_mul hn] at he
  exact down_five (prime_line α) he (hs.not_square h ht h2 hp)

end Sketch
end Coal
end
end
section
set_option maxHeartbeats 300000
set_option maxRecDepth 14000
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

namespace Patch

def shape (a:Patch (Polynomial R)) (D:Terrain R) : Terrain R :=
  (a.map (Polynomial.eval₂RingHom C («X» 0))).shadow D C («X» 1) («X» 2) («X» 3)

theorem shape_run (a:Patch (Polynomial R)) (f:R→+*T₀) (y v w u:T₀) :
    eval₂Hom f ![y,v,w,u] (a.shape D)=
      (a.map (Polynomial.eval₂RingHom f y)).shadow D f v w u := by
  let e := eval₂Hom f ![y,v,w,u]
  have hi:e.comp C=f:=RingHom.ext fun _=>eval₂Hom_C ..
  have hj:e.comp (Polynomial.eval₂RingHom C («X» 0))=Polynomial.eval₂RingHom f y := by
    apply Polynomial.ringHom_ext
    · intro _;simp [e]
    simp [e]
  rw [shape,map_shadow,map_map,hj,hi,eval₂Hom_X',eval₂Hom_X',eval₂Hom_X']
  rfl

theorem morph_degree [Nontrivial R] (a:Patch (Polynomial R)) (D:Terrain R) (h:Bound D 7) :
    degreeOf 3 (a.shape D)≤2 := by
  let χ : Polynomial R→+*Lower R:=Polynomial.eval₂RingHom C («X» 0)
  let g:=a.map χ
  let e : Terrain R→+*Polynomial (Lower R):=endAxis.toRingEquiv.toRingHom
  have hc:e.comp C=Polynomial.C.comp C:=RingHom.ext fun x=>by simp [e]
  have hx (i:Fin 3) : e («X» i.castSucc) = Polynomial.C («X» i) := by simp [e]
  have hi : e.comp (Polynomial.eval₂RingHom C («X» 0))=Polynomial.C.comp χ := by
    apply Polynomial.ringHom_ext
    · intro b
      rw [RingHom.comp_apply,show (Polynomial.eval₂RingHom C («X» 0:Terrain R)) (Polynomial.C b) = C b by simp]
      simp [e,χ]
    rw [RingHom.comp_apply,show (Polynomial.eval₂RingHom C («X» 0:Terrain R)) Polynomial.X = «X» 0 by simp]
    exact (hx 0).trans (by simp [χ])
  rw [←endAxis_degree]
  change (e (a.shape D)).natDegree≤2
  rw [shape,map_shadow,map_map,hi,hc,show e («X» 1)=Polynomial.C («X» 1) from hx 1,show e («X» 2)=Polynomial.C («X» 2) from hx 2,
    show e («X» 3)=Polynomial.X by simp [e]]
  change ((g.map Polynomial.C).shadow D (Polynomial.C.comp C) (Polynomial.C («X» 1)) (Polynomial.C («X» 2)) Polynomial.X).natDegree≤2
  let l : Lower R:=g.lin («X» 1)
  let d := g.first («X» 1) («X» 2)
  let p := g.second («X» 1) («X» 2) 0
  let q := g.E.c*g.G.c^2
  have he : (g.map Polynomial.C).second (Polynomial.C («X» 1)) (Polynomial.C («X» 2)) Polynomial.X =
      Polynomial.C p+Polynomial.X*Polynomial.C q := by
    simp only [second,p,q,first,ddot,dot,lin,Leaf.one,Leaf.two,map,Leaf.map,map_add,
      map_mul,map_sub,map_zero,map_ofNat,map_pow]
    ring
  have hl : (g.map Polynomial.C).lin (Polynomial.C («X» 1))=Polynomial.C l := by
    simp only [l,lin,map,Leaf.map,map_mul,map_sub]
  rw [shadow,hl,←map_first g («X» 1) («X» 2) Polynomial.C,he]
  change (haze D (Polynomial.C.comp C) (Polynomial.C g.G.c) (Polynomial.C l)
    (Polynomial.C d) (Polynomial.C p+Polynomial.X*Polynomial.C q)).natDegree≤2
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have ht:=h _ hm
  unfold tally at ht
  have hs:(Polynomial.C p+Polynomial.X*Polynomial.C q).natDegree≤1 :=
    (Polynomial.natDegree_add_le ..).trans (max_le (by simp)
      ((Polynomial.natDegree_mul_le ..).trans (by simp)))
  have hr:= (Polynomial.natDegree_pow_le (p:=Polynomial.C p+Polynomial.X*Polynomial.C q)
    (n:=m 3)).trans (Nat.mul_le_mul_left _ hs)
  simp only [RingHom.comp_apply,←map_pow (Polynomial.C),←map_mul (Polynomial.C)]
  apply (Polynomial.natDegree_mul_le ..).trans
  rw [Polynomial.natDegree_C,Nat.add_zero]
  apply (Polynomial.natDegree_mul_le ..).trans
  rw [Polynomial.natDegree_C,zero_add]
  exact hr.trans (by omega)

end Patch
end Coal
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

open Polynomial
local notation "py" => Polynomial.X
local notation "pc" => Polynomial.C
variable {H:Terrain L}
theorem near_degree (f:L→+*K) (v w z:K) (hd:H.totalDegree≤18) :
    (eval₂Hom (Polynomial.C.comp f) ![py,pc v,pc w,pc z] H).natDegree≤18 := by
  rw [H.as_sum,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  rw [eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
  simp only [show ![py,pc v,pc w,pc z] 0=py from rfl,
    show ![py,pc v,pc w,pc z] 1=pc v from rfl,show ![py,pc v,pc w,pc z] 2=pc w from rfl,
    show ![py,pc v,pc w,pc z] 3=pc z from rfl,RingHom.comp_apply]
  have ht: m 0≤18 := (monomial_le_degreeOf 0 hm).trans ((degreeOf_le_totalDegree ..).trans hd)
  refine (natDegree_mul_le ..).trans ?_
  rw [natDegree_C,zero_add]
  refine (natDegree_mul_le ..).trans ?_
  rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
  refine (natDegree_mul_le ..).trans ?_
  rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
  refine (natDegree_mul_le ..).trans ?_
  simpa using ht

theorem gap_degree (f:L→+*K) (v w:K) (hd:H.totalDegree≤18) :
    (gap H (Polynomial.C.comp f) py (pc v) (pc w)).natDegree≤18 := by
  unfold gap
  have hc (z:K) := near_degree f v w z hd
  rw [show (2:Polynomial K)=pc 2 by rw [map_ofNat],show (1:Polynomial K)=pc 1 by rw [map_one],
    show (0:Polynomial K)=pc 0 by rw [map_zero]]
  exact (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le (hc 2)
    ((natDegree_mul_le ..).trans (by rw [natDegree_C,zero_add];exact hc 1)))) (hc 0))

theorem gap_ne (f:L→+*K) (h2:(2:K)≠0) {y v w:L} (hf:flash H y v w≠0)
    (hd:degreeOf 3 H=2) :
    gap H (Polynomial.C.comp f) py (pc (f v)) (pc (f w))≠0 := by
  intro he
  have hr := congrArg (Polynomial.evalRingHom (f y)) he
  have hi : (Polynomial.evalRingHom (f y)).comp (Polynomial.C.comp f)=f:=by
    ext; simp
  rw [gap_map,hi,map_zero] at hr
  simp only [coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_C] at hr
  have hw:=flash_run hd.le y v w 0 1
  simp only [mul_one,zero_add,one_pow] at hw
  have h₁:=congrArg f (show gap H (RingHom.id L) y v w=2*flash H y v w from hw)
  rw [gap_map,RingHom.comp_id,map_mul,map_ofNat,hr] at h₁
  exact mul_ne_zero h2 ((map_ne_zero_iff _ f.injective).mpr hf) h₁.symm

theorem many_roots {P:Polynomial K} (hp:P≠0) (hd:P.natDegree≤18)
    (I:Finset K) (hn:4≤I.card)
    (hm:∀x∈I,(py-pc x)^5∣P) : False := by
  have hv : (∏ x∈I,(py-pc x)^5)∣P := by
    apply Finset.prod_dvd_of_coprime _ hm
    intro i _ j _ h
    exact (Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=K)) h).pow
  have he:=natDegree_le_of_dvd hv hp
  rw [Polynomial.natDegree_prod _ _ (fun i _=>pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))] at he
  simp [Polynomial.natDegree_pow] at he
  omega

end Coal
end
section
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

namespace Patch
variable {H N D:Terrain L}
theorem sketch_of (a:Patch (Polynomial L)) (f:L→+*K)
    (hh:a.shape D=H*N) : Sketch f (a.map (Polynomial.mapRingHom f)) H D N := by
  intro S _ ψ y v w u
  have hi:(Polynomial.eval₂RingHom ψ y).comp (Polynomial.mapRingHom f)=
      Polynomial.eval₂RingHom (ψ.comp f) y := by
    apply Polynomial.ringHom_ext
    · intro x;simp
    simp
  rw [map_map,hi,← shape_run,hh,map_mul]

theorem burn [Infinite K] (a:Patch (Polynomial L)) (f:L→+*K)
    (I:Finset K) (hn:4≤I.card)
    (hp:∀ x∈I,(a.map (Polynomial.mapRingHom f)).SimpleAt x)
    (h2:(2:K)≠0) (hs:Size H) (hd:Bound D 7) (ht:Tops D)
    {y v w:L} (hf:flash H y v w≠0) (hj:H∣a.shape D) : False := by
  obtain ⟨N,hN,hm⟩:=split_out hs.top (a.morph_degree D hd) hj
  have hh:Sketch f (a.map (Polynomial.mapRingHom f)) H D N:=a.sketch_of f hN
  refine many_roots (gap_ne f h2 hf hs.top) (gap_degree f _ _ hs.degree) I hn ?_
  intro x hx
  have hv:=hh.five hd ht h2 (hp x hx) hm
  let g:=eval₂Hom (Polynomial.C:K→+*Polynomial K)
    ![Polynomial.X,Polynomial.C (f v),Polynomial.C (f w),0]
  have hg:=map_dvd g hv
  have hi:g.comp (C.comp f)=Polynomial.C.comp f:=by ext z;simp [g]
  rw [map_pow,map_sub,gap_map,hi] at hg
  simpa [g] using hg
end Patch
end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

theorem axis_alive {D:Terrain L} (ψ:L→+*K) (hd:degreeOf 3 D=2)
    {u:K} (hin:∀ J:Terrain L,eval₂Hom ψ ![y,v,w,u] J=0→D∣J)
    {p:Polynomial L} (hp:p≠0) : Polynomial.eval₂RingHom ψ y p≠0 := by
  intro he
  have hh : (eval₂Hom ψ ![y,v,w,u]).comp insertTime=Polynomial.eval₂RingHom ψ y := by
    apply Polynomial.ringHom_ext
    · intro a; simp [insert_C]
    simp [insert_X]
  rw [←hh,RingHom.comp_apply] at he
  obtain ⟨j,hj⟩:=hin _ he
  have hn : insertTime p≠0 := by
    intro e
    apply hp
    apply MvPolynomial.C_injective (Fin 3) (Polynomial L)
    rw [←restore_time,e,map_zero,map_zero]
  have ht : degreeOf 3 (insertTime p) ≤0 := deg_time 2 p
  rw [hj] at hn ht
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hd] at ht
  omega

def Travels (a:Patch (Polynomial Fk)) (A B:Four k) : Prop :=
  ∀ {K:Type} [Field K] (ι:k→+*K) (ψ:Fk→+*K) {x y s t v w u:K},
    ψ.comp ν₀=Polynomial.eval₂RingHom ι x →
    Orbit ι x y s t v w u A B →
    Polynomial.eval₂RingHom ψ y a.G.c≠0 →
    ∀ y':K, Polynomial.eval₂RingHom ψ y' a.E.c≠0 →
      eval₂Hom ι ![x,y',s,t] B≠0 ∧
      ∀ v' w' u' b r q:K,Orbit ι x y' s t v' w' u' A B →
        (a.map (Polynomial.eval₂RingHom ψ y)).Fits v w u b r q →
        (a.map (Polynomial.eval₂RingHom ψ y')).Fits v' w' u' b r q

theorem orbit_for {s t:K} (ι:k→+*K) (h:eval₂Hom ι ![x,y,s,t] B≠0) (A:Four k) :
    ∃ v w u:K,Orbit ι x y s t v w u A B := by
  let e:=eval₂Hom ι ![x,y,s,t]
  exact ⟨e A/e B,e (wind A B)/e B^3,e (storm A B)/e B^5,h,
    (mul_div_cancel₀ _ h).symm,(mul_div_cancel₀ _ (pow_ne_zero 3 h)).symm,
    (mul_div_cancel₀ _ (pow_ne_zero 5 h)).symm⟩

theorem at_value (ψ:L→+*K) (c:L) :
    Polynomial.eval₂RingHom ψ (ψ c)=ψ.comp (Polynomial.evalRingHom c) := by
  apply Polynomial.ringHom_ext
  · intro a;simp
  simp

theorem drive {a:Patch (Polynomial Fk)} (ht:Travels a A B) (ι:k→+*K) (ψ:Fk→+*K)
    {s t u:K} (hψ:ψ.comp ν₀=Polynomial.eval₂RingHom ι x) (ho:Orbit ι x y s t v w u A B)
    {D:Terrain Fk} (hw:Bound D 7) (hg:Polynomial.eval₂RingHom ψ y a.G.c≠0)
    (hr:∀ y' v' w' u':K,Orbit ι x y' s t v' w' u' A B → eval₂Hom ψ ![y',v',w',u'] D=0)
    (c:Fk) (hc:a.E.c.eval c≠0) :
    eval₂Hom ψ ![y,v,w,u] (a.shape ((a.map (Polynomial.evalRingHom c)).canopy c D))=0 := by
  let m:=a.map (Polynomial.eval₂RingHom ψ y)
  let n:=a.map (Polynomial.evalRingHom c)
  have hn : n.E.c≠0:=hc
  have hm : m.G.c≠0:=hg
  have hh:Polynomial.eval₂RingHom ψ (ψ c) a.E.c≠0 := by
    rw [at_value,RingHom.comp_apply]
    exact (map_ne_zero_iff _ ψ.injective).mpr hc
  obtain ⟨hB,hf⟩:=ht ι ψ hψ ho hg (ψ c) hh
  obtain ⟨v',w',u',ho'⟩:=orbit_for ι hB A
  let b:=m.lin v/m.G.c
  let r:=m.first v w/m.G.c^2
  let q:=m.second v w u/m.G.c^3
  have h1 : m.Fits v w u b r q := m.fits_of _ _ _ hm
  have h2 := hf v' w' u' b r q ho' h1
  rw [at_value,←Patch.map_map] at h2
  have hz := (Patch.canopy_fit ψ c D hn h2).trans (hr _ _ _ _ ho')
  have h3 := m.unique _ _ _ _ _ _ hm h1
  rw [Patch.shape_run]
  change m.shadow (n.canopy c D) ψ v w u=0
  rw [Patch.shadow,h3.1,h3.2.1,h3.2.2,haze_run ψ (n.canopy_bound c hw),hz,mul_zero]
end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

theorem no_line [Infinite k]
    (hs:Seal A B) {a:Patch (Polynomial Fk)} (ht:Travels a A B)
    (he:a.E.c≠0) (hg:a.G.c≠0)
    [Infinite L] (f:Fk→+*L) (I:Finset L) (hn:4≤I.card)
    (hp:∀c∈I,(a.map (Polynomial.mapRingHom f)).SimpleAt c)
    (h2:(2:L)≠0) : False := by
  letI : Infinite Fk:=Infinite.of_injective (RatFunc.C:k→+*Fk) (RatFunc.C:k→+*Fk).injective
  obtain ⟨D,hd,M,_,ι,ψ,x,y,s,t,v,w,u,hψ,ho,hid,hr⟩:=hs
  obtain ⟨c,p,q,hc,hf⟩:=pick_flash hd.top (a.E.c.roots.toFinset ∪ a.G.c.roots.toFinset)
  have hcE:a.E.c.eval c≠0:=fun h=>hc (mem_union_left _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots he).mpr h)))
  have hcG:a.G.c.eval c≠0:=fun h=>hc (mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr h)))
  let m:=a.map (Polynomial.evalRingHom c)
  have h2':(2:Fk)≠0:=fun e=>h2 ((map_ofNat f 2).symm.trans (by rw [e,map_zero]))
  have hz:=m.canopy_tops h2' hd.top.le hcE hcG hf
  have hg' := axis_alive ψ hd.top hid hg
  have hj := hid _ (drive ht ι ψ hψ ho hd.bound hg' hr c hcE)
  exact a.burn f I hn hp h2 hd (m.canopy_bound c hd.bound) hz hf hj

end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

open TrivSqZeroExt
variable {R:Type} [CommRing R]

abbrev Dual (R:Type) := TrivSqZeroExt R R
def lift₁ (ι:k→+*R) : k→+*Dual R := (inlHom R R).comp ι
def duo (x y:R) : Dual R := ⟨x,y⟩
@[simp] theorem duo_one (a b:R) : (duo a b).fst=a := rfl
@[simp] theorem duo_two (a b:R) : (duo a b).snd=b := rfl
@[simp] theorem duo_add (a b c d:R) : duo a b+duo c d=duo (a+c) (b+d) := rfl
@[simp] theorem duo_neg (a b:R) : -duo a b=duo (-a) (-b) := rfl
@[simp] theorem duo_sub (a b c d:R) : duo a b-duo c d=duo (a-c) (b-d) := rfl
@[simp] theorem duo_mul (a b c d:R) : duo a b*duo c d=duo (a*c) (a*d+b*c) := rfl
@[simp] theorem duo_zero : duo (0:R) 0=0 := rfl
@[simp] theorem duo_unit {a b:R} : IsUnit (duo a b) ↔ IsUnit a := isUnit_iff_isUnit_fst

def tripod (x y z:R) : Dual (Dual R) := duo (duo x y) (duo y z)

theorem tripod_add (a b c x y z:R) :
    tripod a b c+tripod x y z=tripod (a+x) (b+y) (c+z) := rfl
theorem tripod_sub (a b c x y z:R) :
    tripod a b c-tripod x y z=tripod (a-x) (b-y) (c-z) := rfl
theorem tripod_mul (a b c x y z:R) :
    tripod a b c*tripod x y z=tripod (a*x) (a*y+b*x) (a*z+2*b*y+c*x) := by
  unfold tripod
  rw [duo_mul,duo_mul,duo_mul,duo_mul,duo_add]
  congr 2
  ring
theorem tripod_eq {a b c x y z:R} : tripod a b c=tripod x y z ↔ a=x ∧ b=y ∧ c=z := by
  constructor
  · intro he
    exact ⟨congrArg (fun j=>j.fst.fst) he,congrArg (fun j=>j.fst.snd) he,
      congrArg (fun j=>j.snd.snd) he⟩
  rintro ⟨rfl,rfl,rfl⟩;rfl

def delta (ι:k→+*R) (x y s t v:R) : Four k→+*Dual R :=
  eval₂Hom (lift₁ ι) ![duo x 1,duo y v,duo s 0,duo t 0]

theorem delta_eval (ι:k→+*R) (x y s t v:R) (J:Four k) :
    let e:=eval₂Hom ι ![x,y,s,t]
    delta ι x y s t v J=duo (e J) (e (pderiv 0 J)+v*e (pderiv 1 J)) := by
  let e:=eval₂Hom ι ![x,y,s,t]
  have hx (i:Fin 4) : delta ι x y s t v («X» i)=
      duo (e («X» i)) (e (pderiv 0 («X» i))+v*e (pderiv 1 («X» i))) := by
    fin_cases i <;> simp [delta,e]
  induction J using MvPolynomial.induction_on with
  | C a =>
    simp only [delta,eval₂Hom_C,pderiv_C,map_zero,mul_zero,add_zero]
    rfl
  | add p q hp hq =>
    simp only [map_add,hp,hq,duo_add]
    congr 1;ring
  | mul_X p i hp =>
    simp only [map_mul,hp,hx,duo_mul,pderiv_mul,map_add]
    congr 1;ring

end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

open TrivSqZeroExt
variable {R:Type} [CommRing R]

theorem delta_one (ι:k→+*R) (x y s t v w:R)
    (hu:IsUnit (eval₂Hom ι ![x,y,s,t] B))
    (hv:eval₂Hom ι ![x,y,s,t] A=eval₂Hom ι ![x,y,s,t] B*v)
    (hw:eval₂Hom ι ![x,y,s,t] (wind A B)=eval₂Hom ι ![x,y,s,t] B^3*w) :
    delta ι x y s t v A=delta ι x y s t v B*duo v w := by
  rw [delta_eval,delta_eval,duo_mul,hv]
  congr 1
  apply (hu.pow 2).mul_left_cancel
  simp only [wind,map_sub,map_mul,map_add,hv] at hw
  linear_combination hw

theorem delta_two (ι:k→+*K) (x y s t v w u:K)
    (ho:Orbit ι x y s t v w u A B) :
    delta ι x y s t v (wind A B)=delta ι x y s t v B^3*duo w u := by
  obtain ⟨hb,hv,hw,hu⟩:=ho
  let e:=eval₂Hom ι ![x,y,s,t]
  have cube (a b:K) : duo a b^3=duo (a^3) (3*a^2*b) := by
    rw [pow_succ,pow_two,duo_mul,duo_mul]
    congr 1 <;> ring
  rw [delta_eval,delta_eval,cube,duo_mul,hw]
  congr 1
  apply mul_left_cancel₀ (pow_ne_zero 2 hb)
  simp only [storm,brisk,map_add,map_mul,map_sub,map_ofNat,hv,hw] at hu
  linear_combination hu

def rain (ι:k→+*K) (x y s t v w:K) : Four k→+*Dual (Dual K) :=
  delta (lift₁ ι) (duo x 1) (duo y v) (duo s 0) (duo t 0) (duo v w)

theorem rain_eval (ι:k→+*K) (x y s t v w:K) (J:Four k) :
    (rain ι x y s t v w J).fst.fst=eval₂Hom ι ![x,y,s,t] J := by
  change (delta (lift₁ ι) (duo x 1) (duo y v) (duo s 0) (duo t 0) (duo v w) J).fst.fst=_
  rw [delta_eval,duo_one]
  change (delta ι x y s t v J).fst=_
  rw [delta_eval,duo_one]

theorem rain_unit (ι:k→+*K) (x y s t v w:K) (J:Four k) :
    IsUnit (rain ι x y s t v w J) ↔ eval₂Hom ι ![x,y,s,t] J≠0 := by
  rw [isUnit_iff_isUnit_fst,isUnit_iff_isUnit_fst,isUnit_iff_ne_zero,rain_eval]

theorem rain_orbit (ι:k→+*K) {x y s t v w u:K} (ho:Orbit ι x y s t v w u A B) :
    rain ι x y s t v w A=rain ι x y s t v w B*tripod v w u := by
  have hB:=ho.1
  have hu:IsUnit (delta ι x y s t v B) := by
    rw [delta_eval,duo_unit,isUnit_iff_ne_zero]; exact hB
  exact delta_one (lift₁ ι) (duo x 1) (duo y v) (duo s 0) (duo t 0) (duo v w)
    (duo w u) hu (delta_one ι x y s t v w (isUnit_iff_ne_zero.mpr hB)
      ho.2.1 ho.2.2.1) (delta_two ι x y s t v w u ho)
end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

local notation "pk" => Polynomial.C
local notation "px" => Polynomial.X

abbrev Garden (k:Type) [Field k] := Polynomial (Polynomial k)
def plant : Garden k→+*Four k := Polynomial.eval₂RingHom insertTime («X» 1)
@[simp] theorem plant_C (p:Polynomial k) : plant (pk p)=insertTime p := by simp [plant]
@[simp] theorem plant_X : plant (px:Garden k)=«X» 1 := by simp [plant]

theorem rain_time (ι:k→+*K) (ψ:Fk→+*K)
    (x y s t v w:K) (hψ:ψ.comp ν₀=Polynomial.eval₂RingHom ι x) (p:Polynomial k) :
    rain ι x y s t v w (insertTime p)=
    tripod (ψ (ν₀ p)) (ψ (ν₀ p.derivative)) (ψ (ν₀ p.derivative.derivative)) := by
  let ρ := ψ.comp ν₀
  have hC (a:k) : ρ (pk a)=ι a := by rw [show ρ=_ from hψ];simp
  have hX : ρ px=x:=by rw [show ρ=_ from hψ];simp
  change _=tripod (ρ p) (ρ p.derivative) (ρ p.derivative.derivative)
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.derivative_C,map_zero,map_zero,map_zero,hC,insert_C]
    simp only [rain,delta,eval₂Hom_C]
    rfl
  | add p q hp hq =>
    simp only [map_add,hp,hq,tripod_add]
  | monomial n a hp =>
    rw [pow_succ,←mul_assoc]
    generalize pk a*px^n=P at hp ⊢
    have hx : rain ι x y s t v w («X» 0)=tripod x 1 0 := by
      unfold rain delta
      rw [eval₂Hom_X']
      rfl
    rw [map_mul,insert_X,map_mul,hp,hx,tripod_mul]
    simp only [Polynomial.derivative_mul,Polynomial.derivative_X,map_add,map_mul,map_one,
      Polynomial.derivative_one,map_zero,hX]
    congr 1 <;> ring

def Grown (p:Garden k) (a:Leaf (Polynomial Fk)) : Prop :=
  a.c=p.map ν₀ ∧ a.y=a.c.derivative ∧
  ∀ {K:Type} [Field K] (ι:k→+*K) (ψ:Fk→+*K) (x y s t v w:K),
    ψ.comp ν₀=Polynomial.eval₂RingHom ι x →
    let b:=a.map (Polynomial.eval₂RingHom ψ y)
    rain ι x y s t v w (plant p)=tripod b.c (b.one v) (b.two v w)

theorem Grown.constant (p:Polynomial k) :
    Grown (pk p) ⟨pk (ν₀ p),pk (ν₀ p.derivative),0,pk (ν₀ p.derivative.derivative),0,0⟩ := by
  refine ⟨by simp,by simp,?_⟩
  intro K _ ι ψ x y s t v w hψ
  rw [plant_C,rain_time ι ψ _ _ _ _ _ _ hψ]
  simp [Leaf.map,Leaf.one,Leaf.two]

theorem Grown.sum {p q:Garden k} {a b:Leaf (Polynomial Fk)}
    (ha:Grown p a) (hb:Grown q b) :
    Grown (p+q) ⟨a.c+b.c,a.x+b.x,a.y+b.y,a.xx+b.xx,a.xy+b.xy,a.yy+b.yy⟩ := by
  refine ⟨by simp [ha.1,hb.1],by simp [ha.2.1,hb.2.1],?_⟩
  intro K _ ι ψ x y s t v w hψ
  rw [map_add,map_add,ha.2.2 ι ψ _ _ _ _ _ _ hψ,hb.2.2 ι ψ _ _ _ _ _ _ hψ,tripod_add]
  simp only [Leaf.map,Leaf.one,Leaf.two,map_add]
  congr 1 <;> ring

end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

local notation "pk" => Polynomial.C
local notation "px" => Polynomial.X

theorem Grown.next {p:Garden k} {a:Leaf (Polynomial Fk)} (ha:Grown p a) :
    Grown (p*px) ⟨a.c*px,a.x*px,a.y*px+a.c,
      a.xx*px,a.xy*px+a.x,a.yy*px+2*a.y⟩ := by
  refine ⟨by simp [ha.1],by simp [ha.2.1,Polynomial.derivative_mul],?_⟩
  intro K _ ι ψ x y s t v w hψ
  have hy : rain ι x y s t v w («X» 1)=tripod y v w := by
    unfold rain delta
    rw [eval₂Hom_X']
    rfl
  rw [map_mul,plant_X,map_mul,ha.2.2 ι ψ _ _ _ _ _ _ hψ,hy,tripod_mul]
  simp [Leaf.map,Leaf.one,Leaf.two,map_ofNat]
  congr 1 <;> ring

theorem grow (p:Garden k) : ∃ a:Leaf (Polynomial Fk),Grown p a := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨_,.constant c⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩:=hp
    obtain ⟨b,hb⟩:=hq
    exact ⟨_,ha.sum hb⟩
  | monomial n a hp =>
    obtain ⟨b,hb⟩:=hp
    rw [pow_succ,←mul_assoc]
    exact ⟨_,hb.next⟩

theorem plant_run (ι:k→+*K) (ψ:Fk→+*K) (x y s t:K)
    (hψ:ψ.comp ν₀=Polynomial.eval₂RingHom ι x) (p:Garden k) :
    eval₂Hom ι ![x,y,s,t] (plant p) = Polynomial.eval₂RingHom ψ y (p.map ν₀) := by
  obtain ⟨a,ha⟩:=grow p
  rw [←rain_eval ι x y s t 0 0,ha.2.2 ι ψ _ _ _ _ _ _ hψ,←ha.1]
  rfl

end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

local notation "pk" => Polynomial.C
local notation "px" => Polynomial.X

variable {E G J:Garden k} {c:k}

def hold (c:k) : Four k→+*Four k := eval₂Hom C ![«X» 0,C c,«X» 2,«X» 3]

def tie (E J:Garden k) (A B:Four k) := plant E*A-B*plant J

structure Tied (c:k) (E G J:Garden k) (A B:Four k) : Prop where
  den : E.eval (pk c)≠0
  dir : G.eval (pk c)≠0
  base : B*hold c (plant E) = plant E*hold c B
  rise : tie E J A B * hold c (B*plant G)=B*plant G*hold c (tie E J A B)

theorem hold_plant (c:k) (E:Garden k) :
    hold c (plant E)=insertTime (E.eval (pk c)) := by
  have h0:(hold c).comp insertTime=insertTime := by
    apply Polynomial.ringHom_ext
    · intro a;simp [hold,insert_C]
    simp [hold,insert_X]
  suffices (hold c).comp plant=insertTime.comp (Polynomial.evalRingHom (pk c)) from
    DFunLike.congr_fun this E
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,plant_C,←RingHom.comp_apply,h0]
    simp
  simp [hold,insert_C]

theorem hold_ne (ι:k→+*K) (ψ:Fk→+*K) (x y s t:K)
    (hψ:ψ.comp ν₀=Polynomial.eval₂RingHom ι x) (h:E.eval (pk c)≠0) :
    eval₂Hom ι ![x,y,s,t] (hold c (plant E))≠0 := by
  rw [hold_plant,←plant_C,plant_run ι ψ x y s t hψ]
  have he:ν₀ (E.eval (pk c))≠0:=fun e=>h (RatFunc.algebraMap_injective k
    (e.trans (map_zero ν₀).symm))
  simpa using (map_ne_zero_iff _ ψ.injective).mpr he

theorem rain_hold (ι:k→+*K) (x y s t v w y' v' w':K) (Q:Four k) :
    rain ι x y s t v w (hold c Q)=rain ι x y' s t v' w' (hold c Q) := by
  suffices (rain ι x y s t v w).comp (hold c)=(rain ι x y' s t v' w').comp (hold c) from
    DFunLike.congr_fun this Q
  apply MvPolynomial.ringHom_ext
  · intro a;simp [rain,delta,hold]
  intro i
  fin_cases i <;> simp [hold,rain,delta]

theorem Tied.stay (h:Tied c E G J A B) (ι:k→+*K) (ψ:Fk→+*K)
    (x y s t y':K) (hψ:ψ.comp ν₀=Polynomial.eval₂RingHom ι x)
    (hb:eval₂Hom ι ![x,y,s,t] B≠0) (he:eval₂Hom ι ![x,y',s,t] (plant E)≠0) :
    eval₂Hom ι ![x,y',s,t] B ≠0 ∧ eval₂Hom ι ![x,y,s,t] (hold c (B*plant G))≠0 := by
  have ht:=congrArg (eval₂Hom ι ![x,y,s,t]) h.base
  rw [map_mul,map_mul] at ht
  have hu:=mul_ne_zero hb (hold_ne ι ψ x y s t hψ h.den)
  rw [ht] at hu
  have h₀:=right_ne_zero_of_mul hu
  refine ⟨?_,by rw [map_mul,map_mul]; exact mul_ne_zero h₀ (hold_ne ι ψ x y s t hψ h.dir)⟩
  have hu' : eval₂Hom ι ![x,y',s,t] (hold c B)≠0 := by
    rw [←rain_eval ι x y' s t 0 0,rain_hold ι _ _ _ _ _ _ y 0 0,rain_eval]
    exact h₀
  have hr:=mul_ne_zero he hu'
  rw [←map_mul,←h.base,map_mul] at hr
  exact left_ne_zero_of_mul hr

end Coal
end
end
section
set_option maxHeartbeats 400000
set_option maxRecDepth 14000
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

local notation "pk" => Polynomial.C
local notation "px" => Polynomial.X

open Cramer Cramer.Tensor
variable {P₀ R₀ L₀: Garden k} {U M:Polynomial (Frozen k)} {D₀:Polynomial k}

theorem plant_polar (J:Garden k) : Cramer.polar k (plant J) = fixedPlane k J := by
  have he : (Cramer.polar k).comp insertTime=Polynomial.C.comp (Polynomial.mapRingHom (Cramer.incl k)) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [insert_C,polar]
    simp [insert_X,polar]
  suffices (Cramer.polar k).comp plant=Polynomial.mapRingHom (Polynomial.mapRingHom (Cramer.incl k)) from
    DFunLike.congr_fun this J
  apply Polynomial.ringHom_ext
  · intro a;rw [RingHom.comp_apply,plant_C,←RingHom.comp_apply,he];simp
  simp [polar]

def freeze_at (c:k) : Garden (Frozen k)→+*Garden (Frozen k) :=
  Polynomial.C.comp (Polynomial.evalRingHom (pk (Cramer.incl k c)))

@[simp] theorem freeze_const (c:k) (p:Polynomial (Frozen k)) :
    freeze_at c (pk p)=pk p := by simp [freeze_at]

theorem hold_polar (c:k) (J:Four k) :
    Cramer.polar k (hold c J)=freeze_at c (Cramer.polar k J) := by
  suffices (Cramer.polar k).comp (hold c)=(freeze_at c).comp (Cramer.polar k) from DFunLike.congr_fun this J
  apply MvPolynomial.ringHom_ext
  · intro a;simp [polar,hold]
  intro i;fin_cases i <;> simp [polar,hold,freeze_at]

theorem beam_tied {C₁ C₂:Four k} (hu:U≠0)
    (hh:pk U * Cramer.polar k C₁=pk M * Cramer.polar k C₂) (c:k) :
    C₁*hold c C₂=C₂*hold c C₁ := by
  have he:=congrArg (freeze_at c) hh
  rw [map_mul,map_mul,freeze_const,freeze_const] at he
  apply polar_injective k
  rw [map_mul,map_mul,hold_polar,hold_polar]
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hu)
  linear_combination freeze_at c (Cramer.polar k C₂)*hh - Cramer.polar k C₂*he

theorem fixed_mul (a b:Garden k) :
    fixedPlane k (a*b)=fixedPlane k a*fixedPlane k b := by
  simp only [fixedPlane,Polynomial.map_mul]

theorem tie_polar (hp:U≠0) (hd:D₀≠0)
    (hb:Cramer.polar k B=pk U*fixedPlane k P₀)
    (ha:pk (D₀.map (Cramer.incl k))*Cramer.polar k A =
      pk U*fixedPlane k R₀+pk M*(fixedPlane k P₀*fixedPlane k L₀))
    (c:k) (he:(pk D₀*P₀).eval (pk c)≠0) (hg:(P₀*L₀).eval (pk c)≠0) :
    Tied c (pk D₀*P₀) (P₀*L₀) R₀ A B := by
  have h : fixedPlane k (pk D₀*P₀)=pk (D₀.map (Cramer.incl k))*fixedPlane k P₀ := by
    simp [fixedPlane]
  have hD : D₀.map (Cramer.incl k) ≠0 := (Polynomial.map_ne_zero_iff (Cramer.incl k).injective).mpr hd
  refine ⟨he,hg,beam_tied (M:=U) hD ?_ c,beam_tied (M:=M) hp ?_ c⟩
  · rw [plant_polar,h,hb];ring
  simp only [tie,map_sub (Cramer.polar k),map_mul (Cramer.polar k),plant_polar,h,hb]
  rw [fixed_mul]
  linear_combination pk U*fixedPlane k P₀*ha
end Coal
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

local notation "pk" => Polynomial.C
local notation "px" => Polynomial.X

open Cramer Cramer.Tensor
variable {P₀ R₀ L₀: Garden k} {U M:Polynomial (Frozen k)} {D₀:Polynomial k}

theorem choose_seed [Infinite k] {E G:Garden k} (he:E≠0) (hg:G≠0) :
    ∃ c:k,E.eval (pk c)≠0 ∧ G.eval (pk c)≠0 := by
  let F := E*G
  by_contra! h
  apply (Set.infinite_range_of_injective (Polynomial.C_injective (R:=k))).not_finite
  apply F.roots.toFinset.finite_toSet.subset
  rintro _ ⟨c,rfl⟩
  refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero he hg)).mpr ?_)
  rw [Polynomial.IsRoot,Polynomial.eval_mul]
  by_cases hc:E.eval (pk c)=0
  · rw [hc,zero_mul]
  rw [h c hc,mul_zero]

theorem lean_degree (P:Garden k) : (fixedPlane k P).natDegree=P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective (Cramer.incl k) (Cramer.incl k).injective) P

theorem meadow (f:Polynomial k→+*K) (hf:Function.Injective f)
    (hp:0<P₀.natDegree) (hc:IsRelPrime (fixedPlane k P₀) (fixedPlane k R₀)) :
    IsCoprime (P₀.map f) (R₀.map f) := by
  have ht : 0<(P₀.map f).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective hf]
    exact hp
  by_contra hn
  have hz:=Polynomial.resultant_eq_zero_iff.mpr
    ⟨Or.inl (Polynomial.ne_zero_of_natDegree_gt ht),hn⟩
  rw [Polynomial.natDegree_map_eq_of_injective hf,Polynomial.natDegree_map_eq_of_injective hf,
      Polynomial.resultant_map_map] at hz
  have hr:=hf (hz.trans (map_zero f).symm)
  have hp':0<(fixedPlane k P₀).natDegree:=by rw [lean_degree];exact hp
  have he:=Koala29.Contact.resultant_ne_of_isRelPrime hp'
    (lean_degree R₀).le hc
  apply he
  rw [lean_degree,fixedPlane,fixedPlane,Polynomial.resultant_map_map,hr,map_zero]

theorem meadow_ne {P Q:Polynomial K} {a:K} (h:IsCoprime P Q)
    (hp:P.eval a=0) : Q.eval a≠0 := by
  exact ((h.map (Polynomial.evalRingHom a)).ne_zero_or_ne_zero).resolve_left (not_not.mpr hp)

end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

local notation "pk" => Polynomial.C
local notation "px" => Polynomial.X

variable {E G J:Garden k} {c:k}

structure Model (a:Patch (Polynomial Fk)) (E G J:Garden k) : Prop where
  den : Grown E a.E
  dir : Grown G a.G
  num : Grown J a.B

theorem model_for (E G J:Garden k) : ∃ a:Patch (Polynomial Fk),Model a E G J := by
  obtain ⟨e,he⟩:=grow E
  obtain ⟨g,hg⟩:=grow G
  obtain ⟨r,hr⟩:=grow J
  exact ⟨⟨e,g,r⟩,he,hg,hr⟩

theorem Model.fits {a:Patch (Polynomial (RatFunc k))} (hm:Model a E G J) (ι:k→+*K) (ψ:Fk→+*K)
    {s t u:K} (hψ:ψ.comp ν₀=Polynomial.eval₂RingHom ι x) (ho:Orbit ι x y s t v w u A B)
    (b r q:K) :
    (a.map (Polynomial.eval₂RingHom ψ y)).Fits v w u b r q ↔
      rain ι x y s t v w (tie E J A B) =
        rain ι x y s t v w (B*plant G)*tripod b r q := by
  let e:=rain ι x y s t v w
  have hb:IsUnit (e B) := (rain_unit ι x y s t v w B).mpr ho.1
  have he (j g l z d:Dual (Dual K)) :
      (j*(e B*z)-e B*l=e B*g*d) ↔ (j*z-l=g*d) := by
    rw [show j*(e B*z)-e B*l=e B*(j*z-l) by ring,mul_assoc,hb.mul_right_inj]
  rw [tie,map_sub,map_mul,map_mul,map_mul,rain_orbit ι ho,he,
      hm.den.2.2 ι ψ _ _ _ _ _ _ hψ,hm.dir.2.2 ι ψ _ _ _ _ _ _ hψ,hm.num.2.2 ι ψ _ _ _ _ _ _ hψ,
      tripod_mul,tripod_mul,tripod_sub,tripod_eq]
  simp only [Patch.Fits,Patch.lin,Patch.dot,Patch.ddot,Patch.map]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨h1,by linear_combination h2,by linear_combination h3⟩
  rintro ⟨h1,h2,h3⟩
  exact ⟨h1,by linear_combination h2,by linear_combination h3⟩

theorem Tied.travels {a:Patch (Polynomial (RatFunc k))} (h:Tied c E G J A B) (hm:Model a E G J) :
    Travels a A B := by
  intro L _ ι ψ x y s t v w u hψ ho hG z hz
  rw [hm.dir.1,←plant_run ι ψ x y s t hψ] at hG
  rw [hm.den.1,←plant_run ι ψ x z s t hψ] at hz
  obtain ⟨hb,hb'⟩:=h.stay ι ψ x y s t z hψ ho.1 hz
  refine ⟨hb,?_⟩
  intro v' w' u' b r q hr hh
  rw [hm.fits ι ψ hψ ho] at hh
  rw [hm.fits ι ψ hψ hr]
  let d:=tripod b r q
  let U:=B*plant G
  let V:=tie E J A B
  let e:=rain ι x y s t v w
  let l:=rain ι x z s t v' w'
  have hU:IsUnit (e U) := (rain_unit ι x y s t v w U).mpr (by unfold U;rw [map_mul];exact mul_ne_zero ho.1 hG)
  have hC:IsUnit (e (hold c U)) := (rain_unit ι x y s t v w (hold c U)).mpr hb'
  have hm':e (hold c V)=d*e (hold c U) := by
    apply hU.mul_left_cancel
    rw [←map_mul,←h.rise,map_mul,hh,mul_assoc]
  apply hC.mul_right_cancel
  change l V * e (hold c U)=l U*d*e (hold c U)
  rw [rain_hold ι x y s t v w z v' w',←map_mul,h.rise,map_mul,
    rain_hold ι x z s t v' w' y v w,hm',mul_assoc,rain_hold ι x y s t v w z v' w']

end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

local notation "pk" => Polynomial.C
local notation "px" => Polynomial.X

open Cramer Cramer.Tensor
variable {P₀ R₀ L₀: Garden k} {U M:Polynomial (Frozen k)} {D₀:Polynomial k}

theorem many_simple [IsAlgClosed L]
    (f:Fk→+*L) {a:Patch (Polynomial (RatFunc k))}
    (hm:Model a (pk D₀*P₀) (P₀*L₀) R₀)
    (hd:4≤P₀.natDegree)
    (hp:IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hl:IsRelPrime (fixedPlane k P₀) (fixedPlane k L₀))
    (hr:IsRelPrime (fixedPlane k P₀) (fixedPlane k R₀)) :
    ∃ I:Finset L,4≤I.card ∧ ∀x∈I,(a.map (Polynomial.mapRingHom f)).SimpleAt x := by
  let φ:=f.comp ν₀
  have hf:Function.Injective φ := f.injective.comp (RatFunc.algebraMap_injective k)
  have hn:0<P₀.natDegree:=by omega
  have he:(P₀.map φ).natDegree=P₀.natDegree:=Polynomial.natDegree_map_eq_of_injective hf _
  have hder:fixedPlane k P₀.derivative=(fixedPlane k P₀).derivative:=by
    simp [fixedPlane,Polynomial.derivative_map]
  rw [←hder] at hp
  have hs:=meadow φ hf hn hp
  rw [←Polynomial.derivative_map] at hs
  have hsep : (P₀.map φ).Separable := hs
  refine ⟨(P₀.map φ).roots.toFinset,?_,?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,he]
    exact hd
  intro r hr'
  have hP : (P₀.map φ).eval r=0 :=
    (Polynomial.mem_roots (Polynomial.ne_zero_of_natDegree_gt
      (show 0<(P₀.map φ).natDegree by omega))).mp (Multiset.mem_toFinset.mp hr')
  have hy:((P₀*L₀).map φ).derivative.eval r≠0 := by
    rw [Polynomial.map_mul,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_mul,hP,zero_mul,add_zero]
    exact mul_ne_zero (meadow_ne hs hP) (meadow_ne (meadow φ hf hn hl) hP)
  have he' : (a.E.c.map f).eval r=0 := by
    rw [hm.den.1,Polynomial.map_map,Polynomial.map_mul,Polynomial.eval_mul,hP,mul_zero]
  have hg' : (a.G.c.map f).eval r=0 := by
    rw [hm.dir.1,Polynomial.map_map,Polynomial.map_mul,Polynomial.eval_mul,hP,zero_mul]
  have hg'' : (a.G.c.map f).derivative.eval r≠0 := by
    rw [hm.dir.1,Polynomial.map_map];exact hy
  refine ⟨he',hg',?_,hg'',?_⟩
  · change (a.G.y.map f).eval r ≠0
    rw [hm.dir.2.1,←Polynomial.derivative_map]
    exact hg''
  change (a.B.c.map f).eval r≠0
  rw [hm.num.1,Polynomial.map_map]
  exact meadow_ne (meadow φ hf hn hr) hP

end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

variable {H: MvPolynomial (Fin 4) (Polynomial k)}
variable {R:Type} [CommRing R]

local notation "Fk" => RatFunc k
local notation "ν₀" => (algebraMap (Polynomial k) (RatFunc k))

local notation "pk" => Polynomial.C
local notation "px" => Polynomial.X

open Cramer Cramer.Tensor
variable {P₀ R₀ L₀: Garden k} {U M:Polynomial (Frozen k)} {D₀:Polynomial k}

theorem coprime_rem (h:IsRelPrime A B)
    (hf:(fixedPlane k P₀).IsPrimitive) (hd:D₀≠0)
    (hb:Cramer.polar k B=pk U*fixedPlane k P₀)
    (ha:pk (D₀.map (Cramer.incl k))*Cramer.polar k A =
      pk U*fixedPlane k R₀+pk M*(fixedPlane k P₀*fixedPlane k L₀)) :
    IsRelPrime (fixedPlane k P₀) (fixedPlane k R₀) := by
  have he : fixedPlane k P₀∣Cramer.polar k B := by rw [hb];exact dvd_mul_left (fixedPlane k P₀) (pk U)
  have hn : D₀.map (Cramer.incl k)≠0:=(Polynomial.map_ne_zero_iff (Cramer.incl k).injective).mpr hd
  have hr : IsRelPrime (fixedPlane k P₀) (pk (D₀.map (Cramer.incl k))*Cramer.polar k A) :=
    IsRelPrime.mul_right (prim_relConst hf hn) ((polar_prime h).symm.of_dvd_left he)
  intro Q hp hq
  apply hr hp
  rw [ha]
  obtain ⟨p,hp⟩:=hp
  obtain ⟨q,hq⟩:=hq
  refine ⟨pk U*q+pk M*(p*fixedPlane k L₀),?_⟩
  rw [hp,hq]
  ring

theorem fixed_obstruction [Infinite k] [CharP k 2130706433]
    (h:Firm Γ g S T I site value A B) (hs:Seal A B)
    (hp:4≤(fixedPlane k P₀).natDegree) (hf:(fixedPlane k P₀).IsPrimitive)
    (hq:IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hb:Cramer.polar k B=pk U*fixedPlane k P₀)
    (hd:D₀≠0) (hn:L₀≠0) (hl:IsRelPrime (fixedPlane k P₀) (fixedPlane k L₀))
    (ha:pk (D₀.map (Cramer.incl k))*Cramer.polar k A =
      pk U*fixedPlane k R₀+pk M*(fixedPlane k P₀*fixedPlane k L₀)) : False := by
  have hr:=coprime_rem h.reduced hf hd hb ha
  have hu:U≠0:=by
    have he:=(map_ne_zero_iff _ (polar_injective k)).mpr h.live
    rw [hb] at he
    exact Polynomial.C_ne_zero.mp (left_ne_zero_of_mul he)
  rw [lean_degree] at hp
  have hP:=Polynomial.ne_zero_of_natDegree_gt (show 0<P₀.natDegree by omega)
  have hE:=mul_ne_zero (Polynomial.C_ne_zero.mpr hd) hP
  have hG:=mul_ne_zero hP hn
  obtain ⟨c,he,hg⟩:=choose_seed hE hG
  obtain ⟨a,hm⟩:=model_for (pk D₀*P₀) (P₀*L₀) R₀
  have ht:Travels a A B:=(tie_polar hu hd hb ha c he hg).travels hm
  let L:=AlgebraicClosure Fk
  let f:=algebraMap Fk L
  let i:=f.comp (RatFunc.C:k→+*Fk)
  letI : Infinite L:=Infinite.of_injective i i.injective
  have h₂k:(2:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have h₂:(2:L)≠0:=by simpa [map_ofNat] using (map_ne_zero_iff _ i.injective).mpr h₂k
  obtain ⟨I,hn,hp⟩:=many_simple f hm hp hq hl hr
  exact no_line hs ht (by rw [hm.den.1];exact (Polynomial.map_ne_zero_iff
    (RatFunc.algebraMap_injective k)).mpr hE) (by rw [hm.dir.1];exact
    (Polynomial.map_ne_zero_iff (RatFunc.algebraMap_injective k)).mpr hG) f I hn hp h₂

end Coal
end
section
namespace Coal
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow
variable {Γ:Finset k} {g:k→Polynomial k} {I:Finset α} {site value:α→k}
  {S T:k→k} {A B:Four k} {F:Fraction k}


open Aster71.Plane.Quad
variable {K L:Type} [Field K] [Field L]
variable {P Q:Four k} {x y v z w : K}

theorem flip_brisk (A B D:Four k) :
    flip23 (brisk A B D)=brisk (flip23 A) (flip23 B) (flip23 D) := by
  rw [brisk,map_add,map_mul,map_mul,flip_pder (.inl rfl),flip_pder (.inr rfl)];rfl
theorem flip_wind_all (A B:Four k) :
    flip23 (wind A B)=wind (flip23 A) (flip23 B) := by
  simp only [wind,map_add,map_sub,map_mul,flip_pder (j:=0) (.inl rfl),flip_pder (j:=1) (.inr rfl)]
theorem flip_storm_all (A B:Four k) :
    flip23 (storm A B)=storm (flip23 A) (flip23 B) := by
  simp only [storm,map_mul,map_sub,map_ofNat,flip_brisk,flip_wind_all]

theorem orbit_flip_iff (ι:k→+*K) (x y s t v w u:K) :
    Orbit ι x y t s v w u (flip23 A) (flip23 B) ↔ Orbit ι x y s t v w u A B := by
  have he: (eval₂Hom ι ![x,y,t,s]).comp (flip23 (k:=k))=eval₂Hom ι ![x,y,s,t]:=by
    apply MvPolynomial.ringHom_ext
    · intro a;rw [RingHom.comp_apply,flip_const,eval₂Hom_C,eval₂Hom_C]
    intro i
    rw [RingHom.comp_apply,flip_var,eval₂Hom_X',eval₂Hom_X']
    fin_cases i <;> rfl
  have he' (P:Four k) : eval₂Hom ι ![x,y,t,s] (flip23 P)=eval₂Hom ι ![x,y,s,t] P:=
    DFunLike.congr_fun he P
  simp only [Orbit,←flip_storm_all,←flip_wind_all,he']

theorem Seal.flip (hs:Seal A B) : Seal (flip23 A) (flip23 B) := by
  obtain ⟨D,hd,K,_,ι,ψ,x,y,s,t,v,w,u,hψ,ho,hi,hr⟩:=hs
  exact ⟨D,hd,K,_,ι,ψ,x,y,t,s,v,w,u,hψ,(orbit_flip_iff ..).mpr ho,hi,
    fun _ _ _ _ hh=>hr _ _ _ _ ((orbit_flip_iff ..).mp hh)⟩
end Coal
end
end
end Aster71.Plane.Cubic.Grid.Generic
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
open Origin
open Euler.Simple (applyTo)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
open Euler.Simple Cubic.Grid.Generic
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
def TripleLimit (k:Type) [Field k] : Prop :=
  ∀ {α:Type} {Γ: Finset k} {g:k→k[X]} {S T:k→k} {I:Finset α} {site value:α→k} {A B:Form k}
    {P₀:k[X][X]} {U:(Frozen k)[X]}, Firm Γ g S T I site value A B →
    6=max (degreeOf 1 A) (degreeOf 1 B+1) → (fixedPlane k P₀).natDegree=5 →
    (fixedPlane k P₀).IsPrimitive → polar k B=C U*fixedPlane k P₀ →
    overlap (fixedPlane k P₀) (angular k A B 5)=3 → Coal.Seal A B → False

theorem Firm.is_full (h : Firm Γ g S T I site value A B)
    (ht:TripleLimit k) (hs:Coal.Seal A B) (hd:e+1=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl:4≤e) (hu:e≤6)
    (hp : (fixedPlane k P₀).natDegree=e) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀) :
    e≤5 ∧ fixedPlane k P₀ ∣ angular k A B e := by
  rcases h.flat_late hd hl hu hp hf hB with ⟨rfl,hw⟩|⟨rfl,hq⟩
  · exact ⟨by decide,hw⟩
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hn
  have hn' := right_ne_zero_of_mul hn
  let q := overlap (fixedPlane k P₀) (angular k A B 5)
  have hq' : q≤5 := (overlap_le hn').trans hp.le
  have h₃ : q≠3 := fun hx => ht h hd hp hf hB hx hs
  have h₄ : q≠4 := fun hx => h.no_angle_four_six hd hp hf hB hx
  refine ⟨le_rfl, full_common hn' hf ?_⟩
  change q=_
  change 3≤q at hq
  omega

theorem Firm.no_static_high (h : Firm Γ g S T I site value A B)
    (ht:TripleLimit k) (hs:Coal.Seal A B) (hd:e+1=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hl:4≤e) (hu:e≤6) (he:degreeOf 1 B=e) (hflat:Cross.Flat B) : False := by
  obtain ⟨P,U,hp,hf,hB⟩ := h.still_den hflat
  rw [he] at hp
  obtain ⟨hle,h₁⟩:=h.is_full ht hs hd hl hu hp hf hB
  obtain ⟨σ,hσ⟩ := flip23_lift k
  have hd' : e+1=max (degreeOf 1 (flip23 A)) (degreeOf 1 (flip23 B)+1) := by
    rw [show degreeOf 1 (flip23 A)=degreeOf 1 A from flip_degree A 1,
        show degreeOf 1 (flip23 B)=degreeOf 1 B from flip_degree B 1,←hd]
  have h₂ := (h.flip_tensor.is_full ht hs.flip hd' hl hu hp hf (hσ.static hB)).2
  have h₃ : fixedPlane k P ∣ angularT k A B e := by
    have h' := Polynomial.map_dvd (mapRingHom σ) h₂
    rwa [Tensor.fixed_plane_map hσ.1,hσ.back] at h'
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hn
  have hb : (polar k B).natDegree+1=e+1 := by
    rw [hB,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_C,zero_add,hp]
  have hv : fixedPlane k P ∣ polar k B := by rw [hB]; exact dvd_mul_left (fixedPlane k P) (C U)
  have hk := h.simple_all hd (by omega) (by omega) hb hv hf
  obtain ⟨D,R,L,M,hD,_,hL,_,hi,hx⟩ :=
    h.full_line hd (by omega) (by omega) rfl hp hf hB (h.angular_ne hp hB) h₁ h₃
  exact Coal.fixed_obstruction h hs (by omega) hf hk hB hD hL hi hx

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Cross
set_option backward.isDefEq.respectTransparency true
open Polynomial Filter Cramer Flux
open scoped Classical
variable {k : Type} [Field k]
variable {A B F G P Q: Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {w : ℕ} {W : Fin 4 → Fin 4 → k[X]} {ξ : k}
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
theorem Lit.energy_ne [Infinite k] [CharP k 2130706433] (hL:Lit ξ P Q)
    (h:Firm Γ g S T I site value A B) (hc:Crossed ξ A B P Q) (hs:Small A B)
    (hp:Plucker B W w) (ho:Operates A B W) : energy A W≠0 := by
  obtain ⟨y,hh,s,t,ht⟩:=(Filter.Eventually.and hL (hub h hc)).exists
  have hv:=ht.align h hc hs
  exact thaw hp ho h.num.2 h.den.2 (ξ:=ξ) (y:=y) (P:=P) (Q:=Q)
    ht.good (hs.den y s t) hv.num hv.den (by
      obtain ⟨a,b,c,d,hg⟩:=hh
      exact ⟨a,b,c,d,left_ne_zero_of_mul hg⟩)

theorem Lit.det_ne [Infinite k] [CharP k 2130706433] (hL:Lit ξ P Q)
    (h:Firm Γ g S T I site value A B) (hc:Crossed ξ A B P Q) (hs:Small A B) :
    ∃ y:k,(Flux.plane 0 0 B).eval (C y)*(Flux.plane 1 1 B).eval (C y) -
      (Flux.plane 0 1 B).eval (C y)*(Flux.plane 1 0 B).eval (C y) ≠ 0 := by
  obtain ⟨y,⟨a,b,c,d,hg⟩,s,t,ht⟩:=(Filter.Eventually.and hL (hub h hc)).exists
  have hv:=ht.align h hc hs
  refine ⟨y,?_⟩
  have hd := unfreeze h.den.2 (ξ:=ξ) (y:=y) (s:=a) (t:=b) (p:=c) (q:=d)
    (Q:=Q) ht.good (hs.den y s t) hv.den (right_ne_zero_of_mul hg)
  rwa [plate,eval_sub,eval_mul,eval_mul] at hd

theorem Lit.plate_ne [Infinite k] [CharP k 2130706433] (hL:Lit ξ P Q)
    (h:Firm Γ g S T I site value A B) (hc:Crossed ξ A B P Q) (hs:Small A B) :
    plate B ≠ 0 := by
  obtain ⟨y,h₁⟩:=hL.det_ne h hc hs
  intro he
  have hh:=congrArg (eval (C y)) he
  rw [plate,eval_sub,eval_mul,eval_mul,eval_zero] at hh
  exact h₁ hh

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Cross
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Cramer Cramer.Flux
open MvPolynomial (degreeOf)
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433] [Infinite k]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form k} {e w : ℕ} {W : Fin 4 → Fin 4 → k[X]}
    {H : k[X][X]} {D E : (Flux.R k)[X]} {F : Flux.R k}
open Cross
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
section
theorem Firm.flux_cubic (h : Firm Γ g S T I site value A B)
    (he : 4≤e) (he' : e≤5) (hd : e+2=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=e) (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0)
    (hs : ∀ P : (Flux.R k)[X], P ∣ polar k B → P.IsPrimitive → IsRelPrime P P.derivative) :
    ∃ H D F, Parts I site value B w H D F ∧ D.natDegree=1 ∧ IsRelPrime D (energy A W) ∧
      H.natDegree+1=e ∧ liftPlane H ∣ energy A W ∧
      ∀ J G:k[X][X], H=J*G → 1≤J.natDegree → J.natDegree≤G.natDegree → False := by
  obtain ⟨H,D,F,parts,hq,hq',hrel⟩ := h.flux_linear he he' hd hB hp t ho hD hE hs
  have hk : H.natDegree+1=e := by
    simpa only [parts.eq,natDegree_C_mul parts.hu,natDegree_mul parts.hp.ne_zero parts.hq.ne_zero,
      lift_nat,hq] using hB
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hl : degreeOf 1 B+2≤e+2 := by rw [←polar_natDegree,hB]
  have ht : Lens.Sieve.River.Chart Γ g S T A B e :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  have hμ' := (radial_budget (μ:=μ) h.reduced h.live hd hB le_rfl h.sites
    (fun i _ => (hμ i).1) 132162).1
  have hh : (e+2)*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  rw [mul_comm] at hh
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨q,_⟩ := h.sieve_data hd hμ
  have hw : Lens.Sieve.Data Γ g S T I site value (law A B) (e+2) 1 132162 μ :=
    ⟨q.ne,Lens.law_slope h.num.2 h.den.2 h.live hd hl,q.velocity,q.fst,q.snd,
     q.lower,q.upper,q.inj,h.degrees,q.zero⟩
  have hi : 178305≤I.card := by
    have := h.large
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have z : Flux.Scene Γ g S T I site value A B μ e r :=
    ⟨ht,hw,Lens.Sieve.River.cuts_of_firm h hd,h.hits,hi,h.size,hμ',hr⟩
  have hu : ∀ J G:k[X][X], H=J*G → 1≤J.natDegree → J.natDegree≤G.natDegree → False :=
    fun J G hh hb hc => z.still he he' hB (polar_weights A B 132162) h.reduced hp parts hq hs hh hb hc
  refine ⟨H,D,F,parts,hq,hq',hk,?_,hu⟩
  obtain ⟨s,t',h₁,h₂,J,«Z»,_,hi'⟩ := ho.twist hp hD
  have hn : C (marks W (C s) (C t'))*liftPlane «Z» ≠ 0 := by
    rw [← hi']
    exact mul_ne_zero (C_ne_zero.mpr (Polynomial.map_ne_zero (mul_ne_zero h₁ h₂))) hE
  exact lift_contains parts.hp (by omega) hu hrel
    (Polynomial.map_ne_zero (mul_ne_zero h₁ h₂)) (C_ne_zero.mp (left_ne_zero_of_mul hn)) hi'

end
section
theorem Firm.flux_resolve (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=4)
    {μ : ι → ℕ}
    (hμ : ∀ i, MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B) ∧
      ¬ MvPolynomial.C («X»-C (site i))^(μ i+1) ∣ tube (site i) (value i) (law A B))
    (hu : ∀i∈I,μ i≤6)
    {a : ι→Mark} {x y w r n j : ℕ} {«Z» : (Flux.R k)[X]}
    (z : AngleData I site value μ a 3 132162 x y w r «Z»)
    (ht : altitude 132162 (law A B)=132162*6+r) (hn : 6+6*j≤n) :
    Resolve I μ a r w n j := by
  have hz : Koala29.Contact.Syl.weighted «Z» 132162 (3*132162+r+w) := by
    rw [←crest_weighted_iff]
    have := z.budget
    omega
  obtain ⟨Δ,hΔ,hs,hh⟩ := hits_more (n:=n) (j:=j) h.sites h.inj h.degrees h.hits z.ne hz z.order
  have hl : degreeOf 1 B+2≤6 := by rw [←polar_natDegree,hB]
  unfold Resolve
  rw [←ht]
  refine h.lens_window hd hl hμ Δ hΔ _ _ _ _ _ Dp Dp Dp
    Dp Dp ?_ ?_ hh
  · have := h.large
    have hx := z.low
    omega
  intro i hi
  have he := hu i hi
  have hm := Nat.mul_le_mul_left j (show μ i-(a i).s≤6 by omega)
  rw [mul_comm j 6] at hm
  omega

theorem Firm.flux_six (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=4)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0)
    (hs : ∀ P : (Flux.R k)[X], P ∣ polar k B → P.IsPrimitive → IsRelPrime P P.derivative) :
    False := by
  obtain ⟨H,D,F,parts,hq,_,hk,he,ht⟩ :=
    h.flux_cubic (by decide : 4≤4) Dp hd hB hp t ho hD hE hs
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hu := (radial_budget (μ:=μ) h.reduced h.live hd hB Dp h.sites
    (fun i _ => (hμ i).1) 132162).1
  have hh : 6*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  rw [mul_comm] at hh
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hh
  have hwt := polar_weights A B 132162
  rw [hr,mul_comm 132162] at hwt
  have hA : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  obtain ⟨a,x,y,«Z»,z,_⟩ := parts.angle_data (p:=3) (N:=132162) (h:=r) t h.num.2 h.den.2 hA (show H.natDegree=3 by omega)
    Dp Dp ht hq hE he hwt.1 hwt.2 h.sites (fun i _ => (hμ i).1)
  exact solar_six h.size hu z.good z.space z.one z.center
    (h.flux_resolve hd hB hμ hu z hr (by decide : 6+6*18≤459))
    (h.flux_resolve hd hB hμ hu z hr (by decide : 6+6*16≤455))

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
section
open Polynomial Filter
open scoped Classical
section
open Finset Tensor Koala29.Contact.Syl
variable {K : Type} [Field K] {P D «Z» : (Polynomial K)[X]} {F : (Polynomial K)}
    {ι : Type} {I : Finset ι} {site value : ι→K} {μ : ι→ℕ} {a : ι→Mark}
    {x w h N : ℕ}
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
theorem Records.cross_weight (z : Records I site value P D F a)
    (hp : P.IsPrimitive) (hd : P.natDegree=4) (hi : Set.InjOn site ↑I)
    (hw : weighted P N (4*N+x)) (hr : IsRelPrime P «Z»)
    (he : ∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) «Z») (μ i-(a i).s))
    (hn : «Z»≠0) (hc : x+Aster71.Plane.Cramer.crest N «Z» ≤ 3*N+h+w) :
    («Z».natDegree=3 → x≤h+w) ∧
    4*x+(∑i∈I,(a i).s*(μ i-(a i).s)) ≤ 12*N+4*(h+w)+«Z».natDegree*x := by
  have h₁ := crest_floor (N:=N) hn
  refine ⟨fun hj => by rw [hj] at h₁;omega,?_⟩
  have hu := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<P.natDegree)
    (show «Z».natDegree≤«Z».natDegree from le_rfl) hr
  have ht : ∑i∈I,(a i).s*(μ i-(a i).s) ≤ (resultant P «Z»).natDegree := by
    refine charge_length hu hi ?_
    intro i hI
    have h := (z i hI).1
    have h₀ := h.bounds (moved_full _ _ hp)
    rw [moved_natDegree] at h₀
    rw [←xd_taylor,←moved_resultant (site i) (value i) (show «Z».natDegree≤«Z».natDegree from le_rfl)]
    exact order_resultant (h₀.1.trans h₀.2.1) h.ord.low (he i hI)
  obtain ⟨r,h₂⟩ := Nat.exists_eq_add_of_le h₁
  change (∑i∈I,(a i).s*(μ i-(a i).s)) ≤ (resultant P «Z» P.natDegree «Z».natDegree).natDegree at ht
  rw [hd] at ht
  have h₃ := ht.trans (degree_resultant hw (crest_weighted_iff.mp h₂.le))
  omega
end
section
open Finset Lens
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
def freight (s v i : ℕ) := max (s-i) (if i<v then 1 else 0)

def reserve (s v : ℕ) :=
  let a := freight s v 0
  let b := freight s v 1
  let c := freight s v 2
  let d := freight s v 3
  let e := freight s v 4
  min (min (min (e+e+c+a) (e+e+b+b)) (min (e+d+d+a) (e+d+c+b)))
    (min (d+d+d+b) (d+d+c+c))

def edge (s v : ℕ) := if s=2 ∧ v=3 then 1 else 0

structure Tariff where
  t : ℕ
  r : ℕ
  c : ℕ
  g : ℕ
  z : ℕ
  i : ℕ

def Tariff.price (p : Tariff) (h : Bool) (u s v r t : ℕ) :=
  p.t*t+p.r*r+p.c*((s-1)*s+(v-s)+(if h then edge s v else 0))+
    p.g*(if v=4 then s else 0)+p.z*(s*(u-s))+p.i*(if h then 0 else reserve s v)

abbrev Examine (p : Tariff) (h : Bool) (f : ℕ→ℕ) :=
  ∀u:Fin 8, ∀s v:Fin 5, ∀r:Fin 2, ∀z:Bool,
    s.val ≤ v.val → (s.val=0 → v.val=0) →
    (z=true → u.val-1 ≤ s.val+r.val ∧ u.val ≤ v.val+r.val) →
    f u ≤ p.price h u s v r (minimumT u s r z)

variable {p : Tariff} {b : Bool} {f : ℕ→ℕ}
    {ι : Type} {I : Finset ι} {μ : ι → ℕ} {a : ι → Mark} {x y h w m o : ℕ}

theorem Examine.lower (hz : Examine p b f) {u : ℕ} {a : Mark}
    (h : a.good 4 1 u) (hu : u≤7) :
    f u ≤ p.price b u a.s a.v a.r a.t := by
  obtain ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩,h₇,h₈⟩ := h
  let j := decide (a.t=0)
  have hw : j=true ↔ a.t=0 := by simp [j]
  have hi := hz ⟨u,by omega⟩ ⟨a.s,by omega⟩ ⟨a.v,by omega⟩ ⟨a.r,by omega⟩ j h₁ h₃
    (fun hh => by dsimp; have he := hw.mp hh; have := h₈ he; omega)
  have hx : minimumT u a.s a.r j ≤ a.t := by
    simp [minimumT,hw]
    split <;> omega
  have hx' := Nat.mul_le_mul_left p.t hx
  refine hi.trans ?_
  simp only [Tariff.price]
  omega

structure Dues (I : Finset ι) (μ : ι→ℕ) (a : ι→Mark) (x y h w m : ℕ) (b : Bool) : Prop where
  size : I.card≤262144
  low : ∀i∈I,μ i≤7
  spot : ∀i∈I,(a i).good 4 1 (μ i)
  space : x+y+(∑i∈I,(a i).t) ≤ 132162+h
  one : w+(∑i∈I,(a i).r) ≤ 132162+2*y
  center : (∑i∈I,(a i).crux 4) ≤ 4*132162+5*x
  degree : m≤3
  ceil : m=3 → x≤h+w
  cross : 4*x+(∑i∈I,(a i).s*(μ i-(a i).s)) ≤ 12*132162+4*(h+w)+m*x
  disc : (∑i∈I,((a i).fee+(if b then edge (a i).s (a i).v else 0))) ≤ 12*132162+6*x
  fresh : (∑i∈I,if b then 0 else reserve (a i).s (a i).v) ≤ 6*132162+4*x
  window : Window I μ (fun _ => 137) (132162*7+h) 7 369 182 10315 (137*178305)

theorem Dues.total (z : Dues I μ a x y h w m b)
    (hz : Examine p b f)
    (hf : ∀u:ℕ,u≤7 → fee 7 369 182 10315 137 u ≤ f u + o) :
    (∑i∈I,fee 7 369 182 10315 137 (μ i)) ≤
      p.t*(∑i∈I,(a i).t) + p.r*(∑i∈I,(a i).r) +
      p.c*(∑i∈I,((a i).fee+(if b then edge (a i).s (a i).v else 0))) +
      p.g*(∑i∈I,(a i).crux 4) + p.z*(∑i∈I,(a i).s*(μ i-(a i).s)) +
      p.i*(∑i∈I,if b then 0 else reserve (a i).s (a i).v) + I.card*o := by
  have h' (i : ι) (hi : i∈I) : fee 7 369 182 10315 137 (μ i) ≤
      p.price b (μ i) (a i).s (a i).v (a i).r (a i).t + o :=
    (hf (μ i) (z.low i hi)).trans (Nat.add_le_add_right (hz.lower (z.spot i hi) (z.low i hi)) _)
  refine (sum_le_sum h').trans ?_
  simp only [Tariff.price,Mark.fee,Mark.crux,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul]
  exact le_rfl
end
section
open Finset Tensor Koala29.Contact.Syl
section
variable {K : Type} [Field K] {P : (Polynomial K)[X]} {s v N x : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
section
def flatTerm (P : (Polynomial K)[X]) (n a b c d : ℕ) :=
  (n:(Polynomial K))*(P.coeff a*P.coeff b*P.coeff c*P.coeff d)

def quart (P : (Polynomial K)[X]) : (Polynomial K) :=
  flatTerm P 36 4 4 1 1 + flatTerm P 48 4 3 3 0 + flatTerm P 1 3 3 2 2 -
  flatTerm P 128 4 4 2 0 - flatTerm P 4 4 3 2 1 - flatTerm P 3 3 3 3 1

private theorem quart_coeff (h:P.natDegree≤4) (a b:K) :
    (moved a b P).coeff 0=taylor a (P.coeff 0)+taylor a (P.coeff 1)*(C b)^1+
      taylor a (P.coeff 2)*(C b)^2+taylor a (P.coeff 3)*(C b)^3+taylor a (P.coeff 4)*(C b)^4 ∧
    (moved a b P).coeff 1=taylor a (P.coeff 1)+2*taylor a (P.coeff 2)*(C b)^1+
      3*taylor a (P.coeff 3)*(C b)^2+4*taylor a (P.coeff 4)*(C b)^3 ∧
    (moved a b P).coeff 2=taylor a (P.coeff 2)+3*taylor a (P.coeff 3)*(C b)^1+
      6*taylor a (P.coeff 4)*(C b)^2 ∧
    (moved a b P).coeff 3=taylor a (P.coeff 3)+4*taylor a (P.coeff 4)*(C b)^1 ∧
    (moved a b P).coeff 4=taylor a (P.coeff 4) := by
  have hx : P=∑ j∈range 5,monomial j (P.coeff j) := by
    simpa only [C_mul_X_pow_eq_monomial] using
      as_sum_range_C_mul_X_pow' P (show P.natDegree<5 by omega)
  have h₁ := congrArg (moved a b) hx
  rw [h₁]
  simp only [moved_def,taylor_coeff,Polynomial.map_sum,map_monomial,
    map_sum,hasseDeriv_monomial,eval_finsetSum,eval_monomial,sum_range_succ]
  norm_num [Nat.choose]
  repeat' apply And.intro
  all_goals first | ring1 | rw [hasseDeriv_C _ _ Dp,eval_zero]

theorem quart_move (h:P.natDegree≤4) (a b:K) :
    quart (moved a b P) = taylor a (quart P) := by
  obtain ⟨p₀,p₁,p₂,p₃,p₄⟩ := quart_coeff h a b
  have h₀ (n:ℕ) : taylor a (n:(Polynomial K)) = (n:(Polynomial K)) := by
    rw [← map_natCast (C : K→+*(Polynomial K)),taylor_C]
  simp only [quart,flatTerm,p₀,p₁,p₂,p₃,p₄,taylor_mul,map_add,map_sub,h₀]
  ring

private theorem flatTerm_height (hw : weighted P N (4*N+x)) (n a b c d:ℕ)
    (ht : a+b+c+d=10) : (flatTerm P n a b c d).natDegree ≤ 6*N+4*x := by
  by_cases hn : P.coeff a*P.coeff b*P.coeff c*P.coeff d=0
  · simp [flatTerm,hn]
  have hd := hw _ (right_ne_zero_of_mul hn)
  have h₁ := left_ne_zero_of_mul hn
  have hc := hw _ (right_ne_zero_of_mul h₁)
  have h₂ := left_ne_zero_of_mul h₁
  have hb := hw _ (right_ne_zero_of_mul h₂)
  have ha := hw _ (left_ne_zero_of_mul h₂)
  have hh := congrArg (· * N) ht
  simp only [add_mul] at hh
  unfold flatTerm
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast,zero_add]
  have h₃ := natDegree_mul_le (p:=P.coeff a) (q:=P.coeff b)
  have h₄ := natDegree_mul_le (p:=P.coeff a*P.coeff b) (q:=P.coeff c)
  refine natDegree_mul_le.trans ?_
  omega

theorem quart_height (hw : weighted P N (4*N+x)) : (quart P).natDegree ≤ 6*N+4*x := by
  unfold quart
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          all_goals exact flatTerm_height hw _ _ _ _ _ Dp
        exact flatTerm_height hw _ _ _ _ _ Dp
      exact flatTerm_height hw _ _ _ _ _ Dp
    exact flatTerm_height hw _ _ _ _ _ Dp
  exact flatTerm_height hw _ _ _ _ _ Dp
end
section
theorem At.freight (h : At P s v) (i : ℕ) :
    («X»:(Polynomial K))^(Flux.freight s v i) ∣ P.coeff i := by
  unfold Flux.freight
  rcases max_choice (s-i) (if i<v then 1 else 0) with hw|hw
  · rw [hw]
    exact h.ord.low i
  rw [hw]
  split
  · rename_i hi
    rw [pow_one]
    exact h.vertical i hi
  simp

theorem At.flat (h : At P s v) (n a b c d t : ℕ)
    (ht : t≤Flux.freight s v a+Flux.freight s v b+Flux.freight s v c+Flux.freight s v d) :
    («X»:(Polynomial K))^t ∣ flatTerm P n a b c d := by
  have hd := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (h.freight a) (h.freight b)) (h.freight c)) (h.freight d)
  rw [←pow_add,←pow_add,←pow_add] at hd
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ ht) hd) _

theorem At.quart (h : At P s v) : («X»:(Polynomial K))^reserve s v ∣ Flux.quart P := by
  unfold Flux.quart
  refine dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_) ?_
  all_goals exact h.flat _ _ _ _ _ _ (by dsimp only [reserve];omega)


set_option maxHeartbeats 390000

theorem At.third (h : At P 2 3) (hf : fiber P≠0) : ¬ «X» ∣ P.coeff 3 := by
    intro hd
    have hv : vertical_order P 4 := by
      intro j hj
      by_cases h' : j=3
      · exact h' ▸ hd
      exact h.vertical j (by omega)
    have hn : 4≤ (fiber P).rootMultiplicity 0 := by
      rw [le_rootMultiplicity_iff hf,map_zero,sub_zero]
      exact vertical_equiv.mp hv
    have := h.vert
    omega

theorem At.lastTerm (h : At P 2 3) (hz : Flux.quart P=0) :
    («X»:(Polynomial K))^2 ∣ flatTerm P 3 3 3 3 1 := by
    unfold Flux.quart at hz
    refine (sub_eq_zero.mp hz) ▸ ?_
    refine dvd_sub (dvd_sub (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_
    all_goals exact h.flat _ _ _ _ _ _ Dp

theorem At.rise (h₁ : ¬ «X» ∣ P.coeff 3) (hc : (3:K)≠0)
    (hh : («X»:(Polynomial K))^2 ∣ flatTerm P 3 3 3 3 1) :
    («X»:(Polynomial K))^2 ∣ P.coeff 1 := by
    have hn : ¬(«X»:(Polynomial K)) ∣ (3:(Polynomial K)) := by
      rw [X_dvd_iff]
      simpa using hc
    unfold flatTerm at hh
    have ht := prime_X.pow_dvd_of_dvd_mul_left _ hn hh
    refine prime_X.pow_dvd_of_dvd_mul_left _ ?_ ht
    rw [←pow_two,←pow_succ]
    exact fun hu => h₁ (prime_X.dvd_of_dvd_pow hu)

theorem At.rise_order (h : At P 2 3) (hv : («X»:(Polynomial K))^2 ∣ P.coeff 1) :
    Koala29.Contact.Syl.ordinary (derivative P) 2 := by
  intro j
  rw [coeff_derivative]
  apply dvd_mul_of_dvd_left
  by_cases hj : j=0
  · subst j
    exact hv
  by_cases hj' : j=1
  · subst j
    rw [show 2-1=1 by rfl,pow_one]
    exact h.vertical 2 Dp
  rw [show 2-j=0 by omega,pow_zero]
  exact one_dvd _

theorem At.raise (h : At P 2 3) (hf : fiber P≠0)
    (hz : Flux.quart P=0) (hc : (3:K)≠0) :
    («X»:(Polynomial K))^4 ∣ polarDisc 4 P := by
  have hv := At.rise (h.third hf) hc (h.lastTerm hz)
  have hd := h.rise_order hv
  have hu := order_resultant (q:=4-1) (show 2≤4-1 by decide) hd (tail_order h.ord.low 4)
  rw [show 2*2=4 by rfl] at hu
  unfold polarDisc
  exact hu
end
end
section
variable {K : Type} [Field K] {P D : (Polynomial K)[X]} {F : (Polynomial K)}
    {ι : Type} {I : Finset ι} {site value : ι→K} {μ : ι→ℕ} {a : ι→Mark}
    {x N : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Records.quart (z : Records I site value P D F a)
    (hp : P.IsPrimitive) (hd : P.natDegree=4) (hi : Set.InjOn site ↑I)
    (hw : weighted P N (4*N+x)) (hr : IsRelPrime P P.derivative)
    (hc : (3:K)≠0) (hd' : ((3+1:ℕ):K)≠0) :
    ∃ b : Bool,
    (∑i∈I,((a i).fee+(if b then edge (a i).s (a i).v else 0))) ≤ 12*N+6*x ∧
    (∑i∈I,if b then 0 else reserve (a i).s (a i).v) ≤ 6*N+4*x := by
  by_cases h : Flux.quart P=0
  · refine ⟨true,?_,by simp⟩
    have hn := (simple_axis (by decide : 2≤4) hd hd' hr).2.1
    have hh := polarDisc_height (e:=3) hw
    refine (charge_length hn hi ?_).trans (hh.trans (by omega))
    intro i hi'
    rw [←xd_taylor,←polarDisc_moved (e:=3) (site i) (value i) hd hd']
    have hf := moved_full (site i) (value i) hp
    have h₁ := (z i hi').1
    have h₂ := h₁.bounds hf
    rw [moved_natDegree,hd] at h₂
    simp only [if_true,edge,Mark.fee]
    split
    · rename_i h₃
      rw [h₃.1,h₃.2] at h₁ ⊢
      have h₄ : Flux.quart (moved (site i) (value i) P)=0 := by
        rw [quart_move hd.le,h,map_zero]
      exact h₁.raise hf h₄ hc
    rw [add_zero]
    exact polarDisc_order h₂.1 h₂.2.1 (by omega) h₁.ord.low h₁.vertical
  refine ⟨false,?_,?_⟩
  · simpa only [Bool.false_eq_true,if_false,add_zero,show 4-1=3 by decide,
      mul_add,←mul_assoc,Nat.reduceMul] using z.stat hi hp hd hw (fun _ => hd') (fun _ => hr)
  refine (charge_length h hi ?_).trans (quart_height hw)
  intro i hi'
  rw [←xd_taylor,←quart_move hd.le (site i) (value i)]
  exact (z i hi').1.quart
end
end
section
open Finset Lens
variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {a : ι → Mark} {x y h w m : ℕ}
set_option maxHeartbeats 6900000
set_option maxRecDepth 10000
section
private def tariff0 : Tariff := ⟨577192439637,288596219788,42227516749,0,72149054902,91513713852⟩
private def value0 (u:ℕ):ℕ := [0,0,84455033498,362494373903,795388703495,1383138021851,1951522681741,2745162286084].getD u 0
private theorem testAcre0 : Examine tariff0 false value0 := by decide +kernel

private theorem rateAcre0 (u:ℕ) (hu:u≤7) :
    fee 7 369 182 10315 137 u ≤ value0 u + 4831099352951 := by
  interval_cases u <;> decide +kernel

theorem Dues.block0 (z : Dues I μ a x y h w m false) : False := by
  have ht := z.total testAcre0 rateAcre0
  have hK := z.window
  have h₁ := z.size
  have h₂ := z.space
  have h₃ := z.one
  have h₄ := z.center
  have h₅ := z.cross
  have h₆ := z.disc
  have h₇ := z.fresh
  have h₈ := Nat.mul_le_mul_right x z.degree
  dsimp only [tariff0] at ht
  norm_num [Window,Lens.weight,Lens.size] at hK
  omega
end
section
private def tariff1 : Tariff := ⟨715504996281,357752498110,108574025098,57544956789,44696186378,0⟩
private def value1 (u:ℕ):ℕ := [0,0,153270211476,523688473148,970833344014,1558582662431,2126967322381,2976560877796].getD u 0
private theorem testAcre1 : Examine tariff1 true value1 := by decide +kernel

private theorem rateAcre1 (u:ℕ) (hu:u≤7) :
    fee 7 369 182 10315 137 u ≤ value1 u + 4655654712311 := by
  interval_cases u <;> decide +kernel

theorem Dues.block1 (z : Dues I μ a x y h w m true) (hm : m=3) : False := by
  have ht := z.total testAcre1 rateAcre1
  have hK := z.window
  have h₁ := z.size
  have h₂ := z.space
  have h₃ := z.one
  have h₄ := z.center
  have h₅ := z.cross
  have h₆ := z.disc
  have h₇ := z.fresh
  have h₈ := Nat.mul_le_mul_right x z.degree
  have h₉ := z.ceil hm
  dsimp only [tariff1] at ht
  norm_num [Window,Lens.weight,Lens.size] at hK
  omega
end
section
private def tariff2 : Tariff := ⟨628295470565,314147735252,67576919482,75981564145,78536933768,0⟩
private def value2 (u:ℕ):ℕ := [0,0,135153838964,405461516892,898603148252,1486352466669,2054737126621,2918643398490].getD u 0
private theorem testAcre2 : Examine tariff2 true value2 := by decide +kernel

private theorem rateAcre2 (u:ℕ) (hu:u≤7) :
    fee 7 369 182 10315 137 u ≤ value2 u + 4727884908073 := by
  interval_cases u <;> decide +kernel

theorem Dues.block2 (z : Dues I μ a x y h w m true) (hm : m≤2) : False := by
  have ht := z.total testAcre2 rateAcre2
  have hK := z.window
  have h₁ := z.size
  have h₂ := z.space
  have h₃ := z.one
  have h₄ := z.center
  have h₅ := z.cross
  have h₆ := z.disc
  have h₇ := z.fresh
  have h₈ := Nat.mul_le_mul_right x hm
  dsimp only [tariff2] at ht
  norm_num [Window,Lens.weight,Lens.size] at hK
  omega
end
end
end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Filter
open scoped Classical
section
open Tensor Finset Koala29.Contact.Syl
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
    {H J G : k[X][X]} {E «Z» : (R k)[X]} {a b : R k}
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
theorem Solid.all (h : Solid H) (hf : H.IsPrimitive)
    (hr : ¬ IsRelPrime H J) : H∣J := by
  unfold IsRelPrime at hr
  push Not at hr
  obtain ⟨P,hH,hJ,hu⟩ := hr
  have hs : P.natDegree≠0 := by
    intro he
    rw [eq_C_of_natDegree_eq_zero he] at hH hu
    exact hu ((hf _ hH).map C)
  obtain ⟨Q,hQ⟩ := hH
  have ht : Q.natDegree=0 := by
    by_contra hn
    rcases le_total P.natDegree Q.natDegree with h'|h'
    · exact h P Q hQ (by omega) h'
    exact h Q P (hQ.trans (mul_comm ..)) (by omega) h'
  have he' := eq_C_of_natDegree_eq_zero ht
  have h₁ : C (Q.coeff 0)∣H := by rw [←he',hQ];exact dvd_mul_left ..
  have hU : IsUnit Q := he'.symm ▸ (hf _ h₁).map C
  rw [hQ]
  exact (mul_dvd_mul hJ (hU.dvd : Q∣1)).trans (by rw [mul_one])

theorem Solid.rest (h : Solid H) (hf : (liftPlane H).IsPrimitive) (hd : H.natDegree=4)
    (hz : «Z».natDegree≤3) (hn : «Z»≠0)
    (ha : a≠0) (hb : b≠0)
    (he : C a*(liftPlane H*«Z»)=C b*liftPlane J) :
    IsRelPrime (liftPlane H) «Z» := by
  have hp := lift_primitive hf
  have hh : H∣J := by
    apply h.all hp
    intro hr
    have hu := (prim_relConst hf hb).mul_right (lift_relative hf (by omega) hr)
    rw [←he] at hu
    have hU := hu (dvd_refl _) (dvd_mul_of_dvd_right
      (dvd_mul_right (liftPlane H) «Z») (C a))
    exact not_isUnit_of_natDegree_pos _ (by rw [lift_nat,hd];decide) hU
  obtain ⟨G,hG⟩ := hh
  have he' : C a*«Z»=C b*liftPlane G := by
    have hm : liftPlane J=liftPlane H*liftPlane G := by rw [hG,liftPlane,Polynomial.map_mul];rfl
    rw [hm] at he
    have h₀ : liftPlane H * (C a*«Z»)=liftPlane H*(C b*liftPlane G) :=
      (mul_left_comm (liftPlane H) (C a) «Z»).trans (he.trans (mul_left_comm (C b) (liftPlane H) (liftPlane G)))
    exact mul_left_cancel₀ hf.ne_zero h₀
  have hg : G≠0 := by
    intro hg
    have hq := mul_ne_zero (C_ne_zero.mpr ha) hn
    apply hq
    simp [he',hg,liftPlane]
  have hs : IsRelPrime H G := by
    by_contra hu
    have hl := natDegree_le_of_dvd (h.all hp hu) hg
    have hh' := congrArg natDegree he'
    rw [natDegree_C_mul ha,natDegree_C_mul hb,lift_nat] at hh'
    omega
  have hu := (prim_relConst hf hb).mul_right (lift_relative hf (by omega) hs)
  rw [←he'] at hu
  exact hu.of_dvd_right (dvd_mul_left ..)
end
section
open Finset Tensor Koala29.Contact.Syl
variable {k ι : Type} [Field k] [Infinite k] [CharP k 2130706433]
    {H J : k[X][X]} {D «Z» : (R k)[X]} {F c b : R k}
    {I : Finset ι} {site value : ι→k} {μ : ι→ℕ} {a : ι→Mark} {x y w h : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem AngleData.seven (z : AngleData I site value μ a 4 132162 x y w h «Z»)
    (ha : Records I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) (liftPlane H) D F a)
    (hx : weighted (liftPlane H) 132162 (4*132162+x))
    (hi : Set.InjOn site ↑I) (hs : I.card≤262144) (hu : ∀i∈I,μ i≤7)
    (hf : (liftPlane H).IsPrimitive) (hd : H.natDegree=4) (ht : Solid H)
    (hr : IsRelPrime (liftPlane H) (liftPlane H).derivative)
    (hc : c≠0) (hb : b≠0) (he : C c*(liftPlane H*«Z»)=C b*liftPlane J)
    (hw : Lens.Window I μ (fun _ => 137) (132162*7+h) 7 369 182 10315 (137*178305)) : False := by
  have hr' := ht.rest hf hd z.low z.ne hc hb he
  have hd' := (lift_nat H).trans hd
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  obtain ⟨h₁,h₂⟩ := ha.cross_weight hf hd' hi' hx hr' z.order z.ne z.budget
  have h₃ : (3:Frozen k)≠0 := by
    simpa using (small_degree (by decide : 1≤3) Dp : ((3:ℕ):Frozen k)≠0)
  obtain ⟨τ,hs',hf'⟩ := ha.quart hf hd' hi' hx hr h₃ (small_degree Dp Dp)
  have q : Dues I μ a x y h w «Z».natDegree τ :=
    ⟨hs,hu,z.good,z.space,z.one,z.center,z.low,h₁,h₂,hs',hf',hw⟩
  cases τ
  · exact q.block0
  by_cases hm : «Z».natDegree=3
  · exact q.block1 hm
  have := z.low
  exact q.block2 (by omega)
end
end
end Aster71.Plane.Cramer.Flux
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset Cramer Cramer.Flux
open MvPolynomial (degreeOf)
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433] [Infinite k]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form k} {e w : ℕ} {W : Fin 4 → Fin 4 → k[X]}
    {H : k[X][X]} {D E : (Flux.R k)[X]} {F : Flux.R k}
open Cross
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
theorem Firm.flux_seven (h : Firm Γ g S T I site value A B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=5)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0)
    (hs : ∀ P : (Flux.R k)[X], P ∣ polar k B → P.IsPrimitive → IsRelPrime P P.derivative) :
    False := by
  obtain ⟨H,D,F,parts,hq,_,hk,he,ht⟩ :=
    h.flux_cubic (by decide : 4≤5) Dp hd hB hp t ho hD hE hs
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hu := (radial_budget (μ:=μ) h.reduced h.live hd hB Dp h.sites
    (fun i _ => (hμ i).1) 132162).1
  have hh : 7*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  rw [mul_comm] at hh
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hh
  have hwt := polar_weights A B 132162
  rw [hr,mul_comm 132162] at hwt
  have hA : (polar k A).natDegree≤7 := by rw [polar_natDegree];omega
  obtain ⟨a,x,y,«Z»,z,ha,hx,hz⟩ := parts.angle_data (p:=4) (N:=132162) (h:=r) t h.num.2 h.den.2 hA (show H.natDegree=4 by omega)
    Dp Dp ht hq hE he hwt.1 hwt.2 h.sites (fun i _ => (hμ i).1)
  have hh₁ : liftPlane H * D ∣ polar k B :=
    parts.eq.symm ▸ dvd_mul_left (liftPlane H * D) (Polynomial.C F)
  have hh₂ := (dvd_mul_right (liftPlane H) D).trans hh₁
  obtain ⟨s,t',hL,hR,J,K,_,hi'⟩ := ho.twist hp hD
  have hn : C (marks W (C s) (C t'))*liftPlane K ≠ 0 := by
    rw [←hi']
    exact mul_ne_zero (C_ne_zero.mpr (Polynomial.map_ne_zero (mul_ne_zero hL hR))) hE
  rw [hz] at hi'
  refine z.seven ha hx h.sites h.size hu parts.hp (by omega) ht (hs _ hh₂ parts.hp)
    (Polynomial.map_ne_zero (mul_ne_zero hL hR)) (C_ne_zero.mp (left_ne_zero_of_mul hn)) hi' ?_
  have hl : degreeOf 1 B+2≤7 := by rw [←polar_natDegree,hB]
  rw [←hr]
  refine h.lens_window hd hl hμ Γ (fun _ hx => hx) _ _ _ _ _
    Dp Dp Dp Dp Dp ?_ ?_ ?_
  · have := h.large
    omega
  · intro i hi
    exact (hu i hi).trans Dp
  intro j hj
  rw [Finset.sum_const,smul_eq_mul,mul_comm 137]
  exact Nat.mul_le_mul_right 137 (h.hits j hj)

end
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
open Origin
open Euler.Simple (applyTo)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem Firm.low_flat (h:Firm Γ g S T I site value A B)
    (ht:Cross.Sorted A B) (hd:e+2=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hl:4≤e) (hu:e≤5) (he:degreeOf 1 B=e) : Cross.Flat B := by
  rcases ht with hflat|⟨W,w,hp,ho,⟨t⟩,ξ,P,Q,hc,hlit,hs⟩
  · exact hflat
  exfalso
  have hm:=hlit.energy_ne h hc hs hp ho
  have hn:=hlit.plate_ne h hc hs
  have hB : (polar k B).natDegree=e := (polar_natDegree _).trans he
  interval_cases e
  · exact h.flux_six hd hB hp t ho hn hm (fun _ hf hg=>h.square_low hl hu hd hB hf hg)
  exact h.flux_seven hd hB hp t ho hn hm (fun _ hf hg=>h.square_low hl hu hd hB hf hg)

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {P R Q A : (Polynomial K)[X]} {e d n w u p t N H x y m : ℕ}
    {U F G : (Polynomial K)} {a b : K}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 22000
def bankBill (I : Finset ι) (μ : ι→ℕ) (d H N m : ℕ) :=
  (∑i∈I,bankFee d (μ i))+(bankT d+bankA d)*(d*N) ≤
    (bankB d*(d-4)*(d-3)+bankA d*d+bankT d)*N+(bankT d+bankA d)*H+bankM d*m

theorem bank_ledger (hd : 6≤d) (hd' : d≤7)
    (hQ : Q.natDegree=1) (hR : R.natDegree=d-3) (ha : A.natDegree≤d)
    (hp : Q.IsPrimitive) (hf : R.IsPrimitive)
    (he : ((d-3:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N))
    (hH : d*N≤H) (hA : weighted A N H)
    (hrel : IsRelPrime Q A) (hdisc : polarDisc (d-3) R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤d)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hJ : (I.filter fun i =>
      boundPoint (Q*R) R (F*G) (site i) (value i) (μ i)).card ≤ m+(d-3)*G.natDegree) :
    bankBill I μ d H N m := by
  have hq := ne_zero_of_natDegree_gt (by omega : 0<Q.natDegree)
  have hr := ne_zero_of_natDegree_gt (by omega : 0<R.natDegree)
  have hb := crest_weighted_iff.mpr hB
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq hr),crest_mul hq hr] at hb
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr)
  rw [hQ] at hx
  rw [hR] at hy
  have ht := bank_linear_total hd hd' hQ hR ha hp hf he hU (crest_weighted_iff.mp hx.le)
    (crest_weighted_iff.mp hy.le) hH hA hrel hdisc hi hμ hc
  dsimp only at ht
  unfold bankBill
  interval_cases d <;> norm_num [bankT,bankA,bankB,bankM] at ht ⊢ <;> omega

end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem protected_bank_line [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hd : 6≤d) (hd' : d≤7) (he : e+2=d)
    (hp : (fixedPlane k P₀).natDegree=e)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=1)
    (hQ : Q∣angular k A B e) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B e))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hx : X₀≠0) (hU : U≠0)
    (hH : d*N≤ altitude N (law A B)) (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I,μ i≤d)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q ∧
      bankBill I μ d (altitude N (law A B)) N (min q.natDegree (2*N)) := by
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hp' := hpn
  rw [hsplit] at hp'
  have hrd : R.natDegree=d-3 := by
    have h₀ := hp
    rw [hsplit,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hqd] at h₀
    omega
  obtain ⟨hf,_,hk'⟩ := simple_axis (by omega) hp (small_degree (by omega) (by omega)) hk
  have he' : ((d-3:ℕ):Frozen k)≠0 := small_degree (by omega) (by omega)
  have hks : IsRelPrime R R.derivative := by rw [hsplit] at hk;exact relay_simple hk
  obtain ⟨hfr,hdr,_⟩ := simple_axis (by omega) hrd he' hks
  have h₀ : Q∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_right Q R
  have h₁ : R∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_left R Q
  have h₂ : fixedPlane k P₀∣polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hfq : Q.IsPrimitive := fun f h => hf _ (h.trans h₀)
  have hq : IsRelPrime Q (polar k A) := fun _ h h' => hr h' (h.trans (h₀.trans h₂))
  have hr' : IsRelPrime R (polar k A) := fun _ h h' => hr h' (h.trans (h₁.trans h₂))
  have hr'' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hr'
  rw [hrd] at hr''
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  obtain ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,h₇⟩ := protected_part N (by omega) hp hpn hf hsplit
    hrd (by omega) hQ ha h hb hB hn hr'' hk' hx hU hi hs ht
  refine ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,?_⟩
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  rw [hsplit] at h₇
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  exact bank_ledger hd hd' hqd hrd ha hfq hfr he' hU hw hH (numerator_weight A B N)
    hq hdr hi' hμ hc hu h₇

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens.Sieve.River
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Aster71.Plane.Cramer.Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
section
private theorem fee_tide61 (u : ℕ) (hu : u≤6) :
    fee 6 152 64 12270 72 u ≤ 7663142610 * Tensor.bankFee 6 u + 1203567068190 := by
  interval_cases u <;> decide +kernel

theorem rich_tide61 {H : ℕ} (hi : I.card ≤ 262144)
    (hμ : ∀i∈I, μ i≤6) (hh : 6*132162≤H)
    (h : Rich I μ H 6 152 64 12270 72 (27*(64-27-1)*(m*(12270-27+1)^2))
      (adjust 4 64 27 12270*(132162*152+H+I.card*72+1-72*178305)))
    (hr : Tensor.bankBill I μ 6 H 132162 m) : False := by
  have hv := sum_le_sum (s:=I) (fun i hi => fee_tide61 (μ i) (hμ i hi))
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hv
  unfold Rich size weight adjust at h
  norm_num [size] at h
  norm_num [Tensor.bankBill,Tensor.bankT,Tensor.bankA,Tensor.bankB,Tensor.bankM] at hr
  omega

variable {β H : Four k} [CharP k 2130706433]

theorem Supply.tide61
    (hs : Supply P Q (mesh I site 152 * mesh I site 72) 4 12243 132162 m)
    (hc : Chart Γ g S T P Q 4) (hp : Pure Q β H 132162 4)
    (hcop : IsRelPrime P Q) (hQ : Q≠0)
    (h : Data Γ g S T I site value (law P Q) 6 1 132162 μ)
    (ht : Cuts Γ g S T (law P Q) (152+27*4) 64 (12270+27))
    (ht' : Cuts Γ g S T (law P Q) (152+152) 64 12270)
    (hit : ∀z∈Γ,178305 ≤ (I.filter (fun i => (g z).eval (site i)=value i)).card)
    (hμ : ∀i∈I,μ i≤6) (ha : 178305≤I.card) (hi : I.card≤262144)
    (hh : 6*132162≤altitude 132162 (law P Q))
    (hr : Tensor.bankBill I μ 6 (altitude 132162 (law P Q)) 132162 m) : False := by
  have hx := hs.pureCurrent (D:=152) (B:=64) (L:=12270) (J:=27)
    (R:=132162*152+altitude 132162 (law P Q)+I.card*72)
    hc hp hcop hQ h Dp Dp (by omega) Dp Dp ht
  have hu := rich (D:=152) (B:=64) (L:=12270) (δ:=4+2) (n:=72)
    (gain:=27*(64-27-1)*(m*(12270-27+1)^2)) (extra:=adjust 4 64 27 12270)
    h ⟨by decide,by decide,by decide,by decide,by decide⟩ Dp
    Dp ht' hit (fun i hi => (hμ i hi).trans Dp) ha hx
  exact rich_tide61 hi hμ hh hu hr

end
section
private theorem fee_tide71 (u : ℕ) (hu : u≤7) :
    fee 7 201 89 10477 85 u ≤ 7135563305 * Tensor.bankFee 7 u + 1550658720124 := by
  interval_cases u <;> decide +kernel

theorem rich_tide71 {H : ℕ} (hi : I.card ≤ 262144)
    (hμ : ∀i∈I, μ i≤7) (hh : 7*132162≤H)
    (h : Rich I μ H 7 201 89 10477 85 (12*(89-12-1)*(m*(10477-12+1)^2))
      (adjust 5 89 12 10477*(132162*201+H+I.card*85+1-85*178305)))
    (hr : Tensor.bankBill I μ 7 H 132162 m) : False := by
  have hv := sum_le_sum (s:=I) (fun i hi => fee_tide71 (μ i) (hμ i hi))
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hv
  unfold Rich size weight adjust at h
  norm_num [size] at h
  norm_num [Tensor.bankBill,Tensor.bankT,Tensor.bankA,Tensor.bankB,Tensor.bankM] at hr
  omega

variable {β H : Four k} [CharP k 2130706433]

theorem Supply.tide71
    (hs : Supply P Q (mesh I site 201 * mesh I site 85) 5 10465 132162 m)
    (hc : Chart Γ g S T P Q 5) (hp : Pure Q β H 132162 5)
    (hcop : IsRelPrime P Q) (hQ : Q≠0)
    (h : Data Γ g S T I site value (law P Q) 7 1 132162 μ)
    (ht : Cuts Γ g S T (law P Q) (201+12*5) 89 (10477+12))
    (ht' : Cuts Γ g S T (law P Q) (201+201) 89 10477)
    (hit : ∀z∈Γ,178305 ≤ (I.filter (fun i => (g z).eval (site i)=value i)).card)
    (hμ : ∀i∈I,μ i≤7) (ha : 178305≤I.card) (hi : I.card≤262144)
    (hh : 7*132162≤altitude 132162 (law P Q))
    (hr : Tensor.bankBill I μ 7 (altitude 132162 (law P Q)) 132162 m) : False := by
  have hx := hs.pureCurrent (D:=201) (B:=89) (L:=10477) (J:=12)
    (R:=132162*201+altitude 132162 (law P Q)+I.card*85)
    hc hp hcop hQ h Dp Dp (by omega) Dp Dp ht
  have hu := rich (D:=201) (B:=89) (L:=10477) (δ:=5+2) (n:=85)
    (gain:=12*(89-12-1)*(m*(10477-12+1)^2)) (extra:=adjust 5 89 12 10477)
    h ⟨by decide,by decide,by decide,by decide,by decide⟩ Dp
    Dp ht' hit (fun i hi => (hμ i hi).trans Dp) ha hx
  exact rich_tide71 hi hμ hh hu hr

end
end Aster71.Plane.Cramer.Lens.Sieve.River
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
set_option backward.isDefEq.respectTransparency true
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

def corner (D:Terrain R) (i:ℕ) : R :=
  ∑ m∈D.support, if m 3=2 ∧ m 1=i then D.coeff m else 0
def brow (D:Terrain R) (f:R→+*T₀) (a b:T₀) := f (corner D 0)*a + f (corner D 1)*b

theorem haze_eq (f:R→+*T₀) (h:Bound D 7) (a b c r t:T₀) :
    haze D f a b c (r+2*t)-2*haze D f a b c (r+t)+haze D f a b c r =
      2*t^2*brow D f a b := by
  simp only [haze,brow,corner,map_sum,sum_mul,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have he:=h _ hm
  unfold tally at he
  rcases (show m 3=0 ∨ m 3=1 ∨ m 3=2 by omega) with e|e|e
  · simp only [e,show ¬(0:ℕ)=2 by decide,false_and,if_false,map_zero];ring
  · simp only [e,show ¬(1:ℕ)=2 by decide,false_and,if_false,map_zero];ring
  have h₀:m 2=0:=by omega
  rcases (show m 1=0 ∨ m 1=1 by omega) with h₁|h₁ <;>
    simp [e,h₀,h₁,tally] <;> ring

theorem haze_three (f:R→+*T₀) (h:Bound D 7) (a b c r s t:T₀) :
    (s-t)*haze D f a b c r+(t-r)*haze D f a b c s+(r-s)*haze D f a b c t =
      (r-s)*(r-t)*(s-t)*brow D f a b := by
  simp only [haze,brow,corner,map_sum,sum_mul,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have he:=h _ hm
  unfold tally at he
  rcases (show m 3=0 ∨ m 3=1 ∨ m 3=2 by omega) with e|e|e
  · simp only [e,show ¬(0:ℕ)=2 by decide,false_and,if_false,map_zero];ring
  · simp only [e,show ¬(1:ℕ)=2 by decide,false_and,if_false,map_zero];ring
  have h₀:m 2=0:=by omega
  rcases (show m 1=0 ∨ m 1=1 by omega) with h₁|h₁ <;>
    simp [e,h₀,h₁,tally] <;> ring

theorem corner_live (h:Bound D 7) (ht:Tops D)
    (h₀:corner D 0=0) (h₁:corner D 1=0) : False := by
  obtain ⟨b,r,hh⟩:=ht
  have he:=haze_eq (RingHom.id R) h 1 b r 0 1
  have hf (u:R) : haze D (RingHom.id R) 1 b r u = eval ![1,b,r,u] D := by
    simpa only [one_pow,one_mul] using! haze_run (RingHom.id R) h 1 b r u
  apply hh
  simpa [brow,h₀,h₁,hf] using he

end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
open MvPolynomial Finset Arc
open scoped Classical
variable {k ι α : Type} [Field k]
namespace Coal
open scoped Pointwise
open Aster71.Plane.Quad
variable {R T₀ K L:Type} [CommRing R] [CommRing T₀] [Field K] [Field L]
variable {D J:Terrain R} {d n:ℕ}

namespace Patch
variable (a:Patch R)

def thrust (v:R) := (a.E.x+2*a.E.y*v-a.B.y)*a.G.c+a.B.c*a.G.y
def stride (v:R) := (2*a.E.x+3*a.E.y*v-a.B.y)*a.G.c+a.B.c*a.G.y
def swing (v i:R) := v-a.E.c*a.G.c*i
def stepQ (v i:R) := a.second (a.swing v i) (a.thrust v*i) 0

theorem lin_swing (h:a.E.c^2=0) (v i:R) : a.lin (a.swing v i)=a.lin v := by
  unfold swing lin
  linear_combination - a.G.c*i*h

theorem first_swing (h:a.E.c^2=0) (v i:R) : a.first (a.swing v i) (a.thrust v*i)=a.first v 0 := by
  unfold first
  rw [a.lin_swing h]
  unfold dot lin swing thrust Leaf.one
  linear_combination (a.E.y*a.G.c^3*i^2+a.G.c*i*a.G.y*v)*h

theorem stepQ_flat (h:a.E.c=0) (v i:R) :
    a.stepQ v i = a.second v 0 0 + (a.stride v*a.G.c*a.thrust v)*i := by
  unfold stepQ stride swing second first ddot dot lin Leaf.one Leaf.two
  rw [h]
  ring

theorem map_stepQ (g:R→+*T₀) (v i:R) :
    g (a.stepQ v i) = (a.map g).stepQ (g v) (g i) := by
  simp only [stepQ,thrust,swing,second,first,ddot,dot,lin,Leaf.one,Leaf.two,
    map_mul,map_add,map_sub,map_pow,map_ofNat,map_zero,Patch.map,Leaf.map]

theorem shade {D:Terrain L} (f:L→+*R) (h:Bound D 7) (he:a.E.c^2=0) (v:R)
    (hu:IsUnit (a.stepQ v 0-a.stepQ v 1)) (hv:IsUnit (a.stepQ v 0-a.stepQ v 2))
    (hw:IsUnit (a.stepQ v 1-a.stepQ v 2))
    (hzero:∀p q:R,a.shadow D f p q 0=0) :
    brow D f a.G.c (a.lin v)=0 := by
  have hj (i:R) : haze D f a.G.c (a.lin v) (a.first v 0) (a.stepQ v i)=0 := by
    unfold stepQ
    have hh:=hzero (a.swing v i) (a.thrust v*i)
    rwa [shadow,a.lin_swing he,a.first_swing he] at hh
  have hh:=haze_three f h a.G.c (a.lin v) (a.first v 0) (a.stepQ v 0) (a.stepQ v 1) (a.stepQ v 2)
  rw [hj,hj,hj,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at hh
  exact ((hu.mul hv).mul hw).mul_right_eq_zero.mp hh.symm
end Patch
end Coal
end Aster71.Plane.Cubic.Grid.Generic
end
