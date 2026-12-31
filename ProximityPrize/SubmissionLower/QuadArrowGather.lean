import ProximityPrize.SubmissionLower.QuadArrowRow
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
section
local notation "R₁" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* R₁)
local notation "ip" => (algebraMap K[X] R₁)
section
private theorem split_cross {a b c d u v w : K} (hn : w≠0)
    (he : a*w+b*w⁻¹=c+d) (ha : a*v=c*u) (hb : b*u=d*v) :
    w*u=v ∨ a*w*v=b*u := by
  have h : a*w^2+b=(c+d)*w := by
    rw [←he,add_mul,mul_assoc,mul_assoc,inv_mul_cancel₀ hn,mul_one,pow_two]
  apply or_iff_not_imp_left.mpr
  intro ne
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  rw [mul_zero]
  linear_combination u*v*h - v*w*ha - u*w*hb

variable {s x : K} {l t : RatFunc K} {A B A' B' D U V : K[X]}

theorem select_cross (ht : Landing s t x) (hl : Landing s l 1)
    (h₁ : A*V=A'*U) (h₂ : B*U=B'*V) (h₃ : U.eval x=V.eval x) (h₄ : U.eval x≠0)
    (h₅ : A.eval x≠B.eval x)
    (hval : (D.map cc+A.map cc*C l+B.map cc*C l⁻¹).eval t =
        ((D+A'+B').map cc).eval t) :
    l*(U.map cc).eval t=(V.map cc).eval t := by
  have hA := congrArg (fun R => (Polynomial.map cc R).eval t) h₁
  have hB := congrArg (fun R => (Polynomial.map cc R).eval t) h₂
  simp only [Polynomial.map_mul,eval_mul] at hA hB
  simp only [Polynomial.map_add,eval_add,eval_mul,eval_C,add_assoc] at hval
  rcases split_cross (hl.nz one_ne_zero) (add_left_cancel hval) hA hB with he|he
  · exact he
  have ha := ((ht.val A).mul hl).mul (ht.val V)
  have hb := (ht.val B).mul (ht.val U)
  rw [he,mul_one,←h₃] at ha
  exact False.elim (h₅ (mul_right_cancel₀ h₄ (ha.same hb)))

def lift_line (U a b : K[X]) := C (U.coeff 1)*a+C (U.coeff 0)*b

theorem eval_lift {a b : K[X]} (hb : ip b≠0) (hu : U.natDegree=1) :
    (U.map cc).eval (ip a/ip b)*ip b=ip (lift_line U a b) := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hu.le]
  rw [Polynomial.map_add,Polynomial.map_mul,map_X,map_C,map_C,eval_add,eval_mul,eval_C,
    eval_X,eval_C,add_mul,mul_assoc,div_mul_cancel₀ _ hb]
  simp only [lift_line,map_add,map_mul,RatFunc.algebraMap_C]

theorem scale_lift {a b : K[X]} {l : RatFunc K} (hb : ip b≠0)
    (hu : U.natDegree=1) (hv : V.natDegree=1)
    (hn : l*(U.map cc).eval (ip a/ip b)=(V.map cc).eval (ip a/ip b)) :
    l*ip (lift_line U a b)=ip (lift_line V a b) := by
  rw [←eval_lift hb hu,←eval_lift hb hv,←mul_assoc,hn]

end
section
def retrace (m : Form k →+* K) (i : Fin 4) := (ip).comp (row m i)
def rootAt (m : Form k →+* K) (i : Fin 4) (L : (Form k)[X]) :=
  retrace m i (pair L).1 / retrace m i (pair L).2

theorem row_eval (m : Form k →+* K) (i : Fin 4) (P : Form k) :
    (row m i P).eval (m (y₀ i)) = m P := by
  suffices (evalRingHom (m (y₀ i))).comp (row m i) = m from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a; simp [row]
  intro j
  by_cases h : j=i
  · subst j; simp [row]
  simp [row,h]

theorem follow {L : (Form k)[X]} {m : Form k →+* K} {x : K}
    (hn : m (pair L).2 ≠ 0) (he : m (pair L).1 = m (pair L).2*x) (i : Fin 4) :
    Landing (m (y₀ i)) (rootAt m i L) x ∧ retrace m i (pair L).2 ≠ 0 := by
  have hg : (row m i (pair L).2).eval (m (y₀ i))≠0 := by rwa [row_eval]
  exact ⟨Landing.frac (f:=row m i (pair L).1) hg (by rw [row_eval,row_eval,he]), (Landing.poly _ _).nz hg⟩

theorem rootAt_eval {L : (Form k)[X]} {m : Form k →+* K} {i : Fin 4}
    (h : L.natDegree=1) (hn : retrace m i (pair L).2 ≠ 0) :
    (L.map (retrace m i)).eval (rootAt m i L) = 0 := by
  have e : L = C (pair L).2*X-C (pair L).1 := by
    simp only [pair,map_neg,sub_neg_eq_add]
    exact eq_X_add_C_of_natDegree_le_one h.le
  conv_lhs => arg 2; arg 2; rw [e]
  rw [Polynomial.map_sub,Polynomial.map_mul,map_C,map_C,map_X,
    eval_sub,eval_mul,eval_C,eval_X,eval_C,rootAt,mul_div_cancel₀ _ hn,sub_self]

theorem retrace_here (m : Form k →+* K) (i : Fin 4) (hi : i=2 ∨ i=3) (A : Form k) :
    (pack i A).map (retrace m i)=generic (m.comp c₀) (m (y₀ 0)) (m (y₀ 1)) A := by
  suffices (mapRingHom (retrace m i)).comp (pack i) =
      generic (m.comp c₀) (m (y₀ 0)) (m (y₀ 1)) from DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext
  · intro a; simp [retrace,row,pack,generic,curve,RatFunc.algebraMap_C]
  intro j
  rcases hi with rfl|rfl <;> fin_cases j <;>
    simp [retrace,row,pack,generic,curve,RatFunc.algebraMap_C,RatFunc.algebraMap_X]

theorem retrace_there (m : Form k →+* K) (i j : Fin 4)
    (hi : i=2 ∨ i=3) (hj : j≠i) (A : Form k) :
    (pack j A).map (retrace m i)=
       (curve (m.comp c₀) (m (y₀ 0)) (m (y₀ 1)) 0 (m (y₀ j)) A).map cc := by
  rw [←generic_curve m j A]
  suffices (mapRingHom (retrace m i)).comp (pack j) =
      ((mapRingHom cc).comp (mapRingHom m)).comp (pack j) from DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext
  · intro a; simp [retrace,row,pack,RatFunc.algebraMap_C]
  intro u
  rcases hi with rfl|rfl <;> fin_cases u <;>
    simp [retrace,row,pack,hj,RatFunc.algebraMap_C]

end
section
variable {m : Form k →+* K} {i j : Fin 4} {L : (Form k)[X]} {R S : Form k}
local notation "ι₁" => (m.comp c₀)
local notation "ξ₁" => (m (y₀ 0))
local notation "γ₁" => (m (y₀ 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
theorem link_here (hi : i=2 ∨ i=3) (hj : j≠i)
    (h : L.natDegree=1) (hn : retrace m i (pair L).2 ≠ 0)
    (hd : L ∣ pack i P * pack j S - pack j R * pack i Q) :
    (generic ι₁ ξ₁ γ₁ P).eval (rootAt m i L) *
       ((curve ι₁ ξ₁ γ₁ 0 (m (y₀ j)) S).map cc).eval (rootAt m i L) =
       ((curve ι₁ ξ₁ γ₁ 0 (m (y₀ j)) R).map cc).eval (rootAt m i L) *
       (generic ι₁ ξ₁ γ₁ Q).eval (rootAt m i L) := by
  obtain ⟨B,hB⟩ := hd
  have he := congrArg (fun F => (Polynomial.map (retrace m i) F).eval (rootAt m i L)) hB
  simp only [Polynomial.map_mul,Polynomial.map_sub,eval_sub,eval_mul,rootAt_eval h hn,zero_mul,
    retrace_here m i hi,retrace_there m i j hi hj] at he
  exact sub_eq_zero.mp he

theorem link_ratio {ι : k →+* K} {ξ y s t a b : K} (u : RatFunc K)
    (p : Ticket ι ξ y s a P Q H) (q : Ticket ι ξ y t b R S H)
    (hQ : degreeOf 2 Q=0)
    (he : (generic ι ξ y P).eval u * ((curve ι ξ y 0 t S).map cc).eval u =
       ((curve ι ξ y 0 t R).map cc).eval u * (generic ι ξ y Q).eval u) :
    (goldN ι ξ y P Q H).eval u = (q.point.N.map cc).eval u := by
  have hne := (Landing.poly s (Label.strand ι ξ y 0 Q)).nz (by rw [const_ratio p hQ];exact p.nq)
  have hn := (map_ne_zero_iff cc (cc).injective).mpr q.nq
  rw [q.chart,map_C,eval_C,gen_const ι ξ y hQ,eval_C] at he
  have hh : (ip (Label.strand ι ξ y 0 Q))⁻¹ * (generic ι ξ y P).eval u =
      (cc b)⁻¹*((curve ι ξ y 0 t R).map cc).eval u := by
    apply mul_left_cancel₀ (mul_ne_zero hne hn)
    rw [mul_assoc, mul_left_comm (cc b),←mul_assoc,←mul_assoc,
      mul_inv_cancel₀ hne,one_mul,mul_assoc _ (cc b),←mul_assoc (cc b),mul_inv_cancel₀ hn,one_mul]
    exact (mul_comm ..).trans (he.trans (mul_comm ..))
  simp only [goldN,Point.N,Ticket.point,Polynomial.map_mul,Polynomial.map_pow,eval_mul,eval_C,
    map_C,map_inv₀,hh]

end
end
section
theorem gather [Infinite k] [CharP k 2130706433] [Infinite K] [CharP K 2130706433]
    (h : Setup P Q H) (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (m : Form k →+* K) (hi : Function.Injective m) (τ : K →+* K)
    (hτ : ∀ a, τ (m (c₀ a))=m (c₀ (σ a))) (hξ : τ (m (y₀ 0))=m (y₀ 0))
    (hy : τ (m (y₀ 1))=m (y₀ 1)) (ht : τ (m (y₀ 2))=m (y₀ 3))
    {x : K} (hne : (physicalF σ P Q).map m≠0)
    (hf : ((physicalF σ P Q).map m).eval x=0) (hg : ((physicalG σ P Q H).map m).eval x≠0) :
    ∃ c : Contest (m.comp c₀) (m (y₀ 0)) (m (y₀ 1)) (m (y₀ 2)) x σ τ P Q H,
      eval₂Hom (m.comp c₀) ![m (y₀ 0),m (y₀ 1),c.v,m (y₀ 2)] (sensor P)≠0 := by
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

  refine contest_of_ticket h hT hop p q hτ hξ hy ha he₁ he₂ hny ?_
  intro hv
  apply hn
  rw [Point.N,Point.N,hv,sub_self]

theorem testimony [Infinite k] [CharP k 2130706433]
    {F G : (Form k)[X]} (σ : k →+* k) {T : Type} [CommRing T] [IsDomain T]
    {φ : (Form k) →+* T} {u : T} (hn : F.map φ≠0) (hf : (F.map φ).eval u=0)
    (hg : (G.map φ).eval u≠0) :
    ∃ (L : (Form k)[X]) (K : Type) (_ : Field K) (_ : Infinite K) (_ : CharP K 2130706433)
       (m : Form k →+* K) (τ : K →+* K) (x : K),
       Irreducible L ∧ L∣F ∧ L.natDegree ≠ 0 ∧ Function.Injective m ∧
       (∀ a, τ (m (c₀ a))=m (c₀ (σ a))) ∧
       τ (m (y₀ 0))=m (y₀ 0) ∧ τ (m (y₀ 1))=m (y₀ 1) ∧ τ (m (y₀ 2))=m (y₀ 3) ∧
       F.map m≠0 ∧ (F.map m).eval x=0 ∧ (G.map m).eval x≠0 ∧ (L.map m).eval x=0 ∧
       (F.map m ∣ (X-C x)*G.map m → Carrier F G L) := by
  letI : NormalizedGCDMonoid (Form k) := Classical.choice inferInstance
  obtain ⟨L,hL,hd,hd',he⟩ := pick hn hf
  have hout : ¬L ∣ G := by
    rintro ⟨A,hA⟩
    apply hg
    rw [hA,Polynomial.map_mul,eval_mul,he,zero_mul]
  let E := FractionRing (Form k)
  let K := AlgebraicClosure E
  let ψ := algebraMap E K
  let m := ψ.comp (algebraMap (Form k) E)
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
  refine ⟨L,K,inferInstance,inferInstance,inferInstance,m,τ,x,hL,hd,hd',hi,hτ,hξ,hy,ht,hn',hf',hg',hx,?_⟩
  intro h
  obtain ⟨hn₁,hst⟩ := descent ψ hd hd' hc hx h
  exact ⟨hL,hn₁,hd,fun _ _ hn hf hg => each hn hf hg hst⟩

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
