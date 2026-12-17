import ProximityPrize.SubmissionLower.Split95
import ProximityPrize.SubmissionLower.Jet91Curve
import ProximityPrize.SubmissionLower.PolyCycle91

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

open MvPolynomial
open K1_13_6 K1_13_6_2
open K1_13_6_2_4_1 (Grade)
variable {F : Type*} [Field F]


theorem six_plus (P Q:Wide) : six95 (Plus P Q) = Plus (six95 P) (six95 Q) :=
  by simp [six95,Free95,Plus,Scale,Shape.plus,Shape.scale,Nat.mul_add]
theorem six_scale (n:ℕ) (P:Wide) : six95 (Scale n P) = Scale n (six95 P) :=
  by simp [six95,Free95,Scale,Shape.scale,Nat.mul_left_comm 3 n]

theorem mult95 {A : Shape} {a : MvPolynomial (Fin 5) F} (ha : Base A a)
    {P Q : Wide} (hp : Broad95 A P) (hq : Broad95 A Q) :
    Submodule.span F (band A a (Scale 2 (six95 P))) * Submodule.span F (band A a (Scale 2 (six95 Q))) =
      Submodule.span F (band A a (Scale 2 (six95 (Plus P Q)))) := by
  rw [Submodule.span_mul_span]
  apply le_antisymm
  · rw [six_plus,scale_plus]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact mult_mem ha hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    obtain ⟨x,hx,y,hy,hs,hw⟩ := split95 hp hq m hm
    apply Submodule.subset_span
    refine ⟨twist a (Scale 2 (six95 P)) x,⟨x,hx,rfl⟩,twist a (Scale 2 (six95 Q)) y,⟨y,hy,rfl⟩,?_⟩
    dsimp only
    rw [twist,twist,twist,mul_mul_mul_comm,monomial_mul_monomial,one_mul,←pow_add,hs]
    apply congrArg (fun z => monomial m 1 * a^z)
    simpa [Scale,six95,Free95,Plus,Nat.mul_assoc,← Nat.mul_assoc 2 3] using hw.symm

theorem pow95 {A : Shape} {a : MvPolynomial (Fin 5) F} (ha : Base A a)
    {W : Wide} (hw : Broad95 A W) (n : ℕ) :
    (Submodule.span F (band A a (Scale 2 (six95 W)))) ^ n =
      Submodule.span F (band A a (Scale 2 (six95 (Scale n W)))) := by
  induction n with
  | zero =>
    rw [pow_zero,scale_zero,show six95 nil=nil from rfl,scale_nil,band_nil,Submodule.one_eq_span]
    rfl
  | succ n ih =>
    rw [pow_succ,ih,mult95 ha (broad_scale hw n) hw,scale_add,scale_one]


noncomputable def forms95 (A:Shape)(a:GeoJets5)(C:Fin 5→Wide) : PolyCycle91.Family :=
  forms A a (fun i=>six95 (C i))
instance finite95 (A:Shape)(a:GeoJets5)(C:Fin 5→Wide)(i:Fin 5):Finite (forms95 A a C i):=fin_forms _ _ _ _
theorem unit95 (A:Shape)(a:GeoJets5)(C:Fin 5→Wide)(i:Fin 5) : 1∈forms95 A a C i:= one_mem _ _ _

theorem broad_gamma {p:Shape} (hb:p.j≤p.b) (hj:3*p.t≤p.j) (ht:2≤p.t) :
    Broad95 (delta p) (gamma p):=by
  simp only [Broad95,gamma,delta,Wide.H,Contact83Low48BentSupport.graph]
  omega

theorem broad_lam {p:Shape} (hb:p.j≤p.b) (hj:3*p.t≤p.j) (ht:2≤p.t)
    {k:ℕ} (hk:k=133668 ∨ k=133669) :
    Broad95 (delta p) (lam p k):=by
  rcases hk with rfl|rfl <;>
    norm_num [Broad95,lam,delta,Wide.H,Contact83Low48BentSupport.lifted] <;> omega

theorem broad_caps {p q r:Shape} (hb:p.j≤p.b) (hj:3*p.t≤p.j) (ht:2≤p.t)
    (hq:q.j≤q.b) (hr:r.j≤r.b) (i:Fin 5) : Broad95 (delta p) (caps p q r i):=by
  fin_cases i
  · change Broad95 _ ⟨q,0,0⟩
    simp [Broad95,delta,Wide.H]; omega
  · change Broad95 _ ⟨r,0,0⟩
    simp [Broad95,delta,Wide.H]; omega
  · exact broad_gamma hb hj ht
  · exact broad_lam hb hj ht (k:=133668) (by omega)
  · exact broad_lam hb hj ht (k:=133669) (by omega)

open PolyCycle91
theorem broad_sum {A : Shape} {C : Fin 5 → Wide} (hc : ∀ i, Broad95 A (C i)) (t : Grade) :
    Broad95 A (sum91 C t) := by
  rw [sum_eq]
  repeat' first | apply broad_plus | apply broad_scale | apply hc

theorem diagonal_span95 {A : Shape} {a : GeoJets5} (ha : Base A a)
    {C : Fin 5 → Wide} (hc : ∀ i, Broad95 A (C i)) (t : Grade) :
    Submodule.span GeoField (diagonalProducts (forms95 A a C) t) =
       Submodule.span GeoField (band A a (Scale 2 (six95 (sum91 C t)))) := by
  rw [diagonal_eq _ (unit95 A a C),Fin.prod_univ_five,sum_eq]
  simp only [← Submodule.span_mul_span, ← Submodule.span_pow,forms95,forms]
  simp only [pow95 ha (hc _)]
  rw [mult95 ha, mult95 ha, mult95 ha, mult95 ha]
  all_goals repeat' first | apply broad_plus | apply broad_scale | apply hc

end Jet91
